#include "checkpoint.h"
#include <filesystem>
#include <fstream>
#include <chrono>
#include <thread>
#include <unistd.h>
#include <fcntl.h>
#include <cerrno>
#include <signal.h>
#include <execinfo.h>
extern "C" {
#include "proof-file.h"
#include "prover/core/theory.h"
#include "prover/core/lemma-store.h"
#include "prover/core/record.h"
#include "prover/core/checkpoint-io.h"
}
namespace fourcolor {
void install_crash_diagnostics(){
 // Warm the unwinder before a fault; use an alternate stack for overflow.
 static unsigned char stack_memory[128*1024];void *warm[1];backtrace(warm,1);
 stack_t stack{};stack.ss_sp=stack_memory;stack.ss_size=sizeof(stack_memory);
 theory_require(sigaltstack(&stack,nullptr)==0,"diagnostic signal stack");
 struct sigaction action{};sigemptyset(&action.sa_mask);
 action.sa_flags=SA_ONSTACK|SA_RESETHAND;
 action.sa_handler=[](int signal){
  static const char message[]="\nProducer fatal signal; diagnostic backtrace (not proof evidence):\n";
  (void)!write(STDERR_FILENO,message,sizeof(message)-1);
  void*frames[64];int n=backtrace(frames,64);backtrace_symbols_fd(frames,n,STDERR_FILENO);
  // Default disposition on return preserves the original signal exit status.
  raise(signal);
 };
 for(int signal:{SIGSEGV,SIGBUS,SIGABRT,SIGILL})theory_require(sigaction(signal,&action,nullptr)==0,"diagnostic signal handler");
}
namespace {
void sync_file(const std::filesystem::path& path){
 int fd=open(path.c_str(),O_RDONLY);theory_require(fd>=0,"open checkpoint for sync");
 bool ok=fsync(fd)==0;int closed=close(fd);theory_require(ok&&!closed,"sync checkpoint");
}
template<class F>void file(const std::filesystem::path& path,bool writing,F action){
 ProofFile transport{};FILE *f=writing?proof_file_open_write(&transport,path.c_str(),3):proof_file_open(&transport,path.c_str(),false);
 theory_require(f!=nullptr,"open checkpoint stream");bool ok=action(f);
 if(!writing)ok=ok&&fgetc(f)==EOF&&!ferror(f);
 bool closed=proof_file_close(&transport);theory_require(ok&&closed,"checkpoint stream contents");
 if(writing)sync_file(path);
}
bool state(FILE*f,CheckpointState&s,bool writing,StructureSourceStore&sources,ExclusionCatalog&catalog){
 if(!checkpoint_header(f,"four-color-stage-2",writing)||!CP_VALUE(f,s.stage,writing)||
    !CP_VALUE(f,s.bytes,writing)||!CP_VALUE(f,s.reflection_calls,writing)||!CP_VALUE(f,s.uniform_calls,writing)||
    !CP_VALUE(f,s.presentation_calls,writing)||!CP_VALUE(f,s.preparation_calls,writing)||
    !CP_VALUE(f,s.startup_calls,writing)||!CP_VALUE(f,s.assembly_preparation_calls,writing)||
    !CP_VALUE(f,s.cap,writing)||!CP_ARRAY(f,s.degrees.data(),s.degrees.size(),writing))return false;
 uint64_t n=s.facts.size();if(!CP_VALUE(f,n,writing)||n>10000||s.stage>10||(!s.stage&&n))return false;
 if(!writing)s.facts.resize(n);
 if(!CP_ARRAY(f,s.facts.data(),n,writing))return false;
 if(!writing){for(Theorem t:s.facts)if(!t||t>=get_thm_used_space()||!theory_is_reserved(t))return false;
  for(Theorem t:s.degrees)if(t&&(t>=get_thm_used_space()||!theory_is_reserved(t)))return false;
  if(s.cap&&(s.cap>=get_thm_used_space()||!theory_is_reserved(s.cap)))return false;
 }
 return sources.checkpoint(f,writing)&&catalog.checkpoint(f,writing);
}
}
struct BatchCheckpoint::Impl {
 std::filesystem::path directory;FILE *destination,*stream=nullptr;uint64_t bytes=0;
 static ssize_t write(void *cookie,const char *buffer,size_t n){
  auto*p=static_cast<Impl*>(cookie);size_t written=fwrite(buffer,1,n,p->destination);p->bytes+=written;
  return written?ssize_t(written):-1;
 }
 static int close(void *cookie){return fflush(static_cast<Impl*>(cookie)->destination);}
 Impl(const std::string&dir,FILE*out):directory(dir),destination(out){
  cookie_io_functions_t callbacks{};callbacks.write=write;callbacks.close=close;
  stream=fopencookie(this,"wb",callbacks);theory_require(stream,"counting checkpoint output");
 }
};
BatchCheckpoint::BatchCheckpoint(const std::string&d,FILE*f):p(new Impl(d,f)){}
BatchCheckpoint::~BatchCheckpoint(){if(p->stream)fclose(p->stream);}
FILE*BatchCheckpoint::output()const{return p->stream;}
void BatchCheckpoint::save(CheckpointState&s,StructureSourceStore&sources,ExclusionCatalog&catalog){
 auto name="stage-"+std::to_string(s.stage)+"-"+std::to_string(getpid());auto directory=p->directory/name;
 theory_require(std::filesystem::create_directory(directory),"fresh checkpoint candidate");
 file(directory/"record.zst",true,[&](FILE*f){return record_proof_checkpoint_write(f);});
 theory_require(fflush(p->stream)==0&&fflush(p->destination)==0,"flush checkpoint proof prefix");s.bytes=p->bytes;
 file(directory/"kernel.zst",true,[](FILE*f){return dump_theorems(f);});
 file(directory/"theory.zst",true,[](FILE*f){return theory_checkpoint_write(f);});
 file(directory/"lemmas.zst",true,[](FILE*f){return lemma_store_checkpoint_write(f);});
 file(directory/"consumers.zst",true,[&](FILE*f){return state(f,s,true,sources,catalog);});
 sync_file(directory);
 std::ofstream pending(p->directory/"pending.tmp");
 pending<<"{\"directory\":\""<<name<<"\",\"stage\":"<<s.stage<<",\"bytes\":"<<s.bytes
        <<",\"generated\":"<<record_proof_input_steps()<<",\"exported\":"<<record_proof_steps()<<"}\n";
 pending.close();theory_require(bool(pending),"write checkpoint boundary");sync_file(p->directory/"pending.tmp");
 std::filesystem::rename(p->directory/"pending.tmp",p->directory/"pending.json");sync_file(p->directory);
 fprintf(stderr,"Checkpoint candidate stage %u at %llu proof bytes; waiting for durable journal\n",s.stage,(unsigned long long)s.bytes);
 auto deadline=std::chrono::steady_clock::now()+std::chrono::minutes(10);
 while(!std::filesystem::exists(directory/"accepted")){
  theory_require(std::chrono::steady_clock::now()<deadline,"checkpoint journal acknowledgment timeout");
  std::this_thread::sleep_for(std::chrono::milliseconds(20));
 }
 fprintf(stderr,"Checkpoint committed stage %u\n",s.stage);
 if(const char*stop=getenv("MM4CT_STOP_AFTER_CHECKPOINT"))if(std::stoul(stop)==s.stage)_exit(75);
}
void BatchCheckpoint::load(const std::string&dir,CheckpointState&s,StructureSourceStore&sources,ExclusionCatalog&catalog){
 std::filesystem::path directory=dir;
 file(directory/"kernel.zst",false,[](FILE*f){return load_theorems(f);});
 file(directory/"theory.zst",false,[](FILE*f){return theory_checkpoint_read(f);});
 file(directory/"lemmas.zst",false,[](FILE*f){return lemma_store_checkpoint_read(f);});
 file(directory/"consumers.zst",false,[&](FILE*f){return state(f,s,false,sources,catalog);});
 p->bytes=s.bytes;
 file(directory/"record.zst",false,[&](FILE*f){return record_proof_checkpoint_read(f,p->stream);});
 fprintf(stderr,"Resumed checkpoint stage %u; skipped completed proof generation\n",s.stage);
}
}
