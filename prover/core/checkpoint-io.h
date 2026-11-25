#ifndef MICROMATH_CHECKPOINT_IO_H
#define MICROMATH_CHECKPOINT_IO_H
/* Private, native-machine producer checkpoints. Not a proof format and never
 * accepted by either checker. The complete saved proof prefix must accompany
 * resumed output. Hashes/atomic publication belong to the checkpoint driver. */
#include <stdint.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static inline bool checkpoint_bytes(FILE *f,void *p,size_t size,size_t n,bool write) {
  if(size && n>SIZE_MAX/size)return false;
  return !n || (write?fwrite(p,size,n,f):fread(p,size,n,f))==n;
}
static inline bool checkpoint_header(FILE *f,const char *tag,bool write) {
  uint64_t h[]={UINT64_C(0x4d4d43504e415431),sizeof(size_t),sizeof(void *)};
  uint64_t actual[3];char name[32]={0},got[32];
  if(strlen(tag)>=sizeof(name))return false;
  memcpy(name,tag,strlen(tag));
  if(write)return checkpoint_bytes(f,h,sizeof(h),1,true)&&checkpoint_bytes(f,name,sizeof(name),1,true);
  return checkpoint_bytes(f,actual,sizeof(actual),1,false)&&!memcmp(h,actual,sizeof(h))&&
    checkpoint_bytes(f,got,sizeof(got),1,false)&&!memcmp(name,got,sizeof(name));
}
#define CP_VALUE(f,v,w) checkpoint_bytes((f),&(v),sizeof(v),1,(w))
#define CP_ARRAY(f,p,n,w) checkpoint_bytes((f),(p),sizeof(*(p)),(n),(w))
#endif
