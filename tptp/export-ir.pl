/* Untrusted adapter: Vampire TSTP -> versioned canonical Isinglass terms.
   Usage: swipl -q -s tptp/export-ir.pl -- /isinglass < proof.tstp > proof.mir */
:- initialization(main, main).
main :- catch((export -> Code=0 ; Code=1), E, (print_message(error,E),Code=1)), halt(Code).
export :-
    current_prolog_flag(argv,[Directory]),
    directory_file_path(Directory,'src/main.pl',Main),consult(Main),
    read_tstp(Statements),load_vampire(Statements),default_signature,reconstruct,
    findall(ir_step(N,C,J),ir_step(N,C,J),Steps),Steps=[_|_],
    forall(member(ir_step(_,C,J),Steps),(conclusion(C),supported(J))),
    emit_checker,
    last(Steps,Final),final_refutation(Final,Last),
    emit(micromath_ir(1)),
    forall(symbol(N,Ps,As,S),emit(signature(N,Ps,As,S))),
    forall(member(Step,Steps),emit(Step)),emit(end(Last)).
conclusion(clause(_,_)).
conclusion(formula(_)).
final_refutation(ir_step(N,clause([],[]),_),N).
final_refutation(ir_step(_,formula(_),conjecture(_,_,R)),R).
supported(negated_conjecture(_)).
supported(conjecture(_,_,_)).
supported(skolem_def(_,_,_)).
supported(definition(_,_,_)).
supported(split_def(_,_)).
supported(input(_,_)).
supported(proof(_)).
emit(T) :- write_canonical(T),write('.'),nl.
