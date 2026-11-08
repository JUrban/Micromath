/* Compatibility probe, not a Micromath proof checker. Read Vampire TSTP on
   stdin; argv is the Isinglass directory followed by the output IR filename.
   Unlike Isinglass's checker backend alone, reject unresolved IR steps. */
:- use_module(library(http/json)).
:- initialization(main, main).

main :-
    catch((inspect(Code) -> true
           ; report_failure("reconstruction or checking failed"), Code = 2),
          Error, (term_string(Error, Message), report_failure(Message), Code = 2)),
    halt(Code).

report_failure(Message) :-
    json_write_dict(current_output, _{outcome:error, error:Message}), nl.

inspect(Code) :-
    current_prolog_flag(argv, [Directory, IRFile]),
    directory_file_path(Directory, 'src/main.pl', Main),
    consult(Main),
    read_tstp(Statements),
    load_vampire(Statements),
    default_signature,
    reconstruct,
    findall(ir_step(N,C,J), ir_step(N,C,J), Steps),
    Steps = [_|_],
    setup_call_cleanup(open(IRFile, write, Stream),
        forall(member(Step, Steps),
            (write_canonical(Stream, Step), write(Stream, '.'), nl(Stream))),
        close(Stream)),
    findall(_{step:Name, justification:How},
        (member(ir_step(N,_,J), Steps), \+ supported(J),
         term_string(N, Name), term_string(J, How)), Pending),
    length(Steps, Count),
    (emit_checker -> Checker = passed ; Checker = failed),
    (Checker == failed -> Outcome = checker_failed, Code = 2
    ; Pending == [] -> Outcome = reconstructed, Code = 0
    ; Outcome = incomplete, Code = 1),
    json_write_dict(current_output,
        _{outcome:Outcome, ir_steps:Count, pending:Pending, checker:Checker}), nl.

supported(input(_,_)).
supported(split_def(_,_)).
supported(skolem_def(_,_,_)).
supported(definition(_,_,_)).
supported(proof(_)).
supported(negated_conjecture(_)).
supported(conjecture(_,_,_)).
