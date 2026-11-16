#include "replay-internal.h"
#include "cli-file.h"
#include "replay.h"

static void replay_preparation_closure(Replay *replay, unsigned char *needed,size_t count);
static unsigned char *replay_preparation_selection(Replay *replay, Ir *ir,size_t count,unsigned char **clause_only);
void replay_recipe_cost(Replay *replay, const ProofRecipe *r, bool entering) {
  uint64_t now = record_proof_input_steps();
  if (replay->recipe_depth && !replay->recipe_symbol_stack[replay->recipe_depth - 1])
    replay->recipe_library_steps += now - replay->recipe_last;
  replay->recipe_last = now;
  if (entering) {
    replay_require(replay, replay->recipe_depth < 512, "recipe profiling depth");
    replay->recipe_symbol_stack[replay->recipe_depth] =
        r->parameter && !prover_foundation_symbol(r->parameter);
    if (!replay->recipe_depth++)
      replay->recipe_start = record_proof_input_steps();
  } else {
    replay_require(replay, replay->recipe_depth != 0, "recipe profiling balance");
    if (!--replay->recipe_depth)
      replay->recipe_steps += record_proof_input_steps() - replay->recipe_start;
  }
}
void replay_require(Replay *replay, bool b, const char *msg) {
  if (!b) {
    fprintf(stderr, "Isinglass step %s: %s\n", replay->current_step, msg);
    exit(1);
  }
}
void *replay_allocate(Replay *replay, size_t n, size_t size) {
  replay_require(replay, !n || size <= SIZE_MAX / n, "allocation size overflow");
  void *p = calloc(n ? n : 1, size);
  replay_require(replay, p != NULL, "allocation failed");
  return p;
}
/* Only prepare source facts/symbols that occur in this exported proof.
 * Definitions refer to older symbols, so one descending pass closes the DAG.
 * Selection is an optimization: every selected premise is still extracted
 * from the full balanced challenge by checked conjunction descent. */
static void replay_preparation_closure(Replay *replay, unsigned char *needed,size_t count) {
  for(size_t s=count;s-->2;)if(needed[s]) {
    Theorem def=theory_node(s).definition;
    if(def) {
      ThmBody h=*get_thm(def);
      replay_require(replay, h.f<s && h.x<s && h.y<s,"ordered source definitions");
      needed[h.f]=needed[h.x]=needed[h.y]=1;
    }
  }
}
static unsigned char *replay_preparation_selection(Replay *replay, Ir *ir,size_t count,unsigned char **clause_only) {
  unsigned char *needed=replay_allocate(replay, count,1);
  unsigned char *uses=*clause_only=replay_allocate(replay, count,1);
  needed[replay_id(replay, "tptp.domain_nonempty")]=1;
  Symbol conjecture;
  if(theorem_metadata_symbol_id(&replay->metadata,"tptp.conjecture",&conjecture)) {
    needed[conjecture]=1;uses[conjecture]=2;
  }
  for(size_t i=1;i+1<ir->record_count;++i) {
    IrNode *r=ir->records[i];
    char *k=NULL;
    bool required=false;
    if(ir_is(r,"signature",4)) {
      char prefix[100];
      snprintf(prefix,sizeof(prefix),"tptp.%s.%zu.",
               ir_is(r->args[3],"$o",0)?"predicate":"function",r->args[2]->n);
      k=replay_key(replay, prefix,r->args[0]->name);
    } else if(ir_is(r,"ir_step",3) && ir_is(r->args[2],"input",2)) {
      k=replay_key(replay, "tptp.formula.",r->args[2]->args[1]->name);required=true;
    }
    if(k) {
      Symbol source;
      bool found=theorem_metadata_symbol_id(&replay->metadata,k,&source);
      if(!found && ir_is(r,"signature",4) && ir_is(r->args[3],"$i",0) && !r->args[2]->n) {
        free(k);k=replay_key(replay, "tptp.object.0.",r->args[0]->name);
        found=theorem_metadata_symbol_id(&replay->metadata,k,&source);
      }
      replay_require(replay, found || !required,"input source in challenge");
      if(found) {
        needed[source]=1;
        if(required)uses[source]|=ir_is(r->args[1],"clause",2)?1:2;
        if(required) {
          size_t length=strlen(k);char *candidate=replay_allocate(replay, length+32,1);
          for(size_t occurrence=1;;++occurrence) {
            snprintf(candidate,length+32,"%s/%zu",k,occurrence);
            Symbol duplicate;
            if(!theorem_metadata_symbol_id(&replay->metadata,candidate,&duplicate))break;
            needed[duplicate]=1;uses[duplicate]=2;uses[source]=2;
          }
          free(candidate);
        }
      }
      free(k);
    }
  }
  replay_preparation_closure(replay, needed,count);
  /* Selected function applications also need their source closure premises. */
  for(size_t i=0;i<replay->metadata.symbol_id_count;++i) {
    const TheoremIdentifier *entry=replay->metadata.symbol_ids+i;
    if(!needed[entry->value] || (strncmp(entry->key,"tptp.function.",14) &&
                                strncmp(entry->key,"tptp.object.",12)))continue;
    size_t length=strlen(entry->key)+8;
    char *k=replay_allocate(replay, length,1);
    snprintf(k,length,"tptp.typing.%s",entry->key+5);
    needed[replay_id(replay, k)]=1;free(k);
  }
  replay_preparation_closure(replay, needed,count);
  for(size_t i=0;i<count;++i)uses[i]=uses[i]==1;
  return needed;
}
/* Syntax planning and indices precede proof recording. Proof-form elaboration
 * must already be complete: these arrays are indexed by stable IR node IDs. */
static void replay_plan(Replay *replay, Ir *ir) {
  replay_require(replay, ir->record_count >= 3 && ir_is(ir->records[0], "micromath_ir", 1) &&
              ir_number(ir->records[0]->args[0]) == 1,
          "IR version 1 required");
  for (size_t i = 1; i + 1 < ir->record_count; ++i) {
    IrNode *r = ir->records[i];
    if (ir_is(r, "ir_step", 3) && ir_is(r->args[2], "conjecture", 3)) {
      replay_require(replay, !replay->conjecture_record && i + 2 == ir->record_count &&
                  ir_is(r->args[1], "formula", 1),
              "single final conjecture wrapper required");
      replay->conjecture_record = r;
    }
  }
  replay_prepare_dependencies(replay, ir);
  /* Guard-independent projected functions have no common fallback outside
   * C. Stronger guards therefore no longer enable exact unit discharge. */
  replay->avatar_schedule=avatar_plan(ir,false);
  if(replay->automatic_avatar) {
    if(!replay->native_equalities) {
      replay->avatar_schedule.selected=0;
      for(size_t i=0;i<replay->avatar_schedule.count;++i)replay->avatar_schedule.records[i].guard=false;
    }
    replay->use_extra_model=replay->use_split_model=replay->avatar_schedule.selected!=0;
  }
  if(replay->show_costs)fprintf(stderr,"AVATAR plan: %zu conflicts, %zu selected for stronger guards; "
    "%llu estimated shared setup steps%s\n",replay->avatar_schedule.candidates,
    replay->automatic_avatar?replay->avatar_schedule.selected:(replay->use_split_model && replay->restrict_avatar?replay->avatar_schedule.candidates:0),
    (unsigned long long)replay->avatar_schedule.shared_setup,replay->automatic_avatar?" (automatic)":" (forced)");
  replay->input_ir = ir;
  replay->layouts = term_layout_begin(ir);
  replay->validated_objects = replay_allocate(replay, ir->count, sizeof(*replay->validated_objects));
  replay->introduced_symbols = replay_allocate(replay, ir->count,sizeof(*replay->introduced_symbols));
  for(size_t i=0;i<ir->record_count;++i) {
    IrNode *r=ir->records[i];
    if(!ir_is(r,"ir_step",3))continue;
    IrNode *j=r->args[2];
    if(ir_is(j,"definition",3) || ir_is(j,"skolem_def",3) || ir_is(j,"split_def",2))
      replay->introduced_symbols[j->args[0]->id]=true;
  }
  replay->split_index = replay_allocate(replay, ir->count, sizeof(*replay->split_index));
  IrNode *ending = ir->records[ir->record_count - 1];
  replay_require(replay, ir_is(ending, "end", 1), "final marker required");
  replay->last_use[ending->args[0]->id] = ir->record_count;
}
/* Prove only demanded input facts, then register their folding laws.
 * Selection arrays belong to this phase and are released before replay. */
static TptpPreprocessStats replay_prepare(Replay *replay, Ir *ir) {
  axioms_prove_quantifier_metadata();
  proof_cache_begin(8192);
  if(replay->sharing_budget)proof_cache_identities(replay->sharing_budget);
  proof_recipes_begin_standard(2048, true);
  TptpPreprocessStats stats = {0};
  TptpPreprocessOptions options = {.individual_costs = replay->show_costs,
                               .sharing_budget = replay->sharing_budget,
                               .extra_assumptions = replay->use_extra_model,
                               .replay_only = true,
                               .needed_count = theory_symbol_count()};
  unsigned char *clause_only;
  unsigned char *needed=replay_preparation_selection(replay, ir,options.needed_count,&clause_only);
  options.needed=needed;options.clause_only=clause_only;
  if (getenv("MICROMATH_PROFILE")) {
    proof_profile_begin();
    const char *sample=getenv("MICROMATH_PROFILE_SAMPLE");
    if(sample)proof_profile_sample(strtoull(sample,NULL,10));
  }
  tptp_preprocess(&replay->metadata, &options, &stats);
  if (getenv("MICROMATH_PROFILE")) proof_profile_report(stderr);
  replay->C = replay_id(replay, "tptp.assumption");
  replay->toU = replay_id(replay, "tptp.toU");
  replay->projection_idempotent=replay_lemma(replay, "tptp.proof.toU_idempotent");
  proof_recipes_add_constructor(replay->toU);
  replay->definitions = prover_definitions_begin(&replay->metadata);
  replay->folds =
      replay_allocate(replay, replay->metadata.symbol_id_count + ir->record_count + 4, sizeof(*replay->folds));
  for (size_t i = 0; i < replay->metadata.symbol_id_count; ++i) {
    const char *k = replay->metadata.symbol_ids[i].key;
    Symbol op = replay->metadata.symbol_ids[i].value;
    if (!strncmp(k, "tptp.projected.", 15)) {
      const char *arity = strchr(k + 15, '.');
      replay_require(replay, arity != NULL, "projected metadata key");
      fol_fold_model_begin(replay->folds + replay->fold_count++, op,
                           strtoull(arity + 1, NULL, 10) != 0);
    } else if (!strncmp(k, "tptp.function.", 14) ||
               !strncmp(k, "tptp.object.", 12) ||
               !strncmp(k, "tptp.predicate.", 15) ||
               !strncmp(k, "tptp.formula.", 13) ||
               !strncmp(k, "tptp.typing.", 12) ||
               !strncmp(k, "tptp.distinct.", 14) || !strcmp(k, "tptp.inU") ||
               !strcmp(k, "tptp.refutation_guard") ||
               !strcmp(k, "tptp.conjecture") ||
               !strcmp(k, "tptp.domain_nonempty")) {
      if(strcmp(k,"tptp.refutation_guard") && !tptp_preprocess_needed(&options,op))continue;
      unsigned mask = 2;
      if (!strncmp(k, "tptp.predicate.", 15))
        mask = strtoull(k + 15, NULL, 10) ? 2 : 0;
      if (!strncmp(k, "tptp.function.", 14))
        mask = strtoull(k + 14, NULL, 10) ? 2 : 0;
      if (!strncmp(k, "tptp.object.", 12))mask=0;
      fol_fold_binder_begin(replay->folds + replay->fold_count++, op, mask);
    }
  }
  free(needed);free(clause_only);
  fol_fold_model_begin(replay->folds + replay->fold_count++, replay->toU, true);
  if(replay->use_extra_model)fol_fold_model_begin(replay->folds + replay->fold_count++,replay->C,true);
  return stats;
}
/* Replay in source order, releasing each stored clause after its last use.
 * The final finish() call must remain inside certificate recording. */
static void replay_records(Replay *replay, Ir *ir) {
  IrNode *ending = ir->records[ir->record_count - 1];
  proof_recipes_observe_builds(replay_callback_recipe_cost);
  if(replay->use_extra_model) {
    model_update_init();
    fol_fold_model_begin(replay->folds+replay->fold_count++,model_update_operator(),true);
  }
  signed_begin();
  proof_recipes_add_constructor(signed_filter(true));
  for (size_t i = 1; i + 1 < ir->record_count; ++i) {
    replay->current_record = i;
    IrNode *n = ir->records[i];
    if (ir_is(n, "signature", 4)) {
      replay_require(replay, !replay->step_count, "signature after proof steps");
      replay_signature(replay, n);
    } else if (n == replay->conjecture_record) {
      replay_require(replay, n->args[2]->args[2] == ending->args[0],
              "conjecture refutation reference");
    } else {
      replay_prove_step(replay, n);
      if (replay->last_use[n->args[0]->id] <= i && i + 2 < ir->record_count)
        replay_release_step(replay->steps + replay->step_count - 1);
    }
  }
  IrNode *last = ir->records[ir->record_count - 1];
  replay_require(replay, ir_is(last, "end", 1) && replay->step_count &&
              last->args[0] == replay->steps[replay->step_count - 1].name,
          "final step marker");
  (void)replay_finish(replay, replay->steps + replay->step_count - 1);
}
/* Release translator-owned state after the certificate is closed. */
static void replay_release(Replay *replay, Ir *ir) {
  replay_require(replay, !replay->bindings && !replay->masks && !replay->model_substitution &&
    !replay->active_split_guard && !replay->recipe_depth,"closed replay scopes");
  replay_clear_skolem_tuple(replay);
  for (size_t i = 0; i < replay->step_count; ++i) {
    replay_release_step(replay->steps + i);
    free(replay->steps[i].activation);
  }
  for (size_t i = 0; i < ir->record_count; ++i)
    free(replay->dependencies[i].ids);
  free(replay->dependencies);
  free(replay->last_use);
  free(replay->dependency_uses);
  free(replay->step_index);
  free(replay->binding_table);
  free(replay->steps);
  TermLayoutStats layout_stats = term_layout_stats(replay->layouts);
  if (replay->show_costs)
    fprintf(stderr,
            "Term layouts: %" PRIu64 " support nodes, %" PRIu64
            " cache hits, %" PRIu64 " cache misses, %" PRIu64
            " match nodes, %" PRIu64 " reused definitions; aliases: %" PRIu64
            " calls, %" PRIu64 " hits, %" PRIu64 " identity, %" PRIu64
            " folded\n",
            layout_stats.support_nodes, layout_stats.cache_hits,
            layout_stats.cache_misses, layout_stats.match_nodes,
            layout_stats.reused, replay->alias_calls, replay->alias_hits, replay->alias_identity,
            replay->alias_folded);
  term_layout_end(replay->layouts);
  free(replay->validated_objects);
  free(replay->introduced_symbols);
  free(replay->split_atoms.entries);
  free(replay->split_index);
  for (size_t i = 0; i < replay->alias_capacity; ++i)
    for (AliasInstance *e = replay->alias_table[i], *next; e; e = next) {
      next = e->next;
      free(e->values);
      free(e);
    }
  free(replay->alias_table);
  for (size_t i = 0; i < replay->decl_count; ++i) {
    if(replay->decls[i].component_bridge)theory_release(replay->decls[i].component_bridge);
    if(replay->decls[i].component_reverse)theory_release(replay->decls[i].component_reverse);
    for(size_t j=0;j<2;++j)if(replay->decls[i].component_transport[j])theory_release(replay->decls[i].component_transport[j]);
    free(replay->decls[i].layout);
  }
  free(replay->decls);
  free(replay->decl_symbols);
  replay_clear_normalization(replay);
  free(replay->normal_cache);
  free(replay->normal_touched);
  avatar_plan_free(&replay->avatar_schedule);
  ir_free(ir);
  free_theorem_metadata(&replay->metadata);
}

static void replay_report(Replay *replay,const TptpPreprocessStats *stats,uint64_t prep,
                          const SplitGuardStats *gs,const ExtraModelStats *extra_stats,bool raw) {
  fprintf(stderr, "Preparation: %" PRIu64 " kernel steps (%zu input clauses)\n",
          prep, stats->clauses);
  fprintf(stderr,
          "Replay: %" PRIu64
          " kernel steps (%zu Isinglass steps; includes %" PRIu64
          " new lemma steps)\n",
          record_proof_input_steps() - prep, replay->step_count, replay->recipe_steps);
  if (replay->show_costs) {
    fprintf(stderr,"Structural formulas: %llu records, %llu kernel steps; %llu steps in declined attempts\n",
      (unsigned long long)replay->structural_formula_records,(unsigned long long)replay->structural_formula_steps,
      (unsigned long long)replay->structural_formula_attempt_steps);
    fprintf(stderr,"Rewrite transport: %llu cached nodes, %llu hits\n",
      (unsigned long long)replay->motive_builds,(unsigned long long)replay->motive_hits);
    fprintf(stderr,"Skolem tuples: %llu blocks, %llu reused witnesses\n",
      (unsigned long long)replay->skolem_tuple_starts,(unsigned long long)replay->skolem_tuple_reuses);
    fprintf(stderr,"Clause paths: %llu unit resolutions, %llu visited branches\n",
      (unsigned long long)replay->clause_path_records,(unsigned long long)replay->clause_path_nodes);
    fprintf(stderr,"Continuation assumptions: %llu reused\n",
      (unsigned long long)replay->reused_continuation_assumptions);
    fprintf(stderr,"Assumption transport: %llu jump lemmas, %llu inclusions, %llu reused inclusions\n",
      (unsigned long long)replay->mask_jump_proofs,(unsigned long long)replay->mask_inclusion_proofs,
      (unsigned long long)replay->mask_inclusion_hits);
    fprintf(stderr,"Direct unit propagation: %llu clauses\n",
      (unsigned long long)replay->direct_unit_propagations);
    fprintf(stderr,"Prepared units: %llu applications; %llu unit continuations\n",
      (unsigned long long)replay->prepared_unit_applications,(unsigned long long)replay->unit_cut_applications);
    fprintf(stderr,"Transition prefixes: %llu lemmas; %llu uses\n",
      (unsigned long long)replay->unit_prefix_builds,(unsigned long long)replay->unit_prefix_uses);
    fprintf(stderr,"Clause regrouping: %llu records; %llu shared branches\n",
      (unsigned long long)replay->regrouped_clauses,(unsigned long long)replay->regrouped_shared_branches);
    fprintf(stderr,"Structural cases: %llu nodes\n",(unsigned long long)replay->structural_case_nodes);
    fprintf(stderr,"Component assumptions: %llu transported\n",(unsigned long long)replay->component_assumption_uses);
    fprintf(stderr,"Guarded units: %llu applications\n",(unsigned long long)replay->guarded_unit_propagations);
    if (replay->model_stats.terms)
      fprintf(stderr,
              "Branch substitutions: %llu terms, %llu facts, %llu cache hits; "
              "%llu kernel steps (included in replay)\n",
              (unsigned long long)replay->model_stats.terms,
              (unsigned long long)replay->model_stats.facts,
              (unsigned long long)replay->model_stats.hits,
              (unsigned long long)replay->model_stats.steps);

    uint64_t problem_preparation =
        stats->symbols + stats->model + stats->formulas + stats->cnf;
    fprintf(stderr,
            "Preparation detail: library %" PRIu64 ", symbol lemmas %" PRIu64
            ", model %" PRIu64 ", formulas %" PRIu64 ", CNF %" PRIu64
            " steps\n",
            prep - problem_preparation, stats->symbols, stats->model,
            stats->formulas, stats->cnf);
    fprintf(stderr,
            "Replay detail: library lemmas %" PRIu64 ", symbol lemmas %" PRIu64
            ", other replay %" PRIu64 " steps\n",
            replay->recipe_library_steps, replay->recipe_steps - replay->recipe_library_steps,
            record_proof_input_steps() - prep - replay->recipe_steps);
    fprintf(stderr,
            "Problem work excluding library: %" PRIu64 " kernel steps\n",
            problem_preparation + record_proof_input_steps() - prep -
                replay->recipe_library_steps);
  }
  if (replay->split_count) {
    fprintf(stderr, "AVATAR: %zu component definitions (%" PRIu64
                    " steps), first-order/bridges %" PRIu64
                    " steps, propositional %" PRIu64 " steps (%zu records)\n",
            replay->split_count, replay->split_definition_steps, replay->split_first_order_steps,
            replay->split_propositional_steps, replay->split_propositional_count);
    fprintf(stderr, "Split assumptions: %zu mixed clauses, %zu sets (%zu reused), "
                    "%zu subset bridges (%zu reused)\n", replay->mixed_count,
            gs->sets, gs->intern_hits, gs->inclusions, gs->inclusion_hits);
  }
  if (replay->native_equalities)
    fprintf(stderr,
            "Equality rewriting: %" PRIu64 " native rewrites; %" PRIu64
            " unit requests, %" PRIu64 " cache hits; %" PRIu64
            " fallback lemma steps, %" PRIu64 " unit discharge steps\n",
            replay->native_rewrites, extra_stats->units, extra_stats->hits,
            extra_stats->preparation, extra_stats->applications);
  if(replay->use_extra_model)fprintf(stderr,"Model agreement: %" PRIu64 " symbol lemmas, %" PRIu64 " cached applications\n",extra_stats->agreements,extra_stats->agreement_hits);
  if(replay->use_extra_model)fprintf(stderr,"Parameter transport: %" PRIu64 " bodies, %" PRIu64 " cached nodes, %" PRIu64 " cache hits; representation %" PRIu64 " steps, bridges %" PRIu64 " steps\n",
      extra_stats->parameters,extra_stats->parameter_nodes,extra_stats->parameter_hits,
      extra_stats->parameter_setup,extra_stats->parameter_transport);
  if(replay->use_extra_model)fprintf(stderr,"Model boundaries: %" PRIu64 " AVATAR entries (%" PRIu64 " steps), contradiction discharge %" PRIu64 " steps\n",replay->branch_entries,replay->branch_entry_steps,replay->branch_exit_steps);
  fprintf(stderr, "Certificate: %" PRIu64 " kernel steps%s\n",
          record_proof_steps(), raw ? " (raw)" : "");
}

TptpReplayOptions tptp_replay_defaults(void) {
  return (TptpReplayOptions){.native_equalities=true,.avatar=TPTP_AVATAR_AUTO,
    .proof_depth_limit=4096,.match_budget=4194304,.boolean_budget=1048576,
    .sharing_budget=0};
}
int tptp_replay(const char *challenge,const char *ir_path,const char *certificate,
               const TptpReplayOptions *options) {
  theory_require(options!=NULL,"TPTP replay options");
  Replay state={.current_step="header",.restrict_avatar=true,
    .show_costs=options->show_costs,.native_equalities=options->native_equalities,
    .proof_depth_limit=options->proof_depth_limit,.match_budget=options->match_budget,
    .boolean_budget=options->boolean_budget,.sharing_budget=options->sharing_budget};
  Replay *replay=&state;
  replay_callbacks_begin(replay);
  replay_require(replay, options->proof_depth_limit && options->match_budget &&
    options->boolean_budget && options->sharing_budget<=SIZE_MAX/2,"invalid replay budgets");
  switch(options->avatar) {
  case TPTP_AVATAR_AUTO: replay->automatic_avatar=true;break;
  case TPTP_AVATAR_CLAUSE: break;
  case TPTP_AVATAR_GUARD:
    replay->use_extra_model=replay->use_split_model=true;break;
  case TPTP_AVATAR_BASELINE:
    replay->use_extra_model=replay->use_split_model=true;
    replay->restrict_avatar=false;break;
  case TPTP_AVATAR_PASSIVE: replay->use_extra_model=true;replay->restrict_avatar=false;break;
  default: replay_require(replay,false,"unknown AVATAR mode");
  }
  fol_equal_set_budget(replay->match_budget);
  boolean_set_default_budget(replay->boolean_budget);
  boolean_set_depth_limit(replay->proof_depth_limit);
  FILE *f = cli_fopen(challenge, "rb");
  if (!f) {
    replay_callbacks_end(replay);
    free_theorem_metadata(&replay->metadata);
    return 1;
  }
  replay_require(replay, prover_state_load(f, &replay->metadata, AXIOMS_QUANTIFIERS) && !fclose(f),
          "load challenge");
  f = cli_fopen(ir_path, "rb");
  if (!f) {
    replay_callbacks_end(replay);
    free_theorem_metadata(&replay->metadata);
    return 1;
  }
  Ir ir = ir_read(f, ir_path);
  tptp_proof_forms(&ir, replay->proof_depth_limit);
  replay_require(replay, !fclose(f), "close IR");
  FILE *out = cli_fopen(certificate, "wb");
  if (!out) {
    ir_free(&ir);
    free_theorem_metadata(&replay->metadata);
    replay_callbacks_end(replay);
    return 1;
  }
  replay_plan(replay, &ir);
  replay_require(replay, options->raw ? record_proof_begin_raw(out) : record_proof_begin(out),
          "start proof recording");
  TptpPreprocessStats stats = replay_prepare(replay, &ir);
  uint64_t prep = record_proof_input_steps();
  replay_records(replay, &ir);
  SplitGuardStats gs = {0};
  if (replay->split_guards) {
    gs = split_guards_stats(replay->split_guards);
    split_guards_end(replay->split_guards);
  }
  ExtraModelStats extra_stats=replay->branch_model_stats;
  if(replay->extra_model) {ExtraModelStats ms=extra_model_stats(replay->extra_model);extra_stats.agreements+=ms.agreements;extra_stats.agreement_hits+=ms.agreement_hits;extra_stats.units+=ms.units;extra_stats.hits+=ms.hits;extra_stats.preparation+=ms.preparation;extra_stats.applications+=ms.applications;
    extra_stats.parameters+=ms.parameters;
    extra_stats.parameter_nodes+=ms.parameter_nodes;
    extra_stats.parameter_hits+=ms.parameter_hits;
    extra_stats.parameter_setup+=ms.parameter_setup;
    extra_stats.parameter_transport+=ms.parameter_transport;
    extra_model_end(replay->extra_model);}
  model_update_end();
  signed_end();
  while (replay->fold_count)
    fol_fold_end(replay->folds + --replay->fold_count);
  free(replay->folds);
  definitions_end(replay->definitions);
  proof_recipes_observe_builds(NULL);
  proof_recipes_end();
  proof_cache_end();
  replay_require(replay, record_proof_end() && !fclose(out), "write certificate");
  replay_report(replay,&stats,prep,&gs,&extra_stats,options->raw);
  replay_release(replay, &ir);
  replay_callbacks_end(replay);
  return 0;
}