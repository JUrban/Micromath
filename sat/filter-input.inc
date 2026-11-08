/* Scalar global facts do not require filter objects. Conversion is cached
 * only when an actual filter-context proof requests a global fact. */
static uint64_t input_converted, input_removed, input_direct, global_direct, input_prepare_steps, global_recipes;
static Theorem foperator(Filter *f) {
  if(f->signed_form) return f->signed_form;
  bool negative=f->literal && (f->literal_index&1);
  Symbol p=negative ? filter_literals[f->literal_index^1]->p : f->p;
  if(negative) {
    Theorem op=proof_app(signed_filter(true),Y,p);
    if(get_thm(op)->out!=f->s) {
      Theorem swapped=proof_trans(fview(f,false),
          proof_equation(proof_instantiate(boolean.commutative,f->p,Y)));
      op=proof_as_application(proof_trans(swapped,proof_symm(proof_expand(signed_filter(true),Y,p))),
                              signed_filter(true),Y,p);
    }
    f->signed_form=theory_retain(op);
  }
  else {
    Theorem swap=proof_equation(proof_instantiate(boolean.commutative,p,Y));
    f->signed_form=theory_retain(proof_as_application(
        proof_trans(fview(f,false),swap),boolean.And,Y,p));
  }
  theory_require(get_thm(f->signed_form)->out==f->s,"signed filter operator view");
  return f->signed_form;
}
/* A gated fixed point implies the ordinary signed literal. Cache this per
 * literal, so bridges never expand the CNF formula or the context mask. */
static Theorem fembed_signed(Filter *f) {
  if(!f->signed_idempotent) {
    bool negative=f->literal_index&1;
    Filter *p=filter_literals[f->literal_index & ~(size_t)1];
    f->signed_idempotent=theory_retain(embed_apply(negative?EMBED_NEGATIVE_SIGNED:EMBED_POSITIVE_SIGNED,p,negative?f:NULL));
  }
  return f->signed_idempotent;
}
static Theorem fto_signed(Filter *f,Symbol mask,Theorem fact) {
  if(f->plain) {
    Filter *p=filter_literals[f->literal_index & ~(size_t)1]->plain;
    return fs1(fembed_signed(f),fact,f_unary_at(p,mask),fact);
  }
  Filter *p=(f->literal && (f->literal_index&1)) ? filter_literals[f->literal_index^1] : f;
  return fs1(foperator(f),proof_app(Y,X,mask),f_unary_at(p,mask),fact);
}
static Theorem ffrom_signed(Filter *f,Symbol mask,Theorem fact) {
  if(f->plain) {
    Filter *p=filter_literals[f->literal_index & ~(size_t)1]->plain;
    if(!f->embedded) {
      Theorem d=theory_define(f->plain->s,X,filter_cnf->s);
      Theorem form=fs1(f->plain->form,f_unary_at(f->plain,filter_cnf->s),fargument(filter_cnf,true),d);
      Theorem e=proof_trans(proof_equation(form),proof_congruence(boolean.And,proof_refl(f->plain->p),fview(filter_cnf,false)));
      Symbol atoms[]={filter_cnf->p,f->plain->p,Y};
      e=proof_trans(fview(f,false),proof_trans(boolean_equation(fa(f->p,Y),get_thm(e)->f,3,atoms),proof_symm(e)));
      f->embedded=theory_retain(proof_as_application(e,f->plain->s,X,filter_cnf->s));
    }
    /* This bridge is only requested at the global CNF mask. */
    theory_require(mask==filter_cnf->s,"global embedded bridge mask");
    Theorem op;
    if(f->literal_index&1) {
      Theorem e=proof_trans(fview(f->plain,false),proof_equation(proof_instantiate(boolean.commutative,f->plain->p,Y)));
      e=proof_trans(e,proof_symm(proof_expand(signed_filter(true),Y,p->p)));
      op=proof_as_application(e,signed_filter(true),Y,p->p);
    } else op=foperator(f->plain);
    Theorem plain=fs2(op,proof_app(Y,X,mask),f_unary_at(p,mask),fact);
    return fs2(f->embedded,fargument(filter_cnf,false),fcnf(filter_cnf),plain);
  }
  Filter *p=(f->literal && (f->literal_index&1)) ? filter_literals[f->literal_index^1] : f;
  return fs2(foperator(f),proof_app(Y,X,mask),f_unary_at(p,mask),fact);
}
static Theorem flift_global(int64_t lit,Theorem fact) {
  if(!filter_cnf) filter_cnf=flift(cnf);
  Filter *f=fliteral(lit);
  Theorem cp=proof_app(cnf,boolean.P0,boolean.P1);
  Theorem vp=proof_app(atom_value(lit),boolean.P0,boolean.P1);
  Theorem lifted=fs1(fact,cp,vp,cp);
  Theorem weak=signed_weaken(lifted,filter_cnf->form);
  Theorem result=ffrom_signed(f,filter_cnf->s,weak);
  fdrop(f); return result;
}
static Theorem fglobal_law(size_t k) {
  if(filter_global_laws[k]) return filter_global_laws[k];
  int64_t lit=(int64_t)(k/2+1)*(k&1 ? -1 : 1);
  if(global[k^1]) filter_global_laws[k]=theory_retain(flift_global(lit,global[k^1]));
  else {
    theory_require(filter_globals[k]!=NULL,"known global filter fact");
    filter_global_laws[k]=theory_retain(forientation(filter_globals[k],lit)->law);
  }
  return filter_global_laws[k];
}
static Theorem fglobal_signed(size_t k) {
  if(global[k^1]) return global[k^1];
  int64_t lit=(int64_t)(k/2+1)*(k&1 ? -1 : 1);
  Filter *f=fliteral(lit);
  Theorem fact=fto_signed(f,filter_cnf->s,fglobal_law(k));
  Symbol pair=term(boolean.Pair,X,Y);
  Theorem a=proof_app(boolean.P0,pair,boolean.True), b=proof_app(boolean.P1,pair,boolean.True);
  Theorem cp=fs2(theory_define(cnf,boolean.P0,boolean.P1),a,b,proof_refl(cnf));
  Theorem vp=fs2(theory_define(atom_value(lit),boolean.P0,boolean.P1),a,b,proof_refl(atom_value(lit)));
  Theorem cf=fs2(filter_cnf->form,cp,proof_app(Y,pair,boolean.True),proof_instantiate(boolean.identity,cnf,Y));
  global[k^1]=theory_retain(fs1(fact,cf,vp,cf));
  fdrop(f); return global[k^1];
}
/* Direct global UP on an original clause. The fixed global cutoff prevents
 * later learned units from changing a deferred recipe's historical trace. */
static Theorem finput_propagate(Clause *c,int64_t output) {
  size_t saved_round=round_id, undo=filter_undo_size;
  Symbol saved_environment=environment;
  Theorem saved_app=environment_app;
  ++filter_context_depth; ++round_id;
  environment=cnf; environment_app=0;
  for(size_t i=0;i<c->literals.n;++i) {
    int64_t lit=c->literals.v[i];
    if(!constant_literal(lit) && lit!=output) {
      theory_require(fglobal_known(key(-lit)),"global input reduction premise");
      fset_local(key(lit),fglobal_signed(key(-lit)));
    }
  }
  Theorem result=propagate(c,output);
  fcontext_restore(undo); --filter_context_depth; round_id=saved_round;
  environment=saved_environment; environment_app=saved_app;
  return result;
}
static void *finput_grow(void *data,size_t *capacity,size_t element_size) {
  size_t next=*capacity ? 2 * *capacity : 8;
  theory_require(next>*capacity && next<=SIZE_MAX/element_size,"global replay capacity");
  void *more=realloc(data,next*element_size);
  theory_require(more!=NULL,"global replay allocation"); *capacity=next; return more;
}
typedef struct { Clause *clause; int64_t output; } GlobalStep;
typedef struct { Clause *clause; Numbers hints; size_t at; int64_t goal; } GlobalFrame;
static bool fglobal_rup(Reader *r,Clause *c,Numbers hints) {
  filter_global_cutoff=c->id;
  if(!cnf_false && c->literals.n>1) return false;
  /* Trace activity is checked now, including redundant trailing hints. Saved
   * recipe references were checked at declaration and are physically pinned. */
  for(size_t i=0;i<hints.n;++i) {
    Clause *u=lookup(hints.v[i]);
    if(!u || !u->active || u==c) fail(r,"unknown, deleted, or self-referencing hint");
  }
  if(cnf_false) return true;
  int64_t target=c->literals.n ? c->literals.v[0] : 0;
  bool already=target && fglobal_known(key(target));
  size_t saved_round=round_id,undo=filter_undo_size;
  ++filter_context_depth; ++round_id;
  GlobalStep *steps=NULL; size_t count=0,capacity=0;
  GlobalFrame *frames=alloc(1,sizeof(*frames)); size_t depth=1,frame_capacity=1;
  GlobalStep *recipes=NULL; size_t recipe_count=0,recipe_capacity=0;
  frames[0]=(GlobalFrame){c,hints,0,target};
  bool done=already,possible=true;
  while(depth && !done && possible) {
    GlobalFrame *frame=frames+depth-1;
    if(frame->at==frame->hints.n) { possible=false; break; }
    Clause *u=lookup(frame->hints.v[frame->at++]);
    theory_require(u && u!=frame->clause,"saved global RUP reference");
    bool satisfied=false,multiple=false; int64_t out=0;
    for(size_t j=0;j<u->literals.n;++j) {
      int64_t lit=u->literals.v[j];
      if(lit==INT64_MIN || (lit && (epoch[key(-lit)]==round_id || fglobal_known(key(lit))))) {
        satisfied=true; break;
      }
      if(lit && epoch[key(lit)]!=round_id && !fglobal_known(key(-lit))) {
        multiple|=out && out!=lit; out=lit;
      }
    }
    if(satisfied) continue;
    if(!multiple && u->deferred.n) {
      if(depth==frame_capacity) frames=finput_grow(frames,&frame_capacity,sizeof(*frames));
      if(recipe_count==recipe_capacity) recipes=finput_grow(recipes,&recipe_capacity,sizeof(*recipes));
      recipes[recipe_count++]=(GlobalStep){u,out};
      frames[depth++]=(GlobalFrame){u,u->deferred,0,out};
      continue;
    }
    if(multiple || !u->nodes || (!u->absorption && !u->truth)) { possible=false; continue; }
    if(count==capacity) steps=finput_grow(steps,&capacity,sizeof(*steps));
    steps[count++]=(GlobalStep){u,out};
    if(out) fset_local(key(-out),0);
    done=!out || out==target;
    while(!done && depth>1 && out==frames[depth-1].goal) --depth;
  }
  free(frames);
  fcontext_restore(undo); --filter_context_depth; round_id=saved_round;
  if(!possible || !done) { free(steps); free(recipes); return false; }
  ScratchMark mark=theory_scratch_mark();
  Symbol saved_environment=environment; Theorem saved_app=environment_app;
  ++filter_context_depth; ++round_id;
  environment=cnf; environment_app=0;
  Theorem result=already ? fglobal_signed(key(target)) : 0;
  bool conflict=false;
  for(size_t i=0;i<count;++i) {
    Clause *u=steps[i].clause; int64_t out=steps[i].output;
    for(size_t j=0;j<u->literals.n;++j) {
      int64_t lit=u->literals.v[j];
      if(lit && lit!=out && epoch[key(lit)]!=round_id)
        fset_local(key(lit),fglobal_signed(key(-lit)));
    }
    Theorem fact=propagate(u,out);
    if(!out) { result=fact; conflict=true; ++conflict_count; }
    else {
      fset_local(key(-out),fact); ++unit_count;
      if(out==target) result=fact;
    }
  }
  theory_require(result!=0,"direct global RUP result");
  fcontext_restore(undo); --filter_context_depth; round_id=saved_round;
  environment=saved_environment; environment_app=saved_app;
  if(conflict) { theory_release(cnf_false); cnf_false=theory_retain(result); }
  else {
    if(!c->nodes) build_clause(c,c->literals,0);
    c->absorption=theory_retain(result);
    size_t k=key(target);
    if(!global[k^1]) { global[k^1]=theory_retain(result); filter_global_ids[k]=c->id; }
    if(fglobal_known(k^1)) (void)fglobal_signed(k^1);
    learn_global(c);
  }
  /* Drop inner recipes first, so deletion cleanup also avoids C recursion. */
  global_recipes+=recipe_count;
  while(recipe_count) {
    GlobalStep step=recipes[--recipe_count]; flazy_global(step.clause,step.output);
  }
  free(steps); free(recipes);
  ++global_direct;
  theory_scratch_reset(mark); return true;
}

/* Application-form conversion: pack the remaining negative literals once,
 * then carry that mask through the original signed source tree. Each internal
 * node uses a fixed local join; no expanded De Morgan equality tree is built. */
static Theorem finput_false(Clause *c,size_t at,Theorem mask) {
  Node *n=c->nodes+at;
  if(n->left==SIZE_MAX) {
    int64_t lit=n->index==SIZE_MAX ? 0 : c->literals.v[n->index];
    if(!lit) return signed_false(filter_mask);
    theory_require(lit!=INT64_MIN,"non-tautological input use");
    if(fglobal_known(key(-lit))) {
      Theorem cp=proof_app(cnf,boolean.P0,boolean.P1), vp=proof_app(n->symbol,boolean.P0,boolean.P1);
      return signed_weaken(fs1(fglobal_signed(key(-lit)),cp,vp,cp),mask);
    }
    Filter *f=fliteral(-lit);
    Theorem result=fto_signed(f,filter_mask,fevaluate(f));
    fdrop(f); return result;
  }
  Theorem left=finput_false(c,n->left,mask), right=finput_false(c,n->right,mask);
  Theorem def=fs1(n->definition,proof_app(c->nodes[n->left].symbol,boolean.P0,boolean.P1),
                  proof_app(c->nodes[n->right].symbol,boolean.P0,boolean.P1),
                  proof_app(n->symbol,boolean.P0,boolean.P1));
  return signed_join(n->signs,def,left,right,NULL);
}
typedef struct { Filter *tree; Theorem lifted, unary, negative; } InputPacked;
/* Pack and prove falsity together. A child certificate is transported through
 * its parent's absorption in two substitutions; the signed node is joined
 * locally. There is no separate expanded complement of the source tree. */
static InputPacked finput_pack(Clause *c,size_t at) {
  Node n=c->nodes[at]; InputPacked out={0};
  out.lifted=proof_app(n.symbol,boolean.P0,boolean.P1);
  out.unary=fs2(out.lifted,boolean.p0_unary,boolean.p1_unary,out.lifted);
  if(n.left==SIZE_MAX) {
    int64_t lit=n.index==SIZE_MAX ? 0 : c->literals.v[n.index];
    out.tree=fliteral(fneg(lit));
    if(!lit) out.negative=signed_false(out.tree->s);
    else {
      if(out.tree->plain) (void)fembed_signed(out.tree);
      else if(!out.tree->signed_idempotent)
        out.tree->signed_idempotent=theory_retain(signed_block(foperator(out.tree)));
      out.negative=out.tree->signed_idempotent;
    }
    return out;
  }
  InputPacked l=finput_pack(c,n.left), r=finput_pack(c,n.right);
  out.tree=fcompose(l.tree,r.tree);
  Theorem x=fargument(out.tree,false), la=fsplit(out.tree,0), ra=fsplit(out.tree,1);
  Theorem left=fs1(l.negative,la,fs2(l.unary,x,x,l.unary),la);
  Theorem right=fs1(r.negative,ra,fs2(r.unary,x,x,r.unary),ra);
  Theorem def=fs1(n.definition,l.lifted,r.lifted,out.lifted);
  out.negative=signed_join(n.signs,def,left,right,NULL);
  fdrop(l.tree); fdrop(r.tree);
  return out;
}
static bool finput_distinct(Clause *c) {
  size_t cap=1;
  while(cap<2*c->literals.n+1) cap*=2;
  Symbol *seen=alloc(cap,sizeof(*seen)); bool distinct=true;
  for(size_t i=0;i<c->literals.n;++i) {
    Symbol s=filter_literals[key(fneg(c->literals.v[i]))]->s;
    size_t at=hash(s)&(cap-1);
    while(seen[at] && seen[at]!=s) at=(at+1)&(cap-1);
    if(seen[at]) { distinct=false; break; }
    seen[at]=s;
  }
  free(seen); return distinct;
}
static void finput_packed(Clause *c) {
  InputPacked source=finput_pack(c,c->root);
  struct FilterClause *fc=alloc(1,sizeof(*fc)); c->filtered=fc;
  Theorem denied,mask;
  if(filter_embed && !source.tree->constants && finput_distinct(c)) {
    fc->tree=fhold(source.tree); denied=source.negative;
    mask=fs1(filter_cnf->form,f_unary_at(filter_cnf,fc->tree->s),fargument(fc->tree,true),fcnf(fc->tree));
    /* A non-CNF root must be factored in operator form in either direction. */
    fc->target_layout=true;
  } else {
    fc->tree=fcompose(filter_cnf,source.tree);
    Theorem x=fargument(fc->tree,false), tail=fsplit(fc->tree,1);
    denied=fs1(source.negative,tail,fs2(source.unary,x,x,source.unary),tail);
    mask=fs1(filter_cnf->form,f_unary_at(filter_cnf,source.tree->s),
                   proof_app(Y,X,source.tree->s),fc->tree->definition);
  }
  Theorem premise;
  if(c->truth) {
    Theorem truth=fs1(c->truth,proof_app(X,boolean.P0,boolean.P1),proof_app(Y,boolean.P0,boolean.P1),
                      proof_app(boolean.True,boolean.P0,boolean.P1));
    truth=fs2(source.lifted,proof_refl(boolean.P0),proof_refl(boolean.P1),truth);
    premise=signed_truth(fc->tree->s,truth);
  } else {
    Theorem cp=proof_app(cnf,boolean.P0,boolean.P1);
    premise=signed_weaken(fs1(c->absorption,cp,source.lifted,cp),mask);
  }
  fc->zero=theory_retain(contradiction(premise,denied,c->nodes[c->root].negative));
  findex(fc); fdrop(source.tree);
}
static void finput_prepare(Clause *c) {
  uint64_t start=record_proof_input_steps();
  ScratchMark mark=theory_scratch_mark();
  /* Use only globals available at EVERY original use of this clause. A later
   * lazy replay can revisit an older context after this certificate is cached. */
  uint64_t saved_cutoff=filter_global_cutoff;
  if(c->first_proof_use && c->first_proof_use<filter_global_cutoff)
    filter_global_cutoff=c->first_proof_use;
  Numbers residual={.v=alloc(c->literals.n,sizeof(int64_t))};
  uint64_t *goals=alloc(c->goal_words,sizeof(*goals));
  for(size_t i=0;i<c->literals.n;++i) {
    int64_t lit=c->literals.v[i];
    if(!lit || (lit!=INT64_MIN && fglobal_known(key(-lit)))) { ++input_removed; continue; }
    if(c->goal_bits && (c->goal_bits[i/64]&(UINT64_C(1)<<(i%64))))
      goals[residual.n/64]|=UINT64_C(1)<<(residual.n%64);
    residual.v[residual.n++]=lit;
  }
  if(!filter_cnf) filter_cnf=flift(cnf);
  if(residual.n==c->literals.n) {
    finput_packed(c); free(residual.v); free(goals);
    filter_global_cutoff=saved_cutoff;
    ++input_converted; input_prepare_steps+=record_proof_input_steps()-start;
    theory_scratch_reset(mark); return;
  }
  Clause shortened=*c; shortened.literals=residual; shortened.goal_bits=goals;
  c->filtered=fcandidate(&shortened);
  free(residual.v); free(goals);
  size_t saved_round=round_id, undo=filter_undo_size;
  Symbol saved_mask=filter_mask;
  Theorem saved_projection=filter_projection,saved_base=filter_base;
  ++filter_context_depth; ++round_id;
  Filter *root=c->filtered->tree;
  filter_mask=root->s; filter_projection=proof_app(X,X,filter_mask); filter_base=0;
  if(c->filtered->small) {
    struct SmallClause *s=c->filtered->small; filter_base=s->cnf;
    for(size_t i=0;i<s->count;++i) fset_local(key(-s->literals[i]),s->assumptions[i]);
  } else if(root->left) {
    fassumptions(root->left,fsplit(root,0));
    fassumptions(root->right,fsplit(root,1));
  } else fassumptions(root,fidempotent(root));
  Theorem base=fto_signed(filter_cnf,filter_mask,filter_base);
  /* M=And(M,C) is also a valid weakening mask after commuting its arguments. */
  Theorem mask=proof_as_application(proof_trans(proof_equation(base),
      proof_equation(proof_instantiate(boolean.commutative,filter_mask,filter_cnf->p))),
      boolean.And,filter_cnf->p,filter_mask);
  Theorem denied=finput_false(c,c->root,mask), premise;
  Theorem cp=proof_app(cnf,boolean.P0,boolean.P1), sp=proof_app(c->symbol,boolean.P0,boolean.P1);
  if(c->truth) {
    Theorem truth=fs1(c->truth,proof_app(X,boolean.P0,boolean.P1),proof_app(Y,boolean.P0,boolean.P1),
                      proof_app(boolean.True,boolean.P0,boolean.P1));
    truth=fs2(sp,proof_refl(boolean.P0),proof_refl(boolean.P1),truth);
    premise=signed_truth(filter_mask,truth);
  } else premise=signed_weaken(fs1(c->absorption,cp,sp,cp),mask);
  c->filtered->zero=theory_retain(contradiction(premise,denied,c->nodes[c->root].negative));
  fcontext_restore(undo); --filter_context_depth; round_id=saved_round;
  filter_mask=saved_mask; filter_projection=saved_projection; filter_base=saved_base;
  filter_global_cutoff=saved_cutoff;
  ++input_converted; input_prepare_steps+=record_proof_input_steps()-start;
  theory_scratch_reset(mark);
}
static Theorem finput_use(Clause *c,int64_t output) {
  int64_t remaining=0; bool multiple=false;
  for(size_t i=0;i<c->literals.n;++i) {
    int64_t lit=c->literals.v[i];
    if(!lit || (lit!=INT64_MIN && fglobal_known(key(-lit)))) continue;
    multiple|=lit==INT64_MIN || (remaining && remaining!=lit); remaining=lit;
  }
  if(!multiple) {
    Theorem result=finput_propagate(c,remaining);
    ++input_direct;
    if(!remaining) {
      /* False=C lifted into the existing filter context. */
      Theorem cp=proof_app(cnf,boolean.P0,boolean.P1);
      Theorem zero=fs2(cp,proof_refl(boolean.P0),proof_refl(boolean.P1),
          fs1(result,proof_app(X,boolean.P0,boolean.P1),proof_app(Y,boolean.P0,boolean.P1),proof_app(boolean.False,boolean.P0,boolean.P1)));
      Theorem false_cnf=proof_rewrite_arguments(filter_cnf->form,proof_symm(zero),proof_refl(Y));
      false_cnf=proof_trans(proof_equation(false_cnf),flaw(FL_FALSE_LEFT,Y,Y,Y));
      return fclose_zero(filter_cnf,proof_symm(false_cnf));
    }
    if(!c->input_law || c->input_output!=remaining) {
      theory_release(c->input_law);
      c->input_law=theory_retain(flift_global(remaining,result)); c->input_output=remaining;
    }
    Theorem fact=fs1(c->input_law,filter_projection,filter_base,filter_base);
    if(output) { theory_require(output==remaining,"global residual output"); return fact; }
    Filter *opposite=fliteral(-remaining);
    Theorem other=fevaluate(opposite); fdrop(opposite);
    size_t k=key(remaining);
    return fpair_refute(k & ~(size_t)1,filter_mask,k&1 ? other : fact,k&1 ? fact : other);
  }
  finput_prepare(c); return 0;
}

static void finput_end(void) {
  size_t literals=0,facts=0;
  for(size_t k=0;k<2*nvars;++k) { literals+=filter_literals[k]!=NULL; facts+=filter_global_laws[k]!=0; }
  if(getenv("MICROMATH_FILTER_PROFILE"))
    fprintf(stderr,"Filter input conversions %llu; removed literals %llu; direct uses %llu; direct global RUP %llu; conversion steps %llu; literal filters %zu; global filter facts %zu; global recipes %llu\n",
      (unsigned long long)input_converted,(unsigned long long)input_removed,
      (unsigned long long)input_direct,(unsigned long long)global_direct,(unsigned long long)input_prepare_steps,literals,facts,(unsigned long long)global_recipes);
  input_converted=input_removed=input_direct=global_direct=input_prepare_steps=global_recipes=0;
}
