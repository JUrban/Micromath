/* Small, proof-producing abelian-group normalization. Only Add/Neg/Sub and
 * toInt are opened. Other integer-valued terms remain atoms. */
static bool group_head(Symbol s,Symbol op,ThmBody *out) {
  if (s==op) { *out=app(s,op); return true; }
  Theorem d=s>Y?theory_node(s).definition:0;
  if (!d || get_thm(d)->f!=op) return false;
  *out=*get_thm(d); return true;
}
static Theorem group_normal(Symbol value);
static Theorem group_closed_derive(Symbol op,Symbol a,Symbol b,Symbol unused) {
  (void)unused;return known_integer_normalized(term(op,a,b));
}
static Theorem group_closed(Symbol value) {
  if (value==boolean.False) return normal_zero(to_int,integer,int_zero());
  ThmBody h=*get_thm(theory_node(value).definition);
  Symbol ops[]={to_int,to_nat,require_integer_neg(state),require_integer_add(state),require_integer_sub(state),require_integer_min(state),require_integer_max(state),require_integer_mul(state)};
  for (size_t j=0;j<sizeof(ops)/sizeof(*ops);++j) if (value==ops[j]) { h=app(value,value);break; }
  if (h.f==require_successor(state)) return known_integer_normalized(value);
  const ProofRecipe r={.name="arithmetic closed result normalization.v1",.arity=3,.equation=true,.parameter=h.f,.derive_for=group_closed_derive};
  return proof_recipe_apply(&r,h.x,h.y,Y);
}
static Theorem group_zero(Symbol value,bool left) {
  Theorem t=exact_arithmetic(left?"int-add-zero-left":"int-add-zero-right",value,value);
  return proof_trans(t,group_closed(value));
}
static Symbol group_key(Symbol value,bool *negative) {
  ThmBody h; *negative=group_head(value,require_integer_neg(state),&h);
  return *negative?h.x:value;
}
/* Insert one signed atom into a right-associated, sorted sum. */
static Theorem group_insert(Symbol atom,Symbol sum) {
  Symbol add=require_integer_add(state);
  if (atom==boolean.False) return group_zero(sum,true);
  if (sum==boolean.False) return group_zero(atom,false);
  ThmBody h;bool nested=group_head(sum,add,&h);
  Symbol head=nested?h.x:sum,tail=nested?h.y:boolean.False;
  bool an,hn;Symbol ak=group_key(atom,&an),hk=group_key(head,&hn);
  if (ak==hk && an!=hn) {
    Theorem cancel=exact_arithmetic("int-add-neg",ak,ak);
    if (an) cancel=proof_trans(sum_commute(atom,head),cancel);
    if (!nested) return cancel;
    Theorem t=proof_symm(sum_associate(atom,head,tail));
    t=proof_trans(t,proof_congruence(add,cancel,proof_refl(tail)));
    return proof_trans(t,group_zero(tail,true));
  }
  if (ak<hk || (ak==hk && an<=hn)) return proof_refl(term(add,atom,sum));
  if (!nested) return sum_commute(atom,head);
  Theorem t=proof_symm(sum_associate(atom,head,tail));
  t=proof_trans(t,proof_congruence(add,sum_commute(atom,head),proof_refl(tail)));
  t=proof_trans(t,sum_associate(head,atom,tail));
  Theorem rest=group_insert(atom,tail);
  t=proof_trans(t,proof_congruence(add,proof_refl(head),rest));
  if (get_thm(rest)->f==boolean.False) t=proof_trans(t,group_zero(head,false));
  return t;
}
static Theorem group_merge(Symbol a,Symbol b) {
  Symbol add=require_integer_add(state);ThmBody h;
  if (a==boolean.False) return group_zero(b,true);
  if (b==boolean.False) return group_zero(a,false);
  if (!group_head(a,add,&h)) return group_insert(a,b);
  Theorem t=sum_associate(h.x,h.y,b),rest=group_merge(h.y,b);
  t=proof_trans(t,proof_congruence(add,proof_refl(h.x),rest));
  return proof_trans(t,group_insert(h.x,get_thm(rest)->f));
}
static Theorem group_negative(Symbol value) {
  Symbol add=require_integer_add(state),minus=require_integer_neg(state);ThmBody h;
  if (value==boolean.False) return exact_arithmetic("int-neg-zero",X,Y);
  if (group_head(value,minus,&h))
    return proof_trans(exact_arithmetic("int-neg-involution",h.x,h.x),group_closed(h.x));
  if (!group_head(value,add,&h)) return proof_refl(un(minus,value));
  Theorem t=negated_sum(h.x,h.y),a=group_negative(h.x),b=group_negative(h.y);
  t=proof_trans(t,proof_congruence(add,a,b));
  return proof_trans(t,group_merge(get_thm(a)->f,get_thm(b)->f));
}
static Theorem group_input(Symbol value) {
  /* Produce N(value)=normal(value), including arbitrary formal atoms. */
  ThmBody h;
  if (value<=Y || !theory_node(value).definition ||
      group_head(value,boolean.P0,&h) || group_head(value,boolean.P1,&h))
    return proof_refl(un(to_int,value));
  if (group_head(value,to_int,&h))
    return proof_trans(exact_arithmetic("to-int-idempotent",h.x,h.x),group_normal(value));
  Symbol total[]={to_nat,require_integer_neg(state),require_integer_add(state),require_integer_sub(state),require_integer_min(state),require_integer_max(state),require_integer_mul(state)};
  for(size_t j=0;j<sizeof(total)/sizeof(*total);++j)
    if(group_head(value,total[j],&h)) return proof_trans(group_closed(value),group_normal(value));
  if(value==boolean.False || (group_head(value,require_successor(state),&h) && h.x==boolean.False))
    return proof_trans(group_closed(value),group_normal(value));
  return proof_refl(un(to_int,value));
}
static bool group_atom(Symbol value) {
  ThmBody h;
  if (group_head(value,to_int,&h)) {
    return h.x<=Y || group_head(h.x,boolean.P0,&h) || group_head(h.x,boolean.P1,&h);
  }
  return group_head(value,to_nat,&h);
}
static bool group_signed_atom(Symbol value) {
  ThmBody h;
  return group_atom(value) || (group_head(value,require_integer_neg(state),&h) && group_atom(h.x));
}
static bool group_canonical(Symbol value) {
  if (value==boolean.False || group_signed_atom(value)) return true;
  ThmBody h,next;Symbol add=require_integer_add(state);
  if (!group_head(value,add,&h) || !group_signed_atom(h.x) || h.y==boolean.False || !group_canonical(h.y)) return false;
  Symbol head=group_head(h.y,add,&next)?next.x:h.y;bool an,bn;
  Symbol a=group_key(h.x,&an),b=group_key(head,&bn);
  return a<b || (a==b && an==bn);
}
static Theorem group_normal(Symbol value) {
  if (group_canonical(value)) return proof_refl(value);
  Symbol add=require_integer_add(state),minus=require_integer_neg(state),sub=require_integer_sub(state);ThmBody h;
  if (group_head(value,sub,&h)) {
    /* A bare Sub can already be its defining Add expression. Normalize its
     * inputs explicitly rather than recursively reopening the same symbol. */
    Theorem t=opened(sub,h.x,h.y),a=group_input(h.x),b=group_input(h.y);
    Theorem negative=proof_congruence(minus,b,b);
    negative=proof_trans(negative,group_negative(get_thm(b)->f));
    t=proof_trans(t,proof_congruence(add,a,negative));
    return proof_trans(t,group_merge(get_thm(a)->f,get_thm(negative)->f));
  }
  if (group_head(value,add,&h)) {
    Theorem t=proof_symm(normalized_argument(add,un(to_int,h.x),h.y,true));
    t=proof_trans(proof_symm(normalized_argument(add,h.x,h.y,false)),t);
    Theorem a=group_input(h.x),b=group_input(h.y);
    t=proof_trans(t,proof_congruence(add,a,b));
    return proof_trans(t,group_merge(get_thm(a)->f,get_thm(b)->f));
  }
  if (group_head(value,minus,&h)) {
    Theorem t=proof_symm(normalized_unary(minus,h.x)),a=group_input(h.x);
    t=proof_trans(t,proof_congruence(minus,a,a));
    return proof_trans(t,group_negative(get_thm(a)->f));
  }
  if (group_head(value,to_int,&h)) return group_input(h.x);
  return proof_refl(value);
}
static Theorem group_equal(Symbol a,Symbol b) {
  Theorem first=group_normal(a),second=group_normal(b);
  if (get_thm(first)->f!=get_thm(second)->f) {
    fprintf(stderr,"Group normal forms disagree for %llu and %llu\n",(unsigned long long)a,(unsigned long long)b);
    print_thm(first);print_thm(second);
  }
  return proof_trans(first,proof_symm(second));
}
