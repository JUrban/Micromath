/* Cost estimates affect reconstruction strategy only. Planning and selection
 * perform no kernel operations and retain no LRAT hint/literal history. */
enum SmallMode { SMALL_GENERIC, SMALL_LIGHT, SMALL_HEAVY, SMALL_AUTO };
static enum SmallMode small_policy;
typedef struct { uint64_t prefix,position[3]; } SmallDemand;
static SmallDemand *small_demand;
static uint64_t small_remaining[2],small_planned[2],small_choices[3];
static bool small_ternary_started;
static const char *small_mode_name(enum SmallMode mode) {
  static const char *names[]={"generic","light","heavy","auto"};
  return names[mode];
}
static void fsmall_policy_begin(void) {
  small_policy=SMALL_AUTO;
  if(!filter_optimized) { small_policy=SMALL_GENERIC; return; }
  const char *mode=getenv("MICROMATH_FILTER_SMALL");
  if(mode) {
    unsigned i=0;while(i<4 && strcmp(mode,small_mode_name(i))) ++i;
    theory_require(i<4,"MICROMATH_FILTER_SMALL must be auto, generic, light, or heavy");
    small_policy=i;
  }
  if(getenv("MICROMATH_FILTER_NO_SMALL"))small_policy=SMALL_GENERIC;
}
/* Exact eligibility for ordinary learned binary/ternary clauses. Inputs can
 * be shortened by historical globals, so their preparation is not forecast. */
static bool fsmall_plan_shape(Clause *c,int64_t v[3],size_t *active) {
  size_t n=c->literals.n;
  if(c->id<=initial_count || !c->needed || n<2 || n>3 || !c->goal_bits) return false;
  *active=0;
  for(size_t i=0;i<n;++i) {
    int64_t lit=c->literals.v[i];
    if(constant_literal(lit))return false;
    for(size_t j=0;j<i;++j)
      if((lit<0)==(c->literals.v[j]<0) && atom_value(lit)==atom_value(c->literals.v[j]))return false;
    if(c->goal_bits[0] & (UINT64_C(1)<<i))v[(*active)++]=lit;
  }
  if(*active<2 || (filter_lazy && c->proof_uses==1))return false;
  size_t at=*active;
  for(size_t i=0;i<n;++i)
    if(!(c->goal_bits[0] & (UINT64_C(1)<<i)))v[at++]=c->literals.v[i];
  return true;
}
static void fsmall_plan_record(Clause *c) {
  if(small_policy!=SMALL_AUTO || !filter_embed || c->small_counted)return;
  int64_t v[3];size_t active;
  if(!fsmall_plan_shape(c,v,&active))return;
  if(!small_demand)small_demand=alloc(2*nvars,sizeof(*small_demand));
  size_t n=c->literals.n;
  for(size_t i=0;i<n;++i) {
    SmallDemand *d=small_demand+key(-v[i]);
    ++d->prefix;if(n==3)++d->position[i];
  }
  ++small_remaining[n-2];++small_planned[n-2];c->small_counted=true;
}
static void fsmall_plan_forget(Clause *c) {
  if(!c->small_counted)return;
  int64_t v[3];size_t active;
  theory_require(fsmall_plan_shape(c,v,&active),"counted small clause shape");
  size_t n=c->literals.n;
  for(size_t i=0;i<n;++i) {
    SmallDemand *d=small_demand+key(-v[i]);
    theory_require(d->prefix && (n!=3 || d->position[i]),"small demand accounting");
    --d->prefix;if(n==3)--d->position[i];
  }
  theory_require(small_remaining[n-2]!=0,"small clause accounting");
  --small_remaining[n-2];c->small_counted=false;
}
/* Fixed-point step units, so even a highly reused package is charged. */
static uint64_t fsmall_charge(uint64_t steps,uint64_t uses) {
  uint64_t cost=steps*1024;
  if(!uses)uses=1;
  return cost/uses+(cost%uses!=0);
}
static enum SmallMode fsmall_choose(Clause *c,const int64_t *v,size_t n,size_t active) {
  enum SmallMode choice=SMALL_GENERIC;
  if(small_policy==SMALL_HEAVY)choice=SMALL_HEAVY;
  else if(small_policy==SMALL_LIGHT) {
    if(filter_embed && n==2)choice=SMALL_LIGHT;
  } else if(small_policy==SMALL_AUTO && filter_embed) {
    /* Measured warm complete preparation, including requested directions.
     * The two-output ternary estimate deliberately favors the generic path. */
    uint64_t best=(n==2 ? 46 : active==3 ? 111 : 90)*1024;
    bool forecast=c->small_counted;
    if(n==2) {
      uint64_t light=28*1024;
      if(!cheap_binary[0])light+=fsmall_charge(4096,forecast ? small_remaining[0] : 0);
      if(light+4*1024<best) {best=light;choice=SMALL_LIGHT;}
    }
    uint64_t heavy=(n==2 ? 15 : active==3 ? 60 : 49)*1024;
    if(!small_globals.n)heavy+=fsmall_charge(4096,forecast ? small_remaining[0]+small_remaining[1] : 0);
    if(n==3 && !small_ternary_started)heavy+=fsmall_charge(12288,forecast ? small_remaining[1] : 0);
    static const uint64_t position_cost[]={400,280,224};
    for(size_t i=0;i<n;++i) {
      size_t k=key(-v[i]);
      SmallLiteral *literal=filter_small_literals ? filter_small_literals[k] : NULL;
      SmallDemand *d=forecast ? small_demand+k : NULL;
      /* Charge twice the measured concrete setup to allow for candidates
       * whose other prerequisites make them choose a different strategy. */
      if(!literal)heavy+=fsmall_charge(2*224,d ? d->prefix : 0);
      if(n==3 && (!literal || !literal->ready[i]))
        heavy+=fsmall_charge(2*position_cost[i],d ? d->position[i] : 0);
    }
    if(heavy*5<best*4)choice=SMALL_HEAVY;
  }
  ++small_choices[choice];
  if(choice==SMALL_HEAVY && n==3)small_ternary_started=true;
  return choice;
}
static void fsmall_plan_clear(void) {
  free(small_demand);small_demand=NULL;
  memset(small_remaining,0,sizeof(small_remaining));
  memset(small_planned,0,sizeof(small_planned));
}
static void fsmall_policy_end(void) {
  if(getenv("MICROMATH_FILTER_PROFILE"))
    fprintf(stderr,"Filter small policy %s: generic %llu; light %llu; heavy %llu; planned binary %llu; ternary %llu\n",
      small_mode_name(small_policy),(unsigned long long)small_choices[0],
      (unsigned long long)small_choices[1],(unsigned long long)small_choices[2],
      (unsigned long long)small_planned[0],(unsigned long long)small_planned[1]);
  fsmall_plan_clear();memset(small_choices,0,sizeof(small_choices));
  small_ternary_started=false;
}
