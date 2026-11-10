/* Difference-bound paths are hints only: conversion, transitivity, and the
 * final cut identity are all proved. Never join distinct coefficient groups. */
typedef struct { Symbol weight,vertex;size_t edge;bool outgoing; } LiaEndpoint;
static int endpoint_compare(const void *aa,const void *bb) {
  const LiaEndpoint *a=aa,*b=bb;
  if (a->weight!=b->weight) return a->weight<b->weight?-1:1;
  return a->vertex==b->vertex?0:a->vertex<b->vertex?-1:1;
}
static Bound difference_bound(Proof *p,Bound a) {
  LiaDifference d=a.difference;
  Symbol right=d.offset==boolean.False?d.right:d.right==boolean.False?d.offset:term(p->add,d.right,d.offset);
  uint64_t start=record_proof_input_steps();
  if (a.left!=d.left || a.right!=right)
    a.proof=rewrite(a.proof,lia_compare_equal(p->normal,a.left,a.right,d.left,right));
  p->normal->chain_conversion_steps+=record_proof_input_steps()-start;
  a.left=d.left;a.right=right;return a;
}
static Bound contract_path(Proof *p,const LiaCut *c,Bound *bounds,const size_t *path,size_t count) {
  Bound last=bounds[c->references[path[count-1]].index];
  bool numeric=last.difference.right==boolean.False;
  Bound total=difference_bound(p,last);size_t remaining=count-1;
  Symbol *ends=calloc(count+1,sizeof(*ends));Theorem *facts=calloc(count,sizeof(*facts));
  theory_require(ends && facts,"difference chain proof workspace");
  while (remaining) {
    size_t begin=remaining;
    while (begin && bounds[c->references[path[begin-1]].index].difference.offset==boolean.False) --begin;
    if (begin<remaining) {
      size_t n=remaining-begin;
      for (size_t j=0;j<n;++j) {
        Bound edge=difference_bound(p,bounds[c->references[path[begin+j]].index]);
        ends[j]=edge.left;facts[j]=edge.proof;
      }
      ends[n]=total.left;ends[n+1]=total.right;facts[n]=total.proof;
      uint64_t start=record_proof_input_steps();
      total.proof=integer_le_chain_many(p->s,n+1,ends,facts);total.left=ends[0];
      p->normal->chain_join_steps+=record_proof_input_steps()-start;
      ++p->normal->chain_bulk;remaining=begin;
    } else {
      Bound edge=difference_bound(p,bounds[c->references[path[remaining-1]].index]);
      uint64_t start=record_proof_input_steps();Theorem addition=0;
      if (numeric) addition=numeral_prove_signed_add(p->normal->numbers,total.right,edge.difference.offset);
      total.proof=integer_le_chain_offset(p->s,edge.proof,total.proof,edge.left,total.left,total.right,edge.difference.offset,addition);
      total.left=edge.left;total.right=addition?get_thm(addition)->f:term(p->add,total.right,edge.difference.offset);
      p->normal->chain_join_steps+=record_proof_input_steps()-start;--remaining;
    }
  }
  free(ends);free(facts);total.difference=(LiaDifference){0};return total;
}
static Bound add_bounds(Proof *p,Bound *bounds,size_t lo,size_t hi) {
  if (hi-lo==1) return bounds[lo];
  size_t mid=lo+(hi-lo)/2;Bound a=add_bounds(p,bounds,lo,mid),b=add_bounds(p,bounds,mid,hi);
  Theorem result=apply(integer_le_add(p->s,a.left,a.right,b.left,b.right),bool_implications_conjoin(a.proof,b.proof));
  return (Bound){.left=term(p->add,a.left,b.left),.right=term(p->add,a.right,b.right),.proof=result};
}
static Bound combine_chains(Proof *p,const LiaCut *c,Bound *bounds) {
  if (!lia_chains_enabled() || c->count<2) return combine(p,c,bounds,0,c->count);
  size_t n=c->count;
  theory_require(n<=SIZE_MAX/(2*sizeof(LiaEndpoint)) && n<SIZE_MAX/sizeof(Bound),"difference chain size");
  LiaEndpoint *endpoints=calloc(2*n,sizeof(*endpoints));
  size_t *next=calloc(n,sizeof(*next)),*prev=calloc(n,sizeof(*prev)),*path=calloc(n,sizeof(*path));
  bool *seen=calloc(n,sizeof(*seen));Bound *out=calloc(n,sizeof(*out));
  theory_require(endpoints && next && prev && path && seen && out,"difference chain planner");
  size_t used=0;
  for (size_t i=0;i<n;++i) {
    next[i]=prev[i]=SIZE_MAX;LiaReference r=c->references[i];LiaDifference d=bounds[r.index].difference;
    if (!d.valid) continue;
    endpoints[used++]=(LiaEndpoint){r.weight,d.left,i,true};
    endpoints[used++]=(LiaEndpoint){r.weight,d.right,i,false};
  }
  qsort(endpoints,used,sizeof(*endpoints),endpoint_compare);
  size_t links=0;
  for (size_t i=0;i<used;) {
    size_t end=i+1;
    while (end<used && !endpoint_compare(endpoints+i,endpoints+end)) ++end;
    /* Zero is an anchor, not an intermediate variable: keeping it at path
     * ends also avoids joining unrelated numeric lower and upper bounds. */
    if (end-i==2 && endpoints[i].vertex!=boolean.False && endpoints[i].outgoing!=endpoints[i+1].outgoing) {
      size_t incoming=endpoints[i+endpoints[i].outgoing].edge;
      size_t outgoing=endpoints[i+!endpoints[i].outgoing].edge;
      next[incoming]=outgoing;prev[outgoing]=incoming;++links;
    }
    i=end;
  }
  size_t output=0;
  if (links) for (size_t i=0;i<n;++i) if (prev[i]==SIZE_MAX && next[i]!=SIZE_MAX) {
    size_t count=0,j=i;
    while (j!=SIZE_MAX) { theory_require(!seen[j],"acyclic difference path");seen[j]=true;path[count++]=j;j=next[j]; }
    Bound contracted=contract_path(p,c,bounds,path,count);
    out[output++]=scale(p,contracted,c->references[i].weight);
    ++p->normal->chain_paths;p->normal->chain_links+=count-1;
  }
  Bound result;
  if (!output) result=combine(p,c,bounds,0,n);
  else {
    for (size_t i=0;i<n;++i) if (!seen[i]) { LiaReference r=c->references[i];out[output++]=scale(p,bounds[r.index],r.weight); }
    result=add_bounds(p,out,0,output);
  }
  p->normal->chain_inputs+=n;p->normal->chain_outputs+=output?output:n;
  free(endpoints);free(next);free(prev);free(path);free(seen);free(out);return result;
}
