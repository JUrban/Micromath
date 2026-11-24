#include "internal.h"
#include "five-arcs.h"
#include "embeddings.h"
static Symbol five_arcs_k33_embedding(DefinitionState *s) {
  Operations o=operations(s);Symbol five=require_five_arcs(s),embedding=require_k33_embedding(s);
  return E(IMP(A(five,R(X),R(Y)),EX(A(embedding,P0(B),P1(B)))));
}
JORDAN_LAW("five-arcs-k33-embedding","Five arcs with the crosscut contact pattern give a labelled K3,3 embedding",five_arcs_k33_embedding);
static Symbol jordan_complement_disconnected(DefinitionState *s) {
  Operations o=operations(s);Symbol simple=require_simple_closed_curve(s),conn=require_plane_connected(s),comp=require_plane_complement(s),image=require_curve_image(s);
  return E(IMP(U(simple,R(X)),NOT(U(conn,U(comp,U(image,R(X)))))));
}
JORDAN_LAW("jordan-complement-disconnected","The complement of a simple closed curve is not connected",jordan_complement_disconnected);
