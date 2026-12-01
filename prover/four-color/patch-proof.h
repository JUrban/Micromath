#ifndef MICROMATH_FOUR_COLOR_PATCH_PROOF_H
#define MICROMATH_FOUR_COLOR_PATCH_PROOF_H

#include "internal.h"

typedef struct {
  DefinitionState *s;
  Symbol g,record,ambientMap,ambientCarrier,diskMap,diskGraph,diskWord,mapped,diskImage,remImage,seam,outside,outsideBody;
  Symbol list,len,at;
  Theorem valid,diskTyped,remTyped,diskCycle,remCycle,reverseEq,remImageEq;
  Theorem mapValid[3],edgePreserved[2],nodePreserved[2];
} Patch;

typedef struct {
  Symbol map,graph,word,mapped,carrier,body,range,image;
  Theorem injection,domain,cycle;
} PatchSide;

typedef struct {
  Symbol graph,carrier;
  Theorem injective,domain,image;
} Permutation;

typedef struct {
  Symbol map;
  Theorem valid;
  Permutation edge,node,face;
} MapStructure;

enum { PATCH_DISK_SIDE, PATCH_REMAINDER_SIDE };
enum { PATCH_AMBIENT_ROLE, PATCH_DISK_ROLE, PATCH_REMAINDER_ROLE };

/* The validation proof has conclusion patchValid(X). */
Patch four_color_patch_data(DefinitionState *,Theorem validation);
Patch four_color_patch_data_at(DefinitionState *,Symbol patch,Theorem validation);
PatchSide four_color_patch_side(const Patch *,unsigned side);
MapStructure four_color_patch_map(const Patch *,Symbol map,unsigned role);
Theorem four_color_patch_image_member(const Patch *,const PatchSide *,Symbol,Theorem carrier_member);
Theorem four_color_patch_preimage(const Patch *,const PatchSide *,Symbol,Theorem image_member,Symbol *point);
Theorem four_color_patch_cancel_values(const Patch *,Symbol graph,Theorem injective,Theorem domain,
                                     Symbol x,Symbol y,Theorem x_in,Theorem y_in,Theorem equal_values);
Theorem four_color_patch_permutation_value(const Patch *,const Permutation *,Symbol,Theorem carrier_member);
Theorem four_color_patch_into_ambient(const Patch *,const PatchSide *,unsigned side,Symbol,Theorem carrier_member);
/* Implication with hypotheses patch validity and the supplied additional fact. */
Theorem four_color_patch_fact(const Patch *,const char *name,Symbol second,Theorem additional);

#endif
