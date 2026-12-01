#ifndef MICROMATH_FOUR_COLOR_WALKUP_H
#define MICROMATH_FOUR_COLOR_WALKUP_H
#include "definitions/definition.h"

/* The carrier selector takes (D,z). Skip takes ((D,p),z). */
Symbol require_delete_dart_carrier(DefinitionState *);
Symbol require_permutation_skip(DefinitionState *);
/* The coupled edge graph and raw deletion record take (map,z). */
Symbol require_walkup_edge_graph(DefinitionState *);
Symbol require_map_walkup_edge(DefinitionState *);
Symbol require_map_suppress_two(DefinitionState *); /* X=map, Y=dart of a two-node orbit. */
Symbol require_map_suppress_two_on(DefinitionState *);
/* Cycle the raw map fields (e,n,f) to (n,f,e). */
Symbol require_map_cycle_once(DefinitionState *);
Symbol require_map_walkup_node(DefinitionState *);
Symbol require_map_walkup_face(DefinitionState *);
/* Apply WalkupN at z, then WalkupE at the original edge target of z. */
Symbol require_map_paired_walkup(DefinitionState *);
/* The reduced perimeter. X=(map,selected dart), Y is the old tail after z,n(z). */
Symbol require_map_paired_perimeter(DefinitionState *);
/* Clink uses X=map and Y=(source,target). Its node alternative is backward. */
Symbol require_map_clink(DefinitionState *);
Symbol require_map_clink_path(DefinitionState *); /* X=map, Y=finite list */
/* X=map, Y=((carrier,(root,original tail)),(extension tail,end dart)). */
Symbol require_map_clink_extension(DefinitionState *);
Symbol require_map_face_involution_on(DefinitionState *); /* X=map, Y=carrier subset */
Symbol require_map_face_pair_in_list(DefinitionState *); /* X=map, Y=list */
Symbol require_map_edge_path_inside(DefinitionState *); /* X=map, Y=(carrier subset,list) */
Symbol require_map_face_pair_seed(DefinitionState *); /* X=map, Y=(subset,(head,tail)) */
/* X=map, Y=(subset,(source,((start,cutoff),(segment support,clink tail)))). */
Symbol require_map_face_pair_segment(DefinitionState *);
Symbol require_map_face_segment_claim(DefinitionState *); /* X=map, Y=(subset,list) */
/* A forbidden finite path presented by its first dart and remaining list. */
Symbol require_map_moebius_path(DefinitionState *); /* X=map, Y=(head,tail) */
Symbol require_map_jordan(DefinitionState *); /* No forbidden finite path. */
Symbol require_map_jordan_below(DefinitionState *); /* Valid planar maps of size in X. */
Symbol require_walkup_loop(DefinitionState *); /* X=map, Y=dart */
Symbol require_walkup_cross_edge(DefinitionState *); /* X=map, Y=dart */
Symbol require_walkup_barb(DefinitionState *); /* X=map, Y=dart */
Symbol require_walkup_affected_region(DefinitionState *);
Symbol require_walkup_affected_components(DefinitionState *);
Symbol require_walkup_disconnected(DefinitionState *);
/* Euler sides retain counts on the normalized map. Correction takes ((map,z), flag). */
Symbol require_map_euler_left(DefinitionState *);
Symbol require_map_euler_right(DefinitionState *);
Symbol require_walkup_correction(DefinitionState *);
/* X=(D,(old,new)), Y=(a,b). The new step swaps the successors at a and b. */
Symbol require_permutation_successor_swap(DefinitionState *);

#endif
