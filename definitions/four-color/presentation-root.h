#ifndef MICROMATH_FOUR_COLOR_PRESENTATION_ROOT_H
#define MICROMATH_FOUR_COLOR_PRESENTATION_ROOT_H
#include "presentation-scope.h"
/* Same data as scoped presentations. The initial part is the plain part
 * with unrestricted >=5 spoke/hat ranges. Check rootBase equals its decoded
 * box; no forced-root or label hypothesis is silently dropped. */
enum { PR_ROW=PS_OPS,PR_ALL,PR_CHECK,PR_PREMISE,PR_EXCLUDED_ARITY,
 PR_CONCLUSION,PR_OPS };
Symbol four_color_presentation_root_require(DefinitionState *,unsigned);
const char *four_color_presentation_root_name(unsigned);
bool four_color_presentation_root_fold(unsigned,unsigned*,unsigned*);
Symbol four_color_presentation_initial_sector(DefinitionState *);
Symbol four_color_map_initial_sector_fits_body(DefinitionState *);
Symbol four_color_map_initial_part_fits_body(DefinitionState *);
Symbol four_color_presentation_degree_root_body(DefinitionState *);
#endif
