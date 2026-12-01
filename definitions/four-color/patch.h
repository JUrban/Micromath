#ifndef MICROMATH_FOUR_COLOR_PATCH_H
#define MICROMATH_FOUR_COLOR_PATCH_H

#include "definitions/definition.h"

/* A patch input is (ambient,(disk,remainder)).
 * Each side is (map,(injection,boundary)). */
enum {
  PATCH_AMBIENT, PATCH_DISK_MAP, PATCH_DISK_INJECTION, PATCH_DISK_BOUNDARY,
  PATCH_REMAINDER_MAP, PATCH_REMAINDER_INJECTION, PATCH_REMAINDER_BOUNDARY,
  PATCH_DISK_IMAGE_BOUNDARY, PATCH_REMAINDER_IMAGE_BOUNDARY, PATCH_REVERSE_LIST,
  PATCH_VALID, PATCH_COLOR_AGREEMENT, PATCH_GLUE_COLORING,
  PATCH_RESTRICT_DISK, PATCH_RESTRICT_REMAINDER, PATCH_BOUNDARY_COLORS,
  PATCH_TRACE_COMPATIBLE, PATCH_ALIGNED_DISK_COLORING, PATCH_OPS
};
Symbol four_color_patch_require(DefinitionState *,unsigned);

/* X is a patch. Y is a remainder face; selects the disk darts in the
 * disk face classes attached to it along the seam. */
Symbol require_patch_disk_faces_at_remainder_face(DefinitionState *);

#endif
