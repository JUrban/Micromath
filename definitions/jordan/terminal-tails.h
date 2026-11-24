#ifndef MICROMATH_JORDAN_TERMINAL_TAILS_H
#define MICROMATH_JORDAN_TERMINAL_TAILS_H
#include "definitions/definition.h"
/* Both functions take (curve, closed target). The arc is defined directly
 * as subarc(curve,(lastContactParameter(curve,target),1)). */
Symbol require_last_contact_parameter(DefinitionState *);
Symbol require_last_contact_arc(DefinitionState *);
Symbol require_terminal_contact(DefinitionState *);
/* X=(curve,target), Y=boundary. Contact is required to be outside Y. */
Symbol require_private_terminal_tail(DefinitionState *);
/* Same (closed-curve/points, access-family) arguments as threeComponentAccessC.
 */
Symbol require_access_private_terminal_tails(DefinitionState *);
#endif
