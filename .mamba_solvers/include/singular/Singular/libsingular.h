#ifndef LIBSINGULAR__H
#define LIBSINGULAR__H

#include <singular/singularconfig.h>
#include "factory/globaldefs.h"
#include <singular/kernel/mod2.h>
#include <singular/kernel/structs.h>
#include <singular/kernel/polys.h>
#include <singular/coeffs/numbers.h>
#include <singular/kernel/oswrapper/feread.h>
#include <singular/polys/monomials/ring.h>
#include "omalloc/omalloc.h"
#include <singular/polys/clapsing.h>
#include <singular/polys/monomials/maps.h>
#include <singular/polys/shiftop.h>
#include <singular/kernel/GBEngine/kutil.h>
#include <singular/kernel/GBEngine/kstd1.h>
#include <singular/kernel/GBEngine/tgb.h>
#include <singular/kernel/maps/gen_maps.h>
#include <singular/kernel/preimage.h>
#include <singular/polys/sparsmat.h>

#include <singular/Singular/mod_lib.h>
#include <singular/Singular/subexpr.h>
#include <singular/Singular/tok.h>
#include <singular/Singular/grammar.h>
#include <singular/Singular/ipid.h>
#include <singular/Singular/ipshell.h>
#include <singular/Singular/attrib.h>
#include <singular/Singular/blackbox.h>
#include <singular/misc/options.h>

void siInit(char *);



#endif // #ifndef LIBSINGULAR__H

