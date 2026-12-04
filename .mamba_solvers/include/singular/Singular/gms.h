/****************************************
*  Computer Algebra System SINGULAR     *
****************************************/
/*
* ABSTRACT: Gauss-Manin system normal form
*/

#ifndef GMS_H
#define GMS_H

#include <singular/kernel/mod2.h>
#include <singular/polys/matpol.h>

#include <singular/kernel/structs.h>
#include <singular/kernel/ideals.h>

#include <singular/Singular/lists.h>

lists gmsNF(ideal p, ideal g, matrix B, int D, int K);
BOOLEAN gmsNF(leftv res, leftv h);

#endif /* GMS_H */
