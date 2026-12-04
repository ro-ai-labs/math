#ifndef KHSTD_H
#define KHSTD_H
/****************************************
*  Computer Algebra System SINGULAR     *
****************************************/
/*
* ABSTRACT:hilbert driven std
*/

#include <singular/kernel/structs.h>
#include <singular/coeffs/bigintmat.h>

void khCheck(ideal Q, intvec *w, bigintmat *hilb, int &eledeg, int &count,
             kStrategy strat);
                        /* ideal S=strat->Shdl, poly p=strat->P.p */

void khCheckLocInhom(ideal Q, intvec *w, bigintmat *hilb, int &count,
             kStrategy strat);
#endif
