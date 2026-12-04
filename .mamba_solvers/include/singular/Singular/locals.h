/*
 * part of modgen
 */

// #include <singular/kernel/mod2.h>
#include <singular/Singular/tok.h>
#include <singular/Singular/ipid.h>
//#include "mmemory.h"
#include <singular/Singular/subexpr.h>
//#include "utils.h"

#include <singular/kernel/structs.h>
#include <singular/Singular/ipconv.h>

BOOLEAN jjANY2LIST(leftv res, leftv v, int cnt);

#if 0
extern "C"
{
  void   Print(char* fmt, ...);
  void   PrintLn();
  void   PrintS(char* s);

  void   Werror(char *fmt, ...);
  void   WerrorS(const char *s);
}
#endif

const char *Tok2Cmdname( int tok);
