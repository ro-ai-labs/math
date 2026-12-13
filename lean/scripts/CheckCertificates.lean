import TraceCriterion.CertificateCheck
import Lean.Data.Json

/-! Run from the repository root with `lake env lean --run CheckCertificates.lean`.
For a single supplied candidate, append `check statement.json certificate.json`.
The statement has fields p, target, d, constants. The certificate uses the fields
of one entry of candidate_certificates.json. Only canonical residues are accepted.
Exit status is zero on acceptance or successful replay, one on rejection or bad input. -/

open Lean TraceCriterion.CertificateCheck

namespace CertificateCLI

structure RawStatement where
  p : Nat
  target : List Nat
  d : Nat
  constants : List Nat
  deriving FromJson

structure RawCandidate where
  p : Nat
  target : List Nat
  parameters_a2_a1_s_t : List Nat
  a0 : Nat
  quintic_coefficients : List Nat
  certified_points : List (List Nat)
  deriving FromJson

private def residue (p n : Nat) : Except String (ZMod p) :=
  if n < p then .ok n else .error s!"residue {n} is outside [0,{p})"

private def point (p : Nat) : List Nat → Except String (ZMod p × ZMod p)
  | [x, y] => return (← residue p x, ← residue p y)
  | _ => throw "expected a pair [x,y]"

def decode (s : RawStatement) (w : RawCandidate) :
    Except String (Statement s.p × Witness s.p) := do
  unless w.p == s.p && w.target == s.target do throw "candidate field or target differs from statement"
  let target ← point s.p s.target
  let fibers ← s.constants.mapM (residue s.p)
  let [a₂, a₁, u, v] ← w.parameters_a2_a1_s_t.mapM (residue s.p)
    | throw "expected [a2,a1,s,t]"
  let a₀ ← residue s.p w.a0
  let [q₀, q₁, q₂, q₃, q₄, leading] ← w.quintic_coefficients.mapM (residue s.p)
    | throw "expected six ascending quintic coefficients"
  unless leading == 1 do throw "expected a monic quintic"
  let [P, Q, R, S, T] ← w.certified_points.mapM (point s.p)
    | throw "expected five signed points"
  return (⟨target.1, target.2, s.d, fibers⟩,
    ⟨![a₂, a₁, a₀, u, v], ![q₀, q₁, q₂, q₃, q₄],
      ![P.1, Q.1, R.1, S.1, T.1], ![P.2, Q.2, R.2, S.2, T.2]⟩)

private def readJson (path : String) : IO Json := do
  IO.ofExcept (Json.parse (← IO.FS.readFile path))

private def single (s w : String) : IO Unit := do
  let rawS : RawStatement ← IO.ofExcept (fromJson? (← readJson s))
  let rawW : RawCandidate ← IO.ofExcept (fromJson? (← readJson w))
  let (statement, witness) ← IO.ofExcept (decode rawS rawW)
  unless check statement witness do throw (IO.userError "REJECT")
  IO.println "ACCEPT"

private structure CorpusTarget where
  id : String
  target : List Nat
  expected_primary_status : String
  deriving FromJson

private structure CorpusCase where
  p : Nat
  d : Nat
  constants : List Nat
  targets : List CorpusTarget
  deriving FromJson

private def mutationTests {p : Nat} (s : Statement p) (w : Witness p) : IO Unit := do
  let variants : List (String × Statement p × Witness p) := [
    ("flipped summand", s, { w with y := Function.update w.y 0 (-w.y 0) }),
    ("flipped target", { s with yR := -s.yR }, w),
    ("repeated abscissa", s, { w with x := Function.update w.x 1 (w.x 0) }),
    ("anchor collision", s, { w with x := Function.update w.x 0 s.r }),
    ("wrong quintic constant", s, { w with q := Function.update w.q 0 (w.q 0 + 1) }),
    ("wrong conic constant", s, { w with c := Function.update w.c 2 (w.c 2 + 1) }),
    ("zero denominator", s, { w with c := Function.update (Function.update w.c 3 0) 4 0 }),
    ("empty membership set", { s with fibers := [] }, w)]
  for (label, statement, witness) in variants do
    if check statement witness then throw (IO.userError s!"unexpected acceptance of {label}")
    IO.println s!"REJECT {label}"

/-- Replay all and only the positive target IDs in the independent corpus. Ignore the
precomputed checks_passed and fixture_guard_checks fields in the certificate file. -/
private def replay (certPath corpusPath : String) : IO Unit := do
  let cases : List CorpusCase ← IO.ofExcept ((← readJson corpusPath).getObjValAs? _ "cases")
  let entries : List Json ← IO.ofExcept ((← readJson certPath).getObjValAs? _ "certificates")
  let expected := cases.flatMap (fun c =>
    (c.targets.filter (fun t => t.expected_primary_status == "sat")).map (fun t => t.id))
  unless expected.length == 11 && expected.Nodup do throw (IO.userError "expected 11 distinct positive targets")
  let mut seen : List String := []
  for entry in entries do
    let id : String ← IO.ofExcept (entry.getObjValAs? _ "id")
    let w : RawCandidate ← IO.ofExcept (fromJson? entry)
    unless id ∈ expected && id ∉ seen do throw (IO.userError s!"unexpected or repeated target {id}")
    let some c := cases.find? (fun c => c.targets.any (fun t => t.id == id))
      | throw (IO.userError s!"unknown corpus case for {id}")
    let some t := c.targets.find? (fun t => t.id == id)
      | throw (IO.userError s!"unknown corpus target {id}")
    let raw : RawStatement := ⟨c.p, t.target, c.d, c.constants⟩
    let (s, witness) ← IO.ofExcept (decode raw w)
    unless check s witness do throw (IO.userError s!"unexpected rejection of {id}")
    IO.println s!"ACCEPT {id}"
    if seen.isEmpty then mutationTests s witness
    seen := id :: seen
  unless seen.length == expected.length do throw (IO.userError "missing positive target")
  let roots : Fin 5 → ZMod 13 := ![8, 11, 2, 5, 6]
  if checkRootLifts roots then throw (IO.userError "unexpected acceptance of F13 abscissae")
  let characters := (List.ofFn roots).map (fun x => (x^3 + 7)^6)
  unless characters == [1, 1, -1, -1, -1] && characters.sum == -1 do
    throw (IO.userError "unexpected F13 character values")
  IO.println "REJECT F13 residual roots [8,11,2,5,6]: three nonsquares, character sum -1"
  IO.println s!"Verified {seen.length} supplied certificates."

def run : List String → IO Unit
  | [] => replay "candidate_certificates.json"
      "solver_research/ecc_compact_solver_bundle/compact_solver_research/baseline/compact_solver_corpus.json"
  | ["replay", certs, corpus] => replay certs corpus
  | ["check", statement, candidate] => single statement candidate
  | _ => throw (IO.userError "expected no arguments, replay CERTIFICATES CORPUS, or check STATEMENT CERTIFICATE")

end CertificateCLI

def main (args : List String) : IO UInt32 := do
  try
    CertificateCLI.run args
    return 0
  catch e =>
    IO.eprintln (toString e)
    return 1
