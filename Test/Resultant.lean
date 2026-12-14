import Lean
import LeanPF.PlaneStress.FreeBoundaryRigidity

open Lean LeanPF LeanPF.Wu LeanPF.PlaneStress Real Set

-- Compare the elaborated forall telescopes. Check the exact domain terms,
-- including implicit parameters, before the two different conclusions.
run_cmd do
  let env ← getEnv
  let some old := env.find? `LeanPF.PlaneStress.free_rankine_all_sections | throwError "missing section theorem"
  let some new := env.find? `LeanPF.PlaneStress.free_rankine_all_sections_impossible | throwError "missing obstruction"
  let mut a := old.type
  let mut b := new.type
  let mut n : Nat := 0
  for _ in [:new.type.getNumHeadForalls] do
    unless a.isForall && b.isForall && a.binderInfo == b.binderInfo &&
        a.bindingDomain!.eqv b.bindingDomain! do
      throwError "section hypotheses differ at binder {n}"
    n := n + 1
    a := a.bindingBody!
    b := b.bindingBody!
  unless b.isConstOf ``False && a.getNumHeadForalls == 2 do
    throwError "unexpected terminal propositions"
  logInfo m!"Matched {n} binders of both section statements"

-- The original corollary can be recovered using exactly its own context.
variable {L H ν A b z : ℝ} {u v : Field2} {S : ℝ → ℝ → Sym2}
example (M : Material) (hL : 0 < L) (hH : 0 < H)
    (hfit : L ≤ b * π / 2) (hν : Valid ν) (hν0 : ν ≠ 0)
    (hA : 0 < A) (hb : 0 < b) (hz : z ∈ Ioo (0 : ℝ) 1)
    (h : SliceDifferentiable L H u v) (hfree : FreeSideEquilibrium L H S)
    (hs : ∀ x ∈ Ioo (-L) L, ∀ y ∈ Ioo (-H) H,
      S x y = stress M ν A (D b z x) (strain u v x y))
    (hc : ∀ x ∈ Ioo (-L) L, ContinuousOn (fun y => (S x y).xx) (Icc (-H) H))
    (ha : ∀ x ∈ Ioo (-L) L, ∀ y ∈ Ioo (-H) H,
      M.G / (π * b) * (deriv α (D b z x) - 2 * b ^ 2 * deriv (deriv (D b z)) x) =
        rankine M ν A (D b z x) (strain u v x y))
    {p : Field2} (hp : Continuous (Function.uncurry p))
    (hd : ∀ x ∈ Ioo (-L) L, ∀ y ∈ Ioo (-H) H,
      HasDerivAt (fun t => (S t y).xx) (p x y) x) :
    ∀ x ∈ Ioo (-L) L, (∫ y in -H..H, (S x y).xx) < 2 * H * (strength M b A * z) :=
  False.elim (free_rankine_all_sections_impossible M hL hH hfit hν hν0 hA hb hz h hfree hs hc ha hp hd)
