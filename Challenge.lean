module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section
-- For comparison with the manuscript, read Solution as the hypotheses
-- on u in (2) and the three conclusions in order as (3), (4), (5).
-- The proofs and the conversion from the height equation are in KSParabola.

/-!
# Period-independent bounds on time-averaged energy in the Kuramoto–Sivashinsky equation

David Darrow and David Goluskin, companion manuscript of 27 December 2026
(manuscript/KS-Lean-companion.pdf). Theorem 1 concerns the mean-zero slope u solving
u_t + u u_x + u_xx + u_xxxx = 0 with spatial period P ≥ 2π.

This independent statement imports only Mathlib. The placeholder is the
target for Comparator. The proof is in the separate KSParabola module.
-/

open Set MeasureTheory intervalIntegral Filter Topology
namespace KS
noncomputable section

/-- A classical solution of (2) in the companion manuscript.
The fields b, c, d, e are the first four spatial derivatives of u. In
particular e here is the fourth derivative. The paper's e(t) is energy.
The fields are continuous on the plane for convenience. They can be
extended constantly in time before t = 0. All spatial identities, the
period and the zero mean are imposed for t ≥ 0, and the PDE for t > 0. -/
structure Solution (P : ℝ) where
  u : ℝ × ℝ → ℝ
  b : ℝ × ℝ → ℝ
  c : ℝ × ℝ → ℝ
  d : ℝ × ℝ → ℝ
  e : ℝ × ℝ → ℝ
  cu : Continuous u
  cb : Continuous b
  cc : Continuous c
  cd : Continuous d
  ce : Continuous e
  pu : ∀ t, 0 ≤ t → Function.Periodic (fun x => u (t,x)) P
  zero : ∀ t, 0 ≤ t → (∫ x in (0 : ℝ)..P, u (t,x)) = 0
  du : ∀ t, 0 ≤ t → ∀ x, HasDerivAt (fun y => u (t,y)) (b (t,x)) x
  db : ∀ t, 0 ≤ t → ∀ x, HasDerivAt (fun y => b (t,y)) (c (t,x)) x
  dc : ∀ t, 0 ≤ t → ∀ x, HasDerivAt (fun y => c (t,y)) (d (t,x)) x
  dd : ∀ t, 0 ≤ t → ∀ x, HasDerivAt (fun y => d (t,y)) (e (t,x)) x
  pde : ∀ t, 0 < t → ∀ x, HasDerivAt (fun s => u (s,x))
    (-u (t,x)*b (t,x) - c (t,x) - e (t,x)) t

namespace Solution
variable {P : ℝ} (s : Solution P)

/-- Energy per unit length, with no factor of one half. -/
def energy (t : ℝ) := (∫ x in (0 : ℝ)..P, s.u (t,x)^2) / P
end Solution

/-- Theorem 1 of Darrow and Goluskin's companion manuscript
(27 December 2026). The three bounds (3)–(5) use the explicit constants
from Appendix A. Only the last two require T ≥ P. -/
theorem theorem_one {P : ℝ} (s : Solution P) (hp : 2 * Real.pi ≤ P) :
    (Filter.limsup (fun T : ℝ => (∫ t in (0:ℝ)..T, s.energy t) / T) atTop ≤ 240000) ∧
    ∀ T : ℝ, P ≤ T →
      (∫ t in T..T+P, s.energy t) / P ≤ 27000000000 ∧
      s.energy T ≤ 250000000000 * (1 + Real.log P) := by
  sorry
end
end KS
