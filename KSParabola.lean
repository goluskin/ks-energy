module

public import KSParabola.InfiniteTime
public import KSParabola.Instantaneous

@[expose] public section

/-!
# Period-independent bounds on time-averaged energy in the Kuramoto–Sivashinsky equation

David Darrow and David Goluskin, companion manuscript of 27 December 2026
(manuscript/KS-Lean-companion.pdf). Theorem 1 concerns the mean-zero slope u solving
u_t + u u_x + u_xx + u_xxxx = 0 with spatial period P ≥ 2π.

KS.theorem_one combines the three estimates directly for KS.Solution.
The final section recovers the integrated formulation as KS.theorem_one_height.
-/

open Set MeasureTheory intervalIntegral Filter Topology
namespace KS
noncomputable section

-- Reading guide to the companion manuscript. Start with Equation for
-- the drift identity (6). For (3), read records in InfiniteTime
-- and then Barrier for the estimate it uses. For (4) and (5), follow
-- contact in LocalComparison, then halfWindow in Window and shortWindow
-- in Instantaneous.
-- Frame supplies the changes of coordinates common to these arguments.
-- The conjunction below follows the order of Theorem 1. The last two
-- proofs use only 6 ≤ P, which follows from the stated period restriction.
/-- Theorem 1 of Darrow and Goluskin's companion manuscript
(27 December 2026). The three bounds (3)–(5) use the explicit constants
from Appendix A. Only the last two require T ≥ P. -/
theorem theorem_one {P : ℝ} (s : Solution P) (hp : 2 * Real.pi ≤ P) :
    (Filter.limsup (fun T : ℝ => (∫ t in (0:ℝ)..T, s.energy t) / T) atTop ≤ 240000) ∧
    ∀ T : ℝ, P ≤ T →
      (∫ t in T..T+P, s.energy t) / P ≤ 27000000000 ∧
      s.energy T ≤ 250000000000 * (1 + Real.log P) := by
  have p : 6 ≤ P := by linarith [Real.pi_gt_three]
  refine ⟨s.limsup_energy (by linarith), ?_⟩
  intro T ht
  exact ⟨Ext.window s p ht, Ext.instantaneous s p ht⟩

/-! ## The equivalent height formulation from equation (1) -/

/-- The fields are h and its successive spatial derivatives u, b, c, d, e.
Here e denotes the fifth derivative, whereas energy is the mean square of u.
All fields extend continuously to the plane. Only t ≥ 0 is used for spatial
identities, and only t > 0 for the equation. One may extend constantly before
time zero. Periodicity of h alone suffices. -/
structure Height (P : ℝ) where
  h : ℝ × ℝ → ℝ
  u : ℝ × ℝ → ℝ
  b : ℝ × ℝ → ℝ
  c : ℝ × ℝ → ℝ
  d : ℝ × ℝ → ℝ
  e : ℝ × ℝ → ℝ
  ch : Continuous h
  cu : Continuous u
  cb : Continuous b
  cc : Continuous c
  cd : Continuous d
  ce : Continuous e
  ph : ∀ t, 0 ≤ t → Function.Periodic (fun x => h (t,x)) P
  hx : ∀ t, 0 ≤ t → ∀ x, HasDerivAt (fun y => h (t,y)) (u (t,x)) x
  du : ∀ t, 0 ≤ t → ∀ x, HasDerivAt (fun y => u (t,y)) (b (t,x)) x
  db : ∀ t, 0 ≤ t → ∀ x, HasDerivAt (fun y => b (t,y)) (c (t,x)) x
  dc : ∀ t, 0 ≤ t → ∀ x, HasDerivAt (fun y => c (t,y)) (d (t,x)) x
  dd : ∀ t, 0 ≤ t → ∀ x, HasDerivAt (fun y => d (t,y)) (e (t,x)) x
  pde : ∀ t, 0 < t → ∀ x, HasDerivAt (fun y => h (y,x))
    (-u (t,x)^2/2-b (t,x)-d (t,x)) t

namespace Height
variable {P : ℝ} (s : Height P)
attribute [fun_prop] ch cu cb cc cd ce
def energy (t : ℝ) := (∫ x in (0:ℝ)..P, s.u (t,x)^2)/P

/-- Differentiate the time integral in space. This avoids assuming a mixed
derivative identity or the slope PDE as additional data. -/
lemma slopePDE (t : ℝ) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun r => s.u (r,x)) (-s.u (t,x)*s.b (t,x)-s.c (t,x)-s.e (t,x)) t := by
  let F := fun y r => -s.u (r,y)^2/2-s.b (r,y)-s.d (r,y)
  let G := fun y r => -s.u (r,y)*s.b (r,y)-s.c (r,y)-s.e (r,y)
  have eq (r : ℝ) (hr : 0 ≤ r) : s.u (r,x) = (∫ z in (0:ℝ)..r, G x z)+s.u (0,x) := by
    have h (y) : s.h (r,y)-s.h (0,y) = ∫ z in (0:ℝ)..r, F y z := by
      exact (integral_eq_sub_of_hasDerivAt_of_le hr
        (show Continuous (fun z => s.h (z,y)) by fun_prop).continuousOn
        (fun z hz => s.pde z hz.1 y)
        ((show Continuous (F y) by unfold F; fun_prop).intervalIntegrable _ _)).symm
    have j : HasDerivAt (fun y => ∫ z in (0:ℝ)..r, F y z) (∫ z in (0:ℝ)..r, G x z) x := by
      apply KS.paramBox 0 r (F:=F) (G:=G) (by unfold Function.uncurry F; fun_prop)
        (by unfold Function.uncurry G; fun_prop)
      apply Eventually.of_forall
      rw [uIcc_of_le hr]
      intro y z hz
      apply (((((s.du z hz.1 y).pow 2).neg.div_const 2).fun_sub (s.db z hz.1 y)).fun_sub
        (s.dd z hz.1 y)).congr_deriv
      norm_num [G]; ring
    rw [← show (fun y => s.h (r,y)-s.h (0,y)) = (fun y => ∫ z in (0:ℝ)..r, F y z) from funext h] at j
    exact sub_eq_iff_eq_add.mp (((s.hx r hr x).fun_sub (s.hx 0 le_rfl x)).unique j)
  have c : Continuous (G x) := by unfold G; fun_prop
  exact ((integral_hasDerivAt_right (c.intervalIntegrable 0 t)
    (c.stronglyMeasurableAtFilter _ _) c.continuousAt).add_const (s.u (0,x))).congr_of_eventuallyEq
      ((eventually_gt_nhds ht).mono (fun r hr => eq r hr.le))

/-- The derivative of a periodic height is a mean-zero solution of (2). -/
def slope : Solution P where
  u := s.u
  b := s.b
  c := s.c
  d := s.d
  e := s.e
  cu := s.cu
  cb := s.cb
  cc := s.cc
  cd := s.cd
  ce := s.ce
  pu t ht := periodicDeriv (s.ph t ht) (s.hx t ht)
  zero t ht := by
    have q := s.ph t ht 0
    simp only [zero_add] at q
    rw [integral_eq_sub_of_hasDerivAt (fun y _ => s.hx t ht y)
      ((Solution.slice s.cu t).intervalIntegrable _ _), q, sub_self]
  du := s.du
  db := s.db
  dc := s.dc
  dd := s.dd
  pde := s.slopePDE
end Height

/-- Theorem 1 for solutions of the integrated equation (1), with u = h_x. -/
theorem theorem_one_height {P : ℝ} (s : Height P) (hp : 2 * Real.pi ≤ P) :
    (Filter.limsup (fun T : ℝ => (∫ t in (0:ℝ)..T, s.energy t) / T) atTop ≤ 240000) ∧
    ∀ T : ℝ, P ≤ T →
      (∫ t in T..T+P, s.energy t) / P ≤ 27000000000 ∧
      s.energy T ≤ 250000000000 * (1 + Real.log P) :=
  theorem_one s.slope hp

end
end KS
#print axioms KS.Solution.limsup_energy
#print axioms Ext.Film.contact
#print axioms Ext.window
#print axioms Ext.instantaneous
#print axioms KS.theorem_one
#print axioms KS.theorem_one_height
