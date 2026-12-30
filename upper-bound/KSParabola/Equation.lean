module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-!
# The slope equation and its normalized primitive

The input to Theorem 1 of the companion manuscript is a mean-zero solution u.
We integrate u in space and fix the time-dependent constant so that the
primitive solves the integrated equation (1). This gives the drift identity.
-/
/- Pointwise forms keep the integrands in the syntax used by the integral lemmas. -/
section
variable {X : Type} [TopologicalSpace X] {f g : X → ℝ}
lemma Continuous.point_mul (a : Continuous f) (b : Continuous g) :
    Continuous (fun x => f x * g x) := a.mul b
lemma Continuous.point_sub (a : Continuous f) (b : Continuous g) :
    Continuous (fun x => f x - g x) := a.sub b
lemma Continuous.point_add (a : Continuous f) (b : Continuous g) :
    Continuous (fun x => f x + g x) := a.add b
lemma Continuous.point_pow (a : Continuous f) (n : ℕ) :
    Continuous (fun x => f x ^ n) := a.pow n
lemma Continuous.point_neg (a : Continuous f) :
    Continuous (fun x => -f x) := a.neg
end

/-! ## Classical slope solutions, periodic primitives and the drift identity -/
section
open Set MeasureTheory intervalIntegral Filter Topology
namespace KS
noncomputable section
-- In §§1–2 the spatial average is taken at fixed time. Arguments of
-- space-time functions are ordered (t,x) throughout the formalization.
def mean (h : ℝ × ℝ → ℝ) (P T : ℝ) := (∫ x in (0:ℝ)..P, h (T,x))/P

/-- Differentiate an integral over a fixed compact interval. Joint continuity
bounds the derivative on a slightly larger time interval. -/
lemma paramBox (a b : ℝ) {F G : ℝ → ℝ → ℝ} (cf : Continuous (Function.uncurry F))
    (cg : Continuous (Function.uncurry G)) {t : ℝ}
    (hd : ∀ᶠ s in 𝓝 t, ∀ x ∈ uIcc a b, HasDerivAt (fun u => F u x) (G s x) s) :
    HasDerivAt (fun s => ∫ x in a..b, F s x) (∫ x in a..b, G t x) t := by
  obtain ⟨δ,hδ,sub⟩ := Metric.mem_nhds_iff.mp hd
  obtain ⟨C,hC⟩ := ((isCompact_closedBall t δ).prod (isCompact_uIcc (a:=a) (b:=b))).exists_bound_of_continuousOn cg.continuousOn
  have hf (s : ℝ) : Continuous (F s) := cf.comp (continuous_const.prodMk continuous_id)
  have hg : Continuous (G t) := cg.comp (continuous_const.prodMk continuous_id)
  apply (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) (bound := fun _ => C) (Metric.ball_mem_nhds _ hδ)
    (Eventually.of_forall fun s => (hf s).aestronglyMeasurable)
    ((hf t).intervalIntegrable a b) hg.aestronglyMeasurable
    (Eventually.of_forall fun x hx s hs => hC (s,x)
      ⟨Metric.ball_subset_closedBall hs,uIoc_subset_uIcc hx⟩)
    intervalIntegrable_const (Eventually.of_forall fun x hx s hs => sub hs x (uIoc_subset_uIcc hx))).2

lemma param {F G : ℝ → ℝ → ℝ} (cf : Continuous (Function.uncurry F))
    (cg : Continuous (Function.uncurry G)) {t : ℝ}
    (hd : ∀ᶠ s in 𝓝 t, ∀ x, HasDerivAt (fun u => F u x) (G s x) s)
    (a b : ℝ) :
    HasDerivAt (fun s => ∫ x in a..b, F s x) (∫ x in a..b, G t x) t := by
  exact paramBox a b cf cg (hd.mono fun _ h x _ => h x)

abbrev Field := ℝ × ℝ → ℝ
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

variable {P : ℝ}

lemma periodicDeriv {f g : ℝ → ℝ} (p : Function.Periodic f P)
    (d : ∀ x, HasDerivAt f (g x) x) : Function.Periodic g P := by
  intro x
  have k := (d (x+P)).comp_add_const x P
  have j : (fun y => f (y+P)) = f := funext p
  rw [j] at k
  exact k.unique (d x)

namespace Solution
noncomputable section
variable (s : Solution P)

/-- Energy per unit length, with no factor of one half. -/
def energy (t : ℝ) := (∫ x in (0 : ℝ)..P, s.u (t,x)^2) / P

-- Periodicity of the derivatives follows from periodicity of u.
lemma pb (t : ℝ) (ht : 0 ≤ t) : Function.Periodic (fun x => s.b (t,x)) P :=
  periodicDeriv (s.pu t ht) (s.du t ht)

lemma pc (t : ℝ) (ht : 0 ≤ t) : Function.Periodic (fun x => s.c (t,x)) P :=
  periodicDeriv (s.pb t ht) (s.db t ht)

lemma pd (t : ℝ) (ht : 0 ≤ t) : Function.Periodic (fun x => s.d (t,x)) P :=
  periodicDeriv (s.pc t ht) (s.dc t ht)

-- The fields b, c, d, e are the first four spatial derivatives of u.
-- In particular s.e is a derivative, whereas s.energy is the paper's e(t).
-- Equations (1)–(2) give h_t = F and u_t = U = F_x. Integrating u from
-- 0 to x leaves h(t,0) free. Integrating F at x = 0 fixes precisely the
-- missing function of time, so the drift has no extra additive term.
def F (z : ℝ × ℝ) := -s.u z ^2/2 - s.b z - s.d z
def U (z : ℝ × ℝ) := -s.u z*s.b z - s.c z - s.e z
def height (z : ℝ × ℝ) :=
  (∫ x in (0 : ℝ)..z.2, s.u (z.1,x)) + ∫ t in (0 : ℝ)..z.1, s.F (t,0)
@[fun_prop] lemma cF : Continuous s.F := by
  unfold F
  have cu := s.cu
  have cb := s.cb
  have cd := s.cd
  fun_prop
@[fun_prop] lemma cU : Continuous s.U := by
  unfold U
  have a := s.cu
  have b := s.cb
  have c := s.cc
  have d := s.ce
  fun_prop
@[fun_prop] lemma ch : Continuous s.height := by
  unfold height
  have a := s.cu
  fun_prop
lemma slice {f : Field} (cf : Continuous f) (t : ℝ) : Continuous (fun x => f (t,x)) :=
  cf.comp (continuous_const.prodMk continuous_id)
lemma ph (t : ℝ) (ht : 0 ≤ t) : Function.Periodic (fun x => s.height (t,x)) P := by
  intro x
  simp only [height]
  have c := slice s.cu t
  have h := (s.pu t ht).intervalIntegral_add_eq x 0
  rw [zero_add,s.zero t ht] at h
  rw [← integral_add_adjacent_intervals (c.intervalIntegrable 0 x) (c.intervalIntegrable x (x+P)),h,add_zero]

lemma hx (t x : ℝ) : HasDerivAt (fun y => s.height (t,y)) (s.u (t,x)) x := by
  have c := slice s.cu t
  exact (integral_hasDerivAt_right (c.intervalIntegrable 0 x)
    (c.stronglyMeasurableAtFilter _ _) c.continuousAt).add_const (∫ u in (0 : ℝ)..t, s.F (u,0))
lemma fx {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    HasDerivAt (fun y => s.F (t,y)) (s.U (t,x)) x := by
  apply (((((s.du t ht x).pow 2).neg.div_const 2).fun_sub (s.db t ht x)).fun_sub
    (s.dd t ht x)).congr_deriv
  norm_num [U]; ring

lemma ht {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun y => s.height (y,x)) (s.F (t,x)) t := by
  have h := param (F := fun t y => s.u (t,y)) (G := fun t y => s.U (t,y)) s.cu s.cU
    ((eventually_gt_nhds ht).mono fun y hy => s.pde y hy) 0 x
  have c : Continuous (fun z : ℝ => s.F (z,0)) := by fun_prop
  have h' := integral_hasDerivAt_right (c.intervalIntegrable 0 t)
    (c.stronglyMeasurableAtFilter _ _) c.continuousAt
  apply (h.fun_add h').congr_deriv
  rw [integral_eq_sub_of_hasDerivAt (fun y _ => s.fx ht.le y) ((slice s.cU t).intervalIntegrable _ _)]
  ring

-- §2.1, (6) in integrated form. Periodicity removes the spatial
-- derivatives in F. A drop in mean height thus measures half the energy
-- integrated over the same time interval.
lemma drift (T : ℝ) (hT : 0 ≤ T) :
    (∫ t in (0 : ℝ)..T, s.energy t) = 2*(mean s.height P 0 - mean s.height P T) := by
  have cm : Continuous (mean s.height P) := by unfold mean; fun_prop
  have ce : Continuous s.energy := by
    have cu := s.cu
    unfold energy
    fun_prop
  have der : ∀ t ∈ Ioo 0 T, HasDerivAt (mean s.height P) ((-1/2)*s.energy t) t := by
    intro t ht
    have h := param (F := fun t y => s.height (t,y)) (G := fun t y => s.F (t,y)) s.ch s.cF
      ((eventually_gt_nhds ht.1).mono fun _ hy => s.ht hy) 0 P
    apply (h.div_const P).congr_deriv
    have b := (slice s.cb t).intervalIntegrable (μ := volume) 0 P
    have d := (slice s.cd t).intervalIntegrable (μ := volume) 0 P
    have i := ((slice s.cu t).pow 2).intervalIntegrable (μ := volume) 0 P
    have b0 := integral_eq_sub_of_hasDerivAt (fun x _ => s.du t ht.1.le x) b
    have d0 := integral_eq_sub_of_hasDerivAt (fun x _ => s.dc t ht.1.le x) d
    have ub := s.pu t ht.1.le 0
    have cd := s.pc t ht.1.le 0
    simp only [zero_add] at ub cd
    have j : IntervalIntegrable (fun x => -s.u (t,x)^2 / 2) volume 0 P := i.neg.div_const 2
    unfold F energy
    rw [intervalIntegral.integral_sub (j.sub b) d,
      intervalIntegral.integral_sub j b, b0,d0,ub,cd,
      intervalIntegral.integral_div,intervalIntegral.integral_neg]
    ring
  have h := integral_eq_sub_of_hasDerivAt_of_le hT cm.continuousOn der
    ((continuous_const.mul ce).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at h
  linarith
lemma per {f : ℝ → ℝ} (p : Function.Periodic f P) (n : ℕ)
    {x y : ℝ} (hx : |x| = (n : ℝ)*P) : f (x+y) = f y := by
  by_cases h : 0 ≤ x
  · rw [abs_of_nonneg h] at hx
    rw [hx,add_comm,← nsmul_eq_mul]
    exact p.nsmul n y
  · rw [abs_of_neg (lt_of_not_ge h)] at hx
    rw [show x+y = y-n • P by rw [nsmul_eq_mul]; linarith]
    exact (p.nsmul n).sub_eq y

lemma all_lower {f : ℝ → ℝ} (hp : 0 < P) (per : Function.Periodic f P)
    {a : ℝ} (h : ∀ y ∈ Icc 0 P, a ≤ f y) (x : ℝ) : a ≤ f x := by
  obtain ⟨y,hy,eq⟩ := per.exists_mem_Ico hp x 0
  rw [zero_add] at hy
  rw [eq]
  exact h y (Ico_subset_Icc_self hy)

end
end Solution
end
end KS

end

/-! ## Derivatives in moving coordinates -/
section
open KS Filter Topology Set MeasureTheory intervalIntegral
namespace Ext
noncomputable section

theorem along {f u : ℝ × ℝ → ℝ} (cu : Continuous u)
    (hx : ∀ t, 0 ≤ t → ∀ x, HasDerivAt (fun z => f (t,z)) (u (t,x)) x)
    {t x F : ℝ} (ht : 0 < t) (df : HasDerivAt (fun z => f (z,x)) F t) (p : ℝ) :
    HasDerivAt (fun z => f (z,x+p*(z-t))) (F+p*u (t,x)) t := by
  let U := fun z w : ℝ => u (z,x+p*(z-t)*w)
  let J := fun z => ∫ w in (0:ℝ)..1, U z w
  have c : Continuous J := continuous_parametric_intervalIntegral_of_continuous'
    (f := U) (by unfold U Function.uncurry; fun_prop) _ _
  have h (z : ℝ) (hz : 0 ≤ z) :
      f (z,x+p*(z-t)) - f (z,x) = p*(z-t)*J z := by
    unfold J
    rw [← intervalIntegral.integral_const_mul]
    have hh : ∀ w ∈ uIcc (0:ℝ) 1, HasDerivAt (fun w => f (z,x+p*(z-t)*w))
        (p*(z-t)*U z w) w := by
      intro w _
      apply ((hx z hz _).comp w (((hasDerivAt_id' w).const_mul (p*(z-t))).const_add x)).congr_deriv
      unfold U; ring
    rw [integral_eq_sub_of_hasDerivAt hh ((show Continuous (fun w => p*(z-t)*U z w)
      by unfold U; fun_prop).intervalIntegrable _ _)]
    simp
  have j : J t = u (t,x) := by simp [J,U,intervalIntegral.integral_const]
  have tj : Tendsto J (𝓝[≠] t) (𝓝 (u (t,x))) := by
    rw [← j]; exact c.continuousAt.continuousWithinAt
  rw [hasDerivAt_iff_tendsto_slope]
  apply ((hasDerivAt_iff_tendsto_slope.mp df).add (tendsto_const_nhds.mul tj)).congr'
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht)] with z hz hz'
  have ne : z-t ≠ 0 := sub_ne_zero.mpr hz
  simp only [slope_def_field,sub_self,mul_zero,add_zero]
  rw [show f (z,x+p*(z-t)) = f (z,x)+p*(z-t)*J z by linarith [h z (show 0 < z from hz').le]]
  field_simp
  ring

-- A Film retains the local differential identities needed in §§2–4.
-- This lets the comparison proof work in a moving frame as well. A tilt
-- can change the mean slope, so periodicity up to a linear term is supplied
-- separately when estimating the gap far from the center.
structure Film where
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
  hx : ∀ t, 0 ≤ t → ∀ x, HasDerivAt (fun z => h (t,z)) (u (t,x)) x
  ux : ∀ t, 0 ≤ t → ∀ x, HasDerivAt (fun z => u (t,z)) (b (t,x)) x
  bx : ∀ t, 0 ≤ t → ∀ x, HasDerivAt (fun z => b (t,z)) (c (t,x)) x
  cx : ∀ t, 0 ≤ t → ∀ x, HasDerivAt (fun z => c (t,z)) (d (t,x)) x
  dx : ∀ t, 0 ≤ t → ∀ x, HasDerivAt (fun z => d (t,z)) (e (t,x)) x
  ht : ∀ t, 0 < t → ∀ x, HasDerivAt (fun z => h (z,x)) (-u (t,x)^2/2-b (t,x)-d (t,x)) t
  ut : ∀ t, 0 < t → ∀ x, HasDerivAt (fun z => u (z,x)) (-u (t,x)*b (t,x)-c (t,x)-e (t,x)) t

def film {P : ℝ} (s : Solution P) : Film where
  h := s.height
  u := s.u
  b := s.b
  c := s.c
  d := s.d
  e := s.e
  ch := s.ch
  cu := s.cu
  cb := s.cb
  cc := s.cc
  cd := s.cd
  ce := s.ce
  hx t _ := s.hx t
  ux := s.du
  bx := s.db
  cx := s.dc
  dx := s.dd
  ht _ ht := s.ht ht
  ut := s.pde

namespace Film
variable (s : Film)
def F (z : ℝ × ℝ) := -s.u z^2/2-s.b z-s.d z
def U (z : ℝ × ℝ) := -s.u z*s.b z-s.c z-s.e z
attribute [fun_prop] ch cu cb cc cd ce
@[fun_prop] lemma cF : Continuous s.F := by unfold F; fun_prop
@[fun_prop] lemma cU : Continuous s.U := by unfold U; fun_prop
lemma fx {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    HasDerivAt (fun y => s.F (t,y)) (s.U (t,x)) x := by
  apply (((((s.ux t ht x).pow 2).neg.div_const 2).fun_sub (s.bx t ht x)).fun_sub
    (s.dx t ht x)).congr_deriv
  norm_num [U]; ring
end Film
end
end Ext
end
