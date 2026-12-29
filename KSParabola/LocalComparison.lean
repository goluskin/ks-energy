module

public import KSParabola.Frame

@[expose] public section

/-!
# Local comparison at a point of contact (Lemma 3, §4)

The terminal profile touches a supporting parabola as in (17).
We seek an upper bound on a weighted average one time unit earlier.
In the translated coordinates of Frame, contact is at (2,0) and the
quantity to bound is H 1 0. Assume it exceeds the target in Appendix A.
Travel along straight paths then gives lower bounds on averages of the
gap. At the variation threshold these imply pointwise bounds strong
enough to apply the barrier while the vertex rises and then falls.

The proof is assembled in contact. Its corollary contactFrame returns
to the coordinates of the solution for use in §§5 and 6.3.
-/

/-! ## Exact kernel mass, cost and first moment -/
section
namespace Ext
open Set KS MeasureTheory intervalIntegral
noncomputable section
-- The kernel φ of §4.1 is W divided by its mass on [−1,1].
-- The polynomial primitives below evaluate the mass and the cost in (18)
-- exactly before the cost is rounded up for travel.
def W (x : ℝ) := (1-x^2)^6
def W1 (x : ℝ) := -12*x*(1-x^2)^5
def W2 (x : ℝ) := -12*(1-x^2)^5+120*x^2*(1-x^2)^4
def W3 (x : ℝ) := 360*x*(1-x^2)^4-960*x^3*(1-x^2)^3
@[fun_prop] lemma cw : Continuous W := by unfold W; fun_prop
lemma wp (x) : 0 ≤ W x := by unfold W; positivity
def mass := ∫ x in (-1:ℝ)..1, W x
/-- Integrand of the unnormalized path cost in (18), after polynomial cancellation. -/
def kernelCost (x : ℝ) := (-12*x*(1-x^2)^2+360*x*(1-x^2)-960*x^3)^2/2

/-- A primitive of the unnormalized kernel. -/
def MassInt (x : ℝ) := (1/13)*x^13 + (-6/11)*x^11 + (5/3)*x^9 + (-20/7)*x^7 + (3)*x^5 + (-2)*x^3 + (1)*x^1
lemma dMassInt (x : ℝ) : HasDerivAt MassInt (W x) x := by
  have h := hasDerivAt_id' x
  have top := ((h.pow 13).const_mul (1/13)).fun_add ((h.pow 11).const_mul (-6/11))
  have mid := (top.fun_add ((h.pow 9).const_mul (5/3))).fun_add ((h.pow 7).const_mul (-20/7))
  have low := (mid.fun_add ((h.pow 5).const_mul 3)).fun_add ((h.pow 3).const_mul (-2))
  apply (low.fun_add ((h.pow 1).const_mul 1)).congr_deriv
  norm_num [W,kernelCost]; ring

/-- A primitive of the polynomial cost after cancelling the kernel zeros. -/
def CostInt (x : ℝ) := (72/11)*x^11 + (1728)*x^9 + (119376)*x^7 + (-451008/5)*x^5 + (20184)*x^3
lemma dCostInt (x : ℝ) : HasDerivAt CostInt (kernelCost x) x := by
  have h := hasDerivAt_id' x
  have top := ((h.pow 11).const_mul (72/11)).fun_add ((h.pow 9).const_mul 1728)
  have mid := (top.fun_add ((h.pow 7).const_mul 119376)).fun_add ((h.pow 5).const_mul (-451008/5))
  apply (mid.fun_add ((h.pow 3).const_mul 20184)).congr_deriv
  norm_num [W,kernelCost]; ring

lemma mass_eq : mass = 2048/3003 := by
  rw [mass,integral_eq_sub_of_hasDerivAt (fun x _ => dMassInt x) (cw.intervalIntegrable _ _)]
  norm_num [MassInt]
@[fun_prop] lemma continuous_kernelCost : Continuous kernelCost := by unfold kernelCost; fun_prop
lemma costInt : (∫ x in (-1:ℝ)..1, kernelCost x) = mass*(2996721/20) := by
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => dCostInt x) (continuous_kernelCost.intervalIntegrable _ _),mass_eq]
  norm_num [CostInt]
lemma mp : 0 < mass := by linarith [mass_eq]
def avg (f : ℝ → ℝ) := (∫ x in (-1:ℝ)..1, W x*f x)/mass
lemma leAvg {f : ℝ → ℝ} (cf : Continuous f) {a : ℝ}
    (h : ∀ x ∈ Icc (-1:ℝ) 1, a ≤ f x) : a ≤ avg f := by
  rw [avg,le_div_iff₀ mp,mul_comm a,mass,← intervalIntegral.integral_mul_const]
  exact integral_mono_on (by norm_num) ((cw.mul continuous_const).intervalIntegrable _ _)
    ((cw.mul cf).intervalIntegrable _ _) (fun x hx => mul_le_mul_of_nonneg_left (h x hx) (wp x))

lemma dw (x : ℝ) : HasDerivAt W (W1 x) x ∧ HasDerivAt W1 (W2 x) x ∧ HasDerivAt W2 (W3 x) x := by
  have h := (hasDerivAt_id' x)
  have a := (h.pow 2).const_sub 1
  refine ⟨(a.pow 6).congr_deriv ?_,((h.const_mul (-12)).fun_mul (a.pow 5)).congr_deriv ?_,
    (((a.pow 5).const_mul (-12)).fun_add (((h.pow 2).const_mul 120).fun_mul (a.pow 4))).congr_deriv ?_⟩
  all_goals norm_num [W1,W2,W3]; ring

lemma cost (x u v : ℝ) :
    W x*(-u^2/2+v*u)+(W1 x+W3 x)*u ≤ W x*(v^2/2)+kernelCost x+v*(W1 x+W3 x) := by
  let l := (1-x^2)^3
  let b := -12*x*(1-x^2)^2+360*x*(1-x^2)-960*x^3
  have eq : W1 x+W3 x = l*b := by unfold W1 W3 l b; ring
  have w : W x = l^2 := by unfold W l; ring

  rw [eq,w,show kernelCost x = b^2/2 by rfl]
  linarith only [sq_nonneg (l*u-l*v-b)]

lemma affine (a b : ℝ) : (∫ x in (-1:ℝ)..1, W x*(a+b*x)) = a*mass := by
  have d (x : ℝ) : HasDerivAt (fun y => a*MassInt y-b*(1-y^2)^7/14) (W x*(a+b*x)) x := by
    apply (((dMassInt x).const_mul a).fun_sub (((((hasDerivAt_id' x).pow 2).const_sub 1).pow 7).const_mul b |>.div_const 14)).congr_deriv
    norm_num [W]; ring
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => d x)
    ((show Continuous (fun x => W x*(a+b*x)) by fun_prop).intervalIntegrable _ _),mass_eq]
  norm_num [MassInt]; ring
lemma avgLeLine {f : ℝ → ℝ} (cf : Continuous f) {a : ℝ} (b : ℝ)
    (h : ∀ x ∈ Icc (-1:ℝ) 1, f x ≤ a+b*x) : avg f ≤ a := by
  rw [avg,div_le_iff₀ mp,← affine a b]
  exact integral_mono_on (by norm_num) ((cw.mul cf).intervalIntegrable _ _)
    ((cw.mul (show Continuous (fun x => a+b*x) by fun_prop)).intervalIntegrable _ _) (fun x hx => mul_le_mul_of_nonneg_left (h x hx) (wp x))
lemma leAvgLine {f : ℝ → ℝ} (cf : Continuous f) {a : ℝ} (b : ℝ)
    (h : ∀ x ∈ Icc (-1:ℝ) 1, a+b*x ≤ f x) : a ≤ avg f := by
  rw [avg,le_div_iff₀ mp,← affine a b]
  exact integral_mono_on (by norm_num) ((cw.mul (show Continuous (fun x => a+b*x) by fun_prop)).intervalIntegrable _ _)
    ((cw.mul cf).intervalIntegrable _ _) (fun x hx => mul_le_mul_of_nonneg_left (h x hx) (wp x))
end
end Ext
end

/-! ## Moving averages along straight paths -/
section
namespace Ext.Film
open Set KS MeasureTheory intervalIntegral Filter Topology
noncomputable section
variable (s : Film)
lemma pathRate {t : ℝ} (ht : 0 ≤ t) (y v : ℝ) :
    avg (fun x => s.F (t,y+x)+v*s.u (t,y+x)) ≤ v^2/2+149999 := by
  let u := fun x => s.u (t,y+x)
  let b := fun x => s.b (t,y+x)
  let c := fun x => s.c (t,y+x)
  let d := fun x => s.d (t,y+x)
  let J := fun x => -W x*u x-W x*c x+W1 x*b x-W2 x*u x+v*(W x+W2 x)
  let I := fun x => W x*(s.F (t,y+x)+v*s.u (t,y+x))
  have ci : Continuous I := by unfold I; fun_prop
  have cj : Continuous J := by unfold J W1 W2 u b c; fun_prop
  have bound (x) :
      I x-(W x*(v^2/2)+kernelCost x) ≤ deriv J x ∧ DifferentiableAt ℝ J x := by
    have a := (hasDerivAt_id' x).const_add y
    have du : HasDerivAt u (b x) x := ((s.ux t ht _).comp x a).congr_deriv (mul_one _)
    have db : HasDerivAt b (c x) x := ((s.bx t ht _).comp x a).congr_deriv (mul_one _)
    have dc : HasDerivAt c (d x) x := ((s.cx t ht _).comp x a).congr_deriv (mul_one _)
    obtain ⟨hw,h1,h2⟩ := dw x
    have j1 := (hw.fun_neg.fun_mul du).fun_sub (hw.fun_mul dc)
    have j2 := (j1.fun_add (h1.fun_mul db)).fun_sub (h2.fun_mul du)
    have dj := j2.fun_add ((hw.fun_add h2).const_mul v)
    refine ⟨?_,dj.differentiableAt⟩
    unfold J
    rw [dj.deriv]
    change W x*(-u x^2/2-b x-d x+v*u x)-(W x*(v^2/2)+kernelCost x) ≤ _
    linarith only [cost x (u x) v]
  have cv := cw.point_mul (continuous_const (y:=v^2/2))
  have cc := continuous_kernelCost
  have h := integral_le_sub_of_hasDeriv_right_of_le (show (-1:ℝ) ≤ 1 by norm_num)
    cj.continuousOn (g' := deriv J) (fun x _ => (bound x).2.hasDerivAt.hasDerivWithinAt)
    (ci.point_sub (cv.point_add cc)).integrableOn_Icc (fun x _ => (bound x).1)
  rw [intervalIntegral.integral_sub (ci.intervalIntegrable _ _) ((cv.point_add cc).intervalIntegrable _ _),
    intervalIntegral.integral_add (cv.intervalIntegrable _ _) (cc.intervalIntegrable _ _),
    intervalIntegral.integral_mul_const,costInt,
    show J 1 = 0 by norm_num [J,W,W1,W2],show J (-1) = 0 by norm_num [J,W,W1,W2]] at h
  change (∫ x in (-1:ℝ)..1, I x)/mass ≤ _
  rw [div_le_iff₀ mp]
  change _ - (mass * (v^2/2) + mass*(2996721/20)) ≤ _ at h
  have mm := mp
  linarith

-- Film.H t y denotes the weighted local average of g about y at time t.
-- The scalar H in §4.2 is its value at (1,0) in these coordinates.
def H (t y : ℝ) := avg (fun x => s.h (t,y+x))
lemma travel {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (y v : ℝ) :
    s.H b (y+v*(b-a)) ≤ s.H a y+(b-a)*(v^2/2+149999) := by
  let z := fun t => y+v*(t-a)
  let M := fun t => s.H t (z t)-t*(v^2/2+149999)
  have cm : Continuous M := by unfold M H avg z; fun_prop
  have h : AntitoneOn M (Icc a b) := by
    have dh (t) (ht : t ∈ interior (Icc a b)) :
        HasDerivAt M (avg (fun x => s.F (t,z t+x)+v*s.u (t,z t+x)) - (v^2/2+149999)) t := by
      rw [interior_Icc] at ht
      have ht0 := lt_of_le_of_lt ha ht.1
      have j := param (F:=fun t x => W x*s.h (t,z t+x))
        (G:=fun t x => W x*(s.F (t,z t+x)+v*s.u (t,z t+x)))
        (by unfold Function.uncurry z; fun_prop) (by unfold Function.uncurry z; fun_prop)
        (t:=t) (by
          filter_upwards [eventually_gt_nhds ht0] with r hr
          intro x
          apply HasDerivAt.const_mul
          have dd := along s.cu s.hx hr (s.ht r hr (z r+x)) v
          convert dd using 1
          ext w
          unfold z; ring_nf
          rfl) (-1) 1
      exact ((j.div_const mass).fun_sub ((hasDerivAt_id' t).mul_const (v^2/2+149999))).congr_deriv (by rw [one_mul]; rfl)
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b) cm.continuousOn
      (fun t ht => (dh t ht).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [(dh t ht).deriv]
    exact sub_nonpos.mpr (s.pathRate (ha.trans (interior_subset ht).1) _ _)
  have hh := h (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  simp only [M,z,sub_self,mul_zero,add_zero] at hh
  linarith
end
end Ext.Film
end

/-! ## Waiting and travelling to the origin -/
section
namespace Ext.Film
open KS Set MeasureTheory intervalIntegral
noncomputable section
variable (s : Film)
/-- The tangent to the square at the comparison radius provides a uniform tail estimate. -/
lemma largeSquare (x : ℝ) : 200000*|x|-100000^2 ≤ x^2 := by
  linarith [sq_abs x,sq_nonneg (|x|-100000)]

-- Equations (19)–(22). Waiting uses the terminal support everywhere.
-- Travelling uses the large average at the origin. To pass from a weighted
-- average to the value at its center, use (10) over the kernel support.
/-- Waiting gives the first inequality. During the rise a trip to the origin
also captures a fraction of the assumed large average. Within one unit of
the edge the averaging kernel no longer fits, so use quadratic growth. -/
lemma paths {m : ℝ → ℝ} {t D L N : ℝ}
    (ht : t ∈ Icc (0:ℝ) 2) (hd : D ≤ 0)
    (gr : ∀ x, x^2/8-N ≤ s.h (t,x)+x^2/6) (hl : N+100000 ≤ L) (hn : 1024 ≤ N)
    (term : ∀ x, -x^2/12 ≤ s.h (2,x)) (big : 6000000000 < s.H 1 0)
    (ok : ∀ x, δ ≤ s.gap m D (t,x))
    (var : ∀ x ∈ Icc (-L) L, ∀ y ∈ Icc (-L) L,
      Real.log (s.gap m D (t,y))-Real.log (s.gap m D (t,x)) ≤ 1/5+|y-x|/4)
    (x : ℝ) (hx : x ∈ Ioo (-L) L) :
    x^2/12-300000 ≤ 8/5*s.gap m D (t,x)+m t ∧
    (t ≤ 1/2 → x^2/32+299700000 ≤ 8/5*s.gap m D (t,x)+m t) := by
  have pa := dp.trans_le (ok x)
  by_cases h : L-1 ≤ |x|
  · have j := largeSquare x
    have g := gr x
    have b : x^2/8-N ≤ s.gap m D (t,x)+m t := by simp only [gap]; linarith [dp]
    constructor
    · linarith
    intro; linarith [sq_nonneg x]
  obtain ⟨xl,xr⟩ := abs_lt.mp (lt_of_not_ge h)
  have h1 : s.H t x ≤ 8/5*s.gap m D (t,x)-x^2/6+m t := by
    apply avgLeLine (by fun_prop) (-x/3)
    intro y hy
    have mem : x+y ∈ Icc (-L) L := ⟨by linarith [hy.1],by linarith [hy.2]⟩
    have v := var x (Ioo_subset_Icc_self hx) (x+y) mem
    rw [add_sub_cancel_left] at v
    have h2 := rho pa (dp.trans_le (ok (x+y))) (by linarith [abs_le.mpr hy])
    have q : s.h (t,x+y)+(x+y)^2/6-m t ≤ s.gap m D (t,x+y) := by
      simp only [gap]; linarith [dp]
    linarith [sq_nonneg y]
  have h3 : -x^2/12-1/12 ≤ s.H 2 x := by
    apply leAvgLine (by fun_prop) (-x/6)
    intro y hy
    have yy : y^2 ≤ 1 := by nlinarith [hy.1,hy.2]
    linarith [term (x+y)]
  have h4 := s.travel ht.1 ht.2 x 0
  simp only [zero_mul,add_zero] at h4
  have wait : x^2/12-300000 ≤ 8/5*s.gap m D (t,x)+m t := by
    linarith [ht.1]
  refine ⟨wait,?_⟩
  intro ts
  have pt : 0 < 1-t := by linarith
  have h6 := s.travel ht.1 (show t ≤ 1 by linarith) x (-x/(1-t))
  rw [div_mul_cancel₀ _ pt.ne',add_neg_cancel] at h6
  have co : (1-t)*((-x/(1-t))^2/2+149999) ≤ x^2+150000 := by
    have j : x^2/(1-t) ≤ 2*x^2 := by
      rw [div_le_iff₀ pt]; linarith [mul_le_mul_of_nonneg_left ts (sq_nonneg x)]
    rw [div_pow,neg_sq]
    have e : (1-t)*(x^2/(1-t)^2)=x^2/(1-t) := by field_simp
    linarith [ht.1]
  linarith [sq_nonneg x]
end
end Ext.Film
end

/-! ## Raising and lowering the vertex -/
section
namespace Ext.Film
open KS Set MeasureTheory intervalIntegral Filter Topology
noncomputable section
-- The paper compares two heights at t* = −3/2 (Figure 2). Here we
-- argue by contradiction with H > K = 6 × 10⁹. In (23) we can replace
-- H by K, giving the fixed height 155700000 at the switch. Start the
-- descent there. It has the rate in (24)–(25), but its amplitude is
-- chosen to match the rise. The bound wBound ensures fall 2 ≥ 0.
-- Joining the phases lets chooseMin use one shift for the whole strip.
/-- Time is shifted to [0,2]. On [i,1/2] this is 6000/t. The maximum
extends the expression continuously to times before the chosen starting time i. -/
def z (i t : ℝ) := 6000/max (i/2) t
def rise (i t : ℝ) := 299700000-z i t^2
def w (t : ℝ) := 157000000*Real.exp (-3*(t-1/2))-1000000
def fall (t : ℝ) := w t-300000
/-- Both phases equal 155700000 at the switch. Clamping the times joins
the curves continuously and keeps their derivatives separate. -/
def path (i t : ℝ) := rise i (min t (1/2))+fall (max t (1/2))-155700000
variable {i t : ℝ}
lemma cz (hi : 0 < i) : Continuous (z i) := by
  unfold z; fun_prop (disch := intro x; exact ((half_pos hi).trans_le (le_max_left _ _)).ne')
lemma cr (hi : 0 < i) : Continuous (rise i) := by have := cz hi; unfold rise; fun_prop
@[fun_prop] lemma cw' : Continuous w := by unfold w; fun_prop
@[fun_prop] lemma cf : Continuous fall := by unfold fall; fun_prop
lemma cp (hi : 0 < i) : Continuous (path i) := by have := cr hi; unfold path; fun_prop
lemma up (ht : t ≤ 1/2) : path i t = rise i t := by
  rw [path,min_eq_left ht,max_eq_right ht]; norm_num [fall,w]
lemma down (hi : i ≤ 1/2) (ht : 1/2 ≤ t) : path i t = fall t := by
  rw [path,min_eq_right ht,max_eq_left ht]
  norm_num [rise,z,max_eq_right (by linarith : i/2 ≤ 1/2)]
lemma high (hi : 0 < i) (ht : t ∈ Icc i (1/2)) : 12000 ≤ z i t := by
  rw [z,max_eq_right (by linarith [ht.1] : i/2 ≤ t),le_div_iff₀ (hi.trans_le ht.1)]
  linarith [ht.2]
lemma dr (hi : 0 < i) (ht : i < t) : HasDerivAt (rise i) (z i t^3/3000) t := by
  have p := hi.trans ht
  have a : HasDerivAt (z i) (-6000/t^2) t := by
    apply HasDerivAt.congr_of_eventuallyEq (((hasDerivAt_const t (6000:ℝ)).div (hasDerivAt_id' t) p.ne').congr_deriv (by ring))
    filter_upwards [eventually_gt_nhds ht] with x hx
    exact congrArg (fun y => (6000:ℝ)/y) (max_eq_right (by linarith : i/2 ≤ x))
  apply ((a.pow 2).const_sub 299700000).congr_deriv
  rw [z,max_eq_right (by linarith : i/2 ≤ t)]
  norm_num; field_simp; ring
lemma df (t : ℝ) : HasDerivAt fall (-3*(w t+1000000)) t := by
  apply ((((((((hasDerivAt_id' t).sub_const (1/2)).const_mul (-3)).exp).const_mul 157000000).sub_const 1000000).sub_const 300000)).congr_deriv
  unfold w; ring
lemma wBound (ht : t ∈ Icc (1/2:ℝ) 2) : 1300000 ≤ w t+1000000 ∧ w t ≤ 156000000 := by
  have r := pow_le_pow_left₀ (Real.exp_pos _).le expSmall 10
  rw [← Real.exp_natCast_mul,show ((10:ℕ):ℝ)*(9/20) = 9/2 by norm_num] at r
  have q : Real.exp (3*(t-1/2)) ≤ 110 := (Real.exp_le_exp.mpr (by linarith [ht.2] : 3*(t-1/2) ≤ 9/2)).trans (r.trans (by norm_num))
  have a := (one_div_le_one_div_of_le (Real.exp_pos _) q)
  rw [one_div,one_div,← Real.exp_neg,← neg_mul] at a
  have b := Real.exp_le_one_iff.mpr (by linarith [ht.1] : -3*(t-1/2) ≤ 0)
  unfold w; constructor <;> linarith
lemma pathTop (hi : i ≤ 1/2) (ht : t ∈ Icc i 2) : path i t ≤ 300000000 := by
  rcases le_total t (1/2) with h|h
  · rw [up h,rise]; linarith [sq_nonneg (z i t)]
  rw [down hi h,fall]; linarith [(wBound ⟨h,ht.2⟩).2]
end
end Ext.Film
end

/-! ## The spacetime minimum of the unshifted gap -/
section
namespace Ext.Film
open KS Set MeasureTheory intervalIntegral Filter Topology
noncomputable section
variable (s : Film)
lemma tailEst {i N t x : ℝ} (hn : 1024 ≤ N) (hi : i ≤ 1/2) (ht : t ∈ Icc i 2)
    (gr : x^2/8-N ≤ s.h (t,x)+x^2/6) (hx : N+100000 ≤ |x|) :
    x^2/32 ≤ s.gap (path i) 0 (t,x) := by
  have j := largeSquare x
  dsimp only [gap]; linarith [pathTop hi ht,dp,sq_nonneg x]

-- The time S of closest approach need not coincide with the switch
-- or the final contact. A single constant shift works on both phases
-- and preserves the speed estimates used to verify Pay.
/-- Subtract the minimum over the whole strip, then add δ. The resulting
gap reaches δ somewhere, and the shift only increases the original gap. -/
lemma chooseMin {i N : ℝ} (pi : 0 < i) (hi : i ≤ 1/2) (hn : 1024 ≤ N)
    (gr : ∀ t ∈ Icc (0:ℝ) 2, ∀ x, x^2/8-N ≤ s.h (t,x)+x^2/6)
    (zero : s.h (2,0) = 0) :
    ∃ D S y, S ∈ Icc i 2 ∧ D ≤ 0 ∧ s.gap (path i) D (S,y) = δ ∧
      ∀ t ∈ Icc i 2, ∀ x, δ ≤ s.gap (path i) D (t,x) := by
  let M := N+100000
  have hm : 1 ≤ M := by unfold M; linarith
  let f := s.gap (path i) 0
  have c := cp pi
  have cf : Continuous f := by unfold f gap; fun_prop
  have m : ((2:ℝ),(0:ℝ)) ∈ (Icc i 2) ×ˢ Icc (-M) M :=
    ⟨⟨by linarith,le_rfl⟩,by linarith,by linarith⟩
  obtain ⟨⟨S,y⟩,hs,h⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn ⟨_,m⟩ cf.continuousOn
  have d : f (S,y) ≤ f (2,0) := h m
  let D := f (S,y)-δ
  have hd : D ≤ 0 := by
    have df : f (2,0) ≤ δ := by
      simp only [f,gap,zero,down hi (by norm_num : (1:ℝ)/2 ≤ 2),fall]
      linarith [(wBound (t:=2) ⟨by norm_num,le_rfl⟩).1]
    unfold D; linarith
  refine ⟨D,S,y,hs.1,hd,by unfold D f gap; dsimp; ring,?_⟩
  intro t ht x
  by_cases hx : x ∈ Icc (-M) M
  · have j : f (S,y) ≤ f (t,x) := h ⟨ht,hx⟩
    unfold D f gap at *; dsimp only at *; linarith
  have a := lt_of_not_ge (mt abs_le.mp hx)
  have b := pow_le_pow_left₀ (by linarith : 0 ≤ M) a.le 2
  rw [sq_abs] at b
  have e := s.tailEst hn hi ht (gr t ⟨pi.le.trans ht.1,ht.2⟩ x) a.le
  dsimp only [gap] at e ⊢
  have l : 10 ≤ M := by unfold M; linarith
  nlinarith [ds]
end
end Ext.Film
end

/-! ## Threshold costs during the two phases -/
section
open Ext Set MeasureTheory intervalIntegral
namespace Ext.Film
noncomputable section
variable {L : ℝ} {A r : ℝ → ℝ}
-- During the rise the extra lower bound from travel offsets positive
-- vertex speed. During descent the negative speed itself helps control
-- the small gaps, as in the record argument.
lemma risingCost (pa : ∀ x, 0 < A x)
    (cr : Continuous r) (he : (∫ x in -L..L, r x^2) = 1/5)
    {v : ℝ} (hv : 12000 ≤ v) (low : ∀ x ∈ Ioo (-L) L, x^2/32+v^2 ≤ 8/5*A x) :
    Pay (v^3/3000) L A r := by
  have pv : 0 < v := by linarith
  apply pay pa cr he (v/500) (11*v/10000) 0 (256/5) (5*v)
    (by positivity) le_rfl (by norm_num) (by positivity) (by linarith [sq_nonneg v])
  intro x hx
  have h := low x hx
  constructor
  · linarith [sq_nonneg v]
  have w := mul_le_mul_of_nonneg_left hv (pa x).le
  have j := mul_le_mul_of_nonneg_left h pv.le
  linarith [sq_nonneg v,mul_nonneg pv.le (sq_nonneg x),pa x]

lemma fallingCost (pa : ∀ x, 0 < A x)
    (cr : Continuous r) (he : (∫ x in -L..L, r x^2) = 1/5)
    {v : ℝ} (hv : 0 ≤ v) (low : ∀ x ∈ Ioo (-L) L, x^2/12 ≤ 8/5*A x+v) :
    Pay (-3*(v+1000000)) L A r := by
  apply pay pa cr he (7/2) (7/4) ((v+1000000)*5/8) (96/5) 3464
    (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num)
  intro x hx
  constructor <;> linarith [low x hx,pa x]
end
end Ext.Film
end

/-! ## The local comparison and its moving-frame corollary -/
section
namespace Ext.Film
open KS Set MeasureTheory intervalIntegral Filter Topology
noncomputable section
variable (s : Film)

-- At (S,y) the shifted gap equals δ. Strict preservation up to that
-- time contradicts the spatial variation required by such a small gap.
/-- The local comparison needed for the solution frames of Theorem 1.
Under the contradiction hypothesis we can use the fixed target 6 × 10⁹
in the path. Apply the barrier twice on the same box, using its strict
conclusion at the switch as the initial bound for the second phase. -/
theorem contact {P p : ℝ} (hp : 0 < P) (tp : s.Tilt P p)
    (zero : s.h (2,0) = 0) (term : ∀ x, -x^2/12 ≤ s.h (2,x)) :
    s.H 1 0 ≤ 6000000000 := by
  by_contra! big
  obtain ⟨N,hn,hu,gr⟩ := s.growth hp tp
  have pn : 0 < N := by linarith
  let i := N⁻¹
  have pi : 0 < i := by unfold i; positivity
  have hi : i ≤ 1/2 := by unfold i; rw [inv_le_comm₀ pn (by norm_num)]; norm_num; linarith
  obtain ⟨D,S,y,hs,hd,az,ok⟩ := s.chooseMin pi hi hn gr zero
  have eu (t) (ht : t ∈ Icc i (1/2)) := up (i:=i) ht.2
  have ed (t) (ht : t ∈ Icc (1/2:ℝ) 2) := down hi ht.1
  have su : Icc i (1/2) ⊆ Icc i (2:ℝ) := Icc_subset_Icc le_rfl (by norm_num)
  have sd : Icc (1/2:ℝ) 2 ⊆ Icc i 2 := Icc_subset_Icc hi le_rfl
  have sub : Icc i 2 ⊆ Icc (0:ℝ) 2 := Icc_subset_Icc pi.le le_rfl
  have ou (t) (ht : t ∈ Icc i (1/2)) (x) : δ ≤ s.gap (rise i) D (t,x) := by
    simpa only [gap,eu t ht] using ok t (su ht) x
  have od (t) (ht : t ∈ Icc (1/2:ℝ) 2) (x) : δ ≤ s.gap fall D (t,x) := by
    simpa only [gap,ed t ht] using ok t (sd ht) x
  let M := N+100000+|y|
  have pm : 0 < M := by unfold M; positivity
  have tail (t) (ht : t ∈ Icc i 2) (x) (hx : M ≤ |x|) : x^2/32 ≤ s.gap (path i) D (t,x) := by
    have a := s.tailEst hn hi ht (gr t (sub ht) x) (by unfold M at hx; linarith [abs_nonneg y])
    simp only [gap] at a ⊢; linarith
  have u := s.smallEnds hp tp pi.le (cr pi) ou M pm
    (fun t ht x hx => by simpa only [gap,eu t ht] using tail t (su ht) x hx)
  have d := s.smallEnds hp tp (by norm_num : (0:ℝ) ≤ 1/2) cf od M pm
    (fun t ht x hx => by simpa only [gap,ed t ht] using tail t (sd ht) x hx)
  obtain ⟨n,hn'⟩ := exists_nat_gt (M/P)
  obtain ⟨j,hj,e₁,e₂⟩ := ((eventually_ge_atTop n).and (u.and d)).exists
  let L := (j:ℝ)*P
  have ml : M < L := (div_lt_iff₀ hp).mp (hn'.trans_le (Nat.cast_le.mpr hj))
  have pl := (pm.trans ml).le
  have hl : N+100000 ≤ L := by unfold M at ml; linarith [abs_nonneg y]
  have ly : y ∈ Ioo (-L) L := abs_lt.mp (by unfold M at ml; linarith)
  have ii : i ∈ Icc (0:ℝ) 2 := ⟨pi.le,by linarith⟩
  have init : s.R (s.safe (rise i) D) L i < 1/5 := by
    apply s.beginSmall pl hn (hu i ii)
    intro x
    have e : z i i = 6000*N := by rw [z,max_eq_right (by linarith : i/2 ≤ i)]; unfold i; field_simp
    simp only [gap,rise,e]
    linarith [gr i ii x,dp,sq_nonneg (N-1024)]

  have onRise (T) (hT : T ∈ Icc i (1/2)) : s.R (s.safe (rise i) D) L T < 1/5 := by
    have c := cz pi
    have b : Icc i T ⊆ Icc i (1/2) := Icc_subset_Icc le_rfl hT.2
    apply s.barrier (fun t => z i t^3/3000) pl pi.le (cr pi) (by fun_prop)
      (fun t ht => (eventually_gt_nhds ht.1).mono (fun _ h => dr pi h))
      (fun t ht => ou t (b ht)) (fun t ht => e₁ t ⟨ht.1,ht.2.trans hT.2⟩) _ init hT.1
    intro t ht r cr' he va
    have h := b (Ioc_subset_Icc_self ht)
    have ht' := sub (su h)
    apply risingCost (fun x => dp.trans_le (ou t h x)) cr' he (high pi h)
    intro x hx
    have l := (s.paths ht' hd (gr t ht') hl hn term big (ou t h) va x hx).2 h.2
    rw [rise] at l
    linarith

  have join : s.R (s.safe fall D) L (1/2) < 1/5 := by
    have jn := onRise _ (right_mem_Icc.mpr hi)
    have je := (up (i:=i) (t:=1/2) le_rfl).symm.trans (down hi le_rfl)
    simpa only [R,r,safe,gap,je] using jn

  have onFall (T) (hT : T ∈ Icc (1/2:ℝ) 2) : s.R (s.safe fall D) L T < 1/5 := by
    have b : Icc (1/2) T ⊆ Icc (1/2:ℝ) 2 := Icc_subset_Icc le_rfl hT.2
    apply s.barrier (fun t => -3*(w t+1000000)) pl (by norm_num : (0:ℝ) ≤ 1/2) cf (by fun_prop)
      (fun _ _ => Eventually.of_forall df)
      (fun t ht => od t (b ht)) (fun t ht => e₂ t ⟨ht.1,ht.2.trans hT.2⟩) _ join hT.1
    intro t ht r cr' he va
    have h := b (Ioc_subset_Icc_self ht)
    have ht' := sub (sd h)
    apply fallingCost (fun x => dp.trans_le (od t h x)) cr' he (by linarith [(wBound h).1] : 0 ≤ w t)
    intro x hx
    have l := (s.paths ht' hd (gr t ht') hl hn term big (od t h) va x hx).1
    rw [fall] at l
    linarith

  have es : s.R (s.safe (path i) D) L S < 1/5 := by
    rcases le_total S (1/2) with h|h
    · simpa only [R,r,safe,gap,up h] using onRise S ⟨hs.1,h⟩
    simpa only [R,r,safe,gap,down hi h] using onFall S ⟨h,hs.2⟩
  have va := s.variation (sub hs).1 (ok S hs) es
  apply excludeSmallGap (by linarith : 100000 < L) ly az _ va
  intro x hx
  have l := (s.paths (sub hs) hd (gr S (sub hs)) hl hn term big (ok S hs) va x hx).1
  linarith [pathTop hi hs,sq_nonneg x,ok S hs x,dp]
end
end Ext.Film
namespace Ext
open KS
variable {P T : ℝ} (s : Solution P)
lemma contactFrame (hp : 0 < P) (ht : 2 ≤ T) (y p : ℝ)
    (h : ∀ x, -x^2/12 ≤ s.height (T,y+x)-s.height (T,y)-p*x) :
    (frame s ht y p).H 1 0 ≤ 6000000000 := by
  apply Film.contact _ hp (frameTilt s ht y p)
  · simp [frame]
  · simpa [frame] using h
end Ext
end
