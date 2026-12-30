module

public import KSParabola.Equation

@[expose] public section

/-!
# Why the relative variation stays small (§§2.2–2.4 and 3)

For a Film and a prescribed vertex m, the gap a has logarithmic
derivative r. We want to keep the integral of r² below η = 1/5.
At a first crossing its time derivative must be nonnegative. Thus
only the threshold case (12) of Proposition 2 is needed. The proof
below specializes the estimates of §3 at that value of η.

Film.barrier is the main result. Its caller supplies the initial bound,
small boundary terms and an estimate called Pay for the vertex motion.
This separates the calculation common to both applications from the
different choices of m in §§2 and 4. All integrals in the argument
are on [−L,L]. We can choose one sufficiently large box for a given
time interval because strict negativity leaves room for endpoint errors.
-/

/-! ## The fixed-curvature flux and completion of squares -/
section
open KS KS.Solution Set Filter Topology MeasureTheory intervalIntegral
namespace Ext
noncomputable section

/-- Section 3, just after (16). With v = rₓ and w = rₓₓ, Z is the midpoint
of w − r v and w + 3 r v. Their product is Z² − 4 r² v². -/
def Z (r v w : ℝ) := w + r*v

-- §3, (15)–(16). A denotes the gap a. In this calculation P is the
-- polynomial from differentiating the parabola, independent of the period.
/-- Here q = 1/A, r = (log A)ₓ, v = rₓ, w = vₓ, j = Aₓₓₓ/A and G is the
height time derivative divided by A. We differentiate one combined flux,
so integration by parts later leaves only one boundary term. -/
theorem flux {A q j G r v P Y : ℝ → ℝ} {x w H g : ℝ}
    (ha : HasDerivAt A (A x*r x) x) (hq : HasDerivAt q (-r x*q x) x)
    (hr : HasDerivAt r (v x) x) (hv : HasDerivAt v w x)
    (hj : HasDerivAt j (H-r x*j x) x) (hg : HasDerivAt G g x)
    (hp : HasDerivAt P (Y x) x) (hy : HasDerivAt Y (-1/9) x)
    (jval : j x = w+3*r x*v x+r x^3)
    (pde : G x = -A x*r x^2/2-v x-r x^2-H+x*r x/3+P x*q x) :
    HasDerivAt (fun z => r z*G z + A z*r z^3/6 + r z^3/3 - z*r z^2/6 -
      r z*P z*q z - Y z*q z + v z*j z - r z^3*v z + r z^5/5)
      (r x*g - r x^2/6 - v x^2 + (Z (r x) (v x) w)^2 - 7*r x^2*v x^2 +
        A x*r x^4/6 + P x*q x*r x^2 + q x/9) x := by
  have d1 := (hr.fun_mul hg).fun_add ((ha.fun_mul (hr.pow 3)).div_const 6)
  have d2 := (d1.fun_add ((hr.pow 3).div_const 3)).fun_sub
    (((hasDerivAt_id' x).fun_mul (hr.pow 2)).div_const 6)
  have d3 := (d2.fun_sub ((hr.fun_mul hp).fun_mul hq)).fun_sub (hy.fun_mul hq)
  have d4 := ((d3.fun_add (hv.fun_mul hj)).fun_sub ((hr.pow 3).fun_mul hv)).fun_add
    ((hr.pow 5).div_const 5)
  apply d4.congr_deriv
  norm_num [pde, jval, Pi.pow_apply, Z]
  ring

-- Moving the spatial derivative in flux to the other side gives
-- −Z² + 7 r² v² after rewriting the last term of (16). The next two identities let the same square
-- control v² and 7 r² v². On integrating, the paper's identities
-- −∫ r Z = ∫ v² and −∫ r³ Z = 3 ∫ r² v² acquire only endpoint terms.
theorem completions {r v : ℝ → ℝ} {x w : ℝ}
    (hr : HasDerivAt r (v x) x) (hv : HasDerivAt v w x) :
    HasDerivAt (fun z => r z*v z + r z^3/3)
      (v x^2 + r x*(Z (r x) (v x) w)) x ∧
    HasDerivAt (fun z => r z^3*v z + r z^5/5)
      (3*r x^2*v x^2 + r x^3*(Z (r x) (v x) w)) x := by
  constructor
  · apply ((hr.fun_mul hv).fun_add ((hr.pow 3).div_const 3)).congr_deriv
    norm_num [Pi.pow_apply, Z]; ring
  · apply (((hr.pow 3).fun_mul hv).fun_add ((hr.pow 5).div_const 5)).congr_deriv
    norm_num [Pi.pow_apply, Z]; ring

noncomputable def p (x : ℝ) := 1/3 - x^2/18
noncomputable def py (x : ℝ) := -x/9
noncomputable def psi (x A r v j G : ℝ) :=
  r*G + A*r^3/6 + r^3/3 - x*r^2/6 -
  r*p x*A⁻¹ - py x*A⁻¹ + v*j - r^3*v + r^5/5 +
  7/3*(r^3*v+r^5/5) + 61/50*(r*v+r^3/3)

def rat (a u x : ℝ) := (u+x/3)/a
def vel (a u b x : ℝ) := (b+1/3)/a - (rat a u x)^2
def rate (a u F U x : ℝ) := (U*a-(u+x/3)*F)/a^2
def edge (a u b c F x : ℝ) := psi x a (rat a u x) (vel a u b x) (c/a) (F/a)

/-- Adding the two exact derivatives in completions leaves two squares.
At R = 1/5 the coefficient 1 + 49 R²/9 is less than 61/50. The
slack in this choice permits the small endpoint errors in sixth. -/
lemma fluxBound {A j G r v : ℝ → ℝ} {x w H g : ℝ}
    (ha : HasDerivAt A (A x*r x) x) (pos : 0 < A x)
    (hr : HasDerivAt r (v x) x) (hv : HasDerivAt v w x)
    (hj : HasDerivAt j (H-r x*j x) x) (hg : HasDerivAt G g x)
    (jval : j x = w+3*r x*v x+r x^3)
    (pde : G x = -A x*r x^2/2-v x-r x^2-H+x*r x/3+p x*(A x)⁻¹) :
    r x*g + (A x / 6 * (r x ^ 2)^2 + p x / A x * r x ^ 2)
      + 11/50*v x^2 - 49/9*r x^6 - 4971/7500*r x^2 ≤
      deriv (fun z => psi z (A z) (r z) (v z) (j z) (G z)) x ∧
      DifferentiableAt ℝ (fun z => psi z (A z) (r z) (v z) (j z) (G z)) x := by
  have hq : HasDerivAt (fun z => (A z)⁻¹) (-r x*(A x)⁻¹) x := by
    apply (ha.inv pos.ne').congr_deriv
    field_simp
  have hp : HasDerivAt p (py x) x := by
    apply ((hasDerivAt_const x (1/3 : ℝ)).fun_sub
      (((hasDerivAt_id' x).pow 2).div_const 18)).congr_deriv
    norm_num [py]; ring
  have hy : HasDerivAt py (-1/9) x := ((hasDerivAt_id' x).neg.div_const 9)
  have ff := flux ha hq hr hv hj hg hp hy jval pde
  obtain ⟨c1,c2⟩ := completions hr hv
  have dd := (ff.fun_add (c2.const_mul (7/3))).fun_add (c1.const_mul (61/50))
  refine ⟨?_,dd.differentiableAt⟩
  unfold psi
  rw [dd.deriv]
  rw [div_eq_mul_inv (p x)]
  linarith only [inv_pos.mpr pos,sq_nonneg (r x),
    sq_nonneg (Z (r x) (v x) w + 14/3*r x^3), sq_nonneg (Z (r x) (v x) w + 61/75*r x)]

-- First differentiate r with the vertex held fixed. The contribution
-- of the moving vertex is restored by move_eq below.
/-- Insert the spatial derivatives of the height. Holding the vertex fixed
separates this algebra from the choice of vertex motion in move_eq. -/
lemma fixedVertexFlux (A u b c F : ℝ → ℝ) (x d U : ℝ)
    (ha : 0 < A x) (da : HasDerivAt A (u x + x/3) x)
    (du : HasDerivAt u (b x) x) (db : HasDerivAt b (c x) x)
    (dc : HasDerivAt c d x) (df : HasDerivAt F U x) (f : F x = -u x^2/2-b x-d) :
    let r := fun z => rat (A z) (u z) z
    let v := fun z => vel (A z) (u z) (b z) z
    let B := fun z => edge (A z) (u z) (b z) (c z) (F z) z
    HasDerivAt r (v x) x ∧
    (r x*rate (A x) (u x) (F x) U x + (A x / 6 * (r x ^ 2)^2 + p x / A x * r x ^ 2)
      + 11/50*v x^2 - 49/9*r x^6 - 4971/7500*r x^2 ≤ deriv B x ∧ DifferentiableAt ℝ B x) := by
  intro r v B
  have pos : 0 < A x := ha
  have dr : HasDerivAt r (v x) x := by
    apply ((du.fun_add ((hasDerivAt_id' x).div_const 3)).fun_div da pos.ne').congr_deriv
    dsimp [v,vel,rat]
    field_simp
  refine ⟨dr,?_⟩
  let j := fun z => c z/A z
  let G := fun z => F z/A z
  apply fluxBound (A := A) (j := j) (G := G) (w := j x-3*r x*v x-r x^3) (H := d/A x)
    _ ha dr
  · apply (((db.add_const (1/3)).fun_div da pos.ne').fun_sub (dr.pow 2)).congr_deriv
    norm_num [Pi.pow_apply,r,v,vel,rat,j]
    field_simp; ring
  · apply (dc.fun_div da pos.ne').congr_deriv
    dsimp [r,j,rat]; field_simp
  · apply (df.fun_div da pos.ne').congr_deriv; unfold rate; ring
  · ring
  · dsimp [G,r,v,vel,rat,p]
    rw [f]; field_simp; ring
  · apply da.congr_deriv
    dsimp [r,rat]; field_simp

def scaled (z D R b c F : ℝ) :=
  let r := z*R
  let v := (b+1/3)*z^2/D-r^2
  r*(F*z^2/D) + D*z*R^3/6+r^3/3-z*R^2/6-
    r*((1/3)*z^2-1/18)/D + z/9/D + v*(c*z^2/D) - r^3*v + r^5/5 +
    7/3*(r^3*v+r^5/5) + 61/50*(r*v+r^3/3)

lemma scale_eq {x D R b c F : ℝ} (hx : x ≠ 0) (hd : D ≠ 0) :
    scaled x⁻¹ D R b c F =
    psi x (D*x^2) (x⁻¹*R) ((b+1/3)/(D*x^2)-(x⁻¹*R)^2)
      (c/(D*x^2)) (F/(D*x^2)) := by
  unfold scaled psi p py
  dsimp only
  rw [show (b+1/3)*(x⁻¹)^2/D = (b+1/3)/(D*x^2) by field_simp,
      show c*(x⁻¹)^2/D = c/(D*x^2) by field_simp,
      show F*(x⁻¹)^2/D = F/(D*x^2) by field_simp]
  field_simp
  ring
end
end Ext
end

/-! ## Controlling the sixth power at the crossing -/
section
open KS KS.Solution Set Filter Topology MeasureTheory intervalIntegral
namespace Ext
noncomputable section
lemma supSq {r v : ℝ → ℝ} {L x : ℝ}
    (hr : Continuous r) (hv : Continuous v) (dr : ∀ z, HasDerivAt r (v z) z)
    (he : (∫ z in -L..L, r z ^ 2) = 1/5)
    (hl : r (-L)^2 ≤ 1/100000) (hu : r L^2 ≤ 1/100000)
    (hx : x ∈ Icc (-L) L) :
    r x ^ 4 ≤ 1/1000000 + 201/1000 * (∫ z in -L..L, v z ^ 2) := by
  let k := r x ^ 2 - 1/100000
  let M := fun z => (5*k^2)*r z^2 + (1/5)*v z^2
  let f := fun z => k*r z^2
  let g := fun z => k*(2*r z*v z)
  have cm : Continuous M := (continuous_const.mul (hr.pow 2)).add (continuous_const.mul (hv.pow 2))
  have cg : Continuous g := continuous_const.mul ((continuous_const.mul hr).mul hv)
  have df (z : ℝ) : HasDerivAt f (g z) z := by
    apply (((dr z).pow 2).const_mul k).congr_deriv
    simp [g]
  have var (a b : ℝ) (hab : a ≤ b) : |f b - f a| ≤ ∫ z in a..b, M z := by
    rw [← integral_eq_sub_of_hasDerivAt (fun z _ => df z) (cg.intervalIntegrable a b)]
    apply (abs_integral_le_integral_abs hab).trans
    apply integral_mono_on hab (cg.abs.intervalIntegrable a b) (cm.intervalIntegrable a b)
    intro z _
    dsimp [g,M]
    exact abs_le.mpr ⟨by linarith [sq_nonneg (5*k*r z+v z)],by linarith [sq_nonneg (5*k*r z-v z)]⟩
  have h := add_le_add (var (-L) x hx.1) (var x L hx.2)
  rw [integral_add_adjacent_intervals (cm.intervalIntegrable _ _) (cm.intervalIntegrable _ _)] at h
  unfold M at h
  rw [intervalIntegral.integral_add ((continuous_const.point_mul (hr.point_pow 2)).intervalIntegrable _ _)
     ((continuous_const.point_mul (hv.point_pow 2)).intervalIntegrable _ _),
     intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,he] at h
  by_cases hk : 0 ≤ k
  · have l := (add_le_add (le_abs_self (f x-f (-L))) (neg_le_abs (f L-f x))).trans h
    unfold f at l
    have u := mul_le_mul_of_nonneg_left hu hk
    have b := mul_le_mul_of_nonneg_left hl hk
    dsimp [k] at l u b
    linarith [sq_nonneg (r x^2 - 201/100000)]
  · have hf := integral_nonneg (μ := volume) (hx.1.trans hx.2) (fun z _ => sq_nonneg (v z))
    dsimp [k] at hk
    nlinarith [sq_nonneg (r x)]

lemma sixth {r v : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hr : Continuous r) (hv : Continuous v) (dr : ∀ z, HasDerivAt r (v z) z)
    (he : (∫ z in -L..L, r z ^ 2) = 1/5)
    (hl : r (-L)^2 ≤ 1/100000) (hu : r L^2 ≤ 1/100000) :
    (∫ z in -L..L, r z ^ 6) ≤ 1/5000000 + 201/5000 * (∫ z in -L..L, v z ^ 2) := by
  let C := 1/1000000 + 201/1000 * (∫ z in -L..L, v z ^ 2)
  have h : (∫ z in -L..L, r z ^ 6) ≤ ∫ z in -L..L, C*r z^2 := by
    apply integral_mono_on (by linarith) ((hr.point_pow 6).intervalIntegrable _ _)
      ((continuous_const.point_mul (hr.point_pow 2)).intervalIntegrable _ _)
    intro x hx
    rw [show r x ^6 = r x^4*r x^2 by ring]
    exact mul_le_mul_of_nonneg_right (supSq hr hv dr he hl hu hx) (sq_nonneg _)
  rw [intervalIntegral.integral_const_mul, he] at h
  unfold C at h
  linarith

-- In the proof of (11), the bound on the sixth-power term depends on R.
-- At R = 1/5 its cost is strictly smaller than the available dissipation.
-- The remaining margin also absorbs the two small endpoint errors.
/-- The sixth-power estimate costs (49/9)(201/5000) of the v² integral.
This is less than 11/50. The remaining r² term absorbs the endpoint errors,
giving a strict sign even on a finite interval. -/
lemma negativeAtThreshold {r v g B f : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (ce : Continuous f) (cost : (∫ x in -L..L, f x) ≤ 0)
    (cr : Continuous r) (cv : Continuous v) (cg : Continuous g)
    (dr : ∀ x, HasDerivAt r (v x) x) (he : (∫ x in -L..L, r x ^ 2) = 1/5)
    (ends : ∀ x, |x| = L → r x^2 ≤ 1/100000 ∧ |B x| ≤ 1/100000)
    (hB : ∀ x, DifferentiableAt ℝ B x)
    (hb : ∀ x ∈ Ioo (-L) L, r x*g x + (2/3-4971/7500)*r x^2
      + 11/50*v x^2 - 49/9*r x^6 - f x ≤ deriv B x) :
    (∫ x in -L..L, r x * g x) < 0 := by
  have l := ends (-L) (by rw [abs_neg,abs_of_nonneg hL])
  have u := ends L (abs_of_nonneg hL)
  have hs := sixth hL cr cv dr he l.1 u.1
  have cc := ((continuous_const (y := 2/3-4971/7500)).point_mul (cr.point_pow 2))
  have c1 := (cr.point_mul cg).point_add cc
  have c2 := c1.point_add ((continuous_const (y := (11/50 : ℝ))).point_mul (cv.point_pow 2))
  have c3 := c2.point_sub ((continuous_const (y := (49/9 : ℝ))).point_mul (cr.point_pow 6))
  have c4 := c3.point_sub ce
  have cb : Continuous B := continuous_iff_continuousAt.mpr fun x => (hB x).continuousAt
  have h := integral_le_sub_of_hasDeriv_right_of_le (show -L ≤ L by linarith)
    cb.continuousOn (g' := deriv B) (fun x _ => (hB x).hasDerivAt.hasDerivWithinAt)
    c4.integrableOn_Icc hb
  rw [intervalIntegral.integral_sub (c3.intervalIntegrable _ _) (ce.intervalIntegrable _ _),
    intervalIntegral.integral_sub (c2.intervalIntegrable _ _) ((continuous_const.point_mul (cr.point_pow 6)).intervalIntegrable _ _),
    intervalIntegral.integral_add (c1.intervalIntegrable _ _) ((continuous_const.point_mul (cv.point_pow 2)).intervalIntegrable _ _),
    intervalIntegral.integral_add ((cr.point_mul cg).intervalIntegrable _ _) (cc.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, he] at h
  have hf := intervalIntegral.integral_nonneg (μ := volume) (show -L ≤ L by linarith) (fun z _ => sq_nonneg (v z))
  linarith only [h,hs,hf,(abs_le.mp u.2).2,(abs_le.mp l.2).1,cost]
end
end Ext
end

/-! ## First passage, including at a phase endpoint -/
section
open KS Set Filter Topology MeasureTheory intervalIntegral
namespace Ext
-- A first crossing can occur at the switch between the two phases of
-- §4.2. Values to its left suffice to determine the sign of the derivative
-- of the smooth phase ending there.
theorem crossing {E : ℝ → ℝ} {i S a : ℝ} (hs : i < S)
    (hc : ContinuousOn E (Icc i S)) (h0 : E i < a) (hS : a ≤ E S)
    (hd : ∀ t ∈ Ioc i S, DifferentiableAt ℝ E t) :
    ∃ t ∈ Ioc i S, E t = a ∧ 0 ≤ deriv E t := by
  let K := Icc i S ∩ E ⁻¹' Ici a
  have hk : IsCompact K := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  obtain ⟨t, ht, hmin⟩ := hk.exists_isLeast ⟨S, ⟨hs.le, le_rfl⟩, hS⟩
  have hat : a ≤ E t := ht.2
  have ht0 : i < t := lt_of_le_of_ne ht.1.1 (by rintro rfl; exact (not_lt.mpr hat) h0)
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc ht0.le
    (hc.mono (Icc_subset_Icc le_rfl ht.1.2)) (show a ∈ Icc (E i) (E t) from ⟨h0.le,hat⟩)
  have htu : t ≤ u := hmin ⟨⟨hu.1,hu.2.trans ht.1.2⟩,he.ge⟩
  have het : E t = a := (le_antisymm htu hu.2).symm ▸ he
  have htS := ht.1.2
  refine ⟨t, ⟨ht0, htS⟩, het, ?_⟩
  have dh := (hd t ⟨ht0,htS⟩).hasDerivAt
  apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp dh).1
  filter_upwards [Ioo_mem_nhdsLT ht0] with y hy
  have hya : E y < a := lt_of_not_ge fun h => hy.2.not_ge
    (hmin ⟨⟨hy.1.le,hy.2.le.trans ht.1.2⟩,h⟩)
  rw [slope_def_field, het]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr hya.le) (sub_nonpos.mpr hy.2.le)

end Ext
end

/-! ## Splitting the quartic and the vertex speed against an integrable weight -/
section
open KS Set MeasureTheory intervalIntegral
namespace Ext
noncomputable section

-- Read d as m′. Integrate this inequality and insert it into (12).
-- The positive terms and the vertex term are then paid for by Q/6,
-- leaving the strict margin from the sixth-power estimate.
/-- A sufficient condition for excluding a crossing. The signed error f may
vary in space, but its integral is nonpositive. -/
def Pay (d L : ℝ) (A r : ℝ → ℝ) := ∃ f : ℝ → ℝ, Continuous f ∧
  (∫ x in -L..L, f x) ≤ 0 ∧ ∀ x ∈ Ioo (-L) L,
  2/3*r x^2+(d+x^2/18)*(r x^2/A x) ≤ A x/6*(r x^2)^2+f x

-- This is the pointwise version of the split behind (13)–(14).
-- The parameter k is the splitting scale λ. With y = r², the
-- quartic controls large gaps and the term with k/a
-- controls small ones. Only the reciprocal weight remains to integrate.
lemma splitCost {a y k h : ℝ} (pa : 0 < a) (py : 0 ≤ y) (pk : 0 ≤ k) (ph : 0 ≤ h) :
    h*y-h*k*(y/a) ≤ a/6*y^2 + 3/2*h^2*(1/(a+k)) := by
  field_simp
  linarith only [mul_nonneg pa.le (sq_nonneg (a*y-3*h)),
    mul_nonneg (mul_nonneg (sq_nonneg a) pk) (sq_nonneg y),
    mul_nonneg (mul_nonneg ph (sq_nonneg k)) py]

/-- A common arctangent bound for the initial variation and the cost at first passage.
The decimal 3.15 is a rational upper bound on π. -/
lemma rationalIntegral {C N : ℝ} (pc : 0 < C) (pn : 0 < N) (L : ℝ) :
    (∫ x in -L..L, C/(N^2+x^2)) ≤ C*3.15/N := by
  let J := fun x => C/(N^2+x^2)
  have cj : Continuous J := by unfold J; fun_prop (disch := intro; positivity)
  have dj (x : ℝ) : HasDerivAt (fun y => C/N*Real.arctan (y/N)) (J x) x := by
    apply (((Real.hasDerivAt_arctan _).comp x ((hasDerivAt_id' x).div_const N)).const_mul (C/N)).congr_deriv
    dsimp [J]; field_simp
  change (∫ x in -L..L, J x) ≤ _
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => dj x) (cj.intervalIntegrable _ _), ← mul_sub]
  have b : Real.arctan (L/N)-Real.arctan (-L/N) ≤ 3.15 := by
    linarith [Real.pi_lt_d2,Real.arctan_lt_pi_div_two (L/N),Real.neg_pi_div_two_lt_arctan (-L/N)]
  exact (mul_le_mul_of_nonneg_left b (show 0 ≤ C/N by positivity)).trans (by apply le_of_eq; ring)

/-- At the threshold, use the quartic term and the speed together. The
remainder is bounded by a multiple of the rational weight minus c times
the squared logarithmic slope. Its integral is nonpositive by cost. -/
lemma pay {d L : ℝ} {A r : ℝ → ℝ} (pa : ∀ x, 0 < A x)
    (cr : Continuous r) (he : (∫ x in -L..L, r x^2) = 1/5)
    (h c k C N : ℝ) (ph : 0 ≤ h) (pk : 0 ≤ k) (pc : 0 < C) (pn : 0 < N)
    (cost : 3/2*h^2*C*3.15 ≤ c/5*N)
    (low : ∀ x ∈ Ioo (-L) L, N^2+x^2 ≤ C*(A x+k) ∧
      (2/3+c-h)*A x+d+x^2/18+h*k ≤ 0) : Pay d L A r := by
  let J := fun x => C/(N^2+x^2)
  have cj : Continuous J := by unfold J; fun_prop (disch := intro; positivity)
  refine ⟨fun x => 3/2*h^2*J x-c*r x^2,by fun_prop,?_,?_⟩
  · rw [intervalIntegral.integral_sub ((continuous_const.point_mul cj).intervalIntegrable _ _)
        ((continuous_const.point_mul (cr.point_pow 2)).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,he]
    have bound : (∫ x in -L..L, J x) ≤ C*3.15/N := rationalIntegral pc pn L
    have q : 3/2*h^2*(C*3.15/N) ≤ c/5 := by
      rw [← mul_div_assoc,div_le_iff₀ pn]; linarith
    linarith only [q,mul_le_mul_of_nonneg_left bound (show 0 ≤ 3/2*h^2 by positivity)]
  intro x hx
  obtain ⟨h1,h2⟩ := low x hx
  have p := pa x
  have j : 1/(A x+k) ≤ J x := by unfold J; rw [div_le_div_iff₀ (by positivity) (by positivity)]; simpa using h1
  have q := mul_nonpos_of_nonpos_of_nonneg h2 (div_nonneg (sq_nonneg (r x)) p.le)
  rw [show (2/3+c-h)*A x+d+x^2/18+h*k = (2/3+c-h)*A x+(d+x^2/18+h*k) by ring,
    add_mul,mul_assoc,mul_div_cancel₀ _ p.ne'] at q
  linarith only [q,splitCost p (sq_nonneg (r x)) pk ph,
    mul_le_mul_of_nonneg_left j (show 0 ≤ 3/2*h^2 by positivity)]
end
end Ext
end

/-! ## Logarithmic variation and the impossibility of a tiny minimum -/
section
open KS Set MeasureTheory intervalIntegral
namespace Ext
noncomputable section
-- Equation (10) at the threshold, weakened to an affine function
-- of distance so it can be compared directly with a fixed spatial scale.
lemma vary {L : ℝ} {A r : ℝ → ℝ} (cr : Continuous r)
    (da : ∀ x, HasDerivAt (fun z => Real.log (A z)) (r x) x)
    (he : (∫ x in -L..L, r x^2) ≤ 1/5)
    {x y : ℝ} (hx : x ∈ Icc (-L) L) (hy : y ∈ Icc (-L) L) :
    Real.log (A y) - Real.log (A x) ≤ 1/5+|y-x|/4 := by
  have aux (a b : ℝ) (ha : -L ≤ a) (hb : b ≤ L) (ab : a ≤ b) :
      |Real.log (A b)-Real.log (A a)| ≤ 1/5+(b-a)/4 := by
    rw [← integral_eq_sub_of_hasDerivAt (fun z _ => da z) (cr.intervalIntegrable a b)]
    apply (abs_integral_le_integral_abs ab).trans
    have hi := (cr.point_pow 2).intervalIntegrable (μ:=volume) a b
    have hc : IntervalIntegrable (fun _ => (1:ℝ)/4) volume a b := intervalIntegrable_const
    apply le_trans (integral_mono_on ab (cr.abs.intervalIntegrable a b) (hi.add hc)
      (fun z _ => by nlinarith [sq_abs (r z),sq_nonneg (|r z|-1/2)]))
    rw [intervalIntegral.integral_add hi hc,intervalIntegral.integral_const,smul_eq_mul]
    have h := integral_mono_interval ha ab hb (Filter.Eventually.of_forall fun x => sq_nonneg (r x))
      ((cr.point_pow 2).intervalIntegrable (μ:=volume) (-L) L)
    linarith
  rcases le_total x y with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact (le_abs_self _).trans (aux x y hx.1 hy.2 h)
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith [(neg_le_abs _).trans (aux y x hy.1 hx.2 h)]

lemma expSmall : Real.exp (9/20) ≤ 8/5 := by
  have q := Real.exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 9/400) (by norm_num)
  have r := pow_le_pow_left₀ (Real.exp_pos _).le q 20
  rw [← Real.exp_natCast_mul,show ((20:ℕ):ℝ)*(9/400) = 9/20 by norm_num] at r
  exact r.trans (by norm_num)

lemma rho {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : Real.log b-Real.log a ≤ 9/20) :
    b ≤ 8/5*a := by
  have e := Real.exp_le_exp.mpr h
  rw [Real.exp_sub,Real.exp_log ha,Real.exp_log hb] at e
  apply (div_le_iff₀ ha).mp
  exact e.trans expSmall

namespace Film
-- The application shifts the gap so its minimum is δ. At a point
-- where this minimum is attained, small variation would keep the gap
-- small nearby. A spatial lower bound at one distant point rules this out.
/-- At distance 100000 the quadratic lower bound forces a gap of at least
one. The log variation across twice that distance is below 100000, so a
minimum of exp(−100000) would be impossible. -/
def δ := Real.exp (-100000)
lemma dp : 0 < δ := Real.exp_pos _
lemma ds : δ ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
lemma excludeSmallGap {A : ℝ × ℝ → ℝ} {t z L : ℝ} (hl : 100000 < L)
    (hz : z ∈ Ioo (-L) L) (az : A (t,z) = δ)
    (low : ∀ x ∈ Ioo (-L) L, x^2/12 ≤ 8/5*A (t,x)+300300000)
    (var : ∀ x ∈ Icc (-L) L, ∀ y ∈ Icc (-L) L,
      Real.log (A (t,y))-Real.log (A (t,x)) ≤ 1/5+|y-x|/4) : False := by
  have h := low z hz
  rw [az] at h
  have z1 : -100000 ≤ z := by linarith [ds,sq_nonneg (z+100000)]
  have z2 : z ≤ 100000 := by linarith [ds,sq_nonneg (z-100000)]
  have m : (100000:ℝ) ∈ Ioo (-L) L := ⟨by linarith,hl⟩
  have p : 1 ≤ A (t,100000) := by linarith [low _ m]
  have v := var z (Ioo_subset_Icc_self hz) _ (Ioo_subset_Icc_self m)
  rw [az,δ,Real.log_exp,abs_of_nonneg (sub_nonneg.mpr z2)] at v
  linarith only [Real.log_nonneg p,v,z1]
end Film
end
end Ext
end

/-! ## Vanishing boundary terms and the initial estimate -/
section
open KS KS.Solution Set Filter Topology MeasureTheory intervalIntegral
namespace Ext
noncomputable section

/-- Use the reciprocal coordinate 1/x. After scaling by the quadratic
growth of the gap, the boundary expressions extend continuously to zero.
Compactness makes the choice of endpoint uniform in time. -/
lemma far (p : ℝ) {S : ℝ} (a u b c F : ℝ → ℝ)
    (ca : Continuous a) (cu : Continuous u) (cb : Continuous b) (cc : Continuous c)
    (cf : Continuous F) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Icc 0 S, ∀ x : ℝ, x ≠ 0 → |x⁻¹| < δ → x^2/32 ≤ a t - p*x + x^2/6 →
      rat (a t - p*x + x^2/6) (u t) x ^2 ≤ 1/100000 ∧
      |edge (a t - p*x + x^2/6) (u t) (b t) (c t) (F t) x| ≤ 1/100000 := by
  let D := fun y : ℝ × ℝ => max (1/32) (a y.1*y.2^2-p*y.2+1/6)
  let R := fun y : ℝ × ℝ => (u y.1*y.2+1/3)/D y
  let W := fun y : ℝ × ℝ => scaled y.2 (D y) (R y) (b y.1) (c y.1) (F y.1)
  have pos (y) : 0 < D y := by
    dsimp [D]
    exact lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have cd : Continuous D := by unfold D; fun_prop
  have ne (y) : D y ≠ 0 := (pos y).ne'
  have cr : Continuous R := by unfold R; fun_prop (disch := exact ne)
  have cw : Continuous W := by unfold W scaled; dsimp only; fun_prop (disch := exact ne)
  let V := {y : ℝ × ℝ | (y.2*R y)^2 < 1/100000 ∧ |W y| < 1/100000}
  have op : IsOpen V := (isOpen_lt ((continuous_snd.mul cr).pow 2) continuous_const).inter
    (isOpen_lt cw.abs continuous_const)
  have sub : (Icc 0 S) ×ˢ ({0} : Set ℝ) ⊆ V := by
    rintro ⟨t,z⟩ ⟨_,hz⟩
    change z = 0 at hz
    subst z
    simp [V,W,scaled]
  obtain ⟨U,J,_,oj,hu,hj,hv⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton op sub
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp (oj.mem_nhds (hj (mem_singleton 0)))
  refine ⟨δ,hδ,?_⟩
  intro t ht x hx hz low
  have mem : x⁻¹ ∈ J := hsub (by rw [Metric.mem_ball,Real.dist_eq, sub_zero]; exact hz)
  let y := (t,x⁻¹)
  have h : y ∈ V := hv ⟨hu ht,mem⟩
  have eq : a t - p*x + x^2/6 = D y*x^2 := by
    dsimp [D,y]
    rw [max_mul_of_nonneg _ _ (sq_nonneg x),show (a t*(x⁻¹)^2-p*x⁻¹+1/6)*x^2=a t-p*x+x^2/6 by field_simp]
    exact (max_eq_right (by linarith)).symm
  have er : rat (a t - p*x + x^2/6) (u t) x = x⁻¹*R y := by
    rw [eq]
    unfold rat R
    change (u t+x/3)/(D y*x^2) = x⁻¹*((u t*x⁻¹+1/3)/D y)
    have nd := ne y
    field_simp
  refine ⟨by rw [er]; exact h.1.le,?_⟩
  unfold edge vel
  rw [er,eq,← scale_eq hx (ne y)]
  exact h.2.le

-- A sufficiently low starting vertex gives a small initial integral
-- uniformly in L. This allows the box to be enlarged later.
theorem initialIntegral {f : ℝ → ℝ} {N L : ℝ} (hn : 1024 ≤ N) (hl : 0 ≤ L)
    (hf : Continuous f) (h : ∀ x, f x ≤ 32/(N^2+x^2)) :
    (∫ x in -L..L, f x) < 1/8 := by
  have pn : 0 < N := by linarith
  have c : Continuous (fun x : ℝ => 32/(N^2+x^2)) := by fun_prop (disch := intro; positivity)
  apply lt_of_le_of_lt (integral_mono_on (neg_le_self hl) (hf.intervalIntegrable _ _)
    (c.intervalIntegrable _ _) (fun x _ => h x))
  exact lt_of_le_of_lt (rationalIntegral (by norm_num : (0:ℝ) < 32) pn L)
    ((div_lt_iff₀ pn).mpr (by linarith))

lemma initialPointwise {x A u N : ℝ} (hn : 256 ≤ N) (hu : |u| ≤ N/8)
    (ha : (N^2+x^2)/8 ≤ A) : rat A u x ^2 ≤ 32/(N^2+x^2) := by
  have hN : 0 < N := by linarith
  have h : 0 < N^2+x^2 := by positivity
  have hA : 0 < A := by linarith
  have hu2 : u^2 ≤ (N/8)^2 := by nlinarith [sq_abs u,abs_nonneg u]
  have h1 : (u+x/3)^2 ≤ (N^2+x^2)/4 := by linarith [sq_nonneg (u-x/3),sq_nonneg x,sq_nonneg N]
  unfold rat
  rw [div_pow,div_le_div_iff₀ (by positivity) h]
  nlinarith only [mul_le_mul_of_nonneg_right h1 h.le,
    sq_nonneg (N^2+x^2), mul_self_le_mul_self (show 0 ≤ (N^2+x^2)/8 by positivity) ha]
end
end Ext
end

/-! ## The strict barrier on any one smooth phase -/
section
open KS KS.Solution Set MeasureTheory intervalIntegral Filter Topology
namespace Ext
noncomputable section
namespace Film
variable (s : Film)

def moving (d a u F U x : ℝ) := (U*a-(u+x/3)*(F-d))/a^2
lemma move_eq {a : ℝ} (ha : 0 < a) (d u F U x : ℝ) :
    rat a u x * moving d a u F U x = rat a u x * rate a u F U x + d*(rat a u x^2/a) := by
  unfold rat moving rate; field_simp; ring
variable (A : ℝ × ℝ → ℝ) (k : ℝ → ℝ)
-- Here r = (log A)ₓ and R is the integral of its square on [−L,L].
-- With k = m′, rTime is ∂ₜr. The boundary flux collects the endpoint
-- terms from §3. The paper's B = ∫ r²/a occurs in Pay.
def r (t x : ℝ) := rat (A (t,x)) (s.u (t,x)) x
def boundaryFlux (t x : ℝ) := edge (A (t,x)) (s.u (t,x)) (s.b (t,x)) (s.c (t,x)) (s.F (t,x)) x
def rTime (t x : ℝ) := moving (k t) (A (t,x)) (s.u (t,x)) (s.F (t,x)) (s.U (t,x)) x
def R (L t : ℝ) := ∫ x in -L..L, s.r A t x ^ 2

-- D translates the vertex by a constant, so the speed is unchanged.
-- The added δ keeps the logarithm defined even at a minimizing point.
def gap (m : ℝ → ℝ) (D : ℝ) (z : ℝ × ℝ) := s.h z+z.2^2/6-m z.1-D+δ
/-- Extend the gap away from the strip without dividing by zero. On the
strip the gap is at least δ, so even locally this cutoff is inactive. -/
def safe (m : ℝ → ℝ) (D : ℝ) (z : ℝ × ℝ) := max (δ/2) (s.gap m D z)

-- The hypothesis lower is the only step requiring the geometry of
-- the particular comparison. It is invoked at a putative first crossing,
-- when both the threshold value and the bound from (10) are available.
/-- Strict preservation on a single smooth phase, including the final time.
At a junction we only need a smooth extension of the phase on its left. -/
theorem barrier {m : ℝ → ℝ} {i S L D : ℝ} (hl : 0 ≤ L) (hi : 0 ≤ i)
    (cm : Continuous m) (ck : Continuous k)
    (dm : ∀ t ∈ Ioc i S, ∀ᶠ z in 𝓝 t, HasDerivAt m (k z) z)
    (margin : ∀ t ∈ Icc i S, ∀ x, δ ≤ s.gap m D (t,x))
    (ends : ∀ t ∈ Ioc i S, ∀ x, |x| = L → s.r (s.safe m D) t x^2 ≤ 1/100000 ∧
      |s.boundaryFlux (s.safe m D) t x| ≤ 1/100000)
    (lower : ∀ t ∈ Ioc i S, ∀ r : ℝ → ℝ, Continuous r → (∫ x in -L..L, r x^2) = 1/5 →
      (∀ x ∈ Icc (-L) L, ∀ y ∈ Icc (-L) L,
        Real.log (s.gap m D (t,y))-Real.log (s.gap m D (t,x)) ≤ 1/5+|y-x|/4) →
      Pay (k t) L (fun x => s.gap m D (t,x)) r)
    (init : s.R (s.safe m D) L i < 1/5) (hs : i ≤ S) : s.R (s.safe m D) L S < 1/5 := by
  let A := s.safe m D
  have ca : Continuous A := by unfold A safe gap; fun_prop
  have pos (z) : 0 < A z := (half_pos dp).trans_le (le_max_left _ _)
  have eq (t) (ht : t ∈ Icc i S) (x) : A (t,x) = s.gap m D (t,x) :=
    max_eq_right (by linarith [dp,margin t ht x])
  have ax (t) (ht : t ∈ Icc i S) (x) :
      HasDerivAt (fun y => A (t,y)) (s.u (t,x)+x/3) x := by
    simp only [eq t ht,gap]
    apply (((((s.hx t (hi.trans ht.1) x).fun_add (((hasDerivAt_id' x).pow 2).div_const 6)).sub_const _).sub_const _).add_const _).congr_deriv
    norm_num; ring
  have ne (z) := (pos z).ne'
  have cr : Continuous (Function.uncurry (s.r A)) := by
    unfold r Function.uncurry rat; fun_prop (disch := exact ne)
  have cg : Continuous (Function.uncurry (s.rTime A k)) := by
    unfold rTime Function.uncurry moving; fun_prop (disch := intro z; exact pow_ne_zero 2 (ne z))
  have cR : Continuous (s.R A L) := continuous_parametric_intervalIntegral_of_continuous'
    (f := fun t x => s.r A t x^2) (cr.point_pow 2) _ _
  have et (t) (ht : t ∈ Ioc i S) :
      HasDerivAt (s.R A L) (2*(∫ x in -L..L, s.r A t x * s.rTime A k t x)) t := by
    rw [← intervalIntegral.integral_const_mul]
    apply paramBox (-L) L (F := fun t x => s.r A t x ^2)
      (G := fun t x => 2*(s.r A t x*s.rTime A k t x)) (cr.point_pow 2)
      (continuous_const.point_mul (cr.point_mul cg))

    have op : IsOpen {z | δ/2 < s.gap m D z} := isOpen_lt continuous_const (by unfold gap; fun_prop)
    have sub : ({t} : Set ℝ) ×ˢ uIcc (-L) L ⊆ {z | δ/2 < s.gap m D z} := by
      rintro ⟨u,x⟩ ⟨hu,_⟩
      change u = t at hu
      subst u
      exact (half_lt_self dp).trans_le (margin t (Ioc_subset_Icc_self ht) x)
    obtain ⟨U,V,ou,_,tu,bv,uv⟩ := generalized_tube_lemma isCompact_singleton isCompact_uIcc op sub
    filter_upwards [ou.mem_nhds (tu (mem_singleton _)),dm t ht,
      eventually_gt_nhds (hi.trans_lt ht.1)] with z hz dz pz
    intro x hx
    have atime : HasDerivAt (fun y => A (y,x)) (s.F (z,x)-k z) z := by
      have q : δ/2 < s.gap m D (z,x) := uv (show (z,x) ∈ U ×ˢ V from ⟨hz,bv hx⟩)
      apply HasDerivAt.congr_of_eventuallyEq (((((s.ht z pz x).add_const (x^2/6)).fun_sub dz).sub_const D).add_const δ)
      filter_upwards [(show Continuous (fun y => s.gap m D (y,x)) by unfold gap; fun_prop).continuousAt.eventually (eventually_gt_nhds q)] with y hy
      exact max_eq_right (le_of_lt hy)
    have dr : HasDerivAt (fun w => s.r A w x) (s.rTime A k z x) z :=
      ((s.ut z pz x).add_const (x/3)).fun_div atime (ne _)
    apply (dr.pow 2).congr_deriv
    norm_num; ring
  by_contra! h
  have ps : i < S := lt_of_le_of_ne hs (by intro he; subst S; linarith)
  obtain ⟨t,ht,he,hd⟩ := crossing ps cR.continuousOn init h (fun t ht => (et t ht).differentiableAt)
  have h0 := hi.trans ht.1.le
  have ht2 := Ioc_subset_Icc_self ht
  let v := fun x => vel (A (t,x)) (s.u (t,x)) (s.b (t,x)) x
  have ct : Continuous (s.r A t) := slice cr t
  have cv : Continuous v :=
    (Continuous.div ((slice s.cb t).add continuous_const) (slice ca t) (fun x => ne _)).sub (ct.pow 2)
  have j (x : ℝ) := fixedVertexFlux (fun z => A (t,z)) (fun z => s.u (t,z)) (fun z => s.b (t,z))
    (fun z => s.c (t,z)) (fun z => s.F (t,z)) x (s.d (t,x)) (s.U (t,x))
    (pos _) (ax t ht2 x) (s.ux t h0 x) (s.bx t h0 x) (s.cx t h0 x) (s.fx h0 x) rfl
  rw [(et t ht).deriv] at hd
  suffices (∫ x in -L..L, s.r A t x*s.rTime A k t x) < 0 by linarith

  have va (x) (hx : x ∈ Icc (-L) L) (y) (hy : y ∈ Icc (-L) L) := vary (A:=fun w => A (t,w)) ct (fun w => (ax t ht2 w).log (pos _).ne') he.le hx hy
  have pay := lower t ht _ ct he (by simp only [← eq t ht2]; exact va)
  simp only [← eq t ht2] at pay
  obtain ⟨f,cf,cost,bd⟩ := pay
  apply negativeAtThreshold hl cf cost ct cv (slice cg t) (fun x => (j x).1) he (ends t ht) (fun x => (j x).2.2)
  intro x hx
  have jj := (j x).2.1
  have q := bd x hx
  dsimp only [Function.uncurry,r,rTime,v,boundaryFlux] at *
  rw [move_eq (pos _)]
  simp only [p,div_eq_mul_inv] at jj q ⊢
  refine le_trans ?_ (le_refl (deriv (fun z => edge (A (t,z)) (s.u (t,z)) (s.b (t,z)) (s.c (t,z)) (s.F (t,z)) z) x))
  norm_num at q jj ⊢
  linarith only [jj,q,mul_nonneg (inv_nonneg.mpr (pos (t,x)).le)
    (sq_nonneg (rat (A (t,x)) (s.u (t,x)) x))]
end Film
end
end Ext
end

/-! ## Periodic lifts, growth at infinity and large boxes -/
section
namespace Ext.Film
open KS KS.Solution Set MeasureTheory intervalIntegral Filter Topology
noncomputable section
variable (s : Film)
structure Tilt (P p : ℝ) : Prop where
  ph : ∀ t, 0 ≤ t → Function.Periodic (fun x => s.h (t,x)+p*x) P
  pu : ∀ t, 0 ≤ t → Function.Periodic (fun x => s.u (t,x)) P
  pb : ∀ t, 0 ≤ t → Function.Periodic (fun x => s.b (t,x)) P
  pc : ∀ t, 0 ≤ t → Function.Periodic (fun x => s.c (t,x)) P
  pd : ∀ t, 0 ≤ t → Function.Periodic (fun x => s.d (t,x)) P

lemma growth {P p : ℝ} (hp : 0 < P) (tp : s.Tilt P p) :
    ∃ N : ℝ, 1024 ≤ N ∧ (∀ t ∈ Icc (0:ℝ) 2, ∀ x, |s.u (t,x)| ≤ N/8) ∧
      ∀ t ∈ Icc (0:ℝ) 2, ∀ x, x^2/8-N ≤ s.h (t,x)+x^2/6 := by
  obtain ⟨C,hc⟩ := ((isCompact_Icc (a:=(0:ℝ)) (b:=2)).prod (isCompact_Icc (a:=0) (b:=P))).exists_bound_of_continuousOn
    (show Continuous (fun z => s.h z+p*z.2) by fun_prop).continuousOn
  obtain ⟨U,hu⟩ := ((isCompact_Icc (a:=(0:ℝ)) (b:=2)).prod (isCompact_Icc (a:=0) (b:=P))).exists_bound_of_continuousOn s.cu.continuousOn
  let N := 1024+8*|U|+|C|+16*p^2
  refine ⟨N,by unfold N; linarith [abs_nonneg U,abs_nonneg C,sq_nonneg p],?_,?_⟩
  · intro t ht x
    obtain ⟨y,hy,e⟩ := (tp.pu t ht.1).exists_mem_Ico hp x 0
    rw [zero_add] at hy
    have q := hu (t,y) ⟨ht,Ico_subset_Icc_self hy⟩
    rw [Real.norm_eq_abs] at q
    rw [e]
    unfold N; linarith [le_abs_self U,abs_nonneg C,sq_nonneg p]
  intro t ht x
  have h : -C ≤ s.h (t,x)+p*x := by
    apply all_lower hp (tp.ph t ht.1) _ x
    intro y hy
    have z := hc (t,y) ⟨ht,hy⟩
    rw [Real.norm_eq_abs] at z
    exact (abs_le.mp z).1
  unfold N; linarith [abs_nonneg U,le_abs_self C,sq_nonneg (x-32*p),sq_nonneg x,sq_nonneg p]

lemma safeEq {m : ℝ → ℝ} {D t : ℝ}
    (h : ∀ x, δ ≤ s.gap m D (t,x)) (x) : s.safe m D (t,x) = s.gap m D (t,x) :=
  max_eq_right (by linarith [h x,dp])

lemma variation {m : ℝ → ℝ} {D t L : ℝ} (ht : 0 ≤ t)
    (h : ∀ x, δ ≤ s.gap m D (t,x)) (he : s.R (s.safe m D) L t < 1/5)
    (x) (hx : x ∈ Icc (-L) L) (y) (hy : y ∈ Icc (-L) L) :
    Real.log (s.gap m D (t,y))-Real.log (s.gap m D (t,x)) ≤ 1/5+|y-x|/4 := by
  simp only [R,r,s.safeEq h] at he
  have p (x) := (dp.trans_le (h x)).ne'
  apply vary (A:=fun x => s.gap m D (t,x)) _ _ he.le hx hy
  · unfold rat; apply Continuous.div (by fun_prop) (by unfold gap; dsimp only; fun_prop) p
  intro z
  suffices h : HasDerivAt (fun w => s.gap m D (t,w)) (s.u (t,z)+z/3) z from h.log (p z)
  apply (((((s.hx t ht z).fun_add (((hasDerivAt_id' z).pow 2).div_const 6)).sub_const (m t)).sub_const D).add_const δ).congr_deriv
  norm_num; ring

lemma beginSmall {m : ℝ → ℝ} {D t L N : ℝ} (hl : 0 ≤ L) (hn : 1024 ≤ N)
    (hu : ∀ x, |s.u (t,x)| ≤ N/8)
    (a : ∀ x, (N^2+x^2)/8 ≤ s.gap m D (t,x)) : s.R (s.safe m D) L t < 1/5 := by
  have cr : Continuous (s.r (s.safe m D) t) := by
    unfold r rat; apply Continuous.div (by fun_prop) (by unfold safe gap; dsimp only; fun_prop)
    intro x; exact ((half_pos dp).trans_le (le_max_left _ _)).ne'
  apply lt_trans (b:=(1:ℝ)/8) _ (by norm_num)
  apply initialIntegral hn hl (cr.pow 2)
  intro x
  exact initialPointwise (by linarith : 256 ≤ N) (hu x) ((a x).trans (le_max_right _ _))

-- Taking L to be a multiple of the period fixes the periodic data
-- at both endpoints. The quadratic part of the gap dominates the tilt
-- there, making the two endpoint estimates uniform in time.
def Ends (m : ℝ → ℝ) (D i S L : ℝ) := ∀ t ∈ Ioc i S, ∀ x, |x| = L →
    s.r (s.safe m D) t x^2 ≤ 1/100000 ∧ |s.boundaryFlux (s.safe m D) t x| ≤ 1/100000

lemma smallEnds {P p : ℝ} (hp : 0 < P) (tp : s.Tilt P p)
    {m : ℝ → ℝ} {D i S : ℝ} (hi : 0 ≤ i) (cm : Continuous m)
    (ok : ∀ t ∈ Icc i S, ∀ x, δ ≤ s.gap m D (t,x))
    (M : ℝ) (hm : 0 < M)
    (tail : ∀ t ∈ Icc i S, ∀ x, M ≤ |x| → x^2/32 ≤ s.gap m D (t,x)) :
    ∀ᶠ n : ℕ in atTop, s.Ends m D i S (n*P) := by
  let A := s.safe m D
  have ca : Continuous A := by unfold A safe gap; fun_prop
  obtain ⟨ε,hε,h⟩ := far (S:=S) p (fun t => A (t,0))
    (fun t => s.u (t,0)) (fun t => s.b (t,0)) (fun t => s.c (t,0)) (fun t => s.F (t,0))
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  obtain ⟨n₀,hn₀⟩ := exists_nat_gt (max M ε⁻¹ / P)
  filter_upwards [eventually_ge_atTop n₀] with n hnn
  have hn := hn₀.trans_le (Nat.cast_le.mpr hnn)
  obtain ⟨hl,hd⟩ := max_lt_iff.mp ((div_lt_iff₀ hp).mp hn)
  intro t ht x hx
  have pos : 0 < |x| := by linarith
  have small : |x⁻¹| < ε := by rw [abs_inv,inv_lt_comm₀ pos hε,hx]; exact hd
  have hh := Ioc_subset_Icc_self ht
  have hh0 := hi.trans ht.1.le
  have a := per (y:=0) (tp.ph t hh0) n hx
  have u := per (y:=0) (tp.pu t hh0) n hx
  have b := per (y:=0) (tp.pb t hh0) n hx
  have c := per (y:=0) (tp.pc t hh0) n hx
  have d := per (y:=0) (tp.pd t hh0) n hx
  simp only [add_zero,mul_zero] at a u b c d
  have ax : A (t,x) = A (t,0)-p*x+x^2/6 := by
    unfold A; rw [s.safeEq (ok t hh),s.safeEq (ok t hh)]
    dsimp only [gap]; linarith
  have low := tail t hh x (by linarith)
  rw [← s.safeEq (ok t hh)] at low; change x^2/32 ≤ A (t,x) at low; rw [ax] at low
  change s.r A t x^2 ≤ _ ∧ |s.boundaryFlux A t x| ≤ _
  unfold r boundaryFlux F
  rw [ax,u,b,c,d]
  exact h t ⟨hh0,ht.2⟩ x (abs_pos.mp pos) small low
end
end Ext.Film
end
