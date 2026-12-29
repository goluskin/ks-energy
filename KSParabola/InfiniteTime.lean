module

public import KSParabola.Frame

@[expose] public section

/-!
# From a record minimum to Theorem 1, (3) (§2)

The drift identity converts a lower bound on height into an upper
bound on accumulated energy. The first lemmas isolate this deduction
under the hypothesis RecordStep. The lemma records then supplies that
hypothesis using the barrier with constant downward speed. This route
to (3) is independent of the local comparison of §4.
-/

/-! ## The descending line and the infinite-time theorem -/
section
open KS KS.Solution Ext Ext.Film Set MeasureTheory intervalIntegral Filter Topology
namespace KS
noncomputable section
-- Appendix A fixes the descent speed. The split in (14) uses λ = κ/2.
local notation "κ" => (120000 : ℝ)

-- A minimum of h + κ t on a compact strip selects both the time
-- and the center. Thus only one parabola needs to be followed.
def IsRecord (h : ℝ × ℝ → ℝ) (P S y : ℝ) : Prop :=
  y ∈ Icc 0 P ∧ ∀ t ∈ Icc 0 S, ∀ x ∈ Icc 0 P, h (S,y)+κ*S ≤ h (t,x)+κ*t

/-- A record below the initial floor is impossible. -/
def RecordStep (h : ℝ × ℝ → ℝ) (P floor : ℝ) : Prop :=
  ∀ S y, 0 < S → IsRecord h P S y → h (S,y)+κ*S < floor → False

theorem pointwise {h : ℝ × ℝ → ℝ} {P T floor : ℝ}
    (hc : ContinuousOn h (Icc 0 T ×ˢ Icc 0 P)) (hp : 0 < P) (ht : 0 ≤ T)
    (hi : ∀ x ∈ Icc 0 P, floor ≤ h (0,x)) (step : RecordStep h P floor) :
    ∀ x ∈ Icc 0 P, floor - κ*T ≤ h (T,x) := by
  let f := fun z : ℝ × ℝ => h z + κ*z.1
  have cf : ContinuousOn f (Icc 0 T ×ˢ Icc 0 P) :=
    hc.add (continuous_const.mul continuous_fst).continuousOn
  obtain ⟨⟨S,y⟩,⟨hS,hy⟩,hm⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
    ((nonempty_Icc.mpr ht).prod (nonempty_Icc.mpr hp.le)) cf
  have hs : S ∈ Icc 0 T := hS
  have recd : IsRecord h P S y := by
    refine ⟨hy, ?_⟩
    intro t ht' x hx
    exact hm (show (t,x) ∈ Icc 0 T ×ˢ Icc 0 P from ⟨⟨ht'.1,ht'.2.trans hs.2⟩,hx⟩)
  have lo : floor ≤ h (S,y)+κ*S := by
    by_contra! bad
    have pos : 0 < S := lt_of_le_of_ne hs.1 (by rintro rfl; linarith [hi y hy])
    exact step S y pos recd bad
  intro x hx
  have hx' : h (S,y)+κ*S ≤ h (T,x)+κ*T :=
    hm (show (T,x) ∈ Icc 0 T ×ˢ Icc 0 P from ⟨⟨ht,le_rfl⟩,hx⟩)
  linarith

-- Integrating the pointwise floor in space leaves a fixed initial
-- offset in (7). Dividing by T sends this offset to zero.
theorem finite_bound {h : ℝ × ℝ → ℝ} {e : ℝ → ℝ} {P T floor : ℝ}
    (hc : Continuous h) (hp : 0 < P) (ht : 0 ≤ T)
    (hi : ∀ x ∈ Icc 0 P, floor ≤ h (0,x)) (step : RecordStep h P floor)
    (drift : (∫ t in (0 : ℝ)..T, e t) = 2*(mean h P 0 - mean h P T)) :
    (∫ t in (0 : ℝ)..T, e t) ≤ 2*κ*T + 2*(mean h P 0-floor) := by
  have c : Continuous (fun x => h (T,x)) := hc.comp (continuous_const.prodMk continuous_id)
  have l := integral_mono_on hp.le (intervalIntegrable_const (μ := volume))
    (c.intervalIntegrable 0 P) (pointwise hc.continuousOn hp ht hi step)
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at l
  have hmean : floor - κ*T ≤ mean h P T :=
    (le_div_iff₀ hp).mpr (by rw [mul_comm]; exact l)
  linarith

/-- Epsilon version of limsup ≤ 240000. Conditional on RecordStep and the mean identity. -/
theorem eventual_bound {h : ℝ × ℝ → ℝ} {e : ℝ → ℝ} {P floor : ℝ}
    (hc : Continuous h) (hp : 0 < P)
    (hi : ∀ x ∈ Icc 0 P, floor ≤ h (0,x)) (step : RecordStep h P floor)
    (drift : ∀ T : ℝ, 0 ≤ T → (∫ t in (0 : ℝ)..T, e t) = 2*(mean h P 0 - mean h P T))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, (∫ t in (0 : ℝ)..T, e t) / T ≤ 240000 + ε := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    eventually_ge_atTop (2*(mean h P 0-floor)/ε)] with T ht hT
  rw [div_le_iff₀ ht]
  linarith [finite_bound hc hp ht.le hi step (drift T ht.le), (div_le_iff₀ hε).mp hT]

namespace Solution
variable {P : ℝ} (s : Solution P)
-- The factor two in (6) gives the constant 2κ = 240000 in (3).
-- The floor b−N² affects only the transient in (7).
/-- At a minimum of h + κ t, fix the center and compare to the line
through the minimum. Its gap dominates the quadratic at every earlier time.
A sufficiently low record gives small initial variation and violates the
strict barrier at the minimum. -/
lemma records (hp : 0 < P) {b N : ℝ} (hn : 1024 ≤ N)
    (hb : ∀ x, b ≤ s.height (0,x))
    (hu : ∀ x, |s.u (0,x)| ≤ N/8) :
    RecordStep s.height P (b-N^2) := by
  intro S y hs recd bad
  let f := frame s (T:=2) le_rfl y 0
  have fh (t x : ℝ) : f.h (t,x) = s.height (t,y+x)-s.height (2,y) := by simp [f,frame]
  let m := fun t => s.height (S,y)-s.height (2,y)+κ*(S-t)
  have cm : Continuous m := by unfold m; fun_prop
  have low (t) (ht : t ∈ Icc 0 S) (x) : x^2/6+δ ≤ f.gap m 0 (t,x) := by
    have w : ∀ z ∈ Icc 0 P, s.height (S,y)+κ*S-κ*t ≤ s.height (t,z) :=
      fun z hz => sub_le_iff_le_add.mpr (recd.2 t ht z hz)
    have q := all_lower hp (s.ph t ht.1) w (y+x)
    simp only [gap,fh,m]; linarith
  have ok (t) (ht : t ∈ Icc 0 S) (x) : δ ≤ f.gap m 0 (t,x) := by linarith [low t ht x,sq_nonneg x]
  have en := f.smallEnds hp (frameTilt s (T:=2) le_rfl y 0) le_rfl cm ok 1 one_pos
    (fun t ht x _ => by linarith [low t ht x,sq_nonneg x,dp])
  obtain ⟨n,hn'⟩ := exists_nat_gt ((100000:ℝ)/P)
  obtain ⟨j,hj,ends⟩ := ((eventually_ge_atTop n).and en).exists
  let L := (j:ℝ)*P
  have hl : 100000 < L := (div_lt_iff₀ hp).mp (hn'.trans_le (Nat.cast_le.mpr hj))
  have pl : 0 ≤ L := by linarith
  have init : f.R (f.safe m 0) L 0 < 1/5 := by
    apply f.beginSmall pl hn
    · intro x; simpa [f,frame] using hu (y+x)
    intro x
    simp only [gap,fh,m]
    linarith [hb (y+x),dp,sq_nonneg x,sq_nonneg N]
  have es : f.R (f.safe m 0) L S < 1/5 := by
    apply f.barrier (fun _ => -κ) pl le_rfl cm continuous_const _ ok ends _ init hs.le
    · intro t _
      apply Eventually.of_forall
      intro z
      apply ((((hasDerivAt_id' z).const_sub S).const_mul κ).const_add _).congr_deriv
      norm_num
    intro t ht r cr he _
    have w := low t (Ioc_subset_Icc_self ht)
    -- Doubling the split as in (14) cancels the small-gap term.
    -- The rational weight uses 600² = 6 · (κ/2).
    apply pay (fun x => dp.trans_le (ok t (Ioc_subset_Icc_self ht) x)) cr he 2 1 (κ/2) 6 600
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    intro x _
    constructor <;> linarith [w x,dp]
  have fin := right_mem_Icc.mpr hs.le
  have az : f.gap m 0 (S,0) = δ := by simp [gap,fh,m]
  exact excludeSmallGap hl (z:=0) ⟨by linarith,by linarith⟩ az
    (fun x _ => by linarith [low S fin x,sq_nonneg x,dp])
    (f.variation hs.le (ok S fin) es)

/-- Infinite-time upper mean energy at most 240000 for the slope equation.
The only inputs are a positive period and the classical solution data. -/
theorem mean_energy (hp : 0 < P) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, (∫ t in (0 : ℝ)..T, s.energy t) / T ≤ 240000 + ε := by
  obtain ⟨H,hH⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := P)).exists_bound_of_continuousOn
    (slice s.ch 0).continuousOn
  obtain ⟨U,hU⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := P)).exists_bound_of_continuousOn
    (slice s.cu 0).continuousOn
  let N := 1024 + 8*|U|
  have hn : 1024 ≤ N := by unfold N; linarith [abs_nonneg U]
  have hb : ∀ x, -H ≤ s.height (0,x) := by
    apply all_lower hp (s.ph 0 le_rfl)
    intro x hx
    have h := hH x hx
    rw [Real.norm_eq_abs] at h
    exact (abs_le.mp h).1
  have hu (x : ℝ) : |s.u (0,x)| ≤ N/8 := by
    obtain ⟨y,hy,eq⟩ := (s.pu 0 le_rfl).exists_mem_Ico hp x 0
    rw [zero_add] at hy
    have h := hU y (Ico_subset_Icc_self hy)
    rw [Real.norm_eq_abs] at h
    rw [eq]
    unfold N
    linarith [le_abs_self U]
  exact eventual_bound s.ch hp (fun x _ => by linarith [hb x,sq_nonneg N])
    (s.records hp hn hb hu) s.drift ε hε

-- The eventual estimate for every positive ε gives exactly the
-- limsup formulation, without assuming the time average converges.
/-- Uniform, explicit bound on infinite-time mean square of the slope. -/
theorem limsup_energy (hp : 0 < P) :
    Filter.limsup (fun T : ℝ =>
      (∫ t in (0 : ℝ)..T, ((∫ x in (0 : ℝ)..P, s.u (t,x)^2) / P)) / T)
      atTop ≤ 240000 := by
  let f := fun T : ℝ => (∫ t in (0 : ℝ)..T, s.energy t) / T
  have h0 : ∀ᶠ T in atTop, 0 ≤ f T := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    exact div_nonneg (intervalIntegral.integral_nonneg hT.le fun _ _ =>
      div_nonneg (intervalIntegral.integral_nonneg hp.le fun _ _ => sq_nonneg _) hp.le) hT.le
  change Filter.limsup f atTop ≤ 240000
  rw [Filter.limsup_le_iff' (isCoboundedUnder_le_of_eventually_le _ h0)
    (show IsBoundedUnder (· ≤ ·) atTop f from ⟨240000+1, s.mean_energy hp 1 one_pos⟩)]
  intro y hy
  have h := s.mean_energy hp (y-240000) (sub_pos.mpr hy)
  rw [show (240000 : ℝ)+(y-240000) = y by ring] at h
  exact h
end Solution
end
end KS
end
