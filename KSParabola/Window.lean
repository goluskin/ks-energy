module

public import KSParabola.LocalComparison

@[expose] public section

/-!
# A bound independent of the initial profile (§5)

Lemma 3 at a spatial minimum bounds an earlier local average.
Iterating backwards gives a low local average at one center. We then
travel forward from that center to every point in the period. Spatial
averaging now permits use of the drift identity. The intermediate result (27) for a half-period
is used twice for (4) and again at the largest scale in §6.5.
-/

/-! ## Spatial averages and the mean drift over a time interval -/
section
open KS KS.Solution Set MeasureTheory intervalIntegral
namespace Ext
noncomputable section
lemma swap {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (f : ℝ → ℝ → ℝ) (cf : Continuous (Function.uncurry f)) :
    (∫ x in a..b, ∫ y in c..d, f x y) = ∫ y in c..d, ∫ x in a..b, f x y := by
  simp only [integral_of_le hab,integral_of_le hcd]
  apply MeasureTheory.integral_integral_swap
  rw [Measure.prod_restrict]
  exact ((cf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self))

lemma shiftInt {P : ℝ} {f : ℝ → ℝ} (p : Function.Periodic f P) (z : ℝ) :
    (∫ x in (0:ℝ)..P, f (x+z)) = ∫ x in (0:ℝ)..P, f x := by
  rw [integral_comp_add_right,zero_add,add_comm P]
  simpa only [zero_add] using p.intervalIntegral_add_eq z 0

lemma avgConst {f : ℝ → ℝ} (cf : Continuous f) (a : ℝ) :
    avg (fun x => f x-a) = avg f-a := by
  unfold avg
  simp only [mul_sub]
  rw [intervalIntegral.integral_sub ((cw.point_mul cf).intervalIntegrable _ _)
    ((cw.point_mul continuous_const).intervalIntegrable _ _),intervalIntegral.integral_mul_const]
  change (_ - mass*a)/mass = _
  have := mp
  field_simp

variable {P : ℝ} (s : Solution P)
-- Averaging a local average over a period recovers the spatial mean.
-- This is where the unit mass of the kernel removes the smoothing.
lemma avgMean (hp : 0 < P) {t : ℝ} (ht : 0 ≤ t) :
    (∫ x in (0:ℝ)..P, (film s).H t x) = ∫ x in (0:ℝ)..P, s.height (t,x) := by
  change (∫ x in (0:ℝ)..P, (∫ y in (-1:ℝ)..1, W y*s.height (t,x+y))/mass) = _
  rw [intervalIntegral.integral_div,swap hp.le (by norm_num : (-1:ℝ) ≤ 1)
    (fun x y => W y*s.height (t,x+y)) (by unfold Function.uncurry; fun_prop)]
  simp_rw [intervalIntegral.integral_const_mul,shiftInt (s.ph t ht)]
  rw [intervalIntegral.integral_mul_const]
  change mass*_ / mass = _
  have := mp
  field_simp
lemma intervalBound {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) {C : ℝ}
    (h : ∀ x ∈ Icc (0:ℝ) P, (film s).H a x ≤ s.height (b,x)+C) (hp : 0 < P) :
    (∫ t in a..b, s.energy t) ≤ 2*C := by
  have ce : Continuous s.energy := by have := s.cu; unfold energy; fun_prop
  have ch : Continuous (fun x => (film s).H a x) := by unfold Film.H avg; fun_prop
  have j := integral_mono_on hp.le (ch.intervalIntegrable (μ:=volume) _ _)
    (((slice s.ch b).point_add (continuous_const (y:=C))).intervalIntegrable _ _) h
  rw [avgMean s hp ha,intervalIntegral.integral_add ((slice s.ch b).intervalIntegrable _ _)
    intervalIntegrable_const, intervalIntegral.integral_const,smul_eq_mul,sub_zero] at j
  have l : mean s.height P a ≤ mean s.height P b + C := by
    unfold mean
    rw [div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
    linarith
  have z := integral_add_adjacent_intervals (ce.intervalIntegrable (μ:=volume) 0 a) (ce.intervalIntegrable a b)
  rw [s.drift a ha,s.drift b (ha.trans hab)] at z
  linarith
end
end Ext
end

/-! ## Iterating the local comparison over a period -/
section
open KS KS.Solution Set MeasureTheory intervalIntegral
namespace Ext
noncomputable section
variable {P T : ℝ} (s : Solution P)

lemma bottom (hp : 0 < P) (ht : 0 ≤ T) :
    ∃ y ∈ Icc (0:ℝ) P, ∀ x, s.height (T,y) ≤ s.height (T,x) := by
  obtain ⟨y,hy,h⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hp.le) (slice s.ch T).continuousOn
  exact ⟨y,hy,all_lower hp (s.ph T ht) (fun z hz => h hz)⟩

-- For (26) take p = 0. At a spatial minimum the translated terminal
-- height is nonnegative, which immediately implies (17).
lemma back (hp : 0 < P) (ht : 2 ≤ T) :
    ∃ y ∈ Icc (0:ℝ) P, ∀ x, (film s).H (T-1) y ≤ s.height (T,x)+6000000000 := by
  obtain ⟨y,hy,h⟩ := bottom s hp (by linarith : 0 ≤ T)
  have c := contactFrame s hp ht y 0 (fun x => by linarith [h (y+x),sq_nonneg x])
  simp only [Film.H,frame,zero_mul,zero_pow (by decide : 2 ≠ 0),zero_div,sub_zero,zero_add,add_zero,
    show T-2+1 = T-1 by ring] at c
  rw [avgConst (by fun_prop)] at c
  refine ⟨y,hy,fun x => ?_⟩
  unfold Film.H film
  linarith [h x]

-- The center may change at each step. A minimum is at most any
-- normalized local average, so the successive estimates still compose.
lemma iterateComparison (hp : 0 < P) (n : ℕ) (ht : (n:ℝ)+2 ≤ T) :
    ∃ y ∈ Icc (0:ℝ) P, ∀ x, (film s).H (T-n-1) y ≤ s.height (T,x)+(n+1:ℝ)*6000000000 := by
  induction n generalizing T with
  | zero => simpa using back s hp (show 2 ≤ T by simpa using ht)
  | succ n ih =>
    push_cast at *
    obtain ⟨v,hv,b⟩ := back s hp (show 2 ≤ T by linarith [Nat.cast_nonneg (α:=ℝ) n])
    obtain ⟨w,_,m⟩ := bottom s hp (by linarith [Nat.cast_nonneg (α:=ℝ) n] : 0 ≤ T-1)
    have l : s.height (T-1,w) ≤ (film s).H (T-1) v :=
      leAvg (f:=fun x => s.height (T-1,v+x)) (by fun_prop) (fun x _ => m _)
    obtain ⟨y,hy,h⟩ := ih (by linarith : (n:ℝ)+2 ≤ T-1)
    refine ⟨y,hy,fun x => ?_⟩
    rw [show T-((n:ℝ)+1)-1=T-1-n-1 by ring]
    linarith [h w,b x]

-- The interval in (27) ends at T. This backward orientation lets §6
-- use the estimate even at the earliest allowed observation time T = P.
/-- The backward iteration makes n+1 comparisons, where n = floor(P-2).
This leaves at least P/6 units of time to travel before the half-period
window starts. Even using representatives in [0,P], speed six suffices. -/
theorem halfWindow (hp : 6 ≤ P) (ht : P ≤ T) :
    (∫ t in T-P/2..T, s.energy t) ≤ 27000000000 * (P/2) := by
  have pp : 0 < P := by linarith
  let n := ⌊P-2⌋₊
  have hn : (n:ℝ) ≤ P-2 := Nat.floor_le (by linarith)
  have hn' : P-2 < (n:ℝ)+1 := Nat.lt_floor_add_one _
  obtain ⟨y,hy,h⟩ := iterateComparison s pp n (by linarith : (n:ℝ)+2 ≤ T)
  let d := T-P/2-(T-n-1)
  have dl : P/6 ≤ d := by unfold d; linarith
  have du : d ≤ P/2 := by unfold d; linarith
  have pd : 0 < d := by linarith
  apply le_trans (intervalBound s (by linarith : 0 ≤ T-P/2) (by linarith : T-P/2 ≤ T)
    (C:=6750000000*P) _ pp) (by linarith)
  intro x hx
  let v := (x-y)/d
  have vl : -6 ≤ v := (le_div_iff₀ pd).mpr (by linarith [hx.1,hy.2])
  have vu : v ≤ 6 := (div_le_iff₀ pd).mpr (by linarith [hx.2,hy.1])
  have vv : v^2 ≤ 36 := by nlinarith
  have j := (film s).travel (by linarith : 0 ≤ T-n-1) (by linarith : T-n-1 ≤ T-P/2) y v
  change (film s).H (T-P/2) (y+v*d) ≤ (film s).H (T-n-1) y+d*(v^2/2+149999) at j
  rw [show y+v*d=x by unfold v; rw [div_mul_cancel₀ _ pd.ne']; ring] at j
  linarith [h x,mul_le_mul_of_nonneg_left vv pd.le]

/-- Apply the preceding estimate at the midpoint and right endpoint of
the forward window in (4). -/
theorem window (hp : 6 ≤ P) (ht : P ≤ T) :
    (∫ t in T..T+P, s.energy t)/P ≤ 27000000000 := by
  have ce : Continuous s.energy := by have := s.cu; unfold energy; fun_prop
  have l := halfWindow s hp (by linarith : P ≤ T+P/2)
  have r := halfWindow s hp (by linarith : P ≤ T+P)
  rw [add_sub_cancel_right] at l
  rw [show T+P-P/2 = T+P/2 by ring] at r
  rw [div_le_iff₀ (by linarith : 0 < P),
    ← integral_add_adjacent_intervals (ce.intervalIntegrable T (T+P/2))
      (ce.intervalIntegrable (T+P/2) (T+P))]
  linarith only [l,r]
end
end Ext
end
