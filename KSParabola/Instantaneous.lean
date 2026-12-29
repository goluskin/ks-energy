module

public import KSParabola.Window

@[expose] public section

/-!
# From a half-period to the endpoint (Theorem 1, (5))

Read shortWindow first for the key estimate (29). It combines two
facts proved here in dependency order. Comparison along minimizing
paths (§6.3) controls how far the regularized height can descend.
The deficit estimate (§6.4) bounds the cost of removing the regularization
at the earlier time. The exact coefficient of that cost makes it possible
to integrate over scales in §6.5. Finally (28) turns the last unit of
accumulated energy into a bound at its right endpoint.
-/

/-! ## Hopf–Lax minimization and iteration -/
section
open KS KS.Solution Set MeasureTheory intervalIntegral
namespace Ext
noncomputable section
variable {P T d τ : ℝ} (s : Solution P)
-- The minimum over y of action is S_d h(t)(x). We carry the minimizing
-- point explicitly so that the contact hypothesis can be checked there.
def action (t d x y : ℝ) := s.height (t,y)+(x-y)^2/(2*d)

lemma nearest (hp : 0 < P) (ht : 0 ≤ T) (hd : 0 < d) (x v : ℝ) :
    ∃ y ∈ Icc (x-P) (x+P), action s T d x y ≤ action s T d x v := by
  by_cases h : v ∈ Icc (x-P) (x+P)
  · exact ⟨v,h,le_rfl⟩
  obtain ⟨y,hy,e⟩ := (s.ph T ht).exists_mem_Ico hp v x
  refine ⟨y,⟨by linarith [hy.1],hy.2.le⟩,?_⟩
  unfold action; rw [e]
  apply add_le_add_right
  apply div_le_div_of_nonneg_right _ (by positivity)
  have a : (x-y)^2 ≤ P^2 := by nlinarith [hy.1,hy.2]
  simp only [mem_Icc,not_and_or,not_le] at h
  rcases h with h|h <;> nlinarith

lemma minim (hp : 0 < P) (ht : 0 ≤ T) (hd : 0 < d) (x : ℝ) :
    ∃ y, ∀ v, action s T d x y ≤ action s T d x v := by
  have c : Continuous (action s T d x) := by unfold action; fun_prop
  obtain ⟨y,_,h⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by linarith : x-P ≤ x+P)) c.continuousOn
  refine ⟨y,fun v => ?_⟩
  obtain ⟨z,hz,e⟩ := nearest s hp ht hd x v
  exact (h hz).trans e

/-- The common identity of §6.3 before minimizing over z. Both paths
arrive at x at time T + d. Moving the start back by τ increases the
travel time to d + τ. In the frame of speed p the terms linear in z
cancel, leaving only the height and a quadratic penalty. -/
lemma frameAction (ht : 2 ≤ T) (hd : 0 < d) (hτ : 0 ≤ τ) (x y z : ℝ) :
    let p := (x-y)/d
    action s (T-τ) (d+τ) x (y-p*τ+z) =
      action s T d x y + (frame s ht y p).h (2-τ,z) + z^2/(2*(d+τ)) := by
  intro p
  have : 0 < d+τ := add_pos_of_pos_of_nonneg hd hτ
  dsimp only [action,frame]
  rw [show T-2+(2-τ)=T-τ by ring,show 2-τ-2= -τ by ring,mul_neg,← sub_eq_add_neg]
  unfold p
  field_simp
  ring

/-- Equation (30) in competitor form. For any terminal competitor v we
construct an earlier one, avoiding a measurable selection of minimizers.
Use frameAction twice, first at time lag zero, then at the desired lag. -/
lemma oneHop (hp : 0 < P) (ht : 2 ≤ T) (hd : 6 ≤ d)
    (hτ : τ ∈ Icc (0:ℝ) 1) (x v : ℝ) :
    ∃ w, action s (T-τ) (d+τ) x w ≤ action s T d x v+6001000000 := by
  have pd : 0 < d := by linarith
  obtain ⟨y,h⟩ := minim s hp (by linarith : 0 ≤ T) pd x
  let p := (x-y)/d
  let g := frame s ht y p
  -- At lag zero minimality gives the supporting parabola (17).
  have c := contactFrame s hp ht y p (fun z => by
    have eq := frameAction s ht pd (τ := 0) le_rfl x y z
    simp only [sub_zero, mul_zero, add_zero] at eq
    have a := h (y+z)
    rw [eq] at a
    have support : -(z^2/(2*d)) ≤ g.h (2,z) := by linarith only [a]
    have flat : z^2/(2*d) ≤ z^2/12 :=
      div_le_div_of_nonneg_left (sq_nonneg z) (by norm_num) (by linarith)
    have lower : -z^2/12 ≤ g.h (2,z) := by linarith only [flat,support]
    simpa [g,frame] using lower)
  -- Move forward from local time 1, keeping the center fixed.
  have b := g.travel (by norm_num : (0:ℝ) ≤ 1) (by linarith [hτ.2] : 1 ≤ 2-τ) 0 0
  simp only [zero_mul,add_zero] at b
  have low : g.H (2-τ) 0 ≤ 6000150000 := by change g.H 1 0 ≤ _ at c; linarith [hτ.1]
  have cg : Continuous (fun z => g.h (2-τ,0+z)) := by fun_prop
  obtain ⟨z,hz,m⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by norm_num : (-1:ℝ) ≤ 1)) cg.continuousOn
  have a : g.h (2-τ,0+z) ≤ g.H (2-τ) 0 := leAvg cg (fun x hx => m hx)
  have dz : 0 < d+τ := by linarith [hτ.1]
  have q : z^2/(2*(d+τ)) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [hz.1,hz.2,hτ.1]
  -- At lag τ, use the point z whose height is at most the local average.
  refine ⟨y-p*τ+z,?_⟩
  rw [frameAction s ht pd hτ.1 x y z]
  rw [zero_add] at a
  linarith only [a,low,q,h v]

-- For (31) the output competitor of one step becomes the input to
-- the next. Only the number of steps contributes to the error.
lemma hops (hp : 0 < P) (n : ℕ) (ht : 2 ≤ T-τ) (hd : 6 ≤ d)
    (hτ : 0 ≤ τ) (hn : τ ≤ n) (x v : ℝ) :
    ∃ w, action s (T-τ) (d+τ) x w ≤ action s T d x v+n*6001000000 := by
  induction n generalizing T d τ v with
  | zero =>
    have e : τ = 0 := by norm_num at hn; linarith
    exact ⟨v,by simp [e]⟩
  | succ n ih =>
    push_cast at hn ⊢
    let a := min τ 1
    have ha : a ∈ Icc (0:ℝ) 1 := ⟨le_min hτ (by norm_num),min_le_right _ _⟩
    have at' : a ≤ τ := min_le_left _ _
    have r : τ-a ≤ n := by
      unfold a; rcases le_total τ 1 with h|h
      · rw [min_eq_left h,sub_self]; positivity
      · rw [min_eq_right h]; linarith
    obtain ⟨y,b⟩ := oneHop s hp (by linarith : 2 ≤ T) hd ha x v
    obtain ⟨w,q⟩ := ih (by linarith : 2 ≤ T-a-(τ-a)) (by linarith [ha.1] : 6 ≤ d+a) (by linarith) r y
    rw [show T-a-(τ-a)=T-τ by ring,show d+a+(τ-a)=d+τ by ring] at q
    exact ⟨w,by linarith⟩
end
end Ext
end

/-! ## A one-sided estimate along each ray -/
section
open KS KS.Solution Set MeasureTheory intervalIntegral
namespace Ext
noncomputable section
variable {P d : ℝ}
def ramp (d q z : ℝ) := max (q-z/d) 0
@[fun_prop] lemma cramp (d : ℝ) : Continuous (Function.uncurry (ramp d)) := by
  unfold Function.uncurry ramp; fun_prop

lemma triangle (hp : 0 < P) (hd : 0 < d) (q : ℝ) :
    (∫ z in (0:ℝ)..P, ramp d q z) ≤ d*(max q 0)^2/2 := by
  have c : Continuous (ramp d q) := by unfold ramp; fun_prop
  by_cases h : q ≤ 0
  · have e : (∫ z in (0:ℝ)..P, ramp d q z) = ∫ _ in (0:ℝ)..P, (0:ℝ) := by
      apply integral_congr; rw [uIcc_of_le hp.le]
      intro z hz; exact max_eq_right (by have := hz.1; linarith [div_nonneg hz.1 hd.le])
    rw [e,max_eq_right h]; simp
  have pq := lt_of_not_ge h
  let a := min P (d*q)
  have pa : 0 ≤ a := le_min hp.le (by positivity)
  have ap : a ≤ P := min_le_left _ _
  have eq : (∫ z in a..P, ramp d q z) = 0 := by
    rcases le_total P (d*q) with h|h
    · simp [a,min_eq_left h]
    have j : (∫ z in a..P, ramp d q z) = ∫ _ in a..P, (0:ℝ) := by
      apply integral_congr; rw [uIcc_of_le ap]
      intro z hz
      have l : d*q ≤ z := by simpa [a,min_eq_right h] using hz.1
      exact max_eq_right (sub_nonpos.mpr ((le_div_iff₀ hd).mpr (by linarith)))
    rw [j]; simp
  rw [← integral_add_adjacent_intervals (c.intervalIntegrable 0 a) (c.intervalIntegrable a P),eq,
    add_zero,max_eq_left pq.le]
  have der : ∀ z ∈ uIcc 0 a, HasDerivAt (fun w => q*w-w^2/(2*d)) (ramp d q z) z := by
    rw [uIcc_of_le pa]; intro z hz
    have l := hz.2.trans (show a ≤ d*q from min_le_right _ _)
    apply (((hasDerivAt_id' z).const_mul q).fun_sub (((hasDerivAt_id' z).pow 2).div_const (2*d))).congr_deriv
    rw [ramp,max_eq_left (sub_nonneg.mpr ((div_le_iff₀ hd).mpr (by linarith)))]
    norm_num; field_simp
  rw [integral_eq_sub_of_hasDerivAt der (c.intervalIntegrable _ _)]
  field_simp
  linarith [sq_nonneg (d*q-a)]

lemma oneway (hd : 0 < d) {f v : ℝ → ℝ} (cv : Continuous v)
    (df : ∀ z, HasDerivAt f (v z) z) {a : ℝ} (ha : a ∈ Icc 0 P) :
    f a-f 0-a^2/(2*d) ≤ ∫ z in (0:ℝ)..P, ramp d (v z) z := by
  have c : Continuous (fun z => ramp d (v z) z) := by unfold ramp; fun_prop
  have cf : Continuous (fun z => v z-z/d) := by fun_prop
  have der (z : ℝ) : HasDerivAt (fun z => f z-z^2/(2*d)) (v z-z/d) z := by
    apply ((df z).fun_sub (((hasDerivAt_id' z).pow 2).div_const (2*d))).congr_deriv
    norm_num; field_simp
  have h := integral_mono_on ha.1 (cf.intervalIntegrable (μ:=volume) _ _)
    (c.intervalIntegrable _ _) (fun z _ => le_max_left _ (0:ℝ))
  rw [integral_eq_sub_of_hasDerivAt (fun z _ => der z) (cf.intervalIntegrable _ _)] at h
  apply le_trans _ (integral_mono_interval le_rfl ha.1 ha.2 (Filter.Eventually.of_forall
    (fun z => le_max_right (v z-z/d) 0)) (c.intervalIntegrable _ _))
  norm_num at h; unfold ramp at h; linarith
end
end Ext
end

/-! ## The exact coefficient of the integrated deficit -/
section
open KS KS.Solution Set MeasureTheory intervalIntegral
namespace Ext
noncomputable section
variable {P d T τ : ℝ}
def side (P d : ℝ) (u : ℝ → ℝ) (v x : ℝ) := ∫ z in (0:ℝ)..P, ramp d (u (x+v*z)) z
lemma cside {u : ℝ → ℝ} (cu : Continuous u) (P d v : ℝ) :
    Continuous (side P d u v) := by unfold side ramp; fun_prop
lemma sideInt (hp : 0 < P) (hd : 0 < d) {u : ℝ → ℝ} (cu : Continuous u)
    (pu : Function.Periodic u P) (v : ℝ) :
    (∫ x in (0:ℝ)..P, side P d u v x) ≤ ∫ x in (0:ℝ)..P, d*(max (u x) 0)^2/2 := by
  unfold side
  rw [swap hp.le hp.le (fun x z => ramp d (u (x+v*z)) z) (by unfold Function.uncurry ramp; fun_prop)]
  have h (z : ℝ) : (∫ x in (0:ℝ)..P, ramp d (u (x+v*z)) z) =
      ∫ x in (0:ℝ)..P, ramp d (u x) z :=
    shiftInt (f:=fun x => ramp d (u x) z) (fun x => by dsimp only; rw [pu x]) _
  simp_rw [h]
  rw [swap hp.le hp.le (fun z x => ramp d (u x) z) (by unfold Function.uncurry ramp; fun_prop)]
  exact integral_mono_on hp.le ((show Continuous (fun x => ∫ z in (0:ℝ)..P, ramp d (u x) z)
    by unfold ramp; fun_prop).intervalIntegrable _ _)
    ((show Continuous (fun x => d*(max (u x) 0)^2/2) by fun_prop).intervalIntegrable _ _)
    (fun x _ => triangle hp hd _)

-- In (32) the auxiliary functional includes a factor two. Here loss
-- bounds the undoubled pointwise difference h − S_d h. Integrating the
-- two directions gives the coefficient d/2 before applying (6).
/-- Periodicity lets us restrict both rays to distance P. Integrating
their triangular costs preserves the factor d/2 needed for scaleBound. -/
def loss (P d : ℝ) (u : ℝ → ℝ) (x : ℝ) := side P d u (-1) x+side P d (-u) 1 x
lemma lossInt (hp : 0 < P) (hd : 0 < d) {u : ℝ → ℝ} (cu : Continuous u)
    (pu : Function.Periodic u P) :
    (∫ x in (0:ℝ)..P, loss P d u x) ≤ d/2*(∫ x in (0:ℝ)..P, u x^2) := by
  unfold loss
  have cn : Continuous (-u) := cu.neg
  rw [intervalIntegral.integral_add ((cside cu _ _ _).intervalIntegrable _ _)
    ((cside cn _ _ _).intervalIntegrable _ _),← intervalIntegral.integral_const_mul]
  apply le_trans (add_le_add (sideInt hp hd cu pu (-1)) (sideInt hp hd cn
    (fun x => by simp only [Pi.neg_apply,pu x]) 1))
  apply le_of_eq
  have c (f : ℝ → ℝ) (cf : Continuous f) : Continuous (fun x => d*(max (f x) 0)^2/2) := by fun_prop
  rw [← intervalIntegral.integral_add ((c u cu).intervalIntegrable _ _) ((c _ cn).intervalIntegrable _ _)]
  apply integral_congr
  intro x _
  simp only [Pi.neg_apply]
  rcases le_total 0 (u x) with h|h
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]; ring
  · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]; ring

variable (s : Solution P)
-- This form works directly with the competitor returned by hops.
-- It avoids having to integrate a choice of minimizing points in x.
lemma deficit (hp : 0 < P) (ht : 0 ≤ T) (hd : 0 < d) (x v : ℝ) :
    s.height (T,x) ≤ action s T d x v+loss P d (fun y => s.u (T,y)) x := by
  obtain ⟨y,hy,h⟩ := nearest s hp ht hd x v
  apply le_trans _ (add_le_add_left h _)
  let u := fun z => s.u (T,z)
  have cu : Continuous u := slice s.cu T
  have pos (w : ℝ → ℝ) (a : ℝ) : 0 ≤ side P d w a x :=
    intervalIntegral.integral_nonneg hp.le (fun _ _ => le_max_right _ _)
  change s.height (T,x) ≤ s.height (T,y)+(x-y)^2/(2*d)+(side P d u (-1) x+side P d (-u) 1 x)
  rcases le_total y x with a|a
  · have j := oneway hd (f:=fun z => -s.height (T,x+(-1)*z))
      (v:=fun z => u (x+(-1)*z)) (by fun_prop) (fun z => by
        apply ((s.hx T _).comp z (((hasDerivAt_id' z).const_mul (-1)).const_add x)).neg.congr_deriv
        unfold u; ring) (show x-y ∈ Icc (0:ℝ) P from ⟨by linarith,by linarith [hy.1]⟩)
    rw [show x+(-1)*(x-y)=y by ring,mul_zero,add_zero] at j
    unfold side at *
    linarith [pos (-u) 1]
  · have j := oneway hd (f:=fun z => -s.height (T,x+1*z))
      (v:=fun z => (-u) (x+1*z)) (by simp only [Pi.neg_apply]; fun_prop) (fun z => by
        apply ((s.hx T _).comp z (((hasDerivAt_id' z).const_mul 1).const_add x)).neg.congr_deriv
        simp [u]) (show y-x ∈ Icc (0:ℝ) P from ⟨by linarith,by linarith [hy.2]⟩)
    rw [show x+1*(y-x)=y by ring,mul_zero,add_zero,show (y-x)^2=(x-y)^2 by ring] at j
    unfold side at *
    linarith [pos u (-1)]
end
end Ext
end

/-! ## The energy growth inequality and the final unit interval -/
section
open KS KS.Solution Set MeasureTheory intervalIntegral Filter Topology
namespace Ext
noncomputable section
variable {P T : ℝ} (s : Solution P)
@[fun_prop] lemma energyCont : Continuous s.energy := by have := s.cu; unfold energy; fun_prop
lemma enn (hp : 0 < P) (t : ℝ) : 0 ≤ s.energy t :=
  div_nonneg (integral_nonneg hp.le (fun _ _ => sq_nonneg _)) hp.le

lemma growthRate (hp : 0 < P) {t : ℝ} (ht : 0 < t) :
    ∃ v, HasDerivAt s.energy v t ∧ v ≤ s.energy t/2 := by
  have cu := s.cu
  have cb := s.cb
  have cc := s.cc
  have cd := s.cd
  let g := fun t x => 2*s.u (t,x)*s.U (t,x)
  have cg : Continuous (Function.uncurry g) := by unfold Function.uncurry g; fun_prop
  have h := param (F:=fun t x => s.u (t,x)^2) (G:=g) (cu.point_pow 2) cg
    (t:=t) (by
      filter_upwards [eventually_gt_nhds ht] with r hr
      intro x
      apply ((s.pde r hr x).pow 2).congr_deriv
      simp [g,U]) 0 P
  refine ⟨_,h.div_const P,?_⟩
  let J := fun x => -2*s.u (t,x)^3/3-2*s.u (t,x)*s.d (t,x)+2*s.b (t,x)*s.c (t,x)
  have cj : Continuous J := by unfold J; fun_prop
  have hj (x : ℝ) : g t x-s.u (t,x)^2/2 ≤ deriv J x ∧ DifferentiableAt ℝ J x := by
    have u := s.du t ht.le x
    have b := s.db t ht.le x
    have c := s.dc t ht.le x
    have d := s.dd t ht.le x
    have j := ((((u.fun_pow 3).const_mul (-2)).div_const 3).fun_sub
      ((u.const_mul 2).fun_mul d)).fun_add ((b.const_mul 2).fun_mul c)
    refine ⟨?_,j.differentiableAt⟩
    unfold J; rw [j.deriv]; unfold g U
    norm_num; linarith [sq_nonneg (s.u (t,x)+2*s.c (t,x))]
  have c1 : Continuous (g t) := slice cg t
  have c2 := ((slice s.cu t).point_pow 2).div_const 2
  have e := integral_le_sub_of_hasDeriv_right_of_le hp.le cj.continuousOn (g':=deriv J)
    (fun x _ => (hj x).2.hasDerivAt.hasDerivWithinAt) (c1.point_sub c2).integrableOn_Icc (fun x _ => (hj x).1)
  have j0 : J P = J 0 := by
    have a := s.pu t ht.le 0
    have b := s.pb t ht.le 0
    have c := s.pc t ht.le 0
    have d := s.pd t ht.le 0
    simp only [zero_add] at a b c d
    unfold J; rw [a,b,c,d]
  rw [j0,intervalIntegral.integral_sub (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _),
    intervalIntegral.integral_div] at e
  unfold energy
  rw [div_right_comm _ P 2]
  exact div_le_div_of_nonneg_right (by linarith) hp.le

-- I s T τ accumulates energy over the last τ time units ending at T.
-- The right endpoint stays fixed as the scale varies.
def I (T τ : ℝ) := ∫ t in T-τ..T, s.energy t
-- §6.1, (28). Weighting the growth inequality removes the unknown
-- energy at T−1 and leaves an estimate in terms of I s T 1.
/-- Integrating factor chosen to vanish at the left endpoint. -/
lemma endpointExact (hp : 0 < P) (ht : 2 ≤ T) :
    2*(1-Real.exp (-1/2))*s.energy T ≤ I s T 1 := by
  let g := fun t => 2*(1-Real.exp ((T-1-t)/2))
  let f := fun t => -(g t*s.energy t)
  have cf : Continuous f := by unfold f g; fun_prop
  have df (t : ℝ) (h : t ∈ Ioo (T-1) T) :
      -s.energy t ≤ deriv f t ∧ DifferentiableAt ℝ f t := by
    obtain ⟨v,d,l⟩ := growthRate s hp (by linarith [h.1] : 0 < t)
    have dg : HasDerivAt g (Real.exp ((T-1-t)/2)) t := by
      apply ((((((hasDerivAt_id' t).const_sub (T-1)).div_const 2).exp).const_sub 1).const_mul 2).congr_deriv
      ring
    have q := (dg.fun_mul d).fun_neg
    have p : 0 ≤ g t := by
      unfold g; linarith [Real.exp_le_one_iff.mpr (by linarith [h.1] : (T-1-t)/2 ≤ 0)]
    refine ⟨?_,q.differentiableAt⟩
    have j := mul_le_mul_of_nonneg_left l p
    unfold f
    rw [q.deriv]
    unfold g at *
    linarith
  have b := integral_le_sub_of_hasDeriv_right_of_le (by linarith : T-1 ≤ T)
    cf.continuousOn (g':=deriv f) (fun x hx => (df x hx).2.hasDerivAt.hasDerivWithinAt)
    (energyCont s).point_neg.integrableOn_Icc (fun x hx => (df x hx).1)
  rw [intervalIntegral.integral_neg] at b
  simp only [f,g,sub_self,zero_div,Real.exp_zero,
    show T-1-T = -1 by ring] at b
  unfold I; linarith

lemma endpoint (hp : 0 < P) (ht : 2 ≤ T) : s.energy T ≤ 13/10*I s T 1 := by
  have a := Real.add_one_le_exp ((1:ℝ)/32)
  have b := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/32+1) a 16
  rw [← Real.exp_natCast_mul,show ((16:ℕ):ℝ)*(1/32)=1/2 by norm_num] at b
  have q := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < (1/32+1)^16) b
  rw [one_div (Real.exp _),← Real.exp_neg,← neg_div] at q
  have r : Real.exp (-1/2) ≤ 8/13 := q.trans (by norm_num)
  linarith [endpointExact s hp ht,mul_le_mul_of_nonneg_right r (enn s hp T)]
end
end Ext
end

/-! ## Shorter windows and the logarithmic estimate -/
section
open KS KS.Solution Set MeasureTheory intervalIntegral
namespace Ext
noncomputable section
variable {P T τ : ℝ} (s : Solution P)

-- Section 6.2 decomposes I(τ) using a common arrival time T+6.
-- Choosing x itself at time T drops the nonpositive terminal term.
-- Use hops for the comparison and lossInt for the earlier deficit at
-- T−τ with d = 6+τ. The factor two in (6) cancels the half in lossInt,
-- giving the coefficient one in front of τ I′(τ) in (29).
lemma shortWindow (hp : 0 < P) (ht : 2 ≤ T-τ) (hτ : 1 ≤ τ) :
    I s T τ ≤ (6+τ)*s.energy (T-τ)+12002000000*(τ+1) := by
  let a := T-τ
  let d := 6+τ
  have ha : 0 ≤ a := by unfold a; linarith
  have hd : 0 < d := by unfold d; linarith
  let u := fun x => s.u (a,x)
  have cu : Continuous u := slice s.cu a
  have cn : Continuous (-u) := cu.neg
  have cl : Continuous (loss P d u) := (cside cu P d (-1)).add (cside cn P d 1)
  have h (x : ℝ) : s.height (a,x) ≤ s.height (T,x)+loss P d u x+6001000000*(τ+1) := by
    obtain ⟨w,j⟩ := hops s hp ⌈τ⌉₊ ht (le_refl (6:ℝ)) (by linarith) (Nat.le_ceil τ) x x
    rw [show action s T 6 x x = s.height (T,x) by simp [action]] at j
    have q : s.height (a,x) ≤ action s a d x w+loss P d u x := deficit s hp ha hd x w
    change action s a d x w ≤ _ at j
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ τ)]
  have ch := slice s.ch T
  have e := integral_mono_on hp.le ((slice s.ch a).intervalIntegrable (μ:=volume) 0 P)
    (((ch.point_add cl).point_add (continuous_const (y:=6001000000*(τ+1)))).intervalIntegrable _ _) (fun x _ => h x)
  rw [intervalIntegral.integral_add ((ch.point_add cl).intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_add (ch.intervalIntegrable _ _) (cl.intervalIntegrable _ _),
    intervalIntegral.integral_const,smul_eq_mul,sub_zero] at e
  have l := lossInt hp hd cu (s.pu a ha)
  have m : 2*(mean s.height P a - mean s.height P T) ≤ d*s.energy a+12002000000*(τ+1) := by
    unfold mean energy
    change 2*(_-_) ≤ d*((∫ x in (0:ℝ)..P, u x^2)/P)+_
    field_simp
    linarith only [e,l]
  have z := integral_add_adjacent_intervals ((energyCont s).intervalIntegrable (μ:=volume) 0 a)
    ((energyCont s).intervalIntegrable a T)
  rw [s.drift a ha,s.drift T (by linarith)] at z
  change I s T τ ≤ d*s.energy a+_
  change _ + I s T τ = _ at z
  linarith

-- Moving the lower limit backwards gives I′(τ) = e(T−τ). This is
-- exactly the energy on the right of (29), with coefficient 6+τ.
lemma derivI (T τ : ℝ) : HasDerivAt (I s T) (s.energy (T-τ)) τ := by
  have c : Continuous (fun x => s.energy (T-x)) := by fun_prop
  have h := integral_hasDerivAt_right (c.intervalIntegrable 0 τ)
    (c.stronglyMeasurableAtFilter _ _) c.continuousAt
  simp only [intervalIntegral.integral_comp_sub_left,sub_zero] at h
  exact h

-- §6.5. After division by (6+τ)² the two energy terms combine into
-- a quotient derivative. Integrating the remaining cost from 1 to P/2
-- is the sole source of logarithmic growth in the final bound.
/-- Integrate the differential inequality for I(τ)/(6+τ). The correction
uses log τ because (τ+1)/(6+τ)² ≤ 1/τ on the interval in question. -/
lemma scaleBound (hp : 6 ≤ P) (ht : P ≤ T) :
    I s T 1/7 ≤ I s T (P/2)/(6+P/2)+12002000000*Real.log (P/2) := by
  have pp : 0 < P := by linarith
  let M := fun τ => I s T τ/(6+τ)+12002000000*Real.log τ
  have dm (τ : ℝ) (h : τ ∈ Icc (1:ℝ) (P/2)) : ∃ v, HasDerivAt M v τ ∧ 0 ≤ v := by
    have pt : 0 < τ := by linarith [h.1]
    have pd : 0 < 6+τ := by positivity
    have e := shortWindow s pp (by linarith [h.2] : 2 ≤ T-τ) h.1
    refine ⟨_,((derivI s T τ).fun_div ((hasDerivAt_id' τ).const_add 6) pd.ne').fun_add
      ((Real.hasDerivAt_log pt.ne').const_mul 12002000000),?_⟩
    simp only [mul_one]
    have q : -12002000000*(τ+1) ≤ s.energy (T-τ)*(6+τ)-I s T τ := by linarith
    apply le_trans _ (add_le_add_left (div_le_div_of_nonneg_right q (sq_nonneg _)) _)
    field_simp; linarith
  have m : MonotoneOn M (Icc (1:ℝ) (P/2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 1 (P/2))
    · intro t h; obtain ⟨_,j,_⟩ := dm t h; exact j.continuousAt.continuousWithinAt
    · intro t h; obtain ⟨_,j,_⟩ := dm t (interior_subset h); exact j.differentiableAt.differentiableWithinAt
    intro t h; obtain ⟨_,j,l⟩ := dm t (interior_subset h)
    rw [j.deriv]; exact l
  have hp : 1 ≤ P/2 := by linarith
  have l := m (left_mem_Icc.mpr hp) (right_mem_Icc.mpr hp) hp
  simpa only [M,Real.log_one,mul_zero,add_zero,show (6:ℝ)+1=7 by norm_num] using l

-- Combine (27) at scale P/2, scaleBound down to scale 1 and (28)
-- at the observation time. Appendix A rounds the resulting constants.
theorem instantaneous (hp : 6 ≤ P) (ht : P ≤ T) :
    s.energy T ≤ 250000000000*(1+Real.log P) := by
  have pp : 0 < P := by linarith
  have w := halfWindow s hp ht
  have h : I s T (P/2)/(6+P/2) ≤ 27000000000 := by
    rw [div_le_iff₀ (by positivity)]
    unfold I; linarith
  have log_le := Real.log_le_log (by positivity : 0 < P/2) (by linarith : P/2 ≤ P)
  linarith [Real.log_nonneg (by linarith : 1 ≤ P), scaleBound s hp ht,
    endpoint s pp (by linarith : 2 ≤ T)]
end
end Ext
end
