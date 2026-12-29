module

public import KSParabola.Barrier

@[expose] public section

/-!
# Coordinates centered at a terminal point (§§2, 4 and 6.3)

Given a solution and a point (T,y), frame produces a Film with height
zero at (2,0). Its height is the paper's g, with local time translated
from [−2,0] to [0,2]. The slope p is chosen by the application.
For a spatial minimum it is zero. In (30) it is the slope selected by
a minimizer of the Hopf–Lax action.
-/

/-! ## Moving frames -/
section
open KS KS.Solution Set MeasureTheory intervalIntegral
namespace Ext
noncomputable section

lemma movingDeriv {f u : ℝ × ℝ → ℝ} (cu : Continuous u)
    (hx : ∀ t, 0 ≤ t → ∀ x, HasDerivAt (fun z => f (t,z)) (u (t,x)) x)
    {t T y p x F : ℝ} (ht : 0 < T-2+t)
    (df : HasDerivAt (fun z => f (z,y+p*(t-2)+x)) F (T-2+t)) :
    HasDerivAt (fun z => f (T-2+z,y+p*(z-2)+x)) (F+p*u (T-2+t,y+p*(t-2)+x)) t := by
  have h := (along cu hx ht df p).comp t ((hasDerivAt_id' t).const_add (T-2))
  rw [mul_one] at h
  convert h using 1
  ext w; simp only [Function.comp_apply]; ring_nf

lemma shift {f : ℝ → ℝ} {x y a : ℝ} (h : HasDerivAt f a (y+x)) :
    HasDerivAt (fun z => f (y+z)) a x :=
  (h.comp x ((hasDerivAt_id' x).const_add y)).congr_deriv (mul_one _)

variable {P T : ℝ} (s : Solution P)
-- The original coordinates are (T−2+t, y+p(t−2)+x). Subtracting p x
-- changes the slope to u−p. The correction −p²(t−2)/2 then restores (1).
-- With T = 2 and p = 0 this is just a spatial translation and a constant
-- height shift, valid for the entire record argument.
def frame (ht : 2 ≤ T) (y p : ℝ) : Film where
  h z := s.height (T-2+z.1,y+p*(z.1-2)+z.2)-s.height (T,y)-p*z.2-p^2*(z.1-2)/2
  u z := s.u (T-2+z.1,y+p*(z.1-2)+z.2)-p
  b z := s.b (T-2+z.1,y+p*(z.1-2)+z.2)
  c z := s.c (T-2+z.1,y+p*(z.1-2)+z.2)
  d z := s.d (T-2+z.1,y+p*(z.1-2)+z.2)
  e z := s.e (T-2+z.1,y+p*(z.1-2)+z.2)
  ch := by fun_prop
  cu := by have := s.cu; fun_prop
  cb := by have := s.cb; fun_prop
  cc := by have := s.cc; fun_prop
  cd := by have := s.cd; fun_prop
  ce := by have := s.ce; fun_prop
  hx t _ x := by
    apply ((((shift (s.hx (T-2+t) (y+p*(t-2)+x))).sub_const (s.height (T,y))).fun_sub ((hasDerivAt_id' x).const_mul p)).sub_const (p^2*(t-2)/2)).congr_deriv
    ring
  ux t h x := (shift (s.du (T-2+t) (by linarith) (y+p*(t-2)+x))).sub_const p
  bx t h x := shift (s.db (T-2+t) (by linarith) (y+p*(t-2)+x))
  cx t h x := shift (s.dc (T-2+t) (by linarith) (y+p*(t-2)+x))
  dx t h x := shift (s.dd (T-2+t) (by linarith) (y+p*(t-2)+x))
  ht t h x := by
    have a : 0 < T-2+t := by linarith
    have d := movingDeriv s.cu (fun t _ => s.hx t) a (s.ht a (y+p*(t-2)+x))
    apply (((d.sub_const (s.height (T,y))).sub_const (p*x)).fun_sub ((((hasDerivAt_id' t).sub_const 2).const_mul (p^2)).div_const 2)).congr_deriv
    unfold Solution.F; ring
  ut t h x := by
    have a : 0 < T-2+t := by linarith
    have d := movingDeriv s.cb s.du a (s.pde _ a (y+p*(t-2)+x))
    apply (d.sub_const p).congr_deriv
    ring

-- Adding p x back to g recovers a periodic function of x. This is
-- the growth information used at the ends of large intervals.
lemma frameTilt (ht : 2 ≤ T) (y p : ℝ) : (frame s ht y p).Tilt P p where
  ph t h x := by
    have q := (s.ph (T-2+t) (by linarith)).const_add (y+p*(t-2)) x
    dsimp only at q
    dsimp only [frame]
    rw [q]
    ring
  pu t h x := congrArg (fun v => v - p) ((s.pu (T-2+t) (by linarith)).const_add (y+p*(t-2)) x)
  pb t h := (s.pb (T-2+t) (by linarith)).const_add (y+p*(t-2))
  pc t h := (s.pc (T-2+t) (by linarith)).const_add (y+p*(t-2))
  pd t h := (s.pd (T-2+t) (by linarith)).const_add (y+p*(t-2))
end
end Ext
end
