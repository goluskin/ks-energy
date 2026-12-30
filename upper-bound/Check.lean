module
import KSParabola
-- Check that importing just the public module gives Theorem 1 in both
-- formulations, then report the axioms used by each proof.
open MeasureTheory intervalIntegral Filter
namespace KS
example {P : ℝ} (s : Solution P) (hp : 2 * Real.pi ≤ P) :
    (Filter.limsup (fun T : ℝ => (∫ t in (0:ℝ)..T, s.energy t) / T) atTop ≤ 240000) ∧
    ∀ T : ℝ, P ≤ T →
      (∫ t in T..T+P, s.energy t) / P ≤ 27000000000 ∧
      s.energy T ≤ 250000000000 * (1 + Real.log P) := theorem_one s hp

example {P : ℝ} (s : Height P) (hp : 2 * Real.pi ≤ P) :
    (Filter.limsup (fun T : ℝ => (∫ t in (0:ℝ)..T, s.energy t) / T) atTop ≤ 240000) ∧
    ∀ T : ℝ, P ≤ T →
      (∫ t in T..T+P, s.energy t) / P ≤ 27000000000 ∧
      s.energy T ≤ 250000000000 * (1 + Real.log P) := theorem_one_height s hp
end KS
#print axioms KS.theorem_one
#print axioms KS.theorem_one_height
