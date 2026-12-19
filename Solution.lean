module

public import Erdos116Log

/-!
# Proof of the statement in `Challenge.lean`
-/

public section

open MeasureTheory

namespace Erdos116Log

/-- Erdős Problem 116 (`variants.log`): there exists `c > 0` (proved with `c = 1 / 12800`) such
that for every `n ≥ 2` and every `z : Fin n → ℂ` with `∀ i, ‖z i‖ ≤ 1`,
`ENNReal.ofReal (c / Real.log n) ≤ volume {w : ℂ | ‖∏ i, (w - z i)‖ < 1}`. -/
theorem erdos_116_log :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ 1) →
      ENNReal.ofReal (c / Real.log n) ≤ volume {w : ℂ | ‖∏ i, (w - z i)‖ < 1} :=
  erdos_116_log_proof

end Erdos116Log
