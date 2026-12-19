module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Erdős Problem 116 (`variants.log`): logarithmic area lower bound for polynomial lemniscates

For every integer `n ≥ 2` and every collection of `n` complex numbers `z_1, …, z_n` in the closed
unit disk (`‖z i‖ ≤ 1`), the lemniscate `{w : ℂ | ‖∏ i, (w - z i)‖ < 1}` has Lebesgue area at least
`c / Real.log n` for a universal constant `c > 0`.

The statement is `Erdos116.erdos_116.variants.log` of google-deepmind/formal-conjectures, stated
here directly over Mathlib.
-/

@[expose] public section

open MeasureTheory

namespace Erdos116Log

/--
Krishnapur, Lundberg, and Ramachandran [KLR25] proved that there exists a universal constant
`c > 0` such that for every `n ≥ 2` and every `z : Fin n → ℂ` with `∀ i, ‖z i‖ ≤ 1`,
`ENNReal.ofReal (c / Real.log n) ≤ volume {w : ℂ | ‖∏ i, (w - z i)‖ < 1}`.

[KLR25] Krishnapur, M., Lundberg, E., and Ramachandran, K., _On the area of polynomial lemniscates_,
arXiv:2503.18270 (2025).
-/
theorem erdos_116_log :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ 1) →
      ENNReal.ofReal (c / Real.log n) ≤ volume {w : ℂ | ‖∏ i, (w - z i)‖ < 1} := by
  sorry

end Erdos116Log
