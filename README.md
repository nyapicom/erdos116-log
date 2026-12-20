# Logarithmic area lower bound for polynomial lemniscates (Erdős Problem 116)

[![CI](https://github.com/nyapicom/erdos116-log/actions/workflows/ci.yml/badge.svg)](https://github.com/nyapicom/erdos116-log/actions/workflows/ci.yml)

A Lean 4 + Mathlib proof of the logarithmic area lower bound for polynomial lemniscates (Erdős
Problem 116, `variants.log`): there exists a universal constant `c > 0` such that for every integer
`n ≥ 2` and every `z : Fin n → ℂ` with `‖z i‖ ≤ 1` for all `i`, the lemniscate
`{w : ℂ | ‖∏ i, (w - z i)‖ < 1}` has Lebesgue area at least `c / Real.log n`.

| Lean | Statement | Source |
|---|---|---|
| `Erdos116Log.erdos_116_log` | `∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ 1) → ENNReal.ofReal (c / Real.log n) ≤ volume {w : ℂ \| ‖∏ i, (w - z i)‖ < 1}` | Krishnapur, Lundberg, and Ramachandran (2025) |

The statement is `Erdos116.erdos_116.variants.log` in
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/116.lean),
restated directly over Mathlib in `Challenge.lean`.

## Files

- `Challenge.lean`: the advertised statement `Erdos116Log.erdos_116_log`, with `sorry`.
- `Solution.lean`: proves `Erdos116Log.erdos_116_log` from `Erdos116Log`.
- `Erdos116Log.lean`: top-level module importing `Erdos116Log.ComplexAnalysis` and `Erdos116Log.Proof`.
- `Erdos116Log/ComplexAnalysis.lean`: five reusable complex-analysis and 2D potential-estimate
  lemmas (`radial_push_outer`, `exists_holomorphic_log_on_ball`, `holomorphic_factorization_on_ball`,
  `norm_deriv_le_of_im_osc`, `radial_rearrangement_inv_norm`), in namespace
  `Erdos116Log.ComplexAnalysis`.
- `Erdos116Log/Proof.lean`: the full proof (`erdos_116_log_proof`) in four sections: zero-pushing
  to the unit circle, holomorphic logarithm and unit-circle `Re f` zero count, factorization and
  Argument Principle bounds, and the Nazarov–Polterovich–Sodin area induction.
- `comparator.json`: the declarations that `lake comparator` checks between `Challenge` and
  `Solution`.
- `formalization.yaml`: provenance, sources, automation, and fidelity notes.

## Proof outline

We prove the theorem with the explicit witness `c = 1 / 12800` for all `n ≥ 2`, combining a
streamlined version of Krishnapur–Lundberg–Ramachandran [KLR25] (arXiv:2503.18270) with a
self-contained adaptation of Nazarov–Polterovich–Sodin [NPS05] (arXiv:math/0402412, §2).

1. **Zero-pushing to the unit circle (`blaschke_push_inner`, `zero_push_to_circle`, `radial_push_outer`).**
   Fix `ε = 1 / 2` and `L = 5` (setting `m = 5 * n`).
   - Each outer zero `a` (`1 / 2 < ‖a‖ ≤ 1`) is pushed radially to `a / ‖a‖` on `sphere 0 1`
     (`radial_push_outer`), which does not decrease `‖w - ·‖` for `‖w‖ < 1 / 2`.
   - Each inner zero `a` (`‖a‖ ≤ 1 / 2`) is replaced by 5 Blaschke-rotated 5th roots of unity
     `ξ k = (ω ^ k + a) / (1 + conj a * ω ^ k)` on `sphere 0 1` (`blaschke_push_inner`). For
     `‖w‖ < 1 / 2`, the Blaschke factor `b = (w - a) / (1 - conj a * w)` satisfies `‖b‖ ≤ 4 / 5`,
     and `(4 / 5) ^ 5 = 1024 / 3125` yields `‖w - a‖ ^ 5 ≤ ∏ k, ‖w - ξ k‖`.
   This yields `ξ : Fin (5 * n) → ℂ` on `sphere 0 1` with
   `‖∏ i, (w - z i)‖ ^ 5 ≤ ‖∏ j, (w - ξ j)‖` on `‖w‖ < 1 / 2`.
2. **Holomorphic logarithm and `argOsc` bound (`circle_poly_holomorphic_log`, `circle_poly_re_zero_count`, `exists_smooth_arg_on_circle`, `argOsc_le_of_re_zeros`).**
   - On `ball 0 1`, `F w = - ∑ j, Complex.log (1 - w * conj (ξ j))` is holomorphic with
     `F 0 = 0` and `(F w).re > 0 ↔ ‖∏ j, (w - ξ j)‖ < 1`. Since `F` is nonconstant, choosing
     `r ∈ (1 / 4, 1 / 2)` avoiding the finitely many zero radii of `F` in `closedBall 0 (1 / 2)`
     gives `f z = F (r * z)` holomorphic on `ball 0 r⁻¹`, `f 0 = 0`, and nonvanishing on
     `sphere 0 1`.
   - Any zero `z ∈ sphere 0 1` of `(f z).re` is a root of the nonzero polynomial
     `P(X) = (∏ j, (r * X - ξ j)) * (∏ j, (r - conj (ξ j) * X)) - X ^ m` of degree `≤ 2 * m`,
     so `(f ·).re` has at most `2 * m` zeros on `sphere 0 1`.
   - Constructing a smooth global argument lift `φ` along `θ ↦ r * exp (i θ)` yields
     `argOsc f 1 ≤ π * (Z.card + 1) ≤ π * (2 * m + 1) ≤ 2 * π * 2 ^ k` where
     `k = Nat.log 2 m + 1`.
3. **Factorization, Argument Principle, and Cauchy gradient bound (`holomorphic_factorization_on_ball`, `argChange_and_im_osc_of_factorization`, `norm_deriv_le_of_im_osc`).**
   - Every `f` holomorphic on `ball 0 R` (`1 < R`) and nonvanishing on `sphere 0 1` factors on a
     disk `ball 0 R'` (`1 < R' < R`) as `f z = Complex.exp (g z) * (s.map (fun ζ => z - ζ)).prod`
     for a multiset `s` of zeros in `ball 0 1` and `g` holomorphic on `ball 0 R'`.
   - Integrating `Im (f' / f)` gives `argChange f 1 0 (2π) = 2π * s.card ≤ argOsc f 1`, boundary
     oscillation `(g z₂).im - (g z₁).im ≤ argOsc f 1` on `sphere 0 1`, and pointwise
     `‖f' z / f z‖ ≤ ‖g' z‖ + (s.map (fun ζ => ‖z - ζ‖⁻¹)).sum` on `ball 0 1`.
   - Applying the maximum modulus principle to `exp (±I * (g - c * I))` and Cauchy's integral
     formula on `closedBall z δ` gives `‖deriv g z‖ ≤ M / δ` on `ball 0 (1 - δ)`.
4. **NPS05 area induction (`circle_pos_logDeriv_lower_bound`, `radial_rearrangement_inv_norm`, `nps_annulus_lower_bound`, `nps_osc_area_bound`, `erdos_116_log_proof`).**
   - Using the continuous weight `ρ(t) = max (Real.cos t) 0` and 1D FTC on `Ψ(y) = ∫ t in 0..y, ρ t`,
     every zero-free circle of radius `r` with `2π * K ≤ argOsc f r` satisfies
     `2 * K ≤ ∫_{(-π, π) ∩ {Re f > 0}} r ‖f' / f‖ dθ`.
   - Integrating in polar coordinates over the annulus `E = {1 - 2δ < ‖z‖ < 1 - δ, (f z).re > 0}`,
     bounding `‖g'‖` by `(2π * 2 ^ k) / δ`, `s.card` by `2 ^ k`, and each `∫_E ‖z - ζ‖⁻¹` by
     `2 √(π · Area(E))` (`radial_rearrangement_inv_norm`), forces `Area(E) ≥ (1 / 25) * δ ^ 2`
     whenever every zero-free circle in the annulus has `argOsc f r ≥ 2π * 2 ^ (k - 1)`.
   - Induction on `k ≥ 1` (`nps_osc_area_bound`) gives
     `Area({z ∈ ball 0 1 | (f z).re > 0}) ≥ 1 / (100 * k)`.
   - Scaling `{w | ‖w‖ < 1 ∧ 0 < (f w).re}` by `r ∈ (1 / 4, 1 / 2)` into
     `{w | ‖∏ i, (w - z i)‖ < 1}` and using `k = Nat.log 2 (5 * n) + 1 ≤ 8 * Real.log n` and
     `r ^ 2 ≥ 1 / 16` gives area at least `(1 / 16) * (1 / (800 * Real.log n)) = (1 / 12800) / Real.log n`.

## Contributions and provenance

- **nyapicom** (human; author and maintainer) designed and directs Aquifer, the tool the agents
  used (a store of Lean-verified results for AI provers, with search, elaboration feedback, and an
  axiom audit), and designed and directed the working method under which this proof was produced:
  the rule for choosing the target statement, the plan / check / subagent loop, paper-reading and
  packaging subagents, and the verification and review steps before submission. nyapicom decided to
  submit this result. nyapicom did not plan the proof or write the Lean code.
- **Gemini 4 Neon** (Google), as an agent in Antigravity CLI using Aquifer, chose the target by
  that rule, planned the streamlined KLR25 + NPS05 proof skeleton, coordinated the subagents, ran
  final `verify L1`, and supervised repository packaging.
- **Gemini Flash** (Google), as subagents in Antigravity CLI, read KLR25 and NPS05, wrote the
  Lean proofs of Sections 1–4, extracted the five reusable lemmas into Aquifer's memo library
  (`Erdos116Log/ComplexAnalysis.lean`), packaged this repository, and performed the pre-submission
  review (auditing `Challenge.lean`, `README.md`, `formalization.yaml`, and module docstrings
  against the Lean proof).

See `formalization.yaml` for details. No human has reviewed the proof mathematically; Lean's
kernel checks it, and Comparator checks that the solution proves exactly the statement of
`Challenge.lean` with the standard axioms only.

## Building

```text
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh   # Linux with bubblewrap
```

Lean `v4.36.0`, Mathlib `v4.36.0`. The layout and checks come from
[PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate). Submission form:
https://submit.palomar-registry.org/

## License

Apache-2.0 (see `LICENSE`).
