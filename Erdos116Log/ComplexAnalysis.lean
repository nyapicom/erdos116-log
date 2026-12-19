module

import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Separation.Connected

/-! Memo entries on complex analysis: radial root-pushing, holomorphic logarithms on open balls,
factorization of holomorphic functions with finitely many zeros inside the unit disk, Cauchy
derivative bounds from imaginary-part oscillation, and 2D radial rearrangement for `‖z - ζ‖⁻¹`. -/

public section

open MeasureTheory Set Filter Topology
open scoped MeasureTheory

namespace Erdos116Log.ComplexAnalysis

/-- Pushing a nonzero complex number `a` with `‖a‖ ≤ 1` radially to `a / ‖a‖` on the unit
circle gives a unit-norm point and does not decrease `‖w - ·‖` for any `w` satisfying
`2 * ‖w‖ ≤ 1 + ‖a‖` (in particular for `‖w‖ ≤ 1 / 2`). Use when moving zeros of a complex
polynomial radially outward to the unit circle. -/
lemma radial_push_outer {a w : ℂ} (ha0 : a ≠ 0) (ha1 : ‖a‖ ≤ 1)
    (hw : 2 * ‖w‖ ≤ 1 + ‖a‖) :
    ‖a / (‖a‖ : ℂ)‖ = 1 ∧ ‖w - a‖ ≤ ‖w - a / (‖a‖ : ℂ)‖ := by
  have ha_pos : (0 : ℝ) < ‖a‖ := norm_pos_iff.mpr ha0
  have ha_ne : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_pos.ne'
  set u : ℂ := a / (‖a‖ : ℂ)
  have hu : ‖u‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ha_pos.le, div_self ha_pos.ne']
  refine ⟨hu, ?_⟩
  have ha_eq : a = (‖a‖ : ℂ) * u := (mul_div_cancel₀ a ha_ne).symm
  have hre : (w * starRingEnd ℂ a).re = ‖a‖ * (w * starRingEnd ℂ u).re := by
    conv_lhs => rw [ha_eq, map_mul, Complex.conj_ofReal]
    have hmul : w * ((‖a‖ : ℂ) * starRingEnd ℂ u) = (‖a‖ : ℂ) * (w * starRingEnd ℂ u) := by ring
    rw [hmul, Complex.re_ofReal_mul]
  have hdiff : ‖w - u‖ ^ 2 - ‖w - a‖ ^ 2 =
      (1 - ‖a‖) * (1 + ‖a‖ - 2 * (w * starRingEnd ℂ u).re) := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub, Complex.normSq_sub,
      ← Complex.sq_norm, ← Complex.sq_norm, ← Complex.sq_norm, hu, hre]
    ring
  have hre_bound : (w * starRingEnd ℂ u).re ≤ ‖w‖ := by
    calc (w * starRingEnd ℂ u).re
        ≤ ‖w * starRingEnd ℂ u‖ := Complex.re_le_norm _
      _ = ‖w‖ * ‖u‖ := by rw [norm_mul, Complex.norm_conj]
      _ = ‖w‖ := by rw [hu, mul_one]
  have hsq : ‖w - a‖ ^ 2 ≤ ‖w - u‖ ^ 2 := by
    have h1 : 0 ≤ 1 - ‖a‖ := sub_nonneg.mpr ha1
    have h2 : 0 ≤ 1 + ‖a‖ - 2 * (w * starRingEnd ℂ u).re := by linarith
    linarith [mul_nonneg h1 h2]
  exact le_of_sq_le_sq hsq (norm_nonneg _)

/-- Every nonvanishing holomorphic function `h` on an open disk `Metric.ball c R` (`0 < R`)
admits a holomorphic logarithm `g` on `Metric.ball c R` with `Complex.exp (g z) = h z`. Use to
take global holomorphic branches of `log h` on any simply connected open disk. -/
lemma exists_holomorphic_log_on_ball {c : ℂ} {R : ℝ} (hR : 0 < R) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball c R))
    (hhnz : ∀ z ∈ Metric.ball c R, h z ≠ 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (Metric.ball c R) ∧
      ∀ z ∈ Metric.ball c R, Complex.exp (g z) = h z := by
  have hsc : IsSimplyConnected (Metric.ball c R) := by
    have : ContractibleSpace (Metric.ball c R) :=
      (convex_ball c R).contractibleSpace (Metric.nonempty_ball.mpr hR)
    exact SimplyConnectedSpace.ofContractible _
  have h0nmem : (0 : ℂ) ∉ h '' Metric.ball c R := by
    rintro ⟨z, hz, hz0⟩
    exact hhnz z hz hz0
  obtain ⟨g, hg_cont, hg_exp⟩ :=
    Complex.exists_continuousOn_eqOn_exp_comp hsc Metric.isOpen_ball hh.continuousOn h0nmem
  refine ⟨g, ?_, fun z hz => hg_exp hz⟩
  intro z₀ hz₀
  have hball_nhds : Metric.ball c R ∈ nhds z₀ := Metric.isOpen_ball.mem_nhds hz₀
  have hg_at : ContinuousAt g z₀ := hg_cont.continuousAt hball_nhds
  have him_cont : ContinuousAt (fun z => (g z - g z₀).im) z₀ :=
    Complex.continuous_im.continuousAt.comp (hg_at.sub continuousAt_const)
  have him_ev : ∀ᶠ z in nhds z₀, |(g z - g z₀).im| < Real.pi :=
    him_cont.abs.eventually_lt continuousAt_const (by simp [Real.pi_pos])
  have hev_eq : ∀ᶠ z in nhds z₀, g z = g z₀ + Complex.log (h z / h z₀) := by
    filter_upwards [hball_nhds, him_ev] with z hz hlt
    have hgz : Complex.exp (g z) = h z := hg_exp hz
    have hgz₀ : Complex.exp (g z₀) = h z₀ := hg_exp hz₀
    have hexp : Complex.exp (g z - g z₀) = h z / h z₀ := by
      rw [Complex.exp_sub, hgz, hgz₀]
    have hlog : Complex.log (h z / h z₀) = g z - g z₀ := by
      rw [← hexp]
      exact Complex.log_exp (abs_lt.mp hlt).1 (abs_lt.mp hlt).2.le
    rw [hlog]
    ring
  have hdiff_rhs : DifferentiableAt ℂ (fun z => g z₀ + Complex.log (h z / h z₀)) z₀ := by
    have hh_at : DifferentiableAt ℂ h z₀ := hh.differentiableAt hball_nhds
    have hdiv : DifferentiableAt ℂ (fun z => h z / h z₀) z₀ := hh_at.div_const (h z₀)
    have hslit : h z₀ / h z₀ ∈ Complex.slitPlane := by
      rw [div_self (hhnz z₀ hz₀)]
      exact Complex.one_mem_slitPlane
    exact (hdiv.clog hslit).const_add (g z₀)
  exact (hdiff_rhs.congr_of_eventuallyEq hev_eq).differentiableWithinAt

/-- Factorization of a holomorphic function `f` on `Metric.ball 0 R` (`1 < R`) that is nonvanishing
on `Metric.sphere 0 1`: on a slightly larger disk `Metric.ball 0 R'` (`1 < R' < R`), `f` factors
as `Complex.exp (g z) * (s.map (fun ζ => z - ζ)).prod` where `s : Multiset ℂ` collects the zeros
of `f` inside `Metric.ball 0 1` with multiplicity and `g` is holomorphic on `Metric.ball 0 R'`. Use
to separate the zeros of a holomorphic function inside the unit disk from a nonvanishing factor. -/
lemma holomorphic_factorization_on_ball {R : ℝ} (hR : 1 < R) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R))
    (hfnz : ∀ z ∈ Metric.sphere (0 : ℂ) 1, f z ≠ 0) :
    ∃ R' ∈ Set.Ioo 1 R, ∃ s : Multiset ℂ, ∃ g : ℂ → ℂ,
      (∀ ζ ∈ s, ‖ζ‖ < 1) ∧
      DifferentiableOn ℂ g (Metric.ball 0 R') ∧
      ∀ z ∈ Metric.ball (0 : ℂ) R', f z = Complex.exp (g z) * (s.map (fun ζ => z - ζ)).prod := by
  let U : Set ℂ := {z ∈ Metric.ball (0 : ℂ) R | f z ≠ 0}
  have hU_open : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro z ⟨hz_ball, hfz⟩
    have hcont : ContinuousAt f z := hf.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hz_ball)
    exact Filter.inter_mem (Metric.isOpen_ball.mem_nhds hz_ball) (hcont.eventually_ne hfz)
  have hsp_sub : Metric.sphere (0 : ℂ) 1 ⊆ U := by
    intro z hz
    refine ⟨?_, hfnz z hz⟩
    rw [Metric.mem_sphere, dist_zero_right] at hz
    rw [Metric.mem_ball, dist_zero_right, hz]
    exact hR
  obtain ⟨δ, hδ_pos, hthick⟩ :=
    (isCompact_sphere (0 : ℂ) 1).exists_thickening_subset_open hU_open hsp_sub
  let ε : ℝ := min (δ / 2) ((R - 1) / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hδ_pos) (half_pos (sub_pos.mpr hR))
  have hε_lt_δ : ε < δ := (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  have hε_lt_R : 1 + ε < R := by
    have h1 : ε ≤ (R - 1) / 2 := min_le_right _ _
    linarith
  let R' : ℝ := 1 + ε
  have hR'_mem : R' ∈ Set.Ioo 1 R := ⟨by linarith, hε_lt_R⟩
  have hzero_lt : ∀ z ∈ Metric.ball (0 : ℂ) R', f z = 0 → ‖z‖ < 1 := by
    intro z hz hfz
    by_contra hge
    have h1le : 1 ≤ ‖z‖ := le_of_not_gt hge
    have hz_pos : 0 < ‖z‖ := by linarith
    let w : ℂ := z / (‖z‖ : ℂ)
    have hw_norm : ‖w‖ = 1 := by
      dsimp [w]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hz_pos.le, div_self hz_pos.ne']
    have hw_sp : w ∈ Metric.sphere (0 : ℂ) 1 := by
      rw [Metric.mem_sphere, dist_zero_right]
      exact hw_norm
    have hzw_dist : dist z w < δ := by
      rw [dist_eq_norm]
      have hsub : z - w = (((‖z‖ - 1) / ‖z‖ : ℝ) : ℂ) * z := by
        dsimp [w]
        have hnz : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz_pos.ne'
        push_cast
        field_simp
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr h1le) hz_pos.le),
        div_mul_cancel₀ _ hz_pos.ne']
      rw [Metric.mem_ball, dist_zero_right] at hz
      have hlt : ‖z‖ - 1 < ε := by linarith
      exact hlt.trans hε_lt_δ
    have hz_thick : z ∈ Metric.thickening δ (Metric.sphere (0 : ℂ) 1) :=
      Metric.mem_thickening_iff.mpr ⟨w, hw_sp, hzw_dist⟩
    exact (hthick hz_thick).2 hfz
  let Z : Set ℂ := {ζ ∈ Metric.ball (0 : ℂ) R' | f ζ = 0}
  have hZ_sub : Z ⊆ Metric.closedBall (0 : ℂ) 1 := fun ζ hζ => by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hzero_lt ζ hζ.1 hζ.2).le
  have hanalytic : AnalyticOnNhd ℂ f (Metric.ball 0 R) :=
    hf.analyticOnNhd Metric.isOpen_ball
  have h1_ball : (1 : ℂ) ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right, norm_one]
    exact hR
  have hf1_ne : f 1 ≠ 0 := hfnz 1 (by simp)
  have hZ_fin : Z.Finite := by
    by_contra hZ_inf
    obtain ⟨z₀, hz₀_cb, hz₀_acc⟩ :=
      Set.Infinite.exists_accPt_of_subset_isCompact hZ_inf (isCompact_closedBall 0 1) hZ_sub
    have hz₀_ball : z₀ ∈ Metric.ball (0 : ℂ) R := by
      rw [Metric.mem_closedBall, dist_zero_right] at hz₀_cb
      rw [Metric.mem_ball, dist_zero_right]
      linarith
    have hfreq : ∃ᶠ z in nhdsWithin z₀ {z₀}ᶜ, f z = 0 :=
      (accPt_iff_frequently_nhdsNE.mp hz₀_acc).mono fun _ hz => hz.2
    have heq0 := AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero
      hanalytic Metric.isPreconnected_ball hz₀_ball hfreq
    exact hf1_ne (heq0 h1_ball)
  let Z_fin : Finset ℂ := hZ_fin.toFinset
  have hZ_fin_iff : ∀ ζ : ℂ, ζ ∈ Z_fin ↔ ζ ∈ Metric.ball (0 : ℂ) R' ∧ f ζ = 0 := by
    intro ζ
    simp [Z_fin, Z]
  have horder : ∀ ζ : ↥Z_fin, ∃ (m : ℕ) (q : ℂ → ℂ),
      AnalyticAt ℂ q ζ.1 ∧ q ζ.1 ≠ 0 ∧ ∀ᶠ z in nhds ζ.1, f z = (z - ζ.1) ^ m * q z := by
    intro ζ
    have hζ_mem := (hZ_fin_iff ζ.1).mp ζ.2
    have hζ_ball : ζ.1 ∈ Metric.ball (0 : ℂ) R := by
      rw [Metric.mem_ball, dist_zero_right] at hζ_mem ⊢
      linarith [hζ_mem.1]
    have hfan : AnalyticAt ℂ f ζ.1 := hanalytic ζ.1 hζ_ball
    have hnot0 : ¬ ∀ᶠ z in nhds ζ.1, f z = 0 := by
      intro hev0
      have hfreq : ∃ᶠ z in nhdsWithin ζ.1 {ζ.1}ᶜ, f z = 0 :=
        (hev0.filter_mono nhdsWithin_le_nhds).frequently
      have heq0 := AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero
        hanalytic Metric.isPreconnected_ball hζ_ball hfreq
      exact hf1_ne (heq0 h1_ball)
    simpa [smul_eq_mul] using
      (AnalyticAt.exists_eventuallyEq_pow_smul_ne_zero_iff hfan).mpr hnot0
  choose m q hq_an hq_nz hq_eq using horder
  let s : Multiset ℂ := ∑ ζ ∈ Z_fin.attach, Multiset.replicate (m ζ) (ζ : ℂ)
  have hs_norm : ∀ ζ ∈ s, ‖ζ‖ < 1 := by
    intro ζ hζ
    dsimp only [s] at hζ
    have hmem : ∃ η ∈ Z_fin.attach, ζ ∈ Multiset.replicate (m η) (η : ℂ) := by
      clear hq_an hq_nz hq_eq
      generalize hT : Z_fin.attach = T at hζ
      clear hT
      induction T using Finset.induction_on with
      | empty => simp at hζ
      | insert a t ha ih =>
        rw [Finset.sum_insert ha, Multiset.mem_add] at hζ
        rcases hζ with hζ | hζ
        · exact ⟨a, Finset.mem_insert_self a t, hζ⟩
        · obtain ⟨η, hη, hη'⟩ := ih hζ
          exact ⟨η, Finset.mem_insert_of_mem hη, hη'⟩
    obtain ⟨η, _, hη⟩ := hmem
    rw [Multiset.mem_replicate] at hη
    rw [hη.2]
    have hη_mem := (hZ_fin_iff η.1).mp η.2
    exact hzero_lt η.1 hη_mem.1 hη_mem.2
  let P : ℂ → ℂ := fun z => (s.map (fun ζ => z - ζ)).prod
  have hP_eq : ∀ z : ℂ, P z = ∏ ζ ∈ Z_fin.attach, (z - (ζ : ℂ)) ^ m ζ := by
    intro z
    dsimp [P, s]
    induction Z_fin.attach using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Multiset.map_add, Multiset.prod_add,
        Multiset.map_replicate, Multiset.prod_replicate, Finset.prod_insert ha, ih]
  have hP_an : ∀ z : ℂ, AnalyticAt ℂ P z := by
    have hP_fun : P = fun z => ∏ ζ ∈ Z_fin.attach, (z - (ζ : ℂ)) ^ m ζ := funext hP_eq
    rw [hP_fun]
    intro z
    convert Finset.analyticAt_prod Z_fin.attach fun ζ _ =>
      show AnalyticAt ℂ (fun w => (w - (ζ : ℂ)) ^ m ζ) z from
        (analyticAt_id.sub analyticAt_const).pow (m ζ) using 1
    funext w
    simp
  have hlocal_u : ∀ z₀ ∈ Metric.ball (0 : ℂ) R', ∃ u : ℂ → ℂ,
      AnalyticAt ℂ u z₀ ∧ u z₀ ≠ 0 ∧ ∀ᶠ z in nhds z₀, f z = u z * P z := by
    intro z₀ hz₀
    have hz₀_R : z₀ ∈ Metric.ball (0 : ℂ) R := by
      rw [Metric.mem_ball, dist_zero_right] at hz₀ ⊢
      linarith
    by_cases hz₀_Z : z₀ ∈ Z_fin
    · let z₀' : ↥Z_fin := ⟨z₀, hz₀_Z⟩
      let P' : ℂ → ℂ := fun z => ∏ ζ ∈ Z_fin.attach.erase z₀', (z - (ζ : ℂ)) ^ m ζ
      have hP'_an : AnalyticAt ℂ P' z₀ := by
        convert Finset.analyticAt_prod (Z_fin.attach.erase z₀') fun ζ _ =>
          show AnalyticAt ℂ (fun w => (w - (ζ : ℂ)) ^ m ζ) z₀ from
            (analyticAt_id.sub analyticAt_const).pow (m ζ) using 1
        funext w
        dsimp [P']
        simp
      have hP'_nz : P' z₀ ≠ 0 := by
        dsimp [P']
        refine Finset.prod_ne_zero_iff.mpr fun ζ hζ => ?_
        have hne : ζ ≠ z₀' := Finset.ne_of_mem_erase hζ
        have hne_val : (ζ : ℂ) ≠ z₀ := fun h => hne (Subtype.ext h)
        exact pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm hne_val))
      have hP_factor : ∀ z : ℂ, P z = (z - z₀) ^ m z₀' * P' z := by
        intro z
        rw [hP_eq z]
        exact (Finset.mul_prod_erase Z_fin.attach (fun ζ => (z - (ζ : ℂ)) ^ m ζ)
          (Finset.mem_attach Z_fin z₀')).symm
      let u : ℂ → ℂ := fun z => q z₀' z / P' z
      refine ⟨u, (hq_an z₀').div hP'_an hP'_nz, div_ne_zero (hq_nz z₀') hP'_nz, ?_⟩
      filter_upwards [hq_eq z₀', hP'_an.continuousAt.eventually_ne hP'_nz] with z hfz hP'z
      rw [hfz, hP_factor z]
      dsimp [u, z₀']
      field_simp
    · have hf_nz : f z₀ ≠ 0 := fun h => hz₀_Z ((hZ_fin_iff z₀).mpr ⟨hz₀, h⟩)
      have hP_nz : P z₀ ≠ 0 := by
        rw [hP_eq z₀, Finset.prod_ne_zero_iff]
        intro ζ _
        have hne : z₀ ≠ (ζ : ℂ) := fun h => hz₀_Z (h ▸ ζ.2)
        exact pow_ne_zero _ (sub_ne_zero.mpr hne)
      let u : ℂ → ℂ := fun z => f z / P z
      refine ⟨u, (hanalytic z₀ hz₀_R).div (hP_an z₀) hP_nz, div_ne_zero hf_nz hP_nz, ?_⟩
      filter_upwards [(hP_an z₀).continuousAt.eventually_ne hP_nz] with z hPz
      dsimp [u]
      rw [div_mul_cancel₀ _ hPz]
  let h : ℂ → ℂ := fun z => Filter.limUnder (nhdsWithin z {z}ᶜ) (fun w => f w / P w)
  have hh_props : DifferentiableOn ℂ h (Metric.ball 0 R') ∧
      (∀ z ∈ Metric.ball (0 : ℂ) R', h z ≠ 0) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) R', f z = h z * P z) := by
    have hlocal : ∀ z₀ ∈ Metric.ball (0 : ℂ) R',
        (∃ u : ℂ → ℂ, AnalyticAt ℂ u z₀ ∧ u z₀ ≠ 0 ∧ f z₀ = u z₀ * P z₀ ∧
          ∀ᶠ z in nhds z₀, h z = u z) := by
      intro z₀ hz₀
      obtain ⟨u, hu_an, hu_nz, hu_eq⟩ := hlocal_u z₀ hz₀
      have hZ_avoid : ∀ᶠ z in nhds z₀, ∀ ζ ∈ Z_fin, ζ ≠ z₀ → z ≠ ζ := by
        rw [Filter.eventually_all_finset]
        intro ζ _
        by_cases hζ0 : ζ = z₀
        · exact Filter.Eventually.of_forall fun _ h => absurd hζ0 h
        · exact (eventually_ne_nhds (Ne.symm hζ0)).mono fun _ hz _ => hz
      have hV_mem : {z | f z = u z * P z ∧ ContinuousAt u z ∧
          ∀ ζ ∈ Z_fin, ζ ≠ z₀ → z ≠ ζ} ∈ nhds z₀ :=
        Filter.inter_mem hu_eq (Filter.inter_mem hu_an.eventually_continuousAt hZ_avoid)
      obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.mem_nhds_iff.mp hV_mem
      refine ⟨u, hu_an, hu_nz, hu_eq.self_of_nhds, ?_⟩
      refine Filter.mem_of_superset (Metric.ball_mem_nhds z₀ hρ_pos) ?_
      intro z hz_ball
      have hball_nhds : Metric.ball z₀ ρ ∈ nhds z := Metric.isOpen_ball.mem_nhds hz_ball
      have hne_z₀ : ∀ᶠ w in nhdsWithin z {z}ᶜ, w ≠ z₀ := by
        by_cases hzz₀ : z = z₀
        · subst hzz₀; exact eventually_mem_nhdsWithin
        · exact (eventually_ne_nhds hzz₀).filter_mono nhdsWithin_le_nhds
      have hev_div : ∀ᶠ w in nhdsWithin z {z}ᶜ, f w / P w = u w := by
        have hw_ball : ∀ᶠ w in nhdsWithin z {z}ᶜ, w ∈ Metric.ball z₀ ρ :=
          Filter.Eventually.filter_mono nhdsWithin_le_nhds hball_nhds
        filter_upwards [hw_ball, hne_z₀] with w hw_b hw_nez₀
        have hwV := hρ_sub hw_b
        have hPw_nz : P w ≠ 0 := by
          rw [hP_eq w, Finset.prod_ne_zero_iff]
          intro ζ _
          have hne_wζ : w ≠ (ζ : ℂ) := by
            by_cases hζ0 : (ζ : ℂ) = z₀
            · rw [hζ0]; exact hw_nez₀
            · exact hwV.2.2 ζ.1 ζ.2 hζ0
          exact pow_ne_zero _ (sub_ne_zero.mpr hne_wζ)
        rw [hwV.1, mul_div_cancel_right₀ _ hPw_nz]
      have hu_cont : ContinuousAt u z := (hρ_sub hz_ball).2.1
      have htend : Filter.Tendsto (fun w => f w / P w) (nhdsWithin z {z}ᶜ) (nhds (u z)) :=
        (hu_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' (Filter.EventuallyEq.symm hev_div)
      have : (nhdsWithin z {z}ᶜ).NeBot :=
        ConnectedSpace.neBot_nhdsWithin_compl_of_nontrivial_of_t1space z
      exact htend.limUnder_eq
    refine ⟨?_, ?_, ?_⟩
    · intro z₀ hz₀
      obtain ⟨u, hu_an, _, _, hu_ev⟩ := hlocal z₀ hz₀
      exact (hu_an.differentiableAt.congr_of_eventuallyEq hu_ev).differentiableWithinAt
    · intro z₀ hz₀
      obtain ⟨u, _, hu_nz, _, hu_ev⟩ := hlocal z₀ hz₀
      rw [hu_ev.self_of_nhds]
      exact hu_nz
    · intro z₀ hz₀
      obtain ⟨u, _, _, hfz₀, hu_ev⟩ := hlocal z₀ hz₀
      rw [hu_ev.self_of_nhds]
      exact hfz₀
  obtain ⟨g, hg_diff, hg_exp⟩ :=
    exists_holomorphic_log_on_ball (by linarith : (0 : ℝ) < R') hh_props.1 hh_props.2.1
  refine ⟨R', hR'_mem, s, g, hs_norm, hg_diff, fun z hz => ?_⟩
  rw [hh_props.2.2 z hz, hg_exp z hz]

/-- Cauchy imaginary-part gradient bound: if `g` is holomorphic on `Metric.ball 0 R'` (`1 < R'`)
and the oscillation `(g w₂).im - (g w₁).im` on `Metric.sphere 0 1` is at most `M`, then
`‖deriv g z‖ ≤ M / δ` for every `z ∈ Metric.ball 0 (1 - δ)` (`0 < δ`). Use to bound the
derivative of a holomorphic function on an interior disk from boundary oscillation of its
imaginary part (via maximum modulus on `exp (±I * g)` and Cauchy's integral formula). -/
lemma norm_deriv_le_of_im_osc {R' δ M : ℝ} (hR' : 1 < R') (hδ : 0 < δ)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.ball 0 R'))
    (hosc : ∀ w₁ ∈ Metric.sphere (0 : ℂ) 1, ∀ w₂ ∈ Metric.sphere (0 : ℂ) 1,
      (g w₂).im - (g w₁).im ≤ M) :
    ∀ z ∈ Metric.ball (0 : ℂ) (1 - δ), ‖deriv g z‖ ≤ M / δ := by
  have hsp_sub : Metric.sphere (0 : ℂ) 1 ⊆ Metric.ball (0 : ℂ) R' := by
    intro w hw
    rw [Metric.mem_sphere, dist_zero_right] at hw
    rw [Metric.mem_ball, dist_zero_right, hw]
    exact hR'
  have hcb_sub : Metric.closedBall (0 : ℂ) 1 ⊆ Metric.ball (0 : ℂ) R' := by
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have him_cont : ContinuousOn (fun w => (g w).im) (Metric.sphere (0 : ℂ) 1) :=
    Complex.continuous_im.comp_continuousOn (hg.continuousOn.mono hsp_sub)
  have hsp_ne : (Metric.sphere (0 : ℂ) 1).Nonempty := ⟨1, by simp⟩
  obtain ⟨w_min, hw_min_mem, hw_min⟩ :=
    (isCompact_sphere (0 : ℂ) 1).exists_isMinOn hsp_ne him_cont
  obtain ⟨w_max, hw_max_mem, hw_max⟩ :=
    (isCompact_sphere (0 : ℂ) 1).exists_isMaxOn hsp_ne him_cont
  let c : ℝ := ((g w_min).im + (g w_max).im) / 2
  let h : ℂ → ℂ := fun w => g w - ((c : ℂ) * Complex.I)
  have hh_diff : DifferentiableOn ℂ h (Metric.ball 0 R') :=
    hg.sub (differentiableOn_const _)
  have hh_im_sphere : ∀ w ∈ Metric.sphere (0 : ℂ) 1, |(h w).im| ≤ M / 2 := by
    intro w hw
    have him_eq : (h w).im = (g w).im - c := by
      simp [h]
    have h1 : (g w_min).im ≤ (g w).im := hw_min hw
    have h2 : (g w).im ≤ (g w_max).im := hw_max hw
    have hosc_mm : (g w_max).im - (g w_min).im ≤ M := hosc w_min hw_min_mem w_max hw_max_mem
    rw [him_eq, abs_le]
    constructor <;> dsimp [c] <;> linarith
  have hh_im_cb : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, |(h w).im| ≤ M / 2 := by
    let E₁ : ℂ → ℂ := fun w => Complex.exp (-Complex.I * h w)
    let E₂ : ℂ → ℂ := fun w => Complex.exp (Complex.I * h w)
    have hE₁_diff : DiffContOnCl ℂ E₁ (Metric.ball 0 1) := by
      have hball : Metric.ball (0 : ℂ) 1 ⊆ Metric.ball (0 : ℂ) R' :=
        Metric.ball_subset_ball hR'.le
      have hE₁_ball : DifferentiableOn ℂ E₁ (Metric.ball 0 R') :=
        ((differentiableOn_const (-Complex.I)).mul hh_diff).cexp
      refine ⟨hE₁_ball.mono hball, ?_⟩
      rw [closure_ball 0 one_ne_zero]
      exact hE₁_ball.continuousOn.mono hcb_sub
    have hE₂_diff : DiffContOnCl ℂ E₂ (Metric.ball 0 1) := by
      have hball : Metric.ball (0 : ℂ) 1 ⊆ Metric.ball (0 : ℂ) R' :=
        Metric.ball_subset_ball hR'.le
      have hE₂_ball : DifferentiableOn ℂ E₂ (Metric.ball 0 R') :=
        ((differentiableOn_const Complex.I).mul hh_diff).cexp
      refine ⟨hE₂_ball.mono hball, ?_⟩
      rw [closure_ball 0 one_ne_zero]
      exact hE₂_ball.continuousOn.mono hcb_sub
    have hE₁_norm : ∀ w : ℂ, ‖E₁ w‖ = Real.exp ((h w).im) := by
      intro w
      have heq : -Complex.I * h w = (-h w) * Complex.I := by ring
      dsimp [E₁]
      rw [heq, Complex.norm_exp_mul_I, Complex.neg_im, neg_neg]
    have hE₂_norm : ∀ w : ℂ, ‖E₂ w‖ = Real.exp (-(h w).im) := by
      intro w
      have heq : Complex.I * h w = h w * Complex.I := by ring
      dsimp [E₂]
      rw [heq, Complex.norm_exp_mul_I]
    have hE₁_front : ∀ w ∈ frontier (Metric.ball (0 : ℂ) 1), ‖E₁ w‖ ≤ Real.exp (M / 2) := by
      intro w hw
      rw [frontier_ball 0 one_ne_zero] at hw
      rw [hE₁_norm, Real.exp_le_exp]
      exact (abs_le.mp (hh_im_sphere w hw)).2
    have hE₂_front : ∀ w ∈ frontier (Metric.ball (0 : ℂ) 1), ‖E₂ w‖ ≤ Real.exp (M / 2) := by
      intro w hw
      rw [frontier_ball 0 one_ne_zero] at hw
      rw [hE₂_norm, Real.exp_le_exp]
      linarith [(abs_le.mp (hh_im_sphere w hw)).1]
    intro w hw
    have hw_cl : w ∈ closure (Metric.ball (0 : ℂ) 1) := by
      rwa [closure_ball 0 one_ne_zero]
    have hm1 := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hE₁_diff hE₁_front hw_cl
    have hm2 := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hE₂_diff hE₂_front hw_cl
    rw [hE₁_norm, Real.exp_le_exp] at hm1
    rw [hE₂_norm, Real.exp_le_exp] at hm2
    exact abs_le.mpr ⟨by linarith, hm1⟩
  intro z hz
  have hcb_z : Metric.closedBall z δ ⊆ Metric.closedBall (0 : ℂ) 1 := by
    intro w hw
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    rw [Metric.mem_ball, dist_zero_right] at hz
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖w‖ = ‖(w - z) + z‖ := by ring_nf
      _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
      _ ≤ δ + ‖z‖ := add_le_add_left hw _
      _ ≤ 1 := by linarith
  have hh_cb_z : DifferentiableOn ℂ h (Metric.closedBall z δ) :=
    hh_diff.mono (hcb_z.trans hcb_sub)
  have hci_deriv := DifferentiableOn.deriv_eq_smul_circleIntegral hδ hh_cb_z
  have hci_zero : ∮ w in C(z, δ), h w = 0 :=
    Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hδ.le Set.countable_empty
      hh_cb_z.continuousOn (fun w hw => hh_cb_z.differentiableAt (Metric.closedBall_mem_nhds_of_mem hw.1))
  have hderiv_int : (2 * ↑Real.pi * Complex.I) * deriv h z =
      (Complex.I / (δ : ℂ)) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), h (circleMap z δ θ) * Complex.exp (-(θ : ℂ) * Complex.I) := by
    have h1 : ∮ w in C(z, δ), (1 / (w - z) ^ 2) • h w =
        (Complex.I / (δ : ℂ)) *
          ∫ θ in (0 : ℝ)..(2 * Real.pi), h (circleMap z δ θ) * Complex.exp (-(θ : ℂ) * Complex.I) := by
      simp only [circleIntegral, deriv_circleMap, smul_eq_mul]
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      have hcm : circleMap z δ θ - z = (δ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
        simp [circleMap]
      have hcm0 : circleMap 0 δ θ = (δ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
        simp [circleMap]
      rw [hcm, hcm0]
      have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
      have hexp_inv : Complex.exp (-(θ : ℂ) * Complex.I) = (Complex.exp ((θ : ℂ) * Complex.I))⁻¹ := by
        rw [← Complex.exp_neg]; congr 1; ring
      rw [hexp_inv]
      have hexp_nz : Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
      field_simp
    rw [← h1, hci_deriv, smul_eq_mul]
  have hzero_int :
      ∫ θ in (0 : ℝ)..(2 * Real.pi), h (circleMap z δ θ) * Complex.exp ((θ : ℂ) * Complex.I) = 0 := by
    simp only [circleIntegral, deriv_circleMap, smul_eq_mul] at hci_zero
    have hpull : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        circleMap 0 δ θ * Complex.I * h (circleMap z δ θ)) =
        ((δ : ℂ) * Complex.I) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          h (circleMap z δ θ) * Complex.exp ((θ : ℂ) * Complex.I) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      simp only [circleMap, zero_add]
      ring
    rw [hpull] at hci_zero
    have hc_nz : (δ : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hδ.ne') Complex.I_ne_zero
    exact (mul_eq_zero.mp hci_zero).resolve_left hc_nz
  have hconj_int :
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        starRingEnd ℂ (h (circleMap z δ θ)) * Complex.exp (-(θ : ℂ) * Complex.I) = 0 := by
    have hconj_comm := (Complex.conjCLE : ℂ →L[ℝ] ℂ).intervalIntegral_comp_comm
      (a := (0 : ℝ)) (b := 2 * Real.pi)
      (f := fun θ => h (circleMap z δ θ) * Complex.exp ((θ : ℂ) * Complex.I))
      (μ := volume) ?_
    · change (∫ x in (0 : ℝ)..(2 * Real.pi),
          starRingEnd ℂ (h (circleMap z δ x) * Complex.exp ((x : ℂ) * Complex.I))) =
          starRingEnd ℂ (∫ x in (0 : ℝ)..(2 * Real.pi),
            h (circleMap z δ x) * Complex.exp ((x : ℂ) * Complex.I)) at hconj_comm
      rw [hzero_int, map_zero] at hconj_comm
      rw [← hconj_comm]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      have hexp_conj : starRingEnd ℂ (Complex.exp ((θ : ℂ) * Complex.I)) =
          Complex.exp (-(θ : ℂ) * Complex.I) := by
        rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
        congr 1; ring
      rw [map_mul, hexp_conj]
    · have hcont_cm : Continuous (fun θ => circleMap z δ θ) := continuous_circleMap z δ
      have hsub_cm : ∀ θ : ℝ, circleMap z δ θ ∈ Metric.closedBall z δ := fun θ => by
        rw [Metric.mem_closedBall, dist_eq_norm, show circleMap z δ θ - z = (δ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) by simp [circleMap],
          norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le, Complex.norm_exp_ofReal_mul_I, mul_one]
      have hcont_h : Continuous (fun θ => h (circleMap z δ θ)) :=
        hh_cb_z.continuousOn.comp_continuous hcont_cm hsub_cm
      exact (hcont_h.mul ((Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)))).intervalIntegrable 0 (2 * Real.pi)
  have hint_sub :
      ∫ θ in (0 : ℝ)..(2 * Real.pi), h (circleMap z δ θ) * Complex.exp (-(θ : ℂ) * Complex.I) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (((2 * (h (circleMap z δ θ)).im : ℝ) : ℂ) * Complex.I) * Complex.exp (-(θ : ℂ) * Complex.I) := by
    have hcont_cm : Continuous (fun θ => circleMap z δ θ) := continuous_circleMap z δ
    have hsub_cm : ∀ θ : ℝ, circleMap z δ θ ∈ Metric.closedBall z δ := fun θ => by
      rw [Metric.mem_closedBall, dist_eq_norm, show circleMap z δ θ - z = (δ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) by simp [circleMap],
        norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hcont_h : Continuous (fun θ => h (circleMap z δ θ)) :=
      hh_cb_z.continuousOn.comp_continuous hcont_cm hsub_cm
    have hcont_e : Continuous (fun θ : ℝ => Complex.exp (-(θ : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp ((Complex.continuous_ofReal.neg).mul continuous_const)
    have hint1 : IntervalIntegrable (fun θ => h (circleMap z δ θ) * Complex.exp (-(θ : ℂ) * Complex.I)) volume 0 (2 * Real.pi) :=
      (hcont_h.mul hcont_e).intervalIntegrable 0 (2 * Real.pi)
    have hint2 : IntervalIntegrable (fun θ => starRingEnd ℂ (h (circleMap z δ θ)) * Complex.exp (-(θ : ℂ) * Complex.I)) volume 0 (2 * Real.pi) :=
      ((Complex.continuous_conj.comp hcont_h).mul hcont_e).intervalIntegrable 0 (2 * Real.pi)
    have hsub := intervalIntegral.integral_sub hint1 hint2
    rw [hconj_int, sub_zero] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [← sub_mul, Complex.sub_conj]
  rw [hint_sub] at hderiv_int
  have hderiv_eq : deriv g z =
      (((2 * Real.pi * δ : ℝ) : ℂ)⁻¹) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (((2 * (h (circleMap z δ θ)).im : ℝ) : ℂ) * Complex.I) * Complex.exp (-(θ : ℂ) * Complex.I) := by
    have hdh : deriv h z = deriv g z := by
      dsimp [h]; exact deriv_sub_const _
    rw [← hdh]
    have h2piI : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    apply mul_left_cancel₀ h2piI
    rw [hderiv_int]
    have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    field_simp
  rw [hderiv_eq, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi * δ)]
  have hbound_int : ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
      (((2 * (h (circleMap z δ θ)).im : ℝ) : ℂ) * Complex.I) * Complex.exp (-(θ : ℂ) * Complex.I)‖ ≤
      M * (2 * Real.pi) := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2 * Real.pi)
      (C := M) (f := fun θ =>
        (((2 * (h (circleMap z δ θ)).im : ℝ) : ℂ) * Complex.I) * Complex.exp (-(θ : ℂ) * Complex.I)) ?_
    · simpa [abs_of_nonneg Real.two_pi_pos.le] using hle
    · intro θ _
      have hmem_cb : circleMap z δ θ ∈ Metric.closedBall (0 : ℂ) 1 := by
        apply hcb_z
        rw [Metric.mem_closedBall, dist_eq_norm,
          show circleMap z δ θ - z = (δ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) by simp [circleMap],
          norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le, Complex.norm_exp_ofReal_mul_I, mul_one]
      have him_bd := hh_im_cb _ hmem_cb
      have hexp_n : ‖Complex.exp (-(θ : ℂ) * Complex.I)‖ = 1 := by
        rw [show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, hexp_n, mul_one, mul_one,
        Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
  calc (2 * Real.pi * δ)⁻¹ *
      ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
        (((2 * (h (circleMap z δ θ)).im : ℝ) : ℂ) * Complex.I) * Complex.exp (-(θ : ℂ) * Complex.I)‖
      ≤ (2 * Real.pi * δ)⁻¹ * (M * (2 * Real.pi)) :=
        mul_le_mul_of_nonneg_left hbound_int (by positivity)
    _ = M / δ := by field_simp

/-- Two-dimensional radial rearrangement bound for the Newtonian/Cauchy kernel `‖z - ζ‖⁻¹`:
for any measurable set `E ⊂ ℂ` of finite area and any `ζ : ℂ`,
`∫⁻ z in E, ENNReal.ofReal ‖z - ζ‖⁻¹ ≤ ENNReal.ofReal (2 * Real.sqrt (Real.pi * (volume E).toReal))`.
Use to bound `∫_E ‖z - ζ‖⁻¹` by `2 √(π · Area(E))` in potential-theoretic or logarithmic-derivative
estimates in the complex plane. -/
lemma radial_rearrangement_inv_norm {E : Set ℂ} (hE : MeasurableSet E)
    (hEfin : volume E ≠ ⊤) (ζ : ℂ) :
    ∫⁻ z in E, ENNReal.ofReal ‖z - ζ‖⁻¹ ≤
      ENNReal.ofReal (2 * Real.sqrt (Real.pi * (volume E).toReal)) := by
  let E' : Set ℂ := (fun w => w + ζ) ⁻¹' E
  have hE'_meas : MeasurableSet E' := hE.preimage (measurable_id.add_const ζ)
  have hE'_vol : volume E' = volume E := by
    have hmap : Measure.map (fun w : ℂ => w + ζ) volume = volume :=
      map_add_right_eq_self volume ζ
    rw [show E' = (fun w : ℂ => w + ζ) ⁻¹' E from rfl,
      ← Measure.map_apply (measurable_add_const ζ) hE, hmap]
  have hE'_fin : volume E' ≠ ⊤ := hE'_vol ▸ hEfin
  have htrans : ∫⁻ z in E, ENNReal.ofReal ‖z - ζ‖⁻¹ = ∫⁻ w in E', ENNReal.ofReal ‖w‖⁻¹ := by
    rw [← lintegral_indicator hE, ← lintegral_indicator hE'_meas]
    rw [← lintegral_add_right_eq_self (E.indicator (fun z => ENNReal.ofReal ‖z - ζ‖⁻¹)) ζ]
    refine lintegral_congr_ae (ae_of_all _ fun w => ?_)
    by_cases hw : w ∈ E'
    · have hwE : w + ζ ∈ E := hw
      simp only [Set.indicator_of_mem hwE, Set.indicator_of_mem hw, add_sub_cancel_right]
    · have hwE : w + ζ ∉ E := hw
      simp only [Set.indicator_of_notMem hwE, Set.indicator_of_notMem hw]
  rw [htrans, ← hE'_vol]
  by_cases hvol0 : volume E' = 0
  · rw [Measure.restrict_eq_zero.mpr hvol0, lintegral_zero_measure]
    simp
  have hvol_pos : 0 < (volume E').toReal := ENNReal.toReal_pos hvol0 hE'_fin
  let ρ : ℝ := Real.sqrt ((volume E').toReal / Real.pi)
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr (div_pos hvol_pos Real.pi_pos)
  let B : Set ℂ := Metric.ball (0 : ℂ) ρ
  have hB_meas : MeasurableSet B := measurableSet_ball
  have hB_vol : volume B = volume E' := by
    rw [Complex.volume_ball]
    have hpi : (NNReal.pi : ENNReal) = ENNReal.ofReal Real.pi := by
      rw [← ENNReal.ofReal_coe_nnreal]; simp
    rw [← ENNReal.ofReal_pow hρ_pos.le, hpi, ← ENNReal.ofReal_mul (sq_nonneg ρ)]
    have hsq : ρ ^ 2 * Real.pi = (volume E').toReal := by
      dsimp [ρ]
      rw [Real.sq_sqrt (div_nonneg hvol_pos.le Real.pi_pos.le), div_mul_cancel₀ _ Real.pi_ne_zero]
    rw [hsq, ENNReal.ofReal_toReal hE'_fin]
  let I : Set ℂ := E' ∩ B
  let D₁ : Set ℂ := E' \ B
  let D₂ : Set ℂ := B \ E'
  have hI_meas : MeasurableSet I := hE'_meas.inter hB_meas
  have hD₁_meas : MeasurableSet D₁ := hE'_meas.diff hB_meas
  have hD₂_meas : MeasurableSet D₂ := hB_meas.diff hE'_meas
  have hI_fin : volume I ≠ ⊤ := ne_top_of_le_ne_top hE'_fin (measure_mono Set.inter_subset_left)
  have hD_vol : volume D₁ = volume D₂ := by
    have h1 : volume I + volume D₁ = volume E' := measure_inter_add_sdiff E' hB_meas
    have h2 : volume (B ∩ E') + volume D₂ = volume B := measure_inter_add_sdiff B hE'_meas
    rw [Set.inter_comm B E'] at h2
    have heq : volume I + volume D₁ = volume I + volume D₂ := h1.trans (hB_vol.symm.trans h2.symm)
    exact (ENNReal.add_right_inj hI_fin).mp heq
  have hD₁_le : ∫⁻ w in D₁, ENNReal.ofReal ‖w‖⁻¹ ≤ ENNReal.ofReal ρ⁻¹ * volume D₁ := by
    calc ∫⁻ w in D₁, ENNReal.ofReal ‖w‖⁻¹
        ≤ ∫⁻ _w in D₁, ENNReal.ofReal ρ⁻¹ := by
          refine setLIntegral_mono' hD₁_meas fun w hw => ?_
          apply ENNReal.ofReal_le_ofReal
          have hle : ρ ≤ ‖w‖ := by
            have hnot : w ∉ Metric.ball (0 : ℂ) ρ := hw.2
            simpa [Metric.mem_ball, dist_zero_right] using hnot
          exact inv_anti₀ hρ_pos hle
      _ = ENNReal.ofReal ρ⁻¹ * volume D₁ := by rw [setLIntegral_const]
  have hD₂_ge : ENNReal.ofReal ρ⁻¹ * volume D₂ ≤ ∫⁻ w in D₂, ENNReal.ofReal ‖w‖⁻¹ := by
    have hae : ∀ᵐ w ∂(volume.restrict D₂), ENNReal.ofReal ρ⁻¹ ≤ ENNReal.ofReal ‖w‖⁻¹ := by
      have h0 : volume ({(0 : ℂ)} : Set ℂ) = 0 := measure_singleton (0 : ℂ)
      have hne0 : ∀ᵐ w ∂(volume.restrict D₂), w ≠ 0 := by
        simp [ae_iff, Measure.restrict_apply' hD₂_meas, measure_mono_null Set.inter_subset_left h0]
      filter_upwards [hne0, ae_restrict_mem hD₂_meas] with w hw0 hwD₂
      apply ENNReal.ofReal_le_ofReal
      have hwB : ‖w‖ < ρ := by simpa [B, Metric.mem_ball, dist_zero_right] using hwD₂.1
      have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      exact inv_anti₀ hw_pos hwB.le
    calc ENNReal.ofReal ρ⁻¹ * volume D₂
        = ∫⁻ _w in D₂, ENNReal.ofReal ρ⁻¹ := by rw [setLIntegral_const]
      _ ≤ ∫⁻ w in D₂, ENNReal.ofReal ‖w‖⁻¹ := lintegral_mono_ae hae
  have hE'_le_B : ∫⁻ w in E', ENNReal.ofReal ‖w‖⁻¹ ≤ ∫⁻ w in B, ENNReal.ofReal ‖w‖⁻¹ := by
    have hsplit1 : E' = I ∪ D₁ := (Set.inter_union_sdiff E' B).symm
    have hsplit2 : B = I ∪ D₂ := by
      dsimp [I, D₂]
      rw [Set.inter_comm E' B]
      exact (Set.inter_union_sdiff B E').symm
    have hdisj1 : Disjoint I D₁ := disjoint_sdiff_self_right.mono_left Set.inter_subset_right
    have hdisj2 : Disjoint I D₂ := by
      refine disjoint_sdiff_self_right.mono_left ?_
      exact Set.inter_subset_left
    rw [hsplit1, lintegral_union hD₁_meas hdisj1]
    conv_rhs => rw [hsplit2, lintegral_union hD₂_meas hdisj2]
    refine add_le_add le_rfl ?_
    calc ∫⁻ w in D₁, ENNReal.ofReal ‖w‖⁻¹ ≤ ENNReal.ofReal ρ⁻¹ * volume D₁ := hD₁_le
      _ = ENNReal.ofReal ρ⁻¹ * volume D₂ := by rw [hD_vol]
      _ ≤ ∫⁻ w in D₂, ENNReal.ofReal ‖w‖⁻¹ := hD₂_ge
  have hB_eq : ∫⁻ w in B, ENNReal.ofReal ‖w‖⁻¹ =
      ENNReal.ofReal (2 * Real.sqrt (Real.pi * (volume E').toReal)) := by
    rw [← lintegral_indicator hB_meas]
    rw [← Complex.lintegral_comp_polarCoord_symm (B.indicator (fun w => ENNReal.ofReal ‖w‖⁻¹))]
    have htarget : polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi :=
      polarCoord_target
    have hsub_t : Set.Ioo (0 : ℝ) ρ ×ˢ Set.Ioo (-Real.pi) Real.pi ⊆ polarCoord.target := by
      rw [htarget]
      exact Set.prod_mono (fun x hx => hx.1) Subset.rfl
    have hcongr : ∫⁻ (p : ℝ × ℝ) in polarCoord.target,
          ENNReal.ofReal p.1 • B.indicator (fun w => ENNReal.ofReal ‖w‖⁻¹) (Complex.polarCoord.symm p) =
        ∫⁻ (p : ℝ × ℝ) in polarCoord.target,
          (Set.Ioo (0 : ℝ) ρ ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator (fun _ => (1 : ENNReal)) p := by
      refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo |>.congr htarget.symm) ?_
      intro p hp
      rw [htarget] at hp
      have hp1 : 0 < p.1 := hp.1
      have hnorm : ‖(Complex.polarCoord.symm p : ℂ)‖ = p.1 := by
        rw [Complex.norm_polarCoord_symm, abs_of_pos hp1]
      by_cases hlt : p.1 < ρ
      · have hmemB : (Complex.polarCoord.symm p : ℂ) ∈ B := by
          dsimp only [B]; rw [Metric.mem_ball, dist_zero_right, hnorm]; exact hlt
        have hmemP : p ∈ Set.Ioo (0 : ℝ) ρ ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨⟨hp1, hlt⟩, hp.2⟩
        simp only [smul_eq_mul, Set.indicator_of_mem hmemB, Set.indicator_of_mem hmemP, hnorm]
        rw [← ENNReal.ofReal_mul hp1.le, mul_inv_cancel₀ hp1.ne', ENNReal.ofReal_one]
      · have hnotB : (Complex.polarCoord.symm p : ℂ) ∉ B := by
          dsimp only [B]; rw [Metric.mem_ball, dist_zero_right, hnorm]; exact not_lt.mpr (le_of_not_gt hlt)
        have hnotP : p ∉ Set.Ioo (0 : ℝ) ρ ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h => hlt h.1.2
        simp only [smul_eq_mul, Set.indicator_of_notMem hnotB, Set.indicator_of_notMem hnotP, mul_zero]
    rw [hcongr]
    have hP_meas : MeasurableSet (Set.Ioo (0 : ℝ) ρ ×ˢ Set.Ioo (-Real.pi) Real.pi) :=
      measurableSet_Ioo.prod measurableSet_Ioo
    rw [setLIntegral_indicator hP_meas, Set.inter_eq_left.mpr hsub_t]
    rw [setLIntegral_const, one_mul, Measure.volume_eq_prod, Measure.prod_prod]
    rw [Real.volume_Ioo, Real.volume_Ioo, sub_zero, show Real.pi - -Real.pi = 2 * Real.pi by ring]
    rw [← ENNReal.ofReal_mul hρ_pos.le]
    congr 1
    have hsqrt_eq : ρ * (2 * Real.pi) = 2 * Real.sqrt (Real.pi * (volume E').toReal) := by
      dsimp [ρ]
      have h1 : Real.sqrt ((volume E').toReal / Real.pi) * Real.pi =
          Real.sqrt (Real.pi * (volume E').toReal) := by
        rw [Real.sqrt_div hvol_pos.le, div_mul_eq_mul_div,
          show Real.sqrt (volume E').toReal * Real.pi =
            Real.sqrt (volume E').toReal * (Real.sqrt Real.pi * Real.sqrt Real.pi) by
            rw [Real.mul_self_sqrt Real.pi_pos.le],
          mul_div_assoc, mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr Real.pi_pos).ne',
          ← Real.sqrt_mul hvol_pos.le, mul_comm _ Real.pi]
      linarith
    exact hsqrt_eq
  exact hE'_le_B.trans_eq hB_eq

end Erdos116Log.ComplexAnalysis
