/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import Mathlib

@[expose] public section

noncomputable section

open MeasureTheory Set Real

namespace KerrMaxwellCalderon3DChallenge

/-- Points of `ℝ³`, as functions `Fin 3 → ℝ`. -/
abbrev R3 := Fin 3 → ℝ

/-- Complex vector fields on `ℝ³`. -/
abbrev VF := R3 → Fin 3 → ℂ

/-- The open cube `Q = (0, π)³`. -/
def cubeQ : Set R3 := Set.pi univ fun _ => Ioo 0 π

/-- The closed cube `Q̄ = [0, π]³`. -/
def cubeQc : Set R3 := Set.pi univ fun _ => Icc 0 π

/-- The interior cube `K = [a, π - a]³` carrying the Kerr coefficient. -/
def cubeK (a : ℝ) : Set R3 := Set.pi univ fun _ => Icc a (π - a)

/-- Real partial derivative `∂ᵢ f`. -/
def pd (i : Fin 3) (f : R3 → ℝ) (x : R3) : ℝ := fderiv ℝ f x (Pi.single i 1)

/-- Laplacian `Δ f = ∑ᵢ ∂ᵢ∂ᵢ f`. -/
def lap (f : R3 → ℝ) (x : R3) : ℝ := ∑ i, pd i (pd i f) x

/-- Global partial derivative `∂ⱼ F` of a complex scalar field. -/
def pdC (j : Fin 3) (F : R3 → ℂ) (x : R3) : ℂ := fderiv ℝ F x (Pi.single j 1)

/-- Partial derivative within `Q̄` of a complex scalar field. -/
def pdWC (i : Fin 3) (f : R3 → ℂ) (x : R3) : ℂ := fderivWithin ℝ f cubeQc x (Pi.single i 1)

/-- `∇ × E` with derivatives within `Q̄` (for solutions). -/
def curlW (E : VF) (x : R3) : Fin 3 → ℂ :=
  ![pdWC 1 (fun y => E y 2) x - pdWC 2 (fun y => E y 1) x,
    pdWC 2 (fun y => E y 0) x - pdWC 0 (fun y => E y 2) x,
    pdWC 0 (fun y => E y 1) x - pdWC 1 (fun y => E y 0) x]

/-- `∇ × E` with global derivatives (for entire Maxwell data). -/
def curlG (E : VF) (x : R3) : Fin 3 → ℂ :=
  ![pdC 1 (fun y => E y 2) x - pdC 2 (fun y => E y 1) x,
    pdC 2 (fun y => E y 0) x - pdC 0 (fun y => E y 2) x,
    pdC 0 (fun y => E y 1) x - pdC 1 (fun y => E y 0) x]

/-- Hermitian squared modulus `|z|² = ∑ᵢ |zᵢ|²`. -/
def nsq (z : Fin 3 → ℂ) : ℝ := ∑ i, ‖z i‖ ^ 2

/-- Admissible lossless Kerr coefficient class `𝒦(a, M)`: real `q`, `C⁴`, `tsupport q ⊆ K`,
`‖Δ q‖, ‖Δ ∂ⱼ q‖, ‖Δ ∂ᵢ∂ⱼ q‖ ≤ M` in `L²`. -/
def KClass (a M : ℝ) (q : R3 → ℝ) : Prop :=
  ContDiff ℝ 4 q ∧ tsupport q ⊆ cubeK a ∧ ∫ x, (lap q x) ^ 2 ≤ M ^ 2 ∧
    (∀ j, ∫ x, (lap (pd j q) x) ^ 2 ≤ M ^ 2) ∧ ∀ i j, ∫ x, (lap (pd i (pd j q)) x) ^ 2 ≤ M ^ 2

/-- Entire `C⁴` linear time-harmonic Maxwell data satisfying `∇ × ∇ × v = k² v`. -/
def IsMaxData (k : ℝ) (v : VF) : Prop :=
  ContDiff ℝ 4 v ∧ ∀ x, curlG (curlG v) x = ((k ^ 2 : ℝ) : ℂ) • v x

/-- `‖v‖_{C⁴(Q̄)} ≤ ρ`. -/
def C4LeV (v : VF) (ρ : ℝ) : Prop :=
  ∀ x ∈ cubeQc, ∀ n ≤ 4, ‖iteratedFDeriv ℝ n v x‖ ≤ ρ

/-- PEC-parity Fourier coefficient of component `j` of `w` on `Q = (0, π)³`. -/
def pecCoeff (w : VF) (j : Fin 3) (n : Fin 3 → ℤ) : ℂ :=
  ((1 / π ^ 3 : ℝ) : ℂ) * ∫ x in cubeQ, w x j *
    ∏ i, (((if i = j then Real.cos (n i * x i) else Real.sin (n i * x i)) : ℝ) : ℂ)

/-- `|n|₁ = ∑ᵢ |nᵢ|`. -/
def n1Norm (n : Fin 3 → ℤ) : ℝ := ∑ i, |((n i : ℤ) : ℝ)|

/-- PEC Wiener norm bound `‖w‖_{W²,𝒫} ≤ r`: `∑ⱼ ∑ₙ (1 + |n|₁)² |pecCoeff w j n| ≤ r`. -/
def W2PNormLe (w : VF) (r : ℝ) : Prop :=
  (∀ j, Summable (fun n => (1 + n1Norm n) ^ 2 * ‖pecCoeff w j n‖)) ∧
    ∑ j, ∑' n, (1 + n1Norm n) ^ 2 * ‖pecCoeff w j n‖ ≤ r

/-- Small `C²(Q̄)` PEC solution of `∇×∇×u - k² u + q |u|² u = 0` in `Q`, `ν × u = ν × v` on `∂Q`,
with `‖u - v‖_{W²,𝒫} ≤ r₀`. -/
def IsSmallSolK (q : R3 → ℝ) (k r₀ : ℝ) (v u : VF) : Prop :=
  ContDiffOn ℝ 2 u cubeQc ∧
    (∀ x ∈ cubeQ,
      curlW (curlW u) x - ((k ^ 2 : ℝ) : ℂ) • u x + ((q x * nsq (u x) : ℝ) : ℂ) • u x = 0) ∧
    (∀ x ∈ cubeQc, ∀ i, (x i = 0 ∨ x i = π) → ∀ j, j ≠ i → u x j = v x j) ∧
    W2PNormLe (fun x => u x - v x) r₀

/-- Tangential-curl boundary `L²(∂Q)` squared norm `‖ν × (∇ × f)‖²_{L²(∂Q)}` summed over the 6 faces. -/
def tanCurlSq (f : VF) : ℝ :=
  ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i,
    ((∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π), ‖curlW f (Fin.insertNth i 0 y) j‖ ^ 2) +
      ∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π), ‖curlW f (Fin.insertNth i π y) j‖ ^ 2)

/-- Impedance/tangential-curl proximity hypothesis: for every small Maxwell datum `v` there exist
small solutions `u` (for `q`) and `u'` (for `q'`) with `‖ν × ∇×u - ν × ∇×u'‖_{L²(∂Q)} ≤ δ`. -/
def KDataClose (k ρ₀ r₀ δ : ℝ) (q q' : R3 → ℝ) : Prop :=
  ∀ v, IsMaxData k v → C4LeV v ρ₀ → ∃ u u', IsSmallSolK q k r₀ v u ∧ IsSmallSolK q' k r₀ v u' ∧
    tanCurlSq (fun x => u x - u' x) ≤ δ ^ 2

/-- **Theorem 1 (3D Nonlinear Kerr–Maxwell `O((log(1/δ))⁻⁴)` Logarithmic Stability — Theorem K):**
For `∇×∇×E - k² E + q(x) |E|² E = 0` on the PEC cube `Q = (0, π)³` at any non-resonant wavenumber
`k > 0` with `k² ∈ ℤ + 1/2`, for any `0 < a < π / 2` and `M > 0`, there exist `C > 0`
(explicitly `√(1 + 36 M²) (40 π)⁴`, independent of `ρ₀, r₀`) and `r₁ > 0` such that for all
`0 < ρ₀, r₀ ≤ r₁`, there exists `0 < δ₀ < 1` such that for all `q, q' ∈ 𝒦(a, M)` and all
`0 < δ ≤ δ₀`, `KDataClose k ρ₀ r₀ δ q q'` implies `‖q - q'‖_{L²(Q)} ≤ C (log(1 / δ))⁻⁴`. -/
theorem kerr_maxwell_log_stability_3d
    {a M k : ℝ} (ha : 0 < a) (ha' : a < π / 2) (hM : 0 < M) (hk : 0 < k)
    (hk2 : ∃ m : ℤ, k ^ 2 = m + 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ ρ₀ r₀ : ℝ, 0 < ρ₀ → 0 < r₀ → ρ₀ ≤ r₁ → r₀ ≤ r₁ →
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 ∧
        ∀ q q' : R3 → ℝ, KClass a M q → KClass a M q' →
        ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → KDataClose k ρ₀ r₀ δ q q' →
          √(∫ x in cubeQ, (q x - q' x) ^ 2) ≤ C * Real.log (1 / δ) ^ (-4 : ℝ) := by
  sorry

/-- **Theorem 2 (Small-Data PEC Forward Existence & Uniqueness — Well-Defined Impedance Map):**
For any `0 < a < π / 2`, `M : ℝ`, and non-resonant `k > 0` (`k² ∈ ℤ + 1/2`), there exists `r₁ > 0`
such that for every `0 < r₀ ≤ r₁`, there exists `0 < ρ₁ ≤ r₁` such that for every `q ∈ 𝒦(a, M)`
and every Maxwell datum `v` with `‖v‖_{C⁴(Q̄)} ≤ ρ₁`, there exists a `C²(Q̄)` PEC solution `u`,
unique on `Q̄`. -/
theorem kerr_maxwell_small_data_wellposed_3d
    {a M k : ℝ} (ha : 0 < a) (ha' : a < π / 2) (hk : 0 < k)
    (hk2 : ∃ m : ℤ, k ^ 2 = m + 1 / 2) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r₁ → ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ρ₁ ≤ r₁ ∧
      ∀ q : R3 → ℝ, KClass a M q → ∀ v : VF, IsMaxData k v → C4LeV v ρ₁ →
        ∃ u, IsSmallSolK q k r₀ v u ∧ ∀ u', IsSmallSolK q k r₀ v u' → EqOn u u' cubeQc := by
  sorry

/-- **Theorem 3 (Strong Non-Vacuity Witness — Distinct Kerr Coefficients `q ≠ q'` for Every `δ > 0`):**
For any `0 < a < π / 2`, `M > 0`, non-resonant `k > 0` (`k² ∈ ℤ + 1/2`), and ANY `r₁ > 0`, there
exist `0 < ρ₀, r₀ ≤ r₁` such that for EVERY `δ > 0`, there exist distinct Kerr coefficients
`q, q' ∈ 𝒦(a, M)` with `q ≠ q'` satisfying `KDataClose k ρ₀ r₀ δ q q'`. -/
theorem kerr_maxwell_distinct_pair_nonvacuous_3d
    {a M k r₁ : ℝ} (ha : 0 < a) (ha' : a < π / 2) (hM : 0 < M) (hk : 0 < k)
    (hk2 : ∃ m : ℤ, k ^ 2 = m + 1 / 2) (hr₁ : 0 < r₁) :
    ∃ ρ₀ r₀ : ℝ, 0 < ρ₀ ∧ ρ₀ ≤ r₁ ∧ 0 < r₀ ∧ r₀ ≤ r₁ ∧
      ∀ δ : ℝ, 0 < δ → ∃ q q' : R3 → ℝ, KClass a M q ∧ KClass a M q' ∧ q ≠ q' ∧
        KDataClose k ρ₀ r₀ δ q q' := by
  sorry

end KerrMaxwellCalderon3DChallenge
