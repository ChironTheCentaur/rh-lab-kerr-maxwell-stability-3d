# 3D Nonlinear Time-Harmonic Kerr–Maxwell: `O((log(1/δ))⁻⁴)` Logarithmic Stability (Lean 4.36.0)

Standalone, axiom-clean, 32-module Lean 4.36.0 + Mathlib formalization of quantitative logarithmic `L²(Q)` stability for the lossless Kerr nonlinearity coefficient `q(x)` in the 3D nonlinear time-harmonic Maxwell system on the perfectly conducting (PEC) cube `Q = (0, π)³`:
```text
∇ × ∇ × E - k² E + q(x) |E|² E = 0   in Q = (0, π)³,   ν × E = ν × v   on ∂Q,   k² ∈ ℤ + 1/2,
```
from small-data boundary tangential-curl (`ν × ∇ × E`) `L²(∂Q)` measurements at a single non-resonant wavenumber `k`:

1. **`kerr_maxwell_log_stability_3d` (Theorem K)**: For any `0 < a < π / 2`, `M > 0`, and non-resonant `k > 0` (`k² ∈ ℤ + 1/2`), there exist `C > 0` (explicitly `C = √(1 + 36 M²) (40 π)⁴`, independent of `ρ₀, r₀`) and `r₁ > 0` such that for all `0 < ρ₀, r₀ ≤ r₁`, there exists `0 < δ₀ < 1` such that for all `q, q' ∈ 𝒦(a, M)` and all `0 < δ ≤ δ₀`, `KDataClose k ρ₀ r₀ δ q q'` implies `‖q - q'‖_{L²(Q)} ≤ C (log(1/δ))⁻⁴`.
2. **`kerr_maxwell_small_data_wellposed_3d`**: Small-data PEC forward `C²(Q̄)` existence AND uniqueness on `Q̄`, certifying that the nonlinear tangential-curl impedance map is genuinely well-defined.
3. **`kerr_maxwell_distinct_pair_nonvacuous_3d`**: Strong non-vacuity witness — for any `r₁ > 0`, exhibits `0 < ρ₀, r₀ ≤ r₁` such that for every `δ > 0`, there exist **distinct `q ≠ q'`** in `𝒦(a, M)` satisfying `KDataClose k ρ₀ r₀ δ q q'`.

> **Scope notes:** `q` is real (lossless), `C⁴`, supported in `[a, π - a]³` with `‖Δ q‖, ‖Δ ∂ⱼ q‖, ‖Δ ∂ᵢ∂ⱼ q‖ ≤ M` in `L²`; `k² ∈ ℤ + 1/2`; input excitations `v` are entire `C⁴` linear Maxwell fields measured in `C⁴(Q̄)` and small solutions require `u - v` in the `r₀`-ball of the weighted PEC-parity Fourier Wiener algebra `W^{2,𝒫}` (`W2PNormLe`); in `Palomar/Challenge.lean`, `C > 0`, `r₁ > 0`, and `0 < δ₀ < 1` are existentially quantified uniformly over `𝒦(a, M)` (with explicit proof witness `C = √(1 + 36 M²) (40 π)⁴`, independent of `ρ₀, r₀`).

## Verification

```bash
python3 check.py
lake build Palomar.Challenge
```
