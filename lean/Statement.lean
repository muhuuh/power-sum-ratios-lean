module

public import Mathlib

/-!
# Two conjectures on ratios of power sums

Adapted from the statement by @SulkBash and the proof credited in NOTICE.
J. van de Lune and H. J. J. te Riele conjectured the first result in 2005 (Conjecture 1, first form).
The last result disproves their Conjecture 2.
The original edition is https://github.com/muhuuh/power-sum-ratios-lean version 1.1.0 (Lean 4.33.1).
The pointwise positivity of the second derivative is outside these statements.
-/

@[expose] public section

namespace OMA.S_mo_107534

/-- $\sigma_n(x) = 1^x + 2^x + \cdots + n^x$. -/
noncomputable def powerSum (n : ℕ) (x : ℝ) : ℝ := ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ x

end OMA.S_mo_107534

namespace PowerSumRatio

open Set OMA.S_mo_107534

/-- **Strict log-convexity.** For every `n ≥ 2`, `x ↦ log (σ_{n+1}(x) / σ_n(x))` is strictly convex on `ℝ`. -/
theorem strict_log_convexity : ∀ n : ℕ, 2 ≤ n →
    StrictConvexOn ℝ Set.univ (fun x : ℝ => Real.log (powerSum (n + 1) x / powerSum n x)) := by
  sorry

/-- **Alzer-Jagers**, power form. -/
theorem alzer_jagers : ∀ n : ℕ, 2 ≤ n → ∀ x y : ℝ, x < y → x ≠ 0 → y ≠ 0 →
    ((powerSum (n + 1) x / ((n : ℝ) + 1)) / (powerSum n x / n)) ^ (1 / x)
      < ((powerSum (n + 1) y / ((n : ℝ) + 1)) / (powerSum n y / n)) ^ (1 / y) := by
  sorry

/-- **Gao's form of Bennett's question**: `P_n(r)` is strictly decreasing for `r > 1`. -/
theorem gao_bennett : ∀ n : ℕ, 2 ≤ n →
    StrictAntiOn (fun r : ℝ =>
      ((1 / (n : ℝ) * powerSum n r) / (1 / ((n : ℝ) + 1) * powerSum (n + 1) r)) ^ (1 / r))
      (Set.Ioi 1) := by
  sorry

/-- **The report's second conjecture is false** for every `n ≥ 1`, even without strictness. -/
theorem second_conjecture_false : ∀ n : ℕ, 1 ≤ n →
    ¬ ConvexOn ℝ Set.univ
      (fun s : ℝ => Real.log (powerSum (n + 1) s ^ 2 / (powerSum n s * powerSum (n + 2) s))) := by
  sorry

end PowerSumRatio
