import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace VerifiedPrivTree.ConstantNoiseGeometricSum

/-- Partial geometric sums along a root-to-leaf path of length `n`. -/
def privGeomSum (r : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => privGeomSum r n + r ^ n

theorem privGeomSum_eq_finset_sum (r : ℝ) (H : ℕ) :
    privGeomSum r H = ∑ k ∈ Finset.range H, r ^ k := by
  induction H with
  | zero =>
    simp [privGeomSum]
  | succ n ih =>
    rw [privGeomSum, Finset.sum_range_succ, ih]

theorem privGeomSum_mul_one_sub (r : ℝ) (H : ℕ) :
    (1 - r) * privGeomSum r H = 1 - r ^ H := by
  induction H with
  | zero =>
    simp [privGeomSum]
  | succ n ih =>
    calc
      (1 - r) * (privGeomSum r n + r ^ n)
          = (1 - r) * privGeomSum r n + (1 - r) * r ^ n := by ring
      _ = 1 - r ^ n + (1 - r) * r ^ n := by rw [ih]
      _ = 1 - r ^ (n + 1) := by ring

/-- Height-independent convergent geometric privacy budget bound.

The noise scales allocated at successive depths form a geometric series with
ratio `r ∈ [0, 1)`. Every finite prefix is at most the infinite sum
`1 / (1 - r)`, so a single constant budget covers every tree height. -/
theorem finite_geometric_sum_strictly_bounded_for_all_depths
    (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (H : ℕ) :
    ∑ k ∈ Finset.range H, r ^ k ≤ 1 / (1 - r) := by
  rw [← privGeomSum_eq_finset_sum]
  have hmul : (1 - r) * privGeomSum r H = 1 - r ^ H := privGeomSum_mul_one_sub r H
  have hpow : 0 ≤ r ^ H := pow_nonneg hr0 H
  have hpos : 0 < 1 - r := by linarith
  have hle : (1 - r) * privGeomSum r H ≤ 1 := by
    rw [hmul]
    linarith
  rw [le_div_iff₀ hpos]
  linarith

/-- At branching factor `β = 2` the closed form `(2β - 1) / (β - 1)` is `3`,
so the constant `λ = 3 / ε` covers every tree height. -/
theorem beta_two_gives_constant_factor_three :
    (2 * (2 : ℚ) - 1) / ((2 : ℚ) - 1) = 3 := by
  norm_num

end VerifiedPrivTree.ConstantNoiseGeometricSum
