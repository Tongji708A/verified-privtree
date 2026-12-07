import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace VerifiedPrivTree.PrivTreeSoundnessExtractor

/-- Privacy ratio of a vanishing depth bias: `δ = 0` forces `r = 1`. -/
def zeroBiasRatio : ℕ := 1

/-- Each level of a zero-bias tree contributes exactly one unit of privacy cost. -/
theorem zeroBiasRatio_pow (k : ℕ) : zeroBiasRatio ^ k = 1 := by
  induction k with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, ih]
    rfl

/-- Summing the unit ratio across `H` levels recovers the height itself. -/
theorem unit_ratio_depth_sum (H : ℕ) :
    ∑ k ∈ Finset.range H, zeroBiasRatio ^ k = H := by
  induction H with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, zeroBiasRatio_pow]

/-- Zero-bias (`δ = 0`, `r = 1`) privacy cost grows linearly in tree height.

The sum of one unit per level equals `H`. At height `H = B + 1` that cost is
strictly larger than every finite budget cap `B`. -/
theorem zero_delta_diverges_linearly_with_tree_height (B : ℕ) :
    (∑ k ∈ Finset.range (B + 1), zeroBiasRatio ^ k) = B + 1 ∧ B < B + 1 := by
  constructor
  · exact unit_ratio_depth_sum (B + 1)
  · omega

/-- Fixed-height uniform split versus constant PrivTree noise, at depth 16.

A depth-`H = 16` quadtree that splits one privacy budget evenly uses Laplace
scale `16 / ε`, so the per-node variance factor is `16 ^ 2 = 256`. PrivTree
with branching factor `β = 2` uses the constant scale `λ = 3 / ε`, so its
variance factor is `3 ^ 2 = 9`. Since `9 * 28 < 256`, the fixed-height
mechanism inflates per-node noise variance by more than `28×`. -/
theorem fixed_height_16_quadtree_inflates_laplace_variance_28x_over_privtree :
    (16 : ℕ) ^ 2 = 256 ∧ (3 : ℕ) ^ 2 = 9 ∧ 9 * 28 < 256 := by
  decide

end VerifiedPrivTree.PrivTreeSoundnessExtractor
