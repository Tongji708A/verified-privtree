import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace VerifiedPrivTree.DownwardDecayBias

/-- Depth-biased count used by PrivTree: the raw count minus a per-level bias. -/
def biasedCount (c d delta : ℝ) : ℝ := c - d * delta

/-- Each extra depth subtracts exactly `delta` from the biased score. -/
theorem biased_score_drops_by_delta_each_level (c d delta : ℝ) :
    biasedCount c (d + 1) delta = biasedCount c d delta - delta := by
  unfold biasedCount
  ring

/-- A positive per-level bias makes the score strictly smaller one level deeper. -/
theorem strict_downward_decay_for_positive_delta (c d delta : ℝ) (hδ : 0 < delta) :
    biasedCount c (d + 1) delta < biasedCount c d delta := by
  unfold biasedCount
  linarith

/-- Clamping a neighboring pair of integer counts at zero changes them by at most 1. -/
theorem nonnegative_clamping_preserves_sensitivity_one (c : ℤ) :
    ∀ b : ℤ, (max (0 : ℤ) (c + 1 - b)) - (max (0 : ℤ) (c - b)) ≤ 1 := by
  intro b
  omega

end VerifiedPrivTree.DownwardDecayBias
