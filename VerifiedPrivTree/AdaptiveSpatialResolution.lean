namespace VerifiedPrivTree.AdaptiveSpatialResolution

/-- Deterministic PrivTree stopping depth: cells at or below the threshold stay at the root. -/
def stoppingDepth (c θ δ : Nat) : Nat :=
  if c ≤ θ then 0 else (c - θ) / δ

/-- A hotspot of count `10000` splits to depth `995`; an empty ocean stops at depth `0`. -/
theorem hotspot_cell_splits_strictly_deeper_than_empty_ocean :
    stoppingDepth 10000 50 10 = 995 ∧
    stoppingDepth 0 50 10 = 0 ∧
    stoppingDepth 0 50 10 < stoppingDepth 10000 50 10 ∧
    (4 : Nat) ^ 8 = 65536 := by
  decide

/-- One hotspot refined eight levels and three empty quadrants stopped at depth one. -/
def adaptiveQuadtreeLeaves : Nat := 3 + 4 ^ 7

/-- Uniform depth-8 quadtree leaf count. -/
def uniformDepth8Leaves : Nat := 4 ^ 8

/-- Adaptive leaves `3 + 4^7 = 16387` are strictly fewer than the uniform grid `4^8 = 65536`. -/
theorem adaptive_quadtree_leaf_count_beats_uniform_depth8_grid :
    adaptiveQuadtreeLeaves = 16387 ∧
    uniformDepth8Leaves = 65536 ∧
    adaptiveQuadtreeLeaves < uniformDepth8Leaves := by
  decide

/-- Hotspot stopping depth is exactly the truncated quotient (10000 - 50) / 10. -/
theorem hotspot_stopping_depth_is_truncated_quotient :
    stoppingDepth 10000 50 10 = (10000 - 50) / 10 := by
  decide

end VerifiedPrivTree.AdaptiveSpatialResolution
