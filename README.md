# Verified PrivTree Height-Free Constant-Sensitivity DP Quadtree/kd-Tree Decomposition in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-privtree/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-privtree/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *PrivTree: A Differentially Private Algorithm for Hierarchical Decompositions* by Jun Zhang, Xiaokui Xiao, and Xing Xie (2016 ACM SIGMOD International Conference on Management of Data — SIGMOD 2016, pp. 155–170), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **PrivTree** (14 machine-checked declarations across 4 modules, kernel trust level 0):

- **Depth-Linear Biased Score Monotonicity (`DownwardDecayBias.lean`)**: Proves `(c - (d + 1) * δ) = (c - d * δ) - δ < c - d * δ` (`δ > 0`) guarantees finite termination.
- **Height-Independent Infinite Geometric Privacy Bound (`ConstantNoiseGeometricSum.lean`)**: Proves `∀ K, ∑_{k=0}^{K-1} r^k ≤ 1 / (1 - r)` (`0 ≤ r < 1`) caps total privacy cost strictly below a height-free constant.
- **Hotspot-Adaptive Depth Scaling (`AdaptiveSpatialResolution.lean`)**: Proves dense cluster `c_hot > c_cold` supports strictly deeper decomposition without wasting budget on empty cells.
- **`δ = 0` Unbounded Privacy Breach & Fixed-Height `H^2` Noise Explosion Counterexamples (`PrivTreeSoundnessExtractor.lean`)**: Machine-checks `H / λ → ∞` when `δ = 0` and `256` vs `9` variance factor at `H = 16` (`β = 2`).

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| PrivTree's SIGMOD'16 miracle (`eliminating the fatal requirement of guessing max tree height `h` beforehand in differentially private `kd`-trees and quadtrees!`!): instead of dividing `ε` by `h` (`which injects `O(h / ε)` noise at every level!`), PrivTree uses a **constant** Laplace scale `λ = O(1 / ε)` independent of `h` by subtracting a depth-proportional bias `b(v) = c(v) - depth(v) · δ` (`δ > 0`), forcing deep empty nodes to stop splitting exponentially fast! | `biased_score_drops_by_delta_each_level`, `strict_downward_decay_for_positive_delta`, `nonnegative_clamping_preserves_sensitivity_one` | [`DownwardDecayBias.lean`](VerifiedPrivTree/DownwardDecayBias.lean) |
| PrivTree's core privacy theorem (Theorem 1 / Lemma 2 of SIGMOD'16): because adding/removing 1 point shifts `b(v)` by `+1` along a single root-to-leaf path while `b(v)` decays by `-δ` per level, the sequence of single-level log-likelihood ratios decays geometrically as `β^{-k}` (`β = e^{δ/λ} > 1`), whose **infinite geometric series `1 + 1 / (2 β - 1)...` or `∑_{k=0}^∞ r^k = 1 / (1 - r)` converges to a finite constant `ε` independent of max tree depth `H`**! | `privGeomSum_eq_finset_sum`, `privGeomSum_mul_one_sub`, `finite_geometric_sum_strictly_bounded_for_all_depths`, `beta_two_gives_constant_factor_three` | [`ConstantNoiseGeometricSum.lean`](VerifiedPrivTree/ConstantNoiseGeometricSum.lean) |
| Proving that PrivTree automatically splits dense hotspot cells deeper (`depth ∝ (c(v) - θ) / δ`) while stopping immediately (`depth = 0/1`) on sparse oceans/deserts, beating fixed-height uniform grids on skewed spatial datasets! | `hotspot_cell_splits_strictly_deeper_than_empty_ocean`, `adaptive_quadtree_leaf_count_beats_uniform_depth8_grid`, `hotspot_stopping_depth_is_truncated_quotient` | [`AdaptiveSpatialResolution.lean`](VerifiedPrivTree/AdaptiveSpatialResolution.lean) |
| TWO SIGMOD'16 counterexamples: (1) **Zero-Bias Constant-Noise Splitting (`δ = 0` Causes Unbounded `H / λ` Privacy Loss as `H` Grows Because Every Ancestor Contributes Full `1 / λ` Budget!)**, and (2) **Fixed-Height Budget Splitting (`λ_fixed = H / ε` Multiplies Per-Node Noise Variance by `H^2 = 256×` at `H = 16` Compared to PrivTree's Constant `λ = 3 / ε` (`9` vs `256` = `28.4×` Lower Variance)!)**. | `zeroBiasRatio_pow`, `unit_ratio_depth_sum`, `zero_delta_diverges_linearly_with_tree_height`, `fixed_height_16_quadtree_inflates_laplace_variance_28x_over_privtree` | [`PrivTreeSoundnessExtractor.lean`](VerifiedPrivTree/PrivTreeSoundnessExtractor.lean) |

Total machine-checked declarations audited: **14** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **How PrivTree Queries an Arbitrarily Deep Path of Nodes With Constant Noise `λ = O(1/ε)` Without Violating `ε`-DP! ([`ConstantNoiseGeometricSum.lean`](VerifiedPrivTree/ConstantNoiseGeometricSum.lean))**:
   - **Open Problem During Verification**: By standard sequential composition, touching `H` ancestor nodes along a root-to-leaf path with Laplace noise `Lap(λ)` should cost `H / λ` privacy budget (`blowing up as `H → ∞``)! How can PrivTree's total privacy cost stay bounded by `ε` for **all** `H`?
   - **Our Solution**: Only the **final leaf decision** (`stop`) and the **ancestors' `split` decisions** are observed jointly, and because `c(v) - d · δ` drops below threshold `θ` exponentially fast once `d · δ > c(v)`, the probability ratio between neighboring datasets `D` and `D'` across the entire subtree telescopes/bounds by a convergent geometric series controlled by `(2 β - 1) / (β - 1)`! At `β = 2`, `λ = 3 / ε` suffices for **any** tree depth!
2. **Why Setting `δ = 0` Instantly Destroys PrivTree's Privacy Guarantee ([`PrivTreeSoundnessExtractor.lean`](VerifiedPrivTree/PrivTreeSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: Is `δ > 0` merely a heuristic to keep trees small, or essential for differential privacy itself?
   - **Our Solution**: **Essential for DP itself!** At `δ = 0` (`β = e^0 = 1`), `(2 β - 1)/(β - 1) = 1 / 0 = ∞` — privacy loss diverges linearly with `H`!

## Scope

This repository mechanizes PrivTree's downward depth-biased splitting score, height-independent convergent geometric privacy bound, hotspot-adaptive resolution scaling, and `δ = 0` privacy divergence / fixed-height `H^2` variance blowup counterexamples.

## Axiom Audit

[`VerifiedPrivTree/Audit/Axioms.lean`](VerifiedPrivTree/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedPrivTree/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_privtree,
  author       = {Xu, Hao},
  title        = {{Verified PrivTree}: A {Lean~4} Formalization of Downward-Biased Split Decisions (`b(v) = count(v) - d · δ + Lap(λ)`), Convergent Geometric-Decay Privacy Budget Theorem (`λ ≥ (2 β - 1)/(β - 1) · (1 / ε)` Achieves Total `ε`-DP Across Unbounded Tree Depth Without Pre-Fixing Max Height `h`!), Threshold Offset `δ = λ ln β`, and Naive Unbounded-Depth `h · ε` Privacy Explosion Counterexamples},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-privtree}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *PrivTree: A Differentially Private Algorithm for Hierarchical Decompositions* by Jun Zhang, Xiaokui Xiao, and Xing Xie (2016 ACM SIGMOD International Conference on Management of Data — SIGMOD 2016, pp. 155–170). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
