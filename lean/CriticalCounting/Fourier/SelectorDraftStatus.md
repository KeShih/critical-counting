# Appendix B finite-alphabet selector theorem — checked at Lean 4.33.1

`CriticalCounting.Integration.Selector.anova_tail_of_selectorCNF` proves the
dimension-independent finite ANOVA tail for two-coordinate validity indicators,
with `C = 4`, `c = log(257/256)`. The truncation theorem uses the tail at `k+1`.
The six source modules were checked sequentially in the isolated Dot
worktree using pinned Lean 4.33.1 and the pinned Mathlib oleans. A fresh import
audit reported only `propext`, `Classical.choice` and `Quot.sound` for the moment,
selector identity, general tail and truncation. No new axioms or unfinished
proof bodies are used. This is not a fresh build of the whole repository.

Original agent drafts and hashes were archived before integration. This commit
replaces the earlier draft-only status. The product-degree and multiplier
follow-on is separate from this checkpoint; the paper's main theorem is not
verified by this result.

The follow-on `SelectorProduct.lean` was also source-checked at pinned
Lean 4.33.1. Its `l2_degree_mul` and `validity_multiplier_transfer` depend
only on the three standard axioms. Product degree is in L² and agrees
with pointwise formulas only on the support, so zero-mass tuples are allowed.
The transfer controls squared L² error and the degree of the truncated product.
