# Appendix B finite-alphabet selector draft — not a project build

This is a handoff from three explicitly configured 6.3 Astra Persistent Dot lanes.
Original source archives and SHA-256 records are in the isolated handoff directory.
The target is the dimension-independent finite ANOVA tail for two-coordinate validity
indicators, with `C = 4`, `c = log(257/256)`, and squared truncation error at degree
`k` controlled by the tail at `k+1`.

- `SelectorCNFCore.lean` and optional `SelectorSupport.lean` compiled and showed
  only standard axioms on standalone Lean 4.36.0; not rechecked on project v4.33.1.
- `SelectorCNF.lean` is a proof adapter, only smoke-tested against stubs.
- `SelectorMoment.lean`, `SelectorTail.lean`, and `SelectorAssembly.lean`
  are complete proof drafts, not project-elaborated. Exact rational tests of
  the mathematical formulas and a parsing check do not establish Lean builds.
- Original drafts were copied byte-for-byte to scratch before applying the
  kernel agent's one-line patch and changing imports to the owner's Fourier
  layout. Source hashes include those distinctions where applicable.

Do not import these drafts from the public root or publish them as verified.
The degree-of-product lemma and bounded-multiplier transfer are not yet included.
Wait for one explicitly free local compiler slot before any project checking;
do not use full builds or compete with the other Claude lanes.
