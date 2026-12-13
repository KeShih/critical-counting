# Appendix B: Boolean-cube Fourier tail

The target is `CriticalCounting.Fourier.BooleanTail : Prop`, not a proved
theorem. The finite spectral part is in `BooleanTail.lean`. It uses supports
as Boolean masks; `degree` counts the true entries. The basis is the Walsh
basis with normalization `(2^n)⁻¹`.

The endpoint of the proved route is `tail_le_of_treeDepthMoment`. Given trees
computing all restrictions, a single averaged bound on their depth moment
suffices. The intermediate facts are Parseval, the degree bound for arbitrary
Boolean decision trees, exact cancellation after averaging fixed signs, and
the retained-degree generating function. This avoids a separate binomial
lower-tail lemma.

## Remaining combinatorial input

1. Use ternary restrictions (free, false, true), with independent masses
   p, (1−p)/2, (1−p)/2. Relate this law to the implemented mask-weight
   average over full sign vectors: for a fixed mask, extra signs at free
   sites are ignored and each ternary restriction has 2^(number of free sites)
   preimages. Normalize by 2^n.
2. Normalize clauses by erasing repetitions and tautologies. Build the
   first-unsatisfied-clause tree, querying its whole free-variable group;
   stop at a false clause or when all clauses are satisfied. Prove that it
   computes the restriction and that its depth is at most n.
3. For depth at least j choose a canonical witness branch and complete
   the last query group (l = j or j+1 queries). Encode by setting those l
   free variables to falsify their respective clauses and recording queried
   positions and branch answers. Decode using the first now-false clause.
   The required injectivity and size/weight bounds are not formalized here.
   For a fixed l, one-position batches have at most four records and
   two-position batches at most four; the number of words of total query
   weight l is bounded by 8^l by the recurrence. With p=1/128 the ratio
   16/127 is <1/4; summing the two lengths suggests
   Pr(depth ≥ j) ≤ 2·(1/4)^j, subject to checking the decoder.
4. The scalar implication is elementary: 2^D ≤ sum_{j=0}^D 2^j, so the
   preceding tail bound gives E[2^D] ≤ 4. For p=1/128 and s=2,
   `tail_le_of_treeDepthMoment` would then give C=4 and
   c=log(129/128). These numerical constants are a proposed instantiation,
   not a certificate for the full 2-CNF theorem.

The finite-product selector extension is outside this work.
