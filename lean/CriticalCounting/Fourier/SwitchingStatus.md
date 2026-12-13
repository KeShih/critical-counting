# Completed Boolean switching lemma

`CriticalCounting.Fourier.Switch.twoCNF_exponential_Walsh_tail` proves the
unconditional Boolean 2-CNF theorem with C = 4 and c = log(129/128).
`SwitchTree` constructs and verifies the canonical grouped tree;
`SwitchWitness`, `SwitchPrefix`, and `SwitchTags` certify and encode complete
batches; `SwitchTheorem` assembles exact-size weighted counting and the Fourier
tail. The general finite-product selector extension is not proved here.

The following is the earlier decomposition checkpoint, retained for context.

# Boolean switching proof: second Lean checkpoint

The new modules do not assert `BooleanTail` unconditionally.

- `SwitchMass`: exact finite mask/sign to ternary-restriction pushforward for
  any observable, realization agrees with `fill`, and masses sum to one.
- `SwitchDecoder`, `SwitchTrace`: a first-false-clause decoder and actual
  left inverse for every certified canonical transcript. The certificate's
  inductive premises are local: prior clauses satisfied, current clause
  open, batch read, same support, fresh coordinates and falsifying bits.
  No 2-CNF assumption is hidden in the decoder.
- `SwitchSelect`: selection of the first open clause supplies the prefix
  and current-clause parts of the certificate; a fully assigned open
  clause is false.
- `SwitchCharge`: exact mass ratio for filling fresh coordinates, and a
  generic finite weighted charge through an injective target/tag map.
- `SwitchBudget`: explicit Fourier tail `4 exp(-k log(129/128))` from a
  uniform tail bound `2*(1/4)^j` on the computing restriction trees.

## Remaining at the earlier checkpoint (now closed for Boolean 2-CNF)

Construct and normalize the grouped 2-CNF decision tree from an actual
formula, show computation correctness and construct its certified
transcripts. Prove that the first complete batch crossing j uses j or
j+1 queries; encode the complete batches in Fin l → Fin 8 and prove
that serialization is injective. Then apply the proved left inverse
and weighted charge to each bad-depth event and close the depth budget.
This outstanding construction is the difference between a reusable
decoder theorem and an unconditional switching lemma.
