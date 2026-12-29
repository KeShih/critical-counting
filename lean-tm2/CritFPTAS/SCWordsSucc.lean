import CritFPTAS.RD4LDefs

/-!
# SC-WORDS: the canonical success predicate of a request (`SCWordsSucc`, sorry-free)

Design report `reports/D7-design.md` §2 (key `d7`). This module fixes the success predicate `succP` of D7-Q
(`RD4LDefs.lean:201`, field `D7Rest.succP`; read by `D7Q.succ`, `D7Q.hitb`, `SCPhi2Read.lean:152, 164`) as **one
definition**, `succEnc`, built from the issued clusters and the request datum (the canonical description of
`packets.md:37–42`). It is the rq/succP coupling of RD4-design §8 R5 ("hits = encoded issued sets") in the form the
source allows (`packets.md:7`: "a predicate of the returned labels, current letter and hidden variables … The
predicate can be an upper test").

## The definition
A request piece `s` at departure `j`, table `i` is **successful** at the hidden data `η₀` (Φ's hidden data without
the (Z12) trials and the (A20) atom) and the letter–priority prefix `pre` through `j` iff **some** path, priority
sequence and full hidden datum with that prefix and that `η₀` issues, at `(j, i)`, a nonempty set `S` of clusters
whose canonical string `enc j i S` has `s` as a nonempty separator-delimited piece (`packets.md:37`: "Issue a request
**at the last required site**"; `:15` "Read their tuples jointly and call it a hit if all success predicates hold").
The readout hidden datum is not read. The existential over completions is the source's upper test; it collapses to
the actual path under the locality interface `EncLocal` (consumer: `succEnc_upper_local`).

## The interface the consumers use (all proved here)
* `succEnc_cover` — every piece of the canonical string of an issued set is successful (realQ/normQ: the request
  product applies `B^q ∏ Wt` only at encoded labels, so these must be hits).
* `hitb_of_encAt` — a departure whose every nonempty trial piece is an encoded issued piece is a hit (`D7Q.hitb`).
* `succEnc_upper`, `succEnc_upper_local` — a success comes from an encoded issued set of some completion; of the
  actual path under `EncLocal` (consumer: SuccCharge, `packets.md:44`).
* `lpPre_eq_agree` — equal prefixes agree letter by letter and priority by priority (converse of `lpPre_congr`).
* `measurableSet_succEnc` — measurability (SuccMeas) from measurability of the encoded-issued events, when the
  forgotten coordinates are refilled by finitely many measurable maps.
* `hitb_false_Qlen0` — at `Qlen = 0` no departure is a hit, whatever the success predicate (all strings are empty).
* `EncNonDeg`, `encAt_firstPiece` (review round, finding 5) — at `Qlen ≥ 1` encoded issued strings have a nonempty
  first piece, so an encoded issued set always yields a success; with the witness `rqOne` (`encNonDeg_rqOne`,
  `encLocal_rqOne`, `encAt_rqOne`, `hitb_rqOne`), the interface is satisfiable with nonempty issued sets and a joint
  hit is attainable.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SC.Words.Succ

open Finset MeasureTheory CritFPTAS.SC.Phi CritFPTAS.AH

/-! ## 1. Request pieces -/

/-- `s` is a request piece of the port string `x`: a nonempty separator-delimited piece (`D7Q.hitb`). -/
def IsPiece {d : ℕ} (s x : List (Fin (d + 2))) : Prop :=
  s ≠ [] ∧ s ∈ x.splitOn (Fin.last (d + 1))

/-- The head of `splitOnP p l` is the longest prefix without a `p`-element. -/
theorem splitOnP_head {α : Type} (p : α → Bool) :
    ∀ l : List α, ∃ rest, l.splitOnP p = l.takeWhile (fun a => !p a) :: rest
  | [] => ⟨[], by simp⟩
  | a :: l => by
    obtain ⟨rest, hr⟩ := splitOnP_head p l
    rw [List.splitOnP_cons_eq_if_modifyHead]
    by_cases ha : p a = true
    · refine ⟨l.splitOnP p, ?_⟩
      simp [ha]
    · refine ⟨rest, ?_⟩
      simp only [ha, Bool.false_eq_true, if_false, hr, List.modifyHead_cons, List.takeWhile_cons,
        Bool.not_false, if_true]

/-- The first request piece of a port string is one of its separator-delimited pieces. -/
theorem firstPiece_mem_splitOn {d : ℕ} (x : List (Fin (d + 2))) :
    firstPiece x ∈ x.splitOn (Fin.last (d + 1)) := by
  obtain ⟨rest, hr⟩ := splitOnP_head (fun a : Fin (d + 2) => a == Fin.last (d + 1)) x
  unfold List.splitOn firstPiece
  rw [hr]
  have : (fun a : Fin (d + 2) => !(a == Fin.last (d + 1))) = (fun j => j != Fin.last (d + 1)) := by
    funext a; rfl
  rw [this]
  exact List.mem_cons_self

/-! ## 2. The canonical success predicate -/

section Enc

variable {d m t Qlen : ℕ} {Ω Cl : Type} [DecidableEq Cl]

/-- **An encoded issued request piece** at the path `(w, ρ)`, hidden datum `η`, departure `j`, table `i`: `s` is a
request piece of the canonical string of a nonempty set of clusters issued at `(j, i)` (`packets.md:15, 37`). -/
def EncAt (iss : Word d t → (Fin t → Fin m) → Ω → Finset Cl)
    (rq : Word d t → (Fin t → Fin m) → Ω → RD4L.ReqDatum Cl t Qlen d)
    (w : Word d t) (ρ : Fin t → Fin m) (η : Ω) (j : Fin t) (i : Fin (4 + 4))
    (s : List (Fin (d + 2))) : Prop :=
  ∃ S ⊆ (rq w ρ η).at (iss w ρ η) j i, S.Nonempty ∧
    ∃ x : ReqLab Qlen d, (rq w ρ η).enc j i S = some x ∧ IsPiece s (List.ofFn x.2)

/-- **The canonical success predicate** (`packets.md:7, 15, 37–42`; the fixed `succP` of D7-Q): `s` succeeds at
`(η₀, pre, i)` iff some completion `(w, ρ, η)` with prefix `pre` through a departure `j` and hidden data `η₀` has
`s` as an encoded issued request piece at `(j, i)`. The readout hidden datum is not read. -/
def succEnc {Hd0 RH : Type} (drop : Ω → Hd0) (iss : Word d t → (Fin t → Fin m) → Ω → Finset Cl)
    (rq : Word d t → (Fin t → Fin m) → Ω → RD4L.ReqDatum Cl t Qlen d) :
    Hd0 → RH → List (Letter d × Fin m) → Fin (4 + 4) → List (Fin (d + 2)) → Prop :=
  fun η₀ _ pre i s => ∃ (w : Word d t) (ρ : Fin t → Fin m) (η : Ω) (j : Fin t),
    drop η = η₀ ∧ Vals2.lpPre w ρ ((j : ℕ) + 1) = pre ∧ EncAt iss rq w ρ η j i s

variable {Hd0 RH : Type} (drop : Ω → Hd0) (iss : Word d t → (Fin t → Fin m) → Ω → Finset Cl)
  (rq : Word d t → (Fin t → Fin m) → Ω → RD4L.ReqDatum Cl t Qlen d)

/-- **Cover** (**proved**): an encoded issued request piece is successful at the actual path and hidden data. -/
theorem succEnc_cover {w : Word d t} {ρ : Fin t → Fin m} {η : Ω} {j : Fin t} {i : Fin (4 + 4)}
    {s : List (Fin (d + 2))} (h : RH) (hs : EncAt iss rq w ρ η j i s) :
    D7Q.succ (succEnc (RH := RH) drop iss rq) w ρ (drop η) h j i s :=
  ⟨w, ρ, η, j, rfl, rfl, hs⟩

/-- **Hits at encoded departures** (**proved**): if some trial has a nonempty first piece and every request piece
of every trial is an encoded issued piece, the departure is a hit (`D7Q.hitb`). -/
theorem hitb_of_encAt {w : Word d t} {ρ : Fin t → Fin m} {η : Ω} {j : Fin t} (h : RH)
    {x : Fin (4 + 4) → ReqLab Qlen d} (hne : ∃ i, firstPiece (List.ofFn (x i).2) ≠ [])
    (hall : ∀ i s, IsPiece s (List.ofFn (x i).2) → EncAt iss rq w ρ η j i s) :
    D7Q.hitb (succEnc (RH := RH) drop iss rq) Qlen w ρ (drop η) h j x :=
  ⟨hne, fun i hi => succEnc_cover drop iss rq h (hall i _ ⟨hi, firstPiece_mem_splitOn _⟩),
    fun i s hs hs0 => succEnc_cover drop iss rq h (hall i s ⟨hs0, hs⟩)⟩

/-- **Upper test** (**proved**, by definition): a success comes from an encoded issued piece of some completion with
the same prefix through some departure and the same hidden data `η₀`. -/
theorem succEnc_upper {w : Word d t} {ρ : Fin t → Fin m} {η₀ : Hd0} {h : RH} {j : Fin t} {i : Fin (4 + 4)}
    {s : List (Fin (d + 2))} (hs : D7Q.succ (succEnc (RH := RH) drop iss rq) w ρ η₀ h j i s) :
    ∃ (w' : Word d t) (ρ' : Fin t → Fin m) (η' : Ω) (j' : Fin t), drop η' = η₀ ∧
      Vals2.lpPre w' ρ' ((j' : ℕ) + 1) = Vals2.lpPre w ρ ((j : ℕ) + 1) ∧ EncAt iss rq w' ρ' η' j' i s :=
  hs

end Enc

/-! ## 3. Prefixes: the converse of `lpPre_congr` -/

section Prefix

variable {d m t : ℕ}

private theorem filterMap_ite_eq {α β : Type} (p : α → Prop) [DecidablePred p] (f : α → β) :
    ∀ l : List α, l.filterMap (fun a => if p a then some (f a) else none) = (l.filter (fun a => decide (p a))).map f
  | [] => rfl
  | a :: l => by
    by_cases ha : p a
    · simp [ha, filterMap_ite_eq p f l]
    · simp [ha, filterMap_ite_eq p f l]

theorem lpPre_eq_map (w : Word d t) (ρ : Fin t → Fin m) (k : ℕ) :
    Vals2.lpPre w ρ k = ((List.finRange t).filter (fun j : Fin t => decide ((j : ℕ) < k))).map
      (fun j => (AH.letterAt w j, ρ (Fin.rev j))) := by
  unfold Vals2.lpPre
  exact filterMap_ite_eq (fun j : Fin t => (j : ℕ) < k) _ _

private theorem length_filter_range_lt (k : ℕ) :
    ∀ n : ℕ, ((List.range n).filter (fun i => decide (i < k))).length = min n k
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.filter_append, List.length_append, length_filter_range_lt k n]
    by_cases h : n < k
    · simp [h]; omega
    · simp [h]; omega

theorem length_lpPre (w : Word d t) (ρ : Fin t → Fin m) (k : ℕ) :
    (Vals2.lpPre w ρ k).length = min t k := by
  rw [lpPre_eq_map, List.length_map, ← List.length_map (f := Fin.val)]
  have hm : ((List.finRange t).filter (fun j : Fin t => decide ((j : ℕ) < k))).map Fin.val =
      ((List.finRange t).map Fin.val).filter (fun i => decide (i < k)) := by
    rw [List.filter_map]; rfl
  have hr : (List.finRange t).map Fin.val = List.range t := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp
  rw [hm, hr]
  exact length_filter_range_lt k t

/-- **Equal prefixes agree pointwise** (**proved**; the converse of `Vals2.lpPre_congr`): if the letter–priority
prefixes through `j` and `j'` coincide, then `j = j'` and the letters and priorities agree up to `j`. -/
theorem lpPre_eq_agree {w w' : Word d t} {ρ ρ' : Fin t → Fin m} {j j' : Fin t}
    (h : Vals2.lpPre w ρ ((j : ℕ) + 1) = Vals2.lpPre w' ρ' ((j' : ℕ) + 1)) :
    j = j' ∧ ∀ k : Fin t, (k : ℕ) < (j : ℕ) + 1 →
      AH.letterAt w k = AH.letterAt w' k ∧ ρ (Fin.rev k) = ρ' (Fin.rev k) := by
  have hl := congrArg List.length h
  rw [length_lpPre, length_lpPre] at hl
  have hj : j = j' := by
    have := j.2; have := j'.2
    ext; omega
  subst hj
  refine ⟨rfl, fun k hk => ?_⟩
  rw [lpPre_eq_map, lpPre_eq_map, List.map_inj_left] at h
  have hmem : k ∈ (List.finRange t).filter (fun i : Fin t => decide ((i : ℕ) < (j : ℕ) + 1)) := by
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    exact hk
  have := h k hmem
  exact ⟨(Prod.mk.inj this).1, (Prod.mk.inj this).2⟩

end Prefix

/-! ## 4. Locality, measurability, and `Qlen = 0` -/

section Local

variable {d m t Qlen : ℕ} {Ω Cl : Type} [DecidableEq Cl] {Hd0 RH : Type} (drop : Ω → Hd0)
  (iss : Word d t → (Fin t → Fin m) → Ω → Finset Cl)
  (rq : Word d t → (Fin t → Fin m) → Ω → RD4L.ReqDatum Cl t Qlen d)

/-- **Locality of the canonical description** (interface; producer: the request datum and the issued clusters,
`packets.md:37` "issue a request at the last required site, reading the other required labels from its strict
past"): the encoded issued pieces at `(j, i)` depend only on the letters and priorities through `j` and on the
hidden data `η₀`. -/
def EncLocal : Prop :=
  ∀ (w w' : Word d t) (ρ ρ' : Fin t → Fin m) (η η' : Ω) (j : Fin t),
    (∀ k : Fin t, (k : ℕ) < (j : ℕ) + 1 → AH.letterAt w k = AH.letterAt w' k ∧ ρ (Fin.rev k) = ρ' (Fin.rev k)) →
    drop η = drop η' → ∀ i s, EncAt iss rq w' ρ' η' j i s → EncAt iss rq w ρ η j i s

/-- **The upper test collapses under locality** (**proved**): a success at the actual path and hidden data is an
encoded issued piece of the actual path and hidden data. -/
theorem succEnc_upper_local (hloc : EncLocal drop iss rq) {w : Word d t} {ρ : Fin t → Fin m} {η : Ω}
    {h : RH} {j : Fin t} {i : Fin (4 + 4)} {s : List (Fin (d + 2))}
    (hs : D7Q.succ (succEnc (RH := RH) drop iss rq) w ρ (drop η) h j i s) : EncAt iss rq w ρ η j i s := by
  obtain ⟨w', ρ', η', j', hd, hp, he⟩ := hs
  obtain ⟨rfl, hag⟩ := lpPre_eq_agree hp
  exact hloc w w' ρ ρ' η η' j' (fun k hk => ⟨(hag k hk).1.symm, (hag k hk).2.symm⟩) hd.symm i s he

/-- **SuccMeas for the canonical predicate** (**proved**): if the forgotten coordinates are refilled by countably
many measurable maps and the encoded-issued events are measurable, every success event is measurable. -/
theorem measurableSet_succEnc [MeasurableSpace Ω] [Fintype (Word d t)] {Z : Type} [Countable Z]
    (fill : Ω → Z → Ω) (hfm : ∀ z, Measurable fun η => fill η z) (hfd : ∀ η z, drop (fill η z) = drop η)
    (hfs : ∀ η η', drop η' = drop η → ∃ z, η' = fill η z)
    (hE : ∀ w ρ j i s, MeasurableSet {η | EncAt iss rq w ρ η j i s}) (h : RH) (w : Word d t)
    (ρ : Fin t → Fin m) (j : Fin t) (i : Fin (4 + 4)) (s : List (Fin (d + 2))) :
    MeasurableSet {η | D7Q.succ (succEnc (RH := RH) drop iss rq) w ρ (drop η) h j i s} := by
  have hset : {η | D7Q.succ (succEnc (RH := RH) drop iss rq) w ρ (drop η) h j i s} =
      ⋃ (w' : Word d t), ⋃ (ρ' : Fin t → Fin m), ⋃ (j' : Fin t), ⋃ (z : Z),
        ({_η | Vals2.lpPre w' ρ' ((j' : ℕ) + 1) = Vals2.lpPre w ρ ((j : ℕ) + 1)} ∩
          (fun η => fill η z) ⁻¹' {η | EncAt iss rq w' ρ' η j' i s}) := by
    ext η
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · rintro ⟨w', ρ', η', j', hd, hp, he⟩
      obtain ⟨z, rfl⟩ := hfs η η' hd
      exact ⟨w', ρ', j', z, hp, he⟩
    · rintro ⟨w', ρ', j', z, hp, he⟩
      exact ⟨w', ρ', fill η z, j', hfd η z, hp, he⟩
  rw [hset]
  refine MeasurableSet.iUnion fun w' => MeasurableSet.iUnion fun ρ' => MeasurableSet.iUnion fun j' =>
    MeasurableSet.iUnion fun z => (MeasurableSet.const _).inter (hfm z (hE w' ρ' j' i s))

end Local

/-! ## 5. Nondegenerate encodings, and a non-vacuity witness (review round, finding 5) -/

section NonDeg

variable {d m t Qlen : ℕ} {Ω Cl : Type} [DecidableEq Cl]
  (iss : Word d t → (Fin t → Fin m) → Ω → Finset Cl)
  (rq : Word d t → (Fin t → Fin m) → Ω → RD4L.ReqDatum Cl t Qlen d)

/-- **Nondegenerate encodings** (interface; review round of `reports/D7-design.md`, finding 5): at `Qlen ≥ 1`
the canonical string of a nonempty issued set has a nonempty first piece. This excludes the all-separator
encodings (allowed by `ReqDatumOK0` clause 2), under which `EncAt` never holds and `succEnc ≡ False`. -/
def EncNonDeg : Prop :=
  1 ≤ Qlen → ∀ (w : Word d t) (ρ : Fin t → Fin m) (η : Ω) (j : Fin t) (i : Fin (4 + 4)) (S : Finset Cl)
    (x : ReqLab Qlen d), S ⊆ (rq w ρ η).at (iss w ρ η) j i → S.Nonempty → (rq w ρ η).enc j i S = some x →
    firstPiece (List.ofFn x.2) ≠ []

/-- **Encoded issued sets succeed** (**proved**): under `EncNonDeg`, the first piece of the string of a nonempty
encoded issued set is an encoded issued piece. -/
theorem encAt_firstPiece (hnd : EncNonDeg iss rq) (hQ : 1 ≤ Qlen) {w : Word d t} {ρ : Fin t → Fin m} {η : Ω}
    {j : Fin t} {i : Fin (4 + 4)} {S : Finset Cl} {x : ReqLab Qlen d}
    (hS : S ⊆ (rq w ρ η).at (iss w ρ η) j i) (hne : S.Nonempty) (he : (rq w ρ η).enc j i S = some x) :
    EncAt iss rq w ρ η j i (firstPiece (List.ofFn x.2)) :=
  ⟨S, hS, hne, x, he, hnd hQ w ρ η j i S x hS hne he, firstPiece_mem_splitOn _⟩

/-- The one-letter request string `[0]` (`0` is not the separator `d+1`). -/
def oneLab (hQ : 1 ≤ Qlen) : ReqLab Qlen d := ⟨⟨1, by omega⟩, fun _ => 0⟩

theorem firstPiece_oneLab (hQ : 1 ≤ Qlen) : firstPiece (List.ofFn (oneLab (d := d) hQ).2) = [0] := by
  have h0 : ((0 : Fin (d + 2)) != Fin.last (d + 1)) = true := by
    simp [Fin.ext_iff]
  simp [oneLab, firstPiece, List.ofFn_succ, h0]

/-- **The witness request datum**: a fixed site map and the string `[0]` for every set. -/
def rqOne (st : Cl → Option (Fin t × Fin (4 + 4))) (hQ : 1 ≤ Qlen) :
    Word d t → (Fin t → Fin m) → Ω → RD4L.ReqDatum Cl t Qlen d :=
  fun _ _ _ => ⟨st, fun _ _ _ => some (oneLab hQ)⟩

/-- `rqOne` is nondegenerate, for every issued-cluster map (**proved**). -/
theorem encNonDeg_rqOne (st : Cl → Option (Fin t × Fin (4 + 4))) (hQ : 1 ≤ Qlen) :
    EncNonDeg (m := m) (Ω := Ω) iss (rqOne st hQ) := by
  intro _ w ρ η j i S x _ _ he
  simp only [rqOne, Option.some.injEq] at he
  subst he
  rw [firstPiece_oneLab]
  exact List.cons_ne_nil _ _

/-- `rqOne` is local whenever the issued clusters depend on the hidden data only through `drop` (**proved**). -/
theorem encLocal_rqOne {Hd0 : Type} (drop : Ω → Hd0) (I : Hd0 → Finset Cl)
    (st : Cl → Option (Fin t × Fin (4 + 4))) (hQ : 1 ≤ Qlen) :
    EncLocal (d := d) (m := m) drop (fun _ _ η => I (drop η)) (rqOne st hQ) := by
  intro w w' ρ ρ' η η' j _ hd i s ⟨S, hS, hne, x, hx, hp⟩
  refine ⟨S, ?_, hne, x, hx, hp⟩
  simpa only [rqOne, hd] using hS

/-- Every issued cluster gives an encoded issued piece `[0]` under `rqOne` (**proved**): the success predicate is
not identically false when clusters are issued. -/
theorem encAt_rqOne (st : Cl → Option (Fin t × Fin (4 + 4))) (hQ : 1 ≤ Qlen) {w : Word d t}
    {ρ : Fin t → Fin m} {η : Ω} {j : Fin t} {i : Fin (4 + 4)} {c : Cl} (hc : c ∈ iss w ρ η)
    (hst : st c = some (j, i)) : EncAt iss (rqOne st hQ) w ρ η j i [0] := by
  refine ⟨{c}, ?_, Finset.singleton_nonempty c, oneLab hQ, rfl, ?_⟩
  · intro c' hc'
    rw [Finset.mem_singleton] at hc'
    rw [hc']
    change c ∈ (iss w ρ η).filter (fun c => st c = some (j, i))
    exact Finset.mem_filter.mpr ⟨hc, hst⟩
  · refine ⟨List.cons_ne_nil _ _, ?_⟩
    have := firstPiece_mem_splitOn (List.ofFn (oneLab (d := d) hQ).2)
    rwa [firstPiece_oneLab] at this

/-- **A joint hit is attainable** (**proved**): under `rqOne`, at a departure where every trial `i` has an issued
cluster sited at `(j, i)`, the all-`[0]` label tuple is a hit of `succEnc`. -/
theorem hitb_rqOne {Hd0 RH : Type} (drop : Ω → Hd0) (st : Cl → Option (Fin t × Fin (4 + 4))) (hQ : 1 ≤ Qlen)
    {w : Word d t} {ρ : Fin t → Fin m} {η : Ω} {j : Fin t} (h : RH)
    (hall : ∀ i, ∃ c ∈ iss w ρ η, st c = some (j, i)) :
    D7Q.hitb (succEnc (RH := RH) drop iss (rqOne st hQ)) Qlen w ρ (drop η) h j (fun _ => oneLab hQ) := by
  refine hitb_of_encAt drop iss _ h ⟨0, by rw [firstPiece_oneLab]; exact List.cons_ne_nil _ _⟩ ?_
  intro i s ⟨hs0, hs⟩
  obtain ⟨c, hc, hst⟩ := hall i
  have hsplit : (List.ofFn (oneLab (d := d) hQ).2).splitOn (Fin.last (d + 1)) = [[0]] := by
    have h0 : ((0 : Fin (d + 2)) == Fin.last (d + 1)) = false := by
      simp [Fin.ext_iff]
    have hof : List.ofFn (oneLab (d := d) hQ).2 = [0] := by simp [oneLab]
    rw [hof]
    unfold List.splitOn
    rw [List.splitOnP_cons_eq_if_modifyHead, List.splitOnP_nil]
    simp [h0]
  rw [hsplit, List.mem_singleton] at hs
  subst hs
  exact encAt_rqOne iss st hQ hc hst

end NonDeg

/-- **No hits at `Qlen = 0`** (**proved**): every request string has length `0`, so no trial has a nonempty first
piece and `D7Q.hitb` fails for every success predicate. Consequence (design report §5, R-Q0b): at `Qlen = 0`,
`FieldNormQ` makes every request matrix a contraction along every path. -/
theorem hitb_false_Qlen0 {d m t : ℕ} {Hd RH : Type}
    (succP : Hd → RH → List (Letter d × Fin m) → Fin (4 + 4) → List (Fin (d + 2)) → Prop)
    (w : Word d t) (ρ : Fin t → Fin m) (η : Hd) (h : RH) (j : Fin t) (x : Fin (4 + 4) → ReqLab 0 d) :
    ¬ D7Q.hitb succP 0 w ρ η h j x := by
  rintro ⟨⟨i, hi⟩, -, -⟩
  apply hi
  have h0 : ((x i).1 : ℕ) = 0 := by have := (x i).1.2; omega
  have hnil : List.ofFn (x i).2 = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_ofFn]; exact h0)
  rw [hnil]
  rfl

end CritFPTAS.SC.Words.Succ
