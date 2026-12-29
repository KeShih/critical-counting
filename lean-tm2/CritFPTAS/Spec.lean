import CritFPTAS.PartitionFunction
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Computability.Encoding

/-!
# The target theorem: a deterministic FPTAS at the critical activity (top-level specification)

This file states — and does **not** prove — the theorem the whole development aims at. It uses
Mathlib's Turing-machine notion `TM2ComputableInPolyTime`, so "deterministic algorithm with running
time polynomial in `n` and `1/ε`" is expressed in the standard machine model, not in an ad hoc cost
model.

Faithfulness decisions (criterion 4 of the project brief):
* **Input.** A graph on vertices `0,…,n-1` given by `n` (in unary) and an edge list (endpoints in
  binary), and the accuracy `ε = 1/m` with `m ≥ 1` in unary. Unary `n` and `m` make "polynomial in the
  input length" equivalent to "polynomial in `n` and `1/ε`" (an encoding of `n` in binary would make
  the target false for trivial reasons: the output `(1+λ)^n` has about `n` bits). Edges with an
  endpoint `≥ n` and loops are ignored.
* **Output.** A rational number, encoded by sign, numerator and denominator in binary. The encoding is
  proved injective (`outputEnc_injective`), so the machine cannot satisfy the statement by a
  degenerate output convention.
* **Guarantee.** For every admissible input (maximum degree at most `Δ`) the output `Ẑ` satisfies
  `|Ẑ / Z_G(λ_c) - 1| ≤ 1/m`, with `λ_c = d^d/(d-1)^{d+1}`, `d = Δ - 1`, and `Z_G` the hard-core
  partition function of `PartitionFunction.lean`.
* **Quantifiers.** `FPTAS Δ` asserts the existence, for the fixed `Δ`, of one machine and one
  polynomial; the polynomial may depend on `Δ`.
-/

namespace CritFPTAS

open Turing

/-- An input instance: `n` vertices, an edge list, and the accuracy parameter `m` (`ε = 1/m`). -/
structure FPTASInput where
  n : ℕ
  edges : List (ℕ × ℕ)
  m : ℕ

namespace FPTASInput

/-- The simple graph on `Fin n` described by the edge list (loops and out-of-range pairs ignored). -/
def graph (x : FPTASInput) : SimpleGraph (Fin x.n) :=
  SimpleGraph.fromRel fun i j => ((i : ℕ), (j : ℕ)) ∈ x.edges

theorem graph_adj (x : FPTASInput) (i j : Fin x.n) :
    x.graph.Adj i j ↔ i ≠ j ∧ (((i : ℕ), (j : ℕ)) ∈ x.edges ∨ ((j : ℕ), (i : ℕ)) ∈ x.edges) :=
  SimpleGraph.fromRel_adj _ _ _

instance graphDecidable (x : FPTASInput) : DecidableRel x.graph.Adj := fun i j =>
  decidable_of_iff _ (graph_adj x i j).symm

/-- Admissible inputs: every vertex has at most `Δ` neighbours. -/
def Admissible (Δ : ℕ) (x : FPTASInput) : Prop :=
  ∀ v : Fin x.n, (Finset.univ.filter (x.graph.Adj v)).card ≤ Δ

end FPTASInput

/-- Binary encoding of a natural number over Mathlib's standard alphabet `Γ'`. -/
def encNat (k : ℕ) : List Computability.Γ' := Computability.encodingNatΓ'.encode k

/-- Unary encoding over `Γ'`. -/
def encUnary (k : ℕ) : List Computability.Γ' := List.replicate k (Computability.Γ'.bit true)

/-- The input encoding: `1^n , ⟨a,b⟩⟨a,b⟩… , 1^m` with the edge endpoints in binary. -/
def inputEnc (x : FPTASInput) : List Computability.Γ' :=
  encUnary x.n ++ [Computability.Γ'.comma] ++
    (x.edges.flatMap fun e =>
      [Computability.Γ'.bra] ++ encNat e.1 ++ [Computability.Γ'.comma] ++ encNat e.2 ++
        [Computability.Γ'.ket]) ++
    [Computability.Γ'.comma] ++ encUnary x.m

/-- The output encoding of a rational: sign bit, numerator and denominator in binary. -/
def outputEnc (r : ℚ) : List Computability.Γ' :=
  [Computability.Γ'.bit (decide (r < 0))] ++ encNat r.num.natAbs ++ [Computability.Γ'.comma] ++
    encNat r.den

private lemma spec_comma_not_mem_encNat (k : ℕ) : Computability.Γ'.comma ∉ encNat k := by
  simp [encNat, Computability.encodingNatΓ', Computability.inclusionBoolΓ']

private lemma spec_split {α : Type*} (x : α) :
    ∀ (l₁ l₁' l₂ l₂' : List α), x ∉ l₁ → x ∉ l₁' → l₁ ++ x :: l₂ = l₁' ++ x :: l₂' →
      l₁ = l₁' ∧ l₂ = l₂'
  | [], [], _, _, _, _, h => by simpa using h
  | [], b :: l₁', _, _, _, h', h => by
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd (h.1 ▸ List.mem_cons_self) h'
  | a :: l₁, [], _, _, h, _, h' => by
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h'
      exact absurd (h'.1 ▸ List.mem_cons_self) h
  | a :: l₁, b :: l₁', l₂, l₂', h, h', heq => by
      simp only [List.cons_append, List.cons.injEq] at heq
      obtain ⟨hab, hrest⟩ := heq
      have := spec_split x l₁ l₁' l₂ l₂' (fun hm => h (List.mem_cons_of_mem _ hm))
        (fun hm => h' (List.mem_cons_of_mem _ hm)) hrest
      exact ⟨by rw [hab, this.1], this.2⟩

/-- The output encoding is injective (no degenerate output convention). -/
theorem outputEnc_injective : Function.Injective outputEnc := by
  intro r r' h
  have h1 := congrArg List.head? h
  have h2 := congrArg List.tail h
  simp only [outputEnc, List.cons_append, List.head?_cons,
    List.tail_cons, Option.some.injEq, Computability.Γ'.bit.injEq] at h1 h2
  have hs : (r < 0 ↔ r' < 0) := by simpa using h1
  obtain ⟨hnum, hden⟩ := spec_split Computability.Γ'.comma _ _ _ _
    (spec_comma_not_mem_encNat _) (spec_comma_not_mem_encNat _) (by simpa using h2)
  have hinj := Computability.encodingNatΓ'.encode_injective
  have hn : r.num.natAbs = r'.num.natAbs := hinj hnum
  have hd : r.den = r'.den := hinj hden
  have hnum' : r.num = r'.num := by
    rcases lt_or_ge r 0 with hr | hr
    · have h1 : r.num < 0 := Rat.num_neg.2 hr
      have h2 : r'.num < 0 := Rat.num_neg.2 (hs.1 hr)
      omega
    · have h1 : 0 ≤ r.num := Rat.num_nonneg.2 hr
      have h2 : 0 ≤ r'.num := Rat.num_nonneg.2 (not_lt.1 fun h => (not_lt.2 hr) (hs.2 h))
      omega
  exact Rat.ext hnum' hd

/-- **The target.** For the fixed maximum degree `Δ` there is a Turing machine computing, in time
polynomial in the input length (hence in `n` and `1/ε`), a rational `Ẑ` with
`|Ẑ / Z_G(λ_c) - 1| ≤ 1/m` on every admissible input with `m ≥ 1`. -/
def FPTAS (Δ : ℕ) : Prop :=
  ∃ f : FPTASInput → ℚ, Nonempty (TM2ComputableInPolyTime inputEnc outputEnc f) ∧
    ∀ x : FPTASInput, x.Admissible Δ → 1 ≤ x.m →
      |((f x : ℚ) : ℝ) / Z x.graph (lamc (Δ - 1)) Finset.univ - 1| ≤ 1 / (x.m : ℝ)

/-! ## Specification audit: canonical inputs, injectivity, input length, accuracy conversion -/

/-- **The ultimate target proposition** of the project. -/
def UltimateTarget : Prop := ∀ Δ : ℕ, 3 ≤ Δ → FPTAS Δ

namespace FPTASInput

/-- Canonical inputs: valid endpoints, canonical orientation `a < b`, no duplicate edges. -/
def Canonical (x : FPTASInput) : Prop :=
  (∀ e ∈ x.edges, e.1 < e.2 ∧ e.2 < x.n) ∧ x.edges.Nodup

/-- The canonical encoding of a graph on `Fin n` with accuracy parameter `m`. -/
noncomputable def ofGraph (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (m : ℕ) : FPTASInput where
  n := n
  edges := ((Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ G.Adj p.1 p.2).toList).map
    fun p => ((p.1 : ℕ), (p.2 : ℕ))
  m := m

/-- Every finite simple graph on `Fin n` has a canonical encoding describing exactly it. -/
theorem ofGraph_spec (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (m : ℕ) :
    (ofGraph n G m).Canonical ∧ (ofGraph n G m).graph = G ∧ (ofGraph n G m).m = m := by
  have hmem : ∀ a b : ℕ, (a, b) ∈ (ofGraph n G m).edges ↔
      ∃ i j : Fin n, i < j ∧ G.Adj i j ∧ (i : ℕ) = a ∧ (j : ℕ) = b := by
    intro a b
    simp only [ofGraph, List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
      true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨i, j⟩, ⟨hij, hadj⟩, ha, hb⟩; exact ⟨i, j, hij, hadj, ha, hb⟩
    · rintro ⟨i, j, hij, hadj, ha, hb⟩; exact ⟨⟨i, j⟩, ⟨hij, hadj⟩, ha, hb⟩
  refine ⟨⟨?_, ?_⟩, ?_, rfl⟩
  · rintro ⟨a, b⟩ he
    obtain ⟨i, j, hij, _, rfl, rfl⟩ := (hmem a b).1 he
    exact ⟨hij, j.isLt⟩
  · refine List.Nodup.map ?_ (Finset.nodup_toList _)
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    simp only [Prod.mk.injEq] at h
    rw [Fin.ext h.1, Fin.ext h.2]
  · ext i j
    rw [graph_adj]
    have h1 : ((i : ℕ), (j : ℕ)) ∈ (ofGraph n G m).edges ↔ i < j ∧ G.Adj i j := by
      rw [hmem]
      constructor
      · rintro ⟨i', j', hij, hadj, hi, hj⟩
        rw [← Fin.ext hi, ← Fin.ext hj]; exact ⟨hij, hadj⟩
      · rintro ⟨hij, hadj⟩; exact ⟨i, j, hij, hadj, rfl, rfl⟩
    have h2 : ((j : ℕ), (i : ℕ)) ∈ (ofGraph n G m).edges ↔ j < i ∧ G.Adj j i := by
      rw [hmem]
      constructor
      · rintro ⟨i', j', hij, hadj, hi, hj⟩
        rw [← Fin.ext hi, ← Fin.ext hj]; exact ⟨hij, hadj⟩
      · rintro ⟨hij, hadj⟩; exact ⟨j, i, hij, hadj, rfl, rfl⟩
    rw [h1, h2]
    constructor
    · rintro ⟨_, (⟨_, h⟩ | ⟨_, h⟩)⟩
      · exact h
      · exact h.symm
    · intro h
      refine ⟨G.ne_of_adj h, ?_⟩
      rcases lt_or_gt_of_ne (G.ne_of_adj h) with hl | hl
      · exact Or.inl ⟨hl, h⟩
      · exact Or.inr ⟨hl, h.symm⟩

end FPTASInput


private lemma spec_encodePosNum_length (p : PosNum) :
    (Computability.encodePosNum p).length ≤ (p : ℕ) := by
  induction p with
  | one => simp [Computability.encodePosNum]
  | bit1 p ih =>
    simp only [Computability.encodePosNum, List.length_cons, PosNum.cast_bit1]
    have := (PosNum.one_le_cast p : (1 : ℕ) ≤ p); omega
  | bit0 p ih =>
    simp only [Computability.encodePosNum, List.length_cons, PosNum.cast_bit0]
    have := (PosNum.one_le_cast p : (1 : ℕ) ≤ p); omega

private lemma spec_encNat_length (k : ℕ) : (encNat k).length ≤ k := by
  simp only [encNat, Computability.encodingNatΓ', List.length_map, Computability.encodeNat]
  rcases h : (k : Num) with _ | p
  · simp [Computability.encodeNum]
  · simp only [Computability.encodeNum]
    have hk : (p : ℕ) = k := by
      have := Num.to_of_nat k; rw [h, Num.cast_pos] at this; exact this
    have := spec_encodePosNum_length p
    rw [hk] at this; exact this

private lemma spec_not_mem_encNat (k : ℕ) {c : Computability.Γ'} (hc : ∀ b, c ≠ Computability.Γ'.bit b) :
    c ∉ encNat k := by
  simp only [encNat, Computability.encodingNatΓ', List.mem_map, not_exists, not_and]
  intro b _ hb; exact hc b (by rw [← hb]; rfl)

private lemma spec_not_mem_encUnary (k : ℕ) {c : Computability.Γ'} (hc : c ≠ Computability.Γ'.bit true) :
    c ∉ encUnary k := by
  simp [encUnary, List.mem_replicate, hc]

/-- Encoding of one edge block. -/
private def spec_block (e : ℕ × ℕ) : List Computability.Γ' :=
  [Computability.Γ'.bra] ++ encNat e.1 ++ [Computability.Γ'.comma] ++ encNat e.2 ++
    [Computability.Γ'.ket]

private lemma spec_block_cancel (e e' : ℕ × ℕ) (r r' : List Computability.Γ')
    (h : spec_block e ++ r = spec_block e' ++ r') : e = e' ∧ r = r' := by
  simp only [spec_block, List.cons_append, List.append_assoc,
    List.cons.injEq, true_and] at h
  obtain ⟨h1, h2⟩ := spec_split Computability.Γ'.comma _ _ _ _
    (spec_not_mem_encNat _ (by intro b; simp)) (spec_not_mem_encNat _ (by intro b; simp)) h
  obtain ⟨h3, h4⟩ := spec_split Computability.Γ'.ket _ _ _ _
    (spec_not_mem_encNat _ (by intro b; simp)) (spec_not_mem_encNat _ (by intro b; simp))
    (by simpa using h2)
  have hinj := Computability.encodingNatΓ'.encode_injective
  exact ⟨Prod.ext (hinj h1) (hinj h3), h4⟩

private lemma spec_blocks_injective : ∀ (l l' : List (ℕ × ℕ)),
    l.flatMap spec_block = l'.flatMap spec_block → l = l'
  | [], [], _ => rfl
  | [], e :: l', h => by simp [spec_block] at h
  | e :: l, [], h => by simp [spec_block] at h
  | e :: l, e' :: l', h => by
      simp only [List.flatMap_cons] at h
      obtain ⟨he, hl⟩ := spec_block_cancel e e' _ _ h
      rw [he, spec_blocks_injective l l' hl]

private lemma spec_comma_not_mem_blocks (l : List (ℕ × ℕ)) :
    ∀ c ∈ l.flatMap spec_block, c ≠ Computability.Γ'.bit true ∨ True := fun _ _ => Or.inr trivial

/-- The input encoding is injective. -/
theorem inputEnc_injective : Function.Injective inputEnc := by
  intro x x' h
  have hform : ∀ y : FPTASInput, inputEnc y =
      encUnary y.n ++ Computability.Γ'.comma ::
        (y.edges.flatMap spec_block ++ Computability.Γ'.comma :: encUnary y.m) := by
    intro y
    simp only [inputEnc]
    rw [show (fun e : ℕ × ℕ => [Computability.Γ'.bra] ++ encNat e.1 ++ [Computability.Γ'.comma] ++
      encNat e.2 ++ [Computability.Γ'.ket]) = spec_block from rfl]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [hform, hform] at h
  obtain ⟨hn, hrest⟩ := spec_split Computability.Γ'.comma _ _ _ _
    (spec_not_mem_encUnary _ (by simp)) (spec_not_mem_encUnary _ (by simp)) h
  -- the last comma separates the unary `m`
  have hrev := congrArg List.reverse hrest
  simp only [List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append] at hrev
  obtain ⟨hm, hedges⟩ := spec_split Computability.Γ'.comma _ _ _ _
    (by rw [List.mem_reverse]; exact spec_not_mem_encUnary _ (by simp))
    (by rw [List.mem_reverse]; exact spec_not_mem_encUnary _ (by simp)) hrev
  have hn' : x.n = x'.n := by
    have := congrArg List.length hn; simpa [encUnary] using this
  have hm' : x.m = x'.m := by
    have := congrArg List.length hm; simpa [encUnary] using this
  have he : x.edges = x'.edges :=
    spec_blocks_injective _ _ (List.reverse_injective hedges)
  cases x; cases x'; simp_all

/-- Lower bound on the input length: at least `n + m`. -/
theorem inputEnc_length_ge (x : FPTASInput) : x.n + x.m ≤ (inputEnc x).length := by
  simp only [inputEnc, encUnary, List.length_append, List.length_replicate, List.length_singleton]
  omega

/-- Upper bound on the input length of canonical inputs, polynomial in `n` and `m`. -/
theorem inputEnc_length_le (x : FPTASInput) (hx : x.Canonical) :
    (inputEnc x).length ≤ x.n + x.m + 2 + x.n ^ 2 * (2 * x.n + 3) := by
  obtain ⟨hval, hnd⟩ := hx
  have hblock : ∀ e ∈ x.edges, (spec_block e).length ≤ 2 * x.n + 3 := by
    intro e he
    have h1 := spec_encNat_length e.1
    have h2 := spec_encNat_length e.2
    have := hval e he
    simp only [spec_block, List.length_append, List.length_singleton]
    omega
  have hsum : (x.edges.flatMap spec_block).length ≤ x.edges.length * (2 * x.n + 3) := by
    rw [List.length_flatMap]
    have : ∀ k ∈ x.edges.map (fun e => (spec_block e).length), k ≤ 2 * x.n + 3 := by
      intro k hk
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hk
      exact hblock e he
    simpa using List.sum_le_card_nsmul _ _ this
  have hcard : x.edges.length ≤ x.n ^ 2 := by
    rw [← List.toFinset_card_of_nodup hnd]
    have hsub : x.edges.toFinset ⊆ Finset.range x.n ×ˢ Finset.range x.n := by
      intro e he
      rw [List.mem_toFinset] at he
      have := hval e he
      simp only [Finset.mem_product, Finset.mem_range]
      omega
    calc x.edges.toFinset.card ≤ (Finset.range x.n ×ˢ Finset.range x.n).card := Finset.card_le_card hsub
      _ = x.n ^ 2 := by simp [sq]
  have hform : inputEnc x =
      encUnary x.n ++ Computability.Γ'.comma ::
        (x.edges.flatMap spec_block ++ Computability.Γ'.comma :: encUnary x.m) := by
    simp only [inputEnc]
    rw [show (fun e : ℕ × ℕ => [Computability.Γ'.bra] ++ encNat e.1 ++ [Computability.Γ'.comma] ++
      encNat e.2 ++ [Computability.Γ'.ket]) = spec_block from rfl]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [hform]
  simp only [List.length_append, List.length_cons, encUnary, List.length_replicate]
  have : x.edges.length * (2 * x.n + 3) ≤ x.n ^ 2 * (2 * x.n + 3) := Nat.mul_le_mul_right _ hcard
  omega

/-- **Input-length equivalence for the time bound.** A polynomial-time machine (polynomial in the
input length) runs on every canonical input in time bounded by a polynomial in `n` and `m`. -/
theorem time_le_of_canonical {f : FPTASInput → ℚ} (h : TM2ComputableInPolyTime inputEnc outputEnc f)
    (x : FPTASInput) (hx : x.Canonical) :
    (h.outputsFun x).steps ≤ h.time.eval (x.n + x.m + 2 + x.n ^ 2 * (2 * x.n + 3)) := by
  have hmono : ∀ (p : Polynomial ℕ) {a b : ℕ}, a ≤ b → p.eval a ≤ p.eval b := by
    intro p a b hab
    rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
    exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab i)
  have hsteps := (h.outputsFun x).steps_le_m
  have hlen := inputEnc_length_le x hx
  exact hsteps.trans (hmono _ hlen)

/-- Accuracy conversion: for rational `ε ∈ (0,1]`, `m = ⌈1/ε⌉` satisfies `1 ≤ m`, `1/m ≤ ε`
and `m ≤ 1/ε + 1`. -/
theorem accuracy_conversion {ε : ℚ} (h0 : 0 < ε) (h1 : ε ≤ 1) :
    1 ≤ ⌈1 / ε⌉₊ ∧ (1 : ℝ) / (⌈1 / ε⌉₊ : ℝ) ≤ (ε : ℝ) ∧ (⌈1 / ε⌉₊ : ℚ) ≤ 1 / ε + 1 := by
  have hpos : (0 : ℚ) < 1 / ε := by positivity
  have hceil : 1 / ε ≤ (⌈1 / ε⌉₊ : ℚ) := Nat.le_ceil _
  refine ⟨Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 hpos).ne', ?_, (Nat.ceil_lt_add_one hpos.le).le⟩
  have hceilR : ((1 / ε : ℚ) : ℝ) ≤ ((⌈1 / ε⌉₊ : ℕ) : ℝ) := by exact_mod_cast hceil
  have hεR : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast h0
  push_cast at hceilR
  have hmpos : (0 : ℝ) < ((⌈1 / ε⌉₊ : ℕ) : ℝ) := lt_of_lt_of_le (by positivity) hceilR
  rw [div_le_iff₀ hmpos]
  rw [div_le_iff₀ hεR] at hceilR
  linarith

/-- **Relative-error form.** An FPTAS in the sense of `FPTAS Δ` gives, for every graph of maximum
degree at most `Δ` and every rational `ε ∈ (0,1]`, relative error at most `ε` on the canonical
input with `m = ⌈1/ε⌉`, in time polynomial in `n` and `1/ε`. -/
theorem FPTAS.relative_error {Δ : ℕ} (hF : FPTAS Δ) :
    ∃ f : FPTASInput → ℚ, ∃ h : TM2ComputableInPolyTime inputEnc outputEnc f,
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        (∀ v, (Finset.univ.filter (G.Adj v)).card ≤ Δ) →
        ∀ ε : ℚ, 0 < ε → ε ≤ 1 →
          |((f (FPTASInput.ofGraph n G ⌈1 / ε⌉₊) : ℚ) : ℝ) / Z G (lamc (Δ - 1)) Finset.univ - 1|
              ≤ (ε : ℝ) ∧
          (h.outputsFun (FPTASInput.ofGraph n G ⌈1 / ε⌉₊)).steps ≤
            h.time.eval (n + ⌈1 / ε⌉₊ + 2 + n ^ 2 * (2 * n + 3)) := by
  obtain ⟨f, ⟨h⟩, hguar⟩ := hF
  refine ⟨f, h, ?_⟩
  intro n G _ hdeg ε hε0 hε1
  obtain ⟨hm1, hmε, _⟩ := accuracy_conversion hε0 hε1
  obtain ⟨hcan, hgraph, hmx⟩ := FPTASInput.ofGraph_spec n G ⌈1 / ε⌉₊
  refine ⟨?_, time_le_of_canonical h _ hcan⟩
  -- instance-independence of `Z` and of the degree filter along `x.graph = G`
  have hZeq : ∀ (H : SimpleGraph (Fin n)) (i : DecidableRel H.Adj), H = G →
      @Z (Fin n) H i (lamc (Δ - 1)) Finset.univ = Z G (lamc (Δ - 1)) Finset.univ := by
    intro H i hH; subst hH; congr
  have hdegeq : ∀ (H : SimpleGraph (Fin n)) (i : DecidableRel H.Adj), H = G → ∀ v,
      (@Finset.filter _ (H.Adj v) (i v) Finset.univ).card =
        (Finset.univ.filter (G.Adj v)).card := by
    intro H i hH v; subst hH; congr
  have hadm : (FPTASInput.ofGraph n G ⌈1 / ε⌉₊).Admissible Δ := fun v =>
    (hdegeq _ (FPTASInput.graphDecidable (FPTASInput.ofGraph n G ⌈1 / ε⌉₊)) hgraph v).le.trans
      (hdeg v)
  have hg := hguar _ hadm (by rw [hmx]; exact hm1)
  have hZ := hZeq _ (FPTASInput.graphDecidable (FPTASInput.ofGraph n G ⌈1 / ε⌉₊)) hgraph
  rw [hmx] at hg
  calc |((f (FPTASInput.ofGraph n G ⌈1 / ε⌉₊) : ℚ) : ℝ) / Z G (lamc (Δ - 1)) Finset.univ - 1|
      = |((f (FPTASInput.ofGraph n G ⌈1 / ε⌉₊) : ℚ) : ℝ) /
          Z (FPTASInput.ofGraph n G ⌈1 / ε⌉₊).graph (lamc (Δ - 1)) Finset.univ - 1| := by
        rw [← hZ]; rfl
    _ ≤ 1 / (⌈1 / ε⌉₊ : ℝ) := hg
    _ ≤ ε := hmε

end CritFPTAS
