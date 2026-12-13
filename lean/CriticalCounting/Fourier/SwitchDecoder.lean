import CriticalCounting.Fourier.BooleanTail

namespace CriticalCounting.Fourier.Switch

abbrev Partial (n : ℕ) := Fin n → Option Bool
abbrev Clause (n : ℕ) := List (Literal n)
abbrev Formula (n : ℕ) := List (Clause n)

def Extends {n : ℕ} (r t : Partial n) : Prop :=
  ∀ i b, r i = some b → t i = some b

def ClauseTrue {n : ℕ} (r : Partial n) (c : Clause n) : Prop :=
  ∃ l ∈ c, r l.1 = some l.2

def ClauseFalse {n : ℕ} (r : Partial n) (c : Clause n) : Prop :=
  ∀ l ∈ c, r l.1 = some (!l.2)

theorem ClauseTrue.mono {n : ℕ} {r t : Partial n} {c : Clause n}
    (h : ClauseTrue r c) (he : Extends r t) : ClauseTrue t c := by
  obtain ⟨l, hl, hv⟩ := h
  exact ⟨l, hl, he l.1 l.2 hv⟩

theorem ClauseTrue.not_false {n : ℕ} {r : Partial n} {c : Clause n}
    (h : ClauseTrue r c) : ¬ ClauseFalse r c := by
  intro hf
  obtain ⟨l, hl, hv⟩ := h
  have eq := hv.symm.trans (hf l hl)
  cases l with
  | mk i b => cases b <;> simp at eq

noncomputable def firstFalse {n : ℕ} (r : Partial n) : Formula n → Option (Clause n)
  | [] => none
  | c :: cs => by
    classical
    exact if ClauseFalse r c then some c else firstFalse r cs

theorem firstFalse_at {n : ℕ} (r : Partial n) (pre post : Formula n) (c : Clause n)
    (hpre : ∀ d ∈ pre, ClauseTrue r d) (hc : ClauseFalse r c) :
    firstFalse r (pre ++ c :: post) = some c := by
  classical
  induction pre with
  | nil => simp [firstFalse, hc]
  | cons d pre ih =>
    simp only [List.cons_append, firstFalse, if_neg (hpre d List.mem_cons_self).not_false]
    exact ih (fun e he => hpre e (List.mem_cons_of_mem d he))

/-- Local inverse invariant for the canonical switching encoder. Previously
satisfied clauses remain satisfied in the decoder state. If the current
clause's still-free literals are assigned their falsifying bits, that state
identifies the pivot as its first fully false clause. No width bound enters
this local statement. -/
theorem decoder_identifies_pivot {n : ℕ} (r t : Partial n)
    (pre post : Formula n) (c : Clause n) (he : Extends r t)
    (hpre : ∀ d ∈ pre, ClauseTrue r d) (hcur : ¬ ClauseTrue r c)
    (hfree : ∀ l ∈ c, r l.1 = none → t l.1 = some (!l.2)) :
    firstFalse t (pre ++ c :: post) = some c := by
  apply firstFalse_at
  · exact fun d hd => (hpre d hd).mono he
  · intro l hl
    cases hr : r l.1 with
    | none => exact hfree l hl hr
    | some b =>
      have hb : b ≠ l.2 := fun eq => hcur ⟨l, hl, by rw [hr, eq]⟩
      have hb' : b = !l.2 := by
        cases b <;> cases h : l.2 <;> simp_all
      exact (he l.1 b hr).trans (congrArg some hb')


abbrev Batch := List (Nat × Bool)
abbrev Patch (n : ℕ) := List (Fin n × Bool)

def writePatch {n : ℕ} (r : Partial n) : Patch n → Partial n
  | [] => r
  | (i,b)::p => fun v => if v=i then some b else writePatch r p v

def readBatch {n : ℕ} (c : Clause n) : Batch → Option (Patch n)
  | [] => some []
  | (i,b)::s => do
    let l ← c[i]?
    let p ← readBatch c s
    pure ((l.1,b)::p)

noncomputable def decodePatches {n : ℕ} (F : Formula n) (t : Partial n) :
    List Batch → Option (List (Patch n))
  | [] => some []
  | b::bs => do
    let c ← firstFalse t F
    let p ← readBatch c b
    let ps ← decodePatches F (writePatch t p) bs
    pure (p::ps)

inductive DecTrace {n : ℕ} (F : Formula n) : Partial n → List Batch → List (Patch n) → Prop where
  | nil (t : Partial n) : DecTrace F t [] []
  | cons {t : Partial n} {b : Batch} {bs : List Batch} {p : Patch n}
      {ps : List (Patch n)} {c : Clause n}
      (hc : firstFalse t F = some c) (hr : readBatch c b = some p)
      (hrest : DecTrace F (writePatch t p) bs ps) : DecTrace F t (b::bs) (p::ps)

theorem DecTrace.decoded {n : ℕ} {F : Formula n} {t : Partial n} {bs : List Batch}
    {ps : List (Patch n)} (h : DecTrace F t bs ps) : decodePatches F t bs = some ps := by
  induction h with
  | nil => rfl
  | cons hc hr _ ih => simp [decodePatches, hc, hr, ih]

theorem DecTrace.unique {n : ℕ} {F : Formula n} {t : Partial n} {bs : List Batch}
    {ps qs : List (Patch n)} (h : DecTrace F t bs ps) (h' : DecTrace F t bs qs) : ps = qs :=
  Option.some.inj (h.decoded.symm.trans h'.decoded)


theorem writePatch_of_notMem {n : ℕ} (r : Partial n) (p : Patch n) (v : Fin n)
    (h : v ∉ p.map Prod.fst) : writePatch r p v = r v := by
  induction p with
  | nil => rfl
  | cons l p ih =>
    rcases l with ⟨i,b⟩
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [writePatch, if_neg h.1, ih h.2]

def erasePatches {n : ℕ} (t : Partial n) (ps : List (Patch n)) : Partial n :=
  fun v => if v ∈ ps.flatten.map Prod.fst then none else t v

noncomputable def decodeOriginal {n : ℕ} (F : Formula n) (t : Partial n) (bs : List Batch) :
    Option (Partial n) :=
  (decodePatches F t bs).map (erasePatches t)

theorem decodeOriginal_eq {n : ℕ} {F : Formula n} {r : Partial n}
    {replacements : Patch n} {bs : List Batch} {ps : List (Patch n)}
    (h : DecTrace F (writePatch r replacements) bs ps)
    (hs : ∀ v, v ∈ ps.flatten.map Prod.fst ↔ v ∈ replacements.map Prod.fst)
    (hf : ∀ v ∈ ps.flatten.map Prod.fst, r v = none) :
    decodeOriginal F (writePatch r replacements) bs = some r := by
  unfold decodeOriginal
  rw [h.decoded]
  apply congrArg some
  funext v
  unfold erasePatches
  by_cases hv : v ∈ ps.flatten.map Prod.fst
  · rw [if_pos hv, hf v hv]
  · have hq : v ∉ replacements.map Prod.fst := fun hq => hv ((hs v).2 hq)
    rw [if_neg hv, writePatch_of_notMem r replacements v hq]

end CriticalCounting.Fourier.Switch
