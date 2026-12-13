import CriticalCounting.Fourier.SwitchDecoder

namespace CriticalCounting.Fourier.Switch

def patchValue {n : ℕ} (p : Patch n) (v : Fin n) : Option Bool :=
  writePatch (fun _ => none) p v

theorem writePatch_eq {n : ℕ} (r : Partial n) (p : Patch n) (v : Fin n) :
    writePatch r p v = (patchValue p v).orElse (fun _ => r v) := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rcases a with ⟨i,b⟩
    by_cases h : v = i
    · simp [writePatch, patchValue, h]
    · simpa [writePatch, patchValue, h] using ih

theorem patchValue_none_iff {n : ℕ} (p : Patch n) (v : Fin n) :
    patchValue p v = none ↔ v ∉ p.map Prod.fst := by
  induction p with
  | nil => simp [patchValue, writePatch]
  | cons a p ih =>
    rcases a with ⟨i,b⟩
    by_cases h : v = i
    · simp [patchValue, writePatch, h]
    · simpa [patchValue, writePatch, h] using ih

theorem writePatch_append {n : ℕ} (r : Partial n) (p q : Patch n) :
    writePatch r (p ++ q) = writePatch (writePatch r q) p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rcases a with ⟨i,b⟩
    funext v
    simp [writePatch, congrFun ih v]

theorem writePatch_none {n : ℕ} {r : Partial n} {p : Patch n} {v : Fin n}
    (h : writePatch r p v = none) : patchValue p v = none ∧ r v = none := by
  rw [writePatch_eq] at h
  cases e : patchValue p v <;> simp_all

theorem writePatch_absorb {n : ℕ} (r : Partial n) (p q : Patch n)
    (h : ∀ v, patchValue p v = none → patchValue q v = none) :
    writePatch (writePatch r q) p = writePatch r p := by
  funext v
  rw [writePatch_eq (writePatch r q), writePatch_eq r p]
  cases hp : patchValue p v with
  | none => simp [writePatch_eq, h v hp]
  | some b => rfl

theorem writePatch_comm {n : ℕ} (r : Partial n) (p q : Patch n)
    (h : ∀ v, patchValue p v = none ∨ patchValue q v = none) :
    writePatch (writePatch r p) q = writePatch (writePatch r q) p := by
  funext v
  rcases h v with hv | hv <;> simp [writePatch_eq, hv]

inductive CertifiedTrace {n : ℕ} (F : Formula n) :
    Partial n → List Batch → List (Patch n) → List (Patch n) → Prop where
  | nil (r : Partial n) : CertifiedTrace F r [] [] []
  | cons {r : Partial n} {record : Batch} {records : List Batch}
      {p z : Patch n} {ps zs : List (Patch n)}
      {pre post : Formula n} {c : Clause n}
      (shape : F = pre ++ c :: post)
      (prior : ∀ d ∈ pre, ClauseTrue r d)
      (current : ¬ ClauseTrue r c)
      (read : readBatch c record = some p)
      (support : ∀ v, v ∈ p.map Prod.fst ↔ v ∈ z.map Prod.fst)
      (fresh : ∀ v ∈ z.map Prod.fst, r v = none)
      (falsify : ∀ l ∈ c, r l.1 = none → patchValue z l.1 = some (!l.2))
      (rest : CertifiedTrace F (writePatch r p) records ps zs) :
      CertifiedTrace F r (record :: records) (p :: ps) (z :: zs)

theorem CertifiedTrace.support {n : ℕ} {F : Formula n} {r : Partial n}
    {records : List Batch} {ps zs : List (Patch n)}
    (h : CertifiedTrace F r records ps zs) (v : Fin n) :
    v ∈ ps.flatten.map Prod.fst ↔ v ∈ zs.flatten.map Prod.fst := by
  induction h with
  | nil => simp
  | cons _ _ _ _ hs _ _ _ ih =>
    simp only [List.flatten_cons, List.map_append, List.mem_append, hs v, ih]

theorem CertifiedTrace.fresh {n : ℕ} {F : Formula n} {r : Partial n}
    {records : List Batch} {ps zs : List (Patch n)}
    (h : CertifiedTrace F r records ps zs) (v : Fin n) :
    v ∈ zs.flatten.map Prod.fst → r v = none := by
  induction h with
  | nil => simp
  | cons _ _ _ _ _ fresh _ _ ih =>
    simp only [List.flatten_cons, List.map_append, List.mem_append]
    rintro (hv | hv)
    · exact fresh v hv
    · exact (writePatch_none (ih hv)).2

theorem CertifiedTrace.replay {n : ℕ} {F : Formula n} {r : Partial n}
    {records : List Batch} {ps zs : List (Patch n)}
    (h : CertifiedTrace F r records ps zs) :
    DecTrace F (writePatch r zs.flatten) records ps := by
  induction h with
  | nil => exact DecTrace.nil _
  | @cons r record records p z ps zs pre post c shape prior current read hs hf hz rest ih =>
    rw [List.flatten_cons, writePatch_append]
    have pivot : firstFalse (writePatch (writePatch r zs.flatten) z) F = some c := by
      rw [shape]
      apply decoder_identifies_pivot r
      · intro v b hv
        have zNone : patchValue z v = none := (patchValue_none_iff z v).2
          (fun vm => by rw [hf v vm] at hv; contradiction)
        have zsNone : patchValue zs.flatten v = none :=
          (patchValue_none_iff zs.flatten v).2
            (fun vm => by
              have vv := (writePatch_none (rest.fresh v vm)).2
              rw [vv] at hv
              contradiction)
        simp [writePatch_eq, zNone, zsNone, hv]
      · exact prior
      · exact current
      · intro l hl hv
        rw [writePatch_eq, hz l hl hv]
        rfl
    refine DecTrace.cons pivot read ?_
    rw [writePatch_absorb (writePatch r zs.flatten) p z (fun v hv =>
          (patchValue_none_iff z v).2 (fun vm => (patchValue_none_iff p v).1 hv ((hs v).2 vm))),
        writePatch_comm r zs.flatten p (fun v => by
          by_cases hm : v ∈ zs.flatten.map Prod.fst
          · exact Or.inr (writePatch_none (rest.fresh v hm)).1
          · exact Or.inl ((patchValue_none_iff zs.flatten v).2 hm))]
    exact ih

theorem CertifiedTrace.leftInverse {n : ℕ} {F : Formula n} {r : Partial n}
    {records : List Batch} {ps zs : List (Patch n)}
    (h : CertifiedTrace F r records ps zs) :
    decodeOriginal F (writePatch r zs.flatten) records = some r :=
  decodeOriginal_eq h.replay h.support (fun v hv => h.fresh v ((h.support v).1 hv))

end CriticalCounting.Fourier.Switch
