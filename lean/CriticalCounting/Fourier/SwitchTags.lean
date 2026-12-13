import CriticalCounting.Fourier.SwitchDecoder

namespace CriticalCounting.Fourier.Switch

abbrev Tag := Bool × Bool × Bool

def tagsBatch : Batch → List Tag
  | [] => []
  | (i,b)::bs => (i != 0,b,bs.isEmpty) :: tagsBatch bs

def tagsList (bs : List Batch) : List Tag := bs.flatMap tagsBatch

def untag : List Tag → List Batch
  | [] => []
  | (i,b,fin)::ts =>
    if fin then [(i.toNat,b)] :: untag ts
    else match untag ts with
      | [] => []
      | batch :: batches => ((i.toNat,b) :: batch) :: batches

theorem tagsBatch_length (b : Batch) : (tagsBatch b).length = b.length := by
  induction b with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨i,b⟩
    simp [tagsBatch, ih]

def recordSize (bs : List Batch) : ℕ := (bs.map List.length).sum

theorem tagsList_length (bs : List Batch) : (tagsList bs).length = recordSize bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp [tagsList, recordSize, tagsBatch_length] at ih ⊢

private theorem idx_decode (i : ℕ) (hi : i < 2) : (i != 0).toNat = i := by
  have h₂ : i = 0 ∨ i = 1 := by omega
  rcases h₂ with rfl | rfl <;> decide

theorem untag_batch (b : Batch) (r : List Tag) (hne : b ≠ [])
    (hi : ∀ p ∈ b, p.1 < 2) :
    untag (tagsBatch b ++ r) = b :: untag r := by
  induction b with
  | nil => contradiction
  | cons p b ih =>
    rcases p with ⟨i,x⟩
    have hidx := idx_decode i (hi (i,x) (by simp))
    cases b with
    | nil => simp [tagsBatch, untag, hidx]
    | cons y bs =>
      have hb := ih (by simp) (fun q hq => hi q (by simp [hq]))
      simp only [tagsBatch, List.isEmpty_cons, List.cons_append, untag, Bool.false_eq_true,
        if_false, hidx]
      change (match untag (tagsBatch (y::bs) ++ r) with
        | [] => []
        | z::zs => ((i,x)::z)::zs) = ((i,x)::y::bs)::untag r
      rw [hb]

def RecordsWellFormed (bs : List Batch) : Prop :=
  ∀ b ∈ bs, b ≠ [] ∧ ∀ p ∈ b, p.1 < 2

theorem untag_tagsList (bs : List Batch) (h : RecordsWellFormed bs) :
    untag (tagsList bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hb := h b (by simp)
    have hh : RecordsWellFormed bs := fun c hc => h c (by simp [hc])
    change untag (tagsBatch b ++ tagsList bs) = b::bs
    rw [untag_batch b _ hb.1 hb.2, ih hh]

def tagVector (l : ℕ) (bs : List Batch) (h : recordSize bs = l) : Fin l → Tag :=
  fun i => (tagsList bs).get ⟨i, by rw [tagsList_length, h]; exact i.isLt⟩

theorem tagVector_list (l : ℕ) (bs : List Batch) (h : recordSize bs = l) :
    List.ofFn (tagVector l bs h) = tagsList bs := by
  apply List.ext_get
  · simp [tagsList_length, h]
  · intro i h₁ h₂
    simp [tagVector]

theorem tagVector_inj (l : ℕ) (a b : List Batch) (ha : recordSize a = l)
    (hb : recordSize b = l) (hwa : RecordsWellFormed a) (hwb : RecordsWellFormed b)
    (h : tagVector l a ha = tagVector l b hb) : a = b := by
  have e : tagsList a = tagsList b := by
    simpa only [tagVector_list] using congrArg List.ofFn h
  rw [← untag_tagsList a hwa, ← untag_tagsList b hwb, e]

theorem tagVector_card (l : ℕ) : Fintype.card (Fin l → Tag) = 8^l := by
  simp [Tag, Fintype.card_pi]

end CriticalCounting.Fourier.Switch
