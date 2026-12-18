import CriticalCounting.Walks.Prop31.Concrete8.Model

/-!
# Concrete8/Part: the Lemma 5.2 partition of a word and the stage split (B3 S8.22 rule 2)

Lane L15. Paper (Lemma 5.2, (eq:partition), and §8 "Choosing the common reference", tex 667–676):

> For every inverse polynomial `ε₀`: except on raw mass `e^{-L⁴}` at each length, a simple word
> admits a partition of its indices into at most `P` intervals such that for every interval `I` and
> every vertex `y'` there is a subinterval `J = J(I, y') ⊆ I` with `|J| ≤ C L` and
> `G(y', N_{I∖J}) ≤ ε₀`. … At the crossing let `x'` be the current site, `J' = J(I, x') ∩ I'`, and
> restart the (at most two) intervals of `I' ∖ J'`.

L3's form is `Geom.PartitionOK G d b K₀ ε₀ X`: consecutive intervals `[a_k, a_{k+1})`, and for every
piece `k` and vertex `y` a centre `c` with `#{i ∈ I_k : ¬Far b c i} ≤ 2b+1` and
`Σ_{i ∈ I_k, Far b c i} greenN G d y (nbAt G X i) ≤ ε₀`.

## Objects and statements
* `PartData` (number of pieces `K`, endpoints `a`, centres `cen k y`), `PartData.OK`;
  `exists_partData`: `PartitionOK ⇒ ∃ pd, pd.OK ∧ K ≤ K₀`.
* Pieces `pieceOf pd X k` (indices `Fin X.length`), intervals `IsIv`, admissible pieces `PcC`
  (an interval inside one partition piece), the piece of an index `piece0C`.
* The split `splC` at a row `ρ` (window `J' = {i ∈ I : ¬Far b c i}` and the left remainder; the right
  remainder is L8's `StageData.rest`), with `c = cen k v_ρ`.
* `splC_props`: `J' ⊆ I`, left `⊆ I`, `|J'| ≤ 2b+1`, both remainders are admissible pieces and their
  neighbourhoods have Green mass `≤ ε₀` from `v_ρ` (`green_NK_le`).

## Deviations
Pieces need not be contiguous with the word's intervals beyond being intervals inside one piece
(the restarted intervals are sub-intervals of the original piece; B3 S8.22 corollary of I-52).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalCounting.Walks.Prop31.Concrete8

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Scale
open CriticalCounting.HardCore.Walk CriticalCounting.HardCore.Geometry

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ}

/-- Partition data of Lemma 5.2. -/
structure PartData (V : Type) where
  K : ℕ
  a : ℕ → ℕ
  cen : ℕ → V → ℕ

variable (G d) in
/-- The partition data is a valid (eq:partition) partition of `X` with window `b`, mass `ε₀`. -/
def PartData.OK (b : ℕ) (ε0 : ℝ) (X : List V) (pd : PartData V) : Prop :=
  pd.a 0 = 0 ∧ pd.a pd.K = X.length ∧ (∀ k < pd.K, pd.a k < pd.a (k + 1)) ∧
  ∀ k < pd.K, ∀ y, ((Ico (pd.a k) (pd.a (k + 1))).filter
      (fun i => ¬ Far b (pd.cen k y) i)).card ≤ 2 * b + 1 ∧
    ∑ i ∈ (Ico (pd.a k) (pd.a (k + 1))).filter (fun i => Far b (pd.cen k y) i),
      greenN G d y (nbAt G X i) ≤ ε0

theorem exists_partData {b : ℕ} {K₀ ε0 : ℝ} {X : List V}
    (h : Geom.PartitionOK G d b K₀ ε0 X) : ∃ pd : PartData V, pd.OK G d b ε0 X ∧ (pd.K : ℝ) ≤ K₀ := by
  obtain ⟨K, a, hK, h0, hKl, hmono, hwin⟩ := h
  choose cen hcen using hwin
  refine ⟨⟨K, a, fun k y => if hk : k < K then cen k hk y else 0⟩, ⟨h0, hKl, hmono, ?_⟩, hK⟩
  intro k hk y
  simp only [dif_pos hk]
  exact hcen k hk y

section Pieces

variable (pd : PartData V) (X : List V)

/-- The `k`-th piece as a set of indices. -/
def pieceOf (k : ℕ) : Finset (Fin X.length) :=
  univ.filter fun i => pd.a k ≤ (i : ℕ) ∧ (i : ℕ) < pd.a (k + 1)

/-- A set of indices is an interval. -/
def IsIv {m : ℕ} (I : Finset (Fin m)) : Prop :=
  ∀ i ∈ I, ∀ l ∈ I, ∀ m' : Fin m, i ≤ m' → m' ≤ l → m' ∈ I

/-- Admissible pieces: intervals inside one partition piece. -/
def PcC (I : Finset (Fin X.length)) : Prop := ∃ k < pd.K, I ⊆ pieceOf pd X k ∧ IsIv I

/-- The partition piece of an index. -/
def kOf (j : Fin X.length) : ℕ :=
  if h : ∃ k < pd.K, j ∈ pieceOf pd X k then Classical.choose h else 0

/-- The piece of an index (`piece0` of L8's `StageData`). -/
def piece0C (j : Fin X.length) : Finset (Fin X.length) := pieceOf pd X (kOf pd X j)

/-- The partition piece of an admissible piece. -/
def kOfI (I : Finset (Fin X.length)) : ℕ := if h : PcC pd X I then Classical.choose h else 0

/-- The centre of the window used at a crossing of `I` at the vertex `v`. -/
def cenOf (I : Finset (Fin X.length)) (v : Option V) : ℕ :=
  match v with
  | some v => pd.cen (kOfI pd X I) v
  | none => 0

/-- **The split** at a crossing (`J'`, left remainder), window `b` around the centre. -/
def splV (b : ℕ) (I : Finset (Fin X.length)) (v : Option V) :
    Finset (Fin X.length) × Finset (Fin X.length) :=
  (I.filter fun i => ¬ Far b (cenOf pd X I v) i,
   I.filter fun i => Far b (cenOf pd X I v) i ∧ (i : ℕ) < cenOf pd X I v)

variable {pd X}

lemma isIv_pieceOf (k : ℕ) : IsIv (pieceOf pd X k) := by
  intro i hi l hl m' h1 h2
  simp only [pieceOf, mem_filter, mem_univ, true_and] at hi hl ⊢
  exact ⟨le_trans hi.1 (Fin.le_def.mp h1), lt_of_le_of_lt (Fin.le_def.mp h2) hl.2⟩

lemma exists_piece {b : ℕ} {ε0 : ℝ} (hpd : pd.OK G d b ε0 X) (j : Fin X.length) :
    ∃ k < pd.K, j ∈ pieceOf pd X k := by
  obtain ⟨h0, hKl, hmono, -⟩ := hpd
  set k := Nat.findGreatest (fun k => pd.a k ≤ (j : ℕ)) pd.K with hk
  have hak : pd.a k ≤ j := by
    have := Nat.findGreatest_spec (P := fun k => pd.a k ≤ (j : ℕ)) (m := 0) (n := pd.K)
      (Nat.zero_le _)
      (by rw [h0]; exact Nat.zero_le _)
    exact this
  have hkK : k ≤ pd.K := Nat.findGreatest_le _
  have hkK' : k < pd.K := by
    rcases lt_or_eq_of_le hkK with h | h
    · exact h
    · rw [h, hKl] at hak; exact absurd j.2 (by omega)
  refine ⟨k, hkK', ?_⟩
  simp only [pieceOf, mem_filter, mem_univ, true_and]
  refine ⟨hak, ?_⟩
  by_contra hc
  have hc : pd.a (k + 1) ≤ (j : ℕ) := not_lt.mp hc
  have := Nat.findGreatest_is_greatest (P := fun k => pd.a k ≤ (j : ℕ)) (n := pd.K)
    (k := k + 1) (by omega) (by omega)
  exact this hc

lemma piece0_mem {b : ℕ} {ε0 : ℝ} (hpd : pd.OK G d b ε0 X) (j : Fin X.length) :
    j ∈ piece0C pd X j ∧ kOf pd X j < pd.K := by
  have h := exists_piece hpd j
  unfold piece0C kOf
  rw [dif_pos h]
  exact ⟨(Classical.choose_spec h).2, (Classical.choose_spec h).1⟩

lemma piece0_pc {b : ℕ} {ε0 : ℝ} (hpd : pd.OK G d b ε0 X) (j : Fin X.length) :
    PcC pd X (piece0C pd X j) :=
  ⟨kOf pd X j, (piece0_mem hpd j).2, subset_rfl, isIv_pieceOf _⟩

lemma kOfI_spec {I : Finset (Fin X.length)} (h : PcC pd X I) :
    kOfI pd X I < pd.K ∧ I ⊆ pieceOf pd X (kOfI pd X I) := by
  unfold kOfI; rw [dif_pos h]
  exact ⟨(Classical.choose_spec h).1, (Classical.choose_spec h).2.1⟩

/-! ### Properties of the split -/

lemma Far_iff (b c i : ℕ) : Far b c i ↔ b < c - i ∨ b < i - c := Iff.rfl

lemma splV_fst_sub (b : ℕ) (I : Finset (Fin X.length)) (v : Option V) :
    (splV pd X b I v).1 ⊆ I := filter_subset _ _

lemma splV_snd_sub (b : ℕ) (I : Finset (Fin X.length)) (v : Option V) :
    (splV pd X b I v).2 ⊆ I := filter_subset _ _

lemma splV_card {b : ℕ} {ε0 : ℝ} (hpd : pd.OK G d b ε0 X) {I : Finset (Fin X.length)}
    (hI : PcC pd X I) (v : V) : ((splV pd X b I (some v)).1.card : ℝ) ≤ 2 * b + 1 := by
  obtain ⟨hk, hsub⟩ := kOfI_spec hI
  have hwin := (hpd.2.2.2 _ hk v).1
  have hle : (splV pd X b I (some v)).1.card ≤
      ((Ico (pd.a (kOfI pd X I)) (pd.a (kOfI pd X I + 1))).filter
        (fun i => ¬ Far b (pd.cen (kOfI pd X I) v) i)).card := by
    refine card_le_card_of_injOn (fun i => (i : ℕ)) (fun i hi => ?_) (fun i _ j _ h => Fin.ext h)
    have hi' : i ∈ I ∧ ¬ Far b (pd.cen (kOfI pd X I) v) (i : ℕ) := by
      have hi2 := Finset.mem_coe.mp hi
      unfold splV at hi2; dsimp only at hi2; rw [mem_filter] at hi2; exact hi2
    have := hsub hi'.1
    simp only [pieceOf, mem_filter, mem_univ, true_and] at this
    rw [coe_filter]
    exact ⟨mem_Ico.mpr this, hi'.2⟩
  have : ((splV pd X b I (some v)).1.card : ℝ) ≤ (2 * b + 1 : ℕ) := by exact_mod_cast hle.trans hwin
  simpa using this

/-- The second remainder (L8's `rest`). -/
lemma rest_eq (b : ℕ) (I : Finset (Fin X.length)) (v : Option V) :
    (I \ (splV pd X b I v).1) \ (splV pd X b I v).2 =
      I.filter fun i : Fin X.length => Far b (cenOf pd X I v) (i : ℕ) ∧
        ¬ (i : ℕ) < cenOf pd X I v := by
  ext i
  unfold splV
  simp only [mem_sdiff]
  rw [mem_filter, mem_filter, mem_filter]
  by_cases h1 : i ∈ I <;> by_cases h2 : Far b (cenOf pd X I v) (i : ℕ) <;>
    by_cases h3 : (i : ℕ) < cenOf pd X I v <;> simp [h1, h2, h3]

lemma isIv_left {I : Finset (Fin X.length)} (hI : IsIv I) (b c : ℕ) :
    IsIv (I.filter fun i : Fin X.length => Far b c (i : ℕ) ∧ (i : ℕ) < c) := by
  intro i hi l hl m' h1 h2
  simp only [mem_filter, Far_iff] at hi hl ⊢
  have h1' := Fin.le_def.mp h1; have h2' := Fin.le_def.mp h2
  refine ⟨hI i hi.1 l hl.1 m' h1 h2, ?_, by omega⟩
  rcases hl.2.1 with h | h <;> omega

lemma isIv_right {I : Finset (Fin X.length)} (hI : IsIv I) (b c : ℕ) :
    IsIv (I.filter fun i : Fin X.length => Far b c (i : ℕ) ∧ ¬ (i : ℕ) < c) := by
  intro i hi l hl m' h1 h2
  simp only [mem_filter, Far_iff] at hi hl ⊢
  have h1' := Fin.le_def.mp h1; have h2' := Fin.le_def.mp h2
  refine ⟨hI i hi.1 l hl.1 m' h1 h2, ?_, by omega⟩
  rcases hi.2.1 with h | h <;> omega

lemma pcC_sub {I K : Finset (Fin X.length)} (hI : PcC pd X I) (hK : K ⊆ I) (hiv : IsIv K) :
    PcC pd X K := by
  obtain ⟨k, hk, hs, -⟩ := hI
  exact ⟨k, hk, hK.trans hs, hiv⟩

lemma sum_biUnion_le_of_nonneg {ι β : Type*} [DecidableEq β] (s : Finset ι) (t : ι → Finset β)
    (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ i ∈ s, ∑ b ∈ t i, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    have h := sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have h0 : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := sum_nonneg fun b _ => hf b
    linarith

/-- **Green mass of the remainders**: if `K ⊆ I` avoids the window around the centre `cen k v`,
then `Σ_{z ∈ N_K} G(v, z) ≤ ε₀`. -/
theorem green_NK_le {b : ℕ} {ε0 : ℝ} (hpd : pd.OK G d b ε0 X) {I : Finset (Fin X.length)}
    (hI : PcC pd X I) (v : V) {K : Finset (Fin X.length)}
    (hK : K ⊆ I.filter fun i : Fin X.length => Far b (cenOf pd X I (some v)) (i : ℕ)) :
    ∑ z ∈ NK G X K, green G d v z ≤ ε0 := by
  obtain ⟨hk, hsub⟩ := kOfI_spec hI
  have hwin := (hpd.2.2.2 _ hk v).2
  have hg0 : ∀ z, 0 ≤ green G d v z := fun z => green_nonneg _ _
  calc ∑ z ∈ NK G X K, green G d v z
      ≤ ∑ i ∈ K, ∑ z ∈ Join.cnbhd G (X.get i), green G d v z :=
        sum_biUnion_le_of_nonneg K _ _ hg0
    _ = ∑ i ∈ K, greenN G d v (nbAt G X i) := by
        refine sum_congr rfl fun i _ => ?_
        simp only [greenN, nbAt, List.getElem?_eq_getElem i.2, Option.elim_some]
        rfl
    _ = ∑ i ∈ K.map ⟨Fin.val, Fin.val_injective⟩, greenN G d v (nbAt G X i) := by
        rw [sum_map]; rfl
    _ ≤ ∑ i ∈ (Ico (pd.a (kOfI pd X I)) (pd.a (kOfI pd X I + 1))).filter
          (fun i => Far b (pd.cen (kOfI pd X I) v) i), greenN G d v (nbAt G X i) := by
        refine sum_le_sum_of_subset_of_nonneg (fun i hi => ?_)
          (fun i _ _ => sum_nonneg fun z _ => hg0 z)
        obtain ⟨i', hi', rfl⟩ := mem_map.mp hi
        have h1 : i' ∈ I ∧ Far b (pd.cen (kOfI pd X I) v) (i' : ℕ) := by
          have := hK hi'; rw [mem_filter] at this; exact this
        have h2 := hsub h1.1
        simp only [pieceOf, mem_filter, mem_univ, true_and] at h2
        simp only [Function.Embedding.coeFn_mk, mem_filter, mem_Ico]
        exact ⟨h2, h1.2⟩
    _ ≤ ε0 := hwin

lemma splV_snd_far (b : ℕ) (I : Finset (Fin X.length)) (v : Option V) :
    (splV pd X b I v).2 ⊆ I.filter fun i : Fin X.length => Far b (cenOf pd X I v) (i : ℕ) := by
  intro i hi
  have hi' : i ∈ I ∧ Far b (cenOf pd X I v) (i : ℕ) ∧ (i : ℕ) < cenOf pd X I v := by
    unfold splV at hi; dsimp only at hi; rw [mem_filter] at hi; exact hi
  exact mem_filter.mpr ⟨hi'.1, hi'.2.1⟩

lemma rest_far (b : ℕ) (I : Finset (Fin X.length)) (v : Option V) :
    (I \ (splV pd X b I v).1) \ (splV pd X b I v).2 ⊆
      I.filter fun i : Fin X.length => Far b (cenOf pd X I v) (i : ℕ) := by
  rw [rest_eq]
  intro i hi
  rw [mem_filter] at hi ⊢
  exact ⟨hi.1, hi.2.1⟩

lemma pcC_splV_snd {I : Finset (Fin X.length)} (hI : PcC pd X I) (b : ℕ) (v : Option V) :
    PcC pd X (splV pd X b I v).2 :=
  pcC_sub hI (splV_snd_sub b I v) (isIv_left hI.choose_spec.2.2 b _)

lemma pcC_rest {I : Finset (Fin X.length)} (hI : PcC pd X I) (b : ℕ) (v : Option V) :
    PcC pd X ((I \ (splV pd X b I v).1) \ (splV pd X b I v).2) := by
  rw [rest_eq]
  exact pcC_sub hI (filter_subset _ _) (isIv_right hI.choose_spec.2.2 b _)

/-- The number of pieces met by a set of indices is at most `K`. -/
lemma card_image_piece0 {b : ℕ} {ε0 : ℝ} (hpd : pd.OK G d b ε0 X) (J : Finset (Fin X.length)) :
    (J.image (piece0C pd X)).card ≤ pd.K := by
  calc (J.image (piece0C pd X)).card ≤ ((range pd.K).image (pieceOf pd X)).card := by
        refine card_le_card fun I hI => ?_
        obtain ⟨j, _, rfl⟩ := mem_image.mp hI
        exact mem_image.mpr ⟨kOf pd X j, mem_range.mpr (piece0_mem hpd j).2, rfl⟩
    _ ≤ (range pd.K).card := card_image_le
    _ = pd.K := card_range _

end Pieces

end CriticalCounting.Walks.Prop31.Concrete8
