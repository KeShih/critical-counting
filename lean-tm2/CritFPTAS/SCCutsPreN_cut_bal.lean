import CritFPTAS.SCCutsPreStmts

/-!
# CUTS-PRE node [CUT-BAL] `cut_bal`: proof of `CutBalStmt` (`proof/cuts.md:47`)

Proves `CritFPTAS.SCCutsPre.N.cut_bal_proof` directly on cut word trees with constant `C = 2`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CritFPTAS.SCCutsPre.N.cut_bal_aux

open CritFPTAS.SCCutsPre

/-! ### List and summation helpers -/

lemma prefix_eq_take {α : Type*} {u w : List α} (h : u <+: w) : u = w.take u.length := by
  obtain ⟨t, rfl⟩ := h
  simp

lemma prefix_eq_of_length_eq {α : Type*} {u v w : List α} (hu : u <+: w) (hv : v <+: w)
    (hlen : u.length = v.length) : u = v := by
  rw [prefix_eq_take hu, prefix_eq_take hv, hlen]

lemma prefix_or_prefix {α : Type*} {u v w : List α} (hu : u <+: w) (hv : v <+: w) :
    u <+: v ∨ v <+: u := by
  rcases le_total u.length v.length with h | h
  · left
    rw [prefix_eq_take hu, prefix_eq_take hv]
    have e : w.take u.length = (w.take v.length).take u.length := by
      rw [List.take_take, Nat.min_eq_left h]
    rw [e]
    exact List.take_prefix _ _
  · right
    rw [prefix_eq_take hu, prefix_eq_take hv]
    have e : w.take v.length = (w.take u.length).take v.length := by
      rw [List.take_take, Nat.min_eq_left h]
    rw [e]
    exact List.take_prefix _ _

lemma dropLast_prefix {α : Type*} (w : List α) : w.dropLast <+: w := by
  by_cases h : w = []
  · subst h; simp
  · conv_rhs => rw [← List.dropLast_append_getLast h]
    exact List.prefix_append _ _

lemma prefix_dropLast_of_ne {α : Type*} {u w : List α} (h : u <+: w) (hne : u ≠ w) :
    u <+: w.dropLast := by
  obtain ⟨t, rfl⟩ := h
  have ht : t ≠ [] := by rintro rfl; exact hne (by simp)
  have heq : u ++ t = (u ++ t.dropLast) ++ [t.getLast ht] := by
    rw [List.append_assoc, List.dropLast_append_getLast ht]
  rw [heq, List.dropLast_concat]
  exact List.prefix_append _ _

lemma exists_concat_of_prefix_succ {α : Type*} {v γ : List α} (h : v <+: γ)
    (hlen : γ.length = v.length + 1) : ∃ i, γ = v ++ [i] := by
  obtain ⟨t, rfl⟩ := h
  match t with
  | [i] => exact ⟨i, rfl⟩
  | [] => simp at hlen
  | _ :: _ :: _ => simp at hlen

lemma sum_biUnion_le {α β : Type*} [DecidableEq β] (s : Finset α) (t : α → Finset β)
    (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h1 := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have h0 : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg fun b _ => hf b
    linarith

lemma geom_sum_quarter_le {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 4) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, r ^ k ≤ (1 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : N + 1 ∉ Finset.Icc 1 N := by simp
    rw [hIcc, Finset.sum_insert hnot]
    have hpow : r ^ (N + 1) ≤ (1 / 4 : ℝ) ^ (N + 1) := pow_le_pow_left₀ hr0 hr (N + 1)
    have hring : (1 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ N) + (1 / 4 : ℝ) ^ (N + 1) =
        (1 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ (N + 1)) := by ring
    linarith

lemma geom_sum_le_half {d : ℕ} (hd : 2 ≤ d) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (((d : ℝ)⁻¹) ^ 2) ^ k ≤ 1 / 2 := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hinv0 : (0 : ℝ) ≤ (d : ℝ)⁻¹ := by positivity
  have hinv : (d : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) hd2
  have hr0 : 0 ≤ ((d : ℝ)⁻¹) ^ 2 := by positivity
  have hr : ((d : ℝ)⁻¹) ^ 2 ≤ 1 / 4 := by nlinarith
  have h1 := geom_sum_quarter_le hr0 hr N
  have h2 : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ N := by positivity
  linarith

/-! ### Cut geometry and balancing construction (`proof/cuts.md:47`) -/

section bal

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

lemma mem_relDepths {pre : Option V} {T : Cut V d} {v : List (Fin (d + 1))} {r : ℕ} :
    r ∈ relDepths d pre T v ↔
      (∃ γ, (γ ∈ T.P ∧ v <+: γ) ∧ γ.length - v.length = r) ∨
      (∃ γ, (γ ∈ T.S ∧ v <+: γ ∧ 0 < missing d pre T γ) ∧ γ.length + 1 - v.length = r) := by
  simp only [relDepths, mem_union, mem_image, mem_filter]

lemma prefix_mem_S {x : V} {pre : Option V} {T : Cut V d} (hT : IsCut G d x pre T) :
    ∀ γ ∈ T.S, ∀ δ, δ <+: γ → δ ∈ T.S := by
  intro γ
  induction γ using List.reverseRecOn with
  | nil =>
    intro _ δ hδ
    rw [List.prefix_nil.1 hδ]
    exact hT.root_mem
  | append_singleton γ' i ih =>
    intro hγ δ hδ
    have hγ' : γ' ∈ T.S := by
      have := hT.par_mem (γ' ++ [i]) (mem_union_left _ hγ) (by simp)
      simpa using this
    rcases List.prefix_concat_iff.1 hδ with h | h
    · rw [h]; exact hγ
    · exact ih hγ' δ h

lemma exists_leaf_below (hd : 1 ≤ d) (pre : Option V) (T : Cut V d) {v : List (Fin (d + 1))}
    (hv : v ∈ T.S) :
    (∃ γ ∈ T.P, v <+: γ) ∨ (∃ γ ∈ T.S, v <+: γ ∧ 0 < missing d pre T γ) := by
  obtain ⟨γ, hγ, hmax⟩ := Finset.exists_max_image (T.S.filter (fun γ => v <+: γ)) List.length
    ⟨v, mem_filter.2 ⟨hv, List.prefix_refl v⟩⟩
  rw [mem_filter] at hγ
  by_cases hm : 0 < missing d pre T γ
  · exact Or.inr ⟨γ, hγ.1, hγ.2, hm⟩
  · left
    have hk : 0 < kidCount d T γ := by
      unfold missing at hm
      have : 1 ≤ slotCount d pre γ := by unfold slotCount; split_ifs <;> omega
      omega
    obtain ⟨i, hi⟩ := Finset.card_pos.1 hk
    rw [mem_filter] at hi
    rcases mem_union.1 hi.2 with hS | hP
    · exfalso
      have := hmax (γ ++ [i]) (mem_filter.2 ⟨hS, hγ.2.trans (List.prefix_append _ _)⟩)
      simp at this
    · exact ⟨γ ++ [i], hP, hγ.2.trans (List.prefix_append _ _)⟩

lemma relDepths_nonempty (hd : 1 ≤ d) (pre : Option V) (T : Cut V d) {v : List (Fin (d + 1))}
    (hv : v ∈ T.S) : (relDepths d pre T v).Nonempty := by
  rcases exists_leaf_below hd pre T hv with ⟨γ, hγ, hpre⟩ | ⟨γ, hγ, hpre, hm⟩
  · exact ⟨_, mem_relDepths.2 (Or.inl ⟨γ, ⟨hγ, hpre⟩, rfl⟩)⟩
  · exact ⟨_, mem_relDepths.2 (Or.inr ⟨γ, ⟨hγ, hpre, hm⟩, rfl⟩)⟩

lemma one_le_of_mem_relDepths {x : V} {pre : Option V} {T : Cut V d} (hT : IsCut G d x pre T)
    {v : List (Fin (d + 1))} (hv : v ∈ T.S) {r : ℕ} (hr : r ∈ relDepths d pre T v) : 1 ≤ r := by
  rcases mem_relDepths.1 hr with ⟨γ, ⟨hγ, hpre⟩, rfl⟩ | ⟨γ, ⟨-, hpre, -⟩, rfl⟩
  · have hne : v ≠ γ := fun h => Finset.disjoint_left.1 hT.disj hv (h ▸ hγ)
    have hlt : v.length < γ.length := by
      have hle := hpre.length_le
      have hneL : v.length ≠ γ.length := fun e => hne (prefix_eq_of_length_eq hpre (List.prefix_refl γ) e)
      omega
    omega
  · have hle := hpre.length_le
    omega

/-- Shortest old remaining leaf distance `ρ(v)` (`proof/cuts.md:47`). -/
def rho (d : ℕ) (pre : Option V) (T : Cut V d) (v : List (Fin (d + 1))) : ℕ :=
  if h : (relDepths d pre T v).Nonempty then (relDepths d pre T v).min' h else 0

lemma rho_mem (hd : 1 ≤ d) {pre : Option V} {T : Cut V d} {v : List (Fin (d + 1))}
    (hv : v ∈ T.S) : rho d pre T v ∈ relDepths d pre T v := by
  have hne := relDepths_nonempty hd pre T hv
  simp only [rho, dif_pos hne]
  exact Finset.min'_mem _ hne

lemma rho_le (hd : 1 ≤ d) {pre : Option V} {T : Cut V d} {v : List (Fin (d + 1))}
    (hv : v ∈ T.S) {r : ℕ} (hr : r ∈ relDepths d pre T v) : rho d pre T v ≤ r := by
  have hne := relDepths_nonempty hd pre T hv
  simp only [rho, dif_pos hne]
  exact Finset.min'_le _ r hr

lemma one_le_rho (hd : 1 ≤ d) {x : V} {pre : Option V} {T : Cut V d} (hT : IsCut G d x pre T)
    {v : List (Fin (d + 1))} (hv : v ∈ T.S) : 1 ≤ rho d pre T v :=
  one_le_of_mem_relDepths hT hv (rho_mem hd hv)

lemma rho_mono_abs (hd : 1 ≤ d) {pre : Option V} {T : Cut V d} {v w : List (Fin (d + 1))}
    (hv : v ∈ T.S) (hw : w ∈ T.S) (hvw : v <+: w) :
    v.length + rho d pre T v ≤ w.length + rho d pre T w := by
  have hmem : w.length - v.length + rho d pre T w ∈ relDepths d pre T v := by
    have hr := rho_mem (pre := pre) hd hw
    have hle := hvw.length_le
    rcases mem_relDepths.1 hr with ⟨γ, ⟨hγ, hwγ⟩, hrw⟩ | ⟨γ, ⟨hγ, hwγ, hm⟩, hrw⟩
    · have hle2 := hwγ.length_le
      refine mem_relDepths.2 (Or.inl ⟨γ, ⟨hγ, hvw.trans hwγ⟩, ?_⟩)
      omega
    · have hle2 := hwγ.length_le
      refine mem_relDepths.2 (Or.inr ⟨γ, ⟨hγ, hvw.trans hwγ, hm⟩, ?_⟩)
      omega
  have hle := rho_le hd hv hmem
  have hvwL := hvw.length_le
  omega

/-- A word stays interior iff it lies strictly above every ancestor's `4ρ` mark (`proof/cuts.md:47`). -/
def Kept (d : ℕ) (pre : Option V) (T : Cut V d) (w : List (Fin (d + 1))) : Prop :=
  ∀ v ∈ T.S, v <+: w → w.length < v.length + 4 * rho d pre T v

lemma kept_nil (hd : 1 ≤ d) {x : V} {pre : Option V} {T : Cut V d} (hT : IsCut G d x pre T) :
    Kept d pre T [] := by
  intro v hv hpre
  rw [List.prefix_nil.1 hpre]
  have h1 := one_le_rho hd hT hT.root_mem
  simp only [List.length_nil, zero_add]
  omega

lemma kept_of_prefix {pre : Option V} {T : Cut V d} {u w : List (Fin (d + 1))}
    (huw : u <+: w) (hw : Kept d pre T w) : Kept d pre T u := by
  intro v hv hvu
  exact lt_of_le_of_lt huw.length_le (hw v hv (hvu.trans huw))

open Classical in
/-- The `4`-balanced shortening of `T` (`proof/cuts.md:47`). -/
def balCut (d : ℕ) (pre : Option V) (T : Cut V d) : Cut V d where
  S := T.S.filter (fun w => Kept d pre T w)
  P := T.P.filter (fun w => Kept d pre T w.dropLast) ∪
       T.S.filter (fun w => ¬ Kept d pre T w ∧ Kept d pre T w.dropLast)
  lab := T.lab

lemma mem_balCut_S {pre : Option V} {T : Cut V d} {w : List (Fin (d + 1))} :
    w ∈ (balCut d pre T).S ↔ w ∈ T.S ∧ Kept d pre T w := by
  simp [balCut]

lemma mem_balCut_P {pre : Option V} {T : Cut V d} {w : List (Fin (d + 1))} :
    w ∈ (balCut d pre T).P ↔
      (w ∈ T.P ∧ Kept d pre T w.dropLast) ∨
      (w ∈ T.S ∧ ¬ Kept d pre T w ∧ Kept d pre T w.dropLast) := by
  simp [balCut]

lemma mem_balCut_SP_of_ne_nil {pre : Option V} {T : Cut V d} {w : List (Fin (d + 1))} :
    w ∈ (balCut d pre T).S ∪ (balCut d pre T).P ↔
      (w ∈ T.S ∧ Kept d pre T w) ∨
      (w ∈ T.P ∧ Kept d pre T w.dropLast) ∨
      (w ∈ T.S ∧ ¬ Kept d pre T w ∧ Kept d pre T w.dropLast) := by
  simp [mem_union, mem_balCut_S, mem_balCut_P]

lemma mem_balCut_SP_iff_of_kept_dropLast {pre : Option V} {T : Cut V d} {w : List (Fin (d + 1))}
    (hk : Kept d pre T w.dropLast) :
    w ∈ (balCut d pre T).S ∪ (balCut d pre T).P ↔ w ∈ T.S ∪ T.P := by
  rw [mem_balCut_SP_of_ne_nil, mem_union]
  constructor
  · rintro (⟨hS, -⟩ | ⟨hP, -⟩ | ⟨hS, -, -⟩)
    · exact Or.inl hS
    · exact Or.inr hP
    · exact Or.inl hS
  · rintro (hS | hP)
    · by_cases h : Kept d pre T w
      · exact Or.inl ⟨hS, h⟩
      · exact Or.inr (Or.inr ⟨hS, h, hk⟩)
    · exact Or.inr (Or.inl ⟨hP, hk⟩)

lemma balCut_SP_sub {pre : Option V} {T : Cut V d} :
    (balCut d pre T).S ∪ (balCut d pre T).P ⊆ T.S ∪ T.P := by
  intro w hw
  rw [mem_balCut_SP_of_ne_nil] at hw
  rw [mem_union]
  rcases hw with ⟨hS, -⟩ | ⟨hP, -⟩ | ⟨hS, -, -⟩
  · exact Or.inl hS
  · exact Or.inr hP
  · exact Or.inl hS

lemma balCut_kept_dropLast {pre : Option V} {T : Cut V d} {w : List (Fin (d + 1))}
    (hw : w ∈ (balCut d pre T).S ∪ (balCut d pre T).P) : Kept d pre T w.dropLast := by
  rw [mem_balCut_SP_of_ne_nil] at hw
  rcases hw with ⟨-, hk⟩ | ⟨-, hk⟩ | ⟨-, -, hk⟩
  · exact kept_of_prefix (dropLast_prefix w) hk
  · exact hk
  · exact hk

lemma balCut_kid_mem_iff {pre : Option V} {T : Cut V d} {γ : List (Fin (d + 1))}
    (hγ : γ ∈ (balCut d pre T).S) (i : Fin (d + 1)) :
    γ ++ [i] ∈ (balCut d pre T).S ∪ (balCut d pre T).P ↔ γ ++ [i] ∈ T.S ∪ T.P := by
  have hk : Kept d pre T (γ ++ [i]).dropLast := by
    rw [List.dropLast_concat]
    exact (mem_balCut_S.1 hγ).2
  exact mem_balCut_SP_iff_of_kept_dropLast hk

lemma balCut_missing_eq {pre : Option V} {T : Cut V d} {γ : List (Fin (d + 1))}
    (hγ : γ ∈ (balCut d pre T).S) :
    missing d pre (balCut d pre T) γ = missing d pre T γ := by
  unfold missing kidCount
  congr 1
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and]
  exact balCut_kid_mem_iff hγ i

lemma balCut_isCut (hd : 1 ≤ d) {x : V} {pre : Option V} {T : Cut V d}
    (hT : IsCut G d x pre T) : IsCut G d x pre (balCut d pre T) where
  root_mem := mem_balCut_S.2 ⟨hT.root_mem, kept_nil hd hT⟩
  root_lab := hT.root_lab
  disj := by
    rw [Finset.disjoint_left]
    intro w hS hP
    rcases mem_balCut_S.1 hS with ⟨hTS, hk⟩
    rcases mem_balCut_P.1 hP with ⟨hTP, -⟩ | ⟨-, hnk, -⟩
    · exact Finset.disjoint_left.1 hT.disj hTS hTP
    · exact hnk hk
  par_mem := fun γ hγ hne =>
    mem_balCut_S.2 ⟨hT.par_mem γ (balCut_SP_sub hγ) hne, balCut_kept_dropLast hγ⟩
  adj := fun γ hγ hne => hT.adj γ (balCut_SP_sub hγ) hne
  inj := hT.inj.mono (fun w hw => (mem_balCut_S.1 hw).1)
  bdry_out := by
    intro γ hγ γ' hγ'
    have hγ'S := (mem_balCut_S.1 hγ').1
    have hγ'K := (mem_balCut_S.1 hγ').2
    rcases mem_balCut_P.1 hγ with ⟨hP, -⟩ | ⟨hS, hnk, -⟩
    · exact hT.bdry_out γ hP γ' hγ'S
    · intro heq
      have := hT.inj hS hγ'S heq
      exact hnk (this ▸ hγ'K)
  kids_inj := fun γ i j hi hj hij => hT.kids_inj γ i j (balCut_SP_sub hi) (balCut_SP_sub hj) hij
  complete := by
    intro γ hγ z hz
    rcases hT.complete γ (mem_balCut_S.1 hγ).1 z hz with h1 | h2 | ⟨i, hi, hlab⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr ⟨i, (balCut_kid_mem_iff hγ i).2 hi, hlab⟩)
  no_back := fun γ i hi => hT.no_back γ i (balCut_SP_sub hi)
  pre_out := fun a ha γ hγ => hT.pre_out a ha γ (mem_balCut_S.1 hγ).1

lemma balCut_shortening {pre : Option V} {T : Cut V d} : IsShortening d (balCut d pre T) T := by
  refine ⟨fun w hw => (mem_balCut_S.1 hw).1, fun w hw => balCut_SP_sub (mem_union_right _ hw),
    fun _ _ => rfl⟩

lemma balCut_depthLe (hd : 1 ≤ d) {pre : Option V} {T : Cut V d} {m : ℕ}
    (hm : DepthLe d pre T m) : DepthLe d pre (balCut d pre T) m := by
  refine ⟨?_, ?_⟩
  · intro γ hγ
    rcases mem_balCut_P.1 hγ with ⟨hP, -⟩ | ⟨hS, -, -⟩
    · exact hm.1 γ hP
    · rcases exists_leaf_below hd pre T hS with ⟨δ, hδ, hpre⟩ | ⟨δ, hδ, hpre, hmiss⟩
      · exact hpre.length_le.trans (hm.1 δ hδ)
      · have h1 := hpre.length_le
        have h2 := hm.2 δ hδ hmiss
        omega
  · intro γ hγ hmiss
    rw [balCut_missing_eq hγ] at hmiss
    exact hm.2 γ (mem_balCut_S.1 hγ).1 hmiss

/-! ### Balance (`IsBal d pre 4`) -/

lemma balCut_relDepth_le_anc (hd : 1 ≤ d) {x : V} {pre : Option V} {T : Cut V d}
    (hT : IsCut G d x pre T) {v u : List (Fin (d + 1))} (hv : v ∈ (balCut d pre T).S)
    (hu : u ∈ T.S) (huv : u <+: v) {a : ℕ} (ha : a ∈ relDepths d pre (balCut d pre T) v) :
    v.length + a ≤ u.length + 4 * rho d pre T u := by
  have hT' := balCut_isCut hd hT
  rcases mem_relDepths.1 ha with ⟨γ, ⟨hγP, hvγ⟩, rfl⟩ | ⟨γ, ⟨hγS, hvγ, -⟩, rfl⟩
  · have hne : v ≠ γ := fun h => Finset.disjoint_left.1 hT'.disj hv (h ▸ hγP)
    have hvdl : v <+: γ.dropLast := prefix_dropLast_of_ne hvγ hne
    have hγne : γ ≠ [] := by
      rintro rfl
      exact Finset.disjoint_left.1 hT'.disj hT'.root_mem hγP
    have hkdl : Kept d pre T γ.dropLast := balCut_kept_dropLast (mem_union_right _ hγP)
    have hlt := hkdl u hu (huv.trans hvdl)
    have hlen : γ.dropLast.length = γ.length - 1 := List.length_dropLast
    have hvL := hvγ.length_le
    have hpos : 1 ≤ γ.length := List.length_pos_iff.2 hγne
    omega
  · have hk : Kept d pre T γ := (mem_balCut_S.1 hγS).2
    have hlt := hk u hu (huv.trans hvγ)
    have hvL := hvγ.length_le
    omega

lemma balCut_isBal (hd : 1 ≤ d) {x : V} {pre : Option V} {T : Cut V d}
    (hT : IsCut G d x pre T) : IsBal d pre 4 (balCut d pre T) := by
  intro v hv a ha b hb
  have hvS : v ∈ T.S := (mem_balCut_S.1 hv).1
  have ha_self : a ≤ 4 * rho d pre T v := by
    have h := balCut_relDepth_le_anc hd hT hv hvS (List.prefix_refl v) ha
    omega
  rcases mem_relDepths.1 hb with ⟨γ, ⟨hγP, hvγ⟩, rfl⟩ | ⟨γ, ⟨hγS, hvγ, hmiss⟩, rfl⟩
  · rcases mem_balCut_P.1 hγP with ⟨hTP, -⟩ | ⟨-, hnk, -⟩
    · have hb_old : γ.length - v.length ∈ relDepths d pre T v :=
        mem_relDepths.2 (Or.inl ⟨γ, ⟨hTP, hvγ⟩, rfl⟩)
      have hrho : rho d pre T v ≤ γ.length - v.length := rho_le hd hvS hb_old
      omega
    · unfold Kept at hnk
      push Not at hnk
      obtain ⟨w, hwS, hwγ, hge⟩ := hnk
      have hvL := hvγ.length_le
      rcases prefix_or_prefix hwγ hvγ with hwv | hvw
      · have hanc := balCut_relDepth_le_anc hd hT hv hwS hwv ha
        omega
      · have hmono := rho_mono_abs (pre := pre) hd hvS hwS hvw
        omega
  · rw [balCut_missing_eq hγS] at hmiss
    have hb_old : γ.length + 1 - v.length ∈ relDepths d pre T v :=
      mem_relDepths.2 (Or.inr ⟨γ, ⟨(mem_balCut_S.1 hγS).1, hvγ, hmiss⟩, rfl⟩)
    have hrho : rho d pre T v ≤ γ.length + 1 - v.length := rho_le hd hvS hb_old
    omega

/-! ### Mass bound (`leafMass T' ≤ 2 * leafMass T`) -/

lemma kidCount_le_of_ne_nil (hdeg : ∀ v, G.degree v ≤ d + 1) {x : V} {pre : Option V}
    {T : Cut V d} (hT : IsCut G d x pre T) {γ : List (Fin (d + 1))} (hγ : γ ∈ T.S)
    (hne : γ ≠ []) : kidCount d T γ ≤ d := by
  unfold kidCount
  have hpar : G.Adj (T.lab γ.dropLast) (T.lab γ) := hT.adj γ (mem_union_left _ hγ) hne
  have hmem : T.lab γ.dropLast ∈ G.neighborFinset (T.lab γ) :=
    (G.mem_neighborFinset _ _).2 hpar.symm
  have hcard : ((G.neighborFinset (T.lab γ)).erase (T.lab γ.dropLast)).card ≤ d := by
    rw [card_erase_of_mem hmem, G.card_neighborFinset_eq_degree]
    have := hdeg (T.lab γ)
    omega
  refine le_trans (card_le_card_of_injOn (fun i => T.lab (γ ++ [i])) ?_ ?_) hcard
  · intro i hi
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi
    simp only [coe_erase, Set.mem_sdiff, mem_coe, SimpleGraph.mem_neighborFinset,
      Set.mem_singleton_iff]
    refine ⟨?_, (hT.no_back γ i hi).1 hne⟩
    have := hT.adj (γ ++ [i]) hi (by simp)
    rw [List.dropLast_concat] at this
    exact this
  · intro i hi j hj hij
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi hj
    exact hT.kids_inj γ i j hi hj hij

/-- At relative depth `m + 1` below `v`, there are at most `2 * d ^ (m + 1)` words of `T`. -/
lemma card_desc_le (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {x : V} {pre : Option V}
    {T : Cut V d} (hT : IsCut G d x pre T) (v : List (Fin (d + 1))) :
    ∀ m : ℕ, ((T.S ∪ T.P).filter (fun γ => v <+: γ ∧ γ.length = v.length + (m + 1))).card ≤
      2 * d ^ (m + 1) := by
  intro m
  induction m with
  | zero =>
    have hsub : (T.S ∪ T.P).filter (fun γ => v <+: γ ∧ γ.length = v.length + 1) ⊆
        (univ : Finset (Fin (d + 1))).image (fun i => v ++ [i]) := by
      intro γ hγ
      rw [mem_filter] at hγ
      obtain ⟨i, rfl⟩ := exists_concat_of_prefix_succ hγ.2.1 hγ.2.2
      exact mem_image.2 ⟨i, mem_univ i, rfl⟩
    calc ((T.S ∪ T.P).filter (fun γ => v <+: γ ∧ γ.length = v.length + 1)).card
        ≤ ((univ : Finset (Fin (d + 1))).image (fun i => v ++ [i])).card := card_le_card hsub
      _ ≤ (univ : Finset (Fin (d + 1))).card := card_image_le
      _ = d + 1 := by simp
      _ ≤ 2 * d ^ 1 := by rw [pow_one]; omega
  | succ m ih =>
    set prev := T.S.filter (fun δ => v <+: δ ∧ δ.length = v.length + (m + 1)) with hprev
    have hsub : (T.S ∪ T.P).filter (fun γ => v <+: γ ∧ γ.length = v.length + (m + 2)) ⊆
        prev.biUnion (fun δ =>
          (univ.filter (fun i : Fin (d + 1) => δ ++ [i] ∈ T.S ∪ T.P)).image (fun i => δ ++ [i])) := by
      intro γ hγ
      rw [mem_filter] at hγ
      have hne : γ ≠ [] := by intro h; rw [h] at hγ; simp at hγ
      have hpar : γ.dropLast ∈ T.S := hT.par_mem γ hγ.1 hne
      have hlen : γ.dropLast.length = v.length + (m + 1) := by
        rw [List.length_dropLast, hγ.2.2]; omega
      have hvne : v ≠ γ := by intro h; rw [h] at hγ; omega
      have hvdl : v <+: γ.dropLast := prefix_dropLast_of_ne hγ.2.1 hvne
      refine mem_biUnion.2 ⟨γ.dropLast, mem_filter.2 ⟨hpar, hvdl, hlen⟩, ?_⟩
      refine mem_image.2 ⟨γ.getLast hne, mem_filter.2 ⟨mem_univ _, ?_⟩,
        List.dropLast_append_getLast hne⟩
      rw [List.dropLast_append_getLast hne]
      exact hγ.1
    have hcard_each : ∀ δ ∈ prev,
        ((univ.filter (fun i : Fin (d + 1) => δ ++ [i] ∈ T.S ∪ T.P)).image
          (fun i => δ ++ [i])).card ≤ d := by
      intro δ hδ
      rw [hprev, mem_filter] at hδ
      have hne : δ ≠ [] := by intro h; rw [h] at hδ; simp at hδ
      exact card_image_le.trans (kidCount_le_of_ne_nil hdeg hT hδ.1 hne)
    have hprev_le : prev.card ≤ 2 * d ^ (m + 1) := by
      refine le_trans (card_le_card ?_) ih
      intro δ hδ
      rw [hprev, mem_filter] at hδ
      exact mem_filter.2 ⟨mem_union_left _ hδ.1, hδ.2⟩
    calc ((T.S ∪ T.P).filter (fun γ => v <+: γ ∧ γ.length = v.length + (m + 2))).card
        ≤ (prev.biUnion (fun δ =>
            (univ.filter (fun i : Fin (d + 1) => δ ++ [i] ∈ T.S ∪ T.P)).image
              (fun i => δ ++ [i]))).card := card_le_card hsub
      _ ≤ ∑ δ ∈ prev,
            ((univ.filter (fun i : Fin (d + 1) => δ ++ [i] ∈ T.S ∪ T.P)).image
              (fun i => δ ++ [i])).card := card_biUnion_le
      _ ≤ ∑ _δ ∈ prev, d := sum_le_sum hcard_each
      _ = prev.card * d := by simp
      _ ≤ 2 * d ^ (m + 1) * d := Nat.mul_le_mul_right d hprev_le
      _ = 2 * d ^ (m + 2) := by rw [pow_succ]; ring

lemma first_mark_witness (hd : 1 ≤ d) {x : V} {pre : Option V} {T : Cut V d}
    (hT : IsCut G d x pre T) {γ : List (Fin (d + 1))} (hγS : γ ∈ T.S)
    (hnk : ¬ Kept d pre T γ) (hkdl : Kept d pre T γ.dropLast) :
    ∃ v ∈ T.S, v <+: γ ∧ γ.length = v.length + 4 * rho d pre T v := by
  have hnk0 : ¬ Kept d pre T γ := hnk
  unfold Kept at hnk
  push Not at hnk
  obtain ⟨v, hvS, hvγ, hge⟩ := hnk
  have h1 := one_le_rho hd hT hvS
  have hne : v ≠ γ := by
    rintro rfl
    omega
  have hγne : γ ≠ [] := by
    rintro rfl
    exact hnk0 (kept_nil hd hT)
  have hvdl : v <+: γ.dropLast := prefix_dropLast_of_ne hvγ hne
  have hlt := hkdl v hvS hvdl
  have hlen : γ.dropLast.length = γ.length - 1 := List.length_dropLast
  have hpos : 1 ≤ γ.length := List.length_pos_iff.2 hγne
  exact ⟨v, hvS, hvγ, by omega⟩

open Classical in
lemma new_leaves_mass_le (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {x : V} {pre : Option V}
    {T : Cut V d} (hT : IsCut G d x pre T) :
    ∑ γ ∈ T.S.filter (fun w => ¬ Kept d pre T w ∧ Kept d pre T w.dropLast),
        ((d : ℝ)⁻¹) ^ (2 * γ.length) ≤
      leafMass d pre T := by
  classical
  have hd1 : 1 ≤ d := by omega
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hdi : (0 : ℝ) ≤ (d : ℝ)⁻¹ := inv_nonneg.2 hd0.le
  set Pnew := T.S.filter (fun w => ¬ Kept d pre T w ∧ Kept d pre T w.dropLast) with hPnew
  let M : List (Fin (d + 1)) → Finset (List (Fin (d + 1))) :=
    fun v => (T.S ∪ T.P).filter (fun γ => v <+: γ ∧ γ.length = v.length + 4 * rho d pre T v)
  have hsub : Pnew ⊆ T.S.biUnion M := by
    intro γ hγ
    rw [hPnew, mem_filter] at hγ
    obtain ⟨v, hvS, hvγ, hlen⟩ := first_mark_witness hd1 hT hγ.1 hγ.2.1 hγ.2.2
    exact mem_biUnion.2 ⟨v, hvS, mem_filter.2 ⟨mem_union_left _ hγ.1, hvγ, hlen⟩⟩
  have hstep1 : ∑ γ ∈ Pnew, ((d : ℝ)⁻¹) ^ (2 * γ.length) ≤
      ∑ v ∈ T.S, 2 * (((d : ℝ)⁻¹) ^ 2) ^ (rho d pre T v) *
        ((d : ℝ)⁻¹) ^ (2 * (v.length + rho d pre T v)) := by
    calc ∑ γ ∈ Pnew, ((d : ℝ)⁻¹) ^ (2 * γ.length)
        ≤ ∑ γ ∈ T.S.biUnion M, ((d : ℝ)⁻¹) ^ (2 * γ.length) :=
          sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => pow_nonneg hdi _)
      _ ≤ ∑ v ∈ T.S, ∑ γ ∈ M v, ((d : ℝ)⁻¹) ^ (2 * γ.length) :=
          sum_biUnion_le T.S M _ (fun _ => pow_nonneg hdi _)
      _ ≤ ∑ v ∈ T.S, 2 * (((d : ℝ)⁻¹) ^ 2) ^ (rho d pre T v) *
            ((d : ℝ)⁻¹) ^ (2 * (v.length + rho d pre T v)) := by
          refine sum_le_sum fun v hv => ?_
          have h1 : 1 ≤ rho d pre T v := one_le_rho hd1 hT hv
          have hcard : (M v).card ≤ 2 * d ^ (4 * rho d pre T v) := by
            have e : 4 * rho d pre T v = (4 * rho d pre T v - 1) + 1 := by omega
            simpa only [M, ← e] using card_desc_le hd1 hdeg hT v (4 * rho d pre T v - 1)
          have hcardR : ((M v).card : ℝ) ≤ 2 * (d : ℝ) ^ (4 * rho d pre T v) := by
            exact_mod_cast hcard
          have hsum_eq : ∑ γ ∈ M v, ((d : ℝ)⁻¹) ^ (2 * γ.length) =
              ((M v).card : ℝ) * ((d : ℝ)⁻¹) ^ (2 * (v.length + 4 * rho d pre T v)) := by
            rw [Finset.sum_congr rfl (fun γ hγ => by rw [(mem_filter.1 hγ).2.2]),
              Finset.sum_const, nsmul_eq_mul]
          rw [hsum_eq]
          have hmul : ((M v).card : ℝ) * ((d : ℝ)⁻¹) ^ (2 * (v.length + 4 * rho d pre T v)) ≤
              (2 * (d : ℝ) ^ (4 * rho d pre T v)) *
                ((d : ℝ)⁻¹) ^ (2 * (v.length + 4 * rho d pre T v)) :=
            mul_le_mul_of_nonneg_right hcardR (pow_nonneg hdi _)
          have hcancel : (d : ℝ) ^ (4 * rho d pre T v) * ((d : ℝ)⁻¹) ^ (4 * rho d pre T v) = 1 := by
            rw [← mul_pow, mul_inv_cancel₀ hd0.ne', one_pow]
          have halg : (2 * (d : ℝ) ^ (4 * rho d pre T v)) *
              ((d : ℝ)⁻¹) ^ (2 * (v.length + 4 * rho d pre T v)) =
              2 * (((d : ℝ)⁻¹) ^ 2) ^ (rho d pre T v) *
                ((d : ℝ)⁻¹) ^ (2 * (v.length + rho d pre T v)) := by
            have he : 2 * (v.length + 4 * rho d pre T v) =
                4 * rho d pre T v + (2 * rho d pre T v + 2 * (v.length + rho d pre T v)) := by omega
            have hpm : ((d : ℝ)⁻¹) ^ (2 * rho d pre T v) = (((d : ℝ)⁻¹) ^ 2) ^ (rho d pre T v) :=
              pow_mul _ 2 (rho d pre T v)
            rw [he, pow_add, pow_add, hpm]
            calc 2 * (d : ℝ) ^ (4 * rho d pre T v) *
                  (((d : ℝ)⁻¹) ^ (4 * rho d pre T v) *
                    ((((d : ℝ)⁻¹) ^ 2) ^ (rho d pre T v) *
                      ((d : ℝ)⁻¹) ^ (2 * (v.length + rho d pre T v))))
                = 2 * ((d : ℝ) ^ (4 * rho d pre T v) * ((d : ℝ)⁻¹) ^ (4 * rho d pre T v)) *
                    (((d : ℝ)⁻¹) ^ 2) ^ (rho d pre T v) *
                    ((d : ℝ)⁻¹) ^ (2 * (v.length + rho d pre T v)) := by ring
              _ = _ := by rw [hcancel, mul_one]
          linarith
  -- Charge each `v ∈ T.S` to a closest old leaf (real in `T.P` or vacant on `T.S`).
  let hasReal (v : List (Fin (d + 1))) : Prop :=
    ∃ γ ∈ T.P, v <+: γ ∧ γ.length - v.length = rho d pre T v
  let S1 := T.S.filter hasReal
  let S2 := T.S.filter (fun v => ¬ hasReal v)
  have hsplit : ∑ v ∈ T.S, 2 * (((d : ℝ)⁻¹) ^ 2) ^ (rho d pre T v) *
      ((d : ℝ)⁻¹) ^ (2 * (v.length + rho d pre T v)) =
      (∑ v ∈ S1, 2 * (((d : ℝ)⁻¹) ^ 2) ^ (rho d pre T v) *
        ((d : ℝ)⁻¹) ^ (2 * (v.length + rho d pre T v))) +
      (∑ v ∈ S2, 2 * (((d : ℝ)⁻¹) ^ 2) ^ (rho d pre T v) *
        ((d : ℝ)⁻¹) ^ (2 * (v.length + rho d pre T v))) := by
    exact (Finset.sum_filter_add_sum_filter_not T.S hasReal _).symm
  -- Real closest leaves (`S1` → `T.P`)
  let φ1 : List (Fin (d + 1)) → List (Fin (d + 1)) :=
    fun v => if h : hasReal v then Classical.choose h else []
  have hφ1_spec : ∀ v ∈ S1, φ1 v ∈ T.P ∧ v <+: φ1 v ∧ (φ1 v).length - v.length = rho d pre T v := by
    intro v hv
    have hr : hasReal v := (mem_filter.1 hv).2
    simpa [φ1, dif_pos hr] using Classical.choose_spec hr
  have hS1_le : ∑ v ∈ S1, 2 * (((d : ℝ)⁻¹) ^ 2) ^ (rho d pre T v) *
      ((d : ℝ)⁻¹) ^ (2 * (v.length + rho d pre T v)) ≤
      ∑ γ ∈ T.P, ((d : ℝ)⁻¹) ^ (2 * γ.length) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := φ1) (t := T.P) (fun v hv => (hφ1_spec v hv).1)]
    refine sum_le_sum fun γ hγ => ?_
    set F := S1.filter (fun v => φ1 v = γ)
    have hF_prop : ∀ v ∈ F, v ∈ T.S ∧ v <+: γ ∧ γ.length - v.length = rho d pre T v ∧
        v.length + rho d pre T v = γ.length := by
      intro v hv
      have hv1 : v ∈ S1 := (mem_filter.1 hv).1
      have hvφ : φ1 v = γ := (mem_filter.1 hv).2
      have hsp := hφ1_spec v hv1
      rw [hvφ] at hsp
      have hle := hsp.2.1.length_le
      exact ⟨(mem_filter.1 hv1).1, hsp.2.1, hsp.2.2, by omega⟩
    have hfactor : ∑ v ∈ F, 2 * (((d : ℝ)⁻¹) ^ 2) ^ (rho d pre T v) *
        ((d : ℝ)⁻¹) ^ (2 * (v.length + rho d pre T v)) =
        (2 * ((d : ℝ)⁻¹) ^ (2 * γ.length)) * ∑ v ∈ F, (((d : ℝ)⁻¹) ^ 2) ^ (rho d pre T v) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [(hF_prop v hv).2.2.2]
      ring
    rw [hfactor]
    have hinj : Set.InjOn (rho d pre T) (F : Set (List (Fin (d + 1)))) := by
      intro v1 hv1 v2 hv2 heq
      have p1 := hF_prop v1 hv1
      have p2 := hF_prop v2 hv2
      have hL1 := p1.2.1.length_le
      have hL2 := p2.2.1.length_le
      exact prefix_eq_of_length_eq p1.2.1 p2.2.1 (by omega)
    have himg_sub : F.image (rho d pre T) ⊆ Finset.Icc 1 γ.length := by
      intro k hk
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hk
      have pv := hF_prop v hv
      have h1 := one_le_rho hd1 hT pv.1
      exact Finset.mem_Icc.2 ⟨h1, by omega⟩
    have hsum_F : ∑ v ∈ F, (((d : ℝ)⁻¹) ^ 2) ^ (rho d pre T v) ≤ 1 / 2 := by
      rw [← Finset.sum_image (f := fun k => (((d : ℝ)⁻¹) ^ 2) ^ k) hinj]
      exact (sum_le_sum_of_subset_of_nonneg himg_sub (fun _ _ _ => by positivity)).trans
        (geom_sum_le_half hd γ.length)
    have hnn : 0 ≤ 2 * ((d : ℝ)⁻¹) ^ (2 * γ.length) := by positivity
    calc (2 * ((d : ℝ)⁻¹) ^ (2 * γ.length)) * ∑ v ∈ F, (((d : ℝ)⁻¹) ^ 2) ^ (rho d pre T v)
        ≤ (2 * ((d : ℝ)⁻¹) ^ (2 * γ.length)) * (1 / 2) := mul_le_mul_of_nonneg_left hsum_F hnn
      _ = ((d : ℝ)⁻¹) ^ (2 * γ.length) := by ring
  -- Vacant closest leaves (`S2` → `T.S` with `0 < missing`)
  have hvac_ex : ∀ v ∈ S2, ∃ γ ∈ T.S, v <+: γ ∧ 0 < missing d pre T γ ∧
      γ.length + 1 - v.length = rho d pre T v := by
    intro v hv
    have hvS : v ∈ T.S := (mem_filter.1 hv).1
    have hnr : ¬ hasReal v := (mem_filter.1 hv).2
    rcases mem_relDepths.1 (rho_mem hd1 hvS) with ⟨γ, ⟨hγ, hpre⟩, heq⟩ | ⟨γ, ⟨hγ, hpre, hm⟩, heq⟩
    · exact absurd ⟨γ, hγ, hpre, heq⟩ hnr
    · exact ⟨γ, hγ, hpre, hm, heq⟩
  let φ2 : List (Fin (d + 1)) → List (Fin (d + 1)) :=
    fun v => if h : v ∈ S2 then Classical.choose (hvac_ex v h) else []
  have hφ2_spec : ∀ v ∈ S2, φ2 v ∈ T.S ∧ v <+: φ2 v ∧ 0 < missing d pre T (φ2 v) ∧
      (φ2 v).length + 1 - v.length = rho d pre T v := by
    intro v hv
    simpa [φ2, dif_pos hv] using Classical.choose_spec (hvac_ex v hv)
  have hS2_le : ∑ v ∈ S2, 2 * (((d : ℝ)⁻¹) ^ 2) ^ (rho d pre T v) *
      ((d : ℝ)⁻¹) ^ (2 * (v.length + rho d pre T v)) ≤
      ∑ γ ∈ T.S, (missing d pre T γ : ℝ) * ((d : ℝ)⁻¹) ^ (2 * (γ.length + 1)) := by
    set Sm := T.S.filter (fun γ => 0 < missing d pre T γ)
    have hmaps : ∀ v ∈ S2, φ2 v ∈ Sm := fun v hv =>
      mem_filter.2 ⟨(hφ2_spec v hv).1, (hφ2_spec v hv).2.2.1⟩
    rw [← Finset.sum_fiberwise_of_maps_to (g := φ2) (t := Sm) hmaps]
    refine (sum_le_sum fun γ hγ => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun _ _ _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hdi _)))
    have hγm : 0 < missing d pre T γ := (mem_filter.1 hγ).2
    set F := S2.filter (fun v => φ2 v = γ)
    have hF_prop : ∀ v ∈ F, v ∈ T.S ∧ v <+: γ ∧ γ.length + 1 - v.length = rho d pre T v ∧
        v.length + rho d pre T v = γ.length + 1 := by
      intro v hv
      have hv2 : v ∈ S2 := (mem_filter.1 hv).1
      have hvφ : φ2 v = γ := (mem_filter.1 hv).2
      have hsp := hφ2_spec v hv2
      rw [hvφ] at hsp
      have hle := hsp.2.1.length_le
      exact ⟨(mem_filter.1 hv2).1, hsp.2.1, hsp.2.2.2, by omega⟩
    have hfactor : ∑ v ∈ F, 2 * (((d : ℝ)⁻¹) ^ 2) ^ (rho d pre T v) *
        ((d : ℝ)⁻¹) ^ (2 * (v.length + rho d pre T v)) =
        (2 * ((d : ℝ)⁻¹) ^ (2 * (γ.length + 1))) * ∑ v ∈ F, (((d : ℝ)⁻¹) ^ 2) ^ (rho d pre T v) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [(hF_prop v hv).2.2.2]
      ring
    rw [hfactor]
    have hinj : Set.InjOn (rho d pre T) (F : Set (List (Fin (d + 1)))) := by
      intro v1 hv1 v2 hv2 heq
      have p1 := hF_prop v1 hv1
      have p2 := hF_prop v2 hv2
      have hL1 := p1.2.1.length_le
      have hL2 := p2.2.1.length_le
      exact prefix_eq_of_length_eq p1.2.1 p2.2.1 (by omega)
    have himg_sub : F.image (rho d pre T) ⊆ Finset.Icc 1 (γ.length + 1) := by
      intro k hk
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hk
      have pv := hF_prop v hv
      have h1 := one_le_rho hd1 hT pv.1
      exact Finset.mem_Icc.2 ⟨h1, by omega⟩
    have hsum_F : ∑ v ∈ F, (((d : ℝ)⁻¹) ^ 2) ^ (rho d pre T v) ≤ 1 / 2 := by
      rw [← Finset.sum_image (f := fun k => (((d : ℝ)⁻¹) ^ 2) ^ k) hinj]
      exact (sum_le_sum_of_subset_of_nonneg himg_sub (fun _ _ _ => by positivity)).trans
        (geom_sum_le_half hd (γ.length + 1))
    have hnn : 0 ≤ 2 * ((d : ℝ)⁻¹) ^ (2 * (γ.length + 1)) := by positivity
    have hm1 : (1 : ℝ) ≤ (missing d pre T γ : ℝ) := by exact_mod_cast hγm
    calc (2 * ((d : ℝ)⁻¹) ^ (2 * (γ.length + 1))) * ∑ v ∈ F, (((d : ℝ)⁻¹) ^ 2) ^ (rho d pre T v)
        ≤ (2 * ((d : ℝ)⁻¹) ^ (2 * (γ.length + 1))) * (1 / 2) := mul_le_mul_of_nonneg_left hsum_F hnn
      _ = ((d : ℝ)⁻¹) ^ (2 * (γ.length + 1)) := by ring
      _ ≤ (missing d pre T γ : ℝ) * ((d : ℝ)⁻¹) ^ (2 * (γ.length + 1)) :=
          le_mul_of_one_le_left (pow_nonneg hdi _) hm1
  unfold leafMass
  linarith

open Classical in
lemma balCut_leafMass_le (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {x : V} {pre : Option V}
    {T : Cut V d} (hT : IsCut G d x pre T) :
    leafMass d pre (balCut d pre T) ≤ (2 : ℝ) * leafMass d pre T := by
  have hdi : (0 : ℝ) ≤ (d : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  set Pold := T.P.filter (fun w => Kept d pre T w.dropLast)
  set Pnew := T.S.filter (fun w => ¬ Kept d pre T w ∧ Kept d pre T w.dropLast)
  have hdisj : Disjoint Pold Pnew :=
    Disjoint.mono (filter_subset _ _) (filter_subset _ _) hT.disj.symm
  have hP_sum : ∑ γ ∈ (balCut d pre T).P, ((d : ℝ)⁻¹) ^ (2 * γ.length) =
      (∑ γ ∈ Pold, ((d : ℝ)⁻¹) ^ (2 * γ.length)) +
      (∑ γ ∈ Pnew, ((d : ℝ)⁻¹) ^ (2 * γ.length)) := by
    change ∑ γ ∈ Pold ∪ Pnew, ((d : ℝ)⁻¹) ^ (2 * γ.length) = _
    exact Finset.sum_union hdisj
  have hPold_le : ∑ γ ∈ Pold, ((d : ℝ)⁻¹) ^ (2 * γ.length) ≤
      ∑ γ ∈ T.P, ((d : ℝ)⁻¹) ^ (2 * γ.length) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => pow_nonneg hdi _)
  have hS_le : ∑ γ ∈ (balCut d pre T).S,
        (missing d pre (balCut d pre T) γ : ℝ) * ((d : ℝ)⁻¹) ^ (2 * (γ.length + 1)) ≤
      ∑ γ ∈ T.S, (missing d pre T γ : ℝ) * ((d : ℝ)⁻¹) ^ (2 * (γ.length + 1)) := by
    have heq : ∑ γ ∈ (balCut d pre T).S,
          (missing d pre (balCut d pre T) γ : ℝ) * ((d : ℝ)⁻¹) ^ (2 * (γ.length + 1)) =
        ∑ γ ∈ (balCut d pre T).S,
          (missing d pre T γ : ℝ) * ((d : ℝ)⁻¹) ^ (2 * (γ.length + 1)) :=
      Finset.sum_congr rfl fun γ hγ => by rw [balCut_missing_eq hγ]
    rw [heq]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hdi _))
  have hPnew_le := new_leaves_mass_le hd hdeg hT
  unfold leafMass at hPnew_le ⊢
  rw [hP_sum]
  linarith

end bal

end CritFPTAS.SCCutsPre.N.cut_bal_aux

namespace CritFPTAS.SCCutsPre.N

open CritFPTAS.SCCutsPre CritFPTAS.SCCutsPre.N.cut_bal_aux

/-- **[CUT-BAL]** (`proof/cuts.md:47`). -/
theorem cut_bal_proof {d : ℕ} (hd : 2 ≤ d) : CutBalStmt d := by
  refine ⟨2, fun V _ _ G _ hdeg x pre T hT => ?_⟩
  have hd1 : 1 ≤ d := by omega
  refine ⟨balCut d pre T, balCut_isCut hd1 hT, balCut_shortening, balCut_isBal hd1 hT,
    fun m hm => balCut_depthLe hd1 hm, ?_⟩
  simpa using balCut_leafMass_le hd hdeg hT

end CritFPTAS.SCCutsPre.N
