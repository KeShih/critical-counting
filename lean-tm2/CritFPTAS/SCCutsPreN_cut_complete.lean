import CritFPTAS.SCCutsPreStmts
import CritFPTAS.SCCutsPreN_p1_profile

/-!
# CUTS-PRE node [CUT-COMPLETE] `cut_complete`: proof of `CutCompleteStmt` (`cuts.md:22`)
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CritFPTAS.SCCutsPre.N.cut_complete_aux

open CritFPTAS.SCCutsPre

/-! ### List, index, and summation helpers -/

private lemma inv_pow_rIdx_le {d : ℕ} (hd : 2 ≤ d) {v : ℝ} (hv : 0 < v) :
    ((d : ℝ)⁻¹) ^ SCTransport.rIdx d v ≤ v := by
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hd0 : (0 : ℝ) < d := by linarith
  unfold SCTransport.rIdx
  set t := Real.logb d (1 / v) with ht_def
  have ht : t ≤ ((⌈t⌉₊ : ℕ) : ℝ) := Nat.le_ceil t
  have h1 : (d : ℝ) ^ t = 1 / v := Real.rpow_logb hd0 (ne_of_gt hd1) (by positivity)
  have h2 : (d : ℝ) ^ t ≤ (d : ℝ) ^ ((⌈t⌉₊ : ℕ) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hd1.le ht
  rw [Real.rpow_natCast, h1] at h2
  rw [inv_pow]
  have hpos : 0 < (d : ℝ) ^ ⌈t⌉₊ := by positivity
  rw [inv_le_comm₀ hpos hv]
  simpa [one_div] using h2

private lemma dropLast_mem_S {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} {x : V} {pre : Option V} {T : Cut V d} (hT : IsCut G d x pre T)
    {γ' : List (Fin (d + 1))} {i : Fin (d + 1)} (h : γ' ++ [i] ∈ T.S ∪ T.P) : γ' ∈ T.S := by
  have := hT.par_mem (γ' ++ [i]) h (by simp)
  simpa using this

private lemma isGeod_of_shortening {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    {Gm : SimpleGraph V} {x : V} {T T' : Cut V d}
    (hs : IsShortening d T' T) (hg : IsGeod d Gm x T) : IsGeod d Gm x T' := by
  intro γ hγ
  have hmem : γ ∈ T.S ∪ T.P := by
    rcases Finset.mem_union.1 hγ with h | h
    · exact Finset.mem_union_left _ (hs.1 h)
    · exact hs.2.1 h
  rw [hs.2.2 γ hγ]
  exact hg γ hmem

lemma singleton_prefix_iff {α : Type*} (k : α) (γ : List α) : [k] <+: γ ↔ γ.head? = some k := by
  cases γ with
  | nil => simp
  | cons b l => simp [List.cons_prefix_cons, eq_comm]

lemma head?_of_prefix {α : Type*} {v γ : List α} (h : v <+: γ) (hv : v ≠ []) :
    γ.head? = v.head? := by
  obtain ⟨t, rfl⟩ := h
  cases v with
  | nil => exact absurd rfl hv
  | cons b l => simp

lemma head?_concat {α : Type*} {γ : List α} (i : α) (hγ : γ ≠ []) :
    (γ ++ [i]).head? = γ.head? := by
  cases γ with
  | nil => exact absurd rfl hγ
  | cons b l => simp

lemma sum_union_le {ι : Type*} [DecidableEq ι] {s t : Finset ι} {f : ι → ℝ}
    (hf : ∀ i ∈ s ∪ t, 0 ≤ f i) : ∑ i ∈ s ∪ t, f i ≤ ∑ i ∈ s, f i + ∑ i ∈ t, f i := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have h0 : 0 ≤ ∑ i ∈ s ∩ t, f i :=
    sum_nonneg fun i hi => hf i (mem_union_left _ (mem_inter.1 hi).1)
  linarith

/-! ### Generic facts on cut presentations -/

section generic

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

lemma mem_relDepths {pre : Option V} {T : Cut V d} {v : List (Fin (d + 1))} {r : ℕ} :
    r ∈ relDepths d pre T v ↔
      (∃ γ, (γ ∈ T.P ∧ v <+: γ) ∧ γ.length - v.length = r) ∨
      (∃ γ, (γ ∈ T.S ∧ v <+: γ ∧ 0 < missing d pre T γ) ∧ γ.length + 1 - v.length = r) := by
  simp only [relDepths, mem_union, mem_image, mem_filter]

/-- Every interior word has a leaf (real or vacant) strictly below it (`cuts.md:3`). -/
lemma exists_leaf_below (hd : 1 ≤ d) (pre : Option V) (T : Cut V d) {c : List (Fin (d + 1))}
    (hc : c ∈ T.S) :
    (∃ γ ∈ T.P, c <+: γ ∧ c.length + 1 ≤ γ.length) ∨
      (∃ γ ∈ T.S, c <+: γ ∧ 0 < missing d pre T γ) := by
  obtain ⟨γ, hγ, hmax⟩ := Finset.exists_max_image (T.S.filter (fun γ => c <+: γ)) List.length
    ⟨c, mem_filter.2 ⟨hc, List.prefix_refl c⟩⟩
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
    · refine ⟨γ ++ [i], hP, hγ.2.trans (List.prefix_append _ _), ?_⟩
      have := hγ.2.length_le
      simp only [List.length_append, List.length_singleton]
      omega

/-- The root carries some leaf depth. -/
lemma exists_root_relDepth (hd : 1 ≤ d) (pre : Option V) (T : Cut V d) (hroot : [] ∈ T.S) :
    ∃ b, b ∈ relDepths d pre T [] := by
  rcases exists_leaf_below hd pre T hroot with ⟨γ, hγ, -, -⟩ | ⟨γ, hγ, -, hm⟩
  · exact ⟨_, mem_relDepths.2 (Or.inl ⟨γ, ⟨hγ, List.nil_prefix⟩, rfl⟩)⟩
  · exact ⟨_, mem_relDepths.2 (Or.inr ⟨γ, ⟨hγ, List.nil_prefix, hm⟩, rfl⟩)⟩

/-- A single leaf at depth `b` weighs `d^{-2b}` in `leafMass`. -/
lemma pow_le_leafMass_of_mem_root {pre : Option V} {T : Cut V d} {b : ℕ}
    (hb : b ∈ relDepths d pre T []) : ((d : ℝ)⁻¹) ^ (2 * b) ≤ leafMass d pre T := by
  have hdi : (0 : ℝ) ≤ (d : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  have h1 : 0 ≤ ∑ γ ∈ T.P, ((d : ℝ)⁻¹) ^ (2 * γ.length) :=
    sum_nonneg fun _ _ => pow_nonneg hdi _
  have h2 : 0 ≤ ∑ γ ∈ T.S, (missing d pre T γ : ℝ) * ((d : ℝ)⁻¹) ^ (2 * (γ.length + 1)) :=
    sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hdi _)
  unfold leafMass
  rcases mem_relDepths.1 hb with ⟨γ, ⟨hγ, -⟩, rfl⟩ | ⟨γ, ⟨hγ, -, hm⟩, rfl⟩
  · simp only [List.length_nil, Nat.sub_zero]
    have := single_le_sum (f := fun γ => ((d : ℝ)⁻¹) ^ (2 * γ.length))
      (fun _ _ => pow_nonneg hdi _) hγ
    linarith
  · simp only [List.length_nil, Nat.sub_zero]
    have := single_le_sum
      (f := fun γ => (missing d pre T γ : ℝ) * ((d : ℝ)⁻¹) ^ (2 * (γ.length + 1)))
      (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hdi _)) hγ
    have hm1 : (1 : ℝ) ≤ missing d pre T γ := by exact_mod_cast hm
    have : ((d : ℝ)⁻¹) ^ (2 * (γ.length + 1)) ≤
        (missing d pre T γ : ℝ) * ((d : ℝ)⁻¹) ^ (2 * (γ.length + 1)) :=
      le_mul_of_one_le_left (pow_nonneg hdi _) hm1
    linarith

/-- Leaf depths at the root are positive. -/
lemma one_le_of_mem_root {pre : Option V} {T : Cut V d} (hroot : [] ∈ T.S)
    (hdisj : Disjoint T.S T.P) {b : ℕ} (hb : b ∈ relDepths d pre T []) : 1 ≤ b := by
  rcases mem_relDepths.1 hb with ⟨γ, ⟨hγ, -⟩, rfl⟩ | ⟨γ, ⟨hγ, -, hm⟩, rfl⟩
  · have hne : γ ≠ [] := by
      rintro rfl
      exact Finset.disjoint_left.1 hdisj hroot hγ
    simp only [List.length_nil, Nat.sub_zero]
    exact List.length_pos_iff.2 hne
  · simp

/-- Balance at the root from the mass and depth bounds (`cuts.md:22`). -/
lemma root_bal (hd : 2 ≤ d) {pre : Option V} {T : Cut V d} (hroot : [] ∈ T.S)
    (hdisj : Disjoint T.S T.P) {n C : ℕ} {Vi : ℝ} (hdep : DepthLe d pre T (n + C))
    (hmass : leafMass d pre T ≤ (C : ℝ) * Vi) (hVi : Vi ≤ (d : ℝ) * ((d : ℝ)⁻¹) ^ n) :
    ∀ a ∈ relDepths d pre T [], ∀ b ∈ relDepths d pre T [], a ≤ (2 * C + 2) * b := by
  intro a ha b hb
  have ha' : a ≤ n + C := by
    rcases mem_relDepths.1 ha with ⟨γ, ⟨hγ, -⟩, rfl⟩ | ⟨γ, ⟨hγ, -, hm⟩, rfl⟩
    · simpa using hdep.1 γ hγ
    · simpa using hdep.2 γ hγ hm
  have hb1 : 1 ≤ b := one_le_of_mem_root hroot hdisj hb
  have hpow := pow_le_leafMass_of_mem_root hb
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have key : ((d : ℝ)⁻¹) ^ (2 * b) ≤ (C : ℝ) * ((d : ℝ) * ((d : ℝ)⁻¹) ^ n) :=
    hpow.trans (hmass.trans (mul_le_mul_of_nonneg_left hVi (Nat.cast_nonneg _)))
  have hn : n < C + 1 + 2 * b := by
    by_contra hcon
    push Not at hcon
    have hpos : (0 : ℝ) < (d : ℝ) ^ (2 * b) * (d : ℝ) ^ n := by positivity
    have e0 := mul_le_mul_of_nonneg_right key hpos.le
    have l : ((d : ℝ)⁻¹) ^ (2 * b) * ((d : ℝ) ^ (2 * b) * (d : ℝ) ^ n) = (d : ℝ) ^ n := by
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hd0.ne', one_pow, one_mul]
    have hinv : ((d : ℝ)⁻¹) ^ n * (d : ℝ) ^ n = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hd0.ne', one_pow]
    have r : (C : ℝ) * ((d : ℝ) * ((d : ℝ)⁻¹) ^ n) * ((d : ℝ) ^ (2 * b) * (d : ℝ) ^ n) =
        (C : ℝ) * (d : ℝ) ^ (1 + 2 * b) := by
      calc _ = (C : ℝ) * ((d : ℝ) * (d : ℝ) ^ (2 * b)) * (((d : ℝ)⁻¹) ^ n * (d : ℝ) ^ n) := by
              ring
        _ = _ := by rw [hinv, mul_one, pow_add, pow_one]
    rw [l, r] at e0
    have e2 : d ^ n ≤ C * d ^ (1 + 2 * b) := by exact_mod_cast e0
    have e3 : C * d ^ (1 + 2 * b) < d ^ C * d ^ (1 + 2 * b) :=
      Nat.mul_lt_mul_of_pos_right (Nat.lt_pow_self (by omega)) (by positivity)
    have e4 : d ^ n < d ^ (C + (1 + 2 * b)) := by rw [pow_add]; omega
    have := (Nat.pow_lt_pow_iff_right (by omega)).1 e4
    omega
  calc a ≤ 2 * C + 2 * b := by omega
    _ ≤ (2 * C + 2) * b := by nlinarith

variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A non-root interior word has at most `d` used slots. -/
lemma kidCount_le (hdeg : ∀ v, G.degree v ≤ d + 1) {x : V} {pre : Option V} {T : Cut V d}
    (hT : IsCut G d x pre T) {γ : List (Fin (d + 1))} (hγ : γ ∈ T.S) (hne : γ ≠ []) :
    kidCount d T γ ≤ d := by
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

/-- The words of a root branch at depth `k+1` number at most `d^k`. -/
lemma card_level_le (hdeg : ∀ v, G.degree v ≤ d + 1) {x : V} {pre : Option V} {T : Cut V d}
    (hT : IsCut G d x pre T) (ia : Fin (d + 1)) :
    ∀ k : ℕ, ((T.S ∪ T.P).filter (fun γ => γ.length = k + 1 ∧ γ.head? = some ia)).card ≤
      d ^ k := by
  intro k
  induction k with
  | zero =>
    rw [pow_zero, card_le_one]
    intro u hu w hw
    simp only [mem_filter] at hu hw
    obtain ⟨-, hu1, hu2⟩ := hu
    obtain ⟨-, hw1, hw2⟩ := hw
    match u, w, hu1, hw1 with
    | [u'], [w'], _, _ =>
      simp only [List.head?_cons, Option.some.injEq] at hu2 hw2
      rw [hu2, hw2]
  | succ k ih =>
    set LS := T.S.filter (fun γ => γ.length = k + 1 ∧ γ.head? = some ia) with hLS
    have hsub : ((T.S ∪ T.P).filter (fun γ => γ.length = k + 1 + 1 ∧ γ.head? = some ia)) ⊆
        LS.biUnion (fun γ => (univ.filter (fun i : Fin (d + 1) => γ ++ [i] ∈ T.S ∪ T.P)).image
          (fun i => γ ++ [i])) := by
      intro δ hδ
      simp only [mem_filter] at hδ
      obtain ⟨hδm, hδl, hδh⟩ := hδ
      rcases List.eq_nil_or_concat δ with h | ⟨γ, i, rfl⟩
      · subst h; simp at hδl
      · simp only [List.concat_eq_append] at hδm hδl hδh ⊢
        have hγne : γ ≠ [] := by rintro rfl; simp at hδl
        rw [mem_biUnion]
        refine ⟨γ, mem_filter.2 ⟨dropLast_mem_S hT hδm, ?_, ?_⟩, ?_⟩
        · simp only [List.length_append, List.length_singleton] at hδl; omega
        · rw [head?_concat i hγne] at hδh; exact hδh
        · rw [mem_image]; exact ⟨i, mem_filter.2 ⟨mem_univ _, hδm⟩, rfl⟩
    have hLSL : LS ⊆ (T.S ∪ T.P).filter (fun γ => γ.length = k + 1 ∧ γ.head? = some ia) :=
      filter_subset_filter _ subset_union_left
    calc _ ≤ _ := card_le_card hsub
      _ ≤ ∑ γ ∈ LS, ((univ.filter (fun i : Fin (d + 1) => γ ++ [i] ∈ T.S ∪ T.P)).image
            (fun i => γ ++ [i])).card := card_biUnion_le
      _ ≤ ∑ _γ ∈ LS, d := by
          refine sum_le_sum fun γ hγ => card_image_le.trans ?_
          rw [mem_filter] at hγ
          have hne : γ ≠ [] := by
            intro h; rw [h] at hγ; simp at hγ
          exact kidCount_le hdeg hT hγ.1 hne
      _ = LS.card * d := by rw [sum_const, smul_eq_mul]
      _ ≤ d ^ k * d := Nat.mul_le_mul_right _ ((card_le_card hLSL).trans ih)
      _ = d ^ (k + 1) := (pow_succ _ _).symm

end generic

/-! ### The completed cut -/

section compl

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

/-- The completed cut attaching the truncated `ia`-branch of `T0` to `Tf` (`cuts.md:22`). -/
def compl (T0 Tf : Cut V d) (ia : Fin (d + 1)) (n : ℕ) : Cut V d where
  S := Tf.S ∪ T0.S.filter (fun γ => γ.head? = some ia ∧ γ.length ≤ n)
  P := Tf.P ∪ (T0.P.filter (fun γ => γ.head? = some ia ∧ γ.length ≤ n + 1) ∪
    T0.S.filter (fun γ => γ.head? = some ia ∧ γ.length = n + 1))
  lab := T0.lab

variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Hypotheses for the cut completion construction (`cuts.md:22`). -/
structure Setup (G : SimpleGraph V) [DecidableRel G.Adj] (x a : V) (T0 Tf : Cut V d)
    (ia : Fin (d + 1)) : Prop where
  h0 : IsCut G d x none T0
  hf : IsCut G d x (some a) Tf
  sh : IsShortening d Tf (fwdPart d T0 a)
  ia_mem : [ia] ∈ T0.S ∪ T0.P
  ia_lab : T0.lab [ia] = a

variable {x a : V} {T0 Tf : Cut V d} {ia : Fin (d + 1)}

lemma fwd_cond {γ : List (Fin (d + 1))}
    (h : γ ∈ (fwdPart d T0 a).S ∪ (fwdPart d T0 a).P) :
    ∀ k : Fin (d + 1), [k] <+: γ → T0.lab [k] ≠ a := by
  simp only [fwdPart, mem_union, mem_filter] at h
  rcases h with h | h
  · exact h.2
  · exact h.2

namespace Setup

variable (h : Setup G x a T0 Tf ia)
include h

lemma nb : ∀ γ ∈ Tf.S ∪ Tf.P, γ.head? ≠ some ia := by
  intro γ hγ hb
  have hfw : γ ∈ (fwdPart d T0 a).S ∪ (fwdPart d T0 a).P := by
    rcases mem_union.1 hγ with hS | hP
    · exact mem_union_left _ (h.sh.1 hS)
    · exact h.sh.2.1 hP
  exact fwd_cond hfw ia ((singleton_prefix_iff _ _).2 hb) h.ia_lab

lemma fS : Tf.S ⊆ T0.S := fun _ hγ => (mem_filter.1 (h.sh.1 hγ)).1

lemma fP : Tf.P ⊆ T0.S ∪ T0.P := by
  intro γ hγ
  rcases mem_union.1 (h.sh.2.1 hγ) with h1 | h1
  · exact mem_union_left _ (mem_filter.1 h1).1
  · exact mem_union_right _ (mem_filter.1 h1).1

lemma flab : ∀ γ ∈ Tf.S ∪ Tf.P, Tf.lab γ = T0.lab γ := fun γ hγ => h.sh.2.2 γ hγ

lemma nb_S {γ : List (Fin (d + 1))} (hγ : γ ∈ Tf.S) : γ.head? ≠ some ia :=
  h.nb γ (mem_union_left _ hγ)

lemma nb_P {γ : List (Fin (d + 1))} (hγ : γ ∈ Tf.P) : γ.head? ≠ some ia :=
  h.nb γ (mem_union_right _ hγ)

variable (n : ℕ)

lemma memS_br {γ : List (Fin (d + 1))} (hb : γ.head? = some ia) :
    γ ∈ (compl T0 Tf ia n).S ↔ γ ∈ T0.S ∧ γ.length ≤ n := by
  simp only [compl, mem_union, mem_filter]
  constructor
  · rintro (h1 | h1)
    · exact absurd hb (h.nb_S h1)
    · exact ⟨h1.1, h1.2.2⟩
  · rintro ⟨h1, h2⟩
    exact Or.inr ⟨h1, hb, h2⟩

lemma memP_br {γ : List (Fin (d + 1))} (hb : γ.head? = some ia) :
    γ ∈ (compl T0 Tf ia n).P ↔
      (γ ∈ T0.P ∧ γ.length ≤ n + 1) ∨ (γ ∈ T0.S ∧ γ.length = n + 1) := by
  simp only [compl, mem_union, mem_filter]
  constructor
  · rintro (h1 | (h1 | h1))
    · exact absurd hb (h.nb_P h1)
    · exact Or.inl ⟨h1.1, h1.2.2⟩
    · exact Or.inr ⟨h1.1, h1.2.2⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inr (Or.inl ⟨h1, hb, h2⟩)
    · exact Or.inr (Or.inr ⟨h1, hb, h2⟩)

lemma memS_nbr {γ : List (Fin (d + 1))} (hb : γ.head? ≠ some ia) :
    γ ∈ (compl T0 Tf ia n).S ↔ γ ∈ Tf.S := by
  simp only [compl, mem_union, mem_filter]
  constructor
  · rintro (h1 | h1)
    · exact h1
    · exact absurd h1.2.1 hb
  · exact Or.inl

lemma memP_nbr {γ : List (Fin (d + 1))} (hb : γ.head? ≠ some ia) :
    γ ∈ (compl T0 Tf ia n).P ↔ γ ∈ Tf.P := by
  simp only [compl, mem_union, mem_filter]
  constructor
  · rintro (h1 | (h1 | h1))
    · exact h1
    · exact absurd h1.2.1 hb
    · exact absurd h1.2.1 hb
  · exact Or.inl

lemma SP_br {γ : List (Fin (d + 1))} (hb : γ.head? = some ia) :
    γ ∈ (compl T0 Tf ia n).S ∪ (compl T0 Tf ia n).P ↔
      γ ∈ T0.S ∪ T0.P ∧ γ.length ≤ n + 1 := by
  rw [mem_union, h.memS_br n hb, h.memP_br n hb, mem_union]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨Or.inl h1, by omega⟩
    · exact ⟨Or.inr h1, h2⟩
    · exact ⟨Or.inl h1, by omega⟩
  · rintro ⟨h1 | h1, h2⟩
    · by_cases h3 : γ.length ≤ n
      · exact Or.inl ⟨h1, h3⟩
      · exact Or.inr (Or.inr ⟨h1, by omega⟩)
    · exact Or.inr (Or.inl ⟨h1, h2⟩)

lemma SP_nbr {γ : List (Fin (d + 1))} (hb : γ.head? ≠ some ia) :
    γ ∈ (compl T0 Tf ia n).S ∪ (compl T0 Tf ia n).P ↔ γ ∈ Tf.S ∪ Tf.P := by
  rw [mem_union, mem_union, h.memS_nbr n hb, h.memP_nbr n hb]

lemma S_sub : (compl T0 Tf ia n).S ⊆ T0.S := by
  intro γ hγ
  simp only [compl, mem_union, mem_filter] at hγ
  rcases hγ with h1 | h1
  · exact h.fS h1
  · exact h1.1

lemma P_sub : (compl T0 Tf ia n).P ⊆ T0.S ∪ T0.P := by
  intro γ hγ
  simp only [compl, mem_union, mem_filter] at hγ
  rcases hγ with h1 | (h1 | h1)
  · exact h.fP h1
  · exact mem_union_right _ h1.1
  · exact mem_union_left _ h1.1

lemma SP_sub {γ : List (Fin (d + 1))}
    (hγ : γ ∈ (compl T0 Tf ia n).S ∪ (compl T0 Tf ia n).P) : γ ∈ T0.S ∪ T0.P := by
  rcases mem_union.1 hγ with h1 | h1
  · exact mem_union_left _ (h.S_sub n h1)
  · exact h.P_sub n h1

lemma fS_sub : Tf.S ⊆ (compl T0 Tf ia n).S := fun _ hγ => mem_union_left _ hγ

lemma fSP_sub {γ : List (Fin (d + 1))} (hγ : γ ∈ Tf.S ∪ Tf.P) :
    γ ∈ (compl T0 Tf ia n).S ∪ (compl T0 Tf ia n).P := by
  rcases mem_union.1 hγ with h1 | h1
  · exact mem_union_left _ (mem_union_left _ h1)
  · exact mem_union_right _ (mem_union_left _ h1)

lemma ia_SP : [ia] ∈ (compl T0 Tf ia n).S ∪ (compl T0 Tf ia n).P :=
  (h.SP_br n (by simp)).2 ⟨h.ia_mem, by simp⟩

lemma disj : Disjoint (compl T0 Tf ia n).S (compl T0 Tf ia n).P := by
  rw [Finset.disjoint_left]
  intro γ hS hP
  by_cases hb : γ.head? = some ia
  · rw [h.memS_br n hb] at hS
    rw [h.memP_br n hb] at hP
    rcases hP with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact Finset.disjoint_left.1 h.h0.disj hS.1 h1
    · omega
  · rw [h.memS_nbr n hb] at hS
    rw [h.memP_nbr n hb] at hP
    exact Finset.disjoint_left.1 h.hf.disj hS hP

/-! ### `kidCount` and `missing` on the two parts -/

lemma kidCount_f {γ : List (Fin (d + 1))} (hγ : γ ∈ Tf.S) (hne : γ ≠ []) :
    kidCount d (compl T0 Tf ia n) γ = kidCount d Tf γ := by
  unfold kidCount
  congr 1
  apply filter_congr
  intro i _
  have hb : (γ ++ [i]).head? ≠ some ia := by
    rw [head?_concat i hne]; exact h.nb_S hγ
  exact h.SP_nbr n hb

lemma kidCount_root :
    kidCount d (compl T0 Tf ia n) [] = kidCount d Tf [] + 1 := by
  unfold kidCount
  have e : (univ.filter (fun i : Fin (d + 1) =>
        ([] : List (Fin (d + 1))) ++ [i] ∈ (compl T0 Tf ia n).S ∪ (compl T0 Tf ia n).P)) =
      insert ia (univ.filter (fun i : Fin (d + 1) =>
        ([] : List (Fin (d + 1))) ++ [i] ∈ Tf.S ∪ Tf.P)) := by
    ext i
    simp only [List.nil_append, mem_filter, mem_univ, true_and, mem_insert]
    by_cases hi : i = ia
    · subst hi
      simp only [true_or, iff_true]
      exact h.ia_SP n
    · have hb : [i].head? ≠ some ia := by simpa using hi
      rw [h.SP_nbr n hb]
      simp [hi]
  rw [e, card_insert_of_notMem]
  simp only [List.nil_append, mem_filter, mem_univ, true_and]
  intro hm
  exact h.nb _ hm (by simp)

lemma missing_f {γ : List (Fin (d + 1))} (hγ : γ ∈ Tf.S) :
    missing d none (compl T0 Tf ia n) γ = missing d (some a) Tf γ := by
  unfold missing slotCount
  by_cases hne : γ = []
  · subst hne
    rw [h.kidCount_root n]
    simp
  · rw [h.kidCount_f n hγ hne]
    simp [hne]

lemma kidCount_br {γ : List (Fin (d + 1))} (hb : γ.head? = some ia) (hlen : γ.length ≤ n) :
    kidCount d (compl T0 Tf ia n) γ = kidCount d T0 γ := by
  have hne : γ ≠ [] := by rintro rfl; simp at hb
  unfold kidCount
  congr 1
  apply filter_congr
  intro i _
  have hb' : (γ ++ [i]).head? = some ia := by rw [head?_concat i hne]; exact hb
  rw [h.SP_br n hb']
  simp only [List.length_append, List.length_singleton, and_iff_left_iff_imp]
  intro _; omega

lemma missing_br {γ : List (Fin (d + 1))} (hb : γ.head? = some ia) (hlen : γ.length ≤ n) :
    missing d none (compl T0 Tf ia n) γ = missing d none T0 γ := by
  unfold missing
  rw [h.kidCount_br n hb hlen]

/-! ### The cut conditions -/

theorem isCut : IsCut G d x none (compl T0 Tf ia n) where
  root_mem := mem_union_left _ h.hf.root_mem
  root_lab := h.h0.root_lab
  disj := h.disj n
  par_mem := by
    intro γ hγ hne
    rcases List.eq_nil_or_concat γ with h1 | ⟨γ', i, rfl⟩
    · exact absurd h1 hne
    simp only [List.concat_eq_append, List.dropLast_concat] at hγ ⊢
    by_cases hb : (γ' ++ [i]).head? = some ia
    · obtain ⟨h1, h2⟩ := (h.SP_br n hb).1 hγ
      have hγ' : γ' ∈ T0.S := dropLast_mem_S h.h0 h1
      by_cases h3 : γ' = []
      · subst h3; exact mem_union_left _ h.hf.root_mem
      · rw [head?_concat i h3] at hb
        refine (h.memS_br n hb).2 ⟨hγ', ?_⟩
        simp only [List.length_append, List.length_singleton] at h2
        omega
    · rw [h.SP_nbr n hb] at hγ
      exact h.fS_sub n (dropLast_mem_S h.hf hγ)
  adj := fun γ hγ hne => h.h0.adj γ (h.SP_sub n hγ) hne
  inj := h.h0.inj.mono (coe_subset.2 (h.S_sub n))
  bdry_out := by
    intro γ hγ γ' hγ' e
    rcases mem_union.1 (h.P_sub n hγ) with h1 | h1
    · have := h.h0.inj h1 (h.S_sub n hγ') e
      subst this
      exact Finset.disjoint_left.1 (h.disj n) hγ' hγ
    · exact h.h0.bdry_out γ h1 γ' (h.S_sub n hγ') e
  kids_inj := fun γ i j hi hj e => h.h0.kids_inj γ i j (h.SP_sub n hi) (h.SP_sub n hj) e
  complete := by
    intro γ hγ z hz
    show (γ ≠ [] ∧ z = T0.lab γ.dropLast) ∨ (γ = [] ∧ (none : Option V) = some z) ∨
      ∃ i, γ ++ [i] ∈ (compl T0 Tf ia n).S ∪ (compl T0 Tf ia n).P ∧ T0.lab (γ ++ [i]) = z
    by_cases hb : γ.head? = some ia
    · obtain ⟨h1, h2⟩ := (h.memS_br n hb).1 hγ
      have hne : γ ≠ [] := by rintro rfl; simp at hb
      rcases h.h0.complete γ h1 z hz with h3 | ⟨h3, -⟩ | ⟨i, hi, hl⟩
      · exact Or.inl h3
      · exact absurd h3 hne
      · refine Or.inr (Or.inr ⟨i, (h.SP_br n ?_).2 ⟨hi, ?_⟩, hl⟩)
        · rw [head?_concat i hne]; exact hb
        · simp only [List.length_append, List.length_singleton]; omega
    · rw [h.memS_nbr n hb] at hγ
      have hz' : G.Adj (Tf.lab γ) z := by
        rw [h.flab γ (mem_union_left _ hγ)]; exact hz
      rcases h.hf.complete γ hγ z hz' with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨i, hi, hl⟩
      · refine Or.inl ⟨h3, ?_⟩
        rw [h4]
        apply h.flab
        exact mem_union_left _ (h.hf.par_mem γ (mem_union_left _ hγ) h3)
      · subst h3
        have hza : z = a := (Option.some.inj h4).symm
        refine Or.inr (Or.inr ⟨ia, ?_, ?_⟩)
        · simpa using h.ia_SP n
        · simpa [hza] using h.ia_lab
      · refine Or.inr (Or.inr ⟨i, h.fSP_sub n hi, ?_⟩)
        rw [← h.flab _ hi]; exact hl
  no_back := by
    intro γ i hi
    refine ⟨(h.h0.no_back γ i (h.SP_sub n hi)).1, fun _ => by simp⟩
  pre_out := by
    intro b hb
    cases hb

theorem shortening : IsShortening d (compl T0 Tf ia n) T0 :=
  ⟨h.S_sub n, h.P_sub n, fun _ _ => rfl⟩

theorem cutEq : CutEq d (fwdPart d (compl T0 Tf ia n) a) Tf := by
  have hS : (fwdPart d (compl T0 Tf ia n) a).S = Tf.S := by
    ext γ
    simp only [fwdPart, mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hb : γ.head? = some ia
      · exact absurd h.ia_lab (h2 ia ((singleton_prefix_iff _ _).2 hb))
      · exact (h.memS_nbr n hb).1 h1
    · intro h1
      exact ⟨h.fS_sub n h1, fwd_cond (T0 := T0) (mem_union_left _ (h.sh.1 h1))⟩
  have hP : (fwdPart d (compl T0 Tf ia n) a).P = Tf.P := by
    ext γ
    simp only [fwdPart, mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hb : γ.head? = some ia
      · exact absurd h.ia_lab (h2 ia ((singleton_prefix_iff _ _).2 hb))
      · exact (h.memP_nbr n hb).1 h1
    · intro h1
      exact ⟨mem_union_left _ h1, fwd_cond (T0 := T0) (h.sh.2.1 h1)⟩
  refine ⟨hS, hP, fun γ hγ => ?_⟩
  rw [hS, hP] at hγ
  exact (h.flab γ hγ).symm

/-! ### Depth, mass, and balance of the completed cut -/

lemma depthLe {C₀ C : ℕ} (hC0 : C₀ ≤ C) (hC1 : 1 ≤ C)
    (hdepf : DepthLe d (some a) Tf (n + C₀)) :
    DepthLe d none (compl T0 Tf ia n) (n + C) := by
  refine ⟨?_, ?_⟩
  · intro γ hγ
    simp only [compl, mem_union, mem_filter] at hγ
    rcases hγ with h1 | (h1 | h1)
    · exact (hdepf.1 γ h1).trans (by omega)
    · omega
    · omega
  · intro γ hγ hm
    simp only [compl, mem_union, mem_filter] at hγ
    rcases hγ with h1 | h1
    · rw [h.missing_f n h1] at hm
      exact (hdepf.2 γ h1 hm).trans (by omega)
    · omega

lemma leafMass_le (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) :
    leafMass d none (compl T0 Tf ia n) ≤
      leafMass d (some a) Tf + leafMass d none T0 + ((d : ℝ)⁻¹) ^ n := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hdi : (0 : ℝ) ≤ (d : ℝ)⁻¹ := inv_nonneg.2 hd0.le
  have hdi1 : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ d))
  set Pbr := T0.P.filter (fun γ => γ.head? = some ia ∧ γ.length ≤ n + 1) with hPbr
  set Scap := T0.S.filter (fun γ => γ.head? = some ia ∧ γ.length = n + 1) with hScap
  set Sbr := T0.S.filter (fun γ => γ.head? = some ia ∧ γ.length ≤ n) with hSbr
  have hP1 : ∑ γ ∈ (compl T0 Tf ia n).P, ((d : ℝ)⁻¹) ^ (2 * γ.length) ≤
      (∑ γ ∈ Tf.P, ((d : ℝ)⁻¹) ^ (2 * γ.length)) +
      (∑ γ ∈ Pbr, ((d : ℝ)⁻¹) ^ (2 * γ.length)) +
      (∑ γ ∈ Scap, ((d : ℝ)⁻¹) ^ (2 * γ.length)) := by
    change ∑ γ ∈ Tf.P ∪ (Pbr ∪ Scap), ((d : ℝ)⁻¹) ^ (2 * γ.length) ≤ _
    have h1 := sum_union_le (s := Tf.P) (t := Pbr ∪ Scap)
      (f := fun γ => ((d : ℝ)⁻¹) ^ (2 * γ.length)) (fun _ _ => pow_nonneg hdi _)
    have h2 := sum_union_le (s := Pbr) (t := Scap)
      (f := fun γ => ((d : ℝ)⁻¹) ^ (2 * γ.length)) (fun _ _ => pow_nonneg hdi _)
    linarith
  have hPbr_le : ∑ γ ∈ Pbr, ((d : ℝ)⁻¹) ^ (2 * γ.length) ≤
      ∑ γ ∈ T0.P, ((d : ℝ)⁻¹) ^ (2 * γ.length) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => pow_nonneg hdi _)
  have hScap_le : ∑ γ ∈ Scap, ((d : ℝ)⁻¹) ^ (2 * γ.length) ≤ ((d : ℝ)⁻¹) ^ n := by
    have hconst : ∑ γ ∈ Scap, ((d : ℝ)⁻¹) ^ (2 * γ.length) =
        (Scap.card : ℝ) * ((d : ℝ)⁻¹) ^ (2 * (n + 1)) := by
      rw [sum_congr rfl (fun γ hγ => by rw [(mem_filter.1 hγ).2.2]), sum_const, nsmul_eq_mul]
    rw [hconst]
    have hsub : Scap ⊆ (T0.S ∪ T0.P).filter (fun γ => γ.length = n + 1 ∧ γ.head? = some ia) := by
      intro γ hγ
      rw [mem_filter] at hγ ⊢
      exact ⟨mem_union_left _ hγ.1, hγ.2.2, hγ.2.1⟩
    have hcard : Scap.card ≤ d ^ n :=
      (card_le_card hsub).trans (card_level_le hdeg h.h0 ia n)
    have hcardR : (Scap.card : ℝ) ≤ (d : ℝ) ^ n := by exact_mod_cast hcard
    have hmul : (d : ℝ) ^ n * ((d : ℝ)⁻¹) ^ n = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hd0.ne', one_pow]
    have hsq : ((d : ℝ)⁻¹) ^ 2 ≤ 1 := by nlinarith
    calc (Scap.card : ℝ) * ((d : ℝ)⁻¹) ^ (2 * (n + 1))
        ≤ (d : ℝ) ^ n * ((d : ℝ)⁻¹) ^ (2 * (n + 1)) :=
            mul_le_mul_of_nonneg_right hcardR (pow_nonneg hdi _)
      _ = ((d : ℝ) ^ n * ((d : ℝ)⁻¹) ^ n) * ((d : ℝ)⁻¹) ^ n * ((d : ℝ)⁻¹) ^ 2 := by
            have : 2 * (n + 1) = n + n + 2 := by omega
            rw [this, pow_add, pow_add]; ring
      _ = ((d : ℝ)⁻¹) ^ n * ((d : ℝ)⁻¹) ^ 2 := by rw [hmul, one_mul]
      _ ≤ ((d : ℝ)⁻¹) ^ n * 1 := mul_le_mul_of_nonneg_left hsq (pow_nonneg hdi _)
      _ = ((d : ℝ)⁻¹) ^ n := mul_one _
  have hS1 : ∑ γ ∈ (compl T0 Tf ia n).S,
        (missing d none (compl T0 Tf ia n) γ : ℝ) * ((d : ℝ)⁻¹) ^ (2 * (γ.length + 1)) ≤
      (∑ γ ∈ Tf.S,
        (missing d none (compl T0 Tf ia n) γ : ℝ) * ((d : ℝ)⁻¹) ^ (2 * (γ.length + 1))) +
      (∑ γ ∈ Sbr,
        (missing d none (compl T0 Tf ia n) γ : ℝ) * ((d : ℝ)⁻¹) ^ (2 * (γ.length + 1))) := by
    change ∑ γ ∈ Tf.S ∪ Sbr, _ ≤ _
    exact sum_union_le (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hdi _))
  have hSf_eq : ∑ γ ∈ Tf.S,
        (missing d none (compl T0 Tf ia n) γ : ℝ) * ((d : ℝ)⁻¹) ^ (2 * (γ.length + 1)) =
      ∑ γ ∈ Tf.S, (missing d (some a) Tf γ : ℝ) * ((d : ℝ)⁻¹) ^ (2 * (γ.length + 1)) :=
    sum_congr rfl fun γ hγ => by rw [h.missing_f n hγ]
  have hSbr_eq : ∑ γ ∈ Sbr,
        (missing d none (compl T0 Tf ia n) γ : ℝ) * ((d : ℝ)⁻¹) ^ (2 * (γ.length + 1)) =
      ∑ γ ∈ Sbr, (missing d none T0 γ : ℝ) * ((d : ℝ)⁻¹) ^ (2 * (γ.length + 1)) :=
    sum_congr rfl fun γ hγ => by
      obtain ⟨-, hb, hlen⟩ := mem_filter.1 hγ
      rw [h.missing_br n hb hlen]
  have hSbr_le : ∑ γ ∈ Sbr, (missing d none T0 γ : ℝ) * ((d : ℝ)⁻¹) ^ (2 * (γ.length + 1)) ≤
      ∑ γ ∈ T0.S, (missing d none T0 γ : ℝ) * ((d : ℝ)⁻¹) ^ (2 * (γ.length + 1)) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hdi _))
  unfold leafMass
  linarith

lemma relDepths_f_sub {v : List (Fin (d + 1))} (hv : v ∈ Tf.S) (hne : v ≠ []) :
    relDepths d none (compl T0 Tf ia n) v = relDepths d (some a) Tf v := by
  ext r
  rw [mem_relDepths, mem_relDepths]
  have hvb : v.head? ≠ some ia := h.nb_S hv
  constructor
  · rintro (⟨γ, ⟨hγP, hpre⟩, rfl⟩ | ⟨γ, ⟨hγS, hpre, hm⟩, rfl⟩)
    · have hγb : γ.head? ≠ some ia := by rw [head?_of_prefix hpre hne]; exact hvb
      exact Or.inl ⟨γ, ⟨(h.memP_nbr n hγb).1 hγP, hpre⟩, rfl⟩
    · have hγb : γ.head? ≠ some ia := by rw [head?_of_prefix hpre hne]; exact hvb
      have hγS' : γ ∈ Tf.S := (h.memS_nbr n hγb).1 hγS
      rw [h.missing_f n hγS'] at hm
      exact Or.inr ⟨γ, ⟨hγS', hpre, hm⟩, rfl⟩
  · rintro (⟨γ, ⟨hγP, hpre⟩, rfl⟩ | ⟨γ, ⟨hγS, hpre, hm⟩, rfl⟩)
    · have hγb : γ.head? ≠ some ia := by rw [head?_of_prefix hpre hne]; exact hvb
      exact Or.inl ⟨γ, ⟨(h.memP_nbr n hγb).2 hγP, hpre⟩, rfl⟩
    · have hγb : γ.head? ≠ some ia := by rw [head?_of_prefix hpre hne]; exact hvb
      have hm' : 0 < missing d none (compl T0 Tf ia n) γ := by rwa [h.missing_f n hγS]
      exact Or.inr ⟨γ, ⟨(h.memS_nbr n hγb).2 hγS, hpre, hm'⟩, rfl⟩

lemma relDepths_br_cases (hd : 1 ≤ d) {v : List (Fin (d + 1))} (hv : v ∈ T0.S)
    (hvb : v.head? = some ia) (hvlen : v.length ≤ n) {r : ℕ}
    (hr : r ∈ relDepths d none (compl T0 Tf ia n) v) :
    r ≤ n + 1 - v.length ∧
      ∃ r' ∈ relDepths d none T0 v, (r = r' ∨ r = n + 1 - v.length) ∧ r ≤ r' := by
  have hvne : v ≠ [] := by rintro rfl; simp at hvb
  rcases mem_relDepths.1 hr with ⟨γ, ⟨hγP, hpre⟩, rfl⟩ | ⟨γ, ⟨hγS, hpre, hm⟩, rfl⟩
  · have hγb : γ.head? = some ia := by rw [head?_of_prefix hpre hvne]; exact hvb
    rcases (h.memP_br n hγb).1 hγP with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨by omega, γ.length - v.length, mem_relDepths.2 (Or.inl ⟨γ, ⟨h1, hpre⟩, rfl⟩),
        Or.inl rfl, le_rfl⟩
    · refine ⟨by omega, ?_⟩
      rcases exists_leaf_below hd none T0 h1 with ⟨δ, hδP, hδpre, hδlen⟩ | ⟨δ, hδS, hδpre, hδm⟩
      · refine ⟨δ.length - v.length,
          mem_relDepths.2 (Or.inl ⟨δ, ⟨hδP, hpre.trans hδpre⟩, rfl⟩),
          Or.inr (by omega), by omega⟩
      · have hle : γ.length ≤ δ.length := hδpre.length_le
        refine ⟨δ.length + 1 - v.length,
          mem_relDepths.2 (Or.inr ⟨δ, ⟨hδS, hpre.trans hδpre, hδm⟩, rfl⟩),
          Or.inr (by omega), by omega⟩
  · have hγb : γ.head? = some ia := by rw [head?_of_prefix hpre hvne]; exact hvb
    obtain ⟨h1, h2⟩ := (h.memS_br n hγb).1 hγS
    rw [h.missing_br n hγb h2] at hm
    refine ⟨by omega, γ.length + 1 - v.length,
      mem_relDepths.2 (Or.inr ⟨γ, ⟨h1, hpre, hm⟩, rfl⟩), Or.inl rfl, le_rfl⟩

theorem isBal (hd : 2 ≤ d) (hb0 : IsBal d none 4 T0) (hbf : IsBal d (some a) 4 Tf)
    {C : ℕ} {Vi : ℝ} (hdep : DepthLe d none (compl T0 Tf ia n) (n + C))
    (hmass : leafMass d none (compl T0 Tf ia n) ≤ (C : ℝ) * Vi)
    (hVi : Vi ≤ (d : ℝ) * ((d : ℝ)⁻¹) ^ n) :
    IsBal d none (2 * C + 4) (compl T0 Tf ia n) := by
  intro v hv r₁ hr₁ r₂ hr₂
  by_cases hv0 : v = []
  · subst hv0
    have hrb := root_bal hd (h.isCut n).root_mem (h.isCut n).disj hdep hmass hVi r₁ hr₁ r₂ hr₂
    exact hrb.trans (Nat.mul_le_mul_right _ (by omega))
  · simp only [compl, mem_union, mem_filter] at hv
    rcases hv with hvf | ⟨hvS, hvb, hvlen⟩
    · rw [h.relDepths_f_sub n hvf hv0] at hr₁ hr₂
      exact (hbf v hvf r₁ hr₁ r₂ hr₂).trans (Nat.mul_le_mul_right _ (by omega))
    · obtain ⟨hr₁D, r₁', hr₁'mem, -, hr₁le⟩ :=
        h.relDepths_br_cases n (by omega) hvS hvb hvlen hr₁
      obtain ⟨-, r₂', hr₂'mem, hr₂eq, -⟩ :=
        h.relDepths_br_cases n (by omega) hvS hvb hvlen hr₂
      have h4 : r₁ ≤ 4 * r₂ := by
        rcases hr₂eq with rfl | hD
        · exact hr₁le.trans (hb0 v hvS r₁' hr₁'mem _ hr₂'mem)
        · omega
      exact h4.trans (Nat.mul_le_mul_right _ (by omega))

end Setup

end compl

end CritFPTAS.SCCutsPre.N.cut_complete_aux

namespace CritFPTAS.SCCutsPre.N

open CritFPTAS.SCCutsPre

/-- **[CUT-COMPLETE]** (`cuts.md:22`). -/
theorem cut_complete_proof {d : ℕ} (hd : 2 ≤ d) : CutCompleteStmt d := by
  intro C₀
  set C : ℕ := 3 * C₀ + 1
  set K : ℕ := 2 * C + 4
  refine ⟨K, C, ?_⟩
  intro V _ _ G _ hdeg x a hxa T0 m h0 hg0 hb0 hdep0 hmass0 Vi hV0Vi hVi1 hrm Tf hsh hadmf
  set n : ℕ := SCTransport.rIdx d Vi
  have hxa' : G.Adj (T0.lab []) a := by rw [h0.root_lab]; exact hxa
  obtain ⟨ia, hia_mem, hia_lab⟩ : ∃ ia : Fin (d + 1), [ia] ∈ T0.S ∪ T0.P ∧ T0.lab [ia] = a := by
    rcases h0.complete [] h0.root_mem a hxa' with ⟨hne, -⟩ | ⟨-, hnone⟩ | ⟨ia, hmem, hlab⟩
    · exact absurd rfl hne
    · cases hnone
    · exact ⟨ia, by simpa using hmem, by simpa using hlab⟩
  have hsetup : cut_complete_aux.Setup G x a T0 Tf ia :=
    ⟨h0, hadmf.cut, hsh, hia_mem, hia_lab⟩
  have hVi_pos : 0 < Vi := by
    obtain ⟨b, hb⟩ := cut_complete_aux.exists_root_relDepth (by omega) (some a) Tf
      hadmf.cut.root_mem
    have hpow : ((d : ℝ)⁻¹) ^ (2 * b) ≤ leafMass d (some a) Tf :=
      cut_complete_aux.pow_le_leafMass_of_mem_root hb
    have hpos_pow : (0 : ℝ) < ((d : ℝ)⁻¹) ^ (2 * b) := by
      have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
      positivity
    have hprod : (0 : ℝ) < (C₀ : ℝ) * Vi := hpos_pow.trans_le (hpow.trans hadmf.mass)
    by_contra hle
    push Not at hle
    have : (C₀ : ℝ) * Vi ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg C₀) hle
    linarith
  have hdn_le : ((d : ℝ)⁻¹) ^ n ≤ Vi := cut_complete_aux.inv_pow_rIdx_le hd hVi_pos
  have hdm_le : ((d : ℝ)⁻¹) ^ m ≤ Vi := by
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have hdi0 : (0 : ℝ) ≤ (d : ℝ)⁻¹ := inv_nonneg.2 hd0.le
    have hdi1 : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ d))
    exact (pow_le_pow_of_le_one hdi0 hdi1 hrm).trans hdn_le
  have hVi_up : Vi ≤ (d : ℝ) * ((d : ℝ)⁻¹) ^ n := rIdx_upper hd hVi_pos hVi1
  set T := cut_complete_aux.compl T0 Tf ia n
  have hcut : IsCut G d x none T := hsetup.isCut n
  have hshort : IsShortening d T T0 := hsetup.shortening n
  have hgeod : IsGeod d G x T := cut_complete_aux.isGeod_of_shortening hshort hg0
  have hdep : DepthLe d none T (n + C) :=
    hsetup.depthLe n (by omega) (by omega) hadmf.depth
  have hmass : leafMass d none T ≤ (C : ℝ) * Vi := by
    have hm1 := hsetup.leafMass_le n hd hdeg
    have hm0 : leafMass d none T0 ≤ (C₀ : ℝ) * (2 * Vi) := by
      calc leafMass d none T0 ≤ (C₀ : ℝ) * (V0c G d x + ((d : ℝ)⁻¹) ^ m) := hmass0
        _ ≤ (C₀ : ℝ) * (Vi + Vi) :=
            mul_le_mul_of_nonneg_left (add_le_add hV0Vi hdm_le) (Nat.cast_nonneg C₀)
        _ = (C₀ : ℝ) * (2 * Vi) := by ring
    have hmf : leafMass d (some a) Tf ≤ (C₀ : ℝ) * Vi := hadmf.mass
    calc leafMass d none T
        ≤ leafMass d (some a) Tf + leafMass d none T0 + ((d : ℝ)⁻¹) ^ n := hm1
      _ ≤ (C₀ : ℝ) * Vi + (C₀ : ℝ) * (2 * Vi) + Vi := by linarith
      _ = (C : ℝ) * Vi := by simp only [C]; push_cast; ring
  have hbal : IsBal d none K T :=
    hsetup.isBal n hd hb0 hadmf.bal hdep hmass hVi_up
  exact ⟨T, ⟨hcut, hgeod, hbal, hdep, hmass⟩, hsetup.cutEq n, hshort⟩

end CritFPTAS.SCCutsPre.N

#print axioms CritFPTAS.SCCutsPre.N.cut_complete_proof
