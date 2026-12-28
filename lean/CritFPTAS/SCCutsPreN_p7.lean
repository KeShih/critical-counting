import CritFPTAS.SCCutsPreStmts
import CritFPTAS.SCGenAPI
import CritFPTAS.snangFinal

/-!
# CUTS-PRE node [P7] `p7`: proof (the frozen type `P7Stmt`)

Source: `proof/cuts.md:73-78` (TC instance, SPINCORE M-3). Frozen statement `P7Stmt`
(`SCCutsPreStmts.lean:328`); template `SCCutsPreNodes.lean:146`. No `may_assume` inputs.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset

namespace CritFPTAS.SCCutsPre.N.p7_aux

open CritFPTAS CritFPTAS.SCCutsPre

/-! ## 1. Words of bounded length -/

def wordsLe (d R : ℕ) : Finset (List (Fin d)) :=
  (range (R + 1)).biUnion (fun k => (univ : Finset (Fin k → Fin d)).image List.ofFn)

lemma mem_wordsLe {d R : ℕ} {γ : List (Fin d)} : γ ∈ wordsLe d R ↔ γ.length ≤ R := by
  unfold wordsLe
  simp only [mem_biUnion, mem_range, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨k, hk, f, rfl⟩
    rw [List.length_ofFn]; omega
  · intro h
    exact ⟨γ.length, by omega, γ.get, List.ofFn_get γ⟩

lemma nil_mem_wordsLe {d R : ℕ} : ([] : List (Fin d)) ∈ wordsLe d R :=
  mem_wordsLe.2 (Nat.zero_le _)

lemma prefix_lt {α : Type*} {a b : List α} (h : a <+: b) (hne : a ≠ b) :
    a.length < b.length := by
  rcases h.length_le.lt_or_eq with hlt | heq
  · exact hlt
  · exact absurd (h.eq_of_length heq) hne

lemma sum_wordsLe_succ {d : ℕ} (R : ℕ) (f : List (Fin d) → ℝ) :
    ∑ γ ∈ wordsLe d (R + 1), f γ = f [] + ∑ k : Fin d, ∑ γ ∈ wordsLe d R, f (k :: γ) := by
  classical
  have hset : wordsLe d (R + 1) =
      insert [] ((univ ×ˢ wordsLe d R).image (fun p : Fin d × List (Fin d) => p.1 :: p.2)) := by
    ext γ
    rw [mem_wordsLe, mem_insert, mem_image]
    constructor
    · intro h
      cases γ with
      | nil => exact Or.inl rfl
      | cons k γ' =>
        refine Or.inr ⟨(k, γ'), mem_product.2 ⟨mem_univ _, mem_wordsLe.2 ?_⟩, rfl⟩
        show γ'.length ≤ R
        simp only [List.length_cons] at h; omega
    · rintro (rfl | ⟨⟨k, γ'⟩, hp, rfl⟩)
      · simp
      · have : γ'.length ≤ R := by simpa using mem_wordsLe.1 (mem_product.1 hp).2
        dsimp only
        simp only [List.length_cons]; omega
  have hnot : ([] : List (Fin d)) ∉
      (univ ×ˢ wordsLe d R).image (fun p : Fin d × List (Fin d) => p.1 :: p.2) := by
    simp
  have hinj : Set.InjOn (fun p : Fin d × List (Fin d) => p.1 :: p.2)
      ((univ ×ˢ wordsLe d R : Finset (Fin d × List (Fin d))) : Set (Fin d × List (Fin d))) := by
    intro p _ q _ h
    have h' := List.cons.inj h
    exact Prod.ext h'.1 h'.2
  rw [hset, sum_insert hnot, sum_image hinj, sum_product]

/-! ## 2. Canonical ordered-deletion tree and first obstructions -/

section op

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (O : Finset V)

def canonOrd (T : Finset V) (v : V) : List V := ((T.erase v).filter (G.Adj v)).toList

def kidsN (N : Finset V × V) : List (Finset V × V) :=
  SCGen.kids (N.1.erase N.2) (canonOrd G N.1 N.2)

lemma isSlotOrder_canonOrd : SCGen.IsSlotOrder G (canonOrd G) := SCGen.isSlotOrder_canon

lemma mem_canonOrd {T : Finset V} {x y : V} :
    y ∈ canonOrd G T x ↔ y ∈ T.erase x ∧ G.Adj x y := by
  simp [canonOrd]

lemma canonOrd_nodup (T : Finset V) (x : V) : (canonOrd G T x).Nodup :=
  Finset.nodup_toList _

lemma kids_notMem : ∀ (R : Finset V) (L : List V) (p : Finset V × V), p ∈ SCGen.kids R L →
    ∀ y, y ∉ p.1 → y ∉ R ∨ y ∈ L
  | _, [], _, hp, _, _ => by simp [SCGen.kids] at hp
  | R, u :: L, p, hp, y, hy => by
    simp only [SCGen.kids, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact Or.inl hy
    · rcases kids_notMem (R.erase u) L p hp y hy with h | h
      · by_cases hyu : y = u
        · exact Or.inr (List.mem_cons.2 (Or.inl hyu))
        · exact Or.inl (fun hyR => h (Finset.mem_erase.2 ⟨hyu, hyR⟩))
      · exact Or.inr (List.mem_cons.2 (Or.inr h))

lemma kids_getElem_snd : ∀ (R : Finset V) (L : List V) (k : ℕ),
    ((SCGen.kids R L)[k]?).map Prod.snd = L[k]?
  | _, [], _ => by simp [SCGen.kids]
  | _, _ :: _, 0 => by simp [SCGen.kids]
  | R, u :: L, k + 1 => by
    simp only [SCGen.kids, List.getElem?_cons_succ]
    exact kids_getElem_snd (R.erase u) L k

lemma kids_some {N p : Finset V × V} {k : ℕ} (h : (kidsN G N)[k]? = some p) :
    p.1 ⊆ N.1.erase N.2 ∧ p.2 ∈ N.1.erase N.2 ∧ G.Adj N.2 p.2 ∧ p.2 ∈ p.1 ∧
      (canonOrd G N.1 N.2)[k]? = some p.2 ∧
      ∀ y, y ∉ p.1 → y ∉ N.1.erase N.2 ∨ y ∈ canonOrd G N.1 N.2 := by
  have hp : p ∈ kidsN G N := List.mem_of_getElem? h
  obtain ⟨h1, h2⟩ := SCGen.mem_kids hp
  have h2' := (mem_canonOrd G).1 h2
  have h3 : p.2 ∈ p.1 := SCGen.kids_root_mem (fun y hy => ((mem_canonOrd G).1 hy).1)
    (canonOrd_nodup G _ _) hp
  have h4 : (canonOrd G N.1 N.2)[k]? = some p.2 := by
    rw [← kids_getElem_snd]
    show ((kidsN G N)[k]?).map Prod.snd = some p.2
    rw [h]; rfl
  exact ⟨h1, h2'.1, h2'.2, h3, h4, kids_notMem _ _ p hp⟩

lemma opState_cons {d : ℕ} (N : Finset V × V) (k : Fin d) (γ : List (Fin d)) :
    SCGen.opState (canonOrd G) N (k :: γ) =
      match (kidsN G N)[(k : ℕ)]? with
      | some p => SCGen.opState (canonOrd G) p γ
      | none => none := rfl

def IsBad {d : ℕ} (N : Finset V × V) (γ : List (Fin d)) : Prop :=
  γ ≠ [] ∧ match SCGen.opState (canonOrd G) N γ with
    | none => True
    | some p => p.2 ∈ O

def IsFirst {d : ℕ} (N : Finset V × V) (γ : List (Fin d)) : Prop :=
  IsBad G O N γ ∧ ∀ γ' : List (Fin d), γ' <+: γ → γ' ≠ γ → ¬ IsBad G O N γ'

lemma bad_nil {d : ℕ} (N : Finset V × V) : ¬ IsBad G O N ([] : List (Fin d)) :=
  fun h => h.1 rfl

lemma exists_first {d : ℕ} (N : Finset V × V) :
    ∀ n : ℕ, ∀ γ : List (Fin d), γ.length ≤ n → IsBad G O N γ →
      ∃ σ, σ <+: γ ∧ IsFirst G O N σ := by
  intro n
  induction n with
  | zero =>
    intro γ hγ hb
    refine ⟨γ, List.prefix_refl γ, hb, fun γ' hp hne _ => ?_⟩
    have := prefix_lt hp hne; omega
  | succ n ih =>
    intro γ hγ hb
    by_cases h : ∃ γ', γ' <+: γ ∧ γ' ≠ γ ∧ IsBad G O N γ'
    · obtain ⟨γ', hp, hne, hb'⟩ := h
      have := prefix_lt hp hne
      obtain ⟨σ, hσ, hf⟩ := ih γ' (by omega) hb'
      exact ⟨σ, hσ.trans hp, hf⟩
    · exact ⟨γ, List.prefix_refl γ, hb, fun γ' hp hne hb' => h ⟨γ', hp, hne, hb'⟩⟩

open Classical in
lemma prefixFree_first {d : ℕ} (N : Finset V × V) (R : ℕ) :
    SCAng.PrefixFree ((wordsLe d R).filter (IsFirst G O N)) := by
  intro a ha b hb hab
  by_contra hne
  exact (mem_filter.1 hb).2.2 a hab hne (mem_filter.1 ha).2.1

lemma bad_cons_none {d : ℕ} {N : Finset V × V} {k : Fin d}
    (h : (kidsN G N)[(k : ℕ)]? = none) (γ : List (Fin d)) : IsBad G O N (k :: γ) := by
  refine ⟨List.cons_ne_nil _ _, ?_⟩
  rw [opState_cons, h]; trivial

lemma bad_cons_O {d : ℕ} {N p : Finset V × V} {k : Fin d}
    (h : (kidsN G N)[(k : ℕ)]? = some p) (hO : p.2 ∈ O) : IsBad G O N [k] := by
  refine ⟨List.cons_ne_nil _ _, ?_⟩
  rw [opState_cons, h]; exact hO

lemma bad_cons_notO {d : ℕ} {N p : Finset V × V} {k : Fin d}
    (h : (kidsN G N)[(k : ℕ)]? = some p) (hO : p.2 ∉ O) (γ : List (Fin d)) :
    IsBad G O N (k :: γ) ↔ IsBad G O p γ := by
  unfold IsBad
  rw [opState_cons, h]
  cases γ with
  | nil => exact ⟨fun h' => absurd h'.2 hO, fun h' => absurd rfl h'.1⟩
  | cons _ _ => exact ⟨fun h' => ⟨List.cons_ne_nil _ _, h'.2⟩, fun h' => ⟨List.cons_ne_nil _ _, h'.2⟩⟩

lemma first_cons_stop {d : ℕ} {N : Finset V × V} {k : Fin d} (hstop : IsBad G O N [k])
    (γ : List (Fin d)) : IsFirst G O N (k :: γ) ↔ γ = [] := by
  constructor
  · rintro ⟨-, hmin⟩
    by_contra hne
    exact hmin [k] (List.cons_prefix_cons.2 ⟨rfl, List.nil_prefix⟩)
      (fun e => hne (List.cons.inj e).2.symm) hstop
  · rintro rfl
    refine ⟨hstop, fun γ' hγ' hne => ?_⟩
    rcases List.prefix_cons_iff.1 hγ' with rfl | ⟨t, rfl, ht⟩
    · exact bad_nil G O N
    · rw [List.prefix_nil] at ht; subst ht; exact absurd rfl hne

lemma first_cons_go {d : ℕ} {N p : Finset V × V} {k : Fin d}
    (h : (kidsN G N)[(k : ℕ)]? = some p) (hO : p.2 ∉ O) (γ : List (Fin d)) :
    IsFirst G O N (k :: γ) ↔ IsFirst G O p γ := by
  unfold IsFirst
  rw [bad_cons_notO G O h hO]
  constructor
  · rintro ⟨hb, hmin⟩
    refine ⟨hb, fun γ' hγ' hne => ?_⟩
    rw [← bad_cons_notO G O h hO]
    exact hmin (k :: γ') (List.cons_prefix_cons.2 ⟨rfl, hγ'⟩) (fun e => hne (List.cons.inj e).2)
  · rintro ⟨hb, hmin⟩
    refine ⟨hb, fun γ' hγ' hne => ?_⟩
    rcases List.prefix_cons_iff.1 hγ' with rfl | ⟨t, rfl, ht⟩
    · exact bad_nil G O N
    · rw [bad_cons_notO G O h hO]
      exact hmin t ht (fun e => hne (by rw [e]))

def om (d : ℕ) : ℕ → Finset V × V → ℝ
  | 0, _ => 0
  | R + 1, N => ∑ k : Fin d, (d : ℝ)⁻¹ *
      (match (kidsN G N)[(k : ℕ)]? with
        | none => 1
        | some p => if p.2 ∈ O then 1 else om d R p)

open Classical in
lemma om_eq {d : ℕ} : ∀ (R : ℕ) (N : Finset V × V),
    ∑ γ ∈ (wordsLe d R).filter (IsFirst G O N), ((d : ℝ)⁻¹) ^ γ.length = om G O d R N
  | 0, N => by
    simp only [om]
    apply sum_eq_zero
    intro γ hγ
    obtain ⟨hw, hf⟩ := mem_filter.1 hγ
    have h0 : γ = [] := List.eq_nil_of_length_eq_zero (by have := mem_wordsLe.1 hw; omega)
    subst h0
    exact absurd hf.1 (bad_nil G O N)
  | R + 1, N => by
    rw [sum_filter, sum_wordsLe_succ, if_neg (fun h => bad_nil G O N h.1), zero_add]
    simp only [om]
    apply sum_congr rfl
    intro k _
    have hstop_sum : IsBad G O N [k] →
        ∑ γ ∈ wordsLe d R, (if IsFirst G O N (k :: γ) then ((d : ℝ)⁻¹) ^ (k :: γ).length else 0) =
          (d : ℝ)⁻¹ * 1 := by
      intro hb
      simp_rw [first_cons_stop G O hb]
      rw [sum_ite_eq' (wordsLe d R) [] (fun γ => ((d : ℝ)⁻¹) ^ (k :: γ).length),
        if_pos nil_mem_wordsLe]
      simp
    cases hk : (kidsN G N)[(k : ℕ)]? with
    | none => exact hstop_sum (bad_cons_none G O hk [])
    | some p =>
      dsimp only
      by_cases hO : p.2 ∈ O
      · rw [if_pos hO]; exact hstop_sum (bad_cons_O G O hk hO)
      · rw [if_neg hO, ← om_eq R p, sum_filter, mul_sum]
        apply sum_congr rfl
        intro γ _
        rw [first_cons_go G O hk hO]
        split_ifs <;> simp [pow_succ, mul_comm]

lemma om_nonneg {d : ℕ} : ∀ (R : ℕ) (N : Finset V × V), 0 ≤ om G O d R N
  | 0, _ => le_rfl
  | R + 1, N => by
    simp only [om]
    apply sum_nonneg
    intro k _
    apply mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg d))
    split
    · exact zero_le_one
    · split_ifs
      · exact zero_le_one
      · exact om_nonneg R _

lemma om_le_one {d : ℕ} (hd : 0 < d) : ∀ (R : ℕ) (N : Finset V × V), om G O d R N ≤ 1
  | 0, _ => zero_le_one
  | R + 1, N => by
    simp only [om]
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    calc ∑ k : Fin d, (d : ℝ)⁻¹ * _ ≤ ∑ _k : Fin d, (d : ℝ)⁻¹ * 1 := by
          apply sum_le_sum
          intro k _
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 hd'.le)
          split
          · exact le_rfl
          · split_ifs
            · exact le_rfl
            · exact om_le_one hd R _
      _ = 1 := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, mul_inv_cancel₀ hd'.ne']

open Classical in
lemma act_crit {d : ℕ} {lam : V → ℝ} (hO : ∀ v, v ∉ O → lam v = lamc d)
    {T : Finset V} {z : V} (hz : lam z = lamc d) {R : ℕ}
    (γ : List (Fin d)) (hlen : γ.length ≤ R)
    (hns : ∀ σ ∈ (wordsLe d R).filter (IsFirst G O (T, z)), ¬ σ <+: γ) :
    SCGen.opAct lam (canonOrd G) T z γ = lamc d := by
  by_cases hne : γ = []
  · subst hne; exact hz
  · have hnb : ¬ IsBad G O (T, z) γ := by
      intro hb
      obtain ⟨σ, hσγ, hσ⟩ := exists_first G O (T, z) γ.length γ le_rfl hb
      exact hns σ (mem_filter.2 ⟨mem_wordsLe.2 (hσγ.length_le.trans hlen), hσ⟩) hσγ
    unfold IsBad at hnb
    unfold SCGen.opAct
    cases hst : SCGen.opState (canonOrd G) (T, z) γ with
    | none => rw [hst] at hnb; exact absurd ⟨hne, trivial⟩ hnb
    | some p => rw [hst] at hnb; exact hO p.2 (fun h => hnb ⟨hne, h⟩)

end op

/-! ## 3. Directed bare walk survival and failure probabilities -/

section bare

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (O : Finset V) (a z : V)

def ValidPath (w : List V) : Prop :=
  w ∈ Walks.pfrom G z ∧ a ∉ w ∧ ∀ v ∈ w.tail, v ∉ O

def preV (a : V) (w : List V) : V := w.dropLast.getLastD a

def histSet (a : V) (w : List V) : Finset V := insert a w.toFinset

def fwdSet (w : List V) : Finset V :=
  (G.neighborFinset (w.getLastD z)).erase (preV a w)

def goodFwd (w : List V) : Finset V :=
  (fwdSet G a z w).filter (fun u => u ∉ histSet a w ∧ u ∉ O)

def survSet (w : List V) (r : ℕ) : Finset (List V) :=
  (Walks.pfrom G z).filter
    (fun l => w <+: l ∧ l.length = w.length + r ∧ a ∉ l ∧ ∀ v ∈ l.tail, v ∉ O)

def sBare (d : ℕ) (w : List V) (r : ℕ) : ℝ :=
  ∑ _l ∈ survSet G O a z w r, ((d : ℝ)⁻¹) ^ r

def fBare (d : ℕ) (w : List V) (r : ℕ) : ℝ := 1 - sBare G O a z d w r

lemma valid_ne_nil {w : List V} (hw : ValidPath G O a z w) : w ≠ [] :=
  Walks.ne_nil_of_head (Walks.mem_pfrom.1 hw.1).1

lemma getLastD_eq_getLast {α : Type*} {l : List α} (hl : l ≠ []) (d0 : α) :
    l.getLastD d0 = l.getLast hl := by
  simp only [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hl, Option.getD_some]

lemma getLast?_eq_some_getLastD {α : Type*} {l : List α} (hl : l ≠ []) (d0 : α) :
    l.getLast? = some (l.getLastD d0) := by
  rw [getLastD_eq_getLast hl d0, List.getLast?_eq_some_getLast hl]

lemma preV_mem_hist (w : List V) : preV a w ∈ histSet a w := by
  unfold preV histSet
  cases h : w.dropLast with
  | nil => simp
  | cons x t =>
    have hne : w.dropLast ≠ [] := by rw [h]; exact List.cons_ne_nil _ _
    rw [← h, getLastD_eq_getLast hne a]
    exact mem_insert_of_mem (List.mem_toFinset.2 (List.dropLast_subset _ (List.getLast_mem hne)))

lemma valid_last_adj_pre (hadj : G.Adj a z) {w : List V} (hw : ValidPath G O a z w) :
    G.Adj (w.getLastD z) (preV a w) := by
  have hne := valid_ne_nil G O a z hw
  obtain ⟨hhead, -, hch⟩ := Walks.mem_pfrom.1 hw.1
  rw [getLastD_eq_getLast hne z]
  have hsplit : w = w.dropLast ++ [w.getLast hne] := (List.dropLast_append_getLast hne).symm
  cases hdl : w.dropLast with
  | nil =>
    rw [hdl, List.nil_append] at hsplit
    have hz : w.getLast hne = z := by
      rw [hsplit] at hhead; simpa using hhead
    unfold preV
    rw [hdl, List.getLastD_nil, hz]
    exact hadj.symm
  | cons x t =>
    have hne' : w.dropLast ≠ [] := by rw [hdl]; exact List.cons_ne_nil _ _
    unfold preV
    rw [getLastD_eq_getLast hne' a]
    rw [hsplit] at hch
    have hlink := (List.isChain_append.1 hch).2.2 (w.dropLast.getLast hne')
      (by rw [List.getLast?_eq_some_getLast hne']; rfl) (w.getLast hne) (by simp)
    exact hlink.symm

lemma card_fwdSet_le {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d + 1) (hadj : G.Adj a z)
    {w : List V} (hw : ValidPath G O a z w) : (fwdSet G a z w).card ≤ d := by
  have hadj' := valid_last_adj_pre G O a z hadj hw
  unfold fwdSet
  rw [card_erase_of_mem ((G.mem_neighborFinset _ _).2 hadj'), G.card_neighborFinset_eq_degree]
  have := hdeg (w.getLastD z)
  omega

lemma valid_singleton (hadj : G.Adj a z) : ValidPath G O a z [z] := by
  refine ⟨Walks.mem_pfrom.2 ⟨rfl, List.nodup_singleton _, List.isChain_singleton _⟩, ?_, ?_⟩
  · simp [G.ne_of_adj hadj]
  · simp

lemma preV_singleton : preV a [z] = a := by simp [preV]

lemma preV_append {w : List V} (hw : w ≠ []) (u : V) : preV a (w ++ [u]) = w.getLastD z := by
  unfold preV
  rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _), List.dropLast_singleton,
    List.append_nil, getLastD_eq_getLast hw a, getLastD_eq_getLast hw z]

lemma getLastD_append_singleton (w : List V) (u : V) : (w ++ [u]).getLastD z = u := by
  rw [getLastD_eq_getLast (List.append_ne_nil_of_right_ne_nil w (List.cons_ne_nil _ _)),
    List.getLast_append_singleton]

lemma valid_append {w : List V} (hw : ValidPath G O a z w) {u : V}
    (hu : u ∈ goodFwd G O a z w) : ValidPath G O a z (w ++ [u]) := by
  have hne := valid_ne_nil G O a z hw
  obtain ⟨hhead, hnd, hch⟩ := Walks.mem_pfrom.1 hw.1
  simp only [goodFwd, fwdSet, histSet, mem_filter, mem_erase, SimpleGraph.mem_neighborFinset,
    mem_insert, List.mem_toFinset, not_or] at hu
  obtain ⟨⟨-, hadj_u⟩, ⟨hua, huw⟩, huO⟩ := hu
  refine ⟨Walks.mem_pfrom.2 ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [List.head?_append, hhead]; rfl
  · refine List.nodup_append.2 ⟨hnd, List.nodup_singleton _, ?_⟩
    intro x hx y hy
    rw [List.mem_singleton] at hy
    subst hy
    exact fun e => huw (e ▸ hx)
  · refine List.isChain_append.2 ⟨hch, List.isChain_singleton _, ?_⟩
    intro x hx y hy
    rw [getLast?_eq_some_getLastD hne z, Option.mem_def, Option.some.injEq] at hx
    rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    subst hx; subst hy
    exact hadj_u
  · simp [hw.2.1, Ne.symm hua]
  · cases w with
    | nil => exact absurd rfl hne
    | cons x t =>
      intro v hv
      simp only [List.cons_append, List.tail_cons, List.mem_append, List.mem_singleton] at hv
      rcases hv with hv | rfl
      · exact hw.2.2 v hv
      · exact huO

lemma survSet_zero {w : List V} (hw : ValidPath G O a z w) : survSet G O a z w 0 = {w} := by
  ext l
  simp only [survSet, mem_filter, mem_singleton, add_zero]
  constructor
  · rintro ⟨-, hpre, hlen, -, -⟩
    exact (hpre.eq_of_length hlen.symm).symm
  · rintro rfl
    exact ⟨hw.1, List.prefix_refl _, rfl, hw.2.1, hw.2.2⟩

lemma sBare_zero (d : ℕ) {w : List V} (hw : ValidPath G O a z w) : sBare G O a z d w 0 = 1 := by
  unfold sBare; rw [survSet_zero G O a z hw]; simp

lemma fBare_zero (d : ℕ) {w : List V} (hw : ValidPath G O a z w) : fBare G O a z d w 0 = 0 := by
  unfold fBare; rw [sBare_zero G O a z d hw, sub_self]

lemma survSet_succ {w : List V} (hw : ValidPath G O a z w) (r : ℕ) :
    survSet G O a z w (r + 1) =
      (goodFwd G O a z w).biUnion (fun u => survSet G O a z (w ++ [u]) r) := by
  have hne := valid_ne_nil G O a z hw
  ext l
  simp only [survSet, mem_filter, mem_biUnion]
  constructor
  · rintro ⟨hlp, hpre, hlen, ha, htail⟩
    obtain ⟨rest, rfl⟩ := hpre
    cases rest with
    | nil => simp at hlen
    | cons u rest' =>
      obtain ⟨-, hnd, hch⟩ := Walks.mem_pfrom.1 hlp
      have hadj_u : G.Adj (w.getLastD z) u :=
        (List.isChain_append.1 hch).2.2 (w.getLastD z)
          (by rw [getLast?_eq_some_getLastD hne z]; rfl) u (by simp)
      have huw : u ∉ w := fun h =>
        (List.nodup_append.1 hnd).2.2 u h u List.mem_cons_self rfl
      have hua : u ≠ a := fun h => ha (by simp [h])
      have huO : u ∉ O := by
        cases w with
        | nil => exact absurd rfl hne
        | cons x t =>
          exact htail u (by simp)
      have hu_hist : u ∉ histSet a w := by
        simp [histSet, hua, huw]
      have hu_pre : u ≠ preV a w := fun h => hu_hist (h ▸ preV_mem_hist a w)
      refine ⟨u, ?_, hlp, ⟨rest', by simp⟩, by simp at hlen ⊢; omega, ha, htail⟩
      simp only [goodFwd, fwdSet, mem_filter, mem_erase, SimpleGraph.mem_neighborFinset]
      exact ⟨⟨hu_pre, hadj_u⟩, hu_hist, huO⟩
  · rintro ⟨u, -, hlp, hpre, hlen, ha, htail⟩
    refine ⟨hlp, (List.prefix_append w [u]).trans hpre, ?_, ha, htail⟩
    simp only [List.length_append, List.length_singleton] at hlen; omega

lemma survSet_succ_disjoint (w : List V) (r : ℕ) :
    ((goodFwd G O a z w : Set V)).PairwiseDisjoint (fun u => survSet G O a z (w ++ [u]) r) := by
  intro u1 _ u2 _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro l h1 h2
  have hp1 := (mem_filter.1 h1).2.1
  have hp2 := (mem_filter.1 h2).2.1
  obtain ⟨r1, e1⟩ := hp1
  obtain ⟨r2, e2⟩ := hp2
  rw [← e1] at e2
  simp only [List.append_assoc, List.singleton_append] at e2
  have := List.append_cancel_left e2
  exact hne (List.cons.inj this).1.symm

lemma sBare_succ (d : ℕ) {w : List V} (hw : ValidPath G O a z w) (r : ℕ) :
    sBare G O a z d w (r + 1) =
      (d : ℝ)⁻¹ * ∑ u ∈ goodFwd G O a z w, sBare G O a z d (w ++ [u]) r := by
  unfold sBare
  rw [survSet_succ G O a z hw r, sum_biUnion (survSet_succ_disjoint G O a z w r), mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun _ _ => ?_
  rw [pow_succ']

lemma sBare_nonneg (d : ℕ) (w : List V) (r : ℕ) : 0 ≤ sBare G O a z d w r :=
  sum_nonneg fun _ _ => pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg d)) _

lemma sBare_le_one {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (hadj : G.Adj a z) :
    ∀ (r : ℕ) (w : List V), ValidPath G O a z w → sBare G O a z d w r ≤ 1
  | 0, w, hw => by rw [sBare_zero G O a z d hw]
  | r + 1, w, hw => by
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    rw [sBare_succ G O a z d hw r]
    have hcard : (goodFwd G O a z w).card ≤ d :=
      (card_le_card (filter_subset _ _)).trans (card_fwdSet_le G O a z hdeg hadj hw)
    calc (d : ℝ)⁻¹ * ∑ u ∈ goodFwd G O a z w, sBare G O a z d (w ++ [u]) r
        ≤ (d : ℝ)⁻¹ * ∑ _u ∈ goodFwd G O a z w, (1 : ℝ) := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun u hu => ?_) (inv_nonneg.2 hd0.le)
          exact sBare_le_one hd hdeg hadj r (w ++ [u]) (valid_append G O a z hw hu)
      _ = (d : ℝ)⁻¹ * ((goodFwd G O a z w).card : ℝ) := by simp
      _ ≤ (d : ℝ)⁻¹ * (d : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (inv_nonneg.2 hd0.le)
      _ = 1 := inv_mul_cancel₀ hd0.ne'

lemma sBare_step_le {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (hadj : G.Adj a z) :
    ∀ (r : ℕ) (w : List V), ValidPath G O a z w →
      sBare G O a z d w (r + 1) ≤ sBare G O a z d w r
  | 0, w, hw => by
    rw [sBare_zero G O a z d hw]
    exact sBare_le_one G O a z hd hdeg hadj 1 w hw
  | r + 1, w, hw => by
    rw [sBare_succ G O a z d hw (r + 1), sBare_succ G O a z d hw r]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun u hu => ?_) (inv_nonneg.2 (Nat.cast_nonneg d))
    exact sBare_step_le hd hdeg hadj r (w ++ [u]) (valid_append G O a z hw hu)

lemma fBare_nonneg {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (hadj : G.Adj a z)
    {w : List V} (hw : ValidPath G O a z w) (r : ℕ) : 0 ≤ fBare G O a z d w r := by
  unfold fBare; linarith [sBare_le_one G O a z hd hdeg hadj r w hw]

lemma fBare_mono {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (hadj : G.Adj a z)
    {w : List V} (hw : ValidPath G O a z w) {r1 r2 : ℕ} (hr : r1 ≤ r2) :
    fBare G O a z d w r1 ≤ fBare G O a z d w r2 := by
  induction hr with
  | refl => exact le_rfl
  | @step m _ ih =>
    refine ih.trans ?_
    unfold fBare
    linarith [sBare_step_le G O a z hd hdeg hadj m w hw]

lemma fBare_succ {d : ℕ} (hd : 2 ≤ d) {w : List V} (hw : ValidPath G O a z w) (r : ℕ) :
    fBare G O a z d w (r + 1) =
      (d : ℝ)⁻¹ * (((d : ℝ) - ((fwdSet G a z w).card : ℝ)) +
        ∑ u ∈ fwdSet G a z w,
          if u ∈ histSet a w ∨ u ∈ O then 1 else fBare G O a z d (w ++ [u]) r) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hsplit : ∑ u ∈ fwdSet G a z w,
      (if u ∈ histSet a w ∨ u ∈ O then (1 : ℝ) else fBare G O a z d (w ++ [u]) r) =
      ((fwdSet G a z w).filter (fun u => u ∈ histSet a w ∨ u ∈ O)).card +
        ∑ u ∈ goodFwd G O a z w, fBare G O a z d (w ++ [u]) r := by
    rw [← sum_filter_add_sum_filter_not (fwdSet G a z w) (fun u => u ∈ histSet a w ∨ u ∈ O)]
    congr 1
    · rw [sum_congr rfl (fun u hu => by rw [if_pos (mem_filter.1 hu).2]), sum_const, nsmul_eq_mul,
        mul_one]
    · have hgf : (fwdSet G a z w).filter (fun u => ¬ (u ∈ histSet a w ∨ u ∈ O)) =
          goodFwd G O a z w := by
        ext u; simp [goodFwd, not_or]
      rw [hgf]
      exact sum_congr rfl fun u hu => by
        have h := (mem_filter.1 hu).2
        rw [if_neg (by tauto)]
  have hcard : (((fwdSet G a z w).filter (fun u => u ∈ histSet a w ∨ u ∈ O)).card : ℝ) +
      ((goodFwd G O a z w).card : ℝ) = ((fwdSet G a z w).card : ℝ) := by
    have hgf : (fwdSet G a z w).filter (fun u => ¬ (u ∈ histSet a w ∨ u ∈ O)) =
        goodFwd G O a z w := by
      ext u; simp [goodFwd, not_or]
    rw [← hgf]
    have hnat : ((fwdSet G a z w).filter (fun u => u ∈ histSet a w ∨ u ∈ O)).card +
        ((fwdSet G a z w).filter (fun u => ¬ (u ∈ histSet a w ∨ u ∈ O))).card =
        (fwdSet G a z w).card := by
      have := sum_filter_add_sum_filter_not (fwdSet G a z w)
        (fun u => u ∈ histSet a w ∨ u ∈ O) (fun _ => (1 : ℕ))
      simpa using this
    exact_mod_cast hnat
  have hsumf : ∑ u ∈ goodFwd G O a z w, fBare G O a z d (w ++ [u]) r =
      ((goodFwd G O a z w).card : ℝ) -
        ∑ u ∈ goodFwd G O a z w, sBare G O a z d (w ++ [u]) r := by
    simp only [fBare, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
  rw [hsplit, hsumf]
  have hinner : ((d : ℝ) - ((fwdSet G a z w).card : ℝ)) +
      (((fwdSet G a z w).filter (fun u => u ∈ histSet a w ∨ u ∈ O)).card +
        (((goodFwd G O a z w).card : ℝ) -
          ∑ u ∈ goodFwd G O a z w, sBare G O a z d (w ++ [u]) r)) =
      (d : ℝ) - ∑ u ∈ goodFwd G O a z w, sBare G O a z d (w ++ [u]) r := by linarith
  rw [hinner, mul_sub, inv_mul_cancel₀ hd0.ne', ← sBare_succ G O a z d hw r]
  rfl

lemma bPlus_eq_fBare (d K : ℕ) : bPlus G d O a z K = fBare G O a z d [z] K := by
  unfold bPlus fBare sBare survSet
  congr 2
  ext l
  simp only [mem_filter, List.length_singleton]
  constructor
  · rintro ⟨hl, hlen, ha, htail⟩
    have hpre : [z] <+: l := by
      have hh := (Walks.mem_pfrom.1 hl).1
      cases l with
      | nil => simp at hh
      | cons x t =>
        simp only [List.head?_cons, Option.some.injEq] at hh
        subst hh; exact List.cons_prefix_cons.2 ⟨rfl, List.nil_prefix⟩
    exact ⟨hl, hpre, by omega, ha, htail⟩
  · rintro ⟨hl, -, hlen, ha, htail⟩
    exact ⟨hl, by omega, ha, htail⟩

end bare

/-! ## 4. Coupling of the ordered-deletion tree with the directed bare walk -/

section couple

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (O : Finset V) (a z : V)

structure CoupleInv (w : List V) (N : Finset V × V) : Prop where
  valid : ValidPath G O a z w
  last : w.getLastD z = N.2
  alive : N.2 ∈ N.1
  pre_out : preV a w ∉ N.1
  del : ∀ y, y ∉ N.1 → y ∈ histSet a w ∨ ∃ v ∈ w, v ≠ N.2 ∧ G.Adj y v

lemma coupleInv_root (hadj : G.Adj a z) : CoupleInv G O a z [z] (univ.erase a, z) where
  valid := valid_singleton G O a z hadj
  last := rfl
  alive := mem_erase.2 ⟨(G.ne_of_adj hadj).symm, mem_univ z⟩
  pre_out := by rw [preV_singleton]; exact notMem_erase a univ
  del := fun y hy => by
    have hya : y = a := by
      by_contra hne
      exact hy (mem_erase.2 ⟨hne, mem_univ y⟩)
    exact Or.inl (by simp [histSet, hya])

/-- Under `CoupleInv`, `om R N ≤ d * fBare w (R + 1)`. -/
theorem couple {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (hadj : G.Adj a z) :
    ∀ (R : ℕ) (w : List V) (N : Finset V × V), CoupleInv G O a z w N →
      om G O d R N ≤ (d : ℝ) * fBare G O a z d w (R + 1)
  | 0, w, N, I => by
    simp only [om]
    exact mul_nonneg (Nat.cast_nonneg d) (fBare_nonneg G O a z hd hdeg hadj I.valid 1)
  | R + 1, w, N, I => by
    classical
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
    have hne := valid_ne_nil G O a z I.valid
    set Fwd := fwdSet G a z w with hFwd
    set Klist := canonOrd G N.1 N.2 with hKlist
    set Kset := Klist.toFinset with hKset
    -- `Kset ⊆ Fwd`
    have hKF : Kset ⊆ Fwd := by
      intro u hu
      rw [hKset, List.mem_toFinset, hKlist, mem_canonOrd] at hu
      rw [hFwd, fwdSet, mem_erase, SimpleGraph.mem_neighborFinset, I.last]
      exact ⟨fun e => I.pre_out (e ▸ mem_of_mem_erase hu.1), hu.2⟩
    have hFwd_le : Fwd.card ≤ d := card_fwdSet_le G O a z hdeg hadj I.valid
    have hKlen : (kidsN G N).length = Kset.card := by
      unfold kidsN
      rw [SCGen.length_kids, hKset, List.toFinset_card_of_nodup (canonOrd_nodup G _ _)]
    have hKlen_le : (kidsN G N).length ≤ d := by
      rw [hKlen]; exact (card_le_card hKF).trans hFwd_le
    -- summand of `om` and of `fBare`
    let g : Fin d → ℝ := fun k =>
      match (kidsN G N)[(k : ℕ)]? with
      | none => 1
      | some p => if p.2 ∈ O then 1 else om G O d R p
    let b : V → ℝ := fun u =>
      if u ∈ histSet a w ∨ u ∈ O then 1 else fBare G O a z d (w ++ [u]) (R + 1)
    have hb_nn : ∀ u ∈ Fwd, 0 ≤ b u := by
      intro u hu
      dsimp only [b]
      split_ifs with hbad
      · exact zero_le_one
      · have hug : u ∈ goodFwd G O a z w :=
          mem_filter.2 ⟨hu, by tauto⟩
        exact fBare_nonneg G O a z hd hdeg hadj (valid_append G O a z I.valid hug) (R + 1)
    -- Step 1: bound on `u ∈ Fwd \ Kset`: `1 ≤ d * b u`
    have hdiff : ∀ u ∈ Fwd \ Kset, (1 : ℝ) ≤ (d : ℝ) * b u := by
      intro u hu
      obtain ⟨huF, huK⟩ := mem_sdiff.1 hu
      dsimp only [b]
      by_cases hbad : u ∈ histSet a w ∨ u ∈ O
      · rw [if_pos hbad, mul_one]; exact hd1
      · rw [if_neg hbad]
        have hug : u ∈ goodFwd G O a z w := mem_filter.2 ⟨huF, by tauto⟩
        have hw' := valid_append G O a z I.valid hug
        have hadj_xu : G.Adj N.2 u := by
          rw [hFwd, fwdSet, mem_erase, SimpleGraph.mem_neighborFinset, I.last] at huF
          exact huF.2
        have huN : u ∉ N.1 := by
          intro huN
          apply huK
          rw [hKset, List.mem_toFinset, hKlist, mem_canonOrd]
          exact ⟨mem_erase.2 ⟨(G.ne_of_adj hadj_xu).symm, huN⟩, hadj_xu⟩
        rcases I.del u huN with h1 | ⟨v, hvw, hvx, huv⟩
        · exact absurd (Or.inl h1) hbad
        · -- `v ∈ fwdSet (w ++ [u])` and `v ∈ histSet a (w ++ [u])`
          have hvF' : v ∈ fwdSet G a z (w ++ [u]) := by
            unfold fwdSet
            rw [getLastD_append_singleton, preV_append a z hne u, I.last, mem_erase,
              SimpleGraph.mem_neighborFinset]
            exact ⟨hvx, huv⟩
          have hvH' : v ∈ histSet a (w ++ [u]) := by
            simp [histSet, hvw]
          have hcard' : (fwdSet G a z (w ++ [u])).card ≤ d :=
            card_fwdSet_le G O a z hdeg hadj hw'
          have hfb' := fBare_succ G O a z hd hw' R
          have hsum_ge : (1 : ℝ) ≤ ∑ y ∈ fwdSet G a z (w ++ [u]),
              if y ∈ histSet a (w ++ [u]) ∨ y ∈ O then 1
              else fBare G O a z d (w ++ [u] ++ [y]) R := by
            have h1 := single_le_sum (f := fun y =>
                if y ∈ histSet a (w ++ [u]) ∨ y ∈ O then (1 : ℝ)
                else fBare G O a z d (w ++ [u] ++ [y]) R) (fun y hy => by
              split_ifs with hby
              · exact zero_le_one
              · have hyg : y ∈ goodFwd G O a z (w ++ [u]) := mem_filter.2 ⟨hy, by tauto⟩
                exact fBare_nonneg G O a z hd hdeg hadj (valid_append G O a z hw' hyg) R) hvF'
            rwa [if_pos (Or.inl hvH')] at h1
          have hge : (d : ℝ)⁻¹ ≤ fBare G O a z d (w ++ [u]) (R + 1) := by
            rw [hfb']
            have hd_sub : (0 : ℝ) ≤ (d : ℝ) - ((fwdSet G a z (w ++ [u])).card : ℝ) := by
              have : ((fwdSet G a z (w ++ [u])).card : ℝ) ≤ d := by exact_mod_cast hcard'
              linarith
            calc (d : ℝ)⁻¹ = (d : ℝ)⁻¹ * (0 + 1) := by ring
              _ ≤ (d : ℝ)⁻¹ * (((d : ℝ) - ((fwdSet G a z (w ++ [u])).card : ℝ)) +
                    ∑ y ∈ fwdSet G a z (w ++ [u]),
                      if y ∈ histSet a (w ++ [u]) ∨ y ∈ O then 1
                      else fBare G O a z d (w ++ [u] ++ [y]) R) :=
                  mul_le_mul_of_nonneg_left (add_le_add hd_sub hsum_ge) (inv_nonneg.2 hd0.le)
          calc (1 : ℝ) = (d : ℝ) * (d : ℝ)⁻¹ := (mul_inv_cancel₀ hd0.ne').symm
            _ ≤ (d : ℝ) * fBare G O a z d (w ++ [u]) (R + 1) :=
                mul_le_mul_of_nonneg_left hge hd0.le
    -- Step 2: split `Fin d` into live and missing slots
    set Live := (univ : Finset (Fin d)).filter (fun k : Fin d => (k : ℕ) < (kidsN G N).length)
    set Miss := (univ : Finset (Fin d)).filter (fun k : Fin d => ¬ ((k : ℕ) < (kidsN G N).length))
    have hLive_card : Live.card = Kset.card := by
      have hbij : Live.card = (range (kidsN G N).length).card := by
        refine Finset.card_bij (fun (k : Fin d) _ => (k : ℕ)) ?_ ?_ ?_
        · intro k hk; exact mem_range.2 (mem_filter.1 hk).2
        · intro k1 _ k2 _ h; exact Fin.ext h
        · intro m hm
          have hmd : m < d := (mem_range.1 hm).trans_le hKlen_le
          exact ⟨⟨m, hmd⟩, mem_filter.2 ⟨mem_univ _, mem_range.1 hm⟩, rfl⟩
      rw [hbij, card_range, hKlen]
    have hMiss_card : Miss.card = d - Kset.card := by
      have hsum_c : Live.card + Miss.card = d := by
        have := sum_filter_add_sum_filter_not (univ : Finset (Fin d))
          (fun k : Fin d => (k : ℕ) < (kidsN G N).length) (fun _ => (1 : ℕ))
        simpa [Live, Miss] using this
      omega
    have hMiss_sum : ∑ k ∈ Miss, g k = ((d : ℝ) - (Fwd.card : ℝ)) + ((Fwd \ Kset).card : ℝ) := by
      have h1 : ∀ k ∈ Miss, g k = 1 := by
        intro k hk
        have hge : (kidsN G N).length ≤ (k : ℕ) := Nat.le_of_not_lt (mem_filter.1 hk).2
        have hnone : (kidsN G N)[(k : ℕ)]? = none := List.getElem?_eq_none hge
        dsimp only [g]; rw [hnone]
      rw [sum_congr rfl h1, sum_const, nsmul_eq_mul, mul_one, hMiss_card]
      have hK_le_F : Kset.card ≤ Fwd.card := card_le_card hKF
      have h1' : (Fwd \ Kset).card = Fwd.card - Kset.card := card_sdiff_of_subset hKF
      rw [h1']
      have hK_le_d : Kset.card ≤ d := hK_le_F.trans hFwd_le
      rw [Nat.cast_sub hK_le_d, Nat.cast_sub hK_le_F]
      ring
    -- Step 3: bound on `k ∈ Live`, matched bijectively with `Kset`
    let φ : (k : Fin d) → k ∈ Live → V := fun k hk =>
      ((kidsN G N)[(k : ℕ)]'(mem_filter.1 hk).2).2
    have hLive_sum : ∑ k ∈ Live, g k ≤ ∑ u ∈ Kset, (d : ℝ) * b u := by
      have hle_pt : ∀ (k : Fin d) (hk : k ∈ Live), g k ≤ (d : ℝ) * b (φ k hk) := by
        intro k hk
        have hklt : (k : ℕ) < (kidsN G N).length := (mem_filter.1 hk).2
        set p := (kidsN G N)[(k : ℕ)]'hklt with hp_def
        have hsome : (kidsN G N)[(k : ℕ)]? = some p := List.getElem?_eq_getElem hklt
        have hφ : φ k hk = p.2 := rfl
        rw [hφ]
        obtain ⟨k1, k2, k3, k4, k5, k6⟩ := kids_some G hsome
        have hgk : g k = if p.2 ∈ O then 1 else om G O d R p := by
          dsimp only [g]; rw [hsome]
        rw [hgk]
        dsimp only [b]
        by_cases hpO : p.2 ∈ O
        · rw [if_pos hpO, if_pos (Or.inr hpO), mul_one]; exact hd1
        · rw [if_neg hpO]
          by_cases hpH : p.2 ∈ histSet a w
          · rw [if_pos (Or.inl hpH), mul_one]
            exact (om_le_one G O (by omega : 0 < d) R p).trans hd1
          · rw [if_neg (by tauto)]
            have hpK : p.2 ∈ Kset := by
              rw [hKset, List.mem_toFinset]
              exact List.mem_of_getElem? k5
            have hpg : p.2 ∈ goodFwd G O a z w :=
              mem_filter.2 ⟨hKF hpK, hpH, hpO⟩
            have I' : CoupleInv G O a z (w ++ [p.2]) p := by
              refine ⟨valid_append G O a z I.valid hpg, getLastD_append_singleton z w p.2, k4, ?_, ?_⟩
              · rw [preV_append a z hne p.2, I.last]
                exact fun h => (mem_erase.1 (k1 h)).1 rfl
              · intro y hy
                rcases k6 y hy with h1 | h1
                · by_cases hyx : y = N.2
                  · refine Or.inl ?_
                    have hx_mem : N.2 ∈ w := by
                      rw [← I.last, getLastD_eq_getLast hne z]
                      exact List.getLast_mem hne
                    simp [histSet, hyx, hx_mem]
                  · have hyN : y ∉ N.1 := fun h => h1 (mem_erase.2 ⟨hyx, h⟩)
                    rcases I.del y hyN with h2 | ⟨v, hvw, hvx, hyv⟩
                    · left
                      simp only [histSet, mem_insert, List.mem_toFinset] at h2 ⊢
                      rcases h2 with rfl | h2
                      · exact Or.inl rfl
                      · exact Or.inr (List.mem_append_left _ h2)
                    · right
                      refine ⟨v, List.mem_append_left _ hvw, fun e => ?_, hyv⟩
                      exact hpH (by simp [histSet, e ▸ hvw])
                · right
                  have hx_mem : N.2 ∈ w := by
                    rw [← I.last, getLastD_eq_getLast hne z]
                    exact List.getLast_mem hne
                  have hadj_xy : G.Adj N.2 y := ((mem_canonOrd G).1 h1).2
                  exact ⟨N.2, List.mem_append_left _ hx_mem, G.ne_of_adj k3, hadj_xy.symm⟩
            exact couple hd hdeg hadj R (w ++ [p.2]) p I'
      calc ∑ k ∈ Live, g k ≤ ∑ k ∈ Live.attach, (d : ℝ) * b (φ k.1 k.2) := by
            rw [← sum_attach Live g]
            exact sum_le_sum fun k _ => hle_pt k.1 k.2
        _ = ∑ u ∈ Kset, (d : ℝ) * b u := by
            refine Finset.sum_bij (fun (k : {x // x ∈ Live}) _ => φ k.1 k.2) ?_ ?_ ?_ ?_
            · intro k _
              have hklt : (k.1 : ℕ) < (kidsN G N).length := (mem_filter.1 k.2).2
              have hsome : (kidsN G N)[(k.1 : ℕ)]? = some ((kidsN G N)[(k.1 : ℕ)]'hklt) :=
                List.getElem?_eq_getElem hklt
              rw [hKset, List.mem_toFinset]
              exact List.mem_of_getElem? (kids_some G hsome).2.2.2.2.1
            · intro k1 _ k2 _ he
              have hk1 : (k1.1 : ℕ) < (kidsN G N).length := (mem_filter.1 k1.2).2
              have hk2 : (k2.1 : ℕ) < (kidsN G N).length := (mem_filter.1 k2.2).2
              have e1 := (kids_some G (List.getElem?_eq_getElem hk1)).2.2.2.2.1
              have e2 := (kids_some G (List.getElem?_eq_getElem hk2)).2.2.2.2.1
              have hkl : (k1.1 : ℕ) < Klist.length := by
                rcases List.getElem?_eq_some_iff.1 e1 with ⟨h, -⟩; exact h
              have hnat : (k1.1 : ℕ) = (k2.1 : ℕ) :=
                (List.getElem?_inj hkl (canonOrd_nodup G _ _)).1 (by rw [e1, e2]; exact congrArg some he)
              exact Subtype.ext (Fin.ext hnat)
            · intro u hu
              rw [hKset, List.mem_toFinset] at hu
              obtain ⟨m, hm, hmu⟩ := List.mem_iff_getElem.1 hu
              have hmlen : m < (kidsN G N).length := by
                unfold kidsN; rw [SCGen.length_kids]; exact hm
              have hmd : m < d := hmlen.trans_le hKlen_le
              have hmL : (⟨m, hmd⟩ : Fin d) ∈ Live := mem_filter.2 ⟨mem_univ _, hmlen⟩
              refine ⟨⟨⟨m, hmd⟩, hmL⟩, mem_attach _ _, ?_⟩
              have hsome : (kidsN G N)[m]? = some ((kidsN G N)[m]'hmlen) :=
                List.getElem?_eq_getElem hmlen
              have e1 := (kids_some G hsome).2.2.2.2.1
              rw [List.getElem?_eq_getElem hm, Option.some.injEq] at e1
              exact e1.symm.trans hmu
            · intro _ _; rfl
    -- Step 4: combine all parts
    have hsum_all : ∑ k : Fin d, g k ≤ (d : ℝ) * (((d : ℝ) - (Fwd.card : ℝ)) + ∑ u ∈ Fwd, b u) := by
      have hsplit_k : ∑ k : Fin d, g k = ∑ k ∈ Live, g k + ∑ k ∈ Miss, g k :=
        (sum_filter_add_sum_filter_not univ _ g).symm
      have hmiss_le1 : ((d : ℝ) - (Fwd.card : ℝ)) ≤ (d : ℝ) * ((d : ℝ) - (Fwd.card : ℝ)) := by
        have h0 : (0 : ℝ) ≤ (d : ℝ) - (Fwd.card : ℝ) := by
          have : (Fwd.card : ℝ) ≤ d := by exact_mod_cast hFwd_le
          linarith
        nlinarith
      have hmiss_le2 : ((Fwd \ Kset).card : ℝ) ≤ ∑ u ∈ Fwd \ Kset, (d : ℝ) * b u := by
        calc ((Fwd \ Kset).card : ℝ) = ∑ _u ∈ Fwd \ Kset, (1 : ℝ) := by simp
          _ ≤ ∑ u ∈ Fwd \ Kset, (d : ℝ) * b u := sum_le_sum hdiff
      have hFwd_split : ∑ u ∈ Kset, (d : ℝ) * b u + ∑ u ∈ Fwd \ Kset, (d : ℝ) * b u =
          (d : ℝ) * ∑ u ∈ Fwd, b u := by
        rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset hKF, ← mul_sum]
      rw [hsplit_k, hMiss_sum]
      linarith
    have hom_eq : om G O d (R + 1) N = (d : ℝ)⁻¹ * ∑ k : Fin d, g k := by
      simp only [om, mul_sum]; rfl
    have hfb := fBare_succ G O a z hd I.valid (R + 1)
    have hfb_mul : ((d : ℝ) - (Fwd.card : ℝ)) + ∑ u ∈ Fwd, b u =
        (d : ℝ) * fBare G O a z d w (R + 2) := by
      rw [hfb, ← mul_assoc, mul_inv_cancel₀ hd0.ne', one_mul]
    rw [hom_eq]
    calc (d : ℝ)⁻¹ * ∑ k : Fin d, g k
        ≤ (d : ℝ)⁻¹ * ((d : ℝ) * (((d : ℝ) - (Fwd.card : ℝ)) + ∑ u ∈ Fwd, b u)) :=
          mul_le_mul_of_nonneg_left hsum_all (inv_nonneg.2 hd0.le)
      _ = ((d : ℝ) - (Fwd.card : ℝ)) + ∑ u ∈ Fwd, b u := by
          rw [← mul_assoc, inv_mul_cancel₀ hd0.ne', one_mul]
      _ = (d : ℝ) * fBare G O a z d w (R + 2) := hfb_mul

end couple

/-! ## 5. Hard-core occupancy to angle comparison -/

lemma occ_vac {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v) {T : Finset V} {v : V} (hv : v ∈ T) :
    SCGen.occf G lam T v = 1 - SCGen.vacf G lam T v := by
  have hT : 0 < SCGen.Zf G lam T := lt_of_lt_of_le one_pos (SCGen.one_le_Zf hlam T)
  rw [SCGen.occf_self lam hv, SCGen.vacf, eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hT.ne',
    SCGen.Zf_delete lam hv]
  ring

lemma occ_angle {d : ℕ} (hd : 2 ≤ d) {vac : ℝ} (hv0 : 0 < vac) (hv1 : vac ≤ 1) :
    |(1 - vac) - (d : ℝ)⁻¹| ≤ 2 * |am_ang vac - am_y0 d| := by
  have e1 : 1 - vac = Real.tanh (am_ang vac) ^ 2 := by linarith [cs_v_eq hv0 hv1]
  have e2 : (d : ℝ)⁻¹ = Real.tanh (am_y0 d) ^ 2 := by
    rw [cs_tanh_y0_sq hd, one_div]
  rw [e1, e2]
  exact cs_tanh_sq_lip _ _

end CritFPTAS.SCCutsPre.N.p7_aux

/-! ## 6. Main theorem -/

namespace CritFPTAS.SCCutsPre.N

open CritFPTAS CritFPTAS.SCCutsPre CritFPTAS.SCCutsPre.N.p7_aux

/-- **[P7]** `p7` proved (`proof/cuts.md:73-78`). -/
theorem p7_proof {d : ℕ} (hd : 2 ≤ d) : P7Stmt d := by
  obtain ⟨C0, hC0, htc⟩ := SCAng.critSSMGen_tc_full hd
  have hA := (cs_A0_pos hd).le
  have hsd : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  set C : ℝ := 2 * C0 + 2 * am_A0 d * Real.sqrt d with hC_def
  refine ⟨C, by positivity, ?_⟩
  intro V _ _ G _ hdeg lam O hlam hO a z J hadj hlamz hJ
  classical
  have hlam0 : ∀ v, 0 ≤ lam v := fun v => (hlam v).1
  have hlam1 : ∀ v, lam v ≤ lamc d := fun v => (hlam v).2
  set T0 : Finset V := univ.erase a with hT0
  have hzT0 : z ∈ T0 := mem_erase.2 ⟨(G.ne_of_adj hadj).symm, mem_univ z⟩
  have hroot_len : (canonOrd G T0 z).length ≤ d := by
    unfold canonOrd
    rw [length_toList]
    have hsub : (T0.erase z).filter (G.Adj z) ⊆ (G.neighborFinset z).erase a := by
      intro u hu
      simp only [hT0, mem_filter, mem_erase, mem_univ, and_true] at hu
      exact mem_erase.2 ⟨hu.1.2, (G.mem_neighborFinset z u).2 hu.2⟩
    have hc := card_le_card hsub
    rw [card_erase_of_mem ((G.mem_neighborFinset z a).2 hadj.symm),
      G.card_neighborFinset_eq_degree] at hc
    have := hdeg z
    omega
  -- ordered-deletion angle tree at `(T0, z)` of depth `J`
  have hvac := SCGen.op_isVacTree hd hdeg lam hlam0 hlam1 (isSlotOrder_canonOrd G) T0 hzT0 hroot_len J
  have hang := hvac.toAng hd
  set S : Finset (List (Fin d)) := (wordsLe d J).filter (IsFirst G O (T0, z)) with hS
  have htc_app := htc J (fun γ => am_ang (SCGen.opZ G lam (canonOrd G) T0 z γ)) S
    (prefixFree_first G O (T0, z) J)
    (fun σ hσ => mem_wordsLe.1 (mem_filter.1 hσ).1)
    (fun γ hγ hns => by
      rw [hang.recur γ hγ, act_crit G O hO hlamz γ hγ.le hns])
    (fun γ hγ _ => hang.range γ hγ.le)
    (fun σ hσ => hang.range σ (mem_wordsLe.1 (mem_filter.1 hσ).1))
  -- mass bound via coupling and monotonicity of `bPlus`
  have hmass_eq : ∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length = om G O d J (T0, z) := om_eq G O J (T0, z)
  have hmass_le : om G O d J (T0, z) ≤ (d : ℝ) * bPlus G d O a z (J + 4) := by
    rw [bPlus_eq_fBare G O a z d (J + 4)]
    exact (couple G O a z hd hdeg hadj J [z] (T0, z) (coupleInv_root G O a z hadj)).trans
      (mul_le_mul_of_nonneg_left
        (fBare_mono G O a z hd hdeg hadj (valid_singleton G O a z hadj) (by omega))
        (Nat.cast_nonneg d))
  have hsqrt_mass : Real.sqrt (∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length) ≤
      Real.sqrt d * Real.sqrt (bPlus G d O a z (J + 4)) := by
    rw [hmass_eq, ← Real.sqrt_mul (Nat.cast_nonneg d)]
    exact Real.sqrt_le_sqrt hmass_le
  -- `1 / √(J+1) ≤ 1 / √J`
  have hJpos : (0 : ℝ) < J := by exact_mod_cast (by omega : 0 < J)
  have hsJ_pos : 0 < Real.sqrt J := Real.sqrt_pos.2 hJpos
  have hsJ1 : Real.sqrt J ≤ Real.sqrt ((J : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
  have hinv_sqrt : C0 / Real.sqrt ((J : ℝ) + 1) ≤ C0 * (1 / Real.sqrt J) := by
    rw [mul_one_div]
    exact div_le_div_of_nonneg_left hC0 hsJ_pos hsJ1
  -- root occupancy to root angle
  have hzr := SCGen.vacf_bounds (G := G) hlam0 hlam1 T0 z
  have hz0 : 0 < SCGen.vacf G lam T0 z :=
    lt_of_lt_of_le (by have := lamc_pos hd; positivity) hzr.1
  have hocc : SCClock.hcOcc G lam T0 z = 1 - SCGen.vacf G lam T0 z := by
    rw [← SCGen.occf_eq_hcOcc, occ_vac hlam0 hzT0]
  have hang0 : SCGen.opZ G lam (canonOrd G) T0 z ([] : List (Fin d)) = SCGen.vacf G lam T0 z := rfl
  rw [hang0] at htc_app
  have h1 : |SCClock.hcOcc G lam T0 z - (d : ℝ)⁻¹| ≤
      2 * (C0 / Real.sqrt ((J : ℝ) + 1) +
        am_A0 d * Real.sqrt (∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length)) := by
    rw [hocc]
    exact (occ_angle hd hz0 hzr.2).trans (mul_le_mul_of_nonneg_left htc_app (by norm_num))
  have h2 : 2 * C0 * (1 / Real.sqrt J) ≤ C * (1 / Real.sqrt J) :=
    mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hA hsd]) (by positivity)
  have h3 : 2 * am_A0 d * Real.sqrt d * Real.sqrt (bPlus G d O a z (J + 4)) ≤
      C * Real.sqrt (bPlus G d O a z (J + 4)) :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  have h4 : 2 * am_A0 d * Real.sqrt (∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length) ≤
      2 * am_A0 d * Real.sqrt d * Real.sqrt (bPlus G d O a z (J + 4)) := by
    calc 2 * am_A0 d * Real.sqrt (∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length)
        ≤ 2 * am_A0 d * (Real.sqrt d * Real.sqrt (bPlus G d O a z (J + 4))) :=
          mul_le_mul_of_nonneg_left hsqrt_mass (by positivity)
      _ = 2 * am_A0 d * Real.sqrt d * Real.sqrt (bPlus G d O a z (J + 4)) := by ring
  linarith

end CritFPTAS.SCCutsPre.N

#print axioms CritFPTAS.SCCutsPre.N.p7_proof
