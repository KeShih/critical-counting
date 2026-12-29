import CritFPTAS.SCCutsPivotDefs
import CritFPTAS.SCCutsPreFinal
import CritFPTAS.SCCutsPivotN_wpiv_bound

/-!
# CUTS-PIVOT node `cut_piv` (proof)

Proves `CutPivStmt d` (`SCCutsPivotNodes.lean:27`, `proof/cuts.md:277–280`): full cut from
`cut_orig`, forward part stopped at `exRoots` (`cut_ext_aux.stopAt`), balanced by `cut_bal`,
completed by `cut_complete`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset

namespace CritFPTAS.SCCutsPivot.N.cut_piv_aux

open CritFPTAS.SCCutsPre
open CritFPTAS.SCCutsPre.N.cut_ext_aux (stopAt mem_stopAt_P stopAt_S_sub stopAt_P_sub
  stopAt_isCut stopAt_missing stopAt_depthLe lab_not_mem_P route_injOn route_getLastD
  prefix_mem_SP card_hitO_mul_inv_pow_le_bPlus bExt_eq_bPlus_of_pivots_singleton bPlus_nonneg
  sum_inv_pow_Ico_le_one)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ}

/-- The forward part of a full cut is a forward cut (copy of the private
`SCCutsP2N_frow_eq_fwdPart.lean:156`). -/
lemma isCut_fwdPart {a x : V} {T : Cut V d} (hax : G.Adj a x) (hT : IsCut G d x none T) :
    IsCut G d x (some a) (fwdPart d T a) := by
  set F := fwdPart d T a
  have hF_S_sub : F.S ⊆ T.S := filter_subset _ _
  have hF_P_sub : F.P ⊆ T.P := filter_subset _ _
  have hF_U_sub : F.S ∪ F.P ⊆ T.S ∪ T.P := union_subset_union hF_S_sub hF_P_sub
  have hpred : ∀ γ ∈ F.S ∪ F.P, ∀ k : Fin (d + 1), [k] <+: γ → T.lab [k] ≠ a := by
    intro γ hγ
    rcases mem_union.1 hγ with hS | hP
    · exact (mem_filter.1 hS).2
    · exact (mem_filter.1 hP).2
  refine
    { root_mem := mem_filter.2 ⟨hT.root_mem, fun k hk => by cases hk with | intro t ht => cases ht⟩
      root_lab := hT.root_lab
      disj := hT.disj.mono hF_S_sub hF_P_sub
      par_mem := fun γ hγ hne => by
        refine mem_filter.2 ⟨hT.par_mem γ (hF_U_sub hγ) hne, fun k hk => ?_⟩
        exact hpred γ hγ k (hk.trans (List.dropLast_prefix γ))
      adj := fun γ hγ hne => hT.adj γ (hF_U_sub hγ) hne
      inj := hT.inj.mono (by exact_mod_cast hF_S_sub)
      bdry_out := fun γ hγ γ' hγ' => hT.bdry_out γ (hF_P_sub hγ) γ' (hF_S_sub hγ')
      kids_inj := fun γ i j hi hj => hT.kids_inj γ i j (hF_U_sub hi) (hF_U_sub hj)
      complete := fun γ hγ z hadj => by
        rcases hT.complete γ (hF_S_sub hγ) z hadj with ⟨hne, hz⟩ | ⟨-, hpre⟩ | ⟨i, hi, hl⟩
        · exact Or.inl ⟨hne, hz⟩
        · cases hpre
        · by_cases hnil : γ = []
          · subst hnil
            by_cases hza : z = a
            · exact Or.inr (Or.inl ⟨rfl, congrArg some hza.symm⟩)
            · refine Or.inr (Or.inr ⟨i, ?_, hl⟩)
              have hp : ∀ k : Fin (d + 1), [k] <+: [i] → T.lab [k] ≠ a := by
                intro k hk
                have hki : k = i := by
                  obtain ⟨t, ht⟩ := hk
                  cases ht; rfl
                rw [List.nil_append] at hl
                rw [hki, hl]; exact hza
              rcases mem_union.1 hi with hS | hP
              · exact mem_union_left _ (mem_filter.2 ⟨hS, hp⟩)
              · exact mem_union_right _ (mem_filter.2 ⟨hP, hp⟩)
          · refine Or.inr (Or.inr ⟨i, ?_, hl⟩)
            have hp : ∀ k : Fin (d + 1), [k] <+: γ ++ [i] → T.lab [k] ≠ a := by
              intro k hk
              cases γ with
              | nil => exact absurd rfl hnil
              | cons b l =>
                have hk' : [k] <+: b :: l := by
                  obtain ⟨t, ht⟩ := hk
                  simp only [List.cons_append, List.nil_append, List.cons.injEq] at ht
                  exact ⟨l, by simp [ht.1]⟩
                exact (mem_filter.1 hγ).2 k hk'
            rcases mem_union.1 hi with hS | hP
            · exact mem_union_left _ (mem_filter.2 ⟨hS, hp⟩)
            · exact mem_union_right _ (mem_filter.2 ⟨hP, hp⟩)
      no_back := fun γ i hi => by
        refine ⟨(hT.no_back γ i (hF_U_sub hi)).1, fun hnil => ?_⟩
        subst hnil
        intro heq
        have hlab : T.lab [i] = a := (Option.some.inj heq).symm
        exact hpred [i] hi i (List.prefix_refl [i]) hlab
      pre_out := fun b hb γ hγ hlab => by
        cases hb
        have hxa : G.Adj (T.lab []) a := by rw [hT.root_lab]; exact hax.symm
        obtain ⟨ka, hka_mem, hka_lab⟩ :
            ∃ i : Fin (d + 1), [i] ∈ T.S ∪ T.P ∧ T.lab [i] = a := by
          rcases hT.complete [] hT.root_mem a hxa with ⟨hne, -⟩ | ⟨-, hp⟩ | ⟨i, hi, hl⟩
          · exact absurd rfl hne
          · cases hp
          · exact ⟨i, by simpa using hi, by simpa using hl⟩
        have hlab' : T.lab γ = a := hlab
        rcases mem_union.1 hka_mem with hkaS | hkaP
        · have heq : γ = [ka] := hT.inj (hF_S_sub hγ) hkaS (by rw [hlab', hka_lab])
          exact (mem_filter.1 hγ).2 ka (heq ▸ List.prefix_refl [ka]) hka_lab
        · exact hT.bdry_out [ka] hkaP γ (hF_S_sub hγ) (by rw [hka_lab, hlab']) }

/-- `IsCut` transfers across `CutEq` (copy of the private `SCCutsP2N_frow_eq_fwdPart.lean:234`). -/
lemma isCut_of_cutEq {x : V} {pre : Option V} {T₁ T₂ : Cut V d}
    (h1 : IsCut G d x pre T₁) (heq : CutEq d T₁ T₂) : IsCut G d x pre T₂ := by
  obtain ⟨hS, hP, hlab⟩ := heq
  have hU : T₁.S ∪ T₁.P = T₂.S ∪ T₂.P := by rw [hS, hP]
  have hl : ∀ γ ∈ T₂.S ∪ T₂.P, T₂.lab γ = T₁.lab γ := fun γ hγ =>
    (hlab γ (hU.symm ▸ hγ)).symm
  have hlS : ∀ γ ∈ T₂.S, T₂.lab γ = T₁.lab γ := fun γ hγ => hl γ (mem_union_left _ hγ)
  have hlP : ∀ γ ∈ T₂.P, T₂.lab γ = T₁.lab γ := fun γ hγ => hl γ (mem_union_right _ hγ)
  refine
    { root_mem := hS ▸ h1.root_mem
      root_lab := by rw [hlS [] (hS ▸ h1.root_mem)]; exact h1.root_lab
      disj := hS ▸ hP ▸ h1.disj
      par_mem := fun γ hγ hne => hS ▸ h1.par_mem γ (hU.symm ▸ hγ) hne
      adj := fun γ hγ hne => by
        have hpar : γ.dropLast ∈ T₂.S := hS ▸ h1.par_mem γ (hU.symm ▸ hγ) hne
        rw [hlS _ hpar, hl _ hγ]
        exact h1.adj γ (hU.symm ▸ hγ) hne
      inj := fun γ₁ hγ₁ γ₂ hγ₂ he => by
        have h1' : γ₁ ∈ T₂.S := hγ₁
        have h2' : γ₂ ∈ T₂.S := hγ₂
        rw [hlS γ₁ h1', hlS γ₂ h2'] at he
        exact h1.inj (hS ▸ h1') (hS ▸ h2') he
      bdry_out := fun γ hγ γ' hγ' => by
        rw [hlP γ hγ, hlS γ' hγ']
        exact h1.bdry_out γ (hP ▸ hγ) γ' (hS ▸ hγ')
      kids_inj := fun γ i j hi hj he => by
        rw [hl _ hi, hl _ hj] at he
        exact h1.kids_inj γ i j (hU.symm ▸ hi) (hU.symm ▸ hj) he
      complete := fun γ hγ z hadj => by
        rw [hlS γ hγ] at hadj
        rcases h1.complete γ (hS ▸ hγ) z hadj with ⟨hne, hz⟩ | ⟨hnil, hp⟩ | ⟨i, hi, hli⟩
        · have hpar : γ.dropLast ∈ T₂.S := hS ▸ h1.par_mem γ (mem_union_left _ (hS ▸ hγ)) hne
          exact Or.inl ⟨hne, by rw [hlS _ hpar]; exact hz⟩
        · exact Or.inr (Or.inl ⟨hnil, hp⟩)
        · exact Or.inr (Or.inr ⟨i, hU ▸ hi, by rw [hl _ (hU ▸ hi)]; exact hli⟩)
      no_back := fun γ i hi => by
        have h1nb := h1.no_back γ i (hU.symm ▸ hi)
        refine ⟨fun hne => ?_, fun hnil => ?_⟩
        · have hγS : γ ∈ T₂.S := by
            have := h1.par_mem (γ ++ [i]) (hU.symm ▸ hi) (by simp)
            simpa [hS] using this
          have hpar : γ.dropLast ∈ T₂.S := hS ▸ h1.par_mem γ (mem_union_left _ (hS ▸ hγS)) hne
          rw [hl _ hi, hlS _ hpar]
          exact h1nb.1 hne
        · subst hnil
          rw [hl [i] hi]
          exact h1nb.2 rfl
      pre_out := fun b hb γ hγ => by
        rw [hlS γ hγ]
        exact h1.pre_out b hb γ (hS ▸ hγ) }

lemma cutEq_symm {T₁ T₂ : Cut V d} (h : CutEq d T₁ T₂) : CutEq d T₂ T₁ :=
  ⟨h.1.symm, h.2.1.symm, fun γ hγ => (h.2.2 γ (by rw [h.1, h.2.1]; exact hγ)).symm⟩

lemma shortening_fwdPart (T : Cut V d) (a : V) : IsShortening d (fwdPart d T a) T :=
  ⟨filter_subset _ _, (filter_subset _ _).trans subset_union_right, fun _ _ => rfl⟩

lemma shortening_stopAt (T : Cut V d) (U : Finset V) : IsShortening d (stopAt T U) T :=
  ⟨stopAt_S_sub, stopAt_P_sub, fun _ _ => rfl⟩

lemma shortening_trans {T₁ T₂ T₃ : Cut V d} (h₁ : IsShortening d T₁ T₂)
    (h₂ : IsShortening d T₂ T₃) : IsShortening d T₁ T₃ := by
  have hU : T₁.S ∪ T₁.P ⊆ T₂.S ∪ T₂.P := union_subset (h₁.1.trans subset_union_left) h₁.2.1
  refine ⟨h₁.1.trans h₂.1, fun γ hγ => ?_, fun γ hγ => (h₁.2.2 γ hγ).trans (h₂.2.2 γ (hU hγ))⟩
  rcases mem_union.1 (h₁.2.1 hγ) with h | h
  · exact mem_union_left _ (h₂.1 h)
  · exact h₂.2.1 h

lemma mem_fwdPart_SP {T : Cut V d} {a : V} {γ : List (Fin (d + 1))} :
    γ ∈ (fwdPart d T a).S ∪ (fwdPart d T a).P ↔
      γ ∈ T.S ∪ T.P ∧ ∀ k : Fin (d + 1), [k] <+: γ → T.lab [k] ≠ a := by
  simp only [fwdPart, mem_union, mem_filter]
  tauto

/-- Taking the forward part at `a` removes at most the root slot of `a`: formal vacant leaves do
not increase (`proof/cuts.md:22`). -/
lemma missing_fwdPart_le {x a : V} {T : Cut V d} (hT : IsCut G d x none T)
    {γ : List (Fin (d + 1))} (hγ : γ ∈ (fwdPart d T a).S) :
    missing d (some a) (fwdPart d T a) γ ≤ missing d none T γ := by
  have hγc : ∀ k : Fin (d + 1), [k] <+: γ → T.lab [k] ≠ a := (mem_filter.1 hγ).2
  unfold missing
  by_cases hnil : γ = []
  · subst hnil
    have e1 : slotCount d (some a) ([] : List (Fin (d + 1))) = d := by simp [slotCount]
    have e2 : slotCount d (none : Option V) ([] : List (Fin (d + 1))) = d + 1 := by
      simp [slotCount]
    rw [e1, e2]
    suffices h : kidCount d T [] ≤ kidCount d (fwdPart d T a) [] + 1 by omega
    unfold kidCount
    set A := univ.filter (fun i : Fin (d + 1) => [i] ∈ T.S ∪ T.P ∧ T.lab [i] = a)
    have hsub : univ.filter (fun i : Fin (d + 1) => [] ++ [i] ∈ T.S ∪ T.P) ⊆
        univ.filter (fun i : Fin (d + 1) =>
          [] ++ [i] ∈ (fwdPart d T a).S ∪ (fwdPart d T a).P) ∪ A := by
      intro i hi
      have hi' : [i] ∈ T.S ∪ T.P := by simpa using hi
      by_cases hl : T.lab [i] = a
      · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, hi', hl⟩)
      · refine mem_union_left _ ?_
        simp only [mem_filter, mem_univ, true_and, List.nil_append]
        refine mem_fwdPart_SP.2 ⟨hi', fun k hk => ?_⟩
        have hki : [k] = [i] := hk.eq_of_length (by simp)
        rw [List.singleton_inj.1 hki]; exact hl
    have hA : A.card ≤ 1 := by
      refine card_le_one.2 fun i hi j hj => ?_
      simp only [A, mem_filter, mem_univ, true_and] at hi hj
      exact hT.kids_inj [] i j hi.1 hj.1 (hi.2.trans hj.2.symm)
    have := (card_le_card hsub).trans (card_union_le _ _)
    omega
  · have e : slotCount d (some a) γ = slotCount d (none : Option V) γ := by
      simp [slotCount, hnil]
    rw [e]
    refine Nat.sub_le_sub_left ?_ _
    unfold kidCount
    refine card_le_card fun i hi => ?_
    have hi' : γ ++ [i] ∈ T.S ∪ T.P := (mem_filter.1 hi).2
    refine mem_filter.2 ⟨mem_univ _, mem_fwdPart_SP.2 ⟨hi', fun k hk => hγc k ?_⟩⟩
    refine List.prefix_of_prefix_length_le hk (List.prefix_append γ [i]) ?_
    simp only [List.length_singleton]
    exact List.length_pos_iff.2 hnil

lemma depthLe_fwdPart {x a : V} {T : Cut V d} (hT : IsCut G d x none T) {m : ℕ}
    (h : DepthLe d none T m) : DepthLe d (some a) (fwdPart d T a) m :=
  ⟨fun γ hγ => h.1 γ (mem_filter.1 hγ).1, fun γ hγ hmiss =>
    h.2 γ (mem_filter.1 hγ).1 (lt_of_lt_of_le hmiss (missing_fwdPart_le hT hγ))⟩

/-- Finite partial sums of the `wpiv` series (`SCCutsPivotDefs.lean:43`). -/
lemma sum_le_wpiv (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {P : List V} {x a : V}
    (hxX : x ∈ exRoots G P) (hpiv : pivots G P x = {a}) (N : ℕ) :
    ∑ l ∈ Ico 1 N, ((d : ℝ)⁻¹) ^ l * bExt G d P x l ≤ wpiv G d P x := by
  have hxa : G.Adj x a := (mem_filter.1 (hpiv ▸ mem_singleton_self a)).2
  have hb0 : ∀ J, 0 ≤ bExt G d P x J := fun J => by
    rw [bExt_eq_bPlus_of_pivots_singleton G d hpiv]; exact bPlus_nonneg G hd hdeg hxa J
  have hb1 : ∀ J, bExt G d P x J ≤ 1 := fun J => by
    rw [bExt_eq_bPlus_of_pivots_singleton G d hpiv]
    unfold bPlus
    exact sub_le_self _ (sum_nonneg fun _ _ => by positivity)
  have hinv0 : 0 ≤ (d : ℝ)⁻¹ := by positivity
  have hinv1 : (d : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < d))
  set g : ℕ → ℝ := fun k => ((d : ℝ)⁻¹) ^ (k + 1) * bExt G d P x (k + 1) with hg
  have hg0 : ∀ k, 0 ≤ g k := fun k => mul_nonneg (by positivity) (hb0 _)
  have hgs : Summable g := by
    refine Summable.of_nonneg_of_le hg0 (fun k => ?_) (summable_geometric_of_lt_one hinv0 hinv1)
    calc g k ≤ ((d : ℝ)⁻¹) ^ (k + 1) * 1 := mul_le_mul_of_nonneg_left (hb1 _) (by positivity)
      _ ≤ ((d : ℝ)⁻¹) ^ k := by
          rw [mul_one]; exact pow_le_pow_of_le_one hinv0 hinv1.le (Nat.le_succ k)
  unfold wpiv
  rw [if_pos hxX, Finset.sum_Ico_eq_sum_range]
  calc ∑ k ∈ range (N - 1), ((d : ℝ)⁻¹) ^ (1 + k) * bExt G d P x (1 + k)
      = ∑ k ∈ range (N - 1), g k := sum_congr rfl fun k _ => by simp only [hg, add_comm 1 k]
    _ ≤ ∑' k, g k := hgs.sum_le_tsum _ (fun k _ => hg0 k)

/-- The new stop-leaves of the forward part stopped at `X = exRoots G P` carry squared mass at most
`min 1 (wpiv x)` (`proof/cuts.md:278–279`). -/
lemma pnew_le (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {P : List V} {x a : V}
    (hxX : x ∈ exRoots G P) (hpiv : pivots G P x = {a}) {F : Cut V d}
    (hF : IsCut G d x (some a) F) :
    ∑ γ ∈ (stopAt F (exRoots G P)).P.filter (fun γ => γ ∉ F.P), ((d : ℝ)⁻¹) ^ (2 * γ.length) ≤
      min 1 (wpiv G d P x) := by
  set U := exRoots G P with hU
  set T1 := stopAt F U with hT1
  set Pnew := T1.P.filter (fun γ => γ ∉ F.P) with hPnew
  set O := P.toFinset ∪ exRoots G P with hO
  have ha_mem : a ∈ pivots G P x := hpiv ▸ mem_singleton_self a
  have haP : a ∈ P.toFinset := (mem_filter.1 ha_mem).1
  have hxa : G.Adj x a := (mem_filter.1 ha_mem).2
  have hcut1 : IsCut G d x (some a) T1 := stopAt_isCut hF
  have hnotP1 : ∀ γ ∈ T1.S ∪ T1.P, T1.lab γ ∉ P.toFinset := lab_not_mem_P hF hxX hpiv subset_rfl
  have hsubP : Pnew ⊆ T1.P := filter_subset _ _
  have hlen : ∀ γ ∈ Pnew, γ.length ∈ Ico 1 (Fintype.card V) := by
    intro γ hγ
    have hγP := hsubP hγ
    have hne : γ ≠ [] := (mem_stopAt_P.1 hγP).2.1
    have hnd := (Walks.mem_pfrom.1 (route_mem_pfrom hcut1 γ (mem_union_right _ hγP))).2.1
    have hc := hnd.length_le_card
    rw [length_route] at hc
    exact mem_Ico.2 ⟨Nat.succ_le_of_lt (List.length_pos_iff.2 hne), by omega⟩
  have hroute : ∀ γ ∈ Pnew, route d T1 γ ∈ (Walks.pfrom G x).filter
      (fun p => p.length = γ.length + 1 ∧ a ∉ p ∧ p.getLastD x ∈ O) := by
    intro γ hγ
    obtain ⟨hγP, hγnot⟩ := mem_filter.1 hγ
    have hγSP : γ ∈ T1.S ∪ T1.P := mem_union_right _ hγP
    have hlabU : T1.lab γ ∈ U := (mem_stopAt_P.1 hγP).2.2.2.resolve_left hγnot
    refine mem_filter.2 ⟨route_mem_pfrom hcut1 γ hγSP, length_route _ _, ?_, ?_⟩
    · intro hmem
      obtain ⟨δ, hδ, hlab⟩ := mem_route.1 hmem
      exact hnotP1 δ (prefix_mem_SP hcut1 hγSP hδ) (hlab.symm ▸ haP)
    · rw [route_getLastD]; exact mem_union_right _ hlabU
  have hq : ∀ l ∈ Ico 1 (Fintype.card V),
      ((Pnew.filter (fun γ => γ.length = l)).card : ℝ) * ((d : ℝ)⁻¹) ^ l ≤ 1 ∧
      ((Pnew.filter (fun γ => γ.length = l)).card : ℝ) * ((d : ℝ)⁻¹) ^ l ≤ bExt G d P x l := by
    intro l hl
    have hl1 : 1 ≤ l := (mem_Ico.1 hl).1
    set HitO := (Walks.pfrom G x).filter
      (fun p => p.length = l + 1 ∧ a ∉ p ∧ p.getLastD x ∈ O) with hHitO
    have hcard : (Pnew.filter (fun γ => γ.length = l)).card ≤ HitO.card := by
      refine card_le_card_of_injOn (route d T1) ?_ ?_
      · intro γ hγ
        have hγ' : γ ∈ Pnew.filter (fun γ => γ.length = l) := hγ
        obtain ⟨hγP, hγl⟩ := mem_filter.1 hγ'
        have h := hroute γ hγP
        rw [hγl] at h
        exact h
      · exact (route_injOn hcut1).mono fun γ hγ => mem_union_right _ (hsubP (mem_filter.1 hγ).1)
    have hb : (HitO.card : ℝ) * ((d : ℝ)⁻¹) ^ l ≤ bPlus G d O a x l :=
      card_hitO_mul_inv_pow_le_bPlus G hd hdeg hxa hl1
    have hb1 : bPlus G d O a x l ≤ 1 := by
      unfold bPlus
      exact sub_le_self _ (sum_nonneg fun _ _ => by positivity)
    have hcR : ((Pnew.filter (fun γ => γ.length = l)).card : ℝ) * ((d : ℝ)⁻¹) ^ l ≤
        (HitO.card : ℝ) * ((d : ℝ)⁻¹) ^ l :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    rw [bExt_eq_bPlus_of_pivots_singleton G d hpiv]
    exact ⟨(hcR.trans hb).trans hb1, hcR.trans hb⟩
  have hsum : ∑ γ ∈ Pnew, ((d : ℝ)⁻¹) ^ (2 * γ.length) =
      ∑ l ∈ Ico 1 (Fintype.card V), ((d : ℝ)⁻¹) ^ l *
        (((Pnew.filter (fun γ => γ.length = l)).card : ℝ) * ((d : ℝ)⁻¹) ^ l) := by
    rw [← Finset.sum_fiberwise_of_maps_to hlen]
    refine sum_congr rfl fun l _ => ?_
    rw [sum_congr rfl (fun γ hγ => by rw [(mem_filter.1 hγ).2]), sum_const, nsmul_eq_mul,
      two_mul, pow_add]
    ring
  rw [hsum]
  refine le_min ?_ ?_
  · calc _ ≤ ∑ l ∈ Ico 1 (Fintype.card V), ((d : ℝ)⁻¹) ^ l * 1 :=
          sum_le_sum fun l hl => mul_le_mul_of_nonneg_left (hq l hl).1 (by positivity)
      _ ≤ 1 := by simp only [mul_one]; exact sum_inv_pow_Ico_le_one hd _
  · calc _ ≤ ∑ l ∈ Ico 1 (Fintype.card V), ((d : ℝ)⁻¹) ^ l * bExt G d P x l :=
          sum_le_sum fun l hl => mul_le_mul_of_nonneg_left (hq l hl).2 (by positivity)
      _ ≤ wpiv G d P x := sum_le_wpiv hd hdeg hxX hpiv _

end CritFPTAS.SCCutsPivot.N.cut_piv_aux

namespace CritFPTAS.SCCutsPivot.N

open CritFPTAS.SCCutsPivot
open CritFPTAS.SCCutsPre
open CritFPTAS.SCCutsPivot.N.cut_piv_aux
open CritFPTAS.SCCutsPre.N.cut_ext_aux (stopAt stopAt_S_sub stopAt_isCut stopAt_missing
  stopAt_depthLe lab_not_mem_P)

/-- **[CUT-PIV]** (`SCCutsPivotNodes.lean:27`, `proof/cuts.md:277–280`). -/
theorem cut_piv_proof {d : ℕ} (hd : 2 ≤ d) : CutPivStmt d := by
  obtain ⟨Cw, -, hW⟩ := wpiv_bound_proof hd
  obtain ⟨Co, hOrig⟩ := SCCutsPre.cut_orig hd
  obtain ⟨Cb, hBal⟩ := SCCutsPre.cut_bal hd
  set C₀ : ℕ := max 1 (max Co (Cb * (2 * Co + 1))) with hC₀
  obtain ⟨K, C, hComp⟩ := SCCutsPre.cut_complete hd C₀
  refine ⟨max 1 K, C, le_max_left _ _, ?_⟩
  intro V _ _ G _ hdeg P x a hxX hpiv
  have ha_mem : a ∈ pivots G P x := hpiv ▸ Finset.mem_singleton_self a
  have hxa : G.Adj x a := (Finset.mem_filter.1 ha_mem).2
  -- `Vpiv` facts
  have hWx := hW V G hdeg P
  set Vi := Vpiv G d P x with hVi
  have hV0pos : 0 < V0c G d x := SCCutsPre.V0c_pos hd V G hdeg x
  have hw0 : 0 ≤ wpiv G d P x := hWx.1 x
  have hV0le : V0c G d x ≤ Vi := (hWx.2.1 x).1
  have hVle1 : Vi ≤ 1 := (hWx.2.1 x).2
  have hVpos : 0 < Vi := lt_of_lt_of_le hV0pos hV0le
  set r := SCTransport.rIdx d Vi with hr
  set m := max 1 r with hm
  have hm1 : 1 ≤ m := le_max_left _ _
  have hrm : r ≤ m := le_max_right _ _
  have hmr : m ≤ r + 1 := max_le (by omega) (by omega)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hdm : ((d : ℝ)⁻¹) ^ m ≤ Vi :=
    (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hd1) hrm).trans
      (SCCutsPre.inv_pow_rIdx_le hd hVpos)
  -- the full cut `T0`, its forward part `F`, stopped at `X` (`T1`)
  obtain ⟨T0, hcut0, hgeo0, -, hbal0, hdep0, hmass0⟩ :=
    hOrig V G hdeg x none (fun b hb => by cases hb) m hm1
  set F := fwdPart d T0 a with hF
  have hcutF : IsCut G d x (some a) F := isCut_fwdPart hxa.symm hcut0
  set U := exRoots G P with hU
  set T1 := stopAt F U with hT1
  have hcut1 : IsCut G d x (some a) T1 := stopAt_isCut hcutF
  have hdep1 : DepthLe d (some a) T1 m :=
    stopAt_depthLe (by omega) hcutF (depthLe_fwdPart hcut0 hdep0)
  have hnotP1 : ∀ γ ∈ T1.S ∪ T1.P, T1.lab γ ∉ P.toFinset :=
    lab_not_mem_P hcutF hxX hpiv subset_rfl
  -- squared leaf mass of `T1`
  have hmass1 : leafMass d (some a) T1 ≤ ((2 * Co + 1 : ℕ) : ℝ) * Vi := by
    have hold : (∑ γ ∈ T1.P.filter (fun γ => γ ∈ F.P), ((d : ℝ)⁻¹) ^ (2 * γ.length)) +
        ∑ γ ∈ T1.S, (missing d (some a) T1 γ : ℝ) * ((d : ℝ)⁻¹) ^ (2 * (γ.length + 1)) ≤
        leafMass d none T0 := by
      unfold leafMass
      refine add_le_add ?_ ?_
      · exact sum_le_sum_of_subset_of_nonneg
          (fun γ hγ => (Finset.mem_filter.1 (Finset.mem_filter.1 hγ).2).1)
          (fun _ _ _ => by positivity)
      · calc ∑ γ ∈ T1.S, (missing d (some a) T1 γ : ℝ) * ((d : ℝ)⁻¹) ^ (2 * (γ.length + 1))
            ≤ ∑ γ ∈ T1.S, (missing d none T0 γ : ℝ) * ((d : ℝ)⁻¹) ^ (2 * (γ.length + 1)) :=
              sum_le_sum fun γ hγ => by
                rw [stopAt_missing hcutF hγ]
                exact mul_le_mul_of_nonneg_right
                  (by exact_mod_cast missing_fwdPart_le hcut0 (stopAt_S_sub hγ)) (by positivity)
          _ ≤ ∑ γ ∈ T0.S, (missing d none T0 γ : ℝ) * ((d : ℝ)⁻¹) ^ (2 * (γ.length + 1)) :=
              sum_le_sum_of_subset_of_nonneg
                (fun γ hγ => (Finset.mem_filter.1 (stopAt_S_sub hγ)).1)
                (fun _ _ _ => by positivity)
    have hnewV : (∑ γ ∈ T1.P.filter (fun γ => γ ∉ F.P), ((d : ℝ)⁻¹) ^ (2 * γ.length)) ≤ Vi :=
      (pnew_le hd hdeg hxX hpiv hcutF).trans
        (le_min (min_le_left _ _) ((min_le_right _ _).trans (le_add_of_nonneg_left hV0pos.le)))
    have hT0V : leafMass d none T0 ≤ (2 * Co : ℝ) * Vi := by
      calc leafMass d none T0 ≤ (Co : ℝ) * (V0c G d x + ((d : ℝ)⁻¹) ^ m) := hmass0
        _ ≤ (Co : ℝ) * (Vi + Vi) :=
            mul_le_mul_of_nonneg_left (add_le_add hV0le hdm) (Nat.cast_nonneg _)
        _ = (2 * Co : ℝ) * Vi := by ring
    have hsplit : leafMass d (some a) T1 =
        (∑ γ ∈ T1.P.filter (fun γ => γ ∈ F.P), ((d : ℝ)⁻¹) ^ (2 * γ.length)) +
        (∑ γ ∈ T1.P.filter (fun γ => γ ∉ F.P), ((d : ℝ)⁻¹) ^ (2 * γ.length)) +
        ∑ γ ∈ T1.S, (missing d (some a) T1 γ : ℝ) * ((d : ℝ)⁻¹) ^ (2 * (γ.length + 1)) := by
      unfold leafMass
      rw [← Finset.sum_filter_add_sum_filter_not T1.P (fun γ => γ ∈ F.P)]
    rw [hsplit]
    push_cast
    linarith
  -- balance `T1` (`T2`) and complete it (`T`)
  obtain ⟨T2, hcut2, hsh21, hbal2, hdep2, hmass2⟩ := hBal V G hdeg x (some a) T1 hcut1
  have hsh2F : IsShortening d T2 F := shortening_trans hsh21 (shortening_stopAt F U)
  have hsh2T0 : IsShortening d T2 T0 := shortening_trans hsh2F (shortening_fwdPart T0 a)
  have hgeo2 : IsGeod d G x T2 := SCCutsPre.isGeod_of_shortening hsh2T0 hgeo0
  have hC0_1 : 1 ≤ C₀ := le_max_left _ _
  have hC0_o : Co ≤ C₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hC0_b : Cb * (2 * Co + 1) ≤ C₀ := (le_max_right _ _).trans (le_max_right _ _)
  have hadm2 : IsAdmCut G d G 4 C₀ x (some a) r Vi T2 := by
    refine ⟨hcut2, hgeo2, hbal2, depthLe_mono (hdep2 m hdep1) (by omega), ?_⟩
    calc leafMass d (some a) T2 ≤ (Cb : ℝ) * leafMass d (some a) T1 := hmass2
      _ ≤ (Cb : ℝ) * (((2 * Co + 1 : ℕ) : ℝ) * Vi) :=
          mul_le_mul_of_nonneg_left hmass1 (Nat.cast_nonneg _)
      _ = ((Cb * (2 * Co + 1) : ℕ) : ℝ) * Vi := by push_cast; ring
      _ ≤ (C₀ : ℝ) * Vi := mul_le_mul_of_nonneg_right (by exact_mod_cast hC0_b) hVpos.le
  have hmass0' : leafMass d none T0 ≤ (C₀ : ℝ) * (V0c G d x + ((d : ℝ)⁻¹) ^ m) :=
    hmass0.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hC0_o)
      (add_nonneg hV0pos.le (by positivity)))
  obtain ⟨T, hadmT, hceq, -⟩ := hComp V G hdeg x a hxa T0 m hcut0 hgeo0 hbal0 hdep0 hmass0'
    Vi hV0le hVle1 hrm T2 hsh2F hadm2
  refine ⟨T, ⟨hadmT.cut, hadmT.geod, isBal_mono hadmT.bal (le_max_right _ _), hadmT.depth,
    hadmT.mass⟩, isCut_of_cutEq hcut2 (cutEq_symm hceq), ?_⟩
  intro γ hγ
  have hγ2 : γ ∈ T2.S := hceq.1 ▸ hγ
  have h1 : T.lab γ = T2.lab γ := hceq.2.2 γ (Finset.mem_union_left _ hγ)
  rw [h1, hsh21.2.2 γ (Finset.mem_union_left _ hγ2)]
  exact hnotP1 γ (Finset.mem_union_left _ (hsh21.1 hγ2))

end CritFPTAS.SCCutsPivot.N
