import CritFPTAS.SCCutsP2Defs
import CritFPTAS.SCCutsPreFinal

/-!
# CUTS-P2 node `frow_eq_fwdPart`: proof (`frow_eq_fwdPart_proof`, type `FrowEqFwdPartStmt`)

Critical-law forward-cut `condE` separation and `Frow` invariance under full-cut completion
(`proof/cuts.md:17,22,280`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset

namespace CritFPTAS.SCCutsP2.N

open CritFPTAS.SCCutsP2

section helpers

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private def lamVac (d : ℕ) (a : V) : V → ℝ := fun v => if v = a then 0 else lamc d

private lemma lamVac_nonneg {d : ℕ} (hd : 2 ≤ d) (a : V) (v : V) : 0 ≤ lamVac d a v := by
  unfold lamVac; split_ifs
  · exact le_rfl
  · exact (lamc_pos hd).le

private lemma hcWeight_false_one (lam : V → ℝ) : SCProb.hcWeight G lam (fun _ => false) = 1 := by
  unfold SCProb.hcWeight
  have hocc : SCProb.occSet (fun _ : V => false) = ∅ := by ext z; simp [SCProb.occSet]
  rw [hocc, if_pos (by intro u hu; exact (notMem_empty u hu).elim), Finset.prod_empty]

private lemma hcZ_pos' {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v) :
    0 < ∑ τ, SCProb.hcWeight G lam τ := by
  have h0 : ∀ τ, 0 ≤ SCProb.hcWeight G lam τ := fun τ => by
    unfold SCProb.hcWeight; split_ifs
    · exact Finset.prod_nonneg fun z _ => hlam z
    · exact le_rfl
  have hle := Finset.single_le_sum (fun τ _ => h0 τ) (mem_univ (fun _ : V => false))
  rw [hcWeight_false_one] at hle
  linarith

private lemma hcWeight_lamVac_eq {d : ℕ} (a : V) (τ : V → Bool) (hta : τ a = false) :
    SCProb.hcWeight G (lamVac d a) τ = SCProb.hcWeight G (fun _ => lamc d) τ := by
  unfold SCProb.hcWeight
  split_ifs
  · refine Finset.prod_congr rfl fun z hz => ?_
    have hza : z ≠ a := by
      intro h; subst h
      simp [SCProb.occSet, hta] at hz
    simp [lamVac, hza]
  · rfl

private lemma hcWeight_lamVac_zero {d : ℕ} (a : V) (τ : V → Bool) (hta : τ a = true) :
    SCProb.hcWeight G (lamVac d a) τ = 0 := by
  unfold SCProb.hcWeight
  split_ifs
  · exact Finset.prod_eq_zero (i := a) (by simp [SCProb.occSet, hta]) (by simp [lamVac])
  · rfl

/-- Conditioning `muC` on `insert a B` at `σ[a := false]` equals conditioning `hcMu (lamVac a)` on `B`. -/
private lemma condE_insert_eq_lamVac {d : ℕ} (hd : 2 ≤ d) (a : V) (B : Finset V)
    (f : (V → Bool) → ℝ) (σ : V → Bool) :
    SCCutsPre.condE (SCCutsPre.muC G d) (insert a B) f (Function.update σ a false) =
      SCCutsPre.condE (SCProb.hcMu G (lamVac d a)) B f (Function.update σ a false) := by
  set σ0 := Function.update σ a false with hσ0def
  have hσ0a : σ0 a = false := by simp [σ0]
  set Zc : ℝ := ∑ τ, SCProb.hcWeight G (fun _ => lamc d) τ
  set Za : ℝ := ∑ τ, SCProb.hcWeight G (lamVac d a) τ
  have hZc : 0 < Zc := hcZ_pos' G (fun _ => (lamc_pos hd).le)
  have hZa : 0 < Za := hcZ_pos' G (lamVac_nonneg hd a)
  have hsum_eq : ∀ g : (V → Bool) → ℝ,
      (∑ τ, if (∀ z ∈ insert a B, τ z = σ0 z) then
          SCProb.hcWeight G (fun _ => lamc d) τ * g τ else 0) =
      (∑ τ, if (∀ z ∈ B, τ z = σ0 z) then
          SCProb.hcWeight G (lamVac d a) τ * g τ else 0) := by
    intro g
    refine Finset.sum_congr rfl fun τ _ => ?_
    cases hta : τ a
    · have hiff : (∀ z ∈ insert a B, τ z = σ0 z) ↔ (∀ z ∈ B, τ z = σ0 z) := by
        simp only [mem_insert]
        constructor
        · intro h z hz; exact h z (Or.inr hz)
        · intro h z hz
          rcases hz with rfl | hz
          · rw [hta, hσ0a]
          · exact h z hz
      rw [hcWeight_lamVac_eq G a τ hta]
      by_cases hb : ∀ z ∈ B, τ z = σ0 z
      · rw [if_pos (hiff.2 hb), if_pos hb]
      · rw [if_neg (fun h => hb (hiff.1 h)), if_neg hb]
    · have hni : ¬ (∀ z ∈ insert a B, τ z = σ0 z) := by
        intro h
        have := h a (mem_insert_self a B)
        rw [hta, hσ0a] at this; exact Bool.false_ne_true this.symm
      rw [if_neg hni, hcWeight_lamVac_zero G a τ hta, zero_mul, ite_self]
  unfold SCCutsPre.condE SCCutsPre.muC SCProb.hcMu
  have hnum_c : (∑ τ, if (∀ z ∈ insert a B, τ z = σ0 z) then
      SCProb.hcWeight G (fun _ => lamc d) τ / Zc * f τ else 0) =
      (∑ τ, if (∀ z ∈ insert a B, τ z = σ0 z) then
        SCProb.hcWeight G (fun _ => lamc d) τ * f τ else 0) / Zc := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun τ _ => ?_; split_ifs <;> ring
  have hden_c : (∑ τ, if (∀ z ∈ insert a B, τ z = σ0 z) then
      SCProb.hcWeight G (fun _ => lamc d) τ / Zc else 0) =
      (∑ τ, if (∀ z ∈ insert a B, τ z = σ0 z) then
        SCProb.hcWeight G (fun _ => lamc d) τ * 1 else 0) / Zc := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun τ _ => ?_; split_ifs <;> simp
  have hnum_a : (∑ τ, if (∀ z ∈ B, τ z = σ0 z) then
      SCProb.hcWeight G (lamVac d a) τ / Za * f τ else 0) =
      (∑ τ, if (∀ z ∈ B, τ z = σ0 z) then
        SCProb.hcWeight G (lamVac d a) τ * f τ else 0) / Za := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun τ _ => ?_; split_ifs <;> ring
  have hden_a : (∑ τ, if (∀ z ∈ B, τ z = σ0 z) then
      SCProb.hcWeight G (lamVac d a) τ / Za else 0) =
      (∑ τ, if (∀ z ∈ B, τ z = σ0 z) then
        SCProb.hcWeight G (lamVac d a) τ * 1 else 0) / Za := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun τ _ => ?_; split_ifs <;> simp
  rw [hnum_c, hden_c, hnum_a, hden_a,
    div_div_div_cancel_right₀ hZc.ne', div_div_div_cancel_right₀ hZa.ne',
    hsum_eq f, hsum_eq (fun _ => 1)]

private lemma hcMu_lamVac_pos {d : ℕ} (hd : 2 ≤ d) (a : V) {σ : V → Bool}
    (hσ : 0 < SCCutsPre.muC G d σ) :
    0 < SCProb.hcMu G (lamVac d a) (Function.update σ a false) := by
  have hind : IsIndep G (SCProb.occSet σ) := by
    by_contra hni
    unfold SCCutsPre.muC SCProb.hcMu SCProb.hcWeight at hσ
    rw [if_neg hni, zero_div] at hσ
    exact lt_irrefl 0 hσ
  have hind' : IsIndep G (SCProb.occSet (Function.update σ a false)) := by
    intro u hu v hv
    have hu' : u ∈ SCProb.occSet σ := by
      simp only [SCProb.occSet, mem_filter, mem_univ, true_and] at hu ⊢
      by_cases h : u = a
      · subst h; simp at hu
      · rwa [Function.update_of_ne h] at hu
    have hv' : v ∈ SCProb.occSet σ := by
      simp only [SCProb.occSet, mem_filter, mem_univ, true_and] at hv ⊢
      by_cases h : v = a
      · subst h; simp at hv
      · rwa [Function.update_of_ne h] at hv
    exact hind u hu' v hv'
  unfold SCProb.hcMu
  refine div_pos ?_ (hcZ_pos' G (lamVac_nonneg hd a))
  rw [hcWeight_lamVac_eq G a (Function.update σ a false) (by simp)]
  unfold SCProb.hcWeight
  rw [if_pos hind']
  exact Finset.prod_pos fun _ _ => lamc_pos hd

/-- The forward part of a full cut is a forward cut (`proof/cuts.md:3,22`). -/
private lemma isCut_fwdPart {d : ℕ} {a x : V} {T : SCCutsPre.Cut V d}
    (hax : G.Adj a x) (hT : SCCutsPre.IsCut G d x none T) :
    SCCutsPre.IsCut G d x (some a) (SCCutsPre.fwdPart d T a) := by
  set F := SCCutsPre.fwdPart d T a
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

/-- `IsCut` transfers across `CutEq`. -/
private lemma isCut_of_cutEq {d : ℕ} {x : V} {pre : Option V} {T₁ T₂ : SCCutsPre.Cut V d}
    (h1 : SCCutsPre.IsCut G d x pre T₁) (heq : SCCutsPre.CutEq d T₁ T₂) :
    SCCutsPre.IsCut G d x pre T₂ := by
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

private lemma bdry_of_cutEq {d : ℕ} {T₁ T₂ : SCCutsPre.Cut V d}
    (heq : SCCutsPre.CutEq d T₁ T₂) : SCCutsPre.bdry d T₁ = SCCutsPre.bdry d T₂ := by
  obtain ⟨-, hP, hlab⟩ := heq
  unfold SCCutsPre.bdry
  rw [← hP]
  exact Finset.image_congr fun γ hγ => hlab γ (mem_union_right _ hγ)

end helpers

/-- Critical-law forward-cut `condE` separation and `Frow` completion invariance (`proof/cuts.md:17,22,280`). -/
theorem frow_eq_fwdPart_proof {d : ℕ} (hd : 2 ≤ d) (hsep : CondESepFwdStmt d) :
    FrowEqFwdPartStmt d := by
  have hpart1 : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (S : Finset V) (a x : V) (Tf : SCCutsPre.Cut V d),
      SCCutsPre.IsCut G d x (some a) Tf →
      (∀ γ ∈ Tf.S, Tf.lab γ ∉ S) →
      ∀ σ : V → Bool, 0 < SCCutsPre.muC G d σ →
        SCCutsPre.condE (SCCutsPre.muC G d) (insert a (SCCutsPre.bdry d Tf ∪ S))
            (SCCutsPre.occB x) (Function.update σ a false) =
          SCCutsPre.condE (SCCutsPre.muC G d) (insert a (SCCutsPre.bdry d Tf))
            (SCCutsPre.occB x) (Function.update σ a false) := by
    intro V _ _ G _ S a x Tf hTf hS σ hσ
    rw [condE_insert_eq_lamVac G hd, condE_insert_eq_lamVac G hd]
    exact hsep V G (lamVac d a) (lamVac_nonneg hd a) S a x Tf hTf (by simp [lamVac]) hS
      (Function.update σ a false) (hcMu_lamVac_pos G hd a hσ)
  refine ⟨hpart1, ?_⟩
  intro V _ _ G _ a x T Tf hax hT hEq σ hσ
  have hTf_cut : SCCutsPre.IsCut G d x (some a) Tf :=
    isCut_of_cutEq G (isCut_fwdPart G hax hT) hEq
  have hbdry_eq : SCCutsPre.bdry d Tf = SCCutsPre.bdry d (SCCutsPre.fwdPart d T a) :=
    (bdry_of_cutEq hEq).symm
  have hbdry_sub : SCCutsPre.bdry d Tf ⊆ SCCutsPre.bdry d T := by
    rw [hbdry_eq]
    exact Finset.image_subset_image (filter_subset _ _)
  have hbdry_union : SCCutsPre.bdry d Tf ∪ SCCutsPre.bdry d T = SCCutsPre.bdry d T :=
    Finset.union_eq_right.2 hbdry_sub
  have hS_out : ∀ γ ∈ Tf.S, Tf.lab γ ∉ SCCutsPre.bdry d T := by
    intro γ hγ hmem
    have hγF : γ ∈ (SCCutsPre.fwdPart d T a).S := hEq.1.symm ▸ hγ
    have hγT : γ ∈ T.S := (mem_filter.1 hγF).1
    have hlab : Tf.lab γ = T.lab γ := (hEq.2.2 γ (mem_union_left _ hγF)).symm
    obtain ⟨γP, hγP, hγPlab⟩ := mem_image.1 hmem
    exact hT.bdry_out γP hγP γ hγT (by rw [hγPlab, hlab])
  have hcond := hpart1 V G (SCCutsPre.bdry d T) a x Tf hTf_cut hS_out σ hσ
  rw [hbdry_union] at hcond
  unfold SCCutsPre.Frow
  rw [hcond]

end CritFPTAS.SCCutsP2.N
