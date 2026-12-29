import CritFPTAS.SCCutsPreStmts
import CritFPTAS.SCTransportFinal

/-!
# CUTS-PRE node [P9-NORM] `p9_norm`: proof (`p9_norm_proof`, the frozen type `P9NormStmt`)

Source: `proof/cuts.md:90-111` (group norm `‖Γ_R‖_{2→2} ≤ C R^{-1/2}` via (H12), `cut_markov`,
double Hölder with `2 < b' < b`, leaf profile, and (P10) at `s = 2/q'`).
Frozen statement: `CritFPTAS.SCCutsPre.P9NormStmt` (`SCCutsPreStmts.lean:417`);
template: `N.p9_norm` (`SCCutsPreNodes.lean:180`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CritFPTAS.SCCutsPre.N.p9_norm_aux

open CritFPTAS CritFPTAS.SCCutsPre

/-! ### 1. Structural bridges from `IsCut` to `SCHeat` -/

section cut_bridges

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

/-- Every word in `T.P` is nonempty (since `[] ∈ T.S` and `Disjoint T.S T.P`). -/
lemma mem_P_ne_nil {x : V} {pre : Option V} {T : Cut V d} (hT : IsCut G d x pre T)
    {γ : List (Fin (d + 1))} (hγ : γ ∈ T.P) : γ ≠ [] := by
  rintro rfl
  exact Finset.disjoint_left.1 hT.disj hT.root_mem hγ

/-- `IsCut` + `RowsOK.lam_int` + degree bound give `SCHeat.PinTree`. -/
lemma isCut_pinTree (hdeg : ∀ v, G.degree v ≤ d + 1) {lamLo : ℝ} {lam : V → ℝ}
    {x : V} {pre : Option V} {T : Cut V d} (hT : IsCut G d x pre T)
    (hlam : ∀ γ ∈ T.S, lamLo ≤ lam (T.lab γ) ∧ lam (T.lab γ) ≤ lamc d) :
    SCHeat.PinTree d lamLo T.S T.P (fun γ => lam (T.lab γ)) where
  root_mem := hT.root_mem
  card_le := by simp
  disj := hT.disj
  pin_par γ hγ := by
    have hne := mem_P_ne_nil hT hγ
    exact ⟨hne, hT.par_mem γ (mem_union_right _ hγ) hne⟩
  branch v hv := by
    set U := univ.filter (fun j : Fin (d + 1) => v ++ [j] ∈ T.S ∪ T.P)
    by_cases hvS : v ∈ T.S
    · have hadj_par : G.Adj (T.lab v) (T.lab v.dropLast) :=
        (hT.adj v (mem_union_left _ hvS) hv).symm
      have hpar_mem : T.lab v.dropLast ∈ G.neighborFinset (T.lab v) :=
        (SimpleGraph.mem_neighborFinset G _ _).2 hadj_par
      have hmaps : ∀ j ∈ U, T.lab (v ++ [j]) ∈ (G.neighborFinset (T.lab v)).erase (T.lab v.dropLast) := by
        intro j hj
        have hj' : v ++ [j] ∈ T.S ∪ T.P := (mem_filter.1 hj).2
        refine mem_erase.2 ⟨(hT.no_back v j hj').1 hv, (SimpleGraph.mem_neighborFinset G _ _).2 ?_⟩
        simpa using hT.adj (v ++ [j]) hj' (by simp)
      have hinj : Set.InjOn (fun j : Fin (d + 1) => T.lab (v ++ [j])) (U : Set (Fin (d + 1))) := by
        intro j₁ hj₁ j₂ hj₂ heq
        exact hT.kids_inj v j₁ j₂ (mem_filter.1 hj₁).2 (mem_filter.1 hj₂).2 heq
      have hcard := Finset.card_le_card_of_injOn _ hmaps hinj
      have herase : ((G.neighborFinset (T.lab v)).erase (T.lab v.dropLast)).card =
          G.degree (T.lab v) - 1 := by
        rw [Finset.card_erase_of_mem hpar_mem, SimpleGraph.card_neighborFinset_eq_degree]
      have hd_le := hdeg (T.lab v)
      omega
    · have hU : U = ∅ := by
        ext j
        simp only [U, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        intro hj
        have : v ∈ T.S := by simpa using hT.par_mem (v ++ [j]) hj (by simp)
        exact hvS this
      rw [hU]; simp
  lam_lo v hv := (hlam v hv).1
  lam_hi v hv := (hlam v hv).2

/-- `IsBal` over all leaves implies `SCHeat.IsBalanced` over real pins. -/
lemma isCut_isBalanced {pre : Option V} {Kb : ℕ} {T : Cut V d} (hbal : IsBal d pre Kb T) :
    SCHeat.IsBalanced (Kb : ℝ) T.S T.P := by
  intro v hv γ hγ γ' hγ' hpre hpre'
  have h1 : γ.length - v.length ∈ relDepths d pre T v :=
    mem_union_left _ (mem_image.2 ⟨γ, mem_filter.2 ⟨hγ, hpre⟩, rfl⟩)
  have h2 : γ'.length - v.length ∈ relDepths d pre T v :=
    mem_union_left _ (mem_image.2 ⟨γ', mem_filter.2 ⟨hγ', hpre'⟩, rfl⟩)
  exact_mod_cast hbal v hv _ h1 _ h2

/-- Leaf label multiplicity is at most `d + 1` (distinct parents, all neighbours of `z`). -/
lemma isCut_multBound (hdeg : ∀ v, G.degree v ≤ d + 1) {x : V} {pre : Option V} {T : Cut V d}
    (hT : IsCut G d x pre T) : SCHeat.MultBound (d + 1) T.P T.lab := by
  intro z
  set Q := T.P.filter (fun γ => T.lab γ = z)
  have hmaps : ∀ γ ∈ Q, T.lab γ.dropLast ∈ G.neighborFinset z := by
    intro γ hγ
    obtain ⟨hγP, hlab⟩ := mem_filter.1 hγ
    have hne := mem_P_ne_nil hT hγP
    have hadj := hT.adj γ (mem_union_right _ hγP) hne
    rw [hlab] at hadj
    exact (SimpleGraph.mem_neighborFinset G _ _).2 hadj.symm
  have hinj : Set.InjOn (fun γ : List (Fin (d + 1)) => T.lab γ.dropLast)
      (Q : Set (List (Fin (d + 1)))) := by
    intro γ₁ hγ₁ γ₂ hγ₂ heq
    obtain ⟨h1P, h1lab⟩ := mem_filter.1 hγ₁
    obtain ⟨h2P, h2lab⟩ := mem_filter.1 hγ₂
    have hne1 := mem_P_ne_nil hT h1P
    have hne2 := mem_P_ne_nil hT h2P
    have hp1 : γ₁.dropLast ∈ T.S := hT.par_mem γ₁ (mem_union_right _ h1P) hne1
    have hp2 : γ₂.dropLast ∈ T.S := hT.par_mem γ₂ (mem_union_right _ h2P) hne2
    have hpar : γ₁.dropLast = γ₂.dropLast := hT.inj hp1 hp2 heq
    have hs1 : γ₁.dropLast ++ [γ₁.getLast hne1] = γ₁ := List.dropLast_append_getLast hne1
    have hs2 : γ₂.dropLast ++ [γ₂.getLast hne2] = γ₂ := List.dropLast_append_getLast hne2
    have hmem1 : γ₁.dropLast ++ [γ₁.getLast hne1] ∈ T.S ∪ T.P := by
      rw [hs1]; exact mem_union_right _ h1P
    have hmem2 : γ₁.dropLast ++ [γ₂.getLast hne2] ∈ T.S ∪ T.P := by
      rw [hpar, hs2]; exact mem_union_right _ h2P
    have hlast : γ₁.getLast hne1 = γ₂.getLast hne2 := by
      refine hT.kids_inj γ₁.dropLast _ _ hmem1 hmem2 ?_
      rw [hs1, hpar, hs2, h1lab, h2lab]
    rw [← hs1, ← hs2, hpar, hlast]
  have hcard := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [SimpleGraph.card_neighborFinset_eq_degree] at hcard
  exact hcard.trans (hdeg z)

/-! ### 2. Cut routes as distinct simple paths, and the `greenLen` bound -/

lemma route_nil (T : Cut V d) : route d T [] = [T.lab []] := by
  simp [route]

lemma route_concat (T : Cut V d) (γ : List (Fin (d + 1))) (i : Fin (d + 1)) :
    route d T (γ ++ [i]) = route d T γ ++ [T.lab (γ ++ [i])] := by
  simp [route, List.inits_append]

lemma route_getLast? (T : Cut V d) (γ : List (Fin (d + 1))) :
    (route d T γ).getLast? = some (T.lab γ) := by
  induction γ using List.reverseRecOn with
  | nil => simp [route_nil]
  | append_singleton γ' i _ => rw [route_concat]; simp

lemma length_route (T : Cut V d) (γ : List (Fin (d + 1))) :
    (route d T γ).length = γ.length + 1 := by
  simp [route]

lemma mem_route {T : Cut V d} {γ : List (Fin (d + 1))} {v : V} :
    v ∈ route d T γ ↔ ∃ δ, δ <+: γ ∧ T.lab δ = v := by
  simp [route, List.mem_inits]

lemma prefix_mem_S {x : V} {pre : Option V} {T : Cut V d} (hT : IsCut G d x pre T) :
    ∀ (γ : List (Fin (d + 1))), γ ∈ T.S → ∀ δ, δ <+: γ → δ ∈ T.S := by
  intro γ
  induction γ using List.reverseRecOn with
  | nil =>
    intro _ δ hδ
    rw [List.prefix_nil.1 hδ]
    exact hT.root_mem
  | append_singleton γ' i ih =>
    intro hγ δ hδ
    have hγ' : γ' ∈ T.S := by
      simpa using hT.par_mem (γ' ++ [i]) (mem_union_left _ hγ) (by simp)
    rcases List.prefix_concat_iff.1 hδ with h | h
    · rw [h]; exact hγ
    · exact ih hγ' δ h

/-- The route of every word of a cut starts at `x`, is nodup, and is a `G`-chain. -/
lemma route_spec {x : V} {pre : Option V} {T : Cut V d} (hT : IsCut G d x pre T) :
    ∀ γ ∈ T.S ∪ T.P, (route d T γ).head? = some x ∧ (route d T γ).Nodup ∧
      (route d T γ).IsChain G.Adj := by
  intro γ
  induction γ using List.reverseRecOn with
  | nil =>
    intro _
    rw [route_nil, hT.root_lab]
    exact ⟨rfl, List.nodup_singleton _, List.isChain_singleton _⟩
  | append_singleton γ' i ih =>
    intro hγ
    have hγ' : γ' ∈ T.S := by simpa using hT.par_mem (γ' ++ [i]) hγ (by simp)
    obtain ⟨h1, h2, h3⟩ := ih (mem_union_left _ hγ')
    rw [route_concat]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.head?_append, h1]; rfl
    · refine List.nodup_append.2 ⟨h2, List.nodup_singleton _, ?_⟩
      intro a ha b hb
      rw [List.mem_singleton] at hb
      subst hb
      obtain ⟨δ, hδ, rfl⟩ := mem_route.1 ha
      have hδS : δ ∈ T.S := prefix_mem_S hT γ' hγ' δ hδ
      rcases mem_union.1 hγ with hS | hP
      · intro e
        have := hT.inj hδS hS e
        have hl1 := hδ.length_le
        rw [this] at hl1
        simp at hl1
      · exact (hT.bdry_out _ hP δ hδS).symm
    · refine List.isChain_append.2 ⟨h3, List.isChain_singleton _, ?_⟩
      intro a ha b hb
      rw [route_getLast?] at ha
      simp only [Option.mem_def, Option.some.injEq] at ha
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
      subst ha; subst hb
      simpa using hT.adj (γ' ++ [i]) hγ (by simp)

/-- Distinct words in `T.S ∪ T.P` have distinct routes. -/
lemma route_injOn {x : V} {pre : Option V} {T : Cut V d} (hT : IsCut G d x pre T) :
    ∀ {γ₁ γ₂ : List (Fin (d + 1))}, γ₁ ∈ T.S ∪ T.P → γ₂ ∈ T.S ∪ T.P →
      route d T γ₁ = route d T γ₂ → γ₁ = γ₂ := by
  intro γ₁
  induction γ₁ using List.reverseRecOn with
  | nil =>
    intro γ₂ _ _ heq
    have hlen := congrArg List.length heq
    simp only [length_route, List.length_nil] at hlen
    exact (List.eq_nil_of_length_eq_zero (by omega)).symm
  | append_singleton δ₁ a₁ ih =>
    intro γ₂ h₁ h₂ heq
    have hlen := congrArg List.length heq
    simp only [length_route, List.length_append, List.length_singleton] at hlen
    have hne2 : γ₂ ≠ [] := by intro h; rw [h] at hlen; simp at hlen
    set δ₂ := γ₂.dropLast
    set a₂ := γ₂.getLast hne2
    have hsplit2 : δ₂ ++ [a₂] = γ₂ := List.dropLast_append_getLast hne2
    rw [← hsplit2] at h₂ heq
    rw [route_concat, route_concat] at heq
    have ⟨hroute_eq, hlab_eq⟩ := List.append_inj' heq (by simp)
    have hlab_eq' : T.lab (δ₁ ++ [a₁]) = T.lab (δ₂ ++ [a₂]) := by simpa using hlab_eq
    have hδ₁ : δ₁ ∈ T.S := by simpa using hT.par_mem (δ₁ ++ [a₁]) h₁ (by simp)
    have hδ₂ : δ₂ ∈ T.S := by simpa using hT.par_mem (δ₂ ++ [a₂]) h₂ (by simp)
    have hδeq : δ₁ = δ₂ := ih (mem_union_left _ hδ₁) (mem_union_left _ hδ₂) hroute_eq
    rw [← hδeq] at h₂ hlab_eq' hsplit2
    have haeq : a₁ = a₂ := hT.kids_inj δ₁ a₁ a₂ h₁ h₂ hlab_eq'
    rw [← hsplit2, haeq]

/-- Leaves of `T` at depth `k` ending at `y` contribute at most `Walks.greenLen G d k x y`. -/
lemma card_leaves_le_greenLen {x : V} {pre : Option V} {T : Cut V d} (hT : IsCut G d x pre T)
    (k : ℕ) (y : V) :
    ((T.P.filter (fun γ => γ.length = k ∧ T.lab γ = y)).card : ℝ) * ((d : ℝ)⁻¹) ^ k ≤
      Walks.greenLen G d k x y := by
  set Q := T.P.filter (fun γ => γ.length = k ∧ T.lab γ = y)
  set Rset := (univ : Finset (G.Path x y)).filter (fun p => p.1.length = k)
  let toPath : ↥Q → ↥Rset := fun ⟨γ, hγ⟩ =>
    let hγP : γ ∈ T.P := (mem_filter.1 hγ).1
    let hlen : γ.length = k := (mem_filter.1 hγ).2.1
    let hlab : T.lab γ = y := (mem_filter.1 hγ).2.2
    let hspec := route_spec hT γ (mem_union_right _ hγP)
    let hne : route d T γ ≠ [] := fun h => by have := length_route T γ; rw [h] at this; simp at this
    let hh : (route d T γ).head hne = x := by
      have := hspec.1; rw [List.head?_eq_some_head hne] at this; simpa using this
    let hl : (route d T γ).getLast hne = y := by
      have := route_getLast? T γ; rw [List.getLast?_eq_some_getLast hne, hlab] at this; simpa using this
    let w : G.Walk x y := (SimpleGraph.Walk.ofSupport (route d T γ) hne hspec.2.2).copy hh hl
    ⟨⟨w, (SimpleGraph.Walk.isPath_def w).2 (by simp [w, hspec.2.1])⟩,
      mem_filter.2 ⟨mem_univ _, by simp [w, length_route, hlen]⟩⟩
  have hinj : Function.Injective toPath := by
    intro ⟨γ₁, h₁⟩ ⟨γ₂, h₂⟩ heq
    have hsupp : (toPath ⟨γ₁, h₁⟩).1.1.support = (toPath ⟨γ₂, h₂⟩).1.1.support :=
      congrArg (fun p : ↥Rset => p.1.1.support) heq
    have hreq : route d T γ₁ = route d T γ₂ := by
      simpa [toPath] using hsupp
    have hγ1 : γ₁ ∈ T.S ∪ T.P := mem_union_right _ (mem_filter.1 h₁).1
    have hγ2 : γ₂ ∈ T.S ∪ T.P := mem_union_right _ (mem_filter.1 h₂).1
    exact Subtype.ext (route_injOn hT hγ1 hγ2 hreq)
  have hcard : Q.card ≤ Rset.card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective toPath hinj
  have hG : Walks.greenLen G d k x y = (Rset.card : ℝ) * ((d : ℝ)⁻¹) ^ k := by
    unfold Walks.greenLen
    rw [Finset.sum_congr rfl fun p hp => by rw [(mem_filter.1 hp).2], Finset.sum_const,
      nsmul_eq_mul]
  rw [hG]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

end cut_bridges

/-! ### 3. Hard-core measure positivity, `predObs` scaling, and `Gam` bound -/

lemma hcMu_nonneg {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v) (τ : V → Bool) :
    0 ≤ SCProb.hcMu G lam τ := by
  have hw : ∀ σ : V → Bool, 0 ≤ SCProb.hcWeight G lam σ := fun σ => by
    unfold SCProb.hcWeight
    split_ifs
    · exact Finset.prod_nonneg fun z _ => hlam z
    · exact le_rfl
  exact div_nonneg (hw τ) (Finset.sum_nonneg fun σ _ => hw σ)

lemma predObs_scale_two {α Z : Type*} [Fintype α] [DecidableEq α]
    (S P : Finset (List α)) (lab : List α → Z) (lam : List α → ℝ) (τ : Z → Bool)
    (a0 : ℝ) (w : α → ℝ) :
    SCHeat.predObs S P lab lam τ a0 w =
      2 * SCHeat.predObs S P lab lam τ (a0 / 2) (fun k => w k / 2) := by
  unfold SCHeat.predObs
  rw [SCHeat.hcE_linObs, SCHeat.hcE_linObs, mul_add, Finset.mul_sum]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun k _ => by ring

/-- Pointwise bound on `Gam` via `CutMarkovStmt` and the `(H12)` gradient bound. -/
lemma gam_le_two_sum {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} {lamLo : ℝ} (hlamLo : 0 < lamLo) {lam : V → ℝ} (hLamOK : LamOK d lamLo lam)
    {A : Finset V} {Kb C₀ mult : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {F : RowFam V d ι}
    (hRows : RowsOK G d lamLo lam A Kb C₀ mult F) (hm : CutMarkovStmt d)
    (i : ι) (σ : V → Bool) {t : List (Fin (d + 1)) → ℝ} (ht0 : ∀ γ, 0 ≤ t γ)
    (hH12_i : ∀ y : V,
      |SCHeat.predObs (F.T i).S (F.T i).P (F.T i).lab (fun γ => lam ((F.T i).lab γ))
          (Function.update σ y true) (F.a0 i / 2) (fun k => F.w i k / 2) -
        SCHeat.predObs (F.T i).S (F.T i).P (F.T i).lab (fun γ => lam ((F.T i).lab γ))
          (Function.update σ y false) (F.a0 i / 2) (fun k => F.w i k / 2)| ≤
      ∑ γ ∈ (F.T i).P.filter (fun γ => (F.T i).lab γ = y), t γ)
    (y : V) :
    Gam d (SCProb.hcMu G lam) F i y σ ≤
      2 * ∑ γ ∈ (F.T i).P.filter (fun γ => (F.T i).lab γ = y), t γ := by
  have hlam0 : ∀ v, 0 ≤ lam v := fun v => by
    rcases hLamOK v with h0 | ⟨hlo, _⟩
    · linarith
    · linarith
  have hμ0 : ∀ τ, 0 ≤ SCProb.hcMu G lam τ := hcMu_nonneg G hlam0
  unfold Gam flipDiff
  split_ifs with hfeas
  · obtain ⟨ht_pos, hf_pos⟩ := hfeas
    have hden : ∀ τ₀ : V → Bool, 0 < SCProb.hcMu G lam τ₀ →
        0 < ∑ τ, if ∀ z ∈ bdry d (F.T i), τ z = τ₀ z then SCProb.hcMu G lam τ else 0 := by
      intro τ₀ hpos
      refine lt_of_lt_of_le hpos ?_
      have hle := Finset.single_le_sum (s := (univ : Finset (V → Bool)))
        (f := fun τ => if ∀ z ∈ bdry d (F.T i), τ z = τ₀ z then SCProb.hcMu G lam τ else 0)
        (fun τ _ => by split_ifs <;> [exact hμ0 τ; exact le_rfl]) (mem_univ τ₀)
      simpa using hle
    have hlam_int_pos : ∀ γ ∈ (F.T i).S, 0 < lam ((F.T i).lab γ) := fun γ hγ =>
      lt_of_lt_of_le hlamLo (hRows.lam_int i γ hγ).1
    have hMt := hm V G lam hlam0 (F.x i) (F.pre i) (F.T i) (hRows.cut i) hlam_int_pos
      (hRows.pre_vac i) (F.c0 i) (F.a0 i) (F.w i) (hRows.obs_int i)
      (Function.update σ y true) (hden _ ht_pos)
    have hMf := hm V G lam hlam0 (F.x i) (F.pre i) (F.T i) (hRows.cut i) hlam_int_pos
      (hRows.pre_vac i) (F.c0 i) (F.a0 i) (F.w i) (hRows.obs_int i)
      (Function.update σ y false) (hden _ hf_pos)
    rw [hMt, hMf, add_sub_add_left_eq_sub,
      predObs_scale_two _ _ _ _ (Function.update σ y true),
      predObs_scale_two _ _ _ _ (Function.update σ y false),
      ← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left (hH12_i y) (by norm_num)
  · rw [abs_zero]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun γ _ => ht0 γ)

/-! ### 4. Depth comparability and `nbMaxR` bounds -/

lemma nat_le_pow_self {d : ℕ} (hd : 2 ≤ d) (m : ℕ) : (m : ℝ) ≤ (d : ℝ) ^ m := by
  have h1 : m ≤ 2 ^ m := (Nat.lt_two_pow_self).le
  have h2 : 2 ^ m ≤ d ^ m := Nat.pow_le_pow_left hd m
  exact_mod_cast h1.trans h2

/-- Every real leaf depth `k` of a row in `grp R` lies in `[⌈c₁ R⌉₊, ⌊C₁ R⌋₊]` for
`c₁ = 1 / (2 + C₀)`, `C₁ = 2 + C₀`. -/
lemma leaf_depth_mem_Icc {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d) {x : V} {pre : Option V} {T : Cut V d}
    (hT : IsCut G d x pre T) {C₀ n R : ℕ} (hprof : LeafProfile d pre T C₀ n)
    (hR : 1 ≤ R) (hn1 : R ≤ n) (hn2 : n < 2 * R) {γ : List (Fin (d + 1))} (hγ : γ ∈ T.P) :
    γ.length ∈ Icc ⌈((1 : ℝ) / (2 + (C₀ : ℝ))) * (R : ℝ)⌉₊ ⌊(2 + (C₀ : ℝ)) * (R : ℝ)⌋₊ := by
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hd0 : (0 : ℝ) < d := lt_trans zero_lt_one hd1
  have hne : γ ≠ [] := mem_P_ne_nil hT hγ
  have hk1 : 1 ≤ γ.length := List.length_pos_iff.2 hne
  refine mem_Icc.2 ⟨?_, ?_⟩
  · -- lower bound from `levelMass`: `d^{-k} ≤ C₀ d^{k - n} ≤ d^{C₀ + k - n}`
    have hcard_pos : 0 < (T.P.filter (fun δ => δ.length = γ.length)).card :=
      Finset.card_pos.2 ⟨γ, mem_filter.2 ⟨hγ, rfl⟩⟩
    have hcard1 : (1 : ℝ) ≤ ((T.P.filter (fun δ => δ.length = γ.length)).card : ℝ) := by
      exact_mod_cast hcard_pos
    have hmiss0 : 0 ≤ ∑ δ ∈ T.S.filter (fun δ => δ.length + 1 = γ.length),
        (missing d pre T δ : ℝ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hlm : ((d : ℝ)⁻¹) ^ γ.length ≤ levelMass d pre T γ.length := by
      unfold levelMass
      calc ((d : ℝ)⁻¹) ^ γ.length = 1 * ((d : ℝ)⁻¹) ^ γ.length := (one_mul _).symm
        _ ≤ (((T.P.filter (fun δ => δ.length = γ.length)).card : ℝ) +
              ∑ δ ∈ T.S.filter (fun δ => δ.length + 1 = γ.length),
                (missing d pre T δ : ℝ)) * ((d : ℝ)⁻¹) ^ γ.length :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hbound : ((d : ℝ)⁻¹) ^ γ.length ≤ (d : ℝ) ^ C₀ * (d : ℝ) ^ ((γ.length : ℤ) - (n : ℤ)) :=
      hlm.trans ((hprof.2 γ.length).trans
        (mul_le_mul_of_nonneg_right (nat_le_pow_self hd C₀) (zpow_nonneg hd0.le _)))
    have hL : ((d : ℝ)⁻¹) ^ γ.length = (d : ℝ) ^ (-(γ.length : ℤ)) := by
      rw [inv_pow, ← zpow_natCast, zpow_neg]
    have hR' : (d : ℝ) ^ C₀ * (d : ℝ) ^ ((γ.length : ℤ) - (n : ℤ)) =
        (d : ℝ) ^ ((C₀ : ℤ) + ((γ.length : ℤ) - (n : ℤ))) := by
      rw [← zpow_natCast, ← zpow_add₀ hd0.ne']
    rw [hL, hR', zpow_le_zpow_iff_right₀ hd1] at hbound
    have hn_le : n ≤ 2 * γ.length + C₀ := by omega
    have hR_le : R ≤ (2 + C₀) * γ.length := by
      have : C₀ ≤ C₀ * γ.length := Nat.le_mul_of_pos_right C₀ (by omega)
      nlinarith
    refine Nat.ceil_le.2 ?_
    have hpos : (0 : ℝ) < 2 + (C₀ : ℝ) := by positivity
    rw [one_div_mul_eq_div, div_le_iff₀ hpos]
    have : (R : ℝ) ≤ ((2 + C₀ : ℕ) : ℝ) * (γ.length : ℝ) := by exact_mod_cast hR_le
    push_cast at this
    linarith
  · -- upper bound from `DepthLe`
    have hle : γ.length ≤ (2 + C₀) * R := by
      have h1 := hprof.1.1 γ hγ
      have h2 : C₀ ≤ C₀ * R := Nat.le_mul_of_pos_right C₀ (by omega)
      nlinarith
    have hfloor : ⌊(2 + (C₀ : ℝ)) * (R : ℝ)⌋₊ = (2 + C₀) * R := by
      have : (2 + (C₀ : ℝ)) * (R : ℝ) = (((2 + C₀) * R : ℕ) : ℝ) := by push_cast; ring
      rw [this, Nat.floor_natCast]
    rw [hfloor]
    exact hle

lemma nbMat_nonneg {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (j : ℕ) (x y : V) :
    0 ≤ SCTransport.nbMat G d j x y := by
  have h1 := SCTransport.greenLen_le_nbMat hd G hdeg j x y
  have h0 : 0 ≤ Walks.greenLen G d j x y := by
    unfold Walks.greenLen
    exact Finset.sum_nonneg fun _ _ => pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _
  have ha : (0 : ℝ) < ((d : ℝ) + 1) / d := by
    have : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    positivity
  nlinarith

lemma mulVec_nbMat_nonneg {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (j : ℕ) (f : V → ℝ) (x : V) :
    0 ≤ Matrix.mulVec (SCTransport.nbMat G d j) (fun y => |f y|) x := by
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_nonneg fun y _ => mul_nonneg (nbMat_nonneg hd hdeg j x y) (abs_nonneg _)

lemma mem_Icc_self_scale (C₀ R : ℕ) (hR : 1 ≤ R) :
    R ∈ Icc ⌈((1 : ℝ) / (2 + (C₀ : ℝ))) * (R : ℝ)⌉₊ ⌊(2 + (C₀ : ℝ)) * (R : ℝ)⌋₊ := by
  refine mem_Icc.2 ⟨Nat.ceil_le.2 ?_, ?_⟩
  · have hpos : (0 : ℝ) < 2 + (C₀ : ℝ) := by positivity
    rw [one_div_mul_eq_div, div_le_iff₀ hpos]
    have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
    have hC0 : (0 : ℝ) ≤ C₀ := Nat.cast_nonneg C₀
    nlinarith
  · have hfloor : ⌊(2 + (C₀ : ℝ)) * (R : ℝ)⌋₊ = (2 + C₀) * R := by
      have : (2 + (C₀ : ℝ)) * (R : ℝ) = (((2 + C₀) * R : ℕ) : ℝ) := by push_cast; ring
      rw [this, Nat.floor_natCast]
    rw [hfloor]
    nlinarith

lemma mulVec_nbMat_le_nbMaxR {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (f : V → ℝ) (c₁ C₁ : ℝ) (R k : ℕ)
    (hk : k ∈ Icc ⌈c₁ * (R : ℝ)⌉₊ ⌊C₁ * (R : ℝ)⌋₊) (x : V) :
    Matrix.mulVec (SCTransport.nbMat G d k) (fun y => |f y|) x ≤
      nbMaxR G d f c₁ C₁ R x := by
  unfold nbMaxR
  refine le_ciSup (f := fun j : ↥(Icc ⌈c₁ * (R : ℝ)⌉₊ ⌊C₁ * (R : ℝ)⌋₊) =>
    Matrix.mulVec (SCTransport.nbMat G d (j : ℕ)) (fun y => |f y|) x) ?_ ⟨k, hk⟩
  exact (Set.finite_range _).bddAbove

lemma nbMaxR_nonneg {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (f : V → ℝ) (C₀ R : ℕ) (hR : 1 ≤ R)
    (x : V) :
    0 ≤ nbMaxR G d f ((1 : ℝ) / (2 + (C₀ : ℝ))) (2 + (C₀ : ℝ)) R x :=
  (mulVec_nbMat_nonneg hd hdeg R f x).trans
    (mulVec_nbMat_le_nbMaxR f _ _ R R (mem_Icc_self_scale C₀ R hR) x)

/-! ### 5. Double Hölder at a fixed level and geometric summation -/

/-- Double Hölder on one level `P_k` at exponents `2 < b' < b`, `q' = b'/(b'−1)`,
`θ = 1/b' − 1/b`. -/
lemma level_holder {α : Type*} {d : ℕ} (hd : 2 ≤ d) {b b' q' C' M : ℝ}
    (hb'2 : 2 < b') (hb'b : b' < b) (hq' : q' = b' / (b' - 1))
    (hC' : 0 ≤ C') (C₀ k n : ℕ) (Pk : Finset α) (t g : α → ℝ)
    (ht : ∀ γ ∈ Pk, 0 ≤ t γ) (hg : ∀ γ ∈ Pk, 0 ≤ g γ)
    (h12 : ∑ γ ∈ Pk, ((d : ℝ)⁻¹) ^ k * ((d : ℝ) ^ k * t γ) ^ b ≤ C')
    (hcard : (Pk.card : ℝ) * ((d : ℝ)⁻¹) ^ k ≤ (C₀ : ℝ) * (d : ℝ) ^ ((k : ℤ) - (n : ℤ)))
    (hval : ∑ γ ∈ Pk, ((d : ℝ)⁻¹) ^ k * g γ ^ q' ≤ M) :
    ∑ γ ∈ Pk, t γ * g γ ≤
      C' ^ (1 / b) * (C₀ : ℝ) ^ (1 / b' - 1 / b) *
        (d : ℝ) ^ ((1 / b' - 1 / b) * (((k : ℤ) - (n : ℤ)) : ℝ)) * M ^ (1 / q') := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hdk : (0 : ℝ) < (d : ℝ) ^ k := pow_pos hd0 k
  have hdik : (0 : ℝ) < ((d : ℝ)⁻¹) ^ k := pow_pos (inv_pos.2 hd0) k
  have hb'1 : 1 < b' := by linarith
  have hb'0 : 0 < b' := by linarith
  have hb0 : 0 < b := by linarith
  have hq'0 : 0 < q' := by rw [hq']; exact div_pos hb'0 (by linarith)
  have hbq : b'.HolderConjugate q' := by
    rw [hq']; exact Real.HolderConjugate.conjExponent hb'1
  -- First Hölder with `(b', q')`
  let f₁ : α → ℝ := fun γ => (((d : ℝ)⁻¹) ^ k) ^ (1 / b') * ((d : ℝ) ^ k * t γ)
  let f₂ : α → ℝ := fun γ => (((d : ℝ)⁻¹) ^ k) ^ (1 / q') * g γ
  have hf₁ : ∀ γ ∈ Pk, 0 ≤ f₁ γ := fun γ hγ =>
    mul_nonneg (Real.rpow_nonneg hdik.le _) (mul_nonneg hdk.le (ht γ hγ))
  have hf₂ : ∀ γ ∈ Pk, 0 ≤ f₂ γ := fun γ hγ =>
    mul_nonneg (Real.rpow_nonneg hdik.le _) (hg γ hγ)
  have hprod1 : ∀ γ ∈ Pk, t γ * g γ = f₁ γ * f₂ γ := by
    intro γ _
    simp only [f₁, f₂]
    have hpow : (((d : ℝ)⁻¹) ^ k) ^ (1 / b') * (((d : ℝ)⁻¹) ^ k) ^ (1 / q') = ((d : ℝ)⁻¹) ^ k := by
      rw [← Real.rpow_add hdik, one_div, one_div, hbq.inv_add_inv_eq_one, Real.rpow_one]
    have hcancel : ((d : ℝ)⁻¹) ^ k * (d : ℝ) ^ k = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hd0.ne', one_pow]
    calc t γ * g γ = (((d : ℝ)⁻¹) ^ k * (d : ℝ) ^ k) * t γ * g γ := by rw [hcancel, one_mul]
      _ = ((((d : ℝ)⁻¹) ^ k) ^ (1 / b') * (((d : ℝ)⁻¹) ^ k) ^ (1 / q')) *
            ((d : ℝ) ^ k * t γ) * g γ := by rw [hpow]; ring
      _ = _ := by ring
  have hf₁_pow : ∀ γ ∈ Pk, f₁ γ ^ b' = ((d : ℝ)⁻¹) ^ k * ((d : ℝ) ^ k * t γ) ^ b' := by
    intro γ hγ
    simp only [f₁]
    rw [Real.mul_rpow (Real.rpow_nonneg hdik.le _) (mul_nonneg hdk.le (ht γ hγ)),
      ← Real.rpow_mul hdik.le, one_div_mul_cancel hb'0.ne', Real.rpow_one]
  have hf₂_pow : ∀ γ ∈ Pk, f₂ γ ^ q' = ((d : ℝ)⁻¹) ^ k * g γ ^ q' := by
    intro γ hγ
    simp only [f₂]
    rw [Real.mul_rpow (Real.rpow_nonneg hdik.le _) (hg γ hγ),
      ← Real.rpow_mul hdik.le, one_div_mul_cancel hq'0.ne', Real.rpow_one]
  have hH1 : ∑ γ ∈ Pk, t γ * g γ ≤
      (∑ γ ∈ Pk, ((d : ℝ)⁻¹) ^ k * ((d : ℝ) ^ k * t γ) ^ b') ^ (1 / b') *
        (∑ γ ∈ Pk, ((d : ℝ)⁻¹) ^ k * g γ ^ q') ^ (1 / q') := by
    rw [Finset.sum_congr rfl hprod1]
    have h := Real.inner_le_Lp_mul_Lq_of_nonneg Pk hbq hf₁ hf₂
    rwa [Finset.sum_congr rfl hf₁_pow, Finset.sum_congr rfl hf₂_pow] at h
  -- Second Hölder with `r = b / b'`, `r' = b / (b - b')`
  set r : ℝ := b / b' with hr_def
  set r' : ℝ := b / (b - b') with hr'_def
  have hr1 : 1 < r := by rw [hr_def, one_lt_div hb'0]; exact hb'b
  have hr0 : 0 < r := lt_trans zero_lt_one hr1
  have hr'0 : 0 < r' := div_pos hb0 (by linarith)
  have hrr' : r.HolderConjugate r' := by
    rw [Real.holderConjugate_iff]
    refine ⟨hr1, ?_⟩
    rw [hr_def, hr'_def]
    field_simp
    ring
  let g₁ : α → ℝ := fun γ => (((d : ℝ)⁻¹) ^ k) ^ (1 / r) * ((d : ℝ) ^ k * t γ) ^ b'
  let g₂ : α → ℝ := fun _ => (((d : ℝ)⁻¹) ^ k) ^ (1 / r')
  have hg₁ : ∀ γ ∈ Pk, 0 ≤ g₁ γ := fun γ hγ =>
    mul_nonneg (Real.rpow_nonneg hdik.le _) (Real.rpow_nonneg (mul_nonneg hdk.le (ht γ hγ)) _)
  have hg₂ : ∀ γ ∈ Pk, 0 ≤ g₂ γ := fun _ _ => Real.rpow_nonneg hdik.le _
  have hprod2 : ∀ γ ∈ Pk, ((d : ℝ)⁻¹) ^ k * ((d : ℝ) ^ k * t γ) ^ b' = g₁ γ * g₂ γ := by
    intro γ _
    simp only [g₁, g₂]
    have hpow : (((d : ℝ)⁻¹) ^ k) ^ (1 / r) * (((d : ℝ)⁻¹) ^ k) ^ (1 / r') = ((d : ℝ)⁻¹) ^ k := by
      rw [← Real.rpow_add hdik, one_div, one_div, hrr'.inv_add_inv_eq_one, Real.rpow_one]
    calc ((d : ℝ)⁻¹) ^ k * ((d : ℝ) ^ k * t γ) ^ b'
        = ((((d : ℝ)⁻¹) ^ k) ^ (1 / r) * (((d : ℝ)⁻¹) ^ k) ^ (1 / r')) *
            ((d : ℝ) ^ k * t γ) ^ b' := by rw [hpow]
      _ = _ := by ring
  have hg₁_pow : ∀ γ ∈ Pk, g₁ γ ^ r = ((d : ℝ)⁻¹) ^ k * ((d : ℝ) ^ k * t γ) ^ b := by
    intro γ hγ
    simp only [g₁]
    have h0 : 0 ≤ (d : ℝ) ^ k * t γ := mul_nonneg hdk.le (ht γ hγ)
    rw [Real.mul_rpow (Real.rpow_nonneg hdik.le _) (Real.rpow_nonneg h0 _),
      ← Real.rpow_mul hdik.le, one_div_mul_cancel hr0.ne', Real.rpow_one,
      ← Real.rpow_mul h0, hr_def, mul_div_cancel₀ _ hb'0.ne']
  have hg₂_pow : ∀ γ ∈ Pk, g₂ γ ^ r' = ((d : ℝ)⁻¹) ^ k := by
    intro γ _
    simp only [g₂]
    rw [← Real.rpow_mul hdik.le, one_div_mul_cancel hr'0.ne', Real.rpow_one]
  have hH2 : ∑ γ ∈ Pk, ((d : ℝ)⁻¹) ^ k * ((d : ℝ) ^ k * t γ) ^ b' ≤
      C' ^ (1 / r) * ((C₀ : ℝ) * (d : ℝ) ^ ((k : ℤ) - (n : ℤ))) ^ (1 / r') := by
    have h := Real.inner_le_Lp_mul_Lq_of_nonneg Pk hrr' hg₁ hg₂
    rw [← Finset.sum_congr rfl hprod2, Finset.sum_congr rfl hg₁_pow, Finset.sum_congr rfl hg₂_pow,
      Finset.sum_const, nsmul_eq_mul] at h
    have hS10 : 0 ≤ ∑ γ ∈ Pk, ((d : ℝ)⁻¹) ^ k * ((d : ℝ) ^ k * t γ) ^ b :=
      Finset.sum_nonneg fun γ hγ => mul_nonneg hdik.le (Real.rpow_nonneg (mul_nonneg hdk.le (ht γ hγ)) _)
    refine h.trans (mul_le_mul ?_ ?_ (Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg _) hdik.le) _)
      (Real.rpow_nonneg hC' _))
    · exact Real.rpow_le_rpow hS10 h12 (by positivity)
    · exact Real.rpow_le_rpow (mul_nonneg (Nat.cast_nonneg _) hdik.le) hcard (by positivity)
  -- Raise `hH2` to `1 / b'` and simplify exponents
  have hS_b'0 : 0 ≤ ∑ γ ∈ Pk, ((d : ℝ)⁻¹) ^ k * ((d : ℝ) ^ k * t γ) ^ b' :=
    Finset.sum_nonneg fun γ hγ => mul_nonneg hdik.le (Real.rpow_nonneg (mul_nonneg hdk.le (ht γ hγ)) _)
  have hfac1 : (∑ γ ∈ Pk, ((d : ℝ)⁻¹) ^ k * ((d : ℝ) ^ k * t γ) ^ b') ^ (1 / b') ≤
      C' ^ (1 / b) * (C₀ : ℝ) ^ (1 / b' - 1 / b) *
        (d : ℝ) ^ ((1 / b' - 1 / b) * (((k : ℤ) - (n : ℤ)) : ℝ)) := by
    have hpow := Real.rpow_le_rpow hS_b'0 hH2 (by positivity : (0 : ℝ) ≤ 1 / b')
    have hdz0 : 0 ≤ (d : ℝ) ^ ((k : ℤ) - (n : ℤ)) := zpow_nonneg hd0.le _
    have hexp1 : (1 / r) * (1 / b') = 1 / b := by rw [hr_def]; field_simp
    have hexp2 : (1 / r') * (1 / b') = 1 / b' - 1 / b := by rw [hr'_def]; field_simp
    rw [Real.mul_rpow (Real.rpow_nonneg hC' _)
        (Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg _) hdz0) _),
      ← Real.rpow_mul hC', hexp1,
      ← Real.rpow_mul (mul_nonneg (Nat.cast_nonneg _) hdz0), hexp2,
      Real.mul_rpow (Nat.cast_nonneg _) hdz0,
      ← Real.rpow_intCast (d : ℝ) ((k : ℤ) - (n : ℤ)), ← Real.rpow_mul hd0.le] at hpow
    have hcomm : (((k : ℤ) - (n : ℤ) : ℤ) : ℝ) * (1 / b' - 1 / b) =
        (1 / b' - 1 / b) * (((k : ℤ) - (n : ℤ)) : ℝ) := by push_cast; ring
    rw [hcomm, ← mul_assoc] at hpow
    exact hpow
  have hS_q'0 : 0 ≤ ∑ γ ∈ Pk, ((d : ℝ)⁻¹) ^ k * g γ ^ q' :=
    Finset.sum_nonneg fun γ hγ => mul_nonneg hdik.le (Real.rpow_nonneg (hg γ hγ) _)
  have hfac2 : (∑ γ ∈ Pk, ((d : ℝ)⁻¹) ^ k * g γ ^ q') ^ (1 / q') ≤ M ^ (1 / q') :=
    Real.rpow_le_rpow hS_q'0 hval (by positivity)
  exact hH1.trans (mul_le_mul hfac1 hfac2 (Real.rpow_nonneg hS_q'0 _) (by positivity))

/-- Geometric summation over levels `k ≤ n + C₀`. -/
lemma geom_sum_levels {d : ℕ} (hd : 2 ≤ d) {θ : ℝ} (hθ : 0 < θ) (C₀ n : ℕ) :
    ∑ k ∈ range (n + C₀ + 1), (d : ℝ) ^ (θ * (((k : ℤ) - (n : ℤ)) : ℝ)) ≤
      (d : ℝ) ^ (θ * (C₀ : ℝ)) / (1 - (d : ℝ) ^ (-θ)) := by
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hd0 : (0 : ℝ) < d := lt_trans zero_lt_one hd1
  set q : ℝ := (d : ℝ) ^ (-θ) with hq_def
  have hq0 : 0 < q := Real.rpow_pos_of_pos hd0 _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg hd1 (by linarith)
  have h1q : 0 < 1 - q := by linarith
  rw [← Finset.sum_range_reflect (fun k => (d : ℝ) ^ (θ * (((k : ℤ) - (n : ℤ)) : ℝ))) (n + C₀ + 1)]
  have hterm : ∀ j ∈ range (n + C₀ + 1),
      (d : ℝ) ^ (θ * ((((n + C₀ + 1 - 1 - j : ℕ) : ℤ) - (n : ℤ)) : ℝ)) =
        (d : ℝ) ^ (θ * (C₀ : ℝ)) * q ^ j := by
    intro j hj
    have hj' : j ≤ n + C₀ := by
      have := mem_range.1 hj; omega
    have hcast : ((((n + C₀ + 1 - 1 - j : ℕ) : ℤ) - (n : ℤ)) : ℝ) = (C₀ : ℝ) - (j : ℝ) := by
      have hsub : n + C₀ + 1 - 1 - j = n + C₀ - j := by omega
      rw [hsub]
      push_cast
      rw [Nat.cast_sub hj']
      push_cast
      ring
    rw [hcast, mul_sub, Real.rpow_sub hd0, hq_def, ← Real.rpow_natCast, ← Real.rpow_mul hd0.le,
      neg_mul, Real.rpow_neg hd0.le, div_eq_mul_inv]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hgeom : ∑ j ∈ range (n + C₀ + 1), q ^ j ≤ 1 / (1 - q) := by
    rw [geom_sum_eq (ne_of_lt hq1)]
    have hqpow : 0 ≤ q ^ (n + C₀ + 1) := pow_nonneg hq0.le _
    have : (q ^ (n + C₀ + 1) - 1) / (q - 1) = (1 - q ^ (n + C₀ + 1)) / (1 - q) := by
      have hne1 : q - 1 ≠ 0 := by linarith
      have hne2 : 1 - q ≠ 0 := by linarith
      field_simp
      ring
    rw [this, div_le_div_iff_of_pos_right h1q]
    linarith
  calc (d : ℝ) ^ (θ * (C₀ : ℝ)) * ∑ j ∈ range (n + C₀ + 1), q ^ j
      ≤ (d : ℝ) ^ (θ * (C₀ : ℝ)) * (1 / (1 - q)) :=
        mul_le_mul_of_nonneg_left hgeom (Real.rpow_nonneg hd0.le _)
    _ = (d : ℝ) ^ (θ * (C₀ : ℝ)) / (1 - q) := by ring

end CritFPTAS.SCCutsPre.N.p9_norm_aux

namespace CritFPTAS.SCCutsPre.N

open CritFPTAS CritFPTAS.SCCutsPre CritFPTAS.SCCutsPre.N.p9_norm_aux

/-- **[P9-NORM]** (`cuts.md:90-111`): bilinear operator norm `‖Γ_R‖_{2→2} ≤ C R^{-1/2}`. -/
theorem p9_norm_proof {d : ℕ} (hd : 2 ≤ d) (hH12 : HeatH12Stmt.{0} d) (hm : CutMarkovStmt d)
    (h10 : P10Stmt d) : P9NormStmt d := by
  intro lamLo hlamLo K hK C₀ mult Kb hKb
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hd0 : (0 : ℝ) < d := lt_trans zero_lt_one hd1
  -- Extract exponents from (H12)
  obtain ⟨ρ, hρ2, hH12'⟩ := hH12 hlamLo
  set b : ℝ := ρ with hb_def
  set b' : ℝ := (2 + b) / 2 with hb'_def
  have hb'2 : 2 < b' := by rw [hb'_def]; linarith
  have hb'b : b' < b := by rw [hb'_def]; linarith
  have hb'0 : 0 < b' := by linarith
  have hb0 : 0 < b := by linarith
  set q' : ℝ := b' / (b' - 1) with hq'_def
  have hq'0 : 0 < q' := div_pos hb'0 (by linarith)
  have hq'2 : q' < 2 := by
    rw [hq'_def, div_lt_iff₀ (by linarith)]; linarith
  set s : ℝ := 2 / q' with hs_def
  have hs1 : 1 < s := by rw [hs_def, one_lt_div hq'0]; exact hq'2
  set θ : ℝ := 1 / b' - 1 / b with hθ_def
  have hθ0 : 0 < θ := by
    rw [hθ_def, sub_pos]
    exact one_div_lt_one_div_of_lt hb'0 hb'b
  -- Apply (H12) at `b = ρ`, `Kbal = Kb`, `Δ = d + 1`
  obtain ⟨C_H0, C_H, C_H', hCH, hCH', hH12_body⟩ :=
    hH12' b (by linarith) le_rfl (Kb : ℝ) (by exact_mod_cast hKb) (d + 1)
  -- Apply (P10) at `s = 2 / q'`, `c₁ = 1 / (2 + C₀)`, `C₁ = 2 + C₀`, `K`
  set c₁ : ℝ := (1 : ℝ) / (2 + (C₀ : ℝ)) with hc₁_def
  set C₁ : ℝ := 2 + (C₀ : ℝ) with hC₁_def
  have hc₁0 : 0 < c₁ := by positivity
  obtain ⟨C_10, hC10, hP10⟩ := h10 s hs1 c₁ C₁ K hc₁0 hK
  -- Assemble the universal constant `C`
  have hq_lt1 : (d : ℝ) ^ (-θ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hd1 (by linarith)
  have h1q_pos : 0 < 1 - (d : ℝ) ^ (-θ) := by linarith
  set C_geom : ℝ := (d : ℝ) ^ (θ * (C₀ : ℝ)) / (1 - (d : ℝ) ^ (-θ)) with hCgeom_def
  have hCgeom0 : 0 ≤ C_geom := div_nonneg (Real.rpow_nonneg hd0.le _) h1q_pos.le
  set a_d : ℝ := ((d : ℝ) + 1) / d with had_def
  have had0 : 0 ≤ a_d := by positivity
  set C_row : ℝ := 2 * C_H' ^ (1 / b) * (C₀ : ℝ) ^ θ * C_geom * a_d ^ (1 / q') with hCrow_def
  have hCrow0 : 0 ≤ C_row := by positivity
  set C : ℝ := C_row * Real.sqrt ((mult : ℝ) * C_10) with hC_def
  refine ⟨C, by positivity, ?_⟩
  -- Main proof for fixed graph, row family, scale `R`, assignment `σ`, test vectors `u, v`
  intro V _ _ G _ hdeg A lam hLamOK ι _ _ F hRows R hR σ u v
  have hR_pos : (0 : ℝ) < R := by exact_mod_cast hR
  set f : V → ℝ := fun y => |v y| ^ q' with hf_def
  have hf0 : ∀ y, 0 ≤ f y := fun y => Real.rpow_nonneg (abs_nonneg _) _
  -- Step 1: per-row estimate `∑_y Gam i y σ * |v y| ≤ C_row * (nbMaxR f (x_i))^{1/q'}`
  have hrow : ∀ i ∈ grp G d K A F R,
      ∑ y, Gam d (SCProb.hcMu G lam) F i y σ * |v y| ≤
        C_row * (nbMaxR G d f c₁ C₁ R (F.x i)) ^ (1 / q') := by
    intro i hi
    obtain ⟨hn1, hn2, _⟩ := (mem_filter.1 hi).2
    set T := F.T i
    set x := F.x i
    set n := F.n i
    set lamT : List (Fin (d + 1)) → ℝ := fun γ => lam (T.lab γ)
    set t : List (Fin (d + 1)) → ℝ :=
      fun γ => C_H * SCRP.truncRoute (SCHeat.msgW T.S T.P T.lab lamT σ) C_H0 γ
    have ht0 : ∀ γ, 0 ≤ t γ := fun γ =>
      mul_nonneg hCH (SCRP.truncRoute_nonneg (SCHeat.msgW_nonneg _ _ _ _ _) _ _)
    have hpin : SCHeat.PinTree d lamLo T.S T.P lamT :=
      isCut_pinTree hdeg (hRows.cut i) (hRows.lam_int i)
    have hbal : SCHeat.IsBalanced (Kb : ℝ) T.S T.P :=
      isCut_isBalanced (hRows.bal i)
    have hmultB : SCHeat.MultBound (d + 1) T.P T.lab :=
      isCut_multBound hdeg (hRows.cut i)
    have hobs_half : |F.a0 i / 2| + ∑ k, |F.w i k / 2| ≤ 1 := by
      have h2 := hRows.obs_le i
      have e : |F.a0 i / 2| + ∑ k, |F.w i k / 2| = (|F.a0 i| + ∑ k, |F.w i k|) / 2 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), add_div, Finset.sum_div]
        congr 1
        refine Finset.sum_congr rfl fun k _ => by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [e]; linarith
    obtain ⟨hH12_grad, hH12_lev⟩ :=
      hH12_body (Fin (d + 1)) V T.S T.P T.lab lamT hpin hbal hmultB
        (F.a0 i / 2) (fun k => F.w i k / 2) hobs_half σ
    have hgam_le : ∀ y, Gam d (SCProb.hcMu G lam) F i y σ ≤
        2 * ∑ γ ∈ T.P.filter (fun γ => T.lab γ = y), t γ :=
      gam_le_two_sum hlamLo hLamOK hRows hm i σ ht0 hH12_grad
    -- Rewrite the `y`-sum as a sum over `γ ∈ T.P`, then split by depth `k ≤ n + C₀`
    have hsum_P : ∑ y, Gam d (SCProb.hcMu G lam) F i y σ * |v y| ≤
        2 * ∑ k ∈ range (n + C₀ + 1),
          ∑ γ ∈ T.P.filter (fun γ => γ.length = k), t γ * |v (T.lab γ)| := by
      calc ∑ y, Gam d (SCProb.hcMu G lam) F i y σ * |v y|
          ≤ ∑ y, (2 * ∑ γ ∈ T.P.filter (fun γ => T.lab γ = y), t γ) * |v y| :=
            Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hgam_le y) (abs_nonneg _)
        _ = 2 * ∑ y, ∑ γ ∈ T.P.filter (fun γ => T.lab γ = y), t γ * |v (T.lab γ)| := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [mul_assoc, Finset.sum_mul]
            congr 1
            refine Finset.sum_congr rfl fun γ hγ => by rw [(mem_filter.1 hγ).2]
        _ = 2 * ∑ γ ∈ T.P, t γ * |v (T.lab γ)| := by
            congr 1
            exact Finset.sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _
        _ = 2 * ∑ k ∈ range (n + C₀ + 1),
              ∑ γ ∈ T.P.filter (fun γ => γ.length = k), t γ * |v (T.lab γ)| := by
            congr 1
            refine (Finset.sum_fiberwise_of_maps_to ?_ _).symm
            intro γ hγ
            exact mem_range.2 (Nat.lt_succ_of_le ((hRows.prof i).1.1 γ hγ))
    -- Bound each depth `k` using `level_holder`
    set M := nbMaxR G d f c₁ C₁ R x with hM_def
    have hM0 : 0 ≤ M := nbMaxR_nonneg hd hdeg f C₀ R hR x
    have hlev : ∀ k ∈ range (n + C₀ + 1),
        ∑ γ ∈ T.P.filter (fun γ => γ.length = k), t γ * |v (T.lab γ)| ≤
          C_H' ^ (1 / b) * (C₀ : ℝ) ^ θ * (d : ℝ) ^ (θ * (((k : ℤ) - (n : ℤ)) : ℝ)) *
            (a_d * M) ^ (1 / q') := by
      intro k _
      set Pk := T.P.filter (fun γ => γ.length = k)
      rcases Pk.eq_empty_or_nonempty with hPe | ⟨γ₀, hγ₀⟩
      · rw [hPe, Finset.sum_empty]; positivity
      have hγ₀P : γ₀ ∈ T.P := (mem_filter.1 hγ₀).1
      have hk_eq : γ₀.length = k := (mem_filter.1 hγ₀).2
      have hk_Icc : k ∈ Icc ⌈c₁ * (R : ℝ)⌉₊ ⌊C₁ * (R : ℝ)⌋₊ := by
        rw [← hk_eq]
        exact leaf_depth_mem_Icc hd (hRows.cut i) (hRows.prof i) hR hn1 hn2 hγ₀P
      have hcard_k : (Pk.card : ℝ) * ((d : ℝ)⁻¹) ^ k ≤
          (C₀ : ℝ) * (d : ℝ) ^ ((k : ℤ) - (n : ℤ)) := by
        have hmiss0 : 0 ≤ ∑ δ ∈ T.S.filter (fun δ => δ.length + 1 = k),
            (missing d (F.pre i) T δ : ℝ) :=
          Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
        have h1 : (Pk.card : ℝ) * ((d : ℝ)⁻¹) ^ k ≤ levelMass d (F.pre i) T k := by
          unfold levelMass
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        exact h1.trans ((hRows.prof i).2 k)
      have hval_k : ∑ γ ∈ Pk, ((d : ℝ)⁻¹) ^ k * |v (T.lab γ)| ^ q' ≤ a_d * M := by
        have hfib : ∑ γ ∈ Pk, ((d : ℝ)⁻¹) ^ k * |v (T.lab γ)| ^ q' =
            ∑ y, (∑ γ ∈ Pk.filter (fun γ => T.lab γ = y), ((d : ℝ)⁻¹) ^ k) * |v y| ^ q' := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := T.lab) (t := (univ : Finset V))
            (fun _ _ => mem_univ _) (fun γ => ((d : ℝ)⁻¹) ^ k * |v (T.lab γ)| ^ q')]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun γ hγ => by rw [(mem_filter.1 hγ).2]
        rw [hfib]
        have hstep : ∀ y, (∑ γ ∈ Pk.filter (fun γ => T.lab γ = y), ((d : ℝ)⁻¹) ^ k) * |v y| ^ q' ≤
            a_d * (SCTransport.nbMat G d k x y * |f y|) := by
          intro y
          have heq_filt : Pk.filter (fun γ => T.lab γ = y) =
              T.P.filter (fun γ => γ.length = k ∧ T.lab γ = y) := by
            ext γ; simp [Pk, and_assoc]
          rw [heq_filt, Finset.sum_const, nsmul_eq_mul]
          have h1 := card_leaves_le_greenLen (hRows.cut i) k y
          have h2 := SCTransport.greenLen_le_nbMat hd G hdeg k x y
          have h3 : ((T.P.filter (fun γ => γ.length = k ∧ T.lab γ = y)).card : ℝ) *
              ((d : ℝ)⁻¹) ^ k ≤ a_d * SCTransport.nbMat G d k x y := h1.trans h2
          calc ((T.P.filter (fun γ => γ.length = k ∧ T.lab γ = y)).card : ℝ) *
                ((d : ℝ)⁻¹) ^ k * |v y| ^ q'
              ≤ (a_d * SCTransport.nbMat G d k x y) * |v y| ^ q' :=
                mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg (abs_nonneg _) _)
            _ = a_d * (SCTransport.nbMat G d k x y * |f y|) := by
                rw [hf_def, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]; ring
        calc ∑ y, (∑ γ ∈ Pk.filter (fun γ => T.lab γ = y), ((d : ℝ)⁻¹) ^ k) * |v y| ^ q'
            ≤ ∑ y, a_d * (SCTransport.nbMat G d k x y * |f y|) :=
              Finset.sum_le_sum fun y _ => hstep y
          _ = a_d * Matrix.mulVec (SCTransport.nbMat G d k) (fun y => |f y|) x := by
              rw [← Finset.mul_sum]; rfl
          _ ≤ a_d * M :=
              mul_le_mul_of_nonneg_left (mulVec_nbMat_le_nbMaxR f c₁ C₁ R k hk_Icc x) had0
      exact level_holder hd hb'2 hb'b hq'_def hCH' C₀ k n Pk t
        (fun γ => |v (T.lab γ)|) (fun γ _ => ht0 γ) (fun _ _ => abs_nonneg _)
        (hH12_lev k) hcard_k hval_k
    -- Sum geometrically over `k`
    calc ∑ y, Gam d (SCProb.hcMu G lam) F i y σ * |v y|
        ≤ 2 * ∑ k ∈ range (n + C₀ + 1),
            ∑ γ ∈ T.P.filter (fun γ => γ.length = k), t γ * |v (T.lab γ)| := hsum_P
      _ ≤ 2 * ∑ k ∈ range (n + C₀ + 1),
            C_H' ^ (1 / b) * (C₀ : ℝ) ^ θ * (d : ℝ) ^ (θ * (((k : ℤ) - (n : ℤ)) : ℝ)) *
              (a_d * M) ^ (1 / q') :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hlev) (by norm_num)
      _ = 2 * C_H' ^ (1 / b) * (C₀ : ℝ) ^ θ *
            (∑ k ∈ range (n + C₀ + 1), (d : ℝ) ^ (θ * (((k : ℤ) - (n : ℤ)) : ℝ))) *
            (a_d * M) ^ (1 / q') := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ ≤ 2 * C_H' ^ (1 / b) * (C₀ : ℝ) ^ θ * C_geom * (a_d * M) ^ (1 / q') := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (mul_nonneg had0 hM0) _)
          exact mul_le_mul_of_nonneg_left (geom_sum_levels hd hθ0 C₀ n) (by positivity)
      _ = C_row * M ^ (1 / q') := by
          rw [Real.mul_rpow had0 hM0, hCrow_def]; ring
  -- Step 2: Bilinear Cauchy–Schwarz, bounded multiplicity, and (P10)
  set Gset := grp G d K A F R with hGset_def
  set Aret := A.filter (fun x => x ∉ SCTransport.Hset G d K (1 / (R : ℝ)) A) with hAret_def
  have hL1 : ∑ i ∈ Gset, ∑ y, |u i| * Gam d (SCProb.hcMu G lam) F i y σ * |v y| ≤
      C_row * ∑ i ∈ Gset, |u i| * (nbMaxR G d f c₁ C₁ R (F.x i)) ^ (1 / q') := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have e : ∑ y, |u i| * Gam d (SCProb.hcMu G lam) F i y σ * |v y| =
        |u i| * ∑ y, Gam d (SCProb.hcMu G lam) F i y σ * |v y| := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [e]
    calc |u i| * ∑ y, Gam d (SCProb.hcMu G lam) F i y σ * |v y|
        ≤ |u i| * (C_row * (nbMaxR G d f c₁ C₁ R (F.x i)) ^ (1 / q')) :=
          mul_le_mul_of_nonneg_left (hrow i hi) (abs_nonneg _)
      _ = C_row * (|u i| * (nbMaxR G d f c₁ C₁ R (F.x i)) ^ (1 / q')) := by ring
  have hCS : (∑ i ∈ Gset, |u i| * (nbMaxR G d f c₁ C₁ R (F.x i)) ^ (1 / q')) ^ 2 ≤
      (∑ i ∈ Gset, u i ^ 2) * ∑ i ∈ Gset, (nbMaxR G d f c₁ C₁ R (F.x i)) ^ s := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Gset (fun i => |u i|)
      (fun i => (nbMaxR G d f c₁ C₁ R (F.x i)) ^ (1 / q'))
    have h1 : ∑ i ∈ Gset, |u i| ^ 2 = ∑ i ∈ Gset, u i ^ 2 :=
      Finset.sum_congr rfl fun i _ => sq_abs (u i)
    have h2 : ∑ i ∈ Gset, ((nbMaxR G d f c₁ C₁ R (F.x i)) ^ (1 / q')) ^ 2 =
        ∑ i ∈ Gset, (nbMaxR G d f c₁ C₁ R (F.x i)) ^ s := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hM0 := nbMaxR_nonneg hd hdeg f C₀ R hR (F.x i)
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hM0, hs_def]
      congr 1; push_cast; ring
    rwa [h1, h2] at h
  have hmult_step : ∑ i ∈ Gset, (nbMaxR G d f c₁ C₁ R (F.x i)) ^ s ≤
      (mult : ℝ) * ∑ x ∈ Aret, (nbMaxR G d f c₁ C₁ R x) ^ s := by
    have hmaps : ∀ i ∈ Gset, F.x i ∈ Aret := fun i hi =>
      mem_filter.2 ⟨hRows.root_mem i, (mem_filter.1 hi).2.2.2⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have e : ∑ i ∈ Gset.filter (fun i => F.x i = x), (nbMaxR G d f c₁ C₁ R (F.x i)) ^ s =
        ((Gset.filter (fun i => F.x i = x)).card : ℝ) * (nbMaxR G d f c₁ C₁ R x) ^ s := by
      rw [Finset.sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2], Finset.sum_const,
        nsmul_eq_mul]
    rw [e]
    have hM0 := nbMaxR_nonneg hd hdeg f C₀ R hR x
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hM0 _)
    have hsub : Gset.filter (fun i => F.x i = x) ⊆ univ.filter (fun i => F.x i = x) :=
      fun i hi => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hi).2⟩
    exact_mod_cast (card_le_card hsub).trans (hRows.mult_le x)
  have hP10_step : ∑ x ∈ Aret, (nbMaxR G d f c₁ C₁ R x) ^ s ≤
      C_10 / (R : ℝ) * ∑ y, v y ^ 2 := by
    have h := hP10 V G hdeg A R hR f
    have hv : ∑ y, |f y| ^ s = ∑ y, v y ^ 2 := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hf_def, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        ← Real.rpow_mul (abs_nonneg _), hs_def, mul_div_cancel₀ _ hq'0.ne',
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
    rwa [hv] at h
  have hU0 : 0 ≤ ∑ i ∈ Gset, u i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hV0 : 0 ≤ ∑ y, v y ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsq : (∑ i ∈ Gset, |u i| * (nbMaxR G d f c₁ C₁ R (F.x i)) ^ (1 / q')) ^ 2 ≤
      ((Real.sqrt ((mult : ℝ) * C_10) / Real.sqrt (R : ℝ)) *
        Real.sqrt (∑ i ∈ Gset, u i ^ 2) * Real.sqrt (∑ y, v y ^ 2)) ^ 2 := by
    have hrhs : ((Real.sqrt ((mult : ℝ) * C_10) / Real.sqrt (R : ℝ)) *
        Real.sqrt (∑ i ∈ Gset, u i ^ 2) * Real.sqrt (∑ y, v y ^ 2)) ^ 2 =
        (∑ i ∈ Gset, u i ^ 2) * ((mult : ℝ) * (C_10 / (R : ℝ) * ∑ y, v y ^ 2)) := by
      rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hR_pos.le,
        Real.sq_sqrt hU0, Real.sq_sqrt hV0]
      ring
    rw [hrhs]
    refine hCS.trans (mul_le_mul_of_nonneg_left ?_ hU0)
    exact hmult_step.trans (mul_le_mul_of_nonneg_left hP10_step (Nat.cast_nonneg _))
  have hsum_nonneg : 0 ≤ ∑ i ∈ Gset, |u i| * (nbMaxR G d f c₁ C₁ R (F.x i)) ^ (1 / q') :=
    Finset.sum_nonneg fun i _ =>
      mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (nbMaxR_nonneg hd hdeg f C₀ R hR (F.x i)) _)
  have hsqrt_le : ∑ i ∈ Gset, |u i| * (nbMaxR G d f c₁ C₁ R (F.x i)) ^ (1 / q') ≤
      Real.sqrt ((mult : ℝ) * C_10) / Real.sqrt (R : ℝ) *
        Real.sqrt (∑ i ∈ Gset, u i ^ 2) * Real.sqrt (∑ y, v y ^ 2) := by
    have h := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq hsum_nonneg, Real.sqrt_sq (by positivity)] at h
  calc ∑ i ∈ Gset, ∑ y, |u i| * Gam d (SCProb.hcMu G lam) F i y σ * |v y|
      ≤ C_row * ∑ i ∈ Gset, |u i| * (nbMaxR G d f c₁ C₁ R (F.x i)) ^ (1 / q') := hL1
    _ ≤ C_row * (Real.sqrt ((mult : ℝ) * C_10) / Real.sqrt (R : ℝ) *
          Real.sqrt (∑ i ∈ Gset, u i ^ 2) * Real.sqrt (∑ y, v y ^ 2)) :=
        mul_le_mul_of_nonneg_left hsqrt_le hCrow0
    _ = C / Real.sqrt (R : ℝ) * Real.sqrt (∑ i ∈ Gset, u i ^ 2) *
          Real.sqrt (∑ y, v y ^ 2) := by
        rw [hC_def]; ring

end CritFPTAS.SCCutsPre.N

#print axioms CritFPTAS.SCCutsPre.N.p9_norm_proof
