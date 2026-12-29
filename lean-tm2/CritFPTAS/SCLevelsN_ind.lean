import CritFPTAS.SCLevelsStmts
import CritFPTAS.SCCutsPreLemmas
import CritFPTAS.SCTransportFinal
import CritFPTAS.WalksLostB
import CriticalCounting.HardCore.Geometry.Paths

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset Real

namespace CritFPTAS.SCLevels.N

open CritFPTAS.SCLevels
open CritFPTAS.SCCutsPre (Cut)

private def indQ {V : Type} [DecidableEq V] {d : ℕ} (T : Cut V d) (z : V) : ℝ :=
  ∑ b ∈ T.P.filter (fun b => T.lab b = z), ((d : ℝ)⁻¹) ^ b.length

private lemma indQ_nonneg {V : Type} [DecidableEq V] {d : ℕ} (T : Cut V d) (z : V) : 0 ≤ indQ T z := by
  unfold indQ
  positivity

private lemma indQ_sum {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (T : Cut V d) :
    ∑ z, indQ T z = ∑ b ∈ T.P, ((d : ℝ)⁻¹) ^ b.length := by
  unfold indQ
  rw [← Finset.sum_fiberwise_of_maps_to (g := T.lab) (t := (univ : Finset V))
    (fun _ _ => mem_univ _)]

private lemma ind_mem_S_of_prefix_ne {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {x : V} {pre : Option V}
    {T : Cut V d} (hT : SCCutsPre.IsCut G d x pre T)
    {γ δ : List (Fin (d + 1))} (hγ : γ ∈ T.S ∪ T.P) (hδ : δ <+: γ) (hne : δ ≠ γ) :
    δ ∈ T.S := by
  have hγne : γ ≠ [] := by
    intro h
    subst h
    exact hne (List.prefix_nil.1 hδ)
  have hsplit : γ = γ.dropLast ++ [γ.getLast hγne] :=
    (List.dropLast_append_getLast hγne).symm
  have hδ' : δ <+: γ.dropLast := by
    rw [hsplit] at hδ
    rcases List.prefix_concat_iff.1 hδ with h | h
    · exact absurd (h.trans hsplit.symm) hne
    · exact h
  exact SCCutsPre.prefix_mem_S hT γ.dropLast (hT.par_mem γ hγ hγne) δ hδ'

private lemma ind_card_label_le {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hdeg : ∀ v, G.degree v ≤ d + 1) {x : V} {pre : Option V} {T : Cut V d}
    (hT : SCCutsPre.IsCut G d x pre T) (z : V) :
    (T.P.filter (fun b => T.lab b = z)).card ≤ d + 1 := by
  classical
  by_cases h0 : [] ∈ T.P.filter (fun b => T.lab b = z)
  · have hsub : T.P.filter (fun b => T.lab b = z) ⊆ {[]} := by
      intro b hb
      by_cases hbeq : b = []
      · simpa [hbeq]
      · have hbP := (Finset.mem_filter.1 hb).1
        have hnilS : [] ∈ T.S := ind_mem_S_of_prefix_ne hT (Finset.mem_union_right _ hbP)
          List.nil_prefix (Ne.symm hbeq)
        exact False.elim ((Finset.disjoint_left.1 hT.disj hnilS) (Finset.mem_filter.1 h0).1)
    calc
      (T.P.filter (fun b => T.lab b = z)).card ≤ ({[]} : Finset (List (Fin (d + 1)))).card :=
        Finset.card_le_card hsub
      _ ≤ d + 1 := by simp
  · have hnil : ∀ b ∈ T.P.filter (fun b => T.lab b = z), b ≠ [] := by
      intro b hb h
      exact h0 (h ▸ hb)
    let φ : List (Fin (d + 1)) → V := fun b => T.lab b.dropLast
    have hmap : ∀ b ∈ T.P.filter (fun b => T.lab b = z), φ b ∈ G.neighborFinset z := by
      intro b hb
      obtain ⟨hbP, hbz⟩ := Finset.mem_filter.1 hb
      have hadj := hT.adj b (Finset.mem_union_right _ hbP) (hnil b hb)
      rw [hbz] at hadj
      exact (G.mem_neighborFinset _ _).2 hadj.symm
    have hinj : Set.InjOn φ (T.P.filter (fun b => T.lab b = z) : Set _) := by
      intro b hb b' hb' heq
      obtain ⟨hbP, hbz⟩ := Finset.mem_filter.1 hb
      obtain ⟨hb'P, hb'z⟩ := Finset.mem_filter.1 hb'
      have hbne := hnil b hb
      have hb'ne := hnil b' hb'
      have hbS := hT.par_mem b (Finset.mem_union_right _ hbP) hbne
      have hb'S := hT.par_mem b' (Finset.mem_union_right _ hb'P) hb'ne
      have hdrop : b.dropLast = b'.dropLast := hT.inj hbS hb'S heq
      have hbs : b = b.dropLast ++ [b.getLast hbne] := (List.dropLast_append_getLast hbne).symm
      have hb's : b' = b'.dropLast ++ [b'.getLast hb'ne] :=
        (List.dropLast_append_getLast hb'ne).symm
      have hlabel : T.lab (b.dropLast ++ [b.getLast hbne]) =
          T.lab (b.dropLast ++ [b'.getLast hb'ne]) := by
        calc
          T.lab (b.dropLast ++ [b.getLast hbne]) = T.lab b := by rw [← hbs]
          _ = z := hbz
          _ = T.lab b' := hb'z.symm
          _ = T.lab (b'.dropLast ++ [b'.getLast hb'ne]) := by rw [← hb's]
          _ = T.lab (b.dropLast ++ [b'.getLast hb'ne]) := by rw [hdrop]
      have hi : b.getLast hbne = b'.getLast hb'ne := by
        apply hT.kids_inj b.dropLast
        · rw [← hbs]
          exact Finset.mem_union_right _ hbP
        · rw [hdrop, ← hb's]
          exact Finset.mem_union_right _ hb'P
        · exact hlabel
      rw [hbs, hb's, hdrop, hi]
    calc
      (T.P.filter (fun b => T.lab b = z)).card ≤ (G.neighborFinset z).card :=
        Finset.card_le_card_of_injOn φ hmap hinj
      _ = G.degree z := SimpleGraph.card_neighborFinset_eq_degree G z
      _ ≤ d + 1 := hdeg z

private lemma ind_card_label_le_of_pin {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hdeg : ∀ v, G.degree v ≤ d + 1) {x a : V} {T : Cut V d}
    (hT : IsCutOrPin G d x a T) (z : V) :
    (T.P.filter (fun b => T.lab b = z)).card ≤ d + 1 := by
  rcases hT with hT | ⟨hS, hP, hlab⟩
  · exact ind_card_label_le hdeg hT z
  · calc
      (T.P.filter (fun b => T.lab b = z)).card ≤ T.P.card := Finset.card_filter_le _ _
      _ = 1 := by rw [hP]; simp
      _ ≤ d + 1 := by omega

private lemma indQ_sq_sum_le {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (T : Cut V d) (E : ℝ) (hE0 : 0 ≤ E) (hE : ∀ b ∈ T.P, ((d : ℝ)⁻¹) ^ b.length ≤ E)
    (hcard : ∀ z, (T.P.filter (fun b => T.lab b = z)).card ≤ d + 1) :
    ∑ z, (indQ T z) ^ 2 ≤ ((d : ℝ) + 1) * E * ∑ b ∈ T.P, ((d : ℝ)⁻¹) ^ b.length := by
  have hz : ∀ z, (indQ T z) ^ 2 ≤ ((d : ℝ) + 1) * E * indQ T z := by
    intro z
    rw [pow_two, indQ, Finset.sum_mul]
    calc
      (∑ b ∈ T.P.filter (fun b => T.lab b = z), ((d : ℝ)⁻¹) ^ b.length *
          (∑ b' ∈ T.P.filter (fun b' => T.lab b' = z), ((d : ℝ)⁻¹) ^ b'.length)) ≤
          ∑ _b ∈ T.P.filter (fun b => T.lab b = z), E *
            ∑ b' ∈ T.P.filter (fun b' => T.lab b' = z), ((d : ℝ)⁻¹) ^ b'.length := by
        apply Finset.sum_le_sum
        intro b hb
        exact mul_le_mul_of_nonneg_right (hE b (Finset.mem_filter.1 hb).1) (indQ_nonneg T z)
      _ = ((T.P.filter (fun b => T.lab b = z)).card : ℝ) * (E * indQ T z) := by
        simp [indQ, nsmul_eq_mul]
      _ ≤ ((d : ℝ) + 1) * (E * indQ T z) := by
        have hc : ((T.P.filter (fun b => T.lab b = z)).card : ℝ) ≤ (d : ℝ) + 1 := by
          exact_mod_cast hcard z
        have h0 : 0 ≤ E * indQ T z := mul_nonneg hE0 (indQ_nonneg T z)
        exact mul_le_mul_of_nonneg_right hc h0
      _ = ((d : ℝ) + 1) * E * indQ T z := by ring
  calc
    ∑ z, (indQ T z) ^ 2 ≤ ∑ z, ((d : ℝ) + 1) * E * indQ T z :=
      Finset.sum_le_sum fun z _ => hz z
    _ = ((d : ℝ) + 1) * E * ∑ b ∈ T.P, ((d : ℝ)⁻¹) ^ b.length := by
      rw [← Finset.mul_sum, indQ_sum]

private lemma ind_route_injOn {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {x : V} {pre : Option V}
    {T : Cut V d} (hT : SCCutsPre.IsCut G d x pre T) :
    Set.InjOn (SCCutsPre.route d T) ((T.S ∪ T.P : Finset _) : Set _) := by
  intro γ₁ hγ₁ γ₂ hγ₂ heq
  induction γ₁ using List.reverseRecOn generalizing γ₂ with
  | nil =>
    have h := congrArg List.length heq
    simp [SCCutsPre.length_route] at h
    exact h.symm
  | append_singleton δ₁ i₁ ih =>
    have hγ₂ne : γ₂ ≠ [] := by
      intro h
      subst h
      have h := congrArg List.length heq
      simp [SCCutsPre.length_route] at h
    rw [← List.dropLast_append_getLast hγ₂ne] at hγ₂ heq ⊢
    set δ₂ := γ₂.dropLast
    set i₂ := γ₂.getLast hγ₂ne
    have hlen : (SCCutsPre.route d T δ₁).length = (SCCutsPre.route d T δ₂).length := by
      have h := congrArg List.length heq
      simp [SCCutsPre.length_route] at h
      simp [SCCutsPre.length_route, h]
    rw [SCCutsPre.route_concat, SCCutsPre.route_concat] at heq
    obtain ⟨hroute, hlab⟩ := List.append_inj heq hlen
    have hδ₁ : δ₁ ∈ T.S := SCCutsPre.dropLast_mem_S hT hγ₁
    have hδ₂ : δ₂ ∈ T.S := SCCutsPre.dropLast_mem_S hT hγ₂
    have hδ : δ₁ = δ₂ :=
      ih (Finset.mem_union_left _ hδ₁) (Finset.mem_union_left _ hδ₂) hroute
    rw [← hδ] at hγ₂ hlab ⊢
    have hlab' : T.lab (δ₁ ++ [i₁]) = T.lab (δ₁ ++ [i₂]) := by simpa using hlab
    have hi : i₁ = i₂ := hT.kids_inj δ₁ i₁ i₂ hγ₁ hγ₂ hlab'
    rw [hi]

private lemma ind_prefix_of_route_prefix {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {x : V} {pre : Option V}
    {T : Cut V d} (hT : SCCutsPre.IsCut G d x pre T)
    {b b' : List (Fin (d + 1))} (hb : b ∈ T.S ∪ T.P) (hb' : b' ∈ T.S ∪ T.P)
    (h : SCCutsPre.route d T b' <+: SCCutsPre.route d T b) : b' <+: b := by
  induction b using List.reverseRecOn generalizing b' with
  | nil =>
    have hl : b'.length + 1 ≤ 0 + 1 := by
      simpa [SCCutsPre.length_route] using h.length_le
    have hb'nil : b' = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [hb'nil]
  | append_singleton γ i ih =>
    rw [SCCutsPre.route_concat] at h
    rcases List.prefix_concat_iff.1 h with heq | hpre
    · have hbγ : γ ∈ T.S := SCCutsPre.dropLast_mem_S hT hb
      have heq' : b' = γ ++ [i] := by
        apply ind_route_injOn hT hb' hb
        simpa [SCCutsPre.route_concat] using heq
      simp [heq']
    · have hbγ : γ ∈ T.S := SCCutsPre.dropLast_mem_S hT hb
      exact (ih (Finset.mem_union_left _ hbγ) hb' hpre).trans (List.prefix_append γ [i])

/-- Kraft's inequality for the realized frontier routes; `Paths.lean:440`. -/
private lemma ind_leaf_sum_le {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d)
    (hdeg : ∀ v, G.degree v ≤ d + 1) {x : V} {pre : Option V} {T : Cut V d}
    (hT : SCCutsPre.IsCut G d x pre T) :
    ∑ b ∈ T.P, ((d : ℝ)⁻¹) ^ b.length ≤ ((d : ℝ) + 1) / d := by
  classical
  let F := T.P.image (fun b => (SCCutsPre.route d T b).reverse)
  have hinj : Set.InjOn (fun b => (SCCutsPre.route d T b).reverse) (T.P : Set _) := by
    intro b₁ hb₁ b₂ hb₂ heq
    apply ind_route_injOn hT (Finset.mem_union_right _ hb₁) (Finset.mem_union_right _ hb₂)
    exact List.reverse_injective heq
  have hF : ∀ l ∈ F, l ∈ CriticalCounting.HardCore.Geometry.SP G ∧ l.getLast? = some x := by
    intro l hl
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hl
    have hp := SCCutsPre.route_mem_pfrom hT b (Finset.mem_union_right _ hb)
    obtain ⟨hhead, hnd, hchain⟩ := Walks.mem_pfrom.1 hp
    have hne : (SCCutsPre.route d T b).reverse ≠ [] := by
      simp only [ne_eq, List.reverse_eq_nil_iff]
      intro h
      have := SCCutsPre.length_route T b
      rw [h] at this
      simp at this
    refine ⟨CriticalCounting.HardCore.Geometry.mem_SP.2 ⟨hne, List.nodup_reverse.2 hnd, ?_⟩, ?_⟩
    · rw [List.isChain_reverse]
      exact hchain.imp fun _ _ h => h.symm
    · simpa using hhead
  have hpf : ∀ l ∈ F, ∀ l' ∈ F, l <:+ l' → l = l' := by
    intro l hl l' hl' hs
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hl
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hl'
    have hpre : SCCutsPre.route d T b <+: SCCutsPre.route d T b' := List.reverse_suffix.1 hs
    have hpre' : b <+: b' :=
      ind_prefix_of_route_prefix hT (Finset.mem_union_right _ hb') (Finset.mem_union_right _ hb) hpre
    have hprefFree : b = b' := by
      by_contra hne
      have hbS : b ∈ T.S := ind_mem_S_of_prefix_ne hT (Finset.mem_union_right _ hb') hpre' hne
      exact Finset.disjoint_left.1 hT.disj hbS hb
    rw [hprefFree]
  have hk := CriticalCounting.HardCore.Geometry.sum_wt_le_of_prefixFree hd hdeg x F hF hpf
  calc
    ∑ b ∈ T.P, ((d : ℝ)⁻¹) ^ b.length =
        ∑ l ∈ F, CriticalCounting.HardCore.Geometry.wt d l := by
      dsimp [F]
      rw [Finset.sum_image (fun b₁ hb₁ b₂ hb₂ h => hinj hb₁ hb₂ h)]
      apply Finset.sum_congr rfl
      intro b _
      simp [CriticalCounting.HardCore.Geometry.wt, SCCutsPre.length_route, inv_pow]
    _ ≤ ((d : ℝ) + 1) / d := hk

private lemma ind_leaf_sum_le_of_pin {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d)
    (hdeg : ∀ v, G.degree v ≤ d + 1) {x a : V} {T : Cut V d}
    (hT : IsCutOrPin G d x a T) :
    ∑ b ∈ T.P, ((d : ℝ)⁻¹) ^ b.length ≤ ((d : ℝ) + 1) / d := by
  rcases hT with hT | ⟨hS, hP, hlab⟩
  · exact ind_leaf_sum_le hd hdeg hT
  · rw [hP]
    simp only [Finset.sum_singleton, List.length_nil, pow_zero]
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    rw [le_div_iff₀ hd0]
    linarith

private lemma ind_nbMat_nonneg {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d)
    (hdeg : ∀ v, G.degree v ≤ d + 1) (j : ℕ) (w z : V) :
    0 ≤ SCTransport.nbMat G d j w z := by
  obtain ⟨σ⟩ := Walks.exists_slotLabel G d hdeg
  rw [SCTransport.nbMat_walk hd hdeg σ j w z]
  exact Walks.walkP_nonneg σ (by omega) j w z

private lemma ind_nbMat_rowSum {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d)
    (hdeg : ∀ v, G.degree v ≤ d + 1) (j : ℕ) (w : V) :
    ∑ z, SCTransport.nbMat G d j w z = 1 := by
  obtain ⟨σ⟩ := Walks.exists_slotLabel G d hdeg
  simp_rw [SCTransport.nbMat_walk hd hdeg σ j w]
  exact Walks.walkP_sum σ (by omega) j w

private lemma ind_nbMat_colSum {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d)
    (hdeg : ∀ v, G.degree v ≤ d + 1) (j : ℕ) (z : V) :
    ∑ w, SCTransport.nbMat G d j w z = 1 := by
  obtain ⟨σ⟩ := Walks.exists_slotLabel G d hdeg
  calc
    ∑ w, SCTransport.nbMat G d j w z = ∑ w, SCTransport.nbMat G d j z w := by
      apply Finset.sum_congr rfl
      intro w _
      rw [SCTransport.nbMat_walk hd hdeg σ j w z, SCTransport.nbMat_walk hd hdeg σ j z w]
      exact Walks.walkP_symm σ j w z
    _ = 1 := ind_nbMat_rowSum hd hdeg j z

/-- The Schur test applied to every nonreversing average; `Probe3LEVELSCore.lean:702`. -/
private lemma ind_inner_le {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d)
    (hdeg : ∀ v, G.degree v ≤ d + 1) (a : V) (T₁ T₂ : Cut V d) (J : ℕ) :
    ∑ z, lW G d a T₁ T₂ J z * qW d a T₁ T₂ z ≤
      ((J : ℝ) + 1) * ∑ z, (qW d a T₁ T₂ z) ^ 2 := by
  have hs : ∀ j : ℕ, ∑ w, ∑ z, qW d a T₁ T₂ w * SCTransport.nbMat G d j w z *
      qW d a T₁ T₂ z ≤ ∑ w, (qW d a T₁ T₂ w) ^ 2 := by
    intro j
    have h := Probe3LEVELS.schur_bilinear (univ : Finset V)
      (fun w z => SCTransport.nbMat G d j w z) (ind_nbMat_nonneg hd hdeg j)
      (fun w _ => le_of_eq (ind_nbMat_rowSum hd hdeg j w))
      (fun z _ => le_of_eq (ind_nbMat_colSum hd hdeg j z)) (qW d a T₁ T₂)
    simpa using h
  simp_rw [lW, Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    ∑ j ∈ range (J + 1), ∑ z, ∑ w, qW d a T₁ T₂ w * |SCTransport.nbMat G d j w z| *
        qW d a T₁ T₂ z = ∑ j ∈ range (J + 1), ∑ z, ∑ w,
          qW d a T₁ T₂ w * SCTransport.nbMat G d j w z * qW d a T₁ T₂ z := by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro z _
      apply Finset.sum_congr rfl
      intro w _
      rw [abs_of_nonneg (ind_nbMat_nonneg hd hdeg j w z)]
    _ ≤ ∑ _j ∈ range (J + 1), ∑ w, (qW d a T₁ T₂ w) ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      calc
        ∑ z, ∑ w, qW d a T₁ T₂ w * SCTransport.nbMat G d j w z * qW d a T₁ T₂ z =
            ∑ w, ∑ z, qW d a T₁ T₂ w * SCTransport.nbMat G d j w z * qW d a T₁ T₂ z :=
          Finset.sum_comm
        _ ≤ ∑ w, (qW d a T₁ T₂ w) ^ 2 := hs j
    _ = ((J : ℝ) + 1) * ∑ z, (qW d a T₁ T₂ z) ^ 2 := by simp [nsmul_eq_mul]

private lemma ind_qW_sq_sum_le {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d)
    (hdeg : ∀ v, G.degree v ≤ d + 1) {x a : V} {T₁ T₂ : Cut V d}
    (hT₁ : IsCutOrPin G d x a T₁) (hT₂ : SCCutsPre.IsCut G d x (some a) T₂)
    (E : ℝ) (hE0 : 0 ≤ E) (hE₁ : ∀ b ∈ T₁.P, ((d : ℝ)⁻¹) ^ b.length ≤ E)
    (hE₂ : ∀ b ∈ T₂.P, ((d : ℝ)⁻¹) ^ b.length ≤ E) :
    ∑ z, (qW d a T₁ T₂ z) ^ 2 ≤ 4 * ((d : ℝ) + 1) * (((d : ℝ) + 1) / d) * E := by
  have hq : ∀ z, qW d a T₁ T₂ z ≤ indQ T₁ z + indQ T₂ z := by
    intro z
    unfold qW indQ
    split_ifs
    · positivity
    · exact le_rfl
  have hz : ∀ z, (qW d a T₁ T₂ z) ^ 2 ≤ 2 * (indQ T₁ z) ^ 2 + 2 * (indQ T₂ z) ^ 2 := by
    intro z
    have h0 := qW_nonneg d a T₁ T₂ z
    have h1 := indQ_nonneg T₁ z
    have h2 := indQ_nonneg T₂ z
    have h := hq z
    nlinarith [sq_nonneg (indQ T₁ z - indQ T₂ z)]
  have hs1 := indQ_sq_sum_le T₁ E hE0 hE₁ (ind_card_label_le_of_pin hdeg hT₁)
  have hs2 := indQ_sq_sum_le T₂ E hE0 hE₂ (ind_card_label_le hdeg hT₂)
  have hm1 := ind_leaf_sum_le_of_pin (by omega) hdeg hT₁
  have hm2 := ind_leaf_sum_le (by omega) hdeg hT₂
  calc
    ∑ z, (qW d a T₁ T₂ z) ^ 2 ≤ ∑ z, (2 * (indQ T₁ z) ^ 2 + 2 * (indQ T₂ z) ^ 2) :=
      Finset.sum_le_sum fun z _ => hz z
    _ = 2 * (∑ z, (indQ T₁ z) ^ 2) + 2 * (∑ z, (indQ T₂ z) ^ 2) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 2 * (((d : ℝ) + 1) * E * ∑ b ∈ T₁.P, ((d : ℝ)⁻¹) ^ b.length) +
        2 * (((d : ℝ) + 1) * E * ∑ b ∈ T₂.P, ((d : ℝ)⁻¹) ^ b.length) := by linarith
    _ ≤ 2 * (((d : ℝ) + 1) * E * (((d : ℝ) + 1) / d)) +
        2 * (((d : ℝ) + 1) * E * (((d : ℝ) + 1) / d)) := by
      gcongr
    _ = 4 * ((d : ℝ) + 1) * (((d : ℝ) + 1) / d) * E := by ring

private lemma ind_xiW_le {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d)
    (hdeg : ∀ v, G.degree v ≤ d + 1) {x a : V} {T : Cut V d}
    (hT : IsCutOrPin G d x a T) (E : ℝ) (hE0 : 0 ≤ E)
    (hE : ∀ b ∈ T.P, ((d : ℝ)⁻¹) ^ b.length ≤ E) :
    xiW d T ≤ (((d : ℝ) + 1) / d) * E := by
  unfold xiW
  calc
    ∑ b ∈ T.P, ((d : ℝ)⁻¹) ^ (2 * b.length) ≤ ∑ b ∈ T.P, E * ((d : ℝ)⁻¹) ^ b.length := by
      apply Finset.sum_le_sum
      intro b hb
      rw [two_mul, pow_add]
      exact mul_le_mul_of_nonneg_right (hE b hb) (by positivity)
    _ = E * ∑ b ∈ T.P, ((d : ℝ)⁻¹) ^ b.length := by rw [Finset.mul_sum]
    _ ≤ (((d : ℝ) + 1) / d) * E := by
      have hm := ind_leaf_sum_le_of_pin (by omega) hdeg hT
      nlinarith

/-- **[IND]** (`levels.md:82,115`; `IndStmt`). -/
theorem ind_proof {d : ℕ} (hd : 2 ≤ d) : IndStmt d := by
  intro K C2 ct C0 C1 Ce hct hct1 hC0 hC1 hCe ε hε
  let A : ℝ := ((d : ℝ) + 1) / d
  let C : ℝ := 5 * ((d : ℝ) + 1) * Ce ^ 2 * A ^ 2 * ((C2 : ℝ) / ε + 1) * Real.exp (C0 * Real.log d)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hlog : 0 < Real.log d := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
  have hA : 1 ≤ A := by
    dsimp [A]
    rw [le_div_iff₀ hd0]
    linarith
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro V _ _ G _ hdeg a T₁ T₂ r hr hpair
  classical
  rcases hpair with ⟨hax, hT₁, hT₂, hgeo, hshort, hbal1, hbal2, hwin1, hwin2⟩
  let m : ℕ := ⌈ct * r - C0⌉₊
  let E : ℝ := ((d : ℝ)⁻¹) ^ m
  have hm₁ : ∀ b ∈ T₁.P, m ≤ b.length := by
    intro b hb
    exact Nat.ceil_le.2 (hwin1.1 b hb).1
  have hm₂ : ∀ b ∈ T₂.P, m ≤ b.length := by
    intro b hb
    exact Nat.ceil_le.2 (hwin2.1 b hb).1
  have hE₁ : ∀ b ∈ T₁.P, ((d : ℝ)⁻¹) ^ b.length ≤ E := by
    intro b hb
    exact pow_le_pow_of_le_one (by positivity) (by
      exact inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ d))) (hm₁ b hb)
  have hE₂ : ∀ b ∈ T₂.P, ((d : ℝ)⁻¹) ^ b.length ≤ E := by
    intro b hb
    exact pow_le_pow_of_le_one (by positivity) (by
      exact inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ d))) (hm₂ b hb)
  have hE0 : 0 < E := by dsimp [E]; positivity
  have hE1 : E ≤ 1 := by
    dsimp [E]
    exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ d)))
  have hQ := ind_qW_sq_sum_le hd hdeg hT₁ hT₂ E hE0.le hE₁ hE₂
  have hI := ind_inner_le hd hdeg a T₁ T₂ (C2 * r)
  have hxi := ind_xiW_le hd hdeg hT₁ E hE0.le hE₁
  have hx0 := xiW_nonneg d T₁
  have hbase : (∑ z, lW G d a T₁ T₂ (C2 * r) z * qW d a T₁ T₂ z) + (xiW d T₁) ^ 2 ≤
      5 * ((d : ℝ) + 1) * A ^ 2 * (((C2 * r : ℕ) : ℝ) + 1) * E := by
    have hA0 : 0 ≤ A := by linarith
    have hJ0 : (0 : ℝ) ≤ ((C2 * r : ℕ) : ℝ) + 1 := by positivity
    have hJ1 : (1 : ℝ) ≤ ((C2 * r : ℕ) : ℝ) + 1 := by
      have : (0 : ℝ) ≤ ((C2 * r : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    have hI' : (∑ z, lW G d a T₁ T₂ (C2 * r) z * qW d a T₁ T₂ z) ≤
        4 * ((d : ℝ) + 1) * A * (((C2 * r : ℕ) : ℝ) + 1) * E := by
      calc
        (∑ z, lW G d a T₁ T₂ (C2 * r) z * qW d a T₁ T₂ z) ≤
            (((C2 * r : ℕ) : ℝ) + 1) * ∑ z, (qW d a T₁ T₂ z) ^ 2 := hI
        _ ≤ (((C2 * r : ℕ) : ℝ) + 1) * (4 * ((d : ℝ) + 1) * A * E) :=
          mul_le_mul_of_nonneg_left hQ hJ0
        _ = 4 * ((d : ℝ) + 1) * A * (((C2 * r : ℕ) : ℝ) + 1) * E := by ring
    have hxi_sq : (xiW d T₁) ^ 2 ≤ A ^ 2 * E := by nlinarith
    have h4 : 4 * ((d : ℝ) + 1) * A * (((C2 * r : ℕ) : ℝ) + 1) * E ≤
        4 * ((d : ℝ) + 1) * A ^ 2 * (((C2 * r : ℕ) : ℝ) + 1) * E := by
      have hAA : 4 * A ≤ 4 * A ^ 2 := by nlinarith
      have hD0 : (0 : ℝ) ≤ (d : ℝ) + 1 := by positivity
      have hAA' : 4 * ((d : ℝ) + 1) * A ≤ 4 * ((d : ℝ) + 1) * A ^ 2 := by
        calc
          4 * ((d : ℝ) + 1) * A = ((d : ℝ) + 1) * (4 * A) := by ring
          _ ≤ ((d : ℝ) + 1) * (4 * A ^ 2) := mul_le_mul_of_nonneg_left hAA hD0
          _ = 4 * ((d : ℝ) + 1) * A ^ 2 := by ring
      have hAAJ := mul_le_mul_of_nonneg_right hAA' hJ0
      exact mul_le_mul_of_nonneg_right hAAJ hE0.le
    have h5 : A ^ 2 * E ≤ ((d : ℝ) + 1) * A ^ 2 * (((C2 * r : ℕ) : ℝ) + 1) * E := by
      have hA20 : 0 ≤ A ^ 2 := sq_nonneg A
      have hold : A ^ 2 * E ≤ A ^ 2 * (((C2 * r : ℕ) : ℝ) + 1) * E := by nlinarith
      have hD : (1 : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast (by omega : 1 ≤ d + 1)
      calc
        A ^ 2 * E ≤ A ^ 2 * (((C2 * r : ℕ) : ℝ) + 1) * E := hold
        _ = 1 * (A ^ 2 * (((C2 * r : ℕ) : ℝ) + 1) * E) := by ring
        _ ≤ ((d : ℝ) + 1) * (A ^ 2 * (((C2 * r : ℕ) : ℝ) + 1) * E) :=
          mul_le_mul_of_nonneg_right hD (by positivity)
        _ = ((d : ℝ) + 1) * A ^ 2 * (((C2 * r : ℕ) : ℝ) + 1) * E := by ring
    exact (add_le_add hI' hxi_sq).trans (by linarith)
  have hfactor : ((C2 * r : ℕ) : ℝ) + 1 ≤ ((C2 : ℝ) / ε + 1) * Real.exp (ε * r) := by
    have hexp1 : 1 ≤ Real.exp (ε * r) := Real.one_le_exp (by positivity)
    have hr_exp : (r : ℝ) ≤ Real.exp (ε * r) / ε := by
      have h := Real.add_one_le_exp (ε * (r : ℝ))
      rw [le_div_iff₀ hε]
      nlinarith
    have hC20 : 0 ≤ (C2 : ℝ) := by positivity
    have heps : 0 < ε := hε
    calc
      ((C2 * r : ℕ) : ℝ) + 1 = (C2 : ℝ) * r + 1 := by push_cast; rfl
      _ ≤ (C2 : ℝ) * (Real.exp (ε * r) / ε) + Real.exp (ε * r) := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left hr_exp hC20
        · exact hexp1
      _ = ((C2 : ℝ) / ε + 1) * Real.exp (ε * r) := by field_simp
  have hEexp : E ≤ Real.exp (C0 * Real.log d) * Real.exp (-(ct * Real.log d) * r) := by
    have hmreal : ct * (r : ℝ) - C0 ≤ (m : ℝ) := Nat.le_ceil _
    have heq : E = Real.exp (-(m : ℝ) * Real.log d) := by
      dsimp [E]
      calc
        ((d : ℝ)⁻¹) ^ m = ((Real.exp (Real.log d))⁻¹) ^ m := by rw [Real.exp_log hd0]
        _ = (Real.exp (-Real.log d)) ^ m := by rw [← Real.exp_neg]
        _ = Real.exp ((m : ℝ) * (-Real.log d)) := by rw [Real.exp_nat_mul]
        _ = Real.exp (-(m : ℝ) * Real.log d) := by congr 1; ring
    rw [heq, ← Real.exp_add]
    apply Real.exp_le_exp.2
    nlinarith
  have hmain : (∑ z, (Ce * Real.exp (ε * r) * lW G d a T₁ T₂ (C2 * r) z) *
      (Ce * Real.exp (ε * r) * qW d a T₁ T₂ z)) + (Ce * Real.exp (ε * r) * xiW d T₁) ^ 2 =
      Ce ^ 2 * Real.exp (2 * (ε * r)) *
        ((∑ z, lW G d a T₁ T₂ (C2 * r) z * qW d a T₁ T₂ z) + (xiW d T₁) ^ 2) := by
    have hexp : Real.exp (2 * (ε * (r : ℝ))) = Real.exp (ε * r) * Real.exp (ε * r) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp, mul_add, Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro z _
      ring
    · ring
  rw [hmain]
  have hrate : Real.exp (2 * (ε * (r : ℝ))) * Real.exp (ε * r) *
      Real.exp (-(ct * Real.log d) * r) = Real.exp (-(c1N9 d ct ε) * r) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    dsimp [c1N9]
    ring
  have hnonneg : 0 ≤ Ce ^ 2 * Real.exp (2 * (ε * r)) := by positivity
  calc
    Ce ^ 2 * Real.exp (2 * (ε * r)) *
        ((∑ z, lW G d a T₁ T₂ (C2 * r) z * qW d a T₁ T₂ z) + (xiW d T₁) ^ 2)
      ≤ Ce ^ 2 * Real.exp (2 * (ε * r)) * (5 * ((d : ℝ) + 1) * A ^ 2 * (((C2 * r : ℕ) : ℝ) + 1) * E) :=
        mul_le_mul_of_nonneg_left hbase hnonneg
    _ ≤ Ce ^ 2 * Real.exp (2 * (ε * r)) *
        (5 * ((d : ℝ) + 1) * A ^ 2 * (((C2 : ℝ) / ε + 1) * Real.exp (ε * r)) * E) := by
      gcongr
    _ ≤ Ce ^ 2 * Real.exp (2 * (ε * r)) *
        (5 * ((d : ℝ) + 1) * A ^ 2 * (((C2 : ℝ) / ε + 1) * Real.exp (ε * r)) *
          (Real.exp (C0 * Real.log d) * Real.exp (-(ct * Real.log d) * r))) := by
      gcongr
    _ = C * Real.exp (-(c1N9 d ct ε) * r) := by
      dsimp [C]
      rw [show Ce ^ 2 * Real.exp (2 * (ε * (r : ℝ))) *
          (5 * ((d : ℝ) + 1) * A ^ 2 * (((C2 : ℝ) / ε + 1) * Real.exp (ε * r)) *
            (Real.exp (C0 * Real.log d) * Real.exp (-(ct * Real.log d) * r))) =
          (5 * ((d : ℝ) + 1) * Ce ^ 2 * A ^ 2 * ((C2 : ℝ) / ε + 1) * Real.exp (C0 * Real.log d)) *
            (Real.exp (2 * (ε * r)) * Real.exp (ε * r) *
              Real.exp (-(ct * Real.log d) * r)) by ring]
      rw [hrate]

end CritFPTAS.SCLevels.N
