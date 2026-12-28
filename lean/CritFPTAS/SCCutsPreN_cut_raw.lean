import CritFPTAS.SCCutsPreStmts
import CritFPTAS.SCTransportFinal

/-!
# CUTS-PRE node [CUT-RAW] `cut_raw`: proof of `CutRawStmt` (cuts.md:43–45)

Proves `CritFPTAS.SCCutsPre.N.cut_raw_proof` with the exact frozen signature from
`SCCutsPreNodes.lean:73`. Splits `leafMass` into marked leaves (`≤ markMass`), cap leaves
(`≤ 2 d^{-n}`), and vacant leaves (`missing = (d+1) · degDefect`), then applies `v0_bundle`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CritFPTAS.SCCutsPre.N

open CritFPTAS.SCCutsPre

namespace cut_raw_aux

section route

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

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

lemma route_getLastD (T : Cut V d) (x : V) (γ : List (Fin (d + 1))) :
    (route d T γ).getLastD x = T.lab γ := by
  induction γ using List.reverseRecOn with
  | nil => simp [route_nil]
  | append_singleton γ' i _ => rw [route_concat]; simp

lemma length_route (T : Cut V d) (γ : List (Fin (d + 1))) :
    (route d T γ).length = γ.length + 1 := by
  simp [route]

lemma mem_route {T : Cut V d} {γ : List (Fin (d + 1))} {v : V} :
    v ∈ route d T γ ↔ ∃ δ, δ <+: γ ∧ T.lab δ = v := by
  simp [route, List.mem_inits]

variable {G : SimpleGraph V} [DecidableRel G.Adj]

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
      have := hT.par_mem (γ' ++ [i]) (Finset.mem_union_left _ hγ) (by simp)
      simpa using this
    rcases List.prefix_concat_iff.1 hδ with h | h
    · rw [h]; exact hγ
    · exact ih hγ' δ h

lemma dropLast_mem_S {x : V} {pre : Option V} {T : Cut V d} (hT : IsCut G d x pre T)
    {γ' : List (Fin (d + 1))} {i : Fin (d + 1)} (h : γ' ++ [i] ∈ T.S ∪ T.P) : γ' ∈ T.S := by
  have := hT.par_mem (γ' ++ [i]) h (by simp)
  simpa using this

lemma route_mem_pfrom {x : V} {pre : Option V} {T : Cut V d} (hT : IsCut G d x pre T) :
    ∀ γ ∈ T.S ∪ T.P, route d T γ ∈ Walks.pfrom G x := by
  intro γ
  induction γ using List.reverseRecOn with
  | nil =>
    intro _
    rw [route_nil, hT.root_lab]
    exact Walks.mem_pfrom.2 ⟨rfl, List.nodup_singleton _, List.isChain_singleton _⟩
  | append_singleton γ' i ih =>
    intro hγ
    have hγ' : γ' ∈ T.S := dropLast_mem_S hT hγ
    obtain ⟨h1, h2, h3⟩ := Walks.mem_pfrom.1 (ih (Finset.mem_union_left _ hγ'))
    rw [route_concat]
    refine Walks.mem_pfrom.2 ⟨?_, ?_, ?_⟩
    · rw [List.head?_append, h1]; rfl
    · refine List.nodup_append.2 ⟨h2, List.nodup_singleton _, ?_⟩
      intro a ha b hb
      rw [List.mem_singleton] at hb
      subst hb
      obtain ⟨δ, hδ, rfl⟩ := mem_route.1 ha
      have hδS : δ ∈ T.S := prefix_mem_S hT γ' hγ' δ hδ
      rcases Finset.mem_union.1 hγ with hS | hP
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

lemma route_injOn {x : V} {pre : Option V} {T : Cut V d} (hT : IsCut G d x pre T) :
    Set.InjOn (route d T) ((T.S ∪ T.P : Finset _) : Set (List (Fin (d + 1)))) := by
  intro γ₁ hγ₁ γ₂ hγ₂ heq
  induction γ₁ using List.reverseRecOn generalizing γ₂ with
  | nil =>
    have h := congrArg List.length heq
    simp [length_route] at h
    exact h.symm
  | append_singleton δ₁ i₁ ih =>
    have hγ₂ne : γ₂ ≠ [] := by
      intro h; subst h
      have h := congrArg List.length heq
      simp [length_route] at h
    rw [← List.dropLast_append_getLast hγ₂ne] at hγ₂ heq ⊢
    set δ₂ := γ₂.dropLast
    set i₂ := γ₂.getLast hγ₂ne
    have hlen : (route d T δ₁).length = (route d T δ₂).length := by
      have h := congrArg List.length heq
      simp [length_route] at h
      simp [length_route, h]
    rw [route_concat, route_concat] at heq
    obtain ⟨hroute, hlab⟩ := List.append_inj heq hlen
    have hδ₁ : δ₁ ∈ T.S := dropLast_mem_S hT hγ₁
    have hδ₂ : δ₂ ∈ T.S := dropLast_mem_S hT hγ₂
    have hδ : δ₁ = δ₂ :=
      ih (Finset.mem_union_left _ hδ₁) (Finset.mem_union_left _ hδ₂) hroute
    rw [← hδ] at hγ₂ hlab ⊢
    have hlab' : T.lab (δ₁ ++ [i₁]) = T.lab (δ₁ ++ [i₂]) := by simpa using hlab
    have hi : i₁ = i₂ := hT.kids_inj δ₁ i₁ i₂ hγ₁ hγ₂ hlab'
    rw [hi]

end route

section count

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

lemma kidCount_eq_deg_of_nil_none {x : V} {T : Cut V d} (hT : IsCut G d x none T) :
    kidCount d T [] = G.degree (T.lab []) := by
  unfold kidCount
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun i _ => T.lab [i]) ?_ ?_ ?_
  · intro i hi
    simp only [mem_filter, mem_univ, true_and, List.nil_append] at hi
    rw [SimpleGraph.mem_neighborFinset]
    simpa using hT.adj [i] hi (by simp)
  · intro i hi j hj hij
    simp only [mem_filter, mem_univ, true_and, List.nil_append] at hi hj
    exact hT.kids_inj [] i j hi hj hij
  · intro z hz
    rw [SimpleGraph.mem_neighborFinset] at hz
    rcases hT.complete [] hT.root_mem z hz with ⟨hnil, -⟩ | ⟨-, hpre⟩ | ⟨i, hi, hlab⟩
    · exact absurd rfl hnil
    · exact absurd hpre (by simp)
    · exact ⟨i, by simp only [mem_filter, mem_univ, true_and]; exact hi, by simpa using hlab⟩

lemma kidCount_eq_deg_sub_one_of_nil_some {x a : V} {T : Cut V d}
    (hT : IsCut G d x (some a) T) (hpre : G.Adj x a) :
    1 ≤ G.degree (T.lab []) ∧ kidCount d T [] = G.degree (T.lab []) - 1 := by
  have ha : a ∈ G.neighborFinset (T.lab []) := by
    rw [SimpleGraph.mem_neighborFinset, hT.root_lab]
    exact hpre
  have hdeg1 : 1 ≤ G.degree (T.lab []) := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.one_le_card.2 ⟨a, ha⟩
  refine ⟨hdeg1, ?_⟩
  unfold kidCount
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_erase_of_mem ha]
  refine Finset.card_bij (fun i _ => T.lab [i]) ?_ ?_ ?_
  · intro i hi
    simp only [mem_filter, mem_univ, true_and, List.nil_append] at hi
    rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset]
    have hnb : some a ≠ some (T.lab [i]) := (hT.no_back [] i hi).2 rfl
    refine ⟨fun h => hnb (congrArg some h.symm), ?_⟩
    simpa using hT.adj [i] hi (by simp)
  · intro i hi j hj hij
    simp only [mem_filter, mem_univ, true_and, List.nil_append] at hi hj
    exact hT.kids_inj [] i j hi hj hij
  · intro z hz
    rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hz
    rcases hT.complete [] hT.root_mem z hz.2 with ⟨hnil, -⟩ | ⟨-, hsome⟩ | ⟨i, hi, hlab⟩
    · exact absurd rfl hnil
    · exact absurd (Option.some.inj hsome).symm hz.1
    · exact ⟨i, by simp only [mem_filter, mem_univ, true_and]; exact hi, by simpa using hlab⟩

lemma kidCount_eq_deg_sub_one_of_ne_nil {x : V} {pre : Option V} {T : Cut V d}
    (hT : IsCut G d x pre T) {γ : List (Fin (d + 1))} (hγ : γ ∈ T.S) (hne : γ ≠ []) :
    1 ≤ G.degree (T.lab γ) ∧ kidCount d T γ = G.degree (T.lab γ) - 1 := by
  have hpar : T.lab γ.dropLast ∈ G.neighborFinset (T.lab γ) := by
    rw [SimpleGraph.mem_neighborFinset]
    exact (hT.adj γ (Finset.mem_union_left _ hγ) hne).symm
  have hdeg1 : 1 ≤ G.degree (T.lab γ) := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.one_le_card.2 ⟨_, hpar⟩
  refine ⟨hdeg1, ?_⟩
  unfold kidCount
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_erase_of_mem hpar]
  refine Finset.card_bij (fun i _ => T.lab (γ ++ [i])) ?_ ?_ ?_
  · intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi
    rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset]
    refine ⟨(hT.no_back γ i hi).1 hne, ?_⟩
    simpa using hT.adj (γ ++ [i]) hi (by simp)
  · intro i hi j hj hij
    simp only [mem_filter, mem_univ, true_and] at hi hj
    exact hT.kids_inj γ i j hi hj hij
  · intro z hz
    rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hz
    rcases hT.complete γ hγ z hz.2 with ⟨-, hparz⟩ | ⟨hnil, -⟩ | ⟨i, hi, hlab⟩
    · exact absurd hparz hz.1
    · exact absurd hnil hne
    · exact ⟨i, by simp only [mem_filter, mem_univ, true_and]; exact hi, hlab⟩

lemma missing_eq_degDefect (hdeg : ∀ v, G.degree v ≤ d + 1) {x : V} {pre : Option V}
    (hpre : ∀ a, pre = some a → G.Adj x a) {T : Cut V d} (hT : IsCut G d x pre T)
    {γ : List (Fin (d + 1))} (hγ : γ ∈ T.S) :
    (missing d pre T γ : ℝ) = ((d : ℝ) + 1) * SCGen.degDefect G d (T.lab γ) := by
  have hnat : missing d pre T γ = d + 1 - G.degree (T.lab γ) := by
    unfold missing slotCount
    by_cases hne : γ = []
    · subst hne
      cases pre with
      | none =>
        simp only [and_self, ↓reduceIte]
        rw [kidCount_eq_deg_of_nil_none hT]
      | some a =>
        simp only [reduceCtorEq, and_false, ↓reduceIte]
        obtain ⟨h1, hkid⟩ := kidCount_eq_deg_sub_one_of_nil_some hT (hpre a rfl)
        have hle := hdeg (T.lab [])
        omega
    · simp only [hne, false_and, ↓reduceIte]
      obtain ⟨h1, hkid⟩ := kidCount_eq_deg_sub_one_of_ne_nil hT hγ hne
      have hle := hdeg (T.lab γ)
      omega
  rw [hnat, Nat.cast_sub (hdeg (T.lab γ))]
  unfold SCGen.degDefect
  have hd1 : ((d : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp

lemma dropLast_append_getLastD {α : Type*} (a : α) :
    ∀ {l : List α}, l ≠ [] → l.dropLast ++ [l.getLastD a] = l := by
  intro l
  induction l using List.reverseRecOn with
  | nil => intro h; exact absurd rfl h
  | append_singleton l' x _ => intro _; simp

lemma card_level_le (hdeg : ∀ v, G.degree v ≤ d + 1) {x : V} {pre : Option V} {T : Cut V d}
    (hT : IsCut G d x pre T) (m : ℕ) :
    ((T.S ∪ T.P).filter (fun γ => γ.length = m + 1)).card ≤ (d + 1) * d ^ m := by
  induction m with
  | zero =>
    have hsub : (T.S ∪ T.P).filter (fun γ => γ.length = 1) ⊆
        (univ : Finset (Fin (d + 1))).image (fun i => [i]) := by
      intro γ hγ
      have hlen : γ.length = 1 := (mem_filter.1 hγ).2
      match γ, hlen with
      | [i], _ => exact mem_image.2 ⟨i, mem_univ i, rfl⟩
    calc ((T.S ∪ T.P).filter (fun γ => γ.length = 1)).card
        ≤ ((univ : Finset (Fin (d + 1))).image (fun i => [i])).card := card_le_card hsub
      _ ≤ (univ : Finset (Fin (d + 1))).card := card_image_le
      _ = (d + 1) * d ^ 0 := by simp
  | succ m ih =>
    set L := (T.S ∪ T.P).filter (fun γ => γ.length = m + 2) with hL
    set Pset := T.S.filter (fun δ => δ.length = m + 1) with hPset
    have hmaps : ∀ γ ∈ L, γ.dropLast ∈ Pset := by
      intro γ hγ
      obtain ⟨hmem, hlen⟩ := mem_filter.1 hγ
      have hne : γ ≠ [] := by intro h; subst h; simp at hlen
      exact mem_filter.2 ⟨hT.par_mem γ hmem hne, by simp [hlen]⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hfib : ∀ δ ∈ Pset, (L.filter (fun γ => γ.dropLast = δ)).card ≤ d := by
      intro δ hδ
      obtain ⟨hδS, hδlen⟩ := mem_filter.1 hδ
      have hδne : δ ≠ [] := by intro h; subst h; simp at hδlen
      have hcard : (L.filter (fun γ => γ.dropLast = δ)).card ≤ kidCount d T δ := by
        unfold kidCount
        refine Finset.card_le_card_of_injOn (fun γ => γ.getLastD ⟨0, Nat.succ_pos d⟩) ?_ ?_
        · intro γ hγ
          obtain ⟨hγL, hγpar⟩ := mem_filter.1 hγ
          obtain ⟨hγmem, hγlen⟩ := mem_filter.1 hγL
          have hγne : γ ≠ [] := by intro h; subst h; simp at hγlen
          have hrec : δ ++ [γ.getLastD ⟨0, Nat.succ_pos d⟩] = γ := by
            rw [← hγpar]; exact dropLast_append_getLastD _ hγne
          simp only [mem_coe, mem_filter, mem_univ, true_and, hrec]
          exact hγmem
        · intro γ₁ hγ₁ γ₂ hγ₂ heq
          dsimp only at heq
          obtain ⟨hγ₁L, hγ₁par⟩ := mem_filter.1 hγ₁
          obtain ⟨hγ₂L, hγ₂par⟩ := mem_filter.1 hγ₂
          have hγ₁ne : γ₁ ≠ [] := by
            intro h; subst h; have := (mem_filter.1 hγ₁L).2; simp at this
          have hγ₂ne : γ₂ ≠ [] := by
            intro h; subst h; have := (mem_filter.1 hγ₂L).2; simp at this
          have h1 : γ₁ = δ ++ [γ₁.getLastD ⟨0, Nat.succ_pos d⟩] := by
            rw [← hγ₁par]; exact (dropLast_append_getLastD _ hγ₁ne).symm
          have h2 : γ₂ = δ ++ [γ₂.getLastD ⟨0, Nat.succ_pos d⟩] := by
            rw [← hγ₂par]; exact (dropLast_append_getLastD _ hγ₂ne).symm
          rw [h1, h2, heq]
      obtain ⟨-, hkid⟩ := kidCount_eq_deg_sub_one_of_ne_nil hT hδS hδne
      have hle := hdeg (T.lab δ)
      omega
    have hsubP : Pset ⊆ (T.S ∪ T.P).filter (fun δ => δ.length = m + 1) := by
      intro δ hδ
      obtain ⟨hδS, hδlen⟩ := mem_filter.1 hδ
      exact mem_filter.2 ⟨mem_union_left _ hδS, hδlen⟩
    calc ∑ δ ∈ Pset, (L.filter (fun γ => γ.dropLast = δ)).card
        ≤ ∑ _δ ∈ Pset, d := Finset.sum_le_sum hfib
      _ = Pset.card * d := by simp
      _ ≤ ((T.S ∪ T.P).filter (fun δ => δ.length = m + 1)).card * d :=
          Nat.mul_le_mul_right d (card_le_card hsubP)
      _ ≤ ((d + 1) * d ^ m) * d := Nat.mul_le_mul_right d ih
      _ = (d + 1) * d ^ (m + 1) := by ring

lemma cap_mass_le (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {x : V} {pre : Option V}
    {T : Cut V d} (hT : IsCut G d x pre T) {n : ℕ} (hn : 1 ≤ n) :
    ∑ γ ∈ T.P.filter (fun γ => γ.length = n), ((d : ℝ)⁻¹) ^ (2 * γ.length) ≤
      2 * ((d : ℝ)⁻¹) ^ n := by
  have hsub : T.P.filter (fun γ => γ.length = n) ⊆ (T.S ∪ T.P).filter (fun γ => γ.length = n) := by
    intro γ hγ
    obtain ⟨h1, h2⟩ := mem_filter.1 hγ
    exact mem_filter.2 ⟨mem_union_right _ h1, h2⟩
  have hcard : (T.P.filter (fun γ => γ.length = n)).card ≤ (d + 1) * d ^ (n - 1) := by
    refine (card_le_card hsub).trans ?_
    have h := card_level_le hdeg hT (n - 1)
    rwa [Nat.sub_add_cancel hn] at h
  have hcongr : ∑ γ ∈ T.P.filter (fun γ => γ.length = n), ((d : ℝ)⁻¹) ^ (2 * γ.length) =
      ((T.P.filter (fun γ => γ.length = n)).card : ℝ) * ((d : ℝ)⁻¹) ^ (2 * n) := by
    rw [Finset.sum_congr rfl (fun γ hγ => by rw [(mem_filter.1 hγ).2]), Finset.sum_const,
      nsmul_eq_mul]
  rw [hcongr]
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hcardR : ((T.P.filter (fun γ => γ.length = n)).card : ℝ) ≤
      ((d : ℝ) + 1) * (d : ℝ) ^ (n - 1) := by
    exact_mod_cast hcard
  have hpow : (d : ℝ) ^ (n - 1) * ((d : ℝ)⁻¹) ^ (2 * n) = (d : ℝ)⁻¹ * ((d : ℝ)⁻¹) ^ n := by
    have h2n : 2 * n = (n - 1) + 1 + n := by omega
    rw [h2n, pow_add, pow_add, pow_one, ← mul_assoc, ← mul_assoc, ← mul_pow,
      mul_inv_cancel₀ hd0.ne', one_pow, one_mul]
  have hfrac : ((d : ℝ) + 1) * (d : ℝ)⁻¹ ≤ 2 := by
    rw [mul_inv_le_iff₀ hd0]
    linarith
  calc ((T.P.filter (fun γ => γ.length = n)).card : ℝ) * ((d : ℝ)⁻¹) ^ (2 * n)
      ≤ (((d : ℝ) + 1) * (d : ℝ) ^ (n - 1)) * ((d : ℝ)⁻¹) ^ (2 * n) :=
        mul_le_mul_of_nonneg_right hcardR (by positivity)
    _ = ((d : ℝ) + 1) * (d : ℝ)⁻¹ * ((d : ℝ)⁻¹) ^ n := by rw [mul_assoc, hpow, mul_assoc]
    _ ≤ 2 * ((d : ℝ)⁻¹) ^ n := mul_le_mul_of_nonneg_right hfrac (by positivity)

end count

section mass

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

lemma marked_mass_le {x : V} {pre : Option V} {T : Cut V d} (hT : IsCut G d x pre T) {n : ℕ}
    (hmark_leaf : ∀ γ ∈ T.P, γ.length < n → IsMarkPre G x (route d T γ)) :
    ∑ γ ∈ T.P.filter (fun γ => γ.length < n), ((d : ℝ)⁻¹) ^ (2 * γ.length) ≤
      markMass G d x := by
  classical
  set P_lt := T.P.filter (fun γ => γ.length < n) with hP_lt
  have hinj : Set.InjOn (route d T) (P_lt : Set (List (Fin (d + 1)))) := by
    intro γ₁ hγ₁ γ₂ hγ₂ heq
    exact route_injOn hT (mem_union_right _ (mem_filter.1 hγ₁).1)
      (mem_union_right _ (mem_filter.1 hγ₂).1) heq
  have hrew : ∑ γ ∈ P_lt, ((d : ℝ)⁻¹) ^ (2 * γ.length) =
      ∑ p ∈ P_lt.image (route d T), ((d : ℝ)⁻¹) ^ (2 * (p.length - 1)) := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [length_route, Nat.add_sub_cancel]
  rw [hrew]
  unfold markMass
  have hsub : P_lt.image (route d T) ⊆ (Walks.pfrom G x).filter (fun p => IsMarkPre G x p) := by
    intro p hp
    obtain ⟨γ, hγ, rfl⟩ := mem_image.1 hp
    obtain ⟨hγP, hγlt⟩ := mem_filter.1 hγ
    exact mem_filter.2 ⟨route_mem_pfrom hT γ (mem_union_right _ hγP), hmark_leaf γ hγP hγlt⟩
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
  simpa only [Finset.filter_congr_decidable] using hsub

lemma greenLen_eq_pl (G : SimpleGraph V) [DecidableRel G.Adj] (d l : ℕ) (x y : V) :
    Walks.greenLen G d l x y =
      ∑ p ∈ (Walks.pl G x y).filter (fun p => p.length - 1 = l), Walks.wd d p := by
  unfold Walks.greenLen
  rw [Finset.sum_filter, Finset.sum_filter]
  unfold Walks.pl
  simpa [Walks.wd] using
    Walks.sum_path_eq_sum_live G (fun n => if n = l then ((d : ℝ)⁻¹) ^ n else 0) x y

lemma degDefect_nonneg (hdeg : ∀ v, G.degree v ≤ d + 1) (y : V) :
    0 ≤ SCGen.degDefect G d y := by
  unfold SCGen.degDefect
  have hdy : (G.degree y : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast hdeg y
  have : (G.degree y : ℝ) / ((d : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 hdy
  linarith

lemma vacant_mass_le (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {x : V} {pre : Option V}
    (hpre : ∀ a, pre = some a → G.Adj x a) {T : Cut V d} (hT : IsCut G d x pre T) :
    ∑ γ ∈ T.S, (missing d pre T γ : ℝ) * ((d : ℝ)⁻¹) ^ (2 * (γ.length + 1)) ≤
      ∑ l ∈ range (Fintype.card V), ((d : ℝ)⁻¹) ^ l *
        ∑ y, Walks.greenLen G d l x y * SCGen.degDefect G d y := by
  have hstep1 : ∑ γ ∈ T.S, (missing d pre T γ : ℝ) * ((d : ℝ)⁻¹) ^ (2 * (γ.length + 1)) =
      (((d : ℝ) + 1) * ((d : ℝ)⁻¹) ^ 2) *
        ∑ γ ∈ T.S, SCGen.degDefect G d (T.lab γ) * ((d : ℝ)⁻¹) ^ (2 * γ.length) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ hγ => ?_
    rw [missing_eq_degDefect hdeg hpre hT hγ]
    have hpow : ((d : ℝ)⁻¹) ^ (2 * (γ.length + 1)) =
        ((d : ℝ)⁻¹) ^ 2 * ((d : ℝ)⁻¹) ^ (2 * γ.length) := by
      rw [mul_add, mul_one, pow_add, mul_comm]
    rw [hpow]
    ring
  have hfac : ((d : ℝ) + 1) * ((d : ℝ)⁻¹) ^ 2 ≤ 1 := by
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    rw [inv_pow, mul_inv_le_iff₀ (pow_pos hd0 2)]
    nlinarith
  have hsumS0 : 0 ≤ ∑ γ ∈ T.S, SCGen.degDefect G d (T.lab γ) * ((d : ℝ)⁻¹) ^ (2 * γ.length) :=
    Finset.sum_nonneg fun γ _ => mul_nonneg (degDefect_nonneg hdeg _) (by positivity)
  have hstep2 : ∑ γ ∈ T.S, SCGen.degDefect G d (T.lab γ) * ((d : ℝ)⁻¹) ^ (2 * γ.length) ≤
      ∑ p ∈ Walks.pfrom G x, SCGen.degDefect G d (p.getLastD x) *
        ((d : ℝ)⁻¹) ^ (2 * (p.length - 1)) := by
    have hinj : Set.InjOn (route d T) (T.S : Set (List (Fin (d + 1)))) := fun γ₁ h₁ γ₂ h₂ heq =>
      route_injOn hT (mem_union_left _ h₁) (mem_union_left _ h₂) heq
    have hrew : ∑ γ ∈ T.S, SCGen.degDefect G d (T.lab γ) * ((d : ℝ)⁻¹) ^ (2 * γ.length) =
        ∑ p ∈ T.S.image (route d T), SCGen.degDefect G d (p.getLastD x) *
          ((d : ℝ)⁻¹) ^ (2 * (p.length - 1)) := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [route_getLastD, length_route, Nat.add_sub_cancel]
    rw [hrew]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ =>
      mul_nonneg (degDefect_nonneg hdeg _) (by positivity))
    intro p hp
    obtain ⟨γ, hγ, rfl⟩ := mem_image.1 hp
    exact route_mem_pfrom hT γ (mem_union_left _ hγ)
  have hstep3 : ∑ p ∈ Walks.pfrom G x, SCGen.degDefect G d (p.getLastD x) *
        ((d : ℝ)⁻¹) ^ (2 * (p.length - 1)) =
      ∑ l ∈ range (Fintype.card V), ((d : ℝ)⁻¹) ^ l *
        ∑ y, Walks.greenLen G d l x y * SCGen.degDefect G d y := by
    rw [Walks.sum_pfrom]
    have hy : ∀ y : V, ∑ p ∈ Walks.pl G x y, SCGen.degDefect G d (p.getLastD x) *
          ((d : ℝ)⁻¹) ^ (2 * (p.length - 1)) =
        ∑ l ∈ range (Fintype.card V), ((d : ℝ)⁻¹) ^ l * Walks.greenLen G d l x y *
          SCGen.degDefect G d y := by
      intro y
      have hmaps : ∀ p ∈ Walks.pl G x y, p.length - 1 ∈ range (Fintype.card V) := by
        intro p hp
        obtain ⟨hhead, -, hnd, -⟩ := Walks.mem_pl.1 hp
        have hne : p ≠ [] := Walks.ne_nil_of_head hhead
        have hpos : 0 < p.length := List.length_pos_of_ne_nil hne
        have hle : p.length ≤ Fintype.card V := hnd.length_le_card
        exact mem_range.2 (by omega)
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [greenLen_eq_pl, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      obtain ⟨hpl, hlen⟩ := mem_filter.1 hp
      have hlast : p.getLastD x = y := by
        rw [Walks.pl_eq_filter] at hpl
        exact (mem_filter.1 hpl).2
      rw [hlast, hlen]
      unfold Walks.wd
      rw [hlen, two_mul, pow_add]
      ring
    simp_rw [hy]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring
  calc ∑ γ ∈ T.S, (missing d pre T γ : ℝ) * ((d : ℝ)⁻¹) ^ (2 * (γ.length + 1))
      = (((d : ℝ) + 1) * ((d : ℝ)⁻¹) ^ 2) *
          ∑ γ ∈ T.S, SCGen.degDefect G d (T.lab γ) * ((d : ℝ)⁻¹) ^ (2 * γ.length) := hstep1
    _ ≤ 1 * ∑ γ ∈ T.S, SCGen.degDefect G d (T.lab γ) * ((d : ℝ)⁻¹) ^ (2 * γ.length) :=
        mul_le_mul_of_nonneg_right hfac hsumS0
    _ = ∑ γ ∈ T.S, SCGen.degDefect G d (T.lab γ) * ((d : ℝ)⁻¹) ^ (2 * γ.length) := one_mul _
    _ ≤ ∑ l ∈ range (Fintype.card V), ((d : ℝ)⁻¹) ^ l *
          ∑ y, Walks.greenLen G d l x y * SCGen.degDefect G d y := hstep3 ▸ hstep2

end mass

section series

lemma sum_inv_sqrt_poly_le {d : ℕ} (hd : 2 ≤ d) (N : ℕ) :
    ∑ l ∈ range N, ((Real.sqrt d)⁻¹) ^ l * (1 + (l : ℝ)) ^ 5 ≤ (20 : ℝ) ^ 5 * 14 := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hsqrt : (14 / 10 : ℝ) ≤ Real.sqrt d :=
    Real.le_sqrt_of_sq_le (by linarith [show ((14 / 10 : ℝ)) ^ 2 ≤ 2 by norm_num])
  have hinv : (Real.sqrt d)⁻¹ ≤ 10 / 14 := by
    have h := inv_anti₀ (by norm_num : (0 : ℝ) < 14 / 10) hsqrt
    linarith [show ((14 / 10 : ℝ))⁻¹ = 10 / 14 by norm_num]
  have h21 : (21 / 20 : ℝ) ^ 5 ≤ 13 / 10 := by norm_num
  have hr : (Real.sqrt d)⁻¹ * (21 / 20 : ℝ) ^ 5 ≤ 13 / 14 := by
    calc (Real.sqrt d)⁻¹ * (21 / 20 : ℝ) ^ 5
        ≤ (10 / 14) * (13 / 10) := mul_le_mul hinv h21 (by positivity) (by positivity)
      _ = 13 / 14 := by norm_num
  have hterm : ∀ l : ℕ, ((Real.sqrt d)⁻¹) ^ l * (1 + (l : ℝ)) ^ 5 ≤
      (20 : ℝ) ^ 5 * (13 / 14 : ℝ) ^ l := by
    intro l
    have hbern : 1 + (l : ℝ) * (1 / 20 : ℝ) ≤ (1 + 1 / 20 : ℝ) ^ l :=
      one_add_mul_le_pow (by norm_num) l
    have h1l : 1 + (l : ℝ) ≤ 20 * (21 / 20 : ℝ) ^ l := by
      have e : (1 + 1 / 20 : ℝ) = 21 / 20 := by norm_num
      rw [e] at hbern
      linarith
    have h5 : (1 + (l : ℝ)) ^ 5 ≤ (20 : ℝ) ^ 5 * ((21 / 20 : ℝ) ^ 5) ^ l := by
      calc (1 + (l : ℝ)) ^ 5 ≤ (20 * (21 / 20 : ℝ) ^ l) ^ 5 :=
            pow_le_pow_left₀ (by positivity) h1l 5
        _ = (20 : ℝ) ^ 5 * ((21 / 20 : ℝ) ^ 5) ^ l := by
            rw [mul_pow, ← pow_mul, mul_comm l 5, pow_mul]
    calc ((Real.sqrt d)⁻¹) ^ l * (1 + (l : ℝ)) ^ 5
        ≤ ((Real.sqrt d)⁻¹) ^ l * ((20 : ℝ) ^ 5 * ((21 / 20 : ℝ) ^ 5) ^ l) :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = (20 : ℝ) ^ 5 * ((Real.sqrt d)⁻¹ * (21 / 20 : ℝ) ^ 5) ^ l := by
          rw [mul_pow]; ring
      _ ≤ (20 : ℝ) ^ 5 * (13 / 14 : ℝ) ^ l :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr l) (by positivity)
  have hgeom : ∑ l ∈ range N, (13 / 14 : ℝ) ^ l ≤ 14 := by
    rw [geom_sum_eq (by norm_num : (13 / 14 : ℝ) ≠ 1)]
    have e : ((13 / 14 : ℝ) ^ N - 1) / (13 / 14 - 1) = 14 * (1 - (13 / 14 : ℝ) ^ N) := by ring
    rw [e]
    have h0 : 0 ≤ (13 / 14 : ℝ) ^ N := by positivity
    linarith
  calc ∑ l ∈ range N, ((Real.sqrt d)⁻¹) ^ l * (1 + (l : ℝ)) ^ 5
      ≤ ∑ l ∈ range N, (20 : ℝ) ^ 5 * (13 / 14 : ℝ) ^ l := Finset.sum_le_sum fun l _ => hterm l
    _ = (20 : ℝ) ^ 5 * ∑ l ∈ range N, (13 / 14 : ℝ) ^ l := by rw [← Finset.mul_sum]
    _ ≤ (20 : ℝ) ^ 5 * 14 := mul_le_mul_of_nonneg_left hgeom (by positivity)

lemma green_series_le {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d) {C0 r : ℝ} (hC0 : 0 ≤ C0) (hr0 : 0 ≤ r)
    (hr : r ≤ (Real.sqrt d)⁻¹) {f : V → ℝ} (hf : ∀ y, f y ≤ C0 * V0c G d y)
    (hGV : ∀ (l : ℕ) (x : V), ∑ y, Walks.greenLen G d l x y * V0c G d y ≤
      C0 * (1 + (l : ℝ)) ^ 5 * V0c G d x) (hV0 : ∀ x, 0 ≤ V0c G d x) (x : V) :
    ∑ l ∈ range (Fintype.card V), r ^ l * ∑ y, Walks.greenLen G d l x y * f y ≤
      C0 ^ 2 * ((20 : ℝ) ^ 5 * 14) * V0c G d x := by
  have hterm : ∀ l : ℕ, r ^ l * ∑ y, Walks.greenLen G d l x y * f y ≤
      C0 ^ 2 * V0c G d x * (((Real.sqrt d)⁻¹) ^ l * (1 + (l : ℝ)) ^ 5) := by
    intro l
    have h1 : ∑ y, Walks.greenLen G d l x y * f y ≤
        C0 * ∑ y, Walks.greenLen G d l x y * V0c G d y := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      have hg := SCPos0.greenLen_nonneg G d l x y
      calc Walks.greenLen G d l x y * f y ≤ Walks.greenLen G d l x y * (C0 * V0c G d y) :=
            mul_le_mul_of_nonneg_left (hf y) hg
        _ = C0 * (Walks.greenLen G d l x y * V0c G d y) := by ring
    have h2 : ∑ y, Walks.greenLen G d l x y * f y ≤
        C0 ^ 2 * (1 + (l : ℝ)) ^ 5 * V0c G d x := by
      calc ∑ y, Walks.greenLen G d l x y * f y
          ≤ C0 * ∑ y, Walks.greenLen G d l x y * V0c G d y := h1
        _ ≤ C0 * (C0 * (1 + (l : ℝ)) ^ 5 * V0c G d x) :=
            mul_le_mul_of_nonneg_left (hGV l x) hC0
        _ = C0 ^ 2 * (1 + (l : ℝ)) ^ 5 * V0c G d x := by ring
    have hpow : r ^ l ≤ ((Real.sqrt d)⁻¹) ^ l := pow_le_pow_left₀ hr0 hr l
    calc r ^ l * ∑ y, Walks.greenLen G d l x y * f y
        ≤ r ^ l * (C0 ^ 2 * (1 + (l : ℝ)) ^ 5 * V0c G d x) :=
          mul_le_mul_of_nonneg_left h2 (pow_nonneg hr0 l)
      _ ≤ ((Real.sqrt d)⁻¹) ^ l * (C0 ^ 2 * (1 + (l : ℝ)) ^ 5 * V0c G d x) :=
          mul_le_mul_of_nonneg_right hpow (mul_nonneg (mul_nonneg (sq_nonneg C0) (by positivity)) (hV0 x))
      _ = C0 ^ 2 * V0c G d x * (((Real.sqrt d)⁻¹) ^ l * (1 + (l : ℝ)) ^ 5) := by ring
  calc ∑ l ∈ range (Fintype.card V), r ^ l * ∑ y, Walks.greenLen G d l x y * f y
      ≤ ∑ l ∈ range (Fintype.card V),
          C0 ^ 2 * V0c G d x * (((Real.sqrt d)⁻¹) ^ l * (1 + (l : ℝ)) ^ 5) :=
        Finset.sum_le_sum fun l _ => hterm l
    _ = C0 ^ 2 * V0c G d x *
          ∑ l ∈ range (Fintype.card V), ((Real.sqrt d)⁻¹) ^ l * (1 + (l : ℝ)) ^ 5 := by
        rw [← Finset.mul_sum]
    _ ≤ C0 ^ 2 * V0c G d x * ((20 : ℝ) ^ 5 * 14) :=
        mul_le_mul_of_nonneg_left (sum_inv_sqrt_poly_le hd _)
          (mul_nonneg (sq_nonneg C0) (hV0 x))
    _ = C0 ^ 2 * ((20 : ℝ) ^ 5 * 14) * V0c G d x := by ring

lemma cycleSum_le_cutCharge {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (y : V) :
    cycleSum G d y ≤ cutCharge G d y := by
  unfold cutCharge
  have h1 : 0 ≤ ∑' j : ℕ, ((1 + (j : ℝ)) ^ 6)⁻¹ * Walks.failProb G d j y :=
    tsum_nonneg fun j => mul_nonneg (by positivity)
      (Walks.failProb_nonneg (G := G) (by omega) hdeg j y)
  have h3 : 0 ≤ SCGen.degDefect G d y := degDefect_nonneg hdeg y
  linarith

lemma degDefect_le_cutCharge {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (y : V) :
    SCGen.degDefect G d y ≤ cutCharge G d y := by
  unfold cutCharge
  have h1 : 0 ≤ ∑' j : ℕ, ((1 + (j : ℝ)) ^ 6)⁻¹ * Walks.failProb G d j y :=
    tsum_nonneg fun j => mul_nonneg (by positivity)
      (Walks.failProb_nonneg (G := G) (by omega) hdeg j y)
  have h2 : 0 ≤ cycleSum G d y := SCPos0.cycleSum_nonneg G d y
  linarith

end series

end cut_raw_aux

/-- **[CUT-RAW]** (cuts.md:43–45). -/
theorem cut_raw_proof {d : ℕ} (hd : 2 ≤ d) (hgeom : CutRawGeomStmt d) (hmark : MarkMassStmt d)
    (h4c : P4ChargeStmt d) : CutRawStmt d := by
  obtain ⟨Cm, hCm, Hmark⟩ := hmark
  obtain ⟨Ch, -, H4c⟩ := h4c
  obtain ⟨C0, hC0, HV0⟩ := SCTransport.v0_bundle hd Ch
  have hC0_nn : 0 ≤ C0 := by linarith
  set S1 : ℝ := (20 : ℝ) ^ 5 * 14 with hS1
  refine ⟨⌈(Cm + 1) * C0 ^ 2 * S1⌉₊ + 2, fun V _ _ G _ hdeg x pre hpre n hn => ?_⟩
  obtain ⟨T, hcut, hgeo, hdep, hml⟩ := hgeom V G hdeg x pre hpre n hn
  refine ⟨T, hcut, hgeo, hdep, ?_⟩
  obtain ⟨hh, hG, -⟩ := H4c V G hdeg
  obtain ⟨h0a, h0b, -, hGV, -⟩ := HV0 V G hdeg (cutCharge G d) hh hG
  have hV0_nn : ∀ y, 0 ≤ V0c G d y := fun y => by
    have hcard : (0 : ℝ) < (Fintype.card V : ℝ) := by
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨y⟩
    exact le_trans (inv_pos.mpr hcard).le (h0a y).1
  -- Split `T.P` into marked leaves (`length < n`) and cap leaves (`length = n`).
  have hPsplit : ∑ γ ∈ T.P, ((d : ℝ)⁻¹) ^ (2 * γ.length) =
      (∑ γ ∈ T.P.filter (fun γ => γ.length < n), ((d : ℝ)⁻¹) ^ (2 * γ.length)) +
      ∑ γ ∈ T.P.filter (fun γ => γ.length = n), ((d : ℝ)⁻¹) ^ (2 * γ.length) := by
    have h := (Finset.sum_filter_add_sum_filter_not T.P (fun γ => γ.length < n)
      (fun γ => ((d : ℝ)⁻¹) ^ (2 * γ.length))).symm
    rw [h]
    congr 1
    refine Finset.sum_congr (Finset.filter_congr fun γ hγ => ?_) (fun _ _ => rfl)
    have hle := hdep.1 γ hγ
    omega
  -- 1. Marked leaves.
  have hM1 : ∑ γ ∈ T.P.filter (fun γ => γ.length < n), ((d : ℝ)⁻¹) ^ (2 * γ.length) ≤
      Cm * C0 ^ 2 * S1 * V0c G d x := by
    have h1 := cut_raw_aux.marked_mass_le hcut hml
    have h2 := Hmark V G hdeg x
    have hD : ∀ y, cycleSum G d y ≤ C0 * V0c G d y := fun y =>
      (cut_raw_aux.cycleSum_le_cutCharge G hd hdeg y).trans (h0b y).2
    have h3 := cut_raw_aux.green_series_le G hd hC0_nn (by positivity) le_rfl hD hGV hV0_nn x
    calc ∑ γ ∈ T.P.filter (fun γ => γ.length < n), ((d : ℝ)⁻¹) ^ (2 * γ.length)
        ≤ markMass G d x := h1
      _ ≤ Cm * ∑ l ∈ range (Fintype.card V), (Real.sqrt d)⁻¹ ^ l *
            ∑ y, Walks.greenLen G d l x y * cycleSum G d y := h2
      _ ≤ Cm * (C0 ^ 2 * S1 * V0c G d x) := mul_le_mul_of_nonneg_left h3 hCm
      _ = Cm * C0 ^ 2 * S1 * V0c G d x := by ring
  -- 2. Cap leaves.
  have hM2 : ∑ γ ∈ T.P.filter (fun γ => γ.length = n), ((d : ℝ)⁻¹) ^ (2 * γ.length) ≤
      2 * ((d : ℝ)⁻¹) ^ n :=
    cut_raw_aux.cap_mass_le hd hdeg hcut hn
  -- 3. Vacant leaves.
  have hM3 : ∑ γ ∈ T.S, (missing d pre T γ : ℝ) * ((d : ℝ)⁻¹) ^ (2 * (γ.length + 1)) ≤
      C0 ^ 2 * S1 * V0c G d x := by
    have h1 := cut_raw_aux.vacant_mass_le hd hdeg hpre hcut
    have hm : ∀ y, SCGen.degDefect G d y ≤ C0 * V0c G d y := fun y =>
      (cut_raw_aux.degDefect_le_cutCharge G hd hdeg y).trans (h0b y).2
    have hd_inv : (d : ℝ)⁻¹ ≤ (Real.sqrt d)⁻¹ := by
      have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
      have hsqrt_le : Real.sqrt d ≤ d :=
        Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
      exact inv_anti₀ (Real.sqrt_pos.2 (by positivity)) hsqrt_le
    exact h1.trans
      (cut_raw_aux.green_series_le G hd hC0_nn (by positivity) hd_inv hm hGV hV0_nn x)
  -- Combine.
  have hC_ge1 : (Cm + 1) * C0 ^ 2 * S1 ≤ ((⌈(Cm + 1) * C0 ^ 2 * S1⌉₊ + 2 : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.le_ceil ((Cm + 1) * C0 ^ 2 * S1)]
  have hC_ge2 : (2 : ℝ) ≤ ((⌈(Cm + 1) * C0 ^ 2 * S1⌉₊ + 2 : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.zero_le ⌈(Cm + 1) * C0 ^ 2 * S1⌉₊]
  unfold leafMass
  rw [hPsplit]
  have hV0x := hV0_nn x
  have hdn : 0 ≤ ((d : ℝ)⁻¹) ^ n := by positivity
  calc (∑ γ ∈ T.P.filter (fun γ => γ.length < n), ((d : ℝ)⁻¹) ^ (2 * γ.length)) +
          (∑ γ ∈ T.P.filter (fun γ => γ.length = n), ((d : ℝ)⁻¹) ^ (2 * γ.length)) +
          ∑ γ ∈ T.S, (missing d pre T γ : ℝ) * ((d : ℝ)⁻¹) ^ (2 * (γ.length + 1))
      ≤ Cm * C0 ^ 2 * S1 * V0c G d x + 2 * ((d : ℝ)⁻¹) ^ n + C0 ^ 2 * S1 * V0c G d x := by
        linarith
    _ = ((Cm + 1) * C0 ^ 2 * S1) * V0c G d x + 2 * ((d : ℝ)⁻¹) ^ n := by ring
    _ ≤ ((⌈(Cm + 1) * C0 ^ 2 * S1⌉₊ + 2 : ℕ) : ℝ) * V0c G d x +
          ((⌈(Cm + 1) * C0 ^ 2 * S1⌉₊ + 2 : ℕ) : ℝ) * ((d : ℝ)⁻¹) ^ n :=
        add_le_add (mul_le_mul_of_nonneg_right hC_ge1 hV0x) (mul_le_mul_of_nonneg_right hC_ge2 hdn)
    _ = ((⌈(Cm + 1) * C0 ^ 2 * S1⌉₊ + 2 : ℕ) : ℝ) * (V0c G d x + ((d : ℝ)⁻¹) ^ n) := by ring

end CritFPTAS.SCCutsPre.N

#print axioms CritFPTAS.SCCutsPre.N.cut_raw_proof
