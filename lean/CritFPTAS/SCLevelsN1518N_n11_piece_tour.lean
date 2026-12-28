import CritFPTAS.SCLevelsN1518Defs

/-!
# SC-LEVELS F3a/F3b node `n11_piece_tour` (`levels.md:183–185, 207`)

Proves `N11PieceTourStmt` verbatim as `CritFPTAS.SCLevelsN1518.N.n11_piece_tour_proof`.
Zero `sorry`, standard axioms only.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset Real

namespace CritFPTAS.SCLevelsN1518.N

open CritFPTAS.SCLevelsN1518

section EulerTour

/-- Removing a degree-1 leaf of a spanning tree of `H.induce C` leaves `C.erase v.1` connected. -/
private theorem isConn_erase_of_leaf {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (H : SimpleGraph Λ) {C : Finset Λ} (hC2 : 2 ≤ C.card)
    {T : SimpleGraph (C : Set Λ)} (hTle : T ≤ H.induce (C : Set Λ)) (hT : T.IsTree)
    {v : (C : Set Λ)} [Fintype (T.neighborSet v)] (hvdeg : T.degree v = 1) :
    isConn H (C.erase v.1) := by
  have hne : (C.erase v.1).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem v.2]
    omega
  refine ⟨hne, fun α hα β hβ => ?_⟩
  have hconn' : (T.induce ({v}ᶜ : Set (C : Set Λ))).Connected :=
    hT.connected.induce_compl_singleton_of_degree_eq_one hvdeg
  let φ : T.induce ({v}ᶜ : Set (C : Set Λ)) →g H.induce ((C.erase v.1 : Finset Λ) : Set Λ) :=
    { toFun := fun x => ⟨x.1.1, mem_erase.2 ⟨fun h => x.2 (Subtype.ext h), x.1.2⟩⟩
      map_rel' := fun hxy => hTle hxy }
  let a' : ({v}ᶜ : Set (C : Set Λ)) :=
    ⟨⟨α, (mem_erase.1 hα).2⟩, fun h => (mem_erase.1 hα).1 (congrArg Subtype.val h)⟩
  let b' : ({v}ᶜ : Set (C : Set Λ)) :=
    ⟨⟨β, (mem_erase.1 hβ).2⟩, fun h => (mem_erase.1 hβ).1 (congrArg Subtype.val h)⟩
  obtain ⟨p⟩ := hconn'.preconnected a' b'
  exact ⟨p.map φ⟩

/-- Every finite connected subset `C` containing `r` has a spanning-tree Euler tour of length
`2 * (C.card - 1)` starting at `r` and visiting every vertex of `C` (`levels.md:183, 207`). -/
private theorem exists_euler_tour {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (H : SimpleGraph Λ) :
    ∀ (n : ℕ) {C : Finset Λ}, C.card = n → isConn H C → ∀ {r : Λ}, r ∈ C →
      ∃ L : List Λ, L.length = 2 * (n - 1) + 1 ∧ L.head? = some r ∧
        L.IsChain H.Adj ∧ (∀ x ∈ L, x ∈ C) ∧ (∀ x ∈ C, x ∈ L) := by
  classical
  intro n
  induction n with
  | zero =>
    intro C hcard _ r hr
    exact absurd (Finset.card_pos.2 ⟨r, hr⟩) (by omega)
  | succ n ih =>
    intro C hcard hC r hr
    by_cases hn0 : n = 0
    · subst hn0
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hcard
      have hra : r = a := mem_singleton.1 hr
      subst hra
      exact ⟨[r], by simp, by simp, List.IsChain.singleton r,
        fun x hx => by simpa using hx, fun x hx => by simpa using hx⟩
    · have hC2 : 2 ≤ C.card := by omega
      have : Nonempty (C : Set Λ) := ⟨⟨r, hr⟩⟩
      have : Nontrivial (C : Set Λ) := by
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < C.card)
        exact ⟨⟨⟨a, ha⟩, ⟨b, hb⟩, fun h => hab (congrArg Subtype.val h)⟩⟩
      have hGconn : (H.induce (C : Set Λ)).Connected :=
        ⟨fun a b => hC.2 a.1 a.2 b.1 b.2⟩
      obtain ⟨T, hTle, hT⟩ := hGconn.exists_isTree_le
      obtain ⟨u, v, huv, hu_deg, hv_deg⟩ := hT.exists_ne_and_degree_eq_one
      obtain ⟨w, hwr, hw_deg⟩ : ∃ w : (C : Set Λ), w.1 ≠ r ∧ T.degree w = 1 := by
        by_cases hur : u.1 = r
        · refine ⟨v, fun hvr => huv (Subtype.ext (hur.trans hvr.symm)), hv_deg⟩
        · exact ⟨u, hur, hu_deg⟩
      obtain ⟨p, hwp, _⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.1 hw_deg
      have hpw_ne : p.1 ≠ w.1 := fun h => T.ne_of_adj hwp (Subtype.ext h.symm)
      have hpw_H : H.Adj p.1 w.1 := hTle hwp.symm
      set C' : Finset Λ := C.erase w.1
      have hC'card : C'.card = n := by
        rw [Finset.card_erase_of_mem w.2, hcard]; omega
      have hC'conn : isConn H C' := isConn_erase_of_leaf H hC2 hTle hT hw_deg
      have hr' : r ∈ C' := mem_erase.2 ⟨hwr.symm, hr⟩
      have hp' : p.1 ∈ C' := mem_erase.2 ⟨hpw_ne, p.2⟩
      obtain ⟨L', hL'len, hL'head, hL'chain, hL'sub, hL'cov⟩ := ih hC'card hC'conn hr'
      obtain ⟨L₁, L₂, hL'eq⟩ := List.append_of_mem (hL'cov p.1 hp')
      refine ⟨L₁ ++ p.1 :: w.1 :: p.1 :: L₂, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [List.length_append, List.length_cons] at hL'len ⊢
        rw [hL'eq] at hL'len
        simp only [List.length_append, List.length_cons] at hL'len
        omega
      · cases L₁ with
        | nil => simpa [hL'eq] using hL'head
        | cons a t => simpa [hL'eq] using hL'head
      · rw [hL'eq] at hL'chain
        have ⟨h1, h2⟩ := List.isChain_split.1 hL'chain
        exact List.isChain_append_cons_cons.2
          ⟨h1, hpw_H, List.isChain_cons_cons.2 ⟨hpw_H.symm, h2⟩⟩
      · intro x hx
        simp only [List.mem_append, List.mem_cons] at hx
        rcases hx with hx1 | rfl | rfl | rfl | hx2
        · exact erase_subset _ _ (hL'sub x (by rw [hL'eq]; simp [hx1]))
        · exact p.2
        · exact w.2
        · exact p.2
        · exact erase_subset _ _ (hL'sub x (by rw [hL'eq]; simp [hx2]))
      · intro x hx
        by_cases hxw : x = w.1
        · subst hxw; simp
        · have hxL' : x ∈ L' := hL'cov x (mem_erase.2 ⟨hxw, hx⟩)
          rw [hL'eq] at hxL'
          simp only [List.mem_append, List.mem_cons] at hxL' ⊢
          rcases hxL' with hx1 | rfl | hx2
          · exact Or.inl hx1
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inr (Or.inr hx2)))

end EulerTour

section ConnectedCount

/-- All `H`-walks of length `k` (vertex lists of length `k + 1`) ending at `α`. -/
private def walksTo {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (H : SimpleGraph Λ) [DecidableRel H.Adj] (α : Λ) : ℕ → Finset (List Λ)
  | 0 => {[α]}
  | k + 1 => (walksTo H α k).biUnion fun l =>
      match l with
      | [] => ∅
      | u :: _ => (H.neighborFinset u).image (fun v => v :: l)

private theorem card_walksTo_le {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (H : SimpleGraph Λ) [DecidableRel H.Adj] {Δ : ℕ} (hdeg : ∀ β, H.degree β ≤ Δ) (α : Λ) :
    ∀ k : ℕ, (walksTo H α k).card ≤ Δ ^ k
  | 0 => by simp [walksTo]
  | k + 1 => by
    unfold walksTo
    calc ((walksTo H α k).biUnion _).card
        ≤ ∑ l ∈ walksTo H α k, (match l with
            | [] => (∅ : Finset (List Λ))
            | u :: _ => (H.neighborFinset u).image (fun v => v :: l)).card := card_biUnion_le
      _ ≤ ∑ _l ∈ walksTo H α k, Δ := by
          refine sum_le_sum fun l _ => ?_
          cases l with
          | nil => simp
          | cons u t =>
            calc ((H.neighborFinset u).image (fun v => v :: u :: t)).card
                ≤ (H.neighborFinset u).card := card_image_le
              _ = H.degree u := SimpleGraph.card_neighborFinset_eq_degree H u
              _ ≤ Δ := hdeg u
      _ = (walksTo H α k).card * Δ := by simp
      _ ≤ Δ ^ k * Δ := Nat.mul_le_mul_right Δ (card_walksTo_le H hdeg α k)
      _ = Δ ^ (k + 1) := by rw [pow_succ]

private theorem mem_walksTo_of_isChain {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (H : SimpleGraph Λ) [DecidableRel H.Adj] (α : Λ) :
    ∀ (k : ℕ) (l : List Λ), l.length = k + 1 → l.getLast? = some α → l.IsChain H.Adj →
      l ∈ walksTo H α k
  | 0, l, hlen, hlast, _ => by
    cases l with
    | nil => simp at hlen
    | cons a t =>
      cases t with
      | nil =>
        have ha : a = α := by simpa using hlast
        subst ha
        simp [walksTo]
      | cons b t' => simp at hlen
  | k + 1, l, hlen, hlast, hchain => by
    cases l with
    | nil => simp at hlen
    | cons v t =>
      cases t with
      | nil => simp at hlen
      | cons u t' =>
        have ⟨hvu, hchain'⟩ := List.isChain_cons_cons.1 hchain
        have hlen' : (u :: t').length = k + 1 := by simpa using hlen
        have hlast' : (u :: t').getLast? = some α := by simpa using hlast
        have hmem' : u :: t' ∈ walksTo H α k :=
          mem_walksTo_of_isChain H α k (u :: t') hlen' hlast' hchain'
        unfold walksTo
        refine mem_biUnion.2 ⟨u :: t', hmem', mem_image.2 ⟨v, ?_, rfl⟩⟩
        exact (SimpleGraph.mem_neighborFinset H u v).2 hvu.symm

open Classical in
/-- Part (a) of `N11PieceTourStmt` (`levels.md:207`). -/
private theorem conn_card_bound {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (H : SimpleGraph Λ) [DecidableRel H.Adj] (Δ : ℕ) (hdeg : ∀ β, H.degree β ≤ Δ)
    (α : Λ) (n : ℕ) (hn : 1 ≤ n) :
    ((univ.filter (fun C : Finset Λ => isConn H C ∧ α ∈ C ∧ C.card = n)).card : ℝ) ≤
      (4 * ((Δ : ℝ) + 1)) ^ (2 * n) := by
  set S := univ.filter (fun C : Finset Λ => isConn H C ∧ α ∈ C ∧ C.card = n)
  have hsub : S ⊆ (walksTo H α (2 * (n - 1))).image List.toFinset := by
    intro C hC
    obtain ⟨hconn, hα, hcard⟩ := (mem_filter.1 hC).2
    obtain ⟨L, hLlen, hLhead, hLchain, hLsub, hLcov⟩ := exists_euler_tour H n hcard hconn hα
    have hL'mem : L.reverse ∈ walksTo H α (2 * (n - 1)) := by
      refine mem_walksTo_of_isChain H α (2 * (n - 1)) L.reverse ?_ ?_ ?_
      · simpa using hLlen
      · rw [List.getLast?_reverse]; exact hLhead
      · exact List.isChain_reverse.2 (hLchain.imp fun _ _ h => h.symm)
    refine mem_image.2 ⟨L.reverse, hL'mem, ?_⟩
    ext x
    simp only [List.mem_toFinset, List.mem_reverse]
    exact ⟨hLsub x, hLcov x⟩
  have hnat : S.card ≤ Δ ^ (2 * (n - 1)) :=
    (card_le_card hsub).trans (card_image_le.trans (card_walksTo_le H hdeg α (2 * (n - 1))))
  have hreal : (S.card : ℝ) ≤ (Δ : ℝ) ^ (2 * (n - 1)) := by exact_mod_cast hnat
  have hΔ0 : (0 : ℝ) ≤ (Δ : ℝ) := Nat.cast_nonneg Δ
  have hbase : (Δ : ℝ) ≤ 4 * ((Δ : ℝ) + 1) := by linarith
  have hge1 : (1 : ℝ) ≤ 4 * ((Δ : ℝ) + 1) := by linarith
  calc (S.card : ℝ)
      ≤ (Δ : ℝ) ^ (2 * (n - 1)) := hreal
    _ ≤ (4 * ((Δ : ℝ) + 1)) ^ (2 * (n - 1)) := pow_le_pow_left₀ hΔ0 hbase _
    _ ≤ (4 * ((Δ : ℝ) + 1)) ^ (2 * n) := pow_le_pow_right₀ hge1 (by omega)

end ConnectedCount

section PieceDecomp

/-- Constancy of `mR` across a connected subset when `mR` is constant across `H`-edges. -/
private theorem mR_eq_of_isConn {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    {H : SimpleGraph Λ} {mR : Λ → ℕ} (hmR : ∀ α β, H.Adj α β → mR α = mR β)
    {C : Finset Λ} (hC : isConn H C) {α β : Λ} (hα : α ∈ C) (hβ : β ∈ C) :
    mR β = mR α := by
  obtain ⟨p⟩ := hC.2 α hα β hβ
  suffices ∀ {u v : (C : Set Λ)}, (H.induce (C : Set Λ)).Walk u v → mR v.1 = mR u.1 from this p
  intro u v q
  induction q with
  | nil => rfl
  | @cons x y z hxy _ ih => exact ih.trans (hmR x.1 y.1 hxy).symm

/-- Every contiguous slice `(l.drop s).take k` of an `H`-chain is an `H`-chain. -/
private theorem isChain_take_drop {Λ : Type} {R : Λ → Λ → Prop}
    {l : List Λ} (hl : l.IsChain R) (s k : ℕ) : ((l.drop s).take k).IsChain R := by
  rw [List.isChain_iff_getElem] at hl ⊢
  intro i hi
  simp only [List.length_take, List.length_drop] at hi
  simp only [List.getElem_take, List.getElem_drop]
  have hsi : s + i + 1 < l.length := by omega
  have heq : s + (i + 1) = s + i + 1 := by omega
  simpa [heq] using hl (s + i) hsi

/-- Reachability inside `H.induce S` lifts to `H.induce T` for `S ⊆ T`. -/
private theorem reachable_induce_mono {Λ : Type} {H : SimpleGraph Λ}
    {S T : Finset Λ} (hST : S ⊆ T) {a b : Λ} (ha : a ∈ S) (hb : b ∈ S)
    (hr : (H.induce (S : Set Λ)).Reachable ⟨a, ha⟩ ⟨b, hb⟩) :
    (H.induce (T : Set Λ)).Reachable ⟨a, hST ha⟩ ⟨b, hST hb⟩ := by
  let φ : H.induce (S : Set Λ) →g H.induce (T : Set Λ) :=
    { toFun := fun x => ⟨x.1, hST x.2⟩
      map_rel' := fun h => h }
  obtain ⟨p⟩ := hr
  exact ⟨p.map φ⟩

/-- The vertex set of a nonempty `H`-chain is connected in `H`. -/
private theorem isConn_toFinset_of_isChain {Λ : Type} [DecidableEq Λ]
    (H : SimpleGraph Λ) :
    ∀ l : List Λ, l ≠ [] → l.IsChain H.Adj → isConn H l.toFinset
  | [], hne, _ => absurd rfl hne
  | [a], _, _ => by
    refine ⟨⟨a, by simp⟩, fun u hu v hv => ?_⟩
    have hua : u = a := by simpa using hu
    have hva : v = a := by simpa using hv
    subst hua; subst hva
    exact SimpleGraph.Reachable.refl _
  | a :: b :: t, _, hchain => by
    have ⟨hab, hchain'⟩ := List.isChain_cons_cons.1 hchain
    have hconn' := isConn_toFinset_of_isChain H (b :: t) (List.cons_ne_nil _ _) hchain'
    set S' := (b :: t).toFinset
    set S := (a :: b :: t).toFinset
    have hsub : S' ⊆ S := by
      intro x hx
      simp only [S', S, List.mem_toFinset, List.mem_cons] at hx ⊢
      exact Or.inr hx
    have hbS' : b ∈ S' := by simp [S']
    have haS : a ∈ S := by simp [S]
    have hbS : b ∈ S := hsub hbS'
    have hto_b : ∀ x (hx : x ∈ S), (H.induce (S : Set Λ)).Reachable ⟨x, hx⟩ ⟨b, hbS⟩ := by
      intro x hx
      have hx' : x = a ∨ x ∈ S' := by
        simpa [S, S', List.mem_toFinset] using hx
      rcases hx' with rfl | hxS'
      · exact SimpleGraph.Adj.reachable hab
      · exact reachable_induce_mono hsub hxS' hbS' (hconn'.2 x hxS' b hbS')
    exact ⟨⟨a, haS⟩, fun u hu v hv => (hto_b u hu).trans (hto_b v hv).symm⟩

/-- Single-component piece decomposition (`levels.md:183–185`): each contributing connected set `C`
with `mR ≤ |C|` is dominated by `16 * ∑_{I ∈ 𝒢} |I|` over good pieces `I ⊆ C`. -/
private theorem single_comp_good_pieces {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (H : SimpleGraph Λ) (mR : Λ → ℕ)
    (hmR : ∀ α β, H.Adj α β → mR α = mR β) (h1 : ∀ α, 1 ≤ mR α)
    (u : Λ → ℝ) (hu : ∀ α, 0 ≤ u α ∧ u α ≤ 1)
    {C : Finset Λ} (hC : isConn H C) (hmC : ∀ α ∈ C, mR α ≤ C.card) :
    ∃ 𝒢 : Finset (Finset Λ), (∀ I ∈ 𝒢, I ⊆ C ∧ IsGoodPiece H mR u I) ∧
      (C.card : ℝ) * (max ((∑ α ∈ C, u α) / (C.card : ℝ) - 1 / 4) 0) ^ 2 ≤
        16 * ∑ I ∈ 𝒢, (I.card : ℝ) := by
  classical
  have hCpos_nat : 0 < C.card := Finset.card_pos.2 hC.1
  have hCpos : (0 : ℝ) < (C.card : ℝ) := by exact_mod_cast hCpos_nat
  by_cases havg : (∑ α ∈ C, u α) / (C.card : ℝ) ≤ 1 / 4
  · refine ⟨∅, fun I hI => absurd hI (notMem_empty I), ?_⟩
    rw [max_eq_right (by linarith : (∑ α ∈ C, u α) / (C.card : ℝ) - 1 / 4 ≤ 0)]
    simp
  · replace havg : 1 / 4 < (∑ α ∈ C, u α) / (C.card : ℝ) := lt_of_not_ge havg
    -- Value of `C` is at most `|C|`, and positive vertices satisfy `|P_C| > |C| / 4`
    have hval_le : (C.card : ℝ) * (max ((∑ α ∈ C, u α) / (C.card : ℝ) - 1 / 4) 0) ^ 2 ≤
        (C.card : ℝ) := by
      have havg1 : (∑ α ∈ C, u α) / (C.card : ℝ) ≤ 1 := by
        rw [div_le_one hCpos]
        calc ∑ α ∈ C, u α ≤ ∑ _α ∈ C, (1 : ℝ) := sum_le_sum fun α _ => (hu α).2
          _ = (C.card : ℝ) := by simp
      have hm0 : 0 ≤ max ((∑ α ∈ C, u α) / (C.card : ℝ) - 1 / 4) 0 := le_max_right _ _
      have hm1 : max ((∑ α ∈ C, u α) / (C.card : ℝ) - 1 / 4) 0 ≤ 1 :=
        max_le (by linarith) zero_le_one
      have hsq : max ((∑ α ∈ C, u α) / (C.card : ℝ) - 1 / 4) 0 ^ 2 ≤ 1 := by nlinarith
      nlinarith
    set P_C := C.filter (fun α => 0 < u α)
    have hPC_gt : (C.card : ℝ) / 4 < (P_C.card : ℝ) := by
      have hsum_eq : ∑ α ∈ C, u α = ∑ α ∈ P_C, u α := by
        symm
        refine sum_subset (filter_subset _ _) fun α hα hnot => ?_
        have hle0 : u α ≤ 0 := not_lt.1 fun hpos => hnot (mem_filter.2 ⟨hα, hpos⟩)
        exact le_antisymm hle0 (hu α).1
      have hsum_le : ∑ α ∈ C, u α ≤ (P_C.card : ℝ) := by
        rw [hsum_eq]
        calc ∑ α ∈ P_C, u α ≤ ∑ _α ∈ P_C, (1 : ℝ) := sum_le_sum fun α _ => (hu α).2
          _ = (P_C.card : ℝ) := by simp
      rw [lt_div_iff₀ hCpos] at havg
      linarith
    obtain ⟨r, hr⟩ := hC.1
    set m : ℕ := mR r
    have hm_const : ∀ α ∈ C, mR α = m := fun α hα => mR_eq_of_isConn hmR hC hr hα
    have hm_le : m ≤ C.card := hmC r hr
    have hm_ge1 : 1 ≤ m := h1 r
    by_cases hm32 : m < 32
    · -- Short regime `m < 32`: `max 1 (m / 32) = 1`, singletons `{α}` for `α ∈ P_C` are good pieces
      refine ⟨P_C.image (fun α => ({α} : Finset Λ)), ?_, ?_⟩
      · intro I hI
        obtain ⟨α, hαP, rfl⟩ := mem_image.1 hI
        obtain ⟨hαC, huα⟩ := mem_filter.1 hαP
        refine ⟨singleton_subset_iff.2 hαC, ?_, ?_, ?_⟩
        · refine ⟨singleton_nonempty α, fun x hx y hy => ?_⟩
          have hx' : x = α := mem_singleton.1 hx
          have hy' : y = α := mem_singleton.1 hy
          subst hx'; subst hy'
          exact SimpleGraph.Reachable.refl _
        · intro β hβ
          rw [mem_singleton.1 hβ, hm_const α hαC]
          simp
        · intro β hβ
          rw [mem_singleton.1 hβ, hm_const α hαC]
          have hdiv0 : m / 32 = 0 := Nat.div_eq_of_lt hm32
          rw [hdiv0, max_eq_left (Nat.zero_le 1), Finset.one_le_card]
          exact ⟨α, mem_filter.2 ⟨mem_singleton_self α, huα⟩⟩
      · have hsum_single : ∑ I ∈ P_C.image (fun α => ({α} : Finset Λ)), (I.card : ℝ) =
            (P_C.card : ℝ) := by
          rw [sum_image (fun a _ b _ h => singleton_injective h)]
          simp
        rw [hsum_single]
        linarith
    · -- Regular regime `32 ≤ m`: split Euler tour of `C` into chunks of length `≤ m + 1`
      replace hm32 : 32 ≤ m := le_of_not_gt hm32
      obtain ⟨L, hLlen, _, hLchain, hLsub, hLcov⟩ := exists_euler_tour H C.card rfl hC hr
      set K : ℕ := (L.length + m) / (m + 1)
      let chunk : Fin K → List Λ := fun k => (L.drop (k.val * (m + 1))).take (m + 1)
      let I_of : Fin K → Finset Λ := fun k => (chunk k).toFinset
      have hm1_pos : 0 < m + 1 := Nat.succ_pos m
      have hK_lt : ∀ k : Fin K, k.val * (m + 1) < L.length := by
        intro k
        have h1 : k.val + 1 ≤ (L.length + m) / (m + 1) := k.isLt
        rw [Nat.le_div_iff_mul_le hm1_pos, Nat.add_mul, one_mul] at h1
        omega
      have hchunk_ne : ∀ k : Fin K, chunk k ≠ [] := by
        intro k
        have hlt := hK_lt k
        have hlen : 0 < (chunk k).length := by
          simp only [chunk, List.length_take, List.length_drop]
          omega
        exact List.ne_nil_of_length_pos hlen
      have hI_sub : ∀ k : Fin K, I_of k ⊆ C := by
        intro k x hx
        have hxm : x ∈ chunk k := List.mem_toFinset.1 hx
        exact hLsub x (List.mem_of_mem_drop (List.mem_of_mem_take hxm))
      have hI_conn : ∀ k : Fin K, isConn H (I_of k) := fun k =>
        isConn_toFinset_of_isChain H (chunk k) (hchunk_ne k)
          (isChain_take_drop hLchain (k.val * (m + 1)) (m + 1))
      have hI_card : ∀ k : Fin K, (I_of k).card ≤ m + 1 := fun k =>
        (List.toFinset_card_le _).trans (List.length_take_le _ _)
      -- Every vertex of `C` appears in some chunk `k : Fin K`
      have hcov_chunk : ∀ α ∈ C, ∃ k : Fin K, α ∈ I_of k := by
        intro α hα
        obtain ⟨i, hi, hLi⟩ := List.mem_iff_getElem.1 (hLcov α hα)
        have hdm : i / (m + 1) * (m + 1) + i % (m + 1) = i := by
          rw [mul_comm]; exact Nat.div_add_mod i (m + 1)
        have hmod : i % (m + 1) < m + 1 := Nat.mod_lt i hm1_pos
        have hklt : i / (m + 1) < K := by
          dsimp [K]
          have h1 : (i / (m + 1) + 1) * (m + 1) ≤ L.length + m := by
            rw [Nat.add_mul, one_mul]; omega
          exact (Nat.le_div_iff_mul_le hm1_pos).2 h1
        refine ⟨⟨i / (m + 1), hklt⟩, List.mem_toFinset.2 ?_⟩
        refine List.mem_iff_getElem.2 ⟨i % (m + 1), ?_, ?_⟩
        · simp only [chunk, List.length_take, List.length_drop]
          omega
        · simp only [chunk, List.getElem_take, List.getElem_drop]
          simpa [hdm] using hLi
      have hK_pos : 0 < K := by
        obtain ⟨k, _⟩ := hcov_chunk r hr
        exact Nat.pos_of_ne_zero (Fin.pos k |>.ne')
      -- Assign each `α ∈ P_C` to one chunk `f α` containing it
      let f : Λ → Fin K := fun α =>
        if h : α ∈ C then (hcov_chunk α h).choose else ⟨0, hK_pos⟩
      have hf_mem : ∀ α ∈ P_C, α ∈ I_of (f α) := by
        intro α hαP
        have hαC : α ∈ C := (mem_filter.1 hαP).1
        dsimp [f]
        rw [dif_pos hαC]
        exact (hcov_chunk α hαC).choose_spec
      let A : Fin K → Finset Λ := fun k => P_C.filter (fun α => f α = k)
      have hA_disj : ∀ k₁ k₂ : Fin K, k₁ ≠ k₂ → Disjoint (A k₁) (A k₂) := by
        intro k₁ k₂ hne
        rw [Finset.disjoint_left]
        intro α h1 h2
        exact hne ((mem_filter.1 h1).2.symm.trans (mem_filter.1 h2).2)
      have hA_sub_pos : ∀ k : Fin K, A k ⊆ (I_of k).filter (fun β => 0 < u β) := by
        intro k α hα
        obtain ⟨hαP, hfk⟩ := mem_filter.1 hα
        refine mem_filter.2 ⟨?_, (mem_filter.1 hαP).2⟩
        rw [← hfk]; exact hf_mem α hαP
      have hA_sub_I : ∀ k : Fin K, A k ⊆ I_of k := fun k =>
        (hA_sub_pos k).trans (filter_subset _ _)
      have hA_sum : ∑ k : Fin K, (A k).card = P_C.card := by
        rw [← card_biUnion (fun k₁ _ k₂ _ hne => hA_disj k₁ k₂ hne)]
        congr 1
        ext α
        simp only [mem_biUnion, mem_univ, true_and, A, mem_filter]
        exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨f α, h, rfl⟩⟩
      set K_good := (univ : Finset (Fin K)).filter (fun k => m / 32 ≤ (A k).card)
      set K_bad := (univ : Finset (Fin K)).filter (fun k => ¬ (m / 32 ≤ (A k).card))
      have hKm_le : K * m ≤ 3 * C.card := by
        have h1 : K * (m + 1) ≤ L.length + m := Nat.div_mul_le_self (L.length + m) (m + 1)
        have h2 : K * m ≤ K * (m + 1) := Nat.mul_le_mul_left K (Nat.le_succ m)
        omega
      have hbad_le : (∑ k ∈ K_bad, ((A k).card : ℝ)) ≤ (3 / 32 : ℝ) * (C.card : ℝ) := by
        have hbad_pt : ∀ k ∈ K_bad, ((A k).card : ℝ) ≤ (m : ℝ) / 32 := by
          intro k hk
          have hlt : (A k).card < m / 32 := not_le.1 (mem_filter.1 hk).2
          have hle1 : ((A k).card : ℝ) ≤ ((m / 32 : ℕ) : ℝ) := by exact_mod_cast hlt.le
          have hle2 : ((m / 32 : ℕ) : ℝ) ≤ (m : ℝ) / 32 := by
            rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 32)]
            exact_mod_cast Nat.div_mul_le_self m 32
          exact hle1.trans hle2
        calc ∑ k ∈ K_bad, ((A k).card : ℝ)
            ≤ ∑ _k ∈ K_bad, (m : ℝ) / 32 := sum_le_sum hbad_pt
          _ = (K_bad.card : ℝ) * ((m : ℝ) / 32) := by simp
          _ ≤ (K : ℝ) * ((m : ℝ) / 32) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have : K_bad.card ≤ K := by
                simpa using (card_le_univ K_bad)
              exact_mod_cast this
          _ = ((K * m : ℕ) : ℝ) / 32 := by push_cast; ring
          _ ≤ ((3 * C.card : ℕ) : ℝ) / 32 :=
              div_le_div_of_nonneg_right (by exact_mod_cast hKm_le) (by norm_num)
          _ = (3 / 32 : ℝ) * (C.card : ℝ) := by push_cast; ring
      have hgood_gt : (5 / 32 : ℝ) * (C.card : ℝ) < ∑ k ∈ K_good, ((A k).card : ℝ) := by
        have hpart : ∑ k ∈ K_good, ((A k).card : ℝ) + ∑ k ∈ K_bad, ((A k).card : ℝ) =
            (P_C.card : ℝ) := by
          rw [sum_filter_add_sum_filter_not, ← Nat.cast_sum, hA_sum]
        linarith
      -- Group good chunks by their vertex set `I_of k`
      set 𝒢 := K_good.image I_of
      refine ⟨𝒢, ?_, ?_⟩
      · intro I hI
        obtain ⟨k, hk, rfl⟩ := mem_image.1 hI
        refine ⟨hI_sub k, hI_conn k, ?_, ?_⟩
        · intro α hα
          rw [hm_const α (hI_sub k hα)]
          exact hI_card k
        · intro α hα
          rw [hm_const α (hI_sub k hα)]
          have hmax : max 1 (m / 32) = m / 32 := max_eq_right (by omega)
          rw [hmax]
          exact ((mem_filter.1 hk).2).trans (card_le_card (hA_sub_pos k))
      · have hfiber : ∑ k ∈ K_good, (A k).card ≤ ∑ I ∈ 𝒢, I.card := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := I_of) (fun k hk => mem_image_of_mem I_of hk)]
          refine sum_le_sum fun I _ => ?_
          set F := K_good.filter (fun k => I_of k = I)
          rw [← card_biUnion (fun k₁ _ k₂ _ hne => hA_disj k₁ k₂ hne)]
          refine card_le_card ?_
          intro α hα
          obtain ⟨k, hkF, hαA⟩ := mem_biUnion.1 hα
          rw [← (mem_filter.1 hkF).2]
          exact hA_sub_I k hαA
        have hfiber_real : ∑ k ∈ K_good, ((A k).card : ℝ) ≤ ∑ I ∈ 𝒢, (I.card : ℝ) := by
          exact_mod_cast hfiber
        linarith

open Classical in
/-- Part (b) of `N11PieceTourStmt` (`levels.md:183–185`). -/
private theorem dFunc_le_good_pieces {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (H : SimpleGraph Λ) (mR : Λ → ℕ)
    (hmR : ∀ α β, H.Adj α β → mR α = mR β) (h1 : ∀ α, 1 ≤ mR α)
    (u : Λ → ℝ) (hu : ∀ α, 0 ≤ u α ∧ u α ≤ 1) :
    dFunc H mR u ≤ 16 * ∑ I ∈ univ.filter (IsGoodPiece H mR u), (I.card : ℝ) := by
  obtain ⟨𝒞, h𝒞mem, h𝒞max⟩ :=
    Finset.exists_mem_eq_sup' ⟨∅, mem_filter.2 ⟨mem_univ _, validColl_empty H mR⟩⟩ (collVal u)
  have hV : ValidColl H mR 𝒞 := (mem_filter.1 h𝒞mem).2
  let 𝒢 : Finset Λ → Finset (Finset Λ) := fun C =>
    if h : C ∈ 𝒞 then
      (single_comp_good_pieces H mR hmR h1 u hu (hV.1 C h).1 (hV.1 C h).2).choose
    else ∅
  have h𝒢_spec : ∀ C (h : C ∈ 𝒞),
      (∀ I ∈ 𝒢 C, I ⊆ C ∧ IsGoodPiece H mR u I) ∧
      (C.card : ℝ) * (max ((∑ α ∈ C, u α) / (C.card : ℝ) - 1 / 4) 0) ^ 2 ≤
        16 * ∑ I ∈ 𝒢 C, (I.card : ℝ) := by
    intro C h
    dsimp [𝒢]
    rw [dif_pos h]
    exact (single_comp_good_pieces H mR hmR h1 u hu (hV.1 C h).1 (hV.1 C h).2).choose_spec
  have h𝒢_disj : ∀ C₁ ∈ 𝒞, ∀ C₂ ∈ 𝒞, C₁ ≠ C₂ → Disjoint (𝒢 C₁) (𝒢 C₂) := by
    intro C₁ h1' C₂ h2' hne
    rw [Finset.disjoint_left]
    intro I hI1 hI2
    have hspec1 := (h𝒢_spec C₁ h1').1 I hI1
    have hspec2 := (h𝒢_spec C₂ h2').1 I hI2
    obtain ⟨α, hαI⟩ := hspec1.2.1.1
    exact Finset.disjoint_left.1 (hV.2 C₁ h1' C₂ h2' hne) (hspec1.1 hαI) (hspec2.1 hαI)
  have h𝒢_sub : 𝒞.biUnion 𝒢 ⊆ univ.filter (IsGoodPiece H mR u) := by
    intro I hI
    obtain ⟨C, hC, hIC⟩ := mem_biUnion.1 hI
    exact mem_filter.2 ⟨mem_univ _, ((h𝒢_spec C hC).1 I hIC).2⟩
  unfold dFunc
  rw [h𝒞max]
  unfold collVal
  calc ∑ C ∈ 𝒞, (C.card : ℝ) * (max ((∑ α ∈ C, u α) / (C.card : ℝ) - 1 / 4) 0) ^ 2
      ≤ ∑ C ∈ 𝒞, 16 * ∑ I ∈ 𝒢 C, (I.card : ℝ) :=
        sum_le_sum fun C hC => (h𝒢_spec C hC).2
    _ = 16 * ∑ C ∈ 𝒞, ∑ I ∈ 𝒢 C, (I.card : ℝ) := by rw [← mul_sum]
    _ = 16 * ∑ I ∈ 𝒞.biUnion 𝒢, (I.card : ℝ) := by
        rw [sum_biUnion (fun C₁ h1' C₂ h2' hne => h𝒢_disj C₁ h1' C₂ h2' hne)]
    _ ≤ 16 * ∑ I ∈ univ.filter (IsGoodPiece H mR u), (I.card : ℝ) :=
        mul_le_mul_of_nonneg_left
          (sum_le_sum_of_subset_of_nonneg h𝒢_sub fun _ _ _ => Nat.cast_nonneg _) (by norm_num)

end PieceDecomp

/-- **Node 4 (`n11_piece_tour`) proved** (`levels.md:183–185, 207`): spanning-tree connected-set
enumeration and pointwise piece decomposition for `𝒟(u)`. -/
theorem n11_piece_tour_proof : N11PieceTourStmt :=
  ⟨fun H _ Δ hdeg α n hn => conn_card_bound H Δ hdeg α n hn,
   fun H mR hmR h1 u hu => dFunc_le_good_pieces H mR hmR h1 u hu⟩

end CritFPTAS.SCLevelsN1518.N
