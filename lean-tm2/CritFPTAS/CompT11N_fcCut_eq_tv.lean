import CritFPTAS.CompT11N_cut_realize
import CritFPTAS.SCCutsPreFinal
import CritFPTAS.SCHeatFinal

/-!
# COMP-T11 node proof: `fcCut_eq_tv` (`CompT11Nodes.lean:71`)

Proof of the frozen node statement `CompT11.N.fcCut_eq_tv`, verbatim, as
`CompT11.N.fcCut_eq_tv_proof` (sources `cuts.md:17`, `projection.md:15–19`, `heat.md` §4). Imports
`CompT11N_cut_realize` (sorry-free) and root modules only.

1. **Vacant predecessor = zero activity** (`condE_insert_vacant_t11`): conditioning the critical law on
   `σ_u = 0` and `σ_B` is conditioning the law with activity `0` at `u` on `σ_B`.
2. **Graph–tree bridge** (root `SCCutsPre.cut_markov`, CUT-MARKOV): that conditional root occupancy is
   the pinned tree prediction `SCHeat.predObs`, i.e. the root message of the pinned free sites
   (`predObs_root_t11`).
3. **Tree recursion** (root `SCHeat.tree_rec`) against `Bridge.val` on the layout tree, by induction
   on the fuel; the `d+1` word slots and the `d` tree slots are matched by `slotOf`
   (`prod_slot_t11`, complete by `kids_le_proof`).

Reused: `SCCutsPre.{cut_markov, condE, Mcut, rowObs}`, `SCHeat.{tree_rec, predObs, pinS, occMsg,
marg, hcE, linObs, subtree}`, `SCRP.parOcc`, `SC.Proj.Bridge.{val, occ}`, `SCProb.{hcMu, hcWeight}`,
`CompT11.N.{kids_le_proof, wordOf_append_t11}`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.CompT11.N

open Finset CritFPTAS.Probe2Layout CritFPTAS.Probe2Layout.PTree CritFPTAS.SC.Proj
open CritFPTAS.SCCutsPre (Cut)
open CritFPTAS.CompT11

variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}

/-! ## 1. Conditioning on a vacant predecessor -/

theorem hcWeight_update_zero_t11 (G : SimpleGraph V) [DecidableRel G.Adj] (lam : V → ℝ) (u : V)
    (τ : V → Bool) :
    SCProb.hcWeight G (Function.update lam u 0) τ = if τ u then 0 else SCProb.hcWeight G lam τ := by
  unfold SCProb.hcWeight
  by_cases hu : τ u = true
  · rw [if_pos hu]
    split_ifs with h
    · exact Finset.prod_eq_zero ((mem_occSet_t11 τ u).2 hu) (by simp)
    · rfl
  · rw [if_neg hu]
    split_ifs with h
    · refine Finset.prod_congr rfl fun z hz => ?_
      have hzu : z ≠ u := by
        rintro rfl
        exact hu ((mem_occSet_t11 τ z).1 hz)
      rw [Function.update_of_ne hzu]
    · rfl

theorem hcWeight_nonneg_t11 (G : SimpleGraph V) [DecidableRel G.Adj] {lam : V → ℝ}
    (hlam : ∀ v, 0 ≤ lam v) (τ : V → Bool) : 0 ≤ SCProb.hcWeight G lam τ := by
  unfold SCProb.hcWeight
  split_ifs
  · exact Finset.prod_nonneg fun z _ => hlam z
  · exact le_rfl

theorem hcZ_pos_t11 (G : SimpleGraph V) [DecidableRel G.Adj] {lam : V → ℝ}
    (hlam : ∀ v, 0 ≤ lam v) : 0 < ∑ τ, SCProb.hcWeight G lam τ := by
  have h0 : SCProb.hcWeight G lam (fun _ => false) = 1 := by
    have he : SCProb.occSet (fun _ : V => false) = ∅ := by
      ext z; simp [mem_occSet_t11]
    unfold SCProb.hcWeight
    rw [he, if_pos (by intro a ha; simp at ha), Finset.prod_empty]
  calc (0 : ℝ) < 1 := one_pos
    _ = SCProb.hcWeight G lam (fun _ => false) := h0.symm
    _ ≤ ∑ τ, SCProb.hcWeight G lam τ :=
        Finset.single_le_sum (fun τ _ => hcWeight_nonneg_t11 G hlam τ) (Finset.mem_univ _)

private theorem sum_ite_div_t11 (C : (V → Bool) → Prop) [DecidablePred C] (a : (V → Bool) → ℝ)
    (Z0 : ℝ) : (∑ τ, if C τ then a τ / Z0 else 0) = (∑ τ, if C τ then a τ else 0) / Z0 := by
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun τ _ => by split_ifs <;> simp

/-- **Conditioning on `σ_u = 0` is the law with activity `0` at `u`.** -/
theorem condE_insert_vacant_t11 (G : SimpleGraph V) [DecidableRel G.Adj] (lam : V → ℝ)
    (hlam : ∀ v, 0 ≤ lam v) (u : V) (B : Finset V) (f : (V → Bool) → ℝ) (σ : V → Bool)
    (hσu : σ u = false) :
    SCCutsPre.condE (SCProb.hcMu G lam) (insert u B) f σ =
      SCCutsPre.condE (SCProb.hcMu G (Function.update lam u 0)) B f σ := by
  have hlam' : ∀ v, 0 ≤ Function.update lam u 0 v := by
    intro v
    by_cases h : v = u
    · subst h; simp
    · rw [Function.update_of_ne h]; exact hlam v
  have hZ := hcZ_pos_t11 G hlam
  have hZ' := hcZ_pos_t11 G hlam'
  have key : ∀ (g : (V → Bool) → ℝ) (τ : V → Bool),
      (if (∀ z ∈ B, τ z = σ z) then SCProb.hcWeight G (Function.update lam u 0) τ * g τ else 0) =
        (if (∀ z ∈ insert u B, τ z = σ z) then SCProb.hcWeight G lam τ * g τ else 0) := by
    intro g τ
    rw [hcWeight_update_zero_t11]
    by_cases hu : τ u = true
    · have hn : ¬ (∀ z ∈ insert u B, τ z = σ z) := fun h => by
        have := h u (Finset.mem_insert_self _ _)
        rw [hu, hσu] at this
        exact Bool.noConfusion this
      rw [if_neg hn, if_pos hu]
      split_ifs <;> simp
    · have hu' : τ u = false := by simpa using hu
      have hiff : (∀ z ∈ insert u B, τ z = σ z) ↔ (∀ z ∈ B, τ z = σ z) := by
        constructor
        · intro h z hz; exact h z (Finset.mem_insert_of_mem hz)
        · intro h z hz
          rcases Finset.mem_insert.1 hz with rfl | hz
          · rw [hu', hσu]
          · exact h z hz
      rw [if_neg hu]
      by_cases hB : ∀ z ∈ B, τ z = σ z
      · rw [if_pos hB, if_pos (hiff.2 hB)]
      · rw [if_neg hB, if_neg (fun h => hB (hiff.1 h))]
  have key1 : ∀ τ : V → Bool,
      (if (∀ z ∈ B, τ z = σ z) then SCProb.hcWeight G (Function.update lam u 0) τ else 0) =
        (if (∀ z ∈ insert u B, τ z = σ z) then SCProb.hcWeight G lam τ else 0) := by
    intro τ
    have := key (fun _ => 1) τ
    simpa only [mul_one] using this
  unfold SCCutsPre.condE SCProb.hcMu
  simp only [div_mul_eq_mul_div]
  rw [sum_ite_div_t11, sum_ite_div_t11, sum_ite_div_t11, sum_ite_div_t11,
    div_div_div_cancel_right₀ hZ.ne', div_div_div_cancel_right₀ hZ'.ne']
  rw [Finset.sum_congr rfl fun τ _ => key f τ, Finset.sum_congr rfl fun τ _ => key1 τ]

/-! ## 2. The graph–tree bridge -/

/-- The root prediction is the root message of the pinned free sites. -/
theorem predObs_root_t11 {α : Type*} [Fintype α] [DecidableEq α] (S P : Finset (List α))
    {Z : Type*} (lab : List α → Z) (lam : List α → ℝ) (τ : Z → Bool) :
    SCHeat.predObs S P lab lam τ 1 (fun _ => 0) =
      SCHeat.occMsg (SCHeat.pinS S P lab τ) lam [] := by
  unfold SCHeat.predObs SCHeat.occMsg SCHeat.marg
  have hsub : SCHeat.subtree (SCHeat.pinS S P lab τ) [] = SCHeat.pinS S P lab τ := by
    unfold SCHeat.subtree
    exact Finset.filter_true_of_mem fun γ _ => List.nil_prefix
  rw [hsub]
  congr 1
  funext J
  simp [SCHeat.linObs]

/-- **The forecast is the root message** of the pinned interior (activity `λ_c` on the interior). -/
theorem fcCut_eq_occMsg_t11 (hd : 2 ≤ n + 1) (G : SimpleGraph V) [DecidableRel G.Adj] {u x : V}
    {T : Cut V (n + 1)} (hcut : SCCutsPre.IsCut G (n + 1) x (some u) T) (σ : V → Bool)
    (hσ : 0 < SCCutsPre.muC G (n + 1) σ) (hσu : σ u = false) :
    SCLevels.fcCut G (n + 1) u T σ =
      SCHeat.occMsg (SCHeat.pinS T.S T.P T.lab σ)
        (fun γ => Function.update (fun _ : V => lamc (n + 1)) u 0 (T.lab γ)) [] := by
  have hlam : ∀ v : V, 0 ≤ (fun _ : V => lamc (n + 1)) v := fun _ => (lamc_pos hd).le
  set lam' := Function.update (fun _ : V => lamc (n + 1)) u 0 with hlam'def
  have hlam' : ∀ v, 0 ≤ lam' v := by
    intro v
    by_cases h : v = u
    · subst h; simp [hlam'def]
    · rw [hlam'def, Function.update_of_ne h]; exact hlam v
  have hupd : Function.update σ u false = σ := by
    rw [← hσu]; exact Function.update_eq_self u σ
  unfold SCLevels.fcCut SCCutsPre.muC
  rw [hupd, condE_insert_vacant_t11 G _ hlam u _ _ σ hσu, ← hlam'def]
  -- positivity of the boundary fibre under the vacant-`u` law
  have hZ := hcZ_pos_t11 G hlam
  have hZ' := hcZ_pos_t11 G hlam'
  have hW : 0 < SCProb.hcWeight G (fun _ => lamc (n + 1)) σ := by
    have h := hσ
    unfold SCCutsPre.muC SCProb.hcMu at h
    exact (div_pos_iff_of_pos_right hZ).1 h
  have hσ' : 0 < SCProb.hcMu G lam' σ := by
    unfold SCProb.hcMu
    rw [hlam'def, hcWeight_update_zero_t11, if_neg (by simp [hσu])]
    exact div_pos hW hZ'
  have hfib : 0 < ∑ τ, (if (∀ z ∈ SCCutsPre.bdry (n + 1) T, τ z = σ z) then
      SCProb.hcMu G lam' τ else 0) := by
    have hnn : ∀ τ ∈ (univ : Finset (V → Bool)), 0 ≤ (if (∀ z ∈ SCCutsPre.bdry (n + 1) T,
        τ z = σ z) then SCProb.hcMu G lam' τ else 0) := by
      intro τ _
      split_ifs
      · unfold SCProb.hcMu; exact div_nonneg (hcWeight_nonneg_t11 G hlam' τ) hZ'.le
      · exact le_rfl
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum hnn (Finset.mem_univ σ))
    rw [if_pos (fun z _ => rfl)]
    exact hσ'
  have hCM := SCCutsPre.cut_markov hd V G lam' hlam' x (some u) T hcut
    (fun γ hγ => by
      rw [hlam'def, Function.update_of_ne (hcut.pre_out u rfl γ hγ)]
      exact lamc_pos hd)
    (fun b hb => by
      obtain rfl := Option.some.inj hb
      simp [hlam'def])
    0 1 (fun _ => 0) (fun k hk => absurd rfl hk) σ hfib
  have hrow : SCCutsPre.rowObs T 0 1 (fun _ => 0) = SCCutsPre.occB (T.lab []) := by
    funext τ
    simp [SCCutsPre.rowObs]
  unfold SCCutsPre.Mcut at hCM
  rw [hrow, zero_add, predObs_root_t11] at hCM
  exact hCM

/-! ## 3. Tree recursion against the forward value -/

/-- **Slot reindexing of products**: the `d` tree slots enumerate the used word slots. -/
theorem prod_slot_t11 (T : Cut V (n + 1)) (γ : List (Fin (n + 1 + 1)))
    (hlen : (usedL T γ).length ≤ n + 1) (g : Fin (n + 1 + 1) → ℝ)
    (hg : ∀ i, γ ++ [i] ∉ T.S ∪ T.P → g i = 1) :
    ∏ j : Fin (n + 1), (slotOf T γ j).elim 1 g = ∏ i, g i := by
  have hsome : ∀ j : Fin (n + 1), (slotOf T γ j).elim 1 g ≠ 1 → (slotOf T γ j).isSome := by
    intro j hj
    rw [Option.isSome_iff_ne_none]
    intro h
    rw [h] at hj
    exact hj rfl
  refine Finset.prod_bij_ne_one (fun j _ hj => (slotOf T γ j).get (hsome j hj))
    (fun _ _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro j₁ _ h₁ j₂ _ h₂ h
    have e₁ := Option.eq_some_of_isSome (hsome j₁ h₁)
    have e₂ := Option.eq_some_of_isSome (hsome j₂ h₂)
    rw [← h] at e₂
    exact slotOf_inj_t11 T e₁ e₂
  · intro i _ hi
    have hmem : γ ++ [i] ∈ T.S ∪ T.P := by
      by_contra hc
      exact hi (hg i hc)
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.1 ((mem_usedL_t11 T).2 hmem)
    have hs : slotOf T γ ⟨idx, by omega⟩ = some i := by
      unfold slotOf
      rw [List.getElem?_eq_getElem hidx, hget]
    have hne : (slotOf T γ ⟨idx, by omega⟩).elim 1 g ≠ 1 := by rw [hs]; exact hi
    refine ⟨⟨idx, by omega⟩, Finset.mem_univ _, hne, ?_⟩
    simp [hs]
  · intro j _ hj
    have e := Option.eq_some_of_isSome (hsome j hj)
    conv_lhs => rw [e]
    rfl

/-- The local pin spins below the word `γ`. -/
def rhoT11 (T : Cut V (n + 1)) (σ : V → Bool) (γ : List (Fin (n + 1 + 1))) : Pos n → ℝ :=
  sp (pullS (fun δ => (wordOf T γ δ).map T.lab) (SCProb.occSet σ))

theorem rhoT11_cons (T : Cut V (n + 1)) (σ : V → Bool) {γ : List (Fin (n + 1 + 1))}
    {j : Fin (n + 1)} {i : Fin (n + 1 + 1)} (hs : slotOf T γ j = some i) :
    (fun δ => rhoT11 T σ γ (j :: δ)) = rhoT11 T σ (γ ++ [i]) := by
  funext δ
  unfold rhoT11 sp pullS
  simp only [wordOf_cons_t11, hs, Option.bind_some]

theorem rhoT11_nil (T : Cut V (n + 1)) (σ : V → Bool) (γ : List (Fin (n + 1 + 1))) :
    rhoT11 T σ γ [] = if σ (T.lab γ) then 1 else 0 := by
  unfold rhoT11 sp pullS bv
  simp [show wordOf T γ [] = some γ from rfl, mem_occSet_t11]

theorem rhoT11_none (T : Cut V (n + 1)) (σ : V → Bool) {γ : List (Fin (n + 1 + 1))}
    {j : Fin (n + 1)} (hs : slotOf T γ j = none) : rhoT11 T σ γ [j] = 0 := by
  unfold rhoT11 sp pullS bv
  simp [wordOf_cons_t11, hs]

/-- **The induction**: below every interior word the forward value is the message of the pinned
interior. -/
theorem val_treeOf_t11 (hd : 2 ≤ n + 1) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ n + 1 + 1) {u x : V} {T : Cut V (n + 1)} (hux : G.Adj u x)
    (hcut : SCCutsPre.IsCut G (n + 1) x (some u) T) (σ : V → Bool) (F : ℕ)
    (hF : ∀ γ ∈ T.S, γ.length < F) :
    ∀ (f : ℕ) (γ : List (Fin (n + 1 + 1))), γ ∈ T.S → f + γ.length = F →
      Bridge.val (treeOf T f γ) (rhoT11 T σ γ) =
        SCHeat.occMsg (SCHeat.pinS T.S T.P T.lab σ)
          (fun γ => Function.update (fun _ : V => lamc (n + 1)) u 0 (T.lab γ)) γ
  | 0, γ, hγ, hf => by
      have := hF γ hγ
      omega
  | f + 1, γ, hγ, hf => by
      set S' := SCHeat.pinS T.S T.P T.lab σ with hS'
      set lamγ := fun γ : List (Fin (n + 1 + 1)) =>
        Function.update (fun _ : V => lamc (n + 1)) u 0 (T.lab γ) with hlamγ
      have hlamγ0 : ∀ v ∈ S', 0 ≤ lamγ v := by
        intro v _
        by_cases h : T.lab v = u
        · simp [hlamγ, h]
        · simp only [hlamγ, Function.update_of_ne h]; exact (lamc_pos hd).le
      have hS'S : ∀ {γ'}, γ' ∈ S' → γ' ∈ T.S := fun h => (Finset.mem_filter.1 h).1
      have hmsg0 : ∀ γ', γ' ∉ T.S → SCHeat.occMsg S' lamγ γ' = 0 := by
        intro γ' h
        rw [SCHeat.tree_rec S' lamγ hlamγ0 γ', if_neg (fun h' => h (hS'S h'))]
      -- the children of the layout node
      have hc : treeOf T (f + 1) γ =
          node (fun j => (slotOf T γ j).elim leaf (fun i => treeOf T f (γ ++ [i]))) := by
        simp only [treeOf, hγ, ↓reduceIte]
        congr 1
        funext j
        cases slotOf T γ j <;> rfl
      have hchild : ∀ j : Fin (n + 1),
          Bridge.val ((slotOf T γ j).elim leaf (fun i => treeOf T f (γ ++ [i])))
              (fun δ => rhoT11 T σ γ (j :: δ)) =
            (slotOf T γ j).elim 0 (fun i => if γ ++ [i] ∈ T.S then SCHeat.occMsg S' lamγ (γ ++ [i])
              else if σ (T.lab (γ ++ [i])) then 1 else 0) := by
        intro j
        cases hs : slotOf T γ j with
        | none => exact rhoT11_none T σ hs
        | some i =>
          simp only [Option.elim_some]
          rw [rhoT11_cons T σ hs]
          by_cases hS : γ ++ [i] ∈ T.S
          · rw [if_pos hS]
            exact val_treeOf_t11 hd G hdeg hux hcut σ F hF f (γ ++ [i]) hS (by simp; omega)
          · rw [if_neg hS, treeOf_not_mem_t11 T hS f]
            exact rhoT11_nil T σ (γ ++ [i])
      rw [hc]
      simp only [Bridge.val]
      rw [SCHeat.tree_rec S' lamγ hlamγ0 γ]
      have hfwd : ∀ q : Fin (n + 1) → ℝ, SCAng.fwdV (lamc (n + 1)) q =
          lamc (n + 1) * (∏ j, (1 - q j)) / (1 + lamc (n + 1) * ∏ j, (1 - q j)) := fun _ => rfl
      rw [hfwd]
      simp only [hchild]
      by_cases hγ' : γ ∈ S'
      · rw [if_pos hγ']
        have hlγ : lamγ γ = lamc (n + 1) := by
          simp only [hlamγ, Function.update_of_ne (hcut.pre_out u rfl γ hγ)]
        have hprod : ∏ j : Fin (n + 1), (1 - (slotOf T γ j).elim 0 (fun i =>
              if γ ++ [i] ∈ T.S then SCHeat.occMsg S' lamγ (γ ++ [i])
              else if σ (T.lab (γ ++ [i])) then 1 else 0)) =
            ∏ i, (1 - SCHeat.occMsg S' lamγ (γ ++ [i])) := by
          rw [← prod_slot_t11 T γ (kids_le_proof G hdeg hux hcut hγ)
            (fun i => 1 - SCHeat.occMsg S' lamγ (γ ++ [i]))
            (fun i hi => by rw [hmsg0 _ (fun h => hi (Finset.mem_union_left _ h))]; ring)]
          refine Finset.prod_congr rfl fun j _ => ?_
          cases hs : slotOf T γ j with
          | none => simp
          | some i =>
            simp only [Option.elim_some]
            by_cases hS : γ ++ [i] ∈ T.S
            · rw [if_pos hS]
            · rw [if_neg hS, hmsg0 _ hS]
              have hP : γ ++ [i] ∈ T.P := by
                rcases Finset.mem_union.1 (slotOf_mem_t11 T hs) with h | h
                · exact absurd h hS
                · exact h
              have hvac : σ (T.lab (γ ++ [i])) = false :=
                (Finset.mem_filter.1 hγ').2 (γ ++ [i]) hP List.dropLast_concat
              rw [hvac]
              simp
        rw [hprod, hlγ]
        rfl
      · rw [if_neg hγ']
        -- an occupied pin below `γ` forces the value `0`
        have hocc : ∃ γp ∈ T.P, γp.dropLast = γ ∧ σ (T.lab γp) = true := by
          by_contra hc
          apply hγ'
          refine Finset.mem_filter.2 ⟨hγ, fun γp hγp hdl => ?_⟩
          by_contra h
          exact hc ⟨γp, hγp, hdl, by simpa using h⟩
        obtain ⟨γp, hγp, hdl, hσp⟩ := hocc
        have hγpne : γp ≠ [] := by
          rintro rfl
          exact Finset.disjoint_left.1 hcut.disj hcut.root_mem hγp
        have hsplit := List.dropLast_append_getLast hγpne
        rw [hdl] at hsplit
        set i := γp.getLast hγpne
        have hmem : γ ++ [i] ∈ T.S ∪ T.P := by rw [hsplit]; exact Finset.mem_union_right _ hγp
        obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.1 ((mem_usedL_t11 T).2 hmem)
        have hle := kids_le_proof G hdeg hux hcut hγ
        have hs : slotOf T γ ⟨idx, by omega⟩ = some i := by
          unfold slotOf
          rw [List.getElem?_eq_getElem hidx, hget]
        have hnS : γ ++ [i] ∉ T.S := by
          rw [hsplit]
          exact Finset.disjoint_right.1 hcut.disj hγp
        have hzero : ∏ j : Fin (n + 1), (1 - (slotOf T γ j).elim 0 (fun i =>
              if γ ++ [i] ∈ T.S then SCHeat.occMsg S' lamγ (γ ++ [i])
              else if σ (T.lab (γ ++ [i])) then 1 else 0)) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ ⟨idx, by omega⟩) ?_
          rw [hs, Option.elim_some, if_neg hnS, hsplit, hσp]
          simp
        rw [hzero]
        simp

/-- **Node FC-TV**, frozen statement `CompT11Nodes.lean:71`. -/
theorem fcCut_eq_tv_proof (hd : 2 ≤ n + 1) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ n + 1 + 1) {u x : V} {T : Cut V (n + 1)} (hux : G.Adj u x)
    (hcut : SCCutsPre.IsCut G (n + 1) x (some u) T) (σ : V → Bool)
    (hσ : 0 < SCCutsPre.muC G (n + 1) σ) (hσu : σ u = false) :
    SCLevels.fcCut G (n + 1) u T σ = tv (layT T) (pullS (layLab T) (SCProb.occSet σ)) [] := by
  rw [fcCut_eq_occMsg_t11 hd G hcut σ hσ hσu]
  have h := val_treeOf_t11 hd G hdeg hux hcut σ (T.S.sup List.length + 1)
    (fun γ hγ => Nat.lt_succ_of_le (Finset.le_sup (f := List.length) hγ))
    (T.S.sup List.length + 1) [] hcut.root_mem (by simp)
  rw [← h]
  unfold tv Bridge.occ
  rw [sub_nil]
  rfl

end CritFPTAS.CompT11.N
