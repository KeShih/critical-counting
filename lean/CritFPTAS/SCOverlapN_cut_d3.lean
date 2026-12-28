import CritFPTAS.SCOverlapAsm
import CritFPTAS.SCHeatFinal
import CritFPTAS.SCCutsPreLemmas
import CritFPTAS.SCCutsPreN_p9_norm
import CritFPTAS.SCPositiveN_nl_red

/-!
# SC-OVERLAP node `N.cut_d3`: proof of frozen `CutD3Stmt` (`overlap.md:66–67`, `C3-overlap.md` Lemma F + C)

Proves `N.cut_d3_proof : CutD3Stmt d` from `SCCutsPre.CutMarkovStmt`, root `SCHeat.tree_rec`,
`SCHeat.reroot`, `SCHeat.N.h13_route_*`, `SCRP.rp_sup`, `SCRP.rp_eps`, `SCRP.sum_inv_sqrt_le`,
`SCAng.sand_*`, `SCArms.sum_inv_sq_le`, `SCCutsPre.prefix_mem_S`, `SCCutsPre.N.p9_norm_aux.*`,
and `SCPositive.hcWeight_pos_of_le`. Preserves `bfac_ge_one` and `emptyTl_bfac`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset

namespace CritFPTAS.SCOverlap

open CritFPTAS

/-! ## Preserved helpers and `bfac` bounds -/

/-- `1 ≤ bfac ε μ L σ` (`overlap.md:46`). -/
theorem bfac_ge_one {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (ε : ℝ) (μ : (V → Bool) → ℝ)
    (L : List (Tst V d)) (σ : V → Bool) : 1 ≤ bfac ε μ L σ := by
  have hnn : 0 ≤ (L.map (fun t => (d : ℝ) ^ (ε * (t.sc : ℝ)) * tfail μ t σ)).sum := by
    apply List.sum_nonneg
    intro y hy
    simp only [List.mem_map] at hy
    obtain ⟨t, _, rfl⟩ := hy
    have h1 : (0 : ℝ) ≤ (d : ℝ) ^ (ε * (t.sc : ℝ)) := Real.rpow_nonneg (by positivity) _
    have h2 : (0 : ℝ) ≤ tfail μ t σ := by unfold tfail; split <;> norm_num
    positivity
  unfold bfac; linarith

/-- `bfac ε μ [] σ = 1` (`overlap.md:46`). -/
theorem emptyTl_bfac {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (ε : ℝ) (μ : (V → Bool) → ℝ)
    (σ : V → Bool) : bfac (V := V) (d := d) ε μ [] σ = 1 := by
  unfold bfac; simp

private lemma le_list_sum_of_mem_nonneg {α : Type*} (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∀ {L : List α} {a : α}, a ∈ L → f a ≤ (L.map f).sum
  | [], _, h => absurd h (by simp)
  | x :: xs, a, h => by
    simp only [List.map_cons, List.sum_cons]
    have hrest : 0 ≤ (xs.map f).sum := List.sum_nonneg fun y hy => by
      rcases List.mem_map.1 hy with ⟨z, _, rfl⟩; exact hf z
    rcases List.mem_cons.1 h with rfl | h'
    · linarith
    · linarith [hf x, le_list_sum_of_mem_nonneg f hf h']

private lemma rpow_le_bfac_of_fail {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (ε : ℝ) (μ : (V → Bool) → ℝ) {L : List (Tst V d)} {t : Tst V d} (ht : t ∈ L)
    (σ : V → Bool) (hfail : tfail μ t σ = 1) :
    (d : ℝ) ^ (ε * (t.sc : ℝ)) ≤ bfac ε μ L σ := by
  have hterm : (d : ℝ) ^ (ε * (t.sc : ℝ)) * tfail μ t σ ≤
      (L.map (fun t' => (d : ℝ) ^ (ε * (t'.sc : ℝ)) * tfail μ t' σ)).sum :=
    le_list_sum_of_mem_nonneg
      (fun t' => (d : ℝ) ^ (ε * (t'.sc : ℝ)) * tfail μ t' σ)
      (fun t' => mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg d) _)
        (by unfold tfail; split_ifs <;> norm_num)) ht
  rw [hfail, mul_one] at hterm
  unfold bfac; linarith

/-! ## `cutBranch` structure and exact test-value identity (`overlap.md:20,66`) -/

section cutBranch

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

private lemma mem_cutBranch_S (T : SCCutsPre.Cut V d) (v δ : List (Fin (d + 1))) :
    δ ∈ (cutBranch T v).S ↔ v ++ δ ∈ T.S := by
  simp only [cutBranch, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨γ, ⟨hγ, ⟨t, rfl⟩⟩, rfl⟩
    simpa using hγ
  · intro h
    exact ⟨v ++ δ, ⟨h, List.prefix_append v δ⟩, by simp⟩

private lemma mem_cutBranch_P (T : SCCutsPre.Cut V d) (v δ : List (Fin (d + 1))) :
    δ ∈ (cutBranch T v).P ↔ v ++ δ ∈ T.P := by
  simp only [cutBranch, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨γ, ⟨hγ, ⟨t, rfl⟩⟩, rfl⟩
    simpa using hγ
  · intro h
    exact ⟨v ++ δ, ⟨h, List.prefix_append v δ⟩, by simp⟩

private lemma mem_shiftS_iff {α : Type*} [DecidableEq α] (S : Finset (List α)) (v δ : List α) :
    δ ∈ SCHeat.shiftS S v ↔ v ++ δ ∈ S := by
  simp only [SCHeat.shiftS, SCHeat.subtree, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨γ, ⟨hγ, ⟨t, rfl⟩⟩, rfl⟩
    simpa using hγ
  · intro h
    exact ⟨v ++ δ, ⟨h, List.prefix_append v δ⟩, by simp⟩

private lemma isCut_cutBranch {G : SimpleGraph V} [DecidableRel G.Adj] {x : V} {pre : Option V}
    {T : SCCutsPre.Cut V d} (hCut : SCCutsPre.IsCut G d x pre T)
    {u : List (Fin (d + 1))} {c : Fin (d + 1)} (hu : u ∈ T.S) (hv : u ++ [c] ∈ T.S) :
    SCCutsPre.IsCut G d (T.lab (u ++ [c])) (some (T.lab u)) (cutBranch T (u ++ [c])) := by
  set v := u ++ [c] with hvdef
  have hvne : v ≠ [] := by simp [hvdef]
  have hvdl : v.dropLast = u := by simp [hvdef]
  refine
    { root_mem := (mem_cutBranch_S T v []).2 (by simpa using hv)
      root_lab := by simp [cutBranch]
      disj := Finset.disjoint_left.2 fun δ hS hP =>
        Finset.disjoint_left.1 hCut.disj ((mem_cutBranch_S T v δ).1 hS)
          ((mem_cutBranch_P T v δ).1 hP)
      par_mem := fun δ hδ hδne => by
        rw [mem_cutBranch_S]
        have hmem : v ++ δ ∈ T.S ∪ T.P := by
          rcases Finset.mem_union.1 hδ with h | h
          · exact Finset.mem_union_left _ ((mem_cutBranch_S T v δ).1 h)
          · exact Finset.mem_union_right _ ((mem_cutBranch_P T v δ).1 h)
        have hpar := hCut.par_mem (v ++ δ) hmem (by simp [hδne])
        rwa [List.dropLast_append_of_ne_nil hδne] at hpar
      adj := fun δ hδ hδne => by
        have hmem : v ++ δ ∈ T.S ∪ T.P := by
          rcases Finset.mem_union.1 hδ with h | h
          · exact Finset.mem_union_left _ ((mem_cutBranch_S T v δ).1 h)
          · exact Finset.mem_union_right _ ((mem_cutBranch_P T v δ).1 h)
        have hadj := hCut.adj (v ++ δ) hmem (by simp [hδne])
        rwa [List.dropLast_append_of_ne_nil hδne] at hadj
      inj := fun δ₁ h₁ δ₂ h₂ heq => by
        have h := hCut.inj ((mem_cutBranch_S T v δ₁).1 h₁) ((mem_cutBranch_S T v δ₂).1 h₂) heq
        exact List.append_cancel_left h
      bdry_out := fun δ hP δ' hS =>
        hCut.bdry_out (v ++ δ) ((mem_cutBranch_P T v δ).1 hP) (v ++ δ')
          ((mem_cutBranch_S T v δ').1 hS)
      kids_inj := fun δ i j hi hj heq => by
        have hi' : (v ++ δ) ++ [i] ∈ T.S ∪ T.P := by
          rw [List.append_assoc]
          rcases Finset.mem_union.1 hi with h | h
          · exact Finset.mem_union_left _ ((mem_cutBranch_S T v _).1 h)
          · exact Finset.mem_union_right _ ((mem_cutBranch_P T v _).1 h)
        have hj' : (v ++ δ) ++ [j] ∈ T.S ∪ T.P := by
          rw [List.append_assoc]
          rcases Finset.mem_union.1 hj with h | h
          · exact Finset.mem_union_left _ ((mem_cutBranch_S T v _).1 h)
          · exact Finset.mem_union_right _ ((mem_cutBranch_P T v _).1 h)
        exact hCut.kids_inj (v ++ δ) i j hi' hj' (by simpa [cutBranch, List.append_assoc] using heq)
      complete := fun δ hδ z hadj => by
        have hS : v ++ δ ∈ T.S := (mem_cutBranch_S T v δ).1 hδ
        have hne : v ++ δ ≠ [] := by simp [hvne]
        rcases hCut.complete (v ++ δ) hS z hadj with ⟨-, hpar⟩ | ⟨hnil, -⟩ | ⟨i, hi, hlab⟩
        · by_cases hδ0 : δ = []
          · subst hδ0
            right; left
            refine ⟨rfl, ?_⟩
            simp only [List.append_nil, hvdl] at hpar
            rw [hpar]
          · left
            refine ⟨hδ0, ?_⟩
            rwa [List.dropLast_append_of_ne_nil hδ0] at hpar
        · exact absurd hnil hne
        · right; right
          refine ⟨i, ?_, by simpa [cutBranch, List.append_assoc] using hlab⟩
          rw [List.append_assoc] at hi
          rcases Finset.mem_union.1 hi with h | h
          · exact Finset.mem_union_left _ ((mem_cutBranch_S T v _).2 h)
          · exact Finset.mem_union_right _ ((mem_cutBranch_P T v _).2 h)
      no_back := fun δ i hi => by
        have hi' : (v ++ δ) ++ [i] ∈ T.S ∪ T.P := by
          rw [List.append_assoc]
          rcases Finset.mem_union.1 hi with h | h
          · exact Finset.mem_union_left _ ((mem_cutBranch_S T v _).1 h)
          · exact Finset.mem_union_right _ ((mem_cutBranch_P T v _).1 h)
        have hnb := (hCut.no_back (v ++ δ) i hi').1 (by simp [hvne])
        constructor
        · intro hδne
          rw [List.dropLast_append_of_ne_nil hδne, List.append_assoc] at hnb
          exact hnb
        · intro hδ0
          subst hδ0
          simp only [List.append_nil, hvdl, cutBranch, ne_eq, Option.some.injEq] at hnb ⊢
          exact Ne.symm hnb
      pre_out := fun b hb δ hδ => by
        have hbu : T.lab u = b := by injection hb
        rw [← hbu]
        have hS : v ++ δ ∈ T.S := (mem_cutBranch_S T v δ).1 hδ
        have hne : v ++ δ ≠ u := by
          intro h
          have hl := congrArg List.length h
          simp [hvdef] at hl
        intro heq
        exact hne (hCut.inj hS hu heq) }

private lemma pinS_cutBranch_eq_shiftS {G : SimpleGraph V} [DecidableRel G.Adj] {x : V}
    {pre : Option V} {T : SCCutsPre.Cut V d} (hCut : SCCutsPre.IsCut G d x pre T)
    {u : List (Fin (d + 1))} {c : Fin (d + 1)} (hu : u ∈ T.S) (hv : u ++ [c] ∈ T.S)
    (σ : V → Bool) :
    SCHeat.pinS (cutBranch T (u ++ [c])).S (cutBranch T (u ++ [c])).P
        (cutBranch T (u ++ [c])).lab (Function.update σ (T.lab u) false) =
      SCHeat.shiftS (SCHeat.pinS T.S T.P T.lab σ) (u ++ [c]) := by
  set v := u ++ [c] with hvdef
  ext δ
  rw [mem_shiftS_iff]
  simp only [SCHeat.pinS, Finset.mem_filter, mem_cutBranch_S]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h γ hγP hγdl
    have hγne : γ ≠ [] := SCCutsPre.N.p9_norm_aux.mem_P_ne_nil hCut hγP
    have hsplit : γ = (v ++ δ) ++ [γ.getLast hγne] := by
      rw [← hγdl]; exact (List.dropLast_append_getLast hγne).symm
    set γ' := δ ++ [γ.getLast hγne] with hγ'def
    have hvγ' : v ++ γ' = γ := by rw [hγ'def, ← List.append_assoc, ← hsplit]
    have hγ'P : γ' ∈ (cutBranch T v).P := (mem_cutBranch_P T v γ').2 (by rwa [hvγ'])
    have hγ'dl : γ'.dropLast = δ := by simp [hγ'def]
    have hres := h γ' hγ'P hγ'dl
    have hne : T.lab γ ≠ T.lab u := hCut.bdry_out γ hγP u hu
    simpa [cutBranch, hvγ', Function.update_of_ne hne] using hres
  · intro h γ' hγ'P hγ'dl
    have hvγ'P : v ++ γ' ∈ T.P := (mem_cutBranch_P T v γ').1 hγ'P
    have hγ'ne : γ' ≠ [] := by
      rintro rfl
      simp only [List.append_nil] at hvγ'P
      exact Finset.disjoint_left.1 hCut.disj hv hvγ'P
    have hvdl : (v ++ γ').dropLast = v ++ δ := by
      rw [List.dropLast_append_of_ne_nil hγ'ne, hγ'dl]
    have hres := h (v ++ γ') hvγ'P hvdl
    have hne : T.lab (v ++ γ') ≠ T.lab u := hCut.bdry_out (v ++ γ') hvγ'P u hu
    simpa [cutBranch, Function.update_of_ne hne] using hres

private lemma hcE_congr_lam {α : Type*} [Fintype α] [DecidableEq α] (S : Finset (List α))
    {lam₁ lam₂ : List α → ℝ} (h : ∀ w ∈ S, lam₁ w = lam₂ w) (f : Finset (List α) → ℝ) :
    SCHeat.hcE S lam₁ f = SCHeat.hcE S lam₂ f := by
  have hwt : ∀ I : SCHeat.Cfg S, SCHeat.wt S lam₁ I = SCHeat.wt S lam₂ I := fun I => by
    unfold SCHeat.wt SCAn.Poisson.hcWt
    have hsub : I.1 ⊆ S := (SCAn.Poisson.mem_indepSets_iff (SCHeat.treeG α)).1 I.2 |>.1
    exact Finset.prod_congr rfl fun w hw => h w (hsub hw)
  unfold SCHeat.hcE SCHeat.hcZ
  simp only [hwt]

private lemma condE_congr_scale {μ μ' : (V → Bool) → ℝ} {c : ℝ}
    (hc : c ≠ 0) (B : Finset V) (σ : V → Bool) (f : (V → Bool) → ℝ)
    (h : ∀ τ, (∀ w ∈ B, τ w = σ w) → μ τ = c * μ' τ) :
    SCCutsPre.condE μ B f σ = SCCutsPre.condE μ' B f σ := by
  unfold SCCutsPre.condE
  have hnum : (∑ τ, if (∀ w ∈ B, τ w = σ w) then μ τ * f τ else 0) =
      c * ∑ τ, if (∀ w ∈ B, τ w = σ w) then μ' τ * f τ else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    split_ifs with ht
    · rw [h τ ht]; ring
    · ring
  have hden : (∑ τ, if (∀ w ∈ B, τ w = σ w) then μ τ else 0) =
      c * ∑ τ, if (∀ w ∈ B, τ w = σ w) then μ' τ else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    split_ifs with ht
    · rw [h τ ht]
    · ring
  rw [hnum, hden, mul_div_mul_left _ _ hc]

private lemma hcWeight_update_of_false (G : SimpleGraph V) [DecidableRel G.Adj] (lam : V → ℝ)
    (z : V) (τ : V → Bool) (hτz : τ z = false) :
    SCProb.hcWeight G lam τ = SCProb.hcWeight G (Function.update lam z 0) τ := by
  unfold SCProb.hcWeight
  have hz : z ∉ SCProb.occSet τ := by unfold SCProb.occSet; simp [hτz]
  congr 1
  refine Finset.prod_congr rfl fun w hw => ?_
  have hwz : w ≠ z := by rintro rfl; exact hz hw
  rw [Function.update_of_ne hwz 0 lam]

private lemma hcZ_pos_of_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] {lam : V → ℝ}
    (hlam : ∀ v, 0 ≤ lam v) : 0 < ∑ τ, SCProb.hcWeight G lam τ := by
  have h0 : ∀ τ, 0 ≤ SCProb.hcWeight G lam τ := fun τ => by
    unfold SCProb.hcWeight; split_ifs
    · exact Finset.prod_nonneg fun z _ => hlam z
    · exact le_rfl
  have hbot : SCProb.hcWeight G lam (fun _ => false) = 1 := by
    unfold SCProb.hcWeight SCProb.occSet
    have he : (univ.filter (fun z : V => (fun _ : V => false) z = true)) = ∅ := by ext z; simp
    rw [he]
    have hind : IsIndep G (∅ : Finset V) := fun x hx => absurd hx (by simp)
    simp [hind]
  calc (0 : ℝ) < 1 := one_pos
    _ = SCProb.hcWeight G lam (fun _ => false) := hbot.symm
    _ ≤ ∑ τ, SCProb.hcWeight G lam τ := Finset.single_le_sum (fun τ _ => h0 τ) (Finset.mem_univ _)

private lemma condE_hcMu_update_vacant (G : SimpleGraph V) [DecidableRel G.Adj]
    {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v) (z : V) (B : Finset V) (hz : z ∈ B)
    (σ : V → Bool) (hσz : σ z = false) (f : (V → Bool) → ℝ) :
    SCCutsPre.condE (SCProb.hcMu G lam) B f σ =
      SCCutsPre.condE (SCProb.hcMu G (Function.update lam z 0)) B f σ := by
  set lam' := Function.update lam z 0 with hlam'def
  have hlam'0 : ∀ v, 0 ≤ lam' v := fun v => by
    rcases eq_or_ne v z with rfl | hv
    · simp [hlam'def]
    · simpa [hlam'def, Function.update_of_ne hv] using hlam v
  have hZpos : 0 < ∑ τ, SCProb.hcWeight G lam τ := hcZ_pos_of_nonneg G hlam
  have hZ'pos : 0 < ∑ τ, SCProb.hcWeight G lam' τ := hcZ_pos_of_nonneg G hlam'0
  apply condE_congr_scale (c := (∑ τ, SCProb.hcWeight G lam' τ) / ∑ τ, SCProb.hcWeight G lam τ)
    (by positivity) B σ f
  intro τ hτ
  have hτz : τ z = false := by rw [← hσz]; exact hτ z hz
  have hw := hcWeight_update_of_false G lam z τ hτz
  rw [← hlam'def] at hw
  unfold SCProb.hcMu
  rw [hw]
  field_simp

private lemma condE_insert_forced_vacant (μ : (V → Bool) → ℝ) (z : V) (B : Finset V)
    (hforce : ∀ τ, μ τ ≠ 0 → τ z = false) (σ : V → Bool) (hσz : σ z = false)
    (f : (V → Bool) → ℝ) :
    SCCutsPre.condE μ (insert z B) f σ = SCCutsPre.condE μ B f σ := by
  unfold SCCutsPre.condE
  have key : ∀ (g : (V → Bool) → ℝ), (∀ τ, μ τ = 0 → g τ = 0) →
      (∑ τ, if (∀ w ∈ insert z B, τ w = σ w) then g τ else 0) =
        ∑ τ, if (∀ w ∈ B, τ w = σ w) then g τ else 0 := by
    intro g hg
    refine Finset.sum_congr rfl fun τ _ => ?_
    by_cases hμ : μ τ = 0
    · split_ifs <;> simp [hg τ hμ]
    · have hτz : τ z = false := hforce τ hμ
      by_cases hB : ∀ w ∈ B, τ w = σ w
      · have hins : ∀ w ∈ insert z B, τ w = σ w := fun w hw => by
          rcases Finset.mem_insert.1 hw with rfl | hw'
          · rw [hτz, hσz]
          · exact hB w hw'
        rw [if_pos hins, if_pos hB]
      · have hins : ¬ ∀ w ∈ insert z B, τ w = σ w := fun h =>
          hB fun w hw => h w (Finset.mem_insert_of_mem hw)
        rw [if_neg hins, if_neg hB]
  rw [key (fun τ => μ τ * f τ) (fun τ h => by rw [h]; ring), key μ (fun _ h => h)]

/-- Exact test-value identity on a forward branch of a cut (`overlap.md:20,66`):
`tval μ ⟨lab u, lab (u++[c]), cutBranch T (u++[c]), s⟩ σ = 1/d - occMsg (pinS …) lamT (u++[c])`. -/
private lemma tval_cutBranch_eq (hd : 2 ≤ d) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hCM : SCCutsPre.CutMarkovStmt d) {lam : V → ℝ} (hlam0 : ∀ v, 0 ≤ lam v)
    {x : V} {pre : Option V} {T : SCCutsPre.Cut V d} (hCut : SCCutsPre.IsCut G d x pre T)
    (hCritInt : ∀ γ ∈ T.S, γ ≠ [] → lam (T.lab γ) = lamc d)
    {u : List (Fin (d + 1))} {c : Fin (d + 1)} (hu : u ∈ T.S) (hv : u ++ [c] ∈ T.S)
    (s : ℕ) {σ : V → Bool} (hσ : 0 < SCProb.hcMu G lam σ) :
    tval (SCProb.hcMu G lam)
      ⟨T.lab u, T.lab (u ++ [c]), cutBranch T (u ++ [c]), s⟩ σ =
      (d : ℝ)⁻¹ - SCHeat.occMsg (SCHeat.pinS T.S T.P T.lab σ) (fun γ => lam (T.lab γ)) (u ++ [c]) := by
  set v := u ++ [c] with hvdef
  set br := cutBranch T v with hbrdef
  set lam' := Function.update lam (T.lab u) 0 with hlam'def
  set σ' := Function.update σ (T.lab u) false with hσ'def
  have hσ'u : σ' (T.lab u) = false := by simp [hσ'def]
  have hlam'0 : ∀ w, 0 ≤ lam' w := fun w => by
    rcases eq_or_ne w (T.lab u) with rfl | hw
    · simp [hlam'def]
    · simpa [hlam'def, Function.update_of_ne hw] using hlam0 w
  have hbrCut : SCCutsPre.IsCut G d (T.lab v) (some (T.lab u)) br :=
    isCut_cutBranch hCut hu hv
  have hstep1 : SCCutsPre.condE (SCProb.hcMu G lam) (insert (T.lab u) (SCCutsPre.bdry d br))
      (SCCutsPre.occB (T.lab v)) σ' =
      SCCutsPre.condE (SCProb.hcMu G lam') (insert (T.lab u) (SCCutsPre.bdry d br))
        (SCCutsPre.occB (T.lab v)) σ' :=
    condE_hcMu_update_vacant G hlam0 (T.lab u) _ (Finset.mem_insert_self _ _) σ' hσ'u _
  have hforce : ∀ τ, SCProb.hcMu G lam' τ ≠ 0 → τ (T.lab u) = false := fun τ hτ => by
    by_contra h
    have htu : τ (T.lab u) = true := by cases h' : τ (T.lab u) <;> simp_all
    apply hτ
    have hmem : T.lab u ∈ SCProb.occSet τ := by simp [SCProb.occSet, htu]
    have hw0 : SCProb.hcWeight G lam' τ = 0 := by
      unfold SCProb.hcWeight; split_ifs with hind
      · exact Finset.prod_eq_zero hmem (by simp [hlam'def])
      · rfl
    unfold SCProb.hcMu; rw [hw0, zero_div]
  have hstep2 : SCCutsPre.condE (SCProb.hcMu G lam') (insert (T.lab u) (SCCutsPre.bdry d br))
      (SCCutsPre.occB (T.lab v)) σ' =
      SCCutsPre.condE (SCProb.hcMu G lam') (SCCutsPre.bdry d br) (SCCutsPre.occB (T.lab v)) σ' :=
    condE_insert_forced_vacant _ (T.lab u) _ hforce σ' hσ'u _
  have hwtσ : 0 < SCProb.hcWeight G lam σ := by
    have hZ := hcZ_pos_of_nonneg G hlam0
    unfold SCProb.hcMu at hσ
    exact (div_pos_iff_of_pos_right hZ).1 hσ
  have hwtσ' : 0 < SCProb.hcWeight G lam' σ' := by
    have h1 : 0 < SCProb.hcWeight G lam σ' :=
      SCPositive.hcWeight_pos_of_le G hlam0 hwtσ fun w hw => by
        rcases eq_or_ne w (T.lab u) with rfl | hne
        · simp [hσ'def] at hw
        · simpa [hσ'def, Function.update_of_ne hne] using hw
    rwa [hcWeight_update_of_false G lam (T.lab u) σ' hσ'u] at h1
  have hμ'σ' : 0 < SCProb.hcMu G lam' σ' :=
    div_pos hwtσ' (hcZ_pos_of_nonneg G hlam'0)
  have hmass : 0 < ∑ τ, (if (∀ z ∈ SCCutsPre.bdry d br, τ z = σ' z) then SCProb.hcMu G lam' τ else 0) := by
    calc (0 : ℝ) < SCProb.hcMu G lam' σ' := hμ'σ'
      _ = (if (∀ z ∈ SCCutsPre.bdry d br, σ' z = σ' z) then SCProb.hcMu G lam' σ' else 0) := by simp
      _ ≤ _ := Finset.single_le_sum
          (f := fun τ => if (∀ z ∈ SCCutsPre.bdry d br, τ z = σ' z) then SCProb.hcMu G lam' τ else 0)
          (fun τ _ => by
            split_ifs
            · exact SCPositive.hcMu_nonneg G hlam'0 τ
            · exact le_rfl) (Finset.mem_univ σ')
  have hbrPos : ∀ δ ∈ br.S, 0 < lam' (br.lab δ) := fun δ hδ => by
    have hne : br.lab δ ≠ T.lab u := hbrCut.pre_out (T.lab u) rfl δ hδ
    rw [hlam'def, Function.update_of_ne hne]
    have hS : v ++ δ ∈ T.S := (mem_cutBranch_S T v δ).1 hδ
    rw [show br.lab δ = T.lab (v ++ δ) from rfl, hCritInt (v ++ δ) hS (by simp [hvdef])]
    exact lamc_pos hd
  have hbrVac : ∀ b, (some (T.lab u) : Option V) = some b → lam' b = 0 := fun b hb => by
    have : T.lab u = b := by injection hb
    rw [← this, hlam'def]; simp
  have hCMapp := hCM V G lam' hlam'0 (T.lab v) (some (T.lab u)) br hbrCut hbrPos hbrVac
    0 1 (fun _ => 0) (fun _ h => absurd rfl h) σ' hmass
  have hrow : SCCutsPre.rowObs br 0 1 (fun _ => 0) = SCCutsPre.occB (T.lab v) := by
    funext τ; unfold SCCutsPre.rowObs; rw [hbrCut.root_lab]; simp
  unfold SCCutsPre.Mcut at hCMapp
  rw [hrow, zero_add] at hCMapp
  have hpred : SCHeat.predObs br.S br.P br.lab (fun δ => lam' (br.lab δ)) σ' 1 (fun _ => 0) =
      SCHeat.occMsg (SCHeat.pinS T.S T.P T.lab σ) (fun γ => lam (T.lab γ)) v := by
    unfold SCHeat.predObs
    have hlin : SCHeat.linObs (1 : ℝ) (fun _ : Fin (d + 1) => (0 : ℝ)) = SCHeat.ind [] := by
      funext J; unfold SCHeat.linObs; simp
    rw [hlin]
    have hpinEq : SCHeat.pinS br.S br.P br.lab σ' =
        SCHeat.shiftS (SCHeat.pinS T.S T.P T.lab σ) v :=
      pinS_cutBranch_eq_shiftS hCut hu hv σ
    have hlamEq : ∀ δ ∈ SCHeat.pinS br.S br.P br.lab σ',
        lam' (br.lab δ) = SCHeat.shiftL (fun γ => lam (T.lab γ)) v δ := fun δ hδ => by
      have hδS : δ ∈ br.S := (Finset.mem_filter.1 hδ).1
      have hne : br.lab δ ≠ T.lab u := hbrCut.pre_out (T.lab u) rfl δ hδS
      rw [hlam'def, Function.update_of_ne hne]; rfl
    rw [hcE_congr_lam _ hlamEq, hpinEq]
    change SCHeat.marg (SCHeat.shiftS (SCHeat.pinS T.S T.P T.lab σ) v)
      (SCHeat.shiftL (fun γ => lam (T.lab γ)) v) [] = _
    rw [← SCHeat.occMsg_nil]
    have hrr := (SCHeat.reroot (SCHeat.pinS T.S T.P T.lab σ) (fun γ => lam (T.lab γ)) v).2.2.1 []
    simpa using hrr.symm
  unfold tval
  dsimp only
  rw [← hσ'def, hstep1, hstep2, hCMapp, hpred]

end cutBranch

/-! ## Passing-row step bound (C-3 Lemma C) and balanced-cut sandwich -/

section bounds

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-- Lipschitz upper bound for `SCAng.fwd d` below the fixed point `1/d`. -/
private lemma fwd_sub_fixed_le (hd : 2 ≤ d) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ (d : ℝ)⁻¹) :
    SCAng.fwd d a - (d : ℝ)⁻¹ ≤ (d : ℝ) * lamc d * ((d : ℝ)⁻¹ - a) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdi1 : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hfix : SCAng.fwd d (d : ℝ)⁻¹ = (d : ℝ)⁻¹ := by
    simpa [one_div] using SCAng.fwd_fixed hd
  set u₁ : ℝ := (1 - (d : ℝ)⁻¹) ^ d
  set u₂ : ℝ := (1 - a) ^ d
  have h1a : 0 ≤ 1 - a ∧ 1 - a ≤ 1 := ⟨by linarith, by linarith⟩
  have h1d : 0 ≤ 1 - (d : ℝ)⁻¹ ∧ 1 - (d : ℝ)⁻¹ ≤ 1 :=
    ⟨by linarith, sub_le_self 1 (by positivity)⟩
  have hu1 : 0 ≤ u₁ := pow_nonneg h1d.1 d
  have hu2 : 0 ≤ u₂ := pow_nonneg h1a.1 d
  have hu12 : u₁ ≤ u₂ := pow_le_pow_left₀ h1d.1 (by linarith) d
  have hdiff : u₂ - u₁ ≤ (d : ℝ) * ((d : ℝ)⁻¹ - a) := by
    have hgs := geom_sum₂_mul (1 - a) (1 - (d : ℝ)⁻¹) d
    have hsum : ∑ i ∈ range d, (1 - a) ^ i * (1 - (d : ℝ)⁻¹) ^ (d - 1 - i) ≤ (d : ℝ) := by
      calc ∑ i ∈ range d, (1 - a) ^ i * (1 - (d : ℝ)⁻¹) ^ (d - 1 - i)
          ≤ ∑ _i ∈ range d, (1 : ℝ) := Finset.sum_le_sum fun i _ =>
            mul_le_one₀ (pow_le_one₀ h1a.1 h1a.2) (pow_nonneg h1d.1 _) (pow_le_one₀ h1d.1 h1d.2)
        _ = (d : ℝ) := by simp
    have hsub : (1 - a) - (1 - (d : ℝ)⁻¹) = (d : ℝ)⁻¹ - a := by ring
    rw [hsub] at hgs
    have hda : 0 ≤ (d : ℝ)⁻¹ - a := sub_nonneg.2 ha1
    calc u₂ - u₁ = (∑ i ∈ range d, (1 - a) ^ i * (1 - (d : ℝ)⁻¹) ^ (d - 1 - i)) * ((d : ℝ)⁻¹ - a) :=
          hgs.symm
      _ ≤ (d : ℝ) * ((d : ℝ)⁻¹ - a) := mul_le_mul_of_nonneg_right hsum hda
  have hl : 0 < lamc d := lamc_pos hd
  have hden1 : 1 ≤ 1 + lamc d * u₁ := by nlinarith
  have hden2 : 1 ≤ 1 + lamc d * u₂ := by nlinarith
  have hden : 1 ≤ (1 + lamc d * u₂) * (1 + lamc d * u₁) := by nlinarith
  have halg : SCAng.fwd d a - SCAng.fwd d (d : ℝ)⁻¹ =
      lamc d * (u₂ - u₁) / ((1 + lamc d * u₂) * (1 + lamc d * u₁)) := by
    unfold SCAng.fwd
    change lamc d * u₂ / (1 + lamc d * u₂) - lamc d * u₁ / (1 + lamc d * u₁) = _
    field_simp
    ring
  calc SCAng.fwd d a - (d : ℝ)⁻¹
      = SCAng.fwd d a - SCAng.fwd d (d : ℝ)⁻¹ := by rw [hfix]
    _ = lamc d * (u₂ - u₁) / ((1 + lamc d * u₂) * (1 + lamc d * u₁)) := halg
    _ ≤ lamc d * (u₂ - u₁) := div_le_self (mul_nonneg hl.le (sub_nonneg.2 hu12)) hden
    _ ≤ lamc d * ((d : ℝ) * ((d : ℝ)⁻¹ - a)) := mul_le_mul_of_nonneg_left hdiff hl.le
    _ = (d : ℝ) * lamc d * ((d : ℝ)⁻¹ - a) := by ring

/-- Every `u ∈ T.S`, `u ≠ []`, with `∀ r ∈ relDepths, k + 1 ≤ r` has message in `sandI d (k + 1)`. -/
private lemma bal_sand (hd : 2 ≤ d) {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d + 1) {lamLo : ℝ} (hlo : 0 < lamLo) {lam : V → ℝ}
    {x : V} {pre : Option V} {T : SCCutsPre.Cut V d} (hCut : SCCutsPre.IsCut G d x pre T)
    (hlamInt : ∀ γ ∈ T.S, lamLo ≤ lam (T.lab γ) ∧ lam (T.lab γ) ≤ lamc d)
    (hCritInt : ∀ γ ∈ T.S, γ ≠ [] → lam (T.lab γ) = lamc d) (σ : V → Bool) :
    ∀ k : ℕ, ∀ u ∈ T.S, u ≠ [] → (∀ r ∈ SCCutsPre.relDepths d pre T u, k + 1 ≤ r) →
      SCHeat.occMsg (SCHeat.pinS T.S T.P T.lab σ) (fun γ => lam (T.lab γ)) u ∈
        SCAng.sandI d (k + 1) := by
  set S' := SCHeat.pinS T.S T.P T.lab σ
  set lamT : List (Fin (d + 1)) → ℝ := fun γ => lam (T.lab γ)
  have hPin : SCHeat.PinTree d lamLo T.S T.P lamT :=
    SCCutsPre.N.p9_norm_aux.isCut_pinTree hdeg hCut hlamInt
  have hpos' : ∀ v ∈ S', 0 < lamT v := fun v hv =>
    hlo.trans_le (hlamInt v (Finset.mem_filter.1 hv).1).1
  have hnn' : ∀ v ∈ S', 0 ≤ lamT v := fun v hv => (hpos' v hv).le
  have hmem01 : ∀ w, 0 ≤ SCHeat.occMsg S' lamT w ∧ SCHeat.occMsg S' lamT w ≤ 1 :=
    SCHeat.N.h13_route_occ_mem S' lamT hpos'
  intro k
  induction k with
  | zero =>
    intro u hu hu0 _
    rw [SCAng.sandI_one, Set.uIcc_of_ge (SCAng.fwd_nonneg hd zero_le_one)]
    refine ⟨(hmem01 u).1, ?_⟩
    rw [SCHeat.tree_rec S' lamT hnn' u]
    split_ifs with hu'
    · have hlu : lamT u = lamc d := hCritInt u hu hu0
      rw [hlu]
      have hle := SCHeat.N.c5_msg_parOcc_le (lamc_pos hd).le le_rfl
        (fun i => SCHeat.occMsg S' lamT (u ++ [i])) (fun i => (hmem01 _).1) (fun i => (hmem01 _).2)
      simpa [SCAng.fwd] using hle
    · exact SCAng.fwd_nonneg hd zero_le_one
  | succ k ih =>
    intro u hu hu0 hrel
    -- no pin child and no missing slot at `u` since every `r ∈ relDepths` is `≥ k + 2 ≥ 2`
    have hnoP : ∀ i : Fin (d + 1), u ++ [i] ∉ T.P := fun i hiP => by
      have h1 : 1 ∈ SCCutsPre.relDepths d pre T u := by
        refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨u ++ [i],
          Finset.mem_filter.2 ⟨hiP, List.prefix_append u [i]⟩, by simp⟩)
      have := hrel 1 h1; omega
    have hmiss0 : SCCutsPre.missing d pre T u = 0 := by
      by_contra hne
      have h1 : 1 ∈ SCCutsPre.relDepths d pre T u := by
        refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨u,
          Finset.mem_filter.2 ⟨hu, List.prefix_refl u, Nat.pos_of_ne_zero hne⟩, by simp⟩)
      have := hrel 1 h1; omega
    have hu' : u ∈ S' := by
      refine Finset.mem_filter.2 ⟨hu, fun γ hγP hγdl => ?_⟩
      exfalso
      have hγne := SCCutsPre.N.p9_norm_aux.mem_P_ne_nil hCut hγP
      have hEq : u ++ [γ.getLast hγne] = γ := by
        rw [← hγdl]; exact List.dropLast_append_getLast hγne
      exact hnoP (γ.getLast hγne) (hEq.symm ▸ hγP)
    set A : Finset (Fin (d + 1)) := univ.filter (fun i => u ++ [i] ∈ T.S)
    have hAeq : A = univ.filter (fun i => u ++ [i] ∈ T.S ∪ T.P) := by
      ext i; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      exact ⟨Or.inl, fun h => h.elim id fun hp => absurd hp (hnoP i)⟩
    have hAcard : A.card = d := by
      have hle : A.card ≤ d := by rw [hAeq]; exact hPin.branch u hu0
      have hge : d ≤ A.card := by
        have hslot : SCCutsPre.slotCount d pre u = d := by simp [SCCutsPre.slotCount, hu0]
        unfold SCCutsPre.missing SCCutsPre.kidCount at hmiss0
        rw [hslot, ← hAeq] at hmiss0
        omega
      omega
    have hoff : ∀ i, i ∉ A → SCHeat.occMsg S' lamT (u ++ [i]) = 0 := fun i hi => by
      have hnotS : u ++ [i] ∉ T.S := by simpa [A] using hi
      have hnotS' : u ++ [i] ∉ S' := fun h => hnotS (Finset.mem_filter.1 h).1
      rw [SCHeat.tree_rec S' lamT hnn' (u ++ [i]), if_neg hnotS']
    have hkids : ∀ i ∈ A, SCHeat.occMsg S' lamT (u ++ [i]) ∈ SCAng.sandI d (k + 1) := by
      intro i hi
      have hiS : u ++ [i] ∈ T.S := (Finset.mem_filter.1 hi).2
      refine ih (u ++ [i]) hiS (by simp) fun r' hr' => ?_
      have hr1 : r' + 1 ∈ SCCutsPre.relDepths d pre T u := by
        rcases Finset.mem_union.1 hr' with hP | hM
        · rcases Finset.mem_image.1 hP with ⟨γ, hγ, rfl⟩
          obtain ⟨hγP, hpre⟩ := Finset.mem_filter.1 hγ
          have hlen := hpre.length_le
          simp only [List.length_append, List.length_singleton] at hlen ⊢
          refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨γ,
            Finset.mem_filter.2 ⟨hγP, (List.prefix_append u [i]).trans hpre⟩, by omega⟩)
        · rcases Finset.mem_image.1 hM with ⟨w, hw, rfl⟩
          obtain ⟨hwS, hpre, hmiss⟩ := Finset.mem_filter.1 hw
          have hlen := hpre.length_le
          simp only [List.length_append, List.length_singleton] at hlen ⊢
          refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨w,
            Finset.mem_filter.2 ⟨hwS, (List.prefix_append u [i]).trans hpre, hmiss⟩, by omega⟩)
      have := hrel (r' + 1) hr1; omega
    have hstep := SCHeat.N.h13_route_row_mem hd A hAcard
      (fun i => SCHeat.occMsg S' lamT (u ++ [i])) hoff
      (SCAng.iter_mem hd (k + 1)) (SCAng.iter_mem hd k)
      (fun i hi => by have := hkids i hi; rwa [SCAng.sandI_succ] at this)
    rw [SCAng.iter_succ' (k + 1), SCAng.iter_succ' k] at hstep
    have hlu : lamT u = lamc d := hCritInt u hu hu0
    rw [SCAng.sandI_succ, SCHeat.tree_rec S' lamT hnn' u, if_pos hu', hlu]
    exact hstep

/-- Balanced-cut vertex bound along a leaf route (`SCHeat.N.h13_route_vert` using `IsBal`). -/
private lemma bal_vert (hd : 2 ≤ d) {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d + 1) {lamLo Cw : ℝ} (hlo : 0 < lamLo) (hCw : 0 ≤ Cw)
    (hw : ∀ h : ℕ, 1 ≤ h → |(SCAng.fwd d)^[h] 0 - (SCAng.fwd d)^[h - 1] 0| ≤ Cw / Real.sqrt h)
    {lam : V → ℝ} {x : V} {pre : Option V} {Kb : ℕ} (hKb : 1 ≤ Kb) {T : SCCutsPre.Cut V d}
    (hCut : SCCutsPre.IsCut G d x pre T) (hBal : SCCutsPre.IsBal d pre Kb T)
    (hlamInt : ∀ γ ∈ T.S, lamLo ≤ lam (T.lab γ) ∧ lam (T.lab γ) ≤ lamc d)
    (hCritInt : ∀ γ ∈ T.S, γ ≠ [] → lam (T.lab γ) = lamc d) (σ : V → Bool)
    {lf : List (Fin (d + 1))} (hlf : lf ∈ T.P) {j : ℕ} (hj1 : 1 ≤ j) (hjlt : j < lf.length) :
    SCHeat.occMsg (SCHeat.pinS T.S T.P T.lab σ) (fun γ => lam (T.lab γ)) (lf.take j) ≤
      1 / d + Cw * Real.sqrt (Kb : ℝ) / Real.sqrt ((lf.length : ℝ) - j) := by
  have hK0 : (0 : ℝ) < (Kb : ℝ) := by exact_mod_cast (by omega : 0 < Kb)
  have hx : (0 : ℝ) < (lf.length : ℝ) - j := by
    have : (j : ℝ) < lf.length := by exact_mod_cast hjlt
    linarith
  have hulen : (lf.take j).length = j := by rw [List.length_take]; omega
  have huS : lf.take j ∈ T.S := by
    have hlfne := SCCutsPre.N.p9_norm_aux.mem_P_ne_nil hCut hlf
    have hdl : lf.dropLast ∈ T.S := hCut.par_mem lf (Finset.mem_union_right _ hlf) hlfne
    have hpre : lf.take j <+: lf.dropLast := by
      have : lf.take j = (lf.dropLast).take j := by
        rw [List.dropLast_eq_take, List.take_take]; congr 1; omega
      rw [this]; exact List.take_prefix j _
    exact SCCutsPre.prefix_mem_S hCut lf.dropLast hdl (lf.take j) hpre
  have hu0 : lf.take j ≠ [] := by
    intro h; rw [h] at hulen; simp at hulen; omega
  set r : ℝ := ((lf.length : ℝ) - j) / (Kb : ℝ) with hr
  have hr0 : 0 < r := div_pos hx hK0
  have hk1 : 1 ≤ ⌈r⌉₊ := Nat.ceil_pos.2 hr0
  obtain ⟨k, hk⟩ : ∃ k, ⌈r⌉₊ = k + 1 := ⟨⌈r⌉₊ - 1, by omega⟩
  have hrel : ∀ r' ∈ SCCutsPre.relDepths d pre T (lf.take j), k + 1 ≤ r' := by
    intro r' hr'
    have hlf_in : lf.length - j ∈ SCCutsPre.relDepths d pre T (lf.take j) := by
      refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨lf,
        Finset.mem_filter.2 ⟨hlf, List.take_prefix j lf⟩, by rw [hulen]⟩)
    have hb : lf.length - j ≤ Kb * r' := hBal (lf.take j) huS _ hlf_in r' hr'
    have hbR : (lf.length : ℝ) - j ≤ (Kb : ℝ) * (r' : ℝ) := by
      have : ((lf.length - j : ℕ) : ℝ) ≤ ((Kb * r' : ℕ) : ℝ) := by exact_mod_cast hb
      rwa [Nat.cast_sub hjlt.le, Nat.cast_mul] at this
    have hle : r ≤ (r' : ℝ) := by rw [hr, div_le_iff₀ hK0]; linarith
    have := Nat.ceil_le.2 hle
    omega
  have hmem := bal_sand hd hdeg hlo hCut hlamInt hCritInt σ k (lf.take j) huS hu0 hrel
  rw [← hk] at hmem
  have hfix := SCAng.sand_fixed hd hk1 (d := d)
  have hdiam : |SCHeat.occMsg (SCHeat.pinS T.S T.P T.lab σ) (fun γ => lam (T.lab γ)) (lf.take j) -
      1 / d| ≤ |(SCAng.fwd d)^[⌈r⌉₊] 0 - (SCAng.fwd d)^[⌈r⌉₊ - 1] 0| := by
    have := Set.abs_sub_le_of_uIcc_subset_uIcc (Set.uIcc_subset_uIcc hfix hmem)
    rwa [abs_sub_comm ((SCAng.fwd d)^[⌈r⌉₊ - 1] 0)] at this
  have hwk := hw _ hk1
  have hsq : Real.sqrt r ≤ Real.sqrt (⌈r⌉₊ : ℝ) := Real.sqrt_le_sqrt (Nat.le_ceil r)
  have hsr : Real.sqrt r = Real.sqrt ((lf.length : ℝ) - j) / Real.sqrt (Kb : ℝ) :=
    Real.sqrt_div' _ hK0.le
  have h3 : Cw / Real.sqrt (⌈r⌉₊ : ℝ) ≤
      Cw * Real.sqrt (Kb : ℝ) / Real.sqrt ((lf.length : ℝ) - j) := by
    calc Cw / Real.sqrt (⌈r⌉₊ : ℝ) ≤ Cw / Real.sqrt r :=
          div_le_div_of_nonneg_left hCw (Real.sqrt_pos.2 hr0) hsq
      _ = Cw * Real.sqrt (Kb : ℝ) / Real.sqrt ((lf.length : ℝ) - j) := by
          rw [hsr, div_div_eq_mul_div]
  have h4 := le_abs_self
    (SCHeat.occMsg (SCHeat.pinS T.S T.P T.lab σ) (fun γ => lam (T.lab γ)) (lf.take j) - 1 / d)
  linarith

/-- Step bound at a noninitial route position `1 ≤ t < |lf|` using balance only. -/
private lemma bal_step_bound (hd : 2 ≤ d) {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d + 1) {lamLo Cw : ℝ} (hlo : 0 < lamLo) (hCw : 0 ≤ Cw)
    (hw : ∀ h : ℕ, 1 ≤ h → |(SCAng.fwd d)^[h] 0 - (SCAng.fwd d)^[h - 1] 0| ≤ Cw / Real.sqrt h)
    {lam : V → ℝ} {x : V} {pre : Option V} {Kb : ℕ} (hKb : 1 ≤ Kb) {T : SCCutsPre.Cut V d}
    (hCut : SCCutsPre.IsCut G d x pre T) (hBal : SCCutsPre.IsBal d pre Kb T)
    (hlamInt : ∀ γ ∈ T.S, lamLo ≤ lam (T.lab γ) ∧ lam (T.lab γ) ≤ lamc d)
    (hCritInt : ∀ γ ∈ T.S, γ ≠ [] → lam (T.lab γ) = lamc d) (σ : V → Bool)
    {lf : List (Fin (d + 1))} (hlf : lf ∈ T.P) {t : ℕ} (ht1 : 1 ≤ t) (htlt : t < lf.length) :
    SCHeat.msgRow (SCHeat.pinS T.S T.P T.lab σ) (fun γ => lam (T.lab γ)) (lf.take t) lf[t] ≤
      (d : ℝ)⁻¹ * Real.exp (((d : ℝ) * Cw * Real.sqrt (2 * (Kb : ℝ))) /
        Real.sqrt ((lf.length : ℝ) - t)) := by
  set S' := SCHeat.pinS T.S T.P T.lab σ
  set lamT : List (Fin (d + 1)) → ℝ := fun γ => lam (T.lab γ)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hK0 : (0 : ℝ) ≤ (Kb : ℝ) := Nat.cast_nonneg Kb
  have hpos' : ∀ v ∈ S', 0 < lamT v := fun v hv =>
    hlo.trans_le (hlamInt v (Finset.mem_filter.1 hv).1).1
  have hnn' : ∀ v ∈ S', 0 ≤ lamT v := fun v hv => (hpos' v hv).le
  have hpm : ∀ c, 0 ≤ SCHeat.occMsg S' lamT c ∧ SCHeat.occMsg S' lamT c ≤ 1 :=
    SCHeat.N.h13_route_occ_mem S' lamT hpos'
  set M : ℝ := 1 / d + Cw * Real.sqrt (2 * (Kb : ℝ)) / Real.sqrt ((lf.length : ℝ) - t) with hMdef
  have hM0 : 0 ≤ M := add_nonneg (by positivity)
    (div_nonneg (mul_nonneg hCw (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  have h1 : SCHeat.occMsg S' lamT (lf.take t) ≤ M := by
    refine (bal_vert hd hdeg hlo hCw hw hKb hCut hBal hlamInt hCritInt σ hlf ht1 htlt).trans ?_
    have : Cw * Real.sqrt (Kb : ℝ) / Real.sqrt ((lf.length : ℝ) - t) ≤
        Cw * Real.sqrt (2 * (Kb : ℝ)) / Real.sqrt ((lf.length : ℝ) - t) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (by linarith)) hCw) (Real.sqrt_nonneg _)
    linarith
  have h2 : SCHeat.occMsg S' lamT (lf.take (t + 1)) ≤ M := by
    rcases Nat.lt_or_ge (t + 1) lf.length with h | h
    · refine (bal_vert hd hdeg hlo hCw hw hKb hCut hBal hlamInt hCritInt σ hlf
          (by omega) h).trans ?_
      have hx2 : (2 : ℝ) ≤ (lf.length : ℝ) - t := by
        have : ((t + 2 : ℕ) : ℝ) ≤ lf.length := by exact_mod_cast h
        push_cast at this; linarith
      have haux := SCHeat.N.h13_route_aux hK0 hCw hx2
      have e : (lf.length : ℝ) - ((t + 1 : ℕ) : ℝ) = (lf.length : ℝ) - t - 1 := by
        push_cast; ring
      rw [e]; linarith
    · rw [List.take_of_length_le h]
      have hlfS : lf ∉ S' := fun hS =>
        Finset.disjoint_left.1 hCut.disj (Finset.mem_filter.1 hS).1 hlf
      rw [SCHeat.tree_rec S' lamT hnn' lf, if_neg hlfS]
      exact hM0
  have hstep : SCHeat.msgRow S' lamT (lf.take t) lf[t] ≤ M := by
    unfold SCHeat.msgRow
    rw [← List.take_succ_eq_append_getElem htlt]
    calc Real.sqrt (SCHeat.occMsg S' lamT (lf.take t) * SCHeat.occMsg S' lamT (lf.take (t + 1)))
        ≤ Real.sqrt (M * M) := Real.sqrt_le_sqrt (mul_le_mul h1 h2 (hpm _).1 hM0)
      _ = M := Real.sqrt_mul_self hM0
  have hMeq : M = (d : ℝ)⁻¹ * (1 + ((d : ℝ) * Cw * Real.sqrt (2 * (Kb : ℝ))) /
      Real.sqrt ((lf.length : ℝ) - t)) := by
    rw [hMdef]; field_simp
  rw [hMeq] at hstep
  refine hstep.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have := Real.add_one_le_exp (((d : ℝ) * Cw * Real.sqrt (2 * (Kb : ℝ))) /
    Real.sqrt ((lf.length : ℝ) - t))
  linarith

/-- Step bound at a tested passing route position (`1 ≤ j`, `2 * Kb ≤ |lf| - j`; C-3 Lemma C). -/
private lemma passing_step_bound (hd : 2 ≤ d) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d + 1) (hCM : SCCutsPre.CutMarkovStmt d) {lamLo : ℝ}
    (hlo : 0 < lamLo) {lam : V → ℝ} (hlam0 : ∀ v, 0 ≤ lam v) {x : V} {pre : Option V} {Kb : ℕ}
    (hKb : 1 ≤ Kb) {T : SCCutsPre.Cut V d} (hCut : SCCutsPre.IsCut G d x pre T)
    (hBal : SCCutsPre.IsBal d pre Kb T)
    (hlamInt : ∀ γ ∈ T.S, lamLo ≤ lam (T.lab γ) ∧ lam (T.lab γ) ≤ lamc d)
    (hCritInt : ∀ γ ∈ T.S, γ ≠ [] → lam (T.lab γ) = lamc d) {σ : V → Bool}
    (hσ : 0 < SCProb.hcMu G lam σ) {lf : List (Fin (d + 1))} (hlf : lf ∈ T.P)
    {j : ℕ} (hj1 : 1 ≤ j) (hjs : 2 * Kb ≤ lf.length - j) (hjlt : j < lf.length)
    (hpass : ∀ c : Fin (d + 1), lf.take j ++ [c] ∈ T.S →
      |tval (SCProb.hcMu G lam)
          ⟨T.lab (lf.take j), T.lab (lf.take j ++ [c]), cutBranch T (lf.take j ++ [c]),
            lf.length - j⟩ σ| ≤
        (((1 : ℝ) + ((lf.length - j : ℕ) : ℝ)) ^ 2)⁻¹) :
    SCHeat.msgRow (SCHeat.pinS T.S T.P T.lab σ) (fun γ => lam (T.lab γ)) (lf.take j) lf[j] ≤
      (d : ℝ)⁻¹ * Real.exp (((d : ℝ) * max 1 ((d : ℝ) * lamc d)) /
        (1 + ((lf.length - j : ℕ) : ℝ)) ^ 2) := by
  set S' := SCHeat.pinS T.S T.P T.lab σ
  set lamT : List (Fin (d + 1)) → ℝ := fun γ => lam (T.lab γ)
  set u := lf.take j with hudef
  set s := lf.length - j with hsdef
  set δ : ℝ := (((1 : ℝ) + (s : ℝ)) ^ 2)⁻¹ with hδdef
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hδ0 : 0 ≤ δ := by positivity
  have hulen : u.length = j := by rw [hudef, List.length_take]; omega
  have hu0 : u ≠ [] := by intro h; rw [h] at hulen; simp at hulen; omega
  have huS : u ∈ T.S := by
    have hlfne := SCCutsPre.N.p9_norm_aux.mem_P_ne_nil hCut hlf
    have hdl : lf.dropLast ∈ T.S := hCut.par_mem lf (Finset.mem_union_right _ hlf) hlfne
    have hpre : u <+: lf.dropLast := by
      have : u = (lf.dropLast).take j := by
        rw [hudef, List.dropLast_eq_take, List.take_take]; congr 1; omega
      rw [this]; exact List.take_prefix j _
    exact SCCutsPre.prefix_mem_S hCut lf.dropLast hdl u hpre
  have hlf_in : s ∈ SCCutsPre.relDepths d pre T u :=
    Finset.mem_union_left _ (Finset.mem_image.2 ⟨lf,
      Finset.mem_filter.2 ⟨hlf, List.take_prefix j lf⟩, by rw [hulen]⟩)
  have hnoP : ∀ c : Fin (d + 1), u ++ [c] ∉ T.P := fun c hcP => by
    have h1 : 1 ∈ SCCutsPre.relDepths d pre T u :=
      Finset.mem_union_left _ (Finset.mem_image.2 ⟨u ++ [c],
        Finset.mem_filter.2 ⟨hcP, List.prefix_append u [c]⟩, by simp⟩)
    have := hBal u huS s hlf_in 1 h1; omega
  have hmiss0 : SCCutsPre.missing d pre T u = 0 := by
    by_contra hne
    have h1 : 1 ∈ SCCutsPre.relDepths d pre T u :=
      Finset.mem_union_right _ (Finset.mem_image.2 ⟨u,
        Finset.mem_filter.2 ⟨huS, List.prefix_refl u, Nat.pos_of_ne_zero hne⟩, by simp⟩)
    have := hBal u huS s hlf_in 1 h1; omega
  have hu' : u ∈ S' := by
    refine Finset.mem_filter.2 ⟨huS, fun γ hγP hγdl => ?_⟩
    exfalso
    have hγne := SCCutsPre.N.p9_norm_aux.mem_P_ne_nil hCut hγP
    have hEq : u ++ [γ.getLast hγne] = γ := by
      rw [← hγdl]; exact List.dropLast_append_getLast hγne
    exact hnoP (γ.getLast hγne) (hEq.symm ▸ hγP)
  have hPin : SCHeat.PinTree d lamLo T.S T.P lamT :=
    SCCutsPre.N.p9_norm_aux.isCut_pinTree hdeg hCut hlamInt
  have hpos' : ∀ v ∈ S', 0 < lamT v := fun v hv =>
    hlo.trans_le (hlamInt v (Finset.mem_filter.1 hv).1).1
  have hnn' : ∀ v ∈ S', 0 ≤ lamT v := fun v hv => (hpos' v hv).le
  have hpm : ∀ w, 0 ≤ SCHeat.occMsg S' lamT w ∧ SCHeat.occMsg S' lamT w ≤ 1 :=
    SCHeat.N.h13_route_occ_mem S' lamT hpos'
  set A : Finset (Fin (d + 1)) := univ.filter (fun c => u ++ [c] ∈ T.S)
  have hAeq : A = univ.filter (fun c => u ++ [c] ∈ T.S ∪ T.P) := by
    ext c; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    exact ⟨Or.inl, fun h => h.elim id fun hp => absurd hp (hnoP c)⟩
  have hAcard : A.card = d := by
    have hle : A.card ≤ d := by rw [hAeq]; exact hPin.branch u hu0
    have hge : d ≤ A.card := by
      have hslot : SCCutsPre.slotCount d pre u = d := by simp [SCCutsPre.slotCount, hu0]
      unfold SCCutsPre.missing SCCutsPre.kidCount at hmiss0
      rw [hslot, ← hAeq] at hmiss0
      omega
    omega
  have hoff : ∀ c, c ∉ A → SCHeat.occMsg S' lamT (u ++ [c]) = 0 := fun c hc => by
    have hnotS : u ++ [c] ∉ T.S := by simpa [A] using hc
    have hnotS' : u ++ [c] ∉ S' := fun h => hnotS (Finset.mem_filter.1 h).1
    rw [SCHeat.tree_rec S' lamT hnn' (u ++ [c]), if_neg hnotS']
  have hkid_close : ∀ c ∈ A, |(d : ℝ)⁻¹ - SCHeat.occMsg S' lamT (u ++ [c])| ≤ δ := fun c hc => by
    have hcS : u ++ [c] ∈ T.S := (Finset.mem_filter.1 hc).2
    have heq := tval_cutBranch_eq hd G hCM hlam0 hCut hCritInt huS hcS s hσ
    rw [← heq]
    exact hpass c hcS
  set a : ℝ := max 0 ((d : ℝ)⁻¹ - δ) with hadef
  have ha0 : 0 ≤ a := le_max_left _ _
  have ha1 : a ≤ (d : ℝ)⁻¹ := max_le (by positivity) (by linarith)
  have had : (d : ℝ)⁻¹ - a ≤ δ := by
    have : (d : ℝ)⁻¹ - δ ≤ a := le_max_right _ _
    linarith
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have ha_le1 : a ≤ 1 := ha1.trans (inv_le_one_of_one_le₀ (by linarith))
  have hpu_le : SCHeat.occMsg S' lamT u ≤ (d : ℝ)⁻¹ + (d : ℝ) * lamc d * δ := by
    have hlu : lamT u = lamc d := hCritInt u huS hu0
    rw [SCHeat.tree_rec S' lamT hnn' u, if_pos hu', hlu]
    have hrow := SCHeat.N.h13_route_row_le hd A hAcard
      (fun c => SCHeat.occMsg S' lamT (u ++ [c])) hoff ha0 ha_le1 le_rfl (fun c hc => by
        refine ⟨?_, (hpm _).2⟩
        have hcl := (abs_le.1 (hkid_close c hc)).2
        exact max_le (hpm _).1 (by linarith))
    have hfwd := fwd_sub_fixed_le hd ha0 ha1
    have hl0 : 0 ≤ (d : ℝ) * lamc d := mul_nonneg hd0.le (lamc_pos hd).le
    have hmul : (d : ℝ) * lamc d * ((d : ℝ)⁻¹ - a) ≤ (d : ℝ) * lamc d * δ :=
      mul_le_mul_of_nonneg_left had hl0
    linarith [hrow.2]
  have hnextS : u ++ [lf[j]] ∈ T.S := by
    have hlfne := SCCutsPre.N.p9_norm_aux.mem_P_ne_nil hCut hlf
    have hdl : lf.dropLast ∈ T.S := hCut.par_mem lf (Finset.mem_union_right _ hlf) hlfne
    have hj1lt : j + 1 < lf.length := by omega
    have hEq : u ++ [lf[j]] = lf.take (j + 1) := by
      rw [hudef, List.take_succ_eq_append_getElem hjlt]
    rw [hEq]
    have hpre : lf.take (j + 1) <+: lf.dropLast := by
      have : lf.take (j + 1) = (lf.dropLast).take (j + 1) := by
        rw [List.dropLast_eq_take, List.take_take]; congr 1; omega
      rw [this]; exact List.take_prefix (j + 1) _
    exact SCCutsPre.prefix_mem_S hCut lf.dropLast hdl _ hpre
  have hnextA : lf[j] ∈ A := Finset.mem_filter.2 ⟨Finset.mem_univ _, hnextS⟩
  have hpc_le : SCHeat.occMsg S' lamT (u ++ [lf[j]]) ≤ (d : ℝ)⁻¹ + δ := by
    have hcl := (abs_le.1 (hkid_close lf[j] hnextA)).1
    linarith
  set Kd : ℝ := max 1 ((d : ℝ) * lamc d) with hKddef
  set M : ℝ := (d : ℝ)⁻¹ + Kd * δ with hMdef
  have hM0 : 0 ≤ M := by
    have : (1 : ℝ) ≤ Kd := le_max_left _ _
    positivity
  have h1 : SCHeat.occMsg S' lamT u ≤ M := by
    have : (d : ℝ) * lamc d ≤ Kd := le_max_right _ _
    nlinarith [hpu_le]
  have h2 : SCHeat.occMsg S' lamT (u ++ [lf[j]]) ≤ M := by
    have : (1 : ℝ) ≤ Kd := le_max_left _ _
    nlinarith [hpc_le]
  have hstep : SCHeat.msgRow S' lamT u lf[j] ≤ M := by
    unfold SCHeat.msgRow
    calc Real.sqrt (SCHeat.occMsg S' lamT u * SCHeat.occMsg S' lamT (u ++ [lf[j]]))
        ≤ Real.sqrt (M * M) := Real.sqrt_le_sqrt (mul_le_mul h1 h2 (hpm _).1 hM0)
      _ = M := Real.sqrt_mul_self hM0
  have hMeq : M = (d : ℝ)⁻¹ * (1 + ((d : ℝ) * Kd) / (1 + (s : ℝ)) ^ 2) := by
    rw [hMdef, hδdef, div_eq_mul_inv]; field_simp
  rw [hMeq] at hstep
  refine hstep.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have := Real.add_one_le_exp (((d : ℝ) * Kd) / (1 + (s : ℝ)) ^ 2)
  linarith

end bounds

/-! ## Main theorem `N.cut_d3_proof` -/

/-- **[CUT-D3]** (`N.cut_d3`, `overlap.md:66–67`, `C3-overlap.md` Lemma F + Lemma C). -/
theorem N.cut_d3_proof {d : ℕ} (hd : 2 ≤ d) (hCM : SCCutsPre.CutMarkovStmt d) :
    CutD3Stmt d := by
  intro lamLo Kb C₀ ε hlo hKb hε
  obtain ⟨Cw, hCw, hw⟩ := SCAng.sand_width hd
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) < d := by linarith
  have hd0 : (0 : ℝ) < d := by linarith
  have hlog0 : 0 ≤ Real.log (d : ℝ) := (Real.log_pos hd1).le
  set c₁ : ℝ := (d : ℝ) * Cw * Real.sqrt (2 * (Kb : ℝ)) with hc₁def
  have hc₁0 : 0 ≤ c₁ := mul_nonneg (mul_nonneg hd0.le hCw) (Real.sqrt_nonneg _)
  set K1 : ℝ := (d : ℝ) * max 1 ((d : ℝ) * lamc d) with hK1def
  have hK10 : 0 ≤ K1 := mul_nonneg hd0.le (le_trans zero_le_one (le_max_left _ _))
  obtain ⟨Cε, hCε, heps⟩ := SCRP.rp_eps (d := (d : ℝ)) (c := 2 * c₁) (ε := ε) hd1 hε
  set Cbase : ℝ := Real.exp (2 * c₁ * Real.sqrt ((max C₀ (2 * Kb) : ℕ) : ℝ)) with hCbaseDef
  have hCbase0 : 0 ≤ Cbase := (Real.exp_pos _).le
  set Cmain : ℝ := (d : ℝ) ^ (C₀ + 1) * Real.exp (2 * K1) * max Cbase Cε with hCmainDef
  have hCmain0 : 0 ≤ Cmain := by
    have : 0 ≤ max Cbase Cε := le_max_of_le_left hCbase0
    positivity
  refine ⟨Cmain + (d : ℝ), by linarith, ?_⟩
  intro V _ _ G _ hdeg lam O a x pre T hLamOK hCrit _ hCut hBal _ hIntOut _ _ lf hlf σ hσ
  have hbf1 : 1 ≤ bfac ε (SCProb.hcMu G lam) (cutTstList Kb T lf) σ :=
    bfac_ge_one ε _ _ _
  have hbf0 : 0 ≤ bfac ε (SCProb.hcMu G lam) (cutTstList Kb T lf) σ := by linarith
  -- Degenerate case `lam x = 0`: `cutRpW = 0`
  by_cases hlamx : lam x = 0
  · unfold cutRpW
    rw [if_pos (Or.inl hlamx)]
    exact mul_nonneg (mul_nonneg (by linarith) (by positivity)) hbf0
  -- Active case `lam x ≠ 0`
  have hlam0 : ∀ v, 0 ≤ lam v := fun v => by
    rcases hLamOK v with h | h
    · rw [h]
    · linarith [h.1]
  have hCritInt : ∀ γ ∈ T.S, γ ≠ [] → lam (T.lab γ) = lamc d := fun γ hγ hne =>
    hCrit (T.lab γ) (hIntOut γ hγ hne)
  have hlamx_b : lamLo ≤ lam x ∧ lam x ≤ lamc d := (hLamOK x).resolve_left hlamx
  have hlamInt : ∀ γ ∈ T.S, lamLo ≤ lam (T.lab γ) ∧ lam (T.lab γ) ≤ lamc d := fun γ hγ => by
    by_cases hγ0 : γ = []
    · subst hγ0; rwa [hCut.root_lab]
    · rw [hCritInt γ hγ hγ0]
      exact ⟨hlamx_b.1.trans hlamx_b.2, le_rfl⟩
  set S' := SCHeat.pinS T.S T.P T.lab σ
  set lamT : List (Fin (d + 1)) → ℝ := fun γ => lam (T.lab γ)
  set μ := SCProb.hcMu G lam
  have hpos' : ∀ v ∈ S', 0 < lamT v := fun v hv =>
    hlo.trans_le (hlamInt v (Finset.mem_filter.1 hv).1).1
  have hpm : ∀ w, 0 ≤ SCHeat.occMsg S' lamT w ∧ SCHeat.occMsg S' lamT w ≤ 1 :=
    SCHeat.N.h13_route_occ_mem S' lamT hpos'
  -- Bound `truncRoute (msgW …) C₀ lf` via `SCRP.rp_sup` with first-failure split `j*`
  set m := lf.length - C₀ with hmdef
  set δ := lf.take m with hδdef
  have hδlen : δ.length = m := by rw [hδdef, List.length_take]; omega
  set Jtest : Finset ℕ := (Finset.range m).filter (fun j => 1 ≤ j ∧ 2 * Kb ≤ lf.length - j)
  classical
  set Fidx : Finset ℕ := Jtest.filter (fun j =>
    ∃ c : Fin (d + 1), lf.take j ++ [c] ∈ T.S ∧
      tfail μ ⟨T.lab (lf.take j), T.lab (lf.take j ++ [c]),
        cutBranch T (lf.take j ++ [c]), lf.length - j⟩ σ = 1)
  set jStar : ℕ := if hF : Fidx.Nonempty then Fidx.min' hF else min m (lf.length + 1 - 2 * Kb)
    with hjStardef
  set θ : ℕ → ℝ := fun t =>
    if t = 0 then Real.log (d : ℝ)
    else if t < jStar then K1 / (1 + ((lf.length - t : ℕ) : ℝ)) ^ 2
    else c₁ / Real.sqrt ((lf.length : ℝ) - t) with hθdef
  have hfactor : ∀ t (ht : t < δ.length),
      SCHeat.msgW T.S T.P T.lab lamT σ (δ.take t) δ[t] ≤ (d : ℝ)⁻¹ * Real.exp (θ t) := by
    intro t ht
    have htm : t < m := hδlen ▸ ht
    have htlt : t < lf.length := by omega
    have htake : δ.take t = lf.take t := by rw [hδdef, List.take_take]; congr 1; omega
    have hget : δ[t] = lf[t] := by simp only [hδdef, List.getElem_take]
    rw [htake, hget]
    unfold SCHeat.msgW
    by_cases ht0 : t = 0
    · subst ht0
      simp only [hθdef, if_true, Real.exp_log hd0]
      rw [inv_mul_cancel₀ hd0.ne']
      unfold SCHeat.msgRow
      rw [Real.sqrt_le_one]
      exact mul_le_one₀ (hpm _).2 (hpm _).1 (hpm _).2
    · have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht0
      simp only [hθdef, if_neg ht0]
      by_cases hlt : t < jStar
      · rw [if_pos hlt]
        have htJ : t ∈ Jtest := by
          refine Finset.mem_filter.2 ⟨Finset.mem_range.2 htm, ht1, ?_⟩
          by_cases hF : Fidx.Nonempty
          · have hjF : jStar ∈ Fidx := by rw [hjStardef, dif_pos hF]; exact Finset.min'_mem Fidx hF
            have hjJ : jStar ∈ Jtest := (Finset.mem_filter.1 hjF).1
            have hj2 : 2 * Kb ≤ lf.length - jStar := (Finset.mem_filter.1 hjJ).2.2
            omega
          · have hjEq : jStar = min m (lf.length + 1 - 2 * Kb) := by rw [hjStardef, dif_neg hF]
            omega
        have htNotF : t ∉ Fidx := by
          intro htF
          have hF : Fidx.Nonempty := ⟨t, htF⟩
          have hle : jStar ≤ t := by rw [hjStardef, dif_pos hF]; exact Finset.min'_le Fidx t htF
          omega
        have hpass : ∀ c : Fin (d + 1), lf.take t ++ [c] ∈ T.S →
            |tval μ ⟨T.lab (lf.take t), T.lab (lf.take t ++ [c]),
              cutBranch T (lf.take t ++ [c]), lf.length - t⟩ σ| ≤
              (((1 : ℝ) + ((lf.length - t : ℕ) : ℝ)) ^ 2)⁻¹ := by
          intro c hcS
          by_contra hbad
          push Not at hbad
          apply htNotF
          refine Finset.mem_filter.2 ⟨htJ, c, hcS, ?_⟩
          unfold tfail; dsimp only; rw [if_pos hbad]
        exact passing_step_bound hd G hdeg hCM hlo hlam0 hKb hCut hBal hlamInt hCritInt hσ hlf
          ht1 (Finset.mem_filter.1 htJ).2.2 htlt hpass
      · rw [if_neg hlt]
        exact bal_step_bound hd hdeg hlo hCw hw hKb hCut hBal hlamInt hCritInt σ hlf ht1 htlt
  have hrp : SCRP.truncRoute (SCHeat.msgW T.S T.P T.lab lamT σ) C₀ lf ≤
      ((d : ℝ)⁻¹) ^ m * Real.exp (∑ t ∈ Finset.range m, θ t) := by
    unfold SCRP.truncRoute
    rw [← hmdef, ← hδdef]
    simpa [hδlen] using SCRP.rp_sup (SCHeat.msgW T.S T.P T.lab lamT σ)
      (SCHeat.msgW_nonneg T.S T.P T.lab lamT σ) hd0 θ δ hfactor
  -- Bound `∑ t ∈ range m, θ t` in three pieces
  have hsum_split : ∑ t ∈ Finset.range m, θ t =
      (∑ t ∈ Finset.range m, if t = 0 then Real.log (d : ℝ) else 0) +
      (∑ t ∈ Finset.range m, if 1 ≤ t ∧ t < jStar then
        K1 / (1 + ((lf.length - t : ℕ) : ℝ)) ^ 2 else 0) +
      (∑ t ∈ Finset.range m, if 1 ≤ t ∧ jStar ≤ t then
        c₁ / Real.sqrt ((lf.length : ℝ) - t) else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [hθdef]
    by_cases ht0 : t = 0
    · subst ht0; simp
    · have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht0
      by_cases hlt : t < jStar
      · have hge : ¬ jStar ≤ t := by omega
        simp [ht0, ht1, hlt, hge]
      · have hge : jStar ≤ t := by omega
        simp [ht0, ht1, hlt, hge]
  have hpiece1 : (∑ t ∈ Finset.range m, if t = 0 then Real.log (d : ℝ) else 0) ≤ Real.log (d : ℝ) := by
    rw [Finset.sum_ite_eq']
    split_ifs <;> linarith
  have hpiece2 : (∑ t ∈ Finset.range m, if 1 ≤ t ∧ t < jStar then
      K1 / (1 + ((lf.length - t : ℕ) : ℝ)) ^ 2 else 0) ≤ 2 * K1 := by
    rw [← Finset.sum_filter]
    have hmap : ∑ t ∈ (Finset.range m).filter (fun t => 1 ≤ t ∧ t < jStar),
        K1 / (1 + ((lf.length - t : ℕ) : ℝ)) ^ 2 ≤
        ∑ s ∈ Finset.range (lf.length + 1), K1 / (1 + (s : ℝ)) ^ 2 := by
      set S1 := (Finset.range m).filter (fun t => 1 ≤ t ∧ t < jStar)
      have hinj : Set.InjOn (fun t => lf.length - t) (S1 : Set ℕ) := by
        intro t₁ ht₁ t₂ ht₂ heq
        dsimp only at heq
        have h1 : t₁ < m := Finset.mem_range.1 (Finset.mem_filter.1 ht₁).1
        have h2 : t₂ < m := Finset.mem_range.1 (Finset.mem_filter.1 ht₂).1
        omega
      have himg : ∑ s ∈ S1.image (fun t => lf.length - t), K1 / (1 + (s : ℝ)) ^ 2 =
          ∑ t ∈ S1, K1 / (1 + ((lf.length - t : ℕ) : ℝ)) ^ 2 :=
        Finset.sum_image hinj
      rw [← himg]
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.2 fun t ht => ?_)
        (fun s _ _ => by positivity)
      have htm : t < m := Finset.mem_range.1 (Finset.mem_filter.1 ht).1
      exact Finset.mem_range.2 (by omega)
    have hinv2 : ∑ s ∈ Finset.range (lf.length + 1), K1 / (1 + (s : ℝ)) ^ 2 ≤ 2 * K1 := by
      have heq : ∑ s ∈ Finset.range (lf.length + 1), K1 / (1 + (s : ℝ)) ^ 2 =
          K1 * ∑ s ∈ Finset.range (lf.length + 1), (((s : ℝ) + 1) ^ 2)⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => by rw [div_eq_mul_inv, add_comm (1 : ℝ)]
      rw [heq]
      have hle2 : ∑ s ∈ Finset.range (lf.length + 1), (((s : ℝ) + 1) ^ 2)⁻¹ ≤ 2 := by
        have h := SCArms.sum_inv_sq_le (lf.length + 1)
        have hpos : (0 : ℝ) ≤ 2 / (((lf.length + 1 : ℕ) : ℝ) + 1) := by positivity
        linarith
      nlinarith
    exact hmap.trans hinv2
  have hpiece3 : (∑ t ∈ Finset.range m, if 1 ≤ t ∧ jStar ≤ t then
      c₁ / Real.sqrt ((lf.length : ℝ) - t) else 0) ≤ 2 * c₁ * Real.sqrt ((lf.length - jStar : ℕ) : ℝ) := by
    rw [← Finset.sum_filter]
    have hmap : ∑ t ∈ (Finset.range m).filter (fun t => 1 ≤ t ∧ jStar ≤ t),
        c₁ / Real.sqrt ((lf.length : ℝ) - t) ≤
        ∑ k ∈ Finset.range (lf.length - jStar), c₁ / Real.sqrt ((k : ℝ) + 1) := by
      set S2 := (Finset.range m).filter (fun t => 1 ≤ t ∧ jStar ≤ t)
      have hcongr : ∑ t ∈ S2, c₁ / Real.sqrt ((lf.length : ℝ) - t) =
          ∑ t ∈ S2, c₁ / Real.sqrt (((lf.length - 1 - t : ℕ) : ℝ) + 1) := by
        refine Finset.sum_congr rfl fun t ht => ?_
        have htm : t < m := Finset.mem_range.1 (Finset.mem_filter.1 ht).1
        have hcast : ((lf.length - 1 - t : ℕ) : ℝ) + 1 = (lf.length : ℝ) - t := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
        rw [hcast]
      have hinj : Set.InjOn (fun t => lf.length - 1 - t) (S2 : Set ℕ) := by
        intro t₁ ht₁ t₂ ht₂ heq
        dsimp only at heq
        have h1 : t₁ < m := Finset.mem_range.1 (Finset.mem_filter.1 ht₁).1
        have h2 : t₂ < m := Finset.mem_range.1 (Finset.mem_filter.1 ht₂).1
        omega
      have himg : ∑ k ∈ S2.image (fun t => lf.length - 1 - t), c₁ / Real.sqrt ((k : ℝ) + 1) =
          ∑ t ∈ S2, c₁ / Real.sqrt (((lf.length - 1 - t : ℕ) : ℝ) + 1) :=
        Finset.sum_image hinj
      rw [hcongr, ← himg]
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.2 fun t ht => ?_)
        (fun k _ _ => by positivity)
      have htm : t < m := Finset.mem_range.1 (Finset.mem_filter.1 ht).1
      have hjle : jStar ≤ t := (Finset.mem_filter.1 ht).2.2
      exact Finset.mem_range.2 (by omega)
    have hsqrt : ∑ k ∈ Finset.range (lf.length - jStar), c₁ / Real.sqrt ((k : ℝ) + 1) ≤
        2 * c₁ * Real.sqrt ((lf.length - jStar : ℕ) : ℝ) := by
      have heq : ∑ k ∈ Finset.range (lf.length - jStar), c₁ / Real.sqrt ((k : ℝ) + 1) =
          c₁ * ∑ k ∈ Finset.range (lf.length - jStar), 1 / Real.sqrt ((k : ℝ) + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [heq]
      have h := SCRP.sum_inv_sqrt_le (lf.length - jStar)
      nlinarith
    exact hmap.trans hsqrt
  have hsum_le : ∑ t ∈ Finset.range m, θ t ≤
      Real.log (d : ℝ) + 2 * K1 + 2 * c₁ * Real.sqrt ((lf.length - jStar : ℕ) : ℝ) := by
    rw [hsum_split]; linarith
  -- Bound the tail exponential by `max Cbase Cε * bfac`
  have htail : Real.exp (2 * c₁ * Real.sqrt ((lf.length - jStar : ℕ) : ℝ)) ≤
      max Cbase Cε * bfac ε μ (cutTstList Kb T lf) σ := by
    by_cases hF : Fidx.Nonempty
    · have hjF : jStar ∈ Fidx := by rw [hjStardef, dif_pos hF]; exact Finset.min'_mem Fidx hF
      obtain ⟨hjJ, c, hcS, hfail⟩ := Finset.mem_filter.1 hjF
      obtain ⟨hjm, hj1, hjs⟩ := Finset.mem_filter.1 hjJ
      have hjlt : jStar < lf.length := by omega
      set tStar : Tst V d :=
        ⟨T.lab (lf.take jStar), T.lab (lf.take jStar ++ [c]),
          cutBranch T (lf.take jStar ++ [c]), lf.length - jStar⟩
      have htMem : tStar ∈ cutTstList Kb T lf := by
        unfold cutTstList
        refine List.mem_flatMap.2 ⟨jStar, List.mem_range.2 hjlt, ?_⟩
        rw [if_pos ⟨hj1, hjs⟩]
        exact List.mem_filterMap.2 ⟨c, List.mem_finRange c, by simp [hcS, tStar]⟩
      have hbf : (d : ℝ) ^ (ε * ((lf.length - jStar : ℕ) : ℝ)) ≤
          bfac ε μ (cutTstList Kb T lf) σ :=
        rpow_le_bfac_of_fail ε μ htMem σ hfail
      calc Real.exp (2 * c₁ * Real.sqrt ((lf.length - jStar : ℕ) : ℝ))
          ≤ Cε * (d : ℝ) ^ (ε * ((lf.length - jStar : ℕ) : ℝ)) := heps (lf.length - jStar)
        _ ≤ Cε * bfac ε μ (cutTstList Kb T lf) σ := mul_le_mul_of_nonneg_left hbf hCε.le
        _ ≤ max Cbase Cε * bfac ε μ (cutTstList Kb T lf) σ :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hbf0
    · have hjEq : jStar = min m (lf.length + 1 - 2 * Kb) := by rw [hjStardef, dif_neg hF]
      have hrem : lf.length - jStar ≤ max C₀ (2 * Kb) := by omega
      have hleB : Real.exp (2 * c₁ * Real.sqrt ((lf.length - jStar : ℕ) : ℝ)) ≤ Cbase := by
        rw [hCbaseDef]
        refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (by exact_mod_cast hrem)) (by linarith))
      calc Real.exp (2 * c₁ * Real.sqrt ((lf.length - jStar : ℕ) : ℝ))
          ≤ Cbase := hleB
        _ ≤ Cbase * bfac ε μ (cutTstList Kb T lf) σ := le_mul_of_one_le_right hCbase0 hbf1
        _ ≤ max Cbase Cε * bfac ε μ (cutTstList Kb T lf) σ :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hbf0
  -- Combine `d * (d⁻¹)^m ≤ d^{C₀+1} * (d⁻¹)^|lf|`
  have hpow : (d : ℝ) * ((d : ℝ)⁻¹) ^ m ≤ (d : ℝ) ^ (C₀ + 1) * ((d : ℝ)⁻¹) ^ lf.length := by
    obtain ⟨e, he⟩ : ∃ e, lf.length = m + e := ⟨lf.length - m, by omega⟩
    have heC : e ≤ C₀ := by omega
    have hinv : (d : ℝ) ^ e * ((d : ℝ)⁻¹) ^ e = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hd0.ne', one_pow]
    calc (d : ℝ) * ((d : ℝ)⁻¹) ^ m
        = (d : ℝ) * ((d : ℝ)⁻¹) ^ m * ((d : ℝ) ^ e * ((d : ℝ)⁻¹) ^ e) := by rw [hinv, mul_one]
      _ = (d : ℝ) ^ (e + 1) * ((d : ℝ)⁻¹) ^ lf.length := by
          rw [he, pow_add ((d : ℝ)⁻¹) m e, pow_succ (d : ℝ) e]; ring
      _ ≤ (d : ℝ) ^ (C₀ + 1) * ((d : ℝ)⁻¹) ^ lf.length :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hd1.le (by omega)) (by positivity)
  have htrunc : SCRP.truncRoute (SCHeat.msgW T.S T.P T.lab lamT σ) C₀ lf ≤
      Cmain * ((d : ℝ)⁻¹) ^ lf.length * bfac ε μ (cutTstList Kb T lf) σ := by
    calc SCRP.truncRoute (SCHeat.msgW T.S T.P T.lab lamT σ) C₀ lf
        ≤ ((d : ℝ)⁻¹) ^ m * Real.exp (∑ t ∈ Finset.range m, θ t) := hrp
      _ ≤ ((d : ℝ)⁻¹) ^ m * Real.exp (Real.log (d : ℝ) + 2 * K1 +
            2 * c₁ * Real.sqrt ((lf.length - jStar : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hsum_le) (by positivity)
      _ = ((d : ℝ) * ((d : ℝ)⁻¹) ^ m) * Real.exp (2 * K1) *
            Real.exp (2 * c₁ * Real.sqrt ((lf.length - jStar : ℕ) : ℝ)) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_log hd0]; ring
      _ ≤ ((d : ℝ) ^ (C₀ + 1) * ((d : ℝ)⁻¹) ^ lf.length) * Real.exp (2 * K1) *
            (max Cbase Cε * bfac ε μ (cutTstList Kb T lf) σ) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le) htail
            (Real.exp_pos _).le (by positivity)
      _ = Cmain * ((d : ℝ)⁻¹) ^ lf.length * bfac ε μ (cutTstList Kb T lf) σ := by
          rw [hCmainDef]; ring
  -- Include the depth-1 boundary-predecessor bonus term in `cutRpW`
  unfold cutRpW
  rw [if_neg (by push Not; exact ⟨hlamx, hlf⟩)]
  have hbonus : (if lf.length = 1 then (1 : ℝ) else 0) ≤
      (d : ℝ) * ((d : ℝ)⁻¹) ^ lf.length * bfac ε μ (cutTstList Kb T lf) σ := by
    split_ifs with h1
    · rw [h1, pow_one, mul_inv_cancel₀ hd0.ne', one_mul]; exact hbf1
    · exact mul_nonneg (mul_nonneg hd0.le (by positivity)) hbf0
  linarith

end CritFPTAS.SCOverlap
