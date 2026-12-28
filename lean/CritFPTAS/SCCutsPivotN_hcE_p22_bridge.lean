import CritFPTAS.SCCutsPivotDefs

/-!
# CUTS-PIVOT node 8 `hcE_p22_bridge` (`proof/cuts.md:283–288`)

Proves `HcEP22BridgeStmt d` given `IndPathGeomStmt d`: the hard-core law of `P.GS` on `P.S`
is the law `muC (indGS P) d` on `↥P.S`, transported along `Subtype.val`. The subtype bijection
follows `SCCutsULN_hcE_exH_eq_hcMu.lean:104–169` (private there, so adapted here).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CritFPTAS.SCCutsPivot.N

open CritFPTAS.SCCutsPivot

section bridge

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-- Independent sets of `indGS P` biject with those of `P.GS` inside `P.S`
(`SCCutsULN_hcE_exH_eq_hcMu.lean:104`). -/
private lemma sum_indep_indGS (P : DirectedProblem V d) (b : V → ℝ) (g : Finset V → ℝ) :
    (∑ I ∈ indepSets (indGS P) (univ : Finset ↥P.S),
        (∏ v ∈ I, b v.1) * g (I.map (Function.Embedding.subtype (· ∈ P.S)))) =
      ∑ J ∈ indepSets P.GS P.S, (∏ v ∈ J, b v) * g J := by
  refine Finset.sum_bij' (fun I _ => I.map (Function.Embedding.subtype (· ∈ P.S)))
    (fun J _ => univ.filter (fun v : ↥P.S => v.1 ∈ J)) ?_ ?_ ?_ ?_ ?_
  · intro I hI
    rw [SCClock.mem_indepSets] at hI ⊢
    refine ⟨fun x hx => ?_, fun x hx y hy hadj => ?_⟩
    · rcases mem_map.1 hx with ⟨v, -, rfl⟩
      exact v.2
    · rcases mem_map.1 hx with ⟨u, hu, rfl⟩
      rcases mem_map.1 hy with ⟨v, hv, rfl⟩
      exact hI.2 u hu v hv hadj
  · intro J hJ
    rw [SCClock.mem_indepSets] at hJ ⊢
    exact ⟨subset_univ _, fun u hu v hv hadj =>
      hJ.2 u.1 (mem_filter.1 hu).2 v.1 (mem_filter.1 hv).2 hadj⟩
  · intro I _
    ext v
    simp
  · intro J hJ
    rw [SCClock.mem_indepSets] at hJ
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact hv
    · intro hx
      exact ⟨⟨x, hJ.1 hx⟩, hx, rfl⟩
  · intro I _
    rw [Finset.prod_map]
    rfl

/-- Expectations under `muC (indGS P) d` are `SCClock.hcE` on `P.GS`, `P.S`
(`proof/cuts.md:283–288`). -/
private lemma sum_muC_indGS (P : DirectedProblem V d) (g : Finset V → ℝ) :
    (∑ σ : ↥P.S → Bool, SCCutsPre.muC (indGS P) d σ *
        g ((SCProb.occSet σ).map (Function.Embedding.subtype (· ∈ P.S)))) =
      SCClock.hcE P.GS (fun _ => lamc d) P.S g := by
  have htr : ∀ g : Finset V → ℝ,
      (∑ σ : ↥P.S → Bool, SCProb.hcWeight (indGS P) (fun _ => lamc d) σ *
        g ((SCProb.occSet σ).map (Function.Embedding.subtype (· ∈ P.S)))) =
        ∑ J ∈ indepSets P.GS P.S, (∏ v ∈ J, lamc d) * g J := fun g =>
    (SCProb.hc_transfer (indGS P) (fun _ => lamc d) univ (fun z hz => absurd (mem_univ z) hz)
      (fun J' => g (J'.map (Function.Embedding.subtype (· ∈ P.S))))).trans
      (sum_indep_indGS P (fun _ => lamc d) g)
  have hden := htr (fun _ => 1)
  simp only [mul_one] at hden
  unfold SCCutsPre.muC SCProb.hcMu SCClock.hcE SCClock.Zw
  rw [← htr g, ← hden, Finset.sum_div]
  exact Finset.sum_congr rfl fun σ _ => by ring

/-- `occB` on `↥P.S` is `SCClock.occ` of the pushed-forward occupied set. -/
private lemma occB_eq_occ (P : DirectedProblem V d) (i : ↥P.S) (σ : ↥P.S → Bool) :
    SCCutsPre.occB i σ =
      SCClock.occ i.1 ((SCProb.occSet σ).map (Function.Embedding.subtype (· ∈ P.S))) := by
  have hmem : i.1 ∈ (SCProb.occSet σ).map (Function.Embedding.subtype (· ∈ P.S)) ↔
      σ i = true := by
    simp [SCProb.occSet]
  unfold SCCutsPre.occB SCClock.occ
  by_cases h : σ i = true
  · simp [h, hmem.2 h]
  · have h' : i.1 ∉ (SCProb.occSet σ).map (Function.Embedding.subtype (· ∈ P.S)) :=
      fun hm => h (hmem.1 hm)
    simp [h, h']

/-- Agreement on `L'` is agreement of pushed-forward occupied sets on `L`
(`SCCutsULN_hcE_exH_eq_hcMu.lean:274`). -/
private lemma agree_iff (P : DirectedProblem V d) (L' : Finset ↥P.S) (L : Finset V)
    (hL : ∀ v : ↥P.S, v ∈ L' ↔ v.1 ∈ L) (τ σ : ↥P.S → Bool) :
    (∀ z ∈ L', τ z = σ z) ↔
      (SCProb.occSet τ).map (Function.Embedding.subtype (· ∈ P.S)) ∩ L =
        (SCProb.occSet σ).map (Function.Embedding.subtype (· ∈ P.S)) ∩ L := by
  constructor
  · intro h
    ext x
    simp only [mem_inter, mem_map, Function.Embedding.coe_subtype, SCProb.occSet,
      mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨z, hzτ, rfl⟩, hxL⟩
      exact ⟨⟨z, by rwa [← h z ((hL z).2 hxL)], rfl⟩, hxL⟩
    · rintro ⟨⟨z, hzσ, rfl⟩, hxL⟩
      exact ⟨⟨z, by rwa [h z ((hL z).2 hxL)], rfl⟩, hxL⟩
  · intro h z hz
    have hzL : z.1 ∈ L := (hL z).1 hz
    have hx := Finset.ext_iff.1 h z.1
    simp only [mem_inter, mem_map, Function.Embedding.coe_subtype, SCProb.occSet,
      mem_filter, mem_univ, true_and, Subtype.exists, exists_and_right, exists_eq_right] at hx
    have hiff : τ z = true ↔ σ z = true := by
      constructor
      · intro hτ
        exact (hx.1 ⟨⟨z.2, hτ⟩, hzL⟩).1.2
      · intro hσ
        exact (hx.2 ⟨⟨z.2, hσ⟩, hzL⟩).1.2
    cases hτ : τ z <;> cases hσ : σ z <;> simp_all

/-- Conditional occupancy on `↥P.S` equals `condOccOn` on `P.GS`, `P.S`
(`proof/cuts.md:285`). -/
private lemma condE_eq_condOccOn (P : DirectedProblem V d) (L' : Finset ↥P.S) (L : Finset V)
    (hL : ∀ v : ↥P.S, v ∈ L' ↔ v.1 ∈ L) (x : ↥P.S) (σ : ↥P.S → Bool) :
    SCCutsPre.condE (SCCutsPre.muC (indGS P) d) L' (SCCutsPre.occB x) σ =
      condOccOn P.GS (fun _ => lamc d) P.S L
        ((SCProb.occSet σ).map (Function.Embedding.subtype (· ∈ P.S)) ∩ L) x.1 := by
  set ω := (SCProb.occSet σ).map (Function.Embedding.subtype (· ∈ P.S)) ∩ L
  have hnum : (∑ τ : ↥P.S → Bool, if (∀ z ∈ L', τ z = σ z) then
        SCCutsPre.muC (indGS P) d τ * SCCutsPre.occB x τ else 0) =
      SCClock.hcE P.GS (fun _ => lamc d) P.S
        (fun J => if J ∩ L = ω then SCClock.occ x.1 J else 0) := by
    rw [← sum_muC_indGS P]
    refine Finset.sum_congr rfl fun τ _ => ?_
    by_cases h : ∀ z ∈ L', τ z = σ z
    · rw [if_pos h, if_pos ((agree_iff P L' L hL τ σ).1 h), occB_eq_occ]
    · rw [if_neg h, if_neg (fun h' => h ((agree_iff P L' L hL τ σ).2 h')), mul_zero]
  have hden : (∑ τ : ↥P.S → Bool, if (∀ z ∈ L', τ z = σ z) then
        SCCutsPre.muC (indGS P) d τ else 0) =
      SCClock.hcE P.GS (fun _ => lamc d) P.S (fun J => if J ∩ L = ω then 1 else 0) := by
    rw [← sum_muC_indGS P]
    refine Finset.sum_congr rfl fun τ _ => ?_
    by_cases h : ∀ z ∈ L', τ z = σ z
    · rw [if_pos h, if_pos ((agree_iff P L' L hL τ σ).1 h), mul_one]
    · rw [if_neg h, if_neg (fun h' => h ((agree_iff P L' L hL τ σ).2 h')), mul_zero]
  unfold SCCutsPre.condE condOccOn
  rw [hnum, hden]

/-- `P.GS` and `P.G` have the same independent subsets of `P.S`. -/
private lemma indepSets_GS_S (P : DirectedProblem V d) :
    indepSets P.GS P.S = indepSets P.G P.S := by
  ext I
  simp only [SCClock.mem_indepSets]
  exact and_congr_right fun hS =>
    ⟨fun h x hx y hy hadj => h x hx y hy ⟨hadj, hS hx, hS hy⟩,
      fun h x hx y hy hadj => h x hx y hy hadj.1⟩

/-- Marginals of `muC (indGS P) d` are `AH.gibbsMarg` (`AHBias.lean:90`). -/
private lemma ex_occB_eq_gibbsMarg (P : DirectedProblem V d) (y : ↥P.S) :
    SCCutsPre.Ex (SCCutsPre.muC (indGS P) d) (SCCutsPre.occB y) = AH.gibbsMarg P y.1 := by
  have h1 : SCCutsPre.Ex (SCCutsPre.muC (indGS P) d) (SCCutsPre.occB y) =
      SCClock.hcE P.GS (fun _ => lamc d) P.S (SCClock.occ y.1) := by
    unfold SCCutsPre.Ex
    rw [← sum_muC_indGS P]
    exact Finset.sum_congr rfl fun σ _ => by rw [occB_eq_occ]
  rw [h1]
  unfold SCClock.hcE AH.gibbsMarg AH.hardcoreProb
  rw [SCClock.Zw_const]
  unfold Z
  rw [indepSets_GS_S P]
  congr 1
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Finset.prod_const]
  unfold SCClock.occ
  split_ifs <;> simp

end bridge


/-- Node 8 (`proof/cuts.md:283–288`): exact MGF and path-bias bridge between `P.S` and `↥P.S`. -/
theorem hcE_p22_bridge_proof {d : ℕ} (hd : 2 ≤ d) (hgeom : IndPathGeomStmt d) :
    HcEP22BridgeStmt d := by
  intro V _ _ P l hlive c
  obtain ⟨-, -, -, hLS, hL_iff, hXS, hX_iff⟩ := hgeom V P l hlive
  let emb : ↥P.S ↪ V := Function.Embedding.subtype (· ∈ P.S)
  have hL_map : ((liftPath P l).reverse.toFinset).map emb = l.toFinset := by
    ext x
    simp only [mem_map, emb, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact (hL_iff v).1 hv
    · intro hx
      exact ⟨⟨x, hLS x hx⟩, (hL_iff ⟨x, hLS x hx⟩).2 hx, rfl⟩
  have hsumL : ∀ f : V → ℝ,
      ∑ a ∈ l.toFinset, f a = ∑ a ∈ (liftPath P l).reverse.toFinset, f a.1 := by
    intro f
    rw [← hL_map, Finset.sum_map]
    rfl
  have hXf_map : ∀ a : ↥P.S, (SCForest.exX P l).filter (fun x => P.GS.Adj a.1 x) =
      ((SCCutsPre.exRoots (indGS P) (liftPath P l).reverse).filter
        (fun x => (indGS P).Adj a x)).map emb := by
    intro a
    ext x
    simp only [mem_filter, mem_map, emb, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨hx, hadj⟩
      exact ⟨⟨x, hXS x hx⟩, ⟨(hX_iff ⟨x, hXS x hx⟩).2 hx, hadj⟩, rfl⟩
    · rintro ⟨v, ⟨hv, hadj⟩, rfl⟩
      exact ⟨(hX_iff v).1 hv, hadj⟩
  refine ⟨?_, ?_⟩
  · -- the MGF identity
    set Φ : Finset V → ℝ := fun I => Real.exp (c *
      ∑ a ∈ l.toFinset, if a ∈ I then 0 else
        ∑ x ∈ (SCForest.exX P l).filter (fun x => P.GS.Adj a x),
          (condOccOn P.GS (fun _ => lamc d) P.S l.toFinset (I ∩ l.toFinset) x -
            AH.pd d) ^ 2) with hΦ
    set F : (↥P.S → Bool) → ℝ := fun σ => c *
      ∑ a ∈ (liftPath P l).reverse.toFinset, if σ a then 0 else
        ∑ x ∈ (SCCutsPre.exRoots (indGS P) (liftPath P l).reverse).filter
            (fun x => (indGS P).Adj a x),
          (SCCutsPre.condE (SCCutsPre.muC (indGS P) d)
            (liftPath P l).reverse.toFinset (SCCutsPre.occB x) σ - AH.pd d) ^ 2 with hF
    have hF_eq : ∀ σ : ↥P.S → Bool,
        Real.exp (F σ) = Φ ((SCProb.occSet σ).map emb) := by
      intro σ
      simp only [hF, hΦ]
      congr 2
      rw [hsumL]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hmem : (a.1 ∈ (SCProb.occSet σ).map emb) ↔ σ a = true := by
        simp [emb, SCProb.occSet]
      by_cases hσa : σ a = true
      · rw [if_pos hσa, if_pos (hmem.2 hσa)]
      · rw [if_neg hσa, if_neg (fun h => hσa (hmem.1 h)), hXf_map a, Finset.sum_map]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [condE_eq_condOccOn P (liftPath P l).reverse.toFinset l.toFinset hL_iff x σ]
        rfl
    have hsum_eq : (∑ σ : ↥P.S → Bool, SCCutsPre.muC (indGS P) d σ * Real.exp (F σ)) =
        SCClock.hcE P.GS (fun _ => lamc d) P.S Φ := by
      rw [← sum_muC_indGS P Φ]
      exact Finset.sum_congr rfl fun σ _ => by rw [hF_eq]
    have hprob := SCProb.hcMu_prob (indGS P) (fun _ => lamc d) (fun _ => (lamc_pos hd).le)
    have hpos : 0 < ∑ σ : ↥P.S → Bool, SCCutsPre.muC (indGS P) d σ * Real.exp (F σ) := by
      obtain ⟨σ0, -, hσ0⟩ : ∃ σ ∈ (univ : Finset (↥P.S → Bool)),
          0 < SCCutsPre.muC (indGS P) d σ := by
        by_contra h
        push Not at h
        have h0 : ∑ σ, SCCutsPre.muC (indGS P) d σ ≤ 0 := Finset.sum_nonpos h
        have h1 : ∑ σ, SCCutsPre.muC (indGS P) d σ = 1 := hprob.2
        linarith
      exact Finset.sum_pos' (fun σ _ => mul_nonneg (hprob.1 σ) (Real.exp_pos _).le)
        ⟨σ0, mem_univ _, mul_pos hσ0 (Real.exp_pos _)⟩
    show SCClock.hcE P.GS (fun _ => lamc d) P.S Φ =
      Real.exp (Real.log (∑ σ : ↥P.S → Bool, SCCutsPre.muC (indGS P) d σ * Real.exp (F σ)))
    rw [Real.exp_log hpos, hsum_eq]
  · -- the path-bias identity
    unfold graphPathBias pathBias AH.vertexCost AH.biasAt
    rw [hsumL]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hN : (insert a ((indGS P).neighborFinset a)).map emb =
        insert a.1 (P.GS.neighborFinset a.1) := by
      rw [Finset.map_insert]
      congr 1
      ext x
      simp only [mem_map, SimpleGraph.mem_neighborFinset, emb, Function.Embedding.coe_subtype]
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact hv
      · intro hx
        exact ⟨⟨x, hx.2.2⟩, hx, rfl⟩
    rw [← hN, Finset.sum_map]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [ex_occB_eq_gibbsMarg P y]
    rfl

end CritFPTAS.SCCutsPivot.N
