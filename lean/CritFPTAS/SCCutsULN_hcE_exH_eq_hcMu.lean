import CritFPTAS.SCCutsULDefs
import CritFPTAS.snprobFinal

/-!
# CUTS-UL node `hcE_exH_eq_hcMu` (`proof/cuts.md:24-26`)

Proves `HcEExHEqStmt d` given `IndGraphBridgeStmt d`: `LamExt` on `↥P.S` and exact equality
between `SCClock.hcE (exH P l) b univ` and `Real.exp (SCPositive.logMGF (hcMu (indGS P) (extLam P l b)) ...)`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CritFPTAS.SCCutsUL.N

open CritFPTAS.SCCutsUL

/-- Factor out vertices outside `U` when every edge of `H` lies inside `U` (`proof/cuts.md:24-26`). -/
private lemma sum_indep_univ_eq_mul {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (U : Finset V) (b : V → ℝ)
    (hiso : ∀ x y, H.Adj x y → x ∈ U ∧ y ∈ U)
    (f : Finset V → ℝ) (hf : ∀ I : Finset V, f I = f (I ∩ U)) :
    (∑ I ∈ indepSets H univ, (∏ v ∈ I, b v) * f I) =
      (∑ J ∈ indepSets H U, (∏ v ∈ J, b v) * f J) *
        ∑ K ∈ (univ \ U).powerset, ∏ v ∈ K, b v := by
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  refine Finset.sum_bij' (fun I _ => (I ∩ U, I \ U)) (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
  · intro I hI
    rw [SCClock.mem_indepSets] at hI
    rw [mem_product, SCClock.mem_indepSets, mem_powerset]
    refine ⟨⟨inter_subset_right, fun x hx y hy =>
        hI.2 x (mem_inter.1 hx).1 y (mem_inter.1 hy).1⟩,
      sdiff_subset_sdiff (subset_univ I) subset_rfl⟩
  · intro p hp
    rw [mem_product, SCClock.mem_indepSets, mem_powerset] at hp
    rw [SCClock.mem_indepSets]
    refine ⟨subset_univ _, fun x hx y hy hadj => ?_⟩
    have ⟨hxU, hyU⟩ := hiso x y hadj
    have hx2 : x ∉ p.2 := fun h => (mem_sdiff.1 (hp.2 h)).2 hxU
    have hy2 : y ∉ p.2 := fun h => (mem_sdiff.1 (hp.2 h)).2 hyU
    have hx1 : x ∈ p.1 := (mem_union.1 hx).resolve_right hx2
    have hy1 : y ∈ p.1 := (mem_union.1 hy).resolve_right hy2
    exact hp.1.2 x hx1 y hy1 hadj
  · intro I _
    ext x
    by_cases hx : x ∈ U <;> simp [hx]
  · intro p hp
    rw [mem_product, SCClock.mem_indepSets, mem_powerset] at hp
    refine Prod.ext ?_ ?_
    · ext x
      simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨hx | hx, hxU⟩
        · exact hx
        · exact absurd hxU (mem_sdiff.1 (hp.2 hx)).2
      · intro hx
        exact ⟨Or.inl hx, hp.1.1 hx⟩
    · ext x
      simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨hx | hx, hxU⟩
        · exact absurd (hp.1.1 hx) hxU
        · exact hx
      · intro hx
        exact ⟨Or.inr hx, (mem_sdiff.1 (hp.2 hx)).2⟩
  · intro I _
    have hdisj : Disjoint (I ∩ U) (I \ U) :=
      Finset.disjoint_left.2 fun x hx1 hx2 => (mem_sdiff.1 hx2).2 (mem_inter.1 hx1).2
    have hunion : (I ∩ U) ∪ (I \ U) = I := by
      ext x
      by_cases hx : x ∈ U <;> simp [hx]
    calc (∏ v ∈ I, b v) * f I
        = (∏ v ∈ (I ∩ U) ∪ (I \ U), b v) * f (I ∩ U) := by rw [hunion, hf I]
      _ = ((∏ v ∈ I ∩ U, b v) * (∏ v ∈ I \ U, b v)) * f (I ∩ U) := by
          rw [Finset.prod_union hdisj]
      _ = (∏ v ∈ I ∩ U, b v) * f (I ∩ U) * ∏ v ∈ I \ U, b v := by ring

/-- Restrict `SCClock.hcE H b univ` to `U` when all edges of `H` lie inside `U` (`proof/cuts.md:24-26`). -/
private lemma hcE_eq_hcE_of_isolated {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (U : Finset V) (b : V → ℝ)
    (hiso : ∀ x y, H.Adj x y → x ∈ U ∧ y ∈ U) (hb : ∀ v, 0 ≤ b v)
    (f : Finset V → ℝ) (hf : ∀ I : Finset V, f I = f (I ∩ U)) :
    SCClock.hcE H b univ f = SCClock.hcE H b U f := by
  set C : ℝ := ∑ K ∈ (univ \ U).powerset, ∏ v ∈ K, b v
  have hCpos : 0 < C := by
    refine lt_of_lt_of_le one_pos ?_
    have h0 : (∏ v ∈ (∅ : Finset V), b v) = 1 := by simp
    rw [← h0]
    exact Finset.single_le_sum (f := fun K : Finset V => ∏ v ∈ K, b v)
      (fun K _ => Finset.prod_nonneg fun v _ => hb v)
      (Finset.empty_mem_powerset (univ \ U))
  have hnum := sum_indep_univ_eq_mul H U b hiso f hf
  have hden := sum_indep_univ_eq_mul H U b hiso (fun _ => (1 : ℝ)) (fun _ => rfl)
  simp only [mul_one] at hden
  unfold SCClock.hcE SCClock.Zw
  rw [hnum, hden, mul_div_mul_right _ _ hCpos.ne']

/-- Bijection between independent sets of `indGS P` off `l` and `exH P l` on `P.S \ l` (`proof/cuts.md:24`). -/
private lemma sum_indep_subtype_eq {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (l : List V) (b : V → ℝ) (g : Finset V → ℝ) :
    (∑ J' ∈ indepSets (indGS P) (univ.filter (fun v : ↥P.S => v.1 ∉ l.toFinset)),
        (∏ v ∈ J', extLam P l b v) * g (J'.map (Function.Embedding.subtype (· ∈ P.S)))) =
      ∑ J ∈ indepSets (SCForest.exH P l) (P.S \ l.toFinset),
        (∏ v ∈ J, b v) * g J := by
  let emb : ↥P.S ↪ V := Function.Embedding.subtype (· ∈ P.S)
  refine Finset.sum_bij' (fun J' _ => J'.map emb)
    (fun J _ => univ.filter (fun v : ↥P.S => v.1 ∈ J)) ?_ ?_ ?_ ?_ ?_
  · intro J' hJ'
    rw [SCClock.mem_indepSets] at hJ' ⊢
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases mem_map.1 hx with ⟨v, hv, rfl⟩
      exact mem_sdiff.2 ⟨v.2, (mem_filter.1 (hJ'.1 hv)).2⟩
    · intro x hx y hy hadj
      rcases mem_map.1 hx with ⟨u, hu, rfl⟩
      rcases mem_map.1 hy with ⟨v, hv, rfl⟩
      exact hJ'.2 u hu v hv hadj.1
  · intro J hJ
    rw [SCClock.mem_indepSets] at hJ ⊢
    refine ⟨?_, ?_⟩
    · intro v hv
      have hvJ : v.1 ∈ J := (mem_filter.1 hv).2
      exact mem_filter.2 ⟨mem_univ _, (mem_sdiff.1 (hJ.1 hvJ)).2⟩
    · intro u hu v hv hadj
      have huJ : u.1 ∈ J := (mem_filter.1 hu).2
      have hvJ : v.1 ∈ J := (mem_filter.1 hv).2
      exact hJ.2 u.1 huJ v.1 hvJ
        ⟨hadj, (mem_sdiff.1 (hJ.1 huJ)).2, (mem_sdiff.1 (hJ.1 hvJ)).2⟩
  · intro J' _
    ext v
    simp [emb]
  · intro J hJ
    rw [SCClock.mem_indepSets] at hJ
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and, emb, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact hv
    · intro hx; exact ⟨⟨x, (mem_sdiff.1 (hJ.1 hx)).1⟩, hx, rfl⟩
  · intro J' hJ'
    rw [SCClock.mem_indepSets] at hJ'
    congr 1
    rw [Finset.prod_map]
    refine Finset.prod_congr rfl fun v hv => ?_
    have hv' : v.1 ∉ l.toFinset := (mem_filter.1 (hJ'.1 hv)).2
    simp [extLam, hv', emb]

/-- Transfer `hcWeight (indGS P) (extLam P l b)` sums to `indepSets (exH P l) (P.S \ l)` (`proof/cuts.md:24-26`). -/
private lemma sum_hcWeight_subtype_eq {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (l : List V) (b : V → ℝ) (g : Finset V → ℝ) :
    (∑ σ : ↥P.S → Bool, SCProb.hcWeight (indGS P) (extLam P l b) σ *
        g ((SCProb.occSet σ).map (Function.Embedding.subtype (· ∈ P.S)))) =
      ∑ J ∈ indepSets (SCForest.exH P l) (P.S \ l.toFinset),
        (∏ v ∈ J, b v) * g J := by
  have hU' : ∀ z : ↥P.S, z ∉ univ.filter (fun v : ↥P.S => v.1 ∉ l.toFinset) →
      extLam P l b z = 0 := by
    intro z hz
    simp only [mem_filter, mem_univ, true_and, not_not] at hz
    simp [extLam, hz]
  rw [SCProb.hc_transfer (indGS P) (extLam P l b)
        (univ.filter (fun v : ↥P.S => v.1 ∉ l.toFinset)) hU'
        (fun J' => g (J'.map (Function.Embedding.subtype (· ∈ P.S))))]
  exact sum_indep_subtype_eq P l b g

/-- Membership in `(liftPath P l).reverse.toFinset` matches `l.toFinset` (`proof/cuts.md:24`). -/
private lemma mem_liftPath_rev_toFinset {V : Type*} [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (l : List V) (v : ↥P.S) :
    v ∈ (liftPath P l).reverse.toFinset ↔ v.1 ∈ l.toFinset := by
  simp only [List.mem_toFinset, List.mem_reverse, liftPath, List.mem_filterMap]
  constructor
  · rintro ⟨w, hwl, hw⟩
    by_cases hwS : w ∈ P.S
    · rw [dif_pos hwS] at hw; cases hw; exact hwl
    · rw [dif_neg hwS] at hw; cases hw
  · intro hv
    exact ⟨v.1, hv, by rw [dif_pos v.2]⟩

/-- Hard-core expectation on `exH P l` equals `hcMu` on `↥P.S` (`proof/cuts.md:24-26`). -/
theorem hcE_exH_eq_hcMu_proof {d : ℕ} (hd : 2 ≤ d) (hbr : IndGraphBridgeStmt d) :
    HcEExHEqStmt d := by
  intro V _ _ P l hlive par hpar L lm hlm b hbX hbOut
  obtain ⟨-, -, -, -, -, hD_iff, hX_iff, hX_sub_S⟩ := hbr V P l hlive par hpar
  set H := SCForest.exH P l
  set X := SCForest.exX P l
  set D := SCArms.crowdSet H X par L
  set Pth' := (liftPath P l).reverse
  set G' := indGS P
  set X' := SCCutsPre.exRoots G' Pth'
  set D' := SCCutsPre.crowdSet (Walks.exG G' Pth'.toFinset) X' (liftPar P par) L
  set lam := extLam P l b
  set μ := SCProb.hcMu G' lam
  set U := P.S \ l.toFinset
  let emb : ↥P.S ↪ V := Function.Embedding.subtype (· ∈ P.S)
  have hlc_pos : 0 < lamc d := lamc_pos hd
  -- Part 1: `LamExt` on `↥P.S`
  have hLamExt : SCCutsPre.LamExt G' d Pth' (min lm (lamc d)) lam := by
    refine ⟨?_, ?_, ?_⟩
    · intro v hv
      have hvL : v.1 ∈ l.toFinset := (mem_liftPath_rev_toFinset P l v).1 hv
      simp [lam, extLam, hvL]
    · intro v hv
      have hvX : v.1 ∈ X := (hX_iff v).1 hv
      have hvNotL : v.1 ∉ l.toFinset := (mem_filter.1 hvX).2.1
      have hlv : lam v = b v.1 := by simp [lam, extLam, hvNotL]
      rw [hlv]
      rcases hbX v.1 hvX with h0 | ⟨hlo, hhi⟩
      · exact Or.inl h0
      · exact Or.inr ⟨(min_le_left lm (lamc d)).trans hlo, hhi⟩
    · intro v hvNotP hvNotX'
      have hvNotL : v.1 ∉ l.toFinset := fun h => hvNotP ((mem_liftPath_rev_toFinset P l v).2 h)
      have hvNotX : v.1 ∉ X := fun h => hvNotX' ((hX_iff v).2 h)
      simp [lam, extLam, hvNotL, hbOut v.1 hvNotX]
  refine ⟨hLamExt, fun c => ?_⟩
  -- Nonnegativity of `b` and `lam`
  have hb0 : ∀ v : V, 0 ≤ b v := fun v => by
    by_cases hv : v ∈ X
    · rcases hbX v hv with h0 | ⟨hlo, _⟩
      · rw [h0]
      · linarith
    · rw [hbOut v hv]; exact hlc_pos.le
  have hlam0 : ∀ v : ↥P.S, 0 ≤ lam v := fun v => by
    dsimp [lam, extLam]
    split_ifs
    · exact le_rfl
    · exact hb0 v.1
  -- All edges of `H`, as well as `X` and `D`, lie inside `U = P.S \ l.toFinset`
  have hiso : ∀ x y : V, H.Adj x y → x ∈ U ∧ y ∈ U := fun x y hadj =>
    ⟨mem_sdiff.2 ⟨hadj.1.2.1, hadj.2.1⟩, mem_sdiff.2 ⟨hadj.1.2.2, hadj.2.2⟩⟩
  have hX_sub_U : X ⊆ U := fun x hx =>
    mem_sdiff.2 ⟨hX_sub_S x hx, (mem_filter.1 hx).2.1⟩
  have hD_sub_U : D ⊆ U := by
    classical
    intro x hx
    obtain ⟨e, he_ch, -, hxe⟩ := (mem_filter.1 hx).2
    have he_edge : e ∈ H.edgeSet := (mem_filter.1 he_ch).2.1
    have hmem : ∀ e' : Sym2 V, e' ∈ H.edgeSet → x ∈ e' → x ∈ U :=
      Sym2.ind fun u v huv hxu => by
        rw [SimpleGraph.mem_edgeSet] at huv
        rcases Sym2.mem_iff.1 hxu with rfl | rfl
        · exact (hiso x v huv).1
        · exact (hiso u x huv).2
    exact hmem e he_edge hxe
  -- Generic expectation bridge: `∑ σ, μ σ * g (occSet σ |>.map emb) = hcE H b univ g`
  have hZ_eq : (∑ τ : ↥P.S → Bool, SCProb.hcWeight G' lam τ) = SCClock.Zw H b U := by
    have h := sum_hcWeight_subtype_eq P l b (fun _ => (1 : ℝ))
    simpa [SCClock.Zw] using h
  have hE_eq : ∀ g : Finset V → ℝ, (∀ I : Finset V, g I = g (I ∩ U)) →
      (∑ σ : ↥P.S → Bool, μ σ * g ((SCProb.occSet σ).map emb)) = SCClock.hcE H b univ g := by
    intro g hg
    rw [hcE_eq_hcE_of_isolated H U b hiso hb0 g hg]
    unfold μ SCProb.hcMu SCClock.hcE
    calc ∑ σ : ↥P.S → Bool,
          SCProb.hcWeight G' lam σ / (∑ τ, SCProb.hcWeight G' lam τ) *
            g ((SCProb.occSet σ).map emb)
        = (∑ σ : ↥P.S → Bool,
            SCProb.hcWeight G' lam σ * g ((SCProb.occSet σ).map emb)) /
            ∑ τ, SCProb.hcWeight G' lam τ := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun σ _ => by rw [div_mul_eq_mul_div]
      _ = (∑ J ∈ indepSets H U, (∏ v ∈ J, b v) * g J) / SCClock.Zw H b U := by
          rw [sum_hcWeight_subtype_eq P l b g, hZ_eq]
  -- Helper: `occB i σ = SCClock.occ i.1 ((occSet σ).map emb)`
  have hoccB_eq : ∀ (i : ↥P.S) (σ : ↥P.S → Bool),
      SCCutsPre.occB i σ = SCClock.occ i.1 ((SCProb.occSet σ).map emb) := by
    intro i σ
    have hmem : i.1 ∈ (SCProb.occSet σ).map emb ↔ σ i = true := by
      simp [emb, SCProb.occSet]
    unfold SCCutsPre.occB SCClock.occ
    by_cases h : σ i = true
    · simp [h, hmem.2 h]
    · have h' : i.1 ∉ (SCProb.occSet σ).map emb := fun hm => h (hmem.1 hm)
      simp [h, h']
  -- Helper: agreement on `D'` matches intersection with `D`
  have hD_agree : ∀ (τ σ : ↥P.S → Bool),
      (∀ z ∈ D', τ z = σ z) ↔
        (SCProb.occSet τ).map emb ∩ D = (SCProb.occSet σ).map emb ∩ D := by
    intro τ σ
    constructor
    · intro h
      ext x
      simp only [mem_inter, mem_map, emb, Function.Embedding.coe_subtype, SCProb.occSet,
        mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨⟨z, hzτ, rfl⟩, hxD⟩
        have hzD' : z ∈ D' := (hD_iff L z).2 hxD
        exact ⟨⟨z, by rwa [← h z hzD'], rfl⟩, hxD⟩
      · rintro ⟨⟨z, hzσ, rfl⟩, hxD⟩
        have hzD' : z ∈ D' := (hD_iff L z).2 hxD
        exact ⟨⟨z, by rwa [h z hzD'], rfl⟩, hxD⟩
    · intro h z hzD'
      have hzD : z.1 ∈ D := (hD_iff L z).1 hzD'
      have hx := Finset.ext_iff.1 h z.1
      simp only [mem_inter, mem_map, emb, Function.Embedding.coe_subtype, SCProb.occSet,
        mem_filter, mem_univ, true_and, Subtype.exists, exists_and_right, exists_eq_right] at hx
      have hiff : τ z = true ↔ σ z = true := by
        constructor
        · intro hτ
          have ⟨⟨_, hσ⟩, _⟩ := hx.1 ⟨⟨z.2, hτ⟩, hzD⟩
          exact hσ
        · intro hσ
          have ⟨⟨_, hτ⟩, _⟩ := hx.2 ⟨⟨z.2, hσ⟩, hzD⟩
          exact hτ
      cases hτ : τ z <;> cases hσ : σ z <;> simp_all
  -- Matching unconditional expectations for `i ∈ X'`
  have hEx_eq : ∀ i ∈ X',
      SCCutsPre.Ex μ (SCCutsPre.occB i) = SCClock.hcE H b univ (SCClock.occ i.1) := by
    intro i hi
    have hiU : i.1 ∈ U := hX_sub_U ((hX_iff i).1 hi)
    unfold SCCutsPre.Ex
    have hcongr : ∑ σ : ↥P.S → Bool, μ σ * SCCutsPre.occB i σ =
        ∑ σ : ↥P.S → Bool, μ σ * SCClock.occ i.1 ((SCProb.occSet σ).map emb) :=
      Finset.sum_congr rfl fun σ _ => by rw [hoccB_eq]
    rw [hcongr]
    refine hE_eq (SCClock.occ i.1) fun I => ?_
    unfold SCClock.occ
    simp [hiU]
  -- Matching conditional expectations for `i ∈ X'` and every `σ : ↥P.S → Bool`
  have hcondE_eq : ∀ i ∈ X', ∀ σ : ↥P.S → Bool,
      SCCutsPre.condE μ D' (SCCutsPre.occB i) σ =
        condOcc H b D ((SCProb.occSet σ).map emb ∩ D) i.1 := by
    intro i hi σ
    have hiU : i.1 ∈ U := hX_sub_U ((hX_iff i).1 hi)
    set ω : Finset V := (SCProb.occSet σ).map emb ∩ D
    have hnum :
        (∑ τ : ↥P.S → Bool, if (∀ z ∈ D', τ z = σ z) then μ τ * SCCutsPre.occB i τ else 0) =
          SCClock.hcE H b univ (fun J => if J ∩ D = ω then SCClock.occ i.1 J else 0) := by
      have hrew :
          (∑ τ : ↥P.S → Bool, if (∀ z ∈ D', τ z = σ z) then μ τ * SCCutsPre.occB i τ else 0) =
            ∑ τ : ↥P.S → Bool, μ τ *
              (if (SCProb.occSet τ).map emb ∩ D = ω then
                SCClock.occ i.1 ((SCProb.occSet τ).map emb) else 0) := by
        refine Finset.sum_congr rfl fun τ _ => ?_
        by_cases h : ∀ z ∈ D', τ z = σ z
        · rw [if_pos h, if_pos ((hD_agree τ σ).1 h), hoccB_eq]
        · rw [if_neg h, if_neg (fun h' => h ((hD_agree τ σ).2 h')), mul_zero]
      rw [hrew]
      refine hE_eq (fun J => if J ∩ D = ω then SCClock.occ i.1 J else 0) fun I => ?_
      have hIU : I ∩ U ∩ D = I ∩ D := by
        ext x
        simp only [mem_inter]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hD_sub_U h.2⟩, h.2⟩⟩
      rw [hIU]
      unfold SCClock.occ
      simp [hiU]
    have hden :
        (∑ τ : ↥P.S → Bool, if (∀ z ∈ D', τ z = σ z) then μ τ else 0) =
          SCClock.hcE H b univ (fun J => if J ∩ D = ω then 1 else 0) := by
      have hrew :
          (∑ τ : ↥P.S → Bool, if (∀ z ∈ D', τ z = σ z) then μ τ else 0) =
            ∑ τ : ↥P.S → Bool, μ τ * (if (SCProb.occSet τ).map emb ∩ D = ω then 1 else 0) := by
        refine Finset.sum_congr rfl fun τ _ => ?_
        by_cases h : ∀ z ∈ D', τ z = σ z
        · rw [if_pos h, if_pos ((hD_agree τ σ).1 h), mul_one]
        · rw [if_neg h, if_neg (fun h' => h ((hD_agree τ σ).2 h')), mul_zero]
      rw [hrew]
      refine hE_eq (fun J => if J ∩ D = ω then 1 else 0) fun I => ?_
      have hIU : I ∩ U ∩ D = I ∩ D := by
        ext x
        simp only [mem_inter]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hD_sub_U h.2⟩, h.2⟩⟩
      rw [hIU]
    unfold SCCutsPre.condE condOcc
    rw [hnum, hden]
  -- `X'.map emb = X`
  have hX_map : X'.map emb = X := by
    ext x
    simp only [mem_map, emb, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact (hX_iff v).1 hv
    · intro hx; exact ⟨⟨x, hX_sub_S x hx⟩, (hX_iff ⟨x, hX_sub_S x hx⟩).2 hx, rfl⟩
  -- Outer integrand matches pointwise and depends only on `I ∩ U`
  set Φ : Finset V → ℝ := fun I =>
    Real.exp (c * ∑ i ∈ X, (condOcc H b D (I ∩ D) i - SCClock.hcE H b univ (SCClock.occ i)) ^ 2)
  set F : (↥P.S → Bool) → ℝ := fun σ =>
    c * ∑ i ∈ X', (SCCutsPre.condE μ D' (SCCutsPre.occB i) σ -
      SCCutsPre.Ex μ (SCCutsPre.occB i)) ^ 2
  have hF_eq : ∀ σ : ↥P.S → Bool, Real.exp (F σ) = Φ ((SCProb.occSet σ).map emb) := by
    intro σ
    dsimp only [F, Φ]
    congr 2
    rw [← hX_map, Finset.sum_map]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hcondE_eq i hi σ, hEx_eq i hi]
    rfl
  have hΦ_dep : ∀ I : Finset V, Φ I = Φ (I ∩ U) := by
    intro I
    have hIU : I ∩ U ∩ D = I ∩ D := by
      ext x
      simp only [mem_inter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hD_sub_U h.2⟩, h.2⟩⟩
    dsimp only [Φ]
    rw [hIU]
  have hsum_eq : (∑ σ : ↥P.S → Bool, μ σ * Real.exp (F σ)) = SCClock.hcE H b univ Φ := by
    have hcongr : (∑ σ : ↥P.S → Bool, μ σ * Real.exp (F σ)) =
        ∑ σ : ↥P.S → Bool, μ σ * Φ ((SCProb.occSet σ).map emb) :=
      Finset.sum_congr rfl fun σ _ => by rw [hF_eq]
    rw [hcongr]
    exact hE_eq Φ hΦ_dep
  -- Positivity of the MGF to cancel `Real.exp (Real.log ...)`
  have hprob := SCProb.hcMu_prob G' lam hlam0
  have hMGF_pos : 0 < ∑ σ : ↥P.S → Bool, μ σ * Real.exp (F σ) := by
    have hZpos : 0 < ∑ τ : ↥P.S → Bool, SCProb.hcWeight G' lam τ := by
      rw [hZ_eq]
      exact SCClock.Zw_pos hb0 U
    have hμ0_pos : 0 < μ (fun _ => false) := by
      unfold μ SCProb.hcMu
      refine div_pos ?_ hZpos
      have hw0 : SCProb.hcWeight G' lam (fun _ => false) = 1 := by
        simp [SCProb.hcWeight, SCProb.occSet, IsIndep]
      rw [hw0]
      exact one_pos
    refine lt_of_lt_of_le (mul_pos hμ0_pos (Real.exp_pos (F (fun _ => false)))) ?_
    exact Finset.single_le_sum (fun σ _ => mul_nonneg (hprob.1 σ) (Real.exp_pos _).le)
      (mem_univ _)
  unfold SCPositive.logMGF
  rw [Real.exp_log hMGF_pos, hsum_eq]

end CritFPTAS.SCCutsUL.N
