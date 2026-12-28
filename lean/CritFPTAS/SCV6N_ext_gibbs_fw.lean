import CritFPTAS.SCV6Defs

/-!
# SC-V6 node `ext_gibbs_fw`: exterior Gibbs identity, multiaffinity, real-positivity, and `0 < Ze` (`proof/pivots.md:80–81`, `proof/sparse.md:13–17`)
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCV6
namespace N

open Finset

private lemma omitLab_bounds {V : Type*} [DecidableEq V] {d : ℕ} (hd : 2 ≤ d)
    (ε0 : ℝ) (hε0 : 0 < ε0) (hε0' : ε0 ≤ 1 / 2) (Y' S : Finset V) (v : V) :
    0 ≤ omitLab d ε0 Y' S v ∧ omitLab d ε0 Y' S v ≤ 1 / 2 := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  unfold omitLab
  split_ifs
  · refine ⟨(AH.p0_pos d).le, ?_⟩
    unfold AH.p0
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  · exact ⟨hε0.le, hε0'⟩
  · exact ⟨le_rfl, by norm_num⟩

private lemma extAct_omitLab_pos {V : Type*} [DecidableEq V] {d : ℕ} (hd : 2 ≤ d)
    (ε0 : ℝ) (hε0 : 0 < ε0) (hε0' : ε0 ≤ 1 / 2) (X Y' S : Finset V) (v : V) :
    0 < SCArms.extAct d X (omitLab d ε0 Y' S) v := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlam : 0 < lamc d := lamc_pos hd
  obtain ⟨hu0, hu1⟩ := omitLab_bounds hd ε0 hε0 hε0' Y' S v
  unfold SCArms.extAct SCArms.rootAct
  split_ifs
  · have hden : 0 < 1 + omitLab d ε0 Y' S v / ((d : ℝ) - 1) := by
      have : 0 ≤ omitLab d ε0 Y' S v / ((d : ℝ) - 1) := div_nonneg hu0 (by linarith)
      linarith
    exact div_pos (mul_pos hlam (by linarith)) hden
  · exact hlam

private lemma single_root_factor {d : ℕ} (hd : 2 ≤ d) (uv : ℝ) (hu0 : 0 ≤ uv) (_hu1 : uv < 1)
    (σ : Bool) :
    (if σ then lamc d else 1) * (1 + uv * SCSparse.xSpin d σ) =
      (1 + uv / ((d : ℝ) - 1)) * (if σ then SCArms.rootAct d uv else 1) := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith
  have hden : 1 + uv / ((d : ℝ) - 1) ≠ 0 := by
    have : 0 ≤ uv / ((d : ℝ) - 1) := div_nonneg hu0 (by linarith)
    linarith
  cases σ
  · simp [SCSparse.xSpin, div_eq_mul_inv]
  · simp only [↓reduceIte, SCSparse.xSpin, SCArms.rootAct]
    have hden2 : (d : ℝ) - 1 + uv ≠ 0 := by linarith
    have hrew : 1 + uv / ((d : ℝ) - 1) = ((d : ℝ) - 1 + uv) / ((d : ℝ) - 1) := by
      field_simp [hd1]
    rw [hrew]
    field_simp [hd1, hden2]
    ring

private lemma exX_subset_extV {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (l : List V) :
    SCForest.exX P l ⊆ P.S \ l.toFinset := by
  intro x hx
  obtain ⟨hx_not, v, -, hadj⟩ := (Finset.mem_filter.1 hx).2
  exact Finset.mem_sdiff.2 ⟨hadj.2.2, hx_not⟩

private lemma fNum_update_local {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (X : Finset V) (d : ℕ) (u : V → ℝ) (Y' D ω : Finset V)
    (y : V → ℂ) {i : V} (hi : i ∈ Y') :
    ∃ A B : ℂ, ∀ z : ℂ, SCSparse.fNum H X d u Y' D ω (Function.update y i z) = A + z * B := by
  set J := SCArms.jSet H (SCArms.extAct d X u) D ω
  let c : Finset V → ℂ := fun I => ((∏ v ∈ I, SCArms.extAct d X u v : ℝ) : ℂ)
  let R : Finset V → ℂ := fun I =>
    ∏ k ∈ Y'.erase i, SCSparse.ellC d (y k) (decide (k ∈ I)) /
      SCSparse.ellC d (u k : ℂ) (decide (k ∈ I))
  let e : Finset V → ℂ := fun I => SCSparse.ellC d (u i : ℂ) (decide (i ∈ I))
  let x : Finset V → ℂ := fun I => (SCSparse.xSpin d (decide (i ∈ I)) : ℂ)
  refine ⟨∑ I ∈ indepSets H J, c I * (1 / e I) * R I,
    ∑ I ∈ indepSets H J, c I * (x I / e I) * R I, fun z => ?_⟩
  unfold SCSparse.fNum
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [← Finset.mul_prod_erase Y' _ hi]
  have hrest : ∏ k ∈ Y'.erase i,
      SCSparse.ellC d (Function.update y i z k) (decide (k ∈ I)) /
        SCSparse.ellC d (u k : ℂ) (decide (k ∈ I)) = R I :=
    Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [hrest, Function.update_self]
  show c I * (SCSparse.ellC d z (decide (i ∈ I)) / e I * R I) =
    c I * (1 / e I) * R I + z * (c I * (x I / e I) * R I)
  unfold SCSparse.ellC
  rw [add_div]
  ring

private lemma fNum_cl_real_pos {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (X : Finset V) {d : ℕ} (hd : 2 ≤ d) (u : V → ℝ) (Y' D ω : Finset V)
    (hact : ∀ v, 0 ≤ SCArms.extAct d X u v) (hu : ∀ i ∈ Y', 0 ≤ u i ∧ u i < 1)
    (x : V → ℝ) (hx : ∀ i ∈ Y', 0 ≤ x i ∧ x i ≤ 1) :
    ∃ r : ℝ, 0 < r ∧ SCSparse.fNum H X d u Y' D ω (SCSparse.cl x) = (r : ℂ) := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  let ellR : ℝ → Bool → ℝ := fun y b => 1 + y * SCSparse.xSpin d b
  have hell_eq : ∀ (y : ℝ) (b : Bool), SCSparse.ellC d (y : ℂ) b = ((ellR y b : ℝ) : ℂ) := by
    intro y b; simp [SCSparse.ellC, ellR]
  have hell_u_pos : ∀ i ∈ Y', ∀ b : Bool, 0 < ellR (u i) b := by
    intro i hi b
    unfold ellR SCSparse.xSpin
    cases b
    · have : 0 ≤ u i * (1 / ((d : ℝ) - 1)) := mul_nonneg (hu i hi).1 (by positivity)
      simp only [Bool.false_eq_true, ↓reduceIte]; linarith
    · simp only [↓reduceIte]; linarith [(hu i hi).2]
  have hell_x_nn : ∀ i ∈ Y', ∀ b : Bool, 0 ≤ ellR (x i) b := by
    intro i hi b
    unfold ellR SCSparse.xSpin
    cases b
    · have : 0 ≤ x i * (1 / ((d : ℝ) - 1)) := mul_nonneg (hx i hi).1 (by positivity)
      simp only [Bool.false_eq_true, ↓reduceIte]; linarith
    · simp only [↓reduceIte]; linarith [(hx i hi).2]
  have hell_x_false_pos : ∀ i ∈ Y', 0 < ellR (x i) false := by
    intro i hi
    unfold ellR SCSparse.xSpin
    have : 0 ≤ x i * (1 / ((d : ℝ) - 1)) := mul_nonneg (hx i hi).1 (by positivity)
    simp only [Bool.false_eq_true, ↓reduceIte]; linarith
  set J := SCArms.jSet H (SCArms.extAct d X u) D ω
  set r : ℝ := ∑ I ∈ indepSets H J, (∏ v ∈ I, SCArms.extAct d X u v) *
      ∏ i ∈ Y', ellR (x i) (decide (i ∈ I)) / ellR (u i) (decide (i ∈ I)) with hr_def
  refine ⟨r, ?_, ?_⟩
  · have h0 : (∅ : Finset V) ∈ indepSets H J := SCClock.empty_mem_indepSets J
    have hterm_pos : 0 < (∏ v ∈ (∅ : Finset V), SCArms.extAct d X u v) *
        ∏ i ∈ Y', ellR (x i) (decide (i ∈ (∅ : Finset V))) /
          ellR (u i) (decide (i ∈ (∅ : Finset V))) := by
      rw [Finset.prod_empty, one_mul]
      refine Finset.prod_pos fun i hi => ?_
      simp only [Finset.notMem_empty, decide_false]
      exact div_pos (hell_x_false_pos i hi) (hell_u_pos i hi false)
    have hterm_nn : ∀ I ∈ indepSets H J, 0 ≤ (∏ v ∈ I, SCArms.extAct d X u v) *
        ∏ i ∈ Y', ellR (x i) (decide (i ∈ I)) / ellR (u i) (decide (i ∈ I)) := fun I _ =>
      mul_nonneg (Finset.prod_nonneg fun v _ => hact v)
        (Finset.prod_nonneg fun i hi => div_nonneg (hell_x_nn i hi _) (hell_u_pos i hi _).le)
    exact lt_of_lt_of_le hterm_pos (Finset.single_le_sum hterm_nn h0)
  · unfold SCSparse.fNum
    rw [hr_def]
    push_cast
    refine Finset.sum_congr rfl fun I _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [SCSparse.cl, hell_eq]

/-- Splitting a sum over `indepSets H univ` into `indepSets H T` and subsets of `univ \ T`
when every edge of `H` lies inside `T`. -/
private lemma sum_indepSets_split {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (T : Finset V)
    (hH : ∀ x y, H.Adj x y → x ∈ T ∧ y ∈ T)
    (b : V → ℝ) {α : Type*} [CommRing α] (φ : ℝ →+* α)
    (g : Finset V → α) (hg : ∀ K : Finset V, g K = g (K ∩ T)) :
    ∑ K ∈ indepSets H univ, φ (∏ v ∈ K, b v) * g K =
      (∑ Kiso ∈ (univ \ T).powerset, φ (∏ v ∈ Kiso, b v)) *
        (∑ J ∈ indepSets H T, φ (∏ v ∈ J, b v) * g J) := by
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_
  · rintro ⟨Kiso, J⟩ hp
    obtain ⟨hKiso, hJ⟩ := Finset.mem_product.1 hp
    have hKsub : Kiso ⊆ univ \ T := Finset.mem_powerset.1 hKiso
    obtain ⟨hJT, hJind⟩ := SCClock.mem_indepSets.1 hJ
    refine SCClock.mem_indepSets.2 ⟨Finset.subset_univ _, fun x hx y hy hadj => ?_⟩
    obtain ⟨hxT, hyT⟩ := hH x y hadj
    have hxJ : x ∈ J := by
      rcases Finset.mem_union.1 hx with h1 | h2
      · exact absurd hxT (Finset.mem_sdiff.1 (hKsub h1)).2
      · exact h2
    have hyJ : y ∈ J := by
      rcases Finset.mem_union.1 hy with h1 | h2
      · exact absurd hyT (Finset.mem_sdiff.1 (hKsub h1)).2
      · exact h2
    exact hJind x hxJ y hyJ hadj
  · rintro ⟨K1, J1⟩ hp1 ⟨K2, J2⟩ hp2 heq
    obtain ⟨hK1, hJ1⟩ := Finset.mem_product.1 hp1
    obtain ⟨hK2, hJ2⟩ := Finset.mem_product.1 hp2
    have hK1sub : K1 ⊆ univ \ T := Finset.mem_powerset.1 hK1
    have hK2sub : K2 ⊆ univ \ T := Finset.mem_powerset.1 hK2
    have hJ1T : J1 ⊆ T := (SCClock.mem_indepSets.1 hJ1).1
    have hJ2T : J2 ⊆ T := (SCClock.mem_indepSets.1 hJ2).1
    have hJeq : J1 = J2 := by
      ext v
      have h1 : v ∈ (K1 ∪ J1) ∩ T ↔ v ∈ J1 := by
        simp only [Finset.mem_inter, Finset.mem_union]
        exact ⟨fun ⟨h, hvT⟩ => h.resolve_left (fun hK => (Finset.mem_sdiff.1 (hK1sub hK)).2 hvT),
          fun h => ⟨Or.inr h, hJ1T h⟩⟩
      have h2 : v ∈ (K2 ∪ J2) ∩ T ↔ v ∈ J2 := by
        simp only [Finset.mem_inter, Finset.mem_union]
        exact ⟨fun ⟨h, hvT⟩ => h.resolve_left (fun hK => (Finset.mem_sdiff.1 (hK2sub hK)).2 hvT),
          fun h => ⟨Or.inr h, hJ2T h⟩⟩
      rw [← h1, heq, h2]
    have hKeq : K1 = K2 := by
      ext v
      have h1 : v ∈ (K1 ∪ J1) \ T ↔ v ∈ K1 := by
        simp only [Finset.mem_sdiff, Finset.mem_union]
        exact ⟨fun ⟨h, hvT⟩ => h.resolve_right (fun hJ => hvT (hJ1T hJ)),
          fun h => ⟨Or.inl h, (Finset.mem_sdiff.1 (hK1sub h)).2⟩⟩
      have h2 : v ∈ (K2 ∪ J2) \ T ↔ v ∈ K2 := by
        simp only [Finset.mem_sdiff, Finset.mem_union]
        exact ⟨fun ⟨h, hvT⟩ => h.resolve_right (fun hJ => hvT (hJ2T hJ)),
          fun h => ⟨Or.inl h, (Finset.mem_sdiff.1 (hK2sub h)).2⟩⟩
      rw [← h1, heq, h2]
    exact Prod.ext hKeq hJeq
  · intro K hK
    obtain ⟨-, hKind⟩ := SCClock.mem_indepSets.1 hK
    refine ⟨(K \ T, K ∩ T), Finset.mem_product.2 ⟨Finset.mem_powerset.2 ?_,
      SCClock.mem_indepSets.2 ⟨Finset.inter_subset_right, fun x hx y hy =>
        hKind x (Finset.mem_inter.1 hx).1 y (Finset.mem_inter.1 hy).1⟩⟩, ?_⟩
    · intro x hx; exact Finset.mem_sdiff.2 ⟨Finset.mem_univ _, (Finset.mem_sdiff.1 hx).2⟩
    · ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  · rintro ⟨Kiso, J⟩ hp
    obtain ⟨hKiso, hJ⟩ := Finset.mem_product.1 hp
    have hKsub : Kiso ⊆ univ \ T := Finset.mem_powerset.1 hKiso
    have hJT : J ⊆ T := (SCClock.mem_indepSets.1 hJ).1
    have hdisj : Disjoint Kiso J := Finset.disjoint_left.2 fun x hxK hxJ =>
      (Finset.mem_sdiff.1 (hKsub hxK)).2 (hJT hxJ)
    have hinter : (Kiso ∪ J) ∩ T = J := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨h, hxT⟩ => h.resolve_left (fun hxK => (Finset.mem_sdiff.1 (hKsub hxK)).2 hxT),
        fun hxJ => ⟨Or.inr hxJ, hJT hxJ⟩⟩
    rw [Finset.prod_union hdisj, map_mul, mul_assoc, hg (Kiso ∪ J), hinter]

/-- Exterior Gibbs sum equals `Ze · E_ν[Fw(y)]`, plus `IsMultiAffine`, `RealPosOn`, `0 < Ze` (`proof/pivots.md:80–81`, `proof/sparse.md:13–17`). -/
theorem ext_gibbs_fw_proof {d : ℕ} (hd : 2 ≤ d) (H_fwc : SCSparse.FwCondStmt d) :
    ExtGibbsFwStmt d := by
  intro V _ _ P t w _hw
  dsimp only
  intro Y' D S ε0 hY'X hFar hSsub hε0 hε0'
  set l := SCGreen.barePath P w
  set H := SCForest.exH P l
  set X := SCForest.exX P l
  set T := P.S \ l.toFinset
  set u := omitLab d ε0 Y' S
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hXsub : X ⊆ T := exX_subset_extV P l
  have hY'T : Y' ⊆ T := hY'X.trans hXsub
  have hu_bd : ∀ v, 0 ≤ u v ∧ u v ≤ 1 / 2 := omitLab_bounds hd ε0 hε0 hε0' Y' S
  have hu_lt1 : ∀ v, 0 ≤ u v ∧ u v < 1 := fun v => ⟨(hu_bd v).1, by linarith [(hu_bd v).2]⟩
  have hact_pos : ∀ v, 0 < SCArms.extAct d X u v := extAct_omitLab_pos hd ε0 hε0 hε0' X Y' S
  have hact_nn : ∀ v, 0 ≤ SCArms.extAct d X u v := fun v => (hact_pos v).le
  -- Factor `C_X = ∏_{v ∈ X} (1 + u v / (d - 1)) > 0`.
  set CX : ℝ := ∏ v ∈ X, (1 + u v / ((d : ℝ) - 1))
  have hCX_pos : 0 < CX := Finset.prod_pos fun v _ => by
    have : 0 ≤ u v / ((d : ℝ) - 1) := div_nonneg (hu_bd v).1 (by linarith)
    linarith
  -- Key weight identity on `J ⊆ T`.
  have hJ_weight : ∀ J : Finset V, J ⊆ T →
      lamc d ^ J.card * (∏ v ∈ X, (1 + u v * SCSparse.xSpin d (decide (v ∈ J)))) =
        CX * (∏ v ∈ J, SCArms.extAct d X u v) := by
    intro J _hJT
    have hdisjJX : Disjoint (J \ X) (J ∩ X) := Finset.disjoint_left.2 fun v h1 h2 =>
      (Finset.mem_sdiff.1 h1).2 (Finset.mem_inter.1 h2).2
    have hlam_split : lamc d ^ J.card =
        (∏ v ∈ J \ X, lamc d) * (∏ v ∈ X, if v ∈ J then lamc d else 1) := by
      rw [← Finset.prod_const, Finset.prod_ite, Finset.prod_const_one, mul_one,
        Finset.filter_mem_eq_inter, Finset.inter_comm, ← Finset.prod_union hdisjJX,
        Finset.sdiff_union_inter]
    have hact_split : (∏ v ∈ J, SCArms.extAct d X u v) =
        (∏ v ∈ J \ X, lamc d) * (∏ v ∈ X, if v ∈ J then SCArms.rootAct d (u v) else 1) := by
      have h1 : ∏ v ∈ J \ X, SCArms.extAct d X u v = ∏ v ∈ J \ X, lamc d :=
        Finset.prod_congr rfl fun v hv => by simp [SCArms.extAct, (Finset.mem_sdiff.1 hv).2]
      have h2 : ∏ v ∈ J ∩ X, SCArms.extAct d X u v = ∏ v ∈ J ∩ X, SCArms.rootAct d (u v) :=
        Finset.prod_congr rfl fun v hv => by simp [SCArms.extAct, (Finset.mem_inter.1 hv).2]
      have h3 : (∏ v ∈ X, if v ∈ J then SCArms.rootAct d (u v) else 1) =
          ∏ v ∈ J ∩ X, SCArms.rootAct d (u v) := by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.filter_mem_eq_inter,
          Finset.inter_comm]
      conv_lhs => rw [← Finset.sdiff_union_inter J X]
      rw [Finset.prod_union hdisjJX, h1, h2, h3]
    rw [hlam_split, hact_split]
    have hXprod : (∏ v ∈ X, if v ∈ J then lamc d else 1) *
          (∏ v ∈ X, (1 + u v * SCSparse.xSpin d (decide (v ∈ J)))) =
        CX * (∏ v ∈ X, if v ∈ J then SCArms.rootAct d (u v) else 1) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun v _ => ?_
      have hs := single_root_factor hd (u v) (hu_lt1 v).1 (hu_lt1 v).2 (decide (v ∈ J))
      by_cases hvJ : v ∈ J <;> simpa [hvJ] using hs
    calc ((∏ v ∈ J \ X, lamc d) * ∏ v ∈ X, if v ∈ J then lamc d else 1) *
            ∏ v ∈ X, (1 + u v * SCSparse.xSpin d (decide (v ∈ J)))
        = (∏ v ∈ J \ X, lamc d) * ((∏ v ∈ X, if v ∈ J then lamc d else 1) *
            ∏ v ∈ X, (1 + u v * SCSparse.xSpin d (decide (v ∈ J)))) := by ring
      _ = (∏ v ∈ J \ X, lamc d) * (CX * ∏ v ∈ X, if v ∈ J then SCArms.rootAct d (u v) else 1) := by
            rw [hXprod]
      _ = CX * ((∏ v ∈ J \ X, lamc d) * ∏ v ∈ X, if v ∈ J then SCArms.rootAct d (u v) else 1) := by
            ring
  -- `Ze = CX * Zw H (extAct d X u) T > 0`.
  have hZe_eq : Ze P w u = CX * SCClock.Zw H (SCArms.extAct d X u) T := by
    unfold Ze SCClock.Zw
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun J hJ => hJ_weight J (SCClock.mem_indepSets.1 hJ).1
  have hZe_pos : 0 < Ze P w u := by
    rw [hZe_eq]
    exact mul_pos hCX_pos (SCClock.Zw_pos hact_nn T)
  -- Isolated-vertex split for `H` on `T`.
  have hH_edges : ∀ x y, H.Adj x y → x ∈ T ∧ y ∈ T := fun x y hadj =>
    ⟨Finset.mem_sdiff.2 ⟨hadj.1.2.1, hadj.2.1⟩, Finset.mem_sdiff.2 ⟨hadj.1.2.2, hadj.2.2⟩⟩
  set Ciso : ℝ := ∑ Kiso ∈ (univ \ T).powerset, ∏ v ∈ Kiso, SCArms.extAct d X u v
  have hCiso_pos : 0 < Ciso := by
    have h0 : (∅ : Finset V) ∈ (univ \ T).powerset := Finset.mem_powerset.2 (Finset.empty_subset _)
    have hnn : ∀ Kiso ∈ (univ \ T).powerset, 0 ≤ ∏ v ∈ Kiso, SCArms.extAct d X u v :=
      fun _ _ => Finset.prod_nonneg fun v _ => hact_nn v
    exact lt_of_lt_of_le one_pos (by simpa using Finset.single_le_sum hnn h0)
  have hZw_univ : SCClock.Zw H (SCArms.extAct d X u) univ =
      Ciso * SCClock.Zw H (SCArms.extAct d X u) T := by
    have h := sum_indepSets_split H T hH_edges (SCArms.extAct d X u) (RingHom.id ℝ)
      (fun _ => (1 : ℝ)) (fun _ => rfl)
    simpa [SCClock.Zw, Ciso] using h
  -- Part 1: `0 < Ze`; Part 2: `IsMultiAffine` and `RealPosOn`; Part 3: exterior identity.
  refine ⟨hZe_pos, fun ω => ?_, fun y => ?_⟩
  · -- `IsMultiAffine` and `RealPosOn` for `Fw H X d u Y' D ω`.
    refine ⟨⟨fun y y' hyy' => ?_, fun i hi y => ?_⟩, fun x hx => ?_⟩
    · unfold SCSparse.Fw SCSparse.fNum
      congr 1
      refine Finset.sum_congr rfl fun I _ => ?_
      congr 1
      exact Finset.prod_congr rfl fun k hk => by rw [hyy' k hk]
    · obtain ⟨A, B, hAB⟩ := fNum_update_local H X d u Y' D ω y hi
      have hy : y = Function.update y i (y i) := (Function.update_eq_self i y).symm
      unfold SCSparse.dPart SCSparse.Fw
      conv_lhs => rw [hy]
      rw [hAB (y i), hAB 0, hAB 1]
      ring
    · obtain ⟨rx, hrx, hfx⟩ := fNum_cl_real_pos H X hd u Y' D ω hact_nn (fun i _ => hu_lt1 i) x hx
      obtain ⟨ru, hru, hfu⟩ := fNum_cl_real_pos H X hd u Y' D ω hact_nn (fun i _ => hu_lt1 i)
        u (fun i _ => ⟨(hu_bd i).1, by linarith [(hu_bd i).2]⟩)
      unfold SCSparse.Fw
      rw [hfx, hfu, ← Complex.ofReal_div]
      exact ⟨by simp, by simpa using div_pos hrx hru⟩
  · -- Part 3: exterior Gibbs identity using `H_fwc`.
    have hell_u_ne : ∀ i ∈ Y', ∀ σ : Bool, SCSparse.ellC d (u i : ℂ) σ ≠ 0 := by
      intro i _ σ
      have hr : 0 < 1 + u i * SCSparse.xSpin d σ := by
        unfold SCSparse.xSpin
        cases σ
        · have : 0 ≤ u i * (1 / ((d : ℝ) - 1)) := mul_nonneg (hu_lt1 i).1 (by positivity)
          simp only [Bool.false_eq_true, ↓reduceIte]; linarith
        · simp only [↓reduceIte]; linarith [(hu_lt1 i).2]
      have hcast : SCSparse.ellC d (u i : ℂ) σ = ((1 + u i * SCSparse.xSpin d σ : ℝ) : ℂ) := by
        simp [SCSparse.ellC]
      rw [hcast]
      exact_mod_cast hr.ne'
    -- Rewrite LHS in terms of `extAct` and ratios `ellC(y_i) / ellC(u_i)`.
    have hLHS_rew : ∑ J ∈ indepSets H T,
          ((lamc d ^ J.card : ℝ) : ℂ) *
            (∏ i ∈ Y', SCSparse.ellC d (y i) (decide (i ∈ J))) *
            (∏ v ∈ X \ Y', SCSparse.ellC d (u v : ℂ) (decide (v ∈ J))) =
        (CX : ℂ) * ∑ J ∈ indepSets H T,
          ((∏ v ∈ J, SCArms.extAct d X u v : ℝ) : ℂ) *
            (∏ i ∈ Y', SCSparse.ellC d (y i) (decide (i ∈ J)) /
              SCSparse.ellC d (u i : ℂ) (decide (i ∈ J))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun J hJ => ?_
      have hJw : (((lamc d ^ J.card * ∏ v ∈ X, (1 + u v * SCSparse.xSpin d (decide (v ∈ J))) : ℝ) : ℂ)) =
          ((CX * ∏ v ∈ J, SCArms.extAct d X u v : ℝ) : ℂ) :=
        congrArg ((↑) : ℝ → ℂ) (hJ_weight J (SCClock.mem_indepSets.1 hJ).1)
      push_cast at hJw
      have hX_split : (∏ v ∈ X, SCSparse.ellC d (u v : ℂ) (decide (v ∈ J))) =
          (∏ i ∈ Y', SCSparse.ellC d (u i : ℂ) (decide (i ∈ J))) *
          (∏ v ∈ X \ Y', SCSparse.ellC d (u v : ℂ) (decide (v ∈ J))) := by
        rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hY'X]
      have hprod_ne : (∏ i ∈ Y', SCSparse.ellC d (u i : ℂ) (decide (i ∈ J))) ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun i hi => hell_u_ne i hi _
      have hJw' : ((lamc d ^ J.card : ℝ) : ℂ) *
            ((∏ i ∈ Y', SCSparse.ellC d (u i : ℂ) (decide (i ∈ J))) *
              (∏ v ∈ X \ Y', SCSparse.ellC d (u v : ℂ) (decide (v ∈ J)))) =
          (CX : ℂ) * ((∏ v ∈ J, SCArms.extAct d X u v : ℝ) : ℂ) := by
        rw [← hX_split]
        simpa [SCSparse.ellC] using hJw
      rw [Finset.prod_div_distrib]
      have hgoal : ((lamc d ^ J.card : ℝ) : ℂ) *
            (∏ i ∈ Y', SCSparse.ellC d (y i) (decide (i ∈ J))) *
            (∏ v ∈ X \ Y', SCSparse.ellC d (u v : ℂ) (decide (v ∈ J))) *
            (∏ i ∈ Y', SCSparse.ellC d (u i : ℂ) (decide (i ∈ J))) =
          (CX : ℂ) * ((∏ v ∈ J, SCArms.extAct d X u v : ℝ) : ℂ) *
            (∏ i ∈ Y', SCSparse.ellC d (y i) (decide (i ∈ J))) := by
        calc _ = (((lamc d ^ J.card : ℝ) : ℂ) *
              ((∏ i ∈ Y', SCSparse.ellC d (u i : ℂ) (decide (i ∈ J))) *
                (∏ v ∈ X \ Y', SCSparse.ellC d (u v : ℂ) (decide (v ∈ J))))) *
              (∏ i ∈ Y', SCSparse.ellC d (y i) (decide (i ∈ J))) := by ring
          _ = (CX : ℂ) * ((∏ v ∈ J, SCArms.extAct d X u v : ℝ) : ℂ) *
              (∏ i ∈ Y', SCSparse.ellC d (y i) (decide (i ∈ J))) := by rw [hJw']
      rw [← mul_div_assoc, ← mul_div_assoc, eq_div_iff hprod_ne]
      linear_combination hgoal
    -- Sum `H_fwc` over all `ω ∈ D.powerset`.
    have hsum_fwc : ∑ K ∈ indepSets H univ,
          ((∏ v ∈ K, SCArms.extAct d X u v : ℝ) : ℂ) *
            (∏ i ∈ Y', SCSparse.ellC d (y i) (decide (i ∈ K)) /
              SCSparse.ellC d (u i : ℂ) (decide (i ∈ K))) =
        ∑ K ∈ indepSets H univ,
          ((∏ v ∈ K, SCArms.extAct d X u v : ℝ) : ℂ) *
            SCSparse.Fw H X d u Y' D (K ∩ D) y := by
      have h1 : ∑ ω ∈ D.powerset, ∑ K ∈ indepSets H univ,
            (if K ∩ D = ω then
              ((∏ v ∈ K, SCArms.extAct d X u v : ℝ) : ℂ) *
                (∏ i ∈ Y', SCSparse.ellC d (y i) (decide (i ∈ K)) /
                  SCSparse.ellC d (u i : ℂ) (decide (i ∈ K))) else 0) =
          ∑ ω ∈ D.powerset, SCSparse.Fw H X d u Y' D ω y *
            ((∑ K ∈ indepSets H univ,
              if K ∩ D = ω then ∏ v ∈ K, SCArms.extAct d X u v else 0 : ℝ) : ℂ) :=
        Finset.sum_congr rfl fun ω hω =>
          H_fwc V H X u Y' D hact_nn (fun i _ => hact_pos i) (fun i _ => hu_lt1 i) hFar
            ω (Finset.mem_powerset.1 hω) y
      have hL : ∑ ω ∈ D.powerset, ∑ K ∈ indepSets H univ,
            (if K ∩ D = ω then
              ((∏ v ∈ K, SCArms.extAct d X u v : ℝ) : ℂ) *
                (∏ i ∈ Y', SCSparse.ellC d (y i) (decide (i ∈ K)) /
                  SCSparse.ellC d (u i : ℂ) (decide (i ∈ K))) else 0) =
          ∑ K ∈ indepSets H univ,
            ((∏ v ∈ K, SCArms.extAct d X u v : ℝ) : ℂ) *
              (∏ i ∈ Y', SCSparse.ellC d (y i) (decide (i ∈ K)) /
                SCSparse.ellC d (u i : ℂ) (decide (i ∈ K))) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun K _ => ?_
        rw [Finset.sum_ite_eq D.powerset (K ∩ D),
          if_pos (Finset.mem_powerset.2 Finset.inter_subset_right)]
      have hR : ∑ ω ∈ D.powerset, SCSparse.Fw H X d u Y' D ω y *
            ((∑ K ∈ indepSets H univ,
              if K ∩ D = ω then ∏ v ∈ K, SCArms.extAct d X u v else 0 : ℝ) : ℂ) =
          ∑ K ∈ indepSets H univ,
            ((∏ v ∈ K, SCArms.extAct d X u v : ℝ) : ℂ) *
              SCSparse.Fw H X d u Y' D (K ∩ D) y := by
        have hpush : ∀ ω ∈ D.powerset, SCSparse.Fw H X d u Y' D ω y *
              ((∑ K ∈ indepSets H univ,
                if K ∩ D = ω then ∏ v ∈ K, SCArms.extAct d X u v else 0 : ℝ) : ℂ) =
            ∑ K ∈ indepSets H univ,
              if K ∩ D = ω then ((∏ v ∈ K, SCArms.extAct d X u v : ℝ) : ℂ) *
                SCSparse.Fw H X d u Y' D ω y else 0 := by
          intro ω _
          rw [Complex.ofReal_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun K _ => ?_
          split_ifs <;> simp [mul_comm]
        rw [Finset.sum_congr rfl hpush, Finset.sum_comm]
        refine Finset.sum_congr rfl fun K _ => ?_
        rw [Finset.sum_ite_eq D.powerset (K ∩ D),
          if_pos (Finset.mem_powerset.2 Finset.inter_subset_right)]
      rw [← hL, ← hR]; exact h1
    -- Split the LHS of `hsum_fwc` using isolated vertices outside `T`.
    have hsplit_L := sum_indepSets_split H T hH_edges (SCArms.extAct d X u) Complex.ofRealHom
      (fun K => ∏ i ∈ Y', SCSparse.ellC d (y i) (decide (i ∈ K)) /
        SCSparse.ellC d (u i : ℂ) (decide (i ∈ K)))
      (fun K => Finset.prod_congr rfl fun i hi => by
        have hiT : i ∈ T := hY'T hi
        simp [Finset.mem_inter, hiT])
    have hCiso_cast : ∑ Kiso ∈ (univ \ T).powerset,
        Complex.ofRealHom (∏ v ∈ Kiso, SCArms.extAct d X u v) = (Ciso : ℂ) := by
      simp [Ciso]
    rw [hCiso_cast] at hsplit_L
    simp only [Complex.ofRealHom_eq_coe] at hsplit_L
    have hCiso_ne : (Ciso : ℂ) ≠ 0 := by exact_mod_cast hCiso_pos.ne'
    have hZwT_ne : (SCClock.Zw H (SCArms.extAct d X u) T : ℂ) ≠ 0 := by
      exact_mod_cast (SCClock.Zw_pos hact_nn T).ne'
    have hZwU_ne : (SCClock.Zw H (SCArms.extAct d X u) univ : ℂ) ≠ 0 := by
      exact_mod_cast (SCClock.Zw_pos hact_nn univ).ne'
    rw [hLHS_rew]
    unfold hcEC
    rw [hZe_eq, hZw_univ, Complex.ofReal_mul, Complex.ofReal_mul]
    have hmain : (Ciso : ℂ) * ∑ J ∈ indepSets H T,
          ((∏ v ∈ J, SCArms.extAct d X u v : ℝ) : ℂ) *
            (∏ i ∈ Y', SCSparse.ellC d (y i) (decide (i ∈ J)) /
              SCSparse.ellC d (u i : ℂ) (decide (i ∈ J))) =
        ∑ K ∈ indepSets H univ,
          ((∏ v ∈ K, SCArms.extAct d X u v : ℝ) : ℂ) *
            SCSparse.Fw H X d u Y' D (K ∩ D) y := by
      rw [← hsplit_L]
      exact hsum_fwc
    change (CX : ℂ) * _ = (CX : ℂ) * (SCClock.Zw H (SCArms.extAct d X u) T : ℂ) *
      ((∑ K ∈ indepSets H univ, ((∏ v ∈ K, SCArms.extAct d X u v : ℝ) : ℂ) *
        SCSparse.Fw H X d u Y' D (K ∩ D) y) /
        ((Ciso : ℂ) * (SCClock.Zw H (SCArms.extAct d X u) T : ℂ)))
    rw [← hmain]
    field_simp [hCiso_ne, hZwT_ne]

end N
end SCV6
end CritFPTAS
