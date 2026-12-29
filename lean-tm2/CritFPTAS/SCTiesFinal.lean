import CritFPTAS.SCTiesN_lemmaE_prime_stretch
import CritFPTAS.SCTiesN_reaches_sink_iff
import CritFPTAS.SCTiesN_func_comp_cycle
import CritFPTAS.SCTiesN_func_comp_branch
import CritFPTAS.SCTiesN_mat_perm_cycles
import CritFPTAS.SCTiesN_word_role_abstract
import CritFPTAS.SCTiesN_preceding_string_bound
import CritFPTAS.SCTiesN_rootHit_shape_cs
import CritFPTAS.SCTiesN_unhitOrd_m3_bound
import CritFPTAS.SCTiesN_fixedRecv_ext_bound
import CritFPTAS.SCTiesN_two_copy_adm_iff
import CritFPTAS.SCTiesN_two_copy_total_eq
import CritFPTAS.SCTiesN_consec_part_card
import CritFPTAS.SCTiesN_m4_block_weight_sum
import CritFPTAS.SCTiesN_ties_nonvac_witness

/-!
# SC-TIES assembly (`SCTiesFinal`)

The 15 frozen node statements and all frozen target statements are copied verbatim from
`SCTiesNodes.lean` and `SCTies.lean`; their proof bodies use the corresponding
`SCTiesN_<node>.lean` theorems. This module imports no skeleton or node-statement module.
-/

noncomputable section

namespace CritFPTAS.SCTies.N

/-- Lemma E′: every intra-word arrow is a stretch hit on the first carrier at depth 0 (`cover.md:23,28,32,62`, `geometry.md:93`). -/
theorem lemmaE_prime_stretch : LemmaEPrimeStmt := by
  exact lemmaE_prime_stretch_proof

/-- Sink component structure: unique sink, reachability, no periodic rows, singleton when unhit (`ties.md:3`, `cover.md:10–11,22`). -/
theorem reaches_sink_iff : ReachesSinkStmt := by
  exact reaches_sink_iff_proof

/-- Sink-free component structure: unique directed cycle `Fin p ↪ Row` reached by all rows (`ties.md:3`, `geometry.md:60`, `cover.md:50`). -/
theorem func_comp_cycle : FuncCompCycleStmt := by
  exact func_comp_cycle_proof

/-- Off-cycle branch decomposition on a sink-free weak component (`geometry.md:101`, `ties.md:56`). -/
theorem func_comp_branch : FuncCompBranchStmt := by
  exact func_comp_branch_proof

/-- Matrix-row permutation consequences: matrix rows are periodic, cycles all-matrix, off-cycle non-sinks scalar (`cover.md:13,28,50`, `geometry.md:60`). -/
theorem mat_perm_cycles : MatCyclesStmt := by
  exact mat_perm_cycles_proof

/-- Abstract O/P word-role tilted sum under the A2.3 span-rate budget (`ties.md:43–48`, `A2-VERDICT` §1.4). -/
theorem word_role_abstract : WordRoleAbstractStmt := by
  exact word_role_abstract_proof

/-- Preceding-string composition sum bound (`ties.md:48–49`, `combination.md:45`). -/
theorem preceding_string_bound : PrecedingStringStmt := by
  exact preceding_string_bound_proof

/-- Per-shape receiving-root `L²` interpolation and Cauchy–Schwarz bound (`ties.md:58`). -/
theorem rootHit_shape_cs : RootHitShapeStmt := by
  exact rootHit_shape_cs_proof

/-- Class-2 `HM3` unhit ordinary forecast norm bound from `(M3b)` (`ties.md:52,58`). -/
theorem unhitOrd_m3_bound : HM3Stmt := by
  exact unhitOrd_m3_bound_proof

/-- Class-1 `H60` external receiver sum via `SCGeom.count_total_small` and `(M2)` budget shift (`ties.md:60`). -/
theorem fixedRecv_ext_bound : H60Stmt := by
  exact fixedRecv_ext_bound_proof

/-- Two-copy block-diagonality of `K`, zero `P` diagonal, and admissibility splitting (`ties.md:7,73`, `combination.md:103`). -/
theorem two_copy_adm_iff : TwoCopyAdmStmt := by
  exact two_copy_adm_iff_proof

/-- Two-copy positive-sum factorization `total ∅ = ∑ L, Xf L * Xt L` (`ties.md:73`, `combination.md:103`). -/
theorem two_copy_total_eq : TwoCopyAdmStmt → TwoCopyTotalStmt := by
  exact two_copy_total_eq_proof

/-- Consecutive ordered partitions of `T` inject into `T.powerset`, giving cardinality `≤ 2^|T|` (`ties.md:67`). -/
theorem consec_part_card : ConsecPartCardStmt := by
  exact consec_part_card_proof

/-- `M4-COUNT`: per-block inverse-weight sum over marked-word lists with fixed marked set `T₀` is `≤ 2` (`ties.md:67–69`). -/
theorem m4_block_weight_sum : ConsecPartCardStmt → M4CountStmt := by
  exact m4_block_weight_sum_proof

/-- Non-vacuity witness on `WeakComp A` (`ties.md:7–58`, `GAPS` P16). -/
theorem ties_nonvac_witness : ShapeStmt → TiesNonVacStmt := by
  exact ties_nonvac_witness_proof

end CritFPTAS.SCTies.N

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCTies

open Finset
open CritFPTAS.SCCube
open CritFPTAS.Probe2A2

/-! ## §1. Lemma E′ (`cover.md:23,28,32,62`, `geometry.md:93`) -/

/-- Lemma E′ on abstract `ArrowData` (`cover.md:23,28,32,62`, `geometry.md:93`). -/
theorem lemmaE_prime : LemmaEPrimeStmt := N.lemmaE_prime_stretch

/-- Lemma E′ specialized to D6 v2/v3 `SC.Phi.arrowView` (`SCPhi2Place.lean:272`, `cover.md:32,62`). -/
theorem lemmaE_prime_phi (d : ℕ) : LemmaEPrimePhiStmt d := by
  intro rs hnd hconv a b hw he
  exact (N.lemmaE_prime_stretch (SC.Phi.arrowView rs) (SC.Phi.arrowView_conv hnd hconv)).1 hw he

/-! ## §2. Functional-graph lemma SHAPE and CLASSIFY assembly (`ties.md:3,56`, `A2-VERDICT` P-2) -/

/-- Functional-graph lemma SHAPE deriving `ShapeFacts A` for every finite `ArrowData` (`ties.md:3,56`). -/
theorem shape_theorem : ShapeStmt := by
  intro Row Word SetId _ _ A
  classical
  have hmem_sink : ∀ {c : WeakComp A} {s : Row}, s ∈ compSinks A c →
      s ∈ compRows A c ∧ arrowSucc A s = none := fun hs => by
    simpa [compSinks] using hs
  have hroot_mem : ∀ c r h, compShape A c = .forecast r h → r ∈ compRows A c := by
    intro c r h hsh
    unfold compShape at hsh; dsimp only at hsh
    split_ifs at hsh with hS h1 h2
    · cases hout : A.out hS.choose <;> simp [hout] at hsh
      exact hsh.1 ▸ (hmem_sink hS.choose_spec).1
  have hunhit : ∀ c r, compShape A c = .forecast r false → compRows A c ⊆ {r} := by
    intro c r hsh
    unfold compShape at hsh; dsimp only at hsh
    split_ifs at hsh with hS h1 h2
    · cases hout : A.out hS.choose <;> simp [hout] at hsh
      rcases hsh with ⟨rfl, hno⟩
      exact (N.reaches_sink_iff A c hS.choose_spec).2.2.2 (fun ⟨u, hu⟩ => hno u hu)
  have hhit : ∀ c r, compShape A c = .forecast r true →
      A.out r = .none ∧ (∃ u ∈ compRows A c, A.edge u r) ∧
        (∀ x ∈ compRows A c, Reaches A x r) ∧ compPer A c = ∅ := by
    intro c r hsh
    unfold compShape at hsh; dsimp only at hsh
    split_ifs at hsh with hS h1 h2
    · cases hout : A.out hS.choose <;> simp [hout] at hsh
      rcases hsh with ⟨rfl, ⟨u, hu⟩⟩
      have hsr := hS.choose_spec
      have hinfo := N.reaches_sink_iff A c hsr
      have hu_mem : u ∈ compRows A c := by
        rw [mem_compRows]
        have hs_mem : hS.choose ∈ compRows A c := (hmem_sink hsr).1
        rw [mem_compRows] at hs_mem
        rw [← hs_mem]
        exact Quotient.sound (.fwd (.refl u) hu)
      exact ⟨hout, ⟨u, hu_mem, hu⟩, hinfo.2.1, hinfo.2.2.1⟩
  have hfixed : ∀ c, compShape A c = .fixed →
      ∃ s ∈ compRows A c, A.out s = .wall ∧ (∀ x ∈ compRows A c, Reaches A x s) ∧
        compPer A c = ∅ := by
    intro c hsh
    unfold compShape at hsh; dsimp only at hsh
    split_ifs at hsh with hS h1 h2
    · have hsr := hS.choose_spec
      obtain ⟨hsmem, hsucc⟩ := hmem_sink hsr
      have hinfo := N.reaches_sink_iff A c hsr
      cases hout : A.out hS.choose with
      | none => simp [hout] at hsh
      | wall => exact ⟨hS.choose, hsmem, hout, hinfo.2.1, hinfo.2.2.1⟩
      | demand t r' => simp [arrowSucc, hout] at hsucc
      | matrix r' => simp [arrowSucc, hout] at hsucc
  have hloop : ∀ c v, compShape A c = .loop v →
      v ∈ compRows A c ∧ A.edge v v ∧ compPer A c = {v} ∧ ∀ x ∈ compRows A c, Reaches A x v := by
    intro c v hsh
    unfold compShape at hsh; dsimp only at hsh
    split_ifs at hsh with hS h1 h2
    · cases hout : A.out hS.choose <;> simp [hout] at hsh
    · simp only [Shape.loop.injEq] at hsh
      subst hsh
      have hS0 : compSinks A c = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
      obtain ⟨-, hreach, -, p, hp, cyc, hmap, hedge⟩ := N.func_comp_cycle A c hS0
      have hspec : compPer A c = {(Finset.card_eq_one.mp h1).choose} :=
        (Finset.card_eq_one.mp h1).choose_spec
      set v := (Finset.card_eq_one.mp h1).choose
      have hv_per : v ∈ compPer A c := by rw [hspec]; exact mem_singleton_self v
      have hv_row : v ∈ compRows A c := (mem_filter.mp hv_per).1
      have hp1 : p = 1 := by
        have hc := congr_arg Finset.card hmap
        rw [Finset.card_map, Finset.card_univ, Fintype.card_fin] at hc
        omega
      subst hp1
      have hcyc0 : cyc 0 = v := by
        have hmem : cyc 0 ∈ compPer A c := hmap ▸ mem_map.mpr ⟨0, mem_univ 0, rfl⟩
        rw [hspec, mem_singleton] at hmem
        exact hmem
      have hvv : A.edge v v := by
        have h0 := hedge 0
        have hrot : finRotate 1 0 = 0 := Subsingleton.elim _ _
        rwa [hrot, hcyc0] at h0
      refine ⟨hv_row, hvv, hspec, fun x hx => ?_⟩
      obtain ⟨u, hu, hxu⟩ := hreach x hx
      rw [hspec, mem_singleton] at hu
      exact hu ▸ hxu
  have htwo_all : ∀ c v₁ v₂, compShape A c = .two v₁ v₂ →
      (A.edge v₁ v₂ ∧ A.edge v₂ v₁) ∧
      (v₁ ∈ compRows A c ∧ v₂ ∈ compRows A c ∧ v₁ ≠ v₂ ∧ compPer A c = {v₁, v₂} ∧
        ∀ x ∈ compRows A c, Reaches A x v₁) := by
    intro c v₁ v₂ hsh
    unfold compShape at hsh; dsimp only at hsh
    split_ifs at hsh with hS h1 h2
    · cases hout : A.out hS.choose <;> simp [hout] at hsh
    · simp only [Shape.two.injEq] at hsh
      rcases hsh with ⟨rfl, rfl⟩
      have hS0 : compSinks A c = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
      obtain ⟨-, hreach, hconnP, p, hp, cyc, hmap, hedge⟩ := N.func_comp_cycle A c hS0
      have hspec := (Finset.card_eq_two.mp h2).choose_spec.choose_spec
      set v₁ := (Finset.card_eq_two.mp h2).choose
      set v₂ := (Finset.card_eq_two.mp h2).choose_spec.choose
      have hne : v₁ ≠ v₂ := hspec.1
      have hPeq : compPer A c = {v₁, v₂} := hspec.2
      have hv₁_per : v₁ ∈ compPer A c := by rw [hPeq]; simp
      have hv₂_per : v₂ ∈ compPer A c := by rw [hPeq]; simp
      have hp2 : p = 2 := by
        have hc := congr_arg Finset.card hmap
        rw [Finset.card_map, Finset.card_univ, Fintype.card_fin] at hc
        omega
      subst hp2
      have h0mem : cyc 0 ∈ ({v₁, v₂} : Finset Row) := hPeq ▸ hmap ▸ mem_map.mpr ⟨0, mem_univ 0, rfl⟩
      have h1mem : cyc 1 ∈ ({v₁, v₂} : Finset Row) := hPeq ▸ hmap ▸ mem_map.mpr ⟨1, mem_univ 1, rfl⟩
      have h01ne : cyc 0 ≠ cyc 1 := fun h => by
        have := cyc.injective h; exact absurd this (by decide)
      have he01 : A.edge (cyc 0) (cyc 1) := by
        have h := hedge 0
        have hrot : finRotate 2 0 = 1 := by decide
        rwa [hrot] at h
      have he10 : A.edge (cyc 1) (cyc 0) := by
        have h := hedge 1
        have hrot : finRotate 2 1 = 0 := by decide
        rwa [hrot] at h
      have hedges : A.edge v₁ v₂ ∧ A.edge v₂ v₁ := by
        simp only [mem_insert, mem_singleton] at h0mem h1mem
        rcases h0mem with h0 | h0 <;> rcases h1mem with h1' | h1'
        · exact absurd (h0.trans h1'.symm) h01ne
        · rw [← h0, ← h1']; exact ⟨he01, he10⟩
        · rw [← h0, ← h1']; exact ⟨he10, he01⟩
        · exact absurd (h0.trans h1'.symm) h01ne
      refine ⟨hedges, (mem_filter.mp hv₁_per).1, (mem_filter.mp hv₂_per).1, hne, hPeq,
        fun x hx => ?_⟩
      obtain ⟨u, hu, hxu⟩ := hreach x hx
      exact Relation.ReflTransGen.trans hxu (hconnP u hu v₁ hv₁_per)
  have hlong : ∀ c, compShape A c = .long →
      ∃ (n : ℕ) (cyc : Fin (n + 3) ↪ Row),
        univ.map cyc = compPer A c ∧
        (∀ k, A.edge (cyc k) (cyc (finRotate (n + 3) k))) ∧
        ∀ x ∈ compRows A c, ∃ k, Reaches A x (cyc k) := by
    intro c hsh
    unfold compShape at hsh; dsimp only at hsh
    split_ifs at hsh with hS h1 h2
    · cases hout : A.out hS.choose <;> simp [hout] at hsh
    · have hS0 : compSinks A c = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
      obtain ⟨-, hreach, -, p, hp, cyc, hmap, hedge⟩ := N.func_comp_cycle A c hS0
      have hcard : p = (compPer A c).card := by
        have hc := congr_arg Finset.card hmap
        rw [Finset.card_map, Finset.card_univ, Fintype.card_fin] at hc
        exact hc
      obtain ⟨n, rfl⟩ : ∃ n, p = n + 3 := ⟨p - 3, by omega⟩
      refine ⟨n, cyc, hmap, hedge, fun x hx => ?_⟩
      obtain ⟨u, hu, hxu⟩ := hreach x hx
      rw [← hmap, mem_map] at hu
      obtain ⟨k, -, rfl⟩ := hu
      exact ⟨k, hxu⟩
  have hbranch : ∀ c u,
      ((∃ v, compShape A c = .loop v) ∨ (∃ v₁ v₂, compShape A c = .two v₁ v₂)) →
      u ∈ compRows A c → u ∉ (compShape A c).cycRows →
      ∃ (R w : Row) (Br : Finset Row),
        R ∈ (compShape A c).cycRows ∧ w ∈ Br ∧ u ∈ Br ∧
        Br ⊆ compRows A c \ (compShape A c).cycRows ∧ A.edge w R ∧
        ∀ x ∈ Br, x ≠ w → ∃ y ∈ Br, A.edge x y := by
    intro c u hshort hu hu_not
    have hS0 : compSinks A c = ∅ := by
      rcases hshort with ⟨v, hv⟩ | ⟨v₁, v₂, hv⟩
      · unfold compShape at hv
        split_ifs at hv with hS
        · cases hout : A.out hS.choose <;> simp [hout] at hv
        · exact Finset.not_nonempty_iff_eq_empty.mp hS
      · unfold compShape at hv
        split_ifs at hv with hS
        · cases hout : A.out hS.choose <;> simp [hout] at hv
        · exact Finset.not_nonempty_iff_eq_empty.mp hS
    have hcyc_eq : (compShape A c).cycRows = compPer A c := by
      rcases hshort with ⟨v, hv⟩ | ⟨v₁, v₂, hv⟩
      · rw [hv, Shape.cycRows, (hloop c v hv).2.2.1]
      · rw [hv, Shape.cycRows, (htwo_all c v₁ v₂ hv).2.2.2.2.1]
    obtain ⟨-, hreach, -, -⟩ := N.func_comp_cycle A c hS0
    rw [hcyc_eq] at hu_not ⊢
    exact N.func_comp_branch A c hS0 hreach u hu hu_not
  exact ⟨hroot_mem, hunhit, hhit, hfixed, hloop,
    fun c v₁ v₂ h => (htwo_all c v₁ v₂ h).1,
    fun c v₁ v₂ h => (htwo_all c v₁ v₂ h).2,
    hlong, hbranch⟩

/-- Matrix-row permutation consequences (`cover.md:13,28,50`, `geometry.md:60`). -/
theorem mat_cycles : MatCyclesStmt := N.mat_perm_cycles

/-- Construct `Probe2A2.CompSys` directly from raw `ArrowData` (`CompSys.shape` becomes a theorem). -/
noncomputable def compSysOf_arrow {Name Row Word SetId : Type} [Fintype Row] [DecidableEq Row]
    (A : ArrowData Row Word SetId) (N : NameData Name Word) (nm : Row → Option Name)
    (hword : ∀ r i, nm r = some i → A.word r = N.nWord i)
    (hcopy : ∀ r i, nm r = some i → A.copy r = N.nCopy i)
    (w : WeakComp A → ℝ) (hw : ∀ c, 0 ≤ w c) :
    CompSys Name Row Word SetId (WeakComp A) :=
  compSysOf A N nm hword hcopy w hw (shape_theorem A)

/-! ## §3. Word-role Cauchy–Schwarz, span-rate budget, and preceding strings (`ties.md:43–49`) -/

/-- Concrete O/P word-role tilted sum on `SC.Words.descSet` consuming frozen `IfW3Forall` (`ties.md:43–48`). -/
theorem word_role_sum (d g c₁ : ℕ) (hw3 : IfW3Forall d g c₁) : WordRoleSumStmt d g c₁ := by
  intro hd hg η Ko Kst Krun R hη0 hη1 hKo hKst hKrun hR
  obtain ⟨K, hK1, hcnt, hsum⟩ := hw3 hd hg
  have hη5_pos : 0 < η ^ 5 := pow_pos hη0 5
  have hη5_le : η ^ 5 ≤ 1 := pow_le_one₀ hη0.le hη1
  have hCη : 1 ≤ K / η ^ 5 := by
    rw [le_div_iff₀ hη5_pos]; linarith
  have hK0 : 0 ≤ Ko * Kst ^ 2 * Krun ^ 4 := by positivity
  have hθ0 : 0 < thetaW d := thetaW_pos hd
  have hθ1 : thetaW d < 1 := by
    have hlt := thetaW_lt hd
    have hd1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have hdiv : 1 / ((d : ℝ) - 1) ≤ 1 := div_le_one_of_le₀ hd1 (by linarith)
    linarith
  have habs := N.word_role_abstract (K / η ^ 5) (Ko * Kst ^ 2 * Krun ^ 4) (thetaW d)
    (c₁ + 2 * g + 4) η R hCη hK0 hθ0 hθ1 hη0 hR
  have hsub : ∀ (F : Finset (SC.Phi.WWord d)) (k l : ℕ),
      (∀ D ∈ F, 1 ≤ D.deg ∧ D ∈ SC.Words.descSet (d := d) g c₁ D.deg D.l) →
      (↑(F.filter (fun D => D.deg = k ∧ D.l = l)) : Set (SC.Phi.WWord d)) ⊆
        SC.Words.descSet (d := d) g c₁ k l := by
    intro F k l hF D hD
    simp only [Finset.mem_coe, Finset.mem_filter] at hD
    obtain ⟨hDF, rfl, rfl⟩ := hD
    exact (hF D hDF).2
  have hcard : ∀ (F : Finset (SC.Phi.WWord d)),
      (∀ D ∈ F, 1 ≤ D.deg ∧ D ∈ SC.Words.descSet (d := d) g c₁ D.deg D.l) →
      ∀ k l : ℕ, ((F.filter (fun D => D.deg = k ∧ D.l = l)).card : ℝ) ≤
        (K / η ^ 5) ^ (1 + k) * Real.exp (η * l) := by
    intro F hF k l
    have hfin := (hcnt η hη0 hη1 k l).1.1
    have hbd := (hcnt η hη0 hη1 k l).1.2
    have hle : (F.filter (fun D => D.deg = k ∧ D.l = l)).card ≤
        (SC.Words.descSet (d := d) g c₁ k l).ncard := by
      rw [← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard (hsub F k l hF) hfin
    exact (Nat.cast_le.mpr hle).trans hbd
  have hcf_bd : ∀ (F : Finset (SC.Phi.WWord d)) (cf : SC.Phi.WWord d → ℝ),
      (∀ D ∈ F, 1 ≤ D.deg ∧ D ∈ SC.Words.descSet (d := d) g c₁ D.deg D.l) →
      (∀ k l, ∀ D ∈ SC.Words.descSet (d := d) g c₁ k l,
        |cf D| ≤ Ko ^ k * Kst ^ D.stg * Krun ^ D.rn * thetaW d ^ D.l) →
      ∀ k l : ℕ, ∑ D ∈ F.filter (fun D => D.deg = k ∧ D.l = l), |cf D| ≤
        (K / η ^ 5) ^ (1 + k) * Real.exp (η * l) * ((Ko * Kst ^ 2 * Krun ^ 4) ^ k * thetaW d ^ l) := by
    intro F cf hF hcf k l
    exact (hsum η hη0 hη1 Ko Kst Krun hKo hKst hKrun k l).1 cf (hcf k l)
      (F.filter (fun D => D.deg = k ∧ D.l = l)) (hsub F k l hF)
  constructor
  · intro hrate δ hδ
    obtain ⟨t₀, ht₀, hbound⟩ := habs.1 hrate δ hδ
    refine ⟨t₀, ht₀, fun t ht0 htt0 F cf hF hcf => ?_⟩
    exact hbound t ht0 htt0 F (·.deg) (·.l) (·.span) cf
      (fun D hD => (hF D hD).1)
      (fun D hD => (SC.Words.descSet_span hg (hF D hD).2).2)
      (hcard F hF)
      (hcf_bd F cf hF hcf)
  · intro hrate δ hδ
    obtain ⟨t₀, ht₀, hbound⟩ := habs.2 hrate δ hδ
    refine ⟨t₀, ht₀, fun t ht0 htt0 F cf hF hcf => ?_⟩
    exact hbound t ht0 htt0 F (·.deg) (·.l) (·.span) cf
      (fun D hD => (hF D hD).1)
      (fun D hD => (SC.Words.descSet_span hg (hF D hD).2).2)
      (hcf_bd F cf hF hcf)

/-- Preceding-string price bound (`ties.md:48–49`, `combination.md:45`). -/
theorem preceding_string_sum : PrecedingStringStmt := N.preceding_string_bound

/-! ## §4. Class-1 H58, Class-2 HM3, Class-1 H60, and full `(M2)` assembly (`ties.md:50–60`) -/

/-- Class-2 `HM3` unhit ordinary forecast norm bound from `(M3b)` (`ties.md:52,58`). -/
theorem hm3_unhit_ord : HM3Stmt := N.unhitOrd_m3_bound

/-- Class-1 `H58` receiving scalar forecast root mass bound (`ties.md:58`). -/
theorem h58_root_hit : H58Stmt := by
  intro Name Row Word SetId Comp Shp Child P K _ _ _ _ _ _ _ _ _ _
    S shp kσ hrows fam spanK Wfam hW0 Ch c₀ hc₀ inc Sup L1₀ act
    hinc0 hSup0 hL10 hact0 hSup ε' Z CM3 E hZ hCM3 hE hL1 hM3 henc
  have hCE : 0 ≤ CM3 * E := mul_nonneg hCM3 hE
  have hM3sum_nn : 0 ≤ ∑ p : P, ∑ k : K, Real.exp (-(ε' * (spanK k : ℝ))) * Wfam p k ^ 2 :=
    sum_nonneg fun p _ => sum_nonneg fun k _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hZ_le : Z ≤ CM3 * E := by linarith
  have hWsq : ∀ σ : Shp, ∑ p : P, Wfam p (fam σ) ^ 2 ≤
      Real.exp (ε' * (spanK (fam σ) : ℝ)) * (CM3 * E) := by
    intro σ
    have hsingle : ∑ p : P, Real.exp (-(ε' * (spanK (fam σ) : ℝ))) * Wfam p (fam σ) ^ 2 ≤
        CM3 * E := by
      have hle : ∑ p : P, Real.exp (-(ε' * (spanK (fam σ) : ℝ))) * Wfam p (fam σ) ^ 2 ≤
          ∑ p : P, ∑ k : K, Real.exp (-(ε' * (spanK k : ℝ))) * Wfam p k ^ 2 :=
        sum_le_sum fun p _ =>
          Finset.single_le_sum
            (f := fun k : K => Real.exp (-(ε' * (spanK k : ℝ))) * Wfam p k ^ 2)
            (fun k _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (mem_univ (fam σ))
      linarith
    have hfac : ∑ p : P, Wfam p (fam σ) ^ 2 =
        Real.exp (ε' * (spanK (fam σ) : ℝ)) *
          ∑ p : P, Real.exp (-(ε' * (spanK (fam σ) : ℝ))) * Wfam p (fam σ) ^ 2 := by
      rw [mul_sum]
      refine sum_congr rfl fun p _ => ?_
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    rw [hfac]
    exact mul_le_mul_of_nonneg_left hsingle (Real.exp_pos _).le
  have hshape : ∀ σ : Shp,
      ∑ c ∈ univ.filter (fun c => S.ctype c = .rootHit ∧ shp c = σ), S.w c ≤
        act σ * Real.exp (ε' * (spanK (fam σ) : ℝ) / 2) *
          (∏ c ∈ (Ch σ).erase (c₀ σ), Sup σ c) * Real.sqrt (Sup σ (c₀ σ) * L1₀ σ) * (CM3 * E) := by
    intro σ
    set BW := Real.exp (ε' * (spanK (fam σ) : ℝ)) * (CM3 * E)
    have hBW0 : 0 ≤ BW := mul_nonneg (Real.exp_pos _).le hCE
    have hcs := N.rootHit_shape_cs (Ch σ) (c₀ σ) (hc₀ σ)
      (fun p => Wfam p (fam σ)) (inc σ) (Sup σ) (L1₀ σ) Z BW
      (fun p => hW0 p (fam σ)) (hinc0 σ) (hSup0 σ) (hL10 σ) hZ hBW0
      (hSup σ) (hL1 σ) (hWsq σ)
    have hSup0_c0 : 0 ≤ Sup σ (c₀ σ) := hSup0 σ (c₀ σ) (hc₀ σ)
    have hsq_le : Real.sqrt (Sup σ (c₀ σ) * L1₀ σ * Z * BW) ≤
        Real.exp (ε' * (spanK (fam σ) : ℝ) / 2) * Real.sqrt (Sup σ (c₀ σ) * L1₀ σ) * (CM3 * E) := by
      have harg : Sup σ (c₀ σ) * L1₀ σ * Z * BW ≤
          (Sup σ (c₀ σ) * L1₀ σ) * (Real.exp (ε' * (spanK (fam σ) : ℝ) / 2) * (CM3 * E)) ^ 2 := by
        have hexp2 : Real.exp (ε' * (spanK (fam σ) : ℝ) / 2) ^ 2 =
            Real.exp (ε' * (spanK (fam σ) : ℝ)) := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        rw [mul_pow, hexp2]
        have hSL : 0 ≤ Sup σ (c₀ σ) * L1₀ σ := mul_nonneg hSup0_c0 (hL10 σ)
        have hExpCE : 0 ≤ Real.exp (ε' * (spanK (fam σ) : ℝ)) * (CM3 * E) := hBW0
        calc Sup σ (c₀ σ) * L1₀ σ * Z * (Real.exp (ε' * (spanK (fam σ) : ℝ)) * (CM3 * E))
            ≤ Sup σ (c₀ σ) * L1₀ σ * (CM3 * E) *
                (Real.exp (ε' * (spanK (fam σ) : ℝ)) * (CM3 * E)) := by
              gcongr
          _ = (Sup σ (c₀ σ) * L1₀ σ) * (Real.exp (ε' * (spanK (fam σ) : ℝ)) * (CM3 * E) ^ 2) := by
              ring
      calc Real.sqrt (Sup σ (c₀ σ) * L1₀ σ * Z * BW)
          ≤ Real.sqrt ((Sup σ (c₀ σ) * L1₀ σ) *
              (Real.exp (ε' * (spanK (fam σ) : ℝ) / 2) * (CM3 * E)) ^ 2) :=
            Real.sqrt_le_sqrt harg
        _ = Real.sqrt (Sup σ (c₀ σ) * L1₀ σ) *
              (Real.exp (ε' * (spanK (fam σ) : ℝ) / 2) * (CM3 * E)) := by
            rw [Real.sqrt_mul (mul_nonneg hSup0_c0 (hL10 σ)),
              Real.sqrt_sq (mul_nonneg (Real.exp_pos _).le hCE)]
        _ = Real.exp (ε' * (spanK (fam σ) : ℝ) / 2) * Real.sqrt (Sup σ (c₀ σ) * L1₀ σ) *
              (CM3 * E) := by ring
    have hprod_nn : 0 ≤ ∏ c ∈ (Ch σ).erase (c₀ σ), Sup σ c :=
      prod_nonneg fun c hc => hSup0 σ c (mem_of_mem_erase hc)
    calc ∑ c ∈ univ.filter (fun c => S.ctype c = .rootHit ∧ shp c = σ), S.w c
        ≤ act σ * ∑ p, Wfam p (fam σ) * (∏ c ∈ Ch σ, inc σ c p) := henc σ
      _ ≤ act σ * ((∏ c ∈ (Ch σ).erase (c₀ σ), Sup σ c) *
            Real.sqrt (Sup σ (c₀ σ) * L1₀ σ * Z * BW)) :=
          mul_le_mul_of_nonneg_left hcs (hact0 σ)
      _ ≤ act σ * ((∏ c ∈ (Ch σ).erase (c₀ σ), Sup σ c) *
            (Real.exp (ε' * (spanK (fam σ) : ℝ) / 2) *
              Real.sqrt (Sup σ (c₀ σ) * L1₀ σ) * (CM3 * E))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq_le hprod_nn) (hact0 σ)
      _ = _ := by ring
  have hmass := SCGeom.mass1_le_shapes S shp kσ hrows .rootHit
    (fun σ => act σ * Real.exp (ε' * (spanK (fam σ) : ℝ) / 2) *
      (∏ c ∈ (Ch σ).erase (c₀ σ), Sup σ c) * Real.sqrt (Sup σ (c₀ σ) * L1₀ σ) * (CM3 * E))
    hshape
  refine hmass.trans_eq ?_
  rw [sum_mul]
  exact sum_congr rfl fun σ _ => by ring

/-- Class-1 `H60` external receiver bound and `(M2)` budget-shift theorem (`ties.md:60`). -/
theorem h60_fixed_recv : H60Stmt := N.fixedRecv_ext_bound

open Classical in
/-- Full `(M2)` with `H60` budget shift, combining `H58`, `HM3`, `H60` and `SCGeom` (`ties.md:50–60`). -/
theorem ties_m2_budget_shift
    {Name Row Word SetId Comp Shp Child P K EIdx : Type}
    [Fintype Name] [DecidableEq Name] [DecidableEq Row] [Fintype Comp] [DecidableEq Comp]
    [Fintype Shp] [DecidableEq Shp] [DecidableEq Child] [Fintype P] [Fintype K] [DecidableEq EIdx]
    (S : CompSys Name Row Word SetId Comp)
    (hconv : S.A.Conv) (hcopy : S.A.CopyEdge) (hreq : ∀ c, S.ctype c ≠ .optional)
    (a E b58 b60 b95 b101 : ℝ) (ha0 : 0 < a) (ha : a ≤ 1 / 2) (hE : 1 ≤ E) (hb60 : 0 ≤ b60)
    -- shapes and counts
    (shp : Comp → Shp) (kσ : Shp → ℕ) (hrows : ∀ c, (S.rows c).card ≤ kσ (shp c))
    -- H58 + HM3 inputs (from (M3b))
    (fam : Shp → K) (spanK : K → ℕ) (Wfam : P → K → ℝ) (hW0 : ∀ p k, 0 ≤ Wfam p k)
    (ε' Z CM3 : ℝ) (hZ : 0 ≤ Z) (hCM3 : 0 ≤ CM3)
    (hM3 : Z + ∑ p, ∑ k, Real.exp (-(ε' * (spanK k : ℝ))) * Wfam p k ^ 2 ≤ CM3 * E)
    (Ch : Shp → Finset Child) (c₀ : Shp → Child) (hc₀ : ∀ σ, c₀ σ ∈ Ch σ)
    (inc : Shp → Child → P → ℝ) (Sup : Shp → Child → ℝ) (L1₀ act58 : Shp → ℝ)
    (hinc0 : ∀ σ, ∀ c ∈ Ch σ, ∀ p, 0 ≤ inc σ c p)
    (hSup0 : ∀ σ, ∀ c ∈ Ch σ, 0 ≤ Sup σ c)
    (hL10 : ∀ σ, 0 ≤ L1₀ σ) (hact58 : ∀ σ, 0 ≤ act58 σ)
    (hSup : ∀ σ, ∀ c ∈ Ch σ, ∀ p, inc σ c p ≤ Sup σ c)
    (hL1 : ∀ σ, ∑ p, inc σ (c₀ σ) p ≤ L1₀ σ * Z)
    (henc58 : ∀ σ, ∑ c ∈ univ.filter (fun c => S.ctype c = .rootHit ∧ shp c = σ), S.w c ≤
      act58 σ * ∑ p, Wfam p (fam σ) * (∏ c ∈ Ch σ, inc σ c p))
    (hcnt58 : (∑ σ, tieCstar ^ kσ σ * act58 σ * Real.exp (ε' * (spanK (fam σ) : ℝ) / 2) *
      (∏ c ∈ (Ch σ).erase (c₀ σ), Sup σ c) * Real.sqrt (Sup σ (c₀ σ) * L1₀ σ)) * (CM3 * E) ≤ b58)
    (posM3 : Shp → Name → Option P)
    (hinjM3 : ∀ σ i i' p, posM3 σ i = some p → posM3 σ i' = some p → i = i')
    (actM3 : Shp → ℝ) (hactM3 : ∀ σ, 0 ≤ actM3 σ)
    (hencM3 : ∀ σ i, ∑ c ∈ univ.filter (fun c => (S.ctype c = .unhitOrd ∧ i ∈ S.names c) ∧ shp c = σ),
      S.w c ≤ actM3 σ * SCGen.embed (posM3 σ) (fun p => Wfam p (fam σ)) i)
    -- H60 inputs
    (Ext : Finset EIdx) (extOf : Comp → Option EIdx) (Mσ : Shp → ℕ)
    (hk1 : ∀ σ, 1 ≤ kσ σ)
    (hExt : ∀ c, S.ctype c = .fixedRecv → ∃ x ∈ Ext, extOf c = some x)
    (N60 q60 ε60 κ60 : ℝ) (hN60 : 0 ≤ N60) (hq60 : 0 ≤ q60) (hNq60 : N60 * q60 ≤ 1 / 2)
    (hε60 : 0 ≤ ε60) (hεκ60 : ε60 < κ60)
    (hcard60 : ∀ a b : ℕ, ((univ.filter (fun σ : Shp => kσ σ = a ∧ Mσ σ = b)).card : ℝ) ≤
      N60 ^ a * Real.exp (ε60 * b))
    (hbd60 : ∀ x ∈ Ext, ∀ σ : Shp,
      ∑ c ∈ univ.filter (fun c => S.ctype c = .fixedRecv ∧ extOf c = some x ∧ shp c = σ),
        S.w c * tieCstar ^ kσ σ ≤ q60 ^ kσ σ * Real.exp (-(κ60 * (Mσ σ : ℝ))))
    (hcnt60 : (2 * (N60 * q60) * (1 - Real.exp (-(κ60 - ε60)))⁻¹) * (Ext.card : ℝ) ≤ b60)
    -- SC-GEOMETRY class 1, 2, 3 inputs (H95, H101, HG11g, HG11op, HG11hs)
    (X95 X101 : Shp → ℝ)
    (henc95 : ∀ σ, ∑ c ∈ univ.filter (fun c => S.ctype c = .longCyc ∧ shp c = σ), S.w c ≤ X95 σ)
    (henc101 : ∀ σ, ∑ c ∈ univ.filter (fun c => S.ctype c = .shortOff ∧ shp c = σ), S.w c ≤ X101 σ)
    (hcnt95 : ∑ σ, tieCstar ^ kσ σ * X95 σ ≤ b95)
    (hcnt101 : ∑ σ, tieCstar ^ kσ σ * X101 σ ≤ b101)
    (hb : b58 + b95 + b101 ≤ a * E)
    (I : Shp → Type) [∀ σ, Fintype (I σ)] (pos : ∀ σ, Name → Option (I σ))
    (hinj : ∀ σ i i' p, pos σ i = some p → pos σ i' = some p → i = i')
    (f : ∀ σ, I σ → ℝ)
    (henc2 : ∀ σ i, ∑ c ∈ univ.filter (fun c => (S.ctype c = .shortOne ∧ i ∈ S.names c) ∧
      shp c = σ), S.w c ≤ SCGen.embed (pos σ) (f σ) i)
    (β : Shp → ℝ) (hβ0 : ∀ σ, 0 ≤ β σ) (hβ : ∀ σ, ∑ p, f σ p ^ 2 ≤ β σ ^ 2)
    (hr : ((∑ σ, actM3 σ * Real.exp (ε' * (spanK (fam σ) : ℝ) / 2)) * Real.sqrt (CM3 * E) +
      ∑ σ, β σ) ^ 2 ≤ a ^ 2 * E)
    (posA posB : ∀ σ, Name → Option (I σ))
    (hinjA : ∀ σ i i' p, posA σ i = some p → posA σ i' = some p → i = i')
    (hinjB : ∀ σ i i' p, posB σ i = some p → posB σ i' = some p → i = i')
    (K3 : ∀ σ, I σ → I σ → ℝ) (hK30 : ∀ σ p q, 0 ≤ K3 σ p q)
    (henc3 : ∀ σ i j, ∑ c ∈ univ.filter (fun c => (S.ctype c = .shortTwo ∧ SCGeom.orient S c i j) ∧
      shp c = σ), S.w c ≤ SCGen.embed2 (posA σ) (posB σ) (K3 σ) i j)
    (ρ κ h3 : Shp → ℝ) (hρ0 : ∀ σ, 0 ≤ ρ σ) (hκ0 : ∀ σ, 0 ≤ κ σ) (hh30 : ∀ σ, 0 ≤ h3 σ)
    (hrow : ∀ σ p, ∑ q, K3 σ p q ≤ ρ σ) (hcol : ∀ σ q, ∑ p, K3 σ p q ≤ κ σ)
    (hhs : ∀ σ, ∑ p, ∑ q, K3 σ p q ^ 2 ≤ h3 σ ^ 2)
    (hcntop : ∑ σ, 2 * Real.sqrt (κ σ * ρ σ) ≤ a)
    (hcnths : (∑ σ, 2 * h3 σ) ^ 2 ≤ a ^ 2 * E)
    (F : Finset Name) :
    S.tieData.total F ≤ tieCstar ^ F.card * Real.exp (4 * a * E + 4 * b60) := by
  have hE0 : 0 ≤ E := by linarith
  have hH58 : S.mass1 .rootHit ≤ b58 :=
    (h58_root_hit S shp kσ hrows fam spanK Wfam hW0 Ch c₀ hc₀ inc Sup L1₀ act58
      hinc0 hSup0 hL10 hact58 hSup ε' Z CM3 E hZ hCM3 hE0 hL1 hM3 henc58).trans hcnt58
  have hH60 : S.mass1 .fixedRecv ≤ b60 :=
    (h60_fixed_recv.1 S Ext extOf shp kσ Mσ hk1 hExt (fun c _ => hrows c) N60 q60 ε60 κ60
      hN60 hq60 hNq60 hε60 hεκ60 hcard60 hbd60).trans hcnt60
  have hH95 : S.mass1 .longCyc ≤ b95 :=
    (SCGeom.mass1_le_shapes S shp kσ hrows .longCyc X95 henc95).trans hcnt95
  have hH101 : S.mass1 .shortOff ≤ b101 :=
    (SCGeom.mass1_le_shapes S shp kσ hrows .shortOff X101 henc101).trans hcnt101
  have hM3_sub : ∑ p, ∑ k, Real.exp (-(ε' * (spanK k : ℝ))) * Wfam p k ^ 2 ≤ CM3 * E := by
    linarith
  set r3 := (∑ σ, actM3 σ * Real.exp (ε' * (spanK (fam σ) : ℝ) / 2)) * Real.sqrt (CM3 * E)
  have hr3 : 0 ≤ r3 := mul_nonneg (sum_nonneg fun σ _ => mul_nonneg (hactM3 σ) (Real.exp_pos _).le)
    (Real.sqrt_nonneg _)
  have hHM3 : ∑ i, S.gT .unhitOrd i ^ 2 ≤ r3 ^ 2 := by
    have h := hm3_unhit_ord S shp fam spanK Wfam posM3 hinjM3 actM3 hactM3 ε' CM3 E hCM3 hE0
      hM3_sub hencM3
    refine h.trans_eq ?_
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hCM3 hE0)]
  set E' := E + b60 / a
  have hE' : 1 ≤ E' := by
    have : 0 ≤ b60 / a := div_nonneg hb60 ha0.le
    linarith
  have hb' : b58 + b60 + b95 + b101 ≤ a * E' := by
    have heq : a * E' = a * E + b60 := by
      dsimp only [E']; field_simp [ha0.ne']
    linarith
  have hr' : (r3 + ∑ σ, β σ) ^ 2 ≤ a ^ 2 * E' := by
    have : a ^ 2 * E ≤ a ^ 2 * E' :=
      mul_le_mul_of_nonneg_left (by have := div_nonneg hb60 ha0.le; linarith) (sq_nonneg _)
    exact hr.trans this
  have hcnths' : (∑ σ, 2 * h3 σ) ^ 2 ≤ a ^ 2 * E' := by
    have : a ^ 2 * E ≤ a ^ 2 * E' :=
      mul_le_mul_of_nonneg_left (by have := div_nonneg hb60 ha0.le; linarith) (sq_nonneg _)
    exact hcnths.trans this
  have hm1 : S.tieData.M1Hyp a E' :=
    SCGeom.m1Hyp_geom S hconv hcopy hreq a E' b58 b60 b95 b101 r3 ha0 ha hE' hH58 hH60 hr3 hHM3
      shp kσ hrows X95 X101 henc95 henc101 hcnt95 hcnt101 hb' I pos hinj f henc2 β hβ0 hβ hr'
      posA posB hinjA hinjB K3 hK30 henc3 ρ κ h3 hρ0 hκ0 hh30 hrow hcol hhs hcntop hcnths'
  have hm2 := S.tieData.m2 a E' hm1 F
  have hexp : 4 * a * E' = 4 * a * E + 4 * b60 := by
    dsimp only [E']; field_simp [ha0.ne']
  rwa [hexp] at hm2

open Classical in
/-- Consuming frozen upstream `SCStops.Sys.U7M3Concl` (from `SCStops.u7m3`) directly into `(M2)` (`stops.md:91–96`, `ties.md:50–60`). -/
theorem ties_m2_of_stops
    {Ω ι Λ Y Ex P K Name Row Word SetId Comp Shp Child EIdx : Type}
    [Fintype Ω] [Fintype ι] [Fintype Λ] [Fintype Ex] [Nonempty Ex]
    [Fintype P] [Fintype K] [DecidableEq P] [DecidableEq K]
    [Fintype Name] [DecidableEq Name] [DecidableEq Row] [Fintype Comp] [DecidableEq Comp]
    [Fintype Shp] [DecidableEq Shp] [DecidableEq Child] [DecidableEq EIdx]
    (X : SCStops.Sys Ω ι Λ Y Ex P K) (d CB M Nst : ℕ)
    (β κ κ₁ κU δ' ε' κ'' Kw Cb δW : ℝ) (hKw : 0 ≤ Kw) (hCb : 0 ≤ Cb)
    (μ : Ω → ℝ) (Z Yb cU CU CM3 CU7 : ℝ) (hZ1 : 1 ≤ Z) (hYb : 0 ≤ Yb) (hCM3 : 0 ≤ CM3)
    (hstops : X.U7M3Concl d CB M Nst β κ κ₁ κU δ' ε' κ'' Kw Cb δW μ Z Yb cU CU CM3 CU7)
    (σ₀ : Ω)
    (S : CompSys Name Row Word SetId Comp)
    (hconv : S.A.Conv) (hcopy : S.A.CopyEdge) (hreq : ∀ c, S.ctype c ≠ .optional)
    (a b58 b60 b95 b101 : ℝ) (ha0 : 0 < a) (ha : a ≤ 1 / 2) (hb60 : 0 ≤ b60)
    (shp : Comp → Shp) (kσ : Shp → ℕ) (hrows : ∀ c, (S.rows c).card ≤ kσ (shp c))
    (fam : Shp → K)
    (Ch : Shp → Finset Child) (c₀ : Shp → Child) (hc₀ : ∀ σ, c₀ σ ∈ Ch σ)
    (inc : Shp → Child → P → ℝ) (Sup : Shp → Child → ℝ) (L1₀ act58 : Shp → ℝ)
    (hinc0 : ∀ σ, ∀ c ∈ Ch σ, ∀ p, 0 ≤ inc σ c p)
    (hSup0 : ∀ σ, ∀ c ∈ Ch σ, 0 ≤ Sup σ c)
    (hL10 : ∀ σ, 0 ≤ L1₀ σ) (hact58 : ∀ σ, 0 ≤ act58 σ)
    (hSup : ∀ σ, ∀ c ∈ Ch σ, ∀ p, inc σ c p ≤ Sup σ c)
    (hL1 : ∀ σ, ∑ p, inc σ (c₀ σ) p ≤ L1₀ σ * Z)
    (henc58 : ∀ σ, ∑ c ∈ univ.filter (fun c => S.ctype c = .rootHit ∧ shp c = σ), S.w c ≤
      act58 σ * ∑ p, X.Wfam d Kw Cb δW p (fam σ) σ₀ * (∏ c ∈ Ch σ, inc σ c p))
    (hcnt58 : (∑ σ, tieCstar ^ kσ σ * act58 σ * Real.exp (ε' * (X.spanK (fam σ) : ℝ) / 2) *
      (∏ c ∈ (Ch σ).erase (c₀ σ), Sup σ c) * Real.sqrt (Sup σ (c₀ σ) * L1₀ σ)) *
      (CM3 * X.EU d CB M Nst β κ κ₁ κU δ' ε' κ'' Z Yb σ₀) ≤ b58)
    (posM3 : Shp → Name → Option P)
    (hinjM3 : ∀ σ i i' p, posM3 σ i = some p → posM3 σ i' = some p → i = i')
    (actM3 : Shp → ℝ) (hactM3 : ∀ σ, 0 ≤ actM3 σ)
    (hencM3 : ∀ σ i, ∑ c ∈ univ.filter (fun c => (S.ctype c = .unhitOrd ∧ i ∈ S.names c) ∧ shp c = σ),
      S.w c ≤ actM3 σ * SCGen.embed (posM3 σ) (fun p => X.Wfam d Kw Cb δW p (fam σ) σ₀) i)
    (Ext : Finset EIdx) (extOf : Comp → Option EIdx) (Mσ : Shp → ℕ)
    (hk1 : ∀ σ, 1 ≤ kσ σ)
    (hExt : ∀ c, S.ctype c = .fixedRecv → ∃ x ∈ Ext, extOf c = some x)
    (N60 q60 ε60 κ60 : ℝ) (hN60 : 0 ≤ N60) (hq60 : 0 ≤ q60) (hNq60 : N60 * q60 ≤ 1 / 2)
    (hε60 : 0 ≤ ε60) (hεκ60 : ε60 < κ60)
    (hcard60 : ∀ a b : ℕ, ((univ.filter (fun σ : Shp => kσ σ = a ∧ Mσ σ = b)).card : ℝ) ≤
      N60 ^ a * Real.exp (ε60 * b))
    (hbd60 : ∀ x ∈ Ext, ∀ σ : Shp,
      ∑ c ∈ univ.filter (fun c => S.ctype c = .fixedRecv ∧ extOf c = some x ∧ shp c = σ),
        S.w c * tieCstar ^ kσ σ ≤ q60 ^ kσ σ * Real.exp (-(κ60 * (Mσ σ : ℝ))))
    (hcnt60 : (2 * (N60 * q60) * (1 - Real.exp (-(κ60 - ε60)))⁻¹) * (Ext.card : ℝ) ≤ b60)
    (X95 X101 : Shp → ℝ)
    (henc95 : ∀ σ, ∑ c ∈ univ.filter (fun c => S.ctype c = .longCyc ∧ shp c = σ), S.w c ≤ X95 σ)
    (henc101 : ∀ σ, ∑ c ∈ univ.filter (fun c => S.ctype c = .shortOff ∧ shp c = σ), S.w c ≤ X101 σ)
    (hcnt95 : ∑ σ, tieCstar ^ kσ σ * X95 σ ≤ b95)
    (hcnt101 : ∑ σ, tieCstar ^ kσ σ * X101 σ ≤ b101)
    (hb : b58 + b95 + b101 ≤ a * X.EU d CB M Nst β κ κ₁ κU δ' ε' κ'' Z Yb σ₀)
    (I : Shp → Type) [∀ σ, Fintype (I σ)] (pos : ∀ σ, Name → Option (I σ))
    (hinj : ∀ σ i i' p, pos σ i = some p → pos σ i' = some p → i = i')
    (f : ∀ σ, I σ → ℝ)
    (henc2 : ∀ σ i, ∑ c ∈ univ.filter (fun c => (S.ctype c = .shortOne ∧ i ∈ S.names c) ∧
      shp c = σ), S.w c ≤ SCGen.embed (pos σ) (f σ) i)
    (β2 : Shp → ℝ) (hβ0 : ∀ σ, 0 ≤ β2 σ) (hβ : ∀ σ, ∑ p, f σ p ^ 2 ≤ β2 σ ^ 2)
    (hr : ((∑ σ, actM3 σ * Real.exp (ε' * (X.spanK (fam σ) : ℝ) / 2)) *
      Real.sqrt (CM3 * X.EU d CB M Nst β κ κ₁ κU δ' ε' κ'' Z Yb σ₀) +
      ∑ σ, β2 σ) ^ 2 ≤ a ^ 2 * X.EU d CB M Nst β κ κ₁ κU δ' ε' κ'' Z Yb σ₀)
    (posA posB : ∀ σ, Name → Option (I σ))
    (hinjA : ∀ σ i i' p, posA σ i = some p → posA σ i' = some p → i = i')
    (hinjB : ∀ σ i i' p, posB σ i = some p → posB σ i' = some p → i = i')
    (K3 : ∀ σ, I σ → I σ → ℝ) (hK30 : ∀ σ p q, 0 ≤ K3 σ p q)
    (henc3 : ∀ σ i j, ∑ c ∈ univ.filter (fun c => (S.ctype c = .shortTwo ∧ SCGeom.orient S c i j) ∧
      shp c = σ), S.w c ≤ SCGen.embed2 (posA σ) (posB σ) (K3 σ) i j)
    (ρ κ3 h3 : Shp → ℝ) (hρ0 : ∀ σ, 0 ≤ ρ σ) (hκ0 : ∀ σ, 0 ≤ κ3 σ) (hh30 : ∀ σ, 0 ≤ h3 σ)
    (hrow : ∀ σ p, ∑ q, K3 σ p q ≤ ρ σ) (hcol : ∀ σ q, ∑ p, K3 σ p q ≤ κ3 σ)
    (hhs : ∀ σ, ∑ p, ∑ q, K3 σ p q ^ 2 ≤ h3 σ ^ 2)
    (hcntop : ∑ σ, 2 * Real.sqrt (κ3 σ * ρ σ) ≤ a)
    (hcnths : (∑ σ, 2 * h3 σ) ^ 2 ≤ a ^ 2 * X.EU d CB M Nst β κ κ₁ κU δ' ε' κ'' Z Yb σ₀)
    (F : Finset Name) :
    S.tieData.total F ≤
      tieCstar ^ F.card * Real.exp (4 * a * X.EU d CB M Nst β κ κ₁ κU δ' ε' κ'' Z Yb σ₀ + 4 * b60) :=
  ties_m2_budget_shift S hconv hcopy hreq a (X.EU d CB M Nst β κ κ₁ κU δ' ε' κ'' Z Yb σ₀)
    b58 b60 b95 b101 ha0 ha (hZ1.trans (stops_EU_ge_Z X d CB M Nst β κ κ₁ κU δ' ε' κ'' Z Yb hYb σ₀))
    hb60 shp kσ hrows fam X.spanK (fun p k => X.Wfam d Kw Cb δW p k σ₀)
    (fun p k => stops_Wfam_nonneg X d hKw hCb δW p k σ₀) ε' Z CM3 (by linarith) hCM3
    (hstops.2.1 σ₀) Ch c₀ hc₀ inc Sup L1₀ act58 hinc0 hSup0 hL10 hact58 hSup hL1 henc58 hcnt58
    posM3 hinjM3 actM3 hactM3 hencM3 Ext extOf Mσ hk1 hExt N60 q60 ε60 κ60 hN60 hq60 hNq60 hε60
    hεκ60 hcard60 hbd60 hcnt60 X95 X101 henc95 henc101 hcnt95 hcnt101 hb I pos hinj f henc2 β2
    hβ0 hβ hr posA posB hinjA hinjB K3 hK30 henc3 ρ κ3 h3 hρ0 hκ0 hh30 hrow hcol hhs hcntop
    hcnths F

/-! ## §5. Two-copy factorization (`ties.md:7,73`, `combination.md:103`) -/

/-- Two-copy block-diagonality and admissibility splitting (`ties.md:7,73`, `combination.md:103`). -/
theorem two_copy_adm : TwoCopyAdmStmt := N.two_copy_adm_iff

/-- Two-copy positive-sum factorization `total ∅ = ∑ L, Xf L * Xt L` (`ties.md:73`, `combination.md:103`). -/
theorem two_copy_total : TwoCopyTotalStmt := N.two_copy_total_eq N.two_copy_adm_iff

/-- Two-copy `(M2)` bound on classified components (`ties.md:73`, `combination.md:103`). -/
theorem compSys_two_copy_m2 {Name Row Word SetId Comp : Type}
    [Fintype Name] [DecidableEq Name] [DecidableEq Row] [Fintype Comp] [DecidableEq Comp]
    (S : CompSys Name Row Word SetId Comp)
    (hconv : S.A.Conv) (hcopy : S.A.CopyEdge) (hreq : ∀ c, S.ctype c ≠ .optional)
    (a E b58 b60 b95 b101 r3 r7 : ℝ) (ha0 : 0 < a) (ha : a ≤ 1 / 2) (hE : 1 ≤ E)
    (H58 : S.mass1 .rootHit ≤ b58) (H60 : S.mass1 .fixedRecv ≤ b60)
    (H95 : S.mass1 .longCyc ≤ b95) (H101 : S.mass1 .shortOff ≤ b101)
    (hb : b58 + b60 + b95 + b101 ≤ a * E)
    (hr3 : 0 ≤ r3) (hr7 : 0 ≤ r7)
    (HM3 : ∑ i, S.gT .unhitOrd i ^ 2 ≤ r3 ^ 2) (HG11g : ∑ i, S.gT .shortOne i ^ 2 ≤ r7 ^ 2)
    (hr : (r3 + r7) ^ 2 ≤ a ^ 2 * E)
    (HG11op : ∀ x y : Name → ℝ, ∑ i, ∑ j, x i * S.KT i j * y j ≤
      a * Real.sqrt (∑ i, x i ^ 2) * Real.sqrt (∑ j, y j ^ 2))
    (HG11hs : ∑ i, ∑ j, S.KT i j ^ 2 ≤ a ^ 2 * E) :
    ∑ L : Finset Name, Xf S.tieData (compCcp S) S.N.isP L * Xt S.tieData (compCcp S) S.N.isP L ≤
      Real.exp (4 * a * E) := by
  rw [← two_copy_total S.tieData S.N.nCopy (compCcp S) S.N.isP (compSys_copyLocal S hcopy)
    (compSys_jCopy S)]
  have := S.m2_classified hconv hcopy hreq a E b58 b60 b95 b101 r3 r7 ha0 ha hE H58 H60 H95 H101
    hb hr3 hr7 HM3 HG11g hr HG11op HG11hs ∅
  rwa [Finset.card_empty, pow_zero, one_mul] at this

/-! ## §6. `M4-COUNT` and Priority Square + Two-Copy `(M2)` (`ties.md:63–74`, `SC-B25` P-4′) -/

/-- `M4-COUNT`: per-block inverse-weight sum `≤ 2` (`ties.md:67–69`, `SCCubeDefsTies` consumer obligation). -/
theorem m4_count : M4CountStmt := N.m4_block_weight_sum N.consec_part_card

/-- `(M4)` for marked-word lists instantiated from frozen `SC-WORDS` (`ties.md:67–69`). -/
theorem m4_of_w3 (d g c₁ : ℕ) (hw3 : IfW3CountForall d g c₁) : M4OfW3Stmt d g c₁ := by
  intro hd hg ε Cm hε0 hε1 hCm
  obtain ⟨K, hK1, hcnt⟩ := hw3 hd hg
  have hε5_pos : 0 < ε ^ 5 := pow_pos hε0 5
  have hε5_le : ε ^ 5 ≤ 1 := pow_le_one₀ hε0.le hε1
  have hCε : 1 ≤ K / ε ^ 5 := by rw [le_div_iff₀ hε5_pos]; linarith
  refine ⟨m4WeightBase ε (K / ε ^ 5) Cm, m4WeightBase_ge_one ε (K / ε ^ 5) Cm, ?_⟩
  intro Tm Lst WordInst _ _ _ _ _ Ω _ μ hμ0 hμ1 M hMdeg hMmem f hcent hbd c
  have hDpos : 0 < m4WeightBase ε (K / ε ^ 5) Cm := lt_of_lt_of_le zero_lt_one (m4WeightBase_ge_one _ _ _)
  have hB := m4_count ε (K / ε ^ 5) Cm hε0 hCε hCm M
    (fun L w hw => by
      obtain ⟨-, h1, h2⟩ := hMmem L w hw
      obtain ⟨hd1, -⟩ := hMdeg (M.wDesc w)
      exact ⟨hd1 ▸ h1, hd1 ▸ h2⟩)
    (fun k l F hF => by
      have hsub : (↑F : Set (SC.Phi.WWord d)) ⊆ SC.Words.descSet (d := d) g c₁ k l := by
        intro D hD
        obtain ⟨⟨L, w, hw, rfl⟩, hdk, hdl⟩ := hF D hD
        obtain ⟨hdesc, -, -⟩ := hMmem L w hw
        obtain ⟨hd1, hd2⟩ := hMdeg (M.wDesc w)
        rw [← hdk, ← hdl, hd1, hd2]
        exact hdesc
      have hfin := (hcnt ε hε0 hε1 k l).1.1
      have hbd' := (hcnt ε hε0 hε1 k l).1.2
      have hle : F.card ≤ (SC.Words.descSet (d := d) g c₁ k l).ncard := by
        rw [← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard hsub hfin
      exact (Nat.cast_le.mpr hle).trans hbd')
  exact SCCube.m4_two μ hμ0 hμ1 M.T f hcent hbd c
    (fun L => m4Weight (m4WeightBase ε (K / ε ^ 5) Cm) ε (M.totDeg L) (M.totLen L))
    (fun L => m4Weight_pos hDpos ε (M.totDeg L) (M.totLen L))
    hB

/-- Priority square + `(M4)` + two-copy factorization + `(M2)` (`ties.md:69–74`, `SC-B25` P-4′). -/
theorem priority_square_m2 (d g c₁ : ℕ) (hw3 : IfW3CountForall d g c₁) :
    PrioritySquareM2Stmt d g c₁ := by
  intro hd hg ε Cm hε0 hε1 hCm
  obtain ⟨Dε, hDε1, hm4⟩ := m4_of_w3 d g c₁ hw3 hd hg ε Cm hε0 hε1 hCm
  refine ⟨Dε, hDε1, ?_⟩
  intro Tm Lst WordInst Name Comp _ _ _ _ _ _ _ _ _ Ω _ μ hμ0 hμ1 M hMdeg hMmem f hcent hbd
    c D cp ccp isP hloc hJ pnames hinj Mext a E b60 hMext ha0 ha hE hb60 hXf hXt
    hC1 hG hOp hHS hKJ
  have h1 := hm4 μ hμ0 hμ1 M hMdeg hMmem f hcent hbd c
  have hDpos : 0 < Dε := lt_of_lt_of_le zero_lt_one hDε1
  have h2 : ∑ L, m4Weight Dε ε (M.totDeg L) (M.totLen L) * ‖c L‖ ^ 2 ≤
      Mext ^ 2 * ∑ L, Xf D ccp isP (pnames L) * Xt D ccp isP (pnames L) := by
    rw [mul_sum]
    refine sum_le_sum fun L _ => ?_
    have hw_nn : 0 ≤ m4Weight Dε ε (M.totDeg L) (M.totLen L) := (m4Weight_pos hDpos ε _ _).le
    have hlhs : m4Weight Dε ε (M.totDeg L) (M.totLen L) * ‖c L‖ ^ 2 =
        (Real.sqrt (m4Weight Dε ε (M.totDeg L) (M.totLen L)) * ‖c L‖) *
        (Real.sqrt (m4Weight Dε ε (M.totDeg L) (M.totLen L)) * ‖c L‖) := by
      have hsq : Real.sqrt (m4Weight Dε ε (M.totDeg L) (M.totLen L)) *
          Real.sqrt (m4Weight Dε ε (M.totDeg L) (M.totLen L)) =
          m4Weight Dε ε (M.totDeg L) (M.totLen L) := Real.mul_self_sqrt hw_nn
      calc m4Weight Dε ε (M.totDeg L) (M.totLen L) * ‖c L‖ ^ 2
          = (Real.sqrt (m4Weight Dε ε (M.totDeg L) (M.totLen L)) *
              Real.sqrt (m4Weight Dε ε (M.totDeg L) (M.totLen L))) * (‖c L‖ * ‖c L‖) := by
            rw [hsq, sq]
        _ = _ := by ring
    rw [hlhs]
    have hnn1 : 0 ≤ Real.sqrt (m4Weight Dε ε (M.totDeg L) (M.totLen L)) * ‖c L‖ :=
      mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    have hnn2 : 0 ≤ Mext * Xt D ccp isP (pnames L) := mul_nonneg hMext (Xt_nonneg D ccp isP _)
    calc (Real.sqrt (m4Weight Dε ε (M.totDeg L) (M.totLen L)) * ‖c L‖) *
            (Real.sqrt (m4Weight Dε ε (M.totDeg L) (M.totLen L)) * ‖c L‖)
        ≤ (Mext * Xf D ccp isP (pnames L)) * (Mext * Xt D ccp isP (pnames L)) :=
          mul_le_mul (hXf L) (hXt L) hnn1 (mul_nonneg hMext (Xf_nonneg D ccp isP _))
      _ = Mext ^ 2 * (Xf D ccp isP (pnames L) * Xt D ccp isP (pnames L)) := by ring
  have h3 : ∑ L : Lst, Xf D ccp isP (pnames L) * Xt D ccp isP (pnames L) ≤
      ∑ L' : Finset Name, Xf D ccp isP L' * Xt D ccp isP L' := by
    have hmap : ∑ L : Lst, Xf D ccp isP (pnames L) * Xt D ccp isP (pnames L) =
        ∑ L' ∈ univ.image pnames, Xf D ccp isP L' * Xt D ccp isP L' := by
      rw [Finset.sum_image (fun x _ y _ h => hinj h)]
    rw [hmap]
    exact Finset.sum_le_univ_sum_of_nonneg fun L' =>
      mul_nonneg (Xf_nonneg D ccp isP L') (Xt_nonneg D ccp isP L')
  have h4 : ∑ L' : Finset Name, Xf D ccp isP L' * Xt D ccp isP L' = D.total ∅ :=
    (two_copy_total D cp ccp isP hloc hJ).symm
  have h5 : D.total ∅ ≤ Real.exp (4 * a * E + 4 * b60) := by
    have h := h60_fixed_recv.2 D a E b60 ha0 ha hE hb60 hC1 hG hOp hHS hKJ ∅
    simpa only [Finset.card_empty, pow_zero, one_mul] using h
  calc prodAvgR μ (fun ω => ‖∑ L, c L * chi (M.T L) (f L) ω‖ ^ 2)
      ≤ 2 * ∑ L, m4Weight Dε ε (M.totDeg L) (M.totLen L) * ‖c L‖ ^ 2 := h1
    _ ≤ 2 * (Mext ^ 2 * ∑ L, Xf D ccp isP (pnames L) * Xt D ccp isP (pnames L)) :=
        mul_le_mul_of_nonneg_left h2 (by norm_num)
    _ ≤ 2 * (Mext ^ 2 * D.total ∅) := by
        rw [← h4]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (sq_nonneg _)) (by norm_num)
    _ ≤ 2 * (Mext ^ 2 * Real.exp (4 * a * E + 4 * b60)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 (sq_nonneg _)) (by norm_num)
    _ = 2 * Mext ^ 2 * Real.exp (4 * a * E + 4 * b60) := by ring

/-! ## §7. Non-vacuity witness (`ties.md:7–58`, `GAPS` P16) -/

/-- Non-vacuity witness for `SC-TIES` on `WeakComp A` (`ties.md:7–58`, `GAPS` P16). -/
theorem ties_nonvac : TiesNonVacStmt := N.ties_nonvac_witness shape_theorem

end CritFPTAS.SCTies
