import CritFPTAS.SCChainDefs
import CritFPTAS.SCArmsAssembly
import CritFPTAS.SCArmsN_a5_agree
import CritFPTAS.SCGenAPI
import CritFPTAS.SCAngSSM
import CriticalCounting.Walks.HardCore.CheckAux

/-!
# SC-CHAIN node `mu_small` (`proof/chain.md:22`)

`mu_small_proof (H_own : OwnerPropsStmt d) : MuSmallStmt d`, the frozen statement of
`SCChainNodes.lean:44` verbatim.

**Proof.** Let `i ∈ Y = retainRoots P w par m`, `H = exH`, `X = exX`, `act = extAct d X u`,
`J = jSet H act D ω`.
1. *Score formula* (`mu_gradLog_eq`, the i7 computation): `∂_i log F_ω(u) = α + κ p_i` with
   `p_i = hcOcc H act J i` and `α + κ p₀ = 0` at `u_i = p₀`, so `‖μ_i‖ = |κ| |p_i − p₀|`.
2. *Geometry* (`mu_forest_edge`): by `ChordFar {i} (m+2)` every `H`-edge at a vertex within
   `H`-distance `m` of `i` is a forest edge of the BFS forest `par`; hence (with `FullFwdTree m i`,
   `X = N(P) ∖ P` and the unique path neighbour of `i` from `OwnerPropsStmt`) such vertices `v ≠ i`
   have `d` forest children, `i` has `d` children, and vertices of positive depth within
   distance `m` lie in `J` with activity `λ_c`.
3. *Full ordered-deletion tree* (`mu_full`): down to depth `m` every node of the ordered-deletion
   tree of `(J, i)` exists, its vertex has forest depth `|γ|`, and its set keeps every vertex of `J`
   deeper than `|γ|`; so the `d` subtrees are vacancy trees with critical activity through
   depth `m`.
4. *SSM* (`SCAng.critSSMGen_near_vac`): each child vacancy is within `C/√(m+1)` of `q`; the root
   recursion `1/z = 1 + λ_c q ∏ z_k` (`λ_c q^{d+1} = 1/d`, so `1 − p₀ = 1/(1 + λ_c q · q^d)`) gives
   `|p_i − p₀| ≤ λ_c q · d · C/√(m+1)`. The case `m = 0` uses `|p_i − p₀| ≤ 1`.

Reuse searches (grep in `CritFPTAS`, `CriticalCounting`, Mathlib): `SCGen.op_isVacTree`,
`SCGen.opZ_recur`, `SCGen.opState_append`, `SCGen.opState_len_le`, `SCGen.isSlotOrder_canon`,
`SCGen.length_kids`, `SCGen.mem_kids`, `SCGen.vacf_bounds`, `SCAng.critSSMGen_near_vac`,
`SCArms.exH_degree_le`, `SCArms.rootAct_mem`, `SCArms.N.a5_agree_child`,
`SCArms.N.a5_agree_occ_eq`, `CriticalCounting.Walks.HardCore.Check.abs_prod_sub_prod_le`,
`lamc_mul_qd_pow` are reused. The score formula is `private` in `SCInterpN_i7_glue.lean:60`
(`gradLog_Fw_cl_u`) and is restated here (`mu_gradLog_eq`); no lemma on the full forward tree,
on forest edges near a root, or on the deletion sets of `SCGen.kids` was found.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCChain
namespace N

open AH Finset

/-- Membership in `retainRoots` unfolded (`SCChainDefs.lean:91`). -/
lemma mu_mem_retainRoots {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) {t : ℕ} (w : Word d t) (par : V → Option V) (m : ℕ) {i : V} :
    i ∈ retainRoots P w par m ↔
      i ∈ SCInterp.ordRoots P w ∧
      SCSparse.ChordFar (SCForest.exH P (SCGreen.barePath P w))
        (SCForest.exX P (SCGreen.barePath P w)) par {i} (m + 2) ∧
      FullFwdTree P (SCGreen.barePath P w) m i := by
  classical
  simp only [retainRoots, Finset.mem_filter]

/-! ## Score formula -/

/-- `ellC d u b ≠ 0` for real `u ∈ [0, 1)` (as `SCInterpN_i7_glue.lean:38`, private there). -/
lemma mu_ellC_ne_zero {d : ℕ} (hd : 2 ≤ d) {u : ℝ} (h0 : 0 ≤ u) (h1 : u < 1) (b : Bool) :
    SCSparse.ellC d (u : ℂ) b ≠ 0 := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  unfold SCSparse.ellC SCSparse.xSpin
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hpos : (0 : ℝ) < 1 + u * (1 / ((d : ℝ) - 1)) := by positivity
    have hcast : (1 : ℂ) + (u : ℂ) * ((1 / ((d : ℝ) - 1) : ℝ) : ℂ) =
        ((1 + u * (1 / ((d : ℝ) - 1)) : ℝ) : ℂ) := by push_cast; ring
    rw [hcast]
    exact Complex.ofReal_ne_zero.2 hpos.ne'
  · simp only [↓reduceIte]
    have hpos : (0 : ℝ) < 1 - u := by linarith
    have hcast : (1 : ℂ) + (u : ℂ) * ((-1 : ℝ) : ℂ) = ((1 - u : ℝ) : ℂ) := by push_cast; ring
    rw [hcast]
    exact Complex.ofReal_ne_zero.2 hpos.ne'

/-- Affine score `gradLog Fw i (cl u) = α + κ · hcOcc J i` (`SCInterpN_i7_glue.lean:60`). -/
lemma mu_gradLog_eq {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V) {d : ℕ} (hd : 2 ≤ d)
    (u : V → ℝ) (Y' D ω : Finset V)
    (hact : ∀ v, 0 ≤ SCArms.extAct d X u v)
    (hu : ∀ j ∈ Y', 0 ≤ u j ∧ u j < 1) {i : V} (hi : i ∈ Y') :
    SCSparse.gradLog (SCSparse.Fw H X d u Y' D ω) i (SCSparse.cl u) =
      (((1 / (((d : ℝ) - 1) + u i)) +
        (-(1 / (1 - u i)) - 1 / (((d : ℝ) - 1) + u i)) *
          SCClock.hcOcc H (SCArms.extAct d X u)
            (SCArms.jSet H (SCArms.extAct d X u) D ω) i : ℝ) : ℂ) := by
  set act := SCArms.extAct d X u
  set J := SCArms.jSet H act D ω
  set α : ℝ := 1 / (((d : ℝ) - 1) + u i)
  set κ : ℝ := -(1 / (1 - u i)) - 1 / (((d : ℝ) - 1) + u i)
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hi0 : 0 ≤ u i := (hu i hi).1
  have hi1 : u i < 1 := (hu i hi).2
  have hdu : (0 : ℝ) < ((d : ℝ) - 1) + u i := by linarith
  have hZpos : 0 < SCClock.Zw H act J := SCClock.Zw_pos hact J
  have hZne : SCClock.Zw H act J ≠ 0 := hZpos.ne'
  have hZneC : ((SCClock.Zw H act J : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hZne
  have hfNum_u : SCSparse.fNum H X d u Y' D ω (SCSparse.cl u) =
      ((SCClock.Zw H act J : ℝ) : ℂ) := by
    unfold SCSparse.fNum SCSparse.cl SCClock.Zw
    push_cast
    refine Finset.sum_congr rfl fun I _ => ?_
    have hprod : ∏ j ∈ Y', SCSparse.ellC d (u j : ℂ) (decide (j ∈ I)) /
        SCSparse.ellC d (u j : ℂ) (decide (j ∈ I)) = 1 :=
      Finset.prod_eq_one fun j hj =>
        div_self (mu_ellC_ne_zero hd (hu j hj).1 (hu j hj).2 _)
    rw [hprod, mul_one]
  have hfNum_upd : ∀ z : ℂ,
      SCSparse.fNum H X d u Y' D ω (Function.update (SCSparse.cl u) i z) =
        ∑ I ∈ indepSets H J, ((∏ v ∈ I, act v : ℝ) : ℂ) *
          (SCSparse.ellC d z (decide (i ∈ I)) /
            SCSparse.ellC d (u i : ℂ) (decide (i ∈ I))) := by
    intro z
    unfold SCSparse.fNum
    refine Finset.sum_congr rfl fun I _ => ?_
    congr 1
    rw [Finset.prod_eq_single i]
    · simp only [Function.update_self]
    · intro j hj hji
      simp only [Function.update_of_ne hji, SCSparse.cl]
      exact div_self (mu_ellC_ne_zero hd (hu j hj).1 (hu j hj).2 _)
    · intro hni
      exact absurd hi hni
  have hdiff : ∀ I : Finset V,
      (SCSparse.ellC d 1 (decide (i ∈ I)) - SCSparse.ellC d 0 (decide (i ∈ I))) /
          SCSparse.ellC d (u i : ℂ) (decide (i ∈ I)) =
        ((α + κ * SCClock.occ i I : ℝ) : ℂ) := by
    intro I
    unfold SCSparse.ellC SCSparse.xSpin SCClock.occ
    by_cases hiI : i ∈ I
    · simp only [hiI, decide_true, ↓reduceIte]
      have hnum : (1 : ℂ) + 1 * ((-1 : ℝ) : ℂ) - (1 + 0 * ((-1 : ℝ) : ℂ)) = ((-1 : ℝ) : ℂ) := by
        push_cast; ring
      have hden : (1 : ℂ) + (u i : ℂ) * ((-1 : ℝ) : ℂ) = ((1 - u i : ℝ) : ℂ) := by
        push_cast; ring
      rw [hnum, hden, ← Complex.ofReal_div]
      congr 1
      dsimp only [α, κ]
      ring
    · simp only [hiI, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hnum : (1 : ℂ) + 1 * ((1 / ((d : ℝ) - 1) : ℝ) : ℂ) -
          (1 + 0 * ((1 / ((d : ℝ) - 1) : ℝ) : ℂ)) = ((1 / ((d : ℝ) - 1) : ℝ) : ℂ) := by
        push_cast; ring
      have hden : (1 : ℂ) + (u i : ℂ) * ((1 / ((d : ℝ) - 1) : ℝ) : ℂ) =
          ((1 + u i * (1 / ((d : ℝ) - 1)) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hnum, hden, ← Complex.ofReal_div]
      congr 1
      dsimp only [α, κ]
      have hne1 : (d : ℝ) - 1 ≠ 0 := hd1.ne'
      have hne2 : ((d : ℝ) - 1) + u i ≠ 0 := hdu.ne'
      field_simp
      ring
  have hFw_u : SCSparse.Fw H X d u Y' D ω (SCSparse.cl u) = 1 := by
    unfold SCSparse.Fw
    rw [hfNum_u, div_self hZneC]
  have hdPart_eq : SCSparse.dPart (SCSparse.Fw H X d u Y' D ω) i (SCSparse.cl u) =
      ((∑ I ∈ indepSets H J, (∏ v ∈ I, act v) * (α + κ * SCClock.occ i I) : ℝ) : ℂ) /
        ((SCClock.Zw H act J : ℝ) : ℂ) := by
    unfold SCSparse.dPart SCSparse.Fw
    rw [hfNum_u, hfNum_upd 1, hfNum_upd 0, ← sub_div]
    congr 1
    rw [← Finset.sum_sub_distrib, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    calc ((∏ v ∈ I, act v : ℝ) : ℂ) *
            (SCSparse.ellC d 1 (decide (i ∈ I)) / SCSparse.ellC d (u i : ℂ) (decide (i ∈ I))) -
          ((∏ v ∈ I, act v : ℝ) : ℂ) *
            (SCSparse.ellC d 0 (decide (i ∈ I)) / SCSparse.ellC d (u i : ℂ) (decide (i ∈ I)))
        = ((∏ v ∈ I, act v : ℝ) : ℂ) *
            ((SCSparse.ellC d 1 (decide (i ∈ I)) - SCSparse.ellC d 0 (decide (i ∈ I))) /
              SCSparse.ellC d (u i : ℂ) (decide (i ∈ I))) := by ring
      _ = ((∏ v ∈ I, act v : ℝ) : ℂ) * ((α + κ * SCClock.occ i I : ℝ) : ℂ) := by rw [hdiff I]
      _ = (((∏ v ∈ I, act v) * (α + κ * SCClock.occ i I) : ℝ) : ℂ) := by rw [Complex.ofReal_mul]
  unfold SCSparse.gradLog
  rw [hFw_u, div_one, hdPart_eq, ← Complex.ofReal_div]
  congr 1
  have hsum : ∑ I ∈ indepSets H J, (∏ v ∈ I, act v) * (α + κ * SCClock.occ i I) =
      α * SCClock.Zw H act J +
        κ * ∑ I ∈ indepSets H J, (∏ v ∈ I, act v) * SCClock.occ i I := by
    unfold SCClock.Zw
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun I _ => by ring
  rw [hsum, add_div, mul_div_cancel_right₀ _ hZne, mul_div_assoc]
  rfl

/-- At `u_i = p₀`: `α + κ p₀ = 0` (`SCInterpN_i7_glue.lean:60`). -/
lemma mu_alpha_kappa {d : ℕ} (hd : 2 ≤ d) :
    1 / (((d : ℝ) - 1) + p0 d) + (-(1 / (1 - p0 d)) - 1 / (((d : ℝ) - 1) + p0 d)) * p0 d = 0 := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (d : ℝ) + 1 ≠ 0 := by linarith
  have h2 : (d : ℝ) ≠ 0 := by linarith
  have e1 : ((d : ℝ) - 1) + p0 d = (d : ℝ) ^ 2 / ((d : ℝ) + 1) := by
    unfold p0; field_simp; ring
  have e2 : 1 - p0 d = (d : ℝ) / ((d : ℝ) + 1) := by
    unfold p0; field_simp; ring
  rw [e1, e2]
  unfold p0
  field_simp
  ring

/-- `rootAct(p₀) = λ_c q` (`SCArmsDefs.lean:87`). -/
lemma mu_rootAct_p0 {d : ℕ} (hd : 2 ≤ d) : SCArms.rootAct d (p0 d) = lamc d * qd d := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (d : ℝ) + 1 ≠ 0 := by linarith
  have h2 : (d : ℝ) ≠ 0 := by linarith
  have h3 : (d : ℝ) - 1 ≠ 0 := by linarith
  have e1 : 1 - p0 d = (d : ℝ) / ((d : ℝ) + 1) := by
    unfold p0; field_simp; ring
  have e2 : 1 + p0 d / ((d : ℝ) - 1) = (d : ℝ) ^ 2 / (((d : ℝ) + 1) * ((d : ℝ) - 1)) := by
    unfold p0; field_simp; ring
  unfold SCArms.rootAct
  rw [e1, e2]
  unfold qd
  field_simp

/-- `1 − p₀ = 1/(1 + λ_c q · q^d)` (`λ_c q^d = 1/(d−1)`, `lamc_mul_qd_pow`). -/
lemma mu_one_sub_p0 {d : ℕ} (hd : 2 ≤ d) :
    1 - p0 d = 1 / (1 + lamc d * qd d * qd d ^ d) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (d : ℝ) + 1 ≠ 0 := by linarith
  have h2 : (d : ℝ) ≠ 0 := by linarith
  have h3 : (d : ℝ) - 1 ≠ 0 := by linarith
  have e : lamc d * qd d * qd d ^ d = qd d * (lamc d * qd d ^ d) := by ring
  rw [e, lamc_mul_qd_pow hd]
  unfold p0 qd
  field_simp
  ring

/-! ## Geometry near a retained root -/

section geom

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
  {X : Finset V} {par : V → Option V}

/-- Roots have depth zero (`SCForestDefs.lean:131`). -/
lemma mu_depth_of_mem {x : V} (hx : x ∈ X) : SCForest.depth H X x = 0 := by
  unfold SCForest.depth
  exact Nat.sInf_eq_zero.2 (Or.inl ⟨x, hx, SimpleGraph.Walk.nil, rfl⟩)

/-- A parent edge is an edge lowering the depth by one (`SCForestDefs.lean:136`). -/
lemma mu_par_some (hF : SCForest.IsBFSForest H X par) {y v : V} (h : par y = some v) :
    H.Adj y v ∧ SCForest.depth H X v + 1 = SCForest.depth H X y := by
  by_cases hy : SCForest.Rooted H X y ∧ y ∉ X
  · obtain ⟨v', hv', hadj, hdep⟩ := (hF y).1 hy
    rw [h] at hv'
    cases Option.some.inj hv'
    exact ⟨hadj, hdep⟩
  · have hn : par y = none := (hF y).2 (by
      by_cases hr : SCForest.Rooted H X y
      · left
        by_contra hx
        exact hy ⟨hr, hx⟩
      · exact Or.inr hr)
    rw [h] at hn
    cases hn

/-- Under `ChordFar {i} (m + 2)`, edges near `i` are forest edges (`chain.md:5`). -/
lemma mu_forest_edge {i : V} (hi : i ∈ X) {m : ℕ}
    (hCF : ∀ e ∈ SCForest.chords H X par, ∀ x ∈ e, ∀ p : H.Walk i x, m + 2 ≤ p.length)
    {v y : V} (p : H.Walk i v) (hp : p.length ≤ m) (hvy : H.Adj v y) :
    par v = some y ∨ par y = some v := by
  classical
  by_contra hne
  simp only [not_or] at hne
  have hch : s(v, y) ∈ SCForest.chords H X par := by
    unfold SCForest.chords
    rw [mem_filter]
    refine ⟨mem_univ _, (SimpleGraph.mem_edgeSet H).2 hvy, ?_, ?_⟩
    · intro x hx
      rcases Sym2.mem_iff.1 hx with rfl | rfl
      · exact ⟨i, hi, p.reverse.reachable⟩
      · exact ⟨i, hi, (p.concat hvy).reverse.reachable⟩
    · rintro ⟨a, b, he, hab⟩
      rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · subst h1; subst h2; exact hne.1 hab
      · subst h1; subst h2; exact hne.2 hab
  have := hCF _ hch v (Sym2.mem_mk_left v y) p
  omega

/-- Exterior walks starting off the path stay off it (`SCForestDefs.lean:106`). -/
lemma mu_walk_notMem {d : ℕ} (P : DirectedProblem V d) (vs : Finset V) :
    ∀ {a b : V} (_ : (SCForest.extG P vs).Walk a b), a ∉ vs → b ∉ vs
  | _, _, .nil, h => h
  | _, _, .cons h' q, _ =>
    mu_walk_notMem P vs q (show P.GS.Adj _ _ ∧ _ ∉ vs ∧ _ ∉ vs from h').2.2

end geom

/-! ## The full ordered-deletion tree -/

section optree

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
  {X : Finset V} {par : V → Option V}

/-- Vertices deleted before an ordered-deletion child are earlier slots (`SCGenOrdPath.lean:92`). -/
lemma mu_kids_sdiff : ∀ (l : List V) (R : Finset V) {p : Finset V × V},
    p ∈ SCGen.kids R l → R \ p.1 ⊆ l.toFinset
  | [], _, p, hp => by simp [SCGen.kids] at hp
  | u :: l, R, p, hp => by
    simp only [SCGen.kids, List.mem_cons] at hp
    rcases hp with rfl | hp
    · simp
    · intro x hx
      by_cases hxu : x = u
      · simp [hxu]
      · have hx' : x ∈ R.erase u \ p.1 := by
          rw [mem_sdiff] at hx ⊢
          exact ⟨mem_erase.2 ⟨hxu, hx.1⟩, hx.2⟩
        have := mu_kids_sdiff l (R.erase u) hp hx'
        rw [List.mem_toFinset] at this ⊢
        exact List.mem_cons_of_mem u this

/-- One slot step of `opState`. -/
lemma mu_opState_cons (ord : Finset V → V → List V) {d : ℕ} (p : Finset V × V) (k : Fin d)
    (γ : List (Fin d)) :
    SCGen.opState ord p (k :: γ) =
      ((SCGen.kids (p.1.erase p.2) (ord p.1 p.2))[(k : ℕ)]?).bind
        (fun p' => SCGen.opState ord p' γ) := by
  simp only [SCGen.opState]
  cases (SCGen.kids (p.1.erase p.2) (ord p.1 p.2))[(k : ℕ)]? <;> rfl

/-- The ordered-deletion tree of `(J, i)` is full to depth `m` (`chain.md:22`). -/
lemma mu_full {d m : ℕ} {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord)
    (hdeg : ∀ v, H.degree v ≤ d + 1) (hF : SCForest.IsBFSForest H X par)
    {J : Finset V} {i : V} (hi : i ∈ X) (hiJ : i ∈ J) (hroot : (ord J i).length ≤ d)
    (hdi : d ≤ H.degree i)
    (hfe : ∀ v (p : H.Walk i v), p.length ≤ m → ∀ y, H.Adj v y →
      par v = some y ∨ par y = some v)
    (hJ : ∀ v (p : H.Walk i v), p.length ≤ m → 1 ≤ SCForest.depth H X v → v ∈ J)
    (hdv : ∀ v (p : H.Walk i v), p.length ≤ m → v ∉ X → d + 1 ≤ H.degree v) :
    ∀ γ : List (Fin d), γ.length ≤ m → ∃ q : Finset V × V,
      SCGen.opState ord (J, i) γ = some q ∧ q.2 ∈ q.1 ∧ q.1 ⊆ J ∧
      SCForest.depth H X q.2 = γ.length ∧ (∃ p : H.Walk i q.2, p.length ≤ γ.length) ∧
      (∀ x ∈ J, γ.length < SCForest.depth H X x → x ∈ q.1) ∧ (γ = [] → q.2 = i) := by
  intro γ
  induction γ using List.reverseRecOn with
  | nil =>
    intro _
    exact ⟨(J, i), rfl, hiJ, subset_rfl, mu_depth_of_mem hi, ⟨SimpleGraph.Walk.nil, le_rfl⟩,
      fun x hx _ => hx, fun _ => rfl⟩
  | append_singleton γ k ih =>
    intro hlen
    simp only [List.length_append, List.length_singleton] at hlen ⊢
    obtain ⟨⟨T, v⟩, hst, hvT, hTJ, hdep, ⟨p, hp⟩, hdeep, hnil⟩ := ih (by omega)
    dsimp only at hvT hTJ hdep p hp hdeep hnil
    -- the forest children of `v`
    set Ch := (H.neighborFinset v).filter (fun y => par y = some v) with hCh
    have hChsub : Ch ⊆ (ord T v).toFinset := by
      intro y hy
      obtain ⟨hyN, hpy⟩ := mem_filter.1 hy
      have hadj : H.Adj v y := (H.mem_neighborFinset v y).1 hyN
      have hdy := (mu_par_some hF hpy).2
      have hyJ : y ∈ J := hJ y (p.concat hadj) (by rw [SimpleGraph.Walk.length_concat]; omega)
        (by omega)
      rw [List.mem_toFinset, (hord T v).2 y]
      exact ⟨hdeep y hyJ (by omega), hadj.ne.symm, hadj⟩
    have hlenle : (ord T v).length ≤ d :=
      SCGen.opState_len_le hord hdeg J i hroot γ (T, v) hst
    have hChcard : d ≤ Ch.card := by
      have hsub : H.neighborFinset v ⊆ Ch ∪ (par v).toFinset := by
        intro y hy
        have hadj := (H.mem_neighborFinset v y).1 hy
        rcases hfe v p (by omega) y hadj with h | h
        · exact mem_union_right _ (by simp [h])
        · exact mem_union_left _ (mem_filter.2 ⟨hy, h⟩)
      have h1 := card_le_card hsub
      have h2 := card_union_le Ch (par v).toFinset
      rw [SimpleGraph.card_neighborFinset_eq_degree] at h1
      by_cases hγ : γ = []
      · have hvi : v = i := hnil hγ
        subst hvi
        have hpar : par v = none := (hF v).2 (Or.inl hi)
        have he : (par v).toFinset = ∅ := by rw [hpar]; rfl
        rw [he, union_empty] at h1
        omega
      · have hv : v ∉ X := by
          intro hvX
          have h0 := mu_depth_of_mem (H := H) hvX
          have : γ.length ≠ 0 := fun h => hγ (List.eq_nil_of_length_eq_zero h)
          omega
        have h3 := hdv v p (by omega) hv
        have h4 : (par v).toFinset.card ≤ 1 := by
          cases par v <;> simp
        omega
    have hcardTo : (ord T v).toFinset.card = (ord T v).length :=
      List.toFinset_card_of_nodup (hord T v).1
    have hEq : Ch = (ord T v).toFinset := eq_of_subset_of_card_le hChsub (by omega)
    have hk : (k : ℕ) < (SCGen.kids (T.erase v) (ord T v)).length := by
      rw [SCGen.length_kids, ← hcardTo, ← hEq]; omega
    have hmem : (SCGen.kids (T.erase v) (ord T v))[(k : ℕ)] ∈
        SCGen.kids ((T, v).1.erase (T, v).2) (ord (T, v).1 (T, v).2) := List.getElem_mem hk
    obtain ⟨hc, hcsub, hadj⟩ := SCArms.N.a5_agree_child hord hmem
    have hcslot := (SCGen.mem_kids hmem).2
    have hdel := mu_kids_sdiff (ord T v) (T.erase v) hmem
    set q' := (SCGen.kids (T.erase v) (ord T v))[(k : ℕ)] with hq'
    dsimp only at hc hcsub hadj hcslot
    have hcCh : q'.2 ∈ Ch := by rw [hEq, List.mem_toFinset]; exact hcslot
    have hdc : SCForest.depth H X v + 1 = SCForest.depth H X q'.2 :=
      (mu_par_some hF (mem_filter.1 hcCh).2).2
    refine ⟨q', ?_, hc, hcsub.trans ((erase_subset _ _).trans hTJ), by omega,
      ⟨p.concat hadj, by rw [SimpleGraph.Walk.length_concat]; omega⟩, ?_, ?_⟩
    · rw [SCGen.opState_append, hst, Option.bind_some]
      exact List.getElem?_eq_getElem hk
    · intro x hxJ hxd
      have hxT : x ∈ T := hdeep x hxJ (by omega)
      have hxv : x ≠ v := by
        rintro rfl
        omega
      by_contra hxq
      have hx1 : x ∈ (T.erase v) \ q'.1 := mem_sdiff.2 ⟨mem_erase.2 ⟨hxv, hxT⟩, hxq⟩
      have hx2 := hdel hx1
      rw [← hEq] at hx2
      have := (mu_par_some hF (mem_filter.1 hx2).2).2
      omega
    · intro h
      exact absurd h (List.append_ne_nil_of_right_ne_nil γ (List.cons_ne_nil k []))

end optree

/-! ## Occupancy of the root -/

/-- `|p_i − p₀| ≤ C/√(m+1)` for `m ≥ 1` via `SCAng.critSSMGen_near_vac` (`chain.md:22`). -/
lemma mu_occ_near {d : ℕ} (hd : 2 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
      (X : Finset V) (par : V → Option V) (b : V → ℝ) (J : Finset V) (i : V) (m : ℕ),
      1 ≤ m → (∀ v, 0 ≤ b v ∧ b v ≤ lamc d) → b i = lamc d * qd d →
      (∀ v, v ∉ X → b v = lamc d) →
      (∀ v, H.degree v ≤ d + 1) → SCForest.IsBFSForest H X par → i ∈ X → i ∈ J →
      (SCArms.canonOrd H J i).length ≤ d → d ≤ H.degree i →
      (∀ v (p : H.Walk i v), p.length ≤ m → ∀ y, H.Adj v y →
        par v = some y ∨ par y = some v) →
      (∀ v (p : H.Walk i v), p.length ≤ m → 1 ≤ SCForest.depth H X v → v ∈ J) →
      (∀ v (p : H.Walk i v), p.length ≤ m → v ∉ X → d + 1 ≤ H.degree v) →
      |SCClock.hcOcc H b J i - p0 d| ≤ C / Real.sqrt ((m : ℝ) + 1) := by
  obtain ⟨C₀, hC₀, hnear⟩ := SCAng.critSSMGen_near_vac hd
  refine ⟨lamc d * qd d * d * C₀, by
    have := lamc_pos hd; have := qd_pos hd; positivity, ?_⟩
  intro V _ _ H _ X par b J i m hm hb hbi hbX hdeg hF hi hiJ hroot hdi hfe hJ hdv
  have hord : SCGen.IsSlotOrder H (SCArms.canonOrd H) := SCGen.isSlotOrder_canon
  have hb0 : ∀ v, 0 ≤ b v := fun v => (hb v).1
  have hb1 : ∀ v, b v ≤ lamc d := fun v => (hb v).2
  have hfull := mu_full (d := d) (m := m) hord hdeg hF hi hiJ hroot hdi hfe hJ hdv
  have hl := lamc_pos hd
  have hq := qd_pos hd
  have hq1 : qd d ≤ 1 := by
    unfold qd
    have h2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    rw [div_le_one (by linarith)]
    linarith
  -- the root recursion
  have hlen0 : ∀ p, SCGen.opState (SCArms.canonOrd H) (J, i) ([] : List (Fin d)) = some p →
      (SCArms.canonOrd H p.1 p.2).length ≤ d := by
    intro p hp
    simp only [SCGen.opState, Option.some.injEq] at hp
    subst hp
    exact hroot
  have hrec := SCGen.opZ_recur b hb0 hord J hiJ ([] : List (Fin d)) hlen0
  -- the children
  have hchild : ∀ k : Fin d, ∃ q : Finset V × V,
      (SCGen.kids (J.erase i) (SCArms.canonOrd H J i))[(k : ℕ)]? = some q ∧
      |SCGen.opZ H b (SCArms.canonOrd H) J i [k] - qd d| ≤ C₀ / Real.sqrt ((m : ℝ) + 1) := by
    intro k
    obtain ⟨q, hst, hq2, -, -, -, -, -⟩ := hfull [k] (by simpa using hm)
    have hkid : (SCGen.kids (J.erase i) (SCArms.canonOrd H J i))[(k : ℕ)]? = some q := by
      rw [mu_opState_cons] at hst
      cases hkk : (SCGen.kids (J.erase i) (SCArms.canonOrd H J i))[(k : ℕ)]? with
      | none => rw [hkk] at hst; simp at hst
      | some q₀ =>
        rw [hkk] at hst
        simp only [Option.bind_some, SCGen.opState, Option.some.injEq] at hst
        rw [hst]
    refine ⟨q, hkid, ?_⟩
    have hopZ : ∀ γ : List (Fin d), SCGen.opZ H b (SCArms.canonOrd H) J i (k :: γ) =
        SCGen.opZ H b (SCArms.canonOrd H) q.1 q.2 γ := by
      intro γ
      unfold SCGen.opZ
      rw [mu_opState_cons]
      simp only [hkid, Option.bind_some]
    have hopAct : ∀ γ : List (Fin d), SCGen.opAct b (SCArms.canonOrd H) J i (k :: γ) =
        SCGen.opAct b (SCArms.canonOrd H) q.1 q.2 γ := by
      intro γ
      unfold SCGen.opAct
      rw [mu_opState_cons]
      simp only [hkid, Option.bind_some]
    have hlenq : (SCArms.canonOrd H q.1 q.2).length ≤ d :=
      SCGen.opState_len_le hord hdeg J i hroot [k] q hst
    have htree := SCGen.op_isVacTree hd hdeg b hb0 hb1 hord q.1 hq2 hlenq m
    have hact : ∀ γ : List (Fin d), γ.length < m →
        SCGen.opAct b (SCArms.canonOrd H) q.1 q.2 γ = lamc d := by
      intro γ hγ
      rw [← hopAct]
      obtain ⟨q', hst', -, -, hdep', -, -, -⟩ := hfull (k :: γ) (by simp; omega)
      unfold SCGen.opAct
      rw [hst']
      apply hbX
      intro hX
      have h0 := mu_depth_of_mem (H := H) hX
      simp only [List.length_cons] at hdep'
      omega
    have := hnear m _ _ htree hact
    rw [hopZ]
    exact this
  choose qk hqk hzk using hchild
  -- bounds on the vacancies
  have hvb : ∀ (T : Finset V) (x : V), 0 < SCGen.vacf H b T x ∧ SCGen.vacf H b T x ≤ 1 := by
    intro T x
    have := SCGen.vacf_bounds (G := H) hb0 hb1 T x
    exact ⟨lt_of_lt_of_le (by positivity) this.1, this.2⟩
  have hzk01 : ∀ k : Fin d, 0 ≤ SCGen.opZ H b (SCArms.canonOrd H) J i [k] ∧
      SCGen.opZ H b (SCArms.canonOrd H) J i [k] ≤ 1 := by
    intro k
    unfold SCGen.opZ
    cases SCGen.opState (SCArms.canonOrd H) (J, i) [k] with
    | none => exact ⟨zero_le_one, le_rfl⟩
    | some p => exact ⟨(hvb p.1 p.2).1.le, (hvb p.1 p.2).2⟩
  set z := SCGen.vacf H b J i with hz
  set PP := ∏ k : Fin d, SCGen.opZ H b (SCArms.canonOrd H) J i [k] with hPP
  have hrec' : 1 / z = 1 + b i * PP := by
    have e1 : SCGen.opZ H b (SCArms.canonOrd H) J i ([] : List (Fin d)) = z := rfl
    have e2 : SCGen.opAct b (SCArms.canonOrd H) J i ([] : List (Fin d)) = b i := rfl
    rw [e1, e2] at hrec
    simpa using hrec
  have hPP0 : 0 ≤ PP := prod_nonneg fun k _ => (hzk01 k).1
  have hPP1 : PP ≤ 1 := prod_le_one₀ (fun k _ => (hzk01 k).1) fun k _ => (hzk01 k).2
  have hprod : |PP - qd d ^ d| ≤ d * (C₀ / Real.sqrt ((m : ℝ) + 1)) := by
    have hQ : qd d ^ d = ∏ _k : Fin d, qd d := by rw [prod_const, card_univ, Fintype.card_fin]
    rw [hQ]
    refine le_trans (CriticalCounting.Walks.HardCore.Check.abs_prod_sub_prod_le univ _ _
      (fun k _ => abs_le.2 ⟨by linarith [(hzk01 k).1], (hzk01 k).2⟩)
      (fun k _ => abs_le.2 ⟨by linarith, hq1⟩)) ?_
    calc ∑ k : Fin d, |SCGen.opZ H b (SCArms.canonOrd H) J i [k] - qd d|
        ≤ ∑ _k : Fin d, C₀ / Real.sqrt ((m : ℝ) + 1) := sum_le_sum fun k _ => hzk k
      _ = d * (C₀ / Real.sqrt ((m : ℝ) + 1)) := by simp
  -- the occupancy
  have hocc : SCClock.hcOcc H b J i = 1 - z := SCArms.N.a5_agree_occ_eq H hb0 hiJ
  have hz0 : 0 < z := (hvb J i).1
  set A := 1 + b i * PP with hA
  set B := 1 + b i * qd d ^ d with hB
  have hbi0 : 0 ≤ b i := hb0 i
  have hA1 : 1 ≤ A := by have := mul_nonneg hbi0 hPP0; linarith
  have hB1 : 1 ≤ B := by have := mul_nonneg hbi0 (pow_nonneg hq.le d); linarith
  have hzA : z = 1 / A := by
    rw [← hrec']; field_simp
  have hp0B : 1 - p0 d = 1 / B := by
    rw [hB, hbi, mu_one_sub_p0 hd]
  have hdiff : SCClock.hcOcc H b J i - p0 d = b i * (PP - qd d ^ d) / (A * B) := by
    rw [hocc, hzA]
    have : 1 - 1 / A - p0 d = (1 - p0 d) - 1 / A := by ring
    rw [this, hp0B]
    field_simp
    rw [hA, hB]
    ring
  rw [hdiff, abs_div, abs_mul, abs_of_nonneg hbi0, abs_of_pos (by positivity : (0 : ℝ) < A * B)]
  have hAB : 1 ≤ A * B := by nlinarith
  have hsq : 0 < Real.sqrt ((m : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  calc b i * |PP - qd d ^ d| / (A * B) ≤ b i * |PP - qd d ^ d| := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith [mul_nonneg hbi0 (abs_nonneg (PP - qd d ^ d))]
    _ ≤ b i * (d * (C₀ / Real.sqrt ((m : ℝ) + 1))) := mul_le_mul_of_nonneg_left hprod hbi0
    _ = lamc d * qd d * d * C₀ / Real.sqrt ((m : ℝ) + 1) := by rw [hbi]; ring

/-! ## The node -/

variable {d : ℕ} (hd : 2 ≤ d)
include hd

/-- Node 4 (`proof/chain.md:22`): small neutral score on retained roots. -/
theorem mu_small_proof (H_own : OwnerPropsStmt d) : MuSmallStmt d := by
  obtain ⟨C₁, hC₁, hocc⟩ := mu_occ_near hd
  refine ⟨|-(1 / (1 - p0 d)) - 1 / (((d : ℝ) - 1) + p0 d)| * (1 + C₁),
    mul_nonneg (abs_nonneg _) (by linarith), ?_⟩
  intro V _ _ P t w hw
  have hO := H_own V P w hw
  dsimp only at hO ⊢
  obtain ⟨-, -, -, -, -, hown, -⟩ := hO
  intro par L m hF u huY huX ω i hi
  obtain ⟨hiOrd, hCF, hFT⟩ := (mu_mem_retainRoots P w par m).1 hi
  set l := SCGreen.barePath P w with hl
  set H := SCForest.exH P l with hH
  set X := SCForest.exX P l with hX
  set D := SCArms.crowdSet H X par L with hD
  set Y := retainRoots P w par m with hY
  set act := SCArms.extAct d X u with hact
  set J := SCArms.jSet H act D ω with hJdef
  have hp00 := p0_pos d
  have hp01 : p0 d < 1 := p0_lt_one (by omega)
  have hl0 := lamc_pos hd
  have hq0 := qd_pos hd
  -- roots and labels
  have hiX : i ∈ X := (mem_filter.1 hiOrd).1
  have hYX : ∀ j ∈ Y, j ∈ X := fun j hj => (mem_filter.1 ((mu_mem_retainRoots P w par m).1 hj).1).1
  have huX' : ∀ j ∈ X, 0 ≤ u j ∧ u j ≤ 1 := by
    intro j hj
    by_cases hjY : j ∈ Y
    · rw [huY j hjY]; exact ⟨hp00.le, hp01.le⟩
    · exact huX j (mem_sdiff.2 ⟨hj, hjY⟩)
  have hb : ∀ v, 0 ≤ act v ∧ act v ≤ lamc d := by
    intro v
    rw [hact]
    unfold SCArms.extAct
    split_ifs with hv
    · exact SCArms.rootAct_mem hd (huX' v hv).1 (huX' v hv).2
    · exact ⟨hl0.le, le_rfl⟩
  have hbi : act i = lamc d * qd d := by
    rw [hact]
    unfold SCArms.extAct
    rw [if_pos hiX, huY i hi, mu_rootAct_p0 hd]
  have hbX : ∀ v, v ∉ X → act v = lamc d := by
    intro v hv
    rw [hact]
    unfold SCArms.extAct
    rw [if_neg hv]
  have hdeg : ∀ v, H.degree v ≤ d + 1 := SCArms.exH_degree_le P l
  -- geometry
  have hCF' : ∀ e ∈ SCForest.chords H X par, ∀ x ∈ e, ∀ p : H.Walk i x, m + 2 ≤ p.length :=
    hCF i (mem_singleton_self i)
  have hfe : ∀ v (p : H.Walk i v), p.length ≤ m → ∀ y, H.Adj v y →
      par v = some y ∨ par y = some v :=
    fun v p hp y hadj => mu_forest_edge hiX hCF' p hp hadj
  have hiL : i ∉ l.toFinset := (mem_filter.1 hiX).2.1
  have hJmem : ∀ v (p : H.Walk i v), p.length ≤ m → act v ≠ 0 → v ∈ J := by
    intro v p hp hav
    rw [hJdef]
    unfold SCArms.jSet
    rw [mem_filter]
    refine ⟨mem_univ _, ?_, hav, ?_⟩
    · intro hvD
      simp only [hD, SCArms.crowdSet, Finset.mem_filter, Finset.mem_univ, true_and] at hvD
      obtain ⟨e, he, -, hve⟩ := hvD
      have := hCF' e he v hve p
      omega
    · intro z hzD _ hadj
      simp only [hD, SCArms.crowdSet, Finset.mem_filter, Finset.mem_univ, true_and] at hzD
      obtain ⟨e, he, -, hze⟩ := hzD
      have := hCF' e he z hze (p.concat hadj)
      rw [SimpleGraph.Walk.length_concat] at this
      omega
  have hJ : ∀ v (p : H.Walk i v), p.length ≤ m → 1 ≤ SCForest.depth H X v → v ∈ J := by
    intro v p hp hdv
    refine hJmem v p hp ?_
    have hvX : v ∉ X := by
      intro hvX
      have := mu_depth_of_mem (H := H) hvX
      omega
    rw [hbX v hvX]
    exact hl0.ne'
  have hiJ : i ∈ J := hJmem i SimpleGraph.Walk.nil (Nat.zero_le _)
    (by rw [hbi]; positivity)
  have hdv : ∀ v (p : H.Walk i v), p.length ≤ m → v ∉ X → d + 1 ≤ H.degree v := by
    intro v p hp hvX
    have hvl : v ∉ l.toFinset := mu_walk_notMem P l.toFinset p hiL
    have hsub : P.GS.neighborFinset v ⊆ H.neighborFinset v := by
      intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy ⊢
      by_cases hyl : y ∈ l.toFinset
      · exact absurd (mem_filter.2 ⟨mem_univ _, hvl, y, hyl, hy.symm⟩) hvX
      · exact ⟨hy, hvl, hyl⟩
    have h1 := card_le_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree,
      hFT v ⟨p, hp⟩] at h1
    exact h1
  have hdi : d ≤ H.degree i := by
    obtain ⟨-, -, -, huniq⟩ := hown i hiOrd
    have hsub : P.GS.neighborFinset i ⊆ insert (ownerAsg P w i) (H.neighborFinset i) := by
      intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy
      by_cases hyl : y ∈ l.toFinset
      · rw [(huniq y hyl).1 hy.symm]
        exact mem_insert_self _ _
      · apply mem_insert_of_mem
        rw [SimpleGraph.mem_neighborFinset]
        exact ⟨hy, hiL, hyl⟩
    have h1 := card_le_card hsub
    have h2 := card_insert_le (ownerAsg P w i) (H.neighborFinset i)
    rw [SimpleGraph.card_neighborFinset_eq_degree] at h1 h2
    have h3 : P.GS.degree i = d + 1 := hFT i ⟨SimpleGraph.Walk.nil, Nat.zero_le _⟩
    omega
  have hroot : (SCArms.canonOrd H J i).length ≤ d := by
    obtain ⟨v₀, hv₀l, hv₀i⟩ := (mem_filter.1 hiX).2.2
    unfold SCArms.canonOrd
    rw [Finset.length_toList]
    have hs1 : (J.erase i).filter (H.Adj i) ⊆ H.neighborFinset i := by
      intro y hy
      exact (SimpleGraph.mem_neighborFinset _ _ _).2 (mem_filter.1 hy).2
    have hs2 : H.neighborFinset i ⊆ (P.GS.neighborFinset i).erase v₀ := by
      intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy
      have hy' : P.GS.Adj i y ∧ i ∉ l.toFinset ∧ y ∉ l.toFinset := hy
      refine mem_erase.2 ⟨fun h => hy'.2.2 (h ▸ hv₀l), ?_⟩
      exact (SimpleGraph.mem_neighborFinset _ _ _).2 hy'.1
    have h1 := card_le_card hs1
    have h2 := card_le_card hs2
    rw [card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).2 hv₀i.symm),
      SimpleGraph.card_neighborFinset_eq_degree] at h2
    rw [SimpleGraph.card_neighborFinset_eq_degree] at h1 h2
    have := P.GS_degree_le i
    omega
  -- the score
  have hu : ∀ j ∈ Y, 0 ≤ u j ∧ u j < 1 := fun j hj => by
    rw [huY j hj]; exact ⟨hp00.le, hp01⟩
  rw [mu_gradLog_eq H X hd u Y D ω (fun v => (hb v).1) hu hi, huY i hi, Complex.norm_real,
    Real.norm_eq_abs]
  have e : 1 / (((d : ℝ) - 1) + p0 d) + (-(1 / (1 - p0 d)) - 1 / (((d : ℝ) - 1) + p0 d)) *
      SCClock.hcOcc H act J i =
      (-(1 / (1 - p0 d)) - 1 / (((d : ℝ) - 1) + p0 d)) * (SCClock.hcOcc H act J i - p0 d) := by
    linear_combination mu_alpha_kappa hd
  rw [e, abs_mul, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hsq : 0 < Real.sqrt ((m : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  rcases Nat.eq_zero_or_pos m with hm | hm
  · -- `m = 0`: the trivial bound
    subst hm
    have hvb := SCGen.vacf_bounds (G := H) (fun v => (hb v).1) (fun v => (hb v).2) J i
    have hz0 : 0 < SCGen.vacf H act J i := lt_of_lt_of_le (by positivity) hvb.1
    rw [SCArms.N.a5_agree_occ_eq H (fun v => (hb v).1) hiJ]
    simp only [Nat.cast_zero, zero_add, Real.sqrt_one, div_one]
    rw [abs_le]
    constructor <;> linarith [hvb.2]
  · have h1 := hocc H X par act J i m hm hb hbi hbX hdeg hF hiX hiJ hroot hdi hfe hJ hdv
    calc |SCClock.hcOcc H act J i - p0 d| ≤ C₁ / Real.sqrt ((m : ℝ) + 1) := h1
      _ ≤ (1 + C₁) / Real.sqrt ((m : ℝ) + 1) := by
        rw [div_le_div_iff_of_pos_right hsq]; linarith

end N
end SCChain
end CritFPTAS
