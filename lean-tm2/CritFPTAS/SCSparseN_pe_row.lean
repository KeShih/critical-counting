import CritFPTAS.SCSparseDefsNodes
import CritFPTAS.SCForestCoreBase
import CritFPTAS.SCObsN_o4_slots
import CritFPTAS.SCObsN_o4_inj
import CritFPTAS.SCObsN_o4_sq
import CritFPTAS.AngularContraction

/-!
# SPARSE-CORE node [PE-ROW] `pe_row`

Proves `PERowStmt d` (`SCSparseDefsNodes.lean:214`; `proof/sparse.md:249-253`, `chain.md` (R1))
from `[HESS-COV]`, `[RPC]`, `[S8]`, `[ZF]`.
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

noncomputable section

namespace CritFPTAS
namespace SCSparse

open Finset Walks SimpleGraph SCGreen SCForest SCObs SCClock SCArms

/-! ## Section 1: Elementary activity, domain, and forest utilities -/

section elem

private lemma pe_row_rootAct_bounds {d : ℕ} (hd : 2 ≤ d) {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    0 ≤ rootAct d u ∧ rootAct d u ≤ lamc d := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hden : (1 : ℝ) ≤ 1 + u / ((d : ℝ) - 1) := by
    have : 0 ≤ u / ((d : ℝ) - 1) := div_nonneg h0 hd1.le
    linarith
  have hlc : 0 < lamc d := lamc_pos hd
  unfold rootAct
  exact ⟨div_nonneg (mul_nonneg hlc.le (by linarith)) (by linarith),
    (div_le_iff₀ (by linarith)).2 (by nlinarith)⟩

private lemma pe_row_rootAct_pos {d : ℕ} (hd : 2 ≤ d) {u : ℝ} (h0 : 0 ≤ u) (h1 : u < 1) :
    0 < rootAct d u := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hden : (0 : ℝ) < 1 + u / ((d : ℝ) - 1) := by
    have : 0 ≤ u / ((d : ℝ) - 1) := div_nonneg h0 hd1.le
    linarith
  unfold rootAct
  exact div_pos (mul_pos (lamc_pos hd) (by linarith)) hden

private lemma pe_row_rootActC_ofReal (d : ℕ) (u : ℝ) :
    rootActC d (u : ℂ) = ((rootAct d u : ℝ) : ℂ) := by
  unfold rootActC rootAct
  push_cast
  rfl

private lemma pe_row_extAct_bounds {V : Type*} [DecidableEq V] {d : ℕ} (hd : 2 ≤ d)
    {a : ℝ} (ha : 0 < a) {X Y' Y : Finset V} (hY'Y : Y' ⊆ Y) (hYX : Y ⊆ X)
    {u : V → ℝ} (hAdm : LabelsAdm a X Y' Y u) :
    (∀ v, 0 ≤ extAct d X u v ∧ extAct d X u v ≤ lamc d) ∧
    (∀ i ∈ Y', 0 < extAct d X u i) := by
  refine ⟨fun v => ?_, fun i hi => ?_⟩
  · unfold extAct
    split_ifs with hvX
    · by_cases hvY : v ∈ Y
      · by_cases hvY' : v ∈ Y'
        · have hu := hAdm.1 v hvY'
          exact pe_row_rootAct_bounds hd hu.1 (by linarith)
        · have hu := hAdm.2.1 v (mem_sdiff.2 ⟨hvY, hvY'⟩)
          rw [hu]; exact pe_row_rootAct_bounds hd zero_le_one le_rfl
      · rcases hAdm.2.2 v (mem_sdiff.2 ⟨hvX, hvY⟩) with hu | hu
        · exact pe_row_rootAct_bounds hd hu.1 (by linarith)
        · rw [hu]; exact pe_row_rootAct_bounds hd zero_le_one le_rfl
    · exact ⟨(lamc_pos hd).le, le_rfl⟩
  · have hiX : i ∈ X := hYX (hY'Y hi)
    have hu := hAdm.1 i hi
    unfold extAct
    rw [if_pos hiX]
    exact pe_row_rootAct_pos hd hu.1 (by linarith)

private lemma pe_row_mem_jSet {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {d : ℕ} (hd : 2 ≤ d)
    {a : ℝ} (ha : 0 < a) {X Y' Y D ω : Finset V} (hY'Y : Y' ⊆ Y) (hYX : Y ⊆ X)
    (hFar : FarFromD H D Y') {u : V → ℝ} (hAdm : LabelsAdm a X Y' Y u) :
    ∀ i ∈ Y', i ∈ jSet H (extAct d X u) D ω := by
  intro i hi
  have hpos := (pe_row_extAct_bounds hd ha hY'Y hYX hAdm).2 i hi
  unfold jSet
  rw [mem_filter]
  refine ⟨mem_univ i, ?_, hpos.ne', fun z hz _ => (hFar i hi z hz).2⟩
  intro hiD
  exact (hFar i hi i hiD).1 rfl

private lemma pe_row_actC_cl_u {V : Type*} [DecidableEq V] (d : ℕ) (X Ch : Finset V)
    (hChX : Ch ⊆ X) (u : V → ℝ) :
    actC d (extAct d X u) Ch (cl u) = fun v => (extAct d X u v : ℂ) := by
  funext v
  unfold actC cl
  split_ifs with hv
  · rw [pe_row_rootActC_ofReal]
    unfold extAct
    rw [if_pos (hChX hv)]
  · rfl

private lemma pe_row_actC_erase {V : Type*} [DecidableEq V] (d : ℕ) (X Y' : Finset V)
    (hY'X : Y' ⊆ X) (u : V → ℝ) (y : V → ℂ) {i : V} (hi : i ∈ Y') (hyi : y i = cl u i) :
    actC d (extAct d X u) Y' y = actC d (extAct d X u) (Y'.erase i) y := by
  funext v
  unfold actC
  by_cases hvi : v = i
  · subst hvi
    rw [if_pos hi, if_neg (notMem_erase v Y'), hyi, cl, pe_row_rootActC_ofReal]
    unfold extAct
    rw [if_pos (hY'X hi)]
  · by_cases hvY' : v ∈ Y'
    · rw [if_pos hvY', if_pos (mem_erase.2 ⟨hvi, hvY'⟩)]
    · rw [if_neg hvY', if_neg (fun h => hvY' (mem_of_mem_erase h))]

private lemma pe_row_Zf_ofReal {V : Type*} [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (b : V → ℝ) (T : Finset V) :
    SCGen.Zf H (fun v => (b v : ℂ)) T = ((SCGen.Zf H b T : ℝ) : ℂ) := by
  unfold SCGen.Zf
  push_cast
  rfl

private lemma pe_row_occf_ofReal {V : Type*} [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (b : V → ℝ) (T : Finset V) (v : V) :
    SCGen.occf H (fun w => (b w : ℂ)) T v = ((SCGen.occf H b T v : ℝ) : ℂ) := by
  unfold SCGen.occf
  rw [pe_row_Zf_ofReal]
  push_cast
  rfl

private lemma pe_row_varf_ofReal {V : Type*} [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (b : V → ℝ) (T : Finset V) (v : V) :
    SCGen.varf H (fun w => (b w : ℂ)) T v = ((SCGen.varf H b T v : ℝ) : ℂ) := by
  unfold SCGen.varf
  rw [pe_row_occf_ofReal]
  push_cast
  rfl

private lemma pe_row_occ_mem {V : Type*} [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (T : Finset V) (v : V) :
    0 ≤ SCGen.occf H b T v ∧ SCGen.occf H b T v ≤ 1 := by
  have hZ : 1 ≤ SCGen.Zf H b T := SCGen.one_le_Zf (G := H) hb T
  have hnum0 : 0 ≤ ∑ I ∈ (indepSets H T).filter (fun I => v ∈ I), ∏ w ∈ I, b w :=
    sum_nonneg fun I _ => prod_nonneg fun w _ => hb w
  have hnum1 : ∑ I ∈ (indepSets H T).filter (fun I => v ∈ I), ∏ w ∈ I, b w ≤ SCGen.Zf H b T :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun I _ _ => prod_nonneg fun w _ => hb w
  unfold SCGen.occf
  exact ⟨div_nonneg hnum0 (by linarith), (div_le_one (by linarith)).2 hnum1⟩

private lemma pe_row_ellC_false_ne_zero {d : ℕ} (hd : 2 ≤ d) {τ : ℝ} (hτ : τ ≤ 1 / 2)
    {z : ℂ} (hz : z ∈ InterpLog.tube τ) : ellC d z false ≠ 0 := by
  obtain ⟨x, hx0, _, hzx⟩ := hz
  have hd1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hd1p : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hxval : (1 : ℝ) ≤ 1 + x / ((d : ℝ) - 1) := by
    have : 0 ≤ x / ((d : ℝ) - 1) := div_nonneg hx0 hd1p.le
    linarith
  have hdiff : ellC d z false - ((1 + x / ((d : ℝ) - 1) : ℝ) : ℂ) =
      (z - (x : ℂ)) / (((d : ℝ) - 1 : ℝ) : ℂ) := by
    unfold ellC xSpin
    simp only [Bool.false_eq_true, if_false]
    push_cast
    ring
  have hndiff : ‖ellC d z false - ((1 + x / ((d : ℝ) - 1) : ℝ) : ℂ)‖ ≤ τ := by
    rw [hdiff, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd1p]
    exact (div_le_iff₀ hd1p).2 (by nlinarith [norm_nonneg (z - (x : ℂ))])
  have hnorm : (1 / 2 : ℝ) ≤ ‖ellC d z false‖ := by
    have hrev := norm_sub_norm_le ((1 + x / ((d : ℝ) - 1) : ℝ) : ℂ) (ellC d z false)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith), norm_sub_rev] at hrev
    linarith
  intro h0
  rw [h0, norm_zero] at hnorm
  linarith

private lemma pe_row_norm_kappaC_le {d : ℕ} (hd : 2 ≤ d) {a u : ℝ} (ha : 0 < a)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1 - a) :
    ‖kappaC d (u : ℂ)‖ ≤ 1 / a + 1 := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have h1u : a ≤ 1 - u := by linarith
  have hdu : (1 : ℝ) ≤ (d : ℝ) - 1 + u := by linarith
  unfold kappaC
  have hcast : -(1 / (1 - (u : ℂ))) - 1 / (((d : ℂ) - 1) + (u : ℂ)) =
      ((-(1 / (1 - u)) - 1 / ((d : ℝ) - 1 + u) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast, Complex.norm_real, Real.norm_eq_abs]
  have hneg : -(1 / (1 - u)) - 1 / ((d : ℝ) - 1 + u) ≤ 0 := by
    have h1 : 0 ≤ 1 / (1 - u) := div_nonneg zero_le_one (by linarith)
    have h2 : 0 ≤ 1 / ((d : ℝ) - 1 + u) := div_nonneg zero_le_one (by linarith)
    linarith
  rw [abs_of_nonpos hneg]
  have h1 : 1 / (1 - u) ≤ 1 / a := one_div_le_one_div_of_le ha h1u
  have h2 : 1 / ((d : ℝ) - 1 + u) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  linarith

private lemma pe_row_inDom_mono {V : Type*} {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂)
    {S₁ S₂ : Finset V} (hS : S₁ ⊆ S₂) {y : V → ℂ} (hy : InDom τ₁ S₂ y) :
    InDom τ₂ S₁ y := by
  intro i hi
  obtain ⟨x, hx0, hx1, hnorm⟩ := hy i (hS hi)
  exact ⟨x, hx0, hx1, hnorm.trans hτ⟩

private lemma pe_row_crowdSet_mono {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (X : Finset V) (par : V → Option V) {L₁ L₂ : ℕ} (hL : L₁ ≤ L₂) :
    crowdSet H X par L₁ ⊆ crowdSet H X par L₂ := by
  classical
  intro x hx
  unfold crowdSet at hx ⊢
  rw [mem_filter] at hx ⊢
  refine ⟨hx.1, ?_⟩
  obtain ⟨e, he, ⟨f, hf, hfe, a, ha, b, hb, p, hp⟩, hxe⟩ := hx.2
  exact ⟨e, he, ⟨f, hf, hfe, a, ha, b, hb, p, hp.trans hL⟩, hxe⟩

private lemma pe_row_pathFar_depth {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (X : Finset V) (T : Finset V) (v : V) {Ch : Finset V} (hChX : Ch ⊆ X) :
    PathFar H T v Ch (depth H X v) := by
  intro j hj p _ _
  exact Nat.sInf_le ⟨j, hChX hj, p, rfl⟩

end elem

/-! ## Section 2: Forest geometry, chord count, and forest-segment depth sums -/

section forest

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} {X : Finset V}
  {par : V → Option V}

private lemma pe_row_par_some (hpar : IsBFSForest H X par) {x y : V} (h : par x = some y) :
    H.Adj x y ∧ depth H X y + 1 = depth H X x := by
  have hx : Rooted H X x ∧ x ∉ X := by
    by_contra hc
    have h' : x ∈ X ∨ ¬ Rooted H X x := by tauto
    rw [(hpar x).2 h'] at h
    simp at h
  obtain ⟨y', hy', hadj, hdep⟩ := (hpar x).1 hx
  obtain rfl := Option.some.inj (h.symm.trans hy')
  exact ⟨hadj, hdep⟩

private lemma pe_row_treeRoot_of_par (hpar : IsBFSForest H X par) {x y : V} (h : par x = some y) :
    treeRoot H X par x = treeRoot H X par y := by
  have hdep := (pe_row_par_some hpar h).2
  unfold treeRoot
  rw [← hdep, Function.iterate_succ_apply, h]
  rfl

private lemma pe_row_treeRoot_of_mem {x : V} (hx : x ∈ X) :
    treeRoot H X par x = x := by
  unfold treeRoot
  rw [SCForest.N.core_of_f10_aux.depth_of_mem hx]
  rfl

private lemma pe_row_chord_on_walk (hpar : IsBFSForest H X par) :
    ∀ {a b : V} (p : H.Walk a b), Rooted H X a → treeRoot H X par a ≠ treeRoot H X par b →
      ∃ x y : V, s(x, y) ∈ chords H X par ∧
        ∃ (p₁ : H.Walk a x) (p₂ : H.Walk y b), p₁.length + 1 + p₂.length = p.length := by
  intro a b p
  classical
  induction p with
  | nil => intro _ hne; exact absurd rfl hne
  | @cons u v w hadj q ih =>
    intro hu hne
    have hv : Rooted H X v := by
      obtain ⟨i, hi, hr⟩ := hu
      exact ⟨i, hi, hadj.symm.reachable.trans hr⟩
    by_cases hch : IsChord H X par s(u, v)
    · refine ⟨u, v, ?_, Walk.nil, q, by simp; omega⟩
      unfold chords
      exact mem_filter.2 ⟨mem_univ _, hch⟩
    · have hfe : IsForestEdge par s(u, v) := by
        by_contra hnf
        apply hch
        refine ⟨(SimpleGraph.mem_edgeSet H).2 hadj, ?_, hnf⟩
        intro z hz
        rcases Sym2.mem_iff.1 hz with rfl | rfl <;> assumption
      have htr : treeRoot H X par u = treeRoot H X par v := by
        obtain ⟨a', b', hab, hpab⟩ := hfe
        rcases Sym2.eq_iff.1 hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact pe_row_treeRoot_of_par hpar hpab
        · exact (pe_row_treeRoot_of_par hpar hpab).symm
      obtain ⟨x, y, hxy, p₁, p₂, hlen⟩ := ih hv (by rwa [← htr])
      exact ⟨x, y, hxy, Walk.cons hadj p₁, p₂, by simp [← hlen]; omega⟩

private lemma pe_row_length_ge_of_chordFar (hpar : IsBFSForest H X par) {Y' : Finset V}
    (hY'X : Y' ⊆ X) {m : ℕ} (hCF : ChordFar H X par Y' m)
    {i j : V} (hi : i ∈ Y') (hj : j ∈ Y') (hij : i ≠ j) (p : H.Walk i j) :
    2 * m + 1 ≤ p.length := by
  have hiR : Rooted H X i := ⟨i, hY'X hi, SimpleGraph.Reachable.refl i⟩
  have htr : treeRoot H X par i ≠ treeRoot H X par j := by
    rw [pe_row_treeRoot_of_mem (hY'X hi), pe_row_treeRoot_of_mem (hY'X hj)]
    exact hij
  obtain ⟨x, y, hxy, p₁, p₂, hlen⟩ := pe_row_chord_on_walk hpar p hiR htr
  have h1 : m ≤ p₁.length := hCF i hi _ hxy x (Sym2.mem_mk_left x y) p₁
  have h2 : m ≤ p₂.length := by
    have := hCF j hj _ hxy y (Sym2.mem_mk_right x y) p₂.reverse
    rwa [Walk.length_reverse] at this
  omega

private lemma pe_row_isChain_walk :
    ∀ (vs : List V) {x y : V}, vs.IsChain H.Adj → vs.head? = some x → vs.getLast? = some y →
      ∃ p : H.Walk x y, p.length + 1 = vs.length
  | [], _, _, _, hh, _ => by simp at hh
  | [a], x, y, _, hh, hl => by
    simp only [List.head?_cons, Option.some.injEq] at hh
    simp only [List.getLast?_singleton, Option.some.injEq] at hl
    subst hh; subst hl
    exact ⟨Walk.nil, rfl⟩
  | a :: b :: rest, x, y, hch, hh, hl => by
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    have ⟨hab, hch'⟩ := List.isChain_cons_cons.1 hch
    rw [List.getLast?_cons_cons] at hl
    obtain ⟨p, hp⟩ := pe_row_isChain_walk (b :: rest) hch' rfl hl
    exact ⟨Walk.cons hab p, by rw [Walk.length_cons, List.length_cons]; omega⟩

private lemma pe_row_isChain_drop {r : V → V → Prop} :
    ∀ (k : ℕ) (vs : List V), vs.IsChain r → (vs.drop k).IsChain r
  | 0, vs, h => by simpa using h
  | k + 1, [], _ => by simp
  | k + 1, _ :: rest, h => pe_row_isChain_drop k rest (List.isChain_cons.1 h).2

private lemma pe_row_isChain_walk_prefix :
    ∀ (k : ℕ) (vs : List V) (a b : V), vs.IsChain H.Adj → vs.head? = some a → vs[k]? = some b →
      ∃ p : H.Walk a b, p.length = k
  | 0, vs, a, b, _, hh, hk => by
    cases vs with
    | nil => simp at hh
    | cons x rest =>
      simp only [List.head?_cons, Option.some.injEq] at hh
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hh; subst hk
      exact ⟨Walk.nil, rfl⟩
  | k + 1, vs, a, b, hch, hh, hk => by
    cases vs with
    | nil => simp at hh
    | cons x rest =>
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      cases rest with
      | nil => simp at hk
      | cons y rest' =>
        have ⟨hxy, hch'⟩ := List.isChain_cons_cons.1 hch
        simp only [List.getElem?_cons_succ] at hk
        obtain ⟨p, hp⟩ := pe_row_isChain_walk_prefix k (y :: rest') y b hch' rfl hk
        exact ⟨Walk.cons hxy p, by simp [hp]⟩

open Classical in
/-- Number of chord edges among consecutive pairs of a vertex list. -/
private def pe_row_chordCount (H : SimpleGraph V) (X : Finset V) (par : V → Option V) :
    List V → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: rest =>
    (if IsChord H X par s(a, b) then 1 else 0) + pe_row_chordCount H X par (b :: rest)

private lemma pe_row_chordCount_drop_of_no_early (L : ℕ) :
    ∀ (k : ℕ) (ws : List V),
      (∀ t < k, ∀ x y, ws[t]? = some x → ws[t + 1]? = some y → ¬ IsChord H X par s(x, y)) →
      pe_row_chordCount H X par ws = pe_row_chordCount H X par (ws.drop k)
  | 0, ws, _ => by simp
  | k + 1, [], _ => by simp
  | k + 1, [_], _ => by simp [pe_row_chordCount]
  | k + 1, a :: b :: rest, hno => by
    have h0 : ¬ IsChord H X par s(a, b) := hno 0 (Nat.zero_lt_succ k) a b rfl rfl
    simp only [pe_row_chordCount, if_neg h0, zero_add, List.drop_succ_cons]
    refine pe_row_chordCount_drop_of_no_early L k (b :: rest) ?_
    intro t ht x y hx hy
    exact hno (t + 1) (by omega) x y hx hy

/-- Along a simple path avoiding `crowdSet H X par L`, chords are spaced by `> L` steps,
giving `chordCount * (L + 1) ≤ vs.length + L`. -/
private lemma pe_row_chordCount_spacing (L : ℕ) :
    ∀ (n : ℕ) (vs : List V), vs.length ≤ n → vs.Nodup → vs.IsChain H.Adj →
      (∀ v ∈ vs, v ∉ crowdSet H X par L) →
      pe_row_chordCount H X par vs * (L + 1) ≤ vs.length + L := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro vs hlen hnd hch hnc
    match vs with
    | [] => simp [pe_row_chordCount]
    | [_] => simp [pe_row_chordCount]
    | a :: b :: rest =>
      have ⟨hab, hch'⟩ := List.isChain_cons_cons.1 hch
      have ⟨ha_not, hnd'⟩ := List.nodup_cons.1 hnd
      by_cases hcab : IsChord H X par s(a, b)
      · -- No chord among the first L + 1 edges of (b :: rest).
        have hno : ∀ t < L + 1, ∀ x y, (b :: rest)[t]? = some x → (b :: rest)[t + 1]? = some y →
            ¬ IsChord H X par s(x, y) := by
          intro t ht x y hx hy htxy
          have hmem_a : a ∉ crowdSet H X par L := hnc a List.mem_cons_self
          have hmem_b : b ∉ crowdSet H X par L :=
            hnc b (List.mem_cons_of_mem a List.mem_cons_self)
          apply hmem_b
          unfold crowdSet
          rw [mem_filter]
          refine ⟨mem_univ b, s(a, b), ?_, ?_, Sym2.mem_mk_right a b⟩
          · unfold chords; exact mem_filter.2 ⟨mem_univ _, hcab⟩
          · refine ⟨s(x, y), ?_, ?_, b, Sym2.mem_mk_right a b, x, Sym2.mem_mk_left x y, ?_⟩
            · unfold chords; exact mem_filter.2 ⟨mem_univ _, htxy⟩
            · -- s(x, y) ≠ s(a, b) because y is at index t + 1 ≥ 1 in b :: rest, so y ∉ {a, b}.
              intro heq
              have hy_in_rest : y ∈ rest := by
                simp only [List.getElem?_cons_succ] at hy
                exact List.mem_of_getElem? hy
              have hy_ne_a : y ≠ a := fun h => ha_not (h ▸ List.mem_cons_of_mem b hy_in_rest)
              have hy_ne_b : y ≠ b := fun h => (List.nodup_cons.1 hnd').1 (h ▸ hy_in_rest)
              rcases Sym2.eq_iff.1 heq with ⟨_, h2⟩ | ⟨_, h2⟩
              · exact hy_ne_b h2
              · exact hy_ne_a h2
            · obtain ⟨p, hp⟩ := pe_row_isChain_walk_prefix t (b :: rest) b x hch' rfl hx
              exact ⟨p, by omega⟩
        have hdrop := pe_row_chordCount_drop_of_no_early (H := H) (X := X) (par := par) L
          (L + 1) (b :: rest) hno
        have hcc : pe_row_chordCount H X par (a :: b :: rest) =
            1 + pe_row_chordCount H X par ((b :: rest).drop (L + 1)) := by
          simp only [pe_row_chordCount, if_pos hcab, hdrop]
        rw [hcc]
        set tail := (b :: rest).drop (L + 1)
        have htail_len : tail.length = (b :: rest).length - (L + 1) := List.length_drop
        have hlt : tail.length < n := by
          simp only [List.length_cons] at hlen htail_len ⊢
          omega
        have htail_nd : tail.Nodup := hnd'.drop
        have htail_ch : tail.IsChain H.Adj := pe_row_isChain_drop (L + 1) (b :: rest) hch'
        have htail_nc : ∀ v ∈ tail, v ∉ crowdSet H X par L := fun v hv =>
          hnc v (List.mem_cons_of_mem a (List.mem_of_mem_drop hv))
        have hih := ih tail.length hlt tail le_rfl htail_nd htail_ch htail_nc
        have hlen_ge : 1 ≤ (a :: b :: rest).length := by simp
        by_cases hshort : (b :: rest).length ≤ L + 1
        · have htail_nil : tail = [] := List.drop_eq_nil_iff.2 hshort
          simp only [htail_nil, pe_row_chordCount, add_zero, one_mul]
          simp only [List.length_cons]; omega
        · have hsub : tail.length + (L + 1) = (b :: rest).length := by omega
          have hcalc : (1 + pe_row_chordCount H X par tail) * (L + 1) =
              pe_row_chordCount H X par tail * (L + 1) + (L + 1) := by ring
          rw [hcalc]
          simp only [List.length_cons] at hsub ⊢
          omega
      · simp only [pe_row_chordCount, if_neg hcab, zero_add]
        have hlt : (b :: rest).length < n := by
          simp only [List.length_cons] at hlen ⊢; omega
        have hih := ih (b :: rest).length hlt (b :: rest) le_rfl hnd' hch'
          (fun v hv => hnc v (List.mem_cons_of_mem a hv))
        simp only [List.length_cons] at hih ⊢
        omega

/-- Geometric sum bound on a monotone-down forest chain (`par y = some x`). -/
private lemma pe_row_down_geom (hpar : IsBFSForest H X par) {c : ℝ} (hc : 0 < c) :
    ∀ (vs : List V) (k : ℕ), vs.IsChain (fun x y => par y = some x) →
      (∀ v, vs.head? = some v → k ≤ depth H X v) →
      (vs.map (fun v => Real.exp (-(c * (depth H X v : ℝ))))).sum ≤
        Real.exp (-(c * (k : ℝ))) / (1 - Real.exp (-c)) := by
  have hexp_lt : Real.exp (-c) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h1m : 0 < 1 - Real.exp (-c) := by linarith
  intro vs
  induction vs with
  | nil =>
    intro k _ _
    simp only [List.map_nil, List.sum_nil]
    positivity
  | cons a rest ih =>
    intro k hch hk
    have ha : k ≤ depth H X a := hk a rfl
    simp only [List.map_cons, List.sum_cons]
    have h1 : Real.exp (-(c * (depth H X a : ℝ))) ≤ Real.exp (-(c * (k : ℝ))) := by
      apply Real.exp_le_exp.2
      have : (k : ℝ) ≤ (depth H X a : ℝ) := by exact_mod_cast ha
      nlinarith
    have hrest : (rest.map (fun v => Real.exp (-(c * (depth H X v : ℝ))))).sum ≤
        Real.exp (-(c * ((k + 1 : ℕ) : ℝ))) / (1 - Real.exp (-c)) := by
      refine ih (k + 1) (List.isChain_cons.1 hch).2 ?_
      intro b hb
      cases rest with
      | nil => simp at hb
      | cons b' rest' =>
        simp only [List.head?_cons, Option.some.injEq] at hb
        have hba : par b' = some a := (List.isChain_cons_cons.1 hch).1
        have hdep := (pe_row_par_some hpar hba).2
        rw [← hb]; omega
    have hexp_add : Real.exp (-(c * ((k + 1 : ℕ) : ℝ))) =
        Real.exp (-(c * (k : ℝ))) * Real.exp (-c) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    rw [hexp_add] at hrest
    have halg : Real.exp (-(c * (k : ℝ))) +
        Real.exp (-(c * (k : ℝ))) * Real.exp (-c) / (1 - Real.exp (-c)) =
        Real.exp (-(c * (k : ℝ))) / (1 - Real.exp (-c)) := by
      field_simp [h1m.ne']; ring
    linarith

/-- Along a monotone-down forest chain, every vertex after the head has strictly positive depth. -/
private lemma pe_row_down_pos_depth (hpar : IsBFSForest H X par) :
    ∀ (vs : List V) (a : V), (a :: vs).IsChain (fun x y => par y = some x) →
      ∀ v ∈ vs, 0 < depth H X v := by
  intro vs
  induction vs with
  | nil => intro _ _ _ hv; simp at hv
  | cons b rest ih =>
    intro a hch v hv
    have ⟨hba, hch'⟩ := List.isChain_cons_cons.1 hch
    rcases List.mem_cons.1 hv with rfl | hv'
    · have hdep := (pe_row_par_some hpar hba).2
      omega
    · exact ih b hch' v hv'

/-- Once a `Nodup` forest chain takes a down step (`par b = some a`), all remaining steps are down. -/
private lemma pe_row_all_down_after_down :
    ∀ (rest : List V) (a b : V), (a :: b :: rest).Nodup →
      (a :: b :: rest).IsChain (fun x y => par x = some y ∨ par y = some x) →
      par b = some a → (a :: b :: rest).IsChain (fun x y => par y = some x)
  | [], _, _, _, _, hba => List.isChain_cons_cons.2 ⟨hba, List.isChain_singleton _⟩
  | c :: rest', a, b, hnd, hch, hba => by
    have ⟨_, hch1⟩ := List.isChain_cons_cons.1 hch
    have ⟨hbc, _⟩ := List.isChain_cons_cons.1 hch1
    have hcb : par c = some b := by
      rcases hbc with h | h
      · exfalso
        have hac : a = c := Option.some.inj (hba.symm.trans h)
        exact (List.nodup_cons.1 hnd).1 (hac ▸ List.mem_cons_of_mem b List.mem_cons_self)
      · exact h
    exact List.isChain_cons_cons.2
      ⟨hba, pe_row_all_down_after_down rest' b c (List.nodup_cons.1 hnd).2 hch1 hcb⟩

/-- A `Nodup` forest chain splits into a nonempty up-part (for nonempty input) and a down-part. -/
private lemma pe_row_forest_split_nonempty :
    ∀ (vs : List V), vs.Nodup →
      vs.IsChain (fun x y => par x = some y ∨ par y = some x) →
      ∃ u d_tail : List V, vs = u ++ d_tail ∧ (vs ≠ [] → u ≠ []) ∧
        u.IsChain (fun x y => par x = some y) ∧
        d_tail.IsChain (fun x y => par y = some x) ∧
        (∀ a b, u.getLast? = some a → d_tail.head? = some b → par b = some a)
  | [], _, _ => ⟨[], [], rfl, fun h => absurd rfl h, List.isChain_nil, List.isChain_nil,
      fun _ _ h _ => by simp at h⟩
  | [a], _, _ => ⟨[a], [], by simp, fun _ => List.cons_ne_nil _ _, List.isChain_singleton a,
      List.isChain_nil, fun _ _ _ h => by simp at h⟩
  | a :: b :: rest, hnd, hch => by
    have ⟨hab, hch'⟩ := List.isChain_cons_cons.1 hch
    rcases hab with hup | hdown
    · obtain ⟨u, d_tail, heq, hne, hu, hd, hjoin⟩ :=
        pe_row_forest_split_nonempty (b :: rest) (List.nodup_cons.1 hnd).2 hch'
      cases u with
      | nil => exact absurd rfl (hne (List.cons_ne_nil _ _))
      | cons b' u' =>
        simp only [List.cons_append, List.cons.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        refine ⟨a :: b :: u', d_tail, rfl, fun _ => List.cons_ne_nil _ _,
          List.isChain_cons_cons.2 ⟨hup, hu⟩, hd, ?_⟩
        intro x y hx hy
        rw [List.getLast?_cons_cons] at hx
        exact hjoin x y hx hy
    · have hall := pe_row_all_down_after_down rest a b hnd hch hdown
      exact ⟨[a], b :: rest, rfl, fun _ => List.cons_ne_nil _ _, List.isChain_singleton a,
        (List.isChain_cons.1 hall).2, fun x y hx hy => by
          simp only [List.getLast?_singleton, Option.some.injEq] at hx
          simp only [List.head?_cons, Option.some.injEq] at hy
          subst hx; subst hy; exact hdown⟩

/-- On any `Nodup` forest chain: (1) the geometric depth sum is at most `2 / (1 - exp (-c))`,
and (2) at most one vertex lies in `Y'` (`⊆ X`). -/
private lemma pe_row_forest_seg_props (hpar : IsBFSForest H X par) {Y' : Finset V}
    (hY'X : Y' ⊆ X) {c : ℝ} (hc : 0 < c) (vs : List V) (hnd : vs.Nodup)
    (hch : vs.IsChain (fun x y => par x = some y ∨ par y = some x)) :
    (vs.map (fun v => Real.exp (-(c * (depth H X v : ℝ))))).sum ≤ 2 / (1 - Real.exp (-c)) ∧
    (vs.filter (fun v => decide (v ∈ Y'))).length ≤ 1 := by
  obtain ⟨u, d_tail, rfl, hne, hu, hd, hjoin⟩ := pe_row_forest_split_nonempty vs hnd hch
  constructor
  · rw [List.map_append, List.sum_append]
    have hu_rev : u.reverse.IsChain (fun x y => par y = some x) :=
      List.isChain_reverse.2 hu
    have hsum_u : (u.map (fun v => Real.exp (-(c * (depth H X v : ℝ))))).sum ≤
        1 / (1 - Real.exp (-c)) := by
      have hrev_eq : (u.map (fun v => Real.exp (-(c * (depth H X v : ℝ))))).sum =
          (u.reverse.map (fun v => Real.exp (-(c * (depth H X v : ℝ))))).sum := by
        rw [List.map_reverse, List.sum_reverse]
      rw [hrev_eq]
      simpa using pe_row_down_geom hpar hc u.reverse 0 hu_rev (fun _ _ => Nat.zero_le _)
    have hsum_d : (d_tail.map (fun v => Real.exp (-(c * (depth H X v : ℝ))))).sum ≤
        1 / (1 - Real.exp (-c)) := by
      simpa using pe_row_down_geom hpar hc d_tail 0 hd (fun _ _ => Nat.zero_le _)
    have htwo : 1 / (1 - Real.exp (-c)) + 1 / (1 - Real.exp (-c)) = 2 / (1 - Real.exp (-c)) := by
      ring
    linarith
  · cases u with
    | nil =>
      by_cases hd0 : d_tail = []
      · simp [hd0]
      · exact absurd rfl (hne (by simpa using hd0))
    | cons u0 u_rest =>
      have hu_ne : u0 :: u_rest ≠ [] := List.cons_ne_nil _ _
      set r := (u0 :: u_rest).getLast hu_ne
      have hr_last : (u0 :: u_rest).getLast? = some r := List.getLast?_eq_some_getLast hu_ne
      -- Every vertex in (u0 :: u_rest) ++ d_tail other than r has depth > 0, hence ∉ Y'.
      have hother : ∀ v ∈ (u0 :: u_rest) ++ d_tail, v ≠ r → v ∉ Y' := by
        intro v hv hvr hvY'
        have hv0 : depth H X v = 0 := SCForest.N.core_of_f10_aux.depth_of_mem (hY'X hvY')
        rcases List.mem_append.1 hv with hvu | hvd
        · have hu_rev_ch : (u0 :: u_rest).reverse.IsChain (fun x y => par y = some x) :=
            List.isChain_reverse.2 hu
          have hrev_head : (u0 :: u_rest).reverse.head? = some r := by
            rw [List.head?_reverse]; exact hr_last
          cases hrev : (u0 :: u_rest).reverse with
          | nil => rw [hrev] at hrev_head; simp at hrev_head
          | cons r' ur =>
            rw [hrev] at hrev_head hu_rev_ch
            simp only [List.head?_cons, Option.some.injEq] at hrev_head
            subst hrev_head
            have hv_in : v ∈ r :: ur := hrev ▸ List.mem_reverse.2 hvu
            rcases List.mem_cons.1 hv_in with rfl | hv_ur
            · exact hvr rfl
            · have := pe_row_down_pos_depth hpar ur r hu_rev_ch v hv_ur
              omega
        · cases d_tail with
          | nil => simp at hvd
          | cons d0 d_rest =>
            have hpar_d0 : par d0 = some r := hjoin r d0 hr_last rfl
            have hchain_rd : (r :: d0 :: d_rest).IsChain (fun x y => par y = some x) :=
              List.isChain_cons_cons.2 ⟨hpar_d0, hd⟩
            have := pe_row_down_pos_depth hpar (d0 :: d_rest) r hchain_rd v hvd
            omega
      -- Filter on a Nodup list where at most one element r can satisfy the predicate has length ≤ 1.
      have hnd_f : (((u0 :: u_rest) ++ d_tail).filter (fun v => decide (v ∈ Y'))).Nodup :=
        hnd.filter _
      have hall_r : ∀ v ∈ ((u0 :: u_rest) ++ d_tail).filter (fun v => decide (v ∈ Y')), v = r := by
        intro v hv
        rw [List.mem_filter] at hv
        by_contra hvr
        exact hother v hv.1 hvr (of_decide_eq_true hv.2)
      match hfl : ((u0 :: u_rest) ++ d_tail).filter (fun v => decide (v ∈ Y')) with
      | [] => simp
      | [x] => simp
      | x :: y :: _ =>
        rw [hfl] at hnd_f hall_r
        have hx : x = r := hall_r x List.mem_cons_self
        have hy : y = r := hall_r y (List.mem_cons_of_mem x List.mem_cons_self)
        exact absurd (hx.trans hy.symm ▸ List.mem_cons_self) (List.nodup_cons.1 hnd_f).1

open Classical in
/-- Split a nonempty list of ordered-path nodes at chord edges into maximal forest segments. -/
private def pe_row_splitForestΓ (H : SimpleGraph V) (X : Finset V) (par : V → Option V)
    (q : Finset V × V) : List (Finset V × V) → List (List (Finset V × V))
  | [] => [[q]]
  | r :: rs =>
    match pe_row_splitForestΓ H X par r rs with
    | [] => [[q]]
    | seg :: rest =>
      if IsChord H X par s(q.2, r.2) then [q] :: seg :: rest
      else (q :: seg) :: rest

private lemma pe_row_splitForestΓ_head_eq (q : Finset V × V) (qs : List (Finset V × V)) :
    ∃ seg rest, pe_row_splitForestΓ H X par q qs = seg :: rest ∧ seg.head? = some q := by
  induction qs generalizing q with
  | nil => exact ⟨[q], [], rfl, rfl⟩
  | cons r rs ih =>
    obtain ⟨seg, rest, hrec, hhd⟩ := ih r
    unfold pe_row_splitForestΓ
    rw [hrec]
    split_ifs
    · exact ⟨[q], seg :: rest, rfl, rfl⟩
    · exact ⟨q :: seg, rest, rfl, rfl⟩

private lemma pe_row_splitForestΓ_flatten (q : Finset V × V) (qs : List (Finset V × V)) :
    (pe_row_splitForestΓ H X par q qs).flatten = q :: qs := by
  induction qs generalizing q with
  | nil => simp [pe_row_splitForestΓ]
  | cons r rs ih =>
    obtain ⟨seg, rest, hrec, _⟩ := pe_row_splitForestΓ_head_eq (H := H) (X := X) (par := par) r rs
    have hfl := ih r
    rw [hrec] at hfl
    unfold pe_row_splitForestΓ
    rw [hrec]
    split_ifs <;> simp [← hfl]

private lemma pe_row_splitForestΓ_length (q : Finset V × V) (qs : List (Finset V × V)) :
    (pe_row_splitForestΓ H X par q qs).length =
      1 + pe_row_chordCount H X par ((q :: qs).map Prod.snd) := by
  induction qs generalizing q with
  | nil => simp [pe_row_splitForestΓ, pe_row_chordCount]
  | cons r rs ih =>
    obtain ⟨seg, rest, hrec, _⟩ := pe_row_splitForestΓ_head_eq (H := H) (X := X) (par := par) r rs
    have hlen := ih r
    rw [hrec] at hlen
    unfold pe_row_splitForestΓ
    rw [hrec]
    simp only [List.map_cons, pe_row_chordCount]
    split_ifs
    · simp only [List.length_cons, List.map_cons] at hlen ⊢; omega
    · simp only [List.length_cons, List.map_cons] at hlen ⊢; omega

private lemma pe_row_splitForestΓ_seg_chain (q : Finset V × V) (qs : List (Finset V × V))
    (hch : ((q :: qs).map Prod.snd).IsChain H.Adj)
    (hroot : ∀ x ∈ q :: qs, Rooted H X x.2) :
    ∀ seg ∈ pe_row_splitForestΓ H X par q qs,
      (seg.map Prod.snd).IsChain (fun x y => par x = some y ∨ par y = some x) := by
  induction qs generalizing q with
  | nil =>
    intro seg hseg
    simp only [pe_row_splitForestΓ, List.mem_singleton] at hseg
    subst hseg
    exact List.isChain_singleton _
  | cons r rs ih =>
    obtain ⟨seg0, rest, hrec, hhd⟩ :=
      pe_row_splitForestΓ_head_eq (H := H) (X := X) (par := par) r rs
    have ⟨hqr, hch'⟩ := List.isChain_cons_cons.1 hch
    have hih := ih r hch' (fun x hx => hroot x (List.mem_cons_of_mem q hx))
    rw [hrec] at hih
    unfold pe_row_splitForestΓ
    rw [hrec]
    split_ifs with hcab
    · intro seg hseg
      rcases List.mem_cons.1 hseg with rfl | hseg'
      · exact List.isChain_singleton _
      · exact hih seg hseg'
    · intro seg hseg
      rcases List.mem_cons.1 hseg with rfl | hseg'
      · cases seg0 with
        | nil => simp at hhd
        | cons r' seg0' =>
          simp only [List.head?_cons, Option.some.injEq] at hhd
          subst hhd
          have hseg0_ch := hih (r' :: seg0') List.mem_cons_self
          have hfe : IsForestEdge par s(q.2, r'.2) := by
            by_contra hnf
            apply hcab
            refine ⟨(SimpleGraph.mem_edgeSet H).2 hqr, ?_, hnf⟩
            intro z hz
            rcases Sym2.mem_iff.1 hz with rfl | rfl
            · exact hroot q List.mem_cons_self
            · exact hroot r' (List.mem_cons_of_mem q List.mem_cons_self)
          have hpar_qr : par q.2 = some r'.2 ∨ par r'.2 = some q.2 := by
            obtain ⟨a, b, hab, hpab⟩ := hfe
            rcases Sym2.eq_iff.1 hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl hpab
            · exact Or.inr hpab
          exact List.isChain_cons_cons.2 ⟨hpar_qr, hseg0_ch⟩
      · exact hih seg (List.mem_cons_of_mem seg0 hseg')

end forest

/-! ## Section 3: Ordered-path invariants and pointwise complex-to-reference bound -/

section complex_bound

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]

private lemma pe_row_opathsN_props {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord)
    (j : V) :
    ∀ (n : ℕ) (R : Finset V) (i : V) (Γ : List (Finset V × V)),
      Γ ∈ SCGen.opathsN ord n R i j → i ∈ R →
      Γ.length < n ∧
      (∀ q ∈ Γ, q.2 ∈ q.1 ∧ q.1 ⊆ R.erase i) ∧
      (i :: Γ.map Prod.snd).Nodup ∧
      (i :: Γ.map Prod.snd).IsChain H.Adj ∧
      (i :: Γ.map Prod.snd).getLast? = some j := by
  intro n
  induction n with
  | zero => intro R i Γ h; simp [SCGen.opathsN] at h
  | succ n ih =>
    intro R i Γ hΓ hiR
    unfold SCGen.opathsN at hΓ
    split_ifs at hΓ with hij
    · subst hij
      simp only [List.mem_singleton] at hΓ
      subst hΓ
      exact ⟨Nat.zero_lt_succ n, fun _ h => absurd h (List.not_mem_nil),
        List.nodup_singleton i, List.isChain_singleton i, rfl⟩
    · rw [List.mem_flatMap] at hΓ
      obtain ⟨p, hp, hΓ'⟩ := hΓ
      rw [List.mem_map] at hΓ'
      obtain ⟨γ, hγ, rfl⟩ := hΓ'
      obtain ⟨hp1, hp2⟩ := SCGen.mem_kids hp
      have hroot : p.2 ∈ p.1 := SCGen.kids_root_mem (fun x hx => by
          have := ((hord R i).2 x).1 hx
          exact mem_erase.2 ⟨this.2.1, this.1⟩) (hord R i).1 hp
      have hadj : H.Adj i p.2 := (((hord R i).2 p.2).1 hp2).2.2
      obtain ⟨hlen, hmem, hnd, hch, hlast⟩ := ih p.1 p.2 γ hγ hroot
      have hi_notin : i ∉ p.2 :: γ.map Prod.snd := by
        intro him
        rcases List.mem_cons.1 him with rfl | him'
        · exact (mem_erase.1 (hp1 hroot)).1 rfl
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 him'
          have hq1 := (hmem q hq).2 (hmem q hq).1
          exact (mem_erase.1 (hp1 (mem_of_mem_erase hq1))).1 rfl
      refine ⟨by simp; omega, ?_, ?_, ?_, ?_⟩
      · intro q hq
        rcases List.mem_cons.1 hq with rfl | hq'
        · exact ⟨hroot, hp1⟩
        · exact ⟨(hmem q hq').1, ((hmem q hq').2.trans (erase_subset _ _)).trans hp1⟩
      · exact List.nodup_cons.2 ⟨hi_notin, hnd⟩
      · exact List.isChain_cons_cons.2 ⟨hadj, hch⟩
      · rw [List.map_cons, List.getLast?_cons_cons]; exact hlast

private lemma pe_row_opath_length_bounds {X : Finset V} {par : V → Option V}
    (hpar : IsBFSForest H X par) {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord)
    {Y' J : Finset V} (hY'X : Y' ⊆ X) {m : ℕ} (hCF : ChordFar H X par Y' m)
    {i j : V} (hi : i ∈ Y') (hj : j ∈ Y') (hij : i ≠ j) (hiJ : i ∈ J)
    {Γ : List (Finset V × V)} (hΓ : Γ ∈ SCGen.opaths ord J i j) :
    2 * m + 1 ≤ Γ.length ∧ Γ.length ≤ J.card ∧ Γ.length ≤ Fintype.card V := by
  obtain ⟨hlen, _, _, hch, hlast⟩ := pe_row_opathsN_props hord j (J.card + 1) J i Γ hΓ hiJ
  obtain ⟨p, hp⟩ := pe_row_isChain_walk (i :: Γ.map Prod.snd) hch rfl hlast
  have hplen : p.length = Γ.length := by
    simp only [List.length_cons, List.length_map] at hp
    omega
  have h2m := pe_row_length_ge_of_chordFar hpar hY'X hCF hi hj hij p
  have hcard : J.card ≤ Fintype.card V := card_le_univ J
  exact ⟨by omega, by omega, by omega⟩

/-- Pointwise norm of a complex `opathW` is the product of the norms of the node occupancies. -/
private lemma pe_row_norm_opathW (b : V → ℂ) (Γ : List (Finset V × V)) :
    ‖SCGen.opathW H b Γ‖ = (Γ.map (fun p => ‖SCGen.occf H b p.1 p.2‖)).prod := by
  induction Γ with
  | nil => simp [SCGen.opathW]
  | cons p Γ ih =>
    simp only [SCGen.opathW, List.map_cons, List.prod_cons, norm_mul, norm_neg] at ih ⊢
    rw [ih]

/-- Absolute value of a real `opathW` at nonnegative activities is the product of the occupancies. -/
private lemma pe_row_abs_opathW {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (Γ : List (Finset V × V)) :
    |SCGen.opathW H b Γ| = (Γ.map (fun p => SCGen.occf H b p.1 p.2)).prod := by
  induction Γ with
  | nil => simp [SCGen.opathW]
  | cons p Γ ih =>
    simp only [SCGen.opathW, List.map_cons, List.prod_cons, abs_mul, abs_neg] at ih ⊢
    rw [abs_of_nonneg (pe_row_occ_mem H hb p.1 p.2).1, ih]

/-- Product bound on a list: if `0 ≤ f x ≤ g x * h x` (with `0 ≤ g x, 0 ≤ h x`), then
`(L.map f).prod ≤ (L.map g).prod * (L.map h).prod`. -/
private lemma pe_row_list_prod_le_mul {α : Type*} (f g h : α → ℝ) :
    ∀ L : List α, (∀ x ∈ L, 0 ≤ f x) → (∀ x ∈ L, 0 ≤ g x) → (∀ x ∈ L, 0 ≤ h x) →
      (∀ x ∈ L, f x ≤ g x * h x) →
      (L.map f).prod ≤ (L.map g).prod * (L.map h).prod
  | [], _, _, _, _ => by simp
  | x :: xs, hf, hg, hh, hle => by
    simp only [List.map_cons, List.prod_cons]
    have h1 := hle x List.mem_cons_self
    have h2 := pe_row_list_prod_le_mul f g h xs
      (fun y hy => hf y (List.mem_cons_of_mem x hy))
      (fun y hy => hg y (List.mem_cons_of_mem x hy))
      (fun y hy => hh y (List.mem_cons_of_mem x hy))
      (fun y hy => hle y (List.mem_cons_of_mem x hy))
    have hprod_f : 0 ≤ (xs.map f).prod := List.prod_nonneg fun r hr => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hr
      exact hf y (List.mem_cons_of_mem x hy)
    have hprod_g : 0 ≤ (xs.map g).prod := List.prod_nonneg fun r hr => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hr
      exact hg y (List.mem_cons_of_mem x hy)
    have hprod_h : 0 ≤ (xs.map h).prod := List.prod_nonneg fun r hr => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hr
      exact hh y (List.mem_cons_of_mem x hy)
    have hgh : 0 ≤ g x * h x := mul_nonneg (hg x List.mem_cons_self) (hh x List.mem_cons_self)
    calc f x * (xs.map f).prod
        ≤ (g x * h x) * ((xs.map g).prod * (xs.map h).prod) :=
          mul_le_mul h1 h2 hprod_f hgh
      _ = (g x * (xs.map g).prod) * (h x * (xs.map h).prod) := by ring

/-- Product of `if P x then M else exp(w x)` on a list with at most one `P x` is at most
`M * exp (∑ w)`. -/
private lemma pe_row_seg_factor_prod {α : Type*} (P : α → Prop) [DecidablePred P]
    {M : ℝ} (hM : 1 ≤ M) (w : α → ℝ) (hw : ∀ x, 0 ≤ w x) :
    ∀ L : List α, (L.filter (fun x => decide (P x))).length ≤ 1 →
      (L.map (fun x => if P x then M else Real.exp (w x))).prod ≤
        M * Real.exp ((L.map w).sum) := by
  intro L
  induction L with
  | nil =>
    intro _
    simp only [List.map_nil, List.prod_nil, List.sum_nil, Real.exp_zero, mul_one]
    exact hM
  | cons x xs ih =>
    intro hcnt
    simp only [List.map_cons, List.prod_cons, List.sum_cons, Real.exp_add]
    by_cases hPx : P x
    · rw [if_pos hPx]
      -- None of xs satisfy P!
      have hnone : ∀ y ∈ xs, ¬ P y := by
        intro y hy hPy
        have hlen_f : ((x :: xs).filter (fun z => decide (P z))).length ≥ 2 := by
          simp only [List.filter_cons, decide_eq_true hPx, ↓reduceIte, List.length_cons]
          have hmem_f : y ∈ xs.filter (fun z => decide (P z)) :=
            List.mem_filter.2 ⟨hy, decide_eq_true hPy⟩
          have hpos : 0 < (xs.filter (fun z => decide (P z))).length :=
            List.length_pos_of_mem hmem_f
          omega
        omega
      have hprod_xs : (xs.map (fun y => if P y then M else Real.exp (w y))).prod =
          Real.exp ((xs.map w).sum) := by
        have hcongr : xs.map (fun y => if P y then M else Real.exp (w y)) =
            xs.map (fun y => Real.exp (w y)) :=
          List.map_congr_left fun y hy => if_neg (hnone y hy)
        rw [hcongr]
        clear hcongr hnone hcnt ih
        induction xs with
        | nil => simp
        | cons z zs ihz =>
          simp only [List.map_cons, List.prod_cons, List.sum_cons, Real.exp_add, ihz]
      rw [hprod_xs]
      have h1 : (1 : ℝ) ≤ Real.exp (w x) := Real.one_le_exp (hw x)
      have hpos : 0 ≤ M * Real.exp ((xs.map w).sum) := by positivity
      calc M * Real.exp ((xs.map w).sum)
          = M * (1 * Real.exp ((xs.map w).sum)) := by ring
        _ ≤ M * (Real.exp (w x) * Real.exp ((xs.map w).sum)) := by gcongr
    · rw [if_neg hPx]
      have hcnt' : (xs.filter (fun z => decide (P z))).length ≤ 1 := by
        simp only [List.filter_cons, decide_eq_false hPx, Bool.false_eq_true, ↓reduceIte] at hcnt
        exact hcnt
      have hih := ih hcnt'
      calc Real.exp (w x) * (xs.map (fun y => if P y then M else Real.exp (w y))).prod
          ≤ Real.exp (w x) * (M * Real.exp ((xs.map w).sum)) :=
            mul_le_mul_of_nonneg_left hih (Real.exp_pos _).le
        _ = M * (Real.exp (w x) * Real.exp ((xs.map w).sum)) := by ring

/-- **Claim 1 (complex-to-reference pointwise bound along an ordered path)**. -/
private lemma pe_row_opath_complex_le {d : ℕ} (hd : 2 ≤ d)
    {a : ℝ} (ha : 0 < a) {X Y' Y : Finset V} {par : V → Option V}
    (hpar : IsBFSForest H X par) (hY'Y : Y' ⊆ Y) (hYX : Y ⊆ X)
    {u : V → ℝ} (hAdm : LabelsAdm a X Y' Y u)
    {L L_s8 : ℕ} (hL1 : 1 ≤ L) (hLs8 : L_s8 ≤ L)
    {c_s8 C_s8 : ℝ} (hcs8 : 0 < c_s8) (hCs8 : 0 ≤ C_s8)
    {y : V → ℂ}
    (hS8_at : ∀ T : Finset V, (∀ v ∈ T, v ∉ crowdSet H X par L_s8) →
      (∀ v ∈ T, v ∉ Y' → 0 < extAct d X u v → ∀ k : ℕ, PathFar H T v Y' k →
        ∃ ℓ₁ ℓ₂ : ℂ, ‖ℓ₁‖ ≤ C_s8 * Real.exp (-(c_s8 * k)) ∧
          ‖ℓ₂‖ ≤ C_s8 * Real.exp (-(c_s8 * k)) ∧
          SCGen.occf H (actC d (extAct d X u) Y' y) T v =
            SCGen.occf H (actC d (extAct d X u) Y' (cl u)) T v * Complex.exp ℓ₁ ∧
          SCGen.varf H (actC d (extAct d X u) Y' y) T v =
            SCGen.varf H (actC d (extAct d X u) Y' (cl u)) T v * Complex.exp ℓ₂) ∧
      ∀ v ∈ T, v ∈ Y' →
        ‖SCGen.occf H (actC d (extAct d X u) Y' y) T v‖ ≤
          C_s8 * ‖SCGen.occf H (actC d (extAct d X u) Y' (cl u)) T v‖)
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord)
    {ω : Finset V} {i j : V} (hi : i ∈ Y') (hij : i ≠ j)
    (hiJ : i ∈ jSet H (extAct d X u) (crowdSet H X par L) ω)
    {Γ : List (Finset V × V)}
    (hΓ : Γ ∈ SCGen.opaths ord (jSet H (extAct d X u) (crowdSet H X par L) ω) i j) :
    let M_seg := max C_s8 1 * Real.exp (C_s8 * (2 / (1 - Real.exp (-c_s8))))
    ‖SCGen.opathW H (actC d (extAct d X u) Y' y) Γ‖ ≤
      M_seg ^ 2 * Real.exp ((Real.log M_seg / (L : ℝ)) * (Γ.length : ℝ)) *
        |SCGen.opathW H (extAct d X u) Γ| := by
  intro M_seg
  set b₀ := extAct d X u
  set D := crowdSet H X par L
  set J := jSet H b₀ D ω
  have hY'X : Y' ⊆ X := hY'Y.trans hYX
  have hb₀ : ∀ v, 0 ≤ b₀ v := fun v => (pe_row_extAct_bounds hd ha hY'Y hYX hAdm).1 v |>.1
  have hbu_eq : actC d b₀ Y' (cl u) = fun v => (b₀ v : ℂ) := pe_row_actC_cl_u d X Y' hY'X u
  have hM1 : 1 ≤ M_seg := by
    have hexp_lt : Real.exp (-c_s8) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    have h1 : (1 : ℝ) ≤ max C_s8 1 := le_max_right _ _
    have h2 : (1 : ℝ) ≤ Real.exp (C_s8 * (2 / (1 - Real.exp (-c_s8)))) :=
      Real.one_le_exp (mul_nonneg hCs8 (div_nonneg (by norm_num) (by linarith)))
    nlinarith
  have hlogM0 : 0 ≤ Real.log M_seg := Real.log_nonneg hM1
  obtain ⟨_, hmem, hnd, hch, hlast⟩ := pe_row_opathsN_props hord j (J.card + 1) J i Γ hΓ hiJ
  -- Since i ≠ j, Γ cannot be empty.
  cases Γ with
  | nil =>
    simp only [List.map_nil, List.getLast?_singleton, Option.some.injEq] at hlast
    exact absurd hlast hij
  | cons q qs =>
    set segs := pe_row_splitForestΓ H X par q qs
    have hflat : segs.flatten = q :: qs := pe_row_splitForestΓ_flatten q qs
    -- Step 1: Per-node multiplicative bound via H_s8.
    have hnode : ∀ p ∈ q :: qs,
        ‖SCGen.occf H (actC d b₀ Y' y) p.1 p.2‖ ≤
          (if p.2 ∈ Y' then max C_s8 1
           else Real.exp (C_s8 * Real.exp (-(c_s8 * (depth H X p.2 : ℝ))))) *
          SCGen.occf H b₀ p.1 p.2 := by
      intro p hp
      have hp_in : p.2 ∈ p.1 := (hmem p hp).1
      have hp_sub : p.1 ⊆ J := (hmem p hp).2.trans (erase_subset i J)
      have hp_nc : ∀ v ∈ p.1, v ∉ crowdSet H X par L_s8 := by
        intro v hv
        have hvJ : v ∈ J := hp_sub hv
        unfold J jSet at hvJ
        have hvD : v ∉ D := (mem_filter.1 hvJ).2.1
        exact fun h => hvD (pe_row_crowdSet_mono H X par hLs8 h)
      have hp_bpos : 0 < b₀ p.2 := by
        have hvJ : p.2 ∈ J := hp_sub hp_in
        unfold J jSet at hvJ
        have hne : b₀ p.2 ≠ 0 := (mem_filter.1 hvJ).2.2.1
        exact lt_of_le_of_ne (hb₀ p.2) hne.symm
      have hocc_eq : ‖SCGen.occf H (actC d b₀ Y' (cl u)) p.1 p.2‖ = SCGen.occf H b₀ p.1 p.2 := by
        rw [hbu_eq, pe_row_occf_ofReal, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (pe_row_occ_mem H hb₀ p.1 p.2).1]
      by_cases hpY' : p.2 ∈ Y'
      · rw [if_pos hpY']
        have h1 := (hS8_at p.1 hp_nc).2 p.2 hp_in hpY'
        rw [hocc_eq] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left C_s8 1)
          (pe_row_occ_mem H hb₀ p.1 p.2).1)
      · rw [if_neg hpY']
        obtain ⟨ℓ₁, _, hℓ₁, _, hocc, _⟩ :=
          (hS8_at p.1 hp_nc).1 p.2 hp_in hpY' hp_bpos (depth H X p.2)
            (pe_row_pathFar_depth H X p.1 p.2 hY'X)
        rw [hocc, norm_mul, hocc_eq, Complex.norm_exp, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (pe_row_occ_mem H hb₀ p.1 p.2).1
        exact Real.exp_le_exp.2 ((Complex.re_le_norm ℓ₁).trans hℓ₁)
    -- Step 2: Factor the product along q :: qs and bound each forest segment by M_seg.
    rw [pe_row_norm_opathW, pe_row_abs_opathW hb₀]
    set fac : Finset V × V → ℝ := fun p =>
      if p.2 ∈ Y' then max C_s8 1
      else Real.exp (C_s8 * Real.exp (-(c_s8 * (depth H X p.2 : ℝ))))
    have hfac0 : ∀ p, 0 ≤ fac p := fun p => by
      dsimp only [fac]; split_ifs
      · exact le_trans zero_le_one (le_max_right _ _)
      · exact (Real.exp_pos _).le
    have hprod1 : ((q :: qs).map (fun p => ‖SCGen.occf H (actC d b₀ Y' y) p.1 p.2‖)).prod ≤
        ((q :: qs).map fac).prod * ((q :: qs).map (fun p => SCGen.occf H b₀ p.1 p.2)).prod :=
      pe_row_list_prod_le_mul _ _ _ (q :: qs)
        (fun p _ => norm_nonneg _) (fun p _ => hfac0 p)
        (fun p _ => (pe_row_occ_mem H hb₀ p.1 p.2).1) hnode
    -- Bound ((q :: qs).map fac).prod via the forest-segment decomposition.
    have hroot : ∀ x ∈ q :: qs, Rooted H X x.2 := by
      intro x hx
      -- Walk from i ∈ X along i :: (q :: qs).map Prod.snd to x.2
      have hx_mem : x.2 ∈ i :: (q :: qs).map Prod.snd :=
        List.mem_cons_of_mem i (List.mem_map_of_mem hx)
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hx_mem
      obtain ⟨p, _⟩ := pe_row_isChain_walk_prefix k (i :: (q :: qs).map Prod.snd) i x.2 hch rfl hk
      exact ⟨i, hY'X hi, p.reverse.reachable⟩
    have hch_qs : ((q :: qs).map Prod.snd).IsChain H.Adj := (List.isChain_cons.1 hch).2
    have hnd_qs : ((q :: qs).map Prod.snd).Nodup := (List.nodup_cons.1 hnd).2
    have hseg_bd : ∀ seg ∈ segs, (seg.map fac).prod ≤ M_seg := by
      intro seg hseg
      have hseg_ch : (seg.map Prod.snd).IsChain (fun x y => par x = some y ∨ par y = some x) :=
        pe_row_splitForestΓ_seg_chain q qs hch_qs hroot seg hseg
      have hseg_nd : (seg.map Prod.snd).Nodup := by
        have hfl_map : (segs.map (List.map Prod.snd)).flatten = (q :: qs).map Prod.snd := by
          rw [← List.map_flatten, hflat]
        have hnd_flat : (segs.map (List.map Prod.snd)).flatten.Nodup := hfl_map ▸ hnd_qs
        exact (List.nodup_flatten.1 hnd_flat).1 (seg.map Prod.snd) (List.mem_map_of_mem hseg)
      obtain ⟨hgeom, hcnt⟩ := pe_row_forest_seg_props hpar hY'X hcs8 (seg.map Prod.snd) hseg_nd hseg_ch
      have hcnt_seg : (seg.filter (fun p => decide (p.2 ∈ Y'))).length ≤ 1 := by
        have hmap_f : (seg.filter (fun p => decide (p.2 ∈ Y'))).map Prod.snd =
            (seg.map Prod.snd).filter (fun v => decide (v ∈ Y')) := by
          rw [List.filter_map]; rfl
        have := congrArg List.length hmap_f
        rw [List.length_map] at this
        omega
      have hseg_p := pe_row_seg_factor_prod (fun p : Finset V × V => p.2 ∈ Y')
        (le_max_right C_s8 1)
        (fun p => C_s8 * Real.exp (-(c_s8 * (depth H X p.2 : ℝ))))
        (fun p => mul_nonneg hCs8 (Real.exp_pos _).le) seg hcnt_seg
      have hsum_eq : (seg.map (fun p => C_s8 * Real.exp (-(c_s8 * (depth H X p.2 : ℝ))))).sum =
          C_s8 * ((seg.map Prod.snd).map (fun v => Real.exp (-(c_s8 * (depth H X v : ℝ))))).sum := by
        rw [List.map_map, ← List.sum_map_mul_left]; rfl
      rw [hsum_eq] at hseg_p
      refine hseg_p.trans ?_
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hgeom hCs8))
        (le_trans zero_le_one (le_max_right _ _))
    have hfac_prod : ((q :: qs).map fac).prod ≤ M_seg ^ segs.length := by
      rw [← hflat, List.map_flatten, List.prod_flatten, List.map_map]
      have hkey : ∀ (A : List (List (Finset V × V))),
          (∀ seg ∈ A, (seg.map fac).prod ≤ M_seg) →
          (A.map (List.prod ∘ List.map fac)).prod ≤ M_seg ^ A.length := by
        intro A
        induction A with
        | nil => intro _; simp
        | cons s ss ihA =>
          intro hs
          simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ', Function.comp_apply]
          have h0 : 0 ≤ (ss.map (List.prod ∘ List.map fac)).prod :=
            List.prod_nonneg fun r hr => by
              obtain ⟨seg, _, rfl⟩ := List.mem_map.1 hr
              exact List.prod_nonneg fun t ht => by
                obtain ⟨p, _, rfl⟩ := List.mem_map.1 ht; exact hfac0 p
          exact mul_le_mul (hs s List.mem_cons_self)
            (ihA fun t ht => hs t (List.mem_cons_of_mem s ht)) h0 (by linarith)
      exact hkey segs hseg_bd
    -- Step 3: Bound segs.length = 1 + chordCount ≤ 2 + (q :: qs).length / L.
    have hnc_qs : ∀ v ∈ (q :: qs).map Prod.snd, v ∉ crowdSet H X par L := by
      intro v hv
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hv
      have hpJ : p.2 ∈ J := ((hmem p hp).2.trans (erase_subset i J)) (hmem p hp).1
      unfold J jSet at hpJ
      exact (mem_filter.1 hpJ).2.1
    have hsp := pe_row_chordCount_spacing L ((q :: qs).map Prod.snd).length ((q :: qs).map Prod.snd)
      le_rfl hnd_qs hch_qs hnc_qs
    rw [List.length_map] at hsp
    have hsegs_len : (segs.length : ℝ) ≤ 2 + ((q :: qs).length : ℝ) / (L : ℝ) := by
      rw [pe_row_splitForestΓ_length]
      have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
      have hspR : (pe_row_chordCount H X par ((q :: qs).map Prod.snd) : ℝ) * ((L : ℝ) + 1) ≤
          ((q :: qs).length : ℝ) + (L : ℝ) := by exact_mod_cast hsp
      have hK0 : (0 : ℝ) ≤ (pe_row_chordCount H X par ((q :: qs).map Prod.snd) : ℝ) :=
        Nat.cast_nonneg _
      have hKL : (pe_row_chordCount H X par ((q :: qs).map Prod.snd) : ℝ) * (L : ℝ) ≤
          ((q :: qs).length : ℝ) + (L : ℝ) := by nlinarith
      have hdiv : (pe_row_chordCount H X par ((q :: qs).map Prod.snd) : ℝ) ≤
          ((q :: qs).length : ℝ) / (L : ℝ) + 1 := by
        have h1 : ((q :: qs).length : ℝ) / (L : ℝ) + 1 =
            (((q :: qs).length : ℝ) + (L : ℝ)) / (L : ℝ) := by
          field_simp [hLpos.ne']
        rw [h1, le_div_iff₀ hLpos]
        exact hKL
      push_cast
      linarith
    have hMpow : M_seg ^ segs.length ≤
        M_seg ^ 2 * Real.exp ((Real.log M_seg / (L : ℝ)) * ((q :: qs).length : ℝ)) := by
      have hMpos : 0 < M_seg := by linarith
      have h1 : M_seg ^ segs.length = Real.exp ((segs.length : ℝ) * Real.log M_seg) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hMpos, mul_comm]
      have h2 : M_seg ^ 2 * Real.exp ((Real.log M_seg / (L : ℝ)) * ((q :: qs).length : ℝ)) =
          Real.exp ((2 + ((q :: qs).length : ℝ) / (L : ℝ)) * Real.log M_seg) := by
        have hM2 : M_seg ^ 2 = Real.exp (2 * Real.log M_seg) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hMpos]; push_cast; ring_nf
        rw [hM2, ← Real.exp_add]
        congr 1; ring
      rw [h1, h2]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hsegs_len hlogM0)
    have hprod_occ0 : 0 ≤ ((q :: qs).map (fun p => SCGen.occf H b₀ p.1 p.2)).prod :=
      List.prod_nonneg fun r hr => by
        obtain ⟨p, _, rfl⟩ := List.mem_map.1 hr
        exact (pe_row_occ_mem H hb₀ p.1 p.2).1
    exact hprod1.trans (mul_le_mul_of_nonneg_right (hfac_prod.trans hMpow) hprod_occ0)

end complex_bound

/-! ## Section 4: Fixed-length reference row sum via (C5) and [RPC] -/

section ref_bound

variable {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]

/-- `Walks.greenLen` equals the windowed list sum `Walks.gw` at exact length `k`. -/
private lemma pe_row_greenLen_eq_gw (G : SimpleGraph V) [DecidableRel G.Adj] (d k : ℕ) (x y : V) :
    greenLen G d k x y = Walks.gw G d (· = k) x y := by
  unfold greenLen Walks.gw
  rw [Finset.sum_filter, Finset.sum_filter]
  exact Walks.sum_path_eq_sum_live G (fun n => if n = k then ((d : ℝ)⁻¹) ^ n else 0) x y

/-- Fixed-length version of `SCObs.N.o4_slots_fuel`: ordered paths of length `k < N` match
live slot words of length `k`. -/
private lemma pe_row_opathsN_len_eq_slots {b : V → ℝ} (hb : ∀ v, 0 ≤ b v)
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord) (j : V) {d : ℕ} :
    ∀ (k N : ℕ) (T : Finset V) (i : V), k < N → SCObs.N.o4_slots_Good ord d T i →
      (((SCGen.opathsN ord N T i j).filter (fun Γ => Γ.length = k)).map
          (fun Γ => (Γ.map (fun p => hcOcc H b p.1 p.2)).prod)).sum =
        ∑ f : Fin k → Fin d, SCObs.N.o4_slots_X H b ord T i j f := by
  intro k
  induction k with
  | zero =>
    intro N T i hN _
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    unfold SCGen.opathsN
    by_cases hij : i = j
    · rw [if_pos hij]
      simp [SCObs.N.o4_slots_X, SCObs.N.o4_slots_opHit_nil, hij]
    · rw [if_neg hij]
      have hflt : (((SCGen.kids (T.erase i) (ord T i)).flatMap
          (fun p => (SCGen.opathsN ord N' p.1 p.2 j).map (fun γ => p :: γ))).filter
            (fun Γ => decide (Γ.length = 0))) = [] := by
        rw [List.filter_eq_nil_iff]
        intro Γ hΓ
        rw [List.mem_flatMap] at hΓ
        obtain ⟨p, _, hΓ'⟩ := hΓ
        rw [List.mem_map] at hΓ'
        obtain ⟨γ, _, rfl⟩ := hΓ'
        simp
      rw [hflt]
      simp [SCObs.N.o4_slots_X, SCObs.N.o4_slots_opHit_nil, hij]
  | succ k ih =>
    intro N T i hN hG
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    have hN' : k < N' := by omega
    unfold SCGen.opathsN
    by_cases hij : i = j
    · rw [if_pos hij]
      simp only [List.filter_cons, List.length_nil, Nat.zero_ne_add_one, decide_false,
        Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.map_nil, List.sum_nil]
      symm
      rw [SCObs.N.o4_slots_sum_succ]
      simp_rw [SCObs.N.o4_slots_X_cons]
      refine sum_eq_zero fun s _ => sum_eq_zero fun t _ => ?_
      cases hc : (SCGen.kids (T.erase i) (ord T i))[(s : ℕ)]? with
      | none => rfl
      | some p =>
        simp only [Option.map_some, Option.getD_some]
        have hp : p ∈ SCGen.kids (T.erase i) (ord T i) := List.mem_of_getElem? hc
        have hGp := SCObs.N.o4_slots_good_kid hord hG hp
        have hj : j ∉ p.1 := fun h => (mem_erase.1 ((SCGen.mem_kids hp).1 h)).1 hij.symm
        unfold SCObs.N.o4_slots_X
        rw [if_neg (SCObs.N.o4_slots_not_hit hord hGp.1 hj _), mul_zero]
    · rw [if_neg hij]
      rw [List.filter_flatMap, SCGen.sum_map_flatMap]
      have hmap_lhs : (SCGen.kids (T.erase i) (ord T i)).map
          (fun p => ((((SCGen.opathsN ord N' p.1 p.2 j).map (fun γ => p :: γ)).filter
              (fun Γ => decide (Γ.length = k + 1))).map
              (fun Γ => (Γ.map (fun q => hcOcc H b q.1 q.2)).prod)).sum) =
          (SCGen.kids (T.erase i) (ord T i)).map
          (fun p => (1 - SCGen.vacf H b p.1 p.2) *
              ∑ t : Fin k → Fin d, SCObs.N.o4_slots_X H b ord p.1 p.2 j t) := by
        refine List.map_congr_left fun p hp => ?_
        have hGp := SCObs.N.o4_slots_good_kid hord hG hp
        rw [List.filter_map, List.map_map]
        have hpred : ((fun Γ : List (Finset V × V) => decide (Γ.length = k + 1)) ∘
            (fun γ => p :: γ)) = (fun γ => decide (γ.length = k)) := by
          funext γ; simp
        have hfn : ((fun Γ : List (Finset V × V) => (Γ.map (fun q => hcOcc H b q.1 q.2)).prod) ∘
            (fun γ => p :: γ)) =
            (fun γ => hcOcc H b p.1 p.2 * (γ.map (fun q => hcOcc H b q.1 q.2)).prod) := by
          funext γ; simp
        rw [hpred, hfn, List.sum_map_mul_left, ih N' p.1 p.2 hN' hGp,
          SCObs.N.o4_slots_hcOcc_eq hb hGp.1]
      rw [hmap_lhs]
      rw [SCObs.N.o4_slots_sum_succ]
      simp_rw [SCObs.N.o4_slots_X_cons]
      rw [← SCObs.N.o4_slots_sum_pad _ _ (SCObs.N.o4_slots_good_len hG)]
      refine sum_congr rfl fun s _ => ?_
      cases (SCGen.kids (T.erase i) (ord T i))[(s : ℕ)]? with
      | none => simp
      | some p => simp [Finset.mul_sum]

/-- At every node of the `d`-ary ordered-deletion tree with activities in `[0, λ_c]`,
the angular weights satisfy the `(C5)` `b = 2` row bound `∑ s, d⁻¹ * (opW γ s)^2 ≤ 1`. -/
private lemma pe_row_opW_row_sq_le {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, H.degree v ≤ d + 1)
    {b : V → ℝ} (hb0 : ∀ v, 0 ≤ b v) (hb1 : ∀ v, b v ≤ lamc d)
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord)
    {R : Finset V} {u : V} (hu : u ∈ R) (hlen : (ord R u).length ≤ d) (γ : List (Fin d)) :
    ∑ s : Fin d, (d : ℝ)⁻¹ * (SCObs.opW H b ord R u γ s) ^ (2 : ℝ) ≤ 1 := by
  set z : List (Fin d) → ℝ := SCGen.opZ H b ord R u
  set p : List (Fin d) → ℝ := SCObs.opOcc H b ord R u
  have hlc : 0 < lamc d := lamc_pos hd
  have hz_bd : ∀ δ : List (Fin d), 1 / (1 + lamc d) ≤ z δ ∧ z δ ≤ 1 := fun δ => by
    unfold z SCGen.opZ
    cases SCGen.opState ord (R, u) δ with
    | none => exact ⟨by rw [div_le_one (by linarith)]; linarith, le_rfl⟩
    | some q => exact SCGen.vacf_bounds (G := H) hb0 hb1 q.1 q.2
  have hp_bd : ∀ δ : List (Fin d), 0 ≤ p δ ∧ p δ < 1 := fun δ => by
    have hz := hz_bd δ
    have hpos : (0 : ℝ) < 1 / (1 + lamc d) := by positivity
    unfold p SCObs.opOcc
    exact ⟨by linarith, by linarith⟩
  have hrec := SCGen.opZ_recur (G := H) b hb0 hord R hu γ
    (SCGen.opState_len_le hord hdeg R u hlen γ)
  set lam := SCGen.opAct b ord R u γ
  have hlam0 : 0 ≤ lam := by
    unfold lam SCGen.opAct
    cases SCGen.opState ord (R, u) γ with
    | none => exact le_rfl
    | some q => exact hb0 q.2
  have hlam1 : lam ≤ lamc d := by
    unfold lam SCGen.opAct
    cases SCGen.opState ord (R, u) γ with
    | none => exact hlc.le
    | some q => exact hb1 q.2
  have hU_eq : ∏ s : Fin d, (1 - p (γ ++ [s]))⁻¹ = (∏ s : Fin d, z (γ ++ [s]))⁻¹ := by
    rw [← prod_inv_distrib]
    refine prod_congr rfl fun s _ => ?_
    unfold p SCObs.opOcc; ring
  have hP_pos : 0 < ∏ s : Fin d, z (γ ++ [s]) :=
    prod_pos fun s _ => lt_of_lt_of_le (by positivity) (hz_bd (γ ++ [s])).1
  have hz_pos : 0 < z γ := lt_of_lt_of_le (by positivity) (hz_bd γ).1
  have hp_eq : p γ = lam / ((∏ s : Fin d, (1 - p (γ ++ [s]))⁻¹) + lam) := by
    rw [hU_eq]
    have h1 : 1 / z γ = 1 + lam * ∏ s : Fin d, z (γ ++ [s]) := hrec
    have hden1 : 0 < 1 + lam * ∏ s : Fin d, z (γ ++ [s]) := by positivity
    have hden2 : 0 < (∏ s : Fin d, z (γ ++ [s]))⁻¹ + lam := by positivity
    have hz_eq : z γ = 1 / (1 + lam * ∏ s : Fin d, z (γ ++ [s])) := by
      rw [← h1, one_div_one_div]
    change 1 - z γ = lam / ((∏ s : Fin d, z (γ ++ [s]))⁻¹ + lam)
    rw [hz_eq]
    field_simp [hP_pos.ne', hden1.ne', hden2.ne']
    ring
  have hang := angular_contraction_le hd (fun s => p (γ ++ [s]))
    (fun s => (hp_bd _).1) (fun s => (hp_bd _).2) hlam0 hlam1
  rw [← hp_eq] at hang
  have hd0 : (d : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hsum_eq : ∑ s : Fin d, (d : ℝ)⁻¹ * (SCObs.opW H b ord R u γ s) ^ (2 : ℝ) =
      (d : ℝ) * p γ * ∑ s : Fin d, p (γ ++ [s]) := by
    rw [mul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [Real.rpow_two]
    unfold SCObs.opW
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (hp_bd γ).1 (hp_bd (γ ++ [s])).1)]
    field_simp [hd0]
  rw [hsum_eq]
  exact hang

/-- Single-child fixed-length reference row sum bound by Cauchy–Schwarz (`SCAng.psh` at `b = 2`)
and injection into `greenLen (restr H J)`. -/
private lemma pe_row_kid_len_bound {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, H.degree v ≤ d + 1)
    {b : V → ℝ} (hb0 : ∀ v, 0 ≤ b v) (hb1 : ∀ v, b v ≤ lamc d)
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord)
    {X Y' J R : Finset V} (hY'X : Y' ⊆ X) (hRJ : R ⊆ J) {i u : V} (hu : u ∈ R)
    (hlen : (ord R u).length ≤ d) {k N : ℕ} (hkN : k < N) :
    ∑ j ∈ Y'.erase i, SCGen.occf H b R u *
        (((SCGen.opathsN ord N R u j).filter (fun Γ => Γ.length = k)).map
          (fun Γ => (Γ.map (fun p => hcOcc H b p.1 p.2)).prod)).sum ≤
      Real.sqrt (∑ j ∈ X, greenLen (SCClkRows.restr H J) d k u j) := by
  classical
  have hd0 : 0 < d := by omega
  have hGood : SCObs.N.o4_slots_Good ord d R u :=
    ⟨hu, fun γ q hq => SCGen.opState_len_le hord hdeg R u hlen γ q hq⟩
  -- Step 1: Rewrite each inner sum via slot words of length k.
  have hstep1 : ∑ j ∈ Y'.erase i, SCGen.occf H b R u *
      (((SCGen.opathsN ord N R u j).filter (fun Γ => Γ.length = k)).map
        (fun Γ => (Γ.map (fun p => hcOcc H b p.1 p.2)).prod)).sum =
      ∑ f : Fin k → Fin d, ∑ j ∈ Y'.erase i,
        SCGen.occf H b R u * SCObs.N.o4_slots_X H b ord R u j f := by
    rw [Finset.sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [pe_row_opathsN_len_eq_slots hb0 hord j k N R u hkN hGood, mul_sum]
  rw [hstep1]
  -- Step 2: Collapse the j-sum (each word hits at most one vertex) and bound by pathW.
  set Sk : Finset (Fin k → Fin d) :=
    univ.filter (fun f => ∃ j ∈ Y'.erase i, SCObs.opHit ord R u (List.ofFn f) j)
  set S : Finset (List (Fin d)) := Sk.image List.ofFn with hS
  have hstep2 : ∑ f : Fin k → Fin d, ∑ j ∈ Y'.erase i,
      SCGen.occf H b R u * SCObs.N.o4_slots_X H b ord R u j f ≤
      ∑ σ ∈ S, SCAng.pathW (fun _ _ => (d : ℝ)⁻¹) σ *
        SCAng.pathW (SCObs.opW H b ord R u) σ := by
    have hsum_Sk : ∑ f : Fin k → Fin d, ∑ j ∈ Y'.erase i,
        SCGen.occf H b R u * SCObs.N.o4_slots_X H b ord R u j f =
        ∑ f ∈ Sk, ∑ j ∈ Y'.erase i,
          SCGen.occf H b R u * SCObs.N.o4_slots_X H b ord R u j f := by
      symm
      refine sum_subset (filter_subset _ _) fun f _ hf => ?_
      simp only [Sk, mem_filter, mem_univ, true_and, not_exists, not_and] at hf
      refine sum_eq_zero fun j hj => ?_
      unfold SCObs.N.o4_slots_X
      rw [if_neg (hf j hj), mul_zero]
    rw [hsum_Sk, hS, sum_image (fun f _ g _ h => List.ofFn_inj.1 h)]
    refine sum_le_sum fun f hf => ?_
    simp only [Sk, mem_filter, mem_univ, true_and] at hf
    obtain ⟨j₀, hj₀, hhit₀⟩ := hf
    obtain ⟨q₀, hq₀, hq₀j⟩ := hhit₀
    have huniq : ∑ j ∈ Y'.erase i, SCGen.occf H b R u * SCObs.N.o4_slots_X H b ord R u j f =
        SCGen.occf H b R u *
          ∏ m ∈ range k, SCObs.opOcc H b ord R u ((List.ofFn f).take (m + 1)) := by
      rw [Finset.sum_eq_single j₀]
      · unfold SCObs.N.o4_slots_X
        rw [if_pos ⟨q₀, hq₀, hq₀j⟩]
      · intro j _ hjj₀
        unfold SCObs.N.o4_slots_X
        rw [if_neg]
        · rw [mul_zero]
        · rintro ⟨q, hq, hqj⟩
          rw [hq₀, Option.some.injEq] at hq
          exact hjj₀ (by rw [← hqj, ← hq, hq₀j])
      · intro h; exact absurd hj₀ h
    rw [huniq, SCAng.pathW_const, List.length_ofFn]
    have hang := SCObs.N.o4_sq_angular hd0 (SCObs.opOcc H b ord R u)
      (fun γ => (SCObs.N.o4_sq_opOcc01 (H := H) hb0 ord R u γ).1)
      (fun γ => (SCObs.N.o4_sq_opOcc01 (H := H) hb0 ord R u γ).2)
      (SCObs.opW H b ord R u) (fun _ _ => rfl) (List.ofFn f)
    rw [SCObs.N.o4_sq_opOcc_nil hb0 ord hu, List.length_ofFn] at hang
    exact hang
  -- Step 3: Apply SCAng.psh at b = 2, K = 1 on the prefix-free set S.
  have hPF : SCAng.PrefixFree S := by
    intro a ha b' hb' hpre
    obtain ⟨fa, _, rfl⟩ := mem_image.1 ha
    obtain ⟨fb, _, rfl⟩ := mem_image.1 hb'
    exact hpre.eq_of_length (by simp)
  have hpsh := SCAng.psh (fun _ _ => (d : ℝ)⁻¹) (SCObs.opW H b ord R u)
    (fun _ _ => by positivity) (fun γ s => by unfold SCObs.opW; positivity)
    (b := 2) (K := 1) (by norm_num) le_rfl
    (pe_row_opW_row_sq_le hd hdeg hb0 hb1 hord hu hlen [])
    (fun γ _ => pe_row_opW_row_sq_le hd hdeg hb0 hb1 hord hu hlen γ)
    S hPF
  rw [Real.one_rpow, one_mul, show (1 : ℝ) - (2 : ℝ)⁻¹ = 1 / 2 by norm_num,
    ← Real.sqrt_eq_rpow] at hpsh
  -- Step 4: Bound nominal mass ∑_{σ ∈ S} d^{-k} by ∑_{j ∈ X} greenLen (restr H J) d k u j.
  have hmass : ∑ σ ∈ S, SCAng.pathW (fun _ _ => (d : ℝ)⁻¹) σ ≤
      ∑ j ∈ X, greenLen (SCClkRows.restr H J) d k u j := by
    rw [hS, sum_image (fun f _ g _ h => List.ofFn_inj.1 h)]
    have hsplit : ∑ f ∈ Sk, SCAng.pathW (fun _ _ => (d : ℝ)⁻¹) (List.ofFn f) =
        ∑ j ∈ Y'.erase i, ∑ f ∈ Sk.filter (fun f => SCObs.opHit ord R u (List.ofFn f) j),
          ((d : ℝ)⁻¹) ^ k := by
      have h1 : ∀ j ∈ Y'.erase i,
          ∑ f ∈ Sk.filter (fun f => SCObs.opHit ord R u (List.ofFn f) j), ((d : ℝ)⁻¹) ^ k =
          ∑ f ∈ Sk, if SCObs.opHit ord R u (List.ofFn f) j then ((d : ℝ)⁻¹) ^ k else 0 :=
        fun j _ => Finset.sum_filter _ _
      rw [sum_congr rfl h1, Finset.sum_comm]
      refine sum_congr rfl fun f hf => ?_
      rw [SCAng.pathW_const, List.length_ofFn]
      simp only [Sk, mem_filter, mem_univ, true_and] at hf
      obtain ⟨j₀, hj₀, q₀, hq₀, hq₀j⟩ := hf
      rw [Finset.sum_eq_single j₀]
      · rw [if_pos ⟨q₀, hq₀, hq₀j⟩]
      · intro j _ hjj₀
        rw [if_neg]
        rintro ⟨q, hq, hqj⟩
        rw [hq₀, Option.some.injEq] at hq
        exact hjj₀ (by rw [← hqj, ← hq, hq₀j])
      · intro h; exact absurd hj₀ h
    rw [hsplit]
    have hsubX : Y'.erase i ⊆ X := (erase_subset i Y').trans hY'X
    refine le_trans (sum_le_sum fun j _ => ?_)
      (sum_le_sum_of_subset_of_nonneg hsubX fun j _ _ => by
        rw [pe_row_greenLen_eq_gw]; exact Walks.gw_nonneg d (· = k) u j)
    rw [pe_row_greenLen_eq_gw]
    unfold Walks.gw
    refine Walks.sum_le_of_inj (fun f => SCObs.opPath ord R u (List.ofFn f))
      (fun l _ => Walks.wd_nonneg d l) ?_ ?_ ?_
    · intro f hf
      rw [mem_filter] at hf
      obtain ⟨q, hq, hqj⟩ := hf.2
      obtain ⟨hnd, hch, hlast, _⟩ := SCObs.N.o4_inj_inv hord R u (List.ofFn f) q hq
      have hmem_J : ∀ v ∈ SCObs.opPath ord R u (List.ofFn f), v ∈ J := fun v hv =>
        hRJ (SCObs.N.o4_sq_opPath_mem hord hu _ v hv)
      have hch_J : (SCObs.opPath ord R u (List.ofFn f)).IsChain (SCClkRows.restr H J).Adj := by
        have hlift : ∀ (L : List V), L.IsChain H.Adj → (∀ v ∈ L, v ∈ J) →
            L.IsChain (SCClkRows.restr H J).Adj := by
          intro L
          induction L with
          | nil => intro _ _; exact List.isChain_nil
          | cons a rest ihL =>
            cases rest with
            | nil => intro _ _; exact List.isChain_singleton a
            | cons b rest' =>
              intro hc hm
              have ⟨hab, hc'⟩ := List.isChain_cons_cons.1 hc
              exact List.isChain_cons_cons.2
                ⟨⟨hab, hm a List.mem_cons_self, hm b (List.mem_cons_of_mem a List.mem_cons_self)⟩,
                  ihL hc' (fun v hv => hm v (List.mem_cons_of_mem a hv))⟩
        exact hlift _ hch hmem_J
      rw [mem_filter, Walks.mem_pl]
      refine ⟨⟨SCObs.N.o4_inj_head ord R u _, by rw [hlast, hqj], hnd, hch_J⟩, ?_⟩
      rw [SCObs.N.o4_inj_length, List.length_ofFn, Nat.add_sub_cancel]
    · intro f hf g hg hfg
      rw [mem_filter] at hf hg
      obtain ⟨qf, hqf, _⟩ := hf.2
      obtain ⟨qg, hqg, _⟩ := hg.2
      exact List.ofFn_inj.1 (SCObs.N.o4_inj_injective hord R u (List.ofFn f) (List.ofFn g)
        (by rw [hqf]; rfl) (by rw [hqg]; rfl) hfg)
    · intro f _
      unfold Walks.wd
      rw [SCObs.N.o4_inj_length, List.length_ofFn, Nat.add_sub_cancel]
  exact hstep2.trans (hpsh.trans (Real.sqrt_le_sqrt hmass))

/-- **Claim 3 (reference row sum at fixed length `l = k + 1`)** from `(C5)` and `[RPC]`. -/
private lemma pe_row_ref_len_bound {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, H.degree v ≤ d + 1)
    {X Y' J : Finset V} (hY'X : Y' ⊆ X) {b : V → ℝ} (hb0 : ∀ v, 0 ≤ b v) (hb1 : ∀ v, b v ≤ lamc d)
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord)
    {C_rpc : ℝ} (hCrpc0 : 0 ≤ C_rpc)
    (hRPC : ∀ (v : V) (l : ℕ), ∑ j ∈ X, greenLen (SCClkRows.restr H J) d l v j ≤
      C_rpc * ((d : ℝ) ^ (-(3 / 10 : ℝ))) ^ l)
    {i : V} (hiJ : i ∈ J) (k : ℕ) :
    let c_ref := (3 / 20 : ℝ) * Real.log (d : ℝ)
    ∑ j ∈ Y'.erase i, SCGen.occf H b J i *
        (((SCGen.opaths ord J i j).filter (fun Γ => Γ.length = k + 1)).map
          (fun Γ => |SCGen.opathW H b Γ|)).sum ≤
      ((d : ℝ) + 1) * Real.sqrt C_rpc * Real.exp c_ref * Real.exp (-(c_ref * ((k + 1 : ℕ) : ℝ))) := by
  intro c_ref
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  by_cases hk : k < J.card
  · -- Expand one step of opaths = opathsN (J.card + 1) at i ≠ j.
    have hstep : ∀ j ∈ Y'.erase i, SCGen.occf H b J i *
        (((SCGen.opaths ord J i j).filter (fun Γ => Γ.length = k + 1)).map
          (fun Γ => |SCGen.opathW H b Γ|)).sum ≤
        ((SCGen.kids (J.erase i) (ord J i)).map (fun p =>
          SCGen.occf H b p.1 p.2 *
            (((SCGen.opathsN ord J.card p.1 p.2 j).filter (fun γ => γ.length = k)).map
              (fun γ => (γ.map (fun q => hcOcc H b q.1 q.2)).prod)).sum)).sum := by
      intro j hj
      have hij : i ≠ j := (mem_erase.1 hj).1.symm
      have hocc1 : SCGen.occf H b J i ≤ 1 := (pe_row_occ_mem H hb0 J i).2
      have hsum0 : 0 ≤ (((SCGen.opaths ord J i j).filter (fun Γ => Γ.length = k + 1)).map
          (fun Γ => |SCGen.opathW H b Γ|)).sum :=
        List.sum_nonneg fun r hr => by
          obtain ⟨Γ, _, rfl⟩ := List.mem_map.1 hr; exact abs_nonneg _
      refine (mul_le_of_le_one_left hsum0 hocc1).trans (le_of_eq ?_)
      have hop : SCGen.opaths ord J i j =
          (SCGen.kids (J.erase i) (ord J i)).flatMap
            (fun p => (SCGen.opathsN ord J.card p.1 p.2 j).map (fun γ => p :: γ)) := by
        change (if i = j then [[]] else _) = _
        rw [if_neg hij]
      rw [hop, List.filter_flatMap, SCGen.sum_map_flatMap]
      congr 1
      refine List.map_congr_left fun p _ => ?_
      rw [List.filter_map, List.map_map]
      have hpred : ((fun Γ : List (Finset V × V) => decide (Γ.length = k + 1)) ∘
          (fun γ => p :: γ)) = (fun γ => decide (γ.length = k)) := by
        funext γ; simp
      have hfn : ((fun Γ : List (Finset V × V) => |SCGen.opathW H b Γ|) ∘ (fun γ => p :: γ)) =
          (fun γ => SCGen.occf H b p.1 p.2 *
            (γ.map (fun q => hcOcc H b q.1 q.2)).prod) := by
        funext γ
        rw [Function.comp_apply, pe_row_abs_opathW hb0, List.map_cons, List.prod_cons]
        congr 1
        refine congrArg List.prod (List.map_congr_left fun q _ => ?_)
        exact SCGen.occf_eq_hcOcc (G := H) b q.1 q.2
      rw [hpred, hfn, List.sum_map_mul_left]
    have hsum_swap : ∀ (L : List (Finset V × V)) (g : Finset V × V → V → ℝ),
        ∑ j ∈ Y'.erase i, (L.map (fun p => g p j)).sum =
        (L.map (fun p => ∑ j ∈ Y'.erase i, g p j)).sum := by
      intro L g
      induction L with
      | nil => simp
      | cons p ps ihL =>
        simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ihL]
    have hbound_kids : ∑ j ∈ Y'.erase i, SCGen.occf H b J i *
        (((SCGen.opaths ord J i j).filter (fun Γ => Γ.length = k + 1)).map
          (fun Γ => |SCGen.opathW H b Γ|)).sum ≤
        ((SCGen.kids (J.erase i) (ord J i)).map (fun p =>
          Real.sqrt (C_rpc * ((d : ℝ) ^ (-(3 / 10 : ℝ))) ^ k))).sum := by
      refine (sum_le_sum hstep).trans ?_
      rw [hsum_swap]
      refine List.sum_le_sum fun p hp => ?_
      have hp1 := (SCGen.mem_kids hp).1
      have hp2 := (SCGen.mem_kids hp).2
      have hroot : p.2 ∈ p.1 := SCGen.kids_root_mem (fun x hx => by
          have := ((hord J i).2 x).1 hx
          exact mem_erase.2 ⟨this.2.1, this.1⟩) (hord J i).1 hp
      have hadj : H.Adj i p.2 := (((hord J i).2 p.2).1 hp2).2.2
      have hlen_p : (ord p.1 p.2).length ≤ d := by
        have hrp : i ∉ p.1 := fun h => (mem_erase.1 (hp1 h)).1 rfl
        rw [← List.toFinset_card_of_nodup (hord p.1 p.2).1]
        have hs : (ord p.1 p.2).toFinset ⊆ (H.neighborFinset p.2).erase i := by
          intro x hx
          rw [List.mem_toFinset, (hord p.1 p.2).2 x] at hx
          exact mem_erase.2 ⟨fun h => hrp (h ▸ hx.1), (H.mem_neighborFinset _ _).2 hx.2.2⟩
        have hc := card_le_card hs
        rw [card_erase_of_mem ((H.mem_neighborFinset _ _).2 hadj.symm),
          H.card_neighborFinset_eq_degree] at hc
        have := hdeg p.2
        omega
      exact (pe_row_kid_len_bound hd hdeg hb0 hb1 hord hY'X
        (hp1.trans (erase_subset i J)) hroot hlen_p hk).trans (Real.sqrt_le_sqrt (hRPC p.2 k))
    have hkids_len : ((SCGen.kids (J.erase i) (ord J i)).length : ℝ) ≤ (d : ℝ) + 1 := by
      rw [SCGen.length_kids, ← List.toFinset_card_of_nodup (hord J i).1]
      have hs : (ord J i).toFinset ⊆ H.neighborFinset i := by
        intro x hx
        rw [List.mem_toFinset, (hord J i).2 x] at hx
        exact (H.mem_neighborFinset _ _).2 hx.2.2
      have hc : (ord J i).toFinset.card ≤ d + 1 :=
        (card_le_card hs).trans (by rw [H.card_neighborFinset_eq_degree]; exact hdeg i)
      exact_mod_cast hc
    have hconst_sum : ((SCGen.kids (J.erase i) (ord J i)).map
        (fun _ => Real.sqrt (C_rpc * ((d : ℝ) ^ (-(3 / 10 : ℝ))) ^ k))).sum =
        ((SCGen.kids (J.erase i) (ord J i)).length : ℝ) *
          Real.sqrt (C_rpc * ((d : ℝ) ^ (-(3 / 10 : ℝ))) ^ k) := by
      rw [List.map_const', List.sum_replicate, nsmul_eq_mul]
    have hsqrt_eq : Real.sqrt (C_rpc * ((d : ℝ) ^ (-(3 / 10 : ℝ))) ^ k) =
        Real.sqrt C_rpc * Real.exp c_ref * Real.exp (-(c_ref * ((k + 1 : ℕ) : ℝ))) := by
      rw [Real.sqrt_mul hCrpc0]
      have hpow : ((d : ℝ) ^ (-(3 / 10 : ℝ))) ^ k =
          Real.exp (-(2 * c_ref * (k : ℝ))) := by
        rw [Real.rpow_def_of_pos hd_pos, ← Real.exp_nat_mul]
        congr 1; dsimp only [c_ref]; ring
      rw [hpow, Real.sqrt_eq_rpow (Real.exp _), ← Real.exp_mul, mul_assoc (Real.sqrt C_rpc),
        ← Real.exp_add]
      congr 2; push_cast; ring
    refine hbound_kids.trans ?_
    rw [hconst_sum, hsqrt_eq]
    have hrhs0 : 0 ≤ Real.sqrt C_rpc * Real.exp c_ref * Real.exp (-(c_ref * ((k + 1 : ℕ) : ℝ))) :=
      by positivity
    calc ((SCGen.kids (J.erase i) (ord J i)).length : ℝ) *
          (Real.sqrt C_rpc * Real.exp c_ref * Real.exp (-(c_ref * ((k + 1 : ℕ) : ℝ))))
        ≤ ((d : ℝ) + 1) *
          (Real.sqrt C_rpc * Real.exp c_ref * Real.exp (-(c_ref * ((k + 1 : ℕ) : ℝ)))) :=
          mul_le_mul_of_nonneg_right hkids_len hrhs0
      _ = _ := by ring
  · -- k ≥ J.card: no path in opaths ord J i j has length k + 1.
    have hzero : ∑ j ∈ Y'.erase i, SCGen.occf H b J i *
        (((SCGen.opaths ord J i j).filter (fun Γ => Γ.length = k + 1)).map
          (fun Γ => |SCGen.opathW H b Γ|)).sum = 0 := by
      refine sum_eq_zero fun j _ => ?_
      have hflt : (SCGen.opaths ord J i j).filter (fun Γ => decide (Γ.length = k + 1)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro Γ hΓ
        have hlen := (pe_row_opathsN_props hord j (J.card + 1) J i Γ hΓ hiJ).1
        simp only [decide_eq_true_eq]
        omega
      rw [hflt, List.map_nil, List.sum_nil, mul_zero]
    rw [hzero]
    positivity

/-- Partition a list sum by length over any finset `S` covering all lengths in the list. -/
private lemma pe_row_list_sum_by_length {α : Type*} (L : List α) (len : α → ℕ) (g : α → ℝ)
    (S : Finset ℕ) (hS : ∀ x ∈ L, len x ∈ S) :
    (L.map g).sum = ∑ l ∈ S, ((L.filter (fun x => decide (len x = l))).map g).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    have hxS : len x ∈ S := hS x List.mem_cons_self
    have hxsS : ∀ y ∈ xs, len y ∈ S := fun y hy => hS y (List.mem_cons_of_mem x hy)
    simp only [List.map_cons, List.sum_cons, ih hxsS]
    have hsplit : ∀ l ∈ S,
        (((x :: xs).filter (fun y => decide (len y = l))).map g).sum =
        (if len x = l then g x else 0) +
          ((xs.filter (fun y => decide (len y = l))).map g).sum := by
      intro l _
      by_cases h : len x = l
      · simp [h]
      · simp [h]
    rw [sum_congr rfl hsplit, sum_add_distrib, Finset.sum_ite_eq S (len x) (fun _ => g x),
      if_pos hxS]

end ref_bound

/-! ## Section 5: Main theorem `[PE-ROW]` -/

/-- **[PE-ROW]** (`proof/sparse.md:249-253`, `SCSparseDefsNodes.lean:214`): exponential row decay
of `‖hessLog F_ω i j y‖` under `ChordFar m`, from `[HESS-COV]`, `[RPC]`, `[S8]`, `[ZF]`. -/
theorem pe_row_proof {d : ℕ} (hd : 2 ≤ d)
    (H_hess_cov : HessCovStmt d)
    (H_root_paths : RPCStmt d)
    (H_s8_decay : S8Stmt d)
    (H_zf_near : ZFStmt d) :
    PERowStmt d := by
  intro a ha
  obtain ⟨L_rpc, C_rpc, hCrpc0, hRPC⟩ := H_root_paths
  obtain ⟨L_zf, hZF_all⟩ := H_zf_near 1 zero_lt_one
  obtain ⟨τ_zf, hτzf, hZF⟩ := hZF_all L_zf le_rfl
  obtain ⟨L_s8, hS8_all⟩ := H_s8_decay a ha
  obtain ⟨τ_s8, c_s8, C_s8, hτs8, hcs8, hCs8, hS8⟩ := hS8_all L_s8 le_rfl
  -- Fixed (d, a)-constants independent of L.
  have hd_gt1 : (1 : ℝ) < (d : ℝ) := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hlogd_pos : 0 < Real.log (d : ℝ) := Real.log_pos hd_gt1
  set c_ref : ℝ := (3 / 20 : ℝ) * Real.log (d : ℝ)
  have hcref_pos : 0 < c_ref := by positivity
  set M_seg : ℝ := max C_s8 1 * Real.exp (C_s8 * (2 / (1 - Real.exp (-c_s8))))
  have h1m_s8 : 0 < 1 - Real.exp (-c_s8) := by
    linarith [Real.exp_lt_one_iff.2 (by linarith : -c_s8 < 0)]
  have hM1 : 1 ≤ M_seg := by
    have h1 : (1 : ℝ) ≤ max C_s8 1 := le_max_right _ _
    have h2 : (1 : ℝ) ≤ Real.exp (C_s8 * (2 / (1 - Real.exp (-c_s8)))) :=
      Real.one_le_exp (mul_nonneg hCs8 (div_nonneg (by norm_num) h1m_s8.le))
    nlinarith
  have hlogM0 : 0 ≤ Real.log M_seg := Real.log_nonneg hM1
  set L_rate : ℕ := Nat.ceil (2 * Real.log M_seg / c_ref) + 1
  set L₀ : ℕ := max (max L_rpc L_zf) (max L_s8 L_rate)
  refine ⟨L₀, fun L hL => ?_⟩
  have hL_rpc : L_rpc ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans hL)
  have hL_zf : L_zf ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans hL)
  have hL_s8 : L_s8 ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hL_rate : L_rate ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
  have hL1 : 1 ≤ L := le_trans (Nat.le_add_left 1 _) hL_rate
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hrate_le : Real.log M_seg / (L : ℝ) ≤ c_ref / 2 := by
    have hceil : 2 * Real.log M_seg / c_ref ≤ (L : ℝ) := by
      have h1 : 2 * Real.log M_seg / c_ref ≤ (Nat.ceil (2 * Real.log M_seg / c_ref) : ℝ) :=
        Nat.le_ceil _
      have h2 : (Nat.ceil (2 * Real.log M_seg / c_ref) : ℝ) ≤ (L : ℝ) := by
        exact_mod_cast (le_trans (Nat.le_succ _) hL_rate)
      exact h1.trans h2
    rw [div_le_iff₀ hLpos]
    rw [div_le_iff₀ hcref_pos] at hceil
    linarith
  set τ : ℝ := min (1 / 2) (min τ_zf τ_s8)
  have hτ_pos : 0 < τ := lt_min (by norm_num) (lt_min hτzf hτs8)
  have hτ_half : τ ≤ 1 / 2 := min_le_left _ _
  have hτ_zf : τ ≤ τ_zf := (min_le_right _ _).trans (min_le_left _ _)
  have hτ_s8 : τ ≤ τ_s8 := (min_le_right _ _).trans (min_le_right _ _)
  set c : ℝ := c_ref / 2
  have hc_pos : 0 < c := by positivity
  have h1m_c : 0 < 1 - Real.exp (-c) := by
    linarith [Real.exp_lt_one_iff.2 (by linarith : -c < 0)]
  set C : ℝ := (1 / a + 1) ^ 2 * Real.exp C_s8 * M_seg ^ 2 *
    (((d : ℝ) + 1) * Real.sqrt C_rpc * Real.exp c_ref) / (1 - Real.exp (-c))
  have hC0 : 0 ≤ C := by positivity
  refine ⟨τ, c, C, hτ_pos, hc_pos, hC0, ?_⟩
  intro V _ _ H _ X par hdeg hpar Y' Y hY'Y hYX hFar u hAdm ω m hCF
  set b₀ : V → ℝ := extAct d X u
  set D : Finset V := crowdSet H X par L
  set J : Finset V := jSet H b₀ D ω
  set ord : Finset V → V → List V := fun T v => ((T.erase v).filter (H.Adj v)).toList
  have hord : SCGen.IsSlotOrder H ord := SCGen.isSlotOrder_canon
  have hY'X : Y' ⊆ X := hY'Y.trans hYX
  have hb₀_bd := (pe_row_extAct_bounds hd ha hY'Y hYX hAdm).1
  have hb₀_0 : ∀ v, 0 ≤ b₀ v := fun v => (hb₀_bd v).1
  have hb₀_1 : ∀ v, b₀ v ≤ lamc d := fun v => (hb₀_bd v).2
  have hY'J : ∀ i ∈ Y', i ∈ J := pe_row_mem_jSet hd ha hY'Y hYX hFar hAdm
  have hJ_nc : ∀ v ∈ J, v ∉ D := fun v hv => (mem_filter.1 hv).2.1
  have hJ_nc_zf : ∀ v ∈ J, v ∉ crowdSet H X par L_zf := fun v hv h =>
    hJ_nc v hv (pe_row_crowdSet_mono H X par hL_zf h)
  have hJ_nc_s8 : ∀ v ∈ J, v ∉ crowdSet H X par L_s8 := fun v hv h =>
    hJ_nc v hv (pe_row_crowdSet_mono H X par hL_s8 h)
  -- Define the y-independent dominating matrix Rw.
  let Rw : V → V → ℝ := fun i j =>
    (1 / a + 1) ^ 2 * Real.exp C_s8 * M_seg ^ 2 * SCGen.occf H b₀ J i *
      ((SCGen.opaths ord J i j).map (fun Γ =>
        Real.exp ((Real.log M_seg / (L : ℝ)) * (Γ.length : ℝ)) *
          |SCGen.opathW H b₀ Γ|)).sum
  refine ⟨Rw, ?_, ?_, ?_⟩
  · -- Nonnegativity of Rw.
    intro i j
    dsimp only [Rw]
    have hocc0 : 0 ≤ SCGen.occf H b₀ J i := (pe_row_occ_mem H hb₀_0 J i).1
    have hsum0 : 0 ≤ ((SCGen.opaths ord J i j).map (fun Γ =>
        Real.exp ((Real.log M_seg / (L : ℝ)) * (Γ.length : ℝ)) *
          |SCGen.opathW H b₀ Γ|)).sum :=
      List.sum_nonneg fun r hr => by
        obtain ⟨Γ, _, rfl⟩ := List.mem_map.1 hr
        positivity
    positivity
  · -- Pointwise domination of ‖hessLog F_ω i j y‖ by Rw i j.
    intro i hi j hj hij y hy hyi hyj
    have hy_zf : InDom τ_zf Y' y := pe_row_inDom_mono hτ_zf subset_rfl hy
    have hy_s8 : InDom τ_s8 Y' y := pe_row_inDom_mono hτ_s8 subset_rfl hy
    have hZ_ne : ∀ R ⊆ J, SCGen.Zf H (actC d b₀ Y' y) R ≠ 0 :=
      (hZF V H X par hdeg hpar J hJ_nc_zf b₀ hb₀_bd Y' hY'X y hy_zf).1
    have hell_ne : ∀ k ∈ Y', ellC d (y k) false ≠ 0 := fun k hk =>
      pe_row_ellC_false_ne_zero hd hτ_half (hy k hk)
    have hui_lt1 : u i < 1 := by linarith [(hAdm.1 i hi).2]
    have huj_lt1 : u j < 1 := by linarith [(hAdm.1 j hj).2]
    have hyi_ne1 : y i ≠ 1 := by
      rw [hyi, cl]
      exact_mod_cast hui_lt1.ne
    have hyj_ne1 : y j ≠ 1 := by
      rw [hyj, cl]
      exact_mod_cast huj_lt1.ne
    have hhess := H_hess_cov V H X u Y' D ω
      (fun k hk => ⟨hY'X hk, (hAdm.1 k hk).1, by linarith [(hAdm.1 k hk).2]⟩)
      hb₀_0 hY'J y hell_ne (hZ_ne J subset_rfl) i hi j hj hij hyi_ne1 hyj_ne1
    have hact_eq : actLab X d u Y' y = actC d b₀ Y' y := rfl
    rw [hhess, hact_eq, SCGen.op_cov (actC d b₀ Y' y) hord (hY'J i hi) j hZ_ne]
    -- Bound ‖kappaC (y i) * kappaC (y j)‖ ≤ (1/a + 1)^2.
    have hkap : ‖kappaC d (y i) * kappaC d (y j)‖ ≤ (1 / a + 1) ^ 2 := by
      rw [norm_mul, hyi, hyj, cl, cl, sq]
      exact mul_le_mul
        (pe_row_norm_kappaC_le hd ha (hAdm.1 i hi).1 (hAdm.1 i hi).2)
        (pe_row_norm_kappaC_le hd ha (hAdm.1 j hj).1 (hAdm.1 j hj).2)
        (norm_nonneg _) (by positivity)
    -- Bound ‖varf H (actC d b₀ Y' y) J i‖ ≤ exp C_s8 * occf H b₀ J i via S8 at Ch = Y'.erase i.
    have hvar : ‖SCGen.varf H (actC d b₀ Y' y) J i‖ ≤ Real.exp C_s8 * SCGen.occf H b₀ J i := by
      have hact_er := pe_row_actC_erase d X Y' hY'X u y hi hyi
      have hS8_er := hS8 V H X par hdeg hpar J hJ_nc_s8 b₀ hb₀_bd (Y'.erase i)
        ((erase_subset i Y').trans hY'X) u (fun k hk => hAdm.1 k (mem_of_mem_erase hk)) y
        (pe_row_inDom_mono hτ_s8 (erase_subset i Y') hy)
      have hb₀i_pos : 0 < b₀ i := (pe_row_extAct_bounds hd ha hY'Y hYX hAdm).2 i hi
      obtain ⟨_, ℓ₂, _, hℓ₂, _, hvar_eq⟩ :=
        hS8_er.1 i (hY'J i hi) (notMem_erase i Y') hb₀i_pos 0 (fun _ _ _ _ _ => Nat.zero_le _)
      rw [hact_er, hvar_eq, pe_row_actC_cl_u d X (Y'.erase i) ((erase_subset i Y').trans hY'X) u,
        pe_row_varf_ofReal, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
        mul_comm]
      have hocc_bd := pe_row_occ_mem H hb₀_0 J i
      have hvar_bd : |SCGen.varf H b₀ J i| ≤ SCGen.occf H b₀ J i := by
        unfold SCGen.varf
        rw [abs_of_nonneg (mul_nonneg hocc_bd.1 (by linarith))]
        nlinarith [hocc_bd.1, hocc_bd.2]
      have hexp_bd : Real.exp ℓ₂.re ≤ Real.exp C_s8 := by
        refine Real.exp_le_exp.2 ((Complex.re_le_norm ℓ₂).trans ?_)
        simpa using hℓ₂
      exact mul_le_mul hexp_bd hvar_bd (abs_nonneg _) (Real.exp_pos _).le
    -- Bound the path sum termwise via Claim 1.
    have hpath_sum : ‖((SCGen.opaths ord J i j).map (SCGen.opathW H (actC d b₀ Y' y))).sum‖ ≤
        M_seg ^ 2 * ((SCGen.opaths ord J i j).map (fun Γ =>
          Real.exp ((Real.log M_seg / (L : ℝ)) * (Γ.length : ℝ)) *
            |SCGen.opathW H b₀ Γ|)).sum := by
      have htri : ∀ (L' : List (List (Finset V × V))) (f : List (Finset V × V) → ℂ),
          ‖(L'.map f).sum‖ ≤ (L'.map (fun x => ‖f x‖)).sum := by
        intro L' f
        induction L' with
        | nil => simp
        | cons x xs ihL =>
          simp only [List.map_cons, List.sum_cons]
          exact (norm_add_le _ _).trans (add_le_add le_rfl ihL)
      refine (htri _ _).trans ?_
      rw [← List.sum_map_mul_left]
      refine List.sum_le_sum fun Γ hΓ => ?_
      have hS8_inst : ∀ T : Finset V, (∀ v ∈ T, v ∉ crowdSet H X par L_s8) →
          (∀ v ∈ T, v ∉ Y' → 0 < b₀ v → ∀ k : ℕ, PathFar H T v Y' k →
            ∃ ℓ₁ ℓ₂ : ℂ, ‖ℓ₁‖ ≤ C_s8 * Real.exp (-(c_s8 * k)) ∧
              ‖ℓ₂‖ ≤ C_s8 * Real.exp (-(c_s8 * k)) ∧
              SCGen.occf H (actC d b₀ Y' y) T v =
                SCGen.occf H (actC d b₀ Y' (cl u)) T v * Complex.exp ℓ₁ ∧
              SCGen.varf H (actC d b₀ Y' y) T v =
                SCGen.varf H (actC d b₀ Y' (cl u)) T v * Complex.exp ℓ₂) ∧
          ∀ v ∈ T, v ∈ Y' →
            ‖SCGen.occf H (actC d b₀ Y' y) T v‖ ≤
              C_s8 * ‖SCGen.occf H (actC d b₀ Y' (cl u)) T v‖ := fun T hT =>
        hS8 V H X par hdeg hpar T hT b₀ hb₀_bd Y' hY'X u hAdm.1 y hy_s8
      have hcl := pe_row_opath_complex_le hd ha hpar hY'Y hYX hAdm hL1 hL_s8 hcs8 hCs8
        hS8_inst hord hi hij (hY'J i hi) hΓ
      simpa [mul_assoc] using hcl
    -- Combine the three bounds.
    rw [norm_mul, norm_mul (SCGen.varf _ _ _ _), ← mul_assoc]
    dsimp only [Rw]
    have h12 : ‖kappaC d (y i) * kappaC d (y j)‖ * ‖SCGen.varf H (actC d b₀ Y' y) J i‖ ≤
        (1 / a + 1) ^ 2 * (Real.exp C_s8 * SCGen.occf H b₀ J i) :=
      mul_le_mul hkap hvar (norm_nonneg _) (by positivity)
    have h3 : 0 ≤ (1 / a + 1) ^ 2 * (Real.exp C_s8 * SCGen.occf H b₀ J i) := by
      have := (pe_row_occ_mem H hb₀_0 J i).1; positivity
    calc ‖kappaC d (y i) * kappaC d (y j)‖ * ‖SCGen.varf H (actC d b₀ Y' y) J i‖ *
            ‖((SCGen.opaths ord J i j).map (SCGen.opathW H (actC d b₀ Y' y))).sum‖
        ≤ ((1 / a + 1) ^ 2 * (Real.exp C_s8 * SCGen.occf H b₀ J i)) *
            (M_seg ^ 2 * ((SCGen.opaths ord J i j).map (fun Γ =>
              Real.exp ((Real.log M_seg / (L : ℝ)) * (Γ.length : ℝ)) *
                |SCGen.opathW H b₀ Γ|)).sum) :=
          mul_le_mul h12 hpath_sum (norm_nonneg _) h3
      _ = _ := by ring
  · -- Row sum bound ≤ C * exp(-(c * m)).
    intro i hi
    set K_pre : ℝ := (1 / a + 1) ^ 2 * Real.exp C_s8 * M_seg ^ 2
    have hKpre0 : 0 ≤ K_pre := by positivity
    set Slen : Finset ℕ := (range (Fintype.card V + 1)).filter (fun l => 1 ≤ l ∧ m ≤ l)
    have hdecomp : ∑ j ∈ Y'.erase i, Rw i j =
        K_pre * ∑ l ∈ Slen, Real.exp ((Real.log M_seg / (L : ℝ)) * (l : ℝ)) *
          ∑ j ∈ Y'.erase i, SCGen.occf H b₀ J i *
            (((SCGen.opaths ord J i j).filter (fun Γ => Γ.length = l)).map
              (fun Γ => |SCGen.opathW H b₀ Γ|)).sum := by
      have h1 : ∀ j ∈ Y'.erase i, Rw i j = K_pre * ∑ l ∈ Slen,
          Real.exp ((Real.log M_seg / (L : ℝ)) * (l : ℝ)) *
            (SCGen.occf H b₀ J i *
              (((SCGen.opaths ord J i j).filter (fun Γ => Γ.length = l)).map
                (fun Γ => |SCGen.opathW H b₀ Γ|)).sum) := by
        intro j hj
        have hjY' : j ∈ Y' := mem_of_mem_erase hj
        have hij : i ≠ j := (mem_erase.1 hj).1.symm
        dsimp only [Rw]
        rw [pe_row_list_sum_by_length (SCGen.opaths ord J i j) List.length _ Slen]
        · rw [mul_assoc, mul_sum]
          refine congrArg (K_pre * ·) (sum_congr rfl fun l _ => ?_)
          have hpull : (((SCGen.opaths ord J i j).filter (fun Γ => decide (Γ.length = l))).map
              (fun Γ => Real.exp ((Real.log M_seg / (L : ℝ)) * (Γ.length : ℝ)) *
                |SCGen.opathW H b₀ Γ|)).sum =
              Real.exp ((Real.log M_seg / (L : ℝ)) * (l : ℝ)) *
                (((SCGen.opaths ord J i j).filter (fun Γ => Γ.length = l)).map
                  (fun Γ => |SCGen.opathW H b₀ Γ|)).sum := by
            rw [← List.sum_map_mul_left]
            congr 1
            refine List.map_congr_left fun Γ hΓ => ?_
            have hl : Γ.length = l := of_decide_eq_true (List.mem_filter.1 hΓ).2
            rw [hl]
          rw [hpull]; ring
        · intro Γ hΓ
          obtain ⟨h2m, _, hV⟩ := pe_row_opath_length_bounds hpar hord hY'X hCF hi hjY' hij
            (hY'J i hi) hΓ
          rw [mem_filter, mem_range]
          exact ⟨by omega, by omega, by omega⟩
      rw [sum_congr rfl h1, ← mul_sum, Finset.sum_comm]
      refine congrArg (K_pre * ·) (sum_congr rfl fun l _ => ?_)
      rw [← mul_sum]
    rw [hdecomp]
    have hRPC_J : ∀ (v : V) (l : ℕ), ∑ j ∈ X, greenLen (SCClkRows.restr H J) d l v j ≤
        C_rpc * ((d : ℝ) ^ (-(3 / 10 : ℝ))) ^ l :=
      hRPC L hL_rpc V H X par hdeg hpar J hJ_nc
    have hterm_l : ∀ l ∈ Slen,
        Real.exp ((Real.log M_seg / (L : ℝ)) * (l : ℝ)) *
          ∑ j ∈ Y'.erase i, SCGen.occf H b₀ J i *
            (((SCGen.opaths ord J i j).filter (fun Γ => Γ.length = l)).map
              (fun Γ => |SCGen.opathW H b₀ Γ|)).sum ≤
        (((d : ℝ) + 1) * Real.sqrt C_rpc * Real.exp c_ref) * Real.exp (-(c * (l : ℝ))) := by
      intro l hl
      have hl1 : 1 ≤ l := (mem_filter.1 hl).2.1
      obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
      have href := pe_row_ref_len_bound hd hdeg hY'X hb₀_0 hb₀_1 hord hCrpc0 hRPC_J (hY'J i hi) k
      have hmul := mul_le_mul_of_nonneg_left href
        (Real.exp_pos ((Real.log M_seg / (L : ℝ)) * ((k + 1 : ℕ) : ℝ))).le
      refine hmul.trans ?_
      have hexp : Real.exp ((Real.log M_seg / (L : ℝ)) * ((k + 1 : ℕ) : ℝ)) *
          Real.exp (-(c_ref * ((k + 1 : ℕ) : ℝ))) ≤
          Real.exp (-(c * ((k + 1 : ℕ) : ℝ))) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.2
        have hk0 : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        have hrate' : Real.log M_seg / (L : ℝ) ≤ c_ref / 2 := hrate_le
        dsimp only [c]
        nlinarith [mul_le_mul_of_nonneg_right hrate' hk0]
      have hA0 : 0 ≤ ((d : ℝ) + 1) * Real.sqrt C_rpc * Real.exp c_ref := by positivity
      calc Real.exp ((Real.log M_seg / (L : ℝ)) * ((k + 1 : ℕ) : ℝ)) *
            (((d : ℝ) + 1) * Real.sqrt C_rpc * Real.exp c_ref *
              Real.exp (-(c_ref * ((k + 1 : ℕ) : ℝ))))
          = (((d : ℝ) + 1) * Real.sqrt C_rpc * Real.exp c_ref) *
            (Real.exp ((Real.log M_seg / (L : ℝ)) * ((k + 1 : ℕ) : ℝ)) *
              Real.exp (-(c_ref * ((k + 1 : ℕ) : ℝ)))) := by ring
        _ ≤ (((d : ℝ) + 1) * Real.sqrt C_rpc * Real.exp c_ref) *
            Real.exp (-(c * ((k + 1 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp hA0
    have hgeom : ∑ l ∈ Slen, Real.exp (-(c * (l : ℝ))) ≤
        Real.exp (-(c * (m : ℝ))) / (1 - Real.exp (-c)) := by
      have hsub : Slen ⊆ (range (Fintype.card V + 1)).image (fun t => m + t) := by
        intro l hl
        rw [mem_filter, mem_range] at hl
        rw [mem_image]
        exact ⟨l - m, mem_range.2 (by omega), by omega⟩
      have h1 : ∑ l ∈ Slen, Real.exp (-(c * (l : ℝ))) ≤
          ∑ l ∈ (range (Fintype.card V + 1)).image (fun t => m + t),
            Real.exp (-(c * (l : ℝ))) :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => (Real.exp_pos _).le
      rw [sum_image (fun a _ b _ h => Nat.add_left_cancel h)] at h1
      have h2 : ∑ t ∈ range (Fintype.card V + 1), Real.exp (-(c * ((m + t : ℕ) : ℝ))) =
          Real.exp (-(c * (m : ℝ))) * ∑ t ∈ range (Fintype.card V + 1), (Real.exp (-c)) ^ t := by
        rw [mul_sum]
        refine sum_congr rfl fun t _ => ?_
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1; push_cast; ring
      have h3 : ∑ t ∈ range (Fintype.card V + 1), (Real.exp (-c)) ^ t ≤
          1 / (1 - Real.exp (-c)) := by
        have hlt : Real.exp (-c) < 1 := Real.exp_lt_one_iff.2 (by linarith)
        rw [geom_sum_eq hlt.ne, ← neg_sub 1 _, ← neg_sub 1 (Real.exp (-c)), neg_div_neg_eq]
        exact div_le_div_of_nonneg_right
          (by linarith [pow_nonneg (Real.exp_pos (-c)).le (Fintype.card V + 1)]) h1m_c.le
      calc ∑ l ∈ Slen, Real.exp (-(c * (l : ℝ)))
          ≤ Real.exp (-(c * (m : ℝ))) * ∑ t ∈ range (Fintype.card V + 1), (Real.exp (-c)) ^ t := by
            rwa [h2] at h1
        _ ≤ Real.exp (-(c * (m : ℝ))) * (1 / (1 - Real.exp (-c))) :=
            mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
        _ = Real.exp (-(c * (m : ℝ))) / (1 - Real.exp (-c)) := by ring
    have hA0 : 0 ≤ ((d : ℝ) + 1) * Real.sqrt C_rpc * Real.exp c_ref := by positivity
    calc K_pre * ∑ l ∈ Slen, Real.exp ((Real.log M_seg / (L : ℝ)) * (l : ℝ)) *
          ∑ j ∈ Y'.erase i, SCGen.occf H b₀ J i *
            (((SCGen.opaths ord J i j).filter (fun Γ => Γ.length = l)).map
              (fun Γ => |SCGen.opathW H b₀ Γ|)).sum
        ≤ K_pre * ∑ l ∈ Slen,
            (((d : ℝ) + 1) * Real.sqrt C_rpc * Real.exp c_ref) *
              Real.exp (-(c * (l : ℝ))) :=
          mul_le_mul_of_nonneg_left (sum_le_sum hterm_l) hKpre0
      _ = K_pre * (((d : ℝ) + 1) * Real.sqrt C_rpc * Real.exp c_ref) *
            ∑ l ∈ Slen, Real.exp (-(c * (l : ℝ))) := by
          rw [← mul_sum]; ring
      _ ≤ K_pre * (((d : ℝ) + 1) * Real.sqrt C_rpc * Real.exp c_ref) *
            (Real.exp (-(c * (m : ℝ))) / (1 - Real.exp (-c))) :=
          mul_le_mul_of_nonneg_left hgeom (mul_nonneg hKpre0 hA0)
      _ = C * Real.exp (-(c * (m : ℝ))) := by
          dsimp only [C, K_pre]; ring

namespace N

/-- **[PE-ROW]** (`SCSparseDefsNodes.lean:214`, `PlanSigs.lean:126`): plan-signature alias. -/
theorem pe_row {d : ℕ} (hd : 2 ≤ d)
    (H_hess_cov : HessCovStmt d)
    (_H_s7_nb : S7Stmt d)
    (H_root_paths : RPCStmt d)
    (H_s8_decay : S8Stmt d)
    (H_zf_near : ZFStmt d) :
    PERowStmt d :=
  pe_row_proof hd H_hess_cov H_root_paths H_s8_decay H_zf_near

end N

end SCSparse
end CritFPTAS
