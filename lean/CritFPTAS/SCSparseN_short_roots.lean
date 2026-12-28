import CritFPTAS.SCSparseDefsNodes
import CritFPTAS.SCForestForeDefs
import CritFPTAS.SCForestCharge
import CritFPTAS.SCArmsN_geo_cnt
import CritFPTAS.AHULocal

/-!
# SPARSE-CORE node [SHORT] `short_roots` (`proof/sparse.md:76`)
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

noncomputable section

namespace CritFPTAS
namespace SCSparse

open Finset SimpleGraph SCForest SCGreen

section short_roots_helpers

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

private lemma short_roots_wpre_tail {t : ℕ} (u : Word d (t + 1)) {j : ℕ} (hj : j ≤ t) :
    SCGreen.wpre u j (Nat.le_succ_of_le hj) = SCGreen.wpre (Fin.tail u) j hj := by
  funext i
  simp only [SCGreen.wpre, Fin.tail]
  congr 1; ext; simp only [Fin.val_succ]; omega

private lemma short_roots_wpre_self {t : ℕ} (u : Word d t) : SCGreen.wpre u t le_rfl = u := by
  funext i
  simp only [SCGreen.wpre]
  congr 1; ext; dsimp only; omega

private lemma short_roots_bareLive_wpre (P : DirectedProblem V d) :
    ∀ {t : ℕ} (u : Word d t), P.bareLiveP t u →
      ∀ (j : ℕ) (hj : j ≤ t), P.bareLiveP j (SCGreen.wpre u j hj)
  | 0, u, hu, j, hj => by
    have : j = 0 := by omega
    subst this; rwa [short_roots_wpre_self]
  | t + 1, u, hu, j, hj => by
    rcases Nat.eq_or_lt_of_le hj with rfl | hlt
    · rwa [short_roots_wpre_self]
    · have hj' : j ≤ t := Nat.lt_succ_iff.1 hlt
      have htail : P.bareLiveP t (Fin.tail u) := by
        rw [← Fin.cons_self_tail u] at hu
        exact P.bareLive_closed t (Fin.tail u) (u 0) hu
      rw [short_roots_wpre_tail u hj']
      exact short_roots_bareLive_wpre P (Fin.tail u) htail j hj'

private lemma short_roots_cumSum_add_eq (P : DirectedProblem V d) (a : Fn d) :
    ∀ {t : ℕ} (u : Word d t), P.bareLiveP t u →
      cumSum P.bareLiveP a t u + a t u =
        ∑ k : Fin (t + 1), a k.1 (SCGreen.wpre u k.1 (Nat.lt_succ_iff.1 k.2))
  | 0, u, _ => by
    simp only [cumSum, zero_add]
    rw [Fin.sum_univ_one]
    simp only [Fin.val_zero, short_roots_wpre_self]
  | t + 1, u, hu => by
    have htail : P.bareLiveP t (Fin.tail u) := by
      rw [← Fin.cons_self_tail u] at hu
      exact P.bareLive_closed t (Fin.tail u) (u 0) hu
    rw [Fin.sum_univ_castSucc]
    simp only [cumSum, if_pos htail, Fin.val_castSucc, Fin.val_last]
    rw [short_roots_cumSum_add_eq P a (Fin.tail u) htail]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [short_roots_wpre_tail u (Nat.lt_succ_iff.1 k.2)]
    · rw [short_roots_wpre_self]

/-- Non-backtracking vertex list: no two entries at distance two coincide. -/
private def ShortIsNB {α : Type*} (L : List α) : Prop :=
  ∀ j (h : j + 2 < L.length), L[j] ≠ L[j + 2]

private lemma short_roots_isNB_of_nodup {α : Type*} {L : List α} (hnd : L.Nodup) : ShortIsNB L := by
  intro j hj heq
  have h := (List.nodup_iff_injective_getElem.1 hnd) (a₁ := ⟨j, by omega⟩) (a₂ := ⟨j + 2, hj⟩) heq
  simp at h

private lemma short_roots_isNB_singleton {α : Type*} (a : α) : ShortIsNB [a] := by
  intro j hj; simp at hj

private lemma short_roots_isNB_append {α : Type*} {L₁ L₂ : List α}
    (h₁ : ShortIsNB L₁) (h₂ : ShortIsNB L₂)
    (hc₁ : ∀ a b, L₁.reverse[1]? = some a → L₂.head? = some b → a ≠ b)
    (hc₂ : ∀ a b, L₁.getLast? = some a → L₂[1]? = some b → a ≠ b) :
    ShortIsNB (L₁ ++ L₂) := by
  intro j hj
  rw [List.length_append] at hj
  by_cases hlt : j + 2 < L₁.length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
    exact h₁ j hlt
  · by_cases hge : L₁.length ≤ j
    · rw [List.getElem_append_right hge, List.getElem_append_right (by omega)]
      have heq : j + 2 - L₁.length = (j - L₁.length) + 2 := by omega
      simpa only [heq] using h₂ (j - L₁.length) (by omega)
    · rcases (show j + 2 = L₁.length ∨ j + 1 = L₁.length by omega) with h2 | h1
      · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        have hidx0 : j + 2 - L₁.length = 0 := by omega
        simp only [hidx0]
        refine hc₁ _ _ ?_ ?_
        · rw [List.getElem?_eq_getElem (by rw [List.length_reverse]; omega), List.getElem_reverse]
          congr 2; omega
        · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
      · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        have hidx1 : j + 2 - L₁.length = 1 := by omega
        simp only [hidx1]
        refine hc₂ _ _ ?_ ?_
        · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
          congr 2; omega
        · rw [List.getElem?_eq_getElem (by omega)]

/-- A non-backtracking walk in `G[S]` from `bs.cur` avoiding `bs.pred` that ends in `bs.visited`
witnesses `bareClose` at its step length (`proof/sparse.md:76`). -/
private lemma short_roots_bareClose_of_nbwalk (P : DirectedProblem V d) :
    ∀ (m : ℕ) (k : ℕ) (w : Word d k) (bs : BareState V) (vs : List V),
      P.bareRun w = some bs →
      vs.length = m + 1 →
      1 ≤ m →
      vs.head? = some bs.cur →
      (∀ z, vs.tail.head? = some z → bs.pred ≠ some z) →
      (∀ z ∈ vs.tail, z ∈ P.S) →
      vs.IsChain P.G.Adj →
      ShortIsNB vs →
      (∀ z, vs.getLast? = some z → z ∈ bs.visited) →
      P.bareClose m w
  | 0, _, _, _, _, _, _, hm, _, _, _, _, _, _ => by omega
  | m' + 1, k, w, bs, vs, hrun, hlen, _, hhead, hpred_ne, hS, hch, hnb, hlast => by
    rcases vs with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp at hlen
    · simp at hlen
    · simp only [List.head?_cons, Option.some.injEq] at hhead
      have hne_b : bs.pred ≠ some b := hpred_ne b rfl
      have hbS : b ∈ P.S := hS b List.mem_cons_self
      obtain ⟨hadj_ab, hch_rest⟩ := List.isChain_cons_cons.1 hch
      obtain ⟨-, -, -, -, hroot, hpred_adj⟩ := SCGreen.bare_path_mass_spec P w bs hrun
      obtain ⟨s, hs⟩ := P.slot_cover bs.cur bs.pred b hbS (hhead ▸ hadj_ab) hne_b hroot
        (fun x hx => (hpred_adj x hx).1)
      let ℓ : Letter d := (Equiv.refl (Fin d), s)
      intro hall
      obtain ⟨h1, h2⟩ := hall ℓ
      obtain ⟨bs', hbs'⟩ := Option.isSome_iff_exists.1 h1
      have hstep : P.bareStep bs ℓ = some bs' := by
        have hr := hbs'
        rw [P.bareRun_ext, hrun, Option.bind_some] at hr
        exact hr
      unfold DirectedProblem.bareStep at hstep
      simp only [ℓ, Equiv.refl_apply, hs] at hstep
      by_cases hbv : b ∈ bs.visited
      · rw [if_neg (fun h => h.2 hbv)] at hstep
        simp at hstep
      · rw [if_pos ⟨hbS, hbv⟩, Option.some.injEq] at hstep
        cases rest with
        | nil =>
          exact hbv (hlast b (by simp))
        | cons c rest' =>
          have hm' : 1 ≤ m' := by simp at hlen; omega
          have hclose := short_roots_bareClose_of_nbwalk P m' (k + 1) (ext w ℓ) bs'
            (b :: c :: rest') hbs' (by simp at hlen ⊢; omega) hm'
            (by rw [← hstep]; rfl)
            (fun z hz => by
              simp only [List.tail_cons, List.head?_cons, Option.some.injEq] at hz
              subst hz
              rw [← hstep]
              intro heq
              have h02 := hnb 0 (by simp)
              simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h02
              exact h02 (hhead.trans (Option.some.inj heq)))
            (fun z hz => hS z (List.mem_cons_of_mem b hz))
            hch_rest
            (fun j hj => hnb (j + 1) (by simp at hj ⊢; omega))
            (fun z hz => by
              rw [← hstep]
              exact Finset.mem_insert_of_mem (hlast z (by simpa using hz)))
          exact hclose h2

private lemma short_roots_rooted_not_mem (P : DirectedProblem V d) (l : List V) {v : V}
    (hv : Rooted (exH P l) (exX P l) v) : v ∉ l := by
  rintro hvl
  obtain ⟨i, hi, ⟨p⟩⟩ := hv
  cases p with
  | nil => exact (Finset.mem_filter.1 hi).2.1 (List.mem_toFinset.2 hvl)
  | cons h _ => exact h.2.1 (List.mem_toFinset.2 hvl)

private lemma short_roots_rooted_mem_S (P : DirectedProblem V d) (l : List V) {v : V}
    (hv : Rooted (exH P l) (exX P l) v) : v ∈ P.S := by
  obtain ⟨i, hi, ⟨p⟩⟩ := hv
  cases p with
  | nil =>
    obtain ⟨_, -, hu⟩ := (Finset.mem_filter.1 hi).2.2
    exact hu.2.2
  | cons h _ => exact h.1.2.1

private def short_roots_liftWalk {P : DirectedProblem V d} {l : List V} {a b : V} :
    (exH P l).Walk a b → P.GS.Walk a b
  | .nil => .nil
  | .cons h q => .cons h.1 (short_roots_liftWalk q)

private lemma short_roots_liftWalk_length {P : DirectedProblem V d} {l : List V} {a b : V}
    (p : (exH P l).Walk a b) : (short_roots_liftWalk p).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [short_roots_liftWalk, ih]

private lemma short_roots_fdArm_getElem?_one {H : SimpleGraph V} {X : Finset V}
    {par : V → Option V} (hpar : IsBFSForest H X par) {z p : V} (hz : Rooted H X z)
    (h1 : (SCForest.N.fdArm par (depth H X z) z)[1]? = some p) : par z = some p := by
  cases hd : depth H X z with
  | zero =>
    rw [hd] at h1
    simp [SCForest.N.fdArm] at h1
  | succ k =>
    have hzX : z ∉ X := fun hm => by rw [SCForest.N.fd_depth_mem hm] at hd; omega
    obtain ⟨q, hq, -, -⟩ := (hpar z).1 ⟨hz, hzX⟩
    rw [hd] at h1
    simp only [SCForest.N.fdArm, hq, Option.getD_some] at h1
    obtain ⟨rest, hrest⟩ := SCForest.N.fd_arm_cons par k q
    rw [hrest] at h1
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h1
    rw [hq, h1]

/-- A chord with `ownIdx x ≤ ownIdx y` forces `bareClose` at the departure of `y`'s owner
(`proof/sparse.md:76`). -/
private lemma short_roots_chord_bareClose (P : DirectedProblem V d) {t : ℕ} (u : Word d t)
    (hu : P.bareLiveP t u) {par : V → Option V}
    (hpar : IsBFSForest (exH P (barePath P u)) (exX P (barePath P u)) par)
    {asg : V → V}
    (hasg : IsAssignment P.GS (barePath P u).toFinset (exX P (barePath P u)) asg)
    {x y : V} (hch : s(x, y) ∈ chords (exH P (barePath P u)) (exX P (barePath P u)) par)
    (hle : ownIdx (exH P (barePath P u)) (exX P (barePath P u)) (barePath P u) par asg x ≤
      ownIdx (exH P (barePath P u)) (exX P (barePath P u)) (barePath P u) par asg y)
    {r' : ℕ} (hr' : depth (exH P (barePath P u)) (exX P (barePath P u)) x +
      depth (exH P (barePath P u)) (exX P (barePath P u)) y + 3 ≤ r') :
    let l := barePath P u
    let k := ownIdx (exH P l) (exX P l) l par asg y
    ∃ hk : k ≤ t, P.bareClose r' (SCGreen.wpre u k hk) ∧
      (l.drop (t - k)).head? = some (asg (treeRoot (exH P l) (exX P l) par y)) := by
  classical
  set l := barePath P u with hl_def
  set H := exH P l with hH_def
  set X := exX P l with hX_def
  obtain ⟨bsT, hbsT⟩ := Option.isSome_iff_exists.1 hu
  obtain ⟨hlive, hlen, -, -, -, -⟩ := SCGreen.bare_path_mass_spec P u bsT hbsT
  rw [← hl_def] at hlive hlen
  obtain ⟨hE, hR, hnf⟩ := (Finset.mem_filter.1 hch).2
  have hxy : H.Adj x y := (SimpleGraph.mem_edgeSet H).1 hE
  have hx : Rooted H X x := hR x (Sym2.mem_mk_left _ _)
  have hy : Rooted H X y := hR y (Sym2.mem_mk_right _ _)
  obtain ⟨lx, cx, nx, gx, Xx, mx⟩ := SCForest.N.fd_arm_spec hpar _ x hx rfl
  obtain ⟨ly, cy, ny, gy, Xy, my⟩ := SCForest.N.fd_arm_spec hpar _ y hy rfl
  obtain ⟨rx, hrx⟩ := SCForest.N.fd_arm_cons par (depth H X x) x
  obtain ⟨ry, hry⟩ := SCForest.N.fd_arm_cons par (depth H X y) y
  set ix := treeRoot H X par x
  set iy := treeRoot H X par y
  set va := asg ix
  set vb := asg iy
  have hva_l : va ∈ l := List.mem_toFinset.1 (hasg ix Xx).1
  have hvb_l : vb ∈ l := List.mem_toFinset.1 (hasg iy Xy).1
  have hadj_a : P.GS.Adj va ix := (hasg ix Xx).2
  have hadj_b : P.GS.Adj vb iy := (hasg iy Xy).2
  have hidx_a : l.idxOf va < l.length := List.idxOf_lt_length_of_mem hva_l
  have hidx_b : l.idxOf vb < l.length := List.idxOf_lt_length_of_mem hvb_l
  set k := ownIdx H X l par asg y with hk_def
  have hk_eq : k = t - l.idxOf vb := by
    simp only [hk_def, ownIdx, pivIdx, hlen, iy, vb]; omega
  have hkt : k ≤ t := by omega
  have htb : t - k = l.idxOf vb := by omega
  have hdrop_head : (l.drop (t - k)).head? = some vb := by
    rw [List.head?_drop, htb, List.getElem?_idxOf hvb_l]
  refine ⟨hkt, ?_, hdrop_head⟩
  -- Prefix bare state at time `k`
  have huk : P.bareLiveP k (SCGreen.wpre u k hkt) := short_roots_bareLive_wpre P u hu k hkt
  obtain ⟨bsk, hbsk⟩ := Option.isSome_iff_exists.1 huk
  obtain ⟨-, -, hheadk, hvisk, -, hpredk⟩ := SCGreen.bare_path_mass_spec P _ bsk hbsk
  have hpk : barePath P (SCGreen.wpre u k hkt) = l.drop (t - k) :=
    SCGreen.barePath_wpre P u hu k hkt
  have hcurk : bsk.cur = vb := by
    rw [hpk, hdrop_head, Option.some.injEq] at hheadk
    exact hheadk.symm
  have hva_vis : va ∈ bsk.visited := by
    rw [hvisk, hpk]
    have ha_le : t - l.idxOf va ≤ k := by
      have : ownIdx H X l par asg x = t - l.idxOf va := by
        simp only [ownIdx, pivIdx, hlen, ix, va]; omega
      omega
    have hmem : l[(t - k) + (l.idxOf va - (t - k))]? = some va := by
      rw [show (t - k) + (l.idxOf va - (t - k)) = l.idxOf va by omega]
      exact List.getElem?_idxOf hva_l
    rw [← List.getElem?_drop] at hmem
    exact List.mem_of_getElem? hmem
  -- Build the non-backtracking walk `W = [vb] ++ (A ++ B) ++ [va]`
  set A := (SCForest.N.fdArm par (depth H X y) y).reverse with hA_def
  set B := SCForest.N.fdArm par (depth H X x) x with hB_def
  set W := [vb] ++ ((A ++ B) ++ [va]) with hW_def
  have hA_len : A.length = depth H X y + 1 := by simp [hA_def, ly]
  have hB_len : B.length = depth H X x + 1 := lx
  have hA_ne : A ≠ [] := by intro h; rw [h] at hA_len; simp at hA_len
  have hB_ne : B ≠ [] := by intro h; rw [h] at hB_len; simp at hB_len
  have hA_head : A.head? = some iy := by rw [hA_def, List.head?_reverse, gy]
  have hA_last : A.getLast? = some y := by rw [hA_def, List.getLast?_reverse, hry]; rfl
  have hB_head : B.head? = some x := by rw [hrx]; rfl
  have hB_last : B.getLast? = some ix := gx
  have hA_out : ∀ z ∈ A, z ∉ l := fun z hz =>
    short_roots_rooted_not_mem P l (my z (List.mem_reverse.1 hz)).1
  have hB_out : ∀ z ∈ B, z ∉ l := fun z hz =>
    short_roots_rooted_not_mem P l (mx z hz).1
  have hA_S : ∀ z ∈ A, z ∈ P.S := fun z hz =>
    short_roots_rooted_mem_S P l (my z (List.mem_reverse.1 hz)).1
  have hB_S : ∀ z ∈ B, z ∈ P.S := fun z hz =>
    short_roots_rooted_mem_S P l (mx z hz).1
  -- Chain in `P.G.Adj`
  have hAB_ch : (A ++ B).IsChain P.G.Adj := by
    rw [List.isChain_append]
    refine ⟨?_, cy.imp (fun a b h => h.1.1) |> fun _ => cx.imp (fun a b h => h.1.1), ?_⟩
    · rw [hA_def, List.isChain_reverse]
      exact cy.imp (fun a b h => h.1.1.symm)
    · intro a ha b hb
      rw [hA_last] at ha; rw [hB_head] at hb
      simp only [Option.mem_def, Option.some.injEq] at ha hb
      subst ha hb
      exact hxy.symm.1.1
  have hABa_ch : ((A ++ B) ++ [va]).IsChain P.G.Adj := by
    rw [List.isChain_append]
    refine ⟨hAB_ch, List.isChain_singleton _, ?_⟩
    intro a ha b hb
    rw [List.getLast?_append_of_ne_nil _ hB_ne, hB_last] at ha
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at ha hb
    subst ha hb
    exact hadj_a.symm.1
  have hABa_head : ((A ++ B) ++ [va]).head? = some iy := by
    simp only [List.head?_append, hA_head, Option.some_or]
  have hW_ch : W.IsChain P.G.Adj := by
    rw [hW_def, List.isChain_append]
    refine ⟨List.isChain_singleton _, hABa_ch, ?_⟩
    intro a ha b hb
    rw [hABa_head] at hb
    simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at ha hb
    subst ha hb
    exact hadj_b.1
  -- Non-backtracking
  have hAB_nb : ShortIsNB (A ++ B) := by
    refine short_roots_isNB_append
      (short_roots_isNB_of_nodup (List.nodup_reverse.2 ny))
      (short_roots_isNB_of_nodup nx) ?_ ?_
    · intro a b ha hb
      rw [hA_def, List.reverse_reverse] at ha
      rw [hB_head, Option.some.injEq] at hb
      subst b
      intro hax; subst a
      exact hnf ⟨y, x, Sym2.eq_swap, short_roots_fdArm_getElem?_one hpar hy ha⟩
    · intro a b ha hb
      rw [hA_last, Option.some.injEq] at ha
      subst a
      intro hby; subst b
      exact hnf ⟨x, y, rfl, short_roots_fdArm_getElem?_one hpar hx hb⟩
  have hABa_nb : ShortIsNB ((A ++ B) ++ [va]) := by
    refine short_roots_isNB_append hAB_nb (short_roots_isNB_singleton va) ?_ (by simp)
    intro a b ha hb
    simp only [List.head?_cons, Option.some.injEq] at hb
    subst hb
    have hmem : a ∈ (A ++ B).reverse := List.mem_of_getElem? ha
    rw [List.mem_reverse, List.mem_append] at hmem
    intro heq; subst heq
    rcases hmem with h1 | h2
    · exact hA_out va h1 hva_l
    · exact hB_out va h2 hva_l
  have hW_nb : ShortIsNB W := by
    refine short_roots_isNB_append (short_roots_isNB_singleton vb) hABa_nb (by simp) ?_
    intro a b ha hb
    simp only [List.getLast?_singleton, Option.some.injEq] at ha
    subst ha
    have hlenAB : 2 ≤ (A ++ B).length := by rw [List.length_append, hA_len, hB_len]; omega
    rw [List.getElem?_append_left (by omega)] at hb
    have hmem : b ∈ A ++ B := List.mem_of_getElem? hb
    rw [List.mem_append] at hmem
    intro heq; subst heq
    rcases hmem with h1 | h2
    · exact hA_out vb h1 hvb_l
    · exact hB_out vb h2 hvb_l
  have hW_last : W.getLast? = some va := by
    simp only [hW_def]
    rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_append_of_ne_nil _ (by simp),
      List.getLast?_singleton]
  -- Apply the non-backtracking walk lemma and monotonicity in the radius
  have hclose_m : P.bareClose (depth H X x + depth H X y + 3) (SCGreen.wpre u k hkt) := by
    refine short_roots_bareClose_of_nbwalk P (depth H X x + depth H X y + 3) k _ bsk W hbsk
      (by simp only [hW_def, List.length_append, List.length_singleton, hA_len, hB_len]; omega)
      (by omega)
      (by simp [hW_def, hcurk])
      (fun z hz => by
        simp only [hW_def, List.singleton_append, List.tail_cons, hABa_head,
          Option.some.injEq] at hz
        subst z
        intro hp
        have hiy_vis : iy ∈ bsk.visited := (hpredk iy hp).2
        have hiy_l : iy ∈ l := List.mem_of_mem_drop (hpk ▸ (hvisk iy).1 hiy_vis)
        exact (Finset.mem_filter.1 Xy).2.1 (List.mem_toFinset.2 hiy_l))
      (fun z hz => by
        simp only [hW_def, List.singleton_append, List.tail_cons, List.mem_append,
          List.mem_singleton] at hz
        rcases hz with (hz | hz) | rfl
        · exact hA_S z hz
        · exact hB_S z hz
        · exact SCForest.N.fd_live_mem_S P l hlive.2.2 hlive.1 va hva_l)
      hW_ch hW_nb
      (fun z hz => by
        rw [hW_last, Option.some.injEq] at hz
        subst z
        exact hva_vis)
  exact AH.bareClose_mono P hr' hclose_m

end short_roots_helpers

/-- **[SHORT]** (`proof/sparse.md:76`, `SCSparseNodes.lean:64`). -/
theorem short_roots_proof {d : ℕ} (hd : 2 ≤ d) : ShortStmt d := by
  intro r
  refine ⟨2 * r + 4, 3 * (d : ℝ) ^ (2 * r + 3), by positivity, ?_⟩
  intro V _ _ P t u hu par hpar
  classical
  set l := barePath P u with hl_def
  set H := exH P l with hH_def
  set X := exX P l with hX_def
  obtain ⟨asg, hasg⟩ := SCForest.exists_assignment P l.toFinset
  let Bad : Finset (Fin (t + 1)) :=
    univ.filter (fun k => P.bareClose (2 * r + 4) (SCGreen.wpre u k.1 (Nat.lt_succ_iff.1 k.2)))
  let piv : Fin (t + 1) → V := fun k => (l.drop (t - k.1)).head?.getD P.root
  -- Every root within `r` of a chord lies in the `G[S]`-ball of radius `2r + 3` about some bad pivot
  have hsub : nearChordRoots H X par r ⊆
      Bad.biUnion (fun k => SCArms.N.geo_cnt_ball P.GS (piv k) (2 * r + 3)) := by
    intro i hi_mem
    obtain ⟨hiX, e, he, x₀, hx₀e, p, hp⟩ := Finset.mem_filter.1 hi_mem
    have hy₀_ex : ∃ y₀, s(x₀, y₀) ∈ chords H X par := by
      induction e using Sym2.ind with
      | _ u₁ u₂ =>
        rcases Sym2.mem_iff.1 hx₀e with rfl | rfl
        · exact ⟨u₂, he⟩
        · exact ⟨u₁, by rwa [Sym2.eq_swap]⟩
    obtain ⟨y₀, hch₀⟩ := hy₀_ex
    obtain ⟨hE₀, hR₀, -⟩ := (Finset.mem_filter.1 hch₀).2
    have hadj₀ : H.Adj x₀ y₀ := (SimpleGraph.mem_edgeSet H).1 hE₀
    have hrx₀ : Rooted H X x₀ := hR₀ x₀ (Sym2.mem_mk_left _ _)
    have hry₀ : Rooted H X y₀ := hR₀ y₀ (Sym2.mem_mk_right _ _)
    have hdx₀ : depth H X x₀ ≤ r := by
      have := SCForest.N.fd_depth_le_walk hiX p.reverse
      rw [Walk.length_reverse] at this
      omega
    have hdy₀ : depth H X y₀ ≤ r + 1 := by
      have := SCForest.N.fd_depth_adj_le hrx₀ hadj₀.symm
      omega
    -- Orient the chord so `ownIdx x ≤ ownIdx y` and record the `G[S]`-distance from `asg (treeRoot y)` to `i`
    have horient : ∃ x y, s(x, y) ∈ chords H X par ∧
        ownIdx H X l par asg x ≤ ownIdx H X l par asg y ∧
        depth H X x + depth H X y ≤ 2 * r + 1 ∧
        P.GS.edist (asg (treeRoot H X par y)) i ≤ ((2 * r + 3 : ℕ) : ℕ∞) := by
      rcases le_total (ownIdx H X l par asg x₀) (ownIdx H X l par asg y₀) with hle | hle
      · refine ⟨x₀, y₀, hch₀, hle, by omega, ?_⟩
        obtain ⟨-, -, py₀, hpy₀⟩ := SCArms.N.geo_cnt_iter hpar hry₀ (depth H X y₀) le_rfl
        have htry : (fun y => (par y).getD y)^[depth H X y₀] y₀ = treeRoot H X par y₀ := rfl
        let py₀' : H.Walk y₀ (treeRoot H X par y₀) := py₀.copy rfl htry
        have hpy₀' : py₀'.length = depth H X y₀ := (Walk.length_copy py₀ rfl htry).trans hpy₀
        have hXy₀ : treeRoot H X par y₀ ∈ X :=
          (SCForest.N.fd_arm_spec hpar _ y₀ hry₀ rfl).2.2.2.2.1
        have hadj_v : P.GS.Adj (asg (treeRoot H X par y₀)) (treeRoot H X par y₀) :=
          (hasg _ hXy₀).2
        have hgs_yx : P.GS.Adj y₀ x₀ := hadj₀.symm.1
        let w_gs : P.GS.Walk (asg (treeRoot H X par y₀)) i :=
          Walk.cons hadj_v
            ((short_roots_liftWalk py₀').reverse.append
              (Walk.cons hgs_yx (short_roots_liftWalk p).reverse))
        have hw_len : w_gs.length ≤ 2 * r + 3 := by
          dsimp only [w_gs]
          simp only [Walk.length_cons, Walk.length_append, Walk.length_reverse,
            short_roots_liftWalk_length, hpy₀']
          omega
        calc P.GS.edist (asg (treeRoot H X par y₀)) i ≤ (w_gs.length : ℕ∞) :=
              SimpleGraph.edist_le w_gs
          _ ≤ ((2 * r + 3 : ℕ) : ℕ∞) := by exact_mod_cast hw_len
      · refine ⟨y₀, x₀, by rwa [Sym2.eq_swap], hle, by omega, ?_⟩
        obtain ⟨-, -, px₀, hpx₀⟩ := SCArms.N.geo_cnt_iter hpar hrx₀ (depth H X x₀) le_rfl
        have htrx : (fun y => (par y).getD y)^[depth H X x₀] x₀ = treeRoot H X par x₀ := rfl
        let px₀' : H.Walk x₀ (treeRoot H X par x₀) := px₀.copy rfl htrx
        have hpx₀' : px₀'.length = depth H X x₀ := (Walk.length_copy px₀ rfl htrx).trans hpx₀
        have hXx₀ : treeRoot H X par x₀ ∈ X :=
          (SCForest.N.fd_arm_spec hpar _ x₀ hrx₀ rfl).2.2.2.2.1
        have hadj_v : P.GS.Adj (asg (treeRoot H X par x₀)) (treeRoot H X par x₀) :=
          (hasg _ hXx₀).2
        let w_gs : P.GS.Walk (asg (treeRoot H X par x₀)) i :=
          Walk.cons hadj_v
            ((short_roots_liftWalk px₀').reverse.append (short_roots_liftWalk p).reverse)
        have hw_len : w_gs.length ≤ 2 * r + 3 := by
          dsimp only [w_gs]
          simp only [Walk.length_cons, Walk.length_append, Walk.length_reverse,
            short_roots_liftWalk_length, hpx₀']
          omega
        calc P.GS.edist (asg (treeRoot H X par x₀)) i ≤ (w_gs.length : ℕ∞) :=
              SimpleGraph.edist_le w_gs
          _ ≤ ((2 * r + 3 : ℕ) : ℕ∞) := by exact_mod_cast hw_len
    obtain ⟨x, y, hch, hle, hdep_sum, hdist⟩ := horient
    obtain ⟨hkt, hclose, hdrop⟩ :=
      short_roots_chord_bareClose P u hu hpar hasg hch hle (r' := 2 * r + 4)
        (by change depth H X x + depth H X y + 3 ≤ 2 * r + 4; omega)
    let k : Fin (t + 1) := ⟨ownIdx H X l par asg y, Nat.lt_succ_of_le hkt⟩
    refine Finset.mem_biUnion.2 ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ k, hclose⟩, ?_⟩
    rw [SCArms.N.geo_cnt_mem_ball]
    have hdrop' : (l.drop (t - ownIdx H X l par asg y)).head? =
        some (asg (treeRoot H X par y)) := hdrop
    have hpiv : piv k = asg (treeRoot H X par y) := by
      simp only [piv, k, hdrop', Option.getD_some]
    rwa [hpiv]
  -- Count vertices in the union of balls
  have hcard : (nearChordRoots H X par r).card ≤ Bad.card * (3 * d ^ (2 * r + 3)) := by
    calc (nearChordRoots H X par r).card
        ≤ (Bad.biUnion (fun k => SCArms.N.geo_cnt_ball P.GS (piv k) (2 * r + 3))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ k ∈ Bad, (SCArms.N.geo_cnt_ball P.GS (piv k) (2 * r + 3)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _k ∈ Bad, (3 * d ^ (2 * r + 3)) :=
          Finset.sum_le_sum fun k _ =>
            SCArms.N.geo_cnt_ball_card hd P.GS_degree_le (piv k) (2 * r + 3)
      _ = Bad.card * (3 * d ^ (2 * r + 3)) := by rw [Finset.sum_const, smul_eq_mul]
  have hBad_eq : (Bad.card : ℝ) = cumSum P.bareLiveP (P.bareCloseInd (2 * r + 4)) t u +
      P.bareCloseInd (2 * r + 4) t u := by
    rw [short_roots_cumSum_add_eq P (P.bareCloseInd (2 * r + 4)) u hu]
    have hcongr : ∑ k : Fin (t + 1),
        P.bareCloseInd (2 * r + 4) k.1 (SCGreen.wpre u k.1 (Nat.lt_succ_iff.1 k.2)) =
        ∑ k : Fin (t + 1), if k ∈ Bad then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold DirectedProblem.bareCloseInd
      by_cases h : P.bareClose (2 * r + 4) (SCGreen.wpre u k.1 (Nat.lt_succ_iff.1 k.2))
      · have hkB : k ∈ Bad := Finset.mem_filter.2 ⟨Finset.mem_univ k, h⟩
        rw [if_pos h, if_pos hkB]
      · have hkB : k ∉ Bad := fun hm => h (Finset.mem_filter.1 hm).2
        rw [if_neg h, if_neg hkB]
    rw [hcongr, Finset.sum_boole]
    simp
  calc ((nearChordRoots H X par r).card : ℝ)
      ≤ ((Bad.card * (3 * d ^ (2 * r + 3)) : ℕ) : ℝ) := by exact_mod_cast hcard
    _ = 3 * (d : ℝ) ^ (2 * r + 3) * (Bad.card : ℝ) := by push_cast; ring
    _ = 3 * (d : ℝ) ^ (2 * r + 3) *
        (cumSum P.bareLiveP (P.bareCloseInd (2 * r + 4)) t u + P.bareCloseInd (2 * r + 4) t u) := by
        rw [hBad_eq]

namespace N

/-- **[SHORT]** `N.short_roots` (`proof/sparse.md:76`, `PlanSigs.lean:34`). -/
theorem short_roots {d : ℕ} (hd : 2 ≤ d) :
    ShortStmt d :=
  short_roots_proof hd

end N

end SCSparse
end CritFPTAS
