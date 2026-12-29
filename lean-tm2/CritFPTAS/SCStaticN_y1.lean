import CritFPTAS.SCStaticDefs
import CritFPTAS.sngreenFinal
import CritFPTAS.SCForestFinal

/-!
# SC-STATIC node [Y1]: proof of `Y1Stmt`

Source: `proof/static.md:13–20`; frozen statement `CritFPTAS.SCStatic.N.y1` in
`SCStaticNodes.lean:45` (`Y1Stmt`, `SCStaticDefs.lean:226`).
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCStatic
namespace N

open Finset SimpleGraph

section helpers

variable {d : ℕ}

private lemma y1_wpre_tail_eq {t : ℕ} (w : Word d (t + 1)) (ht : t ≤ t + 1) :
    SCGreen.wpre w t ht = Fin.tail w := by
  funext i
  simp only [SCGreen.wpre, Fin.tail]
  congr 1
  apply Fin.ext
  simp

private lemma y1_wpre_step_tail {t i : ℕ} (w : Word d t) (hi : i + 1 ≤ t) :
    Fin.tail (SCGreen.wpre w (i + 1) hi) = SCGreen.wpre w i (Nat.le_of_succ_le hi) := by
  funext k
  simp only [SCGreen.wpre, Fin.tail]
  congr 1
  apply Fin.ext
  simp only [Fin.val_succ]
  omega

private lemma y1_wpre_eq_cast {t m₁ m₂ : ℕ} (w : Word d t) (h₁ : m₁ ≤ t) (h₂ : m₂ ≤ t)
    (heq : m₁ = m₂) (F : ∀ k, Word d k → Prop) :
    F m₁ (SCGreen.wpre w m₁ h₁) ↔ F m₂ (SCGreen.wpre w m₂ h₂) := by
  subst heq; rfl

private lemma y1_sum_mass (hd : 2 ≤ d) (t : ℕ) : ∑ _w : Word d t, mass d t = 1 := by
  have h := SCGreen.sum_mass_wpre (d := d) hd (Nat.zero_le t) (fun _ => (1 : ℝ))
  simp only [mul_one] at h
  rw [h, Fintype.sum_unique]
  simp [mass]

private lemma y1_sum_insert_le {α : Type*} [DecidableEq α] {s : Finset α} {x : α}
    {f : α → ℝ} (hf : 0 ≤ f x) :
    ∑ v ∈ insert x s, f v ≤ f x + ∑ v ∈ s, f v := by
  by_cases hx : x ∈ s
  · rw [Finset.insert_eq_of_mem hx]; linarith
  · rw [Finset.sum_insert hx]

private lemma y1_sum_biUnion_le {ι α : Type*} [DecidableEq α] (I : Finset ι) (S : ι → Finset α)
    {f : α → ℝ} (hf : ∀ v, 0 ≤ f v) :
    ∑ v ∈ I.biUnion S, f v ≤ ∑ i ∈ I, ∑ v ∈ S i, f v := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h := Finset.sum_union_inter (s₁ := S a) (s₂ := s.biUnion S) (f := f)
    have hnn : 0 ≤ ∑ v ∈ S a ∩ s.biUnion S, f v := Finset.sum_nonneg fun v _ => hf v
    linarith

variable {V : Type*} [Fintype V] [DecidableEq V] (P : DirectedProblem V d)

private lemma y1_bareAt_eq_wpre : ∀ {t : ℕ} (w : Word d t) (k : Fin t),
    AH.bareAt P w k = P.bareRun (SCGreen.wpre w k.1 k.2.le)
  | 0, _, k => k.elim0
  | t + 1, w, k =>
    Fin.lastCases
      (by
        rw [AH.bareAt_last]
        show P.bareRun (Fin.tail w) = P.bareRun (SCGreen.wpre w t (Nat.le_succ t))
        rw [y1_wpre_tail_eq])
      (fun k' => by
        rw [AH.bareAt_castSucc, y1_bareAt_eq_wpre (Fin.tail w) k']
        show P.bareRun (SCGreen.wpre (Fin.tail w) k'.1 k'.2.le) =
          P.bareRun (SCGreen.wpre w k'.1 (Nat.le_succ_of_le k'.2.le))
        rw [SCGreen.barePath_wpre_tail])
      k

private lemma y1_bareLive_wpre : ∀ {t : ℕ} (w : Word d t),
    (P.bareRun w).isSome = true → ∀ (i : ℕ) (hi : i ≤ t),
      (P.bareRun (SCGreen.wpre w i hi)).isSome = true
  | 0, w, hw, i, hi => by
    obtain rfl : i = 0 := by omega
    rwa [SCGreen.barePath_wpre_self]
  | t + 1, w, hw, i, hi => by
    rcases Nat.eq_or_lt_of_le hi with rfl | hlt
    · rwa [SCGreen.barePath_wpre_self]
    · have hi' : i ≤ t := by omega
      rw [SCGreen.barePath_wpre_tail w i hi hi']
      exact y1_bareLive_wpre (Fin.tail w) (SCGreen.barePath_wpre_tail_live P w hw) i hi'

private lemma y1_pivAt_eq_cur {t : ℕ} (w : Word d t) (k : Fin t) {bs : BareState V}
    (hbs : P.bareRun (SCGreen.wpre w k.1 k.2.le) = some bs) :
    AH.pivAt P w k = bs.cur := by
  unfold AH.pivAt
  rw [y1_bareAt_eq_wpre, hbs]

private lemma y1_bareRun_step_pred {t i : ℕ} (w : Word d t) (hi : i + 1 ≤ t)
    {bs0 bs1 : BareState V}
    (h0 : P.bareRun (SCGreen.wpre w i (Nat.le_of_succ_le hi)) = some bs0)
    (h1 : P.bareRun (SCGreen.wpre w (i + 1) hi) = some bs1) :
    bs1.pred = some bs0.cur := by
  have hrun : (P.bareRun (Fin.tail (SCGreen.wpre w (i + 1) hi))).bind
      (fun bs => P.bareStep bs ((SCGreen.wpre w (i + 1) hi) 0)) = some bs1 := h1
  rw [y1_wpre_step_tail w hi, h0] at hrun
  obtain ⟨_, _, _, _, rfl⟩ := P.bdc_step hrun
  rfl

private lemma y1_cumSum_eq_sum (a : Fn d) : ∀ {t : ℕ} (w : Word d t),
    (P.bareRun w).isSome = true →
      cumSum P.bareLiveP a t w = ∑ k : Fin t, a k.1 (SCGreen.wpre w k.1 k.2.le)
  | 0, _, _ => by simp [cumSum]
  | t + 1, w, hw => by
    have htail : (P.bareRun (Fin.tail w)).isSome = true :=
      SCGreen.barePath_wpre_tail_live P w hw
    simp only [cumSum, DirectedProblem.bareLiveP, htail, if_true]
    rw [y1_cumSum_eq_sum a (Fin.tail w) htail, Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      show a k.1 (SCGreen.wpre (Fin.tail w) k.1 k.2.le) =
        a k.1 (SCGreen.wpre w k.1 (Nat.le_succ_of_le k.2.le))
      rw [SCGreen.barePath_wpre_tail]
    · show a t (Fin.tail w) = a t (SCGreen.wpre w t (Nat.le_succ t))
      rw [y1_wpre_tail_eq]

private lemma y1_curVal_eq_path (f : V → ℝ) :
    SCClkRows.curVal P f =
      fun _ w => if (P.bareRun w).isSome then
        (match (SCGreen.barePath P w).head? with | some v => f v | none => 0) else 0 := by
  funext m w
  unfold SCClkRows.curVal
  cases h : P.bareRun w with
  | none => simp
  | some bs =>
    have hhead := (SCGreen.bare_path_mass_spec P w bs h).2.2.1
    simp [hhead]

end helpers

/-! ### Nonreversing paths and initial-reversal decomposition -/

section nonrev

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A walk whose first step (if any) avoids `pred`. -/
private def y1_FirstAvoids {G : SimpleGraph V} (pred : Option V) :
    ∀ {u v : V}, G.Walk u v → Prop
  | _, _, .nil => True
  | _, _, .cons (v := u₁) _ _ => pred ≠ some u₁

open Classical in
/-- Vertices reachable by a `G`-walk of exact length `j`. -/
private def y1_reachExact (G : SimpleGraph V) (x : V) (j : ℕ) : Finset V :=
  Finset.univ.filter fun v => ∃ p : G.Walk x v, p.length = j

private lemma y1_card_reachExact_le {d : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d + 1) (x : V) :
    ∀ j : ℕ, (y1_reachExact G x j).card ≤ (d + 1) ^ j
  | 0 => by
    classical
    have hsub : y1_reachExact G x 0 ⊆ {x} := by
      intro v hv
      simp only [y1_reachExact, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      obtain ⟨p, hp⟩ := hv
      cases p with
      | nil => exact Finset.mem_singleton_self x
      | cons _ _ => simp at hp
    exact (Finset.card_le_card hsub).trans (by simp)
  | j + 1 => by
    classical
    have hsub : y1_reachExact G x (j + 1) ⊆
        (y1_reachExact G x j).biUnion fun y => G.neighborFinset y := by
      intro v hv
      simp only [y1_reachExact, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      obtain ⟨p, hp⟩ := hv
      have hpr : p.reverse.length = j + 1 := by simp [hp]
      cases hr : p.reverse with
      | nil => rw [hr] at hpr; simp at hpr
      | @cons _ y _ hvy q =>
        rw [hr] at hpr
        simp only [Walk.length_cons, Nat.add_right_cancel_iff] at hpr
        refine Finset.mem_biUnion.2 ⟨y, ?_, (SimpleGraph.mem_neighborFinset G y v).2 hvy.symm⟩
        simp only [y1_reachExact, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨q.reverse, by simp [hpr]⟩
    calc (y1_reachExact G x (j + 1)).card
        ≤ ((y1_reachExact G x j).biUnion fun y => G.neighborFinset y).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ y ∈ y1_reachExact G x j, (G.neighborFinset y).card := Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ y1_reachExact G x j, (d + 1) :=
          Finset.sum_le_sum fun y _ => by
            rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg y
      _ = (y1_reachExact G x j).card * (d + 1) := by simp
      _ ≤ (d + 1) ^ j * (d + 1) :=
          Nat.mul_le_mul_right (d + 1) (y1_card_reachExact_le G hdeg x j)
      _ = (d + 1) ^ (j + 1) := by rw [pow_succ]

variable {d : ℕ} (P : DirectedProblem V d)

open Classical in
/-- Vertices reached from `u`'s current vertex by a simple `P.GS`-path of length `j` avoiding the
incoming slot. -/
private def y1_nonrevSet {s : ℕ} (u : Word d s) (j : ℕ) : Finset V :=
  match P.bareRun u with
  | some bs =>
    Finset.univ.filter fun v =>
      ∃ p : P.GS.Walk bs.cur v, p.IsPath ∧ p.length = j ∧ y1_FirstAvoids bs.pred p
  | none => ∅

private lemma y1_sum_nonrevSet_le {s : ℕ} (u : Word d s) (j : ℕ)
    {f : V → ℝ} (hf : ∀ v, 0 ≤ f v ∧ f v ≤ 1) :
    ∑ v ∈ y1_nonrevSet P u j, f v ≤ ((d : ℝ) + 1) ^ j := by
  classical
  have hle : ∑ v ∈ y1_nonrevSet P u j, f v ≤ ((y1_nonrevSet P u j).card : ℝ) := by
    calc ∑ v ∈ y1_nonrevSet P u j, f v
        ≤ ∑ _v ∈ y1_nonrevSet P u j, (1 : ℝ) := Finset.sum_le_sum fun v _ => (hf v).2
      _ = ((y1_nonrevSet P u j).card : ℝ) := by simp
  refine hle.trans ?_
  have hcard : (y1_nonrevSet P u j).card ≤ (d + 1) ^ j := by
    unfold y1_nonrevSet
    cases h : P.bareRun u with
    | none => simp
    | some bs =>
      have hsub : (Finset.univ.filter fun v =>
          ∃ p : P.GS.Walk bs.cur v, p.IsPath ∧ p.length = j ∧ y1_FirstAvoids bs.pred p) ⊆
          y1_reachExact P.GS bs.cur j := by
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, y1_reachExact] at hv ⊢
        obtain ⟨p, _, hlen, _⟩ := hv
        exact ⟨p, hlen⟩
      exact (Finset.card_le_card hsub).trans (y1_card_reachExact_le P.GS P.GS_degree_le bs.cur j)
  exact_mod_cast hcard

/-- Follow any initial reversal back along the bare path until leaving it (`static.md:18–20`). -/
private lemma y1_path_decomp {t : ℕ} (w : Word d t) (hw : (P.bareRun w).isSome = true) :
    ∀ {u v : V} (p : P.GS.Walk u v), p.IsPath →
      ∀ (i : ℕ) (hi : i ≤ t) (bs : BareState V),
        P.bareRun (SCGreen.wpre w i hi) = some bs → bs.cur = u →
          ∃ a : ℕ, a ≤ i ∧ a ≤ p.length ∧
            ((p.length - a = 0 ∧
              ∃ bs', P.bareRun (SCGreen.wpre w (i - a) (by omega)) = some bs' ∧ v = bs'.cur) ∨
             (1 ≤ p.length - a ∧ p.length - a ≤ p.length ∧
              v ∈ y1_nonrevSet P (SCGreen.wpre w (i - a) (by omega)) (p.length - a)))
  | _, _, .nil, _, i, hi, bs, hbs, hu =>
    ⟨0, Nat.zero_le i, le_rfl, Or.inl ⟨rfl, bs, hbs, hu.symm⟩⟩
  | _, v, .cons (v := u₁) hadj q, hp, i, hi, bs, hbs, hu => by
    by_cases hpred : bs.pred = some u₁
    · have hi0 : i ≠ 0 := by
        intro h0
        subst h0
        have hroot : P.bareRun (SCGreen.wpre w 0 hi) = some ⟨{P.root}, P.root, none⟩ := by
          simp [DirectedProblem.bareRun]
        rw [hroot, Option.some.injEq] at hbs
        subst hbs
        simp at hpred
      obtain ⟨i₁, rfl⟩ : ∃ i₁, i = i₁ + 1 := ⟨i - 1, by omega⟩
      have hlive1 := y1_bareLive_wpre P w hw i₁ (by omega)
      obtain ⟨bs₁, hbs₁⟩ := Option.isSome_iff_exists.1 hlive1
      have hstep := y1_bareRun_step_pred P w hi hbs₁ hbs
      rw [hpred, Option.some.injEq] at hstep
      obtain ⟨a₁, ha₁i, ha₁q, hres⟩ :=
        y1_path_decomp w hw q hp.of_cons i₁ (by omega) bs₁ hbs₁ hstep.symm
      refine ⟨a₁ + 1, by omega, by simp; omega, ?_⟩
      simp only [Walk.length_cons, Nat.add_sub_add_right]
      have hsubi : i₁ + 1 - (a₁ + 1) = i₁ - a₁ := by omega
      rcases hres with ⟨hj0, bs', hbs', hv⟩ | ⟨hj1, hjl, hmem⟩
      · exact Or.inl ⟨hj0, bs',
          (y1_wpre_eq_cast w _ _ hsubi (fun _ u => P.bareRun u = some bs')).2 hbs', hv⟩
      · exact Or.inr ⟨hj1, by omega,
          (y1_wpre_eq_cast w _ _ hsubi (fun _ u => v ∈ y1_nonrevSet P u (q.length - a₁))).2 hmem⟩
    · refine ⟨0, Nat.zero_le i, Nat.zero_le _, Or.inr ⟨by simp, le_rfl, ?_⟩⟩
      classical
      simp only [Nat.sub_zero, y1_nonrevSet, hbs, Finset.mem_filter, Finset.mem_univ, true_and]
      subst hu
      exact ⟨Walk.cons hadj q, hp, rfl, hpred⟩

/-- Deterministic ball-sum decomposition into the pivots and nonreversing extensions of length
`1 ≤ j ≤ l` (`static.md:15–20`). -/
private lemma y1_ballSum_decomp (l : ℕ) {t : ℕ} (w : Word d t) (hw : (P.bareRun w).isSome = true)
    {f : V → ℝ} (hf : ∀ v, 0 ≤ f v) :
    ∑ k : Fin t, SCClkRows.ballSum P.GS f l (AH.pivAt P w k) ≤
      ((l : ℝ) + 1) * ∑ k : Fin t, f (AH.pivAt P w k) +
      ((l : ℝ) + 1) * ∑ j ∈ Finset.Icc 1 l,
        ∑ k : Fin t, ∑ v ∈ y1_nonrevSet P (SCGreen.wpre w k.1 k.2.le) j, f v := by
  let g : Fin t → ℝ := fun m =>
    f (AH.pivAt P w m) +
      ∑ j ∈ Finset.Icc 1 l, ∑ v ∈ y1_nonrevSet P (SCGreen.wpre w m.1 m.2.le) j, f v
  have hg0 : ∀ m : Fin t, 0 ≤ g m := fun m =>
    add_nonneg (hf _) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hf _)
  have hpt : ∀ k : Fin t, SCClkRows.ballSum P.GS f l (AH.pivAt P w k) ≤
      ∑ a ∈ Finset.range (l + 1), if a ≤ k.1 then g ⟨k.1 - a, by omega⟩ else 0 := by
    intro k
    let S : ℕ → Finset V := fun a =>
      if a ≤ k.1 then
        insert (AH.pivAt P w ⟨k.1 - a, by omega⟩)
          ((Finset.Icc 1 l).biUnion fun j =>
            y1_nonrevSet P (SCGreen.wpre w (k.1 - a) (by omega)) j)
      else ∅
    have hsub : SCClkRows.ballG P.GS (AH.pivAt P w k) l ⊆
        (Finset.range (l + 1)).biUnion S := by
      intro v hv
      simp only [SCClkRows.ballG, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      obtain ⟨q, hql⟩ := hv
      let p := q.toPath
      have hpl : p.1.length ≤ l := (Walk.length_bypass_le_length q).trans hql
      obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.1 (y1_bareLive_wpre P w hw k.1 k.2.le)
      have hcur : bs.cur = AH.pivAt P w k := (y1_pivAt_eq_cur P w k hbs).symm
      obtain ⟨a, hak, hap, hres⟩ := y1_path_decomp P w hw p.1 p.2 k.1 k.2.le bs hbs hcur
      refine Finset.mem_biUnion.2 ⟨a, Finset.mem_range.2 (by omega), ?_⟩
      simp only [S, if_pos hak]
      rcases hres with ⟨_, bs', hbs', hv'⟩ | ⟨hj1, hjl, hmem⟩
      · refine Finset.mem_insert.2 (Or.inl ?_)
        rw [hv', y1_pivAt_eq_cur P w ⟨k.1 - a, by omega⟩ hbs']
      · refine Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨p.1.length - a, ?_, hmem⟩)
        exact Finset.mem_Icc.2 ⟨hj1, hjl.trans hpl⟩
    calc SCClkRows.ballSum P.GS f l (AH.pivAt P w k)
        ≤ ∑ v ∈ (Finset.range (l + 1)).biUnion S, f v :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ => hf v
      _ ≤ ∑ a ∈ Finset.range (l + 1), ∑ v ∈ S a, f v :=
          y1_sum_biUnion_le (Finset.range (l + 1)) S hf
      _ ≤ ∑ a ∈ Finset.range (l + 1),
            if a ≤ k.1 then g ⟨k.1 - a, by omega⟩ else 0 := by
          refine Finset.sum_le_sum fun a _ => ?_
          by_cases hak : a ≤ k.1
          · simp only [S, if_pos hak, g]
            have h1 := y1_sum_insert_le (s := (Finset.Icc 1 l).biUnion fun j =>
              y1_nonrevSet P (SCGreen.wpre w (k.1 - a) (by omega)) j)
              (x := AH.pivAt P w ⟨k.1 - a, by omega⟩) (hf _)
            have h2 := y1_sum_biUnion_le (Finset.Icc 1 l)
              (fun j => y1_nonrevSet P (SCGreen.wpre w (k.1 - a) (by omega)) j) hf
            linarith
          · simp [S, if_neg hak]
  have hshift : ∀ a : ℕ,
      (∑ k : Fin t, if a ≤ k.1 then g ⟨k.1 - a, by omega⟩ else 0) ≤ ∑ m : Fin t, g m := by
    intro a
    rw [← Finset.sum_filter]
    let φ : Fin t → Fin t := fun k => ⟨k.1 - a, by omega⟩
    have hinj : Set.InjOn φ (Finset.univ.filter fun k : Fin t => a ≤ k.1) := by
      intro k₁ hk₁ k₂ hk₂ hfeq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
      have hval : k₁.1 - a = k₂.1 - a := congrArg Fin.val hfeq
      exact Fin.ext (by omega)
    calc ∑ k ∈ Finset.univ.filter (fun k : Fin t => a ≤ k.1), g (φ k)
        = ∑ m ∈ (Finset.univ.filter (fun k : Fin t => a ≤ k.1)).image φ, g m :=
          (Finset.sum_image hinj).symm
      _ ≤ ∑ m : Fin t, g m :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun m _ _ => hg0 m
  calc ∑ k : Fin t, SCClkRows.ballSum P.GS f l (AH.pivAt P w k)
      ≤ ∑ k : Fin t, ∑ a ∈ Finset.range (l + 1),
          if a ≤ k.1 then g ⟨k.1 - a, by omega⟩ else 0 :=
        Finset.sum_le_sum fun k _ => hpt k
    _ = ∑ a ∈ Finset.range (l + 1), ∑ k : Fin t,
          if a ≤ k.1 then g ⟨k.1 - a, by omega⟩ else 0 := Finset.sum_comm
    _ ≤ ∑ _a ∈ Finset.range (l + 1), ∑ m : Fin t, g m :=
        Finset.sum_le_sum fun a _ => hshift a
    _ = ((l : ℝ) + 1) * ∑ m : Fin t, g m := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; rfl
    _ = ((l : ℝ) + 1) * ∑ k : Fin t, f (AH.pivAt P w k) +
          ((l : ℝ) + 1) * ∑ j ∈ Finset.Icc 1 l,
            ∑ k : Fin t, ∑ v ∈ y1_nonrevSet P (SCGreen.wpre w k.1 k.2.le) j, f v := by
        simp only [g, Finset.sum_add_distrib, mul_add]
        rw [Finset.sum_comm]

end nonrev

/-! ### Realizing nonreversing extensions under `AllLive` and conditional expectation -/

section cond

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-- Under `AllLive`, every nonreversing simple `P.GS`-path from `bs.cur` extends `barePath P u` to
a live vertex list ending at `v`. -/
private lemma y1_path_ext_live :
    ∀ {a v : V} (p : P.GS.Walk a v), p.IsPath →
      ∀ {s : ℕ} (u : Word d s) (bs : BareState V),
        P.bareRun u = some bs → bs.cur = a → y1_FirstAvoids bs.pred p →
          AllLive P.bareLiveP p.length s u →
            ∃ σ ∈ (Walks.liveSet P.GS P.root).filter
                (fun σ => σ.length = s + p.length + 1 ∧ SCGreen.barePath P u <:+ σ),
              σ.head? = some v
  | _, _, .nil, _, s, u, bs, hbs, ha, _, _ => by
    obtain ⟨hlive, hlen, hhead, -, -, -⟩ := SCGreen.bare_path_mass_spec P u bs hbs
    refine ⟨SCGreen.barePath P u, ?_, by rw [hhead, ha]⟩
    exact Finset.mem_filter.2 ⟨(Walks.mem_liveSet P.GS).2 hlive, by simp [hlen], List.suffix_refl _⟩
  | _, v, .cons (v := u₁) hadj q, hp, s, u, bs, hbs, ha, hav, hall => by
    subst ha
    obtain ⟨-, -, -, -, hroot, hpred⟩ := SCGreen.bare_path_mass_spec P u bs hbs
    obtain ⟨slot, hslot⟩ := P.slot_cover bs.cur bs.pred u₁ hadj.2.2 hadj.1 hav hroot
      (fun x hx => (hpred x hx).1)
    let ℓ : Letter d := (Equiv.refl (Fin d), slot)
    have h1 := hall ℓ
    obtain ⟨bs₁, hbs₁⟩ := Option.isSome_iff_exists.1 h1.1
    have hstep : P.bareStep bs ℓ = some bs₁ := by
      have hrun := hbs₁
      rw [P.bareRun_ext, hbs] at hrun
      exact hrun
    have hslotℓ : P.slots bs.cur bs.pred (ℓ.1 ℓ.2) = some u₁ := hslot
    obtain ⟨u', hu', _, _, hbs₁eq⟩ := P.bdc_step hstep
    rw [hslotℓ, Option.some.injEq] at hu'
    subst hu'
    have hcur₁ : bs₁.cur = u₁ := by rw [hbs₁eq]
    have hpred₁ : bs₁.pred = some bs.cur := by rw [hbs₁eq]
    have hav₁ : y1_FirstAvoids bs₁.pred q := by
      cases q with
      | nil => trivial
      | @cons _ u₂ _ hadj₂ q' =>
        change bs₁.pred ≠ some u₂
        rw [hpred₁]
        intro heq
        have hcur₂ : bs.cur = u₂ := Option.some.inj heq
        have hnd := hp.support_nodup
        simp only [Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
        exact hnd.1 (Or.inr (hcur₂ ▸ Walk.start_mem_support q'))
    obtain ⟨σ, hσ, hhead⟩ :=
      y1_path_ext_live q hp.of_cons (ext u ℓ) bs₁ hbs₁ hcur₁ hav₁ h1.2
    rw [Finset.mem_filter] at hσ
    refine ⟨σ, Finset.mem_filter.2 ⟨hσ.1, ?_, ?_⟩, hhead⟩
    · simp only [Walk.length_cons]; omega
    · have hext := SCGreen.bare_path_mass_ext P u ℓ hbs₁
      exact (hext ▸ List.suffix_cons bs₁.cur (SCGreen.barePath P u)).trans hσ.2.2

open Classical in
/-- Scaled nonreversing neighbourhood sum on good prefixes (`¬ bareClose l`). -/
private def y1_qFun (f : V → ℝ) (l j : ℕ) : Fn d := fun s u =>
  if P.bareLiveP s u ∧ ¬ P.bareClose l u then
    ((d : ℝ)⁻¹) ^ j * ∑ v ∈ y1_nonrevSet P u j, f v
  else 0

private lemma y1_qFun_nonneg (f : V → ℝ) (hf : ∀ v, 0 ≤ f v) (l j s : ℕ) (u : Word d s) :
    0 ≤ y1_qFun P f l j s u := by
  classical
  unfold y1_qFun
  split_ifs
  · exact mul_nonneg (pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _)
      (Finset.sum_nonneg fun v _ => hf v)
  · exact le_rfl

private lemma y1_qFun_le_condE (hd : 2 ≤ d) (f : V → ℝ) (hf : ∀ v, 0 ≤ f v) {l j : ℕ}
    (hj : j ≤ l) (s : ℕ) (u : Word d s) :
    y1_qFun P f l j s u ≤ condE (SCClkRows.curVal P f) j s u := by
  have hR0 : ∀ m (w : Word d m), 0 ≤ SCClkRows.curVal P f m w := by
    intro m w
    unfold SCClkRows.curVal
    cases P.bareRun w with
    | none => exact le_rfl
    | some bs => exact hf bs.cur
  unfold y1_qFun
  by_cases hgood : P.bareLiveP s u ∧ ¬ P.bareClose l u
  · rw [if_pos hgood]
    obtain ⟨hlive, hnclose⟩ := hgood
    have hall : AllLive P.bareLiveP l s u := not_not.1 hnclose
    have hall_j : AllLive P.bareLiveP j s u := by
      have h' : AllLive P.bareLiveP (j + (l - j)) s u := by rwa [Nat.add_sub_cancel' hj]
      exact DirectedProblem.allLive_mono P.bareLiveP j (l - j) s u h'
    let Φ : List V → ℝ := fun σ => match σ.head? with | some v => f v | none => 0
    have hΦ0 : ∀ σ, 0 ≤ Φ σ := fun σ => by
      dsimp only [Φ]; cases σ.head? with | none => exact le_rfl | some v => exact hf v
    rw [y1_curVal_eq_path P f, SCForest.cond_path_mass P hd Φ j u hlive]
    obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.1 hlive
    have hex : ∀ v ∈ y1_nonrevSet P u j,
        ∃ σ ∈ Walks.liveSet P.GS P.root,
          σ.length = s + j + 1 ∧ SCGreen.barePath P u <:+ σ ∧ σ.head? = some v := by
      intro v hv
      simp only [y1_nonrevSet, hbs, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      obtain ⟨p, hp, hlen, hav⟩ := hv
      obtain ⟨σ, hσ, hhead⟩ := y1_path_ext_live P p hp u bs hbs rfl hav (hlen.symm ▸ hall_j)
      rw [Finset.mem_filter] at hσ
      exact ⟨σ, hσ.1, by omega, hσ.2.2, hhead⟩
    let φ : V → List V := fun v => if h : v ∈ y1_nonrevSet P u j then (hex v h).choose else []
    have hφ_spec : ∀ v ∈ y1_nonrevSet P u j,
        φ v ∈ Walks.liveSet P.GS P.root ∧ (φ v).length = s + j + 1 ∧
        SCGreen.barePath P u <:+ φ v ∧ (φ v).head? = some v := fun v hv => by
      simp only [φ, dif_pos hv]; exact (hex v hv).choose_spec
    have hφ_inj : Set.InjOn φ (y1_nonrevSet P u j) := by
      intro v₁ hv₁ v₂ hv₂ heq
      have h1 := (hφ_spec v₁ hv₁).2.2.2
      have h2 := (hφ_spec v₂ hv₂).2.2.2
      rw [heq] at h1
      rw [h1] at h2
      exact Option.some.inj h2
    have heq_img : ((d : ℝ)⁻¹) ^ j * ∑ v ∈ y1_nonrevSet P u j, f v =
        ∑ σ ∈ (y1_nonrevSet P u j).image φ, ((d : ℝ)⁻¹) ^ j * Φ σ := by
      rw [Finset.sum_image hφ_inj, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv => ?_
      simp only [Φ, (hφ_spec v hv).2.2.2]
    rw [heq_img]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_
      (fun σ _ _ => mul_nonneg (pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _) (hΦ0 σ))
    intro σ hσ
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hσ
    have hs := hφ_spec v hv
    exact Finset.mem_filter.2 ⟨hs.1, hs.2.1, hs.2.2.1⟩
  · rw [if_neg hgood]
    exact DirectedProblem.en_condE_nonneg hR0 j s u

end cond

/-! ### Residue-class charges and linear combination -/

section charges

private def y1_c0 : ℝ := 1 - Real.exp (-1)

private lemma y1_c0_pos : 0 < y1_c0 := by
  unfold y1_c0
  have : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  linarith

/-- Nonnegative path charge at horizon `t` (`static.md:9`). -/
private def y1_IsCharge {d : ℕ} (t n : ℕ) (c C : ℝ) (Z : Word d t → ℝ) : Prop :=
  (∀ w, 0 ≤ Z w) ∧ ∑ w : Word d t, mass d t * Real.exp (c * Z w) ≤ (2 * (n : ℝ) + 2) ^ C

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

private def y1_Xres (f : V → ℝ) (l j : ℕ) : Fn d :=
  SCGreen.compSum j (fun m w' => -SCClkRows.curVal P f m w')
    (fun s w' => -(y1_c0 * y1_qFun P f l j s w'))

private def y1_Zres (f : V → ℝ) (l j : ℕ) : Fn d :=
  fun t w => max 0 (y1_Xres P f l j t w)

private lemma y1_Zres_isCharge (hd : 2 ≤ d) (f : V → ℝ) (hf : ∀ v, 0 ≤ f v ∧ f v ≤ 1)
    {l j : ℕ} (hj : j ≤ l) (t n : ℕ) :
    y1_IsCharge t n (1 / ((j : ℝ) + 1)) 1 (y1_Zres P f l j t) := by
  have hR0 : ∀ m (w : Word d m), 0 ≤ SCClkRows.curVal P f m w := fun m w => by
    unfold SCClkRows.curVal
    cases P.bareRun w with
    | none => exact le_rfl
    | some bs => exact (hf bs.cur).1
  have hR1 : ∀ m (w : Word d m), SCClkRows.curVal P f m w ≤ 1 := fun m w => by
    unfold SCClkRows.curVal
    cases P.bareRun w with
    | none => exact zero_le_one
    | some bs => exact (hf bs.cur).2
  have hres := SCGreen.residue_class_lower hd j one_pos (SCClkRows.curVal P f)
    (y1_qFun P f l j) hR0 hR1 (y1_qFun_nonneg P f (fun v => (hf v).1) l j)
    (y1_qFun_le_condE P hd f (fun v => (hf v).1) hj) (le_refl y1_c0) t
  have hmass : 0 ≤ mass d t := by unfold mass; positivity
  refine ⟨fun w => le_max_left (0 : ℝ) _, ?_⟩
  have hpt : ∀ w : Word d t,
      Real.exp (1 / ((j : ℝ) + 1) * y1_Zres P f l j t w) ≤
        1 + Real.exp (y1_Xres P f l j t w / (((j : ℝ) + 1) * 1)) := by
    intro w
    unfold y1_Zres
    rcases le_total 0 (y1_Xres P f l j t w) with h0 | h0
    · rw [max_eq_right h0, show 1 / ((j : ℝ) + 1) * y1_Xres P f l j t w =
        y1_Xres P f l j t w / (((j : ℝ) + 1) * 1) by ring]
      linarith
    · rw [max_eq_left h0, mul_zero, Real.exp_zero]
      linarith [Real.exp_pos (y1_Xres P f l j t w / (((j : ℝ) + 1) * 1))]
  calc ∑ w : Word d t, mass d t * Real.exp (1 / ((j : ℝ) + 1) * y1_Zres P f l j t w)
      ≤ ∑ w : Word d t,
          mass d t * (1 + Real.exp (y1_Xres P f l j t w / (((j : ℝ) + 1) * 1))) :=
        Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hpt w) hmass
    _ = (∑ _w : Word d t, mass d t) +
          nomE (fun t w => Real.exp (y1_Xres P f l j t w / (((j : ℝ) + 1) * 1))) t := by
        unfold nomE
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun w _ => by ring
    _ ≤ 1 + 1 := by
        rw [y1_sum_mass hd t]
        change nomE (fun t w => Real.exp (y1_Xres P f l j t w / (((j : ℝ) + 1) * 1))) t ≤ 1 at hres
        linarith [hres]
    _ = 2 := by norm_num
    _ ≤ (2 * (n : ℝ) + 2) ^ (1 : ℝ) := by
        rw [Real.rpow_one]
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith

/-- Single-distance bound (`1 ≤ j ≤ l`) splitting prefixes into tail (`t < k + j`),
short-failure (`bareClose l`), and good (`y1_qFun`). -/
private lemma y1_single_j_bound (hd : 2 ≤ d) (f : V → ℝ) (hf : ∀ v, 0 ≤ f v ∧ f v ≤ 1)
    {l j : ℕ} (hj1 : 1 ≤ j) (_hjl : j ≤ l) {t : ℕ} (w : Word d t)
    (hw : (P.bareRun w).isSome = true) :
    ∑ k : Fin t, ∑ v ∈ y1_nonrevSet P (SCGreen.wpre w k.1 k.2.le) j, f v ≤
      ((d : ℝ) ^ j / y1_c0) * ∑ k : Fin t, f (AH.pivAt P w k) +
      ((j : ℝ) * ((d : ℝ) + 1) ^ j + (d : ℝ) ^ j / y1_c0) +
      ((d : ℝ) + 1) ^ j * (1 + cumSum P.bareLiveP (P.bareCloseInd l) t w) +
      ((d : ℝ) ^ j / y1_c0) * y1_Zres P f l j t w := by
  classical
  have hc0 : 0 < y1_c0 := y1_c0_pos
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hdj : (0 : ℝ) ≤ (d : ℝ) ^ j := by positivity
  have hd1j : (0 : ℝ) ≤ ((d : ℝ) + 1) ^ j := by positivity
  -- Termwise split into tail, close, and good prefixes
  have hsplit : ∀ k : Fin t,
      ∑ v ∈ y1_nonrevSet P (SCGreen.wpre w k.1 k.2.le) j, f v ≤
        (if t < k.1 + j then ((d : ℝ) + 1) ^ j else 0) +
        ((d : ℝ) + 1) ^ j * P.bareCloseInd l k.1 (SCGreen.wpre w k.1 k.2.le) +
        (if k.1 + j ≤ t then (d : ℝ) ^ j * y1_qFun P f l j k.1 (SCGreen.wpre w k.1 k.2.le)
          else 0) := by
    intro k
    have hcard := y1_sum_nonrevSet_le P (SCGreen.wpre w k.1 k.2.le) j hf
    have hci0 : 0 ≤ P.bareCloseInd l k.1 (SCGreen.wpre w k.1 k.2.le) := by
      unfold DirectedProblem.bareCloseInd; split_ifs <;> norm_num
    have hq0 := y1_qFun_nonneg P f (fun v => (hf v).1) l j k.1 (SCGreen.wpre w k.1 k.2.le)
    by_cases htail : t < k.1 + j
    · rw [if_pos htail, if_neg (by omega)]
      nlinarith [mul_nonneg hd1j hci0]
    · have hle : k.1 + j ≤ t := by omega
      rw [if_neg htail, if_pos hle, zero_add]
      by_cases hcl : P.bareClose l (SCGreen.wpre w k.1 k.2.le)
      · have hci : P.bareCloseInd l k.1 (SCGreen.wpre w k.1 k.2.le) = 1 := by
          unfold DirectedProblem.bareCloseInd; exact if_pos hcl
        rw [hci, mul_one]
        nlinarith [mul_nonneg hdj hq0]
      · have hlive : P.bareLiveP k.1 (SCGreen.wpre w k.1 k.2.le) :=
          y1_bareLive_wpre P w hw k.1 k.2.le
        have hqeq : (d : ℝ) ^ j * y1_qFun P f l j k.1 (SCGreen.wpre w k.1 k.2.le) =
            ∑ v ∈ y1_nonrevSet P (SCGreen.wpre w k.1 k.2.le) j, f v := by
          unfold y1_qFun
          rw [if_pos ⟨hlive, hcl⟩, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hd0.ne', one_pow,
            one_mul]
        rw [hqeq]
        nlinarith [mul_nonneg hd1j hci0]
  -- Part 1: at most `j` tail indices `t < k + j`
  have hpart1 : (∑ k : Fin t, if t < k.1 + j then ((d : ℝ) + 1) ^ j else 0) ≤
      (j : ℝ) * ((d : ℝ) + 1) ^ j := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hd1j
    have hc : (Finset.univ.filter fun k : Fin t => t < k.1 + j).card ≤ j := by
      let ψ : Fin t → ℕ := fun k => t - 1 - k.1
      have hinj : Set.InjOn ψ (Finset.univ.filter fun k : Fin t => t < k.1 + j) := by
        intro k₁ _ k₂ _ heq
        exact Fin.ext (by dsimp [ψ] at heq; omega)
      have himg : (Finset.univ.filter fun k : Fin t => t < k.1 + j).image ψ ⊆ Finset.range j := by
        intro m hm
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact Finset.mem_range.2 (by dsimp [ψ]; omega)
      calc (Finset.univ.filter fun k : Fin t => t < k.1 + j).card
          = ((Finset.univ.filter fun k : Fin t => t < k.1 + j).image ψ).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range j).card := Finset.card_le_card himg
        _ = j := Finset.card_range j
    exact_mod_cast hc
  -- Part 2: short-failure charge `cumSum bareCloseInd`
  have hpart2 : (∑ k : Fin t, ((d : ℝ) + 1) ^ j * P.bareCloseInd l k.1 (SCGreen.wpre w k.1 k.2.le)) ≤
      ((d : ℝ) + 1) ^ j * (1 + cumSum P.bareLiveP (P.bareCloseInd l) t w) := by
    rw [← Finset.mul_sum, ← y1_cumSum_eq_sum P (P.bareCloseInd l) w hw]
    nlinarith
  -- Part 3: good prefixes via `y1_Xres` and `y1_Zres`
  have hpart3 : (∑ k : Fin t, if k.1 + j ≤ t then
        (d : ℝ) ^ j * y1_qFun P f l j k.1 (SCGreen.wpre w k.1 k.2.le) else 0) ≤
      ((d : ℝ) ^ j / y1_c0) * (∑ k : Fin t, f (AH.pivAt P w k) + 1 + y1_Zres P f l j t w) := by
    -- Reindex `∑ k : Fin t` into `∑ s ∈ range (t + 1)`
    have hqsum : (∑ k : Fin t, if k.1 + j ≤ t then
          y1_qFun P f l j k.1 (SCGreen.wpre w k.1 k.2.le) else 0) =
        ∑ s ∈ Finset.range (t + 1), if s + j ≤ t then
          SCGreen.preVal (y1_qFun P f l j) w s else 0 := by
      rw [Finset.sum_range_succ, if_neg (by omega : ¬ t + j ≤ t), add_zero]
      have hcongr : (∑ k : Fin t, if k.1 + j ≤ t then
            y1_qFun P f l j k.1 (SCGreen.wpre w k.1 k.2.le) else 0) =
          ∑ k : Fin t,
            (fun s => if s + j ≤ t then SCGreen.preVal (y1_qFun P f l j) w s else 0) k.1 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [SCGreen.preVal, dif_pos k.2.le]
      rw [hcongr]
      exact Fin.sum_univ_eq_sum_range
        (fun s => if s + j ≤ t then SCGreen.preVal (y1_qFun P f l j) w s else 0) t
    -- Expand `y1_Xres`
    have hxexp : y1_Xres P f l j t w =
        y1_c0 * (∑ s ∈ Finset.range (t + 1), if s + j ≤ t then
          SCGreen.preVal (y1_qFun P f l j) w s else 0) -
        ∑ s ∈ Finset.range (t + 1), if s + j ≤ t then
          SCGreen.preVal (SCClkRows.curVal P f) w (s + j) else 0 := by
      unfold y1_Xres SCGreen.compSum
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases h : s + j ≤ t
      · rw [if_pos h, if_pos h, if_pos h]
        simp only [SCGreen.preVal, dif_pos h, dif_pos (by omega : s ≤ t)]
        ring
      · simp [h]
    -- Bound the shifted `R` sum by `∑ k, f (pivAt P w k) + 1`
    have hRsum : (∑ s ∈ Finset.range (t + 1), if s + j ≤ t then
          SCGreen.preVal (SCClkRows.curVal P f) w (s + j) else 0) ≤
        ∑ k : Fin t, f (AH.pivAt P w k) + 1 := by
      have hpre0 : ∀ m, 0 ≤ SCGreen.preVal (SCClkRows.curVal P f) w m := by
        intro m
        unfold SCGreen.preVal SCClkRows.curVal
        split_ifs
        · cases P.bareRun _ with
          | none => exact le_rfl
          | some bs => exact (hf bs.cur).1
        · exact le_rfl
      rw [← Finset.sum_filter]
      have hinj : Set.InjOn (fun s => s + j)
          ((Finset.range (t + 1)).filter fun s => s + j ≤ t) :=
        fun _ _ _ _ h => Nat.add_right_cancel h
      have himg : ((Finset.range (t + 1)).filter fun s => s + j ≤ t).image (fun s => s + j) ⊆
          Finset.range (t + 1) := by
        intro m hm
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hm
        exact Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.mem_filter.1 hs).2)
      calc ∑ s ∈ (Finset.range (t + 1)).filter (fun s => s + j ≤ t),
            SCGreen.preVal (SCClkRows.curVal P f) w (s + j)
          = ∑ m ∈ ((Finset.range (t + 1)).filter (fun s => s + j ≤ t)).image (fun s => s + j),
              SCGreen.preVal (SCClkRows.curVal P f) w m := (Finset.sum_image hinj).symm
        _ ≤ ∑ m ∈ Finset.range (t + 1), SCGreen.preVal (SCClkRows.curVal P f) w m :=
            Finset.sum_le_sum_of_subset_of_nonneg himg fun m _ _ => hpre0 m
        _ = (∑ m ∈ Finset.range t, SCGreen.preVal (SCClkRows.curVal P f) w m) +
              SCGreen.preVal (SCClkRows.curVal P f) w t := Finset.sum_range_succ _ t
        _ ≤ ∑ k : Fin t, f (AH.pivAt P w k) + 1 := by
            have h1 : ∑ m ∈ Finset.range t, SCGreen.preVal (SCClkRows.curVal P f) w m =
                ∑ k : Fin t, f (AH.pivAt P w k) := by
              rw [← Fin.sum_univ_eq_sum_range (fun m => SCGreen.preVal (SCClkRows.curVal P f) w m)]
              refine Finset.sum_congr rfl fun k _ => ?_
              unfold SCGreen.preVal SCClkRows.curVal
              rw [dif_pos k.2.le]
              obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.1 (y1_bareLive_wpre P w hw k.1 k.2.le)
              rw [hbs, y1_pivAt_eq_cur P w k hbs]
            have h2 : SCGreen.preVal (SCClkRows.curVal P f) w t ≤ 1 := by
              unfold SCGreen.preVal SCClkRows.curVal
              rw [dif_pos le_rfl]
              cases P.bareRun _ with
              | none => exact zero_le_one
              | some bs => exact (hf bs.cur).2
            linarith
    have hxz : y1_Xres P f l j t w ≤ y1_Zres P f l j t w := le_max_right 0 _
    have hqle : y1_c0 * (∑ k : Fin t, if k.1 + j ≤ t then
          y1_qFun P f l j k.1 (SCGreen.wpre w k.1 k.2.le) else 0) ≤
        ∑ k : Fin t, f (AH.pivAt P w k) + 1 + y1_Zres P f l j t w := by
      rw [hqsum]; linarith
    have hpull : (∑ k : Fin t, if k.1 + j ≤ t then
          (d : ℝ) ^ j * y1_qFun P f l j k.1 (SCGreen.wpre w k.1 k.2.le) else 0) =
        (d : ℝ) ^ j * ∑ k : Fin t, if k.1 + j ≤ t then
          y1_qFun P f l j k.1 (SCGreen.wpre w k.1 k.2.le) else 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
    rw [hpull, div_mul_eq_mul_div, le_div_iff₀ hc0]
    calc (d : ℝ) ^ j * (∑ k : Fin t, if k.1 + j ≤ t then
            y1_qFun P f l j k.1 (SCGreen.wpre w k.1 k.2.le) else 0) * y1_c0
        = (d : ℝ) ^ j * (y1_c0 * ∑ k : Fin t, if k.1 + j ≤ t then
            y1_qFun P f l j k.1 (SCGreen.wpre w k.1 k.2.le) else 0) := by ring
      _ ≤ (d : ℝ) ^ j * (∑ k : Fin t, f (AH.pivAt P w k) + 1 + y1_Zres P f l j t w) :=
          mul_le_mul_of_nonneg_left hqle hdj
  calc ∑ k : Fin t, ∑ v ∈ y1_nonrevSet P (SCGreen.wpre w k.1 k.2.le) j, f v
      ≤ (∑ k : Fin t, if t < k.1 + j then ((d : ℝ) + 1) ^ j else 0) +
        (∑ k : Fin t, ((d : ℝ) + 1) ^ j * P.bareCloseInd l k.1 (SCGreen.wpre w k.1 k.2.le)) +
        (∑ k : Fin t, if k.1 + j ≤ t then
          (d : ℝ) ^ j * y1_qFun P f l j k.1 (SCGreen.wpre w k.1 k.2.le) else 0) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun k _ => hsplit k
    _ ≤ (j : ℝ) * ((d : ℝ) + 1) ^ j +
        ((d : ℝ) + 1) ^ j * (1 + cumSum P.bareLiveP (P.bareCloseInd l) t w) +
        ((d : ℝ) ^ j / y1_c0) * (∑ k : Fin t, f (AH.pivAt P w k) + 1 + y1_Zres P f l j t w) := by
        linarith
    _ = ((d : ℝ) ^ j / y1_c0) * ∑ k : Fin t, f (AH.pivAt P w k) +
        ((j : ℝ) * ((d : ℝ) + 1) ^ j + (d : ℝ) ^ j / y1_c0) +
        ((d : ℝ) + 1) ^ j * (1 + cumSum P.bareLiveP (P.bareCloseInd l) t w) +
        ((d : ℝ) ^ j / y1_c0) * y1_Zres P f l j t w := by ring

/-- Finite positive linear combination of charges plus a constant is a charge, via convexity of
`exp` (`static.md:10`). -/
private lemma y1_charge_lincomb {m t n : ℕ} {β rmin A C0 : ℝ} (hβ : 0 ≤ β)
    (hrmin : 0 < rmin) (hA : 1 ≤ A) (α r : ℕ → ℝ) (Y : ℕ → Word d t → ℝ)
    (hα0 : ∀ i ∈ Finset.range (m + 1), 0 ≤ α i)
    (hαA : ∀ i ∈ Finset.range (m + 1), α i ≤ A)
    (hr : ∀ i ∈ Finset.range (m + 1), rmin ≤ r i)
    (hY : ∀ i ∈ Finset.range (m + 1), y1_IsCharge t n (r i) C0 (Y i)) :
    let c := rmin / (((m : ℝ) + 1) * A)
    y1_IsCharge t n c (C0 + c * β / Real.log 2)
      (fun w => β + ∑ i ∈ Finset.range (m + 1), α i * Y i w) := by
  intro c
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hA0 : (0 : ℝ) < A := by linarith
  have hc0 : 0 < c := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmass : 0 ≤ mass d t := by unfold mass; positivity
  have h2n : (2 : ℝ) ≤ 2 * (n : ℝ) + 2 := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  have h2npos : (0 : ℝ) < 2 * (n : ℝ) + 2 := by linarith
  refine ⟨fun w => add_nonneg hβ (Finset.sum_nonneg fun i hi =>
      mul_nonneg (hα0 i hi) ((hY i hi).1 w)), ?_⟩
  have hwts : ∑ _i ∈ Finset.range (m + 1), (1 / ((m : ℝ) + 1)) = 1 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    field_simp
  have hpt : ∀ w : Word d t,
      Real.exp (c * (β + ∑ i ∈ Finset.range (m + 1), α i * Y i w)) ≤
        Real.exp (c * β) *
          ∑ i ∈ Finset.range (m + 1), (1 / ((m : ℝ) + 1)) * Real.exp (r i * Y i w) := by
    intro w
    have hJ := convexOn_exp.map_sum_le (t := Finset.range (m + 1))
      (w := fun _ => 1 / ((m : ℝ) + 1))
      (p := fun i => c * ((m : ℝ) + 1) * α i * Y i w)
      (fun _ _ => by positivity) hwts (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul] at hJ
    have heq : c * (β + ∑ i ∈ Finset.range (m + 1), α i * Y i w) =
        c * β + ∑ i ∈ Finset.range (m + 1),
          (1 / ((m : ℝ) + 1)) * (c * ((m : ℝ) + 1) * α i * Y i w) := by
      rw [mul_add, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      field_simp
    rw [heq, Real.exp_add]
    refine mul_le_mul_of_nonneg_left (hJ.trans (Finset.sum_le_sum fun i hi => ?_))
      (Real.exp_pos _).le
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have hcoeff : c * ((m : ℝ) + 1) * α i ≤ r i := by
      have h1 : c * ((m : ℝ) + 1) = rmin / A := by
        dsimp [c]; field_simp
      rw [h1]
      have h2 : rmin / A * α i ≤ rmin := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hA0]
        exact mul_le_mul_of_nonneg_left (hαA i hi) hrmin.le
      exact h2.trans (hr i hi)
    exact mul_le_mul_of_nonneg_right hcoeff ((hY i hi).1 w)
  have hexpβ : Real.exp (c * β) ≤ (2 * (n : ℝ) + 2) ^ (c * β / Real.log 2) := by
    calc Real.exp (c * β)
        = (2 : ℝ) ^ (c * β / Real.log 2) := by
          rw [Real.rpow_def_of_pos (by norm_num)]
          congr 1; field_simp
      _ ≤ (2 * (n : ℝ) + 2) ^ (c * β / Real.log 2) :=
          Real.rpow_le_rpow (by norm_num) h2n (by positivity)
  calc ∑ w : Word d t, mass d t * Real.exp (c * (β + ∑ i ∈ Finset.range (m + 1), α i * Y i w))
      ≤ ∑ w : Word d t, mass d t * (Real.exp (c * β) *
          ∑ i ∈ Finset.range (m + 1), (1 / ((m : ℝ) + 1)) * Real.exp (r i * Y i w)) :=
        Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hpt w) hmass
    _ = Real.exp (c * β) * ∑ i ∈ Finset.range (m + 1), (1 / ((m : ℝ) + 1)) *
          ∑ w : Word d t, mass d t * Real.exp (r i * Y i w) := by
        rw [Finset.mul_sum]
        conv_lhs =>
          arg 2; ext w
          rw [← mul_assoc, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun w _ => by ring
    _ ≤ Real.exp (c * β) * ∑ _i ∈ Finset.range (m + 1),
          (1 / ((m : ℝ) + 1)) * (2 * (n : ℝ) + 2) ^ C0 :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hY i hi).2 (by positivity))
          (Real.exp_pos _).le
    _ = Real.exp (c * β) * (2 * (n : ℝ) + 2) ^ C0 := by
        rw [← Finset.sum_mul, hwts, one_mul]
    _ ≤ (2 * (n : ℝ) + 2) ^ (c * β / Real.log 2) * (2 * (n : ℝ) + 2) ^ C0 :=
        mul_le_mul_of_nonneg_right hexpβ (Real.rpow_nonneg h2npos.le C0)
    _ = (2 * (n : ℝ) + 2) ^ (C0 + c * β / Real.log 2) := by
        rw [← Real.rpow_add h2npos, add_comm (c * β / Real.log 2) C0]

end charges

/-! ### Main theorem `[Y1]` -/

/-- **[Y1]** (`static.md:13–20`; frozen signature of `N.y1`, `SCStaticNodes.lean:45`). -/
theorem y1_proof {d : ℕ} (hd : 2 ≤ d) : Y1Stmt d := by
  classical
  intro l
  have hc0 : 0 < y1_c0 := y1_c0_pos
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let M : ℝ := max ((l : ℝ) * (d : ℝ) ^ l) 1
  have hM0 : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  let Cl : ℝ := ((l : ℝ) + 1) + ((l : ℝ) + 1) * ∑ j ∈ Finset.Icc 1 l, (d : ℝ) ^ j / y1_c0
  let β : ℝ := ((l : ℝ) + 1) *
    ∑ j ∈ Finset.Icc 1 l, ((j : ℝ) * ((d : ℝ) + 1) ^ j + (d : ℝ) ^ j / y1_c0)
  let α : ℕ → ℝ := fun i =>
    if i = 0 then ((l : ℝ) + 1) * ∑ j ∈ Finset.Icc 1 l, ((d : ℝ) + 1) ^ j
    else ((l : ℝ) + 1) * ((d : ℝ) ^ i / y1_c0)
  let r : ℕ → ℝ := fun i => if i = 0 then 1 / (2 * M) else 1 / ((i : ℝ) + 1)
  let rmin : ℝ := min (1 / (2 * M)) (1 / ((l : ℝ) + 1))
  let A : ℝ := max 1 (∑ i ∈ Finset.range (l + 1), α i)
  let c : ℝ := rmin / (((l : ℝ) + 1) * A)
  let C0 : ℝ := 1 + 1 / (2 * M * Real.log 2)
  let C : ℝ := C0 + c * β / Real.log 2
  have hα0 : ∀ i, 0 ≤ α i := fun i => by
    dsimp [α]; split_ifs
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
    · positivity
  have hβ0 : 0 ≤ β :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
  have hCl0 : 0 ≤ Cl :=
    add_nonneg (by positivity) (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity))
  have hrmin0 : 0 < rmin := lt_min (by positivity) (by positivity)
  have hA1 : 1 ≤ A := le_max_left _ _
  have hc_pos : 0 < c := by
    have : (0 : ℝ) < A := by linarith
    positivity
  refine ⟨Cl, c, C, hCl0, hc_pos, ?_⟩
  intro V _ _ P n _ _ f hf
  let Y : ℕ → Fn d := fun i t w =>
    if i = 0 then 1 + cumSum P.bareLiveP (P.bareCloseInd l) t w
    else y1_Zres P f l i t w
  let Z : Fn d := fun t w => β + ∑ i ∈ Finset.range (l + 1), α i * Y i t w
  have hcharge : ∀ t : ℕ, y1_IsCharge t n c C (Z t) := by
    intro t
    refine y1_charge_lincomb hβ0 hrmin0 hA1 α r (fun i => Y i t)
      (fun i _ => hα0 i)
      (fun i hi => (Finset.single_le_sum (fun j _ => hα0 j) hi).trans (le_max_right _ _))
      (fun i hi => ?_)
      (fun i hi => ?_)
    · dsimp [r, rmin]
      split_ifs
      · exact min_le_left _ _
      · refine (min_le_right _ _).trans ?_
        have hil : (i : ℝ) + 1 ≤ (l : ℝ) + 1 := by
          have : i ≤ l := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
          exact_mod_cast Nat.add_le_add_right this 1
        exact one_div_le_one_div_of_le (by positivity) hil
    · dsimp [r, Y]
      split_ifs with hi0
      · have hu : UnifRem P.bareLiveP (P.bareCloseInd l) M := fun k s u =>
          (P.bareClose_sum hd l k s u).trans (le_max_left _ _)
        have hci0 : ∀ s (u : Word d s), 0 ≤ P.bareCloseInd l s u := fun s u => by
          unfold DirectedProblem.bareCloseInd; split_ifs <;> norm_num
        have hc := SCForest.isCharge_of_unifRem P (P.bareCloseInd l) hci0 hM0 hu t n
        exact ⟨fun w => by linarith [hc.1 w], hc.2⟩
      · have hil : i ≤ l := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        have hres := y1_Zres_isCharge P hd f hf hil t n
        refine ⟨hres.1, hres.2.trans ?_⟩
        have h2n : (1 : ℝ) ≤ 2 * (n : ℝ) + 2 := by
          have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
        have hC0 : (1 : ℝ) ≤ C0 := by
          dsimp [C0]
          have hnn : 0 ≤ 1 / (2 * M * Real.log 2) := by positivity
          linarith
        exact Real.rpow_le_rpow_of_exponent_le h2n hC0
  refine ⟨Z, fun t w => (hcharge t).1 w, fun t => ?_, fun t w hlive => ?_⟩
  · calc ∑ w : Word d t, (if P.live w then mass d t * Real.exp (c * Z t w) else 0)
        ≤ ∑ w : Word d t, mass d t * Real.exp (c * Z t w) :=
          Finset.sum_le_sum fun w _ => by
            split_ifs
            · exact le_rfl
            · exact mul_nonneg (by unfold mass; positivity) (Real.exp_pos _).le
      _ ≤ (2 * (n : ℝ) + 2) ^ C := (hcharge t).2
  · obtain ⟨st, hst⟩ := Option.isSome_iff_exists.1 hlive
    obtain ⟨bs, hbs, -, -, -⟩ := P.live_bare w st hst
    have hbw : (P.bareRun w).isSome = true := by simp [hbs]
    have hdecomp := y1_ballSum_decomp P l w hbw (fun v => (hf v).1)
    have hsumj :
        (∑ j ∈ Finset.Icc 1 l,
            ∑ k : Fin t, ∑ v ∈ y1_nonrevSet P (SCGreen.wpre w k.1 k.2.le) j, f v) ≤
        (∑ j ∈ Finset.Icc 1 l, (d : ℝ) ^ j / y1_c0) * ∑ k : Fin t, f (AH.pivAt P w k) +
        (∑ j ∈ Finset.Icc 1 l, ((j : ℝ) * ((d : ℝ) + 1) ^ j + (d : ℝ) ^ j / y1_c0)) +
        (∑ j ∈ Finset.Icc 1 l, ((d : ℝ) + 1) ^ j) *
          (1 + cumSum P.bareLiveP (P.bareCloseInd l) t w) +
        ∑ j ∈ Finset.Icc 1 l, ((d : ℝ) ^ j / y1_c0) * y1_Zres P f l j t w := by
      have h1 := Finset.sum_le_sum (s := Finset.Icc 1 l) fun j hj =>
        y1_single_j_bound P hd f hf (Finset.mem_Icc.1 hj).1 (Finset.mem_Icc.1 hj).2 w hbw
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul] at h1 ⊢
      exact h1
    have hZeq : Z t w = β +
        ((l : ℝ) + 1) * (∑ j ∈ Finset.Icc 1 l, ((d : ℝ) + 1) ^ j) *
          (1 + cumSum P.bareLiveP (P.bareCloseInd l) t w) +
        ((l : ℝ) + 1) * ∑ j ∈ Finset.Icc 1 l, ((d : ℝ) ^ j / y1_c0) * y1_Zres P f l j t w := by
      have hrange : Finset.range (l + 1) = insert 0 (Finset.Icc 1 l) := by
        ext i
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
        omega
      have h0not : (0 : ℕ) ∉ Finset.Icc 1 l := by simp
      dsimp only [Z]
      rw [hrange, Finset.sum_insert h0not]
      have h0term : α 0 * Y 0 t w =
          ((l : ℝ) + 1) * (∑ j ∈ Finset.Icc 1 l, ((d : ℝ) + 1) ^ j) *
            (1 + cumSum P.bareLiveP (P.bareCloseInd l) t w) := by
        simp [α, Y]
      have hrest : ∑ j ∈ Finset.Icc 1 l, α j * Y j t w =
          ((l : ℝ) + 1) * ∑ j ∈ Finset.Icc 1 l, ((d : ℝ) ^ j / y1_c0) * y1_Zres P f l j t w := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj0 : j ≠ 0 := by have := (Finset.mem_Icc.1 hj).1; omega
        simp only [α, Y, if_neg hj0]
        ring
      rw [h0term, hrest]
      ring
    have hmul := mul_le_mul_of_nonneg_left hsumj (by positivity : (0 : ℝ) ≤ (l : ℝ) + 1)
    rw [hZeq]
    dsimp only [Cl, β]
    linarith

end N
end SCStatic
end CritFPTAS
