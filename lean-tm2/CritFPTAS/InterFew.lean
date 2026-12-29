import CritFPTAS.InterExc
import CritFPTAS.InterVal
import CritFPTAS.InterRun

/-!
# `few_changes`, part 4: the prefix potential and the proof

For a fixed vertex-simple path `P` and a sign sequence `σ`, the potential `Psi σ` of a reversed
prefix `R = v :: u :: _` of the walk (current dart `(u, v)`) is zero unless `R` is vertex-simple
and the recorded comparisons are a prefix of `σ`; otherwise, with `τ` the comparisons of `σ` still
to come and `b` the endpoint budget (number of endpoints of `P` not yet visited, plus one):

* at an endpoint of `P`, or in an untracked excursion: the common bound `Λ_b` (`Lam`);
* along `P` (a mark) at position `pos v`, heading `dir`: the mark value `MkL`;
* in a tracked excursion (started at an exit at an internal vertex, no endpoint since): the
  excursion functional `Hn` with arrival values `φ` (`R_s`-side of the exit, then `Wv`) and endpoint
  value `Λ_{b-1}`.

`Psi_step` is the one-step inequality of `walkMass_le_potr`; with `Psi_final` (`Ψ(Q.reverse) = 1`
when the record of `Q` is `σ`) and `Psi_start` (`Ψ [u₁, u₀] ≤ Λ_3 σ`) this bounds the walk mass of
every comparison sequence by `Λ_3 σ ≤ M ψ₂^{pairs σ}`; summing over the sign sequences with few
changes (`sum_pairs_le`) gives `few_changes_gen`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.FewCh

open CritFPTAS.Intersection CritFPTAS.IntersectionBound CritFPTAS.InterSpectral Finset

section Potential

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (P : List V) (d : ℕ) (σ : List Bool)

/-- The excursion kernel on the ports of `P` (all lengths up to `|V| + 1`). -/
noncomputable def RkP : PortI P.length d → PortI P.length d → ℝ := Rk G P d (Fintype.card V + 1)

/-- Excursions to an endpoint of `P`. -/
noncomputable def EkP : PortI P.length d → ℝ := Ek G P d (Fintype.card V + 1)

/-- The common bound `Λ_b`. -/
noncomputable def LamP (b : ℕ) (τ : List Bool) : ℝ := Lam (RkP G P d) (EkP G P d) b τ

/-- The endpoint budget: endpoints of `P` not in `R`, plus one. -/
noncomputable def budget (R : List V) : ℕ :=
  ((univ.filter (fun e => IsEnd P e)).filter (fun e => e ∉ R)).card + 1

/-- A port vector read at the based dart `(v, w)`. -/
noncomputable def atPort (g : PortI P.length d → ℝ) (v w : V) : ℝ :=
  ∑ x, if toN x = portN G P v w then g x else 0

/-- Arrival values in a tracked excursion with exit position `p` and next comparison `s`. -/
noncomputable def phiE (p : ℕ) (s : Bool) (W : PortI P.length d → ℝ) (a b : V) : ℝ :=
  atPort G P d (fun x => if sgnOK s p x.1 then W x else 0) b a

/-- The value in a tracked excursion. -/
noncomputable def excVal (b : ℕ) (τ : List Bool) (ox : Option V) (N : ℕ) (u v : V) : ℝ :=
  match τ, ox with
  | s :: τ', some x => Hn G P d (phiE G P d (pos P x) s
      (Wv (RkP G P d) (EkP G P d) (LamP G P d (b - 1)) τ')) (LamP G P d (b - 1) τ') N u v
  | _, _ => 1

/-- The value of a reversed prefix (ignoring the simplicity and prefix conditions). -/
noncomputable def valR (R : List V) : ℝ :=
  match R with
  | v :: u :: _ =>
    if IsEnd P v then
      LamP G P d (budget P R) (if (run P R.reverse).started then
        (σ.drop (run P R.reverse).cmps.length).tail else σ.drop (run P R.reverse).cmps.length)
    else if PE P u v then
      MkL (RkP G P d) (EkP G P d) (LamP G P d (budget P R - 1))
        (σ.drop (run P R.reverse).cmps.length) (pos P v) (decide (pos P u < pos P v))
    else if (run P R.reverse).trk then
      excVal G P d (budget P R) (σ.drop (run P R.reverse).cmps.length) (run P R.reverse).lastEx
        (Fintype.card V + 1 - R.length) u v
    else
      LamP G P d (budget P R) (if (run P R.reverse).started then
        (σ.drop (run P R.reverse).cmps.length).tail else σ.drop (run P R.reverse).cmps.length)
  | _ => 0

/-- **The prefix potential.** -/
noncomputable def Psi (R : List V) : ℝ :=
  if R.Nodup ∧ (run P R.reverse).cmps <+: σ then valR G P d σ R else 0

/-! ### Unfolding -/

section Unfold

variable {G P d σ}
variable (v u : V) (R : List V)

theorem valR_end (h : IsEnd P v) : valR G P d σ (v :: u :: R) =
    LamP G P d (budget P (v :: u :: R)) (if (run P (v :: u :: R).reverse).started then
      (σ.drop (run P (v :: u :: R).reverse).cmps.length).tail
      else σ.drop (run P (v :: u :: R).reverse).cmps.length) := by
  simp only [valR, if_pos h]

theorem valR_mark (h1 : ¬ IsEnd P v) (h2 : PE P u v) : valR G P d σ (v :: u :: R) =
    MkL (RkP G P d) (EkP G P d) (LamP G P d (budget P (v :: u :: R) - 1))
      (σ.drop (run P (v :: u :: R).reverse).cmps.length) (pos P v)
      (decide (pos P u < pos P v)) := by
  simp only [valR, if_neg h1, if_pos h2]

theorem valR_exc (h1 : ¬ IsEnd P v) (h2 : ¬ PE P u v)
    (h3 : (run P (v :: u :: R).reverse).trk = true) : valR G P d σ (v :: u :: R) =
    excVal G P d (budget P (v :: u :: R)) (σ.drop (run P (v :: u :: R).reverse).cmps.length)
      (run P (v :: u :: R).reverse).lastEx (Fintype.card V + 1 - (v :: u :: R).length) u v := by
  simp only [valR, if_neg h1, if_neg h2, h3, if_true]

theorem valR_free (h1 : ¬ IsEnd P v) (h2 : ¬ PE P u v)
    (h3 : ¬ (run P (v :: u :: R).reverse).trk = true) : valR G P d σ (v :: u :: R) =
    LamP G P d (budget P (v :: u :: R)) (if (run P (v :: u :: R).reverse).started then
      (σ.drop (run P (v :: u :: R).reverse).cmps.length).tail
      else σ.drop (run P (v :: u :: R).reverse).cmps.length) := by
  simp only [valR, if_neg h1, if_neg h2]
  rw [if_neg h3]

end Unfold

/-! ### Bookkeeping -/

section Book

variable {G P d}

/-- The comparisons still to come after the next mark start. -/
def tauN (σ : List Bool) (st : MSt V) : List Bool :=
  if st.started then (σ.drop st.cmps.length).tail else σ.drop st.cmps.length

theorem RkP_nonneg (y x : PortI P.length d) : 0 ≤ RkP G P d y x := Rk_nonneg G P d _ y x
theorem EkP_nonneg (y : PortI P.length d) : 0 ≤ EkP G P d y := Ek_nonneg G P d _ y
theorem RkP_symm (y x : PortI P.length d) : RkP G P d y x = RkP G P d x y := Rk_symm G P d _ y x
theorem RkP_row (hd : 2 ≤ d) (hP : IsSPath G P) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (y : PortI P.length d) : ∑ x, RkP G P d y x + EkP G P d y ≤ 1 :=
  Rk_row d hd hP hdeg _ y

theorem LamP_nonneg (b : ℕ) (τ : List Bool) : 0 ≤ LamP G P d b τ :=
  Lam_nonneg RkP_nonneg EkP_nonneg b τ

theorem atPort_nonneg {g : PortI P.length d → ℝ} (hg : ∀ x, 0 ≤ g x) (v w : V) :
    0 ≤ atPort G P d g v w :=
  sum_nonneg fun x _ => by split_ifs; exact hg x; exact le_rfl

theorem phiE_nonneg {W : PortI P.length d → ℝ} (hW : ∀ x, 0 ≤ W x) (p : ℕ) (s : Bool)
    (a b : V) : 0 ≤ phiE G P d p s W a b :=
  atPort_nonneg (fun x => by split_ifs; exact hW x; exact le_rfl) b a

theorem one_le_budget (R : List V) : 1 ≤ budget P R := by unfold budget; omega

theorem budget_cons_of_not_end {w : V} (h : ¬ IsEnd P w) (R : List V) :
    budget P (w :: R) = budget P R := by
  unfold budget
  congr 2
  ext e
  simp only [mem_filter, mem_univ, true_and, List.mem_cons, not_or]
  constructor
  · rintro ⟨h1, -, h3⟩; exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩; exact ⟨h1, fun he => h (he ▸ h1), h3⟩

theorem budget_cons_of_end {w : V} (h : IsEnd P w) {R : List V} (hw : w ∉ R) :
    budget P (w :: R) + 1 = budget P R := by
  unfold budget
  have hsub : (univ.filter (fun e => IsEnd P e)).filter (fun e => e ∉ w :: R) =
      ((univ.filter (fun e => IsEnd P e)).filter (fun e => e ∉ R)).erase w := by
    ext e
    simp only [mem_filter, mem_univ, true_and, List.mem_cons, not_or, mem_erase]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1, h3⟩
    · rintro ⟨h2, h1, h3⟩; exact ⟨h1, h2, h3⟩
  rw [hsub, card_erase_of_mem (by simp [h, hw])]
  have : 0 < ((univ.filter (fun e => IsEnd P e)).filter (fun e => e ∉ R)).card :=
    card_pos.2 ⟨w, by simp [h, hw]⟩
  omega

theorem card_ends_le : (univ.filter (fun e => IsEnd P e)).card ≤ 2 := by
  have hsub : (univ.filter (fun e => IsEnd P e)).image (pos P) ⊆ {0, P.length - 1} := by
    intro i hi
    obtain ⟨e, he, rfl⟩ := mem_image.1 hi
    have := (mem_filter.1 he).2
    simp only [mem_insert, mem_singleton]
    rcases this.2 with h | h <;> [left; right] <;> omega
  have hinj : Set.InjOn (pos P) (univ.filter (fun e => IsEnd P e) : Finset V) := by
    intro a ha b hb h
    exact pos_inj (mem_filter.1 ha).2.1 (mem_filter.1 hb).2.1 h
  rw [← card_image_of_injOn hinj]
  exact (card_le_card hsub).trans (card_le_two)

theorem budget_le_three (R : List V) : budget P R ≤ 3 := by
  unfold budget
  have := card_le_card (filter_subset (fun e => e ∉ R) (univ.filter (fun e => IsEnd P e)))
  have := card_ends_le (P := P)
  omega

omit [Fintype V] in
theorem prefix_of_append {l l' σ : List Bool} (h : l ++ l' <+: σ) : l <+: σ :=
  (List.prefix_append l l').trans h

omit [Fintype V] in
theorem drop_succ_of_prefix {l σ : List Bool} {s : Bool} {τ' : List Bool}
    (hd : σ.drop l.length = s :: τ') (c : Bool) :
    σ.drop (l ++ [c]).length = τ' := by
  rw [List.length_append, List.length_singleton, ← List.tail_drop, hd]; rfl

omit [Fintype V] in
theorem append_prefix_iff {l σ : List Bool} (hl : l <+: σ) {s : Bool} {τ' : List Bool}
    (hd : σ.drop l.length = s :: τ') (c : Bool) : l ++ [c] <+: σ ↔ c = s := by
  have hσ : σ = l ++ s :: τ' := by rw [← hd]; exact List.prefix_append_drop hl
  rw [hσ, List.prefix_append_right_inj]
  simp

omit [Fintype V] in
theorem not_append_prefix {l σ : List Bool} (hl : l <+: σ) (hd : σ.drop l.length = [])
    (c : Bool) : ¬ l ++ [c] <+: σ := by
  intro h
  have h1 := h.length_le
  have h2 : σ.length ≤ l.length := by
    have := congrArg List.length hd; simp at this; omega
  simp at h1; omega

theorem tauN_step {st : MSt V} {v : V} (hc : st.cur = some v)
    (hinv : st.lastEx.isSome → st.started = true) (w : V) :
    tauN σ (mstep P st w) = tauN σ st ∨ tauN σ (mstep P st w) = (tauN σ st).tail := by
  have hcm := mstep_cmps P st v w hc
  have hst := mstep_started P st v w hc
  unfold tauN
  rw [hcm, hst]
  by_cases hr : prevPE P st = false ∧ PE P v w
  · rw [if_pos hr]
    cases hx : st.lastEx with
    | some x =>
      have hs : st.started = true := hinv (by simp [hx])
      right
      simp only [cmpAt, hs, Bool.true_or, if_true, List.length_append, List.length_singleton,
        ← List.tail_drop]
    | none =>
      simp only [cmpAt, hr.2, decide_true, Bool.or_true, if_true]
      by_cases hs : st.started = true
      · left; simp [hs]
      · right; simp [hs]
  · rw [if_neg hr]
    by_cases hs : st.started = true
    · left; simp [hs]
    · by_cases hvw : PE P v w
      · right; simp [hs, hvw]
      · left; simp [hs, hvw]

theorem valR_nil {v u : V} {R : List V}
    (h : σ.drop (run P (v :: u :: R).reverse).cmps.length = []) :
    valR G P d σ (v :: u :: R) = 1 := by
  have hb := one_le_budget (P := P) (v :: u :: R)
  obtain ⟨c, hc⟩ : ∃ c, budget P (v :: u :: R) = c + 1 := ⟨_, (Nat.sub_add_cancel hb).symm⟩
  by_cases h1 : IsEnd P v
  · rw [valR_end v u R h1, h, hc]; split_ifs <;> rfl
  · by_cases h2 : PE P u v
    · rw [valR_mark v u R h1 h2, h]; rfl
    · by_cases h3 : (run P (v :: u :: R).reverse).trk = true
      · rw [valR_exc v u R h1 h2 h3, h]; rfl
      · rw [valR_free v u R h1 h2 h3, h, hc]; split_ifs <;> rfl

theorem valR_nonneg : ∀ R : List V, 0 ≤ valR G P d σ R
  | [] => le_rfl
  | [_] => le_rfl
  | v :: u :: R => by
    by_cases h1 : IsEnd P v
    · rw [valR_end v u R h1]; exact LamP_nonneg _ _
    · by_cases h2 : PE P u v
      · rw [valR_mark v u R h1 h2]
        exact MkL_nonneg RkP_nonneg EkP_nonneg (fun τ => LamP_nonneg _ τ) _ _ _
      · by_cases h3 : (run P (v :: u :: R).reverse).trk = true
        · rw [valR_exc v u R h1 h2 h3]
          unfold excVal
          split
          · exact Hn_nonneg G P d (fun a b => phiE_nonneg
              (Wv_nonneg RkP_nonneg EkP_nonneg (fun τ => LamP_nonneg _ τ) _) _ _ a b)
              (LamP_nonneg _ _) _ u v
          · exact zero_le_one
        · rw [valR_free v u R h1 h2 h3]; exact LamP_nonneg _ _

theorem Psi_nonneg (R : List V) : 0 ≤ Psi G P d σ R := by
  unfold Psi; split_ifs
  · exact valR_nonneg σ R
  · exact le_rfl

theorem Psi_le_valR (R : List V) : Psi G P d σ R ≤ valR G P d σ R := by
  unfold Psi; split_ifs
  · exact le_rfl
  · exact valR_nonneg σ R

end Book

/-! ### The one-step inequality -/

section Step

variable {G P d σ}

theorem tauN_def (st : MSt V) : (if st.started then (σ.drop st.cmps.length).tail
    else σ.drop st.cmps.length) = tauN σ st := rfl

/-- **Free mode** (at an endpoint, or in an untracked excursion): every successor is at most
`Λ_b` of the comparisons after the next mark start. -/
theorem free_succ (hP : IsSPath G P) {u v : V} {R : List V}
    (hfree : IsEnd P v ∨ (¬ PE P u v ∧ ¬ (run P (v :: u :: R).reverse).trk = true))
    {w : V} (hw : w ∈ nbr G u v) :
    Psi G P d σ (w :: v :: u :: R) ≤
      LamP G P d (budget P (v :: u :: R)) (tauN σ (run P (v :: u :: R).reverse)) := by
  obtain ⟨-, i2, i3, i4, -⟩ := runInv P (v :: u :: R)
  set R₀ := v :: u :: R with hR₀
  set st := run P R₀.reverse with hst
  have hc : st.cur = some v := run_rev_cur P R₀
  have hpp : prevPE P st = decide (PE P u v) := prevPE_rev P v u R
  have hrun : run P (w :: R₀).reverse = mstep P st w := run_rev_cons P w R₀
  have hwu : w ≠ u := (mem_nbr.1 hw).2
  obtain ⟨c, hc1⟩ : ∃ c, budget P R₀ = c + 1 :=
    ⟨_, (Nat.sub_add_cancel (one_le_budget (P := P) R₀)).symm⟩
  have hR0 := RkP_nonneg (G := G) (P := P) (d := d)
  have hE0 := EkP_nonneg (G := G) (P := P) (d := d)
  unfold Psi
  split_ifs with hI1
  swap
  · exact LamP_nonneg _ _
  obtain ⟨hN1, -⟩ := hI1
  have hwR : w ∉ R₀ := (List.nodup_cons.1 hN1).1
  rw [hc1]
  by_cases hwE : IsEnd P w
  · rw [valR_end w v (u :: R) hwE, hrun, tauN_def]
    have hb1 := budget_cons_of_end hwE hwR
    rw [hc1] at hb1
    have hb2 : budget P (w :: R₀) = c := by omega
    rw [hb2]
    rcases tauN_step σ hc i3 w with h | h <;> rw [h]
    · exact Lam_le_succ hR0 hE0 c _
    · exact Lam_tail_le_succ hR0 hE0 c _
  · by_cases hvw : PE P v w
    · have hnuv : ¬ PE P u v := by
        rcases hfree with hE | ⟨h, _⟩
        · intro huv; exact hwu (PE_end_unique hP.2.1 hE huv hvw).symm
        · exact h
      have hpf : prevPE P st = false := by rw [hpp]; simp [hnuv]
      rw [valR_mark w v (u :: R) hwE hvw, hrun, budget_cons_of_not_end hwE, hc1,
        Nat.add_sub_cancel]
      have htau : σ.drop (mstep P st w).cmps.length = tauN σ st := by
        rw [mstep_cmps P st v w hc, if_pos ⟨hpf, hvw⟩]
        unfold tauN
        cases hx : st.lastEx with
        | some x =>
          have hs : st.started = true := i3 (by simp [hx])
          simp only [cmpAt, hs, if_true, List.length_append, List.length_singleton,
            List.tail_drop]
        | none =>
          have hs : ¬ st.started = true := fun hs => by
            have := i4 hs hpf; simp [hx] at this
          simp [cmpAt, hs]
      rw [htau]
      exact MkL_le_Lam hR0 hE0 c _ (pos_lt (PE_mem hvw).2) _
    · have htrk : ¬ (mstep P st w).trk = true := by
        rw [mstep_trk P st v w hc]
        by_cases hf : prevPE P st = true ∧ ¬ PE P v w
        · rw [if_pos hf]
          rcases hfree with hE | ⟨h, _⟩
          · have : ¬ IsInt P v := fun h' => not_isEnd_of_isInt h' hE
            simp [this]
          · rw [hpp] at hf; simp [h] at hf
        · rw [if_neg hf, if_neg hvw]
          rcases hfree with hE | ⟨_, h⟩
          · have : ¬ st.trk = true := fun ht => (i2 ht).2 v rfl hE
            simp [this]
          · simp [h]
      rw [← hrun] at htrk
      rw [valR_free w v (u :: R) hwE hvw htrk, hrun, budget_cons_of_not_end hwE, hc1, tauN_def]
      have : tauN σ (mstep P st w) = tauN σ st := by
        unfold tauN
        rw [mstep_cmps P st v w hc, mstep_started P st v w hc]
        simp [hvw]
      rw [this]

omit [Fintype V] [DecidableEq V] in
theorem sum_le_of_subsingleton {α : Type*} (S : Finset α) (f : α → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hS : ∀ a ∈ S, ∀ b ∈ S, a = b) (hf : ∀ a ∈ S, f a ≤ B) : ∑ a ∈ S, f a ≤ B := by
  rcases S.eq_empty_or_nonempty with h | ⟨a, ha⟩
  · rw [h, sum_empty]; exact hB
  · have : S = {a} := eq_singleton_iff_unique_mem.2 ⟨ha, fun b hb => hS b hb a ha⟩
    rw [this, sum_singleton]; exact hf a ha

theorem atPort_eq (g : PortI P.length d → ℝ) {v w : V} {y : PortI P.length d}
    (hy : toN y = portN G P v w) : atPort G P d g v w = g y := by
  unfold atPort; rw [← hy]; exact sum_toN_eq g y

/-- The external departures from `v` read distinct ports at position `pos v`. -/
theorem sum_atPort_le (hPn : P.Nodup) {D : PortI P.length d → ℝ} (hD : ∀ y, 0 ≤ D y) {v : V}
    (hv : IsInt P v) (S : Finset V) (hS : ∀ w ∈ S, OkE G P v w) :
    ∑ w ∈ S, atPort G P d D v w ≤ depSum P.length D (pos P v) := by
  have hpv := pos_lt hv.1
  unfold atPort
  rw [sum_comm]
  have hdep : depSum P.length D (pos P v) =
      ∑ x : PortI P.length d, if (x.1 : ℕ) = pos P v then D x else 0 := by
    unfold depSum
    rw [dif_pos hpv, Fintype.sum_prod_type]
    rw [Fintype.sum_eq_single (⟨pos P v, hpv⟩ : Fin P.length)]
    · simp
    · intro i hi
      refine sum_eq_zero fun β _ => if_neg fun h => hi (Fin.ext h)
  rw [hdep]
  refine sum_le_sum fun x _ => ?_
  by_cases hx : (x.1 : ℕ) = pos P v
  · rw [if_pos hx, ← sum_filter]
    refine sum_le_of_subsingleton _ _ (hD x) (fun a ha b hb => ?_) (fun a _ => le_rfl)
    rw [mem_filter] at ha hb
    exact (portN_inj hPn ⟨hv, hS a ha.1⟩ ⟨hv, hS b hb.1⟩ (ha.2.symm.trans hb.2)).2
  · rw [if_neg hx]
    refine le_of_eq (sum_eq_zero fun w hw => if_neg fun h => hx ?_)
    have := congrArg Prod.fst h
    simpa [toN, portN] using this

theorem one_le_EkP (hP : IsSPath G P) {v w : V} (hvw : ValidD G P v w) (hw : IsEnd P w)
    {y : PortI P.length d} (hy : toN y = portN G P v w) : 1 ≤ EkP G P d y := by
  unfold EkP
  rw [Ek_apply d hP.2.1 _ hvw hy]
  exact one_le_Ed d (by omega) hvw.2 hw

/-- The departure value at a port is the excursion functional bound. -/
theorem Hn_le_Dep (hP : IsSPath G P) {v w : V} (hvd : ValidD G P v w) {y : PortI P.length d}
    (hy : toN y = portN G P v w) (L : List Bool → ℝ) (hL0 : ∀ τ, 0 ≤ L τ) (s : Bool)
    (τ' : List Bool) {N : ℕ} (hN : N + 1 ≤ Fintype.card V + 1) :
    Hn G P d (phiE G P d (pos P v) s (Wv (RkP G P d) (EkP G P d) L τ')) (L τ') N v w ≤
      Dep (RkP G P d) (EkP G P d) L (s :: τ') y := by
  have hW0 := Wv_nonneg RkP_nonneg EkP_nonneg hL0 (Rk := RkP G P d) (Ek := EkP G P d) τ'
  refine (Hn_le_port d hP (K := Fintype.card V + 1) hN hvd hy
    (fun x => if sgnOK s (pos P v) x.1 then Wv (RkP G P d) (EkP G P d) L τ' x else 0)
    (fun x => by split_ifs; exact hW0 x; exact le_rfl) (hL0 τ')
    (fun a b => phiE_nonneg hW0 _ _ a b) (fun a b _ => le_rfl)).trans (le_of_eq ?_)
  show _ = ∑ x, Rs (RkP G P d) s y x * Wv (RkP G P d) (EkP G P d) L τ' x +
    EkP G P d y * L τ'
  have hy1 : (y.1 : ℕ) = pos P v := by
    have := congrArg Prod.fst hy; simpa [toN, portN] using this
  congr 1
  refine sum_congr rfl fun x _ => ?_
  unfold Rs RkP
  rw [hy1]
  split_ifs <;> ring

/-- **Mark mode**: along `P` at an internal vertex. -/
theorem mark_step (hd : 2 ≤ d) (hP : IsSPath G P) (hdeg : ∀ v, G.degree v ≤ d + 1) {u v : V}
    {R : List V} (hvE : ¬ IsEnd P v) (huv : PE P u v) {s : Bool} {τ' : List Bool}
    (hτ : σ.drop (run P (v :: u :: R).reverse).cmps.length = s :: τ') :
    ∑ w ∈ nbr G u v, Psi G P d σ (w :: v :: u :: R) ≤ d * valR G P d σ (v :: u :: R) := by
  obtain ⟨-, -, -, -, i5⟩ := runInv P (v :: u :: R)
  set R₀ := v :: u :: R with hR₀
  set st := run P R₀.reverse with hst
  have hc : st.cur = some v := run_rev_cur P R₀
  have hpp : prevPE P st = true := by rw [prevPE_rev P v u R]; simp [huv]
  have hrun : ∀ w, run P (w :: R₀).reverse = mstep P st w := fun w => run_rev_cons P w R₀
  have hvI : IsInt P v := isInt_iff.2 ⟨(PE_mem huv).2, hvE⟩
  have hint : intPos P.length (pos P v) := ⟨hvI.2.1, hvI.2.2⟩
  obtain ⟨c, hc1⟩ : ∃ c, budget P R₀ = c + 1 :=
    ⟨_, (Nat.sub_add_cancel (one_le_budget (P := P) R₀)).symm⟩
  have hR0 := RkP_nonneg (G := G) (P := P) (d := d)
  have hE0 := EkP_nonneg (G := G) (P := P) (d := d)
  set L := LamP G P d c with hL
  have hL0 : ∀ τ, 0 ≤ L τ := fun τ => LamP_nonneg _ τ
  set D := Dep (RkP G P d) (EkP G P d) L (s :: τ') with hD
  have hD0 : ∀ y, 0 ≤ D y := Dep_nonneg hR0 hE0 hL0 _
  set dir := decide (pos P u < pos P v) with hdir
  have hval : valR G P d σ R₀ = mkOf P.length d D (L τ') (pos P v) dir := by
    rw [valR_mark v u R hvE huv, hτ, hc1, Nat.add_sub_cancel]; rfl
  rw [hval, mkOf_step (by omega) D (L τ') hint dir]
  rw [← sum_filter_add_sum_filter_not (nbr G u v) (fun w => PE P v w)]
  have hcm : ∀ w, (mstep P st w).cmps = st.cmps := fun w => by
    rw [mstep_cmps P st v w hc]; simp [hpp]
  have hstart : ∀ w, (mstep P st w).started = true := fun w => by
    rw [mstep_started P st v w hc, i5 hpp]; rfl
  have htn : ∀ w, tauN σ (mstep P st w) = τ' := fun w => by
    unfold tauN; rw [hstart, hcm, hτ]; rfl
  -- continuing along `P`
  have hA : ∑ w ∈ (nbr G u v).filter (fun w => PE P v w), Psi G P d σ (w :: R₀) ≤
      mkOf P.length d D (L τ') (mv (pos P v) dir 1) dir := by
    have hpos : ∀ w ∈ (nbr G u v).filter (fun w => PE P v w),
        pos P w = mv (pos P v) dir 1 ∧ decide (pos P v < pos P w) = dir := by
      intro w hw
      obtain ⟨hwn, hvw⟩ := mem_filter.1 hw
      have hwu := (mem_nbr.1 hwn).2
      obtain ⟨h1, h2, h3⟩ := PE_int_other hP.2.1 huv hvw hwu
      have hne : pos P u ≠ pos P v := fun h =>
        PE_ne hP.2.1 huv (pos_inj (PE_mem huv).1 (PE_mem huv).2 h)
      unfold mv
      by_cases hlt : pos P u < pos P v
      · have := h2 hlt
        simp only [hdir, hlt, decide_true, if_true]
        exact ⟨by omega, by simp; omega⟩
      · have hgt : pos P v < pos P u := by omega
        have := h3 hgt
        simp only [hdir, hlt, decide_false, Bool.false_eq_true, if_false]
        exact ⟨by omega, by simp; omega⟩
    refine sum_le_of_subsingleton _ _ (mkOf_nonneg hD0 (hL0 τ') _ _) (fun a ha b hb => ?_)
      (fun w hw => ?_)
    · exact pos_inj (PE_mem (mem_filter.1 ha).2).2 (PE_mem (mem_filter.1 hb).2).2
        ((hpos a ha).1.trans (hpos b hb).1.symm)
    · obtain ⟨hwn, hvw⟩ := mem_filter.1 hw
      obtain ⟨hpw, hdw⟩ := hpos w hw
      unfold Psi
      split_ifs with hI1
      swap
      · exact mkOf_nonneg hD0 (hL0 τ') _ _
      have hwR : w ∉ R₀ := (List.nodup_cons.1 hI1.1).1
      by_cases hwE : IsEnd P w
      · rw [valR_end w v (u :: R) hwE, hrun, tauN_def, htn]
        have hb2 : budget P (w :: R₀) = c := by
          have := budget_cons_of_end hwE hwR; omega
        have htl : tlen P.length (mv (pos P v) dir 1) dir = 0 := by
          rw [← hpw]
          have hwP := (PE_mem hvw).2
          have hlw := pos_lt hwP
          obtain ⟨h1, h2, h3⟩ := PE_int_other hP.2.1 huv hvw (mem_nbr.1 hwn).2
          unfold tlen
          by_cases hlt : pos P u < pos P v
          · have := h2 hlt
            simp only [hdir, hlt, decide_true, if_true]
            rcases hwE.2 with h | h <;> omega
          · have hne : pos P u ≠ pos P v := fun h =>
              PE_ne hP.2.1 huv (pos_inj (PE_mem huv).1 (PE_mem huv).2 h)
            have := h3 (by omega)
            simp only [hdir, hlt, decide_false]
            have := hvI.2.2
            rcases hwE.2 with h | h <;> simp <;> omega
        rw [hb2, mkOf_end D (L τ') htl]
      · rw [valR_mark w v (u :: R) hwE hvw, hrun, hcm, hτ, budget_cons_of_not_end hwE, hc1,
          Nat.add_sub_cancel, hdw, ← hpw]
        rfl
  -- leaving `P`
  have hB : ∑ w ∈ (nbr G u v).filter (fun w => ¬ PE P v w), Psi G P d σ (w :: R₀) ≤
      depSum P.length D (pos P v) := by
    refine le_trans (sum_le_sum fun w hw => ?_) (sum_atPort_le hP.2.1 hD0 hvI _ fun w hw =>
      ⟨(mem_nbr.1 (mem_filter.1 hw).1).1, (mem_filter.1 hw).2⟩)
    obtain ⟨hwn, hvw⟩ := mem_filter.1 hw
    have hvd : ValidD G P v w := ⟨hvI, (mem_nbr.1 hwn).1, hvw⟩
    obtain ⟨y, hy⟩ := exists_port d hP hdeg hvd
    rw [atPort_eq D hy]
    unfold Psi
    split_ifs with hI1
    swap
    · exact hD0 y
    have hwR : w ∉ R₀ := (List.nodup_cons.1 hI1.1).1
    have hfall : prevPE P st = true ∧ ¬ PE P v w := ⟨hpp, hvw⟩
    by_cases hwE : IsEnd P w
    · rw [valR_end w v (u :: R) hwE, hrun, tauN_def, htn]
      have hb2 : budget P (w :: R₀) = c := by
        have := budget_cons_of_end hwE hwR; omega
      rw [hb2]
      have h1 := one_le_EkP hP hvd hwE hy
      have h2 : 0 ≤ ∑ x, Rs (RkP G P d) s y x * Wv (RkP G P d) (EkP G P d) L τ' x :=
        sum_nonneg fun x _ => mul_nonneg (Rs_nonneg hR0 hE0 s y x)
          (Wv_nonneg hR0 hE0 hL0 τ' x)
      have h3 : D y = ∑ x, Rs (RkP G P d) s y x * Wv (RkP G P d) (EkP G P d) L τ' x +
          EkP G P d y * L τ' := rfl
      rw [h3]
      have := hL0 τ'
      nlinarith
    · have htrk : (mstep P st w).trk = true := by
        rw [mstep_trk P st v w hc, if_pos hfall]; simp [hvI, hwE]
      have hlx : (mstep P st w).lastEx = some v := by
        rw [mstep_lastEx P st v w hc, if_pos hfall]
      rw [← hrun] at htrk
      rw [valR_exc w v (u :: R) hwE hvw htrk, hrun, hlx, hcm, hτ, budget_cons_of_not_end hwE,
        hc1]
      show Hn G P d (phiE G P d (pos P v) s (Wv (RkP G P d) (EkP G P d)
        (LamP G P d (c + 1 - 1)) τ')) (LamP G P d (c + 1 - 1) τ') _ v w ≤ D y
      rw [Nat.add_sub_cancel]
      exact Hn_le_Dep hP hvd hy L hL0 s τ' (by simp only [List.length_cons]; omega)
  linarith

omit [Fintype V] [DecidableEq V] in
theorem Wv_two {m d : ℕ} (Rk : PortI m d → PortI m d → ℝ) (Ek : PortI m d → ℝ)
    (L : List Bool → ℝ) (τ' : List Bool) (y : PortI m d) (hy : intPos m y.1) :
    2 * Wv Rk Ek L τ' y = MkL Rk Ek L τ' ((y.1 : ℕ) + 1) true + MkL Rk Ek L τ' ((y.1 : ℕ) - 1) false := by
  cases τ' with
  | nil => simp [Wv, MkL]; norm_num
  | cons s τ'' => rw [Wv_cons, if_pos hy]; ring

/-- **Tracked excursion.** -/
theorem exc_step (hd : 2 ≤ d) (hP : IsSPath G P) (hdeg : ∀ v, G.degree v ≤ d + 1) {u v : V}
    {R : List V} (hN : (v :: u :: R).Nodup) (hpre : (run P (v :: u :: R).reverse).cmps <+: σ)
    (hadj : G.Adj u v) (hvE : ¬ IsEnd P v) (huv : ¬ PE P u v)
    (htrk : (run P (v :: u :: R).reverse).trk = true) {s : Bool} {τ' : List Bool}
    (hτ : σ.drop (run P (v :: u :: R).reverse).cmps.length = s :: τ') :
    ∑ w ∈ nbr G u v, Psi G P d σ (w :: v :: u :: R) ≤ d * valR G P d σ (v :: u :: R) := by
  obtain ⟨i1, i2, i3, -, -⟩ := runInv P (v :: u :: R)
  set R₀ := v :: u :: R with hR₀
  set st := run P R₀.reverse with hst
  have hc : st.cur = some v := run_rev_cur P R₀
  have hpp : prevPE P st = false := by rw [prevPE_rev P v u R]; simp [huv]
  have hrun : ∀ w, run P (w :: R₀).reverse = mstep P st w := fun w => run_rev_cons P w R₀
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (i2 htrk).1
  obtain ⟨hxR, hxP⟩ := i1 x hx
  have hxv : x ≠ v := by
    rintro rfl
    exact (List.nodup_cons.1 hN).1 hxR
  have hstarted : st.started = true := i3 (by simp [hx])
  have hlen : R₀.length ≤ Fintype.card V := hN.length_le_card
  obtain ⟨c, hc1⟩ : ∃ c, budget P R₀ = c + 1 :=
    ⟨_, (Nat.sub_add_cancel (one_le_budget (P := P) R₀)).symm⟩
  have hR0 := RkP_nonneg (G := G) (P := P) (d := d)
  have hE0 := EkP_nonneg (G := G) (P := P) (d := d)
  set L := LamP G P d c with hL
  have hL0 : ∀ τ, 0 ≤ L τ := fun τ => LamP_nonneg _ τ
  set W := Wv (RkP G P d) (EkP G P d) L τ' with hW
  have hW0 : ∀ y, 0 ≤ W y := Wv_nonneg hR0 hE0 hL0 τ'
  set φ := phiE G P d (pos P x) s W with hφ
  have hφ0 : ∀ a b, 0 ≤ φ a b := fun a b => phiE_nonneg hW0 _ _ a b
  have hR₀len : R₀.length = R.length + 2 := by rw [hR₀]; rfl
  set N' := Fintype.card V - R₀.length with hN'
  have hval : valR G P d σ R₀ = Hn G P d φ (L τ') (N' + 1) u v := by
    rw [valR_exc v u R hvE huv htrk, hτ, hx, hc1]
    show Hn G P d (phiE G P d (pos P x) s (Wv (RkP G P d) (EkP G P d) (LamP G P d (c + 1 - 1)) τ'))
      (LamP G P d (c + 1 - 1) τ') _ u v = _
    rw [Nat.add_sub_cancel]
    congr 1
    simp only [List.length_cons]; omega
  have hvP : v ∈ P ∨ v ∉ P := em _
  rw [hval]
  simp only [Hn, if_neg hvE]
  have hdpos : (0 : ℝ) < d := by
    have h2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hdpos.ne', one_mul]
  rw [← sum_filter_add_sum_filter_not (nbr G u v) (fun w => PE P v w)]
  -- leaving to a non-`P` neighbour: the excursion continues
  have hB : ∑ w ∈ (nbr G u v).filter (fun w => ¬ PE P v w), Psi G P d σ (w :: R₀) ≤
      ∑ w ∈ (nbr G u v).filter (fun w => ¬ PE P v w),
        (if IsEnd P w then L τ' else Hn G P d φ (L τ') N' v w) := by
    refine sum_le_sum fun w hw => ?_
    obtain ⟨hwn, hvw⟩ := mem_filter.1 hw
    have hnn : 0 ≤ (if IsEnd P w then L τ' else Hn G P d φ (L τ') N' v w) := by
      split_ifs
      · exact hL0 τ'
      · exact Hn_nonneg G P d hφ0 (hL0 τ') N' v w
    unfold Psi
    split_ifs with hI1 hwE hwE
    · have hwR : w ∉ R₀ := (List.nodup_cons.1 hI1.1).1
      rw [valR_end w v (u :: R) hwE, hrun, tauN_def]
      have hb2 : budget P (w :: R₀) = c := by
        have := budget_cons_of_end hwE hwR; omega
      have hcm : (mstep P st w).cmps = st.cmps := by
        rw [mstep_cmps P st v w hc, if_neg (fun h => hvw h.2)]
      have hs1 : (mstep P st w).started = true := by
        rw [mstep_started P st v w hc, hstarted]; rfl
      have htn : tauN σ (mstep P st w) = τ' := by
        unfold tauN; rw [hs1, hcm, hτ]; rfl
      rw [hb2, htn]
    · have htrk1 : (mstep P st w).trk = true := by
        rw [mstep_trk P st v w hc, if_neg (fun h => by simp [hpp] at h), if_neg hvw]
        simp [htrk, hwE]
      have hlx : (mstep P st w).lastEx = some x := by
        rw [mstep_lastEx P st v w hc, if_neg (fun h => by simp [hpp] at h), hx]
      have hcm : (mstep P st w).cmps = st.cmps := by
        rw [mstep_cmps P st v w hc, if_neg (fun h => hvw h.2)]
      rw [← hrun] at htrk1
      rw [valR_exc w v (u :: R) hwE hvw htrk1, hrun, hlx, hcm, hτ,
        budget_cons_of_not_end hwE, hc1]
      show Hn G P d (phiE G P d (pos P x) s (Wv (RkP G P d) (EkP G P d)
        (LamP G P d (c + 1 - 1)) τ')) (LamP G P d (c + 1 - 1) τ') _ v w ≤ _
      rw [Nat.add_sub_cancel]
      apply le_of_eq
      congr 1
      simp only [List.length_cons]; omega
    · exact hL0 τ'
    · exact Hn_nonneg G P d hφ0 (hL0 τ') N' v w
  -- stepping along `P`: a recorded arrival
  have hA : ∑ w ∈ (nbr G u v).filter (fun w => PE P v w), Psi G P d σ (w :: R₀) ≤
      ↑d * (if IsInt P v ∧ ¬ PE P u v then 2 / (d : ℝ) * φ u v else 0) := by
    by_cases hvP : v ∈ P
    swap
    · have : (nbr G u v).filter (fun w => PE P v w) = ∅ :=
        filter_eq_empty_iff.2 fun w _ hvw => hvP (PE_mem hvw).1
      rw [this, sum_empty]
      split_ifs
      · exact mul_nonneg hdpos.le (mul_nonneg (by positivity) (hφ0 u v))
      · simp
    have hvI : IsInt P v := isInt_iff.2 ⟨hvP, hvE⟩
    have hint : intPos P.length (pos P v) := ⟨hvI.2.1, hvI.2.2⟩
    rw [if_pos ⟨hvI, huv⟩]
    have hvd : ValidD G P v u := ⟨hvI, hadj.symm, fun h => huv (PE_comm.1 h)⟩
    obtain ⟨y₀, hy₀⟩ := exists_port d hP hdeg hvd
    have hy₀1 : (y₀.1 : ℕ) = pos P v := by
      have := congrArg Prod.fst hy₀; simpa [toN, portN] using this
    have hxv' : pos P x ≠ pos P v := fun h => hxv (pos_inj hxP hvP h)
    set cond := sgnOK s (pos P x) (pos P v) with hcond
    have hφuv : φ u v = if cond then W y₀ else 0 := by
      show atPort G P d _ v u = _
      rw [atPort_eq _ hy₀]
      simp only [hy₀1]
      rfl
    set f : Bool → ℝ := fun b => MkL (RkP G P d) (EkP G P d) L τ'
      (if b then pos P v + 1 else pos P v - 1) b with hf
    have h2W : 2 * W y₀ = f true + f false := by
      rw [hW, Wv_two _ _ L τ' y₀ (by rw [hy₀1]; exact hint), hy₀1]
      rfl
    have hMk0 : ∀ τ p b, 0 ≤ MkL (RkP G P d) (EkP G P d) L τ p b :=
      fun τ p b => MkL_nonneg hR0 hE0 hL0 τ p b
    -- each arrival is bounded by the mark value in its direction
    have hterm : ∀ w ∈ (nbr G u v).filter (fun w => PE P v w),
        Psi G P d σ (w :: R₀) ≤ if cond then f (decide (pos P v < pos P w)) else 0 := by
      intro w hw
      obtain ⟨hwn, hvw⟩ := mem_filter.1 hw
      have hwu := (mem_nbr.1 hwn).2
      have hwP := (PE_mem hvw).2
      obtain ⟨-, -, hposw⟩ := (PE_iff hP.2.1).1 hvw
      have hpw : pos P w = if decide (pos P v < pos P w) then pos P v + 1 else pos P v - 1 := by
        by_cases h : pos P v < pos P w <;> simp [h] <;> omega
      have hrise : prevPE P st = false ∧ PE P v w := ⟨hpp, hvw⟩
      have hcm : (mstep P st w).cmps = st.cmps ++ [decide (pos P x < pos P v)] := by
        rw [mstep_cmps P st v w hc, if_pos hrise, hx]; rfl
      unfold Psi
      by_cases hI1 : (w :: R₀).Nodup ∧ (run P (w :: R₀).reverse).cmps <+: σ
      swap
      · rw [if_neg hI1]
        split_ifs
        · exact hMk0 _ _ _
        · exact le_rfl
      rw [if_pos hI1]
      have hwR : w ∉ R₀ := (List.nodup_cons.1 hI1.1).1
      have hpre1 := hI1.2
      rw [hrun, hcm] at hpre1
      have hmatch := (append_prefix_iff hpre hτ _).1 hpre1
      have hcd : cond := (sgnOK_iff hxv').2 hmatch
      rw [if_pos hcd]
      have hdrop : σ.drop (mstep P st w).cmps.length = τ' := by
        rw [hcm]; exact drop_succ_of_prefix hτ _
      show valR G P d σ (w :: v :: u :: R) ≤ _
      simp only [hf]
      rw [← hpw]
      by_cases hwE : IsEnd P w
      · rw [valR_end w v (u :: R) hwE, hrun, tauN_def]
        have hb2 : budget P (w :: R₀) = c := by
          have := budget_cons_of_end hwE hwR; omega
        have hs1 : (mstep P st w).started = true := by
          rw [mstep_started P st v w hc]; simp [hvw]
        have htn : tauN σ (mstep P st w) = τ'.tail := by
          unfold tauN; rw [hs1, hdrop]; rfl
        rw [hb2, htn]
        cases τ' with
        | nil => exact Lam_nil_le_one c
        | cons s' τ'' =>
          have htl : tlen P.length (pos P w) (decide (pos P v < pos P w)) = 0 := by
            unfold tlen
            have hlw := pos_lt hwP
            have := hvI.2.2
            by_cases h : pos P v < pos P w
            · simp only [h, decide_true, if_true]
              rcases hwE.2 with h' | h' <;> omega
            · simp only [h, decide_false, Bool.false_eq_true, if_false]
              rcases hwE.2 with h' | h' <;> omega
          show LamP G P d c τ'' ≤ mkOf P.length d _ (L τ'') _ _
          rw [mkOf_end _ _ htl]
      · rw [valR_mark w v (u :: R) hwE hvw, hrun, hdrop, budget_cons_of_not_end hwE, hc1,
          Nat.add_sub_cancel]
    -- at most one arrival in each direction
    have hinj : Set.InjOn (fun w => decide (pos P v < pos P w))
        ((nbr G u v).filter (fun w => PE P v w) : Finset V) := by
      intro a ha b hb hab
      have ha' := mem_filter.1 ha
      have hb' := mem_filter.1 hb
      obtain ⟨-, -, hpa⟩ := (PE_iff hP.2.1).1 ha'.2
      obtain ⟨-, -, hpb⟩ := (PE_iff hP.2.1).1 hb'.2
      apply pos_inj (PE_mem ha'.2).2 (PE_mem hb'.2).2
      simp only at hab
      by_cases h1 : pos P v < pos P a <;> by_cases h2 : pos P v < pos P b <;>
        simp [h1, h2] at hab <;> omega
    calc ∑ w ∈ (nbr G u v).filter (fun w => PE P v w), Psi G P d σ (w :: R₀)
        ≤ ∑ w ∈ (nbr G u v).filter (fun w => PE P v w),
            (if cond then f (decide (pos P v < pos P w)) else 0) := sum_le_sum hterm
      _ = ∑ b ∈ ((nbr G u v).filter (fun w => PE P v w)).image
            (fun w => decide (pos P v < pos P w)), (if cond then f b else 0) :=
          (sum_image (f := fun b => if cond then f b else 0) hinj).symm
      _ ≤ ∑ b : Bool, (if cond then f b else 0) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun b _ _ => by
            split_ifs; exact hMk0 _ _ _; exact le_rfl
      _ = ↑d * (2 / (d : ℝ) * φ u v) := by
          rw [Fintype.sum_bool, hφuv]
          have : (d : ℝ) * (2 / d) = 2 := by field_simp
          split_ifs
          · rw [← mul_assoc, this, h2W]
          · simp
  linarith

/-- **The one-step inequality** of the prefix potential. -/
theorem Psi_step (hd : 2 ≤ d) (hP : IsSPath G P) (hdeg : ∀ v, G.degree v ≤ d + 1) (u v : V)
    (R : List V) (hnb : IsNBW G (v :: u :: R)) :
    ∑ w ∈ nbr G u v, Psi G P d σ (w :: v :: u :: R) ≤ d * Psi G P d σ (v :: u :: R) := by
  have hadj : G.Adj u v := (isNBW_adj hnb).symm
  set R₀ := v :: u :: R with hR₀
  set st := run P R₀.reverse with hst
  have hrun : ∀ w, run P (w :: R₀).reverse = mstep P st w := fun w => run_rev_cons P w R₀
  have hc : st.cur = some v := run_rev_cur P R₀
  have hcard : ((nbr G u v).card : ℝ) ≤ d := by exact_mod_cast card_nbr_le hdeg hadj
  have hconst : ∀ X : ℝ, 0 ≤ X → (∀ w ∈ nbr G u v, Psi G P d σ (w :: R₀) ≤ X) →
      ∑ w ∈ nbr G u v, Psi G P d σ (w :: R₀) ≤ d * X := by
    intro X hX h
    calc ∑ w ∈ nbr G u v, Psi G P d σ (w :: R₀) ≤ ∑ _w ∈ nbr G u v, X := sum_le_sum h
      _ = (nbr G u v).card * X := by rw [sum_const, nsmul_eq_mul]
      _ ≤ d * X := mul_le_mul_of_nonneg_right hcard hX
  by_cases hI : R₀.Nodup ∧ st.cmps <+: σ
  swap
  · have h0 : ∀ w, Psi G P d σ (w :: R₀) = 0 := by
      intro w; unfold Psi; rw [if_neg]; rintro ⟨h1, h2⟩; apply hI
      refine ⟨(List.nodup_cons.1 h1).2, ?_⟩
      rw [hrun] at h2
      rcases mstep_cmps_cases P st w (by rw [hc]; simp) with h | ⟨c, h⟩ <;> rw [h] at h2
      · exact h2
      · exact prefix_of_append h2
    have : Psi G P d σ R₀ = 0 := by unfold Psi; rw [if_neg hI]
    simp [h0, this]
  have hPsi : Psi G P d σ R₀ = valR G P d σ R₀ := by unfold Psi; rw [if_pos hI]
  rw [hPsi]
  cases hτ : σ.drop st.cmps.length with
  | nil =>
    rw [valR_nil σ hτ]
    refine hconst 1 zero_le_one fun w _ => ?_
    unfold Psi
    split_ifs with hI1
    · have hcm : (mstep P st w).cmps = st.cmps := by
        have h2 := hI1.2
        rw [hrun] at h2
        rcases mstep_cmps_cases P st w (by rw [hc]; simp) with h | ⟨c, h⟩
        · exact h
        · exfalso; rw [h] at h2; exact not_append_prefix hI.2 hτ c h2
      rw [valR_nil]
      rw [hrun, hcm, hτ]
    · exact zero_le_one
  | cons s τ' =>
    by_cases hvE : IsEnd P v
    · rw [valR_end v u R hvE, tauN_def]
      exact hconst _ (LamP_nonneg _ _) fun w hw => free_succ hP (Or.inl hvE) hw
    · by_cases huv : PE P u v
      · exact mark_step hd hP hdeg hvE huv hτ
      · by_cases htrk : st.trk = true
        · exact exc_step hd hP hdeg hI.1 hI.2 hadj hvE huv htrk hτ
        · rw [valR_free v u R hvE huv htrk, tauN_def]
          exact hconst _ (LamP_nonneg _ _) fun w hw => free_succ hP (Or.inr ⟨huv, htrk⟩) hw

/-- At the end of a walk whose record is `σ`, the potential is one. -/
theorem Psi_final {Q : List V} (hQ : Q.Nodup) (hl : 2 ≤ Q.length) (hσ : (run P Q).cmps = σ) :
    1 ≤ Psi G P d σ Q.reverse := by
  obtain ⟨v, u, R, hR⟩ : ∃ v u R, Q.reverse = v :: u :: R := by
    match h : Q.reverse with
    | v :: u :: R => exact ⟨v, u, R, rfl⟩
    | [] => simp at h; subst h; simp at hl
    | [_] => have := congrArg List.length h; simp at this; omega
  have hrr : run P Q.reverse.reverse = run P Q := by rw [List.reverse_reverse]
  unfold Psi
  rw [if_pos ⟨List.nodup_reverse.2 hQ, by rw [hrr, hσ]⟩, hR]
  rw [valR_nil]
  rw [← hR, hrr, hσ, List.drop_length]

/-- At the start (the dart `(u₀, u₁)`) the potential is at most `Λ_3 σ`. -/
theorem Psi_start (hP : IsSPath G P) (u₀ u₁ : V) : Psi G P d σ [u₁, u₀] ≤ LamP G P d 3 σ := by
  have hR0 := RkP_nonneg (G := G) (P := P) (d := d)
  have hE0 := EkP_nonneg (G := G) (P := P) (d := d)
  refine (Psi_le_valR σ _).trans ?_
  have hst : run P [u₁, u₀].reverse = mstep P ⟨none, some u₀, none, false, false, []⟩ u₁ := rfl
  have hcm : (run P [u₁, u₀].reverse).cmps = [] := by
    rw [hst, mstep_cmps P _ u₀ u₁ rfl]
    split_ifs <;> rfl
  have htrk : ¬ (run P [u₁, u₀].reverse).trk = true := by
    rw [hst, mstep_trk P _ u₀ u₁ rfl]
    simp [prevPE]
  have hstarted : (run P [u₁, u₀].reverse).started = decide (PE P u₀ u₁) := by
    rw [hst, mstep_started P _ u₀ u₁ rfl]; rfl
  have hb := budget_le_three (P := P) [u₁, u₀]
  have hb1 := one_le_budget (P := P) [u₁, u₀]
  have hLm : ∀ b, b ≤ 3 → ∀ τ, LamP G P d b τ ≤ LamP G P d 3 τ :=
    fun b hb τ => Lam_mono hR0 hE0 hb τ
  by_cases h1 : IsEnd P u₁
  · rw [valR_end u₁ u₀ [] h1, hcm, List.length_nil, List.drop_zero]
    have hb2 : budget P [u₁, u₀] ≤ 2 := by
      unfold budget
      have hsub : (univ.filter (fun e => IsEnd P e)).filter (fun e => e ∉ [u₁, u₀]) ⊆
          (univ.filter (fun e => IsEnd P e)).erase u₁ := by
        intro e he
        simp only [mem_filter, mem_univ, true_and, List.mem_cons, not_or] at he
        exact mem_erase.2 ⟨he.2.1, mem_filter.2 ⟨mem_univ _, he.1⟩⟩
      have h3 := lt_of_le_of_lt (card_le_card hsub)
        (card_erase_lt_of_mem (mem_filter.2 ⟨mem_univ _, h1⟩))
      have h5 := Nat.lt_of_lt_of_le h3 (card_ends_le (P := P))
      omega
    split_ifs
    · exact (Lam_tail_le_succ hR0 hE0 _ σ).trans (hLm _ (by omega) σ)
    · exact hLm _ hb σ
  · by_cases h2 : PE P u₀ u₁
    · rw [valR_mark u₁ u₀ [] h1 h2, hcm, List.length_nil, List.drop_zero]
      obtain ⟨c, hc⟩ : ∃ c, budget P [u₁, u₀] = c + 1 := ⟨_, (Nat.sub_add_cancel hb1).symm⟩
      rw [hc, Nat.add_sub_cancel]
      exact (MkL_le_Lam hR0 hE0 c σ (pos_lt (PE_mem h2).2) _).trans (hLm _ (by omega) σ)
    · rw [valR_free u₁ u₀ [] h1 h2 htrk, hcm, List.length_nil, List.drop_zero, hstarted]
      simp only [h2, decide_false, Bool.false_eq_true, if_false]
      exact hLm _ hb σ

/-- **The walk mass of a recorded comparison sequence** is at most `Λ_3 σ`. -/
theorem walkMass_le_Lam (hd : 2 ≤ d) (hP : IsSPath G P) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (u₀ u₁ : V) {l : ℕ} (hl : 1 ≤ l) :
    walkMass G d u₀ u₁ l (fun Q => (run P Q).cmps = σ) ≤ LamP G P d 3 σ := by
  refine (walkMass_le_potr (by omega) (Psi G P d σ) (Psi_nonneg σ)
    (fun u v R hnb => Psi_step hd hP hdeg u v R hnb) u₀ u₁ hl _ ?_).trans
    (Psi_start hP u₀ u₁)
  intro Q hQ hσ
  obtain ⟨hs, -, hp⟩ := mem_wbase.1 hQ
  exact Psi_final hs.2.1 (by unfold plen at hp; omega) hσ

end Step

end Potential

/-! ### The record versus the gaps -/

section Changes

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem cmps_length_le (P : List V) : ∀ L : List V, (run P L).cmps.length ≤ L.length := by
  intro L
  induction L using List.reverseRecOn with
  | nil => simp [run, minit]
  | append_singleton L w ih =>
    rw [run_append]
    cases hc : (run P L).cur with
    | none =>
      have : mstep P (run P L) w = ⟨none, some w, none, false, false, []⟩ := by
        unfold mstep; rw [hc]
      rw [this]; simp
    | some b =>
      rcases mstep_cmps_cases P (run P L) w (by rw [hc]; simp) with h | ⟨c, h⟩ <;>
        rw [h] <;> simp <;> omega

theorem changes_eq_sum : ∀ l : List Bool, changes l =
    ∑ i ∈ range l.length, (if i + 1 < l.length ∧ l[i]? ≠ l[i + 1]? then 1 else 0)
  | [] => by simp [changes]
  | [a] => by simp [changes]
  | a :: b :: rest => by
    have ih := changes_eq_sum (b :: rest)
    have hc : changes (a :: b :: rest) = (if a = b then 0 else 1) + changes (b :: rest) := rfl
    have hs : ∑ i ∈ range (a :: b :: rest).length, (if i + 1 < (a :: b :: rest).length ∧
        (a :: b :: rest)[i]? ≠ (a :: b :: rest)[i + 1]? then 1 else 0) =
        ∑ i ∈ range (b :: rest).length, (if i + 1 + 1 < (a :: b :: rest).length ∧
          (a :: b :: rest)[i + 1]? ≠ (a :: b :: rest)[i + 1 + 1]? then 1 else 0) +
        (if 0 + 1 < (a :: b :: rest).length ∧
          (a :: b :: rest)[0]? ≠ (a :: b :: rest)[0 + 1]? then 1 else 0) :=
      sum_range_succ' (fun i => if i + 1 < (a :: b :: rest).length ∧
        (a :: b :: rest)[i]? ≠ (a :: b :: rest)[i + 1]? then 1 else 0) (b :: rest).length
    have h0 : (if 0 + 1 < (a :: b :: rest).length ∧
        (a :: b :: rest)[0]? ≠ (a :: b :: rest)[0 + 1]? then 1 else 0) =
        (if a = b then 0 else 1) := by
      by_cases h : a = b <;> simp [h]
    have hsh : ∑ i ∈ range (b :: rest).length, (if i + 1 + 1 < (a :: b :: rest).length ∧
        (a :: b :: rest)[i + 1]? ≠ (a :: b :: rest)[i + 1 + 1]? then 1 else 0) =
        ∑ i ∈ range (b :: rest).length, (if i + 1 < (b :: rest).length ∧
          (b :: rest)[i]? ≠ (b :: rest)[i + 1]? then 1 else 0) := by
      refine sum_congr rfl fun i _ => ?_
      have e1 : (a :: b :: rest)[i + 1]? = (b :: rest)[i]? := rfl
      have e2 : (a :: b :: rest)[i + 1 + 1]? = (b :: rest)[i + 1]? := rfl
      have e3 : (a :: b :: rest).length = (b :: rest).length + 1 := rfl
      rw [e1, e2, e3]
      by_cases h : (b :: rest)[i]? ≠ (b :: rest)[i + 1]?
      · by_cases hl : i + 1 < (b :: rest).length
        · rw [if_pos ⟨by omega, h⟩, if_pos ⟨hl, h⟩]
        · rw [if_neg (fun h' => hl (by omega)), if_neg (fun h' => hl h'.1)]
      · rw [if_neg (fun h' => h h'.2), if_neg (fun h' => h h'.2)]
    rw [hc, ih, hs, h0, hsh]
    ring

/-- **Few gaps force few direction changes** of the record. -/
theorem changes_le_gaps {P Q : List V} (hP : P ≠ []) (hQ : Q ≠ []) (hPn : P.Nodup)
    (hQn : Q.Nodup) : changes (run P Q).cmps ≤ 2 * gaps (decomp P Q).sk := by
  obtain ⟨hlen, hget⟩ := run_cmps_decomp hP hQ hPn hQn
  set k := (decomp P Q).k with hk
  set l := (run P Q).cmps with hl
  set π : Fin k → ℕ := fun i => ((decomp P Q).sk.π i : ℕ) with hπ
  have hinj : Function.Injective π := fun i j h =>
    (decomp P Q).sk.π.injective (Fin.ext h)
  have hsc := sign_changes_le k π hinj
  have hg : (univ.filter (fun i : Fin k => ∃ h : i.val + 1 < k,
      1 < Int.natAbs ((π i : ℤ) - (π ⟨i.val + 1, h⟩ : ℤ)))).card = gaps (decomp P Q).sk := rfl
  rw [hg] at hsc
  refine le_trans ?_ hsc
  set g : ℕ → ℕ := fun i => if h : i + 2 < k then
    (if (π ⟨i, by omega⟩ < π ⟨i + 1, by omega⟩ ↔ ¬ π ⟨i + 1, by omega⟩ < π ⟨i + 2, h⟩)
      then 1 else 0) else 0 with hgdef
  have hcard : (univ.filter (fun i : Fin k => ∃ h : i.val + 2 < k,
      (π i < π ⟨i.val + 1, by omega⟩ ↔ ¬ π ⟨i.val + 1, by omega⟩ < π ⟨i.val + 2, h⟩))).card =
      ∑ i ∈ range k, g i := by
    rw [card_eq_sum_ones, sum_filter, ← Fin.sum_univ_eq_sum_range g k]
    refine sum_congr rfl fun i _ => ?_
    simp only [hgdef]
    by_cases h : i.val + 2 < k
    · rw [dif_pos h]
      by_cases h' : (π i < π ⟨i.val + 1, by omega⟩ ↔ ¬ π ⟨i.val + 1, by omega⟩ < π ⟨i.val + 2, h⟩)
      · rw [if_pos ⟨h, h'⟩, if_pos h']
      · rw [if_neg (fun ⟨_, h''⟩ => h' h''), if_neg h']
    · rw [dif_neg h, if_neg (fun ⟨h', _⟩ => h h')]
  rw [hcard, changes_eq_sum, hlen]
  have hsub : range (k - 1) ⊆ range k := range_subset_range.2 (by omega)
  refine le_trans (sum_le_sum fun i hi => ?_) (sum_le_sum_of_subset_of_nonneg hsub
    fun i _ _ => Nat.zero_le _)
  rw [mem_range] at hi
  by_cases h2 : i + 1 < k - 1
  · have hi2 : i + 2 < k := by omega
    have e1 : l[i]? = some (decide (π ⟨i, by omega⟩ < π ⟨i + 1, by omega⟩)) := by
      rw [List.getElem?_eq_getElem (by omega), hget i (by omega) (by omega)]; rfl
    have e2 : l[i + 1]? = some (decide (π ⟨i + 1, by omega⟩ < π ⟨i + 1 + 1, by omega⟩)) := by
      rw [List.getElem?_eq_getElem (by omega), hget (i + 1) (by omega) (by omega)]; rfl
    simp only [hgdef, dif_pos hi2, e1, e2]
    by_cases hc : decide (π ⟨i, by omega⟩ < π ⟨i + 1, by omega⟩) =
        decide (π ⟨i + 1, by omega⟩ < π ⟨i + 1 + 1, by omega⟩)
    · rw [if_neg (fun h => h.2 (by rw [hc]))]
      exact Nat.zero_le _
    · rw [if_pos ⟨h2, fun h => hc (Option.some.inj h)⟩]
      rw [if_pos]
      have : ¬ ((π ⟨i, by omega⟩ < π ⟨i + 1, by omega⟩) ↔
          (π ⟨i + 1, by omega⟩ < π ⟨i + 1 + 1, by omega⟩)) := fun h =>
        hc (decide_eq_decide.2 h)
      tauto
  · rw [if_neg (fun h => h2 h.1)]
    exact Nat.zero_le _

end Changes

/-! ### The conclusion -/

theorem sqrt_lt_one' {x : ℝ} (h : x < 1) : Real.sqrt x < 1 := by
  rw [Real.sqrt_lt' one_pos, one_pow]; exact h

theorem psi2_lt_one (d : ℕ) : psi2 d < 1 := by
  unfold psi2
  have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  exact sqrt_lt_one' (by rw [div_lt_one (by linarith)]; linarith)

theorem walkMass_false {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (u₀ u₁ : V) (l : ℕ) :
    walkMass G d u₀ u₁ l (fun _ => False) = 0 := by
  simp [walkMass]

/-- The growth constant is polynomial. -/
theorem growth_le (m card T N d ψ2 : ℝ) (hψ2 : 0 < ψ2) (hd : 0 ≤ d) (hN1 : 1 ≤ N) (hm0 : 0 ≤ m)
    (hm : m ≤ N) (hc0 : 0 ≤ card) (hc : card ≤ d * N) (hT0 : 0 ≤ T) (hT : T ≤ N) :
    (2 * m * (card * (1 + 2 / ψ2 * T) + card + 1) + 2) / ψ2 + 1 ≤
      ((4 * d + 4 * d / ψ2 + 4) / ψ2 + 1) * N ^ 3 := by
  have hN3 : 1 ≤ N ^ 3 := one_le_pow₀ hN1
  have hN2 : 1 ≤ N ^ 2 := one_le_pow₀ hN1
  have hNN3 : N ≤ N ^ 3 := by
    calc N = N * 1 := (mul_one N).symm
      _ ≤ N * N ^ 2 := mul_le_mul_of_nonneg_left hN2 (by linarith)
      _ = N ^ 3 := by ring
  have hN23 : N ^ 2 ≤ N ^ 3 := by
    calc N ^ 2 = N ^ 2 * 1 := (mul_one _).symm
      _ ≤ N ^ 2 * N := mul_le_mul_of_nonneg_left hN1 (by positivity)
      _ = N ^ 3 := by ring
  have hmc : m * card ≤ d * N ^ 3 := by
    calc m * card ≤ N * (d * N) := mul_le_mul hm hc hc0 (by linarith)
      _ = d * N ^ 2 := by ring
      _ ≤ d * N ^ 3 := mul_le_mul_of_nonneg_left hN23 hd
  have hmcT : m * card * T ≤ d * N ^ 3 := by
    calc m * card * T ≤ N * (d * N) * N :=
          mul_le_mul (mul_le_mul hm hc hc0 (by linarith)) hT hT0 (by positivity)
      _ = d * N ^ 3 := by ring
  have hnum : 2 * m * (card * (1 + 2 / ψ2 * T) + card + 1) + 2 ≤
      (4 * d + 4 * d / ψ2 + 4) * N ^ 3 := by
    have e : 2 * m * (card * (1 + 2 / ψ2 * T) + card + 1) + 2 =
        4 * (m * card) + 4 / ψ2 * (m * card * T) + 2 * m + 2 := by ring
    have e2 : (4 * d + 4 * d / ψ2 + 4) * N ^ 3 =
        4 * (d * N ^ 3) + 4 / ψ2 * (d * N ^ 3) + 4 * N ^ 3 := by ring
    rw [e, e2]
    have h4 : 4 / ψ2 * (m * card * T) ≤ 4 / ψ2 * (d * N ^ 3) :=
      mul_le_mul_of_nonneg_left hmcT (by positivity)
    have : m ≤ N ^ 3 := hm.trans hNN3
    linarith
  have h1 := div_le_div_of_nonneg_right hnum hψ2.le
  have e3 : ((4 * d + 4 * d / ψ2 + 4) / ψ2 + 1) * N ^ 3 =
      (4 * d + 4 * d / ψ2 + 4) * N ^ 3 / ψ2 + N ^ 3 := by ring
  rw [e3]; linarith

/-- The exponential decay of the sum over sign sequences. -/
theorem decay_le (ψ t : ℝ) (hψ0 : 0 < ψ) (hψ1 : ψ < 1) (ht0 : 0 < t) (htψ : t * ψ < 1)
    (hρ1 : (1 + t) * ψ < 1) (k u : ℕ) (hk : 2 ≤ k)
    (hu : (u : ℝ) ≤ 2 * (-Real.log ((1 + t) * ψ) / (4 * Real.log (t * ψ)⁻¹)) * k) :
    2 * (1 + t) ^ (k - 2) / t ^ u * ψ ^ (k - 2 - u) ≤
      2 * Real.exp (-2 * Real.log ((1 + t) * ψ)) *
        Real.exp (-(-Real.log ((1 + t) * ψ) / 2) * k) := by
  set ρ := (1 + t) * ψ with hρdef
  set q := (t * ψ)⁻¹ with hqdef
  have hρ0 : 0 < ρ := by positivity
  have htψ0 : 0 < t * ψ := by positivity
  have hq1 : 1 < q := by rw [hqdef]; exact one_lt_inv₀ htψ0 |>.2 htψ
  set Lq := Real.log q with hLqdef
  have hLq : 0 < Lq := Real.log_pos hq1
  set Lρ := Real.log ρ with hLρdef
  have hψu : ψ ^ (k - 2 - u) * ψ ^ u ≤ ψ ^ (k - 2) := by
    rw [← pow_add]; exact pow_le_pow_of_le_one hψ0.le hψ1.le (by omega)
  have htu : 0 < t ^ u := pow_pos ht0 u
  have h1 : 2 * (1 + t) ^ (k - 2) / t ^ u * ψ ^ (k - 2 - u) ≤ 2 * (ρ ^ (k - 2) * q ^ u) := by
    have e : 2 * (ρ ^ (k - 2) * q ^ u) =
        2 * (1 + t) ^ (k - 2) * ψ ^ (k - 2) / (t ^ u * ψ ^ u) := by
      rw [hρdef, hqdef, mul_pow, inv_pow, mul_pow]; field_simp
    rw [e, div_mul_eq_mul_div, div_le_div_iff₀ htu (by positivity)]
    calc 2 * (1 + t) ^ (k - 2) * ψ ^ (k - 2 - u) * (t ^ u * ψ ^ u)
        = 2 * (1 + t) ^ (k - 2) * (ψ ^ (k - 2 - u) * ψ ^ u) * t ^ u := by ring
      _ ≤ 2 * (1 + t) ^ (k - 2) * ψ ^ (k - 2) * t ^ u := by gcongr
  have h2 : ρ ^ (k - 2) * q ^ u = Real.exp (((k - 2 : ℕ) : ℝ) * Lρ + (u : ℝ) * Lq) := by
    rw [Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, hLρdef, hLqdef, Real.exp_log hρ0,
      Real.exp_log (by linarith)]
  have hk2r : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have h3 : ((k - 2 : ℕ) : ℝ) * Lρ + (u : ℝ) * Lq ≤ -2 * Lρ + -(-Lρ / 2) * k := by
    rw [hk2r]
    have h4 : (u : ℝ) * Lq ≤ 2 * (-Lρ / (4 * Lq)) * k * Lq := mul_le_mul_of_nonneg_right hu hLq.le
    have e : 2 * (-Lρ / (4 * Lq)) * k * Lq = -(Lρ / 2) * k := by field_simp; ring
    rw [e] at h4
    nlinarith
  calc 2 * (1 + t) ^ (k - 2) / t ^ u * ψ ^ (k - 2 - u) ≤ 2 * (ρ ^ (k - 2) * q ^ u) := h1
    _ = 2 * Real.exp (((k - 2 : ℕ) : ℝ) * Lρ + (u : ℝ) * Lq) := by rw [h2]
    _ ≤ 2 * Real.exp (-2 * Lρ + -(-Lρ / 2) * k) := by gcongr
    _ = 2 * Real.exp (-2 * Lρ) * Real.exp (-(-Lρ / 2) * k) := by rw [Real.exp_add]; ring

/-- The combinatorial bound: the walk mass of the event is at most the sum over sign sequences. -/
theorem few_changes_sum {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {P : List V}
    (hP : IsSPath G P) (u₀ u₁ : V) {l : ℕ} (hl : 1 ≤ l) {k : ℕ} (hk : 2 ≤ k) (η : ℝ) (hη : 0 ≤ η)
    (ψ : ℝ) (hψ0 : 0 ≤ ψ) (hψ1 : ψ ≤ 1) (hψsq : ψ ^ 2 = psi2 d) (t : ℝ) (ht0 : 0 < t)
    (ht1 : t ≤ 1) :
    walkMass G d u₀ u₁ l (fun Q => (decomp P Q).k = k ∧ (gaps (decomp P Q).sk : ℝ) ≤ η * k) ≤
      3 * ((2 * P.length * ((Fintype.card (PortI P.length d) : ℝ) *
        (1 + 2 / psi2 d * ((k - 1 : ℕ) : ℝ)) + Fintype.card (PortI P.length d) + 1) + 2) /
          psi2 d + 1) ^ 3 *
        (2 * (1 + t) ^ (k - 2) / t ^ ⌊2 * η * k⌋₊ * ψ ^ (k - 2 - ⌊2 * η * k⌋₊)) := by
  set u := ⌊2 * η * k⌋₊ with hudef
  set S := (bseqs (k - 2 + 1)).filter (fun σ => changes σ ≤ u) with hSdef
  have hk2 : k - 2 + 1 = k - 1 := by omega
  have hincl : ∀ Q ∈ wbase G u₀ u₁ l, (decomp P Q).k = k ∧ (gaps (decomp P Q).sk : ℝ) ≤ η * k →
      False ∨ ∃ σ ∈ S, (run P Q).cmps = σ := by
    intro Q hQ ⟨hkQ, hgQ⟩
    obtain ⟨hs, -, -⟩ := mem_wbase.1 hQ
    obtain ⟨hlen, -⟩ := run_cmps_decomp hP.1 hs.1 hP.2.1 hs.2.1
    have hch := changes_le_gaps hP.1 hs.1 hP.2.1 hs.2.1
    refine Or.inr ⟨_, mem_filter.2 ⟨(mem_bseqs _ _).2 (by rw [hlen, hkQ, hk2]), ?_⟩, rfl⟩
    apply Nat.le_floor
    have : (changes (run P Q).cmps : ℝ) ≤ 2 * gaps (decomp P Q).sk := by exact_mod_cast hch
    linarith
  have hsum := walkMass_le_sum d u₀ u₁ l _ (fun _ => False) S (fun σ Q => (run P Q).cmps = σ)
    hincl
  rw [walkMass_false, zero_add] at hsum
  set A : ℝ := (2 * P.length * ((Fintype.card (PortI P.length d) : ℝ) *
    (1 + 2 / psi2 d * ((k - 1 : ℕ) : ℝ)) + Fintype.card (PortI P.length d) + 1) + 2) /
      psi2 d + 1 with hAdef
  have hψ2 : 0 < psi2 d := psi2_pos (by omega)
  have hA1 : 1 ≤ A := by
    have : 0 ≤ (2 * P.length * ((Fintype.card (PortI P.length d) : ℝ) *
      (1 + 2 / psi2 d * ((k - 1 : ℕ) : ℝ)) + Fintype.card (PortI P.length d) + 1) + 2) /
        psi2 d := by positivity
    linarith
  have hσ : ∀ σ ∈ S, walkMass G d u₀ u₁ l (fun Q => (run P Q).cmps = σ) ≤
      3 * A ^ 3 * (ψ ^ 2) ^ pairs σ := by
    intro σ hσS
    have hlen : σ.length = k - 1 := by
      rw [← hk2]; exact (mem_bseqs _ _).1 (mem_filter.1 hσS).1
    refine (walkMass_le_Lam (σ := σ) hd hP hdeg u₀ u₁ hl).trans ?_
    rw [hψsq]
    exact Lam3_le RkP_nonneg RkP_symm (RkP_row hd hP hdeg) EkP_nonneg hd (k - 1) le_rfl σ
      (by rw [hlen])
  have hpairs := sum_pairs_le ψ hψ0 hψ1 t ht0 ht1 (k - 2) u
  have hA3 : 0 ≤ 3 * A ^ 3 := by positivity
  refine hsum.trans ((sum_le_sum hσ).trans ?_)
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left hpairs hA3

/-- **§4, `lem:fewchanges`** of `intersection.md`: a simple trajectory with `k` marks and at most
`η k` gaps has walk mass at most `C (n+1)^C e^{-c k}`. -/
theorem few_changes_gen (d : ℕ) (hd : 2 ≤ d) : ∃ η c C : ℝ, 0 < η ∧ 0 < c ∧ 0 < C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) →
      ∀ (P : List V), IsSPath G P → ∀ (u₀ u₁ : V) (l k : ℕ), 1 ≤ l →
        walkMass G d u₀ u₁ l (fun Q => (decomp P Q).k = k ∧
          (gaps (decomp P Q).sk : ℝ) ≤ η * k) ≤
          C * ((Fintype.card V : ℝ) + 1) ^ C * Real.exp (-c * k) := by
  have hψ2 : 0 < psi2 d := psi2_pos (by omega)
  have hψ2' : psi2 d < 1 := psi2_lt_one d
  obtain ⟨ψ, hψdef⟩ : ∃ ψ, ψ = Real.sqrt (psi2 d) := ⟨_, rfl⟩
  have hψ0 : 0 < ψ := hψdef ▸ Real.sqrt_pos.2 hψ2
  have hψ1 : ψ < 1 := hψdef ▸ sqrt_lt_one' hψ2'
  have hψsq : ψ ^ 2 = psi2 d := hψdef ▸ Real.sq_sqrt hψ2.le
  obtain ⟨t, htdef⟩ : ∃ t, t = (1 - ψ) / 2 := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [htdef]; linarith
  have ht1 : t ≤ 1 := by rw [htdef]; linarith
  have hρ1 : (1 + t) * ψ < 1 := by rw [htdef]; nlinarith
  have hρ0 : 0 < (1 + t) * ψ := by positivity
  have htψ0 : 0 < t * ψ := by positivity
  have htψ1 : t * ψ < 1 := by
    have : t * ψ ≤ t := mul_le_of_le_one_right ht0.le hψ1.le
    rw [htdef] at this ⊢; linarith
  have hLq : 0 < Real.log (t * ψ)⁻¹ := Real.log_pos (one_lt_inv₀ htψ0 |>.2 htψ1)
  have hLρ : Real.log ((1 + t) * ψ) < 0 := Real.log_neg hρ0 hρ1
  obtain ⟨η, hηdef⟩ : ∃ η, η = -Real.log ((1 + t) * ψ) / (4 * Real.log (t * ψ)⁻¹) := ⟨_, rfl⟩
  obtain ⟨c, hcdef⟩ : ∃ c, c = -Real.log ((1 + t) * ψ) / 2 := ⟨_, rfl⟩
  have hη : 0 < η := by rw [hηdef]; apply div_pos <;> linarith
  have hc : 0 < c := by rw [hcdef]; linarith
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = (4 * d + 4 * d / psi2 d + 4) / psi2 d + 1 := ⟨_, rfl⟩
  have hκ : 0 < κ := by rw [hκdef]; positivity
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = max 9 (max (6 * κ ^ 3 *
      Real.exp (-2 * Real.log ((1 + t) * ψ))) (Real.exp c)) := ⟨_, rfl⟩
  have hC9 : 9 ≤ C := hCdef ▸ le_max_left _ _
  have hC1 : 6 * κ ^ 3 * Real.exp (-2 * Real.log ((1 + t) * ψ)) ≤ C :=
    hCdef ▸ (le_max_left _ _).trans (le_max_right _ _)
  have hC2 : Real.exp c ≤ C := hCdef ▸ (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨η, c, C, hη, hc, by linarith, ?_⟩
  intro V _ _ G _ hdeg P hP u₀ u₁ l k hl
  obtain ⟨N, hNdef⟩ : ∃ N : ℝ, N = (Fintype.card V : ℝ) + 1 := ⟨_, rfl⟩
  rw [← hNdef]
  have hN1 : 1 ≤ N := by rw [hNdef]; have : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _; linarith
  have hNC : 1 ≤ N ^ C := Real.one_le_rpow hN1 (by linarith)
  have hexp0 : 0 < Real.exp (-c * k) := Real.exp_pos _
  have hRHS0 : 0 ≤ C * N ^ C * Real.exp (-c * k) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) hexp0.le
  by_cases hk : k ≤ 1
  · refine (walkMass_le_one (by omega) hdeg u₀ u₁ hl _).trans ?_
    have h1 : Real.exp (-c) ≤ Real.exp (-c * k) := by
      apply Real.exp_le_exp.2
      have : (k : ℝ) ≤ 1 := by exact_mod_cast hk
      nlinarith
    have h2 : Real.exp c * Real.exp (-c) = 1 := by rw [← Real.exp_add]; simp
    calc (1 : ℝ) = Real.exp c * Real.exp (-c) := h2.symm
      _ ≤ C * N ^ C * Real.exp (-c * k) := by
          have := mul_le_mul hC2 hNC zero_le_one (by linarith)
          rw [mul_one] at this
          exact mul_le_mul this h1 (Real.exp_pos _).le
            (mul_nonneg (by linarith) (by linarith))
  push Not at hk
  by_cases hkn : k - 1 ≤ Fintype.card V
  swap
  · refine le_trans ?_ hRHS0
    refine (walkMass_mono d u₀ u₁ l _ (fun _ => False) fun Q hQ hE => ?_).trans
      (le_of_eq (walkMass_false G d u₀ u₁ l))
    obtain ⟨hs, -, -⟩ := mem_wbase.1 hQ
    obtain ⟨hlen, -⟩ := run_cmps_decomp hP.1 hs.1 hP.2.1 hs.2.1
    have h1 := cmps_length_le P Q
    have h2 := hs.2.1.length_le_card
    rw [hlen, hE.1] at h1
    exact hkn (by omega)
  have hmain := few_changes_sum hd hdeg hP u₀ u₁ hl hk η hη.le ψ hψ0.le hψ1.le hψsq t ht0 ht1
  have hdecay := decay_le ψ t hψ0 hψ1 ht0 htψ1 hρ1 k ⌊2 * η * k⌋₊ hk
    (by rw [← hηdef]; exact Nat.floor_le (by positivity))
  rw [← hcdef] at hdecay
  -- the growth constant
  have hm : (P.length : ℝ) ≤ N := by
    have := hP.2.1.length_le_card
    have : (P.length : ℝ) ≤ Fintype.card V := by exact_mod_cast this
    rw [hNdef]; linarith
  have hcardN : (Fintype.card (PortI P.length d) : ℝ) ≤ d * N := by
    simp only [PortI, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    have : ((d - 1 : ℕ) : ℝ) ≤ d := by exact_mod_cast Nat.sub_le d 1
    have h0 : (0 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have h1 : (0 : ℝ) ≤ (P.length : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hT : ((k - 1 : ℕ) : ℝ) ≤ N := by
    have : ((k - 1 : ℕ) : ℝ) ≤ Fintype.card V := by exact_mod_cast hkn
    rw [hNdef]; linarith
  have hA := growth_le (P.length : ℝ) (Fintype.card (PortI P.length d) : ℝ) ((k - 1 : ℕ) : ℝ) N d
    (psi2 d) hψ2 (Nat.cast_nonneg _) hN1 (Nat.cast_nonneg _) hm (Nat.cast_nonneg _) hcardN
    (Nat.cast_nonneg _) hT
  rw [← hκdef] at hA
  set A : ℝ := (2 * P.length * ((Fintype.card (PortI P.length d) : ℝ) *
    (1 + 2 / psi2 d * ((k - 1 : ℕ) : ℝ)) + Fintype.card (PortI P.length d) + 1) + 2) /
      psi2 d + 1 with hAdef
  have hA0 : 0 ≤ A := by rw [hAdef]; positivity
  have hA3κ : 3 * A ^ 3 ≤ 3 * (κ ^ 3 * N ^ 9) := by
    have : A ^ 3 ≤ κ ^ 3 * N ^ 9 := by
      calc A ^ 3 ≤ (κ * N ^ 3) ^ 3 := pow_le_pow_left₀ hA0 hA 3
        _ = κ ^ 3 * N ^ 9 := by ring
    linarith
  have hN9 : N ^ (9 : ℕ) ≤ N ^ C := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by exact_mod_cast hC9)
  set D := 2 * (1 + t) ^ (k - 2) / t ^ ⌊2 * η * k⌋₊ * ψ ^ (k - 2 - ⌊2 * η * k⌋₊) with hDdef
  have hD0 : 0 ≤ D := by rw [hDdef]; positivity
  refine hmain.trans ?_
  have hE0 : 0 ≤ Real.exp (-2 * Real.log ((1 + t) * ψ)) := (Real.exp_pos _).le
  calc 3 * A ^ 3 * D
      ≤ 3 * (κ ^ 3 * N ^ 9) * (2 * Real.exp (-2 * Real.log ((1 + t) * ψ)) *
          Real.exp (-c * k)) := mul_le_mul hA3κ hdecay hD0 (by positivity)
    _ = (6 * κ ^ 3 * Real.exp (-2 * Real.log ((1 + t) * ψ))) * N ^ 9 * Real.exp (-c * k) := by
        ring
    _ ≤ C * N ^ C * Real.exp (-c * k) := by
        have hN9' : (0 : ℝ) ≤ N ^ 9 := by positivity
        gcongr

end CritFPTAS.FewCh
