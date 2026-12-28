import CritFPTAS.Process
import CritFPTAS.Residuals

/-!
# APPROXHYP FT-1 (node D2 A-GIBBS): Lean's `Aw` in Gibbs form

Design: `formalization/reports/APPROXHYP-design.md` §3 FT-1, §2.5 D2, §4.1 item 19.

Source: `proof/algorithm.md:11–21`:

> At a live history `P` let `G_P` be the remaining graph … Put
> `A(P) = q^{-t-e(P)} Z(G_P)/Z(G)`, `Z(H) = ∑_{I independent in H} λ^{|I|}`.
> Here `e(P)` counts earlier slots with multiplicities, including missing slots. …
> `A(Pi) = A(P) (z/q) ∏_{j<i} (z_j/q)` (A1).

and `proof/interpolation.md:22` ("On a live path `H(1,1) = UA`, since forcing a vacancy twice leaves
the same constraint, with both factors of `1/q` retained"), which reads `A` as a Gibbs probability
`q^{-t-e} μ_S(σ ≡ 0 on S ∖ R_w)`.

Lean defines `DeletionTree.Aw` (`Residuals.lean`) **through (A1)**; this file states that on the
concrete walk it equals the closed form of `algorithm.md:13`.

* `earlierCount w` — `e(P)`: the number of earlier slots counted with multiplicity, including
  missing slots, i.e. the sum over departures of the selected position `(w j).2`.
* `hardcoreProb G λ S E` — the hard-core probability `μ_{G[S],λ}(E)` of an event `E` on
  independent sets of `G[S]`.

Main statements (frozen): `Z_eq_sum_indepSets_subset`, `Aw_eq_Zratio`, `Aw_eq_gibbs`.
-/

namespace CritFPTAS.AH

open Finset

/-- `e(P)` (`proof/algorithm.md:16`): the number of earlier slots with multiplicities, including
missing slots, along a history — the sum over all departures of the selected position. -/
def earlierCount {d : ℕ} : ∀ {t : ℕ}, Word d t → ℕ
  | 0, _ => 0
  | _ + 1, w => earlierCount (Fin.tail w) + ((w 0).2 : ℕ)

open Classical in
/-- The hard-core (Gibbs) probability of an event `E` on independent sets of `G[S]` at activity
`lam`: `μ_{G[S],λ}(E) = Z(S)⁻¹ ∑_{I ⊆ S independent, E I} λ^{|I|}`. -/
noncomputable def hardcoreProb {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (lam : ℝ) (S : Finset V) (E : Finset V → Prop) : ℝ :=
  (∑ I ∈ indepSets G S, if E I then lam ^ I.card else 0) / Z G lam S

/-- **Restriction of the partition function** (`proof/algorithm.md:13–14`): for `R ⊆ S`,
`Z(G[R]) = ∑_{I ⊆ S independent, I ⊆ R} λ^{|I|}`, i.e. `Z(R)/Z(S) = μ_S(I ⊆ R)`. -/
theorem Z_eq_sum_indepSets_subset {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (lam : ℝ) {R S : Finset V} (hRS : R ⊆ S) :
    Z G lam R = ∑ I ∈ indepSets G S, if I ⊆ R then lam ^ I.card else 0 := by
  unfold Z
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext I
  simp only [indepSets, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨hIR, hI⟩
    exact ⟨⟨hIR.trans hRS, hI⟩, hIR⟩
  · rintro ⟨⟨-, hI⟩, hIR⟩
    exact ⟨hIR, hI⟩


/-! ### Helpers for `Aw_eq_Zratio`: telescoping the child vacancies -/

theorem card_filter_lt_fin {d : ℕ} (i : Fin d) :
    (Finset.univ.filter (fun j : Fin d => j < i)).card = (i : ℕ) := by
  have : Finset.univ.filter (fun j : Fin d => j < i) = Finset.Iio i := by
    ext j; simp
  rw [this, Fin.card_Iio]

section Telescope

variable {V : Type*} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-- Slot contents of `cur` (with arrival `pred`) at the order positions `< m`. -/
def earlierN (st : WalkState V) (π : Equiv.Perm (Fin d)) (m : ℕ) : Finset V :=
  (Finset.univ.filter (fun j : Fin d => (j : ℕ) < m)).biUnion
    (fun j => (P.slots st.cur st.pred (π j)).toFinset)

theorem earlier_eq_earlierN (st : WalkState V) (π : Equiv.Perm (Fin d)) (i : Fin d) :
    P.earlier st π i = earlierN P st π i := by
  unfold DirectedProblem.earlier earlierN
  congr 1

theorem earlierN_succ (st : WalkState V) (π : Equiv.Perm (Fin d)) (m : ℕ) (hm : m < d) :
    earlierN P st π (m + 1) =
      earlierN P st π m ∪ (P.slots st.cur st.pred (π ⟨m, hm⟩)).toFinset := by
  unfold earlierN
  have : Finset.univ.filter (fun j : Fin d => (j : ℕ) < m + 1) =
      insert ⟨m, hm⟩ (Finset.univ.filter (fun j : Fin d => (j : ℕ) < m)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [this, Finset.biUnion_insert, Finset.union_comm]

theorem prod_zc_succ (hd : 2 ≤ d) {t : ℕ} (w : Word d t) {st : WalkState V}
    (h : P.run w = some st) (π : Equiv.Perm (Fin d)) (m : ℕ) (hm : m < d) :
    (P.toTree hd).zc w π ⟨m, hm⟩ =
      Z P.G (lamc d) ((st.R.erase st.cur) \ earlierN P st π (m + 1)) /
        Z P.G (lamc d) ((st.R.erase st.cur) \ earlierN P st π m) := by
  classical
  have hlam := (lamc_pos hd).le
  have hrun : P.run (ext w (π, ⟨m, hm⟩)) = P.step st (π, ⟨m, hm⟩) := by
    rw [DirectedProblem.run_ext, h]; rfl
  rw [earlierN_succ P st π m hm]
  set E := earlierN P st π m with hE
  have hZpos := (Z_pos (G := P.G) hlam ((st.R.erase st.cur) \ E)).ne'
  unfold DeletionTree.zc
  show (if P.live (ext w (π, ⟨m, hm⟩)) then P.zw (lamc d) (ext w (π, ⟨m, hm⟩)) else 1) = _
  simp only [DirectedProblem.live, DirectedProblem.zw, hrun]
  unfold DirectedProblem.step
  dsimp only
  cases hj : P.slots st.cur st.pred (π ⟨m, hm⟩) with
  | none =>
    simp [hZpos]
  | some u =>
    have huE : u ∉ E := by
      intro huE
      rw [hE] at huE
      unfold earlierN at huE
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        Option.mem_toFinset, Option.mem_def] at huE
      obtain ⟨j, hjm, hju⟩ := huE
      have := π.injective (P.slot_inj _ _ _ _ _ hju hj)
      rw [this] at hjm
      simp at hjm
    have hucur : u ≠ st.cur := (P.G.ne_of_adj (P.slot_adj _ _ _ _ hj).1).symm
    have hset : (st.R.erase st.cur) \ (E ∪ ({u} : Finset V)) =
        ((st.R.erase st.cur) \ E).erase u := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton,
        Finset.mem_erase]; tauto
    have hE' : P.earlier st π ⟨m, hm⟩ = E := by rw [earlier_eq_earlierN]
    by_cases huR : u ∈ st.R
    · simp only [huR, if_true, Option.isSome_some, Option.toFinset_some, hset, hE']
      rfl
    · have hset2 : (st.R.erase st.cur) \ insert u E = (st.R.erase st.cur) \ E := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨h1, fun h => h2 (Or.inr h)⟩
        · rintro ⟨⟨h1, h2⟩, h3⟩
          refine ⟨⟨h1, h2⟩, ?_⟩
          rintro (rfl | h)
          · exact huR h2
          · exact h3 h
      simp [huR]
      rw [hset2, div_self hZpos]

theorem prod_zc_upto (hd : 2 ≤ d) {t : ℕ} (w : Word d t) {st : WalkState V}
    (h : P.run w = some st) (π : Equiv.Perm (Fin d)) :
    ∀ m : ℕ, m ≤ d →
      ∏ j ∈ Finset.univ.filter (fun j : Fin d => (j : ℕ) < m), (P.toTree hd).zc w π j =
        Z P.G (lamc d) ((st.R.erase st.cur) \ earlierN P st π m) /
          Z P.G (lamc d) (st.R.erase st.cur)
  | 0, _ => by
    have hZ := (Z_pos (G := P.G) (lamc_pos hd).le (st.R.erase st.cur)).ne'
    have : earlierN P st π 0 = ∅ := by simp [earlierN]
    simp [this, hZ]
  | m + 1, hm => by
    have hm' : m < d := by omega
    have hfil : Finset.univ.filter (fun j : Fin d => (j : ℕ) < m + 1) =
        insert ⟨m, hm'⟩ (Finset.univ.filter (fun j : Fin d => (j : ℕ) < m)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    rw [hfil, Finset.prod_insert (by simp), prod_zc_upto hd w h π m hm'.le,
      prod_zc_succ P hd w h π m hm']
    have hZ := (Z_pos (G := P.G) (lamc_pos hd).le
      ((st.R.erase st.cur) \ earlierN P st π m)).ne'
    field_simp

/-- `∏_{j < i} (z_j / q) = q^{-i} Z(R_new) / Z(R ∖ cur)`. -/
theorem prod_zc_filter (hd : 2 ≤ d) {t : ℕ} (w : Word d t) {st : WalkState V}
    (_h : P.run w = some st) (π : Equiv.Perm (Fin d)) (i : Fin d) :
    ∏ j ∈ Finset.univ.filter (fun j : Fin d => j < i), (P.toTree hd).zc w π j / qd d =
      (∏ j ∈ Finset.univ.filter (fun j : Fin d => j < i), (P.toTree hd).zc w π j) /
        qd d ^ (Finset.univ.filter (fun j : Fin d => j < i)).card := by
  rw [Finset.prod_div_distrib, Finset.prod_const]

theorem prod_zc_eq (hd : 2 ≤ d) {t : ℕ} (w : Word d t) {st : WalkState V}
    (h : P.run w = some st) (π : Equiv.Perm (Fin d)) (i : Fin d) :
    ∏ j ∈ Finset.univ.filter (fun j : Fin d => j < i), (P.toTree hd).zc w π j =
      Z P.G (lamc d) ((st.R.erase st.cur) \ P.earlier st π i) /
        Z P.G (lamc d) (st.R.erase st.cur) := by
  rw [earlier_eq_earlierN, ← prod_zc_upto P hd w h π i i.isLt.le]
  rfl

end Telescope

/-- **FT-1, `Aw` in closed form** (`proof/algorithm.md:11–21`; design §3 FT-1, §4.1 item 19).
On a live history `w` of the concrete walk with state `st` (remaining set `st.R`),
`A(w) = q^{-t-e(w)} Z(G[R_w]) / Z(G[S])` at the critical activity, where Lean's `Aw` is defined
through (A1). -/
theorem Aw_eq_Zratio {V : Type*} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d) (hd : 2 ≤ d)
    {t : ℕ} (w : Word d t) {st : WalkState V} (h : P.run w = some st) :
    (P.toTree hd).Aw t w =
      (qd d)⁻¹ ^ (t + earlierCount w) * (Z P.G (lamc d) st.R / Z P.G (lamc d) P.S) := by
  induction t generalizing st with
  | zero =>
    simp only [DirectedProblem.run, Option.some.injEq] at h
    subst h
    have hZ := (Z_pos (G := P.G) (lamc_pos hd).le P.S).ne'
    simp [DeletionTree.Aw, earlierCount, hZ]
  | succ t ih =>
    have hw : P.run w = (P.run (Fin.tail w)).bind (fun st => P.step st (w 0)) := rfl
    rw [hw] at h
    obtain ⟨st0, h0, hs⟩ := Option.bind_eq_some_iff.1 h
    have I0 := P.run_inv (Fin.tail w) st0 h0
    obtain ⟨u, hu, huR, rfl⟩ := P.step_eq_some hs
    have hlam := (lamc_pos hd).le
    have hq := (qd_pos hd).ne'
    rw [DeletionTree.Aw, ih (Fin.tail w) h0]
    have hz : (P.toTree hd).z (Fin.tail w) = vac P.G (lamc d) st0.R st0.cur := by
      show P.zw (lamc d) (Fin.tail w) = _
      simp [DirectedProblem.zw, h0]
    rw [hz, prod_zc_filter P hd (Fin.tail w) h0 (w 0).1 (w 0).2]
    have hcard : (Finset.univ.filter (fun j : Fin d => j < (w 0).2)).card = ((w 0).2 : ℕ) :=
      card_filter_lt_fin (w 0).2
    rw [hcard, prod_zc_eq P hd (Fin.tail w) h0 (w 0).1 (w 0).2]
    simp only [earlierCount, vac, inv_pow, pow_add, pow_succ]
    have hZR := (Z_pos (G := P.G) hlam st0.R).ne'
    have hZE := (Z_pos (G := P.G) hlam (st0.R.erase st0.cur)).ne'
    have hZS := (Z_pos (G := P.G) hlam P.S).ne'
    field_simp

/-- **FT-1, Gibbs form** (`proof/algorithm.md:13`, `proof/interpolation.md:22`; design §2.5 D2):
`A(w) = q^{-t-e(w)} μ_{G[S],λ_c}(σ ≡ 0 on S ∖ R_w)`. -/
theorem Aw_eq_gibbs {V : Type*} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d) (hd : 2 ≤ d)
    {t : ℕ} (w : Word d t) {st : WalkState V} (h : P.run w = some st) :
    (P.toTree hd).Aw t w = (qd d)⁻¹ ^ (t + earlierCount w) *
      hardcoreProb P.G (lamc d) P.S (fun I => Disjoint I (P.S \ st.R)) := by
  classical
  rw [Aw_eq_Zratio P hd w h]
  congr 1
  unfold hardcoreProb
  congr 1
  rw [Z_eq_sum_indepSets_subset P.G (lamc d) (P.run_inv w st h).sub]
  refine Finset.sum_congr rfl fun I hI => ?_
  have hIS : I ⊆ P.S := (Finset.mem_powerset.1 (Finset.mem_filter.1 hI).1)
  have hiff : Disjoint I (P.S \ st.R) ↔ I ⊆ st.R := by
    constructor
    · intro hdis x hx
      by_contra hxR
      exact Finset.disjoint_left.1 hdis hx (Finset.mem_sdiff.2 ⟨hIS hx, hxR⟩)
    · intro hIR
      exact Finset.disjoint_left.2 fun x hx hx' => (Finset.mem_sdiff.1 hx').2 (hIR hx)
  by_cases h1 : I ⊆ st.R
  · rw [if_pos h1, if_pos (hiff.2 h1)]
  · rw [if_neg h1, if_neg (fun h' => h1 (hiff.1 h'))]

end CritFPTAS.AH
