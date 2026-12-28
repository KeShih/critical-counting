import CritFPTAS.ScaleAbsorb
import CritFPTAS.ScaleSums

/-!
# HYP-M specification, part 5a: the leaves of scale.md Lemma 2

This file holds the proved leaves of Lemma 2 that were stated in `ScaleLemma2.lean` up to round 5
(moved here verbatim in round 6, same names and namespaces, so that the helper files
`ScaleL2*.lean` can use them and `ScaleLemma2.lean` can import those helpers).

Sources: `proof/scale.md` lines 85–141 (§4), `proof/angles.md` §3 (influence expansion),
`paper/parts/balance.tex` Lemma `lem:strict`. Reviews: V1 §3 "§4 Lemma 2", S-2 §3.4 (the constant
`(1+√3)/3` is **sharp**: margin ≈ 8.9% at `d = 2`).

Nodes:
* `vac_ratio_psi` (L2-LOGRATIO, graph identity, scale.md line 97): conditioning a sibling `z`
  vacant multiplies the vacancy of `u` by `1 + p_u Ψ(u,z)/(1 - p_z)`;
* `aPos_succ_sub`, `gSib_eq_pairs` (L2-PAIRS, scale.md (1) and line 20): `2g` as an average over
  ordered pairs of the change in the log vacancy at `u` from deleting `z`;
* `psiWalk_eq`, `psiWalk_le_arr` (L2-INFL, angles.md §3, scale.md (5)): the exact influence
  expansion along the deletion walk and its bound by the `W`-weighted first arrival;
* `endpoint_absorb` (L2-ENDPOINT, scale.md lines 119–124): exact absorption `1 - qr` of the
  truncated weights at an endpoint row with full critical side branches;
`scale_lemma2` (SCALE-LEM2, eq. (4)) itself is proved in `ScaleLemma2.lean`.
-/

namespace CritFPTAS

open Finset DeletionTree

/-! ## The sibling influence and the log-vacancy change (graph level) -/

/-- `Ψ_J(u,z) = Pr(z ∈ I | u ∈ I) - Pr(z ∈ I | u ∉ I)` in the hard-core model on `G[J]`
(for `u ≠ z`): `(1 - vac(J - N[u], z)) - (1 - vac(J - u, z))`. -/
noncomputable def psiG {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (lam : ℝ) (J : Finset V) (u z : V) : ℝ :=
  vac G lam (J.erase u) z - vac G lam (delN G J u) z

/-- **L2-LOGRATIO** (scale.md line 97, balance.tex proof of Lemma `lem:strict`):
`vac_{J-z}(u)/vac_J(u) = 1 + p_u Ψ_J(u,z)/(1 - p_z)` with `p = 1 - vac` (also trivially true,
both sides `1`, when `z ∉ J`). -/
theorem vac_ratio_psi {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {lam : ℝ} (hl : 0 ≤ lam) {J : Finset V} {u z : V} (hu : u ∈ J) (huz : u ≠ z) :
    vac G lam (J.erase z) u / vac G lam J u =
      1 + (1 - vac G lam J u) * psiG G lam J u z / vac G lam J z := by
  have hu' : u ∈ J.erase z := Finset.mem_erase.2 ⟨huz, hu⟩
  have e1 : (J.erase z).erase u = (J.erase u).erase z := Finset.erase_right_comm
  have e2 : delN G (J.erase z) u = (delN G J u).erase z := by
    ext x; simp only [delN, Finset.mem_filter, Finset.mem_erase]; tauto
  have hJ := Z_delete (G := G) lam hu
  have hJz := Z_delete (G := G) lam hu'
  rw [e1, e2] at hJz
  have hB := Z_pos (G := G) hl (J.erase u)
  have hC := Z_pos (G := G) hl (delN G J u)
  have hF := Z_pos (G := G) hl ((J.erase u).erase z)
  have hGz := Z_pos (G := G) hl ((delN G J u).erase z)
  simp only [psiG, vac]
  rw [e1, hJ, hJz]
  field_simp
  ring

/-! ## Identity (1) as an average over ordered pairs (tree level) -/

namespace DeletionTree

variable {d N : ℕ} (T : DeletionTree d N)

/-- `a_k`: the average over orders of the child log vacancy in position `k`. -/
noncomputable def aPos {t : ℕ} (w : Word d t) (k : Fin d) : ℝ :=
  (1 / (d.factorial : ℝ)) * ∑ π : Equiv.Perm (Fin d), T.xc w π k

/-- **L2-PAIRS** (scale.md line 20): `a_{k+1} - a_k` is the order average of
`x_u(J - S - z) - x_u(J - S)` where `u = π(k+1)`, `z = π(k)`, `S = π{0,…,k-1}`: the child in
position `k+1` of `π` against the child in position `k` of `π ∘ (k k+1)` (same target, `z` not
deleted). Pure reindexing. -/
theorem aPos_succ_sub {t : ℕ} (w : Word d t) (k : ℕ) (hk : k + 1 < d) :
    T.aPos w ⟨k + 1, hk⟩ - T.aPos w ⟨k, by omega⟩ =
      (1 / (d.factorial : ℝ)) * ∑ π : Equiv.Perm (Fin d),
        (T.xc w π ⟨k + 1, hk⟩ - T.xc w (π * Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩) ⟨k, by omega⟩) := by
  unfold aPos
  rw [Finset.sum_sub_distrib, mul_sub]
  congr 2
  exact (Fintype.sum_equiv (Equiv.mulRight (Equiv.swap (⟨k, by omega⟩ : Fin d) ⟨k + 1, hk⟩)) _ _
    (fun π => rfl)).symm

/-- **L2-G** (scale.md (1)): `2g = -(1/d) Σ_{k=0}^{d-2} (k+1)(d-1-k)(a_{k+1} - a_k)` (summation by
parts, `ScaleSums.sibling_identity`, `earlier_sum`, and `mv_eq`). -/
theorem gSib_eq_pairs (hd : 2 ≤ d) {t : ℕ} (w : Word d t) (hw : T.live w) :
    2 * T.gSib w = -(1 / (d : ℝ)) * ∑ k ∈ range (d - 1), ((k : ℝ) + 1) * ((d : ℝ) - 1 - k) *
      ((if h : k + 1 < d then T.aPos w ⟨k + 1, h⟩ else 0) -
        (if h : k < d then T.aPos w ⟨k, h⟩ else 0)) := by
  classical
  have hdp : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set a : ℕ → ℝ := fun k => if h : k < d then T.aPos w ⟨k, h⟩ else 0 with ha
  have hsib := sibling_identity d a
  -- per order: Σ_i Σ_{j<i} x_j = Σ_k (d-1-k) x_k
  have hper : ∀ π : Equiv.Perm (Fin d), ∑ i : Fin d, ∑ j ∈ univ.filter (fun j => j < i), T.xc w π j =
      ∑ k ∈ range d, ((d : ℝ) - 1 - k) * (if h : k < d then T.xc w π ⟨k, h⟩ else 0) := by
    intro π
    set b : ℕ → ℝ := fun k => if h : k < d then T.xc w π ⟨k, h⟩ else 0 with hb
    rw [← earlier_sum d b]
    rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ k ∈ range i, b k) d]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_filter]
    have h1 : ∑ j : Fin d, (if j < i then T.xc w π j else 0) =
        ∑ k ∈ range d, (if k < (i : ℕ) then b k else 0) := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => if k < (i : ℕ) then b k else 0) d]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hb, Fin.lt_def, dif_pos j.2]
    rw [h1, ← Finset.sum_filter]
    have : (range d).filter (fun j => j < (i : ℕ)) = range i := by
      ext j; simp only [mem_filter, mem_range]; constructor
      · rintro ⟨-, h⟩; exact h
      · intro h; exact ⟨lt_trans h i.2, h⟩
    rw [this]
  -- sum over orders
  have hfac : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
  have hcardp : ((Finset.univ : Finset (Equiv.Perm (Fin d))).card : ℝ) = d.factorial := by
    simp [Fintype.card_perm]
  have havgE : avgL (fun ℓ => ∑ j ∈ univ.filter (fun j => j < ℓ.2), T.xc w ℓ.1 j) =
      (1 / (d : ℝ)) * ∑ k ∈ range d, ((d : ℝ) - 1 - k) * a k := by
    rw [am_avgL_eq]
    simp only [hper]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, ha]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k < d
    · simp only [dif_pos hk, aPos]
      push_cast
      field_simp
    · simp [dif_neg hk]
  have hmv : T.mv w = (1 / (d : ℝ)) * ∑ k ∈ range d, a k := by
    have h1 : ∀ π : Equiv.Perm (Fin d), T.mv w = (1 / (d : ℝ)) * ∑ j, T.xc w π j :=
      fun π => (T.mv_eq hd w hw π).symm
    have h2 : (d.factorial : ℝ) * T.mv w = ∑ π : Equiv.Perm (Fin d), (1 / (d : ℝ)) * ∑ j, T.xc w π j := by
      rw [Finset.sum_congr rfl fun π _ => (h1 π).symm, Finset.sum_const, Finset.card_univ,
        Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    have h3 : ∑ k ∈ range d, a k = (1 / (d.factorial : ℝ)) * ∑ π : Equiv.Perm (Fin d), ∑ j, T.xc w π j := by
      rw [← Fin.sum_univ_eq_sum_range a d]
      simp only [ha, Fin.is_lt, dif_pos, Fin.eta, aPos]
      rw [← Finset.mul_sum, Finset.sum_comm]
    rw [h3]
    rw [← Finset.mul_sum] at h2
    field_simp
    field_simp at h2
    linarith
  unfold gSib
  rw [havgE, hmv]
  have e2 : ∑ k ∈ range d, ((d : ℝ) - 1 - 2 * k) * a k =
      2 * ∑ k ∈ range d, ((d : ℝ) - 1 - k) * a k - ((d : ℝ) - 1) * ∑ k ∈ range d, a k := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have e3 : ∑ k ∈ range (d - 1), ((k : ℝ) + 1) * ((d : ℝ) - 1 - k) *
      ((if h : k + 1 < d then T.aPos w ⟨k + 1, h⟩ else 0) - (if h : k < d then T.aPos w ⟨k, h⟩ else 0)) =
      ∑ k ∈ range (d - 1), ((k : ℝ) + 1) * ((d : ℝ) - 1 - k) * (a (k + 1) - a k) := rfl
  have hsib' : ∑ k ∈ range (d - 1), ((k : ℝ) + 1) * ((d : ℝ) - 1 - k) * (a (k + 1) - a k) =
      -∑ k ∈ range d, ((d : ℝ) - 1 - 2 * k) * a k := by linarith
  rw [e3, hsib', e2]
  field_simp

/-- A full subtree of depth `M` has truncated vacancy exactly `q`. -/
theorem ep_zTrunc_full (hd : 2 ≤ d) : ∀ (M : ℕ) {t : ℕ} (v : Word d t), T.FullR M v →
    T.zTrunc M v = qd d
  | 0, _, _, _ => rfl
  | M + 1, t, v, hF => by
    classical
    have hF' : ∀ ℓ : Letter d, T.live (ext v ℓ) ∧ T.FullR M (ext v ℓ) := hF
    simp only [DeletionTree.zTrunc]
    have e : ∀ j : Fin d, (if T.live (ext v (1, j)) then T.zTrunc M (ext v (1, j)) else 1) = qd d :=
      fun j => by rw [if_pos (hF' (1, j)).1, ep_zTrunc_full hd M _ (hF' (1, j)).2]
    simp only [e, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact fixed_point hd

/-- **L2-ENDPOINT** (scale.md lines 119–124; V1: "with the boundary value `p_*` the truncated
endpoint absorption equals `1 - qr` exactly on a regular neighbourhood"). At a row where exactly
the slot `j₀` fails (in every order) and every live child has all continuations of length `≤ M`
live, the truncated weights give absorption exactly `1 - q r`, `r = d/√(d²-d+1)`. -/
theorem endpoint_absorb (hd : 2 ≤ d) (R M : ℕ) (hR : 1 ≤ R) {t : ℕ} (w : Word d t)
    (hw : T.live w) (j₀ : Fin d) (hfail : ∀ π j, ¬ T.live (ext w (π, j)) ↔ π j = j₀)
    (hfull : ∀ π j, T.live (ext w (π, j)) → T.FullR M (ext w (π, j))) :
    1 - avgL (T.lW R M w) = 1 - qd d * ((d : ℝ) / Real.sqrt ((d : ℝ) ^ 2 - d + 1)) := by
  classical
  have hl := lamc_pos hd
  have hq := qd_pos hd
  have hdp : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hF : ¬ T.FullR R w := by
    obtain ⟨R', rfl⟩ : ∃ R', R = R' + 1 := ⟨R - 1, by omega⟩
    intro h
    exact (hfail 1 j₀).2 rfl (h (1, j₀)).1
  have hzc : ∀ π j, T.zcT M w π j = if π j = j₀ then 1 else qd d := by
    intro π j
    unfold DeletionTree.zcT
    by_cases hj : π j = j₀
    · rw [if_neg (fun h => (hfail π j).2 hj h), if_pos hj]
    · have hl' : T.live (ext w (π, j)) := by
        by_contra h; exact hj ((hfail π j).1 h)
      rw [if_pos hl', if_neg hj, T.ep_zTrunc_full hd M _ (hfull π j hl')]
  have hcard : ∀ π : Equiv.Perm (Fin d), (Finset.univ.filter (fun j => ¬ π j = j₀)).card = d - 1 := by
    intro π
    have h1 : (Finset.univ.filter (fun j => π j = j₀)).card = 1 := by
      rw [Finset.card_eq_one]
      refine ⟨π.symm j₀, ?_⟩
      ext j; simp [Equiv.eq_symm_apply]
    have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin d)))
      (fun j => π j = j₀)
    simp only [Finset.card_univ, Fintype.card_fin, h1] at h2
    omega
  have hprod : ∀ π : Equiv.Perm (Fin d), ∏ j, T.zcT M w π j = qd d ^ (d - 1) := by
    intro π
    simp only [hzc]
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const, hcard]
  have hpe := pe_eq hd
  have hpar : ∀ π, 1 - T.zParT M w π = (d : ℝ) / ((d : ℝ) ^ 2 - d + 1) := by
    intro π
    unfold DeletionTree.zParT
    rw [hprod, ← hpe]
    have : 0 < 1 + lamc d * qd d ^ (d - 1) := by positivity
    field_simp
    ring
  set r : ℝ := (d : ℝ) / Real.sqrt ((d : ℝ) ^ 2 - d + 1) with hr
  have hr2 := lemma2_r_sq hd
  have hden : (0 : ℝ) < (d : ℝ) ^ 2 - d + 1 := by nlinarith
  have hr0 : 0 ≤ r := by positivity
  have hlive_val : ∀ π i, π i ≠ j₀ → T.lW R M w (π, i) = r := by
    intro π i hi
    rw [s1_lW_close_eq hd T R M w hF, hpar, hzc, if_neg hi]
    have h1q : 1 - qd d = 1 / (d : ℝ) := by unfold qd; field_simp; ring
    have hden' := hden.ne'
    have hdp' := hdp.ne'
    rw [h1q, mul_assoc, ← Real.sqrt_mul (by positivity),
      show (d : ℝ) / ((d : ℝ) ^ 2 - d + 1) * (1 / d) = ((d : ℝ) ^ 2 - d + 1)⁻¹ by field_simp,
      Real.sqrt_inv, hr, div_eq_mul_inv]
  have hdead_val : ∀ π i, π i = j₀ → T.lW R M w (π, i) = 0 := by
    intro π i hi
    unfold DeletionTree.lW
    rw [if_neg hF, if_neg (fun h => (hfail π i).2 hi h)]
  have hsum : ∀ π : Equiv.Perm (Fin d), ∑ i, T.lW R M w (π, i) = ((d : ℝ) - 1) * r := by
    intro π
    have e : ∀ i, T.lW R M w (π, i) = if π i = j₀ then 0 else r := by
      intro i
      split_ifs with hi
      · exact hdead_val π i hi
      · exact hlive_val π i hi
    simp only [e]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, hcard, nsmul_eq_mul]
    rw [Nat.cast_sub (by omega : 1 ≤ d)]; push_cast; ring
  rw [am_avgL_eq]
  simp only [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  have hfac : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
  unfold qd
  push_cast
  field_simp

end DeletionTree

/-! ## The influence expansion along the deletion walk (angles.md §3) -/

namespace DirectedProblem

variable {V : Type*} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-- The signed influence expansion as a value function: `1` on arrival at `z`, otherwise
`d · E_ℓ[-p_child · ψ(child)]` (zero on failed or dead histories). -/
noncomputable def psiWalk (hd : 2 ≤ d) (z : V) : ℕ → ∀ t : ℕ, Word d t → ℝ
  | 0, _, _ => 0
  | k + 1, t, w =>
    match P.run w with
    | none => 0
    | some st =>
      if st.cur = z then 1
      else (d : ℝ) * avgL (fun ℓ => -((P.toTree hd).occ (ext w ℓ)) * psiWalk hd z k (t + 1) (ext w ℓ))

/-- The `g`-weighted first live arrival at `z`, with terminal value `√p` at the arrival
(scale.md (5) is `arrWeight (wFac) / √p_u` at the child `u`). -/
noncomputable def arrWeight (hd : 2 ≤ d) (g : Factor d) (z : V) : ℕ → ∀ t : ℕ, Word d t → ℝ
  | 0, _, _ => 0
  | k + 1, t, w =>
    match P.run w with
    | none => 0
    | some st =>
      if st.cur = z then Real.sqrt ((P.toTree hd).occ w)
      else avgL (fun ℓ => g t w ℓ * arrWeight hd g z k (t + 1) (ext w ℓ))

/-- One deletion of the influence telescope: deleting `v` from `J` changes the vacancy of `z` by
`-p_v · Ψ_J(v,z)` (with `Ψ_J(z,z) := 1`). -/
theorem psi_step_identity {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {lam : ℝ} (hl : 0 ≤ lam) {J : Finset V} {v z : V} (hv : v ∈ J) :
    vac G lam J z - vac G lam (J.erase v) z =
      -(1 - vac G lam J v) * (if v = z then 1 else psiG G lam J v z) := by
  split_ifs with hzv
  · subst hzv
    rw [vac_of_not_mem hl (Finset.notMem_erase v J)]; ring
  · have hv' : v ∈ J.erase z := Finset.mem_erase.2 ⟨hzv, hv⟩
    have e1 : (J.erase v).erase z = (J.erase z).erase v := Finset.erase_right_comm
    have e2 : (delN G J v).erase z = delN G (J.erase z) v := by
      ext x; simp only [delN, Finset.mem_filter, Finset.mem_erase]; tauto
    have hJ := Z_delete (G := G) lam hv
    have hJz := Z_delete (G := G) lam hv'
    have hA := Z_pos (G := G) hl J
    have hB := Z_pos (G := G) hl (J.erase v)
    have hC := Z_pos (G := G) hl (delN G J v)
    simp only [psiG, vac]
    rw [e1, e2, hJz]
    field_simp
    rw [hJ]
    ring

/-- The remaining set after deleting the current vertex and its slot neighbours in positions
`< m` of the order `π`. -/
def psiJ (st : WalkState V) (π : Equiv.Perm (Fin d)) (m : ℕ) : Finset V :=
  (st.R.erase st.cur).filter
    (fun x => ∀ j : Fin d, j.val < m → P.slots st.cur st.pred (π j) ≠ some x)

theorem psiJ_zero (st : WalkState V) (π : Equiv.Perm (Fin d)) :
    P.psiJ st π 0 = st.R.erase st.cur := by
  ext x; simp [psiJ]

theorem psiJ_earlier (st : WalkState V) (π : Equiv.Perm (Fin d)) (i : Fin d) :
    P.psiJ st π i.val = (st.R.erase st.cur) \ P.earlier st π i := by
  ext x
  simp only [psiJ, Finset.mem_filter, Finset.mem_sdiff, P.mem_earlier, not_exists, not_and]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun j hj => h2 j (Fin.lt_def.1 hj)⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun j hj => h2 j (Fin.lt_def.2 hj)⟩

theorem psiJ_succ (st : WalkState V) (π : Equiv.Perm (Fin d)) (i : Fin d) :
    P.psiJ st π (i.val + 1) =
      (P.psiJ st π i.val).filter (fun x => P.slots st.cur st.pred (π i) ≠ some x) := by
  ext x
  simp only [psiJ, Finset.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, fun j hj => h2 j (by omega)⟩, h2 i (by omega)⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, fun j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
    · exact h2 j hj
    · rw [show j = i from Fin.ext hj]; exact h3

theorem psiJ_last {t : ℕ} (st : WalkState V) (I : P.RunInv st t) (π : Equiv.Perm (Fin d)) :
    P.psiJ st π d = delN P.G st.R st.cur := by
  ext x
  simp only [psiJ, delN, Finset.mem_filter]
  refine and_congr_right fun hx => ?_
  constructor
  · intro h hadj
    obtain ⟨j, hj⟩ := P.slot_cover st.cur st.pred x (I.sub (Finset.mem_of_mem_erase hx)) hadj
      (fun h' => I.pred x h' (Finset.mem_of_mem_erase hx)) I.root I.adj
    exact h (π.symm j) (π.symm j).isLt (by rw [Equiv.apply_symm_apply]; exact hj)
  · intro h j _ hj
    exact h (P.slot_adj _ _ _ _ hj).1

/-- The strengthened influence expansion: with enough fuel, the walk value is `1` at `z` and
`Ψ_R(u,z)` elsewhere (`0` once `z` has been deleted). -/
theorem psiWalk_eq_aux (hd : 2 ≤ d) (z : V) : ∀ (k t : ℕ) (w : Word d t) (st : WalkState V),
    P.run w = some st → st.R.card ≤ k →
      P.psiWalk hd z k t w = if st.cur = z then 1 else psiG P.G (lamc d) st.R st.cur z := by
  have hl := (lamc_pos hd).le
  intro k
  induction k with
  | zero =>
    intro t w st h hk
    have := Finset.card_pos.2 ⟨_, (P.run_inv w st h).cur_mem⟩
    omega
  | succ k ih =>
    intro t w st h hk
    have I := P.run_inv w st h
    simp only [psiWalk, h]
    split_ifs with hz
    · rfl
    have hrun : ∀ ℓ : Letter d, P.run (ext w ℓ) = P.step st ℓ := fun ℓ => by
      rw [P.run_ext, h]; rfl
    have hocc : ∀ ℓ : Letter d, (P.toTree hd).occ (ext w ℓ) = 1 - P.zw (lamc d) (ext w ℓ) :=
      fun _ => rfl
    have hterm : ∀ (π : Equiv.Perm (Fin d)) (i : Fin d),
        -((P.toTree hd).occ (ext w (π, i))) * P.psiWalk hd z k (t + 1) (ext w (π, i)) =
          vac P.G (lamc d) (P.psiJ st π i.val) z -
            vac P.G (lamc d) (P.psiJ st π (i.val + 1)) z := by
      intro π i
      rw [hocc, P.psiJ_succ]
      have hzw : P.zw (lamc d) (ext w (π, i)) = (match P.step st (π, i) with
          | some st => vac P.G (lamc d) st.R st.cur
          | none => 1) := by
        unfold zw; rw [hrun]; rfl
      rw [hzw]
      cases hs : P.slots st.cur st.pred (π i) with
      | none =>
        have hst : P.step st (π, i) = none := by unfold step; simp [hs]
        rw [hst]; simp
      | some v =>
        have hfil : (P.psiJ st π i.val).filter (fun x => some v ≠ some x) =
            (P.psiJ st π i.val).erase v := by
          ext x; simp only [Finset.mem_filter, Finset.mem_erase, ne_eq, Option.some.injEq]; tauto
        rw [hfil]
        by_cases hvR : v ∈ st.R
        · set st' : WalkState V := ⟨(st.R.erase st.cur) \ P.earlier st π i, v, some st.cur⟩
            with hst'
          have hst : P.step st (π, i) = some st' := by unfold step; simp [hs, hvR, st']
          have hJ : P.psiJ st π i.val = st'.R := P.psiJ_earlier st π i
          have hrun' : P.run (ext w (π, i)) = some st' := by rw [hrun, hst]
          have hcard : st'.R.card ≤ k := by
            have h1 : st'.R ⊆ st.R.erase st.cur := Finset.sdiff_subset
            have h2 := Finset.card_le_card h1
            rw [Finset.card_erase_of_mem I.cur_mem] at h2
            omega
          rw [hst, ih (t + 1) (ext w (π, i)) st' hrun' hcard, hJ]
          have hv : v ∈ st'.R := (P.run_inv _ st' hrun').cur_mem
          rw [psi_step_identity P.G hl hv]
        · have hst : P.step st (π, i) = none := by unfold step; simp [hs, hvR]
          rw [hst]
          have hv : v ∉ P.psiJ st π i.val := fun hv =>
            hvR (Finset.mem_of_mem_erase (Finset.mem_filter.1 hv).1)
          rw [Finset.erase_eq_of_notMem hv]
          simp
    have hπ : ∀ π : Equiv.Perm (Fin d),
        ∑ i, -((P.toTree hd).occ (ext w (π, i))) * P.psiWalk hd z k (t + 1) (ext w (π, i)) =
          psiG P.G (lamc d) st.R st.cur z := by
      intro π
      simp only [hterm]
      rw [Fin.sum_univ_eq_sum_range (fun m => vac P.G (lamc d) (P.psiJ st π m) z -
        vac P.G (lamc d) (P.psiJ st π (m + 1)) z) d, Finset.sum_range_sub', P.psiJ_zero,
        P.psiJ_last st I]
      rfl
    rw [am_avgL_eq]
    simp only [hπ, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
    have hfac : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
    have hdp : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    push_cast
    field_simp

/-- **L2-INFL-EXACT** (angles.md line 95): at every live state with `z` present and distinct from
the current vertex `u`, `Ψ_R(u, z)` equals the walk expansion (telescope the deletions of the
neighbours of `u` in slot order). -/
theorem psiWalk_eq (hd : 2 ≤ d) {t : ℕ} (w : Word d t) (st : WalkState V)
    (hst : P.run w = some st) (z : V) (hz : z ∈ st.R) (hzu : z ≠ st.cur) :
    psiG P.G (lamc d) st.R st.cur z = P.psiWalk hd z P.S.card t w := by
  have I := P.run_inv w st hst
  rw [P.psiWalk_eq_aux hd z P.S.card t w st hst (by have := I.card; omega),
    if_neg (Ne.symm hzu)]

/-- **L2-INFL-BOUND** (scale.md (5)): `√p · |ψ| ≤` the `W`-weighted first arrival with terminal
value `√p_j`, since `d p_child √p = w · √p_child`. -/
theorem psiWalk_le_arr (hd : 2 ≤ d) (z : V) (k t : ℕ) (w : Word d t) :
    Real.sqrt ((P.toTree hd).occ w) * |P.psiWalk hd z k t w| ≤
      P.arrWeight hd (P.toTree hd).wFac z k t w := by
  have hocc : ∀ {t' : ℕ} (u : Word d t'), 0 ≤ (P.toTree hd).occ u := fun u => by
    show 0 ≤ 1 - P.zw (lamc d) u
    linarith [P.zw_le_one (lamc_pos hd).le u]
  have hcard : (0 : ℝ) ≤ (((d.factorial * d : ℕ) : ℝ))⁻¹ := by positivity
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  induction k generalizing t with
  | zero => simp [psiWalk, arrWeight]
  | succ k ih =>
    simp only [psiWalk, arrWeight]
    cases hrun : P.run w with
    | none => simp
    | some st =>
      simp only
      split_ifs with hz
      · simp
      · set o := (P.toTree hd).occ w with ho
        -- pointwise bound on each letter
        have key : ∀ ℓ : Letter d, Real.sqrt o * ((d : ℝ) *
            |-((P.toTree hd).occ (ext w ℓ)) * P.psiWalk hd z k (t + 1) (ext w ℓ)|) ≤
            (P.toTree hd).wFac t w ℓ * P.arrWeight hd (P.toTree hd).wFac z k (t + 1) (ext w ℓ) := by
          intro ℓ
          have ihℓ := ih (t + 1) (ext w ℓ)
          have hoc := hocc (ext w ℓ)
          by_cases hl : (P.toTree hd).live (ext w ℓ)
          · have hW : (P.toTree hd).wFac t w ℓ =
                (d : ℝ) * (Real.sqrt o * Real.sqrt ((P.toTree hd).occ (ext w ℓ))) := by
              show (P.toTree hd).angW w ℓ = _
              unfold DeletionTree.angW
              rw [if_pos hl, Real.sqrt_mul (hocc w)]
            rw [hW, abs_mul, abs_neg, abs_of_nonneg hoc]
            have hon := Real.sqrt_nonneg o
            set sc := Real.sqrt ((P.toTree hd).occ (ext w ℓ)) with hsc
            have hs' : sc ^ 2 = (P.toTree hd).occ (ext w ℓ) := Real.sq_sqrt hoc
            have hsn : 0 ≤ sc := Real.sqrt_nonneg _
            calc Real.sqrt o * ((d : ℝ) * ((P.toTree hd).occ (ext w ℓ) *
                  |P.psiWalk hd z k (t + 1) (ext w ℓ)|))
                = (d : ℝ) * (Real.sqrt o * sc) * (sc * |P.psiWalk hd z k (t + 1) (ext w ℓ)|) := by
                  rw [← hs']; ring
              _ ≤ _ := mul_le_mul_of_nonneg_left ihℓ (by positivity)
          · have hz0 : (P.toTree hd).occ (ext w ℓ) = 0 := by
              show 1 - P.zw (lamc d) (ext w ℓ) = 0
              have hnone : P.run (ext w ℓ) = none := by
                cases h : P.run (ext w ℓ) with
                | none => rfl
                | some _ =>
                  exact absurd (show P.live (ext w ℓ) by simp [DirectedProblem.live, h]) hl
              simp [DirectedProblem.zw, hnone]
            have hW : (P.toTree hd).wFac t w ℓ = 0 := by
              show (P.toTree hd).angW w ℓ = 0
              unfold DeletionTree.angW
              rw [if_neg hl]
            rw [hz0, hW]
            simp
        calc Real.sqrt o * |(d : ℝ) * avgL (fun ℓ => -((P.toTree hd).occ (ext w ℓ)) *
              P.psiWalk hd z k (t + 1) (ext w ℓ))|
            ≤ avgL (fun ℓ => Real.sqrt o * ((d : ℝ) *
              |-((P.toTree hd).occ (ext w ℓ)) * P.psiWalk hd z k (t + 1) (ext w ℓ)|)) := by
              unfold avgL
              rw [abs_mul, abs_of_nonneg hd0, abs_mul, abs_of_nonneg hcard, ← Finset.mul_sum,
                ← Finset.mul_sum]
              have h1 := Finset.abs_sum_le_sum_abs (fun ℓ : Letter d =>
                -((P.toTree hd).occ (ext w ℓ)) * P.psiWalk hd z k (t + 1) (ext w ℓ)) Finset.univ
              have hon := Real.sqrt_nonneg o
              have : Real.sqrt o * ((d : ℝ) * ((((d.factorial * d : ℕ) : ℝ))⁻¹ *
                  |∑ ℓ, -((P.toTree hd).occ (ext w ℓ)) * P.psiWalk hd z k (t + 1) (ext w ℓ)|)) ≤
                  Real.sqrt o * ((d : ℝ) * ((((d.factorial * d : ℕ) : ℝ))⁻¹ *
                  ∑ ℓ, |-((P.toTree hd).occ (ext w ℓ)) * P.psiWalk hd z k (t + 1) (ext w ℓ)|)) := by
                gcongr
              calc _ = Real.sqrt o * ((d : ℝ) * ((((d.factorial * d : ℕ) : ℝ))⁻¹ *
                  |∑ ℓ, -((P.toTree hd).occ (ext w ℓ)) * P.psiWalk hd z k (t + 1) (ext w ℓ)|)) := by
                    ring
                _ ≤ _ := this
                _ = _ := by
                  simp only [Finset.mul_sum]
                  exact Finset.sum_congr rfl fun ℓ _ => by ring
          _ ≤ _ := DeletionTree.am_avgL_mono key

end DirectedProblem

end CritFPTAS
