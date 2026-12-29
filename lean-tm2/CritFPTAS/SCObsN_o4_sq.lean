import CritFPTAS.SCObsDefsPlan
import CritFPTAS.SCGenAPI

/-!
# SC-OBS (obligation `scobs`): node `o4_sq` (node file)

Frozen statement: `CritFPTAS.SCObs.o4_sq : O4SqStmt` (`lean/CritFPTAS/SCObsSubNodes.lean:96`;
proposition `O4SqStmt`, `lean/CritFPTAS/SCObsDefsPlan.lean:331`); report
`formalization/reports/SCOBS-design.md` §11.3 (node table, hint) and §12.o4_sq.
May assume: `o4_pin`, `o4_slots`, `o4_core`, `o4_inj` (explicit hypotheses, verbatim
propositions `O4PinStmt`, `O4SlotsStmt`, `O4CoreStmt`, `O4InjStmt`).

**Source** (observations.md §2): "For the second bound instead expand from `i` and omit the last
angular factor, using comparability of the final occupancy to `p_z(t,h)` and telescoping square
roots … Stop at each possible predecessor of `z`, visited at most once, to obtain a bounded sum of
`p_*`-powers of the products through the predecessor, against nominal path weights. Hölder against
the nominal mass to `z` gives the square bound, since `2(1−1/p_*)=1+1/b`."

**Proof route (recorded choice).** We expand from `z` instead of `i` (the expansion the source uses
for the first bound) and omit the **first** angular factor; Hölder is then taken against the
nominal mass `G(z,i)` of the words hitting `i`, and `G(z,i) = G(i,z)` (`Walks.greenFn_symm`). This
needs no comparability of occupancies, no division by `p_z`, and covers the case `b_z = 0` (where
`inflObs = (1−p_z)·opDelta ≠ 0`) without a continuity argument. Steps, for `z ∈ T`, `i ≠ z`:
1. `u_i^z = (1−p_z) Δ_T(z,i)` (`o4_pin` (2) and `SCGen.opDelta_eq_paths`), and
   `Δ_T(z,i) = −Σ_k p^{T_k}(u_k) Δ_{T_k}(u_k,i)` over the `≤ d+1` children of the root
   (`SCGen.opDelta_rec`); each child `(T_k,u_k)` has `≤ d` slots and `z ∉ T_k`.
2. At a child, `|Δ| ≤ Σ_Γ ∏ p` and `o4_slots` turns this into a sum over the live words hitting
   `i`; `∏_{m≤n} p_m = d^{-n} W_γ √(p_0 p_n) ≤ d^{-n} W_γ` (telescoping square roots,
   `o4_sq_angular`), `W` the actual angular product `SCAng.pathW opW`.
3. The words hitting `i` form a prefix-free set (a descent never revisits a vertex,
   `o4_sq_hit_prefix`); weighted Hölder (`Real.inner_le_weight_mul_Lp_of_nonneg`) with exponent
   `p_* = 2b/(b−1) ≤ a`: the `p_*`-moment is `≤ Σ d^{-|σ|}(1+W^a) ≤ 1 + C_m` (Kraft,
   `SCAng.stopSum_le`, and `o4_core` (2)); the nominal mass of each child is
   `≤ Σ_{l ∈ pfrom u_k, l ∌ z, last l = i} wd l` (`o4_inj`), and prefixing `z` injects these paths
   into the simple paths `z → i` (`o4_sq_root_green`), total `≤ d·G(z,i)`.
4. Hence `|u_i^z| ≤ (d+1) d (1+C_m) G(z,i)^{1−1/p_*}`, and squaring, `2(1−1/p_*) = 1+1/b`.
   `b₀ = a/(a−2) + 1 > 2`. Cases `z ∉ T` (`u = 0`) and `i = z` (`u = 1 − p_z`, `G(z,z) ≥ 1`).

Main theorem `CritFPTAS.SCObs.N.o4_sq` (§11.2 convention); `N.o4_sq_proof` is the same theorem
under the name requested by the prover task.

Reuse (exact names): sngen `SCGen.opDelta_eq_paths`, `SCGen.opDelta_rec`, `SCGen.occf_self`,
`SCGen.Zf_delete`, `SCGen.one_le_Zf`, `SCGen.vacf_bounds`, `SCGen.mem_kids`,
`SCGen.kids_root_mem`, `SCGen.length_kids`, `SCGen.opState_inv`, `SCGen.isSlotOrder_canon`
(SCGenOrdPath), `SCGen.occf_eq_hcOcc` (SCGenAPI); root `SCAng.pathW_append_single`,
`SCAng.pathW_nonneg`, `SCAng.pathW_const`, `SCAng.stopSum_le`, `SCAng.PrefixFree` (SCAngTree);
`Walks.pfrom`, `Walks.pl`, `Walks.mem_pfrom`, `Walks.mem_pl`, `Walks.wd`, `Walks.ne_nil_of_head`,
`Walks.greenFn_eq_pl`, `Walks.greenFn_symm`, `Walks.greenFn_nonneg`, `Walks.one_le_greenFn_self`,
`Walks.sum_le_of_inj` (Walks*); `SCClock.Zw_pos` (SCClockHC); Mathlib
`Real.inner_le_weight_mul_Lp_of_nonneg` (weighted Hölder), `Real.rpow_mul_natCast`,
`Real.mul_rpow`, `Real.rpow_le_rpow`, `Real.rpow_le_rpow_of_exponent_le`, `Real.one_le_rpow`,
`Real.sqrt_mul`, `Real.sqrt_mul_self`, `Real.sqrt_le_one`, `List.ofFn_inj'`, `List.sum_toFinset`,
`List.inj_on_of_nodup_map`, `List.toFinset_card_le`, `List.toFinset_card_of_nodup`,
`List.reverseRecOn`, `List.take_append_of_le_length`, `Finset.abs_sum_le_sum_abs`,
`Finset.le_sup'`. Copied (not importable): the child-fact block of `N.o4_inj_child`
(`SCObsN_o4_inj.lean`) as `o4_sq_child`; the cons case of `SCGen.opState_len_le` as
`o4_sq_kid_len` (its root hypothesis fails at `(T, z)`); the occupancy bound inside
`N.lr_terminal` (`SCObsN_done.lean`) as `o4_sq_occ01`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCObs.N

open Finset SimpleGraph Walks SCGreen SCClock

section o4sq

variable {V : Type} [DecidableEq V] {d : ℕ}

/-! ### The ordered-deletion tree -/

/-- Helper: the node at a concatenated address. -/
theorem o4_sq_opState_append (ord : Finset V → V → List V) (γ δ : List (Fin d)) :
    ∀ p : Finset V × V, SCGen.opState ord p (γ ++ δ) =
      (SCGen.opState ord p γ).bind (fun q => SCGen.opState ord q δ) := by
  induction γ with
  | nil => intro p; simp [SCGen.opState]
  | cons k γ ih =>
    intro p
    simp only [List.cons_append, SCGen.opState]
    cases h : (SCGen.kids (p.1.erase p.2) (ord p.1 p.2))[(k : ℕ)]? with
    | none => simp
    | some p' => simp [ih p']

/-- Helper: the `kids` list has the slot list as its vertices. -/
theorem o4_sq_kids_snd (R : Finset V) (l : List V) : (SCGen.kids R l).map Prod.snd = l := by
  induction l generalizing R with
  | nil => rfl
  | cons u l ih => simp [SCGen.kids, ih]

variable {H : SimpleGraph V} [DecidableRel H.Adj] {ord : Finset V → V → List V}

/-- Helper (the child-fact block of `SCGen.opState_inv`, as in `N.o4_inj_child`): a child
`(R', v')` of `(R, v)` has `R' ⊆ R − v`, `v' ∈ R'` and `v ~ v'`. -/
theorem o4_sq_child (hord : SCGen.IsSlotOrder H ord) {q p : Finset V × V}
    (hp : p ∈ SCGen.kids (q.1.erase q.2) (ord q.1 q.2)) :
    p.1 ⊆ q.1.erase q.2 ∧ p.2 ∈ p.1 ∧ H.Adj q.2 p.2 := by
  obtain ⟨h1, h2⟩ := SCGen.mem_kids hp
  have hroot : p.2 ∈ p.1 := SCGen.kids_root_mem (fun x hx => by
      have := ((hord q.1 q.2).2 x).1 hx
      exact mem_erase.2 ⟨this.2.1, this.1⟩) (hord q.1 q.2).1 hp
  exact ⟨h1, hroot, (((hord q.1 q.2).2 p.2).1 h2).2.2⟩

/-- Helper: every child of a node has at most `d` slots (graphs of maximum degree `≤ d + 1`;
the argument of `SCGen.opState_len_le`). -/
theorem o4_sq_kid_len [Fintype V] (hord : SCGen.IsSlotOrder H ord)
    (hdeg : ∀ v, H.degree v ≤ d + 1) {r p : Finset V × V}
    (hmem : p ∈ SCGen.kids (r.1.erase r.2) (ord r.1 r.2)) : (ord p.1 p.2).length ≤ d := by
  obtain ⟨hsub, hpr⟩ := SCGen.mem_kids hmem
  have hadj : H.Adj r.2 p.2 := (((hord r.1 r.2).2 p.2).1 hpr).2.2
  have hrp : r.2 ∉ p.1 := fun h => (mem_erase.1 (hsub h)).1 rfl
  rw [← List.toFinset_card_of_nodup (hord p.1 p.2).1]
  have hs : (ord p.1 p.2).toFinset ⊆ (H.neighborFinset p.2).erase r.2 := by
    intro x hx
    rw [List.mem_toFinset, (hord p.1 p.2).2 x] at hx
    refine mem_erase.2 ⟨fun h => hrp (h ▸ hx.1), (H.mem_neighborFinset _ _).2 hx.2.2⟩
  have hc := card_le_card hs
  rw [card_erase_of_mem ((H.mem_neighborFinset _ _).2 hadj.symm),
    H.card_neighborFinset_eq_degree] at hc
  have := hdeg p.2
  omega

/-- Helper: the slot list of a node has at most `deg v` entries. -/
theorem o4_sq_ord_len [Fintype V] (hord : SCGen.IsSlotOrder H ord) (T : Finset V) (z : V) :
    (ord T z).length ≤ H.degree z := by
  rw [← List.toFinset_card_of_nodup (hord T z).1, ← H.card_neighborFinset_eq_degree]
  apply card_le_card
  intro x hx
  rw [List.mem_toFinset, (hord T z).2 x] at hx
  exact (H.mem_neighborFinset _ _).2 hx.2.2

/-- Helper: a node strictly below a node `q` (address `k :: δ` from `q`) has its vertex in its
set, and its set inside `q.1 − q.2`. -/
theorem o4_sq_below (hord : SCGen.IsSlotOrder H ord) (q : Finset V × V) (k : Fin d)
    (δ : List (Fin d)) (q' : Finset V × V) (h : SCGen.opState ord q (k :: δ) = some q') :
    q'.2 ∈ q'.1 ∧ q'.1 ⊆ q.1.erase q.2 := by
  simp only [SCGen.opState] at h
  cases hk : (SCGen.kids (q.1.erase q.2) (ord q.1 q.2))[(k : ℕ)]? with
  | none => rw [hk] at h; simp at h
  | some p' =>
    rw [hk] at h
    obtain ⟨hsub, hroot, -⟩ := o4_sq_child hord (List.mem_of_getElem? hk)
    obtain ⟨h1, h2⟩ := SCGen.opState_inv hord δ p' q' hroot h
    exact ⟨h1, h2.trans hsub⟩

/-- Helper: the live words hitting a fixed vertex `j` are prefix-free (a descent never revisits a
vertex: the node sets strictly decrease). -/
theorem o4_sq_hit_prefix (hord : SCGen.IsSlotOrder H ord) {R : Finset V} {u : V}
    {j : V} {σ σ' : List (Fin d)} (h : opHit ord R u σ j) (h' : opHit ord R u σ' j)
    (hp : σ <+: σ') : σ = σ' := by
  obtain ⟨δ, rfl⟩ := hp
  cases δ with
  | nil => simp
  | cons k δ =>
    exfalso
    obtain ⟨q, hq, hqj⟩ := h
    obtain ⟨q', hq', hq'j⟩ := h'
    rw [o4_sq_opState_append, hq, Option.bind_some] at hq'
    obtain ⟨hq'm, hsub⟩ := o4_sq_below hord q k δ q' hq'
    have h1 := hsub hq'm
    rw [hq'j, ← hqj] at h1
    simp at h1

/-- Helper: the vertex sequence of a live word ends at the node vertex. -/
theorem o4_sq_opPath_last (ord : Finset V → V → List V) (R : Finset V) (u : V)
    (γ : List (Fin d)) (q : Finset V × V) (hq : SCGen.opState ord (R, u) γ = some q) :
    (opPath ord R u γ).getLast? = some q.2 := by
  unfold opPath
  rw [List.range_succ, List.map_append, List.map_singleton, List.getLast?_append,
    List.take_of_length_le (le_refl _), hq]
  simp

/-- Helper: the vertex sequence of any word from `(R, u)`, `u ∈ R`, stays inside `R`. -/
theorem o4_sq_opPath_mem (hord : SCGen.IsSlotOrder H ord) {R : Finset V} {u : V} (hu : u ∈ R)
    (γ : List (Fin d)) : ∀ x ∈ opPath ord R u γ, x ∈ R := by
  intro x hx
  unfold opPath at hx
  rw [List.mem_map] at hx
  obtain ⟨m, -, rfl⟩ := hx
  cases h : SCGen.opState ord (R, u) (γ.take m) with
  | none => simpa using hu
  | some q =>
    obtain ⟨h1, h2⟩ := SCGen.opState_inv hord _ (R, u) q hu h
    simpa using h2 h1

/-! ### Occupancies -/

/-- Helper: occupancies at activities `b ≥ 0` lie in `[0, 1]` (the argument of
`SCObsN_done.lr_terminal`). -/
theorem o4_sq_occ01 {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (T : Finset V) (i : V) :
    0 ≤ hcOcc H b T i ∧ hcOcc H b T i ≤ 1 := by
  unfold hcOcc hcE
  have hZ := Zw_pos (G := H) hb T
  have hn0 : 0 ≤ ∑ J ∈ indepSets H T, (∏ v ∈ J, b v) * SCClock.occ i J :=
    sum_nonneg fun J _ => mul_nonneg (prod_nonneg fun v _ => hb v)
      (by unfold SCClock.occ; split_ifs <;> norm_num)
  have hn1 : ∑ J ∈ indepSets H T, (∏ v ∈ J, b v) * SCClock.occ i J ≤ Zw H b T := by
    unfold Zw
    refine sum_le_sum fun J _ => ?_
    have h0 := prod_nonneg (s := J) fun v _ => hb v
    unfold SCClock.occ; split_ifs <;> nlinarith
  exact ⟨div_nonneg hn0 hZ.le, (div_le_one hZ).mpr hn1⟩

/-- Helper: the node occupancies `opOcc` lie in `[0, 1]`. -/
theorem o4_sq_opOcc01 [Fintype V] {b : V → ℝ} (hb : ∀ v, 0 ≤ b v)
    (ord : Finset V → V → List V) (R : Finset V) (u : V) (γ : List (Fin d)) :
    0 ≤ opOcc H b ord R u γ ∧ opOcc H b ord R u γ ≤ 1 := by
  have hbl : ∀ v, b v ≤ ∑ w, b w := fun v => single_le_sum (fun w _ => hb w) (mem_univ v)
  have hM : 0 ≤ ∑ w, b w := sum_nonneg fun w _ => hb w
  unfold opOcc SCGen.opZ
  split
  · rename_i p _
    have hv := SCGen.vacf_bounds (G := H) hb hbl p.1 p.2
    have hpos : 0 < 1 / (1 + ∑ w, b w) := by positivity
    constructor <;> linarith [hv.1, hv.2]
  · simp

/-- Helper: the root occupancy of the tree from `(R, u)` is `p^R(u)`. -/
theorem o4_sq_opOcc_nil {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (ord : Finset V → V → List V)
    {R : Finset V} {u : V} (hu : u ∈ R) :
    opOcc H b ord R u ([] : List (Fin d)) = SCGen.occf H b R u := by
  have hZ : SCGen.Zf H b R ≠ 0 := (lt_of_lt_of_le one_pos (SCGen.one_le_Zf (G := H) hb R)).ne'
  simp only [opOcc, SCGen.opZ, SCGen.opState]
  rw [SCGen.occf_self b hu]
  unfold SCGen.vacf
  rw [eq_div_iff hZ, sub_mul, div_mul_cancel₀ _ hZ, one_mul, SCGen.Zf_delete b hu]
  ring

/-- Helper: `|∏ (−p_h)| = ∏ p_h` at activities `b ≥ 0`. -/
theorem o4_sq_abs_opathW {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (Γ : List (Finset V × V)) :
    |SCGen.opathW H b Γ| = (Γ.map (fun p => hcOcc H b p.1 p.2)).prod := by
  unfold SCGen.opathW
  induction Γ with
  | nil => simp
  | cons p Γ ih =>
    rw [List.map_cons, List.prod_cons, abs_mul, abs_neg, ih, SCGen.occf_eq_hcOcc,
      abs_of_nonneg (o4_sq_occ01 hb p.1 p.2).1, List.map_cons, List.prod_cons]

/-- Helper: triangle inequality for list sums. -/
theorem o4_sq_abs_list_sum {α : Type*} (L : List α) (f : α → ℝ) :
    |(L.map f).sum| ≤ (L.map (fun x => |f x|)).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (abs_add_le _ _).trans (add_le_add le_rfl ih)

/-! ### Telescoping square roots ("omit the first angular factor") -/

omit [DecidableEq V] in
/-- Helper: for node values `P ∈ [0, ∞)` and the angular factors `W_γ(k) = d √(P_γ P_{γk})`,
`P_∅ ∏_{m<n} P_{σ|m+1} = d^{-n} W_σ √(P_∅ P_σ)`. -/
theorem o4_sq_angular_eq (hd : 0 < d) (P : List (Fin d) → ℝ) (hP0 : ∀ γ, 0 ≤ P γ)
    (W : List (Fin d) → Fin d → ℝ) (hW : ∀ γ k, W γ k = d * Real.sqrt (P γ * P (γ ++ [k])))
    (σ : List (Fin d)) :
    P [] * ∏ m ∈ range σ.length, P (σ.take (m + 1)) =
      ((d : ℝ)⁻¹) ^ σ.length * SCAng.pathW W σ * Real.sqrt (P [] * P σ) := by
  induction σ using List.reverseRecOn with
  | nil => simp [Real.sqrt_mul_self (hP0 [])]
  | append_singleton γ k ih =>
    have hd' : (d : ℝ) ≠ 0 := by positivity
    have e1 : ∏ m ∈ range γ.length, P ((γ ++ [k]).take (m + 1)) =
        ∏ m ∈ range γ.length, P (γ.take (m + 1)) :=
      prod_congr rfl fun m hm => by
        rw [List.take_append_of_le_length (by rw [mem_range] at hm; omega)]
    have e2 : (γ ++ [k]).take (γ.length + 1) = γ ++ [k] := List.take_of_length_le (by simp)
    have s1 : Real.sqrt (P γ * P (γ ++ [k])) * Real.sqrt (P [] * P (γ ++ [k])) =
        Real.sqrt (P [] * P γ) * P (γ ++ [k]) := by
      rw [← Real.sqrt_mul (mul_nonneg (hP0 _) (hP0 _)),
        show P γ * P (γ ++ [k]) * (P [] * P (γ ++ [k])) =
          (P [] * P γ) * (P (γ ++ [k]) * P (γ ++ [k])) by ring,
        Real.sqrt_mul (mul_nonneg (hP0 _) (hP0 _)), Real.sqrt_mul_self (hP0 _)]
    rw [List.length_append, List.length_singleton, prod_range_succ, e1, e2, ← mul_assoc, ih,
      SCAng.pathW_append_single, hW]
    calc ((d : ℝ)⁻¹) ^ γ.length * SCAng.pathW W γ * Real.sqrt (P [] * P γ) * P (γ ++ [k])
        = ((d : ℝ)⁻¹) ^ γ.length * SCAng.pathW W γ *
            (Real.sqrt (P γ * P (γ ++ [k])) * Real.sqrt (P [] * P (γ ++ [k]))) *
            ((d : ℝ)⁻¹ * d) := by
          rw [s1, inv_mul_cancel₀ hd']; ring
      _ = _ := by rw [pow_succ]; ring

omit [DecidableEq V] in
/-- Helper: the inequality form, for node values in `[0, 1]`. -/
theorem o4_sq_angular (hd : 0 < d) (P : List (Fin d) → ℝ) (hP0 : ∀ γ, 0 ≤ P γ)
    (hP1 : ∀ γ, P γ ≤ 1)
    (W : List (Fin d) → Fin d → ℝ) (hW : ∀ γ k, W γ k = d * Real.sqrt (P γ * P (γ ++ [k])))
    (σ : List (Fin d)) :
    P [] * ∏ m ∈ range σ.length, P (σ.take (m + 1)) ≤
      ((d : ℝ)⁻¹) ^ σ.length * SCAng.pathW W σ := by
  rw [o4_sq_angular_eq hd P hP0 W hW σ]
  have hW0 : ∀ γ k, 0 ≤ W γ k := fun γ k => by rw [hW]; positivity
  have h0 : 0 ≤ ((d : ℝ)⁻¹) ^ σ.length * SCAng.pathW W σ :=
    mul_nonneg (by positivity) (SCAng.pathW_nonneg hW0 σ)
  have h1 : Real.sqrt (P [] * P σ) ≤ 1 :=
    Real.sqrt_le_one.2 (by nlinarith [hP0 [], hP0 σ, hP1 [], hP1 σ])
  calc ((d : ℝ)⁻¹) ^ σ.length * SCAng.pathW W σ * Real.sqrt (P [] * P σ)
      ≤ ((d : ℝ)⁻¹) ^ σ.length * SCAng.pathW W σ * 1 := mul_le_mul_of_nonneg_left h1 h0
    _ = _ := mul_one _

/-! ### Words, Kraft and Hölder -/

open Classical in
/-- The finite set of words of length `< N` satisfying `P` (as lists). -/
def o4_sq_words (N : ℕ) (P : List (Fin d) → Prop) : Finset (List (Fin d)) :=
  (((range N).sigma (fun n => (univ : Finset (Fin n → Fin d)))).filter
    (fun x => P (List.ofFn x.2))).image (fun x => List.ofFn x.2)

open Classical in
omit [DecidableEq V] in
/-- Helper: sums over `(n, f)` with a word predicate are sums over `o4_sq_words`. -/
theorem o4_sq_sum_words (N : ℕ) (P : List (Fin d) → Prop) (g : List (Fin d) → ℝ) :
    ∑ n ∈ range N, ∑ f : Fin n → Fin d, (if P (List.ofFn f) then g (List.ofFn f) else 0) =
      ∑ σ ∈ o4_sq_words N P, g σ := by
  unfold o4_sq_words
  rw [sum_image, sum_filter, sum_sigma]
  intro x _ y _ hxy
  exact List.ofFn_inj'.1 hxy

open Classical in
omit [DecidableEq V] in
theorem o4_sq_mem_words {N : ℕ} {P : List (Fin d) → Prop} {σ : List (Fin d)}
    (h : σ ∈ o4_sq_words N P) : P σ := by
  unfold o4_sq_words at h
  simp only [mem_image, mem_filter] at h
  obtain ⟨x, ⟨-, hP⟩, rfl⟩ := h
  exact hP

omit [DecidableEq V] in
/-- Helper (Kraft): a prefix-free set of words has nominal mass `≤ 1` (`SCAng.stopSum_le` with
the uniform rows `d⁻¹`). -/
theorem o4_sq_kraft (hd : 0 < d) (S : Finset (List (Fin d))) (hS : SCAng.PrefixFree S) :
    ∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length ≤ 1 := by
  have hrow : ∑ _i : Fin d, ((d : ℝ)⁻¹) ≤ 1 := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ (by positivity)]
  have h := SCAng.stopSum_le (fun _ _ => ((d : ℝ)⁻¹)) (fun _ _ => by positivity) le_rfl hrow
    (fun _ _ => hrow) S hS
  simpa [SCAng.pathW_const] using h

omit [DecidableEq V] in
/-- Helper: `x^p ≤ 1 + x^a` for `x ≥ 0`, `0 ≤ p ≤ a`. -/
theorem o4_sq_rpow_le {x p a : ℝ} (hx : 0 ≤ x) (hp : 0 ≤ p) (hpa : p ≤ a) :
    x ^ p ≤ 1 + x ^ a := by
  rcases le_total x 1 with h | h
  · have h1 := Real.rpow_le_one hx h hp
    have h2 := Real.rpow_nonneg hx a
    linarith
  · have h1 := Real.rpow_le_rpow_of_exponent_le h hpa
    linarith

omit [DecidableEq V] in
/-- Helper (Hölder against the nominal mass): on a prefix-free set with `a`-moment `≤ C_m`,
`Σ d^{-|σ|} W_σ ≤ (Σ d^{-|σ|})^{1−1/p} (1 + C_m)` for `1 ≤ p ≤ a`. -/
theorem o4_sq_holder (hd : 0 < d) {S : Finset (List (Fin d))} (hS : SCAng.PrefixFree S)
    (W : List (Fin d) → Fin d → ℝ) (hW : ∀ γ k, 0 ≤ W γ k) {a p Cm : ℝ} (hCm : 0 ≤ Cm)
    (hp : 1 ≤ p) (hpa : p ≤ a)
    (hcore : ∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length * SCAng.pathW W σ ^ a ≤ Cm) :
    ∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length * SCAng.pathW W σ ≤
      (∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length) ^ (1 - p⁻¹) * (1 + Cm) := by
  have hh := Real.inner_le_weight_mul_Lp_of_nonneg S hp (fun σ => ((d : ℝ)⁻¹) ^ σ.length)
    (fun σ => SCAng.pathW W σ) (fun σ => by positivity) (fun σ => SCAng.pathW_nonneg hW σ)
  refine hh.trans (mul_le_mul_of_nonneg_left ?_
    (Real.rpow_nonneg (sum_nonneg fun σ _ => by positivity) _))
  have h1 : ∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length * SCAng.pathW W σ ^ p ≤ 1 + Cm := by
    calc ∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length * SCAng.pathW W σ ^ p
        ≤ ∑ σ ∈ S, (((d : ℝ)⁻¹) ^ σ.length +
            ((d : ℝ)⁻¹) ^ σ.length * SCAng.pathW W σ ^ a) := by
          refine sum_le_sum fun σ _ => ?_
          have h2 := o4_sq_rpow_le (SCAng.pathW_nonneg hW σ) (by linarith) hpa
          have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ ((d : ℝ)⁻¹) ^ σ.length)
          rw [mul_add, mul_one] at h3
          exact h3
      _ = ∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length +
            ∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length * SCAng.pathW W σ ^ a := sum_add_distrib
      _ ≤ 1 + Cm := add_le_add (o4_sq_kraft hd S hS) hcore
  have h0 : 0 ≤ ∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length * SCAng.pathW W σ ^ p :=
    sum_nonneg fun σ _ => mul_nonneg (by positivity)
      (Real.rpow_nonneg (SCAng.pathW_nonneg hW σ) _)
  have hC : (1 : ℝ) ≤ 1 + Cm := by linarith
  calc (∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length * SCAng.pathW W σ ^ p) ^ p⁻¹
      ≤ (1 + Cm) ^ p⁻¹ := Real.rpow_le_rpow h0 h1 (inv_nonneg.2 (by linarith))
    _ ≤ (1 + Cm) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hC (inv_le_one_of_one_le₀ hp)
    _ = 1 + Cm := Real.rpow_one _

/-! ### The nominal mass at the root: prefixing `z` injects into simple paths `z → i` -/

open Classical in
/-- Helper: the simple paths from the children `u_k` of `z` that avoid `z` and end at `i`, each
prefixed by `z`, are distinct simple paths `z → i` of weight `d⁻¹·wd`; so their total weight is
at most `d·G(z,i)`. -/
theorem o4_sq_root_green [Fintype V] (hd : 0 < d) (z i : V) (K : Finset (Finset V × V))
    (hadj : ∀ p ∈ K, H.Adj z p.2) (hinj : ∀ p ∈ K, ∀ p' ∈ K, p.2 = p'.2 → p = p') :
    ∑ p ∈ K, ∑ l ∈ pfrom H p.2, wd d l * (if l.getLast? = some i ∧ z ∉ l then 1 else 0) ≤
      d * greenFn H d z i := by
  have e : ∑ p ∈ K, ∑ l ∈ pfrom H p.2,
      wd d l * (if l.getLast? = some i ∧ z ∉ l then (1 : ℝ) else 0) =
      ∑ x ∈ K.sigma (fun p => (pfrom H p.2).filter (fun l => l.getLast? = some i ∧ z ∉ l)),
        wd d x.2 := by
    rw [sum_sigma]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_filter]
    refine sum_congr rfl fun l _ => ?_
    split_ifs <;> simp
  have hd' : (d : ℝ) ≠ 0 := by positivity
  rw [e, greenFn_eq_pl, mul_sum]
  refine Walks.sum_le_of_inj (fun x => z :: x.2) (fun y _ => by unfold wd; positivity) ?_ ?_ ?_
  · intro x hx
    rw [mem_sigma, mem_filter, mem_pfrom] at hx
    obtain ⟨hp, ⟨hhead, hnd, hch⟩, hlast, hz⟩ := hx
    obtain ⟨v, l, hl⟩ : ∃ v l, x.2 = v :: l := by
      cases h : x.2 with
      | nil => rw [h] at hhead; simp at hhead
      | cons v l => exact ⟨v, l, rfl⟩
    rw [hl] at hhead hnd hch hlast hz
    simp only [List.head?_cons, Option.some.injEq] at hhead
    show z :: x.2 ∈ pl H z i
    rw [hl, mem_pl]
    refine ⟨rfl, by rw [List.getLast?_cons_cons]; exact hlast, List.nodup_cons.2 ⟨hz, hnd⟩,
      List.isChain_cons_cons.2 ⟨by rw [hhead]; exact hadj x.1 hp, hch⟩⟩
  · intro x hx y hy hxy
    simp only [List.cons.injEq, true_and] at hxy
    rw [mem_sigma, mem_filter, mem_pfrom] at hx hy
    have h1 : x.1.2 = y.1.2 := by
      have a1 := hx.2.1.1
      have a2 := hy.2.1.1
      rw [hxy] at a1
      rw [a1] at a2
      exact Option.some.inj a2
    exact Sigma.ext (hinj x.1 hx.1 y.1 hy.1 h1) (heq_of_eq hxy)
  · intro x hx
    rw [mem_sigma, mem_filter, mem_pfrom] at hx
    have hne : x.2 ≠ [] := ne_nil_of_head hx.2.1.1
    show wd d x.2 ≤ d * wd d (z :: x.2)
    unfold wd
    obtain ⟨n, hn⟩ : ∃ n, x.2.length = n + 1 :=
      ⟨x.2.length - 1, by have := List.length_pos_of_ne_nil hne; omega⟩
    rw [List.length_cons, hn]
    simp only [Nat.add_sub_cancel]
    rw [pow_succ, mul_comm (((d : ℝ)⁻¹) ^ n), ← mul_assoc, mul_inv_cancel₀ hd', one_mul]

/-! ### One child of the root -/

open Classical in
/-- Step 2 at a child `(R, u)` with `≤ d` slots: `p^R(u)|Δ_R(u,j)| ≤ Σ_{σ hits j} d^{-|σ|} W_σ`
(`o4_slots`, telescoping square roots). -/
theorem o4_sq_kid_slots [Fintype V] (H_o4_slots : O4SlotsStmt) (hd : 0 < d)
    (hdeg : ∀ v, H.degree v ≤ d + 1) {b : V → ℝ} (hb : ∀ v, 0 ≤ b v)
    (hord : SCGen.IsSlotOrder H ord) {R : Finset V} {u : V} (hu : u ∈ R)
    (hlen : (ord R u).length ≤ d) (j : V) :
    SCGen.occf H b R u * |SCGen.opDelta H b R u j| ≤
      ∑ σ ∈ o4_sq_words (d := d) (R.card + 1) (fun σ => opHit ord R u σ j),
        ((d : ℝ)⁻¹) ^ σ.length * SCAng.pathW (opW H b ord R u) σ := by
  have hZ : ∀ R' ⊆ R, SCGen.Zf H b R' ≠ 0 := fun R' _ =>
    (lt_of_lt_of_le one_pos (SCGen.one_le_Zf (G := H) hb R')).ne'
  have habs : |SCGen.opDelta H b R u j| ≤
      ((SCGen.opaths ord R u j).map
        (fun Γ => (Γ.map (fun p => hcOcc H b p.1 p.2)).prod)).sum := by
    rw [SCGen.opDelta_eq_paths b hord hu j hZ]
    refine (o4_sq_abs_list_sum _ _).trans (le_of_eq ?_)
    congr 1
    exact List.map_congr_left fun Γ _ => o4_sq_abs_opathW hb Γ
  rw [H_o4_slots H hdeg b hb ord hord R u hu hlen j] at habs
  have hocc0 : 0 ≤ SCGen.occf H b R u := by
    rw [SCGen.occf_eq_hcOcc]; exact (o4_sq_occ01 (H := H) hb R u).1
  refine (mul_le_mul_of_nonneg_left habs hocc0).trans ?_
  rw [← o4_sq_sum_words (d := d) (R.card + 1) (fun σ => opHit ord R u σ j)
    (fun σ => ((d : ℝ)⁻¹) ^ σ.length * SCAng.pathW (opW H b ord R u) σ), mul_sum]
  refine sum_le_sum fun n _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun f _ => ?_
  split_ifs with hh
  · have := o4_sq_angular hd (opOcc H b ord R u) (fun γ => (o4_sq_opOcc01 hb ord R u γ).1)
      (fun γ => (o4_sq_opOcc01 hb ord R u γ).2) (opW H b ord R u) (fun γ k => rfl)
      (List.ofFn f)
    rw [o4_sq_opOcc_nil hb ord hu, List.length_ofFn] at this
    rw [List.length_ofFn]
    exact this
  · simp

open Classical in
/-- Step 3 (nominal mass) at a child `(R, u)` with `z ∉ R`: the words hitting `j` have nominal
mass at most the weight of the simple paths from `u` that avoid `z` and end at `j` (`o4_inj`). -/
theorem o4_sq_kid_mass [Fintype V] (H_o4_inj : O4InjStmt) (hord : SCGen.IsSlotOrder H ord)
    {R : Finset V} {u z : V} (hu : u ∈ R) (hz : z ∉ R) (j : V) :
    ∑ σ ∈ o4_sq_words (d := d) (R.card + 1) (fun σ => opHit ord R u σ j), ((d : ℝ)⁻¹) ^ σ.length ≤
      ∑ l ∈ pfrom H u, wd d l * (if l.getLast? = some j ∧ z ∉ l then 1 else 0) := by
  rw [← o4_sq_sum_words (d := d) (R.card + 1) (fun σ => opHit ord R u σ j)
    (fun σ => ((d : ℝ)⁻¹) ^ σ.length)]
  refine le_trans ?_ (H_o4_inj H d ord hord R u
    (fun l => if l.getLast? = some j ∧ z ∉ l then 1 else 0)
    (fun l => by split_ifs <;> norm_num) (R.card + 1))
  refine sum_le_sum fun n _ => sum_le_sum fun f _ => ?_
  by_cases hh : opHit ord R u (List.ofFn f) j
  · obtain ⟨q, hq, hqj⟩ := hh
    have hs : (SCGen.opState ord (R, u) (List.ofFn f)).isSome := by rw [hq]; rfl
    have hlast := o4_sq_opPath_last ord R u (List.ofFn f) q hq
    have hzn : z ∉ opPath ord R u (List.ofFn f) := fun hm =>
      hz (o4_sq_opPath_mem hord hu _ z hm)
    rw [if_pos ⟨q, hq, hqj⟩, if_pos hs, if_pos ⟨by rw [hlast, hqj], hzn⟩, List.length_ofFn,
      mul_one]
  · rw [if_neg hh]
    split_ifs <;> positivity

open Classical in
/-- Steps 2–3 at a child: `|p^R(u) Δ_R(u,j)| ≤ M^{1−1/p}(1 + C_m)` when the nominal mass of the
words hitting `j` is `≤ M` and the stopped `a`-moments are `≤ C_m` (`o4_core` (2)). -/
theorem o4_sq_kid_term [Fintype V] (H_o4_slots : O4SlotsStmt) (hd : 0 < d)
    (hdeg : ∀ v, H.degree v ≤ d + 1) {b : V → ℝ} (hb : ∀ v, 0 ≤ b v)
    (hord : SCGen.IsSlotOrder H ord) {a ps Cm : ℝ} (hCm : 0 ≤ Cm) (hps : 1 ≤ ps)
    (hpsa : ps ≤ a) {R : Finset V} {u : V} (hu : u ∈ R) (hlen : (ord R u).length ≤ d) (j : V)
    (hcore : ∀ S : Finset (List (Fin d)), SCAng.PrefixFree S →
        ∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length * SCAng.pathW (opW H b ord R u) σ ^ a ≤ Cm)
    {M : ℝ} (hM : ∑ σ ∈ o4_sq_words (d := d) (R.card + 1) (fun σ => opHit ord R u σ j),
        ((d : ℝ)⁻¹) ^ σ.length ≤ M) :
    |SCGen.occf H b R u * SCGen.opDelta H b R u j| ≤ M ^ (1 - ps⁻¹) * (1 + Cm) := by
  have hocc0 : 0 ≤ SCGen.occf H b R u := by
    rw [SCGen.occf_eq_hcOcc]; exact (o4_sq_occ01 (H := H) hb R u).1
  rw [abs_mul, abs_of_nonneg hocc0]
  have hPF : SCAng.PrefixFree (o4_sq_words (d := d) (R.card + 1) (fun σ => opHit ord R u σ j)) :=
    fun σ hσ σ' hσ' hpre =>
      o4_sq_hit_prefix hord (o4_sq_mem_words hσ) (o4_sq_mem_words hσ') hpre
  have hW0 : ∀ γ k, 0 ≤ opW H b ord R u γ k := fun γ k => by unfold opW; positivity
  have hr0 : 0 ≤ 1 - ps⁻¹ := by have := inv_le_one_of_one_le₀ hps; linarith
  refine (o4_sq_kid_slots H_o4_slots hd hdeg hb hord hu hlen j).trans
    ((o4_sq_holder hd hPF _ hW0 hCm hps hpsa (hcore _ hPF)).trans ?_)
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (sum_nonneg fun σ _ => by positivity) hM hr0) (by linarith)

/-! ### The influence bound -/

open Classical in
/-- **Main bound**: `|u_i^z| ≤ (d+1) d (1 + C_m) G(z,i)^{1−1/p}` for every `T, z, i`, given the
stopped `a`-moment bound of `o4_core` (2) at every node with `≤ d` slots, `1 ≤ p ≤ a`. -/
theorem o4_sq_main [Fintype V] (H_o4_pin : O4PinStmt) (H_o4_slots : O4SlotsStmt)
    (H_o4_inj : O4InjStmt) (hd : 0 < d) (hdeg : ∀ v, H.degree v ≤ d + 1) {b : V → ℝ}
    (hb : ∀ v, 0 ≤ b v) (hord : SCGen.IsSlotOrder H ord) {a ps Cm : ℝ} (hCm : 0 ≤ Cm)
    (hps : 1 ≤ ps) (hpsa : ps ≤ a)
    (hcore : ∀ (R : Finset V) (u : V), u ∈ R → (ord R u).length ≤ d →
      ∀ S : Finset (List (Fin d)), SCAng.PrefixFree S →
        ∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length * SCAng.pathW (opW H b ord R u) σ ^ a ≤ Cm)
    (T : Finset V) (z i : V) :
    |inflObs H b T z i| ≤ ((d : ℝ) + 1) * d * (1 + Cm) * greenFn H d z i ^ (1 - ps⁻¹) := by
  have hr0 : 0 ≤ 1 - ps⁻¹ := by have := inv_le_one_of_one_le₀ hps; linarith
  have hr1 : 1 - ps⁻¹ ≤ 1 := by have := inv_nonneg.2 (zero_le_one.trans hps); linarith
  have hG0 : 0 ≤ greenFn H d z i := greenFn_nonneg H d z i
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hK0 : 0 ≤ ((d : ℝ) + 1) * d * (1 + Cm) :=
    mul_nonneg (mul_nonneg (by positivity) (by positivity)) (by linarith)
  by_cases hzT : z ∈ T
  swap
  · have e : inflObs H b T z i = 0 := by unfold inflObs; rw [if_neg hzT]
    rw [e, abs_zero]
    exact mul_nonneg hK0 (Real.rpow_nonneg hG0 _)
  have h01 := o4_sq_occ01 (H := H) hb T z
  by_cases hiz : i = z
  · have e : inflObs H b T z i = 1 - hcOcc H b T z := by
      unfold inflObs; rw [if_pos hzT, if_pos hiz, hiz]
    rw [e, hiz, abs_of_nonneg (by linarith)]
    have hGr : 1 ≤ greenFn H d z z ^ (1 - ps⁻¹) := Real.one_le_rpow (one_le_greenFn_self H d z) hr0
    have hdd : (1 : ℝ) ≤ ((d : ℝ) + 1) * d := by nlinarith
    have hK1 : 1 ≤ ((d : ℝ) + 1) * d * (1 + Cm) := by nlinarith
    calc 1 - hcOcc H b T z ≤ ((d : ℝ) + 1) * d * (1 + Cm) * 1 := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hGr hK0
  have hZ : ∀ R ⊆ T, SCGen.Zf H b R ≠ 0 := fun R _ =>
    (lt_of_lt_of_le one_pos (SCGen.one_le_Zf (G := H) hb R)).ne'
  have hsnd : ((SCGen.kids (T.erase z) (ord T z)).map Prod.snd).Nodup := by
    rw [o4_sq_kids_snd]; exact (hord T z).1
  have hLnd : (SCGen.kids (T.erase z) (ord T z)).Nodup := List.Nodup.of_map Prod.snd hsnd
  have e1 : inflObs H b T z i = (1 - hcOcc H b T z) *
      -(∑ p ∈ (SCGen.kids (T.erase z) (ord T z)).toFinset,
          SCGen.occf H b p.1 p.2 * SCGen.opDelta H b p.1 p.2 i) := by
    rw [(H_o4_pin H b hb T z i).2 ord hord hzT, ← SCGen.opDelta_eq_paths b hord hzT i hZ,
      SCGen.opDelta_rec b hord hzT (Ne.symm hiz) hZ, ← List.sum_toFinset _ hLnd]
  have hkid : ∀ p ∈ (SCGen.kids (T.erase z) (ord T z)).toFinset,
      p.1 ⊆ T.erase z ∧ p.2 ∈ p.1 ∧ H.Adj z p.2 ∧ (ord p.1 p.2).length ≤ d := by
    intro p hp
    rw [List.mem_toFinset] at hp
    obtain ⟨h1, h2, h3⟩ := o4_sq_child hord (q := (T, z)) hp
    exact ⟨h1, h2, h3, o4_sq_kid_len hord hdeg (r := (T, z)) hp⟩
  have hBtot : ∑ p ∈ (SCGen.kids (T.erase z) (ord T z)).toFinset,
      ∑ σ ∈ o4_sq_words (d := d) (p.1.card + 1) (fun σ => opHit ord p.1 p.2 σ i),
        ((d : ℝ)⁻¹) ^ σ.length ≤ d * greenFn H d z i := by
    refine le_trans (sum_le_sum fun p hp => ?_)
      (o4_sq_root_green hd z i _ (fun p hp => (hkid p hp).2.2.1) ?_)
    · obtain ⟨h1, h2, -, -⟩ := hkid p hp
      exact o4_sq_kid_mass H_o4_inj hord h2 (fun hzp => by simpa using h1 hzp) i
    · intro p hp p' hp' h
      exact List.inj_on_of_nodup_map hsnd (List.mem_toFinset.1 hp) (List.mem_toFinset.1 hp') h
  have hterm : ∀ p ∈ (SCGen.kids (T.erase z) (ord T z)).toFinset,
      |SCGen.occf H b p.1 p.2 * SCGen.opDelta H b p.1 p.2 i| ≤
        d * (1 + Cm) * greenFn H d z i ^ (1 - ps⁻¹) := by
    intro p hp
    obtain ⟨-, h2, -, h4⟩ := hkid p hp
    have hBp := (single_le_sum (f := fun p : Finset V × V =>
      ∑ σ ∈ o4_sq_words (d := d) (p.1.card + 1) (fun σ => opHit ord p.1 p.2 σ i),
        ((d : ℝ)⁻¹) ^ σ.length) (fun p' _ => sum_nonneg fun σ _ => by positivity) hp).trans hBtot
    have hdr : (d : ℝ) ^ (1 - ps⁻¹) ≤ d := by
      calc (d : ℝ) ^ (1 - ps⁻¹) ≤ (d : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hd1 hr1
        _ = d := Real.rpow_one _
    calc |SCGen.occf H b p.1 p.2 * SCGen.opDelta H b p.1 p.2 i|
        ≤ (d * greenFn H d z i) ^ (1 - ps⁻¹) * (1 + Cm) :=
          o4_sq_kid_term H_o4_slots hd hdeg hb hord hCm hps hpsa h2 h4 i (hcore p.1 p.2 h2 h4) hBp
      _ = (d : ℝ) ^ (1 - ps⁻¹) * greenFn H d z i ^ (1 - ps⁻¹) * (1 + Cm) := by
          rw [Real.mul_rpow (by positivity) hG0]
      _ ≤ d * greenFn H d z i ^ (1 - ps⁻¹) * (1 + Cm) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdr (Real.rpow_nonneg hG0 _))
            (by linarith)
      _ = _ := by ring
  have hcard : ((SCGen.kids (T.erase z) (ord T z)).toFinset.card : ℝ) ≤ d + 1 := by
    have h1 := List.toFinset_card_le (SCGen.kids (T.erase z) (ord T z))
    rw [SCGen.length_kids] at h1
    have h2 := o4_sq_ord_len hord T z
    have h3 := hdeg z
    exact_mod_cast (h1.trans (h2.trans h3))
  have hT0 : 0 ≤ (d : ℝ) * (1 + Cm) * greenFn H d z i ^ (1 - ps⁻¹) :=
    mul_nonneg (mul_nonneg (by positivity) (by linarith)) (Real.rpow_nonneg hG0 _)
  calc |inflObs H b T z i| = |1 - hcOcc H b T z| *
        |∑ p ∈ (SCGen.kids (T.erase z) (ord T z)).toFinset,
          SCGen.occf H b p.1 p.2 * SCGen.opDelta H b p.1 p.2 i| := by rw [e1, abs_mul, abs_neg]
    _ ≤ 1 * ∑ p ∈ (SCGen.kids (T.erase z) (ord T z)).toFinset,
          |SCGen.occf H b p.1 p.2 * SCGen.opDelta H b p.1 p.2 i| :=
        mul_le_mul (by rw [abs_of_nonneg (by linarith)]; linarith) (abs_sum_le_sum_abs _ _)
          (abs_nonneg _) zero_le_one
    _ ≤ 1 * ∑ p ∈ (SCGen.kids (T.erase z) (ord T z)).toFinset,
          ((d : ℝ) * (1 + Cm) * greenFn H d z i ^ (1 - ps⁻¹)) :=
        mul_le_mul_of_nonneg_left (sum_le_sum hterm) zero_le_one
    _ = ((SCGen.kids (T.erase z) (ord T z)).toFinset.card : ℝ) *
          ((d : ℝ) * (1 + Cm) * greenFn H d z i ^ (1 - ps⁻¹)) := by
        rw [one_mul, sum_const, nsmul_eq_mul]
    _ ≤ ((d : ℝ) + 1) * ((d : ℝ) * (1 + Cm) * greenFn H d z i ^ (1 - ps⁻¹)) :=
        mul_le_mul_of_nonneg_right hcard hT0
    _ = _ := by ring

end o4sq

/-- **O4-SQ** (observations.md §2: "For the second bound instead expand from `i` and omit the last
angular factor … Hölder against the nominal mass to `z` gives the square bound, since
`2(1−1/p_*)=1+1/b`"): the third bound of (O4), `|u_i^z|² ≤ C₁J_i` (`z ∈ D`), for every `b` above
`b₀ = a/(a−2) + 1 > 2` (`a > 2` the order of `o4_core`; `p_* = 2b/(b−1) ≤ a`). Frozen statement
`SCObsSubNodes.lean:96`. May assume: `o4_pin`, `o4_slots`, `o4_core`, `o4_inj`. Proved by the
expansion from `z` (module docstring). -/
theorem o4_sq (H_o4_pin : O4PinStmt) (H_o4_slots : O4SlotsStmt) (H_o4_core : O4CoreStmt)
    (H_o4_inj : O4InjStmt) : O4SqStmt := by
  intro d hd C₀
  obtain ⟨h₀, a, c, Cm, hh₀, ha, hc, hCm, Hcore⟩ := H_o4_core hd C₀
  have ha2 : 0 < a - 2 := by linarith
  have hab : 1 < a / (a - 2) := by rw [lt_div_iff₀ ha2]; linarith
  refine ⟨h₀, a / (a - 2) + 1, hh₀, by linarith, ?_⟩
  intro b hb
  have hb1 : a / (a - 2) < b := by linarith
  have hbm : 0 < b - 1 := by linarith
  have hb0 : b ≠ 0 := by intro h; rw [h] at hbm; linarith
  have hps1 : 1 ≤ 2 * b / (b - 1) := by rw [le_div_iff₀ hbm]; linarith
  have hpsa : 2 * b / (b - 1) ≤ a := by
    rw [div_le_iff₀ hbm]
    have : a < b * (a - 2) := (div_lt_iff₀ ha2).1 hb1
    nlinarith
  have hr : (1 - (2 * b / (b - 1))⁻¹) * 2 = 1 + 1 / b := by
    rw [inv_div]; field_simp; ring
  refine ⟨(((d : ℝ) + 1) * d * (1 + Cm)) ^ 2, by positivity, ?_⟩
  intro V _ _ H _ hdeg lam hlam D w hw hGw T t h ht hbox z hzD i
  have hd0 : 0 < d := by omega
  have hbb : ∀ v, 0 ≤ actObs lam D t h v := fun v => mul_nonneg (hlam v).1 (Real.exp_pos _).le
  obtain ⟨ord, hord⟩ : ∃ ord : Finset V → V → List V, SCGen.IsSlotOrder H ord :=
    ⟨_, SCGen.isSlotOrder_canon⟩
  have hcore2 : ∀ (R : Finset V) (u : V), u ∈ R → (ord R u).length ≤ d →
      ∀ S : Finset (List (Fin d)), SCAng.PrefixFree S →
        ∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length *
          SCAng.pathW (opW H (actObs lam D t h) ord R u) σ ^ a ≤ Cm := by
    intro R u hu hlen S hS
    refine le_trans (sum_le_sum fun σ _ => ?_)
      ((Hcore H hdeg lam hlam D w hw hGw ord hord R t h ht hbox u hu hlen).2 S hS)
    have h1 : 1 ≤ Real.exp (c * t * (opDPar D ord R u σ : ℝ)) :=
      Real.one_le_exp (mul_nonneg (mul_nonneg hc.le ht) (Nat.cast_nonneg _))
    have hW0 : ∀ γ k, 0 ≤ opW H (actObs lam D t h) ord R u γ k := fun γ k => by
      unfold opW; positivity
    have h2 : 0 ≤ ((d : ℝ)⁻¹) ^ σ.length *
        SCAng.pathW (opW H (actObs lam D t h) ord R u) σ ^ a :=
      mul_nonneg (by positivity) (Real.rpow_nonneg (SCAng.pathW_nonneg hW0 σ) _)
    nlinarith
  have hmain := o4_sq_main H_o4_pin H_o4_slots H_o4_inj hd0 hdeg hbb hord hCm hps1 hpsa hcore2
    T z i
  have hJ : greenFn H d z i ^ (1 + 1 / b) ≤ Jobs H d D b i := by
    unfold Jobs
    rw [dif_pos ⟨z, hzD⟩, greenFn_symm]
    exact le_sup' (fun z => greenFn H d i z ^ (1 + 1 / b)) hzD
  have hG0 : 0 ≤ greenFn H d z i := greenFn_nonneg H d z i
  calc inflObs H (actObs lam D t h) T z i ^ 2 = |inflObs H (actObs lam D t h) T z i| ^ 2 :=
        (sq_abs _).symm
    _ ≤ (((d : ℝ) + 1) * d * (1 + Cm) * greenFn H d z i ^ (1 - (2 * b / (b - 1))⁻¹)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hmain 2
    _ = (((d : ℝ) + 1) * d * (1 + Cm)) ^ 2 * greenFn H d z i ^ (1 + 1 / b) := by
        rw [mul_pow, ← Real.rpow_mul_natCast hG0, Nat.cast_ofNat, hr]
    _ ≤ _ := mul_le_mul_of_nonneg_left hJ (sq_nonneg _)

/-- `o4_sq` under the name requested by the prover task (same type). -/
theorem o4_sq_proof (H_o4_pin : O4PinStmt) (H_o4_slots : O4SlotsStmt) (H_o4_core : O4CoreStmt)
    (H_o4_inj : O4InjStmt) : O4SqStmt := o4_sq H_o4_pin H_o4_slots H_o4_core H_o4_inj

end CritFPTAS.SCObs.N
