import CritFPTAS.SCObsDefsPlan
import CritFPTAS.SCGenAPI

/-!
# SC-OBS (obligation `scobs`): node `o4_first` (node file)

Round-1 parallel proving plan (report `formalization/reports/SCOBS-design.md` §11, §12.o4_first).
Frozen statement: `SCObsSubNodes.lean:90` (`CritFPTAS.SCObs.o4_first : O4FirstStmt`), proposition
`O4FirstStmt` in the sorry-free `SCObsDefsPlan.lean:316`. May assume (report §11.3): `o4_pin`,
`o4_slots`, `o4_core`, `o4_khas`, `o4_inj`, entering as the explicit hypotheses
`H_o4_pin : O4PinStmt`, `H_o4_slots : O4SlotsStmt`, `H_o4_core : O4CoreStmt`,
`H_o4_khas : O4KhasStmt`, `H_o4_inj : O4InjStmt` (propositions of `SCObsDefsPlan.lean`).

Source (observations.md §2): "For the first bound of (O4) expand the influence starting at `z`.
The initial variance divided by `p_z` is at most one … Thus one can omit the first angular factor
and pay a constant. Integrate the maximal remaining product times the sum of `w` along the bare
walk, bounded by Hölder."

Proof (activities `b = actObs lam D t h ≥ 0`, the canonical slot order `SCGen.isSlotOrder_canon`).
* `z ∉ T`: `u_i^z = 0`. `i = z`: `|u_z^z| = 1 − p_z ≤ 1`, and `w_z ≤ G(z,z)w_z ≤ (Gw)(z) ≤ C₀`.
* `i ≠ z`: `o4_pin` (2) gives `u_i^z = (1 − p_z)Σ_Γ opathW Γ`; split the ordered paths at the root
  (`SCGen.opathsN`, fuel-stable by `o4_first_opathsN_stable`), so
  `|u_i^z| ≤ Σ_{children (R,u) of (T,z)} p^R(u) Σ_{Γ: u→i} ∏_h p_h`; the root has at most `d + 1`
  children and each child has at most `d` slots (`o4_first_kid`, the argument of
  `SCGen.opState_len_le`).
* At a child: `o4_slots` writes the inner sum over the slot words of the ordered-deletion tree;
  summing over `i` with weights `w` gives `Σ_n Σ_{|f|=n} opVal w f · ∏ opOcc`.
* "Omit the first angular factor" (`o4_first_ang`): `p_0 ∏_{m=1}^n p_m = √(p_0p_n) d^{-n}W_f ≤
  d^{-n}W_f`, `W = SCAng.pathW opW`.
* Lift to walks of length `N = |R| + 1` (`o4_first_avg`), bound the path products by the running
  maximum (`SCAng.pathW_le_maxW`), and use Young's inequality
  `M x ≤ M^a + (a'/s)^{a'} e^{sx}` (`o4_first_young`, `a' = a/(a−1)`): the first term is
  `o4_core` (1), the second `o4_khas` with charge `g = opVal w` (its hypothesis from `o4_inj`
  with `F = w ∘ last`, `o4_first_khas_hyp`).
Constants (P16: from `d, C₀` only): `C = max C₀ 1`, `s = 1/(2eC)`, `(h₀, a, Cm)` of `o4_core`,
`K = (a'/s)^{a'}`, `C₁ = C + (d + 1)(Cm + 2eK)`.

Main theorem `CritFPTAS.SCObs.N.o4_first` (§11.2 convention); `N.o4_first_proof` is the same
theorem under the name requested by the prover task. Both have the type
`O4PinStmt → O4SlotsStmt → O4CoreStmt → O4KhasStmt → O4InjStmt → O4FirstStmt`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCObs.N

open Finset SimpleGraph Walks SCGreen SCClock

section o4first

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ### Occupancies and vacancies -/

/-- Helper: occupancies lie in `[0,1]` at nonnegative activities (copy of `o4_schur_hcOcc_mem`,
`SCObsN_o4_schur.lean`, itself the `hocc01` block of `N.lr_terminal`). -/
theorem o4_first_hcOcc_mem (H : SimpleGraph V) [DecidableRel H.Adj] {b : V → ℝ}
    (hb : ∀ v, 0 ≤ b v) (T : Finset V) (i : V) :
    0 ≤ hcOcc H b T i ∧ hcOcc H b T i ≤ 1 := by
  unfold hcOcc hcE
  have hZ := Zw_pos (G := H) hb T
  have hn0 : 0 ≤ ∑ J ∈ indepSets H T, (∏ v ∈ J, b v) * SCClock.occ i J :=
    sum_nonneg fun J _ =>
      mul_nonneg (prod_nonneg fun v _ => hb v) (by unfold SCClock.occ; split_ifs <;> norm_num)
  have hn1 : ∑ J ∈ indepSets H T, (∏ v ∈ J, b v) * SCClock.occ i J ≤ Zw H b T := by
    unfold Zw
    refine sum_le_sum fun J _ => ?_
    have h0 := prod_nonneg (s := J) fun v _ => hb v
    unfold SCClock.occ; split_ifs <;> nlinarith
  exact ⟨div_nonneg hn0 hZ.le, (div_le_one hZ).mpr hn1⟩

/-- Helper: `vac_T(v) = 1 − p^T(v)` at nonnegative activities (any `v`). -/
theorem o4_first_vacf_eq (H : SimpleGraph V) [DecidableRel H.Adj] {b : V → ℝ}
    (hb : ∀ v, 0 ≤ b v) (T : Finset V) (v : V) :
    SCGen.vacf H b T v = 1 - hcOcc H b T v := by
  rw [← SCGen.occf_eq_hcOcc]
  have hZ : ∀ R : Finset V, SCGen.Zf H b R ≠ 0 :=
    fun R => (lt_of_lt_of_le one_pos (SCGen.one_le_Zf hb R)).ne'
  by_cases hv : v ∈ T
  · rw [SCGen.vacf, SCGen.occf_self b hv, eq_sub_iff_add_eq, ← add_div,
      div_eq_one_iff_eq (hZ T)]
    exact (SCGen.Zf_delete b hv).symm
  · rw [SCGen.occf_of_notMem b hv, SCGen.vacf, Finset.erase_eq_of_notMem hv, div_self (hZ T)]
    ring

variable {d : ℕ}

/-- Helper: at a live node `q`, `opOcc` is the occupancy `p^{q.1}(q.2)`. -/
theorem o4_first_opOcc_some (H : SimpleGraph V) [DecidableRel H.Adj] {b : V → ℝ}
    (hb : ∀ v, 0 ≤ b v) (ord : Finset V → V → List V) (T : Finset V) (u : V)
    {γ : List (Fin d)} {q : Finset V × V} (hq : SCGen.opState ord (T, u) γ = some q) :
    opOcc H b ord T u γ = hcOcc H b q.1 q.2 := by
  simp only [opOcc, SCGen.opZ, hq]
  rw [o4_first_vacf_eq H hb]
  ring

/-- Helper: at a missing slot `opOcc = 0`. -/
theorem o4_first_opOcc_none (H : SimpleGraph V) [DecidableRel H.Adj] (b : V → ℝ)
    (ord : Finset V → V → List V) (T : Finset V) (u : V)
    {γ : List (Fin d)} (hq : SCGen.opState ord (T, u) γ = none) :
    opOcc H b ord T u γ = 0 := by
  simp only [opOcc, SCGen.opZ, hq]
  ring

/-- Helper: `opOcc ∈ [0,1]`. -/
theorem o4_first_opOcc_mem (H : SimpleGraph V) [DecidableRel H.Adj] {b : V → ℝ}
    (hb : ∀ v, 0 ≤ b v) (ord : Finset V → V → List V) (T : Finset V) (u : V)
    (γ : List (Fin d)) :
    0 ≤ opOcc H b ord T u γ ∧ opOcc H b ord T u γ ≤ 1 := by
  cases hq : SCGen.opState ord (T, u) γ with
  | none => rw [o4_first_opOcc_none H b ord T u hq]; norm_num
  | some q => rw [o4_first_opOcc_some H hb ord T u hq]; exact o4_first_hcOcc_mem H hb _ _

/-- Helper: the angular factors `opW` are nonnegative. -/
theorem o4_first_opW_nonneg (H : SimpleGraph V) [DecidableRel H.Adj] (b : V → ℝ)
    (ord : Finset V → V → List V) (T : Finset V) (u : V) (γ : List (Fin d)) (k : Fin d) :
    0 ≤ opW H b ord T u γ k :=
  mul_nonneg (Nat.cast_nonneg d) (Real.sqrt_nonneg _)

/-! ### The ordered-deletion tree -/

/-- Helper: walking a word `γ ++ δ` from a node is walking `γ`, then `δ` from the node reached. -/
theorem o4_first_opState_append (ord : Finset V → V → List V) (γ δ : List (Fin d)) :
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

/-- Helper: the last vertex of `opPath γ` is the vertex of the node `γ` (when live). -/
theorem o4_first_opPath_last (ord : Finset V → V → List V) (T : Finset V) (u : V)
    (γ : List (Fin d)) {q : Finset V × V} (hq : SCGen.opState ord (T, u) γ = some q) (x : V) :
    (opPath ord T u γ).getLastD x = q.2 := by
  unfold opPath
  rw [List.range_succ, List.map_append, List.map_singleton, List.getLastD_concat,
    List.take_length, hq]
  rfl

/-- Helper: the ordered paths are stable in the fuel once it exceeds the size of the set. -/
theorem o4_first_opathsN_stable {H : SimpleGraph V} [DecidableRel H.Adj]
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord) (j : V) :
    ∀ m n (R : Finset V) (u : V), u ∈ R → R.card < m → R.card < n →
      SCGen.opathsN ord m R u j = SCGen.opathsN ord n R u j := by
  intro m
  induction m with
  | zero => intro n R u _ h; omega
  | succ m ih =>
    intro n R u hu hm hn
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    simp only [SCGen.opathsN]
    by_cases huj : u = j
    · rw [if_pos huj, if_pos huj]
    · rw [if_neg huj, if_neg huj]
      refine List.flatMap_congr fun p hp => ?_
      obtain ⟨hp1, -⟩ := SCGen.mem_kids hp
      have hroot : p.2 ∈ p.1 := SCGen.kids_root_mem (fun x hx => by
          have := ((hord R u).2 x).1 hx
          exact mem_erase.2 ⟨this.2.1, this.1⟩) (hord R u).1 hp
      have hc : p.1.card < R.card := by
        have := card_le_card hp1
        rw [card_erase_of_mem hu] at this
        have := card_pos.2 ⟨u, hu⟩
        omega
      rw [ih n p.1 p.2 hroot (by omega) (by omega)]

/-- Helper: a child `(R, u)` of the root `(T, z)` has a live root, lies in `T − z`, and has at
most `d` slots (the cons case of `SCGen.opState_len_le`). -/
theorem o4_first_kid {H : SimpleGraph V} [DecidableRel H.Adj] {ord : Finset V → V → List V}
    (hord : SCGen.IsSlotOrder H ord) (hdeg : ∀ v, H.degree v ≤ d + 1) {T : Finset V} {z : V}
    {p : Finset V × V} (hp : p ∈ SCGen.kids (T.erase z) (ord T z)) :
    p.2 ∈ p.1 ∧ p.1 ⊆ T.erase z ∧ (ord p.1 p.2).length ≤ d := by
  obtain ⟨hsub, hpr⟩ := SCGen.mem_kids hp
  have hroot : p.2 ∈ p.1 := SCGen.kids_root_mem (fun x hx => by
      have := ((hord T z).2 x).1 hx
      exact mem_erase.2 ⟨this.2.1, this.1⟩) (hord T z).1 hp
  refine ⟨hroot, hsub, ?_⟩
  have hadj : H.Adj z p.2 := (((hord T z).2 p.2).1 hpr).2.2
  have hrp : z ∉ p.1 := fun h => (mem_erase.1 (hsub h)).1 rfl
  rw [← List.toFinset_card_of_nodup (hord p.1 p.2).1]
  have hs : (ord p.1 p.2).toFinset ⊆ (H.neighborFinset p.2).erase z := by
    intro x hx
    rw [List.mem_toFinset, (hord p.1 p.2).2 x] at hx
    exact mem_erase.2 ⟨fun h => hrp (h ▸ hx.1), (H.mem_neighborFinset _ _).2 hx.2.2⟩
  have hc := card_le_card hs
  rw [card_erase_of_mem ((H.mem_neighborFinset _ _).2 hadj.symm),
    H.card_neighborFinset_eq_degree] at hc
  have := hdeg p.2
  omega

/-- Helper: the root has at most `d + 1` children. -/
theorem o4_first_kids_len {H : SimpleGraph V} [DecidableRel H.Adj] {ord : Finset V → V → List V}
    (hord : SCGen.IsSlotOrder H ord) (hdeg : ∀ v, H.degree v ≤ d + 1) (T : Finset V) (z : V) :
    (SCGen.kids (T.erase z) (ord T z)).length ≤ d + 1 := by
  rw [SCGen.length_kids, ← List.toFinset_card_of_nodup (hord T z).1]
  have hs : (ord T z).toFinset ⊆ H.neighborFinset z := by
    intro x hx
    rw [List.mem_toFinset, (hord T z).2 x] at hx
    exact (H.mem_neighborFinset _ _).2 hx.2.2
  have hc := card_le_card hs
  rw [H.card_neighborFinset_eq_degree] at hc
  have := hdeg z
  omega

/-! ### Expansion from `z` -/

/-- Helper: triangle inequality for list sums. -/
theorem o4_first_abs_sum {α : Type*} (l : List α) (f : α → ℝ) :
    |(l.map f).sum| ≤ (l.map (fun x => |f x|)).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (abs_add_le _ _).trans (add_le_add le_rfl ih)

/-- Helper: `|opathW Γ| = ∏_h p_h` at nonnegative activities. -/
theorem o4_first_abs_opathW (H : SimpleGraph V) [DecidableRel H.Adj] {b : V → ℝ}
    (hb : ∀ v, 0 ≤ b v) (Γ : List (Finset V × V)) :
    |SCGen.opathW H b Γ| = (Γ.map (fun p => hcOcc H b p.1 p.2)).prod := by
  unfold SCGen.opathW
  induction Γ with
  | nil => simp
  | cons p Γ ih =>
    simp only [List.map_cons, List.prod_cons, abs_mul, abs_neg]
    rw [ih, SCGen.occf_eq_hcOcc, abs_of_nonneg (o4_first_hcOcc_mem H hb p.1 p.2).1]

/-- Helper: the positive majorant of the ordered-path sum, split at the root `(T, z)`
(`z ∈ T`, `i ≠ z`): `Σ_{Γ: z→i} ∏ p_h = Σ_{(R,u) child} p^R(u) Σ_{Γ: u→i} ∏ p_h`. -/
theorem o4_first_root_split {H : SimpleGraph V} [DecidableRel H.Adj] (b : V → ℝ)
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord) {T : Finset V} {z i : V}
    (hz : z ∈ T) (hiz : i ≠ z) :
    ((SCGen.opaths ord T z i).map (fun Γ => (Γ.map (fun p => hcOcc H b p.1 p.2)).prod)).sum =
      ((SCGen.kids (T.erase z) (ord T z)).map (fun p => hcOcc H b p.1 p.2 *
        ((SCGen.opaths ord p.1 p.2 i).map
          (fun Γ => (Γ.map (fun q => hcOcc H b q.1 q.2)).prod)).sum)).sum := by
  have hzi : z ≠ i := fun h => hiz h.symm
  have e : SCGen.opaths ord T z i = (SCGen.kids (T.erase z) (ord T z)).flatMap
      (fun p => (SCGen.opathsN ord T.card p.1 p.2 i).map (fun γ => p :: γ)) := by
    unfold SCGen.opaths
    simp only [SCGen.opathsN]
    rw [if_neg hzi]
  rw [e, SCGen.sum_map_flatMap]
  congr 1
  refine List.map_congr_left fun p hp => ?_
  obtain ⟨hroot, hsub, -⟩ := (⟨SCGen.kids_root_mem (fun x hx => by
      have := ((hord T z).2 x).1 hx
      exact mem_erase.2 ⟨this.2.1, this.1⟩) (hord T z).1 hp, (SCGen.mem_kids hp).1, trivial⟩ :
      p.2 ∈ p.1 ∧ p.1 ⊆ T.erase z ∧ True)
  have hc : p.1.card < T.card := by
    have := card_le_card hsub
    rw [card_erase_of_mem hz] at this
    have := card_pos.2 ⟨z, hz⟩
    omega
  have hfuel : SCGen.opathsN ord T.card p.1 p.2 i = SCGen.opaths ord p.1 p.2 i := by
    unfold SCGen.opaths
    exact o4_first_opathsN_stable hord i _ _ p.1 p.2 hroot hc (Nat.lt_succ_self _)
  rw [hfuel, List.map_map, ← List.sum_map_mul_left]
  congr 1

/-! ### Sums over slot words -/

/-- Helper: summing the slot-word indicator of `j` against `w` gives `opVal w`. -/
theorem o4_first_sum_hit (w : V → ℝ) (ord : Finset V → V → List V) (R : Finset V) (u : V)
    (γ : List (Fin d)) (Q : ℝ) [∀ i, Decidable (opHit ord R u γ i)] :
    ∑ i, w i * (if opHit ord R u γ i then Q else 0) = opVal w ord R u γ * Q := by
  cases hs : SCGen.opState ord (R, u) γ with
  | none =>
    have hval : opVal w ord R u γ = 0 := by simp only [opVal, hs]
    rw [hval, zero_mul]
    refine sum_eq_zero fun i _ => ?_
    have : ¬ opHit ord R u γ i := by
      rintro ⟨p, hp, -⟩
      rw [hs] at hp
      cases hp
    rw [if_neg this, mul_zero]
  | some q =>
    have hval : opVal w ord R u γ = w q.2 := by simp only [opVal, hs]
    have hhit : ∀ i, opHit ord R u γ i ↔ q.2 = i := by
      intro i
      constructor
      · rintro ⟨p, hp, rfl⟩
        rw [hs] at hp
        cases hp
        rfl
      · rintro rfl
        exact ⟨q, hs, rfl⟩
    rw [hval, Finset.sum_eq_single q.2]
    · rw [if_pos ((hhit q.2).2 rfl)]
    · intro i _ hi
      rw [if_neg (fun h => hi ((hhit i).1 h).symm), mul_zero]
    · intro h
      exact absurd (mem_univ _) h

/-- Helper: `opVal w ≥ 0`. -/
theorem o4_first_opVal_nonneg {w : V → ℝ} (hw : ∀ i, 0 ≤ w i) (ord : Finset V → V → List V)
    (R : Finset V) (u : V) (γ : List (Fin d)) : 0 ≤ opVal w ord R u γ := by
  unfold opVal
  cases SCGen.opState ord (R, u) γ with
  | none => exact le_refl 0
  | some p => exact hw p.2

/-- Helper ("omit the first angular factor", exact form): for every word `γ`,
`p_0 ∏_{m<|γ|} p_{γ↾(m+1)} = √(p_0 p_γ) · d^{-|γ|} W_γ`, `W = SCAng.pathW opW`. -/
theorem o4_first_ang_eq (H : SimpleGraph V) [DecidableRel H.Adj] {b : V → ℝ}
    (hb : ∀ v, 0 ≤ b v) (hd : 0 < d) (ord : Finset V → V → List V) (R : Finset V) (u : V)
    (γ : List (Fin d)) :
    opOcc H b ord R u ([] : List (Fin d)) * ∏ m ∈ range γ.length, opOcc H b ord R u (γ.take (m + 1)) =
      Real.sqrt (opOcc H b ord R u ([] : List (Fin d)) * opOcc H b ord R u γ) *
        (((d : ℝ)⁻¹) ^ γ.length * SCAng.pathW (opW H b ord R u) γ) := by
  have hmem : ∀ δ : List (Fin d), 0 ≤ opOcc H b ord R u δ ∧ opOcc H b ord R u δ ≤ 1 :=
    o4_first_opOcc_mem H hb ord R u
  induction γ using List.reverseRecOn with
  | nil =>
    simp only [List.length_nil, range_zero, prod_empty, mul_one, pow_zero, SCAng.pathW_nil]
    rw [Real.sqrt_mul_self (hmem []).1]
  | append_singleton γ k ih =>
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    rw [List.length_append, List.length_singleton, Finset.prod_range_succ,
      SCAng.pathW_append_single]
    have htake : ∀ m ∈ range γ.length, opOcc H b ord R u ((γ ++ [k]).take (m + 1)) =
        opOcc H b ord R u (γ.take (m + 1)) :=
      fun m hm => by rw [List.take_append_of_le_length (by rw [mem_range] at hm; omega)]
    rw [Finset.prod_congr rfl htake, List.take_of_length_le (by simp), ← mul_assoc, ih]
    set o0 := opOcc H b ord R u ([] : List (Fin d))
    set oγ := opOcc H b ord R u γ
    set ok := opOcc H b ord R u (γ ++ [k])
    set P := SCAng.pathW (opW H b ord R u) γ
    have h0 := (hmem []).1
    have hγ := (hmem γ).1
    have hk := (hmem (γ ++ [k])).1
    have key : Real.sqrt (o0 * ok) * Real.sqrt (oγ * ok) = Real.sqrt (o0 * oγ) * ok := by
      rw [← Real.sqrt_mul (mul_nonneg h0 hk), show o0 * ok * (oγ * ok) = (o0 * oγ) * (ok * ok) by
        ring, Real.sqrt_mul (mul_nonneg h0 hγ), Real.sqrt_mul_self hk]
    have hdd : ((d : ℝ)⁻¹) ^ (γ.length + 1) * d = ((d : ℝ)⁻¹) ^ γ.length := by
      rw [pow_succ, mul_assoc, inv_mul_cancel₀ hd0, mul_one]
    have hW : opW H b ord R u γ k = d * Real.sqrt (oγ * ok) := rfl
    rw [hW]
    linear_combination (-(P * Real.sqrt (o0 * ok) * Real.sqrt (oγ * ok))) * hdd +
      (-(P * ((d : ℝ)⁻¹) ^ γ.length)) * key

/-- Helper ("omit the first angular factor"): `p_0 ∏_{m<|γ|} p_{γ↾(m+1)} ≤ d^{-|γ|} W_γ`. -/
theorem o4_first_ang_le (H : SimpleGraph V) [DecidableRel H.Adj] {b : V → ℝ}
    (hb : ∀ v, 0 ≤ b v) (hd : 0 < d) (ord : Finset V → V → List V) (R : Finset V) (u : V)
    (γ : List (Fin d)) :
    opOcc H b ord R u ([] : List (Fin d)) * ∏ m ∈ range γ.length, opOcc H b ord R u (γ.take (m + 1)) ≤
      ((d : ℝ)⁻¹) ^ γ.length * SCAng.pathW (opW H b ord R u) γ := by
  rw [o4_first_ang_eq H hb hd ord R u γ]
  have hmem : ∀ δ : List (Fin d), 0 ≤ opOcc H b ord R u δ ∧ opOcc H b ord R u δ ≤ 1 :=
    o4_first_opOcc_mem H hb ord R u
  have hs : Real.sqrt (opOcc H b ord R u ([] : List (Fin d)) * opOcc H b ord R u γ) ≤ 1 :=
    Real.sqrt_le_one.2 (mul_le_one₀ (hmem []).2 (hmem γ).1 (hmem γ).2)
  have hW : 0 ≤ ((d : ℝ)⁻¹) ^ γ.length * SCAng.pathW (opW H b ord R u) γ :=
    mul_nonneg (by positivity)
      (SCAng.pathW_nonneg (fun δ k => o4_first_opW_nonneg H b ord R u δ k) γ)
  calc Real.sqrt (opOcc H b ord R u ([] : List (Fin d)) * opOcc H b ord R u γ) *
        (((d : ℝ)⁻¹) ^ γ.length * SCAng.pathW (opW H b ord R u) γ)
      ≤ 1 * (((d : ℝ)⁻¹) ^ γ.length * SCAng.pathW (opW H b ord R u) γ) :=
        mul_le_mul_of_nonneg_right hs hW
    _ = _ := one_mul _

omit [Fintype V] [DecidableEq V] in
/-- Helper (lifting word sums to walks of a fixed length): for `n ≤ N`,
`Σ_{|F|=N} d^{-N} X(F↾n) = Σ_{|f|=n} d^{-n} X(f)`. -/
theorem o4_first_avg (hd : 0 < d) (n : ℕ) :
    ∀ (X : List (Fin d) → ℝ) (N : ℕ), n ≤ N →
      ∑ F : Fin N → Fin d, ((d : ℝ)⁻¹) ^ N * X ((List.ofFn F).take n) =
        ∑ f : Fin n → Fin d, ((d : ℝ)⁻¹) ^ n * X (List.ofFn f) := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  induction n with
  | zero =>
    intro X N _
    simp only [List.take_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, pow_zero, one_mul]
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hd0, one_pow, one_mul]
    simp
  | succ n ih =>
    intro X N hN
    obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    have e1 := SCAng.sum_ofFn_succ N
      (fun l : List (Fin d) => ((d : ℝ)⁻¹) ^ (N + 1) * X (l.take (n + 1)))
    have e2 := SCAng.sum_ofFn_succ n (fun l : List (Fin d) => ((d : ℝ)⁻¹) ^ (n + 1) * X l)
    rw [e1, e2]
    refine sum_congr rfl fun k _ => ?_
    have := ih (fun l => X (k :: l)) N (by omega)
    calc ∑ g : Fin N → Fin d, ((d : ℝ)⁻¹) ^ (N + 1) * X (k :: (List.ofFn g).take n)
        = (d : ℝ)⁻¹ * ∑ g : Fin N → Fin d, ((d : ℝ)⁻¹) ^ N * X (k :: (List.ofFn g).take n) := by
          rw [mul_sum]; refine sum_congr rfl fun g _ => ?_; ring
      _ = (d : ℝ)⁻¹ * ∑ g : Fin n → Fin d, ((d : ℝ)⁻¹) ^ n * X (k :: List.ofFn g) := by
          rw [this]
      _ = ∑ g : Fin n → Fin d, ((d : ℝ)⁻¹) ^ (n + 1) * X (k :: List.ofFn g) := by
          rw [mul_sum]; refine sum_congr rfl fun g _ => ?_; ring

/-! ### Young's inequality with an exponential -/

/-- Helper: `M x ≤ M^a + (a'/s)^{a'} e^{sx}` for `M, x ≥ 0`, `a > 1`, `a' = a/(a−1)`, `s > 0`
(Young's inequality `Real.young_inequality_of_nonneg`, and `x ≤ (a'/s) e^{sx/a'}`). -/
theorem o4_first_young {a : ℝ} (ha : 1 < a) {s : ℝ} (hs : 0 < s) {M x : ℝ} (hM : 0 ≤ M)
    (hx : 0 ≤ x) :
    M * x ≤ M ^ a + (Real.conjExponent a / s) ^ Real.conjExponent a * Real.exp (s * x) := by
  set q := Real.conjExponent a with hqdef
  have hpq : a.HolderConjugate q := Real.HolderConjugate.conjExponent ha
  have hq1 : 1 < q := by have := hpq.symm.sub_one_pos; linarith
  have hq0 : 0 < q := by linarith
  have hy := Real.young_inequality_of_nonneg hM hx hpq
  have h1 : M ^ a / a ≤ M ^ a := div_le_self (Real.rpow_nonneg hM a) ha.le
  have h2 : x ^ q / q ≤ x ^ q := div_le_self (Real.rpow_nonneg hx q) hq1.le
  have h3 : x ≤ q / s * Real.exp (s * x / q) := by
    have hex := Real.add_one_le_exp (s * x / q)
    have e : x = q / s * (s * x / q) := by field_simp
    calc x = q / s * (s * x / q) := e
      _ ≤ q / s * Real.exp (s * x / q) :=
        mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hq0.le hs.le)
  have h4 : x ^ q ≤ (q / s) ^ q * Real.exp (s * x) := by
    calc x ^ q ≤ (q / s * Real.exp (s * x / q)) ^ q := Real.rpow_le_rpow hx h3 hq0.le
      _ = (q / s) ^ q * Real.exp (s * x / q) ^ q :=
          Real.mul_rpow (div_nonneg hq0.le hs.le) (Real.exp_pos _).le
      _ = (q / s) ^ q * Real.exp (s * x) := by
          rw [← Real.exp_mul]
          congr 2
          field_simp
  linarith

/-! ### One child of the root -/

/-- Helper (one child `(R, u)`, analytic part): if the maximal products have `a`-th moment
`≤ Cm` and the charge `opVal w` has exponential moment `≤ E` at horizon `N`, then
`p^R(u) Σ_{n<N} Σ_{|f|=n} opVal w f ∏_m p_{f↾(m+1)} ≤ Cm + K E`. -/
theorem o4_first_kid_bound (H : SimpleGraph V) [DecidableRel H.Adj] {b : V → ℝ}
    (hb : ∀ v, 0 ≤ b v) (hd : 0 < d) (ord : Finset V → V → List V) {w : V → ℝ}
    (hw : ∀ i, 0 ≤ w i) (R : Finset V) (u : V) (N : ℕ) {a s K Cm E : ℝ} (hK : 0 ≤ K)
    (hyoung : ∀ M x : ℝ, 0 ≤ M → 0 ≤ x → M * x ≤ M ^ a + K * Real.exp (s * x))
    (hcore : ∑ F : Fin N → Fin d, ((d : ℝ)⁻¹) ^ N *
        SCAng.maxW (opW H b ord R u) (List.ofFn F) ^ a ≤ Cm)
    (hkhas : ∑ F : Fin N → Fin d, ((d : ℝ)⁻¹) ^ N *
        Real.exp (s * ∑ m ∈ range N, opVal w ord R u ((List.ofFn F).take m)) ≤ E) :
    hcOcc H b R u * ∑ n ∈ range N, ∑ f : Fin n → Fin d,
        opVal w ord R u (List.ofFn f) *
          ∏ m ∈ range n, opOcc H b ord R u ((List.ofFn f).take (m + 1)) ≤ Cm + K * E := by
  have hroot : opOcc H b ord R u ([] : List (Fin d)) = hcOcc H b R u :=
    o4_first_opOcc_some H hb ord R u (rfl : SCGen.opState ord (R, u) ([] : List (Fin d)) = _)
  have hW0 : ∀ (δ : List (Fin d)) (k : Fin d), 0 ≤ opW H b ord R u δ k :=
    fun δ k => o4_first_opW_nonneg H b ord R u δ k
  set W := opW H b ord R u
  set g : List (Fin d) → ℝ := opVal w ord R u
  have hg : ∀ γ, 0 ≤ g γ := o4_first_opVal_nonneg hw ord R u
  -- Step 1: omit the first angular factor.
  have step1 : hcOcc H b R u * ∑ n ∈ range N, ∑ f : Fin n → Fin d,
      g (List.ofFn f) * ∏ m ∈ range n, opOcc H b ord R u ((List.ofFn f).take (m + 1)) ≤
      ∑ n ∈ range N, ∑ f : Fin n → Fin d,
        ((d : ℝ)⁻¹) ^ n * (g (List.ofFn f) * SCAng.pathW W (List.ofFn f)) := by
    rw [mul_sum]
    refine sum_le_sum fun n _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun f _ => ?_
    have h := o4_first_ang_le H hb hd ord R u (List.ofFn f)
    rw [List.length_ofFn, hroot] at h
    calc hcOcc H b R u * (g (List.ofFn f) *
          ∏ m ∈ range n, opOcc H b ord R u ((List.ofFn f).take (m + 1)))
        = g (List.ofFn f) * (hcOcc H b R u *
          ∏ m ∈ range n, opOcc H b ord R u ((List.ofFn f).take (m + 1))) := by ring
      _ ≤ g (List.ofFn f) * (((d : ℝ)⁻¹) ^ n * SCAng.pathW W (List.ofFn f)) :=
          mul_le_mul_of_nonneg_left h (hg _)
      _ = ((d : ℝ)⁻¹) ^ n * (g (List.ofFn f) * SCAng.pathW W (List.ofFn f)) := by ring
  -- Step 2: lift to walks of length `N`.
  have step2 : ∑ n ∈ range N, ∑ f : Fin n → Fin d,
        ((d : ℝ)⁻¹) ^ n * (g (List.ofFn f) * SCAng.pathW W (List.ofFn f)) =
      ∑ F : Fin N → Fin d, ((d : ℝ)⁻¹) ^ N * ∑ n ∈ range N,
        g ((List.ofFn F).take n) * SCAng.pathW W ((List.ofFn F).take n) := by
    simp_rw [mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine sum_congr rfl fun n hn => ?_
    rw [mem_range] at hn
    exact (o4_first_avg hd n (fun l => g l * SCAng.pathW W l) N hn.le).symm
  -- Step 3: path products below the running maximum, then Young.
  have step3 : ∀ F : Fin N → Fin d, ((d : ℝ)⁻¹) ^ N * ∑ n ∈ range N,
        g ((List.ofFn F).take n) * SCAng.pathW W ((List.ofFn F).take n) ≤
      ((d : ℝ)⁻¹) ^ N * SCAng.maxW W (List.ofFn F) ^ a +
        K * (((d : ℝ)⁻¹) ^ N *
          Real.exp (s * ∑ m ∈ range N, g ((List.ofFn F).take m))) := by
    intro F
    have hM := SCAng.maxW_nonneg W (List.ofFn F)
    have hx : 0 ≤ ∑ m ∈ range N, g ((List.ofFn F).take m) := sum_nonneg fun m _ => hg _
    have hle : ∑ n ∈ range N, g ((List.ofFn F).take n) * SCAng.pathW W ((List.ofFn F).take n) ≤
        SCAng.maxW W (List.ofFn F) * ∑ m ∈ range N, g ((List.ofFn F).take m) := by
      rw [mul_sum]
      refine sum_le_sum fun n _ => ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right
        (SCAng.pathW_le_maxW hW0 (List.take_prefix n (List.ofFn F))) (hg _)
    have hy := hyoung _ _ hM hx
    have hdN : 0 ≤ ((d : ℝ)⁻¹) ^ N := by positivity
    calc ((d : ℝ)⁻¹) ^ N * ∑ n ∈ range N,
          g ((List.ofFn F).take n) * SCAng.pathW W ((List.ofFn F).take n)
        ≤ ((d : ℝ)⁻¹) ^ N * (SCAng.maxW W (List.ofFn F) ^ a +
            K * Real.exp (s * ∑ m ∈ range N, g ((List.ofFn F).take m))) :=
          mul_le_mul_of_nonneg_left (hle.trans hy) hdN
      _ = _ := by ring
  calc _ ≤ _ := step1
    _ = _ := step2
    _ ≤ ∑ F : Fin N → Fin d, (((d : ℝ)⁻¹) ^ N * SCAng.maxW W (List.ofFn F) ^ a +
        K * (((d : ℝ)⁻¹) ^ N *
          Real.exp (s * ∑ m ∈ range N, g ((List.ofFn F).take m)))) := sum_le_sum fun F _ => step3 F
    _ = ∑ F : Fin N → Fin d, ((d : ℝ)⁻¹) ^ N * SCAng.maxW W (List.ofFn F) ^ a +
        K * ∑ F : Fin N → Fin d, ((d : ℝ)⁻¹) ^ N *
          Real.exp (s * ∑ m ∈ range N, g ((List.ofFn F).take m)) := by
        rw [sum_add_distrib, mul_sum]
    _ ≤ Cm + K * E := add_le_add hcore (mul_le_mul_of_nonneg_left hkhas hK)

open Classical in
/-- Helper (the hypothesis of `o4_khas` for the charge `opVal w` on the tree from `(R, u)`): from
every node the expected remaining charge is at most `C` (`o4_inj` with `F = w ∘ last`, and
`Σ_{l simple from v} d^{-|l|} w(last l) = (Gw)(v) ≤ C`). -/
theorem o4_first_khas_hyp (H_o4_inj : O4InjStmt) (H : SimpleGraph V) [DecidableRel H.Adj]
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord) {w : V → ℝ}
    (hw : ∀ i, 0 ≤ w i) {C : ℝ} (hC : 0 ≤ C) (hG : ∀ x, ∑ y, greenFn H d x y * w y ≤ C)
    (R : Finset V) (u : V) :
    ∀ (γ : List (Fin d)) (L : ℕ), ∑ n ∈ range L, ∑ f : Fin n → Fin d,
      ((d : ℝ)⁻¹) ^ n * opVal w ord R u (γ ++ List.ofFn f) ≤ C := by
  intro γ L
  cases hs : SCGen.opState ord (R, u) γ with
  | none =>
    have h0 : ∀ δ : List (Fin d), opVal w ord R u (γ ++ δ) = 0 := by
      intro δ
      simp only [opVal, o4_first_opState_append ord γ δ (R, u), hs, Option.bind_none]
    simp only [h0, mul_zero, sum_const_zero]
    exact hC
  | some q =>
    have hshift : ∀ δ : List (Fin d), opVal w ord R u (γ ++ δ) = opVal w ord q.1 q.2 δ := by
      intro δ
      simp only [opVal, o4_first_opState_append ord γ δ (R, u), hs, Option.bind_some]
    simp only [hshift]
    have hinj := H_o4_inj H d ord hord q.1 q.2 (fun l => w (l.getLastD q.2)) (fun l => hw _) L
    refine le_trans (le_of_eq ?_) (hinj.trans ?_)
    · refine sum_congr rfl fun n _ => sum_congr rfl fun f _ => ?_
      cases hf : SCGen.opState ord (q.1, q.2) (List.ofFn f) with
      | none =>
        rw [if_neg (by simp)]
        simp only [opVal, hf, mul_zero]
      | some q' =>
        rw [if_pos (by simp)]
        simp only [opVal, hf]
        rw [o4_first_opPath_last ord q.1 q.2 (List.ofFn f) hf]
    · rw [sum_pfrom]
      refine le_trans (le_of_eq ?_) (hG q.2)
      refine sum_congr rfl fun y _ => ?_
      rw [greenFn_eq_pl, sum_mul]
      refine sum_congr rfl fun l hl => ?_
      have hlast := (mem_pl.1 hl).2.1
      rw [List.getLastD_eq_getLast?, hlast]
      rfl

/-! ### The main theorem -/

/-- Helper: swapping a vertex sum with a list sum. -/
theorem o4_first_sum_list {α : Type*} (L : List α) (g : V → α → ℝ) :
    ∑ i, (L.map (g i)).sum = (L.map (fun p => ∑ i, g i p)).sum := by
  induction L with
  | nil => simp
  | cons p L ih => simp only [List.map_cons, List.sum_cons, sum_add_distrib, ih]

end o4first

/-- **O4-FIRST** (observations.md §2: "For the first bound of (O4) expand the influence starting
at `z`. The initial variance divided by `p_z` is at most one … Thus one can omit the first angular
factor and pay a constant. Integrate the maximal remaining product times the sum of `w` along the
bare walk, bounded by Hölder"): `sup_z Σ_i w_i|u_i^z| ≤ C₁` for every vertex `z`. Node-file form:
the frozen statement from the five sub-nodes it may assume. -/
theorem o4_first (H_o4_pin : O4PinStmt) (H_o4_slots : O4SlotsStmt) (H_o4_core : O4CoreStmt)
    (H_o4_khas : O4KhasStmt) (H_o4_inj : O4InjStmt) : O4FirstStmt := by
  classical
  intro d hd C₀
  -- constants (P16: all chosen from `d, C₀` before the graph)
  obtain ⟨h₀, a, c, Cm, hh₀, ha, -, hCm, hcore⟩ := H_o4_core hd C₀
  have hd0 : 0 < d := by omega
  set C := max C₀ 1 with hCdef
  have hC1 : 1 ≤ C := le_max_right _ _
  have hC0 : 0 < C := by linarith
  set s := 1 / (2 * Real.exp 1 * C) with hsdef
  have hs : 0 < s := by positivity
  have hsC : 2 * Real.exp 1 * s * C ≤ 1 := by
    have hpos : 0 < 2 * Real.exp 1 * C := by positivity
    have e : 2 * Real.exp 1 * s * C = 1 := by
      rw [hsdef]
      field_simp
    exact e.le
  have ha1 : 1 < a := by linarith
  set q := Real.conjExponent a with hqdef
  have hq0 : 0 < q := by
    have := (Real.HolderConjugate.conjExponent ha1).symm.sub_one_pos
    linarith
  set K := (q / s) ^ q with hKdef
  have hK : 0 ≤ K := Real.rpow_nonneg (div_nonneg hq0.le hs.le) _
  have hB : 0 ≤ Cm + K * (2 * Real.exp 1) := by positivity
  refine ⟨h₀, C + ((d : ℝ) + 1) * (Cm + K * (2 * Real.exp 1)), hh₀, by positivity, ?_⟩
  intro V _ _ H _ hdeg lam hlam D w hw hG T t h ht hbox z
  have hb : ∀ v, 0 ≤ actObs lam D t h v := fun v => mul_nonneg (hlam v).1 (Real.exp_pos _).le
  set b := actObs lam D t h with hbdef
  have hord : SCGen.IsSlotOrder H (fun (T : Finset V) (v : V) => ((T.erase v).filter (H.Adj v)).toList) :=
    SCGen.isSlotOrder_canon
  set ord : Finset V → V → List V := fun T v => ((T.erase v).filter (H.Adj v)).toList with hord_def
  have hGC : ∀ x, ∑ y, greenFn H d x y * w y ≤ C := fun x => (hG x).trans (le_max_left _ _)
  by_cases hzT : z ∈ T
  swap
  · have h0 : ∀ i, inflObs H b T z i = 0 := fun i => by simp [inflObs, hzT]
    simp only [h0, abs_zero, mul_zero, sum_const_zero]
    positivity
  -- the positive majorant at a child of the root
  set X : Finset V × V → V → ℝ := fun p i =>
    ((SCGen.opaths ord p.1 p.2 i).map (fun Γ => (Γ.map (fun q => hcOcc H b q.1 q.2)).prod)).sum
    with hXdef
  have hX0 : ∀ p i, 0 ≤ X p i := fun p i =>
    List.sum_nonneg fun x hx => by
      obtain ⟨Γ, -, rfl⟩ := List.mem_map.1 hx
      exact List.prod_nonneg fun y hy => by
        obtain ⟨r, -, rfl⟩ := List.mem_map.1 hy
        exact (o4_first_hcOcc_mem H hb r.1 r.2).1
  -- per-child bound
  have hkid : ∀ p ∈ SCGen.kids (T.erase z) (ord T z),
      hcOcc H b p.1 p.2 * ∑ i, w i * X p i ≤ Cm + K * (2 * Real.exp 1) := by
    intro p hp
    obtain ⟨hroot, -, hlen⟩ := o4_first_kid hord hdeg hp
    have hslots : ∀ i, X p i = ∑ n ∈ range (p.1.card + 1), ∑ f : Fin n → Fin d,
        (if opHit ord p.1 p.2 (List.ofFn f) i then
          ∏ m ∈ range n, opOcc H b ord p.1 p.2 ((List.ofFn f).take (m + 1)) else 0) :=
      fun i => H_o4_slots H hdeg b hb ord hord p.1 p.2 hroot hlen i
    have hsum : ∑ i, w i * X p i = ∑ n ∈ range (p.1.card + 1), ∑ f : Fin n → Fin d,
        opVal w ord p.1 p.2 (List.ofFn f) *
          ∏ m ∈ range n, opOcc H b ord p.1 p.2 ((List.ofFn f).take (m + 1)) := by
      simp_rw [hslots, mul_sum]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun n _ => ?_
      rw [Finset.sum_comm]
      refine sum_congr rfl fun f _ => ?_
      exact o4_first_sum_hit w ord p.1 p.2 (List.ofFn f) _
    rw [hsum]
    obtain ⟨hc1, -⟩ := hcore H hdeg lam hlam D w hw hG ord hord p.1 t h ht hbox p.2 hroot hlen
    have hkh := H_o4_khas d (by omega) (opVal w ord p.1 p.2) C s
      (o4_first_opVal_nonneg hw ord p.1 p.2) hs.le hsC
      (o4_first_khas_hyp H_o4_inj H hord hw hC0.le hGC p.1 p.2) (p.1.card + 1)
    exact o4_first_kid_bound H hb hd0 ord hw p.1 p.2 (p.1.card + 1) hK
      (fun M x hM hx => o4_first_young ha1 hs hM hx) (hc1 _) hkh
  -- per-vertex bound
  have hvert : ∀ i, w i * |inflObs H b T z i| ≤ (if i = z then w i else 0) +
      ((SCGen.kids (T.erase z) (ord T z)).map
        (fun p => hcOcc H b p.1 p.2 * (w i * X p i))).sum := by
    intro i
    have hrest : 0 ≤ ((SCGen.kids (T.erase z) (ord T z)).map
        (fun p => hcOcc H b p.1 p.2 * (w i * X p i))).sum :=
      List.sum_nonneg fun x hx => by
        obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
        exact mul_nonneg (o4_first_hcOcc_mem H hb p.1 p.2).1 (mul_nonneg (hw i) (hX0 p i))
    by_cases hiz : i = z
    · subst hiz
      rw [if_pos rfl]
      have hval : inflObs H b T i i = 1 - hcOcc H b T i := by simp [inflObs, hzT]
      have hm := o4_first_hcOcc_mem H hb T i
      rw [hval, abs_of_nonneg (by linarith)]
      nlinarith [hw i]
    · rw [if_neg hiz, zero_add]
      have hpin := ((H_o4_pin H b hb T z i).2 ord hord hzT)
      have hm := o4_first_hcOcc_mem H hb T z
      have habs : |inflObs H b T z i| ≤ ((SCGen.kids (T.erase z) (ord T z)).map
          (fun p => hcOcc H b p.1 p.2 * X p i)).sum := by
        rw [hpin, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - hcOcc H b T z)]
        have h1 : |((SCGen.opaths ord T z i).map (SCGen.opathW H b)).sum| ≤
            ((SCGen.opaths ord T z i).map
              (fun Γ => (Γ.map (fun q => hcOcc H b q.1 q.2)).prod)).sum := by
          refine (o4_first_abs_sum _ _).trans (le_of_eq ?_)
          congr 1
          exact List.map_congr_left fun Γ _ => o4_first_abs_opathW H hb Γ
        rw [o4_first_root_split b hord hzT hiz] at h1
        have h2 : 0 ≤ |((SCGen.opaths ord T z i).map (SCGen.opathW H b)).sum| := abs_nonneg _
        calc (1 - hcOcc H b T z) * |((SCGen.opaths ord T z i).map (SCGen.opathW H b)).sum|
            ≤ 1 * |((SCGen.opaths ord T z i).map (SCGen.opathW H b)).sum| :=
              mul_le_mul_of_nonneg_right (by linarith) h2
          _ ≤ _ := by rw [one_mul]; exact h1
      calc w i * |inflObs H b T z i|
          ≤ w i * ((SCGen.kids (T.erase z) (ord T z)).map
              (fun p => hcOcc H b p.1 p.2 * X p i)).sum := mul_le_mul_of_nonneg_left habs (hw i)
        _ = _ := by
          rw [← List.sum_map_mul_left]
          congr 1
          exact List.map_congr_left fun p _ => by ring
  -- sum over the vertices
  have hwz : w z ≤ C := by
    have h1 := one_le_greenFn_self H d z
    have h2 : greenFn H d z z * w z ≤ ∑ y, greenFn H d z y * w y :=
      single_le_sum (f := fun y => greenFn H d z y * w y)
        (fun y _ => mul_nonneg (greenFn_nonneg H d z y) (hw y)) (mem_univ z)
    nlinarith [hw z, hGC z]
  calc ∑ i, w i * |inflObs H b T z i|
      ≤ ∑ i, ((if i = z then w i else 0) + ((SCGen.kids (T.erase z) (ord T z)).map
          (fun p => hcOcc H b p.1 p.2 * (w i * X p i))).sum) := sum_le_sum fun i _ => hvert i
    _ = w z + ((SCGen.kids (T.erase z) (ord T z)).map
          (fun p => hcOcc H b p.1 p.2 * ∑ i, w i * X p i)).sum := by
        rw [sum_add_distrib, Finset.sum_ite_eq' univ z w, if_pos (mem_univ z),
          o4_first_sum_list]
        congr 2
        refine List.map_congr_left fun p _ => ?_
        rw [mul_sum]
    _ ≤ C + ((d : ℝ) + 1) * (Cm + K * (2 * Real.exp 1)) := by
        refine add_le_add hwz ?_
        refine (List.sum_le_card_nsmul _ (Cm + K * (2 * Real.exp 1)) fun x hx => ?_).trans ?_
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
          exact hkid p hp
        · rw [List.length_map, nsmul_eq_mul]
          have hl := o4_first_kids_len hord hdeg T z
          have hl' : ((SCGen.kids (T.erase z) (ord T z)).length : ℝ) ≤ (d : ℝ) + 1 := by
            exact_mod_cast hl
          exact mul_le_mul_of_nonneg_right hl' hB

/-- The node theorem under the name requested by the prover task (same type as `N.o4_first`). -/
theorem o4_first_proof (H_o4_pin : O4PinStmt) (H_o4_slots : O4SlotsStmt)
    (H_o4_core : O4CoreStmt) (H_o4_khas : O4KhasStmt) (H_o4_inj : O4InjStmt) : O4FirstStmt :=
  o4_first H_o4_pin H_o4_slots H_o4_core H_o4_khas H_o4_inj

end CritFPTAS.SCObs.N
