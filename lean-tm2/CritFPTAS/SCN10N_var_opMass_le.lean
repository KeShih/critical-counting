import CritFPTAS.SCN10Defs

/-!
# SCN10 node proof: `var_opMass_le`

Proves the frozen node `SCN10Nodes.var_opMass_le` (`proof/levels.md:133`,
`SCN10Nodes.lean:624-630`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCN10

open Finset CritFPTAS.SCClock

section Static

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Padding a short list by zeros (sum counterpart of `SCGen.prod_fin_pad`). -/
private theorem sum_fin_pad {α : Type*} (g : α → ℝ) (L : List α) {k : ℕ} (hk : L.length ≤ k) :
    ∑ i : Fin k, ((L[(i : ℕ)]?).map g).getD 0 = (L.map g).sum := by
  induction L generalizing k with
  | nil => simp
  | cons a L ih =>
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getElem?_cons_zero, Fin.val_succ, List.getElem?_cons_succ,
      List.map_cons, List.sum_cons]
    rw [ih (by simp at hk; omega)]
    rfl

private theorem sum_list_comm {α β : Type*} (B : Finset β) (L : List α) (g : α → β → ℝ) :
    ∑ z ∈ B, (L.map (fun c => g c z)).sum = (L.map (fun c => ∑ z ∈ B, g c z)).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [List.map_cons, List.sum_cons, sum_add_distrib, ih]

private theorem list_map_sum_le {α : Type*} (L : List α) (f g : α → ℝ)
    (h : ∀ x ∈ L, f x ≤ g x) : (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem a hx))

private theorem list_map_sum_le_mul {α : Type*} (L : List α) (f : α → ℝ) (M : ℝ)
    (h : ∀ x ∈ L, f x ≤ M) : (L.map f).sum ≤ (L.length : ℝ) * M := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have h1 := h a List.mem_cons_self
    have h2 := ih fun x hx => h x (List.mem_cons_of_mem a hx)
    linarith

private theorem filter_flatMap_eq {α β : Type*} (L : List α) (f : α → List β) (p : β → Bool) :
    (L.flatMap f).filter p = L.flatMap (fun a => (f a).filter p) := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [List.flatMap_cons, List.filter_append, ih]

private theorem filter_map_cons_len {α : Type*} (L : List (List α)) (a : α) (l : ℕ) :
    (L.map (fun γ => a :: γ)).filter (fun Γ => Γ.length = l + 1) =
      (L.filter (fun γ => γ.length = l)).map (fun γ => a :: γ) := by
  induction L with
  | nil => rfl
  | cons γ L ih =>
    by_cases h : γ.length = l <;> simp [h, ih]

private theorem filter_map_cons_len_zero {α : Type*} (L : List (List α)) (a : α) :
    (L.map (fun γ => a :: γ)).filter (fun Γ => Γ.length = 0) = [] := by
  induction L with
  | nil => rfl
  | cons γ L _ => simp

/-- Angular level mass of the ordered-deletion tree below `(R, v)` with fuel `n` (`levels.md:133`). -/
private def angLevAux (G : SimpleGraph V) [DecidableRel G.Adj] (b : V → ℝ)
    (ord : Finset V → V → List V) : ℕ → Finset V → V → ℕ → ℝ
  | _, _, _, 0 => 1
  | 0, _, _, _ + 1 => 0
  | n + 1, R, v, l + 1 =>
    ((SCGen.kids (R.erase v) (ord R v)).map (fun p =>
      Real.sqrt (SCGen.occf G b R v * SCGen.occf G b p.1 p.2) *
        angLevAux G b ord n p.1 p.2 l)).sum

/-- Level-`l` ordered-path mass from `(R, v)` to targets in `Y` with fuel `n`. -/
private def pathMass (G : SimpleGraph V) [DecidableRel G.Adj] (b : V → ℝ)
    (ord : Finset V → V → List V) (n : ℕ) (R : Finset V) (v : V) (l : ℕ) (Y : Finset V) : ℝ :=
  ∑ y ∈ Y, (((SCGen.opathsN ord n R v y).filter (fun Γ => Γ.length = l)).map
    (fun Γ => (Γ.map (fun q => SCGen.occf G b q.1 q.2)).prod)).sum

private theorem occ_vac {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) {R : Finset V} {v : V} (hv : v ∈ R) :
    SCGen.occf G b R v = 1 - SCGen.vacf G b R v := by
  have hR : SCGen.Zf G b R ≠ 0 := (lt_of_lt_of_le one_pos (SCGen.one_le_Zf (G := G) hb R)).ne'
  rw [SCGen.occf_self (G := G) b hv, SCGen.vacf]
  have h := SCGen.Zf_delete (G := G) b hv
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hR]
  linarith

private theorem occ_bounds_unit {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (R : Finset V) (v : V) :
    0 ≤ SCGen.occf G b R v ∧ SCGen.occf G b R v ≤ 1 := by
  by_cases hv : v ∈ R
  · rw [SCGen.occf_self (G := G) b hv]
    have hdel := SCGen.Zf_delete (G := G) b hv
    have h1 : 0 < SCGen.Zf G b (R.erase v) :=
      lt_of_lt_of_le one_pos (SCGen.one_le_Zf (G := G) hb _)
    have h2 : 0 < SCGen.Zf G b (delN G R v) :=
      lt_of_lt_of_le one_pos (SCGen.one_le_Zf (G := G) hb _)
    have h3 : 0 ≤ b v * SCGen.Zf G b (delN G R v) := mul_nonneg (hb v) h2.le
    have hR : 0 < SCGen.Zf G b R := by linarith
    exact ⟨div_nonneg h3 hR.le, (div_le_one hR).2 (by linarith)⟩
  · rw [SCGen.occf_of_notMem b hv]
    exact ⟨le_rfl, zero_le_one⟩

private theorem occ_bounds {lam : ℝ} {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (hbl : ∀ v, b v ≤ lam)
    (R : Finset V) (v : V) :
    0 ≤ SCGen.occf G b R v ∧ SCGen.occf G b R v ≤ lam / (1 + lam) := by
  have hlam : 0 ≤ lam := (hb v).trans (hbl v)
  by_cases hv : v ∈ R
  · rw [occ_vac hb hv]
    have hvb := SCGen.vacf_bounds (G := G) hb hbl R v
    have e : lam / (1 + lam) = 1 - 1 / (1 + lam) := by field_simp; ring
    exact ⟨by linarith [hvb.2], by rw [e]; linarith [hvb.1]⟩
  · rw [SCGen.occf_of_notMem b hv]
    exact ⟨le_rfl, by positivity⟩

/-- Expresses `occf G b R v` via `parentOcc` of its padded child occupancies. -/
private theorem occ_eq_parentOcc {d : ℕ} {lam : ℝ} {b : V → ℝ} (hb : ∀ v, 0 ≤ b v)
    (hbl : ∀ v, b v ≤ lam) {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder G ord)
    {R : Finset V} {v : V} (hv : v ∈ R)
    (hlen : (SCGen.kids (R.erase v) (ord R v)).length ≤ d) :
    SCGen.occf G b R v = parentOcc (b v) (fun i : Fin d =>
      (((SCGen.kids (R.erase v) (ord R v))[(i : ℕ)]?).map
        (fun c => SCGen.occf G b c.1 c.2)).getD 0) := by
  set L := SCGen.kids (R.erase v) (ord R v) with hL
  have hlam : 0 ≤ lam := (hb v).trans (hbl v)
  have hZpos : ∀ S : Finset V, 0 < SCGen.Zf G b S := fun S =>
    lt_of_lt_of_le one_pos (SCGen.one_le_Zf (G := G) hb S)
  have hZ : ∀ S ⊆ R, SCGen.Zf G b S ≠ 0 := fun S _ => (hZpos S).ne'
  have hprod := SCGen.vacf_kids_prod (G := G) b (ord R v)
    (SCGen.sdiff_ord_eq_delN hord R v) hZ
  have hdel := SCGen.Zf_delete (G := G) b hv
  have hocc := SCGen.occf_self (G := G) b hv
  have hmemL : ∀ c ∈ L, c.2 ∈ c.1 := fun c hc =>
    SCGen.kids_root_mem (fun x hx => by
      have h := ((hord R v).2 x).1 hx
      exact mem_erase.2 ⟨h.2.1, h.1⟩) (hord R v).1 hc
  have hpad : ∏ i : Fin d, (1 - (((L[(i : ℕ)]?).map (fun c => SCGen.occf G b c.1 c.2)).getD 0)) =
      (L.map (fun c => SCGen.vacf G b c.1 c.2)).prod := by
    rw [← SCGen.prod_fin_pad (fun c : Finset V × V => SCGen.vacf G b c.1 c.2) L hlen]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases h : L[(i : ℕ)]? with
    | none => simp
    | some c =>
      simp only [Option.map_some, Option.getD_some]
      rw [occ_vac hb (hmemL c (List.mem_of_getElem? h))]
      ring
  set PP := (L.map (fun c => SCGen.vacf G b c.1 c.2)).prod with hPP
  have hPPpos : 0 < PP := by
    apply List.prod_pos
    intro x hx
    obtain ⟨c, _, rfl⟩ := List.mem_map.1 hx
    have := (SCGen.vacf_bounds (G := G) hb hbl c.1 c.2).1
    exact lt_of_lt_of_le (by positivity) this
  unfold parentOcc
  rw [Finset.prod_inv_distrib, hpad, hocc, hdel, hprod]
  have hZe := hZpos (R.erase v)
  have hbv := hb v
  have h1 : 0 < PP⁻¹ + b v := by have := inv_pos.2 hPPpos; linarith
  have h2 : 0 < SCGen.Zf G b (R.erase v) + b v * (SCGen.Zf G b (R.erase v) * PP) := by positivity
  rw [div_eq_div_iff h2.ne' h1.ne']
  field_simp

/-- One-row angular contraction with activity deficit `s/2` (`levels.md:133`, via `SCAng.c5_activity_deficit`). -/
private theorem row_sqrt_le {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s) {b : V → ℝ}
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d * Real.exp (-(s / 2)))
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder G ord) {R : Finset V} {v : V}
    (hv : v ∈ R) (hlen : (ord R v).length ≤ d) :
    ((SCGen.kids (R.erase v) (ord R v)).map (fun p =>
        Real.sqrt (SCGen.occf G b R v * SCGen.occf G b p.1 p.2))).sum ≤
      Real.exp (-(SCAng.scH d * (s / 2))) := by
  have hlc : 0 < lamc d := lamc_pos hd
  have hexp_le1 : Real.exp (-(s / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hb0 : ∀ u, 0 ≤ b u := fun u => (hb u).1
  have hbl : ∀ u, b u ≤ lamc d := fun u =>
    le_trans (hb u).2 (mul_le_of_le_one_right hlc.le hexp_le1)
  set L := SCGen.kids (R.erase v) (ord R v) with hL
  have hLlen : L.length ≤ d := by rw [hL, SCGen.length_kids]; exact hlen
  set pv : Fin d → ℝ := fun i => ((L[(i : ℕ)]?).map (fun c => SCGen.occf G b c.1 c.2)).getD 0
    with hpv
  have hP : SCGen.occf G b R v = parentOcc (b v) pv := occ_eq_parentOcc hb0 hbl hord hv hLlen
  set pbar : ℝ := lamc d / (1 + lamc d) with hpbar
  have hpbar0 : 0 ≤ pbar := by positivity
  have hpbar1 : pbar < 1 := by rw [hpbar, div_lt_one (by linarith)]; linarith
  have hpv0 : ∀ i, 0 ≤ pv i := fun i => by
    simp only [hpv]
    cases h : L[(i : ℕ)]? with
    | none => simp
    | some c => simpa using (occ_bounds hb0 hbl c.1 c.2).1
  have hpv1 : ∀ i, pv i ≤ pbar := fun i => by
    simp only [hpv]
    cases h : L[(i : ℕ)]? with
    | none => simpa using hpbar0
    | some c => simpa using (occ_bounds hb0 hbl c.1 c.2).2
  set lam' : ℝ := b v * Real.exp (s / 2) with hlam'
  have hlam'0 : 0 ≤ lam' := mul_nonneg (hb0 v) (Real.exp_pos _).le
  have hlam'le : lam' ≤ lamc d := by
    calc lam' = b v * Real.exp (s / 2) := rfl
      _ ≤ (lamc d * Real.exp (-(s / 2))) * Real.exp (s / 2) :=
          mul_le_mul_of_nonneg_right (hb v).2 (Real.exp_pos _).le
      _ = lamc d * (Real.exp (-(s / 2)) * Real.exp (s / 2)) := by ring
      _ = lamc d := by rw [← Real.exp_add]; simp
  have hbv_eq : lam' * Real.exp (-(s / 2)) = b v := by
    rw [hlam', mul_assoc, ← Real.exp_add]; simp
  obtain ⟨δ, hδ, hc5⟩ := SCAng.c5_activity_deficit hd hpbar0 hpbar1
  have hrow := hc5 1 zero_lt_one (by linarith) lam' (s / 2) hlam'0 hlam'le (by linarith) pv hpv0 hpv1
  rw [hbv_eq, one_mul] at hrow
  have hd_ne : (d : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hrm : SCAng.rowMean 1 (SCAng.angW d (b v) pv) =
      (L.map (fun p => Real.sqrt (SCGen.occf G b R v * SCGen.occf G b p.1 p.2))).sum := by
    unfold SCAng.rowMean SCAng.angW
    simp_rw [Real.rpow_one, ← mul_sum]
    rw [inv_mul_cancel_left₀ hd_ne, ← sum_fin_pad _ L hLlen]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hP]
    simp only [hpv]
    cases h : L[(i : ℕ)]? with
    | none => simp
    | some c => simp
  rwa [hrm] at hrow

/-- Below any non-root node (one neighbour absent), the angular level mass decays as `e^{-h(s/2)l}` (`levels.md:133`). -/
private theorem angLev_nonroot_le {d : ℕ} (hd : 2 ≤ d) [Fintype V]
    (hdeg : ∀ v, G.degree v ≤ d + 1) {s : ℝ} (hs : 0 < s) {b : V → ℝ}
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d * Real.exp (-(s / 2)))
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder G ord) :
    ∀ (n : ℕ) (R : Finset V) (v : V), v ∈ R → (∃ w, G.Adj v w ∧ w ∉ R) → ∀ l : ℕ,
      angLevAux G b ord n R v l ≤ Real.exp (-(SCAng.scH d * (s / 2) * (l : ℝ))) := by
  intro n
  induction n with
  | zero =>
    intro R v _ _ l
    cases l with
    | zero => simp [angLevAux]
    | succ l => exact (Real.exp_pos _).le
  | succ n ih =>
    intro R v hv hw l
    cases l with
    | zero => simp [angLevAux]
    | succ l =>
      obtain ⟨w, hvw, hwR⟩ := hw
      have hlen : (ord R v).length ≤ d := by
        rw [← List.toFinset_card_of_nodup (hord R v).1]
        have hs : (ord R v).toFinset ⊆ (G.neighborFinset v).erase w := by
          intro u hu
          rw [List.mem_toFinset, (hord R v).2 u] at hu
          exact mem_erase.2 ⟨fun h => hwR (h ▸ hu.1), (G.mem_neighborFinset _ _).2 hu.2.2⟩
        have hc := card_le_card hs
        rw [card_erase_of_mem ((G.mem_neighborFinset _ _).2 hvw),
          G.card_neighborFinset_eq_degree] at hc
        have := hdeg v
        omega
      have hkids_le :
          angLevAux G b ord (n + 1) R v (l + 1) ≤
            ((SCGen.kids (R.erase v) (ord R v)).map (fun p =>
                Real.sqrt (SCGen.occf G b R v * SCGen.occf G b p.1 p.2))).sum *
              Real.exp (-(SCAng.scH d * (s / 2) * (l : ℝ))) := by
        rw [angLevAux, mul_comm, ← List.sum_map_mul_left]
        refine list_map_sum_le _ _ _ fun p hp => ?_
        obtain ⟨hsub, hmem⟩ := SCGen.mem_kids hp
        have hp_root : p.2 ∈ p.1 := SCGen.kids_root_mem (fun u hu => by
            have h := ((hord R v).2 u).1 hu
            exact mem_erase.2 ⟨h.2.1, h.1⟩) (hord R v).1 hp
        have hp_adj : G.Adj p.2 v := (((hord R v).2 p.2).1 hmem).2.2.symm
        have hp_not : v ∉ p.1 := fun h => (mem_erase.1 (hsub h)).1 rfl
        have hih := ih p.1 p.2 hp_root ⟨v, hp_adj, hp_not⟩ l
        rw [mul_comm (Real.exp _)]
        exact mul_le_mul_of_nonneg_left hih (Real.sqrt_nonneg _)
      have hrow := row_sqrt_le hd hs hb hord hv hlen
      calc angLevAux G b ord (n + 1) R v (l + 1)
          ≤ ((SCGen.kids (R.erase v) (ord R v)).map (fun p =>
                Real.sqrt (SCGen.occf G b R v * SCGen.occf G b p.1 p.2))).sum *
              Real.exp (-(SCAng.scH d * (s / 2) * (l : ℝ))) := hkids_le
        _ ≤ Real.exp (-(SCAng.scH d * (s / 2))) *
              Real.exp (-(SCAng.scH d * (s / 2) * (l : ℝ))) :=
            mul_le_mul_of_nonneg_right hrow (Real.exp_pos _).le
        _ = Real.exp (-(SCAng.scH d * (s / 2) * ((l + 1 : ℕ) : ℝ))) := by
            rw [← Real.exp_add]; congr 1; push_cast; ring

private theorem pathMass_nonneg {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (ord : Finset V → V → List V)
    (n : ℕ) (R : Finset V) (v : V) (l : ℕ) (Y : Finset V) :
    0 ≤ pathMass G b ord n R v l Y := by
  unfold pathMass
  refine sum_nonneg fun y _ => List.sum_nonneg fun x hx => ?_
  obtain ⟨Γ, _, rfl⟩ := List.mem_map.1 hx
  refine List.prod_nonneg fun r hr => ?_
  obtain ⟨q, _, rfl⟩ := List.mem_map.1 hr
  exact (occ_bounds_unit hb q.1 q.2).1

/-- Domination of the square-root weighted ordered-path level mass by `angLevAux` (`levels.md:133`). -/
private theorem sqrt_mul_pathMass_le_angLev {b : V → ℝ} (hb : ∀ v, 0 ≤ b v)
    (ord : Finset V → V → List V) :
    ∀ (n : ℕ) (R : Finset V) (v : V) (l : ℕ) (Y : Finset V),
      Real.sqrt (SCGen.occf G b R v) * pathMass G b ord n R v l Y ≤
        angLevAux G b ord n R v l := by
  intro n
  induction n with
  | zero =>
    intro R v l Y
    have hpm : pathMass G b ord 0 R v l Y = 0 := by simp [pathMass, SCGen.opathsN]
    rw [hpm, mul_zero]
    cases l <;> simp [angLevAux]
  | succ n ih =>
    intro R v l Y
    cases l with
    | zero =>
      have hterm : ∀ y ∈ Y,
          (((SCGen.opathsN ord (n + 1) R v y).filter (fun Γ => Γ.length = 0)).map
            (fun Γ => (Γ.map (fun q => SCGen.occf G b q.1 q.2)).prod)).sum =
            if v = y then 1 else 0 := by
        intro y _
        by_cases hvy : v = y
        · rw [SCGen.opathsN, if_pos hvy, if_pos hvy]; simp
        · rw [SCGen.opathsN, if_neg hvy, if_neg hvy, filter_flatMap_eq]
          have hnil : ((SCGen.kids (R.erase v) (ord R v)).flatMap (fun p =>
              ((SCGen.opathsN ord n p.1 p.2 y).map (fun γ => p :: γ)).filter
                (fun Γ => Γ.length = 0))) = [] := by
            rw [List.flatMap_eq_nil_iff]
            intro p _
            exact filter_map_cons_len_zero _ p
          rw [hnil]; simp
      have hpm_le : pathMass G b ord (n + 1) R v 0 Y ≤ 1 := by
        unfold pathMass
        rw [sum_congr rfl hterm, sum_ite_eq]
        split_ifs <;> norm_num
      have hsqrt_le : Real.sqrt (SCGen.occf G b R v) ≤ 1 := by
        calc Real.sqrt (SCGen.occf G b R v) ≤ Real.sqrt 1 :=
              Real.sqrt_le_sqrt (occ_bounds_unit hb R v).2
          _ = 1 := Real.sqrt_one
      have hpm0 : 0 ≤ pathMass G b ord (n + 1) R v 0 Y := pathMass_nonneg hb ord (n + 1) R v 0 Y
      simp only [angLevAux]
      calc Real.sqrt (SCGen.occf G b R v) * pathMass G b ord (n + 1) R v 0 Y
          ≤ 1 * 1 := mul_le_mul hsqrt_le hpm_le hpm0 zero_le_one
        _ = 1 := one_mul 1
    | succ l =>
      have hv_zero :
          (((SCGen.opathsN ord (n + 1) R v v).filter (fun Γ => Γ.length = l + 1)).map
            (fun Γ => (Γ.map (fun q => SCGen.occf G b q.1 q.2)).prod)).sum = 0 := by
        rw [SCGen.opathsN, if_pos rfl]; simp
      have herase : pathMass G b ord (n + 1) R v (l + 1) Y =
          pathMass G b ord (n + 1) R v (l + 1) (Y.erase v) := by
        unfold pathMass
        by_cases hvY : v ∈ Y
        · rw [← add_sum_erase Y _ hvY, hv_zero, zero_add]
        · rw [erase_eq_of_notMem hvY]
      rw [herase]
      have hstep : ∀ y ∈ Y.erase v,
          (((SCGen.opathsN ord (n + 1) R v y).filter (fun Γ => Γ.length = l + 1)).map
            (fun Γ => (Γ.map (fun q => SCGen.occf G b q.1 q.2)).prod)).sum =
            ((SCGen.kids (R.erase v) (ord R v)).map (fun p =>
              SCGen.occf G b p.1 p.2 *
                (((SCGen.opathsN ord n p.1 p.2 y).filter (fun γ => γ.length = l)).map
                  (fun γ => (γ.map (fun q => SCGen.occf G b q.1 q.2)).prod)).sum)).sum := by
        intro y hy
        have hvy : v ≠ y := (mem_erase.1 hy).1.symm
        rw [SCGen.opathsN, if_neg hvy, filter_flatMap_eq, SCGen.sum_map_flatMap]
        congr 1
        refine List.map_congr_left fun p _ => ?_
        rw [filter_map_cons_len, List.map_map, ← List.sum_map_mul_left]
        simp only [Function.comp_def, List.map_cons, List.prod_cons]
      have hexp : Real.sqrt (SCGen.occf G b R v) * pathMass G b ord (n + 1) R v (l + 1) (Y.erase v) =
          ((SCGen.kids (R.erase v) (ord R v)).map (fun p =>
            Real.sqrt (SCGen.occf G b R v * SCGen.occf G b p.1 p.2) *
              (Real.sqrt (SCGen.occf G b p.1 p.2) *
                pathMass G b ord n p.1 p.2 l (Y.erase v)))).sum := by
        unfold pathMass
        rw [sum_congr rfl hstep, sum_list_comm, ← List.sum_map_mul_left]
        congr 1
        refine List.map_congr_left fun p _ => ?_
        rw [← mul_sum, ← mul_assoc, ← mul_assoc]
        congr 1
        have hpv0 : 0 ≤ SCGen.occf G b R v := (occ_bounds_unit hb R v).1
        have hpc0 : 0 ≤ SCGen.occf G b p.1 p.2 := (occ_bounds_unit hb p.1 p.2).1
        rw [Real.sqrt_mul hpv0, mul_assoc, Real.mul_self_sqrt hpc0]
      rw [hexp, angLevAux]
      refine list_map_sum_le _ _ _ fun p _ => ?_
      exact mul_le_mul_of_nonneg_left (ih p.1 p.2 l (Y.erase v)) (Real.sqrt_nonneg _)

/-- **ROW-CONTRACT** (`levels.md:133`, `SCN10Nodes.lean:624-630`): variance-weighted level-`l` mass
contracts as `(d+1) e^{-h (s/2)(l-1)}`. -/
theorem var_opMass_le_proof {d : ℕ} (hd : 2 ≤ d) [Fintype V] (hdeg : ∀ v, G.degree v ≤ d + 1)
    {s : ℝ} (hs : 0 < s) {b : V → ℝ} (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d * Real.exp (-(s / 2)))
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder G ord) {T : Finset V} {x : V}
    (hx : x ∈ T) (l : ℕ) :
    SCGen.varf G b T x * opMass G b ord T x l ≤
      ((d : ℝ) + 1) * Real.exp (-(SCAng.scH d * (s / 2) * ((l - 1 : ℕ) : ℝ))) := by
  have _ := hx
  have hb0 : ∀ v, 0 ≤ b v := fun v => (hb v).1
  have hpx := occ_bounds_unit (G := G) hb0 T x
  have hvar_le : SCGen.varf G b T x ≤ Real.sqrt (SCGen.occf G b T x) := by
    unfold SCGen.varf
    have hsq1 : Real.sqrt (SCGen.occf G b T x) ≤ 1 := by
      calc Real.sqrt (SCGen.occf G b T x) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hpx.2
        _ = 1 := Real.sqrt_one
    have hle_sqrt : SCGen.occf G b T x ≤ Real.sqrt (SCGen.occf G b T x) := by
      have h0 : 0 ≤ Real.sqrt (SCGen.occf G b T x) := Real.sqrt_nonneg _
      calc SCGen.occf G b T x = Real.sqrt (SCGen.occf G b T x) * Real.sqrt (SCGen.occf G b T x) :=
            (Real.mul_self_sqrt hpx.1).symm
        _ ≤ Real.sqrt (SCGen.occf G b T x) * 1 := mul_le_mul_of_nonneg_left hsq1 h0
        _ = Real.sqrt (SCGen.occf G b T x) := mul_one _
    nlinarith [sq_nonneg (SCGen.occf G b T x)]
  have hop_eq : opMass G b ord T x l = pathMass G b ord (T.card + 1) T x l T := rfl
  have hop0 : 0 ≤ opMass G b ord T x l := hop_eq ▸ pathMass_nonneg hb0 ord (T.card + 1) T x l T
  have hdom : SCGen.varf G b T x * opMass G b ord T x l ≤
      angLevAux G b ord (T.card + 1) T x l := by
    calc SCGen.varf G b T x * opMass G b ord T x l
        ≤ Real.sqrt (SCGen.occf G b T x) * opMass G b ord T x l :=
          mul_le_mul_of_nonneg_right hvar_le hop0
      _ ≤ angLevAux G b ord (T.card + 1) T x l :=
          hop_eq ▸ sqrt_mul_pathMass_le_angLev hb0 ord (T.card + 1) T x l T
  refine le_trans hdom ?_
  cases l with
  | zero =>
    simp only [angLevAux, Nat.zero_sub, Nat.cast_zero, mul_zero, neg_zero, Real.exp_zero, mul_one]
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  | succ l =>
    have hsub : ((l + 1 - 1 : ℕ) : ℝ) = (l : ℝ) := by simp
    rw [hsub, angLevAux]
    set M : ℝ := Real.exp (-(SCAng.scH d * (s / 2) * (l : ℝ))) with hM
    have hMpos : 0 < M := Real.exp_pos _
    have hterm : ∀ p ∈ SCGen.kids (T.erase x) (ord T x),
        Real.sqrt (SCGen.occf G b T x * SCGen.occf G b p.1 p.2) *
          angLevAux G b ord T.card p.1 p.2 l ≤ M := by
      intro p hp
      obtain ⟨hsubp, hmemp⟩ := SCGen.mem_kids hp
      have hp_root : p.2 ∈ p.1 := SCGen.kids_root_mem (fun u hu => by
          have h := ((hord T x).2 u).1 hu
          exact mem_erase.2 ⟨h.2.1, h.1⟩) (hord T x).1 hp
      have hp_adj : G.Adj p.2 x := (((hord T x).2 p.2).1 hmemp).2.2.symm
      have hp_not : x ∉ p.1 := fun h => (mem_erase.1 (hsubp h)).1 rfl
      have hchild : angLevAux G b ord T.card p.1 p.2 l ≤ M :=
        angLev_nonroot_le hd hdeg hs hb hord T.card p.1 p.2 hp_root ⟨x, hp_adj, hp_not⟩ l
      have hp2 := occ_bounds_unit (G := G) hb0 p.1 p.2
      have hprod1 : SCGen.occf G b T x * SCGen.occf G b p.1 p.2 ≤ 1 := by
        calc SCGen.occf G b T x * SCGen.occf G b p.1 p.2 ≤ 1 * 1 :=
              mul_le_mul hpx.2 hp2.2 hp2.1 zero_le_one
          _ = 1 := one_mul 1
      have hsq1 : Real.sqrt (SCGen.occf G b T x * SCGen.occf G b p.1 p.2) ≤ 1 := by
        calc Real.sqrt (SCGen.occf G b T x * SCGen.occf G b p.1 p.2) ≤ Real.sqrt 1 :=
              Real.sqrt_le_sqrt hprod1
          _ = 1 := Real.sqrt_one
      calc Real.sqrt (SCGen.occf G b T x * SCGen.occf G b p.1 p.2) *
              angLevAux G b ord T.card p.1 p.2 l
          ≤ Real.sqrt (SCGen.occf G b T x * SCGen.occf G b p.1 p.2) * M :=
            mul_le_mul_of_nonneg_left hchild (Real.sqrt_nonneg _)
        _ ≤ 1 * M := mul_le_mul_of_nonneg_right hsq1 hMpos.le
        _ = M := one_mul M
    have hlen_root : (SCGen.kids (T.erase x) (ord T x)).length ≤ d + 1 := by
      rw [SCGen.length_kids, ← List.toFinset_card_of_nodup (hord T x).1]
      have hs : (ord T x).toFinset ⊆ G.neighborFinset x := by
        intro u hu
        rw [List.mem_toFinset, (hord T x).2 u] at hu
        exact (G.mem_neighborFinset _ _).2 hu.2.2
      have hc := card_le_card hs
      rw [G.card_neighborFinset_eq_degree] at hc
      exact hc.trans (hdeg x)
    have hlenR : ((SCGen.kids (T.erase x) (ord T x)).length : ℝ) ≤ (d : ℝ) + 1 := by
      exact_mod_cast hlen_root
    calc ((SCGen.kids (T.erase x) (ord T x)).map (fun p =>
            Real.sqrt (SCGen.occf G b T x * SCGen.occf G b p.1 p.2) *
              angLevAux G b ord T.card p.1 p.2 l)).sum
        ≤ ((SCGen.kids (T.erase x) (ord T x)).length : ℝ) * M :=
          list_map_sum_le_mul _ _ M hterm
      _ ≤ ((d : ℝ) + 1) * M := mul_le_mul_of_nonneg_right hlenR hMpos.le

end Static

end CritFPTAS.SCN10
