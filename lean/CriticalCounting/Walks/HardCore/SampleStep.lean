import CriticalCounting.Walks.HardCore.SampleAlgo
import CriticalCounting.Walks.HardCore.SampleFactor

/-!
# Walks/HardCore/SampleStep: one step of the sample (advance and compression)

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §3.1,
"Computing the sample" (`paper/critical-counting-walks.tex` l. 255 and l. 270):

> To advance, mix lists by the corresponding reverse transition probabilities and append the new
> dart. … Compress by Lemma 1.1, or keep the mixture unchanged when it has at most `M` terms.

> Each compression changes its integral by at most `√(J_0/M)` by Cauchy–Schwarz.

## Formalization

A list of items `L` acts on functions of prefixes by `Lsum L F = ∑_{(w, c) ∈ L} c F(w)`, and rows
by `Phi R F = ∑_rows Lsum`.  `RowInv P s0 R`: all weights are positive and every live prefix in
the row of `a` has current dart `a`.

* `Phi_advance`: advancing is exact on the level of functionals:
  `Phi (advance R) F = Phi R (w ↦ d⁻¹ ∑_k F(w·k))` for every `F` vanishing on dead words (missing
  moves produce dead words, which is why they may be discarded); `Phi_advance_one_le`: advancing
  does not increase the total mass; `rowInv_advance`.
* `compressRow` facts: length `≤ M` (`length_compressRow_le`), mass preserved
  (`mass_compressRow`), positivity and invariant (`rowInv_compressRow`), `unchanged ⇒ same list`
  (`compressRow_of_snd`).
* **`compress_err`** (Lemma 1.1 + Cauchy–Schwarz): if `g = √J₀ ⟪vec ·, u⟫` on the row with
  `‖u‖ ≤ 1`, then `|Lsum (compress L) g − Lsum L g| ≤ mass(L) √J₀/√M`.
* **`stepRows_err`**: the same for a whole step,
  `|Phi R' g − Phi (advance R) g| ≤ Phi (advance R) 1 · √J₀/√M`.

## Deviations

* The bound is stated with the actual mass of each row (the paper averages with "the exact current
  dart masses"; the row masses are these masses, but only `∑ masses ≤ 1` is used).
-/

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.HardCore

open Finset Real CriticalCounting
open scoped RealInnerProductSpace

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ}

namespace Sample

/-- The functional of a list of items. -/
noncomputable def Lsum {s : ℕ} (L : List (Item d s)) (F : Word d s → ℝ) : ℝ :=
  (L.map fun wc => (wc.2 : ℝ) * F wc.1).sum

/-- The functional of rows. -/
noncomputable def Phi {s : ℕ} (R : Rows V d s) (F : Word d s → ℝ) : ℝ :=
  (R.map fun bL => Lsum bL.2 F).sum

lemma Lsum_one {s : ℕ} (L : List (Item d s)) : Lsum L (fun _ => 1) = (mass L : ℝ) := by
  simp [Lsum, mass, Rat.cast_list_sum, List.map_map, Function.comp_def]

lemma Lsum_nonneg {s : ℕ} {L : List (Item d s)} (hL : ∀ wc ∈ L, 0 < wc.2) {F : Word d s → ℝ}
    (hF : ∀ w, 0 ≤ F w) : 0 ≤ Lsum L F := by
  unfold Lsum
  refine List.sum_nonneg fun x hx => ?_
  obtain ⟨wc, hwc, rfl⟩ := List.mem_map.mp hx
  exact mul_nonneg (by exact_mod_cast (hL wc hwc).le) (hF _)

lemma mass_pos {s : ℕ} {L : List (Item d s)} (hL : ∀ wc ∈ L, 0 < wc.2) (hne : L ≠ []) :
    0 < mass L := by
  obtain ⟨wc, L', rfl⟩ := List.exists_cons_of_ne_nil hne
  unfold mass
  rw [List.map_cons, List.sum_cons]
  have h1 := hL wc (by simp)
  have h2 : 0 ≤ (L'.map Prod.snd).sum :=
    List.sum_nonneg fun x hx => by
      obtain ⟨wc', hwc', rfl⟩ := List.mem_map.mp hx
      exact (hL wc' (by simp [hwc'])).le
  linarith

lemma sum_fin_map_list {α : Type*} (L : List α) (g : Fin d → α → ℝ) :
    ∑ k : Fin d, (L.map (g k)).sum = (L.map fun x => ∑ k : Fin d, g k x).sum := by
  induction L with
  | nil => simp
  | cons x L ih => simp [sum_add_distrib, ih]

lemma sum_map_eq_sum_fin {α : Type*} (L : List α) (f : α → ℝ) :
    (L.map f).sum = ∑ i : Fin L.length, f L[i] := (Fin.sum_univ_fun_getElem L f).symm

lemma list_sum_sub {α : Type*} (l : List α) (f g : α → ℝ) :
    (l.map f).sum - (l.map g).sum = (l.map fun x => f x - g x).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons]; rw [← ih]; ring

lemma list_abs_sum_le {α : Type*} (l : List α) (f : α → ℝ) :
    |(l.map f).sum| ≤ (l.map fun x => |f x|).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (abs_add_le _ _).trans (add_le_add_right ih _)

lemma inner_list_sum {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (l : List ι)
    (v : ι → E) (u : E) : ⟪(l.map v).sum, u⟫ = (l.map fun i => ⟪v i, u⟫).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [inner_add_left, ih]

variable (P : PortNumbering G d)

/-- Positive weights, and every live prefix in the row of `a` has current dart `a`. -/
def RowInv (s0 : HState V d) {s : ℕ} (R : Rows V d s) : Prop :=
  ∀ bL ∈ R, ∀ wc ∈ bL.2, 0 < wc.2 ∧ ∀ st, P.runF s0 s wc.1 = some st → (st.x, st.inc) = bL.1

/-! ### Advancing -/

lemma Phi_groupK {s : ℕ} (l : List (Dart V d × Item d s)) (F : Word d s → ℝ) :
    Phi (groupK l) F = (l.map fun p => (p.2.2 : ℝ) * F p.2.1).sum := by
  unfold Phi Lsum
  exact sum_groupK l (fun _ wc => (wc.2 : ℝ) * F wc.1)

/-- Advancing on the level of functionals (general form). -/
theorem Phi_advance_eq {s : ℕ} (R : Rows V d s) (F : Word d (s + 1) → ℝ) :
    Phi (advance P R) F = (R.map fun bL => (bL.2.map fun wc => (wc.2 : ℝ) *
      ((d : ℝ)⁻¹ * ∑ k : Fin d, (nomC P bL.1 k).elim 0 fun _ => F (Fin.snoc wc.1 k))).sum).sum := by
  unfold advance
  rw [Phi_groupK, advRaw, sum_map_flatMap]
  congr 1
  refine List.map_congr_left fun bL _ => ?_
  rw [sum_map_flatMap, sum_finRange]
  have e : ∀ k : Fin d, (((nomC P bL.1 k).elim ([] : List (Dart V d × Item d (s + 1))) fun b =>
        bL.2.map fun wc => (b, ((Fin.snoc wc.1 k : Word d (s + 1)), wc.2 / (d : ℚ)))).map
          fun p : Dart V d × Item d (s + 1) => (p.2.2 : ℝ) * F p.2.1).sum
      = (bL.2.map fun wc => (wc.2 : ℝ) *
          ((d : ℝ)⁻¹ * (nomC P bL.1 k).elim 0 fun _ => F (Fin.snoc wc.1 k))).sum := by
    intro k
    rcases nomC P bL.1 k with _ | b
    · simp
    · simp only [List.map_map, Option.elim_some]
      congr 1
      refine List.map_congr_left fun wc _ => ?_
      simp only [Function.comp]
      push_cast
      ring
  rw [sum_congr rfl fun k _ => e k, sum_fin_map_list]
  congr 1
  refine List.map_congr_left fun wc _ => ?_
  rw [← mul_sum, ← mul_sum]

/-- **Advancing is exact** on functions vanishing on dead words. -/
theorem Phi_advance (hP : PortInj P) (s0 : HState V d) {s : ℕ} {R : Rows V d s}
    (hR : RowInv P s0 R) (F : Word d (s + 1) → ℝ)
    (hF : ∀ w, P.runF s0 (s + 1) w = none → F w = 0) :
    Phi (advance P R) F = Phi R fun w => (d : ℝ)⁻¹ * ∑ k : Fin d, F (Fin.snoc w k) := by
  rw [Phi_advance_eq]
  unfold Phi Lsum
  congr 1
  refine List.map_congr_left fun bL hbL => ?_
  congr 1
  refine List.map_congr_left fun wc hwc => ?_
  congr 2
  refine sum_congr rfl fun k _ => ?_
  rcases hn : nomC P bL.1 k with _ | b
  · simp only [Option.elim_none]
    symm
    apply hF
    rw [PortNumbering.runF_snoc]
    rcases hw : P.runF s0 s wc.1 with _ | st
    · rfl
    · have hd := (hR bL hbL wc hwc).2 st hw
      rw [Option.bind_some]
      apply child_eq_none_of_nom
      rw [hd, ← nomC_eq P hP, hn]
  · rfl

/-- Advancing does not increase the total mass. -/
theorem Phi_advance_one_le (hd : 0 < d) (s0 : HState V d) {s : ℕ} {R : Rows V d s}
    (hR : RowInv P s0 R) : Phi (advance P R) (fun _ => 1) ≤ Phi R (fun _ => 1) := by
  rw [Phi_advance_eq]
  unfold Phi Lsum
  apply List.sum_le_sum
  intro bL hbL
  apply List.sum_le_sum
  intro wc hwc
  apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast (hR bL hbL wc hwc).1.le)
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [inv_mul_le_iff₀ hd']
  calc ∑ k : Fin d, (nomC P bL.1 k).elim 0 (fun _ => (1 : ℝ)) ≤ ∑ _k : Fin d, (1 : ℝ) :=
        sum_le_sum fun k _ => by rcases nomC P bL.1 k with _ | b <;> simp
    _ = d * 1 := by simp

lemma mem_advRaw {s : ℕ} {R : Rows V d s} {p : Dart V d × Item d (s + 1)}
    (h : p ∈ advRaw P R) : ∃ aL ∈ R, ∃ k : Fin d, ∃ wc ∈ aL.2, nomC P aL.1 k = some p.1 ∧
      p.2 = ((Fin.snoc wc.1 k : Word d (s + 1)), wc.2 / d) := by
  unfold advRaw at h
  obtain ⟨aL, haL, h⟩ := List.mem_flatMap.mp h
  obtain ⟨k, -, h⟩ := List.mem_flatMap.mp h
  rcases hn : nomC P aL.1 k with _ | b
  · rw [hn] at h; simp at h
  · rw [hn, Option.elim_some] at h
    obtain ⟨wc, hwc, rfl⟩ := List.mem_map.mp h
    exact ⟨aL, haL, k, wc, hwc, hn, rfl⟩

theorem rowInv_advance (hP : PortInj P) (hd : 0 < d) (s0 : HState V d) {s : ℕ}
    {R : Rows V d s} (hR : RowInv P s0 R) : RowInv P s0 (advance P R) := by
  intro bL hbL wc hwc
  obtain ⟨aL, haL, k, wc0, hwc0, hn, he⟩ := mem_advRaw P (mem_groupK hbL wc hwc)
  simp only at hn he
  subst he
  refine ⟨div_pos (hR aL haL wc0 hwc0).1 (by exact_mod_cast hd), fun st h => ?_⟩
  rw [PortNumbering.runF_snoc] at h
  rcases hw : P.runF s0 s wc0.1 with _ | st0
  · rw [hw] at h; cases h
  · rw [hw, Option.bind_some] at h
    have h1 := child_eq_some_nom P h
    rw [(hR aL haL wc0 hwc0).2 st0 hw, ← nomC_eq P hP, hn] at h1
    exact (Option.some_injective _ h1).symm

/-! ### Compressing one row -/

lemma length_compressRow_le {s : ℕ} (M : ℕ) (K : Word d s → Word d s → ℚ) (L : List (Item d s)) :
    (compressRow M K L).1.length ≤ M := by
  unfold compressRow
  split_ifs with h
  · exact h
  · simp only [List.length_map]
    exact herd_length_le M _ _

lemma compressRow_of_snd {s : ℕ} {M : ℕ} {K : Word d s → Word d s → ℚ} {L : List (Item d s)}
    (h : (compressRow M K L).2 = true) : (compressRow M K L).1 = L := by
  unfold compressRow at h ⊢
  split_ifs at h ⊢ with h1
  rfl

lemma mem_compressRow {s : ℕ} {M : ℕ} {K : Word d s → Word d s → ℚ} {L : List (Item d s)}
    {wc : Item d s} (h : wc ∈ (compressRow M K L).1) :
    (∃ wc' ∈ L, wc'.1 = wc.1) ∧ (wc ∈ L ∨ wc.2 = mass L / M) := by
  unfold compressRow at h
  split_ifs at h with h1
  · exact ⟨⟨wc, h, rfl⟩, Or.inl h⟩
  · obtain ⟨i, -, rfl⟩ := List.mem_map.mp h
    exact ⟨⟨L[i], List.getElem_mem _, rfl⟩, Or.inr rfl⟩

theorem rowInv_compressRow (s0 : HState V d) {s : ℕ} {M : ℕ} (hM : 1 ≤ M)
    (K : Word d s → Word d s → ℚ) {b : Dart V d} {L : List (Item d s)}
    (hL : ∀ wc ∈ L, 0 < wc.2 ∧ ∀ st, P.runF s0 s wc.1 = some st → (st.x, st.inc) = b) :
    ∀ wc ∈ (compressRow M K L).1,
      0 < wc.2 ∧ ∀ st, P.runF s0 s wc.1 = some st → (st.x, st.inc) = b := by
  intro wc hwc
  obtain ⟨⟨wc', hwc', he⟩, h2⟩ := mem_compressRow hwc
  refine ⟨?_, fun st h => (hL wc' hwc').2 st (he ▸ h)⟩
  rcases h2 with h2 | h2
  · exact (hL wc h2).1
  · rw [h2]
    apply div_pos (mass_pos (fun wc h => (hL wc h).1) ?_) (by exact_mod_cast hM)
    rintro rfl
    simp at hwc'

theorem mass_compressRow {s : ℕ} {M : ℕ} (hM : 1 ≤ M) (K : Word d s → Word d s → ℚ)
    (L : List (Item d s)) : mass (compressRow M K L).1 = mass L := by
  unfold compressRow
  split_ifs with h
  · rfl
  · have hn : 0 < L.length := by omega
    unfold mass
    rw [List.map_map]
    simp only [Function.comp_def, List.map_const', List.sum_replicate, herd_length _ _ _ hn,
      nsmul_eq_mul]
    have : (M : ℚ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
    field_simp

/-- **One compression** (Lemma 1.1 and Cauchy–Schwarz): for a functional that is a coordinate
functional `g = √J₀ ⟪vec ·, u⟫` of the prefix vectors on the row, with `‖u‖ ≤ 1`, the compression
changes `Lsum · g` by at most `mass · √J₀ / √M`. -/
theorem compress_err (hP : PortInj P) (s0 : HState V d) (k : ℕ) {J0 : ℚ} (hJ : 0 < J0)
    (b : Dart V d) (r : ℕ) {s : ℕ} (hsJ : (Bker k (s + 1) : ℝ) * 2 ^ d ≤ J0) {M : ℕ}
    (hM : 1 ≤ M) (L : List (Item d s))
    (hL : ∀ wc ∈ L, 0 < wc.2 ∧ ∀ st, P.runF s0 s wc.1 = some st → (st.x, st.inc) = b)
    (g : Word d s → ℝ) (u : EuclideanSpace ℝ (Idx V d s r)) (hu : ‖u‖ ≤ 1)
    (hg : ∀ wc ∈ L, g wc.1 = √(J0 : ℝ) * ⟪vec P s0 k J0 b r wc.1, u⟫) :
    |Lsum (compressRow M (gramC P s0 k J0 b r) L).1 g - Lsum L g|
      ≤ (mass L : ℝ) * (√(J0 : ℝ) / √(M : ℝ)) := by
  have hJ' : (0 : ℝ) < J0 := by exact_mod_cast hJ
  unfold compressRow
  split_ifs with hlen
  · rw [sub_self, abs_zero]
    have := (mass_pos (fun wc h => (hL wc h).1))
    by_cases hne : L = []
    · subst hne; simp [mass]
    · exact mul_nonneg (by exact_mod_cast (this hne).le) (by positivity)
  · push Not at hlen
    have hne : L ≠ [] := by rintro rfl; simp at hlen
    have hm := mass_pos (fun wc h => (hL wc h).1) hne
    have hm' : (0 : ℝ) < mass L := by exact_mod_cast hm
    set n := L.length with hn
    set w : Fin n → ℚ := fun i => L[i].2 / mass L with hw
    set K : Fin n → Fin n → ℚ := fun i j => gramC P s0 k J0 b r L[i].1 L[j].1 with hK
    set v : Fin n → EuclideanSpace ℝ (Idx V d s r) := fun i => vec P s0 k J0 b r L[i].1 with hv
    have hv1 : ∀ i, ‖v i‖ ≤ 1 := fun i => norm_vec_le P s0 k hJ' b r hsJ _
    have hmem : ∀ i : Fin n, L[i] ∈ L := fun i => List.getElem_mem _
    have hw0 : ∀ i, 0 ≤ w i := fun i => div_nonneg (hL _ (hmem i)).1.le hm.le
    have hw1 : ∑ i, w i = 1 := by
      simp only [hw]
      rw [← sum_div]
      have : ∑ i : Fin n, L[i].2 = mass L := by
        unfold mass
        exact (Fin.sum_univ_fun_getElem L Prod.snd)
      rw [this]
      exact div_self hm.ne'
    have hKv : ∀ i j, (K i j : ℝ) = ⟪v i, v j⟫ := fun i j => gramC_eq P hP s0 k hJ b r _ _
    have H := norm_herd_sub_le M hM w K v hv1 hw0 hw1 hKv
    set X := (M : ℝ)⁻¹ • ((herd M w K).map v).sum - ∑ i, (w i : ℝ) • v i with hX
    have e1 : Lsum ((herd M w K).map fun i => (L[i].1, mass L / M)) g
        = (mass L : ℝ) * √(J0 : ℝ) * ⟪(M : ℝ)⁻¹ • ((herd M w K).map v).sum, u⟫ := by
      unfold Lsum
      rw [List.map_map, real_inner_smul_left, inner_list_sum]
      simp only [Function.comp_def]
      have e : ∀ i ∈ herd M w K, ((mass L / M : ℚ) : ℝ) * g L[i].1
          = ((mass L : ℝ) * √(J0 : ℝ) * (M : ℝ)⁻¹) * ⟪v i, u⟫ := by
        intro i _
        rw [hg L[i] (hmem i)]
        push_cast
        ring
      rw [List.map_congr_left e, List.sum_map_mul_left]
      ring
    have e2 : Lsum L g = (mass L : ℝ) * √(J0 : ℝ) * ⟪∑ i, (w i : ℝ) • v i, u⟫ := by
      unfold Lsum
      rw [sum_map_eq_sum_fin L fun wc => (wc.2 : ℝ) * g wc.1, sum_inner, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [real_inner_smul_left, hg L[i] (hmem i)]
      simp only [hw]
      push_cast
      field_simp
      rfl
    rw [e1, e2, ← mul_sub, ← inner_sub_left, ← hX, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (mass L : ℝ) * √(J0 : ℝ))]
    have h3 : |⟪X, u⟫| ≤ 1 / √(M : ℝ) :=
      (abs_real_inner_le_norm X u).trans
        (by nlinarith [norm_nonneg X, norm_nonneg u] : ‖X‖ * ‖u‖ ≤ 1 / √(M : ℝ))
    calc (mass L : ℝ) * √(J0 : ℝ) * |⟪X, u⟫| ≤ (mass L : ℝ) * √(J0 : ℝ) * (1 / √(M : ℝ)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = (mass L : ℝ) * (√(J0 : ℝ) / √(M : ℝ)) := by ring

/-! ### A whole step -/

lemma stepRows_fst (s0 : HState V d) (t k : ℕ) (J0 : ℚ) (M : ℕ) {s : ℕ} (R : Rows V d s) :
    (stepRows P s0 t k J0 M R).1 = (advance P R).map fun bL =>
      (bL.1, (compressRow M (gramC P s0 k J0 bL.1 (t - (s + 1))) bL.2).1) := by
  simp [stepRows, List.map_map, Function.comp_def]

theorem rowInv_stepRows (hP : PortInj P) (hd : 0 < d) (s0 : HState V d) (t k : ℕ) (J0 : ℚ)
    {M : ℕ} (hM : 1 ≤ M) {s : ℕ} {R : Rows V d s} (hR : RowInv P s0 R) :
    RowInv P s0 (stepRows P s0 t k J0 M R).1 := by
  rw [stepRows_fst]
  intro bL hbL
  obtain ⟨bL0, hbL0, rfl⟩ := List.mem_map.mp hbL
  exact rowInv_compressRow P s0 hM _ (rowInv_advance P hP hd s0 hR bL0 hbL0)

theorem Phi_stepRows_one (s0 : HState V d) (t k : ℕ) (J0 : ℚ) {M : ℕ} (hM : 1 ≤ M) {s : ℕ}
    (R : Rows V d s) :
    Phi (stepRows P s0 t k J0 M R).1 (fun _ => 1) = Phi (advance P R) (fun _ => 1) := by
  rw [stepRows_fst]
  unfold Phi
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun bL _ => ?_
  simp only [Function.comp, Lsum_one, mass_compressRow hM]

/-- **The error of one step**: if on every row `g` is a coordinate functional of the prefix
vectors of that row's dart, compressing changes `Phi · g` by at most the total mass times
`√J₀/√M`. -/
theorem stepRows_err (hP : PortInj P) (hd : 0 < d) (s0 : HState V d) (t k : ℕ) {J0 : ℚ}
    (hJ : 0 < J0) {M : ℕ} (hM : 1 ≤ M) {s : ℕ} (hsJ : (Bker k (s + 2) : ℝ) * 2 ^ d ≤ J0)
    {R : Rows V d s} (hR : RowInv P s0 R) (g : Word d (s + 1) → ℝ)
    (hg : ∀ b : Dart V d, ∃ u : EuclideanSpace ℝ (Idx V d (s + 1) (t - (s + 1))), ‖u‖ ≤ 1 ∧
      ∀ w : Word d (s + 1), (∀ st, P.runF s0 (s + 1) w = some st → (st.x, st.inc) = b) →
        g w = √(J0 : ℝ) * ⟪vec P s0 k J0 b (t - (s + 1)) w, u⟫) :
    |Phi (stepRows P s0 t k J0 M R).1 g - Phi (advance P R) g|
      ≤ Phi (advance P R) (fun _ => 1) * (√(J0 : ℝ) / √(M : ℝ)) := by
  have hR' := rowInv_advance P hP hd s0 hR
  rw [stepRows_fst]
  unfold Phi
  rw [List.map_map, list_sum_sub]
  refine (list_abs_sum_le _ _).trans ?_
  rw [← List.sum_map_mul_right]
  apply List.sum_le_sum
  intro bL hbL
  simp only [Function.comp]
  rw [Lsum_one]
  obtain ⟨u, hu, hgu⟩ := hg bL.1
  exact compress_err P hP s0 k hJ bL.1 (t - (s + 1)) hsJ hM bL.2 (hR' bL hbL) g u hu
    (fun wc hwc => hgu wc.1 (hR' bL hbL wc hwc).2)

end Sample

end CriticalCounting.Walks.HardCore
