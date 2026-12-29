import CritFPTAS.SCBatchesStmts
import CritFPTAS.SCAngSSM

/-!
# SC-BATCHES node [J7] `j7`: proof (the frozen type `J7Stmt`)

Source: `proof/batches.md:82-89`. No `may_assume` inputs.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset

namespace CritFPTAS.SCBatches.N

open CritFPTAS.SCBatches

/-! ## Section 1: Sandwich intervals and normalized reference messages -/

/-- Normalized reference message `(p - x) / (1 - p)` with `p = 1/d`. -/
private def normMsg (d : ℕ) (x : ℝ) : ℝ :=
  ((d : ℝ)⁻¹ - x) / (1 - (d : ℝ)⁻¹)

private lemma sandI_antitone' {d : ℕ} (hd : 2 ≤ d) {h h' : ℕ} (hh : 1 ≤ h) (hle : h ≤ h') :
    SCAng.sandI d h' ⊆ SCAng.sandI d h := by
  induction h' with
  | zero => omega
  | succ m ih =>
    rcases le_or_gt h m with hm | hm
    · exact (SCAng.sand_nested hd (by omega)).trans (ih hm)
    · have : h = m + 1 := by omega
      subst this
      exact Set.Subset.rfl

private lemma sandI_mem_unit {d : ℕ} (hd : 2 ≤ d) {h : ℕ} {p : ℝ} (hp : p ∈ SCAng.sandI d h) :
    0 ≤ p ∧ p ≤ 1 := by
  have ha := SCAng.iter_mem hd h
  have hb := SCAng.iter_mem hd (h - 1)
  unfold SCAng.sandI Set.uIcc at hp
  exact ⟨le_trans (le_min ha.1 hb.1) hp.1, le_trans hp.2 (max_le ha.2 hb.2)⟩

private lemma abs_sub_le_of_mem_uIcc {a b x y : ℝ} (hx : x ∈ Set.uIcc a b) (hy : y ∈ Set.uIcc a b) :
    |x - y| ≤ |a - b| := by
  rw [Set.uIcc, Set.mem_Icc] at hx hy
  rw [abs_le]
  rcases le_total a b with hab | hab
  · rw [min_eq_left hab, max_eq_right hab] at hx hy
    rw [abs_of_nonpos (sub_nonpos.2 hab)]
    constructor <;> linarith
  · rw [min_eq_right hab, max_eq_left hab] at hx hy
    rw [abs_of_nonneg (sub_nonneg.2 hab)]
    constructor <;> linarith

private lemma abs_normMsg_le_of_mem_sandI {d : ℕ} (hd : 2 ≤ d) {Cs : ℝ}
    (hCs : ∀ h : ℕ, 1 ≤ h → |(SCAng.fwd d)^[h] 0 - (SCAng.fwd d)^[h - 1] 0| ≤ Cs / Real.sqrt h)
    {R : ℕ} (hR : 1 ≤ R) {p : ℝ} (hp : p ∈ SCAng.sandI d R) :
    |normMsg d p| ≤ (Cs / (1 - (d : ℝ)⁻¹)) / Real.sqrt R := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hqpos : 0 < 1 - (d : ℝ)⁻¹ := by
    have : (d : ℝ)⁻¹ ≤ 1 / 2 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by positivity) hd'
    linarith
  have hfix : (d : ℝ)⁻¹ ∈ SCAng.sandI d R := by
    simpa [one_div] using SCAng.sand_fixed hd hR
  have hsub : |(d : ℝ)⁻¹ - p| ≤ Cs / Real.sqrt R :=
    (abs_sub_le_of_mem_uIcc hfix hp).trans (hCs R hR)
  unfold normMsg
  rw [abs_div, abs_of_pos hqpos, div_le_iff₀ hqpos]
  calc |(d : ℝ)⁻¹ - p| ≤ Cs / Real.sqrt R := hsub
    _ = Cs / (1 - (d : ℝ)⁻¹) / Real.sqrt R * (1 - (d : ℝ)⁻¹) := by
        rw [div_right_comm, div_mul_cancel₀ _ hqpos.ne']

private lemma fwdV_mem_sandI {d : ℕ} (hd : 2 ≤ d) {R : ℕ} (hR : 1 ≤ R) {p : Fin d → ℝ}
    (hp : ∀ i, p i ∈ SCAng.sandI d R) :
    SCAng.fwdV (lamc d) p ∈ SCAng.sandI d R := by
  have hmem := SCAng.fwdV_mem_uIcc hd (SCAng.iter_mem hd R) (SCAng.iter_mem hd (R - 1)) hp
  rw [SCAng.iter_succ' R, SCAng.iter_succ' (R - 1), Nat.sub_add_cancel hR] at hmem
  exact SCAng.sand_nested hd hR hmem

private lemma one_add_normMsg {d : ℕ} (hd : 2 ≤ d) (p : ℝ) :
    1 + normMsg d p = (1 - p) / qd d := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith
  have hq : 1 - (d : ℝ)⁻¹ = qd d := by unfold qd; field_simp
  have hq0 : qd d ≠ 0 := (qd_pos hd).ne'
  unfold normMsg
  rw [hq]
  field_simp [hq0]
  unfold qd
  field_simp [hd0]
  ring

private lemma normMsg_fwdV {d : ℕ} (hd : 2 ≤ d) (p : Fin d → ℝ) (hp : ∀ i, p i ≤ 1) :
    (1 - ∏ i, (1 + normMsg d (p i))) / ((d : ℝ) - 1 + ∏ i, (1 + normMsg d (p i))) =
      normMsg d (SCAng.fwdV (lamc d) p) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith
  have hqpos : 0 < qd d := qd_pos hd
  have hq0 : qd d ≠ 0 := hqpos.ne'
  have hlpos : 0 < lamc d := lamc_pos hd
  have hkey : lamc d * qd d ^ d = 1 / ((d : ℝ) - 1) := lamc_mul_qd_pow hd
  set P : ℝ := ∏ i : Fin d, (1 - p i) with hPdef
  have hP0 : 0 ≤ P := Finset.prod_nonneg fun i _ => by linarith [hp i]
  have hprod : ∏ i : Fin d, (1 + normMsg d (p i)) = ((d : ℝ) - 1) * (lamc d * P) := by
    have h1 : ∏ i : Fin d, (1 + normMsg d (p i)) = P / qd d ^ d := by
      simp_rw [one_add_normMsg hd]
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [h1, div_eq_iff (pow_ne_zero d hq0)]
    calc P = ((d : ℝ) - 1) * (1 / ((d : ℝ) - 1)) * P := by field_simp [hd1]
      _ = ((d : ℝ) - 1) * (lamc d * qd d ^ d) * P := by rw [hkey]
      _ = ((d : ℝ) - 1) * (lamc d * P) * qd d ^ d := by ring
  set X : ℝ := lamc d * P with hXdef
  have hX0 : 0 ≤ X := mul_nonneg hlpos.le hP0
  have h1X : (1 + X) ≠ 0 := by linarith
  have hden : ((d : ℝ) - 1) + ((d : ℝ) - 1) * X ≠ 0 := by nlinarith
  have h1d : 1 - (d : ℝ)⁻¹ ≠ 0 := by
    have : (1 : ℝ) - (d : ℝ)⁻¹ = ((d : ℝ) - 1) / d := by field_simp [hd0]
    rw [this]; exact div_ne_zero hd1 hd0
  rw [hprod]
  unfold normMsg SCAng.fwdV
  change (1 - ((d : ℝ) - 1) * X) / ((d : ℝ) - 1 + ((d : ℝ) - 1) * X) =
    ((d : ℝ)⁻¹ - X / (1 + X)) / (1 - (d : ℝ)⁻¹)
  field_simp [hd0, hd1, h1X, hden, h1d]
  ring

private lemma finset_step_mem_sandI {V : Type} [DecidableEq V] {d R : ℕ} (hd : 2 ≤ d) (hR : 1 ≤ R)
    {S : Finset V} (hcard : S.card = d) {p : V → ℝ} (hp : ∀ w ∈ S, p w ∈ SCAng.sandI d R) :
    ∃ q ∈ SCAng.sandI d R,
      (1 - prodOne S (fun w => normMsg d (p w))) /
          ((d : ℝ) - 1 + prodOne S (fun w => normMsg d (p w))) =
        normMsg d q := by
  let e : Fin d ≃ {w // w ∈ S} := (S.equivFinOfCardEq hcard).symm
  let pf : Fin d → ℝ := fun i => p (e i).1
  have hpf : ∀ i, pf i ∈ SCAng.sandI d R := fun i => hp (e i).1 (e i).2
  have hprod : prodOne S (fun w => normMsg d (p w)) = ∏ i : Fin d, (1 + normMsg d (pf i)) := by
    unfold prodOne
    rw [← Finset.prod_coe_sort S (fun w => 1 + normMsg d (p w))]
    exact (Equiv.prod_comp e (fun w : {w // w ∈ S} => 1 + normMsg d (p w.1))).symm
  refine ⟨SCAng.fwdV (lamc d) pf, fwdV_mem_sandI hd hR hpf, ?_⟩
  rw [hprod]
  exact normMsg_fwdV hd pf fun i => (sandI_mem_unit hd (hpf i)).2

/-! ## Section 2: Contiguity and indexing of `batches`, `batAt`, `batOf` -/

/-- Consecutive non-empty batches tiling `[a, b)`. -/
private def Contig (a b : ℕ) : List Bat → Prop
  | [] => a = b
  | B :: L => B.start = a ∧ 1 ≤ B.len ∧ Contig (B.start + B.len) b L

private lemma Contig.append {a b c : ℕ} {L₁ L₂ : List Bat}
    (h1 : Contig a b L₁) (h2 : Contig b c L₂) : Contig a c (L₁ ++ L₂) := by
  induction L₁ generalizing a with
  | nil => simp only [Contig] at h1; simpa [h1] using h2
  | cons B L ih => exact ⟨h1.1, h1.2.1, ih h1.2.2⟩

private lemma Contig.head_start {a b : ℕ} {L : List Bat} (h : Contig a b L) (hne : 0 < L.length) :
    L[0].start = a := by
  cases L with
  | nil => simp at hne
  | cons B L' => exact h.1

private lemma Contig.len_pos {a b : ℕ} {L : List Bat} (h : Contig a b L) :
    ∀ i (hi : i < L.length), 1 ≤ L[i].len := by
  induction L generalizing a with
  | nil => intro i hi; simp at hi
  | cons B L' ih =>
    intro i hi
    cases i with
    | zero => exact h.2.1
    | succ i' => exact ih h.2.2 i' (by simpa using hi)

private lemma Contig.step {a b : ℕ} {L : List Bat} (h : Contig a b L) :
    ∀ i (hi : i + 1 < L.length), L[i].start + L[i].len = L[i + 1].start := by
  induction L generalizing a with
  | nil => intro i hi; simp at hi
  | cons B L' ih =>
    intro i hi
    cases i with
    | zero =>
      have hne : 0 < L'.length := by simpa using hi
      simpa using (h.2.2.head_start hne).symm
    | succ i' => exact ih h.2.2 i' (by simpa using hi)

private lemma Contig.mono_start {a b : ℕ} {L : List Bat} (h : Contig a b L) :
    ∀ {i j : ℕ} (hi : i < L.length) (hj : j < L.length), i ≤ j → L[i].start ≤ L[j].start := by
  intro i j hi hj hij
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this; exact le_rfl
  | succ j' ih =>
    rcases hij.eq_or_lt with rfl | hlt
    · exact le_rfl
    · have hj' : j' < L.length := by omega
      have hstep := h.step j' hj
      have := ih hj' (by omega)
      omega

private lemma Contig.add_len_le_start {a b : ℕ} {L : List Bat} (h : Contig a b L)
    {i j : ℕ} (hi : i < L.length) (hj : j < L.length) (hlt : i < j) :
    L[i].start + L[i].len ≤ L[j].start := by
  have hi1 : i + 1 < L.length := by omega
  rw [h.step i hi1]
  exact h.mono_start hi1 hj (by omega)

private lemma blkStart_zero {K NB : ℕ} (θ : RPar K NB) : blkStart θ 0 = 0 := by
  unfold blkStart; simp

private lemma blkStart_succ {K NB : ℕ} (θ : RPar K NB) (h : Fin K) :
    blkStart θ (h.1 + 1) = blkStart θ h.1 + θ.1 h := by
  unfold blkStart
  have h1 : ∀ h' : Fin K,
      (if h'.1 < h.1 + 1 then θ.1 h' else 0) =
        (if h'.1 < h.1 then θ.1 h' else 0) + (if h' = h then θ.1 h' else 0) := by
    intro h'
    by_cases heq : h' = h
    · subst heq; simp
    · have hne : h'.1 ≠ h.1 := fun hc => heq (Fin.ext hc)
      by_cases hlt : h'.1 < h.1
      · have hlt' : h'.1 < h.1 + 1 := by omega
        simp [hlt, hlt', heq]
      · have hlt' : ¬ h'.1 < h.1 + 1 := by omega
        simp [hlt, hlt', heq]
  simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma blockBats_contig {K NB : ℕ} (R : ℕ) (hR : 1 ≤ R) (θ : RPar K NB)
    (h : Fin K) (hℓ : 1 ≤ θ.1 h) :
    Contig (blkStart θ h.1) (blkStart θ h.1 + θ.1 h)
      ((List.range (nbIn R (θ.1 h))).map (fun b =>
        ⟨h.1, blkStart θ h.1 + b * R, min R (θ.1 h - b * R), depAt θ R h b,
          decide (b + 1 = nbIn R (θ.1 h))⟩)) := by
  set ℓ := θ.1 h
  set m := nbIn R ℓ
  have hm_ge : ℓ ≤ m * R := by
    have hdiv : R * m + (ℓ + R - 1) % R = ℓ + R - 1 := Nat.div_add_mod (ℓ + R - 1) R
    have hmod : (ℓ + R - 1) % R < R := Nat.mod_lt _ (by omega)
    have hcomm : R * m = m * R := mul_comm _ _
    omega
  have hstep : ∀ r ≤ m,
      Contig (blkStart θ h.1) (blkStart θ h.1 + min (r * R) ℓ)
        ((List.range r).map (fun b =>
          ⟨h.1, blkStart θ h.1 + b * R, min R (ℓ - b * R), depAt θ R h b,
            decide (b + 1 = m)⟩)) := by
    intro r
    induction r with
    | zero => intro _; simp [Contig]
    | succ r ih =>
      intro hr
      have hrlt : r * R < ℓ := by
        have h1 : r + 1 ≤ (ℓ + R - 1) / R := hr
        have h2 : (r + 1) * R ≤ ℓ + R - 1 := (Nat.le_div_iff_mul_le (by omega)).1 h1
        have : (r + 1) * R = r * R + R := by ring
        omega
      rw [List.range_succ, List.map_append]
      have hih := ih (by omega)
      rw [min_eq_left (Nat.le_of_lt hrlt)] at hih
      refine hih.append ?_
      simp only [List.map_cons, List.map_nil, Contig, true_and]
      refine ⟨?_, ?_⟩
      · omega
      · have : (r + 1) * R = r * R + R := by ring
        omega
  have hfin := hstep m le_rfl
  rwa [min_eq_right hm_ge] at hfin

private lemma batches_contig {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) :
    Contig 0 (totLen θ) (batches R θ) := by
  have hlen_pos : ∀ h : Fin K, 1 ≤ θ.1 h := by
    intro h
    have h1 : θ.1 ∈ Fintype.piFinset (fun _ : Fin K => lenSet c0 R) := (Finset.mem_product.1 hθ).1
    have h2 : θ.1 h ∈ lenSet c0 R := (Fintype.mem_piFinset.1 h1) h
    have h3 : ⌈5 * (R : ℝ) / c0⌉₊ ≤ θ.1 h := (Finset.mem_Icc.1 (Finset.mem_filter.1 h2).1).1
    have h4 : (0 : ℝ) < 5 * (R : ℝ) / c0 := by positivity
    have h5 : 0 < ⌈5 * (R : ℝ) / c0⌉₊ := Nat.ceil_pos.2 h4
    omega
  let f : Fin K → List Bat := fun h =>
    (List.range (nbIn R (θ.1 h))).map (fun b =>
      ⟨h.1, blkStart θ h.1 + b * R, min R (θ.1 h - b * R), depAt θ R h b,
        decide (b + 1 = nbIn R (θ.1 h))⟩)
  have hpref : ∀ n (hn : n ≤ K), Contig 0 (blkStart θ n) (((List.finRange K).take n).flatMap f) := by
    intro n
    induction n with
    | zero => intro _; simp [Contig, blkStart_zero]
    | succ n ih =>
      intro hn
      have hn' : n < K := by omega
      have htake : (List.finRange K).take (n + 1) =
          (List.finRange K).take n ++ [⟨n, hn'⟩] := by
        apply List.ext_getElem
        · simp [Nat.min_eq_left (by omega : n + 1 ≤ K), Nat.min_eq_left (by omega : n ≤ K)]
        · intro i h1 h2
          by_cases hin : i < n
          · rw [List.getElem_take, List.getElem_append_left (by simp; omega), List.getElem_take]
          · have hi : i = n := by simp at h1; omega
            rw [List.getElem_take, List.getElem_append_right (by simp; omega)]
            simp [hi, Nat.min_eq_left (by omega : n ≤ K)]
      rw [htake, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        blkStart_succ θ ⟨n, hn'⟩]
      exact (ih (by omega)).append (blockBats_contig R hR θ ⟨n, hn'⟩ (hlen_pos ⟨n, hn'⟩))
  have hK := hpref K le_rfl
  rwa [List.take_of_length_le (by simp)] at hK

private lemma batAt_bounds {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {k : ℕ} (hk : k < nBat R θ) :
    1 ≤ (batAt R θ k).len ∧ (batAt R θ k).len ≤ R ∧
      2 * R ≤ (batAt R θ k).dep ∧ (batAt R θ k).dep ≤ 3 * R := by
  have hmem : batAt R θ k ∈ batches R θ := by
    unfold batAt
    unfold nBat at hk
    rw [List.getD_eq_getElem _ _ hk]
    exact List.getElem_mem hk
  have hlen1 : 1 ≤ (batAt R θ k).len := by
    have hc := batches_contig hc0 hR hθ
    have hget : batAt R θ k = (batches R θ)[k] := by
      unfold batAt; exact List.getD_eq_getElem _ _ hk
    rw [hget]
    exact hc.len_pos k hk
  unfold batches at hmem
  rw [List.mem_flatMap] at hmem
  obtain ⟨h, _, hbmem⟩ := hmem
  rw [List.mem_map] at hbmem
  obtain ⟨b, _, hBeq⟩ := hbmem
  rw [← hBeq] at hlen1 ⊢
  refine ⟨hlen1, Nat.min_le_left _ _, ?_⟩
  unfold depAt
  split_ifs with hb
  · have h2 : θ.2 ∈ Fintype.piFinset
        (fun _ : Fin K => Fintype.piFinset (fun _ : Fin (nbMax c0) => depSet R)) :=
      (Finset.mem_product.1 hθ).2
    have h3 : θ.2 h ∈ Fintype.piFinset (fun _ : Fin (nbMax c0) => depSet R) :=
      (Fintype.mem_piFinset.1 h2) h
    have h4 : θ.2 h ⟨b, hb⟩ ∈ depSet R := (Fintype.mem_piFinset.1 h3) ⟨b, hb⟩
    exact Finset.mem_Icc.1 h4
  · dsimp only; omega

private lemma batAt_eq_getElem {K NB : ℕ} (R : ℕ) (θ : RPar K NB) {k : ℕ} (hk : k < nBat R θ) :
    batAt R θ k = (batches R θ)[k] := by
  unfold batAt; exact List.getD_eq_getElem _ _ hk

private lemma batOf_eq {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {k' s : ℕ} (hk' : k' < nBat R θ)
    (hs1 : (batAt R θ k').start ≤ s) (hs2 : s < (batAt R θ k').start + (batAt R θ k').len) :
    batOf R θ s = k' := by
  have hc := batches_contig hc0 hR hθ
  let L := batches R θ
  have hk'L : k' < L.length := hk'
  have hget : L[k']'hk'L = batAt R θ k' := (batAt_eq_getElem R θ hk').symm
  have hs1' : (L[k']'hk'L).start ≤ s := by rw [hget]; exact hs1
  have hs2' : s < (L[k']'hk'L).start + (L[k']'hk'L).len := by rw [hget]; exact hs2
  set p : Bat → Bool := fun B => decide (B.start ≤ s)
  have htake : ∀ B ∈ L.take (k' + 1), p B = true := by
    intro B hB
    rw [List.mem_iff_getElem] at hB
    obtain ⟨j, hj, rfl⟩ := hB
    rw [List.length_take] at hj
    have hjL : j < L.length := by omega
    rw [List.getElem_take]
    have hle : L[j].start ≤ L[k'].start := hc.mono_start hjL hk'L (by omega)
    simp only [p, decide_eq_true_eq]
    omega
  have hdrop : ∀ B ∈ L.drop (k' + 1), p B = false := by
    intro B hB
    rw [List.mem_iff_getElem] at hB
    obtain ⟨j, hj, rfl⟩ := hB
    rw [List.length_drop] at hj
    have hjL : k' + 1 + j < L.length := by omega
    rw [List.getElem_drop]
    have hlt : L[k'].start + L[k'].len ≤ L[k' + 1 + j].start :=
      hc.add_len_le_start hk'L hjL (by omega)
    simp only [p, decide_eq_false_iff_not]
    omega
  have hflt : L.filter p = L.take (k' + 1) := by
    conv_lhs => rw [← List.take_append_drop (k' + 1) L]
    rw [List.filter_append, List.filter_eq_self.2 htake,
      List.filter_eq_nil_iff.2 (fun B hB => by simp [hdrop B hB]), List.append_nil]
  unfold batOf
  change (L.filter p).length - 1 = k'
  rw [hflt, List.length_take, Nat.min_eq_left (by omega : k' + 1 ≤ L.length)]
  omega

private lemma exists_bat_covering {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {k t : ℕ} (hk : k < nBat R θ)
    (ht : t < (batAt R θ k).start + (batAt R θ k).len) :
    ∃ k' ≤ k, (batAt R θ k').start ≤ t ∧ t < (batAt R θ k').start + (batAt R θ k').len := by
  have hc := batches_contig hc0 hR hθ
  induction k with
  | zero =>
    have h0 : (batAt R θ 0).start = 0 := by
      rw [batAt_eq_getElem R θ hk]
      exact hc.head_start hk
    exact ⟨0, le_rfl, by omega, ht⟩
  | succ k ih =>
    by_cases hle : (batAt R θ (k + 1)).start ≤ t
    · exact ⟨k + 1, le_rfl, hle, ht⟩
    · have hk' : k < nBat R θ := by omega
      have hstep : (batAt R θ k).start + (batAt R θ k).len = (batAt R θ (k + 1)).start := by
        rw [batAt_eq_getElem R θ hk', batAt_eq_getElem R θ hk]
        exact hc.step k hk
      obtain ⟨j, hjk, hj1, hj2⟩ := ih hk' (by omega)
      exact ⟨j, by omega, hj1, hj2⟩

/-! ## Section 3: Route prefixes, subpaths in `fwdPaths`, and `p₀ ∈ insert a₀ (retInt …)` -/

section graph

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma rtPre_props {a₀ x : V} {M : ℕ} {u : List V} (hu : u ∈ rtPre G a₀ x M) :
    u.head? = some x ∧ u.Nodup ∧ u.IsChain G.Adj ∧ u.length = M + 1 ∧ a₀ ∉ u := by
  rw [rtPre, Finset.mem_filter, Walks.mem_pfrom] at hu
  exact ⟨hu.1.1, hu.1.2.1, hu.1.2.2, hu.2.1, hu.2.2⟩

private lemma vtx_eq_getElem {x : V} {u : List V} {t : ℕ} (ht : t < u.length) :
    vtx x u t = u[t] := by
  unfold vtx; exact List.getD_eq_getElem u x ht

private lemma prd_eq_getElem {a₀ : V} {u : List V} {t : ℕ} (ht0 : 1 ≤ t) (ht : t - 1 < u.length) :
    prd a₀ u t = u[t - 1] := by
  unfold prd
  rw [if_neg (by omega)]
  exact List.getD_eq_getElem u a₀ ht

private lemma vtx_zero_eq {x : V} {u : List V} (hh : u.head? = some x) :
    vtx x u 0 = x := by
  cases u with
  | nil => simp at hh
  | cons v vs => simp only [List.head?_cons, Option.some.injEq] at hh; simp [vtx, hh]

private lemma rtPre_adj_prd_vtx {a₀ x : V} (hadj : G.Adj a₀ x) {M : ℕ} {u : List V}
    (hu : u ∈ rtPre G a₀ x M) {t : ℕ} (ht : t ≤ M) :
    G.Adj (prd a₀ u t) (vtx x u t) := by
  obtain ⟨hh, _, hch, hlen, _⟩ := rtPre_props G hu
  cases t with
  | zero => rw [vtx_zero_eq hh]; simpa [prd] using hadj
  | succ t' =>
    rw [prd_eq_getElem (by omega) (by omega), vtx_eq_getElem (by omega)]
    exact List.isChain_iff_getElem.1 hch t' (by omega)

private lemma rtPre_next_mem_kidsF {a₀ x : V} {M : ℕ} {u : List V}
    (hu : u ∈ rtPre G a₀ x M) {t : ℕ} (ht : t < M) :
    vtx x u (t + 1) ∈ kidsF G (prd a₀ u t) (vtx x u t) := by
  obtain ⟨_, hnd, hch, hlen, ha0⟩ := rtPre_props G hu
  unfold kidsF
  rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset]
  refine ⟨?_, ?_⟩
  · cases t with
    | zero =>
      rw [vtx_eq_getElem (by omega)]
      simp only [prd, ↓reduceIte]
      intro heq
      exact ha0 (heq ▸ List.getElem_mem (by omega))
    | succ t' =>
      rw [vtx_eq_getElem (by omega), prd_eq_getElem (by omega) (by omega)]
      intro heq
      have := (List.nodup_iff_injective_getElem.1 hnd) (a₁ := ⟨t' + 2, by omega⟩)
        (a₂ := ⟨t', by omega⟩) heq
      simp at this
  · rw [vtx_eq_getElem (by omega), vtx_eq_getElem (by omega)]
    exact List.isChain_iff_getElem.1 hch t (by omega)

/-- Subpath `[prd t₀, vtx t₀, …, vtx (t₀ + j)]` extracted from `u`. -/
private def routeSeg (a₀ : V) (u : List V) (t₀ j : ℕ) : List V :=
  if t₀ = 0 then a₀ :: u.take (j + 1) else (u.drop (t₀ - 1)).take (j + 2)

private lemma routeSeg_length {a₀ : V} {u : List V} {M t₀ j : ℕ} (hlen : u.length = M + 1)
    (h : t₀ + j ≤ M) : (routeSeg a₀ u t₀ j).length = j + 2 := by
  unfold routeSeg
  split_ifs with ht0
  · simp [Nat.min_eq_left (by omega : j + 1 ≤ u.length)]
  · simp [Nat.min_eq_left (by omega : j + 2 ≤ u.length - (t₀ - 1))]

private lemma getLastD_eq_getElem_of_length {α : Type*} {q : List α} {n : ℕ} (dflt : α)
    (h : q.length = n + 1) : q.getLastD dflt = q[n]'(by omega) := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]
  have h1 : q.length - 1 = n := by omega
  rw [h1, List.getElem?_eq_getElem (by omega)]
  rfl

private lemma routeSeg_getElem {a₀ x : V} {u : List V} {M t₀ j : ℕ} (hlen : u.length = M + 1)
    (h : t₀ + j ≤ M) {i : ℕ} (hi : i < (routeSeg a₀ u t₀ j).length) :
    (routeSeg a₀ u t₀ j)[i] = if i = 0 then prd a₀ u t₀ else vtx x u (t₀ + i - 1) := by
  have hi' : i < j + 2 := by rwa [routeSeg_length hlen h] at hi
  by_cases ht0 : t₀ = 0
  · subst ht0
    by_cases hi0 : i = 0
    · subst hi0; simp [routeSeg, prd]
    · cases i with
      | zero => contradiction
      | succ i' =>
        simp only [routeSeg, ↓reduceIte, List.getElem_cons_succ, List.getElem_take,
          Nat.succ_ne_zero]
        rw [vtx_eq_getElem (by omega)]
        simp
  · by_cases hi0 : i = 0
    · subst hi0
      simp only [routeSeg, if_neg ht0, List.getElem_take, List.getElem_drop, add_zero, ↓reduceIte]
      rw [prd_eq_getElem (by omega) (by omega)]
    · simp only [routeSeg, if_neg ht0, if_neg hi0, List.getElem_take, List.getElem_drop]
      rw [vtx_eq_getElem (by omega)]
      congr 1; omega

private lemma routeSeg_mem_fwdPaths {a₀ x : V} (hadj : G.Adj a₀ x) {M : ℕ} {u : List V}
    (hu : u ∈ rtPre G a₀ x M) {t₀ j : ℕ} (h : t₀ + j ≤ M) :
    routeSeg a₀ u t₀ j ∈ SCLarge.fwdPaths G (prd a₀ u t₀) (vtx x u t₀) j := by
  obtain ⟨hh, hnd, hch, hlen, ha0⟩ := rtPre_props G hu
  have hqlen : (routeSeg a₀ u t₀ j).length = j + 2 := routeSeg_length hlen h
  unfold SCLarge.fwdPaths
  rw [Finset.mem_filter, Walks.mem_pfrom]
  refine ⟨⟨?_, ?_, ?_⟩, hqlen, ?_⟩
  · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega : 0 < (routeSeg a₀ u t₀ j).length)]
    congr 1
    simpa using routeSeg_getElem (a₀ := a₀) (x := x) hlen h (i := 0) (by omega)
  · unfold routeSeg
    split_ifs with ht0
    · rw [List.nodup_cons]
      exact ⟨fun hm => ha0 (List.mem_of_mem_take hm), hnd.take⟩
    · exact hnd.drop.take
  · rw [List.isChain_iff_getElem]
    intro i hi
    have h1 := routeSeg_getElem (a₀ := a₀) (x := x) hlen h (i := i) (by omega)
    have h2 := routeSeg_getElem (a₀ := a₀) (x := x) hlen h (i := i + 1) hi
    rw [h1, h2]
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    by_cases hi0 : i = 0
    · subst hi0
      simpa using rtPre_adj_prd_vtx G hadj hu (t := t₀) (by omega)
    · rw [if_neg hi0]
      have hsub : t₀ + (i + 1) - 1 = t₀ + i := by omega
      rw [hsub, vtx_eq_getElem (by omega), vtx_eq_getElem (by omega)]
      have hidx : t₀ + i - 1 + 1 = t₀ + i := by omega
      have := List.isChain_iff_getElem.1 hch (t₀ + i - 1) (by omega)
      simpa [hidx] using this
  · rw [List.getElem?_eq_getElem (by omega : 1 < (routeSeg a₀ u t₀ j).length)]
    congr 1
    simpa using routeSeg_getElem (a₀ := a₀) (x := x) hlen h (i := 1) (by omega)

private lemma routeSeg_getLastD {a₀ x : V} {u : List V} {M t₀ j : ℕ} (hlen : u.length = M + 1)
    (h : t₀ + j ≤ M) (dflt : V) :
    (routeSeg a₀ u t₀ j).getLastD dflt = vtx x u (t₀ + j) := by
  have hqlen := routeSeg_length (a₀ := a₀) hlen h
  rw [List.getLastD_eq_getLast? , List.getLast?_eq_getElem?, hqlen]
  have h1 : j + 2 - 1 = j + 1 := by omega
  rw [h1, List.getElem?_eq_getElem (by omega : j + 1 < (routeSeg a₀ u t₀ j).length)]
  simpa using routeSeg_getElem (x := x) hlen h (i := j + 1) (by omega)

private lemma routeSeg_prev {a₀ x : V} {u : List V} {M t₀ j : ℕ} (hlen : u.length = M + 1)
    (h : t₀ + j ≤ M) (dflt : V) :
    (routeSeg a₀ u t₀ j).getD j dflt = prd a₀ u (t₀ + j) := by
  have hqlen := routeSeg_length (a₀ := a₀) hlen h
  rw [List.getD_eq_getElem _ _ (by omega : j < (routeSeg a₀ u t₀ j).length)]
  rw [routeSeg_getElem (x := x) hlen h (i := j) (by omega)]
  split_ifs with hj0
  · subst hj0; simp
  · rw [vtx_eq_getElem (by omega), prd_eq_getElem (by omega) (by omega)]

private lemma prd_mem_inc {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {a₀ x : V} (hadj : G.Adj a₀ x)
    {k k' : ℕ} (hk : k < nBat R θ) (hk' : k' ≤ k)
    {u : List V} (hu : u ∈ rtPre G a₀ x ((batAt R θ k).start + (batAt R θ k).len)) :
    prd a₀ u (batAt R θ k').start ∈ insert a₀ (retInt G R θ a₀ x u k') := by
  have hc := batches_contig hc0 hR hθ
  have hk'n : k' < nBat R θ := by omega
  cases k' with
  | zero =>
    have h0 : (batAt R θ 0).start = 0 := by
      rw [batAt_eq_getElem R θ hk'n]
      exact hc.head_start hk'n
    rw [h0]; simp [prd]
  | succ k'' =>
    apply Finset.mem_insert_of_mem
    unfold retInt
    rw [Finset.mem_biUnion]
    refine ⟨k'', Finset.mem_range.2 (Nat.lt_succ_self _), ?_⟩
    rw [Finset.mem_sdiff]
    have hk''n : k'' < nBat R θ := by omega
    have hbnd := batAt_bounds hc0 hR hθ hk''n
    have hstep : (batAt R θ k'').start + (batAt R θ k'').len = (batAt R θ (k'' + 1)).start := by
      rw [batAt_eq_getElem R θ hk''n, batAt_eq_getElem R θ hk'n]
      exact hc.step k'' hk'n
    have hleM : (batAt R θ (k'' + 1)).start ≤ (batAt R θ k).start + (batAt R θ k).len := by
      have hm : (batAt R θ (k'' + 1)).start ≤ (batAt R θ k).start := by
        rw [batAt_eq_getElem R θ hk'n, batAt_eq_getElem R θ hk]
        exact hc.mono_start hk'n hk hk'
      omega
    obtain ⟨_, _, _, hlen, _⟩ := rtPre_props G hu
    constructor
    · -- Membership in the retained batch's `fwdSet`
      unfold fwdSet
      rw [Finset.mem_biUnion]
      refine ⟨(batAt R θ k'').len - 1, Finset.mem_range.2 (by omega), ?_⟩
      rw [Finset.mem_image]
      refine ⟨routeSeg a₀ u (batAt R θ k'').start ((batAt R θ k'').len - 1),
        routeSeg_mem_fwdPaths G hadj hu (by omega), ?_⟩
      rw [routeSeg_getLastD (x := x) hlen (by omega), vtx_eq_getElem (by omega),
        prd_eq_getElem (by omega) (by omega)]
      congr 1; omega
    · -- Non-membership in the dropped forward subtree from `prd a₀ u B'.start`
      rw [hstep]
      intro hmem
      unfold fwdSet at hmem
      rw [Finset.mem_biUnion] at hmem
      obtain ⟨j, _, hjmem⟩ := hmem
      rw [Finset.mem_image] at hjmem
      obtain ⟨q, hq, hqlast⟩ := hjmem
      unfold SCLarge.fwdPaths at hq
      rw [Finset.mem_filter, Walks.mem_pfrom] at hq
      obtain ⟨⟨hqhead, hqnd, _⟩, hqlen, _⟩ := hq
      have hq0 : q[0]'(by omega) = prd a₀ u (batAt R θ (k'' + 1)).start := by
        have := List.head?_eq_getElem? (l := q)
        rw [hqhead, List.getElem?_eq_getElem (by omega : 0 < q.length)] at this
        exact Option.some.inj this.symm
      have hql : q[j + 1]'(by omega) = prd a₀ u (batAt R θ (k'' + 1)).start := by
        rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, hqlen] at hqlast
        have hsub : j + 2 - 1 = j + 1 := by omega
        rw [hsub, List.getElem?_eq_getElem (by omega : j + 1 < q.length)] at hqlast
        simpa using hqlast
      have hinj := (List.nodup_iff_injective_getElem.1 hqnd) (a₁ := ⟨j + 1, by omega⟩)
        (a₂ := ⟨0, by omega⟩) (hql.trans hq0.symm)
      simp at hinj

/-! ## Section 4: Extending `fwdPaths` and bounding `fwdOcc` via `SCAng.sand_mem` -/

private lemma fwdPath_extend {d D r : ℕ} {O Inc : Finset V} {p₀ v₀ z : V}
    (hchk : chkFwd G d O Inc p₀ v₀ D) (hp0 : p₀ ∈ Inc)
    {q : List V} (hq : q ∈ SCLarge.fwdPaths G p₀ v₀ r) (hr : r < D)
    (hz : z ∈ (G.neighborFinset (q.getLastD p₀)).erase (q.getD r p₀)) :
    q ++ [z] ∈ SCLarge.fwdPaths G p₀ v₀ (r + 1) := by
  have hq' := hq
  unfold SCLarge.fwdPaths at hq'
  rw [Finset.mem_filter, Walks.mem_pfrom] at hq'
  obtain ⟨⟨hqhead, hqnd, hqch⟩, hqlen, hq1⟩ := hq'
  set y := q.getLastD p₀ with hydef
  have hy_eq : q[r + 1]'(by omega) = y :=
    (getLastD_eq_getElem_of_length p₀ hqlen).symm
  have hprev_eq : q.getD r p₀ = q[r]'(by omega) := List.getD_eq_getElem q p₀ (by omega)
  rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset, hprev_eq] at hz
  obtain ⟨hzne, hadj_yz⟩ := hz
  have hz_not_mem : z ∉ q := by
    intro hzm
    rw [List.mem_iff_getElem] at hzm
    obtain ⟨i, hi, hqi⟩ := hzm
    by_cases hi_last : i = r + 1
    · subst hi_last
      rw [hy_eq] at hqi
      exact G.ne_of_adj hadj_yz hqi
    · by_cases hi_prev : i = r
      · subst hi_prev; exact hzne hqi.symm
      · by_cases hi0 : i = 0
        · subst hi0
          have hq0 : q[0]'(by omega) = p₀ := by
            have := List.head?_eq_getElem? (l := q)
            rw [hqhead, List.getElem?_eq_getElem (by omega : 0 < q.length)] at this
            exact Option.some.inj this.symm
          have hr1 : 1 ≤ r := by omega
          have hno := (hchk.2.2 r hr1 (by omega) q hq).2.2 p₀ hp0
          have hzp0 : z = p₀ := hqi.symm.trans hq0
          have hadj_yp0 : G.Adj y p₀ := by rw [← hzp0]; exact hadj_yz
          exact hno hadj_yp0
        · -- `1 ≤ i < r`: build a shorter simple path `q.take (i + 1) ++ [y]` to `y`
          let q2 : List V := q.take (i + 1) ++ [y]
          have hq2_len : q2.length = i + 2 := by
            simp [q2, Nat.min_eq_left (by omega : i + 1 ≤ q.length)]
          have hy_notin : y ∉ q.take (i + 1) := by
            intro hym
            rw [List.mem_iff_getElem] at hym
            obtain ⟨m, hm, hqm⟩ := hym
            rw [List.length_take] at hm
            rw [List.getElem_take] at hqm
            have hinj := (List.nodup_iff_injective_getElem.1 hqnd)
              (a₁ := ⟨m, by omega⟩) (a₂ := ⟨r + 1, by omega⟩) (hqm.trans hy_eq.symm)
            simp at hinj
            omega
          have hq2_mem : q2 ∈ SCLarge.fwdPaths G p₀ v₀ i := by
            unfold SCLarge.fwdPaths
            rw [Finset.mem_filter, Walks.mem_pfrom]
            refine ⟨⟨?_, ?_, ?_⟩, hq2_len, ?_⟩
            · simp only [q2]
              have hne : q.take (i + 1) ≠ [] := by
                intro hnil
                have hlen0 := congrArg List.length hnil
                rw [List.length_take, Nat.min_eq_left (by omega : i + 1 ≤ q.length),
                  List.length_nil] at hlen0
                omega
              rw [List.head?_append_of_ne_nil _ hne, List.head?_take, if_neg (by omega)]
              exact hqhead
            · simp only [q2]
              rw [List.nodup_append]
              exact ⟨hqnd.take, List.nodup_singleton y, fun a ha b hb => by
                rw [List.mem_singleton.1 hb]; rintro rfl; exact hy_notin ha⟩
            · simp only [q2]
              rw [List.isChain_append]
              refine ⟨hqch.take (i + 1), List.isChain_singleton y, fun a ha b hb => ?_⟩
              rw [List.head?_singleton, Option.mem_some_iff] at hb
              rw [List.getLast?_eq_getElem?, List.length_take,
                Nat.min_eq_left (by omega : i + 1 ≤ q.length),
                show i + 1 - 1 = i by omega,
                List.getElem?_eq_getElem (by rw [List.length_take]; omega),
                List.getElem_take, Option.mem_some_iff] at ha
              rw [← ha, ← hb, hqi]
              exact hadj_yz.symm
            · simp only [q2]
              rw [List.getElem?_append_left (by rw [List.length_take]; omega),
                List.getElem?_take_of_lt (by omega)]
              exact hq1
          have hq2_last : q2.getLastD p₀ = q.getLastD p₀ := by
            simp [q2, hydef]
          have heq := hchk.2.1 i (by omega) r (by omega) q2 hq2_mem q hq hq2_last
          have hlen_eq : q2.length = q.length := congrArg List.length heq
          omega
  unfold SCLarge.fwdPaths
  rw [Finset.mem_filter, Walks.mem_pfrom]
  refine ⟨⟨?_, ?_, ?_⟩, by simp [hqlen], ?_⟩
  · rw [List.head?_append_of_ne_nil _ (by intro h; simp [h] at hqlen)]
    exact hqhead
  · rw [List.nodup_append]
    exact ⟨hqnd, List.nodup_singleton z, fun a ha b hb => by
      rw [List.mem_singleton.1 hb]; rintro rfl; exact hz_not_mem ha⟩
  · rw [List.isChain_append]
    refine ⟨hqch, List.isChain_singleton z, fun a ha b hb => ?_⟩
    rw [List.head?_singleton, Option.mem_some_iff] at hb
    rw [List.getLast?_eq_getElem?, hqlen, show r + 2 - 1 = r + 1 by omega,
      List.getElem?_eq_getElem (by omega), hy_eq, Option.mem_some_iff] at ha
    rw [← ha, ← hb]
    exact hadj_yz
  · rw [List.getElem?_append_left (by omega)]
    exact hq1

private lemma fwdPath_kids_card {d D r : ℕ} {O Inc : Finset V} {p₀ v₀ : V}
    (hchk : chkFwd G d O Inc p₀ v₀ D) {q : List V} (hq : q ∈ SCLarge.fwdPaths G p₀ v₀ r)
    (hr : r < D) :
    ((G.neighborFinset (q.getLastD p₀)).erase (q.getD r p₀)).card = d := by
  have hdeg : G.degree (q.getLastD p₀) = d + 1 := hchk.1 r hr q hq
  unfold SCLarge.fwdPaths at hq
  rw [Finset.mem_filter, Walks.mem_pfrom] at hq
  obtain ⟨⟨_, _, hqch⟩, hqlen, _⟩ := hq
  have hy_eq : q[r + 1]'(by omega) = q.getLastD p₀ :=
    (getLastD_eq_getElem_of_length p₀ hqlen).symm
  have hprev_eq : q.getD r p₀ = q[r]'(by omega) := List.getD_eq_getElem q p₀ (by omega)
  have hadj : G.Adj (q.getLastD p₀) (q.getD r p₀) := by
    rw [← hy_eq, hprev_eq]
    exact (List.isChain_iff_getElem.1 hqch r (by omega)).symm
  rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G _ _).2 hadj),
    SimpleGraph.card_neighborFinset_eq_degree, hdeg]
  omega

/-- Stepping a forward path by slot `i : Fin d`. -/
private def stepFwdPath (d : ℕ) (p₀ : V) (q : List V) (i : Fin d) : List V :=
  let N := (G.neighborFinset (q.getLastD p₀)).erase (q.getD (q.length - 2) p₀)
  if hc : N.card = d then q ++ [((N.equivFinOfCardEq hc).symm i).1] else q

private lemma fwdOcc_mem_sandI {d D r₀ h : ℕ} (hd : 2 ≤ d) (hh : 1 ≤ h) (hrh : r₀ + h ≤ D)
    {O Inc : Finset V} {p₀ v₀ : V} (hchk : chkFwd G d O Inc p₀ v₀ D) (hp0 : p₀ ∈ Inc)
    {q₀ : List V} (hq₀ : q₀ ∈ SCLarge.fwdPaths G p₀ v₀ r₀) (σ : V → Bool) :
    SCLarge.fwdOcc G d σ h (q₀.getD r₀ p₀) (q₀.getLastD p₀) ∈ SCAng.sandI d h := by
  let walkP : List (Fin d) → List V := fun γ => γ.foldl (stepFwdPath G d p₀) q₀
  have hwalk_append : ∀ (γ : List (Fin d)) (i : Fin d),
      walkP (γ ++ [i]) = stepFwdPath G d p₀ (walkP γ) i := fun γ i => by
    simp [walkP]
  have hwalk_mem : ∀ γ : List (Fin d), γ.length ≤ h →
      walkP γ ∈ SCLarge.fwdPaths G p₀ v₀ (r₀ + γ.length) := by
    intro γ
    induction γ using List.reverseRecOn with
    | nil => intro _; simpa [walkP] using hq₀
    | append_singleton γ i ih =>
      intro hlen
      rw [List.length_append, List.length_singleton] at hlen ⊢
      have hq : walkP γ ∈ SCLarge.fwdPaths G p₀ v₀ (r₀ + γ.length) := ih (by omega)
      have hqlen : (walkP γ).length = r₀ + γ.length + 2 := (Finset.mem_filter.1 hq).2.1
      have hlt : r₀ + γ.length < D := by omega
      have hcard : ((G.neighborFinset ((walkP γ).getLastD p₀)).erase
          ((walkP γ).getD ((walkP γ).length - 2) p₀)).card = d := by
        rw [hqlen, show r₀ + γ.length + 2 - 2 = r₀ + γ.length by omega]
        exact fwdPath_kids_card G hchk hq hlt
      rw [hwalk_append]
      unfold stepFwdPath
      rw [dif_pos hcard]
      set z := (((G.neighborFinset ((walkP γ).getLastD p₀)).erase
        ((walkP γ).getD ((walkP γ).length - 2) p₀)).equivFinOfCardEq hcard).symm i
      have hz : z.1 ∈ (G.neighborFinset ((walkP γ).getLastD p₀)).erase
          ((walkP γ).getD (r₀ + γ.length) p₀) := by
        have hidx : (walkP γ).length - 2 = r₀ + γ.length := by omega
        simpa only [hidx] using z.2
      have hres := fwdPath_extend G hchk hp0 hq hlt hz
      simpa [add_assoc] using hres
  let occTree : List (Fin d) → ℝ := fun γ =>
    SCLarge.fwdOcc G d σ (h - γ.length)
      ((walkP γ).getD ((walkP γ).length - 2) p₀) ((walkP γ).getLastD p₀)
  have htree : SCAng.IsCritOccTree d h occTree := by
    refine ⟨?_, ?_, ?_⟩
    · intro γ hγ
      have hq := hwalk_mem γ (by omega)
      have hqlen : (walkP γ).length = r₀ + γ.length + 2 := (Finset.mem_filter.1 hq).2.1
      have hlt : r₀ + γ.length < D := by omega
      set N := (G.neighborFinset ((walkP γ).getLastD p₀)).erase
        ((walkP γ).getD ((walkP γ).length - 2) p₀) with hNdef
      have hcard : N.card = d := by
        rw [hNdef, hqlen, show r₀ + γ.length + 2 - 2 = r₀ + γ.length by omega]
        exact fwdPath_kids_card G hchk hq hlt
      have hsub : h - γ.length = (h - (γ.length + 1)) + 1 := by omega
      have hchild : ∀ i : Fin d,
          occTree (γ ++ [i]) =
            SCLarge.fwdOcc G d σ (h - (γ.length + 1)) ((walkP γ).getLastD p₀)
              ((N.equivFinOfCardEq hcard).symm i).1 := by
        intro i
        dsimp only [occTree]
        rw [List.length_append, List.length_singleton, hwalk_append]
        unfold stepFwdPath
        rw [dif_pos hcard]
        set z := ((N.equivFinOfCardEq hcard).symm i).1
        have hlast : (walkP γ ++ [z]).getLastD p₀ = z := by simp
        have hprev : (walkP γ ++ [z]).getD ((walkP γ ++ [z]).length - 2) p₀ =
            (walkP γ).getLastD p₀ := by
          rw [List.length_append, List.length_singleton,
            show (walkP γ).length + 1 - 2 = (walkP γ).length - 1 by omega,
            List.getD_eq_getElem _ _ (by rw [List.length_append, List.length_singleton]; omega),
            List.getElem_append_left (by omega),
            List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
            List.getElem?_eq_getElem (by omega)]
          rfl
        rw [hlast, hprev]
      dsimp only [occTree]
      rw [hsub]
      rw [SCLarge.fwdOcc, SCAng.fwdV]
      have hprod : ∏ w ∈ N, (1 - SCLarge.fwdOcc G d σ (h - (γ.length + 1))
            ((walkP γ).getLastD p₀) w) =
          ∏ i : Fin d, (1 - occTree (γ ++ [i])) := by
        simp_rw [hchild]
        rw [← Finset.prod_coe_sort N
          (fun w => 1 - SCLarge.fwdOcc G d σ (h - (γ.length + 1)) ((walkP γ).getLastD p₀) w)]
        exact (Equiv.prod_comp (N.equivFinOfCardEq hcard).symm
          (fun w : {w // w ∈ N} =>
            1 - SCLarge.fwdOcc G d σ (h - (γ.length + 1)) ((walkP γ).getLastD p₀) w.1)).symm
      rw [← hNdef, hprod]
    · intro γ hγ
      dsimp only [occTree]
      rw [hγ, Nat.sub_self, SCLarge.fwdOcc]
      unfold SCPositive.spinR
      split_ifs <;> norm_num
    · intro γ hγ
      dsimp only [occTree]
      rw [hγ, Nat.sub_self, SCLarge.fwdOcc]
      unfold SCPositive.spinR
      split_ifs <;> norm_num
  have hroot := SCAng.sand_mem hd hh htree
  have hq0len : q₀.length = r₀ + 2 := (Finset.mem_filter.1 hq₀).2.1
  simpa [occTree, walkP, hq0len] using hroot

end graph

/-! ## Section 5: Main theorem [J7] -/

/-- **[J7]** (`proof/batches.md:82-89`). -/
theorem j7_proof {d : ℕ} (hd : 2 ≤ d) : J7Stmt d := by
  intro c0 K hc0
  obtain ⟨Cs, hCs0, hCs⟩ := SCAng.sand_width hd
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hqpos : 0 < 1 - (d : ℝ)⁻¹ := by
    have : (d : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by positivity) hd'
    linarith
  refine ⟨Cs / (1 - (d : ℝ)⁻¹), div_nonneg hCs0 hqpos.le, ?_⟩
  intro V _ _ G _ hdeg O W a₀ x hadj R hR θ hθ k hk u hu hlive σ s hs1 hs2
  set M := (batAt R θ k).start + (batAt R θ k).len with hMdef
  obtain ⟨_, _, _, hulen, _⟩ := rtPre_props G hu
  -- Step 1: at every step `t < M`, `kidsF` has card `d`, contains `vtx (t+1)`,
  -- and every side message `gRef` comes from an occupancy in `sandI d R`.
  have hstep_info : ∀ t < M,
      (kidsF G (prd a₀ u t) (vtx x u t)).card = d ∧
      vtx x u (t + 1) ∈ kidsF G (prd a₀ u t) (vtx x u t) ∧
      ∀ w ∈ kidsF G (prd a₀ u t) (vtx x u t),
        ∃ p ∈ SCAng.sandI d R, gRef d G R θ x u t w σ = normMsg d p := by
    intro t ht
    obtain ⟨k', hk'k, ht1, ht2⟩ := exists_bat_covering hc0 hR hθ hk ht
    have hk'n : k' < nBat R θ := by omega
    have hbof : batOf R θ t = k' := batOf_eq hc0 hR hθ hk'n ht1 ht2
    have hchk : chkFwd G d O (insert a₀ (retInt G R θ a₀ x u k'))
        (prd a₀ u (batAt R θ k').start) (vtx x u (batAt R θ k').start) (3 * R) :=
      (hlive k' hk'k).2.2
    have hp0 : prd a₀ u (batAt R θ k').start ∈ insert a₀ (retInt G R θ a₀ x u k') :=
      prd_mem_inc G hc0 hR hθ hadj hk hk'k hu
    have hbnd := batAt_bounds hc0 hR hθ hk'n
    set t₀ := (batAt R θ k').start with ht0def
    set j := t - t₀ with hjdef
    have hj_add : t₀ + j = t := by omega
    have hjlt : j < 3 * R := by omega
    have hqt : routeSeg a₀ u t₀ j ∈ SCLarge.fwdPaths G (prd a₀ u t₀) (vtx x u t₀) j :=
      routeSeg_mem_fwdPaths G hadj hu (by omega)
    have hqt_last : (routeSeg a₀ u t₀ j).getLastD (prd a₀ u t₀) = vtx x u t := by
      rw [routeSeg_getLastD (x := x) hulen (by omega), hj_add]
    have hqt_prev : (routeSeg a₀ u t₀ j).getD j (prd a₀ u t₀) = prd a₀ u t := by
      rw [routeSeg_prev (x := x) hulen (by omega), hj_add]
    have hcard : (kidsF G (prd a₀ u t) (vtx x u t)).card = d := by
      unfold kidsF
      rw [← hqt_last, ← hqt_prev]
      exact fwdPath_kids_card G hchk hqt hjlt
    refine ⟨hcard, rtPre_next_mem_kidsF G hu ht, fun w hw => ?_⟩
    set dep := (batAt R θ k').dep - j - 1 with hdepdef
    have hdep_ge : R ≤ dep := by omega
    have hdep_pos : 1 ≤ dep := by omega
    have hsum_le : (j + 1) + dep ≤ 3 * R := by omega
    have hw' : w ∈ (G.neighborFinset ((routeSeg a₀ u t₀ j).getLastD (prd a₀ u t₀))).erase
        ((routeSeg a₀ u t₀ j).getD j (prd a₀ u t₀)) := by
      rwa [hqt_last, hqt_prev]
    have hqw : routeSeg a₀ u t₀ j ++ [w] ∈
        SCLarge.fwdPaths G (prd a₀ u t₀) (vtx x u t₀) (j + 1) :=
      fwdPath_extend G hchk hp0 hqt hjlt hw'
    have hocc_mem := fwdOcc_mem_sandI G hd hdep_pos hsum_le hchk hp0 hqw σ
    have hqw_last : (routeSeg a₀ u t₀ j ++ [w]).getLastD (prd a₀ u t₀) = w := by simp
    have hqw_prev : (routeSeg a₀ u t₀ j ++ [w]).getD (j + 1) (prd a₀ u t₀) = vtx x u t := by
      have hlen_qt := routeSeg_length (a₀ := a₀) hulen (t₀ := t₀) (j := j) (by omega)
      rw [List.getD_eq_getElem _ _ (by simp [hlen_qt]),
        List.getElem_append_left (by omega),
        ← getLastD_eq_getElem_of_length (prd a₀ u t₀) hlen_qt, hqt_last]
    rw [hqw_last, hqw_prev] at hocc_mem
    refine ⟨SCLarge.fwdOcc G d σ dep (vtx x u t) w,
      sandI_antitone' hd hR hdep_ge hocc_mem, ?_⟩
    unfold gRef normMsg
    rw [hbof]
  -- Step 2: by induction on `t ≤ M`, `aRef … t = normMsg d pa` with `pa ∈ sandI d R`.
  have ha_mem : ∀ t ≤ M, ∃ pa ∈ SCAng.sandI d R, aRef d G R θ a₀ x u σ t = normMsg d pa := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨(d : ℝ)⁻¹, by simpa [one_div] using SCAng.sand_fixed hd hR, ?_⟩
      simp [aRef, normMsg]
    | succ t ih =>
      intro ht
      obtain ⟨pa, hpa, ha_eq⟩ := ih (by omega)
      obtain ⟨hcard, hvmem, hg⟩ := hstep_info t (by omega)
      set S := kidsF G (prd a₀ u t) (vtx x u t) with hSdef
      set v := vtx x u (t + 1) with hvdef
      let p : V → ℝ := fun w =>
        if hw : w ∈ S then (hg w hw).choose else (d : ℝ)⁻¹
      have hp_mem : ∀ w ∈ S, p w ∈ SCAng.sandI d R := fun w hw => by
        dsimp only [p]; rw [dif_pos hw]; exact (hg w hw).choose_spec.1
      have hp_eq : ∀ w ∈ S, gRef d G R θ x u t w σ = normMsg d (p w) := fun w hw => by
        dsimp only [p]; rw [dif_pos hw]; exact (hg w hw).choose_spec.2
      let p' : V → ℝ := Function.update p v pa
      have hp'_mem : ∀ w ∈ S, p' w ∈ SCAng.sandI d R := fun w hw => by
        by_cases hwv : w = v
        · subst hwv; simp [p', hpa]
        · simp [p', Function.update_of_ne hwv, hp_mem w hw]
      obtain ⟨q, hq, hq_eq⟩ := finset_step_mem_sandI hd hR hcard hp'_mem
      have hprod_eq : (1 + aRef d G R θ a₀ x u σ t) *
            prodOne (S.erase v) (fun w => gRef d G R θ x u t w σ) =
          prodOne S (fun w => normMsg d (p' w)) := by
        unfold prodOne
        rw [← Finset.mul_prod_erase S (fun w => 1 + normMsg d (p' w)) hvmem]
        congr 1
        · simp [p', ha_eq]
        · refine Finset.prod_congr rfl fun w hw => ?_
          have hne : w ≠ v := (Finset.mem_erase.1 hw).1
          have hwS : w ∈ S := (Finset.mem_erase.1 hw).2
          simp [p', Function.update_of_ne hne, hp_eq w hwS]
      refine ⟨q, hq, ?_⟩
      change (1 - (1 + aRef d G R θ a₀ x u σ t) *
            prodOne (S.erase v) (fun w => gRef d G R θ x u t w σ)) /
          ((d : ℝ) - 1 + (1 + aRef d G R θ a₀ x u σ t) *
            prodOne (S.erase v) (fun w => gRef d G R θ x u t w σ)) = normMsg d q
      rw [hprod_eq]
      exact hq_eq
  -- Step 3: conclude all three bounds at step `s < M`.
  obtain ⟨hcard_s, _, hg_s⟩ := hstep_info s hs2
  obtain ⟨pa, hpa, ha_eq⟩ := ha_mem s (by omega)
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨p, hp, hpeq⟩ := hg_s w hw
    rw [hpeq]
    exact abs_normMsg_le_of_mem_sandI hd hCs hR hp
  · rw [ha_eq]
    exact abs_normMsg_le_of_mem_sandI hd hCs hR hpa
  · set S := kidsF G (prd a₀ u s) (vtx x u s)
    let p : V → ℝ := fun w => if hw : w ∈ S then (hg_s w hw).choose else (d : ℝ)⁻¹
    have hp_mem : ∀ w ∈ S, p w ∈ SCAng.sandI d R := fun w hw => by
      dsimp only [p]; rw [dif_pos hw]; exact (hg_s w hw).choose_spec.1
    have hp_eq : ∀ w ∈ S, gRef d G R θ x u s w σ = normMsg d (p w) := fun w hw => by
      dsimp only [p]; rw [dif_pos hw]; exact (hg_s w hw).choose_spec.2
    obtain ⟨pb, hpb, hpb_eq⟩ := finset_step_mem_sandI hd hR hcard_s hp_mem
    have hprod_b : prodOne S (fun w => gRef d G R θ x u s w σ) =
        prodOne S (fun w => normMsg d (p w)) :=
      Finset.prod_congr rfl fun w hw => by dsimp only; rw [hp_eq w hw]
    have hb_eq : bRef d G R θ a₀ x u s σ = normMsg d pb := by
      unfold bRef
      change (1 - prodOne S (fun w => gRef d G R θ x u s w σ)) /
          ((d : ℝ) - 1 + prodOne S (fun w => gRef d G R θ x u s w σ)) = normMsg d pb
      rw [hprod_b]
      exact hpb_eq
    rw [hb_eq]
    exact abs_normMsg_le_of_mem_sandI hd hCs hR hpb

end CritFPTAS.SCBatches.N
