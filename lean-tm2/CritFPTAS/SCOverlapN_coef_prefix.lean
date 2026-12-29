import CritFPTAS.SCOverlapDefs
import CritFPTAS.sccutspreN_cut_markov
import CritFPTAS.SCCutsPreN_p6_ext
import CritFPTAS.SCLargeN_lg_l6

/-!
# SC-OVERLAP node `N.coef_prefix`: prefix multiplier bounds (`overlap.md:107–109`, `C3-overlap.md` §4 (D6))

Proves `N.coef_prefix_proof : CoefPrefixStmt d` from `SCCutsPre.P6Stmt`, `P7Stmt`,
`SCBatches.J7Stmt`, `J8Stmt` (`P4Stmt` kept in the frozen signature).
Reuses root `SCCutsPre.N.cut_markov_proof`, `SCCutsPre.N.p6_ext_aux.bPlus_nonneg`,
`SCLarge.LgL6Aux.{nextVert, stepPair, vpath, wordsLen, wordsLt}`, `SCHeat.tree_rec`,
`SCHeat.hcE_linObs`, `SCHeat.occMsg_nil`, and `SCPositive.{hcMu_nonneg, hcMu_sum_one}`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset

namespace CritFPTAS.SCOverlap

open CritFPTAS CritFPTAS.SCBatches

namespace CoefPrefixAux

/-! ## Section 1: Analytic and `bfac` helpers -/

lemma bfac_ge_one {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (ε : ℝ) (μ : (V → Bool) → ℝ)
    (L : List (Tst V d)) (σ : V → Bool) : 1 ≤ bfac ε μ L σ := by
  unfold bfac
  have h0 : 0 ≤ (L.map (fun t => (d : ℝ) ^ (ε * (t.sc : ℝ)) * tfail μ t σ)).sum := by
    refine List.sum_nonneg fun y hy => ?_
    rcases List.mem_map.1 hy with ⟨t, _, rfl⟩
    refine mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg d) _) ?_
    unfold tfail; split_ifs <;> norm_num
  linarith

lemma rpow_le_bfac_of_fail {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (ε : ℝ)
    (μ : (V → Bool) → ℝ) (L : List (Tst V d)) (σ : V → Bool) {t : Tst V d} (ht : t ∈ L)
    (hfail : (((1 : ℝ) + t.sc) ^ 2)⁻¹ < |tval μ t σ|) :
    (d : ℝ) ^ (ε * (t.sc : ℝ)) ≤ bfac ε μ L σ := by
  have htf : tfail μ t σ = 1 := by unfold tfail; rw [if_pos hfail]
  have hterm : (d : ℝ) ^ (ε * (t.sc : ℝ)) * tfail μ t σ ≤
      (L.map (fun t' => (d : ℝ) ^ (ε * (t'.sc : ℝ)) * tfail μ t' σ)).sum := by
    refine List.single_le_sum (fun y hy => ?_) _ (List.mem_map_of_mem ht)
    rcases List.mem_map.1 hy with ⟨t', _, rfl⟩
    refine mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg d) _) ?_
    unfold tfail; split_ifs <;> norm_num
  rw [htf, mul_one] at hterm
  unfold bfac
  linarith

lemma exp_sqrt_le_mul_rpow {d : ℕ} (hd : 2 ≤ d) {A ε : ℝ} (hA : 0 ≤ A) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℕ, Real.exp (A * Real.sqrt R) ≤ C * (d : ℝ) ^ (ε * (R : ℝ)) := by
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hd0 : (0 : ℝ) < d := by linarith
  have hlog : 0 < Real.log d := Real.log_pos hd1
  set η : ℝ := ε * Real.log d with hηdef
  have hη : 0 < η := mul_pos hε hlog
  refine ⟨Real.exp (A ^ 2 / (4 * η)), (Real.exp_pos _).le, fun R => ?_⟩
  have hsq : 0 ≤ (Real.sqrt η * Real.sqrt R - A / (2 * Real.sqrt η)) ^ 2 := sq_nonneg _
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hlin : A * Real.sqrt R ≤ A ^ 2 / (4 * η) + η * (R : ℝ) := by
    have h1 : (Real.sqrt η * Real.sqrt R) ^ 2 = η * (R : ℝ) := by
      rw [mul_pow, Real.sq_sqrt hη.le, Real.sq_sqrt hR0]
    have h2 : (A / (2 * Real.sqrt η)) ^ 2 = A ^ 2 / (4 * η) := by
      rw [div_pow, mul_pow, Real.sq_sqrt hη.le]; ring
    have h3 : 2 * (Real.sqrt η * Real.sqrt R) * (A / (2 * Real.sqrt η)) = A * Real.sqrt R := by
      have hsη : Real.sqrt η ≠ 0 := (Real.sqrt_pos.2 hη).ne'
      field_simp [hsη]
    nlinarith [hsq, h1, h2, h3]
  calc Real.exp (A * Real.sqrt R)
      ≤ Real.exp (A ^ 2 / (4 * η) + η * (R : ℝ)) := Real.exp_le_exp.2 hlin
    _ = Real.exp (A ^ 2 / (4 * η)) * Real.exp (η * (R : ℝ)) := Real.exp_add _ _
    _ = Real.exp (A ^ 2 / (4 * η)) * (d : ℝ) ^ (ε * (R : ℝ)) := by
        rw [Real.rpow_def_of_pos hd0]; congr 2; rw [hηdef]; ring

lemma exp_div_sqrt_le_mul_rpow {d : ℕ} (hd : 2 ≤ d) {A M ζ : ℝ} (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hζ : 0 < ζ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R L : ℕ), 1 ≤ R → (L : ℝ) ≤ M * (R : ℝ) →
      Real.exp (A * (L : ℝ) / Real.sqrt R) ≤ C * (d : ℝ) ^ (ζ * (L : ℝ)) := by
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hd0 : (0 : ℝ) < d := by linarith
  have hlog : 0 < Real.log d := Real.log_pos hd1
  set η : ℝ := ζ * Real.log d with hηdef
  have hη : 0 < η := mul_pos hζ hlog
  refine ⟨Real.exp (M * A ^ 2 / η), (Real.exp_pos _).le, fun R L hR hLM => ?_⟩
  have hRpos : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have hsRpos : 0 < Real.sqrt R := Real.sqrt_pos.2 hRpos
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hlin : A * (L : ℝ) / Real.sqrt R ≤ M * A ^ 2 / η + η * (L : ℝ) := by
    by_cases hcase : A / Real.sqrt R ≤ η
    · have h1 : A * (L : ℝ) / Real.sqrt R = (A / Real.sqrt R) * (L : ℝ) := by ring
      have h2 : (A / Real.sqrt R) * (L : ℝ) ≤ η * (L : ℝ) := mul_le_mul_of_nonneg_right hcase hL0
      have h3 : 0 ≤ M * A ^ 2 / η := by positivity
      linarith
    · push Not at hcase
      have hsRlt : Real.sqrt R < A / η := by
        rw [lt_div_iff₀ hη, mul_comm]
        exact (lt_div_iff₀ hsRpos).1 hcase
      have h1 : A * (L : ℝ) / Real.sqrt R ≤ A * (M * (R : ℝ)) / Real.sqrt R := by
        gcongr
      have h2 : A * (M * (R : ℝ)) / Real.sqrt R = A * M * Real.sqrt R := by
        rw [div_eq_iff hsRpos.ne', mul_assoc (A * M), Real.mul_self_sqrt hRpos.le]; ring
      have h3 : A * M * Real.sqrt R ≤ A * M * (A / η) :=
        mul_le_mul_of_nonneg_left hsRlt.le (mul_nonneg hA hM)
      have h4 : A * M * (A / η) = M * A ^ 2 / η := by ring
      have h5 : 0 ≤ η * (L : ℝ) := mul_nonneg hη.le hL0
      linarith
  calc Real.exp (A * (L : ℝ) / Real.sqrt R)
      ≤ Real.exp (M * A ^ 2 / η + η * (L : ℝ)) := Real.exp_le_exp.2 hlin
    _ = Real.exp (M * A ^ 2 / η) * Real.exp (η * (L : ℝ)) := Real.exp_add _ _
    _ = Real.exp (M * A ^ 2 / η) * (d : ℝ) ^ (ζ * (L : ℝ)) := by
        rw [Real.rpow_def_of_pos hd0]; congr 2; rw [hηdef]; ring

lemma mul_exp_neg_le {κ : ℝ} (hκ : 0 < κ) (R : ℕ) :
    (R : ℝ) * Real.exp (-(κ * (R : ℝ))) ≤ κ⁻¹ := by
  have h1 : κ * (R : ℝ) ≤ Real.exp (κ * (R : ℝ)) := by
    linarith [Real.add_one_le_exp (κ * (R : ℝ))]
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  have : κ * ((R : ℝ) * 1) ≤ Real.exp (κ * (R : ℝ)) := by simpa using h1
  calc (R : ℝ) = κ⁻¹ * (κ * (R : ℝ)) := by field_simp [hκ.ne']
    _ ≤ κ⁻¹ * Real.exp (κ * (R : ℝ)) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hκ.le)

lemma rsc_le_mul_rx {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} (hd : 2 ≤ d) {c0 : ℝ} (hc0 : 0 < c0) (W : V → ℝ) (x : V)
    (hR2 : 2 ≤ Rsc G d c0 W x) :
    (Rsc G d c0 W x : ℝ) ≤ c0 * (SCCutsPre.rx G d W x : ℝ) := by
  set L : ℝ := Real.logb d (1 / SCCutsPre.Vc G d W x) with hLdef
  set m : ℕ := ⌊c0 * L⌋₊ with hmdef
  set k : ℕ := SCTransport.scIdx d c0 (SCCutsPre.Vc G d W x) with hkdef
  have hR_eq : Rsc G d c0 W x = 2 ^ k := rfl
  have hk_eq : k = Nat.log 2 m := rfl
  have hm_ne : m ≠ 0 := by
    intro h0
    have hk0 : k = 0 := by rw [hk_eq, h0]; simp
    rw [hR_eq, hk0] at hR2
    omega
  have h2k_le_m : 2 ^ k ≤ m := by rw [hk_eq]; exact Nat.pow_log_le_self 2 hm_ne
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm_ne
  have hc0L_pos : 0 < c0 * L := by
    by_contra h
    push Not at h
    have : m = 0 := Nat.floor_eq_zero.2 (by linarith)
    exact hm_ne this
  have hR_le_c0L : (Rsc G d c0 W x : ℝ) ≤ c0 * L := by
    calc (Rsc G d c0 W x : ℝ) = ((2 ^ k : ℕ) : ℝ) := by rw [hR_eq]
      _ ≤ (m : ℝ) := by exact_mod_cast h2k_le_m
      _ ≤ c0 * L := Nat.floor_le hc0L_pos.le
  have hL_le_rx : L ≤ (SCCutsPre.rx G d W x : ℝ) := Nat.le_ceil L
  exact hR_le_c0L.trans (mul_le_mul_of_nonneg_left hL_le_rx hc0.le)

lemma prod_one_add_sub_one_le {α : Type*} [DecidableEq α] (S : Finset α) (g : α → ℝ) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hg : ∀ w ∈ S, |g w| ≤ δ) :
    |∏ w ∈ S, (1 + g w) - 1| ≤ (S.card : ℝ) * (2 : ℝ) ^ S.card * δ := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hga : |g a| ≤ δ := hg a (Finset.mem_insert_self a s)
    have hgs : ∀ w ∈ s, |g w| ≤ δ := fun w hw => hg w (Finset.mem_insert_of_mem hw)
    have hih := ih hgs
    have hprod_le : |∏ w ∈ s, (1 + g w)| ≤ (2 : ℝ) ^ s.card := by
      rw [Finset.abs_prod]
      calc ∏ w ∈ s, |1 + g w| ≤ ∏ _w ∈ s, (2 : ℝ) := by
            refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun w hw => ?_
            have := (abs_le.1 (hgs w hw))
            rw [abs_le]; constructor <;> linarith
        _ = (2 : ℝ) ^ s.card := by simp
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have hsplit : (1 + g a) * ∏ w ∈ s, (1 + g w) - 1 =
        (∏ w ∈ s, (1 + g w) - 1) + g a * ∏ w ∈ s, (1 + g w) := by ring
    rw [hsplit]
    have htri := abs_add_le (∏ w ∈ s, (1 + g w) - 1) (g a * ∏ w ∈ s, (1 + g w))
    rw [abs_mul] at htri
    have h2 : |g a| * |∏ w ∈ s, (1 + g w)| ≤ δ * (2 : ℝ) ^ s.card :=
      mul_le_mul hga hprod_le (abs_nonneg _) hδ0
    push_cast
    rw [pow_succ]
    have h3 : ((s.card : ℝ) + 1) * ((2 : ℝ) ^ s.card * 2) * δ =
        ((s.card : ℝ) * (2 : ℝ) ^ s.card * δ + δ * (2 : ℝ) ^ s.card) +
          ((s.card : ℝ) + 1) * (2 : ℝ) ^ s.card * δ := by ring
    have h4 : 0 ≤ ((s.card : ℝ) + 1) * (2 : ℝ) ^ s.card * δ := by positivity
    linarith [htri, hih, h2, h3, h4]

lemma prod_one_add_bounds {α : Type*} [DecidableEq α] (S : Finset α) (g : α → ℝ) {M : ℝ}
    (hM0 : 0 ≤ M) (hM1 : M ≤ 1) (hg : ∀ w ∈ S, |g w| ≤ M) :
    0 ≤ ∏ w ∈ S, (1 + g w) ∧ ∏ w ∈ S, (1 + g w) ≤ Real.exp ((S.card : ℝ) * M) := by
  have hnonneg : ∀ w ∈ S, 0 ≤ 1 + g w := fun w hw => by linarith [(abs_le.1 (hg w hw)).1]
  refine ⟨Finset.prod_nonneg hnonneg, ?_⟩
  calc ∏ w ∈ S, (1 + g w) ≤ ∏ _w ∈ S, Real.exp M := by
        refine Finset.prod_le_prod₀ hnonneg fun w hw => ?_
        have h1 : 1 + g w ≤ 1 + M := by linarith [(abs_le.1 (hg w hw)).2]
        exact h1.trans (by linarith [Real.add_one_le_exp M])
    _ = (Real.exp M) ^ S.card := by simp
    _ = Real.exp ((S.card : ℝ) * M) := by rw [← Real.exp_nat_mul]

/-! ## Section 2: `batches`, `batAt`, `batOf`, `rtPre`, `extSet`, and `chkFwd` combinatorics -/

lemma getLastD_eq_getElem_of_length {α : Type*} {q : List α} {n : ℕ} (dflt : α)
    (hlen : q.length = n + 1) : q.getLastD dflt = q[n]'(by omega) := by
  have hne : q ≠ [] := by intro h; rw [h] at hlen; simp at hlen
  rw [SCLarge.LgL6Aux.getLastD_eq_getLast hne dflt, List.getLast_eq_getElem]
  congr 1; omega

/-- Consecutive non-empty batches tiling `[a, b)`. -/
def Contig (a b : ℕ) : List Bat → Prop
  | [] => a = b
  | B :: L => B.start = a ∧ 1 ≤ B.len ∧ Contig (B.start + B.len) b L

lemma Contig.append {a b c : ℕ} {L₁ L₂ : List Bat}
    (h1 : Contig a b L₁) (h2 : Contig b c L₂) : Contig a c (L₁ ++ L₂) := by
  induction L₁ generalizing a with
  | nil => simp only [Contig] at h1; simpa [h1] using h2
  | cons B L ih => exact ⟨h1.1, h1.2.1, ih h1.2.2⟩

lemma Contig.head_start {a b : ℕ} {L : List Bat} (h : Contig a b L) (hne : 0 < L.length) :
    L[0].start = a := by
  cases L with
  | nil => simp at hne
  | cons B L' => exact h.1

lemma Contig.len_pos {a b : ℕ} {L : List Bat} (h : Contig a b L) :
    ∀ i (hi : i < L.length), 1 ≤ L[i].len := by
  induction L generalizing a with
  | nil => intro i hi; simp at hi
  | cons B L' ih =>
    intro i hi
    cases i with
    | zero => exact h.2.1
    | succ i' => exact ih h.2.2 i' (by simpa using hi)

lemma Contig.step {a b : ℕ} {L : List Bat} (h : Contig a b L) :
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

lemma Contig.last_end {a b : ℕ} {L : List Bat} (h : Contig a b L) (hne : 0 < L.length) :
    L[L.length - 1].start + L[L.length - 1].len = b := by
  induction L generalizing a with
  | nil => simp at hne
  | cons B L' ih =>
    cases L' with
    | nil => exact h.2.2
    | cons B2 L'' =>
      simpa using ih h.2.2 (by simp)

lemma Contig.mono_start {a b : ℕ} {L : List Bat} (h : Contig a b L) :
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

lemma Contig.add_len_le_start {a b : ℕ} {L : List Bat} (h : Contig a b L)
    {i j : ℕ} (hi : i < L.length) (hj : j < L.length) (hlt : i < j) :
    L[i].start + L[i].len ≤ L[j].start := by
  have hi1 : i + 1 < L.length := by omega
  rw [h.step i hi1]
  exact h.mono_start hi1 hj (by omega)

lemma blkStart_zero {K NB : ℕ} (θ : RPar K NB) : blkStart θ 0 = 0 := by
  unfold blkStart; simp

lemma blkStart_succ {K NB : ℕ} (θ : RPar K NB) (h : Fin K) :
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

lemma blkStart_mono {K NB : ℕ} (θ : RPar K NB) {h₁ h₂ : ℕ} (hle : h₁ ≤ h₂) :
    blkStart θ h₁ ≤ blkStart θ h₂ := by
  unfold blkStart
  refine Finset.sum_le_sum fun h' _ => ?_
  split_ifs <;> omega

lemma parSet_len_bounds {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hc01 : c0 ≤ 1) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) (h : Fin K) :
    1 ≤ θ.1 h ∧ (θ.1 h : ℝ) ≤ (10 / c0) * (R : ℝ) ∧ nbIn R (θ.1 h) < nbMax c0 := by
  unfold parSet at hθ
  rw [Finset.mem_product, Fintype.mem_piFinset] at hθ
  have hlen := hθ.1 h
  unfold lenSet at hlen
  rw [Finset.mem_filter, Finset.mem_Icc] at hlen
  have hRpos : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have h5 : (1 : ℝ) ≤ 5 * (R : ℝ) / c0 := by
    rw [le_div_iff₀ hc0]; nlinarith
  have hge1 : 1 ≤ θ.1 h := by
    have : 1 ≤ ⌈5 * (R : ℝ) / c0⌉₊ := Nat.one_le_iff_ne_zero.2 fun hz => by
      have hceil := Nat.le_ceil (5 * (R : ℝ) / c0)
      rw [hz] at hceil; norm_num at hceil; linarith
    omega
  have hle : (θ.1 h : ℝ) ≤ (10 / c0) * (R : ℝ) := by
    have h1 : (θ.1 h : ℝ) ≤ (⌊10 * (R : ℝ) / c0⌋₊ : ℝ) := by exact_mod_cast hlen.1.2
    have h2 : (⌊10 * (R : ℝ) / c0⌋₊ : ℝ) ≤ 10 * (R : ℝ) / c0 := Nat.floor_le (by positivity)
    linarith [show 10 * (R : ℝ) / c0 = (10 / c0) * (R : ℝ) by ring]
  have hnb : nbIn R (θ.1 h) < nbMax c0 := by
    unfold nbIn nbMax
    have hM : θ.1 h ≤ ⌈10 / c0⌉₊ * R := by
      have h1 : (θ.1 h : ℝ) ≤ (⌈10 / c0⌉₊ : ℝ) * (R : ℝ) :=
        hle.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil (10 / c0)) (Nat.cast_nonneg R))
      exact_mod_cast h1
    have hlt : θ.1 h + R - 1 < (⌈10 / c0⌉₊ + 1) * R := by
      have : (⌈10 / c0⌉₊ + 1) * R = ⌈10 / c0⌉₊ * R + R := by ring
      omega
    exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  exact ⟨hge1, hle, hnb⟩

lemma parSet_dep_bounds {c0 : ℝ} {K R : ℕ} {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    (h : Fin K) (b : Fin (nbMax c0)) : 2 * R ≤ θ.2 h b ∧ θ.2 h b ≤ 3 * R := by
  unfold parSet at hθ
  rw [Finset.mem_product] at hθ
  have h2 := Fintype.mem_piFinset.1 hθ.2 h
  have h3 := Fintype.mem_piFinset.1 h2 b
  unfold depSet at h3
  exact Finset.mem_Icc.1 h3

lemma totLen_le_real {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hc01 : c0 ≤ 1) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) :
    (totLen θ : ℝ) ≤ (10 * (K : ℝ) / c0) * (R : ℝ) := by
  unfold totLen blkStart
  have hsum : ∑ h' : Fin K, (if (h' : ℕ) < K then θ.1 h' else 0) = ∑ h' : Fin K, θ.1 h' :=
    Finset.sum_congr rfl fun h' _ => if_pos h'.2
  rw [hsum, Nat.cast_sum]
  calc ∑ h' : Fin K, (θ.1 h' : ℝ) ≤ ∑ _h' : Fin K, (10 / c0) * (R : ℝ) :=
        Finset.sum_le_sum fun h' _ => (parSet_len_bounds hc0 hc01 hR hθ h').2.1
    _ = (K : ℝ) * ((10 / c0) * (R : ℝ)) := by simp
    _ = (10 * (K : ℝ) / c0) * (R : ℝ) := by ring

lemma totLen_le_Bc {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hc01 : c0 ≤ 1) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) :
    totLen θ ≤ Bc c0 K * R := by
  have h1 := totLen_le_real hc0 hc01 hR hθ
  have h2 : (10 * (K : ℝ) / c0) ≤ (Bc c0 K : ℝ) := by
    unfold Bc
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    have hle : 10 * (K : ℝ) / c0 ≤ 11 * (K : ℝ) / c0 := by gcongr; norm_num
    have hceil : 11 * (K : ℝ) / c0 ≤ (⌈11 * (K : ℝ) / c0⌉₊ : ℝ) := Nat.le_ceil _
    push_cast; linarith
  have h3 : (totLen θ : ℝ) ≤ (Bc c0 K : ℝ) * (R : ℝ) :=
    h1.trans (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg R))
  exact_mod_cast h3

lemma blockBats_contig {K NB : ℕ} (R : ℕ) (hR : 1 ≤ R) (θ : RPar K NB)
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
      rw [List.range_succ, List.map_append, List.map_singleton]
      have hlt : r * R < ℓ := by
        have h1 : (r + 1) * R ≤ m * R := Nat.mul_le_mul_right R hr
        have h3 : m * R ≤ ℓ + R - 1 := Nat.div_mul_le_self (ℓ + R - 1) R
        have h4 : (r + 1) * R = r * R + R := by ring
        omega
      have h1 := ih (by omega)
      rw [Nat.min_eq_left hlt.le] at h1
      refine h1.append ?_
      refine ⟨rfl, by dsimp only; omega, ?_⟩
      change blkStart θ h.1 + r * R + min R (ℓ - r * R) = blkStart θ h.1 + min ((r + 1) * R) ℓ
      have : (r + 1) * R = r * R + R := by ring
      omega
  simpa [Nat.min_eq_right hm_ge] using hstep m le_rfl

lemma batches_contig {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hc01 : c0 ≤ 1) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) :
    Contig 0 (totLen θ) (batches R θ) := by
  unfold batches totLen
  have hgen : ∀ n (hn : n ≤ K),
      Contig 0 (blkStart θ n)
        (((List.finRange K).take n).flatMap (fun h => (List.range (nbIn R (θ.1 h))).map (fun b =>
          ⟨h.1, blkStart θ h.1 + b * R, min R (θ.1 h - b * R), depAt θ R h b,
            decide (b + 1 = nbIn R (θ.1 h))⟩))) := by
    intro n
    induction n with
    | zero => intro _; simp [Contig, blkStart_zero]
    | succ n ih =>
      intro hn
      have htake : (List.finRange K).take (n + 1) = (List.finRange K).take n ++ [⟨n, hn⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp; omega)]
        simp
      rw [htake, List.flatMap_append, List.flatMap_singleton, blkStart_succ θ ⟨n, hn⟩]
      exact (ih (by omega)).append
        (blockBats_contig R hR θ ⟨n, hn⟩ (parSet_len_bounds hc0 hc01 hR hθ ⟨n, hn⟩).1)
  have hK := hgen K le_rfl
  rwa [List.take_of_length_le (by simp)] at hK

lemma batAt_eq_getElem {K NB : ℕ} (R : ℕ) (θ : RPar K NB) {k : ℕ} (hk : k < nBat R θ) :
    batAt R θ k = (batches R θ)[k] := by
  unfold batAt nBat at *
  exact List.getD_eq_getElem _ _ hk

lemma batAt_bounds {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hc01 : c0 ≤ 1) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {k : ℕ} (hk : k < nBat R θ) :
    let B := batAt R θ k
    1 ≤ B.len ∧ B.len ≤ R ∧ 2 * R ≤ B.dep ∧ B.dep ≤ 3 * R ∧ B.blk < K ∧
      blkStart θ B.blk ≤ B.start ∧ B.start + B.len ≤ blkStart θ (B.blk + 1) ∧
      B.start + B.len ≤ totLen θ := by
  have hc := batches_contig hc0 hc01 hR hθ
  have hmem : batAt R θ k ∈ batches R θ := by
    rw [batAt_eq_getElem R θ hk]; exact List.getElem_mem hk
  unfold batches at hmem
  rw [List.mem_flatMap] at hmem
  obtain ⟨h, _, hmem'⟩ := hmem
  rw [List.mem_map] at hmem'
  obtain ⟨b, hb, hBeq⟩ := hmem'
  rw [List.mem_range] at hb
  have hlen_pos : 1 ≤ (batAt R θ k).len := by
    rw [batAt_eq_getElem R θ hk]; exact hc.len_pos k hk
  have hlen_le : (batAt R θ k).len ≤ R := by rw [← hBeq]; exact Nat.min_le_left _ _
  have hnb := (parSet_len_bounds hc0 hc01 hR hθ h).2.2
  have hb_lt : b < nbMax c0 := lt_trans hb hnb
  have hdep_eq : (batAt R θ k).dep = θ.2 h ⟨b, hb_lt⟩ := by
    rw [← hBeq]; simp [depAt, hb_lt]
  have hdep := parSet_dep_bounds hθ h ⟨b, hb_lt⟩
  have hblk_eq : (batAt R θ k).blk = h.1 := by rw [← hBeq]
  have hst_eq : (batAt R θ k).start = blkStart θ h.1 + b * R := by rw [← hBeq]
  have hlen_eq : (batAt R θ k).len = min R (θ.1 h - b * R) := by rw [← hBeq]
  have hbr_le : b * R ≤ θ.1 h := by
    have hdiv : (θ.1 h + R - 1) / R = nbIn R (θ.1 h) := rfl
    have h1 : b + 1 ≤ (θ.1 h + R - 1) / R := by omega
    have h2 : (b + 1) * R ≤ θ.1 h + R - 1 := by
      have := Nat.mul_le_mul_right R h1
      have h3 := Nat.div_mul_le_self (θ.1 h + R - 1) R
      omega
    have : (b + 1) * R = b * R + R := by ring
    omega
  have hend_blk : (batAt R θ k).start + (batAt R θ k).len ≤ blkStart θ ((batAt R θ k).blk + 1) := by
    rw [hblk_eq, blkStart_succ θ h, hst_eq, hlen_eq]; omega
  have hend_tot : blkStart θ ((batAt R θ k).blk + 1) ≤ totLen θ :=
    blkStart_mono θ (by omega)
  refine ⟨hlen_pos, hlen_le, ?_, ?_, ?_, ?_, hend_blk, hend_blk.trans hend_tot⟩
  · rw [hdep_eq]; exact hdep.1
  · rw [hdep_eq]; exact hdep.2
  · rw [hblk_eq]; exact h.2
  · rw [hblk_eq, hst_eq]; omega

lemma batOf_eq {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hc01 : c0 ≤ 1) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {k s : ℕ} (hk : k < nBat R θ)
    (hs1 : (batAt R θ k).start ≤ s) (hs2 : s < (batAt R θ k).start + (batAt R θ k).len) :
    batOf R θ s = k := by
  have hc := batches_contig hc0 hc01 hR hθ
  set L := batches R θ with hLdef
  have hLlen : L.length = nBat R θ := rfl
  have hfilt : (L.filter (fun B => decide (B.start ≤ s))).length = k + 1 := by
    have hsplit : L = L.take (k + 1) ++ L.drop (k + 1) := (List.take_append_drop (k + 1) L).symm
    have htake : (L.take (k + 1)).filter (fun B => decide (B.start ≤ s)) = L.take (k + 1) := by
      rw [List.filter_eq_self]
      intro B hB
      rw [List.mem_iff_getElem] at hB
      obtain ⟨i, hi, rfl⟩ := hB
      rw [List.length_take, Nat.min_eq_left (by omega : k + 1 ≤ L.length)] at hi
      rw [List.getElem_take]
      have hst : (L[i]'(by omega)).start ≤ (L[k]'(by omega)).start :=
        hc.mono_start (by omega) (by omega) (by omega)
      have hLk : L[k]'(by omega) = batAt R θ k := by
        dsimp only [L]; exact (batAt_eq_getElem R θ hk).symm
      rw [hLk] at hst
      exact decide_eq_true (by omega)
    have hdrop : (L.drop (k + 1)).filter (fun B => decide (B.start ≤ s)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro B hB
      rw [List.mem_iff_getElem] at hB
      obtain ⟨i, hi, rfl⟩ := hB
      rw [List.length_drop] at hi
      rw [List.getElem_drop]
      have hgt := hc.add_len_le_start (by omega : k < L.length) (by omega : k + 1 + i < L.length) (by omega)
      have hLk : L[k]'(by omega) = batAt R θ k := by
        dsimp only [L]; exact (batAt_eq_getElem R θ hk).symm
      rw [hLk] at hgt
      simp only [decide_eq_true_eq, not_le]; omega
    conv_lhs => rw [hsplit]
    rw [List.filter_append, htake, hdrop, List.append_nil, List.length_take,
      Nat.min_eq_left (by omega : k + 1 ≤ L.length)]
  unfold batOf
  rw [← hLdef, hfilt]; omega

lemma exists_bat_covering {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hc01 : c0 ≤ 1) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {s : ℕ} (hs : s < totLen θ) :
    ∃ k < nBat R θ, (batAt R θ k).start ≤ s ∧ s < (batAt R θ k).start + (batAt R θ k).len := by
  have hc := batches_contig hc0 hc01 hR hθ
  have hgen : ∀ (a b : ℕ) (L : List Bat), Contig a b L → a ≤ s → s < b →
      ∃ i, ∃ hi : i < L.length, L[i].start ≤ s ∧ s < L[i].start + L[i].len := by
    intro a b L
    induction L generalizing a with
    | nil => intro h h1 h2; simp only [Contig] at h; omega
    | cons B L' ih =>
      intro h h1 h2
      by_cases hlt : s < B.start + B.len
      · exact ⟨0, by simp, by simp only [List.getElem_cons_zero]; rw [h.1]; exact h1, hlt⟩
      · obtain ⟨i, hi, hi1, hi2⟩ := ih (B.start + B.len) h.2.2 (by omega) h2
        exact ⟨i + 1, by simpa using Nat.succ_lt_succ hi, hi1, hi2⟩
  obtain ⟨k, hk, hk1, hk2⟩ := hgen 0 (totLen θ) (batches R θ) hc (Nat.zero_le s) hs
  exact ⟨k, hk, by rwa [batAt_eq_getElem R θ hk], by rwa [batAt_eq_getElem R θ hk]⟩

lemma batOf_covering {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hc01 : c0 ≤ 1) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {s : ℕ} (hs : s < totLen θ) :
    batOf R θ s < nBat R θ ∧
      (batAt R θ (batOf R θ s)).start ≤ s ∧
      s < (batAt R θ (batOf R θ s)).start + (batAt R θ (batOf R θ s)).len := by
  obtain ⟨k, hk, h1, h2⟩ := exists_bat_covering hc0 hc01 hR hθ hs
  have hEq := batOf_eq hc0 hc01 hR hθ hk h1 h2
  rw [hEq]; exact ⟨hk, h1, h2⟩

lemma batAt_le_of_start_lt {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hc01 : c0 ≤ 1) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {k k' i : ℕ}
    (hk : k < nBat R θ) (hk' : k' < nBat R θ) (hi : i ≤ (batAt R θ k).len)
    (hlt : (batAt R θ k').start < (batAt R θ k).start + i) : k' ≤ k := by
  by_contra hgt
  push Not at hgt
  have hc := batches_contig hc0 hc01 hR hθ
  have h1 := hc.add_len_le_start hk hk' hgt
  rw [batAt_eq_getElem R θ hk, batAt_eq_getElem R θ hk'] at hlt
  rw [batAt_eq_getElem R θ hk] at hi
  omega

lemma batAt_lt_of_start_lt_blkStart {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hc01 : c0 ≤ 1) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {k k' : ℕ}
    (hk : k < nBat R θ) (hk' : k' < nBat R θ)
    (hlt : (batAt R θ k').start < (batAt R θ k).start) : k' < k := by
  by_contra hge
  push Not at hge
  have hc := batches_contig hc0 hc01 hR hθ
  have h1 := hc.mono_start hk hk' hge
  rw [batAt_eq_getElem R θ hk, batAt_eq_getElem R θ hk'] at hlt
  omega

lemma batOf_le_of_lt_end {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hc01 : c0 ≤ 1) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {k s : ℕ}
    (hk : k < nBat R θ) (hs : s < (batAt R θ k).start + (batAt R θ k).len) :
    batOf R θ s ≤ k := by
  have htot := (batAt_bounds hc0 hc01 hR hθ hk).2.2.2.2.2.2.2
  have hcov := batOf_covering hc0 hc01 hR hθ (lt_of_lt_of_le hs htot)
  exact batAt_le_of_start_lt hc0 hc01 hR hθ hk hcov.1 le_rfl (lt_of_le_of_lt hcov.2.1 hs)

section RouteHelpers

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma rtPre_props {a₀ x : V} {M : ℕ} {u : List V} (hu : u ∈ rtPre G a₀ x M) :
    u.head? = some x ∧ u.Nodup ∧ u.IsChain G.Adj ∧ u.length = M + 1 ∧ a₀ ∉ u := by
  unfold rtPre at hu
  rw [Finset.mem_filter, Walks.mem_pfrom] at hu
  exact ⟨hu.1.1, hu.1.2.1, hu.1.2.2, hu.2.1, hu.2.2⟩

lemma rtPre_take {a₀ x : V} {M t : ℕ} {u : List V} (hu : u ∈ rtPre G a₀ x M) (ht : t ≤ M) :
    u.take (t + 1) ∈ rtPre G a₀ x t := by
  obtain ⟨hh, hnd, hch, hlen, ha0⟩ := rtPre_props G hu
  unfold rtPre
  rw [Finset.mem_filter, Walks.mem_pfrom]
  refine ⟨⟨?_, hnd.take, hch.take (t + 1)⟩, ?_, fun h => ha0 (List.mem_of_mem_take h)⟩
  · rw [List.head?_take, if_neg (by omega)]; exact hh
  · rw [List.length_take, hlen]; omega

lemma extSet_props {a₀ x : V} {u u' : List V} {j : ℕ} (hu' : u' ∈ extSet G a₀ x u j) :
    u' ∈ rtPre G a₀ x (u.length - 1 + j) ∧ u <+: u' := by
  unfold extSet at hu'
  exact Finset.mem_filter.1 hu'

lemma vtx_eq_getElem {x : V} {u : List V} {t : ℕ} (ht : t < u.length) :
    vtx x u t = u[t] := List.getD_eq_getElem u x ht

lemma prd_eq_getElem {a₀ : V} {u : List V} {t : ℕ} (ht0 : 1 ≤ t) (ht : t - 1 < u.length) :
    prd a₀ u t = u[t - 1] := by
  unfold prd; rw [if_neg (by omega)]; exact List.getD_eq_getElem u a₀ ht

lemma vtx_zero_eq {x : V} {u : List V} (hh : u.head? = some x) : vtx x u 0 = x := by
  cases u with
  | nil => simp at hh
  | cons a rest => simp at hh; subst hh; rfl

lemma vtx_eq_of_prefix {x : V} {u₁ u₂ : List V} (hp : u₁ <+: u₂) {t : ℕ} (ht : t < u₁.length) :
    vtx x u₁ t = vtx x u₂ t := by
  obtain ⟨r, rfl⟩ := hp
  rw [vtx_eq_getElem ht, vtx_eq_getElem (by simp; omega), List.getElem_append_left ht]

lemma prd_eq_of_prefix {a₀ : V} {u₁ u₂ : List V} (hp : u₁ <+: u₂) {t : ℕ} (ht : t ≤ u₁.length) :
    prd a₀ u₁ t = prd a₀ u₂ t := by
  by_cases ht0 : t = 0
  · subst ht0; simp [prd]
  · obtain ⟨r, rfl⟩ := hp
    rw [prd_eq_getElem (by omega) (by omega), prd_eq_getElem (by omega) (by simp; omega),
      List.getElem_append_left (by omega)]

lemma retInt_eq_of_prefix {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hc01 : c0 ≤ 1) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {a₀ x : V} {u₁ u₂ : List V}
    (hp : u₁ <+: u₂) {k : ℕ} (hk : k < nBat R θ) (hlen : (batAt R θ k).start < u₁.length) :
    retInt G R θ a₀ x u₁ k = retInt G R θ a₀ x u₂ k := by
  have hc := batches_contig hc0 hc01 hR hθ
  unfold retInt
  refine Finset.biUnion_congr rfl fun k' hk' => ?_
  rw [Finset.mem_range] at hk'
  have hk'n : k' < nBat R θ := by omega
  have hstep := hc.add_len_le_start hk'n hk hk'
  rw [← batAt_eq_getElem R θ hk'n, ← batAt_eq_getElem R θ hk] at hstep
  have hst' : (batAt R θ k').start ≤ (batAt R θ k).start := by omega
  rw [prd_eq_of_prefix hp (by omega), vtx_eq_of_prefix hp (by omega),
    prd_eq_of_prefix hp (by omega), vtx_eq_of_prefix hp (by omega)]

lemma bInt_eq_of_prefix {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hc01 : c0 ≤ 1) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {a₀ x : V} {u₁ u₂ : List V}
    (hp : u₁ <+: u₂) {k : ℕ} (hk : k < nBat R θ) (hlen : (batAt R θ k).start < u₁.length) :
    bInt G R θ a₀ x u₁ k = bInt G R θ a₀ x u₂ k := by
  unfold bInt
  rw [retInt_eq_of_prefix G hc0 hc01 hR hθ hp hk hlen,
    prd_eq_of_prefix hp (by omega), vtx_eq_of_prefix hp hlen]

lemma chkAt_iff_of_prefix {d : ℕ} {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hc01 : c0 ≤ 1) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {W : V → ℝ} {O : Finset V} {a₀ x : V}
    {u₁ u₂ : List V} (hp : u₁ <+: u₂) {k : ℕ} (hk : k < nBat R θ)
    (hlen : (batAt R θ k).start < u₁.length) :
    chkAt G d c0 W O R θ a₀ x u₁ k ↔ chkAt G d c0 W O R θ a₀ x u₂ k := by
  obtain ⟨r, rfl⟩ := hp
  have htake : (u₁ ++ r).take ((batAt R θ k).start + 1) = u₁.take ((batAt R θ k).start + 1) :=
    List.take_append_of_le_length (by omega)
  unfold chkAt chkPre
  rw [htake,
    prd_eq_of_prefix ⟨r, rfl⟩ (by omega),
    vtx_eq_of_prefix ⟨r, rfl⟩ hlen,
    retInt_eq_of_prefix G hc0 hc01 hR hθ ⟨r, rfl⟩ hk hlen]

lemma liveAt_iff_of_prefix {d : ℕ} {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hc01 : c0 ≤ 1) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {W : V → ℝ} {O : Finset V} {a₀ x : V}
    {u₁ u₂ : List V} (hp : u₁ <+: u₂) {k : ℕ} (hk : k < nBat R θ)
    (hlen : (batAt R θ k).start < u₁.length) :
    liveAt G d c0 W O R θ a₀ x u₁ k ↔ liveAt G d c0 W O R θ a₀ x u₂ k := by
  have hc := batches_contig hc0 hc01 hR hθ
  constructor <;> intro h k' hk'
  · have hk'n : k' < nBat R θ := by omega
    have hst : (batAt R θ k').start ≤ (batAt R θ k).start := by
      rw [batAt_eq_getElem R θ hk'n, batAt_eq_getElem R θ hk]; exact hc.mono_start hk'n hk hk'
    exact (chkAt_iff_of_prefix G hc0 hc01 hR hθ hp hk'n (by omega)).1 (h k' hk')
  · have hk'n : k' < nBat R θ := by omega
    have hst : (batAt R θ k').start ≤ (batAt R θ k).start := by
      rw [batAt_eq_getElem R θ hk'n, batAt_eq_getElem R θ hk]; exact hc.mono_start hk'n hk hk'
    exact (chkAt_iff_of_prefix G hc0 hc01 hR hθ hp hk'n (by omega)).2 (h k' hk')

lemma gRef_eq_of_prefix {d K NB : ℕ} {R : ℕ} {θ : RPar K NB} {x : V} {u₁ u₂ : List V}
    (hp : u₁ <+: u₂) {s : ℕ} (hs : s < u₁.length) (w : V) (σ : V → Bool) :
    gRef d G R θ x u₁ s w σ = gRef d G R θ x u₂ s w σ := by
  unfold gRef
  rw [vtx_eq_of_prefix hp hs]

lemma aRef_eq_of_prefix {d K NB : ℕ} {R : ℕ} {θ : RPar K NB} {a₀ x : V} {u₁ u₂ : List V}
    (hp : u₁ <+: u₂) (σ : V → Bool) :
    ∀ s < u₁.length, aRef d G R θ a₀ x u₁ σ s = aRef d G R θ a₀ x u₂ σ s := by
  intro s
  induction s with
  | zero => intro _; rfl
  | succ s ih =>
    intro hs
    simp only [aRef]
    rw [ih (by omega), prd_eq_of_prefix hp (by omega), vtx_eq_of_prefix hp (by omega),
      vtx_eq_of_prefix hp hs]
    have hg : (fun w => gRef d G R θ x u₁ s w σ) =
        (fun w => gRef d G R θ x u₂ s w σ) :=
      funext fun w => gRef_eq_of_prefix G hp (by omega) w σ
    rw [hg]

lemma T0Ref_eq_of_prefix {d K NB : ℕ} {R : ℕ} {θ : RPar K NB} {a₀ x : V} {u₁ u₂ : List V}
    (hp : u₁ <+: u₂) {s : ℕ} (hs : s + 1 < u₁.length) (σ : V → Bool) :
    T0Ref d G R θ a₀ x u₁ s σ = T0Ref d G R θ a₀ x u₂ s σ := by
  unfold T0Ref
  rw [aRef_eq_of_prefix G hp σ s (by omega), prd_eq_of_prefix hp (by omega),
    vtx_eq_of_prefix hp (by omega), vtx_eq_of_prefix hp hs]
  refine congrArg (fun z : ℝ => (1 + aRef d G R θ a₀ x u₂ σ s) * z) ?_
  refine intervalIntegral.integral_congr fun t _ => Finset.prod_congr rfl fun w _ => ?_
  rw [gRef_eq_of_prefix G hp (by omega)]

lemma stepF_eq_of_prefix {d : ℕ} {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hc01 : c0 ≤ 1) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) (lam : V → ℝ) {a₀ x : V}
    {u₁ u₂ : List V} (hp : u₁ <+: u₂) {s : ℕ} (hs_tot : s < totLen θ) (hs : s + 1 < u₁.length)
    (σ : V → Bool) :
    stepF G d lam R θ a₀ x u₁ s σ = stepF G d lam R θ a₀ x u₂ s σ := by
  have hcov := batOf_covering hc0 hc01 hR hθ hs_tot
  unfold stepF
  rw [bInt_eq_of_prefix G hc0 hc01 hR hθ hp hcov.1 (by omega),
    prd_eq_of_prefix hp (by omega), vtx_eq_of_prefix hp (by omega), vtx_eq_of_prefix hp hs]

lemma partP_eq_of_prefix {d : ℕ} {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hc01 : c0 ≤ 1) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) (lam : V → ℝ) {a₀ x : V}
    {u₁ u₂ : List V} (hp : u₁ <+: u₂) {t₀ t₁ : ℕ} (ht₁_tot : t₁ ≤ totLen θ)
    (ht₁ : t₁ < u₁.length) (σ : V → Bool) :
    partP G d lam R θ a₀ x u₁ t₀ t₁ σ = partP G d lam R θ a₀ x u₂ t₀ t₁ σ := by
  unfold partP
  refine Finset.prod_congr rfl fun s hs => ?_
  rw [Finset.mem_Ico] at hs
  exact stepF_eq_of_prefix G hc0 hc01 hR hθ lam hp (by omega) (by omega) σ

lemma rtPre_adj_prd_vtx {a₀ x : V} (hadj : G.Adj a₀ x) {M : ℕ} {u : List V}
    (hu : u ∈ rtPre G a₀ x M) {s : ℕ} (hs : s ≤ M) :
    G.Adj (prd a₀ u s) (vtx x u s) := by
  obtain ⟨hh, _, hch, hlen, _⟩ := rtPre_props G hu
  cases s with
  | zero => rw [vtx_zero_eq hh]; simpa [prd] using hadj
  | succ s' =>
    rw [prd_eq_getElem (by omega) (by omega), vtx_eq_getElem (by omega)]
    exact List.isChain_iff_getElem.1 hch s' (by omega)

lemma rtPre_next_mem_kidsF {a₀ x : V} (hadj : G.Adj a₀ x) {M : ℕ} {u : List V}
    (hu : u ∈ rtPre G a₀ x M) {s : ℕ} (hs : s < M) :
    vtx x u (s + 1) ∈ kidsF G (prd a₀ u s) (vtx x u s) := by
  obtain ⟨_, hnd, hch, hlen, ha0⟩ := rtPre_props G hu
  unfold kidsF
  rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset]
  refine ⟨?_, ?_⟩
  · cases s with
    | zero =>
      simp only [prd, ↓reduceIte]
      rw [vtx_eq_getElem (by omega)]
      intro heq; exact ha0 (heq ▸ List.getElem_mem (by omega))
    | succ s' =>
      rw [vtx_eq_getElem (by omega), prd_eq_getElem (by omega) (by omega)]
      intro heq
      have := (List.nodup_iff_injective_getElem.1 hnd) (a₁ := ⟨s' + 2, by omega⟩)
        (a₂ := ⟨s', by omega⟩) heq
      simp at this
  · rw [vtx_eq_getElem (by omega), vtx_eq_getElem (by omega)]
    exact List.isChain_iff_getElem.1 hch s (by omega)

lemma kidsF_card_le {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d + 1) {p z : V} (hadj : G.Adj p z) :
    (kidsF G p z).card ≤ d := by
  unfold kidsF
  have hm : p ∈ G.neighborFinset z := (SimpleGraph.mem_neighborFinset G z p).2 hadj.symm
  rw [Finset.card_erase_of_mem hm, SimpleGraph.card_neighborFinset_eq_degree]
  have := hdeg z; omega

/-- Route segment `[prd a₀ u t₀, vtx x u t₀, ..., vtx x u (t₀ + j)]`. -/
def routeSeg (a₀ : V) (u : List V) (t₀ j : ℕ) : List V :=
  prd a₀ u t₀ :: (u.drop t₀).take (j + 1)

lemma routeSeg_length {a₀ : V} {u : List V} {M t₀ j : ℕ} (hlen : u.length = M + 1)
    (h : t₀ + j ≤ M) : (routeSeg a₀ u t₀ j).length = j + 2 := by
  unfold routeSeg
  simp only [List.length_cons, List.length_take, List.length_drop, hlen]
  omega

lemma routeSeg_getElem {a₀ x : V} {u : List V} {M t₀ j : ℕ} (hlen : u.length = M + 1)
    (h : t₀ + j ≤ M) {i : ℕ} (hi : i < (routeSeg a₀ u t₀ j).length) :
    (routeSeg a₀ u t₀ j)[i] = if i = 0 then prd a₀ u t₀ else vtx x u (t₀ + i - 1) := by
  have hlen' := routeSeg_length (a₀ := a₀) hlen h
  cases i with
  | zero => simp [routeSeg]
  | succ i' =>
    simp only [routeSeg, List.getElem_cons_succ, List.getElem_take, List.getElem_drop,
      Nat.succ_ne_zero, ↓reduceIte]
    rw [vtx_eq_getElem (by omega)]
    congr 1

lemma routeSeg_getLastD {a₀ x : V} {u : List V} {M t₀ j : ℕ} (hlen : u.length = M + 1)
    (h : t₀ + j ≤ M) (dflt : V) :
    (routeSeg a₀ u t₀ j).getLastD dflt = vtx x u (t₀ + j) := by
  have hqlen := routeSeg_length (a₀ := a₀) hlen h
  rw [getLastD_eq_getElem_of_length dflt hqlen,
    routeSeg_getElem (x := x) hlen h (i := j + 1) (by omega)]
  simp only [Nat.succ_ne_zero, ↓reduceIte]
  congr 1

lemma routeSeg_prev {a₀ x : V} {u : List V} {M t₀ j : ℕ} (hlen : u.length = M + 1)
    (h : t₀ + j ≤ M) (dflt : V) :
    (routeSeg a₀ u t₀ j).getD j dflt = prd a₀ u (t₀ + j) := by
  have hqlen := routeSeg_length (a₀ := a₀) hlen h
  rw [List.getD_eq_getElem _ _ (by omega : j < (routeSeg a₀ u t₀ j).length),
    routeSeg_getElem (x := x) hlen h (i := j) (by omega)]
  split_ifs with hj0
  · subst hj0; simp
  · rw [vtx_eq_getElem (by omega), prd_eq_getElem (by omega) (by omega)]

lemma routeSeg_mem_fwdPaths {a₀ x : V} (hadj : G.Adj a₀ x) {M t₀ j : ℕ} {u : List V}
    (hu : u ∈ rtPre G a₀ x M) (h : t₀ + j ≤ M) :
    routeSeg a₀ u t₀ j ∈ SCLarge.fwdPaths G (prd a₀ u t₀) (vtx x u t₀) j := by
  obtain ⟨hh, hnd, hch, hlen, ha0⟩ := rtPre_props G hu
  have hqlen := routeSeg_length (a₀ := a₀) hlen h
  unfold SCLarge.fwdPaths
  rw [Finset.mem_filter, Walks.mem_pfrom]
  refine ⟨⟨rfl, ?_, ?_⟩, hqlen, ?_⟩
  · -- Nodup
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ heq
    simp only [Fin.mk.injEq]
    dsimp only at heq
    rw [routeSeg_getElem (x := x) hlen h hi₁, routeSeg_getElem (x := x) hlen h hi₂] at heq
    split_ifs at heq with h1 h2 h2
    · omega
    · rw [vtx_eq_getElem (by omega)] at heq
      cases t₀ with
      | zero =>
        simp only [prd, ↓reduceIte] at heq
        exact absurd (heq ▸ List.getElem_mem (by omega)) ha0
      | succ t₀' =>
        rw [prd_eq_getElem (by omega) (by omega)] at heq
        have := (List.nodup_iff_injective_getElem.1 hnd) (a₁ := ⟨t₀', by omega⟩)
          (a₂ := ⟨t₀' + 1 + i₂ - 1, by omega⟩) heq
        simp at this; omega
    · rw [vtx_eq_getElem (by omega)] at heq
      cases t₀ with
      | zero =>
        simp only [prd, ↓reduceIte] at heq
        exact absurd (heq.symm ▸ List.getElem_mem (by omega)) ha0
      | succ t₀' =>
        rw [prd_eq_getElem (by omega) (by omega)] at heq
        have := (List.nodup_iff_injective_getElem.1 hnd) (a₁ := ⟨t₀' + 1 + i₁ - 1, by omega⟩)
          (a₂ := ⟨t₀', by omega⟩) heq
        simp at this; omega
    · rw [vtx_eq_getElem (by omega), vtx_eq_getElem (by omega)] at heq
      have := (List.nodup_iff_injective_getElem.1 hnd)
        (a₁ := ⟨t₀ + i₁ - 1, by omega⟩) (a₂ := ⟨t₀ + i₂ - 1, by omega⟩) heq
      simp at this; omega
  · -- IsChain
    rw [List.isChain_iff_getElem]
    intro i hi
    rw [routeSeg_getElem (x := x) hlen h (by omega),
      routeSeg_getElem (x := x) hlen h (by omega)]
    by_cases h1 : i = 0
    · subst h1
      simp only [↓reduceIte, Nat.succ_ne_zero, zero_add, Nat.add_sub_cancel]
      exact rtPre_adj_prd_vtx G hadj hu (by omega : t₀ ≤ M)
    · simp only [h1, ↓reduceIte, Nat.succ_ne_zero]
      rw [vtx_eq_getElem (by omega), vtx_eq_getElem (by omega)]
      have heq : u[t₀ + (i + 1) - 1]'(by omega) = u[(t₀ + i - 1) + 1]'(by omega) := by
        congr 1; omega
      rw [heq]
      exact List.isChain_iff_getElem.1 hch (t₀ + i - 1) (by omega)
  · -- second element is `vtx x u t₀`
    rw [List.getElem?_eq_getElem (by omega : 1 < (routeSeg a₀ u t₀ j).length),
      routeSeg_getElem (x := x) hlen h (i := 1) (by omega)]
    simp

lemma prd_mem_inc {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hc01 : c0 ≤ 1) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {a₀ x : V} (hadj : G.Adj a₀ x)
    {k M : ℕ} (hk : k < nBat R θ) {u : List V} (hu : u ∈ rtPre G a₀ x M)
    (hM : (batAt R θ k).start ≤ M) :
    prd a₀ u (batAt R θ k).start ∈ insert a₀ (retInt G R θ a₀ x u k) := by
  have hc := batches_contig hc0 hc01 hR hθ
  cases k with
  | zero =>
    have h0 : (batAt R θ 0).start = 0 := by
      rw [batAt_eq_getElem R θ hk]; exact hc.head_start hk
    rw [h0]; simp [prd]
  | succ k'' =>
    apply Finset.mem_insert_of_mem
    unfold retInt
    rw [Finset.mem_biUnion]
    refine ⟨k'', Finset.mem_range.2 (Nat.lt_succ_self _), ?_⟩
    rw [Finset.mem_sdiff]
    have hk''n : k'' < nBat R θ := by omega
    have hbnd := batAt_bounds hc0 hc01 hR hθ hk''n
    have hstep : (batAt R θ k'').start + (batAt R θ k'').len = (batAt R θ (k'' + 1)).start := by
      rw [batAt_eq_getElem R θ hk''n, batAt_eq_getElem R θ hk]
      exact hc.step k'' hk
    obtain ⟨_, _, _, hlen, _⟩ := rtPre_props G hu
    constructor
    · unfold fwdSet
      rw [Finset.mem_biUnion]
      refine ⟨(batAt R θ k'').len - 1, Finset.mem_range.2 (by omega), ?_⟩
      rw [Finset.mem_image]
      refine ⟨routeSeg a₀ u (batAt R θ k'').start ((batAt R θ k'').len - 1),
        routeSeg_mem_fwdPaths G hadj hu (by omega), ?_⟩
      rw [routeSeg_getLastD (x := x) hlen (by omega), vtx_eq_getElem (by omega),
        prd_eq_getElem (by omega) (by omega)]
      congr 1; omega
    · rw [hstep]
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
        rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, hqlen,
          show j + 2 - 1 = j + 1 by omega, List.getElem?_eq_getElem (by omega)] at hqlast
        simpa using hqlast
      have hinj := (List.nodup_iff_injective_getElem.1 hqnd) (a₁ := ⟨j + 1, by omega⟩)
        (a₂ := ⟨0, by omega⟩) (hql.trans hq0.symm)
      simp at hinj

lemma fwdPath_extend {d D r : ℕ} {O Inc : Finset V} {p₀ v₀ z : V}
    (hchk : chkFwd G d O Inc p₀ v₀ D) (hp0 : p₀ ∈ Inc)
    {q : List V} (hq : q ∈ SCLarge.fwdPaths G p₀ v₀ r) (hr : r < D)
    (hz : z ∈ (G.neighborFinset (q.getLastD p₀)).erase (q.getD r p₀)) :
    q ++ [z] ∈ SCLarge.fwdPaths G p₀ v₀ (r + 1) := by
  have hq' := hq
  unfold SCLarge.fwdPaths at hq'
  rw [Finset.mem_filter, Walks.mem_pfrom] at hq'
  obtain ⟨⟨hqhead, hqnd, hqch⟩, hqlen, hq1⟩ := hq'
  set y := q.getLastD p₀ with hydef
  have hy_eq : q[r + 1]'(by omega) = y := (getLastD_eq_getElem_of_length p₀ hqlen).symm
  have hprev_eq : q.getD r p₀ = q[r]'(by omega) := List.getD_eq_getElem q p₀ (by omega)
  rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset, hprev_eq] at hz
  obtain ⟨hzne, hadj_yz⟩ := hz
  have hz_not_mem : z ∉ q := by
    intro hzm
    rw [List.mem_iff_getElem] at hzm
    obtain ⟨i, hi, hqi⟩ := hzm
    by_cases hi_last : i = r + 1
    · subst hi_last; rw [hy_eq] at hqi; exact G.ne_of_adj hadj_yz hqi
    · by_cases hi_prev : i = r
      · subst hi_prev; exact hzne hqi.symm
      · by_cases hi0 : i = 0
        · subst hi0
          have hq0 : q[0]'(by omega) = p₀ := by
            have := List.head?_eq_getElem? (l := q)
            rw [hqhead, List.getElem?_eq_getElem (by omega : 0 < q.length)] at this
            exact Option.some.inj this.symm
          have hno := (hchk.2.2 r (by omega) (by omega) q hq).2.2 p₀ hp0
          have hzp0 : z = p₀ := hqi.symm.trans hq0
          rw [hzp0] at hadj_yz
          exact hno hadj_yz
        · let q2 : List V := q.take (i + 1) ++ [y]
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
            simp at hinj; omega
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
          have hq2_last : q2.getLastD p₀ = q.getLastD p₀ := by simp [q2, hydef]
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

lemma fwdPath_kids_card {d D r : ℕ} {O Inc : Finset V} {p₀ v₀ : V}
    (hchk : chkFwd G d O Inc p₀ v₀ D) {q : List V} (hq : q ∈ SCLarge.fwdPaths G p₀ v₀ r)
    (hr : r < D) :
    ((G.neighborFinset (q.getLastD p₀)).erase (q.getD r p₀)).card = d := by
  have hdeg : G.degree (q.getLastD p₀) = d + 1 := hchk.1 r hr q hq
  unfold SCLarge.fwdPaths at hq
  rw [Finset.mem_filter, Walks.mem_pfrom] at hq
  obtain ⟨⟨_, _, hqch⟩, hqlen, _⟩ := hq
  have hy_eq : q[r + 1]'(by omega) = q.getLastD p₀ := (getLastD_eq_getElem_of_length p₀ hqlen).symm
  have hprev_eq : q.getD r p₀ = q[r]'(by omega) := List.getD_eq_getElem q p₀ (by omega)
  have hadj : G.Adj (q.getLastD p₀) (q.getD r p₀) := by
    rw [← hy_eq, hprev_eq]
    exact (List.isChain_iff_getElem.1 hqch r (by omega)).symm
  rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G _ _).2 hadj),
    SimpleGraph.card_neighborFinset_eq_degree, hdeg]
  omega

/-- Every earlier route vertex `vtx x u r` (`r < (batAt R θ k).start`) belongs to `retInt ... k`
when `liveAt ... u k` holds. -/
lemma vtx_lt_mem_retInt {d : ℕ} {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hc01 : c0 ≤ 1) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {W : V → ℝ} {O : Finset V}
    {a₀ x : V} (hadj : G.Adj a₀ x) {k M : ℕ} (hk : k < nBat R θ)
    {u : List V} (hu : u ∈ rtPre G a₀ x M) (hM : (batAt R θ k).start ≤ M)
    (hlive : liveAt G d c0 W O R θ a₀ x u k) {r : ℕ} (hr : r < (batAt R θ k).start) :
    vtx x u r ∈ retInt G R θ a₀ x u k := by
  have hc := batches_contig hc0 hc01 hR hθ
  have htot := (batAt_bounds hc0 hc01 hR hθ hk).2.2.2.2.2.2.2
  have hcov := batOf_covering hc0 hc01 hR hθ (lt_of_lt_of_le hr (by omega))
  set k'' := batOf R θ r with hk''def
  have hk''n : k'' < nBat R θ := hcov.1
  have hk''lt : k'' < k :=
    batAt_lt_of_start_lt_blkStart hc0 hc01 hR hθ hk hk''n (lt_of_le_of_lt hcov.2.1 hr)
  have hbnd := batAt_bounds hc0 hc01 hR hθ hk''n
  set st'' := (batAt R θ k'').start
  set len'' := (batAt R θ k'').len
  set dep'' := (batAt R θ k'').dep
  have hlen''1 : 1 ≤ len'' := hbnd.1
  have hlen''R : len'' ≤ R := hbnd.2.1
  have hdep''2 : 2 * R ≤ dep'' := hbnd.2.2.1
  have hdep''3 : dep'' ≤ 3 * R := hbnd.2.2.2.1
  have hst''r : st'' ≤ r := hcov.2.1
  have hr_lt : r < st'' + len'' := hcov.2.2
  have hend_le : st'' + len'' ≤ (batAt R θ k).start := by
    have h1 := hc.add_len_le_start hk''n hk hk''lt
    rwa [← batAt_eq_getElem R θ hk''n, ← batAt_eq_getElem R θ hk] at h1
  obtain ⟨_, hnd, _, hlen, ha0⟩ := rtPre_props G hu
  unfold retInt
  rw [Finset.mem_biUnion]
  refine ⟨k'', Finset.mem_range.2 hk''lt, Finset.mem_sdiff.2 ⟨?_, ?_⟩⟩
  · -- Membership in `fwdSet` of batch `k''`
    unfold fwdSet
    rw [Finset.mem_biUnion]
    refine ⟨r - st'', Finset.mem_range.2 (by omega), Finset.mem_image.2 ?_⟩
    refine ⟨routeSeg a₀ u st'' (r - st''), routeSeg_mem_fwdPaths G hadj hu (by omega), ?_⟩
    rw [routeSeg_getLastD (x := x) hlen (by omega)]
    congr 1; omega
  · -- Non-membership in the dropped `fwdSet` at `st'' + len''`
    intro hmem
    unfold fwdSet at hmem
    rw [Finset.mem_biUnion] at hmem
    obtain ⟨j, hj, hjmem⟩ := hmem
    rw [Finset.mem_range] at hj
    rw [Finset.mem_image] at hjmem
    obtain ⟨q', hq', hq'last⟩ := hjmem
    have hq'_copy := hq'
    unfold SCLarge.fwdPaths at hq'
    rw [Finset.mem_filter, Walks.mem_pfrom] at hq'
    obtain ⟨⟨hq'head, hq'nd, hq'ch⟩, hq'len, hq'1⟩ := hq'
    set seg := routeSeg a₀ u st'' (len'' - 1) with hsegdef
    have hseg_len : seg.length = len'' + 1 := by
      have h1 := routeSeg_length (a₀ := a₀) hlen (t₀ := st'') (j := len'' - 1) (by omega)
      rw [hsegdef, h1]; omega
    have hseg_mem : seg ∈ SCLarge.fwdPaths G (prd a₀ u st'') (vtx x u st'') (len'' - 1) :=
      routeSeg_mem_fwdPaths G hadj hu (by omega)
    have hvr_mem_seg : vtx x u r ∈ seg := by
      rw [List.mem_iff_getElem]
      refine ⟨r - st'' + 1, by omega, ?_⟩
      simp only [hsegdef]
      rw [routeSeg_getElem (x := x) hlen (by omega) (by rw [← hsegdef]; omega)]
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      congr 1; omega
    -- `q'[j + 1] = vtx x u r ∈ seg`
    have hq'last_eq : q'[j + 1]'(by omega) = vtx x u r :=
      (getLastD_eq_getElem_of_length _ hq'len).symm.trans hq'last
    -- Find the smallest index `m ≥ 1` (`1 ≤ m ≤ j + 1`) with `q'[m] ∈ seg`
    have hex : ∃ m : ℕ, ∃ hm : m < q'.length, 1 ≤ m ∧ q'[m] ∈ seg :=
      ⟨j + 1, by omega, by omega, hq'last_eq.symm ▸ hvr_mem_seg⟩
    classical
    let P : ℕ → Prop := fun m => ∃ hm : m < q'.length, 1 ≤ m ∧ q'[m] ∈ seg
    have hexP : ∃ m, P m := hex
    set m := Nat.find hexP with hmdef
    obtain ⟨hm_lt, hm_ge1, hqm_seg⟩ := Nat.find_spec hexP
    have hm_min : ∀ t, 1 ≤ t → t < m → ∀ ht : t < q'.length, q'[t] ∉ seg := fun t ht1 htm ht hts =>
      Nat.find_min hexP htm ⟨ht, ht1, hts⟩
    -- Check `m ≥ 2` since `q'[1] = vtx x u (st'' + len'') ∉ seg`
    have hq'1_eq : q'[1]'(by omega) = vtx x u (st'' + len'') := by
      rw [List.getElem?_eq_getElem (by omega)] at hq'1
      exact Option.some.inj hq'1
    have hq'0_eq : q'[0]'(by omega) = prd a₀ u (st'' + len'') := by
      have := List.head?_eq_getElem? (l := q')
      rw [hq'head, List.getElem?_eq_getElem (by omega : 0 < q'.length)] at this
      exact Option.some.inj this.symm
    have hq'1_notin : q'[1]'(by omega) ∉ seg := by
      rw [hq'1_eq, List.mem_iff_getElem]
      rintro ⟨idx, hidx, hseg_idx⟩
      simp only [hsegdef] at hseg_idx
      rw [routeSeg_getElem (x := x) hlen (by omega) hidx] at hseg_idx
      split_ifs at hseg_idx with h0
      · by_cases hst0 : st'' = 0
        · rw [hst0] at hseg_idx
          simp only [prd, ↓reduceIte, zero_add] at hseg_idx
          rw [vtx_eq_getElem (by omega)] at hseg_idx
          apply ha0
          rw [hseg_idx]
          exact List.getElem_mem (by omega)
        · rw [prd_eq_getElem (by omega) (by omega), vtx_eq_getElem (by omega)] at hseg_idx
          have := (List.nodup_iff_injective_getElem.1 hnd) (a₁ := ⟨st'' - 1, by omega⟩)
            (a₂ := ⟨st'' + len'', by omega⟩) hseg_idx
          simp at this; omega
      · rw [vtx_eq_getElem (by omega), vtx_eq_getElem (by omega)] at hseg_idx
        have := (List.nodup_iff_injective_getElem.1 hnd)
          (a₁ := ⟨st'' + idx - 1, by omega⟩) (a₂ := ⟨st'' + len'', by omega⟩) hseg_idx
        simp at this; omega
    have hm_ge2 : 2 ≤ m := by
      by_contra hlt
      have hm1 : m = 1 := by omega
      have hqm' : q'[1]'(by omega) ∈ seg := by
        simpa [← hmdef, hm1] using hqm_seg
      exact hq'1_notin hqm'
    -- Build `q1 := seg ++ (q'.drop 1).take (m - 1)` in `fwdPaths G (prd st'') (vtx st'') (len'' - 1 + (m - 1))`
    let tail_seg : List V := (q'.drop 1).take (m - 1)
    let q1 : List V := seg ++ tail_seg
    have htail_len : tail_seg.length = m - 1 := by
      simp [tail_seg, hq'len]; omega
    have htail_get : ∀ t (ht : t < tail_seg.length), tail_seg[t] = q'[t + 1]'(by omega) := by
      intro t ht
      simp [tail_seg]
    have hseg_last : seg.getLastD (prd a₀ u st'') = prd a₀ u (st'' + len'') := by
      rw [hsegdef, routeSeg_getLastD (x := x) hlen (by omega), vtx_eq_getElem (by omega),
        prd_eq_getElem (by omega) (by omega)]
      congr 1; omega
    have hseg_p := hseg_mem
    unfold SCLarge.fwdPaths at hseg_p
    rw [Finset.mem_filter, Walks.mem_pfrom] at hseg_p
    obtain ⟨⟨hseg_head, hseg_nd, hseg_ch⟩, _, hseg_1⟩ := hseg_p
    have hq1_mem : q1 ∈ SCLarge.fwdPaths G (prd a₀ u st'') (vtx x u st'') (len'' - 1 + (m - 1)) := by
      unfold SCLarge.fwdPaths
      rw [Finset.mem_filter, Walks.mem_pfrom]
      refine ⟨⟨?_, ?_, ?_⟩, by simp [q1, hseg_len, htail_len]; omega, ?_⟩
      · rw [List.head?_append_of_ne_nil _ (by intro h; simp [h] at hseg_len)]
        exact hseg_head
      · rw [List.nodup_append]
        refine ⟨hseg_nd, hq'nd.drop.take, fun a ha b hb => ?_⟩
        rw [List.mem_iff_getElem] at hb
        obtain ⟨t, ht, rfl⟩ := hb
        rw [htail_get t ht]
        rintro rfl
        exact hm_min (t + 1) (by omega) (by omega) (by omega) ha
      · rw [List.isChain_append]
        refine ⟨hseg_ch, (hq'ch.drop 1).take (m - 1), fun a ha b hb => ?_⟩
        have ha' : a = prd a₀ u (st'' + len'') := by
          rw [← hseg_last, List.getLastD_eq_getLast?]
          rw [Option.mem_def] at ha; rw [ha]; rfl
        have hb' : b = q'[1]'(by omega) := by
          have htne : 0 < tail_seg.length := by omega
          have h1 := List.head?_eq_getElem? (l := tail_seg)
          rw [Option.mem_def] at hb
          rw [hb, List.getElem?_eq_getElem htne] at h1
          exact (Option.some.inj h1).trans (htail_get 0 htne)
        rw [ha', hb', ← hq'0_eq]
        exact List.isChain_iff_getElem.1 hq'ch 0 (by omega)
      · rw [List.getElem?_append_left (by omega)]
        exact hseg_1
    -- Extend `q1` by `z := q'[m]` using `fwdPath_extend` at batch `k''`
    have hchk'' := (hlive k'' (by omega)).2.2
    have hp0'' : prd a₀ u st'' ∈ insert a₀ (retInt G R θ a₀ x u k'') :=
      prd_mem_inc G hc0 hc01 hR hθ hadj hk''n hu (by omega)
    have hq1_last : q1.getLastD (prd a₀ u st'') = q'[m - 1]'(by omega) := by
      have hq1_len : q1.length = (len'' + m - 1) + 1 := by simp [q1, hseg_len, htail_len]; omega
      rw [getLastD_eq_getElem_of_length _ hq1_len]
      simp only [q1]
      rw [List.getElem_append_right (by omega), htail_get _ (by omega)]
      congr 1; omega
    have hq1_prev : q1.getD (len'' - 1 + (m - 1)) (prd a₀ u st'') = q'[m - 2]'(by omega) := by
      have hq1_len : q1.length = len'' + m := by simp [q1, hseg_len, htail_len]; omega
      rw [List.getD_eq_getElem _ _ (by omega)]
      by_cases hm2 : m = 2
      · simp only [q1]
        rw [List.getElem_append_left (by omega)]
        have h1 : seg[len'' - 1 + (m - 1)]'(by omega) = seg[len'']'(by omega) := by
          congr 1; omega
        have h2 : q'[m - 2]'(by omega) = q'[0]'(by omega) := by congr 1; omega
        rw [h1, h2, hq'0_eq, ← hseg_last, getLastD_eq_getElem_of_length _ hseg_len]
      · simp only [q1]
        rw [List.getElem_append_right (by omega), htail_get _ (by omega)]
        congr 1; omega
    have hz_mem_kids : q'[m] ∈ (G.neighborFinset (q1.getLastD (prd a₀ u st''))).erase
        (q1.getD (len'' - 1 + (m - 1)) (prd a₀ u st'')) := by
      rw [hq1_last, hq1_prev, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
      refine ⟨?_, ?_⟩
      · intro heq
        have := (List.nodup_iff_injective_getElem.1 hq'nd)
          (a₁ := ⟨m, hm_lt⟩) (a₂ := ⟨m - 2, by omega⟩) heq
        simp at this; omega
      · have hidx : (m - 1) + 1 = m := by omega
        simpa [hidx] using List.isChain_iff_getElem.1 hq'ch (m - 1) (by omega)
    have hext := fwdPath_extend G hchk'' hp0'' hq1_mem (by omega) hz_mem_kids
    unfold SCLarge.fwdPaths at hext
    rw [Finset.mem_filter, Walks.mem_pfrom] at hext
    have hnd_ext := (List.nodup_append.1 hext.1.2.1).2.2
    exact hnd_ext (q'[m]) (List.mem_append_left tail_seg hqm_seg) (q'[m])
      (List.mem_singleton_self _) rfl

/-- Any `w_max ∈ extSet G a₀ x u i_max` (`i_max ≤ B.len`) at a live batch `k` extends to a full
batch route `w_ext ∈ rtPre G a₀ x (B.start + B.len)` with `w_max <+: w_ext`. -/
lemma extSet_extend_to_batch {d : ℕ} (hd : 2 ≤ d) {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0)
    (hc01 : c0 ≤ 1) (hR : 1 ≤ R) {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {W : V → ℝ} {O : Finset V} {a₀ x : V} (hadj : G.Adj a₀ x) {k : ℕ} (hk : k < nBat R θ)
    {u : List V} (hu : u ∈ rtPre G a₀ x (batAt R θ k).start)
    (hlive : liveAt G d c0 W O R θ a₀ x u k) :
    ∀ j ≤ (batAt R θ k).len, ∀ w ∈ extSet G a₀ x u j,
      ∃ w_ext ∈ rtPre G a₀ x ((batAt R θ k).start + (batAt R θ k).len), w <+: w_ext := by
  have hbnd := batAt_bounds hc0 hc01 hR hθ hk
  set st := (batAt R θ k).start with hstdef
  set L := (batAt R θ k).len with hLdef
  have hLR : L ≤ R := hbnd.2.1
  obtain ⟨_, _, _, hulen, _⟩ := rtPre_props G hu
  -- Induct downward on `L - j`
  suffices h : ∀ rem : ℕ, ∀ j : ℕ, j + rem = L → ∀ w ∈ extSet G a₀ x u j,
      ∃ w_ext ∈ rtPre G a₀ x (st + L), w <+: w_ext by
    intro j hj w hw
    exact h (L - j) j (by omega) w hw
  intro rem
  induction rem with
  | zero =>
    intro j hj w hw
    obtain ⟨hw_rt, _⟩ := extSet_props G hw
    have hjL : j = L := by omega
    subst hjL
    rw [hulen, show st + 1 - 1 + L = st + L by omega] at hw_rt
    exact ⟨w, hw_rt, List.prefix_refl w⟩
  | succ rem ih =>
    intro j hj w hw
    obtain ⟨hw_rt, huw⟩ := extSet_props G hw
    rw [hulen, show st + 1 - 1 + j = st + j by omega] at hw_rt
    obtain ⟨hwh, hwnd, hwch, hwlen, hwa0⟩ := rtPre_props G hw_rt
    have hlive_w : liveAt G d c0 W O R θ a₀ x w k :=
      (liveAt_iff_of_prefix G hc0 hc01 hR hθ huw hk (by omega)).1 hlive
    have hchk := (hlive_w k le_rfl).2.2
    have hp0 : prd a₀ w st ∈ insert a₀ (retInt G R θ a₀ x w k) :=
      prd_mem_inc G hc0 hc01 hR hθ hadj hk hw_rt (by omega)
    have hseg : routeSeg a₀ w st j ∈ SCLarge.fwdPaths G (prd a₀ w st) (vtx x w st) j :=
      routeSeg_mem_fwdPaths G hadj hw_rt (by omega)
    have hcard := fwdPath_kids_card G hchk hseg (by omega)
    have hne : ((G.neighborFinset ((routeSeg a₀ w st j).getLastD (prd a₀ w st))).erase
        ((routeSeg a₀ w st j).getD j (prd a₀ w st))).Nonempty :=
      Finset.card_pos.1 (by rw [hcard]; omega)
    obtain ⟨y, hy⟩ := hne
    have hext := fwdPath_extend G hchk hp0 hseg (by omega) hy
    have hseg_last : (routeSeg a₀ w st j).getLastD (prd a₀ w st) = vtx x w (st + j) :=
      routeSeg_getLastD (x := x) hwlen (by omega) _
    have hseg_prev : (routeSeg a₀ w st j).getD j (prd a₀ w st) = prd a₀ w (st + j) :=
      routeSeg_prev (x := x) hwlen (by omega) _
    rw [hseg_last, hseg_prev, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hy
    -- Show `y ≠ a₀` and `y ∉ w`
    have hy_not_inc : y ∉ insert a₀ (retInt G R θ a₀ x w k) := by
      have h3 := (hchk.2.2 (j + 1) (by omega) (by omega) (routeSeg a₀ w st j ++ [y]) hext).2.1
      simpa using h3
    have hy_ne_a0 : y ≠ a₀ := fun h => hy_not_inc (h ▸ Finset.mem_insert_self _ _)
    have hy_notin_w : y ∉ w := by
      intro hym
      rw [List.mem_iff_getElem] at hym
      obtain ⟨r, hr, hwr⟩ := hym
      by_cases hlt : r < st
      · have hvr : vtx x w r ∈ retInt G R θ a₀ x w k :=
          vtx_lt_mem_retInt G hc0 hc01 hR hθ hadj hk hw_rt (by omega) hlive_w hlt
        rw [vtx_eq_getElem hr, hwr] at hvr
        exact hy_not_inc (Finset.mem_insert_of_mem hvr)
      · -- `st ≤ r ≤ st + j`, so `y ∈ routeSeg a₀ w st j`, contradicting `(routeSeg ++ [y]).Nodup`
        have hy_seg : y ∈ routeSeg a₀ w st j := by
          rw [List.mem_iff_getElem]
          refine ⟨r - st + 1, ?_, ?_⟩
          · rw [routeSeg_length (a₀ := a₀) hwlen (by omega)]; omega
          · rw [routeSeg_getElem (x := x) hwlen (by omega)
                (by rw [routeSeg_length (a₀ := a₀) hwlen (by omega)]; omega)]
            simp only [Nat.succ_ne_zero, ↓reduceIte]
            rw [vtx_eq_getElem (by omega)]
            simpa [show st + (r - st + 1) - 1 = r by omega] using hwr
        unfold SCLarge.fwdPaths at hext
        rw [Finset.mem_filter, Walks.mem_pfrom] at hext
        exact (List.nodup_append.1 hext.1.2.1).2.2 y hy_seg y (List.mem_singleton_self y) rfl
    -- So `w ++ [y] ∈ extSet G a₀ x u (j + 1)`
    have hwy_ext : w ++ [y] ∈ extSet G a₀ x u (j + 1) := by
      unfold extSet rtPre
      rw [Finset.mem_filter, Finset.mem_filter, Walks.mem_pfrom]
      refine ⟨⟨⟨?_, ?_, ?_⟩, by simp [hwlen, hulen]; omega, ?_⟩,
        huw.trans (List.prefix_append w [y])⟩
      · rw [List.head?_append_of_ne_nil _ (by intro h; simp [h] at hwlen)]; exact hwh
      · rw [List.nodup_append]
        exact ⟨hwnd, List.nodup_singleton y, fun a ha b hb => by
          rw [List.mem_singleton.1 hb]; rintro rfl; exact hy_notin_w ha⟩
      · rw [List.isChain_append]
        refine ⟨hwch, List.isChain_singleton y, fun a ha b hb => ?_⟩
        rw [List.head?_singleton, Option.mem_some_iff] at hb
        rw [List.getLast?_eq_getElem?, hwlen, show st + j + 1 - 1 = st + j by omega,
          List.getElem?_eq_getElem (by omega), Option.mem_some_iff] at ha
        rw [← ha, ← hb]
        rw [vtx_eq_getElem (by omega)] at hy
        exact hy.2
      · simp [hwa0, hy_ne_a0.symm]
    obtain ⟨w_ext, hw_ext, hpre⟩ := ih (j + 1) (by omega) (w ++ [y]) hwy_ext
    exact ⟨w_ext, hw_ext, (List.prefix_append w [y]).trans hpre⟩

end RouteHelpers

/-! ## Section 3: Forward test cut `fwdCut`, `TstOK`, and `tval = 1/d - fwdOcc` -/

section FwdCut

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

/-- Endpoint pair `(prev, curr)` along a `Fin (d + 1)` word (only slots `< d` advance). -/
def stepPairE : V → V → List (Fin (d + 1)) → V × V
  | u, v, [] => (u, v)
  | u, v, i :: rest =>
      if h : i.1 < d then
        stepPairE v (SCLarge.LgL6Aux.nextVert G d u v ⟨i.1, h⟩) rest
      else (u, v)

lemma stepPairE_map_castSucc (u v : V) (γ : List (Fin d)) :
    stepPairE G d u v (γ.map Fin.castSucc) = SCLarge.LgL6Aux.stepPair G d u v γ := by
  induction γ generalizing u v with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.map_cons, stepPairE, SCLarge.LgL6Aux.stepPair, Fin.val_castSucc, i.2, ↓reduceDIte]
    exact ih v (SCLarge.LgL6Aux.nextVert G d u v i)

/-- The full `d`-ary forward cut of uniform depth `D` rooted at `w` with excluded predecessor `z`. -/
def fwdCut (z w : V) (D : ℕ) : SCCutsPre.Cut V d where
  S := (SCLarge.LgL6Aux.wordsLt d D).image (List.map Fin.castSucc)
  P := (SCLarge.LgL6Aux.wordsLen d D).image (List.map Fin.castSucc)
  lab := fun γ => (stepPairE G d z w γ).2

lemma map_castSucc_inj : Function.Injective (List.map (Fin.castSucc : Fin d → Fin (d + 1))) :=
  List.map_injective_iff.2 (Fin.castSucc_injective d)

lemma mem_fwdCut_S {z w : V} {D : ℕ} {γ : List (Fin (d + 1))} :
    γ ∈ (fwdCut G d z w D).S ↔ ∃ γ₀ : List (Fin d), γ₀.length < D ∧ γ₀.map Fin.castSucc = γ := by
  simp only [fwdCut, Finset.mem_image, SCLarge.LgL6Aux.mem_wordsLt]

lemma mem_fwdCut_P {z w : V} {D : ℕ} {γ : List (Fin (d + 1))} :
    γ ∈ (fwdCut G d z w D).P ↔ ∃ γ₀ : List (Fin d), γ₀.length = D ∧ γ₀.map Fin.castSucc = γ := by
  simp only [fwdCut, Finset.mem_image, SCLarge.LgL6Aux.mem_wordsLen]

lemma mem_fwdCut_union {z w : V} {D : ℕ} {γ : List (Fin (d + 1))} :
    γ ∈ (fwdCut G d z w D).S ∪ (fwdCut G d z w D).P ↔
      ∃ γ₀ : List (Fin d), γ₀.length ≤ D ∧ γ₀.map Fin.castSucc = γ := by
  rw [Finset.mem_union, mem_fwdCut_S, mem_fwdCut_P]
  constructor
  · rintro (⟨γ₀, h, rfl⟩ | ⟨γ₀, h, rfl⟩)
    · exact ⟨γ₀, h.le, rfl⟩
    · exact ⟨γ₀, h.le, rfl⟩
  · rintro ⟨γ₀, h, rfl⟩
    rcases h.lt_or_eq with hlt | heq
    · exact Or.inl ⟨γ₀, hlt, rfl⟩
    · exact Or.inr ⟨γ₀, heq, rfl⟩

/-- Appending the tail of `vpath` to a forward path `q₀ ∈ fwdPaths G p₀ v₀ r₀` stays inside
`fwdPaths G p₀ v₀ (r₀ + γ.length)` under `chkFwd`. -/
lemma fwdPath_append_vpath {D_max r₀ D : ℕ} {O Inc : Finset V} {p₀ v₀ : V}
    (hchk : chkFwd G d O Inc p₀ v₀ D_max) (hp0 : p₀ ∈ Inc)
    {q₀ : List V} (hq₀ : q₀ ∈ SCLarge.fwdPaths G p₀ v₀ r₀) (hrD : r₀ + D ≤ D_max) :
    ∀ γ : List (Fin d), γ.length ≤ D →
      let z := q₀.getD r₀ p₀
      let w := q₀.getLastD p₀
      let q := q₀ ++ (SCLarge.LgL6Aux.vpath G d z w γ).tail
      q ∈ SCLarge.fwdPaths G p₀ v₀ (r₀ + γ.length) ∧
      q.getLastD p₀ = (SCLarge.LgL6Aux.stepPair G d z w γ).2 ∧
      q.getD (r₀ + γ.length) p₀ = (SCLarge.LgL6Aux.stepPair G d z w γ).1 ∧
      G.Adj (SCLarge.LgL6Aux.stepPair G d z w γ).1 (SCLarge.LgL6Aux.stepPair G d z w γ).2 := by
  set z := q₀.getD r₀ p₀ with hzdef
  set w := q₀.getLastD p₀ with hwdef
  have hq₀' := hq₀
  unfold SCLarge.fwdPaths at hq₀'
  rw [Finset.mem_filter, Walks.mem_pfrom] at hq₀'
  obtain ⟨⟨_, _, hq₀ch⟩, hq₀len, _⟩ := hq₀'
  have hzw : G.Adj z w := by
    have hz_eq : z = q₀[r₀]'(by omega) := List.getD_eq_getElem q₀ p₀ (by omega)
    have hw_eq : w = q₀[r₀ + 1]'(by omega) := getLastD_eq_getElem_of_length p₀ hq₀len
    rw [hz_eq, hw_eq]
    exact List.isChain_iff_getElem.1 hq₀ch r₀ (by omega)
  intro γ
  refine List.reverseRecOn γ ?_ ?_
  · intro _
    simp only [SCLarge.LgL6Aux.vpath, List.tail_cons, List.append_nil, List.length_nil, add_zero,
      SCLarge.LgL6Aux.stepPair]
    exact ⟨hq₀, hwdef.symm, hzdef.symm, hzw⟩
  · intro γ i ih hlen
    have hlen' : γ.length < D := by simp at hlen; omega
    obtain ⟨hq, hlast, hprev, hadj⟩ := ih hlen'.le
    set u := (SCLarge.LgL6Aux.stepPair G d z w γ).1 with hudef
    set v := (SCLarge.LgL6Aux.stepPair G d z w γ).2 with hvdef
    set q := q₀ ++ (SCLarge.LgL6Aux.vpath G d z w γ).tail with hqdef
    have hcard : ((G.neighborFinset v).erase u).card = d := by
      rw [← hlast, ← hprev]
      exact fwdPath_kids_card G hchk hq (by omega)
    set y := SCLarge.LgL6Aux.nextVert G d u v i with hydef
    have hy_mem : y ∈ (G.neighborFinset v).erase u := SCLarge.LgL6Aux.nextVert_mem G d hcard i
    have hvy : G.Adj v y :=
      (SimpleGraph.mem_neighborFinset G v y).1 (Finset.mem_erase.1 hy_mem).2
    have hext := fwdPath_extend G hchk hp0 hq (by omega) (by rwa [hlast, hprev])
    have hvp_ne : SCLarge.LgL6Aux.vpath G d z w γ ≠ [] := by
      cases γ <;> simp [SCLarge.LgL6Aux.vpath]
    have htail_snoc : (SCLarge.LgL6Aux.vpath G d z w (γ ++ [i])).tail =
        (SCLarge.LgL6Aux.vpath G d z w γ).tail ++ [y] := by
      rw [SCLarge.LgL6Aux.vpath_snoc]
      cases hvp : SCLarge.LgL6Aux.vpath G d z w γ with
      | nil => exact absurd hvp hvp_ne
      | cons a rest => simp [hydef, hudef, hvdef]
    have hq_snoc : q₀ ++ (SCLarge.LgL6Aux.vpath G d z w (γ ++ [i])).tail = q ++ [y] := by
      rw [htail_snoc, ← List.append_assoc]
    have hq_len : q.length = r₀ + γ.length + 2 := by
      unfold SCLarge.fwdPaths at hq; exact (Finset.mem_filter.1 hq).2.1
    dsimp only
    rw [hq_snoc, List.length_append, List.length_singleton, ← add_assoc,
      SCLarge.LgL6Aux.stepPair_snoc]
    refine ⟨hext, by simp [hydef, hudef, hvdef], ?_, hvy⟩
    rw [List.getD_eq_getElem _ _ (by simp [hq_len]), List.getElem_append_left (by omega)]
    exact (getLastD_eq_getElem_of_length p₀ hq_len).symm.trans hlast

/-- `fwdCut G d z w D` is a valid forward cut (`IsCut`), balanced with `Kt = 1`, uniform depth `D`,
and critical interior under `chkFwd`. -/
lemma fwdCut_isCut_and_props (hd : 1 ≤ d) {D_max r₀ D : ℕ} {O Inc : Finset V} {p₀ v₀ : V}
    (hchk : chkFwd G d O Inc p₀ v₀ D_max) (hp0 : p₀ ∈ Inc)
    {q₀ : List V} (hq₀ : q₀ ∈ SCLarge.fwdPaths G p₀ v₀ r₀)
    (hr₀ : 1 ≤ r₀) (hD : 1 ≤ D) (hrD : r₀ + D ≤ D_max)
    {lam : V → ℝ} (hcritO : ∀ v, v ∉ O → lam v = lamc d) :
    let z := q₀.getD r₀ p₀
    let w := q₀.getLastD p₀
    let T := fwdCut G d z w D
    SCCutsPre.IsCut G d w (some z) T ∧
    (∀ γ ∈ T.S, SCCutsPre.missing d (some z) T γ = 0) ∧
    (∀ γ ∈ T.S, SCCutsPre.relDepths d (some z) T γ = {D - γ.length}) ∧
    SCCutsPre.IsBal d (some z) 1 T ∧
    (∀ γ ∈ T.S, lam (T.lab γ) = lamc d) ∧
    (∀ γ ∈ T.P, T.lab γ ≠ z) := by
  set z := q₀.getD r₀ p₀ with hzdef
  set w := q₀.getLastD p₀ with hwdef
  set T := fwdCut G d z w D with hTdef
  have hvp := fwdPath_append_vpath G d hchk hp0 hq₀ hrD
  -- Helper: the `fwdPath` to `z` has length `r₀ - 1`
  have hq₀_p := hq₀
  unfold SCLarge.fwdPaths at hq₀_p
  rw [Finset.mem_filter, Walks.mem_pfrom] at hq₀_p
  obtain ⟨⟨hq₀head, hq₀nd, hq₀ch⟩, hq₀len, hq₀1⟩ := hq₀_p
  have hz_path : q₀.dropLast ∈ SCLarge.fwdPaths G p₀ v₀ (r₀ - 1) ∧
      q₀.dropLast.getLastD p₀ = z := by
    have hdl_len : q₀.dropLast.length = r₀ + 1 := by simp [hq₀len]
    refine ⟨?_, ?_⟩
    · unfold SCLarge.fwdPaths
      rw [Finset.mem_filter, Walks.mem_pfrom]
      refine ⟨⟨?_, by rw [List.dropLast_eq_take]; exact hq₀nd.take,
        by rw [List.dropLast_eq_take]; exact hq₀ch.take _⟩, by omega, ?_⟩
      · rw [List.dropLast_eq_take, List.head?_take, if_neg (by omega)]; exact hq₀head
      · rw [List.dropLast_eq_take, List.getElem?_take_of_lt (by omega)]; exact hq₀1
    · rw [getLastD_eq_getElem_of_length p₀ hdl_len,
        List.getElem_dropLast (by omega), hzdef, List.getD_eq_getElem _ _ (by omega)]
  -- Injectivity of `T.lab` on `T.S ∪ T.P`
  have hlab_inj_all : ∀ γ₁ ∈ T.S ∪ T.P, ∀ γ₂ ∈ T.S ∪ T.P, T.lab γ₁ = T.lab γ₂ → γ₁ = γ₂ := by
    intro γ₁ hγ₁ γ₂ hγ₂ heq
    obtain ⟨g₁, hg₁, rfl⟩ := (mem_fwdCut_union G d).1 hγ₁
    obtain ⟨g₂, hg₂, rfl⟩ := (mem_fwdCut_union G d).1 hγ₂
    have hp1 := hvp g₁ hg₁
    have hp2 := hvp g₂ hg₂
    simp only [T, fwdCut, stepPairE_map_castSucc] at heq
    have hqeq := hchk.2.1 (r₀ + g₁.length) (by omega) (r₀ + g₂.length) (by omega)
      _ hp1.1 _ hp2.1 (hp1.2.1.trans (heq.trans hp2.2.1.symm))
    have htail_eq : (SCLarge.LgL6Aux.vpath G d z w g₁).tail =
        (SCLarge.LgL6Aux.vpath G d z w g₂).tail := List.append_cancel_left hqeq
    -- Recover `g₁ = g₂` by induction on `g₁` using `nextVert_inj`
    have hlen_eq : g₁.length = g₂.length := by
      have := congrArg List.length htail_eq
      simp only [List.length_tail, SCLarge.LgL6Aux.vpath_length] at this
      omega
    have hvpeq : SCLarge.LgL6Aux.vpath G d z w g₁ = SCLarge.LgL6Aux.vpath G d z w g₂ := by
      cases g₁ <;> cases g₂
      · rfl
      · simp at hlen_eq
      · simp at hlen_eq
      · simp only [SCLarge.LgL6Aux.vpath, List.tail_cons] at htail_eq ⊢
        exact congrArg (List.cons w) htail_eq
    have hg_eq : g₁ = g₂ := by
      clear heq hqeq htail_eq hγ₁ hγ₂ hp1 hp2
      induction g₁ using List.reverseRecOn generalizing g₂ with
      | nil => exact (List.eq_nil_of_length_eq_zero (by simpa using hlen_eq.symm)).symm
      | append_singleton g₁' i₁ ih =>
        have hg₂ne : g₂ ≠ [] := by
          intro h0; subst h0; simp at hlen_eq
        obtain ⟨g₂', i₂, rfl⟩ : ∃ g₂' i₂, g₂' ++ [i₂] = g₂ :=
          ⟨g₂.dropLast, g₂.getLast hg₂ne, List.dropLast_append_getLast hg₂ne⟩
        rw [SCLarge.LgL6Aux.vpath_snoc, SCLarge.LgL6Aux.vpath_snoc] at hvpeq
        have h1 := List.append_inj_left' hvpeq (by simp)
        have h2 := List.cons.inj (List.append_inj_right' hvpeq (by simp)) |>.1
        have hpre_eq := ih (by simp at hg₁; omega) g₂' (by simp at hg₂; omega)
          (by simp at hlen_eq; omega) h1
        subst hpre_eq
        have hp' := hvp g₁' (by simp at hg₁; omega)
        have hcard := fwdPath_kids_card G hchk hp'.1 (by simp at hg₁; omega)
        rw [hp'.2.1, hp'.2.2.1] at hcard
        have hi := SCLarge.LgL6Aux.nextVert_inj G d hcard h2
        rw [hi]
    rw [hg_eq]
  -- `T.lab γ ≠ z` for all `γ ∈ T.S ∪ T.P`
  have hlab_ne_z : ∀ γ ∈ T.S ∪ T.P, T.lab γ ≠ z := by
    intro γ hγ heq
    obtain ⟨g, hg, rfl⟩ := (mem_fwdCut_union G d).1 hγ
    have hp := hvp g hg
    simp only [T, fwdCut, stepPairE_map_castSucc] at heq
    have hqeq := hchk.2.1 (r₀ + g.length) (by omega) (r₀ - 1) (by omega)
      _ hp.1 _ hz_path.1 (hp.2.1.trans (heq.trans hz_path.2.symm))
    have h1 := congrArg List.length hqeq
    unfold SCLarge.fwdPaths at hp
    have hlen1 := (Finset.mem_filter.1 hp.1).2.1
    have hlen2 : q₀.dropLast.length = r₀ + 1 := by simp [hq₀len]
    omega
  -- Helper: `γ ∈ T.S` implies `(T.lab γ)` has `d` forward neighbors mapped by `Fin.castSucc`
  have hcard_S : ∀ g : List (Fin d), g.length < D →
      ((G.neighborFinset (SCLarge.LgL6Aux.stepPair G d z w g).2).erase
        (SCLarge.LgL6Aux.stepPair G d z w g).1).card = d := by
    intro g hg
    have hp := hvp g hg.le
    have hc := fwdPath_kids_card G hchk hp.1 (by omega)
    rwa [hp.2.1, hp.2.2.1] at hc
  -- Prove `IsCut`
  have hcut : SCCutsPre.IsCut G d w (some z) T :=
    { root_mem := (mem_fwdCut_S G d).2 ⟨[], by simp; omega, rfl⟩
      root_lab := rfl
      disj := Finset.disjoint_left.2 fun γ hS hP => by
        obtain ⟨g₁, hg₁, rfl⟩ := (mem_fwdCut_S G d).1 hS
        obtain ⟨g₂, hg₂, heq⟩ := (mem_fwdCut_P G d).1 hP
        have := map_castSucc_inj d heq
        subst this; omega
      par_mem := fun γ hγ hne => by
        obtain ⟨g, hg, rfl⟩ := (mem_fwdCut_union G d).1 hγ
        have hgne : g ≠ [] := by intro h0; subst h0; exact hne rfl
        refine (mem_fwdCut_S G d).2 ⟨g.dropLast, ?_, ?_⟩
        · rw [List.length_dropLast]; have := List.length_pos_of_ne_nil hgne; omega
        · rw [List.dropLast_eq_take, List.dropLast_eq_take, List.map_take, List.length_map]
      adj := fun γ hγ hne => by
        obtain ⟨g, hg, rfl⟩ := (mem_fwdCut_union G d).1 hγ
        have hgne : g ≠ [] := by intro h0; subst h0; exact hne rfl
        obtain ⟨g', i, rfl⟩ : ∃ g' i, g' ++ [i] = g :=
          ⟨g.dropLast, g.getLast hgne, List.dropLast_append_getLast hgne⟩
        have hdl : ((g' ++ [i]).map Fin.castSucc).dropLast = g'.map Fin.castSucc := by
          rw [List.map_append, List.map_singleton, List.dropLast_concat]
        simp only [T, fwdCut, hdl, stepPairE_map_castSucc, SCLarge.LgL6Aux.stepPair_snoc]
        have hp' := hvp (g' ++ [i]) hg
        dsimp only at hp'
        rw [← hzdef, ← hwdef] at hp'
        simpa [SCLarge.LgL6Aux.stepPair_snoc] using hp'.2.2.2
      inj := fun γ₁ hγ₁ γ₂ hγ₂ heq =>
        hlab_inj_all γ₁ (Finset.mem_union_left _ hγ₁) γ₂ (Finset.mem_union_left _ hγ₂) heq
      bdry_out := fun γ hγ γ' hγ' heq => by
        have hEq := hlab_inj_all γ (Finset.mem_union_right _ hγ) γ' (Finset.mem_union_left _ hγ') heq
        subst hEq
        obtain ⟨g₁, hg₁, rfl⟩ := (mem_fwdCut_S G d).1 hγ'
        obtain ⟨g₂, hg₂, h2⟩ := (mem_fwdCut_P G d).1 hγ
        have := map_castSucc_inj d h2; subst this; omega
      kids_inj := fun γ i j hi hj heq => by
        have hEq := hlab_inj_all _ hi _ hj heq
        exact List.cons.inj (List.append_cancel_left hEq) |>.1
      complete := fun γ hγ y hy => by
        obtain ⟨g, hg, rfl⟩ := (mem_fwdCut_S G d).1 hγ
        simp only [T, fwdCut, stepPairE_map_castSucc] at hy
        by_cases hpar : y = (SCLarge.LgL6Aux.stepPair G d z w g).1
        · cases g using List.reverseRecOn with
          | nil =>
            exact Or.inr (Or.inl ⟨rfl, by simp [SCLarge.LgL6Aux.stepPair] at hpar; exact congrArg some hpar.symm⟩)
          | append_singleton g' i =>
            refine Or.inl ⟨by simp, ?_⟩
            have hdl : ((g' ++ [i]).map Fin.castSucc).dropLast = g'.map Fin.castSucc := by
              rw [List.map_append, List.map_singleton, List.dropLast_concat]
            simp only [T, fwdCut, hdl, stepPairE_map_castSucc]
            simpa [SCLarge.LgL6Aux.stepPair_snoc] using hpar
        · refine Or.inr (Or.inr ?_)
          have hy_mem : y ∈ (G.neighborFinset (SCLarge.LgL6Aux.stepPair G d z w g).2).erase
              (SCLarge.LgL6Aux.stepPair G d z w g).1 :=
            Finset.mem_erase.2 ⟨hpar, (SimpleGraph.mem_neighborFinset G _ _).2 hy⟩
          obtain ⟨i, hi⟩ := SCLarge.LgL6Aux.nextVert_surj G d (hcard_S g hg) hy_mem
          refine ⟨i.castSucc, ?_, ?_⟩
          · refine (mem_fwdCut_union G d).2 ⟨g ++ [i], by simp; omega, by simp⟩
          · show (stepPairE G d z w (g.map Fin.castSucc ++ [i.castSucc])).2 = y
            rw [← List.map_singleton, ← List.map_append, stepPairE_map_castSucc,
              SCLarge.LgL6Aux.stepPair_snoc]
            exact hi
      no_back := fun γ i hi => by
        obtain ⟨g, hg, hEq⟩ := (mem_fwdCut_union G d).1 hi
        have hgne : g ≠ [] := by
          intro h0; subst h0; simp at hEq
        obtain ⟨g', i₀, rfl⟩ : ∃ g' i₀, g' ++ [i₀] = g :=
          ⟨g.dropLast, g.getLast hgne, List.dropLast_append_getLast hgne⟩
        rw [List.map_append, List.map_singleton] at hEq
        have hγeq : γ = g'.map Fin.castSucc := (List.append_inj_left' hEq (by simp)).symm
        have hieq : i = i₀.castSucc := (List.cons.inj (List.append_inj_right' hEq (by simp))).1.symm
        subst hγeq; subst hieq
        have hg'lt : g'.length < D := by simp at hg; omega
        have hmem := SCLarge.LgL6Aux.nextVert_mem G d (hcard_S g' hg'lt) i₀
        have hne_prev := (Finset.mem_erase.1 hmem).1
        constructor
        · intro hne
          have hg'ne : g' ≠ [] := by intro h0; subst h0; exact hne rfl
          obtain ⟨g'', j, rfl⟩ : ∃ g'' j, g'' ++ [j] = g' :=
            ⟨g'.dropLast, g'.getLast hg'ne, List.dropLast_append_getLast hg'ne⟩
          have hdl : ((g'' ++ [j]).map Fin.castSucc).dropLast = g''.map Fin.castSucc := by
            rw [List.map_append, List.map_singleton, List.dropLast_concat]
          show (stepPairE G d z w ((g'' ++ [j]).map Fin.castSucc ++ [i₀.castSucc])).2 ≠
            (stepPairE G d z w ((g'' ++ [j]).map Fin.castSucc).dropLast).2
          rw [hdl, ← List.map_singleton, ← List.map_append, stepPairE_map_castSucc,
            stepPairE_map_castSucc, SCLarge.LgL6Aux.stepPair_snoc, SCLarge.LgL6Aux.stepPair_snoc]
          simpa [SCLarge.LgL6Aux.stepPair_snoc] using hne_prev
        · intro hnil
          have hg'0 : g' = [] := by
            cases g' with
            | nil => rfl
            | cons _ _ => simp at hnil
          subst hg'0
          simp only [ne_eq, Option.some.injEq]
          intro hzeq
          have : T.lab [i₀.castSucc] = z := hzeq.symm
          exact hlab_ne_z [i₀.castSucc] hi this
      pre_out := fun b hb γ hγ => by
        have hbz : b = z := Option.some.inj hb.symm
        subst hbz
        exact hlab_ne_z γ (Finset.mem_union_left _ hγ) }
  -- Missing slots = 0 for all `γ ∈ T.S`
  have hmiss : ∀ γ ∈ T.S, SCCutsPre.missing d (some z) T γ = 0 := by
    intro γ hγ
    obtain ⟨g, hg, rfl⟩ := (mem_fwdCut_S G d).1 hγ
    unfold SCCutsPre.missing SCCutsPre.slotCount SCCutsPre.kidCount
    simp only [reduceCtorEq, and_false, ↓reduceIte]
    have hfilt : (univ.filter (fun i : Fin (d + 1) => g.map Fin.castSucc ++ [i] ∈ T.S ∪ T.P)) =
        univ.image (Fin.castSucc : Fin d → Fin (d + 1)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, hTdef, mem_fwdCut_union]
      constructor
      · rintro ⟨g', _, hEq⟩
        have hg'ne : g' ≠ [] := by intro h0; subst h0; simp at hEq
        obtain ⟨g'', i₀, rfl⟩ : ∃ g'' i₀, g'' ++ [i₀] = g' :=
          ⟨g'.dropLast, g'.getLast hg'ne, List.dropLast_append_getLast hg'ne⟩
        rw [List.map_append, List.map_singleton] at hEq
        exact ⟨i₀, (List.cons.inj (List.append_inj_right' hEq (by simp))).1⟩
      · rintro ⟨i₀, rfl⟩
        exact ⟨g ++ [i₀], by simp; omega, by simp⟩
    rw [hfilt, Finset.card_image_of_injective _ (Fin.castSucc_injective d), Finset.card_univ,
      Fintype.card_fin, Nat.sub_self]
  -- `relDepths` at every `γ ∈ T.S` is `{D - γ.length}`
  have hrel : ∀ γ ∈ T.S, SCCutsPre.relDepths d (some z) T γ = {D - γ.length} := by
    intro γ hγ
    obtain ⟨g, hg, rfl⟩ := (mem_fwdCut_S G d).1 hγ
    unfold SCCutsPre.relDepths
    have hempty : (T.S.filter (fun δ => g.map Fin.castSucc <+: δ ∧
        0 < SCCutsPre.missing d (some z) T δ)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro δ hδ hcond; rw [hmiss δ hδ] at hcond; omega
    rw [hempty, Finset.image_empty, Finset.union_empty]
    ext k
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨δ, ⟨hδP, _⟩, rfl⟩
      obtain ⟨g', hg', rfl⟩ := (mem_fwdCut_P G d).1 hδP
      simp [hg']
    · rintro rfl
      let zeroD : Fin d := ⟨0, hd⟩
      let g' : List (Fin d) := g ++ List.replicate (D - g.length) zeroD
      refine ⟨g'.map Fin.castSucc, ⟨(mem_fwdCut_P G d).2 ⟨g', by simp [g']; omega, rfl⟩,
        by simp [g', List.map_append]⟩, by simp [g']⟩
  have hbal : SCCutsPre.IsBal d (some z) 1 T := by
    intro v hv a ha b hb
    rw [hrel v hv, Finset.mem_singleton] at ha hb
    rw [ha, hb, one_mul]
  have hcrit : ∀ γ ∈ T.S, lam (T.lab γ) = lamc d := by
    intro γ hγ
    obtain ⟨g, hg, rfl⟩ := (mem_fwdCut_S G d).1 hγ
    have hp := hvp g hg.le
    have hnotO := (hchk.2.2 (r₀ + g.length) (by omega) (by omega) _ hp.1).1
    rw [hp.2.1] at hnotO
    have hlab : T.lab (g.map Fin.castSucc) = (SCLarge.LgL6Aux.stepPair G d z w g).2 := by
      simp [T, fwdCut, stepPairE_map_castSucc]
    rw [hlab]
    exact hcritO _ hnotO
  have hbdry_ne_z : ∀ γ ∈ T.P, T.lab γ ≠ z :=
    fun γ hγ => hlab_ne_z γ (Finset.mem_union_right _ hγ)
  exact ⟨hcut, hmiss, hrel, hbal, hcrit, hbdry_ne_z⟩

end FwdCut

/-! ## Section 4: `tval = 1/d - fwdOcc` on `fwdCut` and bias bound -/

section TvalAndBias

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

private lemma hcWeight_nonneg {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v) (σ : V → Bool) :
    0 ≤ SCProb.hcWeight G lam σ := by
  unfold SCProb.hcWeight
  split_ifs
  · exact Finset.prod_nonneg fun v _ => hlam v
  · exact le_rfl

private lemma hcZ_pos {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v) :
    0 < ∑ σ : V → Bool, SCProb.hcWeight G lam σ := by
  have h0 : SCProb.hcWeight G lam (fun _ => false) = 1 := by
    unfold SCProb.hcWeight SCProb.occSet CritFPTAS.IsIndep
    simp
  have hle : SCProb.hcWeight G lam (fun _ => false) ≤ ∑ σ, SCProb.hcWeight G lam σ :=
    Finset.single_le_sum (fun σ _ => hcWeight_nonneg G hlam σ) (Finset.mem_univ _)
  linarith

private lemma hcWeight_update_false_eq (lam : V → ℝ) (z : V) {τ : V → Bool} (hτ : τ z = false) :
    SCProb.hcWeight G (Function.update lam z 0) τ = SCProb.hcWeight G lam τ := by
  unfold SCProb.hcWeight
  split_ifs with h
  · refine Finset.prod_congr rfl fun v hv => ?_
    have hvz : v ≠ z := by
      intro heq; subst heq
      unfold SCProb.occSet at hv
      simp [hτ] at hv
    exact Function.update_of_ne hvz _ _
  · rfl

private lemma hcWeight_update_zero_of_true (lam : V → ℝ) (z : V) {τ : V → Bool}
    (hτ : τ z = true) : SCProb.hcWeight G (Function.update lam z 0) τ = 0 := by
  unfold SCProb.hcWeight
  split_ifs with h
  · have hz : z ∈ SCProb.occSet τ := by unfold SCProb.occSet; simp [hτ]
    exact Finset.prod_eq_zero hz (Function.update_self z 0 lam)
  · rfl

private lemma hcWeight_update_pos {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v) (z : V) {σ : V → Bool}
    (hσ : 0 < SCProb.hcWeight G lam σ) :
    0 < SCProb.hcWeight G (Function.update lam z 0) (Function.update σ z false) := by
  rw [hcWeight_update_false_eq G lam z (Function.update_self z false σ)]
  unfold SCProb.hcWeight at hσ ⊢
  split_ifs at hσ with hind
  · have hsub : SCProb.occSet (Function.update σ z false) ⊆ SCProb.occSet σ := by
      intro v hv
      unfold SCProb.occSet at hv ⊢
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      by_cases hvz : v = z
      · subst hvz; simp at hv
      · rwa [Function.update_of_ne hvz] at hv
    have hind' : CritFPTAS.IsIndep G (SCProb.occSet (Function.update σ z false)) :=
      fun u hu v hv => hind u (hsub hu) v (hsub hv)
    rw [if_pos hind']
    refine Finset.prod_pos fun v hv => ?_
    by_contra hle
    push Not at hle
    have h0 : lam v = 0 := le_antisymm hle (hlam v)
    have hprod0 : ∏ u ∈ SCProb.occSet σ, lam u = 0 := Finset.prod_eq_zero (hsub hv) h0
    linarith
  · linarith

/-- Conditioning on `σ_z = false` plus `B` under `hcMu G lam` equals conditioning on `B` under
`hcMu G (Function.update lam z 0)`. -/
lemma condE_insert_vacant_eq {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v) (z : V) (B : Finset V)
    (f : (V → Bool) → ℝ) (σ : V → Bool) :
    SCCutsPre.condE (SCProb.hcMu G lam) (insert z B) f (Function.update σ z false) =
      SCCutsPre.condE (SCProb.hcMu G (Function.update lam z 0)) B f (Function.update σ z false) := by
  set lam' := Function.update lam z 0 with hlam'def
  set σ₀ := Function.update σ z false with hσ₀def
  have hlam' : ∀ v, 0 ≤ lam' v := fun v => by
    by_cases hv : v = z
    · subst hv; simp [lam']
    · simpa [lam', Function.update_of_ne hv] using hlam v
  have hZ : 0 < ∑ τ, SCProb.hcWeight G lam τ := hcZ_pos G hlam
  have hZ' : 0 < ∑ τ, SCProb.hcWeight G lam' τ := hcZ_pos G hlam'
  set c : ℝ := (∑ τ, SCProb.hcWeight G lam' τ) / (∑ τ, SCProb.hcWeight G lam τ) with hcdef
  have hcpos : 0 < c := div_pos hZ' hZ
  have hterm : ∀ τ : V → Bool,
      (if (∀ v ∈ insert z B, τ v = σ₀ v) then SCProb.hcMu G lam τ else 0) =
        c * (if (∀ v ∈ B, τ v = σ₀ v) then SCProb.hcMu G lam' τ else 0) := by
    intro τ
    by_cases hτz : τ z = false
    · have hiff : (∀ v ∈ insert z B, τ v = σ₀ v) ↔ (∀ v ∈ B, τ v = σ₀ v) := by
        simp [hσ₀def, hτz]
      by_cases hB : ∀ v ∈ B, τ v = σ₀ v
      · rw [if_pos (hiff.2 hB), if_pos hB]
        have hw_eq : SCProb.hcWeight G lam' τ = SCProb.hcWeight G lam τ :=
          hcWeight_update_false_eq G lam z hτz
        unfold SCProb.hcMu
        rw [hw_eq, hcdef, div_mul_div_comm, mul_comm (∑ τ, SCProb.hcWeight G lam' τ),
          mul_div_mul_right _ _ hZ'.ne']
      · rw [if_neg (fun h => hB (hiff.1 h)), if_neg hB, mul_zero]
    · have hτt : τ z = true := Bool.eq_true_of_not_eq_false hτz
      have hnot : ¬ (∀ v ∈ insert z B, τ v = σ₀ v) := by
        intro h
        have := h z (Finset.mem_insert_self z B)
        simp [hσ₀def, hτt] at this
      rw [if_neg hnot]
      have hmu0 : SCProb.hcMu G lam' τ = 0 := by
        unfold SCProb.hcMu
        rw [hlam'def, hcWeight_update_zero_of_true G lam z hτt, zero_div]
      split_ifs <;> simp [hmu0]
  have hnum : (∑ τ, if (∀ v ∈ insert z B, τ v = σ₀ v) then SCProb.hcMu G lam τ * f τ else 0) =
      c * ∑ τ, if (∀ v ∈ B, τ v = σ₀ v) then SCProb.hcMu G lam' τ * f τ else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    have h1 := congrArg (· * f τ) (hterm τ)
    simpa [ite_mul, zero_mul, mul_assoc] using h1
  have hden : (∑ τ, if (∀ v ∈ insert z B, τ v = σ₀ v) then SCProb.hcMu G lam τ else 0) =
      c * ∑ τ, if (∀ v ∈ B, τ v = σ₀ v) then SCProb.hcMu G lam' τ else 0 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun τ _ => hterm τ
  unfold SCCutsPre.condE
  rw [hnum, hden, mul_div_mul_left _ _ hcpos.ne']

/-- On `fwdCut G d z w D`, `SCHeat.predObs` equals `SCLarge.fwdOcc G d σ D z w`. -/
lemma predObs_fwdCut_eq_fwdOcc (hd : 2 ≤ d) {D_max r₀ D : ℕ} {O Inc : Finset V} {p₀ v₀ : V}
    (hchk : chkFwd G d O Inc p₀ v₀ D_max) (hp0 : p₀ ∈ Inc)
    {q₀ : List V} (hq₀ : q₀ ∈ SCLarge.fwdPaths G p₀ v₀ r₀)
    (hr₀ : 1 ≤ r₀) (hD : 1 ≤ D) (hrD : r₀ + D ≤ D_max)
    {lamT : List (Fin (d + 1)) → ℝ}
    (hlamT : ∀ γ ∈ (fwdCut G d (q₀.getD r₀ p₀) (q₀.getLastD p₀) D).S, lamT γ = lamc d)
    (σ σ₀ : V → Bool)
    (hσeq : ∀ γ ∈ (fwdCut G d (q₀.getD r₀ p₀) (q₀.getLastD p₀) D).P,
      σ₀ ((fwdCut G d (q₀.getD r₀ p₀) (q₀.getLastD p₀) D).lab γ) =
        σ ((fwdCut G d (q₀.getD r₀ p₀) (q₀.getLastD p₀) D).lab γ)) :
    let z := q₀.getD r₀ p₀
    let w := q₀.getLastD p₀
    let T := fwdCut G d z w D
    SCHeat.predObs T.S T.P T.lab lamT σ₀ 1 (fun _ => 0) = SCLarge.fwdOcc G d σ D z w := by
  set z := q₀.getD r₀ p₀ with hzdef
  set w := q₀.getLastD p₀ with hwdef
  set T := fwdCut G d z w D with hTdef
  set Tp := SCHeat.pinS T.S T.P T.lab σ₀ with hTpdef
  have hvp := fwdPath_append_vpath G d hchk hp0 hq₀ hrD
  have hlamT0 : ∀ v ∈ Tp, 0 ≤ lamT v := fun v hv => by
    have hvS : v ∈ T.S := (Finset.mem_filter.1 hv).1
    rw [hlamT v hvS]; exact (lamc_pos hd).le
  have hmain : ∀ n : ℕ, 1 ≤ n → ∀ g : List (Fin d), g.length + n = D →
      SCHeat.occMsg Tp lamT (g.map Fin.castSucc) =
        SCLarge.fwdOcc G d σ n
          (SCLarge.LgL6Aux.stepPair G d z w g).1 (SCLarge.LgL6Aux.stepPair G d z w g).2 := by
    intro n
    induction n with
    | zero => intro h0; omega
    | succ m ih =>
      intro _ g hlen
      set u := (SCLarge.LgL6Aux.stepPair G d z w g).1 with hudef
      set v := (SCLarge.LgL6Aux.stepPair G d z w g).2 with hvdef
      have hp := hvp g (by omega)
      have hcard : ((G.neighborFinset v).erase u).card = d := by
        have hc := fwdPath_kids_card G hchk hp.1 (by omega)
        rwa [hp.2.1, hp.2.2.1] at hc
      have hgS : g.map Fin.castSucc ∈ T.S := (mem_fwdCut_S G d).2 ⟨g, by omega, rfl⟩
      rw [SCHeat.tree_rec Tp lamT hlamT0 (g.map Fin.castSucc)]
      cases m with
      | zero =>
        have hchild_not_Tp : ∀ i : Fin (d + 1), g.map Fin.castSucc ++ [i] ∉ Tp := by
          intro i hi
          have h1 : g.map Fin.castSucc ++ [i] ∈ T.S := (Finset.mem_filter.1 hi).1
          obtain ⟨g', hg', hEq⟩ := (mem_fwdCut_S G d).1 h1
          have h2 := congrArg List.length hEq
          simp at h2; omega
        have hchild_zero : ∀ i : Fin (d + 1), SCHeat.occMsg Tp lamT (g.map Fin.castSucc ++ [i]) = 0 :=
          fun i => by rw [SCHeat.tree_rec Tp lamT hlamT0 _, if_neg (hchild_not_Tp i)]
        have hlab_step : ∀ i : Fin d, T.lab ((g ++ [i]).map Fin.castSucc) =
            SCLarge.LgL6Aux.nextVert G d u v i := fun i => by
          change (stepPairE G d z w ((g ++ [i]).map Fin.castSucc)).2 = _
          rw [stepPairE_map_castSucc, SCLarge.LgL6Aux.stepPair_snoc]
        have hTp_iff : g.map Fin.castSucc ∈ Tp ↔
            ∀ i : Fin d, σ (SCLarge.LgL6Aux.nextVert G d u v i) = false := by
          simp only [Tp, SCHeat.pinS, Finset.mem_filter, hgS, true_and]
          constructor
          · intro h i
            have hiP : (g ++ [i]).map Fin.castSucc ∈ T.P :=
              (mem_fwdCut_P G d).2 ⟨g ++ [i], by simp; omega, rfl⟩
            have hdl : ((g ++ [i]).map Fin.castSucc).dropLast = g.map Fin.castSucc := by
              rw [List.map_append, List.map_singleton, List.dropLast_concat]
            have h1 := h _ hiP hdl
            rw [hσeq _ hiP, hlab_step i] at h1
            exact h1
          · intro h δ hδP hdl
            obtain ⟨g', hg', rfl⟩ := (mem_fwdCut_P G d).1 hδP
            have hg'ne : g' ≠ [] := by intro h0; subst h0; simp at hg'; omega
            obtain ⟨g'', i, rfl⟩ : ∃ g'' i, g'' ++ [i] = g' :=
              ⟨g'.dropLast, g'.getLast hg'ne, List.dropLast_append_getLast hg'ne⟩
            rw [List.map_append, List.map_singleton, List.dropLast_concat] at hdl
            have hgg : g'' = g := map_castSucc_inj d hdl
            subst hgg
            rw [hσeq _ hδP, hlab_step i]
            exact h i
        by_cases hall : ∀ i : Fin d, σ (SCLarge.LgL6Aux.nextVert G d u v i) = false
        · rw [if_pos (hTp_iff.2 hall), hlamT _ hgS]
          have hprod : ∏ y ∈ (G.neighborFinset v).erase u, (1 - SCPositive.spinR σ y) = 1 := by
            refine Finset.prod_eq_one fun y hy => ?_
            obtain ⟨i, rfl⟩ := SCLarge.LgL6Aux.nextVert_surj G d hcard hy
            simp [SCPositive.spinR, hall i]
          simp [SCRP.parOcc, hchild_zero, SCLarge.fwdOcc, hprod]
        · rw [if_neg (fun h => hall (hTp_iff.1 h))]
          push Not at hall
          obtain ⟨i₀, hi₀⟩ := hall
          have htrue : σ (SCLarge.LgL6Aux.nextVert G d u v i₀) = true :=
            Bool.eq_true_of_not_eq_false hi₀
          have hprod : ∏ y ∈ (G.neighborFinset v).erase u, (1 - SCPositive.spinR σ y) = 0 :=
            Finset.prod_eq_zero (SCLarge.LgL6Aux.nextVert_mem G d hcard i₀)
              (by simp [SCPositive.spinR, htrue])
          simp [SCLarge.fwdOcc, hprod]
      | succ m' =>
        have hgTp : g.map Fin.castSucc ∈ Tp := by
          refine Finset.mem_filter.2 ⟨hgS, fun δ hδP hdl => ?_⟩
          obtain ⟨g', hg', rfl⟩ := (mem_fwdCut_P G d).1 hδP
          have := congrArg List.length hdl
          rw [List.length_dropLast, List.length_map, List.length_map, hg'] at this
          omega
        rw [if_pos hgTp, hlamT _ hgS]
        have hlast_zero : SCHeat.occMsg Tp lamT (g.map Fin.castSucc ++ [Fin.last d]) = 0 := by
          rw [SCHeat.tree_rec Tp lamT hlamT0 _, if_neg]
          intro hmem
          obtain ⟨g', _, hEq⟩ := (mem_fwdCut_S G d).1 (Finset.mem_filter.1 hmem).1
          have hg'ne : g' ≠ [] := by intro h0; subst h0; simp at hEq
          obtain ⟨g'', i₀, rfl⟩ : ∃ g'' i₀, g'' ++ [i₀] = g' :=
            ⟨g'.dropLast, g'.getLast hg'ne, List.dropLast_append_getLast hg'ne⟩
          rw [List.map_append, List.map_singleton] at hEq
          have hi := (List.cons.inj (List.append_inj_right' hEq (by simp))).1
          exact Fin.castSucc_ne_last i₀ hi
        have hih : ∀ i : Fin d, SCHeat.occMsg Tp lamT (g.map Fin.castSucc ++ [i.castSucc]) =
            SCLarge.fwdOcc G d σ (m' + 1) v (SCLarge.LgL6Aux.nextVert G d u v i) := by
          intro i
          have h1 := ih (by omega) (g ++ [i]) (by simp; omega)
          simpa [List.map_append, SCLarge.LgL6Aux.stepPair_snoc, u, v] using h1
        have hprod : ∏ i : Fin (d + 1), (1 - SCHeat.occMsg Tp lamT (g.map Fin.castSucc ++ [i])) =
            ∏ y ∈ (G.neighborFinset v).erase u, (1 - SCLarge.fwdOcc G d σ (m' + 1) v y) := by
          rw [Fin.prod_univ_castSucc, hlast_zero, sub_zero, mul_one]
          refine Finset.prod_bij (fun i _ => SCLarge.LgL6Aux.nextVert G d u v i)
            (fun i _ => SCLarge.LgL6Aux.nextVert_mem G d hcard i)
            (fun i _ j _ hij => SCLarge.LgL6Aux.nextVert_inj G d hcard hij)
            (fun y hy => by
              obtain ⟨i, hi⟩ := SCLarge.LgL6Aux.nextVert_surj G d hcard hy
              exact ⟨i, Finset.mem_univ i, hi⟩)
            (fun i _ => by rw [hih i])
        simp only [SCRP.parOcc, SCLarge.fwdOcc, hprod]
  have h1 := hmain D hD [] (by simp)
  dsimp only
  unfold SCHeat.predObs
  rw [SCHeat.hcE_linObs]
  simp only [one_mul, zero_mul, Finset.sum_const_zero, add_zero, ← SCHeat.occMsg_nil]
  simpa [SCLarge.LgL6Aux.stepPair] using h1

/-- `tval` on `fwdCut G d z w D` equals `(d : ℝ)⁻¹ - SCLarge.fwdOcc G d σ D z w` on the support. -/
lemma tval_fwdCut_eq (hd : 2 ≤ d) {D_max r₀ D : ℕ} {O Inc : Finset V} {p₀ v₀ : V}
    (hchk : chkFwd G d O Inc p₀ v₀ D_max) (hp0 : p₀ ∈ Inc)
    {q₀ : List V} (hq₀ : q₀ ∈ SCLarge.fwdPaths G p₀ v₀ r₀)
    (hr₀ : 1 ≤ r₀) (hD : 1 ≤ D) (hrD : r₀ + D ≤ D_max)
    {lam : V → ℝ} (hlam0 : ∀ v, 0 ≤ lam v) (hcritO : ∀ v, v ∉ O → lam v = lamc d)
    (R : ℕ) {σ : V → Bool} (hσ : 0 < SCProb.hcMu G lam σ) :
    let z := q₀.getD r₀ p₀
    let w := q₀.getLastD p₀
    tval (SCProb.hcMu G lam) ⟨z, w, fwdCut G d z w D, R⟩ σ =
      (d : ℝ)⁻¹ - SCLarge.fwdOcc G d σ D z w := by
  set z := q₀.getD r₀ p₀ with hzdef
  set w := q₀.getLastD p₀ with hwdef
  set T := fwdCut G d z w D with hTdef
  set lam' := Function.update lam z 0 with hlam'def
  set σ₀ := Function.update σ z false with hσ₀def
  obtain ⟨hcut, _, _, _, hcrit, hbdry_ne_z⟩ :=
    fwdCut_isCut_and_props G d (by omega) hchk hp0 hq₀ hr₀ hD hrD hcritO
  rw [← hzdef, ← hwdef, ← hTdef] at hcut hcrit hbdry_ne_z
  have hlam'0 : ∀ v, 0 ≤ lam' v := fun v => by
    by_cases hv : v = z
    · subst hv; simp [lam']
    · simpa [lam', Function.update_of_ne hv] using hlam0 v
  have hlam'_S : ∀ γ ∈ T.S, lam' (T.lab γ) = lamc d := fun γ hγ => by
    have hne : T.lab γ ≠ z := hcut.pre_out z rfl γ hγ
    rw [hlam'def, Function.update_of_ne hne, hcrit γ hγ]
  have hσ₀_pos : 0 < SCProb.hcMu G lam' σ₀ := by
    have hZ := hcZ_pos G hlam0
    have hZ' := hcZ_pos G hlam'0
    have hwpos : 0 < SCProb.hcWeight G lam σ := by
      unfold SCProb.hcMu at hσ
      exact (div_pos_iff_of_pos_right hZ).1 hσ
    unfold SCProb.hcMu
    exact div_pos (hcWeight_update_pos G hlam0 z hwpos) hZ'
  have hfib_pos : 0 < ∑ τ, (if (∀ v ∈ SCCutsPre.bdry d T, τ v = σ₀ v) then
      SCProb.hcMu G lam' τ else 0) := by
    have hle : (if (∀ v ∈ SCCutsPre.bdry d T, σ₀ v = σ₀ v) then SCProb.hcMu G lam' σ₀ else 0) ≤
        ∑ τ, (if (∀ v ∈ SCCutsPre.bdry d T, τ v = σ₀ v) then SCProb.hcMu G lam' τ else 0) :=
      Finset.single_le_sum
        (f := fun τ => if (∀ v ∈ SCCutsPre.bdry d T, τ v = σ₀ v) then SCProb.hcMu G lam' τ else 0)
        (fun τ _ => by
          split_ifs
          · exact SCPositive.hcMu_nonneg G hlam'0 τ
          · exact le_rfl) (Finset.mem_univ σ₀)
    rw [if_pos (fun _ _ => rfl)] at hle
    linarith
  have hobs : SCCutsPre.occB w = SCCutsPre.rowObs T 0 1 (fun _ => 0) := by
    funext τ; unfold SCCutsPre.rowObs; simp [hcut.root_lab]
  have hCM := SCCutsPre.N.cut_markov_proof hd V G lam' hlam'0 w (some z) T hcut
    (fun γ hγ => by rw [hlam'_S γ hγ]; exact lamc_pos hd)
    (fun b hb => by rw [← Option.some.inj hb]; simp [lam'])
    0 1 (fun _ => 0) (fun _ h => absurd rfl h) σ₀ hfib_pos
  have hσeq : ∀ γ ∈ T.P, σ₀ (T.lab γ) = σ (T.lab γ) := fun γ hγ =>
    Function.update_of_ne (hbdry_ne_z γ hγ) false σ
  have hpred := predObs_fwdCut_eq_fwdOcc G d hd hchk hp0 hq₀ hr₀ hD hrD hlam'_S σ σ₀ hσeq
  dsimp only at hpred
  rw [← hzdef, ← hwdef, ← hTdef] at hpred
  dsimp only
  unfold tval
  dsimp only
  rw [← hTdef, condE_insert_vacant_eq G hlam0 z (SCCutsPre.bdry d T) (SCCutsPre.occB w) σ, hobs]
  change (d : ℝ)⁻¹ - SCCutsPre.Mcut (SCProb.hcMu G lam') T
      (SCCutsPre.rowObs T 0 1 (fun _ => 0)) σ₀ = _
  rw [hCM, zero_add, hpred]

/-- Bias bound `|hcOcc G lam (univ.erase z) w - 1/d| ≤ (2 * C_P7) * d^(-(1/2 * R))` for a test
dart `z → w` reached at depth `r₀ ≤ R` from a live batch start `p₀ → v₀`. -/
lemma bias_fwdCut (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (hP6 : SCCutsPre.P6Stmt d) (hP7 : SCCutsPre.P7Stmt d)
    {lamLo Cb : ℝ} (hlo : 0 < lamLo) {lam : V → ℝ} {O : Finset V} {W : V → ℝ} {a₀ x : V}
    (hRow : RowOK G d lamLo Cb lam O W a₀ x)
    {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hc01 : c0 ≤ 1) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {k' M : ℕ} (hk' : k' < nBat R θ) {u : List V} (hu : u ∈ rtPre G a₀ x M)
    (hM : (batAt R θ k').start ≤ M)
    (hchkAt : chkAt G d c0 W O R θ a₀ x u k')
    {r₀ : ℕ} (hr₀1 : 1 ≤ r₀) (hr₀R : r₀ ≤ R)
    {q₀ : List V} (hq₀ : q₀ ∈ SCLarge.fwdPaths G (prd a₀ u (batAt R θ k').start)
      (vtx x u (batAt R θ k').start) r₀) :
    let p₀ := prd a₀ u (batAt R θ k').start
    let z := q₀.getD r₀ p₀
    let w := q₀.getLastD p₀
    |SCClock.hcOcc G lam (univ.erase z) w - (d : ℝ)⁻¹| ≤
      (2 * Classical.choose hP7) * (d : ℝ) ^ (-(1 / 2 * (R : ℝ))) := by
  set p₀ := prd a₀ u (batAt R θ k').start with hp₀def
  set v₀ := vtx x u (batAt R θ k').start with hv₀def
  set z := q₀.getD r₀ p₀ with hzdef
  set w := q₀.getLastD p₀ with hwdef
  obtain ⟨hchkPre, hchkJ1, hchkFwd⟩ := hchkAt
  obtain ⟨_, _, _, hulen, _⟩ := rtPre_props G hu
  -- Extract `bPlus G d O p₀ v₀ (jHor d R) ≤ (d⁻¹)^(1000 * R)` from `chkJ1` and `chkPre`
  have hbPlus_start : SCCutsPre.bPlus G d O p₀ v₀ (jHor d R) ≤ ((d : ℝ)⁻¹) ^ (1000 * R) := by
    have h2 := hchkJ1.2
    by_cases hst0 : (batAt R θ k').start = 0
    · simp only [hst0, decide_true, ↓reduceIte] at h2
      rwa [hp₀def, hv₀def, hst0]
    · simp only [hst0, decide_false, Bool.false_eq_true, ↓reduceIte] at h2
      have hv₀_notO : v₀ ∉ O := by
        apply hchkPre v₀
        have hlen_tk : (u.take ((batAt R θ k').start + 1)).length = (batAt R θ k').start + 1 := by
          rw [List.length_take]; omega
        rw [List.mem_iff_getElem]
        refine ⟨(batAt R θ k').start - 1, by simp [hlen_tk]; omega, ?_⟩
        rw [List.getElem_tail, List.getElem_take]
        rw [hv₀def, vtx_eq_getElem (by omega)]
        congr 1; omega
      unfold SCCutsPre.bDart at h2
      rwa [if_neg hv₀_notO] at h2
  -- Show `q₀.tail ∈ survivors G O p₀ v₀ r₀` and `w ∉ O`
  have hq₀' := hq₀
  unfold SCLarge.fwdPaths at hq₀'
  rw [Finset.mem_filter, Walks.mem_pfrom] at hq₀'
  obtain ⟨⟨hq₀head, hq₀nd, hq₀ch⟩, hq₀len, hq₀1⟩ := hq₀'
  have hp₀v₀ : G.Adj p₀ v₀ := rtPre_adj_prd_vtx G hRow.dart hu hM
  have hzw : G.Adj z w := by
    have hz_eq : z = q₀[r₀]'(by omega) := List.getD_eq_getElem q₀ p₀ (by omega)
    have hw_eq : w = q₀[r₀ + 1]'(by omega) := getLastD_eq_getElem_of_length p₀ hq₀len
    rw [hz_eq, hw_eq]
    exact List.isChain_iff_getElem.1 hq₀ch r₀ (by omega)
  have hw_notO : w ∉ O := (hchkFwd.2.2 r₀ hr₀1 (by omega) q₀ hq₀).1
  have hsurv : q₀.tail ∈ SCCutsPre.survivors G O p₀ v₀ r₀ := by
    unfold SCCutsPre.survivors
    rw [Finset.mem_filter, Walks.mem_pfrom]
    have hq₀_cons : q₀ = p₀ :: q₀.tail := by
      cases q₀ with
      | nil => simp at hq₀head
      | cons a rest => simp at hq₀head; subst hq₀head; rfl
    have htail_head : q₀.tail.head? = some v₀ := by
      rw [hq₀_cons] at hq₀1; simpa [List.head?_eq_getElem?] using hq₀1
    have htail_nd : q₀.tail.Nodup := hq₀nd.tail
    have htail_ch : q₀.tail.IsChain G.Adj := hq₀ch.tail
    have hp₀_notin : p₀ ∉ q₀.tail := by
      rw [hq₀_cons] at hq₀nd; exact (List.nodup_cons.1 hq₀nd).1
    refine ⟨⟨htail_head, htail_nd, htail_ch⟩, by simp [hq₀len], hp₀_notin, ?_⟩
    intro y hy
    rw [List.mem_iff_getElem] at hy
    obtain ⟨m, hm, rfl⟩ := hy
    have hmlen : m < r₀ - 1 := by simp [hq₀len] at hm; omega
    -- `q₀.tail.tail.dropLast[m] = q₀[m + 2]` is the endpoint of `q₀.take (m + 3) ∈ fwdPaths ... (m + 1)`
    have hpre_mem : q₀.take (m + 3) ∈ SCLarge.fwdPaths G p₀ v₀ (m + 1) := by
      unfold SCLarge.fwdPaths
      rw [Finset.mem_filter, Walks.mem_pfrom]
      refine ⟨⟨by rw [List.head?_take, if_neg (by omega)]; exact hq₀head,
        hq₀nd.take, hq₀ch.take (m + 3)⟩, by rw [List.length_take]; omega,
        by rw [List.getElem?_take_of_lt (by omega)]; exact hq₀1⟩
    have hnotO := (hchkFwd.2.2 (m + 1) (by omega) (by omega) _ hpre_mem).1
    have hlast_eq : (q₀.take (m + 3)).getLastD p₀ = q₀.tail.tail.dropLast[m]'hm := by
      have htk_len : (q₀.take (m + 3)).length = (m + 2) + 1 := by rw [List.length_take]; omega
      rw [getLastD_eq_getElem_of_length p₀ htk_len, List.getElem_take,
        List.getElem_dropLast hm, List.getElem_tail, List.getElem_tail]
    rwa [← hlast_eq]
  have htail_drop_last : q₀.tail.dropLast.getLastD v₀ = z := by
    have hdl_len : q₀.tail.dropLast.length = (r₀ - 1) + 1 := by simp [hq₀len]; omega
    rw [getLastD_eq_getElem_of_length v₀ hdl_len, List.getElem_dropLast (by omega),
      List.getElem_tail, hzdef, List.getD_eq_getElem _ _ (by omega)]
    congr 1; omega
  have htail_last : q₀.tail.getLastD v₀ = w := by
    have htlen : q₀.tail.length = r₀ + 1 := by simp [hq₀len]
    rw [getLastD_eq_getElem_of_length v₀ htlen, List.getElem_tail, hwdef,
      getLastD_eq_getElem_of_length p₀ hq₀len]
  -- Pick `J := jHor d R - r₀ - 4` so `(J + 4) + r₀ = jHor d R` and `(d : ℝ)^R ≤ J`
  set J : ℕ := jHor d R - r₀ - 4 with hJdef
  have hJ_sum : (J + 4) + r₀ = jHor d R := by unfold jHor at *; omega
  have hJ_ge_pow : (d : ℝ) ^ R ≤ (J : ℝ) := by
    have h1 : ⌈(d : ℝ) ^ R⌉₊ ≤ J := by unfold jHor at *; omega
    exact (Nat.le_ceil ((d : ℝ) ^ R)).trans (by exact_mod_cast h1)
  have hJ1 : 1 ≤ J := by unfold jHor at *; omega
  -- Apply `hP6.1` at horizon `J + 4` and prefix length `r₀`
  have hP6_cmp := (Classical.choose_spec hP6).2 V G hdeg |>.1 O p₀ v₀ (J + 4) r₀ hp₀v₀ hr₀1
  have hterm_le : ((d : ℝ)⁻¹) ^ r₀ * SCCutsPre.bDart G d O z w (J + 4) ≤
      SCCutsPre.bPlus G d O p₀ v₀ (jHor d R) := by
    rw [← hJ_sum]
    refine le_trans ?_ hP6_cmp
    rw [← htail_drop_last, ← htail_last]
    refine Finset.single_le_sum
      (f := fun l => ((d : ℝ)⁻¹) ^ r₀ * SCCutsPre.bDart G d O (l.dropLast.getLastD v₀) (l.getLastD v₀) (J + 4))
      (fun l hl => ?_) hsurv
    refine mul_nonneg (by positivity) ?_
    unfold SCCutsPre.bDart
    split_ifs
    · norm_num
    · unfold SCCutsPre.survivors at hl
      rw [Finset.mem_filter, Walks.mem_pfrom] at hl
      obtain ⟨⟨_, _, hlch⟩, hllen, _, _⟩ := hl
      have hadj_l : G.Adj (l.dropLast.getLastD v₀) (l.getLastD v₀) := by
        have hdl_len : l.dropLast.length = (r₀ - 1) + 1 := by simp [hllen]; omega
        have hdl : l.dropLast.getLastD v₀ = l[r₀ - 1]'(by omega) := by
          rw [getLastD_eq_getElem_of_length v₀ hdl_len, List.getElem_dropLast (by omega)]
        have hl' : l.getLastD v₀ = l[r₀]'(by omega) := getLastD_eq_getElem_of_length v₀ hllen
        rw [hdl, hl']
        have hidx : (r₀ - 1) + 1 = r₀ := by omega
        simpa [hidx] using List.isChain_iff_getElem.1 hlch (r₀ - 1) (by omega)
      exact SCCutsPre.N.p6_ext_aux.bPlus_nonneg (by omega) hdeg O hadj_l.symm (J + 4)
  have hd0 : (0 : ℝ) < d := by positivity
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hbPlus_w : SCCutsPre.bPlus G d O z w (J + 4) ≤ (d : ℝ) ^ (-(R : ℝ)) := by
    have hbDart_eq : SCCutsPre.bDart G d O z w (J + 4) = SCCutsPre.bPlus G d O z w (J + 4) := by
      unfold SCCutsPre.bDart; rw [if_neg hw_notO]
    rw [hbDart_eq] at hterm_le
    have h1 := hterm_le.trans hbPlus_start
    have hd_r0 : (0 : ℝ) < (d : ℝ) ^ r₀ := pow_pos hd0 r₀
    have hmul := mul_le_mul_of_nonneg_left h1 hd_r0.le
    have hcancel : (d : ℝ) ^ r₀ * (((d : ℝ)⁻¹) ^ r₀ * SCCutsPre.bPlus G d O z w (J + 4)) =
        SCCutsPre.bPlus G d O z w (J + 4) := by
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hd0.ne', one_pow, one_mul]
    rw [hcancel] at hmul
    have hpow_le : (d : ℝ) ^ r₀ * ((d : ℝ)⁻¹) ^ (1000 * R) ≤ (d : ℝ) ^ (-(R : ℝ)) := by
      have hsplit : ((d : ℝ)⁻¹) ^ (1000 * R) = ((d : ℝ)⁻¹) ^ r₀ * ((d : ℝ)⁻¹) ^ (1000 * R - r₀) := by
        rw [← pow_add, Nat.add_sub_cancel' (by omega)]
      rw [hsplit, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hd0.ne', one_pow, one_mul,
        inv_pow, Real.rpow_neg hd0.le, Real.rpow_natCast]
      exact inv_anti₀ (pow_pos hd0 R) (pow_le_pow_right₀ hd1 (by omega))
    exact hmul.trans hpow_le
  -- Apply `hP7`
  have hP7_spec := Classical.choose_spec hP7
  have hlamBound : ∀ v, 0 ≤ lam v ∧ lam v ≤ lamc d := fun v => by
    rcases hRow.lam_ok v with h0 | ⟨h1, h2⟩
    · exact ⟨by linarith, by rw [h0]; exact (lamc_pos hd).le⟩
    · exact ⟨by linarith, h2⟩
  have hP7_bd := hP7_spec.2 V G hdeg lam O hlamBound hRow.crit z w J hzw (hRow.crit w hw_notO) hJ1
  have hsqrt1 : 1 / Real.sqrt J ≤ (d : ℝ) ^ (-(1 / 2 * (R : ℝ))) := by
    have hpow_pos : (0 : ℝ) < (d : ℝ) ^ R := pow_pos hd0 R
    have h1 : 1 / Real.sqrt J ≤ 1 / Real.sqrt ((d : ℝ) ^ R) :=
      one_div_le_one_div_of_le (Real.sqrt_pos.2 hpow_pos) (Real.sqrt_le_sqrt hJ_ge_pow)
    have h2 : 1 / Real.sqrt ((d : ℝ) ^ R) = (d : ℝ) ^ (-(1 / 2 * (R : ℝ))) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hd0.le, one_div,
        ← Real.rpow_neg hd0.le]
      congr 1; ring
    exact h1.trans_eq h2
  have hsqrt2 : Real.sqrt (SCCutsPre.bPlus G d O z w (J + 4)) ≤ (d : ℝ) ^ (-(1 / 2 * (R : ℝ))) := by
    have h1 := Real.sqrt_le_sqrt hbPlus_w
    have h2 : Real.sqrt ((d : ℝ) ^ (-(R : ℝ))) = (d : ℝ) ^ (-(1 / 2 * (R : ℝ))) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hd0.le]; congr 1; ring
    exact h1.trans_eq h2
  calc |SCClock.hcOcc G lam (univ.erase z) w - (d : ℝ)⁻¹|
      ≤ Classical.choose hP7 * (1 / Real.sqrt J + Real.sqrt (SCCutsPre.bPlus G d O z w (J + 4))) :=
        hP7_bd
    _ ≤ Classical.choose hP7 * ((d : ℝ) ^ (-(1 / 2 * (R : ℝ))) + (d : ℝ) ^ (-(1 / 2 * (R : ℝ)))) :=
        mul_le_mul_of_nonneg_left (add_le_add hsqrt1 hsqrt2) hP7_spec.1
    _ = (2 * Classical.choose hP7) * (d : ℝ) ^ (-(1 / 2 * (R : ℝ))) := by ring

end TvalAndBias

/-! ## Section 5: Reference transfer (`T0Ref`), `aRef` contraction, and `prefixTstList` -/

section PrefixBounds

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

lemma T0Ref_bounds_of_bound (hdeg : ∀ v, G.degree v ≤ d + 1) {K NB R : ℕ}
    {θ : RPar K NB} {a₀ x : V} {u : List V} {s : ℕ} (hadj : G.Adj (prd a₀ u s) (vtx x u s))
    (σ : V → Bool) {Ma Mg : ℝ} (hMa0 : 0 ≤ Ma) (hMa1 : Ma ≤ 1) (hMg0 : 0 ≤ Mg) (hMg1 : Mg ≤ 1)
    (ha : |aRef d G R θ a₀ x u σ s| ≤ Ma)
    (hg : ∀ w ∈ kidsF G (prd a₀ u s) (vtx x u s), |gRef d G R θ x u s w σ| ≤ Mg) :
    0 ≤ T0Ref d G R θ a₀ x u s σ ∧
      T0Ref d G R θ a₀ x u s σ ≤ Real.exp (Ma + (d : ℝ) * Mg) := by
  set S := (kidsF G (prd a₀ u s) (vtx x u s)).erase (vtx x u (s + 1)) with hSdef
  have hScard : S.card ≤ d := (Finset.card_erase_le).trans (kidsF_card_le G hdeg hadj)
  have ha0 : 0 ≤ 1 + aRef d G R θ a₀ x u σ s := by linarith [(abs_le.1 ha).1]
  have ha_exp : 1 + aRef d G R θ a₀ x u σ s ≤ Real.exp Ma := by
    have h1 : 1 + aRef d G R θ a₀ x u σ s ≤ 1 + Ma := by linarith [(abs_le.1 ha).2]
    exact h1.trans (by linarith [Real.add_one_le_exp Ma])
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ ∏ w ∈ S, (1 + t * gRef d G R θ x u s w σ) ∧
      ∏ w ∈ S, (1 + t * gRef d G R θ x u s w σ) ≤ Real.exp ((d : ℝ) * Mg) := by
    intro t ht
    have htg : ∀ w ∈ S, |t * gRef d G R θ x u s w σ| ≤ Mg := fun w hw => by
      rw [abs_mul, abs_of_nonneg ht.1]
      calc t * |gRef d G R θ x u s w σ| ≤ 1 * Mg :=
            mul_le_mul ht.2 (hg w (Finset.mem_of_mem_erase hw)) (abs_nonneg _) zero_le_one
        _ = Mg := one_mul Mg
    obtain ⟨h0, h1⟩ := prod_one_add_bounds S (fun w => t * gRef d G R θ x u s w σ) hMg0 hMg1 htg
    refine ⟨h0, h1.trans (Real.exp_le_exp.2 ?_)⟩
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hScard) hMg0
  have hint_nonneg : 0 ≤ ∫ t in (0 : ℝ)..1, ∏ w ∈ S, (1 + t * gRef d G R θ x u s w σ) :=
    intervalIntegral.integral_nonneg (by norm_num) fun t ht => (hpt t ht).1
  have hcont : Continuous (fun t : ℝ => ∏ w ∈ S, (1 + t * gRef d G R θ x u s w σ)) :=
    continuous_finsetProd S fun _ _ => continuous_const.add (continuous_id.mul continuous_const)
  have hint_le : ∫ t in (0 : ℝ)..1, ∏ w ∈ S, (1 + t * gRef d G R θ x u s w σ) ≤
      Real.exp ((d : ℝ) * Mg) := by
    have h1 := intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 1) (by norm_num)
      (hcont.intervalIntegrable 0 1) (intervalIntegrable_const (μ := MeasureTheory.volume))
      fun t ht => (hpt t ht).2
    simpa [intervalIntegral.integral_const] using h1
  unfold T0Ref
  rw [← hSdef]
  refine ⟨mul_nonneg ha0 hint_nonneg, ?_⟩
  calc (1 + aRef d G R θ a₀ x u σ s) * ∫ t in (0 : ℝ)..1, ∏ w ∈ S, (1 + t * gRef d G R θ x u s w σ)
      ≤ Real.exp Ma * Real.exp ((d : ℝ) * Mg) := mul_le_mul ha_exp hint_le hint_nonneg (Real.exp_pos _).le
    _ = Real.exp (Ma + (d : ℝ) * Mg) := (Real.exp_add _ _).symm

lemma aRef_succ_contraction (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {K NB R : ℕ}
    {θ : RPar K NB} {a₀ x : V} {u : List V} {s : ℕ} (hadj : G.Adj (prd a₀ u s) (vtx x u s))
    (σ : V → Bool) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hKP : (d : ℝ) * (2 : ℝ) ^ d * δ ≤ 1 / 10)
    (ha : |aRef d G R θ a₀ x u σ s| ≤ 1 / 10)
    (hg : ∀ w ∈ kidsF G (prd a₀ u s) (vtx x u s), |gRef d G R θ x u s w σ| ≤ δ) :
    |aRef d G R θ a₀ x u σ (s + 1)| ≤
      (11 / 15 : ℝ) * |aRef d G R θ a₀ x u σ s| + (d : ℝ) * (2 : ℝ) ^ d * δ := by
  set a := aRef d G R θ a₀ x u σ s with hadef
  set S := (kidsF G (prd a₀ u s) (vtx x u s)).erase (vtx x u (s + 1)) with hSdef
  set P := prodOne S (fun w => gRef d G R θ x u s w σ) with hPdef
  have hScard : S.card ≤ d := (Finset.card_erase_le).trans (kidsF_card_le G hdeg hadj)
  have hPdiff : |P - 1| ≤ (d : ℝ) * (2 : ℝ) ^ d * δ := by
    have h1 := prod_one_add_sub_one_le S (fun w => gRef d G R θ x u s w σ) hδ0 hδ1
      (fun w hw => hg w (Finset.mem_of_mem_erase hw))
    have h2 : (S.card : ℝ) * (2 : ℝ) ^ S.card ≤ (d : ℝ) * (2 : ℝ) ^ d :=
      mul_le_mul (by exact_mod_cast hScard) (pow_le_pow_right₀ (by norm_num) hScard)
        (by positivity) (Nat.cast_nonneg d)
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hδ0)
  have hP_lo : 9 / 10 ≤ P := by linarith [(abs_le.1 hPdiff).1, hKP]
  have hP_hi : P ≤ 11 / 10 := by linarith [(abs_le.1 hPdiff).2, hKP]
  have ha_lo : 9 / 10 ≤ 1 + a := by linarith [(abs_le.1 ha).1]
  have hX_lo : 1 / 2 ≤ (1 + a) * P := by nlinarith
  have hd_ge2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hden_ge : 3 / 2 ≤ (d : ℝ) - 1 + (1 + a) * P := by linarith
  have hnum_le : |1 - (1 + a) * P| ≤ (11 / 10) * |a| + (d : ℝ) * (2 : ℝ) ^ d * δ := by
    have hsplit : 1 - (1 + a) * P = -(a * P) + (1 - P) := by ring
    rw [hsplit]
    have h1 := abs_add_le (-(a * P)) (1 - P)
    rw [abs_neg, abs_mul, abs_sub_comm 1 P, abs_of_nonneg (by linarith : 0 ≤ P)] at h1
    nlinarith [abs_nonneg a]
  change |(1 - (1 + a) * P) / ((d : ℝ) - 1 + (1 + a) * P)| ≤ _
  rw [abs_div, abs_of_pos (by linarith : 0 < (d : ℝ) - 1 + (1 + a) * P),
    div_le_iff₀ (by linarith : 0 < (d : ℝ) - 1 + (1 + a) * P)]
  have hKP0 : 0 ≤ (d : ℝ) * (2 : ℝ) ^ d * δ := by positivity
  nlinarith [hnum_le, hden_ge, abs_nonneg a, hKP0]

lemma sum_abs_aRef_le (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {K NB R : ℕ}
    {θ : RPar K NB} {a₀ x : V} {u : List V} (σ : V → Bool) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hKP : (d : ℝ) * (2 : ℝ) ^ d * δ ≤ 1 / 10) (N : ℕ)
    (hadj : ∀ s < N, G.Adj (prd a₀ u s) (vtx x u s))
    (ha : ∀ s < N, |aRef d G R θ a₀ x u σ s| ≤ 1 / 10)
    (hg : ∀ s < N, ∀ w ∈ kidsF G (prd a₀ u s) (vtx x u s), |gRef d G R θ x u s w σ| ≤ δ) :
    ∑ s ∈ range N, |aRef d G R θ a₀ x u σ s| ≤
      (15 / 4 : ℝ) * (N : ℝ) * ((d : ℝ) * (2 : ℝ) ^ d * δ) := by
  cases N with
  | zero => simp
  | succ M =>
    set S := ∑ s ∈ range (M + 1), |aRef d G R θ a₀ x u σ s| with hSdef
    have hsplit : S = ∑ s ∈ range M, |aRef d G R θ a₀ x u σ (s + 1)| := by
      rw [hSdef, Finset.sum_range_succ']
      simp [aRef]
    have hle : S ≤ (11 / 15 : ℝ) * ∑ s ∈ range M, |aRef d G R θ a₀ x u σ s| +
        (M : ℝ) * ((d : ℝ) * (2 : ℝ) ^ d * δ) := by
      rw [hsplit]
      calc ∑ s ∈ range M, |aRef d G R θ a₀ x u σ (s + 1)|
          ≤ ∑ s ∈ range M, ((11 / 15 : ℝ) * |aRef d G R θ a₀ x u σ s| +
              (d : ℝ) * (2 : ℝ) ^ d * δ) :=
            Finset.sum_le_sum fun s hs => by
              rw [Finset.mem_range] at hs
              exact aRef_succ_contraction G d hd hdeg (hadj s (by omega)) σ hδ0 hδ1 hKP
                (ha s (by omega)) (hg s (by omega))
        _ = (11 / 15 : ℝ) * ∑ s ∈ range M, |aRef d G R θ a₀ x u σ s| +
              (M : ℝ) * ((d : ℝ) * (2 : ℝ) ^ d * δ) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
              nsmul_eq_mul]
    have hsub : ∑ s ∈ range M, |aRef d G R θ a₀ x u σ s| ≤ S :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ M))
        fun _ _ _ => abs_nonneg _
    have hMle : (M : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ M
    have hKP0 : 0 ≤ (d : ℝ) * (2 : ℝ) ^ d * δ := by positivity
    nlinarith [hle, hsub, hMle, hKP0]

/-- The prefix test list for a route `u` of length `N + 1`: for each step `s < N` and each forward
child `w ∈ kidsF G (prd s) (vtx s)`, the uniform-depth forward cut test at scale `R`. -/
def prefixTstList {K NB : ℕ} (R : ℕ) (θ : RPar K NB) (a₀ x : V) (u : List V) (N : ℕ) :
    List (Tst V d) :=
  (List.range N).flatMap fun s =>
    let B' := batAt R θ (batOf R θ s)
    let Ds := B'.dep - (s - B'.start) - 1
    let z := vtx x u s
    let p := prd a₀ u s
    (kidsF G p z).toList.map fun w => ⟨z, w, fwdCut G d z w Ds, R⟩

lemma prefixTstList_length_le (hdeg : ∀ v, G.degree v ≤ d + 1) {K NB R : ℕ}
    (θ : RPar K NB) {a₀ x : V} (hadj : G.Adj a₀ x) {M : ℕ} {u : List V}
    (hu : u ∈ rtPre G a₀ x M) {N : ℕ} (hNM : N ≤ M) :
    (prefixTstList G d R θ a₀ x u N).length ≤ N * d := by
  unfold prefixTstList
  rw [List.length_flatMap]
  have h1 : ∀ s ∈ List.range N,
      ((kidsF G (prd a₀ u s) (vtx x u s)).toList.map
        (fun w => (⟨vtx x u s, w, fwdCut G d (vtx x u s) w
          ((batAt R θ (batOf R θ s)).dep - (s - (batAt R θ (batOf R θ s)).start) - 1), R⟩ : Tst V d))).length ≤ d := by
    intro s hs
    rw [List.mem_range] at hs
    rw [List.length_map, Finset.length_toList]
    exact kidsF_card_le G hdeg (rtPre_adj_prd_vtx G hadj hu (by omega))
  calc ((List.range N).map _).sum ≤ ((List.range N).map (fun _ => d)).sum :=
        List.sum_le_sum h1
    _ = N * d := by simp [List.map_const', List.sum_replicate]

lemma prefixTstList_props (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (hP6 : SCCutsPre.P6Stmt d) (hP7 : SCCutsPre.P7Stmt d)
    {lamLo Cb : ℝ} (hlo : 0 < lamLo) {lam : V → ℝ} {O : Finset V} {W : V → ℝ} {a₀ x : V}
    (hRow : RowOK G d lamLo Cb lam O W a₀ x)
    {c0 : ℝ} {K : ℕ} (hc0 : 0 < c0) (hc01 : c0 ≤ 1)
    (hR2 : 2 ≤ Rsc G d c0 W x)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K (Rsc G d c0 W x))
    {N : ℕ} (hNtot : N ≤ totLen θ) {u : List V} (hu : u ∈ rtPre G a₀ x N)
    (hlive : ∀ k' < nBat (Rsc G d c0 W x) θ, (batAt (Rsc G d c0 W x) θ k').start < N →
      chkAt G d c0 W O (Rsc G d c0 W x) θ a₀ x u k') :
    let R := Rsc G d c0 W x
    let tl := prefixTstList G d R θ a₀ x u N
    (∀ t ∈ tl, TstOK G d lam (1 / 2) 3 (2 * Classical.choose hP7) 1 t ∧
      (t.sc : ℝ) ≤ 1 * ((SCCutsPre.rx G d W x : ℝ) + 1) ∧
      ∃ y ∈ u, y = t.hd ∨ G.Adj y t.hd) ∧
    (∀ s_sc : ℕ, (((tl.filter (fun t => t.sc = s_sc)).length : ℕ) : ℝ) ≤
      (10 * (K : ℝ) / c0 * (d : ℝ)) * (1 + (s_sc : ℝ)) ^ 1) ∧
    (∀ σ : V → Bool, 0 < SCProb.hcMu G lam σ → ∀ s < N,
      ∀ w ∈ kidsF G (prd a₀ u s) (vtx x u s),
      ∃ t ∈ tl, t.sc = R ∧
        tval (SCProb.hcMu G lam) t σ = (1 - (d : ℝ)⁻¹) * gRef d G R θ x u s w σ) := by
  set R := Rsc G d c0 W x with hRdef
  have hR1 : 1 ≤ R := by omega
  set tl := prefixTstList G d R θ a₀ x u N with htldef
  obtain ⟨_, _, _, hulen, _⟩ := rtPre_props G hu
  have hlam0 : ∀ v, 0 ≤ lam v := fun v => by
    rcases hRow.lam_ok v with h0 | ⟨h1, _⟩
    · linarith
    · linarith
  -- Common geometry for any step `s < N` and forward child `w ∈ kidsF`
  have hstep_geom : ∀ s < N, ∀ w ∈ kidsF G (prd a₀ u s) (vtx x u s),
      let k' := batOf R θ s
      let B' := batAt R θ k'
      let j_step := s - B'.start
      let Ds := B'.dep - j_step - 1
      let q₀ := routeSeg a₀ u B'.start j_step ++ [w]
      k' < nBat R θ ∧ B'.start ≤ s ∧ s < B'.start + B'.len ∧
      R ≤ Ds ∧ Ds ≤ 3 * R - 1 ∧ (j_step + 1) + Ds ≤ 3 * R ∧ j_step + 1 ≤ R ∧
      chkAt G d c0 W O R θ a₀ x u k' ∧
      prd a₀ u B'.start ∈ insert a₀ (retInt G R θ a₀ x u k') ∧
      q₀ ∈ SCLarge.fwdPaths G (prd a₀ u B'.start) (vtx x u B'.start) (j_step + 1) ∧
      q₀.getD (j_step + 1) (prd a₀ u B'.start) = vtx x u s ∧
      q₀.getLastD (prd a₀ u B'.start) = w := by
    intro s hs w hw
    dsimp only
    have hcov := batOf_covering hc0 hc01 hR1 hθ (lt_of_lt_of_le hs hNtot)
    set k' := batOf R θ s with hk'def
    set B' := batAt R θ k' with hB'def
    have hcov_lt : k' < nBat R θ := hcov.1
    have hcov_le : B'.start ≤ s := hcov.2.1
    have hcov_gt : s < B'.start + B'.len := hcov.2.2
    have hbnd := batAt_bounds hc0 hc01 hR1 hθ hcov_lt
    dsimp only at hbnd
    rw [← hB'def] at hbnd
    have hBlen1 : 1 ≤ B'.len := hbnd.1
    have hBlenR : B'.len ≤ R := hbnd.2.1
    have hBdep2 : 2 * R ≤ B'.dep := hbnd.2.2.1
    have hBdep3 : B'.dep ≤ 3 * R := hbnd.2.2.2.1
    set j_step := s - B'.start with hjdef
    have hchkAt := hlive k' hcov_lt (lt_of_le_of_lt hcov_le hs)
    have hp0 : prd a₀ u B'.start ∈ insert a₀ (retInt G R θ a₀ x u k') :=
      prd_mem_inc G hc0 hc01 hR1 hθ hRow.dart hcov_lt hu (by rw [← hB'def]; omega)
    have hseg := routeSeg_mem_fwdPaths G hRow.dart hu (t₀ := B'.start) (j := j_step) (by omega)
    have hseg_last : (routeSeg a₀ u B'.start j_step).getLastD (prd a₀ u B'.start) = vtx x u s := by
      rw [routeSeg_getLastD (x := x) hulen (by omega)]; congr 1; omega
    have hseg_prev : (routeSeg a₀ u B'.start j_step).getD j_step (prd a₀ u B'.start) = prd a₀ u s := by
      rw [routeSeg_prev (x := x) hulen (by omega)]; congr 1; omega
    have hw' : w ∈ (G.neighborFinset ((routeSeg a₀ u B'.start j_step).getLastD (prd a₀ u B'.start))).erase
        ((routeSeg a₀ u B'.start j_step).getD j_step (prd a₀ u B'.start)) := by
      rw [hseg_last, hseg_prev]; exact hw
    have hq₀ := fwdPath_extend G hchkAt.2.2 hp0 hseg (by omega) hw'
    have hseg_len : (routeSeg a₀ u B'.start j_step).length = j_step + 2 :=
      routeSeg_length (a₀ := a₀) hulen (by omega)
    have hq₀_prev : (routeSeg a₀ u B'.start j_step ++ [w]).getD (j_step + 1) (prd a₀ u B'.start) =
        vtx x u s := by
      rw [List.getD_eq_getElem _ _ (by simp [hseg_len]), List.getElem_append_left (by omega)]
      rw [← hseg_last, getLastD_eq_getElem_of_length _ hseg_len]
    refine ⟨hcov_lt, hcov_le, hcov_gt, by omega, by omega, by omega, by omega,
      hchkAt, hp0, hq₀, hq₀_prev, by simp⟩
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · -- (1) `TstOK`, `t.sc ≤ 1 * (rx + 1)`, and `∃ y ∈ u, y = t.hd ∨ G.Adj y t.hd`
    intro t ht
    unfold prefixTstList at ht
    rw [List.mem_flatMap] at ht
    obtain ⟨s, hs, ht'⟩ := ht
    rw [List.mem_range] at hs
    rw [List.mem_map] at ht'
    obtain ⟨w, hw, rfl⟩ := ht'
    rw [Finset.mem_toList] at hw
    obtain ⟨hk', hst_le, hs_lt, hDs_lo, hDs_hi, hsum_le, hr0_le, hchkAt, hp0, hq₀, hq₀_prev,
      hq₀_last⟩ := hstep_geom s hs w hw
    have hprops := fwdCut_isCut_and_props G d (by omega) hchkAt.2.2 hp0 hq₀ (by omega)
      (by omega) hsum_le hRow.crit
    rw [hq₀_prev, hq₀_last] at hprops
    have hbias := bias_fwdCut G d hd hdeg hP6 hP7 hlo hRow hc0 hc01 hR1 hθ hk' hu
      (by omega) hchkAt (by omega) hr0_le hq₀
    dsimp only at hbias
    rw [hq₀_prev, hq₀_last] at hbias
    have htok : TstOK G d lam (1 / 2) 3 (2 * Classical.choose hP7) 1
        ⟨vtx x u s, w, fwdCut G d (vtx x u s) w
          ((batAt R θ (batOf R θ s)).dep - (s - (batAt R θ (batOf R θ s)).start) - 1), R⟩ :=
      { sc_pos := hR1
        cut := hprops.1
        bal := hprops.2.2.2.1
        dep_lo := fun k hk => by
          rw [hprops.2.2.1 [] hprops.1.root_mem, Finset.mem_singleton] at hk
          subst hk; simp only [List.length_nil, Nat.sub_zero]
          have : (R : ℝ) ≤ ((batAt R θ (batOf R θ s)).dep - (s - (batAt R θ (batOf R θ s)).start) - 1 : ℕ) := by
            exact_mod_cast hDs_lo
          linarith
        dep_hi := fun k hk => by
          rw [hprops.2.2.1 [] hprops.1.root_mem, Finset.mem_singleton] at hk
          subst hk; simp only [List.length_nil, Nat.sub_zero]
          have : ((batAt R θ (batOf R θ s)).dep - (s - (batAt R θ (batOf R θ s)).start) - 1 : ℕ) ≤ 3 * R := by
            omega
          exact_mod_cast this
        crit := hprops.2.2.2.2.1
        bias := hbias }
    have hrsc : (R : ℝ) ≤ 1 * ((SCCutsPre.rx G d W x : ℝ) + 1) := by
      have h1 := rsc_le_mul_rx G hd hc0 W x hR2
      have hrx0 : (0 : ℝ) ≤ (SCCutsPre.rx G d W x : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hy : ∃ y ∈ u, y = w ∨ G.Adj y w := by
      refine ⟨vtx x u s, ?_, Or.inr ?_⟩
      · rw [vtx_eq_getElem (by omega)]; exact List.getElem_mem (by omega)
      · exact (SimpleGraph.mem_neighborFinset G _ _).1 (Finset.mem_erase.1 hw).2
    exact ⟨htok, hrsc, hy⟩
  · -- (2) per-scale count
    intro s_sc
    by_cases heq : s_sc = R
    · subst heq
      have h1 : (tl.filter (fun t => t.sc = R)).length ≤ tl.length := List.length_filter_le _ _
      have h2 := prefixTstList_length_le G d hdeg (R := R) θ hRow.dart hu le_rfl
      have h3 : (tl.length : ℝ) ≤ (N : ℝ) * (d : ℝ) := by exact_mod_cast h2
      have h4 : (N : ℝ) ≤ (totLen θ : ℝ) := by exact_mod_cast hNtot
      have h5 := totLen_le_real hc0 hc01 hR1 hθ
      have h6 : (R : ℝ) ≤ (1 + (R : ℝ)) ^ 1 := by simp
      calc ((tl.filter (fun t => t.sc = R)).length : ℝ) ≤ (tl.length : ℝ) := by exact_mod_cast h1
        _ ≤ (N : ℝ) * (d : ℝ) := h3
        _ ≤ (totLen θ : ℝ) * (d : ℝ) := mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg d)
        _ ≤ ((10 * (K : ℝ) / c0) * (R : ℝ)) * (d : ℝ) :=
            mul_le_mul_of_nonneg_right h5 (Nat.cast_nonneg d)
        _ = (10 * (K : ℝ) / c0 * (d : ℝ)) * (R : ℝ) := by ring
        _ ≤ (10 * (K : ℝ) / c0 * (d : ℝ)) * (1 + (R : ℝ)) ^ 1 :=
            mul_le_mul_of_nonneg_left h6 (by positivity)
    · have hempty : tl.filter (fun t => t.sc = s_sc) = [] := by
        rw [List.filter_eq_nil_iff]
        intro t ht
        rw [htldef] at ht
        unfold prefixTstList at ht
        rw [List.mem_flatMap] at ht
        obtain ⟨s, _, ht'⟩ := ht
        rw [List.mem_map] at ht'
        obtain ⟨w, _, rfl⟩ := ht'
        simp [Ne.symm heq]
      rw [← htldef, hempty, List.length_nil, Nat.cast_zero]
      positivity
  · -- (3) membership and `tval = (1 - 1/d) * gRef`
    intro σ hσ s hs w hw
    obtain ⟨hk', hst_le, hs_lt, hDs_lo, hDs_hi, hsum_le, hr0_le, hchkAt, hp0, hq₀, hq₀_prev,
      hq₀_last⟩ := hstep_geom s hs w hw
    refine ⟨⟨vtx x u s, w, fwdCut G d (vtx x u s) w
      ((batAt R θ (batOf R θ s)).dep - (s - (batAt R θ (batOf R θ s)).start) - 1), R⟩, ?_, rfl, ?_⟩
    · unfold prefixTstList
      rw [List.mem_flatMap]
      refine ⟨s, List.mem_range.2 hs, List.mem_map.2 ⟨w, Finset.mem_toList.2 hw, rfl⟩⟩
    · have htval := tval_fwdCut_eq G d hd hchkAt.2.2 hp0 hq₀ (by omega) (by omega) hsum_le
        hlam0 hRow.crit R hσ
      dsimp only at htval
      rw [hq₀_prev, hq₀_last] at htval
      rw [htval]
      unfold gRef
      have hqpos : (0 : ℝ) < 1 - (d : ℝ)⁻¹ := by
        have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
        have : (d : ℝ)⁻¹ ≤ 1 / 2 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by positivity) hd2
        linarith
      rw [mul_div_cancel₀ _ hqpos.ne']

/-- Boundedness of `|partP ... t₀ t₁|` from `J8Stmt` in terms of `∏ T0Ref`. -/
lemma abs_partP_le_of_J8 {c0 ρ κ C_J8 : ℝ} {K : ℕ} {θ : RPar K (nbMax c0)}
    {lam : V → ℝ} {O : Finset V} {W : V → ℝ} {a₀ x : V}
    (hκ : 0 < κ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hCJ8 : 0 ≤ C_J8)
    (hJ8_inst : ∀ (t₀ t₁ : ℕ), t₀ ≤ t₁ → t₁ ≤ totLen θ →
      t₁ - t₀ ≤ Bc c0 K * Rsc G d c0 W x → ∀ u ∈ rtPre G a₀ x t₁,
      (∀ k < nBat (Rsc G d c0 W x) θ, (batAt (Rsc G d c0 W x) θ k).start < t₁ →
        chkAt G d c0 W O (Rsc G d c0 W x) θ a₀ x u k) →
      ∀ σ : V → Bool, 0 < SCProb.hcMu G lam σ →
        |∏ s ∈ Ico t₀ t₁, (-stepF G d lam (Rsc G d c0 W x) θ a₀ x u s σ) -
            ∏ s ∈ Ico t₀ t₁, T0Ref d G (Rsc G d c0 W x) θ a₀ x u s σ| ≤
          C_J8 * (ρ ^ t₀ + (Rsc G d c0 W x : ℝ) * Real.exp (-(κ * (Rsc G d c0 W x : ℝ)))) *
            ∏ s ∈ Ico t₀ t₁, T0Ref d G (Rsc G d c0 W x) θ a₀ x u s σ)
    {t₀ t₁ : ℕ} (ht : t₀ ≤ t₁) (ht_tot : t₁ ≤ totLen θ)
    (ht_Bc : t₁ - t₀ ≤ Bc c0 K * Rsc G d c0 W x) {u : List V} (hu : u ∈ rtPre G a₀ x t₁)
    (hlive : ∀ k < nBat (Rsc G d c0 W x) θ, (batAt (Rsc G d c0 W x) θ k).start < t₁ →
      chkAt G d c0 W O (Rsc G d c0 W x) θ a₀ x u k)
    {σ : V → Bool} (hσ : 0 < SCProb.hcMu G lam σ)
    (hT0_nn : 0 ≤ ∏ s ∈ Ico t₀ t₁, T0Ref d G (Rsc G d c0 W x) θ a₀ x u s σ) :
    |partP G d lam (Rsc G d c0 W x) θ a₀ x u t₀ t₁ σ| ≤
      (1 + C_J8 * (1 + κ⁻¹)) * ∏ s ∈ Ico t₀ t₁, T0Ref d G (Rsc G d c0 W x) θ a₀ x u s σ := by
  have h1 := hJ8_inst t₀ t₁ ht ht_tot ht_Bc u hu hlive σ hσ
  have hpart_abs : |partP G d lam (Rsc G d c0 W x) θ a₀ x u t₀ t₁ σ| =
      |∏ s ∈ Ico t₀ t₁, (-stepF G d lam (Rsc G d c0 W x) θ a₀ x u s σ)| := by
    unfold partP
    rw [Finset.abs_prod, Finset.abs_prod]
    exact Finset.prod_congr rfl fun s _ => (abs_neg _).symm
  rw [hpart_abs]
  set A := ∏ s ∈ Ico t₀ t₁, (-stepF G d lam (Rsc G d c0 W x) θ a₀ x u s σ)
  set P := ∏ s ∈ Ico t₀ t₁, T0Ref d G (Rsc G d c0 W x) θ a₀ x u s σ
  have hρ_le : ρ ^ t₀ ≤ 1 := pow_le_one₀ hρ0.le hρ1.le
  have hexp_le := mul_exp_neg_le hκ (Rsc G d c0 W x)
  have htri : |A| ≤ |A - P| + P := by
    have := abs_sub_abs_le_abs_sub A P
    rw [abs_of_nonneg hT0_nn] at this; linarith
  calc |A| ≤ |A - P| + P := htri
    _ ≤ C_J8 * (ρ ^ t₀ + (Rsc G d c0 W x : ℝ) * Real.exp (-(κ * (Rsc G d c0 W x : ℝ)))) * P + P := by
        linarith
    _ ≤ C_J8 * (1 + κ⁻¹) * P + P := by
        gcongr
    _ = (1 + C_J8 * (1 + κ⁻¹)) * P := by ring

private lemma sum_blkStart_lens {K NB : ℕ} (θ : RPar K NB) {h : ℕ} (hh : h ≤ K) :
    ∑ h' ∈ range h, (if hh' : h' < K then (θ.1 ⟨h', hh'⟩ : ℝ) else 0) = (blkStart θ h : ℝ) := by
  induction h with
  | zero => simp [blkStart_zero]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih (by omega), dif_pos (by omega), blkStart_succ θ ⟨m, by omega⟩,
      Nat.cast_add]

private lemma j7_step_bound {c0 C_J7 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hc01 : c0 ≤ 1) (hR1 : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {O : Finset V} {W : V → ℝ} {a₀ x : V}
    (hJ7_G : ∀ k < nBat R θ,
      ∀ u ∈ rtPre G a₀ x ((batAt R θ k).start + (batAt R θ k).len),
      liveAt G d c0 W O R θ a₀ x u k → ∀ σ : V → Bool, ∀ s : ℕ,
      (batAt R θ k).start ≤ s → s < (batAt R θ k).start + (batAt R θ k).len →
      (∀ w ∈ kidsF G (prd a₀ u s) (vtx x u s), |gRef d G R θ x u s w σ| ≤ C_J7 / Real.sqrt R) ∧
      |aRef d G R θ a₀ x u σ s| ≤ C_J7 / Real.sqrt R ∧
      |bRef d G R θ a₀ x u s σ| ≤ C_J7 / Real.sqrt R)
    {M : ℕ} {v : List V} (hv : v ∈ rtPre G a₀ x M) (hMtot : M ≤ totLen θ)
    {s : ℕ} (hs : s < M)
    (hex : ∃ v_b ∈ rtPre G a₀ x ((batAt R θ (batOf R θ s)).start + (batAt R θ (batOf R θ s)).len),
      v.take (s + 2) <+: v_b ∧ liveAt G d c0 W O R θ a₀ x v_b (batOf R θ s))
    (σ : V → Bool) :
    (∀ w ∈ kidsF G (prd a₀ v s) (vtx x v s), |gRef d G R θ x v s w σ| ≤ C_J7 / Real.sqrt R) ∧
      |aRef d G R θ a₀ x v σ s| ≤ C_J7 / Real.sqrt R := by
  obtain ⟨v_b, hv_b, hpre, hlive_b⟩ := hex
  have hcov := batOf_covering hc0 hc01 hR1 hθ (lt_of_lt_of_le hs hMtot)
  have hJ7_s := hJ7_G (batOf R θ s) hcov.1 v_b hv_b hlive_b σ s hcov.2.1 hcov.2.2
  obtain ⟨_, _, _, hvlen, _⟩ := rtPre_props G hv
  have htk_len : (v.take (s + 2)).length = s + 2 := by rw [List.length_take]; omega
  have htk_pre : v.take (s + 2) <+: v := List.take_prefix _ _
  have hprd : prd a₀ v s = prd a₀ v_b s :=
    (prd_eq_of_prefix htk_pre (by omega)).symm.trans (prd_eq_of_prefix hpre (by omega))
  have hvtx : vtx x v s = vtx x v_b s :=
    (vtx_eq_of_prefix htk_pre (by omega)).symm.trans (vtx_eq_of_prefix hpre (by omega))
  have ha_eq : aRef d G R θ a₀ x v σ s = aRef d G R θ a₀ x v_b σ s :=
    (aRef_eq_of_prefix G htk_pre σ s (by omega)).symm.trans
      (aRef_eq_of_prefix G hpre σ s (by omega))
  refine ⟨fun w hw => ?_, by rw [ha_eq]; exact hJ7_s.2.1⟩
  rw [hprd, hvtx] at hw
  have hg_eq : gRef d G R θ x v s w σ = gRef d G R θ x v_b s w σ :=
    (gRef_eq_of_prefix G htk_pre (by omega) w σ).symm.trans
      (gRef_eq_of_prefix G hpre (by omega) w σ)
  rw [hg_eq]
  exact hJ7_s.1 w hw

private lemma partP_rough_bound (hdeg : ∀ v, G.degree v ≤ d + 1)
    {c0 ρ κ C_J8 C_J7 : ℝ} {K : ℕ} {θ : RPar K (nbMax c0)}
    {lam : V → ℝ} {O : Finset V} {W : V → ℝ} {a₀ x : V}
    (hadj : G.Adj a₀ x) (hc0 : 0 < c0) (hc01 : c0 ≤ 1)
    (hR1 : 1 ≤ Rsc G d c0 W x) (hθ : θ ∈ parSet c0 K (Rsc G d c0 W x))
    (hκ : 0 < κ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hCJ8 : 0 ≤ C_J8)
    (hCJ7 : 0 ≤ C_J7) (hCJ7_small : C_J7 / Real.sqrt (Rsc G d c0 W x) ≤ 1 / 10)
    (hJ8_here : ∀ (t₀ t₁ : ℕ), t₀ ≤ t₁ → t₁ ≤ totLen θ →
      t₁ - t₀ ≤ Bc c0 K * Rsc G d c0 W x → ∀ u ∈ rtPre G a₀ x t₁,
      (∀ k < nBat (Rsc G d c0 W x) θ, (batAt (Rsc G d c0 W x) θ k).start < t₁ →
        chkAt G d c0 W O (Rsc G d c0 W x) θ a₀ x u k) →
      ∀ σ : V → Bool, 0 < SCProb.hcMu G lam σ →
        |∏ s ∈ Ico t₀ t₁, (-stepF G d lam (Rsc G d c0 W x) θ a₀ x u s σ) -
            ∏ s ∈ Ico t₀ t₁, T0Ref d G (Rsc G d c0 W x) θ a₀ x u s σ| ≤
          C_J8 * (ρ ^ t₀ + (Rsc G d c0 W x : ℝ) * Real.exp (-(κ * (Rsc G d c0 W x : ℝ)))) *
            ∏ s ∈ Ico t₀ t₁, T0Ref d G (Rsc G d c0 W x) θ a₀ x u s σ)
    {t₀ t₁ : ℕ} {v : List V} (ht : t₀ ≤ t₁) (ht_tot : t₁ ≤ totLen θ)
    (hv : v ∈ rtPre G a₀ x t₁)
    (hchk : ∀ k' < nBat (Rsc G d c0 W x) θ, (batAt (Rsc G d c0 W x) θ k').start < t₁ →
      chkAt G d c0 W O (Rsc G d c0 W x) θ a₀ x v k')
    (hstep : ∀ s ∈ Ico t₀ t₁, ∀ σ : V → Bool,
      (∀ w ∈ kidsF G (prd a₀ v s) (vtx x v s),
        |gRef d G (Rsc G d c0 W x) θ x v s w σ| ≤ C_J7 / Real.sqrt (Rsc G d c0 W x)) ∧
      |aRef d G (Rsc G d c0 W x) θ a₀ x v σ s| ≤ C_J7 / Real.sqrt (Rsc G d c0 W x))
    {σ : V → Bool} (hσ : 0 < SCProb.hcMu G lam σ) :
    |partP G d lam (Rsc G d c0 W x) θ a₀ x v t₀ t₁ σ| ≤
      (1 + C_J8 * (1 + κ⁻¹)) *
        Real.exp (((d : ℝ) + 1) * C_J7 * ((t₁ - t₀ : ℕ) : ℝ) / Real.sqrt (Rsc G d c0 W x)) := by
  set R := Rsc G d c0 W x with hRdef
  set A_step : ℝ := ((d : ℝ) + 1) * C_J7 with hAstepdef
  have hMJ8_pos : 0 < 1 + C_J8 * (1 + κ⁻¹) := by positivity
  have hT0_pt : ∀ s ∈ Ico t₀ t₁, 0 ≤ T0Ref d G R θ a₀ x v s σ ∧
      T0Ref d G R θ a₀ x v s σ ≤ Real.exp (A_step / Real.sqrt R) := by
    intro s hs
    have hs' := Finset.mem_Ico.1 hs
    have hst := hstep s hs σ
    have hbd := T0Ref_bounds_of_bound G d hdeg (rtPre_adj_prd_vtx G hadj hv (by omega)) σ
      (by positivity) (by linarith) (by positivity) (by linarith) hst.2 hst.1
    refine ⟨hbd.1, hbd.2.trans (Real.exp_le_exp.2 ?_)⟩
    rw [hAstepdef]; ring_nf; rfl
  have hT0_nn : 0 ≤ ∏ s ∈ Ico t₀ t₁, T0Ref d G R θ a₀ x v s σ :=
    Finset.prod_nonneg fun s hs => (hT0_pt s hs).1
  have hT0_prod : ∏ s ∈ Ico t₀ t₁, T0Ref d G R θ a₀ x v s σ ≤
      Real.exp (A_step * ((t₁ - t₀ : ℕ) : ℝ) / Real.sqrt R) := by
    calc ∏ s ∈ Ico t₀ t₁, T0Ref d G R θ a₀ x v s σ
        ≤ ∏ _s ∈ Ico t₀ t₁, Real.exp (A_step / Real.sqrt R) :=
          Finset.prod_le_prod₀ (fun s hs => (hT0_pt s hs).1) (fun s hs => (hT0_pt s hs).2)
      _ = (Real.exp (A_step / Real.sqrt R)) ^ (t₁ - t₀) := by simp
      _ = Real.exp (((t₁ - t₀ : ℕ) : ℝ) * (A_step / Real.sqrt R)) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (A_step * ((t₁ - t₀ : ℕ) : ℝ) / Real.sqrt R) := by congr 1; ring
  have hBc : t₁ - t₀ ≤ Bc c0 K * R :=
    (Nat.sub_le t₁ t₀).trans (ht_tot.trans (totLen_le_Bc hc0 hc01 hR1 hθ))
  have hJ8b := abs_partP_le_of_J8 G d hκ hρ0 hρ1 hCJ8 hJ8_here ht ht_tot hBc hv hchk hσ hT0_nn
  exact hJ8b.trans (mul_le_mul_of_nonneg_left hT0_prod hMJ8_pos.le)

private lemma partP_pass_bound (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {c0 ρ κ C_J8 : ℝ} {K : ℕ} {θ : RPar K (nbMax c0)}
    {lam : V → ℝ} {O : Finset V} {W : V → ℝ} {a₀ x : V}
    (hadj : G.Adj a₀ x) (hc0 : 0 < c0) (hc01 : c0 ≤ 1)
    (hR1 : 1 ≤ Rsc G d c0 W x) (hθ : θ ∈ parSet c0 K (Rsc G d c0 W x))
    (hκ : 0 < κ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hCJ8 : 0 ≤ C_J8)
    (hKP_small : (d : ℝ) * (2 : ℝ) ^ d * (2 * (((1 : ℝ) + Rsc G d c0 W x) ^ 2)⁻¹) ≤ 1 / 10)
    (hδ1 : 2 * (((1 : ℝ) + Rsc G d c0 W x) ^ 2)⁻¹ ≤ 1)
    (hJ8_here : ∀ (t₀ t₁ : ℕ), t₀ ≤ t₁ → t₁ ≤ totLen θ →
      t₁ - t₀ ≤ Bc c0 K * Rsc G d c0 W x → ∀ u ∈ rtPre G a₀ x t₁,
      (∀ k < nBat (Rsc G d c0 W x) θ, (batAt (Rsc G d c0 W x) θ k).start < t₁ →
        chkAt G d c0 W O (Rsc G d c0 W x) θ a₀ x u k) →
      ∀ σ : V → Bool, 0 < SCProb.hcMu G lam σ →
        |∏ s ∈ Ico t₀ t₁, (-stepF G d lam (Rsc G d c0 W x) θ a₀ x u s σ) -
            ∏ s ∈ Ico t₀ t₁, T0Ref d G (Rsc G d c0 W x) θ a₀ x u s σ| ≤
          C_J8 * (ρ ^ t₀ + (Rsc G d c0 W x : ℝ) * Real.exp (-(κ * (Rsc G d c0 W x : ℝ)))) *
            ∏ s ∈ Ico t₀ t₁, T0Ref d G (Rsc G d c0 W x) θ a₀ x u s σ)
    {N t₀ t₁ : ℕ} {v : List V} (ht : t₀ ≤ t₁) (htN : t₁ ≤ N) (hNtot : N ≤ totLen θ)
    (hv : v ∈ rtPre G a₀ x N)
    (hchk : ∀ k' < nBat (Rsc G d c0 W x) θ, (batAt (Rsc G d c0 W x) θ k').start < N →
      chkAt G d c0 W O (Rsc G d c0 W x) θ a₀ x v k')
    {σ : V → Bool} (hσ : 0 < SCProb.hcMu G lam σ)
    (ha_le : ∀ s < N, |aRef d G (Rsc G d c0 W x) θ a₀ x v σ s| ≤ 1 / 10)
    (hg_le : ∀ s < N, ∀ w ∈ kidsF G (prd a₀ v s) (vtx x v s),
      |gRef d G (Rsc G d c0 W x) θ x v s w σ| ≤ 2 * (((1 : ℝ) + Rsc G d c0 W x) ^ 2)⁻¹) :
    |partP G d lam (Rsc G d c0 W x) θ a₀ x (v.take (t₁ + 1)) t₀ t₁ σ| ≤
      (1 + C_J8 * (1 + κ⁻¹)) *
        Real.exp (((15 / 4 : ℝ) * ((d : ℝ) * (2 : ℝ) ^ d) + (d : ℝ)) * 2 * (10 * (K : ℝ) / c0)) := by
  set R := Rsc G d c0 W x with hRdef
  set δ : ℝ := 2 * (((1 : ℝ) + R) ^ 2)⁻¹ with hδdef
  set M_len : ℝ := 10 * (K : ℝ) / c0 with hMlendef
  set E_pass : ℝ := ((15 / 4 : ℝ) * ((d : ℝ) * (2 : ℝ) ^ d) + (d : ℝ)) * 2 * M_len with hEpassdef
  have hδ0 : 0 ≤ δ := by positivity
  have hMJ8_pos : 0 < 1 + C_J8 * (1 + κ⁻¹) := by positivity
  obtain ⟨_, _, _, hvlen, _⟩ := rtPre_props G hv
  have hv₁ : v.take (t₁ + 1) ∈ rtPre G a₀ x t₁ := rtPre_take G hv htN
  have htk_pre : v.take (t₁ + 1) <+: v := List.take_prefix _ _
  have htk_len : (v.take (t₁ + 1)).length = t₁ + 1 := by rw [List.length_take]; omega
  have hchk₁ : ∀ k' < nBat R θ, (batAt R θ k').start < t₁ →
      chkAt G d c0 W O R θ a₀ x (v.take (t₁ + 1)) k' := fun k' hk' hlt =>
    (chkAt_iff_of_prefix G hc0 hc01 hR1 hθ htk_pre hk' (by omega)).2 (hchk k' hk' (by omega))
  have hT0_pt : ∀ s ∈ Ico t₀ t₁, 0 ≤ T0Ref d G R θ a₀ x (v.take (t₁ + 1)) s σ ∧
      T0Ref d G R θ a₀ x (v.take (t₁ + 1)) s σ ≤
        Real.exp (|aRef d G R θ a₀ x v σ s| + (d : ℝ) * δ) := by
    intro s hs
    have hs' := Finset.mem_Ico.1 hs
    rw [T0Ref_eq_of_prefix G htk_pre (by omega)]
    exact T0Ref_bounds_of_bound G d hdeg (rtPre_adj_prd_vtx G hadj hv (by omega)) σ
      (abs_nonneg _) ((ha_le s (by omega)).trans (by norm_num)) hδ0 hδ1 le_rfl (hg_le s (by omega))
  have hT0_nn : 0 ≤ ∏ s ∈ Ico t₀ t₁, T0Ref d G R θ a₀ x (v.take (t₁ + 1)) s σ :=
    Finset.prod_nonneg fun s hs => (hT0_pt s hs).1
  have hsum_a := sum_abs_aRef_le G d hd hdeg σ hδ0 hδ1 hKP_small N
    (fun s hs => rtPre_adj_prd_vtx G hadj hv (by omega)) ha_le hg_le
  have hsum_sub : ∑ s ∈ Ico t₀ t₁, |aRef d G R θ a₀ x v σ s| ≤
      ∑ s ∈ range N, |aRef d G R θ a₀ x v σ s| :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun s hs => Finset.mem_range.2 (by
      have := (Finset.mem_Ico.1 hs).2; omega)) fun _ _ _ => abs_nonneg _
  have hN_le : (N : ℝ) ≤ M_len * (R : ℝ) :=
    (by exact_mod_cast hNtot : (N : ℝ) ≤ totLen θ).trans (totLen_le_real hc0 hc01 hR1 hθ)
  have hR_inv2 : (R : ℝ) * (((1 : ℝ) + R) ^ 2)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    have hR0' : (0 : ℝ) ≤ R := Nat.cast_nonneg R
    nlinarith [sq_nonneg (R : ℝ)]
  have hexp_le : ∑ s ∈ Ico t₀ t₁, (|aRef d G R θ a₀ x v σ s| + (d : ℝ) * δ) ≤ E_pass := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have ht10 : ((t₁ - t₀ : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show t₁ - t₀ ≤ N by omega)
    have hNδ : (N : ℝ) * δ ≤ 2 * M_len := by
      rw [hδdef]
      calc (N : ℝ) * (2 * (((1 : ℝ) + R) ^ 2)⁻¹)
          ≤ (M_len * (R : ℝ)) * (2 * (((1 : ℝ) + R) ^ 2)⁻¹) :=
            mul_le_mul_of_nonneg_right hN_le (by positivity)
        _ = 2 * M_len * ((R : ℝ) * (((1 : ℝ) + R) ^ 2)⁻¹) := by ring
        _ ≤ 2 * M_len * 1 := mul_le_mul_of_nonneg_left hR_inv2 (by positivity)
        _ = 2 * M_len := mul_one _
    have hsum_bd : ∑ s ∈ Ico t₀ t₁, |aRef d G R θ a₀ x v σ s| ≤
        (15 / 4 : ℝ) * ((d : ℝ) * (2 : ℝ) ^ d) * (2 * M_len) := by
      calc ∑ s ∈ Ico t₀ t₁, |aRef d G R θ a₀ x v σ s|
          ≤ (15 / 4 : ℝ) * (N : ℝ) * ((d : ℝ) * (2 : ℝ) ^ d * δ) := hsum_sub.trans hsum_a
        _ = (15 / 4 : ℝ) * ((d : ℝ) * (2 : ℝ) ^ d) * ((N : ℝ) * δ) := by ring
        _ ≤ (15 / 4 : ℝ) * ((d : ℝ) * (2 : ℝ) ^ d) * (2 * M_len) :=
            mul_le_mul_of_nonneg_left hNδ (by positivity)
    have h2nd : ((t₁ - t₀ : ℕ) : ℝ) * ((d : ℝ) * δ) ≤ (d : ℝ) * (2 * M_len) := by
      calc ((t₁ - t₀ : ℕ) : ℝ) * ((d : ℝ) * δ)
          ≤ (N : ℝ) * ((d : ℝ) * δ) := mul_le_mul_of_nonneg_right ht10 (by positivity)
        _ = (d : ℝ) * ((N : ℝ) * δ) := by ring
        _ ≤ (d : ℝ) * (2 * M_len) := mul_le_mul_of_nonneg_left hNδ (Nat.cast_nonneg d)
    rw [hEpassdef]; linarith
  have hT0_prod : ∏ s ∈ Ico t₀ t₁, T0Ref d G R θ a₀ x (v.take (t₁ + 1)) s σ ≤ Real.exp E_pass := by
    calc ∏ s ∈ Ico t₀ t₁, T0Ref d G R θ a₀ x (v.take (t₁ + 1)) s σ
        ≤ ∏ s ∈ Ico t₀ t₁, Real.exp (|aRef d G R θ a₀ x v σ s| + (d : ℝ) * δ) :=
          Finset.prod_le_prod₀ (fun s hs => (hT0_pt s hs).1) (fun s hs => (hT0_pt s hs).2)
      _ = Real.exp (∑ s ∈ Ico t₀ t₁, (|aRef d G R θ a₀ x v σ s| + (d : ℝ) * δ)) :=
          (Real.exp_sum _ _).symm
      _ ≤ Real.exp E_pass := Real.exp_le_exp.2 hexp_le
  have hBc : t₁ - t₀ ≤ Bc c0 K * R :=
    (Nat.sub_le t₁ t₀).trans ((htN.trans hNtot).trans (totLen_le_Bc hc0 hc01 hR1 hθ))
  have hJ8b := abs_partP_le_of_J8 G d hκ hρ0 hρ1 hCJ8 hJ8_here ht (htN.trans hNtot) hBc
    hv₁ hchk₁ hσ hT0_nn
  exact hJ8b.trans (mul_le_mul_of_nonneg_left hT0_prod hMJ8_pos.le)

private lemma blocks_rough_bound (hdeg : ∀ v, G.degree v ≤ d + 1)
    {c0 ρ κ C_J8 C_J7 : ℝ} {K : ℕ} {θ : RPar K (nbMax c0)}
    {lam : V → ℝ} {O : Finset V} {W : V → ℝ} {a₀ x : V}
    (hadj : G.Adj a₀ x) (hc0 : 0 < c0) (hc01 : c0 ≤ 1)
    (hR1 : 1 ≤ Rsc G d c0 W x) (hθ : θ ∈ parSet c0 K (Rsc G d c0 W x))
    (hκ : 0 < κ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hCJ8 : 0 ≤ C_J8)
    (hCJ7 : 0 ≤ C_J7) (hCJ7_small : C_J7 / Real.sqrt (Rsc G d c0 W x) ≤ 1 / 10)
    (hJ7_G : ∀ k < nBat (Rsc G d c0 W x) θ,
      ∀ u ∈ rtPre G a₀ x ((batAt (Rsc G d c0 W x) θ k).start + (batAt (Rsc G d c0 W x) θ k).len),
      liveAt G d c0 W O (Rsc G d c0 W x) θ a₀ x u k → ∀ σ : V → Bool, ∀ s : ℕ,
      (batAt (Rsc G d c0 W x) θ k).start ≤ s →
      s < (batAt (Rsc G d c0 W x) θ k).start + (batAt (Rsc G d c0 W x) θ k).len →
      (∀ w ∈ kidsF G (prd a₀ u s) (vtx x u s),
        |gRef d G (Rsc G d c0 W x) θ x u s w σ| ≤ C_J7 / Real.sqrt (Rsc G d c0 W x)) ∧
      |aRef d G (Rsc G d c0 W x) θ a₀ x u σ s| ≤ C_J7 / Real.sqrt (Rsc G d c0 W x) ∧
      |bRef d G (Rsc G d c0 W x) θ a₀ x u s σ| ≤ C_J7 / Real.sqrt (Rsc G d c0 W x))
    (hJ8_here : ∀ (t₀ t₁ : ℕ), t₀ ≤ t₁ → t₁ ≤ totLen θ →
      t₁ - t₀ ≤ Bc c0 K * Rsc G d c0 W x → ∀ u ∈ rtPre G a₀ x t₁,
      (∀ k < nBat (Rsc G d c0 W x) θ, (batAt (Rsc G d c0 W x) θ k).start < t₁ →
        chkAt G d c0 W O (Rsc G d c0 W x) θ a₀ x u k) →
      ∀ σ : V → Bool, 0 < SCProb.hcMu G lam σ →
        |∏ s ∈ Ico t₀ t₁, (-stepF G d lam (Rsc G d c0 W x) θ a₀ x u s σ) -
            ∏ s ∈ Ico t₀ t₁, T0Ref d G (Rsc G d c0 W x) θ a₀ x u s σ| ≤
          C_J8 * (ρ ^ t₀ + (Rsc G d c0 W x : ℝ) * Real.exp (-(κ * (Rsc G d c0 W x : ℝ)))) *
            ∏ s ∈ Ico t₀ t₁, T0Ref d G (Rsc G d c0 W x) θ a₀ x u s σ)
    {N t_end h : ℕ} {v : List V} (hh : h ≤ K) (hst_le : blkStart θ h ≤ t_end)
    (htN : t_end ≤ N) (hNtot : N ≤ totLen θ) (hv : v ∈ rtPre G a₀ x N)
    (hchk : ∀ k' < nBat (Rsc G d c0 W x) θ, (batAt (Rsc G d c0 W x) θ k').start < N →
      chkAt G d c0 W O (Rsc G d c0 W x) θ a₀ x v k')
    (hex_b : ∀ s < N,
      ∃ v_b ∈ rtPre G a₀ x
        ((batAt (Rsc G d c0 W x) θ (batOf (Rsc G d c0 W x) θ s)).start +
          (batAt (Rsc G d c0 W x) θ (batOf (Rsc G d c0 W x) θ s)).len),
        v.take (s + 2) <+: v_b ∧ liveAt G d c0 W O (Rsc G d c0 W x) θ a₀ x v_b (batOf (Rsc G d c0 W x) θ s))
    {σ : V → Bool} (hσ : 0 < SCProb.hcMu G lam σ) :
    |Jm G d lam (Rsc G d c0 W x) θ a₀ x (v.take (t_end + 1)) h σ *
        partP G d lam (Rsc G d c0 W x) θ a₀ x (v.take (t_end + 1)) (blkStart θ h) t_end σ| ≤
      ((1 + C_J8 * (1 + κ⁻¹)) + 1) ^ (K + 1) *
        Real.exp (((d : ℝ) + 1) * C_J7 * (t_end : ℝ) / Real.sqrt (Rsc G d c0 W x)) := by
  set R := Rsc G d c0 W x with hRdef
  set M_J8 : ℝ := 1 + C_J8 * (1 + κ⁻¹) with hMJ8def
  set A_step : ℝ := ((d : ℝ) + 1) * C_J7 with hAstepdef
  have hMJ8_ge1 : 1 ≤ M_J8 := by
    have : 0 ≤ C_J8 * (1 + κ⁻¹) := by positivity
    linarith
  have hMJ8_pos : 0 < M_J8 := by linarith
  obtain ⟨_, _, _, hvlen, _⟩ := rtPre_props G hv
  have hv_end : v.take (t_end + 1) ∈ rtPre G a₀ x t_end := rtPre_take G hv htN
  have hpre_end : v.take (t_end + 1) <+: v := List.take_prefix _ _
  have hlen_end : (v.take (t_end + 1)).length = t_end + 1 := by rw [List.length_take]; omega
  have hblk_bd : ∀ h' (hh' : h' ∈ range h),
      |blkW G d lam R θ a₀ x (v.take (t_end + 1)) h' σ - 1| ≤
        (M_J8 + 1) * Real.exp (A_step * (θ.1 ⟨h', lt_of_lt_of_le (Finset.mem_range.1 hh') hh⟩ : ℝ) / Real.sqrt R) := by
    intro h' hh'
    have hh'_lt : h' < h := Finset.mem_range.1 hh'
    have hh'_K : h' < K := lt_of_lt_of_le hh'_lt hh
    set b0 := blkStart θ h'
    set b1 := blkStart θ (h' + 1)
    have hb_succ : b1 = b0 + θ.1 ⟨h', hh'_K⟩ := blkStart_succ θ ⟨h', hh'_K⟩
    have hb1_le : b1 ≤ t_end := (blkStart_mono θ (by omega)).trans hst_le
    have hv_b1 : v.take (b1 + 1) ∈ rtPre G a₀ x b1 := rtPre_take G hv (hb1_le.trans htN)
    have hpre_b1_end : v.take (b1 + 1) <+: v.take (t_end + 1) :=
      List.take_isPrefix_take.2 (Or.inl (by omega))
    have hpre_b1 : v.take (b1 + 1) <+: v := List.take_prefix _ _
    have hlen_b1 : (v.take (b1 + 1)).length = b1 + 1 := by rw [List.length_take]; omega
    have hblk_eq : blkW G d lam R θ a₀ x (v.take (t_end + 1)) h' σ =
        partP G d lam R θ a₀ x (v.take (b1 + 1)) b0 b1 σ :=
      (partP_eq_of_prefix G hc0 hc01 hR1 hθ lam hpre_b1_end (hb1_le.trans (htN.trans hNtot))
        (by omega) σ).symm
    have hchk_b1 : ∀ k' < nBat R θ, (batAt R θ k').start < b1 →
        chkAt G d c0 W O R θ a₀ x (v.take (b1 + 1)) k' := fun k' hk' hlt =>
      (chkAt_iff_of_prefix G hc0 hc01 hR1 hθ hpre_b1 hk' (by omega)).2 (hchk k' hk' (by omega))
    have hstep_b1 : ∀ s ∈ Ico b0 b1, ∀ σ' : V → Bool,
        (∀ w ∈ kidsF G (prd a₀ (v.take (b1 + 1)) s) (vtx x (v.take (b1 + 1)) s),
          |gRef d G R θ x (v.take (b1 + 1)) s w σ'| ≤ C_J7 / Real.sqrt R) ∧
        |aRef d G R θ a₀ x (v.take (b1 + 1)) σ' s| ≤ C_J7 / Real.sqrt R := by
      intro s hs σ'
      have hs' := Finset.mem_Ico.1 hs
      have h1 := j7_step_bound G d hc0 hc01 hR1 hθ hJ7_G hv hNtot (by omega) (hex_b s (by omega)) σ'
      rw [prd_eq_of_prefix hpre_b1 (by omega), vtx_eq_of_prefix hpre_b1 (by omega),
        aRef_eq_of_prefix G hpre_b1 σ' s (by omega)]
      refine ⟨fun w hw => ?_, h1.2⟩
      rw [gRef_eq_of_prefix G hpre_b1 (by omega) w σ']
      exact h1.1 w hw
    have hp_bd := partP_rough_bound G d hdeg hadj hc0 hc01 hR1 hθ hκ hρ0 hρ1 hCJ8 hCJ7 hCJ7_small
      hJ8_here (by omega) (hb1_le.trans (htN.trans hNtot)) hv_b1 hchk_b1 hstep_b1 hσ
    rw [show b1 - b0 = θ.1 ⟨h', hh'_K⟩ by omega, ← hRdef, ← hMJ8def, ← hAstepdef] at hp_bd
    rw [hblk_eq]
    have hexp1 : 1 ≤ Real.exp (A_step * (θ.1 ⟨h', hh'_K⟩ : ℝ) / Real.sqrt R) :=
      Real.one_le_exp (by positivity)
    have htri : |partP G d lam R θ a₀ x (v.take (b1 + 1)) b0 b1 σ - 1| ≤
        |partP G d lam R θ a₀ x (v.take (b1 + 1)) b0 b1 σ| + 1 := by
      simpa using abs_sub (partP G d lam R θ a₀ x (v.take (b1 + 1)) b0 b1 σ) 1
    linarith
  have hchk_end : ∀ k' < nBat R θ, (batAt R θ k').start < t_end →
      chkAt G d c0 W O R θ a₀ x (v.take (t_end + 1)) k' := fun k' hk' hlt =>
    (chkAt_iff_of_prefix G hc0 hc01 hR1 hθ hpre_end hk' (by omega)).2 (hchk k' hk' (by omega))
  have hstep_end : ∀ s ∈ Ico (blkStart θ h) t_end, ∀ σ' : V → Bool,
      (∀ w ∈ kidsF G (prd a₀ (v.take (t_end + 1)) s) (vtx x (v.take (t_end + 1)) s),
        |gRef d G R θ x (v.take (t_end + 1)) s w σ'| ≤ C_J7 / Real.sqrt R) ∧
      |aRef d G R θ a₀ x (v.take (t_end + 1)) σ' s| ≤ C_J7 / Real.sqrt R := by
    intro s hs σ'
    have hs' := Finset.mem_Ico.1 hs
    have h1 := j7_step_bound G d hc0 hc01 hR1 hθ hJ7_G hv hNtot (by omega) (hex_b s (by omega)) σ'
    rw [prd_eq_of_prefix hpre_end (by omega), vtx_eq_of_prefix hpre_end (by omega),
      aRef_eq_of_prefix G hpre_end σ' s (by omega)]
    refine ⟨fun w hw => ?_, h1.2⟩
    rw [gRef_eq_of_prefix G hpre_end (by omega) w σ']
    exact h1.1 w hw
  have hpart_bd := partP_rough_bound G d hdeg hadj hc0 hc01 hR1 hθ hκ hρ0 hρ1 hCJ8 hCJ7 hCJ7_small
    hJ8_here hst_le (htN.trans hNtot) hv_end hchk_end hstep_end hσ
  have hJm_bd : |Jm G d lam R θ a₀ x (v.take (t_end + 1)) h σ| ≤
      (M_J8 + 1) ^ h * Real.exp (A_step * (blkStart θ h : ℝ) / Real.sqrt R) := by
    unfold Jm
    rw [Finset.abs_prod]
    calc ∏ h' ∈ range h, |blkW G d lam R θ a₀ x (v.take (t_end + 1)) h' σ - 1|
        ≤ ∏ h' ∈ range h, ((M_J8 + 1) * Real.exp (A_step *
            (if hh' : h' < K then (θ.1 ⟨h', hh'⟩ : ℝ) else 0) / Real.sqrt R)) := by
          refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun h' hh' => ?_
          have hh'_K : h' < K := lt_of_lt_of_le (Finset.mem_range.1 hh') hh
          rw [dif_pos hh'_K]
          exact hblk_bd h' hh'
      _ = (M_J8 + 1) ^ h * Real.exp (∑ h' ∈ range h,
            A_step * (if hh' : h' < K then (θ.1 ⟨h', hh'⟩ : ℝ) else 0) / Real.sqrt R) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, Real.exp_sum]
      _ = (M_J8 + 1) ^ h * Real.exp (A_step * (blkStart θ h : ℝ) / Real.sqrt R) := by
          rw [← Finset.sum_div, ← Finset.mul_sum, sum_blkStart_lens θ hh]
  rw [abs_mul]
  have hpow_le : (M_J8 + 1) ^ h * M_J8 ≤ (M_J8 + 1) ^ (K + 1) := by
    rw [pow_succ]
    have h1 : (M_J8 + 1) ^ h ≤ (M_J8 + 1) ^ K := pow_le_pow_right₀ (by linarith) hh
    exact mul_le_mul h1 (by linarith) hMJ8_pos.le (by positivity)
  have hsum_exp : A_step * (blkStart θ h : ℝ) / Real.sqrt R +
      A_step * ((t_end - blkStart θ h : ℕ) : ℝ) / Real.sqrt R =
      A_step * (t_end : ℝ) / Real.sqrt R := by
    have hcast : (blkStart θ h : ℝ) + ((t_end - blkStart θ h : ℕ) : ℝ) = (t_end : ℝ) := by
      exact_mod_cast Nat.add_sub_cancel' hst_le
    calc A_step * (blkStart θ h : ℝ) / Real.sqrt R +
          A_step * ((t_end - blkStart θ h : ℕ) : ℝ) / Real.sqrt R
        = A_step * ((blkStart θ h : ℝ) + ((t_end - blkStart θ h : ℕ) : ℝ)) / Real.sqrt R := by ring
      _ = A_step * (t_end : ℝ) / Real.sqrt R := by rw [hcast]
  calc |Jm G d lam R θ a₀ x (v.take (t_end + 1)) h σ| *
        |partP G d lam R θ a₀ x (v.take (t_end + 1)) (blkStart θ h) t_end σ|
      ≤ ((M_J8 + 1) ^ h * Real.exp (A_step * (blkStart θ h : ℝ) / Real.sqrt R)) *
        (M_J8 * Real.exp (A_step * ((t_end - blkStart θ h : ℕ) : ℝ) / Real.sqrt R)) :=
        mul_le_mul hJm_bd hpart_bd (abs_nonneg _) (by positivity)
    _ = ((M_J8 + 1) ^ h * M_J8) *
        Real.exp (A_step * (blkStart θ h : ℝ) / Real.sqrt R +
          A_step * ((t_end - blkStart θ h : ℕ) : ℝ) / Real.sqrt R) := by
        rw [Real.exp_add]; ring
    _ ≤ (M_J8 + 1) ^ (K + 1) * Real.exp (A_step * (t_end : ℝ) / Real.sqrt R) := by
        rw [hsum_exp]
        exact mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le

private lemma blocks_pass_bound (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {c0 ρ κ C_J8 : ℝ} {K : ℕ} {θ : RPar K (nbMax c0)}
    {lam : V → ℝ} {O : Finset V} {W : V → ℝ} {a₀ x : V}
    (hadj : G.Adj a₀ x) (hc0 : 0 < c0) (hc01 : c0 ≤ 1)
    (hR1 : 1 ≤ Rsc G d c0 W x) (hθ : θ ∈ parSet c0 K (Rsc G d c0 W x))
    (hκ : 0 < κ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hCJ8 : 0 ≤ C_J8)
    (hKP_small : (d : ℝ) * (2 : ℝ) ^ d * (2 * (((1 : ℝ) + Rsc G d c0 W x) ^ 2)⁻¹) ≤ 1 / 10)
    (hδ1 : 2 * (((1 : ℝ) + Rsc G d c0 W x) ^ 2)⁻¹ ≤ 1)
    (hJ8_here : ∀ (t₀ t₁ : ℕ), t₀ ≤ t₁ → t₁ ≤ totLen θ →
      t₁ - t₀ ≤ Bc c0 K * Rsc G d c0 W x → ∀ u ∈ rtPre G a₀ x t₁,
      (∀ k < nBat (Rsc G d c0 W x) θ, (batAt (Rsc G d c0 W x) θ k).start < t₁ →
        chkAt G d c0 W O (Rsc G d c0 W x) θ a₀ x u k) →
      ∀ σ : V → Bool, 0 < SCProb.hcMu G lam σ →
        |∏ s ∈ Ico t₀ t₁, (-stepF G d lam (Rsc G d c0 W x) θ a₀ x u s σ) -
            ∏ s ∈ Ico t₀ t₁, T0Ref d G (Rsc G d c0 W x) θ a₀ x u s σ| ≤
          C_J8 * (ρ ^ t₀ + (Rsc G d c0 W x : ℝ) * Real.exp (-(κ * (Rsc G d c0 W x : ℝ)))) *
            ∏ s ∈ Ico t₀ t₁, T0Ref d G (Rsc G d c0 W x) θ a₀ x u s σ)
    {N t_end h : ℕ} {v : List V} (hh : h ≤ K) (hst_le : blkStart θ h ≤ t_end)
    (htN : t_end ≤ N) (hNtot : N ≤ totLen θ) (hv : v ∈ rtPre G a₀ x N)
    (hchk : ∀ k' < nBat (Rsc G d c0 W x) θ, (batAt (Rsc G d c0 W x) θ k').start < N →
      chkAt G d c0 W O (Rsc G d c0 W x) θ a₀ x v k')
    {σ : V → Bool} (hσ : 0 < SCProb.hcMu G lam σ)
    (ha_le : ∀ s < N, |aRef d G (Rsc G d c0 W x) θ a₀ x v σ s| ≤ 1 / 10)
    (hg_le : ∀ s < N, ∀ w ∈ kidsF G (prd a₀ v s) (vtx x v s),
      |gRef d G (Rsc G d c0 W x) θ x v s w σ| ≤ 2 * (((1 : ℝ) + Rsc G d c0 W x) ^ 2)⁻¹) :
    |Jm G d lam (Rsc G d c0 W x) θ a₀ x (v.take (t_end + 1)) h σ *
        partP G d lam (Rsc G d c0 W x) θ a₀ x (v.take (t_end + 1)) (blkStart θ h) t_end σ| ≤
      ((1 + C_J8 * (1 + κ⁻¹)) *
        Real.exp (((15 / 4 : ℝ) * ((d : ℝ) * (2 : ℝ) ^ d) + (d : ℝ)) * 2 * (10 * (K : ℝ) / c0)) + 1) ^ (K + 1) := by
  set R := Rsc G d c0 W x with hRdef
  set M_J8 : ℝ := 1 + C_J8 * (1 + κ⁻¹) with hMJ8def
  set C_T0 : ℝ := Real.exp (((15 / 4 : ℝ) * ((d : ℝ) * (2 : ℝ) ^ d) + (d : ℝ)) * 2 * (10 * (K : ℝ) / c0)) with hCT0def
  have hMJ8_pos : 0 < M_J8 := by positivity
  have hCT0_pos : 0 < C_T0 := Real.exp_pos _
  obtain ⟨_, _, _, hvlen, _⟩ := rtPre_props G hv
  have hblk_bd : ∀ h' ∈ range h,
      |blkW G d lam R θ a₀ x (v.take (t_end + 1)) h' σ - 1| ≤ M_J8 * C_T0 + 1 := by
    intro h' hh'
    have hh'_lt : h' < h := Finset.mem_range.1 hh'
    set b0 := blkStart θ h'
    set b1 := blkStart θ (h' + 1)
    have hb1_le : b1 ≤ t_end := (blkStart_mono θ (by omega)).trans hst_le
    have hpre_b1_end : v.take (b1 + 1) <+: v.take (t_end + 1) :=
      List.take_isPrefix_take.2 (Or.inl (by omega))
    have hlen_b1 : (v.take (b1 + 1)).length = b1 + 1 := by rw [List.length_take]; omega
    have hblk_eq : blkW G d lam R θ a₀ x (v.take (t_end + 1)) h' σ =
        partP G d lam R θ a₀ x (v.take (b1 + 1)) b0 b1 σ :=
      (partP_eq_of_prefix G hc0 hc01 hR1 hθ lam hpre_b1_end (hb1_le.trans (htN.trans hNtot))
        (by omega) σ).symm
    have hp_bd := partP_pass_bound G d hd hdeg hadj hc0 hc01 hR1 hθ hκ hρ0 hρ1 hCJ8 hKP_small hδ1
      hJ8_here (blkStart_mono θ (Nat.le_succ h')) (hb1_le.trans htN) hNtot hv hchk hσ ha_le hg_le
    rw [hblk_eq]
    have htri : |partP G d lam R θ a₀ x (v.take (b1 + 1)) b0 b1 σ - 1| ≤
        |partP G d lam R θ a₀ x (v.take (b1 + 1)) b0 b1 σ| + 1 := by
      simpa using abs_sub (partP G d lam R θ a₀ x (v.take (b1 + 1)) b0 b1 σ) 1
    linarith
  have hJm_bd : |Jm G d lam R θ a₀ x (v.take (t_end + 1)) h σ| ≤ (M_J8 * C_T0 + 1) ^ h := by
    unfold Jm
    rw [Finset.abs_prod]
    calc ∏ h' ∈ range h, |blkW G d lam R θ a₀ x (v.take (t_end + 1)) h' σ - 1|
        ≤ ∏ _h' ∈ range h, (M_J8 * C_T0 + 1) :=
          Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) hblk_bd
      _ = (M_J8 * C_T0 + 1) ^ h := by simp
  have hpart_bd := partP_pass_bound G d hd hdeg hadj hc0 hc01 hR1 hθ hκ hρ0 hρ1 hCJ8 hKP_small hδ1
    hJ8_here hst_le htN hNtot hv hchk hσ ha_le hg_le
  rw [abs_mul]
  have hbase : 1 ≤ M_J8 * C_T0 + 1 := by
    have : 0 ≤ M_J8 * C_T0 := mul_nonneg hMJ8_pos.le hCT0_pos.le
    linarith
  calc |Jm G d lam R θ a₀ x (v.take (t_end + 1)) h σ| *
        |partP G d lam R θ a₀ x (v.take (t_end + 1)) (blkStart θ h) t_end σ|
      ≤ (M_J8 * C_T0 + 1) ^ h * (M_J8 * C_T0) :=
        mul_le_mul hJm_bd hpart_bd (abs_nonneg _) (by positivity)
    _ ≤ (M_J8 * C_T0 + 1) ^ K * (M_J8 * C_T0 + 1) :=
        mul_le_mul (pow_le_pow_right₀ hbase hh) (by linarith) (by positivity) (by positivity)
    _ = (M_J8 * C_T0 + 1) ^ (K + 1) := (pow_succ _ _).symm

private lemma fail_of_tval_eq {μ : (V → Bool) → ℝ} {t₀ : Tst V d} {σ : V → Bool} {g : ℝ}
    {R : ℕ} (hd : 2 ≤ d) (hsc : t₀.sc = R) (htval : tval μ t₀ σ = (1 - (d : ℝ)⁻¹) * g)
    (hgt : 2 * (((1 : ℝ) + R) ^ 2)⁻¹ < |g|) :
    (((1 : ℝ) + t₀.sc) ^ 2)⁻¹ < |tval μ t₀ σ| := by
  rw [htval, abs_mul, hsc]
  have hqge : (1 / 2 : ℝ) ≤ 1 - (d : ℝ)⁻¹ := by
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have : (d : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by positivity) hd2
    linarith
  rw [abs_of_nonneg (by linarith)]
  have h1 : (1 / 2 : ℝ) * (2 * (((1 : ℝ) + R) ^ 2)⁻¹) < (1 / 2 : ℝ) * |g| := by linarith
  have h2 : (1 / 2 : ℝ) * |g| ≤ (1 - (d : ℝ)⁻¹) * |g| :=
    mul_le_mul_of_nonneg_right hqge (abs_nonneg _)
  linarith

private lemma blocks_both_bounds (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (hP6 : SCCutsPre.P6Stmt d) (hP7 : SCCutsPre.P7Stmt d)
    {lamLo Cb c0 ρ κ C_J8 C_J7 ζ ε C_r C_f C : ℝ} {K : ℕ}
    (hlo : 0 < lamLo) (hc0 : 0 < c0) (hc01 : c0 ≤ 1)
    {lam : V → ℝ} {O : Finset V} {W : V → ℝ} {a₀ x : V}
    (hRow : RowOK G d lamLo Cb lam O W a₀ x)
    (hR2 : 2 ≤ Rsc G d c0 W x) {θ : RPar K (nbMax c0)}
    (hθ : θ ∈ parSet c0 K (Rsc G d c0 W x))
    (hκ : 0 < κ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hCJ8 : 0 ≤ C_J8)
    (hCJ7 : 0 ≤ C_J7) (hCJ7_small : C_J7 / Real.sqrt (Rsc G d c0 W x) ≤ 1 / 10)
    (hKP_small : (d : ℝ) * (2 : ℝ) ^ d * (2 * (((1 : ℝ) + Rsc G d c0 W x) ^ 2)⁻¹) ≤ 1 / 10)
    (hδ1 : 2 * (((1 : ℝ) + Rsc G d c0 W x) ^ 2)⁻¹ ≤ 1)
    (hCr : ∀ R L : ℕ, 1 ≤ R → (L : ℝ) ≤ max 1 (10 * (K : ℝ) / c0) * (R : ℝ) →
      Real.exp (((d : ℝ) + 1) * C_J7 * (L : ℝ) / Real.sqrt R) ≤ C_r * (d : ℝ) ^ (ζ * (L : ℝ)))
    (hCf : ∀ R : ℕ,
      Real.exp ((((d : ℝ) + 1) * C_J7 * (10 * (K : ℝ) / c0)) * Real.sqrt R) ≤
        C_f * (d : ℝ) ^ (ε * (R : ℝ)))
    (hC0 : 0 ≤ C)
    (hC_rough : ((1 + C_J8 * (1 + κ⁻¹)) + 1) ^ (K + 1) * C_r ≤ C)
    (hC_fail : ((1 + C_J8 * (1 + κ⁻¹)) + 1) ^ (K + 1) * C_f ≤ C)
    (hC_pass : ((1 + C_J8 * (1 + κ⁻¹)) *
      Real.exp (((15 / 4 : ℝ) * ((d : ℝ) * (2 : ℝ) ^ d) + (d : ℝ)) * 2 * (10 * (K : ℝ) / c0)) + 1) ^ (K + 1) ≤ C)
    (hJ7_G : ∀ k < nBat (Rsc G d c0 W x) θ,
      ∀ u ∈ rtPre G a₀ x ((batAt (Rsc G d c0 W x) θ k).start + (batAt (Rsc G d c0 W x) θ k).len),
      liveAt G d c0 W O (Rsc G d c0 W x) θ a₀ x u k → ∀ σ : V → Bool, ∀ s : ℕ,
      (batAt (Rsc G d c0 W x) θ k).start ≤ s →
      s < (batAt (Rsc G d c0 W x) θ k).start + (batAt (Rsc G d c0 W x) θ k).len →
      (∀ w ∈ kidsF G (prd a₀ u s) (vtx x u s),
        |gRef d G (Rsc G d c0 W x) θ x u s w σ| ≤ C_J7 / Real.sqrt (Rsc G d c0 W x)) ∧
      |aRef d G (Rsc G d c0 W x) θ a₀ x u σ s| ≤ C_J7 / Real.sqrt (Rsc G d c0 W x) ∧
      |bRef d G (Rsc G d c0 W x) θ a₀ x u s σ| ≤ C_J7 / Real.sqrt (Rsc G d c0 W x))
    (hJ8_here : ∀ (t₀ t₁ : ℕ), t₀ ≤ t₁ → t₁ ≤ totLen θ →
      t₁ - t₀ ≤ Bc c0 K * Rsc G d c0 W x → ∀ u ∈ rtPre G a₀ x t₁,
      (∀ k < nBat (Rsc G d c0 W x) θ, (batAt (Rsc G d c0 W x) θ k).start < t₁ →
        chkAt G d c0 W O (Rsc G d c0 W x) θ a₀ x u k) →
      ∀ σ : V → Bool, 0 < SCProb.hcMu G lam σ →
        |∏ s ∈ Ico t₀ t₁, (-stepF G d lam (Rsc G d c0 W x) θ a₀ x u s σ) -
            ∏ s ∈ Ico t₀ t₁, T0Ref d G (Rsc G d c0 W x) θ a₀ x u s σ| ≤
          C_J8 * (ρ ^ t₀ + (Rsc G d c0 W x : ℝ) * Real.exp (-(κ * (Rsc G d c0 W x : ℝ)))) *
            ∏ s ∈ Ico t₀ t₁, T0Ref d G (Rsc G d c0 W x) θ a₀ x u s σ)
    {N t_end h : ℕ} {v : List V} (hh : h ≤ K) (hst_le : blkStart θ h ≤ t_end)
    (htN : t_end ≤ N) (hNtot : N ≤ totLen θ) (hv : v ∈ rtPre G a₀ x N)
    (hchk : ∀ k' < nBat (Rsc G d c0 W x) θ, (batAt (Rsc G d c0 W x) θ k').start < N →
      chkAt G d c0 W O (Rsc G d c0 W x) θ a₀ x v k')
    (hex_b : ∀ s < N,
      ∃ v_b ∈ rtPre G a₀ x
        ((batAt (Rsc G d c0 W x) θ (batOf (Rsc G d c0 W x) θ s)).start +
          (batAt (Rsc G d c0 W x) θ (batOf (Rsc G d c0 W x) θ s)).len),
        v.take (s + 2) <+: v_b ∧ liveAt G d c0 W O (Rsc G d c0 W x) θ a₀ x v_b (batOf (Rsc G d c0 W x) θ s))
    {σ : V → Bool} (hσ : 0 < SCProb.hcMu G lam σ) :
    |Jm G d lam (Rsc G d c0 W x) θ a₀ x (v.take (t_end + 1)) h σ *
        partP G d lam (Rsc G d c0 W x) θ a₀ x (v.take (t_end + 1)) (blkStart θ h) t_end σ| ≤
      C * (d : ℝ) ^ (ζ * (t_end : ℝ)) ∧
    |Jm G d lam (Rsc G d c0 W x) θ a₀ x (v.take (t_end + 1)) h σ *
        partP G d lam (Rsc G d c0 W x) θ a₀ x (v.take (t_end + 1)) (blkStart θ h) t_end σ| ≤
      C * bfac ε (SCProb.hcMu G lam) (prefixTstList G d (Rsc G d c0 W x) θ a₀ x v N) σ := by
  set R := Rsc G d c0 W x with hRdef
  have hR1 : 1 ≤ R := by omega
  have hRpos : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have hsRpos : 0 < Real.sqrt R := Real.sqrt_pos.2 hRpos
  set A_step : ℝ := ((d : ℝ) + 1) * C_J7 with hAstepdef
  set M_len : ℝ := 10 * (K : ℝ) / c0 with hMlendef
  set C_blk_rough : ℝ := ((1 + C_J8 * (1 + κ⁻¹)) + 1) ^ (K + 1) with hCbrdef
  set δ : ℝ := 2 * (((1 : ℝ) + R) ^ 2)⁻¹ with hδdef
  have hrough_exp := blocks_rough_bound G d hdeg hRow.dart hc0 hc01 hR1 hθ hκ hρ0 hρ1 hCJ8 hCJ7
    hCJ7_small hJ7_G hJ8_here hh hst_le htN hNtot hv hchk hex_b hσ
  have ht_le_M : (t_end : ℝ) ≤ max 1 M_len * (R : ℝ) := by
    have h1 : (t_end : ℝ) ≤ (totLen θ : ℝ) := by exact_mod_cast (htN.trans hNtot)
    have h2 := totLen_le_real hc0 hc01 hR1 hθ
    have h3 : M_len * (R : ℝ) ≤ max 1 M_len * (R : ℝ) :=
      mul_le_mul_of_nonneg_right (le_max_right 1 M_len) (Nat.cast_nonneg R)
    exact (h1.trans h2).trans h3
  have hrough : |Jm G d lam R θ a₀ x (v.take (t_end + 1)) h σ *
      partP G d lam R θ a₀ x (v.take (t_end + 1)) (blkStart θ h) t_end σ| ≤
      C * (d : ℝ) ^ (ζ * (t_end : ℝ)) := by
    calc _ ≤ C_blk_rough * Real.exp (A_step * (t_end : ℝ) / Real.sqrt R) := hrough_exp
      _ ≤ C_blk_rough * (C_r * (d : ℝ) ^ (ζ * (t_end : ℝ))) :=
          mul_le_mul_of_nonneg_left (hCr R t_end hR1 ht_le_M) (by positivity)
      _ = (C_blk_rough * C_r) * (d : ℝ) ^ (ζ * (t_end : ℝ)) := by ring
      _ ≤ C * (d : ℝ) ^ (ζ * (t_end : ℝ)) :=
          mul_le_mul_of_nonneg_right hC_rough (Real.rpow_nonneg (Nat.cast_nonneg d) _)
  refine ⟨hrough, ?_⟩
  set tl := prefixTstList G d R θ a₀ x v N with htldef
  have htl := (prefixTstList_props G d hd hdeg hP6 hP7 hlo hRow hc0 hc01 hR2 hθ hNtot hv hchk).2.2 σ hσ
  by_cases hall : ∀ s < N, ∀ w ∈ kidsF G (prd a₀ v s) (vtx x v s),
      |gRef d G R θ x v s w σ| ≤ δ
  · have ha_le : ∀ s < N, |aRef d G R θ a₀ x v σ s| ≤ 1 / 10 := fun s hs =>
      (j7_step_bound G d hc0 hc01 hR1 hθ hJ7_G hv hNtot hs (hex_b s hs) σ).2.trans hCJ7_small
    have hpass := blocks_pass_bound G d hd hdeg hRow.dart hc0 hc01 hR1 hθ hκ hρ0 hρ1 hCJ8
      hKP_small hδ1 hJ8_here hh hst_le htN hNtot hv hchk hσ ha_le hall
    have hbf1 := bfac_ge_one (d := d) ε (SCProb.hcMu G lam) tl σ
    calc _ ≤ ((1 + C_J8 * (1 + κ⁻¹)) *
          Real.exp (((15 / 4 : ℝ) * ((d : ℝ) * (2 : ℝ) ^ d) + (d : ℝ)) * 2 * M_len) + 1) ^ (K + 1) := hpass
      _ ≤ C := hC_pass
      _ = C * 1 := (mul_one C).symm
      _ ≤ C * bfac ε (SCProb.hcMu G lam) tl σ := mul_le_mul_of_nonneg_left hbf1 hC0
  · push Not at hall
    obtain ⟨s₀, hs₀, w₀, hw₀, hg_gt⟩ := hall
    obtain ⟨t₀, ht_mem, ht_sc, htval_eq⟩ := htl s₀ hs₀ w₀ hw₀
    rw [hδdef, hRdef] at hg_gt
    have hfail := fail_of_tval_eq d hd ht_sc htval_eq hg_gt
    have hbf_ge := rpow_le_bfac_of_fail ε (SCProb.hcMu G lam) _ σ ht_mem hfail
    rw [ht_sc, ← hRdef, ← htldef] at hbf_ge
    have hexp_sqrt : A_step * (t_end : ℝ) / Real.sqrt R ≤ (A_step * M_len) * Real.sqrt R := by
      have h1 : (t_end : ℝ) ≤ M_len * (R : ℝ) :=
        (by exact_mod_cast (htN.trans hNtot) : (t_end : ℝ) ≤ totLen θ).trans
          (totLen_le_real hc0 hc01 hR1 hθ)
      have hAstep0 : 0 ≤ A_step := by positivity
      calc A_step * (t_end : ℝ) / Real.sqrt R
          ≤ A_step * (M_len * (R : ℝ)) / Real.sqrt R := by gcongr
        _ = (A_step * M_len) * Real.sqrt R := by
            rw [div_eq_iff hsRpos.ne', mul_assoc (A_step * M_len), Real.mul_self_sqrt hRpos.le]
            ring
    calc _ ≤ C_blk_rough * Real.exp (A_step * (t_end : ℝ) / Real.sqrt R) := hrough_exp
      _ ≤ C_blk_rough * Real.exp ((A_step * M_len) * Real.sqrt R) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp_sqrt) (by positivity)
      _ ≤ C_blk_rough * (C_f * (d : ℝ) ^ (ε * (R : ℝ))) :=
          mul_le_mul_of_nonneg_left (hCf R) (by positivity)
      _ = (C_blk_rough * C_f) * (d : ℝ) ^ (ε * (R : ℝ)) := by ring
      _ ≤ C * bfac ε (SCProb.hcMu G lam) tl σ :=
          mul_le_mul hC_fail hbf_ge (Real.rpow_nonneg (Nat.cast_nonneg d) _) hC0

end PrefixBounds

end CoefPrefixAux

/-! ## Section 6: Main theorem `N.coef_prefix_proof` -/

open CoefPrefixAux

/-- **[COEF-PREFIX]** (`N.coef_prefix`, `overlap.md:107–109`). -/
theorem N.coef_prefix_proof {d : ℕ} (hd : 2 ≤ d) (hP4 : SCCutsPre.P4Stmt d)
    (hP6 : SCCutsPre.P6Stmt d) (hP7 : SCCutsPre.P7Stmt d) (hJ7 : SCBatches.J7Stmt d)
    (hJ8 : SCBatches.J8Stmt d) : CoefPrefixStmt d := by
  intro lamLo Cb hlo hCb
  obtain ⟨c0s_J8, hc0s_J8, HJ8⟩ := hJ8 lamLo Cb hlo hCb
  refine ⟨min c0s_J8 1, lt_min hc0s_J8 one_pos, fun c0 hc0 hc0le K => ?_⟩
  have hc0_J8 : c0 ≤ c0s_J8 := hc0le.trans (min_le_left _ _)
  have hc01 : c0 ≤ 1 := hc0le.trans (min_le_right _ _)
  obtain ⟨ρ, κ, hρ0, hρ1, hκ, HJ8K⟩ := HJ8 c0 hc0 hc0_J8
  obtain ⟨C_J8, hCJ8, HJ8_main⟩ := HJ8K K
  obtain ⟨C_J7, hCJ7, HJ7_main⟩ := hJ7 c0 K hc0
  set R0s : ℕ := max 2 (max (⌈(10 * C_J7) ^ 2⌉₊ + 1) (⌈Real.sqrt (20 * (d : ℝ) * (2 : ℝ) ^ d)⌉₊ + 1)) with hR0sdef
  refine ⟨R0s, fun R0 hR0 => ?_⟩
  have hCbias : 0 ≤ 2 * Classical.choose hP7 := mul_nonneg (by norm_num) (Classical.choose_spec hP7).1
  refine ⟨1, 1 / 2, 3, 2 * Classical.choose hP7, 1, zero_le_one, by norm_num, hCbias, le_rfl,
    fun ζ ε hζ hε => ?_⟩
  set M_J8 : ℝ := 1 + C_J8 * (1 + κ⁻¹) with hMJ8def
  have hMJ8_ge1 : 1 ≤ M_J8 := by
    have : 0 ≤ C_J8 * (1 + κ⁻¹) := by positivity
    linarith
  set A_step : ℝ := ((d : ℝ) + 1) * C_J7 with hAstepdef
  have hAstep0 : 0 ≤ A_step := by positivity
  set M_len : ℝ := 10 * (K : ℝ) / c0 with hMlendef
  have hMlen0 : 0 ≤ M_len := by positivity
  obtain ⟨C_r, hCr0, hCr⟩ := exp_div_sqrt_le_mul_rpow hd hAstep0
    (le_max_of_le_left zero_le_one : 0 ≤ max 1 M_len) hζ
  obtain ⟨C_f, hCf0, hCf⟩ := exp_sqrt_le_mul_rpow hd (mul_nonneg hAstep0 hMlen0) hε
  set E_pass : ℝ := ((15 / 4 : ℝ) * ((d : ℝ) * (2 : ℝ) ^ d) + (d : ℝ)) * 2 * M_len with hEpassdef
  set C_T0 : ℝ := Real.exp E_pass with hCT0def
  set C_blk_rough : ℝ := (M_J8 + 1) ^ (K + 1) with hCbrdef
  set C_blk_pass : ℝ := (M_J8 * C_T0 + 1) ^ (K + 1) with hCbpdef
  set C_cnt : ℝ := M_len * (d : ℝ) with hCcntdef
  set C : ℝ := max (max (C_blk_rough * C_r) (C_blk_rough * C_f)) (max C_blk_pass (max C_cnt 1)) with hCdef
  have hC0 : 0 ≤ C := by
    have : 0 ≤ (1 : ℝ) := zero_le_one
    exact this.trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hC_rough : C_blk_rough * C_r ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hC_fail : C_blk_rough * C_f ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hC_pass : C_blk_pass ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC_cnt : C_cnt ≤ C := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  refine ⟨C, 1, hC0, ?_⟩
  intro V _ _ G _ hdeg lam O W a₀ x hRow hR_ge θ hθ
  set R := Rsc G d c0 W x with hRdef
  have hR_R0s : R0s ≤ R := hR0.trans hR_ge
  have hR2 : 2 ≤ R := (le_max_left _ _).trans hR_R0s
  have hR1 : 1 ≤ R := by omega
  have hRpos : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have hsRpos : 0 < Real.sqrt R := Real.sqrt_pos.2 hRpos
  have hCJ7_small : C_J7 / Real.sqrt R ≤ 1 / 10 := by
    have h1 : ⌈(10 * C_J7) ^ 2⌉₊ + 1 ≤ R :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hR_R0s
    have h2 : (10 * C_J7) ^ 2 ≤ (R : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈(10 * C_J7) ^ 2⌉₊ ≤ R by omega))
    have h3 : 10 * C_J7 ≤ Real.sqrt R := by
      have := Real.sqrt_le_sqrt h2
      rwa [Real.sqrt_sq (by positivity)] at this
    rw [div_le_iff₀ hsRpos]; linarith
  set δ : ℝ := 2 * (((1 : ℝ) + R) ^ 2)⁻¹ with hδdef
  have hδ0 : 0 ≤ δ := by positivity
  have hKP_small : (d : ℝ) * (2 : ℝ) ^ d * δ ≤ 1 / 10 := by
    have h1 : ⌈Real.sqrt (20 * (d : ℝ) * (2 : ℝ) ^ d)⌉₊ + 1 ≤ R :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hR_R0s
    have h2 : Real.sqrt (20 * (d : ℝ) * (2 : ℝ) ^ d) ≤ (1 : ℝ) + R := by
      have : (⌈Real.sqrt (20 * (d : ℝ) * (2 : ℝ) ^ d)⌉₊ : ℝ) ≤ (R : ℝ) := by
        exact_mod_cast (show ⌈Real.sqrt (20 * (d : ℝ) * (2 : ℝ) ^ d)⌉₊ ≤ R by omega)
      linarith [Nat.le_ceil (Real.sqrt (20 * (d : ℝ) * (2 : ℝ) ^ d))]
    have h3 : 20 * (d : ℝ) * (2 : ℝ) ^ d ≤ ((1 : ℝ) + R) ^ 2 := by
      have := sq_le_sq' (by linarith [Real.sqrt_nonneg (20 * (d : ℝ) * (2 : ℝ) ^ d)]) h2
      rwa [Real.sq_sqrt (by positivity)] at this
    rw [hδdef, ← div_eq_mul_inv, mul_div_assoc', div_le_iff₀ (by positivity)]
    linarith
  have hδ1 : δ ≤ 1 := by
    have hd2 : (1 : ℝ) ≤ (d : ℝ) * (2 : ℝ) ^ d := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      have : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
      nlinarith
    have h1 : 1 * δ ≤ (d : ℝ) * (2 : ℝ) ^ d * δ := mul_le_mul_of_nonneg_right hd2 hδ0
    linarith
  have hJ7_G := HJ7_main V G hdeg O W a₀ x hRow.dart R hR1 θ hθ
  have hJ8_here := HJ8_main V G hdeg lam O W a₀ x hRow θ hθ
  constructor
  · -- Part A: live batch `k < nBat R θ`
    intro k hk u hu hlive
    have hbnd := batAt_bounds hc0 hc01 hR1 hθ hk
    dsimp only at hbnd
    set st := (batAt R θ k).start with hstdef
    set L := (batAt R θ k).len with hLdef
    set h := (batAt R θ k).blk with hhdef
    have hL1 : 1 ≤ L := hbnd.1
    have hLR : L ≤ R := hbnd.2.1
    have hhK : h < K := hbnd.2.2.2.2.1
    have hbh_le_st : blkStart θ h ≤ st := hbnd.2.2.2.2.2.1
    have hstL_tot : st + L ≤ totLen θ := hbnd.2.2.2.2.2.2.2
    obtain ⟨_, _, _, hulen, _⟩ := rtPre_props G hu
    constructor
    · -- Part A1: `i_max ≤ L`, `w_max ∈ extSet G a₀ x u i_max`
      intro i_max hi_max w_max hw_max
      obtain ⟨hwm_rt, hu_wm⟩ := extSet_props G hw_max
      rw [hulen, show st + 1 - 1 + i_max = st + i_max by omega] at hwm_rt
      obtain ⟨_, _, _, hwmlen, _⟩ := rtPre_props G hwm_rt
      have hNtot : st + i_max ≤ totLen θ := by omega
      have hlive_wm : liveAt G d c0 W O R θ a₀ x w_max k :=
        (liveAt_iff_of_prefix G hc0 hc01 hR1 hθ hu_wm hk (by rw [← hstdef]; omega)).1 hlive
      have hchk_wm : ∀ k' < nBat R θ, (batAt R θ k').start < st + i_max →
          chkAt G d c0 W O R θ a₀ x w_max k' := fun k' hk' hlt =>
        hlive_wm k' (batAt_le_of_start_lt hc0 hc01 hR1 hθ hk hk' hi_max hlt)
      obtain ⟨w_ext, hw_ext, hwm_ext⟩ :=
        extSet_extend_to_batch G hd hc0 hc01 hR1 hθ hRow.dart hk hu hlive i_max hi_max w_max hw_max
      have hlive_ext : liveAt G d c0 W O R θ a₀ x w_ext k :=
        (liveAt_iff_of_prefix G hc0 hc01 hR1 hθ (hu_wm.trans hwm_ext) hk (by rw [← hstdef]; omega)).1 hlive
      have hex_b : ∀ s < st + i_max,
          ∃ v_b ∈ rtPre G a₀ x ((batAt R θ (batOf R θ s)).start + (batAt R θ (batOf R θ s)).len),
            w_max.take (s + 2) <+: v_b ∧ liveAt G d c0 W O R θ a₀ x v_b (batOf R θ s) := by
        intro s hs
        have hcov := batOf_covering hc0 hc01 hR1 hθ (lt_of_lt_of_le hs hNtot)
        have hs_lt_end : s < (batAt R θ k).start + (batAt R θ k).len := by
          rw [← hstdef, ← hLdef]; omega
        have hle_k := batOf_le_of_lt_end hc0 hc01 hR1 hθ hk hs_lt_end
        rcases hle_k.lt_or_eq with hlt_k | heq_k
        · have hc := batches_contig hc0 hc01 hR1 hθ
          have hend_le : (batAt R θ (batOf R θ s)).start + (batAt R θ (batOf R θ s)).len ≤ st := by
            have := hc.add_len_le_start hcov.1 hk hlt_k
            rwa [← batAt_eq_getElem R θ hcov.1, ← batAt_eq_getElem R θ hk] at this
          set M' := (batAt R θ (batOf R θ s)).start + (batAt R θ (batOf R θ s)).len
          have hM'_ge : (batAt R θ (batOf R θ s)).start ≤ M' := Nat.le_add_right _ _
          have hs_lt_M' : s < M' := hcov.2.2
          refine ⟨w_max.take (M' + 1), rtPre_take G hwm_rt (by omega),
            List.take_isPrefix_take.2 (Or.inl (by omega)), ?_⟩
          have hpre' : w_max.take (M' + 1) <+: w_max := List.take_prefix _ _
          have hlen' : (w_max.take (M' + 1)).length = M' + 1 := by rw [List.length_take]; omega
          exact (liveAt_iff_of_prefix G hc0 hc01 hR1 hθ hpre' hcov.1 (by omega)).2
            (fun k'' hk'' => hlive_wm k'' (by omega))
        · rw [heq_k]
          exact ⟨w_ext, hw_ext, (List.take_prefix _ _).trans hwm_ext, hlive_ext⟩
      refine ⟨prefixTstList G d R θ a₀ x w_max (st + i_max), ?_, ?_, ?_⟩
      · exact (prefixTstList_props G d hd hdeg hP6 hP7 hlo hRow hc0 hc01 hR2 hθ hNtot hwm_rt hchk_wm).1
      · intro s_sc
        exact ((prefixTstList_props G d hd hdeg hP6 hP7 hlo hRow hc0 hc01 hR2 hθ hNtot hwm_rt
          hchk_wm).2.1 s_sc).trans (mul_le_mul_of_nonneg_right hC_cnt (by positivity))
      · intro i hi σ hσ
        dsimp only
        set w := w_max.take (st + i + 1) with hwdef
        have hw_len : w.length = st + i + 1 := by rw [hwdef, List.length_take]; omega
        have hu_w : u <+: w := by
          obtain ⟨r, hr⟩ := hu_wm
          rw [hwdef, ← hr, List.take_append, List.take_of_length_le (by omega)]
          exact List.prefix_append u _
        have hJm_eq : Jm G d lam R θ a₀ x u h σ = Jm G d lam R θ a₀ x w h σ := by
          unfold Jm
          refine Finset.prod_congr rfl fun h' hh' => ?_
          have hh'_lt : h' < h := Finset.mem_range.1 hh'
          have hb1 : blkStart θ (h' + 1) ≤ st := (blkStart_mono θ (by omega)).trans hbh_le_st
          unfold blkW
          rw [partP_eq_of_prefix G hc0 hc01 hR1 hθ lam hu_w (hb1.trans (by omega)) (by omega) σ]
        have hpart_u : partP G d lam R θ a₀ x u (blkStart θ h) st σ =
            partP G d lam R θ a₀ x w (blkStart θ h) st σ :=
          partP_eq_of_prefix G hc0 hc01 hR1 hθ lam hu_w (by omega) (by omega) σ
        have hmerge : multB G d lam R θ a₀ x u k σ * partP G d lam R θ a₀ x w st (st + i) σ =
            Jm G d lam R θ a₀ x w h σ * partP G d lam R θ a₀ x w (blkStart θ h) (st + i) σ := by
          unfold multB
          rw [← hstdef, ← hhdef, hJm_eq, hpart_u, mul_assoc]
          congr 1
          unfold partP
          exact Finset.prod_Ico_consecutive _ hbh_le_st (Nat.le_add_right st i)
        rw [hmerge]
        exact blocks_both_bounds G d hd hdeg hP6 hP7 hlo hc0 hc01 hRow hR2 hθ hκ hρ0 hρ1 hCJ8 hCJ7
          hCJ7_small hKP_small hδ1 hCr hCf hC0 hC_rough hC_fail hC_pass hJ7_G hJ8_here
          hhK.le (hbh_le_st.trans (Nat.le_add_right st i)) (by omega) hNtot hwm_rt hchk_wm hex_b hσ
    · -- Part A2: remaining tail `partP u' (st + i) (st + L)`
      intro i hi u' hu' σ hσ
      dsimp only
      obtain ⟨hu'_rt, hu_u'⟩ := extSet_props G hu'
      rw [hulen, show st + 1 - 1 + L = st + L by omega] at hu'_rt
      have hlive_u' : liveAt G d c0 W O R θ a₀ x u' k :=
        (liveAt_iff_of_prefix G hc0 hc01 hR1 hθ hu_u' hk (by rw [← hstdef]; omega)).1 hlive
      have hchk_u' : ∀ k' < nBat R θ, (batAt R θ k').start < st + L →
          chkAt G d c0 W O R θ a₀ x u' k' := fun k' hk' hlt =>
        hlive_u' k' (batAt_le_of_start_lt hc0 hc01 hR1 hθ hk hk' le_rfl hlt)
      have hstep_u' : ∀ s ∈ Ico (st + i) (st + L), ∀ σ' : V → Bool,
          (∀ w ∈ kidsF G (prd a₀ u' s) (vtx x u' s),
            |gRef d G R θ x u' s w σ'| ≤ C_J7 / Real.sqrt R) ∧
          |aRef d G R θ a₀ x u' σ' s| ≤ C_J7 / Real.sqrt R := by
        intro s hs σ'
        have hs' := Finset.mem_Ico.1 hs
        have hJ7_s := hJ7_G k hk u' hu'_rt hlive_u' σ' s (by rw [← hstdef]; omega)
          (by rw [← hstdef, ← hLdef]; omega)
        exact ⟨hJ7_s.1, hJ7_s.2.1⟩
      have hp_bd := partP_rough_bound G d hdeg hRow.dart hc0 hc01 hR1 hθ hκ hρ0 hρ1 hCJ8 hCJ7
        hCJ7_small hJ8_here (by omega) hstL_tot hu'_rt hchk_u' hstep_u' hσ
      rw [show st + L - (st + i) = L - i by omega] at hp_bd
      have hLi_le : ((L - i : ℕ) : ℝ) ≤ max 1 M_len * (R : ℝ) := by
        have h1 : ((L - i : ℕ) : ℝ) ≤ (R : ℝ) := by exact_mod_cast (show L - i ≤ R by omega)
        calc ((L - i : ℕ) : ℝ) ≤ 1 * (R : ℝ) := by linarith
          _ ≤ max 1 M_len * (R : ℝ) := mul_le_mul_of_nonneg_right (le_max_left 1 M_len) (Nat.cast_nonneg R)
      have hMJ8_le : M_J8 ≤ C_blk_rough := by
        rw [hCbrdef, pow_succ]
        have h1 : 1 ≤ (M_J8 + 1) ^ K := one_le_pow₀ (by linarith)
        calc M_J8 ≤ 1 * (M_J8 + 1) := by linarith
          _ ≤ (M_J8 + 1) ^ K * (M_J8 + 1) := mul_le_mul_of_nonneg_right h1 (by linarith)
      rw [← hstdef, ← hLdef]
      calc |partP G d lam R θ a₀ x u' (st + i) (st + L) σ|
          ≤ M_J8 * Real.exp (A_step * ((L - i : ℕ) : ℝ) / Real.sqrt R) := hp_bd
        _ ≤ C_blk_rough * (C_r * (d : ℝ) ^ (ζ * ((L - i : ℕ) : ℝ))) :=
            mul_le_mul hMJ8_le (hCr R (L - i) hR1 hLi_le) (Real.exp_pos _).le (by positivity)
        _ = (C_blk_rough * C_r) * (d : ℝ) ^ (ζ * ((L - i : ℕ) : ℝ)) := by ring
        _ ≤ C * (d : ℝ) ^ (ζ * ((L - i : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hC_rough (Real.rpow_nonneg (Nat.cast_nonneg d) _)
  · -- Part B: final ball `Jm ... u K σ`
    intro u hu hokBef _
    obtain ⟨_, _, _, hulen, _⟩ := rtPre_props G hu
    have hchk_u : ∀ k' < nBat R θ, (batAt R θ k').start < totLen θ →
        chkAt G d c0 W O R θ a₀ x u k' := fun k' hk' _ => hokBef k' hk'
    have hex_b : ∀ s < totLen θ,
        ∃ v_b ∈ rtPre G a₀ x ((batAt R θ (batOf R θ s)).start + (batAt R θ (batOf R θ s)).len),
          u.take (s + 2) <+: v_b ∧ liveAt G d c0 W O R θ a₀ x v_b (batOf R θ s) := by
      intro s hs
      have hcov := batOf_covering hc0 hc01 hR1 hθ hs
      have hbnd := batAt_bounds hc0 hc01 hR1 hθ hcov.1
      dsimp only at hbnd
      set M' := (batAt R θ (batOf R θ s)).start + (batAt R θ (batOf R θ s)).len
      have hM'_ge : (batAt R θ (batOf R θ s)).start ≤ M' := Nat.le_add_right _ _
      have hM'_tot : M' ≤ totLen θ := hbnd.2.2.2.2.2.2.2
      have hs_lt_M' : s < M' := hcov.2.2
      refine ⟨u.take (M' + 1), rtPre_take G hu hM'_tot,
        List.take_isPrefix_take.2 (Or.inl (by omega)), ?_⟩
      have hpre' : u.take (M' + 1) <+: u := List.take_prefix _ _
      have hlen' : (u.take (M' + 1)).length = M' + 1 := by rw [List.length_take]; omega
      exact (liveAt_iff_of_prefix G hc0 hc01 hR1 hθ hpre' hcov.1 (by omega)).2
        (fun k'' hk'' => hokBef k'' (by omega))
    refine ⟨prefixTstList G d R θ a₀ x u (totLen θ), ?_, ?_, ?_⟩
    · exact (prefixTstList_props G d hd hdeg hP6 hP7 hlo hRow hc0 hc01 hR2 hθ le_rfl hu hchk_u).1
    · intro s_sc
      exact ((prefixTstList_props G d hd hdeg hP6 hP7 hlo hRow hc0 hc01 hR2 hθ le_rfl hu
        hchk_u).2.1 s_sc).trans (mul_le_mul_of_nonneg_right hC_cnt (by positivity))
    · intro σ hσ
      dsimp only
      have htake_u : u.take (totLen θ + 1) = u := List.take_of_length_le (by omega)
      have hpart1 : partP G d lam R θ a₀ x u (blkStart θ K) (totLen θ) σ = 1 := by
        unfold partP totLen; simp
      have hb := blocks_both_bounds G d hd hdeg hP6 hP7 hlo hc0 hc01 hRow hR2 hθ hκ hρ0 hρ1 hCJ8
        hCJ7 hCJ7_small hKP_small hδ1 hCr hCf hC0 hC_rough hC_fail hC_pass hJ7_G hJ8_here
        (N := totLen θ) (t_end := totLen θ) (h := K)
        le_rfl le_rfl le_rfl le_rfl hu hchk_u hex_b hσ
      rw [← hRdef, htake_u, hpart1, mul_one] at hb
      exact hb

end CritFPTAS.SCOverlap
