import CritFPTAS.citnDefsNodes

/-!
# citn node `cuts_core` (Node CN-G3: the cores of CIT-N are accurate)

Frozen statement: `lean/CritFPTAS/CITNNodes.lean:433`, theorem `CritFPTAS.CITN.cuts_core` (v1); its
type is `P_cuts_core` (`citnDefsNodes.lean:424`).  Proved here as `N.cuts_core` (convention of the
design report §12.5.2) and as `N.cuts_core_proof` (the frozen binders written out), assuming the
frozen nodes `gamT_target` (CN-F3), `engA_err_c` (CN-A) and `cuts_nc` (CN-G1) as explicit
hypotheses `P_gamT_target`, `P_engA_err_c`, `P_cuts_nc`.  The fourth `may_assume` entry
(`centres_mass`) is not needed and is dropped.

Source (contact.md §5.9 item 7): "Core accuracy: entries of `Γ̃` to `ζ_Γ` with
`(4/δ²)·r_j r_{j−1}|keys_j|ζ_Γ + (rounding) ≤ ζ`" (with the `1/m` factor of contact.check.md P5);
in CIT-N the Engine-A sample size `M_A3` uses the computed `Σ|W|` and the rounding grid `N` the key
count and the width, so the total is `≤ ζ/4 + ζ/4` per key and layer, divided by the key count.

## Proof (per layer `t < h` and key `κ ∈ citKs t`, `n_K = |citKs t| ≥ 1`)

* **Keys** (`cuts_core_key_facts`): `κ.1 = t` (`KEnum.fst_of_mem_effKeysAtList`) and the report has
  `𝔗.k` trials (`KEnum.mem_listProd`, `List.Forall₂.length_eq`).
* **Bilinear identity** (`cuts_core_exact_bil_mid`, `cuts_core_exact_bil_last`): `uCol` is linear in
  the centre columns `yC`, so `exactCore[k,i] = Σ_{k',i'} W_{t+1}[k,k'] W_t[i,i'] Γ[k',i']` with
  `Γ = gamTgt` by `gamT_target` (at the last layer `Σ_{i'} W_t[i,i'] Γ[i']`, `last = true`, row
  record `rootRec`).  Out-of-range rows/columns are `0` on both sides (padding).
* **`|exactCore| ≤ 2`** (`cuts_core_exact_le`, `cuts_core_bil_le`): `0 ≤ L_κ ≤ 1` (laws are
  probabilities: `Finset.prod_univ_sum`, `law_sum`), `lm(ℓ·p) ≤ lm(p)/|L|` (`live_of_ext`,
  `I12.mass_succ`, `I4.card_letter_eq`), AM–GM, and `‖u_{j,k}‖² ≤ (1+1/X)² ≤ 2` from `cuts_nc`
  (`X ≥ 256`); at the last layer `Σ lm ≤ 1` (`I4.card_word_mass`).
* **Clamp and rounding** (`cuts_core_rnd_le`): `|rndC N x − y| ≤ 1/N + |x − y|` when `|y| ≤ 2`.
* **Engine A** (`cuts_core_gamT_err`): `|gamT − gamTgt| ≤ B²·t/√M_A3` from `engA_err_c` (the
  coefficient `(1/|L|)·Π law·B²` lies in `[0, B²]`), with the final weight `gamFin` on the grid
  `(kθ+2)^J·(kθ+2)^J` with modulus `1` (`cuts_core_colF_grid`, `cuts_core_gamFin_grid`:
  `(1+θ)^N/B = ((kθ+1)/(kθ+2))^{J−N}` for `θ = 1/(kθ+1)`, `B = (1+θ)^J`).
* **Sum** (`cuts_core_sum_bound`, `cuts_core_RA_le`): per key
  `≤ r²/N + ε·w_a·w_b` with `ε = B²t/√M_A3`, `w = Σ|W| + 1`; `r²/N ≤ ζ/(4n_K)`
  (`cuts_core_arith_N`) and `ε w_a w_b ≤ ζ/(4n_K)` (`cuts_core_arith_MA`, `t ≤ h + 1`), so the key
  sum is `≤ n_K · ζ/(2n_K) ≤ ζ` with `ζ = zetaC X = 1/X`.

## Reuse

`I14.sum_word_succ`, `I12.mass_succ`, `I4.card_letter_eq`, `I4.card_word_mass`,
`DirectedProblem.live_of_ext`, `KEnum.fst_of_mem_effKeysAtList`, `KEnum.mem_listProd`,
`KEnum.length_lettersQ`, `Walks.Cost.OnGrid.zero/.mono/.mul` (HCBase), `PublicTable.law_nonneg/
law_supp/law_sum`; Mathlib `Finset.prod_univ_sum`, `Finset.sum_mul_sum`, `Fin.sum_univ_eq_sum_range`,
`Finset.sum_subset`, `List.sum_le_card_nsmul`, `List.Forall₂.length_eq`, `Int.floor_le`,
`Int.lt_floor_add_one`, `Nat.le_ceil`, `Real.le_sqrt_of_sq_le`.
-/

namespace CritFPTAS.CITN.N

open Finset
open CritFPTAS CritFPTAS.CITN CritFPTAS.EngA CritFPTAS.KEnum
open CriticalCounting.Walks.Cost (OnGrid)

/-- A law value is at most `1`. -/
theorem cuts_core_law_le_one {V : Type} [DecidableEq V] {d : ℕ} (𝔗 : PublicTable V d)
    (i : Fin 𝔗.k) (t : ℕ) (p : Option V) (c : V) (ℓ : Letter d) (T : List V) :
    𝔗.law i t p c ℓ T ≤ 1 := by
  by_cases hT : T ∈ 𝔗.supp i t p c ℓ
  · rw [← 𝔗.law_sum i t p c ℓ]
    exact Finset.single_le_sum (fun T _ => 𝔗.law_nonneg i t p c ℓ T) hT
  · rw [𝔗.law_supp i t p c ℓ T hT]; exact zero_le_one

/-- `0 ≤ L_κ ≤ 1`. -/
theorem cuts_core_stepK_bounds {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (𝔗 : PublicTable V d) (κ : TKey V d) {t : ℕ} (p : Word d t)
    (ℓ : Letter d) : 0 ≤ stepK P 𝔗 κ p ℓ ∧ stepK P 𝔗 κ p ℓ ≤ 1 := by
  unfold stepK
  split
  · rename_i st _
    refine ⟨Finset.sum_nonneg fun T _ => ?_, ?_⟩
    · split_ifs
      · exact Finset.prod_nonneg fun i _ => by exact_mod_cast 𝔗.law_nonneg _ _ _ _ _ _
      · exact le_rfl
    · calc _ ≤ ∑ T ∈ Fintype.piFinset (fun i => 𝔗.supp i t st.pred st.cur ℓ),
              ∏ i, (𝔗.law i t st.pred st.cur ℓ (T i) : ℝ) := by
            refine Finset.sum_le_sum fun T _ => ?_
            split_ifs
            · exact le_rfl
            · exact Finset.prod_nonneg fun i _ => by exact_mod_cast 𝔗.law_nonneg _ _ _ _ _ _
        _ = ∏ i, ∑ T ∈ 𝔗.supp i t st.pred st.cur ℓ, (𝔗.law i t st.pred st.cur ℓ T : ℝ) :=
            (Finset.prod_univ_sum (fun i => 𝔗.supp i t st.pred st.cur ℓ)
              (fun i T => (𝔗.law i t st.pred st.cur ℓ T : ℝ))).symm
        _ = 1 := by
            refine Finset.prod_eq_one fun i _ => ?_
            rw [← Rat.cast_sum, 𝔗.law_sum, Rat.cast_one]
  · exact ⟨le_rfl, zero_le_one⟩

/-- `0 ≤ lm`. -/
theorem cuts_core_lm_nonneg {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) {s : ℕ} (w : Word d s) : 0 ≤ lm P w := by
  unfold lm; split_ifs
  · unfold mass; positivity
  · exact le_rfl

/-- Pushing a function of the tail down one level does not increase the live sum. -/
theorem cuts_core_sum_tail_le {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (hd : 1 ≤ d)
    (P : DirectedProblem V d) {t : ℕ} (g : Word d t → ℝ) (hg : ∀ p, 0 ≤ g p) :
    ∑ w : Word d (t + 1), lm P w * g (Fin.tail w) ≤ ∑ p : Word d t, lm P p * g p := by
  rw [I14.sum_word_succ]
  have hc : ((d.factorial * d : ℕ) : ℝ) ≠ 0 := by
    have : 0 < d.factorial * d := Nat.mul_pos (Nat.factorial_pos d) hd
    exact_mod_cast this.ne'
  calc ∑ ℓ : Letter d, ∑ p : Word d t, lm P (Fin.cons ℓ p : Word d (t + 1)) *
          g (Fin.tail (Fin.cons ℓ p : Word d (t + 1)))
      ≤ ∑ _ℓ : Letter d, ∑ p : Word d t, (((d.factorial * d : ℕ) : ℝ)⁻¹) * (lm P p * g p) := by
        refine Finset.sum_le_sum fun ℓ _ => Finset.sum_le_sum fun p _ => ?_
        rw [Fin.tail_cons]
        have hlm : lm P (Fin.cons ℓ p : Word d (t + 1)) ≤
            (((d.factorial * d : ℕ) : ℝ)⁻¹) * lm P p := by
          unfold lm
          by_cases hl : P.live (Fin.cons ℓ p : Word d (t + 1))
          · have hp : P.live p := P.live_of_ext p ℓ hl
            rw [if_pos hl, if_pos hp, I12.mass_succ]
            ring_nf; exact le_rfl
          · rw [if_neg hl]
            split_ifs
            · unfold mass; positivity
            · simp
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hlm (hg p)
    _ = ∑ p : Word d t, lm P p * g p := by
        rw [Finset.sum_const, Finset.card_univ, I4.card_letter_eq, nsmul_eq_mul, ← Finset.mul_sum,
          ← mul_assoc]
        push_cast
        rw [mul_inv_cancel₀ (by exact_mod_cast hc), one_mul]

/-- The total live mass is at most `1`. -/
theorem cuts_core_sum_lm_le {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (hd : 1 ≤ d)
    (P : DirectedProblem V d) (s : ℕ) : ∑ w : Word d s, lm P w ≤ 1 := by
  calc ∑ w : Word d s, lm P w ≤ ∑ _w : Word d s, mass d s := by
        refine Finset.sum_le_sum fun w _ => ?_
        unfold lm; split_ifs
        · exact le_rfl
        · unfold mass; positivity
    _ = 1 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, I4.card_word_mass hd]

/-- A column of a near-contraction has norm `≤ (1+κ)²`. -/
theorem cuts_core_col_le {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) {j r : ℕ} (u : Fin r → Word d j → ℝ) (κ : ℝ) (hNC : NCAt P u κ)
    (k : Fin r) : wsq (lm P) (u k) ≤ (1 + κ) ^ 2 := by
  have h := hNC (fun k' => if k' = k then 1 else 0)
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
  simpa [ite_pow] using h

/-- **The bilinear bound** `|⟨A, L_κ B⟩| ≤ (‖A‖² + ‖B‖²)/2`. -/
theorem cuts_core_bil_le {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (hd : 1 ≤ d)
    (P : DirectedProblem V d) (𝔗 : PublicTable V d) (κ : TKey V d) {t : ℕ}
    (A : Word d (t + 1) → ℝ) (B : Word d t → ℝ) :
    |∑ w : Word d (t + 1), lm P w * A w * stepK P 𝔗 κ (Fin.tail w) (w 0) * B (Fin.tail w)| ≤
      (wsq (lm P) A + wsq (lm P) B) / 2 := by
  have h1 : ∀ w : Word d (t + 1),
      |lm P w * A w * stepK P 𝔗 κ (Fin.tail w) (w 0) * B (Fin.tail w)| ≤
        (lm P w * A w ^ 2 + lm P w * B (Fin.tail w) ^ 2) / 2 := by
    intro w
    obtain ⟨s0, s1⟩ := cuts_core_stepK_bounds P 𝔗 κ (Fin.tail w) (w 0)
    have hl := cuts_core_lm_nonneg P w
    rw [show lm P w * A w * stepK P 𝔗 κ (Fin.tail w) (w 0) * B (Fin.tail w) =
      (lm P w * stepK P 𝔗 κ (Fin.tail w) (w 0)) * (A w * B (Fin.tail w)) by ring, abs_mul,
      abs_of_nonneg (mul_nonneg hl s0)]
    have hab : |A w * B (Fin.tail w)| ≤ (A w ^ 2 + B (Fin.tail w) ^ 2) / 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (A w + B (Fin.tail w)),
        sq_nonneg (A w - B (Fin.tail w))]
    calc lm P w * stepK P 𝔗 κ (Fin.tail w) (w 0) * |A w * B (Fin.tail w)|
        ≤ lm P w * 1 * ((A w ^ 2 + B (Fin.tail w) ^ 2) / 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left s1 hl) hab (abs_nonneg _) (by positivity)
      _ = _ := by ring
  calc _ ≤ ∑ w : Word d (t + 1),
        |lm P w * A w * stepK P 𝔗 κ (Fin.tail w) (w 0) * B (Fin.tail w)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ w : Word d (t + 1), (lm P w * A w ^ 2 + lm P w * B (Fin.tail w) ^ 2) / 2 :=
        Finset.sum_le_sum fun w _ => h1 w
    _ = (∑ w : Word d (t + 1), lm P w * A w ^ 2 +
          ∑ w : Word d (t + 1), lm P w * B (Fin.tail w) ^ 2) / 2 := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
    _ ≤ (wsq (lm P) A + wsq (lm P) B) / 2 := by
        unfold wsq
        have := cuts_core_sum_tail_le hd P (fun p => B p ^ 2) (fun p => sq_nonneg _)
        linarith

/-- Rounding: `|rndC N x − y| ≤ 1/N + |x − y|` when `|y| ≤ 2`. -/
theorem cuts_core_rnd_le (N : ℕ) (hN : 0 < N) (x : ℚ) (y : ℝ) (hy : |y| ≤ 2) :
    |(rndC N x : ℝ) - y| ≤ 1 / (N : ℝ) + |(x : ℝ) - y| := by
  set c : ℚ := max (-2) (min 2 x) with hc
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hr : (rndC N x : ℝ) = ((⌊c * N⌋ : ℤ) : ℝ) / N := by
    unfold rndC; push_cast; rfl
  have hfl1 : ((⌊c * N⌋ : ℤ) : ℝ) ≤ (c : ℝ) * N := by
    have := Int.floor_le (c * N); exact_mod_cast this
  have hfl2 : (c : ℝ) * N < ((⌊c * N⌋ : ℤ) : ℝ) + 1 := by
    have := Int.lt_floor_add_one (c * N); exact_mod_cast this
  have h1 : |(rndC N x : ℝ) - c| ≤ 1 / N := by
    have e : ((⌊c * N⌋ : ℤ) : ℝ) / N - c = (((⌊c * N⌋ : ℤ) : ℝ) - c * N) / N := by
      field_simp
    rw [hr, e, abs_div, abs_of_pos hNR]
    refine div_le_div_of_nonneg_right ?_ hNR.le
    rw [abs_le]; constructor <;> linarith
  have h2 : |(c : ℝ) - y| ≤ |(x : ℝ) - y| := by
    have hcR : (c : ℝ) = max (-2) (min 2 (x : ℝ)) := by
      rw [hc]; push_cast; rfl
    rw [hcR]
    rw [abs_le] at hy
    rcases le_total (x : ℝ) 2 with hx2 | hx2 <;> rcases le_total (-2) (x : ℝ) with hx3 | hx3
    · rw [min_eq_right hx2, max_eq_right hx3]
    · rw [min_eq_right hx2, max_eq_left hx3]
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    · rw [min_eq_left hx2, max_eq_right (by norm_num)]
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    · linarith
  calc |(rndC N x : ℝ) - y| = |((rndC N x : ℝ) - c) + ((c : ℝ) - y)| := by ring_nf
    _ ≤ |(rndC N x : ℝ) - c| + |(c : ℝ) - y| := abs_add_le _ _
    _ ≤ 1 / (N : ℝ) + |(x : ℝ) - y| := add_le_add h1 h2


/-- The clipped column factor at `θ = 1/(m+1)`, `B = (1+θ)^J` lies on the grid `(m+2)^J`. -/
theorem cuts_core_colF_grid (m J N : ℕ) :
    OnGrid ((m + 2) ^ J) 1 (colF (1 / ((m : ℚ) + 1)) ((1 + 1 / ((m : ℚ) + 1)) ^ J) J N) := by
  unfold colF
  split_ifs with hN
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hN
    have hm : (0 : ℚ) < (m : ℚ) + 1 := by positivity
    have h1 : (1 : ℚ) + 1 / ((m : ℚ) + 1) = ((m : ℚ) + 2) / ((m : ℚ) + 1) := by
      field_simp; ring
    have hm1 : (m : ℚ) + 1 ≠ 0 := hm.ne'
    have hm2 : (m : ℚ) + 2 ≠ 0 := by positivity
    have key : (1 + 1 / ((m : ℚ) + 1)) ^ N / (1 + 1 / ((m : ℚ) + 1)) ^ (N + e) =
        ((m : ℚ) + 1) ^ e / ((m : ℚ) + 2) ^ e := by
      rw [h1, div_pow, div_pow, pow_add, pow_add]
      field_simp
    refine ⟨(m + 1 : ℤ) ^ e * (m + 2 : ℤ) ^ N, ?_, ?_⟩
    · rw [key]
      push_cast
      rw [pow_add]
      field_simp
    · have hb : (1 : ℚ) ≤ 1 + 1 / ((m : ℚ) + 1) := by
        have : (0 : ℚ) ≤ 1 / ((m : ℚ) + 1) := by positivity
        linarith
      have hp : (0 : ℚ) < (1 + 1 / ((m : ℚ) + 1)) ^ (N + e) := by positivity
      rw [abs_of_nonneg (by positivity)]
      push_cast
      rw [div_le_one hp]
      exact pow_le_pow_right₀ hb (Nat.le_add_right N e)
  · exact CriticalCounting.Walks.Cost.OnGrid.zero.mono zero_le_one

/-- The core final weight at `θ = 1/(m+1)`, `B = (1+θ)^J` lies on the grid `(m+2)^J·(m+2)^J`. -/
theorem cuts_core_gamFin_grid {V : Type} [DecidableEq V] {d : ℕ} (m J K : ℕ) (pred : Option V)
    (cur y : V) (ℓ : Letter d) (last : Bool) (δa : Option (Option V × V))
    (Da : List (V × MoveType V d)) (δb : Option (Option V × V)) (nR : ℕ) (u : CSt V J K) :
    OnGrid ((m + 2) ^ J * (m + 2) ^ J) 1
      (gamFin (1 / ((m : ℚ) + 1)) ((1 + 1 / ((m : ℚ) + 1)) ^ J) J K pred cur y ℓ last δa Da δb nR
        u) := by
  have h0 : OnGrid ((m + 2) ^ J) 1 0 := CriticalCounting.Walks.Cost.OnGrid.zero.mono zero_le_one
  have hinv : OnGrid ((m + 2) ^ J) 1 (1 / ((1 + 1 / ((m : ℚ) + 1)) ^ J)) := by
    have := cuts_core_colF_grid m J 0
    unfold colF at this
    simpa using this
  have hmul : ∀ x y : ℚ, OnGrid ((m + 2) ^ J) 1 x → OnGrid ((m + 2) ^ J) 1 y →
      OnGrid ((m + 2) ^ J * (m + 2) ^ J) 1 (x * y) := fun x y hx hy =>
    (hx.mul hy).mono (le_of_eq (by norm_num))
  rcases u with ⟨w, a, b, t⟩
  dsimp only [gamFin]
  split_ifs
  all_goals first
    | exact CriticalCounting.Walks.Cost.OnGrid.zero.mono zero_le_one
    | (apply hmul <;> first | exact hinv | exact h0 | exact cuts_core_colF_grid m J _)

/-- The bilinear identity (finite sums). -/
theorem cuts_core_bilin {ι α β : Type*} [Fintype ι] [Fintype α] [Fintype β] (lw s : ι → ℝ)
    (a : α → ℝ) (Y : α → ι → ℝ) (b : β → ℝ) (Z : β → ι → ℝ) :
    ∑ w, lw w * (∑ k', a k' * Y k' w) * s w * (∑ i', b i' * Z i' w) =
      ∑ k', ∑ i', a k' * b i' * ∑ w, lw w * Y k' w * s w * Z i' w := by
  have e : ∀ w, lw w * (∑ k', a k' * Y k' w) * s w * (∑ i', b i' * Z i' w) =
      (∑ k', a k' * Y k' w) * (∑ i', b i' * Z i' w) * (lw w * s w) := fun w => by ring
  rw [Finset.sum_congr rfl fun w _ => e w]
  simp_rw [Finset.sum_mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i' _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun w _ => by ring

/-- The linear identity (finite sums). -/
theorem cuts_core_lin {ι β : Type*} [Fintype ι] [Fintype β] (lw s : ι → ℝ) (c : ℝ)
    (b : β → ℝ) (Z : β → ι → ℝ) :
    ∑ w, lw w * c * s w * (∑ i', b i' * Z i' w) = ∑ i', b i' * ∑ w, lw w * c * s w * Z i' w := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun w _ => by ring

/-- A padded sum is at most the unpadded one. -/
theorem cuts_core_sum_pad_le {r m : ℕ} (f : Fin m → ℝ) (hf : ∀ k, 0 ≤ f k) :
    ∑ k : Fin r, (if hk : k.val < m then f ⟨k.val, hk⟩ else 0) ≤ ∑ k : Fin m, f k := by
  let g : ℕ → ℝ := fun k => if hk : k < m then f ⟨k, hk⟩ else 0
  have hg : ∀ k, 0 ≤ g k := fun k => by
    simp only [g]; split_ifs
    · exact hf _
    · exact le_rfl
  have e1 : ∑ k : Fin r, (if hk : k.val < m then f ⟨k.val, hk⟩ else 0) =
      ∑ k ∈ Finset.range r, g k := (Fin.sum_univ_eq_sum_range g r)
  have e2 : ∑ k : Fin m, f k = ∑ k ∈ Finset.range m, g k := by
    rw [← Fin.sum_univ_eq_sum_range g m]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [g, k.isLt]
  rw [e1, e2]
  rcases le_total r m with hrm | hrm
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hrm)
      (fun k _ _ => hg k)
  · rw [← Finset.sum_subset (Finset.range_subset_range.2 hrm) (fun k _ hk' => by
      simp only [Finset.mem_range, not_lt] at hk'
      simp [g, not_lt.2 hk'])]

/-- Summing the entrywise bound. -/
theorem cuts_core_sum_bound {r : ℕ} (N : ℕ) (Er : Fin r → Fin r → ℝ) (RA RB : Fin r → ℝ)
    (ε wa wb : ℝ) (hε : 0 ≤ ε) (hRA : ∀ k, 0 ≤ RA k) (hRB : ∀ i, 0 ≤ RB i)
    (hA : ∑ k, RA k ≤ wa) (hB : ∑ i, RB i ≤ wb)
    (hE : ∀ k i, Er k i ≤ 1 / (N : ℝ) + ε * RA k * RB i) :
    ∑ k, ∑ i, Er k i ≤ (r : ℝ) ^ 2 / N + ε * wa * wb := by
  calc ∑ k, ∑ i, Er k i ≤ ∑ k : Fin r, ∑ i : Fin r, (1 / (N : ℝ) + ε * RA k * RB i) :=
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun i _ => hE k i
    _ = (r : ℝ) ^ 2 / N + ε * (∑ k, RA k) * (∑ i, RB i) := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
        ring
    _ ≤ (r : ℝ) ^ 2 / N + ε * wa * wb := by
        have h0A : 0 ≤ ∑ k, RA k := Finset.sum_nonneg fun k _ => hRA k
        have h0B : 0 ≤ ∑ i, RB i := Finset.sum_nonneg fun i _ => hRB i
        have hwa : 0 ≤ wa := h0A.trans hA
        have := mul_le_mul (mul_le_mul_of_nonneg_left hA hε) hB h0B (mul_nonneg hε hwa)
        linarith

/-- Arithmetic of the rounding grid. -/
theorem cuts_core_arith_N (nK ζ : ℚ) (r : ℕ) (hnK : 0 < nK) (hζ : 0 < ζ) :
    (r : ℝ) ^ 2 / ((⌈4 * nK * (r : ℚ) ^ 2 / ζ⌉₊ + 1 : ℕ) : ℝ) ≤ (ζ : ℝ) / (4 * nK) := by
  have hc : (4 * nK * (r : ℚ) ^ 2 / ζ) ≤ (⌈4 * nK * (r : ℚ) ^ 2 / ζ⌉₊ : ℚ) := Nat.le_ceil _
  have hcR : (4 * (nK : ℝ) * (r : ℝ) ^ 2 / ζ) ≤ ((⌈4 * nK * (r : ℚ) ^ 2 / ζ⌉₊ + 1 : ℕ) : ℝ) := by
    have : ((4 * nK * (r : ℚ) ^ 2 / ζ : ℚ) : ℝ) ≤ ((⌈4 * nK * (r : ℚ) ^ 2 / ζ⌉₊ : ℚ) : ℝ) :=
      by exact_mod_cast hc
    push_cast at this ⊢
    linarith
  have hnKR : (0 : ℝ) < nK := by exact_mod_cast hnK
  have hζR : (0 : ℝ) < ζ := by exact_mod_cast hζ
  have hNpos : (0 : ℝ) < ((⌈4 * nK * (r : ℚ) ^ 2 / ζ⌉₊ + 1 : ℕ) : ℝ) := by positivity
  rw [div_le_div_iff₀ hNpos (by positivity)]
  have := mul_le_mul_of_nonneg_left hcR hζR.le
  have e : (ζ : ℝ) * (4 * (nK : ℝ) * (r : ℝ) ^ 2 / ζ) = (r : ℝ) ^ 2 * (4 * nK) := by
    field_simp
  nlinarith

/-- Arithmetic of the Engine-A sample size. -/
theorem cuts_core_arith_MA (nK wa wb B hh ζ : ℚ) (t : ℕ) (hnK : 0 < nK) (hwa : 0 < wa)
    (hwb : 0 < wb) (hB : B ≠ 0) (hhh : 0 < hh) (hζ : 0 < ζ) (ht : (t : ℝ) ≤ hh) :
    (B : ℝ) ^ 2 * ((t : ℝ) /
        Real.sqrt ((⌈(4 * nK * wa * wb * B ^ 2 * hh / ζ) ^ 2⌉₊ + 1 : ℕ) : ℝ)) * wa * wb ≤
      (ζ : ℝ) / (4 * nK) := by
  set V0 : ℝ := 4 * (nK : ℝ) * wa * wb * (B : ℝ) ^ 2 * hh / ζ with hV0
  have hBR : (0 : ℝ) < (B : ℝ) ^ 2 := by
    have : (B : ℝ) ≠ 0 := by exact_mod_cast hB
    positivity
  have hnKR : (0 : ℝ) < nK := by exact_mod_cast hnK
  have hwaR : (0 : ℝ) < wa := by exact_mod_cast hwa
  have hwbR : (0 : ℝ) < wb := by exact_mod_cast hwb
  have hhR : (0 : ℝ) < hh := by exact_mod_cast hhh
  have hζR : (0 : ℝ) < ζ := by exact_mod_cast hζ
  have hV0p : 0 < V0 := by rw [hV0]; positivity
  have hc : ((4 * nK * wa * wb * B ^ 2 * hh / ζ) ^ 2 : ℚ) ≤
      (⌈(4 * nK * wa * wb * B ^ 2 * hh / ζ) ^ 2⌉₊ : ℚ) := Nat.le_ceil _
  have hcR : V0 ^ 2 ≤ ((⌈(4 * nK * wa * wb * B ^ 2 * hh / ζ) ^ 2⌉₊ + 1 : ℕ) : ℝ) := by
    have : (((4 * nK * wa * wb * B ^ 2 * hh / ζ) ^ 2 : ℚ) : ℝ) ≤
        ((⌈(4 * nK * wa * wb * B ^ 2 * hh / ζ) ^ 2⌉₊ : ℚ) : ℝ) := by exact_mod_cast hc
    rw [hV0]
    push_cast at this ⊢
    linarith
  have hsq : V0 ≤ Real.sqrt ((⌈(4 * nK * wa * wb * B ^ 2 * hh / ζ) ^ 2⌉₊ + 1 : ℕ) : ℝ) :=
    Real.le_sqrt_of_sq_le hcR
  set S := Real.sqrt ((⌈(4 * nK * wa * wb * B ^ 2 * hh / ζ) ^ 2⌉₊ + 1 : ℕ) : ℝ)
  have hSp : 0 < S := lt_of_lt_of_le hV0p hsq
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  calc (B : ℝ) ^ 2 * ((t : ℝ) / S) * wa * wb = (B : ℝ) ^ 2 * t * wa * wb / S := by ring
    _ ≤ (B : ℝ) ^ 2 * t * wa * wb / V0 := by
        apply div_le_div_of_nonneg_left (by positivity) hV0p hsq
    _ = (t : ℝ) * ζ / (4 * nK * hh) := by
        rw [hV0]; field_simp
    _ ≤ (ζ : ℝ) / (4 * nK) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have := mul_le_mul_of_nonneg_left ht (by positivity : (0 : ℝ) ≤ ζ * (4 * nK))
        nlinarith


/-- The keys of `citKs` have the layer time and report arity `k`. -/
theorem cuts_core_key_facts {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) {𝔗 : PublicTable V d} (sE : SuppEnum 𝔗) {t : ℕ} {κ : TKey V d}
    (h : κ ∈ citKs P sE t) : κ.1 = t ∧ κ.2.2.2.2.length = 𝔗.k := by
  have h1 := List.mem_dedup.1 h
  refine ⟨fst_of_mem_effKeysAtList P _ sE h1, ?_⟩
  simp only [effKeysAtList, effKeysAtL, List.mem_flatMap, List.mem_map] at h1
  obtain ⟨x, -, ℓ, -, o, ho, rfl⟩ := h1
  have := ((mem_listProd _ o).1 ho).length_eq
  simpa using this

/-- The coefficient of a core entry is at most `B²`. -/
theorem cuts_core_coef_le (n : ℕ) (hn : 1 ≤ n) (Pr B : ℚ) (h0 : 0 ≤ Pr) (h1 : Pr ≤ 1) :
    |(1 / (n : ℚ)) * Pr * B ^ 2| ≤ B ^ 2 := by
  have hn' : (1 : ℚ) ≤ n := by exact_mod_cast hn
  have ha0 : (0 : ℚ) ≤ 1 / (n : ℚ) := by positivity
  have ha1 : 1 / (n : ℚ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hn'
  rw [abs_of_nonneg (by positivity)]
  have : 1 / (n : ℚ) * Pr ≤ 1 := by nlinarith
  nlinarith [sq_nonneg B]

/-- **Engine-A error of a core entry**: `|Γ̃ − Γ| ≤ B²·t/√M`. -/
theorem cuts_core_gamT_err {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (H_engA_err_c : P_engA_err_c) (hEA : EngASpecStmt) (hd : 1 ≤ d) (P : DirectedProblem V d)
    (𝔗 : PublicTable V d) (θ B : ℚ) (J MA t : ℕ) (last : Bool) (κ : TKey V d)
    (ca cb : HRec V d) (G : ℕ) (hG : 0 < G)
    (hgrid : ∀ (K : ℕ) (y : V) (nR : ℕ) (u : CSt V J K),
      OnGrid G 1 (gamFin θ B J K κ.2.1 κ.2.2.1 y κ.2.2.2.1 last ca.u.toDart ca.D cb.u.toDart nR u))
    (hMA : 1 ≤ MA) :
    |(gamT P 𝔗 θ B J MA t last κ ca cb : ℝ) - (gamTgt P 𝔗 θ B J t last κ ca cb : ℝ)| ≤
      (B : ℝ) ^ 2 * ((t : ℝ) / Real.sqrt (MA : ℝ)) := by
  have hR0 : (0 : ℝ) ≤ (B : ℝ) ^ 2 * ((t : ℝ) / Real.sqrt (MA : ℝ)) := by positivity
  have hnL : 1 ≤ nL d := by
    unfold nL; rw [length_lettersQ]; exact Nat.mul_pos (Nat.factorial_pos d) hd
  unfold gamT gamTgt
  rcases hs : P.slots κ.2.2.1 κ.2.1 (κ.2.2.2.1.1 κ.2.2.2.1.2) with _ | y
  · simpa using hR0
  · dsimp only
    split_ifs with hy
    · rcases hR : mkReq κ.2.2.2.2.flatten with _ | R
      · simpa using hR0
      · dsimp only
        have hE := H_engA_err_c hEA hd P ⟨J, ca.D, cb.D, R, some y⟩ R.length t
          (gamFin θ B J R.length κ.2.1 κ.2.2.1 y κ.2.2.2.1 last ca.u.toDart ca.D cb.u.toDart
            (nReq R)) G hG (fun u => hgrid R.length y (nReq R) u) MA hMA
        rw [← Rat.cast_sub, ← mul_sub, Rat.cast_mul, abs_mul, Rat.cast_sub]
        refine mul_le_mul ?_ hE (abs_nonneg _) (sq_nonneg _)
        rw [← Rat.cast_abs, ← Rat.cast_pow]
        exact_mod_cast cuts_core_coef_le _ hnL _ B
          (Finset.prod_nonneg fun i _ => 𝔗.law_nonneg _ _ _ _ _ _)
          (Finset.prod_le_one₀ (fun i _ => 𝔗.law_nonneg _ _ _ _ _ _)
            (fun i _ => cuts_core_law_le_one 𝔗 _ _ _ _ _ _))
    · simpa using hR0

/-- Reading a materialized table. -/
theorem cuts_core_aget_mkArr {m n : ℕ} (f : Fin m → Fin n → ℚ) (i k : ℕ) (hi : i < m)
    (hk : k < n) : aget (mkArr f) i k = f ⟨i, hi⟩ ⟨k, hk⟩ := by
  unfold aget mkArr
  simp [Array.getD_eq_getD_getElem?, hi, hk]

/-- Reading a materialized vector. -/
theorem cuts_core_vget_mkVec {m : ℕ} (f : Fin m → ℚ) (i : ℕ) (hi : i < m) :
    vget (mkVec f) i = f ⟨i, hi⟩ := by
  unfold vget mkVec
  simp [Array.getD_eq_getD_getElem?, hi]

/-- Reading a materialized table at `Fin` indices. -/
theorem cuts_core_aget_mkArr' {m n : ℕ} (f : Fin m → Fin n → ℚ) (i : Fin m) (k : Fin n) :
    aget (mkArr f) i.val k.val = f i k :=
  cuts_core_aget_mkArr f i.val k.val i.isLt k.isLt

/-- Reading a materialized vector at a `Fin` index. -/
theorem cuts_core_vget_mkVec' {m : ℕ} (f : Fin m → ℚ) (i : Fin m) : vget (mkVec f) i.val = f i :=
  cuts_core_vget_mkVec f i.val i.isLt

/-- Error of a bilinear form with approximate middle entries. -/
theorem cuts_core_bil_err {m n : ℕ} (a : Fin m → ℚ) (b : Fin n → ℚ) (g : Fin m → Fin n → ℚ)
    (Γ : Fin m → Fin n → ℝ) (ε : ℝ) (hg : ∀ k' i', |(g k' i' : ℝ) - Γ k' i'| ≤ ε) :
    |((∑ k', ∑ i', a k' * g k' i' * b i' : ℚ) : ℝ) - ∑ k', ∑ i', (a k' : ℝ) * (b i' : ℝ) * Γ k' i'|
      ≤ ε * (∑ k', |(a k' : ℝ)|) * (∑ i', |(b i' : ℝ)|) := by
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun k' _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i' _ => ?_)
  rw [show (a k' : ℝ) * (g k' i' : ℝ) * (b i' : ℝ) - (a k' : ℝ) * (b i' : ℝ) * Γ k' i' =
      ((a k' : ℝ) * (b i' : ℝ)) * ((g k' i' : ℝ) - Γ k' i') by ring, abs_mul, abs_mul]
  have := hg k' i'
  have h0 : 0 ≤ |(a k' : ℝ)| * |(b i' : ℝ)| := by positivity
  nlinarith

/-- Error of a linear form with approximate entries. -/
theorem cuts_core_lin_err {n : ℕ} (b : Fin n → ℚ) (g : Fin n → ℚ) (Γ : Fin n → ℝ) (ε : ℝ)
    (hg : ∀ i', |(g i' : ℝ) - Γ i'| ≤ ε) :
    |((∑ i', g i' * b i' : ℚ) : ℝ) - ∑ i', (b i' : ℝ) * Γ i'| ≤ ε * (∑ i', |(b i' : ℝ)|) := by
  push_cast
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i' _ => ?_)
  rw [show (g i' : ℝ) * (b i' : ℝ) - (b i' : ℝ) * Γ i' = (b i' : ℝ) * ((g i' : ℝ) - Γ i') by ring,
    abs_mul]
  have := hg i'
  have h0 : 0 ≤ |(b i' : ℝ)| := abs_nonneg _
  nlinarith

section Walk

set_option linter.unusedSectionVars false

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-- **The bilinear identity** `U_{t+1}^* L_κ U_t = W_{t+1} Γ W_tᵀ` (interior layer). -/
theorem cuts_core_exact_bil_mid (H_gamT_target : P_gamT_target) (hd : 1 ≤ d)
    (P : DirectedProblem V d) (𝔗 : PublicTable V d) (θ B : ℚ) (hB : B ≠ 0) (J t : ℕ)
    (κ : TKey V d) (hκ1 : κ.1 = t) (hlen : κ.2.2.2.2.length = 𝔗.k) (ca cb : CutD V d) (r : ℕ)
    (k i : Fin r) (hk : k.val < ca.cs.length) (hi : i.val < cb.cs.length) :
    ∑ w : Word d (t + 1), lm P w * uCol P (θ : ℝ) J ca r k w * stepK P 𝔗 κ (Fin.tail w) (w 0) *
        uCol P (θ : ℝ) J cb r i (Fin.tail w) =
      ∑ k', ∑ i', (ca.W ⟨k.val, hk⟩ k' : ℝ) * (cb.W ⟨i.val, hi⟩ i' : ℝ) *
        (gamTgt P 𝔗 θ B J t false κ (ca.cs.get k') (cb.cs.get i') : ℝ) := by
  simp only [uCol, dif_pos hk, dif_pos hi]
  rw [cuts_core_bilin (fun w : Word d (t + 1) => lm P w)
    (fun w => stepK P 𝔗 κ (Fin.tail w) (w 0)) (fun k' => (ca.W ⟨k.val, hk⟩ k' : ℝ))
    (fun k' w => yC P (θ : ℝ) J (ca.cs.get k') w) (fun i' => (cb.W ⟨i.val, hi⟩ i' : ℝ))
    (fun i' w => yC P (θ : ℝ) J (cb.cs.get i') (Fin.tail w))]
  refine Finset.sum_congr rfl fun k' _ => Finset.sum_congr rfl fun i' _ => ?_
  rw [H_gamT_target hd P 𝔗 θ B hB J t false κ hκ1 hlen]
  simp

/-- **The linear identity** at the last layer (integration against one). -/
theorem cuts_core_exact_bil_last (H_gamT_target : P_gamT_target) (hd : 1 ≤ d)
    (P : DirectedProblem V d) (𝔗 : PublicTable V d) (θ B : ℚ) (hB : B ≠ 0) (J t : ℕ)
    (κ : TKey V d) (hκ1 : κ.1 = t) (hlen : κ.2.2.2.2.length = 𝔗.k) (ca0 : HRec V d)
    (cb : CutD V d) (r : ℕ) (i : Fin r) (hi : i.val < cb.cs.length) :
    ∑ w : Word d (t + 1), lm P w * 1 * stepK P 𝔗 κ (Fin.tail w) (w 0) *
        uCol P (θ : ℝ) J cb r i (Fin.tail w) =
      ∑ i', (cb.W ⟨i.val, hi⟩ i' : ℝ) * (gamTgt P 𝔗 θ B J t true κ ca0 (cb.cs.get i') : ℝ) := by
  simp only [uCol, dif_pos hi]
  rw [cuts_core_lin (fun w : Word d (t + 1) => lm P w)
    (fun w => stepK P 𝔗 κ (Fin.tail w) (w 0)) 1 (fun i' => (cb.W ⟨i.val, hi⟩ i' : ℝ))
    (fun i' w => yC P (θ : ℝ) J (cb.cs.get i') (Fin.tail w))]
  refine Finset.sum_congr rfl fun i' _ => ?_
  rw [H_gamT_target hd P 𝔗 θ B hB J t true κ hκ1 hlen]
  simp

/-- `|exactCore| ≤ 2` from the column norms. -/
theorem cuts_core_exact_le (hd : 1 ≤ d) (P : DirectedProblem V d) (𝔗 : PublicTable V d)
    (h r : ℕ) (u : (j : ℕ) → Fin r → Word d j → ℝ) (t : ℕ) (κ : TKey V d) (k i : Fin r)
    (hA : t + 1 < h → wsq (lm P) (u (t + 1) k) ≤ 2) (hB : wsq (lm P) (u t i) ≤ 2) :
    |exactCore P 𝔗 h r u t κ k i| ≤ 2 := by
  unfold exactCore
  by_cases htl : t + 1 < h
  · simp only [if_pos htl]
    have := cuts_core_bil_le hd P 𝔗 κ (u (t + 1) k) (u t i)
    linarith [hA htl]
  · simp only [if_neg htl]
    have := cuts_core_bil_le hd P 𝔗 κ (fun _ => if k.val = 0 then (1 : ℝ) else 0) (u t i)
    have h1 : wsq (lm P) (fun _ : Word d (t + 1) => if k.val = 0 then (1 : ℝ) else 0) ≤ 1 := by
      unfold wsq
      refine le_trans (Finset.sum_le_sum fun w _ => ?_) (cuts_core_sum_lm_le hd P (t + 1))
      have := cuts_core_lm_nonneg P w
      split_ifs <;> simp [this]
    linarith

/-- The core table at an interior layer. -/
theorem cuts_core_coreOf_mid (P : DirectedProblem V d) (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗)
    (q : Par) (h : ℕ) (cu : Array (CutD V d)) (r t : ℕ) (κ : TKey V d) (htl : t + 1 < h)
    (k i : Fin r) :
    coreOf P 𝔗 sE q h cu r t κ k i =
      if hk : k.val < (cutAt P cu (t + 1)).cs.length then
        if hi : i.val < (cutAt P cu t).cs.length then
          rndC (q.Nr ((citKs P sE t).length : ℚ) r)
            (∑ k', ∑ i', (cutAt P cu (t + 1)).W ⟨k.val, hk⟩ k' *
              gamT P 𝔗 q.θ q.B q.J (q.MA3 ((citKs P sE t).length : ℚ) (wNorm (cutAt P cu (t + 1)))
                (wNorm (cutAt P cu t))) t false κ ((cutAt P cu (t + 1)).cs.get k')
                ((cutAt P cu t).cs.get i') *
              (cutAt P cu t).W ⟨i.val, hi⟩ i')
        else 0
      else 0 := by
  have hne : ¬ (t + 1 = h) := by omega
  unfold coreOf arrMat coreArr
  simp only [hne, decide_false, Bool.false_eq_true, if_false]
  rw [cuts_core_aget_mkArr _ _ _ k.isLt i.isLt]
  simp only [cuts_core_aget_mkArr']

/-- The core table at the last layer. -/
theorem cuts_core_coreOf_last (P : DirectedProblem V d) (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗)
    (q : Par) (h : ℕ) (cu : Array (CutD V d)) (r t : ℕ) (κ : TKey V d) (htl : t + 1 = h)
    (k i : Fin r) :
    coreOf P 𝔗 sE q h cu r t κ k i =
      if hi : i.val < (cutAt P cu t).cs.length then
        (if k.val = 0 then
          rndC (q.Nr ((citKs P sE t).length : ℚ) r)
            (∑ i', gamT P 𝔗 q.θ q.B q.J (q.MA3 ((citKs P sE t).length : ℚ) 1
                (wNorm (cutAt P cu t))) t true κ (rootRec P) ((cutAt P cu t).cs.get i') *
              (cutAt P cu t).W ⟨i.val, hi⟩ i')
          else 0)
      else 0 := by
  unfold coreOf arrMat coreArr
  simp only [htl, decide_true, if_true]
  rw [cuts_core_aget_mkArr _ _ _ k.isLt i.isLt]
  simp only [cuts_core_vget_mkVec']

/-- `wNorm` dominates the padded row sums. -/
theorem cuts_core_RA_le (cd : CutD V d) (r : ℕ) :
    ∑ k : Fin r, (if hk : k.val < cd.cs.length then ∑ k', |(cd.W ⟨k.val, hk⟩ k' : ℝ)| else 0) ≤
      (wNorm cd : ℝ) := by
  refine (cuts_core_sum_pad_le (fun k0 => ∑ k', |(cd.W k0 k' : ℝ)|)
    (fun k0 => Finset.sum_nonneg fun k' _ => abs_nonneg _)).trans ?_
  unfold wNorm
  push_cast
  linarith

/-- `wNorm ≥ 1`. -/
theorem cuts_core_wNorm_pos (cd : CutD V d) : 0 < wNorm cd := by
  unfold wNorm
  have : 0 ≤ ∑ k, ∑ i, |cd.W k i| := Finset.sum_nonneg fun k _ =>
    Finset.sum_nonneg fun i _ => abs_nonneg _
  linarith

/-- **Per-key bound at an interior layer.** -/
theorem cuts_core_key_mid (H_gamT_target : P_gamT_target) (H_engA_err_c : P_engA_err_c)
    (hEA : EngASpecStmt) (hd : 1 ≤ d) (P : DirectedProblem V d) (𝔗 : PublicTable V d) (q : Par)
    (t : ℕ) (κ : TKey V d) (hκ1 : κ.1 = t) (hlen : κ.2.2.2.2.length = 𝔗.k) (nK : ℚ)
    (hnK : 0 < nK) (ca cb : CutD V d) (r : ℕ) (G : ℕ) (hG : 0 < G)
    (hgrid : ∀ (K : ℕ) (pred : Option V) (cur y : V) (ℓ : Letter d) (last : Bool)
      (δa : Option (Option V × V)) (Da : List (V × MoveType V d)) (δb : Option (Option V × V))
      (nR : ℕ) (u : CSt V q.J K),
      OnGrid G 1 (gamFin q.θ q.B q.J K pred cur y ℓ last δa Da δb nR u))
    (hB : q.B ≠ 0) (hζ : 0 < q.ζ) (hhh0 : 0 < q.hh) (hhh : (t : ℝ) ≤ q.hh)
    (hA : ∀ k : Fin r, wsq (lm P) (fun w : Word d (t + 1) => uCol P (q.θ : ℝ) q.J ca r k w) ≤ 2)
    (hB' : ∀ i : Fin r, wsq (lm P) (fun p : Word d t => uCol P (q.θ : ℝ) q.J cb r i p) ≤ 2)
    (C : Fin r → Fin r → ℚ)
    (hC : ∀ k i, C k i =
      if hk : k.val < ca.cs.length then
        if hi : i.val < cb.cs.length then
          rndC (q.Nr nK r)
            (∑ k', ∑ i', ca.W ⟨k.val, hk⟩ k' *
              gamT P 𝔗 q.θ q.B q.J (q.MA3 nK (wNorm ca) (wNorm cb)) t false κ (ca.cs.get k')
                (cb.cs.get i') *
              cb.W ⟨i.val, hi⟩ i')
        else 0
      else 0)
    (Ex : Fin r → Fin r → ℝ)
    (hEx : ∀ k i, Ex k i = ∑ w : Word d (t + 1), lm P w * uCol P (q.θ : ℝ) q.J ca r k w *
      stepK P 𝔗 κ (Fin.tail w) (w 0) * uCol P (q.θ : ℝ) q.J cb r i (Fin.tail w)) :
    ∑ k, ∑ i, |(C k i : ℝ) - Ex k i| ≤ (q.ζ : ℝ) / (2 * nK) := by
  set N := q.Nr nK r with hNdef
  have hN0 : 0 < N := Nat.succ_pos _
  set MA3 := q.MA3 nK (wNorm ca) (wNorm cb) with hMA3def
  have hMA : 1 ≤ MA3 := Nat.le_add_left 1 _
  set ε : ℝ := (q.B : ℝ) ^ 2 * ((t : ℝ) / Real.sqrt (MA3 : ℝ)) with hεdef
  have hε0 : 0 ≤ ε := by positivity
  set RA : Fin r → ℝ := fun k =>
    if hk : k.val < ca.cs.length then ∑ k', |(ca.W ⟨k.val, hk⟩ k' : ℝ)| else 0 with hRAdef
  set RB : Fin r → ℝ := fun i =>
    if hi : i.val < cb.cs.length then ∑ i', |(cb.W ⟨i.val, hi⟩ i' : ℝ)| else 0 with hRBdef
  have hRA0 : ∀ k, 0 ≤ RA k := fun k => by
    simp only [hRAdef]; split_ifs
    · exact Finset.sum_nonneg fun _ _ => abs_nonneg _
    · exact le_rfl
  have hRB0 : ∀ i, 0 ≤ RB i := fun i => by
    simp only [hRBdef]; split_ifs
    · exact Finset.sum_nonneg fun _ _ => abs_nonneg _
    · exact le_rfl
  have hent : ∀ k i : Fin r, |(C k i : ℝ) - Ex k i| ≤ 1 / (N : ℝ) + ε * RA k * RB i := by
    intro k i
    have hN' : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    have hRR : 0 ≤ ε * RA k * RB i := mul_nonneg (mul_nonneg hε0 (hRA0 k)) (hRB0 i)
    rw [hC k i, hEx k i]
    by_cases hk : k.val < ca.cs.length
    · by_cases hi : i.val < cb.cs.length
      · rw [dif_pos hk, dif_pos hi]
        have hex2 := (cuts_core_bil_le hd P 𝔗 κ (t := t) (fun w => uCol P (q.θ : ℝ) q.J ca r k w)
          (fun p => uCol P (q.θ : ℝ) q.J cb r i p))
        have hex2' : |∑ w : Word d (t + 1), lm P w * uCol P (q.θ : ℝ) q.J ca r k w *
            stepK P 𝔗 κ (Fin.tail w) (w 0) * uCol P (q.θ : ℝ) q.J cb r i (Fin.tail w)| ≤ 2 := by
          refine hex2.trans ?_
          linarith [hA k, hB' i]
        refine (cuts_core_rnd_le N hN0 _ _ hex2').trans (add_le_add le_rfl ?_)
        rw [cuts_core_exact_bil_mid H_gamT_target hd P 𝔗 q.θ q.B hB q.J t κ hκ1 hlen ca cb r k i
          hk hi]
        have := cuts_core_bil_err (fun k' => ca.W ⟨k.val, hk⟩ k') (fun i' => cb.W ⟨i.val, hi⟩ i')
          (fun k' i' => gamT P 𝔗 q.θ q.B q.J MA3 t false κ (ca.cs.get k') (cb.cs.get i'))
          (fun k' i' => (gamTgt P 𝔗 q.θ q.B q.J t false κ (ca.cs.get k') (cb.cs.get i') : ℝ)) ε
          (fun k' i' => cuts_core_gamT_err H_engA_err_c hEA hd P 𝔗 q.θ q.B q.J MA3 t false κ _ _ G
            hG (fun K y nR u => hgrid K _ _ y _ _ _ _ _ nR u) hMA)
        simpa only [hRAdef, hRBdef, dif_pos hk, dif_pos hi] using this
      · rw [dif_pos hk, dif_neg hi]
        have : ∀ w : Word d (t + 1), uCol P (q.θ : ℝ) q.J cb r i (Fin.tail w) = 0 := fun w => by
          simp [uCol, hi]
        simp only [this, mul_zero, Finset.sum_const_zero, Rat.cast_zero, sub_zero, abs_zero]
        linarith
    · rw [dif_neg hk]
      have : ∀ w : Word d (t + 1), uCol P (q.θ : ℝ) q.J ca r k w = 0 := fun w => by
        simp [uCol, hk]
      simp only [this, mul_zero, zero_mul, Finset.sum_const_zero, Rat.cast_zero, sub_zero,
        abs_zero]
      linarith
  have hsum := cuts_core_sum_bound N (fun k i => |(C k i : ℝ) - Ex k i|) RA RB ε
    (wNorm ca : ℝ) (wNorm cb : ℝ) hε0 hRA0 hRB0 (cuts_core_RA_le ca r) (cuts_core_RA_le cb r) hent
  have h1 := cuts_core_arith_N nK q.ζ r hnK hζ
  have h2 := cuts_core_arith_MA nK (wNorm ca) (wNorm cb) q.B q.hh q.ζ t hnK
    (cuts_core_wNorm_pos ca) (cuts_core_wNorm_pos cb) hB hhh0 hζ hhh
  calc ∑ k, ∑ i, |(C k i : ℝ) - Ex k i| ≤ (r : ℝ) ^ 2 / N + ε * wNorm ca * wNorm cb := hsum
    _ ≤ (q.ζ : ℝ) / (4 * nK) + (q.ζ : ℝ) / (4 * nK) := add_le_add h1 h2
    _ = (q.ζ : ℝ) / (2 * nK) := by
        have : (0 : ℝ) < nK := by exact_mod_cast hnK
        field_simp; ring

/-- **Per-key bound at the last layer** (integration against one). -/
theorem cuts_core_key_last (H_gamT_target : P_gamT_target) (H_engA_err_c : P_engA_err_c)
    (hEA : EngASpecStmt) (hd : 1 ≤ d) (P : DirectedProblem V d) (𝔗 : PublicTable V d) (q : Par)
    (t : ℕ) (κ : TKey V d) (hκ1 : κ.1 = t) (hlen : κ.2.2.2.2.length = 𝔗.k) (nK : ℚ)
    (hnK : 0 < nK) (cb : CutD V d) (r : ℕ) (G : ℕ) (hG : 0 < G)
    (hgrid : ∀ (K : ℕ) (pred : Option V) (cur y : V) (ℓ : Letter d) (last : Bool)
      (δa : Option (Option V × V)) (Da : List (V × MoveType V d)) (δb : Option (Option V × V))
      (nR : ℕ) (u : CSt V q.J K),
      OnGrid G 1 (gamFin q.θ q.B q.J K pred cur y ℓ last δa Da δb nR u))
    (hB : q.B ≠ 0) (hζ : 0 < q.ζ) (hhh0 : 0 < q.hh) (hhh : (t : ℝ) ≤ q.hh)
    (hB' : ∀ i : Fin r, wsq (lm P) (fun p : Word d t => uCol P (q.θ : ℝ) q.J cb r i p) ≤ 2)
    (C : Fin r → Fin r → ℚ)
    (hC : ∀ k i, C k i =
      if hi : i.val < cb.cs.length then
        (if k.val = 0 then
          rndC (q.Nr nK r)
            (∑ i', gamT P 𝔗 q.θ q.B q.J (q.MA3 nK 1 (wNorm cb)) t true κ (rootRec P)
                (cb.cs.get i') *
              cb.W ⟨i.val, hi⟩ i')
          else 0)
      else 0)
    (Ex : Fin r → Fin r → ℝ)
    (hEx : ∀ k i, Ex k i = ∑ w : Word d (t + 1), lm P w * (if k.val = 0 then 1 else 0) *
      stepK P 𝔗 κ (Fin.tail w) (w 0) * uCol P (q.θ : ℝ) q.J cb r i (Fin.tail w)) :
    ∑ k, ∑ i, |(C k i : ℝ) - Ex k i| ≤ (q.ζ : ℝ) / (2 * nK) := by
  set N := q.Nr nK r with hNdef
  have hN0 : 0 < N := Nat.succ_pos _
  set MA3 := q.MA3 nK 1 (wNorm cb) with hMA3def
  have hMA : 1 ≤ MA3 := Nat.le_add_left 1 _
  set ε : ℝ := (q.B : ℝ) ^ 2 * ((t : ℝ) / Real.sqrt (MA3 : ℝ)) with hεdef
  have hε0 : 0 ≤ ε := by positivity
  set RA : Fin r → ℝ := fun k => if k.val = 0 then 1 else 0 with hRAdef
  set RB : Fin r → ℝ := fun i =>
    if hi : i.val < cb.cs.length then ∑ i', |(cb.W ⟨i.val, hi⟩ i' : ℝ)| else 0 with hRBdef
  have hRA0 : ∀ k, 0 ≤ RA k := fun k => by
    simp only [hRAdef]; split_ifs
    · exact zero_le_one
    · exact le_rfl
  have hRB0 : ∀ i, 0 ≤ RB i := fun i => by
    simp only [hRBdef]; split_ifs
    · exact Finset.sum_nonneg fun _ _ => abs_nonneg _
    · exact le_rfl
  have hRAs : ∑ k, RA k ≤ ((1 : ℚ) : ℝ) := by
    have e : ∀ k : Fin r, RA k =
        (if hk : k.val < 1 then (fun _ : Fin 1 => (1 : ℝ)) ⟨k.val, hk⟩ else 0) := fun k => by
      simp only [hRAdef]
      by_cases h0 : k.val = 0
      · simp [h0]
      · simp [h0]
    rw [Finset.sum_congr rfl fun k _ => e k]
    refine (cuts_core_sum_pad_le (fun _ : Fin 1 => (1 : ℝ)) (fun _ => zero_le_one)).trans ?_
    simp
  have hent : ∀ k i : Fin r, |(C k i : ℝ) - Ex k i| ≤ 1 / (N : ℝ) + ε * RA k * RB i := by
    intro k i
    have hN' : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    have hRR : 0 ≤ ε * RA k * RB i := mul_nonneg (mul_nonneg hε0 (hRA0 k)) (hRB0 i)
    rw [hC k i, hEx k i]
    by_cases hi : i.val < cb.cs.length
    · rw [dif_pos hi]
      by_cases hk0 : k.val = 0
      · rw [if_pos hk0]
        simp only [if_pos hk0]
        have hex2 := (cuts_core_bil_le hd P 𝔗 κ (t := t) (fun _ => (1 : ℝ))
          (fun p => uCol P (q.θ : ℝ) q.J cb r i p))
        have hw1 : wsq (lm P) (fun _ : Word d (t + 1) => (1 : ℝ)) ≤ 1 := by
          unfold wsq
          simpa using cuts_core_sum_lm_le hd P (t + 1)
        have hex2' : |∑ w : Word d (t + 1), lm P w * 1 *
            stepK P 𝔗 κ (Fin.tail w) (w 0) * uCol P (q.θ : ℝ) q.J cb r i (Fin.tail w)| ≤ 2 := by
          refine hex2.trans ?_
          linarith [hB' i]
        refine (cuts_core_rnd_le N hN0 _ _ hex2').trans (add_le_add le_rfl ?_)
        rw [cuts_core_exact_bil_last H_gamT_target hd P 𝔗 q.θ q.B hB q.J t κ hκ1 hlen (rootRec P)
          cb r i hi]
        have := cuts_core_lin_err (fun i' => cb.W ⟨i.val, hi⟩ i')
          (fun i' => gamT P 𝔗 q.θ q.B q.J MA3 t true κ (rootRec P) (cb.cs.get i'))
          (fun i' => (gamTgt P 𝔗 q.θ q.B q.J t true κ (rootRec P) (cb.cs.get i') : ℝ)) ε
          (fun i' => cuts_core_gamT_err H_engA_err_c hEA hd P 𝔗 q.θ q.B q.J MA3 t true κ _ _ G
            hG (fun K y nR u => hgrid K _ _ y _ _ _ _ _ nR u) hMA)
        simpa only [hRAdef, hRBdef, if_pos hk0, dif_pos hi, mul_one] using this
      · rw [if_neg hk0]
        simp only [if_neg hk0, mul_zero, zero_mul, Finset.sum_const_zero, Rat.cast_zero,
          sub_zero, abs_zero]
        linarith
    · rw [dif_neg hi]
      have : ∀ w : Word d (t + 1), uCol P (q.θ : ℝ) q.J cb r i (Fin.tail w) = 0 := fun w => by
        simp [uCol, hi]
      simp only [this, mul_zero, Finset.sum_const_zero, Rat.cast_zero, sub_zero, abs_zero]
      linarith
  have hsum := cuts_core_sum_bound N (fun k i => |(C k i : ℝ) - Ex k i|) RA RB ε
    ((1 : ℚ) : ℝ) (wNorm cb : ℝ) hε0 hRA0 hRB0 hRAs (cuts_core_RA_le cb r) hent
  have h1 := cuts_core_arith_N nK q.ζ r hnK hζ
  have h2 := cuts_core_arith_MA nK 1 (wNorm cb) q.B q.hh q.ζ t hnK one_pos
    (cuts_core_wNorm_pos cb) hB hhh0 hζ hhh
  calc ∑ k, ∑ i, |(C k i : ℝ) - Ex k i| ≤ (r : ℝ) ^ 2 / N + ε * ((1 : ℚ) : ℝ) * wNorm cb := hsum
    _ ≤ (q.ζ : ℝ) / (4 * nK) + (q.ζ : ℝ) / (4 * nK) := add_le_add h1 h2
    _ = (q.ζ : ℝ) / (2 * nK) := by
        have : (0 : ℝ) < nK := by exact_mod_cast hnK
        field_simp; ring

end Walk

/-- `(1+x)² ≤ 2` for `0 ≤ x ≤ 1/256`. -/
theorem cuts_core_sq_le (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1 / 256) : (1 + x) ^ 2 ≤ 2 := by
  nlinarith

/-- **Node CN-G3 (the cores of CIT-N are accurate)**, from `gamT_target` (CN-F3), `engA_err_c`
(CN-A) and `cuts_nc` (CN-G1).  Source: §5.9 item 7 "Core accuracy: entries of `Γ̃` to `ζ_Γ` with
`(4/δ²)·r_j r_{j−1}|keys_j|ζ_Γ + (rounding) ≤ ζ`" (with the `1/m` factor of contact.check.md P5):
here the Engine-A sample size `M_A3` uses the computed `Σ|W|`, and the rounding grid `N` the key
count and the width, so the total is `≤ ζ/4 + ζ/4`; the clamp to `[−2, 2]` does not hurt since
`|exact core| ≤ (1 + 1/X)² ≤ 2` (CN-G1). -/
theorem cuts_core (H_gamT_target : P_gamT_target) (H_engA_err_c : P_engA_err_c)
    (H_cuts_nc : P_cuts_nc) : P_cuts_core := by
  intro d hEA hInv hd p V _ _ P 𝔗 sE h η hη
  have hd1 : 1 ≤ d := by omega
  have hNC := H_cuts_nc hEA hInv hd p V P h η hη
  have hX256 : 256 ≤ Xb (Fintype.card V) h η := by
    unfold Xb
    have h1 : 4 ≤ (Fintype.card V + 2) ^ 2 := by
      have := Nat.pow_le_pow_left (show 2 ≤ Fintype.card V + 2 by omega) 2
      simpa using this
    have h2 : 1 ≤ h + 1 := by omega
    have h3 : 1 ≤ ⌈η⁻¹⌉₊ + 1 := by omega
    calc 256 = 64 * 4 * 1 * 1 := by norm_num
      _ ≤ 64 * (Fintype.card V + 2) ^ 2 * (h + 1) * (⌈η⁻¹⌉₊ + 1) := by gcongr
  have hXR : (256 : ℝ) ≤ (Xb (Fintype.card V) h η : ℝ) := by exact_mod_cast hX256
  have hXpos : (0 : ℝ) < (Xb (Fintype.card V) h η : ℝ) := by linarith
  have hk2 : (1 + 1 / (Xb (Fintype.card V) h η : ℝ)) ^ 2 ≤ 2 := by
    have h1 : 1 / (Xb (Fintype.card V) h η : ℝ) ≤ 1 / 256 :=
      one_div_le_one_div_of_le (by norm_num) hXR
    have h0 : 0 ≤ 1 / (Xb (Fintype.card V) h η : ℝ) := le_of_lt (one_div_pos.2 hXpos)
    exact cuts_core_sq_le _ h0 h1
  have hcol : ∀ j < h, ∀ k, wsq (lm P) (citU P (mkPar p (Fintype.card V) h η) h j k) ≤ 2 :=
    fun j hj k => (cuts_core_col_le P _ _ (hNC j hj) k).trans hk2
  have hB : (mkPar p (Fintype.card V) h η).B ≠ 0 := by
    show (1 + thQ p) ^ Jc p (Xb (Fintype.card V) h η) ≠ 0
    unfold thQ; positivity
  have hXQ : (0 : ℚ) < (Xb (Fintype.card V) h η : ℚ) := by
    exact_mod_cast (show 0 < Xb (Fintype.card V) h η by omega)
  have hζ : 0 < (mkPar p (Fintype.card V) h η).ζ := by
    show (0 : ℚ) < zetaC (Xb (Fintype.card V) h η)
    unfold zetaC
    positivity
  have hζR : ((mkPar p (Fintype.card V) h η).ζ : ℝ) = 1 / (Xb (Fintype.card V) h η : ℝ) := by
    show ((zetaC (Xb (Fintype.card V) h η) : ℚ) : ℝ) = _
    unfold zetaC; push_cast; rfl
  have hhh0 : 0 < (mkPar p (Fintype.card V) h η).hh := by
    show (0 : ℚ) < (h : ℚ) + 1
    positivity
  have hhhR : ((mkPar p (Fintype.card V) h η).hh : ℝ) = (h : ℝ) + 1 := by
    show ((((h : ℚ) + 1 : ℚ)) : ℝ) = _
    push_cast; rfl
  have hgrid : ∀ (K : ℕ) (pred : Option V) (cur y : V) (ℓ : Letter d) (last : Bool)
      (δa : Option (Option V × V)) (Da : List (V × MoveType V d)) (δb : Option (Option V × V))
      (nR : ℕ) (u : CSt V (mkPar p (Fintype.card V) h η).J K),
      OnGrid ((p.kθ + 2) ^ Jc p (Xb (Fintype.card V) h η) *
          (p.kθ + 2) ^ Jc p (Xb (Fintype.card V) h η)) 1
        (gamFin (mkPar p (Fintype.card V) h η).θ (mkPar p (Fintype.card V) h η).B
          (mkPar p (Fintype.card V) h η).J K pred cur y ℓ last δa Da δb nR u) :=
    fun K pred cur y ℓ last δa Da δb nR u =>
      cuts_core_gamFin_grid p.kθ (Jc p (Xb (Fintype.card V) h η)) K pred cur y ℓ last δa Da δb
        nR u
  have hG : 0 < (p.kθ + 2) ^ Jc p (Xb (Fintype.card V) h η) *
      (p.kθ + 2) ^ Jc p (Xb (Fintype.card V) h η) := by positivity
  set X := Xb (Fintype.card V) h η with hXdef
  set q := mkPar p (Fintype.card V) h η with hqdef
  unfold CoreErr
  intro t ht
  set nK := (citKs P sE t).length with hnKdef
  by_cases hnil : nK = 0
  · have hl : citKs P sE t = [] := List.length_eq_zero_iff.1 hnil
    rw [hl]
    simp only [List.map_nil, List.sum_nil]
    positivity
  have hnK : (0 : ℚ) < (nK : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hnil
  have hhh : (t : ℝ) ≤ (q.hh : ℝ) := by
    rw [hhhR]
    have : (t : ℝ) < h := by exact_mod_cast ht
    linarith
  have hkey : ∀ κ ∈ citKs P sE t,
      ∑ k, ∑ i, |(coreOf P 𝔗 sE q h (citCuts P q h) (widthOf P (citCuts P q h) h) t κ k i : ℝ) -
        exactCore P 𝔗 h (widthOf P (citCuts P q h) h) (citU P q h) t κ k i| ≤
      (1 / (X : ℝ)) / (2 * (nK : ℝ)) := by
    intro κ hκ
    obtain ⟨hκ1, hlen⟩ := cuts_core_key_facts P sE hκ
    rcases Nat.lt_or_ge (t + 1) h with htl | htl
    · have := cuts_core_key_mid H_gamT_target H_engA_err_c hEA hd1 P 𝔗 q t κ hκ1 hlen (nK : ℚ)
        hnK (cutAt P (citCuts P q h) (t + 1)) (cutAt P (citCuts P q h) t)
        (widthOf P (citCuts P q h) h) _ hG hgrid hB hζ hhh0 hhh (fun k => hcol (t + 1) htl k)
        (fun i => hcol t ht i)
        (fun k i => coreOf P 𝔗 sE q h (citCuts P q h) (widthOf P (citCuts P q h) h) t κ k i)
        (fun k i => cuts_core_coreOf_mid P 𝔗 sE q h _ _ t κ htl k i)
        (fun k i => exactCore P 𝔗 h (widthOf P (citCuts P q h) h) (citU P q h) t κ k i)
        (fun k i => by unfold exactCore; simp only [if_pos htl]; rfl)
      rw [hζR, Rat.cast_natCast] at this
      exact this
    · have htl' : t + 1 = h := by omega
      have hn : ¬ t + 1 < h := by omega
      have := cuts_core_key_last H_gamT_target H_engA_err_c hEA hd1 P 𝔗 q t κ hκ1 hlen (nK : ℚ)
        hnK (cutAt P (citCuts P q h) t)
        (widthOf P (citCuts P q h) h) _ hG hgrid hB hζ hhh0 hhh
        (fun i => hcol t ht i)
        (fun k i => coreOf P 𝔗 sE q h (citCuts P q h) (widthOf P (citCuts P q h) h) t κ k i)
        (fun k i => cuts_core_coreOf_last P 𝔗 sE q h _ _ t κ htl' k i)
        (fun k i => exactCore P 𝔗 h (widthOf P (citCuts P q h) h) (citU P q h) t κ k i)
        (fun k i => by unfold exactCore; simp only [if_neg hn]; rfl)
      rw [hζR, Rat.cast_natCast] at this
      exact this
  refine (List.sum_le_card_nsmul _ ((1 / (X : ℝ)) / (2 * (nK : ℝ))) ?_).trans ?_
  · intro x hx
    obtain ⟨κ, hκ, rfl⟩ := List.mem_map.1 hx
    exact hkey κ hκ
  · rw [List.length_map, nsmul_eq_mul]
    have hnKR : (0 : ℝ) < (nK : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hnil
    rw [← hnKdef]
    have e : (nK : ℝ) * (1 / (X : ℝ) / (2 * (nK : ℝ))) = (1 / (X : ℝ)) / 2 := by
      field_simp
    rw [e]
    have : 0 < 1 / (X : ℝ) := by positivity
    linarith

/-- **Node CN-G3**, with the frozen binders of `CITNNodes.lean:433` written out (the nodes it
assumes, `gamT_target`, `engA_err_c`, `cuts_nc`, as explicit hypotheses).  Source: §5.9 item 7
"Core accuracy: entries of `Γ̃` to `ζ_Γ` with `(4/δ²)·r_j r_{j−1}|keys_j|ζ_Γ + (rounding) ≤ ζ`". -/
theorem cuts_core_proof (H_gamT_target : P_gamT_target) (H_engA_err_c : P_engA_err_c)
    (H_cuts_nc : P_cuts_nc) {d : ℕ} (hEA : EngASpecStmt) (hInv : InvQUnitLowerStmt)
    (hd : 2 ≤ d) (p : Prec)
    (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (𝔗 : PublicTable V d)
    (sE : SuppEnum 𝔗) (h : ℕ) (η : ℚ) (hη : 0 < η) :
    CoreErr P 𝔗 h (widthOf P (citCuts P (mkPar p (Fintype.card V) h η) h) h)
      (citU P (mkPar p (Fintype.card V) h η) h) (citKs P sE)
      (coreOf P 𝔗 sE (mkPar p (Fintype.card V) h η) h
        (citCuts P (mkPar p (Fintype.card V) h η) h)
        (widthOf P (citCuts P (mkPar p (Fintype.card V) h η) h) h))
      (1 / (Xb (Fintype.card V) h η : ℝ)) :=
  cuts_core H_gamT_target H_engA_err_c H_cuts_nc hEA hInv hd p V P 𝔗 sE h η hη

end CritFPTAS.CITN.N
