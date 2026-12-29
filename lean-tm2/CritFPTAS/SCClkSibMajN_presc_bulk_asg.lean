import CritFPTAS.SCClkSibMajDefs

/-!
# SIB-MAJ `presc_bulk`, part ASG: the assigned truncated sum as a functional (sorry-free helper)

`asg H Act pos ex P Pv U R n` is `SM.presAssigned` with its ingredients as free arguments
(`presAssigned_eq_asg`, by `rfl`): the distance graph `H`, active pivots `Act`, pivot sites `pos`,
exponents `ex`, occupancies `P`, cavity occupancies `Pv`, normalized covariances `U`. Generic facts:
* `asg_local`: pivots farther than `R` from every assigned site can be dropped;
* `asg_shift`: reindexing the pivots by a translation;
* `asg_cont`: two functionals with the same distances on the relevant pairs and primitives within
  `δ` differ by at most `#{z : dist(pos n, z) ≤ R} · asgK M N · δ`;
* `asg_transport`: invariance under a bijection of the relevant sites preserving all data.
(SIBMAJ-design.md §4 PRESC-BULK: "continuity in the finitely many entering messages"; "All
quantities in `presAssigned` are ratios of inner-ball marginals with denominators bounded below".)
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CritFPTAS.SCClkSib.SM.PB

variable {V : Type} [Fintype V] [DecidableEq V]

open Classical in
/-- Truncated `U`. -/
def asgUR (H : SimpleGraph V) (pos : ℕ → V) (U : ℕ → V → ℝ) (R : ℕ) (i : ℕ) (z : V) : ℝ :=
  if H.edist (pos i) z ≤ (R : ℕ∞) then U i z else 0

open Classical in
/-- `J_z`. -/
def asgJ (H : SimpleGraph V) (Act : Finset ℕ) (pos : ℕ → V) (ex : ℕ → ℕ) (U : ℕ → V → ℝ)
    (R : ℕ) (z : V) : ℝ :=
  if ∃ i ∈ Act, H.edist (pos i) z ≤ 1 then 0 else ∏ i ∈ Act, (1 + asgUR H pos U R i z) ^ ex i

/-- The site term. -/
def asgTerm (H : SimpleGraph V) (Act : Finset ℕ) (pos : ℕ → V) (ex : ℕ → ℕ) (P : V → ℝ)
    (Pv U : ℕ → V → ℝ) (R : ℕ) (z : V) : ℝ :=
  P z * (asgJ H Act pos ex U R z - 1 - ∑ i ∈ Act, (ex i : ℝ) * asgUR H pos U R i z) +
    ∑ i ∈ Act, (ex i : ℝ) * (P z - Pv i z) * asgUR H pos U R i z

/-- `n` is the nearest pivot of `z` within `R`. -/
def asgNear (H : SimpleGraph V) (Act : Finset ℕ) (pos : ℕ → V) (R : ℕ) (z : V) (n : ℕ) : Prop :=
  n ∈ Act ∧ H.edist (pos n) z ≤ (R : ℕ∞) ∧
    ∀ i ∈ Act, H.edist (pos n) z < H.edist (pos i) z ∨
      (H.edist (pos n) z = H.edist (pos i) z ∧ n ≤ i)

open Classical in
/-- The assigned truncated sum. -/
def asg (H : SimpleGraph V) (Act : Finset ℕ) (pos : ℕ → V) (ex : ℕ → ℕ) (P : V → ℝ)
    (Pv U : ℕ → V → ℝ) (R n : ℕ) : ℝ :=
  ∑ z, if asgNear H Act pos R z n then asgTerm H Act pos ex P Pv U R z else 0

theorem presAssigned_eq_asg (M : SCClock.ClockData V) (L : PresList V) (kt : ℕ → ℕ)
    (R : ℕ) (A : Finset V) (k n : ℕ) :
    presAssigned M L kt R A k n =
      asg (SCClkRows.restr M.G M.S) (presAct L kt k) L.x L.ex (presP M A k)
        (fun i => presPv M L i A k) (fun i => presU M L i A k) R n := rfl

variable {H H' : SimpleGraph V} {Act : Finset ℕ} {pos : ℕ → V} {ex : ℕ → ℕ} {P P' : V → ℝ}
  {Pv Pv' U U' : ℕ → V → ℝ} {R n : ℕ}

/-- **Localization**: far pivots can be dropped. -/
theorem asg_local {Act' : Finset ℕ} (hsub : Act' ⊆ Act) (hn : n ∈ Act') (hR : 1 ≤ R)
    (hfar : ∀ i ∈ Act, i ∉ Act' → ∀ z, H.edist (pos n) z ≤ (R : ℕ∞) →
      (R : ℕ∞) < H.edist (pos i) z) :
    asg H Act pos ex P Pv U R n = asg H Act' pos ex P Pv U R n := by
  classical
  unfold asg
  refine sum_congr rfl fun z _ => ?_
  by_cases hz : H.edist (pos n) z ≤ (R : ℕ∞)
  · have hnear : asgNear H Act pos R z n ↔ asgNear H Act' pos R z n := by
      unfold asgNear
      constructor
      · rintro ⟨-, h2, h3⟩; exact ⟨hn, h2, fun i hi => h3 i (hsub hi)⟩
      · rintro ⟨-, h2, h3⟩
        refine ⟨hsub hn, h2, fun i hi => ?_⟩
        by_cases hi' : i ∈ Act'
        · exact h3 i hi'
        · exact Or.inl (lt_of_le_of_lt hz (hfar i hi hi' z hz))
    have hUR : ∀ i ∈ Act, i ∉ Act' → asgUR H pos U R i z = 0 := fun i hi hi' => by
      unfold asgUR; rw [if_neg (not_le.2 (hfar i hi hi' z hz))]
    have hterm : asgTerm H Act pos ex P Pv U R z = asgTerm H Act' pos ex P Pv U R z := by
      unfold asgTerm
      have hJ : asgJ H Act pos ex U R z = asgJ H Act' pos ex U R z := by
        unfold asgJ
        have hk : (∃ i ∈ Act, H.edist (pos i) z ≤ 1) ↔ (∃ i ∈ Act', H.edist (pos i) z ≤ 1) := by
          constructor
          · rintro ⟨i, hi, h⟩
            by_cases hi' : i ∈ Act'
            · exact ⟨i, hi', h⟩
            · exfalso
              have h1 := hfar i hi hi' z hz
              have h2 : (1 : ℕ∞) ≤ (R : ℕ∞) := by exact_mod_cast hR
              exact absurd (lt_of_le_of_lt h2 h1) (not_lt.2 h)
          · rintro ⟨i, hi, h⟩; exact ⟨i, hsub hi, h⟩
        by_cases hkill : ∃ i ∈ Act', H.edist (pos i) z ≤ 1
        · rw [if_pos (hk.2 hkill), if_pos hkill]
        · rw [if_neg (fun h => hkill (hk.1 h)), if_neg hkill]
          symm
          refine prod_subset hsub fun i hi hi' => ?_
          rw [hUR i hi hi']; simp
      have hs1 : ∑ i ∈ Act, (ex i : ℝ) * asgUR H pos U R i z =
          ∑ i ∈ Act', (ex i : ℝ) * asgUR H pos U R i z := by
        symm; refine sum_subset hsub fun i hi hi' => ?_
        rw [hUR i hi hi']; simp
      have hs2 : ∑ i ∈ Act, (ex i : ℝ) * (P z - Pv i z) * asgUR H pos U R i z =
          ∑ i ∈ Act', (ex i : ℝ) * (P z - Pv i z) * asgUR H pos U R i z := by
        symm; refine sum_subset hsub fun i hi hi' => ?_
        rw [hUR i hi hi']; simp
      rw [hJ, hs1, hs2]
    by_cases hN : asgNear H Act pos R z n
    · rw [if_pos hN, if_pos (hnear.1 hN), hterm]
    · rw [if_neg hN, if_neg (fun h => hN (hnear.2 h))]
  · have h1 : ¬ asgNear H Act pos R z n := fun h => hz h.2.1
    have h2 : ¬ asgNear H Act' pos R z n := fun h => hz h.2.1
    rw [if_neg h1, if_neg h2]

/-- **Reindexing** the pivots by a translation. -/
theorem asg_shift (Act₀ : Finset ℕ) (s n₀ : ℕ) :
    asg H (Act₀.image (· + s)) pos ex P Pv U R (n₀ + s) =
      asg H Act₀ (fun i => pos (i + s)) (fun i => ex (i + s)) P (fun i => Pv (i + s))
        (fun i => U (i + s)) R n₀ := by
  classical
  have hinj : Set.InjOn (· + s) (Act₀ : Set ℕ) := fun a _ b _ h => by simpa using h
  unfold asg
  refine sum_congr rfl fun z _ => ?_
  have hnear : asgNear H (Act₀.image (· + s)) pos R z (n₀ + s) ↔
      asgNear H Act₀ (fun i => pos (i + s)) R z n₀ := by
    unfold asgNear
    simp only [mem_image, add_left_inj, exists_eq_right, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, add_le_add_iff_right]
  have hterm : asgTerm H (Act₀.image (· + s)) pos ex P Pv U R z =
      asgTerm H Act₀ (fun i => pos (i + s)) (fun i => ex (i + s)) P (fun i => Pv (i + s))
        (fun i => U (i + s)) R z := by
    unfold asgTerm asgJ asgUR
    rw [sum_image hinj, sum_image hinj, prod_image hinj]
    have hk : (∃ i ∈ Act₀.image (· + s), H.edist (pos i) z ≤ 1) ↔
        (∃ i ∈ Act₀, H.edist (pos (i + s)) z ≤ 1) := by simp
    simp only [hk]
  by_cases hN : asgNear H Act₀ (fun i => pos (i + s)) R z n₀
  · rw [if_pos (hnear.2 hN), if_pos hN, hterm]
  · rw [if_neg (fun h => hN (hnear.1 h)), if_neg hN]

/-- Products of boundedly many bounded factors are Lipschitz. -/
theorem pb_prod_sub (s : Finset ℕ) {a b : ℕ → ℝ} {Q ε : ℝ} (hQ : 1 ≤ Q) (hε : 0 ≤ ε)
    (ha : ∀ i ∈ s, |a i| ≤ Q) (hb : ∀ i ∈ s, |b i| ≤ Q) (hab : ∀ i ∈ s, |a i - b i| ≤ ε) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ s.card * Q ^ s.card * ε := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [prod_insert hj, prod_insert hj, card_insert_of_notMem hj]
    have ih' := ih (fun i hi => ha i (mem_insert_of_mem hi)) (fun i hi => hb i (mem_insert_of_mem hi))
      (fun i hi => hab i (mem_insert_of_mem hi))
    have hA : |∏ i ∈ s, a i| ≤ Q ^ s.card := by
      rw [abs_prod]
      exact (prod_le_prod₀ (fun i _ => abs_nonneg _) fun i hi => ha i (mem_insert_of_mem hi)).trans
        (by rw [prod_const])
    have hQ0 : 0 ≤ Q := by linarith
    have hpow : Q ^ s.card ≤ Q ^ (s.card + 1) := pow_le_pow_right₀ hQ (by omega)
    calc |a j * ∏ i ∈ s, a i - b j * ∏ i ∈ s, b i|
        = |(a j - b j) * ∏ i ∈ s, a i + b j * (∏ i ∈ s, a i - ∏ i ∈ s, b i)| := by ring_nf
      _ ≤ |a j - b j| * |∏ i ∈ s, a i| + |b j| * |∏ i ∈ s, a i - ∏ i ∈ s, b i| := by
          refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
      _ ≤ ε * Q ^ s.card + Q * (s.card * Q ^ s.card * ε) := by
          gcongr
          · exact hab j (mem_insert_self j s)
          · exact hb j (mem_insert_self j s)
      _ ≤ ε * Q ^ (s.card + 1) + s.card * Q ^ (s.card + 1) * ε := by
          have : Q * (s.card * Q ^ s.card * ε) = s.card * Q ^ (s.card + 1) * ε := by ring
          rw [this]; gcongr
      _ = ((s.card + 1 : ℕ) : ℝ) * Q ^ (s.card + 1) * ε := by push_cast; ring

/-- The continuity constant. -/
def asgK (M : ℝ) (N : ℕ) : ℝ :=
  ((1 + M) ^ 2) ^ N * (1 + N * (2 + 2 * M)) + 1 + 2 * N * M + 2 * N + 2 * N * (2 * M + 2)

open Classical in
/-- **Continuity** of the functional in its primitives. -/
theorem asg_cont (hn : n ∈ Act)
    (hdist : ∀ z, (H.edist (pos n) z ≤ (R : ℕ∞) ∨ H'.edist (pos n) z ≤ (R : ℕ∞)) →
      ∀ i ∈ Act, H.edist (pos i) z = H'.edist (pos i) z)
    (hex : ∀ i ∈ Act, ex i ≤ 2) {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hb : ∀ z, H.edist (pos n) z ≤ (R : ℕ∞) →
      |P z| ≤ 1 ∧ |P' z| ≤ 1 ∧ |P z - P' z| ≤ δ ∧
      ∀ i ∈ Act, H.edist (pos i) z ≤ (R : ℕ∞) →
        |Pv i z| ≤ 1 ∧ |Pv' i z| ≤ 1 ∧ |U i z| ≤ M ∧ |U' i z| ≤ M ∧
        |Pv i z - Pv' i z| ≤ δ ∧ |U i z - U' i z| ≤ δ) :
    |asg H Act pos ex P Pv U R n - asg H' Act pos ex P' Pv' U' R n| ≤
      ((univ.filter (fun z => H.edist (pos n) z ≤ (R : ℕ∞))).card : ℝ) * (asgK M Act.card * δ) := by
  set N := Act.card
  unfold asg
  rw [← sum_sub_distrib]
  have hterm : ∀ z, |(if asgNear H Act pos R z n then asgTerm H Act pos ex P Pv U R z else 0) -
      (if asgNear H' Act pos R z n then asgTerm H' Act pos ex P' Pv' U' R z else 0)| ≤
      if H.edist (pos n) z ≤ (R : ℕ∞) then asgK M N * δ else 0 := by
    intro z
    by_cases hz : H.edist (pos n) z ≤ (R : ℕ∞)
    · rw [if_pos hz]
      have hd := hdist z (Or.inl hz)
      have hnear : asgNear H Act pos R z n ↔ asgNear H' Act pos R z n := by
        unfold asgNear; rw [hd n hn]
        constructor
        · rintro ⟨a, b, c⟩; exact ⟨a, b, fun i hi => by rw [← hd i hi]; exact c i hi⟩
        · rintro ⟨a, b, c⟩; exact ⟨a, b, fun i hi => by rw [hd i hi]; exact c i hi⟩
      have hK : 0 ≤ asgK M N * δ := mul_nonneg (by unfold asgK; positivity) hδ
      by_cases hN : asgNear H Act pos R z n
      · rw [if_pos hN, if_pos (hnear.1 hN)]
        obtain ⟨hP, hP', hPP, hi⟩ := hb z hz
        -- truncated U's
        have hUR : ∀ i ∈ Act, |asgUR H pos U R i z| ≤ M ∧ |asgUR H' pos U' R i z| ≤ M ∧
            |asgUR H pos U R i z - asgUR H' pos U' R i z| ≤ δ ∧
            |(P z - Pv i z) * asgUR H pos U R i z - (P' z - Pv' i z) * asgUR H' pos U' R i z| ≤
              2 * M * δ + 2 * δ := by
          intro i hiA
          unfold asgUR
          rw [← hd i hiA]
          by_cases hiz : H.edist (pos i) z ≤ (R : ℕ∞)
          · rw [if_pos hiz, if_pos hiz]
            obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hi i hiA hiz
            refine ⟨a3, a4, a6, ?_⟩
            calc |(P z - Pv i z) * U i z - (P' z - Pv' i z) * U' i z|
                = |((P z - P' z) - (Pv i z - Pv' i z)) * U i z +
                    (P' z - Pv' i z) * (U i z - U' i z)| := by ring_nf
              _ ≤ (|P z - P' z| + |Pv i z - Pv' i z|) * |U i z| +
                    (|P' z| + |Pv' i z|) * |U i z - U' i z| := by
                  refine (abs_add_le _ _).trans ?_
                  rw [abs_mul, abs_mul]
                  gcongr
                  · exact abs_sub _ _
                  · exact abs_sub _ _
              _ ≤ (δ + δ) * M + (1 + 1) * δ := by gcongr
              _ = 2 * M * δ + 2 * δ := by ring
          · rw [if_neg hiz, if_neg hiz]
            simp only [abs_zero, sub_self, mul_zero]
            exact ⟨hM, hM, hδ, by positivity⟩
        -- the product
        set Q := (1 + M) ^ 2
        have hQ : 1 ≤ Q := one_le_pow₀ (by linarith)
        have hfac : ∀ i ∈ Act, |(1 + asgUR H pos U R i z) ^ ex i| ≤ Q ∧
            |(1 + asgUR H' pos U' R i z) ^ ex i| ≤ Q ∧
            |(1 + asgUR H pos U R i z) ^ ex i - (1 + asgUR H' pos U' R i z) ^ ex i| ≤
              (2 + 2 * M) * δ := by
          intro i hiA
          obtain ⟨u1, u2, u3, -⟩ := hUR i hiA
          set a := asgUR H pos U R i z
          set b := asgUR H' pos U' R i z
          have ha1 : |1 + a| ≤ 1 + M := (abs_add_le _ _).trans (by rw [abs_one]; linarith)
          have hb1 : |1 + b| ≤ 1 + M := (abs_add_le _ _).trans (by rw [abs_one]; linarith)
          have hpow : ∀ (t : ℝ), |t| ≤ 1 + M → |t ^ ex i| ≤ Q := fun t ht => by
            rw [abs_pow]
            calc |t| ^ ex i ≤ (1 + M) ^ ex i := pow_le_pow_left₀ (abs_nonneg _) ht _
              _ ≤ (1 + M) ^ 2 := pow_le_pow_right₀ (by linarith) (hex i hiA)
          refine ⟨hpow _ ha1, hpow _ hb1, ?_⟩
          have hδ' : 0 ≤ (2 + 2 * M) * δ := by positivity
          rcases (by have := hex i hiA; omega : ex i = 0 ∨ ex i = 1 ∨ ex i = 2) with h | h | h
          · rw [h]; simpa using hδ'
          · rw [h, pow_one, pow_one, add_sub_add_left_eq_sub]
            exact u3.trans (by nlinarith)
          · rw [h]
            calc |(1 + a) ^ 2 - (1 + b) ^ 2| = |a - b| * |2 + a + b| := by
                  rw [← abs_mul]; ring_nf
              _ ≤ δ * (2 + M + M) := by
                  gcongr
                  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) u2)
                  rw [abs_two]; linarith
              _ = (2 + 2 * M) * δ := by ring
        have hJ : |asgJ H Act pos ex U R z| ≤ Q ^ N ∧ |asgJ H' Act pos ex U' R z| ≤ Q ^ N ∧
            |asgJ H Act pos ex U R z - asgJ H' Act pos ex U' R z| ≤ N * Q ^ N * ((2 + 2 * M) * δ) := by
          unfold asgJ
          have hk : (∃ i ∈ Act, H.edist (pos i) z ≤ 1) ↔ (∃ i ∈ Act, H'.edist (pos i) z ≤ 1) := by
            constructor
            · rintro ⟨i, hi, h⟩; exact ⟨i, hi, by rw [← hd i hi]; exact h⟩
            · rintro ⟨i, hi, h⟩; exact ⟨i, hi, by rw [hd i hi]; exact h⟩
          have hQN : 0 ≤ Q ^ N := by positivity
          by_cases hkill : ∃ i ∈ Act, H.edist (pos i) z ≤ 1
          · rw [if_pos hkill, if_pos (hk.1 hkill)]
            simp only [abs_zero, sub_self]
            exact ⟨hQN, hQN, by positivity⟩
          · rw [if_neg hkill, if_neg (fun h => hkill (hk.2 h))]
            have hprod : ∀ (f : ℕ → ℝ), (∀ i ∈ Act, |f i| ≤ Q) → |∏ i ∈ Act, f i| ≤ Q ^ N :=
              fun f hf => by
                rw [abs_prod]
                exact (prod_le_prod₀ (fun i _ => abs_nonneg _) hf).trans (by rw [prod_const])
            exact ⟨hprod _ fun i hi => (hfac i hi).1, hprod _ fun i hi => (hfac i hi).2.1,
              pb_prod_sub Act hQ (by positivity) (fun i hi => (hfac i hi).1)
                (fun i hi => (hfac i hi).2.1) (fun i hi => (hfac i hi).2.2)⟩
        obtain ⟨hJ1, hJ2, hJ3⟩ := hJ
        have hS1 : |∑ i ∈ Act, (ex i : ℝ) * asgUR H pos U R i z| ≤ 2 * N * M := by
          refine (abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ i ∈ Act, |(ex i : ℝ) * asgUR H pos U R i z| ≤ ∑ _i ∈ Act, 2 * M :=
                sum_le_sum fun i hi => by
                  rw [abs_mul, Nat.abs_cast]
                  exact mul_le_mul (by exact_mod_cast hex i hi) (hUR i hi).1 (abs_nonneg _)
                    (by norm_num)
            _ = 2 * N * M := by rw [sum_const, nsmul_eq_mul]; ring
        have hS1d : |∑ i ∈ Act, (ex i : ℝ) * asgUR H pos U R i z -
            ∑ i ∈ Act, (ex i : ℝ) * asgUR H' pos U' R i z| ≤ 2 * N * δ := by
          rw [← sum_sub_distrib]
          refine (abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ i ∈ Act, |(ex i : ℝ) * asgUR H pos U R i z - (ex i : ℝ) * asgUR H' pos U' R i z|
              ≤ ∑ _i ∈ Act, 2 * δ := sum_le_sum fun i hi => by
                rw [← mul_sub, abs_mul, Nat.abs_cast]
                exact mul_le_mul (by exact_mod_cast hex i hi) (hUR i hi).2.2.1 (abs_nonneg _)
                  (by norm_num)
            _ = 2 * N * δ := by rw [sum_const, nsmul_eq_mul]; ring
        have hS2d : |∑ i ∈ Act, (ex i : ℝ) * (P z - Pv i z) * asgUR H pos U R i z -
            ∑ i ∈ Act, (ex i : ℝ) * (P' z - Pv' i z) * asgUR H' pos U' R i z| ≤
            2 * N * (2 * M * δ + 2 * δ) := by
          rw [← sum_sub_distrib]
          refine (abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ i ∈ Act, |(ex i : ℝ) * (P z - Pv i z) * asgUR H pos U R i z -
                (ex i : ℝ) * (P' z - Pv' i z) * asgUR H' pos U' R i z|
              ≤ ∑ _i ∈ Act, 2 * (2 * M * δ + 2 * δ) := sum_le_sum fun i hi => by
                rw [mul_assoc, mul_assoc, ← mul_sub, abs_mul, Nat.abs_cast]
                exact mul_le_mul (by exact_mod_cast hex i hi) (hUR i hi).2.2.2 (abs_nonneg _)
                  (by norm_num)
            _ = 2 * N * (2 * M * δ + 2 * δ) := by rw [sum_const, nsmul_eq_mul]; ring
        unfold asgTerm
        set J := asgJ H Act pos ex U R z
        set J' := asgJ H' Act pos ex U' R z
        set S := ∑ i ∈ Act, (ex i : ℝ) * asgUR H pos U R i z
        set S' := ∑ i ∈ Act, (ex i : ℝ) * asgUR H' pos U' R i z
        set W := ∑ i ∈ Act, (ex i : ℝ) * (P z - Pv i z) * asgUR H pos U R i z
        set W' := ∑ i ∈ Act, (ex i : ℝ) * (P' z - Pv' i z) * asgUR H' pos U' R i z
        have e1 : P z * (J - 1 - S) + W - (P' z * (J' - 1 - S') + W') =
            (P z - P' z) * (J - 1 - S) + P' z * ((J - J') - (S - S')) + (W - W') := by ring
        rw [e1]
        have hJS : |J - 1 - S| ≤ Q ^ N + 1 + 2 * N * M := by
          calc |J - 1 - S| ≤ |J| + 1 + |S| := by
                refine (abs_sub _ _).trans ?_
                exact add_le_add ((abs_sub _ _).trans (by rw [abs_one])) le_rfl
            _ ≤ Q ^ N + 1 + 2 * N * M := by gcongr
        calc |(P z - P' z) * (J - 1 - S) + P' z * ((J - J') - (S - S')) + (W - W')|
            ≤ |P z - P' z| * |J - 1 - S| + |P' z| * (|J - J'| + |S - S'|) + |W - W'| := by
              refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) le_rfl)
              rw [abs_mul, abs_mul]
              gcongr
              exact abs_sub _ _
          _ ≤ δ * (Q ^ N + 1 + 2 * N * M) + 1 * (N * Q ^ N * ((2 + 2 * M) * δ) + 2 * N * δ) +
                2 * N * (2 * M * δ + 2 * δ) := by gcongr
          _ = asgK M N * δ := by unfold asgK; ring
      · rw [if_neg hN, if_neg (fun h => hN (hnear.2 h))]; simpa using hK
    · rw [if_neg hz]
      have h1 : ¬ asgNear H Act pos R z n := fun h => hz h.2.1
      have h2 : ¬ asgNear H' Act pos R z n := fun h => by
        rcases (Classical.em (H'.edist (pos n) z ≤ (R : ℕ∞))) with h' | h'
        · exact hz (by rw [hdist z (Or.inr h') n hn]; exact h')
        · exact h' h.2.1
      rw [if_neg h1, if_neg h2]; simp
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun z _ => hterm z).trans ?_)
  rw [← sum_filter, sum_const, nsmul_eq_mul]

end CritFPTAS.SCClkSib.SM.PB
