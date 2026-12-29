import CritFPTAS.SCClock

/-!
# CLOCK-DISCRETE, part 4: the `O(ε²)` one-step expansions and the announcement count

Spin-core shared node CLOCK-DISCRETE (`reports/simplify/SPINCORE-SIMPLIFIED.md` §3.3; design log
`reports/SCCLOCK-design.md`). Quantitative statements about one step of the discrete experiment of
`SCClock.lean`. Every remainder is explicit, polynomial in `n = |S|`, and proportional to
`Π_k = ∑_{z ∈ B \ A_k} p_k(z)` (the announcement rate divided by `ε`), so that it is summable over an
unbounded number of steps by `announce_count` (needed by `observations.md` §3, whose time integral
runs to `∞`). No lower bound on activities is needed.

* `announce_two_le` (TWO): `G1-clocks.md` §6 item 2, "`P(two or more | F_k) ≤ ε²|B|²`" (here in the
  sharper form `ε² |S| Π_k`).
* `jump_expansion` (JUMP): the mean jump at a single announcement is `C_k(·,z)/p_k(z) + O(|S|ε)`;
  `clocks.md` §4, "the occupancy martingale has jump `C_t(·,z)/p_t(z)` at an announcement".
* `quadVar_expansion` (QEXP, target): `G1-clocks.md` §6 item 4, "`Q_k = ε C_k P_k^{−1} C_k + O_n(ε²)`.
  This is the discrete form of the rate `−C P^{−1} C` (normalized: `−RRᵀ`) of §4"; `clocks.md` §4,
  "The predictable drift of `Y_t` is `−R_t R_tᵀ`".
* `announce_count` (COUNT, target): `ε ∑_{k<K} E Π_k = E|A_K|`, and `expected_ann_le`: `E|A_K| ≤ |B ∩ S|`.
  Source: `G1-clocks.md` §6 item 6, "Summed over `K = ⌈δ/ε⌉` steps, the remainders total `O_n(ε)`".

Hypotheses: `M.Valid` (`0 ≤ a`, `0 ≤ ε ≤ 1`), an independent announced set, and `2|S|ε ≤ 1`.
-/

namespace CritFPTAS.SCClock

open Finset

namespace ClockData

variable {V : Type*} [DecidableEq V] {M : ClockData V}

/-! ### Helpers (proved after the freeze) -/

theorem stepW_nonneg (hM : M.Valid) (I A N : Finset V) : 0 ≤ M.stepW I A N := by
  unfold stepW
  have h1 : 0 ≤ 1 - M.ε := by linarith [hM.eps_le_one]
  split_ifs
  · exact mul_nonneg (pow_nonneg hM.eps_nonneg _) (pow_nonneg h1 _)
  · exact le_refl 0

theorem postLaw_nonneg (hM : M.Valid) (A : Finset V) (k : ℕ) (I : Finset V) :
    0 ≤ M.postLaw A k I := by
  unfold postLaw
  split_ifs
  · exact div_nonneg (prod_nonneg fun v _ => actK_nonneg hM k v)
      (Zw_pos (G := M.G) (actK_nonneg hM k) _).le
  · exact le_refl 0

theorem transProb_nonneg (hM : M.Valid) (A : Finset V) (k : ℕ) (N : Finset V) :
    0 ≤ M.transProb A k N :=
  sum_nonneg fun I _ => mul_nonneg (postLaw_nonneg hM A k I) (stepW_nonneg hM I A N)

theorem recW_nonneg (hM : M.Valid) (I : Finset V) : ∀ r : List (Finset V), 0 ≤ M.recW I r
  | [] => by simp [recW]
  | N :: r => mul_nonneg (recW_nonneg hM I r) (stepW_nonneg hM I _ N)

theorem recordProb_nonneg (hM : M.Valid) (r : List (Finset V)) : 0 ≤ M.recordProb r := by
  unfold recordProb
  refine sum_nonneg fun I hI => mul_nonneg ?_ (recW_nonneg hM I r)
  unfold gibbs
  rw [if_pos hI]
  exact div_nonneg (prod_nonneg fun v _ => hM.a_nonneg v) (Zw_pos (G := M.G) hM.a_nonneg _).le

/-- Helper: one-site announcement probability for any `z ∈ B`. -/
theorem rate_gen (hM : M.Valid) (A : Finset V) (k : ℕ) {z : V} (hz : z ∈ M.B) :
    ∑ N ∈ M.B.powerset, (if z ∈ N then M.transProb A k N else 0) =
      ∑ I ∈ indepSets M.G M.S, M.postLaw A k I * (if z ∈ I ∧ z ∉ A then M.ε else 0) := by
  have h : ∀ N ∈ M.B.powerset, (if z ∈ N then M.transProb A k N else 0) =
      ∑ I ∈ indepSets M.G M.S, M.postLaw A k I * (if z ∈ N then M.stepW I A N else 0) := by
    intro N _; unfold transProb; split_ifs <;> simp
  rw [sum_congr rfl h, sum_comm]
  refine sum_congr rfl fun I _ => ?_
  rw [← mul_sum, sum_stepW_mem hM I A hz]

/-- Helper: a nonzero kernel value forces `N ∩ A = ∅`. -/
theorem disjoint_of_transProb_ne_zero {A : Finset V} {k : ℕ} {N : Finset V}
    (h : M.transProb A k N ≠ 0) : Disjoint A N := by
  obtain ⟨I, _, hne⟩ := exists_ne_zero_of_sum_ne_zero h
  have h2 := right_ne_zero_of_mul hne
  unfold stepW at h2
  split_ifs at h2 with hN
  · rw [disjoint_left]
    intro u huA huN
    exact (mem_sdiff.mp (hN huN)).2 huA
  · exact absurd rfl h2

/-- Helper: the expected number of new announcements is `ε Π_k`. -/
theorem sum_transProb_card (hM : M.Valid) (A : Finset V) (k : ℕ) :
    ∑ N ∈ M.B.powerset, M.transProb A k N * (N.card : ℝ) = M.ε * M.unannOcc A k := by
  have hcard : ∀ N ∈ M.B.powerset, M.transProb A k N * (N.card : ℝ) =
      ∑ z ∈ M.B, (if z ∈ N then M.transProb A k N else 0) := by
    intro N hN
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    congr 2
    rw [filter_mem_eq_inter, inter_eq_right.mpr (mem_powerset.mp hN)]
  rw [sum_congr rfl hcard, sum_comm]
  rw [sum_congr rfl fun z hz => rate_gen hM A k hz]
  unfold unannOcc postMean postE
  rw [mul_sum, ← sum_filter_add_sum_filter_not M.B (fun z => z ∈ A)]
  have h0 : ∑ z ∈ M.B.filter (fun z => z ∈ A),
      ∑ I ∈ indepSets M.G M.S, M.postLaw A k I * (if z ∈ I ∧ z ∉ A then M.ε else 0) = 0 := by
    refine sum_eq_zero fun z hz => sum_eq_zero fun I _ => ?_
    rw [if_neg (fun h => h.2 (mem_filter.mp hz).2), mul_zero]
  rw [h0, zero_add, sdiff_eq_filter]
  refine sum_congr rfl fun z hz => ?_
  have hzA : z ∉ A := (mem_filter.mp hz).2
  rw [mul_sum]
  refine sum_congr rfl fun I _ => ?_
  unfold occ
  by_cases hzI : z ∈ I <;> simp [hzI, hzA]
  ring

theorem postMean_mem_Icc (hM : M.Valid) {A : Finset V} (hA : A ∈ indepSets M.G M.S) (k : ℕ)
    (x : V) : 0 ≤ M.postMean A k x ∧ M.postMean A k x ≤ 1 := by
  have h1 := sum_postLaw hM hA k
  unfold postMean postE
  constructor
  · exact sum_nonneg fun I _ => mul_nonneg (postLaw_nonneg hM A k I) (by unfold occ; split_ifs <;> norm_num)
  · calc ∑ I ∈ indepSets M.G M.S, M.postLaw A k I * occ x I
        ≤ ∑ I ∈ indepSets M.G M.S, M.postLaw A k I := sum_le_sum fun I _ => by
          have := postLaw_nonneg hM A k I
          unfold occ; split_ifs <;> nlinarith
      _ = 1 := h1

theorem mem_avail_of_postMean_pos (hM : M.Valid) {A : Finset V} (k : ℕ) {z : V} (hzA : z ∉ A)
    (hz : 0 < M.postMean A k z) : z ∈ M.avail A := by
  by_contra hzav
  have : M.postMean A k z = 0 := by
    unfold postMean postE
    refine sum_eq_zero fun I hI => ?_
    unfold postLaw
    split_ifs with h
    · have hzI : z ∉ I := by
        intro hzI
        exact hzav ((mem_indepSets.mp (sdiff_mem_indep_avail h.1 h.2)).1
          (mem_sdiff.mpr ⟨hzI, hzA⟩))
      simp [occ, hzI]
    · simp
  linarith

theorem insert_mem_indep {A : Finset V} (hA : A ∈ indepSets M.G M.S) {z : V}
    (hzav : z ∈ M.avail A) : insert z A ∈ indepSets M.G M.S := by
  have hz1 : ({z} : Finset V) ∈ indepSets M.G (M.avail A) := by
    rw [mem_indepSets]
    refine ⟨singleton_subset_iff.mpr hzav, fun x hx y hy => ?_⟩
    rw [mem_singleton] at hx hy
    subst hx; subst hy; exact M.G.irrefl
  have := union_mem_indep hA hz1
  rwa [union_comm, ← insert_eq] at this

/-- Helper: `C_k(x,z) = p_k(z) (E[σ_x | σ_z = 1] − m_k(x))`. -/
theorem postCov_eq_mul_jump (hM : M.Valid) {A : Finset V} (hA : A ∈ indepSets M.G M.S) (k : ℕ)
    {z : V} (hzA : z ∉ A) (x : V) :
    M.postCov A k x z = M.postMean A k z * (M.postMean (insert z A) k x - M.postMean A k x) := by
  have h := postE_pin hM hA k hzA (occ x)
  unfold postCov
  have e : (fun I => occ x I * occ z I) = (fun I => occ z I * occ x I) := by
    funext I; ring
  rw [e, h]
  unfold postMean
  ring

/-- Helper: `Π_k` is the discounted mass `∑_{z ∈ B} P_{S−N[A]}(σ_z = 1)`. -/
theorem unannOcc_eq (hM : M.Valid) {A : Finset V} (hA : A ∈ indepSets M.G M.S) (k : ℕ) :
    M.unannOcc A k = ∑ z ∈ M.B, hcOcc M.G (M.actK k) (M.avail A) z := by
  unfold unannOcc
  rw [← sum_filter_add_sum_filter_not M.B (fun z => z ∈ A)]
  have h0 : ∑ z ∈ M.B.filter (fun z => z ∈ A), hcOcc M.G (M.actK k) (M.avail A) z = 0 := by
    refine sum_eq_zero fun z hz => hcOcc_of_notMem _ fun h => ?_
    exact (mem_avail.mp h).2.1 (mem_filter.mp hz).2
  rw [h0, zero_add, sdiff_eq_filter]
  refine sum_congr rfl fun z hz => ?_
  have hzA : z ∉ A := (mem_filter.mp hz).2
  unfold postMean hcOcc
  rw [postE_eq_hcE hM hA]
  congr 1
  funext J
  unfold occ
  simp [hzA]

theorem unannOcc_le_card (hM : M.Valid) {A : Finset V} (hA : A ∈ indepSets M.G M.S) (k : ℕ) :
    M.unannOcc A k ≤ M.S.card := by
  rw [unannOcc_eq hM hA]
  refine (sum_hcOcc_le_card (actK_nonneg hM k) _ _).trans ?_
  exact_mod_cast card_le_card (filter_subset _ _)

/-- Helper (posterior DISCOUNT0): `|m_{A,k+1}(x) − m_{A,k}(x)| ≤ 2εΠ_k`. -/
theorem postMean_succ_sub_le (hM : M.Valid) {A : Finset V} (hA : A ∈ indepSets M.G M.S)
    (hεn : 2 * (M.S.card : ℝ) * M.ε ≤ 1) (k : ℕ) (x : V) :
    |M.postMean A (k + 1) x - M.postMean A k x| ≤ 2 * M.ε * M.unannOcc A k := by
  unfold postMean
  rw [postE_eq_hcE hM hA, postE_eq_hcE hM hA, actK_succ, unannOcc_eq hM hA]
  have hT : ((M.avail A).card : ℝ) ≤ M.S.card := by
    exact_mod_cast card_le_card (filter_subset _ _)
  refine hcE_disc_sub_le (actK_nonneg hM k) _ _ _ (fun J => ?_) hM.eps_nonneg
    (by nlinarith [hM.eps_nonneg])
  unfold occ; split_ifs <;> norm_num

/-- Product-Bernoulli pair marginal. -/
theorem bern_sum_pair (C : Finset V) (ε : ℝ) {z z' : V} (hz : z ∈ C) (hz' : z' ∈ C)
    (hne : z ≠ z') :
    ∑ N ∈ C.powerset, (if z ∈ N ∧ z' ∈ N then ε ^ N.card * (1 - ε) ^ (C \ N).card else 0) =
      ε ^ 2 := by
  set C' := C.erase z with hC'
  have hzC' : z ∉ C' := notMem_erase z C
  have hz'C' : z' ∈ C' := mem_erase.mpr ⟨hne.symm, hz'⟩
  have hC : C = insert z C' := (insert_erase hz).symm
  rw [hC, sum_powerset_insert hzC']
  have h1 : ∑ t ∈ C'.powerset, (if z ∈ t ∧ z' ∈ t then
      ε ^ t.card * (1 - ε) ^ (insert z C' \ t).card else 0) = 0 := by
    refine sum_eq_zero fun t ht => ?_
    have : z ∉ t := fun h => hzC' (mem_powerset.mp ht h)
    simp [this]
  rw [h1, zero_add]
  have h2 : ∀ t ∈ C'.powerset, (if z ∈ insert z t ∧ z' ∈ insert z t then
      ε ^ (insert z t).card * (1 - ε) ^ (insert z C' \ insert z t).card else 0) =
      ε * (if z' ∈ t then ε ^ t.card * (1 - ε) ^ (C' \ t).card else 0) := by
    intro t ht
    have hzt : z ∉ t := fun h => hzC' (mem_powerset.mp ht h)
    have hiff : z' ∈ insert z t ↔ z' ∈ t := by
      rw [mem_insert]; exact ⟨fun h => h.resolve_left (Ne.symm hne), Or.inr⟩
    by_cases h' : z' ∈ t
    · rw [if_pos ⟨mem_insert_self z t, hiff.mpr h'⟩, if_pos h', card_insert_of_notMem hzt,
        insert_sdiff_insert, sdiff_insert_of_notMem hzC']
      ring
    · rw [if_neg (fun h => h' (hiff.mp h.2)), if_neg h', mul_zero]
  rw [sum_congr rfl h2, ← mul_sum, bern_sum_mem _ _ hz'C']
  ring

/-- Product-Bernoulli: two or more successes. -/
theorem bern_two_le (C : Finset V) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ∑ N ∈ C.powerset, (if 2 ≤ N.card then ε ^ N.card * (1 - ε) ^ (C \ N).card else 0) ≤
      ε ^ 2 * ((C.card : ℝ) * C.card) := by
  set g : Finset V → ℝ := fun N => ε ^ N.card * (1 - ε) ^ (C \ N).card with hgdef
  have hg : ∀ N, 0 ≤ g N := fun N =>
    mul_nonneg (pow_nonneg hε0 _) (pow_nonneg (by linarith) _)
  have hite : ∀ (p : Prop) [Decidable p] (N : Finset V), 0 ≤ (if p then g N else 0) := by
    intro p _ N; split_ifs; exacts [hg N, le_refl 0]
  calc ∑ N ∈ C.powerset, (if 2 ≤ N.card then g N else 0)
      ≤ ∑ N ∈ C.powerset, ∑ z ∈ C, ∑ z' ∈ C.erase z,
          (if z ∈ N ∧ z' ∈ N then g N else 0) := by
        refine sum_le_sum fun N hN => ?_
        split_ifs with h2
        · obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (by omega : 1 < N.card)
          have haC := mem_powerset.mp hN ha
          have hbC := mem_powerset.mp hN hb
          calc g N = (if a ∈ N ∧ b ∈ N then g N else 0) := by rw [if_pos ⟨ha, hb⟩]
            _ ≤ ∑ z' ∈ C.erase a, (if a ∈ N ∧ z' ∈ N then g N else 0) :=
                single_le_sum (f := fun z' => if a ∈ N ∧ z' ∈ N then g N else 0)
                  (fun z' _ => hite _ N) (mem_erase.mpr ⟨hab.symm, hbC⟩)
            _ ≤ ∑ z ∈ C, ∑ z' ∈ C.erase z, (if z ∈ N ∧ z' ∈ N then g N else 0) :=
                single_le_sum (f := fun z => ∑ z' ∈ C.erase z,
                    (if z ∈ N ∧ z' ∈ N then g N else 0))
                  (fun z _ => sum_nonneg fun z' _ => hite _ N) haC
        · exact sum_nonneg fun z _ => sum_nonneg fun z' _ => hite _ N
    _ = ∑ z ∈ C, ∑ z' ∈ C.erase z, ε ^ 2 := by
        rw [sum_comm]
        refine sum_congr rfl fun z hz => ?_
        rw [sum_comm]
        refine sum_congr rfl fun z' hz' => ?_
        exact bern_sum_pair C ε hz (mem_of_mem_erase hz') (ne_of_mem_erase hz').symm
    _ ≤ ε ^ 2 * ((C.card : ℝ) * C.card) := by
        rw [sum_congr rfl fun z hz => by rw [sum_const, card_erase_of_mem hz], sum_const,
          nsmul_eq_mul]
        simp only [nsmul_eq_mul]
        have h1 : ((C.card - 1 : ℕ) : ℝ) ≤ C.card := by exact_mod_cast Nat.sub_le _ _
        have h2 : 0 ≤ ε ^ 2 := sq_nonneg ε
        have h3 : (0 : ℝ) ≤ C.card := Nat.cast_nonneg _
        calc (C.card : ℝ) * (((C.card - 1 : ℕ) : ℝ) * ε ^ 2)
            = ε ^ 2 * ((C.card : ℝ) * ((C.card - 1 : ℕ) : ℝ)) := by ring
          _ ≤ ε ^ 2 * ((C.card : ℝ) * C.card) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 h3) h2

/-- **TWO** (two or more announcements in one step). -/
theorem announce_two_le (hM : M.Valid) {A : Finset V} (hA : A ∈ indepSets M.G M.S) (k : ℕ) :
    ∑ N ∈ M.B.powerset, (if 2 ≤ N.card then M.transProb A k N else 0) ≤
      M.ε ^ 2 * (M.S.card : ℝ) * M.unannOcc A k := by
  have hswap : ∑ N ∈ M.B.powerset, (if 2 ≤ N.card then M.transProb A k N else 0) =
      ∑ I ∈ indepSets M.G M.S, M.postLaw A k I *
        ∑ N ∈ M.B.powerset, (if 2 ≤ N.card then M.stepW I A N else 0) := by
    have h : ∀ N ∈ M.B.powerset, (if 2 ≤ N.card then M.transProb A k N else 0) =
        ∑ I ∈ indepSets M.G M.S, M.postLaw A k I * (if 2 ≤ N.card then M.stepW I A N else 0) := by
      intro N _; unfold transProb; split_ifs <;> simp
    rw [sum_congr rfl h, sum_comm]
    exact sum_congr rfl fun I _ => by rw [mul_sum]
  have hPi : M.unannOcc A k = ∑ I ∈ indepSets M.G M.S,
      M.postLaw A k I * (((I ∩ M.B) \ A).card : ℝ) := by
    unfold unannOcc postMean postE
    rw [sum_comm]
    refine sum_congr rfl fun I _ => ?_
    rw [← mul_sum, sum_occ_eq_card]
    congr 3
    ext u; simp only [mem_inter, mem_sdiff]; tauto
  rw [hswap, hPi, mul_sum]
  refine sum_le_sum fun I hI => ?_
  have hpos := postLaw_nonneg hM A k I
  by_cases h0 : M.postLaw A k I = 0
  · simp [h0]
  have hIS : I ⊆ M.S := by
    unfold postLaw at h0
    split_ifs at h0 with h
    · exact (mem_indepSets.mp h.2).1
    · exact absurd rfl h0
  have hC : (((I ∩ M.B) \ A).card : ℝ) ≤ M.S.card := by
    exact_mod_cast card_le_card (fun u hu => hIS (mem_inter.mp (mem_sdiff.mp hu).1).1)
  have hinner := sum_powerset_stepW (M := M) I A (fun N x => if 2 ≤ N.card then x else 0)
    (fun N => by simp)
  rw [hinner]
  have hb := bern_two_le ((I ∩ M.B) \ A) hM.eps_nonneg hM.eps_le_one
  have hc0 : (0 : ℝ) ≤ (((I ∩ M.B) \ A).card : ℝ) := Nat.cast_nonneg _
  calc M.postLaw A k I * ∑ N ∈ ((I ∩ M.B) \ A).powerset, (if 2 ≤ N.card then
        M.ε ^ N.card * (1 - M.ε) ^ (((I ∩ M.B) \ A) \ N).card else 0)
      ≤ M.postLaw A k I * (M.ε ^ 2 * ((((I ∩ M.B) \ A).card : ℝ) *
          (((I ∩ M.B) \ A).card : ℝ))) := mul_le_mul_of_nonneg_left hb hpos
    _ ≤ M.postLaw A k I * (M.ε ^ 2 * ((M.S.card : ℝ) * (((I ∩ M.B) \ A).card : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ hpos
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        exact mul_le_mul_of_nonneg_right hC hc0
    _ = M.ε ^ 2 * (M.S.card : ℝ) * (M.postLaw A k I * (((I ∩ M.B) \ A).card : ℝ)) := by ring

/-- **JUMP** (single announcement). For an independent `A ⊆ S`, `z ∉ A` with `p_k(z) > 0` and
`2|S|ε ≤ 1`: `|m_{A∪{z},k+1}(x) − m_{A,k}(x) − C_k(x,z)/p_k(z)| ≤ 2|S|ε`. -/
theorem jump_expansion (hM : M.Valid) {A : Finset V} (hA : A ∈ indepSets M.G M.S)
    (hεn : 2 * (M.S.card : ℝ) * M.ε ≤ 1) (k : ℕ) {z : V} (hzA : z ∉ A)
    (hz : 0 < M.postMean A k z) (x : V) :
    |M.postMean (A ∪ {z}) (k + 1) x - M.postMean A k x - M.postCov A k x z / M.postMean A k z| ≤
      2 * (M.S.card : ℝ) * M.ε := by
  have hzav := mem_avail_of_postMean_pos hM k hzA hz
  have hA' := insert_mem_indep hA hzav
  have hdiv : M.postCov A k x z / M.postMean A k z =
      M.postMean (insert z A) k x - M.postMean A k x := by
    rw [postCov_eq_mul_jump hM hA k hzA x]; field_simp
  have hAz : A ∪ {z} = insert z A := by rw [union_comm, ← insert_eq]
  rw [hdiv, hAz, show ∀ a b c : ℝ, a - b - (c - b) = a - c from fun a b c => by ring]
  refine (postMean_succ_sub_le hM hA' hεn k x).trans ?_
  have := unannOcc_le_card hM hA' k
  nlinarith [hM.eps_nonneg]

/-- Helper: announced sites carry no covariance. -/
theorem postCov_of_mem (hM : M.Valid) {A : Finset V} (hA : A ∈ indepSets M.G M.S) (k : ℕ)
    {z : V} (hzA : z ∈ A) (x : V) : M.postCov A k x z = 0 := by
  have hsupp : ∀ I ∈ indepSets M.G M.S, M.postLaw A k I ≠ 0 → z ∈ I := by
    intro I _ h
    unfold postLaw at h
    split_ifs at h with hI
    · exact hI.1 hzA
    · exact absurd rfl h
  have h1 : M.postE A k (fun I => occ x I * occ z I) = M.postE A k (occ x) := by
    unfold postE
    refine sum_congr rfl fun I hI => ?_
    by_cases h0 : M.postLaw A k I = 0
    · simp [h0]
    · simp [occ, hsupp I hI h0]
  have h2 : M.postMean A k z = 1 := by
    rw [← sum_postLaw hM hA k]
    unfold postMean postE
    refine sum_congr rfl fun I hI => ?_
    by_cases h0 : M.postLaw A k I = 0
    · simp [h0]
    · simp [occ, hsupp I hI h0]
  unfold postCov
  rw [h1, h2]
  unfold postMean
  ring

/-- Helper: the single-announcement weight is `ε p_k(z)` up to a factor `1 − O(|S|ε)`. -/
theorem transProb_single_bounds (hM : M.Valid) (A : Finset V) (k : ℕ) {z : V} (hz : z ∈ M.B)
    (hzA : z ∉ A) :
    0 ≤ M.ε * M.postMean A k z - M.transProb A k {z} ∧
      M.ε * M.postMean A k z - M.transProb A k {z} ≤
        M.ε * M.postMean A k z * ((M.S.card : ℝ) * M.ε) := by
  have hε0 := hM.eps_nonneg
  have hε1 := hM.eps_le_one
  have hdiff : M.ε * M.postMean A k z - M.transProb A k {z} =
      ∑ I ∈ indepSets M.G M.S, M.postLaw A k I * (M.ε * occ z I - M.stepW I A {z}) := by
    unfold postMean postE transProb
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun I _ => by ring
  have hterm : ∀ I ∈ indepSets M.G M.S, M.postLaw A k I ≠ 0 →
      0 ≤ M.ε * occ z I - M.stepW I A {z} ∧
        M.ε * occ z I - M.stepW I A {z} ≤ occ z I * (M.ε * ((M.S.card : ℝ) * M.ε)) := by
    intro I _ h0
    have hIS : I ⊆ M.S := by
      unfold postLaw at h0
      split_ifs at h0 with h
      · exact (mem_indepSets.mp h.2).1
      · exact absurd rfl h0
    unfold stepW occ
    by_cases hzI : z ∈ I
    · have hsub : {z} ⊆ (I ∩ M.B) \ A :=
        singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hzI, hz⟩, hzA⟩)
      rw [if_pos hsub, if_pos hzI, card_singleton, pow_one]
      set m := (((I ∩ M.B) \ A) \ {z}).card
      have hm : (m : ℝ) ≤ M.S.card := by
        exact_mod_cast card_le_card (fun u hu =>
          hIS (mem_inter.mp (mem_sdiff.mp (mem_sdiff.mp hu).1).1).1)
      have hp1 : (1 - M.ε) ^ m ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      have hp2 := one_add_mul_le_pow (show (-2 : ℝ) ≤ -M.ε by linarith) m
      have h3 : 1 - (1 - M.ε) ^ m ≤ (M.S.card : ℝ) * M.ε := by
        have := mul_le_mul_of_nonneg_right hm hε0
        have e1 : (1 : ℝ) + -M.ε = 1 - M.ε := by ring
        have e2 : (m : ℝ) * -M.ε = -((m : ℝ) * M.ε) := by ring
        rw [e1, e2] at hp2
        linarith
      have h4 := mul_le_mul_of_nonneg_left h3 hε0
      constructor
      · nlinarith
      · nlinarith
    · have hnsub : ¬ ({z} ⊆ (I ∩ M.B) \ A) := fun h =>
        hzI (mem_inter.mp (mem_sdiff.mp (h (mem_singleton_self z))).1).1
      rw [if_neg hnsub, if_neg hzI]
      simp
  constructor
  · rw [hdiff]
    refine sum_nonneg fun I hI => ?_
    by_cases h0 : M.postLaw A k I = 0
    · simp [h0]
    · exact mul_nonneg (postLaw_nonneg hM A k I) (hterm I hI h0).1
  · rw [hdiff]
    unfold postMean postE
    rw [mul_sum, sum_mul]
    refine sum_le_sum fun I hI => ?_
    by_cases h0 : M.postLaw A k I = 0
    · simp [h0]
    · have := (hterm I hI h0).2
      have hp := postLaw_nonneg hM A k I
      calc M.postLaw A k I * (M.ε * occ z I - M.stepW I A {z})
          ≤ M.postLaw A k I * (occ z I * (M.ε * ((M.S.card : ℝ) * M.ε))) :=
            mul_le_mul_of_nonneg_left this hp
        _ = M.ε * (M.postLaw A k I * occ z I) * ((M.S.card : ℝ) * M.ε) := by ring

/-- **QEXP (target): the one-step quadratic variation.** For an independent `A ⊆ S` and
`2|S|ε ≤ 1`, with `C = C_k`, `p = p_k` (terms with `p(z) = 0` vanish):
`|Q_k(x,y) − ε ∑_{z ∈ B} C(x,z) C(z,y)/p(z)| ≤ 16 |S| Π_k ε²`.

Source: `G1-clocks.md` §6 item 4, "`Q_k = ε C_k P_k^{−1} C_k + O_n(ε²)`"; `clocks.md` §4, "The
predictable drift of `Y_t` is `−R_tR_tᵀ`, since the occupancy martingale has jump `C_t(·,z)/p_t(z)` at
an announcement of rate `p_t(z)`". -/
theorem quadVar_expansion (hM : M.Valid) {A : Finset V} (hA : A ∈ indepSets M.G M.S)
    (hεn : 2 * (M.S.card : ℝ) * M.ε ≤ 1) (k : ℕ) (x y : V) :
    |M.quadVar A k x y -
        M.ε * ∑ z ∈ M.B, M.postCov A k x z * M.postCov A k z y / M.postMean A k z| ≤
      16 * (M.S.card : ℝ) * M.unannOcc A k * M.ε ^ 2 := by
  have hε0 := hM.eps_nonneg
  set n : ℝ := (M.S.card : ℝ) with hn
  set P := M.unannOcc A k with hP
  set m := M.postMean A k with hm
  set w := M.transProb A k with hw
  set Δ : Finset V → V → ℝ := fun N u => M.postMean (A ∪ N) (k + 1) u - m u with hΔ
  set F : Finset V → ℝ := fun N => w N * (Δ N x * Δ N y) with hF
  have hQ : M.quadVar A k x y = ∑ N ∈ M.B.powerset, F N := rfl
  have hPn : P ≤ n := unannOcc_le_card hM hA k
  have hP0 : 0 ≤ P := sum_nonneg fun z _ => (postMean_mem_Icc hM hA k z).1
  have hw0 : ∀ N, 0 ≤ w N := transProb_nonneg hM A k
  have hw1 : ∀ N ∈ M.B.powerset, w N ≤ 1 := fun N hN => by
    rw [← sum_transProb hM hA k]
    exact single_le_sum (f := w) (fun N _ => hw0 N) hN
  have hm01 := postMean_mem_Icc hM hA k
  -- |Δ N u| ≤ 1 where the weight is nonzero
  have hΔ1 : ∀ N, w N ≠ 0 → ∀ u, |Δ N u| ≤ 1 := by
    intro N hN u
    rw [hw, transProb_eq_transCl hM hA] at hN
    unfold transCl at hN
    split_ifs at hN with hv
    · have hNm : N ∈ indepSets M.G (M.avail A) :=
        mem_indepSets.mpr ⟨fun u hu => (mem_inter.mp (hv.1 hu)).2, hv.2⟩
      have h1 := postMean_mem_Icc hM (union_mem_indep hA hNm) (k + 1) u
      have h2 := hm01 u
      rw [abs_le]; constructor <;> simp only [hΔ] <;> linarith [h1.1, h1.2, h2.1, h2.2]
    · exact absurd rfl hN
  -- decomposition by `|N|`
  have hsplit : ∑ N ∈ M.B.powerset, F N =
      F ∅ + ∑ z ∈ M.B, F {z} + ∑ N ∈ M.B.powerset, (if 2 ≤ N.card then F N else 0) := by
    have hpt : ∀ N ∈ M.B.powerset, F N = (if N.card = 0 then F N else 0) +
        (if N.card = 1 then F N else 0) + (if 2 ≤ N.card then F N else 0) := by
      intro N _
      rcases Nat.lt_or_ge N.card 2 with h | h
      · have : N.card = 0 ∨ N.card = 1 := by omega
        rcases this with h0 | h1
        · simp [h0]
        · simp [h1]
      · rw [if_neg (by omega), if_neg (by omega), if_pos h]; ring
    rw [sum_congr rfl hpt, sum_add_distrib, sum_add_distrib]
    congr 2
    · rw [← sum_filter]
      have : M.B.powerset.filter (fun N => N.card = 0) = {∅} := by
        ext N
        simp only [mem_filter, mem_powerset, card_eq_zero, mem_singleton]
        constructor
        · exact fun h => h.2
        · intro h; subst h; exact ⟨empty_subset _, rfl⟩
      rw [this, sum_singleton]
    · rw [← sum_filter, ← powersetCard_eq_filter, powersetCard_one, sum_map]
      rfl
  -- (a) the empty announcement
  have ha : |F ∅| ≤ 4 * n * P * M.ε ^ 2 := by
    have hd : ∀ u, |Δ ∅ u| ≤ 2 * M.ε * P := by
      intro u
      have := postMean_succ_sub_le hM hA hεn k u
      simpa [hΔ, union_empty] using this
    have h1 : |F ∅| ≤ 1 * ((2 * M.ε * P) * (2 * M.ε * P)) := by
      simp only [hF, abs_mul, abs_of_nonneg (hw0 ∅)]
      apply mul_le_mul (hw1 ∅ (empty_mem_powerset _)) _ (by positivity) zero_le_one
      exact mul_le_mul (hd x) (hd y) (abs_nonneg _) (by positivity)
    have h2 : 4 * M.ε ^ 2 * (P * P) ≤ 4 * M.ε ^ 2 * (n * P) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hPn hP0) (by positivity)
    nlinarith
  -- (b) single announcements
  set main : V → ℝ := fun z => M.ε * (M.postCov A k x z * M.postCov A k z y / m z) with hmain
  have hb : ∀ z ∈ M.B, |F {z} - main z| ≤
      5 * n * M.ε ^ 2 * (if z ∈ A then 0 else m z) := by
    intro z hzB
    by_cases hzA : z ∈ A
    · have hwz : w {z} = 0 := by
        by_contra hne
        have hd := disjoint_of_transProb_ne_zero hne
        exact (disjoint_left.mp hd hzA) (mem_singleton_self z)
      have hc : M.postCov A k x z = 0 := postCov_of_mem hM hA k hzA x
      simp [hF, hmain, hwz, hc, hzA]
    rw [if_neg hzA]
    have hsb := transProb_single_bounds hM A k hzB hzA
    by_cases hp0 : m z = 0
    · have hwz : w {z} = 0 := by
        have := hw0 {z}; simp only [hm] at hp0; rw [hp0] at hsb; linarith [hsb.1]
      simp [hF, hmain, hwz, hp0]
    have hp : 0 < m z := lt_of_le_of_ne (hm01 z).1 (Ne.symm hp0)
    set c : V → ℝ := fun u => M.postCov A k u z / m z with hc
    have hcsymm : M.postCov A k z y = M.postCov A k y z := by
      unfold postCov
      have e : (fun I => occ z I * occ y I) = (fun I => occ y I * occ z I) := by
        funext I; ring
      rw [e]; ring
    have hmain' : main z = M.ε * m z * (c x * c y) := by
      simp only [hmain, hc, hcsymm]; field_simp
    have hzav := mem_avail_of_postMean_pos hM k hzA hp
    have hA' := insert_mem_indep hA hzav
    have hc1 : ∀ u, |c u| ≤ 1 := by
      intro u
      have e : c u = M.postMean (insert z A) k u - m u := by
        simp only [hc]
        rw [postCov_eq_mul_jump hM hA k hzA u, ← hm]
        field_simp
      rw [e, abs_le]
      have h1 := postMean_mem_Icc hM hA' k u
      have h2 := hm01 u
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have hΔz1 : ∀ u, |Δ {z} u| ≤ 1 := by
      intro u
      have hAz : A ∪ {z} = insert z A := by rw [union_comm, ← insert_eq]
      have h1 := postMean_mem_Icc hM hA' (k + 1) u
      have h2 := hm01 u
      rw [abs_le]; simp only [hΔ, hAz]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have hJ : ∀ u, |Δ {z} u - c u| ≤ 2 * n * M.ε := fun u => jump_expansion hM hA hεn k hzA hp u
    have hwdiff : |w {z} - M.ε * m z| ≤ M.ε * m z * (n * M.ε) := by
      rw [abs_sub_comm, abs_of_nonneg hsb.1]; exact hsb.2
    have hprod : |Δ {z} x * Δ {z} y - c x * c y| ≤ 4 * n * M.ε := by
      have e : Δ {z} x * Δ {z} y - c x * c y =
          (Δ {z} x - c x) * Δ {z} y + c x * (Δ {z} y - c y) := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have t1 : |Δ {z} x - c x| * |Δ {z} y| ≤ 2 * n * M.ε * 1 :=
        mul_le_mul (hJ x) (hΔz1 y) (abs_nonneg _) (by positivity)
      have t2 : |c x| * |Δ {z} y - c y| ≤ 1 * (2 * n * M.ε) :=
        mul_le_mul (hc1 x) (hJ y) (abs_nonneg _) zero_le_one
      linarith
    have e : F {z} - main z = (w {z} - M.ε * m z) * (Δ {z} x * Δ {z} y) +
        M.ε * m z * (Δ {z} x * Δ {z} y - c x * c y) := by
      rw [hmain']; simp only [hF]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (w {z} - M.ε * m z), abs_mul (M.ε * m z),
      abs_of_nonneg (by positivity : 0 ≤ M.ε * m z)]
    have hΔΔ : |Δ {z} x * Δ {z} y| ≤ 1 := by
      rw [abs_mul]; nlinarith [hΔz1 x, hΔz1 y, abs_nonneg (Δ {z} x), abs_nonneg (Δ {z} y)]
    have t1 : |w {z} - M.ε * m z| * |Δ {z} x * Δ {z} y| ≤ M.ε * m z * (n * M.ε) * 1 :=
      mul_le_mul hwdiff hΔΔ (abs_nonneg _) (by positivity)
    have t2 : M.ε * m z * |Δ {z} x * Δ {z} y - c x * c y| ≤ M.ε * m z * (4 * n * M.ε) :=
      mul_le_mul_of_nonneg_left hprod (by positivity)
    nlinarith
  have hbsum : ∑ z ∈ M.B, (if z ∈ A then 0 else m z) = P := by
    rw [hP]; unfold unannOcc
    rw [sum_ite, sum_const_zero, zero_add, sdiff_eq_filter]
  -- (c) two or more announcements
  have hc : |∑ N ∈ M.B.powerset, (if 2 ≤ N.card then F N else 0)| ≤ M.ε ^ 2 * n * P := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h2 := announce_two_le hM hA k
    rw [← hw] at h2
    refine le_trans (sum_le_sum fun N _ => ?_) h2
    by_cases h2N : 2 ≤ N.card
    · rw [if_pos h2N, if_pos h2N]
      by_cases hw' : w N = 0
      · simp only [hF, hw', zero_mul, abs_zero, le_refl]
      · simp only [hF, abs_mul, abs_of_nonneg (hw0 N)]
        have : |Δ N x| * |Δ N y| ≤ 1 := by
          nlinarith [hΔ1 N hw' x, hΔ1 N hw' y, abs_nonneg (Δ N x), abs_nonneg (Δ N y)]
        nlinarith [hw0 N]
    · rw [if_neg h2N, if_neg h2N, abs_zero]
  -- assemble
  have hmain_sum : M.ε * ∑ z ∈ M.B, M.postCov A k x z * M.postCov A k z y / M.postMean A k z =
      ∑ z ∈ M.B, main z := by
    rw [mul_sum]
  rw [hQ, hmain_sum, hsplit]
  have e : F ∅ + ∑ z ∈ M.B, F {z} + ∑ N ∈ M.B.powerset, (if 2 ≤ N.card then F N else 0) -
      ∑ z ∈ M.B, main z = F ∅ + ∑ z ∈ M.B, (F {z} - main z) +
        ∑ N ∈ M.B.powerset, (if 2 ≤ N.card then F N else 0) := by
    rw [sum_sub_distrib]; ring
  rw [e]
  have hbs : |∑ z ∈ M.B, (F {z} - main z)| ≤ 5 * n * M.ε ^ 2 * P := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ z ∈ M.B, |F {z} - main z| ≤ ∑ z ∈ M.B, 5 * n * M.ε ^ 2 * (if z ∈ A then 0 else m z) :=
          sum_le_sum hb
      _ = 5 * n * M.ε ^ 2 * P := by rw [← mul_sum, hbsum]
  have htri := abs_add_le (F ∅ + ∑ z ∈ M.B, (F {z} - main z))
    (∑ N ∈ M.B.powerset, (if 2 ≤ N.card then F N else 0))
  have htri2 := abs_add_le (F ∅) (∑ z ∈ M.B, (F {z} - main z))
  have hnP : 0 ≤ n * P * M.ε ^ 2 := by positivity
  nlinarith

/-- **COUNT (target): the announcement count.** `ε ∑_{k<K} E[Π_k] = E|A_K|`.

Source: `G1-clocks.md` §6 item 6 ("Summed over `K = ⌈δ/ε⌉` steps, the remainders total `O_n(ε)`");
this is the bookkeeping that makes the `Π_k`-proportional remainders summable over all `K`. -/
theorem announce_count (hM : M.Valid) (K : ℕ) :
    M.ε * ∑ k ∈ range K, ∑ r ∈ M.recs k, M.recordProb r * M.unannOcc (annSet r) k =
      ∑ r ∈ M.recs K, M.recordProb r * ((annSet r).card : ℝ) := by
  induction K with
  | zero => simp [ClockData.recs, annSet]
  | succ K ih =>
    rw [sum_range_succ, mul_add, ih, sum_recs_succ hM K, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    by_cases h0 : M.recordProb r = 0
    · simp [h0]
    · have hA := (annSet_valid hM h0).1
      have e : ∀ N ∈ M.B.powerset, M.transProb (annSet r) K N * ((annSet (N :: r)).card : ℝ) =
          M.transProb (annSet r) K N * ((annSet r).card : ℝ) +
            M.transProb (annSet r) K N * (N.card : ℝ) := by
        intro N _
        by_cases ht : M.transProb (annSet r) K N = 0
        · simp [ht]
        · have hd := disjoint_of_transProb_ne_zero ht
          simp only [annSet]
          rw [card_union_of_disjoint hd, Nat.cast_add]
          ring
      rw [sum_congr rfl e, sum_add_distrib, ← sum_mul, sum_transProb hM hA K,
        sum_transProb_card hM]
      ring

/-- `E|A_K| ≤ |B ∩ S|`. -/
theorem expected_ann_le (hM : M.Valid) (K : ℕ) :
    ∑ r ∈ M.recs K, M.recordProb r * ((annSet r).card : ℝ) ≤ ((M.B ∩ M.S).card : ℝ) := by
  calc ∑ r ∈ M.recs K, M.recordProb r * ((annSet r).card : ℝ)
      ≤ ∑ r ∈ M.recs K, M.recordProb r * ((M.B ∩ M.S).card : ℝ) := by
        refine sum_le_sum fun r _ => ?_
        by_cases h0 : M.recordProb r = 0
        · simp [h0]
        · apply mul_le_mul_of_nonneg_left _ (recordProb_nonneg hM r)
          obtain ⟨hA, hAB⟩ := annSet_valid hM h0
          have hAS := (mem_indepSets.mp hA).1
          exact_mod_cast card_le_card (subset_inter hAB hAS)
    _ = ((M.B ∩ M.S).card : ℝ) := by rw [← sum_mul, sum_recordProb hM, one_mul]

end ClockData

end CritFPTAS.SCClock
