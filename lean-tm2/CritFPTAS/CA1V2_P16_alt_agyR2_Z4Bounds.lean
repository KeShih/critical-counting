import CritFPTAS.CA1V2_P16_alt_agyR2_Z4Linear

/-!
# CA-1 v2, P16 (`altAgyR2`). Linear-in-energy `(Z4)` bounds for `z4bA`, `z4Q`, and `.fore` `.z4` rows

Builds on `Z4Core`, `Z4Disk`, and `Z4Linear` (at `D0`'s exact `Lblk = D0.len` and
`bblk = ConcreteCA1.L.bblkT`, on ALL of `dom L₀`) to establish:
1. Exact `routeE`/`unionLen`/`unionLenFrom` prefix-intersection arithmetic.
2. **`z4bA_norm_and_diff_le`**: single-block transfer norm `≤ d^{-(1 - dec/2) Lblk}` and
   linear-in-`unionLenFrom` difference `‖z4bA - bA‖ ≤ 1728 * s₀ * ∑_{y ∈ S, v <+: y} d^{-(1-dec) e_v(v++s, y)}`.
3. **`z4Q_norm_and_diff_le`**: multi-block chain transfer norm `≤ d^{-(1 - dec/2) |a|}` and
   linear-in-`unionLen` difference `‖z4Q - k3Q‖ ≤ 3456 * s₀ * ∑_{y ∈ S} d^{-(1-dec) |a ∪ y|}`.
4. **`unitChange_fore_linear_le` & `entryTotal_fore_z4_linear_le`**: exact linear-in-`energy`
   `(Z4)` bound for `.fore` `.z4` readers on `dom L₀` (dissolving the `√energy` / `d^L`
   limitation of `Rows.z4DO_f_energy_le` unconditionally).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.altAgyR2

open Finset AH ReadoutAsm CA2 SC.Phi SC.Proj SCShort
open Probe2Layout Probe2Layout.PTree

set_option maxHeartbeats 600000
set_option maxRecDepth 2048

/-! ## 1. `routeE`, `unionLen`, `unionLenFrom`, and geometric `dpow` helpers -/

section RouteUnion

variable {n : ℕ}

lemma mem_routeE_iff (z p : Pos n) : p ∈ routeE z ↔ 1 ≤ p.length ∧ p <+: z := by
  unfold routeE
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    refine ⟨?_, List.take_prefix (k + 1) z⟩
    rw [List.length_take, min_eq_left (by omega)]
    omega
  · rintro ⟨h1, hpre⟩
    have hle : p.length ≤ z.length := hpre.length_le
    refine ⟨p.length - 1, by omega, ?_⟩
    rw [Nat.sub_add_cancel h1]
    exact (List.prefix_iff_eq_take.mp hpre).symm

lemma routeE_card (z : Pos n) : (routeE z).card = z.length := by
  unfold routeE
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb heq
  have ha' := Finset.mem_range.mp ha
  have hb' := Finset.mem_range.mp hb
  have hlen := congrArg List.length heq
  rw [List.length_take, List.length_take, min_eq_left (by omega), min_eq_left (by omega)] at hlen
  omega

lemma unionLen_pair_eq (a b : Pos n) :
    unionLen [a, b] + (routeE a ∩ routeE b).card = a.length + b.length := by
  have hun : unionLen [a, b] = (routeE a ∪ routeE b).card := by
    simp [unionLen]
  rw [hun, Finset.card_union_add_card_inter, routeE_card, routeE_card]

lemma take_prefix_iff_le_inter (a b : Pos n) {k : ℕ} (hk : k ≤ a.length) :
    a.take k <+: b ↔ k ≤ (routeE a ∩ routeE b).card := by
  constructor
  · intro hpre
    let S : Finset (Pos n) := (Finset.range k).image fun j => a.take (j + 1)
    have hsub : S ⊆ routeE a ∩ routeE b := by
      intro p hp
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
      have hj' := Finset.mem_range.mp hj
      rw [Finset.mem_inter, mem_routeE_iff, mem_routeE_iff]
      have hlen : (a.take (j + 1)).length = j + 1 := by
        rw [List.length_take, min_eq_left (by omega)]
      refine ⟨⟨by omega, List.take_prefix _ _⟩, ⟨by omega, ?_⟩⟩
      have h1 : a.take (j + 1) <+: a.take k := by
        rw [show a.take (j + 1) = (a.take k).take (j + 1) by rw [List.take_take, min_eq_left (by omega)]]
        exact List.take_prefix _ _
      exact h1.trans hpre
    have hcard : S.card = k := by
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro i hi j hj heq
      have hi' := Finset.mem_range.mp hi
      have hj' := Finset.mem_range.mp hj
      have hlen := congrArg List.length heq
      rw [List.length_take, List.length_take, min_eq_left (by omega), min_eq_left (by omega)] at hlen
      omega
    exact hcard ▸ Finset.card_le_card hsub
  · intro hle
    by_cases hk0 : k = 0
    · subst hk0; simp
    · -- Every element of `routeE a ∩ routeE b` has length `1..maxLen`; since there are `≥ k`
      -- elements with distinct lengths `≥ 1`, at least one has length `≥ k`.
      have hex : ∃ p ∈ routeE a ∩ routeE b, k ≤ p.length := by
        by_contra hnone
        push Not at hnone
        have hinj : Set.InjOn List.length ((routeE a ∩ routeE b : Finset (Pos n)) : Set (Pos n)) := by
          intro p hp q hq hlen
          have hpa := ((mem_routeE_iff a p).mp (Finset.mem_inter.mp hp).1).2
          have hqa := ((mem_routeE_iff a q).mp (Finset.mem_inter.mp hq).1).2
          rw [List.prefix_iff_eq_take.mp hpa, List.prefix_iff_eq_take.mp hqa, hlen]
        have himg : (routeE a ∩ routeE b).image List.length ⊆ Finset.Ico 1 k := by
          intro l hl
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hl
          exact Finset.mem_Ico.mpr ⟨((mem_routeE_iff a p).mp (Finset.mem_inter.mp hp).1).1, hnone p hp⟩
        have hle' := (Finset.card_image_of_injOn hinj).symm.trans_le
          ((Finset.card_le_card himg).trans (by rw [Nat.card_Ico]))
        omega
      obtain ⟨p, hp, hkp⟩ := hex
      have hpa := ((mem_routeE_iff a p).mp (Finset.mem_inter.mp hp).1).2
      have hpb := ((mem_routeE_iff b p).mp (Finset.mem_inter.mp hp).2).2
      have h1 : a.take k = p.take k := by
        rw [List.prefix_iff_eq_take.mp hpa, List.take_take, min_eq_left hkp]
      rw [h1]
      exact (List.take_prefix k p).trans hpb

lemma inter_card_le_left (a b : Pos n) : (routeE a ∩ routeE b).card ≤ a.length :=
  (Finset.card_le_card Finset.inter_subset_left).trans (routeE_card a).le

lemma inter_card_le_right (a b : Pos n) : (routeE a ∩ routeE b).card ≤ b.length :=
  (Finset.card_le_card Finset.inter_subset_right).trans (routeE_card b).le

lemma unionLenFrom_pair_drop (v s y : Pos n) :
    unionLenFrom v [v ++ s, y] = unionLen [s, y.drop v.length] := by
  simp [unionLenFrom]

lemma dpow_add_eq (x y : ℝ) : dpow n (x + y) = dpow n x * dpow n y := by
  unfold dpow
  have hd0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [← Real.rpow_add hd0]
  congr 1; ring

lemma dpow_mono_le (hd : 2 ≤ n + 1) {x y : ℝ} (hxy : x ≤ y) : dpow n y ≤ dpow n x := by
  unfold dpow
  have hd1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
  exact Real.rpow_le_rpow_of_exponent_le hd1 (by linarith only [hxy])

lemma dpow_nat_mul_eq (x : ℝ) (k : ℕ) : dpow n ((k : ℝ) * x) = dpow n x ^ k := by
  unfold dpow
  have hd0 : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul hd0]
  congr 1; ring

end RouteUnion

/-! ## 2. Block-level and chain-level `(Z4)` bounds on `dom L₀` -/

section Z4BlockChain

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
local notation "L₀" => (plan hd Q ε h)
local notation "s₀" => (D0.small hd ε)
local notation "Lblk" => (D0.len d (D0.small hd ε))
local notation "bblk" => (ConcreteCA1.L.bblkT d (D0.small hd ε))
local notation "dec" => (D8.decay L₀)

/-- Helper: `dec ≤ 1 / 64` and `d^{-(1 - dec)} ≤ 2 / 3`, so geometric sums in `d^{-(1-dec)}`
are bounded by `3`. -/
lemma dpow_one_sub_dec_le : dpow (d - 1) (1 - dec) ≤ 2 / 3 := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith only [hd2]
  have hcast : d - 1 + 1 = d := by omega
  have hlog : 0 < Real.log d := ConcreteCA1.L.log_pos_of_two_le hd
  have hbeta : D0.beta hd ε ≤ 1 / 64 := by
    have h1 : D0.beta hd ε ≤ D0.early hd ε := min_le_left _ _
    have h4 : D0.early hd ε ≤ (1 - CritFPTAS.thetaW d * Real.sqrt d) / 64 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have h5 : 0 ≤ CritFPTAS.thetaW d * Real.sqrt d :=
      mul_nonneg (CritFPTAS.thetaW_pos hd).le (Real.sqrt_nonneg _)
    linarith only [h1, h4, h5]
  have hdp : dpow (d - 1) (1 - dec) = (d : ℝ)⁻¹ * Real.exp (D0.beta hd ε / 4) := by
    unfold dpow D8.decay
    rw [hcast, Real.rpow_def_of_pos hd0]
    have hexp : Real.log d * -(1 - (L₀).beta / (4 * Real.log d)) =
        -(Real.log d) + D0.beta hd ε / 4 := by
      change Real.log d * -(1 - D0.beta hd ε / (4 * Real.log d)) = -(Real.log d) + D0.beta hd ε / 4
      field_simp [hlog.ne']; ring
    rw [hexp, Real.exp_add, Real.exp_neg, Real.exp_log hd0]
  rw [hdp]
  have hinv : (d : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div, one_div_le_one_div hd0 (by norm_num)]; exact hd2
  have hexp_le : Real.exp (D0.beta hd ε / 4) ≤ 4 / 3 := by
    have h1 := Real.add_one_le_exp (-(D0.beta hd ε / 4))
    have hpos : (0 : ℝ) < 1 - D0.beta hd ε / 4 := by linarith only [hbeta]
    have h2 : Real.exp (D0.beta hd ε / 4) = (Real.exp (-(D0.beta hd ε / 4)))⁻¹ := by
      rw [Real.exp_neg, inv_inv]
    rw [h2]
    have h3 : (Real.exp (-(D0.beta hd ε / 4)))⁻¹ ≤ (1 - D0.beta hd ε / 4)⁻¹ :=
      inv_anti₀ hpos (by linarith only [h1])
    have h4 : (1 - D0.beta hd ε / 4)⁻¹ ≤ 4 / 3 := by
      rw [inv_eq_one_div, div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 3)]
      linarith only [hbeta]
    exact h3.trans h4
  calc (d : ℝ)⁻¹ * Real.exp (D0.beta hd ε / 4)
      ≤ (1 / 2) * (4 / 3) := mul_le_mul hinv hexp_le (Real.exp_pos _).le (by norm_num)
    _ = 2 / 3 := by norm_num

lemma dpow_one_sub_rate_le {lam : ℝ} (hlam : lam ≤ dec) :
    dpow (d - 1) (1 - lam) ≤ 2 / 3 :=
  (dpow_mono_le (by omega) (by linarith only [hlam])).trans (dpow_one_sub_dec_le hd Q ε h)

lemma geom_dpow_one_sub_rate_le {lam : ℝ} (hlam : lam ≤ dec) (M : ℕ) :
    ∑ j ∈ range M, dpow (d - 1) ((1 - lam) * (j : ℝ)) ≤ 3 := by
  set q := dpow (d - 1) (1 - lam)
  have hq0 : 0 ≤ q := SC.Proj.dpow_nonneg _ _
  have hq_le : q ≤ 2 / 3 := dpow_one_sub_rate_le hd Q ε h hlam
  have hterm : ∀ j : ℕ, dpow (d - 1) ((1 - lam) * (j : ℝ)) = q ^ j := fun j => by
    rw [mul_comm, dpow_nat_mul_eq]
  simp_rw [hterm]
  have h1q : 0 < 1 - q := by linarith only [hq_le]
  have hsum : ∑ j ∈ range M, q ^ j = (1 - q ^ M) / (1 - q) := by
    rw [geom_sum_eq (by linarith only [hq_le])]
    field_simp [show q - 1 ≠ 0 by linarith only [hq_le], h1q.ne']; ring
  rw [hsum, div_le_iff₀ h1q]
  have hqM : 0 ≤ q ^ M := pow_nonneg hq0 M
  linarith only [hq_le, hqM]

lemma geom_dpow_one_sub_dec_le (M : ℕ) :
    ∑ j ∈ range M, dpow (d - 1) ((1 - dec) * (j : ℝ)) ≤ 3 :=
  geom_dpow_one_sub_rate_le hd Q ε h le_rfl M

include hd in
/-- Child-sum contraction of `P8.energy`: `∑ i : Fin d, energy lam S (u ++ [i]) ≤ d * energy lam S u`. -/
lemma sum_children_energy_le_of_rate {lam : ℝ} (hlam0 : 0 ≤ lam)
    (S : Finset (Pos (d - 1))) (u : Pos (d - 1)) :
    ∑ i : Fin (d - 1 + 1), P8.energy lam S (u ++ [i]) ≤ (d : ℝ) * P8.energy lam S u := by
  have hcast : d - 1 + 1 = d := by omega
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith only [hd2]
  unfold P8.energy
  simp only [hcast]
  have hswap :
      (∑ i : Fin (d - 1 + 1), ∑ y ∈ S.filter (u ++ [i] <+: ·),
        (d : ℝ) ^ (-(1 - lam) * ((y.length - (u ++ [i]).length : ℕ) : ℝ))) =
      ∑ y ∈ S.filter (u <+: ·), ∑ i : Fin (d - 1 + 1),
        if u ++ [i] <+: y then (d : ℝ) ^ (-(1 - lam) * ((y.length - (u.length + 1) : ℕ) : ℝ))
        else 0 := by
    trans ∑ i : Fin (d - 1 + 1), ∑ y ∈ S.filter (u <+: ·),
        if u ++ [i] <+: y then (d : ℝ) ^ (-(1 - lam) * ((y.length - (u.length + 1) : ℕ) : ℝ))
        else 0
    · refine sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_filter]
      refine sum_congr ?_ fun y _ => by simp
      ext y
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨hy, hip⟩ => ⟨⟨hy, (List.prefix_append u [i]).trans hip⟩, hip⟩,
        fun ⟨⟨hy, _⟩, hip⟩ => ⟨hy, hip⟩⟩
    · exact Finset.sum_comm
  rw [hswap, Finset.mul_sum]
  refine sum_le_sum fun y hy => ?_
  have huy : u <+: y := (Finset.mem_filter.mp hy).2
  by_cases hlen : u.length < y.length
  · let i0 : Fin (d - 1 + 1) := y[u.length]'hlen
    have huniq : ∀ i : Fin (d - 1 + 1), u ++ [i] <+: y → i = i0 := by
      intro i hip
      obtain ⟨rest, hrest⟩ := hip
      have hget : y[u.length]'hlen = (u ++ [i] ++ rest)[u.length]'(by rw [hrest]; exact hlen) := by
        simp [hrest]
      simpa [i0, List.append_assoc] using hget.symm
    have hle1 : (∑ i : Fin (d - 1 + 1),
        if u ++ [i] <+: y then (d : ℝ) ^ (-(1 - lam) * ((y.length - (u.length + 1) : ℕ) : ℝ))
        else 0) ≤ (d : ℝ) ^ (-(1 - lam) * ((y.length - (u.length + 1) : ℕ) : ℝ)) := by
      rw [Finset.sum_eq_single i0]
      · split_ifs <;> [exact le_rfl; positivity]
      · intro i _ hne; rw [if_neg fun hip => hne (huniq i hip)]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    refine hle1.trans ?_
    have hsub : ((y.length - u.length : ℕ) : ℝ) = ((y.length - (u.length + 1) : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : y.length - u.length = y.length - (u.length + 1) + 1)
    have hpow : (d : ℝ) * (d : ℝ) ^ (-(1 - lam) * ((y.length - u.length : ℕ) : ℝ)) =
        (d : ℝ) ^ lam * (d : ℝ) ^ (-(1 - lam) * ((y.length - (u.length + 1) : ℕ) : ℝ)) := by
      rw [hsub]
      calc (d : ℝ) * (d : ℝ) ^ (-(1 - lam) * (((y.length - (u.length + 1) : ℕ) : ℝ) + 1))
          = (d : ℝ) ^ (1 : ℝ) * (d : ℝ) ^ (-(1 - lam) * ((y.length - (u.length + 1) : ℕ) : ℝ) + -(1 - lam)) := by
            rw [Real.rpow_one]; congr 2; ring
        _ = (d : ℝ) ^ (1 + (-(1 - lam) * ((y.length - (u.length + 1) : ℕ) : ℝ) + -(1 - lam))) := by
            rw [← Real.rpow_add hd0]
        _ = (d : ℝ) ^ (lam + -(1 - lam) * ((y.length - (u.length + 1) : ℕ) : ℝ)) := by
            congr 1; ring
        _ = (d : ℝ) ^ lam * (d : ℝ) ^ (-(1 - lam) * ((y.length - (u.length + 1) : ℕ) : ℝ)) :=
            Real.rpow_add hd0 _ _
    rw [hpow]
    have h1 : (1 : ℝ) ≤ (d : ℝ) ^ lam := Real.one_le_rpow (by linarith only [hd2]) hlam0
    exact le_mul_of_one_le_left (by positivity) h1
  · have hnone : ∀ i : Fin (d - 1 + 1), ¬ (u ++ [i] <+: y) := fun i hip => by
      have := hip.length_le; simp at this; omega
    simp only [hnone, ↓reduceIte, Finset.sum_const_zero]
    positivity

lemma sum_children_energy_le (S : Finset (Pos (d - 1))) (u : Pos (d - 1)) :
    ∑ i : Fin (d - 1 + 1), P8.energy dec S (u ++ [i]) ≤ (d : ℝ) * P8.energy dec S u := by
  have hdec0 : 0 ≤ dec := by
    unfold D8.decay
    exact div_nonneg (D0.beta_pos hd h).le (mul_nonneg (by norm_num) (ConcreteCA1.L.log_pos_of_two_le hd).le)
  exact sum_children_energy_le_of_rate hd hdec0 S u

/-- **Single-block `(Z4)` transfer norm and linear-in-`unionLenFrom` difference bound** on ALL of
`dom L₀` at any rate `lam ∈ (0, dec]` with `150 * s₀ ≤ lam * log d`. -/
theorem z4bA_norm_and_diff_le_of_rate {lam : ℝ} (hlam0 : 0 < lam) (hlam_le : lam ≤ dec)
    (h150 : 150 * s₀ ≤ lam * Real.log d)
    (T0 : PTree (d - 1)) (W θ : Pos (d - 1) → ℝ)
    (st : Pos (d - 1) → Bool) (ov : Option (Pos (d - 1) × ℝ))
    (σu : Bool) (σ : Pos (d - 1) → Bool)
    (hs : ∀ v, isRegOf Lblk bblk T0 (stoppedFn Lblk bblk T0 W θ) v = true →
      P8.energy dec (stopSet Lblk bblk T0 W θ) v ≤ 2)
    (hov : OvOK Lblk bblk T0 (stoppedFn Lblk bblk T0 W θ) ov)
    {w : ℂ} (hw : w ∈ dom L₀)
    (v s : Pos (d - 1)) (hv : isRegOf Lblk bblk T0 (stoppedFn Lblk bblk T0 W θ) v = true)
    (hact : P8.Active ov v) (hsLen : s.length = Lblk) :
    let f := stoppedFn Lblk bblk T0 W θ
    let S := stopSet Lblk bblk T0 W θ
    ‖z4bA Lblk bblk T0 f st ov σu σ w v s‖ ≤ dpow (d - 1) ((1 - lam / 2) * (Lblk : ℝ)) ∧
    ‖(bA Lblk (promAt T0 st) ov σu σ v s : ℂ)‖ ≤ dpow (d - 1) ((1 - lam / 2) * (Lblk : ℝ)) ∧
    ‖z4bA Lblk bblk T0 f st ov σu σ w v s - (bA Lblk (promAt T0 st) ov σu σ v s : ℂ)‖ ≤
      1728 * s₀ * ∑ y ∈ S.filter (v <+: ·),
        dpow (d - 1) ((1 - lam) * (unionLenFrom v [v ++ s, y] : ℝ)) := by
  dsimp only
  set f := stoppedFn Lblk bblk T0 W θ
  set S := stopSet Lblk bblk T0 W θ
  have hd' : 2 ≤ d - 1 + 1 := by omega
  have hcast : d - 1 + 1 = d := by omega
  have hcastR : ((d - 1 + 1 : ℕ) : ℝ) = (d : ℝ) := by exact_mod_cast hcast
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith only [hd2]
  have hs0_pos : 0 < s₀ := D0.small_pos hd h
  have h5s : 5 * s₀ ≤ 1 / 100 := five_small_le hd ε
  by_cases hpar : parS σu σ v = true
  · simp only [z4bA, bA, hpar, ↓reduceIte, Complex.ofReal_zero, sub_self, norm_zero]
    exact ⟨SC.Proj.dpow_nonneg _ _, SC.Proj.dpow_nonneg _ _,
      mul_nonneg (by positivity) (sum_nonneg fun _ _ => SC.Proj.dpow_nonneg _ _)⟩
  · simp only [z4bA, bA, hpar, Bool.false_eq_true, ↓reduceIte]
    have hz4 := (z4f_ball_and_linear_le_of_rate hd Q ε h hlam0 hlam_le h150
      T0 W θ st σ ov hs hov hw v hv hact).2.2
    let t₁ : Pos (d - 1) → ℂ := fun γ => z4f Lblk bblk T0 f st ov σ w (v ++ γ)
    let t₂ : Pos (d - 1) → ℂ := fun γ => (tf (promAt T0 st) σ ov (v ++ γ) : ℂ)
    have hball : ∀ k < Lblk,
        InBall (d - 1) (5 * s₀) (fullV (𝕜 := ℂ) (Lblk - k) (fun δ => t₁ (s.take k ++ δ))) ∧
        InBall (d - 1) (5 * s₀) (fullV (𝕜 := ℂ) (Lblk - k) (fun δ => t₂ (s.take k ++ δ))) ∧
        ∀ i : Fin (d - 1 + 1),
          InBall (d - 1) (5 * s₀) (fullV (𝕜 := ℂ) (Lblk - 1 - k) (fun δ => t₁ (s.take k ++ i :: δ))) ∧
          InBall (d - 1) (5 * s₀) (fullV (𝕜 := ℂ) (Lblk - 1 - k) (fun δ => t₂ (s.take k ++ i :: δ))) := by
      intro k hk
      have hlen1 : (s.take k).length + (Lblk - k) = Lblk := by
        rw [List.length_take, hsLen, min_eq_left hk.le]; omega
      obtain ⟨hb1, hb2, _⟩ := hz4 (Lblk - k) (s.take k) hlen1
      have hball_4to5 : ∀ z : ℂ, InBall (d - 1) (4 * s₀) z → InBall (d - 1) (5 * s₀) z := by
        intro z hz
        exact hz.trans (div_le_div_of_nonneg_right (by linarith only [hs0_pos]) (by positivity))
      refine ⟨by simpa [t₁, List.append_assoc] using hb1,
        by simpa [t₂, List.append_assoc] using hball_4to5 _ hb2, fun i => ?_⟩
      have hlen2 : (s.take k ++ [i]).length + (Lblk - 1 - k) = Lblk := by
        rw [List.length_append, List.length_take, List.length_singleton, hsLen, min_eq_left hk.le]
        omega
      obtain ⟨hb1i, hb2i, _⟩ := hz4 (Lblk - 1 - k) (s.take k ++ [i]) hlen2
      exact ⟨by simpa [t₁, List.append_assoc] using hb1i,
        by simpa [t₂, List.append_assoc] using hball_4to5 _ hb2i⟩
    obtain ⟨hnorm, hdiff⟩ := blkA_ball_bounds hd' (by linarith only [hs0_pos]) h5s Lblk t₁ t₂
      (fun γ => σ (v ++ γ)) s hsLen hball
    have hnorm2 := (blkA_ball_bounds hd' (by linarith only [hs0_pos]) h5s Lblk t₂ t₂
      (fun γ => σ (v ++ γ)) s hsLen (fun k hk =>
        ⟨(hball k hk).2.1, (hball k hk).2.1, fun i => ⟨((hball k hk).2.2 i).2, ((hball k hk).2.2 i).2⟩⟩)).1
    have hneut := blkA_neutral_le_dpow hd ε h (fun γ => σ (v ++ γ)) s hsLen
    have hrate := blkA_rate_le_of_rate hd ε h (lam := lam) (by linarith only [h150, hs0_pos]) Lblk
    have hblk_le : Real.exp (12 * (5 * s₀) * (Lblk : ℝ)) *
        |blkA (𝕜 := ℝ) Lblk (fun _ => pN (d - 1)) (fun γ => σ (v ++ γ)) s| ≤
        dpow (d - 1) ((1 - lam / 2) * (Lblk : ℝ)) :=
      (mul_le_mul_of_nonneg_left hneut (Real.exp_pos _).le).trans hrate
    have hcast_blkA : ((blkA (𝕜 := ℝ) Lblk (fun γ => tf (promAt T0 st) σ ov (v ++ γ))
        (fun γ => σ (v ++ γ)) s : ℝ) : ℂ) = blkA (𝕜 := ℂ) Lblk t₂ (fun γ => σ (v ++ γ)) s := by
      have hfv : ∀ (k : ℕ) (f' : Pos (d - 1) → ℝ),
          ((fullV (𝕜 := ℝ) k f' : ℝ) : ℂ) = fullV (𝕜 := ℂ) k (fun γ => (f' γ : ℂ)) := by
        intro k; induction k with
        | zero => intro f'; rfl
        | succ k ihk =>
          intro f'
          simp only [fullV, psiK, RCLike.ofReal_real_eq_id, id_eq]
          push_cast
          simp_rw [ihk]
          rfl
      have hbK : ∀ b : Bool, ((bK (𝕜 := ℝ) b : ℝ) : ℂ) = bK (𝕜 := ℂ) b := fun b => by
        cases b <;> simp [bK]
      have hgen : ∀ (r : ℕ) (g : Pos (d - 1) → ℝ) (τ : Pos (d - 1) → Bool) (u : Pos (d - 1)),
          ((blkA (𝕜 := ℝ) r g τ u : ℝ) : ℂ) = blkA (𝕜 := ℂ) r (fun γ => (g γ : ℂ)) τ u := by
        intro r
        induction r with
        | zero => intro _ _ u; simp only [blkA]; split_ifs <;> simp
        | succ r ihr =>
          intro g τ u
          cases u with
          | nil => simp [blkA]
          | cons j u' =>
            simp only [blkA, Complex.ofReal_mul, ihr]
            congr 1
            unfold k2F hK
            simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sub,
              Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_prod,
              hfv, hbK]
      exact hgen Lblk _ _ s
    rw [hcast_blkA]
    refine ⟨hnorm.trans hblk_le, hnorm2.trans hblk_le, ?_⟩
    have hsum_k :
        (∑ k ∈ range Lblk,
          (((d - 1 + 1 : ℕ) : ℝ) *
            ‖fullV (𝕜 := ℂ) (Lblk - k) (fun δ => t₁ (s.take k ++ δ)) -
              fullV (𝕜 := ℂ) (Lblk - k) (fun δ => t₂ (s.take k ++ δ))‖ +
          ∑ i : Fin (d - 1 + 1),
            ‖fullV (𝕜 := ℂ) (Lblk - 1 - k) (fun δ => t₁ (s.take k ++ i :: δ)) -
              fullV (𝕜 := ℂ) (Lblk - 1 - k) (fun δ => t₂ (s.take k ++ i :: δ))‖)) ≤
        18 * s₀ * ∑ k ∈ range Lblk, P8.energy lam S (v ++ s.take k) := by
      rw [Finset.mul_sum]
      refine sum_le_sum fun k hk => ?_
      have hkL : k < Lblk := Finset.mem_range.mp hk
      have hlen1 : (s.take k).length + (Lblk - k) = Lblk := by
        rw [List.length_take, hsLen, min_eq_left hkL.le]; omega
      have hd1 := (hz4 (Lblk - k) (s.take k) hlen1).2.2
      have hterm1 : ((d - 1 + 1 : ℕ) : ℝ) *
          ‖fullV (𝕜 := ℂ) (Lblk - k) (fun δ => t₁ (s.take k ++ δ)) -
            fullV (𝕜 := ℂ) (Lblk - k) (fun δ => t₂ (s.take k ++ δ))‖ ≤
          9 * s₀ * P8.energy lam S (v ++ s.take k) := by
        rw [hcastR]
        have h1 : ‖fullV (𝕜 := ℂ) (Lblk - k) (fun δ => t₁ (s.take k ++ δ)) -
            fullV (𝕜 := ℂ) (Lblk - k) (fun δ => t₂ (s.take k ++ δ))‖ ≤
            9 * s₀ / (d : ℝ) * P8.energy lam S (v ++ s.take k) := by
          simpa [t₁, t₂, List.append_assoc] using hd1
        calc (d : ℝ) * _ ≤ (d : ℝ) * (9 * s₀ / (d : ℝ) * P8.energy lam S (v ++ s.take k)) :=
              mul_le_mul_of_nonneg_left h1 hd0.le
          _ = 9 * s₀ * P8.energy lam S (v ++ s.take k) := by field_simp [hd0.ne']
      have hterm2 : (∑ i : Fin (d - 1 + 1),
          ‖fullV (𝕜 := ℂ) (Lblk - 1 - k) (fun δ => t₁ (s.take k ++ i :: δ)) -
            fullV (𝕜 := ℂ) (Lblk - 1 - k) (fun δ => t₂ (s.take k ++ i :: δ))‖) ≤
          9 * s₀ * P8.energy lam S (v ++ s.take k) := by
        have hle_i : ∀ i : Fin (d - 1 + 1),
            ‖fullV (𝕜 := ℂ) (Lblk - 1 - k) (fun δ => t₁ (s.take k ++ i :: δ)) -
              fullV (𝕜 := ℂ) (Lblk - 1 - k) (fun δ => t₂ (s.take k ++ i :: δ))‖ ≤
            9 * s₀ / (d : ℝ) * P8.energy lam S ((v ++ s.take k) ++ [i]) := fun i => by
          have hlen2 : (s.take k ++ [i]).length + (Lblk - 1 - k) = Lblk := by
            rw [List.length_append, List.length_take, List.length_singleton, hsLen, min_eq_left hkL.le]
            omega
          simpa [t₁, t₂, List.append_assoc] using (hz4 (Lblk - 1 - k) (s.take k ++ [i]) hlen2).2.2
        calc ∑ i : Fin (d - 1 + 1), _
            ≤ ∑ i : Fin (d - 1 + 1), (9 * s₀ / (d : ℝ) * P8.energy lam S ((v ++ s.take k) ++ [i])) :=
              sum_le_sum fun i _ => hle_i i
          _ = (9 * s₀ / (d : ℝ)) * ∑ i : Fin (d - 1 + 1), P8.energy lam S ((v ++ s.take k) ++ [i]) :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ (9 * s₀ / (d : ℝ)) * ((d : ℝ) * P8.energy lam S (v ++ s.take k)) :=
              mul_le_mul_of_nonneg_left (sum_children_energy_le_of_rate hd hlam0.le S (v ++ s.take k)) (by positivity)
          _ = 9 * s₀ * P8.energy lam S (v ++ s.take k) := by field_simp [hd0.ne']
      linarith only [hterm1, hterm2]
    have hdp_lam : dpow (d - 1) ((1 - lam / 2) * (Lblk : ℝ)) ≤
        dpow (d - 1) ((1 - lam) * (Lblk : ℝ)) :=
      dpow_mono_le hd' (by nlinarith only [hlam0, Nat.cast_nonneg (α := ℝ) Lblk])
    have hexch : dpow (d - 1) ((1 - lam) * (Lblk : ℝ)) *
        ∑ k ∈ range Lblk, P8.energy lam S (v ++ s.take k) ≤
        3 * ∑ y ∈ S.filter (v <+: ·),
          dpow (d - 1) ((1 - lam) * (unionLenFrom v [v ++ s, y] : ℝ)) := by
      have hrewrite :
          (∑ k ∈ range Lblk, P8.energy lam S (v ++ s.take k)) =
          ∑ y ∈ S.filter (v <+: ·), ∑ k ∈ range Lblk,
            if s.take k <+: y.drop v.length then
              dpow (d - 1) ((1 - lam) * (((y.drop v.length).length - k : ℕ) : ℝ))
            else 0 := by
        unfold P8.energy
        trans ∑ k ∈ range Lblk, ∑ y ∈ S.filter (v <+: ·),
            if s.take k <+: y.drop v.length then
              dpow (d - 1) ((1 - lam) * (((y.drop v.length).length - k : ℕ) : ℝ))
            else 0
        · refine sum_congr rfl fun k hk => ?_
          have hkL : k < Lblk := Finset.mem_range.mp hk
          rw [← Finset.sum_filter]
          refine sum_congr ?_ fun y hy => ?_
          · ext y
            simp only [Finset.mem_filter]
            constructor
            · intro ⟨hyS, hpre⟩
              have hvy : v <+: y := (List.prefix_append v (s.take k)).trans hpre
              refine ⟨⟨hyS, hvy⟩, ?_⟩
              obtain ⟨r, hr⟩ := hpre
              have hd_eq : y.drop v.length = s.take k ++ r := by
                rw [← hr, List.append_assoc, List.drop_left]
              exact ⟨r, hd_eq.symm⟩
            · intro ⟨⟨hyS, hvy⟩, hsp⟩
              refine ⟨hyS, ?_⟩
              obtain ⟨r, hr⟩ := hsp
              have htake : v ++ y.drop v.length = y := by
                obtain ⟨t, ht⟩ := hvy
                rw [← ht, List.drop_left]
              exact ⟨r, by rw [List.append_assoc, hr, htake]⟩
          · have hlen_take : (v ++ s.take k).length = v.length + k := by
              rw [List.length_append, List.length_take, hsLen, min_eq_left hkL.le]
            have hdrop_len : (y.drop v.length).length - k = y.length - (v ++ s.take k).length := by
              rw [List.length_drop, hlen_take]; omega
            unfold dpow
            rw [hdrop_len, neg_mul]
        · exact Finset.sum_comm
      rw [hrewrite, Finset.mul_sum, Finset.mul_sum]
      refine sum_le_sum fun y hy => ?_
      set y' := y.drop v.length
      set m0 := (routeE s ∩ routeE y').card
      have hm0_s : m0 ≤ Lblk := hsLen ▸ inter_card_le_left s y'
      have hm0_y : m0 ≤ y'.length := inter_card_le_right s y'
      have hun_eq : unionLenFrom v [v ++ s, y] = Lblk + y'.length - m0 := by
        rw [unionLenFrom_pair_drop]
        change unionLen [s, y'] = Lblk + y'.length - m0
        have h := unionLen_pair_eq s y'
        rw [hsLen] at h
        omega
      rw [Finset.mul_sum]
      have hterm_le : ∀ k ∈ range Lblk,
          dpow (d - 1) ((1 - lam) * (Lblk : ℝ)) *
            (if s.take k <+: y' then dpow (d - 1) ((1 - lam) * ((y'.length - k : ℕ) : ℝ)) else 0) ≤
          if k ≤ m0 then
            dpow (d - 1) ((1 - lam) * (unionLenFrom v [v ++ s, y] : ℝ)) *
              dpow (d - 1) ((1 - lam) * ((m0 - k : ℕ) : ℝ))
          else 0 := by
        intro k hk
        have hkL : k < Lblk := Finset.mem_range.mp hk
        have hiff := take_prefix_iff_le_inter (k := k) s y' (by rw [hsLen]; omega)
        by_cases hkm : k ≤ m0
        · rw [if_pos (hiff.mpr hkm), if_pos hkm, ← dpow_add_eq, ← dpow_add_eq]
          apply le_of_eq; congr 1
          have hadd : (Lblk : ℝ) + ((y'.length - k : ℕ) : ℝ) =
              (unionLenFrom v [v ++ s, y] : ℝ) + ((m0 - k : ℕ) : ℝ) := by
            exact_mod_cast (by omega : Lblk + (y'.length - k) = unionLenFrom v [v ++ s, y] + (m0 - k))
          rw [← mul_add, ← mul_add, hadd]
        · rw [if_neg (fun h => hkm (hiff.mp h)), if_neg hkm, mul_zero]
      have h1 : (∑ k ∈ range Lblk, dpow (d - 1) ((1 - lam) * (Lblk : ℝ)) *
            (if s.take k <+: y' then dpow (d - 1) ((1 - lam) * ((y'.length - k : ℕ) : ℝ)) else 0)) ≤
          dpow (d - 1) ((1 - lam) * (unionLenFrom v [v ++ s, y] : ℝ)) *
            ∑ k ∈ range (m0 + 1), dpow (d - 1) ((1 - lam) * ((m0 - k : ℕ) : ℝ)) := by
        calc _ ≤ ∑ k ∈ range Lblk, if k ≤ m0 then
              dpow (d - 1) ((1 - lam) * (unionLenFrom v [v ++ s, y] : ℝ)) *
                dpow (d - 1) ((1 - lam) * ((m0 - k : ℕ) : ℝ))
            else 0 := sum_le_sum hterm_le
          _ ≤ ∑ k ∈ range (m0 + 1),
              dpow (d - 1) ((1 - lam) * (unionLenFrom v [v ++ s, y] : ℝ)) *
                dpow (d - 1) ((1 - lam) * ((m0 - k : ℕ) : ℝ)) := by
            rw [← Finset.sum_filter]
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_)
              (fun _ _ _ => mul_nonneg (SC.Proj.dpow_nonneg _ _) (SC.Proj.dpow_nonneg _ _))
            exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hk).2; omega)
          _ = _ := (Finset.mul_sum _ _ _).symm
      have hrev : (∑ k ∈ range (m0 + 1), dpow (d - 1) ((1 - lam) * ((m0 - k : ℕ) : ℝ))) =
          ∑ j ∈ range (m0 + 1), dpow (d - 1) ((1 - lam) * (j : ℝ)) := by
        rw [← Finset.sum_range_reflect (fun j => dpow (d - 1) ((1 - lam) * (j : ℝ))) (m0 + 1)]
        refine sum_congr rfl fun k hk => ?_
        have := Finset.mem_range.mp hk
        rw [show m0 + 1 - 1 - k = m0 - k by omega]
      calc _ ≤ dpow (d - 1) ((1 - lam) * (unionLenFrom v [v ++ s, y] : ℝ)) *
              ∑ j ∈ range (m0 + 1), dpow (d - 1) ((1 - lam) * (j : ℝ)) := by rw [← hrev]; exact h1
        _ ≤ dpow (d - 1) ((1 - lam) * (unionLenFrom v [v ++ s, y] : ℝ)) * 3 :=
            mul_le_mul_of_nonneg_left (geom_dpow_one_sub_rate_le hd Q ε h hlam_le (m0 + 1))
              (SC.Proj.dpow_nonneg _ _)
        _ = 3 * dpow (d - 1) ((1 - lam) * (unionLenFrom v [v ++ s, y] : ℝ)) := mul_comm _ _
    calc ‖blkA (𝕜 := ℂ) Lblk t₁ (fun γ => σ (v ++ γ)) s -
            blkA (𝕜 := ℂ) Lblk t₂ (fun γ => σ (v ++ γ)) s‖
        ≤ 32 * (Real.exp (12 * (5 * s₀) * (Lblk : ℝ)) *
            |blkA (𝕜 := ℝ) Lblk (fun _ => pN (d - 1)) (fun γ => σ (v ++ γ)) s|) *
            (18 * s₀ * ∑ k ∈ range Lblk, P8.energy lam S (v ++ s.take k)) := by
          have h32 : 32 * Real.exp (12 * (5 * s₀) * (Lblk : ℝ)) *
              |blkA (𝕜 := ℝ) Lblk (fun _ => pN (d - 1)) (fun γ => σ (v ++ γ)) s| =
              32 * (Real.exp (12 * (5 * s₀) * (Lblk : ℝ)) *
                |blkA (𝕜 := ℝ) Lblk (fun _ => pN (d - 1)) (fun γ => σ (v ++ γ)) s|) := by ring
          rw [h32] at hdiff
          exact hdiff.trans (mul_le_mul_of_nonneg_left hsum_k (by positivity))
      _ ≤ 32 * dpow (d - 1) ((1 - lam) * (Lblk : ℝ)) *
            (18 * s₀ * ∑ k ∈ range Lblk, P8.energy lam S (v ++ s.take k)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hblk_le.trans hdp_lam) (by norm_num))
            (mul_nonneg (by positivity) (sum_nonneg fun _ _ => P8.energy_nn _ _ _))
      _ = 576 * s₀ * (dpow (d - 1) ((1 - lam) * (Lblk : ℝ)) *
            ∑ k ∈ range Lblk, P8.energy lam S (v ++ s.take k)) := by ring
      _ ≤ 576 * s₀ * (3 * ∑ y ∈ S.filter (v <+: ·),
            dpow (d - 1) ((1 - lam) * (unionLenFrom v [v ++ s, y] : ℝ))) :=
          mul_le_mul_of_nonneg_left hexch (by positivity)
      _ = 1728 * s₀ * ∑ y ∈ S.filter (v <+: ·),
            dpow (d - 1) ((1 - lam) * (unionLenFrom v [v ++ s, y] : ℝ)) := by ring

/-- Specialization of `z4bA_norm_and_diff_le_of_rate` at `lam = D8.decay L₀`. -/
theorem z4bA_norm_and_diff_le (T0 : PTree (d - 1)) (W θ : Pos (d - 1) → ℝ)
    (st : Pos (d - 1) → Bool) (ov : Option (Pos (d - 1) × ℝ))
    (σu : Bool) (σ : Pos (d - 1) → Bool)
    (hs : ∀ v, isRegOf Lblk bblk T0 (stoppedFn Lblk bblk T0 W θ) v = true →
      P8.energy dec (stopSet Lblk bblk T0 W θ) v ≤ 2)
    (hov : OvOK Lblk bblk T0 (stoppedFn Lblk bblk T0 W θ) ov)
    {w : ℂ} (hw : w ∈ dom L₀)
    (v s : Pos (d - 1)) (hv : isRegOf Lblk bblk T0 (stoppedFn Lblk bblk T0 W θ) v = true)
    (hact : P8.Active ov v) (hsLen : s.length = Lblk) :
    let f := stoppedFn Lblk bblk T0 W θ
    let S := stopSet Lblk bblk T0 W θ
    ‖z4bA Lblk bblk T0 f st ov σu σ w v s‖ ≤ dpow (d - 1) ((1 - dec / 2) * (Lblk : ℝ)) ∧
    ‖(bA Lblk (promAt T0 st) ov σu σ v s : ℂ)‖ ≤ dpow (d - 1) ((1 - dec / 2) * (Lblk : ℝ)) ∧
    ‖z4bA Lblk bblk T0 f st ov σu σ w v s - (bA Lblk (promAt T0 st) ov σu σ v s : ℂ)‖ ≤
      1728 * s₀ * ∑ y ∈ S.filter (v <+: ·),
        dpow (d - 1) ((1 - dec) * (unionLenFrom v [v ++ s, y] : ℝ)) := by
  have hlog : 0 < Real.log d := ConcreteCA1.L.log_pos_of_two_le hd
  have hbeta0 : 0 < D0.beta hd ε := D0.beta_pos hd h
  have hdec0 : 0 < dec := div_pos hbeta0 (by positivity)
  have hcap : (98 : ℝ) ≤ (D0.cap hd ε : ℝ) + 1 := by
    have := D0.cap_ge hd ε; exact_mod_cast (by omega : 98 ≤ D0.cap hd ε + 1)
  have hdec_log : dec * Real.log d = D0.beta hd ε / 4 := by
    unfold D8.decay; change D0.beta hd ε / (4 * Real.log d) * Real.log d = _
    field_simp [hlog.ne']
  have hs_le : s₀ ≤ D0.beta hd ε / (64 * 98) :=
    div_le_div_of_nonneg_left hbeta0.le (by positivity) (by linarith)
  exact z4bA_norm_and_diff_le_of_rate hd Q ε h hdec0 le_rfl (by linarith)
    T0 W θ st ov σu σ hs hov hw v s hv hact hsLen

/-- Helper: `z4expQ` unfolds along an `m`-block regular chain `a` (`a.length = m * Lblk`). -/
private lemma z4expQ_prod (T0 : PTree (d - 1)) (f st : Pos (d - 1) → Bool)
    (ov : Option (Pos (d - 1) × ℝ)) (σu : Bool) (σ : Pos (d - 1) → Bool) (w : ℂ)
    (a : Pos (d - 1)) :
    ∀ (m0 : ℕ) (fuel : ℕ) (r : ℕ), r ≤ m0 → a.length = m0 * Lblk → m0 - r < fuel →
      (∀ k, r ≤ k → k < m0 → isRegOf Lblk bblk T0 f (a.take (k * Lblk)) = true) →
      z4expQ Lblk bblk T0 f st ov σu σ w fuel (a.take (r * Lblk)) a =
        ∏ k ∈ Ico r m0,
          z4bA Lblk bblk T0 f st ov σu σ w (a.take (k * Lblk))
            ((a.take ((k + 1) * Lblk)).drop (k * Lblk)) := by
  intro m0 fuel
  induction fuel with
  | zero => intro r _ _ hlt _; omega
  | succ fuel ih =>
    intro r hrm hal hlt hreg
    have hL1 : 1 ≤ Lblk := le_trans (by decide : 1 ≤ 8) (le_max_left 8 _)
    by_cases heq : r = m0
    · subst heq
      rw [← hal, List.take_length, z4expQ, if_pos rfl, Finset.Ico_self, Finset.prod_empty]
    · have hrm_lt : r < m0 := by omega
      have hlen_r : (a.take (r * Lblk)).length = r * Lblk := by
        rw [List.length_take, hal, min_eq_left (Nat.mul_le_mul_right Lblk hrm)]
      have hne : a.take (r * Lblk) ≠ a := fun h0 => by
        have := congrArg List.length h0
        rw [hlen_r, hal] at this
        have := Nat.eq_of_mul_eq_mul_right (by omega) this
        omega
      have hcond : a.take (r * Lblk) <+: a ∧ isRegOf Lblk bblk T0 f (a.take (r * Lblk)) = true ∧
          (a.take (r * Lblk)).length + Lblk ≤ a.length := by
        refine ⟨List.take_prefix _ _, hreg r le_rfl hrm_lt, ?_⟩
        rw [hlen_r, hal]
        have : (r + 1) * Lblk ≤ m0 * Lblk := Nat.mul_le_mul_right Lblk hrm_lt
        linarith only [this, show (r + 1) * Lblk = r * Lblk + Lblk by ring]
      rw [z4expQ, if_neg hne, if_pos hcond, hlen_r, show r * Lblk + Lblk = (r + 1) * Lblk by ring]
      rw [ih (r + 1) hrm_lt hal (by omega) (fun k hk1 hk2 => hreg k (by omega) hk2)]
      have hins : insert r (Ico (r + 1) m0) = Ico r m0 := by
        ext x; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
      rw [← hins, Finset.prod_insert (by simp)]

/-- **Multi-block chain `(Z4)` product bound** on ALL of `dom L₀` at any rate `lam ∈ (0, dec]`
with `150 * s₀ ≤ lam * log d`:
`‖z4Q w a‖ ≤ d^{-(1 - lam / 2) |a|}` and
`‖z4Q w a - k3Q a‖ ≤ 6912 * s₀ * ∑_{y ∈ S} d^{-(1 - lam) * unionLen [a, y]}`. -/
theorem z4Q_norm_and_diff_le_of_rate {lam : ℝ} (hlam0 : 0 < lam) (hlam_le : lam ≤ dec)
    (h150 : 150 * s₀ ≤ lam * Real.log d)
    (T0 : PTree (d - 1)) (W θ : Pos (d - 1) → ℝ)
    (st : Pos (d - 1) → Bool) (ov : Option (Pos (d - 1) × ℝ))
    (σu : Bool) (σ : Pos (d - 1) → Bool)
    (hs : ∀ v, isRegOf Lblk bblk T0 (stoppedFn Lblk bblk T0 W θ) v = true →
      P8.energy dec (stopSet Lblk bblk T0 W θ) v ≤ 2)
    (hov : OvOK Lblk bblk T0 (stoppedFn Lblk bblk T0 W θ) ov)
    {w : ℂ} (hw : w ∈ dom L₀) (a : Pos (d - 1)) (m0 : ℕ) (hal : a.length = m0 * Lblk)
    (hreg : ∀ k < m0, isRegOf Lblk bblk T0 (stoppedFn Lblk bblk T0 W θ) (a.take (k * Lblk)) = true)
    (hreg0 : ∀ k < m0, isRegOf Lblk bblk T0 (fun _ => false) (a.take (k * Lblk)) = true)
    (hact : ∀ k < m0, P8.Active ov (a.take (k * Lblk))) :
    let f := stoppedFn Lblk bblk T0 W θ
    let S := stopSet Lblk bblk T0 W θ
    ‖z4Q Lblk bblk T0 f st ov σu σ w a‖ ≤ dpow (d - 1) ((1 - lam / 2) * (a.length : ℝ)) ∧
    ‖z4Q Lblk bblk T0 f st ov σu σ w a -
        (k3Q Lblk (promAt T0 st) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ a : ℂ)‖ ≤
      6912 * s₀ * ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [a, y] : ℝ)) := by
  dsimp only
  set f := stoppedFn Lblk bblk T0 W θ
  set S := stopSet Lblk bblk T0 W θ
  have hd' : 2 ≤ d - 1 + 1 := by omega
  have hL8 : 8 ≤ Lblk := le_max_left 8 _
  have hL1 : 1 ≤ Lblk := by omega
  have hs0_pos : 0 < s₀ := D0.small_pos hd h
  have hfuel : m0 < a.length + 1 := by rw [hal]; nlinarith
  have hzQ : z4Q Lblk bblk T0 f st ov σu σ w a =
      ∏ k ∈ range m0,
        z4bA Lblk bblk T0 f st ov σu σ w (a.take (k * Lblk))
          ((a.take ((k + 1) * Lblk)).drop (k * Lblk)) := by
    unfold z4Q
    have h1 := z4expQ_prod hd ε T0 f st ov σu σ w a m0 (a.length + 1) 0 (Nat.zero_le _) hal
      (by omega) (fun k _ hk => hreg k hk)
    simpa [Nat.Ico_zero_eq_range] using h1
  have hkQ : (k3Q Lblk (promAt T0 st) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ a : ℂ) =
      ∏ k ∈ range m0,
        (bA Lblk (promAt T0 st) ov σu σ (a.take (k * Lblk))
          ((a.take ((k + 1) * Lblk)).drop (k * Lblk)) : ℂ) := by
    rw [k3Q_prod Lblk hL1 (promAt T0 st) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ a m0 hal hreg0,
      Complex.ofReal_prod]
  let A : ℕ → ℂ := fun k => z4bA Lblk bblk T0 f st ov σu σ w (a.take (k * Lblk))
    ((a.take ((k + 1) * Lblk)).drop (k * Lblk))
  let B : ℕ → ℂ := fun k => (bA Lblk (promAt T0 st) ov σu σ (a.take (k * Lblk))
    ((a.take ((k + 1) * Lblk)).drop (k * Lblk)) : ℂ)
  set ρ := dpow (d - 1) ((1 - lam / 2) * (Lblk : ℝ))
  have hρ0 : 0 ≤ ρ := SC.Proj.dpow_nonneg _ _
  have hseg_len : ∀ k < m0, ((a.take ((k + 1) * Lblk)).drop (k * Lblk)).length = Lblk := by
    intro k hk
    have hle : (k + 1) * Lblk ≤ m0 * Lblk := Nat.mul_le_mul_right Lblk hk
    rw [List.length_drop, List.length_take, hal, min_eq_left hle]
    have : (k + 1) * Lblk = k * Lblk + Lblk := by ring
    omega
  have hAB : ∀ k < m0, ‖A k‖ ≤ ρ ∧ ‖B k‖ ≤ ρ ∧
      ‖A k - B k‖ ≤ 1728 * s₀ * ∑ y ∈ S.filter (a.take (k * Lblk) <+: ·),
        dpow (d - 1) ((1 - lam) * (unionLenFrom (a.take (k * Lblk))
          [a.take ((k + 1) * Lblk), y] : ℝ)) := by
    intro k hk
    have htake_append : a.take (k * Lblk) ++ (a.take ((k + 1) * Lblk)).drop (k * Lblk) =
        a.take ((k + 1) * Lblk) := by
      have h1 : a.take (k * Lblk) = (a.take ((k + 1) * Lblk)).take (k * Lblk) := by
        rw [List.take_take, min_eq_left (Nat.mul_le_mul_right Lblk (Nat.le_succ k))]
      rw [h1, List.take_append_drop]
    have hstep := z4bA_norm_and_diff_le_of_rate hd Q ε h hlam0 hlam_le h150
      T0 W θ st ov σu σ hs hov hw
      (a.take (k * Lblk)) ((a.take ((k + 1) * Lblk)).drop (k * Lblk))
      (hreg k hk) (hact k hk) (hseg_len k hk)
    dsimp only at hstep
    rw [htake_append] at hstep
    exact ⟨hstep.1, hstep.2.1, hstep.2.2⟩
  constructor
  · rw [hzQ, norm_prod]
    calc ∏ k ∈ range m0, ‖A k‖ ≤ ∏ _k ∈ range m0, ρ :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k hk => (hAB k (Finset.mem_range.mp hk)).1
      _ = ρ ^ m0 := by simp
      _ = dpow (d - 1) ((1 - lam / 2) * (a.length : ℝ)) := by
          unfold ρ
          rw [← dpow_nat_mul_eq, hal]
          congr 1; push_cast; ring
  · rw [hzQ, hkQ]
    have htele : ‖∏ k ∈ range m0, A k - ∏ k ∈ range m0, B k‖ ≤
        ∑ k ∈ range m0, ρ ^ (m0 - 1) * ‖A k - B k‖ := by
      have hgen : ∀ n : ℕ, (∀ k < n, ‖A k‖ ≤ ρ ∧ ‖B k‖ ≤ ρ) →
          ‖∏ k ∈ range n, A k - ∏ k ∈ range n, B k‖ ≤
            ∑ k ∈ range n, ρ ^ (n - 1) * ‖A k - B k‖ := by
        intro n
        induction n with
        | zero => intro _; simp
        | succ n ih =>
          intro hbn
          rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.sum_range_succ]
          have hsp : (∏ k ∈ range n, A k) * A n - (∏ k ∈ range n, B k) * B n =
              (∏ k ∈ range n, A k - ∏ k ∈ range n, B k) * B n +
              (∏ k ∈ range n, A k) * (A n - B n) := by ring
          rw [hsp]
          have hprodA : ‖∏ k ∈ range n, A k‖ ≤ ρ ^ n := by
            rw [norm_prod]
            calc _ ≤ ∏ _k ∈ range n, ρ :=
                  Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k hk => (hbn k (by have := Finset.mem_range.mp hk; omega)).1
              _ = ρ ^ n := by simp
          have h1 : ‖(∏ k ∈ range n, A k - ∏ k ∈ range n, B k) * B n‖ ≤
              ∑ k ∈ range n, ρ ^ n * ‖A k - B k‖ := by
            rw [norm_mul]
            cases n with
            | zero => simp
            | succ n' =>
              have hih := ih (fun k hk => hbn k (by omega))
              calc _ ≤ (∑ k ∈ range (n' + 1), ρ ^ n' * ‖A k - B k‖) * ρ :=
                    mul_le_mul hih (hbn (n' + 1) (Nat.lt_succ_self _)).2 (norm_nonneg _)
                      (sum_nonneg fun _ _ => mul_nonneg (pow_nonneg hρ0 _) (norm_nonneg _))
                _ = ∑ k ∈ range (n' + 1), ρ ^ (n' + 1) * ‖A k - B k‖ := by
                    rw [Finset.sum_mul]
                    refine sum_congr rfl fun k _ => by rw [pow_succ]; ring
          have h2 : ‖(∏ k ∈ range n, A k) * (A n - B n)‖ ≤ ρ ^ n * ‖A n - B n‖ := by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_right hprodA (norm_nonneg _)
          simpa using (norm_add_le _ _).trans (add_le_add h1 h2)
      exact hgen m0 fun k hk => ⟨(hAB k hk).1, (hAB k hk).2.1⟩
    have hρ_lam : ρ ≤ dpow (d - 1) ((1 - lam) * (Lblk : ℝ)) :=
      dpow_mono_le hd' (by nlinarith only [hlam0, Nat.cast_nonneg (α := ℝ) Lblk])
    have hsum_step :
        (∑ k ∈ range m0, ρ ^ (m0 - 1) * ‖A k - B k‖) ≤
        1728 * s₀ * ∑ y ∈ S, ∑ k ∈ range m0,
          if a.take (k * Lblk) <+: y then
            dpow (d - 1) ((1 - lam) * (((m0 - 1) * Lblk +
              unionLenFrom (a.take (k * Lblk)) [a.take ((k + 1) * Lblk), y] : ℕ) : ℝ))
          else 0 := by
      have h1 : (∑ k ∈ range m0, ρ ^ (m0 - 1) * ‖A k - B k‖) ≤
          1728 * s₀ * ∑ k ∈ range m0, ∑ y ∈ S,
            if a.take (k * Lblk) <+: y then
              dpow (d - 1) ((1 - lam) * (((m0 - 1) * Lblk +
                unionLenFrom (a.take (k * Lblk)) [a.take ((k + 1) * Lblk), y] : ℕ) : ℝ))
            else 0 := by
        rw [Finset.mul_sum]
        refine sum_le_sum fun k hk => ?_
        have hkm := Finset.mem_range.mp hk
        have hpow : ρ ^ (m0 - 1) ≤ dpow (d - 1) ((1 - lam) * (((m0 - 1) * Lblk : ℕ) : ℝ)) := by
          calc ρ ^ (m0 - 1) ≤ dpow (d - 1) ((1 - lam) * (Lblk : ℝ)) ^ (m0 - 1) :=
                pow_le_pow_left₀ hρ0 hρ_lam _
            _ = dpow (d - 1) (((m0 - 1 : ℕ) : ℝ) * ((1 - lam) * (Lblk : ℝ))) :=
                (dpow_nat_mul_eq _ _).symm
            _ = dpow (d - 1) ((1 - lam) * (((m0 - 1) * Lblk : ℕ) : ℝ)) := by
                congr 1; push_cast; ring
        calc ρ ^ (m0 - 1) * ‖A k - B k‖
            ≤ dpow (d - 1) ((1 - lam) * (((m0 - 1) * Lblk : ℕ) : ℝ)) *
                (1728 * s₀ * ∑ y ∈ S.filter (a.take (k * Lblk) <+: ·),
                  dpow (d - 1) ((1 - lam) * (unionLenFrom (a.take (k * Lblk))
                    [a.take ((k + 1) * Lblk), y] : ℝ))) :=
              mul_le_mul hpow (hAB k hkm).2.2 (norm_nonneg _) (SC.Proj.dpow_nonneg _ _)
          _ = 1728 * s₀ * ∑ y ∈ S.filter (a.take (k * Lblk) <+: ·),
                dpow (d - 1) ((1 - lam) * (((m0 - 1) * Lblk +
                  unionLenFrom (a.take (k * Lblk)) [a.take ((k + 1) * Lblk), y] : ℕ) : ℝ)) := by
              rw [mul_left_comm, Finset.mul_sum]
              congr 1
              refine sum_congr rfl fun y _ => ?_
              rw [← dpow_add_eq]; congr 1; push_cast; ring
          _ = 1728 * s₀ * ∑ y ∈ S, if a.take (k * Lblk) <+: y then
                dpow (d - 1) ((1 - lam) * (((m0 - 1) * Lblk +
                  unionLenFrom (a.take (k * Lblk)) [a.take ((k + 1) * Lblk), y] : ℕ) : ℝ))
              else 0 := by rw [Finset.sum_filter]
      rwa [Finset.sum_comm] at h1
    have hinner : ∀ y ∈ S,
        (∑ k ∈ range m0, if a.take (k * Lblk) <+: y then
            dpow (d - 1) ((1 - lam) * (((m0 - 1) * Lblk +
              unionLenFrom (a.take (k * Lblk)) [a.take ((k + 1) * Lblk), y] : ℕ) : ℝ))
          else 0) ≤
        4 * dpow (d - 1) ((1 - lam) * (unionLen [a, y] : ℝ)) := by
      intro y _
      set mL := (routeE a ∩ routeE y).card
      have hmL_a : mL ≤ m0 * Lblk := hal ▸ inter_card_le_left a y
      have hmL_y : mL ≤ y.length := inter_card_le_right a y
      have hun_ay : unionLen [a, y] = m0 * Lblk + y.length - mL := by
        have h := unionLen_pair_eq a y; rw [hal] at h; omega
      have hterm_y : ∀ k ∈ range m0,
          (if a.take (k * Lblk) <+: y then
            dpow (d - 1) ((1 - lam) * (((m0 - 1) * Lblk +
              unionLenFrom (a.take (k * Lblk)) [a.take ((k + 1) * Lblk), y] : ℕ) : ℝ))
          else 0) ≤
          if k ≤ mL / Lblk then
            dpow (d - 1) ((1 - lam) * (unionLen [a, y] : ℝ)) *
              dpow (d - 1) ((1 - lam) * ((mL / Lblk - 1 - k : ℕ) : ℝ))
          else 0 := by
        intro k hk
        have hkm := Finset.mem_range.mp hk
        have hk_le : k * Lblk ≤ a.length := by rw [hal]; exact Nat.mul_le_mul_right Lblk hkm.le
        have hpre_iff := take_prefix_iff_le_inter a y hk_le
        have hiff : k * Lblk ≤ mL ↔ k ≤ mL / Lblk := by
          rw [Nat.le_div_iff_mul_le (by omega)]
        by_cases hkd : k ≤ mL / Lblk
        · have hkL_le : k * Lblk ≤ mL := hiff.mpr hkd
          rw [if_pos (hpre_iff.mpr hkL_le), if_pos hkd]
          set s_k := (a.take ((k + 1) * Lblk)).drop (k * Lblk)
          set y_k := y.drop (k * Lblk)
          have hs_k_len : s_k.length = Lblk := hseg_len k hkm
          have htake_k_len : (a.take (k * Lblk)).length = k * Lblk := by
            rw [List.length_take, hal, min_eq_left (Nat.mul_le_mul_right Lblk hkm.le)]
          have htake_app : a.take (k * Lblk) ++ s_k = a.take ((k + 1) * Lblk) := by
            have h1 : a.take (k * Lblk) = (a.take ((k + 1) * Lblk)).take (k * Lblk) := by
              rw [List.take_take, min_eq_left (Nat.mul_le_mul_right Lblk (Nat.le_succ k))]
            rw [h1, List.take_append_drop]
          have hun_k : unionLenFrom (a.take (k * Lblk)) [a.take ((k + 1) * Lblk), y] =
              Lblk + (y.length - k * Lblk) - (routeE s_k ∩ routeE y_k).card := by
            rw [← htake_app, unionLenFrom_pair_drop, htake_k_len]
            change unionLen [s_k, y_k] = Lblk + (y.length - k * Lblk) - (routeE s_k ∩ routeE y_k).card
            have h1 := unionLen_pair_eq s_k y_k
            have h2 := inter_card_le_left s_k y_k
            have h3 := inter_card_le_right s_k y_k
            rw [hs_k_len] at h1 h2
            rw [List.length_drop] at h1 h3
            omega
          have hcap1 : (routeE s_k ∩ routeE y_k).card ≤ Lblk := hs_k_len ▸ inter_card_le_left s_k y_k
          have hcap2 : (routeE s_k ∩ routeE y_k).card ≤ mL - k * Lblk := by
            set c0 := (routeE s_k ∩ routeE y_k).card
            have hpre_c : s_k.take c0 <+: y_k := (take_prefix_iff_le_inter (k := c0) s_k y_k (by rw [hs_k_len]; exact hcap1)).mpr le_rfl
            have hpre_full : a.take (k * Lblk + c0) <+: y := by
              have h1 : a.take (k * Lblk + c0) = a.take (k * Lblk) ++ s_k.take c0 := by
                have h2 : a.take (k * Lblk + c0) = (a.take ((k + 1) * Lblk)).take (k * Lblk + c0) := by
                  rw [List.take_take, min_eq_left]
                  have hkk : (k + 1) * Lblk = k * Lblk + Lblk := by ring
                  omega
                rw [h2, ← htake_app, List.take_append, htake_k_len, Nat.add_sub_cancel_left]
                rw [List.take_of_length_le (by rw [htake_k_len]; omega)]
              rw [h1]
              have hvy : a.take (k * Lblk) <+: y := (take_prefix_iff_le_inter (k := k * Lblk) a y hk_le).mpr hkL_le
              obtain ⟨r, hr⟩ := hpre_c
              have hy_eq : a.take (k * Lblk) ++ y_k = y := by
                obtain ⟨t, ht⟩ := hvy
                change a.take (k * Lblk) ++ y.drop (k * Lblk) = y
                rw [← ht, List.drop_append_of_le_length htake_k_len.ge,
                  List.drop_eq_nil_of_le htake_k_len.le, List.nil_append]
              exact ⟨r, by rw [List.append_assoc, hr, hy_eq]⟩
            have hle_mL := (take_prefix_iff_le_inter (k := k * Lblk + c0) a y (by
              rw [hal]
              have h1 : (k + 1) * Lblk ≤ m0 * Lblk := Nat.mul_le_mul_right Lblk hkm
              have h2 : (k + 1) * Lblk = k * Lblk + Lblk := by ring
              omega)).mp hpre_full
            omega
          have hexp_ge : unionLen [a, y] + (mL / Lblk - 1 - k) ≤
              (m0 - 1) * Lblk + unionLenFrom (a.take (k * Lblk)) [a.take ((k + 1) * Lblk), y] := by
            rw [hun_ay, hun_k]
            have hm_mul : (m0 - 1) * Lblk + Lblk = m0 * Lblk := by
              cases m0 with
              | zero => omega
              | succ m0' => simp [Nat.succ_mul]
            have hdiv_le : (mL / Lblk) * Lblk ≤ mL := Nat.div_mul_le_self mL Lblk
            by_cases hcase : k + 1 < mL / Lblk
            · have hmul_sub : (mL / Lblk - 1 - k) * Lblk + (k + 1) * Lblk = (mL / Lblk) * Lblk := by
                rw [← Nat.add_mul, show mL / Lblk - 1 - k + (k + 1) = mL / Lblk by omega]
              have hk1 : (k + 1) * Lblk = k * Lblk + Lblk := by ring
              have h1_le : mL / Lblk - 1 - k ≤ (mL / Lblk - 1 - k) * Lblk :=
                Nat.le_mul_of_pos_right _ (by omega)
              omega
            · have hzero : mL / Lblk - 1 - k = 0 := by omega
              rw [hzero, add_zero]
              omega
          rw [← dpow_add_eq]
          apply dpow_mono_le hd'
          have hlam1 : 0 ≤ 1 - lam := by
            have h1 := dpow_one_sub_rate_le hd Q ε h hlam_le
            by_contra hlt; push Not at hlt
            have hd1 : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
            have : (1 : ℝ) ≤ dpow (d - 1) (1 - lam) := by
              unfold dpow
              rw [show d - 1 + 1 = d by omega]
              exact Real.one_le_rpow hd1.le (by linarith only [hlt])
            linarith only [h1, this]
          have hcast_le : (unionLen [a, y] : ℝ) + ((mL / Lblk - 1 - k : ℕ) : ℝ) ≤
              (((m0 - 1) * Lblk + unionLenFrom (a.take (k * Lblk)) [a.take ((k + 1) * Lblk), y] : ℕ) : ℝ) := by
            exact_mod_cast hexp_ge
          nlinarith only [hlam1, hcast_le]
        · rw [if_neg (fun h => hkd (hiff.mp (hpre_iff.mp h))), if_neg hkd]
      have h1 : (∑ k ∈ range m0, if a.take (k * Lblk) <+: y then
            dpow (d - 1) ((1 - lam) * (((m0 - 1) * Lblk +
              unionLenFrom (a.take (k * Lblk)) [a.take ((k + 1) * Lblk), y] : ℕ) : ℝ))
          else 0) ≤
          dpow (d - 1) ((1 - lam) * (unionLen [a, y] : ℝ)) *
            ∑ k ∈ range (mL / Lblk + 1), dpow (d - 1) ((1 - lam) * ((mL / Lblk - 1 - k : ℕ) : ℝ)) := by
        calc _ ≤ ∑ k ∈ range m0, if k ≤ mL / Lblk then
              dpow (d - 1) ((1 - lam) * (unionLen [a, y] : ℝ)) *
                dpow (d - 1) ((1 - lam) * ((mL / Lblk - 1 - k : ℕ) : ℝ))
            else 0 := sum_le_sum hterm_y
          _ ≤ ∑ k ∈ range (mL / Lblk + 1),
              dpow (d - 1) ((1 - lam) * (unionLen [a, y] : ℝ)) *
                dpow (d - 1) ((1 - lam) * ((mL / Lblk - 1 - k : ℕ) : ℝ)) := by
            rw [← Finset.sum_filter]
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_)
              (fun _ _ _ => mul_nonneg (SC.Proj.dpow_nonneg _ _) (SC.Proj.dpow_nonneg _ _))
            exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hk).2; omega)
          _ = _ := (Finset.mul_sum _ _ _).symm
      have hsum4 : (∑ k ∈ range (mL / Lblk + 1),
          dpow (d - 1) ((1 - lam) * ((mL / Lblk - 1 - k : ℕ) : ℝ))) ≤ 4 := by
        rw [Finset.sum_range_succ]
        have hlast : dpow (d - 1) ((1 - lam) * ((mL / Lblk - 1 - mL / Lblk : ℕ) : ℝ)) = 1 := by
          rw [show mL / Lblk - 1 - mL / Lblk = 0 by omega]; simp [dpow]
        rw [hlast]
        have hrefl : (∑ k ∈ range (mL / Lblk),
            dpow (d - 1) ((1 - lam) * ((mL / Lblk - 1 - k : ℕ) : ℝ))) =
            ∑ j ∈ range (mL / Lblk), dpow (d - 1) ((1 - lam) * (j : ℝ)) :=
          Finset.sum_range_reflect (fun j => dpow (d - 1) ((1 - lam) * (j : ℝ))) (mL / Lblk)
        rw [hrefl]
        linarith only [geom_dpow_one_sub_rate_le hd Q ε h hlam_le (mL / Lblk)]
      calc _ ≤ dpow (d - 1) ((1 - lam) * (unionLen [a, y] : ℝ)) * 4 :=
            h1.trans (mul_le_mul_of_nonneg_left hsum4 (SC.Proj.dpow_nonneg _ _))
        _ = 4 * dpow (d - 1) ((1 - lam) * (unionLen [a, y] : ℝ)) := mul_comm _ _
    calc ‖∏ k ∈ range m0, A k - ∏ k ∈ range m0, B k‖
        ≤ ∑ k ∈ range m0, ρ ^ (m0 - 1) * ‖A k - B k‖ := htele
      _ ≤ 1728 * s₀ * ∑ y ∈ S, _ := hsum_step
      _ ≤ 1728 * s₀ * ∑ y ∈ S, (4 * dpow (d - 1) ((1 - lam) * (unionLen [a, y] : ℝ))) :=
          mul_le_mul_of_nonneg_left (sum_le_sum hinner) (by positivity)
      _ = 6912 * s₀ * ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [a, y] : ℝ)) := by
          rw [← Finset.mul_sum]; ring

/-- Specialization of `z4Q_norm_and_diff_le_of_rate` at `lam = D8.decay L₀`. -/
theorem z4Q_norm_and_diff_le (T0 : PTree (d - 1)) (W θ : Pos (d - 1) → ℝ)
    (st : Pos (d - 1) → Bool) (ov : Option (Pos (d - 1) × ℝ))
    (σu : Bool) (σ : Pos (d - 1) → Bool)
    (hs : ∀ v, isRegOf Lblk bblk T0 (stoppedFn Lblk bblk T0 W θ) v = true →
      P8.energy dec (stopSet Lblk bblk T0 W θ) v ≤ 2)
    (hov : OvOK Lblk bblk T0 (stoppedFn Lblk bblk T0 W θ) ov)
    {w : ℂ} (hw : w ∈ dom L₀) (a : Pos (d - 1)) (m0 : ℕ) (hal : a.length = m0 * Lblk)
    (hreg : ∀ k < m0, isRegOf Lblk bblk T0 (stoppedFn Lblk bblk T0 W θ) (a.take (k * Lblk)) = true)
    (hreg0 : ∀ k < m0, isRegOf Lblk bblk T0 (fun _ => false) (a.take (k * Lblk)) = true)
    (hact : ∀ k < m0, P8.Active ov (a.take (k * Lblk))) :
    let f := stoppedFn Lblk bblk T0 W θ
    let S := stopSet Lblk bblk T0 W θ
    ‖z4Q Lblk bblk T0 f st ov σu σ w a‖ ≤ dpow (d - 1) ((1 - dec / 2) * (a.length : ℝ)) ∧
    ‖z4Q Lblk bblk T0 f st ov σu σ w a -
        (k3Q Lblk (promAt T0 st) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ a : ℂ)‖ ≤
      6912 * s₀ * ∑ y ∈ S, dpow (d - 1) ((1 - dec) * (unionLen [a, y] : ℝ)) := by
  have hlog : 0 < Real.log d := ConcreteCA1.L.log_pos_of_two_le hd
  have hbeta0 : 0 < D0.beta hd ε := D0.beta_pos hd h
  have hdec0 : 0 < dec := div_pos hbeta0 (by positivity)
  have hcap : (98 : ℝ) ≤ (D0.cap hd ε : ℝ) + 1 := by
    have := D0.cap_ge hd ε; exact_mod_cast (by omega : 98 ≤ D0.cap hd ε + 1)
  have hdec_log : dec * Real.log d = D0.beta hd ε / 4 := by
    unfold D8.decay; change D0.beta hd ε / (4 * Real.log d) * Real.log d = _
    field_simp [hlog.ne']
  have hs_le : s₀ ≤ D0.beta hd ε / (64 * 98) :=
    div_le_div_of_nonneg_left hbeta0.le (by positivity) (by linarith)
  exact z4Q_norm_and_diff_le_of_rate hd Q ε h hdec0 le_rfl (by linarith)
    T0 W θ st ov σu σ hs hov hw a m0 hal hreg hreg0 hact

end Z4BlockChain

/-! ## 3. Concrete linear-in-`energy` `(Z4)` bound for `.fore` `.z4` readers -/

section ConcreteForeZ4

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "s₀" => (D0.small hd ε)
local notation "Lblk" => (D0.len d (D0.small hd ε))
local notation "bblk" => (ConcreteCA1.L.bblkT d (D0.small hd ε))
local notation "dec" => (D8.decay L₀)

/-- **Linear-in-`energy` bound for `z4DO_f` at any rate `lam ∈ (0, dec]`** with `150 * s₀ ≤ lam * log d`. -/
theorem z4DO_f_linear_le_of_rate {lam : ℝ} (hlam0 : 0 < lam) (hlam_le : lam ≤ dec)
    (h150 : 150 * s₀ ≤ lam * Real.log d)
    (T0 : PTree (d - 1)) (W θ : Pos (d - 1) → ℝ)
    (st σ : Pos (d - 1) → Bool)
    (hs : ∀ v, isRegOf Lblk bblk T0 (stoppedFn Lblk bblk T0 W θ) v = true →
      P8.energy dec (stopSet Lblk bblk T0 W θ) v ≤ 2)
    {w : ℂ} (hw : w ∈ dom L₀) :
    ‖SCShort.z4DO_f Lblk bblk T0 (stoppedFn Lblk bblk T0 W θ) st σ w‖ ≤
      (9 * s₀ / (d : ℝ)) * P8.energy lam (stopSet Lblk bblk T0 W θ) [] := by
  classical
  set f := stoppedFn Lblk bblk T0 W θ
  set S := stopSet Lblk bblk T0 W θ
  by_cases hreg : isRegOf Lblk bblk T0 f [] = true
  · unfold SCShort.z4DO_f
    have hov : OvOK Lblk bblk T0 f none := fun _ _ h => by cases h
    have ha : P8.Active (none : Option (Pos (d - 1) × ℝ)) [] := fun _ _ h => by cases h
    exact (z4f_ball_and_linear_le_of_rate hd Q ε h hlam0 hlam_le h150
      T0 W θ st σ none hs hov hw [] hreg ha).1
  · have hdec := z4DO_f_linear_le hd Q ε h T0 W θ st σ hs hw
    by_cases h0S : [] ∈ S
    · -- `S` is an antichain containing `[]`, so `S = {[]}` and `energy dec S [] = energy lam S []`.
      have hSeq : S = {[]} := by
        ext y
        simp only [Finset.mem_singleton]
        constructor
        · intro hy
          by_contra hne
          have h0reg : [] ∈ regRootsT0 Lblk bblk T0 := (Finset.mem_filter.mp h0S).1
          have hlt := (Finset.mem_filter.mp hy).2.1.2 [] h0reg List.nil_prefix (Ne.symm hne)
          have hge := (Finset.mem_filter.mp h0S).2.2
          linarith only [hlt, hge]
        · rintro rfl; exact h0S
      have hEq : P8.energy dec S [] = P8.energy lam S [] := by
        rw [hSeq]; simp [P8.energy]
      rwa [← hEq]
    · -- `isRegOf [] = false` and `[] ∉ S` implies `S = ∅`, so `energy dec S [] = 0 = energy lam S []`.
      have hS_empty : S = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun v hvS => ?_
        have h0_in : [] ∈ regRootsT0 Lblk bblk T0 := by
          have hv_reg := (Finset.mem_filter.mp hvS).1
          simp only [regRootsT0, List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq] at hv_reg ⊢
          obtain ⟨⟨p, k⟩, ⟨hp, rfl⟩, rfl⟩ := hv_reg
          by_contra hnot
          have hlt : ¬ (Lblk + bblk + 2 ≤ T0.mn) := by
            intro hge; apply hnot
            refine ⟨([], .regular), ⟨?_, rfl⟩, rfl⟩
            have hL1 : 1 ≤ Lblk := le_trans (by decide : 1 ≤ 8) (le_max_left 8 _)
            have hmx : 1 ≤ T0.mx := by have := mn_le_mx T0; omega
            obtain ⟨f', hf'⟩ : ∃ f', T0.mx = f' + 1 := ⟨T0.mx - 1, by omega⟩
            unfold SC.Phi.Layout2.layoutT0
            rw [hf']; unfold SC.Phi.Layout2.layoutAux
            rw [if_pos ⟨hL1, hge⟩]; exact List.mem_cons.mpr (Or.inl rfl)
          have hunf : SC.Phi.Layout2.layoutT0 Lblk bblk T0 = [([], PieceKind.last)] := by
            unfold SC.Phi.Layout2.layoutT0
            cases hmx : T0.mx with
            | zero => simp [SC.Phi.Layout2.layoutAux, SC.Phi.Layout2.blockKind, hlt]
            | succ f' => unfold SC.Phi.Layout2.layoutAux; rw [if_neg (fun h' => hlt h'.2)]
          rw [hunf] at hp; simp at hp
        apply hreg
        unfold isRegOf SC.Phi.Layout2.inheritLayout
        rw [decide_eq_true_eq, List.mem_map]
        have h0_mem : ([], PieceKind.regular) ∈ SC.Phi.Layout2.layoutT0 Lblk bblk T0 := by
          simp only [regRootsT0, List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq] at h0_in
          obtain ⟨⟨p, k⟩, ⟨hp, rfl⟩, rfl⟩ := h0_in; exact hp
        refine ⟨([], .regular), List.mem_filter.mpr ⟨h0_mem, ?_⟩, ?_⟩
        · rw [Bool.not_eq_true', List.any_eq_false]
          intro r _
          simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
          rintro ⟨_, hpre⟩ hne
          exact hne (List.prefix_nil.mp hpre)
        · have hf0 : f [] = false := by simp [f, stoppedFn, S, h0S]
          simp [hf0]
      have hEq : P8.energy dec S [] = P8.energy lam S [] := by
        rw [hS_empty]; simp [P8.energy]
      rwa [← hEq]

/-- **Exact linear-in-`energy` bound on `unitChange` for `.fore` `.z4` rows at any rate `lam ∈ (0, dec]`**
with `150 * s₀ ≤ lam * log d`, on ALL of `dom L₀`. -/
theorem unitChange_fore_linear_le_of_rate {lam : ℝ} (hlam0 : 0 < lam) (hlam_le : lam ≤ dec)
    (h150 : 150 * s₀ ≤ lam * Real.log d)
    (η : D6.Sample L₀ p x) (a : D8.Request x)
    (hch : a.inc.1.ch = .fore) (B : D8.Mask d)
    (hs : P8.Sparse L₀ x a (D8.stopped L₀ x a B)) {v : ℂ} (hv : v ∈ dom L₀) :
    ‖altAgy.unitChange L₀ p x η a B v‖ ≤
      (9 * s₀ / (d : ℝ)) *
        P8.energy lam
          (stopSet Lblk bblk (D8.T0D (D8.tree x a)) (fun z => if z ∈ B then 1 else 0) (fun _ => 1))
          [] := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hs0_pos : 0 < s₀ := D0.small_pos hd h
  have hRHS_nn : 0 ≤ (9 * s₀ / (d : ℝ)) *
      P8.energy lam
        (stopSet Lblk bblk (D8.T0D (D8.tree x a)) (fun z => if z ∈ B then 1 else 0) (fun _ => 1))
        [] := mul_nonneg (by positivity) (P8.energy_nn _ _ _)
  unfold altAgy.unitChange altAgy.unitAtDepth
  simp only [hch]
  split
  · rw [sub_self, norm_zero]; exact hRHS_nn
  · rw [mul_sub, sub_sub_cancel_left, norm_neg, norm_mul]
    have hvac := altAgy.vacancy_norm_le L₀ p x a.path
      (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)) a.inc.1.pos
    have hsparse : ∀ u, isRegOf Lblk bblk (D8.T0D (D8.tree x a))
        (stoppedFn Lblk bblk (D8.T0D (D8.tree x a)) (fun z => if z ∈ B then 1 else 0) (fun _ => 1))
        u = true →
        P8.energy dec (stopSet Lblk bblk (D8.T0D (D8.tree x a))
          (fun z => if z ∈ B then 1 else 0) (fun _ => 1)) u ≤ 2 := by
      classical
      intro u hu
      have he : (stopSet Lblk bblk (D8.T0D (D8.tree x a))
          (fun z => if z ∈ B then 1 else 0) (fun _ => 1)).filter (u <+: ·) =
          P8.below L₀ x a (D8.stopped L₀ x a B) u := by
        ext z
        simp only [Finset.mem_filter, P8.below, D8.stopped, SCShort.stoppedFn, stopSet, D8.roots,
          decide_eq_true_eq, and_assoc]
        exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h1, h2, h3, h4⟩,
          fun ⟨h1, _, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩⟩
      unfold P8.energy
      rw [he, show ((d - 1 + 1 : ℕ) : ℝ) = (d : ℝ) by exact_mod_cast (show d - 1 + 1 = d by omega)]
      exact hs u hu
    have hz := z4DO_f_linear_le_of_rate hd Q ε h hlam0 hlam_le h150 (D8.T0D (D8.tree x a))
      (fun z => if z ∈ B then 1 else 0) (fun _ => 1)
      (D8.marks x (D8.tree x a)
        (D8.terminals x (D6.Grid L₀ p x) (D8.tree x a) (some (D8.stopped L₀ x a B, v)) ∪
          D8.terminals x (D6.Grid L₀ p x) (D8.tree x a) none)
        (D8.status L₀ p x a.path (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)) a.idx))
      (D8.sigTD (D8.tree x a) (D6.observed x L₀ p (P7.Matrix.env L₀ p x η
        (P7.Matrix.initial L₀ p x)).1).redraw)
      hsparse hv
    calc ‖D8.vacancy L₀ p x a.path (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)) a.inc.1.pos‖ *
          ‖SCShort.z4DO_f _ _ _ _ _ _ v‖
        ≤ 1 * ((9 * s₀ / (d : ℝ)) * P8.energy lam
            (stopSet Lblk bblk (D8.T0D (D8.tree x a)) (fun z => if z ∈ B then 1 else 0) (fun _ => 1)) []) :=
          mul_le_mul hvac hz (norm_nonneg _) zero_le_one
      _ = _ := one_mul _

/-- **Exact linear-in-`energy` bound on `unitChange` for `.fore` `.z4` rows** on ALL of `dom L₀`,
with constant `9 * D0.small hd ε / d` and ZERO `d^L` or `√energy` loss. -/
theorem unitChange_fore_linear_le (η : D6.Sample L₀ p x) (a : D8.Request x)
    (hch : a.inc.1.ch = .fore) (B : D8.Mask d)
    (hs : P8.Sparse L₀ x a (D8.stopped L₀ x a B)) {v : ℂ} (hv : v ∈ dom L₀) :
    ‖altAgy.unitChange L₀ p x η a B v‖ ≤
      (9 * s₀ / (d : ℝ)) *
        P8.energy dec
          (stopSet Lblk bblk (D8.T0D (D8.tree x a)) (fun z => if z ∈ B then 1 else 0) (fun _ => 1))
          [] := by
  have hlog : 0 < Real.log d := ConcreteCA1.L.log_pos_of_two_le hd
  have hbeta0 : 0 < D0.beta hd ε := D0.beta_pos hd h
  have hdec0 : 0 < dec := div_pos hbeta0 (by positivity)
  have hcap : (98 : ℝ) ≤ (D0.cap hd ε : ℝ) + 1 := by
    have := D0.cap_ge hd ε; exact_mod_cast (by omega : 98 ≤ D0.cap hd ε + 1)
  have hdec_log : dec * Real.log d = D0.beta hd ε / 4 := by
    unfold D8.decay; change D0.beta hd ε / (4 * Real.log d) * Real.log d = _
    field_simp [hlog.ne']
  have hs_le : s₀ ≤ D0.beta hd ε / (64 * 98) :=
    div_le_div_of_nonneg_left hbeta0.le (by positivity) (by linarith)
  exact unitChange_fore_linear_le_of_rate hd Q ε h p x hdec0 le_rfl (by linarith) η a hch B hs hv

/-- **Concrete linear-in-`energy` `entryTotal` bound for `.fore` `.z4` rows at any rate `lam ∈ (0, dec]`**
with `150 * s₀ ≤ lam * log d`, on the interpolation tube `InterpLog.tube (L₀).K.rv`. -/
theorem entryTotal_fore_z4_linear_le_of_rate {lam : ℝ} (hlam0 : 0 < lam) (hlam_le : lam ≤ dec)
    (h150 : 150 * s₀ ≤ lam * Real.log d)
    (w : Word d x.t) (c : List (Part d x.t))
    (η : D6.Sample L₀ p x) {v : ℂ} (hv : v ∈ InterpLog.tube (L₀).K.rv)
    (B : P7.Occ x c → D8.Mask d) (occ : P7.Occ x c)
    (hB : Readers.Concrete x w c hd Q ε h occ (B occ))
    (hch : ((P7.ordered x c).get occ).2.1.ch = .fore)
    (hz : ((P7.ordered x c).get occ).2.1.term = .z4) :
    let a := P7.reader x w c hd occ
    ‖altAgy.entryTotal L₀ p x w c hd η v B occ‖ ≤
      ((d : ℝ) - 1) * (9 * s₀ / (d : ℝ)) *
        P8.energy lam
          (stopSet Lblk bblk (D8.T0D (D8.tree x a))
            (fun z => if z ∈ B occ then 1 else 0) (fun _ => 1)) [] := by
  dsimp only
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith only [hd']
  have hs0_pos : 0 < s₀ := D0.small_pos hd h
  have hRHS_nn : 0 ≤ ((d : ℝ) - 1) * (9 * s₀ / (d : ℝ)) *
      P8.energy lam
        (stopSet Lblk bblk (D8.T0D (D8.tree x (P7.reader x w c hd occ)))
          (fun z => if z ∈ B occ then 1 else 0) (fun _ => 1)) [] :=
    mul_nonneg (mul_nonneg (by linarith only [hd']) (by positivity)) (P8.energy_nn _ _ _)
  unfold altAgy.entryTotal
  rw [norm_mul]
  have hf := altAgy.unitFixedRow_z4_norm_le hd Q ε h p x w η ((P7.ordered x c).get occ) hz
  split_ifs with hact
  · have hc := unitChange_fore_linear_le_of_rate hd Q ε h p x hlam0 hlam_le h150
      η (P7.reader x w c hd occ) hch (B occ) hB.2.2 ((P8.dom_tube hd Q ε h).2 hv)
    calc ‖altAgy.unitFixedRow L₀ p x w hd η ((P7.ordered x c).get occ)‖ *
          ‖altAgy.unitChange L₀ p x η (P7.reader x w c hd occ) (B occ) v‖
        ≤ ((d : ℝ) - 1) * ((9 * s₀ / (d : ℝ)) * P8.energy lam _ []) :=
          mul_le_mul hf hc (norm_nonneg _) (by linarith only [hd'])
      _ = _ := by ring
  · have hzero : altAgy.unitFixedRow L₀ p x w hd η ((P7.ordered x c).get occ) = 0 := by
      unfold altAgy.unitFixedRow
      cases hi : D6.index x ((P7.ordered x c).get occ).1 ((P7.ordered x c).get occ).2 with
      | none => rfl
      | some i =>
        simp only [hz, ↓reduceIte]
        rw [if_neg]
        · rw [mul_zero]
        · intro hcond
          exact hact (by
            classical
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcond⟩)
    rw [hzero, norm_zero, zero_mul]
    exact hRHS_nn

/-- **Concrete linear-in-`energy` `entryTotal` bound for `.fore` `.z4` rows** on the interpolation
tube `InterpLog.tube (L₀).K.rv`:
`‖entryTotal‖ ≤ (d - 1) * (9 * D0.small hd ε / d) * P8.energy ... []`. -/
theorem entryTotal_fore_z4_linear_le (w : Word d x.t) (c : List (Part d x.t))
    (η : D6.Sample L₀ p x) {v : ℂ} (hv : v ∈ InterpLog.tube (L₀).K.rv)
    (B : P7.Occ x c → D8.Mask d) (occ : P7.Occ x c)
    (hB : Readers.Concrete x w c hd Q ε h occ (B occ))
    (hch : ((P7.ordered x c).get occ).2.1.ch = .fore)
    (hz : ((P7.ordered x c).get occ).2.1.term = .z4) :
    let a := P7.reader x w c hd occ
    ‖altAgy.entryTotal L₀ p x w c hd η v B occ‖ ≤
      ((d : ℝ) - 1) * (9 * s₀ / (d : ℝ)) *
        P8.energy dec
          (stopSet Lblk bblk (D8.T0D (D8.tree x a))
            (fun z => if z ∈ B occ then 1 else 0) (fun _ => 1)) [] := by
  have hlog : 0 < Real.log d := ConcreteCA1.L.log_pos_of_two_le hd
  have hbeta0 : 0 < D0.beta hd ε := D0.beta_pos hd h
  have hdec0 : 0 < dec := div_pos hbeta0 (by positivity)
  have hcap : (98 : ℝ) ≤ (D0.cap hd ε : ℝ) + 1 := by
    have := D0.cap_ge hd ε; exact_mod_cast (by omega : 98 ≤ D0.cap hd ε + 1)
  have hdec_log : dec * Real.log d = D0.beta hd ε / 4 := by
    unfold D8.decay; change D0.beta hd ε / (4 * Real.log d) * Real.log d = _
    field_simp [hlog.ne']
  have hs_le : s₀ ≤ D0.beta hd ε / (64 * 98) :=
    div_le_div_of_nonneg_left hbeta0.le (by positivity) (by linarith)
  exact entryTotal_fore_z4_linear_le_of_rate hd Q ε h p x hdec0 le_rfl (by linarith)
    w c η hv B occ hB hch hz

end ConcreteForeZ4

end CritFPTAS.CA1V2J.P16.altAgyR2
end
