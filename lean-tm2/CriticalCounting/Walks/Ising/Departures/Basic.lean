import CriticalCounting.Walks.Ising.Net

/-!
# Walks/Ising/Departures/Basic: elementary facts on first hits (§2.1–§2.2)

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §2.1–§2.2
(`paper/critical-counting-walks.pdf`).

> Let `F_a(S)` be the vector of expected exit weights by dart. ... Both vectors have `ℓ¹` norm at
> most one. ... The last term is zero if the third edge is missing. Otherwise a return on `c`
> followed by `b` reverses the sign and restarts the same problem. In particular `Q_cb ≤ 1 − 1/d`.
>
> (§2.1, Compression) The update preserves the unit `ℓ¹` ball since the direct and retry
> coordinates of the input are disjoint.
>
> (§2.2) Let `p_ab(S)` be the probability, starting on `b`, of returning on `c` before hitting `S`
> and choosing `b` again. This uses the stack walk without signs or `r` factors. In particular
> `Q_cb |[F_b(S+v)]_c| ≤ p_ab(S) ≤ 1 − 1/d`.

This file proves these facts for the solved recursion `TurnNet.firstHit` of `Walks/Ising/Net.lean`,
for an arbitrary network `N` with `N.Valid d`.  No stochastic process is formalized: the bounds come
from an induction on the frozen set (`frozen_induction`).

## Main results

* `Valid.Fz_main`: for `1 ≤ z` and `z (1 − 1/d) < 1`, the `z`-marked unsigned first hits
  `Fz z = firstHit (fun _ => 1) z` are nonnegative, have `ℓ¹` norm at most one, and the
  auxiliary "departure count" `Tz z` satisfies `1 ≤ Tz ≤ κ − (κ − 1)‖Fz‖₁`, `κ = (1 − z(1−1/d))⁻¹`.
  (`Tz` is the algebraic replacement of the departure count in the proof of Lemma 2.2; it is used
  in `Walks/Ising/Departures.lean`.)
* `Valid.Fp_nonneg`, `Valid.l1_Fp_le`: the unsigned first hits are a sub-probability vector.
* `Valid.retry_nonneg`, `Valid.retry_le_one`, `Valid.retry_le_q`: `0 ≤ p_ab(S) ≤ 1`, and
  `p_ab(S) ≤ 1 − 1/d` when `Q_ab ≠ 0`.
* `Valid.abs_F_le_Fp`, `Valid.l1_F_le`: `|F_a(S)| ≤ Fp_a(S)` entrywise and `‖F_a(S)‖₁ ≤ 1`.
* `Valid.abs_retrySum_F_le`: `|∑_{c≠a} Q_cb [F_b(S+v)]_c| ≤ p_ab(S)`.
* `Valid.signedDiv_ge`: the signed divisor `1 + ∑_{c≠a} Q_cb [F_b(S+v)]_c ≥ 1 − p_ab(S) ≥ 1/d`
  when `Q_ab ≠ 0`.
* `firstHit_support`: `[firstHit ρ z S b]_e ≠ 0 → e = b ∨ tail e ∉ S` (any `ρ, z`), and
  `Valid.firstHit_retry_self`: `[F_b(S+v)]_a = 0` when `tail a ∈ S`, `Q_ab ≠ 0`.

## Deviations from the paper

* All statements hold for **every** frozen set `S` and arrival `a`; the paper's standing
  assumption `tail a ∈ S` is not needed for any of them.
* The paper's single third-edge dart `c` is the sum over all `c ≠ a` (as in `Net.lean`); only
  darts with `head c = head a` contribute when `Q_ab ≠ 0` (`Valid.abs_retrySum_le`).
* "`p_ab ≤ 1 − 1/d`" needs `Q_ab ≠ 0` (it is the field `TurnNet.Valid.retry_le` of `Valid` that
  gives `Q_cb ≤ 1 − 1/d`); without it we only get `p_ab ≤ 1`.
* "Both vectors have `ℓ¹` norm at most one": for `F` this is `Valid.l1_F_le`; for `U_ab(S)` it is
  `Valid.l1_U_le` in `Walks/Ising/Propagate.lean` (for `v ∉ S` and `Q_ab ≠ 0`, where the paper
  uses `U_ab(S)`).
-/

noncomputable section

open Finset

namespace CriticalCounting.Walks.Ising

namespace TurnNet

variable {V D : Type*} [DecidableEq V] [Fintype V] [Fintype D] [DecidableEq D]

/-! ### Induction on the frozen set -/

omit [DecidableEq V] [Fintype D] [DecidableEq D] in
/-- Induction on the frozen set: if `P S` follows from `P (insert v S)` for all `v ∉ S`, then `P`
holds everywhere (the recursion of `firstHit` is on `card V − card S`). -/
theorem frozen_induction {P : Finset V → Prop} [DecidableEq V]
    (step : ∀ S : Finset V, (∀ v ∉ S, P (insert v S)) → P S) (S : Finset V) : P S := by
  suffices h : ∀ n : ℕ, ∀ S : Finset V, Fintype.card V - S.card ≤ n → P S from h _ S le_rfl
  intro n
  induction n with
  | zero =>
    intro S hS
    refine step S fun v hv => ?_
    have h1 : (insert v S).card = S.card + 1 := card_insert_of_notMem hv
    have h2 : (insert v S).card ≤ Fintype.card V := card_le_univ _
    exfalso
    omega
  | succ n ih =>
    intro S hS
    refine step S fun v hv => ih _ ?_
    have h1 : (insert v S).card = S.card + 1 := card_insert_of_notMem hv
    omega

/-! ### The `ℓ¹` norm -/

section l1

omit [DecidableEq D]

theorem l1_nonneg (f : D → ℝ) : 0 ≤ l1 f := sum_nonneg fun _ _ => abs_nonneg _

theorem l1_smul (c : ℝ) (f : D → ℝ) : l1 (c • f) = |c| * l1 f := by
  simp [l1, abs_mul, mul_sum]

theorem l1_add_le (f g : D → ℝ) : l1 (f + g) ≤ l1 f + l1 g := by
  rw [l1, l1, l1, ← sum_add_distrib]
  exact sum_le_sum fun e _ => abs_add_le _ _

theorem l1_sub_le (f g : D → ℝ) : l1 (f - g) ≤ l1 f + l1 g := by
  rw [l1, l1, l1, ← sum_add_distrib]
  exact sum_le_sum fun e _ => abs_sub _ _

theorem l1_sub_triangle (f g h : D → ℝ) : l1 (f - h) ≤ l1 (f - g) + l1 (g - h) := by
  have : f - h = (f - g) + (g - h) := by abel
  rw [this]
  exact l1_add_le _ _

theorem l1_sub_comm (f g : D → ℝ) : l1 (f - g) = l1 (g - f) := by
  simp only [l1, Pi.sub_apply, abs_sub_comm]

theorem l1_sum_le {ι : Type*} (s : Finset ι) (f : ι → D → ℝ) :
    l1 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, l1 (f i) := by
  simp only [l1, Finset.sum_apply]
  rw [Finset.sum_comm]
  exact sum_le_sum fun e _ => abs_sum_le_sum_abs _ _

theorem abs_le_l1 (f : D → ℝ) (e : D) : |f e| ≤ l1 f :=
  single_le_sum (f := fun i => |f i|) (fun i _ => abs_nonneg (f i)) (mem_univ e)

theorem l1_eq_sum_of_nonneg {f : D → ℝ} (hf : ∀ e, 0 ≤ f e) : l1 f = ∑ e, f e :=
  sum_congr rfl fun e _ => abs_of_nonneg (hf e)

theorem l1_single [DecidableEq D] (a : D) : l1 (Pi.single a (1 : ℝ)) = 1 := by
  rw [l1, Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

end l1

/-! ### The projection `P_S` and the retry coordinates -/

variable (N : TurnNet V D ℝ)

omit [Fintype V] [Fintype D] [DecidableEq D] in
theorem projS_apply (S : Finset V) (f : D → ℝ) (e : D) :
    N.projS S f e = if N.head e ∈ S then f e else 0 := rfl

omit [Fintype V] [Fintype D] [DecidableEq D] in
theorem projS_sub (S : Finset V) (f g : D → ℝ) :
    N.projS S (f - g) = N.projS S f - N.projS S g := by
  funext e
  simp only [projS, Pi.sub_apply]
  split_ifs <;> simp

omit [Fintype V] [DecidableEq D] in
theorem l1_projS (S : Finset V) (f : D → ℝ) :
    l1 (N.projS S f) = ∑ e, if N.head e ∈ S then |f e| else 0 := by
  simp only [l1, projS]
  exact sum_congr rfl fun e _ => by split_ifs <;> simp

omit [Fintype V] [DecidableEq D] in
theorem l1_projS_le (S : Finset V) (f : D → ℝ) : l1 (N.projS S f) ≤ l1 f := by
  rw [l1_projS]
  exact sum_le_sum fun e _ => by split_ifs <;> simp

omit [Fintype V] in
/-- The mass of `G` on the retry darts at `v = head a`: `∑_{c ≠ a, head c = head a} |G_c|`. -/
def retryMass (a : D) (G : D → ℝ) : ℝ :=
  ∑ c ∈ univ.erase a, if N.head c = N.head a then |G c| else 0

omit [Fintype V] in
theorem retryMass_le_full (a : D) (G : D → ℝ) :
    N.retryMass a G ≤ ∑ c, if N.head c = N.head a then |G c| else 0 :=
  sum_le_sum_of_subset_of_nonneg (subset_univ _) fun c _ _ => by split_ifs <;> simp

omit [Fintype V] in
theorem retryMass_nonneg (a : D) (G : D → ℝ) : 0 ≤ N.retryMass a G :=
  sum_nonneg fun c _ => by split_ifs <;> simp

omit [Fintype V] in
theorem retryMass_le_l1 (a : D) (G : D → ℝ) : N.retryMass a G ≤ l1 G :=
  (N.retryMass_le_full a G).trans (sum_le_sum fun c _ => by split_ifs <;> simp)

omit [Fintype V] in
/-- Disjointness of the direct and retry coordinates: for `v = head a ∉ S`,
`‖P_S G‖₁ + ∑_{c≠a, head c = v} |G_c| ≤ ‖G‖₁`. -/
theorem l1_projS_add_retryMass_le {S : Finset V} {a : D} (h : N.head a ∉ S) (G : D → ℝ) :
    l1 (N.projS S G) + N.retryMass a G ≤ l1 G := by
  have h1 := N.retryMass_le_full a G
  rw [l1_projS]
  calc (∑ e, if N.head e ∈ S then |G e| else 0) + N.retryMass a G
      ≤ (∑ e, if N.head e ∈ S then |G e| else 0) +
          ∑ c, if N.head c = N.head a then |G c| else 0 := by linarith
    _ = ∑ e, ((if N.head e ∈ S then |G e| else 0) +
          if N.head e = N.head a then |G e| else 0) := by rw [sum_add_distrib]
    _ ≤ ∑ e, |G e| := sum_le_sum fun e _ => by
        by_cases he : N.head e ∈ S
        · have : N.head e ≠ N.head a := fun h' => h (h' ▸ he)
          simp [he, this]
        · split_ifs <;> simp

/-! ### Consequences of `Valid` -/

namespace Valid

variable {N} {d : ℕ}

omit [DecidableEq V] [Fintype V] [DecidableEq D] in
theorem d_pos (hN : N.Valid d) : (0 : ℝ) < d := by
  have := hN.two_le
  exact_mod_cast (by omega : 0 < d)

omit [DecidableEq V] [Fintype V] [DecidableEq D] in
theorem two_le_d (hN : N.Valid d) : (2 : ℝ) ≤ d := by exact_mod_cast hN.two_le

omit [DecidableEq V] [Fintype V] [DecidableEq D] in
theorem q_nonneg (hN : N.Valid d) : 0 ≤ 1 - 1 / (d : ℝ) := by
  have h2 := hN.two_le_d
  rw [sub_nonneg, div_le_one (by linarith)]
  linarith

omit [DecidableEq V] [Fintype V] [DecidableEq D] in
theorem q_pos (hN : N.Valid d) : 0 < 1 - 1 / (d : ℝ) := by
  have h2 := hN.two_le_d
  rw [sub_pos, div_lt_one (by linarith)]
  linarith

omit [DecidableEq V] [Fintype V] [DecidableEq D] in
theorem q_lt_one (hN : N.Valid d) : 1 - 1 / (d : ℝ) < 1 := by
  have := hN.d_pos
  have : 0 < 1 / (d : ℝ) := by positivity
  linarith

omit [DecidableEq V] [Fintype V] [DecidableEq D] in
theorem Q_le_one (hN : N.Valid d) (a b : D) : N.Q a b ≤ 1 :=
  (single_le_sum (f := fun b => N.Q a b) (fun b _ => hN.Q_nonneg a b) (mem_univ b)).trans
    (hN.row_le a)

omit [DecidableEq V] [Fintype V] [DecidableEq D] in
theorem sum_Q_nonneg (hN : N.Valid d) (a : D) : 0 ≤ ∑ b, N.Q a b :=
  sum_nonneg fun b _ => hN.Q_nonneg a b

omit [Fintype V] in
/-- The retry sum only sees the retry coordinates: for `Q_ab ≠ 0`,
`|∑_{c≠a} Q_cb G_c| ≤ (1 − 1/d) ∑_{c≠a, head c = head a} |G_c|`. -/
theorem abs_retrySum_le (hN : N.Valid d) {a b : D} (hab : N.Q a b ≠ 0) (G : D → ℝ) :
    |∑ c ∈ univ.erase a, N.Q c b * G c| ≤ (1 - 1 / (d : ℝ)) * N.retryMass a G := by
  rw [retryMass, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c hc => ?_)
  rw [abs_mul, abs_of_nonneg (hN.Q_nonneg c b)]
  by_cases hcb : N.Q c b = 0
  · rw [hcb, zero_mul]
    exact mul_nonneg hN.q_nonneg (by split_ifs <;> simp)
  · have hv : N.head c = N.head a := (hN.Q_support c b hcb).symm.trans (hN.Q_support a b hab)
    rw [if_pos hv]
    exact mul_le_mul_of_nonneg_right (hN.retry_le a b c hab hv (ne_of_mem_erase hc))
      (abs_nonneg _)

omit [Fintype V] in
/-- The same bound without the factor `1 − 1/d`. -/
theorem abs_retrySum_le' (hN : N.Valid d) {a b : D} (hab : N.Q a b ≠ 0) (G : D → ℝ) :
    |∑ c ∈ univ.erase a, N.Q c b * G c| ≤ N.retryMass a G := by
  refine (hN.abs_retrySum_le hab G).trans ?_
  have h0 := N.retryMass_nonneg a G
  have h1 := hN.q_lt_one
  nlinarith

omit [Fintype V] in
/-- Retry sums of a nonnegative vector of norm at most one, for `Q_ab ≠ 0`. -/
theorem retrySum_facts (hN : N.Valid d) {a b : D} (hab : N.Q a b ≠ 0) {G : D → ℝ}
    (hG : ∀ e, 0 ≤ G e) (hG1 : l1 G ≤ 1) :
    0 ≤ ∑ c ∈ univ.erase a, N.Q c b * G c ∧
      ∑ c ∈ univ.erase a, N.Q c b * G c ≤ (1 - 1 / (d : ℝ)) * N.retryMass a G ∧
      N.retryMass a G ≤ 1 := by
  refine ⟨sum_nonneg fun c _ => mul_nonneg (hN.Q_nonneg c b) (hG c), ?_,
    (N.retryMass_le_l1 a G).trans hG1⟩
  exact (le_abs_self _).trans (hN.abs_retrySum_le hab G)

end Valid

/-! ### Unfolding the recursion entrywise -/

/-- The retry sum `∑_{c≠a} Q_cb [firstHit_b(S+v)]_c`, `v = head a`. -/
def retrySum (ρ : D → ℝ) (z : ℝ) (S : Finset V) (a b : D) : ℝ :=
  ∑ c ∈ univ.erase a, N.Q c b * N.firstHit ρ z (insert (N.head a) S) b c

theorem retry_eq_retrySum (S : Finset V) (a b : D) :
    N.retry S a b = N.retrySum (fun _ => 1) 1 S a b := rfl

/-- (2.3)–(2.4) entrywise, for `head a ∉ S`. -/
theorem firstHit_apply_of_notMem (ρ : D → ℝ) (z : ℝ) {S : Finset V} {a : D}
    (h : N.head a ∉ S) (e : D) :
    N.firstHit ρ z S a e = ρ a * ∑ b, N.Q a b * ((1 - z * N.retrySum ρ z S a b)⁻¹ *
      N.projS S (N.firstHit ρ z (insert (N.head a) S) b) e) := by
  rw [firstHit_of_notMem N ρ z h]
  simp only [cont, retrySum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]

/-- The support of a first-hit vector: an exit dart `e ≠ b` has its tail outside `S` (it entered
`S` from outside).  Holds for every `ρ, z`. -/
theorem firstHit_support (hQ : ∀ a b, N.Q a b ≠ 0 → N.tail b = N.head a) (ρ : D → ℝ) (z : ℝ)
    (S : Finset V) (b e : D) (hne : N.firstHit ρ z S b e ≠ 0) : e = b ∨ N.tail e ∉ S := by
  revert b
  refine frozen_induction (P := fun S => ∀ b, N.firstHit ρ z S b e ≠ 0 → e = b ∨ N.tail e ∉ S)
    (fun S ih => ?_) S
  intro b hne
  by_cases hb : N.head b ∈ S
  · rw [firstHit_of_mem N ρ z hb] at hne
    left
    by_contra hcon
    apply hne
    simp [hcon]
  · right
    rw [firstHit_apply_of_notMem N ρ z hb] at hne
    obtain ⟨b', -, hb'⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hne)
    have hQ' : N.Q b b' ≠ 0 := left_ne_zero_of_mul hb'
    have hP := right_ne_zero_of_mul (right_ne_zero_of_mul hb')
    rw [projS_apply] at hP
    split_ifs at hP with heS
    · rcases ih (N.head b) hb b' hP with h | h
      · subst h
        rw [hQ _ _ hQ']
        exact hb
      · exact fun h' => h (mem_insert_of_mem h')
    · exact absurd rfl hP

/-! ### The `z`-marked unsigned walk and the departure count `Tz` -/

/-- The `z`-marked unsigned first hits `firstHit (fun _ => 1) z`; `Fz 1 = Fp`. -/
def Fz (z : ℝ) (S : Finset V) (a : D) : D → ℝ := N.firstHit (fun _ => 1) z S a

theorem Fp_eq_Fz : N.Fp = N.Fz 1 := rfl

/-- The algebraic departure count of Lemma 2.2 (with retry weight `z`):
`Tz S a = 1` if `head a ∈ S`, and otherwise
`Tz S a = (1 − ∑_b Q_ab) + ∑_b Q_ab (1 − z ρ_b)⁻¹ Tz (S+v) b`, `ρ_b = ∑_{c≠a} Q_cb [Fz_b(S+v)]_c`. -/
def Tz (z : ℝ) (S : Finset V) (a : D) : ℝ :=
  if h : N.head a ∈ S then 1
  else (1 - ∑ b, N.Q a b) + ∑ b, N.Q a b *
    ((1 - z * ∑ c ∈ univ.erase a, N.Q c b *
        N.firstHit (fun _ => 1) z (insert (N.head a) S) b c)⁻¹ *
      Tz z (insert (N.head a) S) b)
termination_by Fintype.card V - S.card
decreasing_by
  all_goals
    have h1 : (insert (N.head a) S).card = S.card + 1 := card_insert_of_notMem h
    have h2 : (insert (N.head a) S).card ≤ Fintype.card V := card_le_univ _
    omega

theorem Tz_eq (z : ℝ) (S : Finset V) (a : D) :
    N.Tz z S a = if N.head a ∈ S then 1 else (1 - ∑ b, N.Q a b) + ∑ b, N.Q a b *
      ((1 - z * N.retrySum (fun _ => 1) z S a b)⁻¹ * N.Tz z (insert (N.head a) S) b) := by
  rw [Tz.eq_1]
  split_ifs <;> rfl

/-- The per-turn step of the induction for (I3) (pure arithmetic): if `κ z q = κ − 1`,
`0 ≤ ρ ≤ q φ`, `π + φ ≤ L` and `T ≤ κ − (κ−1) L`, then
`(1 − zρ)⁻¹ T ≤ κ − (κ − 1)(1 − zρ)⁻¹ π`. -/
theorem key_step {κ z q ρ π φ L T : ℝ} (hκ : κ * z * q = κ - 1) (hκ1 : 1 ≤ κ) (hz : 0 ≤ z)
    (hρ : ρ ≤ q * φ) (hπφ : π + φ ≤ L) (hw : 0 < 1 - z * ρ) (hT : T ≤ κ - (κ - 1) * L) :
    (1 - z * ρ)⁻¹ * T ≤ κ - (κ - 1) * ((1 - z * ρ)⁻¹ * π) := by
  have h1 : (κ - 1) * (π + φ) ≤ (κ - 1) * L := mul_le_mul_of_nonneg_left hπφ (by linarith)
  have h2 : κ * z * ρ ≤ (κ - 1) * φ := by
    calc κ * z * ρ ≤ κ * z * (q * φ) :=
          mul_le_mul_of_nonneg_left hρ (mul_nonneg (by linarith) hz)
      _ = (κ * z * q) * φ := by ring
      _ = (κ - 1) * φ := by rw [hκ]
  have key : T + (κ - 1) * π ≤ (1 - z * ρ) * κ := by nlinarith
  have := (inv_mul_le_iff₀ hw).2 key
  calc (1 - z * ρ)⁻¹ * T = (1 - z * ρ)⁻¹ * (T + (κ - 1) * π) - (κ - 1) * ((1 - z * ρ)⁻¹ * π) := by
        ring
    _ ≤ κ - (κ - 1) * ((1 - z * ρ)⁻¹ * π) := by linarith

theorem Fz_apply_of_notMem (z : ℝ) {S : Finset V} {a : D} (h : N.head a ∉ S) (e : D) :
    N.Fz z S a e = ∑ b, N.Q a b * ((1 - z * N.retrySum (fun _ => 1) z S a b)⁻¹ *
      N.projS S (N.Fz z (insert (N.head a) S) b) e) := by
  simp only [Fz]
  rw [firstHit_apply_of_notMem N _ z h, one_mul]

theorem Fz_of_mem (z : ℝ) {S : Finset V} {a : D} (h : N.head a ∈ S) :
    N.Fz z S a = Pi.single a 1 := by
  simp only [Fz, firstHit_of_mem N _ z h, one_smul]

theorem retrySum_one_eq (z : ℝ) (S : Finset V) (a b : D) :
    N.retrySum (fun _ => 1) z S a b =
      ∑ c ∈ univ.erase a, N.Q c b * N.Fz z (insert (N.head a) S) b c := rfl

variable {N} in
/-- **The departure-count induction** ((I1)–(I3) in the proof of Lemma 2.2).  For `1 ≤ z` with
`z (1 − 1/d) < 1` and `κ = (1 − z(1 − 1/d))⁻¹`, for every frozen set `S` and arrival `a`:
`Fz ≥ 0` entrywise, `‖Fz‖₁ ≤ 1`, `1 ≤ Tz` and `Tz ≤ κ − (κ − 1)‖Fz‖₁`. -/
theorem Valid.Fz_main {d : ℕ} (hN : N.Valid d) {z : ℝ} (hz : 1 ≤ z)
    (hzq : z * (1 - 1 / (d : ℝ)) < 1) (S : Finset V) (a : D) :
    (∀ e, 0 ≤ N.Fz z S a e) ∧ l1 (N.Fz z S a) ≤ 1 ∧ 1 ≤ N.Tz z S a ∧
      N.Tz z S a ≤ (1 - z * (1 - 1 / (d : ℝ)))⁻¹ -
        ((1 - z * (1 - 1 / (d : ℝ)))⁻¹ - 1) * l1 (N.Fz z S a) := by
  set q : ℝ := 1 - 1 / (d : ℝ) with hq_def
  set κ : ℝ := (1 - z * q)⁻¹ with hκ_def
  have hq0 : 0 < q := hN.q_pos
  have hw : 0 < 1 - z * q := by linarith
  have hzq0 : 0 < z * q := mul_pos (by linarith) hq0
  have hκ1 : 1 < κ := (one_lt_inv₀ hw).2 (by linarith)
  have hκzq : κ * z * q = κ - 1 := by
    rw [hκ_def]
    field_simp
    ring
  revert a
  refine frozen_induction (P := fun S => ∀ a, (∀ e, 0 ≤ N.Fz z S a e) ∧ l1 (N.Fz z S a) ≤ 1 ∧
      1 ≤ N.Tz z S a ∧ N.Tz z S a ≤ κ - (κ - 1) * l1 (N.Fz z S a)) (fun S ih => ?_) S
  intro a
  by_cases ha : N.head a ∈ S
  · have hF := N.Fz_of_mem z ha
    have hT : N.Tz z S a = 1 := by rw [Tz_eq, if_pos ha]
    refine ⟨fun e => ?_, ?_, ?_, ?_⟩
    · rw [hF, Pi.single_apply]
      split_ifs <;> norm_num
    · rw [hF, l1_single]
    · rw [hT]
    · rw [hT, hF, l1_single]
      linarith
  · have ih' := ih (N.head a) ha
    have hb : ∀ b, N.Q a b ≠ 0 →
        0 < 1 - z * N.retrySum (fun _ => 1) z S a b ∧
        1 ≤ (1 - z * N.retrySum (fun _ => 1) z S a b)⁻¹ * N.Tz z (insert (N.head a) S) b ∧
        (1 - z * N.retrySum (fun _ => 1) z S a b)⁻¹ * N.Tz z (insert (N.head a) S) b ≤
          κ - (κ - 1) * ((1 - z * N.retrySum (fun _ => 1) z S a b)⁻¹ *
            l1 (N.projS S (N.Fz z (insert (N.head a) S) b))) := by
      intro b hab
      obtain ⟨hF0, hF1, hT1, hTκ⟩ := ih' b
      obtain ⟨hρ0, hρφ, hφ1⟩ := hN.retrySum_facts hab hF0 hF1
      rw [← retrySum_one_eq] at hρ0 hρφ
      have hdisj := N.l1_projS_add_retryMass_le ha (N.Fz z (insert (N.head a) S) b)
      have hφ0 := N.retryMass_nonneg a (N.Fz z (insert (N.head a) S) b)
      have hρq : N.retrySum (fun _ => 1) z S a b ≤ q := hρφ.trans (by nlinarith)
      have hzρ : z * N.retrySum (fun _ => 1) z S a b ≤ z * q :=
        mul_le_mul_of_nonneg_left hρq (by linarith)
      have hw' : 0 < 1 - z * N.retrySum (fun _ => 1) z S a b := by linarith
      have hw1 : 1 - z * N.retrySum (fun _ => 1) z S a b ≤ 1 := by nlinarith
      refine ⟨hw', ?_, key_step hκzq hκ1.le (by linarith) hρφ hdisj hw' hTκ⟩
      exact one_le_mul_of_one_le_of_one_le ((one_le_inv₀ hw').2 hw1) hT1
    have hFnn : ∀ e, 0 ≤ N.Fz z S a e := fun e => by
      rw [N.Fz_apply_of_notMem z ha]
      refine sum_nonneg fun b _ => ?_
      by_cases hab : N.Q a b = 0
      · simp [hab]
      · refine mul_nonneg (hN.Q_nonneg a b) (mul_nonneg (inv_nonneg.2 (hb b hab).1.le) ?_)
        rw [projS_apply]
        split_ifs
        · exact (ih' b).1 e
        · exact le_rfl
    have hl1 : l1 (N.Fz z S a) = ∑ b, N.Q a b * ((1 - z * N.retrySum (fun _ => 1) z S a b)⁻¹ *
        l1 (N.projS S (N.Fz z (insert (N.head a) S) b))) := by
      rw [l1_eq_sum_of_nonneg hFnn, Finset.sum_congr rfl fun e _ => N.Fz_apply_of_notMem z ha e,
        Finset.sum_comm]
      refine sum_congr rfl fun b _ => ?_
      rw [← mul_sum, ← mul_sum, l1_eq_sum_of_nonneg]
      intro e
      rw [projS_apply]
      split_ifs
      · exact (ih' b).1 e
      · exact le_rfl
    have hT := N.Tz_eq z S a
    rw [if_neg ha] at hT
    have hsum1 : ∑ b, N.Q a b ≤ ∑ b, N.Q a b *
        ((1 - z * N.retrySum (fun _ => 1) z S a b)⁻¹ * N.Tz z (insert (N.head a) S) b) :=
      sum_le_sum fun b _ => by
        by_cases hab : N.Q a b = 0
        · simp [hab]
        · exact le_mul_of_one_le_right (hN.Q_nonneg a b) (hb b hab).2.1
    have hsum2 : ∑ b, N.Q a b *
        ((1 - z * N.retrySum (fun _ => 1) z S a b)⁻¹ * N.Tz z (insert (N.head a) S) b) ≤
        κ * ∑ b, N.Q a b - (κ - 1) * l1 (N.Fz z S a) := by
      rw [hl1, mul_sum, mul_sum, ← sum_sub_distrib]
      refine sum_le_sum fun b _ => ?_
      by_cases hab : N.Q a b = 0
      · simp [hab]
      · have h1 := mul_le_mul_of_nonneg_left (hb b hab).2.2 (hN.Q_nonneg a b)
        nlinarith
    have hrow := hN.row_le a
    have hQs := hN.sum_Q_nonneg a
    have hTge : 1 ≤ N.Tz z S a := by rw [hT]; linarith
    have hTle : N.Tz z S a ≤ κ - (κ - 1) * l1 (N.Fz z S a) := by
      rw [hT]
      have : (1 - ∑ b, N.Q a b) ≤ κ * (1 - ∑ b, N.Q a b) := by nlinarith
      nlinarith
    refine ⟨hFnn, ?_, hTge, hTle⟩
    have h := hTge.trans hTle
    by_contra hcon
    have hcon' : 1 < l1 (N.Fz z S a) := lt_of_not_ge hcon
    nlinarith [mul_pos (sub_pos.2 hκ1) (sub_pos.2 hcon')]

/-! ### The unsigned walk: `Fp` and the retry probability `p_ab(S)` -/

namespace Valid

variable {N} {d : ℕ}

omit [DecidableEq V] [Fintype V] [DecidableEq D] in
theorem one_mul_q_lt (hN : N.Valid d) : (1 : ℝ) * (1 - 1 / (d : ℝ)) < 1 := by
  rw [one_mul]
  exact hN.q_lt_one

/-- `Fp ≥ 0` entrywise. -/
theorem Fp_nonneg (hN : N.Valid d) (S : Finset V) (a e : D) : 0 ≤ N.Fp S a e :=
  (hN.Fz_main le_rfl hN.one_mul_q_lt S a).1 e

/-- `‖Fp_a(S)‖₁ ≤ 1`. -/
theorem l1_Fp_le (hN : N.Valid d) (S : Finset V) (a : D) : l1 (N.Fp S a) ≤ 1 :=
  (hN.Fz_main le_rfl hN.one_mul_q_lt S a).2.1

/-- `0 ≤ p_ab(S)`. -/
theorem retry_nonneg (hN : N.Valid d) (S : Finset V) (a b : D) : 0 ≤ N.retry S a b :=
  sum_nonneg fun c _ => mul_nonneg (hN.Q_nonneg c b) (hN.Fp_nonneg _ _ _)

/-- `p_ab(S) ≤ 1` (for every turn). -/
theorem retry_le_one (hN : N.Valid d) (S : Finset V) (a b : D) : N.retry S a b ≤ 1 := by
  have h1 := hN.l1_Fp_le (insert (N.head a) S) b
  rw [l1_eq_sum_of_nonneg (hN.Fp_nonneg _ b)] at h1
  refine le_trans ?_ h1
  calc N.retry S a b ≤ ∑ c ∈ univ.erase a, N.Fp (insert (N.head a) S) b c :=
        sum_le_sum fun c _ => mul_le_of_le_one_left (hN.Fp_nonneg _ _ _) (hN.Q_le_one c b)
    _ ≤ ∑ c, N.Fp (insert (N.head a) S) b c :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun c _ _ => hN.Fp_nonneg _ _ _

/-- `p_ab(S) ≤ 1 − 1/d` when `Q_ab ≠ 0` (paper: "In particular `p_ab(S) ≤ 1 − 1/d`"). -/
theorem retry_le_q (hN : N.Valid d) {a b : D} (hab : N.Q a b ≠ 0) (S : Finset V) :
    N.retry S a b ≤ 1 - 1 / (d : ℝ) := by
  obtain ⟨-, h, h1⟩ := hN.retrySum_facts hab (hN.Fp_nonneg (insert (N.head a) S) b)
    (hN.l1_Fp_le _ b)
  refine h.trans ?_
  have := hN.q_nonneg
  nlinarith

/-- `1 − p_ab(S) ≥ 1/d > 0` when `Q_ab ≠ 0`. -/
theorem one_sub_retry_pos (hN : N.Valid d) {a b : D} (hab : N.Q a b ≠ 0) (S : Finset V) :
    0 < 1 - N.retry S a b := by
  have := hN.retry_le_q hab S
  have := hN.q_lt_one
  linarith

/-- The signed retry sum is dominated by the unsigned one, given `|F| ≤ Fp` one level up. -/
theorem abs_retrySum_F_le_of (hN : N.Valid d) {S : Finset V} {a b : D}
    (h : ∀ c, |N.F (insert (N.head a) S) b c| ≤ N.Fp (insert (N.head a) S) b c) :
    |N.retrySum N.r (-1) S a b| ≤ N.retry S a b := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ => ?_)
  rw [abs_mul, abs_of_nonneg (hN.Q_nonneg c b)]
  exact mul_le_mul_of_nonneg_left (h c) (hN.Q_nonneg c b)

/-- `|F_a(S)| ≤ Fp_a(S)` entrywise (the signed walk is dominated by the unsigned one). -/
theorem abs_F_le_Fp (hN : N.Valid d) (S : Finset V) (a e : D) : |N.F S a e| ≤ N.Fp S a e := by
  revert a e
  refine frozen_induction (P := fun S => ∀ a e, |N.F S a e| ≤ N.Fp S a e) (fun S ih => ?_) S
  intro a e
  by_cases ha : N.head a ∈ S
  · simp only [F, Fp, firstHit_of_mem N _ _ ha, Pi.smul_apply, smul_eq_mul, one_mul]
    rw [abs_mul]
    have h0 : 0 ≤ (Pi.single a (1 : ℝ) : D → ℝ) e := by
      rw [Pi.single_apply]
      split_ifs <;> norm_num
    rw [abs_of_nonneg h0]
    exact mul_le_of_le_one_left h0 (hN.r_abs a)
  · have ih' := ih (N.head a) ha
    simp only [F, Fp]
    rw [firstHit_apply_of_notMem N _ _ ha, firstHit_apply_of_notMem N _ _ ha, one_mul, abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (hN.r_abs a)).trans
      ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_))
    by_cases hab : N.Q a b = 0
    · simp [hab]
    · rw [abs_mul, abs_of_nonneg (hN.Q_nonneg a b), abs_mul]
      have hσ := hN.abs_retrySum_F_le_of (S := S) (a := a) (b := b) (fun c => ih' b c)
      have hp := hN.one_sub_retry_pos hab S
      rw [retry_eq_retrySum] at hσ hp
      have hpos : 0 < 1 - -1 * N.retrySum N.r (-1) S a b := by
        have := neg_abs_le (N.retrySum N.r (-1) S a b)
        linarith
      refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (abs_nonneg _) ?_) (hN.Q_nonneg a b)
      · rw [abs_of_pos (inv_pos.2 hpos), one_mul]
        refine inv_anti₀ hp ?_
        have := neg_abs_le (N.retrySum N.r (-1) S a b)
        linarith
      · rw [projS_apply, projS_apply]
        split_ifs
        · exact ih' b e
        · simp
      · rw [one_mul]
        exact inv_nonneg.2 hp.le

/-- `‖F_a(S)‖₁ ≤ 1`. -/
theorem l1_F_le (hN : N.Valid d) (S : Finset V) (a : D) : l1 (N.F S a) ≤ 1 := by
  refine le_trans ?_ (hN.l1_Fp_le S a)
  rw [l1_eq_sum_of_nonneg (hN.Fp_nonneg S a)]
  exact sum_le_sum fun e _ => hN.abs_F_le_Fp S a e

/-- `|∑_{c≠a} Q_cb [F_b(S+v)]_c| ≤ p_ab(S)` (paper: `Q_cb |[F_b(S+v)]_c| ≤ p_ab(S)`). -/
theorem abs_retrySum_F_le (hN : N.Valid d) (S : Finset V) (a b : D) :
    |∑ c ∈ univ.erase a, N.Q c b * N.F (insert (N.head a) S) b c| ≤ N.retry S a b :=
  hN.abs_retrySum_F_le_of fun c => hN.abs_F_le_Fp _ b c

/-- The signed divisor: `1 + ∑_{c≠a} Q_cb [F_b(S+v)]_c ≥ 1 − p_ab(S) ≥ 1/d` when `Q_ab ≠ 0`. -/
theorem signedDiv_ge (hN : N.Valid d) {a b : D} (hab : N.Q a b ≠ 0) (S : Finset V) :
    1 - N.retry S a b ≤ 1 + ∑ c ∈ univ.erase a, N.Q c b * N.F (insert (N.head a) S) b c ∧
      1 / (d : ℝ) ≤ 1 + ∑ c ∈ univ.erase a, N.Q c b * N.F (insert (N.head a) S) b c := by
  have h1 := hN.abs_retrySum_F_le S a b
  have h2 := hN.retry_le_q hab S
  have h3 := neg_abs_le (∑ c ∈ univ.erase a, N.Q c b * N.F (insert (N.head a) S) b c)
  constructor <;> linarith

/-- The retry coordinate `a` itself is never hit: `[F_b(S+v)]_a = 0` when `tail a ∈ S` and
`Q_ab ≠ 0` (so excluding `c = a` in the retry sum loses nothing for the exact recursion). -/
theorem firstHit_retry_self (hN : N.Valid d) (ρ : D → ℝ) (z : ℝ) {S : Finset V} {a b : D}
    (ha : N.tail a ∈ S) (hab : N.Q a b ≠ 0) :
    N.firstHit ρ z (insert (N.head a) S) b a = 0 := by
  by_contra hne
  rcases N.firstHit_support hN.Q_support ρ z _ b a hne with h | h
  · subst h
    exact hN.noLoop a (hN.Q_support a a hab)
  · exact h (mem_insert_of_mem ha)

end Valid

end TurnNet

end CriticalCounting.Walks.Ising
