import CritFPTAS.engaDefsEng

/-!
# enga node `engAM_time_le` (Node E-TIME: the polynomial time of the engine mirror)

Frozen statement: `lean/CritFPTAS/EngANodes.lean`, theorem `CritFPTAS.EngA.engAM_time_le` (v1);
its type is `P_engAM_time_le` (`engaDefsEng.lean`; the skeleton checks
`example : P_engAM_time_le := @engAM_time_le`). Proved here as

  `N.engAM_time_le : P_stepM_time_le → P_step_grid → P_step_length_le → P_engAM_vals →
    P_engAM_time_le`,

assuming the nodes `stepM_time_le` (E-T-STEP), `step_grid` (E-GRID), `step_length_le` (E-LEN)
and `engAM_vals` (E-VALS), as the plan allows (`reports/ENGA-design.md` §12.5.3). The frozen
statement restated verbatim with these four hypotheses is `N.engAM_time_le_proof`.

Source (COMPUTABLE-SIMPLIFIED.md §3 Step 3): "`engA_spec`: … with size and time bounds";
contact.md §5.9: "Engine A: at most `s` cuts × `|darts|·|Ξ|` states × `(M_A|L|(d+2))²` Gram
entries per state × an avoidance DP …".

## Proof

Let `B = s + L + M + |U| + nE + |start| + size D + cI + ceU + ceX + 2` (the base of the frozen
bound) and let `C₀` be the exponent of `stepM_time_le`. The exponent is `C = 5·C₀ + 26`.

* **Run invariant** (`inv_step`, `run_inv`): at cut `k` the records lie on grids `Q, W` with
  `size Q ≤ size D + k(size L + size M)`, `size W ≤ (k+1)·size D`, erased sets of length
  `≤ e ≤ (k+1)·nE`, mass `≤ 1` and length `≤ |start| + |U|·M`. At `k = 0` take `Q = W = D`,
  `e = nE` (`Inst.Valid`, `ErsLE`). One cut maps `(Q, W, e)` to `(Q·L·M, W·D, e + nE)`
  (`step_grid`), and the length is `≤ |U|·M` (`step_length_le`). If `M = 0` the records are `[]`
  after the cut (`step_grid`: length `≤ |recs|·L·0`), and `Q = W = 1`, `e = 0` serve.
* **Cost of the cuts** (`run_time`): the mirror's records are the pure ones (`engAM_vals`, the
  `stepM` clause), so each cut costs `≤ (… )^{C₀} ≤ (B⁵)^{C₀}` by `stepM_time_le` (every summand
  of its base is `≤ B` or `≤ B²`), plus `addN j 1`, which costs `size j + 2 ≤ s + 2`.
* **Final sum** (`sumL`): the records after `s` cuts are `runFrom I M 0 s start` (`engAM_vals`,
  the `runFromM` clause); every summand `m·w·fin(u)` lies on the grid `Q·W·D` with modulus `≤ 1`,
  every suffix sum on the same grid with modulus `≤ |records|` (`OnGrid.list_sum`), so
  `sumL_time_le` applies with `S = |records| + 2(size Q + size W + size D)`; each summand costs
  `cI + 2(2S+1)²` (`finM`, two `mulQ`).
* **Assembly**: `castQ L`, `castQ M`, the cuts and the sum, each `≤ B^{5C₀+25}`; total
  `≤ B^{5C₀+26}` (`pw_add`, `pw_mul`, `pw_mono`: `B ≥ 2`).

## Reuse

Previous project (`Ising/Cost/TimeM.lean`): `time_bind`, `val_bind`, `time_charge`, `val_charge`,
`sumL_time_le`, `size_mul_le`, `size_le_self`, `size_one`, `sizeQ_mul_le`; (`Walks/Cost/HCBase.lean`):
`OnGrid`, `OnGrid.sizeQ_le`, `OnGrid.mul`, `OnGrid.list_sum`, `OnGrid.mono`, `gsz`,
`hc_sum_map_le_mul`. Mathlib/core: `Nat.size_pos`, `Nat.pow_le_pow_left`, `Nat.pow_le_pow_right`,
`Nat.one_le_pow`, `pow_succ`, `pow_add`, `pow_mul`, `List.mem_of_mem_drop`, `List.length_drop`.
-/

namespace CritFPTAS.EngA.N

open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM CriticalCounting.Walks.Cost
open CritFPTAS.EngA

/-! ## Powers of a base `B ≥ 2` -/

private theorem pw_mono {B a b x : ℕ} (hB : 1 ≤ B) (hx : x ≤ B ^ a) (hab : a ≤ b) :
    x ≤ B ^ b :=
  hx.trans (Nat.pow_le_pow_right hB hab)

private theorem pw_of_le {B a x : ℕ} (hB : 1 ≤ B) (hx : x ≤ B) (ha : 1 ≤ a) : x ≤ B ^ a :=
  pw_mono hB (by rwa [pow_one]) ha

private theorem pw_add {B a b x y : ℕ} (hB : 2 ≤ B) (hx : x ≤ B ^ a) (hy : y ≤ B ^ a)
    (hab : a + 1 ≤ b) : x + y ≤ B ^ b := by
  have h1 : B ^ a * 2 ≤ B ^ a * B := Nat.mul_le_mul_left _ hB
  have h2 : B ^ (a + 1) ≤ B ^ b := Nat.pow_le_pow_right (by omega) hab
  rw [pow_succ] at h2
  omega

private theorem pw_mul {B a b c x y : ℕ} (hB : 1 ≤ B) (hx : x ≤ B ^ a) (hy : y ≤ B ^ b)
    (hab : a + b ≤ c) : x * y ≤ B ^ c :=
  (Nat.mul_le_mul hx hy).trans (by rw [← pow_add]; exact Nat.pow_le_pow_right hB hab)

section Helpers

variable {U X : Type} [DecidableEq U] [DecidableEq X]

/-- **The run invariant, one cut** (from `step_grid` and `step_length_le`). -/
theorem engAM_time_le_inv_step [Fintype U] (H_step_grid : P_step_grid)
    (H_step_length_le : P_step_length_le) (I : Inst U X) (D nE M n0 : ℕ) (hL : 0 < I.L)
    (hD : 0 < D) (hwt : ∀ j u ℓ, OnGrid D 1 (I.wt j u ℓ))
    (hers : ∀ u ℓ, (I.ers u ℓ).length ≤ nE) (k j r : ℕ) (recs : List (Rec U X))
    (h : ∃ Q W e : ℕ, 0 < Q ∧ 0 < W ∧ Nat.size Q ≤ Nat.size D + k * (Nat.size I.L + Nat.size M) ∧
      Nat.size W ≤ (k + 1) * Nat.size D ∧ e ≤ (k + 1) * nE ∧
      (∀ c ∈ recs, OnGrid Q 1 c.m ∧ 0 ≤ c.m ∧ OnGrid W 1 c.w ∧ c.E.length ≤ e) ∧
      mass recs ≤ 1 ∧ recs.length ≤ n0 + Fintype.card U * M) :
    ∃ Q W e : ℕ, 0 < Q ∧ 0 < W ∧
      Nat.size Q ≤ Nat.size D + (k + 1) * (Nat.size I.L + Nat.size M) ∧
      Nat.size W ≤ (k + 1 + 1) * Nat.size D ∧ e ≤ (k + 1 + 1) * nE ∧
      (∀ c ∈ step I M j r recs, OnGrid Q 1 c.m ∧ 0 ≤ c.m ∧ OnGrid W 1 c.w ∧ c.E.length ≤ e) ∧
      mass (step I M j r recs) ≤ 1 ∧ (step I M j r recs).length ≤ n0 + Fintype.card U * M := by
  obtain ⟨Q, W, e, hQ, hW, hsQ, hsW, he, hrec, hmass, -⟩ := h
  obtain ⟨hg1, hg2, hg3⟩ := H_step_grid I D nE M j r Q W e hwt hers recs hrec hmass
  have hl := H_step_length_le I M j r recs
  have hDs : 1 ≤ Nat.size D := Nat.size_pos.2 hD
  have ek : (k + 1 + 1) * Nat.size D = (k + 1) * Nat.size D + Nat.size D := by ring
  have ek' : (k + 1) * (Nat.size I.L + Nat.size M) =
      k * (Nat.size I.L + Nat.size M) + (Nat.size I.L + Nat.size M) := by ring
  have ee : (k + 1 + 1) * nE = (k + 1) * nE + nE := by ring
  rcases Nat.eq_zero_or_pos M with hM | hM
  · have h0 : recs.length * I.L * M = 0 := by rw [hM, Nat.mul_zero]
    have hnil : step I M j r recs = [] := List.eq_nil_of_length_eq_zero (by omega)
    refine ⟨1, 1, 0, Nat.one_pos, Nat.one_pos, ?_, ?_, Nat.zero_le _, ?_, ?_, ?_⟩
    · rw [size_one]; omega
    · rw [size_one]; omega
    · simp [hnil]
    · simp [hnil, mass]
    · simp [hnil]
  · refine ⟨Q * I.L * M, W * D, e + nE, Nat.mul_pos (Nat.mul_pos hQ hL) hM, Nat.mul_pos hW hD,
      ?_, ?_, by omega, hg1, hg2, by omega⟩
    · have h1 := size_mul_le (Q * I.L) M
      have h2 := size_mul_le Q I.L
      omega
    · have h1 := size_mul_le W D
      omega

/-- **The run invariant along `runFrom`** (any predicate preserved by one cut). -/
theorem engAM_time_le_run_inv (I : Inst U X) (M : ℕ) (P : ℕ → List (Rec U X) → Prop)
    (hP : ∀ k r recs, P k recs → P (k + 1) (step I M k r recs)) :
    ∀ r k recs, P k recs → P (k + r) (runFrom I M k r recs) := by
  intro r
  induction r with
  | zero => intro k recs h; simpa [runFrom] using h
  | succ r ih =>
    intro k recs h
    have h' := ih (k + 1) (step I M k r recs) (hP k r recs h)
    rw [show k + (r + 1) = k + 1 + r by omega]
    simp only [runFrom]
    exact h'

/-- **The cost of the cuts**: `r` cuts from cut `k`, each costing `≤ T` while the invariant
holds, plus the counter increment `addN k 1`. -/
theorem engAM_time_le_run_time (H_engAM_vals : P_engAM_vals) (I : Inst U X) (IM : InstM I)
    (cI : ℕ) (hIM : IM.Honest cI) (M s T : ℕ) (P : ℕ → List (Rec U X) → Prop)
    (hP : ∀ k r recs, P k recs → P (k + 1) (step I M k r recs))
    (hT : ∀ k r recs, k + r + 1 ≤ s → P k recs →
      (stepM I IM.nextM IM.arrM IM.ersM IM.wtM IM.ceU IM.ceX (I.L : ℚ) (M : ℚ) M k r
        recs).time ≤ T) :
    ∀ r k recs, k + r ≤ s → P k recs →
      (runFromM I IM.nextM IM.arrM IM.ersM IM.wtM IM.ceU IM.ceX (I.L : ℚ) (M : ℚ) M k r
        recs).time ≤ r * (T + s + 2) := by
  have hstep := (H_engAM_vals I IM cI hIM).2.2.2.2.2.1
  intro r
  induction r with
  | zero => intro k recs _ _; simp [runFromM]
  | succ r ih =>
    intro k recs hk hPk
    simp only [runFromM, time_bind, addN, time_charge, val_charge, hstep]
    have h1 := hT k r recs (by omega) hPk
    have h2 := ih (k + 1) (step I M k r recs) (by omega) (hP k r recs hPk)
    have h3 : sizeN k ≤ k := size_le_self k
    have h4 : sizeN 1 = 1 := size_one
    have h5 : (r + 1) * (T + s + 2) = r * (T + s + 2) + (T + s + 2) := by ring
    omega

omit [DecidableEq U] [DecidableEq X] in
/-- **The cost of the final sum** `Σ m · w · fin(u)` over records on the grids `Q` (masses) and
`W` (weights), with the final weights on `D`. -/
theorem engAM_time_le_sumL (I : Inst U X) (finM : U → TimeM ℚ) (cI : ℕ)
    (hfv : ∀ u, (finM u).val = I.fin u) (hft : ∀ u, (finM u).time ≤ cI)
    (Q W D : ℕ) (hQ : 0 < Q) (hW : 0 < W) (hD : 0 < D)
    (hfin : ∀ u, OnGrid D 1 (I.fin u)) (R : List (Rec U X))
    (hR : ∀ c ∈ R, OnGrid Q 1 c.m ∧ OnGrid W 1 c.w) :
    (sumL (fun c => do
        let f ← finM c.u
        let x ← mulQ c.m c.w
        mulQ x f) R).time ≤
      R.length * (cI + 3 * (2 * (R.length + 2 * (Nat.size Q + Nat.size W + Nat.size D)) + 1) ^ 2) := by
  obtain ⟨S, hS⟩ : ∃ S, S = R.length + 2 * (Nat.size Q + Nat.size W + Nat.size D) := ⟨_, rfl⟩
  rw [← hS]
  have hQWD : Nat.size (Q * W * D) ≤ Nat.size Q + Nat.size W + Nat.size D := by
    have h1 := size_mul_le (Q * W) D
    have h2 := size_mul_le Q W
    omega
  have hpos : 0 < Q * W * D := Nat.mul_pos (Nat.mul_pos hQ hW) hD
  have hgrid : ∀ c ∈ R, OnGrid (Q * W * D) 1 (c.m * c.w * I.fin c.u) := by
    intro c hc
    have h := ((hR c hc).1.mul (hR c hc).2).mul (hfin c.u)
    simpa using h
  have hgsz : ∀ {G : ℕ} {x : ℚ}, 0 < G → OnGrid G 1 x → sizeQ x ≤ 2 * Nat.size G := by
    intro G x hG h
    have := h.sizeQ_le hG
    simp only [gsz, one_mul] at this
    omega
  have hlenS : Nat.size R.length ≤ R.length := size_le_self _
  refine (sumL_time_le _ R S ?_ ?_).trans ?_
  · intro c hc
    simp only [val_bind, mulQ, val_charge, hfv]
    have := hgsz hpos (hgrid c hc)
    omega
  · intro j
    simp only [val_bind, mulQ, val_charge, hfv]
    have hg : OnGrid (Q * W * D) R.length
        ((R.drop j).map fun c => c.m * c.w * I.fin c.u).sum := by
      refine (OnGrid.list_sum (B := 1) ?_).mono ?_
      · intro x hx
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
        exact hgrid c (List.mem_of_mem_drop hc)
      · simp only [List.length_map, List.length_drop]
        omega
    have h1 := hg.sizeQ_le hpos
    have h2 := size_mul_le R.length (Q * W * D)
    simp only [gsz] at h1
    omega
  · refine le_trans (Nat.add_le_add_right
      (hc_sum_map_le_mul _ _ (c := cI + 2 * (2 * S + 1) ^ 2) ?_) _) (le_of_eq (by ring))
    intro a ha
    simp only [time_bind, mulQ, time_charge, val_charge, hfv]
    have h1 := hft a.u
    have hm := hgsz hQ (hR a ha).1
    have hw := hgsz hW (hR a ha).2
    have hf := hgsz hD (hfin a.u)
    have hmw := sizeQ_mul_le a.m a.w
    have e1 : (sizeQ a.m + sizeQ a.w + 1) ^ 2 ≤ (2 * S + 1) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    have e2 : (sizeQ (a.m * a.w) + sizeQ (I.fin a.u) + 1) ^ 2 ≤ (2 * S + 1) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    omega

end Helpers

/-- **Node E-TIME (time of the mirror).** COMPUTABLE-SIMPLIFIED.md §3 Step 3: "`engA_spec`: …
with size and time bounds"; contact.md §5.9: "Engine A: at most `s` cuts × `|darts|·|Ξ|` states
× `(M_A|L|(d+2))²` Gram entries per state × an avoidance DP …". From E-T-STEP, E-GRID, E-LEN and
E-VALS. -/
theorem engAM_time_le (H_stepM_time_le : P_stepM_time_le) (H_step_grid : P_step_grid)
    (H_step_length_le : P_step_length_le) (H_engAM_vals : P_engAM_vals) : P_engAM_time_le := by
  obtain ⟨C0, hS⟩ := H_stepM_time_le
  refine ⟨5 * C0 + 26, ?_⟩
  intro U X _ _ _ I IM start M D nE cI hv hE hIM
  obtain ⟨B, hB⟩ : ∃ B, B = I.s + I.L + M + Fintype.card U + nE + start.length + Nat.size D +
      cI + IM.ceU + IM.ceX + 2 := ⟨_, rfl⟩
  rw [← hB]
  have hB2 : 2 ≤ B := by omega
  have hB1 : 1 ≤ B := by omega
  have hBB : B ≤ B * B := by
    have := Nat.mul_le_mul_left B hB1
    omega
  have hsL : Nat.size I.L ≤ I.L := size_le_self _
  have hsM : Nat.size M ≤ M := size_le_self _
  -- the run invariant
  obtain ⟨P, hP⟩ : ∃ P : ℕ → List (Rec U X) → Prop, P = fun k recs => ∃ Q W e : ℕ, 0 < Q ∧
      0 < W ∧ Nat.size Q ≤ Nat.size D + k * (Nat.size I.L + Nat.size M) ∧
      Nat.size W ≤ (k + 1) * Nat.size D ∧ e ≤ (k + 1) * nE ∧
      (∀ c ∈ recs, OnGrid Q 1 c.m ∧ 0 ≤ c.m ∧ OnGrid W 1 c.w ∧ c.E.length ≤ e) ∧
      mass recs ≤ 1 ∧ recs.length ≤ start.length + Fintype.card U * M := ⟨_, rfl⟩
  have hPstep : ∀ k r recs, P k recs → P (k + 1) (step I M k r recs) := by
    intro k r recs h
    subst hP
    exact engAM_time_le_inv_step H_step_grid H_step_length_le I D nE M start.length hv.L_pos
      hv.D_pos hv.wt_grid hE.1 k k r recs h
  have hP0 : P 0 start := by
    subst hP
    refine ⟨D, D, nE, hv.D_pos, hv.D_pos, by simp, by simp, by simp, fun c hc =>
      ⟨(hv.start_m c hc).1, (hv.start_m c hc).2, hv.start_w c hc, hE.2 c hc⟩, hv.mass_le,
      by omega⟩
  -- one cut costs at most `B ^ (5 * C0)`
  have hT : ∀ k r recs, k + r + 1 ≤ I.s → P k recs →
      (stepM I IM.nextM IM.arrM IM.ersM IM.wtM IM.ceU IM.ceX (I.L : ℚ) (M : ℚ) M k r
        recs).time ≤ B ^ (5 * C0) := by
    intro k r recs hkr h
    subst hP
    obtain ⟨Q, W, e, hQ, hW, hsQ, hsW, he, hrec, hmass, hlen⟩ := h
    refine (hS U X I IM cI D nE hIM hv.L_pos hv.D_pos hv.wt_grid hE.1 M k r recs Q W e hQ hW
      hrec hmass).trans ?_
    rw [pow_mul]
    apply Nat.pow_le_pow_left
    have hp1 : Fintype.card U * M ≤ B * B := Nat.mul_le_mul (by omega) (by omega)
    have hp2 : (k + 1) * nE ≤ B * B := Nat.mul_le_mul (by omega) (by omega)
    have hp3 : k * (Nat.size I.L + Nat.size M) ≤ B * B := Nat.mul_le_mul (by omega) (by omega)
    have hp4 : (k + 1) * Nat.size D ≤ B * B := Nat.mul_le_mul (by omega) (by omega)
    have hp6 : 8 * (B * B) ≤ B ^ 5 := by
      have h8 : 2 ^ 3 ≤ B ^ 3 := Nat.pow_le_pow_left hB2 3
      calc 8 * (B * B) ≤ B ^ 3 * (B * B) := Nat.mul_le_mul_right _ (by simpa using h8)
        _ = B ^ 5 := by ring
    omega
  have hrunT := engAM_time_le_run_time H_engAM_vals I IM cI hIM M I.s (B ^ (5 * C0)) P hPstep hT
    I.s 0 start (by omega) hP0
  have hR := engAM_time_le_run_inv I M P hPstep I.s 0 start hP0
  rw [Nat.zero_add] at hR
  subst hP
  obtain ⟨Q, W, e, hQ, hW, hsQ, hsW, he, hrec, hmass, hlen⟩ := hR
  have hsum := engAM_time_le_sumL I IM.finM cI hIM.fin_val hIM.fin_time Q W D hQ hW hv.D_pos
    hv.fin_grid (runFrom I M 0 I.s start) (fun c hc => ⟨(hrec c hc).1, (hrec c hc).2.2.1⟩)
  have hrun := (H_engAM_vals I IM cI hIM).2.2.2.2.2.2 M 0 I.s start
  simp only [engAM, time_bind, castQ, time_charge, val_charge]
  rw [hrun]
  -- bounds on the pieces
  have hsD : Nat.size D ≤ B := by omega
  have hs_ : I.s ≤ B := by omega
  have hUM : Fintype.card U * M ≤ B ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  have hlen3 : (runFrom I M 0 I.s start).length ≤ B ^ 3 :=
    hlen.trans (pw_add hB2 (pw_of_le hB1 (by omega) (by norm_num)) hUM (by norm_num))
  have hq1 : I.s * (Nat.size I.L + Nat.size M) ≤ B ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  have hQ3 : Nat.size Q ≤ B ^ 3 :=
    hsQ.trans (pw_add hB2 (pw_of_le hB1 hsD (by norm_num)) hq1 (by norm_num))
  have hw1 : (I.s + 1) * Nat.size D ≤ B ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul (by omega) hsD
  have hW3 : Nat.size W ≤ B ^ 3 := hsW.trans (pw_mono hB1 hw1 (by norm_num))
  have hD3 : Nat.size D ≤ B ^ 3 := pw_of_le hB1 hsD (by norm_num)
  have hG4 : Nat.size Q + Nat.size W ≤ B ^ 4 := pw_add hB2 hQ3 hW3 (by norm_num)
  have hG : Nat.size Q + Nat.size W + Nat.size D ≤ B ^ 5 :=
    pw_add hB2 hG4 (pw_mono hB1 hD3 (by norm_num)) (by norm_num)
  have hG6 : 2 * (Nat.size Q + Nat.size W + Nat.size D) ≤ B ^ 6 := by
    have : (Nat.size Q + Nat.size W + Nat.size D) + (Nat.size Q + Nat.size W + Nat.size D) ≤
        B ^ 6 := pw_add hB2 hG hG (by norm_num)
    omega
  have hS7 : (runFrom I M 0 I.s start).length +
      2 * (Nat.size Q + Nat.size W + Nat.size D) ≤ B ^ 7 :=
    pw_add hB2 (pw_mono hB1 hlen3 (by norm_num)) hG6 (by norm_num)
  set S := (runFrom I M 0 I.s start).length + 2 * (Nat.size Q + Nat.size W + Nat.size D)
    with hSdef
  have hV : 2 * S + 1 ≤ B ^ 9 := by
    have h1 : 2 * S ≤ B ^ 8 := by
      have : S + S ≤ B ^ 8 := pw_add hB2 hS7 hS7 (by norm_num)
      omega
    have h2 : 1 ≤ B ^ 8 := Nat.one_le_pow _ _ (by omega)
    exact pw_add hB2 h1 h2 (by norm_num)
  have hV2 : (2 * S + 1) ^ 2 ≤ B ^ 18 := by
    rw [sq]; exact pw_mul hB1 hV hV (by norm_num)
  have hV3 : cI + 3 * (2 * S + 1) ^ 2 ≤ B ^ 21 := by
    have h1 : (2 * S + 1) ^ 2 + (2 * S + 1) ^ 2 ≤ B ^ 19 := pw_add hB2 hV2 hV2 (by norm_num)
    have h2 : (2 * S + 1) ^ 2 + (2 * S + 1) ^ 2 + (2 * S + 1) ^ 2 ≤ B ^ 20 :=
      pw_add hB2 h1 (pw_mono hB1 hV2 (by norm_num)) (by norm_num)
    have h3 : cI ≤ B ^ 20 := pw_of_le hB1 (by omega) (by norm_num)
    have : cI + ((2 * S + 1) ^ 2 + (2 * S + 1) ^ 2 + (2 * S + 1) ^ 2) ≤ B ^ 21 :=
      pw_add hB2 h3 h2 (by norm_num)
    omega
  have hsumB : (runFrom I M 0 I.s start).length * (cI + 3 * (2 * S + 1) ^ 2) ≤
      B ^ (5 * C0 + 24) :=
    pw_mul hB1 hlen3 hV3 (by omega)
  have hrunB : I.s * (B ^ (5 * C0) + I.s + 2) ≤ B ^ (5 * C0 + 24) := by
    have h1 : B ^ (5 * C0) ≤ B ^ (5 * C0 + 1) := Nat.pow_le_pow_right hB1 (by omega)
    have h2 : I.s + 2 ≤ B ^ (5 * C0 + 1) := pw_of_le hB1 (by omega) (by omega)
    have h3 : B ^ (5 * C0) + (I.s + 2) ≤ B ^ (5 * C0 + 2) := pw_add hB2 h1 h2 (by omega)
    have h3' : B ^ (5 * C0) + I.s + 2 ≤ B ^ (5 * C0 + 2) := by omega
    exact pw_mul hB1 (pw_of_le hB1 hs_ le_rfl : I.s ≤ B ^ 1) h3' (by omega)
  have hc : sizeN I.L + 1 + (sizeN M + 1) ≤ B ^ (5 * C0 + 25) := by
    have h1 : sizeN I.L ≤ I.L := size_le_self _
    have h2 : sizeN M ≤ M := size_le_self _
    exact pw_of_le hB1 (by omega) (by omega)
  refine le_trans ?_ (pw_add hB2 hc (pw_add hB2 (hrunT.trans hrunB) (hsum.trans hsumB)
    (by omega)) (by omega))
  omega

/-- **Node E-TIME**, the frozen statement `CritFPTAS.EngA.engAM_time_le` (`EngANodes.lean`)
restated verbatim, from the frozen statements it may assume (as explicit hypotheses). -/
theorem engAM_time_le_proof (H_stepM_time_le : P_stepM_time_le) (H_step_grid : P_step_grid)
    (H_step_length_le : P_step_length_le) (H_engAM_vals : P_engAM_vals) :
    ∃ C : ℕ, ∀ (U X : Type) [DecidableEq U] [Fintype U] [DecidableEq X]
    (I : Inst U X) (IM : InstM I) (start : List (Rec U X)) (M D nE cI : ℕ),
    I.Valid D start → ErsLE I start nE → IM.Honest cI →
      (engAM I IM.nextM IM.arrM IM.ersM IM.wtM IM.finM IM.ceU IM.ceX M start).time ≤
        (I.s + I.L + M + Fintype.card U + nE + start.length + Nat.size D + cI + IM.ceU + IM.ceX +
          2) ^ C :=
  engAM_time_le H_stepM_time_le H_step_grid H_step_length_le H_engAM_vals

end CritFPTAS.EngA.N
