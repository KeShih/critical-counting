import CriticalCounting.Walks.HardCore.BridgeChain

/-!
# Walks/HardCore/BridgeMain: Proposition 3.1 ⇒ the computed algorithm accepts at polylog order

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §1 and §3.3:

> We use an accuracy of the form `2^{-k}`, rounding down within a factor two if necessary.
>
> Put `θ = ε/(16Δ(n+2)²)`. Try `l = 1, 2, 4, …`, and for each `l` try `1 ≤ h ≤ l`. Use
> `τ = θ²/(h+1)`, `R = 4(1+A_l)²`, `ζ = (τ/R)²`. …
>
> **Why a small trial succeeds.** Use Proposition 3.1 to choose `h` polynomially large in
> `1 + log((n+2)/ε)` … This proves (3.11) for sufficiently large polynomial `h` …
> This proves the deterministic quasipolynomial bound given Proposition 3.1.

This file connects HC-complete's analysis theorem `trial_accepted_at` (one trial `(2^k, h)` with
`2^k ≤ C'(1 + log((n+2)/ε))^{K'}` passes every level check, **provided** the fits are exact) to
HC-alg's computable driver (`acceptOrder`, `trialAt`, `hcAlg`).

## Results

* `trialList_pairwise`, `mem_trialList_of`, `reached_le_of_accepted`: the trial list is sorted by
  order; if a trial `x` of the list is accepted, every trial the driver reaches has order `≤ x.1`.
* `optVec_isSome`, `rootChildC_query` (the directed queries of a trial are good and have a
  predecessor), `trialProd_isSome`, `mkPar_τ_cast`, `mkPar_θ_cast`.
* `leastOrder_spec` (deliverable 1(e)): HC-check's rational `leastOrder τ` is the least `m ≥ 4`
  with `4(2/3)^m ≤ τ` in the form HC-complete uses.
* `inv_accQ_le`, `Lpar_accQ_le` (deliverable 1(f)): the driver runs at `ε' = accQ ε = 2^{-gridExp ε}`;
  HC-complete's theorem is applied at `ε'`, and `1 + log((n+2)/ε') ≤ 5(1 + log((n+2)/ε))`.
* **`trial_isSome_at`**: under `Prop31At d (U0 d)` there are `C', K'` such that for every `n` and
  rational `0 < ε ≤ 1` one trial `(2^k, h)`, `1 ≤ h ≤ 2^k ≤ C'(1 + log((n+2)/accQ ε))^{K'}`, chosen
  from `(n, ε)` only, is accepted by the computed algorithm (`trialAt … = some _`) on every graph
  with `n` vertices, every injective port numbering and every deletion order.
* `DriverBound P vl ε Lst`: (1) the cost lane's hypothesis `hacc` of `hcAlgPM_time_le_of_accept`
  (`Cost/HCDriver.lean`): a trial of order `≤ Lst` is accepted, or none is and `ordCap ≤ Lst`;
  (2) every trial the driver executes has order `≤ Lst`; (3) if the fallback runs then
  `n + 2 ≤ Lst`.  `driverBound_of_accepted`: an accepted trial `(2^k, h)` gives `DriverBound` with
  `Lst = 2^k` (whether or not `2^k` is below the cap).
* **`driver_accept_polylog_uniform_at`** (**main theorem, uniform form**): under
  `Prop31At d (U0 d)` there are `C, K` such that for every `n` and rational `0 < ε ≤ 1` one
  `Lst ≤ C (1 + log((n+2)/ε))^K`, depending only on `(n, ε)`, gives `DriverBound` on every graph
  with `n` vertices, injective port numbering and deletion order.
* **`driver_accept_polylog_at`** / `driver_accept_polylog` (**main theorem**): under
  `Prop31At d (U0 d)` (resp. `Prop31 d`) there are `C, K` such that for every graph, injective port
  numbering, deletion order and rational `0 < ε ≤ 1`, `DriverBound` holds with
  `Lst ≤ C (1 + log((n+2)/ε))^K`.
* **`hcAlg_accept_polylog`** / `hcAlg_accept_polylog_deg`: the same for the raw-graph algorithm
  `hcAlg G Δ ε` on `Fin n` (`Δ ≥ 3`, `Prop31 (Δ − 1)`, `0 < ε < 1`, neighbour lists of length
  `≤ Δ`, resp. maximum degree `≤ Δ`), for the driver it runs (`hcAlg_eq`: `portNum`, `vertList n`).

## Deviations

* The order bound is `Lst = 2^k` from HC-complete's trial; `C = 5^{K'} C'` absorbs the rounding of
  `ε` (crude: `1/accQ ε ≤ 5/ε`).
* "The driver's cap is below the bound" is not a separate case of the main statement: if the cap
  `ordCap < 2^k`, every trial in the list has order `≤ ordCap < 2^k`, and the fallback (if it runs)
  has `n + 2 ≤ ordCap < 2^k`; `DriverBound` covers both cases.
* Constants depend on `d` and the (existential) constants of Proposition 3.1 for `U0 d`.
-/

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.HardCore.Alg

open Finset CriticalCounting

/-! ### The trial list -/

theorem trialList_pairwise (L : ℕ) : (trialList L).Pairwise fun a b => a.1 ≤ b.1 := by
  unfold trialList
  rw [List.pairwise_flatMap]
  refine ⟨fun l _ => ?_, ?_⟩
  · rw [List.pairwise_map]
    exact List.Pairwise.imp (fun _ => le_refl _) List.pairwise_lt_range
  · unfold ordList
    rw [List.pairwise_map]
    refine List.Pairwise.imp (fun {a b} hab => ?_) List.pairwise_lt_range
    intro x hx y hy
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hy
    exact Nat.pow_le_pow_right (by norm_num) hab.le

theorem mem_trialList_of {L k h : ℕ} (hh : 1 ≤ h) (hhk : h ≤ 2 ^ k) (hkL : 2 ^ k ≤ L) :
    (2 ^ k, h) ∈ trialList L := by
  unfold trialList ordList
  simp only [List.mem_flatMap, List.mem_map, List.mem_range]
  have hL : 1 ≤ L := le_trans (Nat.one_le_two_pow) hkL
  refine ⟨2 ^ k, ⟨k, ?_, rfl⟩, 2 ^ k - h, by omega, by
    rw [Prod.mk.injEq]; exact ⟨rfl, by omega⟩⟩
  have := Nat.le_log_of_pow_le (by norm_num : 1 < 2) hkL
  omega

/-- If a trial `x` of the list is accepted, every trial reached by the driver (all earlier trials
rejected) has order at most `x.1`. -/
theorem reached_le_of_accepted {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (P : PortNumbering G d) (vl : List V) (ε : ℚ)
    {x : ℕ × ℕ} (hx : x ∈ trialList (ordCap d (Fintype.card V) ε))
    (hxacc : (trialAt P vl ε x).isSome) {as bs : List (ℕ × ℕ)} {lh : ℕ × ℕ}
    (hsplit : trialList (ordCap d (Fintype.card V) ε) = as ++ lh :: bs)
    (hrej : ∀ a ∈ as, trialAt P vl ε a = none) : lh.1 ≤ x.1 := by
  have hpw := trialList_pairwise (ordCap d (Fintype.card V) ε)
  rw [hsplit] at hx hpw
  rw [List.pairwise_append] at hpw
  rcases List.mem_append.mp hx with hxa | hxb
  · have := hrej x hxa
    rw [this] at hxacc
    simp at hxacc
  · rcases List.mem_cons.mp hxb with rfl | hxbs
    · exact le_rfl
    · exact (List.pairwise_cons.mp hpw.2.1).1 x hxbs

/-! ### One trial is accepted when every directed query passes -/

section Trial

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d)

lemma optVec_isSome {k : ℕ} {f : Fin k → Option ℚ} (h : ∀ i, (f i).isSome) :
    (optVec f).isSome := by
  unfold optVec
  simp only [tab1_get]
  rw [if_pos]
  · rfl
  · rw [List.all_eq_true]
    intro i _
    exact h i

/-- The directed queries of a trial are good and have a predecessor (the deleted vertex). -/
lemma rootChildC_query (hP : PortInj P) {S : Finset V} {v : V} {i : Fin (d + 1)}
    {st' : HState V d} (h : rootChildC P S v i = some st') :
    P.Good st' ∧ ∃ u, P.nbr st'.x st'.inc = some u := by
  rw [rootChildC_eq P hP] at h
  refine ⟨P.rootChild_good h, ?_⟩
  unfold PortNumbering.rootChild at h
  rcases hu : P.nbr v i with _ | u
  · rw [hu] at h; simp at h
  · rw [hu] at h
    simp only [Option.bind_some] at h
    split_ifs at h with hmem
    cases h
    refine ⟨v, P.nbr_backPort ?_⟩
    have hadj : G.Adj v u := (P.adj_iff v u).mpr ⟨i, hu⟩
    exact (P.adj_iff u v).mp hadj.symm

/-- A trial is accepted if every directed query it meets is accepted. -/
theorem trialProd_isSome (pp : Par)
    (hq : ∀ S v i st', rootChildC P S v i = some st' → (queryGo P st' pp pp.H 0).isSome) :
    ∀ (vl : List V) (S : Finset V), (trialProd P pp vl S).isSome := by
  intro vl
  induction vl with
  | nil => intro S; rfl
  | cons v vl ih =>
    intro S
    have hstep : (stepRatio P pp S v).isSome := by
      unfold stepRatio
      rw [Option.isSome_map]
      apply optVec_isSome
      intro i
      unfold portAngle
      rcases hc : rootChildC P S v i with _ | st'
      · rfl
      · simp only
        unfold queryRoot
        rw [Option.isSome_map, Option.isSome_map]
        exact hq S v i st' hc
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hstep
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp (ih (S.erase v))
    simp [trialProd, hr, hz]

lemma mkPar_τ_cast (d n : ℕ) (ε : ℚ) (h l : ℕ) :
    ((mkPar d n ε h l).τ : ℝ) = tauOf d n (ε : ℝ) h := by
  rw [mkPar_τ, tauParQ_cast, thetaParQ_cast]; rfl

lemma mkPar_θ_cast (d n : ℕ) (ε : ℚ) (h l : ℕ) :
    ((mkPar d n ε h l).θ : ℝ) = thetaPar d n (ε : ℝ) := by
  rw [mkPar_θ, thetaParQ_cast]

end Trial

/-- **(e) The rational least order is the analysis' least order**: for `τ > 0`,
`m = leastOrder τ` satisfies `OrderOK m τ` and is least (`m = 4` or `τ < 4(2/3)^{m−1}`), the form
of the hypotheses of `trial_accepted_at`. -/
lemma leastOrder_spec {τ : ℚ} (hτ : 0 < τ) :
    OrderOK (Arith.leastOrder τ) (τ : ℝ) ∧
      (Arith.leastOrder τ = 4 ∨ (τ : ℝ) < 4 * (2 / 3 : ℝ) ^ (Arith.leastOrder τ - 1)) := by
  refine ⟨Arith.orderOK_leastOrder hτ, ?_⟩
  rcases Nat.lt_or_ge 4 (Arith.leastOrder τ) with h4 | h4
  · right
    have h' : ((τ : ℚ) : ℝ) < ((4 * (2 / 3 : ℚ) ^ (Arith.leastOrder τ - 1) : ℚ) : ℝ) :=
      Rat.cast_lt.mpr (Arith.lt_four_mul_pow_pred_leastOrder h4)
    push_cast at h'
    exact h'
  · left; exact le_antisymm h4 (Arith.four_le_leastOrder _)

/-- **Proposition 3.1 ⇒ one computed trial `(2^k, h)` is accepted on every instance**, with
`h ≤ 2^k ≤ C' (1 + log((n+2)/ε'))^{K'}` at the rounded accuracy `ε' = accQ ε`.  The trial depends
only on `(n, ε)`. -/
theorem trial_isSome_at {d : ℕ} (hd : 2 ≤ d) (hP31 : Prop31At d (U0 d)) :
    ∃ (C' : ℝ) (K' : ℕ), ∀ (n : ℕ) (ε : ℚ), 0 < ε → ε ≤ 1 →
      ∃ h k : ℕ, 1 ≤ h ∧ h ≤ 2 ^ k ∧ ((2 ^ k : ℕ) : ℝ) ≤ C' * Lpar n (accQ ε : ℝ) ^ K' ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        Fintype.card V = n → ∀ P : PortNumbering G d, PortInj P → ∀ vl : List V,
          (trialAt P vl ε (2 ^ k, h)).isSome := by
  obtain ⟨C', K', hCK⟩ := trial_accepted_at hd hP31
  refine ⟨C', K', fun n ε hε0 hε1 => ?_⟩
  have he0 : (0 : ℝ) < (accQ ε : ℝ) := by exact_mod_cast accQ_pos ε
  have he1 : (accQ ε : ℝ) ≤ 1 := by exact_mod_cast (accQ_le hε0).trans hε1
  obtain ⟨h, k, hh, hhk, hbd, hall⟩ := hCK n (accQ ε : ℝ) he0 he1
  refine ⟨h, k, hh, hhk, hbd, ?_⟩
  intro V _ _ G _ hn P hP vl
  subst hn
  unfold trialAt
  set pp := mkPar d (Fintype.card V) (accQ ε) h (2 ^ k) with hpp
  have hτ : 0 < pp.τ := mkPar_τ_pos (accQ_pos ε)
  have hτc : (pp.τ : ℝ) = tauOf d (Fintype.card V) (accQ ε : ℝ) h := mkPar_τ_cast _ _ _ _ _
  have hθc : (pp.θ : ℝ) = thetaPar d (Fintype.card V) (accQ ε : ℝ) := mkPar_θ_cast _ _ _ _ _
  have hζ := zetaR_pos (d := d) (n := Fintype.card V) (h := h) (l := 2 ^ k) (accQ_pos ε)
  have hM := mkPar_M_ge (d := d) (n := Fintype.card V) (ε := accQ ε) (h := h) (l := 2 ^ k)
  have hζe : zetaR d (Fintype.card V) (accQ ε) h (2 ^ k)
      = zetaPar (tauOf d (Fintype.card V) (accQ ε : ℝ) h) (Rpar d (Fintype.card V) (2 ^ k)) := by
    unfold zetaR; rw [hτc]
  -- the least order and `b₀`
  have hm : OrderOK pp.m (tauOf d (Fintype.card V) (accQ ε : ℝ) h) := by
    rw [← hτc]; exact (leastOrder_spec hτ).1
  have hmin : pp.m = 4 ∨ tauOf d (Fintype.card V) (accQ ε : ℝ) h < 4 * (2 / 3 : ℝ) ^ (pp.m - 1) := by
    rw [← hτc]; exact (leastOrder_spec hτ).2
  obtain ⟨hb0, hb0', hb0''⟩ := Arith.b0Q_spec hd hτ
  rw [hτc] at hb0''
  apply trialProd_isSome P pp
  intro S v i st' hst'
  obtain ⟨hgood, hpred⟩ := rootChildC_query P hP hst'
  have hEF := chain_exactFits P st' hP hd pp hτ hζ hM
  rw [hτc, hζe] at hEF
  have hLC := hall V G rfl P st' hP hgood hpred pp.m hm hmin (pp.b0 : ℝ) hb0 hb0' hb0''
    (cpAt P st' pp) (nuAt P st' pp) (respAt P st' pp) hEF
  apply queryGo_isSome_of_checks P st' hP hd pp hζ hM
  intro t ht
  obtain ⟨h1, h2⟩ := hLC t ht
  refine ⟨fun σ hσ hobj => ?_, fun hν => ?_⟩
  · rw [hτc, hθc]; exact h1 σ hσ hobj
  · rw [hτc, hθc]; exact h2 hν

/-! ### (f) The rounded accuracy -/

/-- `1/accQ ε ≤ 5/ε` for `0 < ε ≤ 1`. -/
lemma inv_accQ_le {ε : ℚ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) : (accQ ε)⁻¹ ≤ 5 / ε := by
  unfold accQ
  rw [inv_inv]
  have h1 := Arith.two_pow_gridExp_le ε
  have h1' : ((2 ^ Arith.gridExp ε : ℕ) : ℚ) ≤ 2 * (⌈ε⁻¹⌉₊ : ℚ) + 1 := by exact_mod_cast h1
  have h2 : (⌈ε⁻¹⌉₊ : ℚ) < ε⁻¹ + 1 := Nat.ceil_lt_add_one (inv_nonneg.mpr hε0.le)
  have h3 : 1 ≤ ε⁻¹ := by rw [le_inv_comm₀ one_pos hε0]; simpa using hε1
  have e : 5 / ε = 5 * ε⁻¹ := div_eq_mul_inv _ _
  push_cast at h1'
  rw [e]
  linarith

/-- **(f) The rounded accuracy costs a constant factor in `L`**: for `0 < ε ≤ 1`,
`1 + log((n+2)/accQ ε) ≤ 5 (1 + log((n+2)/ε))`. -/
lemma Lpar_accQ_le (n : ℕ) {ε : ℚ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    Lpar n (accQ ε : ℝ) ≤ 5 * Lpar n (ε : ℝ) := by
  have hε0' : (0 : ℝ) < ε := by exact_mod_cast hε0
  have ha0 : (0 : ℝ) < (accQ ε : ℝ) := by exact_mod_cast accQ_pos ε
  have hinv : ((accQ ε : ℝ))⁻¹ ≤ 5 / (ε : ℝ) := by
    have := inv_accQ_le hε0 hε1
    have h' : (((accQ ε)⁻¹ : ℚ) : ℝ) ≤ ((5 / ε : ℚ) : ℝ) := Rat.cast_le.mpr this
    push_cast at h'
    exact h'
  have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hL1 := one_le_Lpar (n := n) hε0' (by exact_mod_cast hε1)
  unfold Lpar at hL1 ⊢
  have hlog : Real.log (((n : ℝ) + 2) / (accQ ε : ℝ)) ≤ Real.log 5 + Real.log (((n : ℝ) + 2) / ε) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    apply Real.log_le_log (by positivity)
    rw [div_eq_mul_inv, mul_div_assoc', mul_comm (5 : ℝ)]
    calc ((n : ℝ) + 2) * ((accQ ε : ℝ))⁻¹ ≤ ((n : ℝ) + 2) * (5 / ε) :=
          mul_le_mul_of_nonneg_left hinv hn.le
      _ = ((n : ℝ) + 2) * 5 / ε := by ring
  have h5 : Real.log 5 ≤ 4 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5)
    linarith
  linarith

/-! ### The driver -/

section Driver

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) (vl : List V)

/-- **What the cost lane needs from the driver**, for an order bound `Lst`:
1. (`Driver.hacc` form of `Cost/HCDriver.lean`) a trial of order `≤ Lst` is accepted, or none is
   accepted and the cap `ordCap` is `≤ Lst`;
2. every trial the driver executes (all earlier trials rejected) has order `≤ Lst`;
3. if the fallback runs, `n + 2 ≤ Lst`. -/
def DriverBound (ε : ℚ) (Lst : ℕ) : Prop :=
  ((∃ lh₀, acceptOrder P vl ε = some lh₀ ∧ lh₀.1 ≤ Lst) ∨
      (acceptOrder P vl ε = none ∧ ordCap d (Fintype.card V) ε ≤ Lst)) ∧
    (∀ as lh bs, trialList (ordCap d (Fintype.card V) ε) = as ++ lh :: bs →
      (∀ a ∈ as, trialAt P vl ε a = none) → lh.1 ≤ Lst) ∧
    (acceptOrder P vl ε = none → Fintype.card V + 2 ≤ Lst)

/-- If the trial `(2^k, h)` is accepted (whether or not it lies below the cap), the driver
satisfies `DriverBound` with `Lst = 2^k`. -/
theorem driverBound_of_accepted (ε : ℚ) {h k : ℕ} (hh : 1 ≤ h) (hhk : h ≤ 2 ^ k)
    (hacc : (trialAt P vl ε (2 ^ k, h)).isSome) : DriverBound P vl ε (2 ^ k) := by
  set L := ordCap d (Fintype.card V) ε with hL
  by_cases hkL : 2 ^ k ≤ L
  · have hx := mem_trialList_of hh hhk hkL
    have reach : ∀ as lh bs, trialList L = as ++ lh :: bs →
        (∀ a ∈ as, trialAt P vl ε a = none) → lh.1 ≤ 2 ^ k :=
      fun as lh bs hs hr => reached_le_of_accepted P vl ε hx hacc hs hr
    have hnone : acceptOrder P vl ε ≠ none := by
      intro hn
      rw [acceptOrder_eq_none_iff] at hn
      have := hn _ hx
      rw [this] at hacc
      simp at hacc
    obtain ⟨lh₀, hlh₀⟩ := Option.ne_none_iff_exists'.mp hnone
    obtain ⟨-, as, bs, hs, hr⟩ := (acceptOrder_eq_some_iff P vl ε lh₀).mp hlh₀
    exact ⟨Or.inl ⟨lh₀, hlh₀, reach as lh₀ bs hs hr⟩, reach, fun h => absurd h hnone⟩
  · push Not at hkL
    have hL1 : 1 ≤ L := by have := le_ordCap d (Fintype.card V) ε; omega
    have hmem : ∀ lh ∈ trialList L, lh.1 ≤ 2 ^ k :=
      fun lh hlh => (mem_trialList hL1 hlh).2.2.trans hkL.le
    refine ⟨?_, fun as lh bs hs _ => hmem lh (by rw [hs]; simp),
      fun _ => (le_ordCap d (Fintype.card V) ε).trans hkL.le⟩
    rcases hao : acceptOrder P vl ε with _ | lh₀
    · exact Or.inr ⟨rfl, hkL.le⟩
    · obtain ⟨-, as, bs, hs, -⟩ := (acceptOrder_eq_some_iff P vl ε lh₀).mp hao
      exact Or.inl ⟨lh₀, rfl, hmem lh₀ (by rw [hs]; simp)⟩

end Driver

/-- **Main theorem, uniform form.**  Under Proposition 3.1 for the fixed neighbourhood `U0 d`
there are `C, K` (depending only on `d` and the constants of Proposition 3.1) such that for every
`n` and rational `0 < ε ≤ 1` there is one order bound `Lst ≤ C (1 + log((n+2)/ε))^K`, depending
only on `(n, ε)`, with `DriverBound` for every graph on `n` vertices, every injective port
numbering and every deletion order. -/
theorem driver_accept_polylog_uniform_at {d : ℕ} (hd : 2 ≤ d) (hP31 : Prop31At d (U0 d)) :
    ∃ (C : ℝ) (K : ℕ), ∀ (n : ℕ) (ε : ℚ), 0 < ε → ε ≤ 1 → ∃ Lst : ℕ,
      (Lst : ℝ) ≤ C * (1 + Real.log ((n + 2) / (ε : ℝ))) ^ K ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        Fintype.card V = n → ∀ P : PortNumbering G d, PortInj P → ∀ vl : List V,
          DriverBound P vl ε Lst := by
  obtain ⟨C', K', hT⟩ := trial_isSome_at hd hP31
  refine ⟨C' * 5 ^ K', K', ?_⟩
  intro n ε hε0 hε1
  obtain ⟨h, k, hh, hhk, hbd, hall⟩ := hT n ε hε0 hε1
  refine ⟨2 ^ k, ?_, fun V _ _ G _ hn P hP vl =>
    driverBound_of_accepted P vl ε hh hhk (hall V G hn P hP vl)⟩
  have hL := Lpar_accQ_le n hε0 hε1
  have hL1 := one_le_Lpar (n := n) (ε := (accQ ε : ℝ))
    (by exact_mod_cast accQ_pos ε) (by exact_mod_cast (accQ_le hε0).trans hε1)
  have hpos : (0 : ℝ) < Lpar n (accQ ε : ℝ) ^ K' := by positivity
  have hk1 : (1 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
  have hC' : 0 ≤ C' := by
    by_contra hneg
    push Not at hneg
    have : C' * Lpar n (accQ ε : ℝ) ^ K' < 0 := mul_neg_of_neg_of_pos hneg hpos
    linarith
  have hmono : Lpar n (accQ ε : ℝ) ^ K' ≤ (5 * Lpar n (ε : ℝ)) ^ K' :=
    pow_le_pow_left₀ (by linarith) hL K'
  calc ((2 ^ k : ℕ) : ℝ) ≤ C' * Lpar n (accQ ε : ℝ) ^ K' := hbd
    _ ≤ C' * (5 * Lpar n (ε : ℝ)) ^ K' := mul_le_mul_of_nonneg_left hmono hC'
    _ = C' * 5 ^ K' * (1 + Real.log ((n + 2) / (ε : ℝ))) ^ K' := by
        rw [mul_pow, Lpar]; ring

/-- **Main theorem (Proposition 3.1 ⇒ acceptance at polylogarithmic order).**  Under
Proposition 3.1 for the fixed neighbourhood `U0 d` there are `C, K` (depending only on `d` and the
constants of Proposition 3.1) such that for every graph, injective port numbering, deletion order
and rational `0 < ε ≤ 1` the driver satisfies `DriverBound` with an order bound
`Lst ≤ C (1 + log((n+2)/ε))^K`, `n = |V|`. -/
theorem driver_accept_polylog_at {d : ℕ} (hd : 2 ≤ d) (hP31 : Prop31At d (U0 d)) :
    ∃ (C : ℝ) (K : ℕ), ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (P : PortNumbering G d), PortInj P → ∀ (vl : List V) (ε : ℚ),
      0 < ε → ε ≤ 1 → ∃ Lst : ℕ,
        (Lst : ℝ) ≤ C * (1 + Real.log ((Fintype.card V + 2) / (ε : ℝ))) ^ K ∧
        DriverBound P vl ε Lst := by
  obtain ⟨C, K, hU⟩ := driver_accept_polylog_uniform_at hd hP31
  refine ⟨C, K, fun V _ _ G _ P hP vl ε hε0 hε1 => ?_⟩
  obtain ⟨Lst, hb, hall⟩ := hU (Fintype.card V) ε hε0 hε1
  exact ⟨Lst, hb, hall V G rfl P hP vl⟩

/-- The same under `Prop31 d` (Proposition 3.1 for every neighbourhood of the box). -/
theorem driver_accept_polylog {d : ℕ} (hd : 2 ≤ d) (hP31 : Prop31 d) :
    ∃ (C : ℝ) (K : ℕ), ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (P : PortNumbering G d), PortInj P → ∀ (vl : List V) (ε : ℚ),
      0 < ε → ε ≤ 1 → ∃ Lst : ℕ,
        (Lst : ℝ) ≤ C * (1 + Real.log ((Fintype.card V + 2) / (ε : ℝ))) ^ K ∧
        DriverBound P vl ε Lst :=
  driver_accept_polylog_at hd (prop31At_U0 hd hP31)

/-- **Main theorem for the raw-graph algorithm `hcAlg`** (the inputs of Theorem 1, part 2): for `Δ ≥ 3`,
under Proposition 3.1 (`Prop31 (Δ − 1)`) there are `C, K` depending only on `Δ` such that for every
simple graph on `Fin n` with all neighbour lists of length `≤ Δ` (`DegOK`, implied by maximum
degree `≤ Δ`) and rational `0 < ε < 1`, the driver that `hcAlg G Δ ε` runs (`hcAlg_eq`: the
port numbering `portNum`, the deletion order `vertList n`) satisfies `DriverBound` with
`Lst ≤ C (1 + log((n+2)/ε))^K`: either it accepts a trial of order `≤ Lst`, or no trial is accepted
and the cap is `≤ Lst`; in both cases it executes only trials of order `≤ Lst`, and it falls back to
the exact sum only if `n + 2 ≤ Lst` (so the `2^n` fallback is quasipolynomial). -/
theorem hcAlg_accept_polylog {Δ : ℕ} (hΔ : 3 ≤ Δ) (hP31 : Prop31 (Δ - 1)) :
    ∃ (C : ℝ) (K : ℕ), ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
      (hdeg : DegOK G (Δ - 1)) (ε : ℚ), 0 < ε → ε < 1 → ∃ Lst : ℕ,
        (Lst : ℝ) ≤ C * (1 + Real.log ((n + 2) / (ε : ℝ))) ^ K ∧
        DriverBound (portNum G (Δ - 1) hdeg) (vertList n) ε Lst := by
  obtain ⟨C, K, hCK⟩ := driver_accept_polylog (d := Δ - 1) (by omega) hP31
  refine ⟨C, K, fun n G _ hdeg ε hε0 hε1 => ?_⟩
  obtain ⟨Lst, hb, hD⟩ := hCK (Fin n) G (portNum G (Δ - 1) hdeg) (portInj_portNum G _ hdeg)
    (vertList n) ε hε0 hε1.le
  refine ⟨Lst, ?_, hD⟩
  simpa using hb

/-- `hcAlg_accept_polylog` with the hypothesis of Theorem 1 part 2 (maximum degree `≤ Δ`). -/
theorem hcAlg_accept_polylog_deg {Δ : ℕ} (hΔ : 3 ≤ Δ) (hP31 : Prop31 (Δ - 1)) :
    ∃ (C : ℝ) (K : ℕ), ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
      (hdeg : ∀ v, G.degree v ≤ Δ) (ε : ℚ), 0 < ε → ε < 1 → ∃ Lst : ℕ,
        (Lst : ℝ) ≤ C * (1 + Real.log ((n + 2) / (ε : ℝ))) ^ K ∧
        DriverBound (portNum G (Δ - 1) (degOK_of_degree_le G fun v => by have := hdeg v; omega))
          (vertList n) ε Lst := by
  obtain ⟨C, K, hCK⟩ := hcAlg_accept_polylog hΔ hP31
  exact ⟨C, K, fun n G _ hdeg ε hε0 hε1 => hCK n G _ ε hε0 hε1⟩

end CriticalCounting.Walks.HardCore.Alg
