import CritFPTAS.ahm2bDefs

/-!
# ahm2b node `rdQ_moment` (RQ): the exponential moment of the number of hits ((R10) ⇒ (R11))

Frozen statement: `AHRDNodes.lean:306` (`CritFPTAS.AH.rdQ_moment`, v1: extra parameter `ε` in
`RDHyps`); design report `formalization/reports/AHM2-design.md` §10.1, §11.3–§11.4 (hint RQ),
prover log §11.8.

`may_assume`: **`revLab_law`** (REVLAB, `AHRDNodes.lean:260`) and **`rd_transport`** (TRANSPORT,
`AHRDNodes.lean:283`), taken here as the explicit hypotheses `H_revLab_law`, `H_rd_transport`, each
written as the frozen statement verbatim (all its binders universally quantified; they mention only
sorry-free definitions of `AHRDLabel`/`AHRDModel`/`ahm2bDefs`).  They are discharged in
`ahm2bFinal.lean` by the assembled `revLab_law`, `rd_transport`.

Source (`proof/packets.md:20–25`): "In (R10) passing to sets only increases `C` in the exponential
count, by choosing a first successful request and then counting strings at its issuing site.
Conditional independence therefore gives for the total number `N` of hits `E[1_𝒮 M_T e^{c₁N}] ≤
e^{C(L+T)}` (R11) at any fixed `c₁`, increasing `B` after fixing `c₁`."

## Proof

Constants: `c₀ := 2(e^{c₁} − 1) + 1 > 0`, `B₁ := max (K.B10 c₀) (2(d+2))`, `CQm := K.C10 c₀ B`
(nonnegative by `K.Ok`).  At every `η` (pointwise in Φ's hidden data):

* **live `w`, every `Hh`, `h`** (the `(D, x)`-bracket of `tabE`):
  - `realQ` (at the torus point `y = 0`, which lies in the realization polydisc since its radii are
    positive by `K.Ok`) turns `labHitCount` into `#{j | hitb w ρ η h j (x j)}`, `ρ := Hh ∘ depKey`,
    on every supported draw `D` and every label sequence `x` of positive conditional weight (the
    others carry the weight `0`);
  - `H_revLab_law` (real form `rdQ_moment_revLab_real`) makes the hit lengths `revHitLaw` and the
    labels i.i.d. `reqLabLaw`; the hit-length law sums to one (`rdQ_moment_sum_prod_revHitLaw`);
  - **RD6** (`AHHit.hits_expMoment_le` on the one-point space, with `K = 2`, `Rc = reqCount`):
    the per-departure hit mass is `≤ 2 ∑_i ∑_{successful requests r} B^{-|r|}`
    (`rdQ_moment_hit_mass`: union bound over the `8` request copies via `hitsucc`, the label
    marginal `rdQ_moment_marg`, and `AHHit.reqHit_mass_le` per copy with
    `hit := fun s => firstPiece s ≠ [] ∧ succ … j i (firstPiece s)`, `hB : 2(d+2) ≤ B`); summed over
    the departures this is `2 · reqCount`, so `E_x e^{c₁ #hits} ≤ e^{2(e^{c₁}−1) reqCount} ≤
    e^{c₀ reqCount}` (`reqCount ≥ 0`);
  - the same bracket for the test function `e^{c₀ reqCount}` (independent of `D`, `x`) equals
    `e^{c₀ reqCount}` (`H_revLab_law` + `reqLabLaw_sum` + the hit-length law sums to one);
* **dead `w`**: `liveMass = 0` on both sides.

Hence `tabE(e^{c₁ N}) ≤ tabE(e^{c₀ reqCount} ∘ (Hh ∘ depKey))` (nonnegative outer weights:
`liveMass_nonneg`, `maskV_mem`, `Quadrature.post_nonneg`, `hLaw ≥ 0` from `drawLaw_nonneg`, the
`W`-law clause of `rd4` and `oth`), `≤ bareRev(e^{c₀ reqCount})` by `H_rd_transport`, and
`bareRev(e^{c₀ reqCount})` is exactly the integrand of `r10` at `c₀` (the hit-length law sums to
one).  Integrability in `η`: `r10`'s integrability plus domination (`Integrable.mono'`); the
measurability of the dominated function comes from the last clause of `meas` (the sublevel sets of
`labHitCount` in `η`).  The integral bound is `integral_mono` + `r10`.

## Reuse

`CritFPTAS.AH.hits_expMoment_le`, `reqHit_mass_le`, `firstPiece`, `labStepW`, `labHitCount`,
`LabKernel.cw_nonneg` (AHHit); `reqLabLaw_sum`, `reqLabLaw_nonneg` (AHReqTable); `drawLaw_nonneg`
(AHSchedule); `liveMass_nonneg` (AHAssembly); `maskV_mem` (AHBias); `Quadrature.post_nonneg`
(AHHidden); `jointWeight_nonneg` (PublicTableDraw); the `RDHyps` fields `realQ`, `hitsucc`, `r10`,
`rd4` (`PlacementLawsCore.Wp_nonneg`), `oth`, `meas`; Mathlib `Fintype.prod_sum`,
`Finset.prod_ite_eq'`, `Finset.sum_filter`, `Finset.sum_comm`, `Finset.sum_nbij'`,
`Fin.sum_univ_succ`, `Fin.sum_univ_eq_sum_range`, `Complex.ofReal_injective`,
`measurable_to_countable'`, `measurable_from_nat`, `Finset.measurable_sum`,
`MeasureTheory.Integrable.mono'`, `MeasureTheory.integral_mono`.
-/

namespace CritFPTAS.AH.N

open Finset MeasureTheory

/-! ## Helpers (generic) -/

/-- The hit-length law at one time sums to one (`b = 0` carries the rest of the mass). -/
theorem rdQ_moment_sum_revHitLaw (d H : ℕ) (κ c : ℚ) (τ : ℕ) :
    ∑ b : Fin (H + 1), revHitLaw d H κ c τ b = 1 := by
  rw [Fin.sum_univ_succ]
  have h0 : revHitLaw d H κ c τ 0 = 1 - ∑ b' ∈ Finset.Icc 1 (min τ H), qRev d κ c b' := by
    simp [revHitLaw]
  have hs : ∀ i : Fin H, revHitLaw d H κ c τ i.succ =
      if (i : ℕ) + 1 ≤ τ then qRev d κ c ((i : ℕ) + 1) else 0 := by
    intro i
    simp [revHitLaw]
  rw [h0, Finset.sum_congr rfl fun i _ => hs i]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i + 1 ≤ τ then qRev d κ c (i + 1) else 0) H,
    ← Finset.sum_filter]
  have e : ∑ i ∈ (Finset.range H).filter (fun i => i + 1 ≤ τ), qRev d κ c (i + 1) =
      ∑ b' ∈ Finset.Icc 1 (min τ H), qRev d κ c b' := by
    refine Finset.sum_nbij' (· + 1) (· - 1) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hi ⊢
      omega
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hb ⊢
      omega
    · intro i _
      show i + 1 - 1 = i
      omega
    · intro b hb
      simp only [Finset.mem_Icc] at hb
      show b - 1 + 1 = b
      omega
    · intro i _
      rfl
  rw [e]
  ring

/-- The product of the hit-length laws over the times `0, …, t` sums to one. -/
theorem rdQ_moment_sum_prod_revHitLaw (d H : ℕ) (κ c : ℚ) (t : ℕ) :
    ∑ hits : Fin (t + 1) → Fin (H + 1), ∏ τ : Fin (t + 1), revHitLaw d H κ c τ (hits τ) = 1 := by
  rw [← Fintype.prod_sum (fun (τ : Fin (t + 1)) (b : Fin (H + 1)) => revHitLaw d H κ c τ b)]
  exact Finset.prod_eq_one fun τ _ => rdQ_moment_sum_revHitLaw d H κ c τ

/-- The i.i.d. request labels (`8` per departure, law `reqLabLaw`) sum to one. -/
theorem rdQ_moment_sum_reqLab (d B Q t : ℕ) :
    ∑ x : Fin t → Fin (4 + 4) → ReqLab Q d, ∏ j, ∏ i, (reqLabLaw d B Q (x j i) : ℝ) = 1 := by
  rw [← Fintype.prod_sum (fun (j : Fin t) (y : Fin (4 + 4) → ReqLab Q d) =>
    ∏ i, (reqLabLaw d B Q (y i) : ℝ))]
  refine Finset.prod_eq_one fun j _ => ?_
  rw [← Fintype.prod_sum (fun (i : Fin (4 + 4)) (l : ReqLab Q d) => (reqLabLaw d B Q l : ℝ))]
  refine Finset.prod_eq_one fun i _ => ?_
  exact_mod_cast reqLabLaw_sum d B Q

/-- The marginal of one coordinate of an i.i.d. product law. -/
theorem rdQ_moment_marg {ι L : Type*} [Fintype ι] [DecidableEq ι] [Fintype L] (π : L → ℝ)
    (hπ1 : ∑ z, π z = 1) (i : ι) (p : L → Prop) [DecidablePred p] :
    ∑ y : ι → L, (∏ i', π (y i')) * (if p (y i) then 1 else 0) = ∑ z ∈ univ.filter p, π z := by
  set g : ι → L → ℝ := fun i' z => π z * (if i' = i then (if p z then 1 else 0) else 1) with hg
  have hy : ∀ y : ι → L, (∏ i', π (y i')) * (if p (y i) then 1 else 0) = ∏ i', g i' (y i') := by
    intro y
    simp only [hg]
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' univ i (fun i' => if p (y i') then (1 : ℝ)
      else 0)]
    simp
  simp_rw [hy]
  rw [← Fintype.prod_sum g]
  have hz : ∀ i', ∑ z, g i' z = if i' = i then ∑ z ∈ univ.filter p, π z else 1 := by
    intro i'
    simp only [hg]
    by_cases h : i' = i
    · simp only [h, if_true]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun z _ => ?_
      split_ifs <;> ring
    · simp only [h, if_false, mul_one]
      exact hπ1
  simp_rw [hz]
  rw [Finset.prod_ite_eq' univ i (fun _ => ∑ z ∈ univ.filter p, π z)]
  simp

/-- **RD6, one departure** (`packets.md:20`, "choosing a first successful request"; V3 §3.8): if a
hit implies that at some request copy `i` the first request piece is nonempty and successful
(`hitsucc`), the hit mass under the i.i.d. labels is at most twice the `B`-weighted count of the
successful separator-free requests over the `8` copies (union bound, then
`AHHit.reqHit_mass_le` per copy). -/
theorem rdQ_moment_hit_mass {d B Q : ℕ} (hB : 2 * (d + 2) ≤ B)
    (hit : (Fin (4 + 4) → ReqLab Q d) → Prop) [DecidablePred hit]
    (succ : Fin (4 + 4) → List (Fin (d + 2)) → Prop) [∀ i, DecidablePred (succ i)]
    (hhit : ∀ y, hit y → ∃ i, firstPiece (List.ofFn (y i).2) ≠ [] ∧
      succ i (firstPiece (List.ofFn (y i).2))) :
    ∑ y ∈ univ.filter hit, ∏ i, (reqLabLaw d B Q (y i) : ℝ) ≤
      2 * ∑ i : Fin (4 + 4), ∑ x ∈ univ.filter (fun x : ReqLab Q d =>
          1 ≤ (x.1 : ℕ) ∧ Fin.last (d + 1) ∉ List.ofFn x.2 ∧ succ i (List.ofFn x.2)),
        1 / (B : ℝ) ^ (x.1 : ℕ) := by
  classical
  set π : ReqLab Q d → ℝ := fun z => (reqLabLaw d B Q z : ℝ) with hπ
  have hπ0 : ∀ z, 0 ≤ π z := fun z => by
    simp only [hπ]; exact_mod_cast reqLabLaw_nonneg d B Q z
  have hπ1 : ∑ z, π z = 1 := by
    simp only [hπ]; exact_mod_cast reqLabLaw_sum d B Q
  set P : Fin (4 + 4) → ReqLab Q d → Prop := fun i z =>
    firstPiece (List.ofFn z.2) ≠ [] ∧ succ i (firstPiece (List.ofFn z.2)) with hP
  -- union bound over the copies
  have h1 : ∑ y ∈ univ.filter hit, ∏ i, π (y i) ≤
      ∑ y : Fin (4 + 4) → ReqLab Q d, (∏ i', π (y i')) *
        ∑ i, (if P i (y i) then (1 : ℝ) else 0) := by
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun y _ => ?_
    have hp0 : 0 ≤ ∏ i', π (y i') := Finset.prod_nonneg fun i' _ => hπ0 _
    have hs0 : 0 ≤ ∑ i, (if P i (y i) then (1 : ℝ) else 0) :=
      Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
    split_ifs with hy
    · obtain ⟨i₀, hi₀⟩ := hhit y hy
      have hs1 : (1 : ℝ) ≤ ∑ i, (if P i (y i) then (1 : ℝ) else 0) := by
        have := Finset.single_le_sum (f := fun i => if P i (y i) then (1 : ℝ) else 0)
          (fun i _ => by split_ifs <;> norm_num) (mem_univ i₀)
        rwa [if_pos hi₀] at this
      calc ∏ i, π (y i) = (∏ i', π (y i')) * 1 := (mul_one _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hs1 hp0
    · exact mul_nonneg hp0 hs0
  have h2 : ∑ y : Fin (4 + 4) → ReqLab Q d, (∏ i', π (y i')) *
        ∑ i, (if P i (y i) then (1 : ℝ) else 0) =
      ∑ i, ∑ z ∈ univ.filter (P i), π z := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => rdQ_moment_marg π hπ1 i (P i)
  have h3 : ∀ i, ∑ z ∈ univ.filter (P i), π z ≤
      2 * ∑ x ∈ univ.filter (fun x : ReqLab Q d =>
          1 ≤ (x.1 : ℕ) ∧ Fin.last (d + 1) ∉ List.ofFn x.2 ∧ succ i (List.ofFn x.2)),
        1 / (B : ℝ) ^ (x.1 : ℕ) := by
    intro i
    have := reqHit_mass_le hB Q (fun s => firstPiece s ≠ [] ∧ succ i (firstPiece s)) (succ i)
      (fun s hs => hs)
    simpa only [hπ, hP] using this
  calc ∑ y ∈ univ.filter hit, ∏ i, (reqLabLaw d B Q (y i) : ℝ)
      = ∑ y ∈ univ.filter hit, ∏ i, π (y i) := rfl
    _ ≤ _ := h1
    _ = _ := h2
    _ ≤ ∑ i : Fin (4 + 4), 2 * ∑ x ∈ univ.filter (fun x : ReqLab Q d =>
          1 ≤ (x.1 : ℕ) ∧ Fin.last (d + 1) ∉ List.ofFn x.2 ∧ succ i (List.ofFn x.2)),
        1 / (B : ℝ) ^ (x.1 : ℕ) := Finset.sum_le_sum fun i _ => h3 i
    _ = _ := (Finset.mul_sum _ _ _).symm

/-- The conditional label weights are nonnegative. -/
theorem rdQ_moment_labStepW_nonneg {V : Type*} [DecidableEq V] {d k : ℕ}
    (P : DirectedProblem V d) (K : LabKernel V d k) {t : ℕ} (h : Word d t) (ℓ : Letter d)
    (T : Fin k → List V) (x : K.Lab) : 0 ≤ labStepW P K h ℓ T x := by
  unfold labStepW
  split
  · exact K.cw_nonneg _ _ _ _ _ _
  · split_ifs <;> norm_num

/-- `ℕ`-valued functions with measurable sublevel sets are measurable. -/
theorem rdQ_moment_measurable_nat {α : Type*} [MeasurableSpace α] (f : α → ℕ)
    (hf : ∀ M : ℕ, MeasurableSet {a | f a ≤ M}) : Measurable f := by
  refine measurable_to_countable' fun k => ?_
  cases k with
  | zero =>
    have e : f ⁻¹' {0} = {a | f a ≤ 0} := by
      ext a; simp
    rw [e]; exact hf 0
  | succ k =>
    have e : f ⁻¹' {k + 1} = {a | f a ≤ k + 1} \ {a | f a ≤ k} := by
      ext a; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq]
      omega
    rw [e]; exact (hf (k + 1)).diff (hf k)

/-! ## The node -/

/-- **RQ** (frozen statement `AHRDNodes.lean:306`, preceded by the `may_assume` hypotheses
`H_revLab_law`, `H_rd_transport` = the frozen statements of REVLAB and TRANSPORT, verbatim). -/
theorem rdQ_moment
    (H_revLab_law : ∀ {d : ℕ} (_hd : 2 ≤ d) {V : Type} [Fintype V] [DecidableEq V]
      (P : DirectedProblem V d) (H : ℕ) {κ c : ℚ} (_hκ : 0 < κ ∧ κ < 1)
      (_hc : 0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ)) (B Qlen r₁ : ℕ)
      (_hB : 2 * (d + 2) ≤ B) {t : ℕ} (w : Word d t) (_hw : P.live w)
      (F : (Fin (t + 1) → Fin (H + 1)) → (Fin t → Fin (4 + 4) → ReqLab Qlen d) → ℂ),
      ∑ D ∈ jointSupp P (readTable P H κ c B Qlen r₁) t w,
          ((jointWeight P (readTable P H κ c B Qlen r₁) t w D : ℝ) : ℂ) *
          ∑ x : Fin t → (readLabKernel P H κ c B Qlen r₁).Lab,
            ((∏ j, labStepW P (readLabKernel P H κ c B Qlen r₁) (stepHist t w j).2 (w j) (D j)
              (x j) : ℝ) : ℂ) * F (revHits P H κ c B Qlen r₁ w D) x =
        ∑ hits : Fin (t + 1) → Fin (H + 1), ((∏ τ : Fin (t + 1), revHitLaw d H κ c τ (hits τ) : ℝ) : ℂ) *
          ∑ x : Fin t → Fin (4 + 4) → ReqLab Qlen d,
            ((∏ j, ∏ i, (reqLabLaw d B Qlen (x j i) : ℝ) : ℝ) : ℂ) * F hits x)
    (H_rd_transport : ∀ {d : ℕ} (hd : 2 ≤ d) {V : Type} [Fintype V] [DecidableEq V] {m : ℕ}
      {P : DirectedProblem V d} {Qd : Quadrature d m} {t H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ}
      (𝓜 : RDModel P Qd t H Qlen r₁ κ c B) (K : RDConst) (ε ξ Ccap : ℝ) (Dp : V → ℝ)
      (rb bexp n : ℕ) (s T : ℝ) (R : ℕ) (_hH : RDHyps hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R)
      (_hξ : 0 < ξ ∧ ξ < 1) (_hκ : 0 < κ ∧ κ < 1)
      (_hc : 0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ)) (_hB : 2 * (d + 2) ≤ B)
      (F : Word d t → (Fin t → Fin m) → 𝓜.Hd → (Fin (t + 1) → Fin (H + 1)) → ℝ)
      (_hF : ∀ w ρ h hits, 0 ≤ F w ρ h hits),
      𝓜.tabE hd ξ n T (fun w Hh h D _ =>
          F w (fun j => Hh (depKey P w j)) h (revHits P H κ c B Qlen r₁ w D)) ≤
        𝓜.bareRev ξ n T F)
    {d : ℕ} (hd : 2 ≤ d) (K : RDConst) (hK : K.Ok) (c₁ : ℝ) (hc₁ : 0 ≤ c₁) :
    ∃ B₁ : ℕ, ∀ B : ℕ, B₁ ≤ B → ∃ CQm : ℝ, 0 ≤ CQm ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} (P : DirectedProblem V d)
      (Qd : Quadrature d m) (Dp : V → ℝ) (rb bexp n t : ℕ) (s T : ℝ) (R : ℕ) {H Qlen r₁ : ℕ}
      {κ c : ℚ} (𝓜 : RDModel P Qd t H Qlen r₁ κ c B) (ε ξ Ccap : ℝ),
      0 < ξ → ξ < 1 → (0 < κ ∧ κ < 1) → (0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ)) →
      0 < s → s < 1 / 2 → 0 ≤ T →
      RDHyps hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R →
      Integrable (fun η => 𝓜.tabE hd ξ n T (fun w Hh h D x =>
        Real.exp (c₁ * (labHitCount P (𝓜.hitQ η Hh h) t w D x : ℝ)))) 𝓜.μΦ ∧
      ∫ η, 𝓜.tabE hd ξ n T (fun w Hh h D x =>
          Real.exp (c₁ * (labHitCount P (𝓜.hitQ η Hh h) t w D x : ℝ))) ∂𝓜.μΦ ≤
        Real.exp (CQm * (scaleL n s + T)) := by
  classical
  obtain ⟨-, -, -, -, -, -, hrad, -, -, -, -, -, hC10⟩ := hK
  set c₀ : ℝ := 2 * (Real.exp c₁ - 1) + 1 with hc₀
  have hec : 0 ≤ Real.exp c₁ - 1 := by linarith [Real.add_one_le_exp c₁]
  have hc₀pos : 0 < c₀ := by rw [hc₀]; linarith
  refine ⟨max (K.B10 c₀) (2 * (d + 2)), fun B hB => ⟨K.C10 c₀ B, hC10 c₀ B, ?_⟩⟩
  intro V _ _ m P Qd Dp rb bexp n t s T R H Qlen r₁ κ c 𝓜 ε ξ Ccap hξ0 hξ1 hκ hc _ _ _ hH
  have hB10 : K.B10 c₀ ≤ B := le_trans (le_max_left _ _) hB
  have hB2 : 2 * (d + 2) ≤ B := le_trans (le_max_right _ _) hB
  obtain ⟨hI, hIle⟩ := hH.r10 c₀ hc₀pos hB10
  -- the torus point `y = 0` lies in the realization polydisc
  have hy0 : (0 : Fin 6 → ℂ) ∈ polyDisc (K.ru B) (K.rz B) (K.rvv B) (K.re B) := by
    obtain ⟨hru, hrz, -, hrv, hre⟩ := hrad B
    refine ⟨fun i _ => ?_, ?_, ?_, ?_⟩ <;> simp only [Pi.zero_apply, norm_zero] <;> linarith
  -- the real form of REVLAB
  have hRL : ∀ (w : Word d t), P.live w →
      ∀ F : (Fin (t + 1) → Fin (H + 1)) → (Fin t → Fin (4 + 4) → ReqLab Qlen d) → ℝ,
      ∑ D ∈ jointSupp P (readTable P H κ c B Qlen r₁) t w,
          jointWeight P (readTable P H κ c B Qlen r₁) t w D *
          ∑ x : Fin t → (readLabKernel P H κ c B Qlen r₁).Lab,
            (∏ j, labStepW P (readLabKernel P H κ c B Qlen r₁) (stepHist t w j).2 (w j) (D j)
              (x j)) * F (revHits P H κ c B Qlen r₁ w D) x =
        ∑ hits : Fin (t + 1) → Fin (H + 1), (∏ τ : Fin (t + 1), revHitLaw d H κ c τ (hits τ)) *
          ∑ x : Fin t → Fin (4 + 4) → ReqLab Qlen d,
            (∏ j, ∏ i, (reqLabLaw d B Qlen (x j i) : ℝ)) * F hits x := by
    intro w hw F
    have hR := H_revLab_law hd P H hκ hc B Qlen r₁ hB2 w hw (fun hits x => ((F hits x : ℝ) : ℂ))
    beta_reduce at hR
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum, Complex.ofReal_mul]
    exact hR
  -- the law of the readout hidden data is nonnegative
  have hLaw0 : ∀ (w : Word d t) (ρ : Fin t → Fin m) (η : 𝓜.ΦHid) (h : 𝓜.Hd),
      0 ≤ 𝓜.hLaw ξ h := by
    intro w ρ η h
    have hW : ∀ k, 0 ≤ 𝓜.Wp k := (hH.rd4 w ρ η).Wp_nonneg
    unfold RDModel.hLaw
    refine mul_nonneg (mul_nonneg (mul_nonneg ?_ ?_) ?_) (hH.oth.1 _)
    · exact Finset.prod_nonneg fun τ _ => drawLaw_nonneg hξ0.le hξ1.le H _
    · exact Finset.prod_nonneg fun τ _ => hW _
    · positivity
  have hmask0 : ∀ w : Word d t, 0 ≤ maskV P n T t w := by
    intro w
    rcases maskV_mem P n T t w with h | h <;> norm_num [h]
  -- RD6 at one path: `E_x e^{c₁ #hits} ≤ e^{c₀ reqCount}`
  have hRD6 : ∀ (w : Word d t) (ρ : Fin t → Fin m) (η : 𝓜.ΦHid) (h : 𝓜.Hd),
      ∑ x : Fin t → Fin (4 + 4) → ReqLab Qlen d, (∏ j, ∏ i, (reqLabLaw d B Qlen (x j i) : ℝ)) *
        Real.exp (c₁ * ((univ.filter fun j => 𝓜.hitb w ρ η h j (x j)).card : ℝ)) ≤
      Real.exp (c₀ * 𝓜.reqCount w ρ η h) := by
    intro w ρ η h
    have hR0 : 0 ≤ 𝓜.reqCount w ρ η h := by
      unfold RDModel.reqCount
      exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ =>
        Finset.sum_nonneg fun x _ => by positivity
    have hK2 : ∀ _ω : Unit, ∑ j : Fin t, ∑ y ∈ univ.filter (fun y => 𝓜.hitb w ρ η h j y),
        ∏ i, (reqLabLaw d B Qlen (y i) : ℝ) ≤ 2 * 𝓜.reqCount w ρ η h := by
      intro _
      unfold RDModel.reqCount
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      exact rdQ_moment_hit_mass hB2 (fun y => 𝓜.hitb w ρ η h j y) (𝓜.succ w ρ η h j)
        (fun y hy => hH.hitsucc w ρ η h j y hy)
    have hM := hits_expMoment_le (Ω := Unit) (fun _ => (1 : ℝ)) (fun _ => zero_le_one)
      (J := fun _ => Fin t) (Λ := fun _ _ => Fin (4 + 4) → ReqLab Qlen d)
      (fun _ _ y => ∏ i, (reqLabLaw d B Qlen (y i) : ℝ))
      (fun _ _ y => Finset.prod_nonneg fun i _ => by exact_mod_cast reqLabLaw_nonneg d B Qlen _)
      (fun _ _ => by
        rw [← Fintype.prod_sum (fun (i : Fin (4 + 4)) (l : ReqLab Qlen d) =>
          (reqLabLaw d B Qlen l : ℝ))]
        exact Finset.prod_eq_one fun i _ => by exact_mod_cast reqLabLaw_sum d B Qlen)
      (fun _ j y => 𝓜.hitb w ρ η h j y) (fun _ => 𝓜.reqCount w ρ η h) (K := 2) hc₁ hK2
      (M₀ := Real.exp (2 * (Real.exp c₁ - 1) * 𝓜.reqCount w ρ η h)) (by simp)
    simp only [Finset.univ_unique, Finset.sum_singleton, one_mul] at hM
    refine hM.trans (Real.exp_le_exp.2 ?_)
    rw [hc₀]
    nlinarith
  -- the comparison inside `tabE`, at a fixed `η`
  have hcmp : ∀ η : 𝓜.ΦHid,
      𝓜.tabE hd ξ n T (fun w Hh h D x =>
          Real.exp (c₁ * (labHitCount P (𝓜.hitQ η Hh h) t w D x : ℝ))) ≤
        𝓜.tabE hd ξ n T (fun w Hh h D _ =>
          (fun (w : Word d t) (ρ : Fin t → Fin m) (h : 𝓜.Hd) (_ : Fin (t + 1) → Fin (H + 1)) =>
            Real.exp (c₀ * 𝓜.reqCount w ρ η h)) w (fun j => Hh (depKey P w j)) h
            (revHits P H κ c B Qlen r₁ w D)) := by
    intro η
    unfold RDModel.tabE
    refine Finset.sum_le_sum fun w _ => ?_
    by_cases hl : P.live w
    · refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (liveMass_nonneg _ _) (hmask0 w))
      refine Finset.sum_le_sum fun Hh _ => mul_le_mul_of_nonneg_left ?_
        (Finset.prod_nonneg fun k _ => Qd.post_nonneg _ _)
      refine Finset.sum_le_sum fun h _ =>
        mul_le_mul_of_nonneg_left ?_ (hLaw0 w (fun j => Hh (depKey P w j)) η h)
      -- the `(D, x)`-bracket
      set ρ : Fin t → Fin m := fun j => Hh (depKey P w j) with hρ
      have hE : ∀ D ∈ jointSupp P (readTable P H κ c B Qlen r₁) t w,
          ∀ x : Fin t → (readLabKernel P H κ c B Qlen r₁).Lab,
          (∏ j, labStepW P (readLabKernel P H κ c B Qlen r₁) (stepHist t w j).2 (w j) (D j)
              (x j)) * Real.exp (c₁ * (labHitCount P (𝓜.hitQ η Hh h) t w D x : ℝ)) =
            (∏ j, labStepW P (readLabKernel P H κ c B Qlen r₁) (stepHist t w j).2 (w j) (D j)
              (x j)) * Real.exp (c₁ * ((univ.filter fun j => 𝓜.hitb w ρ η h j (x j)).card : ℝ)) := by
        intro D hD x
        by_cases hx : ∀ j, labStepW P (readLabKernel P H κ c B Qlen r₁) (stepHist t w j).2 (w j)
            (D j) (x j) ≠ 0
        · rw [(hH.realQ η Hh h 0 hy0 w hl D hD x hx).2]
        · push Not at hx
          obtain ⟨j, hj⟩ := hx
          rw [Finset.prod_eq_zero (mem_univ j) hj, zero_mul, zero_mul]
      rw [Finset.sum_congr rfl fun D hD => by rw [Finset.sum_congr rfl fun x _ => hE D hD x]]
      rw [hRL w hl (fun _ x => Real.exp (c₁ * ((univ.filter fun j => 𝓜.hitb w ρ η h j (x j)).card : ℝ)))]
      rw [hRL w hl (fun _ _ => Real.exp (c₀ * 𝓜.reqCount w ρ η h))]
      rw [← Finset.sum_mul, rdQ_moment_sum_prod_revHitLaw, one_mul]
      simp_rw [← Finset.sum_mul]
      rw [rdQ_moment_sum_reqLab, one_mul, rdQ_moment_sum_prod_revHitLaw, one_mul]
      exact hRD6 w ρ η h
    · have hlm : liveMass (P.toTree hd) w = 0 := by
        unfold liveMass
        rw [if_neg (show ¬ (P.toTree hd).live w from hl)]
      rw [hlm]
      simp only [zero_mul, le_refl]
  -- the pointwise bound by the integrand of (R10)
  have hpt : ∀ η : 𝓜.ΦHid,
      𝓜.tabE hd ξ n T (fun w Hh h D x =>
          Real.exp (c₁ * (labHitCount P (𝓜.hitQ η Hh h) t w D x : ℝ))) ≤
        bareE P Qd n T t (fun w ρ => ∑ h : 𝓜.Hd, 𝓜.hLaw ξ h *
          Real.exp (c₀ * 𝓜.reqCount w ρ η h)) := by
    intro η
    have h2 := H_rd_transport hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R hH ⟨hξ0, hξ1⟩ hκ hc hB2
      (fun w ρ h _ => Real.exp (c₀ * 𝓜.reqCount w ρ η h)) (fun _ _ _ _ => (Real.exp_pos _).le)
    have h3 : 𝓜.bareRev ξ n T (fun w ρ h _ => Real.exp (c₀ * 𝓜.reqCount w ρ η h)) =
        bareE P Qd n T t (fun w ρ => ∑ h : 𝓜.Hd, 𝓜.hLaw ξ h *
          Real.exp (c₀ * 𝓜.reqCount w ρ η h)) := by
      unfold RDModel.bareRev
      congr 1
      funext w ρ
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [← Finset.sum_mul, rdQ_moment_sum_prod_revHitLaw, one_mul]
    exact (hcmp η).trans (h2.trans h3.le)
  -- nonnegativity
  have hnn : ∀ η : 𝓜.ΦHid, 0 ≤ 𝓜.tabE hd ξ n T (fun w Hh h D x =>
      Real.exp (c₁ * (labHitCount P (𝓜.hitQ η Hh h) t w D x : ℝ))) := by
    intro η
    unfold RDModel.tabE
    refine Finset.sum_nonneg fun w _ => mul_nonneg (mul_nonneg (liveMass_nonneg _ _) (hmask0 w))
      (Finset.sum_nonneg fun Hh _ => mul_nonneg (Finset.prod_nonneg fun k _ => Qd.post_nonneg _ _)
        (Finset.sum_nonneg fun h _ => mul_nonneg (hLaw0 w (fun j => Hh (depKey P w j)) η h)
          (Finset.sum_nonneg fun D _ => mul_nonneg (jointWeight_nonneg _ _ _ _ _)
            (Finset.sum_nonneg fun x _ => mul_nonneg
              (Finset.prod_nonneg fun j _ => rdQ_moment_labStepW_nonneg _ _ _ _ _ _)
              (Real.exp_pos _).le))))
  -- measurability in `η` (the sublevel sets of the hit counter, `meas`)
  have hNm : ∀ (Hh : V × MoveType V d → Fin m) (h : 𝓜.Hd) (w : Word d t)
      (D : Fin t → Fin (readTable P H κ c B Qlen r₁).k → List V)
      (x : Fin t → (readLabKernel P H κ c B Qlen r₁).Lab),
      Measurable (fun η => (labHitCount P (𝓜.hitQ η Hh h) t w D x : ℝ)) := by
    intro Hh h w D x
    exact measurable_from_nat.comp
      (rdQ_moment_measurable_nat _ fun M => hH.meas.2.2.2.2.2 Hh h w D x M)
  have hmeas : Measurable (fun η => 𝓜.tabE hd ξ n T (fun w Hh h D x =>
      Real.exp (c₁ * (labHitCount P (𝓜.hitQ η Hh h) t w D x : ℝ)))) := by
    unfold RDModel.tabE
    refine Finset.measurable_sum _ fun w _ => ?_
    refine Measurable.const_mul ?_ _
    refine Finset.measurable_sum _ fun Hh _ => ?_
    refine Measurable.const_mul ?_ _
    refine Finset.measurable_sum _ fun h _ => ?_
    refine Measurable.const_mul ?_ _
    refine Finset.measurable_sum _ fun D _ => ?_
    refine Measurable.const_mul ?_ _
    refine Finset.measurable_sum _ fun x _ => ?_
    refine Measurable.const_mul ?_ _
    exact Real.measurable_exp.comp ((hNm Hh h w D x).const_mul c₁)
  have hint : Integrable (fun η => 𝓜.tabE hd ξ n T (fun w Hh h D x =>
      Real.exp (c₁ * (labHitCount P (𝓜.hitQ η Hh h) t w D x : ℝ)))) 𝓜.μΦ := by
    refine hI.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun η => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn η)]
    exact hpt η
  exact ⟨hint, (integral_mono hint hI hpt).trans hIle⟩

/-- The same theorem under the name requested by the round-1 workflow task. -/
theorem rdQ_moment_proof
    (H_revLab_law : ∀ {d : ℕ} (_hd : 2 ≤ d) {V : Type} [Fintype V] [DecidableEq V]
      (P : DirectedProblem V d) (H : ℕ) {κ c : ℚ} (_hκ : 0 < κ ∧ κ < 1)
      (_hc : 0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ)) (B Qlen r₁ : ℕ)
      (_hB : 2 * (d + 2) ≤ B) {t : ℕ} (w : Word d t) (_hw : P.live w)
      (F : (Fin (t + 1) → Fin (H + 1)) → (Fin t → Fin (4 + 4) → ReqLab Qlen d) → ℂ),
      ∑ D ∈ jointSupp P (readTable P H κ c B Qlen r₁) t w,
          ((jointWeight P (readTable P H κ c B Qlen r₁) t w D : ℝ) : ℂ) *
          ∑ x : Fin t → (readLabKernel P H κ c B Qlen r₁).Lab,
            ((∏ j, labStepW P (readLabKernel P H κ c B Qlen r₁) (stepHist t w j).2 (w j) (D j)
              (x j) : ℝ) : ℂ) * F (revHits P H κ c B Qlen r₁ w D) x =
        ∑ hits : Fin (t + 1) → Fin (H + 1), ((∏ τ : Fin (t + 1), revHitLaw d H κ c τ (hits τ) : ℝ) : ℂ) *
          ∑ x : Fin t → Fin (4 + 4) → ReqLab Qlen d,
            ((∏ j, ∏ i, (reqLabLaw d B Qlen (x j i) : ℝ) : ℝ) : ℂ) * F hits x)
    (H_rd_transport : ∀ {d : ℕ} (hd : 2 ≤ d) {V : Type} [Fintype V] [DecidableEq V] {m : ℕ}
      {P : DirectedProblem V d} {Qd : Quadrature d m} {t H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ}
      (𝓜 : RDModel P Qd t H Qlen r₁ κ c B) (K : RDConst) (ε ξ Ccap : ℝ) (Dp : V → ℝ)
      (rb bexp n : ℕ) (s T : ℝ) (R : ℕ) (_hH : RDHyps hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R)
      (_hξ : 0 < ξ ∧ ξ < 1) (_hκ : 0 < κ ∧ κ < 1)
      (_hc : 0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ)) (_hB : 2 * (d + 2) ≤ B)
      (F : Word d t → (Fin t → Fin m) → 𝓜.Hd → (Fin (t + 1) → Fin (H + 1)) → ℝ)
      (_hF : ∀ w ρ h hits, 0 ≤ F w ρ h hits),
      𝓜.tabE hd ξ n T (fun w Hh h D _ =>
          F w (fun j => Hh (depKey P w j)) h (revHits P H κ c B Qlen r₁ w D)) ≤
        𝓜.bareRev ξ n T F)
    {d : ℕ} (hd : 2 ≤ d) (K : RDConst) (hK : K.Ok) (c₁ : ℝ) (hc₁ : 0 ≤ c₁) :
    ∃ B₁ : ℕ, ∀ B : ℕ, B₁ ≤ B → ∃ CQm : ℝ, 0 ≤ CQm ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} (P : DirectedProblem V d)
      (Qd : Quadrature d m) (Dp : V → ℝ) (rb bexp n t : ℕ) (s T : ℝ) (R : ℕ) {H Qlen r₁ : ℕ}
      {κ c : ℚ} (𝓜 : RDModel P Qd t H Qlen r₁ κ c B) (ε ξ Ccap : ℝ),
      0 < ξ → ξ < 1 → (0 < κ ∧ κ < 1) → (0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ)) →
      0 < s → s < 1 / 2 → 0 ≤ T →
      RDHyps hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R →
      Integrable (fun η => 𝓜.tabE hd ξ n T (fun w Hh h D x =>
        Real.exp (c₁ * (labHitCount P (𝓜.hitQ η Hh h) t w D x : ℝ)))) 𝓜.μΦ ∧
      ∫ η, 𝓜.tabE hd ξ n T (fun w Hh h D x =>
          Real.exp (c₁ * (labHitCount P (𝓜.hitQ η Hh h) t w D x : ℝ))) ∂𝓜.μΦ ≤
        Real.exp (CQm * (scaleL n s + T)) :=
  rdQ_moment H_revLab_law H_rd_transport hd K hK c₁ hc₁

end CritFPTAS.AH.N
