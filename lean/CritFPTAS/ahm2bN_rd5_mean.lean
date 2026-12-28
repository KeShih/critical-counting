import CritFPTAS.AHRDModel

/-!
# ahm2b node `rd5_mean` (RD5-MEAN, v1 sub-node of RD5): the trial means of `S·D`

Frozen statement: `AHRDNodes.lean:334` (`CritFPTAS.AH.rd5_mean`, new in v1); design report
`formalization/reports/AHM2-design.md` §10.1, §11.3–§11.4 (hint RD5-MEAN), prover log §11.8.
`may_assume`: none.

Source (`proof/readout.md:114`): "The reverse estimates have exactly the means given by the scalar
sums, conditional on the common hidden data and retained schedule. One trial is used at each
assigned interval and their assigned times are distinct"; `readout.md:15`, "For each retained
interval sum the weights of that class at these numerical parameters, including `1+ξ_a` for the
names of (R15), and divide by `p_m`. Average the product of one plus these increments".

## Proof

* `Sb·Db = ∏_{a ∈ retained}(1 + incr_a)` (split by the class, `Finset.prod_filter_mul_prod_filter_not`),
  where `incr_a` (`zS` for class S, `wD` for class D) depends on the hit lengths only through
  `hits (procTime a)` (definitional).
* The processing times of the retained intervals are pairwise distinct: `procTime a ∈ a.times`
  (`rd5_mean_procTime_mem`) and retained intervals have pairwise disjoint times
  (`AHSchedule.admissibleDisjoint_of_subset_retained`).
* The product law `∏_τ revHitLaw τ` factorizes over functions of distinct coordinates
  (`rd5_mean_prod_law`: fibres of `procTime` over `R` have at most one element; pad the other times
  with the empty product `1`, `Fintype.prod_sum`), since `∑_b revHitLaw τ b = 1`
  (`rd5_mean_revHitLaw_sum`; `b = 0` carries the rest of the mass).
* Means.  Class S, `len = 1`: the increment is constant.  `len ≥ 2`: the hit of length `len − 1`
  has probability `q_{len−1}` because `1 ≤ len − 1 ≤ procTime a = start + len − 1` and
  `len ≤ H` (`StartData`); `q·(p_m q)⁻¹ = p_m⁻¹` since `q ≠ 0` (`hκ`, `hc`, `d ≥ 2`); `p_m = 0` is
  harmless (both sides carry `p_m⁻¹`).  Class D: each `D x` name of gap `G` has `G ≤ a.off`
  (`RDHyps.length`), so `G ≤ off < len ≤ H` and `G ≤ procTime a = start + off`; the mean of the
  `ĉ` indicator divided by `q_G` is `1` (`G ≥ 1`), and `1` at `G = 0`.  Then `RDHyps.xsplit`
  (`xImp = (1 − d 1{J=x}) B_x · coef`) and `RDHyps.names` (`cls = true ↔` the name is of kind `D x`
  for some `x`, unique since `NKind.D` is injective) give `E[wD a] = p_m⁻¹ X_a`.

Hypotheses used: `hd` (only `d ≠ 0`), `hκ.1` (`0 < κ`) and `hc.1` (`0 < c`), for `q_b ≠ 0`;
`hH.names` (clause `cls = true ↔ D` kind), `hH.xsplit` (`D` clause), `hH.length` (`G ≤ off` clause).
Not used: `κ < 1`, the (R17) mass condition `hc.2` (the means are exact identities whenever
`q_b ≠ 0`; `revHitLaw` need not be nonnegative here), liveness, `ξ ∈ (0, 1)`.

Reused: `CritFPTAS.AH.admissibleDisjoint_of_subset_retained`, `SchedInterval.len_pos`,
`SchedInterval.times`, `retained`, `pm` (AHSchedule); `revHitLaw`, `qRev` (AHRDLabel); `procTime`,
`RDModel.Sb`, `Db`, `zS`, `wD`, `cHat`, `Xa`, `namesOf`, `RDHyps` (AHRDModel); Mathlib
`Finset.prod_fiberwise`, `Fintype.prod_sum`, `Finset.prod_mul_distrib`,
`Finset.prod_filter_mul_prod_filter_not`, `Finset.filter_congr`, `Finset.eq_singleton_iff_unique_mem`,
`Finset.sum_eq_single`, `Finset.sum_comm`, `Finset.mul_sum`, `Finset.sum_mul`,
`Finset.sum_Icc_succ_top`, `Fin.sum_univ_succ`, `Fin.sum_univ_eq_sum_range`,
`MvPolynomial.smul_eq_C_mul`, `Complex.ofReal_prod`, `Complex.ofReal_sum`, `map_prod`, `map_sum`.
-/

namespace CritFPTAS.AH.N

open Finset

/-! ## Generic helpers -/

/-- **Product law over functions of distinct coordinates.**  If the weights `π τ` sum to one at
every coordinate and `p` is injective on `R`, then the `∏_τ π τ`-average of `∏_{a ∈ R} g a (x (p a))`
is `∏_{a ∈ R}` of the `π (p a)`-average of `g a`.  (Any commutative semiring; no sign condition.) -/
theorem rd5_mean_prod_law {ι X α A : Type*} [Fintype ι] [DecidableEq ι] [Fintype X]
    [CommSemiring A] (π : ι → X → A) (hπ : ∀ τ, ∑ b, π τ b = 1) (R : Finset α) (p : α → ι)
    (hp : Set.InjOn p R) (g : α → X → A) :
    ∑ x : ι → X, (∏ τ, π τ (x τ)) * ∏ a ∈ R, g a (x (p a)) =
      ∏ a ∈ R, ∑ b, π (p a) b * g a b := by
  have hfib : ∀ x : ι → X, ∏ a ∈ R, g a (x (p a)) =
      ∏ τ, ∏ a ∈ R with p a = τ, g a (x τ) := by
    intro x
    rw [← Finset.prod_fiberwise R p (fun a => g a (x (p a)))]
    refine Finset.prod_congr rfl fun τ _ => Finset.prod_congr rfl fun a ha => ?_
    rw [(Finset.mem_filter.1 ha).2]
  have hstep : ∀ x : ι → X, (∏ τ, π τ (x τ)) * ∏ a ∈ R, g a (x (p a)) =
      ∏ τ, (π τ (x τ) * ∏ a ∈ R with p a = τ, g a (x τ)) := by
    intro x
    rw [hfib, Finset.prod_mul_distrib]
  rw [Finset.sum_congr rfl fun x _ => hstep x,
    ← Fintype.prod_sum (fun τ b => π τ b * ∏ a ∈ R with p a = τ, g a b),
    ← Finset.prod_fiberwise R p (fun a => ∑ b, π (p a) b * g a b)]
  refine Finset.prod_congr rfl fun τ _ => ?_
  rcases Finset.eq_empty_or_nonempty (R.filter fun a => p a = τ) with he | ⟨a, ha⟩
  · rw [he]
    simp only [Finset.prod_empty, mul_one]
    exact hπ τ
  · have hs : R.filter (fun a => p a = τ) = {a} := by
      refine Finset.eq_singleton_iff_unique_mem.2 ⟨ha, fun a' ha' => ?_⟩
      have h1 := Finset.mem_filter.1 ha
      have h2 := Finset.mem_filter.1 ha'
      exact hp h2.1 h1.1 (h2.2.trans h1.2.symm)
    have hpa : p a = τ := (Finset.mem_filter.1 ha).2
    rw [hs]
    simp only [Finset.prod_singleton, hpa]

/-- Linearity of the hit average through the double sum of `wD`/`cHat`. -/
theorem rd5_mean_lin {β ι κ A : Type*} [Fintype β] [CommSemiring A] (s : Finset ι)
    (T : ι → Finset κ) (π : β → A) (m : ι → A) (pinv : A) (ind : κ → β → A) (K : κ → A) :
    ∑ b, π b * ∑ x ∈ s, m x * (pinv * ∑ n ∈ T x, ind n b * K n) =
      ∑ x ∈ s, m x * (pinv * ∑ n ∈ T x, (∑ b, π b * ind n b) * K n) := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- Summing over the slots of the `D`-names regroups all names when every name has a `D` kind. -/
theorem rd5_mean_sum_slots {d : ℕ} {κ A : Type*} [AddCommMonoid A] (S : Finset κ)
    (kind : κ → NKind d) (hS : ∀ n ∈ S, ∃ x, kind n = NKind.D x) (f : κ → A) :
    ∑ x : Fin d, ∑ n ∈ S.filter (fun n => kind n = NKind.D x), f n = ∑ n ∈ S, f n := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n hn => ?_
  obtain ⟨x₀, hx₀⟩ := hS n hn
  simp only [hx₀, NKind.D.injEq]
  rw [Finset.sum_ite_eq]
  simp

/-- **The hit-length law sums to one** at every time (the mass of no hit is the rest). -/
theorem rd5_mean_revHitLaw_sum (d H : ℕ) (κ c : ℚ) (τ : ℕ) :
    ∑ b : Fin (H + 1), revHitLaw d H κ c τ b = 1 := by
  have hrange : ∀ N : ℕ, ∑ i ∈ range N, (if i + 1 ≤ τ then qRev d κ c (i + 1) else 0) =
      ∑ b ∈ Icc 1 (min τ N), qRev d κ c b := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      by_cases hN : N + 1 ≤ τ
      · rw [if_pos hN, show min τ (N + 1) = N + 1 by omega, show min τ N = N by omega,
          Finset.sum_Icc_succ_top (show 1 ≤ N + 1 by omega)]
      · rw [if_neg hN, add_zero, show min τ (N + 1) = min τ N by omega]
  rw [Fin.sum_univ_succ]
  have e : ∀ i : Fin H, revHitLaw d H κ c τ i.succ =
      if (i : ℕ) + 1 ≤ τ then qRev d κ c ((i : ℕ) + 1) else 0 := by
    intro i
    unfold revHitLaw
    rw [Fin.val_succ, if_neg (Nat.add_one_ne_zero _)]
  rw [Finset.sum_congr rfl fun i _ => e i,
    Fin.sum_univ_eq_sum_range (fun i => if i + 1 ≤ τ then qRev d κ c (i + 1) else 0) H, hrange H]
  have h0 : ((0 : Fin (H + 1)) : ℕ) = 0 := by simp
  unfold revHitLaw
  rw [if_pos h0]
  ring

/-- The (R17) path mass `q_b` is nonzero. -/
theorem rd5_mean_qRev_ne_zero {d : ℕ} (hd : 2 ≤ d) {κ c : ℚ} (hκ : 0 < κ ∧ κ < 1)
    (hc : 0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ)) (b : ℕ) : qRev d κ c b ≠ 0 := by
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc.1
  have hκ0 : (0 : ℝ) < κ := by exact_mod_cast hκ.1
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  unfold qRev
  exact div_ne_zero (mul_ne_zero hc0.ne' (pow_ne_zero _ hκ0.ne')) (pow_ne_zero _ hd0.ne')

/-- The processing time lies in the interval. -/
theorem rd5_mean_procTime_mem {t H : ℕ} (a : SchedInterval (t + 1) H) :
    ((procTime a : Fin (t + 1)) : ℕ) ∈ a.times := by
  have h3 : a.off < a.len := a.data.2.2
  have h4 : 1 ≤ a.len := a.len_pos
  simp only [SchedInterval.times, Finset.mem_Ico, procTime]
  split_ifs <;> omega

theorem rd5_mean_procTime_S {t H : ℕ} (a : SchedInterval (t + 1) H) (h : a.cls = false) :
    ((procTime a : Fin (t + 1)) : ℕ) = a.start + a.len - 1 := by
  simp [procTime, h]

theorem rd5_mean_procTime_D {t H : ℕ} (a : SchedInterval (t + 1) H) (h : a.cls = true) :
    ((procTime a : Fin (t + 1)) : ℕ) = a.start + a.off := by
  simp [procTime, h]

theorem rd5_mean_len_le {t' H : ℕ} (a : SchedInterval t' H) : a.len ≤ H :=
  Nat.lt_succ_iff.mp a.data.1.1.isLt

/-- The processing times of the retained intervals are pairwise distinct. -/
theorem rd5_mean_procTime_injOn {t H : ℕ} (s : Fin (t + 1) → Draw H) :
    Set.InjOn (procTime : SchedInterval (t + 1) H → Fin (t + 1)) (retained s : Set _) := by
  intro a ha b hb hab
  by_contra hne
  have hdisj := (admissibleDisjoint_of_subset_retained (Finset.Subset.refl (retained s))).2 ha hb hne
  have h1 := rd5_mean_procTime_mem a
  have h2 := rd5_mean_procTime_mem b
  rw [hab] at h1
  exact Finset.disjoint_left.1 hdisj h1 h2

/-! ## The node -/

open Classical in
theorem rd5_mean {d : ℕ} (hd : 2 ≤ d) {V : Type} [Fintype V] [DecidableEq V] {m : ℕ}
    {P : DirectedProblem V d} {Qd : Quadrature d m} {t H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ}
    (𝓜 : RDModel P Qd t H Qlen r₁ κ c B) (K : RDConst) (ε ξ Ccap : ℝ) (Dp : V → ℝ)
    (rb bexp n : ℕ) (s T : ℝ) (R : ℕ) (hH : RDHyps hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R)
    (hκ : 0 < κ ∧ κ < 1) (hc : 0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ))
    (w : Word d t) (ρ : Fin t → Fin m) (η : 𝓜.ΦHid) (h : 𝓜.Hd) :
    ∑ hits : Fin (t + 1) → Fin (H + 1),
        ((∏ τ : Fin (t + 1), revHitLaw d H κ c τ (hits τ) : ℝ) : ℂ) •
          (𝓜.Sb ξ w ρ η h hits * 𝓜.Db ξ w ρ η h hits) =
      ∏ a ∈ retained h.1, (1 + MvPolynomial.C (((pm ξ a.len : ℝ) : ℂ))⁻¹ * 𝓜.Xa w ρ η h a) := by
  -- the law and the one-trial increments
  let π : Fin (t + 1) → Fin (H + 1) → RPol := fun τ b =>
    MvPolynomial.C (((revHitLaw d H κ c τ b : ℝ) : ℂ))
  let g : SchedInterval (t + 1) H → Fin (H + 1) → RPol := fun a b =>
    if a.cls = true then 1 + 𝓜.wD ξ w ρ η h (fun _ => b) a
    else 1 + 𝓜.zS ξ w ρ η h (fun _ => b) a
  have hone : ∀ τ : ℕ, ∑ b : Fin (H + 1),
      MvPolynomial.C (((revHitLaw d H κ c τ b : ℝ) : ℂ)) = (1 : RPol) := by
    intro τ
    rw [← map_sum (MvPolynomial.C : ℂ →+* RPol), ← Complex.ofReal_sum, rd5_mean_revHitLaw_sum,
      Complex.ofReal_one, map_one]
  have hπ : ∀ τ, ∑ b, π τ b = 1 := fun τ => hone τ
  -- `S·D` as one product over the retained intervals
  have hSD : ∀ hits : Fin (t + 1) → Fin (H + 1),
      𝓜.Sb ξ w ρ η h hits * 𝓜.Db ξ w ρ η h hits =
        ∏ a ∈ retained h.1, g a (hits (procTime a)) := by
    intro hits
    rw [← Finset.prod_filter_mul_prod_filter_not (retained h.1) (fun a => a.cls = true),
      mul_comm (𝓜.Sb ξ w ρ η h hits)]
    unfold RDModel.Sb RDModel.Db
    congr 1
    · refine Finset.prod_congr rfl fun a ha => ?_
      have hcls : a.cls = true := (Finset.mem_filter.1 ha).2
      show _ = if a.cls = true then _ else _
      rw [if_pos hcls]
      rfl
    · rw [Finset.filter_congr (p := fun a : SchedInterval (t + 1) H => a.cls = false)
        (q := fun a => ¬ a.cls = true) (fun a _ => by simp)]
      refine Finset.prod_congr rfl fun a ha => ?_
      have hcls : ¬ a.cls = true := (Finset.mem_filter.1 ha).2
      show _ = if a.cls = true then _ else _
      rw [if_neg hcls]
      rfl
  have hLHS : ∀ hits : Fin (t + 1) → Fin (H + 1),
      ((∏ τ : Fin (t + 1), revHitLaw d H κ c τ (hits τ) : ℝ) : ℂ) •
          (𝓜.Sb ξ w ρ η h hits * 𝓜.Db ξ w ρ η h hits) =
        (∏ τ, π τ (hits τ)) * ∏ a ∈ retained h.1, g a (hits (procTime a)) := by
    intro hits
    rw [MvPolynomial.smul_eq_C_mul, Complex.ofReal_prod, map_prod, hSD]
  -- the mean of one increment
  have hmean : ∀ a ∈ retained h.1, ∑ b, π (procTime a) b * g a b =
      1 + MvPolynomial.C (((pm ξ a.len : ℝ) : ℂ))⁻¹ * 𝓜.Xa w ρ η h a := by
    intro a ha
    have hadd : ∀ Z : Fin (H + 1) → RPol, ∑ b, π (procTime a) b * (1 + Z b) =
        1 + ∑ b, π (procTime a) b * Z b := by
      intro Z
      simp only [mul_add, mul_one, Finset.sum_add_distrib]
      rw [hπ]
    cases hcls : a.cls
    · -- class S
      have hg : ∀ b, g a b = 1 + 𝓜.zS ξ w ρ η h (fun _ => b) a := by
        intro b
        show (if a.cls = true then _ else _) = _
        rw [hcls]
        rfl
      simp only [hg]
      rw [hadd]
      congr 1
      by_cases hl : a.len = 1
      · have hz : ∀ b, 𝓜.zS ξ w ρ η h (fun _ => b) a =
            MvPolynomial.C (((pm ξ a.len : ℝ) : ℂ))⁻¹ * 𝓜.Xa w ρ η h a := by
          intro b
          unfold RDModel.zS
          rw [if_pos hl, hl]
        simp only [hz]
        rw [← Finset.sum_mul, hπ, one_mul]
      · have hl2 : 2 ≤ a.len := by have := a.len_pos; omega
        have hlH := rd5_mean_len_le a
        have hz : ∀ b, 𝓜.zS ξ w ρ η h (fun _ => b) a =
            if (b : ℕ) = a.len - 1 then
              MvPolynomial.C (((pm ξ a.len * qRev d κ c (a.len - 1) : ℝ) : ℂ))⁻¹ * 𝓜.Xa w ρ η h a
            else 0 := by
          intro b
          unfold RDModel.zS
          rw [if_neg hl]
        simp only [hz]
        let b₀ : Fin (H + 1) := ⟨a.len - 1, by omega⟩
        rw [Finset.sum_eq_single b₀]
        · rw [if_pos (show ((b₀ : Fin (H + 1)) : ℕ) = a.len - 1 from rfl)]
          have hr : revHitLaw d H κ c (procTime a : ℕ) b₀ = qRev d κ c (a.len - 1) := by
            unfold revHitLaw
            have hb0 : ((b₀ : Fin (H + 1)) : ℕ) = a.len - 1 := rfl
            have hne : a.len - 1 ≠ 0 := by omega
            have hle : a.len - 1 ≤ ((procTime a : Fin (t + 1)) : ℕ) := by
              rw [rd5_mean_procTime_S a hcls]; omega
            rw [hb0, if_neg hne, if_pos hle]
          have hq : ((qRev d κ c (a.len - 1) : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.2 (rd5_mean_qRev_ne_zero hd hκ hc _)
          show MvPolynomial.C (((revHitLaw d H κ c (procTime a : ℕ) b₀ : ℝ) : ℂ)) * _ = _
          rw [hr, ← mul_assoc, ← map_mul, Complex.ofReal_mul, mul_inv, mul_left_comm,
            mul_inv_cancel₀ hq, mul_one]
        · intro b _ hb
          rw [if_neg (fun e => hb (Fin.ext e)), mul_zero]
        · intro hb
          exact absurd (Finset.mem_univ _) hb
    · -- class D
      have hg : ∀ b, g a b = 1 + 𝓜.wD ξ w ρ η h (fun _ => b) a := by
        intro b
        show (if a.cls = true then _ else _) = _
        rw [hcls]
        rfl
      simp only [hg]
      rw [hadd]
      congr 1
      have hτ := rd5_mean_procTime_D a hcls
      have hoff : a.off < a.len := a.data.2.2
      have hlH := rd5_mean_len_le a
      have hmemN : ∀ n ∈ 𝓜.namesOf a, 𝓜.nIv n = some a := by
        intro n hn
        simp only [RDModel.namesOf, Finset.mem_filter] at hn
        exact hn.2
      -- the mean of the reverse-trial indicator divided by `q_G`
      have hind : ∀ G : ℕ, G ≤ a.off → ∑ b : Fin (H + 1), π (procTime a) b *
          (if G = 0 then 1 else if (b : ℕ) = G then
            MvPolynomial.C (((qRev d κ c G : ℝ) : ℂ))⁻¹ else 0) = 1 := by
        intro G hG
        by_cases hG0 : G = 0
        · simp only [if_pos hG0, mul_one]
          exact hπ _
        · simp only [if_neg hG0]
          let b₀ : Fin (H + 1) := ⟨G, by omega⟩
          rw [Finset.sum_eq_single b₀]
          · rw [if_pos (show ((b₀ : Fin (H + 1)) : ℕ) = G from rfl)]
            have hr : revHitLaw d H κ c (procTime a : ℕ) b₀ = qRev d κ c G := by
              unfold revHitLaw
              have hb0 : ((b₀ : Fin (H + 1)) : ℕ) = G := rfl
              have hle : G ≤ ((procTime a : Fin (t + 1)) : ℕ) := by omega
              rw [hb0, if_neg hG0, if_pos hle]
            have hq : ((qRev d κ c G : ℝ) : ℂ) ≠ 0 :=
              Complex.ofReal_ne_zero.2 (rd5_mean_qRev_ne_zero hd hκ hc _)
            show MvPolynomial.C (((revHitLaw d H κ c (procTime a : ℕ) b₀ : ℝ) : ℂ)) * _ = _
            rw [hr, ← map_mul, mul_inv_cancel₀ hq, map_one]
          · intro b _ hb
            rw [if_neg (fun e => hb (Fin.ext e)), mul_zero]
          · intro hb
            exact absurd (Finset.mem_univ _) hb
      -- unfold `wD`/`cHat` at a constant hit vector
      have hW : ∀ b : Fin (H + 1), 𝓜.wD ξ w ρ η h (fun _ => b) a =
          ∑ x : Fin d, MvPolynomial.C ((1 - (d : ℂ) *
              (if slotChron w (procTime a) = some x then 1 else 0)) * 𝓜.Bsl w (procTime a) x) *
            (MvPolynomial.C (((pm ξ a.len : ℝ) : ℂ))⁻¹ *
              ∑ n ∈ (𝓜.namesOf a).filter (fun n => 𝓜.nKind n = NKind.D x),
                (if (𝓜.nShape n).2.2 = 0 then 1
                  else if ((b : ℕ) = (𝓜.nShape n).2.2) then
                    MvPolynomial.C (((qRev d κ c (𝓜.nShape n).2.2 : ℝ) : ℂ))⁻¹ else 0) *
                  (𝓜.coef w ρ η n * (1 + MvPolynomial.C (𝓜.ξof h n)))) := fun b => rfl
      simp only [hW]
      rw [rd5_mean_lin]
      calc _ = ∑ x : Fin d, MvPolynomial.C (((pm ξ a.len : ℝ) : ℂ))⁻¹ *
              ∑ n ∈ (𝓜.namesOf a).filter (fun n => 𝓜.nKind n = NKind.D x),
                𝓜.xImp w ρ η n * (1 + MvPolynomial.C (𝓜.ξof h n)) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun n hn => ?_
            have hn' := Finset.mem_filter.1 hn
            have hnIv := hmemN n hn'.1
            rw [hind _ ((hH.length n a hnIv).2.2.2 x hn'.2), one_mul,
              (hH.xsplit w ρ η n).1 x hn'.2 a hnIv]
            ring
        _ = _ := by
            rw [← Finset.mul_sum, rd5_mean_sum_slots]
            · rfl
            · intro n hn
              exact ((hH.names n).1 a (hmemN n hn)).2.2.1.1 hcls
  calc ∑ hits : Fin (t + 1) → Fin (H + 1),
        ((∏ τ : Fin (t + 1), revHitLaw d H κ c τ (hits τ) : ℝ) : ℂ) •
          (𝓜.Sb ξ w ρ η h hits * 𝓜.Db ξ w ρ η h hits)
      = ∑ hits : Fin (t + 1) → Fin (H + 1),
          (∏ τ, π τ (hits τ)) * ∏ a ∈ retained h.1, g a (hits (procTime a)) :=
        Finset.sum_congr rfl fun hits _ => hLHS hits
    _ = ∏ a ∈ retained h.1, ∑ b, π (procTime a) b * g a b :=
        rd5_mean_prod_law π hπ (retained h.1) procTime (rd5_mean_procTime_injOn h.1) g
    _ = _ := Finset.prod_congr rfl hmean

open Classical in
/-- The same theorem under the name requested by the round-1 workflow task. -/
theorem rd5_mean_proof {d : ℕ} (hd : 2 ≤ d) {V : Type} [Fintype V] [DecidableEq V] {m : ℕ}
    {P : DirectedProblem V d} {Qd : Quadrature d m} {t H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ}
    (𝓜 : RDModel P Qd t H Qlen r₁ κ c B) (K : RDConst) (ε ξ Ccap : ℝ) (Dp : V → ℝ)
    (rb bexp n : ℕ) (s T : ℝ) (R : ℕ) (hH : RDHyps hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R)
    (hκ : 0 < κ ∧ κ < 1) (hc : 0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ))
    (w : Word d t) (ρ : Fin t → Fin m) (η : 𝓜.ΦHid) (h : 𝓜.Hd) :
    ∑ hits : Fin (t + 1) → Fin (H + 1),
        ((∏ τ : Fin (t + 1), revHitLaw d H κ c τ (hits τ) : ℝ) : ℂ) •
          (𝓜.Sb ξ w ρ η h hits * 𝓜.Db ξ w ρ η h hits) =
      ∏ a ∈ retained h.1, (1 + MvPolynomial.C (((pm ξ a.len : ℝ) : ℂ))⁻¹ * 𝓜.Xa w ρ η h a) :=
  rd5_mean hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R hH hκ hc w ρ η h

end CritFPTAS.AH.N
