import CritFPTAS.CA1V2_P16_alt_opusPI_Decomp

/-!
# P16 (`core`). The (W2) decomposition: exact cost, conditional form, necessity

combination.md:12, :38, :85 (optional weights read the selected partners `O_*`; (B21) is applied
at fixed required records); words.md:145 ((W2), factorization of histories and coefficients);
ties.md:24 ((M2): the total of the required collections is `exp (C a ℰ)`).

`Connected.cost Z A δ` (CA1V2_P16_Connected.lean:117) is computed from a **fixed** optional gas
`Z`. This module records what the exact (W2) identity can and cannot give.

## Proved (no `sorry`, standard axioms)

* `cost_hardcore_eq`: under a hard-core form with injective footprints the cost **equals** the
  absolute configuration sum (no cancellation between configurations).
* `reqGas`, `required_reqGas`, `cost_reqGas`, `cost_reqGas_le_exp`, `reqGas_cost_unbounded`:
  a required gas of `n` independent components of weight `ω` over any optional gas has cost
  `∏ (1 + ‖ω i‖ e^δ)`; its logarithm is at most `∑ ‖ω i‖ e^δ`, but no affine bound `a + b n`
  holds for all `n`. A bound that adds a class cost linearly (R5 of `altOpusPI.ReqCore`,
  `altKimiR2.ReqBounds`) therefore charges `e^{Θ(activity)}` where the log form charges
  `Θ(activity)`.
* `CondForm`, `condFam`, `hardcore_of_cond`, `cost_le_cond` (**(W2′)**): if every required
  configuration `ρ` is followed by its own optional gas `Zc ρ` (the gas in the presence of `ρ`'s
  emitters), and each `Zc ρ` is in hard-core form relative to the fixed `Z`, then the restricted
  sum is in hard-core form relative to `Z` for the extended family (required configuration,
  touched family), with the product cost bound.
* `PAdm`, `gas`, `gas_empty`, `perturb`, `cost_perturb_le`: two polymer gases on the same
  polymers with disjoint-footprint compatibility; the perturbed gas is in hard-core form relative
  to the unperturbed one, the family being the admissible families of polymers with weights
  `∏ (φ' − φ)`, and the cost is at most `∏ (1 + ‖φ' π − φ π‖ e^{δ |f π|})`.
* `emitToy`, `emitToy_not_literal`, `emitToy_cond`: a required configuration whose presence
  activates optional readers that are inactive in the fixed gas. The literal (W2) (family of the
  required configuration alone) is false; the conditional form holds.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.altCore
open Finset

/-! ## 1. The exact cost of a hard-core sum -/

section Exact
variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : Type} {s : Finset R} {F : R → Finset ι}
  {w : R → ℂ} {Z A : Finset ι → ℂ}

/-- **Exact cost under injective footprints.** -/
theorem cost_hardcore_eq (hZ : Z ∅ = 1) (hA : altOpusPI.Decomp.HardCoreForm s F w Z A)
    (hinj : Set.InjOn F s) (δ : ℝ) :
    Connected.cost Z A δ = ∑ ρ ∈ s, ‖w ρ‖ * Real.exp (δ * ((F ρ).card : ℝ)) := by
  classical
  unfold Connected.cost
  simp_rw [altOpusPI.Decomp.required_hardcore hZ hA]
  rw [← Finset.sum_fiberwise s F (fun ρ => ‖w ρ‖ * Real.exp (δ * ((F ρ).card : ℝ)))]
  refine sum_congr rfl fun T _ => ?_
  rcases (s.filter fun ρ => F ρ = T).eq_empty_or_nonempty with he | ⟨ρ, hρ⟩
  · rw [he]
    simp
  · have hs : s.filter (fun ρ => F ρ = T) = {ρ} := by
      refine eq_singleton_iff_unique_mem.mpr ⟨hρ, fun ρ' hρ' => ?_⟩
      have h1 := mem_filter.mp hρ
      have h2 := mem_filter.mp hρ'
      exact hinj h2.1 h1.1 (h2.2.trans h1.2.symm)
    rw [hs, sum_singleton, sum_singleton, (mem_filter.mp hρ).2]

end Exact

/-! ## 2. A required gas: the class cost is a partition function -/

section Gas
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A required gas of independent components at the sites of `ι`, with weights `ω`, followed by
an arbitrary optional gas `Z` on the complement. -/
def reqGas (Z : Finset ι → ℂ) (ω : ι → ℂ) (S : Finset ι) : ℂ :=
  ∑ T ∈ S.powerset, (∏ i ∈ T, ω i) * Z (S \ T)

theorem required_reqGas (Z : Finset ι → ℂ) (hZ : Z ∅ = 1) (ω : ι → ℂ) (T : Finset ι) :
    Connected.required Z (reqGas Z ω) T = ∏ i ∈ T, ω i :=
  altOpusPI.Decomp.required_unique Z _ (fun T => ∏ i ∈ T, ω i) hZ (fun _ => rfl) T

/-- **The cost of a required gas is the full product**, whatever the optional gas. -/
theorem cost_reqGas (Z : Finset ι → ℂ) (hZ : Z ∅ = 1) (ω : ι → ℂ) (δ : ℝ) :
    Connected.cost Z (reqGas Z ω) δ = ∏ i, (1 + ‖ω i‖ * Real.exp δ) := by
  unfold Connected.cost
  simp_rw [required_reqGas Z hZ ω, norm_prod]
  rw [Finset.prod_one_add, powerset_univ]
  refine sum_congr rfl fun T _ => ?_
  rw [prod_mul_distrib, prod_const, ← Real.exp_nat_mul, mul_comm (T.card : ℝ) δ]

/-- The logarithm of a required-gas cost is at most its total activity. -/
theorem cost_reqGas_le_exp (Z : Finset ι → ℂ) (hZ : Z ∅ = 1) (ω : ι → ℂ) (δ : ℝ) :
    Connected.cost Z (reqGas Z ω) δ ≤ Real.exp (∑ i, ‖ω i‖ * Real.exp δ) := by
  rw [cost_reqGas Z hZ ω δ]
  exact Real.prod_one_add_le_exp_sum _ fun i => by positivity

/-- An exponential eventually exceeds every affine bound. -/
theorem exists_pow_gt (a b q : ℝ) (hq : 1 < q) : ∃ n : ℕ, a + b * n < q ^ n := by
  have h0 := tendsto_pow_const_div_const_pow_of_one_lt 0 hq
  have h1 := tendsto_pow_const_div_const_pow_of_one_lt 1 hq
  have h : Filter.Tendsto (fun n : ℕ => a * ((n : ℝ) ^ 0 / q ^ n) + b * ((n : ℝ) ^ 1 / q ^ n))
      Filter.atTop (nhds 0) := by
    simpa using (h0.const_mul a).add (h1.const_mul b)
  obtain ⟨n, hn⟩ := (h.eventually (eventually_lt_nhds zero_lt_one)).exists
  refine ⟨n, ?_⟩
  have hq0 : 0 < q ^ n := pow_pos (zero_lt_one.trans hq) n
  have he : a * ((n : ℝ) ^ 0 / q ^ n) + b * ((n : ℝ) ^ 1 / q ^ n) = (a + b * n) / q ^ n := by
    field_simp
  rw [he, div_lt_one hq0] at hn
  exact hn

/-- **No affine bound on the class cost.** For `n` independent required components of weight
`ω₀ > 0` (empty optional gas), the cost exceeds `a + b n` for some `n`, for every `a, b`. -/
theorem reqGas_cost_unbounded (a b ω₀ δ : ℝ) (hω : 0 < ω₀) :
    ∃ n : ℕ, a + b * n < Connected.cost (fun _ : Finset (Fin n) => (1 : ℂ))
      (reqGas (fun _ => 1) (fun _ => (ω₀ : ℂ))) δ := by
  obtain ⟨n, hn⟩ := exists_pow_gt a b (1 + ω₀ * Real.exp δ)
    (by have := Real.exp_pos δ; nlinarith)
  refine ⟨n, ?_⟩
  rw [cost_reqGas _ rfl, prod_const, card_univ, Fintype.card_fin, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hω]
  exact hn

end Gas

/-! ## 3. (W2′): the conditional hard-core form -/

section Cond
variable {ι : Type} [Fintype ι] [DecidableEq ι] {R T : Type} [DecidableEq R] [DecidableEq T]

/-- **(W2′)**: every required configuration `ρ ∈ s` (footprint `F ρ`, weight `w ρ`) is
followed by its own optional gas `Zc ρ` on the complement of its footprint. -/
def CondForm (s : Finset R) (F : R → Finset ι) (w : R → ℂ) (Zc : R → Finset ι → ℂ)
    (A : Finset ι → ℂ) : Prop :=
  ∀ S, A S = ∑ ρ ∈ s.filter (fun ρ => F ρ ⊆ S), w ρ * Zc ρ (S \ F ρ)

/-- The extended family: a required configuration with a touched family off its footprint. -/
def condFam (s : Finset R) (F : R → Finset ι) (t : R → Finset T) (G : R → T → Finset ι) :
    Finset (Σ _ : R, T) :=
  (s.sigma t).filter fun p => Disjoint (G p.1 p.2) (F p.1)

variable {s : Finset R} {F : R → Finset ι} {w : R → ℂ} {Zc : R → Finset ι → ℂ}
  {A Z : Finset ι → ℂ} {t : R → Finset T} {G : R → T → Finset ι} {v : R → T → ℂ}

/-- **(W2′) gives a hard-core form relative to the fixed gas** for the extended family. -/
theorem hardcore_of_cond (hA : CondForm s F w Zc A)
    (hZc : ∀ ρ ∈ s, altOpusPI.Decomp.HardCoreForm (t ρ) (G ρ) (v ρ) Z (Zc ρ)) :
    altOpusPI.Decomp.HardCoreForm (condFam s F t G) (fun p => F p.1 ∪ G p.1 p.2)
      (fun p => w p.1 * v p.1 p.2) Z A := by
  intro S
  rw [hA S, condFam, filter_filter, sum_filter, sum_filter, sum_sigma]
  refine sum_congr rfl fun ρ hρ => ?_
  rw [hZc ρ hρ (S \ F ρ), sum_filter, mul_sum]
  by_cases hF : F ρ ⊆ S
  · rw [if_pos hF]
    refine sum_congr rfl fun τ _ => ?_
    have hc : G ρ τ ⊆ S \ F ρ ↔ Disjoint (G ρ τ) (F ρ) ∧ F ρ ∪ G ρ τ ⊆ S := by
      rw [subset_sdiff, union_subset_iff]
      tauto
    by_cases hG : G ρ τ ⊆ S \ F ρ
    · rw [if_pos hG, if_pos (hc.mp hG), sdiff_sdiff_left, mul_assoc, sup_eq_union]
    · rw [if_neg hG, if_neg (fun h => hG (hc.mpr h)), mul_zero]
  · rw [if_neg hF]
    refine (sum_eq_zero fun τ _ => ?_).symm
    rw [if_neg]
    intro h
    exact hF ((subset_union_left).trans h.2)

/-- **The cost under (W2′)**: required weight with footprint price, times the touched-family
cost. -/
theorem cost_le_cond (hZ : Z ∅ = 1) (hA : CondForm s F w Zc A)
    (hZc : ∀ ρ ∈ s, altOpusPI.Decomp.HardCoreForm (t ρ) (G ρ) (v ρ) Z (Zc ρ)) (δ : ℝ) :
    Connected.cost Z A δ ≤ ∑ ρ ∈ s, ‖w ρ‖ * Real.exp (δ * ((F ρ).card : ℝ)) *
      ∑ τ ∈ t ρ, ‖v ρ τ‖ * Real.exp (δ * ((G ρ τ).card : ℝ)) := by
  refine (altOpusPI.Decomp.cost_le_hardcore hZ (hardcore_of_cond hA hZc) δ).trans ?_
  set g : (Σ _ : R, T) → ℝ := fun p => ‖w p.1‖ * Real.exp (δ * ((F p.1).card : ℝ)) *
    (‖v p.1 p.2‖ * Real.exp (δ * ((G p.1 p.2).card : ℝ))) with hg
  have hle : ∀ p ∈ condFam s F t G, ‖w p.1 * v p.1 p.2‖ *
      Real.exp (δ * ((F p.1 ∪ G p.1 p.2).card : ℝ)) = g p := by
    intro p hp
    have hd := (mem_filter.mp hp).2
    rw [card_union_of_disjoint hd.symm, norm_mul, hg]
    push_cast
    rw [mul_add, Real.exp_add]
    ring
  rw [sum_congr rfl hle]
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun p _ _ => by positivity)).trans_eq ?_
  rw [sum_sigma]
  refine sum_congr rfl fun ρ _ => ?_
  rw [mul_sum]

end Cond

/-! ## 4. Perturbing the activities of a polymer gas -/

section Polymer
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Type} [Fintype P] [DecidableEq P]
  (f : P → Finset ι)

/-- Families of polymers with pairwise disjoint footprints. -/
def PAdm (Γ : Finset P) : Prop := ∀ π ∈ Γ, ∀ π' ∈ Γ, π ≠ π' → Disjoint (f π) (f π')

instance (Γ : Finset P) : Decidable (PAdm f Γ) := by
  unfold PAdm
  infer_instance

/-- The polymer gas with activities `φ` restricted to the sites `S`. -/
def gas (φ : P → ℂ) (S : Finset ι) : ℂ :=
  ∑ Γ ∈ univ.filter (fun Γ => PAdm f Γ ∧ Γ.biUnion f ⊆ S), ∏ π ∈ Γ, φ π

variable {f}

lemma padm_mono {Γ Γ' : Finset P} (h : PAdm f Γ) (hs : Γ' ⊆ Γ) : PAdm f Γ' :=
  fun π hπ π' hπ' hne => h π (hs hπ) π' (hs hπ') hne

theorem gas_empty (hne : ∀ π, (f π).Nonempty) (φ : P → ℂ) : gas f φ ∅ = 1 := by
  unfold gas
  have he : univ.filter (fun Γ : Finset P => PAdm f Γ ∧ Γ.biUnion f ⊆ ∅) = {∅} := by
    ext Γ
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨_, h⟩
      refine eq_empty_of_forall_notMem fun π hπ => ?_
      obtain ⟨i, hi⟩ := hne π
      exact notMem_empty i (h (mem_biUnion.mpr ⟨π, hπ, hi⟩))
    · rintro rfl
      exact ⟨fun π hπ => absurd hπ (notMem_empty π), by simp⟩
  rw [he, sum_singleton, prod_empty]

/-- **The perturbed gas is in hard-core form relative to the unperturbed gas**: the family is
the admissible families `Γ₁`, with footprint `⋃ f` and weight `∏ (φ' − φ)`. -/
theorem perturb (hne : ∀ π, (f π).Nonempty) (φ φ' : P → ℂ) :
    altOpusPI.Decomp.HardCoreForm (univ.filter (PAdm f)) (fun Γ => Γ.biUnion f)
      (fun Γ => ∏ π ∈ Γ, (φ' π - φ π)) (gas f φ) (gas f φ') := by
  intro S
  set ψ : P → ℂ := fun π => φ' π - φ π with hψ
  set X := univ.filter (fun Γ : Finset P => PAdm f Γ ∧ Γ.biUnion f ⊆ S)
  -- expand each product of `φ' = ψ + φ`
  have hL : gas f φ' S = ∑ x ∈ X.sigma (fun Γ => Γ.powerset),
      (∏ π ∈ x.2, ψ π) * ∏ π ∈ x.1 \ x.2, φ π := by
    rw [gas, sum_sigma]
    refine sum_congr rfl fun Γ _ => ?_
    rw [← prod_add]
    exact prod_congr rfl fun π _ => by rw [hψ]; ring
  have hR : (∑ Γ ∈ (univ.filter (PAdm f)).filter (fun Γ => Γ.biUnion f ⊆ S),
      (∏ π ∈ Γ, ψ π) * gas f φ (S \ Γ.biUnion f)) =
      ∑ y ∈ X.sigma (fun Γ₁ => univ.filter (fun Γ₂ : Finset P =>
          PAdm f Γ₂ ∧ Γ₂.biUnion f ⊆ S \ Γ₁.biUnion f)),
        (∏ π ∈ y.1, ψ π) * ∏ π ∈ y.2, φ π := by
    rw [filter_filter, sum_sigma]
    exact sum_congr rfl fun Γ₁ _ => by rw [gas, mul_sum]
  rw [hL, hR]
  refine sum_bij' (fun x _ => ⟨x.2, x.1 \ x.2⟩) (fun y _ => ⟨y.1 ∪ y.2, y.1⟩) ?_ ?_ ?_ ?_ ?_
  · -- forward map lands in the target
    rintro ⟨Γ, Γ₁⟩ hx
    rw [mem_sigma] at hx ⊢
    dsimp only at hx ⊢
    obtain ⟨hΓ, hΓ₁⟩ := hx
    obtain ⟨hA, hS⟩ := (mem_filter.mp hΓ).2
    have hsub := mem_powerset.mp hΓ₁
    refine ⟨mem_filter.mpr ⟨mem_univ _, padm_mono hA hsub,
      (biUnion_subset_biUnion_of_subset_left _ hsub).trans hS⟩,
      mem_filter.mpr ⟨mem_univ _, padm_mono hA sdiff_subset, ?_⟩⟩
    intro i hi
    obtain ⟨π, hπ, hiπ⟩ := mem_biUnion.mp hi
    obtain ⟨hπΓ, hπΓ₁⟩ := mem_sdiff.mp hπ
    refine mem_sdiff.mpr ⟨hS (mem_biUnion.mpr ⟨π, hπΓ, hiπ⟩), fun hi' => ?_⟩
    obtain ⟨π', hπ', hiπ'⟩ := mem_biUnion.mp hi'
    have hne' : π ≠ π' := fun he => hπΓ₁ (he ▸ hπ')
    exact disjoint_left.mp (hA π hπΓ π' (hsub hπ') hne') hiπ hiπ'
  · -- backward map lands in the source
    rintro ⟨Γ₁, Γ₂⟩ hy
    rw [mem_sigma] at hy ⊢
    dsimp only at hy ⊢
    obtain ⟨hΓ₁, hΓ₂⟩ := hy
    obtain ⟨hA₁, hS₁⟩ := (mem_filter.mp hΓ₁).2
    obtain ⟨hA₂, hS₂⟩ := (mem_filter.mp hΓ₂).2
    refine ⟨mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, mem_powerset.mpr subset_union_left⟩
    · intro π hπ π' hπ' hne'
      rcases mem_union.mp hπ with h1 | h2 <;> rcases mem_union.mp hπ' with h1' | h2'
      · exact hA₁ π h1 π' h1' hne'
      · refine disjoint_left.mpr fun i hi hi' => ?_
        exact (mem_sdiff.mp (hS₂ (mem_biUnion.mpr ⟨π', h2', hi'⟩))).2
          (mem_biUnion.mpr ⟨π, h1, hi⟩)
      · refine disjoint_left.mpr fun i hi hi' => ?_
        exact (mem_sdiff.mp (hS₂ (mem_biUnion.mpr ⟨π, h2, hi⟩))).2
          (mem_biUnion.mpr ⟨π', h1', hi'⟩)
      · exact hA₂ π h2 π' h2' hne'
    · rw [union_biUnion]
      exact union_subset hS₁ (hS₂.trans sdiff_subset)
  · -- left inverse
    rintro ⟨Γ, Γ₁⟩ hx
    rw [mem_sigma] at hx
    dsimp only at hx ⊢
    have hsub := mem_powerset.mp hx.2
    simp only [union_sdiff_of_subset hsub]
  · -- right inverse
    rintro ⟨Γ₁, Γ₂⟩ hy
    rw [mem_sigma] at hy
    dsimp only at hy ⊢
    obtain ⟨_, hS₂⟩ := (mem_filter.mp hy.2).2
    have hdisj : Disjoint Γ₁ Γ₂ := by
      refine disjoint_left.mpr fun π h1 h2 => ?_
      obtain ⟨i, hi⟩ := hne π
      exact (mem_sdiff.mp (hS₂ (mem_biUnion.mpr ⟨π, h2, hi⟩))).2
        (mem_biUnion.mpr ⟨π, h1, hi⟩)
    simp only [union_sdiff_cancel_left hdisj]
  · -- the weights agree
    rintro ⟨Γ, Γ₁⟩ _
    rfl

/-- **The cost of a perturbation**: at most the product over polymers of
`1 + ‖φ' − φ‖ e^{δ |f|}`. -/
theorem cost_perturb_le (hne : ∀ π, (f π).Nonempty) (φ φ' : P → ℂ) (δ : ℝ) :
    Connected.cost (gas f φ) (gas f φ') δ ≤
      ∏ π, (1 + ‖φ' π - φ π‖ * Real.exp (δ * ((f π).card : ℝ))) := by
  refine (altOpusPI.Decomp.cost_le_hardcore (gas_empty hne φ) (perturb hne φ φ') δ).trans ?_
  rw [prod_one_add, powerset_univ]
  have hterm : ∀ Γ ∈ univ.filter (PAdm f), ‖∏ π ∈ Γ, (φ' π - φ π)‖ *
      Real.exp (δ * ((Γ.biUnion f).card : ℝ)) =
      ∏ π ∈ Γ, ‖φ' π - φ π‖ * Real.exp (δ * ((f π).card : ℝ)) := by
    intro Γ hΓ
    have hA := (mem_filter.mp hΓ).2
    rw [card_biUnion (fun π hπ π' hπ' hne' => hA π hπ π' hπ' hne'), norm_prod, prod_mul_distrib]
    push_cast
    rw [mul_sum, Real.exp_sum]
  rw [sum_congr rfl hterm]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun Γ _ _ => prod_nonneg fun π _ => by positivity)

end Polymer

/-! ## 5. Necessity of the conditional form: optional readers activated by a required part -/

section Emit
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A required configuration of footprint `F₀` and weight `w₀`; in its presence each optional
reader `i ∉ F₀` has activity `ψ i`, while the fixed optional gas (`Z ≡ 1`) has no active reader.
This is the shape of `P7.mean_product` (CA1V2_P7.lean:170): every active `.z4` reader of a
placement uses `deliveries x w c`, the emissions of the whole placement. -/
def emitToy (F₀ : Finset ι) (w₀ : ℂ) (ψ : ι → ℂ) (S : Finset ι) : ℂ :=
  if F₀ ⊆ S then w₀ * ∏ i ∈ S \ F₀, (1 + ψ i) else 0

/-- **The literal (W2) fails**: the family consisting of the required configuration alone is
not a hard-core form relative to the fixed gas as soon as one reader is activated. -/
theorem emitToy_not_literal (F₀ : Finset ι) (w₀ : ℂ) (ψ : ι → ℂ) (hw : w₀ ≠ 0) (i : ι)
    (hi : i ∉ F₀) (hψ : ψ i ≠ 0) :
    ¬ altOpusPI.Decomp.HardCoreForm ({()} : Finset Unit) (fun _ => F₀) (fun _ => w₀)
      (fun _ => (1 : ℂ)) (emitToy F₀ w₀ ψ) := by
  intro hA
  have h := hA (insert i F₀)
  have hF : F₀ ⊆ insert i F₀ := subset_insert _ _
  have hd : insert i F₀ \ F₀ = {i} := by
    ext j
    simp only [mem_sdiff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact h1
      · exact absurd h1 h2
    · rintro rfl
      exact ⟨Or.inl rfl, hi⟩
  rw [emitToy, if_pos hF, hd, prod_singleton, filter_singleton, if_pos hF, sum_singleton,
    mul_one] at h
  have : w₀ * ψ i = 0 := by linear_combination h
  exact (mul_ne_zero hw hψ) this

/-- **The conditional form holds**: the gas in the presence of the required configuration is
`∏ (1 + ψ)`. -/
theorem emitToy_cond (F₀ : Finset ι) (w₀ : ℂ) (ψ : ι → ℂ) :
    CondForm ({()} : Finset Unit) (fun _ => F₀) (fun _ => w₀)
      (fun _ S => ∏ i ∈ S, (1 + ψ i)) (emitToy F₀ w₀ ψ) := by
  intro S
  rw [emitToy, filter_singleton]
  split_ifs <;> simp

end Emit

end CritFPTAS.CA1V2J.P16.altCore
end
