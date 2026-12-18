import CriticalCounting.Walks.Prop31.Lift.Inst

/-!
# Walks Prop 3.1, lane L6: Lemma 4.1 from Proposition 6.1 (blueprint B2 S6.12–S6.15)

Paper (*Critical Ising and hard-core counting by compressing walks*, §4 and §6, tex 505–527):

> **Lemma 4.1 (Mixed erasures).** Fix `P`. Let `m ≤ 2(n+2)` independent words from fixed starts be
> internally live, with laws of density at most `e^{2L²}` against the nominal walk. Suppose each
> word has `b(A_j) ≤ P`, the expected lists satisfy `b(Σ_j 𝔼 A_j) ≤ P`, and `D` contains the
> initial predecessors with `b(D) ≤ P`. [...] Then `Σ_{|Q|=R} 𝔼|∂_Q f_D(∅)|² ≤ P^R`.
>
> *Proof of Lemma 4.1 from Proposition 6.1.* Induct on `q = 1, …, R` [...] Integrate the joint
> resolvents on fixed contours inside the analytic domain [...] Similarity gives a bounded
> operator `f̃_D`. Its empty input in (eq:blocks) gives (eq:mixed).

Blueprint B2 S6.12 (induction), S6.13 (root perturbation), S6.14 (Lemma 4.1, derived form), S6.15
(alignment with B1's I-41, which lane L5 states as `Scale.I41 d U`).

## Main theorem

`lemma41_of_prop61 (hd : 2 ≤ d) : Prop61 d → ∀ U, IsOpen U → (∀ y ∈ realBox d, ofRealVec y ∈ U) →
Scale.I41 d U`.

## Proof map (S6.15)

* `S := c_S L^{K_S}` with `c_S = max(c_h, c₀, c_X)`, `K_S = max(K_h, K₀, 1)`, where `c₀, K₀` are the
  thresholds of `Prop61` and `c_X = d √(2 K_bub)` pays the extra deletions `X_i` of the sites
  (`|X_i| ≤ d`, L3's bubble bound `Σ_y G(x,y)² ≤ K_bub ℓ`, `accLe_small`).
* `β* = min(L^{-C_β}, γ_U)`, `α* = min((β*/L)^{C_α}, β*/(√(L^{C₁})(1 + log L)))` (`betaStar`,
  `alphaStar`), `γ_U, K_U` from `mixed_bound_of_nhds` (L7's FC.8 + FC.9).
* `Sys.ind_of_prop61` (S6.12) and `Sys.root_perturb` (S6.13) for the directed start
  `⟨S_* ∖ {y_i}, c_i, backPort c_i y_i⟩` of each present site (`y_i ∈ X_i` a neighbour of `c_i`) with
  prior `D ∪ X_i`; absent sites and sites outside `S_*` have the constant angle `0`.
* `mixed_bound_of_nhds` (S6.14) and `sum_E_mixed` (I-41's double sum = sum over assignments).
* Constants: `Σ ≤ K_U² L! α*^{-2L} ≤ (C₄ L^{K₄})^L` with
  `C₄ = max(max(1, K_U²) c₁², C_P, 1)`, `c₁ = max(1, γ_U⁻¹)^{C_α+1}`, `K₄ = 2k₁ + 1`,
  `k₁ = (C_β+1)C_α + C₁ + C_β + 1`; `L ≥ C₄ + log(n+2)` gives `L ≥ C_P + log(n+2)` (Prop 6.1's
  threshold, R-B2 MINOR 2) and `L ≥ 1`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Lift

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Scale
open CriticalCounting.HardCore.Walk Asg

/-! ### The constants `β*`, `α*` (B2 S6.12 "Choices") -/

/-- `β* = min(L^{-C_β}, γ_U)`. -/
def betaStar (L γ : ℝ) (Cβ : ℕ) : ℝ := min ((L ^ Cβ)⁻¹) γ

/-- `α* = min((β*/L)^{C_α}, β*/(√(L^{C₁})(1 + log L)))`. -/
def alphaStar (L γ : ℝ) (C₁ Cβ Cα : ℕ) : ℝ :=
  min ((betaStar L γ Cβ / L) ^ Cα) (betaStar L γ Cβ / (√(L ^ C₁) * (1 + Real.log L)))

section Consts

variable {L γ : ℝ} (hL : 1 ≤ L) (hγ : 0 < γ) (C₁ Cβ Cα : ℕ)
include hL hγ

lemma betaStar_pos : 0 < betaStar L γ Cβ :=
  lt_min (inv_pos.mpr (pow_pos (by linarith) _)) hγ

lemma one_add_log_pos : 0 < 1 + Real.log L := by
  have := Real.log_nonneg hL; linarith

lemma alphaStar_pos : 0 < alphaStar L γ C₁ Cβ Cα := by
  have hβ := betaStar_pos hL hγ Cβ
  refine lt_min (pow_pos (div_pos hβ (by linarith)) _) (div_pos hβ (mul_pos ?_ (one_add_log_pos hL hγ)))
  exact Real.sqrt_pos.mpr (pow_pos (by linarith) _)

lemma alphaStar_spec :
    alphaStar L γ C₁ Cβ Cα * √(L ^ C₁) * (1 + Real.log L) ≤ betaStar L γ Cβ := by
  have hpos : 0 < √(L ^ C₁) * (1 + Real.log L) :=
    mul_pos (Real.sqrt_pos.mpr (pow_pos (by linarith) _)) (one_add_log_pos hL hγ)
  rw [mul_assoc]
  exact (le_div_iff₀ hpos).mp (min_le_right _ _)

lemma inv_betaStar_le : (betaStar L γ Cβ)⁻¹ ≤ max 1 γ⁻¹ * L ^ Cβ := by
  have hL1 : 1 ≤ L ^ Cβ := one_le_pow₀ hL
  have hg : 1 ≤ max 1 γ⁻¹ := le_max_left _ _
  rcases min_choice ((L ^ Cβ)⁻¹) γ with h | h
  · rw [betaStar, h, inv_inv]; nlinarith
  · rw [betaStar, h]
    calc γ⁻¹ ≤ max 1 γ⁻¹ := le_max_right _ _
      _ = max 1 γ⁻¹ * 1 := (mul_one _).symm
      _ ≤ max 1 γ⁻¹ * L ^ Cβ := mul_le_mul_of_nonneg_left hL1 (by linarith)

/-- `1/α* ≤ c₁ L^{k₁}`. -/
lemma inv_alphaStar_le : (alphaStar L γ C₁ Cβ Cα)⁻¹
    ≤ (max 1 γ⁻¹) ^ (Cα + 1) * L ^ ((Cβ + 1) * Cα + C₁ + Cβ + 1) := by
  set g := max 1 γ⁻¹
  set β := betaStar L γ Cβ
  have hg : 1 ≤ g := le_max_left _ _
  have hβ := betaStar_pos hL hγ Cβ
  have hβi := inv_betaStar_le hL hγ Cβ
  have hL0 : 0 < L := by linarith
  have hpowL : ∀ {e e' : ℕ}, e ≤ e' → L ^ e ≤ L ^ e' := fun h => pow_le_pow_right₀ hL h
  have hgpow : g ≤ g ^ (Cα + 1) := le_self_pow₀ hg (by omega)
  have hgpow' : g ^ Cα ≤ g ^ (Cα + 1) := pow_le_pow_right₀ hg (by omega)
  rcases min_choice ((β / L) ^ Cα) (β / (√(L ^ C₁) * (1 + Real.log L))) with h | h
  · rw [alphaStar, h, ← inv_pow, inv_div]
    calc (L / β) ^ Cα = (L * β⁻¹) ^ Cα := by rw [div_eq_mul_inv]
      _ ≤ (L * (g * L ^ Cβ)) ^ Cα :=
          pow_le_pow_left₀ (mul_nonneg hL0.le (inv_nonneg.mpr hβ.le))
            (mul_le_mul_of_nonneg_left hβi hL0.le) _
      _ = g ^ Cα * L ^ ((Cβ + 1) * Cα) := by ring
      _ ≤ g ^ (Cα + 1) * L ^ ((Cβ + 1) * Cα + C₁ + Cβ + 1) :=
          mul_le_mul hgpow' (hpowL (by omega)) (by positivity) (by positivity)
  · rw [alphaStar, h, inv_div]
    have hs : √(L ^ C₁) ≤ L ^ C₁ := Real.sqrt_le_self_iff.mpr (Or.inr (one_le_pow₀ hL))
    have hlog : 1 + Real.log L ≤ L := by linarith [Real.log_le_sub_one_of_pos hL0]
    calc √(L ^ C₁) * (1 + Real.log L) / β = √(L ^ C₁) * (1 + Real.log L) * β⁻¹ := div_eq_mul_inv _ _
      _ ≤ L ^ C₁ * L * (g * L ^ Cβ) :=
          mul_le_mul (mul_le_mul hs hlog (one_add_log_pos hL hγ).le (by positivity)) hβi
            (inv_nonneg.mpr hβ.le) (by positivity)
      _ = g * L ^ (C₁ + 1 + Cβ) := by ring
      _ ≤ g ^ (Cα + 1) * L ^ ((Cβ + 1) * Cα + C₁ + Cβ + 1) :=
          mul_le_mul hgpow (hpowL (by omega)) (by positivity) (by positivity)

end Consts

/-- From `c_L² X ≤ K²` and `1/α ≤ c₁ L^{k₁}`: `X ≤ (max(1,K²) c₁² L^{2k₁+1})^L`. -/
lemma final_bound {L : ℕ} (hL : 1 ≤ L) {α K X c₁ : ℝ} (hα : 0 < α) (k₁ : ℕ)
    (hαinv : α⁻¹ ≤ c₁ * (L : ℝ) ^ k₁) (hX : cK α L ^ 2 * X ≤ K ^ 2) :
    X ≤ (max 1 (K ^ 2) * c₁ ^ 2 * (L : ℝ) ^ (2 * k₁ + 1)) ^ L := by
  have hc : 0 < cK α L ^ 2 := pow_pos (cK_pos hα L) 2
  have hX' : X ≤ K ^ 2 * (L.factorial : ℝ) * (α⁻¹) ^ (2 * L) := by
    have h1 : X ≤ K ^ 2 / cK α L ^ 2 := by
      rw [le_div_iff₀ hc]; linarith [hX]
    refine h1.trans (le_of_eq ?_)
    have hf : (L.factorial : ℝ) ≠ 0 := by exact_mod_cast L.factorial_ne_zero
    have ha : α ^ (2 * L) ≠ 0 := pow_ne_zero _ hα.ne'
    rw [cK_sq, inv_pow]
    field_simp
  have hL0 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hM : K ^ 2 ≤ (max 1 (K ^ 2)) ^ L :=
    (le_max_right _ _).trans (le_self_pow₀ (le_max_left _ _) (by omega))
  have hF : (L.factorial : ℝ) ≤ (L : ℝ) ^ L := by exact_mod_cast Nat.factorial_le_pow L
  have hA : (α⁻¹) ^ (2 * L) ≤ (c₁ * (L : ℝ) ^ k₁) ^ (2 * L) :=
    pow_le_pow_left₀ (inv_nonneg.mpr hα.le) hαinv _
  refine hX'.trans ?_
  calc K ^ 2 * (L.factorial : ℝ) * (α⁻¹) ^ (2 * L)
      ≤ (max 1 (K ^ 2)) ^ L * (L : ℝ) ^ L * (c₁ * (L : ℝ) ^ k₁) ^ (2 * L) := by
        gcongr
    _ = (max 1 (K ^ 2) * c₁ ^ 2 * (L : ℝ) ^ (2 * k₁ + 1)) ^ L := by
        ring

/-! ### Sites: cost of the extra deletions, directed starts -/

section Sites

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ}

/-- `b(X) ≤ d √(K_bub ℓ)` for `|X| ≤ d` (bubble bound of Lemma 5.1, L3). -/
lemma accLe_small (hd : 2 ≤ d) (P : PortNumbering G d) (Sst X : Finset V) (hX : X.card ≤ d) :
    AccLe G d Sst (indS X) (d * √(bubbleConst d * Geom.ell (Fintype.card V))) := by
  intro x _
  have hb := Geom.bubble_onSet hd (degree_le_of_portNumbering P) Sst x
  have hpt : ∀ z, gr G d Sst x z ≤ √(bubbleConst d * Geom.ell (Fintype.card V)) := fun z => by
    have h1 : gr G d Sst x z ^ 2 ≤ bubbleConst d * Geom.ell (Fintype.card V) :=
      (single_le_sum (f := fun y => green (Geom.onSet G Sst) d x y ^ 2)
        (fun y _ => sq_nonneg _) (mem_univ z)).trans hb
    exact (le_abs_self _).trans (Real.abs_le_sqrt h1)
  have hsum : ∑ z, indS X z = (X.card : ℝ) := by
    simp [indS]
  calc ∑ z, gr G d Sst x z * indS X z
      ≤ ∑ z, √(bubbleConst d * Geom.ell (Fintype.card V)) * indS X z :=
        sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (hpt z) (indS_nonneg X z)
    _ = (X.card : ℝ) * √(bubbleConst d * Geom.ell (Fintype.card V)) := by
        rw [← mul_sum, hsum, mul_comm]
    _ ≤ d * √(bubbleConst d * Geom.ell (Fintype.card V)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hX) (Real.sqrt_nonneg _)

/-- `√(K_bub ℓ) ≤ √(2 K_bub) L` once `L ≥ max(1, log(n+2))`. -/
lemma sqrt_bub_le {n : ℕ} {L : ℝ} (hL1 : 1 ≤ L) (hLn : Real.log ((n : ℝ) + 2) ≤ L) (B : ℝ)
    (hB : 0 ≤ B) : √(B * Geom.ell n) ≤ √(2 * B) * L := by
  have hell : Geom.ell n ≤ 2 * L := by
    unfold Geom.ell
    have h2 : Real.log (2 * (n : ℝ) + 2) ≤ Real.log 2 + Real.log ((n : ℝ) + 2) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      exact Real.log_le_log (by positivity) (by linarith)
    have := Real.log_two_lt_d9
    linarith
  have hL0 : 0 ≤ L := by linarith
  calc √(B * Geom.ell n) ≤ √(B * (2 * L)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hell hB)
    _ = √(2 * B) * √L := by rw [← Real.sqrt_mul (by positivity)]; ring_nf
    _ ≤ √(2 * B) * L :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_self_iff.mpr (Or.inr hL1)) (Real.sqrt_nonneg _)

/-- The directed start of a present site `(c, X)` with a neighbour `y ∈ X` (B2 S6.15 (4)). -/
lemma dirStart_site (P : PortNumbering G d) {Sst : Finset V} {c y : V} (hc : c ∈ Sst)
    (hadj : G.Adj c y) : DirStart P Sst ⟨Sst.erase y, c, P.backPort c y⟩ y := by
  have hnb : P.nbr c (P.backPort c y) = some y := P.nbr_backPort ((P.adj_iff c y).mp hadj)
  refine ⟨⟨mem_erase.mpr ⟨G.ne_of_adj hadj, hc⟩, fun u hu => ?_⟩, hnb, rfl⟩
  have : u = y := Option.some_injective _ (hu.symm.trans hnb)
  subst this
  exact notMem_erase u Sst

lemma site_sets {Sst D X E : Finset V} {y : V} (hy : y ∈ X) :
    (Sst.erase y) \ ((D ∪ X) ∪ E) = Sst \ ((D ∪ E) ∪ X) := by
  ext v
  simp only [mem_sdiff, mem_erase, mem_union]
  by_cases hv : v = y
  · subst hv; simp [hy]
  · tauto

end Sites

/-! ### Lemma 4.1 -/

/-- **Lemma 4.1 (Mixed erasures) from Proposition 6.1**, in the exact form `I41` that §4 uses
(B1 I-41, stated by lane L5): blueprint B2 S6.12–S6.15. -/
theorem lemma41_of_prop61 {d : ℕ} (hd : 2 ≤ d) (h61 : Prop61 d) (O : Set (Fin d → ℂ))
    (hO : IsOpen O) (hObox : ∀ y ∈ realBox d, ofRealVec y ∈ O) : I41 d O := by
  intro ch Kh hch
  obtain ⟨c₀, K₀, h61'⟩ := h61
  set cX : ℝ := d * √(2 * bubbleConst d) with hcX
  set cS : ℝ := max (max ch c₀) cX with hcS
  set KS : ℕ := max (max Kh K₀) 1 with hKS
  obtain ⟨CP, C₁, Cβ, Cα, hinst⟩ := h61' cS KS
    ((le_max_right _ _).trans (le_max_left _ _)) ((le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨γ, K, hγ, hmix⟩ := mixed_bound_of_nhds O hO (A0 d) (A0_nonneg d)
    (fun y hy => hObox y hy)
  set k₁ : ℕ := (Cβ + 1) * Cα + C₁ + Cβ + 1 with hk₁
  set c₁ : ℝ := (max 1 γ⁻¹) ^ (Cα + 1) with hc₁
  set C₄ : ℝ := max (max 1 (K ^ 2) * c₁ ^ 2) (max CP 1) with hC₄
  refine ⟨C₄, 2 * k₁ + 1, lt_of_lt_of_le one_pos ((le_max_right _ _).trans (le_max_right _ _)), ?_⟩
  intro V _ _ G _ P hP Sst L hL m hm ℓ σ q ρ hq hℓ hlive hdens hW1 hW2 D hD hDc site hsite f hf hf1
  -- facts on `L`
  have hlog0 : 0 ≤ Real.log ((Fintype.card V : ℝ) + 2) :=
    Real.log_nonneg (by have := (Nat.cast_nonneg (Fintype.card V) : (0 : ℝ) ≤ _); linarith)
  have hC4P : CP ≤ C₄ := (le_max_left _ _).trans (le_max_right _ _)
  have hC41 : 1 ≤ C₄ := (le_max_right _ _).trans (le_max_right _ _)
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hL1' : 1 ≤ L := by exact_mod_cast hL1
  have hLP : CP + Real.log ((Fintype.card V : ℝ) + 2) ≤ L := by linarith
  have hLn : Real.log ((Fintype.card V : ℝ) + 2) ≤ L := by linarith
  have hL0 : (0 : ℝ) < L := by linarith
  -- the polynomial `S`
  set S : ℝ := cS * (L : ℝ) ^ KS with hS
  have hcS0 : 0 < cS := lt_of_lt_of_le hch ((le_max_left _ _).trans (le_max_left _ _))
  have hS0 : 0 ≤ S := by positivity
  have hPh : ch * (L : ℝ) ^ Kh ≤ S :=
    mul_le_mul ((le_max_left _ _).trans (le_max_left _ _))
      (pow_le_pow_right₀ hL1 ((le_max_left _ _).trans (le_max_left _ _))) (by positivity) hcS0.le
  have hXS : cX * L ≤ S := by
    have hcX0 : 0 ≤ cX := by positivity
    have : (L : ℝ) ≤ (L : ℝ) ^ KS := by
      calc (L : ℝ) = (L : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (L : ℝ) ^ KS := pow_le_pow_right₀ hL1 (le_max_right _ _)
    exact mul_le_mul (le_max_right _ _) this hL0.le hcS0.le
  -- the instance and Proposition 6.1
  set A := sysOf P Sst ℓ σ q ρ with hAdef
  have hW1S : ∀ j v, ρ.p j v ≠ 0 → AccLe G d Sst
      (Geom.nbW G (Geom.nomPath P (σ j).1 (σ j).2 (q j) (ℓ j) v)) S :=
    fun j v hv => (hW1 j v hv).mono (fun _ => le_rfl) hPh
  have hA : A.Good S := sysOf_good P Sst hq hS0 hlive hW1S
  have h61At := hinst V G P hP Sst L hLP m hm ℓ σ q ρ hq hℓ hlive hdens hW1S
    (hW2.mono (fun _ => le_rfl) hPh)
  set β := betaStar (L : ℝ) γ Cβ with hβdef
  set α := alphaStar (L : ℝ) γ C₁ Cβ Cα with hαdef
  have hβ0 : 0 < β := betaStar_pos hL1 hγ Cβ
  have hα0 : 0 < α := alphaStar_pos hL1 hγ C₁ Cβ Cα
  have hαβ := alphaStar_spec hL1 hγ C₁ Cβ Cα
  have hind := Sys.ind_of_prop61 hA h61At hL0 hβ0 (min_le_left _ _) hα0 (min_le_left _ _) hαβ
  have hβγ : β ≤ γ := min_le_right _ _
  -- the coordinates
  set W : ∀ j, Word d (ℓ j) → Finset V := fun j v => wErase P (some (σ j)) v with hW
  set z : Fin d → Asg (Supp ρ) → ℝ := fun i a => siteAng G Sst site (D ∪ U (WS ρ W) a) i with hz
  have hzr : ∀ i a, 0 ≤ z i a ∧ z i a ≤ A0 d := by
    intro i a
    simp only [hz, siteAng]
    rcases site i with _ | ⟨c, X⟩
    · exact ⟨le_rfl, A0_nonneg d⟩
    · exact hcAngle_mem hd _ _
  have hpert : ∀ i u, nrm2 (rhoS ρ) L (fun a => liftP α (fun a => (z i a : ℂ)) u a
      - mulF (fun a => (z i a : ℂ)) u a) ≤ γ ^ 2 * nrm2 (rhoS ρ) L u := by
    intro i u
    have hγβ : β ^ 2 * nrm2 (rhoS ρ) L u ≤ γ ^ 2 * nrm2 (rhoS ρ) L u :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hβ0.le hβγ 2) (nrm2_nonneg (rhoS_pos ρ) _ u)
    -- constant-zero coordinates
    have hzero : (∀ a, z i a = 0) → nrm2 (rhoS ρ) L (fun a => liftP α (fun a => (z i a : ℂ)) u a
        - mulF (fun a => (z i a : ℂ)) u a) ≤ γ ^ 2 * nrm2 (rhoS ρ) L u := by
      intro h0
      have e : (fun a => ((z i a : ℝ) : ℂ)) = fun _ => (0 : ℂ) := funext fun a => by rw [h0 a]; simp
      rw [e, liftP_const hα0]
      have : (fun a => ((0 : ℂ) • u) a - mulF (fun _ => (0 : ℂ)) u a) = fun _ => (0 : ℂ) := by
        funext a; simp [mulF]
      rw [this]
      have : nrm2 (rhoS ρ) L (fun _ => (0 : ℂ)) = 0 := by simp [nrm2]
      rw [this]; exact mul_nonneg (sq_nonneg _) (nrm2_nonneg (rhoS_pos ρ) _ u)
    rcases hsi : site i with _ | ⟨c, X⟩
    · exact hzero fun a => by simp only [hz, siteAng, hsi]
    · by_cases hc : c ∈ Sst
      · obtain ⟨hXd, y, hyX, hadj⟩ := hsite i c X hsi
        set st : HState V d := ⟨Sst.erase y, c, P.backPort c y⟩
        have hadm : A.Adm st (D ∪ X) :=
          ⟨⟨y, dirStart_site P hc hadj, mem_union_right _ hyX⟩, fun j => mem_union_left _ (hD j)⟩
        have hcst : A.Cst (D ∪ X) (2000 * S) := by
          have h1 := accLe_indS_union Sst hDc (accLe_small hd P Sst X hXd)
          refine h1.mono (fun _ => le_rfl) ?_
          have h2 := mul_le_mul_of_nonneg_left (sqrt_bub_le (n := Fintype.card V) hL1 hLn
            (bubbleConst d) (Geom.bubbleConst_pos d).le) (Nat.cast_nonneg d)
          have h3 : (d : ℝ) * (√(2 * bubbleConst d) * L) = cX * L := by rw [hcX]; ring
          linarith
        have hYz : A.Y st (A.root st) (D ∪ X) = fun a => ((z i a : ℝ) : ℂ) := by
          funext a
          simp only [Sys.Y, priorFn, hz, siteAng, hsi, hAdef, sysOf, angAt]
          rw [show P.runF st 0 Fin.elim0 = some st from rfl]
          simp only [st]
          rw [site_sets hyX]
        have h := Sys.root_perturb hA hα0 (pow_nonneg hL0.le C₁) hαβ hind hadm hcst .plus u
        rw [hYz] at h
        exact h.trans hγβ
      · exact hzero fun a => by
          simp only [hz, siteAng, hsi]
          unfold hcAngle
          rw [if_neg]
          intro hmem; exact hc (mem_sdiff.mp hmem).1
  -- S6.14
  have hX := hmix (rhoS ρ) (rhoS_pos ρ) α hα0 L z hzr hpert f hf hf1
  -- I-41's double sum
  have hE := sum_E_mixed ρ W (fun E => f (ofRealVec (siteAng G Sst site (D ∪ E)))) L
  have hfin := final_bound hL1' hα0 k₁ (inv_alphaStar_le hL1 hγ C₁ Cβ Cα) hX
  calc ∑ Q ∈ powersetCard L (univ : Finset (Fin m)),
        ρ.E (fun ω => Complex.normSq (∑ I ∈ Q.powerset, (-1 : ℂ) ^ (Q \ I).card *
          f (ofRealVec (siteAng G Sst site (D ∪ I.biUnion fun j => wErase P (some (σ j)) (ω j))))))
      = ∑ a ∈ univ.filter (fun a : Asg (Supp ρ) => sz a = L),
          wt (rhoS ρ) a * ‖mdiff (fun a => f (fun l => (z l a : ℂ))) emp a‖ ^ 2 := hE
    _ ≤ (max 1 (K ^ 2) * c₁ ^ 2 * (L : ℝ) ^ (2 * k₁ + 1)) ^ L := hfin
    _ ≤ (C₄ * (L : ℝ) ^ (2 * k₁ + 1)) ^ L := by
        refine pow_le_pow_left₀ (by positivity) ?_ _
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

end CriticalCounting.Walks.Prop31.Lift
