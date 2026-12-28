import CritFPTAS.SCCutsPivotDefs
import CritFPTAS.SCProbDefs
import CritFPTAS.snprobFinal

/-!
# CUTS-PIVOT node `hc_markov_sep` (proved)

Proves `HcMarkovSepStmt` (`proof/cuts.md:280`): hard-core spatial Markov property across a vertex
separator `B₀ ⊆ S` with `Disjoint I S`, `x ∈ I`, and `N_G(I) ⊆ I ∪ B₀`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CritFPTAS.SCCutsPivot.N

open CritFPTAS.SCCutsPivot

private def restrictIn {V : Type*} [DecidableEq V] (I : Finset V) (τ : V → Bool) : ↥I → Bool :=
  fun v => τ v.1

private def restrictOut {V : Type*} [Fintype V] [DecidableEq V] (I : Finset V) (τ : V → Bool) :
    ↥(Iᶜ : Finset V) → Bool :=
  fun v => τ v.1

private def glueCfg {V : Type*} [Fintype V] [DecidableEq V] (I : Finset V)
    (a : ↥I → Bool) (b : ↥(Iᶜ : Finset V) → Bool) : V → Bool :=
  fun v => if h : v ∈ I then a ⟨v, h⟩ else b ⟨v, Finset.mem_compl.2 h⟩

private def cfgEquiv {V : Type*} [Fintype V] [DecidableEq V] (I : Finset V) :
    (V → Bool) ≃ (↥I → Bool) × (↥(Iᶜ : Finset V) → Bool) where
  toFun τ := (restrictIn I τ, restrictOut I τ)
  invFun p := glueCfg I p.1 p.2
  left_inv τ := by
    funext v
    dsimp only [glueCfg, restrictIn, restrictOut]
    split_ifs <;> rfl
  right_inv p := by
    ext v
    · simp [glueCfg, restrictIn]
    · simp [glueCfg, restrictOut, Finset.mem_compl.1 v.2]

private lemma occSet_glue {V : Type*} [Fintype V] [DecidableEq V] (I : Finset V)
    (a : ↥I → Bool) (b : ↥(Iᶜ : Finset V) → Bool) :
    SCProb.occSet (glueCfg I a b) =
      (I.filter (fun v => if h : v ∈ I then a ⟨v, h⟩ = true else False)) ∪
        (Iᶜ.filter (fun v => if h : v ∈ Iᶜ then b ⟨v, h⟩ = true else False)) := by
  ext v
  unfold SCProb.occSet glueCfg
  by_cases hv : v ∈ I <;> simp [hv]

/-- **[HC-MARKOV-SEP]** (`proof/cuts.md:280`): hard-core spatial Markov property across a vertex
separator `B₀ ⊆ S` with `Disjoint I S`, `x ∈ I`, and `N_G(I) ⊆ I ∪ B₀`. -/
theorem hc_markov_sep_proof : HcMarkovSepStmt := by
  intro V _ _ G _ lam hlam I B₀ S x hB₀S hdisj hxI hsep σ hσ
  have hZpos : 0 < ∑ τ : V → Bool, SCProb.hcWeight G lam τ := by
    have h0 : 0 ≤ ∑ τ : V → Bool, SCProb.hcWeight G lam τ :=
      Finset.sum_nonneg fun τ _ => by
        unfold SCProb.hcWeight; split_ifs
        · exact Finset.prod_nonneg fun v _ => hlam v
        · exact le_rfl
    have hσw : 0 < SCProb.hcWeight G lam σ := by
      unfold SCProb.hcMu at hσ
      by_contra hle
      push Not at hle
      have hnon : 0 ≤ SCProb.hcWeight G lam σ := by
        unfold SCProb.hcWeight; split_ifs
        · exact Finset.prod_nonneg fun v _ => hlam v
        · exact le_rfl
      have h0' : SCProb.hcWeight G lam σ = 0 := le_antisymm hle hnon
      rw [h0', zero_div] at hσ
      exact lt_irrefl 0 hσ
    exact lt_of_lt_of_le hσw (Finset.single_le_sum (f := SCProb.hcWeight G lam)
      (fun τ _ => by
        unfold SCProb.hcWeight; split_ifs
        · exact Finset.prod_nonneg fun v _ => hlam v
        · exact le_rfl) (Finset.mem_univ σ))
  -- Unfold `condE` and cancel the common denominator `∑ τ, hcWeight G lam τ`
  have hcond_eq : ∀ (E : Finset V),
      SCCutsPre.condE (SCProb.hcMu G lam) E (SCCutsPre.occB x) σ =
        (∑ τ : V → Bool, if (∀ z ∈ E, τ z = σ z) then SCProb.hcWeight G lam τ * SCCutsPre.occB x τ else 0) /
          (∑ τ : V → Bool, if (∀ z ∈ E, τ z = σ z) then SCProb.hcWeight G lam τ else 0) := by
    intro E
    unfold SCCutsPre.condE SCProb.hcMu
    set Z := ∑ τ : V → Bool, SCProb.hcWeight G lam τ
    have hnum : (∑ τ : V → Bool, if (∀ z ∈ E, τ z = σ z) then
          SCProb.hcWeight G lam τ / Z * SCCutsPre.occB x τ else 0) =
        (∑ τ : V → Bool, if (∀ z ∈ E, τ z = σ z) then
          SCProb.hcWeight G lam τ * SCCutsPre.occB x τ else 0) / Z := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun τ _ => ?_
      split_ifs <;> ring
    have hden : (∑ τ : V → Bool, if (∀ z ∈ E, τ z = σ z) then
          SCProb.hcWeight G lam τ / Z else 0) =
        (∑ τ : V → Bool, if (∀ z ∈ E, τ z = σ z) then
          SCProb.hcWeight G lam τ else 0) / Z := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun τ _ => ?_
      split_ifs <;> ring
    rw [hnum, hden, div_div_div_cancel_right₀ hZpos.ne']
  -- Define `W_in` (depending on `a : ↥I → Bool` and `σ|_{B₀}`) and `W_out` (depending on `b : ↥Iᶜ → Bool`)
  let Ain : (↥I → Bool) → Finset V :=
    fun a => I.filter (fun v => if h : v ∈ I then a ⟨v, h⟩ = true else False)
  let Bout : (↥(Iᶜ : Finset V) → Bool) → Finset V :=
    fun b => Iᶜ.filter (fun v => if h : v ∈ Iᶜ then b ⟨v, h⟩ = true else False)
  let Win : (↥I → Bool) → ℝ := fun a =>
    if IsIndep G (Ain a) ∧ ∀ u ∈ Ain a, ∀ v ∈ B₀, σ v = true → ¬ G.Adj u v then
      ∏ v ∈ Ain a, lam v
    else 0
  let Wout : (↥(Iᶜ : Finset V) → Bool) → ℝ := fun b =>
    if IsIndep G (Bout b) then ∏ v ∈ Bout b, lam v else 0
  have hWin_nn : ∀ a, 0 ≤ Win a := fun a => by
    dsimp only [Win]; split_ifs
    · exact Finset.prod_nonneg fun v _ => hlam v
    · exact le_rfl
  have hWout_nn : ∀ b, 0 ≤ Wout b := fun b => by
    dsimp only [Wout]; split_ifs
    · exact Finset.prod_nonneg fun v _ => hlam v
    · exact le_rfl
  -- Factorization of `hcWeight G lam (glueCfg I a b)` whenever `b` agrees with `σ` on `B₀`
  have hfac : ∀ (a : ↥I → Bool) (b : ↥(Iᶜ : Finset V) → Bool),
      (∀ z ∈ B₀, glueCfg I a b z = σ z) →
      SCProb.hcWeight G lam (glueCfg I a b) = Win a * Wout b := by
    intro a b hb
    have hdisjAB : Disjoint (Ain a) (Bout b) :=
      Finset.disjoint_left.2 fun v hvA hvB =>
        Finset.mem_compl.1 (Finset.mem_filter.1 hvB).1 (Finset.mem_filter.1 hvA).1
    have hocc : SCProb.occSet (glueCfg I a b) = Ain a ∪ Bout b := occSet_glue I a b
    have hind_iff : IsIndep G (Ain a ∪ Bout b) ↔
        (IsIndep G (Ain a) ∧ ∀ u ∈ Ain a, ∀ v ∈ B₀, σ v = true → ¬ G.Adj u v) ∧
        IsIndep G (Bout b) := by
      constructor
      · intro h
        refine ⟨⟨fun u hu v hv => h u (Finset.mem_union_left _ hu) v (Finset.mem_union_left _ hv),
            fun u hu v hvB hσv => ?_⟩,
          fun u hu v hv => h u (Finset.mem_union_right _ hu) v (Finset.mem_union_right _ hv)⟩
        have hvnotI : v ∉ I := Finset.disjoint_right.1 hdisj (hB₀S hvB)
        have hvBout : v ∈ Bout b := by
          refine Finset.mem_filter.2 ⟨Finset.mem_compl.2 hvnotI, ?_⟩
          rw [dif_pos (Finset.mem_compl.2 hvnotI)]
          have hzb := hb v hvB
          simp only [glueCfg, dif_neg hvnotI] at hzb
          exact hzb.trans hσv
        exact h u (Finset.mem_union_left _ hu) v (Finset.mem_union_right _ hvBout)
      · rintro ⟨⟨hA, hAB⟩, hB⟩ u hu v hv
        rcases Finset.mem_union.1 hu with huA | huB <;> rcases Finset.mem_union.1 hv with hvA | hvB
        · exact hA u huA v hvA
        · intro hadj
          have huI : u ∈ I := (Finset.mem_filter.1 huA).1
          have hvnotI : v ∉ I := Finset.mem_compl.1 (Finset.mem_filter.1 hvB).1
          have hvB0 : v ∈ B₀ := (Finset.mem_union.1 (hsep u huI v hadj)).resolve_left hvnotI
          have hbv : b ⟨v, Finset.mem_compl.2 hvnotI⟩ = true := by
            have := (Finset.mem_filter.1 hvB).2
            rwa [dif_pos (Finset.mem_compl.2 hvnotI)] at this
          have hσv : σ v = true := by
            have hzb := hb v hvB0
            simp only [glueCfg, dif_neg hvnotI] at hzb
            exact hzb.symm.trans hbv
          exact hAB u huA v hvB0 hσv hadj
        · intro hadj
          have hvI : v ∈ I := (Finset.mem_filter.1 hvA).1
          have hunotI : u ∉ I := Finset.mem_compl.1 (Finset.mem_filter.1 huB).1
          have huB0 : u ∈ B₀ := (Finset.mem_union.1 (hsep v hvI u hadj.symm)).resolve_left hunotI
          have hbu : b ⟨u, Finset.mem_compl.2 hunotI⟩ = true := by
            have := (Finset.mem_filter.1 huB).2
            rwa [dif_pos (Finset.mem_compl.2 hunotI)] at this
          have hσu : σ u = true := by
            have hzb := hb u huB0
            simp only [glueCfg, dif_neg hunotI] at hzb
            exact hzb.symm.trans hbu
          exact hAB v hvA u huB0 hσu hadj.symm
        · exact hB u huB v hvB
    unfold SCProb.hcWeight
    rw [hocc]
    dsimp only [Win, Wout]
    by_cases h1 : IsIndep G (Ain a) ∧ ∀ u ∈ Ain a, ∀ v ∈ B₀, σ v = true → ¬ G.Adj u v
    · by_cases h2 : IsIndep G (Bout b)
      · rw [if_pos (hind_iff.2 ⟨h1, h2⟩), if_pos h1, if_pos h2, Finset.prod_union hdisjAB]
      · rw [if_neg (fun h => h2 (hind_iff.1 h).2), if_pos h1, if_neg h2, mul_zero]
    · rw [if_neg (fun h => h1 (hind_iff.1 h).1), if_neg h1, zero_mul]
  -- Evaluate the factored ratio for any `E` with `B₀ ⊆ E` and `Disjoint I E`
  have hratio : ∀ (E : Finset V), B₀ ⊆ E → Disjoint I E →
      SCCutsPre.condE (SCProb.hcMu G lam) E (SCCutsPre.occB x) σ =
        (∑ a : ↥I → Bool, Win a * (if a ⟨x, hxI⟩ then 1 else 0)) / (∑ a : ↥I → Bool, Win a) := by
    intro E hB₀E hdisjE
    rw [hcond_eq E]
    have hagr_iff : ∀ (a : ↥I → Bool) (b : ↥(Iᶜ : Finset V) → Bool),
        (∀ z ∈ E, glueCfg I a b z = σ z) ↔
          (∀ (z : V) (hz : z ∈ E), b ⟨z, Finset.mem_compl.2 (Finset.disjoint_right.1 hdisjE hz)⟩ = σ z) := by
      intro a b
      constructor
      · intro h z hz
        have hnotI : z ∉ I := Finset.disjoint_right.1 hdisjE hz
        have := h z hz
        simpa [glueCfg, dif_neg hnotI] using this
      · intro h z hz
        have hnotI : z ∉ I := Finset.disjoint_right.1 hdisjE hz
        simpa [glueCfg, dif_neg hnotI] using h z hz
    classical
    let Pout : (↥(Iᶜ : Finset V) → Bool) → Prop := fun b =>
      ∀ (z : V) (hz : z ∈ E), b ⟨z, Finset.mem_compl.2 (Finset.disjoint_right.1 hdisjE hz)⟩ = σ z
    have hnum_fac : (∑ τ : V → Bool, if (∀ z ∈ E, τ z = σ z) then
          SCProb.hcWeight G lam τ * SCCutsPre.occB x τ else 0) =
        (∑ a : ↥I → Bool, Win a * (if a ⟨x, hxI⟩ then 1 else 0)) *
          (∑ b : ↥(Iᶜ : Finset V) → Bool, if Pout b then Wout b else 0) := by
      rw [← Equiv.sum_comp (cfgEquiv I).symm, Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      change (if (∀ z ∈ E, glueCfg I a b z = σ z) then
          SCProb.hcWeight G lam (glueCfg I a b) * SCCutsPre.occB x (glueCfg I a b) else 0) = _
      by_cases hp : Pout b
      · rw [if_pos ((hagr_iff a b).2 hp), if_pos hp]
        have hB0 : ∀ z ∈ B₀, glueCfg I a b z = σ z := fun z hz =>
          (hagr_iff a b).2 hp z (hB₀E hz)
        rw [hfac a b hB0]
        unfold SCCutsPre.occB glueCfg
        rw [dif_pos hxI]
        ring
      · rw [if_neg (fun h => hp ((hagr_iff a b).1 h)), if_neg hp, mul_zero]
    have hden_fac : (∑ τ : V → Bool, if (∀ z ∈ E, τ z = σ z) then
          SCProb.hcWeight G lam τ else 0) =
        (∑ a : ↥I → Bool, Win a) *
          (∑ b : ↥(Iᶜ : Finset V) → Bool, if Pout b then Wout b else 0) := by
      rw [← Equiv.sum_comp (cfgEquiv I).symm, Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      change (if (∀ z ∈ E, glueCfg I a b z = σ z) then
          SCProb.hcWeight G lam (glueCfg I a b) else 0) = _
      by_cases hp : Pout b
      · rw [if_pos ((hagr_iff a b).2 hp), if_pos hp]
        have hB0 : ∀ z ∈ B₀, glueCfg I a b z = σ z := fun z hz =>
          (hagr_iff a b).2 hp z (hB₀E hz)
        rw [hfac a b hB0]
      · rw [if_neg (fun h => hp ((hagr_iff a b).1 h)), if_neg hp, mul_zero]
    have hBout_pos : 0 < ∑ b : ↥(Iᶜ : Finset V) → Bool, if Pout b then Wout b else 0 := by
      have hσ_eq : glueCfg I (restrictIn I σ) (restrictOut I σ) = σ := (cfgEquiv I).left_inv σ
      have hσ_w : 0 < SCProb.hcWeight G lam σ := by
        unfold SCProb.hcMu at hσ
        by_contra hle
        push Not at hle
        have hnon : 0 ≤ SCProb.hcWeight G lam σ := by
          unfold SCProb.hcWeight; split_ifs
          · exact Finset.prod_nonneg fun v _ => hlam v
          · exact le_rfl
        have h0' : SCProb.hcWeight G lam σ = 0 := le_antisymm hle hnon
        rw [h0', zero_div] at hσ
        exact lt_irrefl 0 hσ
      have hfacσ : SCProb.hcWeight G lam σ = Win (restrictIn I σ) * Wout (restrictOut I σ) := by
        conv_lhs => rw [← hσ_eq]
        exact hfac (restrictIn I σ) (restrictOut I σ) (fun z _ => by rw [hσ_eq])
      have hWoutσ_pos : 0 < Wout (restrictOut I σ) := by
        by_contra hle
        push Not at hle
        have h0 : Wout (restrictOut I σ) = 0 := le_antisymm hle (hWout_nn _)
        rw [h0, mul_zero] at hfacσ
        linarith
      have hPσ : Pout (restrictOut I σ) := fun z _ => rfl
      have hterm : Wout (restrictOut I σ) =
          (if Pout (restrictOut I σ) then Wout (restrictOut I σ) else 0) := by rw [if_pos hPσ]
      rw [hterm] at hWoutσ_pos
      exact lt_of_lt_of_le hWoutσ_pos (Finset.single_le_sum
        (f := fun b : ↥(Iᶜ : Finset V) → Bool => if Pout b then Wout b else 0)
        (fun b _ => by split_ifs; exact hWout_nn b; exact le_rfl) (Finset.mem_univ _))
    rw [hnum_fac, hden_fac, mul_div_mul_right _ _ hBout_pos.ne']
  rw [hratio S hB₀S hdisj, hratio B₀ subset_rfl (hdisj.mono_right hB₀S)]

end CritFPTAS.SCCutsPivot.N
