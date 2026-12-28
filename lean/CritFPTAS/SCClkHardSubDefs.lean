import CritFPTAS.SCClkHardLib

/-!
# CLOCKS-HARD (obligation `scclkhard`): round-1 sub-node statements and glue (sorry-free)

Design report: `formalization/reports/SCCLKHARD-design.md` §11 (round 1, statement round after the
adversarial review). No frozen statement or definition of round 0 changes. This module adds:

1. **Split of `c37_expand`** (`C37ExpandStmt`, the discrete one-step expansion) into its three
   announcement cases (CLOCK-DISCRETE note on (C37): "a one-step expansion of `exp(γ_kS_k + c₀ℓ_k)`
   with the same three cases"): `stepTerm` (the summand of `stepPhi`, `stepPhi = Σ_{N⊆B} stepTerm N`
   by `rfl`), the generator pieces `genAnn` (announcement terms) and `genQuiet` (no-announcement and
   drift terms) with `genC37 = genAnn + genQuiet` (`genC37_eq`), the sub-node propositions
   `C37QuietStmt` (`N = ∅`), `C37AnnStmt` (`|N| = 1`), `C37MultiStmt` (`|N| ≥ 2`), and the proved
   glue `c37_expand_of_cases : C37QuietStmt d → C37AnnStmt d → C37MultiStmt d → C37ExpandStmt d`.
2. **Split of `c38_hs`** (`C38HSStmt`) into the diagonal blocks (`C38HSDiagStmt`, clocks.md: "The
   diagonal blocks of `J−J̄` have norm at most `C‖d_i‖`") and the off-diagonal part
   (`C38HSOffStmt`, clocks.md: "the square sum over other blocks is controlled by the source row
   bound in §5 … sum to `CZ`"; `J̄` vanishes there by definition), with the proved glue
   `c38_hs_of_parts`.
3. **Export `nonsep_count`** (review P3; clocks.md §10: "The number excluded is `O(Z)` by (C4) for
   horizon three"): the proposition `NonSepStmt`, proved in `SCClkHardN_nonsep_count.lean` from the
   frozen CLOCKS-ROWS statement `SCClkRows.RootCostStmt d`.

The sub-node theorems (with `sorry`) are frozen in `SCClkHardSubNodes.lean`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCClkHard

open Finset SCScores

/-! ## §1. The pieces of the one-step factor and of the generator -/

section pieces

variable {V : Type*} [DecidableEq V] {ι : Type*}

/-- The summand of `stepPhi` at the newly announced set `N`:
`ν(N|A,k)^{1+c₀} π(N|A,k)^{−c₀} e^{γ_{k+1}S(A∪N,k+1) − γ_kS(A,k)}` (`0` if `ν(N|A,k) = 0`). -/
def stepTerm (M : SCClock.ClockData V) (J : Finset ι) (Bs : ι → Finset V) (c₀ L : ℝ)
    (A : Finset V) (k : ℕ) (N : Finset V) : ℝ :=
  if M.transProb A k N = 0 then 0 else
    M.transProb A k N ^ (1 + c₀) * M.blockKernel J Bs A k N ^ (-c₀) *
      Real.exp (gam M.ε L (k + 1) * sDev M J Bs (A ∪ N) (k + 1) - gam M.ε L k * sDev M J Bs A k)

/-- `stepPhi` is the sum of `stepTerm` over `N ⊆ B` (definitional). -/
theorem stepPhi_eq_sum (M : SCClock.ClockData V) (J : Finset ι) (Bs : ι → Finset V) (c₀ L : ℝ)
    (A : Finset V) (k : ℕ) :
    stepPhi M J Bs c₀ L A k = ∑ N ∈ M.B.powerset, stepTerm M J Bs c₀ L A k N := rfl

/-- The announcement part of `genC37`: `Σ_{y ∈ B, p_y > 0} p_y (p_y/p̄_y)^{c₀} e^{γ ΔS_y}`. -/
def genAnn (M : SCClock.ClockData V) (J : Finset ι) (Bs : ι → Finset V) (c₀ γ : ℝ)
    (A : Finset V) (k : ℕ) : ℝ :=
  ∑ y ∈ M.B, if 0 < rateJ M A k y then
      rateJ M A k y * (rateJ M A k y / rateB M J Bs A k y) ^ c₀ *
        Real.exp (γ * (sDev M J Bs (insert y A) k - sDev M J Bs A k))
    else 0

/-- The no-announcement part of `genC37`: `−Σ_y p_y − c₀Σ_y(p_y − p̄_y) + γ·(drift of S) − Lγ S`. -/
def genQuiet (M : SCClock.ClockData V) (J : Finset ι) (Bs : ι → Finset V) (c₀ L γ : ℝ)
    (A : Finset V) (k : ℕ) : ℝ :=
  ∑ y ∈ M.B, (-rateJ M A k y - c₀ * (rateJ M A k y - rateB M J Bs A k y)) +
    γ * driftS M J Bs A k - L * γ * sDev M J Bs A k

/-- `genC37 = genAnn + genQuiet` (proved). -/
theorem genC37_eq (M : SCClock.ClockData V) (J : Finset ι) (Bs : ι → Finset V) (c₀ L γ : ℝ)
    (A : Finset V) (k : ℕ) :
    genC37 M J Bs c₀ L γ A k = genAnn M J Bs c₀ γ A k + genQuiet M J Bs c₀ L γ A k := by
  unfold genC37 genAnn genQuiet
  have h : ∀ y ∈ M.B, ((if 0 < rateJ M A k y then
        rateJ M A k y * (rateJ M A k y / rateB M J Bs A k y) ^ c₀ *
          Real.exp (γ * (sDev M J Bs (insert y A) k - sDev M J Bs A k))
      else 0) - rateJ M A k y - c₀ * (rateJ M A k y - rateB M J Bs A k y)) =
      (if 0 < rateJ M A k y then
        rateJ M A k y * (rateJ M A k y / rateB M J Bs A k y) ^ c₀ *
          Real.exp (γ * (sDev M J Bs (insert y A) k - sDev M J Bs A k))
      else 0) + (-rateJ M A k y - c₀ * (rateJ M A k y - rateB M J Bs A k y)) :=
    fun y _ => by ring
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib]
  ring

end pieces

/-- Splitting a sum over subsets by cardinality: `N = ∅`, singletons, `|N| ≥ 2` (proved). -/
theorem sum_powerset_split {α : Type*} [DecidableEq α] (B : Finset α) (f : Finset α → ℝ) :
    ∑ N ∈ B.powerset, f N =
      f ∅ + ∑ y ∈ B, f {y} + ∑ N ∈ B.powerset.filter (fun N => 2 ≤ N.card), f N := by
  rw [← Finset.sum_filter_add_sum_filter_not B.powerset (fun N => 2 ≤ N.card)]
  have h1 : B.powerset.filter (fun N => ¬ 2 ≤ N.card) =
      B.powerset.filter (fun N => N.card = 0) ∪ B.powerset.filter (fun N => N.card = 1) := by
    ext N
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hN, h⟩
      have : N.card = 0 ∨ N.card = 1 := by omega
      rcases this with h0 | h1
      · exact Or.inl ⟨hN, h0⟩
      · exact Or.inr ⟨hN, h1⟩
    · rintro (⟨hN, h⟩ | ⟨hN, h⟩) <;> exact ⟨hN, by omega⟩
  have hdisj : Disjoint (B.powerset.filter (fun N => N.card = 0))
      (B.powerset.filter (fun N => N.card = 1)) :=
    Finset.disjoint_filter.2 fun _ _ h0 h1 => by omega
  rw [h1, Finset.sum_union hdisj, ← Finset.powersetCard_eq_filter, ← Finset.powersetCard_eq_filter,
    Finset.powersetCard_zero, Finset.powersetCard_one, Finset.sum_singleton, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  ring

/-! ## §2. Sub-node propositions -/

/-- Sub-node `c37_quiet` (case `N = ∅` of `c37_expand`): the no-announcement term is
`1 + ε·genQuiet + O_n(ε²)`, uniformly up to grid time one. Sources: CLOCK-DISCRETE DISC1 for `m`
and `m̄` (`ClockData.postE_disc_expansion_osc`, the drift `ṁ = −Σ_y p_yJ_y` by `postE_pin`), the
no-announcement weights of `ν` and of each block (`ClockData.transProb_empty_bounds`); clocks.md
§10.1: "The log likelihood `ℓ_s` … has … derivative `−Σ_y(p_y−p̄_y)` between jumps". -/
def C37QuietStmt (d : ℕ) : Prop :=
  ∀ c₀ L : ℝ, 0 < c₀ → 0 ≤ L →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (l : List V) (u : V → ℝ),
      IsHardLabel P l u → ∃ Cn : ℝ, 0 ≤ Cn ∧
        ∀ ε : ℝ, 0 < ε → 2 * ((SCClkRows.extV P l).card : ℝ) * ε ≤ 1 →
          ∀ k : ℕ, Real.exp (-1) ≤ (1 - ε) ^ k → ∀ A : Finset V, IsReach P l A →
            stepTerm (hardExp P l u ε) (sepRoots P l) (SCClkRows.nbH P l) c₀ L A k ∅ ≤
              1 + ε * genQuiet (hardExp P l u ε) (sepRoots P l) (SCClkRows.nbH P l) c₀ L
                  (gam ε L k) A k + Cn * ε ^ 2

/-- Sub-node `c37_ann` (case `|N| = 1` of `c37_expand`): the single-announcement terms are
`ε·genAnn + O_n(ε²)`. Sources: `ClockData.transProb_single_bounds` (for `ν` and the block of `y`),
`ClockData.transProb_empty_bounds` (the other blocks), `ClockData.postE_succ_sub_le_osc` (the step
`k → k+1` of `S` at `A ∪ {y}`); clocks.md §10.1: "The log likelihood … has jumps `log(p_y/p̄_y)`".
-/
def C37AnnStmt (d : ℕ) : Prop :=
  ∀ c₀ L : ℝ, 0 < c₀ → 0 ≤ L →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (l : List V) (u : V → ℝ),
      IsHardLabel P l u → ∃ Cn : ℝ, 0 ≤ Cn ∧
        ∀ ε : ℝ, 0 < ε → 2 * ((SCClkRows.extV P l).card : ℝ) * ε ≤ 1 →
          ∀ k : ℕ, Real.exp (-1) ≤ (1 - ε) ^ k → ∀ A : Finset V, IsReach P l A →
            ∑ y ∈ hardB P l,
                stepTerm (hardExp P l u ε) (sepRoots P l) (SCClkRows.nbH P l) c₀ L A k {y} ≤
              ε * genAnn (hardExp P l u ε) (sepRoots P l) (SCClkRows.nbH P l) c₀ (gam ε L k) A k +
                Cn * ε ^ 2

/-- Sub-node `c37_multi` (case `|N| ≥ 2` of `c37_expand`): the multiple-announcement terms are
`O_n(ε²)`. Sources: CLOCK-DISCRETE `ClockData.announce_two_le` ("TWO"), a bound on `ν(N)/π(N)` on
the support of `ν` (activity comparability; `ν ≪ π` as in `ClockData.blockLaw_ne_zero`). -/
def C37MultiStmt (d : ℕ) : Prop :=
  ∀ c₀ L : ℝ, 0 < c₀ → 0 ≤ L →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (l : List V) (u : V → ℝ),
      IsHardLabel P l u → ∃ Cn : ℝ, 0 ≤ Cn ∧
        ∀ ε : ℝ, 0 < ε → 2 * ((SCClkRows.extV P l).card : ℝ) * ε ≤ 1 →
          ∀ k : ℕ, Real.exp (-1) ≤ (1 - ε) ^ k → ∀ A : Finset V, IsReach P l A →
            ∑ N ∈ (hardB P l).powerset.filter (fun N => 2 ≤ N.card),
                stepTerm (hardExp P l u ε) (sepRoots P l) (SCClkRows.nbH P l) c₀ L A k N ≤
              Cn * ε ^ 2

/-- Sub-node `c38_hs_diag` ((C38) second part, diagonal blocks): clocks.md "The diagonal blocks of
`J−J̄` have norm at most `C‖d_i‖`. Each same-block update conditions the pattern distribution on an
occupied spin, a Lipschitz operation at the displayed lower bound on rates." -/
def C38HSDiagStmt (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (l : List V) (u : V → ℝ),
      IsHardLabel P l u → ∀ ε : ℝ, 0 ≤ ε → ε < 1 → ∀ k : ℕ, Real.exp (-1) ≤ (1 - ε) ^ k →
        ∀ A : Finset V, IsReach P l A →
          ∑ i ∈ sepRoots P l, ∑ ρ ∈ (SCClkRows.nbH P l i).powerset, ∑ y ∈ SCClkRows.nbH P l i,
              (jumpJ (hardExp P l u ε) (SCClkRows.nbH P l) A k i ρ y -
                jumpB (hardExp P l u ε) (sepRoots P l) (SCClkRows.nbH P l) A k i ρ y) ^ 2 ≤
            C * sDev (hardExp P l u ε) (sepRoots P l) (SCClkRows.nbH P l) A k

/-- Sub-node `c38_hs_off` ((C38) second part, other blocks; `J̄ = 0` there): clocks.md "For the
off-diagonal part, consider a vacancy event on `U⊆B_i` in the actual posterior … Thus the square sum
over other blocks is controlled by the source row bound in §5, with these additional pins in `B_i`.
Such bounds allow a different choice of model for every source and sum to `CZ`", with `ZZ` any
covrows bound at the prefix (`RowsLe`). -/
def C38HSOffStmt (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (l : List V) (u : V → ℝ),
      IsHardLabel P l u → ∀ ZZ : ℝ, RowsLe P l ZZ →
        ∀ ε : ℝ, 0 ≤ ε → ε < 1 → ∀ k : ℕ, Real.exp (-1) ≤ (1 - ε) ^ k →
          ∀ A : Finset V, IsReach P l A →
            ∑ i ∈ sepRoots P l, ∑ ρ ∈ (SCClkRows.nbH P l i).powerset,
                ∑ y ∈ hardB P l \ SCClkRows.nbH P l i,
                  jumpJ (hardExp P l u ε) (SCClkRows.nbH P l) A k i ρ y ^ 2 ≤ C * ZZ

/-- **Export `nonsep_count`** (review P3; clocks.md §10: "Let `X_g⊂X` be the centers at `H`-distance
greater than three from every other center. The number excluded is `O(Z)` by (C4) for horizon
three"): constants first; in every problem one charge `Z` bounds `|X ∖ X_g|` at every bare-live
prefix. -/
def NonSepStmt (d : ℕ) : Prop :=
  ∃ c C₁ C : ℝ, 0 < c ∧ 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (n : ℕ), P.S.card ≤ n →
      ∀ N : ℕ, ∃ Z : Word d N → ℝ, SCForest.IsCharge d N n c C₁ Z ∧
        ∀ (w : Word d N) (t : ℕ) (ht : t ≤ N), P.bareLiveP t (SCGreen.wpre w t ht) →
          ((SCForest.exX P (SCClkRows.preP P w t ht) \
              sepRoots P (SCClkRows.preP P w t ht)).card : ℝ) ≤ C * Z w

/-! ## §3. Glue (proved) -/

/-- **`c37_expand` from its three cases** (`N = ∅`, `|N| = 1`, `|N| ≥ 2`). -/
theorem c37_expand_of_cases {d : ℕ} (h0 : C37QuietStmt d) (h1 : C37AnnStmt d)
    (h2 : C37MultiStmt d) : C37ExpandStmt d := by
  intro c₀ L hc₀ hL V _ _ P l u hu
  obtain ⟨C0, hC0, H0⟩ := h0 c₀ L hc₀ hL V P l u hu
  obtain ⟨C1, hC1, H1⟩ := h1 c₀ L hc₀ hL V P l u hu
  obtain ⟨C2, hC2, H2⟩ := h2 c₀ L hc₀ hL V P l u hu
  refine ⟨C0 + C1 + C2, by positivity, fun ε hε hεn k hk A hA => ?_⟩
  have e0 := H0 ε hε hεn k hk A hA
  have e1 := H1 ε hε hεn k hk A hA
  have e2 := H2 ε hε hεn k hk A hA
  rw [stepPhi_eq_sum, sum_powerset_split, genC37_eq]
  simp only [_root_.CritFPTAS.SCClkHard.L.hardExp_B] at e0 e1 e2 ⊢
  nlinarith

/-- **`c38_hs` from its diagonal and off-diagonal parts** (`J̄_{(i,ρ),y} = 0` for `y ∉ B_i`). -/
theorem c38_hs_of_parts {d : ℕ} (hd : 2 ≤ d) (hdiag : C38HSDiagStmt d) (hoff : C38HSOffStmt d) :
    C38HSStmt d := by
  obtain ⟨Cd, hCd, Hd⟩ := hdiag
  obtain ⟨Co, hCo, Ho⟩ := hoff
  refine ⟨Cd + Co, by positivity, fun V _ _ P l u hu ZZ hZZ ε hε0 hε1 k hk A hA => ?_⟩
  have e1 := Hd V P l u hu ε hε0 hε1 k hk A hA
  have e2 := Ho V P l u hu ZZ hZZ ε hε0 hε1 k hk A hA
  have hZ0 : 0 ≤ ZZ := L.rowsLe_nonneg hd hZZ
  have hS0 : 0 ≤ sDev (hardExp P l u ε) (sepRoots P l) (SCClkRows.nbH P l) A k :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsplit : ∀ i ∈ sepRoots P l, ∀ ρ : Finset V,
      ∑ y ∈ hardB P l, (jumpJ (hardExp P l u ε) (SCClkRows.nbH P l) A k i ρ y -
          jumpB (hardExp P l u ε) (sepRoots P l) (SCClkRows.nbH P l) A k i ρ y) ^ 2 =
        ∑ y ∈ SCClkRows.nbH P l i, (jumpJ (hardExp P l u ε) (SCClkRows.nbH P l) A k i ρ y -
          jumpB (hardExp P l u ε) (sepRoots P l) (SCClkRows.nbH P l) A k i ρ y) ^ 2 +
        ∑ y ∈ hardB P l \ SCClkRows.nbH P l i,
          jumpJ (hardExp P l u ε) (SCClkRows.nbH P l) A k i ρ y ^ 2 := by
    intro i hi ρ
    rw [← Finset.sum_sdiff (L.nbH_subset_hardB hi), add_comm]
    congr 1
    refine Finset.sum_congr rfl fun y hy => ?_
    have hyi : y ∉ SCClkRows.nbH P l i := (Finset.mem_sdiff.1 hy).2
    simp [jumpB, hyi]
  calc ∑ i ∈ sepRoots P l, ∑ ρ ∈ (SCClkRows.nbH P l i).powerset, ∑ y ∈ hardB P l,
          (jumpJ (hardExp P l u ε) (SCClkRows.nbH P l) A k i ρ y -
            jumpB (hardExp P l u ε) (sepRoots P l) (SCClkRows.nbH P l) A k i ρ y) ^ 2
        = ∑ i ∈ sepRoots P l, ∑ ρ ∈ (SCClkRows.nbH P l i).powerset,
            (∑ y ∈ SCClkRows.nbH P l i, (jumpJ (hardExp P l u ε) (SCClkRows.nbH P l) A k i ρ y -
              jumpB (hardExp P l u ε) (sepRoots P l) (SCClkRows.nbH P l) A k i ρ y) ^ 2 +
            ∑ y ∈ hardB P l \ SCClkRows.nbH P l i,
              jumpJ (hardExp P l u ε) (SCClkRows.nbH P l) A k i ρ y ^ 2) :=
          Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun ρ _ => hsplit i hi ρ
      _ = (∑ i ∈ sepRoots P l, ∑ ρ ∈ (SCClkRows.nbH P l i).powerset, ∑ y ∈ SCClkRows.nbH P l i,
              (jumpJ (hardExp P l u ε) (SCClkRows.nbH P l) A k i ρ y -
                jumpB (hardExp P l u ε) (sepRoots P l) (SCClkRows.nbH P l) A k i ρ y) ^ 2) +
          ∑ i ∈ sepRoots P l, ∑ ρ ∈ (SCClkRows.nbH P l i).powerset,
            ∑ y ∈ hardB P l \ SCClkRows.nbH P l i,
              jumpJ (hardExp P l u ε) (SCClkRows.nbH P l) A k i ρ y ^ 2 := by
          simp only [Finset.sum_add_distrib]
      _ ≤ Cd * sDev (hardExp P l u ε) (sepRoots P l) (SCClkRows.nbH P l) A k + Co * ZZ :=
          add_le_add e1 e2
      _ ≤ (Cd + Co) * (ZZ + sDev (hardExp P l u ε) (sepRoots P l) (SCClkRows.nbH P l) A k) := by
          nlinarith [mul_nonneg hCd hZ0, mul_nonneg hCo hS0]

end SCClkHard
end CritFPTAS
