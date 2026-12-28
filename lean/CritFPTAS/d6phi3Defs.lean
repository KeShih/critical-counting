import CritFPTAS.SCPhi3Valid
import CritFPTAS.SCPhi3Hid
import CritFPTAS.SCPhi3Vals
import CritFPTAS.SCPhi3Geom
import CritFPTAS.d6phi2Final

/-!
# D6 round 3: proved helpers (`d6phi3Defs`, sorry-free)

Obligation `d6phi3`.  Design log: `reports/SCPHI3-design.md`.  Imports the four v3 definition
modules and the (root, sorry-free) d6phi2 assembly.  Everything here is **proved**.

* `convRows_of_noOut` — rows without arrows satisfy the arrow conventions (adapted from the d6phi2
  statement-review probe `conv_of_noArrows`, `scratch/d6phi2rev/Rev1.lean`);
* `mem_rowsOf` — membership in the rows of a family;
* `optForm2_subset_optForm3` — C2′ only enlarges the formal optional list (D3-3);
* `optFormI_subset` — 𝒪^form ⊆ `optForm3` (D3-4);
* `card_padIv_le`, `card_obsOf_le`, `card_Xobs_le` — `|X| ≤ (g+1)|Π| + Σ_R |enl R|` (W3X §3.1,
  `card_X_le` of the probe, on the D6 objects);
* `sum_spin_redraw` — **the heat-bath redraw preserves μ**: `Σ_σ μ(σ) K_A(σ, τ) = μ(τ)`
  (`projection.md:175`), the elementary step of `redraw_law_given_status` (D3-8).

Reused (exact names): `SC.Phi.N2.gibbsW_pos` (root `d6phi2N_muPhi2_isProb`), `AH.gibbsW`,
`Hid2.spinLaw`, `Hid2.redrawK`, `ConvRows`, `arrowView`, `lookupR`, `outOf`, `optForm2`, `univ2`;
Mathlib `Finset.card_union_le`, `Finset.card_biUnion_le`, `Nat.card_Icc`, `Finset.sum_div`,
`Finset.sum_filter`, `List.mem_flatMap`, `Finset.mem_toList`.
-/

namespace CritFPTAS.SC.Phi

open Finset

variable {d : ℕ}

/-! ## Rows without arrows -/

/-- **Rows without arrows satisfy the arrow conventions** (**proved**; adapted from the d6phi2
statement-review probe `conv_of_noArrows`): every convention is a statement about arrows. -/
theorem convRows_of_noOut {rs : List (RowX d)} (h : ∀ x ∈ rs, x.out = OutK.none) :
    ConvRows rs := by
  have hout : ∀ r, (arrowView rs).out r = .none := by
    rintro (r | r)
    · simp only [arrowView]
      cases hl : lookupR rs r with
      | none => rfl
      | some x =>
        have hx : x ∈ rs := List.mem_of_find?_eq_some hl
        simp [outOf, h x hx]
    · rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r s r' hr; rw [hout] at hr; cases hr
  · intro r s r' hr; rw [hout] at hr; cases hr
  · intro r w r' hr; rw [hout] at hr; cases hr
  · intro r r' hr; rw [hout] at hr; cases hr
  · intro a b hab
    rcases hab with ⟨tg, hab⟩ | hab <;> rw [hout] at hab <;> cases hab

/-- Membership in the rows of a family (**proved**). -/
theorem mem_rowsOf {ι : Type*} {π : ι → IRec2 d} {R : Finset ι} {x : RowX d} :
    x ∈ rowsOf π R ↔ ∃ i ∈ R, x ∈ (π i).rx := by
  unfold rowsOf
  rw [List.mem_flatMap]
  simp only [Finset.mem_toList]

/-! ## The formal optional lists -/

/-- **C2′ only enlarges the formal optional list** (**proved**; D3-3): `optForm2 ⊆ optForm3`. -/
theorem optForm2_subset_optForm3 (K : PhiConst2) (Gn : UnivGen d) (t : ℕ) :
    optForm2 K Gn t ⊆ optForm3 K Gn t := by
  classical
  intro C hC
  unfold optForm2 at hC
  unfold optForm3
  rw [mem_filter] at hC ⊢
  obtain ⟨hU, hS, hsupp⟩ := hC
  refine ⟨hU, hS, fun I hI => ⟨fun x hx => hsupp I hI ?_, fun x hx => ?_⟩⟩
  · unfold IRec.supp
    exact mem_union_left _ (mem_union_left _ hx)
  · have hx' : x ∈ I.base.supp K.toV1 := by
      unfold IRec.supp
      exact mem_union_left _ (mem_union_right _ hx)
    have := hsupp I hI hx'
    rw [mem_Ioo] at this
    rw [mem_range]
    omega

/-- 𝒪^form is a sublist of `optForm3` (**proved**; D3-4). -/
theorem optFormI_subset (K : PhiConst2) (Gn : UnivGen d) (t : ℕ)
    (filt : IRec2 d → IRec2 d → Prop) : optFormI K Gn t filt ⊆ optForm3 K Gn t := by
  classical
  unfold optFormI
  exact filter_subset _ _

/-! ## The size of X -/

theorem card_padIv_le (g o : ℕ) : (padIv g o o).card ≤ g + 1 := by
  unfold padIv ell0
  rw [Nat.card_Icc]
  omega

theorem card_obsOf_le (g : ℕ) (Pi : Finset ℕ) : (obsOf g Pi).card ≤ (g + 1) * Pi.card := by
  unfold obsOf
  refine (card_biUnion_le).trans ?_
  calc ∑ o ∈ Pi, (padIv g o o).card ≤ ∑ _o ∈ Pi, (g + 1) := sum_le_sum fun o _ => card_padIv_le g o
    _ = (g + 1) * Pi.card := by rw [sum_const, smul_eq_mul, mul_comm]

/-- **`|X| ≤ (g+1)|Π| + Σ_R |enl R|`** (**proved**; W3X §3.1: "|X| ≤ (g+1)|Π| + Σ_R |enl R|"). -/
theorem card_Xobs_le (K : PhiConst2) (Pi : Finset ℕ) (Ostar : Finset (IRec2 d)) :
    (Xobs K Pi Ostar).card ≤ (K.g + 1) * Pi.card + ∑ R ∈ Ostar, (enl K R).card := by
  unfold Xobs
  exact (card_union_le _ _).trans (add_le_add (card_obsOf_le _ _) card_biUnion_le)

/-! ## The heat-bath redraw preserves μ (D3-8, elementary step) -/

section Redraw

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **The redraw kernel preserves the hard-core law** (**proved**; `projection.md:175`: "Given all
inactive spins, sample an independent conditional copy of the active spins" — a block heat-bath, which
preserves μ): `Σ_σ μ(σ) K_A(σ, τ) = μ(τ)` for every active set `A` and every `τ`. -/
theorem sum_spin_redraw (P : DirectedProblem V d) (hd : 2 ≤ d) (A τ : Finset V) :
    ∑ σ, Hid2.spinLaw P σ * Hid2.redrawK P A σ τ = Hid2.spinLaw P τ := by
  classical
  by_cases hτ : τ ∈ indepSets P.G P.S
  · set N := ∑ ρ ∈ (indepSets P.G P.S).filter (fun ρ => ρ \ A = τ \ A), AH.gibbsW P ρ with hN
    have hNpos : 0 < N := by
      have hmem : τ ∈ (indepSets P.G P.S).filter (fun ρ => ρ \ A = τ \ A) :=
        mem_filter.mpr ⟨hτ, rfl⟩
      exact lt_of_lt_of_le (N2.gibbsW_pos P hd τ)
        (single_le_sum (f := fun ρ => AH.gibbsW P ρ) (fun ρ _ => (N2.gibbsW_pos P hd ρ).le) hmem)
    have hterm : ∀ σ, Hid2.spinLaw P σ * Hid2.redrawK P A σ τ =
        if σ ∈ (indepSets P.G P.S).filter (fun ρ => ρ \ A = τ \ A) then
          AH.gibbsW P σ * (AH.gibbsW P τ / N) else 0 := by
      intro σ
      unfold Hid2.spinLaw Hid2.redrawK
      by_cases hσ : σ ∈ indepSets P.G P.S
      · by_cases he : τ \ A = σ \ A
        · have hNσ : (∑ ρ ∈ (indepSets P.G P.S).filter (fun ρ => ρ \ A = σ \ A),
              AH.gibbsW P ρ) = N := by rw [hN, he]
          rw [if_pos hσ, if_pos ⟨hτ, he⟩, hNσ, if_pos (mem_filter.mpr ⟨hσ, he.symm⟩)]
        · rw [if_pos hσ, if_neg (fun h => he h.2),
            if_neg (fun h => he (mem_filter.mp h).2.symm), mul_zero]
      · rw [if_neg hσ, if_neg (fun h => hσ (mem_filter.mp h).1), zero_mul]
    rw [Finset.sum_congr rfl fun σ _ => hterm σ, ← Finset.sum_filter, ← Finset.sum_mul]
    have hfil : (univ.filter fun σ : Finset V =>
        σ ∈ (indepSets P.G P.S).filter (fun ρ => ρ \ A = τ \ A)) =
        (indepSets P.G P.S).filter (fun ρ => ρ \ A = τ \ A) := by
      ext σ; simp
    rw [hfil, ← hN, mul_div_assoc', mul_comm N, mul_div_assoc, div_self hNpos.ne', mul_one]
    unfold Hid2.spinLaw
    rw [if_pos hτ]
  · have h0 : ∀ σ, Hid2.spinLaw P σ * Hid2.redrawK P A σ τ = 0 := by
      intro σ
      unfold Hid2.redrawK
      rw [if_neg (fun h => hτ h.1), mul_zero]
    rw [Finset.sum_congr rfl fun σ _ => h0 σ, sum_const_zero]
    unfold Hid2.spinLaw
    rw [if_neg hτ]

end Redraw

end CritFPTAS.SC.Phi
