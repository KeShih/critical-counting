import CritFPTAS.SCWordsCount
import CritFPTAS.SCWordsRun
import CritFPTAS.SCWordsCat
import CritFPTAS.SCWordsLocal

/-!
# SC-WORDS: definitions added by the statement review (`SCWordsDefs`)

Obligation `scwords`. Design log: `reports/SCWORDS-design.md` §10 ("Statement review and changes").
This module is **sorry-free**: definitions and proved bridge lemmas only. It does not change any
definition of the four frozen definition modules `SCWordsCount`, `SCWordsRun`, `SCWordsCat`,
`SCWordsLocal` (in particular `SCWordsRun`, sha256 `5e338c66…`, is consumed verbatim by d6phi3's
`SCPhi3Vals` and is therefore not edited).

## Contents (review item → object)

* **P1(b)** (multiplicity of original shapes): `origShape` (the `.inr` payload of the root
  `Item.shape`: span length minus one, mark, input degree, the specified side label of a `U1`
  original), `origShapes d c₁ k` (the shape lists of total input degree `k`, every degree `≥ 1`,
  span `≤ c₁·deg`), and the proved bridge `origShape_mem` (the originals of an initial configuration
  form such a list). The count is the frozen node `orig_shape_count` (skeleton).
* **P3** (size of a description): `runSum` (the sum of the run lengths recorded in a history) and
  `evOff` (the position offset carried by a nonconstant choice, rows `B1`, `C1`, `C3`). The size
  facts are the frozen nodes `rec_hist`, `rec_off` and the targets `desc_size`, `att_size`.
* **P4** (the run multiplier at the end pivots): `sidePat` (a pivot is blocked iff an occupied site
  **other than the two outer path neighbours** is adjacent: an occupied side, `A(S_j)` of
  `words.md:81–104`), and the proved bridges `blockedPat_eq_sidePat`, `runRatio_side`: when both
  outer path neighbours are vacant, `blockedPat = sidePat`, hence `runRatio d (blockedPat …)` is
  `∏_j A(S_j) / Z_a(β)` with the true side multipliers. **Erratum (docstrings of the frozen
  `SCWordsRun`, not edited):** the docstrings of `act` and `aFac` say "`true`: an occupied side"; the
  pattern `blockedPat` they are applied to marks `x_j` blocked when *any* adjacent site of `τ` is
  occupied, including an occupied outer path neighbour `x₀` or `x_{a+1}` at the two end pivots. The
  two readings agree exactly when the outer neighbours are vacant (`blockedPat_eq_sidePat`), which is
  the case in which the source's formula is used ("with vacant ends"); K-ID must use the run factor
  only there (in d6phi3's `runFac` the other cases are multiplied by `V_{x₀} = 0` or by a vanishing
  success/exhaustion tail).

Reused (exact names): `CritFPTAS.SC.Phi.{WWord, Item, InitOK, InitItem, OrigOK, words, Ev}`,
`CritFPTAS.SC.Phi.N.lemmaN_mem_words` (root `d6phiN_lemmaN`), `CritFPTAS.SC.Words.{blockedPat,
runRatio, aFac, pathZb}` (`SCWordsRun`); core `decide_eq_decide`, `List.map_congr_left`.
-/

namespace CritFPTAS.SC.Words

/-! ## 1. Original shapes (P1(b)) -/

section Shapes

open CritFPTAS.SC.Phi

variable {d : ℕ}

/-- **The shape of an original word** (the `.inr` payload of the root `Item.shape`): span length
minus one, mark, input degree, and the formal label of the specified side of a `U1` original. -/
def origShape (w : WWord d) : ℕ × Bool × ℕ × Option (Fin (d - 1)) :=
  (w.e - w.s, w.mrk, w.deg,
    match w.st with
    | .U1 x => some x.lab
    | _ => none)

/-- **The original-shape lists of total input degree `k`** (statement review P1(b)): every entry has
degree `≥ 1` and span `≤ c₁·deg` ("Every original interval has input degree `≥ 1`"; W-L Lemma C:
"`c_1` bounds the span per unit degree of the original intervals"), and the degrees sum to `k`. -/
def origShapes (d c₁ k : ℕ) : Set (List (ℕ × Bool × ℕ × Option (Fin (d - 1)))) :=
  {L | (L.map fun x => x.2.2.1).sum = k ∧ ∀ x ∈ L, 1 ≤ x.2.2.1 ∧ x.1 + 1 ≤ c₁ * x.2.2.1}

/-- The originals of an initial configuration form a shape list of their total degree. -/
theorem origShape_mem {g c₁ : ℕ} {c : List (Item d)} (hc : InitOK g c₁ c) :
    (words c).map origShape ∈ origShapes d c₁ ((words c).map fun w => w.deg).sum := by
  refine ⟨?_, ?_⟩
  · rw [List.map_map]
    rfl
  · intro x hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
    have hO : OrigOK c₁ w := hc.2.2.2 (Item.wd w) (N.lemmaN_mem_words.mp hw)
    obtain ⟨-, hse, hosp, hdeg, hc1, -⟩ := hO
    refine ⟨hdeg, ?_⟩
    show w.e - w.s + 1 ≤ c₁ * w.deg
    omega

end Shapes

/-! ## 2. Size of a description (P3) -/

section Size

open CritFPTAS.SC.Phi

variable {d : ℕ}

/-- **The sum of the run lengths recorded in a history**: the lengths `a` of the success and
exhaustion events (`words.md:132`: "With `O(1+k)` nonnegative lengths of total `l`"). -/
def runSum : List (Ev d) → ℕ
  | [] => 0
  | .succ _ a _ :: t => a + runSum t
  | .exh _ a :: t => a + runSum t
  | _ :: t => runSum t

/-- **The position offset of an event**: the offset (relative to the start of its working interval)
of a nonconstant leaf choice, rows `B1`, `C1`, `C3`; `0` for every other event. -/
def evOff : Ev d → ℕ
  | .rowB1 off _ => off
  | .rowC1 _ off _ => off
  | .rowC3 off _ => off
  | _ => 0

end Size

/-! ## 3. The side-blocked pattern (P4) -/

section Side

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **The side-blocked pattern** of a segment `xs` with outer path neighbours `x0`, `x1` given the
rest `τ`: `x_j` is blocked iff an occupied site other than `x0`, `x1` is adjacent to it (an occupied
side; `A(S_j) = θ(1+(ρ−1)∏_{z∈S_j}V_z)` with `S_j` the sides, `words.md:81`). -/
def sidePat (xs : List V) (x0 x1 : V) (τ : Finset V) : List Bool :=
  xs.map fun x => decide (∃ z ∈ τ, G.Adj x z ∧ z ≠ x0 ∧ z ≠ x1)

/-- **Bridge (P4)**: with both outer path neighbours vacant, the blocked pattern of L-RUN is the
side-blocked pattern. -/
theorem blockedPat_eq_sidePat (xs : List V) {x0 x1 : V} {τ : Finset V} (h0 : x0 ∉ τ)
    (h1 : x1 ∉ τ) : blockedPat G xs τ = sidePat G xs x0 x1 τ := by
  unfold blockedPat sidePat
  refine List.map_congr_left (fun x _ => ?_)
  refine decide_eq_decide.mpr ⟨?_, ?_⟩
  · rintro ⟨z, hz, hxz⟩
    exact ⟨z, hz, hxz, fun h => h0 (h ▸ hz), fun h => h1 (h ▸ hz)⟩
  · rintro ⟨z, hz, hxz, -, -⟩
    exact ⟨z, hz, hxz⟩

/-- **The run factor with the true side multipliers (P4)**: with both outer path neighbours vacant,
`runRatio d (blockedPat G xs τ) = ∏_j A(S_j) / Z_a(β)`, the `A(S_j)` being `aFac` of the
side-blocked pattern. -/
theorem runRatio_side (d : ℕ) (xs : List V) {x0 x1 : V} {τ : Finset V} (h0 : x0 ∉ τ)
    (h1 : x1 ∉ τ) :
    runRatio d (blockedPat G xs τ) =
      ((sidePat G xs x0 x1 τ).map (aFac d)).prod / pathZb d (sidePat G xs x0 x1 τ) := by
  unfold runRatio
  rw [blockedPat_eq_sidePat G xs h0 h1]

end Side

end CritFPTAS.SC.Words
