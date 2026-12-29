import CritFPTAS.AHHidden
import CritFPTAS.AHAssembly

/-!
# APPROXHYP M1, node D1 (AUG): the augmented law, conditional averages and Jensen

Design: `formalization/reports/APPROXHYP-design.md` §1.4 F10, §2.5 D1, §4.1 items 2, 8 and 20, §5 item 2
(milestone M1). Log: §6.7.

Sources (verbatim):

* `proof/interpolation.md:11`: "At each departure `j` draw a priority `ρ_j` from a fixed positive
  quadrature for uniform measure on `[0,1]`, symmetric, with all nodes strictly interior, exact
  through degree `max(2,d−1)`. Conditional on the priority, put an independent Bernoulli bit `M_i` of
  mean `ρ_j` at each of the `d−1` unchosen slots there. This has the exact distribution of the
  indicators of slots preceding the chosen one. Indeed a prescribed pattern with `b` ones has
  probability `∫₀¹ x^b(1−x)^{d−1−b} dx = 1/(d binom(d−1,b))`. Within the two sets the order can be
  chosen independently and uniformly."
* `proof/interpolation.md:13`: "`D_i = ρ_{k(i)} − p₀`, `E_i = M_i − ρ_{k(i)}`, `u_i(x,w) = p₀ + xD_i + wE_i`."
* `proof/pivots.md:140–143`: "conditional on a raw permutation and its chosen position with `b`
  earlier slots, the posterior mass at a quadrature node `r_l` of original mass `π_l` is
  `d binom(d−1,b) π_l r_l^b (1−r_l)^{d−1−b}`. These laws are independent at the distinct departures
  of a fixed simple path."
* `proof/pivots.md:111`: "(V8) … after conditional averaging of the auxiliary priorities given the
  actual letters."
* `reports/WL-words-phi.md` §4.1 (frozen norms): `Ψ^let(h) := E[Ψ | letters h]`,
  `‖Ψ‖²_{2,live} := Σ_{h live} (d!d)^{-t} |Ψ^let(h)|²`,
  `‖Ψ‖²_{2,live,π} := Σ_{h live} (d!d)^{-t} E[|Ψ|² | h] ≤ E_bare[1_S E_π|Ψ|²]`; "By Jensen,
  `‖Ψ‖_{2,live} ≤ ‖Ψ‖_{2,live,π}`. The second inequality holds because live histories are bare simple
  histories with the same mass".

## Modelling

A raw letter `ℓ = (π, i)` (`Histories.lean`) determines the chosen slot `π i`, the marks
(`markOf ℓ s = 1` iff the slot `s` sits in an earlier position, `π⁻¹ s < i`) and the number `b = i`
of earlier slots.  The only extra randomness of the augmented experiment is therefore one quadrature
node per departure: a priority draw is `ρ : Fin t → Fin m`, indexed like the word (`ρ j` belongs to
the departure with letter `w j`, `j = 0` the most recent), as in `AHHidden.prior_table_average`.

The joint law of (letter, node) at one departure is `genLaw` (the generative description of
`interpolation.md:11`); `genLaw_eq_post` shows that it is `(d!d)⁻¹ · post b l`, so the letter is
uniform (`sum_genLaw`) and the conditional law of the node given the letter is `Quadrature.post`
(`AHHidden.lean`).  Hence the augmented law at level `t` has weight
`mass d t · postW Qd w ρ`, `postW Qd w ρ = ∏_j post((w j).2, ρ j)`, and

* `condAvg Qd F` is `Ψ^let` (conditional average over the priorities given the letters);
* `augLiveSum P Qd F t = Σ_{w live} mass · Σ_ρ postW · F` is `E_live,π`; for `F = |Ψ|²` it is
  `‖Ψ‖²_{2,live,π}` of W-L §4.1;
* `augBareSum` is the same over bare-live (bare simple) histories, `E_bare[1_S E_π ·]`.

## Main statements (frozen)

* `genLaw_eq_post`, `sum_genLaw` — the mixing identity of `interpolation.md:11` / `pivots.md:142`.
* `sum_letters_post` — "the average of the posteriors over the raw letters is the prior" (V3 M7,
  design §4.1 item 2).
* `postW_sum` — the posterior weights of a history are a probability law (`2 ≤ d`).
* `levelNormSq_condAvg_le` — conditional Jensen, `‖Ψ^let‖²_{L²(μ_t)} ≤ ‖Ψ‖²_{2,live,π}`.
* `augLiveSum_le_augBareSum` — live ⊆ bare simple with the same mass (design §4.2 item 20).
-/

namespace CritFPTAS.AH

open Finset

/-- **Augmented functions** (design §1.4 F10): real functions of a history and a priority draw
(`ρ j ∈ Fin m` is the quadrature node of the departure with letter `w j`). -/
abbrev AugFn (d m : ℕ) := (t : ℕ) → Word d t → (Fin t → Fin m) → ℝ

section Letters

variable {d m : ℕ}

/-- The **mark** `M_s` of the slot `s` at a departure with raw letter `ℓ = (π, i)`
(`interpolation.md:11`, "the indicators of slots preceding the chosen one"): `1` iff `s` sits in an
earlier position than the chosen one, `π⁻¹ s < i`. -/
def markOf (ℓ : Letter d) (s : Fin d) : ℝ := if ℓ.1.symm s < ℓ.2 then 1 else 0

/-- The **generative probability** of the raw letter `ℓ = (π, i)` together with the quadrature node
`l` at one departure (`interpolation.md:11`): the node `l` with its prior mass `π_l`; the chosen
slot uniform (`1/d`); independent Bernoulli(`r_l`) marks on the `d−1` other slots, a pattern with
`b = i` ones having probability `r_l^b (1−r_l)^{d−1−b}`; then the marked slots in uniform order in the
positions before `i` (`1/b!`) and the unmarked ones in uniform order after it (`1/(d−1−b)!`). -/
noncomputable def genLaw (Qd : Quadrature d m) (ℓ : Letter d) (l : Fin m) : ℝ :=
  Qd.mass l * ((d : ℝ)⁻¹ * (Qd.node l ^ (ℓ.2 : ℕ) * (1 - Qd.node l) ^ (d - 1 - (ℓ.2 : ℕ))) *
    (((ℓ.2 : ℕ).factorial : ℝ) * ((d - 1 - (ℓ.2 : ℕ)).factorial : ℝ))⁻¹)

/-- **The mixing identity** (`interpolation.md:11`, `pivots.md:142`): the generative joint law of
(letter, node) is `(d!d)⁻¹ · post(b, l)` with `b = ℓ.2` the number of earlier slots. -/
theorem genLaw_eq_post (Qd : Quadrature d m) (ℓ : Letter d) (l : Fin m) :
    genLaw Qd ℓ l = mass d 1 * Qd.post (ℓ.2 : ℕ) l := by
  have hi : (ℓ.2 : ℕ) < d := ℓ.2.isLt
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hfac : ((d - 1).choose (ℓ.2 : ℕ) : ℝ) * ((ℓ.2 : ℕ).factorial : ℝ) *
      ((d - 1 - (ℓ.2 : ℕ)).factorial : ℝ) = ((d - 1).factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : (ℓ.2 : ℕ) ≤ d - 1)
  have hd1 : (d : ℝ) * ((d - 1).factorial : ℝ) = (d.factorial : ℝ) := by
    exact_mod_cast Nat.mul_factorial_pred (by omega : d ≠ 0)
  have h1 : ((ℓ.2 : ℕ).factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((d - 1 - (ℓ.2 : ℕ)).factorial : ℝ) ≠ 0 := by positivity
  have h3 : (d.factorial : ℝ) ≠ 0 := by positivity
  have h4 : ((d - 1).choose (ℓ.2 : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : (ℓ.2 : ℕ) ≤ d - 1)).ne'
  unfold genLaw mass Quadrature.post
  rw [pow_one]
  push_cast
  rw [← hd1, ← hfac]
  field_simp

/-- **The letter is uniform** under the generative law (exactness through degree `d − 1`). -/
theorem sum_genLaw (Qd : Quadrature d m) (hd : 1 ≤ d) (ℓ : Letter d) :
    ∑ l, genLaw Qd ℓ l = mass d 1 := by
  simp_rw [genLaw_eq_post]
  rw [← Finset.mul_sum, Qd.post_sum hd (by have := ℓ.2.isLt; omega), mul_one]

/-- **Prior = average of the posteriors over the raw letters** (V3 M7; design §4.1 item 2):
`Σ_{ℓ ∈ Letter d} post(ℓ.2, l) = d! · d · π_l`. -/
theorem sum_letters_post (Qd : Quadrature d m) (hd : 1 ≤ d) (l : Fin m) :
    ∑ ℓ : Letter d, Qd.post (ℓ.2 : ℕ) l = ((d.factorial * d : ℕ) : ℝ) * Qd.mass l := by
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  -- `Σ_{i < d} d binom(d-1,i) r^i (1-r)^{d-1-i} = d (r + (1-r))^{d-1} = d`
  have hbin : ∑ i : Fin d, Qd.post (i : ℕ) l = (d : ℝ) * Qd.mass l := by
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
    unfold Quadrature.post
    have e : ∀ i : Fin (k + 1), ((k + 1 : ℕ) : ℝ) * ((k + 1 - 1).choose (i : ℕ) : ℝ) * Qd.mass l *
        Qd.node l ^ (i : ℕ) * (1 - Qd.node l) ^ (k + 1 - 1 - (i : ℕ)) =
        ((k + 1 : ℕ) : ℝ) * Qd.mass l * (Qd.node l ^ (i : ℕ) * (1 - Qd.node l) ^ (k - (i : ℕ)) *
          (k.choose (i : ℕ) : ℝ)) := fun i => by
      simp only [Nat.add_sub_cancel]
      ring
    simp_rw [e]
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range
      (fun i => Qd.node l ^ i * (1 - Qd.node l) ^ (k - i) * (k.choose i : ℝ)) (k + 1),
      ← add_pow, add_sub_cancel, one_pow, mul_one]
  rw [hbin]
  push_cast
  ring

/-- The posterior weight of a priority draw given the letters (`pivots.md:140–143`): the product
over the departures of `post((w j).2, ρ j)` (independent at distinct departures). -/
noncomputable def postW (Qd : Quadrature d m) {t : ℕ} (w : Word d t) (ρ : Fin t → Fin m) : ℝ :=
  ∏ j, Qd.post ((w j).2 : ℕ) (ρ j)

theorem postW_nonneg (Qd : Quadrature d m) {t : ℕ} (w : Word d t) (ρ : Fin t → Fin m) :
    0 ≤ postW Qd w ρ :=
  Finset.prod_nonneg fun _ _ => Qd.post_nonneg _ _

/-- The posterior weights of a history form a probability law. -/
theorem postW_sum (Qd : Quadrature d m) (hd : 2 ≤ d) {t : ℕ} (w : Word d t) :
    ∑ ρ : Fin t → Fin m, postW Qd w ρ = 1 := by
  unfold postW
  rw [← Fintype.prod_sum (fun (j : Fin t) (l : Fin m) => Qd.post ((w j).2 : ℕ) l)]
  exact Finset.prod_eq_one fun j _ => Qd.post_sum (by omega) (by have := (w j).2.isLt; omega)

/-- **`Ψ^let`** (W-L §4.1; `pivots.md:111`): the conditional average of an augmented function over
the priorities given the letters. -/
noncomputable def condAvg (Qd : Quadrature d m) (F : AugFn d m) : Fn d :=
  fun t w => ∑ ρ, postW Qd w ρ * F t w ρ

end Letters

section Measures

variable {V : Type*} [DecidableEq V] {d m : ℕ}

open Classical in
/-- **`E_live,π`** at level `t`: the augmented live sum `Σ_{w live} (d!d)^{-t} Σ_ρ postW · F`.
For `F = |Ψ|²` this is `‖Ψ‖²_{2,live,π}` of W-L §4.1. -/
noncomputable def augLiveSum (P : DirectedProblem V d) (Qd : Quadrature d m) (F : AugFn d m)
    (t : ℕ) : ℝ :=
  ∑ w : Word d t, if P.live w then mass d t * ∑ ρ, postW Qd w ρ * F t w ρ else 0

/-- **`E_bare[1_S E_π ·]`** at level `t`: the same sum over bare-live (bare simple) histories
(`algorithm.md:9`, "We stop a bare path at its first missing or repeated arrival"). -/
noncomputable def augBareSum (P : DirectedProblem V d) (Qd : Quadrature d m) (F : AugFn d m)
    (t : ℕ) : ℝ :=
  ∑ w : Word d t, if (P.bareRun w).isSome then mass d t * ∑ ρ, postW Qd w ρ * F t w ρ else 0

/-- **Live ⊆ bare simple, with the same mass** (W-L §4.1; design §4.2 item 20). -/
theorem augLiveSum_le_augBareSum (P : DirectedProblem V d) (Qd : Quadrature d m) {F : AugFn d m}
    (hF : ∀ t w ρ, 0 ≤ F t w ρ) (t : ℕ) : augLiveSum P Qd F t ≤ augBareSum P Qd F t := by
  unfold augLiveSum augBareSum
  refine Finset.sum_le_sum fun w _ => ?_
  have hnn : 0 ≤ mass d t * ∑ ρ, postW Qd w ρ * F t w ρ := by
    have : 0 ≤ mass d t := by unfold mass; positivity
    exact mul_nonneg this (Finset.sum_nonneg fun ρ _ => mul_nonneg (postW_nonneg Qd w ρ) (hF t w ρ))
  by_cases hl : P.live w
  · obtain ⟨st, hst⟩ := Option.isSome_iff_exists.1 hl
    obtain ⟨bs, hbs, -⟩ := P.live_bare w st hst
    rw [if_pos hl, if_pos (by simp [hbs])]
  · rw [if_neg hl]
    split_ifs
    · exact hnn
    · exact le_rfl

/-- **Conditional Jensen** (W-L §4.1; `pivots.md:144`, "conditional Jensen gives the asserted error
on the original live letter space"): `‖Ψ^let‖²_{L²(μ_t)} ≤ ‖Ψ‖²_{2,live,π}`. -/
theorem levelNormSq_condAvg_le (P : DirectedProblem V d) (hd : 2 ≤ d) (Qd : Quadrature d m)
    (F : AugFn d m) (t : ℕ) :
    (P.toTree hd).levelNormSq (condAvg Qd F) t ≤ augLiveSum P Qd (fun t w ρ => F t w ρ ^ 2) t := by
  unfold DeletionTree.levelNormSq augLiveSum
  refine Finset.sum_le_sum fun w _ => ?_
  have hlive : (P.toTree hd).live w ↔ P.live w := Iff.rfl
  by_cases hl : P.live w
  · rw [if_pos (hlive.2 hl), if_pos hl]
    have hm : 0 ≤ mass d t := by unfold mass; positivity
    refine mul_le_mul_of_nonneg_left ?_ hm
    -- `(Σ p F)² ≤ (Σ p)(Σ p F²) = Σ p F²`
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin t → Fin m))
      (fun ρ => Real.sqrt (postW Qd w ρ)) (fun ρ => Real.sqrt (postW Qd w ρ) * F t w ρ)
    have e1 : ∀ ρ, Real.sqrt (postW Qd w ρ) * (Real.sqrt (postW Qd w ρ) * F t w ρ) =
        postW Qd w ρ * F t w ρ := fun ρ => by
      rw [← mul_assoc, Real.mul_self_sqrt (postW_nonneg Qd w ρ)]
    have e2 : ∀ ρ, Real.sqrt (postW Qd w ρ) ^ 2 = postW Qd w ρ := fun ρ =>
      Real.sq_sqrt (postW_nonneg Qd w ρ)
    have e3 : ∀ ρ, (Real.sqrt (postW Qd w ρ) * F t w ρ) ^ 2 = postW Qd w ρ * F t w ρ ^ 2 :=
      fun ρ => by rw [mul_pow, e2]
    simp_rw [e1, e2, e3] at hcs
    rw [postW_sum Qd hd w, one_mul] at hcs
    exact hcs
  · rw [if_neg (fun h => hl (hlive.1 h)), if_neg hl]

end Measures

end CritFPTAS.AH
