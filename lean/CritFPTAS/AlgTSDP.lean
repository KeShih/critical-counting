import CritFPTAS.AlgTSpec

/-!
# Algorithm layer v2, part 6: `LinOracleSpecT`'s optimum is the source's layered Gram program

Source: algorithm.md §4 ("For completeness, the linear oracle for an ordinary rational matrix
product … uses a semidefinite program"), `GramSDP.lean` (packet D3).

The defined optimum of `LinOracleSpecT` is `ObjRepT.optT o t = sSup` of the layered objective over
real unit key-space data in every real inner-product space.  `ObjRepT.valT` is by definition
`GramSDP.mpObjective` with letters = the objective's entries (`cores j i` = the core of entry `i`
at the layer of its key's time, `0` at other layers).  Hence, for objectives with **distinct keys**
(`(o.ent.map Prod.fst).Nodup`):

* `exists_gram_ge` (from `mpObjective_le_sqrt_sdp`): every unit datum is dominated by a feasible
  point of the Gram program, `valT ≤ √(eᵀ G_t e)`;
* `exists_euclid_ge` (from `sqrt_sdp_le_mpObjective`): every feasible point is dominated by unit
  **key-space** data on `EuclideanSpace ℝ (Option (Fin m × Fin r))`, of dimension `m·r + 1`
  (`m` = number of entries, `r` = objective width).  The layer-indexed contractions `A j i` of
  GramSDP are turned into key-indexed ones (`M κ = A (time κ) i` for the unique entry `i` with key
  `κ`), which is possible because keys carry their time — this is exactly where layering is used;
* **`optT_eq_sqrt_gram`**: `optT o t = sSup {√(eᵀ G_t e) | (G, H) feasible}` — the optimum the spec
  refers to is the value of the source's SDP (`H_j ⪰ 0`, `H_j[i,i] ⪯ G_{j-1}`, `G_j = V_j H_j V_jᵀ`);
* `exists_euclid_near_optT`: the optimum is approached by data of width `m·r + 1`.

So an implementation of the §4.1 procedure (ellipsoid on this SDP, extraction `W G⁻¹ Zᵀ`, shrinking
and rounding) is an implementation of `LinOracleSpecT`'s optimum, unlike v1's layer-free
`LinOracleSpec` (P19, unsupported 2).  The existence of a certified rational near-optimal output of polynomial size (rounding by a
certified dilation) is proved in `LinOracleT*.lean` (`LOT.exists_good_near_optT`, 2026-12-23); the
polynomial-time ellipsoid computation of §4.1 is not formalized.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS

open Finset Matrix
open scoped RealInnerProductSpace

section AggCongr

variable {m r : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The aggregate vectors only see the letters with nonzero cores. -/
theorem agg_congr (C : ℕ → Fin m → Matrix (Fin r) (Fin r) ℝ) (f : Fin r → ℝ)
    (A A' : ℕ → Fin m → E →L[ℝ] E) (u : E) (k : ℕ)
    (h : ∀ j < k, ∀ i, C j i = 0 ∨ A j i = A' j i) :
    ∀ j ≤ k, agg C f A u j = agg C f A' u j
  | 0, _ => rfl
  | j + 1, hj => by
    funext p
    simp only [agg]
    have ih := agg_congr C f A A' u k h j (by omega)
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun q _ => ?_
    rw [ih]
    rcases h j (by omega) i with h0 | h1
    · simp [h0]
    · rw [h1]

theorem mpObjective_congr (C : ℕ → Fin m → Matrix (Fin r) (Fin r) ℝ) (f e : Fin r → ℝ) (k : ℕ)
    (A A' : ℕ → Fin m → E →L[ℝ] E) (u v : E) (h : ∀ j < k, ∀ i, C j i = 0 ∨ A j i = A' j i) :
    mpObjective C f e k A u v = mpObjective C f e k A' u v := by
  unfold mpObjective
  rw [agg_congr C f A A' u k h k le_rfl]

end AggCongr

namespace ObjRepT

variable {V : Type*} [DecidableEq V] {d : ℕ}

/-- The values of the source's Gram program (algorithm.md §4) for the objective's cores. -/
def gramVals (o : ObjRepT V d) (t : ℕ) : Set ℝ :=
  {y | ∃ G H, SDPFeasible o.cores o.fR t G H ∧ y = Real.sqrt (o.eR ⬝ᵥ (G t *ᵥ o.eR))}

/-- **Upper direction**: every unit datum is dominated by a Gram-program value. -/
theorem exists_gram_ge (o : ObjRepT V d) (t : ℕ) {x : ℝ} (hx : x ∈ o.unitVals t) :
    ∃ y ∈ o.gramVals t, x ≤ y := by
  obtain ⟨E, _, _, u, v, M, hU, rfl⟩ := hx
  obtain ⟨G, H, hF, hle⟩ := mpObjective_le_sqrt_sdp o.cores o.fR o.eR t (o.keyOps M) u v
    ⟨hU.1, hU.2.1, fun _ _ _ => hU.2.2 _⟩
  exact ⟨_, ⟨G, H, hF, rfl⟩, hle⟩

/-- Distinct keys make the entry of a key unique. -/
theorem entry_inj (o : ObjRepT V d) (hnd : (o.ent.map Prod.fst).Nodup) {i i' : Fin o.ent.length}
    (h : (o.ent.get i).1 = (o.ent.get i').1) : i = i' := by
  have hl : (o.ent.map Prod.fst).length = o.ent.length := List.length_map _
  have h' : (o.ent.map Prod.fst)[(i : ℕ)]'(by rw [hl]; exact i.2) =
      (o.ent.map Prod.fst)[(i' : ℕ)]'(by rw [hl]; exact i'.2) := by
    simpa [List.getElem_map] using h
  exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 h')

/-- **Lower direction (attainment at width `m·r + 1`)**: every Gram-program value is dominated by
unit key-space data on `EuclideanSpace ℝ (Option (Fin m × Fin r))`. -/
theorem exists_euclid_ge (o : ObjRepT V d) (hnd : (o.ent.map Prod.fst).Nodup) (t : ℕ) {y : ℝ}
    (hy : y ∈ o.gramVals t) :
    ∃ (u v : EuclideanSpace ℝ (Option (Fin o.ent.length × Fin o.r)))
      (M : TKey V d → EuclideanSpace ℝ (Option (Fin o.ent.length × Fin o.r)) →L[ℝ]
        EuclideanSpace ℝ (Option (Fin o.ent.length × Fin o.r))),
      UnitData u v M ∧ y ≤ o.valT t M u v := by
  classical
  obtain ⟨G, H, hF, rfl⟩ := hy
  obtain ⟨A, u, v, hA, hle⟩ := sqrt_sdp_le_mpObjective o.cores o.fR o.eR t G H hF
  let M : TKey V d → EuclideanSpace ℝ (Option (Fin o.ent.length × Fin o.r)) →L[ℝ]
      EuclideanSpace ℝ (Option (Fin o.ent.length × Fin o.r)) := fun κ =>
    if h : ∃ i : Fin o.ent.length, (o.ent.get i).1 = κ ∧ κ.1 < t then A κ.1 (Classical.choose h)
    else 0
  refine ⟨u, v, M, ⟨hA.1, hA.2.1, fun κ => ?_⟩, hle.trans (le_of_eq ?_)⟩
  · simp only [M]
    split
    · rename_i h
      exact hA.2.2 _ (Classical.choose_spec h).2 _
    · rw [norm_zero]; exact zero_le_one
  · apply mpObjective_congr
    intro j hj i
    by_cases hc : (o.ent.get i).1.1 = j
    · right
      show A j i = M (o.ent.get i).1
      have hex : ∃ i' : Fin o.ent.length, (o.ent.get i').1 = (o.ent.get i).1 ∧
          (o.ent.get i).1.1 < t := ⟨i, rfl, hc ▸ hj⟩
      simp only [M, dif_pos hex]
      have hch : Classical.choose hex = i := o.entry_inj hnd (Classical.choose_spec hex).1
      rw [hch, hc]
    · left
      simp only [cores]
      rw [if_neg hc]

/-- **`LinOracleSpecT`'s optimum is the square root of the source's Gram program** (for objectives
with distinct keys). -/
theorem optT_eq_sqrt_gram (o : ObjRepT V d) (hnd : (o.ent.map Prod.fst).Nodup) (t : ℕ) :
    o.optT t = sSup (o.gramVals t) := by
  have hA : (o.unitVals t).Nonempty := ⟨0, o.zero_mem_unitVals t⟩
  have hB : (o.gramVals t).Nonempty := by
    obtain ⟨y, hy, -⟩ := o.exists_gram_ge t (o.zero_mem_unitVals t)
    exact ⟨y, hy⟩
  have hdom : ∀ y ∈ o.gramVals t, y ≤ o.optT t := fun y hy => by
    obtain ⟨u, v, M, hU, hle⟩ := o.exists_euclid_ge hnd t hy
    exact hle.trans (o.le_optT t (o.valT_mem_unitVals t hU))
  have hBb : BddAbove (o.gramVals t) := ⟨o.optT t, hdom⟩
  refine le_antisymm (csSup_le hA fun x hx => ?_) (csSup_le hB hdom)
  obtain ⟨y, hy, hxy⟩ := o.exists_gram_ge t hx
  exact hxy.trans (le_csSup hBb hy)

/-- **The optimum is approached at width `m·r + 1`**: for every `ε > 0` there is unit key-space
data on `EuclideanSpace ℝ (Option (Fin m × Fin r))` with value `> optT − ε`. -/
theorem exists_euclid_near_optT (o : ObjRepT V d) (hnd : (o.ent.map Prod.fst).Nodup) (t : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (u v : EuclideanSpace ℝ (Option (Fin o.ent.length × Fin o.r)))
      (M : TKey V d → EuclideanSpace ℝ (Option (Fin o.ent.length × Fin o.r)) →L[ℝ]
        EuclideanSpace ℝ (Option (Fin o.ent.length × Fin o.r))),
      UnitData u v M ∧ o.optT t - ε < o.valT t M u v := by
  obtain ⟨x, hx, hlt⟩ := exists_lt_of_lt_csSup ⟨0, o.zero_mem_unitVals t⟩
    (show o.optT t - ε < sSup (o.unitVals t) by unfold optT; linarith)
  obtain ⟨y, hy, hxy⟩ := o.exists_gram_ge t hx
  obtain ⟨u, v, M, hU, hle⟩ := o.exists_euclid_ge hnd t hy
  exact ⟨u, v, M, hU, by linarith⟩

/-- The width of the attaining space is `m·r + 1`. -/
theorem card_option_prod (m r : ℕ) : Fintype.card (Option (Fin m × Fin r)) = m * r + 1 := by
  simp

end ObjRepT

end CritFPTAS
