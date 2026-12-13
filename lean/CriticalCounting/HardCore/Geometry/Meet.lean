import CriticalCounting.HardCore.Geometry.Paths
import Mathlib.Data.List.GetD

/-!
# The first-meeting decomposition of a pair of simple paths (Appendix C.2, (G3) and (G5))

Paper, Appendix C.2, proof of (G3):

> For the first cut at the first site on the `x`-arm also on the `z`-arm; the prefixes form a
> simple trunk. For each trunk there are at most `r + 1` cuts, located by distance from `z`; the
> two tails cost the bubble. With two length caps of `r` the trunk length is at most `2r`.

and, in the proof of (G5): "For the fixed endpoint `y`, the first-intersection convolution costs
only the bubble `Σ_z G(z, y)²` summed over possible cut vertices on a trunk".

## Main result

* `meet_le`: for simple paths `P : x ⇝ w` (length `≤ a`) and `Q : z ⇝ w` (length `≤ b`), let
  `u` be the first site of `P` (from `x`) on `Q`. Then `P = (x ⇝ u) + (u ⇝ w)`,
  `Q = (z ⇝ u) + (u ⇝ w)`, and the trunk `T = (x ⇝ u) + (u ⇝ z)` (the second piece reversed) is a
  simple path of length `≤ a + b` on which `u` sits at distance `c ≤ b` from `z`. The map
  `(P, Q) ↦ (T, c, u ⇝ w, u ⇝ w)` is injective and weight preserving, hence
  `Σ_{P, Q} d^{−|P|−|Q|} ≤ Σ_{T : x ⇝ z, |T| ≤ a+b} d^{−|T|} Σ_{c ≤ min(b, |T|)} G(T_c, w)²`,
  `T_c` the vertex of `T` at distance `c` from `z`.

No deviation from the paper.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.HardCore.Geometry

open CriticalCounting.HardCore.Walk

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ}

/-! ### List lemmas -/

lemma reverse_take_succ {p : List V} {i : ℕ} (hi : i < p.length) :
    (p.take (i + 1)).reverse = p[i] :: (p.take i).reverse := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi]
  simp

/-- The first site of `p` lying in `Q`. -/
lemma firstMeet {p Q : List V} (h : ∃ v ∈ p, v ∈ Q) :
    p.findIdx (fun v => decide (v ∈ Q)) < p.length ∧
      (∀ hi : p.findIdx (fun v => decide (v ∈ Q)) < p.length,
        p[p.findIdx (fun v => decide (v ∈ Q))] ∈ Q) ∧
      ∀ v ∈ p.take (p.findIdx (fun v => decide (v ∈ Q))), v ∉ Q := by
  have hlt : p.findIdx (fun v => decide (v ∈ Q)) < p.length :=
    List.findIdx_lt_length_of_exists (by simpa using h)
  refine ⟨hlt, fun hi => ?_, fun v hv => ?_⟩
  · have := List.findIdx_getElem (xs := p) (p := fun v => decide (v ∈ Q)) (w := hi)
    simpa using this
  · rw [List.mem_take_iff_getElem] at hv
    obtain ⟨j, hj, rfl⟩ := hv
    have := List.not_of_lt_findIdx (p := fun v => decide (v ∈ Q)) (xs := p)
      (lt_of_lt_of_le hj (min_le_left _ _))
    simpa using this

/-! ### The decomposition -/

/-- The first-meeting decomposition `(P, Q) ↦ ((T, c), (u ⇝ w, u ⇝ w))`. -/
def meetMap (x : V) (PQ : List V × List V) : (List V × ℕ) × (List V × List V) :=
  let p := PQ.1.reverse
  let Q := PQ.2
  let i := p.findIdx (fun v => decide (v ∈ Q))
  let k := Q.idxOf (p.getD i x)
  (((Q.drop (k + 1)).reverse ++ (p.take (i + 1)).reverse, Q.length - 1 - k),
    ((p.drop i).reverse, Q.take (k + 1)))

/-- Its left inverse. -/
def meetInv (e : (List V × ℕ) × (List V × List V)) : List V × List V :=
  (e.2.1 ++ e.1.1.drop (e.1.2 + 1), e.2.2.dropLast ++ (e.1.1.take (e.1.2 + 1)).reverse)

variable (G d) in
/-- The source condition: `P : x ⇝ w` of length `≤ a`, `Q : z ⇝ w` of length `≤ b`. -/
def srcCond (a b : ℕ) (x z w : V) (PQ : List V × List V) : Prop :=
  PQ.1.length - 1 ≤ a ∧ PQ.1.getLast? = some x ∧ PQ.1.head? = some w ∧
    PQ.2.length - 1 ≤ b ∧ PQ.2.getLast? = some z ∧ PQ.2.head? = some w

variable (G d) in
/-- The target condition: `T : x ⇝ z` of length `≤ a + b`, `c ≤ b`, `c < |T|`, and two tails
from `T_c` to `w`. -/
def tgtCond (a b : ℕ) (x z w : V) (e : (List V × ℕ) × (List V × List V)) : Prop :=
  e.1.1.length - 1 ≤ a + b ∧ e.1.1.getLast? = some x ∧ e.1.1.head? = some z ∧
    e.1.2 < e.1.1.length ∧
    e.2.1.getLast? = some (e.1.1.getD e.1.2 x) ∧ e.2.1.head? = some w ∧
    e.2.2.getLast? = some (e.1.1.getD e.1.2 x) ∧ e.2.2.head? = some w

instance (a b : ℕ) (x z w : V) : DecidablePred (srcCond a b x z w) :=
  fun _ => by unfold srcCond; infer_instance

instance (a b : ℕ) (x z w : V) : DecidablePred (tgtCond a b x z w) :=
  fun _ => by unfold tgtCond; infer_instance

/-- The decomposition: target membership, weights, and the left inverse. -/
theorem meetMap_spec {a b : ℕ} {x z w : V} {P Q : List V} (hP : P ∈ SP G) (hQ : Q ∈ SP G)
    (hc : srcCond a b x z w (P, Q)) :
    let e := meetMap x (P, Q)
    (e.1.1 ∈ SP G ∧ e.1.2 ∈ range (b + 1) ∧ e.2.1 ∈ SP G ∧ e.2.2 ∈ SP G) ∧
      tgtCond a b x z w e ∧ wt d P * wt d Q = wt d e.1.1 * (wt d e.2.1 * wt d e.2.2) ∧
      meetInv e = (P, Q) := by
  obtain ⟨ha, hx, hw, hb, hz, hwQ⟩ := hc
  dsimp only at ha hx hw hb hz hwQ
  obtain ⟨hPne, hPnd, hPc⟩ := mem_SP.1 hP
  obtain ⟨hQne, hQnd, hQc⟩ := mem_SP.1 hQ
  set p := P.reverse with hp
  have hpnd : p.Nodup := List.nodup_reverse.2 hPnd
  have hpc : p.IsChain G.Adj := by
    rw [hp, List.isChain_reverse]; exact hPc.imp fun _ _ h => h.symm
  have hplen : p.length = P.length := List.length_reverse
  have hex : ∃ v ∈ p, v ∈ Q := ⟨w, by
    rw [hp, List.mem_reverse]; exact List.mem_of_mem_head? hw, List.mem_of_mem_head? hwQ⟩
  obtain ⟨hi, hpiQ, hpre⟩ := firstMeet hex
  set i := p.findIdx (fun v => decide (v ∈ Q)) with hidef
  have hpiQ' := hpiQ hi
  have hgetD : p.getD i x = p[i] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  set u := p[i] with hu
  set k := Q.idxOf u with hkdef
  have hk : k < Q.length := List.idxOf_lt_length_of_mem hpiQ'
  have hQk : Q[k] = u := List.getElem_idxOf hk
  -- the pieces
  set A := (Q.drop (k + 1)).reverse with hAdef
  set B := (p.take i).reverse with hBdef
  have hAlen : A.length = Q.length - 1 - k := by rw [hAdef]; simp; omega
  have hpt : (p.take (i + 1)).reverse = u :: B := reverse_take_succ hi
  have hQd : Q.drop k = u :: Q.drop (k + 1) := by rw [List.drop_eq_getElem_cons hk, hQk]
  have hmeet : meetMap x (P, Q) =
      ((A ++ u :: B, Q.length - 1 - k), ((p.drop i).reverse, Q.take (k + 1))) := by
    have h1 : meetMap x (P, Q) = (((Q.drop (Q.idxOf (p.getD i x) + 1)).reverse ++
        (p.take (i + 1)).reverse, Q.length - 1 - Q.idxOf (p.getD i x)),
        ((p.drop i).reverse, Q.take (Q.idxOf (p.getD i x) + 1))) := rfl
    rw [h1, hgetD, ← hkdef, hpt]
  intro e
  rw [show e = ((A ++ u :: B, Q.length - 1 - k), ((p.drop i).reverse, Q.take (k + 1))) from hmeet]
  dsimp only
  -- basic facts
  have huQd : u ∉ Q.drop (k + 1) := by
    have := hQnd.sublist (List.drop_sublist k Q)
    rw [hQd] at this
    exact (List.nodup_cons.1 this).1
  have hAnd : A.Nodup := List.nodup_reverse.2 (hQnd.sublist (List.drop_sublist _ _))
  have huBnd : (u :: B).Nodup := by
    rw [← hpt]; exact List.nodup_reverse.2 (hpnd.sublist (List.take_sublist _ _))
  have hAc : A.IsChain G.Adj := by
    rw [hAdef, List.isChain_reverse]; exact (hQc.drop _).imp fun _ _ h => h.symm
  have huBc : (u :: B).IsChain G.Adj := by
    rw [← hpt, List.isChain_reverse]; exact (hpc.take _).imp fun _ _ h => h.symm
  have hTnd : (A ++ u :: B).Nodup := by
    refine List.nodup_append.2 ⟨hAnd, huBnd, fun v hv v' hv' hvv' => ?_⟩
    subst hvv'
    rw [hAdef, List.mem_reverse] at hv
    rcases List.mem_cons.1 hv' with h | h
    · exact huQd (h ▸ hv)
    · rw [hBdef, List.mem_reverse] at h
      exact hpre v h (List.mem_of_mem_drop hv)
  have hTc : (A ++ u :: B).IsChain G.Adj := by
    refine hAc.append huBc fun v hv v' hv' => ?_
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hv'
    subst hv'
    rw [hAdef, List.getLast?_reverse] at hv
    have h2 : (Q.drop k).IsChain G.Adj := hQc.drop k
    rw [hQd, List.isChain_cons] at h2
    exact (h2.1 v hv).symm
  have hTSP : A ++ u :: B ∈ SP G := mem_SP.2 ⟨by simp, hTnd, hTc⟩
  have hTget : (A ++ u :: B).getD (Q.length - 1 - k) x = u := by
    rw [List.getD_append_right _ _ _ _ (by omega), hAlen, Nat.sub_self]; rfl
  have hplast : p.getLast? = some w := by rw [hp, List.getLast?_reverse]; exact hw
  have hphead : p.head? = some x := by rw [hp, List.head?_reverse]; exact hx
  refine ⟨⟨hTSP, ?_, ?_, take_mem_SP hQ (by omega)⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [mem_range]; omega
  · rw [show (p.drop i).reverse = (P.take (P.length - i)) by
      rw [hp, List.drop_reverse]; simp]
    exact take_mem_SP hP (by omega)
  · simp only [List.length_append, List.length_cons]; rw [hAlen, hBdef]; simp; omega
  · rw [← hpt, List.getLast?_append, List.getLast?_reverse, List.head?_take, if_neg (by omega),
      hphead]; rfl
  · rw [List.head?_append, hAdef, List.head?_reverse, List.getLast?_drop]
    split_ifs with hkk
    · have hk1 : k = Q.length - 1 := by omega
      have hz' := hz
      rw [List.getLast?_eq_getElem?, ← hk1, List.getElem?_eq_getElem hk, hQk] at hz'
      simp [hz']
    · simp [hz]
  · simp only [List.length_append, List.length_cons]; omega
  · rw [hTget, List.getLast?_reverse, List.head?_drop, List.getElem?_eq_getElem hi]
  · rw [List.head?_reverse, List.getLast?_drop, if_neg (by omega), hplast]
  · rw [hTget, List.getLast?_take, if_neg (by omega), Nat.add_sub_cancel,
      List.getElem?_eq_getElem hk, hQk]; rfl
  · rw [List.head?_take, if_neg (by omega), hwQ]
  · simp only [wt, List.length_append, List.length_cons, List.length_reverse,
      List.length_drop, List.length_take]
    rw [hAlen, hBdef, List.length_reverse, List.length_take, ← mul_inv, ← mul_inv, ← mul_inv,
      ← pow_add, ← pow_add, ← pow_add]
    congr 2
    rw [hplen]
    have : min i P.length = i := by omega
    rw [this]
    omega
  · simp only [meetInv]
    have hdrop : (A ++ u :: B).drop (Q.length - 1 - k + 1) = B := by
      rw [show Q.length - 1 - k + 1 = A.length + 1 by omega, List.drop_append]; simp
    have htake : (A ++ u :: B).take (Q.length - 1 - k + 1) = A ++ [u] := by
      rw [List.take_append, List.take_of_length_le (by omega), hAlen]
      simp
    rw [hdrop, htake]
    refine Prod.ext ?_ ?_
    · show (p.drop i).reverse ++ (p.take i).reverse = P
      rw [← List.reverse_append, List.take_append_drop, hp, List.reverse_reverse]
    · show (Q.take (k + 1)).dropLast ++ (A ++ [u]).reverse = Q
      rw [List.dropLast_eq_take, List.take_take, List.reverse_append, hAdef, List.reverse_reverse]
      simp only [List.length_take, List.reverse_singleton, List.singleton_append]
      rw [← hQd, show min (min (k + 1) Q.length - 1) (k + 1) = k by omega,
        List.take_append_drop]

/-- **The first-meeting decomposition.** Pairs `P : x ⇝ w` (length `≤ a`), `Q : z ⇝ w`
(length `≤ b`) are bounded by trunks `T : x ⇝ z` (length `≤ a + b`) with a cut at distance
`c ≤ b` from `z` and two tails from the cut to `w`. -/
theorem meet_le (a b : ℕ) (x z w : V) :
    ∑ PQ ∈ (SP G ×ˢ SP G).filter (srcCond a b x z w), wt d PQ.1 * wt d PQ.2 ≤
      ∑ T ∈ SP G, if T.length - 1 ≤ a + b ∧ T.getLast? = some x ∧ T.head? = some z then
        wt d T * ∑ c ∈ range (b + 1),
          (if c < T.length then green G d (T.getD c x) w ^ 2 else 0)
      else 0 := by
  calc ∑ PQ ∈ (SP G ×ˢ SP G).filter (srcCond a b x z w), wt d PQ.1 * wt d PQ.2
      ≤ ∑ e ∈ ((SP G ×ˢ range (b + 1)) ×ˢ (SP G ×ˢ SP G)).filter (tgtCond a b x z w),
          wt d e.1.1 * (wt d e.2.1 * wt d e.2.2) := by
        refine sum_le_sum_of_injOn' (meetMap x) ?_ ?_ ?_ ?_
        · intro PQ hPQ PQ' hPQ' heq
          rw [coe_filter] at hPQ hPQ'
          simp only [Set.mem_ofPred_eq, mem_product] at hPQ hPQ'
          have h1 := (meetMap_spec (d := d) hPQ.1.1 hPQ.1.2 hPQ.2).2.2.2
          have h2 := (meetMap_spec (d := d) hPQ'.1.1 hPQ'.1.2 hPQ'.2).2.2.2
          have h1' : meetInv (meetMap x PQ) = PQ := h1
          have h2' : meetInv (meetMap x PQ') = PQ' := h2
          rw [← h1', ← h2', heq]
        · intro PQ hPQ
          rw [mem_filter, mem_product] at hPQ
          obtain ⟨⟨h1, h2, h3, h4⟩, h5, -, -⟩ := meetMap_spec (d := d) hPQ.1.1 hPQ.1.2 hPQ.2
          exact mem_filter.2 ⟨mem_product.2 ⟨mem_product.2 ⟨h1, h2⟩, mem_product.2 ⟨h3, h4⟩⟩, h5⟩
        · intro PQ hPQ
          rw [mem_filter, mem_product] at hPQ
          exact (meetMap_spec (d := d) hPQ.1.1 hPQ.1.2 hPQ.2).2.2.1.le
        · intro e _
          exact mul_nonneg (wt_nonneg _ _) (mul_nonneg (wt_nonneg _ _) (wt_nonneg _ _))
    _ = _ := by
        rw [sum_filter, sum_product, sum_product]
        refine sum_congr rfl fun T _ => ?_
        by_cases hT : T.length - 1 ≤ a + b ∧ T.getLast? = some x ∧ T.head? = some z
        · rw [if_pos hT, mul_sum]
          refine sum_congr rfl fun c _ => ?_
          rw [sum_product]
          by_cases hc : c < T.length
          · rw [if_pos hc]
            set u := T.getD c x
            have hterm : ∀ t1 t2 : List V,
                (if tgtCond a b x z w ((T, c), (t1, t2)) then
                  wt d ((T, c), (t1, t2)).1.1 * (wt d ((T, c), (t1, t2)).2.1 *
                    wt d ((T, c), (t1, t2)).2.2) else 0) =
                wt d T * ((if t1.getLast? = some u ∧ t1.head? = some w then wt d t1 else 0) *
                  (if t2.getLast? = some u ∧ t2.head? = some w then wt d t2 else 0)) := by
              intro t1 t2
              dsimp only [tgtCond]
              rw [ite_zero_mul_ite_zero, mul_ite, mul_zero]
              exact if_congr (by tauto) rfl rfl
            rw [sum_congr rfl fun t1 _ => sum_congr rfl fun t2 _ => hterm t1 t2]
            have hG := green_eq_sum_SP (G := G) (d := d) u w
            rw [sq, hG, sum_mul_sum, mul_sum]
            exact sum_congr rfl fun t1 _ => by rw [mul_sum]
          · rw [if_neg hc, mul_zero]
            refine sum_eq_zero fun t1 _ => sum_eq_zero fun t2 _ => if_neg ?_
            simp only [tgtCond]; tauto
        · rw [if_neg hT]
          refine sum_eq_zero fun c _ => sum_eq_zero fun t _ => if_neg ?_
          simp only [tgtCond]; tauto

end CriticalCounting.HardCore.Geometry
