import CriticalCounting.HardCore.Params
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Powerset

/-!
# The hard-core partition function, occupation angles and the slot recursion

Paper, §2: "At a live history the angle `Y = arsinh √(occupation odds)` satisfies `Y = F(y)` ...
where `y_i` is the next angle, zero on failure. This follows by factoring the joint vacancy
probability of the neighbors in the graph without the pivot."  Appendix D ("Angular loss"):
"At a deleted site the angle is zero. At a live site of occupancy `p` it is `Y = arctanh √p`
... The occupation odds equal `λ` times the joint vacancy probability of the neighbors after
deleting the pivot. Factoring this probability in slot order gives the directed update
`F(y) = arsinh(√λ ∏ sech y_i)`: each descent deletes the pivot and all earlier physical
neighbors."  §2 (end): "Delete vertices successively, multiplying `1 + λ ∏_i sech² Y_i` at
each deletion, with the vertex and earlier neighbors vacant for the directed calls."

We work with a finite simple graph `G` on `V` and an alive vertex set `S : Finset V` (the
residual graph is the induced subgraph `G[S]`; deleting a vertex is `S.erase v`).

* `hcZ G lam S = Σ_{I ⊆ S independent} lam^|I|` (`IsIndep` agrees with Mathlib's
  `SimpleGraph.IsIndepSet`, see `isIndep_iff`).
* `hcZ_rec`: `Z(S) = Z(S − v) + λ Z(S − N[v])`.
* `hcAngle G lam S v` is `arsinh √(odds)` for `v ∈ S` and `0` for a deleted `v`;
  `cosh_sq_hcAngle`: `cosh² Y_v = Z(S)/Z(S − v)`; `tanh_sq_hcAngle`: `tanh² Y_v` is the
  occupation probability of `v`.
* `hcZ_sdiff_eq` (slot telescoping) and the main identity `hcAngle_eq_angF`: for **any** list `l`
  enumerating the neighbours of `v` alive in `S − v` (in any order, `l.length ≤ k`),
  `Y_v(S) = F_k(y)` where `y_i` is the angle of the `i`-th listed neighbour in the graph with
  `v` and the earlier listed neighbours deleted, and `y_i = 0` for the padding slots.
* `hcZ_eq_prod_cosh_sq` and `cosh_sq_hcAngle_eq`: the deletion telescoping
  `Z(S) = ∏_k cosh² Y_k` along any elimination order, with
  `cosh² Y = 1 + λ ∏ sech² y_i` at each step.
* `card_alive_nbrs_le`: if `deg v ≤ d + 1` and some neighbour of `v` is already deleted, at
  most `d` neighbours are alive (the "`d` ordered nonreverse slots").
-/

noncomputable section

namespace CriticalCounting

open Finset Real

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `I` is an independent set of `G`. -/
def IsIndep (I : Finset V) : Prop := ∀ u ∈ I, ∀ w ∈ I, ¬ G.Adj u w

instance : DecidablePred (IsIndep G) := fun I => by unfold IsIndep; infer_instance

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma isIndep_iff (I : Finset V) : IsIndep G I ↔ G.IsIndepSet (I : Set V) := by
  rw [SimpleGraph.isIndepSet_iff]
  constructor
  · intro h u hu w hw _; exact h u hu w hw
  · intro h u hu w hw
    by_cases huw : u = w
    · subst huw; exact G.loopless.irrefl u
    · exact h hu hw huw

/-- The hard-core partition function of the induced subgraph `G[S]` at activity `lam`. -/
def hcZ (lam : ℝ) (S : Finset V) : ℝ :=
  ∑ I ∈ S.powerset.filter (IsIndep G), lam ^ I.card

/-- Closed-neighbourhood deletion `S − N[v]`. -/
def delNbhd (S : Finset V) (v : V) : Finset V := S \ insert v (G.neighborFinset v)

variable {G}

lemma hcZ_empty (lam : ℝ) : hcZ G lam ∅ = 1 := by
  simp [hcZ, Finset.filter_singleton, IsIndep]

lemma one_le_hcZ {lam : ℝ} (hlam : 0 ≤ lam) (S : Finset V) : 1 ≤ hcZ G lam S := by
  unfold hcZ
  have hmem : (∅ : Finset V) ∈ S.powerset.filter (IsIndep G) := by
    simp [IsIndep]
  calc (1 : ℝ) = lam ^ (∅ : Finset V).card := by simp
    _ ≤ _ := Finset.single_le_sum (f := fun I : Finset V => lam ^ I.card)
          (fun I _ => pow_nonneg hlam _) hmem

lemma hcZ_pos {lam : ℝ} (hlam : 0 ≤ lam) (S : Finset V) : 0 < hcZ G lam S :=
  lt_of_lt_of_le one_pos (one_le_hcZ hlam S)

/-- **Hard-core recursion** `Z(S) = Z(S − v) + λ Z(S − N[v])` for `v ∈ S`. -/
theorem hcZ_rec (lam : ℝ) {S : Finset V} {v : V} (hv : v ∈ S) :
    hcZ G lam S = hcZ G lam (S.erase v) + lam * hcZ G lam (delNbhd G S v) := by
  unfold hcZ
  rw [← Finset.sum_filter_add_sum_filter_not (S.powerset.filter (IsIndep G)) (fun I => v ∈ I),
    add_comm]
  congr 1
  · -- sets avoiding v
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext I
    simp only [mem_filter, mem_powerset]
    constructor
    · rintro ⟨⟨hIS, hI⟩, hvI⟩
      refine ⟨fun x hx => mem_erase.mpr ⟨fun h => hvI (h ▸ hx), hIS hx⟩, hI⟩
    · rintro ⟨hIS, hI⟩
      refine ⟨⟨fun x hx => (mem_erase.mp (hIS hx)).2, hI⟩, fun h => ?_⟩
      exact (mem_erase.mp (hIS h)).1 rfl
  · -- sets containing v ↔ independent subsets of S − N[v]
    rw [Finset.mul_sum]
    refine Finset.sum_nbij' (fun I => I.erase v) (fun J => insert v J) ?_ ?_ ?_ ?_ ?_
    · intro I hI
      simp only [mem_filter, mem_powerset] at hI ⊢
      obtain ⟨⟨hIS, hI⟩, hvI⟩ := hI
      refine ⟨fun x hx => ?_, fun a ha b hb => hI a (mem_of_mem_erase ha) b (mem_of_mem_erase hb)⟩
      obtain ⟨hxv, hxI⟩ := mem_erase.mp hx
      simp only [delNbhd, mem_sdiff, mem_insert, SimpleGraph.mem_neighborFinset, not_or]
      exact ⟨hIS hxI, hxv, hI v hvI x hxI⟩
    · intro J hJ
      simp only [mem_filter, mem_powerset] at hJ ⊢
      obtain ⟨hJS, hJ⟩ := hJ
      have hJS' : ∀ x ∈ J, x ∈ S ∧ x ≠ v ∧ ¬ G.Adj v x := by
        intro x hx
        have := hJS hx
        simp only [delNbhd, mem_sdiff, mem_insert, SimpleGraph.mem_neighborFinset,
          not_or] at this
        exact ⟨this.1, this.2.1, this.2.2⟩
      refine ⟨⟨fun x hx => ?_, ?_⟩, mem_insert_self v J⟩
      · rcases mem_insert.mp hx with rfl | hx
        · exact hv
        · exact (hJS' x hx).1
      · intro a ha b hb
        rcases mem_insert.mp ha with hav | ha' <;> rcases mem_insert.mp hb with hbv | hb'
        · rw [hav, hbv]; exact G.loopless.irrefl _
        · rw [hav]; exact (hJS' b hb').2.2
        · rw [hbv]; exact fun h => (hJS' a ha').2.2 h.symm
        · exact hJ a ha' b hb'
    · intro I hI
      simp only [mem_filter] at hI
      exact insert_erase hI.2
    · intro J hJ
      simp only [mem_filter, mem_powerset] at hJ
      apply erase_insert
      intro hvJ
      have := hJ.1 hvJ
      simp [delNbhd] at this
    · intro I hI
      simp only [mem_filter] at hI
      rw [← card_erase_add_one hI.2, pow_succ']

/-- Occupation odds of `v` in `G[S]`: `λ Z(S − N[v]) / Z(S − v)`. -/
def hcOdds (lam : ℝ) (S : Finset V) (v : V) : ℝ :=
  lam * hcZ G lam (delNbhd G S v) / hcZ G lam (S.erase v)

variable (G) in
/-- Occupation angle: `arsinh √(odds)` at an alive site, `0` at a deleted site. -/
def hcAngle (lam : ℝ) (S : Finset V) (v : V) : ℝ :=
  if v ∈ S then arsinh √(hcOdds (G := G) lam S v) else 0

lemma hcOdds_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (S : Finset V) (v : V) :
    0 ≤ hcOdds (G := G) lam S v :=
  div_nonneg (mul_nonneg hlam (hcZ_pos hlam _).le) (hcZ_pos hlam _).le

lemma sinh_sq_hcAngle {lam : ℝ} (hlam : 0 ≤ lam) {S : Finset V} {v : V} (hv : v ∈ S) :
    sinh (hcAngle G lam S v) ^ 2 = hcOdds (G := G) lam S v := by
  simp only [hcAngle, hv, if_true, sinh_arsinh]
  exact sq_sqrt (hcOdds_nonneg hlam S v)

/-- `cosh² Y_v = Z(S) / Z(S − v)`, for alive and deleted `v` alike. -/
theorem cosh_sq_hcAngle {lam : ℝ} (hlam : 0 ≤ lam) (S : Finset V) (v : V) :
    cosh (hcAngle G lam S v) ^ 2 = hcZ G lam S / hcZ G lam (S.erase v) := by
  have hpos := hcZ_pos (G := G) hlam (S.erase v)
  by_cases hv : v ∈ S
  · rw [cosh_sq, sinh_sq_hcAngle hlam hv, hcZ_rec lam hv, hcOdds]
    field_simp
    ring
  · rw [erase_eq_of_notMem hv, div_self (hcZ_pos hlam S).ne']
    simp [hcAngle, hv]

/-- Vacancy probability: `sech² Y_v = Z(S − v) / Z(S)`. -/
theorem sech_sq_hcAngle {lam : ℝ} (hlam : 0 ≤ lam) (S : Finset V) (v : V) :
    ((cosh (hcAngle G lam S v))⁻¹) ^ 2 = hcZ G lam (S.erase v) / hcZ G lam S := by
  rw [inv_pow, cosh_sq_hcAngle hlam, inv_div]

/-- Occupation probability: `tanh² Y_v = λ Z(S − N[v]) / Z(S)` (paper: `Y = arctanh √p`). -/
theorem tanh_sq_hcAngle {lam : ℝ} (hlam : 0 ≤ lam) {S : Finset V} {v : V} (hv : v ∈ S) :
    tanh (hcAngle G lam S v) ^ 2 = lam * hcZ G lam (delNbhd G S v) / hcZ G lam S := by
  have h1 := hcZ_pos (G := G) hlam (S.erase v)
  have h2 := hcZ_pos (G := G) hlam S
  rw [tanh_eq_sinh_div_cosh, div_pow, sinh_sq_hcAngle hlam hv, cosh_sq_hcAngle hlam, hcOdds]
  field_simp

/-! ### Slot order: angles of successively deleted neighbours -/

variable (G) in
/-- The angles met along a list of slots: the `i`-th entry is the angle of `l[i]` in the graph
where the earlier listed vertices have been deleted. -/
def slotAngles (lam : ℝ) : Finset V → List V → List ℝ
  | _, [] => []
  | T, u :: l => hcAngle G lam T u :: slotAngles lam (T.erase u) l

lemma length_slotAngles (lam : ℝ) (T : Finset V) (l : List V) :
    (slotAngles G lam T l).length = l.length := by
  induction l generalizing T with
  | nil => rfl
  | cons u l ih => simp [slotAngles, ih]

omit [Fintype V] in
lemma sdiff_cons (T : Finset V) (u : V) (l : List V) :
    T \ (u :: l).toFinset = (T.erase u) \ l.toFinset := by
  ext x; simp only [mem_sdiff, List.mem_toFinset, List.mem_cons, mem_erase, not_or]; tauto

/-- **Slot telescoping**: `Z(T − l) = Z(T) ∏_{i} sech² y_i` with `y` the slot angles. -/
theorem hcZ_sdiff_eq {lam : ℝ} (hlam : 0 ≤ lam) (T : Finset V) (l : List V) :
    hcZ G lam (T \ l.toFinset)
      = hcZ G lam T * ((slotAngles G lam T l).map (fun y => ((cosh y)⁻¹) ^ 2)).prod := by
  induction l generalizing T with
  | nil => simp [slotAngles]
  | cons u l ih =>
    rw [sdiff_cons, ih, slotAngles, List.map_cons, List.prod_cons, sech_sq_hcAngle hlam]
    have := hcZ_pos (G := G) hlam T
    field_simp

/-- A product over `Fin k` of `sech` of a zero-padded list equals the product over the list. -/
lemma prod_fin_sech_getD (ys : List ℝ) {k : ℕ} (hk : ys.length ≤ k) :
    ∏ i : Fin k, (cosh (ys.getD i 0))⁻¹ = (ys.map (fun y => (cosh y)⁻¹)).prod := by
  induction ys generalizing k with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
    rw [Fin.prod_univ_succ]
    simp only [Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ,
      List.map_cons, List.prod_cons]
    rw [ih (by simp at hk; omega)]

/-- **The directed angular recursion `Y = F(y)`** (paper §2 and Appendix D).
Let `v ∈ S` and let `l` list (in any order) the neighbours of `v` alive in `S − v`, possibly
with additional already-deleted vertices, so that `(S − v) − l = S − N[v]`.  If `l` has at most
`k` entries, then the angle of `v` is `F_k` applied to the slot angles of `l` computed in the
graph without `v` (and without the earlier listed neighbours), padded by `0`. -/
theorem hcAngle_eq_angF {lam : ℝ} (hlam : 0 ≤ lam) {S : Finset V} {v : V} (hv : v ∈ S)
    (l : List V) (hl : (S.erase v) \ l.toFinset = delNbhd G S v) {k : ℕ} (hk : l.length ≤ k) :
    hcAngle G lam S v
      = angF lam (fun i : Fin k => (slotAngles G lam (S.erase v) l).getD i 0) := by
  have hlen : (slotAngles G lam (S.erase v) l).length ≤ k := by
    rw [length_slotAngles]; exact hk
  unfold angF
  rw [prod_fin_sech_getD _ hlen]
  simp only [hcAngle, hv, if_true]
  congr 1
  set P := ((slotAngles G lam (S.erase v) l).map (fun y => (cosh y)⁻¹)).prod with hP
  have hP0 : 0 ≤ P := by
    rw [hP]; apply List.prod_nonneg
    intro x hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact (inv_pos.mpr (cosh_pos y)).le
  have hsq : ((slotAngles G lam (S.erase v) l).map (fun y => ((cosh y)⁻¹) ^ 2)).prod = P ^ 2 := by
    rw [hP]
    generalize slotAngles G lam (S.erase v) l = ys
    induction ys with
    | nil => simp
    | cons y ys ih => simp only [List.map_cons, List.prod_cons, ih, mul_pow]
  have hodds : hcOdds (G := G) lam S v = lam * P ^ 2 := by
    rw [hcOdds, ← hl, hcZ_sdiff_eq hlam, hsq]
    have := hcZ_pos (G := G) hlam (S.erase v)
    field_simp
  rw [hodds, sqrt_mul hlam, sqrt_sq hP0]

/-- The canonical slot list: the alive neighbours of `v`, in an arbitrary fixed order. -/
def aliveNbrs (S : Finset V) (v : V) : List V := ((S.erase v) ∩ G.neighborFinset v).toList

lemma sdiff_aliveNbrs (S : Finset V) (v : V) :
    (S.erase v) \ (aliveNbrs (G := G) S v).toFinset = delNbhd G S v := by
  ext x
  simp only [aliveNbrs, toList_toFinset, mem_sdiff, mem_erase, mem_inter,
    SimpleGraph.mem_neighborFinset, delNbhd, mem_insert]
  tauto

/-- In the directed setting the incoming predecessor `w` of `v` is already deleted; then at most
`d = Δ − 1` neighbours of `v` are alive. -/
theorem card_alive_nbrs_le {S : Finset V} {v w : V} {d : ℕ} (hdeg : G.degree v ≤ d + 1)
    (hw : G.Adj v w) (hwS : w ∉ S) :
    (aliveNbrs (G := G) S v).length ≤ d := by
  rw [aliveNbrs, length_toList]
  have hsub : (S.erase v) ∩ G.neighborFinset v ⊆ (G.neighborFinset v).erase w := by
    intro x hx
    obtain ⟨hxS, hxN⟩ := mem_inter.mp hx
    refine mem_erase.mpr ⟨fun h => hwS (h ▸ (mem_erase.mp hxS).2), hxN⟩
  have := card_le_card hsub
  rw [card_erase_of_mem ((G.mem_neighborFinset v w).mpr hw), G.card_neighborFinset_eq_degree]
    at this
  omega

/-! ### Deletion telescoping -/

/-- **Deletion telescoping**: along any list `l` covering `S`,
`Z(S) = ∏_k cosh² Y_k`, where `Y_k` is the angle of `l[k]` after deleting `l[0], …, l[k−1]`. -/
theorem hcZ_eq_prod_cosh_sq {lam : ℝ} (hlam : 0 ≤ lam) (S : Finset V) (l : List V)
    (hl : S ⊆ l.toFinset) :
    hcZ G lam S = ((slotAngles G lam S l).map (fun y => cosh y ^ 2)).prod := by
  have h := hcZ_sdiff_eq (G := G) hlam S l
  rw [sdiff_eq_empty_iff_subset.mpr hl, hcZ_empty] at h
  -- 1 = Z(S) ∏ sech², so Z(S) = ∏ cosh²
  have hprod : ((slotAngles G lam S l).map (fun y => cosh y ^ 2)).prod
      * ((slotAngles G lam S l).map (fun y => ((cosh y)⁻¹) ^ 2)).prod = 1 := by
    rw [← List.prod_map_mul]
    apply List.prod_eq_one
    intro x hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    have := (cosh_pos y).ne'
    field_simp
  have hS := hcZ_pos (G := G) hlam S
  calc hcZ G lam S
      = hcZ G lam S * (((slotAngles G lam S l).map (fun y => cosh y ^ 2)).prod
          * ((slotAngles G lam S l).map (fun y => ((cosh y)⁻¹) ^ 2)).prod) := by
        rw [hprod, mul_one]
    _ = ((slotAngles G lam S l).map (fun y => cosh y ^ 2)).prod
          * (hcZ G lam S * ((slotAngles G lam S l).map (fun y => ((cosh y)⁻¹) ^ 2)).prod) := by
        ring
    _ = _ := by rw [← h, mul_one]

/-- Each deletion factor is `cosh² Y = 1 + λ ∏_i sech² y_i` with `y` the slot angles of the
alive neighbours (paper: "multiplying `1 + λ ∏_i sech² Y_i` at each deletion"). -/
theorem cosh_sq_hcAngle_eq {lam : ℝ} (hlam : 0 ≤ lam) {S : Finset V} {v : V} (hv : v ∈ S) :
    cosh (hcAngle G lam S v) ^ 2
      = 1 + lam * ((slotAngles G lam (S.erase v) (aliveNbrs (G := G) S v)).map
          (fun y => ((cosh y)⁻¹) ^ 2)).prod := by
  rw [cosh_sq', sinh_sq_hcAngle hlam hv, hcOdds, ← sdiff_aliveNbrs (G := G) S v,
    hcZ_sdiff_eq hlam]
  have := hcZ_pos (G := G) hlam (S.erase v)
  field_simp

end CriticalCounting
