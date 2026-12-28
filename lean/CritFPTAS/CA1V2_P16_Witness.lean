import CritFPTAS.CA1V2I
import CritFPTAS.SCB25Final

/-!
# P16. Permanent signatures and the scalar form of B25

A set of permanent departures has a canonical W9 list, with a span for
each departure. The span starts at the right end of the corresponding
enlargement, so no earlier site can be its witness. This works without
a spacing condition on the permanent set.

After the two copies have been contracted, a single coefficient may
carry the resulting square. Its only priority set is empty, and all
the component charges have already been paid in the square bound.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.Witness
open Finset AH SCB25 SC.Words
set_option maxHeartbeats 500000
variable {d m t : ℕ}

section Witness
variable (g : ℕ) (P : Finset ℕ)

def span (j : ℕ) := (j+g,j+g)

lemma in_span {j : ℕ} (hj : j ∈ P) : j ∈ P.filter (InEnl g (span g j)) :=
  mem_filter.mpr ⟨hj,le_rfl,by simp only [span]; omega⟩

lemma least {j : ℕ} (hj : j ∈ P) : witOf g P (span g j) = some j := by
  let H := P.filter (InEnl g (span g j))
  have hH : H.Nonempty := ⟨j,in_span g P hj⟩
  rw [witOf,dif_pos hH]
  refine congrArg some (le_antisymm (min'_le H _ (in_span g P hj)) ?_)
  have h := (mem_filter.mp (min'_mem H hH)).2.1
  exact Nat.le_of_add_le_add_right h

lemma code (D : Finset ℕ) (hD : D ⊆ P) : D.sort ∈ witnessLists g P D.card := by
  refine ⟨D.sort.map (span g), by simp,?_,?_,?_⟩
  · rw [List.pairwise_map]
    exact (D.pairwise_sort (· ≤ ·)).imp (fun h =>
      ⟨Nat.add_le_add_right h _,Nat.add_le_add_right h _⟩)
  · intro s hs
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hs
    exact ⟨j,in_span g P (hD ((mem_sort _).mp hj))⟩
  · suffices ∀ l : List ℕ, (∀ j ∈ l, j ∈ P) →
        l = (l.map (span g)).filterMap (witOf g P) from
      this _ (fun j hj => hD ((mem_sort _).mp hj))
    intro l
    induction l with
    | nil => exact fun _ => rfl
    | cons j l ih =>
      intro hl
      simp only [List.map_cons,List.filterMap_cons,least g P (hl j (by simp))]
      exact congrArg (List.cons j) (ih fun i hi => hl i (List.mem_cons_of_mem _ hi))

abbrev Sig := ↥P.powerset

def wt (B r : ℝ) (D : Sig P) := B^(1 + D.val.card) * r^D.val.card

lemma price {B r : ℝ} (hB : 0 < B) (hr : 0 < r) (D : Sig P) :
    0 < wt P B r D := by unfold wt; positivity

lemma strat (c : ℕ) (hc : 1 ≤ c) {B r : ℝ} (hB : 0 ≤ B) (hr : 0 ≤ r) :
    ∀ k s, ∑ D ∈ univ.filter (fun D : Sig P => D.val.card = k ∧ D.val.card = s),
      wt P B r D ≤ B ^ (1 + k) * r ^ k * ((witnessLists g P s).ncard : ℝ) := by
  refine w9_inst (fun {_} => w9_witness) hB hr c g P (wt P B r)
    (fun D => D.val.card) (fun D => D.val.card) (fun D => D.val.sort)
    (fun _ => le_rfl) (fun D => ?_) (fun D => code g P D.val (mem_powerset.mp D.property)) ?_
  · exact (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ hc)
  · intro D D' _ _ he
    exact Subtype.ext (by simpa using congrArg List.toFinset he)

end Witness

section Contracted

-- The component system is the empty system of ConcreteCA1S2KBDN_pin.
-- Here there is one list after contraction, with inverse weight two.
def contracted (d m t : ℕ) (b : ℂ) : DecModel d m t where
  Lst := Unit
  T := fun _ => ∅
  f := fun _ _ _ => 0
  cL := fun _ => b
  wL := fun _ => 1/2
  Name := Empty
  Row := Empty
  Wrd := Empty
  SetId := Empty
  Comp := Empty
  reqSys :=
    { A := ⟨id, id, id, id, Empty.elim, Empty.elim⟩
      N := { J := id
             J_invol := fun i => nomatch i
             J_ne := fun i => nomatch i
             isP := Empty.elim
             nWord := id
             nCopy := Empty.elim
             J_O := fun i => nomatch i
             J_P := fun i => nomatch i }
      nm := Empty.elim
      nm_word := fun i => nomatch i
      nm_copy := fun i => nomatch i
      shape := Empty.elim
      rows := Empty.elim
      w := Empty.elim
      w_nonneg := fun i => nomatch i
      root_mem := fun i => nomatch i
      unhit_rows := fun i => nomatch i
      two_edges := fun i => nomatch i
      rows_conn := fun i => nomatch i }
  listToP := fun _ => ∅
  listToP_inj := fun _ _ _ => Subsingleton.elim _ _

lemma eval (b : ℂ) (ρ : Fin t → Fin m) : (contracted d m t b).Zdec ρ = b := by
  change (∑ _ : Unit, b * SCCube.chi (∅ : Finset (Fin t)) (fun _ _ => 0) ρ) = b
  simp [SCCube.chi]

lemma edge (b : ℂ) : (contracted d m t b).reqSys.A.CopyEdge := fun i => nomatch i

lemma ties (b : ℂ) {a E : ℝ} (ha : 0 < a) (ha' : a ≤ 1/2) (hE : 1 ≤ E) :
    TiesPerTypeIface (contracted d m t b).reqSys a E 0 := by
  have he := zero_le_one.trans hE
  have hz : (univ : Finset (contracted d m t b).Comp) = ∅ := by ext i; cases i
  have hn : (univ : Finset (contracted d m t b).Name) = ∅ := by ext i; cases i
  refine ⟨ha,ha',hE,le_rfl,?_,?_,?_,?_,fun i => nomatch i⟩
  all_goals simp only [SCCube.TieData.class1Mass,hz,hn,filter_empty,sum_empty,
    Real.sqrt_zero,mul_zero,le_refl,implies_true] <;> positivity

lemma p4 (Q : Quadrature d m) (w : Word d t) (b : ℂ) {l χ E : ℝ}
    (hb : ‖b‖ ^ 2 ≤ 2 * Real.exp (2 * l + 2 * χ * E)) :
    (contracted d m t b).P4Hyps Q w l χ E := by
  refine ⟨⟨fun _ => by change (0:ℝ) < 1/2; norm_num,?_⟩,
    fun _ j hj => (notMem_empty j hj).elim,fun _ _ _ => by simp [contracted],?_⟩
  · intro T
    change (∑ _ : Unit with (∅ : Finset (Fin t)) = T, ((1:ℝ)/2)⁻¹) ≤ 2
    by_cases ht : T = ∅
    · subst T; norm_num
    · norm_num [Ne.symm ht]
  · intro i
    have hz : (univ : Finset (contracted d m t b).Comp) = ∅ := by ext i; cases i
    have he : (contracted d m t b).listToP i = ∅ := rfl
    simp only [Xf,Xt,hz,powerset_empty,Finset.sum_filter,sum_singleton]
    rw [he]
    simp [AdmCopy,plist,selNames]
    change 1/2 * ‖b‖ ^ 2 ≤ Real.exp (2*l + 2*χ*E)
    linarith only [hb]

end Contracted
end CritFPTAS.CA1V2J.P16.Witness
end
