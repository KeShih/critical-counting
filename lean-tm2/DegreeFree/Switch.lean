import DegreeFree.Replica
import Mathlib.Data.Finset.Card

/-!
A switching bound for adding an entire star to an isolated vertex.
The two replicas agree along D. Remove the spokes whose far ends are
connected to y in D, moving the exposed two-point character to the other
copy. After the last such removal a simultaneous component flip cancels
the remaining numerator.
-/

open Finset
namespace CriticalCounting.Threshold.Spin
noncomputable section

variable {V E : Type}

def Linked (D : Finset E) (edge : E → V × V) (y z : V) : Prop :=
  ∀ ξ : Config V, ConstantOn D edge ξ → ξ y = ξ z

def Isolated (A : Finset E) (edge : E → V × V) (v : V) : Prop :=
  ∀ e ∈ A, (edge e).1 ≠ v ∧ (edge e).2 ≠ v

def Spokes (U : Finset E) (edge : E → V × V) (v : V) (z : E → V) : Prop :=
  ∀ e ∈ U, pair (edge e) = pair (v,z e)

variable [Fintype V] [DecidableEq V]

def addStar (B : Kernel V) (U : Finset E) (edge : E → V × V) (t : E → ℝ) : Kernel V :=
  fun x y => weight U edge t x * B x y

theorem star_insert [DecidableEq E] (B : Kernel V) (U : Finset E) (edge : E → V × V)
    (t : E → ℝ) {e : E} (he : e ∉ U) (f g : Config V → ℝ) :
    moment₂ (addStar B (insert e U) edge t) f g = moment₂ (addStar B U edge t) f g +
      t e * moment₂ (addStar B U edge t) (fun x => f x * pair (edge e) x) g := by
  simp only [moment₂, addStar, weight, prod_insert he, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  ring

theorem Positive.star {B : Kernel V} (h : Positive B) (U : Finset E) (edge : E → V × V)
    (t : E → ℝ) (ht : ∀ e ∈ U, 0 ≤ t e) : Positive (addStar B U edge t) := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    have he : addStar B ∅ edge t = B := by funext x y; simp [addStar, weight]
    rwa [he]
  | @insert e U he ih =>
    have hi := ih (fun a ha => ht _ (mem_insert_of_mem ha))
    intro f g hf hg
    rw [star_insert _ _ _ _ he]
    exact add_nonneg (hi _ _ hf hg)
      (mul_nonneg (ht _ (mem_insert_self _ _)) (hi _ _ (hf.mul (pair_char _)) hg))

theorem star_erase_le [DecidableEq E] {B : Kernel V} (h : Positive B)
    (U : Finset E) (edge : E → V × V) (t : E → ℝ) (ht : ∀ e ∈ U, 0 ≤ t e)
    {e : E} (he : e ∈ U) {f g : Config V → ℝ} (hf : Character f) (hg : Character g) :
    moment₂ (addStar B (U.erase e) edge t) f g ≤ moment₂ (addStar B U edge t) f g := by
  have hi := star_insert B (U.erase e) edge t (notMem_erase e U) f g
  rw [insert_erase he] at hi
  rw [hi]
  exact le_add_of_nonneg_right (mul_nonneg (ht _ he)
    (h.star _ _ _ (fun a ha => ht _ (mem_of_mem_erase ha)) _ _ (hf.mul (pair_char _)) hg))

theorem Layer.switch {B : Kernel V} {D : Finset E} {edge : E → V × V}
    (h : Layer B D edge) {y z : V} (hz : Linked D edge y z)
    (U : Finset E) (t : E → ℝ) :
    moment₂ (addStar B U edge t) (pair (y,z)) unitChar =
      moment₂ (addStar B U edge t) unitChar (pair (y,z)) := by
  unfold moment₂ addStar
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro w _
  by_cases hb : B x w = 0
  · simp [hb]
  have he := pair_eq_one (a := (y,z)) (hz _ (h.support x w hb))
  rw [(pair_char _).1] at he
  have heq : pair (y,z) x = pair (y,z) w := by
    rcases (pair_char (y,z)).2 x with hx|hx <;> rw [hx] at he ⊢ <;> linarith
  simp [heq, unitChar]

theorem Layer.cancel {B : Kernel V} {D : Finset E} {edge : E → V × V}
    (h : Layer B D edge) {v y : V} (hv : Isolated D edge v) (hvy : v ≠ y)
    {U : Finset E} (t : E → ℝ) {z : E → V} (hu : Spokes U edge v z)
    (hn : ∀ e ∈ U, ¬Linked D edge y (z e)) :
    moment₂ (addStar B U edge t) (pair (v,y)) unitChar = 0 := by
  classical
  let ξ : Config V := fun x => decide (Linked D edge y x)
  have hξ : ConstantOn D edge ξ := by
    intro a ha
    have he : Linked D edge y (edge a).1 ↔ Linked D edge y (edge a).2 :=
      ⟨fun hh w hw => (hh w hw).trans (hw a ha),
       fun hh w hw => (hh w hw).trans (hw a ha).symm⟩
    simp [ξ,he]
  have hy : ξ y = true := by
    have hz : Linked D edge y y := fun _ _ => rfl
    simp [ξ,hz]
  have hv' : ξ v = false := by
    have hn' : ¬Linked D edge y v := by
      intro hc
      have contra := hc (fun x => decide (x = v)) (by
        intro e he
        simp [(hv e he).1, (hv e he).2])
      simp [Ne.symm hvy] at contra
    simp [ξ,hn']
  have hwt (x : Config V) : weight U edge t (translate ξ x) = weight U edge t x := by
    apply prod_congr rfl
    intro e he
    have hz : ξ (z e) = false := by simp [ξ,hn e he]
    rw [hu e he, (pair_char _).1, pair_eq_one (x := ξ) (a := (v,z e)) (hv'.trans hz.symm),
      one_mul]
  let f := fun x w : Config V => pair (v,y) x * unitChar w * addStar B U edge t x w
  have hflip (x w : Config V) : f (translate ξ x) (translate ξ w) = -f x w := by
    unfold f addStar
    rw [hwt, h.invariant ξ hξ, (pair_char _).1,
      pair_flip (a := (v,y)) (x := ξ) (by simp [hv',hy])]
    simp [unitChar]
  have hs : (∑ x, ∑ w, f (translate ξ x) (translate ξ w)) = ∑ x, ∑ w, f x w := by
    simp_rw [fun x => Equiv.sum_comp (translate ξ) (f x)]
    exact Equiv.sum_comp (translate ξ) (fun x => ∑ w, f x w)
  simp_rw [hflip, sum_neg_distrib] at hs
  change (∑ x, ∑ w, f x w) = 0
  linarith

theorem Layer.star_bound {B : Kernel V} {D : Finset E} {edge : E → V × V}
    (h : Layer B D edge) {v y : V} (hv : Isolated D edge v) (hvy : v ≠ y)
    {U : Finset E} (t : E → ℝ) {z : E → V} (hu : Spokes U edge v z)
    (ht : ∀ e ∈ U, 0 ≤ t e) :
    moment₂ (addStar B U edge t) (pair (v,y)) unitChar ≤
      ∑ e ∈ U, t e * moment₂ (addStar B U edge t) unitChar (pair (y,z e)) := by
  classical
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases hn : ∀ e ∈ U, ¬Linked D edge y (z e)
    · rw [h.cancel hv hvy t hu hn]
      exact sum_nonneg fun e he => mul_nonneg (ht _ he)
        (h.pos.star _ _ _ ht _ _ unit_char (pair_char _))
    push Not at hn
    obtain ⟨e,he,hz⟩ := hn
    have hprev := ih (U.erase e) (erase_ssubset he)
      (fun a ha => hu a (mem_of_mem_erase ha)) (fun a ha => ht a (mem_of_mem_erase ha))
    have hi := star_insert B (U.erase e) edge t (notMem_erase e U) (pair (v,y)) unitChar
    rw [insert_erase he, hu e he,
      show (fun x => pair (v,y) x * pair (v,z e) x) = pair (y,z e) from
        funext (fun x => by rw [mul_comm, cancel_spin]),
      h.switch hz] at hi
    rw [hi, ← sum_erase_add _ _ he]
    have mono (a : E) (ha : a ∈ U) := mul_le_mul_of_nonneg_left
      (star_erase_le h.pos U edge t ht he unit_char (pair_char (y,z a))) (ht a ha)
    exact add_le_add (hprev.trans (sum_le_sum (fun a ha => mono _ (mem_of_mem_erase ha))))
      (mono e he)

end
end CriticalCounting.Threshold.Spin
