import CritFPTAS.CA1V2_P16_Copies
import CritFPTAS.CA1V2_P16_Witness

/-!
# P16. Fixed permanent sets in the two-copy estimate

The signature of an occurrence records the permanent sites carrying at
least one centered priority. Free powers are still indexed by the full
lists in Copies.Key. We retain all signs in each coefficient and all
pairs on which the Gram entry can be nonzero.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.Copies
open Finset AH AH.N.RD8S SCB25 ReadoutAsm CA2 ReplayScale Witness
open scoped ComplexConjugate
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
variable {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ}

section Surviving
variable (P : DirectedProblem V d) (Q : Quadrature d m) (w : Word d t)

/-- If one side has just one centered priority at a free site,
the other side needs at least one. -/
def Hits (k l : Key d t) : Prop :=
  ∀ j, (Fin.rev j).val ∉ permBare P w → ∀ v, k j = [v] → l j ≠ []

def Tied (k l : Key d t) := Hits P w k l ∧ Hits P w l k

lemma gram_tied (k l : Key d t) (h : gram P Q w k l ≠ 0) : Tied P w k l := by
  refine ⟨fun j hj v hv hn => h (gram_zero P Q w k l j hj v hv hn),?_⟩
  intro j hj v hv hn
  apply h
  rw [← gram_flip P Q w l k,gram_zero P Q w l k j hj v hv hn,map_zero]

open Classical in
def neighbours (K : Finset (Key d t)) (k : Key d t) :=
  K.filter (Tied P w k)

def paired (K : Finset (Key d t)) (b : Key d t → ℂ) : ℝ :=
  (∑ k ∈ K, ∑ l ∈ neighbours P w K k, b k * conj (b l) * gram P Q w k l).re

lemma paired_eq (K : Finset (Key d t)) (b : Key d t → ℂ) :
    energy P Q w K b = paired P Q w K b := by
  classical
  refine congrArg Complex.re (sum_congr rfl fun k _ => ?_)
  rw [neighbours,sum_filter]
  refine sum_congr rfl fun l _ => ?_
  by_cases h : Tied P w k l
  · rw [if_pos h]
  rw [if_neg h,show gram P Q w k l = 0 from
    by_contra fun hz => h (gram_tied P Q w k l hz),mul_zero]

/-- A positive bound after, and only after, summing the signed coefficients. -/
theorem paired_le (hd : 2 ≤ d) (K : Finset (Key d t)) (b : Key d t → ℂ) :
    paired P Q w K b ≤ ∑ k ∈ K, ‖b k‖ * ∑ l ∈ neighbours P w K k, ‖b l‖ := by
  refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_))
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun l _ => ?_)
  rw [norm_mul,norm_mul,Complex.norm_conj]
  exact mul_le_of_le_one_right (by positivity) (gram_bound P Q w hd k l)

end Surviving

section Slices
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t)
local notation "L₀" => (plan hd Q ε h)
local notation "H₀" => (D6.Sample L₀ p x)
local notation "A₀" => (D7.Cover L₀ p x)
local notation "P₀" => (permBare x.P w)
local notation "C₀" => (D8.placements L₀ p x w)
local notation "K₀" => (names hd Q ε h p x w)
local notation "J₀" => (jointValue hd Q ε h p x)
local notation "T₀" => (D0.tolerance hd ε h)
local notation "B₀" => (D0.base0 hd ε h)
local notation "W₀" => (wt P₀ B₀ (KBDTol.ρ T₀))

def signature (i : Fin (C₀).length) : Sig P₀ :=
  ⟨(P₀).filter (fun j => if hj : j < x.t then
    keep (owners L₀ p ((C₀).get i) ⟨j,hj⟩) ≠ [] else False),
    mem_powerset.mpr (filter_subset _ _)⟩

def inner (η : H₀) (a : A₀) (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m)
    (D : Sig P₀) (k : Key d x.t) : ℂ :=
  ∑ i ∈ (univ.filter (fun i => label hd Q ε h p x w i = k)).filter
      (fun i => signature hd Q ε h p x w i = D),
    core hd Q ε h p x η a u z v w i * scalar Q L₀ p x.P w θ ((C₀).get i)

local notation "I₀" => (inner hd Q ε h p x w)

lemma sum_inner (η : H₀) (a : A₀) (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m)
    (k : Key d x.t) :
    ∑ D, I₀ η a u z v θ D k = coef hd Q ε h p x w η a u z v θ k := by
  unfold inner coef
  exact sum_fiberwise _ (signature hd Q ε h p x w) _

def normalized (η : H₀) (a : A₀) (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m)
    (D : Sig P₀) (k : Key d x.t) := I₀ η a u z v θ D k / (W₀ D : ℂ)

local notation "b₀" => (normalized hd Q ε h p x w)

def sectionValue (η : H₀) (a : A₀) (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m)
    (D : Sig P₀) (e : Draw d m x.t) := ∑ k ∈ K₀, b₀ η a u z v θ D k * basis Q k e

local notation "S₀" => (sectionValue hd Q ε h p x w)

lemma expand_sections (η : H₀) (a : A₀) (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m)
    (e : Draw d m x.t) (he : prob x.P Q w e ≠ 0) :
    J₀ η a u z v (pin x.P w θ e) = ∑ D, (W₀ D : ℂ) * S₀ η a u z v θ D e := by
  rw [joint_grouped hd Q ε h p x w η a u z v θ he]
  simp only [sectionValue,Finset.mul_sum]
  rw [sum_comm (s := univ)]
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_inner,Finset.sum_mul]
  refine sum_congr rfl fun D _ => ?_
  have ht : (W₀ D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (price P₀
    (zero_lt_one.trans_le (D0.base0_ge hd ε h)) (D0.tolerance_pos hd ε h).2.2.2.2.1 D).ne'
  rw [normalized,← mul_assoc,mul_div_cancel₀ _ ht]

def charge (η : H₀) (a : A₀) (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m) (D : Sig P₀) :=
  paired x.P Q w K₀ (b₀ η a u z v θ D)

lemma square_charge (η : H₀) (a : A₀) (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m)
    (D : Sig P₀) :
    rms (prob x.P Q w) (S₀ η a u z v θ D) ^ 2 = charge hd Q ε h p x w η a u z v θ D :=
  (square x.P Q w K₀ (b₀ η a u z v θ D) _ (fun _ _ => rfl)).trans (paired_eq _ _ _ _ _)

/-- Pass from the pinned conditional square to a decomposition of the
projected coefficient. There is no dependence on the output posterior. -/
theorem decompose (η : H₀) (a : A₀) (u : U3) (z v : ℂ) :
    ∃ (θ : Fin x.t → Fin m) (b : Sig P₀ → ℂ),
      projected hd Q ε h p x w η a u z v = ∑ D, (W₀ D : ℂ) * b D ∧
      ∀ D, ‖b D‖ ^ 2 ≤ charge hd Q ε h p x w η a u z v θ D := by
  obtain ⟨θ,hθ⟩ := pin_max x.P Q w hd (J₀ η a u z v)
  let f := readPair (avg hd Q ε h p x u z v)
  let F := J₀ η a u z v ∘ pin x.P w θ
  have hn := prob_nonneg x.P Q w
  obtain ⟨b,hb,hbb⟩ := split_scalar hn W₀ F (S₀ η a u z v θ)
    (expand_sections hd Q ε h p x w η a u z v θ) (projected hd Q ε h p x w η a u z v)
    ((norm_project_le hn f _).trans hθ)
  refine ⟨θ,b,hb,fun D => ?_⟩
  rw [← square_charge]
  exact pow_le_pow_left₀ (norm_nonneg _) ((hbb D).trans (norm_project_le hn F _)) _

end Slices
end CritFPTAS.CA1V2J.P16.Copies
end
