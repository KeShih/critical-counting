import CritFPTAS.CA1V2_P16_Drift
import CritFPTAS.CA1V2_P16_Unmarked
import CritFPTAS.CA1V2_P16_Loads
import CritFPTAS.CA1V2_P16_Transport

/-!
# P16. Forecasting the signed directional coefficient

At each prefix keep the activities on the already exposed sites.
The terminal value has all the activities, evaluated at a reference
sample determined by the finite D6 view. The centering correction
charges only average increments and the difference of the two
linear terms, leaving no pointwise absolute sum of those terms.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.Predict
open Finset AH AH.N.RD8S SCB25 ReadoutAsm CA2 Connected
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
variable {d m t : ℕ}

def history (hd : 2 ≤ d) (t : ℕ) (l : List (Fin d)) : Word d t :=
  fun j => (Equiv.refl _,l[(Fin.rev j).val]?.getD ⟨0,by omega⟩)

lemma history_slots (hd : 2 ≤ d) (w : Word d t) (j : Fin t) :
    slotL (history hd t ((wordToList w).map rawSlot) j) = slotL (w j) := by
  have hj : (Fin.rev j).val < ((wordToList w).map rawSlot).length := by
    rw [List.length_map,wordToList_length]
    exact (Fin.rev j).isLt
  unfold history
  rw [List.getElem?_eq_getElem hj]
  simp only [wordToList,List.getElem_map,List.getElem_finRange,Option.getD_some,
    letterAt]
  change rawSlot (w (Fin.rev (Fin.rev j))) = rawSlot (w j)
  rw [Fin.rev_rev]

def known (t n : ℕ) : Finset (Fin (t+1)) :=
  if t ≤ n then univ else univ.filter fun j => j.val < n

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "Y₀" => (Score.View hd Q ε h p x)
local notation "H₀" => (D6.Sample L₀ p x)
local notation "A₀" => (D7.Cover L₀ p x)
local notation "I₀" => (Piece (Fin (x.t+1)))

def reference (q : Y₀) : H₀ := (q.2.1,q.2.2,q.1.1,q.1.2.1,0)

local notation "y₀" => (reference hd Q ε h p x)

def potential (q : Y₀) (a : A₀) (u : U3) (z v : ℂ) (l : List (Fin d)) : ℝ :=
  let w := history hd x.t l
  let Z := Fibre.gas hd Q ε h p x w (y₀ q) a u z v
  (∑ C ∈ inside (known x.t l.length), coeff Z C.val).re

local notation "F₀" => (potential hd Q ε h p x)

def propose : Input hd Q ε h p x := fun q a u z v => hedge (F₀ q a u z v)

lemma start_value (ht : 0 < x.t) (q : Y₀) (a : A₀) (u : U3) (z v : ℂ) :
    F₀ q a u z v [] = 0 := by
  have hn : inside (∅ : Finset (Fin (x.t+1))) = ∅ := by
    refine eq_empty_of_forall_notMem fun C hc => ?_
    exact C.property.ne_empty (subset_empty.mp (mem_filter.mp hc).2)
  simp [potential,known,ht.not_ge,hn]

lemma end_value (q : Y₀) (a : A₀) (u : U3) (z v : ℂ) (w : Word d x.t)
    (θ : Fin x.t → Fin m) :
    F₀ q a u z v ((wordToList w).map rawSlot) =
      Connected.signed (Fibre.optional hd Q ε h p x w (y₀ q) a u z v θ) := by
  have hg := Fibre.gas_slots hd Q ε h p x _ (y₀ q) a u z v (history_slots hd w)
  simp only [potential,hg,List.length_map,wordToList_length,known,le_refl,if_true,
    inside,subset_univ,filter_true,Connected.signed,← Fibre.gas_eq]

variable (f : Units hd Q ε h p x)

theorem prediction (ht : 0 < x.t) (q : Y₀) (a : A₀) (u : U3) (z v : ℂ)
    (w : Word d x.t) (hw : Good x w) (θ : Fin x.t → Fin m)
    (hc : ∀ b, Good x b → changes (F₀ q a u z v) b ≤ allowance hd Q ε h p x f q a b) :
    Connected.signed (Fibre.optional hd Q ε h p x w (y₀ q) a u z v θ) =
      linear (play hd Q ε h p x f (propose hd Q ε h p x) q a u z v) w +
        driftSum (F₀ q a u z v) w := by
  rw [← end_value,terminal (F₀ q a u z v) hd w,start_value hd Q ε h p x ht,zero_add]
  exact congrArg (· + driftSum (F₀ q a u z v) w)
    (prefix_eq _ (Good x) _ hd hc w hw).symm

local notation "B₀" => (D0.base0 hd ε h)
local notation "V₀" => (Score.view hd Q ε h p x)
local notation "r₀" => (propose hd Q ε h p x)

/-- To apply the explicit forecast, pay the deviation of the
unrestricted signed sum from its reference, plus the drift.
The B20 load and required residue are retained at the actual sample. -/
theorem estimated (ht : 0 < x.t) (w : Word d x.t) (hw : Good x w)
    (η : H₀) (a : A₀) (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m)
    (δ loss : ℝ)
    (hc : ∀ b, Good x b → changes (F₀ (V₀ η) a u z v) b ≤
      allowance hd Q ε h p x f (V₀ η) a b)
    (hl : let A := Fibre.optional hd Q ε h p x w η a u z v θ
          let R := Fibre.optional hd Q ε h p x w (y₀ (V₀ η)) a u z v θ
          let J := Fibre.joint hd Q ε h p x w η a u z v θ δ
          Connected.exponent A δ - Connected.signed R + driftSum (F₀ (V₀ η) a u z v) w + Real.log (J ∅) ≤
            loss / 2 + Real.log B₀ ∧
          (∑ j, Copies.weight (Incident.charge J) j ^ 2) ≤ loss) :
    Fibre.Loads hd Q ε h p x w η a u z v θ δ
      (linear (play hd Q ε h p x f r₀ (V₀ η) a u z v) w) loss := by
  have he := prediction hd Q ε h p x f ht (V₀ η) a u z v w hw θ hc
  refine ⟨?_,hl.2⟩
  have hh := hl.1
  rw [he] at hh
  linarith only [hh]

end CritFPTAS.CA1V2J.P16.Predict
end
