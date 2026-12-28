import CritFPTAS.CA1V2_P16_Connected
import CritFPTAS.CA1V2_P16_Live

/-!
# P16. Site restrictions of the signed D8 sums

The optional gas uses only directional records with no emitters and
no centred priorities. Restrict a placement to a set of sites when every record support
is contained in the set. Use the same restriction on marked fibres.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.Fibre
open Finset MeasureTheory AH ReadoutAsm CA2 SC.Phi SCB25 Witness Copies
set_option maxHeartbeats 850000
set_option maxRecDepth 4096

variable {d m t : ℕ}

def sites (L : Plan d) (I : Part d t) : Finset (Fin (t+1)) :=
  insert ⟨min t I.recd.base.term.s, Nat.lt_succ_of_le (min_le_left ..)⟩
    (univ.filter fun j => j.val ∈ I.recd.base.supp L.block.toV1)

def footprint (L : Plan d) (c : List (Part d t)) : Finset (Fin (t+1)) :=
  ((c.map (sites L)).foldr (· ∪ ·) ∅)

lemma foot_empty (L : Plan d) (c : List (Part d t)) : footprint L c ⊆ ∅ ↔ c = [] := by
  cases c with
  | nil => simp [footprint]
  | cons I c =>
    refine iff_of_false (fun h => ?_) (by simp)
    exact notMem_empty _ (h (mem_union_left _ (mem_insert_self ..)))

def empty (P : Finset ℕ) : Sig P := ⟨∅,mem_powerset.mpr (empty_subset _)⟩

def blank (d t : ℕ) : Key d t := fun _ => []

lemma sum_nil {α : Type} (c : List (List α)) [DecidableEq α] :
    (∑ i, if c.get i = [] then (1 : ℂ) else 0) = (c.countP List.isEmpty : ℂ) := by
  rw [← sum_idx c (fun a => if a = [] then 1 else 0)]
  induction c with
  | nil => simp
  | cons l c ih =>
    cases l <;> simp [ih,add_comm]

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
    (w : Word d x.t)
local notation "L₀" => (plan hd Q ε h)
local notation "H₀" => (D6.Sample L₀ p x)
local notation "A₀" => (D7.Cover L₀ p x)
local notation "K₀" => (D6.Grid L₀ p x)
local notation "X₀" => (Hid3.HidIdx3.toV2 (D6.hidden x L₀ p))
local notation "P₀" => (permBare x.P w)
local notation "C₀" => (D8.placements L₀ p x w)
local notation "T₀" => (D0.tolerance hd ε h)
local notation "B₀" => (D0.base0 hd ε h)
local notation "W₀" => (wt P₀ B₀ (KBDTol.ρ T₀))
local notation "i₀" => (inner hd Q ε h p x w)
local notation "s₀" => (signature hd Q ε h p x w)
local notation "k₀" => (label hd Q ε h p x w)

variable (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x) (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m)

def raw (i : Fin (C₀).length) :=
  P16.core hd Q ε h p x η a u z v w i * Copies.scalar Q L₀ p x.P w θ ((C₀).get i)

local notation "r₀" => (raw hd Q ε h p x w η a u z v θ)

def restrict (D : Sig P₀) (k : Key d x.t) (S : Finset (Fin (x.t+1))) : ℂ :=
  ∑ i ∈ ((univ.filter (fun i => k₀ i = k)).filter (fun i => s₀ i = D)).filter
     (fun i => footprint L₀ ((C₀).get i) ⊆ S), r₀ i

local notation "R₀" => (restrict hd Q ε h p x w η a u z v θ)
def quiet (x : Instc d) (c : List (Part d x.t)) : Bool :=
  c.all fun I => decide (I.recd.base.tkind = .D) && (emissions x I).isEmpty

def optional (S : Finset (Fin (x.t+1))) : ℂ :=
  ∑ i ∈ (((univ.filter (fun i => k₀ i = blank d x.t)).filter
    (fun i => s₀ i = empty P₀)).filter (fun i => quiet x ((C₀).get i))).filter
      (fun i => footprint L₀ ((C₀).get i) ⊆ S), r₀ i

local notation "Z₀" => (optional hd Q ε h p x w η a u z v θ)

lemma restrict_univ (D : Sig P₀) (k : Key d x.t) :
    R₀ D k univ = i₀ η a u z v θ D k := by
  simp only [restrict,subset_univ,filter_true]
  rfl

lemma nil_raw (i : Fin (C₀).length) (hi : (C₀).get i = []) :
    k₀ i = blank d x.t ∧ s₀ i = empty P₀ ∧ r₀ i = 1 := by
  constructor
  · ext j : 1
    simp only [Copies.label,Copies.key,hi]
    simp [blank,Copies.keep,ReplayScale.owners]
  constructor
  · apply Subtype.ext
    ext j
    simp only [Copies.signature,hi]
    simp [empty,Copies.keep,ReplayScale.owners]
  have hg := grid_ok hd Q ε h p x
  obtain ⟨_,h1,_⟩ := SC.Z12.z12_law hg.2.2.2.2.1 hg.2.2.2.2.2.1
    (Hid2.JA X₀) (Hid2.ℓA X₀) (fun _ => le_max_left 1 _)
  have hsum : ∑ ω, Hid2.z12Law K₀ X₀ ω = 1 := h1
  simp only [raw,P16.core,hi]
  simp [Copies.scalar,ReplayScale.owners,Copies.fixed,direct,trialsAvg,privAvg,
    ← Complex.ofReal_sum,hsum]

lemma background (hx : OK (L₀).K ε p x) (hw : x.P.live w) : Z₀ ∅ = 1 := by
  classical
  have hc := (missing_proof hd Q ε h p x hx w (x.P.sdl_bareLive_of_live w hw)).1
  change (C₀).countP List.isEmpty = 1 at hc
  refine Eq.trans ?_ ((sum_nil C₀).trans (by rw [hc,Nat.cast_one]))
  simp only [optional,sum_filter,foot_empty]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : (C₀).get i = []
  · obtain ⟨he,hs,hr⟩ := nil_raw hd Q ε h p x w η a u z v θ i hi
    simp only [he,hs,hr,hi,quiet,List.all_nil,if_true]
  simp only [if_neg hi,ite_self]

def bill (δ : ℝ) (D : Sig P₀) (k : Key d x.t) : ℝ :=
  Connected.cost (ι := Fin (x.t+1)) Z₀ (R₀ D k) δ / W₀ D

local notation "c₀" => (bill hd Q ε h p x w η a u z v θ)

theorem signed_bound (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    {δ : ℝ} (hδ : 0 < δ) (D : Sig P₀) (k : Key d x.t) :
    ‖normalized hd Q ε h p x w η a u z v θ D k‖ ≤
      Real.exp (Connected.exponent (ι := Fin (x.t+1)) Z₀ δ) * c₀ δ D k := by
  have hp := price P₀ (zero_lt_one.trans_le (D0.base0_ge hd ε h))
    (D0.tolerance_pos hd ε h).2.2.2.2.1 D
  rw [normalized,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,
    ← restrict_univ,bill,← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (Connected.estimate Z₀ (R₀ D k) (background hd Q ε h p x w η a u z v θ hx hw) hδ) hp.le

end CritFPTAS.CA1V2J.P16.Fibre
end
