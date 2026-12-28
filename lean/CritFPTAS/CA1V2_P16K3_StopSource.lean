import CritFPTAS.CA1V2_P16K3_StopRates

/-! The sparse source for actual undeformed stopping links. The scalar is
extended by zero only outside the support of the joint sample. On support
the exact links are used, independent of the chosen witness. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Stop
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi ConcreteD SCLevels SCLevelsN1518
open altAgy altAgy.ShiftedN15 altAgyR2
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t) (s : D6.Status x)
local notation "L₀" => (plan hd Q ε h)
local notation "K₀" => (D6.Grid L₀ p x)
local notation "Ω₀" => (Finset x.V × Finset x.V)
local notation "B₀" => (D6.auxiliary x w L₀ s)
local notation "S₀" => (auxSrc hd Q ε h x w s)
local notation "ι₀" => (StopsSrc.ι S₀)
local notation "X₀" => (shSys hd Q ε h x 0 x.t w s)
local notation "M₀" => (D0.stopSlope hd)
local notation "N₀" => (Nst_sh hd ε)
local notation "L₁" => (D0.len d (D0.small hd ε))
local notation "p₀" => (shift hd ε)

def visible (σ : Ω₀) : Prop :=
  ∃ η : D6.Sample L₀ p x, SampleGood hd Q ε h p x η ∧
    (D6.observed x L₀ p η).status = s ∧ (η.1,η.2.1) = σ

def linkAt (i : D6.Index d x.t) (g r : ℕ) (σ : Finset x.V) : ℂ :=
  let D := D8.slot x w i r
  let pm := D6.promote x w s (D6.physical x w i)
  let st := D8.marks x D (D8.terminals x K₀ D none) (fun e => pm e.1 e.2)
  D8.link x K₀ D none st σ g

lemma link_real (i : D6.Index d x.t) (g r : ℕ) (σ : Finset x.V) :
    ((linkAt hd Q ε h p x w s i g r σ).re : ℂ) = linkAt hd Q ε h p x w s i g r σ := by
  simp only [linkAt,D8.link,SCShort.z4UOrig,Complex.ofReal_re]

def eligible (i : ι₀) : Prop :=
  (∃ a, D6.physical x w i.1 = some a) ∧ (B₀).short i.1 = false

def labels (i : ι₀) (g : ℕ) : Finset (Wd d) :=
  Jstop x w i.1 ((B₀).F.T i.1) L₁ g

local notation "V₀" => (visible hd Q ε h p x s)
local notation "U₀" => (linkAt hd Q ε h p x w s)
local notation "A₀" => (eligible hd Q ε h x w s)
local notation "J₀" => (labels hd Q ε h x w s)

def sparseSrc : StopsSrc x.V d :=
  { S₀ with
    gapsRaw := fun i => if A₀ i then Icc (1 + p₀) (x.t + 1 + p₀) else ∅
    U := fun i G r σ _ => if V₀ σ then (U₀ i.1 (G - p₀) r σ.1).re else 0
    J := fun i G => (J₀ i (G - p₀)).image (fun y => (i,y)) }

local notation "S₁" => (sparseSrc hd Q ε h p x w s)

def sparseSys :=
  { X₀ with
    gaps := fun i => ((S₁).gapsRaw i).filter (fun G => 1 ≤ G)
    U := (S₁).U
    J := (S₁).J }

local notation "X₁" => (sparseSys hd Q ε h p x w s)

lemma gap_mem (i : ι₀) (G : ℕ) :
    G ∈ (X₁).gaps i ↔ A₀ i ∧ 1 + p₀ ≤ G ∧ G ≤ x.t + 1 + p₀ := by
  simp only [sparseSys,sparseSrc,mem_filter]
  by_cases hi : A₀ i
  · simp only [if_pos hi, mem_Icc]
    exact ⟨fun h => ⟨hi,h.1⟩, fun h => ⟨h.2, by omega⟩⟩
  · simp [hi]

lemma gaps_pos : (X₁).GapsPos := fun _ _ hg => (mem_filter.mp hg).2

lemma ell_ok : (X₁).EllOK M₀ N₀ := by
  intro i g σ
  rw [← firstLevel_plan_eq hd Q ε h]
  let n := SCStops.Ng (L₀).M (D4.firstLevel L₀) g
  exact ⟨min_le_firstAux hd x w L₀ s n (g+0) i.1 (bv σ.2),
    firstAux_le_R hd x w L₀ s n (g+0) i.1 (bv σ.2)⟩

lemma j_card : (X₁).JCard (cj hd ε) := by
  intro i G _
  have hb : ((X₁).J i G).card ≤ (1 + G) * (tips (d-1) L₁).card := by
    change ((J₀ i (G - p₀)).image (fun y => (i,y))).card ≤ _
    exact card_image_le.trans ((Jstop_card x w i.1 ((B₀).F.T i.1) L₁ _).trans
      (Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.sub_le G p₀) _)))
  rw [cj,mul_comm]
  exact_mod_cast hb

lemma j_mem (i : ι₀) (G : ℕ) (y : ι₀ × Wd d) (hy : y ∈ (X₁).J i G) :
    y.1 = i ∧ y.2 ∈ ((B₀).F.T i.1).S ∧ y.2.length ≤ G := by
  change y ∈ (J₀ i (G - p₀)).image (fun z => (i,z)) at hy
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
  obtain ⟨he,hl⟩ := mem_filter.mp (Jstop_sub x w i.1 ((B₀).F.T i.1) L₁ (G-p₀) hz)
  exact ⟨rfl,he,hl.trans (Nat.sub_le _ _)⟩

lemma pres_sub (i : ι₀) (G : ℕ) : (X₁).presU5 i G ⊆ (X₀).obs i G := by
  intro y hy
  unfold SCStops.Sys.presU5 at hy
  split_ifs at hy with hG
  · have hn := ((gap_mem hd Q ε h p x w s i G).mp hG).1.2
    obtain ⟨he,ht,hl⟩ := j_mem hd Q ε h p x w s i G y hy
    simp only [shSys,hn,Bool.false_eq_true,if_false,add_zero]
    exact mem_image.mpr ⟨y.2, mem_filter.mpr ⟨ht,hl⟩, by rw [← he]⟩
  · exact (notMem_empty _ hy).elim

lemma u_le :
    ∀ i, ∀ G ∈ (X₁).gaps i, ∀ r σ e,
      |(X₁).U i G r σ e| ≤ SCStops.Bm d (ce hd ε h) (D0.early hd ε) G := by
  intro i G hG r σ e
  have hG' := ((gap_mem hd Q ε h p x w s i G).mp hG).2.1
  have hs := shift_bound hd ε h (G - p₀)
  rw [Nat.sub_add_cancel (by omega : p₀ ≤ G)] at hs
  refine le_trans ?_ hs
  change |if V₀ σ then (U₀ i.1 (G - p₀) r σ.1).re else 0| ≤ _
  have hC := C_u6_nonneg hd ε h
  split_ifs
  · refine (Complex.abs_re_le_norm _).trans ?_
    unfold linkAt
    exact (link_norm_early hd Q ε h p x _ _ _ _).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC) (by positivity))
  · rw [abs_zero]
    positivity

lemma link_diff (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (σ : Ω₀) (hs : V₀ σ) (i : ι₀) {a : D6.Label d} (ha : D6.physical x w i.1 = some a)
    (g r : ℕ) (hr : 4 * (1 + (g + p₀)) ≤ r) :
    ‖U₀ i.1 g r σ.1 - U₀ i.1 g (r+1) σ.1‖ ≤
    C_u6 hd ε h * ((d : ℝ)⁻¹ * Real.exp (D0.early hd ε)) ^ g *
      ∑ y ∈ J₀ i g, |(X₀).dt (i,y) r σ| := by
  obtain ⟨η,hη,rfl,rfl⟩ := hs
  have hr' : 4 * (g + (L₀).block.Lblk + (L₀).block.bblk + 4) + 1 ≤ r := by
    change 4 * (1 + (g + ((L₀).block.Lblk + (L₀).block.bblk + 4))) ≤ r at hr
    omega
  have hu := u6_sparse hd Q ε h p x ht w hw hη i.1 a ha
    (nonstat hd Q ε h p x w η i ha) g r hr'
  simp only [linkAt,ha]
  refine hu.trans ?_
  apply le_of_eq
  apply congrArg ((C_u6 hd ε h * ((d : ℝ)⁻¹ * Real.exp (D0.early hd ε)) ^ g) * ·)
  apply sum_congr
  · unfold labels
    simp only [D6.auxiliary,D6.represent,D6.frame,← booked hd Q ε h p x w η i ha,ha]
  · intro y hy
    exact congrArg abs (row_dt hd Q ε h p x w η i ha r y)

lemma u_diff (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome) :
    (X₁).U6Diff d 4 (ce hd ε h) (D0.early hd ε) := by
  intro i G hG r σ e hr _
  obtain ⟨⟨⟨a,ha⟩,_⟩,hG₁,hG₂⟩ := (gap_mem hd Q ε h p x w s i G).mp hG
  obtain ⟨g,rfl⟩ : ∃ g, G = g + p₀ := ⟨G-p₀,(Nat.sub_add_cancel (by omega)).symm⟩
  change |(if V₀ σ then (U₀ i.1 (g + p₀ - p₀) r σ.1).re else 0) -
      (if V₀ σ then (U₀ i.1 (g + p₀ - p₀) (r+1) σ.1).re else 0)| ≤
    _ * ∑ y ∈ (J₀ i (g + p₀ - p₀)).image (fun y => (i,y)), |(X₀).dt y r σ|
  rw [Nat.add_sub_cancel, sum_image (fun a _ b _ hab => (Prod.mk.inj hab).2)]
  have hD : 0 ≤ ∑ y ∈ J₀ i g, |(X₀).dt (i,y) r σ| := sum_nonneg fun _ _ => abs_nonneg _
  have hC := C_u6_nonneg hd ε h
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (shift_bound hd ε h g) hD)
  split_ifs with hσ
  · rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans
      ((link_diff hd Q ε h p x w s ht hw σ hσ i ha g r hr).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg _)) (by positivity)) hD))
  · rw [sub_zero,abs_zero]
    exact mul_nonneg (by positivity) hD

end CritFPTAS.CA1V2J.P16.P16K3.Stop
end
