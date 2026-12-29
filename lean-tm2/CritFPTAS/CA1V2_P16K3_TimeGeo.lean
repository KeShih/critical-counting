import CritFPTAS.CA1V2_P16K2_P3dartS_cx_Geometry
import CritFPTAS.CA1V2_D0TimeGeom

/-! # Measures on capped arms supporting optional contacts -/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.TimeGeo
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 P16K P16K2Skeptic.DartCX
open SC.Hrel SCGeom ConcreteCA1.L D0.Time
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 4096

variable {d D r s : ℕ} {K : ℝ} {x : Instc d} {w : Word d x.t}
  {Λ Γ : Type} [Fintype Λ] [Fintype Γ] {μ : Λ → ℝ} {ν : Γ → ℝ}
  {p : Λ → Fin x.t} {q : Γ → Fin x.t} {a : Λ → List x.V} {b : Γ → List x.V}
  {A : Λ → Γ → ℝ}
local notation "X₀" => (P2cx.backbone x w)
local notation "Z₀" => (graphZ x w)
local notation "C₀" => (1 + |K|)
local notation "K₀" => (g4 d D K)
local notation "H₀" => (dneg (Real.log d))

structure Arms (x : Instc d) (w : Word d x.t) (K : ℝ) (r : ℕ)
    (p : Λ → Fin x.t) (μ : Λ → ℝ) (a : Λ → List x.V) : Prop where
  nn : ∀ i, 0 ≤ μ i
  valid : ∀ i, 0 < μ i → IsArm (P2cx.backbone x w) (p i).val (a i) ∧
    (a i).length = r+1 ∧ (p i).val ∈ Jcap (P2cx.backbone x w) CmT 2 r
  ext : HExt d K a μ

def Direct (x : Instc d) (w : Word d x.t) (D : ℕ)
    (p : Λ → Fin x.t) (q : Γ → Fin x.t) (μ : Λ → ℝ) (ν : Γ → ℝ)
    (A : Λ → Γ → ℝ) (a : Λ → List x.V) (b : Γ → List x.V) : Prop :=
  ∀ i j, A i j ≠ 0 → 0 < μ i ∧ 0 < ν j ∧ A i j ≤ 1 ∧
    RelUn (P2cx.backbone x w) D (p i).val (a i) (q j).val (b j)

/-- Only nonzero incidences must land on the backbone. Injectivity prevents
merging distinct receiving pivots in the counting and column bounds. -/
def Shift (x : Instc d) (w : Word d x.t) (D : ℕ)
    (p : Λ → Fin x.t) (q : Γ → Fin x.t) (μ : Λ → ℝ) (ν : Γ → ℝ)
    (A : Λ → Γ → ℝ) (a : Λ → List x.V) (κ : Fin x.t ↪ ℕ) : Prop :=
  ∀ i j, A i j ≠ 0 → 0 < μ i ∧ 0 < ν j ∧ A i j ≤ 1 ∧ κ (q j) ≤ x.t ∧
    G3Sh (P2cx.backbone x w) D (p i).val (κ (q j)) (a i)

inductive Arc (x : Instc d) (w : Word d x.t) (D : ℕ) (K : ℝ) (r s : ℕ)
    (p : Λ → Fin x.t) (q : Γ → Fin x.t) (μ : Λ → ℝ) (ν : Γ → ℝ)
    (A : Λ → Γ → ℝ) : Prop where
  | un {a : Λ → List x.V} {b : Γ → List x.V}
      (ha : Arms x w K r p μ a) (hb : Arms x w K s q ν b)
      (h : Direct x w D p q μ ν A a b)
  | sh {a : Λ → List x.V} (ha : Arms x w K r p μ a) (κ : Fin x.t ↪ ℕ)
      (hν : ∀ i, 0 ≤ ν i) (hpiv : ∀ j, ∑ i ∈ univ.filter (fun i => q i = j), ν i ≤ 1+|K|)
      (h : Shift x w D p q μ ν A a κ) (hs : s = 0)

/-- A backward shift extends injectively past the left boundary. -/
def idx {t : ℕ} (e : ℕ) (j : Fin t) : ℕ :=
  if e ≤ j.val then j.val - e else t + j.val

def idxEmb {t : ℕ} (e : ℕ) : Fin t ↪ ℕ where
  toFun := idx e
  inj' := by
    intro i j h
    unfold idx at h
    apply Fin.ext
    split_ifs at h <;> omega

/-- Specialization to profiles pointing backwards from the receiving pivot. -/
theorem Arc.sh_sub (ha : Arms x w K r p μ a) (e : ℕ)
    (hν : ∀ i, 0 ≤ ν i) (hpiv : ∀ j, ∑ i ∈ univ.filter (fun i => q i = j), ν i ≤ 1+|K|)
    (h : ∀ i j, A i j ≠ 0 → 0 < μ i ∧ 0 < ν j ∧ A i j ≤ 1 ∧ e ≤ (q j).val ∧
      G3Sh (P2cx.backbone x w) D (p i).val ((q j).val - e) (a i))
    (hs : s = 0) : Arc x w D K r s p q μ ν A := by
  refine .sh ha (idxEmb e) hν hpiv ?_ hs
  intro i j hij
  obtain ⟨hm,hn,h1,he,hg⟩ := h i j hij
  have hidx : idxEmb e (q j) = (q j).val - e := if_pos he
  rw [hidx]
  exact ⟨hm,hn,h1,(Nat.sub_le _ _).trans (q j).isLt.le,hg⟩

omit [Fintype Λ] [Fintype Γ] in
theorem Direct.flip (h : Direct x w D p q μ ν A a b) :
    Direct x w D q p ν μ (fun j i => A i j) b a := by
  intro j i hn
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h i j hn
  exact ⟨h₂,h₁,h₃,h₄.symm⟩

theorem Arc.le_one (h : Arc x w D K r s p q μ ν A) (i : Λ) (j : Γ) : A i j ≤ 1 := by
  by_cases hz : A i j = 0
  · exact hz.trans_le zero_le_one
  cases h with
  | un _ _ h => exact (h i j hz).2.2.1
  | sh _ _ _ _ h _ => exact (h i j hz).2.2.1

theorem k_le (K : ℝ) : K ≤ 1 + |K| :=
  (le_abs_self K).trans (le_add_of_nonneg_left zero_le_one)

theorem bb_of_live (hbr : (x.P.bareRun w).isSome) :
    SCLevels.IsBackbone (X₀).G (X₀).v (X₀).N := by
  obtain ⟨hbb,_⟩ := ConcreteD.N.bb_backbone_proof x.P w hbr
  have hv : SCB25.bareVtx x.P w = ConcreteD.bbOf x.P w := D6.vertex_eq x w hbr
  exact (show SCLevels.IsBackbone x.P.GS (SCB25.bareVtx x.P w) x.t from hv.symm ▸ hbb)

abbrev Live (μ : Λ → ℝ) := {i // 0 < μ i}

theorem active_sum (hμ : ∀ i, 0 ≤ μ i) (f : Λ → ℝ) :
    ∑ i : Live μ, μ i * f i = ∑ i, μ i * f i := by
  rw [← sum_subtype (univ.filter (fun i => 0 < μ i)) (by simp : ∀ i, i ∈ univ.filter (fun i => 0 < μ i) ↔ 0 < μ i)
    (fun i => μ i * f i)]
  refine sum_subset (filter_subset _ _) fun i hi hn => ?_
  rw [show μ i = 0 from le_antisymm (le_of_not_gt (fun h => hn (mem_filter.mpr ⟨hi,h⟩))) (hμ i),
      zero_mul]

theorem active_filter (hμ : ∀ i, 0 ≤ μ i) (f : Λ → ℝ) (P : Λ → Prop)
    [DecidablePred P] :
    ∑ i ∈ univ.filter (fun i : Live μ => P i), μ i * f i =
    ∑ i ∈ univ.filter P, μ i * f i := by
  rw [sum_filter, sum_filter]
  simpa only [mul_ite, mul_zero] using active_sum hμ (fun i => if P i then f i else 0)

theorem Arms.ext_live (ha : Arms x w K r p μ a) :
    HExt d C₀ (fun i : Live μ => a i) (fun i => μ i) := by
  intro Q l hl
  have hv := active_filter ha.nn (fun _ => 1) (fun i => Q <+: a i)
  simp only [mul_one] at hv
  exact hv.trans_le ((ha.ext Q l hl).trans
    (mul_le_mul_of_nonneg_right (k_le K) (by positivity)))

theorem Arms.piv (ha : Arms x w K r p μ a) (j : Fin x.t) :
    ∑ i ∈ univ.filter (fun i => p i = j), μ i ≤ C₀ := by
  have hq := ha.ext [(X₀).v j.val] 0 rfl
  rw [pow_zero,mul_one] at hq
  refine le_trans ?_ (hq.trans (k_le K))
  rw [sum_filter,sum_filter]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : 0 < μ i
  · split
    · next he =>
        have hh := (ha.valid i hi).1.1
        rw [he] at hh
        have hp : [(X₀).v j.val] <+: a i := by
          cases h : a i with
          | nil => simp [h] at hh
          | cons u us =>
            simp [h] at hh
            exact ⟨us,by simp [hh]⟩
        rw [if_pos hp]
    · split <;> first | exact hi.le | exact le_rfl
  · rw [show μ i = 0 from le_antisymm (le_of_not_gt hi) (ha.nn i)]
    simp
end CritFPTAS.CA1V2J.P16.P16K3.TimeGeo
end
