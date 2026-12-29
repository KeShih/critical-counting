import CritFPTAS.CA1V2_P16K3_ReqRoleBase

/-! A primary role carries one history. The two factors attached to a
two-role word cancel exactly, before the roles can separate. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqFine
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 P16K
open altAgy altAgy.W2 altAgyR2 ConcreteD ReqRole
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4096

variable {d t : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)
local notation "ν₀" => (D0.tube hd ε h)
local notation "s₀" => (D0.small hd ε)

def firstFactor (H : ℕ) (kind : OKind) : ℝ :=
  if kind = .O then Real.exp (2 * s₀ * H) / Real.sqrt ν₀ else 1

def secondFactor (H : ℕ) : ℝ :=
  Real.sqrt ν₀ * Real.exp (-(2 * s₀ * H))

theorem exchange (H : ℕ) : firstFactor hd ε h H .O * secondFactor hd ε h H = 1 := by
  have hv := Real.sqrt_pos.mpr (D0.tube_pos hd ε h)
  rw [firstFactor,if_pos rfl,secondFactor,← mul_assoc,div_mul_cancel₀ _ hv.ne',
    ← Real.exp_add,add_neg_cancel,Real.exp_zero]

def packed (b : ℝ) (F : ℕ → D4.Inc d → ℝ) (z : Atom d t) : ℝ :=
  (match z.hdr with
   | some k => b * firstFactor hd ε h z.span k.kind
   | none => secondFactor hd ε h z.span) * (z.row.map (F z.span)).getD 0

theorem packed_nn {b : ℝ} {F : ℕ → D4.Inc d → ℝ} (hb : 0 ≤ b)
    (hf : ∀ H q, 0 ≤ F H q) (z : Atom d t) : 0 ≤ packed hd ε h b F z := by
  unfold packed
  apply mul_nonneg
  · split
    · apply mul_nonneg hb
      unfold firstFactor
      split <;> positivity
    · unfold secondFactor
      positivity
  · cases hr : z.row with
    | none => exact le_rfl
    | some q => exact hf _ q

variable (b : ℝ) (F : ℕ → D4.Inc d → ℝ) (u : CanonPart d t)
local notation "H₁" => (u.core.recd.base.term.span)
local notation "K₁" => (u.core.recd.base.tkind)
local notation "R₁" => (packed hd ε h b F)

theorem packed_primary {q : D4.Inc d} (hq : (ReqRole.back u).head? = some q) :
    R₁ (ReqRole.primary u) = b * firstFactor hd ε h H₁ K₁ * F H₁ (ReqRole.clip q) := by
  have hr : (ReqRole.primary u).row = some (ReqRole.clip q) := by
    change (ReqRole.back u).head?.map ReqRole.clip = _
    simp only [hq,Option.map_some]
  rw [packed,hr]
  rfl

theorem packed_secondary (q : D4.Inc d) :
    R₁ (ReqRole.secondary u q) = secondFactor hd ε h H₁ * F H₁ (ReqRole.clip q) := rfl

theorem packed_prod (hn : ReqRole.back u ≠ []) (hl : (ReqRole.back u).length ≤ 2)
    (hk : (ReqRole.back u).length = 2 ↔ K₁ = .O) :
    ∏ z ∈ ReqRole.atoms u, R₁ z = b * ((ReqRole.back u).map (fun q => F H₁ (ReqRole.clip q))).prod := by
  cases he : ReqRole.back u with
  | nil => exact (hn he).elim
  | cons q rest =>
    have hq : (ReqRole.back u).head? = some q := by simp [he]
    cases rest with
    | nil =>
      have hne : K₁ ≠ .O := mt hk.mpr (by simp [he])
      have hu : ReqRole.atoms u = {ReqRole.primary u} := by simp [ReqRole.atoms,he]
      rw [hu,prod_singleton,packed_primary hd ε h b F u hq,firstFactor,if_neg hne]
      simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    | cons r tail =>
      have ht : tail = [] := by
        rw [he,List.length_cons,List.length_cons] at hl
        exact List.length_eq_zero_iff.mp (by omega)
      subst tail
      have ho : K₁ = .O := hk.mp (by simp [he])
      have hu : ReqRole.atoms u = {ReqRole.primary u,ReqRole.secondary u r} := by simp [ReqRole.atoms,he]
      have hne : ReqRole.primary u ≠ ReqRole.secondary u r := by
        intro e
        have : some (ReqRole.header u) = none := congrArg Atom.hdr e
        contradiction
      have hnot : ReqRole.primary u ∉ ({ReqRole.secondary u r} : Finset _) := by simpa only [mem_singleton] using hne
      rw [hu,prod_insert hnot,prod_singleton,
        packed_primary hd ε h b F u hq,packed_secondary,ho]
      simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
      calc
        _ = b * (firstFactor hd ε h H₁ .O * secondFactor hd ε h H₁) *
            (F H₁ (ReqRole.clip q) * F H₁ (ReqRole.clip r)) := by ring
        _ = _ := by rw [exchange,mul_one]

theorem combine_prices {m v z B p T P W U S A R : ℝ}
    (hm : 0 ≤ m) (hB : 0 ≤ B) (hp : 0 ≤ p) (hT : 0 ≤ T)
    (hW : 0 ≤ W) (hU : 0 ≤ U)
    (ht : v * z ≤ P * W) (hb : B * P ≤ U * S) (ha : S * W * T ≤ A)
    (hr : R = m * (U * p)) :
    m * v * (B * p * T) * z ≤ R * A := by
  calc
    _ = m * (B * (v * z)) * p * T := by ring
    _ ≤ m * (B * (P * W)) * p * T :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht hB) hm) hp) hT
    _ = m * (B * P * W) * p * T := by ring
    _ ≤ m * (U * S * W) * p * T :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb hW) hm) hp) hT
    _ = R * (S * W * T) := by rw [hr]; ring
    _ ≤ R * A := mul_le_mul_of_nonneg_left ha (by rw [hr]; exact mul_nonneg hm (mul_nonneg hU hp))

end CritFPTAS.CA1V2J.P16.P16K3.ReqFine
end
