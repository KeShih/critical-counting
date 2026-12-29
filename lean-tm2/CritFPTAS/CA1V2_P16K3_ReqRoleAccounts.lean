import CritFPTAS.CA1V2_P16K3_ReqRoleIndex
import CritFPTAS.CA1V2_P16K3_ReqRoleMoment

/-! Every coordinate in a realized path has an admissible coupon. The
finite images of these covers suffice, even with many marked positions. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRole
open Finset Mode
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

variable {d t : ℕ} {P : ReqSeries.Rates} {B K ν E : ℝ}
    (G : Finset (Finset (Atom d t))) (w a : Atom d t → ℝ)
    (hw : ∀ z, 0 ≤ w z)
    (hp : ReqSeries.Ready P) (hν : 0 ≤ ν) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hd : ν * ReqSeries.Dstar P ≤ 1/2)
    (hy : ReqLedger.y P (D0.Role.orbit P B K) ν ≤ 1/2)
    (he : 0 ≤ E)
set_option quotPrecheck false
local notation "b₀" => (B * (K * ReqLedger.loss P.β))
local notation "y₀" => (ReqLedger.y P (D0.Role.orbit P B K) ν)
local notation "c₀" => (fun c : Coupon => b₀ * ReqSeries.price P ν c.M.code)

include hw hp hν hB hK hd hy he

theorem tally_menu {J : Type*} [Fintype J] (mark : J → Atom d t → Prop) (need : Prop)
    (R : ∀ k, Fin (k+1) → J → (Fin (k+1) → Atom d t) → (Fin (k+1) → Coupon) → Prop)
    (hcov : ∀ k, ∀ r : Fin (k+1), ∀ j, ∀ u ∈ cells G mark need k r j,
      ∃ C : Fin (k+1) → Coupon, (∀ i, (C i).Valid P) ∧ R k r j u C)
    (hcell : ∀ k, ∀ r : Fin (k+1), ∀ C : Fin (k+1) → Coupon, (∀ i, (C i).Valid P) →
      ∑ j, (∑ u ∈ (cells G mark need k r j).filter (fun u => R k r j u C),
        value w a u)^2 ≤ (∏ i, c₀ (C i))^2 * E) :
    ∑ j, tally G w a (mark j) need ^ 2 ≤ (4*y₀)^2 * E := by
  have hn := ReqLedger.y_nonneg hp (D0.Role.orbit_nn P hB hK) ν
  have hb := mul_nonneg hB (mul_nonneg hK (zero_le_one.trans (ReqLedger.loss_ge P.β)))
  exact tally_valid G w a mark need hn hy he hw (Coupon.Valid P) c₀
    (fun _ _ => mul_nonneg hb (ReqSeries.price_nn hp hν _))
    (fun S hS => Coupon.menu hp hν hd S hS c₀ hb (fun _ _ => le_rfl))
    R hcov hcell

theorem tally_pair
    (R : ∀ k, Fin (k+1) → (Fin (k+1) → Atom d t) → (Fin (k+1) → Coupon) → Prop)
    (hcov : ∀ k, ∀ r : Fin (k+1),
      ∀ u ∈ cells G (fun (_ : Unit) _ => True) True k r (),
        ∃ C : Fin (k+1) → Coupon, (∀ i, (C i).Valid P) ∧ R k r u C)
    (hcell : ∀ k, ∀ r : Fin (k+1), ∀ C : Fin (k+1) → Coupon, (∀ i, (C i).Valid P) →
      (∑ u ∈ (cells G (fun (_ : Unit) _ => True) True k r ()).filter
        (fun u => R k r u C), value w a u) ≤ (∏ i, c₀ (C i)) * E) :
    tally G w a (fun _ => True) True ≤ 4*y₀ * E := by
  have hn := ReqLedger.y_nonneg hp (D0.Role.orbit_nn P hB hK) ν
  apply le_of_sq_le_sq _ (mul_nonneg (mul_nonneg (by norm_num) hn) he)
  rw [mul_pow]
  have hs := tally_menu G w a hw hp hν hB hK hd hy (sq_nonneg E)
    (fun (_ : Unit) _ => True) True (fun k r _ => R k r)
    (fun k r _ => hcov k r)
  refine le_trans (le_of_eq ?_) (hs ?_)
  · simp
  · intro k r C hC
    rw [Fintype.sum_unique,← mul_pow]
    exact pow_le_pow_left₀ (sum_nonneg fun u _ => prod_nonneg fun i _ =>
      mul_nonneg (hw (u i)) (Real.exp_pos _).le) (hcell k r C hC) _

end CritFPTAS.CA1V2J.P16.P16K3.ReqRole
end
