import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Numerical series for the two roles of a required component.

The six primary indices are the excess degree, continuation, gap, arm length,
window and depth. The four secondary indices are the terminal span, arm length,
window and depth. The count of a fibre can include the choices of both incoming
ports and of one time offset. The attached trees have already been summed.
All coefficients of the series are fixed before choosing a finite menu. -/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqSeries
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1050000

structure Rates where
  s : ℝ
  σ : ℝ
  β : ℝ
  θ : ℝ
  D : ℝ
  K : ℕ
  g₀ : ℕ

def ratio (p : Rates) := p.θ * Real.exp (6 * p.s)

structure Ready (p : Rates) : Prop where
  hs : 0 < p.s
  hσ : 0 < p.σ
  hβ : 0 < p.β
  hθ : 0 ≤ p.θ
  hD : 0 ≤ p.D
  small : 8 * p.σ ≤ p.s
  gain : 4 * p.σ ≤ p.β
  cont : ratio p < 1

def J (x : ℝ) : ℝ := (1 - Real.exp (-x))⁻¹
def Dstar (p : Rates) := 1 + p.D * Real.exp (4 * p.s * p.K)
def moment (n : ℕ) (x : ℝ) : ℝ := (n.factorial : ℝ) / x^n
def common (p : Rates) := moment 10 p.σ * Real.exp (2 * p.σ * ((p.g₀:ℝ) + 2))
def arms (p : Rates) := J (40 * p.β) * (J (4 * p.σ) * J (4 * p.σ))
def primaryU (p : Rates) :=
  common p * Dstar p * (2 * ((1 - ratio p)⁻¹ * (J (2 * p.s) * arms p)))
def secondaryU (p : Rates) := common p * (J (p.s / 4) * arms p)
def U (p : Rates) := primaryU p + secondaryU p

abbrev Legs := ℕ × ℕ × ℕ
abbrev Primary := ℕ × ℕ × ℕ × Legs
abbrev Secondary := ℕ × Legs
abbrev Code := Primary ⊕ Secondary

/-- The degree parameter in this constructor is the actual positive degree. -/
def primary (k l G m g r : ℕ) : Code := .inl (k-1,l,G,m,g,r)
def secondary (H m g r : ℕ) : Code := .inr (H,m,g,r)

def pad (p : Rates) (k l G : ℕ) := G + p.K * k + l + p.g₀ + 1
def size (P m g r : ℕ) := 1 + P + 2 * m + g + r

def X (p : Rates) : Code → ℕ
  | .inl (n,l,G,m,g,r) => size (pad p (n+1) l G) m g r
  | .inr (H,m,g,r) => size H m g r

def armCost (p : Rates) (m g r : ℕ) :=
  19 * p.β * m - 8 * p.σ * ((g:ℝ) + r)

def primaryPrice (p : Rates) (ν : ℝ) (k l G H m g r : ℕ) :=
  Real.sqrt ν * p.D * (ν * p.D)^(k-1) * p.θ^l *
    Real.exp (2 * p.s * l - 3 * p.s * G + 7 * p.s * H / 2 + armCost p m g r)

def secondaryPrice (p : Rates) (ν : ℝ) (H m g r : ℕ) :=
  Real.sqrt ν * Real.exp (-(p.s * H) / 2 + armCost p m g r)

/-- The estimate includes the attached trees and the retained geometric decay.
The polynomial multiplicity is inserted only after summing a fibre. -/
def price (p : Rates) (ν : ℝ) : Code → ℝ
  | .inl (n,l,G,m,g,r) =>
    Real.exp (p.σ * (size (pad p (n+1) l G) m g r : ℝ)) *
      primaryPrice p ν (n+1) l G (p.K*(n+1) + l) m g r * Real.exp (-(63*p.β) * m)
  | .inr (H,m,g,r) =>
    Real.exp (p.σ * (size H m g r : ℝ)) * secondaryPrice p ν H m g r *
      Real.exp (-(63*p.β) * m)

def weight (p : Rates) (ν : ℝ) (b : Code) := (X p b : ℝ)^10 * price p ν b

theorem J_pos {x : ℝ} (hx : 0 < x) : 0 < J x :=
  inv_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)))

theorem moment_pos (n : ℕ) {x : ℝ} (hx : 0 < x) : 0 < moment n x :=
  div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (pow_pos hx _)

theorem moment_bound (n : ℕ) {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) :
    t^n ≤ moment n x * Real.exp (x*t) := by
  have hm := (moment_pos n hx).le
  calc
    _ = moment n x * ((x*t)^n / (n.factorial : ℝ)) := by
      have hF : (0:ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
      unfold moment
      rw [mul_pow]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp _ (mul_nonneg hx.le ht) _) hm

theorem geometric_decay {β κ M : ℝ} (hb : 0 < β) (hk : 64 * β ≤ κ) (hM : 0 ≤ M) :
    (1 + M)^8 * Real.exp (-κ * M) ≤
      (moment 8 β * Real.exp β) * Real.exp (-(63 * β) * M) := by
  refine (mul_le_mul_of_nonneg_right (moment_bound 8 hb (by positivity)) (Real.exp_pos _).le).trans ?_
  rw [mul_assoc,mul_assoc,← Real.exp_add,← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (moment_pos 8 hb).le
  linarith only [mul_le_mul_of_nonneg_right hk hM]

variable {p : Rates} {ν : ℝ}

theorem ratio_lt (hs : 0 < p.s) (hθ : p.θ + 64*p.s ≤ 1) : ratio p < 1 := by
  have ht : p.θ < Real.exp (-(6*p.s)) := by
    linarith only [hs,hθ,Real.add_one_le_exp (-(6*p.s))]
  rw [Real.exp_neg, ← one_div,lt_div_iff₀ (Real.exp_pos _)] at ht
  exact ht

theorem Dstar_pos (hp : Ready p) : 0 < Dstar p :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hp.hD (Real.exp_pos _).le)

theorem common_pos (hp : Ready p) : 0 < common p :=
  mul_pos (moment_pos _ hp.hσ) (Real.exp_pos _)

theorem arms_pos (hp : Ready p) : 0 < arms p := by
  have h₁ := J_pos (mul_pos (by norm_num : (0:ℝ)<40) hp.hβ)
  have h₂ := J_pos (mul_pos (by norm_num : (0:ℝ)<4) hp.hσ)
  exact mul_pos h₁ (mul_pos h₂ h₂)

theorem U_pos (hp : Ready p) : 0 < U p := by
  have hs := hp.hs
  have h₁ := common_pos hp
  have h₂ := Dstar_pos hp
  have h₃ := arms_pos hp
  have h₄ := sub_pos.mpr hp.cont
  have h₅ := J_pos (mul_pos zero_lt_two hs)
  have h₆ := J_pos (by positivity : 0 < p.s / 4)
  unfold U primaryU secondaryU
  positivity

theorem price_nn (hp : Ready p) (hν : 0 ≤ ν) (b : Code) : 0 ≤ price p ν b := by
  have ht := hp.hθ
  have hd := hp.hD
  rcases b with ⟨n,l,G,m,g,r⟩ | ⟨H,m,g,r⟩
  · simp only [price,primaryPrice]; positivity
  · simp only [price,secondaryPrice]; positivity

theorem primary_le (hp : Ready p) (hν : 0 ≤ ν) {k l G H m g r : ℕ}
    (hk : 1 ≤ k) (hH : H ≤ p.K*k + l) :
    Real.exp (p.σ * (size (pad p k l G) m g r : ℝ)) *
        primaryPrice p ν k l G H m g r * Real.exp (-(63*p.β) * m) ≤
      price p ν (primary k l G m g r) := by
  have ht := hp.hθ
  have hd := hp.hD
  simp only [primary,price,Nat.sub_add_cancel hk,primaryPrice]
  refine mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr ?_) (by positivity)) (Real.exp_pos _).le) (Real.exp_pos _).le
  have hi : (H:ℝ) ≤ ↑(p.K*k + l) := Nat.cast_le.mpr hH
  linarith only [mul_le_mul_of_nonneg_left hi hp.hs.le]

def decay (p : Rates) (m g r : ℕ) :=
  -(40*p.β) * (m:ℝ) + (-(4*p.σ) * (g:ℝ) + -(4*p.σ) * (r:ℝ))

def legSeries (p : Rates) (b : Legs) :=
  Real.exp (-(40*p.β))^b.1 * (Real.exp (-(4*p.σ))^b.2.1 * Real.exp (-(4*p.σ))^b.2.2)

def mainSeries (p : Rates) (b : Primary) :=
  (1/2:ℝ)^b.1 * (ratio p ^ b.2.1 *
    (Real.exp (-(2*p.s))^b.2.2.1 * legSeries p b.2.2.2))

def otherSeries (p : Rates) (b : Secondary) :=
  Real.exp (-(p.s/4))^b.1 * legSeries p b.2

theorem decay_eq (p : Rates) (m g r : ℕ) :
    Real.exp (decay p m g r) = legSeries p (m,g,r) := by
  simp only [legSeries,decay,← Real.exp_nat_mul,← Real.exp_add]
  congr 1
  ring

theorem arm_gain (hp : Ready p) (P m g r : ℕ) :
    2*p.σ*(size P m g r:ℝ) + armCost p m g r + -(63*p.β)*(m:ℝ) ≤
    2*p.σ*(1+(P:ℝ)) + decay p m g r := by
  have ha : p.σ ≤ p.β := by linarith only [hp.hσ,hp.gain]
  unfold size armCost decay
  push_cast
  linarith only [mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α := ℝ) m),
    mul_nonneg hp.hσ.le (Nat.cast_nonneg (α := ℝ) g),
    mul_nonneg hp.hσ.le (Nat.cast_nonneg (α := ℝ) r)]

theorem primary_gain (hp : Ready p) (k l G H : ℕ) (hH : H ≤ p.K*k + l) :
    2*p.σ*(1+(pad p k l G:ℝ)) + (2*p.s*l - 3*p.s*G + 7*p.s*H/2) ≤
    2*p.σ*((p.g₀:ℝ)+2) + 4*p.s*p.K*k + 6*p.s*l + -(2*p.s)*(G:ℝ) := by
  have h₀ := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hH) hp.hs.le
  have h₁ := mul_le_mul_of_nonneg_right hp.small (Nat.cast_nonneg (α := ℝ) (p.K*k))
  have h₂ := mul_le_mul_of_nonneg_right hp.small (Nat.cast_nonneg (α := ℝ) l)
  have h₃ := mul_le_mul_of_nonneg_right hp.small (Nat.cast_nonneg (α := ℝ) G)
  unfold pad
  push_cast at h₀ h₁ ⊢
  linarith only [h₀,h₁,h₂,h₃,mul_nonneg hp.hσ.le (Nat.cast_nonneg (α := ℝ) l),
    mul_nonneg hp.hσ.le (Nat.cast_nonneg (α := ℝ) G),
    mul_nonneg hp.hσ.le (mul_nonneg (Nat.cast_nonneg (α := ℝ) p.K) (Nat.cast_nonneg k))]

theorem secondary_gain (hp : Ready p) (H : ℕ) :
    2*p.σ*(1+(H:ℝ)) + -(p.s * H) / 2 ≤
      2*p.σ*((p.g₀:ℝ)+2) + -(p.s/4)*(H:ℝ) := by
  linarith only [mul_le_mul_of_nonneg_right hp.small (Nat.cast_nonneg (α := ℝ) H),
    hp.hσ,mul_nonneg hp.hσ.le (Nat.cast_nonneg (α := ℝ) p.g₀)]

theorem absorb (hp : Ready p) (P m g r : ℕ) {A a b : ℝ}
    (hA : 0 ≤ A) (hab : 2*p.σ*(1+(P:ℝ)) + a ≤ 2*p.σ*((p.g₀:ℝ)+2) + b) :
    (size P m g r:ℝ)^10 *
      (Real.exp (p.σ * (size P m g r:ℝ)) * (A * Real.exp (a + armCost p m g r)) *
        Real.exp (-(63*p.β) * m)) ≤ common p * A * Real.exp b * legSeries p (m,g,r) := by
  let T := (size P m g r:ℝ)
  have hc := moment_bound 10 hp.hσ (Nat.cast_nonneg (α := ℝ) (size P m g r))
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_
  have he : p.σ*T + p.σ*T + (a + armCost p m g r) + -(63*p.β)*(m:ℝ) ≤
      2*p.σ*((p.g₀:ℝ)+2) + b + decay p m g r := by
    unfold T
    linarith only [hab,arm_gain hp P m g r]
  calc
    _ = moment 10 p.σ * A *
        Real.exp (p.σ*T + p.σ*T + (a + armCost p m g r) + -(63*p.β)*(m:ℝ)) := by
          simp only [Real.exp_add,T]
          ring
    _ ≤ moment 10 p.σ * A * Real.exp (2*p.σ*((p.g₀:ℝ)+2) + b + decay p m g r) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (mul_nonneg (moment_pos _ hp.hσ).le hA)
    _ = _ := by
      unfold common
      rw [Real.exp_add,Real.exp_add,decay_eq]
      ring

theorem degree (hp : Ready p) (hν : 0 ≤ ν) (hD : ν * Dstar p ≤ 1/2) (n : ℕ) :
    p.D * (ν*p.D)^n * Real.exp (4*p.s*p.K*((n+1:ℕ):ℝ)) ≤ Dstar p * (1/2:ℝ)^n := by
  let e := Real.exp (4*p.s*p.K)
  have h₁ : p.D * e ≤ Dstar p := le_add_of_nonneg_left zero_le_one
  have h₂ : ν * (p.D * e) ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left h₁ hν).trans hD
  refine le_trans (le_of_eq ?_) (mul_le_mul h₁ (pow_le_pow_left₀
    (mul_nonneg hν (mul_nonneg hp.hD (Real.exp_pos _).le)) h₂ n)
      (pow_nonneg (mul_nonneg hν (mul_nonneg hp.hD (Real.exp_pos _).le)) n)
      (Dstar_pos hp).le)
  unfold e
  rw [mul_comm (4*p.s*p.K),Real.exp_nat_mul,pow_succ]
  simp only [mul_pow]
  ring

theorem primary_weight (hp : Ready p) (hν : 0 ≤ ν) (hD : ν * Dstar p ≤ 1/2)
    (b : Primary) :
    weight p ν (.inl b) ≤ common p * Real.sqrt ν * Dstar p * mainSeries p b := by
  obtain ⟨n,l,G,m,g,r⟩ := b
  have ht := hp.hθ
  have hd := hp.hD
  let k := n+1
  have hg := primary_gain hp k l G (p.K*k+l) le_rfl
  rw [show 2*p.σ*((p.g₀:ℝ)+2) + 4*p.s*p.K*k + 6*p.s*l + -(2*p.s)*(G:ℝ) =
      2*p.σ*((p.g₀:ℝ)+2) + (4*p.s*p.K*k + 6*p.s*l + -(2*p.s)*(G:ℝ)) by ring] at hg
  have ha := absorb hp (pad p k l G) m g r
    (A := Real.sqrt ν * p.D * (ν*p.D)^n * p.θ^l) (by positivity) hg
  refine le_trans ha ?_
  have hr : 0 ≤ ratio p := mul_nonneg ht (Real.exp_pos _).le
  have hc := common_pos hp
  have hm : 0 ≤ legSeries p (m,g,r) := by unfold legSeries; positivity
  let W := common p * Real.sqrt ν * (ratio p ^ l * (Real.exp (-(2*p.s))^G * legSeries p (m,g,r)))
  have hW : 0 ≤ W := by unfold W; positivity
  calc
    _ = p.D * (ν*p.D)^n * Real.exp (4*p.s*p.K*((n+1:ℕ):ℝ)) * W := by
      unfold W ratio k
      rw [Real.exp_add, Real.exp_add]
      simp only [mul_pow]
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      rw [mul_comm (l:ℝ), mul_comm (G:ℝ)]
      ring
    _ ≤ Dstar p * (1/2:ℝ)^n * W := mul_le_mul_of_nonneg_right (degree hp hν hD n) hW
    _ = _ := by dsimp only [W,mainSeries]; ring

theorem secondary_weight (hp : Ready p) (ν : ℝ) (b : Secondary) :
    weight p ν (.inr b) ≤ common p * Real.sqrt ν * otherSeries p b := by
  obtain ⟨H,m,g,r⟩ := b
  refine (absorb hp H m g r (Real.sqrt_nonneg ν) (secondary_gain hp H)).trans_eq ?_
  dsimp only [otherSeries]
  rw [mul_comm (-(p.s/4)),Real.exp_nat_mul,mul_assoc (common p * Real.sqrt ν)]

theorem geo_sum {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) (S : Finset ℕ) :
    ∑ n ∈ S, x^n ≤ (1-x)⁻¹ := by
  have h := hasSum_geometric_of_lt_one hx hx'
  rw [← h.tsum_eq]
  exact h.summable.sum_le_tsum S (fun n _ => pow_nonneg hx n)

theorem pair_sum {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ j, 0 ≤ g j)
    {A B : ℝ} (hA : ∀ S : Finset α, ∑ i ∈ S, f i ≤ A)
    (hB : ∀ S : Finset β, ∑ j ∈ S, g j ≤ B) (S : Finset (α × β)) :
    ∑ u ∈ S, f u.1 * g u.2 ≤ A * B := by
  classical
  have hs : S ⊆ S.image Prod.fst ×ˢ S.image Prod.snd :=
    fun u hu => mem_product.mpr ⟨mem_image_of_mem _ hu,mem_image_of_mem _ hu⟩
  refine (sum_le_sum_of_subset_of_nonneg hs
    (fun u _ _ => mul_nonneg (hf u.1) (hg u.2))).trans ?_
  rw [sum_product]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]
  exact mul_le_mul (hA _) (hB _) (sum_nonneg fun i _ => hg i)
    ((sum_nonneg fun i _ => hf i).trans (hA ∅))

theorem add_index {α : Type*} {f : α → ℝ} (hf : ∀ i, 0 ≤ f i) {A : ℝ}
    (hA : ∀ S : Finset α, ∑ i ∈ S, f i ≤ A) {x : ℝ} (hx : 0 < x)
    (S : Finset (ℕ × α)) :
    ∑ u ∈ S, Real.exp (-x)^u.1 * f u.2 ≤ J x * A :=
  pair_sum (f := fun n => Real.exp (-x)^n) (fun _ => by positivity) hf
    (geo_sum (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))) hA S

theorem leg_sum (hp : Ready p) (S : Finset Legs) :
    ∑ b ∈ S, legSeries p b ≤ arms p := by
  have hs := hp.hσ
  have hb := hp.hβ
  have h₁ : 0 < 4 * p.σ := by positivity
  have h₂ : 0 < 40 * p.β := by positivity
  have hg := geo_sum (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr h₁))
  have hgr := add_index (f := fun n => Real.exp (-(4*p.σ))^n) (fun _ => by positivity) hg h₁
  exact add_index (f := fun b : ℕ × ℕ => Real.exp (-(4*p.σ))^b.1 * Real.exp (-(4*p.σ))^b.2)
    (fun _ => by positivity) hgr h₂ S

theorem primary_sum (hp : Ready p) (hν : 0 ≤ ν) (hD : ν * Dstar p ≤ 1/2)
    (S : Finset Primary) :
    ∑ b ∈ S, weight p ν (.inl b) ≤ primaryU p * Real.sqrt ν := by
  have h₁ : 0 ≤ ratio p := mul_nonneg hp.hθ (Real.exp_pos _).le
  have h₂ : 0 < 2 * p.s := mul_pos zero_lt_two hp.hs
  have hG := add_index (f := legSeries p) (by intro; unfold legSeries; positivity) (leg_sum hp) h₂
  have hl := pair_sum (f := fun l => ratio p ^ l)
    (g := fun b : ℕ × Legs => Real.exp (-(2*p.s))^b.1 * legSeries p b.2)
    (fun _ => by positivity) (by intro; unfold legSeries; positivity)
    (geo_sum h₁ hp.cont) hG
  have hn : ∀ T : Finset ℕ, ∑ n ∈ T, (1/2:ℝ)^n ≤ 2 :=
    fun T => hasSum_geometric_two.summable.sum_le_tsum T
      (fun n _ => by positivity) |>.trans_eq hasSum_geometric_two.tsum_eq
  have h := pair_sum (f := fun n => (1/2:ℝ)^n)
    (g := fun b : ℕ × ℕ × Legs => ratio p ^ b.1 *
      (Real.exp (-(2*p.s))^b.2.1 * legSeries p b.2.2))
    (fun _ => by positivity) (by intro; unfold legSeries; positivity) hn hl S
  refine (sum_le_sum (s := S) (fun b _ => primary_weight hp hν hD b)).trans ?_
  rw [← Finset.mul_sum]
  have hc := common_pos hp
  have hd := Dstar_pos hp
  refine (mul_le_mul_of_nonneg_left h
    (by positivity : 0 ≤ common p * Real.sqrt ν * Dstar p)).trans_eq ?_
  unfold primaryU
  ring

theorem secondary_sum (hp : Ready p) (ν : ℝ) (S : Finset Secondary) :
    ∑ b ∈ S, weight p ν (.inr b) ≤ secondaryU p * Real.sqrt ν := by
  have hs := hp.hs
  have h := add_index (f := legSeries p) (by intro; unfold legSeries; positivity)
    (leg_sum hp) (by positivity : 0 < p.s / 4) S
  refine (sum_le_sum (s := S) (fun b _ => secondary_weight hp ν b)).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left h
    (mul_nonneg (common_pos hp).le (Real.sqrt_nonneg ν))).trans_eq ?_
  unfold secondaryU
  ring

theorem total (hp : Ready p) (hν : 0 ≤ ν) (hD : ν * Dstar p ≤ 1/2)
    (S : Finset Code) :
    ∑ b ∈ S, weight p ν b ≤ U p * Real.sqrt ν := by
  unfold U
  rw [← Finset.toLeft_disjSum_toRight (u := S),Finset.sum_disjSum,add_mul]
  exact add_le_add (primary_sum hp hν hD S.toLeft) (secondary_sum hp ν S.toRight)

open scoped Classical

theorem fibres (hp : Ready p) (hν : 0 ≤ ν) (hD : ν * Dstar p ≤ 1/2)
    {α : Type*} (S : Finset α) (code : α → Code) (w : α → ℝ)
    {C : ℝ} (hC : 0 ≤ C)
    (hw : ∀ b ∈ S.image code, ∑ u ∈ S.filter (fun u => code u = b), w u ≤ C * weight p ν b) :
    ∑ u ∈ S, w u ≤ C * U p * Real.sqrt ν := by
  rw [← sum_fiberwise_of_maps_to (s := S) (t := S.image code) (g := code)
    (fun u hu => mem_image_of_mem code hu)]
  refine (sum_le_sum hw).trans ?_
  rw [← Finset.mul_sum,mul_assoc]
  exact mul_le_mul_of_nonneg_left (total hp hν hD _) hC

theorem menu (hp : Ready p) (hν : 0 ≤ ν) (hD : ν * Dstar p ≤ 1/2)
    {α : Type*} (S : Finset α) (code : α → Code) (w : α → ℝ)
    {C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hm : ∀ b ∈ S.image code,
      ((S.filter fun u => code u = b).card : ℝ) ≤ C * (X p b:ℝ)^10)
    (hw : ∀ u ∈ S, w u ≤ B * price p ν (code u)) :
    ∑ u ∈ S, w u ≤ C * B * U p * Real.sqrt ν := by
  refine fibres hp hν hD S code w (mul_nonneg hC hB) (fun b hb => ?_)
  calc
    _ ≤ ∑ _u ∈ S.filter (fun u => code u = b), B * price p ν b := by
      refine sum_le_sum (fun u hu => ?_)
      simpa only [(mem_filter.mp hu).2] using hw u (mem_filter.mp hu).1
    _ = ((S.filter fun u => code u = b).card : ℝ) * (B * price p ν b) := by
      rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_right (hm b hb) (mul_nonneg hB
      (price_nn hp hν b))).trans_eq (by unfold weight; ring)

/-- A radius chosen before the menu, for a prescribed budget. -/
def cap (p : Rates) (C z : ℝ) :=
  min (1 / (2 * Dstar p)) ((z / (C * U p))^2)

theorem cap_pos (hp : Ready p) {C z : ℝ} (hC : 0 < C) (hz : 0 < z) :
    0 < cap p C z := by
  have hd := Dstar_pos hp
  have hu := U_pos hp
  exact lt_min (by positivity) (by positivity)

theorem budget (hp : Ready p) {C z : ℝ} (hC : 0 < C) (hz : 0 ≤ z)
    (hcap : ν ≤ cap p C z) :
    ν * Dstar p ≤ 1/2 ∧ C * U p * Real.sqrt ν ≤ z := by
  have hd := Dstar_pos hp
  have hu := mul_pos hC (U_pos hp)
  have h₁ : ν ≤ 1 / (2 * Dstar p) := hcap.trans (min_le_left _ _)
  have h₂ : ν ≤ (z / (C * U p))^2 := hcap.trans (min_le_right _ _)
  refine ⟨by linarith only [(le_div_iff₀ (by positivity)).mp h₁],?_⟩
  have hr : Real.sqrt ν ≤ z / (C * U p) :=
    (Real.sqrt_le_sqrt h₂).trans_eq (Real.sqrt_sq (div_nonneg hz hu.le))
  rw [mul_comm]
  exact (le_div_iff₀ hu).mp hr


theorem primary_eq (p : Rates) (ν : ℝ) (k l G H m g r : ℕ) :
    primaryPrice p ν k l G H m g r =
      Real.sqrt ν * p.D * (ν * p.D)^(k-1) * (p.θ * Real.exp (2*p.s))^l *
        Real.exp (-(3*p.s)*G + 7*p.s*H/2) * Real.exp (armCost p m g r) := by
  unfold primaryPrice
  rw [mul_pow p.θ, ← Real.exp_nat_mul,Real.exp_add]
  have he : 2*p.s*l - 3*p.s*G + 7*p.s*H/2 =
      (l:ℝ)*(2*p.s) + (-(3*p.s)*G + 7*p.s*H/2) := by ring
  rw [he,Real.exp_add]
  ring

theorem secondary_eq (p : Rates) (ν : ℝ) (H m g r : ℕ) :
    secondaryPrice p ν H m g r =
      Real.sqrt ν * Real.exp (-(p.s*H)/2) * Real.exp (armCost p m g r) := by
  unfold secondaryPrice
  rw [Real.exp_add,mul_assoc]

theorem spine_sum (S : Finset ℕ) {y E : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1/2) (hE : 0 ≤ E)
    (w : ∀ k, Fin (k+1) → ℝ)
    (hw : ∀ k ∈ S, ∀ r, w k r ≤ y^(k+1) * E) :
    ∑ k ∈ S, ∑ r, w k r ≤ 4 * y * E := by
  have hn : ‖y‖ < 1 := by rw [Real.norm_eq_abs,abs_of_nonneg hy]; linarith only [hy']
  have hg := hasSum_coe_mul_geometric_of_norm_lt_one hn
  have hs : ∑ i ∈ S.image Nat.succ, (i:ℝ) * y^i ≤ y / (1-y)^2 := by
    rw [← hg.tsum_eq]
    exact hg.summable.sum_le_tsum _ (fun i _ => mul_nonneg (Nat.cast_nonneg i) (pow_nonneg hy i))
  rw [sum_image (fun _ _ _ _ h => Nat.succ.inj h)] at hs
  have h₁ : (1:ℝ)/2 ≤ 1-y := by linarith only [hy']
  have h₂ := pow_le_pow_left₀ (by norm_num) h₁ 2
  have h₃ : y / (1-y)^2 ≤ 4 * y := by
    refine (div_le_iff₀ (by linarith only [h₂])).mpr ?_
    linarith only [mul_le_mul_of_nonneg_left h₂ hy]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hs.trans h₃) hE)
  rw [Finset.sum_mul]
  refine sum_le_sum (fun k hk => (sum_le_sum (s := univ) (fun r _ => hw k hk r)).trans_eq ?_)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc]

end CritFPTAS.CA1V2J.P16.P16K3.ReqSeries
end
