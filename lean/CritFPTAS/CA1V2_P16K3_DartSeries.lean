import CritFPTAS.CA1V2_P16K3_DartSpine

/-! The endpoint costs and the remaining cost are three independent
nonnegative indices. Summing them and the two arm lengths yields a bound
uniform in the size of the path. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Arrow
open Finset Function AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy
open P16K.P2cx P16K2Skeptic.DartCX
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

theorem tensor_cap {α β : Type*} (f : α → ℝ) (g : β → ℝ) {A B : ℝ}
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ j, 0 ≤ g j)
    (hA : ∀ S : Finset α, ∑ i ∈ S, f i ≤ A) (hB : ∀ T : Finset β, ∑ j ∈ T, g j ≤ B)
    (U : Finset (α × β)) : ∑ p ∈ U, f p.1 * g p.2 ≤ A * B := by
  let I := U.image Prod.fst
  let J := U.image Prod.snd
  have hs : U ⊆ I ×ˢ J := fun p hp =>
    mem_product.mpr ⟨mem_image_of_mem _ hp,mem_image_of_mem _ hp⟩
  refine (sum_le_sum_of_subset_of_nonneg (f := fun p => f p.1 * g p.2)
    hs (fun _ _ _ => mul_nonneg (hf _) (hg _))).trans ?_
  rw [sum_product]
  simp only [← mul_sum,← sum_mul]
  exact mul_le_mul (hA I) (hB J) (sum_nonneg fun j _ => hg j)
    ((sum_nonneg fun i _ => hf i).trans (hA I))

def DartLabel.code (l : DartLabel) :=
  (l.total - (l.outCost + l.inCost),l.outCost,l.inCost,l.outLen,l.inLen)

theorem DartLabel.geometric (S : Finset DartLabel)
    (hS : ∀ l ∈ S, l.outCost + l.inCost ≤ l.total)
    {r s : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (hs : 0 ≤ s) (hs' : s < 1) :
    ∑ l ∈ S, r ^ l.total * (s ^ l.outLen * s ^ l.inLen) ≤
      (1 - r)⁻¹ ^ 3 * (1 - s)⁻¹ ^ 2 := by
  have hinj : Set.InjOn DartLabel.code (↑S : Set DartLabel) := by
    rintro ⟨n,a,b,i,j⟩ hx ⟨n',a',b',i',j'⟩ hy he
    have hn : a + b ≤ n := hS _ hx
    have hn' : a' + b' ≤ n' := hS _ hy
    simp only [DartLabel.code,Prod.mk.injEq] at he
    obtain ⟨ht,rfl,rfl,rfl,rfl⟩ := he
    have hn : n = n' := by omega
    subst n'
    rfl
  have geom {a : ℝ} (h : 0 ≤ a) (h' : a < 1) (T : Finset ℕ) : ∑ n ∈ T, a ^ n ≤ (1 - a)⁻¹ :=
    ((summable_geometric_of_lt_one h h').sum_le_tsum T
      (fun _ _ => pow_nonneg h _)).trans (tsum_geometric_of_lt_one h h').le
  let X := fun n : ℕ => r ^ n
  let Y := fun n : ℕ => s ^ n
  let Y₂ := fun p : ℕ × ℕ => Y p.1 * Y p.2
  let X₁ := fun p : ℕ × ℕ × ℕ => X p.1 * Y₂ p.2
  let X₂ := fun p : ℕ × ℕ × ℕ × ℕ => X p.1 * X₁ p.2
  have hx (i) : 0 ≤ X i := pow_nonneg hr _
  have hy (i) : 0 ≤ Y i := pow_nonneg hs _
  have hy₂ (i) : 0 ≤ Y₂ i := mul_nonneg (hy _) (hy _)
  have hx₁ (i) : 0 ≤ X₁ i := mul_nonneg (hx _) (hy₂ _)
  have hx₂ (i) : 0 ≤ X₂ i := mul_nonneg (hx _) (hx₁ _)
  have hy' := tensor_cap Y Y hy hy (geom hs hs') (geom hs hs')
  have hx' := tensor_cap X Y₂ hx hy₂ (geom hr hr') hy'
  have ht := tensor_cap X X₁ hx hx₁ (geom hr hr') hx'
  have hz := tensor_cap X X₂ hx hx₂ (geom hr hr') ht (S.image DartLabel.code)
  rw [sum_image hinj] at hz
  refine le_trans ?_ (hz.trans_eq (by ring))
  refine (sum_congr rfl fun l hl => ?_).le
  dsimp only [X₂,X₁,X,Y₂,Y,DartLabel.code]
  rw [← mul_assoc (r ^ l.outCost),← pow_add r l.outCost l.inCost,
    ← mul_assoc (r ^ (l.total - (l.outCost + l.inCost))),← pow_add r _ (l.outCost + l.inCost),
    Nat.sub_add_cancel (hS l hl)]

theorem DartLabel.bound {d : ℕ} (l : DartLabel) {c ρ U A B : ℝ} (hU : 0 ≤ U)
    (hB : 0 ≤ B)
    (ha : A ≤ U ^ 2 * Real.exp ((c / 2 - 2 * ρ) * l.total))
    (hb : B ≤ U ^ 2 * Real.exp ((c / 2 - 2 * ρ) * l.total)) :
    Real.sqrt (Real.sqrt (inPrice d l.outLen * A * (inPrice d l.inLen * B)) *
      Real.exp (-c * l.total / 2)) ≤
      Real.sqrt (inPrice d 0) * U * (Real.exp (-ρ) ^ l.total *
        (slack d ^ l.outLen * slack d ^ l.inLen)) := by
  have h0 := inPrice_nn d 0
  have hs : 0 ≤ slack d := (Real.exp_pos _).le
  let V := U ^ 2 * Real.exp ((c / 2 - 2 * ρ) * l.total)
  have hv : 0 ≤ V := by unfold V; positivity
  have hprice (n) : inPrice d n = inPrice d 0 * (slack d ^ n) ^ 4 := by
    rw [inPrice_eq,inPrice_eq]; simp
  have hmul : inPrice d l.outLen * A * (inPrice d l.inLen * B) ≤
      (inPrice d 0 * (slack d ^ l.outLen * slack d ^ l.inLen) ^ 2 * V) ^ 2 := by
    refine (mul_le_mul (mul_le_mul_of_nonneg_left ha (inPrice_nn d l.outLen))
      (mul_le_mul_of_nonneg_left hb (inPrice_nn d l.inLen))
      (mul_nonneg (inPrice_nn _ _) hB) (mul_nonneg (inPrice_nn _ _) hv)).trans_eq ?_
    rw [hprice l.outLen,hprice l.inLen]
    unfold V
    ring
  have hmul' := Real.sqrt_le_sqrt hmul
  rw [Real.sqrt_sq (by positivity)] at hmul'
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  refine (mul_le_mul_of_nonneg_right hmul' (Real.exp_pos _).le).trans_eq ?_
  unfold V
  rw [mul_pow (Real.sqrt _ * U),mul_pow (Real.sqrt _),Real.sq_sqrt h0,
    mul_pow (Real.exp _ ^ l.total),← Real.exp_nat_mul,← Real.exp_nat_mul]
  push_cast
  rw [mul_assoc _ (U ^ 2 * _),mul_assoc (U ^ 2),← Real.exp_add]
  rw [show (c / 2 - 2 * ρ) * l.total + -c * l.total / 2 =
    (2 : ℝ) * (l.total * -ρ) by ring]
  ring

/-- The charge for every finite family of labels is independent of the
maximum costs and the number of vertices. -/
theorem DartLabel.aggregate {d : ℕ} (hd : 2 ≤ d) (S : Finset DartLabel)
    (hS : ∀ l ∈ S, l.outCost + l.inCost ≤ l.total)
    (A B : DartLabel → ℝ) {c ρ U : ℝ} (hρ : 0 < ρ) (hU : 0 ≤ U)
    (hB : ∀ l ∈ S, 0 ≤ B l)
    (ha : ∀ l ∈ S, A l ≤ U ^ 2 * Real.exp ((c / 2 - 2 * ρ) * l.total))
    (hb : ∀ l ∈ S, B l ≤ U ^ 2 * Real.exp ((c / 2 - 2 * ρ) * l.total)) :
    (∑ l ∈ S, Real.sqrt (Real.sqrt (inPrice d l.outLen * A l * (inPrice d l.inLen * B l)) *
      Real.exp (-c * l.total / 2))) ≤
      Real.sqrt (inPrice d 0) * U * ((1 - Real.exp (-ρ))⁻¹ ^ 3 * (1 - slack d)⁻¹ ^ 2) := by
  have hq : Real.exp (-ρ) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hρ)
  have hs : 0 ≤ slack d := (Real.exp_pos _).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (DartLabel.geometric S hS (Real.exp_pos _).le hq hs (slack_lt hd)) (by positivity))
  rw [mul_sum]
  exact sum_le_sum fun l hl => l.bound hU (hB l hl) (ha l hl) (hb l hl)

/-- Sum the label slices at all cycle sizes. Only the sum of the supplied
per-size envelopes is needed. -/
theorem DartLabel.total_bound {d N : ℕ} (hd : 2 ≤ d) (S : ℕ → Finset DartLabel)
    (hS : ∀ k ∈ range N, ∀ l ∈ S k, l.outCost + l.inCost ≤ l.total)
    (A B : ℕ → DartLabel → ℝ) (U : ℕ → ℝ) {c ρ : ℝ} (hρ : 0 < ρ)
    (hU : ∀ k ∈ range N, 0 ≤ U k)
    (hB : ∀ k ∈ range N, ∀ l ∈ S k, 0 ≤ B k l)
    (ha : ∀ k ∈ range N, ∀ l ∈ S k,
      A k l ≤ (U k) ^ 2 * Real.exp ((c / 2 - 2 * ρ) * l.total))
    (hb : ∀ k ∈ range N, ∀ l ∈ S k,
      B k l ≤ (U k) ^ 2 * Real.exp ((c / 2 - 2 * ρ) * l.total)) :
    (∑ k ∈ range N, ∑ l ∈ S k,
      Real.sqrt (Real.sqrt (inPrice d l.outLen * A k l * (inPrice d l.inLen * B k l)) *
        Real.exp (-c * l.total / 2))) ^ 2 ≤
      (Real.sqrt (inPrice d 0) * (∑ k ∈ range N, U k) *
        ((1 - Real.exp (-ρ))⁻¹ ^ 3 * (1 - slack d)⁻¹ ^ 2)) ^ 2 := by
  refine pow_le_pow_left₀ (sum_nonneg fun _ _ => sum_nonneg fun _ _ => Real.sqrt_nonneg _) ?_ 2
  rw [mul_sum,sum_mul]
  exact sum_le_sum fun k hk =>
    DartLabel.aggregate hd (S k) (hS k hk) (A k) (B k) hρ (hU k hk)
      (hB k hk) (ha k hk) (hb k hk)

end CritFPTAS.CA1V2J.P16.P16K3.Arrow
end
