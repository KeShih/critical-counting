import CritFPTAS.CA1V2_P16K3_ReqRoleMode

/-! The two optional typed receiving ports and one optional shift of a
fixed role mode. Each is selected independently for the enclosing menu.
The local geometric constraints only shrink its fibres. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRole.Mode
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 ReqLand
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

variable {d : ℕ} {x : Instc d} {w : Word d x.t} {L : Plan d}
    {M : Mode} {z : Socket} {u : D4.Inc d}

def Fits (M : Mode) : Socket → Prop
  | .main n => n ≤ M.R
  | .test n => M.ch = .mat ∧ n ≤ M.T - 1
  | .shift _ => True

theorem Shape.fits_iff (hs : M.Shape L x w u) : M.Fits z ↔ z.valid u := by
  cases z <;> simp [Fits,Socket.valid,hs.main,hs.test,hs.ch]

structure Coupon where
  M : Mode
  first : Option (Socket × Bool)
  second : Option (Socket × Bool)
  anchor : Option ℤ
deriving DecidableEq

namespace Coupon

def Allowed (P : ReqSeries.Rates) (M : Mode) (o : Option (Socket × Bool)) : Prop :=
  ∀ e, o = some e → e ∈ typedSockets (ReqSeries.X P M.code) ∧ M.Fits e.1

structure Valid (P : ReqSeries.Rates) (c : Coupon) : Prop where
  mode : c.M.Valid P
  first : Allowed P c.M c.first
  second : Allowed P c.M c.second
  anchor : ∀ a, c.anchor = some a → a.natAbs ≤ ReqSeries.X P c.M.code

variable {P : ReqSeries.Rates} {o : Option (Socket × Bool)} {e : Socket × Bool} {ν : ℝ}

theorem Allowed.fits (h : Allowed P M o) (he : o = some e) : M.Fits e.1 :=
  (h e he).2

theorem allowed_none : Allowed P M none := by
  intro e he
  contradiction

theorem allowed_some {v : Atom d x.t} (hs : M.Shape L x w u)
    (hm : MatJoint.length u.1 ≤ ReqSeries.X P M.code)
    (hw : v.span + stretchWidth v + 1 ≤ ReqSeries.X P M.code)
    (hz : z.valid u) (hl : z.localAt v) (bit : Bool) :
    Allowed P M (some (z,bit)) := by
  intro e he
  cases he
  exact ⟨typedSockets_mem hm hw hz hl bit,hs.fits_iff.mpr hz⟩

theorem Allowed.valid (h : Allowed P M o) (he : o = some e) (hs : M.Shape L x w u) :
    e.1.valid u := hs.fits_iff.mp (h.fits he)

private def choices {α : Type} (S : Finset α) : Finset (Option α) :=
  insert none (S.image some)

private theorem choices_card {α : Type} (S : Finset α) :
    (choices S).card ≤ S.card + 1 :=
  (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1)

private theorem mem_choices {α : Type} {S : Finset α} {v : Option α}
    (h : ∀ a, v = some a → a ∈ S) : v ∈ choices S := by
  cases v with
  | none => exact mem_insert_self ..
  | some a => exact mem_insert_of_mem (mem_image.mpr ⟨a,h a rfl,rfl⟩)

private def pack (c : Coupon) := (c.M,c.first,c.second,c.anchor)

theorem card (P : ReqSeries.Rates) (S : Finset Coupon) (hv : ∀ c ∈ S, Valid P c)
    (b : ReqSeries.Code) :
    (S.filter fun c => c.M.code = b).card ≤ 4 * 17^2 * 240 * ReqSeries.X P b ^ 10 := by
  let X := ReqSeries.X P b
  let B := (S.image Coupon.M).filter (fun M => M.code = b)
  let E := choices (typedSockets X)
  let A := choices (Icc (-(X:ℤ)) X)
  let T := B ×ˢ E ×ˢ E ×ˢ A
  have hX : 1 ≤ X := by
    unfold X
    rcases b with ⟨_,_,_,_,_,_⟩ | ⟨_,_,_,_⟩ <;>
      simp only [ReqSeries.X,ReqSeries.size] <;> omega
  have hB : B.card ≤ 240 * X^5 := by
    refine Mode.card P (S.image Coupon.M) ?_ b
    intro M hM
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hM
    exact (hv c hc).mode
  have hE : E.card ≤ 17 * X := (choices_card _).trans (by
    have h := typedSockets_card hX
    omega)
  have hA : A.card ≤ 4 * X := (choices_card _).trans (by
    have h := anchor_card hX
    omega)
  refine le_trans (b := T.card) (card_le_card_of_injOn pack ?_ ?_) ?_
  · intro c hc
    obtain ⟨h,he⟩ := mem_filter.mp hc
    have hu := hv c h
    have hs : ∀ o, Allowed P c.M o → o ∈ E := by
      intro o ho
      refine mem_choices (fun e he' => ?_)
      have h' := (ho e he').1
      rw [he] at h'
      exact h'
    have ha : c.anchor ∈ A := by
      refine mem_choices (fun a ha => mem_Icc.mpr ?_)
      have h' := hu.anchor a ha
      rw [he] at h'
      dsimp [X]
      omega
    change pack c ∈ T
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_image_of_mem _ h,he⟩,
      mem_product.mpr ⟨hs _ hu.first,mem_product.mpr ⟨hs _ hu.second,ha⟩⟩⟩
  · intro c _ c' _ he
    cases c
    cases c'
    simp only [pack,Prod.mk.injEq] at he
    obtain ⟨rfl,rfl,rfl,rfl⟩ := he
    rfl
  · simp only [T,card_product]
    refine (Nat.mul_le_mul hB (Nat.mul_le_mul hE (Nat.mul_le_mul hE hA))).trans ?_
    calc
      _ = 4 * 17^2 * 240 * X ^ 8 := by ring
      _ ≤ 4 * 17^2 * 240 * X ^ 10 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX (by decide))

def factor : ℝ := 4 * 17^2 * 240

theorem menu (hp : ReqSeries.Ready P) (hν : 0 ≤ ν) (hD : ν * ReqSeries.Dstar P ≤ 1/2)
    (S : Finset Coupon) (hv : ∀ c ∈ S, Valid P c) (w : Coupon → ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hw : ∀ c ∈ S, w c ≤ B * ReqSeries.price P ν c.M.code) :
    ∑ c ∈ S, w c ≤ factor * B * ReqSeries.U P * Real.sqrt ν := by
  refine ReqSeries.menu hp hν hD S (fun c => c.M.code) w (by unfold factor; positivity)
    hB (fun b _ => ?_) hw
  unfold factor
  exact_mod_cast card P S hv b

theorem sum (hp : ReqSeries.Ready P) (hν : 0 ≤ ν) (hD : ν * ReqSeries.Dstar P ≤ 1/2)
    (S : Finset Coupon) (hv : ∀ c ∈ S, Valid P c) :
    ∑ c ∈ S, ReqSeries.price P ν c.M.code ≤ factor * ReqSeries.U P * Real.sqrt ν := by
  simpa only [mul_one] using menu hp hν hD S hv (fun c => ReqSeries.price P ν c.M.code)
    (B := 1) zero_le_one (fun _ _ => by rw [one_mul])

end Coupon
end CritFPTAS.CA1V2J.P16.P16K3.ReqRole.Mode
