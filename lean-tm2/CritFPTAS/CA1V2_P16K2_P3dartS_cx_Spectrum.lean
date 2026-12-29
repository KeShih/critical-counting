import CritFPTAS.CA1V2_P16K2_P3dartS_cx_Modes
import Mathlib.Analysis.Normed.Ring.Finite

/-!
# Separating cancellation classes at a prescribed dart support

The actual D7 cover is a finite product of cyclic groups. Each placement
transforms by a character of this group. Character orthogonality separates
terms even at identical input monomials. We keep the full signed sum inside
a class. No assumption on the sizes of tag multiplicities is required.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K2Skeptic.DartCX.Spectrum
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words Predict P16 P16K P16K2 P16K2S
open Classical altAgy altAgy.W2
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option autoImplicit false

section Abstract
variable {α G : Type} [AddCommGroup G] [Fintype G]

lemma add_grid {N : ℕ} [NeZero N] (a b : Fin N) :
    circPt N (a+b : Fin N) = circPt N a * circPt N b := by
  have hn := NeZero.ne N
  simp only [circPt_eq_pow hn,Fin.val_add,← pow_add]
  have h := (Complex.isPrimitiveRoot_exp N hn).eq_orderOf
  simpa only [← h] using pow_mod_orderOf (Complex.exp (2 * Real.pi * Complex.I / N)) (a.val+b.val)

theorem select_character (S : Finset α) (k : α → AddChar G ℂ) (f : α → ℂ)
    (χ : AddChar G ℂ) : ∃ b : G,
    ‖∑ i ∈ S.filter (fun i => k i = χ), f i‖ ≤ ‖∑ i ∈ S, k i b * f i‖ := by
  let F := fun b => ∑ i ∈ S, k i b * f i
  obtain ⟨b,_,hb⟩ := exists_max_image univ (fun b => ‖F b‖) univ_nonempty
  refine ⟨b,?_⟩
  have hi : ∑ a, χ (-a) * F a = (Fintype.card G : ℂ) *
      ∑ i ∈ S.filter (fun i => k i = χ), f i := by
    unfold F
    rw [sum_filter]
    simp_rw [Finset.mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    have eq (a : G) : χ (-a) * (k i a * f i) = (k i - χ) a * f i := by
      rw [AddChar.sub_apply,← mul_assoc,mul_comm (χ (-a))]
    simp_rw [eq]
    rw [← sum_mul,AddChar.sum_eq_ite]
    simp only [sub_eq_zero]
    split <;> simp
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (Fintype.card_pos (α := G)) :
    (0:ℝ) < Fintype.card G)
  calc
    _ = ‖∑ a, χ (-a) * F a‖ := by rw [hi,norm_mul,Complex.norm_natCast]
    _ ≤ ∑ a, ‖χ (-a) * F a‖ := norm_sum_le _ _
    _ ≤ ∑ _ : G, ‖F b‖ := by
      refine sum_le_sum fun a ha => ?_
      rw [norm_mul,AddChar.norm_apply,one_mul]
      exact hb _ ha
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]

omit [Fintype G] in
lemma list_scale {A : Type} (l : List A) (k : A → AddChar G ℂ) (f g : A → ℂ)
    (b : G) (h : ∀ x, f x = k x b * g x) :
    (l.map f).prod = (l.map k).prod b * (l.map g).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons,List.prod_cons,ih,AddChar.mul_apply,h]; ring


lemma select_three (S : Finset α) (k : α → A3) (f : α → ℂ) (g : A3) :
    ∃ y : U3, (∀ i, ‖y i‖ = 1) ∧
    ‖∑ i ∈ S.filter (fun i => k i = g), f i‖ ≤ ‖∑ i ∈ S, mon (k i) y * f i‖ := by
  let T := S.filter (fun i => (k i).2.2 = g.2.2)
  let R := T.filter (fun i => (k i).2.1 = g.2.1)
  have he : S.filter (fun i => k i = g) = R.filter (fun i => (k i).1 = g.1) := by
    ext i
    simp only [R,T,mem_filter,Prod.ext_iff]
    tauto
  obtain ⟨a,ha,h₁⟩ := select_phase R (fun i => (k i).1) f g.1
  obtain ⟨b,hb,h₂⟩ := select_phase T (fun i => (k i).2.1)
    (fun i => a ^ (k i).1 * f i) g.2.1
  obtain ⟨c,hc,h₃⟩ := select_phase S (fun i => (k i).2.2)
    (fun i => b ^ (k i).2.1 * (a ^ (k i).1 * f i)) g.2.2
  refine ⟨![a,b,c],fun i => ?_,?_⟩
  · fin_cases i <;> assumption
  rw [he]
  refine (h₁.trans (h₂.trans h₃)).trans_eq (congrArg norm (sum_congr rfl fun i _ => ?_))
  simp [mon]
  ring

end Abstract

variable {d m : ℕ}
section Cover
variable (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
local notation "G₀" => (D7.Cover L p x)
local notation "K₀" => (D6.Grid L p x)
set_option quotPrecheck false in
local notation "N₀" => (2*(K₀).M20+1)
local notation "H₀" => (D6.Sample L p x)
local notation "J₀" => (Finset (CA2.Key x.V) × Finset (CA2.Key x.V))

def tagChar (demand : Bool) (k : CA2.Key x.V) : AddChar G₀ ℂ :=
  if h : k ∈ D7.tagKeys x then
    { toFun := fun a => if demand then circPt N₀ (a ⟨k,h⟩).1 else circPt N₀ (a ⟨k,h⟩).2
      map_zero_eq_one' := by cases demand <;> simp [circPt]
      map_add_eq_mul' := by
        intro a b
        cases demand <;> simp only [Pi.add_apply,Prod.fst_add,Prod.snd_add,add_grid,
          Bool.false_eq_true,if_false,if_true] }
  else 1

def pairChar (e : J₀) : AddChar G₀ ℂ :=
  (∏ k ∈ e.1, tagChar L p x true k) * ∏ k ∈ e.2, tagChar L p x false k

def partChar (I : Part d x.t) : AddChar G₀ ℂ := ((tags L x w I).map (pairChar L p x)).prod

def coverChar (c : List (Part d x.t)) : AddChar G₀ ℂ := (c.map (partChar L p x w)).prod

variable (η : D6.Sample L p x) (a b : D7.Cover L p x)
set_option quotPrecheck false in
local notation "Y₀" => (fun v => Readers.atTail L p x η v (P8.basePoint L p x).2.2.2)

lemma tag_move (demand : Bool) (k : CA2.Key x.V) :
    D8.tagValue L p x (Y₀ (a + b)) demand k =
      tagChar L p x demand k b * D8.tagValue L p x (Y₀ a) demand k := by
  by_cases hk : k ∈ D7.tagKeys x
  · cases demand <;> simp [D8.tagValue,D7.cover,Readers.atTail,tagChar,hk,
      SCAn.A20.a20X,SCAn.A20.a20Y,add_grid] <;> ring
  · simp [D8.tagValue,hk]

lemma cover_move (I : Part d x.t) :
    D8.coverFactor L p x w (Y₀ (a+b)) I =
      partChar L p x w I b * D8.coverFactor L p x w (Y₀ a) I := by
  refine list_scale (tags L x w I) (pairChar L p x) _ _ b fun e => ?_
  simp only [tag_move L p x η a b,prod_mul_distrib,pairChar,AddChar.mul_apply,AddChar.prod_apply]
  ring

lemma outer_move (c : List (Part d x.t)) :
    Readers.outer L p x w c η (a+b) = coverChar L p x w c b * Readers.outer L p x w c η a := by
  refine list_scale c (partChar L p x w) _ _ b fun I => ?_
  rw [cover_move L p x w η a b]
  have hr : D9.replay L p x w (Y₀ (a+b)) false I = D9.replay L p x w (Y₀ a) false I := rfl
  rw [hr,mul_left_comm]

end Cover

section Exact
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)
    (a : D7.Cover (plan hd Q ε h) p x) (u : U3) (v : ℂ) (θ : Fin x.t → Fin m)
local notation "L₀" => (plan hd Q ε h)
local notation "Γ" => (CutOptComp hd Q ε h p x w)
local notation "G₀" => (D7.Cover L₀ p x)
local notation "W₀" => (cutOptW hd Q ε h p x w η a u 1 v θ)
local notation "Z₀" => (costIndex hd Q ε h p x w)
local notation "C₀" => (Connected.Piece (Site' x))
local notation "S₀" => (TimeCX.onSupport hd Q ε h p x w)
local notation "M₀" => (cutOptW hd Q ε h p x w η)

def frequency (γ : Γ) : AddChar G₀ ℂ := coverChar L₀ p x w γ.1.1.2
def powers (γ : Γ) : A3 := D8.uGrade γ.1.1.2

local notation "F₀" => (frequency hd Q ε h p x w)
local notation "P₀" => (powers hd Q ε h p x w)

lemma rescale_cover (b : G₀) (γ : Γ) :
    M₀ (a+b) u 1 v θ γ = F₀ γ b * W₀ γ := by
  unfold cutOptW rawExact frequency
  rw [outer_move]
  ring

lemma rescale_input (y : U3) (γ : Γ) :
    M₀ a (y*u) 1 v θ γ = mon (P₀ γ) y * W₀ γ := by
  unfold cutOptW rawExact powers mon
  simp only [Pi.mul_apply,mul_pow]
  ring

/-- The exact class that can interfere even after all three input phases,
the cost phase and the finite D7 cover are varied. -/
def block (C : C₀) (n : ℕ) (g : A3) (χ : AddChar G₀ ℂ) : Finset Γ :=
  (((S₀ C).filter (fun γ => Z₀ γ = n)).filter (fun γ => P₀ γ = g)).filter
    (fun γ => F₀ γ = χ)

local notation "B₀" => (block hd Q ε h p x w)

lemma mem_block (C : C₀) (n : ℕ) (g : A3) (χ : AddChar G₀ ℂ) (γ : Γ) :
    γ ∈ B₀ C n g χ ↔ footprint' L₀ x γ.1.1.2 = C.val ∧ Z₀ γ = n ∧
      P₀ γ = g ∧ F₀ γ = χ := by
  simp [block,TimeCX.onSupport,and_assoc]

theorem isolate (C : C₀) (n : ℕ) (g : A3) (χ : AddChar G₀ ℂ) :
    ∃ (b : G₀) (u' : U3), (∀ i, ‖u' i‖ = ‖u i‖) ∧
      ‖∑ γ ∈ B₀ C n g χ, W₀ γ‖ ≤ ‖costCoeff hd Q ε h p x w η b u' v θ C n‖ := by
  let T := (S₀ C).filter (fun γ => Z₀ γ = n)
  obtain ⟨b,hb⟩ := select_character (T.filter (fun γ => P₀ γ = g)) F₀ W₀ χ
  simp_rw [← rescale_cover hd Q ε h p x w η a u v θ b] at hb
  obtain ⟨y,hy,hz⟩ := select_three T P₀ (M₀ (a+b) u 1 v θ) g
  simp_rw [← rescale_input hd Q ε h p x w η (a+b) u v θ y] at hz
  exact ⟨a+b,y*u,fun i => by rw [Pi.mul_apply,norm_mul,hy,one_mul],hb.trans hz⟩

set_option maxHeartbeats 1800000 in
/-- One uniform upper bound controls the exact class. In applications to
vacant samples, the right side is independent of the selected cover. -/
theorem necessary_block (ht : P3dartS)
    (h2 : T2 hd ε h) (h3 : T3 hd ε h) (hx : OK (L₀).K ε p x)
    (hg : (L₀).block.g < x.t) (hn : x.t < x.P.S.card)
    (hu : u ≠ 0) (hU : ∀ j, ‖u j‖ ≤ (L₀).K.ρu) (hv : v ∈ InterpLog.tube (L₀).K.rv)
    (hw : x.P.live w) (hm : maskBare x.P x.n x.T w ≠ 0)
    (hη : η.1 ∈ indepSets x.P.G x.P.S)
    (C : C₀) (q : D8.Dart x) (hq : Sum.inr q ∈ C.val) (n : ℕ) (g : A3) (χ : AddChar G₀ ℂ)
    (D : ℝ) (hD : ∀ b : G₀, scoreE hd Q ε h p x w η b ≤ D) :
    SCCube.b20C (δK hd ε h) * (Real.exp (δK hd ε h * C.val.card) *
      (Real.exp (L₀).K.ν ^ n * ‖∑ γ ∈ B₀ C n g χ, W₀ γ‖)) ^ 2 ≤
        (D0.tolerance hd ε h).χ * D / 8 := by
  obtain ⟨b,u',he,hle⟩ := isolate hd Q ε h p x w η a u v θ C n g χ
  have hu' : u' ≠ 0 := by
    intro hz
    apply hu
    funext j
    exact norm_eq_zero.mp (by rw [← he,hz,Pi.zero_apply,norm_zero])
  have hbound := necessary hd Q ε h p x w η b u' v θ ht h2 h3 hx hg hn hu'
    (fun i => (he i).trans_le (hU i)) hv hw hm hη C q hq n
  refine le_trans ?_ (hbound.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hD b) (D0.tolerance_pos hd ε h).1.le) (by norm_num)))
  unfold modeLoad
  have hR := pow_nonneg (Real.exp_pos (L₀).K.ν).le n
  have hE := (Real.exp_pos (δK hd ε h * C.val.card)).le
  refine mul_le_mul_of_nonneg_left ?_ (V2CX.b20_pos hd ε h).le
  exact pow_le_pow_left₀ (mul_nonneg hE (mul_nonneg hR (norm_nonneg _)))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle hR) hE) 2

end Exact
end CritFPTAS.CA1V2J.P16.P16K2Skeptic.DartCX.Spectrum
end
