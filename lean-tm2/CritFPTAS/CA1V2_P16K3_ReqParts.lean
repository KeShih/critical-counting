import CritFPTAS.CA1V2_P16K3_ReqEdges

/-! Local prices for canonical parts. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRead
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 P16K P16K2 P16K2S
open scoped Classical
open altAgy altAgy.W2 altAgyR2 ConcreteD
set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 4096
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
  (v : ℂ) (H : Fin (x.t+1) → ℝ)
local notation "L₀" => (plan hd Q ε h)
local notation "U₀" => (unitFixedRow L₀ p x w hd η)
local notation "C₀" => (D8.placements L₀ p x w)
local notation "f₀" => (canonPart L₀ p)
local notation "A₀" => (P7.Active L₀ p x w hd (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)))
local notation "F₀" => (D6.auxiliary x w L₀ (D6.Draw.status (D6.observed x L₀ p η)))
local notation "Y₀" => (Readers.atTail L₀ p x η a (Prod.snd (Prod.snd (Prod.snd (P8.basePoint L₀ p x)))))
local notation "s₀" => (D0.small hd ε)
local notation "r₀" => (D0.tube hd ε h)
local notation "H₀" => (terminalCharge hd Q ε h p x w η)

def offRoot (e : P7.Entry d) (b : D6.Index d x.t) : ℝ :=
  if U₀ e = 0 then 0 else if (F₀).stat b then Real.exp (s₀ * (b.len : ℝ)) else
  (match e.2.1.term with
   | .n16A r => Real.exp (-((D0.stops hd ε h).δW * r))
   | .n16E r => Real.exp (-((D0.stops hd ε h).δW * r))
   | _ => 1) * Real.exp (s₀ * (b.len : ℝ) / 2)

/-- Retain both the discounted cap and the actual forecast atom. -/
def offFore (e : P7.Entry d) : ℝ :=
  min ‖U₀ e‖ (match D6.index x e.1 e.2 with
    | none => 0
    | some i => offRoot hd Q ε h p x w η e i *
        (C_chan hd ε h * (Real.exp (s₀ * (i.len : ℝ) / 2) * (rate hd ε h)⁻¹)))

def offPrice (e : P7.Entry d) : ℝ :=
  if e.2.1.term = .z4 then 1 else
  if e.2.1.ch = .stop then ReqStop.row hd Q ε h p x w η H e else
  if e.2.1.ch = .fore then offFore hd Q ε h p x w η e else
    Real.exp (-(H₀ (ReqStop.issuer x e))) * min ‖U₀ e‖ (shortPrice hd ε h e.2.1)

local notation "P₀" => (offPrice hd Q ε h p x w η H)
local notation "E₀" => (edgePrice hd Q ε h p x w)
local notation "G₀" => (targets hd Q ε h p x)

def rowUsed (e : P7.Entry d) : Prop :=
  U₀ e ≠ 0 ∧ (e.2.1.term = .z4 →
    ∃ B, B ⊆ D8.roots L₀ x (P7.ask x w hd e) ∧
      P8.Sparse L₀ x (P7.ask x w hd e) (D8.stopped L₀ x (P7.ask x w hd e) B) ∧
      unitChange L₀ p x η (P7.ask x w hd e) B v ≠ 0)

local notation "R₀" => (rowUsed hd Q ε h p x w η v)

def partOuter (I : Part d x.t) : ℝ :=
  r₀ ^ degTotal I.intrinsic * Real.exp r₀ ^ I.cost *
    ‖D9.replay L₀ p x w Y₀ false I * D8.coverFactor L₀ p x w Y₀ I‖

local notation "O₀" => (partOuter hd Q ε h p x w η a)

def OuterInvariant : Prop :=
  ∀ ⦃c l⦄, c ∈ C₀ → l ∈ C₀ → ∀ ⦃I J⦄, I ∈ c → J ∈ l → f₀ I = f₀ J → O₀ I = O₀ J

def outerValue (t : CanonPart d x.t) : ℝ :=
  if ht : ∃ I : Part d x.t, (∃ c ∈ C₀, I ∈ c) ∧ f₀ I = t then O₀ ht.choose else 0

def partW (t : CanonPart d x.t) : ℝ :=
  if ∀ q ∈ D4.rows t.core.recd, R₀ (t.core.recd,q) then
    outerValue hd Q ε h p x w η a t *
      ∏ j : Fin (D4.rows t.core.recd).length,
        P₀ (t.core.recd,(D4.rows t.core.recd).get j)
  else 0

local notation "W₀" => (partW hd Q ε h p x w η a v H)

theorem offRoot_nn (e : P7.Entry d) (j : D6.Index d x.t) :
    0 ≤ offRoot hd Q ε h p x w η e j := by
  unfold offRoot
  split_ifs
  · exact le_rfl
  · exact (Real.exp_pos _).le
  · refine mul_nonneg ?_ (Real.exp_pos _).le
    cases e.2.1.term <;> positivity

theorem offFore_nn (e : P7.Entry d) : 0 ≤ offFore hd Q ε h p x w η e := by
  unfold offFore
  refine le_min (norm_nonneg _) ?_
  split
  · exact le_rfl
  · exact mul_nonneg (offRoot_nn ..) (mul_nonneg (C_chan_pos hd ε h).le
      (mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr (rate_pos hd ε h).le)))

theorem offFore_le (e : P7.Entry d) : offFore hd Q ε h p x w η e ≤ ‖U₀ e‖ :=
  min_le_left _ _

theorem offPrice_fore_le (e : P7.Entry d) (hch : e.2.1.ch = .fore) (hz : e.2.1.term ≠ .z4) :
    P₀ e ≤ ‖U₀ e‖ := by
  have hs : e.2.1.ch ≠ .stop := by rw [hch]; decide
  rw [offPrice,if_neg hz,if_neg hs,if_pos hch]
  exact offFore_le ..

theorem offPrice_z4_exists (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome) :
    ∃ b : ℕ → ℝ, (∀ i, 0 ≤ b i) ∧
      (∑ i ∈ range (x.t+1), b i ^ 2 ≤ C_Z2_D0 hd ε h * scoreE hd Q ε h p x w η a) ∧
      ∀ (J : Fin (x.t+1) → ℝ) (e : P7.Entry d), e.2.1.term = .z4 → e.2.1.ch = .fore →
        offPrice hd Q ε h p x w η J e * edgeCap hd Q ε h p x w e ≤
          zRestricted hd Q ε h p x w e * b e.2.1.pos := by
  refine ⟨geomStar hd Q ε h x w,geomStar_nn hd Q ε h x w,
    geomStar_sq hd Q ε h p x w η a ht hw,?_⟩
  intro J e hz hf
  rw [offPrice,if_pos hz,one_mul]
  exact edgeCap_fore hd Q ε h p x w e hf

theorem offPrice_nn (e : P7.Entry d) : 0 ≤ P₀ e :=
  ite_nonneg zero_le_one (ite_nonneg (ReqStop.row_nn ..) (ite_nonneg (offFore_nn ..)
    (mul_nonneg (Real.exp_pos _).le (le_min (norm_nonneg _) (shortPrice_nn ..)))))

theorem partOuter_nn (I : Part d x.t) : 0 ≤ O₀ I :=
  mul_nonneg (mul_nonneg (pow_nonneg (D0.tube_pos hd ε h).le _)
    (pow_nonneg (Real.exp_pos _).le _)) (norm_nonneg _)

theorem partW_nn (t : CanonPart d x.t) : 0 ≤ W₀ t := by
  refine ite_nonneg (mul_nonneg ?_ (prod_nonneg fun _ _ => offPrice_nn ..)) le_rfl
  unfold outerValue
  split
  · exact partOuter_nn ..
  · exact le_rfl

theorem partW_splive {I : Part d x.t} (hp : W₀ (f₀ I) ≠ 0)
    (q : D4.Inc d) (hq : q ∈ D4.rows I.recd) :
    U₀ (I.recd,q) ≠ 0 ∧ (q.1.term = .z4 →
      ∃ B, B ⊆ D8.roots L₀ x (P7.ask x w hd (I.recd,q)) ∧
      P8.Sparse L₀ x (P7.ask x w hd (I.recd,q)) (D8.stopped L₀ x (P7.ask x w hd (I.recd,q)) B) ∧
      unitChange L₀ p x η (P7.ask x w hd (I.recd,q)) B v ≠ 0) := by
  unfold partW at hp
  split at hp
  · rename_i hq'
    exact hq' q hq
  · exact False.elim (hp rfl)

theorem partW_live {I : Part d x.t} (hp : W₀ (f₀ I) ≠ 0)
    (q : D4.Inc d) (hq : q ∈ D4.rows I.recd) :
    U₀ (I.recd,q) ≠ 0 ∧ (q.1.term = .z4 →
      ∃ B, unitChange L₀ p x η (P7.ask x w hd (I.recd,q)) B v ≠ 0) := by
  obtain ⟨hu,hb⟩ := partW_splive hd Q ε h p x w η a v H hp q hq
  refine ⟨hu, fun hz => ?_⟩
  obtain ⟨B,_,_,hn⟩ := hb hz
  exact ⟨B,hn⟩

theorem outerValue_eq (houter : OuterInvariant hd Q ε h p x w η a)
    {c : List (Part d x.t)} (hc : c ∈ C₀) {I : Part d x.t} (hI : I ∈ c) :
    outerValue hd Q ε h p x w η a (f₀ I) = O₀ I := by
  have he : ∃ J : Part d x.t, (∃ l ∈ C₀, J ∈ l) ∧ f₀ J = f₀ I := ⟨I,⟨c,hc,hI⟩,rfl⟩
  rw [outerValue,dif_pos he]
  obtain ⟨l,hl,hJ⟩ := he.choose_spec.1
  exact houter hl hc hJ hI he.choose_spec.2

theorem partW_le (houter : OuterInvariant hd Q ε h p x w η a)
    {c : List (Part d x.t)} (hc : c ∈ C₀) {I : Part d x.t} (hI : I ∈ c) :
    W₀ (f₀ I) ≤ O₀ I * ∏ j : Fin (D4.rows I.recd).length, P₀ (I.recd,(D4.rows I.recd).get j) := by
  rw [partW,outerValue_eq hd Q ε h p x w η a houter hc hI]
  split
  · exact le_rfl
  · exact mul_nonneg (partOuter_nn ..) (prod_nonneg fun _ _ => offPrice_nn ..)

theorem partW_eq (houter : OuterInvariant hd Q ε h p x w η a)
    {c : List (Part d x.t)} (hc : c ∈ C₀) {I : Part d x.t} (hI : I ∈ c)
    (hused : ∀ e ∈ P7.ordered x c, R₀ e) :
    W₀ (f₀ I) = O₀ I * ∏ j : Fin (D4.rows I.recd).length, P₀ (I.recd,(D4.rows I.recd).get j) := by
  have hu : ∀ q ∈ D4.rows I.recd, R₀ (I.recd,q) := fun q hq =>
    hused _ (List.mem_flatMap.mpr ⟨I,hI,List.mem_map.mpr ⟨q,hq,rfl⟩⟩)
  rw [partW,outerValue_eq hd Q ε h p x w η a houter hc hI,if_pos (show ∀ q ∈ D4.rows (f₀ I).core.recd, R₀ ((f₀ I).core.recd,q) from hu)]
  rfl

theorem active_iff {e : P7.Entry d} (hu : U₀ e ≠ 0) : A₀ e ↔ e.2.1.term = .z4 := by
  refine ⟨fun h => h.2.1,fun hz => ?_⟩
  by_contra hh
  apply hu
  unfold unitFixedRow
  cases D6.index x e.1 e.2 <;> simp [hz,hh]

theorem combine_eq (c : List (Part d x.t)) (hi : Function.Injective (fun i : Fin c.length => f₀ (c.get i)))
    (o : P7.Occ x c) (hu : U₀ ((P7.ordered x c).get o) ≠ 0) :
    let e := (P7.ordered x c).get o
    P₀ e * (if A₀ e then ∑ j : Fin c.length, E₀ (G₀ c) e (f₀ (c.get j)) else 1) =
      capped hd Q ε h p x w η H c o := by
  let e := (P7.ordered x c).get o
  have ha := active_iff hd Q ε h p x w η hu
  dsimp only [capped,offPrice]
  by_cases hz : ((P7.ordered x c).get o).2.1.term = .z4
  · simp only [if_pos (ha.mpr hz),if_pos hz,one_mul]
    exact edgePrice_sum_get hd Q ε h p x w c hi e
  · simp only [if_neg (mt ha.mp hz),if_neg hz,mul_one]
    rfl

end CritFPTAS.CA1V2J.P16.P16K3.ReqRead
end
