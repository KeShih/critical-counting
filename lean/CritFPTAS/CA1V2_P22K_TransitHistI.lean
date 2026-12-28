import CritFPTAS.CA1V2_P22K_TransitI
import CritFPTAS.CA1V2_P22K_A2_2b1_cx
import CritFPTAS.CA1V2_P22K_A2_2b2_cx
import CritFPTAS.CA1V2_P22K_FacReplay_cx

/-! P22, retiming of the individual histories, words.md:142. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A1.P2.Transit.Run
open Finset AH AH.N ReadoutAsm CA2 SC.Phi SC.Words P21 P3.Cut
open SC.Phi.N.lemmaB_inj_aux P7.Shuffle P16.altAgy.W2 A22.Back
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
variable {d m t : ℕ}

/-- The two permanent sets agree on the buffered interval, sentinels included. -/
structure Chart (g t k : ℕ) (z : D2.Span) (P Q : Finset ℕ) : Prop where
  room : ReplayCx.Room g t k z
  pins : ∀ i, z.1 - g ≤ i → i ≤ min t (z.2 + g) → (i ∈ P ↔ i+k ∈ Q)

def turn {α : Type} (rev : Bool) (R : α → α → Prop) (a b : α) : Prop :=
  if rev then R b a else R a b

def ItemMatch (k : ℕ) (a b : CA2.Replay d t) : Prop :=
  (∀ v, Item.wd v ∈ b.work ↔ ∃ u, Item.wd u ∈ a.work ∧ shW k u = v) ∧
  (∀ j, Paid b j ↔ ∃ i, Paid a i ∧ i+k = j) ∧
  (∀ s, s ∈ attached b.work ↔ ∃ r ∈ attached a.work, shR k r = s)

def Bench (g R k : ℕ) (z : D2.Span) (a b : CA2.Replay d t) : Prop :=
  b.src = srcShift k a.src ∧ ItemMatch k a b ∧
  (b.fixed.filter fun u => D4.enclosed (spanShift k z) u &&
    !decide (Disjoint (D2.support R b.src) (Icc u.1 u.2))) =
  (a.fixed.filter fun u => D4.enclosed z u &&
    !decide (Disjoint (D2.support R a.src) (Icc u.1 u.2))).map (spanShift k)

def Ident (a b : CA2.Replay d t) : Prop :=
  b.src = a.src ∧ b.work = a.work ∧ b.fixed = a.fixed ∧ D4.blockers b = D4.blockers a ∧
  List.Forall₂ (StepShift 0) a.steps b.steps

abbrev piece (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
    (i : Path.Index d x.t) (B : D4.Block d) :=
  D4.restrictTo L.block.g p.R (runAt L p x w i) B

section
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)

def Recover : Prop :=
  OK (L₀).K ε p x → ∀ (v : Word d x.t), x.P.live v → ∀ (σ : Equiv.Perm ℕ),
  ∀ (i j : Path.Index d x.t) (c c' : List (Part d x.t)),
    (i,c) ∈ Occurrence.placed L₀ p x v → (j,c') ∈ Occurrence.placed L₀ p x v →
    (∀ I ∈ c, ∀ i : Fin x.t, I.recd.base.first ≤ i.val → i.val ≤ I.recd.base.last →
      σ I.recd.base.first + i.val < x.t + I.recd.base.first) →
    (∀ I ∈ c', ∀ i : Fin x.t, I.recd.base.first ≤ i.val → i.val ≤ I.recd.base.last →
      σ I.recd.base.first + i.val < x.t + I.recd.base.first) →
    ∀ hs hs' : List (CA2.Replay d x.t), hs.Perm hs' → List.Forall₂ (Hist σ) c hs → List.Forall₂ (Hist σ) c' hs' →
    (i,c.map Part.hist) = (j,c'.map Part.hist)

def ProjectOne : Prop :=
  OK (L₀).K ε p x → ∀ (v : Word d x.t), x.P.live v →
  ∀ (bs : List (D4.Block d)) (i : Gp L₀ p x v bs) (B : D4.Block d), B ∈ bs →
  ∃ j : Gp L₀ p x v [B], Ident (piece L₀ p x v i.val B) (piece L₀ p x v j.val B)

def JoinTwo : Prop :=
  OK (L₀).K ε p x → ∀ (v : Word d x.t), x.P.live v →
  ∀ (bs cs : List (D4.Block d)) (i : Gp L₀ p x v bs) (j : Gp L₀ p x v cs),
    Separated L₀ bs cs → ClearFree L₀ x v bs → ClearFree L₀ x v cs →
    ∃ u : Gp L₀ p x v (mergeBlocks bs cs),
      (∀ B ∈ bs, Ident (piece L₀ p x v i.val B) (piece L₀ p x v u.val B)) ∧
      (∀ B ∈ cs, Ident (piece L₀ p x v j.val B) (piece L₀ p x v u.val B))

def Setup : Prop :=
  OK (L₀).K ε p x → ∀ (v w : Word d x.t), x.P.live v → x.P.live w →
  ∀ (B : D4.Block d) (i : Gp L₀ p x v [B]) (rev : Bool) (k : ℕ) (z : D2.Span),
    B.span = (if rev then spanShift k z else z) →
    turn rev (Chart (L₀).block.g x.t k z) (permanents x.P v) (permanents x.P w) →
    ∃ r : Recipe d x.t, r.Valid ∧
      turn rev (Bench (L₀).block.g p.R k z)
        (CA1V2J.start L₀ p x (permanents x.P v) i.val.1.src)
        (CA1V2J.start L₀ p x (permanents x.P w) r.src)

def Simulate : Prop :=
  OK (L₀).K ε p x → ∀ (v w : Word d x.t), x.P.live v → x.P.live w →
  ∀ (B : D4.Block d) (i : Gp L₀ p x v [B]) (rev : Bool) (k : ℕ) (z : D2.Span),
    B.span = (if rev then spanShift k z else z) →
    turn rev (Chart (L₀).block.g x.t k z) (permanents x.P v) (permanents x.P w) →
    ∀ r : Recipe d x.t, r.Valid →
    turn rev (Bench (L₀).block.g p.R k z)
      (CA1V2J.start L₀ p x (permanents x.P v) i.val.1.src)
      (CA1V2J.start L₀ p x (permanents x.P w) r.src) →
    ∃ j ∈ Path.indices L₀ p x (permanents x.P w), j.1 = r ∧
      turn rev (ItemMatch k) (runAt L₀ p x v i.val) (runAt L₀ p x w j) ∧
      turn rev (List.Forall₂ (StepShift k))
        (runAt L₀ p x v i.val).steps (runAt L₀ p x w j).steps

end
end CritFPTAS.CA1V2J.P22.K.A1.P2.Transit.Run
end
