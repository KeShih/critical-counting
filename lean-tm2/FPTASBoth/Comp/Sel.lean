import FPTASBoth.Comp.SelSize
import FPTASBoth.LA.LDLPoly
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeOptionPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives

/-! One Frontier machine for the variable-width projector selection.
Only fuel and runtime array indices are unary. -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

namespace FPTASBoth.HardInput.Store.CompAlg

variable {X : Type} {e : X ↪ List Bool}

namespace Sel

open FPTASBoth.LA

variable {A Q : X → Mat} {c : X → Vec} {θ : X → ℚ} {N i : X → ℕ}

theorem traceSq_poly (hA : ComputableInPolyTime A e encMat) :
    ComputableInPolyTime (fun x => traceSq (A x)) e encRat := by
  have ha := hA.comp (ComputableInPolyTime.fst e encUnary)
  have hi := ComputableInPolyTime.snd e encUnary
  exact sumQ_poly (f := fun z j => dot (row (A z) j) (col (A z) j)) (length_list' hA)
    (dot_poly (row_poly ha hi) (col_poly ha hi))

theorem ray_poly (hA : ComputableInPolyTime A e encMat)
    (hc : ComputableInPolyTime c e encVec) :
    ComputableInPolyTime (fun x => ray (A x) (c x)) e encRat :=
  rat_div' (dot_poly hc (mulVec_poly hA hc)) (dot_poly hc hc)

theorem improve_poly :
    ComputableInPolyTime (fun p : (Mat × Option ℕ) × ℕ => improve p.1.1 p.1.2 p.2)
      (encProd (encProd encMat (encSilentOption encUnary)) encUnary)
      (encSilentOption encUnary) := by
  have hp := ComputableInPolyTime.fst (encProd encMat (encSilentOption encUnary)) encUnary
  have hi := ComputableInPolyTime.snd (encProd encMat (encSilentOption encUnary)) encUnary
  have hnew := (optionSome encUnary).comp hi
  have hc := col_poly hp.fst' hi
  have hd := col_poly hp.fst' (optionGetDWithInput hp.snd' (const 0))
  have ht := rat_lt' (ray_poly hp.fst' hd) (ray_poly hp.fst' hc)
  exact ComputableInPolyTime.ite (rat_eq' (dot_poly hc hc) (const 0)) hp.snd'
    (ComputableInPolyTime.ite (optionIsSome hp.snd')
      (ComputableInPolyTime.ite ht hnew hp.snd') hnew)

theorem winner_poly : ComputableInPolyTime winner encMat (encSilentOption encUnary) := by
  have ha : ComputableInPolyTime (fun A : Mat => A) encMat encMat :=
    ComputableInPolyTime.id'
  have hn := length_list' ha
  refine foldlWith_of_bounded_growth (step := improve) (encA := encUnary)
    ha (unary_range' hn) (const none) improve_poly hn.polyBounded ?_
  intro A a i hi
  have hlt := List.mem_range.mp hi
  have h : improve A a i = a ∨ improve A a i = some i := by
    simp only [improve]
    split_ifs <;> simp
  rcases h with h|h
  · rw [h]
    exact Nat.le_add_right _ _
  · rw [h]
    simp only [encSilentOption_some,List.length_cons,encUnary_apply,List.length_replicate]
    omega

theorem normInf_poly : ComputableInPolyTime normInf encVec encRat := by
  have h : ComputableInPolyTime (fun q : ℚ => |q|) encRat encRat :=
    (rat_max.comp (ComputableInPolyTime.id'.prod rat_neg)).of_enc_eq
      fun q => congrArg encRat (abs_eq_max_neg (a := q))
  exact rat_listMaxD.comp ((const 0).prod (ComputableInPolyTime.map h))

theorem grid_poly (hN : ComputableInPolyTime N e encNat)
    (hc : ComputableInPolyTime c e encVec) :
    ComputableInPolyTime (fun x => grid (N x) (c x)) e encVec := by
  have hp := ComputableInPolyTime.fst e encUnary
  have hj := ComputableInPolyTime.snd e encUnary
  have hn := rat_natCast.comp (hN.comp hp)
  exact tab_poly (f := fun z j => (⌊(N z : ℚ) * readV (c z) j⌋ : ℚ) / N z)
    (length_list' hc)
    (rat_div' (rat_intCast.comp (rat_floor' (rat_mul' hn (readV_poly (hc.comp hp) hj)))) hn)

theorem proposed_poly (hA : ComputableInPolyTime A e encMat)
    (hQ : ComputableInPolyTime Q e encMat) (hN : ComputableInPolyTime N e encNat)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun z => proposed (A z) (Q z) (N z) (i z)) e encVec := by
  have hc := col_poly hA hi
  exact mulVec_poly hQ (grid_poly hN (scaleVec_poly (rat_inv.comp (normInf_poly.comp hc)) hc))

theorem pick_poly (hC : ComputableInPolyTime A e encMat)
    (hθ : ComputableInPolyTime θ e encRat) (hN : ComputableInPolyTime N e encNat)
    (hQ : ComputableInPolyTime Q e encMat) :
    ComputableInPolyTime (fun z => pick (A z) (θ z) (N z) (Q z)) e
      (encSilentOption encVec) := by
  have hr := length_list' hQ
  have ha := mul_poly hr (mul_poly hr hQ hC) hQ
  have hj := winner_poly.comp ha
  have hb := proposed_poly ha hQ hN (optionGetDWithInput hj (const 0))
  have htest := rat_le' (traceSq_poly ha) hθ
  exact ComputableInPolyTime.ite htest (const none)
    (ComputableInPolyTime.ite (optionIsSome hj)
      (ComputableInPolyTime.ite (rat_eq' (dot_poly hb hb) (const 0)) (const none)
        ((optionSome encVec).comp hb)) (const none))

theorem advance_poly {s : X → Cut} {o : X → Option Vec}
    (hs : ComputableInPolyTime s e encCut)
    (ho : ComputableInPolyTime o e (encSilentOption encVec)) :
    ComputableInPolyTime (fun z => advance (s z) (o z)) e encCut := by
  have hb := optionGetDWithInput ho (const [])
  have hbs := listAppend' hs.snd' (cons' hb (const []))
  exact ComputableInPolyTime.ite (optionIsSome ho)
    ((projRankOne_poly hs.fst' hb).prod hbs) hs

theorem step_poly : ComputableInPolyTime (fun p : Par × Cut => step p.1 p.2)
    (encProd encPar encCut) encCut := by
  have hp := ComputableInPolyTime.fst encPar encCut
  have hs := ComputableInPolyTime.snd encPar encCut
  exact advance_poly hs (pick_poly hp.fst' hp.snd'.fst' hp.snd'.snd' hs.fst')

end Sel

/-- Variable dimension, variable binary denominator, variable unary fuel. -/
theorem select_poly {C : X → LA.Mat} {θ : X → ℚ} {N f : X → ℕ}
    (hC : ComputableInPolyTime C e LA.encMat) (hθ : ComputableInPolyTime θ e encRat)
    (hN : ComputableInPolyTime N e encNat) (hf : ComputableInPolyTime f e encUnary) :
    ComputableInPolyTime (fun x => select (C x) (θ x) (N x) (f x)) e encCut := by
  obtain ⟨D,hD⟩ := Sel.raw_bound
  have hr := length_list' hC
  have hL : PolyBounded (fun x => (e x).length) (fun x => Nat.size (N x)) := by
    simpa only [encNat_apply,Nat.size_eq_bits_len] using hN.polyBounded_length
  have hp : ComputableInPolyTime (fun x => (LA.LDL.square (C x), θ x, N x)) e Sel.encPar :=
    (LA.LDL.square_poly.comp hC).prod (hθ.prod hN)
  have hi : ComputableInPolyTime (fun x => Sel.start (C x).length) e encCut :=
    (LA.ident_poly hr).prod (const [])
  exact iterateWith (step := Sel.step) hp hf hi Sel.step_poly
    (Sel.cap_poly D hr.polyBounded hL hf.polyBounded)
    (fun x k hk => hD (C x) (θ x) (N x) (f x) k hk)

theorem select_raw : ComputableInPolyTime
    (fun p : (LA.Mat × ℚ × ℕ) × ℕ => select p.1.1 p.1.2.1 p.1.2.2 p.2)
    (encProd Sel.encPar encUnary) encCut := by
  have hp := ComputableInPolyTime.fst Sel.encPar encUnary
  exact select_poly hp.fst' hp.snd'.fst' hp.snd'.snd' (ComputableInPolyTime.snd _ _)

#print axioms Sel.winner_poly
#print axioms Sel.pick_poly
#print axioms Sel.step_poly
#print axioms select_poly
#print axioms select_raw

end FPTASBoth.HardInput.Store.CompAlg
