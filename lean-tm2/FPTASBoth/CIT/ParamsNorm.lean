import FPTASBoth.CIT.Params
import FPTASBoth.LA.Poly

/-! The two norms used by coreArr can be computed from the packed
whitening matrices. Their magnitudes on actual cuts follow from the
cut lookup estimate, even at indices outside the array. -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS CritFPTAS.CITN

namespace FPTASBoth.HardInput.CIT

namespace Parameter

def normRaw (W : LA.Mat) : ℚ :=
  (LA.sumQ W.length fun i => LA.sumQ W.length fun j => |LA.readM W i j|) + 1

theorem norm_eq {n d : ℕ} (c : CutD (Fin n) d) : normRaw (LA.mat c.W) = wNorm c := by
  simp only [normRaw,LA.length_mat,LA.sumQ_eq,LA.readM_eq,wNorm]

theorem abs_poly {A : Type} {e : A ↪ List Bool} {q : A → ℚ}
    (hq : ComputableInPolyTime q e encRat) :
    ComputableInPolyTime (fun x => |q x|) e encRat := by
  refine (ite_decide (rat_le' (const 0) hq) hq (rat_neg' hq)).of_enc_eq ?_
  intro x
  apply congrArg encRat
  by_cases hh : 0 ≤ q x
  · rw [if_pos hh,abs_of_nonneg hh]
  · rw [if_neg hh,abs_of_neg (lt_of_not_ge hh)]

theorem norm_poly : ComputableInPolyTime normRaw LA.encMat encRat := by
  have hW : ComputableInPolyTime (fun W : LA.Mat => W) LA.encMat LA.encMat :=
    ComputableInPolyTime.id'
  have hi := ComputableInPolyTime.fst LA.encMat encUnary
  have hj := ComputableInPolyTime.fst (encProd LA.encMat encUnary) encUnary
  have hk := ComputableInPolyTime.snd (encProd LA.encMat encUnary) encUnary
  have ha := abs_poly (LA.readM_poly hj.fst' hj.snd' hk)
  have hs := LA.sumQ_poly (f := fun z : LA.Mat × ℕ => fun j =>
    |LA.readM z.1 z.2 j|) (length_list' hi) ha
  exact rat_add' (LA.sumQ_poly (f := fun W i =>
    LA.sumQ W.length fun j => |LA.readM W i j|) (length_list' hW) hs) (const 1)

end Parameter

variable {E A : Type} {e : A ↪ List Bool} {σ : E → A}
    {n h nK t : E → ℕ} {η : E → ℚ} {d : ℕ}

theorem wNorm_realize {c : ∀ x, CutD (Fin (n x)) d}
    (hw : Realize e σ LA.encMat (fun x => LA.mat (c x).W)) :
    Realize e σ encRat (fun x => wNorm (c x)) := by
  simpa only [Parameter.norm_eq] using hw.post Parameter.norm_poly

/-- The MA3 parameter of the exact coreArr call. Only the actual packed
matrices, the layer indicator and the unary counts need to be supplied.
The two norm ceilings and their value bounds are derived here. -/
theorem coreMA3_realize (p : Prec) (P : ∀ x, DirectedProblem (Fin (n x)) d)
    (hn : Realize e σ encUnary n) (hh : Realize e σ encUnary h)
    (hx : Realize e σ encUnary (fun x => Xb (n x) (h x) (η x)))
    (hk : Realize e σ encUnary nK)
    (hl : Realize e σ encBool (fun x => decide (t x + 1 = h x)))
    (ha : Realize e σ LA.encMat (fun x => LA.mat (cutAt (P x)
      (citCuts (P x) (mkPar p (n x) (h x) (η x)) (h x)) (t x + 1)).W))
    (hb : Realize e σ LA.encMat (fun x => LA.mat (cutAt (P x)
      (citCuts (P x) (mkPar p (n x) (h x) (η x)) (h x)) (t x)).W)) :
    Realize e σ encUnary (fun x =>
      let q := mkPar p (n x) (h x) (η x)
      let cu := citCuts (P x) q (h x)
      let wa := if decide (t x + 1 = h x) then 1 else wNorm (cutAt (P x) cu (t x + 1))
      q.MA3 (nK x : ℚ) wa (wNorm (cutAt (P x) cu (t x)))) := by
  let cu (x : E) := citCuts (P x) (mkPar p (n x) (h x) (η x)) (h x)
  let wa (x : E) := if decide (t x + 1 = h x) then 1 else wNorm (cutAt (P x) (cu x) (t x + 1))
  let wb (x : E) := wNorm (cutAt (P x) (cu x) (t x))
  have hr : Realize e σ encRat wa := by
    have hh₁ := ComputableInPolyTime.fst encBool encRat
    have hh₂ := ComputableInPolyTime.snd encBool encRat
    exact (hl.pair (wNorm_realize ha)).post
      (ComputableInPolyTime.ite hh₁ (const 1) hh₂)
  have hca := Parameter.norm_bound p P hn.unaryAmount hh.unaryAmount hx.unaryAmount
    (fun x => t x + 1)
  have hcb := Parameter.norm_bound p P hn.unaryAmount hh.unaryAmount hx.unaryAmount t
  refine MA3_realize (a := wa) (b := wb) p hn hh hx hk hr (wNorm_realize hb)
    ?_ hcb ?_ (fun x => (CITN.N.cuts_core_wNorm_pos _).le)
  · apply (hca.add (.const 1)).mono
    intro x
    unfold wa
    split
    · simpa only [Nat.ceil_one] using (Nat.le_add_left 1
        ⌈wNorm (cutAt (P x) (cu x) (t x + 1))⌉₊)
    · exact Nat.le_add_right _ _
  · intro x
    unfold wa
    split
    · exact zero_le_one
    · exact (CITN.N.cuts_core_wNorm_pos _).le

#print axioms wNorm_realize
#print axioms coreMA3_realize
end FPTASBoth.HardInput.CIT
