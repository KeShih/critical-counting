import FPTASBoth.Comp.Emit
import FPTASBoth.Comp.MixRow
import FPTASBoth.Comp.Sel

/-! Build the ordered list of cuts. A machine receives the full list of
previous cuts. Its length gives the next cut number, including for an empty
list. The number of stages and the state bound are both computed from the
original input. -/
open CritFPTAS CritFPTAS.CompC CritFPTAS.MSA
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
namespace FPTASBoth.HardInput.Store.CompAlg.MixRow

def shifted (N : ℕ) (η : ℚ) (C : Mat) : Mat :=
  LA.tabMat C.length C.length fun i j =>
    (⌊(N : ℚ) * ((LA.readM C i j + LA.readM C j i)/2)⌋ : ℚ) / N +
      if i = j then η else 0

theorem shifted_eq {r : ℕ} (N : ℕ) (η : ℚ) (C : Matrix (Fin r) (Fin r) ℚ) :
    shifted N η (LA.mat C) = LA.mat (shiftQ N η C) := by
  simp only [shifted,LA.length_mat,LA.tabMat_eq,LA.readM_eq]
  apply congrArg (LA.mat (m := r) (n := r))
  funext i j
  simp only [shiftQ,matA_eq,symRound,Fin.ext_iff]

theorem shifted_poly {X : Type} {e : X ↪ List Bool} {N : X → ℕ} {η : X → ℚ} {C : X → Mat}
    (hn : ComputableInPolyTime N e encNat) (he : ComputableInPolyTime η e encRat)
    (hc : ComputableInPolyTime C e encM) :
    ComputableInPolyTime (fun x => shifted (N x) (η x) (C x)) e encM := by
  have hz := ComputableInPolyTime.fst (encProd e encUnary) encUnary
  have hi := hz.snd'
  have hj := ComputableInPolyTime.snd (encProd e encUnary) encUnary
  have hx := hc.comp hz.fst'
  have hd := rat_natCast.comp (hn.comp hz.fst')
  have hav := rat_div' (rat_add' (LA.readM_poly hx hi hj) (LA.readM_poly hx hj hi)) (const 2)
  exact LA.tabMat_poly (f := fun x i j =>
    (⌊(N x : ℚ) * ((LA.readM (C x) i j + LA.readM (C x) j i)/2)⌋ : ℚ) / N x +
      if i = j then η x else 0) (length_list' hc) (length_list' hc)
    (rat_add' (rat_div' (rat_intCast.comp (rat_floor' (rat_mul' hd hav))) hd)
      (ite_decide (hi.decide_eq' hj) (he.comp hz.fst') (const 0)))

variable {d : ℕ} (K : MSAConsts d) (b : Bool)

def rowTable (z : Row K) :=
  MSARun.tabsR K (Fin (visit K z).x.n) (problem (visit K z))
    (visit K z).x.n (epsN (visit K z).x.m) z.2.val

def rowSupp (z : Row K) :=
  MSARun.sEsR K (Fin (visit K z).x.n) (problem (visit K z))
    (visit K z).x.n (epsN (visit K z).x.m) z.2.val

def cutPrefix (z : Row K) (j : ℕ) :=
  cutsQ (CITN.citN K.p) K.p.kc (problem (visit K z)) (rowTable K z) (rowSupp K z)
    (scale K z) (product K b z) j

def stored (z : Row K) (j : ℕ) := (cutPrefix K b z j).map cut

theorem stored_length (z : Row K) (j : ℕ) : (stored K b z j).length = j := by
  rw [stored,List.length_map]
  unfold cutPrefix
  induction j with
  | zero => rfl
  | succ j ih => simp only [cutsQ,List.length_append,List.length_cons,List.length_nil,ih]

abbrev Stage := {p : Row K × ℕ // p.2 < p.1.2.val - 1}
abbrev encPrevious := encProd encInput (encList encCut)
abbrev encCovariance := encProd encPrevious encUnary

def before (p : Stage K) := (input K b p.val.1,stored K b p.val.1 p.val.2)
def request (p : Stage K) := (before K b p,p.val.2 + 1)

def covariance (p : Stage K) :=
  let z := p.val.1
  let f := product K b z
  covQ (CITN.citN K.p) (problem (visit K z)) (rowTable K z) (rowSupp K z)
    f (cutPrefix K b z p.val.2) (p.val.2+1) (etaC K.p.kc (scale K z) f.r)

theorem stage_before :
    Realize encPrevious (before K b) encCovariance (request K b) := by
  have h := ComputableInPolyTime.snd encInput (encList encCut)
  refine ⟨_,(ComputableInPolyTime.id' (encIn := encPrevious)).prod
    (unary_add' (length_list' h) (const 1)),fun p => ?_⟩
  exact Prod.ext rfl (congrArg (· + 1) (stored_length K b _ _))

theorem advance (hk : BoundsK MSATab.tabQ K)
    (hc : Realize encCovariance (request K b) encM (fun p => LA.mat (covariance K b p))) :
    Realize encPrevious (before K b) (encList encCut)
      (fun p => stored K b p.val.1 (p.val.2 + 1)) := by
  obtain ⟨u,hu,hu'⟩ := stage_before K b
  obtain ⟨v,hv,hv'⟩ := hc
  obtain ⟨w,hw,hw'⟩ := cutParams_realize K hk b
  have hp := hw.comp (ComputableInPolyTime.fst encInput (encList encCut))
  have hs := shifted_poly hp.fst'.snd' hp.fst'.fst' (hv.comp hu)
  have hf := select_poly hs hp.snd'.snd'.fst' hp.snd'.snd'.snd'.fst' hp.snd'.snd'.snd'.snd'
  refine ⟨_,listAppend' (ComputableInPolyTime.snd encInput (encList encCut))
    (ComputableInPolyTime.replicate (const 1) hf),fun p => ?_⟩
  let z := p.val.1
  let a := w (input K b z)
  change stored K b z p.val.2 ++ [select (shifted a.1.2 a.1.1 (v (u (before K b p))))
    a.2.2.1 a.2.2.2.1 a.2.2.2.2] = _
  dsimp only [a]
  rw [hu',hv',hw',shifted_eq]
  simp only [stored,cutPrefix,cutParams,covariance,cutsQ,List.map_append,List.map_cons,
    List.map_nil,z]
  exact congrArg (fun c => stored K b z p.val.2 ++ [c])
    (Sel.cutStep_eq (CITN.citN K.p) K.p.kc (problem (visit K z)) (rowTable K z)
      (rowSupp K z) (scale K z) (product K b z) (cutPrefix K b z p.val.2) (p.val.2+1))

theorem all_cuts (hk : BoundsK MSATab.tabQ K)
    (hc : Realize encCovariance (request K b) encM (fun p => LA.mat (covariance K b p))) :
    Realize encInput (input K b) (encList encCut) (fun z => stored K b z (z.2.val - 1)) := by
  have ht := height_realize K b
  have hn : Realize encInput (input K b) encUnary (fun z => z.2.val - 1) := by
    obtain ⟨x,hx,hx'⟩ := ht
    exact ⟨_,unary_sub' hx (const 1),fun z => congrArg (· - 1) (hx' z)⟩
  obtain ⟨D,hD⟩ := Sel.cutsQ_bound
  obtain ⟨B,hB⟩ := (Sel.cutsCap_poly D K.p.kc (scale_realize K hk b).unaryAmount
    (width_realize K b).unaryAmount hn.unaryAmount).exists_polynomial
  refine Realize.trace (state := stored K b) hn
    ⟨_,ComputableInPolyTime.const [],fun z => rfl⟩ (advance K b hk hc) B ?_
  intro z i hi
  exact (hD (CITN.citN K.p) K.p.kc (problem (visit K z)) (rowTable K z) (rowSupp K z)
    (scale K z) (product K b z) i).trans ((Nat.mul_le_mul_right _ hi).trans (hB z))

def keyList (z : Row K) :=
  (outKeys (problem (visit K z)) (rowSupp K z) z.2.val).map Keys.packKey

theorem shrink_of_covariance (hk : BoundsK MSATab.tabQ K)
    (hc : Realize encCovariance (request K b) encM (fun p => LA.mat (covariance K b p)))
    (hkeys : Realize encInput (input K b) (encList Keys.encKey) (keyList K)) :
    Realize encInput (input K b) encMix (fun z => mix (shrink K z (merged K b z))) := by
  obtain ⟨u,hu,hu'⟩ := all_cuts K b hk hc
  obtain ⟨v,hv,hv'⟩ := hkeys
  obtain ⟨q,hq,hq'⟩ := accuracy_realize K b
  have ht := (ComputableInPolyTime.fst encRow encMix).snd'
  have hm := ComputableInPolyTime.snd encRow encMix
  have hcols := (ComputableInPolyTime.map (ComputableInPolyTime.snd encM (encList encV))).comp hu
  have ha := Output.result_poly hm hcols ht hq hv
  have h1 : ComputableInPolyTime (fun _ => (1 : ℚ)) encInput encRat := const 1
  apply shrink_of_positive K b
  refine ⟨_,ComputableInPolyTime.replicate (const 1) (h1.prod ha),?_⟩
  rintro ⟨z,hz⟩
  change [(1, Output.result (mix (merged K b z)) ((u (input K b z)).map Prod.snd)
    z.2.val (q (input K b z)) (v (input K b z)))] = _
  rw [hu',hq',hv']
  have h : (stored K b z (z.2.val - 1)).map Prod.snd =
      Output.kept (cutPrefix K b z (z.2.val - 1)) := by
    rw [stored,List.map_map]
    rfl
  rw [h,keyList]
  erw [Output.result_eq (problem (visit K z)) (T := rowTable K z) (rowSupp K z)
    (merged K b z) (cutPrefix K b z (z.2.val - 1)) z.2.val (accuracy K z)]
  simp only [shrink,compressQS,compressWith,if_neg hz,Fintype.card_fin]
  exact LP.one_product (outRep (problem (visit K z)) (rowSupp K z)
    (product K b z) (cutPrefix K b z (z.2.val-1)) z.2.val (accuracy K z))

#print axioms all_cuts
#print axioms shrink_of_covariance
end FPTASBoth.HardInput.Store.CompAlg.MixRow
