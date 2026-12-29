import FPTASBoth.HardTabLawWeights
import FPTASBoth.HardProblemRun

/-! All six base laws and both six-trial blocks. A missing target uses
the point mass on the empty report. The fallback vertex is read only to
keep the other branch a total computation on legal contexts. -/
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS (DirectedProblem Letter)
open CritFPTAS.MSATab
open CritFPTAS.MSA (TabParams)
open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM
namespace FPTASBoth.HardInput.TabLaw
open Problem
open private ballLawM_val nilLawM_val
  targetM_val subN_val from CritFPTAS.MSATabN_tabLawM_val
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

variable {d n : ℕ}

def selected (d : ℕ) (g : Raw) (x : Dart) (j : ℕ) : Flag :=
  let a := Local.letterAt (fun ℓ : Letter d => (ℓ.1 ℓ.2).val) 0 j
  let u := slot g x.2 x.1 a
  if u.1 && (member g x.2 && member g u.2) then u else (false,0)

def dest (P : DirectedProblem (Fin n) d) (x : Context n) (ℓ : Letter d) :=
  CritFPTAS.AH.dummyTarget P x.1 x.2 ℓ

def child (P : DirectedProblem (Fin n) d) (x : Context n) (ℓ : Letter d) : Context n :=
  (some x.2,(dest P x ℓ).getD x.2)

theorem selected_eq (P : DirectedProblem (Fin n) d) (x : Context n) (ℓ : Letter d) :
    selected d (Problem.pack P) (dart x) (Keys.packLetter ℓ) = flag (dest P x ℓ) := by
  simp only [selected,dart,Local.letterAt_eq,slot_eq,dest,CritFPTAS.AH.dummyTarget]
  cases h : P.slots x.2 x.1 (ℓ.1 ℓ.2) with
  | none => simp [flag]
  | some v =>
    by_cases hc : x.2 ∈ P.S <;> by_cases hv : v ∈ P.S <;>
      simp [flag,member_eq,hc,hv]

theorem selected_poly {A : Type} {e : A ↪ List Bool} {g : A → Raw} {x : A → Dart}
    {j : A → ℕ} (d : ℕ) (hg : ComputableInPolyTime g e encRaw)
    (hx : ComputableInPolyTime x e encDart) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun a => selected d (g a) (x a) (j a)) e encFlag := by
  have hs := slotPoly hg hx.snd' hx.fst'
    (Local.letterAtPoly (fun ℓ : Letter d => (ℓ.1 ℓ.2).val) 0 hj)
  exact ComputableInPolyTime.ite
    (bool_and' hs.fst' (bool_and' (memberPoly hg hx.snd') (memberPoly hg hs.snd')))
    hs (const (false,0))

section Transport
variable {A E B C : Type} {e : A ↪ List Bool} {ρ : E → A} {b : B ↪ List Bool}
  {c : C ↪ List Bool}

theorem via {p : E → B} {f : E → C} (hp : Realize e ρ b p)
    (hf : Realize b p c f) : Realize e ρ c f := by
  obtain ⟨u,hu,eu⟩ := hp
  obtain ⟨v,hv,ev⟩ := hf
  exact ⟨_,hv.comp hu,fun a => (congrArg v (eu a)).trans (ev a)⟩

theorem rewriteOutput {f g : E → B} (hf : Realize e ρ b f) (h : ∀ a, f a = g a) :
    Realize e ρ b g := funext h ▸ hf

theorem finiteMap {ι : Type} (l : List ι) {f : E → ι → B}
    (hf : ∀ i, Realize e ρ b (fun a => f a i)) :
    Realize e ρ (encList b) (fun a => l.map (f a)) := by
  choose p hp ep using hf
  refine ⟨_,mapConst l (f := fun a i => p i a) (fun i _ => hp i),fun a => ?_⟩
  exact List.map_congr_left fun i _ => ep i a

theorem finiteGet {m : ℕ} {f : E → Fin m → B} {i : E → Fin m}
    (hi : Realize e ρ encUnary (fun a => (i a).val))
    (hf : ∀ j, Realize e ρ b (fun a => f a j)) (fallback : B) :
    Realize e ρ b (fun a => f a (i a)) := by
  have hs := finiteMap (List.finRange m) (f := f) hf
  exact Realize.read (g := f) (i := i) (by simpa only [List.ofFn_eq_map] using hs)
    hi fallback
end Transport

section Realizations
variable {A E : Type} {e : A ↪ List Bool} {ρ : E → A} {N k : E → ℕ}
  {P : ∀ a, DirectedProblem (Fin (N a)) d} {x : ∀ a, Context (N a)}
  {ℓ : E → Letter d} {T U : ∀ a, List (Fin (N a))}

theorem readDest (hg : Realize e ρ encRaw (fun a => Problem.pack (P a)))
    (hx : Realize e ρ encDart (fun a => dart (x a)))
    (hℓ : Realize e ρ encUnary (fun a => Keys.packLetter (ℓ a))) :
    Realize e ρ encFlag (fun a => flag (dest (P a) (x a) (ℓ a))) := by
  obtain ⟨g,hg,eg⟩ := hg
  obtain ⟨y,hy,ey⟩ := hx
  obtain ⟨i,hi,ei⟩ := hℓ
  refine ⟨_,selected_poly d hg hy hi,fun a => ?_⟩
  change selected d (g (ρ a)) (y (ρ a)) (i (ρ a)) = _
  rw [eg,ey,ei,selected_eq]

theorem readChild (hx : Realize e ρ encDart (fun a => dart (x a)))
    (hd : Realize e ρ encFlag (fun a => flag (dest (P a) (x a) (ℓ a)))) :
    Realize e ρ encDart (fun a => dart (child (P a) (x a) (ℓ a))) := by
  obtain ⟨y,hy,ey⟩ := hx
  obtain ⟨i,hi,ei⟩ := hd
  refine ⟨_,freshPoly.comp (hy.prod (withDefaultPoly hi hy.snd')),fun a => ?_⟩
  change fresh (y (ρ a)) (withDefault (i (ρ a)) (y (ρ a)).2) = _
  rw [ey,ei]
  change fresh (dart (x a)) (withDefault (flag (dest (P a) (x a) (ℓ a))) (x a).2.val) = _
  rw [withDefault_eq] <;> rfl

theorem readBranch {C : Type} {c : C ↪ List Bool}
    {f g : E → C} (hd : Realize e ρ encFlag (fun a => flag (dest (P a) (x a) (ℓ a))))
    (hf : Realize e ρ c f) (hh : Realize e ρ c g) :
    Realize e ρ c (fun a => if (dest (P a) (x a) (ℓ a)).isSome then f a else g a) := by
  obtain ⟨i,hi,ei⟩ := hd
  obtain ⟨u,hu,eu⟩ := hf
  obtain ⟨v,hv,ev⟩ := hh
  refine ⟨_,ComputableInPolyTime.ite hi.fst' hu hv, fun a => ?_⟩
  change (if (i (ρ a)).1 then u (ρ a) else v (ρ a)) = _
  rw [ei,eu,ev]
  have hflag (y : Option (Fin (N a))) : (flag y).1 = y.isSome := by
    cases y <;> rfl
  simp only [hflag]

theorem pointMass (ht : Realize e ρ encVertices (fun a => report (T a)))
    (hu : Realize e ρ encVertices (fun a => report (U a))) :
    Realize e ρ encRat (fun a => if T a = U a then 1 else 0) := by
  obtain ⟨t,ht,et⟩ := ht
  obtain ⟨u,hu,eu⟩ := hu
  refine ⟨_,ite_decide (ht.decide_eq' hu) (const 1) (const 0),fun a => ?_⟩
  change (if t (ρ a) = u (ρ a) then (1 : ℚ) else 0) = _
  rw [et,eu]
  simp only [report_inj.eq_iff]

theorem readBallLaw (r : ℕ) (ℓ : E → Letter d) (hg : Realize e ρ encRaw (fun a => Problem.pack (P a)))
    (hx : Realize e ρ encDart (fun a => dart (x a)))
    (ht : Realize e ρ encVertices (fun a => report (T a))) :
    Realize e ρ encRat (fun a => (ballLawM (P a) r (x a).1 (x a).2 (T a)).val) := by
  have h := readBall (P := P) (x := x) hg hx (Realize.const ρ e encUnary r)
  refine rewriteOutput (pointMass (T := T)
    (U := fun a => CritFPTAS.ContactAsm.ballL (P a) r (x a).1 (x a).2) ht h) ?_
  intro a
  exact (ballLawM_val (P a) r ⟨0,Nat.zero_lt_one⟩ 0 (x a).1 (x a).2 (ℓ a) (T a)).symm

/-- The two depths and full fixed-alphabet powers are obtained directly
from a visit in the public entry point below. -/
structure Depths (d : ℕ) (tp : TabParams) (e : A ↪ List Bool) (ρ : E → A) (k : E → ℕ) : Prop where
  H : Realize e ρ encUnary (fun a => tp.CH * k a)
  Q : Realize e ρ encUnary (fun a => tp.CQ * k a)
  paths : Realize e ρ encUnary (fun a => (d+2)^(tp.CH*k a))
  words : Realize e ρ encUnary (fun a => (d+2)^(tp.CQ*k a))

theorem readBaseLaw (tp : TabParams) (j : ℕ) (ℓ : E → Letter d) (hd : Depths d tp e ρ k)
    (hg : Realize e ρ encRaw (fun a => Problem.pack (P a)))
    (hx : Realize e ρ encDart (fun a => dart (x a)))
    (ht : Realize e ρ encVertices (fun a => report (T a))) :
    Realize e ρ encRat (fun a => (baseLawM (P a) (tp.CH*k a) tp.κ tp.c tp.B (tp.CQ*k a)
      tp.r₁ j (x a).1 (x a).2 (T a)).val) := by
  by_cases h0 : j = 0
  · simp only [baseLawM,val_bind,eqN_val,h0,decide_true,↓reduceIte]
    obtain ⟨l,hl,el⟩ := readRevGroups (P := P) (x := x) hg hx hd.H hd.paths (fun _ => le_rfl)
    obtain ⟨t,ht,et⟩ := ht
    refine ⟨_,revScore_poly d tp.κ tp.c hl ht,fun a => ?_⟩
    change revScore d tp.κ tp.c (l (ρ a)) (t (ρ a)) = _
    rw [el,et]
    exact revScore_eq _ _ _ _ _ (ℓ a) _
  · by_cases h5 : j = 5
    · simp only [baseLawM,val_bind,eqN_val,h0,h5,decide_false,decide_true,Bool.false_eq_true,
        ↓reduceIte]
      exact readBallLaw (P := P) (x := x) (T := T) tp.r₁ ℓ hg hx ht
    · simp only [baseLawM,val_bind,eqN_val,h0,h5,decide_false,Bool.false_eq_true,↓reduceIte]
      obtain ⟨l,hl,el⟩ := readReqGroups (P := P) (x := x) hg hx hd.Q hd.words (fun _ => le_rfl)
      obtain ⟨q,hq,eq⟩ := hd.Q
      obtain ⟨t,ht,et⟩ := ht
      refine ⟨_,reqScore_poly d tp.B hq hl ht,fun a => ?_⟩
      change reqScore d tp.B (q (ρ a)) (l (ρ a)) (t (ρ a)) = _
      rw [eq,el,et,reqScore_eq]

theorem readTwelve (tp : TabParams) (j : ℕ) (hd : Depths d tp e ρ k)
    (hg : Realize e ρ encRaw (fun a => Problem.pack (P a)))
    (hx : Realize e ρ encDart (fun a => dart (x a)))
    (hℓ : Realize e ρ encUnary (fun a => Keys.packLetter (ℓ a)))
    (ht : Realize e ρ encVertices (fun a => report (T a))) :
    Realize e ρ encRat (fun a => (readLawM (P a) (tp.CH*k a) tp.κ tp.c tp.B (tp.CQ*k a)
      tp.r₁ j (x a).1 (x a).2 (ℓ a) (T a)).val) := by
  by_cases hj : j < 6
  · simp only [readLawM,val_bind,ltN_val,hj,decide_true,↓reduceIte]
    exact readBaseLaw (P := P) (x := x) (T := T) tp j ℓ hd hg hx ht
  · have hs := readDest (P := P) (x := x) (ℓ := ℓ) hg hx hℓ
    have hc := readChild (P := P) (x := x) (ℓ := ℓ) hx hs
    have h1 := readBaseLaw (P := P) (x := fun a => child (P a) (x a) (ℓ a))
      (T := T) tp (j-6) ℓ hd hg hc ht
    have h0 := pointMass (T := T) (U := fun _ => []) ht (Realize.const ρ e encVertices [])
    refine rewriteOutput (readBranch (P := P) (x := x) (ℓ := ℓ) hs h1 h0) ?_
    intro a
    simp only [readLawM,val_bind,ltN_val,hj,decide_false,Bool.false_eq_true,↓reduceIte,
      subN_val,targetM_val,child,dest]
    rcases Option.eq_none_or_eq_some
        (CritFPTAS.AH.dummyTarget (P a) (x a).1 (x a).2 (ℓ a)) with h | ⟨v,h⟩
    · simp only [h,nilLawM_val] <;> rfl
    · simp only [h] <;> rfl

end Realizations

#print axioms selected_eq
#print axioms readChild
#print axioms readBaseLaw
#print axioms readTwelve
end FPTASBoth.HardInput.TabLaw
