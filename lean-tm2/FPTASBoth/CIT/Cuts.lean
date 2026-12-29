import FPTASBoth.CIT.Centers
import FPTASBoth.CIT.Params
import FPTASBoth.CIT.GramsMatrix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max

/-! Random access to a CIT cut from the parsed problem, horizon, scale and
unary index. The positive-cut computation first obtains the centres to
determine the actual MA2 argument. On the zero index or an out-of-range
read, the program returns the root cut. The width uses exactly the indices
of the materialized array, including the empty range at horizon zero. -/
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS CritFPTAS.CITN

noncomputable section
namespace FPTASBoth.HardInput.CIT

abbrev Cut := List Center × LA.Mat
abbrev encCut := encProd (encList encCenter) LA.encMat

def cut {n d : ℕ} (c : CutD (Fin n) d) : Cut := (c.cs.map center,LA.mat c.W)

namespace Cuts

def base (g : Problem.Raw) : Cut :=
  ([Centers.root g],LA.mat (arrMat 1 #[#[1]]))

def sample (d : ℕ) (g : Problem.Raw) (q : Params) (j : ℕ) : List Center :=
  centers d g q.1 q.2.2.1 q.2.1 q.2.2.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2.1 j

def finish (d : ℕ) (g : Problem.Raw) (q : Params) (j ma : ℕ) (l : List Center) : Cut :=
  (l,Grams.weights d g q.1 q.2.2.1 q.2.1 j ma l q.2.2.2.1 q.2.2.2.2.1)

def select (g : Problem.Raw) (h j : ℕ) (u : Cut) : Cut :=
  if j < h then (if j = 0 then base g else u) else base g

section Eq
variable {d n : ℕ}

theorem base_eq (P : DirectedProblem (Fin n) d) : base (Problem.pack P) = cut (cut0 P) := rfl

theorem sample_eq (hd : 1 ≤ d) (p : Prec) (P : DirectedProblem (Fin n) d)
    (h : ℕ) (η : ℚ) (j : ℕ) :
    sample d (Problem.pack P) (params (mkPar p n h η)) j =
      (cutS P (mkPar p n h η) j).cs.map center := by
  let q := mkPar p n h η
  have hm : 0 < q.MA1 := Nat.succ_pos _
  have hc : 0 < q.Mc := Nat.succ_pos _
  exact centers_eq hd P q.θ q.B q.J q.MA1 q.Mc j hm hc

theorem finish_eq (hd : 1 ≤ d) (P : DirectedProblem (Fin n) d) (q : Par) (j : ℕ) :
    finish d (Problem.pack P) (params q) j (q.MA2 (cutS P q j).cs.length)
      ((cutS P q j).cs.map center) = cut (cutS P q j) :=
  Prod.ext rfl (Grams.weights_eq hd P q j)

theorem select_eq (P : DirectedProblem (Fin n) d) (q : Par) (h j : ℕ) :
    select (Problem.pack P) h j (cut (cutS P q j)) =
      cut (cutAt P (citCuts P q h) j) := by
  unfold select cutAt citCuts
  rw [Array.getD_eq_getD_getElem?,Array.getElem?_ofFn]
  by_cases hj : j < h
  · rw [if_pos hj,dif_pos hj,Option.getD_some]
    change (if j = 0 then base (Problem.pack P) else cut (cutS P q j)) =
      cut (cutD P q j)
    rw [cutD,apply_ite cut,base_eq]
  · rw [if_neg hj,dif_neg hj,Option.getD_none,base_eq]
end Eq

section Poly
variable {X : Type} {e : X ↪ List Bool} {g : X → Problem.Raw} {q : X → Params}
    {h j ma : X → ℕ} {l : X → List Center} {u : X → Cut}

theorem base_poly : ComputableInPolyTime base Problem.encRaw encCut :=
  (cons' Centers.root_poly (const [])).prod (const (LA.mat (arrMat 1 #[#[1]])))

theorem sample_poly (d : ℕ) (hg : ComputableInPolyTime g e Problem.encRaw)
    (hq : ComputableInPolyTime q e encParams) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => sample d (g x) (q x) (j x)) e (encList encCenter) := by
  have hsizes := hq.snd'.snd'.snd'.snd'.snd'.snd'.snd'
  exact centers_poly d hg hq.fst' hq.snd'.snd'.fst' hq.snd'.fst'
    hsizes.snd'.fst' hsizes.fst' hj

theorem finish_poly (d : ℕ) (hg : ComputableInPolyTime g e Problem.encRaw)
    (hq : ComputableInPolyTime q e encParams) (hj : ComputableInPolyTime j e encUnary)
    (hm : ComputableInPolyTime ma e encUnary)
    (hl : ComputableInPolyTime l e (encList encCenter)) :
    ComputableInPolyTime (fun x => finish d (g x) (q x) (j x) (ma x) (l x)) e encCut :=
  hl.prod (Grams.weights_poly d hg hq.fst' hq.snd'.snd'.fst' hq.snd'.fst' hj hm hl
    hq.snd'.snd'.snd'.fst' hq.snd'.snd'.snd'.snd'.fst')

theorem select_poly (hg : ComputableInPolyTime g e Problem.encRaw)
    (hh : ComputableInPolyTime h e encUnary) (hj : ComputableInPolyTime j e encUnary)
    (hu : ComputableInPolyTime u e encCut) :
    ComputableInPolyTime (fun x => select (g x) (h x) (j x) (u x)) e encCut :=
  ite_decide (unary_lt' hj hh)
    (ite_decide (hj.decide_eq' (const 0)) (base_poly.comp hg) hu) (base_poly.comp hg)

theorem max_poly : ComputableInPolyTime (fun l : List ℕ => l.foldr max 1)
    (encList encUnary) encUnary := by
  have he : (fun a b : ℕ => max b a) = max := funext fun a =>
    funext fun b => Nat.max_comm b a
  refine ((unary_foldl_max 1).comp (listReverse encUnary)).of_enc_eq ?_
  intro l
  change Turing.MultiTapeTM.encUnary (l.foldr max 1) =
    Turing.MultiTapeTM.encUnary (l.reverse.foldl max 1)
  rw [List.foldl_reverse,he]
end Poly
end Cuts

variable {d : ℕ} {E A : Type} {e : A ↪ List Bool} {σ : E → A}
    {n h j : E → ℕ} {η : E → ℚ}

theorem cutS_realize (hd : 1 ≤ d) (p : Prec) (P : ∀ x, DirectedProblem (Fin (n x)) d)
    (hg : Realize e σ Problem.encRaw (fun x => Problem.pack (P x)))
    (hh : Realize e σ encUnary h)
    (hx : Realize e σ encUnary (fun x => Xb (n x) (h x) (η x)))
    (hj : Realize e σ encUnary j) :
    Realize e σ encCut (fun x => cut (cutS (P x) (mkPar p (n x) (h x) (η x)) (j x))) := by
  have hn : Realize e σ encUnary n := by
    simpa only [Problem.size_eq] using hg.post Problem.sizePoly
  have hq := params_of_base p hh hx
  let cs := fun x => (cutS (P x) (mkPar p (n x) (h x) (η x)) (j x)).cs
  have hl : Realize e σ (encList encCenter) (fun x => (cs x).map center) := by
    obtain ⟨g,pg,eg⟩ := hg
    obtain ⟨q,pq,eqp⟩ := hq
    obtain ⟨i,pi,ei⟩ := hj
    refine ⟨_,Cuts.sample_poly d pg pq pi,?_⟩
    intro x
    simp only [eg,eqp,ei]
    exact Cuts.sample_eq hd p (P x) (h x) (η x) (j x)
  have hlen : Realize e σ encUnary (fun x => (cs x).length) := by
    simpa only [List.length_map] using hl.post (length_list encCenter)
  obtain ⟨ma,pma,ema⟩ := MA2_realize p hn hh hx hlen
  obtain ⟨g,pg,eg⟩ := hg
  obtain ⟨q,pq,eqp⟩ := hq
  obtain ⟨i,pi,ei⟩ := hj
  obtain ⟨l,pl,el⟩ := hl
  refine ⟨_,Cuts.finish_poly d pg pq pi pma pl,?_⟩
  intro x
  simp only [eg,eqp,ei,ema,el]
  exact Cuts.finish_eq hd (P x) (mkPar p (n x) (h x) (η x)) (j x)

theorem cutAt_realize (hd : 1 ≤ d) (p : Prec) (P : ∀ x, DirectedProblem (Fin (n x)) d)
    (hg : Realize e σ Problem.encRaw (fun x => Problem.pack (P x)))
    (hh : Realize e σ encUnary h)
    (hx : Realize e σ encUnary (fun x => Xb (n x) (h x) (η x)))
    (hj : Realize e σ encUnary j) :
    Realize e σ encCut (fun x => cut (cutAt (P x)
      (citCuts (P x) (mkPar p (n x) (h x) (η x)) (h x)) (j x))) := by
  obtain ⟨u,pu,eu⟩ := cutS_realize hd p P hg hh hx hj
  obtain ⟨g,pg,eg⟩ := hg
  obtain ⟨b,pb,eb⟩ := hh
  obtain ⟨i,pi,ei⟩ := hj
  refine ⟨_,Cuts.select_poly pg pb pi pu,?_⟩
  intro x
  simp only [eg,eb,ei,eu]
  exact Cuts.select_eq (P x) (mkPar p (n x) (h x) (η x)) (h x) (j x)

theorem width_realize (hd : 1 ≤ d) (p : Prec) (P : ∀ x, DirectedProblem (Fin (n x)) d)
    (hg : Realize e σ Problem.encRaw (fun x => Problem.pack (P x)))
    (hh : Realize e σ encUnary h)
    (hx : Realize e σ encUnary (fun x => Xb (n x) (h x) (η x))) :
    Realize e σ encUnary (fun x => widthOf (P x)
      (citCuts (P x) (mkPar p (n x) (h x) (η x)) (h x)) (h x)) := by
  let sizeAt := fun x i => (cutAt (P x)
    (citCuts (P x) (mkPar p (n x) (h x) (η x)) (h x)) i).cs.length
  have hs : Realize e σ (encList encUnary)
      (fun x => (List.range (h x)).map (sizeAt x)) := by
    refine Realize.map (f := sizeAt) (hh.post ComputableInPolyTime.range) ?_
    let Z := {z : E × ℕ // z.2 ∈ List.range (h z.1)}
    let π := fun z : Z => z.1.1
    let i := fun z : Z => z.1.2
    have hi : Realize (encProd e encUnary) (fun z => (σ (π z),i z)) encUnary i :=
      ⟨_,ComputableInPolyTime.snd e encUnary,fun _ => rfl⟩
    have hu := cutAt_realize (n := fun z => n (π z)) (η := fun z => η (π z)) hd p
      (fun z => P (π z)) (hg.extend (c := encUnary) π i)
      (hh.extend (c := encUnary) π i) (hx.extend (c := encUnary) π i) hi
    have hf := ComputableInPolyTime.fst (encList encCenter) LA.encMat
    simpa only [cut,sizeAt,List.length_map,π,i] using hu.post (length_list' hf)
  exact hs.post Cuts.max_poly

#print axioms cutS_realize
#print axioms cutAt_realize
#print axioms width_realize
end FPTASBoth.HardInput.CIT
end
