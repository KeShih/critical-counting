import FPTASBoth.Comp.MixRow
import FPTASBoth.HardProblemDarts
import FPTASBoth.HardProblemRun
import FPTASBoth.Amounts
import CritFPTAS.klakitN_length_pastTypesL_le

/-! Guarded lexicographic products. A partial product for the last i columns
is bounded by the product of their branching bounds, including when a
column to its left is empty. -/
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS.KEnum (listProd)
namespace FPTASBoth.HardInput.Store.CompAlg.MixRow.EKeys
variable {A B C E : Type} {e : A ↪ List Bool} {u : B ↪ List Bool} {v : C ↪ List Bool}
    {ρ : E → A}

theorem via {r : E → B} {s : E → C}
    (hr : Realize e ρ u r) (hs : Realize u r v s) : Realize e ρ v s := by
  obtain ⟨p,hp,h⟩ := hr
  obtain ⟨q,hq,k⟩ := hs
  exact ⟨_,hq.comp hp,fun x => (congrArg q (h x)).trans (k x)⟩

theorem single {f : E → B} (hf : Realize e ρ u f) :
    Realize e ρ (encList u) (fun x => [f x]) := by
  obtain ⟨p,hp,h⟩ := hf
  exact ⟨_,cons' hp (const []),fun x => congrArg (fun y => [y]) (h x)⟩

theorem join {f g : E → List B} (hf : Realize e ρ (encList u) f)
    (hg : Realize e ρ (encList u) g) :
    Realize e ρ (encList u) (fun x => f x ++ g x) := by
  obtain ⟨p,hp,h⟩ := hf
  obtain ⟨q,hq,k⟩ := hg
  exact ⟨_,listAppend' hp hq,fun x => congrArg₂ (· ++ ·) (h x) (k x)⟩

theorem flat {l : E → List B} {f : E → B → List C}
    (hl : Realize e ρ (encList u) l)
    (hf : Realize (encProd e u) (fun z : {z : E × B // z.2 ∈ l z.1} => (ρ z.1.1,z.1.2))
      (encList v) (fun z => f z.1.1 z.1.2)) :
    Realize e ρ (encList v) (fun x => (l x).flatMap (f x)) := by
  simpa only [List.flatten_eq_flatMap,List.flatMap_map,Function.comp_def,id_eq] using
    (Realize.map (f := f) hl hf).post (ComputableInPolyTime.flatten v)

theorem mapEnc {α : E → Type} {l : ∀ x, List (α x)}
    (src : ∀ x, α x → B) (f : ∀ x, α x → C)
    (hl : Realize e ρ (encList u) (fun x => (l x).map (src x)))
    (hf : Realize (encProd e u)
      (fun z : Σ x, {i // i ∈ l x} => (ρ z.1,src z.1 z.2.val))
      v (fun z => f z.1 z.2.val)) :
    Realize e ρ (encList v) (fun x => (l x).map (f x)) := by
  obtain ⟨p,hp,h⟩ := hl
  obtain ⟨q,hq,k⟩ := hf
  refine ⟨_,mapWithInput (f := fun a b => q (a,b)) hp hq, ?_⟩
  intro x
  rw [h,List.map_map]
  exact List.map_congr_left fun b hb => k ⟨x,b,hb⟩

theorem flatEnc {α : E → Type} {l : ∀ x, List (α x)}
    (src : ∀ x, α x → B) (f : ∀ x, α x → List C)
    (hl : Realize e ρ (encList u) (fun x => (l x).map (src x)))
    (hf : Realize (encProd e u)
      (fun z : Σ x, {i // i ∈ l x} => (ρ z.1,src z.1 z.2.val))
      (encList v) (fun z => f z.1 z.2.val)) :
    Realize e ρ (encList v) (fun x => (l x).flatMap (f x)) := by
  simpa only [List.flatten_eq_flatMap,List.flatMap_map,Function.comp_def,id_eq] using
    (mapEnc (l := l) src f hl hf).post (ComputableInPolyTime.flatten v)

theorem flatFixed {ι : Type} (l : List ι) {f : E → ι → List C}
    (hf : ∀ i, Realize e ρ (encList v) (fun z => f z i)) :
    Realize e ρ (encList v) (fun x => l.flatMap (f x)) := by
  induction l with
  | nil => exact Realize.const _ _ _ []
  | cons a l ih => exact join (hf a) ih

theorem lengthFlat (l : List B) (f : B → List C) (b : ℕ)
    (h : ∀ x ∈ l, (f x).length ≤ b) : (l.flatMap f).length ≤ l.length * b := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm _ b]
    exact Nat.add_le_add (h _ List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem mapProduct (f : B → C) (l : List (List B)) :
    listProd (l.map (List.map f)) = (listProd l).map (List.map f) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons,listProd,ih,List.flatMap_map,List.map_flatMap,List.map_map,
      Function.comp_def]

private theorem countProduct (l : List (List B)) {b : ℕ}
    (h : ∀ x ∈ l, x.length ≤ b) : (listProd l).length ≤ b ^ l.length := by
  induction l with
  | nil => simp [listProd]
  | cons a l ih =>
    rw [listProd,List.length_cons,pow_succ']
    refine (lengthFlat a _ (b ^ l.length) ?_).trans
      (Nat.mul_le_mul_right _ (h a List.mem_cons_self))
    intro y _
    rw [List.length_map]
    exact ih fun x hx => h x (List.mem_cons_of_mem _ hx)

private theorem productMembers (l : List (List B)) (ys : List B) (h : ys ∈ listProd l) :
    ys.length = l.length ∧ ∀ y ∈ ys, ∃ t ∈ l, y ∈ t := by
  induction l generalizing ys with
  | nil =>
    simp only [listProd,List.mem_singleton] at h
    simp [h]
  | cons a l ih =>
    rw [listProd] at h
    obtain ⟨z,hz,h⟩ := List.mem_flatMap.mp h
    obtain ⟨xs,hxs,rfl⟩ := List.mem_map.mp h
    obtain ⟨hl,hm⟩ := ih xs hxs
    refine ⟨by simp [hl],?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|h
    · exact ⟨a,List.mem_cons_self,hz⟩
    obtain ⟨t,ht,hty⟩ := hm y h
    exact ⟨t,List.mem_cons_of_mem _ ht,hty⟩

def productStep (l : List (List B)) (s : ℕ × List (List B)) :=
  (s.1 + 1, (l.getD (l.length - (s.1 + 1)) []).flatMap fun a => s.2.map (a :: ·))

theorem productStep_poly (u : B ↪ List Bool) :
    ComputableInPolyTime (fun p : List (List B) × (ℕ × List (List B)) =>
      productStep p.1 p.2) (encProd (encList (encList u)) (encProd encUnary (encList (encList u))))
      (encProd encUnary (encList (encList u))) := by
  let l := encList (encList u)
  have hl := ComputableInPolyTime.fst l (encProd encUnary l)
  have hs := ComputableInPolyTime.snd l (encProd encUnary l)
  have hi := unary_add' hs.fst' (const 1)
  have ha := listGetDWithInput hl (unary_sub' (length_list' hl) hi) []
  refine hi.prod (flatMapWith (f := fun p : List (List B) × B => p.1.map (p.2 :: ·))
    ?_ hs.snd' ha)
  exact mapWith (f := fun p : B × List B => p.1 :: p.2)
    (cons' (ComputableInPolyTime.fst u (encList u)) (ComputableInPolyTime.snd u (encList u)))
    (ComputableInPolyTime.snd l u) (ComputableInPolyTime.fst l u)

theorem productRealize {l : E → List (List B)} {D : E → ℕ}
    (hl : Realize e ρ (encList (encList u)) l)
    (hpos : ∀ x, 0 < D x) (hb : ∀ x, ∀ t ∈ l x, t.length ≤ D x)
    (hcount : PolyBounded (fun x => (e (ρ x)).length) (fun x => D x ^ (l x).length)) :
    Realize e ρ (encList (encList u)) (fun x => listProd (l x)) := by
  let size (x : E) := (encList (encList u) (l x)).length
  have hs : PolyBounded (fun x => (e (ρ x)).length) size := hl.amount
  obtain ⟨Q,hQ⟩ := (pairCap_poly hs (listCap_poly hcount (listCap_poly hs hs))).exists_polynomial
  let state (x : E) (i : ℕ) := (i,listProd ((l x).drop ((l x).length-i)))
  let st := encProd encUnary (encList (encList u))
  obtain ⟨p,hp,he⟩ := hl
  have hn : Realize e ρ encUnary (fun x => (l x).length) :=
    ⟨_,length_list' hp,fun x => congrArg List.length (he x)⟩
  have ht : Realize e ρ st (fun x => state x (l x).length) := by
    refine Realize.trace (state := state) hn ?_ ?_ Q ?_
    · simpa only [state,Nat.sub_zero,List.drop_length,listProd] using
        Realize.const ρ e st (0,[[]])
    · have hr := hp.comp (ComputableInPolyTime.fst e st)
      refine ⟨_,(productStep_poly u).comp (hr.prod (ComputableInPolyTime.snd e st)),?_⟩
      rintro ⟨⟨x,i⟩,hi⟩
      change i < (l x).length at hi
      change productStep (p (ρ x)) (state x i) = state x (i+1)
      have hk : (l x).length - (i+1) < (l x).length := by omega
      have hd : (l x).length - (i+1) + 1 = (l x).length - i := by omega
      dsimp only [productStep,state]
      rw [he,List.getD_eq_getElem _ _ hk,List.drop_eq_getElem_cons hk,hd,listProd]
    · intro x i hi
      have hm : (l x).length ≤ size x := length_le_length_encList _ _
      let r := (l x).drop ((l x).length - i)
      have hle : r.length ≤ (l x).length := (List.drop_sublist _ _).length_le
      have hsub : ∀ t ∈ r, t ∈ l x := fun _ h => List.mem_of_mem_drop h
      refine le_trans ?_ (hQ x)
      refine pair_length (by simpa only [encUnary_apply,List.length_replicate] using hi.trans hm) ?_
      refine BitLength.framed (encList u)
        ((countProduct r (b := D x) fun t h => hb x t (hsub t h)).trans
          (Nat.pow_le_pow_right (hpos x) hle)) ?_
      intro ys hy
      obtain ⟨hw,hmem⟩ := productMembers r ys hy
      refine BitLength.framed u (hw.le.trans (hle.trans hm)) ?_
      intro y h
      obtain ⟨t,ht,hyt⟩ := hmem y h
      exact (length_le_encList_of_mem u hyt).trans (length_le_encList_of_mem _ (hsub t ht))
  simpa only [state,Nat.sub_self,List.drop_zero] using
    ht.post (ComputableInPolyTime.snd encUnary (encList (encList u)))

theorem fixedProduct {l : E → List (List B)} (N : ℕ)
    (hl : Realize e ρ (encList (encList u)) l) (hN : ∀ x, (l x).length = N) :
    Realize e ρ (encList (encList u)) (fun x => listProd (l x)) := by
  refine productRealize (D := fun x => (encList (encList u) (l x)).length + 1)
    hl (fun _ => Nat.succ_pos _) ?_ ?_
  · intro x t ht
    exact (length_le_length_encList u t).trans
      ((length_le_encList_of_mem _ ht).trans (Nat.le_succ _))
  · simpa only [hN] using (hl.amount.add (.const 1)).pow N

#print axioms productRealize
#print axioms fixedProduct
end FPTASBoth.HardInput.Store.CompAlg.MixRow.EKeys
