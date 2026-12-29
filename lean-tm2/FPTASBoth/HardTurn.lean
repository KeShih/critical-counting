import FPTASBoth.HardLoop
import FPTASBoth.Traverse

/-! Materialize the two rows for each actual height. The old and the newly
selected components keep their original order. -/
open CritFPTAS CritFPTAS.MSA
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
namespace FPTASBoth.HardInput.Store
variable {n d : ℕ}

abbrev Obj := ℕ × List (Keys.Key × Mat) × Vec × Vec
abbrev encObj : Obj ↪ List Bool :=
  encProd encUnary (encProd (encList (encProd Keys.encKey encM)) (encProd encV encV))

def obj (x : ObjRepT (Fin n) d) : Obj :=
  (x.r, x.ent.map (fun p => (Keys.packKey p.1,matrix p.2)), List.ofFn x.f, List.ofFn x.e)

def mul (q : ℚ) (u : Mix) : Mix := u.map fun p => (q*p.1, p.2)
def blend (q : ℚ) (u v : Mix) : Mix := mul (1-q) u ++ mul q v

theorem mul_eq (q : ℚ) (x : MixRepT (Fin n) d) :
    mul q (mix x) = mix (x.scale q) := by
  simp only [mul,mix,map_array,MixRepT.scale]

theorem mix_append (x y : MixRepT (Fin n) d) :
    mix x ++ mix y = mix (x.append y) := by
  simp only [mix,MixRepT.append,List.ofFn_add,Fin.append_left',Fin.append_right]

theorem blend_eq (q : ℚ) (x y : MixRepT (Fin n) d) :
    blend q (mix x) (mix y) = mix ((x.scale (1-q)).append (y.scale q)) := by
  rw [blend,mul_eq,mul_eq,mix_append]

section
variable {E : Type} {e : E ↪ List Bool} {q : E → ℚ} {u v : E → Mix}

theorem mul_poly (hq : ComputableInPolyTime q e encRat)
    (hu : ComputableInPolyTime u e encMix) :
    ComputableInPolyTime (fun x => mul (q x) (u x)) e encMix := by
  have ha := ComputableInPolyTime.fst encRat (encProd encRat encComp)
  have hp := ComputableInPolyTime.snd encRat (encProd encRat encComp)
  exact mapWith ((rat_mul' ha hp.fst').prod hp.snd') hq hu

theorem blend_poly (hq : ComputableInPolyTime q e encRat)
    (hu : ComputableInPolyTime u e encMix) (hv : ComputableInPolyTime v e encMix) :
    ComputableInPolyTime (fun x => blend (q x) (u x) (v x)) e encMix :=
  listAppend' (mul_poly (rat_sub' (ComputableInPolyTime.const 1) hq) hu) (mul_poly hq hv)

end

variable (K : MSAConsts d)
abbrev Row := Σ z : Turn K, Fin z.val.1.x.n
abbrev encRow := encProd encTurn encUnary
def rowInput (z : Row K) := (current K z.1,z.2.val)
def visit (z : Row K) : Visit d := z.1.val.1
def iteration (z : Row K) := z.1.val.2

def side {α : Type} (b : Bool) (p : α × α) := if b then p.1 else p.2

def old (b : Bool) (z : Row K) :=
  (side b (layers K (visit K z) (iteration K z))) z.2
def result (b : Bool) (z : Row K) :=
  (side b (layers K (visit K z) (iteration K z + 1))) z.2

def contact (b : Bool) (z : Row K) :=
  let a := visit K z
  side b (MSARun.conR K (Fin a.x.n) (problem a) a.x.n (epsN a.x.m) (iteration K z) z.2.val)
def linear (b : Bool) (z : Row K) :=
  let a := visit K z
  LOPerc.lmoPerc (Fin a.x.n) (contact K b z) z.2.val (K.c.etaLT d a.x.n (epsN a.x.m))
def merged (b : Bool) (z : Row K) :=
  let a := visit K z
  let q := K.c.gamma d a.x.n (epsN a.x.m)
  ((old K b z).scale (1-q)).append ((linear K b z).scale q)

def shrink (z : Row K) (x : MixRepT (Fin (visit K z).x.n) d) :=
  let a := visit K z
  CompC.compressQS K.p (Fin a.x.n) (problem a)
    (MSARun.tabsR K (Fin a.x.n) (problem a) a.x.n (epsN a.x.m) z.2.val)
    (MSARun.sEsR K (Fin a.x.n) (problem a) a.x.n (epsN a.x.m) z.2.val)
    z.2.val x (K.c.etaCT d a.x.n (epsN a.x.m))

theorem result_eq (b : Bool) (z : Row K) : result K b z = shrink K z (merged K b z) := by
  cases b <;> rfl

theorem old_realize (b : Bool) : Realize encRow (rowInput K) encMix (fun z => mix (old K b z)) := by
  have ht := (ComputableInPolyTime.fst encTurn encUnary).snd'
  have hp : ComputableInPolyTime (fun p : (Query × State) × ℕ => side b p.1.2)
      encRow encLevels := by
    cases b
    · exact ht.snd'
    · exact ht.fst'
  refine ⟨_,listGetDWithInput hp (ComputableInPolyTime.snd encTurn encUnary) [],?_⟩
  intro z
  let x := side b (layers K (visit K z) (iteration K z))
  have he : side b (rowInput K z).1.2 = levels x := by cases b <;> rfl
  change (side b (rowInput K z).1.2).getD z.2.val [] = _
  rw [he,levels,List.getD_eq_getElem _ _ (by
    rw [List.length_ofFn]
    exact z.2.isLt)]
  simp only [List.getElem_ofFn]
  <;> rfl

theorem merge_realize (hk : BoundsK MSATab.tabQ K) (b : Bool)
    (hl : Realize encRow (rowInput K) encMix (fun z => mix (linear K b z))) :
    Realize encRow (rowInput K) encMix (fun z => mix (merged K b z)) := by
  obtain ⟨p,hp,he⟩ := Params.argsUnary K hk
  obtain ⟨u,hu,hu'⟩ := old_realize K b
  obtain ⟨v,hv,hv'⟩ := hl
  have ha := (ComputableInPolyTime.fst encTurn encUnary).fst'
  refine ⟨_,blend_poly (hp.snd'.snd'.fst'.comp ha) hu hv,?_⟩
  intro z
  change blend (p (address (visit K z))).2.2.1 (u (rowInput K z)) (v (rowInput K z)) = _
  rw [he,hu',hv',blend_eq]
  rfl

theorem tabulate {E A B : Type} {ea : A ↪ List Bool} {eb : B ↪ List Bool} {ρ : E → A}
    {n : E → ℕ} {f : ∀ z, Fin (n z) → B}
    (hn : Realize ea ρ encUnary n)
    (hf : Realize (encProd ea encUnary) (fun z : Σ x, Fin (n x) => (ρ z.1,z.2.val))
      eb (fun z => f z.1 z.2)) :
    Realize ea ρ (encList eb) (fun z => List.ofFn (f z)) := by
  obtain ⟨p,hp,he⟩ := hn
  obtain ⟨q,hq,hr⟩ := hf
  refine ⟨_,listTabulate (g := fun x i => q (x,i)) hp hq,?_⟩
  intro z
  rw [he]
  apply List.ext_getElem
  · simp
  intro j hj hk
  rw [List.getElem_map,List.getElem_range,List.getElem_ofFn]
  exact hr ⟨z,⟨j,by simpa using hk⟩⟩

theorem turn_of_row
    (h : ∀ b, Realize encRow (rowInput K) encMix (fun z => mix (result K b z))) :
    Realize encTurn (current K) encState (nextTape K) := by
  have hn : Realize encTurn (current K) encUnary (fun z => z.val.1.x.n) :=
    ⟨_,Params.nPoly.comp (ComputableInPolyTime.fst encQuery encState),fun _ => rfl⟩
  have ht (b : Bool) := tabulate (f := fun z i => mix (result K b ⟨z,i⟩)) hn (h b)
  exact (ht true).pair (ht false)

theorem turn_of_three (hk : BoundsK MSATab.tabQ K)
    (hc : ∀ b, Realize encRow (rowInput K) encObj (fun z => obj (contact K b z)))
    (hl : ∀ b, Realize (encProd encRow encObj)
      (fun z => (rowInput K z,obj (contact K b z))) encMix (fun z => mix (linear K b z)))
    (hs : ∀ b, Realize (encProd encRow encMix)
      (fun z => (rowInput K z,mix (merged K b z))) encMix (fun z => mix (shrink K z (merged K b z)))) :
    Realize encTurn (current K) encState (nextTape K) := by
  apply turn_of_row
  intro b
  simp only [result_eq]
  exact (merge_realize K hk b ((hc b).bind (hl b))).bind (hs b)

#print axioms result_eq
#print axioms merge_realize
#print axioms turn_of_three
end FPTASBoth.HardInput.Store
