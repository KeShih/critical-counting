import FPTASBoth.HardTermBasic

/-! The raw enumerator can be run on arbitrary stored states. Its only
fixed loops visit the two Boolean sides and the degree's finite alphabet. -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS (Letter LocalTable)
open CritFPTAS.KEnum (lettersQ)
open CritFPTAS.ContactAsm (ell0)
open CritFPTAS.MSARun (SpecSel locC)
namespace FPTASBoth.HardInput.Store.Terms
open Kron (Spec encSpec Request encRequest)

abbrev Arg := Request × ℚ
abbrev encArg : Arg ↪ List Bool := encProd encRequest encRat

def arguments (d : ℕ) (g : Problem.Raw) (cmp : Bool) (t : ℕ) (δ : ℚ) (ts : List Spec) :
    List Arg :=
  ts.map fun s => (Kron.request g cmp (Keys.trials d) (Keys.trials d) t s,δ)

def scaleState (q : ℚ) (x : State) : State := (x.1.map (mul q), x.2.map (mul q))

theorem scaleState_eq {n d : ℕ} (q : ℚ) (x : CritFPTAS.LPair (Fin n) d n) :
    scaleState q (state x) = state (CritFPTAS.scalePairL q x) := by
  simp only [scaleState,state,levels,map_array,mul_eq,CritFPTAS.scalePairL,CritFPTAS.LRep.scale]

variable {X : Type} {e : X ↪ List Bool} {x : X → State} {card t h s₀ : X → ℕ}
  {q : X → ℚ} {ts : X → List Spec} {d r : ℕ}

theorem scaleState_poly (hq : ComputableInPolyTime q e encRat)
    (hx : ComputableInPolyTime x e encState) :
    ComputableInPolyTime (fun z => scaleState (q z) (x z)) e encState := by
  have hu := mul_poly (ComputableInPolyTime.fst encRat encMix)
    (ComputableInPolyTime.snd encRat encMix)
  exact (mapWith hu hq hx.fst').prod (mapWith hu hq hx.snd')

theorem slice_poly (c : Bool) (hx : ComputableInPolyTime x e encState)
    (ht : ComputableInPolyTime t e encUnary) :
    ComputableInPolyTime (fun z => slice (x z) c (t z)) e encMix := by
  have hm : ComputableInPolyTime (fun z => if c then (x z).1 else (x z).2) e encLevels := by
    cases c
    · exact hx.snd'
    · exact hx.fst'
  exact ComputableInPolyTime.ite (bool_and' (ComputableInPolyTime.const c)
      (ht.decide_eq' (ComputableInPolyTime.const 0)))
    (ComputableInPolyTime.const rootMix) (listGetDWithInput hm ht [])

theorem gammaA_poly (d : ℕ) (cmp : Bool)
    (hc : ComputableInPolyTime card e encUnary) (ht : ComputableInPolyTime t e encUnary) :
    ComputableInPolyTime (fun z => gammaA d (card z) cmp (t z)) e encRat := by
  have hn := bool_not.comp (ht.decide_eq' (ComputableInPolyTime.const 0))
  have hb := bool_or.comp ((ComputableInPolyTime.const (!cmp)).prod hn)
  exact ComputableInPolyTime.ite (bool_and' (unary_lt' ht hc) hb)
    (ComputableInPolyTime.const (-2 / (d.factorial : ℚ))) (ComputableInPolyTime.const 0)

theorem gammaB_poly (d : ℕ)
    (hc : ComputableInPolyTime card e encUnary) (ht : ComputableInPolyTime t e encUnary) :
    ComputableInPolyTime (fun z => gammaB d (card z) (t z)) e encRat := by
  have hu := unary_sub' ht (ComputableInPolyTime.const 1)
  exact ComputableInPolyTime.ite (bool_and' (unary_le' (ComputableInPolyTime.const 1) ht)
    (unary_lt' hu hc)) (ComputableInPolyTime.const (-2 / (d.factorial : ℚ)))
      (ComputableInPolyTime.const 0)

theorem block_poly (ℓ : Letter d) (step : Bool) (sel : Bool → SpecSel d)
    (hx : ComputableInPolyTime x e encState) (ht : ComputableInPolyTime t e encUnary)
    (hh : ComputableInPolyTime h e encUnary) (hs : ComputableInPolyTime s₀ e encUnary)
    (factor : X → Bool → ℚ)
    (hf : ∀ c, ComputableInPolyTime (fun z => factor z c) e encRat) :
    ComputableInPolyTime (fun z => block (x z) (t z)
      (make (t z) (h z) (s₀ z) ℓ step sel (factor z))) e (encList encSpec) := by
  refine flatMapConst [true,false] (f := fun z c => (slice (x z) c (t z)).map
    (make (t z) (h z) (s₀ z) ℓ step sel (factor z) c)) ?_
  intro c _
  have hz := ComputableInPolyTime.fst e (encProd encRat encComp)
  have hp := ComputableInPolyTime.snd e (encProd encRat encComp)
  refine mapWithInput (f := fun z => make (t z) (h z) (s₀ z) ℓ step sel (factor z) c)
    (slice_poly c hx ht) ?_
  exact ((ht.comp hz).prod (hh.comp hz)).prod (hp.snd'.prod
    (((hs.comp hz).prod (ComputableInPolyTime.const (Keys.packLetter ℓ,step))).prod
      ((ComputableInPolyTime.const (Local.select (sel c))).prod
        (rat_mul' ((hf c).comp hz) hp.fst'))))

set_option maxHeartbeats 1400000 in
theorem enumerate_poly (tab : LocalTable d r) (hd : 2 ≤ d) (cmp : Bool)
    (hc : ComputableInPolyTime card e encUnary) (hx : ComputableInPolyTime x e encState)
    (ht : ComputableInPolyTime t e encUnary) :
    ComputableInPolyTime (fun z => enumerate tab hd (card z) (x z) (t z) cmp)
      e (encList encSpec) := by
  have ha := gammaA_poly d cmp hc ht
  have hak := rat_mul' ha (ComputableInPolyTime.const (locC tab).kmax)
  have hbk := rat_mul' (gammaB_poly d hc ht) (ComputableInPolyTime.const (locC tab).kmax)
  have ht1 := unary_add' ht (ComputableInPolyTime.const 1)
  have hu := unary_sub' ht (ComputableInPolyTime.const 1)
  have hu1 := unary_add' hu (ComputableInPolyTime.const 1)
  let a := fun z => gammaA d (card z) cmp (t z)
  let ak := fun z (_ : Bool) => a z * (locC tab).kmax
  let bk := fun z (_ : Bool) => gammaB d (card z) (t z) * (locC tab).kmax
  have h₀ := block_poly (ell0 hd) false (fun _ => .zero) hx ht ht ht
    (fun z c => a z * (locC tab).q0 cmp c)
    (fun c => rat_mul' ha (ComputableInPolyTime.const ((locC tab).q0 cmp c)))
  have h₁ := block_poly (ell0 hd) false SpecSel.a1 hx ht ht1 ht ak (fun _ => hak)
  have h₂ := flatMapConst (lettersQ d) (f := fun z ℓ =>
      block (x z) (t z+1) (make (t z+1) (t z+1) (t z) ℓ true (SpecSel.a2 ℓ) (ak z)))
    (fun ℓ _ => block_poly ℓ true (SpecSel.a2 ℓ) hx ht1 ht1 ht ak (fun _ => hak))
  have h₃ := block_poly (ell0 hd) false SpecSel.b0 hx hu ht hu bk (fun _ => hbk)
  have h₄ := flatMapConst (lettersQ d) (f := fun z ℓ =>
      block (x z) (t z-1+1) (make (t z-1+1) (t z) (t z-1) ℓ true (SpecSel.b1 ℓ) (bk z)))
    (fun ℓ _ => block_poly ℓ true (SpecSel.b1 ℓ) hx hu1 ht hu bk (fun _ => hbk))
  exact listAppend' (listAppend' (listAppend' (listAppend' h₀ h₁) h₂) h₃) h₄

theorem accuracy_poly (hq : ComputableInPolyTime q e encRat)
    (hs : ComputableInPolyTime ts e (encList encSpec)) :
    ComputableInPolyTime (fun z => accuracy (q z) (ts z)) e encRat := by
  have hp : ComputableInPolyTime (fun p : Spec => p) encSpec encSpec := ComputableInPolyTime.id'
  exact Block.tolerance_poly hq ((ComputableInPolyTime.map hp.snd'.snd'.snd'.snd').comp hs)

theorem arguments_poly (d : ℕ) (cmp : Bool) {g : X → Problem.Raw}
    (hg : ComputableInPolyTime g e Problem.encRaw)
    (ht : ComputableInPolyTime t e encUnary) (hq : ComputableInPolyTime q e encRat)
    (hs : ComputableInPolyTime ts e (encList encSpec)) :
    ComputableInPolyTime (fun z => arguments d (g z) cmp (t z) (q z) (ts z))
      e (encList encArg) := by
  have hz := ComputableInPolyTime.fst e encSpec
  have hp := ComputableInPolyTime.snd e encSpec
  refine mapWithInput (f := fun z s =>
    (Kron.request (g z) cmp (Keys.trials d) (Keys.trials d) (t z) s,q z)) hs ?_
  exact (Kron.request_poly (hg.comp hz) (ComputableInPolyTime.const cmp)
    (ComputableInPolyTime.const (Keys.trials d)) (ComputableInPolyTime.const (Keys.trials d))
    (ht.comp hz) hp).prod (hq.comp hz)

#print axioms scaleState_eq
#print axioms enumerate_poly
#print axioms accuracy_poly
#print axioms arguments_poly
end FPTASBoth.HardInput.Store.Terms
