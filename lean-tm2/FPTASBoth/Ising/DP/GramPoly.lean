import FPTASBoth.Ising.DP.Gram

/-! The matrix loops are uniform in the number of darts, signed list lengths,
the number of mixture terms and the horizon. -/
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Lists
namespace FPTASBoth.Ising.DP

variable {X Y Z : Type} {e : X ↪ List Bool} {ey : Y ↪ List Bool} {ez : Z ↪ List Bool}
  {s : X → Setup} {h : X → ℕ}

theorem grid_poly {L : X → List Y} {R : X → List Z} {f : X → Y → Z → ℚ}
    (hl : ComputableInPolyTime L e (encList ey))
    (hr : ComputableInPolyTime R e (encList ez))
    (hf : ComputableInPolyTime (fun z : (X × Y) × Z => f z.1.1 z.1.2 z.2)
      (encProd (encProd e ey) ez) encRat) :
    ComputableInPolyTime (fun x => (L x).map fun y => (R x).map (f x y)) e Greedy.encMat :=
  mapWithInput (f := fun x y => (R x).map (f x y)) hl
    (mapWithInput (f := fun t => f t.1 t.2) (hr.comp (ComputableInPolyTime.fst e ey)) hf)

theorem pairSum_poly {L : X → List Y} {R : X → List Z} {f : X → Y → Z → ℚ}
    (hl : ComputableInPolyTime L e (encList ey))
    (hr : ComputableInPolyTime R e (encList ez))
    (hf : ComputableInPolyTime (fun z : (X × Y) × Z => f z.1.1 z.1.2 z.2)
      (encProd (encProd e ey) ez) encRat) :
    ComputableInPolyTime
      (fun x => ((L x).map fun y => ((R x).map (f x y)).sum).sum) e encRat :=
  rat_sum.comp (mapWithInput (f := fun x y => ((R x).map (f x y)).sum) hl
    (rat_sum.comp (mapWithInput (f := fun t => f t.1 t.2)
      (hr.comp (ComputableInPolyTime.fst e ey)) hf)))

theorem turns_poly (Δ : ℕ) (hs : ComputableInPolyTime s e encSetup) :
    ComputableInPolyTime (fun x => turns Δ (s x)) e Greedy.encMat := by
  have hx := ComputableInPolyTime.fst (encProd e encDart) encDart
  exact grid_poly (f := fun x => (net Δ (s x).1.1).Q)
    hs.snd'.fst' hs.snd'.fst' (turn_poly Δ (hs.fst'.fst'.comp hx.fst') hx.snd'
      (ComputableInPolyTime.snd _ _))

theorem blockedMass_poly (Δ : ℕ) {B : X → List Port}
    (hs : ComputableInPolyTime s e encSetup) (hh : ComputableInPolyTime h e encUnary)
    (hb : ComputableInPolyTime B e (encList encPort)) :
    ComputableInPolyTime (fun x => blockedMass Δ (s x) (h x) (B x)) e encRat := by
  have hx := ComputableInPolyTime.fst e encDart
  have hy := mapWithInput (f := fun x => headAt (s x).1.1) hs.snd'.fst'
    (head_poly (hs.fst'.fst'.comp hx) (ComputableInPolyTime.snd e encDart))
  exact Avoid.frozenPoly (turns_poly Δ hs) hs.snd'.fst' hy hs.fst'.snd'.fst'
    hs.fst'.snd'.snd'.snd' hh hb

theorem sgn_poly {b : X → Bool} (hb : ComputableInPolyTime b e encBool) :
    ComputableInPolyTime (fun x => (sgnK (b x) : ℚ)) e encRat :=
  ComputableInPolyTime.ite hb (const 1) (const (-1))

theorem contribution_poly (Δ : ℕ) {a b : X → Record}
    (hs : ComputableInPolyTime s e encSetup) (hh : ComputableInPolyTime h e encUnary)
    (ha : ComputableInPolyTime a e encRecord) (hb : ComputableInPolyTime b e encRecord) :
    ComputableInPolyTime (fun x => contribution Δ (s x) (h x) (a x) (b x)) e encRat := by
  have hu := (listAppend encPort).comp (ha.snd'.snd'.prod hb.snd'.snd')
  have hv := (cons encPort).comp ((head_poly hs.fst'.fst' ha.fst').prod hu)
  have hm := rat_sub' (blockedMass_poly Δ hs hh hu) (blockedMass_poly Δ hs hh hv)
  have ht := rat_mul' (sgn_poly ha.snd'.fst') (sgn_poly hb.snd'.fst')
  exact ComputableInPolyTime.ite (ha.fst'.decide_eq' hb.fst') (rat_mul' ht hm) (const 0)

theorem inner_poly (Δ : ℕ) {u v : X → SList Dart}
    (hs : ComputableInPolyTime s e encSetup) (hh : ComputableInPolyTime h e encUnary)
    (hu : ComputableInPolyTime u e (encList encSigned))
    (hv : ComputableInPolyTime v e (encList encSigned)) :
    ComputableInPolyTime (fun x => inner Δ (s x) (h x) (u x) (v x)) e encRat := by
  have hx := ComputableInPolyTime.fst (encProd e encRecord) encRecord
  exact pairSum_poly (f := fun x => contribution Δ (s x) (h x))
    (records_poly.comp (hs.fst'.fst'.prod hu)) (records_poly.comp (hs.fst'.fst'.prod hv))
    (contribution_poly Δ (hs.comp hx.fst') (hh.comp hx.fst') hx.snd'
      (ComputableInPolyTime.snd _ _))

theorem reduceMix_poly (Δ : ℕ) {u : X → Mix Dart}
    (hs : ComputableInPolyTime s e encSetup) (hh : ComputableInPolyTime h e encUnary)
    (hu : ComputableInPolyTime u e encMix) :
    ComputableInPolyTime (fun x => reduceMix Δ (s x) (h x) (u x)) e encMix := by
  have hx := ComputableInPolyTime.fst (encProd e encTerm) encTerm
  have hy := ComputableInPolyTime.snd (encProd e encTerm) encTerm
  have hk := grid_poly (f := fun x (p q : Term) => inner Δ (s x) (h x) p.2 q.2) hu hu
    (inner_poly Δ (hs.comp hx.fst') (hh.comp hx.fst') hx.snd'.snd' hy.snd')
  exact selectRows_poly.comp ((hu.prod hk).prod hs.snd'.snd'.fst')

#print axioms reduceMix_poly
end FPTASBoth.Ising.DP
