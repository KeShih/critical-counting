import DegreeFree.Machine.Prefixes
import FPTASBoth.Ising.DP.GramPoly

/-! Compute a Gram entry by two nested prefix scans. The same counter
serves every inner product in the compression step. -/
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CriticalCounting.Threshold.Spin CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Lists

namespace FPTASBoth.Ising.Uniform

def oracle (x : Input) (e : Ix x) :=
  (layout x).oracle (e,true) (before _ e.val)ᶜ

namespace Engine

variable (E : Engine)

def contribution (x : Input) (e h : ℕ) (k : Addr) (a b : Record) : ℚ :=
  let l := a.2.2 ++ b.2.2
  if a.1 = b.1 then sgnK a.2.1 * sgnK b.2.1 *
    (E.avoid x e k h l - E.avoid x e k h (a.1.1 :: l))
  else 0

def inner (x : Input) (e h : ℕ) (k : Addr) (u v : SList Port) : ℚ :=
  ((records [] u).map fun a => ((records [] v).map (E.contribution x e h k a)).sum).sum

theorem inner_eq (x : Input) (e : Ix x) (h : ℕ) (k : Cell x) (u v : SList (Point x)) :
    E.inner x e.val h (addr k) (packList u) (packList v) = oracle x e h k u v := by
  unfold inner oracle Layout.oracle dotLists
  refine records_sum x _ _ ?_ u (avoid_nil x)
  intro a s ha
  refine records_sum x _ _ ?_ v (avoid_nil x)
  intro b t hb
  simp only [contribution,ha.1,hb.1,ha.2.1,hb.2.1,port_eq,E.avoid_eq,avoid_append,
    ha.2.2,hb.2.2,dotTerm]
  have hu := avoid_insert x (a.2.2 ++ b.2.2) s.1.1
  rw [avoid_append,ha.2.2,hb.2.2] at hu
  rw [show (port s.1).1 = s.1.1.val from rfl,hu]
  rfl

variable {A : Type} {ea : A ↪ List Bool} {x : A → Input} {e h : A → ℕ} {k : A → Addr}

theorem contribution_poly {a b : A → Record} (hx : ComputableInPolyTime x ea encInput)
    (he : ComputableInPolyTime e ea encUnary) (hh : ComputableInPolyTime h ea encUnary)
    (hk : ComputableInPolyTime k ea encAddr) (ha : ComputableInPolyTime a ea encRecord)
    (hb : ComputableInPolyTime b ea encRecord) :
    ComputableInPolyTime
      (fun y => E.contribution (x y) (e y) (h y) (k y) (a y) (b y)) ea encRat := by
  have hu := listAppend' ha.snd'.snd' hb.snd'.snd'
  have hv := cons' ha.fst'.fst' hu
  have hm := rat_sub' (E.avoid_poly hx he hk hh hu) (E.avoid_poly hx he hk hh hv)
  have ht := rat_mul' (DP.sgn_poly ha.snd'.fst') (DP.sgn_poly hb.snd'.fst')
  exact ite_decide (ha.fst'.decide_eq' hb.fst') (rat_mul' ht hm) (const 0)

theorem inner_poly {u v : A → SList Port} (hx : ComputableInPolyTime x ea encInput)
    (he : ComputableInPolyTime e ea encUnary) (hh : ComputableInPolyTime h ea encUnary)
    (hk : ComputableInPolyTime k ea encAddr) (hu : ComputableInPolyTime u ea encSL)
    (hv : ComputableInPolyTime v ea encSL) :
    ComputableInPolyTime (fun y => E.inner (x y) (e y) (h y) (k y) (u y) (v y)) ea encRat := by
  have hp := ComputableInPolyTime.fst (encProd ea encRecord) encRecord
  exact DP.pairSum_poly (f := fun y => E.contribution (x y) (e y) (h y) (k y))
    (records_poly.comp hu) (records_poly.comp hv)
    (E.contribution_poly (hx.comp hp.fst') (he.comp hp.fst') (hh.comp hp.fst')
      (hk.comp hp.fst') hp.snd' (ComputableInPolyTime.snd _ _))

#print axioms inner_poly
end Engine
end FPTASBoth.Ising.Uniform
