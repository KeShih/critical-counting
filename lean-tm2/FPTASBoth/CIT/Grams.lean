import FPTASBoth.CIT.CenterData
import FPTASBoth.CIT.Avoid
import FPTASBoth.CIT.Engine
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat

/-! The two finite integrals used to build a CIT cut. The first terminal
test compares visit counts on a live walk. The second also checks the end
dart of each centre, including its optional predecessor. All exponents are
computed in unary. -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS CritFPTAS.CITN

noncomputable section
namespace FPTASBoth.HardInput.CIT
variable {d n J : ℕ}

namespace Grams

def request (p : Problem.Raw) (j : ℕ) (a b : Visits) : Model :=
  (p,(j,a,b,[],none),0)

/-- Final weight for the centre selection integral. -/
def sameCount (θ B : ℚ) (j : ℕ) (u : State) : ℚ :=
  if u.1.isSome && decide (u.2.1 = u.2.2.1) && decide (u.2.1 ≤ j)
  then (1 + θ) ^ (2 * u.2.1) / B ^ 2 else 0

/-- Final weight for the regularized Gram matrix. -/
def sameEnd (θ B : ℚ) (j : ℕ) (a b : Dart) (u : State) : ℚ :=
  if decide (u.1 = a) && decide (a = b) && a.isSome &&
     decide (u.2.1 ≤ j) && decide (u.2.2.1 ≤ j)
  then (1 + θ) ^ (u.2.1 + u.2.2.1) / B ^ 2 else 0

theorem sameCount_eq (θ B : ℚ) (u : CSt (Fin n) J 0) :
    sameCount θ B J (state u) = cgFin θ B J u := by
  rcases u with ⟨w,a,b,t⟩
  cases w <;> simp [sameCount,state,cgFin,dart,WSt.toDart,Fin.val_inj]
  refine ite_congr (propext ?_) (fun _ => rfl) (fun _ => rfl)
  exact and_congr Iff.rfl (decide_eq_true_iff (p := a.val ≤ J))

theorem dart_eq_iff (a b : WSt (Fin n)) : dart a = dart b ↔ a.toDart = b.toDart :=
  ⟨fun h => congrArg WSt.toDart (dart_injective h),
   fun h => by simp only [dart,h]⟩

theorem dart_live (a : WSt (Fin n)) : (dart a).isSome = a.toDart.isSome := by
  cases a <;> rfl

theorem sameEnd_eq (θ B : ℚ) (a b : WSt (Fin n)) (u : CSt (Fin n) J 0) :
    sameEnd θ B J (dart a) (dart b) (state u) =
      ygFin θ B J a.toDart b.toDart u := by
  rcases u with ⟨w,i,k,t⟩
  simp only [sameEnd,state,ygFin,Bool.and_eq_true,decide_eq_true_eq,
    dart_eq_iff,dart_live,and_assoc]
  refine ite_congr (propext ?_) (fun _ => rfl) (fun _ => rfl)
  exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
    (and_congr (decide_eq_true_iff (p := i.val ≤ J)) (decide_eq_true_iff (p := k.val ≤ J)))))

section Poly
variable {X : Type} {e : X ↪ List Bool} {θ B : X → ℚ} {j : X → ℕ}
    {u : X → State}

theorem request_poly {p : X → Problem.Raw} {a b : X → Visits}
    (hp : ComputableInPolyTime p e Problem.encRaw) (hj : ComputableInPolyTime j e encUnary)
    (ha : ComputableInPolyTime a e encVisits) (hb : ComputableInPolyTime b e encVisits) :
    ComputableInPolyTime (fun x => request (p x) (j x) (a x) (b x)) e encModel :=
  hp.prod ((hj.prod (ha.prod (hb.prod (const ([],none))))).prod (const 0))

theorem sameCount_poly (hθ : ComputableInPolyTime θ e encRat)
    (hB : ComputableInPolyTime B e encRat) (hj : ComputableInPolyTime j e encUnary)
    (hu : ComputableInPolyTime u e encState) :
    ComputableInPolyTime (fun x => sameCount (θ x) (B x) (j x) (u x)) e encRat := by
  have ha := hu.snd'.fst'
  have hb := hu.snd'.snd'.fst'
  have htest := bool_and' (bool_and' (optionIsSome hu.fst') (ha.decide_eq' hb))
    (unary_le' ha hj)
  exact ComputableInPolyTime.ite htest
    (rat_div' (rat_pow' (rat_add' (const 1) hθ) (unary_mul' (const 2) ha))
      (rat_pow' hB (const 2))) (const 0)

theorem sameEnd_poly {a b : X → Dart} (hθ : ComputableInPolyTime θ e encRat)
    (hB : ComputableInPolyTime B e encRat) (hj : ComputableInPolyTime j e encUnary)
    (ha : ComputableInPolyTime a e encDart) (hb : ComputableInPolyTime b e encDart)
    (hu : ComputableInPolyTime u e encState) :
    ComputableInPolyTime (fun x => sameEnd (θ x) (B x) (j x) (a x) (b x) (u x))
      e encRat := by
  have hi := hu.snd'.fst'
  have hk := hu.snd'.snd'.fst'
  have hdart := bool_and' (bool_and' (hu.fst'.decide_eq' ha) (ha.decide_eq' hb))
    (optionIsSome ha)
  have htest := bool_and' (bool_and' hdart (unary_le' hi hj)) (unary_le' hk hj)
  exact ComputableInPolyTime.ite htest
    (rat_div' (rat_pow' (rat_add' (const 1) hθ) (unary_add' hi hk))
      (rat_pow' hB (const 2))) (const 0)
end Poly
end Grams

open Grams

def centerEstimate (d : ℕ) (p : Problem.Raw) (θ B : ℚ) (J s MA : ℕ) (a b : Visits) : ℚ :=
  engine d (request p J a b) s MA (sameCount θ B J)

theorem centerEstimate_eq (hd : 1 ≤ d) (P : DirectedProblem (Fin n) d)
    (θ B : ℚ) (J s MA : ℕ) (hm : 0 < MA) (a b : List (Fin n × MoveType (Fin n) d)) :
    centerEstimate d (Problem.pack P) θ B J s MA (visits a) (visits b) =
      ghat P θ B J s MA a b :=
  engine_eq hd P ⟨J,a,b,[],none⟩ 0 s MA hm (cgFin θ B J) (sameCount θ B J)
    (fun u => sameCount_eq θ B u)

/-- Keep the raw avoidance probability and the square of the centre
integral separate, using the union list in its original order. -/
def centerGram (d : ℕ) (p : Problem.Raw) (θ B : ℚ) (J s MA r : ℕ)
    (u : Dart) (a b : Center) : ℚ :=
  avoid d (request p 0 [] []) (u,0,0,0) (a.2.1 ++ b.2.1) r *
    centerEstimate d p θ B J s MA a.2.2.1 b.2.2.1 ^ 2

theorem centerGram_eq (hd : 1 ≤ d) (P : DirectedProblem (Fin n) d)
    (θ B : ℚ) (J s MA r : ℕ) (hm : 0 < MA) (u : WSt (Fin n)) (a b : HRec (Fin n) d) :
    centerGram d (Problem.pack P) θ B J s MA r (dart u) (center a) (center b) =
      hGram P θ B J s MA r u a b := by
  simp only [centerGram,center,hGram,centerEstimate_eq hd P θ B J s MA hm,← List.map_append]
  exact congrArg (fun q : ℚ => q * ghat P θ B J s MA a.D b.D ^ 2)
    (avoid_eq P wSpec 0 0 (fun _ => 0) (u,0,0,0) (a.E ++ b.E) r)

def gramEntry (d : ℕ) (p : Problem.Raw) (θ B : ℚ) (J s MA : ℕ) (a b : Center) : ℚ :=
  B ^ 2 * engine d (request p J a.2.2.1 b.2.2.1) s MA (sameEnd θ B J a.1 b.1)

theorem gramEntry_eq (hd : 1 ≤ d) (P : DirectedProblem (Fin n) d)
    (θ B : ℚ) (J s MA : ℕ) (hm : 0 < MA) (a b : HRec (Fin n) d) :
    gramEntry d (Problem.pack P) θ B J s MA (center a) (center b) =
      gEnt P θ B J s MA a b :=
  congrArg (fun q : ℚ => B ^ 2 * q)
    (engine_eq hd P ⟨J,a.D,b.D,[],none⟩ 0 s MA hm (ygFin θ B J a.u.toDart b.u.toDart)
      (sameEnd θ B J (dart a.u) (dart b.u)) (fun u => sameEnd_eq θ B a.u b.u u))

section Poly
variable {X : Type} {e : X ↪ List Bool} {p : X → Problem.Raw} {θ B : X → ℚ}
    {J s MA r : X → ℕ} {u : X → Dart} {a b : X → Center}

theorem centerEstimate_poly (d : ℕ) {v w : X → Visits}
    (hp : ComputableInPolyTime p e Problem.encRaw)
    (hθ : ComputableInPolyTime θ e encRat) (hB : ComputableInPolyTime B e encRat)
    (hJ : ComputableInPolyTime J e encUnary) (hs : ComputableInPolyTime s e encUnary)
    (hMA : ComputableInPolyTime MA e encUnary)
    (hv : ComputableInPolyTime v e encVisits) (hw : ComputableInPolyTime w e encVisits) :
    ComputableInPolyTime (fun x => centerEstimate d (p x) (θ x) (B x) (J x) (s x)
      (MA x) (v x) (w x)) e encRat := by
  have hx := ComputableInPolyTime.fst e encState
  exact engine_poly d (f := fun x => sameCount (θ x) (B x) (J x))
    (request_poly hp hJ hv hw) hs hMA
    (sameCount_poly (hθ.comp hx) (hB.comp hx) (hJ.comp hx) (ComputableInPolyTime.snd e encState))

theorem centerGram_poly (d : ℕ) (hp : ComputableInPolyTime p e Problem.encRaw)
    (hθ : ComputableInPolyTime θ e encRat) (hB : ComputableInPolyTime B e encRat)
    (hJ : ComputableInPolyTime J e encUnary) (hs : ComputableInPolyTime s e encUnary)
    (hMA : ComputableInPolyTime MA e encUnary) (hr : ComputableInPolyTime r e encUnary)
    (hu : ComputableInPolyTime u e encDart)
    (ha : ComputableInPolyTime a e encCenter) (hb : ComputableInPolyTime b e encCenter) :
    ComputableInPolyTime (fun x => centerGram d (p x) (θ x) (B x) (J x) (s x)
      (MA x) (r x) (u x) (a x) (b x)) e encRat :=
  rat_mul'
    (avoid_poly d (request_poly hp (const 0) (const []) (const [])) (hu.prod (const (0,0,0)))
      (listAppend' ha.snd'.fst' hb.snd'.fst') hr)
    (rat_pow' (centerEstimate_poly d hp hθ hB hJ hs hMA ha.snd'.snd'.fst' hb.snd'.snd'.fst')
      (const 2))

theorem gramEntry_poly (d : ℕ) (hp : ComputableInPolyTime p e Problem.encRaw)
    (hθ : ComputableInPolyTime θ e encRat) (hB : ComputableInPolyTime B e encRat)
    (hJ : ComputableInPolyTime J e encUnary) (hs : ComputableInPolyTime s e encUnary)
    (hMA : ComputableInPolyTime MA e encUnary)
    (ha : ComputableInPolyTime a e encCenter) (hb : ComputableInPolyTime b e encCenter) :
    ComputableInPolyTime (fun x => gramEntry d (p x) (θ x) (B x) (J x) (s x)
      (MA x) (a x) (b x)) e encRat := by
  have hx := ComputableInPolyTime.fst e encState
  exact rat_mul' (rat_pow' hB (const 2))
    (engine_poly d (f := fun x => sameEnd (θ x) (B x) (J x) (a x).1 (b x).1)
      (request_poly hp hJ ha.snd'.snd'.fst' hb.snd'.snd'.fst') hs hMA
      (sameEnd_poly (hθ.comp hx) (hB.comp hx) (hJ.comp hx) (ha.fst'.comp hx) (hb.fst'.comp hx)
        (ComputableInPolyTime.snd e encState)))
end Poly

#print axioms centerEstimate_eq
#print axioms centerEstimate_poly
#print axioms centerGram_eq
#print axioms centerGram_poly
#print axioms gramEntry_eq
#print axioms gramEntry_poly
end FPTASBoth.HardInput.CIT
end
