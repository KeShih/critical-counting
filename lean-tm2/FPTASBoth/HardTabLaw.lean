import FPTASBoth.HardTabLawDispatch

/-! Uniform law lookup on the true hard-core queries. The level of the
table and the departure time are independent. No membership assumption
on the supplied report is used anywhere. -/
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS (DirectedProblem Letter epsN nL)
open CritFPTAS.MSATab
open CritFPTAS.MSA (MSAConsts TabParams BoundsK)
open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM
namespace FPTASBoth.HardInput.TabLaw
open Problem
open private kOfM_val addN_val
  mulN_val lengthL_val subN_val
  from CritFPTAS.MSATabN_tabLawM_val
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 2048

variable {n d : ℕ}

theorem past_end (tp : TabParams) (P : DirectedProblem (Fin n) d) (m : ℕ) (q : ℚ)
    (j : ℕ) (hj : 26+12*nL d ≤ j) (x : Context n) (ℓ : Letter d) (T : List (Fin n)) :
    (tabLawM tp P m q j x.1 x.2 ℓ T).val = (ballLawM P (tp.R+1) x.1 x.2 T).val := by
  have h1 : ¬ j < 12 := by omega
  have h2 : ¬ j-12 = 0 := by omega
  have h3 : ¬ j-12-1 < 12 := by omega
  have h4 : ¬ j-12-1-12 < 12*nL d := by omega
  unfold tabLawM
  rw [val_bind,kOfM_val,val_bind,mulN_val,val_bind,mulN_val,val_bind,addN_val,
    val_bind,CritFPTAS.KEnum.lettersQM_val,val_bind,lengthL_val,lettersQ_length_nL,
    val_bind,mulN_val,val_bind,ltN_val,if_neg (by rw [decide_eq_false h1]; decide),
    val_bind,subN_val,val_bind,eqN_val,if_neg (by rw [decide_eq_false h2]; decide),
    val_bind,subN_val,val_bind,ltN_val,if_neg (by rw [decide_eq_false h3]; decide),
    val_bind,subN_val,val_bind,ltN_val,if_neg (by rw [decide_eq_false h4]; decide)]

theorem clamp_eq (tp : TabParams) (P : DirectedProblem (Fin n) d) (m : ℕ) (q : ℚ)
    (j : ℕ) (x : Context n) (ℓ : Letter d) (T : List (Fin n)) :
    (tabLawM tp P m q (min j (26+12*nL d)) x.1 x.2 ℓ T).val =
      (tabLawM tp P m q j x.1 x.2 ℓ T).val := by
  rcases le_total j (26+12*nL d) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h,past_end tp P m q _ le_rfl x,past_end tp P m q _ h x]

variable (K : MSAConsts d)

/-- The callback is total on all unary indices, with precisely the
large-index behavior of MSATab.tabLawM. -/
def callback (a : Visit d) :=
  tabLawM K.tp (problem a) a.x.n (K.c.s d a.x.n (epsN a.x.m))

abbrev table (a : Visit d) (s : ℕ) :=
  CritFPTAS.MSARun.tabsR K (Fin a.x.n) (problem a) a.x.n (epsN a.x.m) s

theorem callback_eq (a : Visit d) (s t : ℕ) (i : Fin (table K a s).k)
    (x : Context a.x.n) (ℓ : Letter d) (T : List (Fin a.x.n)) :
    (callback K a i.val x.1 x.2 ℓ T).val = (table K a s).law i t x.1 x.2 ℓ T :=
  tabLawM_val K.tp _ (problem a) (fun _ => 0) a.x.n (K.c.s d a.x.n (epsN a.x.m))
    t i x.1 x.2 ℓ T

section API
variable {E A : Type} {e : A ↪ List Bool} {ρ : E → A} {v : E → Visit d}
    {j : E → ℕ} {x : ∀ a, Context (v a).x.n} {ℓ : E → Letter d}
    {T : ∀ a, List (Fin (v a).x.n)}

theorem visitDepths (hk : BoundsK tabQ K)
    (hv : Realize e ρ encQuery (fun a => address (v a))) :
    Depths d K.tp e ρ (fun a => Params.cutoff K (v a)) := by
  have h := via hv ((Params.tableDepths K).pull v)
  have hu := h.post (ComputableInPolyTime.snd encUnary (encProd encUnary encUnary))
  exact ⟨hu.post (ComputableInPolyTime.fst encUnary encUnary),
    hu.post (ComputableInPolyTime.snd encUnary encUnary),
    via hv ((Params.wordCount K hk (d+2) K.tp.CH 0).pull v),
    via hv ((Params.wordCount K hk (d+2) K.tp.CQ 0).pull v)⟩

theorem lookup (hk : BoundsK tabQ K) (s t : E → ℕ)
    (i : ∀ a, Fin (table K (v a) (s a)).k)
    (hv : Realize e ρ encQuery (fun a => address (v a)))
    (hi : Realize e ρ encUnary (fun a => (i a).val))
    (hx : Realize e ρ encDart (fun a => dart (x a)))
    (hℓ : Realize e ρ encUnary (fun a => Keys.packLetter (ℓ a)))
    (ht : Realize e ρ encVertices (fun a => report (T a))) :
    Realize e ρ encRat (fun a =>
      (table K (v a) (s a)).law (i a) (t a) (x a).1 (x a).2 (ℓ a) (T a)) :=
  readTableLaw (P := fun a => problem (v a)) (x := x) (ℓ := ℓ) (T := T) K.tp
    (fun _ _ => 0) (fun a => (v a).x.n)
    (fun a => K.c.s d (v a).x.n (epsN (v a).x.m)) t i
    (visitDepths K hk (v := v) hv) (readProblem (a := v) hv) hi hx hℓ ht

theorem readCallback (hk : BoundsK tabQ K)
    (hv : Realize e ρ encQuery (fun a => address (v a)))
    (hj : Realize e ρ encUnary j)
    (hx : Realize e ρ encDart (fun a => dart (x a)))
    (hℓ : Realize e ρ encUnary (fun a => Keys.packLetter (ℓ a)))
    (ht : Realize e ρ encVertices (fun a => report (T a))) :
    Realize e ρ encRat (fun a => (callback K (v a) (j a) (x a).1 (x a).2 (ℓ a) (T a)).val) := by
  let i : ∀ a, Fin (table K (v a) 0).k := fun a =>
    ⟨min (j a) (26+12*nL d), by
      have hk' : (table K (v a) 0).k = 27+12*nL d :=
        tabQ_k_eq K.tp _ (problem (v a)) (fun _ => 0) (v a).x.n
          (K.c.s d (v a).x.n (epsN (v a).x.m)) 0
      rw [hk']
      omega⟩
  have hi : Realize e ρ encUnary (fun a => (i a).val) :=
    (hj.pair (Realize.const ρ e encUnary (26+12*nL d))).post unary_min
  refine rewriteOutput (lookup K hk (v := v) (x := x) (ℓ := ℓ) (T := T)
    (fun _ => 0) (fun _ => 0) i hv hi hx hℓ ht) ?_
  intro a
  rw [← callback_eq K (v a) 0 0 (i a) (x a)]
  exact clamp_eq _ _ _ _ (j a) (x a) _ _

end API

/-- Typed test domain, erased to ordinary rows, unary numbers, nullable
predecessor and a list of unary vertices. The trial index need not be legal. -/
structure Probe where
  z : Store.Row K
  time : ℕ
  trial : ℕ
  edge : Context (Store.visit K z).x.n
  letter : Letter d
  tuple : List (Fin (Store.visit K z).x.n)

abbrev encProbe := encProd (encProd Store.encRow encUnary)
  (encProd encUnary (encProd (encProd encPred encUnary) (encProd encUnary encVertices)))

def input (w : Probe K) :=
  ((Store.rowInput K w.z,w.time), w.trial, (w.edge.1.map Fin.val,w.edge.2.val),
    Keys.packLetter w.letter,report w.tuple)

theorem realize (hk : BoundsK tabQ K) :
    Realize encProbe (input K) encRat (fun w =>
      (callback K (Store.visit K w.z) w.trial w.edge.1 w.edge.2 w.letter w.tuple).val) := by
  have h : ComputableInPolyTime id encProbe encProbe := ComputableInPolyTime.id'
  have hr := h.fst'.fst'
  have hy := h.snd'.snd'.fst'
  have hl := h.snd'.snd'.snd'
  refine readCallback K hk (e := encProbe) (ρ := input K) (j := fun w => w.trial)
    (v := fun w => Store.visit K w.z) (x := fun w => w.edge)
    (ℓ := fun w => w.letter) (T := fun w => w.tuple)
    ⟨_,hr.fst'.fst',fun _ => rfl⟩ ⟨_,h.snd'.fst',fun _ => rfl⟩ ?_
    ⟨_,hl.fst',fun _ => rfl⟩ ⟨_,hl.snd',fun _ => rfl⟩
  refine ⟨_,(ofPredPoly.comp hy.fst').prod hy.snd',fun w => ?_⟩
  change (ofPred (w.edge.1.map Fin.val),w.edge.2.val) = dart w.edge
  rw [ofPred_eq] <;> rfl

/-- A single polynomial machine agrees simultaneously with the mirror
on every probe and the original public law on every requested trial. -/
theorem machine (hk : BoundsK tabQ K) :
    ∃ p, ComputableInPolyTime p encProbe encRat ∧
      (∀ w : Probe K, p (input K w) =
        (callback K (Store.visit K w.z) w.trial w.edge.1 w.edge.2 w.letter w.tuple).val) ∧
      ∀ (w : Probe K) (s : ℕ) (i : Fin (table K (Store.visit K w.z) s).k),
        w.trial = i.val → p (input K w) =
          (table K (Store.visit K w.z) s).law i w.time w.edge.1 w.edge.2 w.letter w.tuple := by
  obtain ⟨p,hp,he⟩ := realize K hk
  refine ⟨p,hp,he,fun w s i hi => ?_⟩
  rw [he]
  dsimp only
  rw [hi]
  exact callback_eq K _ s w.time i w.edge w.letter w.tuple

#print axioms lookup
#print axioms readCallback
#print axioms realize
#print axioms machine
end FPTASBoth.HardInput.TabLaw
