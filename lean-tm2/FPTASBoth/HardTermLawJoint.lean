import FPTASBoth.HardTabLaw
import FPTASBoth.CIT.Instance
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat.Sum

/-! Joint contact laws on packed keys. The substituted table tests the
explicit layer of the CIT call. It does not read the time field of the key.
The ball trial and all zero or repeated report entries keep their order. -/
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS (Letter TKey)
open CritFPTAS.MSA (MSAConsts BoundsK)
open CritFPTAS.MSARun (jLawM jLawM_val)
open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Cost (eqC)
namespace FPTASBoth.HardInput.Store.Terms.Joint
open Problem
set_option maxHeartbeats 210000
set_option maxRecDepth 768

variable {d n : ℕ}

def edge (κ : TKey (Fin n) d) : Context n := (κ.2.1,κ.2.2.1)

def tuple (i : ℕ) (κ : TKey (Fin n) d) : List (Fin n) :=
  (κ.2.2.2.2.getD i []).map Prod.fst

def unpack (i : ℕ) (q : Keys.Key) : List ℕ :=
  (q.2.2.2.2.getD i []).map Prod.fst

theorem unpack_eq (i : ℕ) (κ : TKey (Fin n) d) :
    unpack i (Keys.packKey κ) = TabLaw.report (tuple i κ) := by
  change ((κ.2.2.2.2.map Keys.packReport).getD i (Keys.packReport (n := n) (d := d) [])).map Prod.fst =
    ((κ.2.2.2.2.getD i []).map Prod.fst).map Fin.val
  rw [List.getD_map]
  simp only [Keys.packReport,List.map_map] <;> rfl

theorem unpack_poly (i : ℕ) :
    ComputableInPolyTime (unpack i) Keys.encKey encVertices := by
  have h : ComputableInPolyTime id Keys.encKey Keys.encKey := ComputableInPolyTime.id'
  have hp := ComputableInPolyTime.fst encUnary (encSilentOption Keys.encMove)
  exact (ComputableInPolyTime.map hp).comp
    (listGetDWithInput h.snd'.snd'.snd'.snd' (const i) [])

def width (d : ℕ) := Keys.trials d + (Keys.trials d + 1)

variable (K : MSAConsts d)

/-- The two heights can differ even when both use the same family. -/
abbrev combined (v : Visit d) (t u s : ℕ) (l : Letter d) :=
  (TabLaw.table K v t).append
    ((CritFPTAS.I4.substTab (TabLaw.table K v u) s l).append
      (CritFPTAS.ContactAsm.ballReadQ (problem v) (K.r+2)))

theorem level_width (v : Visit d) (t : ℕ) : (TabLaw.table K v t).k = Keys.trials d :=
  Keys.trial_count K _ (problem v) v.x.n (CritFPTAS.epsN v.x.m) t

theorem combined_width (v : Visit d) (t u s : ℕ) (l : Letter d) :
    (combined K v t u s l).k = width d := by
  change (TabLaw.table K v t).k + ((TabLaw.table K v u).k + 1) = _
  rw [level_width,level_width] <;> rfl

def score (v : Visit d) (s : ℕ) (l : Letter d) (i j : ℕ) (κ : TKey (Fin v.x.n) d) :=
  (jLawM (problem v) (TabLaw.callback K v) (Keys.trials d) (K.r+2)
    s l i j κ.2.1 κ.2.2.1 κ.2.2.2.1 (tuple i κ)).val

theorem score_eq (v : Visit d) (t u s : ℕ) (l : Letter d)
    (i : Fin (combined K v t u s l).k) (j : ℕ) (κ : TKey (Fin v.x.n) d) :
    score K v s l i.val j κ = (combined K v t u s l).law i j
      κ.2.1 κ.2.2.1 κ.2.2.2.1 (tuple i.val κ) := by
  unfold score
  rw [← level_width K v t]
  exact jLawM_val (problem v) (TabLaw.table K v) (TabLaw.callback K v)
    (fun t' a j' p c ℓ T => TabLaw.callback_eq K v t' j' a (p,c) ℓ T)
    (fun t' u' => (level_width K v t').trans (level_width K v u').symm)
    t u (K.r+2) s l i j κ.2.1 κ.2.2.1 κ.2.2.2.1 (tuple i.val κ)

def product (v : Visit d) (s : ℕ) (l : Letter d) (j : ℕ) (κ : TKey (Fin v.x.n) d) :=
  ((List.finRange (width d)).map fun i => score K v s l i.val j κ).prod

theorem product_eq (v : Visit d) (t u s : ℕ) (l : Letter d) (j : ℕ)
    (κ : TKey (Fin v.x.n) d) :
    product K v s l j κ = CIT.lawProd (combined K v t u s l) j κ := by
  rw [product,← combined_width K v t u s l,CIT.lawProd,Fin.prod_univ_def]
  exact congrArg List.prod (List.map_congr_left fun i _ => score_eq K v t u s l i j κ)

section Programs
variable {E A : Type} {e : A ↪ List Bool} {ρ : E → A} {v : E → Visit d}
  {s j : E → ℕ} {l : E → Letter d} {κ : ∀ a, TKey (Fin (v a).x.n) d}

theorem readEdge (hq : Realize e ρ Keys.encKey (fun a => Keys.packKey (κ a))) :
    Realize e ρ encDart (fun a => dart (edge (κ a))) := by
  obtain ⟨p,hp,ep⟩ := hq
  refine ⟨_,(Local.arrivalPoly hp.snd'.fst').prod hp.snd'.snd'.fst',fun a => ?_⟩
  change (Local.arrival (p (ρ a)).2.1,(p (ρ a)).2.2.1) = _
  rw [ep]
  simp only [Keys.packKey,Local.arrival_eq,edge,dart]

theorem readTuple (i : ℕ) (hq : Realize e ρ Keys.encKey (fun a => Keys.packKey (κ a))) :
    Realize e ρ encVertices (fun a => TabLaw.report (tuple i (κ a))) :=
  TabLaw.rewriteOutput (hq.post (unpack_poly i)) (fun a => unpack_eq i (κ a))

theorem readSubstitution {m : E → Letter d} (hj : Realize e ρ encUnary j)
    (hs : Realize e ρ encUnary s)
    (hl : Realize e ρ encUnary (fun a => Keys.packLetter (l a)))
    (hm : Realize e ρ encUnary (fun a => Keys.packLetter (m a))) :
    Realize e ρ encUnary (fun a => Keys.packLetter (if j a = s a then l a else m a)) := by
  obtain ⟨p,hp,ep⟩ := hj
  obtain ⟨q,hq,eq⟩ := hs
  obtain ⟨r,hr,er⟩ := hl
  obtain ⟨u,hu,eu⟩ := hm
  refine ⟨_,ite_decide (hp.decide_eq' hq) hr hu,fun a => ?_⟩
  change (if p (ρ a) = q (ρ a) then r (ρ a) else u (ρ a)) = _
  by_cases h : j a = s a <;> simp only [ep,eq,er,eu,h,↓reduceIte]

private theorem jointCases (P : CritFPTAS.DirectedProblem (Fin n) d)
    (law : ℕ → Option (Fin n) → Fin n → Letter d → List (Fin n) → TimeM ℚ)
    (k R s : ℕ) (l : Letter d) (i j : ℕ) (p : Option (Fin n)) (c : Fin n)
    (m : Letter d) (T : List (Fin n)) :
    (jLawM P law k R s l i j p c m T).val =
      if i < k then (law i p c m T).val
      else if i-k < k then (law (i-k) p c (if j = s then l else m) T).val
      else (CritFPTAS.MSATab.ballLawM P R p c T).val := by
  by_cases hi : i < k
  · simp only [jLawM,ltN,val_bind,val_charge,decide_eq_true_eq,hi,↓reduceIte]
  by_cases hu : i-k < k
  · by_cases he : j = s <;>
      simp only [jLawM,ltN,subN,eqC,val_bind,val_charge,decide_eq_true_eq,hi,hu,he,↓reduceIte]
  · simp only [jLawM,ltN,subN,val_bind,val_charge,decide_eq_true_eq,hi,hu,↓reduceIte]

theorem readScore (hk : BoundsK CritFPTAS.MSATab.tabQ K) (i : ℕ)
    (hv : Realize e ρ encQuery (fun a => address (v a)))
    (hs : Realize e ρ encUnary s)
    (hl : Realize e ρ encUnary (fun a => Keys.packLetter (l a)))
    (hj : Realize e ρ encUnary j)
    (hq : Realize e ρ Keys.encKey (fun a => Keys.packKey (κ a))) :
    Realize e ρ encRat (fun a => score K (v a) (s a) (l a) i (j a) (κ a)) := by
  let m : E → Letter d := fun a => (κ a).2.2.2.1
  have hx := readEdge (v := v) (κ := κ) hq
  have ht := readTuple (v := v) (κ := κ) i hq
  have hm : Realize e ρ encUnary (fun a => Keys.packLetter (m a)) := by
    obtain ⟨p,hp,ep⟩ := hq
    exact ⟨_,hp.snd'.snd'.snd'.fst',fun a =>
      congrArg (fun q : Keys.Key => q.2.2.2.1) (ep a)⟩
  by_cases hi : i < Keys.trials d
  · have h := TabLaw.readCallback K hk (v := v) (x := fun a => edge (κ a))
      (ℓ := m) (T := fun a => tuple i (κ a)) hv (Realize.const ρ e encUnary i) hx hm ht
    refine TabLaw.rewriteOutput h (fun a => ?_)
    simp only [score,jointCases,hi,↓reduceIte,edge,m]
  by_cases hu : i - Keys.trials d < Keys.trials d
  · have hsub := readSubstitution (l := l) (m := m) hj hs hl hm
    have h := TabLaw.readCallback K hk (v := v) (x := fun a => edge (κ a))
      (ℓ := fun a => if j a = s a then l a else m a) (T := fun a => tuple i (κ a))
      hv (Realize.const ρ e encUnary (i - Keys.trials d)) hx hsub ht
    refine TabLaw.rewriteOutput h (fun a => ?_)
    simp only [score,jointCases,hi,hu,↓reduceIte,edge,m]
  · have h := TabLaw.readBallLaw (P := fun a => problem (v a)) (x := fun a => edge (κ a))
      (T := fun a => tuple i (κ a)) (K.r+2) m (readProblem (a := v) hv) hx ht
    refine TabLaw.rewriteOutput h (fun a => ?_)
    simp only [score,jointCases,hi,hu,↓reduceIte,edge]

theorem readProduct (hk : BoundsK CritFPTAS.MSATab.tabQ K)
    (hv : Realize e ρ encQuery (fun a => address (v a)))
    (hs : Realize e ρ encUnary s)
    (hl : Realize e ρ encUnary (fun a => Keys.packLetter (l a)))
    (hj : Realize e ρ encUnary j)
    (hq : Realize e ρ Keys.encKey (fun a => Keys.packKey (κ a))) :
    Realize e ρ encRat (fun a => product K (v a) (s a) (l a) (j a) (κ a)) := by
  have h := TabLaw.finiteMap (List.finRange (width d))
    (f := fun a i => score K (v a) (s a) (l a) i.val (j a) (κ a))
    (fun i => readScore K hk (v := v) (κ := κ) (l := l) i.val hv hs hl hj hq)
  exact h.post rat_prod

end Programs
#print axioms score_eq
#print axioms product_eq
#print axioms readScore
#print axioms readProduct
end FPTASBoth.HardInput.Store.Terms.Joint
