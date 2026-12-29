import FPTASBoth.Comp.CovTables
import FPTASBoth.Comp.KeysProduct
import FPTASBoth.HardTabLaw
import FPTASBoth.CIT.Gamma
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat.Sum

/-! A full product of trial laws for the doubled table. We read the
actual trial number from the loop index and extract vertices in their
original order. Missing reports are empty, just as in CIT.lawProd. -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS (TKey)
open CritFPTAS.MSA (MSAConsts BoundsK)
namespace FPTASBoth.HardInput.Store.CompAlg.MixRow.Cov
open Problem Keys

variable {n d : ℕ}

def tupleAt (κ : TKey (Fin n) d) (i : ℕ) : List (Fin n) :=
  (κ.2.2.2.2.getD i []).map Prod.fst

def probe (q : Query) (κ : Key) (i : ℕ) : Departure × ℕ × List ℕ :=
  ((q,κ.2.1,κ.2.2.1,κ.2.2.2.1),i,(κ.2.2.2.2.getD i []).map Prod.fst)

theorem probe_eq (a : Visit d) (κ : TKey (Fin a.x.n) d) (i : ℕ) :
    probe (address a) (packKey κ) i =
      (departure a κ.2.1 κ.2.2.1 κ.2.2.2.1,i,(tupleAt κ i).map Fin.val) := by
  have hg : (κ.2.2.2.2.map packReport).getD i [] =
      packReport (κ.2.2.2.2.getD i []) :=
    List.getD_map (n := i) κ.2.2.2.2 [] packReport
  simp only [probe,packKey,departure,tupleAt]
  rw [hg]
  simp only [packReport,List.map_map,Function.comp_def,packReading] <;> rfl

theorem probe_poly {X : Type} {e : X ↪ List Bool}
    {q : X → Query} {k : X → Key} {i : X → ℕ}
    (hq : ComputableInPolyTime q e encQuery)
    (hk : ComputableInPolyTime k e encKey) (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => probe (q x) (k x) (i x)) e encLaw := by
  have hr := listGetDWithInput hk.snd'.snd'.snd'.snd' hi []
  have ht := (ComputableInPolyTime.map
    (ComputableInPolyTime.fst encUnary (encSilentOption encMove))).comp hr
  exact (hq.prod (hk.snd'.fst'.prod (hk.snd'.snd'.fst'.prod hk.snd'.snd'.snd'.fst'))).prod
    (hi.prod ht)

variable (K : MSAConsts d) (hk : BoundsK CritFPTAS.MSATab.tabQ K)

include hk
theorem singleLaw_realize : Realize encLaw lawInput encRat (singleLaw K) := by
  have h : ComputableInPolyTime (fun y => y) encLaw encLaw := id'
  refine TabLaw.readCallback K hk (v := fun y : Question d => y.x.a)
    (j := fun y => y.i.val) (x := fun y => (y.x.p,y.x.c))
    (ℓ := fun y => y.x.ℓ) (T := fun y => y.T)
    ⟨_,h.fst'.fst',fun _ => rfl⟩ ⟨_,h.snd'.fst',fun _ => rfl⟩ ?_
    ⟨_,h.fst'.snd'.snd'.snd',fun _ => rfl⟩ ⟨_,h.snd'.snd',fun _ => rfl⟩
  refine ⟨_,(ofPredPoly.comp h.fst'.snd'.fst').prod h.fst'.snd'.snd'.fst',?_⟩
  intro y
  change (ofPred (y.x.p.map Fin.val),y.x.c.val) = dart (y.x.p,y.x.c)
  rw [ofPred_eq] <;> rfl

variable {E A : Type} {e : A ↪ List Bool} {ρ : E → A}

theorem readDoubleFactor (z : E → Row K) (t : E → ℕ)
    (κ : ∀ x, TKey (Fin (visit K (z x)).x.n) d)
    (i : ∀ x, Fin ((rowTable K (z x)).append (rowTable K (z x))).k)
    (ha : Realize e ρ encQuery (fun x => address (visit K (z x))))
    (hc : Realize e ρ encKey (fun x => packKey (κ x)))
    (hi : Realize e ρ encUnary (fun x => (i x).val)) :
    Realize e ρ encRat (fun x =>
      ((rowTable K (z x)).append (rowTable K (z x))).law (i x) (t x) (κ x).2.1
        (κ x).2.2.1 (κ x).2.2.2.1 (tupleAt (κ x) (i x).val)) := by
  refine EKeys.via ?_ (double_law_realize K z t
    (fun x => (κ x).2.1) (fun x => (κ x).2.2.1) (fun x => (κ x).2.2.2.1) i
    (fun x => tupleAt (κ x) (i x).val) (singleLaw_realize K hk))
  obtain ⟨a,ha,ha'⟩ := ha
  obtain ⟨c,hc,hc'⟩ := hc
  obtain ⟨j,hj,hj'⟩ := hi
  refine ⟨_,probe_poly ha hc hj,fun x => ?_⟩
  change probe (a (ρ x)) (c (ρ x)) (j (ρ x)) = _
  rw [ha',hc',hj',probe_eq]

/-- The layer time t is independent of the table height and of the time
stored inside the packed key. The proof also covers keys outside support. -/
theorem readDoubleLawProd (z : E → Row K) (t : E → ℕ)
    (κ : ∀ x, TKey (Fin (visit K (z x)).x.n) d)
    (ha : Realize e ρ encQuery (fun x => address (visit K (z x))))
    (hc : Realize e ρ encKey (fun x => packKey (κ x))) :
    Realize e ρ encRat (fun x =>
      CIT.lawProd ((rowTable K (z x)).append (rowTable K (z x))) (t x) (κ x)) := by
  let T (x : E) := (rowTable K (z x)).append (rowTable K (z x))
  let law (x : E) (i : Fin (T x).k) := (T x).law i (t x) (κ x).2.1
    (κ x).2.2.1 (κ x).2.2.2.1 (tupleAt (κ x) i.val)
  let l (x : E) := List.finRange (T x).k
  have hl : Realize e ρ (encList encUnary) (fun x => (l x).map Fin.val) := by
    refine ⟨_,const (List.range (trials d + trials d)),fun x => ?_⟩
    change List.range (trials d + trials d) = (List.finRange (T x).k).map Fin.val
    rw [finRange_eq]
    exact congrArg List.range (double_trials K (z x)).symm
  have hm : Realize e ρ (encList encRat) (fun x => (l x).map (law x)) := by
    refine EKeys.mapEnc (α := fun x => Fin (T x).k) (l := l)
      (fun _ i => i.val) law hl ?_
    let I := Σ x : E, {i // i ∈ l x}
    let π (w : I) := w.1
    let val (w : I) := w.2.val.val
    exact readDoubleFactor K hk (z ∘ π) (t ∘ π)
      (fun w => κ w.1) (fun w => w.2.val)
      (ha.extend (c := encUnary) π val) (hc.extend (c := encUnary) π val)
      ⟨_,ComputableInPolyTime.snd e encUnary,fun _ => rfl⟩
  obtain ⟨f,hf,he⟩ := hm
  refine ⟨_,rat_prod.comp hf,fun x => ?_⟩
  change (f (ρ x)).prod = _
  simp only [he,CIT.lawProd,Fin.prod_univ_def] <;> rfl

#print axioms singleLaw_realize
#print axioms readDoubleFactor
#print axioms readDoubleLawProd
end FPTASBoth.HardInput.Store.CompAlg.MixRow.Cov
