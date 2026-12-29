import FPTASBoth.Comp.CovInputs

/-! Lifting a single-table lookup implementation to both inputs of CIT.
The height, context time and cut may all differ. The typed dispatchers do
not restrict the list T supplied to a law query. -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS (Letter)
open CritFPTAS.MSA (MSAConsts)
open CritFPTAS.CompC (suppAppend)

namespace FPTASBoth.HardInput.Store.CompAlg.MixRow.Cov

abbrev Departure := Query × Option ℕ × ℕ × ℕ
abbrev encDeparture : Departure ↪ List Bool :=
  encProd encQuery (encProd (encSilentOption encUnary) (encProd encUnary encUnary))
abbrev encLaw := encProd encDeparture (encProd encUnary (encList encUnary))
abbrev encRows := encList (encList (encList encUnary))

variable {d n : ℕ}

def departure (a : Visit d) (p : Option (Fin a.x.n)) (c : Fin a.x.n) (ℓ : Letter d) :
    Departure := (address a,p.map Fin.val,c.val,Keys.packLetter ℓ)

def rows (v : List (List (List (Fin n)))) := v.map (List.map (List.map Fin.val))

structure Point (d : ℕ) where
  a : Visit d
  p : Option (Fin a.x.n)
  c : Fin a.x.n
  ℓ : Letter d

structure Question (d : ℕ) where
  x : Point d
  i : Fin (Keys.trials d)
  T : List (Fin x.a.x.n)

def pointInput (x : Point d) := departure x.a x.p x.c x.ℓ
def lawInput (y : Question d) := (pointInput y.x,y.i.val,y.T.map Fin.val)

variable (K : MSAConsts d)

def singleRow (x : Point d) :=
  rows (CritFPTAS.MSATab.tabRowM K.tp (problem x.a) x.a.x.n
    (tolerance K x.a) x.p x.c x.ℓ).val

def singleLaw (y : Question d) :=
  (CritFPTAS.MSATab.tabLawM K.tp (problem y.x.a) y.x.a.x.n
    (tolerance K y.x.a) y.i.val y.x.p y.x.c y.x.ℓ y.T).val

section Varying
variable {E : Type} (z : E → Row K) (j : E → ℕ)
    (p : ∀ x, Option (Fin (visit K (z x)).x.n)) (c : ∀ x, Fin (visit K (z x)).x.n)
    (ℓ : E → Letter d)
    (i : ∀ x, Fin ((rowTable K (z x)).append (rowTable K (z x))).k)
    (T : ∀ x, List (Fin (visit K (z x)).x.n))

theorem row_realize (h : Realize encDeparture pointInput encRows (singleRow K)) :
    Realize encDeparture (fun x => departure (visit K (z x)) (p x) (c x) (ℓ x))
      encRows (fun x => rows (List.ofFn fun a => (rowSupp K (z x)).L a (j x) (p x) (c x) (ℓ x))) := by
  obtain ⟨f,hf,he⟩ := h
  refine ⟨f,hf,fun x => ?_⟩
  exact (he ⟨visit K (z x),p x,c x,ℓ x⟩).trans (congrArg rows (row_lists K
    (z x) (j x) (p x) (c x) (ℓ x)))

theorem double_rows_realize (h : Realize encDeparture pointInput encRows (singleRow K)) :
    Realize encDeparture (fun x => departure (visit K (z x)) (p x) (c x) (ℓ x))
      encRows (fun x => rows (List.ofFn fun a =>
        (suppAppend (rowSupp K (z x)) (rowSupp K (z x))).L a (j x) (p x) (c x) (ℓ x))) := by
  obtain ⟨f,hf,he⟩ := row_realize K z j p c ℓ h
  refine ⟨_,listAppend' hf hf,fun x => ?_⟩
  rw [he]
  dsimp only
  erw [lists_eq (rowTable K (z x)) (rowSupp K (z x)) (j x) (p x) (c x) (ℓ x)]
  simp only [rows,List.map_append]
  rfl

theorem double_law_realize (h : Realize encLaw lawInput encRat (singleLaw K)) :
    Realize encLaw (fun x =>
      (departure (visit K (z x)) (p x) (c x) (ℓ x),(i x).val,(T x).map Fin.val))
      encRat (fun x => ((rowTable K (z x)).append (rowTable K (z x))).law
        (i x) (j x) (p x) (c x) (ℓ x) (T x)) := by
  obtain ⟨f,hf,he⟩ := h
  have hp := ComputableInPolyTime.fst encDeparture (encProd encUnary (encList encUnary))
  have ht := ComputableInPolyTime.snd encDeparture (encProd encUnary (encList encUnary))
  refine ⟨_,hf.comp (hp.prod ((trial_poly (const (Keys.trials d)) ht.fst').prod ht.snd')),?_⟩
  intro x
  have hi : trial (Keys.trials d) (i x).val < Keys.trials d := by
    have hlt := lt_of_lt_of_eq (i x).isLt (double_trials K (z x))
    unfold trial
    split <;> omega
  exact (he ⟨⟨visit K (z x),p x,c x,ℓ x⟩,⟨_,hi⟩,T x⟩).trans
    (double_law K (z x) (i x) (j x) (p x) (c x) (ℓ x) (T x))

end Varying

#print axioms row_realize
#print axioms double_rows_realize
#print axioms double_law_realize

end FPTASBoth.HardInput.Store.CompAlg.MixRow.Cov
