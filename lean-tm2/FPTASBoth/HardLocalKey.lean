import FPTASBoth.HardLocalSeen

/-! Construction of the list key and the special multiplier from a packed
joint key. The only static traversals are the fixed paths and letters.
The selected report and every row read by the traversal are dynamic. -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS (DirectedProblem TrialReport Letter LocalTable SlotPath TKey)
open CritFPTAS.MSARun (keyOfL decKeyM decKeyM_val spathsL SpecSel specOf locC)
open CritFPTAS.KEnum (lettersQ lettersQM_val)
open CriticalCounting.Ising.Cost (mapL_val)
open CriticalCounting.Ising.Cost.TimeM (val_bind val_pure)
open CriticalCounting.Walks.Cost (flatMapL_val)

namespace FPTASBoth.HardInput.Local
open Keys (Key encKey packReport packKey packLetter)
open Problem (Raw encRaw Flag encFlag pack flag)

variable {d n r : ℕ}

def ends (paths : List (SlotPath d r)) (g : Raw) (p : Flag) (v : ℕ) (o : Report) :
    List Endpoint :=
  paths.map fun s => walk g o v p (List.ofFn s.2)

def pairTests (ss : List Endpoint) : List Bool :=
  ss.flatMap fun a => ss.map (same a)

def decode (paths : List (SlotPath d r)) (g : Raw) (p : Flag) (v : ℕ) (o : Report) : Lists :=
  let ss := ends paths g p v o
  (ss.map Prod.fst, pairTests ss, (lettersQ d).map (live g o v p))

/-- The report just after the known table. A short report list supplies the
empty report, including the case of a zero-length suffix. -/
def reportAt (k : ℕ) (a : Key) : Report := (a.2.2.2.2.drop k).getD 0 []

def localKey (d r : ℕ) (g : Raw) (k : ℕ) (a : Key) : Lists :=
  decode (spathsL d r) g (arrival a.2.1) a.2.2.1 (reportAt k a)

def multiplier (tab : LocalTable d r) (cmp : Bool) (s : Selector) (g : Raw)
    (k : ℕ) (a : Key) : ℚ :=
  spec tab cmp s (localKey d r g k a) a.2.2.2.1

section Spec
variable (P : DirectedProblem (Fin n) d) (p : Option (Fin n)) (v : Fin n)
  (o : TrialReport (Fin n) d)

/-- Correct for every fixed list of paths, with its order and repetitions. -/
theorem decode_eq (paths : List (SlotPath d r)) :
    decode paths (Problem.pack P) (flag p) v.val (packReport o) =
      (decKeyM P r p v o paths).val := by
  simp only [decode,ends,pairTests,walkM_eq,decKeyM,val_bind,val_pure,mapL_val,flatMapL_val,
    lettersQM_val,List.map_map,List.flatMap_map,Function.comp_def,forget_eq,sameM_eq d]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  apply List.map_congr_left
  intro ℓ _
  rw [liveM_eq, val_bind]
  cases (CritFPTAS.EngA.slotM P v p (ℓ.1 ℓ.2)).val <;> rfl

theorem decode_view_eq (r : ℕ) :
    keyOfL (d := d) r (decode (spathsL d r) (Problem.pack P) (flag p) v.val (packReport o)) =
      CritFPTAS.I4.decKey P r p v o := by
  rw [decode_eq,decKeyM_val]

theorem reportAt_eq (k : ℕ) (a : TKey (Fin n) d) :
    reportAt k (packKey a) = packReport ((a.2.2.2.2.drop k).headD []) := by
  simp only [reportAt,packKey,← List.map_drop]
  cases a.2.2.2.2.drop k <;> rfl

theorem localKey_eq (r k : ℕ) (a : TKey (Fin n) d) :
    localKey d r (Problem.pack P) k (packKey a) =
      (decKeyM P r a.2.1 a.2.2.1 ((a.2.2.2.2.drop k).headD [])).val := by
  rw [localKey,reportAt_eq]
  change decode (spathsL d r) (Problem.pack P) (arrival (a.2.1.map Fin.val)) a.2.2.1.val
    (packReport ((a.2.2.2.2.drop k).headD [])) = _
  rw [arrival_eq,decode_eq]

theorem multiplier_eq (tab : LocalTable d r) (cmp : Bool) (s : SpecSel d)
    (k : ℕ) (a : TKey (Fin n) d) :
    multiplier tab cmp (select s) (Problem.pack P) k (packKey a) =
      specOf tab cmp s (CritFPTAS.I4.decKey P r a.2.1 a.2.2.1
        ((a.2.2.2.2.drop k).headD [])) a.2.2.2.1 := by
  rw [multiplier,localKey_eq]
  change spec tab cmp (select s) _ (packLetter a.2.2.2.1) = _
  rw [spec_eq]
  simp only [locC,decKeyM_val]

end Spec

section Poly
variable {X : Type} {e : X ↪ List Bool} {g : X → Raw} {o : X → Report}
    {p : X → Flag} {v k : X → ℕ} {a : X → Key}

theorem endsPoly (paths : List (SlotPath d r)) (hg : ComputableInPolyTime g e encRaw)
    (hp : ComputableInPolyTime p e encFlag) (hv : ComputableInPolyTime v e encUnary)
    (ho : ComputableInPolyTime o e encReport) :
    ComputableInPolyTime (fun x => ends paths (g x) (p x) (v x) (o x)) e
      (encList encEndpoint) :=
  mapConst paths (f := fun x s => walk (g x) (o x) (v x) (p x) (List.ofFn s.2))
    (fun s _ => walkPoly (List.ofFn s.2) hg ho hv hp)

theorem pairTestsPoly {ss : X → List Endpoint}
    (hs : ComputableInPolyTime ss e (encList encEndpoint)) :
    ComputableInPolyTime (fun x => pairTests (ss x)) e (encList encBool) :=
  flatMapWithInput (f := fun x a => (ss x).map (same a)) hs
    (mapWith samePoly (ComputableInPolyTime.snd e encEndpoint)
      (hs.comp (ComputableInPolyTime.fst e encEndpoint)))

theorem decodePoly (paths : List (SlotPath d r)) (hg : ComputableInPolyTime g e encRaw)
    (hp : ComputableInPolyTime p e encFlag) (hv : ComputableInPolyTime v e encUnary)
    (ho : ComputableInPolyTime o e encReport) :
    ComputableInPolyTime (fun x => decode paths (g x) (p x) (v x) (o x)) e encLists := by
  have hs := endsPoly paths hg hp hv ho
  have hf := (ComputableInPolyTime.map (ComputableInPolyTime.fst encTag encUnary)).comp hs
  have hl := mapConst (lettersQ d) (f := fun x => live (g x) (o x) (v x) (p x))
    (fun ℓ _ => livePoly ℓ hg ho hv hp)
  exact hf.prod ((pairTestsPoly hs).prod hl)

theorem reportAtPoly (hk : ComputableInPolyTime k e encUnary)
    (ha : ComputableInPolyTime a e encKey) :
    ComputableInPolyTime (fun x => reportAt (k x) (a x)) e encReport :=
  listGetDWithInput (listDropWithInput ha.snd'.snd'.snd'.snd' hk) (const 0) []

theorem localKeyPoly (d r : ℕ) (hg : ComputableInPolyTime g e encRaw)
    (hk : ComputableInPolyTime k e encUnary) (ha : ComputableInPolyTime a e encKey) :
    ComputableInPolyTime (fun x => localKey d r (g x) (k x) (a x)) e encLists :=
  decodePoly (spathsL d r) hg (arrivalPoly ha.snd'.fst') ha.snd'.snd'.fst' (reportAtPoly hk ha)

theorem multiplierPoly (tab : LocalTable d r) {cmp : X → Bool} {s : X → Selector}
    (hc : ComputableInPolyTime cmp e encBool) (hs : ComputableInPolyTime s e encSelector)
    (hg : ComputableInPolyTime g e encRaw) (hk : ComputableInPolyTime k e encUnary)
    (ha : ComputableInPolyTime a e encKey) :
    ComputableInPolyTime (fun x => multiplier tab (cmp x) (s x) (g x) (k x) (a x))
      e encRat :=
  specPoly tab hc hs (localKeyPoly d r hg hk ha) ha.snd'.snd'.snd'.fst'

end Poly

#print axioms decode_eq
#print axioms decode_view_eq
#print axioms reportAt_eq
#print axioms localKey_eq
#print axioms multiplier_eq
#print axioms decodePoly
#print axioms localKeyPoly
#print axioms multiplierPoly
end FPTASBoth.HardInput.Local
