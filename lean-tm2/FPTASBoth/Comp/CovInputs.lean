import FPTASBoth.Comp.Cuts
import FPTASBoth.HardProblem
import CritFPTAS.MSATabFinal

/-! Inputs to CIT in the covariance computation. The height h of the
public table and the depth s passed to CIT are distinct. No prefix of cuts
is an input to CIT. The trial data are doubled by order-preserving
concatenation, and the second law lookup subtracts exactly one table width. -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS (Letter PublicTable ObjRepT epsN)
open CritFPTAS.MSA (MSAConsts BoundsK)
open CritFPTAS.KEnum (SuppEnum)
open CritFPTAS.CompC (etaC suppAppend)

namespace FPTASBoth.HardInput.Store.CompAlg.MixRow.Cov

variable {d n : ℕ}

def trial (k i : ℕ) : ℕ := if i < k then i else i-k

theorem trial_poly {X : Type} {e : X ↪ List Bool} {k i : X → ℕ}
    (hk : ComputableInPolyTime k e encUnary) (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => trial (k x) (i x)) e encUnary :=
  ite_decide (unary_lt' hi hk) hi (unary_sub' hi hk)

/-- This lemma makes no uniformity assumption in the context time j. -/
theorem trial_eq (T : PublicTable (Fin n) d) (se : SuppEnum T)
    (i : Fin (T.append T).k) :
    ∃ a : Fin T.k, trial T.k i.val = a.val ∧
      (T.append T).law i = T.law a ∧ (suppAppend se se).L i = se.L a := by
  refine Fin.addCases (fun a => ?_) (fun a => ?_) i
  · refine ⟨a,?_,PublicTable.append_law_castAdd T T a,?_⟩
    · simp only [trial,Fin.val_castAdd,if_pos a.isLt]
    · exact Fin.append_left se.L se.L a
  · refine ⟨a,?_,PublicTable.append_law_natAdd T T a,?_⟩
    · simp only [trial,Fin.val_natAdd,if_neg (Nat.not_lt_of_ge (Nat.le_add_right _ _)),
        Nat.add_sub_cancel_left]
    · exact Fin.append_right se.L se.L a

theorem lists_eq (T : PublicTable (Fin n) d) (se : SuppEnum T)
    (j : ℕ) (p : Option (Fin n)) (c : Fin n) (ℓ : Letter d) :
    (List.ofFn fun i => (suppAppend se se).L i j p c ℓ) =
      (List.ofFn fun i => se.L i j p c ℓ) ++ (List.ofFn fun i => se.L i j p c ℓ) := by
  change (List.ofFn fun i : Fin (T.k + T.k) => Fin.append se.L se.L i j p c ℓ) = _
  rw [List.ofFn_add]
  simp only [Fin.append_left',Fin.append_left,Fin.append_right]

variable (K : MSAConsts d)

theorem row_trials (z : Row K) : (rowTable K z).k = Keys.trials d :=
  Keys.trial_count K (Fin (visit K z).x.n) (problem (visit K z)) (visit K z).x.n
    (epsN (visit K z).x.m) z.2.val

theorem double_trials (z : Row K) :
    ((rowTable K z).append (rowTable K z)).k = Keys.trials d + Keys.trials d := by
  rw [PublicTable.append_k,row_trials]

def tolerance (a : Visit d) := K.c.s d a.x.n (epsN a.x.m)

/-- The ordinary table data at a visit, independent of the height of the
row. The explicit j is the time of the departure queried by CIT. -/
theorem row_law (z : Row K) (i : Fin (rowTable K z).k) (j : ℕ)
    (p : Option (Fin (visit K z).x.n)) (c : Fin (visit K z).x.n) (ℓ : Letter d)
    (T : List (Fin (visit K z).x.n)) :
    (CritFPTAS.MSATab.tabLawM K.tp (problem (visit K z)) (visit K z).x.n
      (tolerance K (visit K z)) i.val p c ℓ T).val =
      (rowTable K z).law i j p c ℓ T :=
  CritFPTAS.MSATab.tabLawM_val K.tp _ (problem (visit K z)) (fun _ => 0)
    (visit K z).x.n (tolerance K (visit K z)) j i p c ℓ T

theorem double_law (z : Row K) (i : Fin ((rowTable K z).append (rowTable K z)).k)
    (j : ℕ) (p : Option (Fin (visit K z).x.n)) (c : Fin (visit K z).x.n) (ℓ : Letter d)
    (T : List (Fin (visit K z).x.n)) :
    (CritFPTAS.MSATab.tabLawM K.tp (problem (visit K z)) (visit K z).x.n
      (tolerance K (visit K z)) (trial (Keys.trials d) i.val) p c ℓ T).val =
      ((rowTable K z).append (rowTable K z)).law i j p c ℓ T := by
  obtain ⟨a,ha,hl,_⟩ := trial_eq (rowTable K z) (rowSupp K z) i
  have hid : trial (Keys.trials d) i.val = a.val :=
    (congrArg (fun k => trial k i.val) (row_trials K z).symm).trans ha
  rw [hid,hl]
  exact row_law K z a j p c ℓ T

theorem row_lists (z : Row K) (j : ℕ) (p : Option (Fin (visit K z).x.n))
    (c : Fin (visit K z).x.n) (ℓ : Letter d) :
    (CritFPTAS.MSATab.tabRowM K.tp (problem (visit K z)) (visit K z).x.n
      (tolerance K (visit K z)) p c ℓ).val =
      List.ofFn fun i => (rowSupp K z).L i j p c ℓ :=
  CritFPTAS.MSATab.tabRowM_val K.tp _ (problem (visit K z)) (fun _ => 0)
    (visit K z).x.n (tolerance K (visit K z)) j p c ℓ

theorem double_lists (z : Row K) (j : ℕ) (p : Option (Fin (visit K z).x.n))
    (c : Fin (visit K z).x.n) (ℓ : Letter d) :
    let l := (CritFPTAS.MSATab.tabRowM K.tp (problem (visit K z)) (visit K z).x.n
      (tolerance K (visit K z)) p c ℓ).val
    l ++ l = List.ofFn fun i => (suppAppend (rowSupp K z) (rowSupp K z)).L i j p c ℓ := by
  dsimp only
  exact (congrArg (fun l => l ++ l) (row_lists K z j p c ℓ)).trans
    (lists_eq (rowTable K z) (rowSupp K z) j p c ℓ).symm

abbrev CitInput := (Query × ℕ) × ℕ × ℚ × ℕ
abbrev encCitInput : CitInput ↪ List Bool :=
  encProd (encProd encQuery encUnary) (encProd encUnary (encProd encRat encUnary))

/-- Table at the given height, evaluated at an arbitrary CIT depth and
tolerance. In particular, s need not be the height of the table. -/
def objectAt (z : Row K) (s : ℕ) (η : ℚ) : ObjRepT (Fin (visit K z).x.n) d :=
  CritFPTAS.CITN.citN K.p (Fin (visit K z).x.n) (problem (visit K z))
    ((rowTable K z).append (rowTable K z)) (suppAppend (rowSupp K z) (rowSupp K z)) s η

variable (b : Bool)

def eta (z : Row K) := etaC K.p.kc (scale K z) (product K b z).r

def citAt (z : Row K) (s : ℕ) : CitInput :=
  ((address (visit K z),z.2.val),s,eta K b z,⌈(eta K b z)⁻¹⌉₊)

def citCall (p : Stage K) := citAt K b p.val.1 (p.val.2+1)
def citAnswer (p : Stage K) :=
  obj (objectAt K p.val.1 (p.val.2+1) (eta K b p.val.1))

theorem cit_depth (p : Stage K) :
    0 < (citCall K b p).2.1 ∧ (citCall K b p).2.1 < (citCall K b p).1.2 := by
  change 0 < p.val.2+1 ∧ p.val.2+1 < p.val.1.2.val
  have h : p.val.2 < p.val.1.2.val - 1 := p.property
  omega

theorem citAt_realize (hk : BoundsK CritFPTAS.MSATab.tabQ K) :
    Realize (encProd encInput encUnary) (fun x : Row K × ℕ => (input K b x.1,x.2))
      encCitInput (fun x => citAt K b x.1 x.2) := by
  obtain ⟨f,hf,he⟩ := cutParams_realize K hk b
  have hz := ComputableInPolyTime.fst encInput encUnary
  have hs := ComputableInPolyTime.snd encInput encUnary
  refine ⟨_,(hz.fst'.fst'.fst'.prod hz.fst'.snd').prod (hs.prod (hf.snd'.fst'.comp hz)),?_⟩
  rintro ⟨z,s⟩
  change ((address (visit K z),z.2.val),s,(f (input K b z)).2.1) = _
  rw [he] <;> rfl

theorem citCall_realize (hk : BoundsK CritFPTAS.MSATab.tabQ K) :
    Realize encCovariance (request K b) encCitInput (citCall K b) := by
  obtain ⟨f,hf,he⟩ := citAt_realize K b hk
  have hz := ComputableInPolyTime.fst encPrevious encUnary
  have hs := ComputableInPolyTime.snd encPrevious encUnary
  exact ⟨_,hf.comp (hz.fst'.prod hs),fun p => he (p.val.1,p.val.2+1)⟩

abbrev encTableData := encProd Problem.encRaw
  (encProd encRat (encProd encUnary (encProd encUnary encUnary)))

def tableData (a : Visit d) :=
  (Problem.pack (problem a),tolerance K a,Params.cutoff K a,
    K.tp.CH * Params.cutoff K a,K.tp.CQ * Params.cutoff K a)

/-- From the encoded query recover the precise directed problem and both
depths used by the table constructors. -/
theorem tableData_realize :
    Realize encQuery (address (d := d)) encTableData (tableData K) := by
  obtain ⟨g,hg,he⟩ := Params.tableDepths K
  refine ⟨_,(Problem.preprocessPoly d).prod (((Params.argsBinary K.c d).fst').prod hg),?_⟩
  intro a
  change (Problem.preprocess d (address a),tolerance K a,g (address a)) = _
  rw [Problem.preprocess_eq,he] <;> rfl

theorem citTable_realize :
    Realize encCitInput (citCall K b) encTableData
      (fun p => tableData K (visit K p.val.1)) := by
  obtain ⟨g,hg,he⟩ := tableData_realize K
  have h := ComputableInPolyTime.fst (encProd encQuery encUnary)
    (encProd encUnary (encProd encRat encUnary))
  exact ⟨_,hg.comp h.fst',fun p => he (visit K p.val.1)⟩

#print axioms trial_eq
#print axioms double_law
#print axioms double_lists
#print axioms citCall_realize
#print axioms citTable_realize

end FPTASBoth.HardInput.Store.CompAlg.MixRow.Cov
