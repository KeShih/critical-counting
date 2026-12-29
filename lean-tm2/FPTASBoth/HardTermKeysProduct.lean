import FPTASBoth.Comp.Keys
import FPTASBoth.HardLocalTable

/-! Combining complete outcome lists for a joint CIT call. In a table
append the second table varies fastest. The last ball trial contributes
one report to every outcome, even when that report is empty. -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS (DirectedProblem Letter PublicTable qEff)
open CritFPTAS.KEnum (lettersQ dartsQ SuppEnum listProd outcomesL reportsL)
open CritFPTAS.ContactAsm (seAppend seSubst seBall ballL)

namespace FPTASBoth.HardInput.Store.Terms.JointKeys
open Problem Keys CompAlg.MixRow.EKeys

variable {A B E : Type} {e : A ↪ List Bool} {ρ : E → A} {u : B ↪ List Bool}

/-- Every pair is emitted, with its two lists concatenated in trial order. -/
def combine (l r : List (List B)) : List (List B) :=
  l.flatMap fun x => r.map fun y => x ++ y

theorem product_append (l r : List (List B)) :
    listProd (l ++ r) = combine (listProd l) (listProd r) := by
  induction l with
  | nil => simp [combine,listProd]
  | cons a l ih =>
    rw [List.cons_append,listProd,ih,listProd]
    simp only [combine,List.flatMap_assoc,List.flatMap_map,List.map_flatMap,List.map_map,
      Function.comp_def,List.cons_append]

theorem product_one (l : List B) : listProd [l] = l.map (fun x => [x]) := by
  change (l.flatMap fun x => [[x]]) = _
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons,List.cons_append,List.nil_append,ih,List.map_cons]

theorem combine_realize {l r : E → List (List B)}
    (hl : Realize e ρ (encList (encList u)) l)
    (hr : Realize e ρ (encList (encList u)) r) :
    Realize e ρ (encList (encList u)) (fun z => combine (l z) (r z)) := by
  obtain ⟨f,hf,ef⟩ := hl
  obtain ⟨g,hg,eg⟩ := hr
  let v := encList u
  have hpair := listAppend' (ComputableInPolyTime.fst v v) (ComputableInPolyTime.snd v v)
  have hrow := mapWith (f := fun z : List B × List B => z.1 ++ z.2) hpair
    (ComputableInPolyTime.snd (encList v) v) (ComputableInPolyTime.fst (encList v) v)
  refine ⟨_,flatMapWith (f := fun z : List (List B) × List B =>
    z.1.map fun y => z.2 ++ y) hrow hg hf,fun z => ?_⟩
  change combine (f (ρ z)) (g (ρ z)) = _
  rw [ef,eg]

section Spec
variable {n d : ℕ} (P : DirectedProblem (Fin n) d) {T U : PublicTable (Fin n) d}

def packedOutcomes (s : SuppEnum T) (j : ℕ) (x : Context n) (ℓ : Letter d) :=
  (outcomesL (lettersQ d) (dartsQ P n) s j x.1 x.2 ℓ).map (List.map packReport)

def columns (l : List (List (List (Fin n)))) :=
  l.map fun row => row.flatMap fun t =>
    (reportsL (lettersQ d) (dartsQ P n) t).map packReport

theorem packed_eq (s : SuppEnum T) (j : ℕ) (x : Context n) (ℓ : Letter d) :
    packedOutcomes P s j x ℓ = listProd (columns P (enumeration s j x ℓ)) := by
  rw [packedOutcomes,outcomesL,← mapProduct]
  simp only [columns,enumeration,List.ofFn_eq_map,List.map_map,Function.comp_def,List.map_flatMap]

theorem packed_append (s : SuppEnum T) (v : SuppEnum U) (j : ℕ) (x : Context n) (ℓ : Letter d) :
    packedOutcomes P (seAppend s v) j x ℓ =
      combine (packedOutcomes P s j x ℓ) (packedOutcomes P v j x ℓ) := by
  simp only [packed_eq,enum_append,columns,List.map_append,product_append]

theorem packed_subst (s : SuppEnum T) (k : ℕ) (a : Letter d)
    (j : ℕ) (x : Context n) (ℓ : Letter d) :
    packedOutcomes P (seSubst s k a) j x ℓ =
      packedOutcomes P s j x (if j = k then a else ℓ) := rfl

theorem packed_ball (r j : ℕ) (x : Context n) (ℓ : Letter d) :
    packedOutcomes P (seBall P r) j x ℓ =
      ((reportsL (lettersQ d) (dartsQ P n) (ballL P r x.1 x.2)).map packReport).map
        (fun y => [y]) := by
  rw [packed_eq,enum_ball]
  simp only [columns,List.map_cons,List.map_nil,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,product_one]

end Spec

variable {d : ℕ}

/-- The selected letter can depend on the layer. The alphabet alone is
fixed, and the values at all its positions are computed from the input. -/
theorem readLetterValue (a : E → Letter d) (f : E → Letter d → B) (fallback : B)
    (ha : Realize e ρ encUnary (fun z => packLetter (a z)))
    (hf : ∀ ℓ, Realize e ρ u (fun z => f z ℓ)) :
    Realize e ρ u (fun z => f z (a z)) := by
  choose p hp ep using hf
  obtain ⟨q,hq,eq⟩ := ha
  have ht := mapConst (lettersQ d) (f := fun y ℓ => p ℓ y) (fun ℓ _ => hp ℓ)
  refine ⟨_,listGetDWithInput ht hq fallback,fun z => ?_⟩
  change Local.letterAt (fun ℓ => p ℓ (ρ z)) fallback (q (ρ z)) = _
  rw [eq,Local.letterAt_eq]
  exact ep _ z

theorem ball_realize {n : E → ℕ} {P : ∀ z, DirectedProblem (Fin (n z)) d}
    (r : ℕ) (j : E → ℕ) (x : ∀ z, Context (n z)) (ℓ : Letter d)
    (hr : Realize e ρ encRaw (fun z => Problem.pack (P z)))
    (hx : Realize e ρ encDart (fun z => dart (x z))) :
    Realize e ρ (encList encOutcome)
      (fun z => packedOutcomes (P z) (seBall (P z) r) (j z) (x z) ℓ) := by
  have hd := readDarts hr (readSize hr)
  have ht := readBall (P := P) (x := x) hr hx (Realize.const ρ e encUnary r)
  have hc := Realize.const ρ e encUnary ((qEff d + 1) ^ ((d + 2) ^ r))
  have hb := reports_realize (n := n) (P := P)
    (T := fun z => ballL (P z) r (x z).1 (x z).2) hd ht hc
    (fun z => Nat.pow_le_pow_right (Nat.succ_pos _) (CritFPTAS.ContactAsm.N.ballL_length_le
      CritFPTAS.ContactAsm.N.ballL_sub (P z) r (x z).1 (x z).2))
  have h1 : ComputableInPolyTime (fun y : List Reading => [y]) encReport encOutcome :=
    cons' ComputableInPolyTime.id' (const [])
  simp only [packed_ball]
  exact hb.post (ComputableInPolyTime.map h1)

#print axioms packed_append
#print axioms packed_subst
#print axioms packed_ball
#print axioms ball_realize
end FPTASBoth.HardInput.Store.Terms.JointKeys
