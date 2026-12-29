import FPTASBoth.LP.Params

/-! Expand the relaxation count to unary on the rows of a real hard-core run.
The numerical cap is computed solely from query fields and row height. It
applies before the unary conversion on all inputs, and is inactive on every
reachable row, for either side of the contact oracle. -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS (ObjRepT epsN)
open CritFPTAS.MSA (MSAConsts BoundsK)
open CritFPTAS.LOPerc (LPrm prmOf cO)
open CritFPTAS.LOT.ObjMerge (merge)

namespace FPTASBoth.HardInput.Store.LP

variable {d : ℕ}

def prmLimit (C E S t A : ℕ) : ℕ :=
  ((S + 2) ^ C + t + (S + 3) + A + 2) ^ E

/-- The endpoint scale is unchanged by merging. Only the size of the
merged objective calls for a separate polynomial bound. -/
theorem prmLimit_exists (d : ℕ) :
    ∃ C E : ℕ, ∀ (n : ℕ) (o : ObjRepT (Fin n) d) (S t : ℕ) (u : ℚ),
      0 < u → o.size ≤ S → o.EndpointLE (S : ℝ) →
      (prmOf (merge o) t u).K ≤ prmLimit C E S t ⌈u⁻¹⌉₊ := by
  obtain ⟨C,hC⟩ := CritFPTAS.LOPerc.size_merge_le (d := d)
  obtain ⟨E,hE⟩ := CritFPTAS.LOPerc.prm_K_le (d := d)
  refine ⟨C,E,?_⟩
  intro n o S t u hu hs he
  have hz : (merge o).size ≤ (S + 2)^C :=
    (hC (Fin n) o).trans (Nat.pow_le_pow_left (Nat.add_le_add_right hs 2) C)
  have hc : cO (merge o) ≤ S + 3 := by
    change cO o ≤ S + 3
    exact_mod_cast CritFPTAS.LOPerc.cO_le_of_endpointLE o (Nat.cast_nonneg S) he
  have ht := Nat.add_le_add (Nat.add_le_add_right hz t) hc
  exact (hE (Fin n) (merge o) t u hu).trans
    (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add_right ht ⌈u⁻¹⌉₊) 2) E)

theorem prmLimit_poly {X : Type} {e : X ↪ List Bool} {S t A : X → ℕ}
    (C E : ℕ) (hS : ComputableInPolyTime S e encUnary)
    (ht : ComputableInPolyTime t e encUnary) (hA : ComputableInPolyTime A e encUnary) :
    ComputableInPolyTime (fun x => prmLimit C E (S x) (t x) (A x)) e encUnary := by
  have hz := (unary_pow C).comp (unary_add' hS (const 2))
  have hc := unary_add' hS (const 3)
  have hu := unary_add' (unary_add' hz ht) hc
  exact (unary_pow E).comp (unary_add' (unary_add' hu hA) (const 2))

def rowEta (K : MSAConsts d) (z : Row K) : ℚ :=
  K.c.etaLT d (visit K z).x.n (epsN (visit K z).x.m)

def rowPrm (K : MSAConsts d) (b : Bool) (z : Row K) : LPrm :=
  prmOf (merge (contact K b z)) z.2.val (rowEta K z)

def rowBudget (K : MSAConsts d) (D : ℕ) (z : Row K) : ℕ :=
  ((visit K z).x.n + (visit K z).x.m + 2) ^ D

theorem contact_bounds (K : MSAConsts d) (hk : BoundsK CritFPTAS.MSATab.tabQ K) :
    ∃ D : ℕ, ∀ (b : Bool) (z : Row K),
      (contact K b z).size ≤ rowBudget K D z ∧
      (contact K b z).EndpointLE (rowBudget K D z : ℝ) := by
  obtain ⟨D,hD⟩ := CritFPTAS.MSARun.runE_bounds K hk
  refine ⟨D,?_⟩
  intro b z
  let a := visit K z
  have h := (hD (Fin a.x.n) (problem a) a.x.m a.precision).2 (iteration K z)
  rw [Fintype.card_fin] at h
  obtain ⟨-, -,hs, -,hl,hr⟩ := h.2 z.2
  cases b
  · exact ⟨(Nat.le_add_left _ _).trans hs,hr⟩
  · exact ⟨(Nat.le_add_right _ _).trans hs,hl⟩

theorem rowLimit_realize (K : MSAConsts d) (hk : BoundsK CritFPTAS.MSATab.tabQ K)
    (D C E : ℕ) :
    Realize encRow (rowInput K) encUnary
      (fun z => prmLimit C E (rowBudget K D z) z.2.val ⌈(rowEta K z)⁻¹⌉₊) := by
  obtain ⟨m,hm,he⟩ := Params.magnitudes K hk
  have hq := (ComputableInPolyTime.fst encTurn encUnary).fst'
  have ht := ComputableInPolyTime.snd encTurn encUnary
  have hS := (Params.budgetPoly D).comp hq
  have hA := hm.snd'.fst'.comp hq
  refine ⟨_,prmLimit_poly C E hS ht hA,?_⟩
  intro z
  change prmLimit C E (rowBudget K D z) z.2.val (m (address (visit K z))).2.1 = _
  rw [he (visit K z)] <;> rfl

theorem prm_binary_realize (K : MSAConsts d) (b : Bool) :
    Realize (encProd encRow encObj) (fun z => (rowInput K z,obj (contact K b z)))
      (encPrmWith encNat) (rowPrm K b) := by
  obtain ⟨f,hf,he⟩ := ObjMerge.row_realize K b
  have hr := ComputableInPolyTime.fst encRow encObj
  have hu := (Params.argsBinary K.c d).snd'.snd'.snd'.fst'.comp hr.fst'.fst'
  refine ⟨_,rawPrm_poly hf hr.snd' hu,?_⟩
  intro z
  change rawPrm (f (rowInput K z,obj (contact K b z))) z.2.val (rowEta K z) = _
  rw [he z,rawPrm_eq] <;> rfl

private theorem capped_eq {p : LPrm} {a : ℕ} (h : p.K ≤ a) : capped p a = p := by
  simp only [capped,min_eq_right h] <;> rfl

/-- One total machine returns the true parameter record of the original
linear oracle. The input objective here is the contact before merging. -/
theorem prm_realize (K : MSAConsts d) (hk : BoundsK CritFPTAS.MSATab.tabQ K) (b : Bool) :
    Realize (encProd encRow encObj) (fun z => (rowInput K z,obj (contact K b z)))
      encPrm (rowPrm K b) := by
  obtain ⟨C,E,hCE⟩ := prmLimit_exists d
  obtain ⟨D,hD⟩ := contact_bounds K hk
  obtain ⟨u,hu,hue⟩ := rowLimit_realize K hk D C E
  obtain ⟨p,hp,hpe⟩ := prm_binary_realize K b
  refine ⟨_,capped_poly hp (hu.comp (ComputableInPolyTime.fst encRow encObj)),?_⟩
  intro z
  change capped (p (rowInput K z,obj (contact K b z))) (u (rowInput K z)) = _
  rw [hpe z,hue z]
  have hη : 0 < rowEta K z :=
    K.c.etaLT_pos K.hd hk.2.1 (n := (visit K z).x.n) (visit K z).precision
  exact capped_eq (hCE _ (contact K b z) _ z.2.val (rowEta K z) hη
    (hD b z).1 (hD b z).2)

/-- The exact parameters together with the merged objective used by outRep. -/
theorem merge_prm_realize (K : MSAConsts d) (hk : BoundsK CritFPTAS.MSATab.tabQ K) (b : Bool) :
    Realize (encProd encRow encObj) (fun z => (rowInput K z,obj (contact K b z)))
      (encProd encObj encPrm) (fun z => (obj (merge (contact K b z)),rowPrm K b z)) :=
  (ObjMerge.row_realize K b).pair (prm_realize K hk b)

#print axioms prmLimit_exists
#print axioms prmLimit_poly
#print axioms contact_bounds
#print axioms rowLimit_realize
#print axioms prm_binary_realize
#print axioms prm_realize
#print axioms merge_prm_realize

end FPTASBoth.HardInput.Store.LP
