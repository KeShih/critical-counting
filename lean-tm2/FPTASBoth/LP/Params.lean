import FPTASBoth.HardMerge
import FPTASBoth.Arithmetic
import CritFPTAS.lopercFinal

/-! The exact LOPerc parameter record, before expanding the relaxation budget.
Computing the binary relaxation count needs no promise on the raw data. The
bisection depth is obtained directly in unary from the binary range. -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS (ObjRepT)
open CritFPTAS.LOPerc
open CritFPTAS.KLA (sqrtHi)

namespace FPTASBoth.HardInput.Store.LP

abbrev FourRat := (ℚ × ℚ) × (ℚ × ℚ)
abbrev PrmFields := ((FourRat × FourRat) × (FourRat × ℚ)) × ((ℕ × ℕ) × (ℕ × ℕ))

abbrev encFourRat : FourRat ↪ List Bool :=
  encProd (encProd encRat encRat) (encProd encRat encRat)

abbrev encPrmFields (count : ℕ ↪ List Bool) : PrmFields ↪ List Bool :=
  encProd (encProd (encProd encFourRat encFourRat) (encProd encFourRat encRat))
    (encProd (encProd encNat count) (encProd encNat encUnary))

def prmFields (p : LPrm) : PrmFields :=
  (((((p.η,p.c),(p.θ,p.σ)),((p.ε,p.B),(p.lam,p.ρ))),(((p.R,p.ζ),(p.δb,p.τ)),p.τa)),
    ((p.Ng,p.K),(p.Hb,p.nb)))

def fromFields (x : PrmFields) : LPrm where
  η := x.1.1.1.1.1
  c := x.1.1.1.1.2
  θ := x.1.1.1.2.1
  σ := x.1.1.1.2.2
  ε := x.1.1.2.1.1
  B := x.1.1.2.1.2
  lam := x.1.1.2.2.1
  ρ := x.1.1.2.2.2
  R := x.1.2.1.1.1
  ζ := x.1.2.1.1.2
  Ng := x.2.1.1
  K := x.2.1.2
  δb := x.1.2.1.2.1
  Hb := x.2.2.1
  nb := x.2.2.2
  τ := x.1.2.1.2.2
  τa := x.1.2.2

def encPrmWith (count : ℕ ↪ List Bool) : LPrm ↪ List Bool where
  toFun p := encPrmFields count (prmFields p)
  inj' := by
    intro p q h
    have he : prmFields p = prmFields q := (encPrmFields count).injective h
    exact (congrArg fromFields he : fromFields (prmFields p) = fromFields (prmFields q))

/-- The encoding downstream machines read. K and nb are unary. Ng and Hb
are binary. Every rational is in the standard signed binary encoding. -/
abbrev encPrm : LPrm ↪ List Bool := encPrmWith encUnary

theorem fields_poly (count : ℕ ↪ List Bool) :
    ComputableInPolyTime prmFields (encPrmWith count) (encPrmFields count) :=
  ComputableInPolyTime.of_eq fun _ => rfl

theorem fromFields_poly (count : ℕ ↪ List Bool) :
    ComputableInPolyTime fromFields (encPrmFields count) (encPrmWith count) :=
  ComputableInPolyTime.of_eq fun _ => rfl

def rawCO (o : Obj) : ℕ :=
  ⌈maxQ 1 (maxQ (sqrtHi (LA.dot o.2.2.1 o.2.2.1) 1)
    (sqrtHi (LA.dot o.2.2.2 o.2.2.2) 1))⌉₊

def rawPrm (o : Obj) (t : ℕ) (η₀ : ℚ) : LPrm :=
  mkPrm (rawCO o) o.2.1.length o.1 (o.2.1.length * o.1) t η₀

variable {d n : ℕ}

theorem rawCO_eq (o : ObjRepT (Fin n) d) : rawCO (obj o) = cO o := by
  change ⌈maxQ 1 (maxQ (sqrtHi (LA.dot (LA.vec o.f) (LA.vec o.f)) 1)
    (sqrtHi (LA.dot (LA.vec o.e) (LA.vec o.e)) 1))⌉₊ = _
  rw [LA.dot_eq, LA.dot_eq] <;> rfl

theorem rawPrm_eq (o : ObjRepT (Fin n) d) (t : ℕ) (η₀ : ℚ) :
    rawPrm (obj o) t η₀ = prmOf o t η₀ := by
  rw [rawPrm, rawCO_eq]
  simp only [obj, List.length_map, prmOf, CritFPTAS.LOPerc.nH]

theorem rawPrmM_eq (o : ObjRepT (Fin n) d) (t : ℕ) (η₀ : ℚ) :
    rawPrm (obj o) t η₀ = (CritFPTAS.LOPerc.prmOfM o t η₀).val :=
  (rawPrm_eq o t η₀).trans (CritFPTAS.LOPerc.prmOfM_val o t η₀).2.2.symm

section Arithmetic
variable {X : Type} {e : X ↪ List Bool}
  {cn m r N t : X → ℕ} {η₀ : X → ℚ} {o : X → Obj}

theorem maxQ_poly {a b : X → ℚ} (ha : ComputableInPolyTime a e encRat)
    (hb : ComputableInPolyTime b e encRat) :
    ComputableInPolyTime (fun x => maxQ (a x) (b x)) e encRat := by
  exact ComputableInPolyTime.ite_decide (condition := fun x => a x < b x)
    (rat_lt' ha hb) hb ha

theorem sqrtHi_poly {a u : X → ℚ} (ha : ComputableInPolyTime a e encRat)
    (hu : ComputableInPolyTime u e encRat) :
    ComputableInPolyTime (fun x => sqrtHi (a x) (u x)) e encRat :=
  rat_add' (FPTASBoth.Arithmetic.lower ha hu) hu

theorem rawCO_poly (ho : ComputableInPolyTime o e encObj) :
    ComputableInPolyTime (fun x => rawCO (o x)) e encNat := by
  have hf := ho.snd'.snd'.fst'
  have he := ho.snd'.snd'.snd'
  exact FPTASBoth.Arithmetic.ceilNat.comp (maxQ_poly (const 1) (maxQ_poly
    (sqrtHi_poly (LA.dot_poly hf hf) (const 1)) (sqrtHi_poly (LA.dot_poly he he) (const 1))))

set_option maxHeartbeats 1800000 in
theorem mkPrm_poly (hc : ComputableInPolyTime cn e encNat)
    (hm : ComputableInPolyTime m e encUnary) (hr : ComputableInPolyTime r e encUnary)
    (hN : ComputableInPolyTime N e encUnary) (ht : ComputableInPolyTime t e encUnary)
    (ha : ComputableInPolyTime η₀ e encRat) :
    ComputableInPolyTime (fun x => mkPrm (cn x) (m x) (r x) (N x) (t x) (η₀ x))
      e (encPrmWith encNat) := by
  have hη := rat_div' (const 1)
    (rat_natCast.comp (FPTASBoth.Arithmetic.ceilNat.comp (rat_inv' ha)))
  have hη2 := rat_mul' hη hη
  have hq := rat_natCast.comp hc
  have hq2 := rat_mul' hq hq
  have htq := rat_natCast.comp (unary_to_binary.comp ht)
  have ht1 := rat_add' htq (const 1)
  have hr1 := rat_add' (rat_natCast.comp (unary_to_binary.comp hr)) (const 1)
  have hm1 := rat_add' (rat_natCast.comp (unary_to_binary.comp hm)) (const 1)
  have hNq := rat_natCast.comp (unary_to_binary.comp hN)
  have hθ := rat_add' (const 1) (rat_div' (const 1) ht1)
  have hσ := rat_div' hη (rat_mul' (rat_mul' (rat_mul' (const 24) hq) ht1) hr1)
  have hε := rat_mul' hσ hσ
  have hB := rat_mul' (const 18) (rat_mul' hq2 hq2)
  have hlam := rat_div' hη2 (rat_mul' (const 64) hB)
  have hlamε := rat_mul' hlam hε
  have hρ := rat_div' hlamε (rat_mul' (const 2) (rat_add' (const 1) (rat_mul' hθ hθ)))
  have hρ2 := rat_mul' hρ hρ
  have hR := rat_mul' (rat_mul' (rat_mul' (rat_mul' (const 20) ht1) hm1) hr1) hq2
  have hζ := rat_div' hρ2 (rat_mul' (const 16) hR)
  have hNg := FPTASBoth.Arithmetic.ceilNat.comp
    (rat_div' (rat_add' (rat_mul' (rat_mul' htq hNq) hNq) (const 1)) hζ)
  have hK := FPTASBoth.Arithmetic.ceilNat.comp
    (rat_div' (rat_mul' (const 4) (rat_mul' hR hR)) hρ2)
  have hδ := rat_div' hη2 (const 64)
  have hHb := binary_add' (FPTASBoth.Arithmetic.ceilNat.comp (rat_div' hB hδ)) (const 1)
  have hnb := binary_clog_two.comp hHb
  have hΓ := rat_mul' (const 9) (rat_add' hq2 (const 1))
  have hτ := rat_div' (rat_mul' (rat_div' hlamε (const 2)) hη2)
    (rat_mul' (rat_mul' (const 512) hB) (rat_add' hΓ (const 1)))
  have hτa := rat_div' hη (const 16)
  have h1 := (hη.prod hq).prod (hθ.prod hσ)
  have h2 := (hε.prod hB).prod (hlam.prod hρ)
  have h3 := (hR.prod hζ).prod (hδ.prod hτ)
  have hout := ((h1.prod h2).prod (h3.prod hτa)).prod ((hNg.prod hK).prod (hHb.prod hnb))
  exact hout.of_enc_eq (fun _ => rfl)

theorem rawPrm_poly (ho : ComputableInPolyTime o e encObj)
    (ht : ComputableInPolyTime t e encUnary) (ha : ComputableInPolyTime η₀ e encRat) :
    ComputableInPolyTime (fun x => rawPrm (o x) (t x) (η₀ x)) e (encPrmWith encNat) := by
  have hm := length_list' ho.snd'.fst'
  exact mkPrm_poly (rawCO_poly ho) hm ho.fst' (unary_mul' hm ho.fst') ht ha

end Arithmetic

/-- Adapt only the relaxation count for the unary representation. -/
def capped (p : LPrm) (b : ℕ) : LPrm := {p with K := min b p.K}

theorem capped_poly {X : Type} {e : X ↪ List Bool} {p : X → LPrm} {b : X → ℕ}
    (hp : ComputableInPolyTime p e (encPrmWith encNat))
    (hb : ComputableInPolyTime b e encUnary) :
    ComputableInPolyTime (fun x => capped (p x) (b x)) e encPrm := by
  have h := (fields_poly encNat).comp hp
  have hk := binary_min_unary' hb h.snd'.fst'.snd'
  have hn := (h.snd'.fst'.fst'.prod hk).prod h.snd'.snd'
  exact (h.fst'.prod hn).of_enc_eq (fun _ => rfl)

/-! Projection machines for the encoded record. -/

theorem prm_η_poly : ComputableInPolyTime LPrm.η encPrm encRat :=
  (fields_poly encUnary).fst'.fst'.fst'.fst'.fst'

theorem prm_c_poly : ComputableInPolyTime LPrm.c encPrm encRat :=
  (fields_poly encUnary).fst'.fst'.fst'.fst'.snd'

theorem prm_θ_poly : ComputableInPolyTime LPrm.θ encPrm encRat :=
  (fields_poly encUnary).fst'.fst'.fst'.snd'.fst'

theorem prm_σ_poly : ComputableInPolyTime LPrm.σ encPrm encRat :=
  (fields_poly encUnary).fst'.fst'.fst'.snd'.snd'

theorem prm_ε_poly : ComputableInPolyTime LPrm.ε encPrm encRat :=
  (fields_poly encUnary).fst'.fst'.snd'.fst'.fst'

theorem prm_B_poly : ComputableInPolyTime LPrm.B encPrm encRat :=
  (fields_poly encUnary).fst'.fst'.snd'.fst'.snd'

theorem prm_lam_poly : ComputableInPolyTime LPrm.lam encPrm encRat :=
  (fields_poly encUnary).fst'.fst'.snd'.snd'.fst'

theorem prm_ρ_poly : ComputableInPolyTime LPrm.ρ encPrm encRat :=
  (fields_poly encUnary).fst'.fst'.snd'.snd'.snd'

theorem prm_R_poly : ComputableInPolyTime LPrm.R encPrm encRat :=
  (fields_poly encUnary).fst'.snd'.fst'.fst'.fst'

theorem prm_ζ_poly : ComputableInPolyTime LPrm.ζ encPrm encRat :=
  (fields_poly encUnary).fst'.snd'.fst'.fst'.snd'

theorem prm_Ng_poly : ComputableInPolyTime LPrm.Ng encPrm encNat :=
  (fields_poly encUnary).snd'.fst'.fst'

theorem prm_K_poly : ComputableInPolyTime LPrm.K encPrm encUnary :=
  (fields_poly encUnary).snd'.fst'.snd'

theorem prm_δb_poly : ComputableInPolyTime LPrm.δb encPrm encRat :=
  (fields_poly encUnary).fst'.snd'.fst'.snd'.fst'

theorem prm_Hb_poly : ComputableInPolyTime LPrm.Hb encPrm encNat :=
  (fields_poly encUnary).snd'.snd'.fst'

theorem prm_nb_poly : ComputableInPolyTime LPrm.nb encPrm encUnary :=
  (fields_poly encUnary).snd'.snd'.snd'

theorem prm_τ_poly : ComputableInPolyTime LPrm.τ encPrm encRat :=
  (fields_poly encUnary).fst'.snd'.fst'.snd'.snd'

theorem prm_τa_poly : ComputableInPolyTime LPrm.τa encPrm encRat :=
  (fields_poly encUnary).fst'.snd'.snd'

#print axioms fields_poly
#print axioms fromFields_poly
#print axioms rawCO_eq
#print axioms rawPrm_eq
#print axioms rawPrmM_eq
#print axioms maxQ_poly
#print axioms sqrtHi_poly
#print axioms rawCO_poly
#print axioms mkPrm_poly
#print axioms rawPrm_poly
#print axioms capped_poly
#print axioms prm_η_poly
#print axioms prm_c_poly
#print axioms prm_θ_poly
#print axioms prm_σ_poly
#print axioms prm_ε_poly
#print axioms prm_B_poly
#print axioms prm_lam_poly
#print axioms prm_ρ_poly
#print axioms prm_R_poly
#print axioms prm_ζ_poly
#print axioms prm_Ng_poly
#print axioms prm_K_poly
#print axioms prm_δb_poly
#print axioms prm_Hb_poly
#print axioms prm_nb_poly
#print axioms prm_τ_poly
#print axioms prm_τa_poly

end FPTASBoth.HardInput.Store.LP
