import FPTASBoth.LP.Relax
import FPTASBoth.Amounts
import FPTASBoth.Bisection
import CritFPTAS.lopercN_hfPtM_time_le

/-! The same separation algorithm runs for every threshold and every point.
The initial matrix has the dimensions of the actual merged objective. -/
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS CritFPTAS.LOPerc CriticalCounting.Ising.Cost

namespace FPTASBoth.HardInput.Store.LP

abbrev SepInput := ((Obj × ℕ) × (ℚ × ℚ)) × Point
abbrev encSep := encProd (encProd (encProd encObj encUnary) (encProd encRat encRat)) encPoint

def HasSeparation (d : ℕ) : Prop :=
  ∃ s : SepInput → Option Point, ComputableInPolyTime s encSep encCut ∧
    ∀ {n : ℕ} (o : ObjRepT (Fin n) d) (t : ℕ) (ε θ : ℚ) (x : Pt o t),
      s (((obj o,t),ε,θ),point x) = (sepQ o t ε θ x).map point

variable {E A : Type} {e : A ↪ List Bool} {r : E → A} {d : ℕ}
  {n t : E → ℕ} {o : ∀ a, ObjRepT (Fin (n a)) d} {η θ : E → ℚ}

theorem initial {ε : E → ℚ} (ht : Realize e r encUnary t)
    (hw : Realize e r encUnary (fun a => nH (o a))) (he : Realize e r encRat ε) :
    Realize e r encPoint (fun a => point (hsPt (o a) (t a) (ε a))) := by
  obtain ⟨w,hw,hw'⟩ := hw
  obtain ⟨l,hl,hl'⟩ := ht
  obtain ⟨p,hp,hp'⟩ := he
  have hu := LA.scale_poly (rat_div' hp (ComputableInPolyTime.const 2)) (LA.ident_poly hw)
  refine ⟨_,ComputableInPolyTime.replicate hl hu,?_⟩
  intro a
  change List.replicate (l (r a)) (LA.scale (p (r a) / 2) (LA.ident (w (r a)))) = _
  rw [hl',hp',hw',LA.ident_eq,LA.scale_eq]
  have hx : (ε a / 2) • (1 : Matrix (Fin (nH (o a))) (Fin (nH (o a))) ℚ) =
      fun i j => if i.val = j.val then ε a / 2 else 0 := by
    ext i j
    by_cases h : i = j <;> simp [← Fin.ext_iff,h]
  rw [hx,← List.ofFn_const] <;> rfl

theorem relax_realize (sep : HasSeparation d)
    (ho : Realize e r encObj (fun a => obj (o a))) (ht : Realize e r encUnary t)
    (hw : Realize e r encUnary (fun a => nH (o a))) (hh : ∀ a, 0 < η a)
    (he : Realize e r encRat (fun a => (prmOf (o a) (t a) (η a)).ε))
    (hq : Realize e r encRat θ)
    (hr : Realize e r encRat (fun a => (prmOf (o a) (t a) (η a)).ρ))
    (hg : Realize e r encNat (fun a => (prmOf (o a) (t a) (η a)).Ng))
    (hk : Realize e r encUnary (fun a => (prmOf (o a) (t a) (η a)).K)) :
    Realize e r encCut (fun a =>
      let P := prmOf (o a) (t a) (η a)
      (relaxQ (o a) (t a) P.ε (θ a) P.ρ P.Ng P.K (hsPt (o a) (t a) P.ε)).map point) := by
  obtain ⟨s,hs,hs'⟩ := sep
  let P (a : E) := prmOf (o a) (t a) (η a)
  let z (a : E) := hsPt (o a) (t a) (P a).ε
  let H (a : E) (i : ℕ) := (progress (P a).ε (θ a) (P a).ρ (P a).Ng)^[i] (z a)
  obtain ⟨C,hC⟩ := progress_bound d
  obtain ⟨B,hB⟩ := (lengthCap_poly ht.unaryAmount hw.unaryAmount
    ((he.ratAmount.add (.const 3)).add
      (((hg.binaryAmount.add ((PolyBounded.const 1).add
        ((PolyBounded.const 3).mul hk.unaryAmount))).add (.const 2)).pow C))).exists_polynomial
  have hb (a : E) (i : ℕ) (hi : i ≤ (P a).K) :
      (encPoint (point (H a i))).length ≤ B.eval (e (r a)).length := by
    obtain ⟨hr₀,hr₁,hn,he₀,he₁⟩ := LOPerc.N.hfT_prm_facts (o a) (t a) (hh a)
    exact le_trans (point_length _ (fun j x y => (hC (o a) (P a).ε (θ a) (P a).ρ (P a).Ng
      (sizeQ (P a).ε + 3) (P a).K (z a) hr₀ hr₁ hn
      (LOPerc.N.hfT_hsPt_abs _ _ he₀ he₁) (LOPerc.N.hfT_hsPt_size _ _ _) i hi j x y).2)) (hB a)
  have h₀ := initial ht hw he
  obtain ⟨u,hu,hu'⟩ := (ho.pair ht).pair (he.pair hq)
  have ha := ComputableInPolyTime.fst e encPoint
  have hx := ComputableInPolyTime.snd e encPoint
  have hsep := hs.comp ((hu.comp ha).prod hx)
  have hf : Realize e r encPoint (fun a => point (H a (P a).K)) := by
    refine Realize.trace (state := fun a i => point (H a i)) hk h₀ ?_ B hb
    obtain ⟨v,hv,hv'⟩ := hr
    obtain ⟨w,hw,hw'⟩ := hg
    refine ⟨_,rawNext_poly (hv.comp ha) (hw.comp ha) hx hsep,?_⟩
    rintro ⟨⟨a,i⟩,hi⟩
    change rawNext (v (r a)) (w (r a)) (point (H a i)) (s (u (r a),point (H a i))) =
      point (H a (i+1))
    rw [hu',hv',hw',hs',rawNext_eq]
    exact congrArg point (Function.iterate_succ_apply' _ _ _).symm
  apply hf.bind
  refine ⟨_,rawFinal_poly hx hsep,?_⟩
  intro a
  change rawFinal (point (H a (P a).K)) (s (u (r a),point (H a (P a).K))) = _
  rw [hu',hs',rawFinal_eq]
  exact (congrArg (Option.map point)
    (relax_eq (P a).ε (θ a) (P a).ρ (P a).Ng (P a).K (z a))).symm

theorem threshold {δ : E → ℚ} {j : E → ℕ}
    (hj : Realize e r encNat j) (hδ : Realize e r encRat δ) :
    Realize e r encRat (fun a => (j a : ℚ) * δ a) := by
  obtain ⟨u,hu,hu'⟩ := hj
  obtain ⟨v,hv,hv'⟩ := hδ
  exact ⟨_,rat_mul' (rat_natCast.comp hu) hv,fun a => by
    change (u (r a) : ℚ) * v (r a) = _
    rw [hu',hv']⟩

theorem certified (sep : HasSeparation d)
    (ho : Realize e r encObj (fun a => obj (o a))) (ht : Realize e r encUnary t)
    (hw : Realize e r encUnary (fun a => nH (o a))) (hh : ∀ a, 0 < η a)
    (he : Realize e r encRat (fun a => (prmOf (o a) (t a) (η a)).ε))
    (hr : Realize e r encRat (fun a => (prmOf (o a) (t a) (η a)).ρ))
    (hg : Realize e r encNat (fun a => (prmOf (o a) (t a) (η a)).Ng))
    (hk : Realize e r encUnary (fun a => (prmOf (o a) (t a) (η a)).K))
    (hδ : Realize e r encRat (fun a => (prmOf (o a) (t a) (η a)).δb))
    (hn : Realize e r encUnary (fun a => (prmOf (o a) (t a) (η a)).nb))
    (hH : Realize e r encNat (fun a => (prmOf (o a) (t a) (η a)).Hb)) :
    Realize e r encPoint (fun a => point (hfPt (o a) (t a) (prmOf (o a) (t a) (η a)))) := by
  let P (a : E) := prmOf (o a) (t a) (η a)
  have hj : Realize e r encNat (fun a => bisIdx (o a) (t a) (P a)) := by
    apply Bisection.realize (q := fun a => bisTest (o a) (t a) (P a)) hn hH
    let D := {z : E × ℕ // z.2 ≤ (P z.1).Hb}
    let w (z : D) := z.val.1
    let j (z : D) := z.val.2
    have hindex : Realize (encProd e encNat) (fun z => (r (w z),j z)) encNat j :=
      ⟨_,ComputableInPolyTime.snd e encNat,fun _ => rfl⟩
    have h := relax_realize (n := fun z => n (w z)) (o := fun z => o (w z))
      (η := fun z => η (w z)) sep (ho.extend w j) (ht.extend w j) (hw.extend w j)
      (fun z => hh (w z)) (he.extend w j) (threshold hindex (hδ.extend w j))
      (hr.extend w j) (hg.extend w j) (hk.extend w j)
    obtain ⟨p,hp,hp'⟩ := h
    refine ⟨_,optionIsSome hp,fun z => ?_⟩
    change (p (r (w z),j z)).isSome = _
    rw [hp',Option.isSome_map]
    rfl
  obtain ⟨f,hf,hf'⟩ := relax_realize (η := η) (o := o) sep ho ht hw hh he
    (threshold hj hδ) hr hg hk
  obtain ⟨g,hg,hg'⟩ := initial ht hw he
  refine ⟨_,optionGetDWithInput hf hg,?_⟩
  intro a
  change (f (r a)).getD (g (r a)) = _
  rw [hf',hg']
  change ((relaxQ (o a) (t a) (P a).ε ((bisIdx (o a) (t a) (P a) : ℚ)*(P a).δb)
      (P a).ρ (P a).Ng (P a).K (hsPt (o a) (t a) (P a).ε)).map point).getD
      (point (hsPt (o a) (t a) (P a).ε)) = point (hfPt (o a) (t a) (P a))
  unfold hfPt
  cases relaxQ (o a) (t a) (P a).ε ((bisIdx (o a) (t a) (P a) : ℚ)*(P a).δb)
    (P a).ρ (P a).Ng (P a).K (hsPt (o a) (t a) (P a).ε) <;> rfl

#print axioms relax_realize
#print axioms certified
end FPTASBoth.HardInput.Store.LP
