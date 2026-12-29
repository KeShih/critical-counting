import FPTASBoth.HardLocalKey
import FPTASBoth.HardMergeRead
import FPTASBoth.Run

/-! Known matrices in a joint objective. The special coefficient uses
the current letter and the report after the known prefix. The optional
matrix factor at that layer uses the substituted letter and only the
known prefix. Widths and layer numbers are unary input data. -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS (DirectedProblem Letter LocalTable TKey CPRepT)
open CritFPTAS.MSARun (SpecSel locC specOf schedM schedM_val)

namespace FPTASBoth.HardInput.Local
open Keys (Key encKey packKey packLetter)
open Problem (Raw encRaw pack)
open Store (Comp encComp comp Mat encM matrix)
open Store.ObjMerge (lookup lookup_eq lookup_poly)

variable {d n r : ℕ}

def restrictKey (k i : ℕ) (a : Key) : Key :=
  (a.1, a.2.1, a.2.2.1, i, a.2.2.2.2.take k)

theorem restrictKey_eq (k : ℕ) (ℓ : Letter d) (a : TKey (Fin n) d) :
    restrictKey k (packLetter ℓ) (packKey a) =
      packKey (a.1,a.2.1,a.2.2.1,ℓ,a.2.2.2.2.take k) := by
  simp only [restrictKey,packKey,List.map_take]

def schedule (tab : LocalTable d r) (cmp : Bool) (s : Selector) (g : Raw)
    (k : ℕ) (c : Comp) (s₀ i : ℕ) (useStep : Bool) (a : Key) : Mat :=
  if decide (a.1 < s₀) then lookup c (restrictKey k a.2.2.2.1 a)
  else if decide (a.1 = s₀) then
    LA.scale (multiplier tab cmp s g k a)
      (if useStep then lookup c (restrictKey k i a) else LA.ident c.1)
  else LA.ident c.1

private theorem scale_matrix {t : ℕ} (q : ℚ) (A : Matrix (Fin t) (Fin t) ℚ) :
    LA.scale q (matrix A) = matrix (q • A) :=
  LA.scale_eq q A

private theorem ident_matrix (t : ℕ) :
    LA.ident t = matrix (1 : Matrix (Fin t) (Fin t) ℚ) :=
  LA.ident_eq t

section Spec
variable (tab : LocalTable d r) (cmp : Bool) (s : SpecSel d)
  (P : DirectedProblem (Fin n) d) (k : ℕ) (c : CPRepT (Fin n) d) (s₀ : ℕ)
  (ℓs : Letter d) (useStep : Bool) (a : TKey (Fin n) d)

theorem schedule_eq :
    schedule tab cmp (select s) (Problem.pack P) k (comp c) s₀ (packLetter ℓs) useStep (packKey a) =
      matrix (CritFPTAS.I4.sched P r k c s₀ ℓs useStep (specOf tab cmp s)
        a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) := by
  have hj : (packKey a).1 = a.1 := rfl
  have hi : (packKey a).2.2.2.1 = packLetter a.2.2.2.1 := rfl
  have hw : (comp c).1 = c.r := rfl
  cases useStep <;>
    simp only [schedule,hj,hi,hw,decide_eq_true_eq,restrictKey_eq,lookup_eq,multiplier_eq,
      ident_matrix,Bool.false_eq_true,if_false,if_true,scale_matrix,CritFPTAS.I4.sched,
      cond_true,cond_false] <;>
    split_ifs <;> rfl

theorem scheduleM_eq (ce : ℕ) :
    schedule tab cmp (select s) (Problem.pack P) k (comp c) s₀ (packLetter ℓs) useStep (packKey a) =
      matrix (schedM ce P r k c s₀ ℓs useStep ((locC tab).spec cmp s)
        a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2).val := by
  rw [schedule_eq]
  exact congrArg matrix (schedM_val ce P r k c s₀ ℓs useStep (specOf tab cmp s)
    a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2).symm

end Spec

section Poly
variable {X : Type} {e : X ↪ List Bool} {g : X → Raw} {c : X → Comp}
    {s : X → Selector} {cmp useStep : X → Bool} {k i s₀ : X → ℕ} {a : X → Key}

theorem restrictKeyPoly (hk : ComputableInPolyTime k e encUnary)
    (hi : ComputableInPolyTime i e encUnary) (ha : ComputableInPolyTime a e encKey) :
    ComputableInPolyTime (fun x => restrictKey (k x) (i x) (a x)) e encKey :=
  ha.fst'.prod (ha.snd'.fst'.prod (ha.snd'.snd'.fst'.prod
    (hi.prod (listTakeWithInput ha.snd'.snd'.snd'.snd' hk))))

theorem schedulePoly (tab : LocalTable d r) (hb : ComputableInPolyTime cmp e encBool)
    (hs : ComputableInPolyTime s e encSelector) (hg : ComputableInPolyTime g e encRaw)
    (hk : ComputableInPolyTime k e encUnary) (hc : ComputableInPolyTime c e encComp)
    (ht : ComputableInPolyTime s₀ e encUnary) (hi : ComputableInPolyTime i e encUnary)
    (hu : ComputableInPolyTime useStep e encBool) (ha : ComputableInPolyTime a e encKey) :
    ComputableInPolyTime (fun x => schedule tab (cmp x) (s x) (g x) (k x) (c x)
        (s₀ x) (i x) (useStep x) (a x)) e encM := by
  have hI := LA.ident_poly hc.fst'
  have hB := ComputableInPolyTime.ite hu (lookup_poly hc (restrictKeyPoly hk hi ha)) hI
  have hσ := multiplierPoly tab hb hs hg hk ha
  exact ComputableInPolyTime.ite (unary_lt' ha.fst' ht)
    (lookup_poly hc (restrictKeyPoly hk ha.snd'.snd'.snd'.fst' ha))
    (ComputableInPolyTime.ite (ha.fst'.decide_eq' ht) (LA.scale_poly hσ hB) hI)

end Poly

/-- Realization of the actual charged callback. The graph, component, selector,
layer numbers, substitution and query can all vary within one environment. -/
theorem scheduleRun {E X : Type} {e : X ↪ List Bool} {ρ : E → X} {size : E → ℕ}
    (tab : LocalTable d r) (ce : E → ℕ) {cmp useStep : E → Bool} {s : E → SpecSel d}
    {P : ∀ x, DirectedProblem (Fin (size x)) d} {k s₀ : E → ℕ}
    {c : ∀ x, CPRepT (Fin (size x)) d} {ℓs : E → Letter d}
    {a : ∀ x, TKey (Fin (size x)) d}
    (hb : Realize e ρ encBool cmp) (hs : Realize e ρ encSelector (fun x => select (s x)))
    (hg : Realize e ρ encRaw (fun x => Problem.pack (P x))) (hk : Realize e ρ encUnary k)
    (hc : Realize e ρ encComp (fun x => comp (c x))) (ht : Realize e ρ encUnary s₀)
    (hi : Realize e ρ encUnary (fun x => packLetter (ℓs x)))
    (hu : Realize e ρ encBool useStep) (ha : Realize e ρ encKey (fun x => packKey (a x))) :
    Run (α := fun x => Matrix (Fin (c x).r) (Fin (c x).r) ℚ) e ρ encM
      (fun _ => matrix)
      (fun x => schedM (ce x) (P x) r (k x) (c x) (s₀ x) (ℓs x) (useStep x)
        ((locC tab).spec (cmp x) (s x)) (a x).1 (a x).2.1 (a x).2.2.1
        (a x).2.2.2.1 (a x).2.2.2.2) := by
  apply Run.of_value
  obtain ⟨_,hb,eb⟩ := hb
  obtain ⟨_,hs,es⟩ := hs
  obtain ⟨_,hg,eg⟩ := hg
  obtain ⟨_,hk,ek⟩ := hk
  obtain ⟨_,hc,ec⟩ := hc
  obtain ⟨_,ht,et⟩ := ht
  obtain ⟨_,hi,ei⟩ := hi
  obtain ⟨_,hu,eu⟩ := hu
  obtain ⟨_,ha,ea⟩ := ha
  refine ⟨_,schedulePoly tab hb hs hg hk hc ht hi hu ha,fun x => ?_⟩
  rw [eb x,es x,eg x,ek x,ec x,et x,ei x,eu x,ea x]
  exact scheduleM_eq tab (cmp x) (s x) (P x) (k x) (c x) (s₀ x) (ℓs x) (useStep x)
    (a x) (ce x)

#print axioms restrictKey_eq
#print axioms schedule_eq
#print axioms scheduleM_eq
#print axioms schedulePoly
#print axioms scheduleRun
end FPTASBoth.HardInput.Local
