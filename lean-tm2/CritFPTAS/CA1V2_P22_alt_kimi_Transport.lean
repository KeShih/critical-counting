import CritFPTAS.CA1V2_P22

/-!
# CA-1 v2, P22 alternate transport helpers

Matching frames determine the canonical contour and the flattened local
payload.  The payload is kept explicit; no decoding property is assumed.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.altKimi
open Finset AH ReadoutAsm CA2 SC.Phi P22
open D10 (Code)

variable {d : ℕ} (L : Plan d) (p : Par) (x : Instc d)

/-- Equal frames with the same physical sets, names and tail have the same
canonical walk and flattened extra-data payload. -/
theorem frame_data {U V U' V' : Finset x.V} {l l' : D11.Names x}
    {t t' : D5.Bits} {f f' : x.V → D5.Bits} {u : x.V} {s : Code d}
    (h : D11.frame p x u U V l t f = some s)
    (h' : D11.frame p x u U' V' l' t' f' = some s)
    (hU : U = U') (hV : V = V') (hl : l.Perm l') (ht : t = t') :
    ∃ a, D11.planWalk p x u (U ∪ V ∪ (l.map Prod.fst).toFinset) = some a ∧
      let vs := (AH.decode x.P u a).dedup
      vs.flatMap f = vs.flatMap f' := by
  classical
  obtain ⟨a,ha,hh,hs⟩ := P22.Contour.frame_header p x u h
  obtain ⟨a',ha',hh',hs'⟩ := P22.Contour.frame_header p x u h'
  have hnames : (l.map Prod.fst).toFinset = (l'.map Prod.fst).toFinset := by
    ext a
    simpa only [List.mem_toFinset] using (hl.map Prod.fst).mem_iff
  have hsets : U ∪ V ∪ (l.map Prod.fst).toFinset =
      U' ∪ V' ∪ (l'.map Prod.fst).toFinset := by rw [hU,hV,hnames]
  have haa : a = a' := by
    have e : D11.planWalk p x u (U' ∪ V' ∪ (l'.map Prod.fst).toFinset) = some a := by
      rwa [← hsets]
    exact Option.some.inj (e.symm.trans ha')
  subst a'
  refine ⟨a,ha,?_⟩
  dsimp only
  have he := hh.symm.trans hh'
  have hp := Prod.mk.inj (Option.some.inj he)
  exact List.append_cancel_left (ht ▸ hp.2)

/-- Matching records therefore have a common contour carrying equal
`D11.details` data. -/
theorem matching_details {w v : Word d x.t} {g : D11.Context x} {s : Code d}
    {r : D11.Record L p x} {q : D11.Record L p x}
    (hw : x.P.live w) (hv : x.P.live v)
    (hr : r ∈ D11.matching L p x w g s)
    (hq : q ∈ D11.matching L p x v g s) :
    ∃ a, D11.planWalk p x g.site
        (D11.required L p x w r.parts r.neg ∪ D11.marks L p x w r ∪
          ((P22.Dictionary.namesOf L p x w r).map Prod.fst).toFinset) = some a ∧
      let vs := (AH.decode x.P g.site a).dedup
      vs.flatMap (D11.details x w r.parts) = vs.flatMap (D11.details x v q.parts) := by
  classical
  have e := P22.Dictionary.same_of_matching L p x w v hw hv g s r q hr hq
  have ht : P22.Dictionary.tailOf L p x w r = P22.Dictionary.tailOf L p x v q := by
    simp only [P22.Dictionary.tailOf,e.grade,e.neg,e.demands]
  exact frame_data p x
    (P22.Dictionary.frame_of_match L p x w g s r hr)
    (P22.Dictionary.frame_of_match L p x v g s q hq)
    e.required e.marks (by
      obtain ⟨_,_,hl,_⟩ := P22.Dictionary.frame_eq p x
        (P22.Dictionary.frame_of_match L p x w g s r hr)
        (P22.Dictionary.frame_of_match L p x v g s q hq)
      exact hl) ht

#print axioms frame_data
#print axioms matching_details
end CritFPTAS.CA1V2J.altKimi
end
