import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P22K_A2_1_cx_Issuance
import CritFPTAS.CA1V2_P22K_A2_2_Reads
import CritFPTAS.CA1V2_P22K_A2_2b1
import CritFPTAS.CA1V2_P22K_A2_2b2

/-!
# Assembly for a change in the single-piece report encoder

Only the last conjunct of D11.matchesReport changes. The free table,
including all identifiers, is fixed. The specialization to the original
encoder is definitionally PieceA2. We reuse the list permutations,
negligibility relation and fold theorem from P22K_A2_I.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A2.CX.Spell.Replay
open Finset AH AH.N ReadoutAsm CA2 SC.Phi
open D10 (Trial Code)
open private A2.flatMap_filter_perm A2.filter_split A2.forall₂_flatMap
  from CritFPTAS.CA1V2_P22K_A2_I
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

variable (sp : Rule)
variable {d m : ℕ} (Q : Quadrature d m) (L : Plan d) (p : Par) (x : Instc d)
  (w : Word d x.t) (ρ : Fin x.t → Fin m) (u : Trace.Base L p x)

def accepts (g : D11.Context x) (s : Code d) (r : D11.Record L p x) : Prop :=
  let A := D11.seen x g s
  clock L p x w r = g.clock ∧ D6.vertex x w g.clock = g.site ∧
    A.image Prod.fst = need w r ∧ A ⊆ D11.known x w g.clock ∧
    encode w r (sp L p x) = some s

open Classical in
def realized (g : D11.Context x) (s : Code d) : List (Dictionary.Report L p x) :=
  ((D11.records L p x w).filter fun r => decide (accepts sp L p x w g s r)).map (Prod.mk w)

open Classical in
/-- Select single-piece reports on the issuing word. -/
def selected (g : D11.Context x) (b : Trial) (s : Code d) :
    List (Dictionary.Report L p x) :=
  if D11.hit L p x u.fixed g b s ∧ D11.canonical s ∧ D11.pieces s = [s] then
    realized sp L p x w g s else []

/-- `RecordSum.reports` with `selected`. -/
def reports (j : Fin x.t) (b : Trial) (G : P22.Label p x → D11.Context x) :
    List (RecordSum.Weight L p x) :=
  if trialKind b = .rcd then
    RecordSum.zeroChoice :: (univ : Finset (P22.Label p x)).toList.flatMap fun a =>
      (selected sp L p x w u (G a) b (List.ofFn a.2)).map
        (RecordSum.fromReport Q L p x w ρ u j)
  else [RecordSum.zeroChoice]

def rows (j : Fin x.t) (b : Trial) : List (List (RecordSum.Weight L p x)) :=
  match P22.frame p x w j b with
  | none => []
  | some (_,G) => [reports sp Q L p x w ρ u j b G]

def table (js : List (Fin x.t)) : List (List (RecordSum.Weight L p x)) :=
  js.flatMap fun j => (List.finRange (4+4)).flatMap (rows sp Q L p x w ρ u j)

/-- `RecordSum.reportSum` with every selected report read on the actual word. -/
def totalSum (T : D11.Signs L p x) : RPol :=
  ((D4.product (table sp Q L p x w ρ u (List.finRange x.t).reverse)).map fun rs =>
    RecordSum.observe (RecordSum.keep L p x T) (RecordSum.merge rs)).sum

def Factor (T : D11.Signs L p x) : Prop :=
  totalSum sp Q L p x w ρ u T - AH.setE1 (expected Q L p x w ρ u T) ∈
    rd5i_I (H p x - D11.signCost L p x T)

def Piece : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
    OK (plan hd Q ε h).K ε p x →
    ∀ w : Word d x.t, x.P.live w → ∀ (ρ : Fin x.t → Fin m) (u : Trace.Base (plan hd Q ε h) p x)
      (T : D11.Signs (plan hd Q ε h) p x),
      T ⊆ chosen (plan hd Q ε h) p x w univ →
      D11.signCost (plan hd Q ε h) p x T ≤ H p x →
      (T : Set (D7.SignAddr (plan hd Q ε h) p x)).Pairwise
        (fun i j => Disjoint (D11.pad x w i.val) (D11.pad x w j.val)) →
      Factor sp Q (plan hd Q ε h) p x w ρ u T

theorem piece_frozen : Piece D11.spelling ↔ PieceA2 := Iff.rfl

def IssuanceFor : Prop :=
  ∀ r ∈ D11.records L p x w, Retained L p x r →
    AH.setE1 (piece Q L p x w ρ r.parts u.fixed) ≠ 0 →
    ∃ s, encode w r (sp L p x) = some s ∧ s.length ≤ cutL p.CQ x.n x.s ∧ Valid w u r s

def Pick (n : ℕ) (hn : n ≤ x.t) (b : Trial) (a : P22.Label p x) (r : D11.Record L p x) :=
  Sel L p x w u n hn b a ∧
    accepts sp L p x w (Reports.snap x w n hn (List.ofFn a.2)) (List.ofFn a.2) r

variable {sp Q L p x w ρ u}

private theorem accept_snap (hd : 2 ≤ d) (hg : 1 ≤ L.block.g) (hw : x.P.live w)
    {r : D11.Record L p x} (hr : r ∈ D11.records L p x w)
    {n : ℕ} (hn : n ≤ x.t) (hi : clock L p x w r = n)
    {s : Code d} (ht : s ∈ D11.pieces s) (hc : encode w r (sp L p x) = some s) :
    accepts sp L p x w (Reports.snap x w n hn s) s r := by
  have hp := Contour.required_sub p x L w r.parts r.neg
  have ha : D10.asks x (D6.vertex x w n) s = need w r := by
    rw [← hi]
    exact asks hd hg hw hr hc
  refine ⟨hi,rfl,?_,Reports.seen_sub x w hw n hn s s ht,hc⟩
  rw [Reports.seen_eq x w hw n hn s s ht,ha]
  ext v
  constructor
  · intro h
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp hu).2
  · intro hv
    obtain ⟨i,hj,rfl⟩ := mem_image.mp (hp hv)
    have hh := Finset.le_sup (f := D11.atSite x w) hv
    rw [show (D11.required L p x w r.parts r.neg).sup (D11.atSite x w) = n from hi,
      show D11.atSite x w (D6.vertex x w i) = i from
        atSite_vertex x w hw ⟨i,mem_range.mp hj⟩] at hh
    exact mem_image.mpr ⟨Reports.raw x w i,mem_filter.mpr ⟨mem_image.mpr
      ⟨i,mem_range.mpr (Nat.lt_succ_of_le hh),rfl⟩,hv⟩,rfl⟩

private theorem missing (hd : 2 ≤ d) (hg : 1 ≤ L.block.g) (hw : x.P.live w)
    (hI : IssuanceFor sp Q L p x w ρ u) (T : D11.Signs L p x) (hc : D11.signCost L p x T ≤ H p x)
    (j : Fin x.t) (b : Trial) (hb : trialKind b = .rcd)
    (r : D11.Record L p x) (hr : r ∈ D11.records L p x w)
    (hcl : clock L p x w r = D10.time j b)
    (hns : ¬ ∃ a ∈ (univ : Finset (P22.Label p x)).toList,
      Pick sp L p x w u (D10.time j b) (Reports.time_le x j b) b a r) :
    Negligible T (RecordSum.fromReport Q L p x w ρ u j (w,r)) := by
  classical
  intro hneg
  have hsub : r.neg ⊆ T := fun a ha => hneg a (mem_toList.mpr ha)
  rw [free_value hw j r]
  by_cases hret : Retained L p x r
  · by_cases hv : AH.setE1 (piece Q L p x w ρ r.parts u.fixed) = 0
    · rw [hv,zero_mul]
      exact zero_mem _
    · exfalso
      obtain ⟨s,hcode,hl,hcan,hpc,hhit⟩ := hI r hr hret hv
      apply hns
      let a : P22.Label p x := ⟨⟨s.length,Nat.lt_succ_of_le hl⟩,s.get⟩
      have has : List.ofFn a.2 = s := List.ofFn_get s
      refine ⟨a,mem_toList.mpr (mem_univ _),?_⟩
      unfold Pick Sel
      rw [has]
      have hi := hcl.trans_le (Reports.time_le x j b)
      refine ⟨⟨?_,hcan,hpc⟩,accept_snap hd hg hw hr _ hcl (by simp [hpc]) hcode⟩
      rw [← snap_congr hcl hi (Reports.time_le x j b) s]
      exact hhit hi b hb
  · have hlt : H p x < D8.zGrade r.parts + D11.signCost L p x r.neg := lt_of_not_ge hret
    have hcost : D11.signCost L p x r.neg ≤ D11.signCost L p x T :=
      sum_le_sum_of_subset hsub
    apply Ideal.mul_mem_right
    apply rd5i_setE1_mem_I
    apply rd5i_mem_I.mpr
    intro μ hμ
    rw [parts_grade Q L p x w ρ u.fixed r.parts μ hμ]
    omega

private theorem row_extends (hd : 2 ≤ d) (hg : 1 ≤ L.block.g) (hw : x.P.live w)
    (hI : IssuanceFor sp Q L p x w ρ u) (T : D11.Signs L p x) (hc : D11.signCost L p x T ≤ H p x)
    (j : Fin x.t) (b : Trial) (hb : trialKind b = .rcd) :
    Extends T
      (reports sp Q L p x w ρ u j b fun a =>
        Reports.snap x w (D10.time j b) (Reports.time_le x j b) (List.ofFn a.2))
      (freeReports Q L p x w ρ u j b) := by
  classical
  let n := D10.time j b
  let hn := Reports.time_le x j b
  let R := D11.records L p x w
  let gr : D11.Record L p x → RecordSum.Weight L p x :=
    fun r => RecordSum.fromReport Q L p x w ρ u j (w,r)
  let ks := (univ : Finset (P22.Label p x)).toList
  let q := Pick sp L p x w u n hn b
  let P : D11.Record L p x → Prop := fun r => ∃ a ∈ ks, q a r
  let C : D11.Record L p x → Prop := fun r => clock L p x w r = n
  -- the selected part of the record row, by label
  have hrow : ∀ a : P22.Label p x,
      (selected sp L p x w u (Reports.snap x w n hn (List.ofFn a.2)) b (List.ofFn a.2)).map
        (RecordSum.fromReport Q L p x w ρ u j) =
      (R.filter fun r => decide (q a r)).map gr := by
    intro a
    unfold selected realized
    by_cases hs : D11.hit L p x u.fixed (Reports.snap x w n hn (List.ofFn a.2)) b
        (List.ofFn a.2) = true ∧ D11.canonical (List.ofFn a.2) ∧
          D11.pieces (List.ofFn a.2) = [List.ofFn a.2]
    · rw [if_pos hs,List.map_map]
      apply congrArg (List.map _)
      apply List.filter_congr
      intro r _
      exact decide_eq_decide.mpr ⟨fun h => ⟨hs,h⟩,fun h => h.2⟩
    · rw [if_neg hs,List.map_nil]
      symm
      rw [List.map_eq_nil_iff,List.filter_eq_nil_iff]
      intro r _ hr
      exact hs (of_decide_eq_true hr).1
  have hself : reports sp Q L p x w ρ u j b
      (fun a => Reports.snap x w n hn (List.ofFn a.2)) =
      RecordSum.zeroChoice :: (ks.flatMap fun a => R.filter fun r => decide (q a r)).map gr := by
    unfold reports
    rw [if_pos hb,List.map_flatMap]
    apply congrArg (List.cons _)
    apply congrArg (fun f => List.flatMap f ks)
    funext a
    exact hrow a
  have hfree : freeReports Q L p x w ρ u j b =
      RecordSum.zeroChoice :: (R.filter fun r => decide (C r)).map gr := by
    unfold freeReports
    rw [if_pos hb]
  -- uniqueness of the selecting label
  have hu : ∀ r ∈ R, ∀ a ∈ ks, ∀ a' ∈ ks, q a r → q a' r → a = a' := by
    intro r _ a _ a' _ h h'
    have e₁ := h.2.2.2.2.2
    have e₂ := h'.2.2.2.2.2
    exact label_inj (Option.some.inj (e₁.symm.trans e₂))
  have hperm := A2.flatMap_filter_perm ks (nodup_toList _) R q hu
  have eP : (R.filter fun a => decide (∃ k ∈ ks, q k a)) = R.filter fun r => decide (P r) :=
    List.filter_congr fun r _ => decide_eq_decide.mpr Iff.rfl
  rw [eP] at hperm
  have hPC : ∀ r ∈ R, P r → C r := by
    rintro r _ ⟨a,_,h⟩
    exact h.2.1
  have hsplit := A2.filter_split R C P hPC
  refine ⟨(R.filter fun r => decide (C r ∧ ¬ P r)).map gr,?_,?_⟩
  · rw [hself,hfree,List.cons_append,← List.map_append]
    refine List.Perm.cons _ ((hsplit.map gr).trans ?_)
    simp only [List.map_append]
    exact List.Perm.append_right _ (hperm.map gr).symm
  · intro e he
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
    obtain ⟨hrR,hrc⟩ := List.mem_filter.mp hr
    obtain ⟨hC,hP⟩ := of_decide_eq_true hrc
    exact missing hd hg hw hI T hc j b hb r hrR hC hP

theorem free_sub_self (hd : 2 ≤ d) (hg : 1 ≤ L.block.g) (hw : x.P.live w)
    (hI : IssuanceFor sp Q L p x w ρ u) (T : D11.Signs L p x) (hc : D11.signCost L p x T ≤ H p x) :
    freeSum Q L p x w ρ u T - totalSum sp Q L p x w ρ u T ∈
      rd5i_I (H p x - D11.signCost L p x T) := by
  have htab : List.Forall₂ (Extends T) (table sp Q L p x w ρ u (List.finRange x.t).reverse)
      (freeTable Q L p x w ρ u (List.finRange x.t).reverse) := by
    unfold table freeTable
    apply A2.forall₂_flatMap
    intro j _
    apply A2.forall₂_flatMap
    intro b _
    unfold rows freeRows
    cases hf : P22.frame p x w j b with
    | none => exact List.Forall₂.nil
    | some z =>
      obtain ⟨v,G⟩ := z
      refine List.Forall₂.cons ?_ List.Forall₂.nil
      have hG : G = fun a => Reports.snap x w _ (Reports.time_le x j b) (List.ofFn a.2) :=
        funext fun a => (Reports.frame_report p x w hw j b hf a).2
      subst hG
      by_cases hb : trialKind b = .rcd
      · exact row_extends hd hg hw hI T hc j b hb
      · refine ⟨[],?_,by simp⟩
        simp [reports,freeReports,hb]
  have hdiff := fold_extends T htab 0 []
  rw [RecordSum.fold_initial,RecordSum.fold_initial] at hdiff
  exact hdiff

/-- `PieceA2` at one instance from the two pieces. -/
theorem selfFactor_of (hd : 2 ≤ d) (hg : 1 ≤ L.block.g) (hw : x.P.live w)
    (hI : IssuanceFor sp Q L p x w ρ u) (T : D11.Signs L p x) (hc : D11.signCost L p x T ≤ H p x)
    (hF : FreeFactor Q L p x w ρ u T) : Factor sp Q L p x w ρ u T := by
  have hdiff := free_sub_self hd hg hw hI T hc
  unfold FreeFactor at hF
  unfold Factor
  have he : totalSum sp Q L p x w ρ u T - AH.setE1 (expected Q L p x w ρ u T) =
      (freeSum Q L p x w ρ u T - AH.setE1 (expected Q L p x w ρ u T)) -
        (freeSum Q L p x w ρ u T - totalSum sp Q L p x w ρ u T) := by ring
  rw [he]
  exact sub_mem hF hdiff

/-- Assembly with an arbitrary report spelling and the original free sum. -/
theorem assemble (hi : Complete sp) (hf : A2_2) : Piece sp := by
  intro d m hd Q ε h p x hx w hw ρ u T hs hc hdis
  exact selfFactor_of hd (S1.plan_g hd Q ε h) hw (hi hd Q ε h p x hx w hw ρ u) T hc
    (hf hd Q ε h p x hx w hw ρ u T hs hc hdis)

theorem free_proof : A2_2 :=
  A22.a2_2_of_split A22.a2_2b1_proof A22.a2_2b2_proof

theorem of_complete (hi : Complete sp) : Piece sp := assemble hi free_proof

end CritFPTAS.CA1V2J.P22.K.A2.CX.Spell.Replay
end
