import CritFPTAS.CA1V2_P22K_A1_3t_cx
import CritFPTAS.CA1V2_P22K_A1_1_cx
import CritFPTAS.CA1V2_P22K_FacReplay
import CritFPTAS.CA1V2_P22K_FacRows_cx

/-! A local repair of the forward implication. A1_3t is only needed on rows whose
negative signs have name preimages on the actual word. The test at the end of
the fold already checks a particular set of such signs. This section adapts
the assemblies of P22K_A1_2, P22K_A1_I, P22K_T and P22K_I. All statements about
the original readout and the two other pieces are unchanged.

For grade zero, `zero_iff` proves the range test is necessary and sufficient.
For higher grades, `Positive` asks only for forward injection. The reverse
injection uses the same lemma with the two snapshots exchanged. The remaining
inputs to `registers_of_positive` are `Positive`, `PieceA2` and `PieceB`.
See packets.md:106–123 for the final selection of correction sets. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A1.P2.CX.Restricted
open Finset AH AH.N ReadoutAsm CA2 SC.Phi
open D10 (Trial Code)
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {d m : ℕ} (Q : Quadrature d m) (L : Plan d) (p : Par) (x : Instc d)
  (w : Word d x.t) (ρ : Fin x.t → Fin m) (u : Trace.Base L p x)

/-- Only this extra conjunct is needed in the hypothesis of the frozen injection. -/
def InRange : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
    OK (plan hd Q ε h).K ε p x →
    ∀ w : Word d x.t, x.P.live w → ∀ u : Trace.Base (plan hd Q ε h) p x,
    ∀ (n : ℕ) (hn : n ≤ x.t) (s : Code d) (b : Trial), trialKind b = .rcd →
      s.length ≤ cutL p.CQ x.n x.s →
      D11.hit (plan hd Q ε h) p x u.fixed (Reports.snap x w n hn s) b s = true →
      D11.canonical s → D11.pieces s = [s] →
      ∀ v : Word d x.t, x.P.live v →
      (∃ q ∈ D11.matching (plan hd Q ε h) p x v (Reports.snap x w n hn s) s,
        Dictionary.verdict (plan hd Q ε h) p x w v q ≠ 0 ∧
        q.neg ⊆ chosen (plan hd Q ε h) p x w univ) →
      InjectT Q (plan hd Q ε h) p x v w (Reports.snap x w n hn s) s ∧
        InjectT Q (plan hd Q ε h) p x w v (Reports.snap x w n hn s) s

section Range
variable {Q L p x w} {v : Word d x.t} {g : D11.Context x} {s : Code d}
  {q r : D11.Record L p x}

/-- A correction in a matching row has a numerical name in every
other word with a nonempty fibre at that report. -/
theorem range_of_matching (hw : x.P.live w) (hv : x.P.live v)
    (hr : r ∈ D11.matching L p x w g s) (hq : q ∈ D11.matching L p x v g s) :
    q.neg ⊆ chosen L p x w univ := by
  rw [← (Dictionary.same_of_matching L p x w v hw hv g s r q hr hq).neg]
  have hs := (Contour.record_data p x L w r (List.mem_filter.mp hr).1).2.1
  intro a ha
  have hmem := mem_powerset.mp (mem_filter.mp hs).1 ha
  obtain ⟨k,_,hk⟩ := mem_image.mp (mem_filter.mp hmem).2
  exact mem_image.mpr ⟨k,mem_univ _,Subtype.ext hk⟩

theorem lands (hq : q ∈ D11.matching L p x v g s) (hi : InjectT Q L p x v w g s) :
    D11.matching L p x w g s ≠ [] := by
  obtain ⟨τ,_,_⟩ := hi
  obtain ⟨i,_⟩ := List.mem_iff_get.mp hq
  exact List.ne_nil_of_mem (List.get_mem _ (τ i))

/-- Pull a common site back through both aligned pads. -/
theorem disjoint_of_range (hw : x.P.live w) (hv : x.P.live v)
    (hr : q ∈ D11.records L p x v)
    (ha : Dictionary.Agrees x w v (D11.required L p x v q.parts q.neg))
    (hn : q.neg ⊆ chosen L p x w univ) :
    (q.neg : Set (D7.SignAddr L p x)).Pairwise
      (fun a b => Disjoint (D11.pad x w a.val) (D11.pad x w b.val)) := by
  have hs := (mem_filter.mp (Contour.record_data p x L v q hr).2.1).2.2
  have lift (a : D7.SignAddr L p x) (h : a ∈ q.neg) {j : ℕ} (hj : j ∈ D11.pad x w a.val) :
      ∃ i ∈ D11.pad x v a.val, i ≤ x.t ∧ Reports.raw x v i = Reports.raw x w j := by
    obtain ⟨he,hb,_⟩ := Dictionary.aligned_pad L p x w v hw hv q hr ha hn a h
    have hm := mem_image_of_mem (Reports.raw x w) hj
    rw [← he] at hm
    obtain ⟨i,hi,hi'⟩ := mem_image.mp hm
    exact ⟨i,hi,Nat.le_of_lt_succ (mem_range.mp (hb hi)),hi'⟩
  intro a ha' b hb hab
  refine disjoint_left.mpr fun j hj hj' => ?_
  obtain ⟨i,hi,hit,he⟩ := lift a ha' hj
  obtain ⟨k,hk,hkt,hk'⟩ := lift b hb hj'
  have e := Reports.simple x v hv i k hit hkt (congrArg Prod.fst (he.trans hk'.symm))
  exact disjoint_left.mp (hs ha' hb hab) hi (e.symm ▸ hk)

private theorem inject_empty
    (he : q.parts = []) (h₁ : D11.matching L p x v g s = [q])
    (h₂ : D11.matching L p x w g s = [q]) : InjectT Q L p x v w g s := by
  unfold InjectT
  rw [h₁,h₂]
  refine ⟨id,Function.injective_id,fun i => ⟨_,List.Perm.refl _,?_⟩⟩
  have hq : ([q] : List (D11.Record L p x)).get i = q :=
    List.mem_singleton.mp (List.get_mem _ i)
  simp only [id_eq,hq,he]
  exact .nil

variable {hd : 2 ≤ d} {ε : ℝ} {h : 0 < ε}
local notation "L₀" => (plan hd Q ε h)

/-- On correction-only reports, the range test is exact for both injections.
Each matching list is then the same singleton, even with many corrections. -/
theorem zero_iff (hx : OK (L₀).K ε p x) (hw : x.P.live w) (hv : x.P.live v)
    {n : ℕ} {hn : n ≤ x.t} (hp : D11.pieces s = [s])
    {z : D11.Record L₀ p x}
    (hz : z ∈ D11.matching L₀ p x v (Reports.snap x w n hn s) s)
    (h0 : D8.zGrade z.parts = 0) (hc : Dictionary.verdict L₀ p x w v z ≠ 0) :
    z.neg ⊆ chosen L₀ p x w univ ↔
      InjectT Q L₀ p x v w (Reports.snap x w n hn s) s ∧
      InjectT Q L₀ p x w v (Reports.snap x w n hn s) s := by
  constructor
  · intro hn'
    have ht : s ∈ D11.pieces s := by simp [hp]
    have ha := Dictionary.agrees_of_match L₀ p x w v hw hv n hn s s ht z hz
    have hr := (List.mem_filter.mp hz).1
    have hdj := disjoint_of_range hw hv hr ha hn'
    have hm := Dictionary.zero_realized hd Q ε h p x w hx hw v hv n hn s s ht z hz h0 hc hn' hdj
    have hv' := Dictionary.zero_singleton hd Q ε h p x v hx hv _ _ z hz h0
    have hw' := Dictionary.zero_singleton hd Q ε h p x w hx hw _ _ z hm h0
    have he := Dictionary.zero_empty hd Q ε h p x v hx hv _
      (Contour.record_data p x L₀ v z hr).1 h0
    exact ⟨inject_empty he hv' hw',inject_empty he hw' hv'⟩
  · rintro ⟨hi,_⟩
    obtain ⟨_,hr⟩ := List.exists_mem_of_ne_nil _ (lands hz hi)
    exact range_of_matching hw hv hr hz
end Range

section Context
variable {L p x w} {v : Word d x.t} {s : Code d} {n : ℕ} {hn : n ≤ x.t}
  {q : D11.Record L p x}

/-- A realizing word and the actual word expose the same labels to this
piece. Their reports at other vertices can differ. -/
theorem same_seen (hd : 2 ≤ d) (hv : x.P.live v) (hp : D11.pieces s = [s])
    (hq : q ∈ D11.matching L p x v (Reports.snap x w n hn s) s) :
    D6.vertex x v n = D6.vertex x w n ∧
    D11.seen x (Reports.snap x v n hn s) s = D11.seen x (Reports.snap x w n hn s) s := by
  classical
  let A := D11.seen x (Reports.snap x w n hn s) s
  obtain ⟨_,he,hU,hA,_⟩ := of_decide_eq_true (List.mem_filter.mp hq).2
  change D6.vertex x v n = D6.vertex x w n at he
  change A.image Prod.fst = _ at hU
  change A ⊆ D11.known x v n at hA
  have ha : D10.asks x (D6.vertex x w n) s = A.image Prod.fst := by
    have ha := Contour.frame_asks p x _ hd (Dictionary.frame_of_match L p x v _ s q hq)
    have hi : (Reports.snap x w n hn s).site ∈ A.image Prod.fst :=
      mem_image_of_mem _ (mem_insert_self _ _)
    rw [← hU,insert_eq_of_mem hi] at ha
    exact ha
  refine ⟨he,?_⟩
  rw [Reports.seen_eq x v hv n hn s s (by simp [hp]),he,ha]
  refine Subset.antisymm ?_ fun z hz => mem_filter.mpr ⟨hA hz,mem_image_of_mem _ hz⟩
  intro z hz
  obtain ⟨hk,hu⟩ := mem_filter.mp hz
  obtain ⟨a,ha',ea⟩ := mem_image.mp hu
  obtain ⟨i,hi,ei⟩ := mem_image.mp hk
  obtain ⟨j,hj,ej⟩ := mem_image.mp (hA ha')
  change Reports.raw x v i = z at ei
  change Reports.raw x v j = a at ej
  have e := Reports.simple x v hv j i ((Nat.le_of_lt_succ (mem_range.mp hj)).trans hn)
    ((Nat.le_of_lt_succ (mem_range.mp hi)).trans hn)
    ((congrArg Prod.fst ej).trans (ea.trans (congrArg Prod.fst ei).symm))
  subst j
  exact ej.symm.trans ei ▸ ha'

private def project (z : D11.Raw x) : D10.Fact x.V d :=
  (z.1,z.2.1,z.2.2.map fun l => l.1 l.2)

private theorem view_eq (g : D11.Context x) (b : Trial) (s : Code d) :
    D11.view x g b s = ⟨g.clock,g.site,b,s,(D11.seen x g s).image (project (x := x))⟩ := by
  unfold D11.view D10.fromReport D11.seen
  simp only [image_insert]
  refine congrArg (D10.View.mk _ _ _ _) ?_
  refine congrArg (insert _) ?_
  ext z
  simp only [mem_filter,mem_image,List.mem_toFinset,List.mem_filterMap,Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨⟨u,o⟩,hm,a,ha,rfl⟩,hu⟩
    exact ⟨_,⟨⟨(u,o),hm,a,ha,rfl⟩,hu⟩,rfl⟩
  · rintro ⟨_,⟨⟨⟨u,o⟩,hm,a,ha,rfl⟩,hu⟩,rfl⟩
    exact ⟨⟨(u,o),hm,a,ha,rfl⟩,hu⟩

/-- Reversing the comparison preserves the hit and both occurrence lists. -/
theorem snapshot_exchange (hd : 2 ≤ d) (hv : x.P.live v) (hp : D11.pieces s = [s])
    (hq : q ∈ D11.matching L p x v (Reports.snap x w n hn s) s)
    (η : Ω L p x) (b : Trial) :
    D11.hit L p x η (Reports.snap x v n hn s) b s =
      D11.hit L p x η (Reports.snap x w n hn s) b s ∧
    ∀ a : Word d x.t, D11.matching L p x a (Reports.snap x v n hn s) s =
      D11.matching L p x a (Reports.snap x w n hn s) s := by
  classical
  obtain ⟨he,hS⟩ := same_seen hd hv hp hq
  have hd' : (Reports.snap x v n hn s).site = (Reports.snap x w n hn s).site := he
  have hc : (Reports.snap x v n hn s).clock = (Reports.snap x w n hn s).clock := rfl
  constructor
  · have hf : firstPiece s = s := by
      have ht : firstPiece s ∈ D11.pieces s := SC.Words.Succ.firstPiece_mem_splitOn s
      rwa [hp,List.mem_singleton] at ht
    simp only [D11.hit,hp,hf,List.all_cons,List.all_nil,D11.success,view_eq,hS,hd',hc]
  · intro a
    unfold D11.matching
    apply List.filter_congr
    intro r _
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,decide_eq_true_eq]
    simp only [D11.matchesReport,hS,hd',hc]

end Context

/-- Only one direction is needed, on positive-grade records with partial
observations, different words and a path longer than the automatic margin. -/
def Positive : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
    OK (plan hd Q ε h).K ε p x →
    ∀ w : Word d x.t, x.P.live w → ∀ u : Trace.Base (plan hd Q ε h) p x,
    ∀ (n : ℕ) (hn : n ≤ x.t) (s : Code d) (b : Trial), trialKind b = .rcd →
      s.length ≤ cutL p.CQ x.n x.s →
      D11.hit (plan hd Q ε h) p x u.fixed (Reports.snap x w n hn s) b s = true →
      D11.canonical s → D11.pieces s = [s] →
      ∀ v : Word d x.t, x.P.live v → v ≠ w → (plan hd Q ε h).block.g + 2 < x.t →
      ∀ q ∈ D11.matching (plan hd Q ε h) p x v (Reports.snap x w n hn s) s,
        0 < D8.zGrade q.parts →
        D11.required (plan hd Q ε h) p x v q.parts q.neg ≠ D11.path x v →
        Dictionary.verdict (plan hd Q ε h) p x w v q ≠ 0 →
        q.neg ⊆ chosen (plan hd Q ε h) p x w univ →
        InjectT Q (plan hd Q ε h) p x v w (Reports.snap x w n hn s) s

section Assembly
variable {Q p x w u} {hd : 2 ≤ d} {ε : ℝ} {h : 0 < ε}
local notation "L₀" => (plan hd Q ε h)

theorem forward_injection (hP : Positive) (hx : OK (L₀).K ε p x)
    (hw : x.P.live w) (u : Trace.Base L₀ p x) (n : ℕ) (hn : n ≤ x.t)
    (s : Code d) (b : Trial) (hb : trialKind b = .rcd) (hl : s.length ≤ cutL p.CQ x.n x.s)
    (hh : D11.hit L₀ p x u.fixed (Reports.snap x w n hn s) b s = true)
    (hc : D11.canonical s) (hp : D11.pieces s = [s]) (v : Word d x.t) (hv : x.P.live v)
    (q : D11.Record L₀ p x) (hq : q ∈ D11.matching L₀ p x v (Reports.snap x w n hn s) s)
    (hne : Dictionary.verdict L₀ p x w v q ≠ 0) (hr : q.neg ⊆ chosen L₀ p x w univ) :
    InjectT Q L₀ p x v w (Reports.snap x w n hn s) s := by
  have hg : 1 ≤ (L₀).block.g := le_trans (by decide : 1 ≤ 6) (le_max_left _ _)
  by_cases he : v = w
  · subst v
    exact injectT_self Q hg
  rcases Nat.eq_zero_or_pos (D8.zGrade q.parts) with h0 | hpos
  · exact ((zero_iff hx hw hv hp hq h0 hne).mp hr).1
  by_cases hf : D11.required L₀ p x v q.parts q.neg = D11.path x v
  · exact (injectT_full Q hg hw hv hp hq hf).1
  have hlong : (L₀).block.g + 2 < x.t := lt_of_not_ge fun hs =>
    hf (Dictionary.short_required L₀ p x v hg hv hs q (records_of_matching L₀ p x hq))
  exact hP hd Q ε h p x hx w hw u n hn s b hb hl hh hc hp v hv he hlong q hq hpos hf hne hr

end Assembly

theorem inRange_iff : InRange ↔ Positive := by
  constructor
  · intro h3 d m hd Q ε h p x hx w hw u n hn s b hb hl hh hc hp v hv _ _ q hq _ _ hne hr
    exact (h3 hd Q ε h p x hx w hw u n hn s b hb hl hh hc hp v hv ⟨q,hq,hne,hr⟩).1
  rintro hP d m hd Q ε h p x hx w hw u n hn s b hb hl hh hc hp v hv ⟨q,hq,hne,hr⟩
  have hi := forward_injection hP hx hw u n hn s b hb hl hh hc hp v hv q hq hne hr
  refine ⟨hi,?_⟩
  obtain ⟨r,hr'⟩ := List.exists_mem_of_ne_nil _ (lands hq hi)
  have he := Dictionary.same_of_matching (plan hd Q ε h) p x v w hv hw _ s q r hq hr'
  have hpass : Dictionary.verdict (plan hd Q ε h) p x v w r ≠ 0 :=
    ne_of_eq_of_ne (Dictionary.Same.resolve _ p x v w he) one_ne_zero
  obtain ⟨hh',heq⟩ := snapshot_exchange hd hv hp hq u.fixed b
  have hback := forward_injection hP hx hv u n hn s b hb hl (hh'.trans hh) hc hp w hw r
    (by rw [heq]; exact hr') hpass (range_of_matching hv hw hq hr')
  unfold InjectT at hback ⊢
  rw [heq w,heq v] at hback
  exact hback

def ForwardOn : Prop :=
  ∀ (n : ℕ) (hn : n ≤ x.t) (s : Code d) (b : Trial), trialKind b = .rcd →
    s.length ≤ cutL p.CQ x.n x.s →
    D11.hit L p x u.fixed (Reports.snap x w n hn s) b s = true →
    D11.canonical s → D11.pieces s = [s] →
    ∀ v : Word d x.t, x.P.live v →
    ∀ q ∈ D11.matching L p x v (Reports.snap x w n hn s) s,
      Dictionary.verdict L p x w v q ≠ 0 → q.neg ⊆ chosen L p x w univ →
      D11.matching L p x w (Reports.snap x w n hn s) s ≠ []


def Supported (K : Dictionary.Check L p x) : Prop :=
  ∀ ids neg, ¬ neg.toFinset ⊆ chosen L p x w univ → K ids neg = 0

def TransportOn : Prop :=
  ∀ (n : ℕ) (hn : n ≤ x.t) (s : Code d) (b : Trial), trialKind b = .rcd →
    s.length ≤ cutL p.CQ x.n x.s →
    D11.hit L p x u.fixed (Reports.snap x w n hn s) b s = true →
    D11.canonical s → D11.pieces s = [s] →
    ∀ (f : D11.Priorities x m) (K : Dictionary.Check L p x), Supported L p x w K →
      ((Dictionary.realized L p x (Reports.snap x w n hn s) s).map fun a =>
        Dictionary.pay Q L p x w u f a *
          K (Dictionary.identifiers L p x a.1 a.2) a.2.neg.toList).sum =
      ((selfRealized L p x w (Reports.snap x w n hn s) s).map fun a =>
        Dictionary.pay Q L p x w u f a *
          K (Dictionary.identifiers L p x a.1 a.2) a.2.neg.toList).sum


theorem jets (h1 : A1_1) (hR : FacReplay) (hW : FacRows) (h3 : InRange) : PieceA1a := by
  classical
  intro d m hd Q ε h p x hx w hw u n hn s b hb hl hh hc hp v hv hvm hwm f
  let L := plan hd Q ε h
  obtain ⟨q,hq⟩ := List.exists_mem_of_ne_nil _ hvm
  obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil _ hwm
  have e := Dictionary.same_of_matching L p x w v hw hv _ s r q hr hq
  have hpass : Dictionary.verdict L p x w v q ≠ 0 := by
    rw [show Dictionary.verdict L p x w v q = 1 from Dictionary.Same.resolve L p x w v e]
    exact one_ne_zero
  have hrange := range_of_matching hw hv hr hq
  obtain ⟨hvw,hwv⟩ := h3 hd Q ε h p x hx w hw u n hn s b hb hl hh hc hp v hv
    ⟨q,hq,hpass,hrange⟩
  have H := a1_2t_of_rest hR hW hd Q ε h p x hx w hw u n hn s b hb hl hh hc hp v hv
    ⟨q,hq,hpass⟩
  have hg : 2 ≤ L.block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  have hxy := inject_of_twins (H v w (Or.inl ⟨rfl,rfl⟩)) (H w v (Or.inr ⟨rfl,rfl⟩)) hvw
  have hyx := inject_of_twins (H w v (Or.inr ⟨rfl,rfl⟩)) (H v w (Or.inl ⟨rfl,rfl⟩)) hwv
  rw [map_list_sum,map_list_sum,List.map_map,List.map_map]
  exact (List.Subperm.antisymm (subperm_of_inject h1 hd hg hxy f)
    (subperm_of_inject h1 hd hg hyx f)).sum_eq

open private P22.K.realized_cases P22.K.realized_nonempty P22.K.verdict_eq_one P22.K.identifiers_eq
  P22.K.fold_append from CritFPTAS.CA1V2_P22K_I

section Transport
variable {Q L p x w u}

theorem row_transport (hw : x.P.live w) (hA : FibreJets Q L p x w u)
    (hB : ForwardOn L p x w u) : TransportOn Q L p x w u := by
  classical
  intro n hn s b hb hl hh hc hp f K hK
  set g := Reports.snap x w n hn s with hg
  by_cases hm : D11.matching L p x w g s = []
  · have hr : ((selfRealized L p x w g s).map fun a =>
        Dictionary.pay Q L p x w u f a *
          K (Dictionary.identifiers L p x a.1 a.2) a.2.neg.toList).sum = 0 := by
      simp [selfRealized,hm]
    rw [hr]
    rcases P22.K.realized_cases (L := L) (p := p) (x := x) g s with he|⟨v,hv,_,he⟩
    · simp [he]
    rw [he,List.map_map]
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hz
    by_cases hrange : q.neg ⊆ chosen L p x w univ
    case neg =>
      have hk := hK (Dictionary.identifiers L p x v q) q.neg.toList (by simpa using hrange)
      simp [hk]
    have hv0 : Dictionary.verdict L p x w v q = 0 := by
      by_contra hne
      exact (hB n hn s b hb hl hh hc hp v hv q hq hne hrange) hm
    simp [Dictionary.pay,hv0]
  · obtain ⟨r₀,hr₀⟩ := List.exists_mem_of_ne_nil _ hm
    rcases P22.K.realized_cases (L := L) (p := p) (x := x) g s with he|⟨v,hv,hvm,he⟩
    · exact absurd he (P22.K.realized_nonempty hw g s hm)
    let κ := K (Dictionary.identifiers L p x w r₀) r₀.neg.toList
    have hleft : ((Dictionary.realized L p x g s).map fun a =>
        Dictionary.pay Q L p x w u f a *
          K (Dictionary.identifiers L p x a.1 a.2) a.2.neg.toList).sum =
        AH.setE1 ((D11.matching L p x v g s).map fun q =>
          piece Q L p x v (fun i => f (depKey x.P v i)) q.parts u.fixed).sum * κ := by
      rw [he,List.map_map,map_list_sum,List.map_map,← List.sum_map_mul_right]
      apply congrArg List.sum
      apply List.map_congr_left
      intro q hq
      have e := Dictionary.same_of_matching L p x w v hw hv g s r₀ q hr₀ hq
      simp only [Function.comp_apply,Dictionary.pay,P22.K.verdict_eq_one e,map_one,mul_one,κ,
        ← P22.K.identifiers_eq e,e.neg]
    have hright : ((selfRealized L p x w g s).map fun a =>
        Dictionary.pay Q L p x w u f a *
          K (Dictionary.identifiers L p x a.1 a.2) a.2.neg.toList).sum =
        AH.setE1 ((D11.matching L p x w g s).map fun r =>
          piece Q L p x w (fun i => f (depKey x.P w i)) r.parts u.fixed).sum * κ := by
      rw [selfRealized,List.map_map,map_list_sum,List.map_map,← List.sum_map_mul_right]
      apply congrArg List.sum
      apply List.map_congr_left
      intro r hr
      have e := Dictionary.same_of_matching L p x w w hw hw g s r₀ r hr₀ hr
      simp only [Function.comp_apply,Dictionary.pay,P22.K.verdict_eq_one e,map_one,mul_one,κ,
        ← P22.K.identifiers_eq e,e.neg]
    rw [hleft,hright,hA n hn s b hb hl hh hc hp v hv hvm hm f]

end Transport

section Fold
variable {L p x}


variable {w}

private theorem fold_supported (ls : List (List (RecordSum.Weight L p x)))
    (K : Dictionary.Check L p x) (hK : Supported L p x w K) :
    Supported L p x w (RecordSum.fold ls K) := by
  intro ids neg hn
  rw [RecordSum.fold_eq]
  apply List.sum_eq_zero
  intro v hv
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp hv
  refine mul_eq_zero_of_right _ (hK _ _ ?_)
  intro h
  apply hn
  rw [List.toFinset_append] at h
  exact Subset.trans subset_union_left h

private theorem fold_flatMap {α : Type} (l : List α)
    (f g : α → List (List (RecordSum.Weight L p x)))
    (h : ∀ a ∈ l, ∀ K, Supported L p x w K → RecordSum.fold (f a) K = RecordSum.fold (g a) K)
    (K : Dictionary.Check L p x) (hK : Supported L p x w K) :
    RecordSum.fold (l.flatMap f) K = RecordSum.fold (l.flatMap g) K := by
  induction l generalizing K with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons,List.flatMap_cons,P22.K.fold_append,P22.K.fold_append,
      ih (fun b hb => h b (List.mem_cons_of_mem _ hb)) K hK]
    exact h a List.mem_cons_self _ (fold_supported _ K hK)

end Fold

section Rows
variable {Q L p x w ρ u}

private theorem select_eq (hT : TransportOn Q L p x w u) (n : ℕ) (hn : n ≤ x.t)
    (s : Code d) (hl : s.length ≤ cutL p.CQ x.n x.s) (b : Trial) (hb : trialKind b = .rcd)
    (j : Fin x.t) (K : Dictionary.Check L p x) (hK : Supported L p x w K) :
    ((Dictionary.selectedReports L p x u (Reports.snap x w n hn s) b s).map
        (RecordSum.fromReport Q L p x w ρ u j) |>.map (RecordSum.observe K)).sum =
      ((selfSelected L p x w u (Reports.snap x w n hn s) b s).map
        (RecordSum.fromReport Q L p x w ρ u j) |>.map (RecordSum.observe K)).sum := by
  classical
  unfold Dictionary.selectedReports selfSelected
  split
  · rename_i h
    rw [List.map_map,List.map_map]
    simpa only [Function.comp_def,RecordSum.observe,RecordSum.fromReport] using
      hT n hn s b hb hl h.1 h.2.1 h.2.2 (D11.byKey x w ρ j) K hK
  · rfl

private theorem push_eq (hw : x.P.live w) (hT : TransportOn Q L p x w u)
    (j : Fin x.t) (b : Trial) {v : x.V} {G : P22.Label p x → D11.Context x}
    (hf : P22.frame p x w j b = some (v,G)) (K : Dictionary.Check L p x) (hK : Supported L p x w K) :
    RecordSum.push (RecordSum.reports Q L p x w ρ u j b G) K =
      RecordSum.push (selfReports Q L p x w ρ u j b G) K := by
  funext ids neg
  unfold RecordSum.push RecordSum.reports selfReports
  split
  · rename_i hb
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    refine congrArg₂ (· + ·) rfl ?_
    simp only [List.map_flatMap,List.map_map,Function.comp_def]
    simp only [List.flatMap_def,List.sum_flatten,List.map_map,Function.comp_def]
    apply congrArg List.sum
    apply List.map_congr_left
    intro a _
    have hG := (Reports.frame_report p x w hw j b hf a).2
    have hl : (List.ofFn a.2).length ≤ cutL p.CQ x.n x.s := by
      rw [List.length_ofFn]
      exact Nat.le_of_lt_succ a.1.isLt
    have h := select_eq (ρ := ρ) hT _ (Reports.time_le x j b) (List.ofFn a.2) hl b hb j
      (fun js ns => K (ids+js) (neg++ns))
      (by
        intro js ns hn
        refine hK _ _ ?_
        rw [List.toFinset_append]
        exact fun h => hn (Subset.trans subset_union_right h))
    rw [← hG] at h
    simpa only [List.map_map,Function.comp_def] using h
  · rfl

/-- Replacing every dictionary row by the actual word leaves the report sum unchanged. -/
theorem reportSum_eq_self (hw : x.P.live w) (hT : TransportOn Q L p x w u)
    (T : D11.Signs L p x) (hr : T ⊆ chosen L p x w univ) :
    RecordSum.reportSum Q L p x w ρ u T = selfSum Q L p x w ρ u T := by
  have key : ∀ K, Supported L p x w K → RecordSum.fold (RecordSum.table Q L p x w ρ u (List.finRange x.t).reverse) K =
      RecordSum.fold (selfTable Q L p x w ρ u (List.finRange x.t).reverse) K := by
    intro K hK
    unfold RecordSum.table selfTable
    refine fold_flatMap _ _ _ ?_ _ hK
    intro j _ K' hK'
    refine fold_flatMap _ _ _ ?_ _ hK'
    intro b _ K'' hK''
    unfold RecordSum.rows selfRows
    cases hf : P22.frame p x w j b with
    | none => rfl
    | some z =>
      obtain ⟨v,G⟩ := z
      simp only [RecordSum.fold,List.foldr_cons,List.foldr_nil]
      exact push_eq hw hT j b hf _ hK''
  have hkeep : Supported L p x w (RecordSum.keep L p x T) := by
    intro ids neg hn
    unfold RecordSum.keep
    rw [if_neg]
    exact fun h => hn (h.2.symm ▸ hr)
  have h := congrFun (congrFun (key (RecordSum.keep L p x T) hkeep) 0) []
  rw [RecordSum.fold_initial,RecordSum.fold_initial] at h
  exact h

end Rows

section Assembly
variable {Q L p x w ρ u}

/-- The record side from row transport and self factorization. -/
theorem placement_of (hw : x.P.live w) (hT : TransportOn Q L p x w u)
    (T : D11.Signs L p x) (hr : T ⊆ chosen L p x w univ) (hc : D11.signCost L p x T ≤ H p x)
    (hF : SelfFactor Q L p x w ρ u T) :
    placementComparison Q L p x w ρ u T := by
  unfold placementComparison
  have ht := RecordSum.tail Q L p x w ρ u hw T hc
  rw [reportSum_eq_self hw hT T hr] at ht
  have he : RecordSum.retained Q L p x w ρ u T - AH.setE1 (expected Q L p x w ρ u T) =
      -(selfSum Q L p x w ρ u T - RecordSum.retained Q L p x w ρ u T) +
        (selfSum Q L p x w ρ u T - AH.setE1 (expected Q L p x w ρ u T)) := by ring
  rw [he]
  exact add_mem (neg_mem ht) hF

end Assembly


/-- The original registers goal follows with only the restricted injection. -/
theorem registers (h1 : A1_1) (hR : FacReplay) (hW : FacRows) (h3 : InRange)
    (hS : PieceA2) (hB : PieceB) :
    ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (p : Par) (x : Instc d), OK (plan hd Q ε h).K ε p x →
        let D := make hd Q ε h p x
        Exchange D (middle D (aux hd Q ε h p x)) (readSum D) := by
  intro d m hd Q ε h p x hx
  have hA : PieceA1a := jets h1 hR hW h3
  have hF (w : Word d x.t) (hw : x.P.live w) (u : Trace.Base (plan hd Q ε h) p x) :
      ForwardOn (plan hd Q ε h) p x w u := by
    intro n hn s b hb hl hh hc hp v hv q hq hne hr
    exact lands hq (h3 hd Q ε h p x hx w hw u n hn s b hb hl hh hc hp v hv
      ⟨q,hq,hne,hr⟩).1
  exact exchange_of_families hd Q ε h p x hx fun w hw ρ u T hs hc hd' =>
    ⟨hB hd Q ε h p x hx w hw ρ u T hs hc hd',
      placement_of hw (row_transport hw (hA hd Q ε h p x hx w hw u) (hF w hw u))
        T hs hc (hS hd Q ε h p x hx w hw ρ u T hs hc hd')⟩

/-- The selected register goal with the three value lemmas discharged. -/
theorem registers_of_positive (hP : Positive) (hS : PieceA2) (hB : PieceB) :
    ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (p : Par) (x : Instc d), OK (plan hd Q ε h).K ε p x →
        let D := make hd Q ε h p x
        Exchange D (middle D (aux hd Q ε h p x)) (readSum D) :=
  registers a1_1_proof_cx facReplay_proof facRows_proof_cx (inRange_iff.mpr hP) hS hB

end CritFPTAS.CA1V2J.P22.K.A1.P2.CX.Restricted
end
