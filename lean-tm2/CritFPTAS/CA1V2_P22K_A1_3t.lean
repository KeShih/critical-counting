import CritFPTAS.CA1V2_P22K_A1_3t_Lists
import CritFPTAS.CA1V2_P22K_A1_2_Local
import CritFPTAS.CA1V2_P21_Occurrence

/-!
# CA-1 v2, P22K-A1_3t. Structure of the structural half of the twin split

Status report: `scratch/p7k-status/P22-A1_3t.md`.
Frozen upstream (unchanged): `CA1V2_P22K_A1_2.lean` (`A1_3t`, `InjectT`, `TwinPair`),
`CA1V2_P22K_I.lean` (`PieceA1b`), `CA1V2_P22K_A1_I.lean`, `CA1V2_P22K_T.lean`.

## Truth of the frozen `A1_3t`

`A1_3t` asks in particular that the occurrence list of the actual word be nonempty whenever
a realizing row has a passing occurrence, i.e. it implies `PieceA1b` (`Forward`). At the
current definitions this fails by the following mechanism (analysis, not a Lean instance;
the same mechanism is formalized independently in `CA1V2_P22K_A1_3t_cx.lean`, `Swap`).

* `D4.parity` (CA1V2_D4.lean:617) puts the sign of an even matrix cycle on its incidence of
  least `rid = pos·(d+5)+role`, an absolute time.
* `D4.roles` stores these bits and `D11.details` (CA1V2_D11.lean:343) spells `D5.vector roles`
  into the record code.
* Two segments of a record that are joined by a matrix two-cycle need not have their time
  order fixed by the report: the only order-sensitive claims are the past (`early`) cap
  claims and the cap `a⁻` (`Geo3.capTestM`), and both read only the first past remote radius.
  A common earlier visit nearer to both pivots masks the order. The issuer clock is then
  carried by a third segment or by a positive vertex of a full claim.
* Then a realizing row `v` has a record with code `s`, while every record of the actual word
  with the transported parts carries the minus bit on the other owner, so has another code,
  and `matching w … s = []`.

The defect is in the comparator of `D4.parity`, not in this statement. A physical comparator
(the output dart of the incidence, distinct along a cycle by `D4.cyclesOK`) removes it.

## What is proved here (standard axioms)

The pairing content of `A1_3t`, with both fibres nonempty, is reduced to a statement about
tagged placements (`P21.Occurrence.placed`: D3 index and placement, duplicate-free):

* `TwinSub`: the occurrence list lands in the other one through twin records
  (`Lands`, `CA1V2_P22K_A1_3t_Lists.lean`); `twinSub_iff : TwinSub ↔ InjectT`.
* `TagMap`: the tagged placements carrying a matching occurrence land in the tagged
  placements of the other word through `TagTwin` (twin parts, and every sign set of a matching
  occurrence gives a matching occurrence); `twinSub_of_tagMap : TagMap → TwinSub`;
  `tagMap_of_fun`: an injective tag transport suffices.
* Assemblies: `a1_3t_of_twins : PieceA1b → TwinCommon → A1_3t`,
  `a1_3t_of_tags : PieceA1b → TagCommon → A1_3t` and
  `transplant_of_tags : A1_1 → FacReplay → FacRows → PieceA1b → TagCommon → PieceA1'`.

Open: `PieceA1b` (false at the current `D4.parity`, see above) and `TagCommon`
(plausibly true; the D3/D4 transport of a tagged placement between the two words).
No piece is assumed inside a definition.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A1.P2.T3
open Finset AH AH.N ReadoutAsm CA2 SC.Phi
open D10 (Trial Code)
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

/-! ## Twin records and the landing form of `InjectT` -/

section Twin
variable {d m : ℕ} (Q : Quadrature d m) (L : Plan d) (p : Par) (x : Instc d)

/-- Two records whose parts are matched up to order by twin pairs. -/
def TwinRec (a b : Word d x.t) (r r' : D11.Record L p x) : Prop :=
  ∃ ps : List (CA2.Part d x.t), ps.Perm r'.parts ∧ List.Forall₂ (TwinPair Q L p x a b) r.parts ps

/-- The occurrence list of `a` lands in that of `b` through twin records. -/
def TwinSub (a b : Word d x.t) (g : D11.Context x) (s : Code d) : Prop :=
  Lands (TwinRec Q L p x a b) (D11.matching L p x a g s) (D11.matching L p x b g s)

/-- The landing form is exactly the frozen injection form. -/
theorem twinSub_iff (a b : Word d x.t) (g : D11.Context x) (s : Code d) :
    TwinSub Q L p x a b g s ↔ InjectT Q L p x a b g s := by
  unfold TwinSub InjectT
  rw [lands_iff_inject]
  rfl

end Twin

/-- **TwinCommon.** Pairing with both fibres nonempty, in landing form, under the hypotheses
of `A1_3t`. -/
def TwinCommon : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
    OK (plan hd Q ε h).K ε p x →
    ∀ w : Word d x.t, x.P.live w → ∀ u : Trace.Base (plan hd Q ε h) p x,
    ∀ (n : ℕ) (hn : n ≤ x.t) (s : Code d) (b : Trial), trialKind b = .rcd →
      s.length ≤ cutL p.CQ x.n x.s →
      D11.hit (plan hd Q ε h) p x u.fixed (Reports.snap x w n hn s) b s = true →
      D11.canonical s → D11.pieces s = [s] →
      ∀ v : Word d x.t, x.P.live v →
      D11.matching (plan hd Q ε h) p x v (Reports.snap x w n hn s) s ≠ [] →
      D11.matching (plan hd Q ε h) p x w (Reports.snap x w n hn s) s ≠ [] →
      TwinSub Q (plan hd Q ε h) p x v w (Reports.snap x w n hn s) s ∧
        TwinSub Q (plan hd Q ε h) p x w v (Reports.snap x w n hn s) s

/-- **Assembly.** Forward issuance and pairing give `A1_3t`. -/
theorem a1_3t_of_twins (hf : PieceA1b) (ht : TwinCommon) : A1_3t := by
  rintro d m hd Q ε h p x hx w hw u n hn s b hb hl hh hc hp v hv ⟨q,hq,hne⟩
  have hwm := hf hd Q ε h p x hx w hw u n hn s b hb hl hh hc hp v hv q hq hne
  obtain ⟨h₁,h₂⟩ := ht hd Q ε h p x hx w hw u n hn s b hb hl hh hc hp v hv
    (List.ne_nil_of_mem hq) hwm
  exact ⟨(twinSub_iff _ _ _ _ _ _ _ _).mp h₁,(twinSub_iff _ _ _ _ _ _ _ _).mp h₂⟩

/-! ## The occurrences carried by one tagged placement -/

section Tags
variable {d m : ℕ} (Q : Quadrature d m) (L : Plan d) (p : Par) (x : Instc d)

open Classical in
/-- The matching occurrences carried by the placement of one tag, in list order. -/
def occ (a : Word d x.t) (g : D11.Context x) (s : Code d) (z : P21.Occurrence.Tag d x.t) :
    List (D11.Record L p x) :=
  ((([z.2].filter fun c => decide (D8.zGrade c ≤ H p x ∧ D9.allRecorded c)).flatMap fun c =>
    (D11.subsets L p x a c).toList.filterMap fun F =>
      if D11.connected (D11.footprints L p x a c F) then some ⟨c,F⟩ else none)).filter
    fun r => decide (D11.matchesReport L p x a g s r)

private theorem shape {α β γ : Type*} (A : List α) (f : α → β) (RP : β → Bool)
    (SP : β → List γ) (MP : γ → Bool) :
    (((A.map f).filter RP).flatMap SP).filter MP =
      A.flatMap fun a => (([f a].filter RP).flatMap SP).filter MP := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    rw [List.map_cons, List.flatMap_cons, ← ih]
    by_cases hr : RP (f a) = true
    · rw [List.filter_cons_of_pos hr, List.filter_cons_of_pos hr, List.filter_nil,
        List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.filter_append]
    · rw [List.filter_cons_of_neg hr, List.filter_cons_of_neg hr, List.filter_nil,
        List.flatMap_nil, List.filter_nil, List.nil_append]

/-- The occurrence list is the concatenation over tagged placements. -/
theorem matching_eq (a : Word d x.t) (g : D11.Context x) (s : Code d) :
    D11.matching L p x a g s =
      (P21.Occurrence.placed L p x a).flatMap (occ L p x a g s) := by
  unfold D11.matching D11.records recorded
  rw [← P21.Occurrence.placed_map, shape]
  rfl

variable {L p x}

theorem occ_parts {a : Word d x.t} {g : D11.Context x} {s : Code d}
    {z : P21.Occurrence.Tag d x.t} {r : D11.Record L p x} (hr : r ∈ occ L p x a g s z) :
    r.parts = z.2 := by
  classical
  unfold occ at hr
  obtain ⟨hr,_⟩ := List.mem_filter.mp hr
  obtain ⟨c,hc,hr⟩ := List.mem_flatMap.mp hr
  obtain ⟨F,_,hF⟩ := List.mem_filterMap.mp hr
  have hc' : c = z.2 := List.mem_singleton.mp (List.mem_filter.mp hc).1
  split at hF
  · cases hF; exact hc'
  · contradiction

theorem occ_matching {a : Word d x.t} {g : D11.Context x} {s : Code d}
    {z : P21.Occurrence.Tag d x.t} (hz : z ∈ P21.Occurrence.placed L p x a)
    {r : D11.Record L p x} (hr : r ∈ occ L p x a g s z) :
    r ∈ D11.matching L p x a g s := by
  rw [matching_eq]
  exact List.mem_flatMap.mpr ⟨z,hz,hr⟩

/-- An actual occurrence of a placement lies in the list carried by any tag of it. -/
theorem mem_occ {b : Word d x.t} {g : D11.Context x} {s : Code d}
    (z : P21.Occurrence.Tag d x.t) {F : D11.Signs L p x}
    (h : (⟨z.2,F⟩ : D11.Record L p x) ∈ D11.matching L p x b g s) :
    (⟨z.2,F⟩ : D11.Record L p x) ∈ occ L p x b g s z := by
  classical
  obtain ⟨hrec,hm⟩ := List.mem_filter.mp h
  obtain ⟨c,hc,hcF⟩ := List.mem_flatMap.mp hrec
  obtain ⟨F',hF',hmk⟩ := List.mem_filterMap.mp hcF
  by_cases hcon : D11.connected (D11.footprints L p x b c F')
  · rw [if_pos hcon] at hmk
    have he := Option.some.inj hmk
    obtain ⟨hcz,_⟩ := D11.Record.mk.inj he
    rw [← he]
    unfold occ
    refine List.mem_filter.mpr ⟨?_,by rw [he]; exact hm⟩
    refine List.mem_flatMap.mpr ⟨c,List.mem_filter.mpr
      ⟨by rw [hcz]; exact List.mem_singleton_self _,(List.mem_filter.mp hc).2⟩,?_⟩
    exact List.mem_filterMap.mpr ⟨F',hF',by rw [if_pos hcon]⟩
  · rw [if_neg hcon] at hmk
    contradiction

theorem occ_nodup {a : Word d x.t} {g : D11.Context x} {s : Code d}
    (z : P21.Occurrence.Tag d x.t) : (occ L p x a g s z).Nodup := by
  classical
  unfold occ
  refine List.Nodup.filter _ ?_
  rw [List.nodup_flatMap]
  refine ⟨fun c _ => ?_,?_⟩
  · refine List.Nodup.filterMap ?_ (Finset.nodup_toList _)
    intro F F' r h₁ h₂
    by_cases c₁ : D11.connected (D11.footprints L p x a c F)
    · by_cases c₂ : D11.connected (D11.footprints L p x a c F')
      · rw [if_pos c₁] at h₁
        rw [if_pos c₂] at h₂
        have e₁ : (⟨c,F⟩ : D11.Record L p x) = r := Option.some.inj h₁
        have e₂ : (⟨c,F'⟩ : D11.Record L p x) = r := Option.some.inj h₂
        exact (D11.Record.mk.inj (e₁.trans e₂.symm)).2
      · rw [if_neg c₂] at h₂
        exact absurd h₂ (by simp)
    · rw [if_neg c₁] at h₁
      exact absurd h₁ (by simp)
  · exact List.Pairwise.sublist List.filter_sublist (List.pairwise_singleton _ _)

/-! ## Tagged placements of the two words -/

variable (L p x)

/-- A tag of `a` and a tag of `b` are twins: their parts are matched up to order by twin
pairs, and every sign set of a matching occurrence of the first gives a matching occurrence
of the second. -/
def TagTwin (a b : Word d x.t) (g : D11.Context x) (s : Code d)
    (z z' : P21.Occurrence.Tag d x.t) : Prop :=
  (∃ ps : List (CA2.Part d x.t), ps.Perm z'.2 ∧ List.Forall₂ (TwinPair Q L p x a b) z.2 ps) ∧
    ∀ F : D11.Signs L p x, (⟨z.2,F⟩ : D11.Record L p x) ∈ D11.matching L p x a g s →
      (⟨z'.2,F⟩ : D11.Record L p x) ∈ D11.matching L p x b g s

open Classical in
/-- The tagged placements of `a` that carry a matching occurrence. -/
def relevant (a : Word d x.t) (g : D11.Context x) (s : Code d) :
    List (P21.Occurrence.Tag d x.t) :=
  (P21.Occurrence.placed L p x a).filter fun z =>
    decide (∃ F : D11.Signs L p x, (⟨z.2,F⟩ : D11.Record L p x) ∈ D11.matching L p x a g s)

/-- The relevant tags of `a` land in the tags of `b` through `TagTwin`. -/
def TagMap (a b : Word d x.t) (g : D11.Context x) (s : Code d) : Prop :=
  Lands (TagTwin Q L p x a b g s) (relevant L p x a g s) (P21.Occurrence.placed L p x b)

variable {Q L p x}

private theorem flatMap_filter_nil {α β : Type*} (A : List α) (f : α → List β)
    (P : α → Bool) (h : ∀ z ∈ A, P z = false → f z = []) :
    A.flatMap f = (A.filter P).flatMap f := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    have ih' := ih fun z hz => h z (List.mem_cons_of_mem _ hz)
    by_cases hp : P a = true
    · rw [List.filter_cons_of_pos hp, List.flatMap_cons, List.flatMap_cons, ih']
    · rw [List.filter_cons_of_neg hp, List.flatMap_cons,
        h a List.mem_cons_self (by simpa using hp), List.nil_append, ih']

theorem matching_relevant (a : Word d x.t) (g : D11.Context x) (s : Code d) :
    D11.matching L p x a g s = (relevant L p x a g s).flatMap (occ L p x a g s) := by
  classical
  rw [matching_eq]
  apply flatMap_filter_nil
  intro z hz hfalse
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro r hr
  have hm := occ_matching hz hr
  have hp := occ_parts hr
  have hex : ∃ F : D11.Signs L p x, (⟨z.2,F⟩ : D11.Record L p x) ∈ D11.matching L p x a g s :=
    ⟨r.neg,by rw [← hp]; exact hm⟩
  simp only [decide_eq_false_iff_not] at hfalse
  exact hfalse hex

/-- One pair of twin tags: the occurrences of the first land in those of the second. -/
theorem occ_lands {a b : Word d x.t} {g : D11.Context x} {s : Code d}
    {z z' : P21.Occurrence.Tag d x.t} (hz : z ∈ P21.Occurrence.placed L p x a)
    (ht : TagTwin Q L p x a b g s z z') :
    Lands (TwinRec Q L p x a b) (occ L p x a g s z) (occ L p x b g s z') := by
  obtain ⟨hpar,hF⟩ := ht
  refine lands_of_injOn (occ_nodup z) (fun r => ⟨z'.2,r.neg⟩) ?_ ?_
  · intro r hr
    have hp := occ_parts hr
    have hm : (⟨z.2,r.neg⟩ : D11.Record L p x) ∈ D11.matching L p x a g s := by
      rw [← hp]; exact occ_matching hz hr
    refine ⟨mem_occ z' (hF _ hm),?_⟩
    obtain ⟨ps,hps,hfa⟩ := hpar
    exact ⟨ps,hps,by rw [hp]; exact hfa⟩
  · intro r₁ h₁ r₂ h₂ he
    have hp₁ := occ_parts h₁
    have hp₂ := occ_parts h₂
    have he' : (⟨z'.2,r₁.neg⟩ : D11.Record L p x) = ⟨z'.2,r₂.neg⟩ := he
    have hn : r₁.neg = r₂.neg := (D11.Record.mk.inj he').2
    obtain ⟨c₁,n₁⟩ := r₁
    obtain ⟨c₂,n₂⟩ := r₂
    simp only at hp₁ hp₂ hn
    subst hp₁ hp₂ hn
    rfl

/-- **Tags to records.** -/
theorem twinSub_of_tagMap {a b : Word d x.t} {g : D11.Context x} {s : Code d}
    (h : TagMap Q L p x a b g s) : TwinSub Q L p x a b g s := by
  classical
  unfold TwinSub
  rw [matching_relevant a g s, matching_eq L p x b g s]
  refine h.mem.flatMap ?_
  rintro z z' ⟨ht,hz,_⟩
  exact occ_lands (List.mem_filter.mp hz).1 ht

/-- An injective transport of the relevant tags suffices. -/
theorem tagMap_of_fun (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) {a b : Word d x.t}
    {g : D11.Context x} {s : Code d}
    (T : P21.Occurrence.Tag d x.t → P21.Occurrence.Tag d x.t)
    (hT : ∀ z ∈ relevant L p x a g s,
      T z ∈ P21.Occurrence.placed L p x b ∧ TagTwin Q L p x a b g s z (T z))
    (hinj : Set.InjOn T {z | z ∈ relevant L p x a g s}) : TagMap Q L p x a b g s :=
  lands_of_injOn ((P21.Occurrence.placed_nd L p x a hr hg).filter _) T hT hinj

end Tags

/-- **TagCommon.** The tag-level pairing with both fibres nonempty, under the hypotheses of
`A1_3t`. -/
def TagCommon : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
    OK (plan hd Q ε h).K ε p x →
    ∀ w : Word d x.t, x.P.live w → ∀ u : Trace.Base (plan hd Q ε h) p x,
    ∀ (n : ℕ) (hn : n ≤ x.t) (s : Code d) (b : Trial), trialKind b = .rcd →
      s.length ≤ cutL p.CQ x.n x.s →
      D11.hit (plan hd Q ε h) p x u.fixed (Reports.snap x w n hn s) b s = true →
      D11.canonical s → D11.pieces s = [s] →
      ∀ v : Word d x.t, x.P.live v →
      D11.matching (plan hd Q ε h) p x v (Reports.snap x w n hn s) s ≠ [] →
      D11.matching (plan hd Q ε h) p x w (Reports.snap x w n hn s) s ≠ [] →
      TagMap Q (plan hd Q ε h) p x v w (Reports.snap x w n hn s) s ∧
        TagMap Q (plan hd Q ε h) p x w v (Reports.snap x w n hn s) s

theorem twinCommon_of_tags (ht : TagCommon) : TwinCommon := by
  intro d m hd Q ε h p x hx w hw u n hn s b hb hl hh hc hp v hv hvm hwm
  obtain ⟨h₁,h₂⟩ := ht hd Q ε h p x hx w hw u n hn s b hb hl hh hc hp v hv hvm hwm
  exact ⟨twinSub_of_tagMap h₁,twinSub_of_tagMap h₂⟩

/-- **Assembly into the frozen `A1_3t`.** -/
theorem a1_3t_of_tags (hf : PieceA1b) (ht : TagCommon) : A1_3t :=
  a1_3t_of_twins hf (twinCommon_of_tags ht)

/-- **Assembly into the frozen `PieceA1'`** along the coordinator's twin split. -/
theorem transplant_of_tags (h1 : A1_1) (hR : FacReplay) (hW : FacRows) (hf : PieceA1b)
    (ht : TagCommon) : PieceA1' :=
  transplant_of_rest h1 hR hW (a1_3t_of_tags hf ht)

#print axioms twinSub_iff
#print axioms a1_3t_of_twins
#print axioms matching_eq
#print axioms matching_relevant
#print axioms occ_lands
#print axioms twinSub_of_tagMap
#print axioms tagMap_of_fun
#print axioms twinCommon_of_tags
#print axioms a1_3t_of_tags
#print axioms transplant_of_tags

end CritFPTAS.CA1V2J.P22.K.A1.P2.T3
end
