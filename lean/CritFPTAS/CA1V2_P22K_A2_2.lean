import CritFPTAS.CA1V2_P22K_A2_2_Rows

/-!
# CA-1 v2, P22K-A2_2. Third level of `P22.K.A2.A2_2` (value-level factorization)

Target: `P22.K.A2.A2_2` of `CA1V2_P22K_A2_I.lean` (frozen, sha256 `0d30bc68…a600fc6`).
Plan: `reports/P22K-A2-plan.md` §4–5.

The free sum is a sum over *families* of records of the actual word: index sets into
`D11.records w`, tested by `RecordSum.keep`. The recorded expansion splits by the number
of connected components of an occurrence. Families of size zero and one are matched with
the empty occurrence and the connected occurrences literally. What remains is the
multi-component part, which is the joint-history recovery of words.md:142.

* `freeSum_eq_families` (proved): the free table folds to the sum over all index sets.
  The rows have distinct clocks `0,…,x.t`. A family with two records of one clock fails
  the identifier test, because the issuing vertex lies in both mark sets.
* `ids_nodup` (proved from `ReadsNodup`): the identifiers of one record are distinct.
  The descriptor part reuses `P22.desc_injective` and `P22.demand_probe`.
* `empty_once` (proved): the empty occurrence has multiplicity one (`CA1V2J.missing_proof`).
* `freeFactor_of` (proved): `ReadsNodup` and `MultiRecovery` give `FreeFactor`.
* `a2_2_of_pieces : A2_2a → A2_2b → P22.K.A2.A2_2` (proved).

The two pieces, named here and nowhere hidden:
* `A2_2a` (`ReadsNodup`): the read addresses of the z4 rows of one record are distinct.
  Proved in `CA1V2_P22K_A2_2_Reads.lean` (`a2_2a_proof`).
* `A2_2b` (`MultiRecovery`): occurrences with at least two components against families of
  at least two records, modulo the retained ideal. Open. `multiRecovery_iff` shows it is
  equivalent to `FreeFactor` given `ReadsNodup`; `CA1V2_P22K_A2_2_Split.lean` splits it into
  two injections.

Reused: `RecordSum.{fold_initial, keep, observe, merge, fromReport}`, `A2.free_value`,
`Dictionary.{verdict_one, verdict_iff, required_marks}`, `Reports.replay_ctx`,
`Contour.{issuer_mem, required_sub, record_nonempty}`, `P22.{desc_injective, demand_probe,
parts_grade}`, `CA1V2J.missing_proof` (empty-list multiplicity), `rd5i_setE1_mem_I`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A22
open Finset AH AH.N ReadoutAsm CA2 SC.Phi
open D10 (Trial Code)
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {d m : ℕ} (Q : Quadrature d m) (L : Plan d) (p : Par) (x : Instc d)
  (w : Word d x.t) (ρ : Fin x.t → Fin m) (u : Trace.Base L p x)

/-! ## Families of records of the actual word -/

/-- The clock-free weight of a record of the actual word. -/
def freeWeight (r : D11.Record L p x) : RecordSum.Weight L p x :=
  ⟨Dictionary.identifiers L p x w r, r.neg.toList,
    AH.setE1 (piece Q L p x w ρ r.parts u.fixed), []⟩

/-- The tested value of a family, given by indices into `records w`. -/
def famValue (T : D11.Signs L p x) (S : Finset (Fin (D11.records L p x w).length)) : RPol :=
  RecordSum.observe (RecordSum.keep L p x T)
    (RecordSum.merge (S.toList.map fun i => freeWeight Q L p x w ρ u ((D11.records L p x w).get i)))

/-- An occurrence with at least two connected components. -/
def Multi (c : D11.Parts x) (T : D11.Signs L p x) : Prop :=
  ¬ D11.connected (D11.footprints L p x w c T) ∧ ¬ (c = [] ∧ T = ∅)

open Classical in
/-- The recorded expansion restricted to occurrences with at least two components. -/
def multiExpected (T : D11.Signs L p x) : RPol :=
  ((recorded L p x w).map fun c =>
    if T ∈ affordable L p x w c ∧ Multi L p x w c T then piece Q L p x w ρ c u.fixed else 0).sum

/-- The free sum restricted to families of at least two records. -/
def multiFree (T : D11.Signs L p x) : RPol :=
  ∑ S ∈ (univ : Finset (Finset (Fin (D11.records L p x w).length))).filter (fun S => 2 ≤ S.card),
    famValue Q L p x w ρ u T S

/-- A2_2a at one instance: the read identifiers of one record are distinct. -/
def ReadsNodup : Prop :=
  ∀ r ∈ D11.records L p x w, ((Dictionary.dependencies L p x w r).filterMap id).Nodup

/-- A2_2b at one instance: occurrences with several components against families of
several records, modulo the retained ideal. -/
def MultiRecovery (T : D11.Signs L p x) : Prop :=
  multiFree Q L p x w ρ u T - AH.setE1 (multiExpected Q L p x w ρ u T) ∈
    rd5i_I (H p x - D11.signCost L p x T)

/-! ## The two open pieces at the selected design (binders of `A2.A2_2`) -/

/-- A2_2a: distinct read identifiers within one record of a live word. -/
def A2_2a : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
    OK (plan hd Q ε h).K ε p x →
    ∀ w : Word d x.t, x.P.live w → ReadsNodup (plan hd Q ε h) p x w

/-- A2_2b: recovery of the occurrences with several components. -/
def A2_2b : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
    OK (plan hd Q ε h).K ε p x →
    ∀ w : Word d x.t, x.P.live w → ∀ (ρ : Fin x.t → Fin m) (u : Trace.Base (plan hd Q ε h) p x)
      (T : D11.Signs (plan hd Q ε h) p x),
      T ⊆ chosen (plan hd Q ε h) p x w univ →
      D11.signCost (plan hd Q ε h) p x T ≤ H p x →
      (T : Set (D7.SignAddr (plan hd Q ε h) p x)).Pairwise
        (fun i j => Disjoint (D11.pad x w i.val) (D11.pad x w j.val)) →
      MultiRecovery Q (plan hd Q ε h) p x w ρ u T

/-! ## The rows of the free table -/

section Specs

/-- The rows of the free table with their clocks. -/
def specs (js : List (Fin x.t)) :
    List (Option (ℕ × (D11.Record L p x → RecordSum.Weight L p x))) :=
  js.flatMap fun j => (List.finRange (4+4)).flatMap fun b =>
    match P22.frame p x w j b with
    | none => []
    | some _ => [if trialKind b = .rcd then
        some (D10.time j b, fun r => RecordSum.fromReport Q L p x w ρ u j (w,r)) else none]

theorem table_eq (js : List (Fin x.t)) :
    A2.freeTable Q L p x w ρ u js =
      (specs Q L p x w ρ u js).map (rowOf (D11.records L p x w) (A2.clock L p x w)) := by
  unfold A2.freeTable specs
  simp only [List.map_flatMap]
  refine congrArg (fun f => js.flatMap f) (funext fun j => ?_)
  refine congrArg (fun f => (List.finRange (4+4)).flatMap f) (funext fun b => ?_)
  unfold A2.freeRows
  cases P22.frame p x w j b with
  | none => rfl
  | some z =>
    simp only [List.map_cons,List.map_nil]
    unfold A2.freeReports
    by_cases hb : trialKind b = .rcd <;> simp [hb,rowOf]

private theorem clocks_row (j : Fin x.t) (l : List Trial) :
    clocks (l.flatMap fun b =>
      match P22.frame p x w j b with
      | none => []
      | some _ => [if trialKind b = .rcd then
          some (D10.time j b, fun r => RecordSum.fromReport Q L p x w ρ u j (w,r)) else none]) =
      (l.filter fun b => (P22.frame p x w j b).isSome && decide (trialKind b = .rcd)).map
        (D10.time j) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    unfold clocks at ih ⊢
    rw [List.flatMap_cons,List.filterMap_append,ih,List.filter_cons]
    cases P22.frame p x w j b with
    | none => simp
    | some z => by_cases hb : trialKind b = .rcd <;> simp [hb]

theorem clocks_specs (js : List (Fin x.t)) :
    clocks (specs Q L p x w ρ u js) = js.flatMap fun j =>
      ((List.finRange (4+4)).filter fun b =>
        (P22.frame p x w j b).isSome && decide (trialKind b = .rcd)).map (D10.time j) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    unfold specs at ih ⊢
    unfold clocks at ih ⊢
    rw [List.flatMap_cons,List.filterMap_append,ih,List.flatMap_cons]
    congr 1
    exact clocks_row L p x w ρ u j _ (Q := Q)

private theorem rcd_cases (b : Trial) (hb : trialKind b = .rcd) : b = 3 ∨ b = 7 := by
  revert b
  decide

private def label_default : P22.Label p x := ⟨⟨0,Nat.zero_lt_succ _⟩,Fin.elim0⟩

/-- The default trials have a frame exactly on the base copies and at the last departure. -/
theorem frame_isSome (hw : x.P.live w) (j : Fin x.t) (b : Trial) :
    (P22.frame p x w j b).isSome ↔ (b.val < 4 ∨ j.val = 0) := by
  let a : P22.Label p x := label_default p x
  have hc : Reports.ctx x w j (D11.replayReports p x w j (fun _ => a)) b =
      (P22.frame p x w j b).map (fun t => t.2 a) := by
    simp only [Reports.ctx,D11.context,P22.frame]
    split
    · rfl
    · split
      · cases AH.dummyTarget x.P (depKey x.P w j).2.1 (depKey x.P w j).1 (w j) <;> rfl
      · rfl
  have h := Reports.replay_ctx p x w hw j (fun _ => a) b
  rw [hc] at h
  by_cases hb : b.val < 4 ∨ j.val = 0
  · rw [if_pos hb] at h
    simp only [hb,iff_true]
    cases e : P22.frame p x w j b with
    | none => rw [e] at h; simp at h
    | some z => rfl
  · rw [if_neg hb] at h
    simp only [hb,iff_false,Bool.not_eq_true,Option.isSome_eq_false_iff,Option.isNone_iff_eq_none]
    exact Option.map_eq_none_iff.mp h

theorem clocks_nodup (hw : x.P.live w) :
    (clocks (specs Q L p x w ρ u (List.finRange x.t).reverse)).Nodup := by
  rw [clocks_specs]
  have key : ∀ j : Fin x.t, ∀ b ∈ (List.finRange (4+4)).filter fun b =>
      (P22.frame p x w j b).isSome && decide (trialKind b = .rcd),
      (b = 3 ∧ D10.time j b = j.rev.val) ∨ (b = 7 ∧ j.val = 0 ∧ D10.time j b = x.t) := by
    intro j b hb
    obtain ⟨_,hb⟩ := List.mem_filter.mp hb
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hb
    rcases rcd_cases b hb.2 with rfl|rfl
    · exact Or.inl ⟨rfl,by simp [D10.time]⟩
    · refine Or.inr ⟨rfl,?_,by simp [D10.time]⟩
      have := (frame_isSome p x w hw j 7).mp hb.1
      simpa using this
  refine List.nodup_flatMap.mpr ⟨?_,?_⟩
  · intro j _
    refine List.Nodup.map_on ?_ ((List.nodup_finRange _).filter _)
    intro b hb b' hb' he
    rcases key j b hb with ⟨rfl,h⟩|⟨rfl,_,h⟩ <;> rcases key j b' hb' with ⟨rfl,h'⟩|⟨rfl,_,h'⟩
    · rfl
    · rw [h,h'] at he
      have := j.rev.isLt
      omega
    · rw [h,h'] at he
      have := j.rev.isLt
      omega
    · rfl
  · refine List.Pairwise.imp_of_mem ?_ (List.nodup_reverse.mpr (List.nodup_finRange x.t))
    intro j j' _ _ hne
    refine List.disjoint_left.mpr fun n h₁ h₂ => ?_
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h₁
    obtain ⟨b',hb',he⟩ := List.mem_map.mp h₂
    rcases key j b hb with ⟨rfl,h⟩|⟨rfl,h0,h⟩ <;> rcases key j' b' hb' with ⟨rfl,h'⟩|⟨rfl,h0',h'⟩
    · rw [h,h'] at he
      exact hne (Fin.rev_injective (Fin.ext he.symm))
    · rw [h,h'] at he
      have := j.rev.isLt
      omega
    · rw [h,h'] at he
      have := j'.rev.isLt
      omega
    · exact hne (Fin.ext (h0.trans h0'.symm))

theorem mem_clocks (hw : x.P.live w) (ht : 1 ≤ x.t) {n : ℕ} (hn : n ≤ x.t) :
    n ∈ clocks (specs Q L p x w ρ u (List.finRange x.t).reverse) := by
  rw [clocks_specs]
  refine List.mem_flatMap.mpr ?_
  rcases Nat.lt_or_ge n x.t with hlt|hge
  · let j : Fin x.t := Fin.rev ⟨n,hlt⟩
    refine ⟨j,List.mem_reverse.mpr (List.mem_finRange j),List.mem_map.mpr ⟨3,?_,?_⟩⟩
    · refine List.mem_filter.mpr ⟨List.mem_finRange _,?_⟩
      simp only [Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨(frame_isSome p x w hw j 3).mpr (Or.inl (by decide)),by decide⟩
    · simp [D10.time,j]
  · have hn' : n = x.t := le_antisymm hn hge
    subst hn'
    let j : Fin x.t := ⟨0,ht⟩
    refine ⟨j,List.mem_reverse.mpr (List.mem_finRange j),List.mem_map.mpr ⟨7,?_,?_⟩⟩
    · refine List.mem_filter.mpr ⟨List.mem_finRange _,?_⟩
      simp only [Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨(frame_isSome p x w hw j 7).mpr (Or.inr rfl),by decide⟩
    · simp [D10.time]

end Specs

/-! ## The free sum as a sum over families -/

section Expansion
variable {Q L p x w ρ u}

open Classical in
/-- `RecordSum.keep` through the set of negatives. -/
def keepSet (T : D11.Signs L p x) (ids : Multiset (D7.Identifier L p x))
    (N : Finset (D7.SignAddr L p x)) : RPol :=
  if ids.Nodup ∧ N = T then 1 else 0

theorem keep_eq (T : D11.Signs L p x) (ids : Multiset (D7.Identifier L p x))
    (neg : List (D7.SignAddr L p x)) :
    RecordSum.keep L p x T ids neg = keepSet T ids neg.toFinset := by
  unfold RecordSum.keep keepSet
  rfl

theorem verdict_self (r : D11.Record L p x) : Dictionary.verdict L p x w w r = 1 :=
  Dictionary.verdict_one L p x w w r ((Dictionary.verdict_iff L p x w w r).mpr fun _ _ => rfl)

theorem specs_weight (hw : x.P.live w) (js : List (Fin x.t)) :
    ∀ s ∈ specs Q L p x w ρ u js, ∀ n g, s = some (n,g) → ∀ a,
      (g a).value = AH.setE1 (piece Q L p x w ρ a.parts u.fixed) ∧
      (g a).ids = Dictionary.identifiers L p x w a ∧ (g a).neg.toFinset = a.neg := by
  intro s hs n g he a
  obtain ⟨j,_,hs⟩ := List.mem_flatMap.mp hs
  obtain ⟨b,_,hs⟩ := List.mem_flatMap.mp hs
  split at hs
  · simp at hs
  · rw [List.mem_singleton] at hs
    subst hs
    by_cases hb : trialKind b = .rcd
    · rw [if_pos hb] at he
      cases he
      refine ⟨?_,rfl,Finset.toList_toFinset _⟩
      rw [A2.free_value hw j a,verdict_self,map_one,mul_one]
    · rw [if_neg hb] at he
      cases he

/-- **The free sum over clock-injective families.** -/
theorem freeSum_eq_fam (hw : x.P.live w) (T : D11.Signs L p x) :
    A2.freeSum Q L p x w ρ u T =
      ∑ S ∈ fam (D11.records L p x w) (A2.clock L p x w)
          (clocks (specs Q L p x w ρ u (List.finRange x.t).reverse)),
        (∏ i ∈ S, AH.setE1 (piece Q L p x w ρ ((D11.records L p x w).get i).parts u.fixed)) *
          keepSet T (∑ i ∈ S, Dictionary.identifiers L p x w ((D11.records L p x w).get i))
            (S.biUnion fun i => ((D11.records L p x w).get i).neg) := by
  unfold A2.freeSum
  rw [← RecordSum.fold_initial,table_eq]
  have hk : RecordSum.keep L p x T = fun ids neg => keepSet T ids neg.toFinset :=
    funext fun ids => funext fun neg => keep_eq T ids neg
  rw [hk,fold_rows (D11.records L p x w) (A2.clock L p x w)
    (fun a => AH.setE1 (piece Q L p x w ρ a.parts u.fixed)) (Dictionary.identifiers L p x w)
    (fun a => a.neg) (keepSet T) _ (specs_weight hw _) (clocks_nodup Q L p x w ρ u hw) 0 []]
  simp

/-- The issuing vertex lies in the marks of a record. -/
theorem clock_mark (hg : 1 ≤ L.block.g) (hw : x.P.live w) (r : D11.Record L p x)
    (hr : r ∈ D11.records L p x w) :
    A2.clock L p x w r ≤ x.t ∧ D6.vertex x w (A2.clock L p x w r) ∈ D11.marks L p x w r := by
  obtain ⟨h₁,h₂⟩ := Contour.issuer_mem x w hw _ (Contour.required_sub p x L w r.parts r.neg)
    (Contour.record_nonempty p x L w hg hw r hr)
  exact ⟨h₁,Dictionary.required_marks L p x w r h₂⟩

theorem mark_mem (r : D11.Record L p x) {v : x.V} (hv : v ∈ D11.marks L p x w r) :
    (Sum.inl v : D7.Identifier L p x) ∈ Dictionary.identifiers L p x w r := by
  unfold Dictionary.identifiers Dictionary.idsOf
  simp [hv]

private theorem not_nodup_sum {ι : Type} [DecidableEq ι] {β : Type} (S : Finset ι)
    (f : ι → Multiset β) {a b : ι} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) {z : β}
    (hz : z ∈ f a) (hz' : z ∈ f b) : ¬ (∑ i ∈ S, f i).Nodup := by
  rw [← add_sum_erase S f ha,← add_sum_erase (S.erase a) f (mem_erase.mpr ⟨hab.symm,hb⟩)]
  intro h
  rw [Multiset.nodup_add] at h
  exact Multiset.disjoint_left.mp h.2.2 hz (Multiset.mem_add.mpr (Or.inl hz'))

/-- Families with two records of one clock fail the identifier test. -/
theorem freeSum_eq_families (hg : 1 ≤ L.block.g) (ht : 1 ≤ x.t) (hw : x.P.live w)
    (T : D11.Signs L p x) :
    A2.freeSum Q L p x w ρ u T =
      ∑ S : Finset (Fin (D11.records L p x w).length), famValue Q L p x w ρ u T S := by
  classical
  have hv : ∀ S : Finset (Fin (D11.records L p x w).length), famValue Q L p x w ρ u T S =
      (∏ i ∈ S, AH.setE1 (piece Q L p x w ρ ((D11.records L p x w).get i).parts u.fixed)) *
        keepSet T (∑ i ∈ S, Dictionary.identifiers L p x w ((D11.records L p x w).get i))
          (S.biUnion fun i => ((D11.records L p x w).get i).neg) := by
    intro S
    unfold famValue RecordSum.observe RecordSum.merge
    simp only [List.map_map]
    rw [keep_eq]
    congr 1
    · exact prod_map_toList S _
    · congr 1
      · exact sum_map_toList S _
      · ext a
        simp [freeWeight]
  rw [freeSum_eq_fam hw T]
  simp only [hv]
  apply sum_subset (subset_univ _)
  intro S _ hS
  rw [mem_fam] at hS
  have hin : ∀ i ∈ S, A2.clock L p x w ((D11.records L p x w).get i) ∈
      clocks (specs Q L p x w ρ u (List.finRange x.t).reverse) := fun i _ =>
    mem_clocks Q L p x w ρ u hw ht (clock_mark hg hw _ (List.get_mem _ i)).1
  have hnj : ¬ Set.InjOn (fun i => A2.clock L p x w ((D11.records L p x w).get i)) S :=
    fun h => hS ⟨hin,h⟩
  obtain ⟨a,ha,b,hb,he,hab⟩ : ∃ a ∈ S, ∃ b ∈ S,
      A2.clock L p x w ((D11.records L p x w).get a) =
        A2.clock L p x w ((D11.records L p x w).get b) ∧ a ≠ b := by
    by_contra hc
    push Not at hc
    exact hnj fun a ha b hb h => hc a ha b hb h
  have hma := (clock_mark hg hw _ (List.get_mem _ a)).2
  have hmb := (clock_mark hg hw _ (List.get_mem _ b)).2
  rw [he] at hma
  have hn := not_nodup_sum S (fun i => Dictionary.identifiers L p x w ((D11.records L p x w).get i))
    ha hb hab (mark_mem _ hma) (mark_mem _ hmb)
  simp only [keepSet,hn,false_and,if_false,mul_zero]

end Expansion

/-! ## Splitting by the size of the family and the number of components -/

section Split

private theorem sum_finsets {ι M : Type} [Fintype ι] [DecidableEq ι] [AddCommMonoid M]
    (F : Finset ι → M) :
    ∑ S : Finset ι, F S = F ∅ + ∑ i : ι, F {i} +
      ∑ S ∈ (univ : Finset (Finset ι)).filter (fun S => 2 ≤ S.card), F S := by
  rw [← sum_filter_add_sum_filter_not univ (fun S : Finset ι => 2 ≤ S.card),add_comm]
  congr 1
  rw [← sum_filter_add_sum_filter_not _ (fun S : Finset ι => S.card = 0),filter_filter,
    filter_filter]
  have h₀ : (univ : Finset (Finset ι)).filter (fun S => ¬ 2 ≤ S.card ∧ S.card = 0) = {∅} := by
    ext S
    simp only [mem_filter,mem_univ,true_and,mem_singleton,card_eq_zero]
    constructor
    · exact fun h => h.2
    · rintro rfl
      simp
  have h₁ : (univ : Finset (Finset ι)).filter (fun S => ¬ 2 ≤ S.card ∧ ¬ S.card = 0) =
      univ.map ⟨fun i => {i},singleton_injective⟩ := by
    ext S
    simp only [mem_filter,mem_univ,true_and,mem_map,Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨h₁,h₂⟩
      obtain ⟨a,rfl⟩ := card_eq_one.mp (show S.card = 1 by omega)
      exact ⟨a,rfl⟩
    · rintro ⟨a,rfl⟩
      simp
  rw [h₀,h₁,sum_singleton,sum_map]
  rfl

private theorem sum_get {α M : Type} [AddCommMonoid M] (l : List α) (f : α → M) :
    ∑ i : Fin l.length, f (l.get i) = (l.map f).sum := by
  conv_rhs => rw [← List.map_get_finRange l]
  rw [List.map_map]
  rw [← Fin.sum_univ_def]
  rfl

private theorem sum_sub_sum {γ : Type} (l : List γ) (f g : γ → RPol) :
    (l.map f).sum - (l.map g).sum = (l.map fun a => f a - g a).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [← ih]
    ring

private theorem filterMap_sum {β γ : Type} (l : List β) (P : β → Prop) [DecidablePred P]
    (k : β → γ) (g : γ → RPol) :
    ((l.filterMap fun F => if P F then some (k F) else none).map g).sum =
      (l.map fun F => if P F then g (k F) else 0).sum := by
  induction l with
  | nil => rfl
  | cons F l ih => by_cases h : P F <;> simp [h,ih]

open Classical in
/-- The empty occurrence. -/
def emptyExpected (T : D11.Signs L p x) : RPol :=
  ((recorded L p x w).map fun c =>
    if T ∈ affordable L p x w c ∧ (c = [] ∧ T = ∅) then piece Q L p x w ρ c u.fixed else 0).sum

open Classical in
/-- The connected occurrences. -/
def connExpected (T : D11.Signs L p x) : RPol :=
  ((recorded L p x w).map fun c =>
    if T ∈ affordable L p x w c ∧ D11.connected (D11.footprints L p x w c T) then
      piece Q L p x w ρ c u.fixed else 0).sum

variable {Q L p x w ρ u}

theorem famValue_empty (T : D11.Signs L p x) :
    famValue Q L p x w ρ u T ∅ = if T = ∅ then 1 else 0 := by
  unfold famValue RecordSum.observe RecordSum.merge
  simp only [toList_empty,List.map_nil,List.prod_nil,List.sum_nil,List.flatMap_nil,one_mul]
  rw [keep_eq]
  unfold keepSet
  simp [eq_comm]

theorem famValue_single (T : D11.Signs L p x) (i : Fin (D11.records L p x w).length) :
    famValue Q L p x w ρ u T {i} =
      AH.setE1 (piece Q L p x w ρ ((D11.records L p x w).get i).parts u.fixed) *
        RecordSum.keep L p x T (Dictionary.identifiers L p x w ((D11.records L p x w).get i))
          ((D11.records L p x w).get i).neg.toList := by
  unfold famValue RecordSum.observe RecordSum.merge
  simp [freeWeight]

/-- The recorded expansion splits into the empty, the connected and the multi-component
occurrences. -/
theorem expected_split (T : D11.Signs L p x) :
    expected Q L p x w ρ u T = emptyExpected Q L p x w ρ u T + connExpected Q L p x w ρ u T +
      multiExpected Q L p x w ρ u T := by
  classical
  unfold expected emptyExpected connExpected multiExpected
  rw [← List.sum_map_add,← List.sum_map_add]
  refine congrArg List.sum (List.map_congr_left fun c _ => ?_)
  unfold recordAt Multi
  by_cases ha : T ∈ affordable L p x w c
  · by_cases he : c = [] ∧ T = ∅
    · obtain ⟨rfl,rfl⟩ := he
      have hn : ¬ D11.connected (D11.footprints L p x w [] (∅ : D11.Signs L p x)) := by
        intro h
        simpa [D11.footprints] using h.1
      simp [ha,hn]
    · by_cases hc : D11.connected (D11.footprints L p x w c T) <;> simp [ha,he,hc]
  · simp [ha]

end Split

/-! ## The empty and the connected occurrences -/

section Small
variable {Q L p x w ρ u}

theorem emptyExpected_eq (T : D11.Signs L p x) :
    emptyExpected Q L p x w ρ u T =
      if T = ∅ then ((recorded L p x w).countP List.isEmpty : RPol) else 0 := by
  classical
  unfold emptyExpected
  by_cases hT : T = ∅
  · rw [if_pos hT]
    subst hT
    have h0 : (∅ : D11.Signs L p x) ∈ affordable L p x w [] := by
      unfold affordable D11.subsets
      rw [mem_filter,mem_filter]
      refine ⟨⟨empty_mem_powerset _,?_,?_⟩,?_⟩
      · simp [D11.signCost]
      · simp
      · simp [D11.signCost,D8.zGrade]
    generalize recorded L p x w = l
    induction l with
    | nil => simp
    | cons c l ih =>
      rw [List.map_cons,List.sum_cons,ih,List.countP_cons]
      cases c with
      | nil => simp [h0,piece,add_comm]
      | cons I c => simp
  · rw [if_neg hT]
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hz
    simp [hT]

/-- The grade of a record exceeding the remaining budget puts its jet in the ideal. -/
theorem piece_mem (c : D11.Parts x) (T : D11.Signs L p x) (hc : D11.signCost L p x T ≤ H p x)
    (hl : ¬ D8.zGrade c + D11.signCost L p x T ≤ H p x) :
    AH.setE1 (piece Q L p x w ρ c u.fixed) ∈ rd5i_I (H p x - D11.signCost L p x T) := by
  apply rd5i_setE1_mem_I
  apply rd5i_mem_I.mpr
  intro μ hμ
  rw [parts_grade Q L p x w ρ u.fixed c μ hμ]
  omega

theorem ids_nodup (hw : x.P.live w) (hR : ReadsNodup L p x w) (r : D11.Record L p x)
    (hr : r ∈ D11.records L p x w) : (Dictionary.identifiers L p x w r).Nodup := by
  classical
  -- descriptors: as `altKimi.demanded_nodup` (CA1V2_P22_alt_kimi_Schedule.lean:33)
  have hd : ((D11.demands L p x w r).filterMap (Dictionary.demanded L p x)).Nodup := by
    have aux : ∀ ds : List (D11.Probe x.V × Bool), ds.Nodup →
        (∀ z ∈ ds, z.1 ∈ D11.probes L p x ∧
          z.2 = D11.absent x w ⟨D11.atSite x w z.1.center,z.1,∅⟩) →
        (ds.filterMap (Dictionary.demanded L p x)).Nodup := by
      intro ds
      induction ds with
      | nil => exact fun _ _ => List.nodup_nil
      | cons z ds ih =>
        intro hds hp
        obtain ⟨hnot,hnd⟩ := List.nodup_cons.mp hds
        have hmem : ∀ y ∈ ds, y.1 ∈ D11.probes L p x ∧
            y.2 = D11.absent x w ⟨D11.atSite x w y.1.center,y.1,∅⟩ :=
          fun y hy => hp y (List.mem_cons_of_mem _ hy)
        cases he : Dictionary.demanded L p x z with
        | none =>
          rw [List.filterMap_cons,he]
          exact ih hnd hmem
        | some j =>
          rw [List.filterMap_cons,he,List.nodup_cons]
          refine ⟨fun hj => ?_,ih hnd hmem⟩
          obtain ⟨y,hy,hy'⟩ := List.mem_filterMap.mp hj
          have hp' : z.1 = y.1 :=
            desc_injective L p x (hp z List.mem_cons_self).1 (hmem y hy).1 he hy'
          have hb : z.2 = y.2 := by
            rw [(hp z List.mem_cons_self).2,(hmem y hy).2,hp']
          have hzy : z = y := Prod.ext hp' hb
          exact hnot (hzy ▸ hy)
    have hds : (D11.demands L p x w r).Nodup := by
      unfold D11.demands
      exact List.Nodup.map (fun _ _ h => congrArg Prod.fst h) (Finset.nodup_toList _)
    exact aux _ hds fun z hz => demand_probe L p x w hw r hr hz
  unfold Dictionary.identifiers Dictionary.idsOf Dictionary.readIds Dictionary.addresses
  rw [Multiset.coe_add,Multiset.coe_nodup]
  simp only [List.append_assoc]
  refine List.Nodup.append ((Finset.nodup_toList _).map Sum.inl_injective) ?_ ?_
  · refine List.Nodup.append ((Finset.nodup_toList _).map fun _ _ h => by simpa using h) ?_ ?_
    · refine List.Nodup.append ((hR r hr).map fun _ _ h => by simpa using h)
        (hd.map fun _ _ h => by simpa [Trace.fullId] using h) ?_
      simp [List.disjoint_left,Trace.fullId]
    · simp [List.disjoint_left,Trace.fullId]
  · simp [List.disjoint_left,Trace.fullId]

/-- The single-record families against the connected occurrences. -/
theorem single_sub (hw : x.P.live w) (hR : ReadsNodup L p x w) (T : D11.Signs L p x)
    (hc : D11.signCost L p x T ≤ H p x) :
    ∑ i : Fin (D11.records L p x w).length, famValue Q L p x w ρ u T {i} -
      AH.setE1 (connExpected Q L p x w ρ u T) ∈ rd5i_I (H p x - D11.signCost L p x T) := by
  classical
  let g : D11.Record L p x → RPol := fun r => AH.setE1 (piece Q L p x w ρ r.parts u.fixed) *
    RecordSum.keep L p x T (Dictionary.identifiers L p x w r) r.neg.toList
  have h1 : ∑ i : Fin (D11.records L p x w).length, famValue Q L p x w ρ u T {i} =
      ((D11.records L p x w).map g).sum := by
    simp only [famValue_single]
    exact sum_get _ g
  have hrec : ∀ c ∈ recorded L p x w, ∀ F ∈ D11.subsets L p x w c,
      D11.connected (D11.footprints L p x w c F) →
        (⟨c,F⟩ : D11.Record L p x) ∈ D11.records L p x w := by
    intro c hc F hF hcon
    exact List.mem_flatMap.mpr ⟨c,hc,List.mem_filterMap.mpr ⟨F,mem_toList.mpr hF,if_pos hcon⟩⟩
  have h2 : ((D11.records L p x w).map g).sum = ((recorded L p x w).map fun c =>
      if T ∈ D11.subsets L p x w c ∧ D11.connected (D11.footprints L p x w c T) then
        AH.setE1 (piece Q L p x w ρ c u.fixed) else 0).sum := by
    have e : D11.records L p x w = (recorded L p x w).flatMap fun c =>
        (D11.subsets L p x w c).toList.filterMap fun F =>
          if D11.connected (D11.footprints L p x w c F) then some (⟨c,F⟩ : D11.Record L p x)
          else none := rfl
    rw [e,List.map_flatMap,List.flatMap_def,List.sum_flatten,List.map_map]
    refine congrArg List.sum (List.map_congr_left fun c hc => ?_)
    simp only [Function.comp_apply]
    rw [filterMap_sum,sum_map_toList]
    have hF : ∀ F ∈ D11.subsets L p x w c,
        (if D11.connected (D11.footprints L p x w c F) then g ⟨c,F⟩ else 0) =
          if F = T then (if D11.connected (D11.footprints L p x w c T) then
            AH.setE1 (piece Q L p x w ρ c u.fixed) else 0) else 0 := by
      intro F hFs
      by_cases hcon : D11.connected (D11.footprints L p x w c F)
      · have hn := ids_nodup hw hR ⟨c,F⟩ (hrec c hc F hFs hcon)
        by_cases hFT : F = T
        · subst hFT
          simp [g,hcon,RecordSum.keep,hn]
        · simp [g,hcon,RecordSum.keep,hn,hFT]
      · by_cases hFT : F = T
        · subst hFT
          simp [hcon]
        · simp [hcon,hFT]
    rw [sum_congr rfl hF,sum_ite_eq']
    by_cases hT : T ∈ D11.subsets L p x w c <;> simp [hT]
  have h3 : AH.setE1 (connExpected Q L p x w ρ u T) = ((recorded L p x w).map fun c =>
      if T ∈ affordable L p x w c ∧ D11.connected (D11.footprints L p x w c T) then
        AH.setE1 (piece Q L p x w ρ c u.fixed) else 0).sum := by
    unfold connExpected
    rw [map_list_sum,List.map_map]
    refine congrArg List.sum (List.map_congr_left fun c _ => ?_)
    simp only [Function.comp_apply]
    split <;> simp
  rw [h1,h2,h3,sum_sub_sum]
  refine list_sum_mem fun z hz => ?_
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp hz
  by_cases hs : T ∈ D11.subsets L p x w c ∧ D11.connected (D11.footprints L p x w c T)
  · by_cases hl : D8.zGrade c + D11.signCost L p x T ≤ H p x
    · have ha : T ∈ affordable L p x w c := mem_filter.mpr ⟨hs.1,hl⟩
      simp [hs,ha]
    · have ha : T ∉ affordable L p x w c := fun h => hl (mem_filter.mp h).2
      simp only [if_pos hs,ha,false_and,if_false,sub_zero]
      exact piece_mem c T hc hl
  · have ha : ¬ (T ∈ affordable L p x w c ∧ D11.connected (D11.footprints L p x w c T)) :=
      fun h => hs ⟨(mem_filter.mp h.1).1,h.2⟩
    simp [hs,ha]

end Small

/-! ## Assembly -/

section Assembly
variable {Q L p x w ρ u}

/-- The free sum against the recorded expansion, by size: the empty terms cancel. -/
theorem decomp (hg : 1 ≤ L.block.g) (ht : 1 ≤ x.t) (hw : x.P.live w)
    (he : (recorded L p x w).countP List.isEmpty = 1) (T : D11.Signs L p x) :
    A2.freeSum Q L p x w ρ u T - AH.setE1 (expected Q L p x w ρ u T) =
      (∑ i : Fin (D11.records L p x w).length, famValue Q L p x w ρ u T {i} -
        AH.setE1 (connExpected Q L p x w ρ u T)) +
      (multiFree Q L p x w ρ u T - AH.setE1 (multiExpected Q L p x w ρ u T)) := by
  classical
  rw [freeSum_eq_families hg ht hw T,sum_finsets,expected_split,map_add,map_add]
  have hE : AH.setE1 (emptyExpected Q L p x w ρ u T) = famValue Q L p x w ρ u T ∅ := by
    rw [famValue_empty,emptyExpected_eq,he]
    split <;> simp
  rw [hE]
  unfold multiFree
  ring

/-- `FreeFactor` from the two open pieces at one instance. -/
theorem freeFactor_of (hg : 1 ≤ L.block.g) (ht : 1 ≤ x.t) (hw : x.P.live w)
    (he : (recorded L p x w).countP List.isEmpty = 1) (hR : ReadsNodup L p x w)
    (T : D11.Signs L p x) (hc : D11.signCost L p x T ≤ H p x)
    (hM : MultiRecovery Q L p x w ρ u T) : A2.FreeFactor Q L p x w ρ u T := by
  unfold A2.FreeFactor
  rw [decomp hg ht hw he T]
  exact add_mem (single_sub hw hR T hc) hM

/-- Tightness: given `ReadsNodup`, `MultiRecovery` is equivalent to `FreeFactor`, so `A2_2b`
asks for no more than `A2_2`. -/
theorem multiRecovery_iff (hg : 1 ≤ L.block.g) (ht : 1 ≤ x.t) (hw : x.P.live w)
    (he : (recorded L p x w).countP List.isEmpty = 1) (hR : ReadsNodup L p x w)
    (T : D11.Signs L p x) (hc : D11.signCost L p x T ≤ H p x) :
    MultiRecovery Q L p x w ρ u T ↔ A2.FreeFactor Q L p x w ρ u T := by
  refine ⟨freeFactor_of hg ht hw he hR T hc,fun hF => ?_⟩
  unfold A2.FreeFactor at hF
  rw [decomp hg ht hw he T] at hF
  unfold MultiRecovery
  have e : multiFree Q L p x w ρ u T - AH.setE1 (multiExpected Q L p x w ρ u T) =
      ((∑ i : Fin (D11.records L p x w).length, famValue Q L p x w ρ u T {i} -
        AH.setE1 (connExpected Q L p x w ρ u T)) +
      (multiFree Q L p x w ρ u T - AH.setE1 (multiExpected Q L p x w ρ u T))) -
      (∑ i : Fin (D11.records L p x w).length, famValue Q L p x w ρ u T {i} -
        AH.setE1 (connExpected Q L p x w ρ u T)) := by ring
  rw [e]
  exact sub_mem hF (single_sub hw hR T hc)

end Assembly

/-- The empty occurrence has multiplicity one at the selected design. -/
theorem empty_once {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (hx : OK (plan hd Q ε h).K ε p x) (w : Word d x.t)
    (hw : x.P.live w) : (recorded (plan hd Q ε h) p x w).countP List.isEmpty = 1 := by
  classical
  have hc := (CA1V2J.missing_proof hd Q ε h p x hx w (x.P.sdl_bareLive_of_live w hw)).1
  change (D8.placements (plan hd Q ε h) p x w).countP List.isEmpty = 1 at hc
  unfold recorded
  rw [List.countP_filter,← hc]
  apply List.countP_congr
  intro c _
  cases c with
  | nil => simp [D8.zGrade,D9.allRecorded]
  | cons I c => simp

/-- **Assembly.** The two open pieces give the frozen `A2_2`. -/
theorem a2_2_of_pieces (ha : A2_2a) (hb : A2_2b) : A2.A2_2 := by
  intro d m hd Q ε h p x hx w hw ρ u T hs hc hdis
  have hg : 1 ≤ (plan hd Q ε h).block.g := le_trans (by decide : 1 ≤ 6) (le_max_left _ _)
  have ht : 1 ≤ x.t := hx.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact freeFactor_of hg ht hw (empty_once hd Q ε h p x hx w hw) (ha hd Q ε h p x hx w hw) T hc
    (hb hd Q ε h p x hx w hw ρ u T hs hc hdis)

/-- With `A2_1` the two pieces give `PieceA2`. -/
theorem pieceA2_of_pieces (h₁ : A2.A2_1) (ha : A2_2a) (hb : A2_2b) : PieceA2 :=
  A2.selfFactor_of_pieces h₁ (a2_2_of_pieces ha hb)

#print axioms freeSum_eq_families
#print axioms ids_nodup
#print axioms empty_once
#print axioms freeFactor_of
#print axioms multiRecovery_iff
#print axioms a2_2_of_pieces
#print axioms pieceA2_of_pieces

end CritFPTAS.CA1V2J.P22.K.A22
end
