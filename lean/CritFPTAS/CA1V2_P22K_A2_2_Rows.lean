import CritFPTAS.CA1V2_P22K_A2_I

/-!
# CA-1 v2, P22K-A2_2. Row expansion of a schedule table

Generic algebra for `P22.K.A2.A2_2` (`reports/P22K-A2-plan.md` §4). A table whose rows are
either the default row `[zeroChoice]` or `zeroChoice` followed by the records of one clock
(each clock at most once) folds to a sum over index sets of records with distinct clocks.
The test may read the negative list only through its set.

* `fold_rows`: the expansion, for an arbitrary set test and accumulated state.
* `fam_cons`: the index sets with distinct clocks, one clock at a time.

Reused: `RecordSum.{fold, push, observe, zeroChoice, Weight}`; Mathlib `Finset.sum_union`,
`Finset.sum_biUnion`, `Finset.sum_image`, `List.sum_toFinset`.
Negative search: no expansion of `RecordSum.fold` into index sets existed
(`grep 'fold' CA1V2_P22*.lean`: only `fold_eq`, `fold_initial`, `fold_extends`).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A22
open Finset AH AH.N ReadoutAsm CA2 SC.Phi
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

section Rows
variable {d : ℕ} {L : Plan d} {p : Par} {x : Instc d}
variable {α : Type} (R : List α) (clk : α → ℕ)

/-- A row of a table: the default row, or the record row of one clock. -/
def rowOf : Option (ℕ × (α → RecordSum.Weight L p x)) → List (RecordSum.Weight L p x)
  | none => [RecordSum.zeroChoice]
  | some (n,g) => RecordSum.zeroChoice :: (R.filter fun a => decide (clk a = n)).map g

/-- The clocks of the record rows. -/
def clocks (specs : List (Option (ℕ × (α → RecordSum.Weight L p x)))) : List ℕ :=
  specs.filterMap (Option.map Prod.fst)

open Classical in
/-- Index sets of records with distinct clocks, all among `ns`. -/
def fam (ns : List ℕ) : Finset (Finset (Fin R.length)) :=
  univ.filter fun S => (∀ i ∈ S, clk (R.get i) ∈ ns) ∧ Set.InjOn (fun i => clk (R.get i)) S

open Classical in
/-- The indices of the records of clock `n`. -/
def atClock (n : ℕ) : Finset (Fin R.length) :=
  univ.filter fun i => clk (R.get i) = n

theorem fam_nil : fam R clk [] = {∅} := by
  classical
  ext S
  simp only [fam,mem_filter,mem_univ,true_and,List.not_mem_nil,mem_singleton]
  constructor
  · rintro ⟨h,_⟩
    exact eq_empty_of_forall_notMem fun i hi => h i hi
  · rintro rfl
    simp

theorem mem_fam {ns : List ℕ} {S : Finset (Fin R.length)} :
    S ∈ fam R clk ns ↔
      (∀ i ∈ S, clk (R.get i) ∈ ns) ∧ Set.InjOn (fun i => clk (R.get i)) S := by
  classical
  simp [fam]

theorem fam_cons {n : ℕ} {ns : List ℕ} (hn : n ∉ ns) :
    fam R clk (n :: ns) = fam R clk ns ∪
      (atClock R clk n).biUnion fun i => (fam R clk ns).image (insert i) := by
  classical
  ext S
  simp only [mem_union,mem_biUnion,mem_image,mem_fam,atClock,mem_filter,mem_univ,true_and,
    List.mem_cons]
  constructor
  · rintro ⟨hc,hi⟩
    by_cases h : ∃ i ∈ S, clk (R.get i) = n
    · obtain ⟨i,hiS,hin⟩ := h
      refine Or.inr ⟨i,hin,S.erase i,⟨?_,hi.mono (by simp)⟩,insert_erase hiS⟩
      intro k hk
      obtain ⟨hki,hkS⟩ := mem_erase.mp hk
      rcases hc k hkS with h|h
      · exact absurd (hi hkS hiS (h.trans hin.symm)) hki
      · exact h
    · simp only [not_exists,not_and] at h
      exact Or.inl ⟨fun k hk => (hc k hk).resolve_left (h k hk),hi⟩
  · rintro (⟨hc,hi⟩|⟨i,hin,S',⟨hc,hi⟩,rfl⟩)
    · exact ⟨fun k hk => Or.inr (hc k hk),hi⟩
    · refine ⟨?_,?_⟩
      · intro k hk
        rcases mem_insert.mp hk with rfl|hk
        · exact Or.inl hin
        · exact Or.inr (hc k hk)
      · intro a ha b hb he
        simp only [coe_insert,Set.mem_insert_iff,mem_coe] at ha hb he
        rcases ha with rfl|ha <;> rcases hb with rfl|hb
        · rfl
        · have hb' := hc b hb
          rw [← he,hin] at hb'
          exact absurd hb' hn
        · have ha' := hc a ha
          rw [he,hin] at ha'
          exact absurd ha' hn
        · exact hi ha hb he

theorem not_mem_of_fam {n : ℕ} {ns : List ℕ} (hn : n ∉ ns) {i : Fin R.length}
    (hi : i ∈ atClock R clk n) {S : Finset (Fin R.length)} (hS : S ∈ fam R clk ns) : i ∉ S := by
  classical
  intro h
  have := ((mem_fam R clk).mp hS).1 i h
  rw [(mem_filter.mp hi).2] at this
  exact hn this

/-- One clock at a time. -/
theorem sum_fam_cons {n : ℕ} {ns : List ℕ} (hn : n ∉ ns) {M : Type} [AddCommMonoid M]
    (F : Finset (Fin R.length) → M) :
    ∑ S ∈ fam R clk (n :: ns), F S = ∑ S ∈ fam R clk ns, F S +
      ∑ i ∈ atClock R clk n, ∑ S ∈ fam R clk ns, F (insert i S) := by
  classical
  rw [fam_cons R clk hn,sum_union,sum_biUnion]
  · congr 1
    refine sum_congr rfl fun i hi => ?_
    rw [sum_image]
    intro S hS S' hS' he
    have h₁ := not_mem_of_fam R clk hn hi hS
    have h₂ := not_mem_of_fam R clk hn hi hS'
    simpa [h₁,h₂] using congrArg (fun A => A.erase i) he
  · intro i hi j hj hij
    refine disjoint_left.mpr fun S h₁ h₂ => ?_
    obtain ⟨A,hA,rfl⟩ := mem_image.mp h₁
    obtain ⟨B,hB,he⟩ := mem_image.mp h₂
    have hjA : j ∈ insert i A := he ▸ mem_insert_self j B
    rcases mem_insert.mp hjA with h|h
    · exact hij h.symm
    · exact not_mem_of_fam R clk hn hj hA h
  · refine disjoint_left.mpr fun S h₁ h₂ => ?_
    obtain ⟨i,hi,A,hA,rfl⟩ := by simpa only [mem_biUnion,mem_image] using h₂
    have := ((mem_fam R clk).mp h₁).1 i (mem_insert_self i A)
    rw [(mem_filter.mp hi).2] at this
    exact hn this

/-- A list sum over the records of one clock, as a sum over their indices. -/
theorem sum_filter_eq {M : Type} [AddCommMonoid M] (n : ℕ) (h : α → M) :
    ((R.filter fun a => decide (clk a = n)).map h).sum =
      ∑ i ∈ atClock R clk n, h (R.get i) := by
  classical
  have e : R.filter (fun a => decide (clk a = n)) =
      ((List.finRange R.length).filter fun i => decide (clk (R.get i) = n)).map R.get := by
    conv_lhs => rw [← List.map_get_finRange R]
    rw [List.filter_map]
    rfl
  rw [e,List.map_map]
  have hn : ((List.finRange R.length).filter fun i => decide (clk (R.get i) = n)).Nodup :=
    (List.nodup_finRange _).filter _
  rw [← List.sum_toFinset _ hn]
  apply sum_congr _ (fun _ _ => rfl)
  ext i
  simp [atClock]

/-- **Row expansion.** -/
theorem fold_rows (val : α → RPol) (I : α → Multiset (D7.Identifier L p x))
    (N : α → Finset (D7.SignAddr L p x))
    (κ : Multiset (D7.Identifier L p x) → Finset (D7.SignAddr L p x) → RPol)
    (specs : List (Option (ℕ × (α → RecordSum.Weight L p x))))
    (hg : ∀ s ∈ specs, ∀ n g, s = some (n,g) → ∀ a,
      (g a).value = val a ∧ (g a).ids = I a ∧ (g a).neg.toFinset = N a)
    (hn : (clocks specs).Nodup) (ids : Multiset (D7.Identifier L p x))
    (neg : List (D7.SignAddr L p x)) :
    RecordSum.fold (specs.map (rowOf R clk)) (fun ids neg => κ ids neg.toFinset) ids neg =
      ∑ S ∈ fam R clk (clocks specs), (∏ i ∈ S, val (R.get i)) *
        κ (ids + ∑ i ∈ S, I (R.get i)) (neg.toFinset ∪ S.biUnion fun i => N (R.get i)) := by
  classical
  induction specs generalizing ids neg with
  | nil =>
    simp [RecordSum.fold,clocks,fam_nil]
  | cons s specs ih =>
    have hg' : ∀ s ∈ specs, ∀ n g, s = some (n,g) → ∀ a,
        (g a).value = val a ∧ (g a).ids = I a ∧ (g a).neg.toFinset = N a :=
      fun s hs => hg s (List.mem_cons_of_mem _ hs)
    cases s with
    | none =>
      have hc : clocks (none :: specs) = clocks specs := by simp [clocks]
      rw [hc] at hn ⊢
      change RecordSum.push [RecordSum.zeroChoice] (RecordSum.fold (specs.map (rowOf R clk))
        (fun ids neg => κ ids neg.toFinset)) ids neg = _
      rw [← ih hg' hn ids neg]
      simp [RecordSum.push,RecordSum.observe,RecordSum.zeroChoice]
    | some z =>
      obtain ⟨n,g⟩ := z
      have hc : clocks (some (n,g) :: specs) = n :: clocks specs := by simp [clocks]
      rw [hc] at hn ⊢
      obtain ⟨hnn,hn'⟩ := List.nodup_cons.mp hn
      have hga := hg _ List.mem_cons_self n g rfl
      change RecordSum.push (RecordSum.zeroChoice :: (R.filter fun a => decide (clk a = n)).map g)
        (RecordSum.fold (specs.map (rowOf R clk)) (fun ids neg => κ ids neg.toFinset)) ids neg = _
      rw [sum_fam_cons R clk hnn]
      unfold RecordSum.push
      rw [List.map_cons,List.sum_cons,List.map_map]
      congr 1
      · simp only [RecordSum.observe,RecordSum.zeroChoice,one_mul,add_zero,List.append_nil]
        exact ih hg' hn' ids neg
      · rw [sum_filter_eq R clk n]
        refine sum_congr rfl fun i hi => ?_
        simp only [Function.comp_apply,RecordSum.observe]
        rw [ih hg' hn' _ _,mul_sum]
        refine sum_congr rfl fun S hS => ?_
        have hiS := not_mem_of_fam R clk hnn hi hS
        obtain ⟨hv,hI,hN⟩ := hga (R.get i)
        rw [prod_insert hiS,sum_insert hiS,biUnion_insert,hv,hI,List.toFinset_append,hN,
          ← mul_assoc,add_assoc,union_assoc]

end Rows

end CritFPTAS.CA1V2J.P22.K.A22
end
