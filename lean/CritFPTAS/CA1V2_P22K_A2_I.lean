import CritFPTAS.CA1V2_P22K_I

/-!
# CA-1 v2, P22K-A2. Frozen second level of `PieceA2` (self factorization)

Target: `P22.K.PieceA2` of `CA1V2_P22K_I.lean` (plan: `reports/P22K-plan.md` §4,
second level: `reports/P22K-A2-plan.md`).

`selfSum` reads, at every issuing clock, the selected single-piece reports of the
actual word. The split separates the D10 issuance tests from the D8/D9 placement
combinatorics by an intermediate *free* sum, which has the same rows but takes at
each clock every record of the actual word whose issuing clock it is, with no code
and no test.

* `A2_1` (issuance completeness, `Issuance`): every record of the actual word with
  retained grade and nonzero specialized jet has a canonical single-piece code of
  length at most `cutL p.CQ x.n x.s` that hits at its issuing clock on every record
  trial (packets.md:44,102).
* `A2_2` (value-level factorization, `FreeFactor`): the free sum agrees with the
  recorded expansion `P22.expected` modulo the retained ideal. Its content is the
  factorization of each recorded occurrence into standalone records of the actual
  word, one per issuing clock, with distinct identifiers and negatives forming `T`,
  with the multiplicity of the joint histories of words.md:142.

`selfFactor_of_pieces : A2_1 → A2_2 → PieceA2` is proved here. It uses no other
piece. A free choice that is not issued is negligible: by `A2_1` either its jet
vanishes or its grade alone exceeds the remaining budget (`fold_extends`).
No piece is assumed inside a definition. Every hypothesis is named here.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A2
open Finset AH AH.N ReadoutAsm CA2 SC.Phi
open D10 (Trial Code)
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {d m : ℕ} (Q : Quadrature d m) (L : Plan d) (p : Par) (x : Instc d)
  (w : Word d x.t) (ρ : Fin x.t → Fin m) (u : Trace.Base L p x)

/-! ## Issuance of a record of the actual word -/

/-- The issuing clock: the time of the last required site. -/
def clock (r : D11.Record L p x) : ℕ :=
  D11.issuer x w (D11.required L p x w r.parts r.neg)

/-- The record alone fits in the retained grade. -/
def Retained (r : D11.Record L p x) : Prop :=
  D8.zGrade r.parts + D11.signCost L p x r.neg ≤ H p x

/-- Issued on the actual word: a canonical single-piece code within the request
cutoff that hits at the issuing clock, on every record trial. -/
def Issued (r : D11.Record L p x) : Prop :=
  ∃ s : Code d, D11.recordCode L p x w r = some s ∧ s.length ≤ cutL p.CQ x.n x.s ∧
    D11.canonical s ∧ D11.pieces s = [s] ∧
    ∀ (hn : clock L p x w r ≤ x.t) (b : Trial), trialKind b = .rcd →
      D11.hit L p x u.fixed (Reports.snap x w (clock L p x w r) hn s) b s = true

/-- A2.1 at one instance: every retained record with a nonzero specialized jet
is issued. -/
def Issuance : Prop :=
  ∀ r ∈ D11.records L p x w, Retained L p x r →
    AH.setE1 (piece Q L p x w ρ r.parts u.fixed) ≠ 0 → Issued L p x w u r

/-! ## The free sum: every record at its clock, with no code -/

/-- `selfReports` with every actual record whose issuing clock is this clock. -/
def freeReports (j : Fin x.t) (b : Trial) : List (RecordSum.Weight L p x) :=
  if trialKind b = .rcd then
    RecordSum.zeroChoice :: (((D11.records L p x w).filter fun r =>
        decide (clock L p x w r = D10.time j b)).map fun r =>
      RecordSum.fromReport Q L p x w ρ u j (w,r))
  else [RecordSum.zeroChoice]

def freeRows (j : Fin x.t) (b : Trial) : List (List (RecordSum.Weight L p x)) :=
  match P22.frame p x w j b with
  | none => []
  | some _ => [freeReports Q L p x w ρ u j b]

def freeTable (js : List (Fin x.t)) : List (List (RecordSum.Weight L p x)) :=
  js.flatMap fun j => (List.finRange (4+4)).flatMap (freeRows Q L p x w ρ u j)

/-- `selfSum` with the free rows. -/
def freeSum (T : D11.Signs L p x) : RPol :=
  ((D4.product (freeTable Q L p x w ρ u (List.finRange x.t).reverse)).map fun rs =>
    RecordSum.observe (RecordSum.keep L p x T) (RecordSum.merge rs)).sum

/-- A2.2 at one instance and one physical negative set. -/
def FreeFactor (T : D11.Signs L p x) : Prop :=
  freeSum Q L p x w ρ u T - AH.setE1 (expected Q L p x w ρ u T) ∈
    rd5i_I (H p x - D11.signCost L p x T)

/-! ## The two pieces at the selected design (binders of `PieceA2`) -/

/-- A2_1: issuance completeness of the actual records. -/
def A2_1 : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
    OK (plan hd Q ε h).K ε p x →
    ∀ w : Word d x.t, x.P.live w → ∀ (ρ : Fin x.t → Fin m) (u : Trace.Base (plan hd Q ε h) p x),
      Issuance Q (plan hd Q ε h) p x w ρ u

/-- A2_2: value-level factorization of the recorded expansion into free reports. -/
def A2_2 : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
    OK (plan hd Q ε h).K ε p x →
    ∀ w : Word d x.t, x.P.live w → ∀ (ρ : Fin x.t → Fin m) (u : Trace.Base (plan hd Q ε h) p x)
      (T : D11.Signs (plan hd Q ε h) p x),
      T ⊆ chosen (plan hd Q ε h) p x w univ →
      D11.signCost (plan hd Q ε h) p x T ≤ H p x →
      (T : Set (D7.SignAddr (plan hd Q ε h) p x)).Pairwise
        (fun i j => Disjoint (D11.pad x w i.val) (D11.pad x w j.val)) →
      FreeFactor Q (plan hd Q ε h) p x w ρ u T

/-! ## List lemmas -/

section Lists
variable {α β : Type}

private theorem forall₂_append {R : α → β → Prop} {a c : List α} {b e : List β}
    (h₁ : List.Forall₂ R a b) (h₂ : List.Forall₂ R c e) :
    List.Forall₂ R (a ++ c) (b ++ e) := by
  induction h₁ with
  | nil => simpa using h₂
  | cons h _ ih => exact List.Forall₂.cons h ih

private theorem forall₂_flatMap {γ : Type} {R : α → β → Prop} (l : List γ)
    (f : γ → List α) (g : γ → List β) (h : ∀ c ∈ l, List.Forall₂ R (f c) (g c)) :
    List.Forall₂ R (l.flatMap f) (l.flatMap g) := by
  induction l with
  | nil => exact List.Forall₂.nil
  | cons c l ih =>
    rw [List.flatMap_cons,List.flatMap_cons]
    exact forall₂_append (h c List.mem_cons_self)
      (ih fun c' hc => h c' (List.mem_cons_of_mem _ hc))

private theorem filter_or_perm (R : List α) (p q : α → Bool)
    (h : ∀ a ∈ R, ¬ (p a = true ∧ q a = true)) :
    (R.filter fun a => p a || q a).Perm (R.filter p ++ R.filter q) := by
  induction R with
  | nil => simp
  | cons a R ih =>
    have ih' := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    have ha := h a List.mem_cons_self
    cases hp : p a <;> cases hq : q a
    · simpa [List.filter_cons,hp,hq] using ih'
    · simp only [List.filter_cons,hp,hq,Bool.false_or,Bool.false_eq_true,if_true,if_false]
      exact (List.Perm.cons a ih').trans List.perm_middle.symm
    · simp only [List.filter_cons,hp,hq,Bool.or_false,Bool.false_eq_true,if_true,if_false,
        List.cons_append]
      exact List.Perm.cons a ih'
    · exact absurd ⟨hp,hq⟩ ha

private theorem flatMap_filter_perm {κ : Type} (ks : List κ) (hks : ks.Nodup) (R : List α)
    (q : κ → α → Prop) [∀ k a, Decidable (q k a)]
    (hu : ∀ a ∈ R, ∀ k ∈ ks, ∀ k' ∈ ks, q k a → q k' a → k = k') :
    (ks.flatMap fun k => R.filter fun a => decide (q k a)).Perm
      (R.filter fun a => decide (∃ k ∈ ks, q k a)) := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    obtain ⟨hk,hks'⟩ := List.nodup_cons.mp hks
    have ih' := ih hks' fun a ha k₁ h₁ k₂ h₂ =>
      hu a ha k₁ (List.mem_cons_of_mem _ h₁) k₂ (List.mem_cons_of_mem _ h₂)
    rw [List.flatMap_cons]
    refine (List.Perm.append_left _ ih').trans ?_
    have e : (R.filter fun a => decide (∃ k' ∈ k :: ks, q k' a)) =
        R.filter fun a => decide (q k a) || decide (∃ k' ∈ ks, q k' a) := by
      apply List.filter_congr
      intro a _
      simp only [List.mem_cons,exists_eq_or_imp,Bool.decide_or]
    rw [e]
    refine (filter_or_perm R _ _ ?_).symm
    rintro a ha ⟨h₁,h₂⟩
    obtain ⟨k',hk',hq'⟩ := of_decide_eq_true h₂
    have := hu a ha k List.mem_cons_self k' (List.mem_cons_of_mem _ hk') (of_decide_eq_true h₁) hq'
    subst this
    exact hk hk'

private theorem filter_split (R : List α) (c p : α → Prop) [DecidablePred c] [DecidablePred p]
    (h : ∀ a ∈ R, p a → c a) :
    (R.filter fun a => decide (c a)).Perm
      ((R.filter fun a => decide (p a)) ++ R.filter fun a => decide (c a ∧ ¬ p a)) := by
  have e : (R.filter fun a => decide (c a)) =
      R.filter fun a => decide (p a) || decide (c a ∧ ¬ p a) := by
    apply List.filter_congr
    intro a ha
    by_cases hp : p a <;> simp [hp,h a ha]
  rw [e]
  apply filter_or_perm
  rintro a _ ⟨h₁,h₂⟩
  exact (of_decide_eq_true h₂).2 (of_decide_eq_true h₁)

private theorem sum_sub_sum {γ : Type} (l : List γ) (f g : γ → RPol) :
    (l.map f).sum - (l.map g).sum = (l.map fun a => f a - g a).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [← ih]
    ring

end Lists

/-! ## Negligible extra choices in a fold -/

section Fold
variable {L p x}

/-- An extra choice is negligible for `T` when its value is already in the
retained ideal whenever its negatives lie in `T`. -/
def Negligible (T : D11.Signs L p x) (e : RecordSum.Weight L p x) : Prop :=
  (∀ a ∈ e.neg, a ∈ T) → e.value ∈ rd5i_I (H p x - D11.signCost L p x T)

/-- The second row is the first row plus negligible choices. -/
def Extends (T : D11.Signs L p x) (A B : List (RecordSum.Weight L p x)) : Prop :=
  ∃ E : List (RecordSum.Weight L p x), B.Perm (A ++ E) ∧ ∀ e ∈ E, Negligible T e

theorem fold_keep_zero (T : D11.Signs L p x) (ls : List (List (RecordSum.Weight L p x)))
    (ids : Multiset (D7.Identifier L p x)) (neg : List (D7.SignAddr L p x))
    (hn : ¬ ∀ a ∈ neg, a ∈ T) :
    RecordSum.fold ls (RecordSum.keep L p x T) ids neg = 0 := by
  classical
  rw [RecordSum.fold_eq]
  apply List.sum_eq_zero
  intro z hz
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp hz
  have hc : ¬ ((ids + (RecordSum.merge l).ids).Nodup ∧
      (neg ++ (RecordSum.merge l).neg).toFinset = T) := by
    rintro ⟨_,he⟩
    apply hn
    intro a ha
    rw [← he]
    exact List.mem_toFinset.mpr (List.mem_append_left _ ha)
  simp only [RecordSum.keep]
  rw [if_neg hc,mul_zero]

theorem fold_extends (T : D11.Signs L p x) {As Bs : List (List (RecordSum.Weight L p x))}
    (h : List.Forall₂ (Extends T) As Bs) :
    ∀ ids neg, RecordSum.fold Bs (RecordSum.keep L p x T) ids neg -
      RecordSum.fold As (RecordSum.keep L p x T) ids neg ∈
        rd5i_I (H p x - D11.signCost L p x T) := by
  induction h with
  | nil =>
    intro ids neg
    simp [RecordSum.fold]
  | @cons A B As Bs hAB _ ih =>
    intro ids neg
    obtain ⟨E,hp,hE⟩ := hAB
    let I := rd5i_I (H p x - D11.signCost L p x T)
    let CB := RecordSum.fold Bs (RecordSum.keep L p x T)
    let CA := RecordSum.fold As (RecordSum.keep L p x T)
    change RecordSum.push B CB ids neg - RecordSum.push A CA ids neg ∈ I
    have hB : RecordSum.push B CB ids neg =
        RecordSum.push A CB ids neg + RecordSum.push E CB ids neg := by
      unfold RecordSum.push
      rw [(hp.map _).sum_eq,List.map_append,List.sum_append]
    have hdiff : RecordSum.push A CB ids neg - RecordSum.push A CA ids neg =
        (A.map fun a => a.value *
          (CB (ids + a.ids) (neg ++ a.neg) - CA (ids + a.ids) (neg ++ a.neg))).sum := by
      unfold RecordSum.push RecordSum.observe
      rw [sum_sub_sum]
      apply congrArg List.sum
      apply List.map_congr_left
      intro a _
      ring
    rw [hB,add_sub_right_comm,hdiff]
    refine add_mem (list_sum_mem ?_) (list_sum_mem ?_)
    · intro z hz
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hz
      exact I.mul_mem_left _ (ih _ _)
    · intro z hz
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hz
      unfold RecordSum.observe
      by_cases hn : ∀ b ∈ e.neg, b ∈ T
      · exact I.mul_mem_right _ (hE e he hn)
      · have h0 : CB (ids + e.ids) (neg ++ e.neg) = 0 :=
          fold_keep_zero T Bs _ _ fun hall => hn fun b hb => hall b (List.mem_append_right _ hb)
        show e.value * CB (ids + e.ids) (neg ++ e.neg) ∈ I
        rw [h0,mul_zero]
        exact zero_mem _

end Fold

/-! ## Row comparison -/

section Rows
variable {Q L p x w ρ u}

theorem snap_congr {n n' : ℕ} (e : n = n') (h : n ≤ x.t) (h' : n' ≤ x.t) (s : Code d) :
    Reports.snap x w n h s = Reports.snap x w n' h' s := by
  subst e
  rfl

theorem label_inj {a b : P22.Label p x} (h : List.ofFn a.2 = List.ofFn b.2) : a = b := by
  obtain ⟨⟨i,hi⟩,f⟩ := a
  obtain ⟨⟨j,hj⟩,g⟩ := b
  have hl : i = j := by simpa using congrArg List.length h
  subst hl
  have hfg : f = g := List.ofFn_injective h
  subst hfg
  rfl

theorem match_data {g : D11.Context x} {s : Code d} {r : D11.Record L p x}
    (h : D11.matchesReport L p x w g s r) :
    clock L p x w r = g.clock ∧ D11.recordCode L p x w r = some s := by
  dsimp only [D11.matchesReport] at h
  exact ⟨h.1,h.2.2.2.2⟩

variable (Q L p x w ρ u) in
/-- The selection test of the label `a` at clock `n`. -/
def Sel (n : ℕ) (hn : n ≤ x.t) (b : Trial) (a : P22.Label p x) : Prop :=
  D11.hit L p x u.fixed (Reports.snap x w n hn (List.ofFn a.2)) b (List.ofFn a.2) = true ∧
    D11.canonical (List.ofFn a.2) ∧ D11.pieces (List.ofFn a.2) = [List.ofFn a.2]

variable (Q L p x w ρ u) in
/-- The label `a` selects the actual record `r` at clock `n`. -/
def Hits (n : ℕ) (hn : n ≤ x.t) (b : Trial) (a : P22.Label p x) (r : D11.Record L p x) : Prop :=
  Sel L p x w u n hn b a ∧
    D11.matchesReport L p x w (Reports.snap x w n hn (List.ofFn a.2)) (List.ofFn a.2) r

theorem free_value (hw : x.P.live w) (j : Fin x.t) (r : D11.Record L p x) :
    (RecordSum.fromReport Q L p x w ρ u j (w,r)).value =
      AH.setE1 (piece Q L p x w ρ r.parts u.fixed) *
        MvPolynomial.C (Dictionary.verdict L p x w w r) := by
  have hρ : (fun i => D11.byKey x w ρ j (depKey x.P w i)) = ρ :=
    funext fun i => Dictionary.byKey_depKey x w hw ρ j i
  unfold RecordSum.fromReport Dictionary.pay
  dsimp only
  rw [hρ]

/-- A free choice that is not selected is negligible, by issuance completeness. -/
theorem unselected_negligible (hd : 2 ≤ d) (hg : 1 ≤ L.block.g) (hw : x.P.live w)
    (hI : Issuance Q L p x w ρ u) (T : D11.Signs L p x) (hc : D11.signCost L p x T ≤ H p x)
    (j : Fin x.t) (b : Trial) (hb : trialKind b = .rcd)
    (r : D11.Record L p x) (hr : r ∈ D11.records L p x w)
    (hcl : clock L p x w r = D10.time j b)
    (hns : ¬ ∃ a ∈ (univ : Finset (P22.Label p x)).toList,
      Hits L p x w u (D10.time j b) (Reports.time_le x j b) b a r) :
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
      unfold Hits Sel
      rw [has]
      obtain ⟨hi,hm⟩ := Contour.record_mem p x L w hd hg hw s s
        (by rw [hpc]; exact List.mem_singleton_self _) r hr hcode
      have e := snap_congr (w := w)
        (show D11.issuer x w (D11.required L p x w r.parts r.neg) = D10.time j b from hcl)
        hi (Reports.time_le x j b) s
      refine ⟨⟨?_,hcan,hpc⟩,?_⟩
      · rw [← e]
        exact hhit hi b hb
      · have hm' : D11.matchesReport L p x w
            (Reports.snap x w (D11.issuer x w (D11.required L p x w r.parts r.neg)) hi s) s r :=
          of_decide_eq_true (List.mem_filter.mp hm).2
        rw [e] at hm'
        exact hm'
  · have hlt : H p x < D8.zGrade r.parts + D11.signCost L p x r.neg := lt_of_not_ge hret
    have hcost : D11.signCost L p x r.neg ≤ D11.signCost L p x T :=
      sum_le_sum_of_subset hsub
    apply Ideal.mul_mem_right
    apply rd5i_setE1_mem_I
    apply rd5i_mem_I.mpr
    intro μ hμ
    rw [parts_grade Q L p x w ρ u.fixed r.parts μ hμ]
    omega

/-- The record row of the actual word against the free row. -/
theorem rcd_extends (hd : 2 ≤ d) (hg : 1 ≤ L.block.g) (hw : x.P.live w)
    (hI : Issuance Q L p x w ρ u) (T : D11.Signs L p x) (hc : D11.signCost L p x T ≤ H p x)
    (j : Fin x.t) (b : Trial) (hb : trialKind b = .rcd) :
    Extends T
      (selfReports Q L p x w ρ u j b fun a =>
        Reports.snap x w (D10.time j b) (Reports.time_le x j b) (List.ofFn a.2))
      (freeReports Q L p x w ρ u j b) := by
  classical
  let n := D10.time j b
  let hn := Reports.time_le x j b
  let R := D11.records L p x w
  let gr : D11.Record L p x → RecordSum.Weight L p x :=
    fun r => RecordSum.fromReport Q L p x w ρ u j (w,r)
  let ks := (univ : Finset (P22.Label p x)).toList
  let q := Hits L p x w u n hn b
  let P : D11.Record L p x → Prop := fun r => ∃ a ∈ ks, q a r
  let C : D11.Record L p x → Prop := fun r => clock L p x w r = n
  -- the selected part of the record row, by label
  have hrow : ∀ a : P22.Label p x,
      (selfSelected L p x w u (Reports.snap x w n hn (List.ofFn a.2)) b (List.ofFn a.2)).map
        (RecordSum.fromReport Q L p x w ρ u j) =
      (R.filter fun r => decide (q a r)).map gr := by
    intro a
    unfold selfSelected selfRealized D11.matching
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
  have hself : selfReports Q L p x w ρ u j b
      (fun a => Reports.snap x w n hn (List.ofFn a.2)) =
      RecordSum.zeroChoice :: (ks.flatMap fun a => R.filter fun r => decide (q a r)).map gr := by
    unfold selfReports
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
    have e₁ := (match_data h.2).2
    have e₂ := (match_data h'.2).2
    exact label_inj (Option.some.inj (e₁.symm.trans e₂))
  have hperm := flatMap_filter_perm ks (nodup_toList _) R q hu
  have eP : (R.filter fun a => decide (∃ k ∈ ks, q k a)) = R.filter fun r => decide (P r) :=
    List.filter_congr fun r _ => decide_eq_decide.mpr Iff.rfl
  rw [eP] at hperm
  have hPC : ∀ r ∈ R, P r → C r := by
    rintro r _ ⟨a,_,h⟩
    exact (match_data h.2).1
  have hsplit := filter_split R C P hPC
  refine ⟨(R.filter fun r => decide (C r ∧ ¬ P r)).map gr,?_,?_⟩
  · rw [hself,hfree,List.cons_append,← List.map_append]
    refine List.Perm.cons _ ((hsplit.map gr).trans ?_)
    simp only [List.map_append]
    exact List.Perm.append_right _ (hperm.map gr).symm
  · intro e he
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
    obtain ⟨hrR,hrc⟩ := List.mem_filter.mp hr
    obtain ⟨hC,hP⟩ := of_decide_eq_true hrc
    exact unselected_negligible hd hg hw hI T hc j b hb r hrR hC hP

end Rows

/-! ## Assembly -/

section Assembly
variable {Q L p x w ρ u}

/-- Under issuance completeness the free sum and the self sum agree modulo the
retained ideal. -/
theorem free_sub_self (hd : 2 ≤ d) (hg : 1 ≤ L.block.g) (hw : x.P.live w)
    (hI : Issuance Q L p x w ρ u) (T : D11.Signs L p x) (hc : D11.signCost L p x T ≤ H p x) :
    freeSum Q L p x w ρ u T - selfSum Q L p x w ρ u T ∈
      rd5i_I (H p x - D11.signCost L p x T) := by
  have htab : List.Forall₂ (Extends T) (selfTable Q L p x w ρ u (List.finRange x.t).reverse)
      (freeTable Q L p x w ρ u (List.finRange x.t).reverse) := by
    unfold selfTable freeTable
    apply forall₂_flatMap
    intro j _
    apply forall₂_flatMap
    intro b _
    unfold selfRows freeRows
    cases hf : P22.frame p x w j b with
    | none => exact List.Forall₂.nil
    | some z =>
      obtain ⟨v,G⟩ := z
      refine List.Forall₂.cons ?_ List.Forall₂.nil
      have hG : G = fun a => Reports.snap x w _ (Reports.time_le x j b) (List.ofFn a.2) :=
        funext fun a => (Reports.frame_report p x w hw j b hf a).2
      subst hG
      by_cases hb : trialKind b = .rcd
      · exact rcd_extends hd hg hw hI T hc j b hb
      · refine ⟨[],?_,by simp⟩
        simp [selfReports,freeReports,hb]
  have hdiff := fold_extends T htab 0 []
  rw [RecordSum.fold_initial,RecordSum.fold_initial] at hdiff
  exact hdiff

/-- `PieceA2` at one instance from the two pieces. -/
theorem selfFactor_of (hd : 2 ≤ d) (hg : 1 ≤ L.block.g) (hw : x.P.live w)
    (hI : Issuance Q L p x w ρ u) (T : D11.Signs L p x) (hc : D11.signCost L p x T ≤ H p x)
    (hF : FreeFactor Q L p x w ρ u T) : SelfFactor Q L p x w ρ u T := by
  have hdiff := free_sub_self hd hg hw hI T hc
  unfold FreeFactor at hF
  unfold SelfFactor
  have he : selfSum Q L p x w ρ u T - AH.setE1 (expected Q L p x w ρ u T) =
      (freeSum Q L p x w ρ u T - AH.setE1 (expected Q L p x w ρ u T)) -
        (freeSum Q L p x w ρ u T - selfSum Q L p x w ρ u T) := by ring
  rw [he]
  exact sub_mem hF hdiff

/-- Tightness: under issuance completeness the free factorization is equivalent
to `SelfFactor`, so `A2_2` asks for no more than `PieceA2`. -/
theorem freeFactor_iff (hd : 2 ≤ d) (hg : 1 ≤ L.block.g) (hw : x.P.live w)
    (hI : Issuance Q L p x w ρ u) (T : D11.Signs L p x) (hc : D11.signCost L p x T ≤ H p x) :
    FreeFactor Q L p x w ρ u T ↔ SelfFactor Q L p x w ρ u T := by
  refine ⟨selfFactor_of hd hg hw hI T hc,fun hS => ?_⟩
  have hdiff := free_sub_self hd hg hw hI T hc
  unfold SelfFactor at hS
  unfold FreeFactor
  have he : freeSum Q L p x w ρ u T - AH.setE1 (expected Q L p x w ρ u T) =
      (freeSum Q L p x w ρ u T - selfSum Q L p x w ρ u T) +
        (selfSum Q L p x w ρ u T - AH.setE1 (expected Q L p x w ρ u T)) := by ring
  rw [he]
  exact add_mem hdiff hS

end Assembly

/-- **Assembly.** Issuance completeness and the free factorization give `PieceA2`. -/
theorem selfFactor_of_pieces (h₁ : A2_1) (h₂ : A2_2) : PieceA2 := by
  intro d m hd Q ε h p x hx w hw ρ u T hs hc hdis
  have hg : 1 ≤ (plan hd Q ε h).block.g := le_trans (by decide : 1 ≤ 6) (le_max_left _ _)
  exact selfFactor_of hd hg hw (h₁ hd Q ε h p x hx w hw ρ u) T hc
    (h₂ hd Q ε h p x hx w hw ρ u T hs hc hdis)

#print axioms fold_extends
#print axioms rcd_extends
#print axioms free_sub_self
#print axioms selfFactor_of
#print axioms freeFactor_iff
#print axioms selfFactor_of_pieces

end CritFPTAS.CA1V2J.P22.K.A2
end
