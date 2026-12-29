import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P21_alt_agy_Setup

/-!
# CA-1 v2, P21 (altAgy). Single-name peeling reduction

Eliminate one unhit numerical name at a time from the catalog of
grade-bounded placements. This reduces `Exchange D₀ (jetSum D₀) (middle D₀ A₀)`
to constructing a bijection `SingleCut n` for each individual `n : Name L₀ p x`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P21.altAgy
open Finset MeasureTheory AH AH.N ReadoutAsm CA2 SC.Phi P21
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option linter.unusedSectionVars false

section Helpers
variable {α β : Type}

private lemma sum_by_index [AddCommMonoid β] (l : List α) (f : α → β) :
    (l.map f).sum = ∑ i : Fin l.length, f (l.get i) := by
  rw [← List.sum_ofFn]
  exact congrArg List.sum (List.ofFn_getElem_eq_map l f).symm

private lemma sum_by_filter (l : List α) (P : α → Prop) [DecidablePred P] (f : α → ℂ) :
    ((l.filter (fun c => decide (P c))).map f).sum =
      ∑ i : Fin l.length, if P (l.get i) then f (l.get i) else 0 := by
  rw [← sum_by_index l (fun c => if P c then f c else 0)]
  induction l with
  | nil => simp
  | cons a l ih => by_cases h : P a <;> simp [h, ih]

variable {N : Type} [DecidableEq N] (B : N → Type)

private def memPiEquiv (F : Finset N) : (∀ i : ↥F, B i.val) ≃ (∀ n ∈ F, B n) where
  toFun f i hi := f ⟨i, hi⟩
  invFun f i := f i i.property
  left_inv _ := rfl
  right_inv _ := rfl

private def insertPiEquiv {F : Finset N} {n : N} (hn : n ∉ F) :
    (∀ i : ↥(insert n F), B i.val) ≃ B n × (∀ i : ↥F, B i.val) :=
  ((memPiEquiv B _).trans (Finset.insertPiProdEquiv B hn)).trans
    (Equiv.prodCongr (Equiv.refl _) (memPiEquiv B F).symm)

private lemma prod_insert_pi {M : Type} [CommMonoid M] {F : Finset N} {n : N}
    (hn : n ∉ F) (f : ∀ n, B n → M) (j : ∀ i : ↥(insert n F), B i.val) :
    (∏ i : ↥(insert n F), f i.val (j i)) =
      f n (insertPiEquiv B hn j).1 * ∏ i : ↥F, f i.val ((insertPiEquiv B hn j).2 i) := by
  let a : ↥(insert n F) := ⟨n, mem_insert_self ..⟩
  rw [← mul_prod_erase _ _ (mem_univ a)]
  refine congrArg (f n (j a) * ·) ?_
  symm
  refine prod_bij (fun i _ => ⟨i.val, mem_insert_of_mem i.property⟩) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i _
    refine mem_erase.mpr ⟨?_, mem_univ _⟩
    intro h
    have he : i.val = n := congrArg Subtype.val h
    exact hn (he ▸ i.property)
  · intro i _ j _ h
    exact Subtype.ext (congrArg (fun k : ↥(insert n F) => k.val) h)
  · intro i hi
    have hne : i.val ≠ n := fun h => (mem_erase.mp hi).1 (Subtype.ext h)
    exact ⟨⟨i.val, mem_of_mem_insert_of_ne i.property hne⟩, mem_univ _, rfl⟩

end Helpers

variable {d m : ℕ} (Q : Quadrature d m) (L : Plan d) (p : Par) (x : Instc d)
  (w : Word d x.t) (ρ : Fin x.t → Fin m) (b : ℕ)

/-- Graded scalar factor: original degree, cost grade, and hidden-variable function. -/
abbrev GTerm (α : Type) := Multiplicative A3 × Multiplicative ℕ × (α → ℂ)

def GTerm.mk' {α : Type} (a : A3) (k : ℕ) (f : α → ℂ) : GTerm α :=
  (Multiplicative.ofAdd a, Multiplicative.ofAdd k, f)

def GTerm.grade {α : Type} (y : GTerm α) : A3 := y.1.toAdd
def GTerm.cost {α : Type} (y : GTerm α) : ℕ := y.2.1.toAdd
def GTerm.val {α : Type} (y : GTerm α) : α → ℂ := y.2.2

def GTerm.CutTest {α : Type} (h : ℕ) (f : GTerm α → ℂ) : Prop :=
  ∀ y, h < y.cost ∨ y.val = 0 → f y = 0

lemma GTerm.CutTest.mul {α : Type} {h : ℕ} {f : GTerm α → ℂ}
    (hf : GTerm.CutTest h f) (z : GTerm α) : GTerm.CutTest h (fun y => f (y * z)) := by
  intro y hy
  apply hf
  rcases hy with hy | hy
  · exact Or.inl (lt_of_lt_of_le hy (Nat.le_add_right y.cost z.cost))
  · exact Or.inr (show y.val * z.val = 0 by rw [hy, zero_mul])

abbrev Cfg (x : Instc d) := List (Part d x.t)

def cfgTerm (c : Cfg x) : GTerm (Ω L p x) :=
  GTerm.mk' (D8.uGrade c) (D8.zGrade c) fun η =>
    response Q L p x w ρ b (retained c) η * unhitValue Q L p x w ρ (removed c) η

def recTerm (c : Cfg x) : GTerm (Ω L p x) :=
  GTerm.mk' (D8.uGrade c) (D8.zGrade c) (response Q L p x w ρ b c)

abbrev FibIdx (n : Name L p x) := Fin (fiber L p x n).length

def fibAtom (n : Name L p x) (i : FibIdx L p x n) : GTerm (Ω L p x) :=
  let I := (fiber L p x n).get i
  GTerm.mk' I.intrinsic I.cost (localValue Q L p x w ρ n I)

def fibAtoms {F : Finset (Name L p x)} (j : Choices L p x F) : GTerm (Ω L p x) :=
  ∏ n : ↥F, fibAtom Q L p x w ρ n.val (j n)

def catalog : List (Cfg x) :=
  (D8.placements L p x w).filter fun c => decide (D8.zGrade c ≤ H p x)

lemma mem_catalog {c : Cfg x} :
    c ∈ catalog L p x w ↔ c ∈ D8.placements L p x w ∧ D8.zGrade c ≤ H p x := by
  simp only [catalog, List.mem_filter, decide_eq_true_eq]

def colSum (R E : Finset (Name L p x)) (f : GTerm (Ω L p x) → ℂ) : ℂ :=
  ∑ i : Fin (catalog L p x w).length,
    let c := (catalog L p x w).get i
    if projected L p x c = R ∧ E ∈ allowed Q L p x w c then f (cfgTerm Q L p x w ρ b c) else 0

def PeelLaw : Prop :=
  ∀ (n : Name L p x) (R E : Finset (Name L p x)), n ∉ R → n ∉ E →
    ∀ f, GTerm.CutTest (H p x) f →
      colSum Q L p x w ρ b (insert n R) E f =
        ∑ i : FibIdx L p x n, colSum Q L p x w ρ b R (insert n E)
          (fun y => f (y * fibAtom Q L p x w ρ n i))

private lemma peel_ind {N α : Type} [DecidableEq N] (B : N → Type) [∀ i, Fintype (B i)]
    (z : ∀ i, B i → GTerm α) (h : ℕ)
    (C : Finset N → Finset N → (GTerm α → ℂ) → ℂ)
    (cut : ∀ (n : N) (R E : Finset N), n ∉ R → n ∉ E →
      ∀ f, GTerm.CutTest h f → C (insert n R) E f =
        ∑ i : B n, C R (insert n E) (fun y => f (y * z n i)))
    (R E : Finset N) (hd : Disjoint R E) (f : GTerm α → ℂ) (hf : GTerm.CutTest h f) :
    C R E f = ∑ j : ∀ n : ↥R, B n.val, C ∅ (R ∪ E)
      (fun y => f (y * ∏ n : ↥R, z n.val (j n))) := by
  induction R using Finset.induction_on generalizing E f with
  | empty =>
    have : Unique (∀ i : ↥(∅ : Finset N), B i.val) := inferInstance
    rw [Fintype.sum_unique, empty_union]
    simp only [Fintype.prod_empty, mul_one]
  | @insert n R hn ih =>
    obtain ⟨he, hd⟩ := Finset.disjoint_insert_left.mp hd
    rw [cut n R E hn he f hf]
    symm
    let e := insertPiEquiv B hn
    have hd' := Finset.disjoint_insert_right.mpr ⟨hn, hd⟩
    have hu : insert n R ∪ E = R ∪ insert n E := by
      simp [Finset.insert_union, Finset.union_insert]
    rw [hu]
    trans ∑ t : B n × (∀ i : ↥R, B i.val), C ∅ (R ∪ insert n E)
      (fun y => f (y * (∏ i : ↥R, z i.val (t.2 i)) * z n t.1))
    · refine Fintype.sum_equiv e _ _ fun j => ?_
      have hj := prod_insert_pi B hn z j
      rw [hj, mul_comm (z n _)]
      simp only [mul_assoc]
      rfl
    · rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun i _ => ?_
      exact (ih (E := insert n E) (f := fun y => f (y * z n i))
        hd' (GTerm.CutTest.mul hf (z n i))).symm

lemma peel_all (cut : PeelLaw Q L p x w ρ b) (R E : Finset (Name L p x))
    (hd : Disjoint R E) (f : GTerm (Ω L p x) → ℂ) (hf : GTerm.CutTest (H p x) f) :
    colSum Q L p x w ρ b R E f =
      ∑ j : Choices L p x R, colSum Q L p x w ρ b ∅ (R ∪ E)
        (fun y => f (y * fibAtoms Q L p x w ρ j)) :=
  peel_ind (FibIdx L p x) (fibAtom Q L p x w ρ) (H p x) (colSum Q L p x w ρ b) cut R E hd f hf

def evalAt (a : A3) (k : ℕ) (y : GTerm (Ω L p x)) : ℂ :=
  if y.grade = a ∧ y.cost = k then ∫ η, y.val η ∂μ L p x else 0

lemma evalAt_valid (a : A3) {k : ℕ} (hk : k ≤ H p x) :
    GTerm.CutTest (H p x) (evalAt L p x a k) := by
  intro y hy
  unfold evalAt
  split
  · rename_i he
    rcases hy with hy | hy
    · exact False.elim (not_lt_of_ge (he.2.le.trans hk : y.cost ≤ H p x) hy)
    · simp [hy]
  · rfl

lemma recTerm_mul_fibAtoms {F : Finset (Name L p x)} (j : Choices L p x F) (c : Cfg x) :
    recTerm Q L p x w ρ b c * fibAtoms Q L p x w ρ j =
      GTerm.mk' (originalGrade L p x c j) (costGrade L p x c j)
        (fun η => response Q L p x w ρ b c η *
          ∏ n : ↥F, localValue Q L p x w ρ n.val (chosen L p x j n) η) := by
  unfold fibAtoms fibAtom recTerm GTerm.mk'
  simp only [← prod_mk_prod, Finset.prod_fn, chosen, originalGrade, costGrade, ofAdd_add,
    ofAdd_sum]
  rfl

lemma cfgTerm_of_allRecorded {c : Cfg x} (hc : D9.allRecorded c) :
    cfgTerm Q L p x w ρ b c = recTerm Q L p x w ρ b c := by
  have hr : removed c = [] := by by_contra h; exact (removed_nonempty c).mp h hc
  have hl : retained c = c := by
    apply List.filter_eq_self.mpr
    intro I hi
    apply decide_eq_true
    rintro ⟨hu, h⟩
    obtain ⟨J, hj, ht⟩ := hc _ hi hu
    exact h _ hj ht
  simp only [cfgTerm, hr, hl, unhitValue, List.map_nil, List.prod_nil, mul_one, recTerm]

def ExactProj : Prop :=
  ∀ c ∈ catalog L p x w, projected L p x c = ∅ ↔ D9.allRecorded c

lemma catalog_filter_recorded :
    (catalog L p x w).filter (fun c => decide (D9.allRecorded c)) = recorded L p x w := by
  rw [catalog, List.filter_filter]
  unfold recorded
  apply congrArg (fun g => (D8.placements L p x w).filter g)
  funext c
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact and_comm

lemma colSum_empty (he : ExactProj L p x w) (F : Finset (Name L p x))
    (f : GTerm (Ω L p x) → ℂ) :
    colSum Q L p x w ρ b ∅ F f =
      ∑ i : RecIndex L p x w,
        let c := (recorded L p x w).get i
        if F ∈ allowed Q L p x w c then f (recTerm Q L p x w ρ b c) else 0 := by
  let g (c : Cfg x) :=
    if F ∈ allowed Q L p x w c then f (recTerm Q L p x w ρ b c) else 0
  change _ = ∑ i : Fin (recorded L p x w).length, g ((recorded L p x w).get i)
  rw [← sum_by_index, ← catalog_filter_recorded, sum_by_filter _ D9.allRecorded]
  refine sum_congr rfl fun i _ => ?_
  let c := (catalog L p x w).get i
  have hm : c ∈ catalog L p x w := List.get_mem _ _
  change (if projected L p x c = ∅ ∧ F ∈ allowed Q L p x w c then
    f (cfgTerm Q L p x w ρ b c) else 0) = if D9.allRecorded c then g c else 0
  by_cases h : D9.allRecorded c
  · rw [if_pos h, cfgTerm_of_allRecorded Q L p x w ρ b h]
    simp only [he c hm, h, true_and, g]
  · rw [if_neg h, if_neg (fun e => h ((he c hm).mp e.1))]

lemma extensions_eq_colSum (he : ExactProj L p x w) (a : A3) (k : ℕ) :
    extensions Q L p x w ρ a k b =
      ∑ F ∈ (univ : Finset (Finset (Name L p x))).erase ∅,
        ∑ j : Choices L p x F, colSum Q L p x w ρ b ∅ F
          (fun y => evalAt L p x a k (y * fibAtoms Q L p x w ρ j)) := by
  rw [extensions_sum, selected, sum_sigma]
  simp_rw [colSum_empty Q L p x w ρ b he]
  conv_rhs =>
    arg 2
    ext F
    rw [sum_comm]
  rw [sum_comm (s := (univ : Finset (Finset (Name L p x))).erase ∅)]
  apply sum_congr rfl
  intro i _
  let c := (recorded L p x w).get i
  rw [sum_sigma]
  have hset : (allowed Q L p x w c).erase ∅ =
      (univ.erase (∅ : Finset (Name L p x))).filter (· ∈ allowed Q L p x w c) := by
    ext F
    simp only [mem_erase, mem_filter, mem_univ, and_true]
  rw [hset, sum_filter]
  refine sum_congr rfl fun F _ => ?_
  by_cases hf : F ∈ allowed Q L p x w c
  · rw [if_pos hf, surviving, sum_filter]
    refine sum_congr rfl fun j _ => ?_
    dsimp only [extensionWeight]
    rw [if_pos hf, recTerm_mul_fibAtoms]
    simp only [evalAt, GTerm.grade, GTerm.cost, GTerm.val, GTerm.mk', toAdd_ofAdd]
    rfl
  · rw [if_neg hf]
    symm
    refine sum_eq_zero fun j _ => ?_
    rw [if_neg hf]

lemma fullLists_eq_filter (a : A3) {k : ℕ} (hk : k ≤ H p x) :
    fullLists L p x w a k = (catalog L p x w).filter fun c =>
      decide (¬ D9.allRecorded c ∧ D8.uGrade c = a ∧ D8.zGrade c = k) := by
  rw [fullLists, missingLists, catalog, List.filter_filter, List.filter_filter]
  apply congrArg (fun g => (D8.placements L p x w).filter g)
  funext c
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun he => ⟨⟨he.2, he.1⟩, he.1.2.le.trans hk⟩, fun he => ⟨he.1.2, he.1.1⟩⟩

lemma remaining_eq_colSum (he : ExactProj L p x w) {a : A3} {k : ℕ} (hk : keep (H p x) a k b) :
    remaining Q L p x w ρ a k b =
      ∑ F ∈ (univ : Finset (Finset (Name L p x))).erase ∅,
        colSum Q L p x w ρ b F ∅ (evalAt L p x a k) := by
  rw [remaining_sum Q L p x w ρ hk]
  change (∑ i : Fin (fullLists L p x w a k).length, rawWeight Q L p x w ρ b
      ((fullLists L p x w a k).get i)) = _
  rw [← sum_by_index, fullLists_eq_filter L p x w a hk.2.1,
    sum_by_filter _ (fun c => ¬ D9.allRecorded c ∧ D8.uGrade c = a ∧ D8.zGrade c = k)]
  unfold colSum
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  let c := (catalog L p x w).get i
  have hm : c ∈ catalog L p x w := List.get_mem _ _
  have ha := empty_allowed Q L p x w c
  let P := projected L p x c
  change (if ¬ D9.allRecorded c ∧ D8.uGrade c = a ∧ D8.zGrade c = k then
      rawWeight Q L p x w ρ b c else 0) =
    ∑ F ∈ (univ : Finset (Finset (Name L p x))).erase ∅,
      if P = F ∧ ∅ ∈ allowed Q L p x w c then evalAt L p x a k (cfgTerm Q L p x w ρ b c) else 0
  by_cases hP : P = ∅
  · have hrec : D9.allRecorded c := (he c hm).mp hP
    rw [if_neg (fun h => h.1 hrec)]
    symm
    refine sum_eq_zero fun F hF => if_neg fun h => (mem_erase.mp hF).1 (h.1.symm.trans hP)
  · have hnr : ¬ D9.allRecorded c := fun hr => hP ((he c hm).mpr hr)
    rw [sum_eq_single P]
    · dsimp only [evalAt, cfgTerm, rawWeight, GTerm.grade, GTerm.cost, GTerm.val, GTerm.mk']
      simp only [toAdd_ofAdd, ha, and_true, ↓reduceIte]
      by_cases hgk : D8.uGrade c = a ∧ D8.zGrade c = k
      · simp [hnr, hgk]
      · simp [hgk]
    · intro F _ hFP
      exact if_neg fun h => hFP h.1.symm
    · intro hPn
      exact False.elim (hPn (mem_erase.mpr ⟨hP, mem_univ _⟩))

/-! ### Effect of cutting one unhit static interval -/

section CutData

private lemma filter_forall₂ {α : Type} {S : α → α → Prop} {c r : List α}
    (hs : List.Forall₂ S c r) (f g : α → Bool)
    (he : ∀ i j, S i j → f i = g j) : List.Forall₂ S (c.filter f) (r.filter g) := by
  induction hs with
  | nil => exact .nil
  | @cons i j _ _ h _ ih =>
    simp only [List.filter_cons, he i j h]
    split
    · exact .cons h ih
    · exact ih

lemma static_tgts_forb_empty {I : IRec d} (h : I.implicitShape = true) :
    I.tgts = ∅ ∧ I.forb = ∅ := by
  simp only [IRec.implicitShape, Bool.and_eq_true, List.all_eq_true] at h
  have hi (r : RowD) (hr : r ∈ I.rows) : r.alt = none ∧ r.tgt = none := by
    have he := h.1.1.2 r hr
    simp only [RowD.isStatic, Bool.and_eq_true] at he
    exact ⟨Option.isNone_iff_eq_none.mp he.1.1.2, Option.isNone_iff_eq_none.mp he.1.2⟩
  constructor
  · ext a
    simp only [IRec.tgts, List.mem_toFinset, List.mem_filterMap, notMem_empty, iff_false]
    rintro ⟨r, hr, ha⟩
    rw [(hi r hr).2] at ha
    cases ha
  · clear h
    unfold IRec.forb
    generalize I.rows = rs at hi ⊢
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      simp only [List.map_cons, List.foldr_cons]
      rw [ih (fun q hq => hi q (List.mem_cons_of_mem _ hq))]
      simp [RowD.forbWin, (hi r List.mem_cons_self).1]

variable {Q L p x w ρ} {c r s : Cfg x} {I : Part d x.t} {n : Name L p x}

private lemma no_tgt_same (hs : List.Forall₂ (SameRecord Q L p x w ρ) c r) (a : ℕ) :
    (∀ i ∈ c, a ∉ i.recd.base.tgts) ↔ (∀ i ∈ r, a ∉ i.recd.base.tgts) := by
  induction hs with
  | nil => rfl
  | cons h _ ih => simp only [List.forall_mem_cons, h.rows, ih]

private lemma filter_sameRecord (hs : List.Forall₂ (SameRecord Q L p x w ρ) c r) :
    List.Forall₂ (SameRecord Q L p x w ρ) (retained c) (retained r) ∧
    List.Forall₂ (SameRecord Q L p x w ρ) (removed c) (removed r) := by
  have h (i j : Part d x.t) (hs' : SameRecord Q L p x w ρ i j) :
      Unhit c i ↔ Unhit r j := by
    simp only [Unhit, hs'.rows, no_tgt_same hs]
  constructor <;> apply filter_forall₂ hs <;> intro i j hij <;>
    apply Bool.eq_iff_iff.mpr <;> simp only [decide_eq_true_eq, h i j hij]

lemma projected_of_sameRecord (hs : List.Forall₂ (SameRecord Q L p x w ρ) c r) :
    projected L p x c = projected L p x r := by
  ext j
  rw [mem_projected, mem_projected]
  have h := (filter_sameRecord hs).2
  clear hs
  generalize removed c = c₁, removed r = r₁ at h ⊢
  induction h with
  | nil => rfl
  | cons h _ ih =>
    simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left, ih]
    simp only [D7.project, h.rows]

private lemma unhitValue_of_sameRecord (hs : List.Forall₂ (SameRecord Q L p x w ρ) c r)
    (η : Ω L p x) :
    unhitValue Q L p x w ρ c η = unhitValue Q L p x w ρ r η := by
  induction hs with
  | nil => rfl
  | @cons i j _ _ h _ ih =>
    have ht : tags L x w i = tags L x w j := by
      simp only [tags, D4.tagSets, D4.declarations, h.rows, h.fixed, h.terminal]
    have he : D8.scalar L p x w η Q ρ i 0 = D8.scalar L p x w η Q ρ j 0 := by
      simp only [D8.scalar, D8.coverFactor, D8.emit, emissions, h.replay η, ht, h.rows]
    exact congrArg₂ (· * ·) he ih

lemma cfgTerm_of_sameRecord (hs : List.Forall₂ (SameRecord Q L p x w ρ) c r) (b : ℕ) :
    cfgTerm Q L p x w ρ b c = cfgTerm Q L p x w ρ b r := by
  obtain ⟨hu, hz, _⟩ := recorded_eq hs
  obtain ⟨ha, hb⟩ := filter_sameRecord hs
  obtain ⟨hu', hz', _, hp⟩ := recorded_eq ha
  simp only [cfgTerm, hu, hz, response, hu', hz', hp, unhitValue_of_sameRecord hb]

private lemma perm_retained_removed (hp : c.Perm r) :
    (retained c).Perm (retained r) ∧ (removed c).Perm (removed r) := by
  have hall (a : ℕ) : (∀ i ∈ c, a ∉ i.recd.base.tgts) ↔ (∀ i ∈ r, a ∉ i.recd.base.tgts) := by
    simp only [hp.mem_iff]
  have he (i : Part d x.t) : Unhit c i ↔ Unhit r i := by simp only [Unhit, hall]
  constructor
  · unfold retained; simp only [he]; exact hp.filter _
  · unfold removed; simp only [he]; exact hp.filter _

lemma perm_cut_unhit (hp : c.Perm (I :: r)) (hu : Unhit c I) :
    (retained c).Perm (retained r) ∧ (removed c).Perm (I :: removed r) := by
  have he (J : Part d x.t) : Unhit (I :: r) J ↔ Unhit r J := by
    simp only [Unhit, List.forall_mem_cons, (static_tgts_forb_empty hu.1).1,
      notMem_empty, not_false_eq_true, true_and]
  have hI : Unhit r I := ⟨hu.1, fun j hj => hu.2 j (hp.mem_iff.mpr (List.mem_cons_of_mem _ hj))⟩
  have h := perm_retained_removed hp
  simpa only [retained, removed, List.filter_cons, he, hI, not_true_eq_false, decide_true,
    decide_false, Bool.false_eq_true, if_false, if_true] using h

lemma projected_cut_unhit (hp : c.Perm (I :: r)) (hu : Unhit c I)
    (hn : D7.project (D6.Grid L p x) I = n.val) :
    projected L p x c = insert n (projected L p x r) := by
  ext j
  rw [mem_insert, mem_projected, mem_projected]
  simp only [(perm_cut_unhit hp hu).2.mem_iff, List.mem_cons, or_and_right, exists_or,
    exists_eq_left, hn]
  rw [← Subtype.ext_iff, eq_comm (a := n)]

lemma times_eq_padPos (L : Plan d) (p : Par) (x : Instc d) (n : Name L p x) :
    (iv L p x n).times = n.val.key.padPos := by
  rw [SchedInterval.times, (D9.iv_data L p x n).1, (D9.iv_data L p x n).2.1]
  rfl

lemma disjoint_pad_iff (Q : Quadrature d m) (L : Plan d) (p : Par) (x : Instc d)
    (n m : Name L p x) :
    Disjoint ((kit Q L p x).tpl.base.pad n) ((kit Q L p x).tpl.base.pad m) ↔
      Disjoint n.val.key.padPos m.val.key.padPos := by
  rw [← times_eq_padPos L p x n, ← times_eq_padPos L p x m]
  constructor
  · intro hd
    refine disjoint_left.mpr fun i hi hj => ?_
    have hl : i < x.t + 1 := lt_of_lt_of_le (mem_Ico.mp hi).2 (iv L p x n).property
    let j : Fin (x.t + 1) := ⟨i, hl⟩
    exact disjoint_left.mp hd (mem_filter.mpr ⟨mem_univ j, hi⟩)
      (mem_filter.mpr ⟨mem_univ j, hj⟩)
  · intro hd
    exact disjoint_left.mpr fun _ hi hj => disjoint_left.mp hd
      (mem_filter.mp hi).2 (mem_filter.mp hj).2

lemma sep_insert_iff (Q : Quadrature d m) (L : Plan d) (p : Par) (x : Instc d)
    {n : Name L p x} {E : Finset (Name L p x)} (hne : n ∉ E) :
    sep (kit Q L p x).tpl (insert n E) ↔
      sep (kit Q L p x).tpl E ∧ ∀ j ∈ E, Disjoint j.val.key.padPos n.val.key.padPos := by
  let rel (a b : Name L p x) := Disjoint ((kit Q L p x).tpl.base.pad a)
    ((kit Q L p x).tpl.base.pad b)
  change (↑(insert n E) : Set (Name L p x)).Pairwise rel ↔ (E : Set _).Pairwise rel ∧ _
  rw [Finset.coe_insert, Set.pairwise_insert_of_notMem (show n ∉ (E : Set _) from hne)]
  apply and_congr_right'
  constructor
  · exact fun ha j hj => (disjoint_pad_iff Q L p x j n).mp (ha j hj).2
  · intro ha j hj
    have hd := (disjoint_pad_iff Q L p x j n).mpr (ha j hj)
    exact ⟨hd.symm, hd⟩

lemma padPos_eq_pad (hc : c ∈ D8.placements L p x w) (hi : I ∈ c)
    (hu : Unhit c I) (he : D7.project (D6.Grid L p x) I = n.val) :
    n.val.key.padPos = I.recd.base.pad L.block.toV1 := by
  have hv := (placement_part L p x w hc hi).2
  have hf := (hv.1 I hi).1.2.1.resolve_right (ne_wall_of_implicitShape hu.1)
  rw [← he]
  exact (IRec2.pad_eq_key (D6.Grid L p x) I.recd hf).symm

lemma ban_of_mem_projected (hc : c ∈ D8.placements L p x w) (hn : n ∈ projected L p x c) :
    ban L p x w c n := by
  obtain ⟨i, hi, he⟩ := (mem_projected L p x).mp hn
  obtain ⟨hi, hu⟩ := in_removed.mp hi
  have hp := padPos_eq_pad hc hi hu he
  refine Or.inr ⟨i, hi, Or.inl ?_⟩
  change ¬ Disjoint n.val.key.padPos (i.recd.base.pad L.block.toV1)
  rw [← hp, ← times_eq_padPos L p x n]
  let a := iv L p x n
  have hm : a.start.val ∈ a.times := mem_Ico.mpr ⟨le_rfl, Nat.lt_add_of_pos_right a.len_pos⟩
  exact fun hd => disjoint_left.mp hd hm hm

lemma allowed_cut_iff (Q : Quadrature d m) (hc : c ∈ D8.placements L p x w)
    (hp : c.Perm (I :: r)) (hu : Unhit c I) (he : D7.project (D6.Grid L p x) I = n.val)
    (hn : ¬ ban L p x w r n) {E : Finset (Name L p x)} (hne : n ∉ E) :
    E ∈ allowed Q L p x w c ↔ insert n E ∈ allowed Q L p x w r := by
  have hk := padPos_eq_pad hc (hp.mem_iff.mpr List.mem_cons_self) hu he
  obtain ⟨ht, hf⟩ := static_tgts_forb_empty hu.1
  have hban (j : Name L p x) :
      ¬ ban L p x w c j ↔ ¬ ban L p x w r j ∧ Disjoint j.val.key.padPos n.val.key.padPos := by
    have hI : ¬ ForbidsKey (D6.Grid L p x) I.recd.base j.val.key ↔
        Disjoint j.val.key.padPos n.val.key.padPos := by
      rw [hk, ForbidsKey, hf, ht]; simp; rfl
    simp only [ban, D9.forbidden, hp.mem_iff, List.mem_cons, or_and_right, exists_or,
      exists_eq_left, not_or, hI]
    exact ⟨fun ⟨a, b, c⟩ => ⟨⟨a, c⟩, b⟩, fun ⟨⟨a, c⟩, b⟩ => ⟨a, b, c⟩⟩
  have mem (s : Finset (Name L p x)) (u : Cfg x) :
      s ∈ allowed Q L p x w u ↔ sep (kit Q L p x).tpl s ∧ ∀ j ∈ s, ¬ ban L p x w u j :=
    mem_filter.trans (and_iff_right (mem_univ _))
  rw [mem, mem]
  have hsep := sep_insert_iff Q L p x hne
  constructor
  · rintro ⟨hs, hj⟩
    refine ⟨hsep.mpr ⟨hs, fun j h => ((hban j).mp (hj j h)).2⟩, ?_⟩
    intro j hj'
    rcases mem_insert.mp hj' with rfl | hj'
    · exact hn
    · exact ((hban j).mp (hj j hj')).1
  · rintro ⟨hs, hj⟩
    obtain ⟨hs', hd⟩ := hsep.mp hs
    exact ⟨hs', fun j h => (hban j).mpr ⟨hj j (mem_insert_of_mem h), hd j h⟩⟩

private lemma mk'_mul {α : Type} (u v : A3) (k l : ℕ) (f g : α → ℂ) :
    GTerm.mk' u k f * GTerm.mk' v l g = GTerm.mk' (u + v) (k + l) (fun x => f x * g x) := rfl

lemma cfgTerm_cut_unhit (b : ℕ) (hp : c.Perm (I :: r)) (hu : Unhit c I)
    {j : FibIdx L p x n} (hi : SameInterval Q L p x w ρ n I ((fiber L p x n).get j)) :
    cfgTerm Q L p x w ρ b c = cfgTerm Q L p x w ρ b r * fibAtom Q L p x w ρ n j := by
  obtain ⟨ha, hb⟩ := perm_cut_unhit hp hu
  have hu' : D8.uGrade c = D8.uGrade r + I.intrinsic :=
    (hp.map Part.intrinsic).sum_eq.trans (add_comm I.intrinsic (D8.uGrade r))
  have hz : D8.zGrade c = D8.zGrade r + I.cost :=
    (hp.map Part.cost).sum_eq.trans (add_comm I.cost (D8.zGrade r))
  have hr (η : Ω L p x) :
      response Q L p x w ρ b (retained c) η = response Q L p x w ρ b (retained r) η := by
    unfold response D8.uGrade D8.zGrade piece
    rw [(ha.map Part.intrinsic).sum_eq, (ha.map Part.cost).sum_eq,
      (ha.map (jet Q L p x w ρ η)).prod_eq]
  have hv (η : Ω L p x) : unhitValue Q L p x w ρ (removed c) η =
      unhitValue Q L p x w ρ (removed r) η * D8.scalar L p x w η Q ρ I 0 :=
    (hb.map (fun J => D8.scalar L p x w η Q ρ J 0)).prod_eq.trans
      (mul_comm _ (unhitValue Q L p x w ρ (removed r) η))
  simp only [cfgTerm, fibAtom, mk'_mul, hu', hz, hr, hv, hi.degree, hi.cost, hi.scalar, mul_assoc]

/-- Comparison witnessing a single-name cut from `c` to `(j, s)`. -/
def OneCut (Q : Quadrature d m) (L : Plan d) (p : Par) (x : Instc d)
    (w : Word d x.t) (ρ : Fin x.t → Fin m) (n : Name L p x) (c : Cfg x)
    (j : FibIdx L p x n) (s : Cfg x) : Prop :=
  ∃ (I : Part d x.t) (r : Cfg x), c.Perm (I :: r) ∧ Unhit c I ∧
    List.Forall₂ (SameRecord Q L p x w ρ) r s ∧
    SameInterval Q L p x w ρ n I ((fiber L p x n).get j)

lemma OneCut.spec {j : FibIdx L p x n} (h : OneCut Q L p x w ρ n c j s)
    (b : ℕ) (hc : c ∈ D8.placements L p x w) (hn : ¬ ban L p x w s n) :
    projected L p x c = insert n (projected L p x s) ∧
    cfgTerm Q L p x w ρ b c = cfgTerm Q L p x w ρ b s * fibAtom Q L p x w ρ n j ∧
    ∀ E : Finset (Name L p x), n ∉ E →
      (E ∈ allowed Q L p x w c ↔ insert n E ∈ allowed Q L p x w s) := by
  obtain ⟨I, r, hp, hu, hs, hi⟩ := h
  have hj : D9.fits L p x n ((fiber L p x n).get j) :=
    of_decide_eq_true (List.mem_filter.mp (List.get_mem (fiber L p x n) j)).2
  have he : D7.project (D6.Grid L p x) I = n.val := by
    have he := hj.2.2.1
    simp only [D7.project, hi.rows] at he ⊢
    exact he
  have hb := (recorded_eq hs).2.2.1
  refine ⟨(projected_cut_unhit hp hu he).trans (congrArg (insert n) (projected_of_sameRecord hs)),
    ?_, ?_⟩
  · rw [cfgTerm_cut_unhit b hp hu hi, cfgTerm_of_sameRecord hs]
  · intro E hne
    rw [allowed_cut_iff Q hc hp hu he (mt (hb n).mp hn) hne]
    simp only [allowed, mem_filter, hb]

end CutData

/-! ### Reducing `PeelLaw` and `Exchange` to `SingleCut` -/

private lemma sum_subtype_of_support {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P]
    (f : α → ℂ) (hf : ∀ i, f i ≠ 0 → P i) :
    ∑ i, f i = ∑ i : Subtype P, f i.val := by
  rw [← Finset.sum_subtype (univ.filter P) (by simp : ∀ i, i ∈ univ.filter P ↔ P i)]
  symm
  refine sum_subset (filter_subset _ _) fun i hi hn => ?_
  by_contra h
  exact hn (mem_filter.mpr ⟨hi, hf i h⟩)

private lemma sum_eq_of_subEquiv {α β : Type} [Fintype α] [Fintype β]
    (P : α → Prop) (R : β → Prop) [DecidablePred P] [DecidablePred R]
    (e : Subtype P ≃ Subtype R) (f : α → ℂ) (g : β → ℂ)
    (hf : ∀ i, f i ≠ 0 → P i) (hg : ∀ j, g j ≠ 0 → R j)
    (he : ∀ i : Subtype P, f i.val = g (e i).val) : ∑ i, f i = ∑ j, g j := by
  rw [sum_subtype_of_support P f hf, sum_subtype_of_support R g hg]
  exact Fintype.sum_equiv e _ _ he

abbrev CatIdx := Fin (catalog L p x w).length

def catGet (i : CatIdx L p x w) : Cfg x := (catalog L p x w).get i

lemma catGet_mem (i : CatIdx L p x w) :
    catGet L p x w i ∈ D8.placements L p x w ∧ D8.zGrade (catGet L p x w i) ≤ H p x :=
  (mem_catalog L p x w).mp (List.get_mem _ _)

def HasName (n : Name L p x) (i : CatIdx L p x w) : Prop :=
  let c := catGet L p x w i
  n ∈ projected L p x c ∧ (cfgTerm Q L p x w ρ b c).val ≠ 0

def CanInsert (n : Name L p x) (z : FibIdx L p x n × CatIdx L p x w) : Prop :=
  let s := catGet L p x w z.2
  let t := cfgTerm Q L p x w ρ b s * fibAtom Q L p x w ρ n z.1
  ¬ ban L p x w s n ∧ t.cost ≤ H p x ∧ t.val ≠ 0

structure SingleCut (n : Name L p x) where
  e : Subtype (HasName Q L p x w ρ b n) ≃ Subtype (CanInsert Q L p x w ρ b n)
  spec : ∀ i, OneCut Q L p x w ρ n (catGet L p x w i.val)
    (e i).val.1 (catGet L p x w (e i).val.2)

private lemma insert_cancel_iff {α : Type} [DecidableEq α] {n : α} {R S : Finset α}
    (hr : n ∉ R) (hs : n ∉ S) : insert n R = insert n S ↔ R = S :=
  ⟨fun he => by simpa only [erase_insert hr, erase_insert hs] using congrArg (fun F => F.erase n) he,
    congrArg (insert n)⟩

private lemma peel_step_abstract {ι κ N α : Type} [Fintype ι] [Fintype κ] [DecidableEq N]
    (proj : ι → Finset N) (allow : ι → Finset (Finset N)) (term : ι → GTerm α)
    (atom : κ → GTerm α) (ban : ι → N → Prop) (h : ℕ) (n : N)
    (hban_proj : ∀ i, n ∈ proj i → ban i n)
    (hban_allow : ∀ i F, F ∈ allow i → n ∈ F → ¬ ban i n)
    (P : ι → Prop) (Q : κ × ι → Prop) [DecidablePred P] [DecidablePred Q]
    (hP : ∀ i, n ∈ proj i → (term i).val ≠ 0 → P i)
    (hQ : ∀ z, ¬ ban z.2 n → (term z.2 * atom z.1).cost ≤ h → (term z.2 * atom z.1).val ≠ 0 → Q z)
    (e : Subtype P ≃ Subtype Q)
    (hspec : ∀ i : Subtype P,
      ¬ ban (e i).val.2 n ∧
      proj i.val = insert n (proj (e i).val.2) ∧
      term i.val = term (e i).val.2 * atom (e i).val.1 ∧
      ∀ E, n ∉ E → (E ∈ allow i.val ↔ insert n E ∈ allow (e i).val.2))
    (R E : Finset N) (hR : n ∉ R) (hE : n ∉ E)
    (f : GTerm α → ℂ) (hf : GTerm.CutTest h f) :
    (∑ i : ι, @ite ℂ (proj i = insert n R ∧ E ∈ allow i) (Classical.propDecidable _) (f (term i)) 0) =
      ∑ j : κ, ∑ k : ι,
        @ite ℂ (proj k = R ∧ insert n E ∈ allow k) (Classical.propDecidable _) (f (term k * atom j)) 0 := by
  let u (i : ι) := @ite ℂ (proj i = insert n R ∧ E ∈ allow i) (Classical.propDecidable _) (f (term i)) 0
  let v (z : κ × ι) :=
    @ite ℂ (proj z.2 = R ∧ insert n E ∈ allow z.2) (Classical.propDecidable _) (f (term z.2 * atom z.1)) 0
  change (∑ i, u i) = ∑ j : κ, ∑ k : ι, v (j, k)
  rw [← Fintype.sum_prod_type v]
  apply sum_eq_of_subEquiv P Q e u v
  · intro i hi
    dsimp only [u] at hi
    split at hi
    · rename_i he
      exact hP i (he.1.symm ▸ mem_insert_self ..) (fun hz => hi (hf _ (Or.inr hz)))
    · exact False.elim (hi rfl)
  · intro z hz
    dsimp only [v] at hz
    split at hz
    · rename_i he
      exact hQ z (hban_allow z.2 (insert n E) he.2 (mem_insert_self ..))
        (le_of_not_gt fun hc => hz (hf _ (Or.inl hc)))
        (fun h0 => hz (hf _ (Or.inr h0)))
    · exact False.elim (hz rfl)
  · intro i
    obtain ⟨hnb, hp, ht, ha⟩ := hspec i
    have hn' : n ∉ proj (e i).val.2 := mt (hban_proj _) hnb
    dsimp only [u, v]
    simp only [hp, insert_cancel_iff hn' hR, ht, ha E hE]
    by_cases hc : proj (e i).val.2 = R ∧ insert n E ∈ allow (e i).val.2
    · rw [if_pos hc, if_pos hc]
    · rw [if_neg hc, if_neg hc]

private lemma colSum_classical (R E : Finset (Name L p x)) (f : GTerm (Ω L p x) → ℂ) :
    colSum Q L p x w ρ b R E f =
      ∑ i : CatIdx L p x w,
        @ite ℂ (projected L p x (catGet L p x w i) = R ∧ E ∈ allowed Q L p x w (catGet L p x w i))
          (Classical.propDecidable _) (f (cfgTerm Q L p x w ρ b (catGet L p x w i))) 0 := by
  unfold colSum
  refine sum_congr rfl fun i _ => ?_
  by_cases h : projected L p x (catGet L p x w i) = R ∧ E ∈ allowed Q L p x w (catGet L p x w i)
  · change (if projected L p x (catGet L p x w i) = R ∧ E ∈ allowed Q L p x w (catGet L p x w i)
      then f (cfgTerm Q L p x w ρ b (catGet L p x w i)) else 0) = _
    rw [if_pos h, if_pos h]
  · change (if projected L p x (catGet L p x w i) = R ∧ E ∈ allowed Q L p x w (catGet L p x w i)
      then f (cfgTerm Q L p x w ρ b (catGet L p x w i)) else 0) = _
    rw [if_neg h, if_neg h]

private lemma not_ban_of_mem_allowed {c : Cfg x} {F : Finset (Name L p x)}
    (hF : F ∈ allowed Q L p x w c) {n : Name L p x} (hn : n ∈ F) :
    ¬ ban L p x w c n :=
  (mem_filter.mp hF).2.2 n hn

theorem peelLaw_of_singleCut (Hcut : ∀ n, Nonempty (SingleCut Q L p x w ρ b n)) :
    PeelLaw Q L p x w ρ b := by
  intro n R E hR hE f hf
  obtain ⟨a⟩ := Hcut n
  rw [colSum_classical]
  simp_rw [colSum_classical]
  exact peel_step_abstract
    (fun i : CatIdx L p x w => projected L p x (catGet L p x w i))
    (fun i : CatIdx L p x w => allowed Q L p x w (catGet L p x w i))
    (fun i : CatIdx L p x w => cfgTerm Q L p x w ρ b (catGet L p x w i))
    (fun j : FibIdx L p x n => fibAtom Q L p x w ρ n j)
    (fun i m => ban L p x w (catGet L p x w i) m)
    (H p x) n
    (fun i hn => ban_of_mem_projected (catGet_mem L p x w i).1 hn)
    (fun i F hF hn => not_ban_of_mem_allowed Q L p x w hF hn)
    (HasName Q L p x w ρ b n) (CanInsert Q L p x w ρ b n)
    (fun i h1 h2 => ⟨h1, h2⟩)
    (fun z h1 h2 h3 => ⟨h1, h2, h3⟩)
    a.e
    (fun i => by
      have hn := (a.e i).property.1
      exact ⟨hn, (a.spec i).spec b (catGet_mem L p x w i.val).1 hn⟩)
    R E hR hE f hf

section Plan
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "D₀" => (make hd Q ε h p x)
local notation "A₀" => (aux hd Q ε h p x)

theorem exactProj_catalog (hx : OK (L₀).K ε p x) {w : Word d x.t} (hw : x.P.live w) :
    ExactProj L₀ p x w := by
  intro c hc
  obtain ⟨hc, hz⟩ := (mem_catalog _ _ _ _).mp hc
  constructor
  · intro hp
    by_contra hnr
    obtain ⟨I, hI⟩ := List.exists_mem_of_ne_nil _ ((removed_nonempty c).mpr hnr)
    obtain ⟨hIc, hsh, _⟩ := in_removed.mp hI
    have hcand : I ∈ D7.candidates L₀ p x := by
      refine mem_filter.mpr ⟨(placement_part L₀ p x w hc hIc).1, hsh, ?_⟩
      exact le_trans (List.le_sum_of_mem (List.mem_map_of_mem hIc)) hz
    have hname : D7.project (D6.Grid L₀ p x) I ∈ D7.names L₀ p x :=
      (D7.mem_names L₀ p x _).mpr ⟨⟨I, hcand, rfl⟩,
        removed_legal hd Q ε h p x hx hw hc hz I hI⟩
    have hmem : (⟨D7.project (D6.Grid L₀ p x) I, hname⟩ : Name L₀ p x) ∈ projected L₀ p x c :=
      (mem_projected L₀ p x).mpr ⟨I, hI, rfl⟩
    rw [hp] at hmem
    exact notMem_empty _ hmem
  · intro har
    have hr : removed c = [] := by by_contra h; exact (removed_nonempty c).mp h har
    ext n
    simp [mem_projected, hr]

theorem regroup_of_singleCut (hx : OK (L₀).K ε p x)
    (cuts : ∀ w : Word d x.t, x.P.live w →
      ¬ P3.Dense (L₀).block.g x.t (permanents x.P w) →
      ∀ ρ b, b ≤ H p x → ∀ n, Nonempty (SingleCut Q L₀ p x w ρ b n)) :
    Exchange D₀ (jetSum D₀) (middle D₀ A₀) := by
  apply (regroup_sparse_iff hd Q ε h p x hx).mpr
  intro w hw hs ρ a k b hk _
  have he := exactProj_catalog hd Q ε h p x hx hw
  rw [remaining_eq_colSum Q L₀ p x w ρ b he hk, extensions_eq_colSum Q L₀ p x w ρ b he]
  apply sum_congr rfl
  intro F _
  rw [peel_all Q L₀ p x w ρ b (peelLaw_of_singleCut Q L₀ p x w ρ b (cuts w hw hs ρ b hk.2.2))
    F ∅ (disjoint_empty_right _) _ (evalAt_valid L₀ p x a hk.2.1), union_empty]

end Plan

end CritFPTAS.CA1V2J.P21.altAgy
end
