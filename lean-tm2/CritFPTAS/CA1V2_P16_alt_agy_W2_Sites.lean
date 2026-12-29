import CritFPTAS.CA1V2_P16_alt_opusPI

/-!
# CA-1 v2, P16 (`altAgy`). Site/dart accounting, quiet `.z4` vanishing, and `rawExact` factorization

Establishes the exact algebraic properties of `Fibre.raw` and `Fibre.optional` needed to wire the
`(W2)` structural splitting into `DartHardCore.mkDartGas` and `core.FineSys`:

1. **Matrix output darts (`matDarts`, `matDartsRow`, `Site'`, `footprint'`) and optional parts
   (`z4FreePart`, `z4Free`, `isOptPart`, `isOpt`)**:
   A part is optional iff it is directional `.D`, has zero emissions, is unmarked (`Copies.keep`
   empty at every time), and has no `.z4` deformation rows.
2. **Exact `Fibre.raw` formula and quiet `.z4` vanishing** (`rawExact`, `raw_eq_rawExact`,
   `rawExact_nil`, `unitStoppedRows_quiet_z4_eq_zero`, `quiet_z4_raw_zero`, `optional_eq_isOpt`):
   On any quiet placement `c ∈ D8.placements`, any `.z4` row kills `Fibre.raw` identically (for all
   `u, z, v`), so `Fibre.optional S` sums purely over `isOpt` placements with `Fibre.footprint c ⊆ S`.
3. **`PartEquiv` and exact multiplicative factorization** (`PartEquiv`, `listForall2_rawExact`,
   `rawExact_perm`, `rawExact_append_darts`, `rawExact_mul_of_perm_darts`,
   `rawExact_mul_of_perm_disjoint`, `rawExact_flatten_opt`, `keep_owners_of_sublist_opt`,
   `key_of_sublist_opt`, `sigOf_of_sublist_opt`):
   Across any `PartEquiv`-preserving merge of a placement `c₁` with an optional placement `c₂`,
   `rawExact c = if Disjoint (matDarts x c₁) (matDarts x c₂) then rawExact c₁ * rawExact c₂ else 0`,
   while `Copies.key` and `Copies.signature` depend only on `c₁`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.altAgy

open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words Predict P16
open altNamed altAgyR2 altOpusPI

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

/-! ## 1. Extended site space `Site' x = Fin (x.t + 1) ⊕ D8.Dart x` -/

section ExtendedSites

variable {d m : ℕ}

/-- Extended cluster site space: chronological time sites plus matrix output darts. -/
abbrev Site' (x : Instc d) : Type := Fin (x.t + 1) ⊕ D8.Dart x

/-- Matrix output darts occurring in a single part `I`. -/
def matDartsPart (x : Instc d) (I : Part d x.t) : Finset (D8.Dart x) :=
  (P7.Matrix.darts x I.recd.base.rows).toFinset

/-- Matrix output darts occurring across a placement `c`. -/
def matDarts (x : Instc d) (c : List (Part d x.t)) : Finset (D8.Dart x) :=
  (P7.Matrix.darts x (P7.matrixRows x c)).toFinset

lemma matrixRows_nil (x : Instc d) : P7.matrixRows x ([] : List (Part d x.t)) = [] := rfl

/-- Matrix output darts of a part via `D4.rows` (matching `P7.ordered` unconditionally). -/
def matDartsRow (x : Instc d) (I : Part d x.t) : Finset (D8.Dart x) :=
  (P7.Matrix.darts x ((D4.rows I.recd).map Prod.fst)).toFinset

lemma darts_append (x : Instc d) (r₁ r₂ : List RowD) :
    P7.Matrix.darts x (r₁ ++ r₂) = P7.Matrix.darts x r₁ ++ P7.Matrix.darts x r₂ := by
  unfold P7.Matrix.darts
  exact List.filterMap_append

lemma matrixRows_eq_flatMap (x : Instc d) (c : List (Part d x.t)) :
    P7.matrixRows x c = c.flatMap fun I => (D4.rows I.recd).map Prod.fst := by
  unfold P7.matrixRows P7.ordered
  induction c with
  | nil => rfl
  | cons I c ih =>
    simp only [List.flatMap_cons, List.map_append, List.map_map]
    rw [ih]
    rfl

lemma darts_matrixRows_nil (x : Instc d) :
    P7.Matrix.darts x (P7.matrixRows x ([] : List (Part d x.t))) = [] := rfl

lemma darts_matrixRows_cons (x : Instc d) (I : Part d x.t) (c : List (Part d x.t)) :
    P7.Matrix.darts x (P7.matrixRows x (I :: c)) =
      P7.Matrix.darts x ((D4.rows I.recd).map Prod.fst) ++
        P7.Matrix.darts x (P7.matrixRows x c) := by
  rw [matrixRows_eq_flatMap, List.flatMap_cons, darts_append, ← matrixRows_eq_flatMap]

lemma darts_matrixRows_append (x : Instc d) (c₁ c₂ : List (Part d x.t)) :
    P7.Matrix.darts x (P7.matrixRows x (c₁ ++ c₂)) =
      P7.Matrix.darts x (P7.matrixRows x c₁) ++ P7.Matrix.darts x (P7.matrixRows x c₂) := by
  rw [matrixRows_eq_flatMap, List.flatMap_append, darts_append, ← matrixRows_eq_flatMap,
    ← matrixRows_eq_flatMap]

lemma matDarts_nil (x : Instc d) : matDarts x ([] : List (Part d x.t)) = ∅ := rfl

lemma matDarts_cons (x : Instc d) (I : Part d x.t) (c : List (Part d x.t)) :
    matDarts x (I :: c) = matDartsRow x I ∪ matDarts x c := by
  unfold matDarts matDartsRow
  rw [darts_matrixRows_cons, List.toFinset_append]

lemma matDarts_append (x : Instc d) (c₁ c₂ : List (Part d x.t)) :
    matDarts x (c₁ ++ c₂) = matDarts x c₁ ∪ matDarts x c₂ := by
  unfold matDarts
  rw [darts_matrixRows_append, List.toFinset_append]

/-- Extended site support of a single part `I`: its `Fibre.sites` in `Fin (x.t + 1)` together
with its matrix output darts `matDartsRow x I` in `D8.Dart x`. -/
def sites' (L : Plan d) (x : Instc d) (I : Part d x.t) : Finset (Site' x) :=
  (Fibre.sites L I).image Sum.inl ∪ (matDartsRow x I).image Sum.inr

/-- Extended footprint of a placement `c` in `Site' x`. -/
def footprint' (L : Plan d) (x : Instc d) (c : List (Part d x.t)) : Finset (Site' x) :=
  (c.map (sites' L x)).foldr (· ∪ ·) ∅

lemma sites'_nonempty (L : Plan d) (x : Instc d) (I : Part d x.t) :
    (sites' L x I).Nonempty := by
  refine ⟨Sum.inl ⟨min x.t I.recd.base.term.s, Nat.lt_succ_of_le (min_le_left ..)⟩, ?_⟩
  exact mem_union_left _ (mem_image_of_mem Sum.inl (mem_insert_self ..))

lemma footprint'_nil (L : Plan d) (x : Instc d) : footprint' L x [] = ∅ := rfl

lemma footprint'_cons (L : Plan d) (x : Instc d) (I : Part d x.t) (c : List (Part d x.t)) :
    footprint' L x (I :: c) = sites' L x I ∪ footprint' L x c := rfl

lemma footprint'_append (L : Plan d) (x : Instc d) (c₁ c₂ : List (Part d x.t)) :
    footprint' L x (c₁ ++ c₂) = footprint' L x c₁ ∪ footprint' L x c₂ := by
  induction c₁ with
  | nil => simp [footprint']
  | cons I c₁ ih =>
    rw [List.cons_append, footprint'_cons, ih, footprint'_cons, union_assoc]

lemma footprint'_eq_union (L : Plan d) (x : Instc d) (c : List (Part d x.t)) :
    footprint' L x c = (Fibre.footprint L c).image Sum.inl ∪ (matDarts x c).image Sum.inr := by
  induction c with
  | nil => simp [footprint', Fibre.footprint, matDarts_nil]
  | cons I c ih =>
    rw [footprint'_cons, ih, sites', matDarts_cons, image_union]
    have hf : Fibre.footprint L (I :: c) = Fibre.sites L I ∪ Fibre.footprint L c := rfl
    rw [hf, image_union]
    ext s; simp only [mem_union]; tauto

lemma footprint'_subset_empty_iff (L : Plan d) (x : Instc d) (c : List (Part d x.t)) :
    footprint' L x c ⊆ ∅ ↔ c = [] := by
  cases c with
  | nil => simp [footprint']
  | cons I c =>
    refine iff_of_false (fun h => ?_) (by simp)
    obtain ⟨s, hs⟩ := sites'_nonempty L x I
    exact notMem_empty s (h (mem_union_left _ hs))

lemma disjoint_footprint'_iff (L : Plan d) (x : Instc d) (c₁ c₂ : List (Part d x.t)) :
    Disjoint (footprint' L x c₁) (footprint' L x c₂) ↔
      Disjoint (Fibre.footprint L c₁) (Fibre.footprint L c₂) ∧
      Disjoint (matDarts x c₁) (matDarts x c₂) := by
  rw [footprint'_eq_union, footprint'_eq_union]
  constructor
  · intro h
    constructor
    · refine disjoint_left.mpr fun t ht₁ ht₂ =>
        disjoint_left.mp h (mem_union_left _ (mem_image_of_mem Sum.inl ht₁))
          (mem_union_left _ (mem_image_of_mem Sum.inl ht₂))
    · refine disjoint_left.mpr fun q hq₁ hq₂ =>
        disjoint_left.mp h (mem_union_right _ (mem_image_of_mem Sum.inr hq₁))
          (mem_union_right _ (mem_image_of_mem Sum.inr hq₂))
  · rintro ⟨ht, hq⟩
    refine disjoint_left.mpr fun s hs₁ hs₂ => ?_
    rcases mem_union.mp hs₁ with h1 | h1 <;> rcases mem_union.mp hs₂ with h2 | h2
    · obtain ⟨t₁, ht₁, rfl⟩ := mem_image.mp h1
      obtain ⟨t₂, ht₂, he⟩ := mem_image.mp h2
      cases he
      exact disjoint_left.mp ht ht₁ ht₂
    · obtain ⟨_, _, h1'⟩ := mem_image.mp h1
      obtain ⟨_, _, h2'⟩ := mem_image.mp h2
      rw [← h1'] at h2'; cases h2'
    · obtain ⟨_, _, h1'⟩ := mem_image.mp h1
      obtain ⟨_, _, h2'⟩ := mem_image.mp h2
      rw [← h1'] at h2'; cases h2'
    · obtain ⟨q₁, hq₁, rfl⟩ := mem_image.mp h1
      obtain ⟨q₂, hq₂, he⟩ := mem_image.mp h2
      cases he
      exact disjoint_left.mp hq hq₁ hq₂

lemma footprint'_perm (L : Plan d) (x : Instc d) {c₁ c₂ : List (Part d x.t)}
    (hp : c₁.Perm c₂) : footprint' L x c₁ = footprint' L x c₂ := by
  induction hp with
  | nil => rfl
  | cons I _ ih => simp [footprint'_cons, ih]
  | swap I J l => simp [footprint'_cons]; ac_rfl
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A part `I` has no `.z4` deformation rows. -/
def z4FreePart {t : ℕ} (I : Part d t) : Prop :=
  ∀ q ∈ D4.rows I.recd, q.1.term ≠ .z4

/-- A placement `c` has no `.z4` deformation rows. -/
def z4Free {t : ℕ} (c : List (Part d t)) : Prop :=
  ∀ I ∈ c, z4FreePart I

lemma z4Free_nil {t : ℕ} : z4Free ([] : List (Part d t)) := fun _ h => by cases h

lemma z4Free_cons {t : ℕ} {I : Part d t} {c : List (Part d t)} :
    z4Free (I :: c) ↔ z4FreePart I ∧ z4Free c := by
  simp [z4Free]

lemma z4Free_append {t : ℕ} {c₁ c₂ : List (Part d t)} :
    z4Free (c₁ ++ c₂) ↔ z4Free c₁ ∧ z4Free c₂ := by
  simp [z4Free, or_imp, forall_and]

/-- A single part `I` is optional (non-seed): directional `.D`, zero emissions,
unmarked (`Copies.keep` empty at every time), and `.z4`-free. -/
def isOptPart (L : Plan d) (p : Par) (x : Instc d) (I : Part d x.t) : Prop :=
  I.recd.base.tkind = .D ∧ (emissions x I).isEmpty = true ∧
    (∀ k : Fin x.t, Copies.keep (ReplayScale.collect I.hist.src (ReplayScale.spans L p I.hist) k) = []) ∧
    z4FreePart I

/-- A placement `c` is purely optional (seed-free): every part satisfies `isOptPart`. -/
def isOpt (L : Plan d) (p : Par) (x : Instc d) (c : List (Part d x.t)) : Prop :=
  ∀ I ∈ c, isOptPart L p x I

lemma keep_append (l₁ l₂ : List (ReplayScale.Label d)) :
    Copies.keep (l₁ ++ l₂) = Copies.keep l₁ ++ Copies.keep l₂ := by
  unfold Copies.keep
  exact List.filterMap_append

lemma keep_owners_nil {t : ℕ} (L : Plan d) (p : Par) (k : Fin t) :
    Copies.keep (ReplayScale.owners L p ([] : List (Part d t)) k) = [] := rfl

lemma keep_owners_cons {t : ℕ} (L : Plan d) (p : Par) (I : Part d t) (c : List (Part d t))
    (k : Fin t) :
    Copies.keep (ReplayScale.owners L p (I :: c) k) =
      Copies.keep (ReplayScale.collect I.hist.src (ReplayScale.spans L p I.hist) k) ++
        Copies.keep (ReplayScale.owners L p c k) := by
  unfold ReplayScale.owners
  rw [List.flatMap_cons, keep_append]

lemma unmarked_iff_forall {t : ℕ} (L : Plan d) (p : Par) (c : List (Part d t)) :
    Fibre.unmarked L p c ↔
      ∀ I ∈ c, ∀ k : Fin t,
        Copies.keep (ReplayScale.collect I.hist.src (ReplayScale.spans L p I.hist) k) = [] := by
  induction c with
  | nil => simp [Fibre.unmarked, ReplayScale.owners, Copies.keep]
  | cons I c ih =>
    constructor
    · intro h J hJ k
      have hk := h k
      rw [keep_owners_cons, List.append_eq_nil_iff] at hk
      rcases List.mem_cons.mp hJ with rfl | hJ
      · exact hk.1
      · exact (ih.mp (fun k' => by
          have hk' := h k'
          rw [keep_owners_cons, List.append_eq_nil_iff] at hk'
          exact hk'.2)) J hJ k
    · intro h k
      rw [keep_owners_cons, h I List.mem_cons_self k, List.nil_append]
      exact ih.mpr (fun J hJ => h J (List.mem_cons_of_mem _ hJ)) k

lemma isOpt_iff (L : Plan d) (p : Par) (x : Instc d) (c : List (Part d x.t)) :
    isOpt L p x c ↔ Fibre.quiet x c = true ∧ Fibre.unmarked L p c ∧ z4Free c := by
  rw [unmarked_iff_forall]
  unfold isOpt isOptPart Fibre.quiet z4Free
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨fun I hI => ⟨(h I hI).1, (h I hI).2.1⟩,
      fun I hI => (h I hI).2.2.1, fun I hI => (h I hI).2.2.2⟩
  · rintro ⟨hq, hu, hz⟩ I hI
    exact ⟨(hq I hI).1, (hq I hI).2, hu I hI, hz I hI⟩

lemma isOpt_nil (L : Plan d) (p : Par) (x : Instc d) : isOpt L p x [] :=
  fun _ h => by cases h

lemma isOpt_append (L : Plan d) (p : Par) (x : Instc d) {c₁ c₂ : List (Part d x.t)} :
    isOpt L p x (c₁ ++ c₂) ↔ isOpt L p x c₁ ∧ isOpt L p x c₂ := by
  simp [isOpt, or_imp, forall_and]

end ExtendedSites

/-! ## 2. Exact `Fibre.raw` formula and quiet `.z4` vanishing -/

section ExactRaw

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
  (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m)

local notation "L₀" => (plan hd Q ε h)
local notation "C₀" => (D8.placements L₀ p x w)

/-- Permanent signature of an arbitrary placement list `c`, matching `Copies.signature` on
`C₀.get i`. -/
def sigOf (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t) (c : List (Part d x.t)) :
    Witness.Sig (permBare x.P w) :=
  ⟨(permBare x.P w).filter (fun j => if hj : j < x.t then
    Copies.keep (ReplayScale.owners L p c ⟨j, hj⟩) ≠ [] else False),
    mem_powerset.mpr (filter_subset _ _)⟩

lemma signature_eq_sigOf (i : Fin (C₀).length) :
    Copies.signature hd Q ε h p x w i = sigOf L₀ p x w ((C₀).get i) := rfl

/-- Explicit placement-level formula for `Fibre.raw` (depending only on the list `c`, not on
an index `i : Fin C₀.length`). -/
def rawExact (c : List (Part d x.t)) : ℂ := by
  classical
  exact mon (D8.uGrade c) u * z ^ D8.zGrade c *
    (Readers.outer L₀ p x w c η a *
      ((if (P7.Matrix.darts x (P7.matrixRows x c)).Nodup then (1 : ℂ) else 0) *
        altAgy.unitStoppedRows L₀ p x w c hd η v)) *
    Copies.scalar Q L₀ p x.P w θ c

lemma rawExact_nil : rawExact hd Q ε h p x w η a u z v θ [] = 1 := by
  classical
  have hmon : mon (D8.uGrade ([] : List (Part d x.t))) u = 1 := by
    simp [D8.uGrade, mon]
  have hz : z ^ D8.zGrade ([] : List (Part d x.t)) = 1 := by
    simp [D8.zGrade]
  have hout : Readers.outer L₀ p x w [] η a = 1 := by
    simp [Readers.outer]
  have hnd : (P7.Matrix.darts x (P7.matrixRows x ([] : List (Part d x.t)))).Nodup := by
    simp [darts_matrixRows_nil]
  have hus : altAgy.unitStoppedRows L₀ p x w [] hd η v = 1 := by
    have hord : (P7.ordered x ([] : List (Part d x.t))).length = 0 := rfl
    unfold altAgy.unitStoppedRows altAgy.unitFixedProduct
    have h1 : (∏ i : P7.Occ x ([] : List (Part d x.t)),
        altAgy.unitFixedRow L₀ p x w hd η ((P7.ordered x []).get i)) = 1 := by
      refine Finset.prod_eq_one fun i _ => Fin.elim0 (Fin.cast hord i)
    have h2 : (∏ i ∈ P7.activeReaders L₀ p x w [] hd
        (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)),
        ∑ B ∈ (D8.roots L₀ x (P7.reader x w [] hd i)).powerset,
          (D8.stoppedProb L₀ x (P7.reader x w [] hd i) (P7.deliveries x w []) B : ℂ) *
            altAgy.unitChange L₀ p x η (P7.reader x w [] hd i) B v) = 1 := by
      refine Finset.prod_eq_one fun i _ => Fin.elim0 (Fin.cast hord i)
    rw [h1, h2, mul_one]
  have hsc : Copies.scalar Q L₀ p x.P w θ [] = 1 := by
    unfold Copies.scalar
    refine Finset.prod_eq_one fun j _ => ?_
    simp [ReplayScale.owners, Copies.fixed]
  unfold rawExact
  rw [hmon, hz, hout, if_pos hnd, hus, hsc]
  ring

/-- Exact identity `Fibre.raw i = rawExact (C₀.get i)` for EVERY placement in `D8.placements`
and arbitrary `(u, z, v)` (discharging `Coherent` unconditionally via `massAgreement_rev3`). -/
theorem raw_eq_rawExact (hx : OK (L₀).K ε p x) (hw : x.P.live w) (i : Fin (C₀).length) :
    Fibre.raw hd Q ε h p x w η a u z v θ i =
      rawExact hd Q ε h p x w η a u z v θ ((C₀).get i) := by
  classical
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  have hcmem : (C₀).get i ∈ C₀ := List.get_mem C₀ i
  have hcoh := P7.coherent_of_mass L₀ p x w ((C₀).get i) hd hw hx.1 hg
    (P6.grid hd Q ε h p x).2.1.2.1 (P7.delta_le hd Q ε h) hcmem
    (altAgyR2.massAgreement_rev3 hd Q ε h p x hx)
  have hcore := Readers.core_eq p x w hd Q ε h hx hw η a u z v i (fun _ => hcoh _)
  have havg := altAgy.averagedRows_eq hd Q ε h p x w ((C₀).get i) hcmem η a v
  unfold Fibre.raw rawExact
  rw [hcore, havg]

/-- On any quiet placement `c`, if `c` has ANY `.z4` row then `unitStoppedRows = 0` identically. -/
theorem unitStoppedRows_quiet_z4_eq_zero (c : List (Part d x.t))
    (hq : Fibre.quiet x c = true) (hz : ¬ z4Free c) :
    altAgy.unitStoppedRows L₀ p x w c hd η v = 0 := by
  classical
  unfold z4Free z4FreePart at hz
  push Not at hz
  obtain ⟨I, hI, q, hq_row, hqz⟩ := hz
  have hmem_ord : (I.recd, q) ∈ P7.ordered x c :=
    List.mem_flatMap.mpr ⟨I, hI, List.mem_map.mpr ⟨q, hq_row, rfl⟩⟩
  obtain ⟨occ, hocc⟩ := List.mem_iff_get.mp hmem_ord
  unfold altAgy.unitStoppedRows
  by_cases hact : occ ∈ P7.activeReaders L₀ p x w c hd
      (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x))
  · -- Active reader on quiet placement: `deliveries = ∅`, so `B = ∅` gives `unitChange = 0`,
    -- and every `B ≠ ∅` has `stoppedProb ... ∅ B = 0`!
    suffices hsum0 :
        ∑ B ∈ (D8.roots L₀ x (P7.reader x w c hd occ)).powerset,
          (D8.stoppedProb L₀ x (P7.reader x w c hd occ) (P7.deliveries x w c) B : ℂ) *
            altAgy.unitChange L₀ p x η (P7.reader x w c hd occ) B v = 0 by
      rw [Finset.prod_eq_zero hact hsum0, mul_zero]
    refine Finset.sum_eq_zero fun B hB => ?_
    by_cases hBe : B = ∅
    · subst hBe
      rw [altAgyR2.unitChange_empty_eq_zero hd Q ε h p x η _ v, mul_zero]
    · have hprob0 : D8.stoppedProb L₀ x (P7.reader x w c hd occ) (P7.deliveries x w c) B = 0 := by
        obtain ⟨z₀, hz₀⟩ := Finset.nonempty_iff_ne_empty.mpr hBe
        have hzR : z₀ ∈ D8.roots L₀ x (P7.reader x w c hd occ) := (mem_powerset.mp hB) hz₀
        have hdel : P7.deliveries x w c = ∅ := by
          rw [P7.deliveries, Fibre.silent x w c hq]; rfl
        have hth : SCShort.ThDensOK (L₀).block.thDens := by
          obtain ⟨_, _, _, _, _, _, _, _, h1, h2, h3, h4, _, _, _⟩ :=
            ConcreteCA1.L.K2TrueAt_ok hd (D0.early_pos hd h)
          exact ⟨h1, h2, h3, h4⟩
        have hcdf0 : SCShort.thCDF (L₀).block.thDens 0 = 0 := by
          unfold SCShort.thCDF
          refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
          by_contra hne
          linarith [(hth.2.2.1 t hne).1, Set.mem_Iic.mp ht]
        unfold D8.stoppedProb
        refine Finset.prod_eq_zero hzR ?_
        rw [hdel, Finset.sum_empty, if_pos hz₀, hcdf0]
      rw [hprob0, Complex.ofReal_zero, zero_mul]
  · -- Inactive `.z4` reader: `unitFixedRow = 0`, hence `unitFixedProduct = 0`!
    have hfix0 : altAgy.unitFixedRow L₀ p x w hd η ((P7.ordered x c).get occ) = 0 := by
      unfold altAgy.unitFixedRow
      cases hi : D6.index x ((P7.ordered x c).get occ).1 ((P7.ordered x c).get occ).2 with
      | none => rfl
      | some i =>
        have hqz' : ((P7.ordered x c).get occ).2.1.term = .z4 := by rw [hocc]; exact hqz
        simp only [hqz', ↓reduceIte]
        rw [if_neg]
        · exact mul_zero _
        · intro hcond
          exact hact (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcond⟩)
    have hprod0 : altAgy.unitFixedProduct L₀ p x w c hd η = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ occ) hfix0
    rw [hprod0, zero_mul]

/-- **Exact quiet `.z4` vanishing**: any quiet placement `c ∈ D8.placements` containing a `.z4`
row has `Fibre.raw = 0` identically (for ALL `u, z, v`). -/
theorem quiet_z4_raw_zero (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (i : Fin (C₀).length) (hq : Fibre.quiet x ((C₀).get i) = true)
    (hz : ¬ z4Free ((C₀).get i)) :
    Fibre.raw hd Q ε h p x w η a u z v θ i = 0 := by
  rw [raw_eq_rawExact hd Q ε h p x w η a u z v θ hx hw i]
  unfold rawExact
  rw [unitStoppedRows_quiet_z4_eq_zero hd Q ε h p x w η v ((C₀).get i) hq hz]
  simp

open Classical in
/-- Consequently `Fibre.optional S` on `Fin (x.t + 1)` sums purely over `isOpt` (quiet, unmarked,
`.z4`-free) placements with `Fibre.footprint c ⊆ S`. -/
theorem optional_eq_isOpt (hx : OK (L₀).K ε p x) (hw : x.P.live w) (S : Finset (Fin (x.t + 1))) :
    Fibre.optional hd Q ε h p x w η a u z v θ S =
      ∑ i ∈ (univ.filter fun i : Fin (C₀).length =>
          isOpt L₀ p x ((C₀).get i) ∧ Fibre.footprint L₀ ((C₀).get i) ⊆ S),
        Fibre.raw hd Q ε h p x w η a u z v θ i := by
  classical
  simp only [Fibre.optional, Finset.sum_filter]
  refine sum_congr rfl fun i _ => ?_
  rw [isOpt_iff, Fibre.unmarked_iff hd Q ε h p x w i]
  by_cases h1 : Copies.label hd Q ε h p x w i = Fibre.blank d x.t <;>
  by_cases h2 : Copies.signature hd Q ε h p x w i = Fibre.empty (permBare x.P w) <;>
  by_cases h3 : Fibre.quiet x ((C₀).get i) = true <;>
  by_cases h4 : Fibre.footprint L₀ ((C₀).get i) ⊆ S
  · by_cases hz : z4Free ((C₀).get i)
    · simp only [List.get_eq_getElem] at h3 h4 hz ⊢
      simp [h1, h2, h3, h4, hz]
    · have hzero := quiet_z4_raw_zero hd Q ε h p x w η a u z v θ hx hw i h3 hz
      simp only [List.get_eq_getElem] at h3 h4 hz ⊢
      simp [h1, h2, h3, h4, hz, hzero]
  all_goals
    simp only [List.get_eq_getElem] at h3 h4 ⊢
    simp [h1, h2, h3, h4]

end ExactRaw

/-! ## 4. `PartEquiv` and exact multiplicative factorization of `rawExact` -/

section Factorization

variable {d m : ℕ}

/-- Record-level equivalence of two `Part`s across a `Slice.Cut` tape transport: same record,
intrinsic grade, cost, source, replay spans, cover factor, and spin-table replay value
(only `hist.steps` may differ by external steps). -/
structure PartEquiv (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
    (I J : Part d x.t) : Prop where
  recd : I.recd = J.recd
  intrinsic : I.intrinsic = J.intrinsic
  cost : I.cost = J.cost
  src : I.hist.src = J.hist.src
  spans : ReplayScale.spans L p I.hist = ReplayScale.spans L p J.hist
  cover : ∀ η : Ω L p x, D8.coverFactor L p x w η I = D8.coverFactor L p x w η J
  replay : ∀ η : Ω L p x, D9.replay L p x w η false I = D9.replay L p x w η false J

lemma PartEquiv.refl (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t) (I : Part d x.t) :
    PartEquiv L p x w I I :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩

lemma PartEquiv.symm {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t} {I J : Part d x.t}
    (h : PartEquiv L p x w I J) : PartEquiv L p x w J I :=
  ⟨h.recd.symm, h.intrinsic.symm, h.cost.symm, h.src.symm, h.spans.symm,
    fun η => (h.cover η).symm, fun η => (h.replay η).symm⟩

lemma PartEquiv.trans {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    {I J K : Part d x.t} (h1 : PartEquiv L p x w I J) (h2 : PartEquiv L p x w J K) :
    PartEquiv L p x w I K :=
  ⟨h1.recd.trans h2.recd, h1.intrinsic.trans h2.intrinsic, h1.cost.trans h2.cost,
    h1.src.trans h2.src, h1.spans.trans h2.spans,
    fun η => (h1.cover η).trans (h2.cover η), fun η => (h1.replay η).trans (h2.replay η)⟩

lemma PartEquiv.sites'_eq {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    {I J : Part d x.t} (h : PartEquiv L p x w I J) : sites' L x I = sites' L x J := by
  simp only [sites', Fibre.sites, matDartsRow, h.recd]

lemma PartEquiv.emissions_eq {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    {I J : Part d x.t} (h : PartEquiv L p x w I J) : emissions x I = emissions x J := by
  unfold emissions
  rw [h.recd]

lemma PartEquiv.isOptPart_iff {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    {I J : Part d x.t} (h : PartEquiv L p x w I J) :
    isOptPart L p x I ↔ isOptPart L p x J := by
  unfold isOptPart z4FreePart
  rw [h.recd, h.emissions_eq, h.src, h.spans]

lemma listForall2_uGrade {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    {c₁ c₂ : List (Part d x.t)} (h : List.Forall₂ (PartEquiv L p x w) c₁ c₂) :
    D8.uGrade c₁ = D8.uGrade c₂ := by
  induction h with
  | nil => rfl
  | cons hI _ ih =>
    unfold D8.uGrade at ih ⊢
    simp only [List.map_cons, List.sum_cons, hI.intrinsic, ih]

lemma listForall2_zGrade {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    {c₁ c₂ : List (Part d x.t)} (h : List.Forall₂ (PartEquiv L p x w) c₁ c₂) :
    D8.zGrade c₁ = D8.zGrade c₂ := by
  induction h with
  | nil => rfl
  | cons hI _ ih =>
    unfold D8.zGrade at ih ⊢
    simp only [List.map_cons, List.sum_cons, hI.cost, ih]

lemma listForall2_footprint' {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    {c₁ c₂ : List (Part d x.t)} (h : List.Forall₂ (PartEquiv L p x w) c₁ c₂) :
    footprint' L x c₁ = footprint' L x c₂ := by
  induction h with
  | nil => rfl
  | cons hI _ ih => simp [footprint'_cons, hI.sites'_eq, ih]

lemma listForall2_outer {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    (η : D6.Sample L p x) (a : D7.Cover L p x)
    {c₁ c₂ : List (Part d x.t)} (h : List.Forall₂ (PartEquiv L p x w) c₁ c₂) :
    Readers.outer L p x w c₁ η a = Readers.outer L p x w c₂ η a := by
  induction h with
  | nil => rfl
  | cons hI _ ih =>
    unfold Readers.outer at ih ⊢
    simp only [List.map_cons, List.prod_cons]
    rw [hI.replay, hI.cover, ih]

lemma listForall2_ordered {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    {c₁ c₂ : List (Part d x.t)} (h : List.Forall₂ (PartEquiv L p x w) c₁ c₂) :
    P7.ordered x c₁ = P7.ordered x c₂ := by
  induction h with
  | nil => rfl
  | cons hI _ ih =>
    unfold P7.ordered at ih ⊢
    simp only [List.flatMap_cons, hI.recd, ih]

lemma mem_sent_iff (x : Instc d) (w : Word d x.t) (c : List (Part d x.t)) (n : ℕ) :
    n ∈ P7.sent x w c ↔ ∃ I ∈ c, n ∈ P7.emitsAt x w I := by
  unfold P7.sent
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj⟩; exact ⟨c.get j, List.get_mem _ _, hj⟩
  · rintro ⟨I, hI, hn⟩; obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hI; exact ⟨j, hn⟩

lemma PartEquiv.emitsAt_eq {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    {I J : Part d x.t} (h : PartEquiv L p x w I J) : P7.emitsAt x w I = P7.emitsAt x w J := by
  unfold P7.emitsAt
  rw [h.emissions_eq]

lemma listForall2_deliveries {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    {c₁ c₂ : List (Part d x.t)} (h : List.Forall₂ (PartEquiv L p x w) c₁ c₂) :
    P7.deliveries x w c₁ = P7.deliveries x w c₂ := by
  have hsent : P7.sent x w c₁ = P7.sent x w c₂ := by
    ext n
    rw [mem_sent_iff, mem_sent_iff]
    induction h with
    | nil => simp
    | cons hI _ ih =>
      simp only [List.mem_cons, exists_eq_or_imp, hI.emitsAt_eq, ih]
  unfold P7.deliveries
  rw [hsent]

lemma listForall2_owners {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    {c₁ c₂ : List (Part d x.t)} (h : List.Forall₂ (PartEquiv L p x w) c₁ c₂) (k : Fin x.t) :
    ReplayScale.owners L p c₁ k = ReplayScale.owners L p c₂ k := by
  induction h with
  | nil => rfl
  | cons hI _ ih =>
    unfold ReplayScale.owners at ih ⊢
    simp only [List.flatMap_cons, hI.src, hI.spans, ih]

lemma listForall2_matrixRows {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    {c₁ c₂ : List (Part d x.t)} (h : List.Forall₂ (PartEquiv L p x w) c₁ c₂) :
    P7.matrixRows x c₁ = P7.matrixRows x c₂ := by
  unfold P7.matrixRows
  rw [listForall2_ordered h]

private lemma list_prod_fin_eq {α : Type*} (l : List α) (f : α → ℂ) :
    (∏ j : Fin l.length, f (l.get j)) = (l.map f).prod := by
  rw [← List.ofFn_getElem_eq_map, Fin.prod_ofFn]
  rfl

open Classical in
private lemma unitStoppedRows_eq_listProd (hd : 2 ≤ d) (L : Plan d) (p : Par) (x : Instc d)
    (w : Word d x.t) (η : D6.Sample L p x) (v : ℂ) (c : List (Part d x.t)) :
    altAgy.unitStoppedRows L p x w c hd η v =
      ((P7.ordered x c).map fun e =>
        altAgy.unitFixedRow L p x w hd η e *
          if P7.Active L p x w hd (P7.Matrix.env L p x η (P7.Matrix.initial L p x)) e then
            ∑ B ∈ (D8.roots L x (P7.ask x w hd e)).powerset,
              (D8.stoppedProb L x (P7.ask x w hd e) (P7.deliveries x w c) B : ℂ) *
                altAgy.unitChange L p x η (P7.ask x w hd e) B v
          else 1).prod := by
  rw [← list_prod_fin_eq, prod_mul_distrib]
  unfold altAgy.unitStoppedRows altAgy.unitFixedProduct
  congr 1
  rw [P7.activeReaders, prod_filter]
  rfl

lemma listForall2_rawExact (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t)
    (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
    (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m)
    {c₁ c₂ : List (Part d x.t)} (hEq : List.Forall₂ (PartEquiv (plan hd Q ε h) p x w) c₁ c₂) :
    rawExact hd Q ε h p x w η a u z v θ c₁ = rawExact hd Q ε h p x w η a u z v θ c₂ := by
  classical
  have hord := listForall2_ordered hEq
  have hdel := listForall2_deliveries hEq
  have hown := listForall2_owners hEq
  have hsc : Copies.scalar Q (plan hd Q ε h) p x.P w θ c₁ =
      Copies.scalar Q (plan hd Q ε h) p x.P w θ c₂ := by
    unfold Copies.scalar
    refine prod_congr rfl fun j _ => ?_
    rw [hown]
  have hus : altAgy.unitStoppedRows (plan hd Q ε h) p x w c₁ hd η v =
      altAgy.unitStoppedRows (plan hd Q ε h) p x w c₂ hd η v := by
    rw [unitStoppedRows_eq_listProd, unitStoppedRows_eq_listProd, hord, hdel]
  unfold rawExact
  rw [listForall2_uGrade hEq, listForall2_zGrade hEq, listForall2_outer η a hEq,
    listForall2_matrixRows hEq, hus, hsc]

/-! ### Permutation invariance of `rawExact` and exact splitting across `(c₁, c₂)` -/

private lemma perm_flatMap {α β : Type*} (f : α → List β) {l₁ l₂ : List α}
    (hp : l₁.Perm l₂) : (l₁.flatMap f).Perm (l₂.flatMap f) := by
  induction hp with
  | nil => exact .nil
  | cons a _ ih => simpa only [List.flatMap_cons] using ih.append_left (f a)
  | swap a b l =>
    simp only [List.flatMap_cons, ← List.append_assoc]
    exact (List.perm_append_comm).append_right _
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private lemma uGrade_perm {t : ℕ} {c₁ c₂ : List (Part d t)} (hp : c₁.Perm c₂) :
    D8.uGrade c₁ = D8.uGrade c₂ := by
  induction hp with
  | nil => rfl
  | cons I _ ih =>
    unfold D8.uGrade at ih ⊢
    simp only [List.map_cons, List.sum_cons, ih]
  | swap I J l =>
    unfold D8.uGrade
    simp only [List.map_cons, List.sum_cons]
    rcases I.intrinsic with ⟨a₁, b₁, c₁⟩
    rcases J.intrinsic with ⟨a₂, b₂, c₂⟩
    rcases (l.map Part.intrinsic).sum with ⟨a₃, b₃, c₃⟩
    ext <;> dsimp only [Prod.fst_add, Prod.snd_add] <;> omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private lemma zGrade_perm {t : ℕ} {c₁ c₂ : List (Part d t)} (hp : c₁.Perm c₂) :
    D8.zGrade c₁ = D8.zGrade c₂ :=
  (hp.map Part.cost).sum_eq

private lemma outer_perm (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
    (η : D6.Sample L p x) (a : D7.Cover L p x)
    {c₁ c₂ : List (Part d x.t)} (hp : c₁.Perm c₂) :
    Readers.outer L p x w c₁ η a = Readers.outer L p x w c₂ η a :=
  (hp.map _).prod_eq

private lemma ordered_perm (x : Instc d) {c₁ c₂ : List (Part d x.t)} (hp : c₁.Perm c₂) :
    (P7.ordered x c₁).Perm (P7.ordered x c₂) :=
  perm_flatMap _ hp

private lemma matrixRows_perm (x : Instc d) {c₁ c₂ : List (Part d x.t)} (hp : c₁.Perm c₂) :
    (P7.matrixRows x c₁).Perm (P7.matrixRows x c₂) :=
  (ordered_perm x hp).map _

private lemma darts_perm (x : Instc d) {r₁ r₂ : List RowD} (hp : r₁.Perm r₂) :
    (P7.Matrix.darts x r₁).Perm (P7.Matrix.darts x r₂) :=
  hp.filterMap _

private lemma deliveries_perm (x : Instc d) (w : Word d x.t)
    {c₁ c₂ : List (Part d x.t)} (hp : c₁.Perm c₂) :
    P7.deliveries x w c₁ = P7.deliveries x w c₂ := by
  have hsent : P7.sent x w c₁ = P7.sent x w c₂ := by
    ext n
    rw [mem_sent_iff, mem_sent_iff]
    exact ⟨fun ⟨I, hI, hn⟩ => ⟨I, hp.subset hI, hn⟩, fun ⟨I, hI, hn⟩ => ⟨I, hp.symm.subset hI, hn⟩⟩
  unfold P7.deliveries
  rw [hsent]

private lemma owners_perm {t : ℕ} (L : Plan d) (p : Par) {c₁ c₂ : List (Part d t)}
    (hp : c₁.Perm c₂) (k : Fin t) :
    (ReplayScale.owners L p c₁ k).Perm (ReplayScale.owners L p c₂ k) :=
  perm_flatMap _ hp

private lemma fixed_perm (Q : Quadrature d m) {l₁ l₂ : List (ReplayScale.Label d)}
    (hp : l₁.Perm l₂) : Copies.fixed Q l₁ = Copies.fixed Q l₂ :=
  (hp.map _).prod_eq

private lemma scalar_perm (Q : Quadrature d m) (L : Plan d) (p : Par) (x : Instc d)
    (w : Word d x.t) (θ : Fin x.t → Fin m) {c₁ c₂ : List (Part d x.t)} (hp : c₁.Perm c₂) :
    Copies.scalar Q L p x.P w θ c₁ = Copies.scalar Q L p x.P w θ c₂ := by
  unfold Copies.scalar
  refine prod_congr rfl fun j _ => ?_
  have hpo := owners_perm L p hp (Fin.rev j)
  split_ifs
  · exact congrArg Complex.ofReal (hpo.map _).prod_eq
  · exact fixed_perm Q hpo

private lemma unitStoppedRows_perm (hd : 2 ≤ d) (L : Plan d) (p : Par) (x : Instc d)
    (w : Word d x.t) (η : D6.Sample L p x) (v : ℂ)
    {c₁ c₂ : List (Part d x.t)} (hp : c₁.Perm c₂) :
    altAgy.unitStoppedRows L p x w c₁ hd η v =
      altAgy.unitStoppedRows L p x w c₂ hd η v := by
  rw [unitStoppedRows_eq_listProd, unitStoppedRows_eq_listProd, deliveries_perm x w hp]
  exact ((ordered_perm x hp).map _).prod_eq

/-- `rawExact` is completely invariant under permutations of the placement list `c`. -/
theorem rawExact_perm (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t)
    (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
    (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m)
    {c₁ c₂ : List (Part d x.t)} (hp : c₁.Perm c₂) :
    rawExact hd Q ε h p x w η a u z v θ c₁ = rawExact hd Q ε h p x w η a u z v θ c₂ := by
  classical
  have hnd : (P7.Matrix.darts x (P7.matrixRows x c₁)).Nodup ↔
      (P7.Matrix.darts x (P7.matrixRows x c₂)).Nodup :=
    (darts_perm x (matrixRows_perm x hp)).nodup_iff
  unfold rawExact
  rw [uGrade_perm hp, zGrade_perm hp, outer_perm _ _ _ _ _ _ hp,
    unitStoppedRows_perm hd _ _ _ _ _ _ hp, scalar_perm Q _ _ _ _ _ hp]
  simp only [hnd]

private lemma scalar_append (Q : Quadrature d m) (L : Plan d) (p : Par)
    (x : Instc d) (w : Word d x.t) (θ : Fin x.t → Fin m)
    (c₁ c₂ : List (Part d x.t)) :
    Copies.scalar Q L p x.P w θ (c₁ ++ c₂) =
      Copies.scalar Q L p x.P w θ c₁ * Copies.scalar Q L p x.P w θ c₂ := by
  unfold Copies.scalar
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  have hown : ReplayScale.owners L p (c₁ ++ c₂) (Fin.rev j) =
      ReplayScale.owners L p c₁ (Fin.rev j) ++ ReplayScale.owners L p c₂ (Fin.rev j) := by
    unfold ReplayScale.owners; exact List.flatMap_append
  rw [hown]
  by_cases hj : (Fin.rev j).val ∈ permBare x.P w
  · simp only [hj, ↓reduceIte, List.map_append, List.prod_append, Complex.ofReal_mul]
  · simp only [hj, ↓reduceIte, Copies.fixed, List.map_append, List.prod_append]

private lemma unitStoppedRows_append_of_opt (hd : 2 ≤ d) (L : Plan d) (p : Par) (x : Instc d)
    (w : Word d x.t) (η : D6.Sample L p x) (v : ℂ)
    (c₁ c₂ : List (Part d x.t)) (hopt : isOpt L p x c₂) :
    altAgy.unitStoppedRows L p x w (c₁ ++ c₂) hd η v =
      altAgy.unitStoppedRows L p x w c₁ hd η v * altAgy.unitStoppedRows L p x w c₂ hd η v := by
  classical
  have hq₂ : Fibre.quiet x c₂ = true := ((isOpt_iff L p x c₂).mp hopt).1
  have hz₂ : z4Free c₂ := ((isOpt_iff L p x c₂).mp hopt).2.2
  have hord : P7.ordered x (c₁ ++ c₂) = P7.ordered x c₁ ++ P7.ordered x c₂ := by
    unfold P7.ordered; exact List.flatMap_append
  have hdel : P7.deliveries x w (c₁ ++ c₂) = P7.deliveries x w c₁ := by
    have hsent : P7.sent x w (c₁ ++ c₂) = P7.sent x w c₁ := by
      have hsent2 : P7.sent x w c₂ = ∅ := Fibre.silent x w c₂ hq₂
      ext n
      rw [mem_sent_iff, mem_sent_iff]
      constructor
      · rintro ⟨I, hI, hn⟩
        rcases List.mem_append.mp hI with h1 | h2
        · exact ⟨I, h1, hn⟩
        · exfalso
          have hn2 : n ∈ P7.sent x w c₂ := (mem_sent_iff x w c₂ n).mpr ⟨I, h2, hn⟩
          rw [hsent2] at hn2; exact notMem_empty _ hn2
      · rintro ⟨I, hI, hn⟩
        exact ⟨I, List.mem_append_left _ hI, hn⟩
    unfold P7.deliveries; rw [hsent]
  have hno_act₂ : ∀ e ∈ P7.ordered x c₂,
      ¬ P7.Active L p x w hd (P7.Matrix.env L p x η (P7.Matrix.initial L p x)) e := by
    intro e he hact
    obtain ⟨I, hI, hq⟩ := List.mem_flatMap.mp he
    obtain ⟨q, hq_row, rfl⟩ := List.mem_map.mp hq
    exact hz₂ I hI q hq_row hact.2.1
  rw [unitStoppedRows_eq_listProd, unitStoppedRows_eq_listProd, unitStoppedRows_eq_listProd,
    hord, List.map_append, List.prod_append, hdel]
  refine congrArg₂ (fun a b : ℂ => a * b) rfl ?_
  refine congrArg List.prod (List.map_congr_left fun e he => ?_)
  rw [if_neg (hno_act₂ e he), if_neg (hno_act₂ e he)]

/-- Exact dart-indicator multiplicative factorization of `rawExact` on `c₁ ++ c₂` whenever `c₂` is
optional (`isOpt`): if `matDarts c₁` and `matDarts c₂` collide, `rawExact (c₁ ++ c₂) = 0`;
otherwise it equals `rawExact c₁ * rawExact c₂`. -/
theorem rawExact_append_darts (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t)
    (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
    (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m)
    {c₁ c₂ : List (Part d x.t)} (hopt : isOpt (plan hd Q ε h) p x c₂) :
    rawExact hd Q ε h p x w η a u z v θ (c₁ ++ c₂) =
      if Disjoint (matDarts x c₁) (matDarts x c₂) then
        rawExact hd Q ε h p x w η a u z v θ c₁ * rawExact hd Q ε h p x w η a u z v θ c₂
      else 0 := by
  classical
  have hnd : (P7.Matrix.darts x (P7.matrixRows x (c₁ ++ c₂))).Nodup ↔
      (P7.Matrix.darts x (P7.matrixRows x c₁)).Nodup ∧
      (P7.Matrix.darts x (P7.matrixRows x c₂)).Nodup ∧
      Disjoint (matDarts x c₁) (matDarts x c₂) := by
    rw [darts_matrixRows_append, List.nodup_append]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, h2, disjoint_left.mpr fun q hq₁ hq₂ =>
        h3 q (List.mem_toFinset.mp hq₁) q (List.mem_toFinset.mp hq₂) rfl⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, h2, fun a ha₁ b hb₂ hab => ?_⟩
      subst hab
      exact disjoint_left.mp h3 (List.mem_toFinset.mpr ha₁) (List.mem_toFinset.mpr hb₂)
  have hu : D8.uGrade (c₁ ++ c₂) = D8.uGrade c₁ + D8.uGrade c₂ := by
    simp [D8.uGrade, List.map_append, List.sum_append]
  have hz : D8.zGrade (c₁ ++ c₂) = D8.zGrade c₁ + D8.zGrade c₂ := by
    simp [D8.zGrade, List.map_append, List.sum_append]
  have hmon : mon (D8.uGrade (c₁ ++ c₂)) u = mon (D8.uGrade c₁) u * mon (D8.uGrade c₂) u := by
    rw [hu]; unfold mon; simp [pow_add]; ring
  have hout : Readers.outer (plan hd Q ε h) p x w (c₁ ++ c₂) η a =
      Readers.outer (plan hd Q ε h) p x w c₁ η a *
        Readers.outer (plan hd Q ε h) p x w c₂ η a := by
    simp [Readers.outer, List.map_append, List.prod_append]
  have hsc := scalar_append Q (plan hd Q ε h) p x w θ c₁ c₂
  have hus := unitStoppedRows_append_of_opt hd (plan hd Q ε h) p x w η v c₁ c₂ hopt
  unfold rawExact
  rw [hmon, hz, pow_add, hout, hsc, hus]
  simp only [hnd]
  by_cases h1 : (P7.Matrix.darts x (P7.matrixRows x c₁)).Nodup <;>
  by_cases h2 : (P7.Matrix.darts x (P7.matrixRows x c₂)).Nodup <;>
  by_cases h3 : Disjoint (matDarts x c₁) (matDarts x c₂)
  · simp [h1, h2, h3]; ring
  all_goals simp [h1, h2, h3]

/-- **Dart-indicator multiplicative factorization of `rawExact` under `PartEquiv`-permutation**:
if `c₂` is optional (`isOpt`) and `c` is a permutation of `c₁' ++ c₂'` with `PartEquiv` to
`(c₁, c₂)`, then `rawExact c = if Disjoint (matDarts c₁) (matDarts c₂) then rawExact c₁ * rawExact c₂ else 0`. -/
theorem rawExact_mul_of_perm_darts (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t)
    (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
    (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m)
    {c c₁ c₂ c₁' c₂' : List (Part d x.t)}
    (hopt : isOpt (plan hd Q ε h) p x c₂)
    (hp : c.Perm (c₁' ++ c₂'))
    (h₁ : List.Forall₂ (PartEquiv (plan hd Q ε h) p x w) c₁' c₁)
    (h₂ : List.Forall₂ (PartEquiv (plan hd Q ε h) p x w) c₂' c₂) :
    rawExact hd Q ε h p x w η a u z v θ c =
      if Disjoint (matDarts x c₁) (matDarts x c₂) then
        rawExact hd Q ε h p x w η a u z v θ c₁ * rawExact hd Q ε h p x w η a u z v θ c₂
      else 0 := by
  have hraw_c : rawExact hd Q ε h p x w η a u z v θ c =
      rawExact hd Q ε h p x w η a u z v θ (c₁ ++ c₂) :=
    (rawExact_perm hd Q ε h p x w η a u z v θ hp).trans
      (listForall2_rawExact hd Q ε h p x w η a u z v θ (List.rel_append h₁ h₂))
  rw [hraw_c, rawExact_append_darts hd Q ε h p x w η a u z v θ hopt]

/-- Corollary on `Site' x`: when `Disjoint (footprint' c₁) (footprint' c₂)`, the dart indicator is
automatically `true`. -/
theorem rawExact_mul_of_perm_disjoint (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t)
    (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
    (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m)
    {c c₁ c₂ c₁' c₂' : List (Part d x.t)}
    (hopt : isOpt (plan hd Q ε h) p x c₂)
    (hdisj : Disjoint (footprint' (plan hd Q ε h) x c₁) (footprint' (plan hd Q ε h) x c₂))
    (hp : c.Perm (c₁' ++ c₂'))
    (h₁ : List.Forall₂ (PartEquiv (plan hd Q ε h) p x w) c₁' c₁)
    (h₂ : List.Forall₂ (PartEquiv (plan hd Q ε h) p x w) c₂' c₂) :
    rawExact hd Q ε h p x w η a u z v θ c =
      rawExact hd Q ε h p x w η a u z v θ c₁ * rawExact hd Q ε h p x w η a u z v θ c₂ := by
  rw [rawExact_mul_of_perm_darts hd Q ε h p x w η a u z v θ hopt hp h₁ h₂,
    if_pos ((disjoint_footprint'_iff (plan hd Q ε h) x c₁ c₂).mp hdisj).2]

lemma isOpt_flatten (L : Plan d) (p : Par) (x : Instc d) {cs : List (List (Part d x.t))}
    (hcs : ∀ c ∈ cs, isOpt L p x c) : isOpt L p x cs.flatten := by
  induction cs with
  | nil => exact isOpt_nil L p x
  | cons c cs ih =>
    rw [List.flatten_cons, isOpt_append]
    exact ⟨hcs c List.mem_cons_self, ih fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc')⟩

lemma matDarts_flatten (x : Instc d) (cs : List (List (Part d x.t))) :
    matDarts x cs.flatten = cs.foldr (fun c acc => matDarts x c ∪ acc) ∅ := by
  induction cs with
  | nil => exact matDarts_nil x
  | cons c cs ih =>
    rw [List.flatten_cons, matDarts_append, ih]
    rfl

lemma mem_matDarts_flatten_iff (x : Instc d) (cs : List (List (Part d x.t))) (q : D8.Dart x) :
    q ∈ matDarts x cs.flatten ↔ ∃ c ∈ cs, q ∈ matDarts x c := by
  induction cs with
  | nil => simp [matDarts_nil]
  | cons c cs ih =>
    rw [List.flatten_cons, matDarts_append, mem_union, ih]
    simp

/-- Multi-component dart-indicator factorization for a list of optional placements `cs`:
`rawExact cs.flatten = if pairwise dart-disjoint then ∏ c ∈ cs, rawExact c else 0`. -/
theorem rawExact_flatten_opt (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t)
    (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
    (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m)
    (cs : List (List (Part d x.t)))
    (hopt : ∀ c ∈ cs, isOpt (plan hd Q ε h) p x c) :
    rawExact hd Q ε h p x w η a u z v θ cs.flatten =
      if cs.Pairwise (fun c₁ c₂ => Disjoint (matDarts x c₁) (matDarts x c₂)) then
        (cs.map (rawExact hd Q ε h p x w η a u z v θ)).prod
      else 0 := by
  classical
  induction cs with
  | nil =>
    simp [rawExact_nil]
  | cons c cs ih =>
    have hopt_tail : ∀ c' ∈ cs, isOpt (plan hd Q ε h) p x c' :=
      fun c' hc' => hopt c' (List.mem_cons_of_mem _ hc')
    rw [List.flatten_cons, rawExact_append_darts hd Q ε h p x w η a u z v θ
      (isOpt_flatten _ _ _ hopt_tail), ih hopt_tail]
    have hdj_iff : Disjoint (matDarts x c) (matDarts x cs.flatten) ↔
        ∀ c' ∈ cs, Disjoint (matDarts x c) (matDarts x c') := by
      simp only [disjoint_left, mem_matDarts_flatten_iff]
      constructor
      · intro h c' hc' q hqc hqc'; exact h hqc ⟨c', hc', hqc'⟩
      · rintro h q hqc ⟨c', hc', hqc'⟩; exact h c' hc' hqc hqc'
    simp only [List.pairwise_cons, List.map_cons, List.prod_cons, hdj_iff]
    by_cases h1 : ∀ c' ∈ cs, Disjoint (matDarts x c) (matDarts x c') <;>
    by_cases h2 : cs.Pairwise (fun c₁ c₂ => Disjoint (matDarts x c₁) (matDarts x c₂)) <;>
    simp [h1, h2]

/-- Under an order-preserving merge of `c₁'` and `c₂'` (i.e., `c₁'` is a sublist of `c` and
every element of `c₂'` is optional), `Copies.key` and `Copies.signature` depend ONLY on `c₁`! -/
lemma keep_owners_of_sublist_opt (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
    {c c₁ c₂ c₁' c₂' : List (Part d x.t)}
    (hopt : isOpt L p x c₂)
    (h₁ : List.Forall₂ (PartEquiv L p x w) c₁' c₁)
    (h₂ : List.Forall₂ (PartEquiv L p x w) c₂' c₂)
    (P : Part d x.t → Bool)
    (hf₁ : c.filter P = c₁') (hf₂ : c.filter (fun I => !P I) = c₂')
    (k : Fin x.t) :
    Copies.keep (ReplayScale.owners L p c k) = Copies.keep (ReplayScale.owners L p c₁ k) := by
  have hopt' : isOpt L p x c₂' := by
    clear hf₁ hf₂ h₁ c c₁ c₁' P
    induction h₂ with
    | nil => exact isOpt_nil L p x
    | cons hIJ _ ih =>
      intro I hI
      rcases List.mem_cons.mp hI with rfl | hI
      · exact hIJ.isOptPart_iff.mpr (hopt _ List.mem_cons_self)
      · exact ih (fun J hJ => hopt J (List.mem_cons_of_mem _ hJ)) I hI
  have hstep : Copies.keep (ReplayScale.owners L p c k) =
      Copies.keep (ReplayScale.owners L p (c.filter P) k) := by
    have hclear : ∀ I ∈ c, P I = false →
        Copies.keep (ReplayScale.collect I.hist.src (ReplayScale.spans L p I.hist) k) = [] := by
      intro I hI hP
      have hI₂ : I ∈ c₂' := by
        rw [← hf₂]; exact List.mem_filter.mpr ⟨hI, by simp [hP]⟩
      exact (hopt' I hI₂).2.2.1 k
    clear hf₁ hf₂ hopt hopt' h₁ h₂
    induction c with
    | nil => rfl
    | cons I rest ih =>
      rw [keep_owners_cons]
      cases hPI : P I with
      | true =>
        simp only [List.filter_cons, hPI, ↓reduceIte, keep_owners_cons]
        rw [ih (fun J hJ => hclear J (List.mem_cons_of_mem _ hJ))]
      | false =>
        simp only [List.filter_cons, hPI, Bool.false_eq_true, ↓reduceIte]
        rw [hclear I List.mem_cons_self hPI, List.nil_append]
        exact ih (fun J hJ => hclear J (List.mem_cons_of_mem _ hJ))
  rw [hstep, hf₁, listForall2_owners h₁ k]

lemma key_of_sublist_opt (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
    {c c₁ c₂ c₁' c₂' : List (Part d x.t)}
    (hopt : isOpt L p x c₂)
    (h₁ : List.Forall₂ (PartEquiv L p x w) c₁' c₁)
    (h₂ : List.Forall₂ (PartEquiv L p x w) c₂' c₂)
    (P : Part d x.t → Bool)
    (hf₁ : c.filter P = c₁') (hf₂ : c.filter (fun I => !P I) = c₂') :
    Copies.key L p x.P w c = Copies.key L p x.P w c₁ := by
  funext j
  unfold Copies.key
  split_ifs
  · rfl
  · exact keep_owners_of_sublist_opt L p x w hopt h₁ h₂ P hf₁ hf₂ (Fin.rev j)

lemma sigOf_of_sublist_opt (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
    {c c₁ c₂ c₁' c₂' : List (Part d x.t)}
    (hopt : isOpt L p x c₂)
    (h₁ : List.Forall₂ (PartEquiv L p x w) c₁' c₁)
    (h₂ : List.Forall₂ (PartEquiv L p x w) c₂' c₂)
    (P : Part d x.t → Bool)
    (hf₁ : c.filter P = c₁') (hf₂ : c.filter (fun I => !P I) = c₂') :
    sigOf L p x w c = sigOf L p x w c₁ := by
  ext j
  simp only [sigOf, mem_filter]
  constructor <;> rintro ⟨hj, hne⟩ <;> refine ⟨hj, ?_⟩
  · split_ifs at hne ⊢ with hlt
    rwa [← keep_owners_of_sublist_opt L p x w hopt h₁ h₂ P hf₁ hf₂ ⟨j, hlt⟩]
  · split_ifs at hne ⊢ with hlt
    rwa [keep_owners_of_sublist_opt L p x w hopt h₁ h₂ P hf₁ hf₂ ⟨j, hlt⟩]

end Factorization

end CritFPTAS.CA1V2J.P16.altAgy
end
