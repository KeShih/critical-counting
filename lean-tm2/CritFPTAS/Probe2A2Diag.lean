import CritFPTAS.sncubeFinal

/-!
# Probe 2, track A2, part (a): the cycle term `tr(KJ)` of (M2) and the zero diagonal

Probe round 2, track A2 (packet item A2 of `reports/simplify/phase0/R01-HUMAN-REVIEW-PACKET.md`).
Report: `reports/simplify/probe2/A2-lean.md`.  This file is **outside the root** (not imported by
`CritFPTAS.lean`).  It imports the root module `CritFPTAS.sncubeFinal`, which contains the proved
(M2) `CritFPTAS.SCCube.TieData.m2` and the definitions of `SCCubeDefsTies` (`TieData`, `Kmat`,
`gVec`, `class1Mass`, `M1Hyp`, `total`).  Nothing in the root is changed.

## Source

`proof/ties.md:13–16` (M1): "Components carrying two names have total matrix `K`, summing both
orientations, with `K_{i,Ji} = 0, ‖K‖_{2→2} ≤ a, ‖K‖_HS ≤ a√ℰ`."
`proof/ties.md:28`: "Oriented cycles of length `l` cost at most `tr((KJ)^l)`. For `l=1` this is
zero."
R01-B25 §4.2 (`reports/simplify/phase0/R01-ai-review-B25.md:274–280`): "one O word with
`K_{i,Ji} = k` has total `1 + k`, while `‖K‖²_HS = 2k²`."

## What is proved (all sorry-free; axioms `[propext, Classical.choice, Quot.sound]`)

* `M1HypOff`: all fields of `TieData.M1Hyp` except the zero diagonal `KJ`;
  `m1Hyp_iff`: `M1Hyp ↔ M1HypOff ∧ (∀ i, K_{i,Ji} = 0)`.
* `m2_of_zero_diag`: the instantiation of the root theorem `TieData.m2`: under `M1HypOff` and
  `K_{i,Ji} = 0`, `total F ≤ C_*^{|F|} e^{4aℰ}`.
* **The `l = 1` cycle term enters at first power** (`total_ge_trKJ`): for *every* tie datum,
  `1 + ½ tr(KJ) ≤ total ∅`, where `tr(KJ) = Σ_i K_{i,Ji}` (`trKJ`).  The proof selects the empty
  collection and each single class-3 component whose two names are a `J`-pair (`diagComps`); such a
  component is admissible alone (its name set is `{i, Ji}`, closed under `J`).
* More generally (`one_add_jclosed_le_total`): **every `J`-closed component** (nonempty name set
  closed under `J`, `jClosedComps`) is admissible alone, so `1 + Σ_{J-closed} w ≤ total ∅`, and
  under (M1) `Σ_{J-closed} w ≤ e^{4aℰ} − 1` (`jclosed_mass_le_of_M1`): a `J`-closed family must
  be paid at first power, whatever its class.
* **Two models with the same (M1) norms** on the names `(translate, word bit, role bit)`
  (`MName N`), `J` = flip the role:
  - `diagModel N k`: each class-3 component carries the two roles of one word (`K_{i,Ji} = k`);
  - `crossModel N k`: each class-3 component carries role `r` of word 0 and role `r` of word 1 of
    one translate (`K_{i,Ji} = 0`).
  Both have class-1 mass `0`, `g = 0`, `‖K‖²_HS = 4Nk²` and `‖K‖_{2→2} ≤ k`
  (`diag_hs`, `cross_hs`, `diag_opnorm`, `cross_opnorm`, …).  They differ only in the diagonal:
  `tr(KJ) = 4Nk` resp. `0` (`diag_trKJ`, `cross_trKJ`).
  - `diag_total`: the diag total is exactly `(1+k)^{2N}` (`2N` words, each contributing the factor
    `1+k`: this is the R01-B25 §4.2 illustration "one O word … total `1+k`, `‖K‖²_HS = 2k²`").
  - `cross_m2`: (M1) holds for the cross model and `TieData.m2` bounds its total by
    `C_*^{|F|} e^{4aℰ}` whenever `k ≤ a` and `4Nk² ≤ a²ℰ`.
* **Counterexample to dropping `KJ`** (`m2_fails_without_KJ`): for every `0 < a ≤ 1/2`, `ℰ ≥ 1` and
  every real `B` there is a diag model satisfying all of `M1HypOff a ℰ` with `total ∅ > B`
  (take `N = m²`, `k = a/(4m)`: `‖K‖²_HS = a²/4`, `total ≥ 1 + ma/2`); `trKJ_unbounded`: the
  same family has `tr(KJ) = ma > B` at fixed `‖K‖²_HS = a²/4`.  Hence
  `not_m2_without_KJ`: for **no** constant `C` does `M1HypOff a ℰ ⇒ total ∅ ≤ e^{Caℰ}` hold; in
  particular the conclusion of `TieData.m2` fails without `KJ`.  The same parameters give the cross
  model the bound `e^{4aℰ}` for every `m` (`cross_bounded_same_params`).

The models are abstract tie data; they say nothing about which components occur in the B-side
positive sum.  That is parts (b) and (c) (`Probe2A2Classify`, `Probe2A2Copies`).
-/

namespace CritFPTAS.Probe2A2

open Finset CritFPTAS.SCCube

section General

set_option linter.unusedSectionVars false

variable {Name Comp : Type*} [Fintype Name] [DecidableEq Name] [Fintype Comp] [DecidableEq Comp]

/-- All fields of `TieData.M1Hyp` (`proof/ties.md:9–16`) **except** the zero diagonal `KJ`. -/
structure M1HypOff (D : TieData Name Comp) (a E : ℝ) : Prop where
  ha0 : 0 < a
  ha : a ≤ 1 / 2
  hE : 1 ≤ E
  class1 : D.class1Mass ≤ a * E
  class2 : ∑ i, D.gVec i ^ 2 ≤ a ^ 2 * E
  opnorm : ∀ x y : Name → ℝ, ∑ i, ∑ j, x i * D.Kmat i j * y j ≤
    a * Real.sqrt (∑ i, x i ^ 2) * Real.sqrt (∑ j, y j ^ 2)
  hs : ∑ i, ∑ j, D.Kmat i j ^ 2 ≤ a ^ 2 * E

/-- `M1Hyp` is exactly `M1HypOff` plus the zero diagonal. -/
theorem m1Hyp_iff (D : TieData Name Comp) (a E : ℝ) :
    D.M1Hyp a E ↔ M1HypOff D a E ∧ ∀ i, D.Kmat i (D.J i) = 0 := by
  constructor
  · intro h
    exact ⟨⟨h.ha0, h.ha, h.hE, h.class1, h.class2, h.opnorm, h.hs⟩, h.KJ⟩
  · rintro ⟨h, hKJ⟩
    exact ⟨h.ha0, h.ha, h.hE, h.class1, h.class2, h.opnorm, h.hs, hKJ⟩

/-- **Instantiation of the root (M2)** (`TieData.m2`, module `sncubeFinal`): with the zero
diagonal `K_{i,Ji} = 0`, `‖K‖_{2→2} ≤ a`, `‖K‖²_HS ≤ a²ℰ` and the class-1/class-2 bounds, the
admissible total with fixed names `F` is at most `C_*^{|F|} e^{4aℰ}`. -/
theorem m2_of_zero_diag (D : TieData Name Comp) (a E : ℝ) (h : M1HypOff D a E)
    (hKJ : ∀ i, D.Kmat i (D.J i) = 0) (F : Finset Name) :
    D.total F ≤ tieCstar ^ F.card * Real.exp (4 * a * E) :=
  D.m2 a E ((m1Hyp_iff D a E).2 ⟨h, hKJ⟩) F

/-- The `l = 1` cycle term of the (M2) expansion (`ties.md:28`): `tr(KJ) = Σ_i K_{i,Ji}`. -/
noncomputable def trKJ (D : TieData Name Comp) : ℝ := ∑ i, D.Kmat i (D.J i)

open Classical in
/-- The class-3 components whose two names form a `J`-pair ("both roles of one word"). -/
noncomputable def diagComps (D : TieData Name Comp) : Finset Comp :=
  univ.filter (fun c => D.cls c = .two ∧ ∃ i ∈ D.names c, D.J i ∈ D.names c)

/-- A class-3 component containing `i` and `Ji` has name set exactly `{i, Ji}`. -/
theorem names_eq_pair (D : TieData Name Comp) {c : Comp} (hc : D.cls c = .two) {i : Name}
    (hi : i ∈ D.names c) (hJi : D.J i ∈ D.names c) : D.names c = {i, D.J i} := by
  symm
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hi
    · rw [Finset.mem_singleton.1 hx]; exact hJi
  · rw [D.two_card c hc, Finset.card_pair (D.J_ne i).symm]

/-- The diagonal part of `K` is carried by the diagonal components: `tr(KJ) ≤ 2 Σ_{diag} w`. -/
theorem trKJ_le (D : TieData Name Comp) : trKJ D ≤ 2 * ∑ c ∈ diagComps D, D.w c := by
  classical
  have hK : ∀ i, D.Kmat i (D.J i) = ∑ c, if (D.cls c = .two ∧ i ∈ D.names c ∧
      D.J i ∈ D.names c ∧ i ≠ D.J i) then D.w c else 0 := by
    intro i
    unfold TieData.Kmat
    rw [Finset.sum_filter]
  unfold trKJ
  simp_rw [hK]
  rw [Finset.sum_comm]
  have hc : ∀ c, (∑ i, if (D.cls c = .two ∧ i ∈ D.names c ∧ D.J i ∈ D.names c ∧ i ≠ D.J i)
      then D.w c else 0) ≤ if c ∈ diagComps D then 2 * D.w c else 0 := by
    intro c
    by_cases hcd : c ∈ diagComps D
    · rw [if_pos hcd]
      have h2 : D.cls c = .two := (Finset.mem_filter.1 hcd).2.1
      calc (∑ i, if (D.cls c = .two ∧ i ∈ D.names c ∧ D.J i ∈ D.names c ∧ i ≠ D.J i)
            then D.w c else 0)
          ≤ ∑ i, if i ∈ D.names c then D.w c else 0 := by
            refine Finset.sum_le_sum fun i _ => ?_
            by_cases hi : i ∈ D.names c
            · rw [if_pos hi]
              split_ifs
              · exact le_rfl
              · exact D.w_nonneg c
            · rw [if_neg hi, if_neg]
              rintro ⟨_, h, _⟩
              exact hi h
        _ = 2 * D.w c := by
            rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, D.two_card c h2,
              nsmul_eq_mul]
            norm_num
    · rw [if_neg hcd]
      refine le_of_eq (Finset.sum_eq_zero fun i _ => ?_)
      rw [if_neg]
      rintro ⟨h2, hi, hJi, _⟩
      exact hcd (Finset.mem_filter.2 ⟨Finset.mem_univ _, h2, i, hi, hJi⟩)
  calc ∑ c, ∑ i, (if (D.cls c = .two ∧ i ∈ D.names c ∧ D.J i ∈ D.names c ∧ i ≠ D.J i)
        then D.w c else 0)
      ≤ ∑ c, if c ∈ diagComps D then 2 * D.w c else 0 := Finset.sum_le_sum fun c _ => hc c
    _ = 2 * ∑ c ∈ diagComps D, D.w c := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.mul_sum]

/-- The empty collection and each single diagonal component are admissible with no fixed names, so
the total is at least `1 + Σ_{diag} w`. -/
theorem one_add_diag_le_total (D : TieData Name Comp) :
    1 + ∑ c ∈ diagComps D, D.w c ≤ D.total ∅ := by
  classical
  unfold TieData.total
  set Fam := insert (∅ : Finset Comp) ((diagComps D).image (fun c => ({c} : Finset Comp)))
    with hFam
  have hsub : Fam ⊆ (Finset.univ : Finset Comp).powerset.filter (D.Admissible ∅) := by
    intro S hS
    rcases Finset.mem_insert.1 hS with rfl | hS
    · refine Finset.mem_filter.2 ⟨Finset.empty_mem_powerset _, ?_, ?_, ?_⟩
      · intro c hc; exact absurd hc (Finset.notMem_empty c)
      · intro c hc; exact absurd hc (Finset.notMem_empty c)
      · intro i hi; simp at hi
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hS
      obtain ⟨_, h2, i₀, hi₀, hJi₀⟩ := Finset.mem_filter.1 hc
      have hpair := names_eq_pair D h2 hi₀ hJi₀
      refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.subset_univ _), ?_, ?_, ?_⟩
      · intro c₁ h₁ c₂ h₂ hne
        rw [Finset.mem_singleton.1 h₁, Finset.mem_singleton.1 h₂] at hne
        exact absurd rfl hne
      · intro c₁ _; exact Finset.disjoint_empty_right _
      · intro i hi
        simp only [Finset.empty_union, Finset.singleton_biUnion] at hi ⊢
        rw [hpair] at hi ⊢
        rcases Finset.mem_insert.1 hi with rfl | hi
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        · rw [Finset.mem_singleton.1 hi, D.J_invol]
          exact Finset.mem_insert_self _ _
  have hnotin : (∅ : Finset Comp) ∉ (diagComps D).image (fun c => ({c} : Finset Comp)) := by
    intro h
    obtain ⟨c, _, hc⟩ := Finset.mem_image.1 h
    exact Finset.singleton_ne_empty c hc
  have hFsum : ∑ S ∈ Fam, ∏ c ∈ S, D.w c = 1 + ∑ c ∈ diagComps D, D.w c := by
    rw [hFam, Finset.sum_insert hnotin, Finset.prod_empty,
      Finset.sum_image (fun c _ c' _ h => Finset.singleton_injective h)]
    simp only [Finset.prod_singleton]
  rw [← hFsum]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun S _ _ =>
    Finset.prod_nonneg fun c _ => D.w_nonneg c

open Classical in
/-- Components whose name set is nonempty and closed under `J` ("`J`-closed", derivation B §7). -/
noncomputable def jClosedComps (D : TieData Name Comp) : Finset Comp :=
  univ.filter (fun c => (D.names c).Nonempty ∧ ∀ i ∈ D.names c, D.J i ∈ D.names c)

/-- **Every `J`-closed component enters the total at first power**, whatever its class:
`1 + Σ_{J-closed} w ≤ total ∅` (each is admissible alone). -/
theorem one_add_jclosed_le_total (D : TieData Name Comp) :
    1 + ∑ c ∈ jClosedComps D, D.w c ≤ D.total ∅ := by
  classical
  unfold TieData.total
  set Fam := insert (∅ : Finset Comp) ((jClosedComps D).image (fun c => ({c} : Finset Comp)))
    with hFam
  have hsub : Fam ⊆ (Finset.univ : Finset Comp).powerset.filter (D.Admissible ∅) := by
    intro S hS
    rcases Finset.mem_insert.1 hS with rfl | hS
    · refine Finset.mem_filter.2 ⟨Finset.empty_mem_powerset _, ?_, ?_, ?_⟩
      · intro c hc; exact absurd hc (Finset.notMem_empty c)
      · intro c hc; exact absurd hc (Finset.notMem_empty c)
      · intro i hi; simp at hi
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hS
      obtain ⟨_, -, hJ⟩ := Finset.mem_filter.1 hc
      refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.subset_univ _), ?_, ?_, ?_⟩
      · intro c₁ h₁ c₂ h₂ hne
        rw [Finset.mem_singleton.1 h₁, Finset.mem_singleton.1 h₂] at hne
        exact absurd rfl hne
      · intro c₁ _; exact Finset.disjoint_empty_right _
      · intro i hi
        simp only [Finset.empty_union, Finset.singleton_biUnion] at hi ⊢
        exact hJ i hi
  have hnotin : (∅ : Finset Comp) ∉ (jClosedComps D).image (fun c => ({c} : Finset Comp)) := by
    intro h
    obtain ⟨c, _, hc⟩ := Finset.mem_image.1 h
    exact Finset.singleton_ne_empty c hc
  have hFsum : ∑ S ∈ Fam, ∏ c ∈ S, D.w c = 1 + ∑ c ∈ jClosedComps D, D.w c := by
    rw [hFam, Finset.sum_insert hnotin, Finset.prod_empty,
      Finset.sum_image (fun c _ c' _ h => Finset.singleton_injective h)]
    simp only [Finset.prod_singleton]
  rw [← hFsum]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun S _ _ =>
    Finset.prod_nonneg fun c _ => D.w_nonneg c

/-- **Necessity**: any tie datum satisfying the conclusion of (M2) at `F = ∅` has `J`-closed
first-power mass at most `e^{4aℰ} − 1`.  So a `J`-closed family (configuration D and its
variants) must be paid at first power; by Lemma JC (`CompSys.jclosed_class1`) only class 1 can
pay it. -/
theorem jclosed_mass_le_of_M1 (D : TieData Name Comp) {a E : ℝ} (h : D.M1Hyp a E) :
    ∑ c ∈ jClosedComps D, D.w c ≤ Real.exp (4 * a * E) - 1 := by
  have h1 := one_add_jclosed_le_total D
  have h2 := D.m2 a E h ∅
  rw [Finset.card_empty, pow_zero, one_mul] at h2
  linarith

/-- **The `l = 1` cycle term enters the (M2) total at first power**: for every tie datum,
`1 + ½ Σ_i K_{i,Ji} ≤ total ∅`.  No norm of `K` appears: this is the R01-B25 §4.2 mechanism. -/
theorem total_ge_trKJ (D : TieData Name Comp) : 1 + trKJ D / 2 ≤ D.total ∅ := by
  have h1 := trKJ_le D
  have h2 := one_add_diag_le_total D
  linarith

end General

/-! ## The two models -/

/-- Names `(translate, word bit, role bit)`: `N` translates of two O words. -/
abbrev MName (N : ℕ) := Fin N × Bool × Bool

/-- Components are indexed by `(translate, bit)`. -/
abbrev MComp (N : ℕ) := Fin N × Bool

/-- `J`: the other role of the same word and translate (`ties.md:7`). -/
def mJ {N : ℕ} (x : MName N) : MName N := (x.1, x.2.1, !x.2.2)

/-- The other word, same role and translate. -/
def mS {N : ℕ} (x : MName N) : MName N := (x.1, !x.2.1, x.2.2)

theorem mJ_invol {N : ℕ} : Function.Involutive (mJ (N := N)) := by
  intro x; simp [mJ]

theorem mS_invol {N : ℕ} : Function.Involutive (mS (N := N)) := by
  intro x; simp [mS]

theorem mJ_ne {N : ℕ} (x : MName N) : mJ x ≠ x := by
  rcases x with ⟨n, w, r⟩
  cases r <;> simp [mJ]

theorem mJ_ne_mS {N : ℕ} (x : MName N) : mJ x ≠ mS x := by
  rcases x with ⟨n, w, r⟩
  cases w <;> cases r <;> simp [mJ, mS]

/-- Names of the diag component `(n, w)`: the two roles of word `w` at translate `n`. -/
def diagNames {N : ℕ} (c : MComp N) : Finset (MName N) := {(c.1, c.2, false), (c.1, c.2, true)}

/-- Names of the cross component `(n, r)`: role `r` of word 0 and role `r` of word 1. -/
def crossNames {N : ℕ} (c : MComp N) : Finset (MName N) := {(c.1, false, c.2), (c.1, true, c.2)}

theorem mem_diagNames {N : ℕ} (c : MComp N) (x : MName N) :
    x ∈ diagNames c ↔ (x.1, x.2.1) = c := by
  rcases x with ⟨n, w, r⟩
  rcases c with ⟨m, v⟩
  cases r <;> simp [diagNames, Prod.ext_iff, and_comm]

theorem mem_crossNames {N : ℕ} (c : MComp N) (x : MName N) :
    x ∈ crossNames c ↔ (x.1, x.2.2) = c := by
  rcases x with ⟨n, w, r⟩
  rcases c with ⟨m, v⟩
  cases w <;> simp [crossNames, Prod.ext_iff, and_comm]

/-- The diag model: every component is class 3 with weight `k` and carries both roles of one word. -/
def diagModel (N : ℕ) (k : ℝ) (hk : 0 ≤ k) : TieData (MName N) (MComp N) where
  J := mJ
  J_invol := mJ_invol
  J_ne := mJ_ne
  cls := fun _ => .two
  names := diagNames
  w := fun _ => k
  w_nonneg := fun _ => hk
  one_card := fun _ h => by cases h
  two_card := fun c _ => by
    rw [diagNames, Finset.card_pair]
    simp

/-- The cross model: every component is class 3 with weight `k` and carries role `r` of the two
words of one translate.  Same `J`. -/
def crossModel (N : ℕ) (k : ℝ) (hk : 0 ≤ k) : TieData (MName N) (MComp N) where
  J := mJ
  J_invol := mJ_invol
  J_ne := mJ_ne
  cls := fun _ => .two
  names := crossNames
  w := fun _ => k
  w_nonneg := fun _ => hk
  one_card := fun _ h => by cases h
  two_card := fun c _ => by
    rw [crossNames, Finset.card_pair]
    simp

section ModelFacts

set_option linter.unusedSectionVars false

variable {Name Comp : Type*} [Fintype Name] [DecidableEq Name] [Fintype Comp] [DecidableEq Comp]

/-- `K` of a tie datum whose components are the two-element fibres of a map `p`. -/
theorem Kmat_fiber (D : TieData Name Comp) (p : Name → Comp) (k : ℝ)
    (hcls : ∀ c, D.cls c = .two) (hmem : ∀ c x, x ∈ D.names c ↔ p x = c)
    (hw : ∀ c, D.w c = k) (x y : Name) :
    D.Kmat x y = if p x = p y ∧ x ≠ y then k else 0 := by
  classical
  unfold TieData.Kmat
  rw [Finset.sum_filter]
  simp only [hcls, hmem, hw, true_and]
  split_ifs with h
  · rw [Finset.sum_eq_single (p x)]
    · rw [if_pos ⟨rfl, h.1.symm, h.2⟩]
    · intro c _ hc
      rw [if_neg]
      rintro ⟨h1, _⟩
      exact hc h1.symm
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · refine Finset.sum_eq_zero fun c _ => ?_
    rw [if_neg]
    rintro ⟨h1, h2, h3⟩
    exact h ⟨h1.trans h2.symm, h3⟩

/-- Operator bound for `K = k·P_σ`, `σ` a permutation: `xᵀKy ≤ k‖x‖‖y‖ ≤ a‖x‖‖y‖`. -/
theorem opnorm_perm (σ : Equiv.Perm Name) (K : Name → Name → ℝ) (k a : ℝ) (hk : 0 ≤ k)
    (hka : k ≤ a) (hK : ∀ x y, K x y = if y = σ x then k else 0) (x y : Name → ℝ) :
    ∑ i, ∑ j, x i * K i j * y j ≤ a * Real.sqrt (∑ i, x i ^ 2) * Real.sqrt (∑ j, y j ^ 2) := by
  have e : ∑ i, ∑ j, x i * K i j * y j = k * ∑ i, x i * y (σ i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [hK]
    rw [Finset.sum_eq_single (σ i)]
    · rw [if_pos rfl]; ring
    · intro j _ hj; rw [if_neg hj]; ring
    · intro h; exact absurd (Finset.mem_univ _) h
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ x (fun i => y (σ i))
  have hperm : ∑ i, y (σ i) ^ 2 = ∑ j, y j ^ 2 := Equiv.sum_comp σ (fun j => y j ^ 2)
  rw [hperm] at hcs
  have hn : 0 ≤ Real.sqrt (∑ i, x i ^ 2) * Real.sqrt (∑ j, y j ^ 2) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [e, mul_assoc]
  calc k * ∑ i, x i * y (σ i) ≤ k * (Real.sqrt (∑ i, x i ^ 2) * Real.sqrt (∑ j, y j ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs hk
    _ ≤ a * (Real.sqrt (∑ i, x i ^ 2) * Real.sqrt (∑ j, y j ^ 2)) :=
        mul_le_mul_of_nonneg_right hka hn

/-- Hilbert–Schmidt square of `K = k·P_σ`: `Σ_{ij} K²_{ij} = |Name|·k²`. -/
theorem hs_perm (σ : Name → Name) (K : Name → Name → ℝ) (k : ℝ)
    (hK : ∀ x y, K x y = if y = σ x then k else 0) :
    ∑ i, ∑ j, K i j ^ 2 = (Fintype.card Name : ℝ) * k ^ 2 := by
  simp_rw [hK]
  have : ∀ i, ∑ j, (if j = σ i then k else 0) ^ 2 = k ^ 2 := by
    intro i
    rw [Finset.sum_eq_single (σ i)]
    · rw [if_pos rfl]
    · intro j _ hj; rw [if_neg hj]; ring
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [this]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- No class-1 components: class-1 mass zero. -/
theorem class1Mass_eq_zero (D : TieData Name Comp) (hcls : ∀ c, D.cls c = .two) :
    D.class1Mass = 0 := by
  classical
  unfold TieData.class1Mass
  refine Finset.sum_eq_zero fun c hc => ?_
  have := (Finset.mem_filter.1 hc).2
  rw [hcls c] at this
  cases this

/-- No class-2 components: `g = 0`. -/
theorem gVec_eq_zero (D : TieData Name Comp) (hcls : ∀ c, D.cls c = .two) (i : Name) :
    D.gVec i = 0 := by
  classical
  unfold TieData.gVec
  refine Finset.sum_eq_zero fun c hc => ?_
  have := (Finset.mem_filter.1 hc).2.1
  rw [hcls c] at this
  cases this

end ModelFacts

section Models

variable (N : ℕ) (k : ℝ) (hk : 0 ≤ k)

theorem card_MName : Fintype.card (MName N) = 4 * N := by
  simp [Fintype.card_prod, Fintype.card_bool]
  ring

theorem diag_Kmat (x y : MName N) :
    (diagModel N k hk).Kmat x y = if y = mJ x then k else 0 := by
  rw [Kmat_fiber (diagModel N k hk) (fun x => (x.1, x.2.1)) k (fun _ => rfl)
    (fun c x => mem_diagNames c x) (fun _ => rfl)]
  congr 1
  rcases x with ⟨n, w, r⟩
  rcases y with ⟨m, v, s⟩
  apply propext
  cases r <;> cases s <;> cases w <;> cases v <;> simp [mJ, Prod.ext_iff, eq_comm]

theorem cross_Kmat (x y : MName N) :
    (crossModel N k hk).Kmat x y = if y = mS x then k else 0 := by
  rw [Kmat_fiber (crossModel N k hk) (fun x => (x.1, x.2.2)) k (fun _ => rfl)
    (fun c x => mem_crossNames c x) (fun _ => rfl)]
  congr 1
  rcases x with ⟨n, w, r⟩
  rcases y with ⟨m, v, s⟩
  apply propext
  cases r <;> cases s <;> cases w <;> cases v <;> simp [mS, Prod.ext_iff, eq_comm]

theorem diag_hs : ∑ i, ∑ j, (diagModel N k hk).Kmat i j ^ 2 = 4 * N * k ^ 2 := by
  rw [hs_perm mJ _ k (diag_Kmat N k hk), card_MName]
  push_cast; ring

theorem cross_hs : ∑ i, ∑ j, (crossModel N k hk).Kmat i j ^ 2 = 4 * N * k ^ 2 := by
  rw [hs_perm mS _ k (cross_Kmat N k hk), card_MName]
  push_cast; ring

theorem diag_opnorm (a : ℝ) (hka : k ≤ a) (x y : MName N → ℝ) :
    ∑ i, ∑ j, x i * (diagModel N k hk).Kmat i j * y j ≤
      a * Real.sqrt (∑ i, x i ^ 2) * Real.sqrt (∑ j, y j ^ 2) :=
  opnorm_perm (Function.Involutive.toPerm _ mJ_invol) _ k a hk hka (diag_Kmat N k hk) x y

theorem cross_opnorm (a : ℝ) (hka : k ≤ a) (x y : MName N → ℝ) :
    ∑ i, ∑ j, x i * (crossModel N k hk).Kmat i j * y j ≤
      a * Real.sqrt (∑ i, x i ^ 2) * Real.sqrt (∑ j, y j ^ 2) :=
  opnorm_perm (Function.Involutive.toPerm _ mS_invol) _ k a hk hka (cross_Kmat N k hk) x y

theorem diag_class1 : (diagModel N k hk).class1Mass = 0 :=
  class1Mass_eq_zero _ fun _ => rfl

theorem cross_class1 : (crossModel N k hk).class1Mass = 0 :=
  class1Mass_eq_zero _ fun _ => rfl

theorem diag_gVec (i : MName N) : (diagModel N k hk).gVec i = 0 :=
  gVec_eq_zero _ (fun _ => rfl) i

theorem cross_gVec (i : MName N) : (crossModel N k hk).gVec i = 0 :=
  gVec_eq_zero _ (fun _ => rfl) i

/-- The diagonal of the diag model: `tr(KJ) = 4Nk`. -/
theorem diag_trKJ : trKJ (diagModel N k hk) = 4 * N * k := by
  unfold trKJ
  have : ∀ i, (diagModel N k hk).Kmat i ((diagModel N k hk).J i) = k := by
    intro i
    rw [diag_Kmat]
    exact if_pos rfl
  simp_rw [this]
  rw [Finset.sum_const, Finset.card_univ, card_MName, nsmul_eq_mul]
  push_cast; ring

/-- The cross model has zero diagonal: `K_{i,Ji} = 0`. -/
theorem cross_KJ (i : MName N) : (crossModel N k hk).Kmat i ((crossModel N k hk).J i) = 0 := by
  rw [cross_Kmat]
  exact if_neg (mJ_ne_mS i)

theorem cross_trKJ : trKJ (crossModel N k hk) = 0 := by
  unfold trKJ
  simp_rw [cross_KJ]
  simp

/-- Every collection of diag components is admissible with no fixed names. -/
theorem diag_admissible (S : Finset (MComp N)) : (diagModel N k hk).Admissible ∅ S := by
  refine ⟨?_, ?_, ?_⟩
  · intro c _ c' _ hne
    refine Finset.disjoint_left.2 fun x hx hx' => hne ?_
    have h1 := (mem_diagNames c x).1 hx
    have h2 := (mem_diagNames c' x).1 hx'
    exact h1.symm.trans h2
  · intro c _; exact Finset.disjoint_empty_right _
  · intro i hi
    simp only [Finset.empty_union, Finset.mem_biUnion] at hi ⊢
    obtain ⟨c, hc, hic⟩ := hi
    refine ⟨c, hc, ?_⟩
    have h1 := (mem_diagNames c i).1 hic
    exact (mem_diagNames c _).2 h1

/-- **The R01-B25 §4.2 illustration, exactly**: the diag total is `(1+k)^{2N}`, one factor `1+k`
per O word, while `‖K‖²_HS = 4Nk² = 2k² · (2N words)` (`diag_hs`). -/
theorem diag_total : (diagModel N k hk).total ∅ = (1 + k) ^ (2 * N) := by
  classical
  unfold TieData.total
  rw [Finset.filter_true_of_mem (fun S _ => diag_admissible N k hk S)]
  have : ∑ S ∈ (Finset.univ : Finset (MComp N)).powerset, ∏ c ∈ S, (diagModel N k hk).w c =
      ∏ c ∈ (Finset.univ : Finset (MComp N)), (1 + (diagModel N k hk).w c) :=
    (Finset.prod_one_add _).symm
  rw [this]
  simp only [diagModel, Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool]
  ring_nf

/-- The cross model satisfies the full (M1), zero diagonal included, when `k ≤ a` and
`4Nk² ≤ a²ℰ`. -/
theorem cross_M1 (a E : ℝ) (ha0 : 0 < a) (ha : a ≤ 1 / 2) (hE : 1 ≤ E) (hka : k ≤ a)
    (hHS : 4 * N * k ^ 2 ≤ a ^ 2 * E) : (crossModel N k hk).M1Hyp a E where
  ha0 := ha0
  ha := ha
  hE := hE
  class1 := by rw [cross_class1]; positivity
  class2 := by simp_rw [cross_gVec]; simp; positivity
  opnorm := cross_opnorm N k hk a hka
  hs := by rw [cross_hs]; exact hHS
  KJ := cross_KJ N k hk

/-- **(M2) applies to the cross model** (instantiation of the root `TieData.m2`). -/
theorem cross_m2 (a E : ℝ) (ha0 : 0 < a) (ha : a ≤ 1 / 2) (hE : 1 ≤ E) (hka : k ≤ a)
    (hHS : 4 * N * k ^ 2 ≤ a ^ 2 * E) (F : Finset (MName N)) :
    (crossModel N k hk).total F ≤ tieCstar ^ F.card * Real.exp (4 * a * E) :=
  (crossModel N k hk).m2 a E (cross_M1 N k hk a E ha0 ha hE hka hHS) F

/-- The diag model satisfies every field of (M1) except the zero diagonal. -/
theorem diag_M1Off (a E : ℝ) (ha0 : 0 < a) (ha : a ≤ 1 / 2) (hE : 1 ≤ E) (hka : k ≤ a)
    (hHS : 4 * N * k ^ 2 ≤ a ^ 2 * E) : M1HypOff (diagModel N k hk) a E where
  ha0 := ha0
  ha := ha
  hE := hE
  class1 := by rw [diag_class1]; positivity
  class2 := by simp_rw [diag_gVec]; simp; positivity
  opnorm := diag_opnorm N k hk a hka
  hs := by rw [diag_hs]; exact hHS

end Models

/-! ## The counterexample to dropping `K_{i,Ji} = 0` -/

/-- **Without the zero diagonal, (M1) controls nothing.**  For every `0 < a ≤ 1/2`, `ℰ ≥ 1` and
every bound `B`, some diag model satisfies all of `M1HypOff a ℰ` (class-1 mass `0`, `g = 0`,
`‖K‖_{2→2} ≤ a`, `‖K‖²_HS ≤ a²ℰ`) and has `total ∅ > B`.  Parameters: `N = m²`, `k = a/(4m)`, so
`‖K‖²_HS = a²/4` while `total = (1+k)^{2N} ≥ 1 + 2Nk = 1 + ma/2`.  The cross model with the same
parameters satisfies (M1) and has `total ≤ e^{4aℰ}` (`cross_bounded_same_params`). -/
theorem m2_fails_without_KJ (a E : ℝ) (ha0 : 0 < a) (ha : a ≤ 1 / 2) (hE : 1 ≤ E) (B : ℝ) :
    ∃ (N : ℕ) (k : ℝ) (hk : 0 ≤ k), M1HypOff (diagModel N k hk) a E ∧
      ∑ i, ∑ j, (diagModel N k hk).Kmat i j ^ 2 = a ^ 2 / 4 ∧ trKJ (diagModel N k hk) = 4 * N * k ∧
      B < (diagModel N k hk).total ∅ := by
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (2 * (B - 1) / a)
  set m : ℕ := m₀ + 1 with hm
  have hm1 : (1 : ℝ) ≤ m := by rw [hm]; push_cast; linarith [(Nat.cast_nonneg m₀ : (0 : ℝ) ≤ m₀)]
  have hmpos : (0 : ℝ) < m := by linarith
  have hmgt : 2 * (B - 1) / a < m := by
    rw [hm]; push_cast; linarith
  set k : ℝ := a / (4 * m) with hkdef
  have hk : 0 ≤ k := by positivity
  have hka : k ≤ a := by
    rw [hkdef, div_le_iff₀ (by positivity)]
    nlinarith
  have hNk : (((m ^ 2 : ℕ) : ℝ)) * k = m * a / 4 := by
    rw [hkdef]; push_cast; field_simp
  have hNk2 : 4 * (((m ^ 2 : ℕ) : ℝ)) * k ^ 2 = a ^ 2 / 4 := by
    rw [hkdef]; push_cast; field_simp
  refine ⟨m ^ 2, k, hk, ?_, ?_, diag_trKJ _ k hk, ?_⟩
  · refine diag_M1Off _ k hk a E ha0 ha hE hka ?_
    rw [hNk2]
    nlinarith [sq_nonneg a]
  · rw [diag_hs, hNk2]
  · rw [diag_total]
    have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ k by linarith) (2 * m ^ 2)
    have hB : B < 1 + m * a / 2 := by
      have := (div_lt_iff₀ ha0).1 hmgt
      linarith
    have : ((2 * m ^ 2 : ℕ) : ℝ) * k = m * a / 2 := by
      have h' : ((2 * m ^ 2 : ℕ) : ℝ) = 2 * (((m ^ 2 : ℕ) : ℝ)) := by push_cast; ring
      rw [h', mul_assoc, hNk]; ring
    linarith

/-- **`tr(KJ)` is not controlled by the other (M1) quantities**: under `M1HypOff a ℰ` (class-1
mass, `‖g‖`, `‖K‖_{2→2}`, `‖K‖_HS` all bounded) the first-power cycle term `Σ_i K_{i,Ji}` can
exceed any bound `B`, with `‖K‖²_HS = a²/4` fixed. -/
theorem trKJ_unbounded (a E : ℝ) (ha0 : 0 < a) (ha : a ≤ 1 / 2) (hE : 1 ≤ E) (B : ℝ) :
    ∃ (N : ℕ) (k : ℝ) (hk : 0 ≤ k), M1HypOff (diagModel N k hk) a E ∧
      ∑ i, ∑ j, (diagModel N k hk).Kmat i j ^ 2 = a ^ 2 / 4 ∧ B < trKJ (diagModel N k hk) := by
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (B / a)
  set m : ℕ := m₀ + 1 with hm
  have hm1 : (1 : ℝ) ≤ m := by rw [hm]; push_cast; linarith [(Nat.cast_nonneg m₀ : (0 : ℝ) ≤ m₀)]
  have hmpos : (0 : ℝ) < m := by linarith
  have hmgt : B / a < m := by rw [hm]; push_cast; linarith
  set k : ℝ := a / (4 * m) with hkdef
  have hk : 0 ≤ k := by positivity
  have hka : k ≤ a := by
    rw [hkdef, div_le_iff₀ (by positivity)]
    nlinarith
  have hNk2 : 4 * (((m ^ 2 : ℕ) : ℝ)) * k ^ 2 = a ^ 2 / 4 := by
    rw [hkdef]; push_cast; field_simp
  refine ⟨m ^ 2, k, hk, ?_, ?_, ?_⟩
  · refine diag_M1Off _ k hk a E ha0 ha hE hka ?_
    rw [hNk2]
    nlinarith [sq_nonneg a]
  · rw [diag_hs, hNk2]
  · rw [diag_trKJ]
    have : 4 * (((m ^ 2 : ℕ) : ℝ)) * k = m * a := by
      rw [hkdef]; push_cast; field_simp
    rw [this]
    have := (div_lt_iff₀ ha0).1 hmgt
    linarith

/-- **The hypothesis `KJ` cannot be dropped from the root (M2)**: for no constant `C` is it true
that `M1HypOff a ℰ` (all of (M1) except `K_{i,Ji} = 0`) implies `total ∅ ≤ e^{Caℰ}`; in
particular (`C = 4`) the conclusion `total ∅ ≤ C_*^{|∅|} e^{4aℰ}` of `TieData.m2` fails. -/
theorem not_m2_without_KJ (C : ℝ) :
    ¬ ∀ (N : ℕ) (D : TieData (MName N) (MComp N)) (a E : ℝ), M1HypOff D a E →
      D.total ∅ ≤ tieCstar ^ (∅ : Finset (MName N)).card * Real.exp (C * a * E) := by
  intro h
  obtain ⟨N, k, hk, hM, -, -, hB⟩ := m2_fails_without_KJ (1 / 2) 1 (by norm_num) le_rfl le_rfl
    (Real.exp (C * (1 / 2) * 1))
  have := h N (diagModel N k hk) (1 / 2) 1 hM
  rw [Finset.card_empty, pow_zero, one_mul] at this
  linarith

/-- The contrast: with the parameters of `m2_fails_without_KJ` (`N = m²`, `k = a/(4m)`), the cross
model, which has the same class-1 mass, `g`, `‖K‖_HS` and operator bound and differs only in
having zero diagonal, satisfies (M2) with the bound `e^{4aℰ}` for every `m ≥ 1`. -/
theorem cross_bounded_same_params (a E : ℝ) (ha0 : 0 < a) (ha : a ≤ 1 / 2) (hE : 1 ≤ E)
    (m : ℕ) (hm : 1 ≤ m) :
    (crossModel (m ^ 2) (a / (4 * m)) (by positivity)).total ∅ ≤ Real.exp (4 * a * E) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < m := by linarith
  have hka : a / (4 * m) ≤ a := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hHS : 4 * (((m ^ 2 : ℕ) : ℝ)) * (a / (4 * m)) ^ 2 ≤ a ^ 2 * E := by
    have : 4 * (((m ^ 2 : ℕ) : ℝ)) * (a / (4 * m)) ^ 2 = a ^ 2 / 4 := by
      push_cast; field_simp
    rw [this]
    nlinarith [sq_nonneg a]
  have := cross_m2 (m ^ 2) (a / (4 * m)) (by positivity) a E ha0 ha hE hka hHS ∅
  rwa [Finset.card_empty, pow_zero, one_mul] at this

end CritFPTAS.Probe2A2
