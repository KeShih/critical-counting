import CritFPTAS.SCCubeDefsTies

/-!
# sncube node M2-STEP (`TieData.m2_step`), round 1

Workstream `sncube`; design log `reports/SCCUBE-design.md` §10.2 row 12, hint §10.3.12.
Frozen statement: `SCCubeTies.lean:61` (`CritFPTAS.SCCube.TieData.m2_step`).  No `may_assume`.

Source (`proof/ties.md` §1): "For the proof first sum connected groups under the ties containing
only components of classes 2 and 3." and "Each name occurs at most once".

Proof.  Write `Z(T) = total23 T` as the sum of `∏_{c ∈ Sel} w_c` over the selections `Sel` of
non-`abs` components admissible for the fixed set `T`, and split by `x ∈ names(Sel)`.

* `x ∉ names(Sel)`: then `J x ∉ T ∪ names(Sel)` (closure would put `x = J (J x)` there), so this
  part is empty when `J x ∈ T`, and otherwise `Sel` is admissible for `T ∪ {x, J x}`.
* `x ∈ names(Sel)`: bound `∏_{Sel} w` by `Σ_{c ∈ Sel, x ∈ names c} ∏_{Sel} w` (at least one such
  `c`, nonnegative terms; uniqueness is not needed for `≤`), exchange the two sums, and for a fixed
  component `c ∋ x` map `Sel ↦ Sel.erase c` (injective on selections containing `c`) into the
  selections admissible for `T ∪ names c`: the selections through `c` cost at most
  `w_c · Z(T ∪ names c)`.  A selected `c` is not `abs` and its names avoid `T`; `names c = {x}`
  (class 2) or `names c = {x, y}`, `y ≠ x`, `y ∉ T` (class 3).  Summing over `c`, the class-2 weights
  add up to `gVec x` and, for each `y ∉ T`, the class-3 weights through `{x, y}` to `Kmat x y`
  (both by `Finset.sum_filter` on the definitions).

Reused (Mathlib): `Finset.sum_filter_add_sum_filter_not`, `Finset.sum_comm'`, `Finset.sum_comm`,
`Finset.sum_filter`, `Finset.sum_image`, `Finset.mul_prod_erase`, `Finset.insert_erase`,
`Finset.biUnion_insert`, `Finset.card_eq_one`, `Finset.card_eq_two`, `Finset.pair_comm`,
`Finset.single_le_sum`, `Finset.sum_le_sum_of_subset_of_nonneg`, `Finset.sum_le_sum`,
`Finset.sum_mul`, `Finset.mul_sum`, `Finset.sum_add_distrib`, `Finset.prod_nonneg`.  Reused (bundle):
`TieData.Admissible`, `TieData.total23`, `TieData.gVec`, `TieData.Kmat`, `TieData.J_invol`,
`TieData.one_card`, `TieData.two_card`, `TieData.w_nonneg` (`SCCubeDefsTies`); the regrouping
pattern of `TieData.m2_split`.

Helpers live in `CritFPTAS.SCCube.N_m2_step`.  The node theorem `m2_step_node` has the template
signature (`frozen-snapshots/sncube/plan/SCCubeNodeTemplates.lean`), and `m2_step_proof` restates
it verbatim with the frozen type of `m2_step`.
-/

namespace CritFPTAS.SCCube

open Finset

namespace N_m2_step

variable {Name Comp : Type*} [Fintype Name] [DecidableEq Name] [Fintype Comp] [DecidableEq Comp]
variable (D : TieData Name Comp)

open Classical in
/-- The index set of `total23 F`: selections of non-`abs` components admissible for `F`. -/
noncomputable def sels (F : Finset Name) : Finset (Finset Comp) :=
  ((Finset.univ : Finset Comp).filter (fun c => D.cls c ≠ .abs)).powerset.filter (D.Admissible F)

omit [Fintype Name] [DecidableEq Comp] in
theorem total23_eq (F : Finset Name) :
    D.total23 F = ∑ Sel ∈ sels D F, ∏ c ∈ Sel, D.w c := rfl

omit [Fintype Name] [DecidableEq Comp] in
theorem mem_sels {F : Finset Name} {Sel : Finset Comp} :
    Sel ∈ sels D F ↔ (∀ c ∈ Sel, D.cls c ≠ .abs) ∧ D.Admissible F Sel := by
  simp only [sels, Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff, Finset.mem_univ,
    true_and]

omit [Fintype Name] [DecidableEq Comp] in
theorem total23_nonneg (F : Finset Name) : 0 ≤ D.total23 F :=
  Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun c _ => D.w_nonneg c

omit [Fintype Name] [DecidableEq Comp] in
/-- A sum over selections that are all admissible for `F` is at most `total23 F`. -/
theorem sum_le_total23 (F : Finset Name) (Q : Finset (Finset Comp))
    (hQ : ∀ Sel ∈ Q, Sel ∈ sels D F) :
    ∑ Sel ∈ Q, ∏ c ∈ Sel, D.w c ≤ D.total23 F := by
  rw [total23_eq]
  exact Finset.sum_le_sum_of_subset_of_nonneg hQ
    (fun _ _ _ => Finset.prod_nonneg fun c _ => D.w_nonneg c)

omit [Fintype Name] [DecidableEq Comp] in
/-- The selections avoiding `x`: none if `J x ∈ T`, otherwise admissible for `T ∪ {x, J x}`. -/
theorem caseA (T : Finset Name) (x : Name) (hx : x ∉ T) :
    ∑ Sel ∈ (sels D T).filter (fun Sel => x ∉ Sel.biUnion D.names), ∏ c ∈ Sel, D.w c ≤
      (if D.J x ∈ T then 0 else D.total23 (T ∪ {x, D.J x})) := by
  have hJx : ∀ Sel ∈ (sels D T).filter (fun Sel => x ∉ Sel.biUnion D.names),
      D.J x ∉ T ∪ Sel.biUnion D.names := by
    intro Sel hSel hmem
    obtain ⟨hS, hxN⟩ := Finset.mem_filter.1 hSel
    obtain ⟨-, -, -, hJ⟩ := (mem_sels D).1 hS
    have h := hJ _ hmem
    rw [D.J_invol] at h
    rcases Finset.mem_union.1 h with h' | h'
    · exact hx h'
    · exact hxN h'
  split_ifs with hJT
  · refine le_of_eq (Finset.sum_eq_zero fun Sel hSel => ?_)
    exact absurd (Finset.mem_union_left _ hJT) (hJx Sel hSel)
  · refine sum_le_total23 D _ _ fun Sel hSel => ?_
    have hJ' := hJx Sel hSel
    obtain ⟨hS, hxN⟩ := Finset.mem_filter.1 hSel
    obtain ⟨hcls, hdisj, hF, hJ⟩ := (mem_sels D).1 hS
    refine (mem_sels D).2 ⟨hcls, hdisj, ?_, ?_⟩
    · intro c hc
      rw [Finset.disjoint_left]
      intro i hi hiF
      have hiN : i ∈ Sel.biUnion D.names := Finset.mem_biUnion.2 ⟨c, hc, hi⟩
      rcases Finset.mem_union.1 hiF with h | h
      · exact Finset.disjoint_left.1 (hF c hc) hi h
      · rcases Finset.mem_insert.1 h with h' | h'
        · exact hxN (h' ▸ hiN)
        · exact hJ' (Finset.mem_union_right _ (Finset.mem_singleton.1 h' ▸ hiN))
    · intro i hi
      have hxin : x ∈ T ∪ {x, D.J x} := Finset.mem_union_right _ (Finset.mem_insert_self _ _)
      have hJxin : D.J x ∈ T ∪ {x, D.J x} :=
        Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      rcases Finset.mem_union.1 hi with h | h
      · rcases Finset.mem_union.1 h with h1 | h1
        · rcases Finset.mem_union.1 (hJ i (Finset.mem_union_left _ h1)) with h2 | h2
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ h2)
          · exact Finset.mem_union_right _ h2
        · rcases Finset.mem_insert.1 h1 with h2 | h2
          · rw [h2]; exact Finset.mem_union_left _ hJxin
          · rw [Finset.mem_singleton.1 h2, D.J_invol]; exact Finset.mem_union_left _ hxin
      · rcases Finset.mem_union.1 (hJ i (Finset.mem_union_right _ h)) with h2 | h2
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ h2)
        · exact Finset.mem_union_right _ h2

omit [Fintype Name] in
/-- The selections through a fixed component `c` cost at most `w_c · Z(T ∪ names c)`
(remove `c`). -/
theorem through_le (T : Finset Name) (c : Comp) (Q : Finset (Finset Comp))
    (hQ : ∀ Sel ∈ Q, Sel ∈ sels D T ∧ c ∈ Sel) :
    ∑ Sel ∈ Q, ∏ c' ∈ Sel, D.w c' ≤ D.w c * D.total23 (T ∪ D.names c) := by
  calc ∑ Sel ∈ Q, ∏ c' ∈ Sel, D.w c'
      = ∑ Sel ∈ Q, D.w c * ∏ c' ∈ Sel.erase c, D.w c' :=
        Finset.sum_congr rfl fun Sel hSel => (Finset.mul_prod_erase Sel D.w (hQ Sel hSel).2).symm
    _ = D.w c * ∑ Sel ∈ Q, ∏ c' ∈ Sel.erase c, D.w c' := by rw [Finset.mul_sum]
    _ = D.w c * ∑ Sel' ∈ Q.image (fun Sel => Sel.erase c), ∏ c' ∈ Sel', D.w c' := by
        rw [Finset.sum_image]
        intro S1 h1 S2 h2 h
        rw [← Finset.insert_erase (hQ S1 h1).2, ← Finset.insert_erase (hQ S2 h2).2]
        exact congrArg (insert c) h
    _ ≤ D.w c * D.total23 (T ∪ D.names c) := by
        refine mul_le_mul_of_nonneg_left (sum_le_total23 D _ _ ?_) (D.w_nonneg c)
        intro Sel' hSel'
        obtain ⟨Sel, hSel, rfl⟩ := Finset.mem_image.1 hSel'
        obtain ⟨hS, hcS⟩ := hQ Sel hSel
        obtain ⟨hcls, hdisj, hF, hJ⟩ := (mem_sels D).1 hS
        refine (mem_sels D).2 ⟨fun c' hc' => hcls c' (Finset.mem_of_mem_erase hc'), ?_, ?_, ?_⟩
        · intro c1 h1 c2 h2 hne
          exact hdisj c1 (Finset.mem_of_mem_erase h1) c2 (Finset.mem_of_mem_erase h2) hne
        · intro c' hc'
          rw [Finset.disjoint_union_right]
          exact ⟨hF c' (Finset.mem_of_mem_erase hc'),
            hdisj c' (Finset.mem_of_mem_erase hc') c hcS (Finset.ne_of_mem_erase hc')⟩
        · have hU : T ∪ D.names c ∪ (Sel.erase c).biUnion D.names = T ∪ Sel.biUnion D.names := by
            conv_rhs => rw [← Finset.insert_erase hcS]
            rw [Finset.biUnion_insert, Finset.union_assoc]
          rw [hU]
          exact hJ

/-- Per-component bound: the selections of `total23 T` through a component `c ∋ x` cost at most
its class-2 contribution `w_c Z(T ∪ {x})` or its class-3 contribution `w_c Z(T ∪ {x, y})`. -/
theorem perComp (T : Finset Name) (x : Name) (c : Comp) :
    ∑ Sel ∈ (sels D T).filter (fun Sel => c ∈ Sel ∧ x ∈ D.names c), ∏ c' ∈ Sel, D.w c' ≤
      (if D.cls c = .one ∧ x ∈ D.names c then D.w c else 0) * D.total23 (insert x T) +
      ∑ y ∈ Finset.univ \ T, (if D.cls c = .two ∧ x ∈ D.names c ∧ y ∈ D.names c ∧ x ≠ y
        then D.w c else 0) * D.total23 (T ∪ {x, y}) := by
  have hnn : ∀ (p : Prop) [Decidable p] (F : Finset Name),
      0 ≤ (if p then D.w c else 0) * D.total23 F := by
    intro p _ F
    refine mul_nonneg ?_ (total23_nonneg D F)
    split_ifs
    · exact D.w_nonneg c
    · exact le_rfl
  set Q := (sels D T).filter (fun Sel => c ∈ Sel ∧ x ∈ D.names c) with hQdef
  rcases Q.eq_empty_or_nonempty with hQe | ⟨Sel0, hSel0⟩
  · rw [hQe, Finset.sum_empty]
    exact add_nonneg (hnn _ _) (Finset.sum_nonneg fun y _ => hnn _ _)
  obtain ⟨hS0, hc0, hxc⟩ := Finset.mem_filter.1 hSel0
  obtain ⟨hcls0, -, hF0, -⟩ := (mem_sels D).1 hS0
  have hcA : D.cls c ≠ .abs := hcls0 c hc0
  have hcT : Disjoint (D.names c) T := hF0 c hc0
  have key : ∑ Sel ∈ Q, ∏ c' ∈ Sel, D.w c' ≤ D.w c * D.total23 (T ∪ D.names c) :=
    through_le D T c Q fun Sel hSel =>
      ⟨(Finset.mem_filter.1 hSel).1, (Finset.mem_filter.1 hSel).2.1⟩
  cases hcl : D.cls c with
  | abs => exact absurd hcl hcA
  | one =>
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (D.one_card c hcl)
    have hxa : x = a := by rw [ha] at hxc; exact Finset.mem_singleton.1 hxc
    subst hxa
    have h2 : ∑ y ∈ Finset.univ \ T, (if TieClass.one = TieClass.two ∧ x ∈ D.names c ∧
        y ∈ D.names c ∧ x ≠ y then D.w c else 0) * D.total23 (T ∪ {x, y}) = 0 :=
      Finset.sum_eq_zero fun y _ => by
        rw [if_neg (fun h => TieClass.noConfusion h.1), zero_mul]
    rw [h2, add_zero, if_pos ⟨rfl, hxc⟩]
    refine key.trans (le_of_eq ?_)
    rw [ha, Finset.union_comm, ← Finset.insert_eq]
  | two =>
    obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.1 (D.two_card c hcl)
    obtain ⟨y, hxy, hy⟩ : ∃ y, x ≠ y ∧ D.names c = {x, y} := by
      rw [he] at hxc
      rcases Finset.mem_insert.1 hxc with h | h
      · subst h
        exact ⟨b, hab, he⟩
      · have hxb := Finset.mem_singleton.1 h
        subst hxb
        exact ⟨a, hab.symm, by rw [he, Finset.pair_comm]⟩
    have hyc : y ∈ D.names c := by rw [hy]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hyT : y ∉ T := Finset.disjoint_left.1 hcT hyc
    rw [if_neg (fun h => TieClass.noConfusion h.1), zero_mul, zero_add]
    refine key.trans ?_
    calc D.w c * D.total23 (T ∪ D.names c)
        = (if TieClass.two = TieClass.two ∧ x ∈ D.names c ∧ y ∈ D.names c ∧ x ≠ y
            then D.w c else 0) * D.total23 (T ∪ {x, y}) := by
          rw [if_pos ⟨rfl, hxc, hyc, hxy⟩, hy]
      _ ≤ ∑ y' ∈ Finset.univ \ T, (if TieClass.two = TieClass.two ∧ x ∈ D.names c ∧
            y' ∈ D.names c ∧ x ≠ y' then D.w c else 0) * D.total23 (T ∪ {x, y'}) :=
          Finset.single_le_sum (f := fun y' => (if TieClass.two = TieClass.two ∧
            x ∈ D.names c ∧ y' ∈ D.names c ∧ x ≠ y' then D.w c else 0) *
              D.total23 (T ∪ {x, y'}))
            (fun y' _ => hnn _ _) (Finset.mem_sdiff.2 ⟨Finset.mem_univ y, hyT⟩)

/-- The selections through `x`: at most `g_x Z(T ∪ {x}) + Σ_{y ∉ T} K_{xy} Z(T ∪ {x, y})`. -/
theorem caseB (T : Finset Name) (x : Name) :
    ∑ Sel ∈ (sels D T).filter (fun Sel => x ∈ Sel.biUnion D.names), ∏ c ∈ Sel, D.w c ≤
      D.gVec x * D.total23 (insert x T) +
        ∑ y ∈ Finset.univ \ T, D.Kmat x y * D.total23 (T ∪ {x, y}) := by
  calc ∑ Sel ∈ (sels D T).filter (fun Sel => x ∈ Sel.biUnion D.names), ∏ c ∈ Sel, D.w c
      ≤ ∑ Sel ∈ (sels D T).filter (fun Sel => x ∈ Sel.biUnion D.names),
          ∑ c ∈ Sel.filter (fun c => x ∈ D.names c), ∏ c' ∈ Sel, D.w c' := by
        refine Finset.sum_le_sum fun Sel hSel => ?_
        obtain ⟨c, hc, hxc⟩ := Finset.mem_biUnion.1 (Finset.mem_filter.1 hSel).2
        exact Finset.single_le_sum (f := fun _ => ∏ c' ∈ Sel, D.w c')
          (fun _ _ => Finset.prod_nonneg fun c' _ => D.w_nonneg c')
          (Finset.mem_filter.2 ⟨hc, hxc⟩)
    _ ≤ ∑ Sel ∈ sels D T, ∑ c ∈ Sel.filter (fun c => x ∈ D.names c), ∏ c' ∈ Sel, D.w c' :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun Sel _ _ =>
          Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun c' _ => D.w_nonneg c'
    _ = ∑ c, ∑ Sel ∈ (sels D T).filter (fun Sel => c ∈ Sel ∧ x ∈ D.names c),
          ∏ c' ∈ Sel, D.w c' := by
        refine Finset.sum_comm' fun Sel c => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, and_true]
    _ ≤ ∑ c, ((if D.cls c = .one ∧ x ∈ D.names c then D.w c else 0) * D.total23 (insert x T) +
          ∑ y ∈ Finset.univ \ T, (if D.cls c = .two ∧ x ∈ D.names c ∧ y ∈ D.names c ∧ x ≠ y
            then D.w c else 0) * D.total23 (T ∪ {x, y})) :=
        Finset.sum_le_sum fun c _ => perComp D T x c
    _ = D.gVec x * D.total23 (insert x T) +
          ∑ y ∈ Finset.univ \ T, D.Kmat x y * D.total23 (T ∪ {x, y}) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_comm]
        congr 1
        · congr 1
          unfold TieData.gVec
          rw [Finset.sum_filter]
        · refine Finset.sum_congr rfl fun y _ => ?_
          rw [← Finset.sum_mul]
          congr 1
          unfold TieData.Kmat
          rw [Finset.sum_filter]

end N_m2_step

namespace TieData

variable {Name Comp : Type*} [Fintype Name] [DecidableEq Name] [Fintype Comp] [DecidableEq Comp]
variable (D : TieData Name Comp)

/-- **Node M2-STEP** (template signature; frozen statement `TieData.m2_step`, `SCCubeTies.lean:61`):
for a name `x ∉ T`, either `x` is unused (then so is `J x`, impossible when `J x ∈ T`), or exactly
one selected component contains `x`: a one-name component (total `g_x`) or a two-name component
`{x, y}`, `y ∉ T` (total `≤ K_{xy}`). -/
theorem m2_step_node (T : Finset Name) (x : Name) (hx : x ∉ T) :
    D.total23 T ≤ (if D.J x ∈ T then 0 else D.total23 (T ∪ {x, D.J x})) +
      D.gVec x * D.total23 (insert x T) +
      ∑ y ∈ Finset.univ \ T, D.Kmat x y * D.total23 (T ∪ {x, y}) := by
  rw [N_m2_step.total23_eq D T,
    ← Finset.sum_filter_add_sum_filter_not (N_m2_step.sels D T)
      (fun Sel => x ∈ Sel.biUnion D.names)]
  have hA := N_m2_step.caseA D T x hx
  have hB := N_m2_step.caseB D T x
  linarith

/-- **Node M2-STEP**, the frozen statement `TieData.m2_step` verbatim (`ties.md` §1: "For the proof
first sum connected groups under the ties containing only components of classes 2 and 3." and
"Each name occurs at most once"). -/
theorem m2_step_proof (T : Finset Name) (x : Name) (hx : x ∉ T) :
    D.total23 T ≤ (if D.J x ∈ T then 0 else D.total23 (T ∪ {x, D.J x})) +
      D.gVec x * D.total23 (insert x T) +
      ∑ y ∈ Finset.univ \ T, D.Kmat x y * D.total23 (T ∪ {x, y}) :=
  D.m2_step_node T x hx

end TieData

end CritFPTAS.SCCube
