import CritFPTAS.CA1V2_P7K_S1_Bridge
import CritFPTAS.CA1V2_P7_alt_agy_TreeLoc
import CritFPTAS.SCShortN_z6_switch_diff
import CritFPTAS.ConcreteCFinal
import CritFPTAS.SCProjFinal

/-!
# CA-1 v2, P7K, Step 1, pieces 1b–1d: the (K4) cut of a deep natural arm (S-cut)

Shared by pieces 1b, 1c, 1d (CA1V2_P7K_S1_I.lean). cover.md:56 ("For a successor the stop is no
later than the mark of the word at `j` … If a last piece occurs first, its fixed height is less
than the reserved buffer"), projection.md:66–70 (the (K4) case list).

* Tree level: on a 4-balanced `T⁰`, a position that follows the natural chain down to the (K4)
  boundary `l_a` and lies deeper than `l_a + B_last` has vanishing (K4) coefficient, shortened
  (`z4K_zero`) and unshortened (`z4KOrig_zero`): case (a) has no coefficient, case (c) cuts every
  position below `a` (`SCShort.z4C_eq_zero_of_ov_prefix`), and in cases (b), (d) the least
  non-regular chain root has a subtree of height at most `B_last` (`altAgy.nonreg_subtree_mx_le`).
* `arm_chain`: an arm whose natural run is `N` follows the chain `D8.chain` for `N − 1` steps.
* `heat_zero`, `output_zero`, `atGap_zero`, `gapProbe_zero`: the D8 row value at a finite gap.
* **`vanishes_main`**: a short directional row on the successor slot whose main leg follows the
  backbone to within `D_c + 1` of a mark of the placement has a vanishing class sum
  (`S1.Vanishes`), via `S1.vanishes_of_firstMark`.

Reused: `altAgy.nonreg_subtree_mx_le`, `altAgy.slot_geom`, `altAgy.chain_eq_chainPath`,
`altAgy.wordOf_dropLast`, `altAgy.allPos_shortAt_sub`, `altAgy.cutC_S_empty`, `SC.Proj.k4c_reach`,
`ConcreteC.N.stopRootsOK_stoppedFn`, private `SCShort.z4C_eq_zero_of_ov_prefix`,
`k3C_eq_zero_of_ov_prefix`, `shortAt_false`, `mem_nodes_iff_sub` (SCShortN_z6_switch_diff),
`SCB25.bareVtx_mem_S` (SCB25N_pi_count_robs), `S1.vanishes_of_firstMark`, `S1.physical_index`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S1.Cut
open Finset SC.Proj Probe2Layout Probe2Layout.PTree AH ReadoutAsm CA2 SC.Phi SC.Words
open private SCShort.z4C_eq_zero_of_ov_prefix SCShort.k3C_eq_zero_of_ov_prefix SCShort.shortAt_false
  SCShort.mem_nodes_of_sub SCShort.length_lt_mx_of_mem_nodes SCShort.mem_nodes_iff_sub
  SCShort.mem_leaves_iff_sub SCShort.length_le_mx_of_mem_leaves
  from CritFPTAS.SCShortN_z6_switch_diff
open private SCB25.bareVtx_mem_S from CritFPTAS.SCB25N_pi_count_robs

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

section Tree
variable {d : ℕ}

theorem chainPath_prefix' (J : ℕ → Fin (d - 1 + 1)) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    SC.Phi.K4.chainPath J r₁ <+: SC.Phi.K4.chainPath J r₂ := by
  unfold SC.Phi.K4.chainPath
  have hr : List.range r₁ <+: List.range r₂ := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    induction k with
    | zero => simp
    | succ k ih =>
        rw [← Nat.add_assoc, List.range_succ]
        exact (ih (Nat.le_add_right _ _)).trans (List.prefix_append _ _)
  exact hr.map J

theorem chainPath_length (J : ℕ → Fin (d - 1 + 1)) (k : ℕ) :
    (SC.Phi.K4.chainPath J k).length = k := by
  simp [SC.Phi.K4.chainPath]

theorem take_chainPath (J : ℕ → Fin (d - 1 + 1)) {m k : ℕ} (h : m ≤ k) :
    (SC.Phi.K4.chainPath J k).take m = SC.Phi.K4.chainPath J m := by
  unfold SC.Phi.K4.chainPath
  rw [← List.map_take, List.take_range, Nat.min_eq_left h]

/-- A position shorter than the minimum depth of a tree is a node of it. -/
theorem mem_nodes_of_lt_mn : ∀ (t : PTree (d - 1)) (u : Pos (d - 1)), u.length < t.mn → u ∈ nodes t
  | .leaf, u, h => by simp at h
  | .node c, [], _ => by simp [nodes]
  | .node c, i :: u, h => by
      have h1 := mn_node_le c i
      have h2 := mem_nodes_of_lt_mn (c i) u (by simp at h; omega)
      simp only [nodes, mem_insert, reduceCtorEq, false_or, mem_biUnion, mem_univ, true_and,
        mem_image, List.cons.injEq]
      exact ⟨i, u, h2, rfl, rfl⟩

/-- A regular root of the layout of `T⁰` has a subtree of minimum depth `≥ L + b + 2`. -/
theorem regular_sub_mn {L b : ℕ} : ∀ (f : ℕ) (t : PTree (d - 1)) (q : Pos (d - 1)),
    (q, PieceKind.regular) ∈ SC.Phi.Layout2.layoutAux L b f t →
    ∃ s, t.sub q = some s ∧ L + b + 2 ≤ s.mn := by
  intro f
  induction f with
  | zero =>
    intro t q hq
    simp only [SC.Phi.Layout2.layoutAux, List.mem_singleton, Prod.mk.injEq] at hq
    obtain ⟨rfl, hk⟩ := hq
    unfold SC.Phi.Layout2.blockKind at hk
    split_ifs at hk with hcond
    · exact ⟨t, sub_nil t, hcond⟩
  | succ f ih =>
    intro t q hq
    unfold SC.Phi.Layout2.layoutAux at hq
    split_ifs at hq with hcond
    · rcases List.mem_cons.mp hq with h0 | h1
      · obtain ⟨rfl, -⟩ := Prod.mk.inj h0
        exact ⟨t, sub_nil t, hcond.2⟩
      · obtain ⟨q1, -, hq1⟩ := List.mem_flatMap.mp h1
        cases hs1 : t.sub q1 with
        | none => rw [hs1] at hq1; simp at hq1
        | some s1 =>
          rw [hs1] at hq1
          obtain ⟨⟨q2, k2⟩, hq2, he⟩ := List.mem_map.mp hq1
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
          obtain ⟨s, hs, hmn⟩ := ih s1 q2 hq2
          exact ⟨s, by rw [SC.Phi.N2.sub_append, hs1]; exact hs, hmn⟩
    · simp at hq

/-- A regular root of the inherited layout is a regular root of `T⁰` and is not stopped. -/
theorem isRegOf_true {L b : ℕ} {T0 : PTree (d - 1)} {sp : Pos (d - 1) → Bool} {r : Pos (d - 1)}
    (h : isRegOf L b T0 sp r = true) :
    (r, PieceKind.regular) ∈ SC.Phi.Layout2.layoutT0 L b T0 ∧ sp r = false := by
  unfold isRegOf at h
  have hm := of_decide_eq_true h
  unfold SC.Phi.Layout2.inheritLayout at hm
  obtain ⟨⟨q, k⟩, hq, he⟩ := List.mem_map.mp hm
  split_ifs at he with hs
  · cases (Prod.mk.inj he).2
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact ⟨(List.mem_filter.mp hq).1, by simpa using hs⟩

/-- In the cases (b), (d) of the (K4) case list some chain root at depth `≤ l_a` is not a
regular root of the inherited layout. -/
theorem exists_nonreg {L b Bbuf : ℕ} {ω : ℝ} {g : ℕ} {T0 : PTree (d - 1)}
    {J : ℕ → Fin (d - 1 + 1)} {sp : Pos (d - 1) → Bool}
    (hc : SC.Phi.K4.k4case2 L b Bbuf ω g T0 J (fun p => sp p = true) = .b ∨
      SC.Phi.K4.k4case2 L b Bbuf ω g T0 J (fun p => sp p = true) = .d) :
    ∃ k ≤ la L (lamK ω g Bbuf) / L,
      isRegOf L b T0 sp (SC.Phi.K4.chainPath J (k * L)) = false := by
  classical
  set lA := la L (lamK ω g Bbuf) with hlA
  have hne : SC.Phi.K4.k4case2 L b Bbuf ω g T0 J (fun p => sp p = true) ≠ .a := by
    rcases hc with h | h <;> rw [h] <;> decide
  have hlA0 : lA ≠ 0 := SC.Phi.K4.k4case2_pos hne
  have hL : 1 ≤ L := by
    by_contra hL0
    have hL0' : L = 0 := by omega
    apply hlA0
    rw [hlA, hL0']
    simp [la]
  by_contra hall
  push_neg at hall
  have hreg : ∀ k ≤ lA / L, isRegOf L b T0 sp (SC.Phi.K4.chainPath J (k * L)) = true := by
    intro k hk
    have := hall k hk
    cases h' : isRegOf L b T0 sp (SC.Phi.K4.chainPath J (k * L))
    · exact absurd h' this
    · rfl
  have hmn : ∀ k ≤ lA / L, ∃ s, T0.sub (SC.Phi.K4.chainPath J (k * L)) = some s ∧
      L + b + 2 ≤ s.mn := fun k hk =>
    regular_sub_mn _ T0 _ (isRegOf_true (hreg k hk)).1
  have hnst : ∀ k ≤ lA / L, sp (SC.Phi.K4.chainPath J (k * L)) = false := fun k hk =>
    (isRegOf_true (hreg k hk)).2
  have hnotb : ¬ ((∃ k ≤ lA / L, SC.Phi.K4.notRegAt L b T0 J k) ∨
      (∃ j ≤ lA, SC.Phi.K4.exitsAt T0 J j)) := by
    rintro (⟨k, hk, hnr⟩ | ⟨j, hj, hex⟩)
    · obtain ⟨s, hs, hm⟩ := hmn k hk
      unfold SC.Phi.K4.notRegAt at hnr
      rw [hs] at hnr
      omega
    · have hk : j / L ≤ lA / L := Nat.div_le_div_right hj
      obtain ⟨s, hs, hm⟩ := hmn (j / L) hk
      have hle : j / L * L ≤ j := Nat.div_mul_le_self j L
      have hsplit : SC.Phi.K4.chainPath J j = SC.Phi.K4.chainPath J (j / L * L) ++
          (SC.Phi.K4.chainPath J j).drop (j / L * L) := by
        conv_lhs => rw [← List.take_append_drop (j / L * L) (SC.Phi.K4.chainPath J j)]
        rw [take_chainPath J hle]
      have hrest : ((SC.Phi.K4.chainPath J j).drop (j / L * L)).length < s.mn := by
        rw [List.length_drop, chainPath_length]
        have := Nat.mod_lt j (show 0 < L by omega)
        have := Nat.div_add_mod j L
        have : j - j / L * L = j % L := by
          rw [Nat.mul_comm] at hle ⊢; omega
        omega
      obtain ⟨c, hc'⟩ := (SCShort.mem_nodes_iff_sub s _).1 (mem_nodes_of_lt_mn s _ hrest)
      have hsub : T0.sub (SC.Phi.K4.chainPath J j) = some (node c) := by
        rw [hsplit, SC.Phi.N2.sub_append, hs]
        exact hc'
      unfold SC.Phi.K4.exitsAt at hex
      rw [hsub] at hex
      rcases hex with h | h <;> cases h
  have hnd : ¬ ∃ k ≤ lA / L, sp (SC.Phi.K4.chainPath J (k * L)) = true := by
    rintro ⟨k, hk, hs⟩
    rw [hnst k hk] at hs
    cases hs
  have hcc : SC.Phi.K4.k4case2 L b Bbuf ω g T0 J (fun p => sp p = true) = .c := by
    unfold SC.Phi.K4.k4case2
    dsimp only
    rw [if_neg hlA0, if_neg hnotb, if_neg hnd]
  rcases hc with h | h <;> rw [h] at hcc <;> cases hcc


/-- In the cases (b), (d) of the (K4) case list, a position that follows the natural chain down to
the boundary depth `l_a` and lies deeper than `l_a + B_last` is not in the actual tree. -/
theorem deep_not_mem {L b Bbuf : ℕ} {ω : ℝ} {g : ℕ} (hL : 1 ≤ L) {T0 : PTree (d - 1)}
    (hbal : Balanced 4 T0) {J : ℕ → Fin (d - 1 + 1)} {sp st : Pos (d - 1) → Bool}
    (hstop : SCShort.StopRootsOK L b T0 sp)
    (hc : SC.Phi.K4.k4case2 L b Bbuf ω g T0 J (fun p => sp p = true) = .b ∨
      SC.Phi.K4.k4case2 L b Bbuf ω g T0 J (fun p => sp p = true) = .d)
    {z : Pos (d - 1)} (hz : SC.Phi.K4.chainPath J (la L (lamK ω g Bbuf)) <+: z)
    (hlen : la L (lamK ω g Bbuf) + Blast L b < z.length) :
    z ∉ nodes (actT b T0 sp st) ∧ z ∉ leaves (actT b T0 sp st) := by
  classical
  set lA := la L (lamK ω g Bbuf) with hlA
  have hex := exists_nonreg (L := L) (b := b) (Bbuf := Bbuf) (ω := ω) (g := g) (T0 := T0) (J := J)
    (sp := sp) hc
  rw [← hlA] at hex
  let k0 := Nat.find hex
  have hk0 := Nat.find_spec hex
  have hk0le : k0 ≤ lA / L := hk0.1
  have hk0nr : isRegOf L b T0 sp (SC.Phi.K4.chainPath J (k0 * L)) = false := hk0.2
  have hk0min : ∀ m < k0, isRegOf L b T0 sp (SC.Phi.K4.chainPath J (m * L)) = true := by
    intro m hm
    have hn := Nat.find_min hex hm
    have hmle : m ≤ lA / L := by omega
    cases h' : isRegOf L b T0 sp (SC.Phi.K4.chainPath J (m * L))
    · exact absurd ⟨hmle, h'⟩ hn
    · rfl
  have hk0L : k0 * L ≤ lA := le_trans (Nat.mul_le_mul_right L hk0le) (Nat.div_mul_le_self lA L)
  set r0 := SC.Phi.K4.chainPath J (k0 * L) with hr0
  have hr0z : r0 <+: z := (chainPath_prefix' J hk0L).trans hz
  have hr0len : r0.length = k0 * L := chainPath_length J _
  have hreach : ∃ k, r0.length = k * L ∧ ∀ m < k, isRegOf L b T0 sp (r0.take (m * L)) = true := by
    refine ⟨k0, hr0len, fun m hm => ?_⟩
    rw [hr0, take_chainPath J (Nat.mul_le_mul_right L hm.le)]
    exact hk0min m hm
  obtain ⟨u, rfl⟩ := hr0z
  have hzlen : (r0 ++ u).length = k0 * L + u.length := by rw [List.length_append, hr0len]
  have hsub : ∀ t : PTree (d - 1), (actT b T0 sp st).sub (r0 ++ u) = some t →
      ∃ s, (actT b T0 sp st).sub r0 = some s ∧ s.sub u = some t := by
    intro t ht
    rw [SC.Phi.N2.sub_append] at ht
    cases hs : (actT b T0 sp st).sub r0 with
    | none => rw [hs] at ht; cases ht
    | some s => rw [hs] at ht; exact ⟨s, rfl, ht⟩
  constructor
  · intro hmem
    obtain ⟨c, hc'⟩ := (SCShort.mem_nodes_iff_sub _ _).1 hmem
    obtain ⟨s, hs, hsu⟩ := hsub _ hc'
    have hu : u ∈ nodes s := (SCShort.mem_nodes_iff_sub s u).2 ⟨c, hsu⟩
    have h1 := SCShort.length_lt_mx_of_mem_nodes hu
    have h2 := CA1V2J.P7.altAgy.nonreg_subtree_mx_le (st := st) hL hbal hstop hreach hk0nr hs
    omega
  · intro hmem
    have hc' := (SCShort.mem_leaves_iff_sub _ _).1 hmem
    obtain ⟨s, hs, hsu⟩ := hsub _ hc'
    have hu : u ∈ leaves s := (SCShort.mem_leaves_iff_sub s u).2 hsu
    have h1 := SCShort.length_le_mx_of_mem_leaves hu
    have h2 := CA1V2J.P7.altAgy.nonreg_subtree_mx_le (st := st) hL hbal hstop hreach hk0nr hs
    omega

/-- **The shortened (K4) coefficient vanishes deep on the natural chain.** -/
theorem z4K_deep {L b Bbuf : ℕ} {ω : ℝ} {g : ℕ} (hL : 1 ≤ L) {T0 : PTree (d - 1)}
    (hbal : Balanced 4 T0) {J : ℕ → Fin (d - 1 + 1)} (W θ : Pos (d - 1) → ℝ)
    (st : Pos (d - 1) → Bool) (σu : Bool) (σ : Pos (d - 1) → Bool) (w : ℂ) {z : Pos (d - 1)}
    (hz : SC.Phi.K4.chainPath J (la L (lamK ω g Bbuf)) <+: z)
    (hlen : la L (lamK ω g Bbuf) + Blast L b < z.length) :
    SCShort.z4K L b Bbuf ω (some g) T0 J (SCShort.stoppedFn L b T0 W θ) st σu σ w z = 0 := by
  have hstop := ConcreteC.N.stopRootsOK_stoppedFn L b T0 W θ
  unfold SCShort.z4K
  dsimp only
  cases hc : SC.Phi.K4.k4case2 L b Bbuf ω g T0 J
      (fun p => SCShort.stoppedFn L b T0 W θ p = true) with
  | a => rfl
  | b =>
    unfold SCShort.z4C
    rw [if_neg (deep_not_mem (st := st) hL hbal hstop (Or.inl hc) hz hlen).1]
  | d =>
    unfold SCShort.z4C
    rw [if_neg (deep_not_mem (st := st) hL hbal hstop (Or.inr hc) hz hlen).1]
  | c =>
    exact SCShort.z4C_eq_zero_of_ov_prefix hL (SC.Proj.k4c_reach hL hc) hz

/-- **The unshortened (K4) coefficient vanishes deep on the natural chain.** -/
theorem z4KOrig_deep {L b Bbuf : ℕ} {ω : ℝ} {g : ℕ} (hL : 1 ≤ L) {T0 : PTree (d - 1)}
    (hbal : Balanced 4 T0) {J : ℕ → Fin (d - 1 + 1)}
    (st : Pos (d - 1) → Bool) (σu : Bool) (σ : Pos (d - 1) → Bool) {z : Pos (d - 1)}
    (hz : SC.Phi.K4.chainPath J (la L (lamK ω g Bbuf)) <+: z)
    (hlen : la L (lamK ω g Bbuf) + Blast L b < z.length) :
    SCShort.z4KOrig L b Bbuf ω (some g) T0 J st σu σ z = 0 := by
  have hF : (fun _ : Pos (d - 1) => False) = (fun p => (fun _ : Pos (d - 1) => false) p = true) :=
    funext fun p => by simp
  have hstop : SCShort.StopRootsOK L b T0 (fun _ => false) := fun r hr => by cases hr
  have hact : promAt T0 st = actT b T0 (fun _ => false) st := by
    unfold actT
    rw [SCShort.shortAt_false]
  unfold SCShort.z4KOrig
  dsimp only
  unfold k4C
  rw [hF]
  cases hc : SC.Phi.K4.k4case2 L b Bbuf ω g T0 J (fun p => (fun _ : Pos (d - 1) => false) p = true) with
  | a => simp
  | b =>
    unfold k3C
    rw [hact, if_neg (deep_not_mem (st := st) hL hbal hstop (Or.inl hc) hz hlen).1]
    simp
  | d =>
    unfold k3C
    rw [hact, if_neg (deep_not_mem (st := st) hL hbal hstop (Or.inr hc) hz hlen).1]
    simp
  | c =>
    rw [SCShort.k3C_eq_zero_of_ov_prefix hL (SC.Proj.k4c_reach hL hc) hz]
    simp

theorem k4case2_a {L b Bbuf : ℕ} {ω : ℝ} {g : ℕ} {T0 : PTree (d - 1)} {J : ℕ → Fin (d - 1 + 1)}
    {P : Pos (d - 1) → Prop} (h : la L (lamK ω g Bbuf) = 0) :
    SC.Phi.K4.k4case2 L b Bbuf ω g T0 J P = .a := by
  unfold SC.Phi.K4.k4case2
  dsimp only
  rw [if_pos h]

/-- The deep-or-bounded hypothesis of the (K4) vanishing. -/
def Deep (L b Bbuf : ℕ) (ω : ℝ) (g : ℕ) (J : ℕ → Fin (d - 1 + 1)) (z : Pos (d - 1)) : Prop :=
  la L (lamK ω g Bbuf) = 0 ∨
    (SC.Phi.K4.chainPath J (la L (lamK ω g Bbuf)) <+: z ∧ la L (lamK ω g Bbuf) + Blast L b < z.length)

theorem z4K_zero {L b Bbuf : ℕ} {ω : ℝ} {g : ℕ} (hL : 1 ≤ L) {T0 : PTree (d - 1)}
    (hbal : Balanced 4 T0) {J : ℕ → Fin (d - 1 + 1)} (W θ : Pos (d - 1) → ℝ)
    (st : Pos (d - 1) → Bool) (σu : Bool) (σ : Pos (d - 1) → Bool) (w : ℂ) {z : Pos (d - 1)}
    (hz : Deep L b Bbuf ω g J z) :
    SCShort.z4K L b Bbuf ω (some g) T0 J (SCShort.stoppedFn L b T0 W θ) st σu σ w z = 0 := by
  rcases hz with h0 | ⟨hz, hlen⟩
  · unfold SCShort.z4K
    dsimp only
    rw [k4case2_a h0]
  · exact z4K_deep hL hbal W θ st σu σ w hz hlen

theorem z4KOrig_zero {L b Bbuf : ℕ} {ω : ℝ} {g : ℕ} (hL : 1 ≤ L) {T0 : PTree (d - 1)}
    (hbal : Balanced 4 T0) {J : ℕ → Fin (d - 1 + 1)}
    (st : Pos (d - 1) → Bool) (σu : Bool) (σ : Pos (d - 1) → Bool) {z : Pos (d - 1)}
    (hz : Deep L b Bbuf ω g J z) :
    SCShort.z4KOrig L b Bbuf ω (some g) T0 J st σu σ z = 0 := by
  rcases hz with h0 | ⟨hz, hlen⟩
  · unfold SCShort.z4KOrig
    dsimp only
    unfold k4C
    rw [k4case2_a h0]
    simp
  · exact z4KOrig_deep hL hbal st σu σ hz hlen

end Tree

section D8Level
variable {d : ℕ} (L : Plan d) (p : Par) (x : Instc d)

/-- **An output with an identically vanishing coefficient vanishes** (all short channels). -/
theorem output_zero (η : Ω L p x) (r : RowD) (D : D8.SlotD x.V d) (pins : D8.Mask d)
    (z : Pos (d - 1)) (pm : D8.Dart x → Bool) {R : (D8.Dart x → Bool) → ℂ}
    (hR : ∀ pm', R pm' = 0) :
    D8.output L p x η r D pins z pm R = 0 := by
  unfold D8.output
  dsimp only
  cases r.ch <;> simp [hR, SCCube.k8Rt, SCCube.Bmat, SCCube.pderiv, SCCube.k8Field]

theorem mapM_id_eq_some {α : Type*} : ∀ (l : List (Option α)) (vs : List α),
    l.mapM id = some vs → l = vs.map some
  | [], vs, h => by
      simp only [List.mapM_nil] at h
      cases h
      rfl
  | a :: l, vs, h => by
      rw [List.mapM_cons] at h
      cases a with
      | none => simp at h
      | some a =>
        cases hl : l.mapM id with
        | none => rw [hl] at h; simp at h
        | some bs =>
          rw [hl] at h
          simp at h
          subst h
          rw [mapM_id_eq_some l bs hl]
          rfl

/-- The arm of a position: the pivot, then the labels of the prefixes. -/
theorem armOf_spec {V : Type*} {u : V} {lab : Pos (d - 1) → Option V} {z : Pos (d - 1)}
    {A : List V} (hA : SCShort.armOf u lab z = some A) :
    A.length = z.length + 2 ∧ A.head? = some u ∧
      ∀ t, t ≤ z.length → lab (z.take t) = A[t + 1]? := by
  unfold SCShort.armOf at hA
  dsimp only at hA
  cases hm : ((List.range (z.length + 1)).map (fun k => lab (z.take k))).mapM id with
  | none => rw [hm] at hA; simp at hA
  | some vs =>
    rw [hm] at hA
    cases hA
    have he := mapM_id_eq_some _ _ hm
    have hlen : vs.length = z.length + 1 := by
      have := congrArg List.length he
      simp at this
      omega
    refine ⟨by simp [hlen], rfl, fun t ht => ?_⟩
    have h1 := congrArg (fun l => l[t]?) he
    simp only [List.getElem?_map, List.getElem?_range (by omega : t < z.length + 1),
      Option.map_some] at h1
    simp only [List.getElem?_cons_succ]
    cases hv : vs[t]? with
    | none => rw [hv] at h1; simp at h1
    | some y => rw [hv] at h1; simpa using h1

/-- **An arm with a natural run follows the natural chain of its tree** (the slot tree of a
directional row: positions are words of the cut, the chain `D8.chain` reads the backbone). -/
theorem arm_chain {u₀ pre : x.V} {c : SCCutsPre.Cut x.V (d - 1 + 1)}
    (hcut : SCCutsPre.IsCut x.P.GS (d - 1 + 1) u₀ (some pre) c)
    (v : ℕ → x.V) (N j : ℕ) {z : Pos (d - 1)} {A : List x.V}
    (hA : SCShort.armOf pre (CompT11.layLab c) z = some A) :
    SC.Phi.Filter.natRun v N j A ≤ z.length + 1 ∧
      ∀ t, t + 1 ≤ SC.Phi.Filter.natRun v N j A → z.take t = D8.chain c v j t := by
  obtain ⟨hA_len, -, hA_get⟩ := armOf_spec hA
  have hnat_get : ∀ r ≤ SC.Phi.Filter.natRun v N j A, (1 ≤ r → A[r]? = some (v (j + r))) := by
    have aux : ∀ (B : List x.V) (k r : ℕ), r ≤ SC.Phi.Filter.natRun v N k B →
        (1 ≤ r → B[r]? = some (v (k + r))) := by
      intro B
      induction B with
      | nil => intro k r hr; simp [SC.Phi.Filter.natRun] at hr; omega
      | cons a B ih =>
        intro k r hr
        cases B with
        | nil => simp [SC.Phi.Filter.natRun] at hr; omega
        | cons b B' =>
          simp only [SC.Phi.Filter.natRun] at hr
          split_ifs at hr with hc
          · intro hr1
            cases r with
            | zero => omega
            | succ r' =>
              cases r' with
              | zero => simp [hc.1]
              | succ r'' =>
                have h2 := ih (k + 1) (r'' + 1) (by omega) (by omega)
                simp only [List.getElem?_cons_succ] at h2 ⊢
                rw [h2]
                congr 2
                omega
          · omega
    exact fun r hr => aux A j r hr
  have hnat_le : SC.Phi.Filter.natRun v N j A ≤ z.length + 1 := by
    have aux : ∀ (B : List x.V) (k : ℕ), SC.Phi.Filter.natRun v N k B ≤ B.length - 1 := by
      intro B
      induction B with
      | nil => intro _; simp [SC.Phi.Filter.natRun]
      | cons a B ih =>
        intro k
        cases B with
        | nil => simp [SC.Phi.Filter.natRun]
        | cons b B' =>
          simp only [SC.Phi.Filter.natRun]
          split_ifs
          · have := ih (k + 1); simp at this ⊢; omega
          · simp
    have := aux A j
    omega
  refine ⟨hnat_le, ?_⟩
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro ht
    cases t with
    | zero => rfl
    | succ t' =>
      have hprev := ih t' (by omega) (by omega)
      have ht_le : t' + 1 ≤ z.length := by omega
      have hcur_lab : CompT11.layLab c (z.take (t' + 1)) = some (v (j + (t' + 2))) := by
        rw [hA_get (t' + 1) ht_le]
        exact hnat_get (t' + 2) (by omega) (by omega)
      have hstep_z : z.take (t' + 1) = z.take t' ++ [z[t']'(by omega)] :=
        List.take_succ_eq_append_getElem (by omega)
      rw [hstep_z, hprev] at hcur_lab ⊢
      have hcur_lab' : CompT11.layLab c (D8.chain c v j t' ++ [z[t']'(by omega)]) =
          some (v (j + 2 + t')) := by
        simpa [show j + (t' + 2) = j + 2 + t' by omega] using hcur_lab
      have hsome : ((List.finRange (d - 1 + 1)).find?
          fun k => decide (CompT11.layLab c (D8.chain c v j t' ++ [k]) = some (v (j + 2 + t')))).isSome :=
        List.find?_isSome.mpr ⟨z[t']'(by omega), List.mem_finRange _, decide_eq_true hcur_lab'⟩
      obtain ⟨idx, hidx⟩ := Option.isSome_iff_exists.mp hsome
      have hspec0 := List.find?_some hidx
      have hspec : CompT11.layLab c (D8.chain c v j t' ++ [idx]) = some (v (j + 2 + t')) := by
        simpa using hspec0
      have hidx_eq : idx = z[t']'(by omega) := by
        obtain ⟨δ1, hδ1, hw1, hl1⟩ := CompT11.layLab_word_t11 c hcut.root_mem hspec
        obtain ⟨δ2, hδ2, hw2, hl2⟩ := CompT11.layLab_word_t11 c hcut.root_mem hcur_lab'
        obtain ⟨α1, i1, hwa1, rfl⟩ :=
          CA1V2J.P7.altAgy.wordOf_dropLast (by simp : D8.chain c v j t' ++ [idx] ≠ []) hw1
        obtain ⟨α2, i2, hwa2, rfl⟩ :=
          CA1V2J.P7.altAgy.wordOf_dropLast (by simp : D8.chain c v j t' ++ [z[t']'(by omega)] ≠ []) hw2
        rw [List.dropLast_concat] at hwa1 hwa2
        have hα_eq : α1 = α2 := Option.some.inj (hwa1.symm.trans hwa2)
        subst hα_eq
        have hi_eq : i1 = i2 := hcut.kids_inj α1 i1 i2 hδ1 hδ2 (hl1.trans hl2.symm)
        subst hi_eq
        exact List.singleton_injective (List.append_cancel_left
          (CompT11.wordOf_inj_t11 c [] _ _ _ hw1 hw2))
      simp only [D8.chain, D8.nextIdx, hidx, Option.getD_some, hidx_eq]

/-- **The (K4) heat coefficient vanishes on deep natural positions** (both layouts). -/
theorem heat_zero (K : PhiConst2) (hL : 1 ≤ K.Lblk) (D : D8.SlotD x.V d)
    (hbal : Balanced 4 (D8.T0D D)) (e : D8.Deform d)
    (he : ∀ sp v, e = some (sp, v) → ∃ W θ, sp = SCShort.stoppedFn K.Lblk K.bblk (D8.T0D D) W θ)
    (pins : D8.Mask d) (σ : Finset x.V) (g : ℕ) (z : Pos (d - 1)) (pm : D8.Dart x → Bool)
    (hz : Deep K.Lblk K.bblk K.Bbuf K.omegaK4 g D.J z) :
    D8.heat x K D e pins σ (some g) z pm = 0 := by
  unfold D8.heat
  dsimp only
  cases e with
  | none =>
    rw [z4KOrig_zero hL hbal _ _ _ hz]
    simp
  | some q =>
    obtain ⟨sp, v⟩ := q
    obtain ⟨W, θ, rfl⟩ := he sp v rfl
    dsimp only
    rw [z4K_zero hL hbal W θ _ _ _ _ hz]
    simp

end D8Level

section Slot
variable {d : ℕ} (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

theorem layT_empty {c : SCCutsPre.Cut x.V (d - 1 + 1)} (h : c.S = ∅) :
    nodes (CompT11.layT c) = ∅ := by
  unfold CompT11.layT
  simp [CompT11.treeOf, h, nodes]

/-- The root of a live slot is a neighbour of the pivot in `G[S]`. -/
theorem slotRoot_adj (hw : x.P.live w) {j : ℕ} (hj : j ≤ x.t) {s : Fin d} {u : x.V}
    (hr : D4.slotRoot x w j s = some u) : x.P.GS.Adj (D6.vertex x w j) u := by
  unfold D4.slotRoot at hr
  obtain ⟨y, hy, hyu⟩ := Option.bind_eq_some_iff.mp hr
  split at hyu
  · rename_i hyS
    cases hyu
    have hadj := (x.P.slot_adj _ _ _ _ hy).1
    have hb := (SC.KID.bare_path_simple x.P w).1 hw
    exact ⟨hadj, SCB25.bareVtx_mem_S x.P w hb hj, hyS⟩
  · cases hyu

/-- **The slot tree of a directional index**: its pivot and chain, and either no interior node or a
balanced cut at a neighbour of the pivot. -/
theorem slot_cases (hd : 2 ≤ d) (hw : x.P.live w) (i : D6.Index d x.t) {j : ℕ} {s : Fin d}
    (hphys : D6.physical x w i = some (j, s)) (hj : j ≤ x.t) (n : ℕ) :
    (D8.slot x w i n).u = D6.vertex x w j ∧
    (D8.slot x w i n).J = (fun k => D8.nextIdx (D8.slot x w i n).c (D6.vertex x w (j + 2 + k))
        (D8.chain (D8.slot x w i n).c (D6.vertex x w) j k)) ∧
    (nodes (D8.T0D (D8.slot x w i n)) = ∅ ∨
      ∃ u, SCCutsPre.IsCut x.P.GS (d - 1 + 1) u (some (D8.slot x w i n).u) (D8.slot x w i n).c ∧
        Balanced 4 (D8.T0D (D8.slot x w i n))) := by
  have hDu : (D8.slot x w i n).u = D6.vertex x w j := by simp [D8.slot, hphys]
  have hDc : (D8.slot x w i n).c =
      D8.cutC x.P (SCLevels.truncCut (D6.cut x w i (some (j, s))) n) := by
    simp [D8.slot, hphys]
  refine ⟨hDu, by simp [D8.slot, hphys], ?_⟩
  have hempty : (SCLevels.truncCut (D6.cut x w i (some (j, s))) n).S = ∅ →
      nodes (D8.T0D (D8.slot x w i n)) = ∅ := by
    intro h0
    unfold D8.T0D
    rw [hDc]
    exact layT_empty x (CA1V2J.P7.altAgy.cutC_S_empty x hd h0)
  by_cases hw1 : D6.weight x w i (some (j, s)) = 1
  · left
    apply hempty
    have : (D6.cut x w i (some (j, s))).S = ∅ := by
      unfold D6.cut
      simp only [hw1, ↓reduceIte]
      rfl
    simp [SCLevels.truncCut, this]
  · cases hr : D4.slotRoot x w j s with
    | none =>
      exact absurd (by simp [D6.weight, hr]) hw1
    | some u =>
      by_cases hn : 1 ≤ n
      · right
        have hadj := slotRoot_adj x w hw hj hr
        obtain ⟨-, hcut, -, hbal, -⟩ := CA1V2J.P7.altAgy.slot_geom x w hd i hphys hr hadj hw1 hn
        exact ⟨u, hcut, hbal⟩
      · left
        apply hempty
        have hn0 : n = 0 := by omega
        subst hn0
        simp [SCLevels.truncCut]

end Slot

section Arith

/-- **The (K4) boundary is far before the stop**: `l_a = 0` or `l_a + 4 B_buf + 5 ≤ g`. -/
theorem la_bound {L Bbuf g : ℕ} {ω : ℝ} (hL : 1 ≤ L) (hω : 0 ≤ ω) :
    la L (lamK ω g Bbuf) = 0 ∨ la L (lamK ω g Bbuf) + 4 * Bbuf + 5 ≤ g := by
  by_cases hlam : 1 ≤ lamK ω g Bbuf
  · right
    have h1 := (la_spec hL hlam).1
    have h2 : lamK ω g Bbuf ≤ (g : ℝ) - 4 * Bbuf - 4 := by
      unfold lamK
      have : (1 - ω) * (g : ℝ) ≤ g := by nlinarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
      linarith
    have h3 : ((la L (lamK ω g Bbuf) + 4 * Bbuf + 5 : ℕ) : ℝ) ≤ (g : ℝ) := by
      push_cast; linarith
    exact_mod_cast h3
  · left
    push_neg at hlam
    unfold la
    have hL' : (0 : ℝ) < L := by exact_mod_cast hL
    have : (lamK ω g Bbuf - 1) / L < 0 := div_neg_of_neg_of_pos (by linarith) hL'
    rw [Nat.floor_eq_zero.mpr (by linarith), mul_zero]

/-- The first mark gap is at most the gap to any mark of the window. -/
theorem firstGap_le {pos n : ℕ} {M : Finset ℕ} {m : ℕ} (hm : m ∈ M) (h1 : pos < m)
    (h2 : m ≤ pos + n) : SC.KID.firstGap pos n M ≤ m - pos ∧ SC.KID.firstGap pos n M ≤ n := by
  have hmem : m - pos ∈ (Icc 1 n).filter fun g => pos + g ∈ M := by
    simp only [mem_filter, mem_Icc]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [show pos + (m - pos) = m by omega]
    exact hm
  have hne : ((Icc 1 n).filter fun g => pos + g ∈ M).Nonempty := ⟨_, hmem⟩
  unfold SC.KID.firstGap
  rw [dif_pos hne]
  have := Finset.min'_le _ _ hmem
  omega

end Arith

section Probe
variable {d : ℕ} (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

theorem natural_map_vEnc (j : ℕ) (A : List x.V) :
    D4.natural x w j (A.map ConcreteC.vEnc) = SC.Phi.Filter.natRun (D6.vertex x w) x.t j A := by
  unfold D4.natural
  congr 1
  rw [List.map_map]
  conv_rhs => rw [← List.map_id A]
  exact List.map_congr_left fun a _ => ConcreteC.vDec_vEnc x.P a

/-- A node of the layout is a node of `T⁰`. -/
theorem layout_nodes_sub (K : PhiConst2) (D : D8.SlotD x.V d) (e : D8.Deform d) :
    nodes (D8.layout x K D e) ⊆ nodes (D8.T0D D) := by
  cases e with
  | none => exact Subset.rfl
  | some q => exact (CA1V2J.P7.altAgy.allPos_shortAt_sub K.bblk q.1 (D8.T0D D)).1

/-- **A deep natural arm has a vanishing (K4) row value at a finite gap.** For a directional
row on a slot tree whose main leg follows the backbone deeper than `l_a + B_last + 1`, every term
of `P7.atGap` at a finite gap vanishes. -/
theorem atGap_zero (hd : 2 ≤ d) (hw : x.P.live w) (η : Ω L p x) (i : D6.Index d x.t) {j : ℕ}
    {s : Fin d} (hphys : D6.physical x w i = some (j, s)) (hj : j ≤ x.t) (hL : 1 ≤ L.block.Lblk)
    (r : RowD) (e : D8.Deform d)
    (he : ∀ sp v, e = some (sp, v) → ∃ W θ, sp = SCShort.stoppedFn L.block.Lblk L.block.bblk
        (D8.T0D (D8.slot x w i (D6.cap x w L (D6.actual x w L (D6.observed x L p η.1).status) i)))
          W θ)
    (g : ℕ)
    (hrun : la L.block.Lblk (lamK L.block.omegaK4 g L.block.Bbuf) = 0 ∨
      la L.block.Lblk (lamK L.block.omegaK4 g L.block.Bbuf) + Blast L.block.Lblk L.block.bblk + 2 ≤
        D4.natural x w j (D4.mainLeg r)) :
    P7.atGap L p x w η i r e (some g) = 0 := by
  unfold P7.atGap
  dsimp only
  set T := D8.slot x w i (D6.cap x w L (D6.actual x w L (D6.observed x L p η.1).status) i) with hT
  obtain ⟨hDu, hDJ, hcases⟩ := slot_cases x w hd hw i hphys hj
    (D6.cap x w L (D6.actual x w L (D6.observed x L p η.1).status) i)
  rw [← hT] at hDu hDJ hcases
  refine Finset.sum_eq_zero fun z hz => ?_
  split_ifs with harm
  · rcases hcases with h0 | ⟨u, hcut, hbal⟩
    · have := layout_nodes_sub x (D6.Grid L p x) T e hz
      rw [h0] at this
      simp at this
    · apply output_zero
      intro pm'
      apply heat_zero x (D6.Grid L p x) hL T hbal e he
      show Deep L.block.Lblk L.block.bblk L.block.Bbuf L.block.omegaK4 g T.J z
      rcases hrun with h0 | hrun
      · exact Or.inl h0
      · right
        unfold D8.arm at harm
        obtain ⟨A, hA, hAe⟩ := Option.map_eq_some_iff.mp harm
        rw [hDu] at hA hcut
        have hnat : D4.natural x w j (D4.mainLeg r) = SC.Phi.Filter.natRun (D6.vertex x w) x.t j A := by
          rw [← hAe, natural_map_vEnc]
        rw [hnat] at hrun
        obtain ⟨hle, hch⟩ := arm_chain x hcut (D6.vertex x w) x.t j hA
        have htake := hch (la L.block.Lblk (lamK L.block.omegaK4 g L.block.Bbuf)) (by omega)
        rw [CA1V2J.P7.altAgy.chain_eq_chainPath, ← hDJ] at htake
        refine ⟨?_, by omega⟩
        rw [← htake]
        exact List.take_prefix _ _
  · rfl

/-- **The shortened coefficient at a finite gap vanishes** for a deep natural main leg. -/
theorem gapProbe_zero (hd : 2 ≤ d) (hw : x.P.live w) (η : Ω L p x) (I : IRec2 d)
    (i : D6.Index d x.t) {j : ℕ} {s : Fin d} (hphys : D6.physical x w i = some (j, s))
    (hj : j ≤ x.t) (hL : 1 ≤ L.block.Lblk) (wd : ℕ) (r : RowD) (D : D8.Labels x) (v : ℂ) (g : ℕ)
    (hrun : la L.block.Lblk (lamK L.block.omegaK4 g L.block.Bbuf) = 0 ∨
      la L.block.Lblk (lamK L.block.omegaK4 g L.block.Bbuf) + Blast L.block.Lblk L.block.bblk + 2 ≤
        D4.natural x w j (D4.mainLeg r)) :
    P7.gapProbe L p x w η I i wd r D v (some g) = 0 := by
  unfold P7.gapProbe
  refine Finset.sum_eq_zero fun B _ => ?_
  rw [atGap_zero L p x w hd hw η i hphys hj hL r _ ?_ g hrun, mul_zero]
  intro sp v' he
  split_ifs at he with hp
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj he)
  exact ⟨_, _, rfl⟩

end Probe

section Vanish
variable {d : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}

/-- **S-cut, main-leg form (shared by pieces 1b–1d).** A short directional row on the successor
slot whose main leg follows the backbone up to within `D_c + 1` of a mark of the placement (or a
permanent site) has a vanishing class sum. The constants are those of the selected plan:
`D_c + B_last ≤ 4 B_buf + 2`, `1 ≤ L`, `0 ≤ ω` (cover.md:56; projection.md:66–70). -/
theorem vanishes_main (hd : 2 ≤ d) (hw : x.P.live w) {c : List (Part d x.t)} {a k : ℕ}
    {P : Part d x.t} {q : D4.Inc d} (hP : c[a]? = some P) (hq : (D4.rows P.recd)[k]? = some q)
    (hsh : D4.short q.1 = true) (hnm : q.2.nm = none)
    (hL : 1 ≤ L.block.Lblk) (hω : 0 ≤ L.block.omegaK4)
    (hK : L.block.Dc + Blast L.block.Lblk L.block.bblk ≤ 4 * L.block.Bbuf + 2)
    (hsucc : D8.successor x w (er q.1) = true)
    {m : ℕ} (hm : m ∈ marksOf x w c) (hpm : q.1.pos < m) (hmt : m ≤ x.t)
    (hrun : m ≤ q.1.pos + D4.natural x w q.1.pos (D4.mainLeg q.1) + L.block.Dc + 1) :
    Vanishes L p x w c a k := by
  refine vanishes_of_firstMark hd hP hq hsh hnm fun s hs η i hi => ?_
  rw [if_pos hsucc]
  obtain ⟨hphys, -⟩ := physical_index (w := w) hnm hs hi
  have hpos : (er q.1).pos = q.1.pos := rfl
  have hleg : D4.mainLeg (er q.1) = D4.mainLeg q.1 := rfl
  obtain ⟨hg1, hg2⟩ := firstGap_le (pos := q.1.pos) (n := x.t - q.1.pos) hm hpm (by omega)
  unfold SC.KID.kAtFirstMark
  rw [hpos, if_pos hg2]
  refine gapProbe_zero L p x w hd hw η P.recd i hphys (by omega) hL _ _ _ _ _ ?_
  rw [hleg]
  rcases la_bound (Bbuf := L.block.Bbuf) (g := SC.KID.firstGap q.1.pos (x.t - q.1.pos) (marksOf x w c))
    hL hω with h0 | h1
  · exact Or.inl h0
  · right
    omega

end Vanish

end CritFPTAS.CA1V2J.P7K.S1.Cut
