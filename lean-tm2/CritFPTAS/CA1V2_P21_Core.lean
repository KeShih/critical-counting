import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P21_Expansion
import CritFPTAS.CA1V2_P21_Menu
import CritFPTAS.CA1V2_P21_Length
import CritFPTAS.CA1V2_P21_Static
import CritFPTAS.d6phi2N_arr2_view

/-!
# CA-1 v2, P21. Restriction of compatible placements

The common integral and the expansion into individual list occurrences
are in CA1V2_P21_Expansion. The simultaneous restriction of the frame
menus is in CA1V2_P21_Menu.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P21
open Finset MeasureTheory AH AH.N ReadoutAsm CA2 SC.Phi P8
set_option maxHeartbeats 190000
set_option maxRecDepth 4096

variable {d m : ℕ} (Q : Quadrature d m) (L : Plan d) (p : Par) (x : Instc d)
  (w : Word d x.t) (ρ : Fin x.t → Fin m)

/-! ### Span bounds before compatibility

The candidates in D7 are taken from the pre-compatibility universe.
Use the work-list invariant, even for candidates on failed paths.
This is the order part of the private P6 frame argument.
-/

section Geometry
open D4 SC.Words
variable {t : ℕ}

private def orderedBlock (b : Block d) : Prop :=
  ∀ v, b.terminal = .wd v → (b.stretch.head?.map fun u => u.s).getD v.s ≤ v.e

private lemma group_order {g : ℕ} {a : Replay d t} (ha : SC.Phi.Inv g a.work)
    {ys : List (Item d)} (hs : ys ⊆ a.work)
    (hp : ys.Pairwise fun u v => u.hi + g < v.lo)
    {ws : List (WWord d)} (hw : ∀ u ∈ ws, ∀ y ∈ ys, u.s ≤ y.lo) :
    ∀ bs ∈ group g a ys ws, ∀ b ∈ bs, orderedBlock b := by
  induction ys generalizing ws with
  | nil =>
    simp only [group]
    split <;> simp
  | cons y ys ih =>
    have hsub : ys ⊆ a.work := fun _ hy => hs (List.mem_cons_of_mem _ hy)
    obtain ⟨hgap,hpair⟩ := List.pairwise_cons.mp hp
    have hrest := ih hsub hpair (ws := []) (by simp)
    cases y with
    | ob lo hi att =>
      intro bs hbs b hb
      rw [group] at hbs
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hbs
      rcases List.mem_append.mp hb with hb | hb
      · unfold wallBlocks at hb
        split at hb
        · contradiction
        · rcases List.mem_cons.mp hb with rfl | hb
          · intro _ he; cases he
          · obtain ⟨z,_,rfl⟩ := List.mem_map.mp hb
            intro _ he; cases he
      · exact hrest l hl b hb
    | wd v =>
      have hv : v.s ≤ v.e := ha.lohi (.wd v) (hs List.mem_cons_self)
      have hm : orderedBlock ⟨ws,.wd v⟩ := by
        intro u he
        change Item.wd v = Item.wd u at he
        cases he
        cases ws with
        | nil => exact hv
        | cons u us => exact (hw u List.mem_cons_self (.wd v) List.mem_cons_self).trans hv
      have hclose : ∀ bs ∈ (group g a ys []).map (⟨ws, .wd v⟩ :: ·),
          ∀ b ∈ bs, orderedBlock b := by
        intro bs hbs b hb
        obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hbs
        rcases List.mem_cons.mp hb with rfl | hb
        · exact hm
        · exact hrest l hl b hb
      rw [group]
      split
      · simp
      split
      · have hnext : ∀ u ∈ ws ++ [v], ∀ y ∈ ys, u.s ≤ y.lo := by
          intro u hu y hy
          rcases List.mem_append.mp hu with hu | hu
          · exact hw _ hu y (List.mem_cons_of_mem _ hy)
          · obtain rfl := List.mem_singleton.mp hu
            have hg : u.e + g < y.lo := hgap y hy
            omega
        intro bs hbs
        exact (List.mem_append.mp hbs).elim (hclose bs) (ih hsub hpair hnext bs)
      · exact hclose

private lemma block_order {g R : ℕ} {a : Replay d t} {b : Block d}
    (hb : orderedBlock b) (s : Fin d)
    (hk : (skeleton R (restrictTo g R a b) s).tkind ≠ .wall) :
    (skeleton R (restrictTo g R a b) s).first ≤ (skeleton R (restrictTo g R a b) s).last := by
  have ht : terminal (restrictTo g R a b) = b.terminal := by
    change (b.stretch.map Item.wd ++ [b.terminal]).getLast?.getD _ = _
    simp
  have hs : stretch (restrictTo g R a b) = b.stretch := by
    change SC.Phi.words (b.stretch.map Item.wd ++ [b.terminal]).dropLast = _
    rw [List.dropLast_concat]
    unfold SC.Phi.words
    simp [List.filterMap_map]
  change D4.kind (terminal _) ≠ .wall at hk
  rw [ht] at hk
  cases he : b.terminal with
  | ob => simp [he,D4.kind] at hk
  | wd u =>
    have ho := hb u he
    simp only [IRec.first, IRec.last, skeleton, hs, ht, he, termRec]
    cases hx : b.stretch <;> rw [hx] at ho <;> exact ho

private lemma member_product {α β : Type} {f : α → List β}
    {xs : List α} {ys : List β} (h : ys ∈ D4.product (xs.map f)) {y : β} (hy : y ∈ ys) :
    ∃ a ∈ xs, y ∈ f a := by
  induction xs generalizing ys with
  | nil => simp [D4.product] at h; simp [h] at hy
  | cons a xs ih =>
    rw [List.map_cons,D4.product] at h
    obtain ⟨b,hb,hbs⟩ := List.mem_flatMap.mp h
    obtain ⟨bs,hs,rfl⟩ := List.mem_map.mp hbs
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨a,List.mem_cons_self,hb⟩
    · obtain ⟨i,hi,he⟩ := ih hs hy
      exact ⟨i,List.mem_cons_of_mem _ hi,he⟩

lemma implicit_span (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) {I : Part d x.t}
    (hi : I ∈ parts L p x) (hk : I.recd.base.implicitShape = true) :
    I.recd.base.first ≤ I.recd.base.last ∧ I.cost = I.recd.base.cost L.block.toV1 := by
  classical
  obtain ⟨v,_,hv⟩ := Finset.mem_biUnion.mp hi
  obtain ⟨c,hc,hi⟩ := List.mem_flatten.mp (List.mem_toFinset.mp hv)
  obtain ⟨a,ha,hc⟩ := List.mem_flatMap.mp hc
  have hInv := (P3.layer_valid p x L v (n := rounds L p x (permanents x.P v)) hr hg ha).1
  unfold split at hc
  split at hc
  · simp at hc
  split at hc
  · simp at hc; simp [hc] at hi
  obtain ⟨bs,hbs,hm⟩ := List.mem_flatMap.mp hc
  obtain ⟨w,_,hw⟩ := Finset.mem_biUnion.mp (Finset.mem_toList.mp (List.mem_filter.mp hm).1)
  obtain ⟨fs,hfs,hw⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hw)
  obtain ⟨wired,hwire,he⟩ := List.mem_filterMap.mp hw
  dsimp only at he
  split at he
  · cases he
    obtain ⟨G,hG,rfl⟩ := List.mem_map.mp hi
    obtain ⟨F,hF,hG⟩ := member_product hwire hG
    obtain ⟨r,hr,hF⟩ := member_product hfs hF
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hr
    obtain ⟨qs,_,rfl⟩ := List.mem_map.mp hG
    obtain ⟨s,_,hs⟩ := List.mem_flatMap.mp hF
    obtain ⟨front,_,hF⟩ := List.mem_flatMap.mp hs
    obtain ⟨back,_,rfl⟩ := List.mem_map.mp hF
    have ho := group_order hInv (List.Subset.refl _) (P3.separated hInv.gap hInv.lohi)
      (ws := []) (by simp) bs hbs b hb
    have hn := ne_wall_of_implicitShape hk
    exact ⟨block_order (g := L.block.g) (R := p.R) (a := a) ho s
      hn, rfl⟩
  · contradiction

end Geometry

/-! ### Dense paths and small retained costs -/

private lemma clear_span {f l : ℕ} (hg : 2 ≤ L.block.g) (ho : f ≤ l)
    (hc : Disjoint (padIv L.block.g f l) (obsOf L.block.g (permanents x.P w)))
    (ht : f ≤ x.t) :
    ¬ P3.Dense L.block.g x.t (permanents x.P w) ∧ L.block.g < (padIv L.block.g f l).card := by
  have hn (i : ℕ) (hi : i ∈ permanents x.P w) (h₁ : f ≤ i + L.block.g)
      (h₂ : i ≤ f + L.block.g) : False := by
    refine disjoint_left.mp hc (show max (f-ell0) (i-ell0) ∈ padIv L.block.g f l from ?_) ?_
    · simp only [padIv, mem_Icc, ell0]
      omega
    · refine mem_biUnion.mpr ⟨i,hi,?_⟩
      simp only [padIv, mem_Icc, ell0]
      omega
  constructor
  · intro hd
    obtain ⟨i,hi,h₁,h₂⟩ := hd f ht
    exact hn i hi h₁ h₂
  · have hp : L.block.g < f := by
      by_contra! he
      exact hn 0 (SCB25.mem_permBare_ends x.P w).1 (by omega) (by omega)
    simp only [padIv, Nat.card_Icc, ell0]
    omega

lemma name_clear (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {c : List (Part d x.t)} {n : Name L p x} (hn : ¬ ban L p x w c n) :
    ¬ P3.Dense L.block.g x.t (permanents x.P w) ∧ L.block.g < (iv L p x n).len := by
  classical
  obtain ⟨I,hi,he⟩ := ((D7.mem_names L p x _).mp n.property).1
  obtain ⟨hp,hk,_⟩ := mem_filter.mp hi
  have ho := (implicit_span L p x hr hg hp hk).1
  have he' : n.val.key = I.recd.key (D6.Grid L p x) := congrArg D7.Numerical.key he.symm
  have hst : n.val.key.st = I.recd.base.first - ell0 := by rw [he']; rfl
  have hl : n.val.key.len = I.recd.base.last + L.block.g - ell0 + 1 - n.val.key.st := by
    rw [he']; rfl
  have hd : Disjoint n.val.key.padPos (obsOf L.block.g (permanents x.P w)) := by
    by_contra h
    exact hn (Or.inl h)
  have hk' := (D7.name_legal L p x n).1
  unfold NameKey.schedIv at hk'
  split at hk'
  · next hs =>
    have ht : I.recd.base.first ≤ x.t := by unfold ell0 at hst hl; omega
    have hpad : n.val.key.padPos =
        padIv L.block.g I.recd.base.first I.recd.base.last := by
      ext i
      simp only [NameKey.padPos, mem_Ico, padIv, mem_Icc]
      omega
    rw [hpad] at hd
    obtain ⟨h₁,h₂⟩ := clear_span L x w hg ho hd ht
    rw [← hpad, NameKey.padPos, Nat.card_Ico, Nat.add_sub_cancel_left] at h₂
    rw [(D9.iv_data L p x n).2.1]
    exact ⟨h₁,h₂⟩
  · contradiction

lemma placement_part {c : List (Part d x.t)} (hc : c ∈ D8.placements L p x w)
    {I : Part d x.t} (hi : I ∈ c) :
    I ∈ parts L p x ∧ D4.valid L x w c := by
  classical
  obtain ⟨ha,hb⟩ := List.mem_filter.mp hc
  refine ⟨mem_biUnion.mpr ⟨w,mem_univ _, List.mem_toFinset.mpr
    (List.mem_flatten.mpr ⟨c,ha,hi⟩)⟩,?_⟩
  rcases of_decide_eq_true hb with he | ⟨_,hv⟩
  · simp [he] at hi
  · exact hv

lemma implicit_clear (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {c : List (Part d x.t)} (hc : c ∈ D8.placements L p x w)
    {I : Part d x.t} (hi : I ∈ c) (hk : I.recd.base.implicitShape = true) :
    ¬ P3.Dense L.block.g x.t (permanents x.P w) ∧ L.block.g < D8.zGrade c := by
  obtain ⟨hp,hv⟩ := placement_part L p x w hc hi
  obtain ⟨ho,hez⟩ := implicit_span L p x hr hg hp hk
  obtain ⟨hf,hob⟩ := hv.1 I hi
  have hn := ne_wall_of_implicitShape hk
  have hd := hob.2
  rw [if_neg hn] at hd
  have hu := (suppOK4_iff_of_ne_wall hn).mp hf.2.2.2.2.2.2.2.1
  have ht : I.recd.base.first ≤ x.t := by
    have hm : I.recd.base.first ∈ I.recd.base.pad L.block.toV1 := by
      change _ ∈ padIv L.block.g _ _
      simp only [padIv, mem_Icc, ell0]
      omega
    exact Nat.le_of_lt_succ (mem_range.mp (hu (mem_union_left _ (mem_union_left _ hm))))
  obtain ⟨h₁,h₂⟩ := clear_span L x w hg ho hd ht
  refine ⟨h₁,lt_of_lt_of_le h₂ (le_trans ?_
    (show I.cost ≤ D8.zGrade c from List.le_sum_of_mem (List.mem_map_of_mem hi)))⟩
  rw [hez,IRec.cost, if_neg hn]
  change (I.recd.base.pad L.block.toV1).card ≤ _
  omega

/-- No side can contain a surviving unhit record when the retained
cost is at most the gap or the permanent points cover the path. -/
lemma no_extensions (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (a : A3) (k b : ℕ)
    (hd : k ≤ L.block.g ∨ P3.Dense L.block.g x.t (permanents x.P w)) :
    remaining Q L p x w ρ a k b = 0 ∧ extensions Q L p x w ρ a k b = 0 := by
  classical
  constructor
  · have he : ((missingLists L p x w).filter fun c =>
        decide (D8.uGrade c = a ∧ D8.zGrade c = k)) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro c hc
      obtain ⟨hm,hk⟩ := List.mem_filter.mp hc
      obtain ⟨hc,hn⟩ := List.mem_filter.mp hm
      apply of_decide_eq_true hn
      intro I hi him
      obtain ⟨h₁,h₂⟩ := implicit_clear L p x w hr hg hc hi him
      rw [(of_decide_eq_true hk).2] at h₂
      exact False.elim (hd.elim (Nat.not_le.mpr h₂) h₁)
    rw [remaining,he]; rfl
  · unfold extensions
    suffices hzero : ∀ c : List (Part d x.t),
        (∑ F ∈ (allowed Q L p x w c).erase ∅, ∑ j ∈ surviving L p x c F a k,
          amount L p x a k b (occurrence Q L p x w ρ c F j)) = 0 by simp [hzero]
    intro c
    refine sum_eq_zero fun F hF => sum_eq_zero fun j hj => ?_
    obtain ⟨hne,hF⟩ := mem_erase.mp hF
    obtain ⟨n,hn⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    obtain ⟨h₁,h₂⟩ := name_clear L p x w hr hg (c := c) (n := n)
      ((mem_filter.mp hF).2.2 n hn)
    have hw : (iv L p x n).len ≤ ∑ m ∈ F, (iv L p x m).len :=
      single_le_sum (f := fun m => (iv L p x m).len) (fun _ _ => Nat.zero_le _) hn
    have ht := length_le_of_mem L p x hj
    exact False.elim (hd.elim (fun h => by omega) h₁)

section Plan
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "D₀" => (make hd Q ε h p x)
local notation "A₀" => (aux hd Q ε h p x)

/-- Both integrability conditions and equality for every retained order
up to the gap, as well as all orders on densely obstructed paths. -/
theorem regroup_dense_or_low (hx : OK (L₀).K ε p x) (w : Word d x.t) (hw : x.P.live w)
    (ρ : Fin x.t → Fin m) (a : A3) (k b : ℕ) (hk : keep (H p x) a k b)
    (hc : k ≤ (L₀).block.g ∨ P3.Dense (L₀).block.g x.t (permanents x.P w)) :
    Integrable (fun η : Ω L₀ p x => coefRet a k b (jetSum D₀ w ρ η)) (μ L₀ p x) ∧
    Integrable (fun η : Ω L₀ p x => coefRet a k b (middle D₀ A₀ w ρ η)) (μ L₀ p x) ∧
    (∫ η : Ω L₀ p x, coefRet a k b (jetSum D₀ w ρ η) ∂μ L₀ p x) =
      ∫ η : Ω L₀ p x, coefRet a k b (middle D₀ A₀ w ρ η) ∂μ L₀ p x := by
  have hg : 2 ≤ (L₀).block.g := (show 2 ≤ 6 by decide).trans (le_max_left _ _)
  obtain ⟨hl,hr⟩ := no_extensions Q L₀ p x w ρ hx.1 hg a k b hc
  exact ⟨P9.integrable_jetSum hd Q ε h p x w ρ a k b hk,
    integrable_middle hd Q ε h p x w ρ a k b,
    (coefficient_iff hd Q ε h p x hx w hw ρ a k b hk).mpr (hl.trans hr.symm)⟩


/-- Only orders strictly above the gap on paths with a gap in the
permanent cover can require a nonempty extension. -/
theorem regroup_sparse_iff (hx : OK (L₀).K ε p x) :
    Exchange D₀ (jetSum D₀) (middle D₀ A₀) ↔
    ∀ w : Word d x.t, x.P.live w →
      ¬ P3.Dense (L₀).block.g x.t (permanents x.P w) →
      ∀ ρ a k b, keep (H p x) a k b → (L₀).block.g < k →
      remaining Q L₀ p x w ρ a k b = extensions Q L₀ p x w ρ a k b := by
  constructor
  · exact fun he w hw _ ρ a k b hk _ =>
      (regroup_iff hd Q ε h p x hx).mp he w hw ρ a k b hk
  intro he w hw ρ a k b hk
  by_cases hc : k ≤ (L₀).block.g ∨ P3.Dense (L₀).block.g x.t (permanents x.P w)
  · exact regroup_dense_or_low hd Q ε h p x hx w hw ρ a k b hk hc
  exact ⟨P9.integrable_jetSum hd Q ε h p x w ρ a k b hk,
    integrable_middle hd Q ε h p x w ρ a k b,
    (coefficient_iff hd Q ε h p x hx w hw ρ a k b hk).mpr
      (he w hw (not_or.mp hc).2 ρ a k b hk (lt_of_not_ge (not_or.mp hc).1))⟩

theorem regroup_short (hx : OK (L₀).K ε p x)
    (hc : H p x ≤ (L₀).block.g ∨ x.t ≤ 2 * (L₀).block.g + 1) :
    Exchange D₀ (jetSum D₀) (middle D₀ A₀) := by
  intro w hw ρ a k b hk
  apply regroup_dense_or_low hd Q ε h p x hx w hw ρ a k b hk
  exact hc.imp (fun h => hk.2.1.trans h) (P3.dense_short L₀ x w)

end Plan


/-! ### Restricting the arrow and exclusion tests

Arrow targets in an unhit record are empty. Thus deleting all unhit
records simultaneously preserves every witness of an incoming arrow.
The proofs here concern membership and do not identify list positions.
-/

section Restriction
variable {t : ℕ}

def Unhit (c : List (Part d t)) (I : Part d t) : Prop :=
  I.recd.base.implicitShape = true ∧ ∀ J ∈ c, I.recd.base.tmark ∉ J.recd.base.tgts

open Classical in
def retained (c : List (Part d t)) := c.filter fun I => decide (¬ Unhit c I)

open Classical in
def removed (c : List (Part d t)) := c.filter fun I => decide (Unhit c I)

lemma in_retained {c : List (Part d t)} {I : Part d t} :
    I ∈ retained c ↔ I ∈ c ∧ ¬ Unhit c I := by
  classical
  simp only [retained, List.mem_filter, decide_eq_true_eq]

lemma in_removed {c : List (Part d t)} {I : Part d t} :
    I ∈ removed c ↔ I ∈ c ∧ Unhit c I := by
  classical
  simp only [removed, List.mem_filter, decide_eq_true_eq]

private lemma no_targets {I : IRec d} (h : I.implicitShape = true) : I.tgts = ∅ := by
  -- The static row clause of KID4N_valid4_split_rd.lean:32–40.
  simp only [IRec.implicitShape,Bool.and_eq_true,List.all_eq_true] at h
  ext a
  simp only [IRec.tgts, List.mem_toFinset, List.mem_filterMap, Finset.notMem_empty, iff_false]
  rintro ⟨r, hr, ha⟩
  have he := h.1.1.2 r hr
  simp only [RowD.isStatic,Bool.and_eq_true] at he
  rw [Option.isNone_iff_eq_none.mp he.1.2] at ha
  cases ha

lemma retained_all (c : List (Part d t)) : D9.allRecorded (retained c) := by
  intro I hi hk
  obtain ⟨hi,hn⟩ := in_retained.mp hi
  by_contra h
  apply hn
  refine ⟨hk,fun J hj ht => h ⟨J,in_retained.mpr ⟨hj,?_⟩,ht⟩⟩
  intro hJ
  rw [no_targets hJ.1] at ht
  exact notMem_empty _ ht

lemma removed_nonempty (c : List (Part d t)) : removed c ≠ [] ↔ ¬ D9.allRecorded c := by
  constructor
  · intro hn hall
    obtain ⟨I,hi⟩ := List.exists_mem_of_ne_nil _ hn
    obtain ⟨hi,hk,hno⟩ := in_removed.mp hi
    obtain ⟨J,hj,ht⟩ := hall I hi hk
    exact hno J hj ht
  · intro hn he
    apply hn
    intro I hi hk
    by_contra ht
    have hI : I ∈ removed c := in_removed.mpr ⟨hi,hk,fun J hj hJ => ht ⟨J,hj,hJ⟩⟩
    simp [he] at hI

lemma restrict_perm (c : List (Part d t)) : c.Perm (retained c ++ removed c) := by
  classical
  simpa only [retained,removed,decide_not, Bool.not_not] using
    (List.filter_append_perm (fun I => decide (¬ Unhit c I)) c).symm

lemma restrict_grades (c : List (Part d t)) :
    D8.uGrade c = D8.uGrade (retained c) + D8.uGrade (removed c) ∧
    D8.zGrade c = D8.zGrade (retained c) + D8.zGrade (removed c) := by
  constructor
  · simpa only [D8.uGrade,List.map_append,List.sum_append] using
      ((restrict_perm c).map Part.intrinsic).sum_eq
  · simpa only [D8.zGrade,List.map_append,List.sum_append] using
      ((restrict_perm c).map Part.cost).sum_eq

lemma restrict_piece (c : List (Part d x.t)) (η : Ω L p x) :
    piece Q L p x w ρ c η =
      piece Q L p x w ρ (retained c) η * piece Q L p x w ρ (removed c) η := by
  simpa only [piece,List.map_append,List.prod_append] using
    ((restrict_perm c).map (jet Q L p x w ρ η)).prod_eq

open Classical in
def projected (c : List (Part d x.t)) : Finset (Name L p x) :=
  univ.filter fun n => ∃ I ∈ removed c, D7.project (D6.Grid L p x) I = n.val

lemma mem_projected {c : List (Part d x.t)} {n : Name L p x} :
    n ∈ projected L p x c ↔ ∃ I ∈ removed c, D7.project (D6.Grid L p x) I = n.val := by
  classical
  simp only [projected,mem_filter,mem_univ,true_and]

private lemma projected_pad {c : List (Part d x.t)} (hv : D4.valid L x w c)
    {I : Part d x.t} (hi : I ∈ removed c) {n : Name L p x}
    (he : D7.project (D6.Grid L p x) I = n.val) :
    n.val.key.padPos = I.recd.base.pad L.block.toV1 ∧
    (iv L p x n).times = I.recd.base.pad L.block.toV1 := by
  obtain ⟨hi,hk,_⟩ := in_removed.mp hi
  have hf : 1 ≤ I.recd.base.first :=
    (hv.1 I hi).1.2.1.resolve_right (ne_wall_of_implicitShape hk)
  have hp : n.val.key.padPos = I.recd.base.pad L.block.toV1 := by
    rw [← he]
    exact (IRec2.pad_eq_key (D6.Grid L p x) I.recd hf).symm
  refine ⟨hp,?_⟩
  rw [← hp, SchedInterval.times, (D9.iv_data L p x n).1, (D9.iv_data L p x n).2.1]
  rfl

/-- Every numerical name of an unhit occurrence survives all three
recorded exclusion tests, including marks of earlier stretch pivots. -/
lemma projected_allowed {c : List (Part d x.t)} (hc : c ∈ D8.placements L p x w) :
    projected L p x c ∈ allowed Q L p x w (retained c) := by
  classical
  refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
  · intro n hn m hm hne
    obtain ⟨I,hi,he⟩ := (mem_projected L p x).mp hn
    obtain ⟨J,hj,hf⟩ := (mem_projected L p x).mp hm
    have hv := (placement_part L p x w hc (in_removed.mp hi).1).2
    have hp := (projected_pad L p x w hv hi he).2
    have hq := (projected_pad L p x w hv hj hf).2
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (in_removed.mp hi).1
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp (in_removed.mp hj).1
    have hij : i ≠ j := by
      intro e
      subst j
      exact hne (Subtype.ext (he.symm.trans hf))
    have hd := hv.2.2.1 i (mem_univ _) j (mem_univ _) hij
    refine disjoint_left.mpr fun r hr hs => ?_
    have hr' : r.val ∈ (iv L p x n).times := (mem_filter.mp hr).2
    have hs' : r.val ∈ (iv L p x m).times := (mem_filter.mp hs).2
    rw [hp] at hr'
    rw [hq] at hs'
    exact disjoint_left.mp hd hr' hs'
  · intro n hn
    obtain ⟨I,hi,he⟩ := (mem_projected L p x).mp hn
    have hv := (placement_part L p x w hc (in_removed.mp hi).1).2
    have hp := (projected_pad L p x w hv hi he).1
    obtain ⟨hi,hk⟩ := in_removed.mp hi
    rintro (hobs | ⟨J,hj,hforb⟩)
    · have hdis := (hv.1 I hi).2.2
      rw [if_neg (ne_wall_of_implicitShape hk.1)] at hdis
      exact hobs (hp.symm ▸ hdis)
    obtain ⟨hj,hnj⟩ := in_retained.mp hj
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hi
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hj
    have hij : i ≠ j := by intro e; subst j; exact hnj hk
    rcases hforb with hpad | hmark | ht
    · rw [hp] at hpad
      exact hpad (hv.2.2.1 i (mem_univ _) j (mem_univ _) hij)
    · rw [← he] at hmark
      exact hmark (hv.2.2.2.1 j (mem_univ _) i (mem_univ _))
    · rw [← he] at ht
      exact hk.2 _ (List.get_mem c j) ht
end Restriction


/-! ### Validity survives deletion

The row lists before and after restriction can use different enumerations.
Disjointness of words preserves the first row of each remaining word.
-/

section Rows

private lemma carrier_rows {α : Type} [Fintype α] (π : α → IRec2 d)
    (hw : ∀ i j, i ≠ j → Disjoint (π i).words (π j).words)
    (i : α) {y : RowX d} (hy : y ∈ (π i).rx) :
    firstOfWord (rowsOf π univ) y.wd = firstOfWord (π i).rx y.wd := by
  classical
  have he : ∃ u, firstOfWord (π i).rx y.wd = some u := by
    cases h : firstOfWord (π i).rx y.wd with
    | some u => exact ⟨u,rfl⟩
    | none => exact False.elim ((List.find?_eq_none.mp h y hy) (by simp))
  obtain ⟨u,hu⟩ := he
  rw [hu]
  unfold firstOfWord rowsOf
  rw [List.find?_flatMap, List.findSome?_eq_some_iff]
  obtain ⟨l,r,hl⟩ := List.mem_iff_append.mp
    (Finset.mem_toList.mpr (mem_univ i))
  refine ⟨l,i,r,hl,hu,?_⟩
  intro j hj
  have hne : j ≠ i := by
    intro h
    subst j
    have hnd := Finset.nodup_toList (univ : Finset α)
    rw [hl, List.nodup_append] at hnd
    exact hnd.2.2 i hj i List.mem_cons_self rfl
  apply List.find?_eq_none.mpr
  intro z hz hzy
  have he : z.wd = y.wd := by simpa using hzy
  exact disjoint_left.mp (hw j i hne)
    (List.mem_toFinset.mpr (List.mem_map.mpr ⟨z,hz,he⟩))
    (List.mem_toFinset.mpr (List.mem_map_of_mem hy))

private lemma rows_restrict {r s : List (RowX d)}
    (hsub : r ⊆ s) (hr : (r.map RowX.rid).Nodup) (hs : (s.map RowX.rid).Nodup)
    (hfirst : ∀ y ∈ r, firstOfWord s y.wd = firstOfWord r y.wd)
    (hrecv : ∀ y ∈ r, ∀ j, y.rcv = some j → ∃ z ∈ r, z.rid = j) (hv : ConvRows s) :
    ConvRows r := by
  have hedge (a b : ℕ ⊕ ℕ) (he : (arrowView r).edge a b) :
      (arrowView s).out a = (arrowView r).out a ∧
      (arrowView s).word a = (arrowView r).word a ∧
      (arrowView s).word b = (arrowView r).word b ∧
      (arrowView s).copy a = (arrowView r).copy a ∧
      (arrowView s).copy b = (arrowView r).copy b ∧
      (∀ k, b = (arrowView s).carrier k → b = (arrowView r).carrier k) := by
    cases a with
    | inr i => simp [Probe2A2.ArrowData.edge,arrowView] at he
    | inl i =>
      have hi : ∃ y ∈ r, y.rid = i ∧ y.rcv = some (b.elim id id) ∧ b = .inl (b.elim id id) := by
        cases hl : lookupR r i with
        | none => simp [Probe2A2.ArrowData.edge,arrowView,hl] at he
        | some y =>
          refine ⟨y,List.mem_of_find?_eq_some hl,by simpa using List.find?_some hl,?_⟩
          simp only [Probe2A2.ArrowData.edge,arrowView,hl,Option.map_some,Option.getD_some] at he
          cases ho : y.out <;> cases hc : y.rcv <;> simp [outOf,ho,hc] at he <;>
            subst b <;> simp
      obtain ⟨y,hy,rfl,hj,hb⟩ := hi
      cases b with
      | inr => contradiction
      | inl j =>
        obtain ⟨z,hz,hzj⟩ := hrecv y hy j hj
        subst j
        refine ⟨?_,?_,?_,?_,?_,?_⟩
        all_goals try simp only [arrowView,viewWord,lookupR_of_mem hr hy,
          lookupR_of_mem hs (hsub hy),lookupR_of_mem hr hz,lookupR_of_mem hs (hsub hz)]
        intro k hk
        have hw := arrowView_carrierWord hs k
        change Sum.inl z.rid = (arrowView s).carrier k at hk
        rw [← hk] at hw
        have he : z.wd = k := by simpa [arrowView, viewWord,lookupR_of_mem hs (hsub hz)] using hw
        rw [← he] at hk ⊢
        simpa only [arrowView,hfirst z hz] using hk
  obtain ⟨h2,hl,h3,h4,hc⟩ := hv
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro a k b ha
    obtain ⟨ho,hw,_⟩ := hedge a b (.inl ⟨_,ha⟩)
    change k ≠ (arrowView r).word a
    rw [← hw]
    exact h2 _ _ _ (ho.trans ha)
  · intro a k b ha
    obtain ⟨ho,_,hw,_⟩ := hedge a b (.inl ⟨_,ha⟩)
    rw [← hw]
    exact hl _ _ _ (ho.trans ha)
  · intro a k b ha
    obtain ⟨ho,_,_,_,_,hf⟩ := hedge a b (.inl ⟨_,ha⟩)
    exact hf k (h3 _ _ _ (ho.trans ha))
  · intro a b ha
    obtain ⟨ho,hw,hz,_⟩ := hedge a b (.inr ha)
    rw [← hw,← hz]
    exact h4 _ _ (ho.trans ha)
  · intro a b ha
    obtain ⟨ho,_,_,hu,hv,_⟩ := hedge a b ha
    rw [← hu,← hv]
    apply hc
    unfold Probe2A2.ArrowData.edge
    rw [ho]
    exact ha

end Rows


/-- The incoming-arrow witnesses in the restricted list have the same
owners, incidence identifiers and carriers. -/
theorem sub_valid {c b : List (Part d x.t)} (hv : D4.valid L x w c) (hbc : b.Sublist c)
    (hclosed : ∀ I ∈ c, ∀ J ∈ b, I.recd.base.tmark ∈ J.recd.base.tgts → I ∈ b) :
    D4.valid L x w b := by
  classical
  let π := D4.placed c
  let τ := D4.placed b
  obtain ⟨e,he⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp hbc
  have eq (i) : π (e i) = τ i := congrArg Part.recd (he i).symm
  obtain ⟨hw,hn,hd,hf,ha,ht,hpair,hr,hrd,hwd,hu,hrc,ho,hv⟩ := hv
  have hmem (i : Fin b.length) : b.get i ∈ c := hbc.subset (List.get_mem _ _)
  have hback (j : Fin c.length) (i : Fin b.length) (h : (π j).base.tmark ∈ (τ i).base.tgts) :
      ∃ k, τ k = π j := by
    have hj : c.get j ∈ b := hclosed _ (List.get_mem _ _) _ (List.get_mem _ i) h
    obtain ⟨k,hk⟩ := List.mem_iff_get.mp hj
    exact ⟨k,congrArg Part.recd hk⟩
  have hrecv : ∀ i ∈ (univ : Finset (Fin b.length)), ∀ q ∈ (τ i).base.rows.zip (τ i).rx,
      ∀ r, q.2.rcv = some r → ∃ j ∈ univ, r ∈ (τ j).rids ∧ q.1.tgt = some (τ j).base.tmark := by
    intro i _ q hq r h
    obtain ⟨j,_,hrj,heq⟩ := hrc (e i) (mem_univ _) q (by rw [show D4.placed c _ = _ from eq i]; exact hq) r h
    obtain ⟨k,hk⟩ := hback j i (List.mem_toFinset.mpr
      (List.mem_filterMap.mpr ⟨q.1,(List.of_mem_zip hq).1,heq⟩))
    exact ⟨k,mem_univ _,by rw [hk]; exact ⟨hrj,heq⟩⟩
  have hnd : ∀ i ∈ univ, (τ i).rids.Nodup := by
    intro i _
    rw [← eq]
    exact hr _ (mem_univ _)
  have hdis : ∀ i ∈ univ, ∀ j ∈ univ, i ≠ j →
      Disjoint (τ i).rids.toFinset (τ j).rids.toFinset := by
    intro i _ j _ hij
    rw [← eq,← eq]
    exact hrd _ (mem_univ _) _ (mem_univ _) (e.injective.ne hij)
  have hwds : ∀ i j, i ≠ j → Disjoint (τ i).words (τ j).words := by
    intro i j hij
    rw [← eq,← eq]
    exact hwd _ (mem_univ _) _ (mem_univ _) (e.injective.ne hij)
  change (∀ I ∈ b, _) ∧ SelfNarrow τ univ ∧ SC.KID.ValidR2NoL3 _ τ _ univ
  refine ⟨fun I hi => hw I (hbc.subset hi), ?_, ?_, ?_, ?_, ?_, ?_, hnd, hdis,
    fun i _ j _ => hwds i j, ?_, hrecv, ?_, ?_⟩
  · intro i _
    rw [← eq]
    exact hn _ (mem_univ _)
  · intro i _ j _ hij
    rw [← eq,← eq]
    exact hd _ (mem_univ _) _ (mem_univ _) (e.injective.ne hij)
  · intro i _ j _
    rw [← eq,← eq]
    exact hf _ (mem_univ _) _ (mem_univ _)
  · intro i _
    rw [← eq]
    exact ha _ (mem_univ _)
  · intro i _ a hat
    obtain ⟨j,_,hj⟩ := ht (e i) (mem_univ _) a (by rw [show D4.placed c _ = _ from eq i]; exact hat)
    obtain ⟨k,hk⟩ := hback j i (by rw [show (π j).base.tmark = _ from hj]; exact hat)
    exact ⟨k,mem_univ _, by rw [hk]; exact hj⟩
  · intro i _ j _
    rw [← eq,← eq]
    intro hij
    exact hpair _ (mem_univ _) _ (mem_univ _) (hij.imp_left (congrArg e))
  · intro i _ j _
    rw [← eq,← eq]
    exact fun h => e.injective (hu _ (mem_univ _) _ (mem_univ _) h)
  · intro i _ q hq j _
    rw [← eq] at hq
    rw [← eq]
    exact ho _ (mem_univ _) _ hq _ (mem_univ _)
  · have hfirst (y : RowX d) (hy : y ∈ rowsOf τ univ) :
        ∃ i, y ∈ (τ i).rx := by
      obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hy
      exact ⟨i,hi⟩
    refine rows_restrict ?_ (rowsOf_nodup hnd hdis) (rowsOf_nodup hr hrd) ?_ ?_ hv
    · intro y hy
      obtain ⟨i,hi⟩ := hfirst y hy
      rw [← eq] at hi
      exact SC.Phi.N2.ArrView.mem_rowsOf (mem_univ _) hi
    · intro y hy
      obtain ⟨i,hi⟩ := hfirst y hy
      rw [carrier_rows τ hwds i hi]
      rw [← eq] at hi ⊢
      exact carrier_rows π (fun i j => hwd i (mem_univ _) j (mem_univ _)) (e i) hi
    · intro y hy r hyr
      obtain ⟨i,hi⟩ := hfirst y hy
      have hlen : (τ i).rx.length = (τ i).base.rows.length := (hw _ (hmem i)).1.1
      obtain ⟨a,_,ha⟩ := SC.Phi.N2.ArrView.exists_row_of_rx hlen hi
      obtain ⟨j,hj,hrj,_⟩ := hrecv i (mem_univ _) (a,y) ha r hyr
      obtain ⟨z,hz,heq⟩ := List.mem_map.mp hrj
      exact ⟨z,SC.Phi.N2.ArrView.mem_rowsOf hj hz,heq⟩


theorem retained_valid {c : List (Part d x.t)} (hv : D4.valid L x w c) :
    D4.valid L x w (retained c) :=
  sub_valid L x w hv List.filter_sublist fun _ hi _ hj h =>
    in_retained.mpr ⟨hi,fun hk => hk.2 _ (List.filter_sublist.subset hj) h⟩

theorem rest_valid {s : Transport.Triple d x.t} (hs : Transport.Triple.Ready L x w s) :
    D4.valid L x w s.rest := by
  have hsub : s.rest.Sublist s.all :=
    ((List.Sublist.refl s.after).cons s.mid).append_left s.before
  apply sub_valid L x w hs.1 hsub
  intro I hi J hj ht
  rcases List.mem_append.mp hi with h|h
  · exact List.mem_append_left _ h
  rcases List.mem_cons.mp h with rfl|h
  · exact False.elim (hs.2.2 _ (hsub.subset hj) ht)
  exact List.mem_append_right _ h

theorem retained_compatible {c : List (Part d x.t)} (hc : compatible L p x w c) :
    compatible L p x w (retained c) := by
  classical
  rcases hc with rfl | ⟨h,hv⟩
  · exact Or.inl rfl
  refine Or.inr ⟨decorate_filter L p x w h hv _ ?_,retained_valid L x w hv⟩
  intro I _ hi
  simpa [Unhit] using hi

private lemma decorated_of_compatible {c : List (Part d x.t)}
    (hc : compatible L p x w c) : c ∈ D4.decorate L p x w (c.map Part.hist) := by
  classical
  rcases hc with rfl | ⟨h,_⟩
  · simp [D4.decorate,D4.product,D4.cyclesOK,D4.matrix]
  · exact h

/-- For a valid list, membership in the actual placement filter splits
into the full history enumeration, the compatible retained menu and
one check per removed position. -/
theorem placement_iff {c : List (Part d x.t)} (hv : D4.valid L x w c) :
    c ∈ D8.placements L p x w ↔
      c ∈ (finals L p x (permanents x.P w)).flatMap (split L p x) ∧
      compatible L p x w (retained c) ∧
      ∀ I ∈ removed c, [I] ∈ D4.decorate L p x w [I.hist] := by
  classical
  rw [D8.placements,List.mem_filter,decide_eq_true_eq]
  refine and_congr_right fun _ => ?_
  constructor
  · intro hc
    refine ⟨retained_compatible L p x w hc,?_⟩
    intro I hi
    obtain ⟨hi,ht,_⟩ := in_removed.mp hi
    exact decorate_static L p x w (decorated_of_compatible L p x w hc) hi ht
  · rintro ⟨hc,hi⟩
    refine Or.inr ⟨?_,hv⟩
    apply decorate_merge L p x w (fun I => decide (¬ Unhit c I)) [] c
      (decorated_of_compatible L p x w hc)
    intro I hm hh
    have he : Unhit c I := by simpa using hh
    exact ⟨he.1,hi _ (in_removed.mpr ⟨hm,he⟩)⟩

/-- Restriction leaves only the replay enumeration to check for
membership in the recorded list. -/
theorem retained_recorded_iff {c : List (Part d x.t)} (hc : c ∈ D8.placements L p x w)
    (hk : D8.zGrade c ≤ H p x) :
    retained c ∈ recorded L p x w ↔
      retained c ∈ (finals L p x (permanents x.P w)).flatMap (split L p x) := by
  classical
  have hco := retained_compatible L p x w (c := c)
    (of_decide_eq_true (List.mem_filter.mp hc).2)
  have hb : D8.zGrade (retained c) ≤ H p x := by rw [(restrict_grades c).2] at hk; omega
  simp only [recorded,D8.placements,List.mem_filter,decide_eq_true_eq,hco,hb,retained_all,
    and_self,and_true]

/-- Distinct positions of unhit intervals project to distinct numerical
names, even before checking the D7 schedule. -/
theorem removed_inj {c : List (Part d x.t)} (hv : D4.valid L x w c) :
    Function.Injective (fun i => D7.project (D6.Grid L p x) ((removed c).get i)) := by
  have hsub : (removed c).Sublist c := List.filter_sublist
  obtain ⟨e,he⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp hsub
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hu,_⟩ := hv
  intro i j h
  apply e.injective
  apply hu _ (mem_univ _) _ (mem_univ _)
  change (c.get (e i)).recd.base.tmark = (c.get (e j)).recd.base.tmark
  rw [← he,← he]
  exact congrArg (fun n : D7.Numerical d => n.key.site) h

theorem projected_card {c : List (Part d x.t)} (hc : c ∈ D8.placements L p x w)
    (hk : D8.zGrade c ≤ H p x)
    (hl : ∀ I ∈ removed c, D7.legal x.t (H p x) L.K.Clen (I.recd.key (D6.Grid L p x))) :
    (projected L p x c).card = (removed c).length := by
  classical
  let g : Part d x.t → D7.Numerical d := D7.project (D6.Grid L p x)
  have hn (I) (hi : I ∈ removed c) : g I ∈ D7.names L p x := by
    obtain ⟨hm,hb⟩ := in_removed.mp hi
    have hl' : I.cost ≤ D8.zGrade c := List.le_sum_of_mem (List.mem_map_of_mem hm)
    exact (D7.mem_names L p x _).mpr ⟨⟨I,mem_filter.mpr
      ⟨(placement_part L p x w hc hm).1,hb.1,hl'.trans hk⟩,rfl⟩,hl I hi⟩
  let f : Fin (removed c).length → Name L p x := fun i =>
    ⟨g ((removed c).get i),hn _ (List.get_mem _ _)⟩
  have hi : Function.Injective f := by
    intro i j he
    have hv := (placement_part L p x w hc (in_removed.mp (List.get_mem (removed c) i)).1).2
    exact removed_inj L p x w hv (congrArg Subtype.val he)
  have he : projected L p x c = univ.image f := by
    ext n
    rw [mem_projected,mem_image]
    constructor
    · rintro ⟨I,hi,hg⟩
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hi
      exact ⟨i,mem_univ _,Subtype.ext hg⟩
    · rintro ⟨i,_,rfl⟩
      exact ⟨_,List.get_mem _ i,rfl⟩
  rw [he,card_image_of_injective _ hi,card_univ,Fintype.card_fin]


/-! ### Static weights at the exact retained grade

After setting the auxiliary variable to one, an unhit interval is a
single monomial. Multiplication by the entire family therefore only
shifts the original degree and cost. All the Taylor degree belongs to
the retained list.
-/

section Static

lemma static_scalar {I : Part d x.t} (hi : I.recd.base.implicitShape = true)
    (η : Ω L p x) :
    D8.scalar L p x w η Q ρ I = fun _ => D8.scalar L p x w η Q ρ I 0 := by
  funext v
  unfold D8.scalar
  refine congrArg₂ (fun a b : ℂ => a * b) rfl (congrArg List.prod ?_)
  apply List.map_congr_left
  intro q hq
  simp only [IRec.implicitShape,Bool.and_eq_true] at hi
  have hr := List.all_eq_true.mp hi.1.1.2 q.1 (List.of_mem_zip hq).1
  simp only [RowD.isStatic,Bool.and_eq_true,decide_eq_true_eq] at hr
  simp only [D8.row,hr.1.1.1]
  split <;> simp

private lemma mono_static (a : A3) (k e : ℕ) (z : ℂ) :
    setE1 (MvPolynomial.C z * RD12L.d7Mono a k 0 e) =
      MvPolynomial.monomial (retExp a k 0) z := by
  -- CA1V2_P9.lean:138, with Taylor order zero.
  simp [setE1, RD12L.d7Mono, PhiIn.monoU]
  simp only [MvPolynomial.X_pow_eq_monomial,MvPolynomial.monomial_mul,MvPolynomial.C_apply,
    zero_add,mul_one,retExp,Finsupp.single_zero,add_zero]

lemma static_jet {I : Part d x.t} (hi : I.recd.base.implicitShape = true)
    (ha : I.intrinsic.1 + I.intrinsic.2.1 + I.intrinsic.2.2 ≤ H p x)
    (hk : I.cost ≤ H p x) (η : Ω L p x) :
    setE1 (jet Q L p x w ρ η I) =
      MvPolynomial.monomial (retExp I.intrinsic I.cost 0) (D8.scalar L p x w η Q ρ I 0) := by
  rw [jet, if_pos ⟨ha,hk⟩, sum_eq_single 0]
  · exact mono_static _ _ _ _ |>.trans (by simp [taylorCoef])
  · intro i _ hn
    rw [static_scalar Q L p x w ρ hi η]
    simp [taylorCoef,iteratedDeriv_const,hn]
  · simp

private lemma ret_add (a u : A3) (k v b : ℕ) :
    retExp (a + u) (k + v) b = retExp a k b + retExp u v 0 := by
  simp only [retExp,Prod.fst_add,Prod.snd_add,Finsupp.single_add,Finsupp.single_zero,add_zero]
  abel

def unhitValue (s : List (Part d x.t)) (η : Ω L p x) : ℂ :=
  (s.map fun I => D8.scalar L p x w η Q ρ I 0).prod

private lemma static_list (s : List (Part d x.t)) (η : Ω L p x)
    (h : ∀ I ∈ s, I.recd.base.implicitShape = true ∧
      I.intrinsic.1 + I.intrinsic.2.1 + I.intrinsic.2.2 ≤ H p x ∧ I.cost ≤ H p x) :
    setE1 (piece Q L p x w ρ s η) =
      MvPolynomial.monomial (retExp (D8.uGrade s) (D8.zGrade s) 0)
        (unhitValue Q L p x w ρ s η) := by
  induction s with
  | nil => simp [D8.uGrade,D8.zGrade,piece,unhitValue,retExp,MvPolynomial.monomial_zero']
  | cons I s ih =>
    obtain ⟨hi,ha,hk⟩ := h I List.mem_cons_self
    specialize ih (fun J hj => h J (List.mem_cons_of_mem _ hj))
    change setE1 (jet Q L p x w ρ η I * piece Q L p x w ρ s η) =
      MvPolynomial.monomial (retExp (I.intrinsic + D8.uGrade s) (I.cost + D8.zGrade s) 0)
        (D8.scalar L p x w η Q ρ I 0 * unhitValue Q L p x w ρ s η)
    rw [map_mul,static_jet Q L p x w ρ hi ha hk,ih,MvPolynomial.monomial_mul,ret_add]

def localValue (n : Name L p x) (I : Part d x.t) (η : Ω L p x) : ℂ :=
  forecast L p x w n η * ((D9.priorityFactor Q I.hist.src w ρ : ℂ) *
    D9.multiplier L p x (D9.slots (iv L p x n) w) η (iv L p x n).cls I)

private lemma local_prod {F : Finset (Name L p x)} (j : Choices L p x F)
    (η : Ω L p x) (s : Finset ↥F) :
    setE1 (∏ i ∈ s, entry Q L p x w ρ i.val (chosen L p x j i) η) =
      MvPolynomial.monomial (retExp (∑ i ∈ s, (chosen L p x j i).intrinsic)
        (∑ i ∈ s, (chosen L p x j i).cost) 0)
          (∏ i ∈ s, localValue Q L p x w ρ i.val (chosen L p x j i) η) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [retExp,MvPolynomial.monomial_zero']
  | insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,sum_insert hi,sum_insert hi,map_mul,ih,ret_add,
      ← MvPolynomial.monomial_mul]
    exact congrArg (· * _) (mono_static _ _ 0 _)

def response (b : ℕ) (c : List (Part d x.t)) (η : Ω L p x) : ℂ :=
  coefRet (D8.uGrade c) (D8.zGrade c) b (piece Q L p x w ρ c η)

private lemma intrinsic_le {c : List (Part d x.t)} {I : Part d x.t} (hi : I ∈ c) :
    I.intrinsic ≤ D8.uGrade c := by
  induction c with
  | nil => contradiction
  | cons J c ih =>
    change _ ≤ J.intrinsic + D8.uGrade c
    rcases List.mem_cons.mp hi with rfl | h
    · exact ⟨Nat.le_add_right _ _,Nat.le_add_right _ _,Nat.le_add_right _ _⟩
    exact (ih h).trans ⟨Nat.le_add_left _ _,Nat.le_add_left _ _,Nat.le_add_left _ _⟩

lemma coef_unhit (c : List (Part d x.t)) (b : ℕ) (η : Ω L p x)
    (hk : keep (H p x) (D8.uGrade c) (D8.zGrade c) b) :
    coefRet (D8.uGrade c) (D8.zGrade c) b (piece Q L p x w ρ c η) =
      response Q L p x w ρ b (retained c) η * unhitValue Q L p x w ρ (removed c) η := by
  have h (I : Part d x.t) (hi : I ∈ removed c) :
      I.recd.base.implicitShape = true ∧
      I.intrinsic.1 + I.intrinsic.2.1 + I.intrinsic.2.2 ≤ H p x ∧ I.cost ≤ H p x := by
    obtain ⟨hi,hI⟩ := in_removed.mp hi
    have hu : I.intrinsic ≤ D8.uGrade c := intrinsic_le x hi
    exact ⟨hI.1,(Nat.add_le_add (Nat.add_le_add hu.1 hu.2.1) hu.2.2).trans hk.1,
      (show I.cost ≤ D8.zGrade c from List.le_sum_of_mem (List.mem_map_of_mem hi)).trans hk.2.1⟩
  rw [coefRet,restrict_piece,map_mul,static_list Q L p x w ρ _ _ h,
    (restrict_grades c).1,(restrict_grades c).2,ret_add,MvPolynomial.coeff_mul_monomial]
  rfl

lemma coef_extension (c : List (Part d x.t)) (F : Finset (Name L p x)) {a : A3} {k : ℕ}
    {j : Choices L p x F} (hj : j ∈ surviving L p x c F a k) (b : ℕ) (η : Ω L p x) :
    coefRet a k b (occurrence Q L p x w ρ c F j η) = response Q L p x w ρ b c η *
      ∏ i : ↥F, localValue Q L p x w ρ i.val (chosen L p x j i) η := by
  obtain ⟨_,rfl,rfl⟩ := mem_filter.mp hj
  rw [coefRet,occurrence,map_mul,local_prod,originalGrade,costGrade,ret_add,
    MvPolynomial.coeff_mul_monomial]
  rfl

end Static


/-- Multiplicities are positions, even for otherwise identical sources. -/
def fullLists (a : A3) (k : ℕ) :=
  (missingLists L p x w).filter fun c => decide (D8.uGrade c = a ∧ D8.zGrade c = k)

abbrev FullIndex (a : A3) (k : ℕ) := Fin (fullLists L p x w a k).length
abbrev RecIndex := Fin (recorded L p x w).length
abbrev ExtensionIndex := Σ _ : RecIndex L p x w, Σ F : Finset (Name L p x), Choices L p x F

def selected (a : A3) (k : ℕ) : Finset (ExtensionIndex L p x w) :=
  univ.sigma fun i : RecIndex L p x w =>
    let c := (recorded L p x w).get i
    ((allowed Q L p x w c).erase ∅).sigma fun F => surviving L p x c F a k

def rawWeight (b : ℕ) (c : List (Part d x.t)) : ℂ :=
  ∫ η, response Q L p x w ρ b (retained c) η *
    unhitValue Q L p x w ρ (removed c) η ∂μ L p x

def fullWeight (a : A3) (k b : ℕ) (i : FullIndex L p x w a k) : ℂ :=
  rawWeight Q L p x w ρ b ((fullLists L p x w a k).get i)

def extensionWeight (b : ℕ) (z : ExtensionIndex L p x w) : ℂ :=
  let c := (recorded L p x w).get z.1
  ∫ η, response Q L p x w ρ b c η *
    ∏ i : ↥z.2.1, localValue Q L p x w ρ i.val (chosen L p x z.2.2 i) η ∂μ L p x

private lemma sum_indices {α β : Type} [AddCommMonoid β] (s : List α) (f : α → β) :
    (s.map f).sum = ∑ i : Fin s.length, f (s.get i) := by
  induction s with
  | nil => simp
  | cons y s ih =>
    rw [List.map_cons,List.sum_cons,ih]
    exact (Fin.sum_univ_succ (fun i : Fin (s.length + 1) => f ((y::s).get i))).symm

lemma remaining_sum {a : A3} {k b : ℕ} (hk : keep (H p x) a k b) :
    remaining Q L p x w ρ a k b = ∑ i, fullWeight Q L p x w ρ a k b i := by
  unfold remaining
  rw [sum_indices]
  apply sum_congr rfl
  intro i _
  let c := (fullLists L p x w a k).get i
  have he : D8.uGrade c = a ∧ D8.zGrade c = k := of_decide_eq_true
    (List.mem_filter.mp (show c ∈ fullLists L p x w a k from List.get_mem _ _)).2
  change amount L p x a k b (piece Q L p x w ρ c) =
    ∫ η, response Q L p x w ρ b (retained c) η *
      unhitValue Q L p x w ρ (removed c) η ∂μ L p x
  rw [← he.1,← he.2] at hk ⊢
  exact integral_congr_ae (Filter.Eventually.of_forall fun η => coef_unhit Q L p x w ρ c b η hk)

lemma extensions_sum (a : A3) (k b : ℕ) :
    extensions Q L p x w ρ a k b =
      ∑ z ∈ selected Q L p x w a k, extensionWeight Q L p x w ρ b z := by
  classical
  unfold extensions selected
  rw [sum_indices,sum_sigma]
  apply sum_congr rfl
  intro i _
  dsimp only
  rw [sum_sigma]
  refine sum_congr rfl fun F _ => sum_congr rfl fun j hj => ?_
  exact integral_congr_ae (Filter.Eventually.of_forall fun η =>
    coef_extension Q L p x w ρ _ _ hj b η)


/-! ### Comparing positions in the two enumerations

The internal frontier recorded by D3.Move.record may change after
restriction. The free and frozen table values read by D8 suffice on
the retained side. There is no equality test on the internal tapes.
-/

section Comparison

def tableValue (I : Part d x.t) : Option (D3.Spins d → ℝ) :=
  (D4.localLayer Q L.block.g p.R (D3.draw w ρ) I.hist).map (D9.evaluate I.hist)

structure SameRecord (I J : Part d x.t) : Prop where
  rows : I.recd = J.recd
  source : I.hist.src = J.hist.src
  terminal : D4.terminal I.hist = D4.terminal J.hist
  fixed : I.hist.fixed = J.hist.fixed
  degree : I.intrinsic = J.intrinsic
  cost : I.cost = J.cost
  aux : I.aux = J.aux
  tables : tableValue Q L p x w ρ I = tableValue Q L p x w ρ J

variable {Q L p x w ρ}

private def fromTable (s : Source d x.t) (I : IRec2 d) (xs : List (Side d))
    (v : Option (D3.Spins d → ℝ)) (η : Ω L p x) : ℂ :=
  match v with
  | none => 0
  | some f => PhiIn.sgnC I.base.sgn *
      (((∑ β : D3.Beta d x.t,
        if xs.map (D8.imageSlot x w s β) =
            ((D4.rows I).filterMap fun q => if q.2.nm.isSome then q.1.slot else none).map some
        then f (D3.physical x w s β η.1.1) else 0) /
          Fintype.card (D3.Beta d x.t) : ℝ) : ℂ)

private lemma replay_table (I : Part d x.t) (η : Ω L p x) :
    D8.replayFactor L p x w η Q ρ I =
      fromTable (w := w) I.hist.src I.recd (D8.sides I.hist) (tableValue Q L p x w ρ I) η := by
  unfold D8.replayFactor tableValue
  cases D4.localLayer Q L.block.g p.R (D3.draw w ρ) I.hist <;> rfl

lemma SameRecord.replay {I J : Part d x.t} (h : SameRecord Q L p x w ρ I J)
    (η : Ω L p x) :
    D8.replayFactor L p x w η Q ρ I = D8.replayFactor L p x w η Q ρ J := by
  have hs : D8.sides I.hist = D8.sides J.hist := by rw [D8.sides,D8.sides,h.terminal]
  rw [replay_table,replay_table,h.tables,hs,h.source,h.rows]

lemma SameRecord.jet_eq {I J : Part d x.t} (h : SameRecord Q L p x w ρ I J)
    (η : Ω L p x) : jet Q L p x w ρ η I = jet Q L p x w ρ η J := by
  have he : D8.scalar L p x w η Q ρ I = D8.scalar L p x w η Q ρ J := by
    have ht : tags L x w I = tags L x w J := by
      simp only [tags,D4.tagSets,D4.declarations,h.rows,h.fixed,h.terminal]
    funext v
    simp only [D8.scalar,D8.coverFactor,D8.emit,emissions,h.replay η,ht,h.rows]
  simp only [jet,he,h.degree,h.cost,h.aux]

lemma recorded_eq {r s : List (Part d x.t)}
    (h : List.Forall₂ (SameRecord Q L p x w ρ) r s) :
    D8.uGrade r = D8.uGrade s ∧ D8.zGrade r = D8.zGrade s ∧
    (∀ n, ban L p x w r n ↔ ban L p x w s n) ∧
    ∀ η, piece Q L p x w ρ r η = piece Q L p x w ρ s η := by
  induction h with
  | nil => exact ⟨rfl,rfl,fun _ => Iff.rfl,fun _ => rfl⟩
  | @cons I J r s h hs ih =>
    obtain ⟨hu,hz,hb,hp⟩ := ih
    refine ⟨congrArg₂ (· + ·) h.degree hu,congrArg₂ (· + ·) h.cost hz,?_,
      fun η => congrArg₂ (· * ·) (h.jet_eq η) (hp η)⟩
    intro n
    specialize hb n
    simp only [ban,D9.forbidden,List.mem_cons,or_and_right,exists_or,exists_eq_left,h.rows] at hb ⊢
    rw [or_left_comm, hb, or_left_comm]

/-- The indexed isolated history need only agree on its incidence
data, exact grades, and scalar after pulling out the forecast. -/
structure SameInterval (Q : Quadrature d m) (L : Plan d) (p : Par) (x : Instc d)
    (w : Word d x.t) (ρ : Fin x.t → Fin m) (n : Name L p x) (I J : Part d x.t) : Prop where
  rows : I.recd = J.recd
  degree : I.intrinsic = J.intrinsic
  cost : I.cost = J.cost
  scalar : ∀ η, D8.scalar L p x w η Q ρ I 0 = localValue Q L p x w ρ n J η

structure Matches (Q : Quadrature d m) (L : Plan d) (p : Par) (x : Instc d)
    (w : Word d x.t) (ρ : Fin x.t → Fin m) (c : List (Part d x.t))
    (z : ExtensionIndex L p x w) where
  kept : List.Forall₂ (SameRecord Q L p x w ρ) (retained c) ((recorded L p x w).get z.1)
  pos : Fin (removed c).length ≃ ↥z.2.1
  interval : ∀ i, SameInterval Q L p x w ρ (pos i).val ((removed c).get i)
    (chosen L p x z.2.2 (pos i))

variable {c : List (Part d x.t)} {z : ExtensionIndex L p x w}

private lemma same_project {I J : Part d x.t} (hr : I.recd = J.recd) :
    D7.project (D6.Grid L p x) I = D7.project (D6.Grid L p x) J := by
  simp only [D7.project,hr]

/-- The name subset of a matching extension is forced. In particular
no extra D7 name can be inserted without an actual removed position. -/
lemma Matches.names (h : Matches Q L p x w ρ c z) : z.2.1 = projected L p x c := by
  have he (i : Fin (removed c).length) :
      D7.project (D6.Grid L p x) ((removed c).get i) = (h.pos i).val.val := by
    have hj := ((D9.mem_fiber L p x (h.pos i).val _).mp (List.get_mem _ (z.2.2 (h.pos i)))).2
    have hr := (h.interval i).rows
    exact (same_project (L := L) (p := p) hr).trans hj.2.2.1
  ext n
  rw [mem_projected]
  constructor
  · intro hn
    obtain ⟨i,hi⟩ := h.pos.surjective ⟨n,hn⟩
    exact ⟨_,List.get_mem _ i,(he i).trans (congrArg (fun j : ↥z.2.1 => j.val.val) hi)⟩
  · rintro ⟨I,hi,hn⟩
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hi
    have he' : (h.pos i).val = n := Subtype.ext ((he i).symm.trans hn)
    exact he' ▸ (h.pos i).property

lemma Matches.grades (h : Matches Q L p x w ρ c z) :
    originalGrade L p x ((recorded L p x w).get z.1) z.2.2 = D8.uGrade c ∧
    costGrade L p x ((recorded L p x w).get z.1) z.2.2 = D8.zGrade c := by
  obtain ⟨hu,hk,_,_⟩ := recorded_eq h.kept
  rw [originalGrade,costGrade,(restrict_grades c).1,(restrict_grades c).2,hu,hk]
  constructor
  · congr 1
    symm
    unfold D8.uGrade
    rw [sum_indices]
    exact Fintype.sum_equiv h.pos _ _ fun i => (h.interval i).degree
  · congr 1
    symm
    unfold D8.zGrade
    rw [sum_indices]
    exact Fintype.sum_equiv h.pos _ _ fun i => (h.interval i).cost


lemma Matches.value (h : Matches Q L p x w ρ c z) (b : ℕ) :
    rawWeight Q L p x w ρ b c = extensionWeight Q L p x w ρ b z := by
  unfold rawWeight
  obtain ⟨hu,hk,_,hp⟩ := recorded_eq h.kept
  unfold extensionWeight
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro η
  dsimp only [response]
  rw [hu,hk,hp]
  apply congrArg (_ * ·)
  unfold unhitValue
  have hi := Fintype.prod_equiv h.pos
    (fun i => D8.scalar L p x w η Q ρ ((removed c).get i) 0)
    (fun j => localValue Q L p x w ρ j.val (chosen L p x z.2.2 j) η)
    (fun i => (h.interval i).scalar η)
  rw [← hi,← List.prod_ofFn]
  exact congrArg List.prod (List.ofFn_getElem_eq_map (removed c)
    (fun I => D8.scalar L p x w η Q ρ I 0)).symm

private lemma full_mem {a : A3} {k : ℕ} (hc : c ∈ fullLists L p x w a k) :
    c ∈ D8.placements L p x w ∧ ¬ D9.allRecorded c ∧ D8.uGrade c = a ∧ D8.zGrade c = k := by
  classical
  simp only [fullLists,missingLists,List.mem_filter,decide_eq_true_eq] at hc
  exact ⟨hc.1.1,hc.1.2,hc.2⟩

lemma Matches.admissible {a : A3} {k : ℕ} (h : Matches Q L p x w ρ c z)
    (hc : c ∈ D8.placements L p x w) (hn : ¬ D9.allRecorded c)
    (ha : D8.uGrade c = a) (hz : D8.zGrade c = k) (b : ℕ) :
    z ∈ selected Q L p x w a k ∧
    rawWeight Q L p x w ρ b c = extensionWeight Q L p x w ρ b z := by
  refine ⟨?_, h.value b⟩
  classical
  unfold selected
  rw [mem_sigma,mem_sigma,mem_erase]
  refine ⟨mem_univ _,⟨?_,?_⟩,mem_filter.mpr ⟨mem_univ _,h.grades.1.trans ha,h.grades.2.trans hz⟩⟩
  · have hl := List.length_pos_iff.mpr (removed_nonempty c |>.mpr hn)
    exact (show z.2.1.Nonempty from
      ⟨(h.pos ⟨0,hl⟩).val, (h.pos ⟨0,hl⟩).property⟩).ne_empty
  · have hp := projected_allowed Q L p x w hc
    rw [← h.names] at hp
    obtain ⟨_,hs,ha⟩ := mem_filter.mp hp
    have hb := (recorded_eq h.kept).2.2.1
    exact mem_filter.mpr ⟨mem_univ _,hs,fun n he hn => ha n he ((hb n).mpr hn)⟩

lemma Matches.indexed {a : A3} {k : ℕ} {i : FullIndex L p x w a k}
    (h : Matches Q L p x w ρ ((fullLists L p x w a k).get i) z) (b : ℕ) :
    z ∈ selected Q L p x w a k ∧
    fullWeight Q L p x w ρ a k b i = extensionWeight Q L p x w ρ b z := by
  have he := full_mem (L := L) (p := p) (x := x) (w := w) (a := a) (k := k)
    (List.get_mem (fullLists L p x w a k) i)
  exact h.admissible he.1 he.2.1 he.2.2.1 he.2.2.2 b

end Comparison

/-- Position-level gluing is needed only for nonzero contributions.
Distinct occurrences of the same projected term are still indexed. -/
structure PairingOn {ι κ : Type} (f : ι → ℂ) (g : κ → ℂ) (s : Finset κ)
    (R : ι → κ → Type) where
  assign : ∀ i : ι, f i ≠ 0 → κ
  compare : ∀ i hi, R i (assign i hi)
  inject : ∀ i hi j hj, assign i hi = assign j hj → i = j
  cover : ∀ z ∈ s, g z ≠ 0 → ∃ i hi, assign i hi = z

private lemma PairingOn.total {ι κ : Type} [Fintype ι] {f : ι → ℂ} {g : κ → ℂ}
    {s : Finset κ} {R : ι → κ → Type} (e : PairingOn f g s R)
    (he : ∀ i z, R i z → z ∈ s ∧ f i = g z) : ∑ i, f i = ∑ z ∈ s, g z := by
  classical
  rw [← sum_filter_ne_zero (f := f) univ, ← sum_filter_ne_zero (f := g) s]
  refine sum_bij (fun i hi => e.assign i (mem_filter.mp hi).2) ?_ ?_ ?_ ?_
  · intro i hi
    have hne := (mem_filter.mp hi).2
    obtain ⟨hs,hw⟩ := he _ _ (e.compare i hne)
    exact mem_filter.mpr ⟨hs,fun hz => hne (hw.trans hz)⟩
  · exact fun i hi j hj => e.inject i (mem_filter.mp hi).2 j (mem_filter.mp hj).2
  · intro z hz
    obtain ⟨hs,hw⟩ := mem_filter.mp hz
    obtain ⟨i,hi,he⟩ := e.cover z hs hw
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,he⟩
  · exact fun i hi => (he _ _ (e.compare i (mem_filter.mp hi).2)).2

abbrev Pairing (a : A3) (k b : ℕ) :=
  PairingOn (fullWeight Q L p x w ρ a k b) (extensionWeight Q L p x w ρ b)
    (selected Q L p x w a k) fun i z => Matches Q L p x w ρ ((fullLists L p x w a k).get i) z

lemma pairing_sum {a : A3} {k b : ℕ} (hk : keep (H p x) a k b)
    (e : Pairing Q L p x w ρ a k b) :
    remaining Q L p x w ρ a k b = extensions Q L p x w ρ a k b := by
  rw [remaining_sum Q L p x w ρ hk,extensions_sum]
  exact e.total fun i z h => Matches.indexed (i := i) h b

section Plan
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "D₀" => (make hd Q ε h p x)
local notation "A₀" => (aux hd Q ε h p x)

/-- The actual grade cutoff guarantees legal numerical names for all
deleted occurrences. The validity test here uses the original path. -/
theorem removed_legal (hx : OK (L₀).K ε p x) {w : Word d x.t} (hw : x.P.live w)
    {c : List (Part d x.t)} (hc : c ∈ D8.placements L₀ p x w) (hz : D8.zGrade c ≤ H p x)
    (I : Part d x.t) (hi : I ∈ removed c) :
    D7.legal x.t (H p x) (L₀).K.Clen (I.recd.key (D6.Grid L₀ p x)) := by
  obtain ⟨hi,hk,_⟩ := in_removed.mp hi
  obtain ⟨hp,hv⟩ := placement_part L₀ p x w hc hi
  have hg : 2 ≤ (L₀).block.g := (show 2 ≤ 6 by decide).trans (le_max_left _ _)
  refine placement_legal hd Q ε h p x hx hw hc hi (hv.1 I hi).1
    (ne_wall_of_implicitShape hk) ?_
  rw [← (implicit_span L₀ p x hx.1 hg hp hk).2]
  exact le_trans (List.le_sum_of_mem (List.mem_map_of_mem hi)) hz

theorem removed_names (hx : OK (L₀).K ε p x) {w : Word d x.t} (hw : x.P.live w)
    {c : List (Part d x.t)} (hc : c ∈ D8.placements L₀ p x w) (hz : D8.zGrade c ≤ H p x) :
    (projected L₀ p x c).card = (removed c).length ∧
    projected L₀ p x c ∈ allowed Q L₀ p x w (retained c) :=
  ⟨projected_card L₀ p x w hc hz (removed_legal hd Q ε h p x hx hw hc hz),
    projected_allowed Q L₀ p x w hc⟩

/-- The index of an interval inside its permitted subset is determined
by its position in the deletion list, before any fibre is evaluated. -/
theorem removed_equiv (hx : OK (L₀).K ε p x) {w : Word d x.t} (hw : x.P.live w)
    {c : List (Part d x.t)} (hc : c ∈ D8.placements L₀ p x w) (hz : D8.zGrade c ≤ H p x) :
    ∃ e : Fin (removed c).length ≃ ↥(projected L₀ p x c),
      ∀ i, D7.project (D6.Grid L₀ p x) ((removed c).get i) = (e i).val.val := by
  classical
  let g : Part d x.t → D7.Numerical d := D7.project (D6.Grid L₀ p x)
  have hm (I) (hi : I ∈ removed c) : g I ∈ D7.names L₀ p x := by
    obtain ⟨hi',hk,_⟩ := in_removed.mp hi
    have he : I.cost ≤ D8.zGrade c := List.le_sum_of_mem (List.mem_map_of_mem hi')
    exact (D7.mem_names L₀ p x _).mpr ⟨⟨I,mem_filter.mpr
      ⟨(placement_part L₀ p x w hc hi').1,hk,he.trans hz⟩,rfl⟩,
      removed_legal hd Q ε h p x hx hw hc hz I hi⟩
  let f : Fin (removed c).length → ↥(projected L₀ p x c) := fun i =>
    ⟨⟨g ((removed c).get i),hm _ (List.get_mem _ _)⟩,
      (mem_projected L₀ p x).mpr ⟨_,List.get_mem _ i,rfl⟩⟩
  have hb : Function.Bijective f := by
    constructor
    · intro i j he
      have hv := (placement_part L₀ p x w hc (in_removed.mp (List.get_mem (removed c) i)).1).2
      exact removed_inj L₀ p x w hv (congrArg (fun n => n.val.val) he)
    · rintro ⟨n,hn⟩
      obtain ⟨I,hi,he⟩ := (mem_projected L₀ p x).mp hn
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hi
      exact ⟨i,Subtype.ext (Subtype.ext he)⟩
  exact ⟨Equiv.ofBijective f hb,fun _ => rfl⟩

theorem regroup_indexed_iff (hx : OK (L₀).K ε p x) :
    Exchange D₀ (jetSum D₀) (middle D₀ A₀) ↔
    ∀ w : Word d x.t, x.P.live w →
      ¬ P3.Dense (L₀).block.g x.t (permanents x.P w) →
      ∀ ρ a k b, keep (H p x) a k b → (L₀).block.g < k →
        ∑ i, fullWeight Q L₀ p x w ρ a k b i =
          ∑ z ∈ selected Q L₀ p x w a k, extensionWeight Q L₀ p x w ρ b z := by
  rw [regroup_sparse_iff hd Q ε h p x hx]
  refine forall_congr' fun w => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun ρ => forall_congr' fun a => forall_congr' fun k =>
    forall_congr' fun b => forall_congr' fun hk => forall_congr' fun _ => ?_
  rw [remaining_sum Q L₀ p x w ρ hk,extensions_sum]

theorem regroup_of_pairings (hx : OK (L₀).K ε p x)
    (hp : ∀ w : Word d x.t, x.P.live w →
      ¬ P3.Dense (L₀).block.g x.t (permanents x.P w) →
      ∀ ρ a k b, keep (H p x) a k b → (L₀).block.g < k →
        Nonempty (Pairing Q L₀ p x w ρ a k b)) :
    Exchange D₀ (jetSum D₀) (middle D₀ A₀) := by
  apply (regroup_sparse_iff hd Q ε h p x hx).mpr
  intro w hw hs ρ a k b hk hg
  obtain ⟨e⟩ := hp w hw hs ρ a k b hk hg
  exact pairing_sum Q L₀ p x w ρ hk e

end Plan


section Cutting
open Transport Transport.Triple
variable {L p x w} {U V : List (D4.Block d)} {B : D4.Block d}

theorem separate_placed (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (u : Separate L p x w U B V) :
    (u.1.1.val,u.2.val.rest) ∈ Occurrence.placed L p x w := by
  have h := u.2.property
  have hc : compatible L p x w u.2.val.rest :=
    Or.inr ⟨h.2.2.1,rest_valid L x w h.2.1⟩
  exact (Occurrence.placed_mem L p x w).mpr ⟨⟨u.1.1.property.1,
    Occurrence.split_of_compatible hd hr hg u.1.1 (Extraction.layout_rest h.1) hc⟩,hc⟩

/-- The image contains the actual two D3 path positions. The stripped
list can still have other unhit intervals. -/
def cutImage (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
    (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (u : Separate L p x w U B V) :
    {z // z ∈ Occurrence.placed L p x w} × {z // z ∈ Occurrence.isolated L p x} :=
  (⟨_,separate_placed hd hr hg u⟩,⟨_,Extraction.local_single u⟩)

theorem image_injective (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) :
    Function.Injective (cutImage (U := U) (B := B) (V := V) L p x w hd hr hg) := by
  rintro ⟨⟨i,j⟩,⟨⟨l,I,r⟩,h⟩⟩ ⟨⟨i',j'⟩,⟨⟨l',I',r'⟩,h'⟩⟩ he
  obtain ⟨hi,hlr⟩ := Prod.mk.inj (congrArg Subtype.val (congrArg Prod.fst he))
  obtain ⟨hj,hI⟩ := Prod.mk.inj (congrArg Subtype.val (congrArg Prod.snd he))
  have hi' : i = i' := Subtype.ext hi
  have hj' : j = j' := Subtype.ext hj
  have hl : l.length = U.length := by simpa using congrArg List.length h.1.1
  have hl' : l'.length = U.length := by simpa using congrArg List.length h'.1.1
  change l ++ r = l' ++ r' at hlr
  change I = I' at hI
  obtain ⟨e₁,e₂⟩ := List.append_inj hlr (hl.trans hl'.symm)
  subst i' j' l' I' r'
  rfl

theorem cut (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (j : Joint L p x w U B V) :
    let P := permanents x.P w
    ∃ e : Joint L p x w U B V ≃ Separate L p x w U B V,
      Function.Injective (cutImage L p x w hd hr hg ∘ e) ∧
      ∀ i, Slice.Cut L p x P B i.1.val (e i).1.1.val (e i).1.2.val ∧
        (e i).2.val = i.2.val.move (Path.replayAt L p x P (e i).1.1.val)
          (Path.replayAt L p x ∅ (e i).1.2.val) := by
  obtain ⟨hk,hf⟩ := Extraction.fits hd hr hg j
  obtain ⟨e,he⟩ := Triple.factor hd hr hg hk hf
  exact ⟨e,(image_injective hd hr hg).comp e.injective,he⟩

end Cutting


namespace Extraction
open Transport Transport.Triple

/-- A D8 position below the cost cap containing the specified unhit name. -/
abbrev Present (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t) (n : Name L p x) :=
  {z : Occurrence.Tag d x.t // z ∈ Occurrence.placed L p x w ∧
    D8.zGrade z.2 ≤ H p x ∧ n ∈ projected L p x z.2}

theorem present_equiv (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (n : Name L p x) :
    ∃ e : Marked L p x w n ≃ Present L p x w n, ∀ i, (e i).val = original i.val := by
  have h (i : Marked L p x w n) : original i.val ∈ Occurrence.placed L p x w ∧
      D8.zGrade (original i.val).2 ≤ H p x ∧ n ∈ projected L p x (original i.val).2 := by
    refine ⟨joint_placed hd hr hg i.val.2,i.property.1,(mem_projected L p x).mpr
      ⟨i.val.2.2.val.mid,in_removed.mpr ⟨?_,i.val.2.2.property.2.1.2⟩,i.property.2⟩⟩
    simp [original,Triple.all]
  let f : Marked L p x w n → Present L p x w n := fun i => ⟨_,h i⟩
  have hf : Function.Bijective f := by
    constructor
    · exact fun i j he => Subtype.ext (original_inj (congrArg Subtype.val he)
        (i.property.2.trans j.property.2.symm))
    · rintro ⟨⟨j,c⟩,hc,hz,hn⟩
      obtain ⟨I,hi,he⟩ := (mem_projected L p x).mp hn
      obtain ⟨hi,hu⟩ := in_removed.mp hi
      change I ∈ c at hi
      obtain ⟨l,r,rfl⟩ := List.append_of_mem hi
      obtain ⟨U,B,V,i,hj,hs⟩ := locate (s := ⟨l,I,r⟩) hc hu.1 hu.2
      obtain ⟨hk,hg⟩ := fits hd hr hg i
      let z : Input L p x w := ⟨⟨U,B,V,hk,hg⟩,i⟩
      have hz' : D8.zGrade i.2.val.all ≤ H p x := by rw [hs]; exact hz
      have hn' : D7.project (D6.Grid L p x) i.2.val.mid = n.val := by rw [hs]; exact he
      refine ⟨⟨z,hz',hn'⟩,Subtype.ext ?_⟩
      change (i.1.val,i.2.val.all) = (j,l ++ I :: r)
      exact Prod.ext hj (congrArg Triple.all hs)
  exact ⟨Equiv.ofBijective f hf,fun _ => rfl⟩

/-- All branch positions and the two tapes retained by a numerical deletion. -/
def Related {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t} {n : Name L p x}
    (z : Present L p x w n) (u : Admissible L p x w n) : Prop :=
  ∃ i : Marked L p x w n, ∃ o : Output L p x w, original i.val = z.val ∧ erase o = u.val ∧
    o.1 = i.val.1 ∧ Slice.Cut L p x (permanents x.P w) i.val.1.mid i.val.2.1.val
      o.2.1.1.val o.2.1.2.val ∧
    o.2.2.val = i.val.2.2.val.move (Path.replayAt L p x (permanents x.P w) o.2.1.1.val)
      (Path.replayAt L p x ∅ o.2.1.2.val)

section
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)

/-- The image of the single-name map consists exactly of the admissible
pairs whose isolated frame is available on the actual word. -/
theorem forward (hx : OK (L₀).K ε p x) {w : Word d x.t} (hw : x.P.live w)
    (n : Name L₀ p x) :
    ∃ f : Present L₀ p x w n → Admissible L₀ p x w n, Function.Injective f ∧
      (∀ i, Related i (f i)) ∧
      ∀ u, (∃ z, f z = u) ↔ [u.val.2.2] ∈ D4.decorate L₀ p x w [u.val.2.2.hist] := by
  have hg : 2 ≤ (L₀).block.g := (show 2 ≤ 6 by decide).trans (le_max_left _ _)
  obtain ⟨e,he⟩ := present_equiv L₀ p x w hd hx.1 hg n
  obtain ⟨g,hg'⟩ := factor_all (L := L₀) (x := x) (p := p) hd hx.1 hg w
  have ad (i : Marked L₀ p x w n) := eligible hd Q ε h p x hx hw i (g i.val)
    (hg' i.val).1 (hg' i.val).2.2
  let f : Present L₀ p x w n → Admissible L₀ p x w n := fun z =>
    ⟨erase (g (e.symm z).val),separate_placed hd hx.1 hg (g (e.symm z).val).2,ad _⟩
  refine ⟨f,?_,?_,?_⟩
  · intro i j h
    exact e.symm.injective (Subtype.ext (g.injective (erase_inj (congrArg Subtype.val h))))
  · intro z
    exact ⟨e.symm z,g (e.symm z).val,by rw [← he,e.apply_symm_apply],rfl,hg' _⟩
  · intro u
    constructor
    · rintro ⟨z,rfl⟩
      exact (g (e.symm z).val).2.2.property.2.2.2
    · intro hu
      obtain ⟨o,ho⟩ := insert_of_decorate hd hx.1 hg u hu
      obtain ⟨i,rfl⟩ := g.surjective o
      have hm := (hg' i).2.2
      have hf := u.property.2.1
      have hz := u.property.2.2.2
      rw [← ho] at hf hz
      have hn := ((Occurrence.local_mem L₀ p x n).mp hf).2.2.2.1
      change D7.project _ (g i).2.2.val.mid = _ at hn
      rw [hm] at hn
      let j : Marked L₀ p x w n := ⟨i,(grades hm).2.le.trans hz,hn⟩
      refine ⟨e j,Subtype.ext ?_⟩
      change erase (g (e.symm (e j)).val) = _
      rw [e.symm_apply_apply]
      exact ho

end
end Extraction

end CritFPTAS.CA1V2J.P21
