import CritFPTAS.CA1V2_P16_alt_agy_OptShort
import CritFPTAS.CA1V2_P16_alt_agy_OptShortGeom
import CritFPTAS.CA1V2_P16_alt_agy_OptVar

/-!
# CA-1 v2, P16 (`altAgy`). Bucket 4a-Static Structure, Cover/Cost Bounds, and `shLoopVec` Slice Domination (`OptShortSum`)

Establishes the complete structural and fixed-`(j, k, l, G, h_alt)` slice domination for Bucket
4a-static (`singleShortStaticComps` = `singleShortNoneComps ∪ singleShortAltComps`):

1. **Partition & arm bridge**:
   - `singleShortStaticComps`, `singleShortNoneComps`, `singleShortAltComps`, `singleShortErrComps`
     and exact partitions `singleShort_partition_static_err`, `singleShortStatic_partition_none_alt`.
   - `arms_false_mem_SCLevels_arms`: every `path ∈ D4.arms x w j s false` lies in
     `SCLevels.arms x.P.GS (SCB25.bareVtx x.P w) j (path.length - 1)` with `2 ≤ path.length ≤ |V|`.
2. **Exact structure, fixed-`(idx, tslot, mainLeg, alt)` uniqueness, cover volume, cost & footprint**:
   - `singleShortStatic_part_structure` & `singleShortStatic_unique_of_idx_slot_path_alt`.
   - `singleShortStatic_cover_norm`: `‖D8.coverFactor‖ ≤ a20C ε0 * exp ((small / 2) * (pad.card + r + 2))`.
   - `singleShortStatic_cost_le` & `singleShortStatic_footprint_card_le`.
3. **Multiplier-stripped weight `rawExactNoMulShort` & unified `shLoopVec` slice domination**:
   - `rawExact_eq_slotMul_mul_noMulShort`: exact `SCB25.slotMul` factorization for Bucket 4a-static.
   - `δOpt := D0.small`, `optDegBase4a`, `shLoopVec`, `shLoopVec_sq_sum_le`.
   - `singleShortStatic_slice_sum_le`: bounds ANY finite set of `FreeIso` Bucket 4a-static pairs
     at fixed `(j, k, l, G, h_alt)` by `C_4a_slice * (ρu * optDegBase4a)^k * optLRate^l * optGRate^G *
     exp (-(cAlt/2) * h_alt) * shLoopVec j` (and `0` for `k < 2`).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.altAgy

open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words D4 P21 P12 P12.altCodex P16
open AH.N.RD8S (slotL)
open ConcreteC (vEnc vDec)
open CritFPTAS.CA1V2J.P16.altAgy.W2
open CritFPTAS.CA1V2J.P16.altAgyR2

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

/-! ## 1. Bucket 4a-static partition, arm bridge, structure, and uniqueness -/

section SingleShortStaticStructure
variable {d m : ℕ}

/-- A row allowed in Bucket 4a-static: un-named, either `.stop .static` (un-alternated) or
`.phys .static` (with any `alt`). -/
def isShortStaticRow (q : D4.Inc d) : Prop :=
  q.2.nm = none ∧
    ((q.1.ch = .stop ∧ q.1.term = .static ∧ q.1.alt = none) ∨
      (q.1.ch = .phys ∧ q.1.term = .static))

/-- A Bucket 4a-static optional part: optional (`isOptPart`), all rows `isShortStaticRow`, and
carrying a `.phys` row. -/
def isShortStaticPart (L : Plan d) (p : Par) (x : Instc d) (I : Part d x.t) : Prop :=
  isOptPart L p x I ∧
    (∀ q ∈ D4.rows I.recd, isShortStaticRow q) ∧
    (∃ q ∈ D4.rows I.recd, q.1.ch = .phys)

/-- Un-alternated (`alt = none`) Bucket 4a-static optional part. -/
def isShortStaticNonePart (L : Plan d) (p : Par) (x : Instc d) (I : Part d x.t) : Prop :=
  isShortStaticPart L p x I ∧ ∀ q ∈ D4.rows I.recd, q.1.alt = none

/-- Alternated (`alt.isSome`) Bucket 4a-static optional part. -/
def isShortStaticAltPart (L : Plan d) (p : Par) (x : Instc d) (I : Part d x.t) : Prop :=
  isShortStaticPart L p x I ∧ ∃ q ∈ D4.rows I.recd, q.1.alt.isSome

lemma isShortStaticPart_of_partEquiv {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    {I J : Part d x.t} (h : altAgy.PartEquiv L p x w I J) :
    isShortStaticPart L p x I ↔ isShortStaticPart L p x J := by
  unfold isShortStaticPart
  rw [h.isOptPart_iff, h.recd]

section Partition4a
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)

/-- Bucket 4a-static: `γ ∈ singleShortOptComps` with every row having `term = .static`. -/
def singleShortStaticComps : Finset (CutOptComp hd Q ε h p x w) := by
  classical
  exact (singleShortOptComps hd Q ε h p x w).filter fun γ =>
    ∀ I ∈ γ.1.1.2, ∀ q ∈ D4.rows I.recd, q.1.term = .static

/-- Bucket 4a-none: `singleShortStaticComps` with `alt = none` on all rows. -/
def singleShortNoneComps : Finset (CutOptComp hd Q ε h p x w) := by
  classical
  exact (singleShortStaticComps hd Q ε h p x w).filter fun γ =>
    ∀ I ∈ γ.1.1.2, ∀ q ∈ D4.rows I.recd, q.1.alt = none

/-- Bucket 4a-alt: `singleShortStaticComps` with some row having `alt.isSome`. -/
def singleShortAltComps : Finset (CutOptComp hd Q ε h p x w) := by
  classical
  exact (singleShortStaticComps hd Q ε h p x w).filter fun γ =>
    ∃ I ∈ γ.1.1.2, ∃ q ∈ D4.rows I.recd, q.1.alt.isSome

/-- Bucket 4a-err: `γ ∈ singleShortOptComps` with at least one non-`.static` row. -/
def singleShortErrComps : Finset (CutOptComp hd Q ε h p x w) := by
  classical
  exact (singleShortOptComps hd Q ε h p x w).filter fun γ =>
    ∃ I ∈ γ.1.1.2, ∃ q ∈ D4.rows I.recd, q.1.term ≠ .static

private lemma sum_filter_pair_eq {β α : Type*} [AddCommMonoid α]
    (S S₁ S₂ : Finset β) (P : β → Prop) [DecidablePred P]
    (h₁ : ∀ a, a ∈ S₁ ↔ a ∈ S ∧ P a) (h₂ : ∀ a, a ∈ S₂ ↔ a ∈ S ∧ ¬ P a) (f : β → α) :
    (∑ a ∈ S, f a) = (∑ a ∈ S₁, f a) + (∑ a ∈ S₂, f a) := by
  rw [← Finset.sum_filter_add_sum_filter_not S P f]
  congr 1
  · refine Finset.sum_congr (by ext a; simp [h₁]) fun _ _ => rfl
  · refine Finset.sum_congr (by ext a; simp [h₂]) fun _ _ => rfl

lemma singleShort_partition_static_err {α : Type*} [AddCommMonoid α]
    (f : CutOptComp hd Q ε h p x w → α) :
    (∑ γ ∈ singleShortOptComps hd Q ε h p x w, f γ) =
      (∑ γ ∈ singleShortStaticComps hd Q ε h p x w, f γ) +
      (∑ γ ∈ singleShortErrComps hd Q ε h p x w, f γ) := by
  classical
  exact sum_filter_pair_eq
    (singleShortOptComps hd Q ε h p x w)
    (singleShortStaticComps hd Q ε h p x w)
    (singleShortErrComps hd Q ε h p x w)
    (fun γ => ∀ I ∈ γ.1.1.2, ∀ q ∈ D4.rows I.recd, q.1.term = .static)
    (fun γ => by simp [singleShortStaticComps])
    (fun γ => by simp [singleShortErrComps, not_forall])
    f

lemma singleShortStatic_partition_none_alt {α : Type*} [AddCommMonoid α]
    (f : CutOptComp hd Q ε h p x w → α) :
    (∑ γ ∈ singleShortStaticComps hd Q ε h p x w, f γ) =
      (∑ γ ∈ singleShortNoneComps hd Q ε h p x w, f γ) +
      (∑ γ ∈ singleShortAltComps hd Q ε h p x w, f γ) := by
  classical
  exact sum_filter_pair_eq
    (singleShortStaticComps hd Q ε h p x w)
    (singleShortNoneComps hd Q ε h p x w)
    (singleShortAltComps hd Q ε h p x w)
    (fun γ => ∀ I ∈ γ.1.1.2, ∀ q ∈ D4.rows I.recd, q.1.alt = none)
    (fun γ => by simp [singleShortNoneComps])
    (fun γ => by simp [singleShortAltComps, not_forall, Option.isSome_iff_ne_none])
    f

end Partition4a

/-- Structural properties of `D4.routes x false n pre z`. -/
private lemma routes_false_spec (x : Instc d) :
    ∀ (n : ℕ) (pre : List x.V) (z : x.V) (path : List x.V),
      pre ≠ [] → pre.Nodup → z ∉ pre → pre.IsChain x.P.GS.Adj →
      (∀ u ∈ pre.getLast?, x.P.GS.Adj u z) →
      path ∈ D4.routes x false n pre z →
      (pre ++ [z]) <+: path ∧ path.Nodup ∧ path.IsChain x.P.GS.Adj ∧
        path.length ≤ Fintype.card x.V := by
  intro n
  induction n with
  | zero =>
    intro pre z path _ hnd hz hch hadj hmem
    simp only [D4.routes, List.mem_singleton] at hmem
    subst hmem
    have hnd' : (pre ++ [z]).Nodup :=
      List.nodup_append.mpr ⟨hnd, List.nodup_singleton z,
        fun a ha b hb => by rw [List.mem_singleton.mp hb]; intro h; exact hz (h ▸ ha)⟩
    have hch' : (pre ++ [z]).IsChain x.P.GS.Adj :=
      List.isChain_append.mpr ⟨hch, List.isChain_singleton z, fun a ha b hb => by
        rw [List.head?_cons] at hb
        simp only [Option.mem_def, Option.some.injEq] at hb
        rw [← hb]; exact hadj a ha⟩
    exact ⟨List.prefix_refl _, hnd', hch', hnd'.length_le_card⟩
  | succ n ih =>
    intro pre z path _ hnd hz hch hadj hmem
    unfold D4.routes at hmem
    dsimp only at hmem
    have hnd' : (pre ++ [z]).Nodup :=
      List.nodup_append.mpr ⟨hnd, List.nodup_singleton z,
        fun a ha b hb => by rw [List.mem_singleton.mp hb]; intro h; exact hz (h ▸ ha)⟩
    have hch' : (pre ++ [z]).IsChain x.P.GS.Adj :=
      List.isChain_append.mpr ⟨hch, List.isChain_singleton z, fun a ha b hb => by
        rw [List.head?_cons] at hb
        simp only [Option.mem_def, Option.some.injEq] at hb
        rw [← hb]; exact hadj a ha⟩
    rcases List.mem_cons.mp hmem with rfl | hrest
    · exact ⟨List.prefix_refl _, hnd', hch', hnd'.length_le_card⟩
    · obtain ⟨y, hy_mem, hy_path⟩ := List.mem_flatMap.mp hrest
      have hadj_zy : x.P.GS.Adj z y :=
        (SimpleGraph.mem_neighborFinset x.P.GS z y).mp (mem_toList.mp hy_mem)
      by_cases hy_in : y ∈ pre ++ [z]
      · simp [hy_in] at hy_path
      · simp only [hy_in, ↓reduceIte] at hy_path
        have hne' : pre ++ [z] ≠ [] := by simp
        have hlast' : ∀ u ∈ (pre ++ [z]).getLast?, x.P.GS.Adj u y := by
          intro u hu
          rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton] at hu
          simp only [Option.mem_def, Option.some.injEq] at hu
          rwa [← hu]
        obtain ⟨hp, hndp, hchp, hlenp⟩ := ih (pre ++ [z]) y path hne' hnd' hy_in hch' hlast' hy_path
        exact ⟨(List.prefix_append (pre ++ [z]) [y]).trans hp, hndp, hchp, hlenp⟩

/-- Every path in `D4.arms x w j s false` (for `1 ≤ x.t`, bare-live `w`, `j ≤ x.t`) is a
genuine `SCLevels.arms` arm of edge-length `r = path.length - 1` (`1 ≤ r ≤ |V|`). -/
theorem arms_false_mem_SCLevels_arms (x : Instc d) (ht : 1 ≤ x.t) (w : Word d x.t)
    (hw : (x.P.bareRun w).isSome) {j : ℕ} (hj : j ≤ x.t) (s : Fin d)
    {path : List x.V} (hpath : path ∈ D4.arms x w j s false) :
    2 ≤ path.length ∧ path.length ≤ Fintype.card x.V ∧
      path ∈ SCLevels.arms x.P.GS (SCB25.bareVtx x.P w) j (path.length - 1) := by
  unfold D4.arms at hpath
  cases hroot : D4.slotRoot x w j s with
  | none => rw [hroot] at hpath; cases hpath
  | some u =>
    rw [hroot] at hpath
    obtain ⟨hadj, hne_prev⟩ := P15.chosen_adj x ht w hw (j, s) u hroot hj
    have hne_ju : u ≠ SCB25.bareVtx x.P w j := hadj.ne.symm
    obtain ⟨hpre, hnd, hch, hlen⟩ := routes_false_spec x (Fintype.card x.V)
      [SCB25.bareVtx x.P w j] u path (by simp) (List.nodup_singleton _)
      (by simp [hne_ju]) (List.isChain_singleton _)
      (fun a ha => by
        simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at ha
        rwa [← ha]) hpath
    have h2 : 2 ≤ path.length := by
      have := hpre.length_le; simp at this; omega
    obtain ⟨t, ht_eq⟩ := hpre
    have hhead : path.head? = some (SCB25.bareVtx x.P w j) := by
      rw [← ht_eq]; rfl
    have hget1 : path[1]? = some u := by
      rw [← ht_eq]; rfl
    refine ⟨h2, hlen, (SCLevels.mem_arms x.P.GS).mpr ⟨⟨hhead, hnd, hch, fun hj1 => ?_⟩, by omega⟩⟩
    rw [hget1]
    intro heq
    exact hne_prev hj1 (Option.some.inj heq)

/-- Exact characterization of `.phys` rows in `D4.outputs x w j s`. -/
lemma outputs_phys_iff (x : Instc d) (w : Word d x.t) (j : ℕ) (s : Fin d) (r : RowD) :
    (r ∈ D4.outputs x w j s ∧ r.ch = .phys) ↔
      ∃ path ∈ D4.arms x w j s false,
        let z := path.getLast?.getD x.P.root
        r = { D4.vacant j s .phys with
          site := some (vEnc z), legs := [path.map vEnc], tag := some (Nat.pair 0 (vEnc z)) } := by
  constructor
  · rintro ⟨hr, hch⟩
    unfold D4.outputs at hr
    obtain ⟨path, hpath, hr⟩ := List.mem_flatMap.mp hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨path, hpath, rfl⟩
    · exfalso
      obtain ⟨q, _, hr⟩ := List.mem_flatMap.mp hr
      rcases List.mem_cons.mp hr with rfl | hr
      · cases hch
      · obtain ⟨⟨e, test⟩, _, hr⟩ := List.mem_filterMap.mp hr
        by_cases hqe : q = e
        · simp [hqe] at hr
        · simp only [hqe, ↓reduceIte, Option.some.injEq] at hr
          rw [← hr] at hch; cases hch
  · rintro ⟨path, hpath, rfl⟩
    refine ⟨?_, rfl⟩
    unfold D4.outputs
    exact List.mem_flatMap.mpr ⟨path, hpath, List.mem_cons_self⟩

/-- Exact characterization of `.phys .static` rows in `D4.atSlot L x w j j none s`. -/
lemma atSlot_phys_static_iff (L : Plan d) (x : Instc d) (w : Word d x.t)
    (j : ℕ) (s : Fin d) (q : D4.Inc d) :
    (q ∈ D4.atSlot L x w j j none s ∧ q.1.ch = .phys ∧ q.1.term = .static) ↔
      ∃ path ∈ D4.arms x w j s false,
      ∃ alt : Option (ℕ × Bool),
        (alt = none ∨ ∃ h_alt b, 1 ≤ h_alt ∧ j + h_alt ≤ x.t ∧ alt = some (h_alt, b)) ∧
        let z := path.getLast?.getD x.P.root
        let r0 := { D4.vacant j s .phys with
          site := some (vEnc z), legs := [path.map vEnc], tag := some (Nat.pair 0 (vEnc z)),
          alt := alt }
        q = D4.annotate j none { r0 with traj := legsEdgeCount r0 } := by
  constructor
  · rintro ⟨hq, hch, hterm⟩
    unfold D4.atSlot at hq
    dsimp only at hq
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
    obtain ⟨r₁, hr₁, hr₂⟩ := List.mem_flatMap.mp hr
    obtain ⟨r₀, hr₀, hr₁⟩ := List.mem_flatMap.mp hr₁
    have hch0 : r₀.ch = .phys :=
      ((terms_ch' L x w s true 0 hr₂).trans (alternatives_ch' x.t true hr₁)).symm.trans hch
    rcases List.mem_cons.mp hr₀ with rfl | hr₀_out
    · cases hch0
    · obtain ⟨path, hpath, rfl⟩ := (outputs_phys_iff x w j s r₀).mp ⟨hr₀_out, hch0⟩
      have halt_spec : ∃ alt : Option (ℕ × Bool),
          (alt = none ∨ ∃ h_alt b, 1 ≤ h_alt ∧ j + h_alt ≤ x.t ∧ alt = some (h_alt, b)) ∧
          r₁ = { D4.vacant j s .phys with
            site := some (vEnc (path.getLast?.getD x.P.root)),
            legs := [path.map vEnc],
            tag := some (Nat.pair 0 (vEnc (path.getLast?.getD x.P.root))),
            alt := alt } := by
        unfold D4.alternatives at hr₁
        rcases List.mem_cons.mp hr₁ with rfl | hr₁
        · exact ⟨none, Or.inl rfl, rfl⟩
        · split_ifs at hr₁ with hds
          · obtain ⟨h_alt, hh_mem, hh_in⟩ := List.mem_flatMap.mp hr₁
            have hh_rng := List.mem_range'_1.mp hh_mem
            have hh_ge : 1 ≤ h_alt := hh_rng.1
            have hh_le : j + h_alt ≤ x.t := by
              have hlt : h_alt < 1 + (x.t - j) := hh_rng.2
              omega
            rcases List.mem_cons.mp hh_in with rfl | hh_in
            · exact ⟨some (h_alt, true), Or.inr ⟨h_alt, true, hh_ge, hh_le, rfl⟩, rfl⟩
            · rcases List.mem_singleton.mp hh_in with rfl
              exact ⟨some (h_alt, false), Or.inr ⟨h_alt, false, hh_ge, hh_le, rfl⟩, rfl⟩
          · cases hr₁
      obtain ⟨alt, halt_ok, hr₁_eq⟩ := halt_spec
      have hr_eq : r = { r₁ with traj := legsEdgeCount r₁ } := by
        unfold D4.terms at hr₂; dsimp only at hr₂
        rcases List.mem_cons.mp hr₂ with rfl | hr₂
        · rfl
        · exfalso
          rcases List.mem_append.mp hr₂ with hc | hch'
          · simp only [hr₁_eq, D4.vacant] at hc
            rcases List.mem_cons.mp hc with rfl | hc
            · cases hterm
            · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc; cases hterm
          · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hch'; cases hterm
      rw [hr_eq, hr₁_eq]
      exact ⟨path, hpath, alt, halt_ok, rfl⟩
  · rintro ⟨path, hpath, alt, halt_ok, rfl⟩
    set z := path.getLast?.getD x.P.root
    set r_base : RowD := { D4.vacant j s .phys with
      site := some (vEnc z), legs := [path.map vEnc], tag := some (Nat.pair 0 (vEnc z)) }
    set r₁ : RowD := { r_base with alt := alt }
    refine ⟨?_, rfl, rfl⟩
    unfold D4.atSlot; dsimp only; simp only [Option.isNone_none]
    refine List.mem_map.mpr ⟨{ r₁ with traj := legsEdgeCount r₁ },
      List.mem_flatMap.mpr ⟨r₁, List.mem_flatMap.mpr ⟨r_base, ?_, ?_⟩, ?_⟩, rfl⟩
    · exact List.mem_cons_of_mem _ ((outputs_phys_iff x w j s r_base).mpr ⟨path, hpath, rfl⟩).1
    · unfold D4.alternatives
      rcases halt_ok with rfl | ⟨h_alt, b, hh1, hhj, rfl⟩
      · exact List.mem_cons_self
      · refine List.mem_cons_of_mem _ ?_
        have hcond : (true && D4.short r_base) = true := rfl
        rw [if_pos hcond]
        refine List.mem_flatMap.mpr ⟨h_alt, List.mem_range'_1.mpr ⟨hh1, by
          change h_alt < 1 + (x.t - j); omega⟩, ?_⟩
        cases b
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · exact List.mem_cons_self
    · unfold D4.terms; dsimp only; exact List.mem_cons_self

lemma legEdges_toFinset_card_le (A : List ℕ) : (legEdges A).toFinset.card ≤ A.length - 1 := by
  refine (List.toFinset_card_le _).trans ?_
  unfold legEdges
  rw [List.length_map, List.length_zip, List.length_tail]
  omega

private lemma legEdges_nodup_of_nodup : ∀ {A : List ℕ}, A.Nodup → (legEdges A).Nodup
  | [], _ => by simp [legEdges]
  | [_], _ => by simp [legEdges]
  | a :: b :: rest, hnd => by
    rw [List.nodup_cons] at hnd
    simp only [legEdges, List.tail_cons, List.zip_cons_cons, List.map_cons, List.nodup_cons]
    refine ⟨fun hmem => ?_, legEdges_nodup_of_nodup hnd.2⟩
    obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hmem
    have hp1 : p.1 ∈ b :: rest := (List.of_mem_zip hp).1
    have hp2 : p.2 ∈ b :: rest := List.mem_cons_of_mem b (List.of_mem_zip hp).2
    have ha_in : a ∈ Sym2.mk a b := Sym2.mem_mk_left a b
    rw [← hpeq] at ha_in
    rcases Sym2.mem_iff.mp ha_in with rfl | rfl
    · exact hnd.1 hp1
    · exact hnd.1 hp2

lemma legEdges_map_vEnc_card_of_nodup (x : Instc d) {path : List x.V} (hnd : path.Nodup) :
    (legEdges (path.map vEnc)).toFinset.card = path.length - 1 := by
  have hnd_enc : (path.map vEnc).Nodup :=
    hnd.map fun a b hab => by
      have := congrArg (vDec x.P) hab
      simpa only [ConcreteC.vDec_vEnc] using this
  rw [List.toFinset_card_of_nodup (legEdges_nodup_of_nodup hnd_enc)]
  unfold legEdges
  rw [List.length_map, List.length_zip, List.length_tail, List.length_map]
  omega

lemma legsEdgeCount_phys_val (x : Instc d) (j : ℕ) (s : Fin d) (path : List x.V)
    (alt : Option (ℕ × Bool)) :
    legsEdgeCount { D4.vacant j s .phys with
      site := some (vEnc (path.getLast?.getD x.P.root)),
      legs := [path.map vEnc],
      tag := some (Nat.pair 0 (vEnc (path.getLast?.getD x.P.root))),
      alt := alt } = (legEdges (path.map vEnc)).toFinset.card := by
  simp [legsEdgeCount]

private lemma stopped_mem_static_iff (L : Plan d) (x : Instc d) (w : Word d x.t)
    {ij : D4.Span} (hi : ij.1 < x.t) (q : D4.Inc d) :
    (q ∈ D4.stopped L x w ij ∧ q.1.term = .static) ↔
      q = D4.annotate ij.1 none (D4.vacant ij.1 (slotL (letterAt w ⟨ij.1, hi⟩)) .stop) := by
  unfold D4.stopped
  rw [dif_pos hi]
  set s := slotL (letterAt w ⟨ij.1, hi⟩)
  set v0 := D4.vacant ij.1 s .stop
  have hv0_traj : ({ v0 with traj := legsEdgeCount v0 } : RowD) = v0 := rfl
  constructor
  · rintro ⟨hq, hst⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
    unfold D4.terms at hr; dsimp only at hr; rw [hv0_traj] at hr
    rcases List.mem_cons.mp hr with rfl | hr
    · rfl
    · exfalso
      rcases List.mem_append.mp hr with hc | hch
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc; cases hst
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hch; cases hst
  · rintro rfl
    refine ⟨List.mem_map.mpr ⟨v0, ?_, rfl⟩, rfl⟩
    unfold D4.terms; dsimp only; rw [hv0_traj]; exact List.mem_cons_self

private lemma mem_find?_some' {α : Type*} {p : α → Bool} {xs : List α} {a : α}
    (h : xs.find? p = some a) : a ∈ xs ∧ p a = true :=
  ⟨List.mem_of_find?_eq_some h, List.find?_some h⟩

private lemma mem_zipIdx_fst' {α : Type} {xs : List α} {fn : α × ℕ}
    (h : fn ∈ xs.zipIdx) : fn.1 ∈ xs := by
  have h1 := List.mem_zipIdx_iff_getElem?.mp h
  exact List.mem_of_getElem? (by simpa using h1)

private lemma stretchFaces_mem_iff' (L : Plan d) (x : Instc d) (w : Word d x.t)
    (rcv : Option ℕ) (i j : ℕ) {f : D4.Face x.V}
    (hf : f ∈ D4.stretchFaces L x w rcv i j) :
    f.star = false ∧
    ((i ≤ f.base ∧ f.base ≤ j ∧ f.tags = D4.physicalSet {SCB25.bareVtx x.P w f.base}) ∨
     (i ≤ f.base ∧ f.base < j ∧
       f.tags = D4.physicalSet (SC.Cover.strSet x.P.GS (L.block.Dc - 1)
         (SCB25.bareVtx x.P w) f.base (f.base + 1)))) := by
  unfold D4.stretchFaces at hf
  rcases List.mem_append.mp hf with h1 | h2
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h1
    have hk' := List.mem_range'_1.mp hk
    exact ⟨rfl, Or.inl ⟨hk'.1, by have := hk'.2; dsimp only; omega, rfl⟩⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h2
    have hk' := List.mem_range'_1.mp hk
    exact ⟨rfl, Or.inr ⟨hk'.1, by have := hk'.2; dsimp only; omega, rfl⟩⟩

/-- Helper: `q_back` on a single-part `.D` `.phys` `.static` placement is UNIQUELY determined by
`(I.hist, s, front, q₀)` via `D4.land` on the unique stretch declaration of `F`. -/
lemma singleShortStatic_land_unique (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
    (h : Replay d x.t) (s : Fin d) (front : List (D4.Inc d)) (q₀ : D4.Inc d)
    (hq₀_wd : q₀.2.wd = (D4.skeleton p.R h s).tmark)
    (hq₀_ch : q₀.1.ch = .phys)
    {q₁ q₂ : D4.Inc d}
    (hq₁ : q₁ ∈ D4.arrows x w (D4.declarations L x w h (D4.project (D4.skeleton p.R h s) (front ++ [q₀])))
      (front ++ [q₀]) q₀)
    (hq₂ : q₂ ∈ D4.arrows x w (D4.declarations L x w h (D4.project (D4.skeleton p.R h s) (front ++ [q₀])))
      (front ++ [q₀]) q₀) :
    q₁ = q₂ := by
  set Frec := D4.project (D4.skeleton p.R h s) (front ++ [q₀])
  have hsk_tm : Frec.base.tmark = (D4.skeleton p.R h s).tmark := rfl
  have hnd : q₀.1.ch ≠ .mat := by rw [hq₀_ch]; decide
  have hdm : D4.demand q₀.1 = true := by simp [D4.demand, hq₀_ch]
  unfold D4.arrows at hq₁ hq₂
  rw [if_neg hnd, if_pos hdm] at hq₁ hq₂
  cases htag : D4.tagOf x q₀.1 with
  | none => simp [htag] at hq₁
  | some a =>
    rw [htag] at hq₁ hq₂
    obtain ⟨D₁, hD₁, hl₁⟩ := List.mem_filterMap.mp hq₁
    obtain ⟨D₂, hD₂, hl₂⟩ := List.mem_filterMap.mp hq₂
    have hD_str : ∀ D ∈ D4.declarations L x w h Frec,
        D.owner = Frec.base.tmark ∧
        (D.str = true →
          ∃ i rest, Frec.base.strPiv = i :: rest ∧
            D = ⟨Frec.base.tmark, Nat.pair Frec.base.tmark 0, decide (Frec.base.tkind = OKind.wall),
              true, [0, i, Frec.base.tmark],
              D4.stretchFaces L x w ((firstOfWord Frec.rx Frec.base.tmark).map (RowX.rid)) i Frec.base.tmark,
              ∅⟩) := by
      intro D hDm
      unfold D4.declarations at hDm
      dsimp only at hDm
      rcases List.mem_append.mp hDm with hf | hb
      · cases hsp : Frec.base.strPiv with
        | nil => rw [hsp] at hf; cases hf
        | cons i rest =>
          rw [hsp] at hf
          rcases List.mem_singleton.mp hf with rfl
          exact ⟨rfl, fun _ => ⟨i, rest, rfl, rfl⟩⟩
      · cases htm : D4.terminal h with
        | ob _ _ att =>
          rw [htm] at hb
          obtain ⟨⟨⟨_, _⟩, _⟩, _, rfl⟩ := List.mem_map.mp hb
          exact ⟨rfl, fun h' => by cases h'⟩
        | wd u =>
          rw [htm] at hb
          rcases List.mem_singleton.mp hb with rfl
          exact ⟨rfl, fun h' => by cases h'⟩
    have hstr₁ : D₁.str = true := by
      unfold D4.land at hl₁
      simp only [guard, Option.pure_def] at hl₁
      by_contra hns
      have hng : ¬ (q₀.2.wd ≠ D₁.owner ∨ D₁.str = true) := by
        rw [(hD_str D₁ hD₁).1, hsk_tm, hq₀_wd]; simp [hns]
      rw [if_neg hng] at hl₁; cases hl₁
    have hstr₂ : D₂.str = true := by
      unfold D4.land at hl₂
      simp only [guard, Option.pure_def] at hl₂
      by_contra hns
      have hng : ¬ (q₀.2.wd ≠ D₂.owner ∨ D₂.str = true) := by
        rw [(hD_str D₂ hD₂).1, hsk_tm, hq₀_wd]; simp [hns]
      rw [if_neg hng] at hl₂; cases hl₂
    obtain ⟨i₁, rest₁, hsp₁, hD₁eq⟩ := (hD_str D₁ hD₁).2 hstr₁
    obtain ⟨i₂, rest₂, hsp₂, hD₂eq⟩ := (hD_str D₂ hD₂).2 hstr₂
    have hi : i₁ = i₂ := (List.cons.inj (hsp₁.symm.trans hsp₂)).1
    subst hi
    have hDeq : D₁ = D₂ := hD₁eq.trans hD₂eq.symm
    subst hDeq
    exact Option.some.inj (hl₁.symm.trans hl₂)

/-- **Exact 1-pass structural decomposition of ANY Bucket 4a-static `FreeIso` placement** `[I]`
from `finals L p x ∅` satisfying `D4.filterPair L x w I.recd I.recd`. -/
private theorem singleShortStatic_part_structure_with_tgt (hd : 2 ≤ d) (L : Plan d) (p : Par) (x : Instc d)
    (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (w : Word d x.t)
    {idx : P21.Path.Index d x.t} (hidx : idx ∈ P21.Path.indices L p x ∅)
    {I : Part d x.t} (hsp : [I] ∈ split L p x (P21.Path.replayAt L p x ∅ idx))
    (hdec : [I] ∈ D4.decorate L p x w [I.hist])
    (hfp : D4.filterPair L x w I.recd I.recd)
    (hss : isShortStaticPart L p x I) :
    FreeIso L p x idx I ∧
    ∃ (b : D4.Block d) (v : WWord d) (j : ℕ) (front : List (D4.Inc d)) (q₀ q_back : D4.Inc d)
      (path : List x.V) (alt : Option (ℕ × Bool)) (i_s : ℕ) (rest : List ℕ) (k n : ℕ) (z : x.V),
      [b] ∈ D4.group L.block.g (P21.Path.replayAt L p x ∅ idx)
        (P21.Path.replayAt L p x ∅ idx).work [] ∧
      I.hist = D4.restrictTo L.block.g p.R (P21.Path.replayAt L p x ∅ idx) b ∧
      b.terminal = .wd v ∧ v.st = .CD j ∧ D4.terminal I.hist = .wd v ∧
      0 < j ∧ j < x.t ∧ I.recd.base.tmark = j ∧
      I.recd.base.strPiv = i_s :: rest ∧
      (I.recd.base.strPiv ++ [j]).Pairwise (· < ·) ∧
      D4.rows I.recd = front ++ [q_back] ∧
      List.Forall₂ (fun q ij => ∃ hi : ij.1 < x.t,
          q = D4.annotate ij.1 none (D4.vacant ij.1 (slotL (letterAt w ⟨ij.1, hi⟩)) .stop))
        front (I.recd.base.strPiv.zip (I.recd.base.strPiv.tail ++ [j])) ∧
      path ∈ D4.arms x w j I.recd.base.tslot false ∧
      (alt = none ∨ ∃ h_alt bp, 1 ≤ h_alt ∧ j + h_alt ≤ x.t ∧ alt = some (h_alt, bp)) ∧
      path.getLast?.getD x.P.root = z ∧
      q₀ = D4.annotate j none { D4.vacant j I.recd.base.tslot .phys with
        site := some (vEnc z), legs := [path.map vEnc], tag := some (Nat.pair 0 (vEnc z)),
        alt := alt, traj := (legEdges (path.map vEnc)).toFinset.card } ∧
      q_back.1.ch = .phys ∧ q_back.1.term = .static ∧ q_back.1.pos = j ∧
      q_back.1.slot = some I.recd.base.tslot.val ∧ q_back.1.alt = alt ∧
      q_back.1.legs = [path.map vEnc] ∧ D4.mainLeg q_back.1 = path.map vEnc ∧
      q_back.1.traj = (legEdges (path.map vEnc)).toFinset.card ∧
      q_back.2.nm = none ∧ q_back.2.out = .dstr j ∧
      q_back.1.wit = some (Nat.pair k n) ∧
      i_s ≤ k ∧ k < j ∧
      (z = SCB25.bareVtx x.P w k ∨
        z ∈ SC.Cover.strSet x.P.GS (L.block.Dc - 1) (SCB25.bareVtx x.P w) k (k + 1)) ∧
      I = D4.emit L x w [] ⟨I.hist, D4.project (D4.skeleton p.R I.hist I.recd.base.tslot)
        (front ++ [q_back])⟩ ∧
      q_back ∈ D4.arrows x w
        (D4.declarations L x w I.hist (D4.project (D4.skeleton p.R I.hist I.recd.base.tslot)
          (front ++ [q₀]))) (front ++ [q₀]) q₀ ∧ q_back.1.tgt = some j := by
  have hnw : I.recd.base.tkind ≠ .wall := by rw [hss.1.1]; decide
  have hF : FreeIso L p x idx I := ⟨hidx, hsp, hnw⟩
  refine ⟨hF, ?_⟩
  let a := P21.Path.replayAt L p x ∅ idx
  obtain ⟨bs, hbs, hlay⟩ := P21.Occurrence.layout_of_split
    (fun n hn => by simp at hn) hidx hsp
  have hlen : bs.length = 1 := by
    have := congrArg List.length hlay
    simp only [List.length_map, List.length_singleton] at this
    exact this.symm
  obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hlen
  have hhist : I.hist = D4.restrictTo L.block.g p.R a b := (List.cons.inj hlay).1
  have hterm_eq : D4.terminal I.hist = b.terminal := by
    rw [hhist]; exact RiskD9.terminal_restrict _ _ _ _
  -- Unpack `hdec` in ONE single pass
  unfold D4.decorate at hdec
  obtain ⟨fs, hfs, hdec⟩ := List.mem_flatMap.mp hdec
  obtain ⟨F, hF_mem, rfl⟩ : ∃ F ∈ D4.frames L p x w I.hist, fs = [F] := by
    simpa [D4.product] using hfs
  obtain ⟨wired, hwired, he⟩ := List.mem_filterMap.mp hdec
  obtain ⟨G, hG_mem, rfl⟩ : ∃ G ∈ D4.wire x w _ _ F, wired = [G] := by
    simpa [D4.product] using hwired
  dsimp only at he
  by_cases hcyc : D4.cyclesOK (D4.matrix [G])
  swap
  · rw [if_neg hcyc] at he; cases he
  rw [if_pos hcyc] at he
  have hGI : D4.emit L x w (D4.matrix [G]) G = I := (List.cons.inj (Option.some.inj he)).1
  have hG_rows : D4.rows G.recd = D4.rows I.recd := by rw [← hGI]; rfl
  have hmat_nil : D4.matrix [G] = [] := by
    unfold D4.matrix
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_eq_nil_iff, beq_iff_eq]
    intro q hq
    rw [hG_rows] at hq
    rcases (hss.2.1 q hq).2 with ⟨hc, _⟩ | ⟨hc, _⟩ <;> rw [hc] <;> decide
  rw [hmat_nil] at hGI
  obtain ⟨qs, hqs, hGeq⟩ := List.mem_map.mp hG_mem
  obtain ⟨s, _, hF_mem⟩ := List.mem_flatMap.mp hF_mem
  obtain ⟨front, hfront, hF_mem⟩ := List.mem_flatMap.mp hF_mem
  obtain ⟨back, hback, hFeq⟩ := List.mem_map.mp hF_mem
  have hFrec : F.recd = D4.project (D4.skeleton p.R I.hist s) (front ++ back) := by rw [← hFeq]
  have hFrows : D4.rows F.recd = front ++ back := hFrec ▸ rows_project_eq'
  have hGrec : G.recd = D4.project (D4.skeleton p.R I.hist s) qs := by
    rw [← hGeq, ← hFeq]; rfl
  have hIrec : I.recd = D4.project (D4.skeleton p.R I.hist s) qs :=
    (congrArg Part.recd hGI.symm).trans ((emit_nil_recd L x w G).trans hGrec)
  have hIrows_qs : D4.rows I.recd = qs := hIrec ▸ rows_project_eq'
  have htk_b : D4.kind b.terminal = .D := by
    have h1 := hss.1.1; rw [hIrec] at h1
    simpa [D4.project, D4.skeleton, hterm_eq] using h1
  cases hbt : b.terminal with
  | ob _ _ _ => rw [hbt] at htk_b; cases htk_b
  | wd v =>
    have hterm_I : D4.terminal I.hist = .wd v := hterm_eq.trans hbt
    have hvcd : ∃ j, v.st = .CD j := by
      rw [hbt] at htk_b; cases hst : v.st <;> simp [D4.kind, kindOf, hst] at htk_b ⊢
    obtain ⟨j, hvst⟩ := hvcd
    have hpiv := empty_single_cd_pivots hd L p x hr hg hidx hbs hbt hvst
    dsimp only at hpiv
    have hsk_tm : (D4.skeleton p.R I.hist s).tmark = j := by rw [hhist]; exact hpiv.2.2.1
    have hsk_sp : (D4.skeleton p.R I.hist s).strPiv =
        (D4.skeleton p.R (D4.restrictTo L.block.g p.R a b) ⟨0, by omega⟩).strPiv := by
      rw [hhist]; rfl
    have hItm : I.recd.base.tmark = j := by rw [hIrec]; exact hsk_tm
    have hIts : I.recd.base.tslot = s := by rw [hIrec]; rfl
    have hIsp : I.recd.base.strPiv = (D4.skeleton p.R I.hist s).strPiv := by rw [hIrec]; rfl
    have hpw : (I.recd.base.strPiv ++ [j]).Pairwise (· < ·) := by
      rw [hIsp, hsk_sp]; exact hpiv.2.2.2.1
    have hstr_lt : ∀ r ∈ (D4.skeleton p.R I.hist s).strPiv, 0 < r ∧ r < j := by
      rw [hsk_sp]; exact hpiv.2.2.2.2
    -- Extract `back = [q₀]` from `D4.terminalRows`
    unfold D4.terminalRows at hback
    rw [hterm_I] at hback; dsimp only at hback; rw [hvst] at hback
    obtain ⟨q₀, hq₀_at, rfl⟩ := List.mem_map.mp hback
    -- Match `qs = front ++ [q_back]` through `D4.wire`
    have hfa_w : List.Forall₂ (fun q' q => q' ∈ D4.arrows x w (D4.declarations L x w I.hist F.recd)
        (front ++ [q₀]) q) qs (front ++ [q₀]) := by
      have := mem_product_iff_forall₂'.mp hqs
      rw [List.forall₂_map_right_iff, hFrows] at this
      simpa [← hFeq] using this
    have hqs_split : ∃ qs_f q_back, qs = qs_f ++ [q_back] ∧ qs_f.length = front.length := by
      have hlen_qs := hfa_w.length_eq
      rw [List.length_append, List.length_singleton] at hlen_qs
      have hne : qs ≠ [] := by intro h0; simp [h0] at hlen_qs
      refine ⟨qs.dropLast, qs.getLast hne, (List.dropLast_append_getLast hne).symm, ?_⟩
      rw [List.length_dropLast]; omega
    obtain ⟨qs_f, q_back, hqs_eq, hqsf_len⟩ := hqs_split
    rw [hqs_eq] at hfa_w
    have hfa_split :
        List.Forall₂ (fun q' q => q' ∈ D4.arrows x w (D4.declarations L x w I.hist F.recd)
          (front ++ [q₀]) q) qs_f front ∧
        List.Forall₂ (fun q' q => q' ∈ D4.arrows x w (D4.declarations L x w I.hist F.recd)
          (front ++ [q₀]) q) [q_back] [q₀] := by
      have hgen : ∀ {α β : Type} {R : α → β → Prop} {l₁ l₂ : List α} {r₁ r₂ : List β},
          l₁.length = r₁.length → List.Forall₂ R (l₁ ++ l₂) (r₁ ++ r₂) →
          List.Forall₂ R l₁ r₁ ∧ List.Forall₂ R l₂ r₂ := by
        intro α β R l₁ l₂ r₁ r₂ hlen hrel
        induction l₁ generalizing r₁ with
        | nil =>
          cases r₁ with
          | nil => exact ⟨List.Forall₂.nil, hrel⟩
          | cons _ _ => simp at hlen
        | cons a l₁ ih =>
          cases r₁ with
          | nil => simp at hlen
          | cons b r₁ =>
            cases hrel with
            | cons hab hrest =>
              obtain ⟨h1, h2⟩ := ih (by simpa using hlen) hrest
              exact ⟨List.Forall₂.cons hab h1, h2⟩
      exact @hgen (D4.Inc d) (D4.Inc d) _ qs_f [q_back] front [q₀] hqsf_len hfa_w
    have hfront_st : ∀ q ∈ front, q.1.ch = .stop := by
      intro q hq
      have h1 := mem_product_iff_forall₂'.mp hfront
      unfold D4.stopMenus at h1; rw [List.forall₂_map_right_iff] at h1
      obtain ⟨ij, _, hq_s⟩ := forall2_mem_left'' h1 hq
      unfold D4.stopped at hq_s
      dsimp only at hq_s
      split_ifs at hq_s
      · obtain ⟨r, hr_t, rfl⟩ := List.mem_map.mp hq_s; exact terms_ch' L x w _ true _ hr_t
      · cases hq_s
    obtain ⟨hfa_split1, hfa_split2⟩ := hfa_split
    have hqsf_eq : qs_f = front := by
      have aux : ∀ (as bs : List (D4.Inc d)), List.Forall₂
          (fun q' q => q' ∈ D4.arrows x w (D4.declarations L x w I.hist F.recd)
          (front ++ [q₀]) q) as bs → (∀ q ∈ bs, q.1.ch = .stop) → as = bs := by
        intro as bs ha
        induction ha with
        | nil => intro _; rfl
        | @cons a' b' l₁ l₂ hab _ ih =>
          intro hst
          have hbc := hst b' List.mem_cons_self
          unfold D4.arrows at hab
          rw [if_neg (by rw [hbc]; decide), if_neg (by simp [D4.demand, hbc])] at hab
          rw [List.mem_singleton.mp hab]
          exact congrArg (List.cons b') (ih fun q hq => hst q (List.mem_cons_of_mem _ hq))
      exact aux _ _ hfa_split1 hfront_st
    subst qs_f
    have hrows : D4.rows I.recd = front ++ [q_back] := hIrows_qs.trans hqs_eq
    have hqb_arr : q_back ∈ D4.arrows x w (D4.declarations L x w I.hist F.recd)
        (front ++ [q₀]) q₀ := by
      cases hfa_split2 with | cons h _ => exact h
    -- Since `∃ q ∈ D4.rows I.recd, q.1.ch = .phys` and `front` is all `.stop`, `q_back.1.ch = .phys`!
    have hqb_phys : q_back.1.ch = .phys := by
      obtain ⟨q, hq, hqp⟩ := hss.2.2
      rw [hrows] at hq
      rcases List.mem_append.mp hq with hf | hb
      · rw [hfront_st q hf] at hqp; cases hqp
      · rcases List.mem_singleton.mp hb with rfl; exact hqp
    have hqb_ss := hss.2.1 q_back (by rw [hrows]; simp)
    have hqb_st : q_back.1.term = .static := by
      rcases hqb_ss.2 with ⟨h1, _⟩ | ⟨_, h2⟩
      · rw [hqb_phys] at h1; cases h1
      · exact h2
    -- Extract front `List.Forall₂`
    have hfa_front_raw : List.Forall₂ (fun q ij => q ∈ D4.stopped L x w ij) front
        ((D4.skeleton p.R I.hist s).strPiv.zip
          ((D4.skeleton p.R I.hist s).strPiv.tail ++ [(D4.skeleton p.R I.hist s).tmark])) := by
      have := mem_product_iff_forall₂'.mp hfront
      unfold D4.stopMenus at this; rwa [List.forall₂_map_right_iff] at this
    have hfa_front : List.Forall₂ (fun q ij => ∃ hi : ij.1 < x.t,
          q = D4.annotate ij.1 none (D4.vacant ij.1 (slotL (letterAt w ⟨ij.1, hi⟩)) .stop))
        front (I.recd.base.strPiv.zip (I.recd.base.strPiv.tail ++ [j])) := by
      rw [hIsp, ← hsk_tm]
      have hgen : ∀ (fs' : List (D4.Inc d)) (zs' : List D4.Span),
          List.Forall₂ (fun q ij => q ∈ D4.stopped L x w ij) fs' zs' →
          (∀ q ∈ fs', q.1.term = .static) → (∀ ij ∈ zs', ij.1 < x.t) →
          List.Forall₂ (fun q ij => ∃ hi : ij.1 < x.t,
            q = D4.annotate ij.1 none (D4.vacant ij.1 (slotL (letterAt w ⟨ij.1, hi⟩)) .stop))
          fs' zs' := by
        intro fs' zs' hrel
        induction hrel with
        | nil => intro _ _; exact .nil
        | @cons q ij qs' ijs hq _ ih =>
          intro hqst hijlt
          have hi : ij.1 < x.t := hijlt ij List.mem_cons_self
          have hq_eq := (stopped_mem_static_iff L x w hi q).mp ⟨hq, hqst q List.mem_cons_self⟩
          exact .cons ⟨hi, hq_eq⟩ (ih (fun r hr => hqst r (List.mem_cons_of_mem _ hr))
            (fun p' hp' => hijlt p' (List.mem_cons_of_mem _ hp')))
      refine hgen front _ hfa_front_raw (fun q hq => ?_) fun ij hij => ?_
      · rcases (hss.2.1 q (by rw [hrows]; exact List.mem_append_left _ hq)).2 with ⟨_, hst, _⟩ | ⟨_, hst⟩ <;> exact hst
      · exact lt_trans (hstr_lt ij.1 (List.of_mem_zip hij).1).2 hpiv.2.1
    -- Unpack `hqb_arr` via `D4.land`
    have hq₀_land : q₀.1.ch = .phys ∧ q₀.1.term = .static ∧
        ∃ i_s rest k n z,
          I.recd.base.strPiv = i_s :: rest ∧
          q_back.1.pos = q₀.1.pos ∧ q_back.1.slot = q₀.1.slot ∧
          q_back.1.alt = q₀.1.alt ∧ q_back.1.legs = q₀.1.legs ∧
          q_back.1.traj = q₀.1.traj ∧ q_back.1.site = q₀.1.site ∧
          q_back.2.nm = q₀.2.nm ∧ q_back.1.tgt = some j ∧
          q_back.1.wit = some (Nat.pair k n) ∧ q_back.2.out = .dstr j ∧
          q₀.1.site = some (vEnc z) ∧
          ((i_s ≤ k ∧ k ≤ j ∧ z = SCB25.bareVtx x.P w k) ∨
           (i_s ≤ k ∧ k < j ∧
             z ∈ SC.Cover.strSet x.P.GS (L.block.Dc - 1) (SCB25.bareVtx x.P w) k (k + 1))) := by
      have hq₀_wd : q₀.2.wd = j := by
        unfold D4.atSlot at hq₀_at; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq₀_at; rfl
      unfold D4.arrows at hqb_arr
      split_ifs at hqb_arr with hm hd'
      · obtain ⟨y, _, hy⟩ := List.mem_filterMap.mp hqb_arr
        unfold D4.matchInput at hy
        cases h1 : q₀.1.matIO <;> simp [h1] at hy
        cases h2 : y.1.matIO <;> simp [h2] at hy
        simp only [guard, Option.pure_def] at hy
        split_ifs at hy
        · cases Option.some.inj hy; rw [hm] at hqb_phys; cases hqb_phys
        · simp at hy
      · cases htag : D4.tagOf x q₀.1 with
        | none => simp [htag] at hqb_arr
        | some a' =>
          rw [htag] at hqb_arr
          obtain ⟨D', hD'_mem, hland⟩ := List.mem_filterMap.mp hqb_arr
          have hD'_info : D'.owner = j ∧
              (D'.str = true → ∃ i_s rest, I.recd.base.strPiv = i_s :: rest ∧
                D'.wall = false ∧
                D'.faces = D4.stretchFaces L x w ((firstOfWord F.recd.rx j).map (RowX.rid)) i_s j) := by
            unfold D4.declarations at hD'_mem; dsimp only at hD'_mem
            have hFtm : F.recd.base.tmark = j := by rw [hFrec]; exact hsk_tm
            have hFtk : F.recd.base.tkind = .D := by rw [hFrec]; simpa [D4.project, D4.skeleton, hterm_eq] using htk_b
            have hFsp : F.recd.base.strPiv = I.recd.base.strPiv := by rw [hFrec, hIsp]; rfl
            rcases List.mem_append.mp hD'_mem with hf | hb
            · cases hspF : F.recd.base.strPiv with
              | nil => rw [hspF] at hf; cases hf
              | cons i_s rest =>
                rw [hspF] at hf
                rcases List.mem_singleton.mp hf with rfl
                exact ⟨hFtm, fun _ => ⟨i_s, rest, hFsp.symm.trans hspF, by simp [hFtk], by rw [hFtm]⟩⟩
            · rw [hterm_I] at hb
              rcases List.mem_singleton.mp hb with rfl
              exact ⟨hFtm, fun h' => by cases h'⟩
          unfold D4.land at hland
          simp only [guard, Option.pure_def] at hland
          have hguard : q₀.2.wd ≠ D'.owner ∨ D'.str = true := by
            by_contra hc; rw [if_neg hc] at hland; simp at hland
          have hstr_t : D'.str = true := hguard.resolve_left (by rw [hq₀_wd, hD'_info.1]; exact not_not.mpr rfl)
          rw [if_pos hguard] at hland; simp only [Option.bind_eq_bind, Option.bind_some] at hland
          obtain ⟨i_s, rest, hsp_eq, hwall_f, hfaces_eq⟩ := hD'_info.2 hstr_t
          cases hfind : D'.faces.zipIdx.find? (fun z => decide (a' ∈ z.1.tags)) with
          | none => simp [hfind] at hland
          | some fn =>
            rw [hfind] at hland; simp only [Option.bind_some, Option.some.injEq] at hland
            obtain ⟨hfn_mem, hfn_p⟩ := mem_find?_some' hfind
            have hf_mem : fn.1 ∈ D'.faces := mem_zipIdx_fst' hfn_mem
            rw [hfaces_eq] at hf_mem
            obtain ⟨hf_star, hface_geom⟩ := stretchFaces_mem_iff' L x w _ i_s j hf_mem
            have hbase_eq : D4.baseAt x w a' fn.1 = fn.1.base := by unfold D4.baseAt; rw [hf_star]; rfl
            have hq_fields : q_back.1.ch = q₀.1.ch ∧ q_back.1.term = q₀.1.term ∧
                q_back.1.pos = q₀.1.pos ∧ q_back.1.slot = q₀.1.slot ∧
                q_back.1.alt = q₀.1.alt ∧ q_back.1.legs = q₀.1.legs ∧
                q_back.1.traj = q₀.1.traj ∧ q_back.1.site = q₀.1.site ∧
                q_back.2.nm = q₀.2.nm ∧ q_back.1.tgt = some D'.owner ∧
                q_back.1.wit = some (Nat.pair fn.1.base fn.2) ∧ q_back.2.out = .dstr D'.owner := by
              rw [← hland, hbase_eq, hwall_f, hstr_t]; simp
            have hq₀_phys : q₀.1.ch = .phys := hq_fields.1.symm.trans hqb_phys
            have hq₀_st : q₀.1.term = .static := hq_fields.2.1.symm.trans hqb_st
            obtain ⟨path0, _, alt0, _, hq₀_eq0⟩ := (atSlot_phys_static_iff L x w j s q₀).mp
              ⟨hq₀_at, hq₀_phys, hq₀_st⟩
            set z0 := path0.getLast?.getD x.P.root
            have hsite0 : q₀.1.site = some (vEnc z0) := by rw [hq₀_eq0]; rfl
            have ha'_eq : a' = D4.physical z0 := by
              unfold D4.tagOf at htag; rw [hq₀_phys, hsite0] at htag
              simp only [Option.map_some, Option.some.injEq] at htag
              rw [← htag, ConcreteC.vDec_vEnc]
            have ha_in : D4.physical z0 ∈ fn.1.tags := ha'_eq ▸ of_decide_eq_true hfn_p
            have hz_geom : (i_s ≤ fn.1.base ∧ fn.1.base ≤ j ∧ z0 = SCB25.bareVtx x.P w fn.1.base) ∨
                (i_s ≤ fn.1.base ∧ fn.1.base < j ∧
                  z0 ∈ SC.Cover.strSet x.P.GS (L.block.Dc - 1) (SCB25.bareVtx x.P w) fn.1.base (fn.1.base + 1)) := by
              rcases hface_geom with ⟨h1, h2, htg⟩ | ⟨h1, h2, htg⟩
              · rw [htg] at ha_in
                obtain ⟨z', hz', hpe⟩ := mem_image.mp ha_in
                exact Or.inl ⟨h1, h2, (congrArg Prod.fst hpe).symm.trans (mem_singleton.mp hz')⟩
              · rw [htg] at ha_in
                obtain ⟨z', hz', hpe⟩ := mem_image.mp ha_in
                exact Or.inr ⟨h1, h2, (show z' = z0 from congrArg Prod.fst hpe) ▸ hz'⟩
            exact ⟨hq₀_phys, hq₀_st, i_s, rest, fn.1.base, fn.2, z0, hsp_eq,
              hq_fields.2.2.1, hq_fields.2.2.2.1, hq_fields.2.2.2.2.1, hq_fields.2.2.2.2.2.1,
              hq_fields.2.2.2.2.2.2.1, hq_fields.2.2.2.2.2.2.2.1, hq_fields.2.2.2.2.2.2.2.2.1,
              hq_fields.2.2.2.2.2.2.2.2.2.1.trans (congrArg some hD'_info.1),
              hq_fields.2.2.2.2.2.2.2.2.2.2.1,
              hq_fields.2.2.2.2.2.2.2.2.2.2.2.trans (congrArg OutK.dstr hD'_info.1),
              hsite0, hz_geom⟩
      · rcases List.mem_singleton.mp hqb_arr with rfl
        rw [D4.demand, hqb_phys] at hd'; simp at hd'
    obtain ⟨hq₀_phys, hq₀_st, i_s, rest, k, n, z, hsp_eq, hqb_pos, hqb_slot, hqb_alt, hqb_legs,
      hqb_traj, hqb_site, hqb_nm, hqb_tgt, hqb_wit, hqb_out, hq₀_site, hz_geom⟩ := hq₀_land
    -- Unpack `q₀` via `atSlot_phys_static_iff`
    obtain ⟨path, hpath, alt, halt_ok, hq₀_eq⟩ := (atSlot_phys_static_iff L x w j s q₀).mp
      ⟨hq₀_at, hq₀_phys, hq₀_st⟩
    have hz_path : path.getLast?.getD x.P.root = z := by
      have : some (vEnc (path.getLast?.getD x.P.root)) = some (vEnc z) := by
        rw [← hq₀_site, hq₀_eq]; rfl
      have hdec_eq := congrArg (vDec x.P) (Option.some.inj this)
      simpa only [ConcreteC.vDec_vEnc] using hdec_eq
    have hq₀_clean : q₀ = D4.annotate j none { D4.vacant j s .phys with
        site := some (vEnc z), legs := [path.map vEnc], tag := some (Nat.pair 0 (vEnc z)),
        alt := alt, traj := (legEdges (path.map vEnc)).toFinset.card } := by
      rw [hq₀_eq, legsEdgeCount_phys_val, hz_path]
    -- Use `hfp` (`D4.filterPair`) to upgrade `k ≤ j` to `k < j`!
    have hk_lt : k < j := by
      have hsc := hfp q_back (by rw [hrows]; simp) (hqb_tgt.trans (congrArg some hItm.symm))
      rw [if_neg (by rw [hqb_phys]; decide)] at hsc
      unfold D4.scalarTest at hsc
      obtain ⟨k', n', hwit', hsh_c⟩ := hsc
      rw [hqb_wit, Option.some.injEq, Nat.pair_eq_pair] at hwit'
      rcases hwit' with ⟨rfl, rfl⟩
      rw [hqb_out] at hsh_c; dsimp only at hsh_c
      have hpos_j : q_back.1.pos = j := hqb_pos.trans (by rw [hq₀_clean]; rfl)
      rw [hpos_j] at hsh_c
      have hk_le : k ≤ j := by rcases hz_geom with ⟨_, h2, _⟩ | ⟨_, h2, _⟩ <;> omega
      rcases hsh_c with hlt | hgt
      · exact hlt
      · omega
    have hik : i_s ≤ k ∧ (z = SCB25.bareVtx x.P w k ∨
        z ∈ SC.Cover.strSet x.P.GS (L.block.Dc - 1) (SCB25.bareVtx x.P w) k (k + 1)) := by
      rcases hz_geom with ⟨h1, _, h3⟩ | ⟨h1, _, h3⟩
      · exact ⟨h1, Or.inl h3⟩
      · exact ⟨h1, Or.inr h3⟩
    have hI_emit : I = D4.emit L x w [] ⟨I.hist, D4.project (D4.skeleton p.R I.hist s) (front ++ [q_back])⟩ := by
      rw [← hGI, ← hGeq, hqs_eq, ← hFeq]; rfl
    refine ⟨b, v, j, front, q₀, q_back, path, alt, i_s, rest, k, n, z,
      hbs, hhist, hbt, hvst, hterm_I, hpiv.1, hpiv.2.1, hItm, hsp_eq, hpw, hrows, hfa_front,
      hIts.symm ▸ hpath, halt_ok, hz_path, hIts.symm ▸ hq₀_clean,
      hqb_phys, hqb_st, hqb_pos.trans (by rw [hq₀_clean]; rfl),
      hqb_slot.trans (by rw [hq₀_clean, hIts]; rfl),
      hqb_alt.trans (by rw [hq₀_clean]; rfl),
      hqb_legs.trans (by rw [hq₀_clean]; rfl),
      by unfold D4.mainLeg; rw [hqb_legs, hq₀_clean]; rfl,
      hqb_traj.trans (by rw [hq₀_clean]; rfl),
      hqb_nm.trans (by rw [hq₀_clean]; rfl),
      hqb_out, hqb_wit, hik.1, hk_lt, hik.2, hIts.symm ▸ hI_emit,
      (by rw [hIts]; simpa only [hFrec] using hqb_arr), hqb_tgt⟩

/-- **Exact 1-pass structural decomposition of ANY Bucket 4a-static `FreeIso` placement** `[I]`
from `finals L p x ∅` satisfying `D4.filterPair L x w I.recd I.recd`. -/
theorem singleShortStatic_part_structure (hd : 2 ≤ d) (L : Plan d) (p : Par) (x : Instc d)
    (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (w : Word d x.t)
    {idx : P21.Path.Index d x.t} (hidx : idx ∈ P21.Path.indices L p x ∅)
    {I : Part d x.t} (hsp : [I] ∈ split L p x (P21.Path.replayAt L p x ∅ idx))
    (hdec : [I] ∈ D4.decorate L p x w [I.hist])
    (hfp : D4.filterPair L x w I.recd I.recd)
    (hss : isShortStaticPart L p x I) :
    FreeIso L p x idx I ∧
    ∃ (b : D4.Block d) (v : WWord d) (j : ℕ) (front : List (D4.Inc d)) (q₀ q_back : D4.Inc d)
      (path : List x.V) (alt : Option (ℕ × Bool)) (i_s : ℕ) (rest : List ℕ) (k n : ℕ) (z : x.V),
      [b] ∈ D4.group L.block.g (P21.Path.replayAt L p x ∅ idx)
        (P21.Path.replayAt L p x ∅ idx).work [] ∧
      I.hist = D4.restrictTo L.block.g p.R (P21.Path.replayAt L p x ∅ idx) b ∧
      b.terminal = .wd v ∧ v.st = .CD j ∧ D4.terminal I.hist = .wd v ∧
      0 < j ∧ j < x.t ∧ I.recd.base.tmark = j ∧
      I.recd.base.strPiv = i_s :: rest ∧
      (I.recd.base.strPiv ++ [j]).Pairwise (· < ·) ∧
      D4.rows I.recd = front ++ [q_back] ∧
      List.Forall₂ (fun q ij => ∃ hi : ij.1 < x.t,
          q = D4.annotate ij.1 none (D4.vacant ij.1 (slotL (letterAt w ⟨ij.1, hi⟩)) .stop))
        front (I.recd.base.strPiv.zip (I.recd.base.strPiv.tail ++ [j])) ∧
      path ∈ D4.arms x w j I.recd.base.tslot false ∧
      (alt = none ∨ ∃ h_alt bp, 1 ≤ h_alt ∧ j + h_alt ≤ x.t ∧ alt = some (h_alt, bp)) ∧
      path.getLast?.getD x.P.root = z ∧
      q₀ = D4.annotate j none { D4.vacant j I.recd.base.tslot .phys with
        site := some (vEnc z), legs := [path.map vEnc], tag := some (Nat.pair 0 (vEnc z)),
        alt := alt, traj := (legEdges (path.map vEnc)).toFinset.card } ∧
      q_back.1.ch = .phys ∧ q_back.1.term = .static ∧ q_back.1.pos = j ∧
      q_back.1.slot = some I.recd.base.tslot.val ∧ q_back.1.alt = alt ∧
      q_back.1.legs = [path.map vEnc] ∧ D4.mainLeg q_back.1 = path.map vEnc ∧
      q_back.1.traj = (legEdges (path.map vEnc)).toFinset.card ∧
      q_back.2.nm = none ∧ q_back.2.out = .dstr j ∧
      q_back.1.wit = some (Nat.pair k n) ∧
      i_s ≤ k ∧ k < j ∧
      (z = SCB25.bareVtx x.P w k ∨
        z ∈ SC.Cover.strSet x.P.GS (L.block.Dc - 1) (SCB25.bareVtx x.P w) k (k + 1)) ∧
      I = D4.emit L x w [] ⟨I.hist, D4.project (D4.skeleton p.R I.hist I.recd.base.tslot)
        (front ++ [q_back])⟩ ∧
      q_back ∈ D4.arrows x w
        (D4.declarations L x w I.hist (D4.project (D4.skeleton p.R I.hist I.recd.base.tslot)
          (front ++ [q₀]))) (front ++ [q₀]) q₀ := by
  obtain ⟨hF, b, v, j, front, q₀, q_back, path, alt, i_s, rest, k, n, z,
    hbs, hhist, hbt, hvst, hterm_I, hj, hjt, htm, hstrp, hpw, hrows, hfa_front,
    hpath, halt_ok, hz, hq₀, hqb_phys, hqb_st, hqb_pos, hqb_slot, hqb_alt,
    hqb_legs, hqb_leg, hqb_traj, hqb_nm, hqb_out, hqb_wit, hisk, hkj, hzg, hIeq, ha, _⟩ :=
    singleShortStatic_part_structure_with_tgt hd L p x hr hg w hidx hsp hdec hfp hss
  exact ⟨hF, b, v, j, front, q₀, q_back, path, alt, i_s, rest, k, n, z,
    hbs, hhist, hbt, hvst, hterm_I, hj, hjt, htm, hstrp, hpw, hrows, hfa_front,
    hpath, halt_ok, hz, hq₀, hqb_phys, hqb_st, hqb_pos, hqb_slot, hqb_alt,
    hqb_legs, hqb_leg, hqb_traj, hqb_nm, hqb_out, hqb_wit, hisk, hkj, hzg, hIeq, ha⟩

/-- **Fixed-`(idx, tslot, mainLeg, alt)` uniqueness on Bucket 4a-static**:
two `isShortStaticPart` placements at the same `(idx, tslot, mainLeg, alt)` are IDENTICAL. -/
theorem singleShortStatic_unique_of_idx_slot_path_alt (hd : 2 ≤ d) (L : Plan d) (p : Par)
    (x : Instc d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (w : Word d x.t)
    {idx : P21.Path.Index d x.t} (hidx : idx ∈ P21.Path.indices L p x ∅)
    {I₁ I₂ : Part d x.t}
    (hsp₁ : [I₁] ∈ split L p x (P21.Path.replayAt L p x ∅ idx))
    (hsp₂ : [I₂] ∈ split L p x (P21.Path.replayAt L p x ∅ idx))
    (hdec₁ : [I₁] ∈ D4.decorate L p x w [I₁.hist])
    (hdec₂ : [I₂] ∈ D4.decorate L p x w [I₂.hist])
    (hfp₁ : D4.filterPair L x w I₁.recd I₁.recd)
    (hfp₂ : D4.filterPair L x w I₂.recd I₂.recd)
    (hss₁ : isShortStaticPart L p x I₁) (hss₂ : isShortStaticPart L p x I₂)
    (hs : I₁.recd.base.tslot = I₂.recd.base.tslot)
    (hleg : I₁.recd.base.rows.getLast?.map D4.mainLeg = I₂.recd.base.rows.getLast?.map D4.mainLeg)
    (halt : I₁.recd.base.rows.getLast?.map RowD.alt = I₂.recd.base.rows.getLast?.map RowD.alt) :
    I₁ = I₂ := by
  obtain ⟨hF₁, b₁, v₁, j₁, f₁, q₀₁, qb₁, path₁, alt₁, _, _, _, _, z₁,
    _, hhist₁, hbt₁, hvst₁, _, _, _, _, _, _, _, hfa₁, _, _, hz₁, hq₀₁, _, _, _, _,
    hqb₁_alt, _, hqb₁_leg, _, _, _, _, _, _, _, hI₁, hqb₁_arr⟩ :=
    singleShortStatic_part_structure hd L p x hr hg w hidx hsp₁ hdec₁ hfp₁ hss₁
  obtain ⟨hF₂, b₂, v₂, j₂, f₂, q₀₂, qb₂, path₂, alt₂, _, _, _, _, z₂,
    _, hhist₂, hbt₂, hvst₂, _, _, _, _, _, _, _, hfa₂, _, _, hz₂, hq₀₂, _, _, _, _,
    hqb₂_alt, _, hqb₂_leg, _, _, _, _, _, _, _, hI₂, hqb₂_arr⟩ :=
    singleShortStatic_part_structure hd L p x hr hg w hidx hsp₂ hdec₂ hfp₂ hss₂
  obtain ⟨B₁, w₁, _, _, hBt₁, hH₁, _, _, hW₁, _, _, _, _, _, _, _, _⟩ := free_one_part hd hr hg hF₁
  obtain ⟨B₂, w₂, _, _, hBt₂, hH₂, _, _, hW₂, _, _, _, _, _, _, _, _⟩ := free_one_part hd hr hg hF₂
  have hBv : B₁.stretch = B₂.stretch ∧ w₁ = w₂ := by
    have heq := hW₁.symm.trans hW₂
    exact ⟨List.append_inj_left' heq rfl, (List.cons.inj (List.append_inj_right' heq rfl)).1⟩
  have hB_eq : B₁ = B₂ := by
    cases B₁; cases B₂; simp only [D4.Block.mk.injEq] at hBv hBt₁ hBt₂ ⊢
    exact ⟨hBv.1, by rw [hBt₁, hBt₂, hBv.2]⟩
  have hhist_eq : I₁.hist = I₂.hist := by rw [hH₁, hH₂, hB_eq]
  have hv_eq : v₁ = v₂ := by
    have : D4.terminal I₁.hist = D4.terminal I₂.hist := congrArg D4.terminal hhist_eq
    rw [hhist₁, RiskD9.terminal_restrict, hbt₁, hhist₂, RiskD9.terminal_restrict, hbt₂] at this
    exact Item.wd.inj this
  subst hv_eq
  have hj_eq : j₁ = j₂ := by
    have : WSt.CD j₁ = WSt.CD j₂ := hvst₁.symm.trans hvst₂; cases this; rfl
  subst hj_eq
  have hsk_eq : D4.skeleton p.R I₁.hist I₁.recd.base.tslot =
      D4.skeleton p.R I₂.hist I₂.recd.base.tslot := by rw [hhist_eq, hs]
  have hstr_eq : I₁.recd.base.strPiv = I₂.recd.base.strPiv := by
    have h1 : I₁.recd.base.strPiv = (D4.skeleton p.R I₁.hist I₁.recd.base.tslot).strPiv := by
      conv_lhs => rw [hI₁]; simp [D4.emit, signed_nil_eq', D4.project]
    have h2 : I₂.recd.base.strPiv = (D4.skeleton p.R I₂.hist I₂.recd.base.tslot).strPiv := by
      conv_lhs => rw [hI₂]; simp [D4.emit, signed_nil_eq', D4.project]
    rw [h1, h2, hsk_eq]
  have hf_eq : f₁ = f₂ := by
    rw [hstr_eq] at hfa₁
    have huniq : ∀ {l₁ l₂ : List (D4.Inc d)} {zs : List D4.Span},
        List.Forall₂ (fun q ij => ∃ hi : ij.1 < x.t,
          q = D4.annotate ij.1 none (D4.vacant ij.1 (slotL (letterAt w ⟨ij.1, hi⟩)) .stop)) l₁ zs →
        List.Forall₂ (fun q ij => ∃ hi : ij.1 < x.t,
          q = D4.annotate ij.1 none (D4.vacant ij.1 (slotL (letterAt w ⟨ij.1, hi⟩)) .stop)) l₂ zs →
        l₁ = l₂ := by
      intro l₁ l₂ zs h1 h2
      induction h1 generalizing l₂ with
      | nil => cases h2; rfl
      | @cons q₁ ij qs₁ ijs hq₁ _ ih =>
        cases h2 with
        | @cons q₂ _ qs₂ _ hq₂ hrest =>
          obtain ⟨_, rfl⟩ := hq₁; obtain ⟨_, rfl⟩ := hq₂
          exact congrArg (List.cons _) (ih hrest)
    exact huniq hfa₁ hfa₂
  have hr1 : I₁.recd.base.rows = f₁.map Prod.fst ++ [qb₁.1] := by
    rw [hI₁, emit_nil_recd]; simp [D4.project]
  have hr2 : I₂.recd.base.rows = f₂.map Prod.fst ++ [qb₂.1] := by
    rw [hI₂, emit_nil_recd]; simp [D4.project]
  rw [hr1, hr2, List.getLast?_append_of_ne_nil _ (by simp),
    List.getLast?_append_of_ne_nil _ (by simp)] at hleg halt
  have hpath_enc : path₁.map vEnc = path₂.map vEnc := by
    have : D4.mainLeg qb₁.1 = D4.mainLeg qb₂.1 := by simpa using hleg
    rwa [hqb₁_leg, hqb₂_leg] at this
  have hpath_eq : path₁ = path₂ := by
    have := congrArg (List.map (vDec x.P)) hpath_enc
    simpa only [List.map_map, Function.comp_def, ConcreteC.vDec_vEnc, List.map_id'] using this
  have halt_eq : alt₁ = alt₂ := by
    have : qb₁.1.alt = qb₂.1.alt := by simpa using halt
    rwa [hqb₁_alt, hqb₂_alt] at this
  have hz_eq : z₁ = z₂ := hz₁.symm.trans (by rw [hpath_eq]; exact hz₂)
  have hq₀_eq : q₀₁ = q₀₂ := by rw [hq₀₁, hq₀₂, hs, hpath_eq, halt_eq, hz_eq]
  have hqb_eq : qb₁ = qb₂ := by
    rw [hhist_eq, hs, hf_eq, hq₀_eq] at hqb₁_arr
    have htm2 : (D4.skeleton p.R I₂.hist I₂.recd.base.tslot).tmark = j₁ := by
      have : I₂.recd.base.tmark = (D4.skeleton p.R I₂.hist I₂.recd.base.tslot).tmark := by
        conv_lhs => rw [hI₂]
        simp [D4.emit, signed_nil_eq', D4.project]
      rw [← this]
      have htm_i : I₂.recd.base.tmark = j₁ := by
        conv_lhs => rw [hI₂]
        simp [D4.emit, signed_nil_eq', D4.project, D4.skeleton, hhist₂,
          RiskD9.terminal_restrict, hbt₂, D4.mark, hvst₂, WSt.cdPiv]
      exact htm_i
    exact singleShortStatic_land_unique L p x w I₂.hist I₂.recd.base.tslot f₂ q₀₂
      (by rw [hq₀₂, htm2]; rfl) (by rw [hq₀₂]; rfl) hqb₁_arr hqb₂_arr
  rw [hI₁, hI₂, hhist_eq, hs, hf_eq, hqb_eq]

/-! ## 2. Bucket 4a-static cover volume, cost, footprint, and multiplier-stripped weight -/

set_option maxHeartbeats 6000000 in
/-- **Cover-factor exponential bound on any Bucket 4a-static placement** (`FreeIso` with
`r = path.length - 1`):
`‖D8.coverFactor L₀ p x w y I‖ ≤ a20C ε0 * exp ((D0.small / 2) * (pad.card + r + 2))`. -/
theorem singleShortStatic_cover_norm (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (hr : 1 ≤ p.R) (w : Word d x.t)
    (y : Ω (plan hd Q ε h) p x)
    {idx : P21.Path.Index d x.t} (hidx : idx ∈ P21.Path.indices (plan hd Q ε h) p x ∅)
    {I : Part d x.t} (hsp : [I] ∈ split (plan hd Q ε h) p x (P21.Path.replayAt (plan hd Q ε h) p x ∅ idx))
    (hdec : [I] ∈ D4.decorate (plan hd Q ε h) p x w [I.hist])
    (hfp : D4.filterPair (plan hd Q ε h) x w I.recd I.recd)
    (hss : isShortStaticPart (plan hd Q ε h) p x I)
    {r : ℕ} (hr_eq : (I.recd.base.rows.getLast?.map fun q => (D4.mainLeg q).length - 1) = some r) :
    let L₀ := plan hd Q ε h
    ‖D8.coverFactor L₀ p x w y I‖ ≤
      SCAn.A20.a20C (D6.Grid L₀ p x).ε0 *
        Real.exp ((D0.small hd ε / 2) * (((I.recd.base.pad L₀.block.toV1).card + r + 2 : ℕ) : ℝ)) := by
  classical
  dsimp only
  let L₀ := plan hd Q ε h
  have hg : 2 ≤ L₀.block.g := two_le_plan_g hd Q ε h
  obtain ⟨_, b, v, j, front, _, q_back, path, _, _, _, _, _, z,
    hbs, hhist, hbt, hvst, hterm_I, _, _, htm, _, _, hrows, hfa_front, _, _, _, _,
    hqb_phys, _, _, _, _, hqb_legs, hqb_leg, _, _, _, _, _, _, _, hIeq, _⟩ :=
    singleShortStatic_part_structure hd L₀ p x hr hg w hidx hsp hdec hfp hss
  set s := I.recd.base.tslot
  have hr_path : r = path.length - 1 := by
    have hrl : I.recd.base.rows = front.map Prod.fst ++ [q_back.1] := by
      rw [hIeq, emit_nil_recd]; simp [D4.project]
    rw [hrl, List.getLast?_append_of_ne_nil _ (by simp)] at hr_eq
    have h1 : (D4.mainLeg q_back.1).length - 1 = r := by simpa using hr_eq
    rw [hqb_leg, List.length_map] at h1
    exact h1.symm
  -- Build static `.fore` shadow `I_stat` for the stretch declaration volume via `P6.split_bounds`
  set qb_stat : D4.Inc d := D4.annotate j none (D4.vacant j s .fore)
  set F_stat : D4.Frame d x.t := ⟨I.hist, D4.project (D4.skeleton p.R I.hist s) (front ++ [qb_stat])⟩
  set I_stat : Part d x.t := D4.emit L₀ x w [] F_stat
  have hrec_s : I_stat.recd = F_stat.recd := emit_nil_recd L₀ x w F_stat
  have hrec_I : I.recd = D4.project (D4.skeleton p.R I.hist s) (front ++ [q_back]) := by
    conv_lhs => rw [hIeq]; exact emit_nil_recd L₀ x w _
  have hstat_impl : I_stat.recd.base.implicitShape = true := by
    have htk : I_stat.recd.base.tkind = .D := by
      rw [hrec_s]; simp [F_stat, D4.project, D4.skeleton, hterm_I, D4.kind, kindOf, hvst]
    have hdec0 : I_stat.recd.base.dec = 0 := by
      rw [hrec_s]; simp [F_stat, D4.project, D4.skeleton, D4.added, hterm_I]
    have haux0 : I_stat.recd.base.aux = 0 := by
      rw [hrec_s]
      change (((front ++ [qb_stat]).map Prod.fst).map D4.auxGrade).sum = 0
      rw [List.sum_eq_zero_iff]
      intro n hn
      obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hn
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr'
      rcases List.mem_append.mp hq with hqf | hqb
      · obtain ⟨_, _, _, rfl⟩ := forall2_mem_left'' hfa_front hqf; rfl
      · rcases List.mem_singleton.mp hqb with rfl; rfl
    have hall : I_stat.recd.base.rows.all RowD.isStatic = true := by
      rw [hrec_s, List.all_eq_true]
      intro r' hr'
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr'
      rcases List.mem_append.mp hq with hqf | hqb
      · obtain ⟨_, _, _, rfl⟩ := forall2_mem_left'' hfa_front hqf; rfl
      · rcases List.mem_singleton.mp hqb with rfl; rfl
    unfold IRec.implicitShape; simp [htk, hall, hdec0, haux0]
  have hstat_split : [I_stat] ∈ split L₀ p x (P21.Path.replayAt L₀ p x ∅ idx) := by
    have hdec_s : [I_stat] ∈ D4.decorate L₀ p x w [I.hist] := by
      refine (decorate_single_optFore_iff L₀ p x w I.hist I_stat ?_).mpr ⟨F_stat, ?_, rfl⟩
      · intro q hq
        have hrows_s : D4.rows I_stat.recd = front ++ [qb_stat] := hrec_s ▸ rows_project_eq'
        rw [hrows_s] at hq
        rcases List.mem_append.mp hq with hqf | hqb
        · obtain ⟨_, _, _, rfl⟩ := forall2_mem_left'' hfa_front hqf
          exact ⟨rfl, rfl, Or.inr ⟨rfl, rfl⟩⟩
        · rcases List.mem_singleton.mp hqb with rfl
          exact ⟨rfl, rfl, Or.inl ⟨rfl, Or.inl rfl⟩⟩
      · unfold D4.frames
        refine List.mem_flatMap.mpr ⟨s, ?_, List.mem_flatMap.mpr ⟨front, ?_, List.mem_map.mpr ⟨[qb_stat], ?_, rfl⟩⟩⟩
        · unfold D4.slots
          have : D4.kind (D4.terminal I.hist) = .D := by simp [hterm_I, D4.kind, kindOf, hvst]
          rw [if_pos this]; exact List.mem_finRange s
        · rw [mem_product_iff_forall₂']
          unfold D4.stopMenus; rw [List.forall₂_map_right_iff]
          have hsk_sp : (D4.skeleton p.R I.hist s).strPiv = I.recd.base.strPiv := by rw [hrec_I]; rfl
          have hsk_tm : (D4.skeleton p.R I.hist s).tmark = j := by rw [← htm, hrec_I]; rfl
          rw [hsk_sp, hsk_tm]
          exact hfa_front.imp fun q ij ⟨hi, hq⟩ => ((stopped_mem_optFore_iff L₀ x w hi q).mpr hq).1
        · unfold D4.terminalRows; rw [hterm_I]; dsimp only; rw [hvst]
          exact List.mem_map.mpr ⟨qb_stat, ((atSlot_mem_optFore_iff L₀ x w j s qb_stat).mpr (Or.inl rfl)).1, rfl⟩
    have hlay_s : P21.Occurrence.Layout L₀ p (P21.Path.replayAt L₀ p x ∅ idx) [b] [I_stat] := by
      unfold P21.Occurrence.Layout; simp [I_stat, F_stat, D4.emit, hhist]
    exact P21.Occurrence.split_of_nonempty (fun n hn => by simp at hn) ⟨idx, hidx, hbs⟩ hlay_s
      (by simp) (Finset.mem_biUnion.mpr ⟨w, Finset.mem_univ w,
        List.mem_toFinset.mpr (by simpa [List.map_singleton, show I_stat.hist = I.hist from rfl] using hdec_s)⟩)
  have hpad_eq : I_stat.recd.base.pad L₀.block.toV1 = I.recd.base.pad L₀.block.toV1 := by
    rw [hrec_s, hrec_I]; simp only [F_stat, D4.project, IRec.pad, IRec.first, IRec.last]
  have ha_inv := (P23.sentinel_valid L₀ p x (n := rounds L₀ p x ∅) hr hg
    (P12.altCodex.final_at hidx)).1
  have hstat_vol := (P6.split_bounds hd Q ε h p x w I_stat ha_inv hstat_split hstat_impl).1
  rw [hpad_eq] at hstat_vol
  -- Bound `Outer.demands L₀ x w I ≤ 1`
  have hdem_le : Outer.demands L₀ x w I ≤ 1 := by
    rw [Outer.service, hterm_I]
    have hrl : I.recd.base.rows = front.map Prod.fst ++ [q_back.1] := by
      rw [hIeq, emit_nil_recd]; simp [D4.project]
    rw [hrl, List.filterMap_append]
    have hfnil : (front.map Prod.fst).filterMap (D4.tagOf x) = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro r' hr'
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr'
      obtain ⟨_, _, _, rfl⟩ := forall2_mem_left'' hfa_front hq
      rfl
    rw [hfnil, List.nil_append]
    exact (List.toFinset_card_le _).trans ((List.length_filterMap_le _ _).trans (by simp))
  -- Bound `Outer.volume L₀ x w I ≤ L₀.Ctag * (pad.card + r + 2)`
  have hvol_le : (Outer.volume L₀ x w I : ℝ) ≤
      L₀.Ctag * (((I.recd.base.pad L₀.block.toV1).card + r + 2 : ℕ) : ℝ) := by
    -- Split `declarations L₀ x w I.hist I.recd` into stretch + terminal
    have hstr_card_le : ∀ D_str ∈ (match I.recd.base.strPiv with
        | [] => []
        | i :: _ => [(⟨I.recd.base.tmark, Nat.pair I.recd.base.tmark 0,
            decide (I.recd.base.tkind = OKind.wall), true, [0, i, I.recd.base.tmark],
            D4.stretchFaces L₀ x w ((firstOfWord I.recd.rx I.recd.base.tmark).map (RowX.rid))
              i I.recd.base.tmark,
            ∅⟩ : D4.Declaration x.V)]),
        (D_str.tags.2.card : ℝ) ≤ L₀.Ctag * ((I.recd.base.pad L₀.block.toV1).card : ℝ) := by
      intro D_str hD_str
      cases hsp' : I.recd.base.strPiv with
      | nil => rw [hsp'] at hD_str; cases hD_str
      | cons i rest =>
        rw [hsp'] at hD_str
        rcases List.mem_singleton.mp hD_str with rfl
        -- The stretch declaration of `I_stat` has the EXACT SAME `tags.2`!
        have hsp_s : I_stat.recd.base.strPiv = i :: rest := by rw [hrec_s, ← hsp', hrec_I]; rfl
        have htm_s : I_stat.recd.base.tmark = I.recd.base.tmark := by rw [hrec_s, hrec_I]; rfl
        have hfaces_tags : ∀ rcv₁ rcv₂,
            ((D4.stretchFaces L₀ x w rcv₁ i I.recd.base.tmark).map (·.tags)) =
              ((D4.stretchFaces L₀ x w rcv₂ i I.recd.base.tmark).map (·.tags)) := fun rcv₁ rcv₂ => by
          unfold D4.stretchFaces
          simp only [List.map_append, List.map_map, Function.comp_def]
        have hwhole_eq : (⟨I.recd.base.tmark, Nat.pair I.recd.base.tmark 0,
            decide (I.recd.base.tkind = OKind.wall), true, [0, i, I.recd.base.tmark],
            D4.stretchFaces L₀ x w ((firstOfWord I.recd.rx I.recd.base.tmark).map (RowX.rid))
              i I.recd.base.tmark,
            ∅⟩ : D4.Declaration x.V).tags.2 =
          (⟨I_stat.recd.base.tmark, Nat.pair I_stat.recd.base.tmark 0,
            decide (I_stat.recd.base.tkind = OKind.wall), true, [0, i, I_stat.recd.base.tmark],
            D4.stretchFaces L₀ x w ((firstOfWord I_stat.recd.rx I_stat.recd.base.tmark).map (RowX.rid))
              i I_stat.recd.base.tmark,
            ∅⟩ : D4.Declaration x.V).tags.2 := by
          unfold D4.Declaration.tags D4.Declaration.whole
          rw [htm_s]
          simp only [hfaces_tags ((firstOfWord I.recd.rx I.recd.base.tmark).map RowX.rid)
            ((firstOfWord I_stat.recd.rx I.recd.base.tmark).map RowX.rid)]
        have hle_stat : (⟨I_stat.recd.base.tmark, Nat.pair I_stat.recd.base.tmark 0,
            decide (I_stat.recd.base.tkind = OKind.wall), true, [0, i, I_stat.recd.base.tmark],
            D4.stretchFaces L₀ x w ((firstOfWord I_stat.recd.rx I_stat.recd.base.tmark).map (RowX.rid))
              i I_stat.recd.base.tmark,
            ∅⟩ : D4.Declaration x.V).tags.2.card ≤
            ((tags L₀ x w I_stat).map fun e => e.2.card).sum := by
          unfold tags D4.tagSets D4.declarations
          have hhi_s : I_stat.hist = I.hist := rfl
          rw [hhi_s, hterm_I, hsp_s]
          simp only [List.cons_append, List.nil_append, List.map_cons, List.sum_cons]
          exact Nat.le_add_right _ _
        rw [hwhole_eq]
        refine (Nat.cast_le.mpr hle_stat).trans ?_
        simpa only [L₀, Nat.cast_list_sum, List.map_map, Function.comp_def] using hstat_vol
    -- Bound terminal declaration of `I`: `term_decl.tags.2.card ≤ (r + 2) * L₀.Ctag`
    have hterm_card_le :
        ((⟨I.recd.base.tmark, Nat.pair I.recd.base.tmark 1,
          decide (I.recd.base.tkind = OKind.wall), false, [1, v.s, v.e],
          D4.terminalFaces L₀ x w I.recd,
          (I.recd.base.rows.filterMap (D4.tagOf x)).toFinset⟩ : D4.Declaration x.V).tags.2.card : ℝ) ≤
        L₀.Ctag * ((r + 2 : ℕ) : ℝ) := by
      have htf_eq : D4.terminalFaces L₀ x w I.recd = D4.rowFaces L₀ x w q_back := by
        unfold D4.terminalFaces
        rw [hss.1.1, List.append_nil, hrows, List.flatMap_append, List.flatMap_singleton]
        have hfnil : front.flatMap (D4.rowFaces L₀ x w) = [] := by
          rw [List.flatMap_eq_nil_iff]
          intro q hq
          obtain ⟨_, _, _, rfl⟩ := forall2_mem_left'' hfa_front hq; rfl
        rw [hfnil, List.nil_append]
      have hrf_len : (D4.rowFaces L₀ x w q_back).length ≤ r + 2 := by
        unfold D4.rowFaces
        dsimp only
        rw [hqb_phys, hqb_legs]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append,
          List.length_map, List.length_range', List.length_map]
        have hopt_le : ((D4.tagOf x q_back.1).map fun a =>
            (⟨{a}, q_back.1.pos, false, false, some q_back.2.rid,
              ([path.map vEnc]).head?.getD [vEnc (SCB25.bareVtx x.P w q_back.1.pos)]⟩ : D4.Face x.V)).toList.length ≤ 1 := by
          cases D4.tagOf x q_back.1 <;> simp
        omega
      have hrf_each : ∀ f ∈ D4.rowFaces L₀ x w q_back,
          f.tags.card ≤ 3 * (d + 2) * d ^ L₀.block.Dc * (D0.roles d + 1) := by
        intro f hf
        unfold D4.rowFaces at hf; dsimp only at hf
        rw [hqb_phys, hqb_legs] at hf
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append,
          List.mem_map, List.mem_range'_1] at hf
        have hd1 : 1 ≤ d := by omega
        have hcap_le : 3 * d ^ (L₀.block.Dc - 1) ≤ 3 * (d + 2) * d ^ L₀.block.Dc * (D0.roles d + 1) := by
          have h1 : d ^ (L₀.block.Dc - 1) ≤ d ^ L₀.block.Dc :=
            Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)
          have h2 : 3 * d ^ (L₀.block.Dc - 1) ≤ 3 * (d + 2) * d ^ L₀.block.Dc := by
            calc 3 * d ^ (L₀.block.Dc - 1) ≤ 3 * d ^ L₀.block.Dc := Nat.mul_le_mul_left 3 h1
              _ ≤ 3 * (d + 2) * d ^ L₀.block.Dc := by
                rw [mul_assoc]; exact Nat.mul_le_mul_left 3 (Nat.le_mul_of_pos_left _ (by omega))
          exact h2.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
        rcases hf with ⟨k', _, rfl⟩ | h2
        · refine Finset.card_image_le.trans ?_
          simp only [SC.Cover.declBalls, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
            singleton_biUnion]
          exact (SCArms.N.geo_cnt_ball_card hd (fun u => x.P.GS_degree_le u) _ (L₀.block.Dc - 1)).trans hcap_le
        · cases htg : D4.tagOf x q_back.1 with
          | none => simp [htg] at h2
          | some a =>
            simp only [htg, Option.map_some, Option.toList_some, List.mem_singleton] at h2
            subst h2
            rw [card_singleton]
            have hd0 : 0 < d := by omega
            exact (show 1 ≤ 3 * d ^ (L₀.block.Dc - 1) from Nat.one_le_iff_ne_zero.mpr (by positivity)).trans hcap_le
      have hcard_nat : (⟨I.recd.base.tmark, Nat.pair I.recd.base.tmark 1,
          decide (I.recd.base.tkind = OKind.wall), false, [1, v.s, v.e],
          D4.terminalFaces L₀ x w I.recd,
          (I.recd.base.rows.filterMap (D4.tagOf x)).toFinset⟩ : D4.Declaration x.V).tags.2.card ≤
          (r + 2) * (3 * (d + 2) * d ^ L₀.block.Dc * (D0.roles d + 1)) := by
        refine (card_le_card sdiff_subset).trans ?_
        unfold D4.Declaration.whole
        rw [htf_eq]
        refine (card_biUnion_le_card_mul _ _ (3 * (d + 2) * d ^ L₀.block.Dc * (D0.roles d + 1)) ?_).trans
          (Nat.mul_le_mul_right _ ?_)
        · intro S hS
          obtain ⟨f, hm, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hS)
          exact hrf_each f hm
        · exact (List.toFinset_card_le _).trans (by rw [List.length_map]; exact hrf_len)
      have hCtag_eq : ((3 * (d + 2) * d ^ L₀.block.Dc * (D0.roles d + 1) : ℕ) : ℝ) = L₀.Ctag := by
        change ((3 * (d + 2) * d ^ D0.disp d (D0.small hd ε) * (D0.roles d + 1) : ℕ) : ℝ) =
          D0.tagPrice d (D0.small hd ε)
        unfold D0.tagPrice; push_cast; ring
      have hcr := Nat.cast_le (α := ℝ) |>.mpr hcard_nat
      rw [Nat.cast_mul, hCtag_eq, mul_comm] at hcr
      exact hcr
    unfold Outer.volume tags D4.tagSets D4.declarations
    dsimp only
    rw [hterm_I, List.map_append, List.map_append, List.sum_append, Nat.cast_add]
    have hfront_sum : (((match I.recd.base.strPiv with
        | [] => []
        | i :: _ => [(⟨I.recd.base.tmark, Nat.pair I.recd.base.tmark 0,
            decide (I.recd.base.tkind = OKind.wall), true, [0, i, I.recd.base.tmark],
            D4.stretchFaces L₀ x w ((firstOfWord I.recd.rx I.recd.base.tmark).map (RowX.rid))
              i I.recd.base.tmark,
            ∅⟩ : D4.Declaration x.V)]).map D4.Declaration.tags).map fun e : Finset (Key x.V) × Finset (Key x.V) => e.2.card).sum ≤
        L₀.Ctag * ((I.recd.base.pad L₀.block.toV1).card : ℝ) := by
      cases hsp' : I.recd.base.strPiv with
      | nil =>
        simp only [List.map_nil, List.sum_nil, Nat.cast_zero]
        exact mul_nonneg (D0.tagPrice_pos hd _).le (Nat.cast_nonneg _)
      | cons i rest =>
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        exact hstr_card_le _ (by rw [hsp']; exact List.mem_cons_self)
    have hback_sum : ((((((⟨I.recd.base.tmark, Nat.pair I.recd.base.tmark 1,
        decide (I.recd.base.tkind = OKind.wall), false, [1, v.s, v.e],
        D4.terminalFaces L₀ x w I.recd,
        (I.recd.base.rows.filterMap (D4.tagOf x)).toFinset⟩ : D4.Declaration x.V) :: []).map
        D4.Declaration.tags).map fun e => e.2.card).sum : ℕ) : ℝ) ≤ L₀.Ctag * ((r + 2 : ℕ) : ℝ) := by
      simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] using hterm_card_le
    calc _ ≤ L₀.Ctag * ((I.recd.base.pad L₀.block.toV1).card : ℝ) + L₀.Ctag * ((r + 2 : ℕ) : ℝ) :=
          add_le_add hfront_sum hback_sum
      _ = L₀.Ctag * (((I.recd.base.pad L₀.block.toV1).card + r + 2 : ℕ) : ℝ) := by push_cast; ring
  have hε0_pos := Outer.eps_pos hd Q ε h p x
  have hcov := Outer.cover L₀ p x w hε0_pos y I
  have ha20_ge : 1 ≤ SCAn.A20.a20C (D6.Grid L₀ p x).ε0 := SCAn.A20.one_le_a20C hε0_pos
  have ha20_pow : (SCAn.A20.a20C (D6.Grid L₀ p x).ε0) ^ Outer.demands L₀ x w I ≤
      SCAn.A20.a20C (D6.Grid L₀ p x).ε0 := by
    calc _ ≤ (SCAn.A20.a20C (D6.Grid L₀ p x).ε0) ^ 1 := pow_le_pow_right₀ ha20_ge hdem_le
      _ = _ := pow_one _
  have hCtag : 0 < L₀.Ctag := D0.tagPrice_pos hd _
  have hε0_eq : (D6.Grid L₀ p x).ε0 = D0.small hd ε / (2 * L₀.Ctag) := rfl
  have hexp_le : Real.exp ((D6.Grid L₀ p x).ε0 * (Outer.volume L₀ x w I : ℝ)) ≤
      Real.exp ((D0.small hd ε / 2) * (((I.recd.base.pad L₀.block.toV1).card + r + 2 : ℕ) : ℝ)) := by
    refine Real.exp_le_exp.mpr ?_
    rw [hε0_eq]
    calc (D0.small hd ε / (2 * L₀.Ctag)) * (Outer.volume L₀ x w I : ℝ)
        ≤ (D0.small hd ε / (2 * L₀.Ctag)) *
            (L₀.Ctag * (((I.recd.base.pad L₀.block.toV1).card + r + 2 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hvol_le (div_nonneg (D0.small_pos hd h).le (by positivity))
      _ = (D0.small hd ε / 2) * (((I.recd.base.pad L₀.block.toV1).card + r + 2 : ℕ) : ℝ) := by
          generalize (((I.recd.base.pad L₀.block.toV1).card + r + 2 : ℕ) : ℝ) = B
          suffices ∀ a b c : ℝ, 0 < c → a / (2 * c) * (c * b) = a / 2 * b from
            this _ _ _ hCtag
          intro a b c hc
          field_simp
  exact hcov.trans (mul_le_mul ha20_pow hexp_le (Real.exp_pos _).le (zero_le_one.trans ha20_ge))

/-- **Exact `I.cost` bound for any Bucket 4a-static `FreeIso` placement**:
`I.cost ≤ 2 * k + l + padB + r + (if h_alt = 0 then 0 else 1 + h_alt)`. -/
theorem singleShortStatic_cost_le (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (hr : 1 ≤ p.R) (ht : (plan hd Q ε h).block.g + 1 < x.t)
    (w : Word d x.t)
    {idx : P21.Path.Index d x.t} (hidx : idx ∈ P21.Path.indices (plan hd Q ε h) p x ∅)
    {I : Part d x.t} (hsp : [I] ∈ split (plan hd Q ε h) p x (P21.Path.replayAt (plan hd Q ε h) p x ∅ idx))
    (hdec : [I] ∈ D4.decorate (plan hd Q ε h) p x w [I.hist])
    (hfp : D4.filterPair (plan hd Q ε h) x w I.recd I.recd)
    (hss : isShortStaticPart (plan hd Q ε h) p x I)
    {z : Profile d} (hfit : P12.FitsProfile I z)
    {r h_alt : ℕ}
    (hr_eq : (I.recd.base.rows.getLast?.map fun q => (D4.mainLeg q).length - 1) = some r)
    (hh_eq : (I.recd.base.rows.getLast?.map fun q => (q.alt.map Prod.fst).getD 0) = some h_alt) :
    let L₀ := plan hd Q ε h
    let k := I.recd.base.kDeg
    let l := I.recd.base.lCont
    let G := I.recd.base.Gst
    let padB := G + (D0.span d (D0.small hd ε) + 2 * L₀.block.g + 4) * k + l + (L₀.block.g + 1)
    I.cost ≤ 2 * k + l + padB + r + 1 + h_alt := by
  dsimp only
  let L₀ := plan hd Q ε h
  have hg : 2 ≤ L₀.block.g := two_le_plan_g hd Q ε h
  obtain ⟨hF, _, _, _, front, _, q_back, path, alt, _, _, _, _, _,
    _, _, _, _, hterm_I, _, _, _, _, _, _, hfa_front, _, halt_ok, _, _,
    hqb_phys, hqb_st, _, _, hqb_alt, _, hqb_leg, hqb_traj, _, _, _, _, _, _, hIeq, _⟩ :=
    singleShortStatic_part_structure hd L₀ p x hr hg w hidx hsp hdec hfp hss
  have hIint : I.intrinsic = I.hist.src.degree p.R := by rw [hIeq, emit_nil_intrinsic]; rfl
  have hdeg_tot := (free_bounds hd Q ε h p x hr ht hF hfit rfl hIint).2.2.2.2.2
  have hpad_le := free_pad_card_le hd Q ε h p x hr hF
  have hcost_eq : I.cost = I.recd.base.cost L₀.block.toV1 := by rw [hIeq, emit_nil_cost, emit_nil_recd]
  have hudeg_eq : I.recd.base.udeg = I.intrinsic := by rw [hIeq, emit_nil_intrinsic, emit_nil_recd]
  have hdec0 : I.recd.base.dec = 0 := by
    rw [hIeq, emit_nil_recd]; simp [D4.project, D4.skeleton, D4.added, hterm_I]
  have hnw : I.recd.base.tkind ≠ .wall := by rw [hss.1.1]; decide
  have hrows_list : I.recd.base.rows = front.map Prod.fst ++ [q_back.1] := by
    rw [hIeq, emit_nil_recd]; simp [D4.project]
  have hlen_rows : I.recd.base.rows.length ≤ I.recd.base.kDeg := by
    have hr_len : I.recd.base.rows.length = front.length + 1 := by rw [hrows_list]; simp
    have hfl : front.length = I.recd.base.strPiv.length := by
      have := hfa_front.length_eq; rw [List.length_zip] at this
      cases hs : I.recd.base.strPiv with
      | nil => simp [hs] at this; exact congrArg List.length this
      | cons _ _ => simp [hs] at this; exact this
    obtain ⟨B, v0, ha, _, _, _, _, _, hw_all, hterm₀, hstr₀, hpiv, _, _, _, _, _⟩ :=
      free_one_part hd hr hg hF
    have hsp_len : I.recd.base.strPiv.length = B.stretch.length := by rw [hpiv, List.length_map]
    have hdeg_ge : B.stretch.length + 1 ≤ I.recd.base.kDeg := by
      have hk1 : ∀ u ∈ B.stretch ++ [v0], 1 ≤ u.deg := by
        obtain ⟨hm, hreach⟩ := P23.sentinel_reach L₀ p x (n := rounds L₀ p x ∅) ha
        have hP : ∀ i ∈ insert 0 (insert x.t (∅ : Finset ℕ)), i ≤ x.t := by simp
        have hn : L₀.block.g + 2 ≤ L₀.block.c1WL := by change L₀.block.g + 2 ≤ 4 * (d + 1) + L₀.block.g; omega
        have hinit := P21.initial_span hm hr (le_trans (by decide : 1 ≤ 2) hg) hP
          (mem_insert_self ..) (mem_insert_of_mem (mem_insert_self ..)) hn
        obtain ⟨he, _, _, _⟩ := P21.split_segment hsp List.mem_cons_self hnw
        have hcb := (lemmaC_bound hinit hg (P21.final_of_reach hinit hg hreach he)).1
        exact fun u hu => (hcb u (hw_all.symm ▸ hu)).2
      rw [IRec.kDeg, hstr₀, hterm₀, List.map_map]
      have hsum_ge : ∀ ls : List (WWord d), (∀ u ∈ ls, 1 ≤ u.deg) → ls.length ≤ (ls.map fun u => u.deg).sum := by
        intro ls hls
        induction ls with
        | nil => simp
        | cons u ls ih =>
          simp only [List.length_cons, List.map_cons, List.sum_cons]
          have := hls u List.mem_cons_self
          have := ih (fun w hw => hls w (List.mem_cons_of_mem _ hw))
          omega
      have hv01 := hk1 v0 (by simp)
      have hst_ge := hsum_ge B.stretch (fun u hu => hk1 u (List.mem_append_left _ hu))
      change B.stretch.length + 1 ≤ (B.stretch.map fun u => u.deg).sum + v0.deg
      omega
    omega
  rw [hrows_list, List.getLast?_append_of_ne_nil _ (by simp)] at hr_eq hh_eq
  have hr_val : path.length - 1 = r := by
    have : (D4.mainLeg q_back.1).length - 1 = r := by simpa using hr_eq
    rwa [hqb_leg, List.length_map] at this
  have hh_val : (alt.map Prod.fst).getD 0 = h_alt := by
    have : (q_back.1.alt.map Prod.fst).getD 0 = h_alt := by simpa using hh_eq
    rwa [hqb_alt] at this
  have hkappa_le : (I.recd.base.rows.map RowD.kappa).sum ≤ r + 1 + h_alt := by
    rw [hrows_list, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have hfz : ((front.map Prod.fst).map RowD.kappa).sum = 0 := by
      rw [List.sum_eq_zero_iff]
      intro n hn
      obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hn
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr'
      obtain ⟨_, _, _, rfl⟩ := forall2_mem_left'' hfa_front hq; rfl
    rw [hfz, zero_add]
    unfold RowD.kappa
    have htr_le : q_back.1.traj ≤ r := by
      rw [hqb_traj, ← hr_val]
      exact (legEdges_toFinset_card_le (path.map vEnc)).trans (by rw [List.length_map])
    rw [hqb_st, hqb_alt]
    cases halt : alt with
    | none => simp [halt] at hh_val ⊢; omega
    | some p' =>
      simp only [halt, Option.map_some, Option.getD_some] at hh_val ⊢
      omega
  rw [hcost_eq, IRec.cost, if_neg hnw, hdec0, hudeg_eq]
  change degTotal I.intrinsic + I.recd.base.lCont + (I.recd.base.pad L₀.block.toV1).card + 0 +
      I.recd.base.rows.length + (I.recd.base.rows.map RowD.kappa).sum ≤ _
  rw [hdeg_tot]
  subst L₀
  omega

/-- The inserted terminal and the self-target belong to the pad. Only the last
row contributes a nonempty window, with its complete length (including the '+' endpoint). -/
theorem singleShortStatic_site (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (hr : 1 ≤ p.R) (w : Word d x.t)
    {idx : P21.Path.Index d x.t} (hidx : idx ∈ P21.Path.indices (plan hd Q ε h) p x ∅)
    {I : Part d x.t} (hsp : [I] ∈ split (plan hd Q ε h) p x (P21.Path.replayAt (plan hd Q ε h) p x ∅ idx))
    (hdec : [I] ∈ D4.decorate (plan hd Q ε h) p x w [I.hist])
    (hfp : D4.filterPair (plan hd Q ε h) x w I.recd I.recd)
    (hss : isShortStaticPart (plan hd Q ε h) p x I)
    {h_alt : ℕ}
    (hh_eq : (I.recd.base.rows.getLast?.map fun q => (q.alt.map Prod.fst).getD 0) = some h_alt)
    {t : Fin (x.t + 1)} (ht : t ∈ Fibre.footprint (plan hd Q ε h) [I]) :
    t.val ∈ I.recd.base.pad (plan hd Q ε h).block.toV1 ∪
      Icc (I.recd.base.tmark + 1) (I.recd.base.tmark + h_alt) := by
  classical
  let L₀ := plan hd Q ε h
  have hg : 2 ≤ L₀.block.g := two_le_plan_g hd Q ε h
  obtain ⟨hF, _, _, j, front, _, q_back, _, alt, _, _, _, _, _,
    _, _, _, _, _, _, hjt, htm, _, _, _, hfa_front, _, _, _, _,
    _, _, hqb_pos, _, hqb_alt, _, _, _, _, _, _, _, _, _, hIeq, _, htgt⟩ :=
    singleShortStatic_part_structure_with_tgt hd L₀ p x hr hg w hidx hsp hdec hfp hss
  have hrows_list : I.recd.base.rows = front.map Prod.fst ++ [q_back.1] := by
    rw [hIeq, emit_nil_recd]; simp [D4.project]
  rw [hrows_list, List.getLast?_append_of_ne_nil _ (by simp)] at hh_eq
  have hh_val : (alt.map Prod.fst).getD 0 = h_alt := by
    have : (q_back.1.alt.map Prod.fst).getD 0 = h_alt := by simpa using hh_eq
    rwa [hqb_alt] at this
  obtain ⟨B, v, ha, _, _, _, _, _, hw, hterm, hstr, _, hmark, _, _, _, _⟩ :=
    free_one_part hd hr hg hF
  have hin := (P23.sentinel_valid L₀ p x (n := rounds L₀ p x ∅) hr hg ha).1
  have hfirst : I.recd.base.first ≤ v.s := by
    have hgap := P3.Barrier.all_gaps hin.gap hin.lohi
    have hgp : ∀ ys : List (Item d), ys.Pairwise (fun x₁ x₂ => x₁.hi + L₀.block.g < x₂.lo) →
        (SC.Phi.words ys).Pairwise (fun u₁ u₂ => u₁.e < u₂.s) := by
      intro ys hp
      induction ys with
      | nil => simp [SC.Phi.words]
      | cons y ys ih =>
        obtain ⟨hf, htl⟩ := List.pairwise_cons.mp hp
        cases y with
        | ob => exact ih htl
        | wd u0 =>
          refine List.pairwise_cons.mpr ⟨fun v' hv' => ?_, ih htl⟩
          obtain ⟨z', hz', hzu⟩ := List.mem_filterMap.mp hv'
          cases z' <;> simp at hzu
          subst hzu
          exact lt_of_le_of_lt (Nat.le_add_right ..) (hf _ hz')
    have hpw := hgp _ hgap
    have ho : ∀ u ∈ B.stretch ++ [v], u.s ≤ u.e := fun u hu =>
      hin.lohi _ (SC.Phi.N.lemmaN_mem_words.mp (hw.symm ▸ hu))
    rw [hw] at hpw
    rw [IRec.first, hstr, hterm]
    cases hb : B.stretch with
    | nil => exact le_rfl
    | cons u us =>
      rw [hb] at hpw ho
      exact (ho u (by simp)).trans ((List.pairwise_append.mp hpw).2.2 u (by simp) v (by simp)).le
  have hlast : I.recd.base.last = v.e := by rw [IRec.last, hterm]
  have hv : v ∈ SC.Phi.words (P21.Path.replayAt L₀ p x ∅ idx).work := by rw [hw]; simp
  have hvp : v.s ≤ P12.pivot v ∧ P12.pivot v ≤ v.e := by
    have hlo : v.s ≤ v.e := hin.lohi _ (SC.Phi.N.lemmaN_mem_words.mp hv)
    have hpos := (hin.pos v hv).2
    unfold WWord.StPos at hpos
    unfold P12.pivot
    cases hs : v.st <;> simp [hs, WSt.cdPiv] at hpos ⊢ <;> omega
  have hpad (u : ℕ) (hul : v.s ≤ u) (hur : u ≤ v.e) :
      u ∈ I.recd.base.pad (plan hd Q ε h).block.toV1 := by
    change u ∈ Icc (I.recd.base.first - 1) (I.recd.base.last + L₀.block.g - 1)
    exact mem_Icc.mpr (by omega)
  simp only [Fibre.footprint, List.map_singleton, List.foldr_cons, List.foldr_nil, union_empty,
    Fibre.sites, mem_insert, mem_filter, mem_univ, true_and] at ht
  rcases ht with rfl | ht
  · apply mem_union_left
    change min x.t I.recd.base.term.s ∈ _
    rw [hterm]
    rw [min_eq_right (by omega : v.s ≤ x.t)]
    exact hpad _ le_rfl (hvp.1.trans hvp.2)
  have hf : ∀ q ∈ front, q.1.suppWin = ∅ ∧ q.1.tgt = none := by
    intro q hq
    obtain ⟨_, _, _, rfl⟩ := forall2_mem_left'' hfa_front hq
    exact ⟨rfl,rfl⟩
  rcases mem_union.mp ht with h | h
  · rcases mem_union.mp h with h | h
    · exact mem_union_left _ h
    apply mem_union_right
    unfold IRec.wins at h
    rw [hrows_list, List.map_append, List.map_singleton, List.foldr_append, List.foldr_cons,
      List.foldr_nil, union_empty] at h
    have hfn : ∀ l : List RowD, (∀ r ∈ l, r.suppWin = ∅) →
        List.foldr (· ∪ ·) q_back.1.suppWin (l.map RowD.suppWin) = q_back.1.suppWin := by
      intro l hl
      induction l with
      | nil => rfl
      | cons r ls ih =>
        simp only [List.map_cons, List.foldr_cons, hl r List.mem_cons_self, empty_union]
        exact ih fun r' hr' => hl r' (List.mem_cons_of_mem _ hr')
    have hm : ∀ r ∈ front.map Prod.fst, r.suppWin = ∅ := by
      intro r hr
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
      exact (hf _ hq).1
    rw [hfn _ hm, RowD.suppWin, hqb_alt, hqb_pos] at h
    rw [htm, ← hh_val]
    cases alt with
    | none => exact False.elim ((notMem_empty _) h)
    | some p' => cases p'; exact h
  · apply mem_union_left
    unfold IRec.tgts at h
    rw [hrows_list, List.mem_toFinset, List.mem_filterMap] at h
    obtain ⟨r, hr, ht⟩ := h
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
      rw [(hf _ hq).2] at ht
      cases ht
    · rw [List.mem_singleton.mp hr, htgt] at ht
      rw [← Option.some.inj ht, ← htm, hmark]
      exact hpad _ hvp.1 hvp.2

/-- **Exact extended-footprint cardinality bound for any Bucket 4a-static `FreeIso` placement**:
`(footprint' L₀ x [I]).card ≤ padB + h_alt` (since `matDarts x [I] = ∅` and `wins.card ≤ h_alt`). -/
theorem singleShortStatic_footprint_card_le (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (hr : 1 ≤ p.R) (w : Word d x.t)
    {idx : P21.Path.Index d x.t} (hidx : idx ∈ P21.Path.indices (plan hd Q ε h) p x ∅)
    {I : Part d x.t} (hsp : [I] ∈ split (plan hd Q ε h) p x (P21.Path.replayAt (plan hd Q ε h) p x ∅ idx))
    (hdec : [I] ∈ D4.decorate (plan hd Q ε h) p x w [I.hist])
    (hfp : D4.filterPair (plan hd Q ε h) x w I.recd I.recd)
    (hss : isShortStaticPart (plan hd Q ε h) p x I)
    {h_alt : ℕ}
    (hh_eq : (I.recd.base.rows.getLast?.map fun q => (q.alt.map Prod.fst).getD 0) = some h_alt) :
    let L₀ := plan hd Q ε h
    let k := I.recd.base.kDeg
    let l := I.recd.base.lCont
    let G := I.recd.base.Gst
    let padB := G + (D0.span d (D0.small hd ε) + 2 * L₀.block.g + 4) * k + l + (L₀.block.g + 1)
    (footprint' L₀ x [I]).card ≤ padB + h_alt := by
  classical
  dsimp only
  let L₀ := plan hd Q ε h
  have hg : 2 ≤ L₀.block.g := two_le_plan_g hd Q ε h
  obtain ⟨hF, _, _, j, front, _, q_back, _, alt, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, hfa_front, _, _, _, _,
    _, _, hqb_pos, _, hqb_alt, _, _, _, _, _, _, _, _, _, hIeq, _⟩ :=
    singleShortStatic_part_structure hd L₀ p x hr hg w hidx hsp hdec hfp hss
  have hpad_le := free_pad_card_le hd Q ε h p x hr hF
  have hmat_empty : matDarts x [I] = ∅ := single_opt_matDarts_empty L₀ p x w hdec hss.1.1
  rw [footprint'_eq_union, hmat_empty, image_empty, union_empty,
    card_image_of_injective _ Sum.inl_injective]
  have hsub : (Fibre.footprint L₀ [I]).image Fin.val ⊆ I.recd.base.pad L₀.block.toV1 ∪
      Icc (I.recd.base.tmark + 1) (I.recd.base.tmark + h_alt) := by
    intro n hn
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hn
    exact singleShortStatic_site hd Q ε h p x hr w hidx hsp hdec hfp hss hh_eq ht
  rw [← card_image_of_injOn (fun _ _ _ _ he => Fin.ext he)]
  refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add hpad_le ?_))
  rw [Nat.card_Icc]
  omega

/-- Row factor with the terminal (non-`.stop`) slot multiplier stripped (retaining `.stop`
multipliers, which depend only on strictly earlier slots `< tmark`). -/
def unitFixedRowNoTermMul (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
    (_hd : 2 ≤ d) (η : D6.Sample L p x) (I : IRec2 d) (q : D4.Inc d) : ℂ :=
  match D6.index x I q with
  | none => 0
  | some idx =>
    (if q.1.ch = .stop then D8.multiplier x w q else (1 : ℂ)) *
      altAgy.unitBefore L p x w η I q.1 idx

/-- Exact single-part Bucket 4a-static weight with the terminal `.phys` `slotMul` factored out. -/
def rawExactNoMulShort (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t)
    (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
    (u : U3) (z : ℂ) (I : Part d x.t) : ℂ :=
  let L₀ := plan hd Q ε h
  let y := Readers.atTail L₀ p x η a (P8.basePoint L₀ p x).2.2.2
  mon (D8.uGrade [I]) u * z ^ D8.zGrade [I] *
    (D9.replay L₀ p x w y true I *
      D8.coverFactor L₀ p x w y I *
      ((D4.rows I.recd).map fun q => unitFixedRowNoTermMul L₀ p x w hd η I.recd q).prod) *
    ∏ k : Fin x.t, Copies.fixed Q (ReplayScale.owners L₀ p [I] k)

/-- Exact factorization `rawExact [I] = slotMul * rawExactNoMulShort I` on any Bucket 4a-static
placement `[I]` from `finals L₀ p x ∅`. -/
theorem rawExact_eq_slotMul_mul_noMulShort (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (hr : 1 ≤ p.R) (w : Word d x.t)
    (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
    (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m)
    {idx : P21.Path.Index d x.t} (hidx : idx ∈ P21.Path.indices (plan hd Q ε h) p x ∅)
    {I : Part d x.t} (hsp : [I] ∈ split (plan hd Q ε h) p x (P21.Path.replayAt (plan hd Q ε h) p x ∅ idx))
    (hdec : [I] ∈ D4.decorate (plan hd Q ε h) p x w [I.hist])
    (hfp : D4.filterPair (plan hd Q ε h) x w I.recd I.recd)
    (hss : isShortStaticPart (plan hd Q ε h) p x I)
    (hj : I.recd.base.tmark < x.t) :
    rawExact hd Q ε h p x w η a u z v θ [I] =
      SCB25.slotMul d (rawSlot (letterAt w ⟨I.recd.base.tmark, hj⟩)) I.recd.base.tslot *
        rawExactNoMulShort hd Q ε h p x w η a u z I := by
  classical
  let L₀ := plan hd Q ε h
  have hg : 2 ≤ L₀.block.g := two_le_plan_g hd Q ε h
  obtain ⟨_, _, _, j, front, _, q_back, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, htm, _, _, hrows, hfa_front, _, _, _, _,
    hqb_phys, hqb_st, hqb_pos, hqb_slot, _, _, _, _, hqb_nm, _, _, _, _, _, _, _⟩ :=
    singleShortStatic_part_structure hd L₀ p x hr hg w hidx hsp hdec hfp hss
  have hopt : isOpt L₀ p x [I] := fun J hJ => (List.mem_singleton.mp hJ) ▸ hss.1
  have hsc := copies_scalar_of_isOpt Q L₀ p x w θ hopt
  have hdarts : P7.Matrix.darts x (P7.matrixRows x [I]) = [] := by
    have hno := single_opt_no_mat L₀ p x w hdec hss.1.1
    unfold P7.Matrix.darts P7.matrixRows P7.ordered
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_map,
      Function.comp_def, List.filterMap_eq_nil_iff]
    intro r hr_m; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr_m; simp [hno q hq]
  have hout : Readers.outer L₀ p x w [I] η a =
      D9.replay L₀ p x w (Readers.atTail L₀ p x η a (P8.basePoint L₀ p x).2.2.2) true I *
        D8.coverFactor L₀ p x w (Readers.atTail L₀ p x η a (P8.basePoint L₀ p x).2.2.2) I := by
    unfold Readers.outer
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [replay_empty_classD_const hd L₀ p x hr hg hidx hsp hss.1.1 w _]
  have hact_empty : P7.activeReaders L₀ p x w [I] hd
      (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)) = ∅ := by
    refine eq_empty_of_forall_notMem fun k hk => ?_
    have hact := (mem_filter.mp hk).2
    have hmem := List.get_mem (P7.ordered x [I]) k
    unfold P7.ordered at hmem
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_map] at hmem
    obtain ⟨q, hq, hqeq⟩ := hmem
    exact hss.1.2.2.2 q hq ((congrArg (fun p : P7.Entry d => p.2.1.term) hqeq).trans hact.2.1)
  have hus : altAgy.unitStoppedRows L₀ p x w [I] hd η v =
      SCB25.slotMul d (rawSlot (letterAt w ⟨I.recd.base.tmark, hj⟩)) I.recd.base.tslot *
        ((D4.rows I.recd).map fun q => unitFixedRowNoTermMul L₀ p x w hd η I.recd q).prod := by
    unfold altAgy.unitStoppedRows altAgy.unitFixedProduct
    rw [hact_empty, prod_empty, mul_one]
    have hord : P7.ordered x [I] = (D4.rows I.recd).map (I.recd, ·) := by simp [P7.ordered]
    have hget : (∏ j1 : Fin (P7.ordered x [I]).length,
          altAgy.unitFixedRow L₀ p x w hd η ((P7.ordered x [I]).get j1)) =
        ((P7.ordered x [I]).map (altAgy.unitFixedRow L₀ p x w hd η)).prod := by
      rw [← List.ofFn_getElem_eq_map, Fin.prod_ofFn]; rfl
    rw [hget, hord, List.map_map, hrows, List.map_append, List.map_append, List.prod_append,
      List.prod_append, List.map_singleton, List.map_singleton, List.prod_singleton,
      List.prod_singleton]
    have hfront_eq : (front.map ((altAgy.unitFixedRow L₀ p x w hd η) ∘ (I.recd, ·))).prod =
        (front.map fun q => unitFixedRowNoTermMul L₀ p x w hd η I.recd q).prod := by
      refine congrArg List.prod (List.map_congr_left fun q hq => ?_)
      obtain ⟨_, _, _, rfl⟩ := forall2_mem_left'' hfa_front hq
      unfold Function.comp altAgy.unitFixedRow unitFixedRowNoTermMul
      cases D6.index x I.recd _ <;> simp [D4.annotate, D4.vacant]
    have hqb_eq : altAgy.unitFixedRow L₀ p x w hd η (I.recd, q_back) =
        SCB25.slotMul d (rawSlot (letterAt w ⟨I.recd.base.tmark, hj⟩)) I.recd.base.tslot *
          unitFixedRowNoTermMul L₀ p x w hd η I.recd q_back := by
      have hmul := multiplier_eq_slotMul x w q_back ⟨I.recd.base.tmark, hj⟩ I.recd.base.tslot
        hqb_nm (hqb_pos.trans htm.symm) hqb_slot
      have hne_z4 : q_back.1.term ≠ .z4 := by rw [hqb_st]; decide
      have hne_st : q_back.1.ch ≠ .stop := by rw [hqb_phys]; decide
      unfold altAgy.unitFixedRow unitFixedRowNoTermMul
      cases D6.index x I.recd q_back <;> simp [hne_z4, hne_st, hmul]
    rw [hfront_eq]; dsimp only [Function.comp]; rw [hqb_eq]; ring
  unfold rawExact rawExactNoMulShort
  rw [hsc, hdarts, if_pos List.nodup_nil, one_mul, hout, hus]
  ring

end SingleShortStaticStructure

/-! ## 3. Unified `shLoopVec` Slice Domination for Bucket 4a-Static -/

section SingleShortSliceBound
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)

/-- Footprint tilt `δOpt := D0.small` used for optional components on `Site' x`. -/
def δOpt : ℝ := D0.small hd ε

include h in
lemma δOpt_pos : 0 < δOpt hd ε := D0.small_pos hd h

include h in
lemma δOpt_le_cAlt_div_four : δOpt hd ε ≤ cAlt d / 4 := by
  have hs := small_le_c1G7_log hd ε h
  have hl := ConcreteCA1.L.log_pos_of_two_le hd
  have hc1 := c1G7_gammaT_pos
  unfold δOpt cAlt etaAlt
  nlinarith

/-- Degree base for Bucket 4a with footprint tilt `δOpt`:
`optDegBase4a := optDegBase * exp (δOpt * spanK)`. -/
def optDegBase4a : ℝ :=
  let g := D0.gap d (D0.small hd ε)
  let spanK := D0.span d (D0.small hd ε) + 2 * g + 4
  optDegBase hd ε h * Real.exp (δOpt hd ε * (spanK : ℝ))

lemma optDegBase4a_nonneg : 0 ≤ optDegBase4a hd ε h :=
  mul_nonneg (optDegBase_nonneg hd ε h) (Real.exp_pos _).le

lemma optDegBase_le_optDegBase4a : optDegBase hd ε h ≤ optDegBase4a hd ε h := by
  unfold optDegBase4a
  dsimp only
  refine le_mul_of_one_le_right (optDegBase_nonneg hd ε h) (Real.one_le_exp ?_)
  exact mul_nonneg (δOpt_pos hd ε h).le (Nat.cast_nonneg _)

/-- Upgraded profile-weighted sum bound incorporating the extra `exp (δOpt * padB)` footprint tilt
(fits inside the SAME `optLRate` and `optGRate`!). -/
theorem profile_weighted_sum_tilted_le {k l G : ℕ} (hk : 1 ≤ k) :
    let g := (plan hd Q ε h).block.g
    let spanK := D0.span d (D0.small hd ε) + 2 * g + 4
    let padB : ℕ := G + spanK * k + l + (g + 1)
    (∑ z ∈ P12.profiles hd ε h k l G,
      P12.altCodex.routeCount hd Q ε h k z *
        P12.altCodex.scale d k (2 * (k - (z.1 + 1)) + 1) l *
        (∏ i : Fin z.1,
          ((d : ℝ) - 1) * |D0.proj5 hd ε| *
            ((d : ℝ)⁻¹ * Real.exp (D0.early hd ε)) ^ (z.2.2.2.1 i))) *
      Real.exp ((D0.small hd ε / 2 + δOpt hd ε) * (padB : ℝ) +
        D0.tube hd ε h * ((2 * k + l + padB : ℕ) : ℝ)) ≤
    (optPref hd ε h * Real.exp (δOpt hd ε * ((g + 1 : ℕ) : ℝ))) *
      (optDegBase4a hd ε h) ^ k *
      (optLRate hd ε * Real.exp (δOpt hd ε)) ^ l *
      (optGRate hd ε * Real.exp (δOpt hd ε)) ^ G := by
  dsimp only
  set g := (plan hd Q ε h).block.g
  set spanK := D0.span d (D0.small hd ε) + 2 * g + 4
  set padB : ℕ := G + spanK * k + l + (g + 1)
  have hbase := profile_weighted_sum_le hd ε h Q (k := k) (l := l) (G := G) hk
  dsimp only at hbase
  have hexp_split :
      Real.exp ((D0.small hd ε / 2 + δOpt hd ε) * (padB : ℝ) +
        D0.tube hd ε h * ((2 * k + l + padB : ℕ) : ℝ)) =
      Real.exp ((D0.small hd ε / 2) * (padB : ℝ) + D0.tube hd ε h * ((2 * k + l + padB : ℕ) : ℝ)) *
        (Real.exp (δOpt hd ε * ((g + 1 : ℕ) : ℝ)) *
          (Real.exp (δOpt hd ε * (spanK : ℝ))) ^ k *
          (Real.exp (δOpt hd ε)) ^ l *
          (Real.exp (δOpt hd ε)) ^ G) := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
      ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    simp only [padB, Nat.cast_add, Nat.cast_mul]
    ring
  rw [hexp_split, ← mul_assoc]
  have hfac_nn : 0 ≤ Real.exp (δOpt hd ε * ((g + 1 : ℕ) : ℝ)) *
      (Real.exp (δOpt hd ε * (spanK : ℝ))) ^ k *
      (Real.exp (δOpt hd ε)) ^ l * (Real.exp (δOpt hd ε)) ^ G := by positivity
  refine (mul_le_mul_of_nonneg_right hbase hfac_nn).trans (le_of_eq ?_)
  have hdg : (optDegBase4a hd ε h) ^ k =
      (optDegBase hd ε h) ^ k * (Real.exp (δOpt hd ε * (spanK : ℝ))) ^ k := by
    rw [← mul_pow]; rfl
  rw [hdg, mul_pow, mul_pow]
  ring

/-- Tilted continuation rate `optLRate4a := optLRate * exp (δOpt) < 1`. -/
def optLRate4a : ℝ := optLRate hd ε * Real.exp (δOpt hd ε)

/-- Tilted gap rate `optGRate4a := optGRate * exp (δOpt) < 1`. -/
def optGRate4a : ℝ := optGRate hd ε * Real.exp (δOpt hd ε)

lemma optLRate4a_pos : 0 < optLRate4a hd ε := mul_pos (optLRate_pos hd ε) (Real.exp_pos _)
lemma optGRate4a_pos : 0 < optGRate4a hd ε := mul_pos (optGRate_pos hd ε) (Real.exp_pos _)

include h in
lemma optLRate4a_lt_one : optLRate4a hd ε < 1 := by
  have hs := D0.small_pos hd h
  have hθ := thetaW_pos hd
  have hsm : D0.small hd ε ≤ (1 - thetaW d * Real.sqrt d) / 64 :=
    (D0.small_le_early hd h).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hsq : Real.sqrt 2 ≤ Real.sqrt d := Real.sqrt_le_sqrt (by exact_mod_cast hd)
  have hsq1 : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
  have hθ_lt : thetaW d * Real.sqrt d < 1 := SC.Words.w3_rate hd
  have hθ_ub : thetaW d ≤ 1 / Real.sqrt 2 := by rw [le_div_iff₀ (by linarith)]; nlinarith
  have h2s : 2 * D0.small hd ε + δOpt hd ε ≤ 1 / 20 := by
    unfold δOpt
    have : 0 ≤ thetaW d * Real.sqrt d := mul_nonneg hθ.le (Real.sqrt_nonneg _)
    linarith
  have hexp : Real.exp (2 * D0.small hd ε + δOpt hd ε) ≤ 17 / 16 := by
    set x0 := 2 * D0.small hd ε + δOpt hd ε
    have hx0 : 0 ≤ x0 := by unfold x0 δOpt; linarith
    have hneg : 1 - x0 ≤ Real.exp (-x0) := by linarith [Real.add_one_le_exp (-x0)]
    have hpos : 0 < 1 - x0 := by linarith
    have hinv : Real.exp x0 ≤ (1 - x0)⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ hpos]
      have hmul := mul_le_mul_of_nonneg_left hneg (Real.exp_pos x0).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul; linarith
    refine hinv.trans ?_
    rw [inv_le_iff_one_le_mul₀' hpos]; nlinarith
  have hprod : (1 / Real.sqrt 2) * (17 / 16) < 1 := by
    rw [one_div_mul_eq_div, div_lt_one (by linarith), Real.lt_sqrt (by norm_num)]; norm_num
  unfold optLRate4a optLRate
  rw [mul_assoc, ← Real.exp_add]
  exact (mul_le_mul hθ_ub hexp (Real.exp_pos _).le (by positivity)).trans_lt hprod

include h in
lemma optGRate4a_lt_one : optGRate4a hd ε < 1 := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hlog : 0 < Real.log d := Real.log_pos (by linarith)
  have he : D0.early hd ε ≤ Real.log d / 64 := (min_le_left _ _).trans (min_le_right _ _)
  have hs := D0.small_le_early hd h
  have hexp : Real.exp (2 * D0.early hd ε + δOpt hd ε) < d := by
    calc Real.exp (2 * D0.early hd ε + δOpt hd ε)
        ≤ Real.exp (Real.log d / 16) := Real.exp_le_exp.mpr (by unfold δOpt; linarith)
      _ < Real.exp (Real.log d) := Real.exp_lt_exp.mpr (by linarith)
      _ = d := Real.exp_log hd0
  unfold optGRate4a optGRate
  rw [mul_assoc, ← Real.exp_add, inv_mul_eq_div, div_lt_one hd0]
  exact hexp

/-- Weighted `L²` stretch-loop vector at pivot `j` summed over all edge-lengths `1 ≤ r ≤ |V|`. -/
def shLoopVec (x : Instc d) (w : Word d x.t) (j : ℕ) : ℝ :=
  ∑ r ∈ Icc 1 (Fintype.card x.V),
    Real.exp (ConcreteCA1.L.gammaT ^ 2 / 256 * Real.log d * (r : ℝ)) * shLoopMass hd ε x w r j

lemma shLoopVec_nonneg (x : Instc d) (w : Word d x.t) (j : ℕ) :
    0 ≤ shLoopVec hd ε x w j :=
  sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (shLoopMass_nonneg hd ε x w _ _)

/-- **`shLoopVec` `L²` bound**: `∑ j : Fin (x.t + 1), shLoopVec(j)² ≤ C_shLoopSq * scoreE`. -/
theorem shLoopVec_sq_sum_le (p : Par) (x : Instc d) (w : Word d x.t)
    (hw : (x.P.bareRun w).isSome) (η : D6.Sample (plan hd Q ε h) p x)
    (a : D7.Cover (plan hd Q ε h) p x) :
    ∑ j : Fin (x.t + 1), shLoopVec hd ε x w j.val ^ 2 ≤
      C_shLoopSq hd ε * P16K.scoreE hd Q ε h p x w η a := by
  rw [Fin.sum_univ_eq_sum_range (fun j => shLoopVec hd ε x w j ^ 2)]
  exact shLoop_weighted_sq_sum_le hd Q ε h p x w hw η a le_rfl (Fintype.card x.V)

/-- Pure `(d, ε, h)`-only slice prefactor for Bucket 4a-static. -/
def C_4a_slice : ℝ :=
  let g := D0.gap d (D0.small hd ε)
  let ε0 := D0.small hd ε / (2 * D0.tagPrice d (D0.small hd ε))
  2 * (d : ℝ) * (d : ℝ) * SCAn.A20.a20C ε0 * altAgy.outputConst d * C_altDiff hd ε h *
    Real.exp (D0.small hd ε + D0.tube hd ε h) *
    (optPref hd ε h * Real.exp (δOpt hd ε * ((g + 1 : ℕ) : ℝ)))

lemma C_4a_slice_nonneg : 0 ≤ C_4a_slice hd ε h := by
  unfold C_4a_slice; dsimp only
  have hε0 : 0 < D0.small hd ε / (2 * D0.tagPrice d (D0.small hd ε)) :=
    div_pos (D0.small_pos hd h) (mul_pos (by norm_num) (D0.tagPrice_pos hd _))
  have ha20 := zero_le_one.trans (SCAn.A20.one_le_a20C hε0)
  have hout := altAgy.outputConst_nonneg d
  have hcd := (C_altDiff_pos hd ε h).le
  have hp := (optPref_pos hd ε h).le
  positivity

/-- Helper: front `.stop .static` product bound in `rawExactNoMulShort` matches `profile_weighted_sum_le`. -/
private lemma singleShortStatic_stop_prod_le (p : Par) (x : Instc d) (hr : 1 ≤ p.R)
    (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)
    {idx : P21.Path.Index d x.t} (hidx : idx ∈ P21.Path.indices (plan hd Q ε h) p x ∅)
    {I : Part d x.t} (hsp : [I] ∈ split (plan hd Q ε h) p x (P21.Path.replayAt (plan hd Q ε h) p x ∅ idx))
    (hdec : [I] ∈ D4.decorate (plan hd Q ε h) p x w [I.hist])
    (hfp : D4.filterPair (plan hd Q ε h) x w I.recd I.recd)
    (hss : isShortStaticPart (plan hd Q ε h) p x I)
    {z : Profile d} (hfit : P12.FitsProfile I z)
    {front : List (D4.Inc d)} {q_back : D4.Inc d}
    (hrows : D4.rows I.recd = front ++ [q_back]) :
    ‖(front.map fun q => unitFixedRowNoTermMul (plan hd Q ε h) p x w hd η I.recd q).prod‖ ≤
      ∏ i : Fin z.1,
        ((d : ℝ) - 1) * |D0.proj5 hd ε| *
          ((d : ℝ)⁻¹ * Real.exp (D0.early hd ε)) ^ (z.2.2.2.1 i) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hg : 2 ≤ (plan hd Q ε h).block.g := two_le_plan_g hd Q ε h
  obtain ⟨_, _, _, j, front', _, qb', _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, htm, _, hpw, hrows', hfa', _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    singleShortStatic_part_structure hd (plan hd Q ε h) p x hr hg w hidx hsp hdec hfp hss
  have hfeq : front = front' := List.append_inj_left' (hrows.symm.trans hrows') rfl
  subst hfeq
  have hrow_bd : ∀ (q : D4.Inc d) (ij : D4.Span),
      ij ∈ I.recd.base.strPiv.zip (I.recd.base.strPiv.tail ++ [j]) →
      (∃ hi : ij.1 < x.t, q = D4.annotate ij.1 none (D4.vacant ij.1 (slotL (letterAt w ⟨ij.1, hi⟩)) .stop)) →
      ‖unitFixedRowNoTermMul (plan hd Q ε h) p x w hd η I.recd q‖ ≤
        ((d : ℝ) - 1) * |D0.proj5 hd ε| * ((d : ℝ)⁻¹ * Real.exp (D0.early hd ε)) ^ (ij.2 - ij.1) := by
    intro q ij hij ⟨hi, hq⟩
    subst hq
    have hsg := (stopGap_of_pairwise (htm.symm ▸ hpw) (htm.symm ▸ hij)).1
    unfold unitFixedRowNoTermMul
    cases hind : D6.index x I.recd (D4.annotate ij.1 none (D4.vacant ij.1 (slotL (letterAt w ⟨ij.1, hi⟩)) .stop)) with
    | none => rw [norm_zero]; exact mul_nonneg (mul_nonneg (by linarith) (abs_nonneg _)) (by positivity)
    | some idx' =>
      have hst_ch : (D4.annotate (d := d) ij.1 none (D4.vacant ij.1 (slotL (letterAt w ⟨ij.1, hi⟩)) .stop)).1.ch = .stop := rfl
      rw [if_pos hst_ch, norm_mul]
      have hm : ‖D8.multiplier x w (D4.annotate ij.1 none (D4.vacant ij.1 (slotL (letterAt w ⟨ij.1, hi⟩)) .stop))‖ ≤ (d : ℝ) - 1 := by
        unfold D8.multiplier
        split_ifs
        · rw [show (1 : ℂ) - (d : ℂ) = ((1 - (d : ℝ) : ℝ) : ℂ) by push_cast; ring,
            Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]; linarith
        · simp; linarith
      have hub : ‖altAgy.unitBefore (plan hd Q ε h) p x w η I.recd
          (D4.annotate (d := d) ij.1 none (D4.vacant ij.1 (slotL (letterAt w ⟨ij.1, hi⟩)) .stop)).1 idx'‖ ≤
          |D0.proj5 hd ε| * ((d : ℝ)⁻¹ * Real.exp (D0.early hd ε)) ^ (ij.2 - ij.1) := by
        unfold altAgy.unitBefore
        simp only [D4.annotate, D4.vacant, SC.KID.RowSplitKind.termVal, altAgy.unitAtDepth, ← hsg]
        exact altAgyR2.link_norm_early hd Q ε h p x _ _ _ _
      calc _ ≤ ((d : ℝ) - 1) * (|D0.proj5 hd ε| * ((d : ℝ)⁻¹ * Real.exp (D0.early hd ε)) ^ (ij.2 - ij.1)) :=
            mul_le_mul hm hub (norm_nonneg _) (by linarith)
        _ = _ := by ring
  have hgaps_eq : (I.recd.base.strPiv.zip (I.recd.base.strPiv.tail ++ [j])).map (fun ij => ij.2 - ij.1) =
      List.ofFn z.2.2.2.1 := by
    have hzip_gaps : ∀ (xs : List ℕ) (m : ℕ),
        (xs.zip (xs.tail ++ [m])).map (fun ij => ij.2 - ij.1) = P12.gaps m xs := by
      intro xs m
      induction xs with
      | nil => rfl
      | cons a xs ih =>
        cases xs with
        | nil => simp [P12.gaps]
        | cons b xs =>
          simp only [List.tail_cons, List.cons_append, List.zip_cons_cons, List.map_cons, P12.gaps]
          exact congrArg (List.cons (b - a)) ih
    rw [hzip_gaps, ← htm]; exact hfit.2.symm
  have hprod_le : ∀ (fs : List (D4.Inc d)) (zs : List D4.Span),
      List.Forall₂ (fun q ij => ∃ hi : ij.1 < x.t,
          q = D4.annotate ij.1 none (D4.vacant ij.1 (slotL (letterAt w ⟨ij.1, hi⟩)) .stop)) fs zs →
      (∀ ij ∈ zs, ij ∈ I.recd.base.strPiv.zip (I.recd.base.strPiv.tail ++ [j])) →
      ‖(fs.map fun q => unitFixedRowNoTermMul (plan hd Q ε h) p x w hd η I.recd q).prod‖ ≤
        (zs.map fun ij => ((d : ℝ) - 1) * |D0.proj5 hd ε| *
          ((d : ℝ)⁻¹ * Real.exp (D0.early hd ε)) ^ (ij.2 - ij.1)).prod := by
    intro fs zs hrel
    induction hrel with
    | nil => intro _; simp only [List.map_nil, List.prod_nil, norm_one, le_refl]
    | @cons q ij qs ijs hq _ ih =>
      intro hsub
      simp only [List.map_cons, List.prod_cons, norm_mul]
      exact mul_le_mul (hrow_bd q ij (hsub ij List.mem_cons_self) hq)
        (ih (fun p' hp' => hsub p' (List.mem_cons_of_mem _ hp'))) (norm_nonneg _)
        (mul_nonneg (mul_nonneg (by linarith) (abs_nonneg _)) (by positivity))
  refine (hprod_le front _ hfa' (fun _ h => h)).trans (le_of_eq ?_)
  have hmap_comp : (I.recd.base.strPiv.zip (I.recd.base.strPiv.tail ++ [j])).map
        (fun ij => ((d : ℝ) - 1) * |D0.proj5 hd ε| * ((d : ℝ)⁻¹ * Real.exp (D0.early hd ε)) ^ (ij.2 - ij.1)) =
      ((I.recd.base.strPiv.zip (I.recd.base.strPiv.tail ++ [j])).map fun ij => ij.2 - ij.1).map
        (fun g => ((d : ℝ) - 1) * |D0.proj5 hd ε| * ((d : ℝ)⁻¹ * Real.exp (D0.early hd ε)) ^ g) := by
    rw [List.map_map]; rfl
  rw [hmap_comp, hgaps_eq, List.map_ofFn, Fin.prod_ofFn]; rfl

attribute [local irreducible] D0.tube D0.envelope

/-- Helper: convert `dpow (alphaK5T * (1 - etaAlt) * (r - 1))` into `d * d^{-r} * exp(β * r)`
at `β := gammaT² / 256 * log d` (absorbing `D0.small / 2 + D0.tube` as well!). -/
private lemma k6_dpow_absorb_le {r : ℕ} (hr1 : 1 ≤ r) :
    SC.Proj.dpow (d - 1) (ConcreteCA1.L.alphaK5T d (D0.small hd ε) * (1 - etaAlt) * ((r - 1 : ℕ) : ℝ)) *
      Real.exp ((D0.small hd ε / 2 + D0.tube hd ε h) * (r : ℝ)) ≤
    (d : ℝ) * ((d : ℝ)⁻¹) ^ r *
      Real.exp (ConcreteCA1.L.gammaT ^ 2 / 256 * Real.log d * (r : ℝ)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hd_eq : ((d - 1 + 1 : ℕ) : ℝ) = (d : ℝ) := by exact_mod_cast (show d - 1 + 1 = d by omega)
  have hl := ConcreteCA1.L.log_pos_of_two_le hd
  have hsm := small_le_c1G7_log hd ε h
  have htb := tube_le_small_div_16 hd ε h
  have hη_lt := etaAlt_lt_half
  have hη_pos := etaAlt_pos
  have hα_half := alphaK5T_ge_half hd ε h
  have hα_le1 : ConcreteCA1.L.alphaK5T d (D0.small hd ε) ≤ 1 := by
    unfold ConcreteCA1.L.alphaK5T
    have : 0 ≤ D0.small hd ε / (4 * Real.log d) := div_nonneg (D0.small_pos hd h).le (by positivity)
    exact sub_le_self _ this
  have hcoeff_le1 : ConcreteCA1.L.alphaK5T d (D0.small hd ε) * (1 - etaAlt) ≤ 1 :=
    mul_le_one₀ hα_le1 (by linarith only [hη_lt]) (sub_le_self _ hη_pos.le)
  have hr_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub hr1, Nat.cast_one]
  have hLHS : SC.Proj.dpow (d - 1) (ConcreteCA1.L.alphaK5T d (D0.small hd ε) * (1 - etaAlt) * ((r - 1 : ℕ) : ℝ)) =
      Real.exp (-(Real.log d * (ConcreteCA1.L.alphaK5T d (D0.small hd ε) * (1 - etaAlt) * ((r : ℝ) - 1)))) := by
    unfold SC.Proj.dpow
    rw [hd_eq, Real.rpow_def_of_pos hd0, hr_cast]; ring_nf
  have hRHS : (d : ℝ) * ((d : ℝ)⁻¹) ^ r = Real.exp (Real.log d - Real.log d * (r : ℝ)) := by
    rw [Real.exp_sub, Real.exp_log hd0, mul_comm (Real.log (d : ℝ)) (r : ℝ), Real.exp_nat_mul, Real.exp_log hd0, inv_pow, div_eq_mul_inv]
  rw [hLHS, hRHS, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  -- Exponent inequality: `(1 - α(1-η)) log d * r + (small/2 + tube) * r ≤ (gammaT²/256 * log d) * r`
  -- and `α(1-η) log d ≤ log d`.
  have hloss : (1 - ConcreteCA1.L.alphaK5T d (D0.small hd ε) * (1 - etaAlt)) * Real.log d +
      (D0.small hd ε / 2 + D0.tube hd ε h) ≤
      ConcreteCA1.L.gammaT ^ 2 / 256 * Real.log d := by
    have hα_def : (1 - ConcreteCA1.L.alphaK5T d (D0.small hd ε)) * Real.log d = D0.small hd ε / 4 := by
      unfold ConcreteCA1.L.alphaK5T
      field_simp [hl.ne']; ring
    have h1 : (1 - ConcreteCA1.L.alphaK5T d (D0.small hd ε) * (1 - etaAlt)) * Real.log d =
        (1 - ConcreteCA1.L.alphaK5T d (D0.small hd ε)) * Real.log d +
          ConcreteCA1.L.alphaK5T d (D0.small hd ε) * etaAlt * Real.log d := by ring
    have h2 : ConcreteCA1.L.alphaK5T d (D0.small hd ε) * etaAlt * Real.log d ≤ etaAlt * Real.log d :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hη_pos.le hα_le1) hl.le
    have hc1_eq : SCGeom.c1G7 ConcreteCA1.L.gammaT = ConcreteCA1.L.gammaT ^ 2 / 256 := rfl
    rw [h1, hα_def]
    unfold etaAlt at h2 ⊢
    rw [hc1_eq] at hsm h2 ⊢
    have hγ2 : 0 < ConcreteCA1.L.gammaT ^ 2 := sq_pos_of_pos (gammaT_pos_le).1
    linarith only [hsm, htb, h2, mul_pos hγ2 hl]
  have hterm1 : Real.log d * (ConcreteCA1.L.alphaK5T d (D0.small hd ε) * (1 - etaAlt)) ≤ Real.log d :=
    mul_le_of_le_one_right hl.le hcoeff_le1
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  linarith only [hterm1, mul_le_mul_of_nonneg_right hloss hr0]

/-- Restrict the tilted arm lengths to the geometric range of the given stretch. -/
def shLoopVecTrunc (x : Instc d) (w : Word d x.t) (j rMax : ℕ) : ℝ :=
  ∑ r ∈ Icc 1 (min (Fintype.card x.V) rMax),
    Real.exp (ConcreteCA1.L.gammaT ^ 2 / 256 * Real.log d * (r : ℝ)) * shLoopMass hd ε x w r j

lemma shLoopVecTrunc_le (x : Instc d) (w : Word d x.t) (j rMax : ℕ) :
    shLoopVecTrunc hd ε x w j rMax ≤ shLoopVec hd ε x w j := by
  unfold shLoopVecTrunc shLoopVec
  refine sum_le_sum_of_subset_of_nonneg ?_ fun r _ _ =>
    mul_nonneg (Real.exp_pos _).le (shLoopMass_nonneg hd ε x w _ _)
  intro r hr
  obtain ⟨h1,h2⟩ := mem_Icc.mp hr
  exact mem_Icc.mpr ⟨h1,h2.trans (min_le_left _ _)⟩

namespace ShortGeo
private theorem mapM_some {α : Type} : ∀ {l : List (Option α)} {vs : List α}, l.mapM id = some vs →
    l = vs.map some
  | [], vs, h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h
    rfl
  | a :: l, vs, h => by
    simp only [List.mapM_cons, id, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨b, rfl, bs, hbs, rfl⟩ := h
    simp [mapM_some hbs]

private theorem vEnc_inj (x : Instc d) : Function.Injective (vEnc : x.V → ℕ) := fun a b h => by
  rw [← ConcreteC.vDec_vEnc x.P a, ← ConcreteC.vDec_vEnc x.P b, h]

/-- A node whose arm is the main leg `path` is labelled by the last vertex of `path`. -/
private theorem zVD_of_arm (x : Instc d) {D : D8.SlotD x.V d} {z : SC.Proj.Pos (d - 1)}
    {path : List x.V} (_hne : path ≠ []) (h : D8.arm x D z = some (path.map vEnc)) :
    D8.zVD D z = path.getLast?.getD x.P.root := by
  unfold D8.arm SCShort.armOf at h
  generalize hpref : (List.range (z.length + 1)).map
    (fun k => CompT11.layLab D.c (z.take k)) = pref at h
  dsimp only at h
  rcases hm : pref.mapM id with _ | vs
  · rw [hm] at h
    simp at h
  rw [hm] at h
  simp only [Option.map_some, Option.some.injEq] at h
  have hpv := mapM_some hm
  have hlast : pref.getLast? = some (CompT11.layLab D.c z) := by
    rw [← hpref, List.getLast?_map, List.getLast?_range]
    simp
  rw [hpv, List.getLast?_map] at hlast
  have hvs : vs ≠ [] := by
    rintro rfl
    simp at hlast
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hvs)
  rw [hv, Option.map_some, Option.some.injEq] at hlast
  have hA : D.u :: vs = path := List.map_injective_iff.mpr (vEnc_inj x) h
  have hpl : path.getLast? = some v := by
    rw [← hA, List.getLast?_cons, hv]
    rfl
  unfold D8.zVD
  rw [← hlast, hpl]
  rfl


variable (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "K₀" => (D6.Grid L₀ p x)

private lemma actual_arm (w : Word d x.t) (η : D6.Sample L₀ p x) (I : IRec2 d)
    (r : RowD) (hch : r.ch = .phys) (hst : r.term = .static)
    (j : Fin (x.t + 1)) (s : Fin d)
    (hne : altAgy.unitBefore L₀ p x w η I r (.inr (j,s)) ≠ 0) :
    ∃ (n : ℕ) (z : SC.Proj.Pos (d-1)), z ∈ SC.Proj.nodes (D8.T0D (D8.slot x w (.inr (j,s)) n)) ∧
      D8.arm x (D8.slot x w (.inr (j,s)) n) z = some (D4.mainLeg r) := by
  set draw := D6.observed x L₀ p η
  set rp := D6.actual x w L₀ draw.status
  set R := rp.F.R (.inr (j, s))
  set S := (min (R : ℕ∞) (Geo3.capHi x.P.GS (D6.vertex x w) (L₀).Cm r.pos)).toNat
  set N := D4.lowRange L₀ r
  have hsh_f : rp.short (.inr (j, s)) = false := rfl
  have hval : altAgy.unitBefore L₀ p x w η I r (.inr (j, s)) =
      if S < N then altAgy.unitAtDepth L₀ p x w η I r (.inr (j, s)) S none
      else altAgy.unitAtDepth L₀ p x w η I r (.inr (j, s))
        (D8.first L₀ p x w (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)) (.inr (j, s))
          (SCStops.gOf 3 (r.traj + (r.alt.map Prod.fst).getD 0)) R
          (SCStops.gOf 3 (r.traj + (r.alt.map Prod.fst).getD 0) + (L₀).block.Dc)) none := by
    simp [altAgy.unitBefore, hch, hsh_f, hst, SC.KID.RowSplitKind.termVal, S, N, R, rp, draw]

  let i : D6.Index d x.t := .inr (j,s)
  obtain ⟨n, hn⟩ : ∃ n, altAgy.unitAtDepth L₀ p x w η I r i n none ≠ 0 := by
    rw [hval] at hne
    split at hne <;> exact ⟨_, hne⟩
  have hmatch : altAgy.unitAtDepth L₀ p x w η I r i n none =
      ∑ z ∈ SC.Proj.nodes (D8.T0D (D8.slot x w i n)),
        if D8.arm x (D8.slot x w i n) z = some (D4.mainLeg r) then
          D8.endpoint x w r fun g =>
            altAgy.unitOutput L₀ p x η r (D8.slot x w i n)
              (D8.terminals x K₀ (D8.slot x w i n) none) z
              (D8.status L₀ p x w (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)) i)
              (D8.heat x K₀ (D8.slot x w i n) none (D8.terminals x K₀ (D8.slot x w i n) none)
                (D6.observed x L₀ p η).spin g z)
        else 0 := by
    simp [altAgy.unitAtDepth, hch, D8.layout]

  refine ⟨n, ?_⟩
  by_contra hnz
  apply hn
  rw [hmatch]
  exact sum_eq_zero fun z hz => if_neg fun harm => hnz ⟨z,hz,harm⟩

include hd in
private lemma slot_dist (w : Word d x.t) (i : D6.Index d x.t) (n : ℕ) (u : x.V)
    (T : SCCutsPre.Cut x.V d) (he : D6.cut x w i (D6.physical x w i) = T)
    (hgeo : SCCutsPre.IsGeod d x.P.GS u T)
    {z : SC.Proj.Pos (d-1)} (hz : z ∈ SC.Proj.nodes (D8.T0D (D8.slot x w i n))) :
    x.P.GS.dist u (D8.zVD (D8.slot x w i n) z) = z.length := by
  obtain ⟨γ, hγS, hword, hlen⟩ := CompT11.nodes_layT_t11 (D8.slot x w i n).c hz
  have heq : D8.zVD (D8.slot x w i n) z = (D8.slot x w i n).c.lab γ := by
    simp [D8.zVD, CompT11.layLab, hword]
  rw [heq, ← hlen]
  have hDc : (D8.slot x w i n).c = D8.cutC x.P (SCLevels.truncCut T n) := by rw [← he]; rfl
  rw [hDc] at hγS ⊢
  unfold D8.cutC at hγS ⊢
  have hdeq : d = d - 1 + 1 := by omega
  rw [dif_pos hdeq] at hγS ⊢
  have hcast : ∀ {d₁ d₂ : ℕ} (he : d₁ = d₂) (A : SCCutsPre.Cut x.V d₁)
      (γ : List (Fin (d₂ + 1))), γ ∈ (cast (congrArg (SCCutsPre.Cut x.V) he) A).S →
      ∃ γ' ∈ A.S, γ'.length = γ.length ∧
        A.lab γ' = (cast (congrArg (SCCutsPre.Cut x.V) he) A).lab γ := by
    rintro d₁ _ rfl A γ hγ; exact ⟨γ,hγ,rfl,rfl⟩
  obtain ⟨γ', hγ', hlen', hlab⟩ := hcast hdeq _ γ hγS
  rw [← hlab, ← hlen']
  exact hgeo γ' (mem_union_left _ (mem_filter.mp hγ').1)

private lemma distance_to_stretch (w : Word d x.t) (hw : (x.P.bareRun w).isSome)
    (j k D : ℕ) (hj : j ≤ x.t) (hkj : k < j) (u v : x.V)
    (hadj : x.P.GS.Adj (SCB25.bareVtx x.P w j) u)
    (hv : v = SCB25.bareVtx x.P w k ∨
      v ∈ SC.Cover.strSet x.P.GS (D - 1) (SCB25.bareVtx x.P w) k (k+1)) :
    x.P.GS.dist u v ≤ j - k + D + 1 := by
  classical
  let bb := SCB25.bareVtx x.P w
  obtain ⟨hbb0, _⟩ := ConcreteD.N.bb_backbone_proof x.P w hw
  have hvtx : SCB25.bareVtx x.P w = ConcreteD.bbOf x.P w := D6.vertex_eq x w hw
  have hbb : SCLevels.IsBackbone x.P.GS (SCB25.bareVtx x.P w) x.t := hvtx.symm ▸ hbb0
  obtain ⟨k', hk', hk'j, P, hP⟩ : ∃ k', k ≤ k' ∧ k' ≤ j ∧
      ∃ P : x.P.GS.Walk (bb k') v, P.length ≤ D := by
    rcases hv with rfl | hv
    · exact ⟨k,le_rfl,hkj.le,.nil,Nat.zero_le _⟩
    rcases mem_union.mp hv with hb | hb
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hb)
      rw [List.mem_range'] at hi
      exact ⟨i, by omega, by omega, .nil, Nat.zero_le _⟩
    · obtain ⟨i, hi, hv⟩ := mem_biUnion.mp hb
      obtain ⟨hi1, hi2⟩ := mem_Ico.mp hi
      obtain ⟨P,_,hl,_⟩ := (mem_filter.mp hv).2
      exact ⟨i,hi1,by omega,P,by omega⟩
  have hex : ∀ a, k' ≤ a → a ≤ x.t → ∃ W : x.P.GS.Walk (bb a) (bb k'), W.length = a - k' := by
    intro a hka
    induction a, hka using Nat.le_induction with
    | base => intro _; exact ⟨.nil, by simp⟩
    | succ a hka ih =>
      intro ha
      obtain ⟨W,hW⟩ := ih (by omega)
      exact ⟨.cons (hbb.1 a ha).symm W, by rw [SimpleGraph.Walk.length_cons, hW]; omega⟩
  obtain ⟨W,hW⟩ := hex j hk'j hj
  have hle := SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj.symm (W.append P))
  rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_append] at hle
  omega

private lemma length_le (ht : 1 ≤ x.t) (w : Word d x.t) (hw : (x.P.bareRun w).isSome)
    (η : D6.Sample L₀ p x) (I : IRec2 d) (r : RowD) (hch : r.ch = .phys) (hst : r.term = .static)
    (j : Fin (x.t + 1)) (s : Fin d) (path : List x.V)
    (hleg : D4.mainLeg r = path.map vEnc) (k : ℕ) (hkj : k < j.val)
    (hv : path.getLast?.getD x.P.root = SCB25.bareVtx x.P w k ∨
      path.getLast?.getD x.P.root ∈ SC.Cover.strSet x.P.GS ((D0.layout hd ε).Dc - 1)
        (SCB25.bareVtx x.P w) k (k+1))
    (hne : altAgy.unitBefore L₀ p x w η I r (.inr (j,s)) ≠ 0) :
    path.length - 1 ≤ j.val - k + (D0.layout hd ε).Dc + 2 := by
  let i : D6.Index d x.t := .inr (j,s)
  obtain ⟨n,z,hz,harm⟩ := actual_arm hd Q ε h p x w η I r hch hst j s hne
  have htriv : ¬ (D4.slotRoot x w j.val s = none ∨ D6.weight x w i (some (j.val,s)) = 1) := by
    intro htr
    have he := altAgyR2.slot_nodes_empty_of_trivial hd x w i n
      (Or.inr (Or.inr ⟨j.val,s,rfl,htr⟩))
    change z ∈ SC.Proj.nodes (D8.T0D (D8.slot x w i n)) at hz
    rw [he] at hz
    exact (notMem_empty z) hz
  obtain ⟨u,hroot⟩ := Option.ne_none_iff_exists'.mp (not_or.mp htriv).1
  have hadj : x.P.GS.Adj (D6.vertex x w j.val) u :=
    (P15.chosen_adj x ht w hw (j.val,s) u hroot (Nat.le_of_lt_succ j.isLt)).1
  have hcut : D6.cut x w i (D6.physical x w i) = D6.forward x (D6.vertex x w j.val) u := by
    have hw1 := (not_or.mp htriv).2
    simp [i] at hw1
    simp [i,D6.physical,D6.cut,hw1,D6.tree,hroot]
  have hdist := slot_dist hd x w i n u _ hcut (P15.forward hd x _ _ hadj).geod hz
  rw [hleg] at harm
  have hlen := altAgyR2.arm_length_eq x _ harm
  rw [List.length_map] at hlen
  have hpne : path ≠ [] := by intro hp; simp [hp] at hlen
  have heq := zVD_of_arm x hpne harm
  change D8.zVD (D8.slot x w i n) z = _ at heq
  rw [heq] at hdist
  have hub := distance_to_stretch x w hw j.val k _ (Nat.le_of_lt_succ j.isLt) hkj u _ hadj hv
  omega
end ShortGeo

set_option maxHeartbeats 11000000 in
/-- **Unified fixed-`(j, k, l, G, h_alt)` Bucket 4a-static slice domination by `shLoopVec`**:
for ANY finite set `S` of `FreeIso` Bucket 4a-static pairs `(idx, I)` at fixed `(j, k, l, G, h_alt)`
satisfying `D4.filterPair`, sums `‖rawExactNoMulShort‖ * exp (δOpt * |footprint'|)` against
`shLoopVecTrunc hd ε x w j.val (G + (D0.layout hd ε).Dc + 2)` (with `k ≥ 2`, giving `ρu^2` scaling!). -/
theorem singleShortStatic_slice_sum_trunc_le (p : Par) (x : Instc d)
    (hr : 1 ≤ p.R) (ht : (plan hd Q ε h).block.g + 1 < x.t)
    (w : Word d x.t) (hw : (x.P.bareRun w).isSome)
    (η : D6.Sample (plan hd Q ε h) p x) (hη : η.1 ∈ indepSets x.P.G x.P.S)
    (a : D7.Cover (plan hd Q ε h) p x)
    {u : U3} (hu : ∀ i, ‖u i‖ ≤ (plan hd Q ε h).K.ρu)
    {zv : ℂ} (hzv : ‖zv‖ ≤ Real.exp (plan hd Q ε h).K.ν)
    (j : Fin x.t) (k l G h_alt : ℕ)
    (S : Finset (P21.Path.Index d x.t × Part d x.t))
    (hS : ∀ xI ∈ S,
      xI.1 ∈ P21.Path.indices (plan hd Q ε h) p x ∅ ∧
      [xI.2] ∈ split (plan hd Q ε h) p x (P21.Path.replayAt (plan hd Q ε h) p x ∅ xI.1) ∧
      [xI.2] ∈ D4.decorate (plan hd Q ε h) p x w [xI.2.hist] ∧
      D4.filterPair (plan hd Q ε h) x w xI.2.recd xI.2.recd ∧
      isShortStaticPart (plan hd Q ε h) p x xI.2 ∧
      xI.2.recd.base.tmark = j.val ∧
      xI.2.recd.base.kDeg = k ∧
      xI.2.recd.base.lCont = l ∧
      xI.2.recd.base.Gst = G ∧
      (xI.2.recd.base.rows.getLast?.map fun q => (q.alt.map Prod.fst).getD 0) = some h_alt) :
    let L₀ := plan hd Q ε h
    ∑ xI ∈ S,
      ‖rawExactNoMulShort hd Q ε h p x w η a u zv xI.2‖ *
        Real.exp (δOpt hd ε * ((footprint' L₀ x [xI.2]).card : ℝ)) ≤
    if 2 ≤ k then
      C_4a_slice hd ε h *
        (D0.tube hd ε h * optDegBase4a hd ε h) ^ k *
        (optLRate4a hd ε) ^ l * (optGRate4a hd ε) ^ G *
        Real.exp (-(cAlt d / 2 * (h_alt : ℝ))) *
        shLoopVecTrunc hd ε x w j.val (G + (D0.layout hd ε).Dc + 2)
    else 0 := by
  classical
  dsimp only
  let L₀ := plan hd Q ε h
  have hg : 2 ≤ L₀.block.g := two_le_plan_g hd Q ε h
  have ht1 : 1 ≤ x.t := by omega
  by_cases hk2 : 2 ≤ k
  swap
  · rw [if_neg hk2]
    have hemp : S = ∅ := eq_empty_of_forall_notMem fun xI hxI => by
      obtain ⟨hidx, hsp, hdec, hfp, hss, _, hk', _, _, _⟩ := hS xI hxI
      obtain ⟨hF, _, _, _, _, _, _, _, _, i_s, rest, _, _, _,
        _, _, _, _, _, _, _, _, hstr, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
        singleShortStatic_part_structure hd L₀ p x hr hg w hidx hsp hdec hfp hss
      -- `strPiv = i_s :: rest` forces `2 ≤ kDeg`
      obtain ⟨B, v0, ha, _, _, _, _, _, hw_all, hterm₀, hstr₀, hpiv, _, _, _, _, _⟩ :=
        free_one_part hd hr hg hF
      have hnw : xI.2.recd.base.tkind ≠ .wall := by rw [hss.1.1]; decide
      have hk1 : ∀ u0 ∈ B.stretch ++ [v0], 1 ≤ u0.deg := by
        obtain ⟨hm, hreach⟩ := P23.sentinel_reach L₀ p x (n := rounds L₀ p x ∅) ha
        have hP : ∀ i ∈ insert 0 (insert x.t (∅ : Finset ℕ)), i ≤ x.t := by simp
        have hn : L₀.block.g + 2 ≤ L₀.block.c1WL := by change L₀.block.g + 2 ≤ 4 * (d + 1) + L₀.block.g; omega
        have hinit := P21.initial_span hm hr (le_trans (by decide : 1 ≤ 2) hg) hP
          (mem_insert_self ..) (mem_insert_of_mem (mem_insert_self ..)) hn
        obtain ⟨he, _, _, _⟩ := P21.split_segment hsp List.mem_cons_self hnw
        have hcb := (lemmaC_bound hinit hg (P21.final_of_reach hinit hg hreach he)).1
        exact fun u0 hu0 => (hcb u0 (hw_all.symm ▸ hu0)).2
      have hlenB : 1 ≤ B.stretch.length := by
        have := congrArg List.length (hpiv.symm.trans hstr); simp at this; omega
      have hsum_ge : ∀ ls : List (WWord d), (∀ u0 ∈ ls, 1 ≤ u0.deg) → ls.length ≤ (ls.map fun u0 => u0.deg).sum := by
        intro ls hls
        induction ls with
        | nil => simp
        | cons u0 ls ih =>
          simp only [List.length_cons, List.map_cons, List.sum_cons]
          have := hls u0 List.mem_cons_self; have := ih fun y hy => hls y (List.mem_cons_of_mem _ hy); omega
      have hge2 : 2 ≤ xI.2.recd.base.kDeg := by
        rw [IRec.kDeg, hstr₀, hterm₀, List.map_map]
        have hv01 := hk1 v0 (by simp)
        have hst_ge := hsum_ge B.stretch (fun u0 hu0 => hk1 u0 (List.mem_append_left _ hu0))
        change 2 ≤ (B.stretch.map fun u0 => u0.deg).sum + v0.deg
        omega
      omega
    rw [hemp, sum_empty]
  rw [if_pos hk2]
  have hk1 : 1 ≤ k := by omega
  -- Drop elements where `rawExactNoMulShort = 0`
  set Snz := S.filter fun xI => rawExactNoMulShort hd Q ε h p x w η a u zv xI.2 ≠ 0
  have hdrop : ∑ xI ∈ S, ‖rawExactNoMulShort hd Q ε h p x w η a u zv xI.2‖ *
        Real.exp (δOpt hd ε * ((footprint' L₀ x [xI.2]).card : ℝ)) =
      ∑ xI ∈ Snz, ‖rawExactNoMulShort hd Q ε h p x w η a u zv xI.2‖ *
        Real.exp (δOpt hd ε * ((footprint' L₀ x [xI.2]).card : ℝ)) := by
    rw [← sum_filter_add_sum_filter_not S (fun xI => rawExactNoMulShort hd Q ε h p x w η a u zv xI.2 ≠ 0)]
    have hz : ∑ xI ∈ S.filter (fun xI => ¬ rawExactNoMulShort hd Q ε h p x w η a u zv xI.2 ≠ 0),
        ‖rawExactNoMulShort hd Q ε h p x w η a u zv xI.2‖ *
          Real.exp (δOpt hd ε * ((footprint' L₀ x [xI.2]).card : ℝ)) = 0 :=
      sum_eq_zero fun xI hxI => by
        have h0 : rawExactNoMulShort hd Q ε h p x w η a u zv xI.2 = 0 := not_not.mp (mem_filter.mp hxI).2
        rw [h0, norm_zero, zero_mul]
    rw [hz, add_zero]
  rw [hdrop]
  -- Extract the geometric & analytic witness for every `xI ∈ Snz`
  have hSnz_geom : ∀ xI ∈ Snz,
      ∃ (s : Fin d) (bFlag : Bool) (r : ℕ) (A : List x.V),
        r ∈ Icc 1 (min (Fintype.card x.V) (G + (D0.layout hd ε).Dc + 2)) ∧
        (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, A) ∈ (cappedArms x w r).filter (fun c => c.1.val = j.val) ∧
        (∃ k' < j.val, SC.Hrel.G3Sh (fgeomOf x w) ((D0.layout hd ε).Dc - 1) j.val k' A) ∧
        xI.2.recd.base.tslot = s ∧
        xI.2.recd.base.rows.getLast?.map D4.mainLeg = some (A.map vEnc) ∧
        xI.2.recd.base.rows.getLast?.map RowD.alt =
          some (if h_alt = 0 then none else some (h_alt, bFlag)) := by
    intro xI hxI
    obtain ⟨hxS, hne0⟩ := mem_filter.mp hxI
    obtain ⟨hidx, hsp, hdec, hfp, hss, htm, _, _, hG, hh_eq⟩ := hS xI hxS
    obtain ⟨_, _, _, j0, front, _, q_back, path, alt, i_s, _, k_w, _, z_v,
      _, _, _, _, _, _, _, htm0, hpivs, _, hrows, _, hpath_arm, halt_ok, hz_path, _,
      hqb_phys, hqb_st, hqb_pos, hqb_slot, hqb_alt, _, hqb_leg, hqb_traj, hqb_nm, _, _, hisk, hk_lt, hz_str, hIeq, _⟩ :=
      singleShortStatic_part_structure hd L₀ p x hr hg w hidx hsp hdec hfp hss
    have hj0 : j0 = j.val := htm0.symm.trans htm
    subst hj0
    obtain ⟨h2, hcard_V, hSC_arm⟩ := arms_false_mem_SCLevels_arms x ht1 w hw j.isLt.le
      xI.2.recd.base.tslot hpath_arm
    set r := path.length - 1
    -- Nonzero `rawExactNoMulShort` implies `unitBefore q_back ≠ 0`
    have hub_ne : altAgy.unitBefore L₀ p x w η xI.2.recd q_back.1
        (.inr (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, xI.2.recd.base.tslot)) ≠ 0 := by
      intro hub0
      apply hne0
      have hind : D6.index x xI.2.recd q_back =
          some (.inr (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, xI.2.recd.base.tslot)) := by
        unfold D6.index D6.atFin
        rw [hqb_slot, hqb_nm, hqb_pos]
        simp [Nat.lt_succ_of_lt j.isLt, xI.2.recd.base.tslot.isLt]
      have hqb0 : unitFixedRowNoTermMul L₀ p x w hd η xI.2.recd q_back = 0 := by
        unfold unitFixedRowNoTermMul; rw [hind]; dsimp only; rw [hub0, mul_zero]
      unfold rawExactNoMulShort; dsimp only
      rw [hrows, List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
        hqb0, mul_zero, mul_zero, mul_zero, zero_mul]
    have hbound : r ≤ j.val - k_w + (D0.layout hd ε).Dc + 2 :=
      ShortGeo.length_le hd Q ε h p x ht1 w hw η xI.2.recd q_back.1 hqb_phys hqb_st
        ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ xI.2.recd.base.tslot path hqb_leg k_w hk_lt
        (by rw [hz_path]; exact hz_str) hub_ne
    have hG' : j.val - i_s = G := by rw [IRec.Gst, hpivs, htm] at hG; exact hG
    have hr_in : r ∈ Icc 1 (min (Fintype.card x.V) (G + (D0.layout hd ε).Dc + 2)) := mem_Icc.mpr ⟨by omega, by omega⟩
    -- Apply `OptShortGeom.static_short_mem_Jcap`!
    have hjcap : j.val ∈ SCGeom.Jcap (fgeomOf x w) L₀.Cm 0 r := by
      have hnd_p : path.Nodup := ((SCLevels.mem_arms x.P.GS).mp hSC_arm).1.2.1
      have htr_le : (D4.mainLeg q_back.1).length - 1 ≤ q_back.1.traj := by
        rw [hqb_leg, List.length_map, hqb_traj, legEdges_map_vEnc_card_of_nodup x hnd_p]
      have hlen_r : (D4.mainLeg q_back.1).length - 1 = r := by rw [hqb_leg, List.length_map]
      rw [← hlen_r]
      exact static_short_mem_Jcap hd Q ε h p x w hw η xI.2.recd q_back.1 (Or.inl hqb_phys) hqb_st
        ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ xI.2.recd.base.tslot hqb_pos htr_le hub_ne
    have hcap_mem : (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, path) ∈
        (cappedArms x w r).filter (fun c => c.1.val = j.val) :=
      mem_filter.mpr ⟨(mem_cappedArms_iff x w r _).mpr ⟨hjcap, hSC_arm⟩, rfl⟩
    -- Apply `OptShortGeom.stretch_hit_G3Sh`!
    have hlast_some : path.getLast? = some z_v := by
      have hne_p : path ≠ [] := by intro h0; simp [h0] at h2
      rw [List.getLast?_eq_some_getLast hne_p] at hz_path ⊢
      simpa using congrArg some hz_path
    obtain ⟨k', hk'lt, _, hg3⟩ := stretch_hit_G3Sh hd ε x w j.isLt.le hk_lt (by omega : 1 ≤ r)
      hSC_arm hlast_some hz_str
    have hrl : xI.2.recd.base.rows = front.map Prod.fst ++ [q_back.1] := by
      rw [hIeq, emit_nil_recd]; simp [D4.project]
    rw [hrl, List.getLast?_append_of_ne_nil _ (by simp)] at hh_eq
    have hh_val : (alt.map Prod.fst).getD 0 = h_alt := by
      have : (q_back.1.alt.map Prod.fst).getD 0 = h_alt := by simpa using hh_eq
      rwa [hqb_alt] at this
    -- Determine `bFlag : Bool` so `alt = if h_alt = 0 then none else some (h_alt, bFlag)`
    have hb_ex : ∃ bFlag : Bool, alt = if h_alt = 0 then none else some (h_alt, bFlag) := by
      rcases halt_ok with rfl | ⟨h', b', hh1, _, rfl⟩
      · simp only [Option.map_none, Option.getD_none] at hh_val
        exact ⟨false, by simp [← hh_val]⟩
      · simp only [Option.map_some, Option.getD_some] at hh_val
        subst hh_val
        exact ⟨b', by simp [show h' ≠ 0 by omega]⟩
    obtain ⟨bFlag, halt_eq⟩ := hb_ex
    refine ⟨xI.2.recd.base.tslot, bFlag, r, path, hr_in, hcap_mem, ⟨k', hk'lt, hg3⟩, rfl, ?_, ?_⟩
    · rw [hrl, List.getLast?_append_of_ne_nil _ (by simp)]; simp [hqb_leg]
    · rw [hrl, List.getLast?_append_of_ne_nil _ (by simp)]; simp [hqb_alt, halt_eq]
  -- Decompose `Snz` by `(s, bFlag, r, c ∈ cappedArms(r, j))`
  let wgt : P21.Path.Index d x.t × Part d x.t → ℝ := fun xI =>
    ‖rawExactNoMulShort hd Q ε h p x w η a u zv xI.2‖ *
      Real.exp (δOpt hd ε * ((footprint' L₀ x [xI.2]).card : ℝ))
  have hwgt_nn : ∀ xI, 0 ≤ wgt xI := fun _ => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
  set padB : ℕ := G + (D0.span d (D0.small hd ε) + 2 * L₀.block.g + 4) * k + l + (L₀.block.g + 1)
  have hfib_all :
      ∑ xI ∈ Snz, wgt xI ≤
      ∑ s : Fin d, ∑ bFlag : Bool, ∑ r ∈ Icc 1 (min (Fintype.card x.V) (G + (D0.layout hd ε).Dc + 2)),
        ∑ c ∈ (cappedArms x w r).filter (fun c => c.1.val = j.val),
          ∑ xI ∈ Snz.filter (fun xI =>
              xI.2.recd.base.tslot = s ∧
              xI.2.recd.base.rows.getLast?.map D4.mainLeg = some (c.2.map vEnc) ∧
              xI.2.recd.base.rows.getLast?.map RowD.alt =
                some (if h_alt = 0 then none else some (h_alt, bFlag))),
            wgt xI := by
    have h1 := sum_le_sum_filter_of_exists Snz (univ : Finset (Fin d))
      (fun s xI => xI.2.recd.base.tslot = s) wgt hwgt_nn fun xI hxI =>
        ⟨xI.2.recd.base.tslot, mem_univ _, rfl⟩
    refine h1.trans (sum_le_sum fun s _ => ?_)
    have h2 := sum_le_sum_filter_of_exists (Snz.filter fun xI => xI.2.recd.base.tslot = s)
      (univ : Finset Bool)
      (fun bFlag xI => xI.2.recd.base.rows.getLast?.map RowD.alt =
        some (if h_alt = 0 then none else some (h_alt, bFlag))) wgt hwgt_nn fun xI hxI => by
        obtain ⟨_, bFlag, _, _, _, _, _, _, _, halt_eq⟩ := hSnz_geom xI (mem_filter.mp hxI).1
        exact ⟨bFlag, mem_univ _, halt_eq⟩
    refine h2.trans (sum_le_sum fun bFlag _ => ?_)
    have h3 := sum_le_sum_filter_of_exists
      ((Snz.filter fun xI => xI.2.recd.base.tslot = s).filter fun xI =>
        xI.2.recd.base.rows.getLast?.map RowD.alt =
          some (if h_alt = 0 then none else some (h_alt, bFlag)))
      (Icc 1 (min (Fintype.card x.V) (G + (D0.layout hd ε).Dc + 2)))
      (fun r xI => xI.2.recd.base.rows.getLast?.map (fun q => (D4.mainLeg q).length - 1) = some r)
      wgt hwgt_nn fun xI hxI => by
        obtain ⟨_, _, r, A, hr_in, hcap, _, _, hleg_eq, _⟩ := hSnz_geom xI (mem_filter.mp (mem_filter.mp hxI).1).1
        have hlenA := ((SCLevels.mem_arms x.P.GS).mp ((mem_cappedArms_iff x w r _).mp (mem_filter.mp hcap).1).2).2
        refine ⟨r, hr_in, ?_⟩
        cases hlast : xI.2.recd.base.rows.getLast? with
        | none => simp [hlast] at hleg_eq
        | some q =>
          simp only [hlast, Option.map_some, Option.some.injEq] at hleg_eq ⊢
          rw [hleg_eq, List.length_map, hlenA]; omega
    refine h3.trans (sum_le_sum fun r _ => ?_)
    have h4 := sum_le_sum_filter_of_exists
      (((Snz.filter fun xI => xI.2.recd.base.tslot = s).filter fun xI =>
        xI.2.recd.base.rows.getLast?.map RowD.alt =
          some (if h_alt = 0 then none else some (h_alt, bFlag))).filter fun xI =>
            xI.2.recd.base.rows.getLast?.map (fun q => (D4.mainLeg q).length - 1) = some r)
      ((cappedArms x w r).filter fun c => c.1.val = j.val)
      (fun c xI => xI.2.recd.base.rows.getLast?.map D4.mainLeg = some (c.2.map vEnc))
      wgt hwgt_nn fun xI hxI => by
        have hx1 := (mem_filter.mp hxI).1
        have hr_eq := (mem_filter.mp hxI).2
        have hxnz := (mem_filter.mp (mem_filter.mp hx1).1).1
        obtain ⟨_, _, r', A, _, hcap, _, _, hleg_eq, _⟩ := hSnz_geom xI hxnz
        have hlenA := ((SCLevels.mem_arms x.P.GS).mp ((mem_cappedArms_iff x w r' _).mp (mem_filter.mp hcap).1).2).2
        have hrr' : r' = r := by
          cases hlast : xI.2.recd.base.rows.getLast? with
          | none => simp [hlast] at hleg_eq
          | some q =>
            simp only [hlast, Option.map_some, Option.some.injEq] at hleg_eq hr_eq
            rw [hleg_eq, List.length_map, hlenA] at hr_eq; omega
        subst hrr'
        exact ⟨(⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, A), hcap, hleg_eq⟩
    refine h4.trans (sum_le_sum fun c _ => ?_)
    refine sum_le_sum_of_subset_of_nonneg (fun xI hxI => ?_) (fun xI _ _ => hwgt_nn xI)
    simp only [mem_filter] at hxI ⊢
    exact ⟨hxI.1.1.1.1, hxI.1.1.1.2, hxI.2, hxI.1.1.2⟩
  -- Bound each fixed `(s, bFlag, r, c)` fiber via `profile_weighted_sum_tilted_le`!
  have hfiber_bd (s : Fin d) (bFlag : Bool) (r : ℕ) (hr_in : r ∈ Icc 1 (min (Fintype.card x.V) (G + (D0.layout hd ε).Dc + 2)))
      (c : Fin (x.t + 1) × List x.V) (hc : c ∈ (cappedArms x w r).filter fun c => c.1.val = j.val) :
      ∑ xI ∈ Snz.filter (fun xI =>
          xI.2.recd.base.tslot = s ∧
          xI.2.recd.base.rows.getLast?.map D4.mainLeg = some (c.2.map vEnc) ∧
          xI.2.recd.base.rows.getLast?.map RowD.alt =
            some (if h_alt = 0 then none else some (h_alt, bFlag))),
        wgt xI ≤
      (d : ℝ) * SCAn.A20.a20C (D6.Grid L₀ p x).ε0 * altAgy.outputConst d * C_altDiff hd ε h *
        Real.exp (D0.small hd ε + D0.tube hd ε h) *
        (optPref hd ε h * Real.exp (δOpt hd ε * ((L₀.block.g + 1 : ℕ) : ℝ))) *
        (D0.tube hd ε h * optDegBase4a hd ε h) ^ k *
        (optLRate4a hd ε) ^ l * (optGRate4a hd ε) ^ G *
        Real.exp (-(cAlt d / 2 * (h_alt : ℝ))) *
        (Real.exp (ConcreteCA1.L.gammaT ^ 2 / 256 * Real.log d * (r : ℝ)) *
          (((d : ℝ)⁻¹) ^ r *
            (((range j.val).filter fun k' =>
              SC.Hrel.G3Sh (fgeomOf x w) ((D0.layout hd ε).Dc - 1) j.val k' c.2).card : ℝ))) := by
    set Sf := Snz.filter (fun xI =>
      xI.2.recd.base.tslot = s ∧
      xI.2.recd.base.rows.getLast?.map D4.mainLeg = some (c.2.map vEnc) ∧
      xI.2.recd.base.rows.getLast?.map RowD.alt =
        some (if h_alt = 0 then none else some (h_alt, bFlag)))
    by_cases hSf_ne : Sf.Nonempty
    swap
    · rw [Finset.not_nonempty_iff_eq_empty.mp hSf_ne, sum_empty]
      have hε0 := Outer.eps_pos hd Q ε h p x
      have ha20 := zero_le_one.trans (SCAn.A20.one_le_a20C hε0)
      have hout := altAgy.outputConst_nonneg d
      have hcd := (C_altDiff_pos hd ε h).le
      have hp := (optPref_pos hd ε h).le
      have hdb := optDegBase4a_nonneg hd ε h
      have htb := (D0.tube_pos hd ε h).le
      have hL := (optLRate4a_pos hd ε).le
      have hG := (optGRate4a_pos hd ε).le
      positivity
    -- Since `Sf.Nonempty`, `c.2` witnesses `G3Sh` at some `k' < j.val`, so `1 ≤ card`!
    have hcard_g3_ge1 : (1 : ℝ) ≤ (((range j.val).filter fun k' =>
        SC.Hrel.G3Sh (fgeomOf x w) ((D0.layout hd ε).Dc - 1) j.val k' c.2).card : ℝ) := by
      obtain ⟨xI₀, hxI₀⟩ := hSf_ne
      obtain ⟨hxnz, _, hleg₀, _⟩ := mem_filter.mp hxI₀
      obtain ⟨_, _, _, A₀, _, _, ⟨k', hk'lt, hg3⟩, _, hlegA₀, _⟩ := hSnz_geom xI₀ hxnz
      have hA_eq : A₀ = c.2 := by
        have h1 : A₀.map vEnc = c.2.map vEnc := Option.some.inj (hlegA₀.symm.trans hleg₀)
        have h2 := congrArg (List.map (vDec x.P)) h1
        simpa only [List.map_map, Function.comp_def, ConcreteC.vDec_vEnc, List.map_id'] using h2
      subst hA_eq
      exact_mod_cast (Finset.card_pos.mpr ⟨k', mem_filter.mpr ⟨mem_range.mpr hk'lt, hg3⟩⟩)
    have hr1 : 1 ≤ r := (mem_Icc.mp hr_in).1
    have hclen : c.2.length = r + 1 :=
      ((SCLevels.mem_arms x.P.GS).mp ((mem_cappedArms_iff x w r c).mp (mem_filter.mp hc).1).2).2
    -- Split `Sf` by `z ∈ P12.profiles hd ε h k l G`
    have h1 : ∑ xI ∈ Sf, wgt xI ≤
        ∑ z ∈ P12.profiles hd ε h k l G, ∑ xI ∈ Sf.filter (fun xI => P12.FitsProfile xI.2 z), wgt xI :=
      sum_le_sum_filter_of_exists Sf (P12.profiles hd ε h k l G)
        (fun z xI => P12.FitsProfile xI.2 z) wgt hwgt_nn fun xI hxI => by
          obtain ⟨hidx, hsp, _, _, hss, _, hk', hl', hG', _⟩ := hS xI (mem_filter.mp (mem_filter.mp hxI).1).1
          obtain ⟨_, z, hz, hfit⟩ := free_has_profile hd Q ε h p x hr ⟨hidx, hsp, by rw [hss.1.1]; decide⟩
          rw [hk', hl', hG'] at hz
          exact ⟨z, hz, hfit⟩
    set F_geom : ℝ := (d : ℝ) * SCAn.A20.a20C (D6.Grid L₀ p x).ε0 * altAgy.outputConst d * C_altDiff hd ε h *
      Real.exp (D0.small hd ε + D0.tube hd ε h) *
      Real.exp (-(cAlt d / 2 * (h_alt : ℝ))) *
      (Real.exp (ConcreteCA1.L.gammaT ^ 2 / 256 * Real.log d * (r : ℝ)) * ((d : ℝ)⁻¹) ^ r)
    have hF_nn : 0 ≤ F_geom := by
      unfold F_geom
      have := zero_le_one.trans (SCAn.A20.one_le_a20C (Outer.eps_pos hd Q ε h p x))
      have := altAgy.outputConst_nonneg d
      have := (C_altDiff_pos hd ε h).le
      positivity
    have hz_bd (z : Profile d) (_ : z ∈ P12.profiles hd ε h k l G) :
        ∑ xI ∈ Sf.filter (fun xI => P12.FitsProfile xI.2 z), wgt xI ≤
        P12.altCodex.routeCount hd Q ε h k z *
          P12.altCodex.scale d k (2 * (k - (z.1 + 1)) + 1) l *
          (∏ i : Fin z.1, ((d : ℝ) - 1) * |D0.proj5 hd ε| *
            ((d : ℝ)⁻¹ * Real.exp (D0.early hd ε)) ^ (z.2.2.2.1 i)) *
          Real.exp ((D0.small hd ε / 2 + δOpt hd ε) * (padB : ℝ) +
            D0.tube hd ε h * ((2 * k + l + padB : ℕ) : ℝ)) *
          (D0.tube hd ε h) ^ k * F_geom := by
      set Sz := Sf.filter (fun xI => P12.FitsProfile xI.2 z)
      have hinj : Set.InjOn Prod.fst (Sz : Set (P21.Path.Index d x.t × Part d x.t)) := by
        intro x₁ hx₁ x₂ hx₂ heq
        obtain ⟨hx₁f, _⟩ := mem_filter.mp hx₁
        obtain ⟨hx₂f, _⟩ := mem_filter.mp hx₂
        obtain ⟨hx₁nz, hs₁, hleg₁, halt₁⟩ := mem_filter.mp hx₁f
        obtain ⟨hx₂nz, hs₂, hleg₂, halt₂⟩ := mem_filter.mp hx₂f
        obtain ⟨hidx₁, hsp₁, hdec₁, hfp₁, hss₁, _, _, _, _, _⟩ := hS x₁ (mem_filter.mp hx₁nz).1
        obtain ⟨hidx₂, hsp₂, hdec₂, hfp₂, hss₂, _, _, _, _, _⟩ := hS x₂ (mem_filter.mp hx₂nz).1
        exact Prod.ext heq (singleShortStatic_unique_of_idx_slot_path_alt hd L₀ p x hr hg w hidx₂
          (heq ▸ hsp₁) hsp₂ hdec₁ hdec₂ hfp₁ hfp₂ hss₁ hss₂ (hs₁.trans hs₂.symm)
          (hleg₁.trans hleg₂.symm) (halt₁.trans halt₂.symm))
      have hcard_le : (Sz.card : ℝ) ≤ P12.altCodex.routeCount hd Q ε h k z := by
        rw [← Finset.card_image_of_injOn hinj]
        refine free_count_routes_tmark hd Q ε h p x hr ht (j := j.val) (k := k) (z := z)
          (Sz.image Prod.fst) fun idx0 hidx0 => ?_
        obtain ⟨xI, hxI, rfl⟩ := mem_image.mp hidx0
        obtain ⟨hxIf, hfit⟩ := mem_filter.mp hxI
        obtain ⟨hidx, hsp, _, _, hss, htm, hk', _, _, _⟩ := hS xI (mem_filter.mp (mem_filter.mp hxIf).1).1
        exact ⟨xI.2, ⟨hidx, hsp, by rw [hss.1.1]; decide⟩, htm, hk', hfit⟩
      -- Pointwise bound on every `xI ∈ Sz`
      have hterm : ∀ xI ∈ Sz, wgt xI ≤
          (D0.tube hd ε h) ^ k *
            P12.altCodex.scale d k (2 * (k - (z.1 + 1)) + 1) l *
            (∏ i : Fin z.1, ((d : ℝ) - 1) * |D0.proj5 hd ε| *
              ((d : ℝ)⁻¹ * Real.exp (D0.early hd ε)) ^ (z.2.2.2.1 i)) *
            Real.exp ((D0.small hd ε / 2 + δOpt hd ε) * (padB : ℝ) +
              D0.tube hd ε h * ((2 * k + l + padB : ℕ) : ℝ)) * F_geom := by
        intro xI hxI
        obtain ⟨hxIf, hfit⟩ := mem_filter.mp hxI
        obtain ⟨hxInz, hs_eq, hleg_eq, halt_eq⟩ := mem_filter.mp hxIf
        obtain ⟨hidx, hsp, hdec, hfp, hss, htm, hk', hl', hG', hh_eq⟩ := hS xI (mem_filter.mp hxInz).1
        obtain ⟨hF, _, _, j0, front, _, q_back, path, alt, _, _, _, _, _,
          _, _, _, _, _, _, _, htm0, _, _, hrows, _, _, _, _, _,
          hqb_phys, hqb_st, hqb_pos, hqb_slot, hqb_alt, _, hqb_leg, _, hqb_nm, _, _, _, _, _, hIeq, _⟩ :=
          singleShortStatic_part_structure hd L₀ p x hr hg w hidx hsp hdec hfp hss
        have hIint : xI.2.intrinsic = xI.2.hist.src.degree p.R := by rw [hIeq, emit_nil_intrinsic]; rfl
        have hdeg_tot := (free_bounds hd Q ε h p x hr ht hF hfit hk' hIint).2.2.2.2.2
        have hpad_le : (xI.2.recd.base.pad L₀.block.toV1).card ≤ padB := by
          have := free_pad_card_le hd Q ε h p x hr hF
          dsimp only at this; rwa [hk', hl', hG'] at this
        have hrl : xI.2.recd.base.rows = front.map Prod.fst ++ [q_back.1] := by
          rw [hIeq, emit_nil_recd]; simp [D4.project]
        have hr_eq : (xI.2.recd.base.rows.getLast?.map fun q => (D4.mainLeg q).length - 1) = some r := by
          cases hlast : xI.2.recd.base.rows.getLast? with
          | none => simp [hlast] at hleg_eq
          | some q =>
            simp only [hlast, Option.map_some, Option.some.injEq] at hleg_eq ⊢
            rw [hleg_eq, List.length_map, hclen]; omega
        have hleg_len : (D4.mainLeg q_back.1).length - 2 = r - 1 := by
          rw [hrl, List.getLast?_append_of_ne_nil _ (by simp)] at hleg_eq
          have : D4.mainLeg q_back.1 = c.2.map vEnc := by simpa using hleg_eq
          rw [this, List.length_map, hclen]; omega
        have halt_fst : (q_back.1.alt.map Prod.fst).getD 0 = h_alt := by
          rw [hrl, List.getLast?_append_of_ne_nil _ (by simp)] at hh_eq
          simpa using hh_eq
        -- 1. `mon`
        have hmon : ‖mon (D8.uGrade [xI.2]) u‖ ≤ (D0.tube hd ε h) ^ k := by
          have hug : D8.uGrade [xI.2] = xI.2.intrinsic := by simp [D8.uGrade]
          rw [hug]; unfold mon
          rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, ← hdeg_tot]
          unfold degTotal; rw [pow_add, pow_add]
          have hρ0 : 0 ≤ D0.tube hd ε h := (D0.tube_pos hd ε h).le
          exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hu 0) _)
            (pow_le_pow_left₀ (norm_nonneg _) (hu 1) _) (by positivity) (by positivity))
            (pow_le_pow_left₀ (norm_nonneg _) (hu 2) _) (by positivity) (by positivity)
        -- 2. `z ^ zGrade`
        have hzpow : ‖zv ^ D8.zGrade [xI.2]‖ ≤
            Real.exp (D0.tube hd ε h * ((2 * k + l + padB : ℕ) : ℝ)) *
              Real.exp (D0.tube hd ε h * (r : ℝ)) *
              Real.exp (D0.tube hd ε h) * Real.exp (D0.tube hd ε h * (h_alt : ℝ)) := by
          have hzg : D8.zGrade [xI.2] = xI.2.cost := by simp [D8.zGrade]
          have hcost := singleShortStatic_cost_le hd Q ε h p x hr ht w hidx hsp hdec hfp hss hfit hr_eq hh_eq
          dsimp only at hcost; rw [hk', hl', hG'] at hcost
          rw [hzg, norm_pow, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          have h1 : ‖zv‖ ^ xI.2.cost ≤ Real.exp ((xI.2.cost : ℝ) * D0.tube hd ε h) := by
            rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (norm_nonneg _) hzv _
          refine h1.trans (Real.exp_le_exp.mpr ?_)
          have hcr : (xI.2.cost : ℝ) ≤ ((2 * k + l + padB : ℕ) : ℝ) + (r : ℝ) + 1 + (h_alt : ℝ) := by
            exact_mod_cast hcost
          rw [mul_comm (xI.2.cost : ℝ)]
          simpa only [mul_add, mul_one] using
            mul_le_mul_of_nonneg_left hcr (D0.tube_pos hd ε h).le
        -- 3. `D9.replay`
        have hrep := free_replay_cap hd Q ε h p x hr w
          (Readers.atTail L₀ p x η a (P8.basePoint L₀ p x).2.2.2) hF hfit
        rw [hk', hl'] at hrep
        -- 4. `D8.coverFactor`
        have hcov : ‖D8.coverFactor L₀ p x w (Readers.atTail L₀ p x η a (P8.basePoint L₀ p x).2.2.2) xI.2‖ ≤
            SCAn.A20.a20C (D6.Grid L₀ p x).ε0 * Real.exp (D0.small hd ε) *
              Real.exp ((D0.small hd ε / 2) * (padB : ℝ)) *
              Real.exp ((D0.small hd ε / 2) * (r : ℝ)) := by
          have h1 := singleShortStatic_cover_norm hd Q ε h p x hr w (Readers.atTail L₀ p x η a (P8.basePoint L₀ p x).2.2.2) hidx hsp hdec hfp hss hr_eq
          dsimp only at h1
          refine h1.trans ?_
          rw [mul_assoc (SCAn.A20.a20C _), mul_assoc (SCAn.A20.a20C _),
            ← Real.exp_add, ← Real.exp_add]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
            (zero_le_one.trans (SCAn.A20.one_le_a20C (Outer.eps_pos hd Q ε h p x)))
          have hp_r : ((xI.2.recd.base.pad L₀.block.toV1).card : ℝ) ≤ (padB : ℝ) := Nat.cast_le.mpr hpad_le
          push_cast
          linarith only [mul_le_mul_of_nonneg_left hp_r (D0.small_pos hd h).le]
        -- 5. `Copies.fixed`
        have hfix : ‖∏ j' : Fin x.t, Copies.fixed Q (ReplayScale.owners L₀ p [xI.2] j')‖ ≤ 1 := by
          rw [norm_prod]
          exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => Copies.fixed_bound Q hd _)
        -- 6. Front `.stop` product
        have hfront := singleShortStatic_stop_prod_le hd Q ε h p x hr w η hidx hsp hdec hfp hss hfit hrows
        -- 7. Back `.phys` `.static` bound from `OptShortGeom.unitAtDepth_short_sharp_le`!
        have hback : ‖unitFixedRowNoTermMul L₀ p x w hd η xI.2.recd q_back‖ ≤
            altAgy.outputConst d * C_altDiff hd ε h *
              SC.Proj.dpow (d - 1) (ConcreteCA1.L.alphaK5T d (D0.small hd ε) * (1 - etaAlt) * ((r - 1 : ℕ) : ℝ)) *
              Real.exp (-(cAlt d * (h_alt : ℝ))) := by
          unfold unitFixedRowNoTermMul
          cases hind : D6.index x xI.2.recd q_back with
          | none =>
            rw [norm_zero]
            exact mul_nonneg (mul_nonneg (mul_nonneg (altAgy.outputConst_nonneg d) (C_altDiff_pos hd ε h).le)
              (SC.Proj.dpow_nonneg _ _)) (Real.exp_pos _).le
          | some idx' =>
            dsimp only
            rw [if_neg (by rw [hqb_phys]; decide), one_mul]
            have hidx_inr : idx' = .inr (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, s) := by
              have h1 : D6.index x xI.2.recd q_back = some (.inr (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, s)) := by
                unfold D6.index D6.atFin
                rw [hqb_slot, hqb_nm, hqb_pos, htm0.symm.trans htm, hs_eq]
                simp [Nat.lt_succ_of_lt j.isLt, s.isLt]
              exact Option.some.inj (hind.symm.trans h1)
            subst hidx_inr
            unfold altAgy.unitBefore
            have hsh_f : (D6.actual x w L₀ (D6.observed x L₀ p η).status).short
                (.inr (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, s)) = false := rfl
            simp only [hqb_phys, hsh_f, Bool.false_eq_true, ↓reduceIte, hqb_st, SC.KID.RowSplitKind.termVal]
            split_ifs
            · simpa only [hleg_len, halt_fst] using
                unitAtDepth_short_sharp_le hd Q ε h p x ht1 w hw η hη xI.2.recd q_back.1
                  (Or.inl hqb_phys) (.inr (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, s)) _
            · simpa only [hleg_len, halt_fst] using
                unitAtDepth_short_sharp_le hd Q ε h p x ht1 w hw η hη xI.2.recd q_back.1
                  (Or.inl hqb_phys) (.inr (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, s)) _
        -- 8. Footprint tilt `exp (δOpt * |footprint'|)`
        have hfp_exp : Real.exp (δOpt hd ε * ((footprint' L₀ x [xI.2]).card : ℝ)) ≤
            Real.exp (δOpt hd ε * (padB : ℝ)) * Real.exp (δOpt hd ε * (h_alt : ℝ)) := by
          have hfc := singleShortStatic_footprint_card_le hd Q ε h p x hr w hidx hsp hdec hfp hss hh_eq
          dsimp only at hfc; rw [hk', hl', hG'] at hfc
          rw [← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have hfc_r : ((footprint' L₀ x [xI.2]).card : ℝ) ≤ (padB : ℝ) + (h_alt : ℝ) := by
            exact_mod_cast hfc
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left hfc_r (δOpt_pos hd ε h).le
        -- Combine all 8 factors and apply `k6_dpow_absorb_le` + `tube_le_cAlt_div_four` + `δOpt_le_cAlt_div_four`!
        have hcomb_r := k6_dpow_absorb_le hd ε h hr1
        have hcomb_h : Real.exp (-(cAlt d * (h_alt : ℝ))) *
            Real.exp (D0.tube hd ε h * (h_alt : ℝ)) * Real.exp (δOpt hd ε * (h_alt : ℝ)) ≤
            Real.exp (-(cAlt d / 2 * (h_alt : ℝ))) := by
          rw [← Real.exp_add, ← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have ht4 := tube_le_cAlt_div_four hd ε h
          have hd4 := δOpt_le_cAlt_div_four hd ε h
          have hn : (0 : ℝ) ≤ (h_alt : ℝ) := Nat.cast_nonneg _
          linarith only [mul_le_mul_of_nonneg_right ht4 hn,
            mul_le_mul_of_nonneg_right hd4 hn]
        have hprod_nn : 0 ≤ ∏ i : Fin z.1,
            ((d : ℝ) - 1) * |D0.proj5 hd ε| * ((d : ℝ)⁻¹ * Real.exp (D0.early hd ε)) ^ (z.2.2.2.1 i) :=
          prod_nonneg fun _ _ => mul_nonneg (mul_nonneg (by linarith only [show (2 : ℝ) ≤ d by exact_mod_cast hd]) (abs_nonneg _)) (by positivity)
        have hsc_nn : 0 ≤ P12.altCodex.scale d k (2 * (k - (z.1 + 1)) + 1) l := by
          unfold P12.altCodex.scale; have := (thetaW_pos hd).le; have := zero_le_one.trans (stagePrice_one d); positivity
        have ha20_nn : 0 ≤ SCAn.A20.a20C (D6.Grid L₀ p x).ε0 :=
          zero_le_one.trans (SCAn.A20.one_le_a20C (Outer.eps_pos hd Q ε h p x))
        have hout_nn : 0 ≤ altAgy.outputConst d := altAgy.outputConst_nonneg d
        have hcd_nn : 0 ≤ C_altDiff hd ε h := (C_altDiff_pos hd ε h).le
        have htb0 : 0 ≤ (D0.tube hd ε h) ^ k := pow_nonneg (D0.tube_pos hd ε h).le k
        unfold wgt rawExactNoMulShort
        dsimp only
        rw [hrows, List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
          norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul]
        have hdp := SC.Proj.dpow_nonneg (d - 1) (ConcreteCA1.L.alphaK5T d (D0.small hd ε) * (1 - etaAlt) * ((r - 1 : ℕ) : ℝ))
        have hstep1 :
            ‖mon (D8.uGrade [xI.2]) u‖ * ‖zv ^ D8.zGrade [xI.2]‖ *
              (‖D9.replay L₀ p x w (Readers.atTail L₀ p x η a (P8.basePoint L₀ p x).2.2.2) true xI.2‖ *
                ‖D8.coverFactor L₀ p x w (Readers.atTail L₀ p x η a (P8.basePoint L₀ p x).2.2.2) xI.2‖ *
                (‖(front.map fun q => unitFixedRowNoTermMul L₀ p x w hd η xI.2.recd q).prod‖ *
                  ‖unitFixedRowNoTermMul L₀ p x w hd η xI.2.recd q_back‖)) *
              ‖∏ k' : Fin x.t, Copies.fixed Q (ReplayScale.owners L₀ p [xI.2] k')‖ *
              Real.exp (δOpt hd ε * ((footprint' L₀ x [xI.2]).card : ℝ)) ≤
            ((D0.tube hd ε h) ^ k *
              (Real.exp (D0.tube hd ε h * ((2 * k + l + padB : ℕ) : ℝ)) *
                Real.exp (D0.tube hd ε h * (r : ℝ)) * Real.exp (D0.tube hd ε h) *
                Real.exp (D0.tube hd ε h * (h_alt : ℝ)))) *
              (P12.altCodex.scale d k (2 * (k - (z.1 + 1)) + 1) l *
                (SCAn.A20.a20C (D6.Grid L₀ p x).ε0 * Real.exp (D0.small hd ε) *
                  Real.exp ((D0.small hd ε / 2) * (padB : ℝ)) * Real.exp ((D0.small hd ε / 2) * (r : ℝ))) *
                ((∏ i : Fin z.1, ((d : ℝ) - 1) * |D0.proj5 hd ε| *
                    ((d : ℝ)⁻¹ * Real.exp (D0.early hd ε)) ^ (z.2.2.2.1 i)) *
                  (altAgy.outputConst d * C_altDiff hd ε h *
                    SC.Proj.dpow (d - 1) (ConcreteCA1.L.alphaK5T d (D0.small hd ε) * (1 - etaAlt) * ((r - 1 : ℕ) : ℝ)) *
                    Real.exp (-(cAlt d * (h_alt : ℝ)))))) * 1 *
              (Real.exp (δOpt hd ε * (padB : ℝ)) * Real.exp (δOpt hd ε * (h_alt : ℝ))) := by
          gcongr <;> positivity
        refine hstep1.trans ?_
        -- Regroup so `hcomb_r` and `hcomb_h` apply directly
        have hregroup :
            ((D0.tube hd ε h) ^ k *
              (Real.exp (D0.tube hd ε h * ((2 * k + l + padB : ℕ) : ℝ)) *
                Real.exp (D0.tube hd ε h * (r : ℝ)) * Real.exp (D0.tube hd ε h) *
                Real.exp (D0.tube hd ε h * (h_alt : ℝ)))) *
              (P12.altCodex.scale d k (2 * (k - (z.1 + 1)) + 1) l *
                (SCAn.A20.a20C (D6.Grid L₀ p x).ε0 * Real.exp (D0.small hd ε) *
                  Real.exp ((D0.small hd ε / 2) * (padB : ℝ)) * Real.exp ((D0.small hd ε / 2) * (r : ℝ))) *
                ((∏ i : Fin z.1, ((d : ℝ) - 1) * |D0.proj5 hd ε| *
                    ((d : ℝ)⁻¹ * Real.exp (D0.early hd ε)) ^ (z.2.2.2.1 i)) *
                  (altAgy.outputConst d * C_altDiff hd ε h *
                    SC.Proj.dpow (d - 1) (ConcreteCA1.L.alphaK5T d (D0.small hd ε) * (1 - etaAlt) * ((r - 1 : ℕ) : ℝ)) *
                    Real.exp (-(cAlt d * (h_alt : ℝ)))))) * 1 *
              (Real.exp (δOpt hd ε * (padB : ℝ)) * Real.exp (δOpt hd ε * (h_alt : ℝ))) =
            ((D0.tube hd ε h) ^ k * P12.altCodex.scale d k (2 * (k - (z.1 + 1)) + 1) l *
              (∏ i : Fin z.1, ((d : ℝ) - 1) * |D0.proj5 hd ε| *
                ((d : ℝ)⁻¹ * Real.exp (D0.early hd ε)) ^ (z.2.2.2.1 i)) *
              Real.exp ((D0.small hd ε / 2 + δOpt hd ε) * (padB : ℝ) +
                D0.tube hd ε h * ((2 * k + l + padB : ℕ) : ℝ)) *
              SCAn.A20.a20C (D6.Grid L₀ p x).ε0 * altAgy.outputConst d * C_altDiff hd ε h *
              Real.exp (D0.small hd ε + D0.tube hd ε h)) *
            ((SC.Proj.dpow (d - 1) (ConcreteCA1.L.alphaK5T d (D0.small hd ε) * (1 - etaAlt) * ((r - 1 : ℕ) : ℝ)) *
                Real.exp ((D0.small hd ε / 2 + D0.tube hd ε h) * (r : ℝ))) *
              (Real.exp (-(cAlt d * (h_alt : ℝ))) * Real.exp (D0.tube hd ε h * (h_alt : ℝ)) *
                Real.exp (δOpt hd ε * (h_alt : ℝ)))) := by
          have he1 : Real.exp (D0.small hd ε) * Real.exp (D0.tube hd ε h) =
              Real.exp (D0.small hd ε + D0.tube hd ε h) := (Real.exp_add _ _).symm
          have he2 : Real.exp ((D0.small hd ε / 2) * (r : ℝ)) * Real.exp (D0.tube hd ε h * (r : ℝ)) =
              Real.exp ((D0.small hd ε / 2 + D0.tube hd ε h) * (r : ℝ)) := by
            rw [← Real.exp_add]; congr 1; ring
          have he3 : Real.exp ((D0.small hd ε / 2) * (padB : ℝ)) * Real.exp (δOpt hd ε * (padB : ℝ)) *
              Real.exp (D0.tube hd ε h * ((2 * k + l + padB : ℕ) : ℝ)) =
              Real.exp ((D0.small hd ε / 2 + δOpt hd ε) * (padB : ℝ) +
                D0.tube hd ε h * ((2 * k + l + padB : ℕ) : ℝ)) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          rw [← he1, ← he2, ← he3]; ring
        rw [hregroup]
        have hmid_nn : 0 ≤ (D0.tube hd ε h) ^ k * P12.altCodex.scale d k (2 * (k - (z.1 + 1)) + 1) l *
            (∏ i : Fin z.1, ((d : ℝ) - 1) * |D0.proj5 hd ε| *
              ((d : ℝ)⁻¹ * Real.exp (D0.early hd ε)) ^ (z.2.2.2.1 i)) *
            Real.exp ((D0.small hd ε / 2 + δOpt hd ε) * (padB : ℝ) +
              D0.tube hd ε h * ((2 * k + l + padB : ℕ) : ℝ)) *
            SCAn.A20.a20C (D6.Grid L₀ p x).ε0 * altAgy.outputConst d * C_altDiff hd ε h *
            Real.exp (D0.small hd ε + D0.tube hd ε h) := by positivity
        have hmul2 := mul_le_mul hcomb_r hcomb_h (by positivity) (by positivity)
        exact (mul_le_mul_of_nonneg_left hmul2 hmid_nn).trans (le_of_eq (by unfold F_geom; ring))
      have hfac_nn : 0 ≤ (D0.tube hd ε h) ^ k *
          P12.altCodex.scale d k (2 * (k - (z.1 + 1)) + 1) l *
          (∏ i : Fin z.1, ((d : ℝ) - 1) * |D0.proj5 hd ε| *
            ((d : ℝ)⁻¹ * Real.exp (D0.early hd ε)) ^ (z.2.2.2.1 i)) *
          Real.exp ((D0.small hd ε / 2 + δOpt hd ε) * (padB : ℝ) +
            D0.tube hd ε h * ((2 * k + l + padB : ℕ) : ℝ)) * F_geom := by
        have hsc : 0 ≤ P12.altCodex.scale d k (2 * (k - (z.1 + 1)) + 1) l := by
          unfold P12.altCodex.scale; have := (thetaW_pos hd).le; have := zero_le_one.trans (stagePrice_one d); positivity
        have hpr : 0 ≤ ∏ i : Fin z.1, ((d : ℝ) - 1) * |D0.proj5 hd ε| *
            ((d : ℝ)⁻¹ * Real.exp (D0.early hd ε)) ^ (z.2.2.2.1 i) :=
          prod_nonneg fun _ _ => mul_nonneg (mul_nonneg (by linarith only [show (2 : ℝ) ≤ d by exact_mod_cast hd]) (abs_nonneg _)) (by positivity)
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (D0.tube_pos hd ε h).le _) hsc) hpr)
          (Real.exp_pos _).le) hF_nn
      calc ∑ xI ∈ Sz, wgt xI ≤ ∑ _xI ∈ Sz, _ := sum_le_sum hterm
        _ = (Sz.card : ℝ) * _ := by rw [sum_const, nsmul_eq_mul]
        _ ≤ P12.altCodex.routeCount hd Q ε h k z * _ := mul_le_mul_of_nonneg_right hcard_le hfac_nn
        _ = _ := by ring
    refine (h1.trans (sum_le_sum hz_bd)).trans ?_
    have hprof := profile_weighted_sum_tilted_le hd Q ε h (k := k) (l := l) (G := G) hk1
    dsimp only at hprof
    have hfact : ∑ z ∈ P12.profiles hd ε h k l G,
        P12.altCodex.routeCount hd Q ε h k z *
          P12.altCodex.scale d k (2 * (k - (z.1 + 1)) + 1) l *
          (∏ i : Fin z.1, ((d : ℝ) - 1) * |D0.proj5 hd ε| *
            ((d : ℝ)⁻¹ * Real.exp (D0.early hd ε)) ^ (z.2.2.2.1 i)) *
          Real.exp ((D0.small hd ε / 2 + δOpt hd ε) * (padB : ℝ) +
            D0.tube hd ε h * ((2 * k + l + padB : ℕ) : ℝ)) *
          (D0.tube hd ε h) ^ k * F_geom =
        ((∑ z ∈ P12.profiles hd ε h k l G,
          P12.altCodex.routeCount hd Q ε h k z *
            P12.altCodex.scale d k (2 * (k - (z.1 + 1)) + 1) l *
            (∏ i : Fin z.1, ((d : ℝ) - 1) * |D0.proj5 hd ε| *
              ((d : ℝ)⁻¹ * Real.exp (D0.early hd ε)) ^ (z.2.2.2.1 i))) *
          Real.exp ((D0.small hd ε / 2 + δOpt hd ε) * (padB : ℝ) +
            D0.tube hd ε h * ((2 * k + l + padB : ℕ) : ℝ))) *
        ((D0.tube hd ε h) ^ k * F_geom) := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]; ring
    rw [hfact]
    have hstep := mul_le_mul_of_nonneg_right hprof (mul_nonneg (pow_nonneg (D0.tube_pos hd ε h).le k) hF_nn)
    refine hstep.trans ?_
    have hbase_eq :
        (optPref hd ε h * Real.exp (δOpt hd ε * ((L₀.block.g + 1 : ℕ) : ℝ))) *
          optDegBase4a hd ε h ^ k * (optLRate hd ε * Real.exp (δOpt hd ε)) ^ l *
          (optGRate hd ε * Real.exp (δOpt hd ε)) ^ G *
          (D0.tube hd ε h ^ k * F_geom) =
        ((d : ℝ) * SCAn.A20.a20C (D6.Grid L₀ p x).ε0 * altAgy.outputConst d * C_altDiff hd ε h *
          Real.exp (D0.small hd ε + D0.tube hd ε h) *
          (optPref hd ε h * Real.exp (δOpt hd ε * ((L₀.block.g + 1 : ℕ) : ℝ))) *
          (D0.tube hd ε h * optDegBase4a hd ε h) ^ k *
          (optLRate4a hd ε) ^ l * (optGRate4a hd ε) ^ G *
          Real.exp (-(cAlt d / 2 * (h_alt : ℝ))) *
          (Real.exp (ConcreteCA1.L.gammaT ^ 2 / 256 * Real.log d * (r : ℝ)) * ((d : ℝ)⁻¹) ^ r)) * 1 := by
      unfold F_geom optLRate4a optGRate4a; simp only [mul_pow]; ring
    refine (le_of_eq hbase_eq).trans ?_
    have hnn_pre : 0 ≤ (d : ℝ) * SCAn.A20.a20C (D6.Grid L₀ p x).ε0 * altAgy.outputConst d * C_altDiff hd ε h *
        Real.exp (D0.small hd ε + D0.tube hd ε h) *
        (optPref hd ε h * Real.exp (δOpt hd ε * ((L₀.block.g + 1 : ℕ) : ℝ))) *
        (D0.tube hd ε h * optDegBase4a hd ε h) ^ k *
        (optLRate4a hd ε) ^ l * (optGRate4a hd ε) ^ G *
        Real.exp (-(cAlt d / 2 * (h_alt : ℝ))) *
        (Real.exp (ConcreteCA1.L.gammaT ^ 2 / 256 * Real.log d * (r : ℝ)) * ((d : ℝ)⁻¹) ^ r) := by
      have := zero_le_one.trans (SCAn.A20.one_le_a20C (Outer.eps_pos hd Q ε h p x))
      have := altAgy.outputConst_nonneg d; have := (C_altDiff_pos hd ε h).le
      have := (optPref_pos hd ε h).le; have := optDegBase4a_nonneg hd ε h
      have := (D0.tube_pos hd ε h).le; have := (optLRate4a_pos hd ε).le; have := (optGRate4a_pos hd ε).le
      positivity
    exact (mul_le_mul_of_nonneg_left hcard_g3_ge1 hnn_pre).trans (le_of_eq (by ring))
  -- Sum `hfiber_bd` over `(s : Fin d, bFlag : Bool, r ∈ Icc 1 |V|, c ∈ cappedArms(r, j))`!
  refine hfib_all.trans ((sum_le_sum fun s _ => sum_le_sum fun bFlag _ =>
    sum_le_sum fun r hr_in => sum_le_sum fun c hc => hfiber_bd s bFlag r hr_in c hc).trans (le_of_eq ?_))
  -- Pull out constant prefactors and identify `shLoopMass` and `shLoopVec`
  unfold shLoopVecTrunc shLoopMass
  simp only [← Finset.mul_sum, sum_const, card_univ, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
  have hg_eq : L₀.block.g = D0.gap d (D0.small hd ε) := rfl
  have hε0_eq : (D6.Grid L₀ p x).ε0 = D0.small hd ε / (2 * D0.tagPrice d (D0.small hd ε)) := rfl
  unfold C_4a_slice
  dsimp only
  rw [hg_eq, hε0_eq]
  push_cast
  ring

/-- **Unified fixed-`(j, k, l, G, h_alt)` Bucket 4a-static slice domination by `shLoopVec`**:
for ANY finite set `S` of `FreeIso` Bucket 4a-static pairs `(idx, I)` at fixed `(j, k, l, G, h_alt)`
satisfying `D4.filterPair`, sums `‖rawExactNoMulShort‖ * exp (δOpt * |footprint'|)` against
`shLoopVec hd ε x w j.val` (with `k ≥ 2`, giving `ρu^2` scaling!). -/
theorem singleShortStatic_slice_sum_le (p : Par) (x : Instc d)
    (hr : 1 ≤ p.R) (ht : (plan hd Q ε h).block.g + 1 < x.t)
    (w : Word d x.t) (hw : (x.P.bareRun w).isSome)
    (η : D6.Sample (plan hd Q ε h) p x) (hη : η.1 ∈ indepSets x.P.G x.P.S)
    (a : D7.Cover (plan hd Q ε h) p x)
    {u : U3} (hu : ∀ i, ‖u i‖ ≤ (plan hd Q ε h).K.ρu)
    {zv : ℂ} (hzv : ‖zv‖ ≤ Real.exp (plan hd Q ε h).K.ν)
    (j : Fin x.t) (k l G h_alt : ℕ)
    (S : Finset (P21.Path.Index d x.t × Part d x.t))
    (hS : ∀ xI ∈ S,
      xI.1 ∈ P21.Path.indices (plan hd Q ε h) p x ∅ ∧
      [xI.2] ∈ split (plan hd Q ε h) p x (P21.Path.replayAt (plan hd Q ε h) p x ∅ xI.1) ∧
      [xI.2] ∈ D4.decorate (plan hd Q ε h) p x w [xI.2.hist] ∧
      D4.filterPair (plan hd Q ε h) x w xI.2.recd xI.2.recd ∧
      isShortStaticPart (plan hd Q ε h) p x xI.2 ∧
      xI.2.recd.base.tmark = j.val ∧
      xI.2.recd.base.kDeg = k ∧
      xI.2.recd.base.lCont = l ∧
      xI.2.recd.base.Gst = G ∧
      (xI.2.recd.base.rows.getLast?.map fun q => (q.alt.map Prod.fst).getD 0) = some h_alt) :
    let L₀ := plan hd Q ε h
    ∑ xI ∈ S,
      ‖rawExactNoMulShort hd Q ε h p x w η a u zv xI.2‖ *
        Real.exp (δOpt hd ε * ((footprint' L₀ x [xI.2]).card : ℝ)) ≤
    if 2 ≤ k then
      C_4a_slice hd ε h *
        (D0.tube hd ε h * optDegBase4a hd ε h) ^ k *
        (optLRate4a hd ε) ^ l * (optGRate4a hd ε) ^ G *
        Real.exp (-(cAlt d / 2 * (h_alt : ℝ))) *
        shLoopVec hd ε x w j.val
    else 0 := by
  refine (singleShortStatic_slice_sum_trunc_le hd Q ε h p x hr ht w hw η hη a hu hzv j k l G h_alt S hS).trans ?_
  split
  · apply mul_le_mul_of_nonneg_left (shLoopVecTrunc_le hd ε x w j.val _)
    have hc := C_4a_slice_nonneg hd ε h
    have ht0 := D0.tube_pos hd ε h
    have hd0 := optDegBase4a_nonneg hd ε h
    have hl := optLRate4a_pos hd ε
    have hg := optGRate4a_pos hd ε
    positivity
  · exact le_rfl

end SingleShortSliceBound

end CritFPTAS.CA1V2J.P16.altAgy
end
