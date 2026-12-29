import CritFPTAS.CA1V2_P16_alt_agy_OptCount

/-!
# CA-1 v2, P16 (`altAgy`). Analytic Optional-Gas Bounds (`OptGas`)

Establishes the complete analytic bounds for the zero-drift predictable policy `rPred`, its
permanent-collision discrepancy, and the `.n16E` optional bucket (`n16EOptComps`) under the
single degree-base condition `hTube : D0.tube hd ε h * optDegBase hd ε h ≤ 1 / 2`:

1. **Unified single-part `.fore` optional structure (`isOptForePart`, `optFore_part_structure`,
   `optFore_unique_of_idx_tslot_term`, `optFore_cover_norm`, `optFore_rawExactNoMul_le`)**:
   Covers both `emptyPredPlaced` (`.static`, `.n16A r`) and `n16EOptComps` (`.n16E r`), proving
   exact fixed-`(idx, tslot, term)` uniqueness, exact cover-volume bound via static shadow
   `statShadow`, and exact per-part norm domination using `free_replay_cap`, `free_pad_card_le`,
   and `altAgyR2.link_norm_early`.
2. **Convergent profile-sum bound (`optSeriesConst`, `optFore_sum_at_term_le`)**:
   Combines `free_count_routes_tmark`, `profile_weighted_sum_le`, and `triple_geom_sum_le` to
   bound the sum over all single-part optional realizations at fixed `(j, s, t_back)`.
3. **`rPred` slot sum, quadratic variation `(B28)`, and guard removal (`rPred_slot_sum_le`,
   `variation_rPred_le`, `rPred_play_eq`)**:
   - `∑ s : Fin d, ‖rPred ... ((wordToList w).take j.val) s‖ ≤ C_rPred * ρu * (Wone (rev j) + bStat (rev j))`
   - `Predict.variation (rPred ...) w ≤ 2 * (C_rPred * ρu) ^ 2 * (D0.envelope + 1) * scoreE`
   - Under the `(B28)` variance threshold, `Predict.play ... euStatic rPred` agrees identically
     with `rPred` on every `Predict.Good` word (`P16K.P3.linear_play_eq`).
4. **Permanent-collision discrepancy of Bucket 1 (`perm_collision_discrepancy_le`)**:
   Bounds `|(∑ γ ∈ predOptComps, cutOptW γ).re - P16.linear (rPred ...) w| ≤ C_disc * ρu * scoreE`
   via a 1D Schur distance kernel + `schur_sq_sum_le` + `target_pi_count_rObs` (`bWall_paid1`).
5. **Bucket 2 bound (`n16EOptComps_sum_le`)**:
   Bounds `∑ γ ∈ n16EOptComps, ‖cutOptW γ‖ ≤ C_n16E * ρu * scoreE` directly from
   `SCStops.Sys.n17score ≤ euStatic ≤ scoreE` and `tube_le_kappa''_half`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.altAgy

open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words D4 P21 P12 P12.altCodex P16
open AH.N.RD8S (slotL)
open CritFPTAS.CA1V2J.P16.altAgy.W2
open CritFPTAS.CA1V2J.P16.altAgyR2

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

/-! ## 1. Unified single-part `.fore` optional structure and per-part norm bound -/

section OptForeStructure
variable {d m : ℕ}

/-- A row allowed in Bucket 1 (`predOptComps` / `emptyPredPlaced`) or Bucket 2 (`n16EOptComps`):
un-named, un-alternated, and either `.fore` (`.static`, `.n16A r`, or `.n16E r`) or `.stop .static`. -/
def isOptForeRow (q : D4.Inc d) : Prop :=
  q.2.nm = none ∧ q.1.alt = none ∧
    ((q.1.ch = .fore ∧ (q.1.term = .static ∨ (∃ r, q.1.term = .n16A r) ∨ (∃ r, q.1.term = .n16E r))) ∨
      (q.1.ch = .stop ∧ q.1.term = .static))

/-- An optional part whose rows all satisfy `isOptForeRow`. -/
def isOptForePart (L : Plan d) (p : Par) (x : Instc d) (I : Part d x.t) : Prop :=
  isOptPart L p x I ∧ ∀ q ∈ D4.rows I.recd, isOptForeRow q

lemma isOptForeRow_of_isPredRow {q : D4.Inc d} (h : isPredRow q) : isOptForeRow q := by
  refine ⟨h.1, h.2.1, ?_⟩
  rcases h.2.2 with ⟨hc, ht | ⟨r, ht⟩⟩ | ⟨hc, ht⟩
  · exact Or.inl ⟨hc, Or.inl ht⟩
  · exact Or.inl ⟨hc, Or.inr (Or.inl ⟨r, ht⟩)⟩
  · exact Or.inr ⟨hc, ht⟩

lemma isOptForePart_of_isPredPart {L : Plan d} {p : Par} {x : Instc d} {I : Part d x.t}
    (h : isPredPart L p x I) : isOptForePart L p x I :=
  ⟨h.1, fun q hq => isOptForeRow_of_isPredRow (h.2 q hq)⟩

lemma isOptForeRow_no_mat {q : D4.Inc d} (h : isOptForeRow q) : q.1.ch ≠ .mat := by
  rcases h.2.2 with ⟨hc, _⟩ | ⟨hc, _⟩ <;> rw [hc] <;> decide

lemma isOptForeRow_not_demand {q : D4.Inc d} (h : isOptForeRow q) : D4.demand q.1 = false := by
  rcases h.2.2 with ⟨hc, _⟩ | ⟨hc, _⟩ <;> simp [D4.demand, hc]

lemma isOptForeRow_arrows_eq {x : Instc d} {w : Word d x.t} {ds : List (D4.Declaration x.V)}
    {rs : List (D4.Inc d)} {q : D4.Inc d} (h : isOptForeRow q) :
    D4.arrows x w ds rs q = [q] := by
  unfold D4.arrows
  rw [if_neg (isOptForeRow_no_mat h), if_neg (by rw [isOptForeRow_not_demand h]; decide)]

lemma isOptForeRow_ne_z4 {q : D4.Inc d} (h : isOptForeRow q) : q.1.term ≠ .z4 := by
  rcases h.2.2 with ⟨_, ht | ⟨_, ht⟩ | ⟨_, ht⟩⟩ | ⟨_, ht⟩ <;> rw [ht] <;> simp

lemma rows_project_eq' {sk : IRec d} {rs : List (D4.Inc d)} :
    D4.rows (D4.project sk rs) = rs := by
  unfold D4.rows D4.project
  induction rs with
  | nil => rfl
  | cons a rs ih => exact congrArg (List.cons a) ih

lemma signed_nil_eq' (I : IRec2 d) : D4.signed ([] : List (D4.Inc d)) I = I := by
  unfold D4.signed
  have hp : ∀ q : D4.Inc d, D4.parity [] q = false := fun q => by
    unfold D4.parity; simp [D4.tour]
  have hfold : ∀ (ls : List (D4.Inc d)) (b : Bool),
      ls.foldl (fun acc q => acc ^^ D4.parity [] q) b = b := by
    intro ls
    induction ls with
    | nil => intro b; rfl
    | cons q ls ih => intro b; rw [List.foldl_cons, hp, Bool.xor_false]; exact ih b
  rw [hfold]

lemma emit_nil_recd (L : Plan d) (x : Instc d) (w : Word d x.t) (F : D4.Frame d x.t) :
    (D4.emit L x w [] F).recd = F.recd := signed_nil_eq' F.recd

lemma emit_nil_cost (L : Plan d) (x : Instc d) (w : Word d x.t) (F : D4.Frame d x.t) :
    (D4.emit L x w [] F).cost = F.recd.base.cost L.block.toV1 := by
  unfold D4.emit; dsimp only; rw [signed_nil_eq']

lemma emit_nil_intrinsic (L : Plan d) (x : Instc d) (w : Word d x.t) (F : D4.Frame d x.t) :
    (D4.emit L x w [] F).intrinsic = F.recd.base.udeg := by
  unfold D4.emit; dsimp only; rw [signed_nil_eq']

lemma mem_product_iff_forall₂' {α : Type} {ls : List (List α)} {xs : List α} :
    xs ∈ D4.product ls ↔ List.Forall₂ (· ∈ ·) xs ls := by
  induction ls generalizing xs with
  | nil => simp [D4.product]
  | cons a ls ih =>
    simp only [D4.product, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨u, hu, ys, hys, rfl⟩
      exact .cons hu (ih.mp hys)
    · intro h
      cases h with
      | cons hu hys => exact ⟨_, hu, _, ih.mpr hys, rfl⟩

lemma forall2_mem_left'' {α β : Type*} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) {x : α} (hx : x ∈ xs) : ∃ y ∈ ys, R x y := by
  induction h with
  | nil => cases hx
  | cons hr _ ih =>
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨y, hy, hxy⟩ := ih hx'
      exact ⟨y, List.mem_cons_of_mem _ hy, hxy⟩

lemma forall2_mem_right'' {α β : Type*} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) {y : β} (hy : y ∈ ys) : ∃ x ∈ xs, R x y := by
  induction h with
  | nil => cases hy
  | cons hr _ ih =>
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨x, hx, hxy⟩ := ih hy'
      exact ⟨x, List.mem_cons_of_mem _ hx, hxy⟩

lemma outputs_ch_ne' (x : Instc d) (w : Word d x.t) (i : ℕ) (s : Fin d) {r : RowD}
    (h : r ∈ D4.outputs x w i s) : r.ch ≠ .fore ∧ r.ch ≠ .stop := by
  unfold D4.outputs at h
  obtain ⟨path, _, h⟩ := List.mem_flatMap.mp h
  rcases List.mem_cons.mp h with rfl | h
  · simp [D4.vacant]
  · obtain ⟨q, _, h⟩ := List.mem_flatMap.mp h
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · obtain ⟨⟨e, test⟩, _, h⟩ := List.mem_filterMap.mp h
      by_cases hqe : q = e
      · simp [hqe] at h
      · simp [hqe] at h; subst h; simp

lemma alternatives_ch' (N : ℕ) (dir : Bool) {r r' : RowD}
    (h : r' ∈ D4.alternatives N dir r) : r'.ch = r.ch := by
  unfold D4.alternatives at h
  rcases List.mem_cons.mp h with rfl | h
  · rfl
  · split_ifs at h
    · obtain ⟨h', _, h⟩ := List.mem_flatMap.mp h
      rcases List.mem_cons.mp h with rfl | h
      · rfl
      · rcases List.mem_singleton.mp h with rfl; rfl
    · cases h

lemma terms_ch' (L : Plan d) (x : Instc d) (w : Word d x.t) (s : Fin d)
    (dir : Bool) (gap : ℕ) {r r' : RowD} (h : r' ∈ D4.terms L x w s dir gap r) :
    r'.ch = r.ch := by
  unfold D4.terms at h
  dsimp only at h
  rcases List.mem_cons.mp h with rfl | h
  · rfl
  · rcases List.mem_append.mp h with hc | hch
    · cases hrc : r.ch <;> simp only [hrc] at hc
      · rcases List.mem_append.mp hc with h1 | h2
        · split_ifs at h1
          · cases h1
          · rcases List.mem_singleton.mp h1 with rfl; rfl
        · obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp h2
          rcases List.mem_cons.mp hj with rfl | hj
          · rfl
          · rcases List.mem_singleton.mp hj with rfl; rfl
      · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc; rfl
      · rcases List.mem_cons.mp hc with rfl | hc
        · rfl
        · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc; rfl
      · rcases List.mem_cons.mp hc with rfl | hc
        · rfl
        · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc; rfl
      · rcases List.mem_cons.mp hc with rfl | hc
        · rfl
        · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc; rfl
    · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hch; rfl

lemma stopped_mem_optFore_iff (L : Plan d) (x : Instc d) (w : Word d x.t)
    {ij : D4.Span} (hi : ij.1 < x.t) (q : D4.Inc d) :
    (q ∈ D4.stopped L x w ij ∧ isOptForeRow q) ↔
      q = D4.annotate ij.1 none (D4.vacant ij.1 (slotL (letterAt w ⟨ij.1, hi⟩)) .stop) := by
  unfold D4.stopped
  rw [dif_pos hi]
  set s := slotL (letterAt w ⟨ij.1, hi⟩)
  set v0 := D4.vacant ij.1 s .stop
  have hv0_traj : ({ v0 with traj := legsEdgeCount v0 } : RowD) = v0 := rfl
  constructor
  · rintro ⟨hq, hof⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
    unfold D4.terms at hr
    dsimp only at hr
    rw [hv0_traj] at hr
    rcases List.mem_cons.mp hr with rfl | hr
    · rfl
    · exfalso
      rcases List.mem_append.mp hr with hc | hch
      · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc
        rcases hof.2.2 with ⟨h1, _⟩ | ⟨_, h2⟩
        · cases h1
        · cases h2
      · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hch
        exact isOptForeRow_ne_z4 hof rfl
  · rintro rfl
    refine ⟨List.mem_map.mpr ⟨v0, ?_, rfl⟩, ⟨rfl, rfl, Or.inr ⟨rfl, rfl⟩⟩⟩
    unfold D4.terms; dsimp only; rw [hv0_traj]; exact List.mem_cons_self

lemma atSlot_mem_optFore_iff (L : Plan d) (x : Instc d) (w : Word d x.t)
    (j : ℕ) (s : Fin d) (q : D4.Inc d) :
    (q ∈ D4.atSlot L x w j j none s ∧ isOptForeRow q) ↔
      (q = D4.annotate j none (D4.vacant j s .fore) ∨
        (∃ r < D4.depth x w j s,
          q = D4.annotate j none { D4.vacant j s .fore with term := .n16A r }) ∨
        (∃ r < D4.depth x w j s,
          q = D4.annotate j none { D4.vacant j s .fore with term := .n16E r })) := by
  set v0 := D4.vacant j s .fore
  have hv0_traj : ({ v0 with traj := legsEdgeCount v0 } : RowD) = v0 := rfl
  have hv0_alt : D4.alternatives x.t true v0 = [v0] := rfl
  constructor
  · rintro ⟨hq, hof⟩
    unfold D4.atSlot at hq
    dsimp only at hq
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
    obtain ⟨r₁, hr₁, hr₂⟩ := List.mem_flatMap.mp hr
    obtain ⟨r₀, hr₀, hr₁⟩ := List.mem_flatMap.mp hr₁
    have hch : r.ch = r₀.ch := (terms_ch' L x w s true 0 hr₂).trans (alternatives_ch' x.t true hr₁)
    rcases List.mem_cons.mp hr₀ with rfl | hr₀_out
    · simp only [Option.isNone_none] at hr₁ hr₂
      rw [hv0_alt] at hr₁
      rcases List.mem_singleton.mp hr₁ with rfl
      unfold D4.terms at hr₂
      dsimp only at hr₂
      rw [hv0_traj] at hr₂
      rcases List.mem_cons.mp hr₂ with rfl | hr₂
      · exact Or.inl rfl
      · rcases List.mem_append.mp hr₂ with hc | hch'
        · have hch0 : v0.ch = .fore := rfl
          have hpos0 : v0.pos = j := rfl
          simp only [hch0, hpos0, ↓reduceIte, List.nil_append, List.mem_flatMap,
            List.mem_range] at hc
          obtain ⟨k, hk, hmem⟩ := hc
          rcases List.mem_cons.mp hmem with rfl | hmem
          · exact Or.inr (Or.inl ⟨k, hk, rfl⟩)
          · rcases List.mem_singleton.mp hmem with rfl
            exact Or.inr (Or.inr ⟨k, hk, rfl⟩)
        · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hch'
          exact (isOptForeRow_ne_z4 hof rfl).elim
    · exfalso
      have hne := outputs_ch_ne' x w j s hr₀_out
      rcases hof.2.2 with ⟨hc, _⟩ | ⟨hc, _⟩
      · exact hne.1 (hch.symm.trans hc)
      · exact hne.2 (hch.symm.trans hc)
  · rintro (rfl | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
    · refine ⟨?_, ⟨rfl, rfl, Or.inl ⟨rfl, Or.inl rfl⟩⟩⟩
      unfold D4.atSlot; dsimp only; simp only [Option.isNone_none]
      refine List.mem_map.mpr ⟨v0, List.mem_flatMap.mpr ⟨v0, ?_, ?_⟩, rfl⟩
      · exact List.mem_flatMap.mpr ⟨v0, List.mem_cons_self, by rw [hv0_alt]; exact List.mem_cons_self⟩
      · unfold D4.terms; dsimp only; rw [hv0_traj]; exact List.mem_cons_self
    · refine ⟨?_, ⟨rfl, rfl, Or.inl ⟨rfl, Or.inr (Or.inl ⟨k, rfl⟩)⟩⟩⟩
      unfold D4.atSlot; dsimp only; simp only [Option.isNone_none]
      refine List.mem_map.mpr ⟨{ v0 with term := .n16A k }, List.mem_flatMap.mpr ⟨v0, ?_, ?_⟩, rfl⟩
      · exact List.mem_flatMap.mpr ⟨v0, List.mem_cons_self, by rw [hv0_alt]; exact List.mem_cons_self⟩
      · unfold D4.terms; dsimp only; rw [hv0_traj]
        refine List.mem_cons_of_mem _ (List.mem_append_left _ ?_)
        have hch0 : v0.ch = .fore := rfl
        have hpos0 : v0.pos = j := rfl
        have htr0 : legsEdgeCount v0 = v0.traj := rfl
        simp only [hch0, hpos0, htr0, ↓reduceIte, List.nil_append, List.mem_flatMap, List.mem_range]
        exact ⟨k, hk, List.mem_cons_self⟩
    · refine ⟨?_, ⟨rfl, rfl, Or.inl ⟨rfl, Or.inr (Or.inr ⟨k, rfl⟩)⟩⟩⟩
      unfold D4.atSlot; dsimp only; simp only [Option.isNone_none]
      refine List.mem_map.mpr ⟨{ v0 with term := .n16E k }, List.mem_flatMap.mpr ⟨v0, ?_, ?_⟩, rfl⟩
      · exact List.mem_flatMap.mpr ⟨v0, List.mem_cons_self, by rw [hv0_alt]; exact List.mem_cons_self⟩
      · unfold D4.terms; dsimp only; rw [hv0_traj]
        refine List.mem_cons_of_mem _ (List.mem_append_left _ ?_)
        have hch0 : v0.ch = .fore := rfl
        have hpos0 : v0.pos = j := rfl
        have htr0 : legsEdgeCount v0 = v0.traj := rfl
        simp only [hch0, hpos0, htr0, ↓reduceIte, List.nil_append, List.mem_flatMap, List.mem_range]
        exact ⟨k, hk, List.mem_cons_of_mem _ List.mem_cons_self⟩

lemma wire_single_optFore_iff (x : Instc d) (w : Word d x.t)
    (ds : List (D4.Declaration x.V)) (rs : List (D4.Inc d))
    (F G : D4.Frame d x.t) (hproj : ∃ sk rs0, F.recd = D4.project sk rs0)
    (hG : ∀ q ∈ D4.rows G.recd, isOptForeRow q) :
    G ∈ D4.wire x w ds rs F ↔ (G = F ∧ ∀ q ∈ D4.rows F.recd, isOptForeRow q) := by
  have harrows_ch : ∀ q q', q' ∈ D4.arrows x w ds rs q → q'.1.ch = q.1.ch := by
    intro q q' hq'
    unfold D4.arrows at hq'
    split_ifs at hq' with h1 h2
    · obtain ⟨y, _, hy⟩ := List.mem_filterMap.mp hq'
      unfold D4.matchInput at hy
      cases hq1 : q.1.matIO with
      | none => simp [hq1] at hy
      | some pe =>
        cases hy1 : y.1.matIO with
        | none => simp [hq1, hy1] at hy
        | some pa =>
          by_cases hg : q.2.wd ≠ y.2.wd ∧ pe.2 = pa.1
          · simp [hq1, hy1, hg] at hy; rw [← hy]
          · simp [hq1, hy1, hg] at hy
    · cases ht : D4.tagOf x q.1 with
      | none => simp [ht] at hq'
      | some a =>
        simp only [ht] at hq'
        obtain ⟨D, _, hD⟩ := List.mem_filterMap.mp hq'
        unfold D4.land at hD
        simp only [Option.bind_eq_bind, guard, Option.pure_def] at hD
        by_cases hg : q.2.wd ≠ D.owner ∨ D.str = true
        · simp only [hg, ↓reduceIte, Option.bind_some] at hD
          cases hf : D.faces.zipIdx.find? fun z => decide (a ∈ z.1.tags) with
          | none => simp [hf] at hD
          | some fn =>
            simp only [hf, Option.bind_some, Option.some.injEq] at hD
            rw [← hD]
        · simp [hg] at hD
    · rcases List.mem_singleton.mp hq' with rfl; rfl
  have hprod_single : ∀ l : List (D4.Inc d),
      (∀ q ∈ l, isOptForeRow q) →
      D4.product (l.map (D4.arrows x w ds rs)) = [l] := by
    intro l hl
    induction l with
    | nil => rfl
    | cons q l ih =>
      simp only [List.map_cons, D4.product, isOptForeRow_arrows_eq (hl q List.mem_cons_self),
        ih (fun r hr => hl r (List.mem_cons_of_mem _ hr)), List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.map_cons, List.map_nil]
  obtain ⟨sk, rs0, hFrec⟩ := hproj
  have hFrows : D4.rows F.recd = rs0 := hFrec ▸ rows_project_eq'
  constructor
  · intro hmem
    unfold D4.wire at hmem
    obtain ⟨qs, hqs, rfl⟩ := List.mem_map.mp hmem
    have hqs_eq : D4.rows (D4.project F.recd.base qs) = qs := rows_project_eq'
    rw [hqs_eq] at hG
    have hfa : List.Forall₂ (fun q' q => q' ∈ D4.arrows x w ds rs q) qs (D4.rows F.recd) := by
      have := mem_product_iff_forall₂'.mp hqs
      rwa [List.forall₂_map_right_iff] at this
    have hofF : ∀ q ∈ D4.rows F.recd, isOptForeRow q := by
      intro q hq
      obtain ⟨q', hq', hq'in⟩ := forall2_mem_right'' hfa hq
      have hch := harrows_ch q q' hq'in
      have hq'p := hG q' hq'
      have hnomat : q.1.ch ≠ .mat := by rw [← hch]; exact isOptForeRow_no_mat hq'p
      have hnodem : D4.demand q.1 = false := by
        unfold D4.demand; rw [← hch]; exact isOptForeRow_not_demand hq'p
      unfold D4.arrows at hq'in
      rw [if_neg hnomat, if_neg (by rw [hnodem]; decide)] at hq'in
      rcases List.mem_singleton.mp hq'in with rfl
      exact hq'p
    rw [hprod_single _ hofF] at hqs
    rcases List.mem_singleton.mp hqs with rfl
    refine ⟨?_, hofF⟩
    rcases F with ⟨Fh, Fr⟩
    dsimp only at hFrec hFrows ⊢
    subst hFrec; rw [hFrows]; rfl
  · rintro ⟨hGF, hofF⟩
    rw [hGF]
    unfold D4.wire
    rw [hprod_single _ hofF]
    refine List.mem_map.mpr ⟨D4.rows F.recd, List.mem_singleton_self _, ?_⟩
    rcases F with ⟨Fh, Fr⟩
    dsimp only at hFrec hFrows ⊢
    subst hFrec; rw [hFrows]; rfl

lemma decorate_single_optFore_iff (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
    (h : Replay d x.t) (I : Part d x.t) (hof : ∀ q ∈ D4.rows I.recd, isOptForeRow q) :
    [I] ∈ D4.decorate L p x w [h] ↔
      ∃ F ∈ D4.frames L p x w h, I = D4.emit L x w [] F := by
  classical
  have hprod1 : ∀ {α : Type} (l : List α) (xs : List α),
      xs ∈ D4.product [l] ↔ ∃ a ∈ l, xs = [a] := fun _ _ => by simp [D4.product]
  have hcyc_nil : D4.cyclesOK ([] : List (D4.Inc d)) :=
    ⟨List.nodup_nil, List.nodup_nil, fun _ h => by cases h⟩
  have hmat_nil : ∀ G : D4.Frame d x.t, (∀ q ∈ D4.rows G.recd, isOptForeRow q) → D4.matrix [G] = [] := by
    intro G hG
    unfold D4.matrix
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_eq_nil_iff, beq_iff_eq]
    exact fun q hq => isOptForeRow_no_mat (hG q hq)
  constructor
  · intro hdec
    unfold D4.decorate at hdec
    obtain ⟨fs, hfs, hdec⟩ := List.mem_flatMap.mp hdec
    obtain ⟨F, hF, rfl⟩ := (hprod1 _ fs).mp (by simpa using hfs)
    obtain ⟨wired, hwired, he⟩ := List.mem_filterMap.mp hdec
    obtain ⟨G, hG, rfl⟩ := (hprod1 _ wired).mp (by simpa using hwired)
    dsimp only at he
    by_cases hcyc : D4.cyclesOK (D4.matrix [G])
    · rw [if_pos hcyc] at he
      have hGI : D4.emit L x w (D4.matrix [G]) G = I :=
        (List.cons.inj (Option.some.inj he)).1
      have hGof : ∀ q ∈ D4.rows G.recd, isOptForeRow q := fun q hq => hof q (hGI ▸ hq)
      have hFproj : ∃ sk rs0, F.recd = D4.project sk rs0 := by
        unfold D4.frames at hF
        obtain ⟨_, _, hF⟩ := List.mem_flatMap.mp hF
        obtain ⟨_, _, hF⟩ := List.mem_flatMap.mp hF
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hF
        exact ⟨_, _, rfl⟩
      have ⟨hGF, _⟩ := (wire_single_optFore_iff x w _ _ F G hFproj hGof).mp hG
      subst hGF
      rw [hmat_nil G hGof] at hGI
      exact ⟨G, hF, hGI.symm⟩
    · rw [if_neg hcyc] at he; cases he
  · rintro ⟨F, hF, rfl⟩
    have hFof : ∀ q ∈ D4.rows F.recd, isOptForeRow q := hof
    have hFproj : ∃ sk rs0, F.recd = D4.project sk rs0 := by
      unfold D4.frames at hF
      obtain ⟨_, _, hF⟩ := List.mem_flatMap.mp hF
      obtain ⟨_, _, hF⟩ := List.mem_flatMap.mp hF
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hF
      exact ⟨_, _, rfl⟩
    unfold D4.decorate
    refine List.mem_flatMap.mpr ⟨[F], (hprod1 _ [F]).mpr ⟨F, hF, rfl⟩, ?_⟩
    refine List.mem_filterMap.mpr ⟨[F], (hprod1 _ [F]).mpr
      ⟨F, (wire_single_optFore_iff x w _ _ F F hFproj hFof).mpr ⟨rfl, hFof⟩, rfl⟩, ?_⟩
    dsimp only
    rw [hmat_nil F hFof, if_pos hcyc_nil]
    rfl

/-- Exact decomposition of ANY single-part `isOptForePart` placement from `finals L p x ∅`
(covers both `emptyPredPlaced` and `n16EOptComps`). -/
theorem optFore_part_structure (hd : 2 ≤ d) (L : Plan d) (p : Par) (x : Instc d)
    (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (w : Word d x.t)
    {idx : P21.Path.Index d x.t} (hidx : idx ∈ P21.Path.indices L p x ∅)
    {I : Part d x.t} (hsp : [I] ∈ split L p x (P21.Path.replayAt L p x ∅ idx))
    (hdec : [I] ∈ D4.decorate L p x w [I.hist]) (hof : isOptForePart L p x I) :
    FreeIso L p x idx I ∧
    ∃ (b : D4.Block d) (v : WWord d) (j : ℕ) (front : List (D4.Inc d)) (q_back : D4.Inc d),
      [b] ∈ D4.group L.block.g (P21.Path.replayAt L p x ∅ idx)
        (P21.Path.replayAt L p x ∅ idx).work [] ∧
      I.hist = D4.restrictTo L.block.g p.R (P21.Path.replayAt L p x ∅ idx) b ∧
      b.terminal = .wd v ∧ v.st = .CD j ∧ D4.terminal I.hist = .wd v ∧
      0 < j ∧ j < x.t ∧ I.recd.base.tmark = j ∧
      (I.recd.base.strPiv ++ [j]).Pairwise (· < ·) ∧
      D4.rows I.recd = front ++ [q_back] ∧
      List.Forall₂ (fun q ij => ∃ hi : ij.1 < x.t,
          q = D4.annotate ij.1 none (D4.vacant ij.1 (slotL (letterAt w ⟨ij.1, hi⟩)) .stop))
        front (I.recd.base.strPiv.zip (I.recd.base.strPiv.tail ++ [j])) ∧
      (q_back = D4.annotate j none (D4.vacant j I.recd.base.tslot .fore) ∨
        (∃ r < D4.depth x w j I.recd.base.tslot,
          q_back = D4.annotate j none { D4.vacant j I.recd.base.tslot .fore with term := .n16A r }) ∨
        (∃ r < D4.depth x w j I.recd.base.tslot,
          q_back = D4.annotate j none { D4.vacant j I.recd.base.tslot .fore with term := .n16E r })) ∧
      I = D4.emit L x w [] ⟨I.hist, D4.project (D4.skeleton p.R I.hist I.recd.base.tslot)
        (front ++ [q_back])⟩ := by
  have hnw : I.recd.base.tkind ≠ .wall := by rw [hof.1.1]; decide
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
  obtain ⟨F, hFmem, hIeq⟩ := (decorate_single_optFore_iff L p x w I.hist I hof.2).mp hdec
  unfold D4.frames at hFmem
  obtain ⟨s, _, hFmem⟩ := List.mem_flatMap.mp hFmem
  obtain ⟨front, hfront, hFmem⟩ := List.mem_flatMap.mp hFmem
  obtain ⟨back, hback, rfl⟩ := List.mem_map.mp hFmem
  have hIrec : I.recd = D4.project (D4.skeleton p.R I.hist s) (front ++ back) := by
    rw [hIeq]; exact signed_nil_eq' _
  have hIrows : D4.rows I.recd = front ++ back := hIrec ▸ rows_project_eq'
  have hterm_eq : D4.terminal I.hist = b.terminal := by
    rw [hhist]; exact RiskD9.terminal_restrict _ _ _ _
  have htk_b : D4.kind b.terminal = .D := by
    have htk := hof.1.1
    rw [hIrec] at htk
    simpa [D4.project, D4.skeleton, hterm_eq] using htk
  cases hbt : b.terminal with
  | ob lo hi att => rw [hbt] at htk_b; cases htk_b
  | wd v =>
    have hterm_I : D4.terminal I.hist = .wd v := hterm_eq.trans hbt
    have hvcd : ∃ j, v.st = .CD j := by
      rw [hbt] at htk_b
      cases hst : v.st <;> simp [D4.kind, kindOf, hst] at htk_b ⊢
    obtain ⟨j, hvst⟩ := hvcd
    have hpiv := empty_single_cd_pivots hd L p x hr hg hidx hbs hbt hvst
    dsimp only at hpiv
    have hsk_tmark : (D4.skeleton p.R I.hist s).tmark = j := by rw [hhist]; exact hpiv.2.2.1
    have hsk_strPiv : (D4.skeleton p.R I.hist s).strPiv =
        (D4.skeleton p.R (D4.restrictTo L.block.g p.R a b) ⟨0, by omega⟩).strPiv := by
      rw [hhist]; rfl
    have hItmark : I.recd.base.tmark = j := by rw [hIrec]; exact hsk_tmark
    have hItslot : I.recd.base.tslot = s := by rw [hIrec]; rfl
    have hIstrPiv : I.recd.base.strPiv = (D4.skeleton p.R I.hist s).strPiv := by rw [hIrec]; rfl
    have hpw : (I.recd.base.strPiv ++ [j]).Pairwise (· < ·) := by
      rw [hIstrPiv, hsk_strPiv]; exact hpiv.2.2.2.1
    have hstr_lt : ∀ r ∈ (D4.skeleton p.R I.hist s).strPiv, 0 < r ∧ r < j := by
      rw [hsk_strPiv]; exact hpiv.2.2.2.2
    unfold D4.terminalRows at hback
    rw [hterm_I] at hback
    dsimp only at hback
    rw [hvst] at hback
    obtain ⟨q_back, hqb_mem, rfl⟩ := List.mem_map.mp hback
    have hqb_of : isOptForeRow q_back := hof.2 q_back (by rw [hIrows]; simp)
    have hqb_spec := (atSlot_mem_optFore_iff L x w j s q_back).mp ⟨hqb_mem, hqb_of⟩
    have hfa_front : List.Forall₂ (fun q ij => q ∈ D4.stopped L x w ij) front
        ((D4.skeleton p.R I.hist s).strPiv.zip
          ((D4.skeleton p.R I.hist s).strPiv.tail ++ [(D4.skeleton p.R I.hist s).tmark])) := by
      have := mem_product_iff_forall₂'.mp hfront
      unfold D4.stopMenus at this
      rwa [List.forall₂_map_right_iff] at this
    have hfa_exact : List.Forall₂ (fun q ij => ∃ hi : ij.1 < x.t,
          q = D4.annotate ij.1 none (D4.vacant ij.1 (slotL (letterAt w ⟨ij.1, hi⟩)) .stop))
        front (I.recd.base.strPiv.zip (I.recd.base.strPiv.tail ++ [j])) := by
      rw [hIstrPiv, ← hsk_tmark]
      have hgen : ∀ (fs : List (D4.Inc d)) (zs : List D4.Span),
          List.Forall₂ (fun q ij => q ∈ D4.stopped L x w ij) fs zs →
          (∀ q ∈ fs, isOptForeRow q) → (∀ ij ∈ zs, ij.1 < x.t) →
          List.Forall₂ (fun q ij => ∃ hi : ij.1 < x.t,
            q = D4.annotate ij.1 none (D4.vacant ij.1 (slotL (letterAt w ⟨ij.1, hi⟩)) .stop))
          fs zs := by
        intro fs zs hrel
        induction hrel with
        | nil => intro _ _; exact .nil
        | @cons q ij qs ijs hq _ ih =>
          intro hqof hijlt
          have hi : ij.1 < x.t := hijlt ij List.mem_cons_self
          have hq_eq := (stopped_mem_optFore_iff L x w hi q).mp ⟨hq, hqof q List.mem_cons_self⟩
          exact .cons ⟨hi, hq_eq⟩ (ih (fun r hr => hqof r (List.mem_cons_of_mem _ hr))
            (fun p hp => hijlt p (List.mem_cons_of_mem _ hp)))
      refine hgen front _ hfa_front
        (fun q hq => hof.2 q (by rw [hIrows]; exact List.mem_append_left _ hq)) fun ij hij => ?_
      exact lt_trans (hstr_lt ij.1 (List.of_mem_zip hij).1).2 hpiv.2.1
    refine ⟨b, v, j, front, q_back, hbs, hhist, hbt, hvst, hterm_I, hpiv.1, hpiv.2.1, hItmark, hpw,
      hIrows, hfa_exact, hItslot.symm ▸ hqb_spec, ?_⟩
    rw [hItslot]
    exact hIeq

/-- **Fixed-`(idx, tslot, backTerm)` uniqueness**: two `isOptForePart` placements at the same
index `idx`, word `w`, slot `tslot`, and terminal row term `backTerm` are IDENTICAL. -/
theorem optFore_unique_of_idx_tslot_term (hd : 2 ≤ d) (L : Plan d) (p : Par) (x : Instc d)
    (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (w : Word d x.t)
    {idx : P21.Path.Index d x.t} (hidx : idx ∈ P21.Path.indices L p x ∅)
    {I₁ I₂ : Part d x.t}
    (hsp₁ : [I₁] ∈ split L p x (P21.Path.replayAt L p x ∅ idx))
    (hsp₂ : [I₂] ∈ split L p x (P21.Path.replayAt L p x ∅ idx))
    (hdec₁ : [I₁] ∈ D4.decorate L p x w [I₁.hist])
    (hdec₂ : [I₂] ∈ D4.decorate L p x w [I₂.hist])
    (hof₁ : isOptForePart L p x I₁) (hof₂ : isOptForePart L p x I₂)
    (hs : I₁.recd.base.tslot = I₂.recd.base.tslot)
    (ht : I₁.recd.base.rows.getLast? = I₂.recd.base.rows.getLast?) :
    I₁ = I₂ := by
  obtain ⟨hF₁, b₁, v₁, j₁, front₁, qb₁, _, hhist₁, hbt₁, hvst₁, _, _, _, htm₁, _, hrows₁, hfa₁, hqb₁, hI₁⟩ :=
    optFore_part_structure hd L p x hr hg w hidx hsp₁ hdec₁ hof₁
  obtain ⟨hF₂, b₂, v₂, j₂, front₂, qb₂, _, hhist₂, hbt₂, hvst₂, _, _, _, htm₂, _, hrows₂, hfa₂, hqb₂, hI₂⟩ :=
    optFore_part_structure hd L p x hr hg w hidx hsp₂ hdec₂ hof₂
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
    have : WSt.CD j₁ = WSt.CD j₂ := hvst₁.symm.trans hvst₂
    cases this; rfl
  subst hj_eq
  have hsk_eq : D4.skeleton p.R I₁.hist I₁.recd.base.tslot =
      D4.skeleton p.R I₂.hist I₂.recd.base.tslot := by rw [hhist_eq, hs]
  have hstr_eq : I₁.recd.base.strPiv = I₂.recd.base.strPiv := by
    have h1 : I₁.recd.base.strPiv = (D4.skeleton p.R I₁.hist I₁.recd.base.tslot).strPiv := by
      conv_lhs => rw [hI₁]; simp [D4.emit, signed_nil_eq', D4.project]
    have h2 : I₂.recd.base.strPiv = (D4.skeleton p.R I₂.hist I₂.recd.base.tslot).strPiv := by
      conv_lhs => rw [hI₂]; simp [D4.emit, signed_nil_eq', D4.project]
    rw [h1, h2, hsk_eq]
  have hfront_eq : front₁ = front₂ := by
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
          obtain ⟨hi₁, rfl⟩ := hq₁
          obtain ⟨hi₂, rfl⟩ := hq₂
          exact congrArg (List.cons _) (ih hrest)
    exact huniq hfa₁ hfa₂
  have hqb_fst : qb₁.1 = qb₂.1 := by
    have hr1 : I₁.recd.base.rows = front₁.map Prod.fst ++ [qb₁.1] := by
      rw [hI₁, emit_nil_recd]; simp [D4.project]
    have hr2 : I₂.recd.base.rows = front₂.map Prod.fst ++ [qb₂.1] := by
      rw [hI₂, emit_nil_recd]; simp [D4.project]
    rw [hr1, hr2, List.getLast?_append_of_ne_nil _ (by simp),
      List.getLast?_append_of_ne_nil _ (by simp)] at ht
    simpa using ht
  have hqb_eq : qb₁ = qb₂ := by
    have hqb_ann : ∀ q : D4.Inc d,
        (q = D4.annotate j₁ none (D4.vacant j₁ I₁.recd.base.tslot .fore) ∨
          (∃ r < D4.depth x w j₁ I₁.recd.base.tslot,
            q = D4.annotate j₁ none { D4.vacant j₁ I₁.recd.base.tslot .fore with term := .n16A r }) ∨
          (∃ r < D4.depth x w j₁ I₁.recd.base.tslot,
            q = D4.annotate j₁ none { D4.vacant j₁ I₁.recd.base.tslot .fore with term := .n16E r })) →
        q = D4.annotate j₁ none q.1 := by
      rintro q (rfl | ⟨r, _, rfl⟩ | ⟨r, _, rfl⟩) <;> rfl
    rw [hs] at hqb₁
    rw [hqb_ann qb₁ (by rwa [hs]), hqb_ann qb₂ (by simpa [hs] using hqb₂), hqb_fst]
  rw [hI₁, hI₂, hhist_eq, hs, hfront_eq, hqb_eq]

/-- Static shadow `I_stat` of any `isOptForePart` over an abstract plan `L : Plan d`:
`I_stat` lies in `split L p x (replayAt L p x ∅ idx)`, has `implicitShape = true`, and has the
exact same `tags` and `pad` as `I`. -/
theorem optFore_static_shadow (hd : 2 ≤ d) (L : Plan d) (p : Par) (x : Instc d)
    (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (w : Word d x.t)
    {idx : P21.Path.Index d x.t} (hidx : idx ∈ P21.Path.indices L p x ∅)
    {I : Part d x.t} (hsp : [I] ∈ split L p x (P21.Path.replayAt L p x ∅ idx))
    (hdec : [I] ∈ D4.decorate L p x w [I.hist])
    (hof : isOptForePart L p x I) :
    ∃ I_stat : Part d x.t,
      I_stat.recd.base.implicitShape = true ∧
      tags L x w I_stat = tags L x w I ∧
      I_stat.recd.base.pad L.block.toV1 = I.recd.base.pad L.block.toV1 ∧
      [I_stat] ∈ split L p x (P21.Path.replayAt L p x ∅ idx) := by
  classical
  obtain ⟨hF, b, v, j, front, q_back, hbs, hhist, hbt, hvst, hterm_I, hj0, hjt, htm, _, hrows,
    hfa_front, hqb_spec, hIeq⟩ := optFore_part_structure hd L p x hr hg w hidx hsp hdec hof
  set s := I.recd.base.tslot
  set qb_stat : D4.Inc d := D4.annotate j none (D4.vacant j s .fore)
  set F_stat : D4.Frame d x.t := ⟨I.hist, D4.project (D4.skeleton p.R I.hist s) (front ++ [qb_stat])⟩
  set I_stat : Part d x.t := D4.emit L x w [] F_stat
  have hrec_s : I_stat.recd = F_stat.recd := emit_nil_recd L x w F_stat
  have hrec_I : I.recd = D4.project (D4.skeleton p.R I.hist s) (front ++ [q_back]) := by
    conv_lhs => rw [hIeq]
    exact emit_nil_recd L x w _
  -- Step 1: `I_stat` has `implicitShape = true`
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
      obtain ⟨r, hr_mem, rfl⟩ := List.mem_map.mp hn
      obtain ⟨q, hq_mem, rfl⟩ := List.mem_map.mp hr_mem
      rcases List.mem_append.mp hq_mem with hqf | hqb
      · obtain ⟨ij, _, hi, rfl⟩ := forall2_mem_left'' hfa_front hqf
        rfl
      · rcases List.mem_singleton.mp hqb with rfl; rfl
    have hall : I_stat.recd.base.rows.all RowD.isStatic = true := by
      rw [hrec_s, List.all_eq_true]
      intro r hr_mem
      obtain ⟨q, hq_mem, rfl⟩ := List.mem_map.mp hr_mem
      rcases List.mem_append.mp hq_mem with hqf | hqb
      · obtain ⟨ij, _, hi, rfl⟩ := forall2_mem_left'' hfa_front hqf
        rfl
      · rcases List.mem_singleton.mp hqb with rfl; rfl
    unfold IRec.implicitShape
    simp [htk, hall, hdec0, haux0]
  -- Step 2: `tags L x w I_stat = tags L x w I`
  have htags_eq : tags L x w I_stat = tags L x w I := by
    have hqb_rf : D4.rowFaces L x w qb_stat = D4.rowFaces L x w q_back := by
      rcases hqb_spec with rfl | ⟨r, _, rfl⟩ | ⟨r, _, rfl⟩ <;>
        simp only [D4.rowFaces, qb_stat, D4.annotate, D4.vacant]
    have hqb_tag : D4.tagOf x qb_stat.1 = D4.tagOf x q_back.1 := by
      rcases hqb_spec with rfl | ⟨r, _, rfl⟩ | ⟨r, _, rfl⟩ <;>
        simp only [D4.tagOf, qb_stat, D4.annotate, D4.vacant]
    have hqb_snd : qb_stat.2 = q_back.2 := by
      rcases hqb_spec with rfl | ⟨r, _, rfl⟩ | ⟨r, _, rfl⟩ <;> rfl
    have hrx_eq : I_stat.recd.rx = I.recd.rx := by
      rw [hrec_s, hrec_I]
      simp [F_stat, D4.project, hqb_snd]
    have htf_eq : D4.terminalFaces L x w I_stat.recd = D4.terminalFaces L x w I.recd := by
      unfold D4.terminalFaces
      have hrows_s : D4.rows I_stat.recd = front ++ [qb_stat] := hrec_s ▸ rows_project_eq'
      have hrows_I : D4.rows I.recd = front ++ [q_back] := hrec_I ▸ rows_project_eq'
      have htk_eq : I_stat.recd.base.tkind = I.recd.base.tkind := by rw [hrec_s, hrec_I]; rfl
      have htm_eq : I_stat.recd.base.tmark = I.recd.base.tmark := by rw [hrec_s, hrec_I]; rfl
      have hterm_eq : I_stat.recd.base.term = I.recd.base.term := by rw [hrec_s, hrec_I]; rfl
      rw [hrows_s, hrows_I, hrx_eq, htk_eq, htm_eq, hterm_eq]
      simp [hqb_rf]
    have hfm_eq : I_stat.recd.base.rows.filterMap (D4.tagOf x) =
        I.recd.base.rows.filterMap (D4.tagOf x) := by
      rw [hrec_s, hrec_I]
      simp [F_stat, D4.project, List.filterMap_cons, hqb_tag]
    have hdecl_eq : D4.declarations L x w I_stat.hist I_stat.recd =
        D4.declarations L x w I.hist I.recd := by
      have hhist_s : I_stat.hist = I.hist := rfl
      have hsp_eq : I_stat.recd.base.strPiv = I.recd.base.strPiv := by rw [hrec_s, hrec_I]; rfl
      have htm_eq : I_stat.recd.base.tmark = I.recd.base.tmark := by rw [hrec_s, hrec_I]; rfl
      have htk_eq : I_stat.recd.base.tkind = I.recd.base.tkind := by rw [hrec_s, hrec_I]; rfl
      unfold D4.declarations
      rw [hhist_s, hrx_eq, hsp_eq, htm_eq, htk_eq, htf_eq, hfm_eq]
    unfold tags D4.tagSets
    rw [hdecl_eq]
  -- Step 3: `[I_stat] ∈ split L p x (replayAt L p x ∅ idx)`
  have hstat_split : [I_stat] ∈ split L p x (P21.Path.replayAt L p x ∅ idx) := by
    have hdec_s : [I_stat] ∈ D4.decorate L p x w [I.hist] := by
      refine (decorate_single_optFore_iff L p x w I.hist I_stat ?_).mpr ⟨F_stat, ?_, rfl⟩
      · intro q hq
        have hrows_s : D4.rows I_stat.recd = front ++ [qb_stat] := hrec_s ▸ rows_project_eq'
        rw [hrows_s] at hq
        rcases List.mem_append.mp hq with hqf | hqb
        · obtain ⟨ij, _, hi, rfl⟩ := forall2_mem_left'' hfa_front hqf
          exact ⟨rfl, rfl, Or.inr ⟨rfl, rfl⟩⟩
        · rcases List.mem_singleton.mp hqb with rfl
          exact ⟨rfl, rfl, Or.inl ⟨rfl, Or.inl rfl⟩⟩
      · unfold D4.frames
        refine List.mem_flatMap.mpr ⟨s, ?_, List.mem_flatMap.mpr ⟨front, ?_, List.mem_map.mpr ⟨[qb_stat], ?_, rfl⟩⟩⟩
        · unfold D4.slots
          have : D4.kind (D4.terminal I.hist) = .D := by simp [hterm_I, D4.kind, kindOf, hvst]
          rw [if_pos this]; exact List.mem_finRange s
        · rw [mem_product_iff_forall₂']
          unfold D4.stopMenus
          rw [List.forall₂_map_right_iff]
          have hsk_sp : (D4.skeleton p.R I.hist s).strPiv = I.recd.base.strPiv := by
            rw [hrec_I]; rfl
          have hsk_tm : (D4.skeleton p.R I.hist s).tmark = j := by
            rw [← htm, hrec_I]; rfl
          rw [hsk_sp, hsk_tm]
          exact hfa_front.imp fun q ij ⟨hi, hq⟩ => ((stopped_mem_optFore_iff L x w hi q).mpr hq).1
        · unfold D4.terminalRows
          rw [hterm_I]; dsimp only; rw [hvst]
          exact List.mem_map.mpr ⟨qb_stat, ((atSlot_mem_optFore_iff L x w j s qb_stat).mpr (Or.inl rfl)).1, rfl⟩
    have hlay_s : P21.Occurrence.Layout L p (P21.Path.replayAt L p x ∅ idx) [b] [I_stat] := by
      unfold P21.Occurrence.Layout
      simp [I_stat, F_stat, D4.emit, hhist]
    have hhist_s : I_stat.hist = I.hist := rfl
    have hdec_s' : [I_stat] ∈ D4.decorate L p x w ([I_stat].map Part.hist) := by
      rw [List.map_singleton, hhist_s]
      exact hdec_s
    exact P21.Occurrence.split_of_nonempty (fun n hn => by simp at hn) ⟨idx, hidx, hbs⟩ hlay_s
      (by simp) (Finset.mem_biUnion.mpr ⟨w, Finset.mem_univ w, List.mem_toFinset.mpr hdec_s'⟩)
  have hpad_eq : I_stat.recd.base.pad L.block.toV1 = I.recd.base.pad L.block.toV1 := by
    rw [hrec_s, hrec_I]
    simp only [F_stat, D4.project, IRec.pad, IRec.first, IRec.last]
  exact ⟨I_stat, hstat_impl, htags_eq, hpad_eq, hstat_split⟩

lemma two_le_plan_g (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) :
    2 ≤ (plan hd Q ε h).block.g := by
  change 2 ≤ D0.gap d (D0.small hd ε)
  exact le_trans (by decide : 2 ≤ 6) (le_max_left 6 _)

/-- **Cover-factor exponential bound on any `isOptForePart`** via its static shadow
`I_stat` (which has identical `tags` and `implicitShape = true` inside `split L₀ p x a`). -/
theorem optFore_cover_norm (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (hr : 1 ≤ p.R) (w : Word d x.t)
    (y : Ω (plan hd Q ε h) p x)
    {idx : P21.Path.Index d x.t} (hidx : idx ∈ P21.Path.indices (plan hd Q ε h) p x ∅)
    {I : Part d x.t} (hsp : [I] ∈ split (plan hd Q ε h) p x (P21.Path.replayAt (plan hd Q ε h) p x ∅ idx))
    (hdec : [I] ∈ D4.decorate (plan hd Q ε h) p x w [I.hist])
    (hof : isOptForePart (plan hd Q ε h) p x I) :
    let L₀ := plan hd Q ε h
    ‖D8.coverFactor L₀ p x w y I‖ ≤
      Real.exp ((D0.small hd ε / 2) * ((I.recd.base.pad L₀.block.toV1).card : ℝ)) := by
  dsimp only
  have hg : 2 ≤ (plan hd Q ε h).block.g := two_le_plan_g hd Q ε h
  obtain ⟨I_stat, hstat_impl, htags_eq, hpad_eq, hstat_split⟩ :=
    optFore_static_shadow hd (plan hd Q ε h) p x hr hg w hidx hsp hdec hof
  have hcov_eq : D8.coverFactor (plan hd Q ε h) p x w y I = D8.coverFactor (plan hd Q ε h) p x w y I_stat := by
    unfold D8.coverFactor; rw [htags_eq]
  have ha_inv := (P23.sentinel_valid (plan hd Q ε h) p x (n := rounds (plan hd Q ε h) p x ∅) hr hg
    (P12.altCodex.final_at hidx)).1
  have h1 := P12.cover_norm (plan hd Q ε h) p x w y I_stat hstat_impl
  have h2 := (P6.split_bounds hd Q ε h p x w I_stat ha_inv hstat_split hstat_impl).1
  rw [hcov_eq, ← hpad_eq]
  refine h1.trans (Real.exp_le_exp.mpr ?_)
  have hε0 : (D6.Grid (plan hd Q ε h) p x).ε0 = D0.small hd ε / (2 * (plan hd Q ε h).Ctag) := rfl
  have hCtag : 0 < (plan hd Q ε h).Ctag := D0.tagPrice_pos hd _
  have hsm : 0 < D0.small hd ε := D0.small_pos hd h
  have h2' : ((((tags (plan hd Q ε h) x w I_stat).map fun e => e.2.card).sum : ℕ) : ℝ) ≤
      (plan hd Q ε h).Ctag * ((I_stat.recd.base.pad (plan hd Q ε h).block.toV1).card : ℝ) := by
    rw [Nat.cast_list_sum, List.map_map]; exact h2
  have hfac : 0 ≤ D0.small hd ε / (2 * (plan hd Q ε h).Ctag) := by positivity
  rw [hε0]
  calc (D0.small hd ε / (2 * (plan hd Q ε h).Ctag)) *
          ((((tags (plan hd Q ε h) x w I_stat).map fun e => e.2.card).sum : ℕ) : ℝ)
      ≤ (D0.small hd ε / (2 * (plan hd Q ε h).Ctag)) *
          ((plan hd Q ε h).Ctag * ((I_stat.recd.base.pad (plan hd Q ε h).block.toV1).card : ℝ)) :=
        mul_le_mul_of_nonneg_left h2' hfac
    _ = D0.small hd ε / 2 * ((I_stat.recd.base.pad (plan hd Q ε h).block.toV1).card : ℝ) := by
        field_simp [hCtag.ne']

/-- Extra cost `RowD.kappa` contributed by the terminal `.fore` row kind. -/
def foreTermKappa : CTerm → ℕ
  | .n16A r => 1 + r
  | .n16E r => 1 + r
  | _ => 0

/-- Exact `IRec.cost` bound for any `isOptForePart` with `FreeIso` profile `(k, l, G)`. -/
theorem optFore_cost_le (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (hr : 1 ≤ p.R) (ht : (plan hd Q ε h).block.g + 1 < x.t)
    (w : Word d x.t)
    {idx : P21.Path.Index d x.t} (hidx : idx ∈ P21.Path.indices (plan hd Q ε h) p x ∅)
    {I : Part d x.t} (hsp : [I] ∈ split (plan hd Q ε h) p x (P21.Path.replayAt (plan hd Q ε h) p x ∅ idx))
    (hdec : [I] ∈ D4.decorate (plan hd Q ε h) p x w [I.hist])
    (hof : isOptForePart (plan hd Q ε h) p x I)
    {z : Profile d} (hfit : P12.FitsProfile I z) :
    let L₀ := plan hd Q ε h
    let k := I.recd.base.kDeg
    let l := I.recd.base.lCont
    let G := I.recd.base.Gst
    let padB := G + (D0.span d (D0.small hd ε) + 2 * L₀.block.g + 4) * k + l + (L₀.block.g + 1)
    ∀ (t_back : CTerm),
      (I.recd.base.rows.getLast?.map RowD.term = some t_back) →
      I.cost ≤ 2 * k + l + padB + foreTermKappa t_back := by
  dsimp only
  have hg : 2 ≤ (plan hd Q ε h).block.g := two_le_plan_g hd Q ε h
  obtain ⟨hF, b, v, j, front, q_back, _, hhist, hbt, hvst, hterm_I, _, _, _, _, hrows, hfa_front,
    hqb_spec, hIeq⟩ := optFore_part_structure hd (plan hd Q ε h) p x hr hg w hidx hsp hdec hof
  have hIint : I.intrinsic = I.hist.src.degree p.R := by
    rw [hIeq, emit_nil_intrinsic]; rfl
  have hdeg_tot := (free_bounds hd Q ε h p x hr ht hF hfit rfl hIint).2.2.2.2.2
  have hpad_le := free_pad_card_le hd Q ε h p x hr hF
  have hcost_eq : I.cost = I.recd.base.cost (plan hd Q ε h).block.toV1 := by
    rw [hIeq, emit_nil_cost, emit_nil_recd]
  have hudeg_eq : I.recd.base.udeg = I.intrinsic := by
    rw [hIeq, emit_nil_intrinsic, emit_nil_recd]
  have hdec0 : I.recd.base.dec = 0 := by
    rw [hIeq, emit_nil_recd]; simp [D4.project, D4.skeleton, D4.added, hterm_I]
  have hnw : I.recd.base.tkind ≠ .wall := by rw [hof.1.1]; decide
  have hlen_rows : I.recd.base.rows.length ≤ I.recd.base.kDeg := by
    have hr_len : I.recd.base.rows.length = front.length + 1 := by
      rw [hIeq, emit_nil_recd]; simp [D4.project]
    have hfl : front.length = I.recd.base.strPiv.length := by
      have := hfa_front.length_eq
      rw [List.length_zip] at this
      cases hs : I.recd.base.strPiv with
      | nil => simp [hs] at this; exact congrArg List.length this
      | cons _ _ => simp [hs] at this; exact this
    obtain ⟨B, v0, ha, _, _, _, _, _, hw_all, hterm₀, hstr₀, hpiv, _, _, _, _, _⟩ :=
      free_one_part hd hr hg hF
    have hsp_len : I.recd.base.strPiv.length = B.stretch.length := by rw [hpiv, List.length_map]
    -- Every word in `B.stretch ++ [v0]` has `1 ≤ deg` from `lemmaC_bound`
    have hdeg_ge : B.stretch.length + 1 ≤ I.recd.base.kDeg := by
      have hk1 : ∀ u ∈ B.stretch ++ [v0], 1 ≤ u.deg := by
        obtain ⟨hm, hreach⟩ := P23.sentinel_reach (plan hd Q ε h) p x (n := rounds (plan hd Q ε h) p x ∅) ha
        have hP : ∀ i ∈ insert 0 (insert x.t (∅ : Finset ℕ)), i ≤ x.t := by simp
        have hn : (plan hd Q ε h).block.g + 2 ≤ (plan hd Q ε h).block.c1WL := by
          change (plan hd Q ε h).block.g + 2 ≤ 4 * (d + 1) + (plan hd Q ε h).block.g; omega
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
  intro t_back ht_back
  have hrows_list : I.recd.base.rows = front.map Prod.fst ++ [q_back.1] := by
    rw [hIeq, emit_nil_recd]; simp [D4.project]
  have hqb_term : q_back.1.term = t_back := by
    rw [hrows_list, List.getLast?_append_of_ne_nil _ (by simp)] at ht_back
    simpa using ht_back
  have hkappa_sum : (I.recd.base.rows.map RowD.kappa).sum = foreTermKappa t_back := by
    rw [hrows_list, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have hfz : ((front.map Prod.fst).map RowD.kappa).sum = 0 := by
      rw [List.sum_eq_zero_iff]
      intro n hn
      obtain ⟨r, hr_mem, rfl⟩ := List.mem_map.mp hn
      obtain ⟨q, hq_mem, rfl⟩ := List.mem_map.mp hr_mem
      obtain ⟨ij, _, hi, rfl⟩ := forall2_mem_left'' hfa_front hq_mem
      rfl
    rw [hfz, zero_add]
    rcases hqb_spec with rfl | ⟨r, _, rfl⟩ | ⟨r, _, rfl⟩
    · rw [← hqb_term]; simp [RowD.kappa, foreTermKappa, D4.annotate, D4.vacant]
    · rw [← hqb_term]; simp [RowD.kappa, foreTermKappa, D4.annotate, D4.vacant]
    · rw [← hqb_term]; simp [RowD.kappa, foreTermKappa, D4.annotate, D4.vacant]
  rw [hcost_eq, IRec.cost, if_neg hnw, hdec0, hkappa_sum, hudeg_eq]
  change degTotal I.intrinsic + I.recd.base.lCont + (I.recd.base.pad (plan hd Q ε h).block.toV1).card + 0 +
      I.recd.base.rows.length + foreTermKappa t_back ≤ _
  rw [hdeg_tot]
  omega

/-- Exact bound on the product of `.stop .static` front rows in `rawExactNoMul` matching
the gap product of `profile_weighted_sum_le` verbatim. -/
theorem optFore_stop_prod_le (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (hr : 1 ≤ p.R) (w : Word d x.t)
    (η : D6.Sample (plan hd Q ε h) p x)
    {idx : P21.Path.Index d x.t} (hidx : idx ∈ P21.Path.indices (plan hd Q ε h) p x ∅)
    {I : Part d x.t} (hsp : [I] ∈ split (plan hd Q ε h) p x (P21.Path.replayAt (plan hd Q ε h) p x ∅ idx))
    (hdec : [I] ∈ D4.decorate (plan hd Q ε h) p x w [I.hist])
    (hof : isOptForePart (plan hd Q ε h) p x I)
    {z : Profile d} (hfit : P12.FitsProfile I z)
    {front : List (D4.Inc d)} {q_back : D4.Inc d}
    (hrows : D4.rows I.recd = front ++ [q_back]) :
    let L₀ := plan hd Q ε h
    ‖(front.map fun q => unitFixedRowNoForeMul L₀ p x w hd η I.recd q).prod‖ ≤
      ∏ i : Fin z.1,
        ((d : ℝ) - 1) * |D0.proj5 hd ε| *
          ((d : ℝ)⁻¹ * Real.exp (D0.early hd ε)) ^ (z.2.2.2.1 i) := by
  dsimp only
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hg : 2 ≤ (plan hd Q ε h).block.g := two_le_plan_g hd Q ε h
  obtain ⟨hF, b, v, j, front', qb', _, _, _, _, _, _, _, htm, hpw, hrows', hfa', _, _⟩ :=
    optFore_part_structure hd (plan hd Q ε h) p x hr hg w hidx hsp hdec hof
  have hfront_eq : front = front' := List.append_inj_left' (hrows.symm.trans hrows') rfl
  subst hfront_eq
  -- Each front row `(q, ij)` has `D5.stopGap I.recd.base q.1.pos = ij.2 - ij.1`
  have hrow_bd : ∀ (q : D4.Inc d) (ij : D4.Span),
      ij ∈ I.recd.base.strPiv.zip (I.recd.base.strPiv.tail ++ [j]) →
      (∃ hi : ij.1 < x.t, q = D4.annotate ij.1 none (D4.vacant ij.1 (slotL (letterAt w ⟨ij.1, hi⟩)) .stop)) →
      ‖unitFixedRowNoForeMul (plan hd Q ε h) p x w hd η I.recd q‖ ≤
        ((d : ℝ) - 1) * |D0.proj5 hd ε| * ((d : ℝ)⁻¹ * Real.exp (D0.early hd ε)) ^ (ij.2 - ij.1) := by
    intro q ij hij ⟨hi, hq⟩
    subst hq
    have hsg := (stopGap_of_pairwise (htm.symm ▸ hpw) (htm.symm ▸ hij)).1
    unfold unitFixedRowNoForeMul
    cases hind : D6.index x I.recd (D4.annotate ij.1 none (D4.vacant ij.1 (slotL (letterAt w ⟨ij.1, hi⟩)) .stop)) with
    | none =>
      rw [norm_zero]
      exact mul_nonneg (mul_nonneg (by linarith) (abs_nonneg _)) (by positivity)
    | some idx' =>
      have hne_fore : (D4.annotate (d := d) ij.1 none (D4.vacant ij.1 (slotL (letterAt w ⟨ij.1, hi⟩)) .stop)).1.ch ≠ .fore := by
        simp [D4.annotate, D4.vacant]
      rw [if_neg hne_fore, norm_mul]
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
      calc ‖D8.multiplier x w _‖ * ‖altAgy.unitBefore (plan hd Q ε h) p x w η I.recd _ idx'‖
          ≤ ((d : ℝ) - 1) * (|D0.proj5 hd ε| * ((d : ℝ)⁻¹ * Real.exp (D0.early hd ε)) ^ (ij.2 - ij.1)) :=
            mul_le_mul hm hub (norm_nonneg _) (by linarith)
        _ = _ := by ring
  -- Relate `I.recd.base.strPiv.zip (I.recd.base.strPiv.tail ++ [j])` differences to `P12.gaps` = `List.ofFn z.2.2.2.1`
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
    rw [hzip_gaps, ← htm]
    exact hfit.2.symm
  have hprod_le : ∀ (fs : List (D4.Inc d)) (zs : List D4.Span),
      List.Forall₂ (fun q ij => ∃ hi : ij.1 < x.t,
          q = D4.annotate ij.1 none (D4.vacant ij.1 (slotL (letterAt w ⟨ij.1, hi⟩)) .stop)) fs zs →
      (∀ ij ∈ zs, ij ∈ I.recd.base.strPiv.zip (I.recd.base.strPiv.tail ++ [j])) →
      ‖(fs.map fun q => unitFixedRowNoForeMul (plan hd Q ε h) p x w hd η I.recd q).prod‖ ≤
        (zs.map fun ij => ((d : ℝ) - 1) * |D0.proj5 hd ε| *
          ((d : ℝ)⁻¹ * Real.exp (D0.early hd ε)) ^ (ij.2 - ij.1)).prod := by
    intro fs zs hrel
    induction hrel with
    | nil => intro _; simp only [List.map_nil, List.prod_nil, norm_one, le_refl]
    | @cons q ij qs ijs hq _ ih =>
      intro hsub
      simp only [List.map_cons, List.prod_cons, norm_mul]
      have h1 := hrow_bd q ij (hsub ij List.mem_cons_self) hq
      have h2 := ih (fun p hp => hsub p (List.mem_cons_of_mem _ hp))
      have hnn : 0 ≤ ((d : ℝ) - 1) * |D0.proj5 hd ε| *
          ((d : ℝ)⁻¹ * Real.exp (D0.early hd ε)) ^ (ij.2 - ij.1) :=
        mul_nonneg (mul_nonneg (by linarith) (abs_nonneg _)) (by positivity)
      exact mul_le_mul h1 h2 (norm_nonneg _) hnn
  refine (hprod_le front _ hfa' (fun _ h => h)).trans (le_of_eq ?_)
  have hmap_comp : (I.recd.base.strPiv.zip (I.recd.base.strPiv.tail ++ [j])).map
        (fun ij => ((d : ℝ) - 1) * |D0.proj5 hd ε| * ((d : ℝ)⁻¹ * Real.exp (D0.early hd ε)) ^ (ij.2 - ij.1)) =
      ((I.recd.base.strPiv.zip (I.recd.base.strPiv.tail ++ [j])).map fun ij => ij.2 - ij.1).map
        (fun g => ((d : ℝ) - 1) * |D0.proj5 hd ε| * ((d : ℝ)⁻¹ * Real.exp (D0.early hd ε)) ^ g) := by
    rw [List.map_map]; rfl
  rw [hmap_comp, hgaps_eq, List.map_ofFn, Fin.prod_ofFn]
  rfl

lemma unitBefore_fore_eq (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
    (η : D6.Sample L p x) (I : IRec2 d) (j : Fin x.t) (s : Fin d) (t_back : CTerm) :
    altAgy.unitBefore L p x w η I { D4.vacant j.val s .fore with term := t_back }
        (.inr (j.castSucc, s)) =
      ((1 - spinV η.1 (D6.vertex x w j.val) : ℝ) : ℂ) *
        (altAgy.foreTerm x L w (D6.observed x L p η) (.inr (j.castSucc, s))
          { D4.vacant j.val s .fore with term := t_back } : ℂ) := by
  unfold altAgy.unitBefore altAgy.foreTerm D8.vacancy P7.Matrix.env
  cases t_back <;> simp [D4.vacant]

/-- **Exact pointwise norm bound on `rawExactNoMul I`** for any `isOptForePart` with profile `z`. -/
theorem optFore_rawExactNoMul_le (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (hr : 1 ≤ p.R) (ht : (plan hd Q ε h).block.g + 1 < x.t)
    (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
    {u : U3} (hu : ∀ i, ‖u i‖ ≤ (plan hd Q ε h).K.ρu)
    {zv : ℂ} (hzv : ‖zv‖ ≤ Real.exp (plan hd Q ε h).K.ν)
    {idx : P21.Path.Index d x.t} (hidx : idx ∈ P21.Path.indices (plan hd Q ε h) p x ∅)
    {I : Part d x.t} (hsp : [I] ∈ split (plan hd Q ε h) p x (P21.Path.replayAt (plan hd Q ε h) p x ∅ idx))
    (hdec : [I] ∈ D4.decorate (plan hd Q ε h) p x w [I.hist])
    (hof : isOptForePart (plan hd Q ε h) p x I)
    {z : Profile d} (hfit : P12.FitsProfile I z)
    {j : Fin x.t} (htm : I.recd.base.tmark = j.val)
    {s : Fin d} (hts : I.recd.base.tslot = s)
    {t_back : CTerm}
    (htb : I.recd.base.rows.getLast?.map RowD.term = some t_back) :
    let L₀ := plan hd Q ε h
    let k := I.recd.base.kDeg
    let l := I.recd.base.lCont
    let G := I.recd.base.Gst
    let padB := G + (D0.span d (D0.small hd ε) + 2 * L₀.block.g + 4) * k + l + (L₀.block.g + 1)
    ‖rawExactNoMul hd Q ε h p x w η a u zv I‖ ≤
      (D0.tube hd ε h) ^ k *
      P12.altCodex.scale d k (2 * (k - (z.1 + 1)) + 1) l *
      (∏ i : Fin z.1,
        ((d : ℝ) - 1) * |D0.proj5 hd ε| *
          ((d : ℝ)⁻¹ * Real.exp (D0.early hd ε)) ^ (z.2.2.2.1 i)) *
      Real.exp ((D0.small hd ε / 2) * (padB : ℝ) + D0.tube hd ε h * ((2 * k + l + padB : ℕ) : ℝ)) *
      Real.exp (D0.tube hd ε h * (foreTermKappa t_back : ℝ)) *
      |altAgy.foreTerm x L₀ w (D6.observed x L₀ p η) (.inr (j.castSucc, s))
        { D4.vacant j.val s .fore with term := t_back }| := by
  dsimp only
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hg : 2 ≤ (plan hd Q ε h).block.g := two_le_plan_g hd Q ε h
  obtain ⟨hF, _, _, j0, front, q_back, _, _, _, _, _, _, hj0t, htm0, _, hrows, _, hqb_spec, hIeq⟩ :=
    optFore_part_structure hd (plan hd Q ε h) p x hr hg w hidx hsp hdec hof
  have hj_eq : j0 = j.val := htm0.symm.trans htm
  subst hj_eq
  set k := I.recd.base.kDeg
  set l := I.recd.base.lCont
  set G := I.recd.base.Gst
  set padB := G + (D0.span d (D0.small hd ε) + 2 * (plan hd Q ε h).block.g + 4) * k + l + ((plan hd Q ε h).block.g + 1)
  have hIint : I.intrinsic = I.hist.src.degree p.R := by
    rw [hIeq, emit_nil_intrinsic]; rfl
  have hdeg_tot := (free_bounds hd Q ε h p x hr ht hF hfit rfl hIint).2.2.2.2.2
  -- 1. `mon` bound
  have hmon : ‖mon (D8.uGrade [I]) u‖ ≤ (D0.tube hd ε h) ^ k := by
    have hug : D8.uGrade [I] = I.intrinsic := by simp [D8.uGrade]
    rw [hug]
    unfold mon
    change ‖u 0 ^ I.intrinsic.1 * u 1 ^ I.intrinsic.2.1 * u 2 ^ I.intrinsic.2.2‖ ≤
      (D0.tube hd ε h) ^ I.recd.base.kDeg
    rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, ← hdeg_tot]
    unfold degTotal
    rw [pow_add, pow_add]
    have hρu : 0 ≤ D0.tube hd ε h := (D0.tube_pos hd ε h).le
    exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hu 0) _)
      (pow_le_pow_left₀ (norm_nonneg _) (hu 1) _) (pow_nonneg (norm_nonneg _) _) (pow_nonneg hρu _))
      (pow_le_pow_left₀ (norm_nonneg _) (hu 2) _) (pow_nonneg (norm_nonneg _) _)
      (mul_nonneg (pow_nonneg hρu _) (pow_nonneg hρu _))
  -- 2. `z ^ zGrade` bound
  have hzpow : ‖zv ^ D8.zGrade [I]‖ ≤
      Real.exp (D0.tube hd ε h * ((2 * k + l + padB : ℕ) : ℝ)) *
        Real.exp (D0.tube hd ε h * (foreTermKappa t_back : ℝ)) := by
    have hzg : D8.zGrade [I] = I.cost := by simp [D8.zGrade]
    rw [hzg, norm_pow, ← Real.exp_add, ← mul_add]
    have hcost := optFore_cost_le hd Q ε h p x hr ht w hidx hsp hdec hof hfit t_back htb
    have h1 : ‖zv‖ ^ I.cost ≤ Real.exp ((I.cost : ℝ) * D0.tube hd ε h) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (norm_nonneg _) hzv I.cost
    refine h1.trans (Real.exp_le_exp.mpr ?_)
    rw [mul_comm]
    have hcost_r : (I.cost : ℝ) ≤ ((2 * k + l + padB : ℕ) : ℝ) + (foreTermKappa t_back : ℝ) := by
      exact_mod_cast hcost
    exact mul_le_mul_of_nonneg_left hcost_r (D0.tube_pos hd ε h).le
  -- 3. `D9.replay` bound
  have hrep := free_replay_cap hd Q ε h p x hr w
    (Readers.atTail (plan hd Q ε h) p x η a (P8.basePoint (plan hd Q ε h) p x).2.2.2) hF hfit
  -- 4. `D8.coverFactor` bound
  have hcov : ‖D8.coverFactor (plan hd Q ε h) p x w (Readers.atTail (plan hd Q ε h) p x η a (P8.basePoint (plan hd Q ε h) p x).2.2.2) I‖ ≤
      Real.exp ((D0.small hd ε / 2) * (padB : ℝ)) := by
    refine (optFore_cover_norm hd Q ε h p x hr w _ hidx hsp hdec hof).trans (Real.exp_le_exp.mpr ?_)
    have hpl : ((I.recd.base.pad (plan hd Q ε h).block.toV1).card : ℝ) ≤ (padB : ℝ) :=
      Nat.cast_le.mpr (free_pad_card_le hd Q ε h p x hr hF)
    exact mul_le_mul_of_nonneg_left hpl (div_nonneg (D0.small_pos hd h).le (by norm_num))
  -- 5. `Copies.fixed` product ≤ 1
  have hfix : ‖∏ j' : Fin x.t, Copies.fixed Q (ReplayScale.owners (plan hd Q ε h) p [I] j')‖ ≤ 1 := by
    rw [norm_prod]
    exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j' _ => Copies.fixed_bound Q hd _)
  -- 6. Front `.stop` product
  have hfront := optFore_stop_prod_le hd Q ε h p x hr w η hidx hsp hdec hof hfit hrows
  -- 7. Back `.fore` row bound (multiplier is stripped to `1`!)
  have hqb_eq : q_back = D4.annotate j.val none { D4.vacant j.val s .fore with term := t_back } := by
    have hrows_list : I.recd.base.rows = front.map Prod.fst ++ [q_back.1] := by
      rw [hIeq, emit_nil_recd]; simp [D4.project]
    have hterm_eq : q_back.1.term = t_back := by
      rw [hrows_list, List.getLast?_append_of_ne_nil _ (by simp)] at htb
      simpa using htb
    rw [hts] at hqb_spec
    rcases hqb_spec with rfl | ⟨r, _, rfl⟩ | ⟨r, _, rfl⟩
    · rw [← hterm_eq]; rfl
    · rw [← hterm_eq]; rfl
    · rw [← hterm_eq]; rfl
  have hback : ‖unitFixedRowNoForeMul (plan hd Q ε h) p x w hd η I.recd q_back‖ ≤
      |altAgy.foreTerm x (plan hd Q ε h) w (D6.observed x (plan hd Q ε h) p η) (.inr (j.castSucc, s))
        { D4.vacant j.val s .fore with term := t_back }| := by
    rw [hqb_eq]
    have hind : D6.index x I.recd (D4.annotate j.val none { D4.vacant j.val s .fore with term := t_back }) =
        some (.inr (j.castSucc, s)) := by
      unfold D6.index D6.atFin
      simp [D4.annotate, D4.vacant, Nat.lt_succ_of_lt j.isLt, s.isLt]
      exact Fin.ext rfl
    unfold unitFixedRowNoForeMul
    rw [hind]
    have hch_f : (D4.annotate (d := d) j.val none { D4.vacant j.val s .fore with term := t_back }).1.ch = .fore := rfl
    dsimp only
    rw [if_pos hch_f, one_mul]
    have hb := unitBefore_fore_eq (plan hd Q ε h) p x w η I.recd j s t_back
    change ‖altAgy.unitBefore (plan hd Q ε h) p x w η I.recd
        { D4.vacant j.val s .fore with term := t_back } (.inr (j.castSucc, s))‖ ≤ _
    rw [hb, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have hvac : |1 - spinV η.1 (D6.vertex x w j.val)| ≤ 1 := by
      unfold spinV; split_ifs <;> norm_num
    exact (mul_le_mul_of_nonneg_right hvac (abs_nonneg _)).trans (one_mul _).le
  -- Combine all 7 factors
  unfold rawExactNoMul
  dsimp only
  rw [hrows, List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
    norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul]
  have hprod_nn : 0 ≤ ∏ i : Fin z.1,
      ((d : ℝ) - 1) * |D0.proj5 hd ε| *
        ((d : ℝ)⁻¹ * Real.exp (D0.early hd ε)) ^ (z.2.2.2.1 i) :=
    prod_nonneg fun _ _ => mul_nonneg (mul_nonneg (by linarith) (abs_nonneg _)) (by positivity)
  have hsc_nn : 0 ≤ P12.altCodex.scale d k (2 * (k - (z.1 + 1)) + 1) l := by
    unfold P12.altCodex.scale; have := (thetaW_pos hd).le; have := zero_le_one.trans (stagePrice_one d); positivity
  have hcomb :
      ‖mon (D8.uGrade [I]) u‖ * ‖zv ^ D8.zGrade [I]‖ *
        (‖D9.replay (plan hd Q ε h) p x w (Readers.atTail (plan hd Q ε h) p x η a (P8.basePoint (plan hd Q ε h) p x).2.2.2) true I‖ *
          ‖D8.coverFactor (plan hd Q ε h) p x w (Readers.atTail (plan hd Q ε h) p x η a (P8.basePoint (plan hd Q ε h) p x).2.2.2) I‖ *
          (‖(front.map fun q => unitFixedRowNoForeMul (plan hd Q ε h) p x w hd η I.recd q).prod‖ *
            ‖unitFixedRowNoForeMul (plan hd Q ε h) p x w hd η I.recd q_back‖)) *
        ‖∏ j' : Fin x.t, Copies.fixed Q (ReplayScale.owners (plan hd Q ε h) p [I] j')‖ ≤
      ((D0.tube hd ε h) ^ k *
        (Real.exp (D0.tube hd ε h * ((2 * k + l + padB : ℕ) : ℝ)) *
          Real.exp (D0.tube hd ε h * (foreTermKappa t_back : ℝ)))) *
        (P12.altCodex.scale d k (2 * (k - (z.1 + 1)) + 1) l *
          Real.exp ((D0.small hd ε / 2) * (padB : ℝ)) *
          ((∏ i : Fin z.1, ((d : ℝ) - 1) * |D0.proj5 hd ε| *
              ((d : ℝ)⁻¹ * Real.exp (D0.early hd ε)) ^ (z.2.2.2.1 i)) *
            |altAgy.foreTerm x (plan hd Q ε h) w (D6.observed x (plan hd Q ε h) p η) (.inr (j.castSucc, s))
              { D4.vacant j.val s .fore with term := t_back }|)) * 1 := by
    have htb0 : 0 ≤ (D0.tube hd ε h) ^ k := pow_nonneg (D0.tube_pos hd ε h).le k
    gcongr
  refine hcomb.trans (le_of_eq ?_)
  rw [Real.exp_add]
  ring

end OptForeStructure

end CritFPTAS.CA1V2J.P16.altAgy
end
