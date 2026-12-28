import CritFPTAS.CA1V2_P7K_S3w_Decl

/-!
# CA-1 v2, P7K, Step 3 (validity of a wiring). Every landing passes the unfiltered tests

A wired row is a matched matrix row, a landed demand or an untouched frame row
(`arrows_cases`). On frames whose positions satisfy `FramePos` (gap rule, the end
sentinel, word spans), every wiring of `D4.decorate` satisfies the well-formedness `WF4`
of each part (`wf4_part`), the narrow self-target rule and the unfiltered `ValidR2NoL3`
(`valid_wired`); the two (B22) window clauses and the obstacle tests are carried over.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S3w
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d m : ℕ}

/-- The positional facts of a frame of a residual grouping. -/
structure FramePos (L : Plan d) (x : Instc d) (F : D4.Frame d x.t) : Prop where
  first : F.recd.base.tkind ≠ .wall → ell0 ≤ F.recd.base.first
  firstLast : F.recd.base.first ≤ F.recd.base.last
  lastT : F.recd.base.last ≤ x.t
  lastG : F.recd.base.tkind ≠ .wall → F.recd.base.last + L.block.g ≤ x.t + 1
  tmark : F.recd.base.first ≤ F.recd.base.tmark ∧ F.recd.base.tmark ≤ F.recd.base.last
  pos : ∀ q ∈ D4.rows F.recd, F.recd.base.first ≤ q.1.pos ∧ q.1.pos ≤ F.recd.base.last
  wd : ∀ q ∈ D4.rows F.recd, F.recd.base.first ≤ q.2.wd ∧ q.2.wd ≤ F.recd.base.last
  rowWord : ∀ q ∈ D4.rows F.recd, q.2.wd = F.recd.base.rowWord q.1
  key : ((D4.rows F.recd).map fun q => (q.1.pos, roleField q)).Nodup

variable {L : Plan d} {x : Instc d} {w : Word d x.t}

/-- The three kinds of wired rows (CA1V2_D4.lean:579). -/
theorem arrows_cases {ds : List (D4.Declaration x.V)} {rs : List (D4.Inc d)} {q0 q : D4.Inc d}
    (h : q ∈ D4.arrows x w ds rs q0) :
    (q0.1.ch = .mat ∧ ∃ y ∈ rs, ∃ o e o', q0.1.matIO = some (o, e) ∧ y.1.matIO = some (e, o') ∧
        q0.2.wd ≠ y.2.wd ∧
        q = ({q0.1 with tgt := some y.2.wd}, {q0.2 with out := OutK.mat, rcv := some y.2.rid})) ∨
    (D4.demand q0.1 = true ∧ ∃ a D f n, D4.tagOf x q0.1 = some a ∧ D ∈ ds ∧
        (q0.2.wd ≠ D.owner ∨ D.str = true) ∧
        D.faces.zipIdx.find? (fun z => decide (a ∈ z.1.tags)) = some (f, n) ∧
        q = landInc x w q0 a D f n) ∨
    (q0.1.ch ≠ .mat ∧ D4.demand q0.1 = false ∧ q = q0) := by
  unfold D4.arrows at h
  split at h
  · rename_i hc
    obtain ⟨y, hy, hm⟩ := List.mem_filterMap.mp h
    obtain ⟨o, e, o', h1, h2, hw, rfl⟩ := matchInput_eq hm
    exact .inl ⟨hc, y, hy, o, e, o', h1, h2, hw, rfl⟩
  · rename_i hc
    split at h
    · rename_i hd
      split at h
      · rename_i a ha
        obtain ⟨D, hD, hl⟩ := List.mem_filterMap.mp h
        obtain ⟨hg, f, n, hf, rfl⟩ := land_eq hl
        exact .inr (.inl ⟨hd, a, D, f, n, ha, hD, hg, hf, rfl⟩)
      · simp at h
    · rename_i hd
      rw [List.mem_singleton.mp h]
      exact .inr (.inr ⟨hc, by simpa using hd, rfl⟩)

theorem face_of_find {D : D4.Declaration x.V} {a : Key x.V} {f : D4.Face x.V} {n : ℕ}
    (h : D.faces.zipIdx.find? (fun z => decide (a ∈ z.1.tags)) = some (f, n)) : f ∈ D.faces :=
  List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp (List.mem_of_find?_eq_some h))

theorem rowWord_congr {I J : IRec d} {r r' : RowD} (h1 : I.str = J.str) (h2 : I.strPiv = J.strPiv)
    (h3 : I.tmark = J.tmark) (h4 : r.pos = r'.pos) : I.rowWord r = J.rowWord r' := by
  unfold IRec.rowWord
  rw [h1, h2, h3, h4]

theorem wins_sub {I : IRec d} {S : Finset ℕ} (h : ∀ r ∈ I.rows, r.suppWin ⊆ S) : I.wins ⊆ S := by
  unfold IRec.wins
  generalize I.rows = l at h
  induction l with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact Finset.union_subset (h r (List.mem_cons_self ..))
      (ih fun r' hr' => h r' (List.mem_cons_of_mem _ hr'))

theorem tgts_sub {I : IRec d} {S : Finset ℕ} (h : ∀ r ∈ I.rows, ∀ a, r.tgt = some a → a ∈ S) :
    I.tgts ⊆ S := by
  unfold IRec.tgts
  intro a ha
  obtain ⟨r, hr, he⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp ha)
  exact h r hr a he

theorem aux_le_cost {I : IRec d} (K : PhiConst) (h : I.aux = (I.rows.map D4.auxGrade).sum) :
    I.aux ≤ I.cost K := by
  have hk : (I.rows.map D4.auxGrade).sum ≤ (I.rows.map RowD.kappa).sum := by
    apply List.sum_le_sum
    intro r _
    unfold D4.auxGrade RowD.kappa
    split <;> simp_all <;> omega
  unfold IRec.cost
  omega

/-- A wired frame: its rows and its record. -/
theorem wire_rows {ds : List (D4.Declaration x.V)} {rs : List (D4.Inc d)} {F G : D4.Frame d x.t}
    (hG : G ∈ D4.wire x w ds rs F) :
    ∃ qs, List.Forall₂ (fun q0 q => q ∈ D4.arrows x w ds rs q0) (D4.rows F.recd) qs ∧
      G = {F with recd := D4.project F.recd.base qs} := by
  obtain ⟨qs, hqs, rfl⟩ := List.mem_map.mp hG
  exact ⟨qs, product_map_iff.mp hqs, rfl⟩

theorem map_coreX_eq {α : Type*} {l l' : List (RowX d)} (hl : l.map coreX = l'.map coreX)
    (f : RowX d → α) (hf : ∀ u, f (coreX u) = f u) : l.map f = l'.map f := by
  have e1 : l.map f = (l.map coreX).map f := by
    rw [List.map_map]
    exact List.map_congr_left fun r _ => (hf r).symm
  have e2 : l'.map f = (l'.map coreX).map f := by
    rw [List.map_map]
    exact List.map_congr_left fun r _ => (hf r).symm
  rw [e1, e2, hl]

theorem rows_fst {I : IRec2 d} (h : I.rx.length = I.base.rows.length) :
    (D4.rows I).map Prod.fst = I.base.rows := by
  unfold D4.rows
  exact List.map_fst_zip (by omega)

theorem rows_snd {I : IRec2 d} (h : I.rx.length = I.base.rows.length) :
    (D4.rows I).map Prod.snd = I.rx := by
  unfold D4.rows
  exact List.map_snd_zip (by omega)

theorem recSame_wired {F : D4.Frame d x.t} (hgen : FrameGen x F) {qs : List (D4.Inc d)}
    (hsame : List.Forall₂ Same (D4.rows F.recd) qs) :
    RecSame (D4.project F.recd.base qs) F.recd := by
  have hr : qs.map (fun q => coreRow q.1) = (D4.rows F.recd).map (fun q => coreRow q.1) :=
    forall₂_map_eq (fun a b hab => hab.1) hsame
  have hx : qs.map (fun q => coreX q.2) = (D4.rows F.recd).map (fun q => coreX q.2) :=
    forall₂_map_eq (fun a b hab => hab.2) hsame
  have ha : qs.map (fun q => D4.auxGrade q.1) = (D4.rows F.recd).map (fun q => D4.auxGrade q.1) :=
    forall₂_map_eq (fun a b hab => hab.row D4.auxGrade (fun _ => rfl)) hsame
  have hf := rows_fst hgen.len
  have hs := rows_snd hgen.len
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · change ((qs.map Prod.fst).map D4.auxGrade).sum = F.recd.base.aux
    rw [hgen.aux, List.map_map, ← hf, List.map_map]
    exact congrArg List.sum ha
  · change (qs.map Prod.fst).map coreRow = F.recd.base.rows.map coreRow
    rw [List.map_map, ← hf, List.map_map]
    exact hr
  · change (qs.map Prod.snd).map coreX = F.recd.rx.map coreX
    rw [List.map_map, ← hs, List.map_map]
    exact hx

theorem landInc_out {q : D4.Inc d} {a : Key x.V} {D : D4.Declaration x.V} {f : D4.Face x.V} {n : ℕ} :
    (landInc x w q a D f n).2.out =
      if D.wall then OutK.wall else if D.str then OutK.dstr D.owner else OutK.dset D.owner := rfl

theorem demand_iff {r : RowD} : D4.demand r = true ↔ (r.ch = .phys ∨ r.ch = .aux) := by
  simp [D4.demand]

/-- **`WF4` of a wired part** (SCPhi4Valid.lean:71). -/
theorem wf4_part (hCaux : 1 ≤ L.block.Caux) (hg1 : 1 ≤ L.block.g) {ds : List (D4.Declaration x.V)} {rs : List (D4.Inc d)}
    {F G : D4.Frame d x.t} (hgen : FrameGen x F) (hpos : FramePos L x F)
    (hG : G ∈ D4.wire x w ds rs F)
    (hds : ∀ D ∈ ds, D.wall = false → ∀ f ∈ D.faces, f.carrier.isSome)
    (htg : ∀ q ∈ D4.rows G.recd, ∀ a, q.1.tgt = some a → a ≤ x.t) (ms : List (D4.Inc d)) :
    WF4 L.block x.t (D4.signed ms G.recd) := by
  obtain ⟨qs, hqs, rfl⟩ := wire_rows hG
  change WF4 L.block x.t (D4.signed ms (D4.project F.recd.base qs))
  have hsame : List.Forall₂ Same (D4.rows F.recd) qs :=
    forall₂_imp hqs fun q0 _ q _ hq => arrows_same hq
  have hR : RecSame (D4.signed ms (D4.project F.recd.base qs)) F.recd :=
    (recSame_signed _ _).trans (recSame_wired hgen hsame)
  have hrowsB : (D4.signed ms (D4.project F.recd.base qs)).base.rows = qs.map Prod.fst := rfl
  have hrx : (D4.signed ms (D4.project F.recd.base qs)).rx = qs.map Prod.snd := rfl
  -- every wired row comes from a frame row
  have horig : ∀ q ∈ qs, ∃ q0 ∈ D4.rows F.recd, q ∈ D4.arrows x w ds rs q0 :=
    fun q hq => forall₂_mem hqs hq
  have hrow0 : ∀ q ∈ qs, ∃ q0 ∈ D4.rows F.recd, Same q0 q ∧ FrameRow x q0 := by
    intro q hq
    obtain ⟨q0, hq0, h⟩ := horig q hq
    exact ⟨q0, hq0, arrows_same h, hgen.row q0 hq0⟩
  have htg' : ∀ q ∈ qs, ∀ a, q.1.tgt = some a → a ≤ x.t := by
    intro q hq a ha
    exact htg q (by change q ∈ D4.rows (D4.project F.recd.base qs); rw [rows_project]; exact hq) a ha
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hrx, hrowsB, List.length_map, List.length_map]
  · by_cases hw : F.recd.base.tkind = .wall
    · right
      rw [hR.tkind]
      exact hw
    · left
      rw [hR.first]
      exact hpos.first hw
  · rw [hR.first, hR.last]
    exact hpos.firstLast
  · intro r hr
    rw [hrowsB] at hr
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
    obtain ⟨q0, _, hs, h0⟩ := hrow0 q hq
    rw [hs.traj, h0.traj]
    exact (hs.row legsEdgeCount (fun _ => rfl)).symm
  · rw [hR.aux, hR.cost]
    have h1 := aux_le_cost L.block.toV1 hgen.aux
    have h2 : F.recd.base.cost L.block.toV1 ≤ L.block.Caux * F.recd.base.cost L.block.toV1 :=
      Nat.le_mul_of_pos_left _ hCaux
    exact h1.trans h2
  · intro pq hpq hrd
    change pq ∈ D4.rows (D4.project F.recd.base qs) at hpq
    rw [rows_project] at hpq
    obtain ⟨q0, _, hs, h0⟩ := hrow0 pq hpq
    rw [hs.term]
    exact h0.rd (by rw [← hs.rd]; exact hrd)
  · intro _
    have he : (D4.signed ms (D4.project F.recd.base qs)).emits = F.recd.emits := by
      unfold IRec2.emits
      have h1 : (D4.signed ms (D4.project F.recd.base qs)).rx.flatMap (·.em) =
          F.recd.rx.flatMap (·.em) := by
        rw [List.flatMap_def, List.flatMap_def]
        congr 1
        exact map_coreX_eq hR.rx (·.em) (fun _ => rfl)
      rw [h1]
    rw [he, hR.tkind]
    exact hgen.emits
  · unfold SuppOK4
    rw [hR.tkind]
    split
    · rename_i hw
      refine ⟨?_, ?_⟩
      · rw [hR.pad]
        intro i hi
        have hl : F.recd.base.term.e ≤ x.t := hpos.lastT
        have hg : L.block.toV1.g = L.block.g := rfl
        simp only [IRec.pad, padIv, ell0, IRec.last, Finset.mem_Icc, hg] at hi
        exact Finset.mem_range.mpr (by omega)
      · have hall : ∀ q ∈ qs, q.1.ch = .stop ∧ q.1.alt = none ∧ q.1.tgt = none := by
          intro q hq
          obtain ⟨q0, hq0, h⟩ := horig q hq
          have hst := hgen.wallStop hw q0 hq0
          have hs := arrows_same h
          rcases arrows_cases h with ⟨hc, _⟩ | ⟨hd, _⟩ | ⟨_, _, he⟩
          · rw [hst] at hc
            cases hc
          · rw [demand_iff, hst] at hd
            rcases hd with hd | hd <;> cases hd
          · rw [he]
            exact ⟨hst, (hgen.stop q0 hq0 hst).1, (hgen.row q0 hq0).tgt⟩
        refine Finset.union_subset ?_ ?_
        · apply wins_sub
          intro r hr
          rw [hrowsB] at hr
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
          unfold RowD.suppWin
          rw [(hall q hq).2.1]
          exact Finset.empty_subset _
        · apply tgts_sub
          intro r hr a ha
          rw [hrowsB] at hr
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
          rw [(hall q hq).2.2] at ha
          cases ha
    · rename_i hw
      unfold IRec.supp
      refine Finset.union_subset (Finset.union_subset ?_ ?_) ?_
      · rw [hR.pad]
        intro i hi
        have hl : F.recd.base.term.e + L.block.g ≤ x.t + 1 := hpos.lastG hw
        have hg : L.block.toV1.g = L.block.g := rfl
        simp only [IRec.pad, padIv, ell0, IRec.last, Finset.mem_Icc, hg] at hi
        exact Finset.mem_range.mpr (by omega)
      · apply wins_sub
        intro r hr
        rw [hrowsB] at hr
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
        obtain ⟨q0, _, hs, h0⟩ := hrow0 q hq
        unfold RowD.suppWin
        split
        · rename_i k b hk
          have hk0 := h0.win k b (by rw [← hs.alt]; exact hk)
          rw [hs.pos] at *
          intro i hi
          simp only [Finset.mem_Icc] at hi
          exact Finset.mem_range.mpr (by omega)
        · exact Finset.empty_subset _
      · apply tgts_sub
        intro r hr a ha
        rw [hrowsB] at hr
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (htg' q hq a ha))
  · intro pq hpq
    change pq ∈ D4.rows (D4.project F.recd.base qs) at hpq
    rw [rows_project] at hpq
    obtain ⟨q0, hq0, h⟩ := horig pq hpq
    have hs := arrows_same h
    have h0 := hgen.row q0 hq0
    have hwd : pq.2.wd = (D4.signed ms (D4.project F.recd.base qs)).base.rowWord pq.1 := by
      rw [hs.wd, hpos.rowWord q0 hq0]
      exact rowWord_congr hR.str.symm hR.strPiv.symm hR.tmark.symm hs.pos.symm
    rcases arrows_cases h with ⟨hc, y, _, o, e, o', _, _, _, rfl⟩ |
        ⟨hd, a, D, f, n, _, hD, _, hf, rfl⟩ | ⟨hc, hd, he⟩
    · refine ⟨⟨fun h => (by cases h), fun h => (by cases h)⟩, ⟨fun _ => hc, fun _ => rfl⟩,
        ⟨fun h => ?_, fun h => ?_⟩, fun s h => (by cases h), fun w h => (by cases h),
        fun _ _ => rfl, hwd⟩
      · rcases h with ⟨s, h⟩ | ⟨s, h⟩ | h <;> cases h
      · change q0.1.ch = .phys ∨ q0.1.ch = .aux at h
        rw [hc] at h
        rcases h with h | h <;> cases h
    · have hph := demand_iff.mp hd
      refine ⟨⟨fun h => ?_, fun h => (by cases h)⟩, ⟨fun h => ?_, fun h => ?_⟩, ⟨fun _ => hph,
        fun _ => ?_⟩, fun s _ => rfl, fun w' h => ?_, fun _ h => ?_, hwd⟩
      · rw [landInc_out] at h
        split at h <;> (try split at h) <;> cases h
      · rw [landInc_out] at h
        split at h <;> (try split at h) <;> cases h
      · change q0.1.ch = .mat at h
        rcases hph with h' | h' <;> rw [h'] at h <;> cases h
      · rw [landInc_out]
        by_cases hw : D.wall = true
        · simp [hw]
        · by_cases hs' : D.str = true
          · simp [hw, hs']
          · simp [hw, hs']
      · rw [landInc_out] at h
        change some D.owner = some w'
        by_cases hw : D.wall = true
        · simp [hw] at h
        · by_cases hs' : D.str = true
          · simp [hw, hs'] at h
            rw [h]
          · simp [hw, hs'] at h
      · change f.carrier.isSome
        rw [landInc_out] at h
        have hw : D.wall = false := by
          by_contra hw
          simp at hw
          simp [hw] at h
        exact hds D hD hw f (face_of_find hf)
    · rw [he] at hwd ⊢
      have hno : ¬ (q0.1.ch = .phys ∨ q0.1.ch = .aux) := fun h => by
        rw [← demand_iff] at h
        rw [h] at hd
        cases hd
      refine ⟨⟨fun _ => h0.tgt, fun _ => h0.out⟩, ⟨fun h => ?_, fun h => absurd h hc⟩,
        ⟨fun h => ?_, fun h => absurd h hno⟩, fun s h => ?_, fun w h => ?_, fun h => absurd h0.out h,
        hwd⟩
      · rw [h0.out] at h
        cases h
      · rw [h0.out] at h
        rcases h with ⟨s, h⟩ | ⟨s, h⟩ | h <;> cases h
      · rw [h0.out] at h
        cases h
      · rw [h0.out] at h
        cases h
  · intro u hu v hv
    have hc : ∀ z ∈ (D4.signed ms (D4.project F.recd.base qs)).rx, z.cp = false := by
      intro z hz
      rw [hrx] at hz
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hz
      obtain ⟨q0, _, hs, h0⟩ := hrow0 q hq
      rw [hs.cp]
      exact h0.cp
    rw [hc u hu, hc v hv]

end CritFPTAS.CA1V2J.P7K.S3w
