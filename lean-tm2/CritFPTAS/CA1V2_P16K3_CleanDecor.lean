import CritFPTAS.CA1V2_P16_alt_agy_OptPred
import CritFPTAS.CA1V2_P7K_S1_Frames
import CritFPTAS.CA1V2_P7K_S4_c_StopRow
import CritFPTAS.CA1V2_P7K_S4_c_Rows
import CritFPTAS.CA1V2_P7_Address

/-!
# Prefix invariance of D4 decoration for optional parts

For a directional terminal the slot belongs to the frame. Only the strict
predecessor pivots read a letter. Restricting to rows other than z4 removes
the dependence on future vertices in the change cap. A class-D declaration
has no star faces, so first contact uses no additional vertex.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Inward

open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words D4 P7K P16 altAgy altAgy.W2
open AH.N.RD8S (slotL)
open private P7.outputs_pos P7.alternatives_pos P7.slot_pos from CritFPTAS.CA1V2_P7_Address

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

variable {d : ℕ} (L : Plan d) (p : Par) (x : Instc d)
  {w w' : Word d x.t} {j : ℕ}

private lemma terms_prefix
    (hv : ∀ k ≤ j, bareVtx x.P w k = bareVtx x.P w' k)
    {s : Fin d} {gap : ℕ} {u r : RowD}
    (hu : u.pos ≤ j) (hr : r ∈ terms L x w s true gap u) (hz : r.term ≠ .z4) :
    r ∈ terms L x w' s true gap u := by
  have he : D4.depth x w u.pos s = D4.depth x w' u.pos s := by
    simp only [D4.depth, D4.slotRoot, hv u.pos hu, hv (u.pos - 1) (by omega)]
  unfold terms at hr ⊢
  dsimp only at hr ⊢
  rcases List.mem_cons.mp hr with h | h
  · exact List.mem_cons.mpr (.inl h)
  rcases List.mem_append.mp h with h | h
  · refine List.mem_cons_of_mem _ (List.mem_append_left _ ?_)
    rwa [← he]
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
  exact (hz rfl).elim

private lemma atSlot_prefix
    (hv : ∀ k ≤ j, bareVtx x.P w k = bareVtx x.P w' k)
    {s : Fin d} {i : ℕ} {q : Inc d} (hi : i ≤ j)
    (hq : q ∈ atSlot L x w i i none s) (hz : q.1.term ≠ .z4) :
    q ∈ atSlot L x w' i i none s := by
  have he : outputs x w i s = outputs x w' i s := by
    simp only [outputs, inputs, arms, slotRoot, hv i hi, hv (i - 1) (by omega)]
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
  obtain ⟨u, hu, hu'⟩ := List.mem_flatMap.mp hr
  have hp : u.pos ≤ j := by
    obtain ⟨v, hv, hv'⟩ := List.mem_flatMap.mp hu
    rw [P7.alternatives_pos _ _ _ _ hv']
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hi
    rw [P7.outputs_pos x w i s v hv]
    exact hi
  unfold atSlot
  dsimp only
  rw [← he]
  exact List.mem_map.mpr ⟨r, List.mem_flatMap.mpr
    ⟨u, hu, terms_prefix L x hv hp hu' hz⟩, rfl⟩

private lemma stops_prefix
    (hv : ∀ k ≤ j, bareVtx x.P w k = bareVtx x.P w' k)
    (hsl : ∀ k : Fin x.t, k.val < j → slotL (letterAt w k) = slotL (letterAt w' k))
    {I : IRec d} (hi : ∀ i ∈ I.strPiv, i < j)
    {front : List (Inc d)} (ht : front ∈ D4.product (stopMenus L x w I))
    (hz : ∀ q ∈ front, q.1.term ≠ .z4) :
    front ∈ D4.product (stopMenus L x w' I) := by
  unfold stopMenus at ht ⊢
  refine S3w.product_map_iff.mpr (S3w.forall₂_imp (S3w.product_map_iff.mp ht) ?_)
  intro ij hij q hq hs
  have hlt := hi ij.1 (List.of_mem_zip hij).1
  obtain ⟨hb, -⟩ := S4c.stopped_data L x w hs
  unfold stopped at hs ⊢
  dsimp only at hs ⊢
  rw [dif_pos hb] at hs ⊢
  rw [← hsl ⟨ij.1, hb⟩ hlt]
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
  exact List.mem_map.mpr ⟨r, terms_prefix L x hv hlt.le hr (hz _ hq), rfl⟩

private lemma declarations_prefix
    (hv : ∀ k ≤ j, bareVtx x.P w k = bareVtx x.P w' k)
    {H : Replay d x.t} {I : IRec2 d}
    (hterm : ∃ v, D4.terminal H = .wd v)
    (htk : I.base.tkind = .D) (htm : I.base.tmark ≤ j)
    (hpos : ∀ q ∈ D4.rows I, q.1.pos ≤ j) :
    declarations L x w H I = declarations L x w' H I ∧
    ∀ D ∈ declarations L x w H I, ∀ f ∈ D.faces, f.star = false := by
  obtain ⟨v, htv⟩ := hterm
  have hstr : ∀ rcv i, stretchFaces L x w rcv i I.base.tmark =
      stretchFaces L x w' rcv i I.base.tmark := by
    intro rcv i
    unfold stretchFaces
    dsimp only
    congr 1
    · refine List.map_congr_left fun k hk => ?_
      have hk' := List.mem_range'.mp hk
      simp only [hv k (by omega)]
    · refine List.map_congr_left fun k hk => ?_
      have hk' := List.mem_range'.mp hk
      have hss : SC.Cover.strSet x.P.GS (L.block.Dc - 1) (bareVtx x.P w) k (k + 1) =
          SC.Cover.strSet x.P.GS (L.block.Dc - 1) (bareVtx x.P w') k (k + 1) := by
        unfold SC.Cover.strSet
        congr 1
        · congr 1
          refine List.map_congr_left fun m hm => ?_
          have hm' := List.mem_range'.mp hm
          exact hv m (by omega)
        · refine Finset.biUnion_congr rfl fun m hm => ?_
          have hm' := Finset.mem_Ico.mp hm
          rw [hv m (by omega), hv (m + 1) (by omega), hv (m - 1) (by omega)]
      rw [hss]
  have hstr_star : ∀ rcv i, ∀ f ∈ stretchFaces L x w rcv i I.base.tmark, f.star = false := by
    intro rcv i f hf
    unfold stretchFaces at hf
    rcases List.mem_append.mp hf with h | h <;> obtain ⟨_, _, rfl⟩ := List.mem_map.mp h <;> rfl
  have htf : terminalFaces L x w I = terminalFaces L x w' I := by
    unfold terminalFaces
    dsimp only
    rw [htk]
    congr 1
    refine List.flatMap_congr fun q hq => ?_
    simp only [rowFaces, hv q.1.pos (hpos q hq)]
  have htf_star : ∀ f ∈ terminalFaces L x w I, f.star = false := by
    intro f hf
    unfold terminalFaces at hf
    dsimp only at hf
    rw [htk] at hf
    dsimp only at hf
    rw [List.append_nil] at hf
    obtain ⟨q, _, hf⟩ := List.mem_flatMap.mp hf
    unfold rowFaces at hf
    dsimp only at hf
    split at hf
    · cases List.mem_singleton.mp hf
      rfl
    · simp at hf
    rcases List.mem_append.mp hf with hf | hf
    · obtain ⟨_, _, hf⟩ := List.mem_flatMap.mp hf
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf
      rfl
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp hf)
    rfl
  constructor
  · unfold declarations
    dsimp only
    rw [htv, htf]
    cases I.base.strPiv with
    | nil => rfl
    | cons i rest => dsimp only; rw [hstr]
  · intro D hD f hf
    unfold declarations at hD
    dsimp only at hD
    rw [htv] at hD
    rcases List.mem_append.mp hD with hd | hd
    · split at hd
      · simp at hd
      cases List.mem_singleton.mp hd
      exact hstr_star _ _ f hf
    cases List.mem_singleton.mp hd
    exact htf_star f hf

private lemma emit_word_irrel (L : Plan d) (x : Instc d) (w₁ w₂ : Word d x.t)
    (rs : List (D4.Inc d)) (F : D4.Frame d x.t) :
    D4.emit L x w₁ rs F = D4.emit L x w₂ rs F := by
  unfold D4.emit
  dsimp only
  congr 1
  unfold D4.declarations
  cases (D4.signed rs F.recd).base.strPiv <;> cases D4.terminal F.hist <;>
    simp [List.map_map, Function.comp_def]

private lemma wire_prefix
    {ds : List (Declaration x.V)} {rs : List (Inc d)} {F G : Frame d x.t}
    (hs : ∀ D ∈ ds, ∀ f ∈ D.faces, f.star = false)
    (hw : G ∈ wire x w ds rs F) : G ∈ wire x w' ds rs F := by
  obtain ⟨qs, hqs, rfl⟩ := S1.mem_wire.mp hw
  refine S1.mem_wire.mpr ⟨qs, S3w.product_map_iff.mpr
    (S3w.forall₂_imp (S3w.product_map_iff.mp hqs) ?_), rfl⟩
  intro q _ r _ hr
  unfold arrows at hr ⊢
  split at hr
  · rename_i hm
    rwa [if_pos hm]
  rename_i hm
  rw [if_neg hm]
  split at hr
  · rename_i hd
    rw [if_pos hd]
    split at hr
    · rename_i a ha
      obtain ⟨D, hD, h⟩ := List.mem_filterMap.mp hr
      refine List.mem_filterMap.mpr ⟨D, hD, ?_⟩
      simp only [land, bind, Option.bind_eq_some_iff] at h ⊢
      obtain ⟨u, hg, ⟨f,n⟩, hf, he⟩ := h
      refine ⟨u, hg, (f,n), hf, ?_⟩
      have hmem : f ∈ D.faces :=
        List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp (List.mem_of_find?_eq_some hf))
      simpa [baseAt, hs D hD f hmem] using he
    contradiction
  rename_i hd
  rwa [if_neg hd]

private lemma frame_prefix
    (hv : ∀ k ≤ j, bareVtx x.P w k = bareVtx x.P w' k)
    (hsl : ∀ k : Fin x.t, k.val < j → slotL (letterAt w k) = slotL (letterAt w' k))
    {H : Replay d x.t} {F : Frame d x.t} (hF : F ∈ frames L p x w H)
    (hk : F.recd.base.tkind = .D) (ht : F.recd.base.tmark ≤ j)
    (hs : ∀ i ∈ F.recd.base.strPiv, i < F.recd.base.tmark)
    (hz : ∀ q ∈ D4.rows F.recd, q.1.term ≠ .z4) :
    F ∈ frames L p x w' H ∧
      declarations L x w F.hist F.recd = declarations L x w' F.hist F.recd ∧
      (∀ D ∈ declarations L x w F.hist F.recd, ∀ f ∈ D.faces, f.star = false) ∧
      (∃ v, D4.terminal F.hist = .wd v) ∧
      ∀ q ∈ D4.rows F.recd, q.1.pos ≤ j := by
  obtain ⟨s, hslot, front, hf, back, hb, rfl⟩ := S1.mem_frames.mp hF
  let A := skeleton p.R H s
  have hkind : D4.kind (terminal H) = .D := hk
  obtain ⟨v, htv⟩ : ∃ v, terminal H = .wd v := by
    cases ht' : terminal H with
    | wd v => exact ⟨_, rfl⟩
    | ob => simp [ht', D4.kind] at hkind
  rw [htv] at hkind
  obtain ⟨i, hi⟩ : ∃ i, v.st = .CD i := by
    cases he : v.st <;> simp [D4.kind, kindOf, he] at hkind ⊢
  have hpos : i ≤ j := by
    change D4.mark (terminal H) ≤ j at ht
    simpa [htv, D4.mark, hi, WSt.cdPiv] using ht
  have hpiv : ∀ k ∈ A.strPiv, k < j := fun k h => (hs k h).trans_le ht
  simp only [terminalRows, htv, hi] at hb
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
  change ∀ r ∈ D4.rows (D4.project A (front ++ [q])), r.1.term ≠ .z4 at hz
  rw [S1.rows_project] at hz
  constructor
  · refine S1.mem_frames.mpr ⟨s, hslot, front, stops_prefix L x hv hsl hpiv hf
      (fun r hr => hz r (List.mem_append_left _ hr)), [q], ?_, rfl⟩
    simp only [terminalRows, htv, hi]
    exact List.mem_map.mpr ⟨q, atSlot_prefix L x hv hpos hq
      (hz q (List.mem_append_right _ List.mem_cons_self)), rfl⟩
  suffices hp : ∀ r ∈ D4.rows (D4.project A (front ++ [q])), r.1.pos ≤ j by
    obtain ⟨he, hs'⟩ := declarations_prefix L x hv (H := H)
      (I := D4.project A (front ++ [q])) ⟨v, htv⟩ hk ht hp
    exact ⟨he, hs', ⟨v, htv⟩, hp⟩
  rw [S1.rows_project]
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · unfold stopMenus at hf
    obtain ⟨ij, hij, hstop⟩ := S3w.forall₂_mem (S3w.product_map_iff.mp hf) hr
    obtain ⟨_, he, -⟩ := S4c.stopped_data L x w hstop
    rw [he]
    exact (hpiv _ (List.of_mem_zip hij).1).le
  rw [List.mem_singleton.mp hr, P7.slot_pos L x w _ _ _ _ _ hq]
  exact hpos

/-- Optional decorations with strict stretch pivots are determined by the
slots before the last terminal mark. This works with multiple intervals
and arbitrary choices of the scalar and matrix destinations. -/
private lemma decorated_data (w w' : Word d x.t) (c : List (Part d x.t))
    (ho : isOpt L p x c)
    (hdc : c ∈ D4.decorate L p x w (c.map Part.hist)) (j : ℕ)
    (hj : ∀ I ∈ c, I.recd.base.tmark ≤ j)
    (hst : ∀ I ∈ c, ∀ k ∈ I.recd.base.strPiv, k < I.recd.base.tmark)
    (hsl : ∀ k : Fin x.t, k.val < j → slotL (letterAt w k) = slotL (letterAt w' k)) :
    c ∈ D4.decorate L p x w' (c.map Part.hist) ∧
    ∀ I ∈ c, declarations L x w I.hist I.recd = declarations L x w' I.hist I.recd := by
  have hv : ∀ k ≤ j, bareVtx x.P w k = bareVtx x.P w' k := by
    intro k hk
    by_cases ht : k ≤ x.t
    · exact bareVtx_congr_of_slots x.P ht (fun i hi => hsl i (hi.trans_le hk)) _ le_rfl
    simp [bareVtx, ht]
  obtain ⟨fs, wired, hfs, hw, hcy, he⟩ := S1.mem_decorate.mp hdc
  have hmove : ∀ F ∈ fs, ∀ H, F ∈ frames L p x w H →
      F ∈ frames L p x w' H ∧
      declarations L x w F.hist F.recd = declarations L x w' F.hist F.recd ∧
      (∀ D ∈ declarations L x w F.hist F.recd, ∀ f ∈ D.faces, f.star = false) ∧
      (∃ v, D4.terminal F.hist = .wd v) ∧
      ∀ q ∈ D4.rows F.recd, q.1.pos ≤ j := by
    intro F hF H hf
    obtain ⟨G, hG, hwire⟩ := S3w.forall₂_mem_left hw hF
    obtain ⟨qs, hqs, rfl⟩ := S1.mem_wire.mp hwire
    have hI : emit L x w (matrix wired) {F with recd := D4.project F.recd.base qs} ∈ c := by
      rw [he]
      exact List.mem_map_of_mem hG
    refine frame_prefix L p x hv hsl hf (ho _ hI).1 (hj _ hI) (hst _ hI) ?_
    intro q hq
    obtain ⟨r, hr, hqr⟩ := S3w.forall₂_mem_left (S3w.product_map_iff.mp hqs) hq
    rw [← (S3w.arrows_same hqr).term]
    exact (ho _ hI).2.2.2 r (by rw [S4c.rows_emit_project]; exact hr)
  constructor
  · refine S1.mem_decorate.mpr ⟨fs, wired,
      S3w.forall₂_imp hfs (fun H _ F hF hf => (hmove F hF H hf).1), ?_, hcy, ?_⟩
    · have hdecl : (fs.flatMap fun F => declarations L x w F.hist F.recd) =
          fs.flatMap fun F => declarations L x w' F.hist F.recd := by
        refine List.flatMap_congr fun F hF => ?_
        obtain ⟨H, _, hf⟩ := S3w.forall₂_mem hfs hF
        exact (hmove F hF H hf).2.1
      rw [← hdecl]
      refine S3w.forall₂_imp hw fun F _ G _ hwire => wire_prefix x ?_ hwire
      intro D hD
      obtain ⟨A, hA, ha⟩ := List.mem_flatMap.mp hD
      obtain ⟨H, _, hf⟩ := S3w.forall₂_mem hfs hA
      exact (hmove A hA H hf).2.2.1 D ha
    exact he.trans (List.map_congr_left (fun _ _ => emit_word_irrel L x w w' _ _))
  intro I hI
  rw [he] at hI
  obtain ⟨G, hG, rfl⟩ := List.mem_map.mp hI
  obtain ⟨F, hF, hwire⟩ := S3w.forall₂_mem hw hG
  obtain ⟨H, _, hf⟩ := S3w.forall₂_mem hfs hF
  obtain ⟨qs, hqs, rfl⟩ := S1.mem_wire.mp hwire
  have hmem := List.mem_map_of_mem (f := emit L x w (matrix wired)) hG
  rw [← he] at hmem
  obtain ⟨ht, hp⟩ := (hmove F hF H hf).2.2.2
  refine (declarations_prefix L x hv (H := F.hist)
    (I := (emit L x w (matrix wired) {F with recd := D4.project F.recd.base qs}).recd)
    ht (ho _ hmem).1 (hj _ hmem) ?_).1
  intro q hq
  rw [S4c.rows_emit_project] at hq
  obtain ⟨r, hr, hqr⟩ := S3w.forall₂_mem (S3w.product_map_iff.mp hqs) hq
  rw [(S3w.arrows_same hqr).pos]
  exact hp r hr

/-- Transport optional decorations to another continuation. -/
theorem decorate_prefix (w w' : Word d x.t) (c : List (Part d x.t))
    (ho : isOpt L p x c)
    (hdc : c ∈ D4.decorate L p x w (c.map Part.hist)) (j : ℕ)
    (hj : ∀ I ∈ c, I.recd.base.tmark ≤ j)
    (hst : ∀ I ∈ c, ∀ k ∈ I.recd.base.strPiv, k < I.recd.base.tmark)
    (hsl : ∀ k : Fin x.t, k.val < j → slotL (letterAt w k) = slotL (letterAt w' k)) :
    c ∈ D4.decorate L p x w' (c.map Part.hist) :=
  (decorated_data L p x w w' c ho hdc j hj hst hsl).1

/-- The cover factor at a fixed sample is also determined by the prefix. -/
theorem cover_prefix (w w' : Word d x.t) (c : List (Part d x.t))
    (ho : isOpt L p x c)
    (hdc : c ∈ D4.decorate L p x w (c.map Part.hist)) (j : ℕ)
    (hj : ∀ I ∈ c, I.recd.base.tmark ≤ j)
    (hst : ∀ I ∈ c, ∀ k ∈ I.recd.base.strPiv, k < I.recd.base.tmark)
    (hsl : ∀ k : Fin x.t, k.val < j → slotL (letterAt w k) = slotL (letterAt w' k))
    (η : Ω L p x) (I : Part d x.t) (hI : I ∈ c) :
    D8.coverFactor L p x w η I = D8.coverFactor L p x w' η I := by
  unfold D8.coverFactor tags D4.tagSets
  rw [(decorated_data L p x w w' c ho hdc j hj hst hsl).2 I hI]

end CritFPTAS.CA1V2J.P16.P16K3.Inward
end
