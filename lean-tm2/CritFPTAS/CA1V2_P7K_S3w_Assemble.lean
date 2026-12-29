import CritFPTAS.CA1V2_P7K_S3w_Global

/-!
# CA-1 v2, P7K, Step 3 (validity of a wiring, assembly)

`valid_wired`: on frames with the positional facts and disjoint pads, every wiring of
`D4.decorate` satisfies `validNF` as soon as its obstacle tests and its two (B22) window
clauses hold (those are invariant under the choice of scalar destinations).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S3w
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d m : ℕ}
variable {L : Plan d} {x : Instc d} {w : Word d x.t}

/-- A part of a wiring and its frame. -/
structure PartInfo (L : Plan d) (x : Instc d) (fs : List (D4.Frame d x.t)) (I : IRec2 d)
    (F : D4.Frame d x.t) : Prop where
  mem : F ∈ fs
  same : RecSame I F.recd
  rows : ∀ q ∈ D4.rows I, WRow L x fs F q
  len : I.rx.length = I.base.rows.length
  rx : ∀ u ∈ I.rx, ∃ q ∈ D4.rows I, q.2 = u
  base : ∀ r ∈ I.base.rows, ∃ q ∈ D4.rows I, q.1 = r

theorem part_info {fs wired : List (D4.Frame d x.t)} (hc : Ctx L x fs)
    (hW : List.Forall₂ (fun F G => G ∈ D4.wire x w (dsOf L x w fs) (rsOf fs) F) fs wired)
    (ms : List (D4.Inc d)) (i : Fin (wired.map (D4.emit L x w ms)).length) :
    PartInfo L x fs (D4.placed (wired.map (D4.emit L x w ms)) i)
      (fs.get ⟨i.val, by have := hW.length_eq; have := i.isLt; simp at this; omega⟩) := by
  have hi : i.val < wired.length := by have := i.isLt; simpa using this
  have hk : i.val < fs.length := by have := hW.length_eq; omega
  have hG := hW.get hk hi
  obtain ⟨qs, hqs, he⟩ := wire_rows hG
  have hF : fs.get ⟨i.val, hk⟩ ∈ fs := List.get_mem _ _
  have hP : D4.placed (wired.map (D4.emit L x w ms)) i =
      D4.signed ms (D4.project (fs.get ⟨i.val, hk⟩).recd.base qs) := by
    change ((wired.map (D4.emit L x w ms)).get i).recd = _
    rw [List.get_eq_getElem, List.getElem_map]
    have he' : wired[i.val]'hi = {fs.get ⟨i.val, hk⟩ with
        recd := D4.project (fs.get ⟨i.val, hk⟩).recd.base qs} := he
    rw [he']
    rfl
  rw [hP]
  have hsame : List.Forall₂ Same (D4.rows (fs.get ⟨i.val, hk⟩).recd) qs :=
    forall₂_imp hqs fun q0 _ q _ hq => arrows_same hq
  have hrows : D4.rows (D4.signed ms (D4.project (fs.get ⟨i.val, hk⟩).recd.base qs)) = qs :=
    rows_project (fs.get ⟨i.val, hk⟩).recd.base qs
  refine ⟨hF, (recSame_signed _ _).trans (recSame_wired (hc.gen _ hF) hsame), ?_, ?_, ?_, ?_⟩
  · intro q hq
    rw [hrows] at hq
    obtain ⟨q0, hq0, h⟩ := forall₂_mem hqs hq
    exact wrow hc hF hq0 h
  · change (qs.map Prod.snd).length = (qs.map Prod.fst).length
    simp
  · intro u hu
    change u ∈ qs.map Prod.snd at hu
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hu
    exact ⟨q, by rw [hrows]; exact hq, rfl⟩
  · intro r hr
    change r ∈ qs.map Prod.fst at hr
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
    exact ⟨q, by rw [hrows]; exact hq, rfl⟩

theorem find?_flatMap_unique {ι β : Type} [DecidableEq ι] {l : List ι} {f : ι → List β}
    {p : β → Bool} {k : ι} (hnd : l.Nodup) (hk : k ∈ l)
    (hother : ∀ i ∈ l, i ≠ k → ∀ b ∈ f i, p b = false) :
    (l.flatMap f).find? p = (f k).find? p := by
  induction l with
  | nil => simp at hk
  | cons i l ih =>
    rw [List.flatMap_cons, List.find?_append]
    obtain ⟨hil, hnd'⟩ := List.nodup_cons.mp hnd
    by_cases hik : i = k
    · subst hik
      have hnone : (l.flatMap f).find? p = none := by
        rw [List.find?_eq_none]
        intro b hb
        obtain ⟨j, hj, hbj⟩ := List.mem_flatMap.mp hb
        have hjk : j ≠ i := fun h => hil (h ▸ hj)
        simp [hother j (List.mem_cons_of_mem _ hj) hjk b hbj]
      rw [hnone]
      cases (f i).find? p <;> rfl
    · have hk' : k ∈ l := by
        rcases List.mem_cons.mp hk with h | h
        · exact absurd h.symm hik
        · exact h
      have hnone : (f i).find? p = none := by
        rw [List.find?_eq_none]
        intro b hb
        simp [hother i (List.mem_cons_self ..) hik b hb]
      rw [hnone, ih hnd' hk' (fun j hj hjk b hb => hother j (List.mem_cons_of_mem _ hj) hjk b hb)]
      rfl

theorem outOf_cases {X : RowX d} {o : Probe2A2.Out (ℕ ⊕ ℕ) ℕ ℕ} (h : outOf X = o) :
    (∃ s m, X.out = OutK.dset s ∧ X.rcv = some m ∧ o = .demand (.set s) (.inl m)) ∨
    (∃ s m, X.out = OutK.dstr s ∧ X.rcv = some m ∧ o = .demand (.stretch s) (.inl m)) ∨
    (X.out = OutK.wall ∧ o = .wall) ∨
    (∃ m, X.out = OutK.mat ∧ X.rcv = some m ∧ o = .matrix (.inl m)) ∨ o = .none := by
  unfold outOf at h
  split at h
  · rename_i s r' h1 h2
    exact .inl ⟨s, r', h1, h2, h.symm⟩
  · rename_i s r' h1 h2
    exact .inr (.inl ⟨s, r', h1, h2, h.symm⟩)
  · rename_i h1
    exact .inr (.inr (.inl ⟨h1, h.symm⟩))
  · rename_i r' h1 h2
    exact .inr (.inr (.inr (.inl ⟨r', h1, h2, h.symm⟩)))
  · exact .inr (.inr (.inr (.inr h.symm)))

theorem outOf_set {X : RowX d} {s : ℕ} {r' : ℕ ⊕ ℕ} (h : outOf X = .demand (.set s) r') :
    X.out = OutK.dset s ∧ ∃ m, X.rcv = some m ∧ r' = .inl m := by
  rcases outOf_cases h with ⟨s', m, h1, h2, h3⟩ | ⟨s', m, _, _, h3⟩ | ⟨_, h3⟩ | ⟨m, _, _, h3⟩ | h3
  · injection h3 with e1 e2
    injection e1 with e3
    subst e3 e2
    exact ⟨h1, m, h2, rfl⟩
  all_goals cases h3

theorem outOf_stretch {X : RowX d} {s : ℕ} {r' : ℕ ⊕ ℕ}
    (h : outOf X = .demand (.stretch s) r') :
    X.out = OutK.dstr s ∧ ∃ m, X.rcv = some m ∧ r' = .inl m := by
  rcases outOf_cases h with ⟨s', m, _, _, h3⟩ | ⟨s', m, h1, h2, h3⟩ | ⟨_, h3⟩ | ⟨m, _, _, h3⟩ | h3
  · cases h3
  · injection h3 with e1 e2
    injection e1 with e3
    subst e3 e2
    exact ⟨h1, m, h2, rfl⟩
  all_goals cases h3

theorem outOf_matrix {X : RowX d} {r' : ℕ ⊕ ℕ} (h : outOf X = .matrix r') :
    X.out = OutK.mat ∧ ∃ m, X.rcv = some m ∧ r' = .inl m := by
  rcases outOf_cases h with ⟨s', m, _, _, h3⟩ | ⟨s', m, _, _, h3⟩ | ⟨_, h3⟩ | ⟨m, h1, h2, h3⟩ | h3
  · cases h3
  · cases h3
  · cases h3
  · injection h3 with e2
    subst e2
    exact ⟨h1, m, h2, rfl⟩
  · cases h3

theorem rid_div {x : Instc d} {q : D4.Inc d} (h : FrameRow x q) : q.2.rid / (d+5) = q.1.pos := by
  rw [h.rid, Nat.mul_comm, Nat.mul_add_div (by omega : 0 < d+5),
    Nat.div_eq_of_lt (by have := roleField_le q; omega), Nat.add_zero]

theorem rids_nodup {F : D4.Frame d x.t} (hg : FrameGen x F) (hp : FramePos L x F) :
    (F.recd.rx.map (·.rid)).Nodup := by
  have hs := rows_snd hg.len
  rw [← hs, List.map_map]
  have he : (D4.rows F.recd).map ((·.rid) ∘ Prod.snd) =
      ((D4.rows F.recd).map fun q => (q.1.pos, roleField q)).map
        (fun pj : ℕ × ℕ => pj.1 * (d+5) + pj.2) := by
    rw [List.map_map]
    exact List.map_congr_left fun q hq => (hg.row q hq).rid
  rw [he]
  refine List.Nodup.map_on ?_ hp.key
  intro a ha b hb hab
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp ha
  obtain ⟨q', _, rfl⟩ := List.mem_map.mp hb
  have h1 := roleField_le q
  have h2 := roleField_le q'
  have hab' : q.1.pos * (d+5) + roleField q = q'.1.pos * (d+5) + roleField q' := hab
  have hp1 : q.1.pos = q'.1.pos := by
    have e : (q.1.pos * (d+5) + roleField q) / (d+5) = (q'.1.pos * (d+5) + roleField q') / (d+5) :=
      congrArg (· / (d+5)) hab'
    rwa [Nat.mul_comm q.1.pos, Nat.mul_comm q'.1.pos, Nat.mul_add_div (by omega),
      Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega),
      Nat.add_zero, Nat.add_zero] at e
  have hp2 : roleField q = roleField q' := by
    rw [hp1] at hab'
    omega
  rw [hp1, hp2]

/-- **Validity of every wiring** (P7K_I `validNF`). -/
theorem valid_wired (hCaux : 1 ≤ L.block.Caux) {fs wired : List (D4.Frame d x.t)}
    (hc : Ctx L x fs)
    (hW : List.Forall₂ (fun F G => G ∈ D4.wire x w (dsOf L x w fs) (rsOf fs) F) fs wired)
    (ms : List (D4.Inc d))
    (hobs : ∀ P ∈ wired.map (D4.emit L x w ms), D4.obstacles L.block (permanents x.P w) P.recd)
    (hwin : ∀ i j : Fin (wired.map (D4.emit L x w ms)).length,
      Disjoint (D4.placed (wired.map (D4.emit L x w ms)) j).base.marks
        (D4.placed (wired.map (D4.emit L x w ms)) i).base.forb) :
    validNF L x w (wired.map (D4.emit L x w ms)) := by
  classical
  have hlen : fs.length = wired.length := hW.length_eq
  have hcl : (wired.map (D4.emit L x w ms)).length = fs.length := by
    rw [List.length_map]
    exact hlen.symm
  let c := wired.map (D4.emit L x w ms)
  have hcl' : c.length = fs.length := hcl
  let kk : Fin c.length → Fin fs.length := fun i => ⟨i.val, by have := i.isLt; omega⟩
  have hkk : ∀ i j, kk i = kk j → i = j := fun i j h => Fin.ext (by
    have := congrArg Fin.val h
    simpa [kk] using this)
  have hPI : ∀ i : Fin c.length, PartInfo L x fs (D4.placed c i) (fs.get (kk i)) :=
    fun i => part_info hc hW ms i
  have hidx : ∀ F ∈ fs, ∃ j : Fin c.length, fs.get (kk j) = F := by
    intro F hF
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hF
    exact ⟨⟨k.val, by have := k.isLt; omega⟩, rfl⟩
  -- positions of the rows of a part
  have hwdIn : ∀ i : Fin c.length, ∀ u ∈ (D4.placed c i).rx,
      (fs.get (kk i)).recd.base.first ≤ u.wd ∧ u.wd ≤ (fs.get (kk i)).recd.base.last := by
    intro i u hu
    obtain ⟨q, hq, rfl⟩ := (hPI i).rx u hu
    obtain ⟨q0, hq0, hs0⟩ := ((hPI i).rows q hq).frame
    rw [hs0.wd]
    exact (hc.pos _ (hPI i).mem).wd q0 hq0
  have hpidx : ∀ i : Fin c.length, ∀ u ∈ (D4.placed c i).rx,
      (fs.get (kk i)).recd.base.first ≤ u.rid / (d+5) ∧
        u.rid / (d+5) ≤ (fs.get (kk i)).recd.base.last := by
    intro i u hu
    obtain ⟨q, hq, rfl⟩ := (hPI i).rx u hu
    obtain ⟨q0, hq0, hs0⟩ := ((hPI i).rows q hq).frame
    rw [hs0.rid, rid_div ((hc.gen _ (hPI i).mem).row q0 hq0)]
    exact (hc.pos _ (hPI i).mem).pos q0 hq0
  have hrids : ∀ i : Fin c.length,
      (D4.placed c i).rids = (fs.get (kk i)).recd.rx.map (·.rid) := by
    intro i
    unfold IRec2.rids
    exact map_coreX_eq (hPI i).same.rx (·.rid) (fun _ => rfl)
  have h6 : ∀ i ∈ (univ : Finset (Fin c.length)), (D4.placed c i).rids.Nodup := by
    intro i _
    rw [hrids i]
    exact rids_nodup (hc.gen _ (hPI i).mem) (hc.pos _ (hPI i).mem)
  have h7 : ∀ i ∈ (univ : Finset (Fin c.length)), ∀ j ∈ (univ : Finset (Fin c.length)), i ≠ j →
      Disjoint (D4.placed c i).rids.toFinset (D4.placed c j).rids.toFinset := by
    intro i _ j _ hij
    rw [Finset.disjoint_left]
    intro n hn hn'
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hn)
    obtain ⟨u', hu', hun⟩ := List.mem_map.mp (List.mem_toFinset.mp hn')
    apply hc.sep (fun h => hij (hkk i j h)) (hpidx i u hu) (hpidx j u' hu')
    rw [hun]
  refine ⟨?_, ?_, ?_⟩
  · intro P hP
    refine ⟨?_, hobs P hP⟩
    obtain ⟨G, hG, rfl⟩ := List.mem_map.mp hP
    obtain ⟨F, hF, hFG⟩ := forall₂_mem hW hG
    refine wf4_part hCaux hc.g1 (hc.gen F hF) (hc.pos F hF) hFG ?_ ?_ ms
    · intro D hD hw f hf
      obtain ⟨F', _, hok⟩ := hc.decl hD
      exact hok.isSome hw f hf
    · intro q hq a ha
      obtain ⟨qs, hqs, he⟩ := wire_rows hFG
      rw [he] at hq
      change q ∈ D4.rows (D4.project F.recd.base qs) at hq
      rw [rows_project] at hq
      obtain ⟨q0, hq0, h⟩ := forall₂_mem hqs hq
      obtain ⟨F', hF', rfl, _⟩ := (wrow hc hF hq0 h).tgt a ha
      exact hc.tmarkLe hF'
  · intro i _ q hq ht
    have hp := hPI i
    have hq' : q ∈ D4.rows (D4.placed c i) := hq
    rw [hp.same.tmark] at ht ⊢
    rw [hp.same.str]
    exact (hp.rows q hq').self ht
  · refine ⟨?_, ?_, ?_, ?_, ?_, h6, h7, ?_, ?_, ?_, ?_, ?_⟩
    · intro i _ j _ hij
      rw [(hPI i).same.pad, (hPI j).same.pad]
      exact hc.disj (kk i) (kk j) (fun h => hij (hkk i j h))
    · intro i _ j _
      exact hwin i j
    · intro i _ r hr hch
      obtain ⟨q, hq, rfl⟩ := (hPI i).base r hr
      exact ((hPI i).rows q hq).tgtSome hch
    · intro i _ a ha
      obtain ⟨r, hr, hra⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp ha)
      obtain ⟨q, hq, rfl⟩ := (hPI i).base r hr
      obtain ⟨F', hF', rfl, _⟩ := ((hPI i).rows q hq).tgt a hra
      obtain ⟨j, hj⟩ := hidx F' hF'
      refine ⟨j, Finset.mem_univ _, ?_⟩
      rw [(hPI j).same.tmark, hj]
    · intros
      trivial
    · intro i _ j _ hij
      rw [Finset.disjoint_left]
      intro a ha ha'
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
      obtain ⟨u', hu', hun⟩ := List.mem_map.mp (List.mem_toFinset.mp ha')
      apply hc.sep (fun h => hij (hkk i j h)) (hwdIn i u hu) (hwdIn j u' hu')
      rw [hun]
    · intro i _ j _ ht
      rw [(hPI i).same.tmark, (hPI j).same.tmark] at ht
      exact hkk i j (hc.tmarkIdx ht)
    · intro i _ q hq r' hr
      have hw := (hPI i).rows q hq
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hw.rcv r' hr)
      obtain ⟨F', hF', rfl, _, hrc⟩ := hw.tgt a ha
      obtain ⟨y, hy, hyr, _⟩ := hrc r' hr
      obtain ⟨j, hj⟩ := hidx F' hF'
      refine ⟨j, Finset.mem_univ _, ?_, ?_⟩
      · rw [hrids j, hj]
        exact List.mem_map.mpr ⟨y, hy, hyr⟩
      · rw [ha, (hPI j).same.tmark, hj]
    · intro i _ q hq j _ ht
      have hw := (hPI i).rows q hq
      obtain ⟨F', hF', hF'e, hiff, _⟩ := hw.tgt _ ht
      have hFF : F' = fs.get (kk j) :=
        hc.tmarkInj hF' (List.get_mem _ _) (by rw [← hF'e, (hPI j).same.tmark])
      rw [(hPI j).same.tkind, ← hFF]
      exact hiff
    · -- the arrow conventions
      let RS := rowsOf (D4.placed c) (univ : Finset (Fin c.length))
      have hmemRS : ∀ u ∈ RS, ∃ i : Fin c.length, u ∈ (D4.placed c i).rx := by
        intro u hu
        obtain ⟨i, _, hu⟩ := List.mem_flatMap.mp hu
        exact ⟨i, hu⟩
      have hRSmem : ∀ i : Fin c.length, ∀ u ∈ (D4.placed c i).rx, u ∈ RS := fun i u hu =>
        List.mem_flatMap.mpr ⟨i, Finset.mem_toList.mpr (Finset.mem_univ _), hu⟩
      have hnd : (RS.map (·.rid)).Nodup := rowsOf_nodup h6 h7
      have hinfo : ∀ u ∈ RS, ∃ i : Fin c.length, ∃ q ∈ D4.rows (D4.placed c i), q.2 = u ∧
          WRow L x fs (fs.get (kk i)) q := by
        intro u hu
        obtain ⟨i, hi⟩ := hmemRS u hu
        obtain ⟨q, hq, rfl⟩ := (hPI i).rx u hi
        exact ⟨i, q, hq, rfl, (hPI i).rows q hq⟩
      have hlook : ∀ n X, lookupR RS n = some X → X ∈ RS ∧ X.rid = n := by
        intro n X h
        refine ⟨List.mem_of_find?_eq_some h, ?_⟩
        have := List.find?_some h
        simpa using this
      have hcorr : ∀ F' ∈ fs, ∀ y ∈ F'.recd.rx, ∃ Y ∈ RS, Y.rid = y.rid ∧ Y.wd = y.wd := by
        intro F' hF' y hy
        obtain ⟨j, hj⟩ := hidx F' hF'
        have hm := map_coreX_eq (hPI j).same.rx (fun u => (u.rid, u.wd)) (fun _ => rfl)
        rw [hj] at hm
        have : (y.rid, y.wd) ∈ (D4.placed c j).rx.map (fun u => (u.rid, u.wd)) := by
          rw [hm]
          exact List.mem_map.mpr ⟨y, hy, rfl⟩
        obtain ⟨Y, hY, hYe⟩ := List.mem_map.mp this
        simp only [Prod.mk.injEq] at hYe
        exact ⟨Y, hRSmem j Y hY, hYe.1, hYe.2⟩
      have hout : ∀ r o, (arrowView RS).out r = o → o ≠ .none → ∃ n X, r = .inl n ∧
          lookupR RS n = some X ∧ outOf X = o := by
        intro r o h hn
        cases r with
        | inr _ =>
          exfalso
          exact hn h.symm
        | inl n =>
          change ((lookupR RS n).map outOf).getD .none = o at h
          cases hl : lookupR RS n with
          | none =>
            rw [hl] at h
            exact absurd h.symm hn
          | some X =>
            rw [hl] at h
            exact ⟨n, X, rfl, hl, h⟩
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro r s r' h
        obtain ⟨n, X, rfl, hl, hX⟩ := hout _ _ h (fun h' => by cases h')
        obtain ⟨hXRS, _⟩ := hlook n X hl
        obtain ⟨i, q, hq, rfl, hwr⟩ := hinfo X hXRS
        obtain ⟨h1, m, h2, rfl⟩ := outOf_set hX
        change s ≠ ((lookupR RS n).map (·.wd)).getD 0
        rw [hl]
        exact (hwr.dset s m h1 h2).1
      · intro r s r' h
        obtain ⟨n, X, rfl, hl, hX⟩ := hout _ _ h (fun h' => by cases h')
        obtain ⟨hXRS, _⟩ := hlook n X hl
        obtain ⟨i, q, hq, rfl, hwr⟩ := hinfo X hXRS
        obtain ⟨h1, m, h2, rfl⟩ := outOf_set hX
        obtain ⟨_, F', hF', hs, y, hy, hyr, hyw⟩ := hwr.dset s m h1 h2
        obtain ⟨Y, hY, hYr, hYw⟩ := hcorr F' hF' y hy
        change ((lookupR RS m).map (·.wd)).getD 0 = s
        have hlY := lookupR_of_mem hnd hY
        rw [hYr, hyr] at hlY
        rw [hlY]
        simp [hYw, hyw, hs]
      · intro r s r' h
        obtain ⟨n, X, rfl, hl, hX⟩ := hout _ _ h (fun h' => by cases h')
        obtain ⟨hXRS, _⟩ := hlook n X hl
        obtain ⟨i, q, hq, rfl, hwr⟩ := hinfo X hXRS
        obtain ⟨h1, m, h2, rfl⟩ := outOf_stretch hX
        obtain ⟨F', hF', hs, _, hfirst⟩ := hwr.dstr s m h1 h2
        obtain ⟨j, hj⟩ := hidx F' hF'
        have hfind : RS.find? (fun u => decide (u.wd = s)) =
            (D4.placed c j).rx.find? (fun u => decide (u.wd = s)) := by
          apply find?_flatMap_unique (Finset.nodup_toList _)
            (Finset.mem_toList.mpr (Finset.mem_univ j))
          intro i' _ hi' u hu
          simp only [decide_eq_false_iff_not]
          intro hus
          have hsj : (fs.get (kk j)).recd.base.first ≤ s ∧ s ≤ (fs.get (kk j)).recd.base.last := by
            rw [hj, hs]
            exact (hc.pos F' hF').tmark
          exact hc.sep (fun h' => hi' (hkk i' j h')) (hwdIn i' u hu) hsj hus
        have hfw : (firstOfWord RS s).map (·.rid) = some m := by
          unfold firstOfWord
          rw [hfind]
          have e := (hPI j).same.firstOfWord s
          unfold firstOfWord at e
          rw [e, hj, hs]
          exact hfirst.symm
        obtain ⟨Y, hY, hYm⟩ := Option.map_eq_some_iff.mp hfw
        change Sum.inl m = (match firstOfWord RS s with
          | some x => Sum.inl x.rid
          | none => Sum.inr s)
        rw [hY]
        exact congrArg Sum.inl hYm.symm
      · intro r r' h
        obtain ⟨n, X, rfl, hl, hX⟩ := hout _ _ h (fun h' => by cases h')
        obtain ⟨hXRS, _⟩ := hlook n X hl
        obtain ⟨i, q, hq, rfl, hwr⟩ := hinfo X hXRS
        obtain ⟨h1, m, h2, rfl⟩ := outOf_matrix hX
        obtain ⟨y, hy, hyr, hyw⟩ := hwr.mat m h1 h2
        obtain ⟨F'', hF'', hyF⟩ := hc.row hy
        have hy2 : y.2 ∈ F''.recd.rx := by
          unfold D4.rows at hyF
          exact (List.of_mem_zip hyF).2
        obtain ⟨Y, hY, hYr, hYw⟩ := hcorr F'' hF'' y.2 hy2
        change ((lookupR RS m).map (·.wd)).getD 0 ≠ ((lookupR RS n).map (·.wd)).getD 0
        have hlY := lookupR_of_mem hnd hY
        rw [hYr, hyr] at hlY
        rw [hlY, hl]
        simp only [Option.map_some, Option.getD_some, hYw]
        exact hyw
      · intro a b _
        have hcp : ∀ z : ℕ ⊕ ℕ, (arrowView RS).copy z = false := by
          intro z
          cases z with
          | inr _ => rfl
          | inl n =>
            change ((lookupR RS n).map (·.cp)).getD false = false
            cases hl : lookupR RS n with
            | none => rfl
            | some X =>
              obtain ⟨hX, _⟩ := hlook n X hl
              obtain ⟨i, q, hq, rfl, hwr⟩ := hinfo X hX
              simp [hwr.cp]
        rw [hcp a, hcp b]

end CritFPTAS.CA1V2J.P7K.S3w
