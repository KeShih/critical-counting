import CritFPTAS.CA1V2_P7K_S3w_Valid

/-!
# CA-1 v2, P7K, Step 3 (validity of a wiring, global clauses)

On a list of frames with disjoint pads (`Ctx`), every wiring of `D4.decorate` satisfies the
narrow self-target rule and the unfiltered `ValidR2NoL3` (`valid_wired`): targets are marks
of present owners, receivers lie in the target's record, incidence ids and words are
separated by the pads, and the arrow view satisfies `ConvRows` (cover.md:28–32).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S3w
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d m : ℕ}
variable {L : Plan d} {x : Instc d} {w : Word d x.t}

def dsOf (L : Plan d) (x : Instc d) (w : Word d x.t) (fs : List (D4.Frame d x.t)) :
    List (D4.Declaration x.V) :=
  fs.flatMap fun F => D4.declarations L x w F.hist F.recd

def rsOf (fs : List (D4.Frame d x.t)) : List (D4.Inc d) := fs.flatMap fun F => D4.rows F.recd

/-- The frames of one grouping, with their positional facts and disjoint pads. -/
structure Ctx (L : Plan d) (x : Instc d) (fs : List (D4.Frame d x.t)) : Prop where
  g1 : 1 ≤ L.block.g
  gen : ∀ F ∈ fs, FrameGen x F
  pos : ∀ F ∈ fs, FramePos L x F
  disj : ∀ i j : Fin fs.length, i ≠ j →
    Disjoint ((fs.get i).recd.base.pad L.block.toV1) ((fs.get j).recd.base.pad L.block.toV1)

section Ctx
variable {fs : List (D4.Frame d x.t)} (hc : Ctx L x fs)
include hc

theorem Ctx.decl {D : D4.Declaration x.V} (hD : D ∈ dsOf L x w fs) : ∃ F ∈ fs, DeclOK F D := by
  obtain ⟨F, hF, hD⟩ := List.mem_flatMap.mp hD
  exact ⟨F, hF, decl_facts (hc.gen F hF) hD⟩

theorem Ctx.row {y : D4.Inc d} (hy : y ∈ rsOf fs) : ∃ F ∈ fs, y ∈ D4.rows F.recd :=
  List.mem_flatMap.mp hy

theorem Ctx.matRow {y : D4.Inc d} (hy : y ∈ rsOf fs) {o : ℕ × ℕ} (hm : y.1.matIO = some o) :
    ∃ F ∈ fs, y ∈ D4.rows F.recd ∧ y.2.wd = F.recd.base.tmark ∧ F.recd.base.tkind ≠ .wall := by
  obtain ⟨F, hF, hyF⟩ := hc.row hy
  have hst : y.1.ch ≠ .stop := fun h => by
    rw [((hc.gen F hF).stop y hyF h).2] at hm
    cases hm
  exact ⟨F, hF, hyF, (hc.gen F hF).termWd y hyF hst, fun hw => hst ((hc.gen F hF).wallStop hw y hyF)⟩

theorem Ctx.inPad {F : D4.Frame d x.t} (hF : F ∈ fs) {a : ℕ} (h1 : F.recd.base.first ≤ a)
    (h2 : a ≤ F.recd.base.last) : a ∈ F.recd.base.pad L.block.toV1 := by
  have hg : L.block.toV1.g = L.block.g := rfl
  have := hc.g1
  simp only [IRec.pad, padIv, ell0, Finset.mem_Icc, hg]
  omega

theorem Ctx.sep {i j : Fin fs.length} (hij : i ≠ j) {a b : ℕ}
    (ha : (fs.get i).recd.base.first ≤ a ∧ a ≤ (fs.get i).recd.base.last)
    (hb : (fs.get j).recd.base.first ≤ b ∧ b ≤ (fs.get j).recd.base.last) : a ≠ b := by
  rintro rfl
  exact Finset.disjoint_left.mp (hc.disj i j hij) (hc.inPad (List.get_mem _ _) ha.1 ha.2)
    (hc.inPad (List.get_mem _ _) hb.1 hb.2)

theorem Ctx.tmarkIdx {i j : Fin fs.length}
    (h : (fs.get i).recd.base.tmark = (fs.get j).recd.base.tmark) : i = j := by
  by_contra hij
  exact hc.sep hij (hc.pos _ (List.get_mem _ _)).tmark (hc.pos _ (List.get_mem _ _)).tmark h

theorem Ctx.tmarkInj {F F' : D4.Frame d x.t} (hF : F ∈ fs) (hF' : F' ∈ fs)
    (h : F.recd.base.tmark = F'.recd.base.tmark) : F = F' := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hF
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hF'
  rw [hc.tmarkIdx h]

theorem Ctx.tmarkLe {F : D4.Frame d x.t} (hF : F ∈ fs) : F.recd.base.tmark ≤ x.t :=
  (hc.pos F hF).tmark.2.trans (hc.pos F hF).lastT

end Ctx

/-! ## Wired rows -/

/-- The data of a wired row used by the validity clauses. -/
structure WRow (L : Plan d) (x : Instc d) (fs : List (D4.Frame d x.t)) (F : D4.Frame d x.t)
    (q : D4.Inc d) : Prop where
  frame : ∃ q0 ∈ D4.rows F.recd, Same q0 q
  tgtSome : q.1.ch = .phys ∨ q.1.ch = .aux ∨ q.1.ch = .mat → q.1.tgt.isSome
  tgt : ∀ a, q.1.tgt = some a → ∃ F' ∈ fs, a = F'.recd.base.tmark ∧
    (q.2.out = OutK.wall ↔ F'.recd.base.tkind = .wall) ∧
    (∀ r', q.2.rcv = some r' → ∃ y ∈ F'.recd.rx, y.rid = r' ∧ y.wd = F'.recd.base.tmark)
  rcv : ∀ r', q.2.rcv = some r' → q.1.tgt.isSome
  self : q.1.tgt = some F.recd.base.tmark →
    q.2.out = OutK.dstr F.recd.base.tmark ∧ F.recd.base.str ≠ []
  dset : ∀ s r', q.2.out = OutK.dset s → q.2.rcv = some r' →
    s ≠ q.2.wd ∧ ∃ F' ∈ fs, s = F'.recd.base.tmark ∧
      ∃ y ∈ F'.recd.rx, y.rid = r' ∧ y.wd = F'.recd.base.tmark
  dstr : ∀ s r', q.2.out = OutK.dstr s → q.2.rcv = some r' →
    ∃ F' ∈ fs, s = F'.recd.base.tmark ∧ F'.recd.base.tkind ≠ .wall ∧
      some r' = (firstOfWord F'.recd.rx F'.recd.base.tmark).map (·.rid)
  mat : ∀ r', q.2.out = OutK.mat → q.2.rcv = some r' →
    ∃ y ∈ rsOf fs, y.2.rid = r' ∧ y.2.wd ≠ q.2.wd
  cp : q.2.cp = false

theorem wrow {fs : List (D4.Frame d x.t)} (hc : Ctx L x fs) {F : D4.Frame d x.t} (hF : F ∈ fs)
    {q0 q : D4.Inc d} (hq0 : q0 ∈ D4.rows F.recd)
    (h : q ∈ D4.arrows x w (dsOf L x w fs) (rsOf fs) q0) : WRow L x fs F q := by
  have hg := hc.gen F hF
  have h0 := hg.row q0 hq0
  have hs := arrows_same h
  rcases arrows_cases h with ⟨hc0, y, hy, o, e, o', _, hy2, hne, rfl⟩ |
      ⟨hd, a, D, f, n, _, hD, hguard, hf, rfl⟩ | ⟨hc0, hd, he⟩
  · -- a matched matrix row
    obtain ⟨F', hF', hyF', hyw, hyk⟩ := hc.matRow hy hy2
    have hq0w : q0.2.wd = F.recd.base.tmark := hg.termWd q0 hq0 (by rw [hc0]; intro h; cases h)
    refine ⟨⟨q0, hq0, hs⟩, fun _ => rfl, ?_, fun _ _ => rfl, ?_, fun s r' h => (by cases h),
      fun s r' h => (by cases h), ?_, ?_⟩
    · intro a ha
      cases ha
      refine ⟨F', hF', hyw, ⟨fun h => (by cases h), fun h => absurd h hyk⟩, ?_⟩
      intro r' hr
      cases hr
      refine ⟨y.2, ?_, rfl, hyw⟩
      unfold D4.rows at hyF'
      exact (List.of_mem_zip hyF').2
    · intro ht
      exfalso
      change some y.2.wd = some F.recd.base.tmark at ht
      have ht' := Option.some.inj ht
      exact hne (hq0w.trans ht'.symm)
    · intro r' _ hr
      cases hr
      exact ⟨y, hy, rfl, fun h' => hne h'.symm⟩
    · change q0.2.cp = false
      exact h0.cp
  · -- a landed demand
    obtain ⟨F', hF', hok⟩ := hc.decl hD
    have hq0w : q0.2.wd = F.recd.base.tmark :=
      hg.termWd q0 hq0 (by rcases demand_iff.mp hd with h' | h' <;> rw [h'] <;> intro h <;> cases h)
    have hfF : f ∈ D.faces := face_of_find hf
    refine ⟨⟨q0, hq0, hs⟩, fun _ => rfl, ?_, fun _ _ => rfl, ?_, ?_, ?_, fun r' h => ?_, ?_⟩
    · intro a' ha
      change some D.owner = some a' at ha
      cases ha
      refine ⟨F', hF', hok.owner, ?_, ?_⟩
      · rw [landInc_out]
        constructor
        · intro h
          by_contra hw
          have hw' : D.wall = false := by
            rw [hok.wall]
            simp [hw]
          simp only [hw', Bool.false_eq_true, if_false] at h
          split at h <;> cases h
        · intro hw
          have hw' : D.wall = true := by
            rw [hok.wall]
            simp [hw]
          simp [hw']
      · intro r' hr
        exact hok.carrier f hfF r' hr
    · intro ht
      change some D.owner = some F.recd.base.tmark at ht
      have ht' := Option.some.inj ht
      have hFF : F' = F := hc.tmarkInj hF' hF (hok.owner.symm.trans ht')
      subst hFF
      have hstr : D.str = true := by
        rcases hguard with hg' | hg'
        · exact absurd (hq0w.trans hok.owner.symm) hg'
        · exact hg'
      have hwall : D.wall = false := by
        rw [hok.wall]
        simp only [decide_eq_false_iff_not]
        intro hw
        have := hg.wallStop hw q0 hq0
        rcases demand_iff.mp hd with h' | h' <;> rw [h'] at this <;> cases this
      refine ⟨?_, ?_⟩
      · rw [landInc_out]
        simp [hwall, hstr, ht']
      · intro hnil
        apply hok.str hstr
        have hl := hg.strLen
        rw [hnil] at hl
        exact List.eq_nil_of_length_eq_zero hl.symm
    · intro s r' hout hr
      rw [landInc_out] at hout
      have hw : D.wall = false := by
        by_contra hw
        simp at hw
        simp [hw] at hout
      have hst : D.str = false := by
        by_contra hst
        simp at hst
        simp [hw, hst] at hout
      simp only [hw, hst, Bool.false_eq_true, if_false, OutK.dset.injEq] at hout
      subst hout
      refine ⟨?_, F', hF', hok.owner, hok.carrier f hfF r' hr⟩
      rcases hguard with hg' | hg'
      · exact fun h' => hg' h'.symm
      · rw [hst] at hg'
        cases hg'
    · intro s r' hout hr
      rw [landInc_out] at hout
      have hw : D.wall = false := by
        by_contra hw
        simp at hw
        simp [hw] at hout
      have hst : D.str = true := by
        by_contra hst
        simp at hst
        simp [hw, hst] at hout
      simp only [hw, hst, Bool.false_eq_true, if_false, if_true, OutK.dstr.injEq] at hout
      subst hout
      refine ⟨F', hF', hok.owner, ?_, ?_⟩
      · intro hk
        rw [hok.wall] at hw
        simp [hk] at hw
      · rw [← hok.strCarrier hst f hfF]
        exact hr.symm
    · rw [landInc_out] at h
      split at h <;> (try split at h) <;> cases h
    · change q0.2.cp = false
      exact h0.cp
  · -- an untouched frame row
    subst he
    have hno : ¬ (q.1.ch = .phys ∨ q.1.ch = .aux) := fun h' => by
      rw [← demand_iff] at h'
      rw [h'] at hd
      cases hd
    refine ⟨⟨q, hq0, Same.refl q⟩, ?_, fun a ha => (by rw [h0.tgt] at ha; cases ha),
      fun r' hr => (by rw [h0.rcv] at hr; cases hr), fun ht => (by rw [h0.tgt] at ht; cases ht),
      fun s r' ho => (by rw [h0.out] at ho; cases ho), fun s r' ho => (by rw [h0.out] at ho; cases ho),
      fun r' ho => (by rw [h0.out] at ho; cases ho), h0.cp⟩
    intro hch
    rcases hch with hch | hch | hch
    · exact absurd (Or.inl hch) hno
    · exact absurd (Or.inr hch) hno
    · exact absurd hch hc0

end CritFPTAS.CA1V2J.P7K.S3w
