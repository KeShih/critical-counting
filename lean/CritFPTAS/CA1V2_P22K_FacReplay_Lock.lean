import CritFPTAS.CA1V2_P22K_FacReplay_Step

/-!
# CA-1 v2, P22K-A1_2. `FacReplay`: the shifted lock-step of two local replays

Status report: `scratch/p7k-status/P22-A1_2.md`.

`LayerRel k l l'`: the work lists are related by `FaceRel k`, the table of each free word `v`
of `l'` at `shW k v` is the table of `v` in `l` pulled back by `P3.Cut.pull k`, and the frozen
tables are pulled back in order. One step (`step_rel`) keeps the relation, using the P3
transport lemmas (`primary_shift`, `trans_runProduct`, `runs_shift`, `trans_expose`,
`sh_multiplier`, `sh_eval`, CA1V2_P3_Transport.lean). The first replay must be in position at
each move (`GoodQ`), unless `k = 0`. `lockStep`: two local replays whose steps are related by
`StepShift k` and whose initial layers are related end in related layers.

Proved here (three standard axioms): `step_rel`, `lock_fold`, `lockStep`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A1.P2
open Finset AH AH.N ReadoutAsm CA2 SC.Phi SC.Words
open SC.Phi.N SC.Phi.N.lemmaB_inj_aux
open P7.Shuffle (face face_eq)
open P3.Cut (pull transport)
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d : ℕ}

/-- **Two local layers in lock-step at offset `k`.** -/
structure LayerRel (k : ℕ) (l l' : D3.Layer d) : Prop where
  work : List.Forall₂ (FaceRel k) l.work l'.work
  free : ∀ v, Item.wd v ∈ l.work → ∀ σ, l'.free (shW k v) σ = l.free v (pull k σ)
  frozen : ∀ σ, l'.frozen.map (fun z => z.2 σ) = l.frozen.map (fun z => z.2 (pull k σ))

/-- A move of the first replay is in position, unless the offset is `0`. -/
def GoodQ (k : ℕ) (q : D3.Move d) : Prop :=
  k = 0 ∨ (1 ≤ q.word.s ∧ q.word.StPos ∧ 1 ≤ q.right.lo)

/-- A property of every move of a local replay along its steps. -/
def RunAll (g : ℕ) (P : D3.Move d → Prop) : List (Item d) → List CA2.Step → Prop
  | _, [] => True
  | w, s :: ss => ∀ q, D4.localMove g w s = some q → P q ∧ RunAll g P q.work ss

theorem RunAll.mono {g : ℕ} {P P' : D3.Move d → Prop} (hP : ∀ q, P q → P' q) :
    ∀ {w : List (Item d)} {ss : List CA2.Step}, RunAll g P w ss → RunAll g P' w ss
  | _, [], _ => trivial
  | _, _ :: _, h => fun q hq => ⟨hP q (h q hq).1, RunAll.mono hP (h q hq).2⟩

/-! ## Basic facts -/

theorem pull_zero (σ : D3.Spins d) : pull 0 σ = σ := rfl

theorem shS_inj (k : ℕ) : Function.Injective (shS (d := d) k) := by
  rintro ⟨i, j⟩ ⟨u, v⟩ h
  simp only [shS, Side.mk.injEq] at h ⊢
  exact ⟨by omega, h.2⟩

theorem shSt_inj (k : ℕ) : Function.Injective (shSt (d := d) k) := by
  intro a b h
  cases a <;> cases b <;> simp only [shSt, WSt.U1.injEq, WSt.U2.injEq, WSt.U3.injEq,
    WSt.CO.injEq, WSt.CP.injEq, WSt.CD.injEq, reduceCtorEq] at h ⊢
  all_goals first
    | exact shS_inj k h
    | exact ⟨shS_inj k h.1, shS_inj k h.2⟩
    | exact ⟨by omega, h.2⟩
    | exact ⟨shS_inj k h.1, by omega⟩
    | omega

theorem shR_inj (k : ℕ) : Function.Injective (shR (d := d) k) := by
  rintro ⟨s, e, N, o, dg, l, j, sc, sg, rn, hi, wi⟩ ⟨s', e', N', o', dg', l', j', sc', sg', rn', hi', wi'⟩ h
  simp only [shR, SC.Phi.Rec.mk.injEq] at h ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  have hinj : Function.Injective (fun I : ℕ × ℕ => (I.1 + k, I.2 + k)) := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ hab
    simp only [Prod.mk.injEq] at hab ⊢
    exact ⟨by omega, by omega⟩
  exact ⟨by omega, by omega, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    List.map_injective_iff.mpr hinj h12⟩

theorem shW_inj (k : ℕ) : Function.Injective (shW (d := d) k) := by
  rintro ⟨r, st, mk⟩ ⟨r', st', mk'⟩ h
  simp only [shW, WWord.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  rw [shR_inj k h1, shSt_inj k h2, h3]

theorem applyMove_work (l : D3.Layer d) (q : D3.Move d) : (l.applyMove q).work = q.work := by
  unfold D3.Layer.applyMove
  cases q.result <;> rfl

theorem neighbour_wd {f : Tape} {i : ℕ} {y : Item d} {u : WWord d}
    (h : D4.neighbour f i y = .wd u) : y = .wd u := by
  cases y with
  | ob => simp [D4.neighbour] at h
  | wd v => exact h

/-! ## Neighbours and products -/

theorem neighbor_rel {k : ℕ} {l l' : D3.Layer d} (h : LayerRel k l l') {y y' : Item d}
    (hy : FaceRel k y y') (hm : ∀ u, y = .wd u → Item.wd u ∈ l.work) (j : Bool) :
    l'.neighbor j y' = transport k (l.neighbor j y) := by
  cases j with
  | false => rfl
  | true =>
    cases y with
    | ob a b att =>
      cases y' with
      | ob => rfl
      | wd u' => simp [FaceRel, face, jw] at hy
    | wd u =>
      rw [faceRel_wd hy]
      simp only [D3.Layer.neighbor, shW_st]
      rw [show l'.free (shW k u) = fun σ => l.free u (pull k σ) from funext (h.free u (hm u rfl))]
      exact P3.Cut.trans_expose k u.st (l.free u)

theorem runs_eq (q : D3.Move d) : q.runs = P3.eventRuns q.word q.events := rfl

theorem product_rel {k g : ℕ} (hg : 2 ≤ g) {l l' : D3.Layer d} (h : LayerRel k l l')
    {q q' : D3.Move d} (hw : q'.word = shW k q.word) (he : q'.events = q.events)
    (hwl : Item.wd q.word ∈ l.work)
    (hL : FaceRel k q.left q'.left) (hR : FaceRel k q.right q'.right)
    (hmL : ∀ u, q.left = .wd u → Item.wd u ∈ l.work)
    (hmR : ∀ u, q.right = .wd u → Item.wd u ∈ l.work)
    (hy : nw g q.left q.word q.right q.events = some q.result)
    (hpos : k = 0 ∨ (1 ≤ q.word.s ∧ q.word.StPos)) :
    l'.product q' = transport k (l.product q) := by
  have hf : l'.free (shW k q.word) = fun σ => l.free q.word (pull k σ) :=
    funext (h.free _ hwl)
  unfold D3.Layer.product
  rw [runs_eq q', runs_eq q, hw, he, hf, neighbor_rel h hR hmR, neighbor_rel h hL hmL]
  dsimp only
  rcases hpos with rfl | ⟨h1, h2⟩
  · simp only [shW_zero, P3.Cut.transport_zero, pull_zero]
  · rw [P3.Cut.primary_shift k h1 h2, P3.Cut.runs_shift,
      P3.Cut.trans_runProduct k (P3.Cut.runs_safe hg h1 h2 hy),
      P3.Cut.trans_times, P3.Cut.trans_times, P3.Cut.trans_times]

/-! ## One step -/

private theorem forall₂_wrap {k : ℕ} {L R X L' R' X' : Item d} (jL jR : Bool)
    (hL : FaceRel k L L') (hR : FaceRel k R R') (hX : FaceRel k X X') :
    List.Forall₂ (FaceRel k) (wrap L R jL jR X) (wrap L' R' jL jR X') := by
  unfold wrap
  cases jL <;> cases jR <;> simp [hL, hR, hX]

private theorem old_words {work : List (Item d)} {s : CA2.Step} {q : D3.Move d}
    {left right : Item d}
    (hf : focus work = some (q.pre, left, q.word, right, q.post))
    (hl : q.left = D4.neighbour (D4.frontier s) 0 left)
    (hr : q.right = D4.neighbour (D4.frontier s) 3 right)
    {u : WWord d} (hu : Item.wd u ∈ q.work) : Item.wd u ∈ work ∨ Item.wd u = q.result := by
  have hw := (focus_spec hf).1
  unfold D3.Move.work at hu
  simp only [List.mem_append] at hu
  rcases hu with (hu | hu) | hu
  · left; rw [hw]; simp [hu]
  · unfold wrap at hu
    simp only [List.mem_append] at hu
    rcases hu with (hu | hu) | hu
    · split at hu
      · simp at hu
      · rw [List.mem_singleton] at hu
        have := neighbour_wd (hl ▸ hu.symm)
        left; rw [hw, ← this]; simp
    · right; exact List.mem_singleton.mp hu
    · split at hu
      · simp at hu
      · rw [List.mem_singleton] at hu
        have := neighbour_wd (hr ▸ hu.symm)
        left; rw [hw, ← this]; simp
  · left; rw [hw]; simp [hu]

/-- **One step of the lock-step.** -/
theorem step_rel (hd : 2 ≤ d) {g k : ℕ} (hg : 2 ≤ g) {l l' : D3.Layer d} (h : LayerRel k l l')
    {s s' : CA2.Step} (hs : StepShift k s s') {q q' : D3.Move d}
    (hq : D4.localMove g l.work s = some q) (hq' : D4.localMove g l'.work s' = some q')
    (hgood : GoodQ k q) :
    LayerRel k (l.applyMove q) (l'.applyMove q') := by
  obtain ⟨left, right, hf, hl, hr, hy, he, -⟩ := localMove_spec hq
  obtain ⟨left', right', hf', hl', hr', hy', he', -⟩ := localMove_spec hq'
  obtain ⟨pre₂, left₂, right₂, post₂, hf₂, hpre, hleft, hright, hpost⟩ := focus_rel h.work hf
  rw [hf₂] at hf'
  simp only [Option.some.injEq, Prod.mk.injEq] at hf'
  obtain ⟨hp1, hp2, hp3, hp4, hp5⟩ := hf'
  have hev : q'.events = q.events := by
    apply P7.events_injective hd
    change q'.events.flatMap D3.eventTape = q.events.flatMap D3.eventTape
    rw [he, he', hs.events]
  have hw : q'.word = shW k q.word := hp3.symm
  have hL : FaceRel k q.left q'.left := by
    rw [hl, hl', ← hp2]; exact faceRel_neighbour hleft _ _ 0
  have hR : FaceRel k q.right q'.right := by
    rw [hr, hr', ← hp4]; exact faceRel_neighbour hright _ _ 3
  have hwork := (focus_spec hf).1
  have hwl : Item.wd q.word ∈ l.work := by rw [hwork]; simp
  have hmL : ∀ u, q.left = .wd u → Item.wd u ∈ l.work := by
    intro u hu
    have := neighbour_wd (hl ▸ hu)
    rw [hwork, this]; simp
  have hmR : ∀ u, q.right = .wd u → Item.wd u ∈ l.work := by
    intro u hu
    have := neighbour_wd (hr ▸ hu)
    rw [hwork, this]; simp
  have hres : FaceRel k q.result q'.result := by
    rw [hw, hev] at hy'
    exact nw_face_shift k (by omega) hy hy' hgood (fun _ => hL) (fun _ => hR)
  have hprod := product_rel hg h hw hev hwl hL hR hmL hmR hy
    (hgood.imp id fun h => ⟨h.1, h.2.1⟩)
  have hwk : List.Forall₂ (FaceRel k) q.work q'.work := by
    unfold D3.Move.work
    rw [hev, ← hp1, ← hp5]
    exact List.rel_append (List.rel_append hpre (forall₂_wrap _ _ hL hR hres)) hpost
  unfold D3.Layer.applyMove
  cases hX : q.result with
  | wd v =>
    rw [hX] at hres
    have hX' := faceRel_wd hres
    rw [hX']
    dsimp only
    refine ⟨hwk, ?_, h.frozen⟩
    intro u hu σ
    dsimp only
    by_cases huv : u = v
    · subst huv
      rw [Function.update_self, Function.update_self, hprod, shW_st, P3.Cut.sh_multiplier]
    · have hne : shW k u ≠ shW k v := fun e => huv (shW_inj k e)
      rw [Function.update_of_ne hne, Function.update_of_ne huv]
      rcases old_words hf hl hr hu with hu' | hu'
      · exact h.free u hu' σ
      · rw [hX] at hu'
        exact absurd (Item.wd.inj hu') huv
  | ob a b att =>
    rw [hX] at hres
    have hX' : ∃ a' b' att', q'.result = .ob a' b' att' := by
      cases hq'r : q'.result with
      | ob a' b' att' => exact ⟨a', b', att', rfl⟩
      | wd u' =>
        rw [hq'r] at hres
        obtain ⟨u, hu, -⟩ := faceRel_wd' hres
        cases hu
    obtain ⟨a', b', att', hX'⟩ := hX'
    rw [hX']
    dsimp only
    refine ⟨hwk, ?_, ?_⟩
    · intro u hu σ
      rcases old_words hf hl hr hu with hu' | hu'
      · exact h.free u hu' σ
      · rw [hX] at hu'; cases hu'
    · intro σ
      simp only [List.map_cons, hprod, P3.Cut.sh_eval, h.frozen σ]

/-! ## The whole replay -/

theorem lock_fold (hd : 2 ≤ d) {g k : ℕ} (hg : 2 ≤ g) :
    ∀ (ss ss' : List CA2.Step) (l l' : D3.Layer d) {m m' : D3.Layer d},
      List.Forall₂ (StepShift k) ss ss' → LayerRel k l l' → RunAll g (GoodQ k) l.work ss →
      ss.foldlM (fun l s => (D4.localMove g l.work s).map l.applyMove) l = some m →
      ss'.foldlM (fun l s => (D4.localMove g l.work s).map l.applyMove) l' = some m' →
      LayerRel k m m'
  | [], ss', l, l', m, m', hs, hl, _, h1, h2 => by
    cases hs
    simp only [List.foldlM_nil, pure, Option.some.injEq] at h1 h2
    subst h1 h2
    exact hl
  | s :: ss, ss', l, l', m, m', hs, hl, hg', h1, h2 => by
    cases hs with
    | cons hst hs' =>
      rename_i s' ss''
      simp only [List.foldlM_cons, Option.bind_eq_bind] at h1 h2
      obtain ⟨l₁, hl₁, h1⟩ := Option.bind_eq_some_iff.mp h1
      obtain ⟨l₂, hl₂, h2⟩ := Option.bind_eq_some_iff.mp h2
      obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hl₁
      obtain ⟨q', hq', rfl⟩ := Option.map_eq_some_iff.mp hl₂
      obtain ⟨hgq, hrest⟩ := hg' q hq
      refine lock_fold hd hg ss ss'' _ _ hs' (step_rel hd hg hl hst hq hq' hgq) ?_ h1 h2
      rw [applyMove_work]
      exact hrest

/-- The initial layer of a local replay. -/
def initLayer {m t : ℕ} (Q : Quadrature d m) (g R : ℕ) (e : D3.Draw d m t) (h : CA2.Replay d t) :
    D3.Layer d :=
  D3.initial Q e { D2.beginReplay g R (D4.blockers h) h.src with fixed := h.fixed }

/-- **The shifted lock-step of two local replays.** -/
theorem lockStep (hd : 2 ≤ d) {g R k m t : ℕ} (hg : 2 ≤ g) (Q : Quadrature d m)
    (eI eJ : D3.Draw d m t) (hI hJ : CA2.Replay d t) {lI lJ : D3.Layer d}
    (hsteps : List.Forall₂ (StepShift k) hI.steps hJ.steps)
    (hinit : LayerRel k (initLayer Q g R eI hI) (initLayer Q g R eJ hJ))
    (hgood : RunAll g (GoodQ k) (D2.beginReplay g R (D4.blockers hI) hI.src).work hI.steps)
    (h1 : D4.localLayer Q g R eI hI = some lI) (h2 : D4.localLayer Q g R eJ hJ = some lJ) :
    LayerRel k lI lJ :=
  lock_fold hd hg _ _ _ _ hsteps hinit hgood h1 h2

end CritFPTAS.CA1V2J.P22.K.A1.P2
end
