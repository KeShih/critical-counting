import CritFPTAS.CA1V2_P22K_FacReplay_Defs
import CritFPTAS.CA1V2_P7_Matching
import CritFPTAS.CA1V2_P3_Transport

/-!
# CA-1 v2, P22K-A1_2. `FacReplay`: one step of the shifted lock-step (p22k-FacReplay)

Status report: `scratch/p7k-status/P22-A1_2.md`.

Two local replays (`D4.localLayer`, CA1V2_D4.lean:148) are compared step by step. Their work
lists have the same shape: each free word of the second is the `k`-shift of the word of the
first, and obstacles are not compared at all (`FaceRel`, on `P7.Shuffle.face`). The frontiers
may differ: each replay finds its own move (`localMove_spec`), with the same event block
(`P7.events_injective`). The new item has the related face (`nw_face_shift`): `nw_sh`
(d6phiN_lemmaB_inj.lean:1213) on the first window, then `nw_face`, which compares two windows
with different gaps once both moves exist (`decRun_val`).

Proved here (three standard axioms): `face_shI`, `nwPair_face`, `nw_face`, `nw_face_shift`,
`focus_rel`, `localMove_spec`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A1.P2
open Finset AH AH.N ReadoutAsm CA2 SC.Phi SC.Words
open SC.Phi.N SC.Phi.N.lemmaB_inj_aux
open P7.Shuffle (face face_eq)
open private P7.Shuffle.cl_face from CritFPTAS.CA1V2_P7_Matching
open private P3.Cut.focus_of from CritFPTAS.CA1V2_P3_Cuts
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d : ℕ}

/-! ## Faces -/

/-- Two items of related work lists: a free word and its `k`-shift, or two obstacles. -/
def FaceRel (k : ℕ) (y y' : Item d) : Prop := face y' = (face y).map (shW k)

theorem face_shI (k : ℕ) (y : Item d) : face (shI k y) = (face y).map (shW k) := by
  cases y <;> rfl

theorem faceRel_shI (k : ℕ) (y : Item d) : FaceRel k y (shI k y) := face_shI k y

theorem faceRel_isUnf {k : ℕ} {y y' : Item d} (h : FaceRel k y y') : y'.isUnf = y.isUnf := by
  unfold FaceRel at h
  cases y <;> cases y' <;> simp_all [face, jw, Item.isUnf, shSt_unf]

theorem faceRel_wd {k : ℕ} {u : WWord d} {y' : Item d} (h : FaceRel k (.wd u) y') :
    y' = .wd (shW k u) := face_eq.mp h

theorem faceRel_wd' {k : ℕ} {y : Item d} {u' : WWord d} (h : FaceRel k y (.wd u')) :
    ∃ u, y = .wd u ∧ u' = shW k u := by
  unfold FaceRel at h
  cases y with
  | ob => simp [face, jw] at h
  | wd u => exact ⟨u, rfl, by simpa [face, jw] using h⟩

theorem faceRel_ob {k : ℕ} {y : Item d} {a b : ℕ} {att : List (SC.Phi.Rec d)}
    (h : FaceRel k y (.ob a b att)) : face y = none := by
  unfold FaceRel at h
  cases y with
  | ob => rfl
  | wd u => simp [face, jw] at h

theorem faceRel_neighbour {k : ℕ} {y y' : Item d} (h : FaceRel k y y') (f f' : Tape) (i : ℕ) :
    FaceRel k (D4.neighbour f i y) (D4.neighbour f' i y') := by
  unfold FaceRel at h ⊢
  cases y <;> cases y' <;> simp_all [D4.neighbour, face, jw]

/-! ## The new item, with different gaps -/

private theorem pair_new_face {L L' : Item d} {w : WWord d} {R R' : Item d} {r : SC.Phi.Rec d}
    {sides : List (Side d)} {oL oR : ROut d} {X X' : Item d}
    (h : pairNew L w R r sides oL oR = some X) (h' : pairNew L' w R' r sides oL oR = some X')
    (hl : isExh oL = true → face L = face L') (hr : isExh oR = true → face R = face R') :
    face X = face X' := by
  unfold pairNew at h h'
  have e := P7.Shuffle.cl_face (b := L) (b' := L') (c := R) (c' := R')
    (z := (applyRun .R (applyRun .L r sides oL).1 (applyRun .L r sides oL).2.1 oR).1)
    (mk := w.mrk) (xs := (applyRun .R (applyRun .L r sides oL).1 (applyRun .L r sides oL).2.1 oR).2.1)
    (j := (applyRun .L r sides oL).2.2)
    (k := (applyRun .R (applyRun .L r sides oL).1 (applyRun .L r sides oL).2.1 oR).2.2)
    (fun hj => hl (by rwa [applyRun_j] at hj)) (fun hj => hr (by rwa [applyRun_j] at hj))
  rw [h, h'] at e
  exact Option.some.inj e

/-- The new item of a pair branch has a face determined by the joined faces. -/
theorem nwPair_face {g : ℕ} {L L' : Item d} {w : WWord d} {R R' : Item d} {r : SC.Phi.Rec d}
    {sides : List (Side d)} {rl rr : Option (ℕ × ℕ)} {E : List (Ev d)} {X X' : Item d}
    (h : nwPair g L w R r sides rl rr E = some X) (h' : nwPair g L' w R' r sides rl rr E = some X')
    (hL : jLE E = true → face L = face L') (hR : jRE E = true → face R = face R') :
    face X = face X' := by
  rcases rl with _ | ⟨p, b⟩ <;> rcases rr with _ | ⟨q, b'⟩ <;>
    rcases E with _ | ⟨e, _ | ⟨e', _ | ⟨e'', E⟩⟩⟩ <;> simp only [nwPair] at h h' <;>
    (try simp at h)
  · exact pair_new_face h h' (by simp [isExh]) (by simp [isExh])
  · obtain ⟨oR, hd, h1⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨oR', hd', h2⟩ := Option.bind_eq_some_iff.mp h'
    have := decRun_val hd hd'; subst this
    obtain ⟨h3, -⟩ := decRun_R hd
    exact pair_new_face h1 h2 (by simp [isExh])
      (fun hj => hR (by simp [jRE, h3, hj]))
  · obtain ⟨oL, hd, h1⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨oL', hd', h2⟩ := Option.bind_eq_some_iff.mp h'
    have := decRun_val hd hd'; subst this
    obtain ⟨h3, -⟩ := decRun_L hd
    exact pair_new_face h1 h2 (fun hj => hL (by simp [jLE, h3, hj])) (by simp [isExh])
  · obtain ⟨oL, hd, h1⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨oR, hd2, h1'⟩ := Option.bind_eq_some_iff.mp h1
    obtain ⟨oL', hd', h2⟩ := Option.bind_eq_some_iff.mp h'
    obtain ⟨oR', hd2', h2'⟩ := Option.bind_eq_some_iff.mp h2
    have := decRun_val hd hd'; subst this
    have := decRun_val hd2 hd2'; subst this
    obtain ⟨h3, h4⟩ := decRun_L hd
    obtain ⟨h5, h6⟩ := decRun_R hd2
    exact pair_new_face h1' h2' (fun hj => hL (by simp [jLE, h3, h6, hj]))
      (fun hj => hR (by simp [jRE, h4, h5, hj]))

/-- **The new item of a stage branch has a face determined by the joined faces**, whatever the
gaps, once both branches exist. -/
theorem nw_face {g : ℕ} {L L' : Item d} {w : WWord d} {R R' : Item d} {E : List (Ev d)}
    {X X' : Item d} (h : nw g L w R E = some X) (h' : nw g L' w R' E = some X')
    (hL : jLE E = true → face L = face L') (hR : jRE E = true → face R = face R') :
    face X = face X' := by
  unfold nw at h h'
  cases hb : brOf w E with
  | none => simp [hb] at h
  | some br =>
    obtain ⟨hE, hc⟩ := brOf_spec hb
    subst hE
    simp only [hb, Option.bind_some] at h h'
    cases br with
    | fin es wi st mk =>
      simp only [nwBr, Option.some.injEq] at h h'
      rw [← h, ← h']
    | pair es wi sides rl rr E' =>
      simp only [brPre] at hc
      simp only [nwBr] at h h'
      simp only [brEvs, jLE_clean hc, jRE_clean hc] at hL hR
      exact nwPair_face h h' hL hR
    | tp es =>
      simp only [brPre] at hc
      simp only [brEvs, jRE_clean hc] at hR
      have hRR := hR (by simp [jRE, isJR])
      simp only [nwBr] at h h'
      split_ifs at h h'
      rcases R with ⟨a₁, b₁, att₁⟩ | x₁ <;> rcases R' with ⟨a₂, b₂, att₂⟩ | x₂ <;>
        simp [face, jw] at hRR
      · simp only [tpNew, Option.some.injEq] at h h'
        rw [← h, ← h']
        rfl
      · subst hRR
        rw [h] at h'
        rw [Option.some.inj h']
    | tm es p =>
      simp only [brPre] at hc
      simp only [brEvs, jLE_clean hc] at hL
      have hLL := hL (by simp [jLE, isJL])
      simp only [nwBr] at h h'
      split_ifs at h h'
      rcases L with ⟨a₁, b₁, att₁⟩ | x₁ <;> rcases L' with ⟨a₂, b₂, att₂⟩ | x₂ <;>
        simp [face, jw] at hLL
      · simp only [tmNew, Option.some.injEq] at h h'
        rw [← h, ← h']
        rfl
      · subst hLL
        rw [h] at h'
        rw [Option.some.inj h']

/-- **The new items of two related windows are related.** The first window is in position
(`1 ≤ w.s`, `StPos`, `1 ≤ R.lo`) unless `k = 0`. -/
theorem nw_face_shift (k : ℕ) {g : ℕ} (hg : 1 ≤ g) {L L' : Item d} {w : WWord d}
    {R R' : Item d} {E : List (Ev d)} {X X' : Item d}
    (h : nw g L w R E = some X) (h' : nw g L' (shW k w) R' E = some X')
    (hpos : k = 0 ∨ (1 ≤ w.s ∧ w.StPos ∧ 1 ≤ R.lo))
    (hL : jLE E = true → FaceRel k L L') (hR : jRE E = true → FaceRel k R R') :
    FaceRel k X X' := by
  have hs : nw g (shI k L) (shW k w) (shI k R) E = some (shI k X) := by
    rcases hpos with rfl | ⟨h1, h2, h3⟩
    · simpa only [shI_zero, shW_zero] using h
    · rw [nw_sh k g L w R E hg h1 h2 h3, h]
      rfl
  have e := nw_face hs h' (fun hj => (face_shI k L).trans (hL hj).symm)
    (fun hj => (face_shI k R).trans (hR hj).symm)
  unfold FaceRel
  rw [← e, face_shI]

/-! ## The focus of related work lists -/

private theorem forall₂_append_left {α β : Type*} {Rel : α → β → Prop} :
    ∀ {xs₁ xs₂ : List α} {ys : List β}, List.Forall₂ Rel (xs₁ ++ xs₂) ys →
      ∃ ys₁ ys₂, ys = ys₁ ++ ys₂ ∧ List.Forall₂ Rel xs₁ ys₁ ∧ List.Forall₂ Rel xs₂ ys₂
  | [], _, ys, h => ⟨[], ys, rfl, .nil, h⟩
  | x :: xs₁, xs₂, ys, h => by
    cases ys with
    | nil => cases h
    | cons y ys =>
      obtain ⟨h1, h2⟩ := List.forall₂_cons.mp h
      obtain ⟨ys₁, ys₂, rfl, h3, h4⟩ := forall₂_append_left (xs₁ := xs₁) h2
      exact ⟨y :: ys₁, ys₂, rfl, .cons h1 h3, h4⟩

private theorem forall₂_mem_right {α β : Type*} {Rel : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ Rel xs ys → ∀ {y : β}, y ∈ ys → ∃ x ∈ xs, Rel x y
  | _, _, .nil, _, hy => absurd hy List.not_mem_nil
  | _, _, .cons hab h, _, hy => by
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨x, hx, hr⟩ := forall₂_mem_right h hy
      exact ⟨x, List.mem_cons_of_mem _ hx, hr⟩

/-- Related work lists have related focus windows. -/
theorem focus_rel {k : ℕ} {xs ys : List (Item d)} (h : List.Forall₂ (FaceRel k) xs ys)
    {pre post : List (Item d)} {left right : Item d} {w : WWord d}
    (hf : focus xs = some (pre, left, w, right, post)) :
    ∃ pre' left' right' post', focus ys = some (pre', left', shW k w, right', post') ∧
      List.Forall₂ (FaceRel k) pre pre' ∧ FaceRel k left left' ∧ FaceRel k right right' ∧
      List.Forall₂ (FaceRel k) post post' := by
  obtain ⟨he, hu, hr⟩ := focus_spec hf
  rw [he] at h
  obtain ⟨ys₁, ys₂, rfl, h1, h2⟩ := forall₂_append_left h
  rcases ys₂ with _ | ⟨l', _ | ⟨y, _ | ⟨r', post'⟩⟩⟩
  · cases h2
  · cases (List.forall₂_cons.mp h2).2
  · cases (List.forall₂_cons.mp (List.forall₂_cons.mp h2).2).2
  obtain ⟨hl, h3⟩ := List.forall₂_cons.mp h2
  obtain ⟨hy, h4⟩ := List.forall₂_cons.mp h3
  obtain ⟨hrr, h5⟩ := List.forall₂_cons.mp h4
  have hy' := faceRel_wd hy
  subst hy'
  refine ⟨ys₁, l', r', post', P3.Cut.focus_of (by simpa using hu) ?_, h1, hl, hrr, h5⟩
  intro z hz
  rcases List.mem_cons.mp hz with rfl | hz
  · rw [faceRel_isUnf hrr]
    exact hr right List.mem_cons_self
  · obtain ⟨z₀, hz₀, hzz⟩ := forall₂_mem_right h5 hz
    rw [faceRel_isUnf hzz]
    exact hr z₀ (List.mem_cons_of_mem _ hz₀)

/-! ## Decoding a local move -/

private theorem three_eq {x y z L Y R : Item d} {pre post : List (Item d)}
    (h : [x, y, z] = pre ++ L :: Y :: R :: post) :
    pre = [] ∧ post = [] ∧ x = L ∧ y = Y ∧ z = R := by
  have hl := congrArg List.length h
  simp only [List.length_cons, List.length_nil, List.length_append] at hl
  have h1 : pre = [] := List.eq_nil_of_length_eq_zero (by omega)
  have h2 : post = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst h1 h2
  simp only [List.nil_append, List.cons.injEq, and_true] at h
  exact ⟨rfl, rfl, h.1, h.2.1, h.2.2⟩

/-- **A successful local move**: the focus of the work list, the reinstalled neighbours, the
new item, the event block and the right gap of the step. -/
theorem localMove_spec {g : ℕ} {work : List (Item d)} {s : CA2.Step} {q : D3.Move d}
    (h : D4.localMove g work s = some q) :
    ∃ left right : Item d, focus work = some (q.pre, left, q.word, right, q.post) ∧
      q.left = D4.neighbour (D4.frontier s) 0 left ∧
      q.right = D4.neighbour (D4.frontier s) 3 right ∧
      nw g q.left q.word q.right q.events = some q.result ∧
      q.events.flatMap D3.eventTape = D4.events s ∧
      q.gapR = (D4.frontier s)[9]?.getD 0 := by
  unfold D4.localMove at h
  cases hf : focus work with
  | none => simp [hf] at h
  | some z =>
    obtain ⟨pre, left, w, right, post⟩ := z
    simp only [hf, Option.bind_eq_bind, Option.bind_some] at h
    obtain ⟨b, hb, hq⟩ := Option.bind_eq_some_iff.mp h
    simp only [pure, Option.some.injEq] at hq
    subst hq
    have hmem := List.mem_of_find?_eq_some hb
    have htest := List.find?_some hb
    simp only [decide_eq_true_eq] at htest
    obtain ⟨hF, -, hy⟩ := P3.Coordinates.move_focus
      (l := ⟨[D4.neighbour (D4.frontier s) 0 left, .wd w, D4.neighbour (D4.frontier s) 3 right],
        fun _ _ => 0, []⟩) hmem
    obtain ⟨-, -, h1, h2, h3⟩ := three_eq (focus_spec hF).1
    have h2' : w = b.word := Item.wd.inj h2
    refine ⟨left, right, ?_, h1.symm, h3.symm, hy, htest.2.1, htest.2.2.2.1⟩
    rw [← h2']

end CritFPTAS.CA1V2J.P22.K.A1.P2
end
