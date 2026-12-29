import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P21_alt_agy_Setup
import CritFPTAS.CA1V2_P21_alt_agy_Scalar
import CritFPTAS.CA1V2_P21_Tracks
import CritFPTAS.CA1V2_P21_Transport
import CritFPTAS.CA1V2_P7_Matching
import CritFPTAS.CA1V2_P7_Restriction
import CritFPTAS.CA1V2_P7_Shuffle
import CritFPTAS.CA1V2_P7_Frontier
import CritFPTAS.CA1V2_P4
import CritFPTAS.CA1V2_P3_Setup
import CritFPTAS.CA1V2_P23_Run

/-!
# CA-1 v2, P21 (altAgy). Local replay invariance across separated cuts

Proves `SameRecord` (on exterior blocks `C ∈ U ++ V`) and `SameInterval` (on the
isolated free block `B`) across any `Slice.Cut`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P21.altAgy
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words SC.Phi.N.lemmaB_inj_aux P8 P21
open P21.Path P21.Slice P21.Transport
open P7.Shuffle (Corresponds Tracks)
open private P4.Apart P4.accounts from CritFPTAS.CA1V2_P4
open private Gap.single_region from CritFPTAS.CA1V2_P21_Gap

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {d m t : ℕ}

/-! ### 1. Step correspondence and lock-step `localLayer` comparison -/

section StepComparison

structure StepRel (r q : D3.Move d) : Prop where
  issuer : q.word = r.word
  same : q.events = r.events
  left : jLE r.events = true → ∀ v, r.left = .wd v ↔ q.left = .wd v
  right : jRE r.events = true → ∀ v, r.right = .wd v ↔ q.right = .wd v
  output : ∀ v, r.result = .wd v ↔ q.result = .wd v

lemma StepRel.refl (r : D3.Move d) : StepRel r r :=
  ⟨rfl, rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ => Iff.rfl⟩

lemma StepRel.of_corresponds {b : D4.Block d} {r q : D3.Move d} (h : Corresponds b r q) :
    StepRel r q :=
  ⟨h.issuer, h.same, fun hj => (h.left hj).1, fun hj => (h.right hj).1, h.output⟩

def LayerEq (l₁ l₂ : D3.Layer d) : Prop :=
  l₁.free = l₂.free ∧ l₁.frozen.map Prod.snd = l₂.frozen.map Prod.snd

lemma LayerEq.refl (l : D3.Layer d) : LayerEq l l := ⟨rfl, rfl⟩

lemma layerEq_applyMove {l₁ l₂ : D3.Layer d} (hl : LayerEq l₁ l₂)
    {z₁ z₂ : Path.Choice d} (hst : Path.stamp z₁ = Path.stamp z₂)
    {q₁ q₂ : D3.Move d} (h₁ : StepRel z₁.1 q₁) (h₂ : StepRel z₂.1 q₂) :
    LayerEq (l₁.applyMove q₁) (l₂.applyMove q₂) := by
  have hw : z₁.1.word = z₂.1.word := congrArg (fun u => u.1) hst
  have he : z₁.1.events = z₂.1.events := congrArg (fun u => u.2.1) hst
  have hy : z₁.1.result = z₂.1.result := congrArg (fun u => u.2.2.1) hst
  have hL : jLE z₁.1.events = true → z₁.1.left = z₂.1.left := by
    intro hj
    have h4 := congrArg (fun u => u.2.2.2.1) hst
    simp only [Path.stamp, hj, he ▸ hj, ↓reduceIte, Option.some.injEq] at h4
    exact h4
  have hR : jRE z₁.1.events = true → z₁.1.right = z₂.1.right := by
    intro hj
    have h5 := congrArg (fun u => u.2.2.2.2) hst
    simp only [Path.stamp, hj, he ▸ hj, ↓reduceIte, Option.some.injEq] at h5
    exact h5
  have hqw : q₁.word = q₂.word := h₁.issuer.trans (hw.trans h₂.issuer.symm)
  have hqe : q₁.events = q₂.events := h₁.same.trans (he.trans h₂.same.symm)
  have hqL : jLE q₁.events = true → ∀ v, q₁.left = .wd v ↔ q₂.left = .wd v := by
    intro hj v
    have hj1 : jLE z₁.1.events = true := h₁.same ▸ hj
    have hj2 : jLE z₂.1.events = true := he ▸ hj1
    rw [← h₁.left hj1 v, hL hj1, h₂.left hj2 v]
  have hqR : jRE q₁.events = true → ∀ v, q₁.right = .wd v ↔ q₂.right = .wd v := by
    intro hj v
    have hj1 : jRE z₁.1.events = true := h₁.same ▸ hj
    have hj2 : jRE z₂.1.events = true := he ▸ hj1
    rw [← h₁.right hj1 v, hR hj1, h₂.right hj2 v]
  have hnb : ∀ (j : Bool) (a₁ a₂ : Item d),
      (j = true → ∀ v, a₁ = .wd v ↔ a₂ = .wd v) →
      l₁.neighbor j a₁ = l₂.neighbor j a₂ := by
    intro j a₁ a₂ ha
    cases j with
    | false => rfl
    | true =>
      cases a₁ with
      | ob =>
        cases a₂ with
        | ob => rfl
        | wd v => cases (ha rfl v).mpr rfl
      | wd v =>
        rw [(ha rfl v).mp rfl]
        simp only [D3.Layer.neighbor, hl.1]
  have hprod : l₁.product q₁ = l₂.product q₂ := by
    simp only [D3.Layer.product, D3.Move.runs, hqw, hqe, hl.1,
      hnb (jLE q₂.events) q₁.left q₂.left (hqe ▸ hqL),
      hnb (jRE q₂.events) q₁.right q₂.right (hqe ▸ hqR)]
  have hqout : ∀ v, q₁.result = .wd v ↔ q₂.result = .wd v := by
    intro v
    rw [← h₁.output v, hy, h₂.output v]
  unfold D3.Layer.applyMove
  cases hr₁ : q₁.result with
  | wd v =>
    rw [(hqout v).mp hr₁]
    exact ⟨by simp only [hl.1, hprod], hl.2⟩
  | ob =>
    cases hr₂ : q₂.result with
    | wd v =>
      have := (hqout v).mpr hr₂
      rw [hr₁] at this
      cases this
    | ob =>
      refine ⟨hl.1, ?_⟩
      simp only [List.map_cons, hprod, hl.2]

inductive FoldRun (g : ℕ) : D3.Layer d → List Step → List (D3.Move d) → D3.Layer d → Prop
  | nil (l : D3.Layer d) : FoldRun g l [] [] l
  | snoc {l₀ l : D3.Layer d} {ss : List Step} {ms : List (D3.Move d)}
      (prev : FoldRun g l₀ ss ms l) {s : Step} {q : D3.Move d}
      (hq : D4.localMove g l.work s = some q) :
      FoldRun g l₀ (ss ++ [s]) (ms ++ [q]) (l.applyMove q)

lemma FoldRun.foldlM {g : ℕ} {l₀ l : D3.Layer d} {ss : List Step} {ms : List (D3.Move d)}
    (h : FoldRun g l₀ ss ms l) :
    ss.foldlM (fun v s => (D4.localMove g v.work s).map v.applyMove) l₀ = some l := by
  induction h with
  | nil => rfl
  | snoc prev hq ih =>
    rw [List.foldlM_append, ih]
    simp [List.foldlM_cons, List.foldlM_nil, hq]

lemma foldRun_layerEq {g : ℕ} {l₀ l₁ l₂ : D3.Layer d}
    {ss₁ ss₂ : List Step} {ms₁ ms₂ : List (D3.Move d)}
    {zs₁ zs₂ : List (Path.Choice d)}
    (hf₁ : FoldRun g l₀ ss₁ ms₁ l₁) (hf₂ : FoldRun g l₀ ss₂ ms₂ l₂)
    (hr₁ : List.Forall₂ (fun z q => StepRel z.1 q) zs₁ ms₁)
    (hr₂ : List.Forall₂ (fun z q => StepRel z.1 q) zs₂ ms₂)
    (hst : zs₁.map Path.stamp = zs₂.map Path.stamp) :
    LayerEq l₁ l₂ := by
  have hgen : ∀ (k₁ k₂ : D3.Layer d), LayerEq k₁ k₂ →
      ∀ (as₁ as₂ : List (D3.Move d)) (bs₁ bs₂ : List (Path.Choice d)),
      List.Forall₂ (fun z q => StepRel z.1 q) bs₁ as₁ →
      List.Forall₂ (fun z q => StepRel z.1 q) bs₂ as₂ →
      bs₁.map Path.stamp = bs₂.map Path.stamp →
      LayerEq (as₁.foldl D3.Layer.applyMove k₁) (as₂.foldl D3.Layer.applyMove k₂) := by
    intro k₁ k₂ hk as₁
    induction as₁ generalizing k₁ k₂ with
    | nil =>
      intro as₂ bs₁ bs₂ h1 h2 hs
      cases h1
      cases h2
      · exact hk
      · simp at hs
    | cons q₁ as₁ ih =>
      intro as₂ bs₁ bs₂ h1 h2 hs
      cases h1 with
      | cons hq₁ h1' =>
        cases h2 with
        | nil => simp at hs
        | cons hq₂ h2' =>
          simp only [List.map_cons, List.cons.injEq] at hs
          simp only [List.foldl_cons]
          exact ih _ _ (layerEq_applyMove hk hs.1 hq₁ hq₂) _ _ _ h1' h2' hs.2
  have hfold : ∀ {a b : D3.Layer d} {ss : List Step} {ms : List (D3.Move d)},
      FoldRun g a ss ms b → b = ms.foldl D3.Layer.applyMove a := by
    intro a b ss ms h
    induction h with
    | nil => rfl
    | snoc _ _ ih => rw [List.foldl_append, ← ih]; rfl
  have hl₁ := hfold hf₁
  have hl₂ := hfold hf₂
  rw [hl₁, hl₂]
  exact hgen l₀ l₀ (LayerEq.refl l₀) ms₁ ms₂ zs₁ zs₂ hr₁ hr₂ hst

def tableValueHist (Q : Quadrature d m) (L : Plan d) (p : Par) (x : Instc d)
    (w : Word d x.t) (ρ : Fin x.t → Fin m) (h : Replay d x.t) : Option (D3.Spins d → ℝ) :=
  (D4.localLayer Q L.block.g p.R (D3.draw w ρ) h).map fun l θ =>
    ((words h.work).map fun v => l.free v θ).prod *
    (l.frozen.map fun z => z.2 θ).prod

lemma tableValueHist_eq {Q : Quadrature d m} {L : Plan d} {p : Par} {x : Instc d}
    {w : Word d x.t} {ρ : Fin x.t → Fin m} {h₁ h₂ : Replay d x.t}
    {l₁ l₂ : D3.Layer d}
    (hw : h₁.work = h₂.work)
    (hl₁ : D4.localLayer Q L.block.g p.R (D3.draw w ρ) h₁ = some l₁)
    (hl₂ : D4.localLayer Q L.block.g p.R (D3.draw w ρ) h₂ = some l₂)
    (heq : LayerEq l₁ l₂) :
    tableValueHist Q L p x w ρ h₁ = tableValueHist Q L p x w ρ h₂ := by
  unfold tableValueHist
  rw [hl₁, hl₂, hw]
  simp only [Option.map_some, Option.some.injEq]
  funext θ
  congr 1
  · congr 1
    exact List.map_congr_left fun v _ => congrFun (congrFun heq.1 v) θ
  · congr 1
    have hmap : (l₁.frozen.map fun z => z.2 θ) = (l₁.frozen.map Prod.snd).map fun f => f θ := by
      rw [List.map_map]; rfl
    have hmap₂ : (l₂.frozen.map fun z => z.2 θ) = (l₂.frozen.map Prod.snd).map fun f => f θ := by
      rw [List.map_map]; rfl
    rw [hmap, hmap₂, heq.2]

end StepComparison

/-! ### 2. Lock-step `FoldRun` along `Path.perform` and clean single blocks -/

section PerformFolds

open D3 P3

lemma perform_steps (g : ℕ) (P : Finset ℕ) (a : Replay d t) (q : List (Path.Choice d)) :
    (Path.perform g P a q).steps =
      a.steps ++ q.map fun z => z.1.record g (insert 0 (insert t P)) z.2 := by
  induction q generalizing a with
  | nil => simp [Path.perform]
  | cons z q ih =>
    change (Path.perform g P (D3.advance g P a z.1 z.2) q).steps = _
    rw [ih (D3.advance g P a z.1 z.2)]
    simp [D3.advance, List.append_assoc]

private lemma route_snoc {g : ℕ} {xs ys : List (Item d)} {q : List (Path.Choice d)}
    {z : Path.Choice d} (h : Path.Route g xs (q ++ [z]) ys) :
    ∃ mid, Path.Route g xs q mid ∧ z ∈ (D3.moves g mid).zipIdx ∧ ys = z.1.work := by
  induction q generalizing xs with
  | nil =>
    cases h with
    | cons hm hr =>
      cases hr
      exact ⟨xs, .nil xs, hm, rfl⟩
  | cons u q ih =>
    cases h with
    | cons hm hr =>
      obtain ⟨mid, hq, hz, rfl⟩ := ih hr
      exact ⟨mid, .cons hm hq, hz, rfl⟩

private lemma perform_layer {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    {s : P3.Cut.Recipe d x.t} (hs : s.Valid) {q : List (Path.Choice d)} {ys : List (Item d)}
    (hr : Path.Route L.block.g (start L p x (permanents x.P w) s.src).work q ys) :
    Path.perform L.block.g (permanents x.P w) (start L p x (permanents x.P w) s.src) q ∈
      P3.layer L p x w q.length := by
  induction q using List.reverseRecOn generalizing ys with
  | nil =>
    exact List.mem_map.mpr ⟨s.src, hs.mem, rfl⟩
  | append_singleton q z ih =>
    obtain ⟨mid, hq, hz, rfl⟩ := route_snoc hr
    have hprev := ih hq
    have hw : (Path.perform L.block.g (permanents x.P w)
        (start L p x (permanents x.P w) s.src) q).work = mid := hq.work _
    have hzm : z.1 ∈ D3.moves L.block.g mid := P3.Cut.branch_mem hz
    have hunf : unfinishedAny mid = true := by
      obtain ⟨hf, _, _⟩ := P3.Coordinates.move_focus (l := ⟨mid, fun _ _ => 0, []⟩) hzm
      obtain ⟨he, hv, _⟩ := focus_spec hf
      change mid = _ at he
      exact List.any_eq_true.mpr ⟨.wd z.1.word, by rw [he]; simp, hv⟩
    rw [List.length_append, List.length_singleton, P3.layer_succ]
    refine List.mem_flatMap.mpr ⟨_, hprev, ?_⟩
    simp only [Path.perform, List.foldl_append, List.foldl_cons, List.foldl_nil]
    unfold reduce
    change _ ∈ if unfinishedAny (Path.perform L.block.g (permanents x.P w)
        (start L p x (permanents x.P w) s.src) q).work = true then _ else _
    rw [hw, if_pos hunf]
    exact List.mem_map.mpr ⟨z, hw.symm ▸ hz, rfl⟩

private lemma foldRun_of_perform (hd : 2 ≤ d) (Q : Quadrature d m) (L : Plan d) (p : Par)
    (x : Instc d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (w : Word d x.t) (ρ : Fin x.t → Fin m)
    {bs : List (D4.Block d)} {b : D4.Block d}
    (hsep : (bs.map D4.Block.span).Pairwise (P4.Apart L.block.g)) (hb : b ∈ bs)
    {s : P3.Cut.Recipe d x.t} (hs : s.Valid) {q : List (Path.Choice d)} {ys : List (Item d)}
    (hroute : Path.Route L.block.g (start L p x (permanents x.P w) s.src).work q ys)
    (hc : P7.Shuffle.Covers bs
      (Path.perform L.block.g (permanents x.P w) (start L p x (permanents x.P w) s.src) q)) :
    let a := Path.perform L.block.g (permanents x.P w) (start L p x (permanents x.P w) s.src) q
    let r := D4.restrictTo L.block.g p.R a b
    let l₀ := D3.initial Q (D3.draw w ρ)
      { D2.beginReplay L.block.g p.R (D4.blockers r) r.src with fixed := r.fixed }
    ∃ ms l, FoldRun L.block.g l₀ r.steps ms l ∧
      Tracks b a.work l.work ∧
      List.Forall₂ (fun z m => StepRel z.1 m)
        (q.filter fun z => D4.inside b.span z.1.word.s) ms := by
  let P := permanents x.P w
  let a₀ := start L p x P s.src
  have hP : ∀ i ∈ P, i ≤ x.t := P3.perm_bound x w
  have hgen : ∀ (q : List (Path.Choice d)) (ys : List (Item d)),
      Path.Route L.block.g a₀.work q ys →
      P7.Shuffle.Covers bs (Path.perform L.block.g P a₀ q) →
      let a := Path.perform L.block.g P a₀ q
      let r := D4.restrictTo L.block.g p.R a b
      let l₀ := D3.initial Q (D3.draw w ρ)
        { D2.beginReplay L.block.g p.R (D4.blockers r) r.src with fixed := r.fixed }
      ∃ ms l, FoldRun L.block.g l₀ r.steps ms l ∧
        Tracks b a.work l.work ∧
        List.Forall₂ (fun z m => StepRel z.1 m)
          (q.filter fun z => D4.inside b.span z.1.word.s) ms := by
    intro q
    induction q using List.reverseRecOn with
    | nil =>
      intro ys hrt hcov
      dsimp only [Path.perform, List.foldl_nil] at hcov ⊢
      have hr_steps : (D4.restrictTo L.block.g p.R a₀ b).steps = [] := rfl
      rw [hr_steps]
      refine ⟨[], _, .nil _, ?_, .nil⟩
      exact tracks_initial hs.mem (by omega) hP hsep hb hcov
    | append_singleton q z ih =>
      intro ys hrt hcov
      obtain ⟨mid, hq, hz, rfl⟩ := route_snoc hrt
      let a₁ := Path.perform L.block.g P a₀ q
      have ha₁_layer : a₁ ∈ P3.layer L p x w q.length := perform_layer hs hq
      have ha₂_layer : D3.advance L.block.g P a₁ z.1 z.2 ∈ P3.layer L p x w (q ++ [z]).length := by
        simpa [Path.perform, List.foldl_append, a₁] using perform_layer hs hrt
      have hwork₁ : a₁.work = mid := hq.work P
      have hzm : z.1 ∈ D3.moves L.block.g a₁.work := hwork₁ ▸ P3.Cut.branch_mem hz
      have hv := (P3.layer_valid p x L w hr hg ha₁_layer).1
      have hh := P7.Shuffle.swept_span (a := a₁) hd hg hv hzm
      have hcov₂ : P7.Shuffle.Covers bs (D3.advance L.block.g P a₁ z.1 z.2) := by
        simpa [Path.perform, List.foldl_append, a₁] using hcov
      obtain ⟨hcov₁, hu⟩ := P7.Shuffle.Covers.preimage hd hg hv
        (P4.accounts hd p x L w hr hg ha₁_layer)
        (P7.Stretch.bounds_layer hr hg ha₁_layer)
        (P7.Stretch.bounds_layer hr hg ha₂_layer) hzm hcov₂
      obtain ⟨ms, l, hfr, htr, hrel⟩ := ih mid hq hcov₁
      have hg' : 1 ≤ L.block.g := by omega
      have hr' := P7.Shuffle.visible_result hg' hsep hb hh hcov₂
      have hsame_r : ∀ (r₁ r₂ : Replay d x.t),
          r₁.src = r₂.src → r₁.fixed = r₂.fixed → r₁.boundary = r₂.boundary →
          D3.initial Q (D3.draw w ρ)
            { D2.beginReplay L.block.g p.R (D4.blockers r₁) r₁.src with fixed := r₁.fixed } =
          D3.initial Q (D3.draw w ρ)
            { D2.beginReplay L.block.g p.R (D4.blockers r₂) r₂.src with fixed := r₂.fixed } := by
        intro r₁ r₂ h1 h2 h3; simp [D4.blockers, h1, h2, h3]
      have hsame₀ : D3.initial Q (D3.draw w ρ)
            { D2.beginReplay L.block.g p.R (D4.blockers (D4.restrictTo L.block.g p.R
                (Path.perform L.block.g P a₀ (q ++ [z])) b))
              (D4.restrictTo L.block.g p.R (Path.perform L.block.g P a₀ (q ++ [z])) b).src
              with fixed := (D4.restrictTo L.block.g p.R (Path.perform L.block.g P a₀ (q ++ [z])) b).fixed } =
          D3.initial Q (D3.draw w ρ)
            { D2.beginReplay L.block.g p.R (D4.blockers (D4.restrictTo L.block.g p.R a₁ b))
              (D4.restrictTo L.block.g p.R a₁ b).src
              with fixed := (D4.restrictTo L.block.g p.R a₁ b).fixed } := by
        apply hsame_r <;> simp [Path.perform, List.foldl_append, D4.restrictTo, D4.blockers, D3.advance, a₁]
      have hsteps_eq : (D4.restrictTo L.block.g p.R (Path.perform L.block.g P a₀ (q ++ [z])) b).steps =
          (D4.restrictTo L.block.g p.R a₁ b).steps ++
          if D4.inside b.span z.1.word.s then
            [z.1.record L.block.g (insert 0 (insert x.t P)) z.2]
          else [] := by
        by_cases hi : D4.inside b.span z.1.word.s = true <;>
          simp [Path.perform, List.foldl_append, D4.restrictTo, D3.advance,
            List.filter_append, List.filter_cons, List.filter_nil, D3.Move.record, a₁, hi]
      have hwork_eq : (Path.perform L.block.g P a₀ (q ++ [z])).work = z.1.work := by
        simp [Path.perform, List.foldl_append, D3.advance]
      dsimp only
      rw [hsame₀, hsteps_eq, hwork_eq, List.filter_append, List.filter_cons, List.filter_nil]
      by_cases hsw : P7.Shuffle.swept b z.1 = true
      · have hin : D4.inside b.span z.1.word.s = true := hsw
        rw [if_pos hsw] at hr'
        simp only [hin, ↓reduceIte]
        obtain ⟨m, hm, hcor, htr'⟩ := htr.take hd hg (insert 0 (insert x.t P)) z.2 hv hzm hsw
          (P7.Shuffle.hull_inside hg' hsep hb hh hu hsw) hr'
        have hmw : (l.applyMove m).work = m.work := by unfold D3.Layer.applyMove; cases m.result <;> rfl
        refine ⟨ms ++ [m], l.applyMove m, hfr.snoc hm, hmw.symm ▸ htr', ?_⟩
        have htail : List.Forall₂ (fun z m => StepRel z.1 m) [z] [m] :=
          .cons (StepRel.of_corresponds hcor) .nil
        exact List.rel_append hrel htail
      · have hin : D4.inside b.span z.1.word.s = false := Bool.eq_false_iff.mpr hsw
        rw [if_neg hsw] at hr'
        simp only [hin, Bool.false_eq_true, ↓reduceIte, List.append_nil]
        exact ⟨ms, l, hfr, htr.skip hzm (P7.Shuffle.visible_skip hg' hsep hb hh hu hsw hv hzm) hr', hrel⟩
  exact hgen q ys hroute hc

private lemma foldRun_of_clean_single (hd : 2 ≤ d) (Q : Quadrature d m) (L : Plan d) (p : Par)
    (x : Instc d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (w : Word d x.t) (ρ : Fin x.t → Fin m)
    {B : D4.Block d} (hk : D4.kind B.terminal ≠ .wall) (gk : Grouped L p x ∅ [B]) :
    let u := Path.replayAt L p x ∅ gk.val
    let r := D4.restrictTo L.block.g p.R u B
    let l₀ := D3.initial Q (D3.draw w ρ)
      { D2.beginReplay L.block.g p.R (D4.blockers r) r.src with fixed := r.fixed }
    ∃ ms l, FoldRun L.block.g l₀ r.steps ms l ∧
      List.Forall₂ (fun z m => StepRel z.1 m) gk.val.2 ms := by
  let u := Path.replayAt L p x ∅ gk.val
  have hu : u ∈ finals L p x ∅ := Slice.final_mem gk.property.1
  have hB : [B] ∈ D4.group L.block.g u u.work [] := gk.property.2
  obtain ⟨v, hv⟩ : ∃ v, B.terminal = .wd v := by
    cases h : B.terminal with
    | ob => exact (hk (by rw [h]; rfl)).elim
    | wd v => exact ⟨v, rfl⟩
  obtain ⟨hwords, _, hclean, hcov⟩ := P23.single_free hd L p x hr hg hu hB hv
  obtain ⟨hstep, hfix⟩ := P23.clean_steps hd L p x hr hg hu hclean
  have hv_inv := (P23.sentinel_valid L p x hr hg (n := rounds L p x ∅) hu).1
  have hin : ∀ z ∈ words u.work, B.span.1 ≤ z.s ∧ z.e ≤ B.span.2 := by
    rw [hwords]
    have hgap := P3.Barrier.all_gaps hv_inv.gap hv_inv.lohi
    have hpw : (B.stretch ++ [v]).Pairwise (fun a b => a.e < b.s) := by
      rw [← hwords]
      clear hwords hcov hstep hfix
      generalize u.work = ys at hgap
      induction ys with
      | nil => simp [words]
      | cons a as ih =>
        obtain ⟨ha, has⟩ := List.pairwise_cons.mp hgap
        cases a with
        | ob => exact ih has
        | wd w₀ =>
          refine List.pairwise_cons.mpr ⟨fun z hz => ?_, ih has⟩
          obtain ⟨q, hq, hq'⟩ := List.mem_filterMap.mp hz
          cases q <;> simp at hq'
          subst z
          exact lt_of_le_of_lt (Nat.le_add_right ..) (ha _ hq)
    intro z hz
    have hl : B.span.1 ≤ z.s := by
      unfold D4.Block.span; rw [hv]
      cases hst : B.stretch with
      | nil => rw [hst] at hz; simp [List.mem_singleton.mp hz, Item.lo]
      | cons a as =>
        rw [hst, List.cons_append] at hz hpw
        change a.s ≤ z.s
        rcases List.mem_cons.mp hz with rfl | hz
        · exact le_rfl
        · have ha_le : a.s ≤ a.e := by
            have hm : Item.wd a ∈ u.work := by
              have : a ∈ words u.work := by rw [hwords, hst]; simp
              obtain ⟨q, hq, hq'⟩ := List.mem_filterMap.mp this
              cases q <;> simp at hq'; exact hq' ▸ hq
            exact hv_inv.lohi _ hm
          exact ha_le.trans ((List.pairwise_cons.mp hpw).1 z hz).le
    have hr' : z.e ≤ B.span.2 := by
      unfold D4.Block.span; rw [hv]; change z.e ≤ v.e
      rcases List.mem_append.mp hz with hz | hz
      · have hv_le : v.s ≤ v.e := by
          have hm : Item.wd v ∈ u.work := by
            have : v ∈ words u.work := by rw [hwords]; simp
            obtain ⟨q, hq, hq'⟩ := List.mem_filterMap.mp this
            cases q <;> simp at hq'; exact hq' ▸ hq
          exact hv_inv.lohi _ hm
        exact ((List.pairwise_append.mp hpw).2.2 z hz v List.mem_cons_self).le.trans hv_le
      · rw [List.mem_singleton.mp hz]
    exact ⟨hl, hr'⟩
  have hsite (i : ℕ) (h : ∃ z ∈ words u.work, i ∈ Icc z.s z.e) : D4.inside B.span i = true := by
    obtain ⟨z, hz, h⟩ := h
    obtain ⟨hl, hr'⟩ := hin z hz
    exact decide_eq_true ⟨hl.trans (mem_Icc.mp h).1, (mem_Icc.mp h).2.trans hr'⟩
  have hsrc : (D4.restrictTo L.block.g p.R u B).src = u.src :=
    P23.restrict_all (P23.sentinel_reach L p x hu).1 (fun i hi => hsite i (hcov i hi))
  have hsteps : (D4.restrictTo L.block.g p.R u B).steps = u.steps :=
    List.filter_eq_self.mpr (fun e he => hsite _ (hstep _ he))
  have hbl_u : D4.blockers u = insert 0 (insert x.t ∅) :=
    (P23.local_clean L p x hd hr hg hu hclean).1
  have hbl_r : insert 0 (insert x.t (D4.blockers (D4.restrictTo L.block.g p.R u B))) =
      insert 0 (insert x.t ∅) := by
    rw [P7.blockers_restrict, hbl_u]
    ext i; simp; tauto
  have hbeg_eq : D2.beginReplay L.block.g p.R (D4.blockers (D4.restrictTo L.block.g p.R u B))
      (D4.restrictTo L.block.g p.R u B).src = D2.beginReplay L.block.g p.R ∅ u.src := by
    simp only [D2.beginReplay, hsrc, hbl_r]
  obtain ⟨_, ys, hroute, _⟩ := (Path.mem_indices (L := L) (p := p) (x := x) (P := ∅)).mp gk.property.1
  have hu_steps : u.steps = gk.val.2.map fun z => z.1.record L.block.g (insert 0 (insert x.t ∅)) z.2 := by
    have h0 : (P3.Cut.seed L.block.g p.R ∅ gk.val.1).steps = [] := rfl
    have hp := perform_steps L.block.g ∅ (P3.Cut.seed L.block.g p.R ∅ gk.val.1) gk.val.2
    rw [h0, List.nil_append] at hp
    exact hp
  have hu_src : u.src = gk.val.1.src := Slice.source_eq L p x ∅ gk.val
  let l₀ := D3.initial Q (D3.draw w ρ)
    { D2.beginReplay L.block.g p.R (D4.blockers (D4.restrictTo L.block.g p.R u B))
      (D4.restrictTo L.block.g p.R u B).src with
      fixed := (D4.restrictTo L.block.g p.R u B).fixed }
  have hl₀_work : l₀.work = (start L p x ∅ gk.val.1.src).work := by
    change (D2.beginReplay L.block.g p.R (D4.blockers (D4.restrictTo L.block.g p.R u B))
      (D4.restrictTo L.block.g p.R u B).src).work = _
    rw [hbeg_eq, hu_src]; rfl
  dsimp only
  rw [hsteps, hu_steps]
  have hbuild : ∀ (q : List (Path.Choice d)) (ys : List (Item d)) (l : D3.Layer d),
      l.work = (start L p x ∅ gk.val.1.src).work →
      Path.Route L.block.g (start L p x ∅ gk.val.1.src).work q ys →
      ∃ l', FoldRun L.block.g l
        (q.map fun z => z.1.record L.block.g (insert 0 (insert x.t ∅)) z.2)
        (q.map Prod.fst) l' ∧ l'.work = ys := by
    intro q
    induction q using List.reverseRecOn with
    | nil =>
      intro ys l hlw hrt
      cases hrt
      exact ⟨l, .nil l, hlw⟩
    | append_singleton q z ih =>
      intro ys l hlw hrt
      obtain ⟨mid, hq, hz, rfl⟩ := route_snoc hrt
      obtain ⟨l', hfr, hlw'⟩ := ih mid l hlw hq
      have hloc : D4.localMove L.block.g l'.work
          (z.1.record L.block.g (insert 0 (insert x.t ∅)) z.2) = some z.1 :=
        hlw'.symm ▸ P7.local_move_self hd L.block.g z.2 (insert 0 (insert x.t ∅)) (P3.Cut.branch_mem hz)
      have hmw : (l'.applyMove z.1).work = z.1.work := by
        unfold D3.Layer.applyMove; cases z.1.result <;> rfl
      rw [List.map_append, List.map_singleton, List.map_append, List.map_singleton]
      exact ⟨l'.applyMove z.1, hfr.snoc hloc, hmw⟩
  obtain ⟨l', hfr, _⟩ := hbuild gk.val.2 ys l₀ hl₀_work hroute
  refine ⟨gk.val.2.map Prod.fst, l', hfr, ?_⟩
  rw [List.forall₂_map_right_iff]
  exact List.forall₂_iff_get.mpr ⟨rfl, fun i _ _ => StepRel.refl _⟩

end PerformFolds

/-! ### 3. Table, record, and interval equality across a separated cut -/

section CutEquality

theorem tableValueHist_exterior (hd : 2 ≤ d) (Q : Quadrature d m) (L : Plan d) (p : Par)
    (x : Instc d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (w : Word d x.t) (ρ : Fin x.t → Fin m)
    {U V : List (D4.Block d)} {B C : D4.Block d}
    (hfits : Gap.Fits L.block.g (permanents x.P w) U B V) (hC : C ∈ U ++ V)
    (gi : Grouped L p x (permanents x.P w) (U ++ B :: V))
    (gj : Grouped L p x (permanents x.P w) (U ++ V))
    (gk : Grouped L p x ∅ [B])
    (hcut : Slice.Cut L p x (permanents x.P w) B gi.val gj.val gk.val) :
    tableValueHist Q L p x w ρ
      (D4.restrictTo L.block.g p.R (Path.replayAt L p x (permanents x.P w) gi.val) C) =
    tableValueHist Q L p x w ρ
      (D4.restrictTo L.block.g p.R (Path.replayAt L p x (permanents x.P w) gj.val) C) := by
  let P := permanents x.P w
  let a := Path.replayAt L p x P gi.val
  let b := Path.replayAt L p x P gj.val
  have ha_fin : a ∈ finals L p x P := Slice.final_mem gi.property.1
  have hb_fin : b ∈ finals L p x P := Slice.final_mem gj.property.1
  obtain ⟨la, hla, _⟩ := P3.layer_replay Q L p x w ρ (rounds L p x P) ha_fin
  obtain ⟨lb, hlb, _⟩ := P3.layer_replay Q L p x w ρ (rounds L p x P) hb_fin
  have halloc_a := P7.Shuffle.allocate hd hr hg Q ρ ha_fin hla gi.property.2
  have halloc_b := P7.Shuffle.allocate hd hr hg Q ρ hb_fin hlb gj.property.2
  have hcov_a := halloc_a.covers_work hd hr hg ha_fin gi.property.2
  have hcov_b := halloc_b.covers_work hd hr hg hb_fin gj.property.2
  obtain ⟨hsi, _, hri, _⟩ := (Path.mem_indices (L := L) (p := p) (x := x) (P := P)).mp gi.property.1
  obtain ⟨hsj, _, hrj, _⟩ := (Path.mem_indices (L := L) (p := p) (x := x) (P := P)).mp gj.property.1
  have hCin : C ∈ U ++ B :: V := by
    rcases List.mem_append.mp hC with hU | hV
    · exact List.mem_append_left _ hU
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ hV)
  obtain ⟨ms₁, l₁, hfr₁, _, hrel₁⟩ :=
    foldRun_of_perform hd Q L p x hr hg w ρ halloc_a.sorted hCin hsi hri hcov_a
  obtain ⟨ms₂, l₂, hfr₂, _, hrel₂⟩ :=
    foldRun_of_perform hd Q L p x hr hg w ρ halloc_b.sorted hC hsj hrj hcov_b
  have hdisj : Disjoint (Icc C.span.1 C.span.2) (Icc B.span.1 B.span.2) := by
    apply disjoint_left.mpr
    intro k hk1 hk2
    rw [mem_Icc] at hk1 hk2
    rcases List.mem_append.mp hC with hU | hV
    · have := hfits.2.1 C hU; omega
    · have := hfits.2.2 C hV; omega
  have hext : Transport.changeTape b (D4.restrictTo L.block.g p.R a C) =
      D4.restrictTo L.block.g p.R b C := Transport.exterior hcut hdisj
  have hinit_eq : D3.initial Q (D3.draw w ρ)
      { D2.beginReplay L.block.g p.R (D4.blockers (D4.restrictTo L.block.g p.R a C))
          (D4.restrictTo L.block.g p.R a C).src with
        fixed := (D4.restrictTo L.block.g p.R a C).fixed } =
      D3.initial Q (D3.draw w ρ)
      { D2.beginReplay L.block.g p.R (D4.blockers (D4.restrictTo L.block.g p.R b C))
          (D4.restrictTo L.block.g p.R b C).src with
        fixed := (D4.restrictTo L.block.g p.R b C).fixed } := by
    have h1 : (D4.restrictTo L.block.g p.R b C).src = (D4.restrictTo L.block.g p.R a C).src := by
      rw [← hext]; rfl
    have h2 : (D4.restrictTo L.block.g p.R b C).fixed = (D4.restrictTo L.block.g p.R a C).fixed := by
      rw [← hext]; rfl
    have h3 : (D4.restrictTo L.block.g p.R b C).boundary = (D4.restrictTo L.block.g p.R a C).boundary := by
      rw [← hext]; rfl
    simp only [D4.blockers, h1, h2, h3]
  have hst : (gi.val.2.filter fun z => D4.inside C.span z.1.word.s).map Path.stamp =
      (gj.val.2.filter fun z => D4.inside C.span z.1.word.s).map Path.stamp := by
    have hfilter_map : ∀ (qs : List (Path.Choice d)) (S : D2.Span),
        (qs.filter fun z => D4.inside S z.1.word.s).map Path.stamp =
        (qs.map Path.stamp).filter (Path.internal S.1 S.2) := by
      intro qs S
      rw [List.filter_map]; rfl
    rw [hfilter_map, hfilter_map]
    have hproj := hcut.project.external_eq
    change ((gi.val.2.map Path.stamp).filter fun z => !Path.internal B.span.1 B.span.2 z) =
      gj.val.2.map Path.stamp at hproj
    rw [← hproj, List.filter_filter]
    apply List.filter_congr
    intro z _
    symm
    rw [Bool.and_eq_left_iff_imp]
    intro hC'
    simp only [Path.internal, D4.inside, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not] at hC' ⊢
    intro hB'
    exact disjoint_left.mp hdisj (mem_Icc.mpr hC') (mem_Icc.mpr hB')
  have hfr₂' : FoldRun L.block.g
      (D3.initial Q (D3.draw w ρ)
        { D2.beginReplay L.block.g p.R (D4.blockers (D4.restrictTo L.block.g p.R a C))
            (D4.restrictTo L.block.g p.R a C).src with
          fixed := (D4.restrictTo L.block.g p.R a C).fixed })
      (D4.restrictTo L.block.g p.R b C).steps ms₂ l₂ := hinit_eq.symm ▸ hfr₂
  have hleq := foldRun_layerEq hfr₁ hfr₂' hrel₁ hrel₂ hst
  exact tableValueHist_eq rfl hfr₁.foldlM hfr₂.foldlM hleq

theorem tableValueHist_internal (hd : 2 ≤ d) (Q : Quadrature d m) (L : Plan d) (p : Par)
    (x : Instc d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (w : Word d x.t) (ρ : Fin x.t → Fin m)
    {U V : List (D4.Block d)} {B : D4.Block d}
    (hk : D4.kind B.terminal ≠ .wall)
    (hfits : Gap.Fits L.block.g (permanents x.P w) U B V)
    (gi : Grouped L p x (permanents x.P w) (U ++ B :: V))
    (gj : Grouped L p x (permanents x.P w) (U ++ V))
    (gk : Grouped L p x ∅ [B])
    (hcut : Slice.Cut L p x (permanents x.P w) B gi.val gj.val gk.val) :
    tableValueHist Q L p x w ρ
      (D4.restrictTo L.block.g p.R (Path.replayAt L p x (permanents x.P w) gi.val) B) =
    tableValueHist Q L p x w ρ
      (D4.restrictTo L.block.g p.R (Path.replayAt L p x ∅ gk.val) B) := by
  let P := permanents x.P w
  let a := Path.replayAt L p x P gi.val
  let u := Path.replayAt L p x ∅ gk.val
  have ha_fin : a ∈ finals L p x P := Slice.final_mem gi.property.1
  obtain ⟨la, hla, _⟩ := P3.layer_replay Q L p x w ρ (rounds L p x P) ha_fin
  have halloc_a := P7.Shuffle.allocate hd hr hg Q ρ ha_fin hla gi.property.2
  have hcov_a := halloc_a.covers_work hd hr hg ha_fin gi.property.2
  obtain ⟨hsi, _, hri, _⟩ := (Path.mem_indices (L := L) (p := p) (x := x) (P := P)).mp gi.property.1
  have hBin : B ∈ U ++ B :: V := List.mem_append_right _ List.mem_cons_self
  obtain ⟨ms₁, l₁, hfr₁, _, hrel₁⟩ :=
    foldRun_of_perform hd Q L p x hr hg w ρ halloc_a.sorted hBin hsi hri hcov_a
  obtain ⟨ms₂, l₂, hfr₂, hrel₂⟩ := foldRun_of_clean_single hd Q L p x hr hg w ρ hk gk
  have hclear : Transport.Clear L.block.g x.t P B := by
    have hreg := Gap.single_region hd hr hg hk gk
    have hz := hreg.zone
    intro k hkP
    simp only [P3.Cut.blockers, mem_insert] at hkP
    rcases hkP with rfl | rfl | hkP
    · have := hz.west; omega
    · exact Or.inr (lt_of_lt_of_le hz.east hz.bound)
    · exact hfits.1 k hkP
  have hint : Transport.changeTape u (D4.restrictTo L.block.g p.R a B) =
      D4.restrictTo L.block.g p.R u B := Transport.internal hcut hclear
  have hinit_eq : D3.initial Q (D3.draw w ρ)
      { D2.beginReplay L.block.g p.R (D4.blockers (D4.restrictTo L.block.g p.R a B))
          (D4.restrictTo L.block.g p.R a B).src with
        fixed := (D4.restrictTo L.block.g p.R a B).fixed } =
      D3.initial Q (D3.draw w ρ)
      { D2.beginReplay L.block.g p.R (D4.blockers (D4.restrictTo L.block.g p.R u B))
          (D4.restrictTo L.block.g p.R u B).src with
        fixed := (D4.restrictTo L.block.g p.R u B).fixed } := by
    have h1 : (D4.restrictTo L.block.g p.R u B).src = (D4.restrictTo L.block.g p.R a B).src := by
      rw [← hint]; rfl
    have h2 : (D4.restrictTo L.block.g p.R u B).fixed = (D4.restrictTo L.block.g p.R a B).fixed := by
      rw [← hint]; rfl
    have h3 : (D4.restrictTo L.block.g p.R u B).boundary = (D4.restrictTo L.block.g p.R a B).boundary := by
      rw [← hint]; rfl
    simp only [D4.blockers, h1, h2, h3]
  have hst : (gi.val.2.filter fun z => D4.inside B.span z.1.word.s).map Path.stamp =
      gk.val.2.map Path.stamp := by
    have hfilter_map :
        (gi.val.2.filter fun z => D4.inside B.span z.1.word.s).map Path.stamp =
        (gi.val.2.map Path.stamp).filter (Path.internal B.span.1 B.span.2) := by
      rw [List.filter_map]; rfl
    rw [hfilter_map]
    exact hcut.project.internal_eq
  have hfr₂' : FoldRun L.block.g
      (D3.initial Q (D3.draw w ρ)
        { D2.beginReplay L.block.g p.R (D4.blockers (D4.restrictTo L.block.g p.R a B))
            (D4.restrictTo L.block.g p.R a B).src with
          fixed := (D4.restrictTo L.block.g p.R a B).fixed })
      (D4.restrictTo L.block.g p.R u B).steps ms₂ l₂ := hinit_eq.symm ▸ hfr₂
  have hleq := foldRun_layerEq hfr₁ hfr₂' hrel₁ hrel₂ hst
  exact tableValueHist_eq rfl hfr₁.foldlM hfr₂.foldlM hleq

theorem sameRecord_of_cut_exterior (hd : 2 ≤ d) (Q : Quadrature d m) (L : Plan d) (p : Par)
    (x : Instc d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (w : Word d x.t) (ρ : Fin x.t → Fin m)
    {U V : List (D4.Block d)} {B C : D4.Block d}
    (hfits : Gap.Fits L.block.g (permanents x.P w) U B V) (hC : C ∈ U ++ V)
    (gi : Grouped L p x (permanents x.P w) (U ++ B :: V))
    (gj : Grouped L p x (permanents x.P w) (U ++ V))
    (gk : Grouped L p x ∅ [B])
    (hcut : Slice.Cut L p x (permanents x.P w) B gi.val gj.val gk.val)
    {I : Part d x.t}
    (hI : I.hist = D4.restrictTo L.block.g p.R (Path.replayAt L p x (permanents x.P w) gi.val) C) :
    SameRecord Q L p x w ρ I (Transport.part (Path.replayAt L p x (permanents x.P w) gj.val) I) := by
  have hdisj : Disjoint (Icc C.span.1 C.span.2) (Icc B.span.1 B.span.2) := by
    apply disjoint_left.mpr
    intro k hk1 hk2
    rw [mem_Icc] at hk1 hk2
    rcases List.mem_append.mp hC with hU | hV
    · have := hfits.2.1 C hU; omega
    · have := hfits.2.2 C hV; omega
  have hext := Transport.exterior hcut hdisj
  have htab : tableValue Q L p x w ρ I =
      tableValue Q L p x w ρ (Transport.part (Path.replayAt L p x (permanents x.P w) gj.val) I) := by
    change tableValueHist Q L p x w ρ I.hist =
      tableValueHist Q L p x w ρ (Transport.changeTape (Path.replayAt L p x (permanents x.P w) gj.val) I.hist)
    rw [hI, hext]
    exact tableValueHist_exterior hd Q L p x hr hg w ρ hfits hC gi gj gk hcut
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, htab⟩

theorem sameRecord_of_cut_internal (hd : 2 ≤ d) (Q : Quadrature d m) (L : Plan d) (p : Par)
    (x : Instc d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (w : Word d x.t) (ρ : Fin x.t → Fin m)
    {U V : List (D4.Block d)} {B : D4.Block d}
    (hk : D4.kind B.terminal ≠ .wall)
    (hfits : Gap.Fits L.block.g (permanents x.P w) U B V)
    (gi : Grouped L p x (permanents x.P w) (U ++ B :: V))
    (gj : Grouped L p x (permanents x.P w) (U ++ V))
    (gk : Grouped L p x ∅ [B])
    (hcut : Slice.Cut L p x (permanents x.P w) B gi.val gj.val gk.val)
    {I : Part d x.t}
    (hI : I.hist = D4.restrictTo L.block.g p.R (Path.replayAt L p x (permanents x.P w) gi.val) B) :
    SameRecord Q L p x w ρ I (Transport.part (Path.replayAt L p x ∅ gk.val) I) := by
  have hclear : Transport.Clear L.block.g x.t (permanents x.P w) B := by
    have hreg := Gap.single_region hd hr hg hk gk
    have hz := hreg.zone
    intro k hkP
    simp only [P3.Cut.blockers, mem_insert] at hkP
    rcases hkP with rfl | rfl | hkP
    · have := hz.west; omega
    · exact Or.inr (lt_of_lt_of_le hz.east hz.bound)
    · exact hfits.1 k hkP
  have hint := Transport.internal hcut hclear
  have htab : tableValue Q L p x w ρ I =
      tableValue Q L p x w ρ (Transport.part (Path.replayAt L p x ∅ gk.val) I) := by
    change tableValueHist Q L p x w ρ I.hist =
      tableValueHist Q L p x w ρ (Transport.changeTape (Path.replayAt L p x ∅ gk.val) I.hist)
    rw [hI, hint]
    exact tableValueHist_internal hd Q L p x hr hg w ρ hk hfits gi gj gk hcut
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, htab⟩

theorem sameInterval_of_cut (hd : 2 ≤ d) (Q : Quadrature d m) (L : Plan d) (p : Par)
    (x : Instc d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hp : P23.PrefixTrace x) (hω : 0 ≤ (D6.Grid L p x).omegaK4)
    (w : Word d x.t) (ρ : Fin x.t → Fin m) {n : Name L p x}
    {U V : List (D4.Block d)} {B : D4.Block d}
    (hk : D4.kind B.terminal ≠ .wall)
    (hfits : Gap.Fits L.block.g (permanents x.P w) U B V)
    (gi : Grouped L p x (permanents x.P w) (U ++ B :: V))
    (gj : Grouped L p x (permanents x.P w) (U ++ V))
    (gk : Grouped L p x ∅ [B])
    (hcut : Slice.Cut L p x (permanents x.P w) B gi.val gj.val gk.val)
    {I : Part d x.t}
    (hI : I.hist = D4.restrictTo L.block.g p.R (Path.replayAt L p x (permanents x.P w) gi.val) B)
    (hfib : Transport.part (Path.replayAt L p x ∅ gk.val) I ∈ fiber L p x n)
    (hdec : [Transport.part (Path.replayAt L p x ∅ gk.val) I] ∈
      D4.decorate L p x w [(Transport.part (Path.replayAt L p x ∅ gk.val) I).hist]) :
    SameInterval Q L p x w ρ n I (Transport.part (Path.replayAt L p x ∅ gk.val) I) := by
  have hsr := sameRecord_of_cut_internal hd Q L p x hr hg w ρ hk hfits gi gj gk hcut hI
  refine ⟨rfl, rfl, rfl, fun η => ?_⟩
  rw [hsr.scalar_eq η]
  exact scalar_eq_localValue hd Q L p x hr hg hp hω w ρ η hfib hdec

end CutEquality

end CritFPTAS.CA1V2J.P21.altAgy
end
