import CritFPTAS.CA1V2_P22K_T

/-!
# CA-1 v2, P22K-A1. Second level of the transplant piece A1′

Plan and truth assessment: `reports/P22K-A1-plan.md`. Frozen upper level:
`CA1V2_P22K_T.lean` (`Transplant`, `PieceA1'`) and `CA1V2_P22K_I.lean` (`PieceA1a`, `PieceA1b`).

Pieces:

* `A1_1` (frontier-insensitivity of `D4.localLayer`). Take two replays with the same source,
  fixed spans and blockers, whose steps agree in origin, event block and run entries. If both
  local replays succeed, they give the same free tables and the same frozen values. Word-free.
* `A1_23` (record transplant with multiplicities, with value transport per part). In each
  direction between a live realizing row `v` and the actual word `w`, there is an injection
  of occurrence lists. Paired records have their parts matched up to order by `Carry`: a
  frontier twin `K` of the target part has the jet of the source part.
* Optional refinement through a retiming operator `sh` on parts. `A1_2 sh` is the
  time-segment transport of jets. `A1_3 sh` is the structural transplant: the retimed source
  part is a frontier twin of the target part. `a1_23_of_shift` proves `A1_23` from these two
  for *every* `sh`. The code base has no retiming operator on `Part` yet (plan, §3).

Proved here:
* `jet_eq_of_twin`: `A1_1` gives equal jets for frontier twins;
* `subperm_of_inject`;
* `transplant_of_pieces : A1_1 → A1_23 → PieceA1'`;
* `pieceA1a_of_pieces`, `pieceA1b_of_pieces`;
* `a1_23_of_shift`, `transplant_of_three`.

No piece is assumed inside a definition.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A1
open Finset AH AH.N ReadoutAsm CA2 SC.Phi
open D10 (Trial Code)
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

/-! ## A1_1: frontier-insensitivity of `D4.localLayer` -/

section Frontier
variable {d t : ℕ}

/-- What `D4.localMove` matches in a recorded step besides the frontier tape: the origin,
the event block and the run entries. The branch index, frontier tape and W7 rank are left
free. The rank sits in `extreme`, which reads the left neighbour (`D3.Move.extreme`). -/
def StepCore (s s' : CA2.Step) : Prop :=
  s.origin = s'.origin ∧ D4.events s = D4.events s' ∧ s.runs = s'.runs

/-- Two replays that can differ only in the frontier data of their steps. -/
def ReplayTwin (a b : CA2.Replay d t) : Prop :=
  a.src = b.src ∧ a.fixed = b.fixed ∧ D4.blockers a = D4.blockers b ∧
    List.Forall₂ StepCore a.steps b.steps

/-- The layer data read by `D8.replayFactor`: free tables, and frozen values without their
hulls. -/
def LayerAgree (l l' : D3.Layer d) : Prop :=
  l.free = l'.free ∧ l.frozen.map Prod.snd = l'.frozen.map Prod.snd

end Frontier

/-- **A1_1.** Frontier-insensitivity of the local replay (P22K-plan §4, A1.1). -/
def A1_1 : Prop :=
  ∀ {d m t : ℕ}, 2 ≤ d → ∀ (Q : Quadrature d m) (g R : ℕ), 2 ≤ g →
    ∀ (e : D3.Draw d m t) (a b : CA2.Replay d t) (la lb : D3.Layer d),
      ReplayTwin a b →
      D4.localLayer Q g R e a = some la → D4.localLayer Q g R e b = some lb →
        LayerAgree la lb

/-! ## A1_23: record transplant with multiplicities -/

section Transplant
variable {d m : ℕ} (Q : Quadrature d m) (L : Plan d) (p : Par) (x : Instc d)

/-- The data of a part read by `jet`, apart from the frontier tapes of its steps. -/
def FrontierTwin (K J : Part d x.t) : Prop :=
  ReplayTwin K.hist J.hist ∧ K.hist.work = J.hist.work ∧ K.recd = J.recd ∧
    K.intrinsic = J.intrinsic ∧ K.cost = J.cost ∧ K.aux = J.aux

/-- A priority table read through the physical keys of a word. -/
def prio (a : Word d x.t) (f : D11.Priorities x m) : Fin x.t → Fin m :=
  fun i => f (depKey x.P a i)

/-- A part `I` of word `a` is carried to a part `J` of word `b`: some `K` is a frontier
twin of `J`, has a successful local replay exactly when `J` has one, and has the jet of `I`.
The jets are compared at sample `η` and at every priority table. -/
def Carry (a b : Word d x.t) (η : Ω L p x) (I J : Part d x.t) : Prop :=
  ∃ K : Part d x.t, FrontierTwin x K J ∧ ∀ f : D11.Priorities x m,
    ((D4.localLayer Q L.block.g p.R (D3.draw b (prio x b f)) K.hist).isSome ↔
      (D4.localLayer Q L.block.g p.R (D3.draw b (prio x b f)) J.hist).isSome) ∧
    jet Q L p x a (prio x a f) η I = jet Q L p x b (prio x b f) η K

/-- An injection of the occurrence list of `a` into that of `b` at one report. Paired
records have their parts matched up to order by `Carry`. -/
def Inject (a b : Word d x.t) (η : Ω L p x) (g : D11.Context x) (s : Code d) : Prop :=
  ∃ τ : Fin (D11.matching L p x a g s).length → Fin (D11.matching L p x b g s).length,
    Function.Injective τ ∧ ∀ i,
      ∃ ps : List (Part d x.t), ps.Perm ((D11.matching L p x b g s).get (τ i)).parts ∧
        List.Forall₂ (Carry Q L p x a b η) ((D11.matching L p x a g s).get i).parts ps

end Transplant

/-- **A1_23.** Record transplant with multiplicities, in both directions, under the
hypotheses of `Transplant` (P22K-plan §4, A1.2 and A1.3). -/
def A1_23 : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
    OK (plan hd Q ε h).K ε p x →
    ∀ w : Word d x.t, x.P.live w → ∀ u : Trace.Base (plan hd Q ε h) p x,
    ∀ (n : ℕ) (hn : n ≤ x.t) (s : Code d) (b : Trial), trialKind b = .rcd →
      s.length ≤ cutL p.CQ x.n x.s →
      D11.hit (plan hd Q ε h) p x u.fixed (Reports.snap x w n hn s) b s = true →
      D11.canonical s → D11.pieces s = [s] →
      ∀ v : Word d x.t, x.P.live v →
      (∃ q ∈ D11.matching (plan hd Q ε h) p x v (Reports.snap x w n hn s) s,
        Dictionary.verdict (plan hd Q ε h) p x w v q ≠ 0) →
      Inject Q (plan hd Q ε h) p x v w u.fixed (Reports.snap x w n hn s) s ∧
        Inject Q (plan hd Q ε h) p x w v u.fixed (Reports.snap x w n hn s) s

/-! ## Frontier twins have equal jets -/

section Jet
variable {d m : ℕ} {Q : Quadrature d m} {L : Plan d} {p : Par} {x : Instc d}

theorem replayFactor_eq (h1 : A1_1) (hd : 2 ≤ d) (hg : 2 ≤ L.block.g)
    (w : Word d x.t) (ρ : Fin x.t → Fin m) (η : Ω L p x) {K J : Part d x.t}
    (h : FrontierTwin x K J)
    (hs : (D4.localLayer Q L.block.g p.R (D3.draw w ρ) K.hist).isSome ↔
      (D4.localLayer Q L.block.g p.R (D3.draw w ρ) J.hist).isSome) :
    D8.replayFactor L p x w η Q ρ K = D8.replayFactor L p x w η Q ρ J := by
  obtain ⟨hr,hw,hc,-,-,-⟩ := h
  have hsrc : K.hist.src = J.hist.src := hr.1
  have hsides : D8.sides K.hist = D8.sides J.hist := by
    simp only [D8.sides,D4.terminal,hw]
  have hres : D8.resolved K = D8.resolved J := by simp only [D8.resolved,hc]
  unfold D8.replayFactor
  cases hK : D4.localLayer Q L.block.g p.R (D3.draw w ρ) K.hist with
  | none =>
    cases hJ : D4.localLayer Q L.block.g p.R (D3.draw w ρ) J.hist with
    | none => rfl
    | some lb => rw [hK,hJ] at hs; simp at hs
  | some la =>
    cases hJ : D4.localLayer Q L.block.g p.R (D3.draw w ρ) J.hist with
    | none => rw [hK,hJ] at hs; simp at hs
    | some lb =>
      obtain ⟨hf,hz⟩ := h1 hd Q L.block.g p.R hg _ _ _ la lb hr hK hJ
      have hz' : ∀ σ, (la.frozen.map fun a => a.2 σ) = (lb.frozen.map fun a => a.2 σ) := by
        intro σ
        have e := congrArg (List.map fun f : D3.Table d => f σ) hz
        simpa only [List.map_map,Function.comp_def] using e
      simp only [hsrc,hsides,hres,hw,hc,hf,hz']

/-- `A1_1` gives equal jets for frontier twins whose local replays succeed together. -/
theorem jet_eq_of_twin (h1 : A1_1) (hd : 2 ≤ d) (hg : 2 ≤ L.block.g)
    (w : Word d x.t) (ρ : Fin x.t → Fin m) (η : Ω L p x) {K J : Part d x.t}
    (h : FrontierTwin x K J)
    (hs : (D4.localLayer Q L.block.g p.R (D3.draw w ρ) K.hist).isSome ↔
      (D4.localLayer Q L.block.g p.R (D3.draw w ρ) J.hist).isSome) :
    jet Q L p x w ρ η K = jet Q L p x w ρ η J := by
  have hrp := replayFactor_eq h1 hd hg w ρ η h hs
  obtain ⟨hr,hw,hc,hi,hco,ha⟩ := h
  have ht : tags L x w K = tags L x w J := by
    simp only [tags,D4.tagSets,D4.declarations,hc,hr.2.1,D4.terminal,hw]
  have he : D8.scalar L p x w η Q ρ K = D8.scalar L p x w η Q ρ J := by
    funext z
    simp only [D8.scalar,D8.coverFactor,D8.emit,emissions,hrp,ht,hc]
  simp only [jet,he,hi,hco,ha]

end Jet

/-! ## From injections to `List.Perm` -/

section Lists

/-- An injection of positions that preserves the values gives a sub-permutation. -/
theorem subperm_of_injective_get {α β γ : Type*} (l₁ : List α) (l₂ : List β)
    (f₁ : α → γ) (f₂ : β → γ) (τ : Fin l₁.length → Fin l₂.length)
    (hτ : Function.Injective τ) (h : ∀ i, f₁ (l₁.get i) = f₂ (l₂.get (τ i))) :
    (l₁.map f₁).Subperm (l₂.map f₂) := by
  have e₁ : l₁.map f₁ = ((List.finRange l₁.length).map τ).map (f₂ ∘ l₂.get) := by
    conv_lhs => rw [← List.map_get_finRange l₁]
    rw [List.map_map,List.map_map]
    apply List.map_congr_left
    intro i _
    exact h i
  have e₂ : l₂.map f₂ = (List.finRange l₂.length).map (f₂ ∘ l₂.get) := by
    conv_lhs => rw [← List.map_get_finRange l₂]
    rw [List.map_map]
  rw [e₁,e₂]
  obtain ⟨l,hp,hs⟩ := List.Nodup.subperm ((List.nodup_finRange _).map hτ)
    (fun j _ => List.mem_finRange j)
  exact ⟨l.map (f₂ ∘ l₂.get),hp.map _,hs.map _⟩

variable {d m : ℕ} {Q : Quadrature d m} {L : Plan d} {p : Par} {x : Instc d}

/-- Generic: related lists have equal images under maps that agree on related pairs. -/
private theorem map_eq_of_forall₂ {α β γ : Type*} {R : α → β → Prop} {F : α → γ} {G : β → γ}
    (hR : ∀ a b, R a b → F a = G b) {xs : List α} {ys : List β} (h : List.Forall₂ R xs ys) :
    xs.map F = ys.map G := by
  induction h with
  | nil => rfl
  | cons hab _ ih => rw [List.map_cons,List.map_cons,hR _ _ hab,ih]

private theorem carry_jet (h1 : A1_1) (hd : 2 ≤ d) (hg : 2 ≤ L.block.g)
    {a b : Word d x.t} {η : Ω L p x} (f : D11.Priorities x m) {I J : Part d x.t}
    (hIJ : Carry Q L p x a b η I J) :
    jet Q L p x a (prio x a f) η I = jet Q L p x b (prio x b f) η J := by
  obtain ⟨K,hK,hv⟩ := hIJ
  obtain ⟨hs,he⟩ := hv f
  exact he.trans (jet_eq_of_twin h1 hd hg b (prio x b f) η hK hs)

/-- One direction of the transplant gives a sub-permutation of the specialized jet lists. -/
theorem subperm_of_inject (h1 : A1_1) (hd : 2 ≤ d) (hg : 2 ≤ L.block.g)
    {a b : Word d x.t} {η : Ω L p x} {g : D11.Context x} {s : Code d}
    (hI : Inject Q L p x a b η g s) (f : D11.Priorities x m) :
    ((D11.matching L p x a g s).map fun q =>
        AH.setE1 (piece Q L p x a (prio x a f) q.parts η)).Subperm
      ((D11.matching L p x b g s).map fun r =>
        AH.setE1 (piece Q L p x b (prio x b f) r.parts η)) := by
  obtain ⟨τ,hτ,hp⟩ := hI
  apply subperm_of_injective_get _ _ _ _ τ hτ
  intro i
  obtain ⟨ps,hps,hf⟩ := hp i
  simp only [piece]
  rw [map_eq_of_forall₂ (fun I J h => carry_jet h1 hd hg f h) hf,(hps.map _).prod_eq]

end Lists

/-! ## Assembly -/

private theorem plan_gap {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) :
    2 ≤ (plan hd Q ε h).block.g :=
  (show 2 ≤ 6 by decide).trans (le_max_left _ _)

/-- **Assembly.** `A1_1` and `A1_23` give the frozen `PieceA1'` of `CA1V2_P22K_T.lean`. -/
theorem transplant_of_pieces (h1 : A1_1) (h23 : A1_23) : PieceA1' := by
  intro d m hd Q ε h p x hx w hw u n hn s b hb hl hh hc hp v hv q hq hne f
  obtain ⟨hvw,hwv⟩ := h23 hd Q ε h p x hx w hw u n hn s b hb hl hh hc hp v hv ⟨q,hq,hne⟩
  exact List.Subperm.antisymm (subperm_of_inject h1 hd (plan_gap hd Q ε h) hvw f)
    (subperm_of_inject h1 hd (plan_gap hd Q ε h) hwv f)

/-- The frozen piece A1a of `CA1V2_P22K_I.lean`. -/
theorem pieceA1a_of_pieces (h1 : A1_1) (h23 : A1_23) : PieceA1a :=
  fun hd Q ε h p x hx w hw u =>
    fibreJets_of_transplant hw (transplant_of_pieces h1 h23 hd Q ε h p x hx w hw u)

/-- The frozen piece A1b of `CA1V2_P22K_I.lean`. -/
theorem pieceA1b_of_pieces (h1 : A1_1) (h23 : A1_23) : PieceA1b :=
  fun hd Q ε h p x hx w hw u =>
    forward_of_transplant (transplant_of_pieces h1 h23 hd Q ε h p x hx w hw u)

/-! ## Optional refinement of `A1_23` through a retiming operator

`A1_23` merges A1.2 (value transport) and A1.3 (record transplant). Once a retiming operator
`sh δ` on parts is fixed (shift every time coordinate by `δ`, keeping the frontier tapes),
the two halves separate. The assembly `a1_23_of_shift` holds for every operator `sh`, so a
badly chosen operator can only make `A1_2 sh` or `A1_3 sh` false, never the assembly. -/

/-- The time offset `δ` sends the first position of `I` in `a` to a time of `b` at the
same vertex. On a live `b` this fixes `δ` (`Reports.simple`). -/
def Anchored {d : ℕ} (x : Instc d) (a b : Word d x.t) (I : Part d x.t) (δ : ℤ) : Prop :=
  ∃ j ≤ x.t, (j : ℤ) = I.recd.base.first + δ ∧
    D6.vertex x b j = D6.vertex x a I.recd.base.first

/-- Structural half: the retimed source part is a frontier twin of the target part. -/
def InjectAt {d m : ℕ} (Q : Quadrature d m) (L : Plan d) (p : Par) (x : Instc d)
    (sh : ∀ {d t : ℕ}, ℤ → Part d t → Part d t)
    (a b : Word d x.t) (g : D11.Context x) (s : Code d) : Prop :=
  ∃ τ : Fin (D11.matching L p x a g s).length → Fin (D11.matching L p x b g s).length,
    Function.Injective τ ∧ ∀ i,
      ∃ ps : List (Part d x.t), ps.Perm ((D11.matching L p x b g s).get (τ i)).parts ∧
        List.Forall₂ (fun I J => ∃ δ : ℤ, Anchored x a b I δ ∧ FrontierTwin x (sh δ I) J ∧
          ∀ f : D11.Priorities x m,
            ((D4.localLayer Q L.block.g p.R (D3.draw b (prio x b f)) (sh δ I).hist).isSome ↔
              (D4.localLayer Q L.block.g p.R (D3.draw b (prio x b f)) J.hist).isSome))
          ((D11.matching L p x a g s).get i).parts ps

/-- **A1_3 sh.** Record transplant with multiplicities through `sh`, in both directions. -/
def A1_3 (sh : ∀ {d t : ℕ}, ℤ → Part d t → Part d t) : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
    OK (plan hd Q ε h).K ε p x →
    ∀ w : Word d x.t, x.P.live w → ∀ u : Trace.Base (plan hd Q ε h) p x,
    ∀ (n : ℕ) (hn : n ≤ x.t) (s : Code d) (b : Trial), trialKind b = .rcd →
      s.length ≤ cutL p.CQ x.n x.s →
      D11.hit (plan hd Q ε h) p x u.fixed (Reports.snap x w n hn s) b s = true →
      D11.canonical s → D11.pieces s = [s] →
      ∀ v : Word d x.t, x.P.live v →
      (∃ q ∈ D11.matching (plan hd Q ε h) p x v (Reports.snap x w n hn s) s,
        Dictionary.verdict (plan hd Q ε h) p x w v q ≠ 0) →
      InjectAt Q (plan hd Q ε h) p x sh v w (Reports.snap x w n hn s) s ∧
        InjectAt Q (plan hd Q ε h) p x sh w v (Reports.snap x w n hn s) s

/-- **A1_2 sh.** Time-segment transport of the jet of every part of a realizing
occurrence, from either of `v`, `w` to the other, through `sh`. -/
def A1_2 (sh : ∀ {d t : ℕ}, ℤ → Part d t → Part d t) : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
    OK (plan hd Q ε h).K ε p x →
    ∀ w : Word d x.t, x.P.live w → ∀ u : Trace.Base (plan hd Q ε h) p x,
    ∀ (n : ℕ) (hn : n ≤ x.t) (s : Code d) (b : Trial), trialKind b = .rcd →
      s.length ≤ cutL p.CQ x.n x.s →
      D11.hit (plan hd Q ε h) p x u.fixed (Reports.snap x w n hn s) b s = true →
      D11.canonical s → D11.pieces s = [s] →
      ∀ v : Word d x.t, x.P.live v →
      (∃ q ∈ D11.matching (plan hd Q ε h) p x v (Reports.snap x w n hn s) s,
        Dictionary.verdict (plan hd Q ε h) p x w v q ≠ 0) →
      ∀ a b : Word d x.t, (a = v ∧ b = w) ∨ (a = w ∧ b = v) →
      ∀ q ∈ D11.matching (plan hd Q ε h) p x a (Reports.snap x w n hn s) s, ∀ I ∈ q.parts,
      ∀ δ : ℤ, Anchored x a b I δ → ∀ f : D11.Priorities x m,
        jet Q (plan hd Q ε h) p x a (prio x a f) u.fixed I =
          jet Q (plan hd Q ε h) p x b (prio x b f) u.fixed (sh δ I)

private theorem forall₂_imp_mem {α β : Type*} {R S : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) (hi : ∀ a ∈ xs, ∀ b, R a b → S a b) : List.Forall₂ S xs ys := by
  induction h with
  | nil => exact .nil
  | cons hab _ ih =>
    exact .cons (hi _ List.mem_cons_self _ hab)
      (ih fun a ha b hr => hi a (List.mem_cons_of_mem _ ha) b hr)

private theorem inject_of_at {d m : ℕ} {Q : Quadrature d m} {L : Plan d} {p : Par} {x : Instc d}
    {sh : ∀ {d t : ℕ}, ℤ → Part d t → Part d t} {a b : Word d x.t} {η : Ω L p x}
    {g : D11.Context x} {s : Code d}
    (hv : ∀ q ∈ D11.matching L p x a g s, ∀ I ∈ q.parts, ∀ δ : ℤ, Anchored x a b I δ →
      ∀ f : D11.Priorities x m,
        jet Q L p x a (prio x a f) η I = jet Q L p x b (prio x b f) η (sh δ I))
    (hI : InjectAt Q L p x sh a b g s) : Inject Q L p x a b η g s := by
  obtain ⟨τ,hτ,hp⟩ := hI
  refine ⟨τ,hτ,fun i => ?_⟩
  obtain ⟨ps,hps,hf⟩ := hp i
  refine ⟨ps,hps,forall₂_imp_mem hf fun I hI J ⟨δ,ha,ht,hs⟩ => ⟨sh δ I,ht,fun f => ⟨hs f,?_⟩⟩⟩
  exact hv _ (List.get_mem _ i) I hI δ ha f

/-- The two halves give `A1_23`, for every retiming operator. -/
theorem a1_23_of_shift (sh : ∀ {d t : ℕ}, ℤ → Part d t → Part d t)
    (h2 : A1_2 sh) (h3 : A1_3 sh) : A1_23 := by
  intro d m hd Q ε h p x hx w hw u n hn s b hb hl hh hc hp v hv hq
  obtain ⟨hvw,hwv⟩ := h3 hd Q ε h p x hx w hw u n hn s b hb hl hh hc hp v hv hq
  exact ⟨inject_of_at (h2 hd Q ε h p x hx w hw u n hn s b hb hl hh hc hp v hv hq v w
      (Or.inl ⟨rfl,rfl⟩)) hvw,
    inject_of_at (h2 hd Q ε h p x hx w hw u n hn s b hb hl hh hc hp v hv hq w v
      (Or.inr ⟨rfl,rfl⟩)) hwv⟩

/-- **Three-piece assembly.** -/
theorem transplant_of_three (sh : ∀ {d t : ℕ}, ℤ → Part d t → Part d t)
    (h1 : A1_1) (h2 : A1_2 sh) (h3 : A1_3 sh) : PieceA1' :=
  transplant_of_pieces h1 (a1_23_of_shift sh h2 h3)

#print axioms jet_eq_of_twin
#print axioms subperm_of_inject
#print axioms transplant_of_pieces
#print axioms pieceA1a_of_pieces
#print axioms pieceA1b_of_pieces
#print axioms a1_23_of_shift
#print axioms transplant_of_three

end CritFPTAS.CA1V2J.P22.K.A1
end
