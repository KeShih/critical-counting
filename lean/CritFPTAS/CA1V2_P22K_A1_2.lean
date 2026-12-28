import CritFPTAS.CA1V2_P22K_A1_2_Shift

/-!
# CA-1 v2, P22K-A1_2. The value half of the transplant, without retimed copies

Status report: `scratch/p7k-status/P22-A1_2.md`.
Frozen upstream: `CA1V2_P22K_A1_I.lean` (sha256 81fe5d25…b8b2fe0), unchanged.

## Verdict on the frozen `A1_2 sh`

`A1_2 sh` asks for `jet a I = jet b (sh δ I)`: the jet of a *retimed copy* of `I`, carrying the
frontier of `I`, evaluated in the other word. Two obstructions make this unusable as a piece.

* The copy keeps the frontier of `I`. `D4.localMove` (CA1V2_D4.lean:135) re-finds each step by
  `find?` on exact frontier data (`gapL = f[8]`, `gapR = f[9]`, `extreme`, run queries
  `f.drop 22`). These data are far from the part. For `δ < 0` and an external left neighbour
  with `hi < |δ|` (e.g. the time-0 sentinel) no ℕ-valued frontier keeps `gapL`; for `δ > 0` a
  left run query `start-(cap+1)` that was ℕ-truncated at `0` cannot be shifted consistently.
  In both cases the local replay of the copy fails, so its jet is `0`. Any `sh` must therefore
  re-synthesize frontiers, and the proof then needs a gap-monotonicity lemma for the D3 decoder.
* `A1_3 sh` is false for every `sh` (p22k-A1_3: cross-segment pointers `RowD.tgt/decl/wit`,
  `RowX.out/rcv` name times of receiving parts in other time segments), so `A1_2 sh` cannot be
  combined with its structural partner anyway.

## The replacement split

Compare a part `I` of `a` with its genuine twin `J` of `b`, which carries its own frontier:

* `A1_2t` (value half, open): if `J` is a jet twin of `I` at offset `k ≥ 0`
  (`JetTwin k I J`, CA1V2_P22K_A1_2_Shift.lean), anchored at the first time of `I`, and the two
  local replays succeed together, then `jet a I = jet b J` at every priority table.
* `A1_3t` (structural half, open): an injection of occurrence lists in both directions whose
  paired records have their parts matched up to order by `TwinPair`: a jet twin in one of the
  two orientations (so every offset is nonnegative), with simultaneous success.

Proved here: `a1_23_of_twins : A1_2t → A1_3t → A1_23` and
`transplant_of_twins : A1_1 → A1_2t → A1_3t → PieceA1'` (all with the three standard axioms).
`A1_2t` is implied by a shifted lock-step of the local replay together with the window
transport of the cover, emission and row factors; see `CA1V2_P22K_A1_2_Factors.lean`.

No piece is assumed inside a definition. `A1_2t` and `A1_3t` are open.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A1.P2
open Finset AH AH.N ReadoutAsm CA2 SC.Phi
open D10 (Trial Code)
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

section Pairs
variable {d m : ℕ} (Q : Quadrature d m) (L : Plan d) (p : Par) (x : Instc d)

/-- The local replays of a part `I` of `a` and of a part `J` of `b` succeed together, at every
priority table. -/
def SucceedTogether (a b : Word d x.t) (I J : CA2.Part d x.t) : Prop :=
  ∀ f : D11.Priorities x m,
    (D4.localLayer Q L.block.g p.R (D3.draw a (prio x a f)) I.hist).isSome ↔
      (D4.localLayer Q L.block.g p.R (D3.draw b (prio x b f)) J.hist).isSome

/-- A twin pair: a jet twin in one of the two orientations, so that the offset is a natural
number, anchored at the first time of the source part. -/
def TwinPair (a b : Word d x.t) (I J : CA2.Part d x.t) : Prop :=
  ((∃ k : ℕ, Anchored x a b I k ∧ JetTwin k I J) ∨
      (∃ k : ℕ, Anchored x b a J k ∧ JetTwin k J I)) ∧
    SucceedTogether Q L p x a b I J

/-- An injection of the occurrence list of `a` into that of `b` at one report. Paired records
have their parts matched up to order by twin pairs. -/
def InjectT (a b : Word d x.t) (g : D11.Context x) (s : Code d) : Prop :=
  ∃ τ : Fin (D11.matching L p x a g s).length → Fin (D11.matching L p x b g s).length,
    Function.Injective τ ∧ ∀ i,
      ∃ ps : List (CA2.Part d x.t), ps.Perm ((D11.matching L p x b g s).get (τ i)).parts ∧
        List.Forall₂ (TwinPair Q L p x a b) ((D11.matching L p x a g s).get i).parts ps

end Pairs

/-- **A1_3t.** Structural record transplant with multiplicities through twin pairs, in both
directions, under the hypotheses of `A1_23`. -/
def A1_3t : Prop :=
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
      InjectT Q (plan hd Q ε h) p x v w (Reports.snap x w n hn s) s ∧
        InjectT Q (plan hd Q ε h) p x w v (Reports.snap x w n hn s) s

/-- **A1_2t.** Value transport between jet twins of the two words, at a nonnegative offset
anchored at the first time of the source part, under the hypotheses of `A1_23`. -/
def A1_2t : Prop :=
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
      ∀ r ∈ D11.matching (plan hd Q ε h) p x b (Reports.snap x w n hn s) s, ∀ J ∈ r.parts,
      ∀ k : ℕ, Anchored x a b I k → JetTwin k I J →
        SucceedTogether Q (plan hd Q ε h) p x a b I J →
      ∀ f : D11.Priorities x m,
        jet Q (plan hd Q ε h) p x a (prio x a f) u.fixed I =
          jet Q (plan hd Q ε h) p x b (prio x b f) u.fixed J

/-! ## Assembly -/

section Assembly
variable {d m : ℕ} {Q : Quadrature d m} {L : Plan d} {p : Par} {x : Instc d}

theorem replayTwin_refl {t : ℕ} (h : CA2.Replay d t) : ReplayTwin h h :=
  ⟨rfl, rfl, rfl, List.forall₂_same.mpr fun _ _ => ⟨rfl, rfl, rfl⟩⟩

theorem frontierTwin_refl (K : CA2.Part d x.t) : FrontierTwin x K K :=
  ⟨replayTwin_refl K.hist, rfl, rfl, rfl, rfl, rfl⟩

private theorem forall₂_imp_mem {α β : Type*} {R S : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) (hi : ∀ a ∈ xs, ∀ b ∈ ys, R a b → S a b) :
    List.Forall₂ S xs ys := by
  induction h with
  | nil => exact .nil
  | cons hab _ ih =>
    exact .cons (hi _ List.mem_cons_self _ List.mem_cons_self hab)
      (ih fun a ha b hb hr => hi a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb) hr)

/-- Both orientations of the value half give `Inject`. -/
theorem inject_of_twins {a b : Word d x.t} {η : Ω L p x} {g : D11.Context x} {s : Code d}
    (hab : ∀ q ∈ D11.matching L p x a g s, ∀ I ∈ q.parts,
      ∀ r ∈ D11.matching L p x b g s, ∀ J ∈ r.parts, ∀ k : ℕ,
        Anchored x a b I k → JetTwin k I J → SucceedTogether Q L p x a b I J →
        ∀ f : D11.Priorities x m, jet Q L p x a (prio x a f) η I = jet Q L p x b (prio x b f) η J)
    (hba : ∀ r ∈ D11.matching L p x b g s, ∀ J ∈ r.parts,
      ∀ q ∈ D11.matching L p x a g s, ∀ I ∈ q.parts, ∀ k : ℕ,
        Anchored x b a J k → JetTwin k J I → SucceedTogether Q L p x b a J I →
        ∀ f : D11.Priorities x m, jet Q L p x b (prio x b f) η J = jet Q L p x a (prio x a f) η I)
    (hI : InjectT Q L p x a b g s) : Inject Q L p x a b η g s := by
  obtain ⟨τ,hτ,hp⟩ := hI
  refine ⟨τ,hτ,fun i => ?_⟩
  obtain ⟨ps,hps,hf⟩ := hp i
  refine ⟨ps,hps,forall₂_imp_mem hf fun I hI J hJ ⟨ho,hs⟩ => ?_⟩
  have hq := List.get_mem (D11.matching L p x a g s) i
  have hr := List.get_mem (D11.matching L p x b g s) (τ i)
  have hJ' : J ∈ ((D11.matching L p x b g s).get (τ i)).parts := hps.mem_iff.mp hJ
  refine ⟨J, frontierTwin_refl J, fun f => ⟨Iff.rfl, ?_⟩⟩
  rcases ho with ⟨k,ha,ht⟩ | ⟨k,ha,ht⟩
  · exact hab _ hq I hI _ hr J hJ' k ha ht hs f
  · exact (hba _ hr J hJ' _ hq I hI k ha ht (fun f => (hs f).symm) f).symm

/-- **Assembly.** The twin halves give the frozen `A1_23`. -/
theorem a1_23_of_twins (h2 : A1_2t) (h3 : A1_3t) : A1_23 := by
  intro d m hd Q ε h p x hx w hw u n hn s b hb hl hh hc hp v hv hq
  obtain ⟨hvw,hwv⟩ := h3 hd Q ε h p x hx w hw u n hn s b hb hl hh hc hp v hv hq
  have H := h2 hd Q ε h p x hx w hw u n hn s b hb hl hh hc hp v hv hq
  exact ⟨inject_of_twins (H v w (Or.inl ⟨rfl,rfl⟩)) (H w v (Or.inr ⟨rfl,rfl⟩)) hvw,
    inject_of_twins (H w v (Or.inr ⟨rfl,rfl⟩)) (H v w (Or.inl ⟨rfl,rfl⟩)) hwv⟩

/-- **Assembly into the frozen `PieceA1'`.** -/
theorem transplant_of_twins (h1 : A1_1) (h2 : A1_2t) (h3 : A1_3t) : PieceA1' :=
  transplant_of_pieces h1 (a1_23_of_twins h2 h3)

end Assembly

#print axioms jetTwin_of_frontierTwin
#print axioms blockers_replayShift
#print axioms events_stepShift
#print axioms inject_of_twins
#print axioms a1_23_of_twins
#print axioms transplant_of_twins

end CritFPTAS.CA1V2J.P22.K.A1.P2
end
