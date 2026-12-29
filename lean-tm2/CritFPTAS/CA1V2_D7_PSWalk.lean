import CritFPTAS.CA1V2_D7
import CritFPTAS.ConcreteEU4Defs

/-!
# CA-1 v2, D7 (Revision 6). The bare walk of `D7.PS x` is the bare walk of `x.P`

`D7.PS x` is the problem of `x` restricted to `G[S]` (CA1V2_D7.lean). Its slots are those of `x.P`
with the targets outside `S` removed. The bare walk starts at the root, which lies in `S`, and
fails at any slot outside `S`. So both problems have the same bare runs, bare paths, pivots,
`G[S]`, vertex costs, masks, `𝒴`, path costs, obstacle counts and bare expectations. Only the
active set of the redraw kernel differs, which is the point of Revision 6.

These lemmas let a consumer instantiate a root interface that ties the hidden law and the walk
to one problem at `D7.PS x`, and read the walk-side quantities back at `x.P`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.D7
open Finset MeasureTheory AH ReadoutAsm CA2 SC.Phi

variable {d : ℕ}

/-- The slots of `PS x` at a vertex of `S`. -/
theorem slots_PS (x : Instc d) {v : x.V} (hv : v ∈ x.P.S) (q : Option x.V) (j : Fin d) :
    (PS x).slots v q j = (x.P.slots v q j).bind fun u => if u ∈ x.P.S then some u else none := by
  show (x.P.slots v q j).bind (fun u => if v ∈ x.P.S ∧ u ∈ x.P.S then some u else none) = _
  congr 1
  funext u
  simp [hv]

/-- One bare move from a state whose current vertex lies in `S`. -/
theorem bareStep_PS (x : Instc d) (bs : BareState x.V) (hbs : bs.cur ∈ x.P.S)
    (ℓ : Letter d) : (PS x).bareStep bs ℓ = x.P.bareStep bs ℓ := by
  unfold DirectedProblem.bareStep
  rw [slots_PS x hbs, PS_S]
  cases h : x.P.slots bs.cur bs.pred (ℓ.1 ℓ.2) with
  | none => rfl
  | some u =>
    by_cases hu : u ∈ x.P.S
    · simp [hu]
    · simp [hu]

/-- The current vertex of a bare run of `x.P` lies in `S`. -/
theorem bareRun_cur_mem (x : Instc d) :
    ∀ {t : ℕ} (w : Word d t) (bs : BareState x.V), x.P.bareRun w = some bs → bs.cur ∈ x.P.S
  | 0, _, bs, h => by
    simp only [DirectedProblem.bareRun, Option.some.injEq] at h
    subst h
    exact x.P.root_mem
  | _ + 1, w, bs, h => by
    simp only [DirectedProblem.bareRun] at h
    obtain ⟨b₀, _, h₁⟩ := Option.bind_eq_some_iff.mp h
    unfold DirectedProblem.bareStep at h₁
    split at h₁
    · exact absurd h₁ (by simp)
    · split_ifs at h₁ with hu
      cases h₁
      exact hu.1

/-- **The bare runs agree.** -/
theorem bareRun_PS (x : Instc d) :
    ∀ {t : ℕ} (w : Word d t), (PS x).bareRun w = x.P.bareRun w
  | 0, _ => rfl
  | _ + 1, w => by
    simp only [DirectedProblem.bareRun]
    rw [bareRun_PS x (Fin.tail w)]
    cases h : x.P.bareRun (Fin.tail w) with
    | none => rfl
    | some bs =>
      simp only [Option.bind_some]
      exact bareStep_PS x bs (bareRun_cur_mem x _ bs h) (w 0)

theorem bareLiveP_PS (x : Instc d) : (PS x).bareLiveP = x.P.bareLiveP := by
  funext t w
  unfold DirectedProblem.bareLiveP
  rw [bareRun_PS]

/-- The bare paths agree. -/
theorem barePath_PS (x : Instc d) :
    ∀ {t : ℕ} (w : Word d t), SCGreen.barePath (PS x) w = SCGreen.barePath x.P w
  | 0, _ => rfl
  | _ + 1, w => by
    simp only [SCGreen.barePath]
    rw [bareRun_PS x w, barePath_PS x (Fin.tail w)]

theorem bareAt_PS (x : Instc d) {t : ℕ} (w : Word d t) (k : Fin t) :
    AH.bareAt (PS x) w k = AH.bareAt x.P w k := by
  unfold AH.bareAt
  rw [bareRun_PS]

theorem pivAt_PS (x : Instc d) {t : ℕ} (w : Word d t) (k : Fin t) :
    AH.pivAt (PS x) w k = AH.pivAt x.P w k := by
  unfold AH.pivAt
  rw [bareAt_PS]
  rfl

/-- `G[S]` of `PS x` is `G[S]`. -/
theorem GS_PS (x : Instc d) : (PS x).GS = x.P.GS := by
  ext u v
  show (x.P.GS.Adj u v ∧ u ∈ x.P.S ∧ v ∈ x.P.S) ↔ x.P.GS.Adj u v
  exact ⟨fun h => h.1, fun h => ⟨h, h.2.1, h.2.2⟩⟩

theorem hardcoreProb_PS (x : Instc d) (lam : ℝ) (E : Finset x.V → Prop) :
    hardcoreProb (PS x).G lam (PS x).S E = hardcoreProb x.P.G lam x.P.S E := by
  unfold hardcoreProb
  rw [indepSets_PS, Z_PS]

theorem biasAt_PS (x : Instc d) : AH.biasAt (PS x) = AH.biasAt x.P := by
  funext v
  unfold AH.biasAt AH.gibbsMarg
  rw [hardcoreProb_PS]

theorem closedNbhd_PS (x : Instc d) (v : x.V) :
    insert v ((PS x).GS.neighborFinset v) = insert v (x.P.GS.neighborFinset v) := by
  ext u
  simp only [mem_insert, SimpleGraph.mem_neighborFinset]
  rw [GS_PS]

theorem vertexCost_PS (x : Instc d) : AH.vertexCost (PS x) = AH.vertexCost x.P := by
  funext v
  unfold AH.vertexCost
  rw [closedNbhd_PS, biasAt_PS]

theorem biasBare_PS (x : Instc d) {t : ℕ} (w : Word d t) :
    Probe2A5.biasBare (PS x) w = Probe2A5.biasBare x.P w := by
  unfold Probe2A5.biasBare
  simp only [pivAt_PS, vertexCost_PS]

theorem maskBare_PS (x : Instc d) (n : ℕ) (T : ℝ) {t : ℕ} (w : Word d t) :
    AH.maskBare (PS x) n T w = AH.maskBare x.P n T w := by
  unfold AH.maskBare
  simp only [pivAt_PS, vertexCost_PS]

/-- A path family does not see the decidability instance of the graph. -/
theorem pathFam_congr (Z : SCTransport.PathFam) {V : Type} [Fintype V] [DecidableEq V]
    {G G' : SimpleGraph V} (hG : G = G') [i : DecidableRel G.Adj] [i' : DecidableRel G'.Adj]
    (l : List V) : @Z V _ _ G i l = @Z V _ _ G' i' l := by
  subst hG
  congr

theorem zWord_PS (x : Instc d) (Z : SCTransport.PathFam) {t : ℕ} (w : Word d t) :
    Probe2A5.zWord (PS x) Z w = Probe2A5.zWord x.P Z w := by
  unfold Probe2A5.zWord
  rw [barePath_PS]
  exact pathFam_congr Z (GS_PS x) _

theorem rObsR_PS (x : Instc d) (r : ℕ) : SCB26.rObsR r (PS x) = SCB26.rObsR r x.P := by
  unfold SCB26.rObsR DirectedProblem.bareCloseInd DirectedProblem.bareClose
  rw [bareLiveP_PS]

theorem rObs_PS (x : Instc d) : SCB26.rObs (PS x) = SCB26.rObs x.P :=
  rObsR_PS x 2

theorem bareE_PS (x : Instc d) {m : ℕ} (Qd : AH.Quadrature d m) (n : ℕ) (T : ℝ) (t : ℕ) :
    AH.bareE (PS x) Qd n T t = AH.bareE x.P Qd n T t := by
  funext F
  unfold AH.bareE
  simp only [bareRun_PS, maskBare_PS]

theorem bbOf_PS (x : Instc d) {t : ℕ} (w : Word d t) :
    ConcreteD.bbOf (PS x) w = ConcreteD.bbOf x.P w := by
  funext i
  unfold ConcreteD.bbOf
  rw [barePath_PS]
  rfl

/-- A function of a graph and its decidability instance sees only the graph. -/
theorem graph_congr {V : Type} {α : Sort*} (F : (G : SimpleGraph V) → DecidableRel G.Adj → α)
    {G G' : SimpleGraph V} (hG : G = G') (i : DecidableRel G.Adj) (i' : DecidableRel G'.Adj) :
    F G i = F G' i' := by
  subst hG
  rw [Subsingleton.elim i i']

theorem muC_PS (x : Instc d) (d' : ℕ) :
    SCCutsPre.muC (PS x).GS d' = SCCutsPre.muC x.P.GS d' :=
  graph_congr (fun G (_ : DecidableRel G.Adj) => SCCutsPre.muC G d') (GS_PS x) _ _

/-- The stop-row conditions read `G[S]` and the bare path only. -/
theorem stopRowsN17_PS (x : Instc d) (Cm Cp : ℕ) (rc : ConcreteEU4.StopsRowCst) {t : ℕ}
    (w : Word d t) (src : ConcreteD.StopsSrc x.V d) :
    ConcreteEU4.StopRowsN17 Cm Cp rc (PS x) w src ↔ ConcreteEU4.StopRowsN17 Cm Cp rc x.P w src := by
  unfold ConcreteEU4.StopRowsN17
  simp only [GS_PS, bbOf_PS, muC_PS]

end CritFPTAS.CA1V2J.D7
end
