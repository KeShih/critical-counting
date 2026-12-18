import CriticalCounting.Walks.HardCore.AlgLevel
import CriticalCounting.Walks.HardCore.AlgGraph
import CriticalCounting.Walks.HardCore.AcceptProduct

/-!
# Walks/HardCore/AlgTrial: one trial `(l, h)` of the hard-core algorithm, and its soundness

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §3.3:

> Put `θ = ε/(16Δ(n+2)²)`. Try `l = 1, 2, 4, …`, and for each `l` try `1 ≤ h ≤ l`. Use
> `τ = θ²/(h+1)`, `R = 4(1+A_l)²`, `ζ = (τ/R)²`. For each trial construct the samples and fit as in
> Section 3.1. At each level of every directed query … Accept the trial if at every check (3.11).
> …
> **Why acceptance is sufficient.** … At the directed root the live law has one atom of mass one.
> Project the resulting angle estimates onto `[0, 2]`. Compute the top ratio within `θ`, project
> it onto `[1, 1 + λ]` and multiply the ratios exactly. … The total log error is at most
> `n(2ΔH + 1)θ ≤ ε/2`, sufficient for relative error `ε`.

and §3.1 (`J = 2m + 1`, `m` the least `m ≥ 4` with `4(2/3)^m ≤ τ`; `M ≥ (H+2)² J₀/ζ²`,
`J₀ = 2^d B_{4l}(H + 1)`; `H = n + 1`; `b₀` dyadic within `τ` of `√λ`).

## The computation (all computable over `ℚ`)

* `mkPar d n ε h l`: the trial parameters `θ = ε/(16Δ(n+2)²)`, `τ = θ²/(h+1)`,
  `m = leastOrder τ` (the paper's least order, HC-check), `H = n + 1`,
  `ζ = (τ/R)²` with `R = 4(1 + A_l)²`, `M = ⌈(H+2)² J₀/ζ²⌉`, `b₀ = b0Q d τ`.
* `queryGo P st pp k t`: the backward recursion of a directed query from `Ŷ_H = 0` (`k = H − t`
  levels remain); each level is `levelStep` (`AlgLevel.lean`).  `queryRoot`: the root prediction
  `Ŷ_0(∅)`.
* `portAngle`: angle `0` for a missing or erased port (no computation), otherwise the root
  prediction of the directed query projected onto `[0, 2]`; `stepRatio`: the top ratio
  `topRatio d θ` (HC-check: within `θ` of `1 + λ ∏ sech² y_i`, already in `[1, 1 + λ]`) of the
  port angles; `trialProd`: the product over the deletion steps; `none` as soon as one level of
  one directed query rejects.

## Main results

* `queryGo_sound`: if the directed query from a good state returns a root prediction, then the
  predictions at all depths `t ≤ H` are admissible (order `≤ h`, coefficient sum `≤ A_h`) and all
  levels `t < H` pass (`LevelPass`).
* `trial_sound` (**soundness of one trial**): for `PortInj P`, `2 ≤ d`, a duplicate-free list of all
  vertices, `0 < ε ≤ 1`, `h ≤ l`: if `trialProd` returns `z` then `|z / Z(G, λ_c) − 1| ≤ ε`.
  This instantiates `hardcore_accuracy_of_accept_orderOK` (HC-fit/HC-check) with the runs actually
  computed.

## Deviations

* The trial rejects as soon as one level of one query fails (the paper: "Accept the trial if at
  every check …"); the order of the queries is the deletion order.
* `ζ`, `M` are computed exactly over `ℚ` (`M` is the ceiling of the paper's lower bound).
-/

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.HardCore.Alg

open Finset CriticalCounting

/-! ### Parameters -/

/-- The parameters of the trial `(l, h)` for `n` vertices, degree bound `Δ = d + 1`, accuracy `ε`. -/
def mkPar (d n : ℕ) (ε : ℚ) (h l : ℕ) : Par :=
  let θ := thetaParQ d n ε
  let τ := tauParQ θ h
  let H := n + 1
  let ζ := zetaParQ τ (RparQ d n l)
  { h := h, l := l, m := Arith.leastOrder τ, H := H,
    M := ⌈((H : ℚ) + 2) ^ 2 * (Sample.J0 d (4 * l) H : ℚ) / ζ ^ 2⌉₊,
    τ := τ, θ := θ, b0 := Arith.b0Q d τ }

section ParFacts

variable {d n : ℕ} {ε : ℚ} {h l : ℕ}

lemma mkPar_θ : (mkPar d n ε h l).θ = thetaParQ d n ε := rfl
lemma mkPar_τ : (mkPar d n ε h l).τ = tauParQ (thetaParQ d n ε) h := rfl
lemma mkPar_H : (mkPar d n ε h l).H = n + 1 := rfl
lemma mkPar_h : (mkPar d n ε h l).h = h := rfl
lemma mkPar_l : (mkPar d n ε h l).l = l := rfl

lemma thetaParQ_pos (hε : 0 < ε) : 0 < thetaParQ d n ε := by
  unfold thetaParQ; positivity

lemma mkPar_τ_pos (hε : 0 < ε) : 0 < (mkPar d n ε h l).τ := by
  rw [mkPar_τ]; unfold tauParQ; have := thetaParQ_pos (d := d) (n := n) hε; positivity

/-- The real `ζ = (τ/R)²` of the trial. -/
noncomputable def zetaR (d n : ℕ) (ε : ℚ) (h l : ℕ) : ℝ :=
  zetaPar ((mkPar d n ε h l).τ : ℝ) (Rpar d n l)

lemma zetaR_pos (hε : 0 < ε) : 0 < zetaR d n ε h l := by
  unfold zetaR zetaPar
  have h1 := mkPar_τ_pos (d := d) (n := n) (h := h) (l := l) hε
  have h2 := Rpar_pos d n l
  have : (0 : ℝ) < (mkPar d n ε h l).τ := by exact_mod_cast h1
  positivity

lemma mkPar_M_ge :
    (((mkPar d n ε h l).H : ℝ) + 2) ^ 2 * (Sample.J0 d (4 * (mkPar d n ε h l).l)
      (mkPar d n ε h l).H : ℝ) / zetaR d n ε h l ^ 2 ≤ (mkPar d n ε h l).M := by
  have hc := Nat.le_ceil ((((n + 1 : ℕ) : ℚ) + 2) ^ 2 * (Sample.J0 d (4 * l) (n + 1) : ℚ)
    / zetaParQ (tauParQ (thetaParQ d n ε) h) (RparQ d n l) ^ 2)
  have hR : ((((n + 1 : ℕ) : ℚ) + 2) ^ 2 * (Sample.J0 d (4 * l) (n + 1) : ℚ)
      / zetaParQ (tauParQ (thetaParQ d n ε) h) (RparQ d n l) ^ 2 : ℚ) =
      ((((n + 1 : ℕ) : ℝ) + 2) ^ 2 * (Sample.J0 d (4 * l) (n + 1) : ℝ)
        / zetaR d n ε h l ^ 2 : ℝ) := by
    unfold zetaR
    rw [mkPar_τ]
    push_cast
    rw [zetaParQ_cast, RparQ_cast]
  have hc' : (((((n + 1 : ℕ) : ℚ) + 2) ^ 2 * (Sample.J0 d (4 * l) (n + 1) : ℚ)
      / zetaParQ (tauParQ (thetaParQ d n ε) h) (RparQ d n l) ^ 2 : ℚ) : ℝ)
      ≤ ((⌈(((n + 1 : ℕ) : ℚ) + 2) ^ 2 * (Sample.J0 d (4 * l) (n + 1) : ℚ)
        / zetaParQ (tauParQ (thetaParQ d n ε) h) (RparQ d n l) ^ 2⌉₊ : ℕ) : ℝ) := by
    exact_mod_cast hc
  rw [hR] at hc'
  exact hc'

end ParFacts

/-! ### Directed queries -/

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d)

/-- The backward recursion of a directed query: the predictor at depth `t` with `k` levels below
(`k = 0`: the zero predictor `Ŷ_H = 0`). -/
def queryGo (st : HState V d) (pp : Par) : (k t : ℕ) → Option (Pred d t)
  | 0, _ => some []
  | k + 1, t => (queryGo st pp k (t + 1)).bind (levelStep P st pp t)

/-- The root prediction `Ŷ_0(∅)` of a directed query (`none`: rejected). -/
def queryRoot (st : HState V d) (pp : Par) : Option ℚ :=
  (queryGo P st pp pp.H 0).map fun pr => predVal P st pp.h pr word0

/-- The real-valued predictions of a directed query at every depth (`0` if not computed). -/
noncomputable def runOf (st : HState V d) (pp : Par) (t : ℕ) (w : Word d t) : ℝ :=
  match queryGo P st pp (pp.H - t) t with
  | some pr => (predVal P st pp.h pr w : ℝ)
  | none => 0

lemma queryGo_succ (st : HState V d) (pp : Par) (k t : ℕ) :
    queryGo P st pp (k + 1) t = (queryGo P st pp k (t + 1)).bind (levelStep P st pp t) := rfl

lemma queryGo_isSome (st : HState V d) (pp : Par) (hroot : (queryGo P st pp pp.H 0).isSome) :
    ∀ t ≤ pp.H, (queryGo P st pp (pp.H - t) t).isSome := by
  intro t
  induction t with
  | zero => intro _; simpa using hroot
  | succ t ih =>
    intro ht
    have h1 := ih (by omega)
    rw [show pp.H - t = (pp.H - (t + 1)) + 1 by omega, queryGo_succ] at h1
    rcases hq : queryGo P st pp (pp.H - (t + 1)) (t + 1) with _ | pr
    · rw [hq] at h1; simp at h1
    · rfl

/-- **Soundness of a directed query.**  If the query from `st` produced a root prediction, then
the predictions `runOf` are admissible at all depths `t ≤ H` and every level `t < H` passes. -/
theorem queryGo_sound (hP : PortInj P) (hd : 2 ≤ d) (st : HState V d) (pp : Par)
    (hH : pp.H = Fintype.card V + 1) (hτ : 0 < pp.τ) {ζ : ℝ} (hζ : 0 < ζ)
    (hM : ((pp.H : ℝ) + 2) ^ 2 * (Sample.J0 d (4 * pp.l) pp.H : ℝ) / ζ ^ 2 ≤ pp.M)
    (hroot : (queryGo P st pp pp.H 0).isSome) :
    (∀ t ≤ pp.H, ∃ α : Pat V d t → ℝ, OrderLE pp.h α ∧
      l1 α ≤ Acoef d (Fintype.card V) pp.h ∧ ∀ w, runOf P st pp t w = linCyl P st α w) ∧
    (∀ t < pp.H, LevelPass P st pp.l pp.m pp.τ ζ pp.b0 pp.θ t
      (runOf P st pp t) (runOf P st pp (t + 1))) := by
  have hsome := queryGo_isSome P st pp hroot
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · rcases Nat.lt_or_ge t pp.H with htH | htH
    · obtain ⟨pr, hpr⟩ := Option.isSome_iff_exists.mp (hsome t ht)
      have hpn := hsome (t + 1) htH
      obtain ⟨pn, hpn⟩ := Option.isSome_iff_exists.mp hpn
      have hstep : levelStep P st pp t pn = some pr := by
        have := hpr
        rw [show pp.H - t = (pp.H - (t + 1)) + 1 by omega, queryGo_succ, hpn,
          Option.bind_some] at this
        exact this
      obtain ⟨α, hα, hαA, hαw⟩ := (levelStep_sound P st hP hd pp ht (by omega) hτ hζ hM pn pr
        hstep).1
      refine ⟨α, hα, hαA, fun w => ?_⟩
      unfold runOf
      rw [hpr]
      exact hαw w
    · have htH' : t = pp.H := le_antisymm ht htH
      subst htH'
      obtain ⟨α, hα, hαA, hαw⟩ := zero_pred_ok P st (t := pp.H) (h := pp.h)
        (Acoef d (Fintype.card V) pp.h) (by linarith [three_le_Acoef d (Fintype.card V) pp.h])
      refine ⟨α, hα, hαA, fun w => ?_⟩
      unfold runOf
      rw [Nat.sub_self]
      simp only [queryGo, predVal_nil, Rat.cast_zero]
      exact hαw w
  · obtain ⟨pr, hpr⟩ := Option.isSome_iff_exists.mp (hsome t ht.le)
    obtain ⟨pn, hpn⟩ := Option.isSome_iff_exists.mp (hsome (t + 1) ht)
    have hstep : levelStep P st pp t pn = some pr := by
      have := hpr
      rw [show pp.H - t = (pp.H - (t + 1)) + 1 by omega, queryGo_succ, hpn,
        Option.bind_some] at this
      exact this
    have := (levelStep_sound P st hP hd pp ht.le (by omega) hτ hζ hM pn pr hstep).2
    have e1 : runOf P st pp t = fun w => (predVal P st pp.h pr w : ℝ) := by
      funext w; unfold runOf; rw [hpr]
    have e2 : runOf P st pp (t + 1) = fun w => (predVal P st pp.h pn w : ℝ) := by
      funext w; unfold runOf; rw [hpn]
    rw [e1, e2]
    exact this

lemma runOf_root (st : HState V d) (pp : Par) {y : ℚ} (hy : queryRoot P st pp = some y) :
    runOf P st pp 0 word0 = y := by
  unfold queryRoot at hy
  unfold runOf
  rw [Nat.sub_zero]
  rcases hq : queryGo P st pp pp.H 0 with _ | pr
  · rw [hq] at hy; simp at hy
  · rw [hq] at hy
    simp only [Option.map_some, Option.some.injEq] at hy
    simp [hy]

/-! ### Port angles, top ratios, the product -/

/-- The angle through port `i` of the deleted vertex `v`: `0` for a missing or erased port,
otherwise the root prediction of the directed query projected onto `[0, 2]`. -/
def portAngle (pp : Par) (S : Finset V) (v : V) (i : Fin (d + 1)) : Option ℚ :=
  match rootChildC P S v i with
  | none => some 0
  | some st => (queryRoot P st pp).map Arith.projAngle

/-- All entries of an optional vector, or `none`. -/
def optVec {k : ℕ} (f : Fin k → Option ℚ) : Option (Fin k → ℚ) :=
  let g := tab1 f
  if (List.finRange k).all fun i => (g[i]).isSome then some fun i => (g[i]).getD 0 else none

lemma optVec_spec {k : ℕ} {f : Fin k → Option ℚ} {y : Fin k → ℚ} (h : optVec f = some y) :
    ∀ i, f i = some (y i) := by
  unfold optVec at h
  simp only [tab1_get] at h
  split_ifs at h with hall
  cases h
  intro i
  have hi : (f i).isSome := by
    rw [List.all_eq_true] at hall
    exact hall i (List.mem_finRange i)
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hi
  simp [ha]

/-- The top ratio of the deletion of `v` from the alive set `S`. -/
def stepRatio (pp : Par) (S : Finset V) (v : V) : Option ℚ :=
  (optVec (portAngle P pp S v)).map fun y => Arith.topRatio d pp.θ y

/-- **One trial**: the product of the top ratios along the deletions of `l` from `S`, or `none`
if some level of some directed query rejects. -/
def trialProd (pp : Par) : List V → Finset V → Option ℚ
  | [], _ => some 1
  | v :: l, S => (stepRatio P pp S v).bind fun r => (trialProd pp l (S.erase v)).map (r * ·)

lemma trialProd_spec (pp : Par) :
    ∀ (l : List V) (S : Finset V) {z : ℚ}, trialProd P pp l S = some z →
      (∀ p ∈ steps l S, (stepRatio P pp p.1 p.2).isSome) ∧
      z = ratioProd (fun S v => (stepRatio P pp S v).getD 1) l S
  | [], S, z, h => by
    simp only [trialProd, Option.some.injEq] at h
    subst h
    simp [steps, ratioProd]
  | v :: l, S, z, h => by
    simp only [trialProd] at h
    rcases hr : stepRatio P pp S v with _ | r
    · rw [hr] at h; simp at h
    · rw [hr, Option.bind_some] at h
      rcases hz : trialProd P pp l (S.erase v) with _ | z'
      · rw [hz] at h; simp at h
      · rw [hz] at h
        simp only [Option.map_some, Option.some.injEq] at h
        obtain ⟨h1, h2⟩ := trialProd_spec pp l (S.erase v) hz
        refine ⟨fun p hp => ?_, ?_⟩
        · simp only [steps, List.mem_cons] at hp
          rcases hp with rfl | hp
          · simp [hr]
          · exact h1 p hp
        · rw [← h, ratioProd, hr, Option.getD_some, h2]

/-- The real runs of the trial, indexed as in `hardcore_accuracy_of_accept`. -/
noncomputable def runsOf (pp : Par) (S : Finset V) (v : V) (i : Fin (d + 1)) (t : ℕ)
    (w : Word d t) : ℝ :=
  match rootChildC P S v i with
  | none => 0
  | some st => runOf P st pp t w

lemma stepRatio_mem (hd : 2 ≤ d) (pp : Par) (S : Finset V) (v : V) :
    1 ≤ (((stepRatio P pp S v).getD 1 : ℚ) : ℝ) ∧
      (((stepRatio P pp S v).getD 1 : ℚ) : ℝ) ≤ 1 + lamC d := by
  rcases h : stepRatio P pp S v with _ | r
  · simp only [Option.getD_none, Rat.cast_one, le_refl, true_and]
    linarith [lamC_pos hd]
  · simp only [Option.getD_some]
    unfold stepRatio at h
    rcases hy : optVec (portAngle P pp S v) with _ | y
    · rw [hy] at h; simp at h
    · rw [hy] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      obtain ⟨h1, h2⟩ := Arith.topRatioQ_mem (Arith.lamQ_nonneg hd) (d + 1) pp.θ y
      have h1' : (1 : ℝ) ≤ (Arith.topRatio d pp.θ y : ℝ) := by
        unfold Arith.topRatio; exact_mod_cast h1
      have h2' : (Arith.topRatio d pp.θ y : ℝ) ≤ 1 + lamC d := by
        unfold Arith.topRatio
        rw [← Arith.lamQ_cast]; exact_mod_cast h2
      exact ⟨h1', h2'⟩

/-- **Soundness of one trial**: if every level of every directed query met by the trial passes
(`trialProd` returns `z`), then `|z / Z(G, λ_c) − 1| ≤ ε`. -/
theorem trial_sound (hP : PortInj P) (hd : 2 ≤ d) (l : List V) (hl : l.Nodup)
    (hcov : l.toFinset = univ) {ε : ℚ} (hε : 0 < ε) (hε1 : ε ≤ 1) {h lo : ℕ} (hhl : h ≤ lo)
    {z : ℚ} (hz : trialProd P (mkPar d (Fintype.card V) ε h lo) l univ = some z) :
    |(z : ℝ) / hcZ G (lamC d) univ - 1| ≤ ε := by
  set n := Fintype.card V
  set pp := mkPar d n ε h lo with hpp
  obtain ⟨hsteps, hzeq⟩ := trialProd_spec P pp l univ hz
  have hτ : 0 < pp.τ := mkPar_τ_pos hε
  have hτR : (0 : ℝ) < pp.τ := by exact_mod_cast hτ
  have hθ0 : (0 : ℝ) ≤ thetaPar d n ε := thetaPar_nonneg d n (by exact_mod_cast hε.le)
  have hθ1 : thetaPar d n ε ≤ 1 := thetaPar_le_one d n (by exact_mod_cast hε1)
  have hθc : ((pp.θ : ℚ) : ℝ) = thetaPar d n ε := by rw [mkPar_θ, thetaParQ_cast]
  have hτc : ((pp.τ : ℚ) : ℝ) = thetaPar d n ε ^ 2 / (h + 1) := by
    rw [mkPar_τ, tauParQ_cast, thetaParQ_cast]
  have hm : OrderOK pp.m (pp.τ : ℝ) := Arith.orderOK_leastOrder hτ
  have hτθ : (pp.τ : ℝ) ≤ 2 * thetaPar d n ε := by
    rw [hτc]; have := tau_le_theta hθ0 hθ1 h; linarith
  obtain ⟨hb0, hb0', hb0''⟩ := Arith.b0Q_spec hd hτ
  have hζ : 0 < zetaR d n ε h lo := zetaR_pos hε
  have hM := mkPar_M_ge (d := d) (n := n) (ε := ε) (h := h) (l := lo)
  -- the runs and the top ratios
  set runs := runsOf P pp with hruns_def
  set ρh : Finset V → V → ℝ := fun S v => (((stepRatio P pp S v).getD 1 : ℚ) : ℝ) with hρh
  have key := hardcore_accuracy_of_accept_orderOK hd P l hl hcov (ε := (ε : ℝ))
    (by exact_mod_cast hε.le) (by exact_mod_cast hε1) (h := h) (l' := lo) (m := pp.m) hhl
    (τ := pp.τ) (b₀ := pp.b0) hm hτθ hb0 hb0' hb0'' runs ?_ ρh ?_
  · -- conclude
    have hclip : (fun S v => clipTo 1 (1 + lamC d) (ρh S v)) = ρh := by
      funext S v
      exact clipTo_of_mem (stepRatio_mem P hd pp S v)
    rw [hclip] at key
    have hz' : (z : ℝ) = ratioProd ρh l univ := by
      rw [hzeq, ratioProd_ratCast]
    rw [hz']
    exact key
  · -- the runs pass
    intro p hp i st hst
    have hstC : rootChildC P p.1 p.2 i = some st := by rw [rootChildC_eq P hP]; exact hst
    have hsr := hsteps p hp
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hsr
    unfold stepRatio at hr
    rcases hy : optVec (portAngle P pp p.1 p.2) with _ | y
    · rw [hy] at hr; simp at hr
    have hpa := optVec_spec hy i
    unfold portAngle at hpa
    rw [hstC] at hpa
    simp only at hpa
    have hroot : (queryGo P st pp pp.H 0).isSome := by
      unfold queryRoot at hpa
      rcases hq : queryGo P st pp pp.H 0 with _ | pr
      · rw [hq] at hpa; simp at hpa
      · rfl
    have hH : pp.H = n + 1 := mkPar_H
    obtain ⟨h1, h2⟩ := queryGo_sound P hP hd st pp hH hτ hζ hM hroot
    have erun : runs p.1 p.2 i = runOf P st pp := by
      funext t w
      simp only [hruns_def, runsOf, hstC]
    rw [erun]
    refine ⟨fun t ht => h1 t (by omega), fun t ht => ?_⟩
    have := h2 t (by omega)
    rw [hθc] at this
    exact this
  · -- the top ratios
    intro p hp
    have hsr := hsteps p hp
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hsr
    have hρ : ρh p.1 p.2 = (r : ℝ) := by simp only [hρh, hr, Option.getD_some]
    rw [hρ]
    unfold stepRatio at hr
    rcases hy : optVec (portAngle P pp p.1 p.2) with _ | y
    · rw [hy] at hr; simp at hr
    rw [hy] at hr
    simp only [Option.map_some, Option.some.injEq] at hr
    subst hr
    have hyi : ∀ i, (y i : ℝ) = rootEst P runs p.1 p.2 i := by
      intro i
      have hpa := optVec_spec hy i
      unfold rootEst
      rw [← rootChildC_eq P hP]
      unfold portAngle at hpa
      rcases hc : rootChildC P p.1 p.2 i with _ | st
      · rw [hc] at hpa
        simp only [Option.some.injEq] at hpa
        rw [← hpa]; simp
      · rw [hc] at hpa
        simp only at hpa
        rcases hq : queryRoot P st pp with _ | a
        · rw [hq] at hpa; simp at hpa
        · rw [hq] at hpa
          simp only [Option.map_some, Option.some.injEq] at hpa
          rw [← hpa]
          simp only
          have hrun : runs p.1 p.2 i 0 word0 = (a : ℝ) := by
            simp only [hruns_def, runsOf, hc]
            exact runOf_root P st pp hq
          rw [hrun]
          unfold Arith.projAngle Arith.clampQ clipTo
          push_cast
          rw [min_comm]
    have hbound := Arith.abs_topRatio_sub_le hd (mkPar_θ ▸ thetaParQ_pos hε :
      (0 : ℚ) < pp.θ) (le_refl (d + 1)) y
    have edf : delFactor (lamC d) (rootEst P runs p.1 p.2)
        = 1 + lamC d * ∏ i, ((Real.cosh (y i : ℝ))⁻¹) ^ 2 := by
      unfold delFactor
      rw [Finset.prod_pow]
      simp_rw [hyi]
    rw [edf, ← hθc]
    exact hbound

end CriticalCounting.Walks.HardCore.Alg
