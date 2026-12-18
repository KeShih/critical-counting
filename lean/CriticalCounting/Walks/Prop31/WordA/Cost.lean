import CriticalCounting.Walks.Prop31.WordA.Nodes
import CriticalCounting.Walks.Prop31.Word.Cont
import CriticalCounting.Walks.Prop31.Lift.Lemma41

/-!
# Walks Prop 3.1, lane L16: the word and continuation nodes are in range (B4.0.1, I11)

Paper (*Critical Ising and hard-core counting by compressing walks*, §7 "Where the bounds apply"):

> any prior assembled from a bounded number of pieces (outer prefix, added word, continuation, two
> comparison descents) costs `< b(D) + 100S`.

Blueprint B4.0.1 ("Every node of every tree in §9 [...] has a prior of the form
`D ∪ E_p ∪ D_{<t} ∪ C_{<s} ∪ (bounded local set) [∪ {v}]`, of cost `≤ V + 100S` [...] on retained
paths") and B4.2.1 ("Priors have cost `≤ V + 2S + S + C ≤ V + 100S`").

## Main statements
* `drt_pred`: every dart of a word from a start dart with predecessor `q₀` has its predecessor
  equal to `q₀` or among the word's own earlier erasures.
* `indS_erUp_le`: the erasures of the first `j` steps are dominated by the neighbourhood lists of
  the first `j` sites.
* `Wf_eq`, `cWf_eq`: the residual maps of word and continuation nodes are `a ↦ R ∖ U(a)`.
* **`nodeIn_word`**: the word node `t` is `NodeIn` with cost `c_P + c_D + c_W`, where `c_P` bounds
  the outer prefix's erasures (`S_* ∖ S_p`), `c_D` the prior `D`, `c_W` the word's list through `t`.
* **`nodeIn_cont`**: the continuation node `s` from word node `t` is `NodeIn` with cost
  `c_P + c_D + c_C`, `c_C` bounding the list of the word through `t` plus `y_1, …, y_{s−1}`
  (L13's `cList` at `s − 1`; at `s = 0` the word list through `t`).
* `accLe_singleton`, `accLe_er`: local costs `≤ d√(K_bub ℓ(n))` (L6 `accLe_small`).

## Deviations
None.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.WordA

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale CriticalCounting.Walks.Prop31.Word

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d)

/-! ### Predecessors and erasures of nominal darts -/

/-- Every dart of a word has a predecessor: `q₀` or an earlier erased vertex. -/
lemma drt_pred (β₀ : Dart V d) {q₀ : V} (hq₀ : P.nbr β₀.1 β₀.2 = some q₀) {L : ℕ}
    (w : Word d L) : ∀ (t : ℕ) (b : Dart V d), drt P (some β₀) w t = some b →
      ∃ u, P.nbr b.1 b.2 = some u ∧ (u = q₀ ∨ u ∈ erUp P (some β₀) w t) := by
  intro t
  induction t with
  | zero =>
    intro b hb
    simp only [drt_zero, Option.some.injEq] at hb
    subst hb
    exact ⟨q₀, hq₀, Or.inl rfl⟩
  | succ t ih =>
    intro b hb
    by_cases ht : t < L
    · rw [drt_succ P _ w ht] at hb
      rcases ha : drt P (some β₀) w t with _ | a
      · rw [ha] at hb; cases hb
      · rw [ha] at hb
        simp only [Top.nstep, Sample.nom] at hb
        rcases hn : P.nbr a.1 (a.2.succAbove (w ⟨t, ht⟩)) with _ | n
        · rw [hn] at hb; cases hb
        · rw [hn] at hb
          simp only [Option.map_some, Option.some.injEq] at hb
          subst hb
          have hadj : G.Adj n a.1 := ((P.adj_iff a.1 n).2 ⟨_, hn⟩).symm
          refine ⟨a.1, P.nbr_backPort ((P.adj_iff n a.1).1 hadj), Or.inr ?_⟩
          rw [erUp_succ]
          refine mem_union_right _ ?_
          rw [stepEr_of_lt P _ w ht, ha]
          exact mem_er_self P a _
    · rw [drt_succ_of_le P _ w (not_lt.1 ht)] at hb
      obtain ⟨u, hu, h⟩ := ih b hb
      exact ⟨u, hu, h.imp_right fun h' => erUp_mono P _ w (Nat.le_succ t) h'⟩

/-- The erasures of the first `j` steps are dominated by the lists of the first `j` sites. -/
lemma indS_erUp_le (β : Option (Dart V d)) {L : ℕ} (w : Word d L) (j : ℕ) (z : V) :
    indS (erUp P β w j) z ≤ ∑ i ∈ range j, nbO G ((drt P β w i).map Prod.fst) z := by
  refine (indS_biUnion_le _ _ z).trans (sum_le_sum fun i _ => ?_)
  unfold stepEr
  split_ifs with hi
  · rcases hd : drt P β w i with _ | b
    · simp [erO, indS, nbO]
    · simp only [erO, Option.map_some]
      refine indS_le_of_subset (nbO_nonneg (G := G) _) (fun y hy => ?_) z
      simp [nbO, indS, er_subset_nbhd P b _ hy]
  · simp only [indS, notMem_empty, if_false]
    exact nbO_nonneg (G := G) _ _

/-! ### Local costs -/

/-- The local cost `d √(K_bub ℓ(n))` of a set of at most `d` vertices (`n = |V|`). -/
def cloc (n d : ℕ) : ℝ := d * √(HardCore.Walk.bubbleConst d * Geom.ell n)

lemma cloc_nonneg (n d : ℕ) : 0 ≤ cloc n d := by unfold cloc; positivity

include P in
lemma accLe_singleton (hd : 2 ≤ d) (Sst : Finset V) (v : V) :
    AccLe G d Sst (indS {v}) (cloc (Fintype.card V) d) :=
  accLe_small hd P Sst {v} (by simp; omega)

lemma accLe_er (hd : 2 ≤ d) (Sst : Finset V) (b : Dart V d) (i : Fin d) :
    AccLe G d Sst (indS (er P b i)) (cloc (Fintype.card V) d) :=
  accLe_small hd P Sst _ (card_er_le P b i)

/-! ### Word nodes -/

section Word

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
  [∀ j, DecidableEq (Ω j)] [∀ j, Fintype (Ω j)] (c : Ctx V d Ω) {L : ℕ}

/-- The word-node residual map is `a ↦ R_t ∖ U(a)`. -/
lemma Wf_eq (χ : Word d L) (t : ℕ) :
    c.Wf P χ t = fun a => c.Rt P χ t \ Asg.U c.Dw a := by
  funext a
  ext x
  simp only [Ctx.Wf, Ctx.Rt, wResF, wRes, mem_sdiff, mem_union, notMem_empty, or_false, not_or]
  tauto

/-- The continuation residual map is `a ↦ V_s ∖ U(a)`. -/
lemma cWf_eq (χ : Word d L) (t : ℕ) {H : ℕ} (γ : Word d H) (s : ℕ) :
    c.cWf P χ t γ s = fun a => c.cR P χ t γ s \ Asg.U c.Dw a := by
  funext a
  ext x
  simp only [Ctx.cWf, Ctx.cR, cRes, Ctx.Wf, Ctx.Rt, wResF, wRes, mem_sdiff, mem_union,
    notMem_empty, or_false, not_or]
  tauto

/-- The list of the word through `t` dominates its erasures before `t`. -/
lemma indS_emit_le_preL (χ : Word d L) (t : ℕ) (z : V) :
    indS (emit P c.σ₀ χ t) z ≤ c.preL P χ t z := by
  refine (indS_erUp_le P _ χ t z).trans ?_
  unfold Ctx.preL
  refine le_add_of_nonneg_of_le (nbO_nonneg (G := G) _ _) ?_
  exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (Nat.le_succ t))
    (fun _ _ _ => nbO_nonneg (G := G) _ _)

variable (Sst : Finset V) {m : ℕ} (qw : Fin m → V)

/-- The standing facts of the outer start and prior used for the node priors. -/
structure Base : Prop where
  stS : c.st.S ⊆ Sst
  q : ∀ j, qw j ∈ c.D
  σ₀ : ∃ q₀ ∈ c.D, P.nbr c.σ₀.1 c.σ₀.2 = some q₀

lemma Base.of_adm {ℓ : Fin m → ℕ} {σw : Fin m → Dart V d} {ρ : Anova.PW (fun j => Word d (ℓ j))}
    (h : (sysOf P Sst ℓ σw qw ρ).Adm c.st c.D) (j : Fin m) (hσ : c.σ₀ = σw j)
    (hq : P.nbr (σw j).1 (σw j).2 = some (qw j)) : Base P c Sst qw := by
  obtain ⟨⟨u₀, hdir, -⟩, hqD⟩ := h
  refine ⟨?_, hqD, ⟨qw j, hqD j, hσ ▸ hq⟩⟩
  rw [hdir.2.2]; exact erase_subset _ _

lemma Rt_subset (χ : Word d L) (t : ℕ) : c.Rt P χ t ⊆ pSet P c.st c.p \ c.D := by
  intro x hx
  simp only [Ctx.Rt, wRes, mem_sdiff, mem_union, notMem_empty, or_false] at hx
  exact mem_sdiff.2 hx.1

lemma predOut {B : Base P c Sst qw} (χ : Word d L) (t : ℕ) (b : Dart V d)
    (hb : wDart P c.σ₀ χ t = some b) :
    ∃ u, P.nbr b.1 b.2 = some u ∧ u ∉ c.Rt P χ t := by
  obtain ⟨q₀, hq₀D, hq₀⟩ := B.σ₀
  obtain ⟨u, hu, h⟩ := drt_pred P c.σ₀ hq₀ χ t b hb
  refine ⟨u, hu, fun huR => ?_⟩
  rcases h with rfl | h
  · exact (mem_sdiff.1 (Rt_subset P c χ t huR)).2 hq₀D
  · simp only [Ctx.Rt, wRes, mem_sdiff] at huR
    exact huR.2 h

/-- **The word node `t` is in range** (cost `c_P + c_D + c_W`). -/
theorem nodeIn_word (B : Base P c Sst qw) {cP cD cW : ℝ}
    (hP : AccLe G d Sst (indS (Sst \ pSet P c.st c.p)) cP) (hD : AccLe G d Sst (indS c.D) cD)
    (χ : Word d L) (t : ℕ) (hW : AccLe G d Sst (c.preL P χ t) cW) :
    NodeIn P Sst qw (c.Rt P χ t) (wDart P c.σ₀ χ t) (cP + cD + cW) where
  sub := (Rt_subset P c χ t).trans (sdiff_subset.trans ((pSet_subset P c.st c.p).trans B.stS))
  q j hj := (mem_sdiff.1 (Rt_subset P c χ t hj)).2 (B.q j)
  pred b hb _ := predOut P c Sst qw (B := B) χ t b hb
  cost := by
    refine ((hP.add hD).add hW).mono (fun z => ?_) le_rfl
    have h1 : Sst \ c.Rt P χ t ⊆ (Sst \ pSet P c.st c.p ∪ c.D) ∪ emit P c.σ₀ χ t := by
      intro x hx
      simp only [Ctx.Rt, wRes, mem_sdiff, mem_union, notMem_empty, or_false] at hx ⊢
      tauto
    refine (indS_mono h1 z).trans ((indS_union_le _ _ z).trans ?_)
    exact add_le_add ((indS_union_le _ _ z)) (indS_emit_le_preL P c χ t z)

/-! ### Continuation nodes -/

variable {H : ℕ}

lemma indS_cont_le (χ : Word d L) (t : ℕ) (γ : Word d H) (s : ℕ) (z : V) :
    indS (emit P c.σ₀ χ t ∪ erUp P (wDart P c.σ₀ χ t) γ (s + 1)) z ≤ c.cList P χ t γ s z := by
  refine (indS_union_le _ _ z).trans ?_
  refine (add_le_add (indS_erUp_le P _ χ t z) (indS_erUp_le P _ γ (s + 1) z)).trans ?_
  unfold Ctx.cList Ctx.preL
  rw [sum_range_succ' (fun i => nbO G ((drt P (wDart P c.σ₀ χ t) γ i).map Prod.fst) z),
    sum_range_succ (fun i => nbO G (wPiv P c.σ₀ χ i) z)]
  simp only [drt_zero]
  have h0 := nbO_nonneg (G := G) (P.nbr c.σ₀.1 c.σ₀.2) z
  have e : ∑ i ∈ range s, nbO G ((drt P (wDart P c.σ₀ χ t) γ (i + 1)).map Prod.fst) z =
      ∑ i ∈ range s, nbO G (c.cSite P χ t γ (i + 1)) z := rfl
  rw [e]
  have e2 : nbO G ((wDart P c.σ₀ χ t).map Prod.fst) z = nbO G (wPiv P c.σ₀ χ t) z := rfl
  linarith

lemma cR_subset (χ : Word d L) (t : ℕ) (γ : Word d H) (s : ℕ) :
    c.cR P χ t γ s ⊆ c.Rt P χ t := by
  simp only [Ctx.cR, cRes]; exact sdiff_subset

/-- **The continuation node `s ≥ 1` is in range** (cost `c_P + c_D + c_C`, `c_C` the cost of
`cList` at `s − 1`). -/
theorem nodeIn_cont (B : Base P c Sst qw) {cP cD cC : ℝ}
    (hP : AccLe G d Sst (indS (Sst \ pSet P c.st c.p)) cP) (hD : AccLe G d Sst (indS c.D) cD)
    (χ : Word d L) (t : ℕ) (γ : Word d H) (s : ℕ)
    (hC : AccLe G d Sst (c.cList P χ t γ s) cC) :
    NodeIn P Sst qw (c.cR P χ t γ (s + 1)) (c.cDart P χ t γ (s + 1)) (cP + cD + cC) where
  sub := (cR_subset P c χ t γ _).trans
    ((Rt_subset P c χ t).trans (sdiff_subset.trans ((pSet_subset P c.st c.p).trans B.stS)))
  q j hj := (mem_sdiff.1 (Rt_subset P c χ t (cR_subset P c χ t γ _ hj))).2 (B.q j)
  pred b hb hbR := by
    rcases hβ : wDart P c.σ₀ χ t with _ | b₀
    · simp only [Ctx.cDart, hβ, drt_none] at hb; cases hb
    · obtain ⟨q₀', hq₀', hout⟩ := predOut P c Sst qw (B := B) χ t b₀ hβ
      have hb' : drt P (some b₀) γ (s + 1) = some b := by
        simpa only [Ctx.cDart, hβ] using hb
      obtain ⟨u, hu, h⟩ := drt_pred P b₀ hq₀' γ (s + 1) b hb'
      refine ⟨u, hu, fun huR => ?_⟩
      rcases h with rfl | h
      · exact hout (cR_subset P c χ t γ _ huR)
      · simp only [Ctx.cR, cRes, hβ, mem_sdiff] at huR
        exact huR.2 h
  cost := by
    refine ((hP.add hD).add hC).mono (fun z => ?_) le_rfl
    have h1 : Sst \ c.cR P χ t γ (s + 1) ⊆ (Sst \ pSet P c.st c.p ∪ c.D) ∪
        (emit P c.σ₀ χ t ∪ erUp P (wDart P c.σ₀ χ t) γ (s + 1)) := by
      intro x hx
      simp only [Ctx.cR, cRes, Ctx.Rt, wRes, mem_sdiff, mem_union, notMem_empty, or_false] at hx ⊢
      tauto
    refine (indS_mono h1 z).trans ((indS_union_le _ _ z).trans ?_)
    exact add_le_add ((indS_union_le _ _ z)) (indS_cont_le P c χ t γ s z)

/-- The continuation node `0` is the word node `t`. -/
lemma cR_zero (χ : Word d L) (t : ℕ) (γ : Word d H) : c.cR P χ t γ 0 = c.Rt P χ t := by
  simp [Ctx.cR, cRes, erUp_zero]

lemma cDart_zero (χ : Word d L) (t : ℕ) (γ : Word d H) :
    c.cDart P χ t γ 0 = wDart P c.σ₀ χ t := rfl

end Word

end CriticalCounting.Walks.Prop31.WordA
