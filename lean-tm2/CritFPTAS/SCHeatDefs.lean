import CritFPTAS.SCRP
import CritFPTAS.SCAnPoisson
import CritFPTAS.SCAngHC
import CritFPTAS.SCAngSSM

/-!
# SC-HEAT, definitions (sorry-free): hard-core Gibbs measures on finite trees of words

Obligation `scheat` (spin-core cluster **SC-HEAT**, `proof/heat.md` (H1)–(H13); design log
`formalization/reports/SCHEAT-design.md`). This module holds **only fixed definitions** and a few
proved facts about them; the frozen statements are in `SCHeatNodes.lean` (open nodes) and
`SCHeat.lean` (targets, proved from the nodes).

## The model (heat.md, first paragraph)

"Consider a rooted tree, with noninitial branching at most `d`, root degree at most `d+1`,
positive activities in a fixed compact subinterval of `(0,λ_c]` or zero. Remove forced vacancies
and use the component of the root. Allow attached fixed spins, even if a spin appears at several
exterior incidences."

* **Vertices** are root-first words `γ : List α` over a finite alphabet `α` with
  `card α ≤ d + 1` (the frame of `SCAngTree`); the root is `[]`, the depth of `γ` is `γ.length`.
  The tree graph is `treeG α` (`γ ∼ γ ++ [i]`).
* **Free sites** `S : Finset (List α)`: the sites of positive activity that are not forced vacant.
  Zero activities, permanently removed sites and forced vacancies are encoded **by deletion** from
  `S`; an occupied exterior spin deletes its interior neighbours (heat §4: "At every interior node
  meeting pins replace its activity by zero if a pin is occupied"). This is the pin convention of
  `SCAnPoisson` (`hcΩ`: "a vacant pin is absent, an occupied pin deletes its neighbours").
* **Configurations** are the independent subsets of `S` (`Cfg S = hcΩ (treeG α) S`), with weight
  `hcWt = ∏_{v∈I} λ_v`; `hcE S lam f` is the Gibbs expectation. The heat-bath residual of heat.md,
  `D_v = σ_v − μ[σ_v | σ_{−v}]`, is `hcD (treeG α) lam v I = σ_v − λ_v/(1+λ_v)·1{no occupied
  neighbour}` (`hD`), reused from `SCAnPoisson`.
* **Messages.** `occMsg S lam v` is the Gibbs probability that `v` is occupied in the subtree of
  `v` ("the probability of occupancy in the descendant tree with predecessor vacant", heat.md
  `p_v`). The recursion `p_v = λ_v∏(1−p_c)/(1+λ_v∏(1−p_c))` is the open node `tree_rec`.
* **Pinned trees** (heat §4, (H11)–(H13)): terminal leaves `P` (boundary incidences, words whose
  parent is in `S`) carry labels `lab : List α → Z` of exterior sites; an assignment
  `τ : Z → Bool` deletes the parents of occupied pins (`pinS`). The root and neighbour
  predictions are `predObs`.
* **Observation level** (heat §1, (H2)): `condLev` (conditional expectation given the level-`l`
  spins `B_l`), `postMsg` (the posterior `p*_v`), `Hrat` (`H_v = (1−p*_v)/q_v`), the defects
  `thetaB`, `thetaInf` and the rates `epsH` of C-3 Lemma B.
* **Tilts** (heat (H10)): `tiltE` (expectation under `ν ∝ e^g μ`) and `flipD` (`Δ_u g`, zero at
  forced spins).

* **Re-rooting** (v2): `shiftS S v` (the subtree of `v` as a tree rooted at `v`) and `shiftL`.

Reused: `SCAn.Poisson.hcΩ`, `hcWt`, `hcD`; `CritFPTAS.indepSets`, `CritFPTAS.lamc`;
`SCAng.pathW`, `SCAng.PrefixFree`; `SCRP.parOcc`, `SCRP.truncRoute`.

**v2 (statement review, 2026-12-23; design log §10).** `PinTree` has the new field `root_mem` (the
root is free; C1, blocking); `IsCritReg` no longer fixes the root activity (C2); `shiftS`, `shiftL`
are new (C5); the docstrings of `thetaB`/`thetaInf` record the free-children deviation (C9); the
proved helpers `hcE_linObs`, `rpow_wsum_le`, `sum_level_le` moved here from `SCHeat.lean`, and
`thetaB_le_thetaInf`, `thetaB_nonneg`, `thetaInf_nonneg`, `shiftS_nil`, `shiftL_nil` are new.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CritFPTAS.SCHeat

open CritFPTAS CritFPTAS.SCAng CritFPTAS.SCRP CritFPTAS.SCAn.Poisson

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ### The tree graph on words -/

/-- Adjacency of the tree of words: `γ ∼ γ ++ [i]`. -/
def treeAdj (γ δ : List α) : Prop := (∃ i, δ = γ ++ [i]) ∨ (∃ i, γ = δ ++ [i])

lemma treeAdj_irrefl (γ : List α) : ¬ treeAdj γ γ := by
  rintro (⟨i, h⟩ | ⟨i, h⟩) <;> have := congrArg List.length h <;> simp at this

/-- The tree graph on the words over `α`. -/
def treeG (α : Type*) [Fintype α] [DecidableEq α] : SimpleGraph (List α) where
  Adj := treeAdj
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun γ h => treeAdj_irrefl γ h⟩

instance treeG_decRel : DecidableRel (treeG α).Adj := fun γ δ =>
  inferInstanceAs (Decidable ((∃ i, δ = γ ++ [i]) ∨ (∃ i, γ = δ ++ [i])))

/-! ### Gibbs measures on free site sets -/

/-- Configurations: the independent subsets of the free sites `S` in the tree graph. -/
abbrev Cfg (S : Finset (List α)) : Type _ := hcΩ (treeG α) S

/-- Hard-core weight `∏_{v∈I} λ_v`. -/
def wt (S : Finset (List α)) (lam : List α → ℝ) (I : Cfg S) : ℝ := hcWt (treeG α) S lam I

/-- The partition function. -/
def hcZ (S : Finset (List α)) (lam : List α → ℝ) : ℝ := ∑ I : Cfg S, wt S lam I

/-- The Gibbs expectation of a function of the occupied set. -/
def hcE (S : Finset (List α)) (lam : List α → ℝ) (f : Finset (List α) → ℝ) : ℝ :=
  (∑ I : Cfg S, wt S lam I * f I.1) / hcZ S lam

/-- The spin of site `x`: `σ_x = 1{x ∈ J}`. -/
def ind (x : List α) (J : Finset (List α)) : ℝ := if x ∈ J then 1 else 0

/-- The marginal occupation probability `μ(σ_x = 1)`. -/
def marg (S : Finset (List α)) (lam : List α → ℝ) (x : List α) : ℝ := hcE S lam (ind x)

/-- The descendants of `v` (including `v`) among the free sites. -/
def subtree (S : Finset (List α)) (v : List α) : Finset (List α) := S.filter (fun γ => v <+: γ)

/-- The **message** `p_v`: occupation probability of `v` in its subtree, i.e. with the predecessor
vacant (heat.md: "the probability of occupancy in the descendant tree with predecessor vacant"). -/
def occMsg (S : Finset (List α)) (lam : List α → ℝ) (v : List α) : ℝ := marg (subtree S v) lam v

/-- The free sites at depth `k`. -/
def level (S : Finset (List α)) (k : ℕ) : Finset (List α) := S.filter (fun γ => γ.length = k)

/-- The occupied sites of `J` at depth `k` (the level-`k` spins `B_k`). -/
def lev (k : ℕ) (J : Finset (List α)) : Finset (List α) := J.filter (fun γ => γ.length = k)

/-- The free children of `v`. -/
def kids (S : Finset (List α)) (v : List α) : Finset (List α) :=
  (univ.filter (fun i => v ++ [i] ∈ S)).image (fun i => v ++ [i])

/-- The heat-bath residual `D_z = σ_z − μ[σ_z | σ_{−z}]` (reused `hcD`). -/
def hD (lam : List α → ℝ) (z : List α) (J : Finset (List α)) : ℝ := hcD (treeG α) lam z J

/-- A **bounded linear root and neighbour observable** `a₀σ_o + Σᵢ wᵢσ_{[i]}` (heat.md (H1): "The
same estimate holds for a spin adjacent to `o` … and for a bounded linear combination of these
observables"). -/
def linObs (a0 : ℝ) (w : α → ℝ) (J : Finset (List α)) : ℝ := a0 * ind [] J + ∑ i, w i * ind [i] J

/-- The C5 edge weight of the messages, `√(p_v p_{v i})` (= the absolute angular derivative). -/
def msgRow (S : Finset (List α)) (lam : List α → ℝ) (v : List α) (i : α) : ℝ :=
  Real.sqrt (occMsg S lam v * occMsg S lam (v ++ [i]))

/-- **The heat setting** (heat.md, first paragraph): `card α ≤ d+1` (root degree at most `d+1`),
noninitial branching at most `d` among the free sites, activities in `[λ₋, λ_c]` on the free
sites (zero activities and forced vacancies are deleted). -/
structure HeatTree (d : ℕ) (lamLo : ℝ) (S : Finset (List α)) (lam : List α → ℝ) : Prop where
  card_le : Fintype.card α ≤ d + 1
  branch : ∀ v : List α, v ≠ [] → (univ.filter (fun i => v ++ [i] ∈ S)).card ≤ d
  lam_lo : ∀ v ∈ S, lamLo ≤ lam v
  lam_hi : ∀ v ∈ S, lam v ≤ lamc d

/-! ### Pinned trees (heat.md §4) -/

/-- The free sites under the exterior assignment `τ`: the parents of occupied pins are deleted. -/
def pinS (S P : Finset (List α)) {Z : Type*} (lab : List α → Z) (τ : Z → Bool) :
    Finset (List α) :=
  S.filter (fun v => ∀ γ ∈ P, γ.dropLast = v → τ (lab γ) = false)

/-- The root/neighbour prediction under the exterior assignment `τ` ("the root prediction"). -/
def predObs (S P : Finset (List α)) {Z : Type*} (lab : List α → Z) (lam : List α → ℝ)
    (τ : Z → Bool) (a0 : ℝ) (w : α → ℝ) : ℝ :=
  hcE (pinS S P lab τ) lam (linObs a0 w)

/-- The absolute angular derivatives of the messages at the assignment `τ`. -/
def msgW (S P : Finset (List α)) {Z : Type*} (lab : List α → Z) (lam : List α → ℝ)
    (τ : Z → Bool) : List α → α → ℝ :=
  msgRow (pinS S P lab τ) lam

/-- **A pinned tree** (heat.md §4: "the boundary incidences are terminal leaves … Allow missing
slots as leaves fixed vacant"): the heat setting for the interior `S`, terminal incidences `P`
disjoint from `S`, each attached to a free site, and at most `d` children (free or terminal) at
every noninitial vertex.

**The root is a free site** (`root_mem`; statement review v2, change C1). heat.md, first paragraph:
"Remove forced vacancies and use the component of the root"; (H12): "A zero vertex on that part
disconnects the destination". Without `root_mem` the weights `T_γ = C·truncRoute (msgW …) C₀ γ` of
(H12) start with the root factor `√(p_o p_{[i]}) = 0` while a neighbour prediction still depends on
the pins (review counterexample: the path `{[0],…,[0]^n}` with the root deleted). An exterior
assignment may still delete the root (`pinS`), which balance confines to trees of bounded depth. -/
structure PinTree (d : ℕ) (lamLo : ℝ) (S P : Finset (List α)) (lam : List α → ℝ) : Prop where
  root_mem : ([] : List α) ∈ S
  card_le : Fintype.card α ≤ d + 1
  disj : Disjoint S P
  pin_par : ∀ γ ∈ P, γ ≠ [] ∧ γ.dropLast ∈ S
  branch : ∀ v : List α, v ≠ [] → (univ.filter (fun i => v ++ [i] ∈ S ∪ P)).card ≤ d
  lam_lo : ∀ v ∈ S, lamLo ≤ lam v
  lam_hi : ∀ v ∈ S, lam v ≤ lamc d

/-- "The same label occurring at most `Δ` times on the tree". -/
def MultBound {Z : Type*} [DecidableEq Z] (Δ : ℕ) (P : Finset (List α)) (lab : List α → Z) :
    Prop :=
  ∀ z : Z, (P.filter (fun γ => lab γ = z)).card ≤ Δ

/-- **Balance** (heat.md (H12): "a balanced tree in which every remaining height lies between the
shortest and at most a constant times the shortest remaining leaf distance at that vertex"). -/
def IsBalanced (K : ℝ) (S P : Finset (List α)) : Prop :=
  ∀ v ∈ S, ∀ γ ∈ P, ∀ γ' ∈ P, v <+: γ → v <+: γ' →
    ((γ.length - v.length : ℕ) : ℝ) ≤ K * ((γ'.length - v.length : ℕ) : ℝ)

/-- **Critical regular** (heat.md (H13): "the full critical forward tree"; "a balanced regular
branch"): all noninitial activities are `λ_c` and every free vertex has at least `d` children (free
or terminal); with `PinTree.branch`, exactly `d` off the root. The root activity is only required
to lie in `[λ₋, λ_c]` (by `PinTree`): statement review v2, change C2; overlap.md: "(H13) …
allowing a bounded number of initial steps for a neighbor observable or the changed initial
activity" (only the root factor of a route product depends on the root activity). -/
def IsCritReg (d : ℕ) (S P : Finset (List α)) (lam : List α → ℝ) : Prop :=
  (∀ v ∈ S, v ≠ [] → lam v = lamc d) ∧
    (∀ v ∈ S, d ≤ (univ.filter (fun i => v ++ [i] ∈ S ∪ P)).card)

/-! ### The observation level (heat.md §1, (H2); C-3 Lemma B) -/

/-- Conditional expectation given the level-`l` spins: `E[f | B_l = β]`. -/
def condLev (S : Finset (List α)) (lam : List α → ℝ) (l : ℕ) (f : Finset (List α) → ℝ)
    (β : Finset (List α)) : ℝ :=
  (∑ I : Cfg S, if lev l I.1 = β then wt S lam I * f I.1 else 0) /
    (∑ I : Cfg S, if lev l I.1 = β then wt S lam I else 0)

/-- The spin of the predecessor of `s` (an absent predecessor is vacant). -/
def parInd (s : List α) (J : Finset (List α)) : ℝ := if s ≠ [] ∧ s.dropLast ∈ J then 1 else 0

/-- The level innovation `Y_s = σ_s − p_s(1 − σ_{par(s)})` of (H2). -/
def Ysh (S : Finset (List α)) (lam : List α → ℝ) (s : List α) (J : Finset (List α)) : ℝ :=
  ind s J - occMsg S lam s * (1 - parInd s J)

/-- The tree above level `l` with the level-`l` data `β` pinned (an occupied level-`l` site
deletes its predecessor). -/
def truncPin (S : Finset (List α)) (l : ℕ) (β : Finset (List α)) : Finset (List α) :=
  (S.filter (fun v => v.length < l)).filter (fun v => ∀ s ∈ β, s.dropLast ≠ v)

/-- The **posterior message** `p*_u(β)`: occupancy of `u` with predecessor vacant given the
observed level-`l` spins below `u` (heat.md (H2)/(H3); `p*_u = σ_u` on the level itself). -/
def postMsg (S : Finset (List α)) (lam : List α → ℝ) (l : ℕ) (β : Finset (List α))
    (u : List α) : ℝ :=
  if u.length = l then ind u β else occMsg (truncPin S l β) lam u

/-- `H_u = (1 − p*_u)/q_u` (heat.md (H3)). -/
def Hrat (S : Finset (List α)) (lam : List α → ℝ) (l : ℕ) (β : Finset (List α))
    (u : List α) : ℝ :=
  (1 - postMsg S lam l β u) / (1 - occMsg S lam u)

/-- The defect `θ^B(v)` of C-3 §2 at the actual level data `β`: the largest deviation from `1/d`
of the baseline and posterior messages of `v` and of its free children.

Deliberate deviation (statement review v2, recorded in SCHEAT-design §3): C-3 also counts pin
children ("a pin child counts with `p_c=p*_c=σ_c`"); here only free children (`kids S v`) count, so
the formal `θ` is at most C-3's and every bound stated with it is at least as strong as the
source's. Lemma A still holds: absent children have `H ≡ 1`, and `|p_v(t)−p| ≤ (1+2L_f)θ` needs
only the free children. -/
def thetaB (d : ℕ) (S : Finset (List α)) (lam : List α → ℝ) (l : ℕ) (β : Finset (List α))
    (v : List α) : ℝ :=
  (insert v (kids S v)).sup' (insert_nonempty _ _)
    (fun u => max |occMsg S lam u - (d : ℝ)⁻¹| |postMsg S lam l β u - (d : ℝ)⁻¹|)

/-- The defect `θ^∞(v)` of C-3 §2: as `thetaB`, with the posterior deviation maximized over all
level-`l` data (free children only, as in `thetaB`). -/
def thetaInf (d : ℕ) (S : Finset (List α)) (lam : List α → ℝ) (l : ℕ) (v : List α) : ℝ :=
  (insert v (kids S v)).sup' (insert_nonempty _ _)
    (fun u => max |occMsg S lam u - (d : ℝ)⁻¹|
      ((level S l).powerset.sup' (powerset_nonempty _)
        (fun β' => |postMsg S lam l β' u - (d : ℝ)⁻¹|)))

/-- The rates of C-3 Lemma B: `ε_h = e^{C√h} d^{−h/2}` for `h > h₀`, and `1` for `h ≤ h₀`. -/
def epsH (d : ℕ) (C : ℝ) (h₀ h : ℕ) : ℝ :=
  if h ≤ h₀ then 1 else Real.exp (C * Real.sqrt h) * ((Real.sqrt d)⁻¹) ^ h

/-- The tree truncated at level `l` with the level-`(l+1)` data `β'` pinned ((H9): "use (H2) for
the truncated tree to level `l` with the lower pins fixed"). -/
def trunc1 (S : Finset (List α)) (l : ℕ) (β' : Finset (List α)) : Finset (List α) :=
  (S.filter (fun v => v.length ≤ l)).filter (fun v => ∀ s ∈ β', s.dropLast ≠ v)

/-! ### Tilted laws (heat.md (H10)) -/

/-- The expectation under the tilt `ν ∝ e^g μ`. -/
def tiltE (S : Finset (List α)) (lam : List α → ℝ) (g f : Finset (List α) → ℝ) : ℝ :=
  (∑ I : Cfg S, Real.exp (g I.1) * wt S lam I * f I.1) /
    (∑ I : Cfg S, Real.exp (g I.1) * wt S lam I)

/-- The flip difference `Δ_u g(J) = g(J ∪ {u}) − g(J ∖ {u})`, and `0` at forced spins ("with
`Δg=0` at forced spins"). -/
def flipD (S : Finset (List α)) (g : Finset (List α) → ℝ) (u : List α) (J : Finset (List α)) :
    ℝ :=
  if insert u (J.erase u) ∈ indepSets (treeG α) S then g (insert u (J.erase u)) - g (J.erase u)
  else 0

/-! ### Re-rooting (statement review v2, change C5: shared input of the node `reroot`) -/

/-- The subtree of `v`, re-rooted at `v`: the words `γ` with `v ++ γ ∈ S` (heat.md §3: "Continue
each last-level innovation on its descendant tree with the incoming parent vacant"; "Use the weaker
block estimate on each innovation below its own vertex"). -/
def shiftS (S : Finset (List α)) (v : List α) : Finset (List α) :=
  (subtree S v).image (fun γ => γ.drop v.length)

/-- The activities of the re-rooted tree: `γ ↦ λ_{v ++ γ}`. -/
def shiftL (lam : List α → ℝ) (v : List α) : List α → ℝ := fun γ => lam (v ++ γ)

/-! ### Proved facts about the definitions -/

lemma subtree_nil (S : Finset (List α)) : subtree S [] = S := by
  unfold subtree; exact filter_true_of_mem fun γ _ => List.nil_prefix

/-- The root message is the root marginal. -/
lemma occMsg_nil (S : Finset (List α)) (lam : List α → ℝ) : occMsg S lam [] = marg S lam [] := by
  unfold occMsg; rw [subtree_nil]

/-- Under any exterior assignment a pinned tree is in the heat setting. -/
lemma PinTree.heat {d : ℕ} {lamLo : ℝ} {S P : Finset (List α)} {lam : List α → ℝ}
    (h : PinTree d lamLo S P lam) {Z : Type*} (lab : List α → Z) (τ : Z → Bool) :
    HeatTree d lamLo (pinS S P lab τ) lam where
  card_le := h.card_le
  branch v hv := le_trans (card_le_card fun i hi => by
    simp only [mem_filter, mem_univ, true_and, pinS, mem_union] at hi ⊢
    exact Or.inl hi.1) (h.branch v hv)
  lam_lo v hv := h.lam_lo v (mem_filter.1 hv).1
  lam_hi v hv := h.lam_hi v (mem_filter.1 hv).1

lemma msgRow_nonneg (S : Finset (List α)) (lam : List α → ℝ) (v : List α) (i : α) :
    0 ≤ msgRow S lam v i := Real.sqrt_nonneg _

lemma msgW_nonneg (S P : Finset (List α)) {Z : Type*} (lab : List α → Z) (lam : List α → ℝ)
    (τ : Z → Bool) (v : List α) (i : α) : 0 ≤ msgW S P lab lam τ v i := msgRow_nonneg _ _ _ _

/-- The bounded linear observable as a sum over `Option α` (`none` is the root). -/
lemma linObs_eq (a0 : ℝ) (w : α → ℝ) (J : Finset (List α)) :
    linObs a0 w J = ∑ x : Option α, (Option.elim x a0 w) * ind (Option.elim x [] (fun i => [i])) J := by
  rw [Fintype.sum_option]; rfl

/-- Re-rooting at the root is the identity. -/
lemma shiftS_nil (S : Finset (List α)) : shiftS S [] = S := by
  unfold shiftS; rw [subtree_nil]; simp

lemma shiftL_nil (lam : List α → ℝ) : shiftL lam [] = lam := rfl

/-- `θ^B ≤ θ^∞` (C-3 Corollary R: "`θ^B≤θ^∞`"). -/
lemma thetaB_le_thetaInf (d : ℕ) (S : Finset (List α)) (lam : List α → ℝ) (l : ℕ)
    {β : Finset (List α)} (hβ : β ⊆ level S l) (v : List α) :
    thetaB d S lam l β v ≤ thetaInf d S lam l v := by
  unfold thetaB thetaInf
  refine sup'_le _ _ fun u hu => le_trans ?_ (le_sup' _ hu)
  exact max_le_max le_rfl (le_sup' (fun β' => |postMsg S lam l β' u - (d : ℝ)⁻¹|)
    (mem_powerset.2 hβ))

lemma thetaB_nonneg (d : ℕ) (S : Finset (List α)) (lam : List α → ℝ) (l : ℕ)
    (β : Finset (List α)) (v : List α) : 0 ≤ thetaB d S lam l β v := by
  unfold thetaB
  exact le_trans (le_max_of_le_left (abs_nonneg (occMsg S lam v - (d : ℝ)⁻¹)))
    (le_sup' (fun u => max |occMsg S lam u - (d : ℝ)⁻¹| |postMsg S lam l β u - (d : ℝ)⁻¹|)
      (mem_insert_self v _))

lemma thetaInf_nonneg (d : ℕ) (S : Finset (List α)) (lam : List α → ℝ) (l : ℕ) (v : List α) :
    0 ≤ thetaInf d S lam l v := by
  unfold thetaInf
  exact le_trans (le_max_of_le_left (abs_nonneg (occMsg S lam v - (d : ℝ)⁻¹)))
    (le_sup' (fun u => max |occMsg S lam u - (d : ℝ)⁻¹|
      ((level S l).powerset.sup' (powerset_nonempty _)
        (fun β' => |postMsg S lam l β' u - (d : ℝ)⁻¹|))) (mem_insert_self v _))

/-! ### Proved helpers (moved from `SCHeat.lean` in v2 so that node files can use them) -/

/-- Linearity of the Gibbs expectation on the bounded linear observables. -/
lemma hcE_linObs (S : Finset (List α)) (lam : List α → ℝ) (a0 : ℝ) (w : α → ℝ) :
    hcE S lam (linObs a0 w) = a0 * marg S lam [] + ∑ i, w i * marg S lam [i] := by
  have e : ∀ I : Cfg S, wt S lam I * linObs a0 w I.1 =
      a0 * (wt S lam I * ind [] I.1) + ∑ i, w i * (wt S lam I * ind [i] I.1) := fun I => by
    unfold linObs; rw [mul_add, mul_sum]
    congr 1
    · ring
    · exact sum_congr rfl fun i _ => by ring
  unfold hcE marg
  rw [sum_congr rfl fun I _ => e I, sum_add_distrib]
  have e2 : ∑ I : Cfg S, ∑ i, w i * (wt S lam I * ind [i] I.1) =
      ∑ i, w i * ∑ I : Cfg S, wt S lam I * ind [i] I.1 := by
    rw [Finset.sum_comm]
    exact sum_congr rfl fun i _ => (mul_sum _ _ _).symm
  rw [e2, ← mul_sum, add_div, sum_div]
  congr 1
  · exact mul_div_assoc _ _ _
  · exact sum_congr rfl fun i _ => mul_div_assoc _ _ _

/-- Weighted power mean with total weight at most one: `(Σ uᵢtᵢ)^b ≤ Σ uᵢtᵢ^b`. -/
lemma rpow_wsum_le {ι : Type*} (s : Finset ι) {b : ℝ} (hb : 1 ≤ b) (u t : ι → ℝ)
    (hu : ∀ i, 0 ≤ u i) (ht : ∀ i, 0 ≤ t i) (hu1 : ∑ i ∈ s, u i ≤ 1) :
    (∑ i ∈ s, u i * t i) ^ b ≤ ∑ i ∈ s, u i * t i ^ b := by
  have hb0 : 0 < b := lt_of_lt_of_le one_pos hb
  have hH := Real.inner_le_weight_mul_Lp_of_nonneg s hb u t hu ht
  have hS0 : 0 ≤ ∑ i ∈ s, u i := sum_nonneg fun i _ => hu i
  have hM0 : 0 ≤ ∑ i ∈ s, u i * t i ^ b :=
    sum_nonneg fun i _ => mul_nonneg (hu i) (Real.rpow_nonneg (ht i) _)
  have h1 : (∑ i ∈ s, u i) ^ (1 - b⁻¹) ≤ 1 :=
    Real.rpow_le_one hS0 hu1 (by rw [sub_nonneg]; exact inv_le_one_of_one_le₀ hb)
  have h2 : ∑ i ∈ s, u i * t i ≤ (∑ i ∈ s, u i * t i ^ b) ^ b⁻¹ :=
    hH.trans (by
      calc (∑ i ∈ s, u i) ^ (1 - b⁻¹) * (∑ i ∈ s, u i * t i ^ b) ^ b⁻¹
          ≤ 1 * (∑ i ∈ s, u i * t i ^ b) ^ b⁻¹ :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hM0 _)
        _ = _ := one_mul _)
  calc (∑ i ∈ s, u i * t i) ^ b ≤ ((∑ i ∈ s, u i * t i ^ b) ^ b⁻¹) ^ b :=
        Real.rpow_le_rpow (sum_nonneg fun i _ => mul_nonneg (hu i) (ht i)) h2 hb0.le
    _ = ∑ i ∈ s, u i * t i ^ b := Real.rpow_inv_rpow hM0 hb0.ne'

/-- A sum over words of length `k` is dominated by the sum over all words of length `k`. -/
lemma sum_level_le (T : Finset (List α)) (k : ℕ)
    (hT : ∀ γ ∈ T, γ.length = k) (F : List α → ℝ) (hF : ∀ γ, 0 ≤ F γ) :
    ∑ γ ∈ T, F γ ≤ ∑ f : Fin k → α, F (List.ofFn f) := by
  rw [← sum_image (s := (univ : Finset (Fin k → α))) (g := List.ofFn)
    (fun f _ g _ h => List.ofFn_injective h)]
  refine sum_le_sum_of_subset_of_nonneg (fun γ hγ => mem_image.2
    ⟨fun i => γ.get (i.cast (hT γ hγ).symm), mem_univ _, ?_⟩) (fun _ _ _ => hF _)
  apply List.ext_get (by simp [hT γ hγ])
  intro n h1 h2
  simp

/-- Non-vacuity witness: the empty tree is in the heat setting whenever `card α ≤ d+1`. -/
lemma heatTree_empty {d : ℕ} {lamLo : ℝ} (hα : Fintype.card α ≤ d + 1) (lam : List α → ℝ) :
    HeatTree d lamLo (∅ : Finset (List α)) lam where
  card_le := hα
  branch _ _ := by simp
  lam_lo _ h := absurd h (notMem_empty _)
  lam_hi _ h := absurd h (notMem_empty _)

/-! ### Non-vacuity witnesses (the full critical forward tree of depth one) -/

section Witness

/-- The star `S = {[]}` with all `d` children pinned: the full critical forward tree of depth one
(heat.md (H13)), over the alphabet `Fin d`. -/
def starP (d : ℕ) : Finset (List (Fin d)) := univ.image (fun i => [i])

lemma mem_starP {d : ℕ} {γ : List (Fin d)} : γ ∈ starP d ↔ ∃ i, γ = [i] := by
  unfold starP; simp [eq_comm]

/-- Non-vacuity: the star is a pinned tree (labels = the pin words themselves). -/
lemma pinTree_star {d : ℕ} {lamLo : ℝ} (hlo : lamLo ≤ lamc d) :
    PinTree d lamLo ({[]} : Finset (List (Fin d))) (starP d) (fun _ => lamc d) where
  root_mem := mem_singleton_self _
  card_le := by simp
  disj := by
    rw [Finset.disjoint_left]
    intro γ hγ hP
    obtain ⟨i, rfl⟩ := mem_starP.1 hP
    simp at hγ
  pin_par γ hγ := by
    obtain ⟨i, rfl⟩ := mem_starP.1 hγ
    simp
  branch v hv := by
    have : (univ.filter (fun i => v ++ [i] ∈ ({[]} : Finset (List (Fin d))) ∪ starP d)) = ∅ := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_union, mem_singleton, notMem_empty,
        iff_false, not_or, mem_starP]
      refine ⟨fun h => by simpa using congrArg List.length h, fun ⟨j, h⟩ => ?_⟩
      have := congrArg List.length h
      simp at this
      exact hv this
    rw [this]; simp
  lam_lo _ _ := hlo
  lam_hi _ _ := le_rfl

/-- Non-vacuity: the star is balanced with constant one. -/
lemma isBalanced_star (d : ℕ) :
    IsBalanced 1 ({[]} : Finset (List (Fin d))) (starP d) := by
  intro v hv γ hγ γ' hγ' _ _
  obtain ⟨i, rfl⟩ := mem_starP.1 hγ
  obtain ⟨j, rfl⟩ := mem_starP.1 hγ'
  simp at hv
  subst hv
  simp

/-- Non-vacuity: with the pin words as labels, every label occurs at most once. -/
lemma multBound_star (d : ℕ) : MultBound 1 (starP d) (fun γ : List (Fin d) => γ) := by
  intro z
  refine card_le_one.2 fun a ha b hb => ?_
  have h1 : a = z := (mem_filter.1 ha).2
  have h2 : b = z := (mem_filter.1 hb).2
  rw [h1, h2]

/-- Non-vacuity: the star is critical regular (all `d` children of the root are present). -/
lemma isCritReg_star (d : ℕ) :
    IsCritReg d ({[]} : Finset (List (Fin d))) (starP d) (fun _ => lamc d) := by
  refine ⟨fun _ _ _ => rfl, fun v hv => ?_⟩
  simp only [mem_singleton] at hv
  subst hv
  have : (univ.filter (fun i : Fin d => [] ++ [i] ∈ ({[]} : Finset (List (Fin d))) ∪ starP d)) =
      univ := by
    ext i
    simp only [mem_filter, mem_univ, true_and, iff_true, List.nil_append, mem_union]
    exact Or.inr (mem_starP.2 ⟨i, rfl⟩)
  rw [this]; simp

/-- Non-vacuity: the root alone is a heat tree (any alphabet of size `≤ d+1`). -/
lemma heatTree_root {d : ℕ} {lamLo : ℝ} (hα : Fintype.card α ≤ d + 1) (hlo : lamLo ≤ lamc d) :
    HeatTree d lamLo ({[]} : Finset (List α)) (fun _ => lamc d) where
  card_le := hα
  branch v hv := by
    have : (univ.filter (fun i => v ++ [i] ∈ ({[]} : Finset (List α)))) = ∅ := by
      ext i; simp
    rw [this]; simp
  lam_lo _ _ := hlo
  lam_hi _ _ := le_rfl

end Witness

end CritFPTAS.SCHeat
