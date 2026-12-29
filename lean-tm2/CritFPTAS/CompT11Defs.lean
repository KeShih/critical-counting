import CritFPTAS.SCProjDefs
import CritFPTAS.SCLevelsStmts

/-!
# COMP-T11, definitions (sorry-free): the (K3) bridge from SC-PROJECTION to SC-LEVELS

Composition task T11 (`reports/COMPOSITION-PLAN.md` §3, `reports/INTERFACES.md` §2.6 item 4; report
`reports/COMP-T11.md`). Consumer: `SCLevels.K3Iface` (`SCLevelsStmts.lean:74`), used by
`SCLevels.lv_n9w`, `lv_n15` (`SCLevels.lean:143, 268`) through the node `N.tree`. Producer: SC-PROJ
`k3_graph` (`SCProjNodes.lean:316`) and the (K6) first bound `K6First` (`SCProjDefs.lean:502`).

## Contents
* §1 **Local copies** of frozen SC-PROJ statements (interface-first, LOCAL_WORKFLOW §4c), each checked
  in scratch by `example : <copy> := @<upstream>` (report §3): `K3GraphCopy` (= type of
  `SC.Proj.k3_graph`), `K3COmitCopy` (= type of `SC.Proj.k3C_omit`, `SCProjNodes.lean:244`),
  `K6FirstCopy` (= the `K6First` part of `SC.Proj.k6`/`k6_first`, `SCProjNodes.lean:639, 697`).
* §2 **The balance-K form** `K6FirstB n K` of `K6First` (`K6FirstB n 4 = K6First n` by `rfl`) and the
  INTERFACE-PENDING export `K6FirstBalIface` (owner SC-PROJ; report §2: the frozen `K6First` fixes
  balance `4`, while `K3Iface` quantifies over every balance constant `K`).
* §3 `K3IfaceAt d K α`, the body of `K3Iface d` at fixed `K, α` (`K3Iface d ↔ ∀ K α, α < 1 → …` by
  `Iff.rfl`).
* §4 **The cut layout**: from a forward cut `T : Cut V (n+1)` the slot tree `layT T : PTree n` (used
  child slots enumerated in increasing order into the `n+1` tree slots), the position-to-word map
  `wordOf`, the realization `layLab`, the Prop form `IsRealize` of `SC.Proj.Realize` with its
  constructor `mkRealize`, and the regrouped coefficient `czOf` (`Cz v σ = Σ_{γ ∈ nodes, lab γ = v}
  k3C`, at a vacant issuing pivot, no stops, no promotions).
* §5 Proved facts used by the assembly (no `sorry`).

Reused (exact names): `SC.Proj.{Pos, nodes, leaves, actT, shortAt, promAt, StopOK, isRegOf, k3C,
tv, yUX, pN, bv, sp, TFeas, Realize, pullS, dpow, K6First}`, `Probe2Layout.{PTree, Balanced, mn,
mx}`, `SC.Words.yInc`, `SCLevels.{K3Iface, fcCut}`, `SCCutsPre.{Cut, IsCut, IsGeod, IsBal, muC,
occB}`, `SCProb.{hbRes, flipAt, occSet}`, `SCAn.Poisson.hcD`, `CritFPTAS.indepSets`.

No `sorry`, `admit`, `native_decide`, `axiom`, `opaque`, `implemented_by`, `extern`, `unsafe`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.CompT11

open Finset CritFPTAS.Probe2Layout CritFPTAS.Probe2Layout.PTree CritFPTAS.SC.Proj
open CritFPTAS.SCCutsPre (Cut)

/-! ## 1. Local copies of frozen SC-PROJ statements -/

/-- **Copy of `SC.Proj.k3_graph`** (`SCProjNodes.lean:316`, frozen `scproj`, sha256 `3a09a7bd…`), its
type verbatim as a `Prop` (target (K3), graph form). -/
def K3GraphCopy : Prop :=
  ∀ {n : ℕ}, 2 ≤ n + 1 → ∀ {L b : ℕ}, 1 ≤ L → 2 ≤ b → ∀ {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) (T0 : PTree n) (stopped : Pos n → Bool),
    StopOK L b T0 stopped → ∀ (st : Pos n → Bool) (R : Realize G u (actT b T0 stopped st))
    (ω : Finset V), ω ∈ CritFPTAS.indepSets G univ →
    yUX (decide (u ∈ ω)) (pullS R.lab ω) =
      (pN n - tv (actT b T0 stopped st) (pullS R.lab ω) []) * (1 - bv (decide (u ∈ ω))) +
        ∑ z ∈ nodes (actT b T0 stopped st),
          k3C L (actT b T0 stopped st) (isRegOf L b T0 stopped) none (decide (u ∈ ω))
              (pullS R.lab ω) z *
            (match R.lab z with
              | some v => SCAn.Poisson.hcD G (fun _ => lamc (n + 1)) v ω
              | none => 0)

/-- **Copy of `SC.Proj.k3C_omit`** (`SCProjNodes.lean:244`, node K3-OMIT, frozen `scproj`): the route
coefficient omits the spin at its own site. -/
def K3COmitCopy : Prop :=
  ∀ {n : ℕ} (L : ℕ) (T : PTree n) (isReg : Pos n → Bool) (ov : Option (Pos n × ℝ)) (σu : Bool)
    (σ : Pos n → Bool) (z : Pos n), z ∈ nodes T → ∀ (b : Bool),
    k3C L T isReg ov σu (Function.update σ z b) z = k3C L T isReg ov σu σ z

/-- **The (K6) first-bound export**: the conclusion of `SC.Proj.k6_first` (`SCProjNodes.lean:639`)
after `lemmaT`, equivalently the `K6First` part of the (K6) target `SC.Proj.k6`
(`SCProjNodes.lean:697`, the statement SC-SHORTENING's `IfK6` matches). -/
def K6FirstCopy : Prop :=
  ∀ {n : ℕ}, 2 ≤ n + 1 → ∀ α : ℝ, α < 1 → ∃ L₀ b₀ : ℕ, 1 ≤ L₀ ∧ 2 ≤ b₀ ∧
    ∀ L : ℕ, L₀ ≤ L → ∀ b : ℕ, b₀ ≤ b → ∃ C : ℝ, 0 ≤ C ∧ K6First n α L b C

/-! ## 2. The balance-K form of (K6), first bound (INTERFACE-PENDING, owner SC-PROJ) -/

/-- **`K6First` at balance constant `K`** (`SCProjDefs.lean:502` with `Balanced 4` replaced by
`Balanced K`; `projection.md:19`: "The local ratio of maximum to minimum remaining depth bounds the
depth of the last piece"). -/
def K6FirstB (n K : ℕ) (α : ℝ) (L b : ℕ) (C : ℝ) : Prop :=
  ∀ T0 : PTree n, Balanced K T0 → ∀ stopped : Pos n → Bool, StopOK L b T0 stopped →
    ∀ (st : Pos n → Bool) (σu : Bool) (σ : Pos n → Bool), TFeas (actT b T0 stopped st) σu σ →
      ∀ z : Pos n,
        |k3C L (actT b T0 stopped st) (isRegOf L b T0 stopped) none σu σ z| ≤
          C * dpow n (α * z.length)

/-- The frozen `K6First` is the instance `K = 4` (definitional). -/
theorem K6FirstB_four (n : ℕ) (α : ℝ) (L b : ℕ) (C : ℝ) : K6FirstB n 4 α L b C = K6First n α L b C :=
  rfl

/-- **INTERFACE-PENDING (owner SC-PROJ): the balance-K (K6) first-bound export**, the form of
`K6FirstCopy` with the balance constant `K` quantified first (constants before inputs, P16). -/
def K6FirstBalIface : Prop :=
  ∀ {n : ℕ}, 2 ≤ n + 1 → ∀ (K : ℕ) (α : ℝ), α < 1 → ∃ L₀ b₀ : ℕ, 1 ≤ L₀ ∧ 2 ≤ b₀ ∧
    ∀ L : ℕ, L₀ ≤ L → ∀ b : ℕ, b₀ ≤ b → ∃ C : ℝ, 0 ≤ C ∧ K6FirstB n K α L b C

/-- The balance-K export implies the frozen one (take `K = 4`). -/
theorem k6FirstCopy_of_bal (h : K6FirstBalIface) : K6FirstCopy :=
  fun hd α hα => h hd 4 α hα

/-! ## 3. `K3Iface` at a fixed balance constant and exponent -/

/-- **The body of `SCLevels.K3Iface d` at fixed `K, α`** (`SCLevelsStmts.lean:74`, verbatim). -/
def K3IfaceAt (d K : ℕ) (α : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (u x : V) (T : Cut V d), G.Adj u x →
        SCCutsPre.IsCut G d x (some u) T → SCCutsPre.IsGeod d G x T →
        SCCutsPre.IsBal d (some u) K T →
        ∃ Cz : V → (V → Bool) → ℝ,
          (∀ σ, 0 < SCCutsPre.muC G d σ → σ u = false →
            SCLevels.fcCut G d u T σ - SCCutsPre.occB x σ =
              ∑ z, Cz z σ * SCProb.hbRes (SCCutsPre.muC G d) z σ) ∧
          (∀ z σ, Cz z (SCProb.flipAt σ z) = Cz z σ) ∧
          (∀ z σ, 0 < SCCutsPre.muC G d σ →
            |Cz z σ| ≤ C * ∑ γ ∈ T.S.filter (fun γ => T.lab γ = z),
              (d : ℝ) ^ (-(α * (γ.length : ℝ))))

/-- `K3Iface d` is `K3IfaceAt d K α` for every `K` and `α < 1` (definitional). -/
theorem k3Iface_iff (d : ℕ) :
    SCLevels.K3Iface d ↔ ∀ (K : ℕ) (α : ℝ), α < 1 → K3IfaceAt d K α :=
  Iff.rfl

/-! ## 4. The cut layout -/

section Layout

variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}

/-- **The used child slots below the word `γ`** (interior children and real boundary leaves,
`SCCutsPre.kidCount`'s set), in increasing order. -/
def usedL (T : Cut V (n + 1)) (γ : List (Fin (n + 1 + 1))) : List (Fin (n + 1 + 1)) :=
  (List.finRange (n + 1 + 1)).filter fun i => decide (γ ++ [i] ∈ T.S ∪ T.P)

/-- **The cut slot at tree slot `j`**: the `j`-th used slot (`none`: a missing slot, a fixed vacancy
of `projection.md:12`, "missing slots given fixed vacant values"). -/
def slotOf (T : Cut V (n + 1)) (γ : List (Fin (n + 1 + 1))) (j : Fin (n + 1)) :
    Option (Fin (n + 1 + 1)) :=
  (usedL T γ)[j.val]?

/-- **The cut word of a tree position**, read from the word `γ` (`none` off the cut). -/
def wordOf (T : Cut V (n + 1)) : List (Fin (n + 1 + 1)) → Pos n → Option (List (Fin (n + 1 + 1)))
  | γ, [] => some γ
  | γ, j :: p => (slotOf T γ j).bind fun i => wordOf T (γ ++ [i]) p

/-- **The slot tree below the word `γ`**, with fuel: interior words are nodes, everything else is a
pin (real leaf or missing slot). -/
def treeOf (T : Cut V (n + 1)) : ℕ → List (Fin (n + 1 + 1)) → PTree n
  | 0, _ => leaf
  | f + 1, γ =>
    if γ ∈ T.S then
      node fun j =>
        match slotOf T γ j with
        | some i => treeOf T f (γ ++ [i])
        | none => leaf
    else leaf

/-- **The layout tree of a cut** (`projection.md:12`, forward tree with `d = n+1` child slots): fuel
one more than the largest interior depth. -/
def layT (T : Cut V (n + 1)) : PTree n := treeOf T (T.S.sup List.length + 1) []

/-- **The realization of the layout tree**: the label of the cut word (`none` at a missing slot or
off the cut). -/
def layLab (T : Cut V (n + 1)) (p : Pos n) : Option V := (wordOf T [] p).map T.lab

/-- **The fields of `SC.Proj.Realize` as a `Prop`** (`SCProjDefs.lean:571`). -/
def IsRealize (G : SimpleGraph V) (u : V) (T0 : PTree n) (lab : Pos n → Option V) : Prop :=
  (∀ γ ∈ nodes T0, (lab γ).isSome) ∧ (∀ x, lab [] = some x → G.Adj u x) ∧
    (∀ γ ∈ nodes T0, ∀ (i : Fin (n + 1)) (v w : V), lab γ = some v → lab (γ ++ [i]) = some w →
      G.Adj v w) ∧
    (∀ γ ∈ nodes T0, ∀ v w : V, lab γ = some v → G.Adj v w →
      w = u ∨ (γ ≠ [] ∧ lab γ.dropLast = some w) ∨ ∃ i, lab (γ ++ [i]) = some w)

/-- The `Realize` structure with the labels `lab`. -/
def mkRealize {G : SimpleGraph V} {u : V} {T0 : PTree n} {lab : Pos n → Option V}
    (h : IsRealize G u T0 lab) : Realize G u T0 where
  lab := lab
  node_some := h.1
  root_adj := h.2.1
  adj := h.2.2.1
  complete := h.2.2.2

/-- **The regrouped (K3) coefficient** `Cz v σ = Σ_{γ ∈ nodes, lab γ = v} C_γ` (COMPOSITION-PLAN T11
item 4), at a vacant issuing pivot, without stops and promotions. -/
def czOf (L b : ℕ) (T : Cut V (n + 1)) (v : V) (σ : V → Bool) : ℝ :=
  ∑ p ∈ (nodes (layT T)).filter (fun p => layLab T p = some v),
    k3C L (layT T) (isRegOf L b (layT T) (fun _ => false)) none false
      (pullS (layLab T) (SCProb.occSet σ)) p

end Layout

/-! ## 5. Proved facts -/

section Facts

variable {n : ℕ}

/-- No stops: shortening is the identity. -/
theorem shortAt_false_t11 (b : ℕ) : ∀ T : PTree n, shortAt b T (fun _ => false) = T
  | leaf => rfl
  | node c => by
      simp only [shortAt, Bool.false_eq_true, ↓reduceIte]
      congr 1
      funext i
      exact shortAt_false_t11 b (c i)

/-- No promotions: `promAt` is the identity. -/
theorem promAt_false_t11 : ∀ T : PTree n, promAt T (fun _ => false) = T
  | leaf => rfl
  | node c => by
      simp only [promAt, Bool.false_eq_true, and_false, exists_false, ↓reduceIte]
      congr 1
      funext i
      exact promAt_false_t11 (c i)

/-- No stops, no promotions: the actual tree is `T⁰`. -/
theorem actT_false_t11 (b : ℕ) (T : PTree n) : actT b T (fun _ => false) (fun _ => false) = T := by
  unfold actT
  rw [shortAt_false_t11, promAt_false_t11]

/-- No stops are admissible. -/
theorem stopOK_false_t11 (L b : ℕ) (T : PTree n) : StopOK L b T (fun _ => false) :=
  fun r h => absurd h Bool.false_ne_true

/-- Balance is monotone in the constant. -/
theorem balanced_mono_t11 {K K' : ℕ} (hK : K ≤ K') : ∀ {T : PTree n}, Balanced K T → Balanced K' T
  | leaf, _ => trivial
  | node c, h => ⟨le_trans h.1 (Nat.mul_le_mul_right _ hK), fun i => balanced_mono_t11 hK (h.2 i)⟩

theorem mem_nodes_cons_t11 {c : Fin (n + 1) → PTree n} (i : Fin (n + 1)) (γ : Pos n) :
    i :: γ ∈ nodes (node c) ↔ γ ∈ nodes (c i) := by
  simp only [nodes, Finset.mem_insert, List.cons_ne_nil, false_or, Finset.mem_biUnion,
    Finset.mem_univ, true_and, Finset.mem_image, List.cons.injEq]
  constructor
  · rintro ⟨j, δ, hδ, rfl, rfl⟩
    exact hδ
  · intro h
    exact ⟨i, γ, h, rfl, rfl⟩

theorem nil_mem_nodes_node_t11 (c : Fin (n + 1) → PTree n) : ([] : Pos n) ∈ nodes (node c) := by
  simp [nodes]

theorem not_mem_nodes_leaf_t11 (γ : Pos n) : γ ∉ nodes (leaf : PTree n) := by
  simp [nodes]

/-- Membership in the occupied set. -/
theorem mem_occSet_t11 {V : Type} [Fintype V] [DecidableEq V] (σ : V → Bool) (w : V) :
    w ∈ SCProb.occSet σ ↔ σ w = true := by
  unfold SCProb.occSet
  rw [Finset.mem_filter]
  simp

end Facts

/-! ### The position-to-word map (proved; no hypotheses on the cut) -/

section WordFacts

variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ} (T : Cut V (n + 1))

theorem mem_usedL_t11 {γ : List (Fin (n + 1 + 1))} {i : Fin (n + 1 + 1)} :
    i ∈ usedL T γ ↔ γ ++ [i] ∈ T.S ∪ T.P := by
  simp [usedL, List.mem_filter, List.mem_finRange]

theorem nodup_usedL_t11 (γ : List (Fin (n + 1 + 1))) : (usedL T γ).Nodup :=
  (List.nodup_finRange _).filter _

theorem slotOf_mem_t11 {γ : List (Fin (n + 1 + 1))} {j : Fin (n + 1)} {i : Fin (n + 1 + 1)}
    (h : slotOf T γ j = some i) : γ ++ [i] ∈ T.S ∪ T.P :=
  (mem_usedL_t11 T).1 (List.mem_of_getElem? h)

theorem slotOf_inj_t11 {γ : List (Fin (n + 1 + 1))} {j j' : Fin (n + 1)} {i : Fin (n + 1 + 1)}
    (h : slotOf T γ j = some i) (h' : slotOf T γ j' = some i) : j = j' := by
  unfold slotOf at h h'
  obtain ⟨hj, hji⟩ := List.getElem?_eq_some_iff.1 h
  obtain ⟨hj', hji'⟩ := List.getElem?_eq_some_iff.1 h'
  have : (usedL T γ)[j.val] = (usedL T γ)[j'.val] := hji.trans hji'.symm
  exact Fin.ext ((nodup_usedL_t11 T γ).getElem_inj_iff.1 this)

theorem wordOf_cons_t11 (γ : List (Fin (n + 1 + 1))) (j : Fin (n + 1)) (p : Pos n) :
    wordOf T γ (j :: p) = (slotOf T γ j).bind fun i => wordOf T (γ ++ [i]) p := rfl

/-- Length, prefix and membership of the word of a position. -/
theorem wordOf_spec_t11 : ∀ (γ0 : List (Fin (n + 1 + 1))) (p : Pos n) (γ : List (Fin (n + 1 + 1))),
    wordOf T γ0 p = some γ →
      γ.length = γ0.length + p.length ∧ γ0 <+: γ ∧ (p ≠ [] → γ ∈ T.S ∪ T.P)
  | γ0, [], γ, h => by
      have h' : γ0 = γ := Option.some.inj h
      subst h'
      exact ⟨by simp, List.prefix_refl _, fun h => absurd rfl h⟩
  | γ0, j :: p, γ, h => by
      rw [wordOf_cons_t11] at h
      cases hs : slotOf T γ0 j with
      | none => rw [hs] at h; exact absurd h (by simp)
      | some i =>
        rw [hs, Option.bind_some] at h
        obtain ⟨h1, h2, h3⟩ := wordOf_spec_t11 (γ0 ++ [i]) p γ h
        refine ⟨by rw [h1]; simp; omega, (List.prefix_append γ0 [i]).trans h2, fun _ => ?_⟩
        by_cases hp : p = []
        · subst hp
          have h' : γ0 ++ [i] = γ := Option.some.inj h
          rw [← h']
          exact slotOf_mem_t11 T hs
        · exact h3 hp

/-- **Distinct positions have distinct words.** -/
theorem wordOf_inj_t11 : ∀ (γ0 : List (Fin (n + 1 + 1))) (p q : Pos n) (γ : List (Fin (n + 1 + 1))),
    wordOf T γ0 p = some γ → wordOf T γ0 q = some γ → p = q
  | _, [], [], _, _, _ => rfl
  | γ0, [], j :: q, γ, hp, hq => by
      exfalso
      have h1 := (wordOf_spec_t11 T γ0 [] γ hp).1
      have h2 := (wordOf_spec_t11 T γ0 (j :: q) γ hq).1
      simp only [List.length_nil, add_zero, List.length_cons] at h1 h2
      omega
  | γ0, j :: p, [], γ, hp, hq => by
      exfalso
      have h1 := (wordOf_spec_t11 T γ0 (j :: p) γ hp).1
      have h2 := (wordOf_spec_t11 T γ0 [] γ hq).1
      simp only [List.length_nil, add_zero, List.length_cons] at h1 h2
      omega
  | γ0, j :: p, j' :: q, γ, hp, hq => by
      rw [wordOf_cons_t11] at hp hq
      cases hs : slotOf T γ0 j with
      | none => rw [hs] at hp; exact absurd hp (by simp)
      | some i =>
        cases hs' : slotOf T γ0 j' with
        | none => rw [hs'] at hq; exact absurd hq (by simp)
        | some i' =>
          rw [hs, Option.bind_some] at hp
          rw [hs', Option.bind_some] at hq
          have hpre := (wordOf_spec_t11 T _ p γ hp).2.1
          have hpre' := (wordOf_spec_t11 T _ q γ hq).2.1
          have hii : γ0 ++ [i] = γ0 ++ [i'] :=
            (List.prefix_of_prefix_length_le hpre hpre' (by simp)).eq_of_length (by simp)
          have hi : i = i' := by simpa using hii
          subst hi
          have hj := slotOf_inj_t11 T hs hs'
          subst hj
          rw [wordOf_inj_t11 (γ0 ++ [i]) p q γ hp hq]

/-- **Nodes of the layout come from interior words.** -/
theorem nodes_treeOf_t11 : ∀ (f : ℕ) (γ0 : List (Fin (n + 1 + 1))) (p : Pos n),
    p ∈ nodes (treeOf T f γ0) → ∃ γ ∈ T.S, wordOf T γ0 p = some γ
  | 0, γ0, p, h => absurd h (not_mem_nodes_leaf_t11 p)
  | f + 1, γ0, p, h => by
      by_cases hS : γ0 ∈ T.S
      · simp only [treeOf, hS, ↓reduceIte] at h
        cases p with
        | nil => exact ⟨γ0, hS, rfl⟩
        | cons j p =>
          rw [mem_nodes_cons_t11] at h
          cases hs : slotOf T γ0 j with
          | none =>
            rw [hs] at h
            exact absurd h (not_mem_nodes_leaf_t11 p)
          | some i =>
            rw [hs] at h
            obtain ⟨γ, hγ, hw⟩ := nodes_treeOf_t11 f (γ0 ++ [i]) p h
            exact ⟨γ, hγ, by rw [wordOf_cons_t11, hs, Option.bind_some]; exact hw⟩
      · simp only [treeOf, hS, ↓reduceIte] at h
        exact absurd h (not_mem_nodes_leaf_t11 p)

/-- Off the interior the layout tree is a pin. -/
theorem treeOf_not_mem_t11 {γ : List (Fin (n + 1 + 1))} (h : γ ∉ T.S) :
    ∀ f, treeOf T f γ = leaf
  | 0 => rfl
  | _ + 1 => by simp [treeOf, h]

/-- Nodes of `layT T`: interior words of the same length. -/
theorem nodes_layT_t11 {p : Pos n} (hp : p ∈ nodes (layT T)) :
    ∃ γ ∈ T.S, wordOf T [] p = some γ ∧ γ.length = p.length := by
  obtain ⟨γ, hγ, hw⟩ := nodes_treeOf_t11 T _ [] p hp
  exact ⟨γ, hγ, hw, by simpa using (wordOf_spec_t11 T [] p γ hw).1⟩

/-- A labelled position is a word of the cut (the realization is `none` off the cut). -/
theorem layLab_word_t11 (hroot : ([] : List (Fin (n + 1 + 1))) ∈ T.S) {p : Pos n} {v : V}
    (h : layLab T p = some v) :
    ∃ γ ∈ T.S ∪ T.P, wordOf T [] p = some γ ∧ T.lab γ = v := by
  unfold layLab at h
  cases hw : wordOf T [] p with
  | none => rw [hw] at h; exact absurd h (by simp)
  | some γ =>
    rw [hw, Option.map_some] at h
    refine ⟨γ, ?_, rfl, Option.some.inj h⟩
    by_cases hp : p = []
    · subst hp
      have : ([] : List (Fin (n + 1 + 1))) = γ := Option.some.inj hw
      rw [← this]
      exact Finset.mem_union_left _ hroot
    · exact (wordOf_spec_t11 T [] p γ hw).2.2 hp

end WordFacts

end CritFPTAS.CompT11
