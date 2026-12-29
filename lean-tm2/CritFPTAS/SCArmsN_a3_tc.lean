import CritFPTAS.SCArmsDefsPlan
import CritFPTAS.SCArmsAssembly
import CritFPTAS.SCGenAPI
import CritFPTAS.snangFinal

/-!
# SC-ARMS sub-node [A3-TC] `a3_tc`: proof (the frozen type `A3TcStmt`)

Source (arms.md:42): "A first discrepancy of at least `t` … requires the bare probability of these
obstructions within `R=⌈Ct^{−2}⌉` further steps to be at least `ct²`. … With the earlier obstructions
replaced by the fixed point, the undetermined depth-`R` inputs change the answer by at most `C/√R` by
critical angular contraction. … Hence the change is at most `C√Pr(obstruction by R)`"; repair TC =
`SCAng.critSSMGen_tc_full` (`CORRECTIONS.md` R-A5); G4 GR-1 the exterior → angle-tree bridge.

Frozen statement: `A3TcStmt` (`SCArmsDefsPlan.lean:349`, module sha256
`805de1f548c528563601b50dfcefbfb7fa00340f3f1ee38b9d4ba15f554049f8`); template
`SCArmsSubNodes.lean:76`. No hypotheses (`may_assume = []`).

## Proof

Fix `C₀` of `SCAng.critSSMGen_tc_full` (in the root, `snangFinal.lean`). Activities `b = extAct d X u`
lie in `[0, λ_c]` (`rootAct_mem`) and equal `λ_c` off `X`. The ordered-deletion tree of
`(T, v)`, `T = opRootSet X par v`, with the canonical slot order `canonOrd H` (literally the order of
`SCGen.isSlotOrder_canon`), has at most `d` slots at its root (degree `≤ d+1` minus the parent for a
nonroot; the hypothesis `deg ≤ d` at a root), so it is a vacancy tree of every depth
(`SCGen.op_isVacTree`) and its angles form an angle tree (`SCAng.IsVacTree.toAng`).

* **First obstructions.** `S = {σ : |σ| ≤ R, IsFirstObs σ}` is prefix-free, avoids `[]`, and every
  nonempty node of depth `≤ R` with no prefix in `S` is not obstructed (an obstructed node has a first
  obstructed prefix, `a3_tc_exists_first`), so it is a live node at a vertex outside `X`: its activity
  is `λ_c` (`a3_tc_act_crit`). `obsMass v R = Σ_{σ∈S} d^{−|σ|}` by definition.
* **Nonroot `v`** (parent `y = v⁻`, `T = V − y`). The root activity is also `λ_c` (`v ∉ X`); TC gives
  `|y[] − y_*| ≤ C₀/√(R+1) + A₀√(obsMass)`. The hard-core identity
  `p(v)/(1−p(y)) = P^{H−y}(σ_v = 1) = 1 − vac_{V−y}(v)` (`a3_tc_ratio`, `a3_tc_occ_vac`), the angle
  identity `1 − z = tanh²(am_ang z)` (`cs_v_eq`), `tanh² y_* = 1/d` (`cs_tanh_y0_sq`) and the
  `2`-Lipschitz bound `cs_tanh_sq_lip` give `B₀(v) ≤ 2C₀/√(R+1) + 2A₀√(obsMass)`.
* **Root `v = i`** (`T = V`). For `R = 0`, `B₀ ≤ 1`. For `R = R'+1`: one Lipschitz row at the root
  activity `rootAct(u_i)` (`SCAng.root_lip`) against the root angle `Y*` with `d` inputs `y_*`, whose
  occupancy is exactly `(1−u_i)/d` (`a3_tc_root_fixed`); each child subtree `i :: ·` by TC with the
  shifted first obstructions `S_k = {τ : k :: τ ∈ S}`; `Σ_k √m_k ≤ √d·√(Σ m_k)` (Cauchy–Schwarz,
  `sq_sum_le_card_mul_sum_sq`) and `Σ_k m_k = d·obsMass` (`a3_tc_sum_shift`). So
  `B₀(i) ≤ 2dC₀/√(R'+1) + 2A₀ d √(obsMass) ≤ 4dC₀/√(R+1) + 2dA₀√(obsMass)`.

The constant is `C = 1 + 4dC₀ + 2dA₀ + 2C₀ + 2A₀`, fixed before the graph.

Reused (used directly, all in the root or the plan farm): `SCAng.critSSMGen_tc_full` (snangFinal),
`SCAng.IsVacTree.toAng`, `SCAng.IsAngTree.range`, `SCAng.root_lip`, `SCAng.angF_ang`,
`SCAng.PrefixFree` (SCAngSSM/SCAngTree); `SCGen.op_isVacTree`, `SCGen.isSlotOrder_canon`,
`SCGen.occf_self`, `SCGen.Zf_delete`, `SCGen.one_le_Zf`, `SCGen.vacf_bounds`, `SCGen.opAct`,
`SCGen.opZ`, `SCGen.opState` (SCGenOrdPath); `SCGen.occf_eq_hcOcc` (SCGenAPI);
`SCArms.rootAct_mem` (SCArmsAssembly); `cs_v_eq`, `cs_tanh_sq_lip`, `cs_tanh_y0_sq`, `cs_A0_pos`
(CritSSM); `lamc_mul_qd_pow`, `qd_pos`, `qd_lt_one`, `lamc_pos` (Basic); Mathlib
`Finset.sum_preimage`, `Finset.sq_sum_le_card_mul_sum_sq`, `Finset.sum_comm`, `Finset.sum_ite_eq`,
`List.cons_prefix_cons`, `List.IsPrefix.eq_of_length`, `List.ofFn_get`, `Real.sqrt_le_sqrt`,
`Real.sqrt_mul_self`, `Real.sqrt_mul`, `Real.sq_sqrt`, `Real.sqrt_sq`, `div_le_div_iff₀`.
Adapted (re-proved, 6 lines; `SCObsN_*` proof files are not imported by node files, plan §11.2):
`SCObs.N.o4_q_occf_add_vacf` (`SCObsN_o4_q.lean:386`) → `a3_tc_occ_vac`.

Sorry-free; axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCArms
namespace N

open Finset SCForest SCObs

/-! ## 1. Words and prefixes -/

lemma a3_tc_mem_wordsLe {d R : ℕ} {γ : List (Fin d)} : γ ∈ wordsLe d R ↔ γ.length ≤ R := by
  unfold wordsLe
  simp only [mem_biUnion, mem_range, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨k, hk, f, rfl⟩
    rw [List.length_ofFn]; omega
  · intro h
    exact ⟨γ.length, by omega, γ.get, List.ofFn_get γ⟩

lemma a3_tc_prefix_lt {α : Type*} {a b : List α} (h : a <+: b) (hne : a ≠ b) :
    a.length < b.length := by
  rcases h.length_le.lt_or_eq with hlt | heq
  · exact hlt
  · exact absurd (h.eq_of_length heq) hne

/-! ## 2. Abstract angle trees: the nonroot and the root forms of TC -/

section tree

/-- **Nonroot form.** An angle tree of depth `R` whose activity is critical at every node of depth
`< R` below no first discrepancy is within `C₀/√(R+1) + A₀ √(mass S)` of `y_*` (TC). -/
theorem a3_tc_tree_nonroot {d : ℕ} {C0 : ℝ}
    (htc : ∀ (R : ℕ) (y : List (Fin d) → ℝ) (S : Finset (List (Fin d))),
      SCAng.PrefixFree S → (∀ σ ∈ S, σ.length ≤ R) →
      (∀ γ : List (Fin d), γ.length < R → (∀ σ ∈ S, ¬ σ <+: γ) →
        y γ = CriticalCounting.angF (lamc d) (fun i => y (γ ++ [i]))) →
      (∀ γ : List (Fin d), γ.length = R → (∀ σ ∈ S, ¬ σ <+: γ) → 0 ≤ y γ ∧ y γ ≤ am_A0 d) →
      (∀ σ ∈ S, 0 ≤ y σ ∧ y σ ≤ am_A0 d) →
        |y [] - am_y0 d| ≤ C0 / Real.sqrt (R + 1) +
          am_A0 d * Real.sqrt (∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length))
    {R : ℕ} {act y : List (Fin d) → ℝ} (h : SCAng.IsAngTree d R act y)
    {S : Finset (List (Fin d))} (hS : SCAng.PrefixFree S) (hSR : ∀ σ ∈ S, σ.length ≤ R)
    (hcrit : ∀ γ : List (Fin d), γ.length < R → (∀ σ ∈ S, ¬ σ <+: γ) → act γ = lamc d) :
    |y [] - am_y0 d| ≤ C0 / Real.sqrt (R + 1) +
      am_A0 d * Real.sqrt (∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length) := by
  refine htc R y S hS hSR (fun γ hγ hns => ?_) (fun γ hγ _ => h.range γ hγ.le)
    (fun σ hσ => h.range σ (hSR σ hσ))
  rw [h.recur γ hγ, hcrit γ hγ hns]

/-- The children's first discrepancies: `S_k = {τ : k :: τ ∈ S}`. -/
def a3_tc_shiftS {d : ℕ} (S : Finset (List (Fin d))) (k : Fin d) : Finset (List (Fin d)) :=
  S.preimage (List.cons k) (List.cons_injective.injOn)

lemma a3_tc_mem_shiftS {d : ℕ} {S : Finset (List (Fin d))} {k : Fin d} {τ : List (Fin d)} :
    τ ∈ a3_tc_shiftS S k ↔ k :: τ ∈ S := by
  unfold a3_tc_shiftS; rw [mem_preimage]

/-- `Σ_k Σ_{τ ∈ S_k} d^{−|τ|} = d · Σ_{σ ∈ S} d^{−|σ|}` when `[] ∉ S`. -/
lemma a3_tc_sum_shift {d : ℕ} (hd : 2 ≤ d) {S : Finset (List (Fin d))} (hnil : [] ∉ S) :
    ∑ k : Fin d, ∑ τ ∈ a3_tc_shiftS S k, ((d : ℝ)⁻¹) ^ τ.length =
      d * ∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hk : ∀ k : Fin d, ∑ τ ∈ a3_tc_shiftS S k, ((d : ℝ)⁻¹) ^ τ.length =
      d * ∑ σ ∈ S, (if σ.head? = some k then ((d : ℝ)⁻¹) ^ σ.length else 0) := by
    intro k
    have h1 : ∑ τ ∈ a3_tc_shiftS S k, ((d : ℝ)⁻¹) ^ τ.length =
        d * ∑ τ ∈ a3_tc_shiftS S k,
          (fun σ : List (Fin d) => if σ.head? = some k then ((d : ℝ)⁻¹) ^ σ.length else 0)
            (List.cons k τ) := by
      rw [mul_sum]
      refine sum_congr rfl fun τ _ => ?_
      simp only [List.head?_cons, if_true, List.length_cons, pow_succ]
      field_simp
    rw [h1]
    congr 1
    unfold a3_tc_shiftS
    refine sum_preimage (List.cons k) S _
      (fun σ : List (Fin d) => if σ.head? = some k then ((d : ℝ)⁻¹) ^ σ.length else 0)
      fun σ _ hσ => ?_
    show (if σ.head? = some k then ((d : ℝ)⁻¹) ^ σ.length else 0) = 0
    rw [if_neg]
    intro hh
    apply hσ
    cases σ with
    | nil => simp at hh
    | cons j τ =>
      simp only [List.head?_cons, Option.some.injEq] at hh
      exact ⟨τ, by rw [hh]⟩
  simp_rw [hk]
  rw [← mul_sum, sum_comm]
  congr 1
  refine sum_congr rfl fun σ hσ => ?_
  cases σ with
  | nil => exact absurd hσ hnil
  | cons j τ =>
    simp only [List.head?_cons, Option.some.injEq]
    rw [sum_ite_eq univ j (fun _ => ((d : ℝ)⁻¹) ^ (j :: τ).length)]
    simp

/-- **Root form.** An angle tree of depth `R+1` whose activity is critical at every nonempty node of
depth `< R+1` below no first discrepancy (`[] ∉ S`): the root angle is within
`d·C₀/√(R+1) + A₀ d √(mass S)` of the root angle with all `d` inputs at `y_*` (one Lipschitz row,
`SCAng.root_lip`, and TC on each child subtree). -/
theorem a3_tc_tree_root {d : ℕ} (hd : 2 ≤ d) {C0 : ℝ}
    (htc : ∀ (R : ℕ) (y : List (Fin d) → ℝ) (S : Finset (List (Fin d))),
      SCAng.PrefixFree S → (∀ σ ∈ S, σ.length ≤ R) →
      (∀ γ : List (Fin d), γ.length < R → (∀ σ ∈ S, ¬ σ <+: γ) →
        y γ = CriticalCounting.angF (lamc d) (fun i => y (γ ++ [i]))) →
      (∀ γ : List (Fin d), γ.length = R → (∀ σ ∈ S, ¬ σ <+: γ) → 0 ≤ y γ ∧ y γ ≤ am_A0 d) →
      (∀ σ ∈ S, 0 ≤ y σ ∧ y σ ≤ am_A0 d) →
        |y [] - am_y0 d| ≤ C0 / Real.sqrt (R + 1) +
          am_A0 d * Real.sqrt (∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length))
    {R : ℕ} {act y : List (Fin d) → ℝ} (h : SCAng.IsAngTree d (R + 1) act y)
    {S : Finset (List (Fin d))} (hS : SCAng.PrefixFree S) (hSR : ∀ σ ∈ S, σ.length ≤ R + 1)
    (hnil : [] ∉ S)
    (hcrit : ∀ γ : List (Fin d), γ ≠ [] → γ.length < R + 1 → (∀ σ ∈ S, ¬ σ <+: γ) →
      act γ = lamc d) :
    |y [] - CriticalCounting.angF (act []) (fun _ : Fin d => am_y0 d)| ≤
      d * (C0 / Real.sqrt (R + 1)) +
        am_A0 d * d * Real.sqrt (∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length) := by
  set m : Fin d → ℝ := fun k => ∑ τ ∈ a3_tc_shiftS S k, ((d : ℝ)⁻¹) ^ τ.length with hm
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hA := (cs_A0_pos hd).le
  -- each child subtree by TC
  have hchild : ∀ k : Fin d, |y [k] - am_y0 d| ≤ C0 / Real.sqrt (R + 1) +
      am_A0 d * Real.sqrt (m k) := by
    intro k
    refine htc R (fun γ => y (k :: γ)) (a3_tc_shiftS S k) ?_ ?_ ?_ ?_ ?_
    · intro a ha b hb hab
      rw [a3_tc_mem_shiftS] at ha hb
      exact List.cons_injective (hS _ ha _ hb (List.cons_prefix_cons.2 ⟨rfl, hab⟩))
    · intro σ hσ
      have := hSR _ (a3_tc_mem_shiftS.1 hσ)
      simp only [List.length_cons] at this
      omega
    · intro γ hγ hns
      have hlen : (k :: γ).length < R + 1 := by simp only [List.length_cons]; omega
      have hns' : ∀ σ ∈ S, ¬ σ <+: k :: γ := by
        intro σ hσ hp
        cases σ with
        | nil => exact hnil hσ
        | cons j τ =>
          obtain ⟨rfl, hτ⟩ := List.cons_prefix_cons.1 hp
          exact hns τ (a3_tc_mem_shiftS.2 hσ) hτ
      show y (k :: γ) = CriticalCounting.angF (lamc d) (fun j => y (k :: (γ ++ [j])))
      rw [h.recur (k :: γ) hlen, hcrit (k :: γ) (List.cons_ne_nil _ _) hlen hns']
      rfl
    · intro γ hγ _
      exact h.range (k :: γ) (by simp only [List.length_cons]; omega)
    · intro σ hσ
      exact h.range (k :: σ) (hSR _ (a3_tc_mem_shiftS.1 hσ))
  -- the root row
  have hroot : y [] = CriticalCounting.angF (act []) (fun k => y [k]) := by
    rw [h.recur [] (by simp)]
    rfl
  have hlip := SCAng.root_lip (h.act_nonneg [] (by simp)) (fun k => y [k]) (fun _ : Fin d => am_y0 d)
  -- Cauchy–Schwarz on the square roots
  have hm0 : ∀ k, 0 ≤ m k := fun k => sum_nonneg fun τ _ => pow_nonneg (by positivity) _
  have hsum_m : ∑ k, m k = d * ∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length := a3_tc_sum_shift hd hnil
  set M := ∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length with hM
  have hM0 : 0 ≤ M := sum_nonneg fun σ _ => pow_nonneg (by positivity) _
  have hcs : ∑ k, Real.sqrt (m k) ≤ d * Real.sqrt M := by
    have h1 : (∑ k, Real.sqrt (m k)) ^ 2 ≤ (univ : Finset (Fin d)).card * ∑ k, Real.sqrt (m k) ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    simp only [card_univ, Fintype.card_fin] at h1
    have h2 : ∑ k, Real.sqrt (m k) ^ 2 = ∑ k, m k :=
      sum_congr rfl fun k _ => Real.sq_sqrt (hm0 k)
    rw [h2, hsum_m] at h1
    have h3 : 0 ≤ ∑ k, Real.sqrt (m k) := sum_nonneg fun k _ => Real.sqrt_nonneg _
    have h4 : (d : ℝ) * Real.sqrt M = Real.sqrt ((d : ℝ) * ((d : ℝ) * M)) := by
      rw [← mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_mul_self hd0]
    rw [h4, ← Real.sqrt_sq h3]
    exact Real.sqrt_le_sqrt h1
  calc |y [] - CriticalCounting.angF (act []) (fun _ : Fin d => am_y0 d)|
      ≤ ∑ k, |y [k] - am_y0 d| := by rw [hroot]; exact hlip
    _ ≤ ∑ k : Fin d, (C0 / Real.sqrt (R + 1) + am_A0 d * Real.sqrt (m k)) :=
        sum_le_sum fun k _ => hchild k
    _ = d * (C0 / Real.sqrt (R + 1)) + am_A0 d * ∑ k, Real.sqrt (m k) := by
        rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sum]
    _ ≤ d * (C0 / Real.sqrt (R + 1)) + am_A0 d * (d * Real.sqrt M) := by
        gcongr
    _ = d * (C0 / Real.sqrt (R + 1)) + am_A0 d * d * Real.sqrt M := by ring

end tree

/-! ## 3. The ordered-deletion tree of an exterior vertex and its first obstructions -/

section ord

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
  (X : Finset V)

/-- Every obstructed node has a first obstructed prefix. -/
lemma a3_tc_exists_first {d : ℕ} (par : V → Option V) (v : V) :
    ∀ n : ℕ, ∀ γ : List (Fin d), γ.length ≤ n → ObsBad H X par v γ →
      ∃ σ, σ <+: γ ∧ IsFirstObs H X par v σ := by
  intro n
  induction n with
  | zero =>
    intro γ hγ hb
    refine ⟨γ, List.prefix_refl γ, hb, fun γ' hp hne _ => ?_⟩
    have := a3_tc_prefix_lt hp hne
    omega
  | succ n ih =>
    intro γ hγ hb
    by_cases h : ∃ γ', γ' <+: γ ∧ γ' ≠ γ ∧ ObsBad H X par v γ'
    · obtain ⟨γ', hp, hne, hb'⟩ := h
      have := a3_tc_prefix_lt hp hne
      obtain ⟨σ, hσ, hf⟩ := ih γ' (by omega) hb'
      exact ⟨σ, hσ.trans hp, hf⟩
    · exact ⟨γ, List.prefix_refl γ, hb, fun γ' hp hne hb' => h ⟨γ', hp, hne, hb'⟩⟩

variable {H X}

/-- The first obstructions within depth `R` are prefix-free. -/
lemma a3_tc_prefixFree {d : ℕ} {par : V → Option V} {v : V} {R : ℕ} {S : Finset (List (Fin d))}
    (hSmem : ∀ γ, γ ∈ S ↔ γ.length ≤ R ∧ IsFirstObs H X par v γ) : SCAng.PrefixFree S := by
  intro a ha b hb hab
  by_contra hne
  exact ((hSmem b).1 hb).2.2 a hab hne ((hSmem a).1 ha).2.1

lemma a3_tc_nil_notMem {d : ℕ} {par : V → Option V} {v : V} {R : ℕ} {S : Finset (List (Fin d))}
    (hSmem : ∀ γ, γ ∈ S ↔ γ.length ≤ R ∧ IsFirstObs H X par v γ) : [] ∉ S := fun h =>
  ((hSmem []).1 h).2.1.1 rfl

/-- **Off the first obstructions the activity is critical.** A nonempty node of depth `≤ R` with no
prefix in `S` is a live node at a vertex outside `X`, where `b = λ_c`. -/
lemma a3_tc_act_crit {d : ℕ} {par : V → Option V} {v : V} {b : V → ℝ}
    (hbX : ∀ w, w ∉ X → b w = lamc d) {R : ℕ} {S : Finset (List (Fin d))}
    (hSmem : ∀ γ, γ ∈ S ↔ γ.length ≤ R ∧ IsFirstObs H X par v γ)
    (γ : List (Fin d)) (hne : γ ≠ []) (hlen : γ.length ≤ R) (hns : ∀ σ ∈ S, ¬ σ <+: γ) :
    SCGen.opAct b (canonOrd H) (opRootSet X par v) v γ = lamc d := by
  have hnb : ¬ ObsBad H X par v γ := by
    intro hb
    obtain ⟨σ, hσγ, hσ⟩ := a3_tc_exists_first H X par v γ.length γ le_rfl hb
    exact hns σ ((hSmem σ).2 ⟨hσγ.length_le.trans hlen, hσ⟩) hσγ
  unfold ObsBad at hnb
  unfold SCGen.opAct
  cases hst : SCGen.opState (canonOrd H) (opRootSet X par v, v) γ with
  | none =>
    rw [hst] at hnb
    exact absurd ⟨hne, trivial⟩ hnb
  | some p =>
    rw [hst] at hnb
    exact hbX p.2 (fun h => hnb ⟨hne, h⟩)

/-- The canonical slot list of `(T, v)` has `|(T − v) ∩ N(v)|` entries. -/
lemma a3_tc_canon_length (T : Finset V) (v : V) :
    (canonOrd H T v).length = ((T.erase v).filter (H.Adj v)).card := by
  unfold canonOrd; exact length_toList _

/-- At a root, at most `d` slots (the hypothesis `deg ≤ d`). -/
lemma a3_tc_slots_root {d : ℕ} {par : V → Option V} {v : V} (hdv : H.degree v ≤ d) :
    (canonOrd H (opRootSet X par v) v).length ≤ d := by
  rw [a3_tc_canon_length]
  refine le_trans (card_le_card fun x hx => ?_) ((H.card_neighborFinset_eq_degree v).le.trans hdv)
  rw [mem_filter] at hx
  exact (H.mem_neighborFinset v x).2 hx.2

/-- At a nonroot, at most `d` slots: degree `≤ d+1` minus the deleted parent. -/
lemma a3_tc_slots_nonroot {d : ℕ} {par : V → Option V} {v : V} (hv : v ∉ X)
    (hadj : H.Adj v (parentOf par v)) (hdv : H.degree v ≤ d + 1) :
    (canonOrd H (opRootSet X par v) v).length ≤ d := by
  rw [a3_tc_canon_length]
  unfold opRootSet
  rw [if_neg hv]
  have hs : ((univ.erase (parentOf par v)).erase v).filter (H.Adj v) ⊆
      (H.neighborFinset v).erase (parentOf par v) := by
    intro x hx
    simp only [mem_filter, mem_erase, mem_univ, and_true] at hx
    exact mem_erase.2 ⟨hx.1.2, (H.mem_neighborFinset v x).2 hx.2⟩
  have hc := card_le_card hs
  rw [card_erase_of_mem ((H.mem_neighborFinset v _).2 hadj), H.card_neighborFinset_eq_degree] at hc
  omega

/-! ## 4. Hard-core identities -/

/-- `occ_T(v) = 1 − vac_T(v)` for `v ∈ T`. -/
lemma a3_tc_occ_vac {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) {T : Finset V} {v : V} (hv : v ∈ T) :
    SCGen.occf H b T v = 1 - SCGen.vacf H b T v := by
  have hT : 0 < SCGen.Zf H b T := lt_of_lt_of_le one_pos (SCGen.one_le_Zf hb T)
  rw [SCGen.occf_self b hv, SCGen.vacf, eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hT.ne',
    SCGen.Zf_delete b hv]
  ring

/-- **The nonroot target.** For adjacent `v, y`: `p(v)/(1 − p(y)) = P^{H−y}(σ_v = 1)`
("`P(σ_v=1) = P(σ_y=0)·P^{H−y}(σ_v=1)`"). -/
lemma a3_tc_ratio {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) {v y : V} (hadj : H.Adj v y) :
    pOcc H b v / (1 - pOcc H b y) = SCGen.occf H b (univ.erase y) v := by
  have hvy : v ≠ y := H.ne_of_adj hadj
  have hZ : ∀ T : Finset V, 0 < SCGen.Zf H b T := fun T =>
    lt_of_lt_of_le one_pos (SCGen.one_le_Zf hb T)
  have hp : ∀ w, pOcc H b w = SCGen.occf H b univ w := fun w => (SCGen.occf_eq_hcOcc b univ w).symm
  have hdel : SCGen.Zf H b (delN H (univ.erase y) v) = SCGen.Zf H b (delN H univ v) := by
    congr 1
    ext x
    unfold delN
    simp only [mem_filter, mem_erase, mem_univ, and_true]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      exact ⟨⟨h1, fun hx => h3 (hx ▸ hadj)⟩, h3⟩
  rw [hp, hp, a3_tc_occ_vac hb (mem_univ y), sub_sub_cancel,
    SCGen.occf_self b (mem_univ v), SCGen.occf_self b (mem_erase.2 ⟨hvy, mem_univ v⟩), hdel,
    SCGen.vacf]
  have h1 := (hZ univ).ne'
  have h2 := (hZ (univ.erase y)).ne'
  field_simp

/-! ## 5. The root fixed point -/

/-- **The root fixed point.** With `d` inputs at the critical angle `y_*` and root activity
`rootAct(u)`, the root occupancy `tanh² Y*` is exactly `b⁰ = (1−u)/d`. -/
lemma a3_tc_root_fixed {d : ℕ} (hd : 2 ≤ d) {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    Real.tanh (CriticalCounting.angF (rootAct d u) (fun _ : Fin d => am_y0 d)) ^ 2 = bRef d u := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hD : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hq0 := qd_pos hd
  have hq1 := (qd_lt_one hd).le
  have hlq := lamc_mul_qd_pow hd
  obtain ⟨hr0, _⟩ := rootAct_mem hd h0 h1
  -- `y_* = am_ang q`
  have hy : am_y0 d = am_ang (qd d) := by
    unfold am_y0 am_ang
    congr 2
    rw [hlq]
    unfold qd
    field_simp
    ring
  set s := rootAct d u * qd d ^ d with hs
  have hs0 : 0 ≤ s := by positivity
  set z := 1 / (1 + s) with hz
  have hz0 : 0 < z := by positivity
  have hz1 : z ≤ 1 := by rw [hz, div_le_one (by linarith)]; linarith
  have hrec : 1 / z = 1 + rootAct d u * ∏ _i : Fin d, qd d := by
    rw [prod_const, card_univ, Fintype.card_fin, hz, one_div_one_div]
  have hang := SCAng.angF_ang hr0 (fun _ : Fin d => qd d) (fun _ => hq0) (fun _ => hq1) hrec
  have e1 : (fun _ : Fin d => am_y0 d) = (fun i : Fin d => am_ang ((fun _ : Fin d => qd d) i)) := by
    funext i; exact hy
  rw [e1, hang]
  have hv := cs_v_eq hz0 hz1
  have e2 : Real.tanh (am_ang z) ^ 2 = 1 - z := by linarith
  rw [e2, hz]
  -- `1 − 1/(1+s) = (1−u)/d`
  have hs' : s = (1 - u) / ((d : ℝ) - 1 + u) := by
    rw [hs, rootAct, div_mul_eq_mul_div, mul_assoc, mul_comm (1 - u), ← mul_assoc, hlq]
    field_simp
  rw [hs']
  unfold bRef
  have hden : (0 : ℝ) < (d : ℝ) - 1 + u := by linarith
  have hdne : (d : ℝ) ≠ 0 := by linarith
  have hden2 : (1 : ℝ) + (1 - u) / ((d : ℝ) - 1 + u) = d / ((d : ℝ) - 1 + u) := by
    field_simp; ring
  rw [hden2, one_div_div]
  field_simp
  ring

end ord

/-! ## 6. Numerical closing steps -/

lemma a3_tc_num_K {δ C0 A : ℝ} (hδ : 0 ≤ δ) (hC0 : 0 ≤ C0) (hA : 0 ≤ A) :
    1 ≤ 1 + 4 * δ * C0 + 2 * δ * A + 2 * C0 + 2 * A ∧
      2 * C0 ≤ 1 + 4 * δ * C0 + 2 * δ * A + 2 * C0 + 2 * A ∧
      2 * A ≤ 1 + 4 * δ * C0 + 2 * δ * A + 2 * C0 + 2 * A ∧
      4 * δ * C0 ≤ 1 + 4 * δ * C0 + 2 * δ * A + 2 * C0 + 2 * A ∧
      2 * δ * A ≤ 1 + 4 * δ * C0 + 2 * δ * A + 2 * C0 + 2 * A := by
  have h1 := mul_nonneg hδ hC0
  have h2 := mul_nonneg hδ hA
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

lemma a3_tc_num_nonroot {C0 A K s m x : ℝ} (hs : 0 < s) (hm : 0 ≤ m) (hK1 : 2 * C0 ≤ K)
    (hK2 : 2 * A ≤ K) (hx : x ≤ 2 * (C0 / s + A * m)) : x ≤ K / s + K * m := by
  have h1 : 2 * C0 / s ≤ K / s := div_le_div_of_nonneg_right hK1 hs.le
  have h2 : 2 * A * m ≤ K * m := mul_le_mul_of_nonneg_right hK2 hm
  have h3 : 2 * (C0 / s + A * m) = 2 * C0 / s + 2 * A * m := by ring
  linarith

lemma a3_tc_num_zero {K m x : ℝ} (hK : 1 ≤ K) (hm : 0 ≤ m) (hx : x ≤ 1) :
    x ≤ K / Real.sqrt (((0 : ℕ) : ℝ) + 1) + K * m := by
  simp only [Nat.cast_zero, zero_add, Real.sqrt_one, div_one]
  have := mul_nonneg (by linarith : (0 : ℝ) ≤ K) hm
  linarith

lemma a3_tc_num_root {C0 A K m x δ : ℝ} {R' : ℕ} (hC0 : 0 ≤ C0) (hδ : 0 ≤ δ) (hm : 0 ≤ m)
    (hK1 : 4 * δ * C0 ≤ K) (hK2 : 2 * δ * A ≤ K)
    (hx : x ≤ 2 * (δ * (C0 / Real.sqrt ((R' : ℝ) + 1)) + A * δ * m)) :
    x ≤ K / Real.sqrt (((R' + 1 : ℕ) : ℝ) + 1) + K * m := by
  have hs1 : 0 < Real.sqrt ((R' : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  have hs2' : 0 < Real.sqrt (((R' + 1 : ℕ) : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  have hs2 : Real.sqrt (((R' + 1 : ℕ) : ℝ) + 1) ≤ 2 * Real.sqrt ((R' : ℝ) + 1) := by
    rw [show (2 : ℝ) * Real.sqrt ((R' : ℝ) + 1) = Real.sqrt (4 * ((R' : ℝ) + 1)) by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]]
    apply Real.sqrt_le_sqrt
    push_cast
    linarith [(Nat.cast_nonneg R' : (0 : ℝ) ≤ R')]
  have hinv : C0 / Real.sqrt ((R' : ℝ) + 1) ≤ 2 * C0 / Real.sqrt (((R' + 1 : ℕ) : ℝ) + 1) := by
    rw [div_le_div_iff₀ hs1 hs2']
    calc C0 * Real.sqrt (((R' + 1 : ℕ) : ℝ) + 1) ≤ C0 * (2 * Real.sqrt ((R' : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hs2 hC0
      _ = 2 * C0 * Real.sqrt ((R' : ℝ) + 1) := by ring
  have h1 : 4 * δ * C0 / Real.sqrt (((R' + 1 : ℕ) : ℝ) + 1) ≤
      K / Real.sqrt (((R' + 1 : ℕ) : ℝ) + 1) :=
    div_le_div_of_nonneg_right hK1 hs2'.le
  have h2 : 2 * δ * A * m ≤ K * m := mul_le_mul_of_nonneg_right hK2 hm
  have h3 : 2 * (δ * (C0 / Real.sqrt ((R' : ℝ) + 1))) ≤
      4 * δ * C0 / Real.sqrt (((R' + 1 : ℕ) : ℝ) + 1) := by
    have := mul_le_mul_of_nonneg_left hinv (by positivity : (0 : ℝ) ≤ 2 * δ)
    calc 2 * (δ * (C0 / Real.sqrt ((R' : ℝ) + 1))) =
          2 * δ * (C0 / Real.sqrt ((R' : ℝ) + 1)) := by ring
      _ ≤ 2 * δ * (2 * C0 / Real.sqrt (((R' + 1 : ℕ) : ℝ) + 1)) := this
      _ = 4 * δ * C0 / Real.sqrt (((R' + 1 : ℕ) : ℝ) + 1) := by ring
  have h4 : 2 * (δ * (C0 / Real.sqrt ((R' : ℝ) + 1)) + A * δ * m) =
      2 * (δ * (C0 / Real.sqrt ((R' : ℝ) + 1))) + 2 * δ * A * m := by ring
  linarith

/-- `|tanh² a − tanh² b| ≤ 2|a − b|`, with a target identified with `tanh² b`. -/
lemma a3_tc_occ_angle {z t a : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1) (ht : Real.tanh a ^ 2 = t) :
    |(1 - z) - t| ≤ 2 * |am_ang z - a| := by
  have hv := cs_v_eq hz0 hz1
  have e1 : 1 - z = Real.tanh (am_ang z) ^ 2 := by linarith
  rw [e1, ← ht]
  exact cs_tanh_sq_lip _ _

/-! ## 7. The node theorem -/

/-- **[A3-TC] `a3_tc` proved** (the frozen type `A3TcStmt`, no hypotheses). -/
theorem a3_tc {d : ℕ} (hd : 2 ≤ d) : A3TcStmt d := by
  obtain ⟨C0, hC0, htc⟩ := SCAng.critSSMGen_tc_full hd
  have hA := (cs_A0_pos hd).le
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  obtain ⟨hK1, hK2, hK3, hK4, hK5⟩ := a3_tc_num_K hd0 hC0 hA
  refine ⟨1 + 4 * d * C0 + 2 * d * am_A0 d + 2 * C0 + 2 * am_A0 d, by linarith, ?_⟩
  intro V _ _ H _ X par hdeg hdegX hbfs u hu v hv R
  have hb01 : ∀ w, 0 ≤ extAct d X u w ∧ extAct d X u w ≤ lamc d := by
    intro w
    unfold extAct
    split_ifs with hw
    · exact rootAct_mem hd (hu w hw).1 (hu w hw).2
    · exact ⟨(lamc_pos hd).le, le_rfl⟩
  have hb0 : ∀ w, 0 ≤ extAct d X u w := fun w => (hb01 w).1
  have hb1 : ∀ w, extAct d X u w ≤ lamc d := fun w => (hb01 w).2
  have hbX : ∀ w, w ∉ X → extAct d X u w = lamc d := by
    intro w hw; unfold extAct; rw [if_neg hw]
  -- the first obstructions
  obtain ⟨S, hmass, hSmem⟩ : ∃ S : Finset (List (Fin d)),
      obsMass H X d par v R = ∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length ∧
        ∀ γ, γ ∈ S ↔ γ.length ≤ R ∧ IsFirstObs H X par v γ :=
    ⟨_, rfl, fun γ => by simp only [mem_filter, a3_tc_mem_wordsLe]⟩
  have hSpf := a3_tc_prefixFree hSmem
  have hSR : ∀ σ ∈ S, σ.length ≤ R := fun σ hσ => ((hSmem σ).1 hσ).1
  have hnil := a3_tc_nil_notMem hSmem
  have hcrit := a3_tc_act_crit hbX hSmem
  rw [hmass]
  have hM0 : 0 ≤ Real.sqrt (∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length) := Real.sqrt_nonneg _
  have hsR : 0 < Real.sqrt ((R : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  have hord : SCGen.IsSlotOrder H (canonOrd H) := SCGen.isSlotOrder_canon
  -- the root vacancy
  have hzr : 1 / (1 + lamc d) ≤ SCGen.vacf H (extAct d X u) (opRootSet X par v) v ∧
      SCGen.vacf H (extAct d X u) (opRootSet X par v) v ≤ 1 := SCGen.vacf_bounds hb0 hb1 _ _
  have hz0 : 0 < SCGen.vacf H (extAct d X u) (opRootSet X par v) v :=
    lt_of_lt_of_le (by have := lamc_pos hd; positivity) hzr.1
  by_cases hvX : v ∈ X
  · -- **root**
    have hTu : opRootSet X par v = univ := by unfold opRootSet; rw [if_pos hvX]
    have hp : pOcc H (extAct d X u) v = 1 - SCGen.vacf H (extAct d X u) (opRootSet X par v) v := by
      rw [hTu, ← a3_tc_occ_vac hb0 (mem_univ v)]
      exact (SCGen.occf_eq_hcOcc _ univ v).symm
    unfold bStat
    rw [if_pos hvX, hp]
    rcases Nat.eq_zero_or_pos R with hR0 | hRpos
    · -- `R = 0`: `B₀ ≤ 1`
      subst hR0
      have hu0 := (hu v hvX).1
      have hu1 := (hu v hvX).2
      have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
      have hbr0 : 0 ≤ bRef d (u v) := by unfold bRef; exact div_nonneg (by linarith) hd0
      have hbr1 : bRef d (u v) ≤ 1 := by
        unfold bRef
        rw [div_le_one (by linarith)]; linarith
      refine a3_tc_num_zero hK1 hM0 ?_
      rw [abs_le]; constructor <;> linarith [hzr.1, hzr.2]
    · obtain ⟨R', rfl⟩ : ∃ R', R = R' + 1 := ⟨R - 1, by omega⟩
      have hvT : v ∈ opRootSet X par v := by rw [hTu]; exact mem_univ v
      have hvac := SCGen.op_isVacTree hd hdeg (extAct d X u) hb0 hb1 hord (opRootSet X par v) hvT
        (a3_tc_slots_root (hdegX v hvX)) (R' + 1)
      have hroot := a3_tc_tree_root hd htc (hvac.toAng hd) hSpf hSR hnil
        (fun γ hne hlen hns => hcrit γ hne hlen.le hns)
      have hact0 : SCGen.opAct (extAct d X u) (canonOrd H) (opRootSet X par v) v
          ([] : List (Fin d)) = rootAct d (u v) := by
        show extAct d X u v = _; unfold extAct; rw [if_pos hvX]
      rw [hact0] at hroot
      have hfix := a3_tc_root_fixed hd (hu v hvX).1 (hu v hvX).2
      refine a3_tc_num_root hC0 hd0 hM0 hK4 hK5 ?_
      refine le_trans (a3_tc_occ_angle hz0 hzr.2 hfix) ?_
      have : |am_ang (SCGen.vacf H (extAct d X u) (opRootSet X par v) v) -
          CriticalCounting.angF (rootAct d (u v)) (fun _ : Fin d => am_y0 d)| ≤
          d * (C0 / Real.sqrt ((R' : ℝ) + 1)) +
            am_A0 d * d * Real.sqrt (∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length) := hroot
      linarith
  · -- **nonroot**
    obtain ⟨y, hpy, hadj, -⟩ := (hbfs v).1 ⟨hv, hvX⟩
    have hparent : parentOf par v = y := by unfold parentOf; rw [hpy]; rfl
    have hTe : opRootSet X par v = univ.erase y := by
      unfold opRootSet; rw [if_neg hvX, hparent]
    have hvT : v ∈ opRootSet X par v := by
      rw [hTe]; exact mem_erase.2 ⟨H.ne_of_adj hadj, mem_univ v⟩
    unfold bStat
    rw [if_neg hvX, hparent, a3_tc_ratio hb0 hadj, ← hTe, a3_tc_occ_vac hb0 hvT]
    have hvac := SCGen.op_isVacTree hd hdeg (extAct d X u) hb0 hb1 hord (opRootSet X par v) hvT
      (a3_tc_slots_nonroot hvX (hparent ▸ hadj) (hdeg v)) R
    have hcrit' : ∀ γ : List (Fin d), γ.length < R → (∀ σ ∈ S, ¬ σ <+: γ) →
        SCGen.opAct (extAct d X u) (canonOrd H) (opRootSet X par v) v γ = lamc d := by
      intro γ hlen hns
      by_cases hne : γ = []
      · subst hne; show extAct d X u v = _; exact hbX v hvX
      · exact hcrit γ hne hlen.le hns
    have htree := a3_tc_tree_nonroot htc (hvac.toAng hd) hSpf hSR hcrit'
    refine a3_tc_num_nonroot hsR hM0 hK2 hK3 ?_
    refine le_trans (a3_tc_occ_angle hz0 hzr.2 (cs_tanh_y0_sq hd)) ?_
    have : |am_ang (SCGen.vacf H (extAct d X u) (opRootSet X par v) v) - am_y0 d| ≤
        C0 / Real.sqrt ((R : ℝ) + 1) +
          am_A0 d * Real.sqrt (∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length) := htree
    linarith

end N

/-- **[A3-TC] proved** (the frozen type `A3TcStmt`; alias of `N.a3_tc`). -/
theorem a3_tc_proof {d : ℕ} (hd : 2 ≤ d) : A3TcStmt d := N.a3_tc hd

end SCArms
end CritFPTAS
