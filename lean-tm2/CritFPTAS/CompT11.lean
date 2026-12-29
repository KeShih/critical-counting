import CritFPTAS.CompT11N_cut_balanced
import CritFPTAS.CompT11N_fcCut_eq_tv
import CritFPTAS.snprobFinal

/-!
# COMP-T11, targets (no `sorry` in the import closure): `SCLevels.K3Iface` from SC-PROJECTION

Composition task T11 (`reports/COMPOSITION-PLAN.md` §3; report `reports/COMP-T11.md`). The four nodes
of `CompT11Nodes` (`kids_le`, `cut_realize`, `cut_balanced`, `fcCut_eq_tv`) are proved in
`CompT11N_cut_realize`, `CompT11N_cut_balanced`, `CompT11N_fcCut_eq_tv` (as `N.<node>_proof`, frozen
identity checked in scratch); the targets below use those proofs directly (LOCAL_WORKFLOW §4e.3).

## Targets
* `k3IfaceAt_of_bound` — the core: one (K6) first bound at balance `K` (`K6FirstB n K α L b C`) gives
  the body `K3IfaceAt (n+1) K α` of `SCLevels.K3Iface`.
* `k3Iface_of_projB` — **`SCLevels.K3Iface d`** from `K3GraphCopy`, `K3COmitCopy` (frozen SC-PROJ) and
  the balance-K export `K6FirstBalIface` (INTERFACE-PENDING, owner SC-PROJ).
* `k3IfaceAt_of_proj` — from the frozen SC-PROJ statements only (`K3GraphCopy`, `K3COmitCopy`,
  `K6FirstCopy`): the body of `K3Iface` at every balance constant `K ≤ 4`.

The literal target of the plan, `K3Iface d` from `K3GraphCopy` and `K6FirstCopy`, is **not
derivable**: `K6First` is stated for `Balanced 4` trees only, `K3Iface` quantifies over every `K`,
and a `K`-balanced cut with `K > 8` is not the actual tree of any `4`-balanced `T⁰` (report §2).

## Named hypotheses (all explicit binders, LOCAL_WORKFLOW §2.6)
`H_k3 : K3GraphCopy` (SC-PROJ `k3_graph`), `H_omit : K3COmitCopy` (SC-PROJ `k3C_omit`), and either
`H_k6b : K6FirstBalIface` (INTERFACE-PENDING) or `H_k6 : K6FirstCopy` (SC-PROJ `k6_first` ∘ `lemmaT`).
`IsGeod` is not used (the bridge needs only `IsCut`, `IsBal` and the degree bound).

Reused (exact names): `SCProb.{hbRes_hcMu, hcMu_pos_iff}` (root `snprobFinal`), `lamc_pos`,
`CompT11.{actT_false_t11, stopOK_false_t11, balanced_mono_t11, nodes_layT_t11, layLab_word_t11,
wordOf_inj_t11, mem_occSet_t11}` (`CompT11Defs`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.CompT11

open Finset CritFPTAS.Probe2Layout CritFPTAS.Probe2Layout.PTree CritFPTAS.SC.Proj
open CritFPTAS.SCCutsPre (Cut)

variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}

/-! ## 1. The law side -/

/-- A configuration of positive critical mass has an independent occupied set. -/
theorem occSet_indep_t11 (G : SimpleGraph V) [DecidableRel G.Adj] (hd : 2 ≤ n + 1) (σ : V → Bool)
    (hσ : 0 < SCCutsPre.muC G (n + 1) σ) : SCProb.occSet σ ∈ CritFPTAS.indepSets G univ := by
  have h := (SCProb.hcMu_pos_iff G (fun _ => lamc (n + 1)) (fun _ => lamc_pos hd) σ).1 hσ
  exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.subset_univ _), h⟩

/-- **(T11 item 3) `hcD_eq_hbRes`**: at a feasible configuration the graph residual of (K3) is the
heat-bath residual of the critical law (root `SCProb.hbRes_hcMu`). -/
theorem hcD_eq_hbRes_t11 (G : SimpleGraph V) [DecidableRel G.Adj] (hd : 2 ≤ n + 1) (σ : V → Bool)
    (hσ : 0 < SCCutsPre.muC G (n + 1) σ) (v : V) :
    SCAn.Poisson.hcD G (fun _ => lamc (n + 1)) v (SCProb.occSet σ) =
      SCProb.hbRes (SCCutsPre.muC G (n + 1)) v σ := by
  unfold SCCutsPre.muC at hσ ⊢
  rw [SCProb.hbRes_hcMu G _ (fun _ => (lamc_pos hd).le) σ hσ v]
  unfold SCAn.Poisson.hcD
  simp [SCProb.occSet]

/-! ## 2. The tree side -/

/-- Pulled-back spins of an independent set are feasible on a realized tree (vacant pivot). -/
theorem tfeas_t11 {G : SimpleGraph V} [DecidableRel G.Adj] {u : V} {T0 : PTree n}
    {lab : Pos n → Option V} (hR : IsRealize G u T0 lab) {ω : Finset V}
    (hω : ω ∈ CritFPTAS.indepSets G univ) : TFeas T0 false (pullS lab ω) := by
  refine ⟨fun h => absurd h Bool.false_ne_true, fun γ hγ i h1 => ?_⟩
  have hind := (Finset.mem_filter.1 hω).2
  unfold pullS at h1 ⊢
  cases hv : lab γ with
  | none => simp only [hv] at h1; exact absurd h1 Bool.false_ne_true
  | some v =>
    simp only [hv, decide_eq_true_eq] at h1
    cases hw : lab (γ ++ [i]) with
    | none => rfl
    | some w =>
      simp only [decide_eq_false_iff_not]
      intro hwω
      exact hind v h1 w hwω (hR.2.2.1 γ hγ i v w hv hw)

/-- **Strong injectivity of the realization at interior positions** (`IsCut.inj`, `IsCut.bdry_out`,
injectivity of `wordOf`): no other position, interior or pin, carries the label of a node. -/
theorem layLab_inj_t11 {G : SimpleGraph V} [DecidableRel G.Adj] {u x : V} {T : Cut V (n + 1)}
    (hcut : SCCutsPre.IsCut G (n + 1) x (some u) T) {p q : Pos n} (hp : p ∈ nodes (layT T))
    (hq : layLab T q = layLab T p) : q = p := by
  obtain ⟨γ, hγS, hwp, -⟩ := nodes_layT_t11 T hp
  have hlp : layLab T p = some (T.lab γ) := by unfold layLab; rw [hwp]; rfl
  rw [hlp] at hq
  obtain ⟨γ', hγ', hwq, hlab⟩ := layLab_word_t11 T hcut.root_mem hq
  have hγ'S : γ' ∈ T.S := by
    rcases Finset.mem_union.1 hγ' with h | h
    · exact h
    · exact absurd hlab (hcut.bdry_out γ' h γ hγS)
  have hγγ : γ' = γ := hcut.inj hγ'S hγS hlab
  subst hγγ
  exact wordOf_inj_t11 T [] q p γ' hwq hwp

/-- Flipping a vertex carried by exactly one position updates the pulled-back spins there only. -/
theorem pullS_flip_t11 {lab : Pos n → Option V} {p : Pos n} {v : V} (hp : lab p = some v)
    (huniq : ∀ q, lab q = some v → q = p) (σ : V → Bool) :
    pullS lab (SCProb.occSet (SCProb.flipAt σ v)) =
      Function.update (pullS lab (SCProb.occSet σ)) p (!σ v) := by
  funext q
  by_cases hqp : q = p
  · subst hqp
    have hmem : v ∈ SCProb.occSet (SCProb.flipAt σ v) ↔ (!σ v) = true := by
      rw [mem_occSet_t11, SCProb.flipAt, Function.update_self]
    rw [Function.update_self]
    unfold pullS
    rw [hp]
    rw [Bool.eq_iff_iff, decide_eq_true_iff, hmem]
  · rw [Function.update_of_ne hqp]
    unfold pullS
    cases hq : lab q with
    | none => rfl
    | some w =>
      have hwv : w ≠ v := fun h => hqp (huniq q (h ▸ hq))
      have hmem : w ∈ SCProb.occSet (SCProb.flipAt σ v) ↔ w ∈ SCProb.occSet σ := by
        rw [mem_occSet_t11, mem_occSet_t11, SCProb.flipAt, Function.update_of_ne hwv]
      simp only [hmem]

/-- **(T11 item 5) `flip_inv`**: the regrouped coefficient omits the spin at its own vertex
(`K3COmitCopy` at the unique node labelled `v`). -/
theorem czOf_flip_t11 (H_omit : K3COmitCopy) {G : SimpleGraph V} [DecidableRel G.Adj] {u x : V}
    {T : Cut V (n + 1)} (hcut : SCCutsPre.IsCut G (n + 1) x (some u) T) (L b : ℕ) (v : V)
    (σ : V → Bool) : czOf L b T v (SCProb.flipAt σ v) = czOf L b T v σ := by
  unfold czOf
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨hpn, hpl⟩ := Finset.mem_filter.1 hp
  rw [pullS_flip_t11 hpl (fun q hq => layLab_inj_t11 hcut hpn (hq.trans hpl.symm)) σ]
  exact H_omit L _ _ none false _ p hpn _

/-- **(T11 item 4) `regroup`**: a sum over tree nodes regrouped by graph vertex. -/
theorem regroup_t11 (N : Finset (Pos n)) (lab : Pos n → Option V) (k : Pos n → ℝ) (h : V → ℝ) :
    ∑ v, (∑ p ∈ N.filter (fun p => lab p = some v), k p) * h v =
      ∑ z ∈ N, k z * (lab z).elim 0 h := by
  simp_rw [Finset.sum_mul, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  cases hz : lab z with
  | none => simp
  | some w => simp

/-- **(T11 item 6) `coef_bound`**: `|Cz v σ| ≤ C Σ_{γ ∈ T.S, lab γ = v} d^{−α|γ|}`, from one (K6)
first bound at balance `K` and the length-preserving injection of nodes into interior words. -/
theorem czOf_bound_t11 {K : ℕ} {α : ℝ} {L b : ℕ} {C : ℝ} (hd : 2 ≤ n + 1) (hC : 0 ≤ C)
    (H6 : K6FirstB n K α L b C) {G : SimpleGraph V} [DecidableRel G.Adj] {u x : V}
    {T : Cut V (n + 1)} (hcut : SCCutsPre.IsCut G (n + 1) x (some u) T)
    (hR : IsRealize G u (layT T) (layLab T)) (hbal : Balanced K (layT T)) (v : V) (σ : V → Bool)
    (hσ : 0 < SCCutsPre.muC G (n + 1) σ) :
    |czOf L b T v σ| ≤ C * ∑ γ ∈ T.S.filter (fun γ => T.lab γ = v),
      ((n + 1 : ℕ) : ℝ) ^ (-(α * (γ.length : ℝ))) := by
  have hF : TFeas (layT T) false (pullS (layLab T) (SCProb.occSet σ)) :=
    tfeas_t11 hR (occSet_indep_t11 G hd σ hσ)
  have hbd : ∀ p, |k3C L (layT T) (isRegOf L b (layT T) (fun _ => false)) none false
      (pullS (layLab T) (SCProb.occSet σ)) p| ≤ C * dpow n (α * p.length) := by
    intro p
    have h := H6 (layT T) hbal (fun _ => false) (stopOK_false_t11 L b _) (fun _ => false) false _
      (by rw [actT_false_t11]; exact hF) p
    rwa [actT_false_t11] at h
  set Fv := (nodes (layT T)).filter (fun p => layLab T p = some v) with hFv
  let wd : Pos n → List (Fin (n + 1 + 1)) := fun p => (wordOf T [] p).getD []
  have hwd : ∀ p ∈ Fv, wordOf T [] p = some (wd p) ∧ wd p ∈ T.S.filter (fun γ => T.lab γ = v) ∧
      (wd p).length = p.length := by
    intro p hp
    obtain ⟨hpn, hpl⟩ := Finset.mem_filter.1 hp
    obtain ⟨γ, hγS, hw, hlen⟩ := nodes_layT_t11 T hpn
    have hwdp : wd p = γ := by simp only [wd, hw, Option.getD_some]
    rw [hwdp]
    refine ⟨hw, Finset.mem_filter.2 ⟨hγS, ?_⟩, hlen⟩
    unfold layLab at hpl
    rw [hw, Option.map_some] at hpl
    exact Option.some.inj hpl
  have hinj : Set.InjOn wd Fv := by
    intro p hp q hq hpq
    have h1 := (hwd p hp).1
    have h2 := (hwd q hq).1
    rw [hpq] at h1
    exact wordOf_inj_t11 T [] p q _ h1 h2
  unfold czOf
  rw [← hFv]
  calc |∑ p ∈ Fv, k3C L (layT T) (isRegOf L b (layT T) (fun _ => false)) none false
          (pullS (layLab T) (SCProb.occSet σ)) p|
      ≤ ∑ p ∈ Fv, |k3C L (layT T) (isRegOf L b (layT T) (fun _ => false)) none false
          (pullS (layLab T) (SCProb.occSet σ)) p| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ Fv, C * dpow n (α * p.length) := Finset.sum_le_sum fun p _ => hbd p
    _ = ∑ γ ∈ Fv.image wd, C * ((n + 1 : ℕ) : ℝ) ^ (-(α * (γ.length : ℝ))) := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [(hwd p hp).2.2]
        rfl
    _ ≤ ∑ γ ∈ T.S.filter (fun γ => T.lab γ = v),
          C * ((n + 1 : ℕ) : ℝ) ^ (-(α * (γ.length : ℝ))) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun γ _ _ => by positivity
        intro γ hγ
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hγ
        exact (hwd p hp).2.1
    _ = C * ∑ γ ∈ T.S.filter (fun γ => T.lab γ = v),
          ((n + 1 : ℕ) : ℝ) ^ (-(α * (γ.length : ℝ))) := (Finset.mul_sum _ _ _).symm

/-! ## 3. The identity and the targets -/

/-- The root spin pulled back to the layout tree is the spin of the slot root. -/
theorem sp_root_t11 {G : SimpleGraph V} [DecidableRel G.Adj] {u x : V} {T : Cut V (n + 1)}
    (hcut : SCCutsPre.IsCut G (n + 1) x (some u) T) (σ : V → Bool) :
    sp (pullS (layLab T) (SCProb.occSet σ)) [] = SCCutsPre.occB x σ := by
  have hl : layLab T [] = some x := by
    unfold layLab
    rw [show wordOf T [] [] = some [] from rfl, Option.map_some, hcut.root_lab]
  simp [sp, bv, pullS, hl, SCProb.occSet, SCCutsPre.occB]

/-- **The (K3) bridge at fixed constants**: one (K6) first bound at balance `K`, exponent `α`, block
parameters `L ≥ 1`, `b ≥ 2` and constant `C ≥ 0` gives the body of `SCLevels.K3Iface` at `K, α`. -/
theorem k3IfaceAt_of_bound {K : ℕ} {α : ℝ} {L b : ℕ} {C : ℝ} (hd : 2 ≤ n + 1) (hL : 1 ≤ L)
    (hb : 2 ≤ b) (hC : 0 ≤ C) (H_k3 : K3GraphCopy) (H_omit : K3COmitCopy)
    (H6 : K6FirstB n K α L b C) : K3IfaceAt (n + 1) K α := by
  refine ⟨C, hC, ?_⟩
  intro V _ _ G _ hdeg u x T hux hcut _hgeo hbal
  have hR := N.cut_realize_proof G hdeg hux hcut
  have hB := N.cut_balanced_proof G hdeg hux hcut hbal
  refine ⟨czOf L b T, ?_, fun z σ => czOf_flip_t11 H_omit hcut L b z σ,
    fun z σ hσ => czOf_bound_t11 hd hC H6 hcut hR hB z σ hσ⟩
  intro σ hσ hσu
  have hω := occSet_indep_t11 G hd σ hσ
  have hR' : IsRealize G u (actT b (layT T) (fun _ => false) (fun _ => false)) (layLab T) := by
    rw [actT_false_t11]; exact hR
  have hK : yUX (decide (u ∈ SCProb.occSet σ)) (pullS (layLab T) (SCProb.occSet σ)) =
      (pN n - tv (actT b (layT T) (fun _ => false) (fun _ => false))
          (pullS (layLab T) (SCProb.occSet σ)) []) * (1 - bv (decide (u ∈ SCProb.occSet σ))) +
        ∑ z ∈ nodes (actT b (layT T) (fun _ => false) (fun _ => false)),
          k3C L (actT b (layT T) (fun _ => false) (fun _ => false))
              (isRegOf L b (layT T) (fun _ => false)) none (decide (u ∈ SCProb.occSet σ))
              (pullS (layLab T) (SCProb.occSet σ)) z *
            (match layLab T z with
              | some v => SCAn.Poisson.hcD G (fun _ => lamc (n + 1)) v (SCProb.occSet σ)
              | none => 0) :=
    H_k3 hd hL hb G u (layT T) (fun _ => false) (stopOK_false_t11 L b _) (fun _ => false)
      (mkRealize hR') (SCProb.occSet σ) hω
  have hdu : decide (u ∈ SCProb.occSet σ) = false := by simp [SCProb.occSet, hσu]
  rw [hdu, actT_false_t11] at hK
  have hK' : yUX false (pullS (layLab T) (SCProb.occSet σ)) =
      (pN n - tv (layT T) (pullS (layLab T) (SCProb.occSet σ)) []) * (1 - bv false) +
        ∑ z ∈ nodes (layT T),
          k3C L (layT T) (isRegOf L b (layT T) (fun _ => false)) none false
              (pullS (layLab T) (SCProb.occSet σ)) z *
            (layLab T z).elim 0
              (fun v => SCAn.Poisson.hcD G (fun _ => lamc (n + 1)) v (SCProb.occSet σ)) := by
    rw [hK]
    congr 1
    refine Finset.sum_congr rfl fun z _ => ?_
    cases layLab T z <;> rfl
  have hsum : ∑ z ∈ nodes (layT T),
      k3C L (layT T) (isRegOf L b (layT T) (fun _ => false)) none false
          (pullS (layLab T) (SCProb.occSet σ)) z *
        (layLab T z).elim 0
          (fun v => SCAn.Poisson.hcD G (fun _ => lamc (n + 1)) v (SCProb.occSet σ)) =
      ∑ z, czOf L b T z σ * SCProb.hbRes (SCCutsPre.muC G (n + 1)) z σ := by
    unfold czOf
    rw [regroup_t11]
    refine Finset.sum_congr rfl fun z _ => ?_
    cases hz : layLab T z with
    | none => rfl
    | some w => simp only [Option.elim_some, hcD_eq_hbRes_t11 G hd σ hσ w]
  rw [N.fcCut_eq_tv_proof hd G hdeg hux hcut σ hσ hσu, ← sp_root_t11 hcut σ, ← hsum]
  simp only [yUX, SC.Words.yInc, pN, bv, Bool.false_eq_true, ↓reduceIte, sub_zero, mul_one] at hK'
  linarith

/-- **T11 target, balance-K form: `SCLevels.K3Iface d`** from SC-PROJ `k3_graph`, `k3C_omit` and the
balance-K (K6) first-bound export (INTERFACE-PENDING `K6FirstBalIface`, owner SC-PROJ). -/
theorem k3Iface_of_projB {d : ℕ} (hd : 2 ≤ d) (H_k3 : K3GraphCopy) (H_omit : K3COmitCopy)
    (H_k6b : K6FirstBalIface) : SCLevels.K3Iface d := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  intro K α hα
  obtain ⟨L₀, b₀, hL₀, hb₀, h⟩ := H_k6b hd K α hα
  obtain ⟨C, hC, h6⟩ := h L₀ le_rfl b₀ le_rfl
  exact k3IfaceAt_of_bound hd hL₀ hb₀ hC H_k3 H_omit h6

/-- **T11 from the frozen SC-PROJ statements only**: the body of `SCLevels.K3Iface d` at every balance
constant `K ≤ 4` (the frozen `K6First` is stated for `Balanced 4`). -/
theorem k3IfaceAt_of_proj {d : ℕ} (hd : 2 ≤ d) (H_k3 : K3GraphCopy) (H_omit : K3COmitCopy)
    (H_k6 : K6FirstCopy) {K : ℕ} (hK : K ≤ 4) {α : ℝ} (hα : α < 1) : K3IfaceAt d K α := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  obtain ⟨L₀, b₀, hL₀, hb₀, h⟩ := H_k6 hd α hα
  obtain ⟨C, hC, h6⟩ := h L₀ le_rfl b₀ le_rfl
  exact k3IfaceAt_of_bound hd hL₀ hb₀ hC H_k3 H_omit
    (fun T0 hT0 => h6 T0 (balanced_mono_t11 hK hT0))

end CritFPTAS.CompT11
