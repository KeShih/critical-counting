import CritFPTAS.SCBatchesStmts
import CritFPTAS.snprobFinal
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# SC-BATCHES node [J3] `j3`: proof of `J3Stmt` (batches.md:48–52)

Proves the exact recursion `(J3)` on a tree region `TreeReg` via:
1. FTC on `t ↦ ∏ w ∈ S, (1 + t * c w)` (`prod_one_add_sub_one`);
2. Tree edge parent/child structure and component separation of `I.erase z` (`treeReg_bcls_*`);
3. Binary factorization and mutual independence of `condE (hcMu G lam)` across disconnected
   components (`condE_mul_of_split`, `condE_prod_indep`);
4. Posterior odds at `z` and algebraic assembly (`j3_proof`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset

namespace CritFPTAS.SCBatches.N

open CritFPTAS.SCBatches

/-! ## Section 1: Interpolating product identity via FTC -/

/-- FTC identity for `t ↦ ∏ w ∈ S, (1 + t * c w)` on `[0, 1]` (batches.md:51). -/
private lemma prod_one_add_sub_one {V : Type*} [DecidableEq V] (S : Finset V) (c : V → ℝ) :
    (∏ w ∈ S, (1 + c w)) - 1 =
      ∑ v ∈ S, c v * ∫ t in (0 : ℝ)..1, ∏ w ∈ S.erase v, (1 + t * c w) := by
  let F : ℝ → ℝ := fun t => ∏ w ∈ S, (1 + t * c w)
  let F' : ℝ → ℝ := fun t => ∑ v ∈ S, c v * ∏ w ∈ S.erase v, (1 + t * c w)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (F' t) t := by
    intro t _
    have h1 : ∀ w ∈ S, HasDerivAt (fun s : ℝ => 1 + s * c w) (c w) t := fun w _ => by
      have h := (hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id' t).mul_const (c w))
      rw [zero_add, one_mul] at h
      exact h
    have h2 : HasDerivAt F (∑ v ∈ S, (∏ w ∈ S.erase v, (1 + t * c w)) • c v) t :=
      HasDerivAt.fun_finsetProd h1
    have hF' : (∑ v ∈ S, (∏ w ∈ S.erase v, (1 + t * c w)) • c v) = F' t :=
      Finset.sum_congr rfl fun v _ => by simp [smul_eq_mul, mul_comm]
    exact hF' ▸ h2
  have hcont_term : ∀ v ∈ S, Continuous (fun t : ℝ => ∏ w ∈ S.erase v, (1 + t * c w)) :=
    fun v _ => continuous_finsetProd _ fun w _ =>
      continuous_const.add (continuous_id.mul continuous_const)
  have hint_term : ∀ v ∈ S,
      IntervalIntegrable (fun t : ℝ => c v * ∏ w ∈ S.erase v, (1 + t * c w))
        MeasureTheory.volume 0 1 :=
    fun v hv => (continuous_const.mul (hcont_term v hv)).intervalIntegrable 0 1
  have hint : IntervalIntegrable F' MeasureTheory.volume 0 1 :=
    (continuous_finsetSum S fun v hv =>
      continuous_const.mul (hcont_term v hv)).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hF0 : F 0 = 1 := by simp [F]
  have hF1 : F 1 = ∏ w ∈ S, (1 + c w) := by simp [F]
  rw [hF1, hF0] at hftc
  rw [← hftc]
  change ∫ t in (0 : ℝ)..1, (∑ v ∈ S, c v * ∏ w ∈ S.erase v, (1 + t * c w)) = _
  rw [intervalIntegral.integral_finsetSum hint_term]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [intervalIntegral.integral_const_mul]

/-! ## Section 2: Tree-region separation of `I.erase z` -/

section tree

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Membership characterization for `ipath G I r`. -/
private lemma mem_ipath_iff {I : Finset V} {r : V} {γ : List V} :
    γ ∈ ipath G I r ↔
      γ.head? = some r ∧ γ.Nodup ∧ γ.IsChain G.Adj ∧ ∀ y ∈ γ, y ∈ I := by
  simp only [ipath, Finset.mem_filter, Walks.mem_pfrom]
  tauto

/-- Paths in `ipath G I r` are nonempty. -/
private lemma ipath_ne_nil {I : Finset V} {r : V} {γ : List V} (h : γ ∈ ipath G I r) :
    γ ≠ [] := by
  have hh := (mem_ipath_iff G).1 h |>.1
  rintro rfl; simp at hh

/-- The last vertex of a path in `ipath G I r` belongs to the path. -/
private lemma ipath_getLastD_mem {I : Finset V} {r : V} {γ : List V} (h : γ ∈ ipath G I r) :
    γ.getLastD r ∈ γ := by
  have hne := ipath_ne_nil G h
  rw [← List.dropLast_append_getLast hne]
  simp

/-- Extending a path in `ipath G I r` by a fresh adjacent vertex in `I`. -/
private lemma ipath_append_singleton {I : Finset V} {r v : V} {γ : List V}
    (hγ : γ ∈ ipath G I r) (hvI : v ∈ I) (hadj : G.Adj (γ.getLastD r) v) (hv : v ∉ γ) :
    γ ++ [v] ∈ ipath G I r ∧ (γ ++ [v]).getLastD r = v := by
  obtain ⟨hhead, hnd, hch, hsub⟩ := (mem_ipath_iff G).1 hγ
  have hne : γ ≠ [] := ipath_ne_nil G hγ
  refine ⟨(mem_ipath_iff G).2 ⟨?_, ?_, ?_, ?_⟩, by simp⟩
  · rw [List.head?_append_of_ne_nil _ hne]; exact hhead
  · refine List.nodup_append.2 ⟨hnd, List.nodup_singleton v, ?_⟩
    intro a ha b hb
    rw [List.mem_singleton] at hb
    subst hb
    intro e; subst e; exact hv ha
  · refine List.isChain_append.2 ⟨hch, List.isChain_singleton v, ?_⟩
    intro a ha b hb
    rw [List.getLast?_eq_some_getLast hne, Option.mem_def, Option.some.injEq] at ha
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
    subst ha; subst hb
    have hgl : γ.getLastD r = γ.getLast hne := by
      conv_lhs => rw [← List.dropLast_append_getLast hne]
      simp
    rwa [← hgl]
  · intro y hy
    rcases List.mem_append.1 hy with hy | hy
    · exact hsub y hy
    · rw [List.mem_singleton] at hy; subst hy; exact hvI

/-- Splitting a path in `ipath G I r` at any vertex `v ∈ γ`. -/
private lemma ipath_split_mem {I : Finset V} {r v : V} {γ : List V}
    (hγ : γ ∈ ipath G I r) (hv : v ∈ γ) :
    ∃ p q : List V, γ = p ++ q ∧ p ∈ ipath G I r ∧ p.getLastD r = v ∧ v ∉ q := by
  obtain ⟨hhead, hnd, hch, hsub⟩ := (mem_ipath_iff G).1 hγ
  obtain ⟨l₁, l₂, hsplit⟩ := List.append_of_mem hv
  refine ⟨l₁ ++ [v], l₂, ?_, ?_, by simp, ?_⟩
  · simp [hsplit]
  · have hEq : γ = (l₁ ++ [v]) ++ l₂ := by simp [hsplit]
    have hpne : l₁ ++ [v] ≠ [] := by simp
    refine (mem_ipath_iff G).2 ⟨?_, ?_, ?_, ?_⟩
    · rw [hEq, List.head?_append_of_ne_nil _ hpne] at hhead
      exact hhead
    · rw [hEq] at hnd
      exact (List.nodup_append.1 hnd).1
    · rw [hEq] at hch
      exact (List.isChain_append.1 hch).1
    · intro y hy
      exact hsub y (by rw [hEq]; exact List.mem_append_left _ hy)
  · rw [hsplit, List.nodup_append] at hnd
    exact (List.nodup_cons.1 hnd.2.1).1

/-- The unique tree path from `r` to `y` inside `I` (default `[]` off `I`). -/
private def tpath {d : ℕ} {lamLo : ℝ} {lam : V → ℝ} {I : Finset V} {r : V}
    (hT : TreeReg G d lamLo lam I r) (y : V) : List V :=
  if hy : y ∈ I then Classical.choose (hT.conn y hy) else []

private lemma tpath_mem {d : ℕ} {lamLo : ℝ} {lam : V → ℝ} {I : Finset V} {r : V}
    (hT : TreeReg G d lamLo lam I r) {y : V} (hy : y ∈ I) :
    tpath G hT y ∈ ipath G I r := by
  unfold tpath; rw [dif_pos hy]; exact (Classical.choose_spec (hT.conn y hy)).1

private lemma tpath_last {d : ℕ} {lamLo : ℝ} {lam : V → ℝ} {I : Finset V} {r : V}
    (hT : TreeReg G d lamLo lam I r) {y : V} (hy : y ∈ I) :
    (tpath G hT y).getLastD r = y := by
  unfold tpath; rw [dif_pos hy]; exact (Classical.choose_spec (hT.conn y hy)).2

private lemma tpath_eq {d : ℕ} {lamLo : ℝ} {lam : V → ℝ} {I : Finset V} {r : V}
    (hT : TreeReg G d lamLo lam I r) {y : V} (hy : y ∈ I) {γ : List V}
    (hγ : γ ∈ ipath G I r) (hlast : γ.getLastD r = y) :
    γ = tpath G hT y :=
  hT.uniq γ hγ (tpath G hT y) (tpath_mem G hT hy) (by rw [hlast, tpath_last G hT hy])

/-- If `v ∈ tpath u` and `v ≠ u`, then `tpath v` is a strict prefix of `tpath u`. -/
private lemma tpath_prefix_of_mem {d : ℕ} {lamLo : ℝ} {lam : V → ℝ} {I : Finset V} {r : V}
    (hT : TreeReg G d lamLo lam I r) {u v : V} (hu : u ∈ I) (hv : v ∈ I)
    (hvu : v ∈ tpath G hT u) :
    ∃ q : List V, tpath G hT u = tpath G hT v ++ q ∧ (v ≠ u → q ≠ []) := by
  obtain ⟨p, q, hEq, hp, hplast, _⟩ := ipath_split_mem G (tpath_mem G hT hu) hvu
  have hpv : p = tpath G hT v := tpath_eq G hT hv hp hplast
  refine ⟨q, by rw [← hpv]; exact hEq, ?_⟩
  intro hne hq
  subst hq
  have h1 := tpath_last G hT hu
  rw [hEq, List.append_nil, hplast] at h1
  exact hne h1

/-- Every edge inside a `TreeReg` connects a parent and child along the `r`-tree. -/
private lemma tpath_edge {d : ℕ} {lamLo : ℝ} {lam : V → ℝ} {I : Finset V} {r : V}
    (hT : TreeReg G d lamLo lam I r) {u v : V} (hu : u ∈ I) (hv : v ∈ I) (huv : G.Adj u v) :
    tpath G hT v = tpath G hT u ++ [v] ∨ tpath G hT u = tpath G hT v ++ [u] := by
  by_cases hvu : v ∈ tpath G hT u
  · obtain ⟨q, hEq, hqne⟩ := tpath_prefix_of_mem G hT hu hv hvu
    have hq : q ≠ [] := hqne huv.ne.symm
    have hlen : (tpath G hT v).length < (tpath G hT u).length := by
      rw [hEq, List.length_append]
      have : 0 < q.length := List.length_pos_iff.2 hq
      omega
    have huv_not : u ∉ tpath G hT v := by
      intro hmem
      obtain ⟨q', hEq', _⟩ := tpath_prefix_of_mem G hT hv hu hmem
      have : (tpath G hT u).length ≤ (tpath G hT v).length := by
        rw [hEq', List.length_append]; omega
      omega
    have hlast : (tpath G hT v).getLastD r = v := tpath_last G hT hv
    obtain ⟨hmem', hlast'⟩ := ipath_append_singleton G (tpath_mem G hT hv) hu
      (by rw [hlast]; exact huv.symm) huv_not
    exact Or.inr (tpath_eq G hT hu hmem' hlast').symm
  · have hlast : (tpath G hT u).getLastD r = u := tpath_last G hT hu
    obtain ⟨hmem', hlast'⟩ := ipath_append_singleton G (tpath_mem G hT hu) hv
      (by rw [hlast]; exact huv) hvu
    exact Or.inl (tpath_eq G hT hv hmem' hlast').symm

/-- Component label in `I.erase z`: the first step after `z` on `tpath y`, or `none` if `z ∉ tpath y`. -/
private def bcls {d : ℕ} {lamLo : ℝ} {lam : V → ℝ} {I : Finset V} {r : V}
    (hT : TreeReg G d lamLo lam I r) (z y : V) : Option V :=
  if z ∈ tpath G hT y then ((tpath G hT y).drop (tpath G hT z).length).head? else none

/-- Adjacent vertices in `I.erase z` have the same component label `bcls`. -/
private lemma bcls_eq_of_adj {d : ℕ} {lamLo : ℝ} {lam : V → ℝ} {I : Finset V} {r z : V}
    (hT : TreeReg G d lamLo lam I r) (hz : z ∈ I) {u v : V}
    (hu : u ∈ I.erase z) (hv : v ∈ I.erase z) (huv : G.Adj u v) :
    bcls G hT z u = bcls G hT z v := by
  have step : ∀ {x y : V}, x ∈ I.erase z → y ∈ I.erase z →
      tpath G hT y = tpath G hT x ++ [y] → bcls G hT z x = bcls G hT z y := by
    intro x y hx hy hxy
    have hxI : x ∈ I := (Finset.mem_erase.1 hx).2
    have hxz : x ≠ z := (Finset.mem_erase.1 hx).1
    have hyz : y ≠ z := (Finset.mem_erase.1 hy).1
    have hziff : z ∈ tpath G hT y ↔ z ∈ tpath G hT x := by
      rw [hxy]; simp [hyz.symm]
    unfold bcls
    by_cases hzx : z ∈ tpath G hT x
    · rw [if_pos hzx, if_pos (hziff.2 hzx)]
      obtain ⟨q, hEq, hqne⟩ := tpath_prefix_of_mem G hT hxI hz hzx
      have hq : q ≠ [] := hqne hxz.symm
      rw [hxy, hEq, List.append_assoc, List.drop_left, List.drop_left]
      exact (List.head?_append_of_ne_nil _ hq).symm
    · rw [if_neg hzx, if_neg (mt hziff.1 hzx)]
  rcases tpath_edge G hT (Finset.mem_erase.1 hu).2 (Finset.mem_erase.1 hv).2 huv with h | h
  · exact step hu hv h
  · exact (step hv hu h).symm

/-- Distinct neighbours of `z` in `I` have distinct component labels `bcls`. -/
private lemma bcls_inj_on_neighbors {d : ℕ} {lamLo : ℝ} {lam : V → ℝ} {I : Finset V} {r z : V}
    (hT : TreeReg G d lamLo lam I r) (hz : z ∈ I) {w₁ w₂ : V}
    (hw₁I : w₁ ∈ I) (hw₂I : w₂ ∈ I) (hzw₁ : G.Adj z w₁) (hzw₂ : G.Adj z w₂)
    (heq : bcls G hT z w₁ = bcls G hT z w₂) :
    w₁ = w₂ := by
  have eval : ∀ {w : V}, w ∈ I → G.Adj z w →
      (bcls G hT z w = some w) ∨ (bcls G hT z w = none ∧ tpath G hT z = tpath G hT w ++ [z]) := by
    intro w hwI hzw
    rcases tpath_edge G hT hz hwI hzw with h | h
    · left
      have hzw_mem : z ∈ tpath G hT w := by
        rw [h]
        exact List.mem_append_left _ (by
          have := ipath_getLastD_mem G (tpath_mem G hT hz)
          rwa [tpath_last G hT hz] at this)
      unfold bcls
      rw [if_pos hzw_mem, h, List.drop_left]
      rfl
    · right
      have hnd := ((mem_ipath_iff G).1 (tpath_mem G hT hz)).2.1
      rw [h, List.nodup_append] at hnd
      have hznot : z ∉ tpath G hT w := fun hm => hnd.2.2 z hm z (List.mem_singleton_self z) rfl
      refine ⟨?_, h⟩
      unfold bcls; rw [if_neg hznot]
  rcases eval hw₁I hzw₁ with h1 | ⟨h1, hp1⟩ <;> rcases eval hw₂I hzw₂ with h2 | ⟨h2, hp2⟩
  · rw [h1, h2] at heq; exact Option.some.inj heq
  · rw [h1, h2] at heq; simp at heq
  · rw [h1, h2] at heq; simp at heq
  · have hEq : tpath G hT w₁ ++ [z] = tpath G hT w₂ ++ [z] := hp1.symm.trans hp2
    have htp : tpath G hT w₁ = tpath G hT w₂ := List.append_inj_left' hEq rfl
    have hlast1 := tpath_last G hT hw₁I
    have hlast2 := tpath_last G hT hw₂I
    rw [← hlast1, htp, hlast2]

end tree

/-! ## Section 3: Conditional factorization of `hcMu` across disconnected components -/

section factor

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The fibre of configurations agreeing with `σ` on `B`. -/
private def fib (B : Finset V) (σ : V → Bool) : Finset (V → Bool) :=
  univ.filter (fun τ => ∀ u ∈ B, τ u = σ u)

private lemma mem_fib {B : Finset V} {σ τ : V → Bool} :
    τ ∈ fib B σ ↔ ∀ u ∈ B, τ u = σ u := by
  simp [fib]

private lemma hcWeight_nonneg {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v) (τ : V → Bool) :
    0 ≤ SCProb.hcWeight G lam τ := by
  unfold SCProb.hcWeight
  split_ifs
  · exact Finset.prod_nonneg fun u _ => hlam u
  · exact le_rfl

private lemma hcWeight_false (lam : V → ℝ) :
    SCProb.hcWeight G lam (fun _ => false) = 1 := by
  have hocc : SCProb.occSet (fun _ : V => false) = ∅ := by ext u; simp [SCProb.occSet]
  have hind : IsIndep G (SCProb.occSet (fun _ : V => false)) := by
    rw [hocc]; intro x hx; simp at hx
  unfold SCProb.hcWeight
  rw [if_pos hind, hocc, Finset.prod_empty]

private lemma sum_hcWeight_pos {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v) :
    0 < ∑ τ, SCProb.hcWeight G lam τ := by
  have h1 : SCProb.hcWeight G lam (fun _ => false) ≤ ∑ τ, SCProb.hcWeight G lam τ :=
    Finset.single_le_sum (fun τ _ => hcWeight_nonneg G hlam τ) (Finset.mem_univ _)
  rw [hcWeight_false] at h1
  linarith

private lemma hcWeight_pos_iff {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v) (τ : V → Bool) :
    0 < SCProb.hcWeight G lam τ ↔
      IsIndep G (SCProb.occSet τ) ∧ ∀ u ∈ SCProb.occSet τ, 0 < lam u := by
  unfold SCProb.hcWeight
  split_ifs with h
  · constructor
    · intro hpos
      refine ⟨h, fun u hu => ?_⟩
      rcases (hlam u).lt_or_eq with hp | h0
      · exact hp
      · exfalso
        have hz : ∏ v ∈ SCProb.occSet τ, lam v = 0 :=
          Finset.prod_eq_zero hu h0.symm
        linarith
    · intro ⟨_, hpos⟩
      exact Finset.prod_pos hpos
  · simp [h]

private lemma hcWeight_pos_of_subset {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v) {σ τ : V → Bool}
    (hσ : 0 < SCProb.hcWeight G lam σ) (hsub : SCProb.occSet τ ⊆ SCProb.occSet σ) :
    0 < SCProb.hcWeight G lam τ := by
  obtain ⟨hind, hpos⟩ := (hcWeight_pos_iff G hlam σ).1 hσ
  exact (hcWeight_pos_iff G hlam τ).2
    ⟨fun x hx y hy => hind x (hsub hx) y (hsub hy), fun u hu => hpos u (hsub hu)⟩

private lemma hcMu_pos_iff_weight_pos {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v) (τ : V → Bool) :
    0 < SCProb.hcMu G lam τ ↔ 0 < SCProb.hcWeight G lam τ := by
  unfold SCProb.hcMu
  exact div_pos_iff_of_pos_right (sum_hcWeight_pos G hlam)

/-- Express `condE (hcMu G lam)` directly in terms of `hcWeight`. -/
private lemma condE_hcMu_eq_weight {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v)
    (B : Finset V) (f : (V → Bool) → ℝ) (σ : V → Bool) :
    SCCutsPre.condE (SCProb.hcMu G lam) B f σ =
      (∑ τ ∈ fib B σ, SCProb.hcWeight G lam τ * f τ) /
        (∑ τ ∈ fib B σ, SCProb.hcWeight G lam τ) := by
  have hZ : (∑ τ, SCProb.hcWeight G lam τ) ≠ 0 := (sum_hcWeight_pos G hlam).ne'
  unfold SCCutsPre.condE SCProb.hcMu fib
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  have hnum :
      ∑ τ ∈ univ.filter (fun τ => ∀ u ∈ B, τ u = σ u),
          (SCProb.hcWeight G lam τ / ∑ τ', SCProb.hcWeight G lam τ') * f τ =
        (∑ τ ∈ univ.filter (fun τ => ∀ u ∈ B, τ u = σ u),
          SCProb.hcWeight G lam τ * f τ) / ∑ τ', SCProb.hcWeight G lam τ' := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun τ _ => by ring
  have hden :
      ∑ τ ∈ univ.filter (fun τ => ∀ u ∈ B, τ u = σ u),
          SCProb.hcWeight G lam τ / ∑ τ', SCProb.hcWeight G lam τ' =
        (∑ τ ∈ univ.filter (fun τ => ∀ u ∈ B, τ u = σ u),
          SCProb.hcWeight G lam τ) / ∑ τ', SCProb.hcWeight G lam τ' :=
    (Finset.sum_div _ _ _).symm
  rw [hnum, hden, div_div_div_cancel_right₀ hZ]

/-- Pointwise factorization of `hcWeight` across two non-adjacent disjoint regions. -/
private lemma hcWeight_split {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v)
    {S A D : Finset V} (hAD : Disjoint A D) (hS : S = A ∪ D)
    (hno : ∀ u ∈ A, ∀ v ∈ D, ¬ G.Adj u v)
    {σ_base τ : V → Bool}
    (hbase : ∀ u ∈ S, σ_base u = false)
    (hτ : τ ∈ fib (univ \ S) σ_base) :
    SCProb.hcWeight G lam τ * SCProb.hcWeight G lam σ_base =
      SCProb.hcWeight G lam (fun u => if u ∈ A then τ u else σ_base u) *
        SCProb.hcWeight G lam (fun u => if u ∈ D then τ u else σ_base u) := by
  let τ₁ : V → Bool := fun u => if u ∈ A then τ u else σ_base u
  let τ₂ : V → Bool := fun u => if u ∈ D then τ u else σ_base u
  change SCProb.hcWeight G lam τ * SCProb.hcWeight G lam σ_base =
    SCProb.hcWeight G lam τ₁ * SCProb.hcWeight G lam τ₂
  have h0A : Disjoint (SCProb.occSet σ_base) A :=
    Finset.disjoint_left.2 fun u hu hA => by
      have h1 : σ_base u = true := (Finset.mem_filter.1 hu).2
      have h2 : σ_base u = false := hbase u (hS ▸ Finset.mem_union_left D hA)
      rw [h1] at h2; cases h2
  have h0D : Disjoint (SCProb.occSet σ_base) D :=
    Finset.disjoint_left.2 fun u hu hD => by
      have h1 : σ_base u = true := (Finset.mem_filter.1 hu).2
      have h2 : σ_base u = false := hbase u (hS ▸ Finset.mem_union_right A hD)
      rw [h1] at h2; cases h2
  have hocc1 : SCProb.occSet τ₁ = SCProb.occSet σ_base ∪ (SCProb.occSet τ ∩ A) := by
    ext u
    simp only [SCProb.occSet, τ₁, Finset.mem_union, Finset.mem_inter, Finset.mem_filter,
      Finset.mem_univ, true_and]
    by_cases hA : u ∈ A
    · have hf : σ_base u = false := hbase u (hS ▸ Finset.mem_union_left D hA)
      simp [hA, hf]
    · simp [hA]
  have hocc2 : SCProb.occSet τ₂ = SCProb.occSet σ_base ∪ (SCProb.occSet τ ∩ D) := by
    ext u
    simp only [SCProb.occSet, τ₂, Finset.mem_union, Finset.mem_inter, Finset.mem_filter,
      Finset.mem_univ, true_and]
    by_cases hD : u ∈ D
    · have hf : σ_base u = false := hbase u (hS ▸ Finset.mem_union_right A hD)
      simp [hD, hf]
    · simp [hD]
  have hocc : SCProb.occSet τ =
      SCProb.occSet σ_base ∪ (SCProb.occSet τ ∩ A) ∪ (SCProb.occSet τ ∩ D) := by
    ext u
    simp only [SCProb.occSet, Finset.mem_union, Finset.mem_inter, Finset.mem_filter,
      Finset.mem_univ, true_and]
    by_cases hA : u ∈ A
    · have hf : σ_base u = false := hbase u (hS ▸ Finset.mem_union_left D hA)
      have hD : u ∉ D := Finset.disjoint_left.1 hAD hA
      simp [hA, hD, hf]
    · by_cases hD : u ∈ D
      · have hf : σ_base u = false := hbase u (hS ▸ Finset.mem_union_right A hD)
        simp [hA, hD, hf]
      · have huB : u ∈ univ \ S := by simp [hS, hA, hD]
        have heq : τ u = σ_base u := (mem_fib.1 hτ) u huB
        simp [hA, hD, heq]
  have hind_iff :
      IsIndep G (SCProb.occSet τ) ↔
        IsIndep G (SCProb.occSet τ₁) ∧ IsIndep G (SCProb.occSet τ₂) := by
    constructor
    · intro h
      refine ⟨fun x hx y hy => h x ?_ y ?_, fun x hx y hy => h x ?_ y ?_⟩
      · rw [hocc]; exact Finset.mem_union_left _ (hocc1 ▸ hx)
      · rw [hocc]; exact Finset.mem_union_left _ (hocc1 ▸ hy)
      · rw [hocc]; rw [hocc2] at hx
        rcases Finset.mem_union.1 hx with hx | hx
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
        · exact Finset.mem_union_right _ hx
      · rw [hocc]; rw [hocc2] at hy
        rcases Finset.mem_union.1 hy with hy | hy
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hy)
        · exact Finset.mem_union_right _ hy
    · rintro ⟨h1, h2⟩ x hx y hy hxy
      rw [hocc] at hx hy
      rcases Finset.mem_union.1 hx with hx1 | hxD <;>
        rcases Finset.mem_union.1 hy with hy1 | hyD
      · exact h1 x (hocc1.symm ▸ hx1) y (hocc1.symm ▸ hy1) hxy
      · rcases Finset.mem_union.1 hx1 with hx0 | hxA
        · exact h2 x (hocc2.symm ▸ Finset.mem_union_left _ hx0)
            y (hocc2.symm ▸ Finset.mem_union_right _ hyD) hxy
        · exact hno x (Finset.mem_inter.1 hxA).2 y (Finset.mem_inter.1 hyD).2 hxy
      · rcases Finset.mem_union.1 hy1 with hy0 | hyA
        · exact h2 x (hocc2.symm ▸ Finset.mem_union_right _ hxD)
            y (hocc2.symm ▸ Finset.mem_union_left _ hy0) hxy
        · exact hno y (Finset.mem_inter.1 hyA).2 x (Finset.mem_inter.1 hxD).2 hxy.symm
      · exact h2 x (hocc2.symm ▸ Finset.mem_union_right _ hxD)
          y (hocc2.symm ▸ Finset.mem_union_right _ hyD) hxy
  have hsub01 : SCProb.occSet σ_base ⊆ SCProb.occSet τ₁ := by
    rw [hocc1]; exact Finset.subset_union_left
  unfold SCProb.hcWeight
  by_cases hI : IsIndep G (SCProb.occSet τ)
  · obtain ⟨hI1, hI2⟩ := hind_iff.1 hI
    have hI0 : IsIndep G (SCProb.occSet σ_base) :=
      fun x hx y hy => hI1 x (hsub01 hx) y (hsub01 hy)
    rw [if_pos hI, if_pos hI0, if_pos hI1, if_pos hI2]
    have hd01 : Disjoint (SCProb.occSet σ_base) (SCProb.occSet τ ∩ A) :=
      h0A.mono_right Finset.inter_subset_right
    have hd02 : Disjoint (SCProb.occSet σ_base) (SCProb.occSet τ ∩ D) :=
      h0D.mono_right Finset.inter_subset_right
    have hd12 : Disjoint (SCProb.occSet σ_base ∪ (SCProb.occSet τ ∩ A)) (SCProb.occSet τ ∩ D) :=
      Finset.disjoint_union_left.2
        ⟨hd02, hAD.mono Finset.inter_subset_right Finset.inter_subset_right⟩
    rw [hocc, hocc1, hocc2,
      Finset.prod_union hd12, Finset.prod_union hd01, Finset.prod_union hd02]
    ring
  · rw [if_neg hI, zero_mul]
    have hnot : ¬ (IsIndep G (SCProb.occSet τ₁) ∧ IsIndep G (SCProb.occSet τ₂)) :=
      mt hind_iff.2 hI
    by_cases hI1 : IsIndep G (SCProb.occSet τ₁)
    · have hI2 : ¬ IsIndep G (SCProb.occSet τ₂) := fun h => hnot ⟨hI1, h⟩
      rw [if_pos hI1, if_neg hI2, mul_zero]
    · rw [if_neg hI1, zero_mul]

/-- Binary conditional independence of `hcMu` across two non-adjacent disjoint regions. -/
private lemma condE_mul_of_split {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v)
    {S A D : Finset V} (hAD : Disjoint A D) (hS : S = A ∪ D)
    (hno : ∀ u ∈ A, ∀ v ∈ D, ¬ G.Adj u v)
    {σ₀ : V → Bool} (hσ₀ : 0 < SCProb.hcWeight G lam σ₀)
    {f₁ f₂ : (V → Bool) → ℝ}
    (hf₁ : ∀ τ τ', (∀ u ∈ A, τ u = τ' u) → f₁ τ = f₁ τ')
    (hf₂ : ∀ τ τ', (∀ u ∈ D, τ u = τ' u) → f₂ τ = f₂ τ') :
    SCCutsPre.condE (SCProb.hcMu G lam) (univ \ S) (fun τ => f₁ τ * f₂ τ) σ₀ =
      SCCutsPre.condE (SCProb.hcMu G lam) (univ \ S) f₁ σ₀ *
        SCCutsPre.condE (SCProb.hcMu G lam) (univ \ S) f₂ σ₀ := by
  let σ_base : V → Bool := fun u => if u ∈ S then false else σ₀ u
  have hbase : ∀ u ∈ S, σ_base u = false := fun u hu => if_pos hu
  have hfib_eq : fib (univ \ S) σ₀ = fib (univ \ S) σ_base := by
    ext τ; simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
    refine forall_congr' fun u => imp_congr_right fun hu => ?_
    simp [σ_base, hu]
  have hw0_pos : 0 < SCProb.hcWeight G lam σ_base := by
    refine hcWeight_pos_of_subset G hlam hσ₀ ?_
    intro u hu
    simp only [SCProb.occSet, σ_base, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    by_cases huS : u ∈ S
    · simp [huS] at hu
    · simpa [huS] using hu
  have hZ_pos : 0 < ∑ τ ∈ fib (univ \ S) σ_base, SCProb.hcWeight G lam τ := by
    have hmem : σ_base ∈ fib (univ \ S) σ_base := mem_fib.2 fun _ _ => rfl
    exact lt_of_lt_of_le hw0_pos
      (Finset.single_le_sum (fun τ _ => hcWeight_nonneg G hlam τ) hmem)
  -- Sum factorization for any functions `g₁` on `A` and `g₂` on `D`.
  have sum_fac : ∀ (g₁ g₂ : (V → Bool) → ℝ),
      (∀ τ τ', (∀ u ∈ A, τ u = τ' u) → g₁ τ = g₁ τ') →
      (∀ τ τ', (∀ u ∈ D, τ u = τ' u) → g₂ τ = g₂ τ') →
      (∑ τ ∈ fib (univ \ S) σ_base, SCProb.hcWeight G lam τ * (g₁ τ * g₂ τ)) *
          SCProb.hcWeight G lam σ_base =
        (∑ τ₁ ∈ fib (univ \ A) σ_base, SCProb.hcWeight G lam τ₁ * g₁ τ₁) *
          (∑ τ₂ ∈ fib (univ \ D) σ_base, SCProb.hcWeight G lam τ₂ * g₂ τ₂) := by
    intro g₁ g₂ hg₁ hg₂
    rw [Finset.sum_mul]
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_nbij'
      (fun τ => (fun u => if u ∈ A then τ u else σ_base u,
                 fun u => if u ∈ D then τ u else σ_base u))
      (fun p => fun u => if u ∈ A then p.1 u else if u ∈ D then p.2 u else σ_base u)
      ?_ ?_ ?_ ?_ ?_
    · intro τ _
      refine Finset.mem_product.2 ⟨mem_fib.2 fun u hu => ?_, mem_fib.2 fun u hu => ?_⟩
      · have hA : u ∉ A := (Finset.mem_sdiff.1 hu).2; simp [hA]
      · have hD : u ∉ D := (Finset.mem_sdiff.1 hu).2; simp [hD]
    · intro p _
      refine mem_fib.2 fun u hu => ?_
      have huS : u ∉ S := (Finset.mem_sdiff.1 hu).2
      rw [hS, Finset.mem_union, not_or] at huS
      simp [huS.1, huS.2]
    · intro τ hτ
      funext u
      by_cases hA : u ∈ A
      · simp [hA]
      · by_cases hD : u ∈ D
        · simp [hA, hD]
        · have huB : u ∈ univ \ S := by simp [hS, hA, hD]
          simp [hA, hD, (mem_fib.1 hτ u huB).symm]
    · intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hp
      ext u
      · by_cases hA : u ∈ A
        · simp [hA]
        · have huA : u ∈ univ \ A := by simp [hA]
          simp [hA, (mem_fib.1 hp1 u huA).symm]
      · by_cases hD : u ∈ D
        · have hA : u ∉ A := Finset.disjoint_right.1 hAD hD
          simp [hA, hD]
        · have huD : u ∈ univ \ D := by simp [hD]
          simp [hD, (mem_fib.1 hp2 u huD).symm]
    · intro τ hτ
      have hw := hcWeight_split G hlam hAD hS hno hbase hτ
      have h1 : g₁ τ = g₁ (fun u => if u ∈ A then τ u else σ_base u) :=
        hg₁ _ _ fun u hu => by simp [hu]
      have h2 : g₂ τ = g₂ (fun u => if u ∈ D then τ u else σ_base u) :=
        hg₂ _ _ fun u hu => by simp [hu]
      rw [h1, h2]
      calc SCProb.hcWeight G lam τ *
            (g₁ (fun u => if u ∈ A then τ u else σ_base u) *
              g₂ (fun u => if u ∈ D then τ u else σ_base u)) *
            SCProb.hcWeight G lam σ_base
          = (SCProb.hcWeight G lam τ * SCProb.hcWeight G lam σ_base) *
            (g₁ (fun u => if u ∈ A then τ u else σ_base u) *
              g₂ (fun u => if u ∈ D then τ u else σ_base u)) := by ring
        _ = _ := by rw [hw]; ring
  have h12 := sum_fac f₁ f₂ hf₁ hf₂
  have h10 := sum_fac f₁ (fun _ => 1) hf₁ (fun _ _ _ => rfl)
  have h02 := sum_fac (fun _ => 1) f₂ (fun _ _ _ => rfl) hf₂
  have h00 := sum_fac (fun _ => 1) (fun _ => 1) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  simp only [mul_one, one_mul] at h10 h02 h00
  rw [condE_hcMu_eq_weight G hlam, condE_hcMu_eq_weight G hlam, condE_hcMu_eq_weight G hlam,
    hfib_eq]
  set N12 := ∑ τ ∈ fib (univ \ S) σ_base, SCProb.hcWeight G lam τ * (f₁ τ * f₂ τ)
  set N1 := ∑ τ ∈ fib (univ \ S) σ_base, SCProb.hcWeight G lam τ * f₁ τ
  set N2 := ∑ τ ∈ fib (univ \ S) σ_base, SCProb.hcWeight G lam τ * f₂ τ
  set Z := ∑ τ ∈ fib (univ \ S) σ_base, SCProb.hcWeight G lam τ
  set w0 := SCProb.hcWeight G lam σ_base
  have hprod : N12 * Z * w0 ^ 2 = N1 * N2 * w0 ^ 2 := by
    calc N12 * Z * w0 ^ 2
        = (N12 * w0) * (Z * w0) := by ring
      _ = ((∑ τ₁ ∈ fib (univ \ A) σ_base, SCProb.hcWeight G lam τ₁ * f₁ τ₁) *
           (∑ τ₂ ∈ fib (univ \ D) σ_base, SCProb.hcWeight G lam τ₂ * f₂ τ₂)) *
          ((∑ τ₁ ∈ fib (univ \ A) σ_base, SCProb.hcWeight G lam τ₁) *
           (∑ τ₂ ∈ fib (univ \ D) σ_base, SCProb.hcWeight G lam τ₂)) := by rw [h12, h00]
      _ = ((∑ τ₁ ∈ fib (univ \ A) σ_base, SCProb.hcWeight G lam τ₁ * f₁ τ₁) *
           (∑ τ₂ ∈ fib (univ \ D) σ_base, SCProb.hcWeight G lam τ₂)) *
          ((∑ τ₁ ∈ fib (univ \ A) σ_base, SCProb.hcWeight G lam τ₁) *
           (∑ τ₂ ∈ fib (univ \ D) σ_base, SCProb.hcWeight G lam τ₂ * f₂ τ₂)) := by ring
      _ = (N1 * w0) * (N2 * w0) := by rw [← h10, ← h02]
      _ = N1 * N2 * w0 ^ 2 := by ring
  have hw0_sq : w0 ^ 2 ≠ 0 := pow_ne_zero 2 hw0_pos.ne'
  have hNZ : N12 * Z = N1 * N2 := mul_right_cancel₀ hw0_sq hprod
  have hZne : Z ≠ 0 := hZ_pos.ne'
  rw [div_mul_div_comm]
  rw [div_eq_div_iff hZne (mul_ne_zero hZne hZne)]
  calc N12 * (Z * Z) = (N12 * Z) * Z := by ring
    _ = (N1 * N2) * Z := by rw [hNZ]
    _ = N1 * N2 * Z := by ring

/-- Mutual conditional independence of single-site functions in distinct components of `S`. -/
private lemma condE_prod_indep {α : Type*} [DecidableEq α] {lam : V → ℝ}
    (hlam : ∀ v, 0 ≤ lam v) {S : Finset V} (cls : V → α)
    (hno : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → cls u = cls v)
    {σ₀ : V → Bool} (hσ₀ : 0 < SCProb.hcWeight G lam σ₀)
    (g : V → Bool → ℝ) :
    ∀ (T : Finset V), T ⊆ S → (∀ u ∈ T, ∀ v ∈ T, cls u = cls v → u = v) →
      SCCutsPre.condE (SCProb.hcMu G lam) (univ \ S) (fun τ => ∏ y ∈ T, g y (τ y)) σ₀ =
        ∏ y ∈ T, SCCutsPre.condE (SCProb.hcMu G lam) (univ \ S) (fun τ => g y (τ y)) σ₀ := by
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _ _
    rw [condE_hcMu_eq_weight G hlam]
    have hZ_pos : 0 < ∑ τ ∈ fib (univ \ S) σ₀, SCProb.hcWeight G lam τ :=
      lt_of_lt_of_le hσ₀
        (Finset.single_le_sum (fun τ _ => hcWeight_nonneg G hlam τ) (mem_fib.2 fun _ _ => rfl))
    simp [div_self hZ_pos.ne']
  | @insert y T' hy ih =>
    intro hTS hinj
    have hyS : y ∈ S := hTS (Finset.mem_insert_self y T')
    have hT'S : T' ⊆ S := Finset.Subset.trans (Finset.subset_insert y T') hTS
    have hinj' : ∀ u ∈ T', ∀ v ∈ T', cls u = cls v → u = v := fun u hu v hv =>
      hinj u (Finset.mem_insert_of_mem hu) v (Finset.mem_insert_of_mem hv)
    let A := S.filter (fun u => cls u = cls y)
    let D := S.filter (fun u => cls u ≠ cls y)
    have hAD : Disjoint A D := Finset.disjoint_filter.2 fun _ _ h1 h2 => h2 h1
    have hS : S = A ∪ D := by
      ext u; simp only [A, D, Finset.mem_union, Finset.mem_filter]
      by_cases h : cls u = cls y <;> simp [h]
    have hnoAD : ∀ u ∈ A, ∀ v ∈ D, ¬ G.Adj u v := by
      intro u hu v hv huv
      have hu' := Finset.mem_filter.1 hu
      have hv' := Finset.mem_filter.1 hv
      exact hv'.2 ((hno u hu'.1 v hv'.1 huv).symm.trans hu'.2)
    have hf1 : ∀ (τ τ' : V → Bool), (∀ u ∈ A, τ u = τ' u) → g y (τ y) = g y (τ' y) := by
      intro τ τ' h
      have hyA : y ∈ A := Finset.mem_filter.2 ⟨hyS, rfl⟩
      rw [h y hyA]
    have hf2 : ∀ (τ τ' : V → Bool), (∀ u ∈ D, τ u = τ' u) →
        (∏ w ∈ T', g w (τ w)) = ∏ w ∈ T', g w (τ' w) := by
      intro τ τ' h
      refine Finset.prod_congr rfl fun w hw => ?_
      have hwD : w ∈ D := Finset.mem_filter.2 ⟨hT'S hw, fun heq =>
        hy ((hinj w (Finset.mem_insert_of_mem hw) y (Finset.mem_insert_self y T') heq) ▸ hw)⟩
      rw [h w hwD]
    have hsplit := condE_mul_of_split G hlam hAD hS hnoAD hσ₀ hf1 hf2
    simp only [Finset.prod_insert hy]
    rw [hsplit, ih hT'S hinj']

end factor

/-! ## Section 4: `1 - s_{uv} > 0` and the proof of `J3Stmt` -/

section j3

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- For adjacent vertices `u, v`, `1 - s_{uv} > 0` under any hard-core law `hcMu G lam`. -/
private lemma one_sub_sRow_pos {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v) {u v : V} (huv : G.Adj u v) :
    0 < 1 - SCCutsPre.sRow (SCProb.hcMu G lam) u v := by
  set μ := SCProb.hcMu G lam
  obtain ⟨hμ0, hμ1⟩ := SCProb.hcMu_prob G lam hlam
  have hμ0' : ∀ τ, 0 ≤ μ τ := hμ0
  have hμ1' : ∑ τ, μ τ = 1 := hμ1
  have hfalse : 0 < μ (fun _ => false) := by
    rw [hcMu_pos_iff_weight_pos G hlam, hcWeight_false]; exact zero_lt_one
  have h1u : 0 < 1 - SCCutsPre.Ex μ (SCCutsPre.occB u) := by
    have hEq : 1 - SCCutsPre.Ex μ (SCCutsPre.occB u) =
        ∑ τ, μ τ * (1 - SCCutsPre.occB u τ) := by
      unfold SCCutsPre.Ex
      have : ∑ τ, μ τ * (1 - SCCutsPre.occB u τ) =
          (∑ τ, μ τ) - ∑ τ, μ τ * SCCutsPre.occB u τ := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun τ _ => by ring
      rw [this, hμ1']
    rw [hEq]
    have hterm : ∀ τ ∈ (univ : Finset (V → Bool)), 0 ≤ μ τ * (1 - SCCutsPre.occB u τ) :=
      fun τ _ => mul_nonneg (hμ0' τ) (by unfold SCCutsPre.occB; split_ifs <;> norm_num)
    have hle := Finset.single_le_sum hterm (Finset.mem_univ (fun _ : V => false))
    have hval : μ (fun _ => false) * (1 - SCCutsPre.occB u (fun _ => false)) =
        μ (fun _ => false) := by simp [SCCutsPre.occB]
    rw [hval] at hle
    linarith
  have h1uv : 0 < 1 - SCCutsPre.Ex μ (SCCutsPre.occB u) - SCCutsPre.Ex μ (SCCutsPre.occB v) := by
    have hEq : 1 - SCCutsPre.Ex μ (SCCutsPre.occB u) - SCCutsPre.Ex μ (SCCutsPre.occB v) =
        ∑ τ, μ τ * (1 - SCCutsPre.occB u τ - SCCutsPre.occB v τ) := by
      unfold SCCutsPre.Ex
      have : ∑ τ, μ τ * (1 - SCCutsPre.occB u τ - SCCutsPre.occB v τ) =
          (∑ τ, μ τ) - (∑ τ, μ τ * SCCutsPre.occB u τ) - (∑ τ, μ τ * SCCutsPre.occB v τ) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun τ _ => by ring
      rw [this, hμ1']
    rw [hEq]
    have hterm : ∀ τ ∈ (univ : Finset (V → Bool)),
        0 ≤ μ τ * (1 - SCCutsPre.occB u τ - SCCutsPre.occB v τ) := by
      intro τ _
      rcases (hμ0' τ).lt_or_eq with hp | h0
      · have hw := (hcMu_pos_iff_weight_pos G hlam τ).1 hp
        have hind := ((hcWeight_pos_iff G hlam τ).1 hw).1
        refine mul_nonneg hp.le ?_
        unfold SCCutsPre.occB
        cases hu : τ u <;> cases hv : τ v <;> simp
        exfalso
        exact hind u (Finset.mem_filter.2 ⟨Finset.mem_univ _, hu⟩)
          v (Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩) huv
      · rw [← h0, zero_mul]
    have hle := Finset.single_le_sum hterm (Finset.mem_univ (fun _ : V => false))
    have hval : μ (fun _ => false) *
        (1 - SCCutsPre.occB u (fun _ => false) - SCCutsPre.occB v (fun _ => false)) =
        μ (fun _ => false) := by simp [SCCutsPre.occB]
    rw [hval] at hle
    linarith
  unfold SCCutsPre.sRow
  rw [one_sub_div h1u.ne']
  exact div_pos h1uv h1u

/-- Linearity of `condE`: `condE μ B (fun τ => c * f τ + g τ) σ = c * condE μ B f σ + condE μ B g σ`. -/
private lemma condE_add_mul (μ : (V → Bool) → ℝ) (B : Finset V) (c : ℝ)
    (f g : (V → Bool) → ℝ) (σ : V → Bool) :
    SCCutsPre.condE μ B (fun τ => c * f τ + g τ) σ =
      c * SCCutsPre.condE μ B f σ + SCCutsPre.condE μ B g σ := by
  unfold SCCutsPre.condE
  rw [mul_div_assoc', ← add_div]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun τ _ => ?_
  split_ifs <;> ring

private lemma condE_sub (μ : (V → Bool) → ℝ) (B : Finset V) (f g : (V → Bool) → ℝ) (σ : V → Bool) :
    SCCutsPre.condE μ B (fun τ => f τ - g τ) σ =
      SCCutsPre.condE μ B f σ - SCCutsPre.condE μ B g σ := by
  unfold SCCutsPre.condE
  rw [← sub_div]
  congr 1
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun τ _ => ?_
  split_ifs <;> ring

private lemma condE_const_mul (μ : (V → Bool) → ℝ) (B : Finset V) (c : ℝ)
    (f : (V → Bool) → ℝ) (σ : V → Bool) :
    SCCutsPre.condE μ B (fun τ => c * f τ) σ = c * SCCutsPre.condE μ B f σ := by
  unfold SCCutsPre.condE
  rw [mul_div_assoc']
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  split_ifs <;> ring

private lemma condE_const {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v) (B : Finset V)
    {σ : V → Bool} (hσ : 0 < SCProb.hcWeight G lam σ) (c : ℝ) :
    SCCutsPre.condE (SCProb.hcMu G lam) B (fun _ => c) σ = c := by
  rw [condE_hcMu_eq_weight G hlam, ← Finset.sum_mul]
  have hZ : 0 < ∑ τ ∈ fib B σ, SCProb.hcWeight G lam τ :=
    lt_of_lt_of_le hσ
      (Finset.single_le_sum (fun τ _ => hcWeight_nonneg G hlam τ) (mem_fib.2 fun _ _ => rfl))
  rw [mul_div_cancel_left₀ c hZ.ne']

/-- Updating `τ` at `z` from `false` to `true` multiplies `hcWeight` by `lam z * ∏_{y∼z} (1 - σ_y)`. -/
private lemma hcWeight_update_true_of_false {lam : V → ℝ} (z : V) {τ : V → Bool}
    (hz : τ z = false) :
    SCProb.hcWeight G lam (Function.update τ z true) =
      lam z * SCProb.hcWeight G lam τ *
        ∏ y ∈ G.neighborFinset z, (1 - SCCutsPre.occB y τ) := by
  have hocc : SCProb.occSet (Function.update τ z true) = insert z (SCProb.occSet τ) := by
    ext u
    by_cases h : u = z
    · subst h; simp [SCProb.occSet]
    · simp [SCProb.occSet, Function.update_apply, h]
  have hznot : z ∉ SCProb.occSet τ := by simp [SCProb.occSet, hz]
  have hprod_ind :
      ∏ y ∈ G.neighborFinset z, (1 - SCCutsPre.occB y τ) =
        if ∀ y ∈ SCProb.occSet τ, ¬ G.Adj z y then 1 else 0 := by
    split_ifs with h
    · refine Finset.prod_eq_one fun y hy => ?_
      have hadj : G.Adj z y := (SimpleGraph.mem_neighborFinset G z y).1 hy
      have hyf : τ y = false := by
        cases hty : τ y with
        | false => rfl
        | true =>
          exfalso
          exact h y (Finset.mem_filter.2 ⟨Finset.mem_univ _, hty⟩) hadj
      simp [SCCutsPre.occB, hyf]
    · push Not at h
      obtain ⟨y, hyocc, hadj⟩ := h
      have hyt : τ y = true := (Finset.mem_filter.1 hyocc).2
      refine Finset.prod_eq_zero ((SimpleGraph.mem_neighborFinset G z y).2 hadj) ?_
      simp [SCCutsPre.occB, hyt]
  have hind_ins :
      IsIndep G (insert z (SCProb.occSet τ)) ↔
        IsIndep G (SCProb.occSet τ) ∧ ∀ y ∈ SCProb.occSet τ, ¬ G.Adj z y := by
    constructor
    · intro h
      exact ⟨fun x hx y hy => h x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy),
        fun y hy => h z (Finset.mem_insert_self z _) y (Finset.mem_insert_of_mem hy)⟩
    · rintro ⟨hI, hnb⟩ x hx y hy hxy
      rcases Finset.mem_insert.1 hx with rfl | hx' <;>
        rcases Finset.mem_insert.1 hy with rfl | hy'
      · exact G.irrefl hxy
      · exact hnb y hy' hxy
      · exact hnb x hx' hxy.symm
      · exact hI x hx' y hy' hxy
  rw [hprod_ind]
  unfold SCProb.hcWeight
  rw [hocc]
  by_cases hI : IsIndep G (SCProb.occSet τ)
  · by_cases hnb : ∀ y ∈ SCProb.occSet τ, ¬ G.Adj z y
    · rw [if_pos (hind_ins.2 ⟨hI, hnb⟩), if_pos hI, if_pos hnb, Finset.prod_insert hznot, mul_one]
    · rw [if_neg (fun h => hnb (hind_ins.1 h).2), if_pos hI, if_neg hnb, mul_zero]
  · rw [if_neg (fun h => hI (hind_ins.1 h).1), if_neg hI, mul_zero, zero_mul]

end j3

/-- **[J3]** (batches.md:48–52): exact recursion on a tree region. -/
theorem j3_proof {d : ℕ} (hd : 2 ≤ d) : J3Stmt d := by
  intro lamLo V _ _ G _ hdeg lam hlam I r a z hT hz haz hnb σ hσ
  set μ := SCProb.hcMu G lam
  have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hWσ : 0 < SCProb.hcWeight G lam σ := (hcMu_pos_iff_weight_pos G hlam σ).1 hσ
  let σ₀ : V → Bool := Function.update σ z false
  have hWσ₀ : 0 < SCProb.hcWeight G lam σ₀ := by
    refine hcWeight_pos_of_subset G hlam hWσ ?_
    intro u hu
    simp only [SCProb.occSet, σ₀, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    by_cases h : u = z
    · subst h; simp at hu
    · simpa [Function.update_apply, h] using hu
  have hB_eq : univ \ (I.erase z) = insert z (univ \ I) := by
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_erase,
      Finset.mem_insert, not_and]
    tauto
  have hσ₀_agree : ∀ u ∈ univ \ I, σ₀ u = σ u := by
    intro u hu
    have huz : u ≠ z := fun e => (Finset.mem_sdiff.1 hu).2 (e ▸ hz)
    simp [σ₀, huz]
  set F : Finset (V → Bool) := fib (univ \ I) σ
  set F₀ : Finset (V → Bool) := fib (insert z (univ \ I)) σ₀
  set F₁ : Finset (V → Bool) := F.filter (fun τ => τ z = true)
  have hF₀_eq : F₀ = F.filter (fun τ => τ z = false) := by
    ext τ
    simp only [F₀, F, fib, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h
      refine ⟨fun u hu => ?_, by simpa [σ₀] using h z (Or.inl rfl)⟩
      rw [h u (Or.inr hu), hσ₀_agree u hu]
    · rintro ⟨hF, hzτ⟩ u (rfl | hu)
      · simp [σ₀, hzτ]
      · rw [hF u hu, hσ₀_agree u hu]
  have hF_disj : Disjoint F₀ F₁ := by
    rw [hF₀_eq]
    exact Finset.disjoint_filter.2 fun τ _ h0 h1 => by rw [h0] at h1; cases h1
  have hF_union : F = F₀ ∪ F₁ := by
    rw [hF₀_eq]
    ext τ
    simp only [F₁, Finset.mem_union, Finset.mem_filter]
    cases τ z <;> simp
  set W₀ : ℝ := ∑ τ ∈ F₀, SCProb.hcWeight G lam τ
  set W₁ : ℝ := ∑ τ ∈ F₁, SCProb.hcWeight G lam τ
  set ZF : ℝ := ∑ τ ∈ F, SCProb.hcWeight G lam τ
  have hZF_eq : ZF = W₀ + W₁ := by
    change ∑ τ ∈ F, SCProb.hcWeight G lam τ = _
    rw [hF_union, Finset.sum_union hF_disj]
  have hW₀_pos : 0 < W₀ :=
    lt_of_lt_of_le hWσ₀
      (Finset.single_le_sum (fun τ _ => hcWeight_nonneg G hlam τ) (mem_fib.2 fun _ _ => rfl))
  have hW₁_nn : 0 ≤ W₁ := Finset.sum_nonneg fun τ _ => hcWeight_nonneg G hlam τ
  have hZF_pos : 0 < ZF := by linarith
  set ξ : ℝ := W₀ / ZF
  -- `piB` of `1 - σ_z` and `σ_z`
  have hpi_z : piB μ I (SCCutsPre.occB z) σ = W₁ / ZF := by
    unfold piB
    rw [condE_hcMu_eq_weight G hlam]
    change (∑ τ ∈ F, SCProb.hcWeight G lam τ * SCCutsPre.occB z τ) / ZF = W₁ / ZF
    congr 1
    rw [hF_union, Finset.sum_union hF_disj]
    have h0 : ∑ τ ∈ F₀, SCProb.hcWeight G lam τ * SCCutsPre.occB z τ = 0 := by
      refine Finset.sum_eq_zero fun τ hτ => ?_
      rw [hF₀_eq] at hτ
      simp [SCCutsPre.occB, (Finset.mem_filter.1 hτ).2]
    have h1 : ∑ τ ∈ F₁, SCProb.hcWeight G lam τ * SCCutsPre.occB z τ = W₁ := by
      refine Finset.sum_congr rfl fun τ hτ => ?_
      simp [SCCutsPre.occB, (Finset.mem_filter.1 hτ).2]
    rw [h0, h1, zero_add]
  have hpi_one_sub_z : piB μ I (fun τ => 1 - SCCutsPre.occB z τ) σ = ξ := by
    unfold piB
    rw [condE_sub, condE_const G hlam (univ \ I) hWσ 1]
    change 1 - piB μ I (SCCutsPre.occB z) σ = W₀ / ZF
    rw [hpi_z, hZF_eq]
    field_simp [hZF_pos.ne']
    ring
  -- For every neighbour `u` of `z`, `piB (occB u) = ξ * pst z u`.
  have hpi_nb : ∀ u : V, G.Adj z u →
      piB μ I (SCCutsPre.occB u) σ = ξ * pst μ I z u σ := by
    intro u hzu
    unfold piB pst
    rw [condE_hcMu_eq_weight G hlam, condE_hcMu_eq_weight G hlam]
    change (∑ τ ∈ F, SCProb.hcWeight G lam τ * SCCutsPre.occB u τ) / ZF =
      (W₀ / ZF) * ((∑ τ ∈ F₀, SCProb.hcWeight G lam τ * SCCutsPre.occB u τ) / W₀)
    have hF1_zero : ∑ τ ∈ F₁, SCProb.hcWeight G lam τ * SCCutsPre.occB u τ = 0 := by
      refine Finset.sum_eq_zero fun τ hτ => ?_
      have hzt : τ z = true := (Finset.mem_filter.1 hτ).2
      rcases (hcWeight_nonneg G hlam τ).lt_or_eq with hp | h0
      · have hind := ((hcWeight_pos_iff G hlam τ).1 hp).1
        have huf : τ u = false := by
          cases htu : τ u with
          | false => rfl
          | true =>
            exfalso
            exact hind z (Finset.mem_filter.2 ⟨Finset.mem_univ _, hzt⟩)
              u (Finset.mem_filter.2 ⟨Finset.mem_univ _, htu⟩) hzu
        simp [SCCutsPre.occB, huf]
      · rw [← h0, zero_mul]
    rw [hF_union, Finset.sum_union hF_disj, hF1_zero, add_zero]
    field_simp [hW₀_pos.ne', hZF_pos.ne']
  -- Express `piB (1 - σ_a - σ_z)`, `piB Y_{zv}`, `piB Y_{az}` via `ξ` and `pst`.
  have hpi_vac_az :
      piB μ I (fun τ => 1 - SCCutsPre.occB a τ - SCCutsPre.occB z τ) σ =
        ξ * (1 - pst μ I z a σ) := by
    unfold piB
    rw [condE_sub, condE_sub, condE_const G hlam (univ \ I) hWσ 1]
    change 1 - piB μ I (SCCutsPre.occB a) σ - piB μ I (SCCutsPre.occB z) σ = _
    rw [hpi_nb a haz.symm, hpi_z]
    have h1 : 1 - W₁ / ZF = ξ := by
      change 1 - W₁ / ZF = W₀ / ZF
      rw [hZF_eq]; field_simp [hZF_pos.ne']; ring
    linarith
  have hpi_Yzv : ∀ v ∈ kidsF G a z,
      piB μ I (SCCutsPre.Yrow μ z v) σ =
        ξ * (SCCutsPre.sRow μ z v - pst μ I z v σ) := by
    intro v hv
    have hzv : G.Adj z v :=
      (SimpleGraph.mem_neighborFinset G z v).1 (Finset.mem_erase.1 hv).2
    unfold SCCutsPre.Yrow piB
    rw [condE_sub, condE_const_mul]
    change SCCutsPre.sRow μ z v * piB μ I (fun τ => 1 - SCCutsPre.occB z τ) σ -
      piB μ I (SCCutsPre.occB v) σ = _
    rw [hpi_one_sub_z, hpi_nb v hzv]
    ring
  have hpi_Yaz :
      piB μ I (SCCutsPre.Yrow μ a z) σ =
        SCCutsPre.sRow μ a z * (ξ * (1 - pst μ I z a σ)) -
          (1 - SCCutsPre.sRow μ a z) * (W₁ / ZF) := by
    have hpt : SCCutsPre.Yrow μ a z = fun τ =>
        SCCutsPre.sRow μ a z * (1 - SCCutsPre.occB a τ - SCCutsPre.occB z τ) -
          (1 - SCCutsPre.sRow μ a z) * SCCutsPre.occB z τ := by
      funext τ; unfold SCCutsPre.Yrow; ring
    rw [hpt]
    unfold piB
    rw [condE_sub, condE_const_mul, condE_const_mul]
    change SCCutsPre.sRow μ a z *
        piB μ I (fun τ => 1 - SCCutsPre.occB a τ - SCCutsPre.occB z τ) σ -
      (1 - SCCutsPre.sRow μ a z) * piB μ I (SCCutsPre.occB z) σ = _
    rw [hpi_vac_az, hpi_z]
  -- Posterior odds: `W₁ / W₀ = lam z * (1 - p_a^*) * ∏_{w ∈ kidsF} (1 - p_w^*)`.
  have hW1_eq :
      W₁ = lam z * ∑ τ₀ ∈ F₀, SCProb.hcWeight G lam τ₀ *
        ∏ y ∈ G.neighborFinset z, (1 - SCCutsPre.occB y τ₀) := by
    rw [Finset.mul_sum]
    change ∑ τ ∈ F₁, SCProb.hcWeight G lam τ = _
    refine Finset.sum_nbij' (fun τ => Function.update τ z false)
      (fun τ₀ => Function.update τ₀ z true) ?_ ?_ ?_ ?_ ?_
    · intro τ hτ
      rw [hF₀_eq, Finset.mem_filter]
      have hτF : τ ∈ F := (Finset.mem_filter.1 hτ).1
      refine ⟨mem_fib.2 fun u hu => ?_, by simp⟩
      have huz : u ≠ z := fun e => (Finset.mem_sdiff.1 hu).2 (e ▸ hz)
      simp [huz, mem_fib.1 hτF u hu]
    · intro τ₀ hτ₀
      rw [hF₀_eq, Finset.mem_filter] at hτ₀
      refine Finset.mem_filter.2 ⟨mem_fib.2 fun u hu => ?_, by simp⟩
      have huz : u ≠ z := fun e => (Finset.mem_sdiff.1 hu).2 (e ▸ hz)
      simp [huz, mem_fib.1 hτ₀.1 u hu]
    · intro τ hτ
      have hzt : τ z = true := (Finset.mem_filter.1 hτ).2
      funext u
      by_cases h : u = z
      · subst h; simp [hzt]
      · simp [h]
    · intro τ₀ hτ₀
      rw [hF₀_eq, Finset.mem_filter] at hτ₀
      funext u
      by_cases h : u = z
      · subst h; simp [hτ₀.2]
      · simp [h]
    · intro τ hτ
      have hzt : τ z = true := (Finset.mem_filter.1 hτ).2
      let τ₀ := Function.update τ z false
      have hupd : Function.update τ₀ z true = τ := by
        funext u
        by_cases h : u = z
        · subst h; simp [τ₀, hzt]
        · simp [τ₀, h]
      have hcalc := hcWeight_update_true_of_false G (lam := lam) z (τ := τ₀) (by simp [τ₀])
      rw [hupd] at hcalc
      rw [hcalc]; ring
  have hcond_nb_prod :
      SCCutsPre.condE μ (insert z (univ \ I))
        (fun τ => ∏ y ∈ G.neighborFinset z, (1 - SCCutsPre.occB y τ)) σ₀ =
      (1 - pst μ I z a σ) * ∏ w ∈ kidsF G a z, (1 - pst μ I z w σ) := by
    have hnb_ins : G.neighborFinset z = insert a (kidsF G a z) := by
      unfold kidsF
      exact (Finset.insert_erase ((SimpleGraph.mem_neighborFinset G z a).2 haz.symm)).symm
    have ha_not_kids : a ∉ kidsF G a z := Finset.notMem_erase a _
    have hcond_one_sub : ∀ u : V,
        SCCutsPre.condE μ (insert z (univ \ I)) (fun τ => 1 - SCCutsPre.occB u τ) σ₀ =
          1 - pst μ I z u σ := by
      intro u
      rw [condE_sub, condE_const G hlam (insert z (univ \ I)) hWσ₀ 1]
      rfl
    have hno_cls : ∀ u ∈ I.erase z, ∀ v ∈ I.erase z, G.Adj u v →
        bcls G hT z u = bcls G hT z v :=
      fun u hu v hv huv => bcls_eq_of_adj G hT hz hu hv huv
    by_cases haI : a ∈ I
    · have hsub : G.neighborFinset z ⊆ I.erase z := by
        intro y hy
        have hzy : G.Adj z y := (SimpleGraph.mem_neighborFinset G z y).1 hy
        refine Finset.mem_erase.2 ⟨hzy.ne.symm, ?_⟩
        rcases hnb y hzy with rfl | hyI
        · exact haI
        · exact hyI
      have hinj : ∀ u ∈ G.neighborFinset z, ∀ v ∈ G.neighborFinset z,
          bcls G hT z u = bcls G hT z v → u = v := fun u hu v hv =>
        bcls_inj_on_neighbors G hT hz (Finset.mem_erase.1 (hsub hu)).2
          (Finset.mem_erase.1 (hsub hv)).2
          ((SimpleGraph.mem_neighborFinset G z u).1 hu)
          ((SimpleGraph.mem_neighborFinset G z v).1 hv)
      have hind := condE_prod_indep G hlam (bcls G hT z) hno_cls hWσ₀
        (fun y b => 1 - if b then (1 : ℝ) else 0) (G.neighborFinset z) hsub hinj
      rw [hB_eq] at hind
      change SCCutsPre.condE μ (insert z (univ \ I))
          (fun τ => ∏ y ∈ G.neighborFinset z, (1 - SCCutsPre.occB y τ)) σ₀ =
        ∏ y ∈ G.neighborFinset z,
          SCCutsPre.condE μ (insert z (univ \ I)) (fun τ => 1 - SCCutsPre.occB y τ) σ₀ at hind
      rw [hind, hnb_ins, Finset.prod_insert ha_not_kids, hcond_one_sub]
      congr 1
      exact Finset.prod_congr rfl fun w _ => hcond_one_sub w
    · have haB : a ∈ insert z (univ \ I) :=
        Finset.mem_insert_of_mem (Finset.mem_sdiff.2 ⟨Finset.mem_univ a, haI⟩)
      have hpa_const : pst μ I z a σ = SCCutsPre.occB a σ₀ := by
        unfold pst
        rw [condE_hcMu_eq_weight G hlam]
        have hcongr : ∑ τ ∈ F₀, SCProb.hcWeight G lam τ * SCCutsPre.occB a τ =
            (∑ τ ∈ F₀, SCProb.hcWeight G lam τ) * SCCutsPre.occB a σ₀ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun τ hτ => ?_
          simp only [SCCutsPre.occB, (mem_fib.1 hτ) a haB]
        change (∑ τ ∈ F₀, SCProb.hcWeight G lam τ * SCCutsPre.occB a τ) / W₀ = _
        rw [hcongr]
        exact mul_div_cancel_left₀ _ hW₀_pos.ne'
      have hpull :
          SCCutsPre.condE μ (insert z (univ \ I))
            (fun τ => ∏ y ∈ G.neighborFinset z, (1 - SCCutsPre.occB y τ)) σ₀ =
          (1 - SCCutsPre.occB a σ₀) *
            SCCutsPre.condE μ (insert z (univ \ I))
              (fun τ => ∏ w ∈ kidsF G a z, (1 - SCCutsPre.occB w τ)) σ₀ := by
        rw [condE_hcMu_eq_weight G hlam, condE_hcMu_eq_weight G hlam]
        rw [mul_div_assoc']
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun τ hτ => ?_
        rw [hnb_ins, Finset.prod_insert ha_not_kids]
        have hτa : τ a = σ₀ a := (mem_fib.1 hτ) a haB
        simp only [SCCutsPre.occB, hτa]
        ring
      have hsub : kidsF G a z ⊆ I.erase z := by
        intro w hw
        have hwa : w ≠ a := (Finset.mem_erase.1 hw).1
        have hzw : G.Adj z w :=
          (SimpleGraph.mem_neighborFinset G z w).1 (Finset.mem_erase.1 hw).2
        refine Finset.mem_erase.2 ⟨hzw.ne.symm, ?_⟩
        rcases hnb w hzw with rfl | hwI
        · exact absurd rfl hwa
        · exact hwI
      have hinj : ∀ u ∈ kidsF G a z, ∀ v ∈ kidsF G a z,
          bcls G hT z u = bcls G hT z v → u = v := fun u hu v hv =>
        bcls_inj_on_neighbors G hT hz (Finset.mem_erase.1 (hsub hu)).2
          (Finset.mem_erase.1 (hsub hv)).2
          ((SimpleGraph.mem_neighborFinset G z u).1 (Finset.mem_erase.1 hu).2)
          ((SimpleGraph.mem_neighborFinset G z v).1 (Finset.mem_erase.1 hv).2)
      rw [hpull, ← hpa_const]
      have hind := condE_prod_indep G hlam (bcls G hT z) hno_cls hWσ₀
        (fun y b => 1 - if b then (1 : ℝ) else 0) (kidsF G a z) hsub hinj
      rw [hB_eq] at hind
      change SCCutsPre.condE μ (insert z (univ \ I))
          (fun τ => ∏ w ∈ kidsF G a z, (1 - SCCutsPre.occB w τ)) σ₀ =
        ∏ w ∈ kidsF G a z,
          SCCutsPre.condE μ (insert z (univ \ I)) (fun τ => 1 - SCCutsPre.occB w τ) σ₀ at hind
      rw [hind]
      congr 1
      exact Finset.prod_congr rfl fun w _ => hcond_one_sub w
  have hodds :
      W₁ / ZF = ξ * lam z * (1 - pst μ I z a σ) *
        ∏ w ∈ kidsF G a z, (1 - pst μ I z w σ) := by
    have hW1_div : W₁ / W₀ = lam z * (1 - pst μ I z a σ) *
        ∏ w ∈ kidsF G a z, (1 - pst μ I z w σ) := by
      rw [hW1_eq, mul_div_assoc]
      have hcond_eq : (∑ τ₀ ∈ F₀, SCProb.hcWeight G lam τ₀ *
            ∏ y ∈ G.neighborFinset z, (1 - SCCutsPre.occB y τ₀)) / W₀ =
          SCCutsPre.condE μ (insert z (univ \ I))
            (fun τ => ∏ y ∈ G.neighborFinset z, (1 - SCCutsPre.occB y τ)) σ₀ :=
        (condE_hcMu_eq_weight G hlam (insert z (univ \ I)) _ σ₀).symm
      rw [hcond_eq, hcond_nb_prod]
      ring
    have hmul : W₁ / ZF = ξ * (W₁ / W₀) := by
      change W₁ / ZF = (W₀ / ZF) * (W₁ / W₀)
      field_simp [hW₀_pos.ne', hZF_pos.ne']
    rw [hmul, hW1_div]
    ring
  -- Interpolating product rewrite and FTC assembly.
  let c : V → ℝ := fun w =>
    (SCCutsPre.sRow μ z w - pst μ I z w σ) / (1 - SCCutsPre.sRow μ z w)
  have hq_pos : ∀ w ∈ kidsF G a z, 0 < 1 - SCCutsPre.sRow μ z w := fun w hw =>
    one_sub_sRow_pos G hlam ((SimpleGraph.mem_neighborFinset G z w).1 (Finset.mem_erase.1 hw).2)
  have hprod_pst :
      ∏ w ∈ kidsF G a z, (1 - pst μ I z w σ) =
        (∏ w ∈ kidsF G a z, (1 - SCCutsPre.sRow μ z w)) *
          ∏ w ∈ kidsF G a z, (1 + c w) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w hw => ?_
    have hqne : 1 - SCCutsPre.sRow μ z w ≠ 0 := (hq_pos w hw).ne'
    dsimp only [c]
    field_simp [hqne]
    ring
  have hsum_step :
      ∑ v ∈ kidsF G a z, (d : ℝ)⁻¹ * dAStep G d lam I a z v σ *
          piB μ I (SCCutsPre.Yrow μ z v) σ =
        ξ * mStep G lam a z * (1 - pst μ I z a σ) *
          ((∏ w ∈ kidsF G a z, (1 + c w)) - 1) := by
    rw [prod_one_add_sub_one (kidsF G a z) c, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [hpi_Yzv v hv]
    unfold dAStep
    have hinvd : (d : ℝ)⁻¹ * (d : ℝ) = 1 := inv_mul_cancel₀ hd_ne
    change (d : ℝ)⁻¹ * ((d : ℝ) * (mStep G lam a z * (1 - pst μ I z a σ) /
        (1 - SCCutsPre.sRow μ z v) *
        ∫ t in (0 : ℝ)..1, ∏ w ∈ (kidsF G a z).erase v, (1 + t * c w))) *
        (ξ * (SCCutsPre.sRow μ z v - pst μ I z v σ)) =
      ξ * mStep G lam a z * (1 - pst μ I z a σ) *
        (c v * ∫ t in (0 : ℝ)..1, ∏ w ∈ (kidsF G a z).erase v, (1 + t * c w))
    rw [← mul_assoc (d : ℝ)⁻¹, hinvd, one_mul]
    dsimp only [c]
    ring
  -- Final equality
  rw [hpi_Yaz, hsum_step, hpi_vac_az, hodds, hprod_pst]
  unfold eStep mStep
  ring

end CritFPTAS.SCBatches.N

#print axioms CritFPTAS.SCBatches.N.j3_proof
