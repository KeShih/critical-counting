import CritFPTAS.SCPositiveSplit
import CritFPTAS.SCPositiveN_nlcore

/-!
# SC-POSITIVE node `[NL-LATE]` from `[UNROLL]` and `[LATE-KER]` (sorry-free)

Design report: `formalization/reports/SCPOSITIVE-design.md` §14 (node table, hint "NL-LATE") and §16
(round-1 prover result). Proves
`nl_late_proof {d} (hd : 2 ≤ d) (h_unroll : PosUnrollStmt d) (h_late_ker : PosLateKerStmt d) :
PosNLLateStmt d` (frozen statement `SCPositiveStmts.lean:454`; the two hypotheses are the frozen
`may_assume` statements `SCPositiveSplit.lean:175` and `:187`, taken verbatim as `h : XStmt d`).
AI work, not human-reviewed.

Source (positive.md §5): "For `t≥1`, unroll the extension tree at zero discount as in §2, keeping
the predecessor in the first step. … The survival probability is `exp(−tΣ_{y∈π}ρ_y)`. …
`Σ_xρ_xEa_t(x)² ≤ CΣ_y(Sρ)(y)h_y(Sh)(y) ≤ Ct^{-2}Σ_{ρ_y>0}h_y²/ρ_y`."

Proof (fixed `t > 0`, then the time integral).
1. `nl_late_aBound_sq`: `aBound² ≤ 2h_x² + 2(d+1)Σ_{y∈J,y∼x}extDart_{subG G J}(x→y)²`
   (Cauchy–Schwarz, `sq_sum_le_card_mul_sum_sq`, `#{y∈J, y∼x} ≤ deg x ≤ d+1`); `h_unroll` on
   `subG G J` (degree `≤ d+1`, `nl_late_subG_degree`) at `τ = 0`, `b = h`; `nl_late_prepend`:
   prepending `x` (`x ∉ π`) injects the simple paths `y → w` of `subG G J` avoiding `x` into the
   simple paths `x → w` of `G` inside `J` (`Walk.cons`, `Walk.mapLe`), at the price `d`;
   `nl_late_hsq_le`: `h_x²` is the trivial-path term. So `aBound² ≤ K·PS(J,x)`,
   `K = 2 + 2(d+1)C_U d`, `PS(J,x) = Σ_w Σ_{π:x→w simple, π⊆J} d^{-|π|}h_wΣ_{z∈π}h_z`.
2. `nl_late_reveal_sup` (product formula, `Fintype.prod_add`):
   `Σ_{J⊇A} revealP ρ t J = Π_{z∈A}e^{−ρ_z t}`; hence (`nl_late_reveal_PS`)
   `E[1{x∈J_t}PS(J_t,x)] ≤ Σ_w Σ_π T(π)e^{−tΣ_πρ}`.
3. `nl_late_split`: for a visit `z ∈ π`, `π = (prefix x→z)(suffix z→w)` (`Walk.takeUntil`,
   `Walk.dropUntil`, `Walk.take_spec`); `tΣ_πρ ≥ (t/2)Σ_{prefix}ρ + (t/2)Σ_{suffix}ρ` (the join is
   counted twice, `ρ_z ≤ Σ_{prefix}ρ`); `π ↦ (prefix reversed, suffix)` is injective, so
   `Σ_{π∋z} d^{-|π|}e^{−tΣ_πρ} ≤ S(z,x)S(z,w)`, `S = greenTau (tρ/2)` (intersections allowed).
   `nl_late_pair` sums over the visits: `Σ_π T(π)e^{−tΣ_πρ} ≤ Σ_z h_zh_wS(z,x)S(z,w)`.
4. `Σ_xρ_x(…) = Σ_z h_z(Sρ)(z)(Sh)(z) ≤ (C_L/t)Σ_z h_z(Sh)(z) ≤ (C_L/t)²Σ_{ρ>0}h²/ρ`
   (`h_late_ker` (a), (b)).
5. `∫_{(1,∞)} t^{-2} dt = 1` (`integral_Ioi_rpow_of_lt`, `integrableOn_Ioi_rpow_of_lt`,
   `ofReal_integral_eq_lintegral_ofReal`, `setLIntegral_mono'`, `lintegral_const_mul'`).
   Constant: `C = (2 + 2(d+1)C_U d)·C_L²`.

Remaining hypotheses: exactly the two frozen `may_assume` statements `PosUnrollStmt d`,
`PosLateKerStmt d`, and `hd : 2 ≤ d` (convention §14; only `1 ≤ d` is used, for `d·d^{-1} = 1`).

Reused: `revealP_nonneg` (`SCPositiveN_nlcore`); Mathlib `Fintype.prod_add`, `Fintype.prod_ite_mem`,
`Fintype.sum_ite_mem`, `Fintype.sum_prod_type'`, `Finset.sum_mul_sum`, `Finset.sum_sigma'`,
`Finset.sum_image`, `Finset.sum_attach`, `Finset.sum_le_sum_of_subset_of_nonneg`,
`Finset.single_le_sum`, `sq_sum_le_card_mul_sum_sq`, `List.sum_toFinset`, `List.single_le_sum`,
`SimpleGraph.Walk.{take_spec, takeUntil, dropUntil, IsPath.takeUntil, IsPath.dropUntil,
reverse_reverse, length_reverse, support_reverse, support_append, length_append, cons_tail_support,
end_mem_support, cons_isPath_iff, isPath_mapLe, support_mapLe_eq_support, length_mapLe,
map_injective_of_injective, IsPath.support_nodup}`, `SimpleGraph.Hom.ofLE`, `Real.exp_sum`,
`Real.rpow_neg`, `Real.rpow_two`, `integral_Ioi_rpow_of_lt`, `integrableOn_Ioi_rpow_of_lt`,
`MeasureTheory.ofReal_integral_eq_lintegral_ofReal`, `MeasureTheory.setLIntegral_mono'`,
`MeasureTheory.lintegral_const_mul'`, `MeasureTheory.ae_restrict_of_forall_mem`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCPositive

open Finset Walks MeasureTheory

section nllate

/-- Generic injection bound: a sum whose positive terms inject into a nonnegative family. -/
lemma nl_late_sum_le_inj {α β : Type*} [Fintype β] (s : Finset α) (P : α → Prop)
    (f : α → ℝ) (g : β → ℝ) (e : ∀ a, P a → β)
    (he : ∀ a ha a' ha', e a ha = e a' ha' → a = a')
    (hfP : ∀ a ∈ s, ∀ ha : P a, f a ≤ g (e a ha)) (hfn : ∀ a ∈ s, ¬ P a → f a ≤ 0)
    (hg : ∀ b, 0 ≤ g b) : ∑ a ∈ s, f a ≤ ∑ b, g b := by
  classical
  calc ∑ a ∈ s, f a ≤ ∑ a ∈ s.filter P, f a := by
        rw [← Finset.sum_filter_add_sum_filter_not s P]
        have : ∑ a ∈ s.filter (fun a => ¬ P a), f a ≤ 0 := Finset.sum_nonpos fun a ha => by
          rw [Finset.mem_filter] at ha; exact hfn a ha.1 ha.2
        linarith
    _ = ∑ a ∈ (s.filter P).attach, f a.1 := (Finset.sum_attach _ _).symm
    _ ≤ ∑ a ∈ (s.filter P).attach, g (e a.1 (Finset.mem_filter.mp a.2).2) :=
        Finset.sum_le_sum fun a _ => hfP a.1 (Finset.mem_filter.mp a.2).1 _
    _ = ∑ b ∈ (s.filter P).attach.image (fun a => e a.1 (Finset.mem_filter.mp a.2).2), g b := by
        rw [Finset.sum_image]
        intro a _ a' _ h
        exact Subtype.ext (he _ _ _ _ h)
    _ ≤ ∑ b, g b := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun b _ _ => hg b)

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The product formula: `P(J_t ⊇ A) = Π_{z∈A} e^{−ρ_z t}`. -/
lemma nl_late_reveal_sup (ρ : V → ℝ) (t : ℝ) (A : Finset V) :
    ∑ J : Finset V, (if A ⊆ J then revealP ρ t J else 0) =
      ∏ z ∈ A, Real.exp (-(ρ z * t)) := by
  have key := Fintype.prod_add (fun z => Real.exp (-(ρ z * t)))
    (fun z => if z ∈ A then 0 else 1 - Real.exp (-(ρ z * t)))
  beta_reduce at key
  have hL : ∏ z, (Real.exp (-(ρ z * t)) + (if z ∈ A then 0 else 1 - Real.exp (-(ρ z * t)))) =
      ∏ z ∈ A, Real.exp (-(ρ z * t)) := by
    rw [← Fintype.prod_ite_mem A (fun z => Real.exp (-(ρ z * t)))]
    refine Finset.prod_congr rfl fun z _ => ?_
    split_ifs <;> ring
  rw [← hL, key]
  refine Finset.sum_congr rfl fun J _ => ?_
  unfold revealP
  split_ifs with hAJ
  · congr 1
    refine Finset.prod_congr rfl fun z hz => ?_
    have : z ∉ A := fun hzA => (Finset.mem_compl.mp hz) (hAJ hzA)
    simp [this]
  · obtain ⟨z, hzA, hzJ⟩ := Finset.not_subset.mp hAJ
    have : ∏ a ∈ Jᶜ, (if a ∈ A then (0:ℝ) else 1 - Real.exp (-(ρ a * t))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_compl.mpr hzJ) (by simp [hzA])
    rw [this, mul_zero]

variable (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

lemma nl_late_subG_le (J : Finset V) : subG G J ≤ G := fun _ _ h => h.1

lemma nl_late_subG_degree (J : Finset V) (v : V) : (subG G J).degree v ≤ G.degree v := by
  unfold SimpleGraph.degree
  apply Finset.card_le_card
  intro y hy
  rw [SimpleGraph.mem_neighborFinset] at hy ⊢
  exact hy.1

lemma nl_late_subG_support {J : Finset V} : ∀ {u v : V} (p : (subG G J).Walk u v), u ∈ J →
    ∀ z ∈ p.support, z ∈ J
  | _, _, .nil, hu, z, hz => by
      rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; rw [hz]; exact hu
  | _, _, .cons hadj p, hu, z, hz => by
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact hu
      · exact nl_late_subG_support p hadj.2.2 z hz

/-- `T(π) = d^{−|π|} h(end π) Σ_{z∈π} h_z` for a simple path `π` from `x` to `w`. -/
def nl_late_T (h : V → ℝ) {x w : V} (π : G.Path x w) : ℝ :=
  ((d : ℝ)⁻¹) ^ π.1.length * h w * (π.1.support.map h).sum

/-- The path sum `Σ_w Σ_{π : x → w simple, π ⊆ J} T(π)`. -/
def nl_late_PS (h : V → ℝ) (J : Finset V) (x : V) : ℝ :=
  ∑ w, ∑ π : G.Path x w, if π.1.support.toFinset ⊆ J then nl_late_T G d h π else 0

lemma nl_late_listsum_nonneg {h : V → ℝ} (hh : ∀ x, 0 ≤ h x) (l : List V) :
    0 ≤ (l.map h).sum :=
  List.sum_nonneg fun a ha => by
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    exact hh b

lemma nl_late_T_nonneg {h : V → ℝ} (hh : ∀ x, 0 ≤ h x) {x w : V} (π : G.Path x w) :
    0 ≤ nl_late_T G d h π := by
  unfold nl_late_T
  exact mul_nonneg (mul_nonneg (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg d)) _) (hh w))
    (nl_late_listsum_nonneg hh _)

lemma nl_late_PS_nonneg {h : V → ℝ} (hh : ∀ x, 0 ≤ h x) (J : Finset V) (x : V) :
    0 ≤ nl_late_PS G d h J x := by
  unfold nl_late_PS
  refine Finset.sum_nonneg fun w _ => Finset.sum_nonneg fun π _ => ?_
  split_ifs
  · exact nl_late_T_nonneg G d hh π
  · exact le_rfl

/-- The trivial path: `h_x² ≤ PS(J, x)`. -/
lemma nl_late_hsq_le {h : V → ℝ} (hh : ∀ x, 0 ≤ h x) (J : Finset V) {x : V} (hx : x ∈ J) :
    h x ^ 2 ≤ nl_late_PS G d h J x := by
  unfold nl_late_PS
  have hT : ∀ w (π : G.Path x w),
      0 ≤ (if π.1.support.toFinset ⊆ J then nl_late_T G d h π else 0) := by
    intro w π
    split_ifs
    · exact nl_late_T_nonneg G d hh π
    · exact le_rfl
  calc h x ^ 2 = (if (SimpleGraph.Path.nil : G.Path x x).1.support.toFinset ⊆ J then
        nl_late_T G d h (SimpleGraph.Path.nil : G.Path x x) else 0) := by
        simp [nl_late_T, hx]; ring
    _ ≤ ∑ π : G.Path x x, (if π.1.support.toFinset ⊆ J then nl_late_T G d h π else 0) :=
        Finset.single_le_sum (fun π _ => hT x π) (Finset.mem_univ _)
    _ ≤ ∑ w, ∑ π : G.Path x w, (if π.1.support.toFinset ⊆ J then nl_late_T G d h π else 0) :=
        Finset.single_le_sum (f := fun w => ∑ π : G.Path x w,
          (if π.1.support.toFinset ⊆ J then nl_late_T G d h π else 0))
          (fun w _ => Finset.sum_nonneg fun π _ => hT w π) (Finset.mem_univ x)


/-- Prepend `x`: the unrolled path sums of the darts `x → y`, `y ∈ J`, on `subG G J` at zero
discount are at most `d · PS(J, x)`. -/
lemma nl_late_prepend (hd : 1 ≤ d) {h : V → ℝ} (hh : ∀ x, 0 ≤ h x) (J : Finset V) {x : V}
    (hx : x ∈ J) :
    ∑ y ∈ (G.neighborFinset x).filter (fun y => y ∈ J),
        unrollSum (subG G J) d (fun _ => 0) h x y ≤ d * nl_late_PS G d h J x := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set s := (G.neighborFinset x).filter (fun y => y ∈ J) with hs
  unfold unrollSum nl_late_PS
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [Finset.mul_sum, Finset.sum_sigma']
  refine nl_late_sum_le_inj _ (fun q => G.Adj x q.1 ∧ x ∉ q.2.1.support) _ _
    (fun q hq => (⟨SimpleGraph.Walk.cons hq.1 (q.2.1.mapLe (nl_late_subG_le G J)), by
      rw [SimpleGraph.Walk.cons_isPath_iff]
      exact ⟨(SimpleGraph.Walk.isPath_mapLe _).mpr q.2.2, by
        rw [SimpleGraph.Walk.support_mapLe_eq_support]; exact hq.2⟩⟩ : G.Path x w))
    ?_ ?_ ?_ ?_
  · rintro ⟨y, p⟩ hq ⟨y', p'⟩ hq' heq
    simp only [Subtype.mk.injEq, SimpleGraph.Walk.cons.injEq] at heq
    obtain ⟨rfl, hpp⟩ := heq
    have h1 := SimpleGraph.Walk.map_injective_of_injective (f := SimpleGraph.Hom.ofLE
      (nl_late_subG_le G J)) (fun a b hab => hab) y w (eq_of_heq hpp)
    have : p = p' := Subtype.ext h1
    subst this; rfl
  · rintro ⟨y, p⟩ hmem ⟨hadj, hxp⟩
    have hyJ : y ∈ J := by
      rw [Finset.mem_sigma, hs, Finset.mem_filter] at hmem; exact hmem.1.2
    simp only [if_neg hxp]
    have hsub : (SimpleGraph.Walk.cons hadj (p.1.mapLe (nl_late_subG_le G J))).support.toFinset
        ⊆ J := by
      intro z hz
      rw [List.mem_toFinset, SimpleGraph.Walk.support_cons,
        SimpleGraph.Walk.support_mapLe_eq_support, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact hx
      · exact nl_late_subG_support G p.1 hyJ z hz
    rw [if_pos hsub]
    unfold nl_late_T
    simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_mapLe,
      SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_mapLe_eq_support,
      List.map_cons, List.sum_cons]
    have hz0 : (p.1.support.map (fun _ : V => (0 : ℝ))).sum = 0 := by simp
    rw [hz0, neg_zero, Real.exp_zero, mul_one]
    have hS := nl_late_listsum_nonneg hh p.1.support
    have hpow : (d : ℝ) * ((d : ℝ)⁻¹) ^ (p.1.length + 1) = ((d : ℝ)⁻¹) ^ p.1.length := by
      rw [pow_succ]; field_simp
    have hA : 0 ≤ ((d : ℝ)⁻¹) ^ p.1.length * h w :=
      mul_nonneg (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg d)) _) (hh w)
    calc ((d : ℝ)⁻¹) ^ p.1.length * h w * (p.1.support.map h).sum
        ≤ ((d : ℝ)⁻¹) ^ p.1.length * h w * (h x + (p.1.support.map h).sum) :=
          mul_le_mul_of_nonneg_left (by linarith [hh x]) hA
      _ = (d : ℝ) * (((d : ℝ)⁻¹) ^ (p.1.length + 1) * h w * (h x + (p.1.support.map h).sum)) := by
          rw [← hpow]; ring
  · rintro ⟨y, p⟩ hmem hnot
    have hadj : G.Adj x y := by
      rw [Finset.mem_sigma, hs, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hmem
      exact hmem.1.1
    have hxp : x ∈ p.1.support := by
      by_contra hc; exact hnot ⟨hadj, hc⟩
    simp [hxp]
  · intro π
    refine mul_nonneg (Nat.cast_nonneg d) ?_
    split_ifs
    · exact nl_late_T_nonneg G d hh π
    · exact le_rfl

/-- `aBound² ≤ K · PS(J, x)` from the unrolled bound on every dart of `subG G J`. -/
lemma nl_late_aBound_sq (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (q c C₄ Cu : ℝ)
    (hCu : 0 ≤ Cu) {h : V → ℝ} (hh : ∀ x, 0 ≤ h x) (J : Finset V) {x : V} (hx : x ∈ J)
    (hU : ∀ y, (subG G J).Adj x y →
      extDart (subG G J) d q c C₄ h x y ^ 2 ≤ Cu * unrollSum (subG G J) d (fun _ => 0) h x y) :
    aBound G d q c C₄ h J x ^ 2 ≤ (2 + 2 * ((d : ℝ) + 1) * Cu * d) * nl_late_PS G d h J x := by
  set s := (G.neighborFinset x).filter (fun y => y ∈ J) with hs
  set S := ∑ y ∈ s, extDart (subG G J) d q c C₄ h x y with hS
  have hPS := nl_late_PS_nonneg G d hh J x
  have hx2 := nl_late_hsq_le G d hh J hx
  have hcard : ((#s : ℕ) : ℝ) ≤ (d : ℝ) + 1 := by
    have h1 : #s ≤ G.degree x := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_filter_le _ _
    have h2 := (h1.trans (hdeg x))
    exact_mod_cast h2
  have hsq : S ^ 2 ≤ (#s : ℝ) * ∑ y ∈ s, extDart (subG G J) d q c C₄ h x y ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hE0 : 0 ≤ ∑ y ∈ s, extDart (subG G J) d q c C₄ h x y ^ 2 :=
    Finset.sum_nonneg fun y _ => sq_nonneg _
  have hE : ∑ y ∈ s, extDart (subG G J) d q c C₄ h x y ^ 2 ≤ Cu * (d * nl_late_PS G d h J x) := by
    calc ∑ y ∈ s, extDart (subG G J) d q c C₄ h x y ^ 2
        ≤ ∑ y ∈ s, Cu * unrollSum (subG G J) d (fun _ => 0) h x y := by
          refine Finset.sum_le_sum fun y hy => hU y ?_
          rw [hs, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hy
          exact ⟨hy.1, hx, hy.2⟩
      _ = Cu * ∑ y ∈ s, unrollSum (subG G J) d (fun _ => 0) h x y := by rw [Finset.mul_sum]
      _ ≤ Cu * (d * nl_late_PS G d h J x) :=
          mul_le_mul_of_nonneg_left (nl_late_prepend G d hd hh J hx) hCu
  have hab : aBound G d q c C₄ h J x = h x + S := rfl
  rw [hab]
  have h1 : (h x + S) ^ 2 ≤ 2 * h x ^ 2 + 2 * S ^ 2 := by nlinarith [sq_nonneg (h x - S)]
  have h2 : S ^ 2 ≤ ((d : ℝ) + 1) * (Cu * (d * nl_late_PS G d h J x)) :=
    hsq.trans (mul_le_mul hcard hE hE0 (by positivity))
  nlinarith

/-- `E[1{x ∈ J_t} PS(J_t, x)] ≤ Σ_w Σ_π T(π) e^{−tΣ_π ρ}` (survival of the whole path). -/
lemma nl_late_reveal_PS {h ρ : V → ℝ} (hh : ∀ x, 0 ≤ h x) (hρ : ∀ x, 0 ≤ ρ x) {t : ℝ}
    (ht : 0 ≤ t) (x : V) :
    ∑ J ∈ univ.filter (fun J : Finset V => x ∈ J), revealP ρ t J * nl_late_PS G d h J x ≤
      ∑ w, ∑ π : G.Path x w, nl_late_T G d h π * Real.exp (-(t * (π.1.support.map ρ).sum)) := by
  unfold nl_late_PS
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun π _ => ?_
  have e1 : ∀ J, revealP ρ t J * (if π.1.support.toFinset ⊆ J then nl_late_T G d h π else 0) =
      nl_late_T G d h π * (if π.1.support.toFinset ⊆ J then revealP ρ t J else 0) := by
    intro J; split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun J _ => e1 J), ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (nl_late_T_nonneg G d hh π)
  calc ∑ J ∈ univ.filter (fun J : Finset V => x ∈ J),
        (if π.1.support.toFinset ⊆ J then revealP ρ t J else 0)
      ≤ ∑ J : Finset V, (if π.1.support.toFinset ⊆ J then revealP ρ t J else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun J _ _ => by
          split_ifs
          · exact revealP_nonneg hρ ht J
          · exact le_rfl)
    _ = ∏ z ∈ π.1.support.toFinset, Real.exp (-(ρ z * t)) := nl_late_reveal_sup ρ t _
    _ = Real.exp (-(t * (π.1.support.map ρ).sum)) := by
        rw [← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.sum_mul,
          List.sum_toFinset ρ π.2.support_nodup]
        congr 1; ring

lemma nl_late_listsum_half (ρ : V → ℝ) (t : ℝ) (l : List V) :
    (l.map (fun y => t * ρ y / 2)).sum = t / 2 * (l.map ρ).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

lemma nl_late_greenTau_nonneg (τ : V → ℝ) (x y : V) : 0 ≤ greenTau G d τ x y :=
  Finset.sum_nonneg fun p _ =>
    mul_nonneg (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg d)) _) (Real.exp_pos _).le

/-- The split at a visit `z` with half discounts: prefix reversed (`z → x`), suffix (`z → w`). -/
lemma nl_late_split {ρ : V → ℝ} (hρ : ∀ x, 0 ≤ ρ x) {t : ℝ} (ht : 0 ≤ t) (x w z : V) :
    ∑ π : G.Path x w, (if z ∈ π.1.support then
        ((d : ℝ)⁻¹) ^ π.1.length * Real.exp (-(t * (π.1.support.map ρ).sum)) else 0) ≤
      greenTau G d (fun y => t * ρ y / 2) z x * greenTau G d (fun y => t * ρ y / 2) z w := by
  unfold greenTau
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine nl_late_sum_le_inj univ (fun π : G.Path x w => z ∈ π.1.support) _
    (fun b : G.Path z x × G.Path z w =>
      ((d : ℝ)⁻¹) ^ b.1.1.length * Real.exp (-(b.1.1.support.map (fun y => t * ρ y / 2)).sum) *
        (((d : ℝ)⁻¹) ^ b.2.1.length *
          Real.exp (-(b.2.1.support.map (fun y => t * ρ y / 2)).sum)))
    (fun π hz => (⟨(π.1.takeUntil z hz).reverse, (π.2.takeUntil hz).reverse⟩,
                  ⟨π.1.dropUntil z hz, π.2.dropUntil hz⟩))
    ?_ ?_ ?_ ?_
  · intro π hz π' hz' heq
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at heq
    obtain ⟨h1, h2⟩ := heq
    have h1' : π.1.takeUntil z hz = π'.1.takeUntil z hz' := by
      have := congrArg SimpleGraph.Walk.reverse h1
      simpa only [SimpleGraph.Walk.reverse_reverse] using this
    apply Subtype.ext
    calc π.1 = (π.1.takeUntil z hz).append (π.1.dropUntil z hz) :=
          (SimpleGraph.Walk.take_spec _ _).symm
      _ = (π'.1.takeUntil z hz').append (π'.1.dropUntil z hz') := by rw [h1', h2]
      _ = π'.1 := SimpleGraph.Walk.take_spec _ _
  · intro π _ hz
    simp only [if_pos hz]
    set p1 := π.1.takeUntil z hz with hp1
    set p2 := π.1.dropUntil z hz with hp2
    have hlen : π.1.length = p1.length + p2.length := by
      have := congrArg SimpleGraph.Walk.length (SimpleGraph.Walk.take_spec π.1 hz)
      rw [SimpleGraph.Walk.length_append] at this; exact this.symm
    have hsupp : π.1.support = p1.support ++ p2.support.tail := by
      have := congrArg SimpleGraph.Walk.support (SimpleGraph.Walk.take_spec π.1 hz)
      rw [SimpleGraph.Walk.support_append] at this; exact this.symm
    have hzmem : z ∈ p1.support := SimpleGraph.Walk.end_mem_support p1
    have hπsum : (π.1.support.map ρ).sum =
        (p1.support.map ρ).sum + (p2.support.tail.map ρ).sum := by
      rw [hsupp, List.map_append, List.sum_append]
    have hp2sum : (p2.support.map ρ).sum = ρ z + (p2.support.tail.map ρ).sum := by
      conv_lhs => rw [← SimpleGraph.Walk.cons_tail_support p2]
      rw [List.map_cons, List.sum_cons]
    have hρz : ρ z ≤ (p1.support.map ρ).sum :=
      List.single_le_sum (fun a ha => by
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
        exact hρ b) _ (List.mem_map.mpr ⟨z, hzmem, rfl⟩)
    have hr0 := nl_late_listsum_nonneg hρ p2.support.tail
    rw [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.support_reverse, List.map_reverse,
      List.sum_reverse, nl_late_listsum_half, nl_late_listsum_half, hlen, pow_add, hπsum,
      hp2sum]
    set a := (p1.support.map ρ).sum
    set r := (p2.support.tail.map ρ).sum
    have hexp : Real.exp (-(t * (a + r))) ≤
        Real.exp (-(t / 2 * a)) * Real.exp (-(t / 2 * (ρ z + r))) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg ht (by linarith : 0 ≤ a + r - ρ z)]
    have hpos : 0 ≤ ((d : ℝ)⁻¹) ^ p1.length * ((d : ℝ)⁻¹) ^ p2.length := by positivity
    calc ((d : ℝ)⁻¹) ^ p1.length * ((d : ℝ)⁻¹) ^ p2.length * Real.exp (-(t * (a + r)))
        ≤ ((d : ℝ)⁻¹) ^ p1.length * ((d : ℝ)⁻¹) ^ p2.length *
            (Real.exp (-(t / 2 * a)) * Real.exp (-(t / 2 * (ρ z + r)))) :=
          mul_le_mul_of_nonneg_left hexp hpos
      _ = _ := by ring
  · intro π _ hz
    simp [hz]
  · intro b
    positivity

/-- Per pair of endpoints: `Σ_π T(π) e^{−tΣ_πρ} ≤ Σ_z h_z h_w S(z,x) S(z,w)`. -/
lemma nl_late_pair {h ρ : V → ℝ} (hh : ∀ x, 0 ≤ h x) (hρ : ∀ x, 0 ≤ ρ x) {t : ℝ} (ht : 0 ≤ t)
    (x w : V) :
    ∑ π : G.Path x w, nl_late_T G d h π * Real.exp (-(t * (π.1.support.map ρ).sum)) ≤
      ∑ z, h z * h w * (greenTau G d (fun y => t * ρ y / 2) z x *
        greenTau G d (fun y => t * ρ y / 2) z w) := by
  have e1 : ∀ π : G.Path x w, nl_late_T G d h π * Real.exp (-(t * (π.1.support.map ρ).sum)) =
      ∑ z, h z * h w * (if z ∈ π.1.support then
        ((d : ℝ)⁻¹) ^ π.1.length * Real.exp (-(t * (π.1.support.map ρ).sum)) else 0) := by
    intro π
    unfold nl_late_T
    rw [← List.sum_toFinset h π.2.support_nodup,
      ← Fintype.sum_ite_mem π.1.support.toFinset h, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [List.mem_toFinset]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun π _ => e1 π, Finset.sum_comm]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (nl_late_split G d hρ ht x w z) (mul_nonneg (hh z) (hh w))

end nllate

/-- **[NL-LATE]** (positive.md §5, `t ≥ 1`): "For `t≥1`, unroll the extension tree at zero discount
as in §2, keeping the predecessor in the first step. … The survival probability is
`exp(−tΣ_{y∈π}ρ_y)`. … `Σ_xρ_xEa_t(x)² ≤ CΣ_y(Sρ)(y)h_y(Sh)(y) ≤ Ct^{-2}Σ_{ρ_y>0}h_y²/ρ_y`." -/
theorem nl_late_proof {d : ℕ} (hd : 2 ≤ d) (h_unroll : PosUnrollStmt d)
    (h_late_ker : PosLateKerStmt d) : PosNLLateStmt d := by
  intro q c C₄ hq1 hq2 hc hC₄
  obtain ⟨Cu, hCu0, hU⟩ := h_unroll q c C₄ hq1 hq2 hc hC₄
  obtain ⟨CL, hCL0, hL⟩ := h_late_ker
  refine ⟨(2 + 2 * ((d : ℝ) + 1) * Cu * d) * CL ^ 2, by positivity, ?_⟩
  intro V _ _ G _ hdeg h ρ hh hρ hρh
  have hd1 : 1 ≤ d := by omega
  have hh0 : ∀ x, 0 ≤ h x := fun x => (hh x).1
  have hρ0 : ∀ x, 0 ≤ ρ x := fun x => (hρ x).1
  set K : ℝ := 2 + 2 * ((d : ℝ) + 1) * Cu * d with hK
  have hK0 : 0 ≤ K := by positivity
  set Sg := ∑ x, (if ρ x = 0 then 0 else h x ^ 2 / ρ x) with hSg
  have hSg0 : 0 ≤ Sg := Finset.sum_nonneg fun x _ => by
    split_ifs
    · exact le_rfl
    · exact div_nonneg (sq_nonneg _) (hρ0 x)
  have hpt : ∀ t : ℝ, 0 < t → aInt G d q c C₄ h ρ t ≤ K * (CL / t * (CL / t * Sg)) := by
    intro t ht
    obtain ⟨hLa, hLb⟩ := hL V G hdeg ρ hρ0 t ht
    set S := greenTau G d (fun y => t * ρ y / 2) with hS
    have hJ : ∀ x, ∀ J ∈ univ.filter (fun J : Finset V => x ∈ J),
        revealP ρ t J * aBound G d q c C₄ h J x ^ 2 ≤
          K * (revealP ρ t J * nl_late_PS G d h J x) := by
      intro x J hJ
      have hxJ : x ∈ J := (Finset.mem_filter.mp hJ).2
      have hUJ : ∀ y, (subG G J).Adj x y → extDart (subG G J) d q c C₄ h x y ^ 2 ≤
          Cu * unrollSum (subG G J) d (fun _ => 0) h x y := by
        intro y hxy
        have := hU V (subG G J) (fun v => (nl_late_subG_degree G J v).trans (hdeg v))
          (fun _ => 0) (fun _ => ⟨le_rfl, zero_le_one⟩) h hh x y hxy
        simpa only [zero_mul, add_zero] using this
      have h1 := nl_late_aBound_sq G d hd1 hdeg q c C₄ Cu hCu0 hh0 J hxJ hUJ
      have hr := revealP_nonneg hρ0 ht.le J
      calc revealP ρ t J * aBound G d q c C₄ h J x ^ 2
          ≤ revealP ρ t J * (K * nl_late_PS G d h J x) := mul_le_mul_of_nonneg_left h1 hr
        _ = K * (revealP ρ t J * nl_late_PS G d h J x) := by ring
    have hSh : ∀ z, 0 ≤ ∑ w, S z w * h w := fun z =>
      Finset.sum_nonneg fun w _ => mul_nonneg (nl_late_greenTau_nonneg G d _ z w) (hh0 w)
    calc aInt G d q c C₄ h ρ t
        ≤ ∑ x, ρ x * ∑ J ∈ univ.filter (fun J : Finset V => x ∈ J),
            K * (revealP ρ t J * nl_late_PS G d h J x) := by
          unfold aInt
          exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun J hJ' => hJ x J hJ') (hρ0 x)
      _ = K * ∑ x, ρ x * ∑ J ∈ univ.filter (fun J : Finset V => x ∈ J),
            revealP ρ t J * nl_late_PS G d h J x := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.mul_sum]; ring
      _ ≤ K * ∑ x, ρ x * ∑ w, ∑ π : G.Path x w,
            nl_late_T G d h π * Real.exp (-(t * (π.1.support.map ρ).sum)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
            (nl_late_reveal_PS G d hh0 hρ0 ht.le x) (hρ0 x)) hK0
      _ ≤ K * ∑ x, ρ x * ∑ w, ∑ z, h z * h w * (S z x * S z w) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun w _ => nl_late_pair G d hh0 hρ0 ht.le x w) (hρ0 x)) hK0
      _ = K * ∑ z, h z * ((∑ x, S z x * ρ x) * (∑ w, S z w * h w)) := by
          congr 1
          have e2 : ∀ x, ρ x * ∑ w, ∑ z, h z * h w * (S z x * S z w) =
              ∑ z, ∑ w, h z * ((S z x * ρ x) * (S z w * h w)) := by
            intro x
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => by ring
          rw [Finset.sum_congr rfl fun x _ => e2 x, Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.sum_mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]
      _ ≤ K * ∑ z, h z * ((CL / t) * (∑ w, S z w * h w)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hLa z) (hSh z)) (hh0 z)) hK0
      _ = K * (CL / t * ∑ y, ∑ z, h y * S y z * h z) := by
          congr 1
          simp_rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring
      _ ≤ K * (CL / t * (CL / t * Sg)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hLb h hρh)
            (div_nonneg hCL0 ht.le)) hK0
  have hM0 : 0 ≤ K * CL ^ 2 * Sg := by positivity
  calc ∫⁻ t in Set.Ioi (1 : ℝ), ENNReal.ofReal (aInt G d q c C₄ h ρ t)
      ≤ ∫⁻ t in Set.Ioi (1 : ℝ),
          ENNReal.ofReal (K * CL ^ 2 * Sg) * ENNReal.ofReal (t ^ (-2 : ℝ)) := by
        refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
        have ht0 : 0 < t := lt_trans one_pos ht
        rw [← ENNReal.ofReal_mul hM0]
        refine ENNReal.ofReal_le_ofReal ((hpt t ht0).trans (le_of_eq ?_))
        rw [Real.rpow_neg ht0.le, Real.rpow_two]
        field_simp
    _ = ENNReal.ofReal (K * CL ^ 2 * Sg) *
          ∫⁻ t in Set.Ioi (1 : ℝ), ENNReal.ofReal (t ^ (-2 : ℝ)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (K * CL ^ 2 * Sg) := by
        rw [← ofReal_integral_eq_lintegral_ofReal
          (integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos)
          (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
            Real.rpow_nonneg (le_of_lt (lt_trans one_pos ht)) _),
          integral_Ioi_rpow_of_lt (by norm_num) one_pos]
        norm_num

end CritFPTAS.SCPositive
