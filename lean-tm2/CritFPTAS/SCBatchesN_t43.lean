import CritFPTAS.SCBatchesStmts
import CritFPTAS.SCTransportFinal
import CritFPTAS.SCAngSSM
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# SC-BATCHES node [T43] `t43`: proof of `T43Stmt` (`proof/batches.md:126-167`)

Inputs: (P4), [P4-CHARGE], (P6), (P7), (L1), [J8], [J10]; root `SCTransportFinal`, `SCAngSSM`,
`SCPositiveBasic`, `SCClockHC`. Sorry-free.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset

namespace CritFPTAS.SCBatches.N

open CritFPTAS CritFPTAS.SCBatches

namespace T43Aux

/-! ## Section 1: Log-MGF calculus, `zBat` / `zL` / `sum_v` -/

section logE

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma sum_mu_exp_pos' {μ : (V → Bool) → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω, μ ω = 1)
    (F : (V → Bool) → ℝ) :
    0 < ∑ ω, μ ω * Real.exp (F ω) := by
  have h0 : ∀ ω ∈ (univ : Finset (V → Bool)), 0 ≤ μ ω * Real.exp (F ω) :=
    fun ω _ => mul_nonneg (hμ ω) (Real.exp_pos _).le
  rcases (Finset.sum_nonneg h0).lt_or_eq with h | h
  · exact h
  · exfalso
    have hz := (Finset.sum_eq_zero_iff_of_nonneg h0).1 h.symm
    have : ∑ ω, μ ω = 0 := Finset.sum_eq_zero fun ω hω => by
      rcases mul_eq_zero.1 (hz ω hω) with h' | h'
      · exact h'
      · exact absurd h' (Real.exp_pos _).ne'
    rw [hμ1] at this; exact one_ne_zero this

lemma logMGF_mono_supp {μ : (V → Bool) → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω, μ ω = 1)
    {F F' : (V → Bool) → ℝ} (h : ∀ ω, 0 < μ ω → F ω ≤ F' ω) :
    SCPositive.logMGF μ F ≤ SCPositive.logMGF μ F' := by
  unfold SCPositive.logMGF
  refine Real.log_le_log (sum_mu_exp_pos' hμ hμ1 F) (Finset.sum_le_sum fun ω _ => ?_)
  rcases (hμ ω).lt_or_eq with hp | hp
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (h ω hp)) (hμ ω)
  · rw [← hp]; simp

lemma logMGF_add_const {μ : (V → Bool) → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω, μ ω = 1) (a : ℝ)
    (F : (V → Bool) → ℝ) :
    SCPositive.logMGF μ (fun ω => a + F ω) = a + SCPositive.logMGF μ F := by
  unfold SCPositive.logMGF
  have e : ∑ ω, μ ω * Real.exp (a + F ω) = Real.exp a * ∑ ω, μ ω * Real.exp (F ω) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ω _ => by rw [Real.exp_add]; ring
  rw [e, Real.log_mul (Real.exp_pos a).ne' (sum_mu_exp_pos' hμ hμ1 F).ne', Real.log_exp]

lemma logMGF_avg_le {ι : Type*} {μ : (V → Bool) → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω, μ ω = 1)
    (s : Finset ι) (hs : s.Nonempty) (F : ι → (V → Bool) → ℝ) (B : ℝ)
    (hB : ∀ i ∈ s, SCPositive.logMGF μ (F i) ≤ B) :
    SCPositive.logMGF μ (fun ω => ((s.card : ℝ)⁻¹) * ∑ i ∈ s, F i ω) ≤ B := by
  have hsc : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have hconv : ∀ ω, Real.exp (((s.card : ℝ)⁻¹) * ∑ i ∈ s, F i ω) ≤
      ((s.card : ℝ)⁻¹) * ∑ i ∈ s, Real.exp (F i ω) := by
    intro ω
    have h1 := convexOn_exp.map_sum_le (t := s) (w := fun _ => (s.card : ℝ)⁻¹)
      (p := fun i => F i ω) (fun _ _ => by positivity)
      (by simp [hsc.ne']) (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul, ← Finset.mul_sum] at h1
    exact h1
  have hsum : ∑ ω, μ ω * Real.exp (((s.card : ℝ)⁻¹) * ∑ i ∈ s, F i ω) ≤ Real.exp B := by
    calc ∑ ω, μ ω * Real.exp (((s.card : ℝ)⁻¹) * ∑ i ∈ s, F i ω)
        ≤ ∑ ω, μ ω * (((s.card : ℝ)⁻¹) * ∑ i ∈ s, Real.exp (F i ω)) :=
          Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hconv ω) (hμ ω)
      _ = ((s.card : ℝ)⁻¹) * ∑ i ∈ s, ∑ ω, μ ω * Real.exp (F i ω) := by
          simp_rw [← mul_assoc, mul_comm (μ _) ((s.card : ℝ)⁻¹), mul_assoc, ← Finset.mul_sum,
            Finset.mul_sum]
          rw [Finset.sum_comm]
      _ ≤ ((s.card : ℝ)⁻¹) * ∑ _i ∈ s, Real.exp B := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) (by positivity)
          have hpos := sum_mu_exp_pos' hμ hμ1 (F i)
          have := Real.exp_le_exp.2 (hB i hi)
          rwa [SCPositive.logMGF, Real.exp_log hpos] at this
      _ = Real.exp B := by simp [hsc.ne']
  unfold SCPositive.logMGF
  have hpos := sum_mu_exp_pos' hμ hμ1 (fun ω => ((s.card : ℝ)⁻¹) * ∑ i ∈ s, F i ω)
  calc Real.log (∑ ω, μ ω * Real.exp (((s.card : ℝ)⁻¹) * ∑ i ∈ s, F i ω))
      ≤ Real.log (Real.exp B) := Real.log_le_log hpos hsum
    _ = B := Real.log_exp B

end logE

section zbat

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

lemma sop_nonneg' {g : V → ℝ} (hg : ∀ y, 0 ≤ g y) (x : V) : 0 ≤ SCTransport.Sop G d g x := by
  unfold SCTransport.Sop
  exact Finset.sum_nonneg fun l _ => mul_nonneg (by positivity)
    (Finset.sum_nonneg fun y _ => mul_nonneg (SCPos0.greenLen_nonneg G d l x y) (hg y))

lemma cutCharge_nonneg' (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (x : V) :
    0 ≤ SCCutsPre.cutCharge G d x := by
  unfold SCCutsPre.cutCharge
  have h1 : 0 ≤ ∑' j : ℕ, ((1 + (j : ℝ)) ^ 6)⁻¹ * Walks.failProb G d j x :=
    tsum_nonneg fun j => mul_nonneg (by positivity)
      (Walks.failProb_nonneg (G := G) (by omega) hdeg j x)
  have h2 := SCPos0.cycleSum_nonneg G d x
  have h3 := SCTransport.degDefect_nonneg (G := G) (d := d) hdeg x
  linarith

lemma V0c_nonneg (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (x : V) :
    0 ≤ SCCutsPre.V0c G d x := by
  have hg : ∀ y, 0 ≤ SCPos0.posE G d y + (Fintype.card V : ℝ)⁻¹ + SCCutsPre.cutCharge G d y :=
    fun y => add_nonneg (add_nonneg (SCPos0.posE_nonneg G d y) (by positivity))
      (cutCharge_nonneg' G d hd hdeg y)
  exact le_min zero_le_one (sop_nonneg' G d hg x)

lemma Vc_nonneg' (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {W : V → ℝ} (hW : ∀ z, 0 ≤ W z)
    (x : V) : 0 ≤ SCCutsPre.Vc G d W x := by
  unfold SCCutsPre.Vc SCTransport.Vfun
  exact le_min zero_le_one (add_nonneg (V0c_nonneg G d hd hdeg x) (sop_nonneg' G d hW x))

lemma zL_le_zBat (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (Kth c0 : ℝ) (Cj : ℕ) (Pth : List V) :
    SCLarge.zL G d Kth (SCCutsPre.cutCharge G d) Pth ≤ zBat G d Kth c0 Cj Pth := by
  unfold zBat SCTransportB.zTB2 SCTransportB.zTB1
  have h1 : 0 ≤ SCTransport.thetaDy G d Kth (SCTransport.setA G Pth) :=
    tsum_nonneg fun k => by positivity
  have h2 : 0 ≤ ∑ v ∈ SCTransport.setA G Pth, SCCutsPre.V0c G d v :=
    Finset.sum_nonneg fun v _ => V0c_nonneg G d hd hdeg v
  have h3 : 0 ≤ ∑ v ∈ SCTransport.setA G Pth,
      SCTransportB.hFix G d c0 Cj (SCCutsPre.cutCharge G d) v :=
    Finset.sum_nonneg fun v _ => by
      unfold SCTransportB.hFix
      exact Finset.sum_nonneg fun z _ => mul_nonneg
        (div_nonneg (SCPos0.posE_nonneg G d z) (by positivity))
        (Finset.sum_nonneg fun j _ => SCPos0.greenLen_nonneg G d j v z)
  have h2' : 0 ≤ ∑ v ∈ SCTransport.setA G Pth, SCTransport.V0 G d (SCCutsPre.cutCharge G d) v := h2
  linarith

lemma sum_V_le_zBat (hd : 2 ≤ d) (Kth : ℝ) (mult : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ (Pth : List V) (W : V → ℝ), (∀ z, 0 ≤ W z) →
        ∀ (c0 : ℝ) (Cj : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (x : ι → V),
        (∀ i, x i ∈ SCTransport.setA G Pth) →
        (∀ z, (univ.filter (fun i => x i = z)).card ≤ mult) →
          ∑ i, SCCutsPre.Vc G d W (x i) ≤ C * (zBat G d Kth c0 Cj Pth + ∑ z, W z) := by
  obtain ⟨Cs, hCs, HS⟩ := SCTransport.sop_l1 hd
  refine ⟨(mult : ℝ) * (1 + Cs), by positivity, ?_⟩
  intro V _ _ G _ hdeg Pth W hW c0 Cj ι _ _ x hxA hmult
  set A := SCTransport.setA G Pth with hA
  have hVnn := fun z => Vc_nonneg' G d hd hdeg hW z
  have h1 : ∑ i, SCCutsPre.Vc G d W (x i) ≤ (mult : ℝ) * ∑ z ∈ A, SCCutsPre.Vc G d W z := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := A) (g := x) (fun i _ => hxA i),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    have e : ∑ i ∈ univ.filter (fun i => x i = z), SCCutsPre.Vc G d W (x i) =
        ((univ.filter (fun i => x i = z)).card : ℝ) * SCCutsPre.Vc G d W z := by
      rw [Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.1 hi).2])]
      simp
    rw [e]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hmult z) (hVnn z)
  have h2 : ∑ z ∈ A, SCCutsPre.Vc G d W z ≤
      ∑ z ∈ A, SCTransport.V0 G d (SCCutsPre.cutCharge G d) z + Cs * ∑ z, W z := by
    have hle : ∀ z, SCCutsPre.Vc G d W z ≤
        SCTransport.V0 G d (SCCutsPre.cutCharge G d) z + SCTransport.Sop G d W z := fun z => by
      unfold SCCutsPre.Vc SCTransport.Vfun; exact min_le_right _ _
    have hsop : ∑ z ∈ A, SCTransport.Sop G d W z ≤ ∑ z, SCTransport.Sop G d W z :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun z _ _ => sop_nonneg' G d hW z)
    have hS := HS V G hdeg W hW
    calc ∑ z ∈ A, SCCutsPre.Vc G d W z
        ≤ ∑ z ∈ A, (SCTransport.V0 G d (SCCutsPre.cutCharge G d) z + SCTransport.Sop G d W z) :=
          Finset.sum_le_sum fun z _ => hle z
      _ = ∑ z ∈ A, SCTransport.V0 G d (SCCutsPre.cutCharge G d) z +
            ∑ z ∈ A, SCTransport.Sop G d W z := Finset.sum_add_distrib
      _ ≤ _ := by linarith
  have h3 : ∑ z ∈ A, SCTransport.V0 G d (SCCutsPre.cutCharge G d) z ≤ zBat G d Kth c0 Cj Pth := by
    obtain ⟨cN, CN, hcN, HN⟩ := SCPathCount.n1a hd
    have e1 := (HN V G hdeg).1 Pth
    have e2 : 0 ≤ SCTransport.thetaDy G d Kth A := tsum_nonneg fun k => by positivity
    have hzl : ∑ z ∈ A, SCTransport.V0 G d (SCCutsPre.cutCharge G d) z ≤
        SCLarge.zL G d Kth (SCCutsPre.cutCharge G d) Pth := by
      unfold SCLarge.zL; rw [← hA]; linarith
    exact hzl.trans (zL_le_zBat G d hd hdeg Kth c0 Cj Pth)
  have hW0 : 0 ≤ ∑ z, W z := Finset.sum_nonneg fun z _ => hW z
  have hZ0 : 0 ≤ zBat G d Kth c0 Cj Pth :=
    le_trans (Finset.sum_nonneg fun z _ => V0c_nonneg G d hd hdeg z) h3
  have hm : (0 : ℝ) ≤ mult := Nat.cast_nonneg _
  calc ∑ i, SCCutsPre.Vc G d W (x i) ≤ (mult : ℝ) * ∑ z ∈ A, SCCutsPre.Vc G d W z := h1
    _ ≤ (mult : ℝ) * (zBat G d Kth c0 Cj Pth + Cs * ∑ z, W z) :=
        mul_le_mul_of_nonneg_left (by linarith) hm
    _ ≤ (mult : ℝ) * (1 + Cs) * (zBat G d Kth c0 Cj Pth + ∑ z, W z) := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hm
        nlinarith

end zbat

/-! ## Section 2: `piFinset` marginals and `batches` / `batAt` / `batOf` combinatorics -/

lemma piFinset_avg_coord {α : Type*} [Fintype α] [DecidableEq α] {β : α → Type*}
    [∀ a, DecidableEq (β a)] (S : ∀ a, Finset (β a)) (hS : ∀ a, (S a).Nonempty)
    (a₀ : α) (f : β a₀ → ℝ) :
    (((Fintype.piFinset S).card : ℝ)⁻¹) * ∑ g ∈ Fintype.piFinset S, f (g a₀) =
      (((S a₀).card : ℝ)⁻¹) * ∑ y ∈ S a₀, f y := by
  set P := Fintype.piFinset S
  have hcardP : P.card = ∏ a, (S a).card := Fintype.card_piFinset S
  have hsplit : P.card = (S a₀).card * ∏ a ∈ univ.erase a₀, (S a).card := by
    rw [hcardP, ← Finset.mul_prod_erase univ (fun a => (S a).card) (mem_univ a₀)]
  have hprod_pos : (0 : ℝ) < ((∏ a ∈ univ.erase a₀, (S a).card : ℕ) : ℝ) := by
    have : 0 < ∏ a ∈ univ.erase a₀, (S a).card :=
      Finset.prod_pos fun a _ => (hS a).card_pos
    exact_mod_cast this
  have hSa_pos : (0 : ℝ) < ((S a₀).card : ℝ) := by exact_mod_cast (hS a₀).card_pos
  have hfib : ∀ y ∈ S a₀, (P.filter (fun g => g a₀ = y)).card =
      ∏ a ∈ univ.erase a₀, (S a).card := by
    intro y hy
    let Q := Fintype.piFinset (fun a : {a : α // a ≠ a₀} => S a.1)
    have hbij : (P.filter (fun g => g a₀ = y)).card = Q.card := by
      refine Finset.card_bij (fun g _ => fun a : {a : α // a ≠ a₀} => g a.1) ?_ ?_ ?_
      · intro g hg
        rw [mem_filter, Fintype.mem_piFinset] at hg
        exact Fintype.mem_piFinset.2 fun a => hg.1 a.1
      · intro g₁ hg₁ g₂ hg₂ hEq
        rw [mem_filter] at hg₁ hg₂
        funext a
        by_cases ha : a = a₀
        · subst ha; exact hg₁.2.trans hg₂.2.symm
        · exact congrFun hEq ⟨a, ha⟩
      · intro q hq
        rw [Fintype.mem_piFinset] at hq
        refine ⟨fun a => if h : a = a₀ then h ▸ y else q ⟨a, h⟩, ?_, ?_⟩
        · rw [mem_filter, Fintype.mem_piFinset]
          refine ⟨fun a => ?_, by simp⟩
          by_cases h : a = a₀
          · subst h; simpa using hy
          · simp [h, hq ⟨a, h⟩]
        · funext ⟨a, ha⟩; simp [ha]
    rw [hbij, Fintype.card_piFinset]
    refine Finset.prod_bij (fun (a : {a : α // a ≠ a₀}) _ => a.1)
      (fun a _ => mem_erase.2 ⟨a.2, mem_univ a.1⟩)
      (fun a₁ _ a₂ _ h => Subtype.ext h)
      (fun a ha => ⟨⟨a, (mem_erase.1 ha).1⟩, mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  rw [← Finset.sum_fiberwise_of_maps_to (s := P) (t := S a₀) (g := fun g => g a₀)
    (fun g hg => Fintype.mem_piFinset.1 hg a₀)]
  have hsum : ∑ y ∈ S a₀, ∑ g ∈ P.filter (fun g => g a₀ = y), f (g a₀) =
      ((∏ a ∈ univ.erase a₀, (S a).card : ℕ) : ℝ) * ∑ y ∈ S a₀, f y := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [Finset.sum_congr rfl (fun g hg => by rw [(mem_filter.1 hg).2]), Finset.sum_const,
      nsmul_eq_mul, hfib y hy]
  rw [hsum, hsplit, Nat.cast_mul, mul_inv, mul_assoc, inv_mul_cancel_left₀ hprod_pos.ne']

lemma list_mem_le_sum {l : List ℕ} {a : ℕ} (ha : a ∈ l) : a ≤ l.sum := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.1 ha with rfl | h
    · exact Nat.le_add_right _ _
    · exact (ih h).trans (Nat.le_add_left _ _)

lemma getLastD_eq_getLast {α : Type*} {l : List α} (d : α) (hl : l ≠ []) :
    l.getLastD d = l.getLast hl := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hl]; rfl

lemma getLastD_mem_of_ne_nil {α : Type*} {l : List α} {d : α} (hl : l ≠ []) :
    l.getLastD d ∈ l := by
  rw [getLastD_eq_getLast d hl]; exact List.getLast_mem hl

lemma getLastD_append_of_ne_nil {α : Type*} (l₁ : List α) {l₂ : List α} (d : α) (hl₂ : l₂ ≠ []) :
    (l₁ ++ l₂).getLastD d = l₂.getLastD d := by
  induction l₁ generalizing d with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append, List.getLastD_cons, ih x]
    cases l₂ with
    | nil => exact absurd rfl hl₂
    | cons y ys => simp only [List.getLastD_cons]

lemma dropLast_append_singleton {α : Type*} (l : List α) (a : α) :
    (l ++ [a]).dropLast = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      rw [List.cons_append, List.cons_append]
      exact congrArg (x :: ·) ih

lemma lenSet_nonempty {c0 : ℝ} (hc0 : 0 < c0) (hc0h : c0 ≤ 1 / 2) {R : ℕ} (hR : 1 ≤ R) :
    (lenSet c0 R).Nonempty := by
  set lo := ⌈5 * (R : ℝ) / c0⌉₊
  set hi := ⌊10 * (R : ℝ) / c0⌋₊
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have h5 : (10 : ℝ) ≤ 5 * (R : ℝ) / c0 := by
    rw [le_div_iff₀ hc0]; nlinarith
  have hlo_lt : (lo : ℝ) < 5 * (R : ℝ) / c0 + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hlo1_le : lo + 1 ≤ hi := by
    refine Nat.le_floor ?_
    push_cast
    have h10 : 10 * (R : ℝ) / c0 = 2 * (5 * (R : ℝ) / c0) := by ring
    linarith
  by_cases he : Even lo
  · exact ⟨lo, mem_filter.2 ⟨mem_Icc.2 ⟨le_rfl, by omega⟩, he⟩⟩
  · have he1 : Even (lo + 1) := by
      rw [Nat.not_even_iff_odd] at he
      exact he.add_odd odd_one
    exact ⟨lo + 1, mem_filter.2 ⟨mem_Icc.2 ⟨by omega, hlo1_le⟩, he1⟩⟩

lemma lenSet_mem_bounds {c0 : ℝ} (hc0 : 0 < c0) (hc0h : c0 ≤ 1 / 2) {R m : ℕ} (hR : 1 ≤ R)
    (hm : m ∈ lenSet c0 R) :
    10 * R ≤ m ∧ (m : ℝ) ≤ 10 * (R : ℝ) / c0 ∧ 1 ≤ nbIn R m ∧ nbIn R m < nbMax c0 := by
  have hmI := (mem_Icc.1 (mem_filter.1 hm).1)
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hlo : (10 * R : ℝ) ≤ 5 * (R : ℝ) / c0 := by
    rw [le_div_iff₀ hc0]; nlinarith
  have hm10 : 10 * R ≤ m := by
    have : (10 * R : ℝ) ≤ m := hlo.trans ((Nat.le_ceil _).trans (by exact_mod_cast hmI.1))
    exact_mod_cast this
  have hmup : (m : ℝ) ≤ 10 * (R : ℝ) / c0 :=
    (by exact_mod_cast hmI.2 : (m : ℝ) ≤ (⌊10 * (R : ℝ) / c0⌋₊ : ℝ)).trans
      (Nat.floor_le (by positivity))
  have hnb1 : 1 ≤ nbIn R m := by
    unfold nbIn
    exact Nat.div_pos (by omega) (by omega)
  have hnb_lt : nbIn R m < nbMax c0 := by
    unfold nbIn nbMax
    have hm_le : m ≤ ⌈10 / c0⌉₊ * R := by
      have h1 : (m : ℝ) ≤ (⌈10 / c0⌉₊ : ℝ) * (R : ℝ) := by
        calc (m : ℝ) ≤ 10 * (R : ℝ) / c0 := hmup
          _ = (10 / c0) * (R : ℝ) := by ring
          _ ≤ (⌈10 / c0⌉₊ : ℝ) * (R : ℝ) :=
              mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)
      exact_mod_cast h1
    have hdiv : (m + R - 1) / R ≤ ⌈10 / c0⌉₊ := by
      calc (m + R - 1) / R ≤ (⌈10 / c0⌉₊ * R + (R - 1)) / R :=
            Nat.div_le_div_right (by omega)
        _ = ⌈10 / c0⌉₊ + (R - 1) / R := by
            rw [mul_comm, Nat.mul_add_div (by omega)]
        _ = ⌈10 / c0⌉₊ := by
            rw [Nat.div_eq_of_lt (by omega), add_zero]
    omega
  exact ⟨hm10, hmup, hnb1, hnb_lt⟩

lemma depSet_nonempty (R : ℕ) : (depSet R).Nonempty :=
  ⟨2 * R, mem_Icc.2 ⟨le_rfl, by omega⟩⟩

/-- Parameter space splits into length tuples and depth tables. -/
def lenParSet (c0 : ℝ) (K R : ℕ) : Finset (Fin K → ℕ) :=
  Fintype.piFinset (fun _ : Fin K => lenSet c0 R)

def depParSet (c0 : ℝ) (K R : ℕ) : Finset (Fin K → Fin (nbMax c0) → ℕ) :=
  Fintype.piFinset (fun _ : Fin K => Fintype.piFinset (fun _ : Fin (nbMax c0) => depSet R))

lemma parSet_eq_product (c0 : ℝ) (K R : ℕ) :
    parSet c0 K R = lenParSet c0 K R ×ˢ depParSet c0 K R := rfl

lemma lenParSet_nonempty {c0 : ℝ} (hc0 : 0 < c0) (hc0h : c0 ≤ 1 / 2) (K : ℕ) {R : ℕ}
    (hR : 1 ≤ R) : (lenParSet c0 K R).Nonempty :=
  Fintype.piFinset_nonempty.2 fun _ => lenSet_nonempty hc0 hc0h hR

lemma depParSet_nonempty (c0 : ℝ) (K R : ℕ) : (depParSet c0 K R).Nonempty :=
  Fintype.piFinset_nonempty.2 fun _ => Fintype.piFinset_nonempty.2 fun _ => depSet_nonempty R

lemma parSet_nonempty {c0 : ℝ} (hc0 : 0 < c0) (hc0h : c0 ≤ 1 / 2) (K : ℕ) {R : ℕ}
    (hR : 1 ≤ R) : (parSet c0 K R).Nonempty :=
  (lenParSet_nonempty hc0 hc0h K hR).product (depParSet_nonempty c0 K R)

lemma avgPar_eq_iter (c0 : ℝ) (K R : ℕ) (F : RPar K (nbMax c0) → ℝ) :
    avgPar c0 K R F = ((lenParSet c0 K R).card : ℝ)⁻¹ * ∑ ℓ ∈ lenParSet c0 K R,
      ((depParSet c0 K R).card : ℝ)⁻¹ * ∑ T ∈ depParSet c0 K R, F (ℓ, T) := by
  unfold avgPar
  rw [parSet_eq_product, Finset.card_product, Nat.cast_mul, mul_inv, Finset.sum_product]
  simp_rw [← Finset.mul_sum, mul_assoc]

lemma avgDep_coord (c0 : ℝ) (K R : ℕ) (h : Fin K) (b : Fin (nbMax c0)) (f : ℕ → ℝ) :
    ((depParSet c0 K R).card : ℝ)⁻¹ * ∑ T ∈ depParSet c0 K R, f (T h b) =
      ((depSet R).card : ℝ)⁻¹ * ∑ d0 ∈ depSet R, f d0 := by
  unfold depParSet
  rw [piFinset_avg_coord (S := fun _ : Fin K => Fintype.piFinset (fun _ : Fin (nbMax c0) => depSet R))
    (fun _ => Fintype.piFinset_nonempty.2 fun _ => depSet_nonempty R) h
    (fun g => f (g b))]
  exact piFinset_avg_coord (S := fun _ : Fin (nbMax c0) => depSet R)
    (fun _ => depSet_nonempty R) b f

/-- The list of `(block, batchInBlock)` pairs, independent of the depth table `T`. -/
def batPairs {K : ℕ} (R : ℕ) (ℓ : Fin K → ℕ) : List (Fin K × ℕ) :=
  (List.finRange K).flatMap (fun h => (List.range (nbIn R (ℓ h))).map (fun b => (h, b)))

def blkStartL {K : ℕ} (ℓ : Fin K → ℕ) (h : ℕ) : ℕ :=
  ∑ h' : Fin K, if (h' : ℕ) < h then ℓ h' else 0

lemma blkStart_eq_blkStartL {K NB : ℕ} (θ : RPar K NB) (h : ℕ) :
    blkStart θ h = blkStartL θ.1 h := rfl

def mkBat {K NB : ℕ} (R : ℕ) (θ : RPar K NB) (hb : Fin K × ℕ) : Bat :=
  ⟨hb.1, blkStart θ hb.1 + hb.2 * R, min R (θ.1 hb.1 - hb.2 * R), depAt θ R hb.1 hb.2,
    decide (hb.2 + 1 = nbIn R (θ.1 hb.1))⟩

lemma batches_eq_map_batPairs {K NB : ℕ} (R : ℕ) (θ : RPar K NB) :
    batches R θ = (batPairs R θ.1).map (mkBat R θ) := by
  unfold batches batPairs mkBat
  rw [List.map_flatMap]
  congr 1; funext h
  rw [List.map_map]; rfl

lemma nBat_eq_length_batPairs {K NB : ℕ} (R : ℕ) (θ : RPar K NB) :
    nBat R θ = (batPairs R θ.1).length := by
  unfold nBat; rw [batches_eq_map_batPairs, List.length_map]

lemma totLen_eq_sum {K NB : ℕ} (θ : RPar K NB) :
    totLen θ = ∑ h : Fin K, θ.1 h := by
  unfold totLen blkStart
  refine Finset.sum_congr rfl fun h _ => ?_
  simp [h.isLt]

lemma totLen_bounds {c0 : ℝ} (hc0 : 0 < c0) (hc0h : c0 ≤ 1 / 2) {K R : ℕ}
    (hK : 2 ≤ K) (hR : 1 ≤ R) {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) :
    1 ≤ totLen θ ∧ totLen θ ≤ Bc c0 K * R := by
  have hℓ : θ.1 ∈ lenParSet c0 K R := (mem_product.1 hθ).1
  rw [totLen_eq_sum]
  constructor
  · have h0 : Fin K := ⟨0, by omega⟩
    have hm := (lenSet_mem_bounds hc0 hc0h hR (Fintype.mem_piFinset.1 hℓ h0)).1
    have hle : θ.1 h0 ≤ ∑ h : Fin K, θ.1 h :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ h0)
    omega
  · have hreal : ((∑ h : Fin K, θ.1 h : ℕ) : ℝ) ≤ (Bc c0 K * R : ℕ) := by
      rw [Nat.cast_sum, Nat.cast_mul]
      calc ∑ h : Fin K, (θ.1 h : ℝ)
          ≤ ∑ _h : Fin K, (10 * (R : ℝ) / c0) :=
            Finset.sum_le_sum fun h _ =>
              (lenSet_mem_bounds hc0 hc0h hR (Fintype.mem_piFinset.1 hℓ h)).2.1
        _ = (K : ℝ) * (10 * (R : ℝ) / c0) := by simp
        _ ≤ (11 * (K : ℝ) / c0) * (R : ℝ) := by
            have : (0 : ℝ) ≤ (K : ℝ) * (R : ℝ) / c0 := by positivity
            linarith [show (K : ℝ) * (10 * (R : ℝ) / c0) = 10 * ((K : ℝ) * (R : ℝ) / c0) by ring,
              show (11 * (K : ℝ) / c0) * (R : ℝ) = 11 * ((K : ℝ) * (R : ℝ) / c0) by ring]
        _ ≤ (Bc c0 K : ℝ) * (R : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg R)
            unfold Bc
            have := Nat.le_ceil (11 * (K : ℝ) / c0)
            push_cast; linarith
    exact_mod_cast hreal

lemma batPairs_mem_spec {K : ℕ} {R : ℕ} {ℓ : Fin K → ℕ} {hb : Fin K × ℕ}
    (h : hb ∈ batPairs R ℓ) : hb.2 < nbIn R (ℓ hb.1) := by
  unfold batPairs at h
  rw [List.mem_flatMap] at h
  obtain ⟨h', -, h2⟩ := h
  rw [List.mem_map] at h2
  obtain ⟨b, hb', heq⟩ := h2
  cases heq
  exact List.mem_range.1 hb'

lemma batAt_eq_mkBat {K NB : ℕ} (R : ℕ) (θ : RPar K NB) {k : ℕ} (hk : k < nBat R θ) :
    batAt R θ k = mkBat R θ ((batPairs R θ.1)[k]'(by rwa [← nBat_eq_length_batPairs R θ])) := by
  unfold batAt
  rw [List.getD_eq_getElem _ _ hk]
  simp only [batches_eq_map_batPairs, List.getElem_map]

lemma batAt_start_indep {K NB : ℕ} (R : ℕ) (ℓ : Fin K → ℕ) (T₁ T₂ : Fin K → Fin NB → ℕ) (k : ℕ) :
    (batAt R (ℓ, T₁) k).start = (batAt R (ℓ, T₂) k).start ∧
    (batAt R (ℓ, T₁) k).len = (batAt R (ℓ, T₂) k).len ∧
    (batAt R (ℓ, T₁) k).blk = (batAt R (ℓ, T₂) k).blk := by
  by_cases hk : k < (batPairs R ℓ).length
  · have h1 : k < nBat R (ℓ, T₁) := by rwa [nBat_eq_length_batPairs]
    have h2 : k < nBat R (ℓ, T₂) := by rwa [nBat_eq_length_batPairs]
    rw [batAt_eq_mkBat R (ℓ, T₁) h1, batAt_eq_mkBat R (ℓ, T₂) h2]
    simp [mkBat, blkStart]
  · have h1 : ¬ k < nBat R (ℓ, T₁) := by rwa [nBat_eq_length_batPairs]
    have h2 : ¬ k < nBat R (ℓ, T₂) := by rwa [nBat_eq_length_batPairs]
    unfold batAt
    rw [List.getD_eq_default _ _ (Nat.le_of_not_lt h1),
      List.getD_eq_default _ _ (Nat.le_of_not_lt h2)]
    simp [totLen, blkStart]

lemma batOf_indep {K NB : ℕ} (R : ℕ) (ℓ : Fin K → ℕ) (T₁ T₂ : Fin K → Fin NB → ℕ) (s : ℕ) :
    batOf R (ℓ, T₁) s = batOf R (ℓ, T₂) s := by
  unfold batOf
  congr 1
  rw [batches_eq_map_batPairs, batches_eq_map_batPairs, List.filter_map, List.filter_map,
    List.length_map, List.length_map]
  congr 2

lemma blkStartL_succ {K : ℕ} (ℓ : Fin K → ℕ) (h : Fin K) :
    blkStartL ℓ ((h : ℕ) + 1) = blkStartL ℓ (h : ℕ) + ℓ h := by
  unfold blkStartL
  have e : ∀ h' : Fin K, (if (h' : ℕ) < (h : ℕ) + 1 then ℓ h' else 0) =
      (if (h' : ℕ) < (h : ℕ) then ℓ h' else 0) + (if h' = h then ℓ h' else 0) := by
    intro h'
    by_cases h1 : h' = h
    · subst h1; simp
    · have hne : (h' : ℕ) ≠ (h : ℕ) := fun he => h1 (Fin.ext he)
      by_cases h2 : (h' : ℕ) < (h : ℕ)
      · rw [if_pos (by omega), if_pos h2, if_neg h1, add_zero]
      · rw [if_neg (by omega), if_neg h2, if_neg h1, add_zero]
  simp_rw [e, Finset.sum_add_distrib]
  simp

lemma blkStartL_zero {K : ℕ} (ℓ : Fin K → ℕ) : blkStartL ℓ 0 = 0 := by
  simp [blkStartL]

/-- Helper for contiguous intervals: a list of `(start, len)` intervals tiling `[a, b)` cleanly. -/
lemma flatMap_tiling {K : ℕ} (R : ℕ) (hR : 1 ≤ R) (ℓ : Fin K → ℕ) (hℓpos : ∀ h, 1 ≤ ℓ h) :
    ∀ k (hk : k < (batPairs R ℓ).length),
      let p := (batPairs R ℓ)[k]'hk
      1 ≤ min R (ℓ p.1 - p.2 * R) ∧ min R (ℓ p.1 - p.2 * R) ≤ R ∧
      (∀ (hk' : k + 1 < (batPairs R ℓ).length),
        let p' := (batPairs R ℓ)[k + 1]'hk'
        blkStartL ℓ p'.1 + p'.2 * R = blkStartL ℓ p.1 + p.2 * R + min R (ℓ p.1 - p.2 * R)) ∧
      (k + 1 = (batPairs R ℓ).length →
        blkStartL ℓ p.1 + p.2 * R + min R (ℓ p.1 - p.2 * R) = blkStartL ℓ K) := by
  have hseg : ∀ (n : ℕ) (hn : n ≤ K) (L : List (Fin K × ℕ)),
      L = ((List.finRange K).take n).flatMap (fun h => (List.range (nbIn R (ℓ h))).map (fun b => (h, b))) →
      ∀ k (hk : k < L.length),
        let p := L[k]'hk
        1 ≤ min R (ℓ p.1 - p.2 * R) ∧ min R (ℓ p.1 - p.2 * R) ≤ R ∧
        (∀ (hk' : k + 1 < L.length),
          let p' := L[k + 1]'hk'
          blkStartL ℓ p'.1 + p'.2 * R = blkStartL ℓ p.1 + p.2 * R + min R (ℓ p.1 - p.2 * R)) ∧
        (k + 1 = L.length →
          blkStartL ℓ p.1 + p.2 * R + min R (ℓ p.1 - p.2 * R) = blkStartL ℓ n) := by
    intro n
    induction n with
    | zero =>
      intro _ L hL k hk; subst hL; simp at hk
    | succ m ih =>
      intro hsm L hL
      have hm : m ≤ K := by omega
      set fm : Fin K := ⟨m, hsm⟩
      set Lprev := ((List.finRange K).take m).flatMap (fun h => (List.range (nbIn R (ℓ h))).map (fun b => (h, b)))
      set Lcur := (List.range (nbIn R (ℓ fm))).map (fun b => (fm, b))
      have htake : (List.finRange K).take (m + 1) = (List.finRange K).take m ++ [fm] := by
        rw [List.take_succ_eq_append_getElem (by simp; omega)]
        simp [fm]
      have hL_eq : L = Lprev ++ Lcur := by
        rw [hL, htake, List.flatMap_append, List.flatMap_singleton]
      subst hL_eq
      have hih := ih hm Lprev rfl
      have hnb_pos : 1 ≤ nbIn R (ℓ fm) := by
        unfold nbIn; exact Nat.div_pos (by have := hℓpos fm; omega) (by omega)
      have hcur_len : Lcur.length = nbIn R (ℓ fm) := by simp [Lcur]
      have hcur_elem : ∀ j (hj : j < Lcur.length), Lcur[j]'hj = (fm, j) := by
        intro j hj; simp [Lcur]
      have hcur_bounds : ∀ j < nbIn R (ℓ fm),
          j * R < ℓ fm ∧ (j + 1 = nbIn R (ℓ fm) → ℓ fm - j * R ≤ R) ∧
          (j + 1 < nbIn R (ℓ fm) → R ≤ ℓ fm - j * R) := by
        intro j hj
        have hfm1 : 1 ≤ ℓ fm := hℓpos fm
        unfold nbIn at hj
        have h1 : j * R + 1 ≤ ℓ fm := by
          have : j + 1 ≤ (ℓ fm + R - 1) / R := hj
          have hle : (j + 1) * R ≤ ℓ fm + R - 1 :=
            (Nat.mul_le_mul_right R this).trans (Nat.div_mul_le_self (ℓ fm + R - 1) R)
          have heq : (j + 1) * R = j * R + R := by ring
          omega
        refine ⟨by omega, fun heq => ?_, fun hlt => ?_⟩
        · unfold nbIn at heq
          have hlt' : ℓ fm + R - 1 < (j + 1) * R + R := by
            have := Nat.lt_div_mul_add (a := ℓ fm + R - 1) (b := R) (by omega)
            rwa [← heq] at this
          have hexp : (j + 1) * R + R = j * R + R + R := by ring
          omega
        · unfold nbIn at hlt
          have hle : (j + 2) * R ≤ ℓ fm + R - 1 :=
            (Nat.mul_le_mul_right R (by omega : j + 2 ≤ (ℓ fm + R - 1) / R)).trans
              (Nat.div_mul_le_self (ℓ fm + R - 1) R)
          have hexp : (j + 2) * R = j * R + R + R := by ring
          omega
      intro k hk
      by_cases hkp : k < Lprev.length
      · have heq : (Lprev ++ Lcur)[k]'hk = Lprev[k]'hkp := List.getElem_append_left hkp
        obtain ⟨h1, h2, h3, h4⟩ := hih k hkp
        refine ⟨by rw [heq]; exact h1, by rw [heq]; exact h2, fun hk' => ?_, fun hlast => ?_⟩
        · by_cases hkp' : k + 1 < Lprev.length
          · rw [List.getElem_append_left hkp', heq]
            exact h3 hkp'
          · have hk_end : k + 1 = Lprev.length := by omega
            have h0lt : 0 < Lcur.length := by omega
            rw [List.getElem_append_right (by omega), heq]
            have hsub : k + 1 - Lprev.length = 0 := by omega
            simp only [hsub, hcur_elem 0 h0lt, zero_mul, add_zero]
            exact (h4 hk_end).symm
        · simp only [List.length_append] at hlast; omega
      · have hj : k - Lprev.length < Lcur.length := by
          simp only [List.length_append] at hk; omega
        have heq : (Lprev ++ Lcur)[k]'hk = (fm, k - Lprev.length) := by
          rw [List.getElem_append_right (by omega), hcur_elem _ hj]
        set j := k - Lprev.length
        have hjnb : j < nbIn R (ℓ fm) := by omega
        obtain ⟨hb1, hb2, hb3⟩ := hcur_bounds j hjnb
        refine ⟨by rw [heq]; simp; omega, by rw [heq]; simp, fun hk' => ?_, fun hlast => ?_⟩
        · have hj' : k + 1 - Lprev.length < Lcur.length := by
            simp only [List.length_append] at hk'; omega
          have heq' : (Lprev ++ Lcur)[k + 1]'hk' = (fm, j + 1) := by
            rw [List.getElem_append_right (by omega), hcur_elem _ hj']
            congr 1; omega
          rw [heq, heq']
          have hmin : min R (ℓ fm - j * R) = R := min_eq_left (hb3 (by omega))
          simp only [hmin]
          ring
        · rw [heq]
          have hjeq : j + 1 = nbIn R (ℓ fm) := by
            simp only [List.length_append, hcur_len] at hlast; omega
          have hmin : min R (ℓ fm - j * R) = ℓ fm - j * R := min_eq_right (hb2 hjeq)
          simp only [hmin]
          have hblk := blkStartL_succ ℓ fm
          simp only [fm] at hblk hb1 ⊢
          omega
  exact hseg K le_rfl (batPairs R ℓ) (by unfold batPairs; rw [List.take_of_length_le (by simp)])

lemma batAt_tiling {c0 : ℝ} (hc0 : 0 < c0) (hc0h : c0 ≤ 1 / 2) {K R : ℕ}
    (hK : 2 ≤ K) (hR : 1 ≤ R) {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) :
    (∀ k < nBat R θ, 1 ≤ (batAt R θ k).len ∧ (batAt R θ k).len ≤ R) ∧
    (0 < nBat R θ → (batAt R θ 0).start = 0) ∧
    (∀ k, k + 1 < nBat R θ → (batAt R θ (k + 1)).start = (batAt R θ k).start + (batAt R θ k).len) ∧
    (0 < nBat R θ → (batAt R θ (nBat R θ - 1)).start + (batAt R θ (nBat R θ - 1)).len = totLen θ) ∧
    0 < nBat R θ := by
  have hℓ : θ.1 ∈ lenParSet c0 K R := (mem_product.1 hθ).1
  have hℓpos : ∀ h : Fin K, 1 ≤ θ.1 h := fun h => by
    have := (lenSet_mem_bounds hc0 hc0h hR (Fintype.mem_piFinset.1 hℓ h)).1; omega
  have htile := flatMap_tiling R hR θ.1 hℓpos
  have hnBat_pos : 0 < nBat R θ := by
    rw [nBat_eq_length_batPairs]
    unfold batPairs
    rw [List.length_flatMap]
    have h0 : (⟨0, by omega⟩ : Fin K) ∈ List.finRange K := List.mem_finRange _
    have hnb : 1 ≤ nbIn R (θ.1 ⟨0, by omega⟩) :=
      (lenSet_mem_bounds hc0 hc0h hR (Fintype.mem_piFinset.1 hℓ ⟨0, by omega⟩)).2.2.1
    have hmem : nbIn R (θ.1 ⟨0, by omega⟩) ∈
        (List.finRange K).map (fun h => ((List.range (nbIn R (θ.1 h))).map (fun b => (h, b))).length) :=
      List.mem_map.2 ⟨⟨0, by omega⟩, h0, by simp⟩
    have hle := list_mem_le_sum hmem
    omega
  refine ⟨fun k hk => ?_, fun _ => ?_, fun k hk => ?_, fun _ => ?_, hnBat_pos⟩
  · have hkl : k < (batPairs R θ.1).length := by rwa [← nBat_eq_length_batPairs]
    rw [batAt_eq_mkBat R θ hk]
    exact ⟨(htile k hkl).1, (htile k hkl).2.1⟩
  · have h0lt : 0 < (batPairs R θ.1).length := by rwa [← nBat_eq_length_batPairs]
    rw [batAt_eq_mkBat R θ hnBat_pos]
    have h0eq : (batPairs R θ.1)[0]'h0lt = (⟨0, by omega⟩, 0) := by
      have hfin : List.finRange K = ⟨0, by omega⟩ :: (List.finRange K).tail := by
        cases hL : List.finRange K with
        | nil => have := congrArg List.length hL; simp at this; omega
        | cons a tl =>
          have ha : a = (List.finRange K)[0]'(by simp; omega) := by simp [hL]
          simp at ha; subst ha; rfl
      have hnb : 1 ≤ nbIn R (θ.1 ⟨0, by omega⟩) :=
        (lenSet_mem_bounds hc0 hc0h hR (Fintype.mem_piFinset.1 hℓ ⟨0, by omega⟩)).2.2.1
      have hr : List.range (nbIn R (θ.1 ⟨0, by omega⟩)) = 0 :: (List.range (nbIn R (θ.1 ⟨0, by omega⟩))).tail := by
        cases hR' : List.range (nbIn R (θ.1 ⟨0, by omega⟩)) with
        | nil => have := congrArg List.length hR'; simp at this; omega
        | cons a tl =>
          have ha : a = (List.range (nbIn R (θ.1 ⟨0, by omega⟩)))[0]'(by simp; omega) := by simp [hR']
          simp at ha; subst ha; rfl
      have hq0 : (batPairs R θ.1)[0]? = some (⟨0, by omega⟩, 0) := by
        unfold batPairs
        rw [hfin, List.flatMap_cons, hr, List.map_cons, List.cons_append]
        rfl
      rw [List.getElem?_eq_getElem h0lt] at hq0
      exact Option.some.inj hq0
    simp [mkBat, h0eq, blkStart]
  · have hk1 : k < nBat R θ := by omega
    have hkl : k < (batPairs R θ.1).length := by rwa [← nBat_eq_length_batPairs]
    have hkl' : k + 1 < (batPairs R θ.1).length := by rwa [← nBat_eq_length_batPairs]
    rw [batAt_eq_mkBat R θ hk, batAt_eq_mkBat R θ hk1]
    exact (htile k hkl).2.2.1 hkl'
  · have hk1 : nBat R θ - 1 < nBat R θ := by omega
    have hkl : nBat R θ - 1 < (batPairs R θ.1).length := by rwa [← nBat_eq_length_batPairs]
    rw [batAt_eq_mkBat R θ hk1]
    have heq := (htile (nBat R θ - 1) hkl).2.2.2 (by rw [nBat_eq_length_batPairs] at hnBat_pos ⊢; omega)
    exact heq

lemma batAt_start_strictMono {c0 : ℝ} (hc0 : 0 < c0) (hc0h : c0 ≤ 1 / 2) {K R : ℕ}
    (hK : 2 ≤ K) (hR : 1 ≤ R) {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {k₁ k₂ : ℕ} (hlt : k₁ < k₂) (hk₂ : k₂ < nBat R θ) :
    (batAt R θ k₁).start < (batAt R θ k₂).start := by
  obtain ⟨hlen, -, hsucc, -, -⟩ := batAt_tiling hc0 hc0h hK hR hθ
  induction k₂ with
  | zero => omega
  | succ m ih =>
    have hstep := hsucc m hk₂
    have hm1 := (hlen m (by omega)).1
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hlt) with h' | rfl
    · have := ih h' (by omega); omega
    · omega

lemma batAt_start_add_len_le {c0 : ℝ} (hc0 : 0 < c0) (hc0h : c0 ≤ 1 / 2) {K R : ℕ}
    (hK : 2 ≤ K) (hR : 1 ≤ R) {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {k : ℕ} (hk : k < nBat R θ) :
    (batAt R θ k).start + (batAt R θ k).len ≤ totLen θ := by
  obtain ⟨hlen, -, hsucc, hend, hpos⟩ := batAt_tiling hc0 hc0h hK hR hθ
  by_cases hlast : k + 1 = nBat R θ
  · have : k = nBat R θ - 1 := by omega
    subst this; exact (hend hpos).le
  · have hlt : k + 1 < nBat R θ := by omega
    rw [← hsucc k hlt]
    by_cases h2 : k + 1 = nBat R θ - 1
    · rw [h2]; have := hend hpos; omega
    · have hst := batAt_start_strictMono hc0 hc0h hK hR hθ (k₁ := k + 1) (k₂ := nBat R θ - 1)
        (by omega) (by omega)
      have := hend hpos; omega

lemma batOf_eq_of_mem {c0 : ℝ} (hc0 : 0 < c0) (hc0h : c0 ≤ 1 / 2) {K R : ℕ}
    (hK : 2 ≤ K) (hR : 1 ≤ R) {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {k s : ℕ} (hk : k < nBat R θ)
    (hs1 : (batAt R θ k).start ≤ s) (hs2 : s < (batAt R θ k).start + (batAt R θ k).len) :
    batOf R θ s = k := by
  obtain ⟨hlen, h0, hsucc, hend, hpos⟩ := batAt_tiling hc0 hc0h hK hR hθ
  have hlen_filt : ((batches R θ).filter (fun B => decide (B.start ≤ s))).length = k + 1 := by
    have heq : (batches R θ).filter (fun B => decide (B.start ≤ s)) =
        ((List.range (nBat R θ)).filter (fun j => decide ((batAt R θ j).start ≤ s))).map
          (batAt R θ) := by
      have hb : batches R θ = (List.range (nBat R θ)).map (batAt R θ) := by
        refine List.ext_getElem (by simp [nBat]) fun j hj1 hj2 => ?_
        simp only [List.getElem_map, List.getElem_range]
        unfold batAt
        exact (List.getD_eq_getElem _ _ hj1).symm
      rw [hb, List.filter_map]; rfl
    rw [heq, List.length_map]
    have hfilt : (List.range (nBat R θ)).filter (fun j => decide ((batAt R θ j).start ≤ s)) =
        List.range (k + 1) := by
      have hrange : List.range (nBat R θ) =
          List.range (k + 1) ++ ((List.range (nBat R θ - (k + 1))).map ((k + 1) + ·)) := by
        rw [← List.range_add]; congr 1; omega
      rw [hrange, List.filter_append]
      have hleft : (List.range (k + 1)).filter (fun j => decide ((batAt R θ j).start ≤ s)) =
          List.range (k + 1) := by
        rw [List.filter_eq_self]
        intro j hj
        rw [List.mem_range] at hj
        simp only [decide_eq_true_eq]
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hj) with hlt | rfl
        · exact (batAt_start_strictMono hc0 hc0h hK hR hθ hlt hk).le.trans hs1
        · exact hs1
      have hright : ((List.range (nBat R θ - (k + 1))).map ((k + 1) + ·)).filter
          (fun j => decide ((batAt R θ j).start ≤ s)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro j hj
        rw [List.mem_map] at hj
        obtain ⟨m, hm, rfl⟩ := hj
        rw [List.mem_range] at hm
        simp only [decide_eq_true_eq, not_le]
        have hst1 : (batAt R θ (k + 1)).start = (batAt R θ k).start + (batAt R θ k).len :=
          hsucc k (by omega)
        rcases Nat.eq_zero_or_pos m with rfl | hmpos
        · simp only [add_zero]; omega
        · have := batAt_start_strictMono hc0 hc0h hK hR hθ (k₁ := k + 1) (k₂ := (k + 1) + m)
            (by omega) (by omega)
          omega
      rw [hleft, hright, List.append_nil]
    rw [hfilt, List.length_range]
  unfold batOf
  rw [hlen_filt]
  omega

lemma batOf_totLen {c0 : ℝ} (hc0 : 0 < c0) (hc0h : c0 ≤ 1 / 2) {K R : ℕ}
    (hK : 2 ≤ K) (hR : 1 ≤ R) {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) :
    batOf R θ (totLen θ) = nBat R θ - 1 := by
  have hfilt : (batches R θ).filter (fun B => decide (B.start ≤ totLen θ)) = batches R θ := by
    rw [List.filter_eq_self]
    intro B hB
    rw [List.mem_iff_getElem] at hB
    obtain ⟨k, hk, rfl⟩ := hB
    simp only [decide_eq_true_eq]
    have hkn : k < nBat R θ := hk
    have heq : (batches R θ)[k]'hk = batAt R θ k := (List.getD_eq_getElem _ _ hk).symm
    rw [heq]
    have := batAt_start_add_len_le hc0 hc0h hK hR hθ hkn
    omega
  unfold batOf nBat
  rw [hfilt]

lemma batOf_spec_Icc {c0 : ℝ} (hc0 : 0 < c0) (hc0h : c0 ≤ 1 / 2) {K R : ℕ}
    (hK : 2 ≤ K) (hR : 1 ≤ R) {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {k s : ℕ} (hk : k < nBat R θ)
    (hs : s ∈ Icc (batAt R θ k).start ((batAt R θ k).start + (batAt R θ k).len)) :
    batOf R θ s < nBat R θ ∧
    (batAt R θ (batOf R θ s)).start ≤ s ∧
    s - (batAt R θ (batOf R θ s)).start ≤ R ∧
    (k = batOf R θ s ∨ k + 1 = batOf R θ s) := by
  obtain ⟨hlen, -, hsucc, hend, hpos⟩ := batAt_tiling hc0 hc0h hK hR hθ
  obtain ⟨hs1, hs2⟩ := mem_Icc.1 hs
  rcases Nat.lt_or_eq_of_le hs2 with hlt | rfl
  · have hb := batOf_eq_of_mem hc0 hc0h hK hR hθ hk hs1 hlt
    rw [hb]
    have hl := (hlen k hk).2
    exact ⟨hk, hs1, by omega, Or.inl rfl⟩
  · by_cases hnext : k + 1 < nBat R θ
    · have hst := hsucc k hnext
      have hl1 := (hlen (k + 1) hnext).1
      have hb := batOf_eq_of_mem hc0 hc0h hK hR hθ hnext (by rw [hst]) (by rw [hst]; omega)
      rw [hb]
      exact ⟨hnext, by rw [hst], by rw [hst]; omega, Or.inr rfl⟩
    · have hkeq : k = nBat R θ - 1 := by omega
      have htot : (batAt R θ k).start + (batAt R θ k).len = totLen θ := by
        rw [hkeq]; exact hend hpos
      rw [htot, batOf_totLen hc0 hc0h hK hR hθ, ← hkeq]
      have hl := (hlen k hk).2
      exact ⟨hk, by rw [← htot]; exact Nat.le_add_right _ _, by rw [← htot]; omega, Or.inl rfl⟩

/-! ## Section 3: `rtPre`, `greenLen`, `bPlus`, and `FullBall` tree geometry -/

section graph_geom

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma rtPre_mem_props {a₀ x : V} {t : ℕ} {u : List V} (hu : u ∈ rtPre G a₀ x t) :
    u.head? = some x ∧ u.Nodup ∧ u.IsChain G.Adj ∧ u.length = t + 1 ∧ a₀ ∉ u := by
  unfold rtPre at hu
  rw [mem_filter, Walks.mem_pfrom] at hu
  exact ⟨hu.1.1, hu.1.2.1, hu.1.2.2, hu.2.1, hu.2.2⟩

lemma rtPre_getLastD_eq_vtx {a₀ x : V} {t : ℕ} {u : List V} (hu : u ∈ rtPre G a₀ x t) :
    u.getLastD x = vtx x u t := by
  have hp := rtPre_mem_props G hu
  have hne : u ≠ [] := by intro h; simp [h] at hp
  rw [getLastD_eq_getLast _ hne, List.getLast_eq_getElem]
  unfold vtx
  rw [List.getD_eq_getElem _ _ (by omega)]
  congr 1; omega

lemma rtPre_vtx_eq_getElem {a₀ x : V} {t s : ℕ} {u : List V} (hu : u ∈ rtPre G a₀ x t)
    (hs : s ≤ t) : vtx x u s = u[s]'(by have := (rtPre_mem_props G hu).2.2.2.1; omega) := by
  unfold vtx
  rw [List.getD_eq_getElem]

lemma rtPre_prd_eq {a₀ x : V} {t s : ℕ} {u : List V} (hu : u ∈ rtPre G a₀ x t)
    (hs : s ≤ t) :
    (s = 0 → prd a₀ u s = a₀) ∧
    (1 ≤ s → prd a₀ u s = u[s - 1]'(by have := (rtPre_mem_props G hu).2.2.2.1; omega)) := by
  refine ⟨fun h => by simp [prd, h], fun h => ?_⟩
  unfold prd
  rw [if_neg (by omega), List.getD_eq_getElem]

lemma rtPre_adj_prd_vtx {a₀ x : V} (hax : G.Adj a₀ x) {t s : ℕ} {u : List V}
    (hu : u ∈ rtPre G a₀ x t) (hs : s ≤ t) :
    G.Adj (prd a₀ u s) (vtx x u s) := by
  have hp := rtPre_mem_props G hu
  rw [rtPre_vtx_eq_getElem G hu hs]
  rcases Nat.eq_zero_or_pos s with rfl | hpos
  · rw [(rtPre_prd_eq G hu hs).1 rfl]
    have h0 : u[0]'(by omega) = x := by
      have := hp.1; rw [List.head?_eq_getElem?] at this
      rw [List.getElem?_eq_getElem (by omega)] at this
      exact Option.some.inj this
    rw [h0]; exact hax
  · rw [(rtPre_prd_eq G hu hs).2 hpos]
    have hch := List.isChain_iff_getElem.1 hp.2.2.1 (s - 1) (by omega)
    simpa [show s - 1 + 1 = s by omega] using hch

lemma rtPre_take_mem {a₀ x : V} {t s : ℕ} {u : List V} (hu : u ∈ rtPre G a₀ x t)
    (hs : s ≤ t) : u.take (s + 1) ∈ rtPre G a₀ x s := by
  have hp := rtPre_mem_props G hu
  unfold rtPre
  rw [mem_filter, Walks.mem_pfrom]
  refine ⟨⟨?_, hp.2.1.sublist (List.take_sublist _ _), hp.2.2.1.take _⟩,
    by rw [List.length_take]; omega, fun h => hp.2.2.2.2 (List.mem_of_mem_take h)⟩
  rw [List.head?_take, if_neg (by omega)]; exact hp.1

lemma card_kidsF_le {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d + 1) {p z : V} (hpz : G.Adj p z) :
    (kidsF G p z).card ≤ d := by
  unfold kidsF
  have hmem : p ∈ G.neighborFinset z := (G.mem_neighborFinset z p).2 hpz.symm
  rw [Finset.card_erase_of_mem hmem, SimpleGraph.card_neighborFinset_eq_degree]
  have := hdeg z; omega

lemma card_rtPre_ext_le {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d + 1) {a₀ x : V} (hax : G.Adj a₀ x) :
    ∀ (k s : ℕ) (u₀ : List V), u₀ ∈ rtPre G a₀ x s →
      ((rtPre G a₀ x (s + k)).filter (fun u => u.take (s + 1) = u₀)).card ≤ d ^ k := by
  intro k
  induction k with
  | zero =>
    intro s u₀ hu₀
    have hsub : (rtPre G a₀ x (s + 0)).filter (fun u => u.take (s + 1) = u₀) ⊆ {u₀} := by
      intro u hu
      rw [mem_filter] at hu
      have hlen := (rtPre_mem_props G hu.1).2.2.2.1
      have : u.take (s + 1) = u := List.take_of_length_le (by omega)
      rw [mem_singleton, ← hu.2, this]
    exact (Finset.card_le_card hsub).trans (by simp)
  | succ k ih =>
    intro s u₀ hu₀
    set F := (rtPre G a₀ x (s + (k + 1))).filter (fun u => u.take (s + 1) = u₀)
    set Gset := (rtPre G a₀ x (s + k)).filter (fun u => u.take (s + 1) = u₀)
    have hmap : ∀ u ∈ F, u.dropLast ∈ Gset := by
      intro u hu
      rw [mem_filter] at hu ⊢
      have hp := rtPre_mem_props G hu.1
      have hdl : u.dropLast = u.take (s + k + 1) := by
        rw [List.dropLast_eq_take]; congr 1; omega
      rw [hdl]
      refine ⟨rtPre_take_mem G hu.1 (by omega), ?_⟩
      rw [List.take_take, min_eq_left (by omega)]
      exact hu.2
    have hfib : ∀ u' ∈ Gset, (F.filter (fun u => u.dropLast = u')).card ≤ d := by
      intro u' hu'
      have hu'r : u' ∈ rtPre G a₀ x (s + k) := (mem_filter.1 hu').1
      have hp' := rtPre_mem_props G hu'r
      have hadj := rtPre_adj_prd_vtx G hax hu'r le_rfl
      set p := prd a₀ u' (s + k)
      set z := vtx x u' (s + k)
      have hinj : (F.filter (fun u => u.dropLast = u')).card ≤ (kidsF G p z).card := by
        refine Finset.card_le_card_of_injOn (fun u => u.getLastD x) ?_ ?_
        · intro u hu
          rw [Finset.mem_coe, mem_filter, mem_filter] at hu
          obtain ⟨⟨hur, -⟩, hdl⟩ := hu
          have hpu := rtPre_mem_props G hur
          have hne : u ≠ [] := by intro h; simp [h] at hpu
          have hu_eq : u = u' ++ [u.getLastD x] := by
            rw [← hdl, getLastD_eq_getLast _ hne, List.dropLast_append_getLast hne]
          have hch := List.isChain_iff_getElem.1 hpu.2.2.1 (s + k) (by omega)
          have hlast_eq : u[s + k + 1]'(by omega) = u.getLastD x := by
            rw [getLastD_eq_getLast _ hne, List.getLast_eq_getElem]; congr 1; omega
          have hz_eq : u[s + k]'(by omega) = z := by
            have hopt : u[s + k]? = u'[s + k]? := by
              rw [hu_eq, List.getElem?_append_left (by omega : s + k < u'.length)]
            rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hopt
            exact (Option.some.inj hopt).trans (rtPre_vtx_eq_getElem G hu'r le_rfl).symm
          rw [hz_eq, hlast_eq] at hch
          refine mem_erase.2 ⟨?_, (G.mem_neighborFinset z _).2 hch⟩
          intro hpeq
          dsimp only at hpeq
          rcases Nat.eq_zero_or_pos (s + k) with h0 | hpos
          · have : p = a₀ := (rtPre_prd_eq G hu'r le_rfl).1 h0
            rw [this] at hpeq
            exact hpu.2.2.2.2 (hpeq ▸ getLastD_mem_of_ne_nil hne)
          · have : p = u'[s + k - 1]'(by omega) := (rtPre_prd_eq G hu'r le_rfl).2 hpos
            have hmem' : u.getLastD x ∈ u' := by
              rw [hpeq, this]; exact List.getElem_mem _
            rw [hu_eq, List.nodup_append] at hpu
            exact hpu.2.1.2.2 (u.getLastD x) hmem' (u.getLastD x) (List.mem_singleton_self _) rfl
        · intro u₁ hu₁ u₂ hu₂ hEq
          dsimp only at hEq
          rw [Finset.mem_coe, mem_filter, mem_filter] at hu₁ hu₂
          have hne₁ : u₁ ≠ [] := by intro h; have := (rtPre_mem_props G hu₁.1.1).2.2.2.1; simp [h] at this
          have hne₂ : u₂ ≠ [] := by intro h; have := (rtPre_mem_props G hu₂.1.1).2.2.2.1; simp [h] at this
          calc u₁ = u₁.dropLast ++ [u₁.getLastD x] := by
                rw [getLastD_eq_getLast _ hne₁, List.dropLast_append_getLast hne₁]
            _ = u₂.dropLast ++ [u₂.getLastD x] := by rw [hu₁.2, hu₂.2, hEq]
            _ = u₂ := by rw [getLastD_eq_getLast _ hne₂, List.dropLast_append_getLast hne₂]
      exact hinj.trans (card_kidsF_le G hdeg hadj)
    have hsum : F.card = ∑ u' ∈ Gset, (F.filter (fun u => u.dropLast = u')).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext u; simp only [mem_biUnion, mem_filter]
        exact ⟨fun hu => ⟨u.dropLast, hmap u hu, hu, rfl⟩, fun ⟨_, _, hu, _⟩ => hu⟩
      · intro u₁ _ u₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro u hu₁ hu₂
        exact hne ((mem_filter.1 hu₁).2.symm.trans (mem_filter.1 hu₂).2)
    calc F.card = ∑ u' ∈ Gset, (F.filter (fun u => u.dropLast = u')).card := hsum
      _ ≤ ∑ _u' ∈ Gset, d := Finset.sum_le_sum hfib
      _ = Gset.card * d := by simp
      _ ≤ d ^ k * d := Nat.mul_le_mul_right d (ih s u₀ hu₀)
      _ = d ^ (k + 1) := by rw [pow_succ]

lemma sum_rtPre_wt_le_one {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {a₀ x : V} (hax : G.Adj a₀ x) (t : ℕ) :
    ∑ _u ∈ rtPre G a₀ x t, ((d : ℝ)⁻¹) ^ t ≤ 1 := by
  have hx0 : [x] ∈ rtPre G a₀ x 0 := by
    unfold rtPre; rw [mem_filter, Walks.mem_pfrom]
    exact ⟨⟨rfl, List.nodup_singleton x, List.isChain_singleton x⟩, rfl,
      fun h => G.ne_of_adj hax (List.mem_singleton.1 h)⟩
  have hfilt : (rtPre G a₀ x (0 + t)).filter (fun u => u.take 1 = [x]) = rtPre G a₀ x t := by
    ext u
    simp only [zero_add, mem_filter, and_iff_left_iff_imp]
    intro hu
    have hp := rtPre_mem_props G hu
    cases u with
    | nil => simp at hp
    | cons a tl => simp at hp; have h1 := hp.1; subst h1; rfl
  have hcard : (rtPre G a₀ x t).card ≤ d ^ t := by
    rw [← hfilt]; exact card_rtPre_ext_le G hdeg hax t 0 [x] hx0
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  rw [Finset.sum_const, nsmul_eq_mul]
  calc ((rtPre G a₀ x t).card : ℝ) * ((d : ℝ)⁻¹) ^ t
      ≤ ((d ^ t : ℕ) : ℝ) * ((d : ℝ)⁻¹) ^ t :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = 1 := by rw [Nat.cast_pow, inv_pow, mul_inv_cancel₀ (pow_ne_zero t hd0.ne')]

lemma sum_rtPre_take_le {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {a₀ x : V} (hax : G.Adj a₀ x) {s t : ℕ} (hst : s ≤ t) (F : List V → ℝ)
    (hF : ∀ u, 0 ≤ F u) :
    ∑ u ∈ rtPre G a₀ x t, ((d : ℝ)⁻¹) ^ t * F (u.take (s + 1)) ≤
      ∑ u₀ ∈ rtPre G a₀ x s, ((d : ℝ)⁻¹) ^ s * F u₀ := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  rw [← Finset.sum_fiberwise_of_maps_to (s := rtPre G a₀ x t) (t := rtPre G a₀ x s)
    (g := fun u => u.take (s + 1)) (fun u hu => rtPre_take_mem G hu hst)]
  refine Finset.sum_le_sum fun u₀ hu₀ => ?_
  have e : ∑ u ∈ (rtPre G a₀ x t).filter (fun u => u.take (s + 1) = u₀),
      ((d : ℝ)⁻¹) ^ t * F (u.take (s + 1)) =
      (((rtPre G a₀ x t).filter (fun u => u.take (s + 1) = u₀)).card : ℝ) *
        (((d : ℝ)⁻¹) ^ t * F u₀) := by
    rw [Finset.sum_congr rfl (fun u hu => by rw [(mem_filter.1 hu).2]), Finset.sum_const,
      nsmul_eq_mul]
  rw [e]
  have hcard : ((rtPre G a₀ x t).filter (fun u => u.take (s + 1) = u₀)).card ≤ d ^ (t - s) := by
    have ht : s + (t - s) = t := by omega
    simpa [ht] using card_rtPre_ext_le G hdeg hax (t - s) s u₀ hu₀
  have hpow : ((d ^ (t - s) : ℕ) : ℝ) * ((d : ℝ)⁻¹) ^ t = ((d : ℝ)⁻¹) ^ s := by
    have h1 : (d : ℝ) ^ (t - s) * ((d : ℝ) ^ t)⁻¹ = ((d : ℝ) ^ s)⁻¹ := by
      rw [← div_eq_mul_inv, div_eq_iff (pow_ne_zero t hd0.ne'), mul_comm,
        ← div_eq_mul_inv, eq_div_iff (pow_ne_zero s hd0.ne'), ← pow_add]
      congr 1; omega
    simpa only [Nat.cast_pow, inv_pow] using h1
  calc (((rtPre G a₀ x t).filter (fun u => u.take (s + 1) = u₀)).card : ℝ) *
        (((d : ℝ)⁻¹) ^ t * F u₀)
      ≤ ((d ^ (t - s) : ℕ) : ℝ) * (((d : ℝ)⁻¹) ^ t * F u₀) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (mul_nonneg (by positivity) (hF u₀))
    _ = (((d ^ (t - s) : ℕ) : ℝ) * ((d : ℝ)⁻¹) ^ t) * F u₀ := by ring
    _ = ((d : ℝ)⁻¹) ^ s * F u₀ := by rw [hpow]

lemma greenLen_eq_sum_pl (d k : ℕ) (x y : V) :
    Walks.greenLen G d k x y =
      ∑ _γ ∈ (Walks.pl G x y).filter (fun γ => γ.length = k + 1), ((d : ℝ)⁻¹) ^ k := by
  unfold Walks.greenLen
  rw [Finset.sum_filter,
    Walks.sum_path_eq_sum_live G (fun n => if n = k then ((d : ℝ)⁻¹) ^ n else 0) x y]
  change ∑ γ ∈ Walks.pl G x y, (if γ.length - 1 = k then ((d : ℝ)⁻¹) ^ (γ.length - 1) else 0) = _
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun γ hγ => ?_
  have hne : γ ≠ [] := Walks.ne_nil_of_head (Walks.mem_pl.1 hγ).1
  have hpos : 1 ≤ γ.length := List.length_pos_iff.2 hne
  by_cases hk : γ.length = k + 1
  · rw [if_pos (by omega), if_pos hk, show γ.length - 1 = k by omega]
  · rw [if_neg (by omega), if_neg hk]

lemma sum_rtPre_end_le_greenLen (d s : ℕ) (a₀ x y : V) :
    ∑ _u ∈ (rtPre G a₀ x s).filter (fun u => u.getLastD x = y), ((d : ℝ)⁻¹) ^ s ≤
      Walks.greenLen G d s x y := by
  rw [greenLen_eq_sum_pl]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
  intro u hu
  rw [mem_filter, rtPre, mem_filter] at hu
  rw [mem_filter, Walks.pl_eq_filter, mem_filter]
  exact ⟨⟨hu.1.1, hu.2⟩, hu.1.2.1⟩

/-- Surviving simple paths of `bPlus` of length `k`. -/
def survB (O : Finset V) (a z : V) (k : ℕ) : Finset (List V) :=
  (Walks.pfrom G z).filter (fun l => l.length = k + 1 ∧ a ∉ l ∧ ∀ v ∈ l.tail, v ∉ O)

lemma bPlus_eq_one_sub_card (d : ℕ) (O : Finset V) (a z : V) (J : ℕ) :
    SCCutsPre.bPlus G d O a z J = 1 - ((survB G O a z J).card : ℝ) * ((d : ℝ)⁻¹) ^ J := by
  unfold SCCutsPre.bPlus survB
  rw [Finset.sum_const, nsmul_eq_mul]

lemma survB_zero {O : Finset V} {a z : V} (haz : G.Adj a z) :
    survB G O a z 0 = {[z]} := by
  ext l
  simp only [survB, mem_filter, Walks.mem_pfrom, mem_singleton]
  constructor
  · rintro ⟨⟨hh, -, -⟩, hl, -, -⟩
    cases l with
    | nil => simp at hl
    | cons b tl =>
      simp only [List.length_cons, Nat.add_right_cancel_iff, List.length_eq_zero_iff] at hl
      subst hl; simp at hh; subst hh; rfl
  · rintro rfl
    exact ⟨⟨rfl, List.nodup_singleton z, List.isChain_singleton z⟩, rfl,
      fun h => G.ne_of_adj haz (List.mem_singleton.1 h), by simp⟩

lemma survB_dropLast_mem {O : Finset V} {a z : V} {k : ℕ} {l : List V}
    (hl : l ∈ survB G O a z (k + 1)) : l.dropLast ∈ survB G O a z k := by
  rw [survB, mem_filter, Walks.mem_pfrom] at hl ⊢
  obtain ⟨⟨hh, hnd, hch⟩, hlen, hna, hno⟩ := hl
  have hdl_eq : l.dropLast = l.take (k + 1) := by rw [List.dropLast_eq_take]; congr 1; omega
  rw [hdl_eq]
  refine ⟨⟨by rw [List.head?_take, if_neg (by omega)]; exact hh,
      hnd.sublist (List.take_sublist _ _), hch.take _⟩,
    by rw [List.length_take]; omega,
    fun h => hna (List.mem_of_mem_take h),
    fun v hv => hno v ?_⟩
  cases l with
  | nil => simp at hlen
  | cons b tl =>
    simp only [List.take_succ_cons, List.tail_cons] at hv ⊢
    exact List.mem_of_mem_take hv

lemma survB_step_fib {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d + 1) {O : Finset V} {a z : V}
    (haz : G.Adj a z) (k : ℕ) (u : List V) (hu : u ∈ survB G O a z k) :
    ((survB G O a z (k + 1)).filter (fun l => l.dropLast = u)).card ≤ d ∧
    ∀ y : V, G.Adj (u.getLastD z) y → y ≠ (if k = 0 then a else u.dropLast.getLastD z) →
      (∀ l ∈ survB G O a z (k + 1), l.dropLast = u → l.getLastD z ≠ y) →
        ((survB G O a z (k + 1)).filter (fun l => l.dropLast = u)).card + 1 ≤ d := by
  rw [survB, mem_filter, Walks.mem_pfrom] at hu
  obtain ⟨⟨hh, hnd, hch⟩, hlen, hna, hno⟩ := hu
  set v := u.getLastD z
  set p := if k = 0 then a else u.dropLast.getLastD z
  have hpv : G.Adj p v := by
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · have hu_eq : u = [z] := by
        cases u with
        | nil => simp at hlen
        | cons b tl =>
          simp only [List.length_cons, Nat.add_right_cancel_iff, List.length_eq_zero_iff] at hlen
          subst hlen; simp at hh; subst hh; rfl
      simp [p, v, hu_eq, haz]
    · have hp_eq : p = u[k - 1]'(by omega) := by
        change (if k = 0 then a else u.dropLast.getLastD z) = _
        rw [if_neg (by omega)]
        have hdl_ne : u.dropLast ≠ [] := by
          intro h; have := congrArg List.length h; simp [hlen] at this; omega
        rw [getLastD_eq_getLast _ hdl_ne, List.getLast_eq_getElem, List.getElem_dropLast]
        congr 1; simp [hlen]
      have hv_eq : v = u[k]'(by omega) := by
        have hne : u ≠ [] := by intro h; simp [h] at hlen
        change u.getLastD z = _
        rw [getLastD_eq_getLast _ hne, List.getLast_eq_getElem]; congr 1; omega
      rw [hp_eq, hv_eq]
      have := List.isChain_iff_getElem.1 hch (k - 1) (by omega)
      simpa [show k - 1 + 1 = k by omega] using this
  have hmaps : ∀ l ∈ (survB G O a z (k + 1)).filter (fun l => l.dropLast = u),
      l.getLastD z ∈ (G.neighborFinset v).erase p := by
    intro l hl
    rw [mem_filter, survB, mem_filter, Walks.mem_pfrom] at hl
    obtain ⟨⟨⟨hlh, hlnd, hlch⟩, hllen, hlna, -⟩, hdl⟩ := hl
    have hlne : l ≠ [] := by intro h; simp [h] at hllen
    have hl_eq : l = u ++ [l.getLastD z] := by
      rw [← hdl, getLastD_eq_getLast _ hlne, List.dropLast_append_getLast hlne]
    have hstep := List.isChain_iff_getElem.1 hlch k (by omega)
    have h1 : l[k]'(by omega) = v := by
      have hopt : l[k]? = u[k]? := by rw [hl_eq, List.getElem?_append_left (by omega : k < u.length)]
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hopt
      rw [Option.some.inj hopt]
      have hne : u ≠ [] := by intro h; simp [h] at hlen
      change u[k]'(by omega) = u.getLastD z
      rw [getLastD_eq_getLast _ hne, List.getLast_eq_getElem]; congr 1; omega
    have h2 : l[k + 1]'(by omega) = l.getLastD z := by
      rw [getLastD_eq_getLast _ hlne, List.getLast_eq_getElem]; congr 1; omega
    rw [h1, h2] at hstep
    refine mem_erase.2 ⟨?_, (G.mem_neighborFinset v _).2 hstep⟩
    intro heq
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp only [p, ↓reduceIte] at heq
      exact hlna (heq ▸ getLastD_mem_of_ne_nil hlne)
    · have hp_mem : p ∈ u := by
        change (if k = 0 then a else u.dropLast.getLastD z) ∈ u
        rw [if_neg (by omega)]
        have hdl_ne : u.dropLast ≠ [] := by
          intro h; have := congrArg List.length h; simp [hlen] at this; omega
        exact List.dropLast_subset _ (getLastD_mem_of_ne_nil hdl_ne)
      rw [hl_eq, List.nodup_append] at hlnd
      exact hlnd.2.2 (l.getLastD z) (heq ▸ hp_mem) (l.getLastD z) (List.mem_singleton_self _) rfl
  have hinj : Set.InjOn (fun l : List V => l.getLastD z)
      (((survB G O a z (k + 1)).filter (fun l => l.dropLast = u)) : Set (List V)) := by
    intro l₁ hl₁ l₂ hl₂ hEq
    dsimp only at hEq
    rw [Finset.mem_coe, mem_filter] at hl₁ hl₂
    have hne₁ : l₁ ≠ [] := by intro h; have := (mem_filter.1 hl₁.1).2.1; simp [h] at this
    have hne₂ : l₂ ≠ [] := by intro h; have := (mem_filter.1 hl₂.1).2.1; simp [h] at this
    calc l₁ = l₁.dropLast ++ [l₁.getLastD z] := by
          rw [getLastD_eq_getLast _ hne₁, List.dropLast_append_getLast hne₁]
      _ = l₂.dropLast ++ [l₂.getLastD z] := by rw [hl₁.2, hl₂.2, hEq]
      _ = l₂ := by rw [getLastD_eq_getLast _ hne₂, List.dropLast_append_getLast hne₂]
  have hcard_er : ((G.neighborFinset v).erase p).card ≤ d := card_kidsF_le G hdeg hpv
  constructor
  · exact (Finset.card_le_card_of_injOn _ hmaps hinj).trans hcard_er
  · intro y hyadj hyp hmiss
    have hy_mem : y ∈ (G.neighborFinset v).erase p :=
      mem_erase.2 ⟨hyp, (G.mem_neighborFinset v y).2 hyadj⟩
    have hmaps' : ∀ l ∈ (survB G O a z (k + 1)).filter (fun l => l.dropLast = u),
        l.getLastD z ∈ ((G.neighborFinset v).erase p).erase y := fun l hl =>
      mem_erase.2 ⟨hmiss l (mem_filter.1 hl).1 (mem_filter.1 hl).2, hmaps l hl⟩
    have hle := Finset.card_le_card_of_injOn _ hmaps' hinj
    rw [Finset.card_erase_of_mem hy_mem] at hle
    have hpos : 1 ≤ ((G.neighborFinset v).erase p).card := Finset.card_pos.2 ⟨y, hy_mem⟩
    omega

lemma survB_card_step {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d + 1) {O : Finset V} {a z : V}
    (haz : G.Adj a z) (k : ℕ) :
    (survB G O a z (k + 1)).card ≤ d * (survB G O a z k).card := by
  have hsum : (survB G O a z (k + 1)).card =
      ∑ u ∈ survB G O a z k, ((survB G O a z (k + 1)).filter (fun l => l.dropLast = u)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext l; simp only [mem_biUnion, mem_filter]
      exact ⟨fun hl => ⟨l.dropLast, survB_dropLast_mem G hl, hl, rfl⟩, fun ⟨_, _, hl, _⟩ => hl⟩
    · intro u₁ _ u₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro l hl₁ hl₂
      exact hne ((mem_filter.1 hl₁).2.symm.trans (mem_filter.1 hl₂).2)
  rw [hsum]
  calc ∑ u ∈ survB G O a z k, ((survB G O a z (k + 1)).filter (fun l => l.dropLast = u)).card
      ≤ ∑ _u ∈ survB G O a z k, d :=
        Finset.sum_le_sum fun u hu => (survB_step_fib G hdeg haz k u hu).1
    _ = d * (survB G O a z k).card := by simp [mul_comm]

lemma bPlus_nonneg_and_mono {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {O : Finset V} {a z : V} (haz : G.Adj a z) :
    (∀ J, 0 ≤ SCCutsPre.bPlus G d O a z J) ∧
    (∀ {J₁ J₂}, J₁ ≤ J₂ → SCCutsPre.bPlus G d O a z J₁ ≤ SCCutsPre.bPlus G d O a z J₂) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hdec : ∀ k, ((survB G O a z (k + 1)).card : ℝ) * ((d : ℝ)⁻¹) ^ (k + 1) ≤
      ((survB G O a z k).card : ℝ) * ((d : ℝ)⁻¹) ^ k := by
    intro k
    have hc := survB_card_step G (O := O) hdeg haz k
    calc ((survB G O a z (k + 1)).card : ℝ) * ((d : ℝ)⁻¹) ^ (k + 1)
        ≤ ((d * (survB G O a z k).card : ℕ) : ℝ) * (((d : ℝ)⁻¹) ^ k * (d : ℝ)⁻¹) := by
          rw [pow_succ]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
      _ = ((survB G O a z k).card : ℝ) * ((d : ℝ)⁻¹) ^ k := by
          rw [Nat.cast_mul]; field_simp [hd0.ne']
  have hanti : Antitone (fun J => ((survB G O a z J).card : ℝ) * ((d : ℝ)⁻¹) ^ J) :=
    antitone_nat_of_succ_le hdec
  constructor
  · intro J
    rw [bPlus_eq_one_sub_card]
    have h0 := hanti (Nat.zero_le J)
    dsimp only at h0
    rw [survB_zero G (O := O) haz] at h0
    simp only [card_singleton, Nat.cast_one, pow_zero, mul_one] at h0; linarith
  · intro J₁ J₂ hle
    rw [bPlus_eq_one_sub_card, bPlus_eq_one_sub_card]
    linarith [hanti hle]

lemma bDart_nonneg {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {O : Finset V} {a z : V} (haz : G.Adj a z) (J : ℕ) :
    0 ≤ SCCutsPre.bDart G d O a z J := by
  unfold SCCutsPre.bDart
  split_ifs
  · exact zero_le_one
  · exact (bPlus_nonneg_and_mono G hd hdeg haz).1 J

/-- If `bPlus < d^{-m}` at horizon `J ≥ m`, every simple path from `z` avoiding `a` of length `m`
avoids `O` after `z`. -/
lemma avoid_O_of_bPlus_lt {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {O : Finset V} {a z : V} (haz : G.Adj a z) {J m : ℕ} (hm1 : 1 ≤ m) (hmJ : m ≤ J)
    (hb : SCCutsPre.bPlus G d O a z J < ((d : ℝ)⁻¹) ^ m)
    {w : List V} (hw : w ∈ Walks.pfrom G z) (hlen : w.length = m + 1) (hna : a ∉ w) :
    ∀ y ∈ w.tail, y ∉ O := by
  by_contra hbad
  push Not at hbad
  obtain ⟨y₀, hy₀_mem, hy₀_O⟩ := hbad
  -- find the earliest index `r ≥ 1` with `w[r] ∈ O`
  have hex : ∃ r, ∃ hr : r < w.length, 1 ≤ r ∧ w[r]'hr ∈ O := by
    have htail_mem : ∃ (i : ℕ) (hi : i < w.tail.length), w.tail[i] = y₀ := List.mem_iff_getElem.1 hy₀_mem
    obtain ⟨i, hi, rfl⟩ := htail_mem
    refine ⟨i + 1, by simp at hi; omega, by omega, ?_⟩
    simpa [List.getElem_tail] using hy₀_O
  classical
  let r := Nat.find hex
  obtain ⟨hr_lt, hr1, hrO⟩ := Nat.find_spec hex
  have hr_min : ∀ j < r, 1 ≤ j → ∀ hj : j < w.length, w[j]'hj ∉ O := by
    intro j hj hj1 hjw hO
    exact Nat.find_min hex hj ⟨hjw, hj1, hO⟩
  have hwp := (Walks.mem_pfrom.1 hw)
  set u₀ := w.take r
  set y := w[r]'hr_lt
  have hu₀_mem : u₀ ∈ survB G O a z (r - 1) := by
    rw [survB, mem_filter, Walks.mem_pfrom]
    refine ⟨⟨by rw [List.head?_take, if_neg (by omega)]; exact hwp.1,
        hwp.2.1.sublist (List.take_sublist _ _), hwp.2.2.take _⟩,
      by rw [List.length_take]; omega,
      fun h => hna (List.mem_of_mem_take h), fun v hv => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hv
    have hi' : i + 1 < r := by
      have : u₀.tail.length = r - 1 := by simp [u₀, List.length_take]; omega
      omega
    have heq : u₀.tail[i]'hi = w[i + 1]'(by omega) := by
      simp [u₀, List.getElem_tail, List.getElem_take]
    rw [heq]
    exact hr_min (i + 1) hi' (by omega) (by omega)
  have hu₀_last : u₀.getLastD z = w[r - 1]'(by omega) := by
    have hne : u₀ ≠ [] := by
      intro h; have := congrArg List.length h; rw [List.length_take, List.length_nil] at this; omega
    rw [getLastD_eq_getLast _ hne, List.getLast_eq_getElem]
    simp [u₀, List.getElem_take, List.length_take, show min r w.length = r by omega]
  have hy_adj : G.Adj (u₀.getLastD z) y := by
    rw [hu₀_last]
    have hch := List.isChain_iff_getElem.1 hwp.2.2 (r - 1) (by omega)
    simpa [y, show r - 1 + 1 = r by omega] using hch
  have hy_ne_p : y ≠ (if r - 1 = 0 then a else u₀.dropLast.getLastD z) := by
    split_ifs with hr0
    · intro hya; exact hna (hya ▸ List.getElem_mem hr_lt)
    · have hdl_ne : u₀.dropLast ≠ [] := by
        intro h; have := congrArg List.length h
        rw [List.length_dropLast, List.length_take, List.length_nil] at this; omega
      have hdl_last : u₀.dropLast.getLastD z = w[r - 2]'(by omega) := by
        rw [getLastD_eq_getLast _ hdl_ne, List.getLast_eq_getElem, List.getElem_dropLast]
        simp only [u₀, List.getElem_take, List.length_dropLast, List.length_take,
          show min r w.length = r by omega]
        rfl
      rw [hdl_last]
      intro heq
      have := (List.nodup_iff_injective_getElem.1 hwp.2.1)
        (a₁ := ⟨r, hr_lt⟩) (a₂ := ⟨r - 2, by omega⟩) heq
      simp at this; omega
  have hmiss : ∀ l ∈ survB G O a z ((r - 1) + 1), l.dropLast = u₀ → l.getLastD z ≠ y := by
    intro l hl hdl hlast
    rw [survB, mem_filter] at hl
    have hlne : l ≠ [] := by intro h; simp [h] at hl
    have hyt : y ∈ l.tail := by
      cases l with
      | nil => exact absurd rfl hlne
      | cons b tl =>
        have htlne : tl ≠ [] := by intro h; simp [h] at hl
        rw [getLastD_eq_getLast _ hlne, List.getLast_cons htlne] at hlast
        exact hlast ▸ List.getLast_mem htlne
    exact hl.2.2.2 y hyt hrO
  have hfib_strict := (survB_step_fib G hdeg haz (r - 1) u₀ hu₀_mem).2 y hy_adj hy_ne_p hmiss
  have hsum : (survB G O a z r).card =
      ∑ u ∈ survB G O a z (r - 1), ((survB G O a z r).filter (fun l => l.dropLast = u)).card := by
    have hr_eq : (r - 1) + 1 = r := by omega
    rw [← Finset.card_biUnion]
    · congr 1; ext l; simp only [mem_biUnion, mem_filter]
      exact ⟨fun hl => ⟨l.dropLast, survB_dropLast_mem G (hr_eq.symm ▸ hl), hl, rfl⟩,
        fun ⟨_, _, hl, _⟩ => hl⟩
    · intro u₁ _ u₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro l hl₁ hl₂
      exact hne ((mem_filter.1 hl₁).2.symm.trans (mem_filter.1 hl₂).2)
  have hcard_lt : (survB G O a z r).card + 1 ≤ d * (survB G O a z (r - 1)).card := by
    have hr_eq : (r - 1) + 1 = r := by omega
    rw [hsum, ← Finset.add_sum_erase _ _ hu₀_mem]
    have hrest : ∑ u ∈ (survB G O a z (r - 1)).erase u₀,
        ((survB G O a z r).filter (fun l => l.dropLast = u)).card ≤
        d * ((survB G O a z (r - 1)).card - 1) := by
      calc _ ≤ ∑ _u ∈ (survB G O a z (r - 1)).erase u₀, d :=
            Finset.sum_le_sum fun u hu => by
              rw [← hr_eq]; exact (survB_step_fib G hdeg haz (r - 1) u (mem_of_mem_erase hu)).1
        _ = d * ((survB G O a z (r - 1)).erase u₀).card := by simp [mul_comm]
        _ = d * ((survB G O a z (r - 1)).card - 1) := by rw [Finset.card_erase_of_mem hu₀_mem]
    have hpos : 1 ≤ (survB G O a z (r - 1)).card := Finset.card_pos.2 ⟨u₀, hu₀_mem⟩
    rw [hr_eq] at hfib_strict
    have : d + d * ((survB G O a z (r - 1)).card - 1) = d * (survB G O a z (r - 1)).card := by
      have : 1 + ((survB G O a z (r - 1)).card - 1) = (survB G O a z (r - 1)).card := by omega
      calc d + d * ((survB G O a z (r - 1)).card - 1)
          = d * (1 + ((survB G O a z (r - 1)).card - 1)) := by ring
        _ = d * (survB G O a z (r - 1)).card := by rw [this]
    omega
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hbp_ge : ((d : ℝ)⁻¹) ^ r ≤ SCCutsPre.bPlus G d O a z r := by
    rw [bPlus_eq_one_sub_card]
    have hprev : ((survB G O a z (r - 1)).card : ℝ) * ((d : ℝ)⁻¹) ^ (r - 1) ≤ 1 := by
      have := (bPlus_nonneg_and_mono G (O := O) hd hdeg haz).1 (r - 1)
      rw [bPlus_eq_one_sub_card] at this; linarith
    have hreal : ((survB G O a z r).card : ℝ) + 1 ≤
        (d : ℝ) * ((survB G O a z (r - 1)).card : ℝ) := by exact_mod_cast hcard_lt
    have hmul : (((survB G O a z r).card : ℝ) + 1) * ((d : ℝ)⁻¹) ^ r ≤
        ((survB G O a z (r - 1)).card : ℝ) * ((d : ℝ)⁻¹) ^ (r - 1) := by
      have hr' : (d : ℝ) * ((d : ℝ)⁻¹) ^ r = ((d : ℝ)⁻¹) ^ (r - 1) := by
        have hreq : r = (r - 1) + 1 := by omega
        conv_lhs => rw [hreq]
        rw [pow_succ]; field_simp [hd0.ne']
      have e : (d : ℝ) * ((survB G O a z (r - 1)).card : ℝ) * ((d : ℝ)⁻¹) ^ r =
          ((survB G O a z (r - 1)).card : ℝ) * ((d : ℝ)⁻¹) ^ (r - 1) := by
        calc (d : ℝ) * ((survB G O a z (r - 1)).card : ℝ) * ((d : ℝ)⁻¹) ^ r
            = ((survB G O a z (r - 1)).card : ℝ) * ((d : ℝ) * ((d : ℝ)⁻¹) ^ r) := by ring
          _ = ((survB G O a z (r - 1)).card : ℝ) * ((d : ℝ)⁻¹) ^ (r - 1) := by rw [hr']
      calc (((survB G O a z r).card : ℝ) + 1) * ((d : ℝ)⁻¹) ^ r
          ≤ ((d : ℝ) * ((survB G O a z (r - 1)).card : ℝ)) * ((d : ℝ)⁻¹) ^ r :=
            mul_le_mul_of_nonneg_right hreal (by positivity)
        _ = _ := e
    nlinarith
  have hmono := (bPlus_nonneg_and_mono G (O := O) hd hdeg haz).2 (show r ≤ J by omega)
  have hpow : ((d : ℝ)⁻¹) ^ m ≤ ((d : ℝ)⁻¹) ^ r :=
    pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ d)))
      (by omega)
  linarith

/-! ### `FullBall` tree geometry -/

lemma fullBall_mono {d : ℕ} {x : V} {L₁ L₂ : ℕ} (h : L₁ ≤ L₂)
    (hFB : SCCutsPre.FullBall G d x L₂) : SCCutsPre.FullBall G d x L₁ :=
  ⟨fun γ hγ hl => hFB.1 γ hγ (by omega),
   fun γ hγ γ' hγ' hl hl' he => hFB.2 γ hγ γ' hγ' (by omega) (by omega) he⟩

/-- In `FullBall G d x L`, every non-backtracking walk from `x` of `≤ L` edges is simple. -/
lemma fullBall_nbw_nodup {d : ℕ} {x : V} {L : ℕ} (hFB : SCCutsPre.FullBall G d x L) :
    ∀ w : List V, w.head? = some x → w.IsChain G.Adj →
      (∀ (k : ℕ) (hk : k + 2 < w.length), w[k + 2]'hk ≠ w[k]'(by omega)) →
      w.length ≤ L + 1 → w.Nodup := by
  intro w
  suffices H : ∀ n (w : List V), w.length = n → w.head? = some x → w.IsChain G.Adj →
      (∀ (k : ℕ) (hk : k + 2 < w.length), w[k + 2]'hk ≠ w[k]'(by omega)) →
      w.length ≤ L + 1 → w.Nodup from H w.length w rfl
  intro n
  induction n with
  | zero => intro w hlen hh; simp [List.eq_nil_of_length_eq_zero hlen] at hh
  | succ n ih =>
    intro w hlen hh hch hnb hle
    rcases n with _ | _ | m
    · rcases w with _ | ⟨a, _ | _⟩ <;> simp at hlen
      exact List.nodup_singleton a
    · rcases w with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp at hlen
      rw [List.isChain_cons_cons] at hch
      exact List.nodup_cons.2 ⟨by simp [G.ne_of_adj hch.1], List.nodup_singleton b⟩
    · have hne : w ≠ [] := by intro h; simp [h] at hlen
      set u := w.dropLast
      set y := w.getLast hne
      have hw_eq : w = u ++ [y] := (List.dropLast_append_getLast hne).symm
      have hu_len : u.length = m + 2 := by simp [u, hlen]
      have hu_eq_take : u = w.take (m + 2) := by
        change w.dropLast = _; rw [List.dropLast_eq_take]; simp [hlen]
      have hu_head : u.head? = some x := by
        rw [hu_eq_take, List.head?_take, if_neg (by omega)]; exact hh
      have hu_ch : u.IsChain G.Adj := hu_eq_take ▸ hch.take _
      have hu_nb : ∀ (k : ℕ) (hk : k + 2 < u.length), u[k + 2]'hk ≠ u[k]'(by omega) := by
        intro k hk
        have h1 : u[k + 2]'hk = w[k + 2]'(by omega) := by simp [hu_eq_take]
        have h2 : u[k]'(by omega) = w[k]'(by omega) := by simp [hu_eq_take]
        rw [h1, h2]; exact hnb k (by omega)
      have hu_nd : u.Nodup := ih u hu_len hu_head hu_ch hu_nb (by omega)
      rw [hw_eq, List.nodup_append]
      refine ⟨hu_nd, List.nodup_singleton y, fun a ha b hb heq => ?_⟩
      simp only [List.mem_singleton] at hb; subst hb; subst heq
      obtain ⟨i, hi, hai⟩ := List.mem_iff_getElem.1 ha
      set v := u.getLastD x
      have hv_eq : v = u[m + 1]'(by omega) := by
        have hune : u ≠ [] := by intro h; simp [h] at hu_len
        change u.getLastD x = _
        rw [getLastD_eq_getLast _ hune, List.getLast_eq_getElem]; congr 1; omega
      have hvy : G.Adj v y := by
        have hstep := List.isChain_iff_getElem.1 hch (m + 1) (by omega)
        have h1 : w[m + 1]'(by omega) = v := by
          have hopt : w[m + 1]? = u[m + 1]? := by
            rw [hw_eq, List.getElem?_append_left (by omega : m + 1 < u.length)]
          rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hopt
          exact (Option.some.inj hopt).trans hv_eq.symm
        have h2 : w[m + 2]'(by omega) = y := by
          simp [y, List.getLast_eq_getElem, hlen]
        rwa [h1, h2] at hstep
      have hi_ne1 : i ≠ m + 1 := by
        intro he; subst he
        exact G.ne_of_adj hvy (hv_eq.trans hai)
      have hi_ne2 : i ≠ m := by
        intro he
        have hnbm := hnb m (by omega)
        have h1 : w[m + 2]'(by omega) = y := by simp [y, List.getLast_eq_getElem, hlen]
        have h2 : w[m]'(by omega) = y := by
          have hopt : w[m]? = u[m]? := by
            rw [hw_eq, List.getElem?_append_left (by omega : m < u.length)]
          rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hopt
          have h3 : u[m]'(by omega) = y := by simpa [he] using hai
          exact (Option.some.inj hopt).trans h3
        exact hnbm (h1.trans h2.symm)
      have hi_lt : i + 1 < m + 1 := by omega
      -- two distinct simple paths from `x` to `v`
      set γ' := u.take (i + 1) ++ [v]
      have hu_pfrom : u ∈ Walks.pfrom G x := Walks.mem_pfrom.2 ⟨hu_head, hu_nd, hu_ch⟩
      have hγ'_pfrom : γ' ∈ Walks.pfrom G x := by
        rw [Walks.mem_pfrom]
        have htake_ne : u.take (i + 1) ≠ [] := by
          intro h; have := congrArg List.length h
          rw [List.length_take, List.length_nil] at this; omega
        refine ⟨?_, ?_, ?_⟩
        · rw [List.head?_append_of_ne_nil _ htake_ne, List.head?_take, if_neg (by omega)]
          exact hu_head
        · rw [List.nodup_append]
          refine ⟨hu_nd.sublist (List.take_sublist _ _), List.nodup_singleton v, fun c hc d hd he => ?_⟩
          simp only [List.mem_singleton] at hd; subst hd; subst he
          obtain ⟨j, hj, hcj⟩ := List.mem_iff_getElem.1 hc
          have hj_lt : j < i + 1 := by simp [List.length_take] at hj; omega
          have hcj' : u[j]'(by omega) = u[m + 1]'(by omega) := by
            rw [← hv_eq, ← hcj]; simp [List.getElem_take]
          have := (List.nodup_iff_injective_getElem.1 hu_nd)
            (a₁ := ⟨j, by omega⟩) (a₂ := ⟨m + 1, by omega⟩) hcj'
          simp at this; omega
        · rw [List.isChain_append]
          refine ⟨hu_ch.take _, List.isChain_singleton v, fun c hc d hd => ?_⟩
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hd; subst hd
          have hcl : c = y := by
            rw [Option.mem_def, List.getLast?_eq_some_getLast htake_ne, Option.some.injEq] at hc
            rw [← hc, List.getLast_eq_getElem, List.getElem_take]
            simp only [List.length_take, min_eq_left (by omega : i + 1 ≤ u.length), Nat.add_sub_cancel]
            exact hai
          exact hcl ▸ hvy.symm
      have hγ'_last : γ'.getLastD x = v := by simp [γ']
      have hγ'_len : γ'.length = i + 2 := by simp [γ', List.length_take]; omega
      have heq := hFB.2 u hu_pfrom γ' hγ'_pfrom (by omega) (by omega) hγ'_last.symm
      have := congrArg List.length heq
      omega

lemma fullBall_avoid_pred {d : ℕ} {p x : V} {L : ℕ} (hpx : G.Adj p x) (hL : 1 ≤ L)
    (hFB : SCCutsPre.FullBall G d x L) {w : List V} (hw : w ∈ Walks.pfrom G x)
    (hlen : w.length ≤ L + 1) (h1 : ∀ h : 1 < w.length, w[1]'h ≠ p) : p ∉ w := by
  intro hp
  obtain ⟨i, hi, hpi⟩ := List.mem_iff_getElem.1 hp
  have hwp := Walks.mem_pfrom.1 hw
  have hi0 : i ≠ 0 := by
    intro h0; subst h0
    have h0eq : w[0]'hi = x := by
      have := hwp.1; rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hi] at this
      exact Option.some.inj this
    exact G.ne_of_adj hpx (hpi.symm.trans h0eq)
  have hi1 : i ≠ 1 := by
    intro h1'; subst h1'; exact h1 hi hpi
  have hi2 : 2 ≤ i := by omega
  set γ := w.take (i + 1)
  have hγ : γ ∈ Walks.pfrom G x := Walks.mem_pfrom.2
    ⟨by rw [List.head?_take, if_neg (by omega)]; exact hwp.1,
     hwp.2.1.sublist (List.take_sublist _ _), hwp.2.2.take _⟩
  have hγ_last : γ.getLastD x = p := by
    have hne : γ ≠ [] := by
      intro h; have := congrArg List.length h
      rw [List.length_take, List.length_nil] at this; omega
    rw [getLastD_eq_getLast _ hne, List.getLast_eq_getElem]
    simp [γ, List.getElem_take, List.length_take, show min (i + 1) w.length = i + 1 by omega, hpi]
  have hxp : [x, p] ∈ Walks.pfrom G x := Walks.mem_pfrom.2
    ⟨rfl, List.nodup_cons.2 ⟨by simp [G.ne_of_adj hpx.symm], List.nodup_singleton p⟩,
     List.isChain_cons_cons.2 ⟨hpx.symm, List.isChain_singleton p⟩⟩
  have heq := hFB.2 γ hγ [x, p] hxp (by simp [γ, List.length_take]; omega) (by simp; omega)
    (by rw [hγ_last]; rfl)
  have := congrArg List.length heq
  simp [γ, List.length_take] at this; omega

lemma mem_fwdPaths_iff {p v : V} {j : ℕ} {q : List V} :
    q ∈ SCLarge.fwdPaths G p v j ↔
      q.head? = some p ∧ q.Nodup ∧ q.IsChain G.Adj ∧ q.length = j + 2 ∧ q[1]? = some v := by
  unfold SCLarge.fwdPaths
  rw [mem_filter, Walks.mem_pfrom]
  tauto

lemma mem_fwdSet_iff {p v : V} {D : ℕ} {y : V} :
    y ∈ fwdSet G p v D ↔ ∃ j < D, ∃ q ∈ SCLarge.fwdPaths G p v j, q.getLastD p = y := by
  unfold fwdSet
  simp only [mem_biUnion, mem_range, mem_image]

lemma start_notMem_fwdSet {p v : V} {D : ℕ} : p ∉ fwdSet G p v D := by
  intro hp
  obtain ⟨j, -, q, hq, hlast⟩ := (mem_fwdSet_iff G).1 hp
  obtain ⟨hh, hnd, -, hlen, -⟩ := (mem_fwdPaths_iff G).1 hq
  have hne : q ≠ [] := by intro h; simp [h] at hlen
  rw [getLastD_eq_getLast _ hne, List.getLast_eq_getElem] at hlast
  have h0 : q[0]'(by omega) = p := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hh
    exact Option.some.inj hh
  have := (List.nodup_iff_injective_getElem.1 hnd)
    (a₁ := ⟨q.length - 1, by omega⟩) (a₂ := ⟨0, by omega⟩) (hlast.trans h0.symm)
  simp at this; omega

lemma fwdPaths_zero_iff {p v : V} (hpv : G.Adj p v) {q : List V} :
    q ∈ SCLarge.fwdPaths G p v 0 ↔ q = [p, v] := by
  rw [mem_fwdPaths_iff]
  constructor
  · rintro ⟨hh, -, -, hlen, h1⟩
    rcases q with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp at hlen hh h1
    subst hh; subst h1; rfl
  · rintro rfl
    exact ⟨rfl, List.nodup_cons.2 ⟨by simp [G.ne_of_adj hpv], List.nodup_singleton v⟩,
      List.isChain_cons_cons.2 ⟨hpv, List.isChain_singleton v⟩, rfl, rfl⟩

lemma fwdSet_one {p v : V} (hpv : G.Adj p v) : fwdSet G p v 1 = {v} := by
  ext y
  rw [mem_fwdSet_iff, mem_singleton]
  constructor
  · rintro ⟨j, hj, q, hq, rfl⟩
    have : j = 0 := by omega
    subst this; rw [(fwdPaths_zero_iff G hpv).1 hq]; simp
  · intro hy; rw [hy]
    exact ⟨0, zero_lt_one, [p, v], (fwdPaths_zero_iff G hpv).2 rfl, rfl⟩

lemma fwdPaths_tail_pfrom {p v : V} {j : ℕ} {q : List V} (hq : q ∈ SCLarge.fwdPaths G p v j) :
    q.tail ∈ Walks.pfrom G v ∧ q.tail.length = j + 1 ∧ p ∉ q.tail ∧
    q.tail.getLastD v = q.getLastD p := by
  obtain ⟨hh, hnd, hch, hlen, h1⟩ := (mem_fwdPaths_iff G).1 hq
  rcases q with _ | ⟨a, _ | ⟨b, tl⟩⟩
  · simp at hlen
  · simp at hlen
  · simp only [List.head?_cons, Option.some.injEq, List.getElem?_cons_succ, List.getElem?_cons_zero] at hh h1
    subst hh; subst h1
    rw [List.nodup_cons] at hnd
    rw [List.isChain_cons_cons] at hch
    refine ⟨Walks.mem_pfrom.2 ⟨rfl, hnd.2, hch.2⟩, by simp at hlen ⊢; omega, hnd.1, ?_⟩
    simp only [List.tail_cons, List.getLastD_cons]

lemma cons_mem_fwdPaths_of_pfrom {p v : V} (hpv : G.Adj p v) {j : ℕ} {γ : List V}
    (hγ : γ ∈ Walks.pfrom G v) (hlen : γ.length = j + 1) (hnp : p ∉ γ) :
    p :: γ ∈ SCLarge.fwdPaths G p v j := by
  obtain ⟨hh, hnd, hch⟩ := Walks.mem_pfrom.1 hγ
  rw [mem_fwdPaths_iff]
  rcases γ with _ | ⟨b, tl⟩
  · simp at hlen
  · simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
    exact ⟨rfl, List.nodup_cons.2 ⟨hnp, hnd⟩, List.isChain_cons_cons.2 ⟨hpv, hch⟩,
      by simp [hlen], rfl⟩

/-- Inside `FullBall G d v L`, `fwdSet` splits cleanly at every node `w` at depth `j < L`. -/
lemma fullBall_fwdPaths_tail_uniq {d : ℕ} {p v : V} {L : ℕ} (hFB : SCCutsPre.FullBall G d v L)
    {j₁ j₂ : ℕ} (hj₁ : j₁ ≤ L) (hj₂ : j₂ ≤ L)
    {q₁ : List V} (hq₁ : q₁ ∈ SCLarge.fwdPaths G p v j₁)
    {q₂ : List V} (hq₂ : q₂ ∈ SCLarge.fwdPaths G p v j₂)
    (heq : q₁.getLastD p = q₂.getLastD p) : q₁ = q₂ := by
  have ht₁ := fwdPaths_tail_pfrom G hq₁
  have ht₂ := fwdPaths_tail_pfrom G hq₂
  have ht_eq := hFB.2 q₁.tail ht₁.1 q₂.tail ht₂.1 (by omega) (by omega)
    (ht₁.2.2.2.trans (heq.trans ht₂.2.2.2.symm))
  have hh₁ := (mem_fwdPaths_iff G).1 hq₁
  have hh₂ := (mem_fwdPaths_iff G).1 hq₂
  rcases q₁ with _ | ⟨a₁, tl₁⟩; · simp at hh₁
  rcases q₂ with _ | ⟨a₂, tl₂⟩; · simp at hh₂
  simp only [List.head?_cons, Option.some.injEq] at hh₁ hh₂
  simp only [List.tail_cons] at ht_eq
  rw [hh₁.1, hh₂.1, ht_eq]

lemma fullBall_fwdPaths_append {d : ℕ} {p v : V} {L : ℕ} (hpv : G.Adj p v) (hL : 2 ≤ L)
    (hFB : SCCutsPre.FullBall G d v L) {j : ℕ} (hj : j < L)
    {q : List V} (hq : q ∈ SCLarge.fwdPaths G p v j) {c : V}
    (hc : c ∈ kidsF G (q.dropLast.getLastD p) (q.getLastD p)) :
    q ++ [c] ∈ SCLarge.fwdPaths G p v (j + 1) := by
  have ht := fwdPaths_tail_pfrom G hq
  obtain ⟨hh, hnd, hch, hlen, h1⟩ := (mem_fwdPaths_iff G).1 hq
  set w := q.getLastD p
  set y := q.dropLast.getLastD p
  have hadj : G.Adj w c := (G.mem_neighborFinset w c).1 (mem_of_mem_erase hc)
  have hne_y : c ≠ y := (mem_erase.1 hc).1
  -- `q.tail ++ [c]` is a non-backtracking walk from `v` of length `j + 2 ≤ L + 1`
  set γ := q.tail ++ [c]
  have hqtail_ne : q.tail ≠ [] := by intro h; have := ht.2.1; simp [h] at this
  have hγ_head : γ.head? = some v := by
    rw [List.head?_append_of_ne_nil _ hqtail_ne]; exact (Walks.mem_pfrom.1 ht.1).1
  have hγ_ch : γ.IsChain G.Adj := by
    rw [List.isChain_append]
    refine ⟨(Walks.mem_pfrom.1 ht.1).2.2, List.isChain_singleton c, fun a ha b hb => ?_⟩
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb; subst hb
    have ha_eq : a = w := by
      rw [Option.mem_def, List.getLast?_eq_some_getLast hqtail_ne, Option.some.injEq] at ha
      rw [← ha, ← getLastD_eq_getLast _ hqtail_ne]; exact ht.2.2.2
    exact ha_eq ▸ hadj
  have hγ_nb : ∀ (k : ℕ) (hk : k + 2 < γ.length), γ[k + 2]'hk ≠ γ[k]'(by omega) := by
    intro k hk
    have hγlen : γ.length = j + 2 := by simp [γ, ht.2.1]
    by_cases hkl : k + 2 < q.tail.length
    · rw [List.getElem_append_left hkl, List.getElem_append_left (by omega)]
      intro heq
      have := (List.nodup_iff_injective_getElem.1 (Walks.mem_pfrom.1 ht.1).2.1)
        (a₁ := ⟨k + 2, hkl⟩) (a₂ := ⟨k, by omega⟩) heq
      simp at this
    · have hk_eq : k + 1 = j := by omega
      have h1' : γ[k + 2]'hk = c := by
        simp [γ, List.getElem_append_right (by omega : q.tail.length ≤ k + 2)]
      have h2' : γ[k]'(by omega) = y := by
        rw [List.getElem_append_left (by omega : k < q.tail.length)]
        have hdl_ne : q.dropLast ≠ [] := by
          intro h; have := congrArg List.length h; simp [hlen] at this
        change q.tail[k]'(by omega) = q.dropLast.getLastD p
        rw [getLastD_eq_getLast _ hdl_ne, List.getLast_eq_getElem, List.getElem_dropLast,
          List.getElem_tail]
        congr 1; simp [hlen]; omega
      rw [h1', h2']; exact hne_y
  have hγ_nd : γ.Nodup := fullBall_nbw_nodup G hFB γ hγ_head hγ_ch hγ_nb (by simp [γ, ht.2.1]; omega)
  have hγ_pfrom : γ ∈ Walks.pfrom G v := Walks.mem_pfrom.2 ⟨hγ_head, hγ_nd, hγ_ch⟩
  have hγ_np : p ∉ γ := by
    refine fullBall_avoid_pred G hpv (by omega) hFB hγ_pfrom (by simp [γ, ht.2.1]; omega) fun h1lt => ?_
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · have hqeq : q = [p, v] := (fwdPaths_zero_iff G hpv).1 hq
      have hy_eq : y = p := by simp [y, hqeq]
      have hγ_eq : γ = [v, c] := by simp [γ, hqeq]
      simp [hγ_eq, ← hy_eq, hne_y]
    · rw [List.getElem_append_left (by omega : 1 < q.tail.length)]
      intro hp1
      exact ht.2.2.1 (hp1 ▸ List.getElem_mem (by omega : 1 < q.tail.length))
  have hcons := cons_mem_fwdPaths_of_pfrom G hpv (j := j + 1) hγ_pfrom (by simp [γ, ht.2.1]) hγ_np
  have heq_q : p :: γ = q ++ [c] := by
    rcases q with _ | ⟨a, tl⟩; · simp at hlen
    simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
    simp [γ]
  rwa [heq_q] at hcons

/-! ## Section 4: Hard-core bridges, `pst_finInt_eq_fwdOcc`, and `termFin` bound -/

lemma hc_sum_eq_indepSets {lam : V → ℝ} (f : Finset V → ℝ) :
    ∑ σ : V → Bool, SCProb.hcWeight G lam σ * f (SCProb.occSet σ) =
      ∑ I ∈ indepSets G univ, (∏ v ∈ I, lam v) * f I := by
  have hfilt : ∑ σ : V → Bool, SCProb.hcWeight G lam σ * f (SCProb.occSet σ) =
      ∑ σ ∈ univ.filter (fun σ : V → Bool => IsIndep G (SCProb.occSet σ)),
        (∏ v ∈ SCProb.occSet σ, lam v) * f (SCProb.occSet σ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ => ?_
    unfold SCProb.hcWeight; split_ifs <;> simp
  rw [hfilt]
  refine Finset.sum_bij' (fun σ _ => SCProb.occSet σ) (fun I _ => fun z => decide (z ∈ I))
    ?_ ?_ ?_ ?_ ?_
  · intro σ hσ
    exact SCClock.mem_indepSets.2 ⟨Finset.subset_univ _, (mem_filter.1 hσ).2⟩
  · intro I hI
    rw [mem_filter]
    have hocc : SCProb.occSet (fun z => decide (z ∈ I)) = I := by
      ext z; simp [SCProb.occSet]
    exact ⟨mem_univ _, by rw [hocc]; exact (SCClock.mem_indepSets.1 hI).2⟩
  · intro σ _; funext z; simp [SCProb.occSet]
  · intro I _; ext z; simp [SCProb.occSet]
  · intro σ _; rfl

lemma sRow_eq_hcOcc {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v) {a z : V} (haz : G.Adj a z) :
    SCCutsPre.sRow (SCProb.hcMu G lam) a z = SCClock.hcOcc G lam (univ.erase a) z := by
  have hZpos : 0 < SCClock.Zw G lam univ := SCClock.Zw_pos hlam univ
  have htot : ∑ τ : V → Bool, SCProb.hcWeight G lam τ = SCClock.Zw G lam univ := by
    simpa [SCClock.Zw] using hc_sum_eq_indepSets G (lam := lam) (fun _ => (1 : ℝ))
  have hocc_eq : ∀ (y : V) (τ : V → Bool), SCCutsPre.occB y τ = SCClock.occ y (SCProb.occSet τ) :=
    fun y τ => by unfold SCCutsPre.occB SCClock.occ SCProb.occSet; simp
  have hEx_z : SCCutsPre.Ex (SCProb.hcMu G lam) (SCCutsPre.occB z) =
      (∑ I ∈ indepSets G univ, (∏ v ∈ I, lam v) * SCClock.occ z I) / SCClock.Zw G lam univ := by
    unfold SCCutsPre.Ex SCProb.hcMu
    rw [htot]
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, hocc_eq]
    rw [hc_sum_eq_indepSets]
  have hEx_a : 1 - SCCutsPre.Ex (SCProb.hcMu G lam) (SCCutsPre.occB a) =
      SCClock.Zw G lam (univ.erase a) / SCClock.Zw G lam univ := by
    unfold SCCutsPre.Ex SCProb.hcMu
    rw [htot]
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div, one_sub_div hZpos.ne', ← htot, ← Finset.sum_sub_distrib]
    congr 1
    have h1 : ∑ τ : V → Bool, (SCProb.hcWeight G lam τ - SCProb.hcWeight G lam τ * SCCutsPre.occB a τ) =
        ∑ τ : V → Bool, SCProb.hcWeight G lam τ * (1 - SCClock.occ a (SCProb.occSet τ)) :=
      Finset.sum_congr rfl fun τ _ => by rw [hocc_eq]; ring
    rw [h1, hc_sum_eq_indepSets G (lam := lam) (fun I => 1 - SCClock.occ a I)]
    unfold SCClock.Zw
    have hfilt : indepSets G (univ.erase a) = (indepSets G univ).filter (fun I => a ∉ I) := by
      ext I; simp only [mem_filter, SCClock.mem_indepSets, subset_univ, true_and]
      exact ⟨fun ⟨hs, hi⟩ => ⟨hi, fun ha => (mem_erase.1 (hs ha)).1 rfl⟩,
        fun ⟨hi, hna⟩ => ⟨fun y hy => mem_erase.2 ⟨fun h => hna (h ▸ hy), mem_univ y⟩, hi⟩⟩
    rw [hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun I _ => by unfold SCClock.occ; split_ifs <;> ring
  have hnum : ∑ I ∈ indepSets G univ, (∏ v ∈ I, lam v) * SCClock.occ z I =
      ∑ I ∈ indepSets G (univ.erase a), (∏ v ∈ I, lam v) * SCClock.occ z I := by
    have hsub : indepSets G (univ.erase a) ⊆ indepSets G univ := fun I hI =>
      SCClock.mem_indepSets.2 ⟨subset_univ _, (SCClock.mem_indepSets.1 hI).2⟩
    refine (Finset.sum_subset hsub fun I hIu hIna => ?_).symm
    have hI := (SCClock.mem_indepSets.1 hIu).2
    have haI : a ∈ I := by
      by_contra hna; apply hIna
      exact SCClock.mem_indepSets.2
        ⟨fun y hy => mem_erase.2 ⟨fun h => hna (h ▸ hy), mem_univ y⟩, hI⟩
    have hnz : z ∉ I := fun hz => hI a haI z hz haz
    simp [SCClock.occ, hnz]
  unfold SCCutsPre.sRow SCClock.hcOcc SCClock.hcE
  rw [hEx_z, hEx_a, hnum, div_div_div_cancel_right₀ hZpos.ne']

lemma dartOcc_eq_hcOcc {d : ℕ} {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v) {a z : V}
    (haz : G.Adj a z) (hlz : lam z = lamc d) :
    SCLarge.dartOcc G d lam a z = SCClock.hcOcc G lam (univ.erase a) z := by
  unfold SCLarge.dartOcc SCPositive.hcMean SCPositive.expect SCProb.hcMu
  have hne : z ≠ a := (G.ne_of_adj haz).symm
  have hupd : Function.update (Function.update lam a 0) z (lamc d) = Function.update lam a 0 := by
    funext v
    by_cases hv : v = z
    · subst hv; simp [hne, hlz]
    · simp [hv]
  rw [hupd]
  set lam' := Function.update lam a 0
  have hspin : ∀ σ : V → Bool, SCPositive.spinR σ z = SCClock.occ z (SCProb.occSet σ) :=
    fun σ => by unfold SCPositive.spinR SCClock.occ SCProb.occSet; simp
  have hZ : ∑ τ, SCProb.hcWeight G lam' τ = SCClock.Zw G lam (univ.erase a) := by
    have h1 := hc_sum_eq_indepSets G (lam := lam') (fun _ => (1 : ℝ))
    simp only [mul_one] at h1
    rw [h1]
    unfold SCClock.Zw
    have hsub : indepSets G (univ.erase a) ⊆ indepSets G univ := fun I hI =>
      SCClock.mem_indepSets.2 ⟨subset_univ _, (SCClock.mem_indepSets.1 hI).2⟩
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun I hI => Finset.prod_congr rfl fun v hv => ?_
      have hva : v ≠ a := (mem_erase.1 ((SCClock.mem_indepSets.1 hI).1 hv)).1
      simp [lam', hva]
    · intro I hIu hIna
      have haI : a ∈ I := by
        by_contra hna; apply hIna
        exact SCClock.mem_indepSets.2
          ⟨fun y hy => mem_erase.2 ⟨fun h => hna (h ▸ hy), mem_univ y⟩,
            (SCClock.mem_indepSets.1 hIu).2⟩
      exact Finset.prod_eq_zero haI (by simp [lam'])
  have hnum : ∑ σ, SCProb.hcWeight G lam' σ * SCPositive.spinR σ z =
      ∑ I ∈ indepSets G (univ.erase a), (∏ v ∈ I, lam v) * SCClock.occ z I := by
    simp_rw [hspin, hc_sum_eq_indepSets]
    have hsub : indepSets G (univ.erase a) ⊆ indepSets G univ := fun I hI =>
      SCClock.mem_indepSets.2 ⟨subset_univ _, (SCClock.mem_indepSets.1 hI).2⟩
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun I hI => ?_
      congr 1; refine Finset.prod_congr rfl fun v hv => ?_
      have hva : v ≠ a := (mem_erase.1 ((SCClock.mem_indepSets.1 hI).1 hv)).1
      simp [lam', hva]
    · intro I hIu hIna
      have haI : a ∈ I := by
        by_contra hna; apply hIna
        exact SCClock.mem_indepSets.2
          ⟨fun y hy => mem_erase.2 ⟨fun h => hna (h ▸ hy), mem_univ y⟩,
            (SCClock.mem_indepSets.1 hIu).2⟩
      rw [Finset.prod_eq_zero haI (by simp [lam']), zero_mul]
  rw [hZ]
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div, hnum]
  rfl

/-- Partition function factorizes across mutually disjoint non-adjacent components. -/
lemma Zw_biUnion_disj {lam : V → ℝ} {ι : Type*} [DecidableEq ι] (S : Finset ι) (T : ι → Finset V)
    (hdisj : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Disjoint (T a) (T b))
    (hnoadj : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∀ x ∈ T a, ∀ y ∈ T b, ¬ G.Adj x y) :
    SCClock.Zw G lam (S.biUnion T) = ∏ a ∈ S, SCClock.Zw G lam (T a) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [biUnion_empty, prod_empty]
    unfold SCClock.Zw
    have : indepSets G (∅ : Finset V) = {∅} := by
      ext I; simp only [SCClock.mem_indepSets, subset_empty, mem_singleton]
      exact ⟨And.left, fun h => ⟨h, by subst h; intro x hx; simp at hx⟩⟩
    rw [this]; simp
  | insert a S ha ih =>
    rw [biUnion_insert, prod_insert ha]
    have hdisj_a : Disjoint (T a) (S.biUnion T) := by
      rw [Finset.disjoint_biUnion_right]
      intro b hb; exact hdisj a (mem_insert_self _ _) b (mem_insert_of_mem hb) (fun h => ha (h ▸ hb))
    have hnoadj_a : ∀ x ∈ T a, ∀ y ∈ S.biUnion T, ¬ G.Adj x y := by
      intro x hx y hy
      obtain ⟨b, hb, hyb⟩ := mem_biUnion.1 hy
      exact hnoadj a (mem_insert_self _ _) b (mem_insert_of_mem hb) (fun h => ha (h ▸ hb)) x hx y hyb
    have hsplit : SCClock.Zw G lam (T a ∪ S.biUnion T) =
        SCClock.Zw G lam (T a) * SCClock.Zw G lam (S.biUnion T) := by
      unfold SCClock.Zw
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_product']
      refine (Finset.sum_bij' (fun (p : Finset V × Finset V) _ => p.1 ∪ p.2)
        (fun I _ => (I ∩ T a, I ∩ S.biUnion T)) ?_ ?_ ?_ ?_ ?_).symm
      · intro p hp
        obtain ⟨hp1, hp2⟩ := mem_product.1 hp
        obtain ⟨h1s, h1i⟩ := SCClock.mem_indepSets.1 hp1
        obtain ⟨h2s, h2i⟩ := SCClock.mem_indepSets.1 hp2
        refine SCClock.mem_indepSets.2 ⟨Finset.union_subset_union h1s h2s, fun x hx y hy => ?_⟩
        rcases mem_union.1 hx with hx1 | hx2 <;> rcases mem_union.1 hy with hy1 | hy2
        · exact h1i x hx1 y hy1
        · exact hnoadj_a x (h1s hx1) y (h2s hy2)
        · exact fun h => hnoadj_a y (h1s hy1) x (h2s hx2) h.symm
        · exact h2i x hx2 y hy2
      · intro I hI
        obtain ⟨hIs, hIi⟩ := SCClock.mem_indepSets.1 hI
        refine mem_product.2 ⟨SCClock.mem_indepSets.2 ⟨inter_subset_right,
            fun x hx y hy => hIi x (mem_inter.1 hx).1 y (mem_inter.1 hy).1⟩,
          SCClock.mem_indepSets.2 ⟨inter_subset_right,
            fun x hx y hy => hIi x (mem_inter.1 hx).1 y (mem_inter.1 hy).1⟩⟩
      · intro p hp
        obtain ⟨hp1, hp2⟩ := mem_product.1 hp
        have h1s := (SCClock.mem_indepSets.1 hp1).1
        have h2s := (SCClock.mem_indepSets.1 hp2).1
        ext <;> simp only [mem_inter, mem_union]
        · exact ⟨fun ⟨h, ht⟩ => h.elim id fun h2 => absurd (h2s h2) (Finset.disjoint_left.1 hdisj_a ht),
            fun h => ⟨Or.inl h, h1s h⟩⟩
        · exact ⟨fun ⟨h, ht⟩ => h.elim (fun h1 => absurd (h1s h1) (Finset.disjoint_right.1 hdisj_a ht)) id,
            fun h => ⟨Or.inr h, h2s h⟩⟩
      · intro I hI
        have hIs := (SCClock.mem_indepSets.1 hI).1
        ext x; simp only [mem_union, mem_inter]
        exact ⟨fun h => h.elim And.left And.left,
          fun h => (mem_union.1 (hIs h)).elim (fun ht => Or.inl ⟨h, ht⟩) (fun ht => Or.inr ⟨h, ht⟩)⟩
      · intro p hp
        obtain ⟨hp1, hp2⟩ := mem_product.1 hp
        have hd' : Disjoint p.1 p.2 := hdisj_a.mono (SCClock.mem_indepSets.1 hp1).1
          (SCClock.mem_indepSets.1 hp2).1
        exact (Finset.prod_union hd').symm
    rw [hsplit, ih (fun x hx y hy hne => hdisj x (mem_insert_of_mem hx) y (mem_insert_of_mem hy) hne)
      (fun x hx y hy hne => hnoadj x (mem_insert_of_mem hx) y (mem_insert_of_mem hy) hne)]

/-- Hard-core occupancy recursion at a star root whose children head disconnected components. -/
lemma hcOcc_star_recur {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v) {T : Finset V} {w : V} (hw : w ∈ T)
    (K : Finset V) (fc : V → Finset V)
    (herase : T.erase w = K.biUnion fc)
    (hdelN : delN G T w = K.biUnion (fun c => (fc c).erase c))
    (hdisj : ∀ c₁ ∈ K, ∀ c₂ ∈ K, c₁ ≠ c₂ → Disjoint (fc c₁) (fc c₂))
    (hnoadj : ∀ c₁ ∈ K, ∀ c₂ ∈ K, c₁ ≠ c₂ → ∀ a ∈ fc c₁, ∀ b ∈ fc c₂, ¬ G.Adj a b) :
    SCClock.hcOcc G lam T w =
      (lam w * ∏ c ∈ K, (1 - SCClock.hcOcc G lam (fc c) c)) /
        (1 + lam w * ∏ c ∈ K, (1 - SCClock.hcOcc G lam (fc c) c)) := by
  have hZpos : ∀ U : Finset V, 0 < SCClock.Zw G lam U := fun U => SCClock.Zw_pos hlam U
  have h1 : SCClock.Zw G lam (T.erase w) = ∏ c ∈ K, SCClock.Zw G lam (fc c) := by
    rw [herase]; exact Zw_biUnion_disj G K fc hdisj hnoadj
  have h2 : SCClock.Zw G lam (delN G T w) = ∏ c ∈ K, SCClock.Zw G lam ((fc c).erase c) := by
    rw [hdelN]
    exact Zw_biUnion_disj G K (fun c => (fc c).erase c)
      (fun c₁ hc₁ c₂ hc₂ hne => (hdisj c₁ hc₁ c₂ hc₂ hne).mono (erase_subset _ _) (erase_subset _ _))
      (fun c₁ hc₁ c₂ hc₂ hne a ha b hb =>
        hnoadj c₁ hc₁ c₂ hc₂ hne a (mem_of_mem_erase ha) b (mem_of_mem_erase hb))
  have hratio : ∏ c ∈ K, (1 - SCClock.hcOcc G lam (fc c) c) =
      SCClock.Zw G lam (delN G T w) / SCClock.Zw G lam (T.erase w) := by
    rw [h1, h2, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun c _ => ?_
    by_cases hc : c ∈ fc c
    · rw [SCClock.hcOcc_eq hlam hc, one_sub_div (hZpos _).ne', SCClock.Zw_delete lam hc]
      ring_nf
    · rw [SCClock.hcOcc_of_notMem lam hc, sub_zero, Finset.erase_eq_of_notMem hc,
        div_self (hZpos _).ne']
  rw [SCClock.hcOcc_eq hlam hw, SCClock.Zw_delete lam hw, hratio]
  have hZ1 := (hZpos (T.erase w)).ne'
  have hden : SCClock.Zw G lam (T.erase w) + lam w * SCClock.Zw G lam (delN G T w) ≠ 0 := by
    have : 0 < SCClock.Zw G lam (T.erase w) := hZpos _
    have : 0 ≤ lam w * SCClock.Zw G lam (delN G T w) := mul_nonneg (hlam w) (hZpos _).le
    linarith
  field_simp

/-- Conditioning `hcMu` on `insert p (univ \ I)` with `σ_p = 0` gives `SCClock.hcOcc` on free sites. -/
lemma pst_eq_hcOcc_free {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v) {I : Finset V} {p v : V}
    (hpI : p ∉ I) (hvI : v ∈ I) {σ : V → Bool} (hσ : 0 < SCProb.hcMu G lam σ) :
    pst (SCProb.hcMu G lam) I p v σ =
      SCClock.hcOcc G lam
        (I.filter (fun z => ∀ u', G.Adj z u' → u' ∉ I → u' ≠ p → σ u' = false)) v := by
  set τ₀ := Function.update σ p false
  set B := insert p (univ \ I)
  have hB_eq : B = univ \ I := Finset.insert_eq_of_mem (mem_sdiff.2 ⟨mem_univ p, hpI⟩)
  set F := I.filter (fun z => ∀ u', G.Adj z u' → u' ∉ I → u' ≠ p → σ u' = false)
  have hσ_w : 0 < SCProb.hcWeight G lam σ := by
    unfold SCProb.hcMu at hσ
    by_contra hle; push Not at hle
    have hnn : 0 ≤ SCProb.hcWeight G lam σ := by
      unfold SCProb.hcWeight; split_ifs
      · exact Finset.prod_nonneg fun z _ => hlam z
      · exact le_rfl
    have heq : SCProb.hcWeight G lam σ = 0 := le_antisymm hle hnn
    rw [heq, zero_div] at hσ; exact lt_irrefl 0 hσ
  have hσ_ind : IsIndep G (SCProb.occSet σ) := by
    by_contra hn; unfold SCProb.hcWeight at hσ_w; rw [if_neg hn] at hσ_w; exact lt_irrefl 0 hσ_w
  have hσ_lam : ∀ z ∈ SCProb.occSet σ, 0 < lam z := by
    intro z hz
    rcases (hlam z).lt_or_eq with hp | heq
    · exact hp
    · exfalso; unfold SCProb.hcWeight at hσ_w
      rw [if_pos hσ_ind, Finset.prod_eq_zero hz heq.symm] at hσ_w; exact lt_irrefl 0 hσ_w
  set E_ext := (SCProb.occSet τ₀) \ I
  have hE_sub : E_ext ⊆ SCProb.occSet σ := by
    intro z hz
    have hz1 := (mem_sdiff.1 hz).1
    simp only [SCProb.occSet, mem_filter, mem_univ, true_and, τ₀] at hz1 ⊢
    by_cases hzp : z = p
    · subst hzp; simp at hz1
    · rwa [Function.update_of_ne hzp] at hz1
  have hE_ind : IsIndep G E_ext := fun x hx y hy => hσ_ind x (hE_sub hx) y (hE_sub hy)
  have hE_pos : 0 < ∏ z ∈ E_ext, lam z := Finset.prod_pos fun z hz => hσ_lam z (hE_sub hz)
  have hZtot_pos : 0 < ∑ τ, SCProb.hcWeight G lam τ := by
    refine lt_of_lt_of_le hσ_w (Finset.single_le_sum (fun τ _ => ?_) (mem_univ σ))
    unfold SCProb.hcWeight; split_ifs
    · exact Finset.prod_nonneg fun z _ => hlam z
    · exact le_rfl
  -- Fibre characterization: `τ` agreeing with `τ₀` on `univ \ I` with `IsIndep G (occSet τ)`
  -- corresponds bijectively to `J ∈ indepSets G F` via `J = occSet τ ∩ I`.
  have hfib_sum : ∀ f : Finset V → ℝ,
      (∑ τ, if (∀ z ∈ B, τ z = τ₀ z) then SCProb.hcWeight G lam τ * f (SCProb.occSet τ ∩ I) else 0) =
      (∏ z ∈ E_ext, lam z) * ∑ J ∈ indepSets G F, (∏ z ∈ J, lam z) * f J := by
    intro f
    rw [Finset.mul_sum, ← Finset.sum_filter]
    have hfilt2 : ∑ τ ∈ univ.filter (fun τ => ∀ z ∈ B, τ z = τ₀ z),
          SCProb.hcWeight G lam τ * f (SCProb.occSet τ ∩ I) =
        ∑ τ ∈ univ.filter (fun τ => (∀ z ∈ B, τ z = τ₀ z) ∧ IsIndep G (SCProb.occSet τ)),
          (∏ z ∈ SCProb.occSet τ, lam z) * f (SCProb.occSet τ ∩ I) := by
      rw [← Finset.sum_filter_add_sum_filter_not (univ.filter (fun τ => ∀ z ∈ B, τ z = τ₀ z))
        (fun τ => IsIndep G (SCProb.occSet τ))]
      have hz : ∑ τ ∈ (univ.filter (fun τ => ∀ z ∈ B, τ z = τ₀ z)).filter
          (fun τ => ¬ IsIndep G (SCProb.occSet τ)),
          SCProb.hcWeight G lam τ * f (SCProb.occSet τ ∩ I) = 0 :=
        Finset.sum_eq_zero fun τ hτ => by
          unfold SCProb.hcWeight; rw [if_neg (mem_filter.1 hτ).2, zero_mul]
      rw [hz, add_zero, Finset.filter_filter]
      refine Finset.sum_congr rfl fun τ hτ => by
        unfold SCProb.hcWeight; rw [if_pos (mem_filter.1 hτ).2.2]
    rw [hfilt2]
    refine Finset.sum_bij' (fun τ _ => SCProb.occSet τ ∩ I)
      (fun J _ => fun z => if z ∈ I then decide (z ∈ J) else τ₀ z) ?_ ?_ ?_ ?_ ?_
    · intro τ hτ
      obtain ⟨hagree, hind⟩ := (mem_filter.1 hτ).2
      refine SCClock.mem_indepSets.2 ⟨fun z hz => ?_,
        fun x hx y hy => hind x (mem_inter.1 hx).1 y (mem_inter.1 hy).1⟩
      obtain ⟨hz_occ, hzI⟩ := mem_inter.1 hz
      refine mem_filter.2 ⟨hzI, fun u' hadj hu'I hu'p => ?_⟩
      by_contra hne
      have htrue : σ u' = true := Bool.eq_true_of_not_eq_false hne
      have hu'B : u' ∈ B := by rw [hB_eq]; exact mem_sdiff.2 ⟨mem_univ _, hu'I⟩
      have hτu' : τ u' = true := by
        rw [hagree u' hu'B]; simp [τ₀, Function.update_of_ne hu'p, htrue]
      exact hind z hz_occ u' (mem_filter.2 ⟨mem_univ _, hτu'⟩) hadj
    · intro J hJ
      obtain ⟨hJF, hJind⟩ := SCClock.mem_indepSets.1 hJ
      refine mem_filter.2 ⟨mem_univ _, fun z hz => ?_, fun x hx y hy => ?_⟩
      · rw [hB_eq, mem_sdiff] at hz; simp [hz.2]
      · simp only [SCProb.occSet, mem_filter, mem_univ, true_and] at hx hy
        by_cases hxI : x ∈ I <;> by_cases hyI : y ∈ I
        · simp only [if_pos hxI, decide_eq_true_eq] at hx
          simp only [if_pos hyI, decide_eq_true_eq] at hy
          exact hJind x hx y hy
        · simp only [if_pos hxI, decide_eq_true_eq] at hx
          simp only [if_neg hyI] at hy
          intro hadj
          have hyp : y ≠ p := by intro h; subst h; simp [τ₀] at hy
          have hσy : σ y = true := by simpa [τ₀, Function.update_of_ne hyp] using hy
          have := (mem_filter.1 (hJF hx)).2 y hadj hyI hyp
          rw [hσy] at this; exact Bool.noConfusion this
        · simp only [if_neg hxI] at hx
          simp only [if_pos hyI, decide_eq_true_eq] at hy
          intro hadj
          have hxp : x ≠ p := by intro h; subst h; simp [τ₀] at hx
          have hσx : σ x = true := by simpa [τ₀, Function.update_of_ne hxp] using hx
          have := (mem_filter.1 (hJF hy)).2 x hadj.symm hxI hxp
          rw [hσx] at this; exact Bool.noConfusion this
        · simp only [if_neg hxI] at hx; simp only [if_neg hyI] at hy
          exact hE_ind x (mem_sdiff.2 ⟨mem_filter.2 ⟨mem_univ _, hx⟩, hxI⟩)
            y (mem_sdiff.2 ⟨mem_filter.2 ⟨mem_univ _, hy⟩, hyI⟩)
    · intro τ hτ
      obtain ⟨hagree, -⟩ := (mem_filter.1 hτ).2
      funext z
      by_cases hz : z ∈ I
      · simp [hz, SCProb.occSet]
      · simp only [if_neg hz]
        exact (hagree z (by rw [hB_eq]; exact mem_sdiff.2 ⟨mem_univ _, hz⟩)).symm
    · intro J hJ
      ext z
      simp only [mem_inter, SCProb.occSet, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨h, hzI⟩ => by simpa [hzI] using h,
        fun hzJ => have hzI := (mem_filter.1 ((SCClock.mem_indepSets.1 hJ).1 hzJ)).1;
          ⟨by simpa [hzI] using hzJ, hzI⟩⟩
    · intro τ hτ
      obtain ⟨hagree, -⟩ := (mem_filter.1 hτ).2
      have hocc_split : SCProb.occSet τ = E_ext ∪ (SCProb.occSet τ ∩ I) := by
        ext z
        simp only [mem_union, mem_sdiff, mem_inter, SCProb.occSet, mem_filter, mem_univ, true_and, E_ext]
        by_cases hzI : z ∈ I
        · simp [hzI]
        · have hzB : z ∈ B := by rw [hB_eq]; exact mem_sdiff.2 ⟨mem_univ _, hzI⟩
          simp [hzI, hagree z hzB]
      have hdisj : Disjoint E_ext (SCProb.occSet τ ∩ I) :=
        Finset.disjoint_left.2 fun z hz1 hz2 => (mem_sdiff.1 hz1).2 (mem_inter.1 hz2).2
      conv_lhs => arg 1; rw [hocc_split, Finset.prod_union hdisj]
      rw [mul_assoc]
  unfold pst SCCutsPre.condE SCProb.hcMu
  have hnum_rw : (∑ τ, if (∀ z ∈ B, τ z = τ₀ z) then
        SCProb.hcWeight G lam τ / (∑ τ', SCProb.hcWeight G lam τ') * SCCutsPre.occB v τ else 0) =
      (∑ τ, if (∀ z ∈ B, τ z = τ₀ z) then
        SCProb.hcWeight G lam τ * SCClock.occ v (SCProb.occSet τ ∩ I) else 0) /
        (∑ τ', SCProb.hcWeight G lam τ') := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun τ _ => ?_
    split_ifs with h1
    · rw [div_mul_eq_mul_div]; congr 1
      unfold SCCutsPre.occB SCClock.occ SCProb.occSet; simp [hvI]
    · simp
  have hden_rw : (∑ τ, if (∀ z ∈ B, τ z = τ₀ z) then
        SCProb.hcWeight G lam τ / (∑ τ', SCProb.hcWeight G lam τ') else 0) =
      (∑ τ, if (∀ z ∈ B, τ z = τ₀ z) then SCProb.hcWeight G lam τ * (1 : ℝ) else 0) /
        (∑ τ', SCProb.hcWeight G lam τ') := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun τ _ => by split_ifs <;> simp
  rw [hnum_rw, hden_rw, div_div_div_cancel_right₀ hZtot_pos.ne']
  rw [hfib_sum (SCClock.occ v), hfib_sum (fun _ => 1), mul_div_mul_left _ _ hE_pos.ne']
  simp [SCClock.hcOcc, SCClock.hcE, SCClock.Zw]

/-- Helper: `q ∈ fwdPaths G p v j` implies `G.Adj (q.dropLast.getLastD p) (q.getLastD p)`. -/
lemma fwdPaths_adj_last {p v : V} {j : ℕ} {q : List V} (hq : q ∈ SCLarge.fwdPaths G p v j) :
    G.Adj (q.dropLast.getLastD p) (q.getLastD p) := by
  obtain ⟨hh, -, hch, hlen, -⟩ := (mem_fwdPaths_iff G).1 hq
  have hne : q ≠ [] := by intro h; simp [h] at hlen
  have hdl_ne : q.dropLast ≠ [] := by
    intro h; have := congrArg List.length h; simp [hlen] at this
  rw [getLastD_eq_getLast _ hdl_ne, List.getLast_eq_getElem, List.getElem_dropLast,
    getLastD_eq_getLast _ hne, List.getLast_eq_getElem]
  have hstep := List.isChain_iff_getElem.1 hch j (by omega)
  have h1 : q.dropLast.length - 1 = j := by simp [hlen]
  have h2 : q.length - 1 = j + 1 := by omega
  simpa [h1, h2] using hstep

lemma fwdPaths_dropLast {p v : V} {j : ℕ} {q : List V}
    (hq : q ∈ SCLarge.fwdPaths G p v (j + 1)) :
    q.dropLast ∈ SCLarge.fwdPaths G p v j := by
  obtain ⟨hh, hnd, hch, hlen, h1⟩ := (mem_fwdPaths_iff G).1 hq
  have hdl : q.dropLast = q.take (j + 2) := by rw [List.dropLast_eq_take]; simp [hlen]
  rw [mem_fwdPaths_iff, hdl]
  refine ⟨by rw [List.head?_take, if_neg (by omega)]; exact hh,
    hnd.sublist (List.take_sublist _ _), hch.take _,
    by rw [List.length_take]; omega,
    by rw [List.getElem?_take_of_lt (by omega)]; exact h1⟩

lemma fwdPaths_prefix_tail_eq {d : ℕ} {p v : V} {L : ℕ} (hpv : G.Adj p v) (hL : 2 ≤ L)
    (hFB : SCCutsPre.FullBall G d v L) {j : ℕ} (hj : j < L)
    {q : List V} (hq : q ∈ SCLarge.fwdPaths G p v j) {m : ℕ} (hm : j + m ≤ L)
    {r : List V} (hr : r ∈ SCLarge.fwdPaths G (q.dropLast.getLastD p) (q.getLastD p) m) :
    q ++ r.tail.tail ∈ SCLarge.fwdPaths G p v (j + m) ∧
    (q ++ r.tail.tail).getLastD p = r.getLastD (q.dropLast.getLastD p) := by
  set y := q.dropLast.getLastD p
  set w := q.getLastD p
  -- Prove by induction on `m`
  induction m generalizing r with
  | zero =>
    have hadj := fwdPaths_adj_last G hq
    have hreq : r = [y, w] := (fwdPaths_zero_iff G hadj).1 hr
    subst hreq; simp [hq, w]
  | succ m' ih =>
    obtain ⟨hrh, hrnd, hrch, hrlen, hr1⟩ := (mem_fwdPaths_iff G).1 hr
    have hrdl := fwdPaths_dropLast G hr
    obtain ⟨hprev, hprev_last⟩ := ih (by omega) hrdl
    set c := r.getLastD y
    -- `c` is in `kidsF G (r.dropLast.dropLast.getLastD y) (r.dropLast.getLastD y)`
    have hc_kids : c ∈ kidsF G ((q ++ r.dropLast.tail.tail).dropLast.getLastD p)
        ((q ++ r.dropLast.tail.tail).getLastD p) := by
      have hadj_c := fwdPaths_adj_last G hr
      have hne_prev : c ≠ (q ++ r.dropLast.tail.tail).dropLast.getLastD p := by
        cases m' with
        | zero =>
          have hrdl_eq : r.dropLast = [y, w] := (fwdPaths_zero_iff G (fwdPaths_adj_last G hq)).1 hrdl
          have hnil : r.dropLast.tail.tail = [] := by simp [hrdl_eq]
          rw [hnil, List.append_nil]
          -- `c` is last of `r` of length 3 (`r = [y, w, c]`), so `c ≠ y` by `r.Nodup`
          rcases r with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩⟩ <;> simp at hrlen
          simp only [List.head?_cons, Option.some.injEq, List.getElem?_cons_succ, List.getElem?_cons_zero] at hrh hr1
          subst hrh; subst hr1
          simp only [List.getLastD_cons, List.getLastD_nil, c]
          rw [List.nodup_cons] at hrnd
          intro heq; exact hrnd.1 (List.mem_cons_of_mem w (List.mem_singleton.2 heq.symm))
        | succ m'' =>
          have hdl_len : r.dropLast.tail.tail.length = m'' + 1 := by
            have := (mem_fwdPaths_iff G).1 hrdl
            simp [this.2.2.2.1]
          have hdl_ne : r.dropLast.tail.tail ≠ [] := by intro h; simp [h] at hdl_len
          have hdl_eq : (q ++ r.dropLast.tail.tail).dropLast = q ++ r.dropLast.tail.tail.dropLast := by
            rw [List.dropLast_append_of_ne_nil hdl_ne]
          -- `(q ++ r.dropLast.tail.tail).dropLast.getLastD p` is `r[m'' + 1]`
          have hlen_r : r.length = m'' + 4 := by omega
          have hr_nd := List.nodup_iff_injective_getElem.1 hrnd
          have hc_eq : c = r[m'' + 3]'(by omega) := by
            have hrne : r ≠ [] := by intro h; simp [h] at hrlen
            simp only [c, getLastD_eq_getLast _ hrne, List.getLast_eq_getElem]
            congr 1; omega
          have hpar_eq : (q ++ r.dropLast.tail.tail).dropLast.getLastD p = r[m'' + 1]'(by omega) := by
            rw [hdl_eq]
            cases m'' with
            | zero =>
              have : r.dropLast.tail.tail.dropLast = [] := by
                have := congrArg List.length (rfl : r.dropLast.tail.tail.dropLast = _)
                simp [hdl_len] at this; exact List.eq_nil_of_length_eq_zero (by simp [hdl_len])
              rw [this, List.append_nil]
              have hr1' : r[1]'(by omega) = w := by
                rw [List.getElem?_eq_getElem (by omega)] at hr1; exact Option.some.inj hr1
              exact hr1'.symm
            | succ m''' =>
              have hne2 : r.dropLast.tail.tail.dropLast ≠ [] := by
                intro h; have := congrArg List.length h; simp [hdl_len] at this
              rw [getLastD_append_of_ne_nil _ _ hne2, getLastD_eq_getLast _ hne2,
                List.getLast_eq_getElem, List.getElem_dropLast, List.getElem_tail, List.getElem_tail,
                List.getElem_dropLast]
              congr 1; simp [hdl_len]
          rw [hc_eq, hpar_eq]
          intro heq
          have := hr_nd (a₁ := ⟨m'' + 3, by omega⟩) (a₂ := ⟨m'' + 1, by omega⟩) heq
          simp at this
      have hlast_eq : (q ++ r.dropLast.tail.tail).getLastD p = r.dropLast.getLastD y := hprev_last
      rw [hlast_eq]
      exact mem_erase.2 ⟨hne_prev, (G.mem_neighborFinset _ _).2 hadj_c⟩
    have happ := fullBall_fwdPaths_append G hpv hL hFB (by omega) hprev hc_kids
    have htail_eq : r.tail.tail = r.dropLast.tail.tail ++ [c] := by
      have hrne : r ≠ [] := by intro h; simp [h] at hrlen
      have hrtne : r.tail ≠ [] := by
        intro h; have := congrArg List.length h; simp [hrlen] at this
      have hrttne : r.tail.tail ≠ [] := by
        intro h; have := congrArg List.length h; simp [hrlen] at this
      have h1 : r.dropLast.tail.tail = r.tail.tail.dropLast := by
        rcases r with _ | ⟨a0, _ | ⟨a1, tl⟩⟩ <;> simp at hrlen ⊢
        cases tl with
        | nil => simp at hrlen
        | cons a2 tl' => simp
      have h2 : r.tail.tail.getLast hrttne = c := by
        rcases r with _ | ⟨a0, _ | ⟨a1, tl⟩⟩ <;> simp at hrlen ⊢
        simp only [c, List.getLastD_cons]
        cases tl with
        | nil => simp at hrlen
        | cons a2 tl' =>
          rw [← getLastD_eq_getLast a1 (List.cons_ne_nil a2 tl')]
      rw [h1, ← h2, List.dropLast_append_getLast hrttne]
    rw [htail_eq, ← List.append_assoc]
    exact ⟨happ, by simp [c]⟩

/-- On `FullBall G d v (R + 2)`, `fwdSet G p v R` has exact `fwdOcc` on every descendant subtree. -/
lemma hcOcc_fullBall_fwdSet_eq_fwdOcc {d : ℕ} (hd : 2 ≤ d) {p v : V} {R : ℕ}
    (hpv : G.Adj p v) (hR : 1 ≤ R) (hFB : SCCutsPre.FullBall G d v (R + 2))
    {lam : V → ℝ} (hlam : ∀ y, 0 ≤ lam y)
    (hcrit : ∀ y ∈ fwdSet G p v R, lam y = lamc d) (σ : V → Bool) :
    ∀ n : ℕ, 1 ≤ n → n ≤ R → ∀ q ∈ SCLarge.fwdPaths G p v (R - n),
      SCClock.hcOcc G lam
        ((fwdSet G (q.dropLast.getLastD p) (q.getLastD p) n).filter
          (fun z => ∀ u', G.Adj z u' → u' ∉ fwdSet G p v R → u' ≠ p → σ u' = false))
        (q.getLastD p) =
      SCLarge.fwdOcc G d σ n (q.dropLast.getLastD p) (q.getLastD p) := by
  have hL2 : 2 ≤ R + 2 := by omega
  intro n
  induction n with
  | zero => intro h; omega
  | succ m ih =>
    intro _ hmR q hq
    set j := R - (m + 1)
    set y := q.dropLast.getLastD p
    set w := q.getLastD p
    have hadj_yw : G.Adj y w := fwdPaths_adj_last G hq
    have hw_in_I : w ∈ fwdSet G p v R :=
      (mem_fwdSet_iff G).2 ⟨j, by omega, q, hq, rfl⟩
    have hlamw : lam w = lamc d := hcrit w hw_in_I
    have hy_in_or_p : y ∈ fwdSet G p v R ∨ y = p := by
      rcases Nat.eq_zero_or_pos j with hj0 | hjpos
      · right
        have hqeq : q = [p, v] := (fwdPaths_zero_iff G hpv).1 (hj0 ▸ hq)
        simp [y, hqeq]
      · left
        have hdl : q.dropLast ∈ SCLarge.fwdPaths G p v (j - 1) := by
          have : j = (j - 1) + 1 := by omega
          exact fwdPaths_dropLast G (this ▸ hq)
        exact (mem_fwdSet_iff G).2 ⟨j - 1, by omega, q.dropLast, hdl, rfl⟩
    set Tf := (fwdSet G y w (m + 1)).filter
      (fun z => ∀ u', G.Adj z u' → u' ∉ fwdSet G p v R → u' ≠ p → σ u' = false)
    cases m with
    | zero =>
      have hfs1 : fwdSet G y w 1 = {w} := fwdSet_one G hadj_yw
      have hkids_out : ∀ c ∈ kidsF G y w, c ∉ fwdSet G p v R ∧ c ≠ p := by
        intro c hc
        have hqc := fullBall_fwdPaths_append G hpv hL2 hFB (by omega) hq hc
        have hj1 : j + 1 = R := by omega
        rw [hj1] at hqc
        constructor
        · intro hcin
          obtain ⟨j', hj', q', hq', heq⟩ := (mem_fwdSet_iff G).1 hcin
          have hqeq := fullBall_fwdPaths_tail_uniq G hFB (by omega) (by omega) hqc hq'
            (by simpa using heq.symm)
          have h1 := ((mem_fwdPaths_iff G).1 hqc).2.2.2.1
          have h2 := ((mem_fwdPaths_iff G).1 hq').2.2.2.1
          rw [hqeq] at h1; omega
        · intro hcp
          have ht := fwdPaths_tail_pfrom G hqc
          have hcmem : c ∈ (q ++ [c]).tail := by
            rcases q with _ | ⟨a, tl⟩
            · have := ((mem_fwdPaths_iff G).1 hq).2.2.2.1; simp at this
            · simp
          exact ht.2.2.1 (hcp ▸ hcmem)
      have hw_iff : w ∈ Tf ↔ ∀ c ∈ kidsF G y w, σ c = false := by
        simp only [Tf, hfs1, mem_filter, mem_singleton, true_and]
        constructor
        · intro h c hc
          exact h c ((G.mem_neighborFinset w c).1 (mem_of_mem_erase hc))
            (hkids_out c hc).1 (hkids_out c hc).2
        · intro h u' hadj hu'out hu'p
          have hne_y : u' ≠ y := by
            intro he; subst he
            rcases hy_in_or_p with hyI | hyp
            · exact hu'out hyI
            · exact hu'p hyp
          exact h u' (mem_erase.2 ⟨hne_y, (G.mem_neighborFinset w u').2 hadj⟩)
      by_cases hall : ∀ c ∈ kidsF G y w, σ c = false
      · have hTf_eq : Tf = {w} := by
          ext z; simp only [Tf, hfs1, mem_filter, mem_singleton]
          exact ⟨And.left, fun hz => ⟨hz, by rw [hz]; exact (mem_filter.1 (hw_iff.2 hall)).2⟩⟩
        rw [hTf_eq]
        have hocc_sing : SCClock.hcOcc G lam {w} w = lam w / (1 + lam w) := by
          rw [SCClock.hcOcc_eq hlam (mem_singleton_self w),
            SCClock.Zw_delete lam (mem_singleton_self w)]
          have he1 : ({w} : Finset V).erase w = ∅ := erase_singleton w
          have he2 : delN G {w} w = ∅ := by ext z; simp [delN]
          have hZ0 : SCClock.Zw G lam ∅ = 1 := by
            unfold SCClock.Zw
            have : indepSets G (∅ : Finset V) = {∅} := by
              ext I; simp only [SCClock.mem_indepSets, subset_empty, mem_singleton]
              exact ⟨And.left, fun h => ⟨h, by subst h; intro a ha; simp at ha⟩⟩
            rw [this]; simp
          rw [he1, he2, hZ0]; ring
        rw [hocc_sing, hlamw]
        simp only [SCLarge.fwdOcc]
        have hprod : ∏ c ∈ (G.neighborFinset w).erase y, (1 - SCPositive.spinR σ c) = 1 :=
          Finset.prod_eq_one fun c hc => by simp [SCPositive.spinR, hall c hc]
        rw [hprod, mul_one]
      · have hwnot : w ∉ Tf := fun hm => hall (hw_iff.1 hm)
        rw [SCClock.hcOcc_of_notMem lam hwnot]
        push Not at hall
        obtain ⟨c, hc, hctrue⟩ := hall
        have hc' : σ c = true := Bool.eq_true_of_not_eq_false hctrue
        simp only [SCLarge.fwdOcc]
        have hprod : ∏ c' ∈ (G.neighborFinset w).erase y, (1 - SCPositive.spinR σ c') = 0 :=
          Finset.prod_eq_zero hc (by simp [SCPositive.spinR, hc'])
        rw [hprod, mul_zero, zero_div]
    | succ m' =>
      -- `n = m' + 2`: every `G`-neighbour of `w` is `y` or a child `c ∈ kidsF G y w` (in `fwdSet G p v R`)
      have hw_mem : w ∈ Tf := by
        refine mem_filter.2 ⟨(mem_fwdSet_iff G).2 ⟨0, by omega, [y, w],
            (fwdPaths_zero_iff G hadj_yw).2 rfl, rfl⟩, fun u' hadj hu'out hu'p => ?_⟩
        exfalso
        by_cases huy : u' = y
        · subst huy; rcases hy_in_or_p with hyI | hyp
          · exact hu'out hyI
          · exact hu'p hyp
        · have hu'k : u' ∈ kidsF G y w := mem_erase.2 ⟨huy, (G.mem_neighborFinset w u').2 hadj⟩
          have hqu' := fullBall_fwdPaths_append G hpv hL2 hFB (by omega) hq hu'k
          exact hu'out ((mem_fwdSet_iff G).2 ⟨j + 1, by omega, q ++ [u'], hqu', by simp⟩)
      -- Decompose `fwdSet G y w (m' + 2) = insert w (biUnion (kidsF G y w) (fun c => fwdSet G w c (m' + 1)))`
      have hdecomp : fwdSet G y w (m' + 2) =
          insert w ((kidsF G y w).biUnion (fun c => fwdSet G w c (m' + 1))) := by
        ext z
        simp only [mem_fwdSet_iff, mem_insert, mem_biUnion]
        constructor
        · rintro ⟨s, hs, r, hr, rfl⟩
          cases s with
          | zero =>
            left; rw [(fwdPaths_zero_iff G hadj_yw).1 hr]; simp
          | succ s' =>
            right
            obtain ⟨hrh, hrnd, hrch, hrlen, hr1⟩ := (mem_fwdPaths_iff G).1 hr
            rcases r with _ | ⟨a0, _ | ⟨a1, _ | ⟨c, tl⟩⟩⟩ <;> simp at hrlen
            simp only [List.head?_cons, Option.some.injEq, List.getElem?_cons_succ, List.getElem?_cons_zero] at hrh hr1
            subst hrh; subst hr1
            rw [List.nodup_cons] at hrnd
            rw [List.isChain_cons_cons, List.isChain_cons_cons] at hrch
            have hc_ne_y : c ≠ y := fun he => hrnd.1 (by simp [he])
            have hc_kids : c ∈ kidsF G y w := mem_erase.2 ⟨hc_ne_y, (G.mem_neighborFinset w c).2 hrch.2.1⟩
            refine ⟨c, hc_kids, s', by omega, w :: c :: tl, ?_, ?_⟩
            · rw [mem_fwdPaths_iff]
              exact ⟨rfl, hrnd.2, List.isChain_cons_cons.2 ⟨hrch.2.1, hrch.2.2⟩, by simp; omega, rfl⟩
            · simp only [List.getLastD_cons]
        · rintro (rfl | ⟨c, hc, s', hs', r', hr', rfl⟩)
          · exact ⟨0, by omega, [y, w], (fwdPaths_zero_iff G hadj_yw).2 rfl, rfl⟩
          · have hqc := fullBall_fwdPaths_append G hpv hL2 hFB (by omega) hq hc
            have hqclast : (q ++ [c]).getLastD p = c := by simp
            have hqcdl : (q ++ [c]).dropLast.getLastD p = w := by rw [dropLast_append_singleton]
            have hr'' : r' ∈ SCLarge.fwdPaths G ((q ++ [c]).dropLast.getLastD p) ((q ++ [c]).getLastD p) s' := by
              rwa [hqcdl, hqclast]
            have hpref := fwdPaths_prefix_tail_eq G hpv hL2 hFB (by omega) hqc (by omega) hr''
            -- `y :: r'` is a suffix of `(q ++ [c]) ++ r'.tail.tail`, hence nodup!
            have hy_notMem : y ∉ r' := by
              intro hyr
              have hq1 := (mem_fwdPaths_iff G).1 hpref.1
              have hnd_full := hq1.2.1
              -- `y` appears in `q.dropLast` (at index `j`) while `r'` starts at `w` (index `j + 1` in `q`)
              have hfull_eq : (q ++ [c]) ++ r'.tail.tail = q.dropLast ++ (w :: r'.tail) := by
                have hqne : q ≠ [] := by intro h; have := ((mem_fwdPaths_iff G).1 hq).2.2.2.1; simp [h] at this
                have hr'1 := (mem_fwdPaths_iff G).1 hr'
                rcases r' with _ | ⟨b0, _ | ⟨b1, tl'⟩⟩ <;> simp at hr'1
                have hb0 := hr'1.1; have hb1 := hr'1.2.2.2.2; subst hb0; subst hb1
                simp only [List.tail_cons, List.append_assoc, List.cons_append, List.nil_append]
                conv_lhs => rw [← List.dropLast_append_getLast hqne]
                simp only [List.append_assoc, List.cons_append, List.nil_append]
                congr 1; congr 1
                exact (getLastD_eq_getLast p hqne).symm
              rw [hfull_eq, List.nodup_append] at hnd_full
              have hy_dl : y ∈ q.dropLast := by
                have hdl_ne : q.dropLast ≠ [] := by
                  intro h; have hlen0 := congrArg List.length h
                  have hlen_q := ((mem_fwdPaths_iff G).1 hq).2.2.2.1; simp [hlen_q] at hlen0
                exact getLastD_mem_of_ne_nil hdl_ne
              have hr'_eq : w :: r'.tail = r' := by
                have hr'1 := (mem_fwdPaths_iff G).1 hr'
                rcases r' with _ | ⟨b0, tl'⟩; · simp at hr'1
                simp at hr'1; have hb0 := hr'1.1; subst hb0; rfl
              rw [hr'_eq] at hnd_full
              exact hnd_full.2.2 y hy_dl y hyr rfl
            obtain ⟨h1, h2, h3, h4, h5⟩ := (mem_fwdPaths_iff G).1 hr'
            refine ⟨s' + 1, by omega, y :: r', ?_, ?_⟩
            · rw [mem_fwdPaths_iff]
              rcases r' with _ | ⟨b0, tl'⟩; · simp at h4
              simp only [List.head?_cons, Option.some.injEq] at h1; subst h1
              exact ⟨rfl, List.nodup_cons.2 ⟨hy_notMem, h2⟩,
                List.isChain_cons_cons.2 ⟨hadj_yw, h3⟩, by simp [h4], rfl⟩
            · rcases r' with _ | ⟨b0, _ | ⟨b1, tl'⟩⟩
              · simp at h4
              · simp at h4
              · simp only [List.getLastD_cons]
      set fc : V → Finset V := fun c =>
        (fwdSet G w c (m' + 1)).filter
          (fun z => ∀ u', G.Adj z u' → u' ∉ fwdSet G p v R → u' ≠ p → σ u' = false)
      -- Each `z ∈ fwdSet G w c (m' + 1)` has a unique `fwdPaths G p v (j + 1 + s)` starting with `q ++ [c]`
      have hpath_c : ∀ c ∈ kidsF G y w, ∀ z ∈ fwdSet G w c (m' + 1),
          ∃ s ≤ m', ∃ qz ∈ SCLarge.fwdPaths G p v (j + 1 + s),
            (q ++ [c]) <+: qz ∧ qz.getLastD p = z := by
        intro c hc z hz
        obtain ⟨s, hs, r, hr, rfl⟩ := (mem_fwdSet_iff G).1 hz
        have hqc := fullBall_fwdPaths_append G hpv hL2 hFB (by omega) hq hc
        have hqclast : (q ++ [c]).getLastD p = c := by
          rw [getLastD_append_of_ne_nil _ _ (List.cons_ne_nil _ _)]; rfl
        have hr' : r ∈ SCLarge.fwdPaths G ((q ++ [c]).dropLast.getLastD p) ((q ++ [c]).getLastD p) s := by
          rw [dropLast_append_singleton, hqclast]; exact hr
        obtain ⟨hmem, hlast⟩ := fwdPaths_prefix_tail_eq G hpv hL2 hFB (by omega) hqc (by omega) hr'
        exact ⟨s, by omega, (q ++ [c]) ++ r.tail.tail, hmem, List.prefix_append _ _,
          by rw [dropLast_append_singleton] at hlast; exact hlast⟩
      have herase : Tf.erase w = (kidsF G y w).biUnion fc := by
        ext z
        simp only [Tf, fc, mem_erase, mem_filter, hdecomp, mem_insert, mem_biUnion]
        constructor
        · rintro ⟨hne, ⟨rfl | ⟨c, hc, hzc⟩, hfilt⟩⟩
          · exact absurd rfl hne
          · exact ⟨c, hc, hzc, hfilt⟩
        · rintro ⟨c, hc, hzc, hfilt⟩
          have hne : z ≠ w := fun he => start_notMem_fwdSet G (he ▸ hzc)
          exact ⟨hne, Or.inr ⟨c, hc, hzc⟩, hfilt⟩
      have hdisj : ∀ c₁ ∈ kidsF G y w, ∀ c₂ ∈ kidsF G y w, c₁ ≠ c₂ → Disjoint (fc c₁) (fc c₂) := by
        intro c₁ hc₁ c₂ hc₂ hne
        rw [Finset.disjoint_left]
        intro z hz₁ hz₂
        obtain ⟨s₁, hs₁, q₁, hq₁, hp₁, hl₁⟩ := hpath_c c₁ hc₁ z (mem_filter.1 hz₁).1
        obtain ⟨s₂, hs₂, q₂, hq₂, hp₂, hl₂⟩ := hpath_c c₂ hc₂ z (mem_filter.1 hz₂).1
        have hqeq := fullBall_fwdPaths_tail_uniq G hFB (by omega) (by omega) hq₁ hq₂ (hl₁.trans hl₂.symm)
        subst hqeq
        have hlen_q := ((mem_fwdPaths_iff G).1 hq).2.2.2.1
        have h1 : q₁[j + 2]'(by have := ((mem_fwdPaths_iff G).1 hq₁).2.2.2.1; omega) = c₁ := by
          obtain ⟨t₁, ht₁⟩ := hp₁
          simp only [← ht₁, List.getElem_append_left (by simp [hlen_q] : j + 2 < (q ++ [c₁]).length)]
          simp [List.getElem_append_right (by omega : q.length ≤ j + 2), hlen_q]
        have h2 : q₁[j + 2]'(by have := ((mem_fwdPaths_iff G).1 hq₁).2.2.2.1; omega) = c₂ := by
          obtain ⟨t₂, ht₂⟩ := hp₂
          simp only [← ht₂, List.getElem_append_left (by simp [hlen_q] : j + 2 < (q ++ [c₂]).length)]
          simp [List.getElem_append_right (by omega : q.length ≤ j + 2), hlen_q]
        exact hne (h1.symm.trans h2)
      have hnoadj : ∀ c₁ ∈ kidsF G y w, ∀ c₂ ∈ kidsF G y w, c₁ ≠ c₂ →
          ∀ a ∈ fc c₁, ∀ b ∈ fc c₂, ¬ G.Adj a b := by
        intro c₁ hc₁ c₂ hc₂ hne a ha b hb hadj
        obtain ⟨s₁, hs₁, q₁, hq₁, hp₁, hl₁⟩ := hpath_c c₁ hc₁ a (mem_filter.1 ha).1
        obtain ⟨s₂, hs₂, q₂, hq₂, hp₂, hl₂⟩ := hpath_c c₂ hc₂ b (mem_filter.1 hb).1
        -- `b ≠ q₁.dropLast.getLastD p` (otherwise `q₁.dropLast` ends at `b`, contradicting `c₁ ≠ c₂` or `b = w`)
        have hb_ne_par : b ≠ q₁.dropLast.getLastD p := by
          intro hbp
          cases s₁ with
          | zero =>
            have hq₁eq : q₁ = q ++ [c₁] := by
              obtain ⟨t, ht⟩ := hp₁
              have hlen1 := ((mem_fwdPaths_iff G).1 hq₁).2.2.2.1
              have hlenq := ((mem_fwdPaths_iff G).1 hq).2.2.2.1
              have htlen : t.length = 0 := by have := congrArg List.length ht; simp [hlen1, hlenq] at this; omega
              rw [List.eq_nil_of_length_eq_zero htlen, List.append_nil] at ht; exact ht.symm
            have hbp' : b = w := by rw [hq₁eq, dropLast_append_singleton] at hbp; exact hbp
            exact start_notMem_fwdSet G (hbp' ▸ (mem_filter.1 hb).1)
          | succ s₁' =>
            have hq₁dl := fwdPaths_dropLast G hq₁
            have hqeq := fullBall_fwdPaths_tail_uniq G hFB (by change j + 1 + s₁' ≤ R + 2; omega)
              (by omega) hq₁dl hq₂ (hbp.symm.trans hl₂.symm)
            have hp₁' : (q ++ [c₁]) <+: q₁.dropLast := by
              obtain ⟨t, ht⟩ := hp₁
              have htne : t ≠ [] := by
                intro h; rw [h, List.append_nil] at ht
                have hlen1 := ((mem_fwdPaths_iff G).1 hq₁).2.2.2.1
                have hlenq := ((mem_fwdPaths_iff G).1 hq).2.2.2.1
                have := congrArg List.length ht; simp [hlen1, hlenq] at this
              rw [← ht, List.dropLast_append_of_ne_nil htne]
              exact List.prefix_append _ _
            rw [hqeq] at hp₁'
            have hlenq := ((mem_fwdPaths_iff G).1 hq).2.2.2.1
            have h1 : q₂[j + 2]'(by have := ((mem_fwdPaths_iff G).1 hq₂).2.2.2.1; omega) = c₁ := by
              obtain ⟨t₁, ht₁⟩ := hp₁'
              simp only [← ht₁, List.getElem_append_left (by simp [hlenq] : j + 2 < (q ++ [c₁]).length)]
              simp [List.getElem_append_right (by omega : q.length ≤ j + 2), hlenq]
            have h2 : q₂[j + 2]'(by have := ((mem_fwdPaths_iff G).1 hq₂).2.2.2.1; omega) = c₂ := by
              obtain ⟨t₂, ht₂⟩ := hp₂
              simp only [← ht₂, List.getElem_append_left (by simp [hlenq] : j + 2 < (q ++ [c₂]).length)]
              simp [List.getElem_append_right (by omega : q.length ≤ j + 2), hlenq]
            exact hne (h1.symm.trans h2)
        have hb_kids : b ∈ kidsF G (q₁.dropLast.getLastD p) (q₁.getLastD p) :=
          mem_erase.2 ⟨hb_ne_par, (G.mem_neighborFinset _ _).2 (hl₁.symm ▸ hadj)⟩
        have hq₁b := fullBall_fwdPaths_append G hpv hL2 hFB (by omega) hq₁ hb_kids
        have hqeq := fullBall_fwdPaths_tail_uniq G hFB (by omega) (by omega) hq₁b hq₂
          (by simpa using hl₂.symm)
        have hlenq := ((mem_fwdPaths_iff G).1 hq).2.2.2.1
        have hp₁b : (q ++ [c₁]) <+: q₁ ++ [b] := hp₁.trans (List.prefix_append _ _)
        rw [hqeq] at hp₁b
        have h1 : q₂[j + 2]'(by have := ((mem_fwdPaths_iff G).1 hq₂).2.2.2.1; omega) = c₁ := by
          obtain ⟨t₁, ht₁⟩ := hp₁b
          simp only [← ht₁, List.getElem_append_left (by simp [hlenq] : j + 2 < (q ++ [c₁]).length)]
          simp [List.getElem_append_right (by omega : q.length ≤ j + 2), hlenq]
        have h2 : q₂[j + 2]'(by have := ((mem_fwdPaths_iff G).1 hq₂).2.2.2.1; omega) = c₂ := by
          obtain ⟨t₂, ht₂⟩ := hp₂
          simp only [← ht₂, List.getElem_append_left (by simp [hlenq] : j + 2 < (q ++ [c₂]).length)]
          simp [List.getElem_append_right (by omega : q.length ≤ j + 2), hlenq]
        exact hne (h1.symm.trans h2)
      have hdelN : delN G Tf w = (kidsF G y w).biUnion (fun c => (fc c).erase c) := by
        ext z
        simp only [delN, mem_filter, herase, mem_biUnion, mem_erase]
        constructor
        · rintro ⟨⟨c, hc, hzc⟩, hnadj⟩
          refine ⟨c, hc, ?_, hzc⟩
          intro heq; rw [heq] at hnadj
          exact hnadj ((G.mem_neighborFinset w c).1 (mem_of_mem_erase hc))
        · rintro ⟨c, hc, hne, hzc⟩
          refine ⟨⟨c, hc, hzc⟩, ?_⟩
          intro hadj_wz
          have hzk : z ∈ kidsF G y w := by
            refine mem_erase.2 ⟨?_, (G.mem_neighborFinset w z).2 hadj_wz⟩
            intro hzy
            obtain ⟨s, hs, qz, hqz, hpz, hlz⟩ := hpath_c c hc z (mem_filter.1 hzc).1
            -- `qz` has length `j + 1 + s + 2 ≥ j + 3`, while `q.dropLast` has length `j + 1` (or `y = p`)
            rcases Nat.eq_zero_or_pos j with hj0 | hjpos
            · have hqeq : q = [p, v] := (fwdPaths_zero_iff G hpv).1 (hj0 ▸ hq)
              have hyp : y = p := by simp [y, hqeq]
              have ht := fwdPaths_tail_pfrom G hqz
              have hne' : qz.tail ≠ [] := by intro h; have := ht.2.1; simp [h] at this
              exact ht.2.2.1 (by rw [← hyp, ← hzy, ← hlz, ← ht.2.2.2]; exact getLastD_mem_of_ne_nil hne')
            · have hqdl : q.dropLast ∈ SCLarge.fwdPaths G p v (j - 1) := by
                have : j = (j - 1) + 1 := by omega
                exact fwdPaths_dropLast G (this ▸ hq)
              have hqeq := fullBall_fwdPaths_tail_uniq G hFB (by omega) (by omega) hqz hqdl
                (hlz.trans hzy)
              have h1 := ((mem_fwdPaths_iff G).1 hqz).2.2.2.1
              have h2 := ((mem_fwdPaths_iff G).1 hqdl).2.2.2.1
              rw [hqeq] at h1; omega
          have hqz_new := fullBall_fwdPaths_append G hpv hL2 hFB (by omega) hq hzk
          obtain ⟨s, hs, qz, hqz, hpz, hlz⟩ := hpath_c c hc z (mem_filter.1 hzc).1
          have hqeq := fullBall_fwdPaths_tail_uniq G hFB (by omega) (by omega) hqz hqz_new
            (hlz.trans (by simp))
          have hlen1 := ((mem_fwdPaths_iff G).1 hqz).2.2.2.1
          have hlen2 := ((mem_fwdPaths_iff G).1 hqz_new).2.2.2.1
          rw [hqeq] at hlen1 hpz
          have hs0 : s = 0 := by omega
          have hlenq := ((mem_fwdPaths_iff G).1 hq).2.2.2.1
          have heq1 : (q ++ [z])[j + 2]'(by simp [hlenq]) = z := by
            simp [List.getElem_append_right (by omega : q.length ≤ j + 2), hlenq]
          have heq2 : (q ++ [z])[j + 2]'(by simp [hlenq]) = c := by
            obtain ⟨t, ht⟩ := hpz
            simp only [← ht, List.getElem_append_left (by simp [hlenq] : j + 2 < (q ++ [c]).length)]
            simp [List.getElem_append_right (by omega : q.length ≤ j + 2), hlenq]
          exact hne (heq1.symm.trans heq2)
      rw [hcOcc_star_recur G hlam hw_mem (kidsF G y w) fc herase hdelN hdisj hnoadj, hlamw]
      have hprod_eq : ∏ c ∈ kidsF G y w, (1 - SCClock.hcOcc G lam (fc c) c) =
          ∏ c ∈ (G.neighborFinset w).erase y, (1 - SCLarge.fwdOcc G d σ (m' + 1) w c) := by
        refine Finset.prod_congr rfl fun c hc => ?_
        congr 1
        have hqc := fullBall_fwdPaths_append G hpv hL2 hFB (by omega) hq hc
        have hRsub : j + 1 = R - (m' + 1) := by omega
        rw [hRsub] at hqc
        have hih := ih (by omega) (by omega) (q ++ [c]) hqc
        have hqclast : (q ++ [c]).getLastD p = c := by
          rw [getLastD_append_of_ne_nil _ _ (List.cons_ne_nil _ _)]; rfl
        rw [dropLast_append_singleton, hqclast] at hih
        exact hih
      rw [hprod_eq]; rfl

lemma pst_finInt_eq_fwdOcc {d : ℕ} (hd : 2 ≤ d) {p v : V} {R : ℕ}
    (hpv : G.Adj p v) (hR : 1 ≤ R) (hFB : SCCutsPre.FullBall G d v (R + 2))
    {lam : V → ℝ} (hlam : ∀ y, 0 ≤ lam y)
    (hcrit : ∀ y ∈ fwdSet G p v R, lam y = lamc d)
    {σ : V → Bool} (hσ : 0 < SCProb.hcMu G lam σ) :
    pst (SCProb.hcMu G lam) (fwdSet G p v R) p v σ = SCLarge.fwdOcc G d σ R p v := by
  have hpI : p ∉ fwdSet G p v R := start_notMem_fwdSet G
  have hvI : v ∈ fwdSet G p v R :=
    (mem_fwdSet_iff G).2 ⟨0, by omega, [p, v], (fwdPaths_zero_iff G hpv).2 rfl, rfl⟩
  rw [pst_eq_hcOcc_free G hlam hpI hvI hσ]
  have hq0 : [p, v] ∈ SCLarge.fwdPaths G p v (R - R) := by
    rw [Nat.sub_self]; exact (fwdPaths_zero_iff G hpv).2 rfl
  have hres := hcOcc_fullBall_fwdSet_eq_fwdOcc G hd hpv hR hFB hlam hcrit σ R hR le_rfl [p, v] hq0
  simpa using hres

/-- On `FullBall G d v (R + 2)`, `|fwdOcc G d σ R p v - 1/d| ≤ C_sand / √R` via `SCAng.sand_*`. -/
lemma fwdOcc_near_inv_d {d : ℕ} (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ (p v : V) (R : ℕ), G.Adj p v → 1 ≤ R →
        SCCutsPre.FullBall G d v (R + 2) → ∀ σ : V → Bool,
          |SCLarge.fwdOcc G d σ R p v - (d : ℝ)⁻¹| ≤ C / Real.sqrt R := by
  obtain ⟨C, hC, hW⟩ := SCAng.sand_width hd
  refine ⟨C, hC, fun V _ _ G _ hdeg p v R hpv hR hFB σ => ?_⟩
  classical
  -- Step function picking the `i`-th forward child of a dart `(u, z)` when `|kidsF| = d`
  let step : V × V → Fin d → V × V := fun uz i =>
    if h : ((G.neighborFinset uz.2).erase uz.1).card = d then
      (uz.2, ((Finset.equivFinOfCardEq h).symm i).1)
    else (uz.2, uz.2)
  let walk : List (Fin d) → V × V := fun γ => γ.foldl step (p, v)
  have hwalk_path : ∀ γ : List (Fin d), γ.length ≤ R →
      ∃ q ∈ SCLarge.fwdPaths G p v γ.length,
        q.dropLast.getLastD p = (walk γ).1 ∧ q.getLastD p = (walk γ).2 := by
    intro γ
    induction γ using List.reverseRecOn with
    | nil =>
      intro _; exact ⟨[p, v], (fwdPaths_zero_iff G hpv).2 rfl, by simp [walk], by simp [walk]⟩
    | append_singleton γ i ih =>
      intro hlen
      simp only [List.length_append, List.length_singleton] at hlen
      obtain ⟨q, hq, hq1, hq2⟩ := ih (by omega)
      have ht := fwdPaths_tail_pfrom G hq
      have hdeg_z : G.degree (walk γ).2 = d + 1 := by
        rw [← hq2, ← ht.2.2.2]
        exact hFB.1 q.tail ht.1 (by omega)
      have hadj_uz : G.Adj (walk γ).1 (walk γ).2 := by
        rw [← hq1, ← hq2]; exact fwdPaths_adj_last G hq
      have hcard_k : ((G.neighborFinset (walk γ).2).erase (walk γ).1).card = d := by
        have hmem : (walk γ).1 ∈ G.neighborFinset (walk γ).2 :=
          (G.mem_neighborFinset _ _).2 hadj_uz.symm
        rw [Finset.card_erase_of_mem hmem, SimpleGraph.card_neighborFinset_eq_degree, hdeg_z]
        omega
      set c := ((Finset.equivFinOfCardEq hcard_k).symm i).1
      have hc_mem : c ∈ kidsF G (q.dropLast.getLastD p) (q.getLastD p) := by
        rw [hq1, hq2]; exact ((Finset.equivFinOfCardEq hcard_k).symm i).2
      have hqc := fullBall_fwdPaths_append G hpv (by omega) hFB (by omega) hq hc_mem
      have hwalk_eq : walk (γ ++ [i]) = ((walk γ).2, c) := by
        simp [walk, List.foldl_append, step, hcard_k, c]
      refine ⟨q ++ [c], by simpa using hqc, ?_, ?_⟩
      · rw [hwalk_eq, dropLast_append_singleton]; exact hq2
      · simp [hwalk_eq]
  let qTree : List (Fin d) → ℝ := fun γ =>
    SCLarge.fwdOcc G d σ (R - γ.length) (walk γ).1 (walk γ).2
  have htree : SCAng.IsCritOccTree d R qTree := by
    refine ⟨fun γ hγ => ?_, fun γ hγ => ?_, fun γ hγ => ?_⟩
    · obtain ⟨q, hq, hq1, hq2⟩ := hwalk_path γ (by omega)
      have ht := fwdPaths_tail_pfrom G hq
      have hdeg_z : G.degree (walk γ).2 = d + 1 := by
        rw [← hq2, ← ht.2.2.2]; exact hFB.1 q.tail ht.1 (by omega)
      have hadj_uz : G.Adj (walk γ).1 (walk γ).2 := by
        rw [← hq1, ← hq2]; exact fwdPaths_adj_last G hq
      have hcard_k : ((G.neighborFinset (walk γ).2).erase (walk γ).1).card = d := by
        have hmem : (walk γ).1 ∈ G.neighborFinset (walk γ).2 :=
          (G.mem_neighborFinset _ _).2 hadj_uz.symm
        rw [Finset.card_erase_of_mem hmem, SimpleGraph.card_neighborFinset_eq_degree, hdeg_z]
        omega
      have hsub : R - γ.length = (R - (γ.length + 1)) + 1 := by omega
      simp only [qTree, hsub, SCLarge.fwdOcc, SCAng.fwdV]
      have hprod : ∏ w ∈ (G.neighborFinset (walk γ).2).erase (walk γ).1,
            (1 - SCLarge.fwdOcc G d σ (R - (γ.length + 1)) (walk γ).2 w) =
          ∏ i : Fin d, (1 - SCLarge.fwdOcc G d σ (R - (γ ++ [i]).length)
            (walk (γ ++ [i])).1 (walk (γ ++ [i])).2) := by
        symm
        refine Finset.prod_bij (fun (i : Fin d) _ => ((Finset.equivFinOfCardEq hcard_k).symm i).1)
          (fun i _ => ((Finset.equivFinOfCardEq hcard_k).symm i).2)
          (fun i₁ _ i₂ _ h => (Finset.equivFinOfCardEq hcard_k).symm.injective (Subtype.ext h))
          (fun w hw => ⟨Finset.equivFinOfCardEq hcard_k ⟨w, hw⟩, mem_univ _, by simp⟩)
          (fun i _ => by simp [walk, List.foldl_append, step, hcard_k])
      rw [hprod]
    · simp only [qTree, hγ, Nat.sub_self, SCLarge.fwdOcc]
      exact SCPositive.spinR_nonneg σ _
    · simp only [qTree, hγ, Nat.sub_self, SCLarge.fwdOcc]
      exact SCPositive.spinR_le_one σ _
  have hmem1 : qTree [] ∈ SCAng.sandI d R := SCAng.sand_mem hd hR htree
  have hmem2 : (1 / (d : ℝ)) ∈ SCAng.sandI d R := SCAng.sand_fixed hd hR
  have hq0 : qTree [] = SCLarge.fwdOcc G d σ R p v := by simp [qTree, walk]
  have hd_eq : (1 / (d : ℝ)) = (d : ℝ)⁻¹ := one_div _
  rw [← hq0, ← hd_eq]
  unfold SCAng.sandI at hmem1 hmem2
  have hdist : |qTree [] - 1 / (d : ℝ)| ≤ |(SCAng.fwd d)^[R] 0 - (SCAng.fwd d)^[R - 1] 0| := by
    rw [Set.mem_uIcc] at hmem1 hmem2
    rcases hmem1 with ⟨h1l, h1r⟩ | ⟨h1l, h1r⟩ <;> rcases hmem2 with ⟨h2l, h2r⟩ | ⟨h2l, h2r⟩ <;>
      rw [abs_le] <;> constructor <;>
      first | linarith [le_abs_self ((SCAng.fwd d)^[R] 0 - (SCAng.fwd d)^[R - 1] 0),
        neg_le_abs ((SCAng.fwd d)^[R] 0 - (SCAng.fwd d)^[R - 1] 0)]
  exact hdist.trans (hW R hR)

/-! ## Section 5: `bRef` elimination, `GoodPrefix` properties, and `LgRows` -/

lemma fwdOcc_mem_Icc {d : ℕ} (hd : 2 ≤ d) (σ : V → Bool) :
    ∀ n u v, 0 ≤ SCLarge.fwdOcc G d σ n u v ∧ SCLarge.fwdOcc G d σ n u v ≤ 1
  | 0, _, v => ⟨SCPositive.spinR_nonneg σ v, SCPositive.spinR_le_one σ v⟩
  | n + 1, u, v => by
    simp only [SCLarge.fwdOcc]
    have hlam : 0 < lamc d := lamc_pos hd
    have hP : 0 ≤ ∏ w ∈ (G.neighborFinset v).erase u, (1 - SCLarge.fwdOcc G d σ n v w) :=
      Finset.prod_nonneg fun w _ => by linarith [(fwdOcc_mem_Icc hd σ n v w).2]
    have hnum : 0 ≤ lamc d * ∏ w ∈ (G.neighborFinset v).erase u, (1 - SCLarge.fwdOcc G d σ n v w) :=
      mul_nonneg hlam.le hP
    exact ⟨div_nonneg hnum (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩

lemma abs_one_sub_prod_le {α : Type*} [DecidableEq α] (S : Finset α) (g : α → ℝ)
    (hg : ∀ w ∈ S, 0 ≤ 1 + g w ∧ 1 + g w ≤ 2) :
    |1 - ∏ w ∈ S, (1 + g w)| ≤ (2 : ℝ) ^ S.card * ∑ w ∈ S, |g w| := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha, pow_succ]
    have hS := ih (fun w hw => hg w (mem_insert_of_mem hw))
    have hP0 : 0 ≤ ∏ w ∈ S, (1 + g w) :=
      Finset.prod_nonneg fun w hw => (hg w (mem_insert_of_mem hw)).1
    have hP2 : ∏ w ∈ S, (1 + g w) ≤ (2 : ℝ) ^ S.card := by
      calc ∏ w ∈ S, (1 + g w) ≤ ∏ _w ∈ S, (2 : ℝ) :=
            Finset.prod_le_prod₀ (fun w hw => (hg w (mem_insert_of_mem hw)).1)
              (fun w hw => (hg w (mem_insert_of_mem hw)).2)
        _ = (2 : ℝ) ^ S.card := by simp
    have hdiff : 1 - (1 + g a) * ∏ w ∈ S, (1 + g w) =
        (1 - ∏ w ∈ S, (1 + g w)) - g a * ∏ w ∈ S, (1 + g w) := by ring
    rw [hdiff]
    have hsum0 : 0 ≤ ∑ w ∈ S, |g w| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    calc |(1 - ∏ w ∈ S, (1 + g w)) - g a * ∏ w ∈ S, (1 + g w)|
        ≤ |1 - ∏ w ∈ S, (1 + g w)| + |g a * ∏ w ∈ S, (1 + g w)| := abs_sub _ _
      _ = |1 - ∏ w ∈ S, (1 + g w)| + |g a| * ∏ w ∈ S, (1 + g w) := by
          rw [abs_mul, abs_of_nonneg hP0]
      _ ≤ (2 : ℝ) ^ S.card * ∑ w ∈ S, |g w| + |g a| * (2 : ℝ) ^ S.card := by
          gcongr
      _ ≤ (2 : ℝ) ^ S.card * 2 * (|g a| + ∑ w ∈ S, |g w|) := by
          nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) S.card, abs_nonneg (g a)]

lemma sharpH_nonneg (h z : ℝ) : 0 ≤ sharpH h z := by
  unfold sharpH; split_ifs
  · exact abs_nonneg _
  · exact le_rfl

lemma abs_le_add_sharpH {h : ℝ} (hh : 0 ≤ h) (z : ℝ) : |z| ≤ h + sharpH h z := by
  unfold sharpH; split_ifs with h1
  · linarith
  · push Not at h1; linarith

lemma sharpH_mono_le {h₁ h₂ : ℝ} (hle : h₁ ≤ h₂) (z : ℝ) : sharpH h₂ z ≤ sharpH h₁ z := by
  unfold sharpH; split_ifs with h2 h1
  · exact le_rfl
  · exfalso; exact h1 (hle.trans h2)
  · exact abs_nonneg _
  · exact le_rfl

/-- Unconditional elimination of `bRef` in `cStep` in favor of `gRef` at a smaller threshold `h'`. -/
lemma cStep_le_sum_gRef {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {K NB : ℕ} {h : ℝ} (hh : 0 ≤ h) (R : ℕ) (θ : RPar K NB) (a₀ x : V)
    (u : List V) (s : ℕ) (σ : V → Bool) (hadj : G.Adj (prd a₀ u s) (vtx x u s)) :
    cStep d G h R θ a₀ x u s σ ≤
      (1 + (d : ℝ) * (2 : ℝ) ^ (2 * d + 2)) *
        ∑ w ∈ kidsF G (prd a₀ u s) (vtx x u s),
          sharpH (h / (2 * (d : ℝ) * (2 : ℝ) ^ d)) (gRef d G R θ x u s w σ) ^ 2 := by
  set K_kids := kidsF G (prd a₀ u s) (vtx x u s)
  set g : V → ℝ := fun w => gRef d G R θ x u s w σ
  set h' : ℝ := h / (2 * (d : ℝ) * (2 : ℝ) ^ d)
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hq_pos : (0 : ℝ) < 1 - (d : ℝ)⁻¹ := by
    have : (d : ℝ)⁻¹ ≤ 1 / 2 := inv_le_of_inv_le₀ (by positivity) (by norm_num; linarith)
    linarith
  have hq_ge : (1 / 2 : ℝ) ≤ 1 - (d : ℝ)⁻¹ := by
    have : (d : ℝ)⁻¹ ≤ 1 / 2 := inv_le_of_inv_le₀ (by positivity) (by norm_num; linarith)
    linarith
  have hg_rng : ∀ w ∈ K_kids, 0 ≤ 1 + g w ∧ 1 + g w ≤ 2 := by
    intro w _
    have hf := fwdOcc_mem_Icc G hd σ
      ((batAt R θ (batOf R θ s)).dep - (s - (batAt R θ (batOf R θ s)).start) - 1) (vtx x u s) w
    have h1g : 1 + g w = (1 - SCLarge.fwdOcc G d σ
        ((batAt R θ (batOf R θ s)).dep - (s - (batAt R θ (batOf R θ s)).start) - 1) (vtx x u s) w) /
        (1 - (d : ℝ)⁻¹) := by
      simp only [g, gRef]; rw [one_add_div hq_pos.ne']; congr 1; ring
    rw [h1g]
    exact ⟨div_nonneg (by linarith [hf.2]) hq_pos.le,
      (div_le_iff₀ hq_pos).2 (by linarith [hf.1, hq_ge])⟩
  have hP0 : 0 ≤ prodOne K_kids g := Finset.prod_nonneg fun w hw => (hg_rng w hw).1
  have hcardK : K_kids.card ≤ d := card_kidsF_le G hdeg hadj
  have hb_le : |bRef d G R θ a₀ x u s σ| ≤ (2 : ℝ) ^ d * ∑ w ∈ K_kids, |g w| := by
    unfold bRef
    have hden : (1 : ℝ) ≤ (d : ℝ) - 1 + prodOne K_kids g := by linarith
    rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < (d : ℝ) - 1 + prodOne K_kids g)]
    calc |1 - prodOne K_kids g| / ((d : ℝ) - 1 + prodOne K_kids g)
        ≤ |1 - prodOne K_kids g| / 1 :=
          div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hden
      _ = |1 - prodOne K_kids g| := div_one _
      _ ≤ (2 : ℝ) ^ K_kids.card * ∑ w ∈ K_kids, |g w| := abs_one_sub_prod_le K_kids g hg_rng
      _ ≤ (2 : ℝ) ^ d * ∑ w ∈ K_kids, |g w| := by
          refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => abs_nonneg _)
          exact pow_le_pow_right₀ (by norm_num) hcardK
  have hh'0 : 0 ≤ h' := by positivity
  have hh'_le : h' ≤ h := by
    refine div_le_self hh ?_
    have : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
    nlinarith
  have hsharp_b : sharpH h (bRef d G R θ a₀ x u s σ) ^ 2 ≤
      (d : ℝ) * (2 : ℝ) ^ (2 * d + 2) * ∑ w ∈ K_kids, sharpH h' (g w) ^ 2 := by
    unfold sharpH
    split_ifs with hge
    · have hsum_le : ∑ w ∈ K_kids, |g w| ≤ (d : ℝ) * h' + ∑ w ∈ K_kids, sharpH h' (g w) := by
        calc ∑ w ∈ K_kids, |g w| ≤ ∑ w ∈ K_kids, (h' + sharpH h' (g w)) :=
              Finset.sum_le_sum fun w _ => abs_le_add_sharpH hh'0 (g w)
          _ = (K_kids.card : ℝ) * h' + ∑ w ∈ K_kids, sharpH h' (g w) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          _ ≤ (d : ℝ) * h' + ∑ w ∈ K_kids, sharpH h' (g w) := by gcongr
      have hhalf : (2 : ℝ) ^ d * ((d : ℝ) * h') = h / 2 := by
        simp only [h']; field_simp
      have hbd1 : |bRef d G R θ a₀ x u s σ| ≤ (2 : ℝ) ^ (d + 1) * ∑ w ∈ K_kids, sharpH h' (g w) := by
        have h1 : |bRef d G R θ a₀ x u s σ| ≤ h / 2 + (2 : ℝ) ^ d * ∑ w ∈ K_kids, sharpH h' (g w) := by
          calc |bRef d G R θ a₀ x u s σ| ≤ (2 : ℝ) ^ d * ∑ w ∈ K_kids, |g w| := hb_le
            _ ≤ (2 : ℝ) ^ d * ((d : ℝ) * h' + ∑ w ∈ K_kids, sharpH h' (g w)) :=
                mul_le_mul_of_nonneg_left hsum_le (by positivity)
            _ = h / 2 + (2 : ℝ) ^ d * ∑ w ∈ K_kids, sharpH h' (g w) := by rw [mul_add, hhalf]
        rw [pow_succ]; linarith
      have hcs : (∑ w ∈ K_kids, sharpH h' (g w)) ^ 2 ≤
          (d : ℝ) * ∑ w ∈ K_kids, sharpH h' (g w) ^ 2 := by
        calc (∑ w ∈ K_kids, sharpH h' (g w)) ^ 2
            ≤ (K_kids.card : ℝ) * ∑ w ∈ K_kids, sharpH h' (g w) ^ 2 :=
              sq_sum_le_card_mul_sum_sq
          _ ≤ (d : ℝ) * ∑ w ∈ K_kids, sharpH h' (g w) ^ 2 := by
              refine mul_le_mul_of_nonneg_right (by exact_mod_cast hcardK)
                (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hsq : |bRef d G R θ a₀ x u s σ| ^ 2 ≤
          ((2 : ℝ) ^ (d + 1) * ∑ w ∈ K_kids, sharpH h' (g w)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hbd1 2
      have hexp : ((2 : ℝ) ^ (d + 1)) ^ 2 = (2 : ℝ) ^ (2 * d + 2) := by
        rw [← pow_mul]; congr 1; omega
      calc |bRef d G R θ a₀ x u s σ| ^ 2
          ≤ ((2 : ℝ) ^ (d + 1)) ^ 2 * (∑ w ∈ K_kids, sharpH h' (g w)) ^ 2 := by
            simpa [mul_pow] using hsq
        _ ≤ (2 : ℝ) ^ (2 * d + 2) * ((d : ℝ) * ∑ w ∈ K_kids, sharpH h' (g w) ^ 2) := by
            rw [hexp]; exact mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = (d : ℝ) * (2 : ℝ) ^ (2 * d + 2) * ∑ w ∈ K_kids, sharpH h' (g w) ^ 2 := by ring
    · simp only [zero_pow (by norm_num : 2 ≠ 0)]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hsharp_g : ∑ w ∈ K_kids, sharpH h (g w) ^ 2 ≤ ∑ w ∈ K_kids, sharpH h' (g w) ^ 2 :=
    Finset.sum_le_sum fun w _ =>
      pow_le_pow_left₀ (sharpH_nonneg h (g w)) (sharpH_mono_le hh'_le (g w)) 2
  unfold cStep
  change sharpH h (bRef d G R θ a₀ x u s σ) ^ 2 + ∑ w ∈ K_kids, sharpH h (g w) ^ 2 ≤ _
  linarith

lemma sharpH_gRef_sq_le_fwdF {d : ℕ} (hd : 2 ≤ d) {η η_L1 : ℝ} {R : ℕ}
    (hR_exp : 2 * (d : ℝ) * (2 : ℝ) ^ d ≤ Real.exp ((η_L1 - η) * (R : ℝ))) (p_out : ℝ) :
    sharpH ((Real.exp (-(η * (R : ℝ))) / (1 - (d : ℝ)⁻¹)) / (2 * (d : ℝ) * (2 : ℝ) ^ d))
        (((d : ℝ)⁻¹ - p_out) / (1 - (d : ℝ)⁻¹)) ^ 2 ≤
      ((1 - (d : ℝ)⁻¹)⁻¹) ^ 2 *
        (((d : ℝ)⁻¹ - p_out) ^ 2 *
          (if Real.exp (-(η_L1 * (R : ℝ))) ≤ |(d : ℝ)⁻¹ - p_out| then 1 else 0)) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hq_pos : (0 : ℝ) < 1 - (d : ℝ)⁻¹ := by
    have : (d : ℝ)⁻¹ ≤ 1 / 2 := inv_le_of_inv_le₀ (by positivity) (by norm_num; linarith)
    linarith
  have hM_pos : (0 : ℝ) < 2 * (d : ℝ) * (2 : ℝ) ^ d := by positivity
  unfold sharpH
  split_ifs with hge hge2
  · rw [mul_one, abs_div, abs_of_pos hq_pos, div_pow, sq_abs, inv_pow, div_eq_inv_mul]
  · exfalso; apply hge2
    rw [abs_div, abs_of_pos hq_pos, div_div, mul_comm (1 - (d : ℝ)⁻¹), ← div_div,
      div_le_div_iff_of_pos_right hq_pos] at hge
    have hthr : Real.exp (-(η_L1 * (R : ℝ))) ≤ Real.exp (-(η * (R : ℝ))) / (2 * (d : ℝ) * (2 : ℝ) ^ d) := by
      rw [le_div_iff₀ hM_pos]
      calc Real.exp (-(η_L1 * (R : ℝ))) * (2 * (d : ℝ) * (2 : ℝ) ^ d)
          ≤ Real.exp (-(η_L1 * (R : ℝ))) * Real.exp ((η_L1 - η) * (R : ℝ)) :=
            mul_le_mul_of_nonneg_left hR_exp (Real.exp_pos _).le
        _ = Real.exp (-(η * (R : ℝ))) := by rw [← Real.exp_add]; congr 1; ring
    exact hthr.trans hge
  · simp only [zero_pow (by norm_num : 2 ≠ 0)]; positivity
  · simp

/-- Depth-independent deterministic condition implied by `liveAt` at batch `bIdx`. -/
def GoodPrefix {K : ℕ} (d : ℕ) (c0 : ℝ) (W : V → ℝ) (O : Finset V) (R : ℕ)
    (ℓ : Fin K → ℕ) (bIdx : ℕ) (a₀ x : V) (u : List V) : Prop :=
  let B := batAt R (ℓ, (fun _ _ => 2 * R : Fin K → Fin (nbMax c0) → ℕ)) bIdx
  chkPre O u B.start ∧
    chkJ1 G d c0 W O R (decide (B.start = 0)) (prd a₀ u B.start) (vtx x u B.start)

lemma liveAt_imp_goodPrefix {d K : ℕ} {c0 : ℝ} {W : V → ℝ} {O : Finset V} {R : ℕ}
    {ℓ : Fin K → ℕ} {T : Fin K → Fin (nbMax c0) → ℕ} {bIdx : ℕ} {a₀ x : V} {u : List V}
    (hlive : liveAt G d c0 W O R (ℓ, T) a₀ x u bIdx) :
    GoodPrefix G d c0 W O R ℓ bIdx a₀ x u := by
  have hchk := hlive bIdx le_rfl
  unfold GoodPrefix; dsimp only
  have hst := (batAt_start_indep R ℓ T (fun _ _ => 2 * R) bIdx).1
  rw [← hst]
  exact ⟨hchk.1, hchk.2.1⟩

lemma goodPrefix_take_iff {d K : ℕ} {c0 : ℝ} {W : V → ℝ} {O : Finset V} {R : ℕ}
    {ℓ : Fin K → ℕ} {bIdx : ℕ} {a₀ x : V} {u : List V} {s : ℕ}
    (hBs : (batAt R (ℓ, (fun _ _ => 2 * R : Fin K → Fin (nbMax c0) → ℕ)) bIdx).start ≤ s) :
    GoodPrefix G d c0 W O R ℓ bIdx a₀ x (u.take (s + 1)) ↔
      GoodPrefix G d c0 W O R ℓ bIdx a₀ x u := by
  set B := batAt R (ℓ, (fun _ _ => 2 * R : Fin K → Fin (nbMax c0) → ℕ)) bIdx
  have hpre : chkPre O (u.take (s + 1)) B.start ↔ chkPre O u B.start := by
    unfold chkPre
    rw [List.take_take, min_eq_left (by omega)]
  have hvtx : vtx x (u.take (s + 1)) B.start = vtx x u B.start := by
    unfold vtx
    by_cases hlen : B.start < u.length
    · rw [List.getD_eq_getElem _ _ (by rw [List.length_take]; omega), List.getElem_take,
        List.getD_eq_getElem _ _ hlen]
    · rw [List.getD_eq_default _ _ (by rw [List.length_take]; omega),
        List.getD_eq_default _ _ (by omega)]
  have hprd : prd a₀ (u.take (s + 1)) B.start = prd a₀ u B.start := by
    unfold prd
    split_ifs with h0
    · rfl
    · by_cases hlen : B.start - 1 < u.length
      · rw [List.getD_eq_getElem _ _ (by rw [List.length_take]; omega), List.getElem_take,
          List.getD_eq_getElem _ _ hlen]
      · rw [List.getD_eq_default _ _ (by rw [List.length_take]; omega),
          List.getD_eq_default _ _ (by omega)]
  change chkPre O (u.take (s + 1)) B.start ∧
      chkJ1 G d c0 W O R (decide (B.start = 0)) (prd a₀ (u.take (s + 1)) B.start)
        (vtx x (u.take (s + 1)) B.start) ↔
    chkPre O u B.start ∧
      chkJ1 G d c0 W O R (decide (B.start = 0)) (prd a₀ u B.start) (vtx x u B.start)
  rw [hpre, hvtx, hprd]

/-- Neighbour comparison of `Vc` iterated along a vertex list chain. -/
lemma Vc_chain_le {d : ℕ} {W : V → ℝ} {CV : ℝ} (hCV : 1 ≤ CV)
    (hnbr : ∀ y z, G.Adj y z → SCCutsPre.Vc G d W y ≤ CV * SCCutsPre.Vc G d W z) :
    ∀ (l : List V), l.IsChain G.Adj → ∀ (i j : ℕ) (hi : i < l.length) (hj : j < l.length),
      i ≤ j → SCCutsPre.Vc G d W (l[j]'hj) ≤ CV ^ (j - i) * SCCutsPre.Vc G d W (l[i]'hi) := by
  intro l hch i j hi hj hij
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this; simp
  | succ m ih =>
    rcases Nat.lt_or_eq_of_le hij with hlt | rfl
    · have hadj := List.isChain_iff_getElem.1 hch m (by omega)
      have h1 := hnbr (l[m + 1]'hj) (l[m]'(by omega)) hadj.symm
      have h2 := ih (by omega) (by omega)
      have hsub : m + 1 - i = (m - i) + 1 := by omega
      rw [hsub, pow_succ']
      calc SCCutsPre.Vc G d W (l[m + 1]'hj)
          ≤ CV * SCCutsPre.Vc G d W (l[m]'(by omega)) := h1
        _ ≤ CV * (CV ^ (m - i) * SCCutsPre.Vc G d W (l[i]'hi)) :=
            mul_le_mul_of_nonneg_left h2 (by linarith)
        _ = CV * CV ^ (m - i) * SCCutsPre.Vc G d W (l[i]'hi) := by ring
    · simp

/-- From `GoodPrefix` on a prefix `u_pre ∈ rtPre G a₀ x s` (`B.start ≤ s ≤ B.start + B.len`),
derive all local geometric, criticality, and bias conditions at dart `a' → z'`. -/
lemma goodPrefix_local_props {d K : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {C_P7 CV : ℝ} {h0_P4 : ℕ}
    (hCV1 : 1 ≤ CV) (hP7_nn : 0 ≤ C_P7)
    (hP4_ball : ∀ (y : V) (h : ℕ), h0_P4 ≤ h → SCCutsPre.V0c G d y ≤ ((d : ℝ)⁻¹) ^ h →
      SCCutsPre.FullBall G d y (h / 5))
    (hP6_cmp : ∀ (O : Finset V) (a y : V) (J j : ℕ), G.Adj a y → 1 ≤ j →
      ∑ l ∈ SCCutsPre.survivors G O a y j,
        ((d : ℝ)⁻¹) ^ j * SCCutsPre.bDart G d O (l.dropLast.getLastD y) (l.getLastD y) J ≤
      SCCutsPre.bPlus G d O a y (J + j))
    (hP7_bd : ∀ (lam : V → ℝ) (O : Finset V),
      (∀ v, 0 ≤ lam v ∧ lam v ≤ lamc d) → (∀ v, v ∉ O → lam v = lamc d) →
      ∀ (a z : V) (J : ℕ), G.Adj a z → lam z = lamc d → 1 ≤ J →
        |SCClock.hcOcc G lam (univ.erase a) z - (d : ℝ)⁻¹| ≤
          C_P7 * (1 / Real.sqrt J + Real.sqrt (SCCutsPre.bPlus G d O a z (J + 4))))
    {lamLo Cb c0 : ℝ} (hlo : 0 < lamLo) (hc0 : 0 < c0) (hc0h : c0 ≤ 1 / 2)
    (hc0_CV : 2 * Real.logb (d : ℝ) CV ≤ Hc c0 / 2)
    (hc0_H : 60 ≤ Hc c0)
    {lam : V → ℝ} {O : Finset V} {W : V → ℝ} {a₀ x : V}
    (hrow : RowOK G d lamLo Cb lam O W a₀ x)
    (hV0_le_Vc : ∀ y, SCCutsPre.V0c G d y ≤ SCCutsPre.Vc G d W y)
    (hVc_nbr : ∀ y z, G.Adj y z → SCCutsPre.Vc G d W y ≤ CV * SCCutsPre.Vc G d W z)
    {R : ℕ} (hR2 : 2 ≤ R)
    (hR_h0 : h0_P4 ≤ ⌊Hc c0 * (R : ℝ)⌋₊)
    {ℓ : Fin K → ℕ} (hℓ : ℓ ∈ lenParSet c0 K R) (hK : 2 ≤ K)
    {bIdx s : ℕ} (hbIdx : bIdx < nBat R (ℓ, (fun _ _ => 2 * R : Fin K → Fin (nbMax c0) → ℕ)))
    (hs_mem : s ∈ Icc (batAt R (ℓ, (fun _ _ => 2 * R : Fin K → Fin (nbMax c0) → ℕ)) bIdx).start
      ((batAt R (ℓ, (fun _ _ => 2 * R : Fin K → Fin (nbMax c0) → ℕ)) bIdx).start +
        (batAt R (ℓ, (fun _ _ => 2 * R : Fin K → Fin (nbMax c0) → ℕ)) bIdx).len))
    {u : List V} (hu : u ∈ rtPre G a₀ x s)
    (hgood : GoodPrefix G d c0 W O R ℓ bIdx a₀ x u)
    {z' : V} (hz' : z' ∈ kidsF G (prd a₀ u s) (vtx x u s)) :
    let a' := vtx x u s
    SCCutsPre.Vc G d W a' ≤ (d : ℝ) ^ (-(R : ℝ) / (10 * c0)) ∧
    SCCutsPre.Vc G d W z' ≤ (d : ℝ) ^ (-(R : ℝ) / (10 * c0)) ∧
    SCCutsPre.FullBall G d z' (6 * R + 2) ∧
    (∀ sD_val, sD_val ≤ 3 * R + 1 → SCLarge.CritBranch G d lamLo lam a' z' sD_val) ∧
    SCLarge.BiasOK G d lam a' z' (R / 4) (2 * C_P7 * Real.exp (-(Real.log (d : ℝ) / 2 * (R : ℝ)))) := by
  set Tdum : Fin K → Fin (nbMax c0) → ℕ := fun _ _ => 2 * R
  have hθ : (ℓ, Tdum) ∈ parSet c0 K R := mem_product.2 ⟨hℓ, Fintype.mem_piFinset.2 fun _ =>
    Fintype.mem_piFinset.2 fun _ => mem_Icc.2 ⟨le_rfl, by simp only [Tdum]; omega⟩⟩
  set B := batAt R (ℓ, Tdum) bIdx
  have hBlen : 1 ≤ B.len ∧ B.len ≤ R := (batAt_tiling hc0 hc0h hK (by omega) hθ).1 bIdx hbIdx
  obtain ⟨hs1, hs2⟩ := mem_Icc.1 hs_mem
  set t := s - B.start
  have htR : t ≤ R := by omega
  set p_B := prd a₀ u B.start
  set v_B := vtx x u B.start
  set a' := vtx x u s
  have hup := rtPre_mem_props G hu
  have hadj_B : G.Adj p_B v_B := rtPre_adj_prd_vtx G hrow.dart hu hs1
  have hadj_a'z' : G.Adj a' z' := (G.mem_neighborFinset a' z').1 (mem_of_mem_erase hz')
  have hlam0 : ∀ v, 0 ≤ lam v := fun v => by
    rcases hrow.lam_ok v with h | h
    · rw [h]
    · exact hlo.le.trans h.1
  have hlam_le : ∀ v, lam v ≤ lamc d := fun v => by
    rcases hrow.lam_ok v with h | h
    · rw [h]; exact (lamc_pos hd).le
    · exact h.2
  -- 1. `bPlus G d O p_B v_B (jHor d R) ≤ (d⁻¹)^(1000 * R)`
  have hbPlus_B : SCCutsPre.bPlus G d O p_B v_B (jHor d R) ≤ ((d : ℝ)⁻¹) ^ (1000 * R) := by
    have hj1 : (if decide (B.start = 0) = true then SCCutsPre.bPlus G d O p_B v_B (jHor d R)
        else SCCutsPre.bDart G d O p_B v_B (jHor d R)) ≤ ((d : ℝ)⁻¹) ^ (1000 * R) := hgood.2.2
    by_cases hB0 : B.start = 0
    · rwa [if_pos (decide_eq_true hB0)] at hj1
    · rw [if_neg (by simp [hB0])] at hj1
      have hvB_notO : v_B ∉ O := by
        have hv_mem : v_B ∈ (u.take (B.start + 1)).tail := by
          have hv_eq : v_B = u[B.start]'(by omega) := rtPre_vtx_eq_getElem G hu hs1
          rw [hv_eq, List.mem_iff_getElem]
          refine ⟨B.start - 1, ?_, ?_⟩
          · simp [List.length_take]; omega
          · simp [List.getElem_tail, List.getElem_take, show B.start - 1 + 1 = B.start by omega]
        exact hgood.1 v_B hv_mem
      simpa [SCCutsPre.bDart, hvB_notO] using hj1
  -- 2. `Vc` bounds at `v_B`, `a'`, `z'`
  have hVc_B : SCCutsPre.Vc G d W v_B ≤ (d : ℝ) ^ (-(3 * Hc c0 * (R : ℝ) / 2)) := hgood.2.1
  have hd_gt1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hd_pos : (0 : ℝ) < d := by linarith
  have hCV_pow : CV ^ (R + 1) ≤ (d : ℝ) ^ (Hc c0 * (R : ℝ) / 2) := by
    have hCV_pos : 0 < CV := by linarith
    have hlogCV : 0 ≤ Real.logb (d : ℝ) CV := Real.logb_nonneg hd_gt1 hCV1
    have hR1 : (R + 1 : ℝ) ≤ 2 * (R : ℝ) := by
      have : (2 : ℝ) ≤ R := by exact_mod_cast hR2
      linarith
    have heq : CV ^ (R + 1) = (d : ℝ) ^ (((R + 1 : ℕ) : ℝ) * Real.logb (d : ℝ) CV) := by
      conv_lhs => rw [← Real.rpow_natCast CV (R + 1), ← Real.rpow_logb hd_pos hd_gt1.ne' hCV_pos,
        ← Real.rpow_mul hd_pos.le, mul_comm]
    rw [heq]
    refine Real.rpow_le_rpow_of_exponent_le hd_gt1.le ?_
    push_cast
    calc ((R : ℝ) + 1) * Real.logb (d : ℝ) CV
        ≤ (2 * (R : ℝ)) * Real.logb (d : ℝ) CV :=
          mul_le_mul_of_nonneg_right hR1 hlogCV
      _ = (2 * Real.logb (d : ℝ) CV) * (R : ℝ) := by ring
      _ ≤ (Hc c0 / 2) * (R : ℝ) :=
          mul_le_mul_of_nonneg_right hc0_CV (Nat.cast_nonneg R)
      _ = Hc c0 * (R : ℝ) / 2 := by ring
  have hVc_a' : SCCutsPre.Vc G d W a' ≤ (d : ℝ) ^ (-(R : ℝ) / (10 * c0)) := by
    have hch := Vc_chain_le G hCV1 hVc_nbr u hup.2.2.1 B.start s (by omega) (by omega) hs1
    rw [← rtPre_vtx_eq_getElem G hu hs1, ← rtPre_vtx_eq_getElem G hu le_rfl] at hch
    have hVnn : 0 ≤ SCCutsPre.Vc G d W v_B := Vc_nonneg' G d hd hdeg hrow.W_nn v_B
    have hpow_le : CV ^ (s - B.start) ≤ CV ^ (R + 1) := pow_le_pow_right₀ hCV1 (by omega)
    calc SCCutsPre.Vc G d W a' ≤ CV ^ (s - B.start) * SCCutsPre.Vc G d W v_B := hch
      _ ≤ CV ^ (R + 1) * (d : ℝ) ^ (-(3 * Hc c0 * (R : ℝ) / 2)) :=
          mul_le_mul hpow_le hVc_B hVnn (by positivity)
      _ ≤ (d : ℝ) ^ (Hc c0 * (R : ℝ) / 2) * (d : ℝ) ^ (-(3 * Hc c0 * (R : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_right hCV_pow (by positivity)
      _ = (d : ℝ) ^ (-(R : ℝ) / (10 * c0)) := by
          rw [← Real.rpow_add hd_pos]; congr 1; unfold Hc; ring
  have hVc_z' : SCCutsPre.Vc G d W z' ≤ (d : ℝ) ^ (-(R : ℝ) / (10 * c0)) := by
    have hch := Vc_chain_le G hCV1 hVc_nbr u hup.2.2.1 B.start s (by omega) (by omega) hs1
    rw [← rtPre_vtx_eq_getElem G hu hs1, ← rtPre_vtx_eq_getElem G hu le_rfl] at hch
    have hstep := hVc_nbr z' a' hadj_a'z'.symm
    have hVnn : 0 ≤ SCCutsPre.Vc G d W v_B := Vc_nonneg' G d hd hdeg hrow.W_nn v_B
    have hpow_le : CV ^ (s - B.start + 1) ≤ CV ^ (R + 1) := pow_le_pow_right₀ hCV1 (by omega)
    calc SCCutsPre.Vc G d W z' ≤ CV * SCCutsPre.Vc G d W a' := hstep
      _ ≤ CV * (CV ^ (s - B.start) * SCCutsPre.Vc G d W v_B) :=
          mul_le_mul_of_nonneg_left hch (by linarith)
      _ = CV ^ (s - B.start + 1) * SCCutsPre.Vc G d W v_B := by rw [pow_succ']; ring
      _ ≤ CV ^ (R + 1) * (d : ℝ) ^ (-(3 * Hc c0 * (R : ℝ) / 2)) :=
          mul_le_mul hpow_le hVc_B hVnn (by positivity)
      _ ≤ (d : ℝ) ^ (Hc c0 * (R : ℝ) / 2) * (d : ℝ) ^ (-(3 * Hc c0 * (R : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_right hCV_pow (by positivity)
      _ = (d : ℝ) ^ (-(R : ℝ) / (10 * c0)) := by
          rw [← Real.rpow_add hd_pos]; congr 1; unfold Hc; ring
  -- 3. `FullBall` at `v_B` and `z'` of radius `10 * R`
  set h_ball := ⌊Hc c0 * (R : ℝ)⌋₊
  have hball_ge : 10 * R ≤ h_ball / 5 := by
    have h1 : (50 * R + 5 : ℝ) ≤ Hc c0 * (R : ℝ) := by
      have hR2r : (2 : ℝ) ≤ R := by exact_mod_cast hR2
      nlinarith
    have h2 : 50 * R + 5 ≤ h_ball := Nat.le_floor (by exact_mod_cast h1)
    omega
  have hrpow_le_inv : (d : ℝ) ^ (-(R : ℝ) / (10 * c0)) ≤ ((d : ℝ)⁻¹) ^ h_ball := by
    have heq : (-(R : ℝ) / (10 * c0)) = -(Hc c0 * (R : ℝ)) := by unfold Hc; ring
    rw [heq, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hd_pos.le]
    exact Real.rpow_le_rpow_of_exponent_le hd_gt1.le
      (neg_le_neg (Nat.floor_le (by unfold Hc; positivity)))
  have hFB_B : SCCutsPre.FullBall G d v_B (10 * R) := by
    have hV0B : SCCutsPre.V0c G d v_B ≤ ((d : ℝ)⁻¹) ^ h_ball := by
      refine (hV0_le_Vc v_B).trans (hVc_B.trans ?_)
      refine (Real.rpow_le_rpow_of_exponent_le hd_gt1.le ?_).trans hrpow_le_inv
      unfold Hc; have : (0 : ℝ) ≤ R / (10 * c0) := by positivity
      linarith [show -(3 * (1 / (10 * c0)) * (R : ℝ) / 2) = -(3 / 2) * ((R : ℝ) / (10 * c0)) by ring,
        show -(R : ℝ) / (10 * c0) = -((R : ℝ) / (10 * c0)) by ring]
    exact fullBall_mono G hball_ge (hP4_ball v_B h_ball hR_h0 hV0B)
  have hFB_z' : SCCutsPre.FullBall G d z' (6 * R + 2) := by
    have hV0z : SCCutsPre.V0c G d z' ≤ ((d : ℝ)⁻¹) ^ h_ball :=
      (hV0_le_Vc z').trans (hVc_z'.trans hrpow_le_inv)
    exact fullBall_mono G (by omega) (hP4_ball z' h_ball hR_h0 hV0z)
  -- 4. Path extension from `p_B → v_B` to any `γ ∈ fwdPaths G a' z' j` (`j ≤ 4 * R`):
  --    gives a simple path `w_walk ∈ pfrom G v_B` avoiding `p_B` and `O` (of length `t + 1 + j + 1`).
  have hwalk_ext : ∀ (j : ℕ), j ≤ 4 * R → ∀ γ ∈ SCLarge.fwdPaths G a' z' j,
      let w_walk := u.drop B.start ++ γ.tail
      w_walk ∈ Walks.pfrom G v_B ∧ w_walk.length = (t + 1 + j) + 1 ∧ p_B ∉ w_walk ∧
      w_walk.getLastD v_B = γ.getLastD a' ∧
      w_walk.dropLast.getLastD v_B = γ.getD j a' ∧
      ∀ y ∈ w_walk.tail, y ∉ O := by
    intro j hj γ hγ
    have hγt := fwdPaths_tail_pfrom G hγ
    obtain ⟨hγh, hγnd, hγch, hγlen, hγ1⟩ := (mem_fwdPaths_iff G).1 hγ
    set u_seg := u.drop B.start
    set w_walk := u_seg ++ γ.tail
    have huseg_len : u_seg.length = t + 1 := by simp [u_seg, hup.2.2.2.1]; omega
    have huseg_ne : u_seg ≠ [] := by intro h; simp [h] at huseg_len
    have hγt_ne : γ.tail ≠ [] := by intro h; have := hγt.2.1; simp [h] at this
    have huseg_head : u_seg.head? = some v_B := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega : 0 < u_seg.length)]
      simp only [u_seg, List.getElem_drop, add_zero, Option.some.injEq]
      exact (rtPre_vtx_eq_getElem G hu hs1).symm
    have huseg_last : u_seg.getLast huseg_ne = a' := by
      rw [List.getLast_eq_getElem]
      simp only [u_seg, List.getElem_drop, huseg_len, Nat.add_sub_cancel, show B.start + t = s by omega]
      exact (rtPre_vtx_eq_getElem G hu le_rfl).symm
    have hγt_head : γ.tail.head? = some z' := (Walks.mem_pfrom.1 hγt.1).1
    have hw_len : w_walk.length = (t + 1 + j) + 1 := by
      simp [w_walk, huseg_len, hγt.2.1]; omega
    have hw_head : w_walk.head? = some v_B := by
      rw [List.head?_append_of_ne_nil _ huseg_ne]; exact huseg_head
    have hw_ch : w_walk.IsChain G.Adj := by
      rw [List.isChain_append]
      refine ⟨hup.2.2.1.drop B.start, (Walks.mem_pfrom.1 hγt.1).2.2, fun c hc d0 hd0 => ?_⟩
      rw [Option.mem_def, List.getLast?_eq_some_getLast huseg_ne, Option.some.injEq] at hc
      rw [Option.mem_def, hγt_head, Option.some.injEq] at hd0
      rw [← hc, huseg_last, ← hd0]; exact hadj_a'z'
    have hw_nb : ∀ (k : ℕ) (hk : k + 2 < w_walk.length), w_walk[k + 2]'hk ≠ w_walk[k]'(by omega) := by
      intro k hk
      by_cases h1 : k + 2 < u_seg.length
      · rw [List.getElem_append_left h1, List.getElem_append_left (by omega)]
        intro heq
        have := (List.nodup_iff_injective_getElem.1 (hup.2.1.sublist (List.drop_sublist _ _)))
          (a₁ := ⟨k + 2, h1⟩) (a₂ := ⟨k, by change k < u_seg.length; omega⟩) heq
        simp at this
      · by_cases h2 : u_seg.length ≤ k
        · rw [List.getElem_append_right (by omega), List.getElem_append_right h2]
          intro heq
          have := (List.nodup_iff_injective_getElem.1 (Walks.mem_pfrom.1 hγt.1).2.1)
            (a₁ := ⟨k + 2 - u_seg.length, by simp [w_walk] at hk; omega⟩)
            (a₂ := ⟨k - u_seg.length, by simp [w_walk] at hk; omega⟩) heq
          simp at this; omega
        · -- Crossing the joint `u_seg` / `γ.tail`: either `k + 2 = t + 1` (joint at `a'`) or `k + 1 = t + 1` (joint at `z'`)
          by_cases hkt : k + 2 = u_seg.length
          · -- `w_walk[k + 2] = z'`, `w_walk[k] = u[s - 1] = prd a₀ u s`
            have hleft : w_walk[k + 2]'hk = z' := by
              rw [List.getElem_append_right (by omega)]
              have h0 : k + 2 - u_seg.length = 0 := by omega
              simp only [h0]
              have := hγt_head; rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at this
              exact Option.some.inj this
            have hright : w_walk[k]'(by omega) = prd a₀ u s := by
              rw [List.getElem_append_left (by omega)]
              have hspos : 1 ≤ s := by omega
              rw [(rtPre_prd_eq G hu le_rfl).2 hspos]
              simp only [u_seg, List.getElem_drop]
              congr 1; omega
            rw [hleft, hright]
            exact (mem_erase.1 hz').1
          · -- `k + 1 = u_seg.length`, so `w_walk[k] = a'`, `w_walk[k + 2] = γ[2]`
            have hk_eq : k + 1 = u_seg.length := by omega
            have hleft : w_walk[k + 2]'hk = γ[2]'(by omega) := by
              rw [List.getElem_append_right (by omega)]
              have h1' : k + 2 - u_seg.length = 1 := by omega
              simp only [h1', List.getElem_tail]
            have hright : w_walk[k]'(by omega) = γ[0]'(by omega) := by
              rw [List.getElem_append_left (by omega)]
              have h0eq : γ[0]'(by omega) = a' := by
                rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hγh
                exact Option.some.inj hγh
              rw [h0eq, ← huseg_last, List.getLast_eq_getElem]
              congr 1; omega
            rw [hleft, hright]
            intro heq
            have := (List.nodup_iff_injective_getElem.1 hγnd)
              (a₁ := ⟨2, by omega⟩) (a₂ := ⟨0, by omega⟩) heq
            simp at this
    have hw_nd : w_walk.Nodup := fullBall_nbw_nodup G hFB_B w_walk hw_head hw_ch hw_nb (by omega)
    have hw_pfrom : w_walk ∈ Walks.pfrom G v_B := Walks.mem_pfrom.2 ⟨hw_head, hw_nd, hw_ch⟩
    have hw_npB : p_B ∉ w_walk := by
      refine fullBall_avoid_pred G hadj_B (by omega) hFB_B hw_pfrom (by omega) fun h1lt => ?_
      rcases Nat.eq_zero_or_pos t with ht0 | htpos
      · have h1eq : w_walk[1]'h1lt = z' := by
          rw [List.getElem_append_right (by omega)]
          have : 1 - u_seg.length = 0 := by omega
          simp only [this]
          have := hγt_head; rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at this
          exact Option.some.inj this
        have hst : s = B.start := by omega
        rw [h1eq]
        simpa [p_B, hst] using (mem_erase.1 hz').1
      · rw [List.getElem_append_left (by omega : 1 < u_seg.length)]
        simp only [u_seg, List.getElem_drop]
        change u[B.start + 1]'(by omega) ≠ prd a₀ u B.start
        rcases Nat.eq_zero_or_pos B.start with hB0 | hBpos
        · rw [(rtPre_prd_eq G hu hs1).1 hB0]
          intro heq; exact hup.2.2.2.2 (heq ▸ List.getElem_mem _)
        · rw [(rtPre_prd_eq G hu hs1).2 hBpos]
          intro heq
          have := (List.nodup_iff_injective_getElem.1 hup.2.1)
            (a₁ := ⟨B.start + 1, by omega⟩) (a₂ := ⟨B.start - 1, by omega⟩) heq
          simp at this; omega
    have hw_last : w_walk.getLastD v_B = γ.getLastD a' := by
      rw [getLastD_append_of_ne_nil _ _ hγt_ne]
      have hne1 : γ.tail ≠ [] := hγt_ne
      rw [getLastD_eq_getLast _ hne1, ← getLastD_eq_getLast z' hne1]
      exact hγt.2.2.2
    have hw_dl_last : w_walk.dropLast.getLastD v_B = γ.getD j a' := by
      rw [List.dropLast_append_of_ne_nil hγt_ne]
      cases j with
      | zero =>
        have hγ0 : γ = [a', z'] := (fwdPaths_zero_iff G hadj_a'z').1 hγ
        rw [hγ0, List.tail_cons, List.dropLast_singleton, List.append_nil,
          getLastD_eq_getLast _ huseg_ne, huseg_last]; rfl
      | succ j' =>
        have hdl_ne : γ.tail.dropLast ≠ [] := by
          intro h; have := congrArg List.length h; simp [hγt.2.1] at this
        rw [getLastD_append_of_ne_nil _ _ hdl_ne, getLastD_eq_getLast _ hdl_ne,
          List.getLast_eq_getElem, List.getElem_dropLast, List.getElem_tail,
          List.getD_eq_getElem _ _ (by omega)]
        congr 1; simp [hγt.2.1]
    have hw_noO : ∀ y ∈ w_walk.tail, y ∉ O := by
      have hm1 : 1 ≤ t + 1 + j := by omega
      have hmJ : t + 1 + j ≤ jHor d R := by unfold jHor; omega
      have hlt : SCCutsPre.bPlus G d O p_B v_B (jHor d R) < ((d : ℝ)⁻¹) ^ (t + 1 + j) := by
        refine lt_of_le_of_lt hbPlus_B ?_
        have hdinv_pos : (0 : ℝ) < (d : ℝ)⁻¹ := inv_pos.2 hd_pos
        have hdinv_lt1 : (d : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hd_gt1
        exact pow_lt_pow_right_of_lt_one₀ hdinv_pos hdinv_lt1 (by omega)
      exact avoid_O_of_bPlus_lt G hd hdeg hadj_B hm1 hmJ hlt hw_pfrom hw_len hw_npB
    exact ⟨hw_pfrom, hw_len, hw_npB, hw_last, hw_dl_last, hw_noO⟩
  -- 5. `CritBranch`
  have hcrit_br : ∀ sD_val, sD_val ≤ 3 * R + 1 → SCLarge.CritBranch G d lamLo lam a' z' sD_val := by
    intro sD_val hsD
    have hnotO : ∀ j ≤ 4 * R, ∀ γ ∈ SCLarge.fwdPaths G a' z' j, γ.getLastD a' ∉ O := by
      intro j hj γ hγ
      obtain ⟨hwp, hwlen, -, hwlast, -, hwnoO⟩ := hwalk_ext j hj γ hγ
      have hne : (u.drop B.start ++ γ.tail) ≠ [] := by intro h; simp [h] at hwlen
      have hmem_tail : (u.drop B.start ++ γ.tail).getLastD v_B ∈ (u.drop B.start ++ γ.tail).tail := by
        rcases heq : (u.drop B.start ++ γ.tail) with _ | ⟨b0, tl⟩
        · exact absurd heq hne
        · have htlne : tl ≠ [] := by
            intro h; rw [h] at heq; have hlen' := congrArg List.length heq
            rw [hwlen] at hlen'; simp only [List.length_singleton] at hlen'; omega
          rw [getLastD_eq_getLast _ (List.cons_ne_nil b0 tl), List.getLast_cons htlne]
          exact List.getLast_mem htlne
      exact hwlast ▸ hwnoO _ hmem_tail
    refine ⟨Or.inl (hrow.crit z' ?_), fun j hj1 hjs γ hγ =>
      hrow.crit _ (hnotO j (by omega) γ hγ)⟩
    have h0 := hnotO 0 (by omega) [a', z'] ((fwdPaths_zero_iff G hadj_a'z').2 rfl)
    simpa using h0
  -- 6. `BiasOK`
  have hbias : SCLarge.BiasOK G d lam a' z' (R / 4)
      (2 * C_P7 * Real.exp (-(Real.log (d : ℝ) / 2 * (R : ℝ)))) := by
    intro j hj γ hγ
    obtain ⟨hwp, hwlen, hwnp, hwlast, hwdl, hwnoO⟩ := hwalk_ext j (by omega) γ hγ
    set m := t + 1 + j
    have hm1 : 1 ≤ m := by omega
    have hm2R : m ≤ 2 * R := by omega
    set a'' := γ.getD j a'
    set z'' := γ.getLastD a'
    have hsurv : (u.drop B.start ++ γ.tail) ∈ SCCutsPre.survivors G O p_B v_B m := by
      unfold SCCutsPre.survivors
      rw [mem_filter]
      exact ⟨hwp, hwlen, hwnp, fun y hy => hwnoO y (List.dropLast_subset _ hy)⟩
    have hcmp := hP6_cmp O p_B v_B (d ^ R + 4) m hadj_B hm1
    have hsingle : ((d : ℝ)⁻¹) ^ m * SCCutsPre.bDart G d O a'' z'' (d ^ R + 4) ≤
        SCCutsPre.bPlus G d O p_B v_B (d ^ R + 4 + m) := by
      refine le_trans ?_ hcmp
      rw [← hwdl, ← hwlast]
      refine Finset.single_le_sum
        (f := fun l => ((d : ℝ)⁻¹) ^ m * SCCutsPre.bDart G d O (l.dropLast.getLastD v_B) (l.getLastD v_B) (d ^ R + 4))
        (fun l hl => mul_nonneg (by positivity) ?_) hsurv
      have hlp := Walks.mem_pfrom.1 (mem_filter.1 hl).1
      have hlen_l := (mem_filter.1 hl).2.1
      have hne_l : l ≠ [] := by intro h; simp [h] at hlen_l
      have hdl_ne : l.dropLast ≠ [] := by
        intro h; have := congrArg List.length h; simp [hlen_l] at this; omega
      have hadj_l : G.Adj (l.dropLast.getLastD v_B) (l.getLastD v_B) := by
        rw [getLastD_eq_getLast _ hdl_ne, List.getLast_eq_getElem, List.getElem_dropLast,
          getLastD_eq_getLast _ hne_l, List.getLast_eq_getElem]
        have hstep := List.isChain_iff_getElem.1 hlp.2.2 (m - 1) (by omega)
        have h1 : l.dropLast.length - 1 = m - 1 := by simp [hlen_l]
        have h2 : l.length - 1 = m := by omega
        simpa [h1, h2, show m - 1 + 1 = m by omega] using hstep
      exact bDart_nonneg G hd hdeg hadj_l _
    have hz''_notO : z'' ∉ O := by
      have hne : (u.drop B.start ++ γ.tail) ≠ [] := by intro h; simp [h] at hwlen
      have hmem_tail : (u.drop B.start ++ γ.tail).getLastD v_B ∈ (u.drop B.start ++ γ.tail).tail := by
        rcases heq : (u.drop B.start ++ γ.tail) with _ | ⟨b0, tl⟩
        · exact absurd heq hne
        · have htlne : tl ≠ [] := by
            intro h; rw [h] at heq; have hlen' := congrArg List.length heq
            rw [hwlen] at hlen'; simp only [List.length_singleton] at hlen'; omega
          rw [getLastD_eq_getLast _ (List.cons_ne_nil b0 tl), List.getLast_cons htlne]
          exact List.getLast_mem htlne
      exact hwlast ▸ hwnoO _ hmem_tail
    have hlam_z'' : lam z'' = lamc d := hrow.crit z'' hz''_notO
    have hadj_a''z'' : G.Adj a'' z'' := by
      have hγp := (mem_fwdPaths_iff G).1 hγ
      have hne : γ ≠ [] := by intro h; simp [h] at hγp
      have h1 : a'' = γ[j]'(by omega) := List.getD_eq_getElem _ _ (by omega)
      have h2 : z'' = γ[j + 1]'(by omega) := by
        simp only [z'', getLastD_eq_getLast _ hne, List.getLast_eq_getElem]; congr 1; omega
      rw [h1, h2]; exact List.isChain_iff_getElem.1 hγp.2.2.1 j (by omega)
    have hhor : d ^ R + 4 + m ≤ jHor d R := by
      unfold jHor
      have hceil : d ^ R ≤ ⌈(d : ℝ) ^ R⌉₊ := by
        have h1 : ((d ^ R : ℕ) : ℝ) = (d : ℝ) ^ R := Nat.cast_pow d R
        exact_mod_cast h1 ▸ Nat.le_ceil ((d : ℝ) ^ R)
      omega
    have hbp_le : SCCutsPre.bPlus G d O a'' z'' (d ^ R + 4) ≤ ((d : ℝ)⁻¹) ^ (998 * R) := by
      have hdart_eq : SCCutsPre.bDart G d O a'' z'' (d ^ R + 4) =
          SCCutsPre.bPlus G d O a'' z'' (d ^ R + 4) := by simp [SCCutsPre.bDart, hz''_notO]
      rw [hdart_eq] at hsingle
      have hmono := (bPlus_nonneg_and_mono G (O := O) hd hdeg hadj_B).2 hhor
      have hbd := hsingle.trans (hmono.trans hbPlus_B)
      have hdm_pos : (0 : ℝ) < ((d : ℝ)⁻¹) ^ m := by positivity
      have hmul : SCCutsPre.bPlus G d O a'' z'' (d ^ R + 4) ≤ ((d : ℝ)⁻¹) ^ (1000 * R - m) := by
        rw [← mul_le_mul_iff_right₀ hdm_pos, ← pow_add, show m + (1000 * R - m) = 1000 * R by omega]
        exact hbd
      exact hmul.trans (pow_le_pow_of_le_one (by positivity)
        (inv_le_one_of_one_le₀ hd_gt1.le) (by omega))
    have hdR_pos : 1 ≤ d ^ R := Nat.one_le_pow R d (by omega)
    have hp7 := hP7_bd lam O (fun v => ⟨hlam0 v, hlam_le v⟩) hrow.crit a'' z'' (d ^ R)
      hadj_a''z'' hlam_z'' hdR_pos
    rw [dartOcc_eq_hcOcc G hlam0 hadj_a''z'' hlam_z'']
    have hsqrt1 : 1 / Real.sqrt ((d ^ R : ℕ) : ℝ) = Real.exp (-(Real.log (d : ℝ) / 2 * (R : ℝ))) := by
      rw [Nat.cast_pow, Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg (by positivity),
        ← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le, Real.rpow_def_of_pos hd_pos]
      congr 1; ring
    have hsqrt2 : Real.sqrt (SCCutsPre.bPlus G d O a'' z'' (d ^ R + 4)) ≤
        Real.exp (-(Real.log (d : ℝ) / 2 * (R : ℝ))) := by
      calc Real.sqrt (SCCutsPre.bPlus G d O a'' z'' (d ^ R + 4))
          ≤ Real.sqrt (((d : ℝ)⁻¹) ^ (998 * R)) := Real.sqrt_le_sqrt hbp_le
        _ = ((d : ℝ)⁻¹) ^ (499 * R) := by
            rw [show 998 * R = (499 * R) * 2 by omega, pow_mul, Real.sqrt_sq (by positivity)]
        _ ≤ Real.exp (-(Real.log (d : ℝ) / 2 * (R : ℝ))) := by
            rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hd_pos.le,
              Real.rpow_def_of_pos hd_pos, Real.exp_le_exp]
            have hlog_pos : 0 < Real.log (d : ℝ) := Real.log_pos hd_gt1
            push_cast; nlinarith
    calc |SCClock.hcOcc G lam (univ.erase a'') z'' - (d : ℝ)⁻¹|
        ≤ C_P7 * (1 / Real.sqrt ((d ^ R : ℕ) : ℝ) +
            Real.sqrt (SCCutsPre.bPlus G d O a'' z'' (d ^ R + 4))) := hp7
      _ ≤ C_P7 * (Real.exp (-(Real.log (d : ℝ) / 2 * (R : ℝ))) +
            Real.exp (-(Real.log (d : ℝ) / 2 * (R : ℝ)))) := by
          rw [hsqrt1]; exact mul_le_mul_of_nonneg_left (by linarith) hP7_nn
      _ = 2 * C_P7 * Real.exp (-(Real.log (d : ℝ) / 2 * (R : ℝ))) := by ring
  exact ⟨hVc_a', hVc_z', hFB_z', hcrit_br, hbias⟩

open Classical in
/-- Pointwise bound on `termFin` via `pst_finInt_eq_fwdOcc`, `fwdOcc_near_inv_d`, and `hP7`,
followed by Cauchy–Schwarz to match the LHS of `J10Stmt`. -/
lemma termFin_avg_sq_le {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {C_P7 C_sand : ℝ} {h0_P4 : ℕ} (hP7_nn : 0 ≤ C_P7) (hCs_nn : 0 ≤ C_sand)
    (hP4_ball : ∀ (y : V) (h : ℕ), h0_P4 ≤ h → SCCutsPre.V0c G d y ≤ ((d : ℝ)⁻¹) ^ h →
      SCCutsPre.FullBall G d y (h / 5))
    (hP7_bd : ∀ (lam : V → ℝ) (O : Finset V),
      (∀ v, 0 ≤ lam v ∧ lam v ≤ lamc d) → (∀ v, v ∉ O → lam v = lamc d) →
      ∀ (a z : V) (J : ℕ), G.Adj a z → lam z = lamc d → 1 ≤ J →
        |SCClock.hcOcc G lam (univ.erase a) z - (d : ℝ)⁻¹| ≤
          C_P7 * (1 / Real.sqrt J + Real.sqrt (SCCutsPre.bPlus G d O a z (J + 4))))
    (hSand : ∀ (p v : V) (R : ℕ), G.Adj p v → 1 ≤ R →
      SCCutsPre.FullBall G d v (R + 2) → ∀ σ : V → Bool,
        |SCLarge.fwdOcc G d σ R p v - (d : ℝ)⁻¹| ≤ C_sand / Real.sqrt R)
    {lamLo Cb c0 : ℝ} (hlo : 0 < lamLo) (hc0 : 0 < c0) (hc0h : c0 ≤ 1 / 2)
    (hc0_H : 60 ≤ Hc c0)
    {lam : V → ℝ} {O : Finset V} {W : V → ℝ} {a₀ x : V}
    (hrow : RowOK G d lamLo Cb lam O W a₀ x)
    (hV0_le_Vc : ∀ y, SCCutsPre.V0c G d y ≤ SCCutsPre.Vc G d W y)
    {K R : ℕ} (hK : 2 ≤ K) (hR2 : 2 ≤ R)
    (hR_h0 : h0_P4 ≤ ⌊Hc c0 * (R : ℝ)⌋₊)
    {σ : V → Bool} (hσ : 0 < SCProb.hcMu G lam σ) :
    (avgPar c0 K R (fun θ => termFin G d lam c0 W O R θ a₀ x σ)) ^ 2 ≤
      ((2 * C_P7 + C_sand) ^ 2 / (R : ℝ)) *
        avgPar c0 K R (fun θ =>
          ∑ u ∈ rtPre G a₀ x (totLen θ), ((d : ℝ)⁻¹) ^ (totLen θ) *
            (if okBef G d c0 W O R θ a₀ x u (nBat R θ) then
              Jm G d lam R θ a₀ x u K σ ^ 2 else 0)) := by
  have hd_gt1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hd_pos : (0 : ℝ) < d := by linarith
  have hlam0 : ∀ v, 0 ≤ lam v := fun v => by
    rcases hrow.lam_ok v with h | h
    · rw [h]
    · exact hlo.le.trans h.1
  have hlam_le : ∀ v, lam v ≤ lamc d := fun v => by
    rcases hrow.lam_ok v with h | h
    · rw [h]; exact (lamc_pos hd).le
    · exact h.2
  set C_fin := 2 * C_P7 + C_sand
  have hCfin_nn : 0 ≤ C_fin := by positivity
  -- Pointwise bound on each term inside `termFin`
  have hpt_term : ∀ θ ∈ parSet c0 K R, ∀ u ∈ rtPre G a₀ x (totLen θ),
      okBef G d c0 W O R θ a₀ x u (nBat R θ) ∧ chkFin G d c0 W O R θ a₀ x u →
      |Jm G d lam R θ a₀ x u K σ * (1 - SCCutsPre.occB (prd a₀ u (totLen θ)) σ) *
        (SCCutsPre.sRow (SCProb.hcMu G lam) (prd a₀ u (totLen θ)) (vtx x u (totLen θ)) -
          pst (SCProb.hcMu G lam) (finInt G R θ a₀ x u) (prd a₀ u (totLen θ))
            (vtx x u (totLen θ)) σ)| ≤
        (C_fin / Real.sqrt R) * |Jm G d lam R θ a₀ x u K σ| := by
    intro θ hθ u hu ⟨_, hfin⟩
    set t := totLen θ
    have ht1 : 1 ≤ t := (totLen_bounds hc0 hc0h hK (by omega) hθ).1
    set p := prd a₀ u t
    set v := vtx x u t
    have hadj : G.Adj p v := rtPre_adj_prd_vtx G hrow.dart hu le_rfl
    have hup := rtPre_mem_props G hu
    have hv_notO : v ∉ O := by
      have hv_mem : v ∈ (u.take (t + 1)).tail := by
        have hv_eq : v = u[t]'(by omega) := rtPre_vtx_eq_getElem G hu le_rfl
        rw [hv_eq, List.mem_iff_getElem]
        refine ⟨t - 1, ?_, ?_⟩
        · simp [List.length_take]; omega
        · simp [List.getElem_tail, List.getElem_take, show t - 1 + 1 = t by omega]
      exact hfin.1 v hv_mem
    have hlam_v : lam v = lamc d := hrow.crit v hv_notO
    have hbPlus_v : SCCutsPre.bPlus G d O p v (jHor d R) ≤ ((d : ℝ)⁻¹) ^ (1000 * R) := by
      have hj1 : (if decide (t = 0) = true then SCCutsPre.bPlus G d O p v (jHor d R)
          else SCCutsPre.bDart G d O p v (jHor d R)) ≤ ((d : ℝ)⁻¹) ^ (1000 * R) := hfin.2.1.2
      rw [if_neg (by simp [show t ≠ 0 by omega])] at hj1
      simpa [SCCutsPre.bDart, hv_notO] using hj1
    -- `FullBall G d v (R + 2)` from `chkJ1` + `hP4`
    set h_ball := ⌊Hc c0 * (R : ℝ)⌋₊
    have hball_ge : R + 2 ≤ h_ball / 5 := by
      have h1 : (5 * R + 15 : ℝ) ≤ Hc c0 * (R : ℝ) := by
        have hR2r : (2 : ℝ) ≤ R := by exact_mod_cast hR2
        nlinarith
      have h2 : 5 * R + 15 ≤ h_ball := Nat.le_floor (by exact_mod_cast h1)
      omega
    have hV0v : SCCutsPre.V0c G d v ≤ ((d : ℝ)⁻¹) ^ h_ball := by
      refine (hV0_le_Vc v).trans (hfin.2.1.1.trans ?_)
      rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hd_pos.le]
      refine Real.rpow_le_rpow_of_exponent_le hd_gt1.le ?_
      have hfl : (h_ball : ℝ) ≤ Hc c0 * (R : ℝ) := Nat.floor_le (by unfold Hc; positivity)
      have hHR0 : 0 ≤ Hc c0 * (R : ℝ) := by unfold Hc; positivity
      linarith
    have hFB_v : SCCutsPre.FullBall G d v (R + 2) :=
      fullBall_mono G hball_ge (hP4_ball v h_ball hR_h0 hV0v)
    have hcrit_fin : ∀ y ∈ fwdSet G p v R, lam y = lamc d := by
      intro y hy
      obtain ⟨j, hj, q, hq, rfl⟩ := (mem_fwdSet_iff G).1 hy
      cases j with
      | zero =>
        rw [(fwdPaths_zero_iff G hadj).1 hq]; simpa using hlam_v
      | succ j' =>
        exact hrow.crit _ (hfin.2.2.2.2 (j' + 1) (by omega) (by omega) q hq).1
    have hpst_eq : pst (SCProb.hcMu G lam) (finInt G R θ a₀ x u) p v σ =
        SCLarge.fwdOcc G d σ R p v :=
      pst_finInt_eq_fwdOcc G hd hadj (by omega) hFB_v hlam0 hcrit_fin hσ
    have hsRow_eq : SCCutsPre.sRow (SCProb.hcMu G lam) p v =
        SCClock.hcOcc G lam (univ.erase p) v :=
      sRow_eq_hcOcc G hlam0 hadj
    have hP7_v : |SCCutsPre.sRow (SCProb.hcMu G lam) p v - (d : ℝ)⁻¹| ≤ 2 * C_P7 / Real.sqrt R := by
      rw [hsRow_eq]
      have hp7 := hP7_bd lam O (fun z => ⟨hlam0 z, hlam_le z⟩) hrow.crit p v R hadj hlam_v (by omega)
      have hhor : R + 4 ≤ jHor d R := by unfold jHor; omega
      have hbp_le : SCCutsPre.bPlus G d O p v (R + 4) ≤ ((d : ℝ)⁻¹) ^ (1000 * R) :=
        ((bPlus_nonneg_and_mono G hd hdeg hadj).2 hhor).trans hbPlus_v
      have hsq_le : Real.sqrt (SCCutsPre.bPlus G d O p v (R + 4)) ≤ 1 / Real.sqrt R := by
        calc Real.sqrt (SCCutsPre.bPlus G d O p v (R + 4))
            ≤ Real.sqrt (((d : ℝ)⁻¹) ^ (1000 * R)) := Real.sqrt_le_sqrt hbp_le
          _ = ((d : ℝ)⁻¹) ^ (500 * R) := by
              rw [show 1000 * R = (500 * R) * 2 by omega, pow_mul, Real.sqrt_sq (by positivity)]
          _ ≤ 1 / Real.sqrt R := by
              rw [inv_pow, one_div, inv_le_inv₀ (pow_pos hd_pos _) (Real.sqrt_pos.2 (by positivity))]
              have h1 : Real.sqrt (R : ℝ) ≤ (R : ℝ) := by
                have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast (by omega : 1 ≤ R)
                calc Real.sqrt (R : ℝ) ≤ Real.sqrt ((R : ℝ) ^ 2) :=
                      Real.sqrt_le_sqrt (by nlinarith)
                  _ = (R : ℝ) := Real.sqrt_sq (by positivity)
              have h2 : (R : ℝ) ≤ (d : ℝ) ^ (500 * R) := by
                have : R ≤ 2 ^ R := Nat.lt_two_pow_self.le
                have h2d : (2 : ℝ) ^ R ≤ (d : ℝ) ^ R :=
                  pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hd) R
                have hpow : (d : ℝ) ^ R ≤ (d : ℝ) ^ (500 * R) :=
                  pow_le_pow_right₀ hd_gt1.le (by omega)
                exact (by exact_mod_cast this : (R : ℝ) ≤ (2 : ℝ) ^ R).trans (h2d.trans hpow)
              exact h1.trans h2
      calc |SCClock.hcOcc G lam (univ.erase p) v - (d : ℝ)⁻¹|
          ≤ C_P7 * (1 / Real.sqrt R + Real.sqrt (SCCutsPre.bPlus G d O p v (R + 4))) := hp7
        _ ≤ C_P7 * (1 / Real.sqrt R + 1 / Real.sqrt R) :=
            mul_le_mul_of_nonneg_left (by linarith) hP7_nn
        _ = 2 * C_P7 / Real.sqrt R := by ring
    have hdiff : |SCCutsPre.sRow (SCProb.hcMu G lam) p v -
        pst (SCProb.hcMu G lam) (finInt G R θ a₀ x u) p v σ| ≤ C_fin / Real.sqrt R := by
      rw [hpst_eq]
      have h2 := hSand p v R hadj (by omega) hFB_v σ
      calc |SCCutsPre.sRow (SCProb.hcMu G lam) p v - SCLarge.fwdOcc G d σ R p v|
          ≤ |SCCutsPre.sRow (SCProb.hcMu G lam) p v - (d : ℝ)⁻¹| +
              |SCLarge.fwdOcc G d σ R p v - (d : ℝ)⁻¹| := by
            rw [abs_sub_comm (SCLarge.fwdOcc G d σ R p v)]; exact abs_sub_le _ _ _
        _ ≤ 2 * C_P7 / Real.sqrt R + C_sand / Real.sqrt R := by linarith
        _ = C_fin / Real.sqrt R := by simp [C_fin]; ring
    have hocc_le : |1 - SCCutsPre.occB p σ| ≤ 1 := by
      unfold SCCutsPre.occB; split_ifs <;> norm_num
    rw [abs_mul, abs_mul]
    calc |Jm G d lam R θ a₀ x u K σ| * |1 - SCCutsPre.occB p σ| *
          |SCCutsPre.sRow (SCProb.hcMu G lam) p v -
            pst (SCProb.hcMu G lam) (finInt G R θ a₀ x u) p v σ|
        ≤ |Jm G d lam R θ a₀ x u K σ| * 1 * (C_fin / Real.sqrt R) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hocc_le (abs_nonneg _)) hdiff (abs_nonneg _)
            (mul_nonneg (abs_nonneg _) zero_le_one)
      _ = (C_fin / Real.sqrt R) * |Jm G d lam R θ a₀ x u K σ| := by ring
  -- Now apply Cauchy–Schwarz over `θ ∈ parSet c0 K R` and `u ∈ rtPre G a₀ x (totLen θ)`
  have hPne := parSet_nonempty hc0 hc0h K (by omega : 1 ≤ R)
  have hPc_pos : (0 : ℝ) < (parSet c0 K R).card := by exact_mod_cast hPne.card_pos
  have hinner : ∀ θ ∈ parSet c0 K R,
      (termFin G d lam c0 W O R θ a₀ x σ) ^ 2 ≤
        (C_fin ^ 2 / (R : ℝ)) *
          ∑ u ∈ rtPre G a₀ x (totLen θ), ((d : ℝ)⁻¹) ^ (totLen θ) *
            (if okBef G d c0 W O R θ a₀ x u (nBat R θ) then
              Jm G d lam R θ a₀ x u K σ ^ 2 else 0) := by
    intro θ hθ
    have habs : |termFin G d lam c0 W O R θ a₀ x σ| ≤
        (C_fin / Real.sqrt R) * ∑ u ∈ rtPre G a₀ x (totLen θ), ((d : ℝ)⁻¹) ^ (totLen θ) *
          (if okBef G d c0 W O R θ a₀ x u (nBat R θ) then |Jm G d lam R θ a₀ x u K σ| else 0) := by
      unfold termFin
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u hu => ?_)
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((d : ℝ)⁻¹) ^ (totLen θ))]
      split_ifs with h1 h2
      · have := hpt_term θ hθ u hu h1
        calc ((d : ℝ)⁻¹) ^ (totLen θ) * |_| ≤ ((d : ℝ)⁻¹) ^ (totLen θ) *
              ((C_fin / Real.sqrt R) * |Jm G d lam R θ a₀ x u K σ|) :=
              mul_le_mul_of_nonneg_left this (by positivity)
          _ = (C_fin / Real.sqrt R) * (((d : ℝ)⁻¹) ^ (totLen θ) * |Jm G d lam R θ a₀ x u K σ|) := by ring
      · exfalso; exact h2 h1.1
      · simp only [abs_zero, mul_zero]; positivity
      · simp only [abs_zero, mul_zero]; positivity
    have hcs_u : (∑ u ∈ rtPre G a₀ x (totLen θ), ((d : ℝ)⁻¹) ^ (totLen θ) *
          (if okBef G d c0 W O R θ a₀ x u (nBat R θ) then |Jm G d lam R θ a₀ x u K σ| else 0)) ^ 2 ≤
        ∑ u ∈ rtPre G a₀ x (totLen θ), ((d : ℝ)⁻¹) ^ (totLen θ) *
          (if okBef G d c0 W O R θ a₀ x u (nBat R θ) then Jm G d lam R θ a₀ x u K σ ^ 2 else 0) := by
      set wt : ℝ := ((d : ℝ)⁻¹) ^ (totLen θ)
      have hwt0 : 0 ≤ wt := by positivity
      have hcs := Real.sum_mul_le_sqrt_mul_sqrt (rtPre G a₀ x (totLen θ))
        (fun _ => Real.sqrt wt)
        (fun u => Real.sqrt wt * (if okBef G d c0 W O R θ a₀ x u (nBat R θ) then
          |Jm G d lam R θ a₀ x u K σ| else 0))
      have h1 : ∀ u, Real.sqrt wt * (Real.sqrt wt * (if okBef G d c0 W O R θ a₀ x u (nBat R θ) then
            |Jm G d lam R θ a₀ x u K σ| else 0)) =
          wt * (if okBef G d c0 W O R θ a₀ x u (nBat R θ) then
            |Jm G d lam R θ a₀ x u K σ| else 0) := fun u => by
        rw [← mul_assoc, Real.mul_self_sqrt hwt0]
      have h2 : ∑ _u ∈ rtPre G a₀ x (totLen θ), Real.sqrt wt ^ 2 ≤ 1 := by
        simp_rw [Real.sq_sqrt hwt0]
        exact sum_rtPre_wt_le_one G hd hdeg hrow.dart (totLen θ)
      have h3 : ∀ u, (Real.sqrt wt * (if okBef G d c0 W O R θ a₀ x u (nBat R θ) then
            |Jm G d lam R θ a₀ x u K σ| else 0)) ^ 2 =
          wt * (if okBef G d c0 W O R θ a₀ x u (nBat R θ) then
            Jm G d lam R θ a₀ x u K σ ^ 2 else 0) := fun u => by
        rw [mul_pow, Real.sq_sqrt hwt0]
        split_ifs <;> simp [sq_abs]
      simp_rw [h1, h3] at hcs
      have hnn : 0 ≤ ∑ u ∈ rtPre G a₀ x (totLen θ), wt *
          (if okBef G d c0 W O R θ a₀ x u (nBat R θ) then |Jm G d lam R θ a₀ x u K σ| else 0) :=
        Finset.sum_nonneg fun u _ => mul_nonneg hwt0 (by split_ifs <;> positivity)
      have hsq := pow_le_pow_left₀ hnn hcs 2
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => mul_nonneg hwt0 (by split_ifs <;> positivity))] at hsq
      calc _ ≤ (∑ _u ∈ rtPre G a₀ x (totLen θ), Real.sqrt wt ^ 2) * _ := hsq
        _ ≤ 1 * _ := mul_le_mul_of_nonneg_right h2
            (Finset.sum_nonneg fun _ _ => mul_nonneg hwt0 (by split_ifs <;> positivity))
        _ = _ := one_mul _
    have hsq1 : (termFin G d lam c0 W O R θ a₀ x σ) ^ 2 ≤
        ((C_fin / Real.sqrt R) * ∑ u ∈ rtPre G a₀ x (totLen θ), ((d : ℝ)⁻¹) ^ (totLen θ) *
          (if okBef G d c0 W O R θ a₀ x u (nBat R θ) then |Jm G d lam R θ a₀ x u K σ| else 0)) ^ 2 := by
      rw [← sq_abs (termFin G d lam c0 W O R θ a₀ x σ)]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg R)] at hsq1
    exact hsq1.trans (mul_le_mul_of_nonneg_left hcs_u (by positivity))
  -- Outer Cauchy–Schwarz over `θ ∈ parSet c0 K R`
  unfold avgPar
  rw [mul_pow]
  have hcs_par : (∑ θ ∈ parSet c0 K R, termFin G d lam c0 W O R θ a₀ x σ) ^ 2 ≤
      ((parSet c0 K R).card : ℝ) *
        ∑ θ ∈ parSet c0 K R, (termFin G d lam c0 W O R θ a₀ x σ) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  calc (((parSet c0 K R).card : ℝ)⁻¹) ^ 2 *
        (∑ θ ∈ parSet c0 K R, termFin G d lam c0 W O R θ a₀ x σ) ^ 2
      ≤ (((parSet c0 K R).card : ℝ)⁻¹) ^ 2 * (((parSet c0 K R).card : ℝ) *
          ∑ θ ∈ parSet c0 K R, (termFin G d lam c0 W O R θ a₀ x σ) ^ 2) :=
        mul_le_mul_of_nonneg_left hcs_par (by positivity)
    _ = ((parSet c0 K R).card : ℝ)⁻¹ *
          ∑ θ ∈ parSet c0 K R, (termFin G d lam c0 W O R θ a₀ x σ) ^ 2 := by
        rw [sq]; field_simp [hPc_pos.ne']
    _ ≤ ((parSet c0 K R).card : ℝ)⁻¹ * ∑ θ ∈ parSet c0 K R,
          ((C_fin ^ 2 / (R : ℝ)) *
            ∑ u ∈ rtPre G a₀ x (totLen θ), ((d : ℝ)⁻¹) ^ (totLen θ) *
              (if okBef G d c0 W O R θ a₀ x u (nBat R θ) then
                Jm G d lam R θ a₀ x u K σ ^ 2 else 0)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hinner) (by positivity)
    _ = (C_fin ^ 2 / (R : ℝ)) * (((parSet c0 K R).card : ℝ)⁻¹ *
          ∑ θ ∈ parSet c0 K R,
            ∑ u ∈ rtPre G a₀ x (totLen θ), ((d : ℝ)⁻¹) ^ (totLen θ) *
              (if okBef G d c0 W O R θ a₀ x u (nBat R θ) then
                Jm G d lam R θ a₀ x u K σ ^ 2 else 0)) := by
        rw [← Finset.mul_sum]; ring

end graph_geom

/-- Asymptotic `R`-inequalities used at every active scale `R ≥ R0 ≥ R0s`. -/
lemma R_asymptotic_facts {d K h0_P4 : ℕ} (hd : 2 ≤ d)
    {c0 η η_L1 : ℝ} (hc0 : 0 < c0) (hc0_H : 60 ≤ Hc c0)
    (hη_pos : 0 < η) (hη_gap : 0 < η_L1 - η)
    (hK_exp : 2 * Real.log (d : ℝ) / c0 ≤ ((K - 1 : ℕ) : ℝ) * η)
    {R : ℕ}
    (hR : max (max 2 (h0_P4 + 1))
      (max (⌈Real.log (2 * (d : ℝ) * (2 : ℝ) ^ d) / (η_L1 - η)⌉₊ + 1)
        (⌈8 / (η ^ 2 * (1 - (d : ℝ)⁻¹))⌉₊ + 1)) ≤ R) :
    2 ≤ R ∧ h0_P4 ≤ ⌊Hc c0 * (R : ℝ)⌋₊ ∧
    2 * (d : ℝ) * (2 : ℝ) ^ d ≤ Real.exp ((η_L1 - η) * (R : ℝ)) ∧
    ((R : ℝ) * (Real.exp (-(η * (R : ℝ))) / (1 - (d : ℝ)⁻¹))) ^ (2 * (K - 1)) ≤
      (d : ℝ) ^ (-(2 * (R : ℝ)) / c0) := by
  have hd_gt1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hd_pos : (0 : ℝ) < d := by linarith
  have hq_pos : (0 : ℝ) < 1 - (d : ℝ)⁻¹ := by
    have : (d : ℝ)⁻¹ ≤ 1 / 2 := inv_le_of_inv_le₀ (by positivity) (by norm_num; linarith)
    linarith
  have hR2 : 2 ≤ R := ((le_max_left _ _).trans (le_max_left _ _)).trans hR
  have hRh0 : h0_P4 ≤ ⌊Hc c0 * (R : ℝ)⌋₊ := by
    have h1 : h0_P4 + 1 ≤ R := ((le_max_right _ _).trans (le_max_left _ _)).trans hR
    refine Nat.le_floor ?_
    have : (h0_P4 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (by omega : h0_P4 ≤ R)
    nlinarith [hc0_H]
  have hRgap : 2 * (d : ℝ) * (2 : ℝ) ^ d ≤ Real.exp ((η_L1 - η) * (R : ℝ)) := by
    have h1 : ⌈Real.log (2 * (d : ℝ) * (2 : ℝ) ^ d) / (η_L1 - η)⌉₊ + 1 ≤ R :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hR
    have h2 : Real.log (2 * (d : ℝ) * (2 : ℝ) ^ d) / (η_L1 - η) ≤ (R : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega :
        ⌈Real.log (2 * (d : ℝ) * (2 : ℝ) ^ d) / (η_L1 - η)⌉₊ ≤ R))
    have h3 : Real.log (2 * (d : ℝ) * (2 : ℝ) ^ d) ≤ (η_L1 - η) * (R : ℝ) := by
      rw [div_le_iff₀ hη_gap] at h2; linarith
    calc 2 * (d : ℝ) * (2 : ℝ) ^ d = Real.exp (Real.log (2 * (d : ℝ) * (2 : ℝ) ^ d)) :=
          (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp ((η_L1 - η) * (R : ℝ)) := Real.exp_le_exp.2 h3
  have hRpow : ((R : ℝ) * (Real.exp (-(η * (R : ℝ))) / (1 - (d : ℝ)⁻¹))) ^ (2 * (K - 1)) ≤
      (d : ℝ) ^ (-(2 * (R : ℝ)) / c0) := by
    have h1 : ⌈8 / (η ^ 2 * (1 - (d : ℝ)⁻¹))⌉₊ + 1 ≤ R :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hR
    have h2 : 8 / (η ^ 2 * (1 - (d : ℝ)⁻¹)) ≤ (R : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega :
        ⌈8 / (η ^ 2 * (1 - (d : ℝ)⁻¹))⌉₊ ≤ R))
    have hRq : (R : ℝ) / (1 - (d : ℝ)⁻¹) ≤ Real.exp ((η / 2) * (R : ℝ)) := by
      have hx0 : 0 ≤ (η / 2) * (R : ℝ) := by positivity
      have hquad : ((η / 2) * (R : ℝ)) ^ 2 / 2 ≤ Real.exp ((η / 2) * (R : ℝ)) := by
        have := Real.sum_le_exp_of_nonneg hx0 3
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
          Nat.cast_one, div_one, zero_add, pow_one, Nat.factorial_one, Nat.factorial_two,
          Nat.cast_ofNat] at this
        linarith
      refine le_trans ?_ hquad
      rw [div_le_iff₀ hq_pos]
      have h2' : 8 ≤ (R : ℝ) * (η ^ 2 * (1 - (d : ℝ)⁻¹)) := by
        rwa [div_le_iff₀ (by positivity)] at h2
      have hRpos : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
      have hstep : 8 * (R : ℝ) ≤ (R : ℝ) ^ 2 * η ^ 2 * (1 - (d : ℝ)⁻¹) := by
        calc 8 * (R : ℝ) = (R : ℝ) * 8 := by ring
          _ ≤ (R : ℝ) * ((R : ℝ) * (η ^ 2 * (1 - (d : ℝ)⁻¹))) :=
              mul_le_mul_of_nonneg_left h2' hRpos.le
          _ = (R : ℝ) ^ 2 * η ^ 2 * (1 - (d : ℝ)⁻¹) := by ring
      have : ((η / 2) * (R : ℝ)) ^ 2 / 2 * (1 - (d : ℝ)⁻¹) =
          (R : ℝ) ^ 2 * η ^ 2 * (1 - (d : ℝ)⁻¹) / 8 := by ring
      linarith
    have hRh : (R : ℝ) * (Real.exp (-(η * (R : ℝ))) / (1 - (d : ℝ)⁻¹)) ≤
        Real.exp (-((η / 2) * (R : ℝ))) := by
      calc (R : ℝ) * (Real.exp (-(η * (R : ℝ))) / (1 - (d : ℝ)⁻¹))
          = ((R : ℝ) / (1 - (d : ℝ)⁻¹)) * Real.exp (-(η * (R : ℝ))) := by ring
        _ ≤ Real.exp ((η / 2) * (R : ℝ)) * Real.exp (-(η * (R : ℝ))) :=
            mul_le_mul_of_nonneg_right hRq (Real.exp_pos _).le
        _ = Real.exp (-((η / 2) * (R : ℝ))) := by rw [← Real.exp_add]; congr 1; ring
    calc ((R : ℝ) * (Real.exp (-(η * (R : ℝ))) / (1 - (d : ℝ)⁻¹))) ^ (2 * (K - 1))
        ≤ Real.exp (-((η / 2) * (R : ℝ))) ^ (2 * (K - 1)) :=
          pow_le_pow_left₀ (by positivity) hRh _
      _ = Real.exp (-(((K - 1 : ℕ) : ℝ) * η * (R : ℝ))) := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      _ ≤ Real.exp (-(2 * Real.log (d : ℝ) / c0 * (R : ℝ))) := by
          rw [Real.exp_le_exp]
          exact neg_le_neg (mul_le_mul_of_nonneg_right hK_exp (Nat.cast_nonneg R))
      _ = (d : ℝ) ^ (-(2 * (R : ℝ)) / c0) := by
          rw [Real.rpow_def_of_pos hd_pos]; congr 1; ring
  exact ⟨hR2, hRh0, hRgap, hRpow⟩

open Classical in
/-- Weight sum at origin `a'` and scale `R` bounded by `2 * d * R⁻¹ * ∑ greenLen`. -/
lemma t43_q4_sum_bound {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {d K R : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {c0 : ℝ} (hc0 : 0 < c0) (hc0_half : c0 ≤ 1 / 2) (hK : 2 ≤ K) (hR2 : 2 ≤ R)
    (W : V → ℝ) (O : Finset V) {ι : Type} [Fintype ι] [DecidableEq ι]
    (a x : ι → V) (S_i : Finset ι) (hdart : ∀ i ∈ S_i, G.Adj (a i) (x i)) (a' : V) :
    let Tdum : Fin K → Fin (nbMax c0) → ℕ := fun _ _ => 2 * R
    ∑ z' ∈ G.neighborFinset a',
      ((R : ℝ)⁻¹) * ∑ i ∈ S_i, ((lenParSet c0 K R).card : ℝ)⁻¹ * ∑ ℓ ∈ lenParSet c0 K R,
        ∑ bIdx ∈ range (nBat R (ℓ, Tdum)),
          ∑ s ∈ Icc (batAt R (ℓ, Tdum) bIdx).start
              ((batAt R (ℓ, Tdum) bIdx).start + (batAt R (ℓ, Tdum) bIdx).len),
            ∑ _u ∈ (rtPre G (a i) (x i) s).filter (fun u =>
                u.getLastD (x i) = a' ∧ z' ∈ kidsF G (prd (a i) u s) a' ∧
                GoodPrefix G d c0 W O R ℓ bIdx (a i) (x i) u), ((d : ℝ)⁻¹) ^ s ≤
    ((R : ℝ)⁻¹) * (2 * (d : ℝ) * ∑ i ∈ S_i,
      ∑ s ∈ range (Bc c0 K * R + 1), Walks.greenLen G d s (x i) a') := by
  dsimp only
  set Tdum : Fin K → Fin (nbMax c0) → ℕ := fun _ _ => 2 * R
  have hTdum_mem : ∀ ℓ ∈ lenParSet c0 K R, (ℓ, Tdum) ∈ parSet c0 K R := fun ℓ hℓ =>
    mem_product.2 ⟨hℓ, Fintype.mem_piFinset.2 fun _ =>
      Fintype.mem_piFinset.2 fun _ => mem_Icc.2 ⟨le_rfl, by simp only [Tdum]; omega⟩⟩
  have hswap : ∑ z' ∈ G.neighborFinset a',
        ((R : ℝ)⁻¹) * ∑ i ∈ S_i, ((lenParSet c0 K R).card : ℝ)⁻¹ * ∑ ℓ ∈ lenParSet c0 K R,
          ∑ bIdx ∈ range (nBat R (ℓ, Tdum)),
            ∑ s ∈ Icc (batAt R (ℓ, Tdum) bIdx).start
                ((batAt R (ℓ, Tdum) bIdx).start + (batAt R (ℓ, Tdum) bIdx).len),
              ∑ _u ∈ (rtPre G (a i) (x i) s).filter (fun u =>
                  u.getLastD (x i) = a' ∧ z' ∈ kidsF G (prd (a i) u s) a' ∧
                  GoodPrefix G d c0 W O R ℓ bIdx (a i) (x i) u), ((d : ℝ)⁻¹) ^ s ≤
      ((R : ℝ)⁻¹) * ∑ i ∈ S_i, ((lenParSet c0 K R).card : ℝ)⁻¹ * ∑ ℓ ∈ lenParSet c0 K R,
        ∑ bIdx ∈ range (nBat R (ℓ, Tdum)),
          ∑ s ∈ Icc (batAt R (ℓ, Tdum) bIdx).start
              ((batAt R (ℓ, Tdum) bIdx).start + (batAt R (ℓ, Tdum) bIdx).len),
            (d : ℝ) * ∑ _u ∈ (rtPre G (a i) (x i) s).filter (fun u => u.getLastD (x i) = a'),
              ((d : ℝ)⁻¹) ^ s := by
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun ℓ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun bIdx _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun s _ => ?_
    have hrw : ∀ z' ∈ G.neighborFinset a',
        ∑ _u ∈ (rtPre G (a i) (x i) s).filter (fun u =>
          u.getLastD (x i) = a' ∧ z' ∈ kidsF G (prd (a i) u s) a' ∧
          GoodPrefix G d c0 W O R ℓ bIdx (a i) (x i) u), ((d : ℝ)⁻¹) ^ s ≤
        ∑ u ∈ (rtPre G (a i) (x i) s).filter (fun u => u.getLastD (x i) = a'),
          (if z' ∈ kidsF G (prd (a i) u s) a' then ((d : ℝ)⁻¹) ^ s else 0) := by
      intro z' _
      rw [← Finset.sum_filter, Finset.filter_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro u hu; rw [mem_filter] at hu ⊢; exact ⟨hu.1, hu.2.1, hu.2.2.1⟩
    calc _ ≤ ∑ z' ∈ G.neighborFinset a',
          ∑ u ∈ (rtPre G (a i) (x i) s).filter (fun u => u.getLastD (x i) = a'),
            (if z' ∈ kidsF G (prd (a i) u s) a' then ((d : ℝ)⁻¹) ^ s else 0) :=
          Finset.sum_le_sum hrw
      _ = ∑ u ∈ (rtPre G (a i) (x i) s).filter (fun u => u.getLastD (x i) = a'),
          ∑ z' ∈ G.neighborFinset a',
            (if z' ∈ kidsF G (prd (a i) u s) a' then ((d : ℝ)⁻¹) ^ s else 0) :=
          Finset.sum_comm
      _ ≤ ∑ u ∈ (rtPre G (a i) (x i) s).filter (fun u => u.getLastD (x i) = a'),
          (d : ℝ) * ((d : ℝ)⁻¹) ^ s := by
          refine Finset.sum_le_sum fun u hu => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hu' := mem_filter.1 hu
          have hadj_u : G.Adj (prd (a i) u s) a' := by
            rw [← hu'.2, rtPre_getLastD_eq_vtx G hu'.1]
            exact rtPre_adj_prd_vtx G (hdart i hi) hu'.1 le_rfl
          have hsub : (G.neighborFinset a').filter (fun z' => z' ∈ kidsF G (prd (a i) u s) a') ⊆
              kidsF G (prd (a i) u s) a' := fun z' hz' => (mem_filter.1 hz').2
          exact_mod_cast (Finset.card_le_card hsub).trans (card_kidsF_le G hdeg hadj_u)
      _ = (d : ℝ) * ∑ _u ∈ (rtPre G (a i) (x i) s).filter (fun u => u.getLastD (x i) = a'),
            ((d : ℝ)⁻¹) ^ s := by rw [Finset.mul_sum]
  have hbat_sum : ∀ i ∈ S_i, ∀ ℓ ∈ lenParSet c0 K R,
      ∑ bIdx ∈ range (nBat R (ℓ, Tdum)),
        ∑ s ∈ Icc (batAt R (ℓ, Tdum) bIdx).start
            ((batAt R (ℓ, Tdum) bIdx).start + (batAt R (ℓ, Tdum) bIdx).len),
          (d : ℝ) * ∑ _u ∈ (rtPre G (a i) (x i) s).filter (fun u => u.getLastD (x i) = a'),
            ((d : ℝ)⁻¹) ^ s ≤
      2 * (d : ℝ) * ∑ s ∈ range (Bc c0 K * R + 1), Walks.greenLen G d s (x i) a' := by
    intro i _ ℓ hℓ
    have hθ' := hTdum_mem ℓ hℓ
    have htot_le : totLen (ℓ, Tdum) ≤ Bc c0 K * R :=
      (totLen_bounds hc0 hc0_half hK (by omega) hθ').2
    have h1 : ∑ bIdx ∈ range (nBat R (ℓ, Tdum)),
          ∑ s ∈ Icc (batAt R (ℓ, Tdum) bIdx).start
              ((batAt R (ℓ, Tdum) bIdx).start + (batAt R (ℓ, Tdum) bIdx).len),
            (d : ℝ) * ∑ _u ∈ (rtPre G (a i) (x i) s).filter (fun u => u.getLastD (x i) = a'),
              ((d : ℝ)⁻¹) ^ s ≤
        (d : ℝ) * ∑ bIdx ∈ range (nBat R (ℓ, Tdum)),
          ∑ s ∈ Icc (batAt R (ℓ, Tdum) bIdx).start
              ((batAt R (ℓ, Tdum) bIdx).start + (batAt R (ℓ, Tdum) bIdx).len),
            Walks.greenLen G d s (x i) a' := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun bIdx _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun s _ =>
        mul_le_mul_of_nonneg_left (sum_rtPre_end_le_greenLen G d s (a i) (x i) a') (by positivity)
    have h2 : ∑ bIdx ∈ range (nBat R (ℓ, Tdum)),
          ∑ s ∈ Icc (batAt R (ℓ, Tdum) bIdx).start
              ((batAt R (ℓ, Tdum) bIdx).start + (batAt R (ℓ, Tdum) bIdx).len),
            Walks.greenLen G d s (x i) a' ≤
        2 * ∑ s ∈ range (Bc c0 K * R + 1), Walks.greenLen G d s (x i) a' := by
      have hrw : ∀ bIdx ∈ range (nBat R (ℓ, Tdum)),
          ∑ s ∈ Icc (batAt R (ℓ, Tdum) bIdx).start
              ((batAt R (ℓ, Tdum) bIdx).start + (batAt R (ℓ, Tdum) bIdx).len),
            Walks.greenLen G d s (x i) a' =
          ∑ s ∈ range (Bc c0 K * R + 1),
            (if s ∈ Icc (batAt R (ℓ, Tdum) bIdx).start
                ((batAt R (ℓ, Tdum) bIdx).start + (batAt R (ℓ, Tdum) bIdx).len) then
              Walks.greenLen G d s (x i) a' else 0) := by
        intro bIdx hbIdx
        rw [← Finset.sum_filter]
        congr 1; ext s
        simp only [mem_filter, mem_range]
        refine ⟨fun hs => ⟨?_, hs⟩, And.right⟩
        have hle := batAt_start_add_len_le hc0 hc0_half hK (by omega) hθ' (mem_range.1 hbIdx)
        have := (mem_Icc.1 hs).2; omega
      rw [Finset.sum_congr rfl hrw, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun s _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (SCPos0.greenLen_nonneg G d s (x i) a')
      set F_b := (range (nBat R (ℓ, Tdum))).filter (fun bIdx =>
        s ∈ Icc (batAt R (ℓ, Tdum) bIdx).start
          ((batAt R (ℓ, Tdum) bIdx).start + (batAt R (ℓ, Tdum) bIdx).len))
      have hsub : F_b ⊆ {batOf R (ℓ, Tdum) s - 1, batOf R (ℓ, Tdum) s} := by
        intro bIdx hbIdx
        rw [mem_filter] at hbIdx
        have hsp := batOf_spec_Icc hc0 hc0_half hK (by omega) hθ' (mem_range.1 hbIdx.1) hbIdx.2
        rcases hsp.2.2.2 with heq | heq
        · exact mem_insert_of_mem (mem_singleton.2 heq)
        · exact mem_insert_self _ _ |> fun h => (by omega : bIdx = batOf R (ℓ, Tdum) s - 1) ▸ h
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_le_two
    calc _ ≤ (d : ℝ) * (2 * ∑ s ∈ range (Bc c0 K * R + 1), Walks.greenLen G d s (x i) a') :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = 2 * (d : ℝ) * ∑ s ∈ range (Bc c0 K * R + 1), Walks.greenLen G d s (x i) a' := by ring
  have hLne := lenParSet_nonempty hc0 hc0_half K (by omega : 1 ≤ R)
  have hLc_pos : (0 : ℝ) < (lenParSet c0 K R).card := by exact_mod_cast hLne.card_pos
  have hstep_all : ∑ z' ∈ G.neighborFinset a',
        ((R : ℝ)⁻¹) * ∑ i ∈ S_i, ((lenParSet c0 K R).card : ℝ)⁻¹ * ∑ ℓ ∈ lenParSet c0 K R,
          ∑ bIdx ∈ range (nBat R (ℓ, Tdum)),
            ∑ s ∈ Icc (batAt R (ℓ, Tdum) bIdx).start
                ((batAt R (ℓ, Tdum) bIdx).start + (batAt R (ℓ, Tdum) bIdx).len),
              ∑ _u ∈ (rtPre G (a i) (x i) s).filter (fun u =>
                  u.getLastD (x i) = a' ∧ z' ∈ kidsF G (prd (a i) u s) a' ∧
                  GoodPrefix G d c0 W O R ℓ bIdx (a i) (x i) u), ((d : ℝ)⁻¹) ^ s ≤
      ((R : ℝ)⁻¹) * ∑ i ∈ S_i,
        2 * (d : ℝ) * ∑ s ∈ range (Bc c0 K * R + 1), Walks.greenLen G d s (x i) a' := by
    refine hswap.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) (by positivity))
    calc ((lenParSet c0 K R).card : ℝ)⁻¹ * ∑ ℓ ∈ lenParSet c0 K R, _
        ≤ ((lenParSet c0 K R).card : ℝ)⁻¹ * ∑ _ℓ ∈ lenParSet c0 K R,
            (2 * (d : ℝ) * ∑ s ∈ range (Bc c0 K * R + 1), Walks.greenLen G d s (x i) a') :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ℓ hℓ => hbat_sum i hi ℓ hℓ) (by positivity)
      _ = 2 * (d : ℝ) * ∑ s ∈ range (Bc c0 K * R + 1), Walks.greenLen G d s (x i) a' := by
          rw [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hLc_pos.ne']
  refine hstep_all.trans_eq ?_
  congr 1; rw [Finset.mul_sum]

open Classical in
set_option maxHeartbeats 500000 in
/-- For a single row `(a₀, x₀)` at scale `k ∈ K_act` and fixed length tuple `ℓ`, average over
the depth table `T ∈ depParSet` and lift to the common depth product space `Ω_D`. -/
lemma t43_avg_depth_bound {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {d K : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {c0 η η_L1 : ℝ} (hc0 : 0 < c0) (hc0_half : c0 ≤ 1 / 2) (hK : 2 ≤ K)
    (W : V → ℝ) (O : Finset V) (a₀ x₀ : V) (hdart : G.Adj a₀ x₀)
    (K_act : Finset ℕ) (k : ℕ) (hk_mem : k ∈ K_act)
    (hR2 : 2 ≤ 2 ^ k)
    (hRgap : 2 * (d : ℝ) * (2 : ℝ) ^ d ≤ Real.exp ((η_L1 - η) * ((2 ^ k : ℕ) : ℝ)))
    (σ : V → Bool) {ℓ : Fin K → ℕ} (hℓ : ℓ ∈ lenParSet c0 K (2 ^ k)) :
    let R := 2 ^ k
    let Tdum : Fin K → Fin (nbMax c0) → ℕ := fun _ _ => 2 * R
    let depSpan : ↥K_act → Finset ℕ := fun j => Icc (2 ^ (j : ℕ) - 1) (3 * 2 ^ (j : ℕ))
    let Ω_D : Finset (↥K_act → ℕ) := Fintype.piFinset depSpan
    let toDepth : (↥K_act → ℕ) → ℕ → ℕ := fun ω j => if hj : j ∈ K_act then ω ⟨j, hj⟩ else 2 ^ j
    let C_cb : ℝ := (1 + (d : ℝ) * (2 : ℝ) ^ (2 * d + 2)) * ((1 - (d : ℝ)⁻¹)⁻¹) ^ 2
    ((depParSet c0 K R).card : ℝ)⁻¹ * ∑ T ∈ depParSet c0 K R,
      (∑ bIdx ∈ range (nBat R (ℓ, T)),
        ∑ u ∈ rtPre G a₀ x₀ ((batAt R (ℓ, T) bIdx).start + (batAt R (ℓ, T) bIdx).len),
          ((d : ℝ)⁻¹) ^ ((batAt R (ℓ, T) bIdx).start + (batAt R (ℓ, T) bIdx).len) *
          (if liveAt G d c0 W O R (ℓ, T) a₀ x₀ u bIdx then
            ∑ s ∈ Icc (batAt R (ℓ, T) bIdx).start
                ((batAt R (ℓ, T) bIdx).start + (batAt R (ℓ, T) bIdx).len),
              cStep d G (Real.exp (-(η * (R : ℝ))) / (1 - (d : ℝ)⁻¹)) R (ℓ, T) a₀ x₀ u s σ
          else 0)) ≤
    2 * C_cb * (((Ω_D.card : ℝ)⁻¹) * ∑ ω ∈ Ω_D,
      ∑ bIdx ∈ range (nBat R (ℓ, Tdum)),
        ∑ s ∈ Icc (batAt R (ℓ, Tdum) bIdx).start
            ((batAt R (ℓ, Tdum) bIdx).start + (batAt R (ℓ, Tdum) bIdx).len),
          ∑ u ∈ rtPre G a₀ x₀ s, ((d : ℝ)⁻¹) ^ s *
            (if GoodPrefix G d c0 W O R ℓ bIdx a₀ x₀ u then
              ∑ w ∈ kidsF G (prd a₀ u s) (vtx x₀ u s),
                SCLarge.fwdF G d σ (toDepth ω k) (vtx x₀ u s) w ^ 2 *
                  (if Real.exp (-(η_L1 * (R : ℝ))) ≤
                      |SCLarge.fwdF G d σ (toDepth ω k) (vtx x₀ u s) w| then 1 else 0)
            else 0)) := by
  dsimp only
  set R := 2 ^ k
  set Tdum : Fin K → Fin (nbMax c0) → ℕ := fun _ _ => 2 * R
  set depSpan : ↥K_act → Finset ℕ := fun j => Icc (2 ^ (j : ℕ) - 1) (3 * 2 ^ (j : ℕ))
  have hdepSpan_ne : ∀ j : ↥K_act, (depSpan j).Nonempty := fun j =>
    ⟨2 ^ (j : ℕ), mem_Icc.2 ⟨Nat.sub_le _ _, by omega⟩⟩
  set Ω_D : Finset (↥K_act → ℕ) := Fintype.piFinset depSpan
  set toDepth : (↥K_act → ℕ) → ℕ → ℕ := fun ω j => if hj : j ∈ K_act then ω ⟨j, hj⟩ else 2 ^ j
  set C_cb : ℝ := (1 + (d : ℝ) * (2 : ℝ) ^ (2 * d + 2)) * ((1 - (d : ℝ)⁻¹)⁻¹) ^ 2
  set excFn : ℕ → V → V → ℝ := fun D a' z' =>
    SCLarge.fwdF G d σ D a' z' ^ 2 *
      (if Real.exp (-(η_L1 * (R : ℝ))) ≤ |SCLarge.fwdF G d σ D a' z'| then 1 else 0)
  have hexc_nn : ∀ D a' z', 0 ≤ excFn D a' z' := fun D a' z' =>
    mul_nonneg (sq_nonneg _) (by split_ifs <;> norm_num)
  have hq_pos : (0 : ℝ) < 1 - (d : ℝ)⁻¹ := by
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have : (d : ℝ)⁻¹ ≤ 1 / 2 := inv_le_of_inv_le₀ (by positivity) (by norm_num; linarith)
    linarith
  have hTdum_p : (ℓ, Tdum) ∈ parSet c0 K R :=
    mem_product.2 ⟨hℓ, Fintype.mem_piFinset.2 fun _ =>
      Fintype.mem_piFinset.2 fun _ => mem_Icc.2 ⟨le_rfl, by simp only [Tdum]; omega⟩⟩
  have hT_le : ∀ T ∈ depParSet c0 K R,
      ∑ bIdx ∈ range (nBat R (ℓ, T)),
        ∑ u ∈ rtPre G a₀ x₀ ((batAt R (ℓ, T) bIdx).start + (batAt R (ℓ, T) bIdx).len),
          ((d : ℝ)⁻¹) ^ ((batAt R (ℓ, T) bIdx).start + (batAt R (ℓ, T) bIdx).len) *
          (if liveAt G d c0 W O R (ℓ, T) a₀ x₀ u bIdx then
            ∑ s ∈ Icc (batAt R (ℓ, T) bIdx).start
                ((batAt R (ℓ, T) bIdx).start + (batAt R (ℓ, T) bIdx).len),
              cStep d G (Real.exp (-(η * (R : ℝ))) / (1 - (d : ℝ)⁻¹)) R (ℓ, T) a₀ x₀ u s σ
          else 0) ≤
      C_cb * ∑ bIdx ∈ range (nBat R (ℓ, Tdum)),
        ∑ u ∈ rtPre G a₀ x₀ ((batAt R (ℓ, Tdum) bIdx).start + (batAt R (ℓ, Tdum) bIdx).len),
          ((d : ℝ)⁻¹) ^ ((batAt R (ℓ, Tdum) bIdx).start + (batAt R (ℓ, Tdum) bIdx).len) *
          (if GoodPrefix G d c0 W O R ℓ bIdx a₀ x₀ u then
            ∑ s ∈ Icc (batAt R (ℓ, Tdum) bIdx).start
                ((batAt R (ℓ, Tdum) bIdx).start + (batAt R (ℓ, Tdum) bIdx).len),
              ∑ w ∈ kidsF G (prd a₀ u s) (vtx x₀ u s),
                excFn ((batAt R (ℓ, T) (batOf R (ℓ, Tdum) s)).dep -
                  (s - (batAt R (ℓ, Tdum) (batOf R (ℓ, Tdum) s)).start) - 1)
                  (vtx x₀ u s) w
          else 0) := by
    intro T _
    have hnBat_eq : nBat R (ℓ, T) = nBat R (ℓ, Tdum) := by
      rw [nBat_eq_length_batPairs, nBat_eq_length_batPairs]
    rw [hnBat_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun bIdx _ => ?_
    have hind := batAt_start_indep R ℓ T Tdum bIdx
    rw [hind.1, hind.2.1, Finset.mul_sum]
    refine Finset.sum_le_sum fun u hu => ?_
    rw [← mul_assoc, mul_comm C_cb, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    split_ifs with h1 h2
    · rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun s hs => ?_
      have hadj_s : G.Adj (prd a₀ u s) (vtx x₀ u s) :=
        rtPre_adj_prd_vtx G hdart hu (mem_Icc.1 hs).2
      have hcs := cStep_le_sum_gRef G hd hdeg
        (h := Real.exp (-(η * (R : ℝ))) / (1 - (d : ℝ)⁻¹)) (by positivity) R (ℓ, T) a₀ x₀ u s σ hadj_s
      refine hcs.trans ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun w _ => ?_
      have hbo := batOf_indep R ℓ T Tdum s
      have hbst := (batAt_start_indep R ℓ T Tdum (batOf R (ℓ, Tdum) s)).1
      have hsh := sharpH_gRef_sq_le_fwdF hd hRgap
        (SCLarge.fwdOcc G d σ
          ((batAt R (ℓ, T) (batOf R (ℓ, T) s)).dep -
            (s - (batAt R (ℓ, T) (batOf R (ℓ, T) s)).start) - 1) (vtx x₀ u s) w)
      have hsh' : sharpH ((Real.exp (-(η * (R : ℝ))) / (1 - (d : ℝ)⁻¹)) /
            (2 * (d : ℝ) * (2 : ℝ) ^ d)) (gRef d G R (ℓ, T) x₀ u s w σ) ^ 2 ≤
          ((1 - (d : ℝ)⁻¹)⁻¹) ^ 2 *
            excFn ((batAt R (ℓ, T) (batOf R (ℓ, Tdum) s)).dep -
              (s - (batAt R (ℓ, Tdum) (batOf R (ℓ, Tdum) s)).start) - 1)
              (vtx x₀ u s) w := by
        rw [hbo, hbst] at hsh
        simp only [gRef, excFn, SCLarge.fwdF, hbo, hbst]
        convert hsh
        split_ifs with ha
        · exact if_pos ha
        · exact if_neg ha
      calc (1 + (d : ℝ) * (2 : ℝ) ^ (2 * d + 2)) * _
          ≤ (1 + (d : ℝ) * (2 : ℝ) ^ (2 * d + 2)) * (((1 - (d : ℝ)⁻¹)⁻¹) ^ 2 * _) :=
            mul_le_mul_of_nonneg_left hsh' (by positivity)
        _ = C_cb * _ := by simp only [C_cb]; ring
    · exfalso; exact h2 (liveAt_imp_goodPrefix G h1)
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => hexc_nn _ _ _)
    · simp
  have hT_avg : ((depParSet c0 K R).card : ℝ)⁻¹ * ∑ T ∈ depParSet c0 K R,
        (∑ bIdx ∈ range (nBat R (ℓ, Tdum)),
          ∑ u ∈ rtPre G a₀ x₀ ((batAt R (ℓ, Tdum) bIdx).start + (batAt R (ℓ, Tdum) bIdx).len),
            ((d : ℝ)⁻¹) ^ ((batAt R (ℓ, Tdum) bIdx).start + (batAt R (ℓ, Tdum) bIdx).len) *
            (if GoodPrefix G d c0 W O R ℓ bIdx a₀ x₀ u then
              ∑ s ∈ Icc (batAt R (ℓ, Tdum) bIdx).start
                  ((batAt R (ℓ, Tdum) bIdx).start + (batAt R (ℓ, Tdum) bIdx).len),
                ∑ w ∈ kidsF G (prd a₀ u s) (vtx x₀ u s),
                  excFn ((batAt R (ℓ, T) (batOf R (ℓ, Tdum) s)).dep -
                    (s - (batAt R (ℓ, Tdum) (batOf R (ℓ, Tdum) s)).start) - 1)
                    (vtx x₀ u s) w
            else 0)) ≤
      2 * (((Ω_D.card : ℝ)⁻¹) * ∑ ω ∈ Ω_D,
        ∑ bIdx ∈ range (nBat R (ℓ, Tdum)),
          ∑ u ∈ rtPre G a₀ x₀ ((batAt R (ℓ, Tdum) bIdx).start + (batAt R (ℓ, Tdum) bIdx).len),
            ((d : ℝ)⁻¹) ^ ((batAt R (ℓ, Tdum) bIdx).start + (batAt R (ℓ, Tdum) bIdx).len) *
            (if GoodPrefix G d c0 W O R ℓ bIdx a₀ x₀ u then
              ∑ s ∈ Icc (batAt R (ℓ, Tdum) bIdx).start
                  ((batAt R (ℓ, Tdum) bIdx).start + (batAt R (ℓ, Tdum) bIdx).len),
                ∑ w ∈ kidsF G (prd a₀ u s) (vtx x₀ u s),
                  excFn (toDepth ω k) (vtx x₀ u s) w
            else 0)) := by
    have hlhs : ((depParSet c0 K R).card : ℝ)⁻¹ * ∑ T ∈ depParSet c0 K R,
          (∑ bIdx ∈ range (nBat R (ℓ, Tdum)),
            ∑ u ∈ rtPre G a₀ x₀ ((batAt R (ℓ, Tdum) bIdx).start + (batAt R (ℓ, Tdum) bIdx).len),
              ((d : ℝ)⁻¹) ^ ((batAt R (ℓ, Tdum) bIdx).start + (batAt R (ℓ, Tdum) bIdx).len) *
              (if GoodPrefix G d c0 W O R ℓ bIdx a₀ x₀ u then
                ∑ s ∈ Icc (batAt R (ℓ, Tdum) bIdx).start
                    ((batAt R (ℓ, Tdum) bIdx).start + (batAt R (ℓ, Tdum) bIdx).len),
                  ∑ w ∈ kidsF G (prd a₀ u s) (vtx x₀ u s),
                    excFn ((batAt R (ℓ, T) (batOf R (ℓ, Tdum) s)).dep -
                      (s - (batAt R (ℓ, Tdum) (batOf R (ℓ, Tdum) s)).start) - 1)
                      (vtx x₀ u s) w
              else 0)) =
        ∑ bIdx ∈ range (nBat R (ℓ, Tdum)),
          ∑ u ∈ rtPre G a₀ x₀ ((batAt R (ℓ, Tdum) bIdx).start + (batAt R (ℓ, Tdum) bIdx).len),
            ((d : ℝ)⁻¹) ^ ((batAt R (ℓ, Tdum) bIdx).start + (batAt R (ℓ, Tdum) bIdx).len) *
            (if GoodPrefix G d c0 W O R ℓ bIdx a₀ x₀ u then
              ∑ s ∈ Icc (batAt R (ℓ, Tdum) bIdx).start
                  ((batAt R (ℓ, Tdum) bIdx).start + (batAt R (ℓ, Tdum) bIdx).len),
                ∑ w ∈ kidsF G (prd a₀ u s) (vtx x₀ u s),
                  ((depParSet c0 K R).card : ℝ)⁻¹ * ∑ T ∈ depParSet c0 K R,
                    excFn ((batAt R (ℓ, T) (batOf R (ℓ, Tdum) s)).dep -
                      (s - (batAt R (ℓ, Tdum) (batOf R (ℓ, Tdum) s)).start) - 1)
                      (vtx x₀ u s) w
            else 0) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun bIdx _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.mul_sum, ← mul_assoc, mul_comm ((depParSet c0 K R).card : ℝ)⁻¹, mul_assoc]
      congr 1
      split_ifs with hg
      · rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_comm, Finset.mul_sum]
      · simp
    have hrhs : ((Ω_D.card : ℝ)⁻¹) * ∑ ω ∈ Ω_D,
          (∑ bIdx ∈ range (nBat R (ℓ, Tdum)),
            ∑ u ∈ rtPre G a₀ x₀ ((batAt R (ℓ, Tdum) bIdx).start + (batAt R (ℓ, Tdum) bIdx).len),
              ((d : ℝ)⁻¹) ^ ((batAt R (ℓ, Tdum) bIdx).start + (batAt R (ℓ, Tdum) bIdx).len) *
              (if GoodPrefix G d c0 W O R ℓ bIdx a₀ x₀ u then
                ∑ s ∈ Icc (batAt R (ℓ, Tdum) bIdx).start
                    ((batAt R (ℓ, Tdum) bIdx).start + (batAt R (ℓ, Tdum) bIdx).len),
                  ∑ w ∈ kidsF G (prd a₀ u s) (vtx x₀ u s),
                    excFn (toDepth ω k) (vtx x₀ u s) w
              else 0)) =
        ∑ bIdx ∈ range (nBat R (ℓ, Tdum)),
          ∑ u ∈ rtPre G a₀ x₀ ((batAt R (ℓ, Tdum) bIdx).start + (batAt R (ℓ, Tdum) bIdx).len),
            ((d : ℝ)⁻¹) ^ ((batAt R (ℓ, Tdum) bIdx).start + (batAt R (ℓ, Tdum) bIdx).len) *
            (if GoodPrefix G d c0 W O R ℓ bIdx a₀ x₀ u then
              ∑ s ∈ Icc (batAt R (ℓ, Tdum) bIdx).start
                  ((batAt R (ℓ, Tdum) bIdx).start + (batAt R (ℓ, Tdum) bIdx).len),
                ∑ w ∈ kidsF G (prd a₀ u s) (vtx x₀ u s),
                  ((Ω_D.card : ℝ)⁻¹) * ∑ ω ∈ Ω_D, excFn (toDepth ω k) (vtx x₀ u s) w
            else 0) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun bIdx _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.mul_sum, ← mul_assoc, mul_comm ((Ω_D.card : ℝ)⁻¹), mul_assoc]
      refine congrArg (fun y : ℝ => ((d : ℝ)⁻¹) ^
        ((batAt R (ℓ, Tdum) bIdx).start + (batAt R (ℓ, Tdum) bIdx).len) * y) ?_
      split_ifs with hg
      · rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_comm, Finset.mul_sum]
      · simp
    rw [hlhs, hrhs, Finset.mul_sum]
    refine Finset.sum_le_sum fun bIdx hbIdx => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [← mul_assoc, mul_comm (2 : ℝ), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    split_ifs with hg
    · rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun s hs => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun w _ => ?_
      have hbo := batOf_spec_Icc hc0 hc0_half hK (by omega) hTdum_p (mem_range.1 hbIdx) hs
      set bIdx' := batOf R (ℓ, Tdum) s
      set off := s - (batAt R (ℓ, Tdum) bIdx').start
      have hoff_le : off ≤ R := hbo.2.2.1
      have hbIdx'_len : bIdx' < (batPairs R ℓ).length := by
        rw [← nBat_eq_length_batPairs R (ℓ, Tdum)]; exact hbo.1
      set hb := (batPairs R ℓ)[bIdx']'hbIdx'_len
      have hnb_lt : hb.2 < nbMax c0 := by
        have h1 : hb.2 < nbIn R (ℓ hb.1) := batPairs_mem_spec (List.getElem_mem hbIdx'_len)
        have h2 := (lenSet_mem_bounds hc0 hc0_half (by omega : 1 ≤ R)
          (Fintype.mem_piFinset.1 hℓ hb.1)).2.2.2
        omega
      have hdep_eq : ∀ T : Fin K → Fin (nbMax c0) → ℕ,
          (batAt R (ℓ, T) bIdx').dep = T hb.1 ⟨hb.2, hnb_lt⟩ := by
        intro T
        have hlt' : bIdx' < nBat R (ℓ, T) := by rw [nBat_eq_length_batPairs]; exact hbIdx'_len
        rw [batAt_eq_mkBat R (ℓ, T) hlt']
        simp [mkBat, depAt, hnb_lt, hb]
      simp_rw [hdep_eq]
      rw [avgDep_coord c0 K R hb.1 ⟨hb.2, hnb_lt⟩ (fun d0 => excFn (d0 - off - 1) (vtx x₀ u s) w)]
      have hΩ_marg : ((Ω_D.card : ℝ)⁻¹) * ∑ ω ∈ Ω_D, excFn (toDepth ω k) (vtx x₀ u s) w =
          ((depSpan ⟨k, hk_mem⟩).card : ℝ)⁻¹ *
            ∑ D ∈ depSpan ⟨k, hk_mem⟩, excFn D (vtx x₀ u s) w := by
        have hto : ∀ ω : ↥K_act → ℕ, toDepth ω k = ω ⟨k, hk_mem⟩ := fun ω => by
          simp [toDepth, hk_mem]
        simp_rw [hto]
        exact piFinset_avg_coord depSpan hdepSpan_ne ⟨k, hk_mem⟩
          (fun D => excFn D (vtx x₀ u s) w)
      rw [hΩ_marg]
      have hcard_dep : (depSet R).card = R + 1 := by
        unfold depSet; rw [Nat.card_Icc]; omega
      have hcard_span : (depSpan ⟨k, hk_mem⟩).card = 2 * (R + 1) := by
        simp only [depSpan, R]; rw [Nat.card_Icc]; omega
      have hsum_inj : ∑ d0 ∈ depSet R, excFn (d0 - off - 1) (vtx x₀ u s) w ≤
          ∑ D ∈ depSpan ⟨k, hk_mem⟩, excFn D (vtx x₀ u s) w := by
        have hmap : ∑ d0 ∈ depSet R, excFn (d0 - off - 1) (vtx x₀ u s) w =
            ∑ D ∈ (depSet R).image (fun d0 => d0 - off - 1), excFn D (vtx x₀ u s) w := by
          symm
          refine Finset.sum_image fun a₁ ha₁ a₂ ha₂ heq => ?_
          have h1 := mem_Icc.1 ha₁; have h2 := mem_Icc.1 ha₂; omega
        rw [hmap]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hexc_nn _ _ _)
        intro D hD
        obtain ⟨d0, hd0, rfl⟩ := mem_image.1 hD
        have h1 := mem_Icc.1 hd0
        change d0 - off - 1 ∈ Icc (R - 1) (3 * R)
        exact mem_Icc.2 ⟨by omega, by omega⟩
      rw [hcard_dep, hcard_span, Nat.cast_mul, Nat.cast_ofNat, mul_inv]
      have hcoeff : ((R + 1 : ℕ) : ℝ)⁻¹ = 2 * (2⁻¹ * ((R + 1 : ℕ) : ℝ)⁻¹) := by ring
      conv_lhs => rw [hcoeff, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hsum_inj (show (0 : ℝ) ≤ 2⁻¹ * ((R + 1 : ℕ) : ℝ)⁻¹ by positivity))
        (by norm_num)
    · simp
  have hstep_take : ∀ ω ∈ Ω_D,
      ∑ bIdx ∈ range (nBat R (ℓ, Tdum)),
        ∑ u ∈ rtPre G a₀ x₀ ((batAt R (ℓ, Tdum) bIdx).start + (batAt R (ℓ, Tdum) bIdx).len),
          ((d : ℝ)⁻¹) ^ ((batAt R (ℓ, Tdum) bIdx).start + (batAt R (ℓ, Tdum) bIdx).len) *
          (if GoodPrefix G d c0 W O R ℓ bIdx a₀ x₀ u then
            ∑ s ∈ Icc (batAt R (ℓ, Tdum) bIdx).start
                ((batAt R (ℓ, Tdum) bIdx).start + (batAt R (ℓ, Tdum) bIdx).len),
              ∑ w ∈ kidsF G (prd a₀ u s) (vtx x₀ u s),
                excFn (toDepth ω k) (vtx x₀ u s) w
          else 0) ≤
      ∑ bIdx ∈ range (nBat R (ℓ, Tdum)),
        ∑ s ∈ Icc (batAt R (ℓ, Tdum) bIdx).start
            ((batAt R (ℓ, Tdum) bIdx).start + (batAt R (ℓ, Tdum) bIdx).len),
          ∑ u ∈ rtPre G a₀ x₀ s, ((d : ℝ)⁻¹) ^ s *
            (if GoodPrefix G d c0 W O R ℓ bIdx a₀ x₀ u then
              ∑ w ∈ kidsF G (prd a₀ u s) (vtx x₀ u s),
                excFn (toDepth ω k) (vtx x₀ u s) w
            else 0) := by
    intro ω _
    refine Finset.sum_le_sum fun bIdx _ => ?_
    have hswap_s : ∑ u ∈ rtPre G a₀ x₀ ((batAt R (ℓ, Tdum) bIdx).start + (batAt R (ℓ, Tdum) bIdx).len),
          ((d : ℝ)⁻¹) ^ ((batAt R (ℓ, Tdum) bIdx).start + (batAt R (ℓ, Tdum) bIdx).len) *
          (if GoodPrefix G d c0 W O R ℓ bIdx a₀ x₀ u then
            ∑ s ∈ Icc (batAt R (ℓ, Tdum) bIdx).start
                ((batAt R (ℓ, Tdum) bIdx).start + (batAt R (ℓ, Tdum) bIdx).len),
              ∑ w ∈ kidsF G (prd a₀ u s) (vtx x₀ u s),
                excFn (toDepth ω k) (vtx x₀ u s) w
          else 0) =
        ∑ s ∈ Icc (batAt R (ℓ, Tdum) bIdx).start
            ((batAt R (ℓ, Tdum) bIdx).start + (batAt R (ℓ, Tdum) bIdx).len),
          ∑ u ∈ rtPre G a₀ x₀ ((batAt R (ℓ, Tdum) bIdx).start + (batAt R (ℓ, Tdum) bIdx).len),
            ((d : ℝ)⁻¹) ^ ((batAt R (ℓ, Tdum) bIdx).start + (batAt R (ℓ, Tdum) bIdx).len) *
            (if GoodPrefix G d c0 W O R ℓ bIdx a₀ x₀ u then
              ∑ w ∈ kidsF G (prd a₀ u s) (vtx x₀ u s),
                excFn (toDepth ω k) (vtx x₀ u s) w
            else 0) := by
      trans ∑ u ∈ rtPre G a₀ x₀ ((batAt R (ℓ, Tdum) bIdx).start + (batAt R (ℓ, Tdum) bIdx).len),
          ∑ s ∈ Icc (batAt R (ℓ, Tdum) bIdx).start
              ((batAt R (ℓ, Tdum) bIdx).start + (batAt R (ℓ, Tdum) bIdx).len),
            ((d : ℝ)⁻¹) ^ ((batAt R (ℓ, Tdum) bIdx).start + (batAt R (ℓ, Tdum) bIdx).len) *
            (if GoodPrefix G d c0 W O R ℓ bIdx a₀ x₀ u then
              ∑ w ∈ kidsF G (prd a₀ u s) (vtx x₀ u s),
                excFn (toDepth ω k) (vtx x₀ u s) w
            else 0)
      · refine Finset.sum_congr rfl fun u _ => ?_
        split_ifs <;> simp [Finset.mul_sum]
      · exact Finset.sum_comm
    rw [hswap_s]
    refine Finset.sum_le_sum fun s hs => ?_
    obtain ⟨hs1, hs2⟩ := mem_Icc.1 hs
    have hdep_take : ∀ u ∈ rtPre G a₀ x₀ ((batAt R (ℓ, Tdum) bIdx).start + (batAt R (ℓ, Tdum) bIdx).len),
        (if GoodPrefix G d c0 W O R ℓ bIdx a₀ x₀ u then
          ∑ w ∈ kidsF G (prd a₀ u s) (vtx x₀ u s),
            excFn (toDepth ω k) (vtx x₀ u s) w
        else 0) =
        (if GoodPrefix G d c0 W O R ℓ bIdx a₀ x₀ (u.take (s + 1)) then
          ∑ w ∈ kidsF G (prd a₀ (u.take (s + 1)) s) (vtx x₀ (u.take (s + 1)) s),
            excFn (toDepth ω k) (vtx x₀ (u.take (s + 1)) s) w
        else 0) := by
      intro u hu
      have hup := rtPre_mem_props G hu
      have hv : vtx x₀ (u.take (s + 1)) s = vtx x₀ u s := by
        unfold vtx
        rw [List.getD_eq_getElem _ _ (by rw [List.length_take]; omega), List.getElem_take,
          List.getD_eq_getElem _ _ (by omega)]
      have hp : prd a₀ (u.take (s + 1)) s = prd a₀ u s := by
        unfold prd; split_ifs with h0
        · rfl
        · rw [List.getD_eq_getElem _ _ (by rw [List.length_take]; omega), List.getElem_take,
            List.getD_eq_getElem _ _ (by omega)]
      rw [goodPrefix_take_iff G hs1, hv, hp]
    have hcongr : ∑ u ∈ rtPre G a₀ x₀ ((batAt R (ℓ, Tdum) bIdx).start + (batAt R (ℓ, Tdum) bIdx).len),
          ((d : ℝ)⁻¹) ^ ((batAt R (ℓ, Tdum) bIdx).start + (batAt R (ℓ, Tdum) bIdx).len) *
          (if GoodPrefix G d c0 W O R ℓ bIdx a₀ x₀ u then
            ∑ w ∈ kidsF G (prd a₀ u s) (vtx x₀ u s),
              excFn (toDepth ω k) (vtx x₀ u s) w
          else 0) =
        ∑ u ∈ rtPre G a₀ x₀ ((batAt R (ℓ, Tdum) bIdx).start + (batAt R (ℓ, Tdum) bIdx).len),
          ((d : ℝ)⁻¹) ^ ((batAt R (ℓ, Tdum) bIdx).start + (batAt R (ℓ, Tdum) bIdx).len) *
          (if GoodPrefix G d c0 W O R ℓ bIdx a₀ x₀ (u.take (s + 1)) then
            ∑ w ∈ kidsF G (prd a₀ (u.take (s + 1)) s) (vtx x₀ (u.take (s + 1)) s),
              excFn (toDepth ω k) (vtx x₀ (u.take (s + 1)) s) w
          else 0) :=
      Finset.sum_congr rfl fun u hu => by rw [hdep_take u hu]
    rw [hcongr]
    exact sum_rtPre_take_le G hd hdeg hdart hs2
      (fun u₀ => if GoodPrefix G d c0 W O R ℓ bIdx a₀ x₀ u₀ then
        ∑ w ∈ kidsF G (prd a₀ u₀ s) (vtx x₀ u₀ s), excFn (toDepth ω k) (vtx x₀ u₀ s) w else 0)
      (fun _ => by split_ifs; exact Finset.sum_nonneg fun _ _ => hexc_nn _ _ _; exact le_rfl)
  calc ((depParSet c0 K R).card : ℝ)⁻¹ * ∑ T ∈ depParSet c0 K R, _
      ≤ ((depParSet c0 K R).card : ℝ)⁻¹ * ∑ T ∈ depParSet c0 K R, (C_cb * _) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hT_le) (by positivity)
    _ = C_cb * (((depParSet c0 K R).card : ℝ)⁻¹ * ∑ T ∈ depParSet c0 K R, _) := by
        rw [← Finset.mul_sum]; ring
    _ ≤ C_cb * (2 * (((Ω_D.card : ℝ)⁻¹) * ∑ ω ∈ Ω_D, _)) :=
        mul_le_mul_of_nonneg_left hT_avg (by positivity)
    _ ≤ 2 * C_cb * (((Ω_D.card : ℝ)⁻¹) * ∑ ω ∈ Ω_D, _) := by
        rw [show C_cb * (2 * (((Ω_D.card : ℝ)⁻¹) * ∑ ω ∈ Ω_D, _)) =
          2 * C_cb * (((Ω_D.card : ℝ)⁻¹) * ∑ ω ∈ Ω_D, _) by ring]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum hstep_take) (by positivity)) (by positivity)

open Classical in
/-- Finite-sum reindexing at a fixed scale `R` between aggregated dart weights and row sums. -/
lemma t43_reindex_k {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d K R : ℕ) (c0 : ℝ) (W : V → ℝ) (O : Finset V) {ι : Type} [Fintype ι] [DecidableEq ι]
    (a x : ι → V) (S_i : Finset ι) (F_az : V → V → ℝ) :
    let Tdum : Fin K → Fin (nbMax c0) → ℕ := fun _ _ => 2 * R
    ∑ a' : V, ∑ z' ∈ G.neighborFinset a',
      (((R : ℝ)⁻¹) * ∑ i ∈ S_i, ((lenParSet c0 K R).card : ℝ)⁻¹ * ∑ ℓ ∈ lenParSet c0 K R,
        ∑ bIdx ∈ range (nBat R (ℓ, Tdum)),
          ∑ s ∈ Icc (batAt R (ℓ, Tdum) bIdx).start
              ((batAt R (ℓ, Tdum) bIdx).start + (batAt R (ℓ, Tdum) bIdx).len),
            ∑ _u ∈ (rtPre G (a i) (x i) s).filter (fun u =>
                u.getLastD (x i) = a' ∧ z' ∈ kidsF G (prd (a i) u s) a' ∧
                GoodPrefix G d c0 W O R ℓ bIdx (a i) (x i) u), ((d : ℝ)⁻¹) ^ s) * F_az a' z' =
    ((R : ℝ)⁻¹) * ((lenParSet c0 K R).card : ℝ)⁻¹ *
      ∑ i ∈ S_i, ∑ ℓ ∈ lenParSet c0 K R,
        ∑ bIdx ∈ range (nBat R (ℓ, Tdum)),
          ∑ s ∈ Icc (batAt R (ℓ, Tdum) bIdx).start
              ((batAt R (ℓ, Tdum) bIdx).start + (batAt R (ℓ, Tdum) bIdx).len),
            ∑ u ∈ rtPre G (a i) (x i) s, ((d : ℝ)⁻¹) ^ s *
              (if GoodPrefix G d c0 W O R ℓ bIdx (a i) (x i) u then
                ∑ w ∈ kidsF G (prd (a i) u s) (vtx (x i) u s), F_az (vtx (x i) u s) w
              else 0) := by
  dsimp only
  set Tdum : Fin K → Fin (nbMax c0) → ℕ := fun _ _ => 2 * R
  symm
  rw [Finset.mul_sum]
  calc ∑ i ∈ S_i,
        ((R : ℝ)⁻¹ * ((lenParSet c0 K R).card : ℝ)⁻¹) *
          ∑ ℓ ∈ lenParSet c0 K R,
            ∑ bIdx ∈ range (nBat R (ℓ, Tdum)),
              ∑ s ∈ Icc (batAt R (ℓ, Tdum) bIdx).start
                  ((batAt R (ℓ, Tdum) bIdx).start + (batAt R (ℓ, Tdum) bIdx).len),
                ∑ u ∈ rtPre G (a i) (x i) s, ((d : ℝ)⁻¹) ^ s *
                  (if GoodPrefix G d c0 W O R ℓ bIdx (a i) (x i) u then
                    ∑ w ∈ kidsF G (prd (a i) u s) (vtx (x i) u s), F_az (vtx (x i) u s) w
                  else 0)
      = ∑ i ∈ S_i,
          ((R : ℝ)⁻¹) * (((lenParSet c0 K R).card : ℝ)⁻¹ *
            ∑ ℓ ∈ lenParSet c0 K R,
              ∑ bIdx ∈ range (nBat R (ℓ, Tdum)),
                ∑ s ∈ Icc (batAt R (ℓ, Tdum) bIdx).start
                    ((batAt R (ℓ, Tdum) bIdx).start + (batAt R (ℓ, Tdum) bIdx).len),
                  ∑ a' : V, ∑ z' ∈ G.neighborFinset a',
                    ∑ _u ∈ (rtPre G (a i) (x i) s).filter (fun u =>
                        u.getLastD (x i) = a' ∧ z' ∈ kidsF G (prd (a i) u s) a' ∧
                        GoodPrefix G d c0 W O R ℓ bIdx (a i) (x i) u),
                      ((d : ℝ)⁻¹) ^ s * F_az a' z') := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_assoc]; congr 1; congr 1
        refine Finset.sum_congr rfl fun ℓ _ => Finset.sum_congr rfl fun bIdx _ =>
          Finset.sum_congr rfl fun s _ => ?_
        rw [← Finset.sum_fiberwise (rtPre G (a i) (x i) s) (fun u => u.getLastD (x i))]
        refine Finset.sum_congr rfl fun a' _ => ?_
        have h1 : ∀ u ∈ (rtPre G (a i) (x i) s).filter (fun u => u.getLastD (x i) = a'),
            ((d : ℝ)⁻¹) ^ s * (if GoodPrefix G d c0 W O R ℓ bIdx (a i) (x i) u then
              ∑ w ∈ kidsF G (prd (a i) u s) (vtx (x i) u s), F_az (vtx (x i) u s) w
            else 0) =
            ∑ z' ∈ G.neighborFinset a',
              (if z' ∈ kidsF G (prd (a i) u s) a' ∧
                  GoodPrefix G d c0 W O R ℓ bIdx (a i) (x i) u then
                ((d : ℝ)⁻¹) ^ s * F_az a' z' else 0) := by
          intro u hu
          have hv : vtx (x i) u s = a' := by
            rw [← rtPre_getLastD_eq_vtx G (mem_filter.1 hu).1, (mem_filter.1 hu).2]
          rw [hv]
          split_ifs with hg
          · rw [Finset.mul_sum]
            have hsub : kidsF G (prd (a i) u s) a' ⊆ G.neighborFinset a' := Finset.erase_subset _ _
            rw [← Finset.sum_filter]
            congr 1; ext z'
            simp only [mem_filter, hg, and_true]
            exact ⟨fun hz' => ⟨hsub hz', hz'⟩, And.right⟩
          · simp [hg]
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun z' _ => ?_
        rw [← Finset.sum_filter, Finset.filter_filter]
    _ = _ := by
        have hpull : ∀ (f : V → V → ι → (Fin K → ℕ) → ℕ → ℕ → ℝ),
            ∑ i ∈ S_i, ∑ ℓ ∈ lenParSet c0 K R,
              ∑ bIdx ∈ range (nBat R (ℓ, Tdum)),
                ∑ s ∈ Icc (batAt R (ℓ, Tdum) bIdx).start
                    ((batAt R (ℓ, Tdum) bIdx).start + (batAt R (ℓ, Tdum) bIdx).len),
                  ∑ a' : V, ∑ z' ∈ G.neighborFinset a', f a' z' i ℓ bIdx s =
            ∑ a' : V, ∑ z' ∈ G.neighborFinset a',
              ∑ i ∈ S_i, ∑ ℓ ∈ lenParSet c0 K R,
                ∑ bIdx ∈ range (nBat R (ℓ, Tdum)),
                  ∑ s ∈ Icc (batAt R (ℓ, Tdum) bIdx).start
                      ((batAt R (ℓ, Tdum) bIdx).start + (batAt R (ℓ, Tdum) bIdx).len),
                    f a' z' i ℓ bIdx s := by
          intro f
          calc _ = ∑ i ∈ S_i, ∑ ℓ ∈ lenParSet c0 K R,
                ∑ bIdx ∈ range (nBat R (ℓ, Tdum)),
                  ∑ a' : V, ∑ z' ∈ G.neighborFinset a',
                    ∑ s ∈ Icc (batAt R (ℓ, Tdum) bIdx).start
                        ((batAt R (ℓ, Tdum) bIdx).start + (batAt R (ℓ, Tdum) bIdx).len),
                      f a' z' i ℓ bIdx s := by
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun ℓ _ =>
                  Finset.sum_congr rfl fun bIdx _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun a' _ => Finset.sum_comm
            _ = ∑ i ∈ S_i, ∑ ℓ ∈ lenParSet c0 K R,
                ∑ a' : V, ∑ z' ∈ G.neighborFinset a',
                  ∑ bIdx ∈ range (nBat R (ℓ, Tdum)),
                    ∑ s ∈ Icc (batAt R (ℓ, Tdum) bIdx).start
                        ((batAt R (ℓ, Tdum) bIdx).start + (batAt R (ℓ, Tdum) bIdx).len),
                      f a' z' i ℓ bIdx s := by
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun ℓ _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun a' _ => Finset.sum_comm
            _ = ∑ i ∈ S_i, ∑ a' : V, ∑ z' ∈ G.neighborFinset a',
                ∑ ℓ ∈ lenParSet c0 K R,
                  ∑ bIdx ∈ range (nBat R (ℓ, Tdum)),
                    ∑ s ∈ Icc (batAt R (ℓ, Tdum) bIdx).start
                        ((batAt R (ℓ, Tdum) bIdx).start + (batAt R (ℓ, Tdum) bIdx).len),
                      f a' z' i ℓ bIdx s := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun a' _ => Finset.sum_comm
            _ = _ := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun a' _ => Finset.sum_comm
        have hinst := hpull (fun a' z' i ℓ bIdx s =>
          ∑ _u ∈ (rtPre G (a i) (x i) s).filter (fun u =>
              u.getLastD (x i) = a' ∧ z' ∈ kidsF G (prd (a i) u s) a' ∧
              GoodPrefix G d c0 W O R ℓ bIdx (a i) (x i) u),
            ((R : ℝ)⁻¹) * (((lenParSet c0 K R).card : ℝ)⁻¹ * (((d : ℝ)⁻¹) ^ s * F_az a' z')))
        simpa only [Finset.mul_sum, Finset.sum_mul, mul_assoc] using hinst

/-- Aggregated `(L1)` row index `(k ∈ K_act, a', z')` with `G.Adj a' z'`. -/
abbrev t43Idx (V : Type) (G : SimpleGraph V) (K_act : Finset ℕ) : Type :=
  { p : ↥K_act × V × V // G.Adj p.2.1 p.2.2 }

open Classical in
/-- Aggregated `(L1)` dart weight at scale `k` and dart `a' → z'`. -/
def t43WtOf {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d K : ℕ) (c0 : ℝ) (W : V → ℝ) (O : Finset V) {ι : Type} [Fintype ι] [DecidableEq ι]
    (a x : ι → V) (actI : Finset ι) (scOf : ι → ℕ) (K_act : Finset ℕ)
    (p : t43Idx V G K_act) : ℝ :=
  let k := (p.1.1 : ℕ)
  let R := 2 ^ k
  let a' := p.1.2.1
  let z' := p.1.2.2
  let Tdum : Fin K → Fin (nbMax c0) → ℕ := fun _ _ => 2 * R
  ((R : ℝ)⁻¹) * ∑ i ∈ actI.filter (fun i => scOf i = k),
    ((lenParSet c0 K R).card : ℝ)⁻¹ * ∑ ℓ ∈ lenParSet c0 K R,
      ∑ bIdx ∈ range (nBat R (ℓ, Tdum)),
        ∑ s ∈ Icc (batAt R (ℓ, Tdum) bIdx).start
            ((batAt R (ℓ, Tdum) bIdx).start + (batAt R (ℓ, Tdum) bIdx).len),
          ∑ _u ∈ (rtPre G (a i) (x i) s).filter (fun u =>
              u.getLastD (x i) = a' ∧ z' ∈ kidsF G (prd (a i) u s) a' ∧
              GoodPrefix G d c0 W O R ℓ bIdx (a i) (x i) u),
            ((d : ℝ)⁻¹) ^ s

open Classical in
/-- Aggregated `(L1)` row family for `[T43]`. -/
def t43RLg {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d K : ℕ) (c0 : ℝ) (W : V → ℝ) (O : Finset V) {ι : Type} [Fintype ι] [DecidableEq ι]
    (a x : ι → V) (actI : Finset ι) (scOf : ι → ℕ) (K_act : Finset ℕ) :
    SCLarge.LgRows (t43Idx V G K_act) V :=
  ⟨fun p => p.1.2.1, fun p => p.1.2.1, fun p => p.1.2.2, fun p => (p.1.1 : ℕ),
   t43WtOf G d K c0 W O a x actI scOf K_act⟩

lemma t43WtOf_nonneg {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d K : ℕ) (c0 : ℝ) (W : V → ℝ) (O : Finset V) {ι : Type} [Fintype ι] [DecidableEq ι]
    (a x : ι → V) (actI : Finset ι) (scOf : ι → ℕ) (K_act : Finset ℕ)
    (p : t43Idx V G K_act) :
    0 ≤ t43WtOf G d K c0 W O a x actI scOf K_act p := by
  unfold t43WtOf
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => by positivity))

lemma t43WtOf_pos_wit {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d K : ℕ) (c0 : ℝ) (W : V → ℝ) (O : Finset V) {ι : Type} [Fintype ι] [DecidableEq ι]
    (a x : ι → V) (actI : Finset ι) (scOf : ι → ℕ) (K_act : Finset ℕ)
    (p : t43Idx V G K_act) (hpos : 0 < t43WtOf G d K c0 W O a x actI scOf K_act p) :
    let k := (p.1.1 : ℕ)
    let R := 2 ^ k
    let Tdum : Fin K → Fin (nbMax c0) → ℕ := fun _ _ => 2 * R
    ∃ i ∈ actI, scOf i = k ∧
      ∃ ℓ ∈ lenParSet c0 K R,
        ∃ bIdx ∈ range (nBat R (ℓ, Tdum)),
          ∃ s ∈ Icc (batAt R (ℓ, Tdum) bIdx).start
            ((batAt R (ℓ, Tdum) bIdx).start + (batAt R (ℓ, Tdum) bIdx).len),
            ∃ u ∈ rtPre G (a i) (x i) s,
              u.getLastD (x i) = p.1.2.1 ∧ p.1.2.2 ∈ kidsF G (prd (a i) u s) p.1.2.1 ∧
              GoodPrefix G d c0 W O R ℓ bIdx (a i) (x i) u := by
  classical
  by_contra hno
  have hzero : t43WtOf G d K c0 W O a x actI scOf K_act p = 0 := by
    unfold t43WtOf; dsimp only
    rw [Finset.sum_eq_zero, mul_zero]
    intro i hi
    rw [Finset.sum_eq_zero, mul_zero]
    intro ℓ hℓ
    refine Finset.sum_eq_zero fun bIdx hbIdx => Finset.sum_eq_zero fun s hs => ?_
    refine Finset.sum_eq_zero fun u hu => ?_
    exfalso; apply hno
    rw [mem_filter] at hi hu
    exact ⟨i, hi.1, hi.2, ℓ, hℓ, bIdx, hbIdx, s, hs, u, hu.1, hu.2.1, hu.2.2.1, hu.2.2.2⟩
  linarith only [hpos, hzero]

open Classical in
/-- Verification of `SCLarge.LgHyp` for `t43RLg` at every depth sample `ω ∈ Ω_D`. -/
lemma t43_lgHyp {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {d K R0 Nov mult h0_P4 : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (hK : 2 ≤ K)
    {lamLo Kth Cb c0 C_P7 CV : ℝ} (hlo : 0 < lamLo) (hc0 : 0 < c0) (hc0_half : c0 ≤ 1 / 2)
    (hc0_CV : 2 * Real.logb (d : ℝ) CV ≤ Hc c0 / 2) (hc0_H : 60 ≤ Hc c0)
    (hCV1 : 1 ≤ CV) (hC_P7 : 0 ≤ C_P7)
    (hP4_ball : ∀ (y : V) (h : ℕ), h0_P4 ≤ h → SCCutsPre.V0c G d y ≤ ((d : ℝ)⁻¹) ^ h →
      SCCutsPre.FullBall G d y (h / 5))
    (hP6_cmp : ∀ (O : Finset V) (a y : V) (J j : ℕ), G.Adj a y → 1 ≤ j →
      ∑ l ∈ SCCutsPre.survivors G O a y j,
        ((d : ℝ)⁻¹) ^ j * SCCutsPre.bDart G d O (l.dropLast.getLastD y) (l.getLastD y) J ≤
      SCCutsPre.bPlus G d O a y (J + j))
    (hP7_bd : ∀ (lam : V → ℝ) (O : Finset V),
      (∀ v, 0 ≤ lam v ∧ lam v ≤ lamc d) → (∀ v, v ∉ O → lam v = lamc d) →
      ∀ (a z : V) (J : ℕ), G.Adj a z → lam z = lamc d → 1 ≤ J →
        |SCClock.hcOcc G lam (univ.erase a) z - (d : ℝ)⁻¹| ≤
          C_P7 * (1 / Real.sqrt J + Real.sqrt (SCCutsPre.bPlus G d O a z (J + 4))))
    {Pth : List V} {lam : V → ℝ} {O : Finset V} {W : V → ℝ}
    {ι : Type} [Fintype ι] [DecidableEq ι] {a x : ι → V}
    (hset : BatSet G d lamLo Cb lam O W (SCTransport.setA G Pth) mult a x)
    (hret : ∀ i, x i ∉ SCTransport.Hset G d Kth (1 / (Rsc G d c0 W (x i) : ℝ)) (SCTransport.setA G Pth))
    (hV0_le_Vc : ∀ y, SCCutsPre.V0c G d y ≤ SCCutsPre.Vc G d W y)
    (hVc_nbr : ∀ y z, G.Adj y z → SCCutsPre.Vc G d W y ≤ CV * SCCutsPre.Vc G d W z)
    (hOv : ∀ (y : V) (S : Finset ℕ),
      (∀ k ∈ S, ∃ z : V, SCTransport.nearBy G (3 * 2 ^ k + 1) y z ∧
        0 < SCTransport.q4Maj G d c0 (Bc c0 K) (SCCutsPre.cutCharge G d) W
          (SCTransport.srcSet G d c0 (SCCutsPre.cutCharge G d) W (SCTransport.setA G Pth) k) k z) →
      S.card ≤ Nov)
    (hR_small : ∀ R : ℕ, R0 ≤ R → 2 ≤ R ∧ h0_P4 ≤ ⌊Hc c0 * (R : ℝ)⌋₊) :
    let actI : Finset ι := univ.filter (fun i => R0 ≤ Rsc G d c0 W (x i))
    let scOf : ι → ℕ := fun i => SCTransport.scIdx d c0 (SCCutsPre.Vc G d W (x i))
    let K_act : Finset ℕ := actI.image scOf
    let depSpan : ↥K_act → Finset ℕ := fun k => Icc (2 ^ (k : ℕ) - 1) (3 * 2 ^ (k : ℕ))
    let Ω_D : Finset (↥K_act → ℕ) := Fintype.piFinset depSpan
    let toDepth : (↥K_act → ℕ) → ℕ → ℕ := fun ω k => if hk : k ∈ K_act then ω ⟨k, hk⟩ else 2 ^ k
    ∀ ω ∈ Ω_D, SCLarge.LgHyp G d lamLo (Real.log (d : ℝ) / 2) (2 * C_P7) 1 Kth
      (2 * (d : ℝ) * (mult : ℝ)) c0 (Bc c0 K) 0 Nov 1
      (SCCutsPre.cutCharge G d) W Pth lam
      (t43RLg G d K c0 W O a x actI scOf K_act) (toDepth ω) := by
  dsimp only
  set actI : Finset ι := univ.filter (fun i => R0 ≤ Rsc G d c0 W (x i))
  set scOf : ι → ℕ := fun i => SCTransport.scIdx d c0 (SCCutsPre.Vc G d W (x i))
  set K_act : Finset ℕ := actI.image scOf
  set depSpan : ↥K_act → Finset ℕ := fun k => Icc (2 ^ (k : ℕ) - 1) (3 * 2 ^ (k : ℕ))
  set Ω_D : Finset (↥K_act → ℕ) := Fintype.piFinset depSpan
  set toDepth : (↥K_act → ℕ) → ℕ → ℕ := fun ω k => if hk : k ∈ K_act then ω ⟨k, hk⟩ else 2 ^ k
  set C₂ : ℝ := 2 * (d : ℝ) * (mult : ℝ)
  have hC₂_nn : 0 ≤ C₂ := by positivity
  set R_lg := t43RLg G d K c0 W O a x actI scOf K_act
  have hK_act_R : ∀ k ∈ K_act, R0 ≤ 2 ^ k := by
    intro k hk
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hk
    exact (mem_filter.1 hi).2
  have hwt_nn : ∀ p : t43Idx V G K_act, 0 ≤ R_lg.wt p :=
    fun p => t43WtOf_nonneg G d K c0 W O a x actI scOf K_act p
  have hLgQ4 : SCLarge.LgQ4 G d Kth C₂ c0 (Bc c0 K) (SCCutsPre.cutCharge G d) W
      (SCTransport.setA G Pth) R_lg := by
    refine ⟨fun p => ⟨hwt_nn p, Or.inr p.2⟩, fun k a' => ?_⟩
    set S_filt := (univ : Finset (t43Idx V G K_act)).filter (fun p => R_lg.org p = a' ∧ R_lg.sc p = k)
    by_cases hsum0 : ∑ p ∈ S_filt, R_lg.wt p = 0
    · rw [hsum0]
      unfold SCTransport.q4Maj
      exact mul_nonneg hC₂_nn (mul_nonneg
        (mul_nonneg (inv_nonneg.2 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)) (by split_ifs <;> norm_num))
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => SCPos0.greenLen_nonneg G d _ _ _))
    · have hsum_pos : 0 < ∑ p ∈ S_filt, R_lg.wt p :=
        lt_of_le_of_ne (Finset.sum_nonneg fun p _ => hwt_nn p) (Ne.symm hsum0)
      have hex_p₀ : ∃ p₀ ∈ S_filt, 0 < R_lg.wt p₀ := by
        by_contra hall; push Not at hall
        have hle0 : ∑ p ∈ S_filt, R_lg.wt p ≤ 0 := Finset.sum_nonpos hall
        linarith only [hsum_pos, hle0]
      obtain ⟨p₀, hp₀, hp₀_pos⟩ := hex_p₀
      have hk_mem : k ∈ K_act := by
        have := (mem_filter.1 hp₀).2.2; exact this ▸ p₀.1.1.2
      obtain ⟨hR2, hRh0⟩ := hR_small (2 ^ k) (hK_act_R k hk_mem)
      obtain ⟨i₀, -, -, ℓ₀, hℓ₀, bIdx₀, hbIdx₀, s₀, hs₀, u₀, hu₀, hu₀_end, hz₀_k, hgood₀⟩ :=
        t43WtOf_pos_wit G d K c0 W O a x actI scOf K_act p₀ hp₀_pos
      have hsc_eq : (p₀.1.1 : ℕ) = k := (mem_filter.1 hp₀).2.2
      have horg_eq : p₀.1.2.1 = a' := (mem_filter.1 hp₀).2.1
      have hVc_a' : SCCutsPre.Vc G d W a' ≤ (d : ℝ) ^ (-((2 : ℝ) ^ k) / (10 * c0)) := by
        have hloc := goodPrefix_local_props G hd hdeg hCV1 hC_P7 hP4_ball hP6_cmp hP7_bd
          hlo hc0 hc0_half hc0_CV hc0_H (hset.row i₀) hV0_le_Vc hVc_nbr
          (hsc_eq ▸ hR2) (hsc_eq ▸ hRh0) hℓ₀ hK (mem_range.1 hbIdx₀) hs₀ hu₀ hgood₀
          (by rwa [← rtPre_getLastD_eq_vtx G hu₀, hu₀_end])
        have ha'_eq : vtx (x i₀) u₀ s₀ = a' := by rw [← rtPre_getLastD_eq_vtx G hu₀, hu₀_end, horg_eq]
        have hcast : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := Nat.cast_pow 2 k
        simpa only [ha'_eq, hsc_eq, hcast] using hloc.1
      set R := 2 ^ k
      set Tdum : Fin K → Fin (nbMax c0) → ℕ := fun _ _ => 2 * R
      have hbij : ∑ p ∈ S_filt, R_lg.wt p =
          ∑ z' ∈ G.neighborFinset a',
            ((R : ℝ)⁻¹) * ∑ i ∈ actI.filter (fun i => scOf i = k),
              ((lenParSet c0 K R).card : ℝ)⁻¹ * ∑ ℓ ∈ lenParSet c0 K R,
                ∑ bIdx ∈ range (nBat R (ℓ, Tdum)),
                  ∑ s ∈ Icc (batAt R (ℓ, Tdum) bIdx).start
                      ((batAt R (ℓ, Tdum) bIdx).start + (batAt R (ℓ, Tdum) bIdx).len),
                    ∑ _u ∈ (rtPre G (a i) (x i) s).filter (fun u =>
                        u.getLastD (x i) = a' ∧ z' ∈ kidsF G (prd (a i) u s) a' ∧
                        GoodPrefix G d c0 W O R ℓ bIdx (a i) (x i) u),
                      ((d : ℝ)⁻¹) ^ s := by
        refine Finset.sum_bij (fun p _ => p.1.2.2)
          (fun p hp => (G.mem_neighborFinset a' p.1.2.2).2 ((mem_filter.1 hp).2.1 ▸ p.2))
          (fun p₁ hp₁ p₂ hp₂ hz => by
            have h1 := (mem_filter.1 hp₁).2; have h2 := (mem_filter.1 hp₂).2
            apply Subtype.ext; apply Prod.ext
            · exact Subtype.ext (h1.2.trans h2.2.symm)
            · exact Prod.ext (h1.1.trans h2.1.symm) hz)
          (fun z' hz' => ⟨⟨(⟨k, hk_mem⟩, a', z'), (G.mem_neighborFinset a' z').1 hz'⟩,
            mem_filter.2 ⟨mem_univ _, rfl, rfl⟩, rfl⟩)
          (fun p hp => by
            have h1 := (mem_filter.1 hp).2
            have hp1 : p.1.2.1 = a' := h1.1
            have hp2 : (p.1.1 : ℕ) = k := h1.2
            show t43WtOf G d K c0 W O a x actI scOf K_act p = _
            simp only [t43WtOf, hp1, hp2, R, Tdum])
      have hstep1 : ∑ p ∈ S_filt, R_lg.wt p ≤
          ((R : ℝ)⁻¹) * (2 * (d : ℝ) * ∑ i ∈ actI.filter (fun i => scOf i = k),
            ∑ s ∈ range (Bc c0 K * R + 1), Walks.greenLen G d s (x i) a') := by
        rw [hbij]
        exact t43_q4_sum_bound G hd hdeg hc0 hc0_half hK hR2 W O a x
          (actI.filter (fun i => scOf i = k)) (fun i _ => (hset.row i).dart) a'
      have hmaps : ∀ i ∈ actI.filter (fun i => scOf i = k),
          x i ∈ SCTransport.retSet G d Kth c0 (SCCutsPre.cutCharge G d) W (SCTransport.setA G Pth) k := by
        intro i hi
        have hsc : scOf i = k := (mem_filter.1 hi).2
        unfold SCTransport.retSet SCTransport.srcSet
        rw [mem_sdiff, mem_filter]
        refine ⟨⟨hset.root_A i, hsc⟩, ?_⟩
        have hr := hret i
        have heq : 1 / (Rsc G d c0 W (x i) : ℝ) = (1 / 2 : ℝ) ^ k := by
          unfold Rsc
          change 1 / ((2 ^ scOf i : ℕ) : ℝ) = (1 / 2 : ℝ) ^ k
          rw [hsc, Nat.cast_pow, one_div_pow]; norm_num
        rwa [← heq]
      have hstep2 : ∑ i ∈ actI.filter (fun i => scOf i = k),
            ∑ s ∈ range (Bc c0 K * R + 1), Walks.greenLen G d s (x i) a' ≤
          (mult : ℝ) * ∑ v ∈ SCTransport.retSet G d Kth c0 (SCCutsPre.cutCharge G d) W
              (SCTransport.setA G Pth) k,
            ∑ s ∈ range (Bc c0 K * R + 1), Walks.greenLen G d s v a' := by
        rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
        refine Finset.sum_le_sum fun v _ => ?_
        have e : ∑ i ∈ (actI.filter (fun i => scOf i = k)).filter (fun i => x i = v),
              ∑ s ∈ range (Bc c0 K * R + 1), Walks.greenLen G d s (x i) a' =
            (((actI.filter (fun i => scOf i = k)).filter (fun i => x i = v)).card : ℝ) *
              ∑ s ∈ range (Bc c0 K * R + 1), Walks.greenLen G d s v a' := by
          rw [Finset.sum_congr rfl (fun i hi => by rw [(mem_filter.1 hi).2]),
            Finset.sum_const, nsmul_eq_mul]
        rw [e]
        refine mul_le_mul_of_nonneg_right ?_
          (Finset.sum_nonneg fun _ _ => SCPos0.greenLen_nonneg G d _ _ _)
        have hsub : (actI.filter (fun i => scOf i = k)).filter (fun i => x i = v) ⊆
            univ.filter (fun i => x i = v) := fun i hi => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hi).2⟩
        exact_mod_cast (Finset.card_le_card hsub).trans (hset.mult_le v)
      unfold SCTransport.q4Maj
      have hVc_eq : SCTransport.Vfun G d (SCCutsPre.cutCharge G d) W a' = SCCutsPre.Vc G d W a' := rfl
      rw [hVc_eq, if_pos hVc_a', mul_one]
      have hRcast : ((R : ℝ)⁻¹) = ((2 : ℝ) ^ k)⁻¹ := by simp [R]
      calc ∑ p ∈ S_filt, R_lg.wt p
          ≤ ((R : ℝ)⁻¹) * (2 * (d : ℝ) * ∑ i ∈ actI.filter (fun i => scOf i = k),
              ∑ s ∈ range (Bc c0 K * R + 1), Walks.greenLen G d s (x i) a') := hstep1
        _ ≤ ((R : ℝ)⁻¹) * (2 * (d : ℝ) * ((mult : ℝ) *
              ∑ v ∈ SCTransport.retSet G d Kth c0 (SCCutsPre.cutCharge G d) W
                (SCTransport.setA G Pth) k,
              ∑ s ∈ range (Bc c0 K * R + 1), Walks.greenLen G d s v a')) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep2 (by positivity)) (by positivity)
        _ = C₂ * (((2 : ℝ) ^ k)⁻¹ * ∑ v ∈ SCTransport.retSet G d Kth c0 (SCCutsPre.cutCharge G d) W
              (SCTransport.setA G Pth) k,
              ∑ s ∈ range (Bc c0 K * 2 ^ k + 1), Walks.greenLen G d s v a') := by
            rw [hRcast]; simp only [C₂, R]; ring
  have hLgOverlap : SCLarge.LgOverlap G 0 Nov R_lg := by
    intro y
    refine hOv y _ fun k hk => ?_
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hk
    obtain ⟨hp_pos, hnear⟩ := (mem_filter.1 hp).2
    refine ⟨R_lg.org p, ?_, ?_⟩
    · obtain ⟨w, hw⟩ := hnear
      refine ⟨w.reverse.append (SimpleGraph.Walk.cons p.2.symm SimpleGraph.Walk.nil), ?_⟩
      rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
      change w.length + 1 ≤ 3 * 2 ^ R_lg.sc p + 1
      omega
    · have hq4 := hLgQ4.2 (R_lg.sc p) (R_lg.org p)
      have hsingle : R_lg.wt p ≤
          ∑ q ∈ univ.filter (fun q => R_lg.org q = R_lg.org p ∧ R_lg.sc q = R_lg.sc p), R_lg.wt q :=
        Finset.single_le_sum (fun q _ => hwt_nn q) (mem_filter.2 ⟨mem_univ p, rfl, rfl⟩)
      have hle_ret : 0 < C₂ * SCTransport.q4Maj G d c0 (Bc c0 K) (SCCutsPre.cutCharge G d) W
          (SCTransport.retSet G d Kth c0 (SCCutsPre.cutCharge G d) W (SCTransport.setA G Pth) (R_lg.sc p))
          (R_lg.sc p) (R_lg.org p) := lt_of_lt_of_le hp_pos (hsingle.trans hq4)
      have hret_pos := pos_of_mul_pos_right hle_ret hC₂_nn
      refine lt_of_lt_of_le hret_pos ?_
      unfold SCTransport.q4Maj
      refine mul_le_mul_of_nonneg_left ?_
        (mul_nonneg (inv_nonneg.2 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)) (by split_ifs <;> norm_num))
      exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
        fun _ _ _ => Finset.sum_nonneg fun _ _ => SCPos0.greenLen_nonneg G d _ _ _
  have hLgMult : SCLarge.LgMult 1 R_lg := by
    intro k a' z'
    have hsub : (univ : Finset (t43Idx V G K_act)).filter
        (fun p => R_lg.sc p = k ∧ R_lg.tl p = a' ∧ R_lg.hd p = z' ∧ 0 < R_lg.wt p) ⊆
        if h : k ∈ K_act ∧ G.Adj a' z' then {⟨(⟨k, h.1⟩, a', z'), h.2⟩} else ∅ := by
      intro p hp
      obtain ⟨rfl, rfl, rfl, -⟩ := (mem_filter.1 hp).2
      have h : R_lg.sc p ∈ K_act ∧ G.Adj (R_lg.tl p) (R_lg.hd p) := ⟨p.1.1.2, p.2⟩
      rw [dif_pos h, mem_singleton]
      exact Subtype.ext rfl
    refine (Finset.card_le_card hsub).trans ?_
    split_ifs <;> simp
  intro ω hω
  have hω_mem := Fintype.mem_piFinset.1 hω
  refine ⟨hLgQ4, ?_, ?_, hLgOverlap, hLgMult⟩
  · intro p hp_pos
    obtain ⟨i, -, -, ℓ, hℓ, bIdx, hbIdx, s, hs, u, hu, hu_end, hz_k, hgood⟩ :=
      t43WtOf_pos_wit G d K c0 W O a x actI scOf K_act p hp_pos
    obtain ⟨hR2, hRh0⟩ := hR_small (2 ^ (p.1.1 : ℕ)) (hK_act_R _ p.1.1.2)
    have hloc := goodPrefix_local_props G hd hdeg hCV1 hC_P7 hP4_ball hP6_cmp hP7_bd
      hlo hc0 hc0_half hc0_CV hc0_H (hset.row i) hV0_le_Vc hVc_nbr hR2 hRh0 hℓ hK
      (mem_range.1 hbIdx) hs hu hgood (by rwa [← rtPre_getLastD_eq_vtx G hu, hu_end])
    have hdep_Icc := mem_Icc.1 (hω_mem p.1.1)
    have htoD : (fun k => if hk : k ∈ K_act then ω ⟨k, hk⟩ else 2 ^ k) (R_lg.sc p) = ω p.1.1 := by
      simp [R_lg, t43RLg, p.1.1.2]
    rw [htoD]
    dsimp only [R_lg, t43RLg]
    exact ⟨p.2, by omega, by omega, by omega, hloc.2.2.1⟩
  · intro p hp_pos
    obtain ⟨i, -, -, ℓ, hℓ, bIdx, hbIdx, s, hs, u, hu, hu_end, hz_k, hgood⟩ :=
      t43WtOf_pos_wit G d K c0 W O a x actI scOf K_act p hp_pos
    obtain ⟨hR2, hRh0⟩ := hR_small (2 ^ (p.1.1 : ℕ)) (hK_act_R _ p.1.1.2)
    have hloc := goodPrefix_local_props G hd hdeg hCV1 hC_P7 hP4_ball hP6_cmp hP7_bd
      hlo hc0 hc0_half hc0_CV hc0_H (hset.row i) hV0_le_Vc hVc_nbr hR2 hRh0 hℓ hK
      (mem_range.1 hbIdx) hs hu hgood (by rwa [← rtPre_getLastD_eq_vtx G hu, hu_end])
    have hdep_Icc := mem_Icc.1 (hω_mem p.1.1)
    have htoD : (fun k => if hk : k ∈ K_act then ω ⟨k, hk⟩ else 2 ^ k) (R_lg.sc p) = ω p.1.1 := by
      simp [R_lg, t43RLg, p.1.1.2]
    have ha'_eq : vtx (x i) u s = R_lg.tl p := (rtPre_getLastD_eq_vtx G hu).symm.trans hu_end
    rw [htoD]
    have hcast : ((2 ^ (p.1.1 : ℕ) : ℕ) : ℝ) = (2 : ℝ) ^ (p.1.1 : ℕ) := Nat.cast_pow 2 _
    refine ⟨ha'_eq ▸ hloc.2.2.2.1 (ω p.1.1) (by omega), ?_⟩
    simpa only [ha'_eq, hcast, R_lg, t43RLg] using hloc.2.2.2.2

open Classical in
/-- Pointwise upper bound on the `T43` squared average sum by `D_det + avg_{ω ∈ Ω_D} (c_L1 * lgExc)`. -/
lemma t43_pt_bound {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {d K R0 Cj mult h0_P4 : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (hK : 2 ≤ K)
    {lamLo Kth Cb c0 η η_L1 C_P7 C_sand C_10 C_SV c_L1 : ℝ}
    (hlo : 0 < lamLo) (hc0 : 0 < c0) (hc0_half : c0 ≤ 1 / 2) (hc0_H : 60 ≤ Hc c0)
    (hC_P7 : 0 ≤ C_P7) (hC_sand : 0 ≤ C_sand) (hC_10 : 0 ≤ C_10) (hC_SV : 0 ≤ C_SV)
    (hc_L1 : 0 < c_L1)
    (hP4_ball : ∀ (y : V) (h : ℕ), h0_P4 ≤ h → SCCutsPre.V0c G d y ≤ ((d : ℝ)⁻¹) ^ h →
      SCCutsPre.FullBall G d y (h / 5))
    (hP7_bd : ∀ (lam : V → ℝ) (O : Finset V),
      (∀ v, 0 ≤ lam v ∧ lam v ≤ lamc d) → (∀ v, v ∉ O → lam v = lamc d) →
      ∀ (a z : V) (J : ℕ), G.Adj a z → lam z = lamc d → 1 ≤ J →
        |SCClock.hcOcc G lam (univ.erase a) z - (d : ℝ)⁻¹| ≤
          C_P7 * (1 / Real.sqrt J + Real.sqrt (SCCutsPre.bPlus G d O a z (J + 4))))
    (hSand : ∀ (p v : V) (R : ℕ), G.Adj p v → 1 ≤ R →
      SCCutsPre.FullBall G d v (R + 2) → ∀ σ : V → Bool,
        |SCLarge.fwdOcc G d σ R p v - (d : ℝ)⁻¹| ≤ C_sand / Real.sqrt R)
    {Pth : List V} {lam : V → ℝ} {O : Finset V} {W : V → ℝ}
    {ι : Type} [Fintype ι] [DecidableEq ι] {a x : ι → V}
    (hset : BatSet G d lamLo Cb lam O W (SCTransport.setA G Pth) mult a x)
    (hV0_le_Vc : ∀ y, SCCutsPre.V0c G d y ≤ SCCutsPre.Vc G d W y)
    (hVc_pos : ∀ y, 0 < SCCutsPre.Vc G d W y)
    (hVc_le1 : ∀ y, SCCutsPre.Vc G d W y ≤ 1)
    (hSVb : ∑ i, SCCutsPre.Vc G d W (x i) ≤ C_SV * (zBat G d Kth c0 Cj Pth + ∑ z, W z))
    (hJ10_K : ∀ i : ι, ∀ σ : V → Bool, 0 < SCProb.hcMu G lam σ →
      avgPar c0 K (Rsc G d c0 W (x i)) (fun θ =>
        ∑ u ∈ rtPre G (a i) (x i) (totLen θ), ((d : ℝ)⁻¹) ^ (totLen θ) *
          (if okBef G d c0 W O (Rsc G d c0 W (x i)) θ (a i) (x i) u (nBat (Rsc G d c0 W (x i)) θ) then
            Jm G d lam (Rsc G d c0 W (x i)) θ (a i) (x i) u K σ ^ 2 else 0)) ≤
      C_10 * (((Rsc G d c0 W (x i) : ℝ) *
          (Real.exp (-(η * (Rsc G d c0 W (x i) : ℝ))) / (1 - (d : ℝ)⁻¹))) ^ (2 * (K - 1)) +
        avgPar c0 K (Rsc G d c0 W (x i)) (fun θ =>
          ∑ bIdx ∈ range (nBat (Rsc G d c0 W (x i)) θ),
            ∑ u ∈ rtPre G (a i) (x i) ((batAt (Rsc G d c0 W (x i)) θ bIdx).start +
                (batAt (Rsc G d c0 W (x i)) θ bIdx).len),
              ((d : ℝ)⁻¹) ^ ((batAt (Rsc G d c0 W (x i)) θ bIdx).start +
                (batAt (Rsc G d c0 W (x i)) θ bIdx).len) *
              (if liveAt G d c0 W O (Rsc G d c0 W (x i)) θ (a i) (x i) u bIdx then
                ∑ s ∈ Icc (batAt (Rsc G d c0 W (x i)) θ bIdx).start
                    ((batAt (Rsc G d c0 W (x i)) θ bIdx).start +
                      (batAt (Rsc G d c0 W (x i)) θ bIdx).len),
                  cStep d G (Real.exp (-(η * (Rsc G d c0 W (x i) : ℝ))) / (1 - (d : ℝ)⁻¹))
                    (Rsc G d c0 W (x i)) θ (a i) (x i) u s σ
              else 0))))
    (hR_facts : ∀ R : ℕ, R0 ≤ R →
      2 ≤ R ∧ h0_P4 ≤ ⌊Hc c0 * (R : ℝ)⌋₊ ∧
      2 * (d : ℝ) * (2 : ℝ) ^ d ≤ Real.exp ((η_L1 - η) * (R : ℝ)) ∧
      ((R : ℝ) * (Real.exp (-(η * (R : ℝ))) / (1 - (d : ℝ)⁻¹))) ^ (2 * (K - 1)) ≤
        (d : ℝ) ^ (-(2 * (R : ℝ)) / c0)) :
    let actI : Finset ι := univ.filter (fun i => R0 ≤ Rsc G d c0 W (x i))
    let scOf : ι → ℕ := fun i => SCTransport.scIdx d c0 (SCCutsPre.Vc G d W (x i))
    let K_act : Finset ℕ := actI.image scOf
    let depSpan : ↥K_act → Finset ℕ := fun k => Icc (2 ^ (k : ℕ) - 1) (3 * 2 ^ (k : ℕ))
    let Ω_D : Finset (↥K_act → ℕ) := Fintype.piFinset depSpan
    let toDepth : (↥K_act → ℕ) → ℕ → ℕ := fun ω k => if hk : k ∈ K_act then ω ⟨k, hk⟩ else 2 ^ k
    let C_term : ℝ := (2 * C_P7 + C_sand) ^ 2 * C_10
    let C_cb : ℝ := (1 + (d : ℝ) * (2 : ℝ) ^ (2 * d + 2)) * ((1 - (d : ℝ)⁻¹)⁻¹) ^ 2
    let c : ℝ := c_L1 / (2 * C_term * C_cb + 1)
    let Z : ℝ := zBat G d Kth c0 Cj Pth + ∑ z, W z
    ∀ σ : V → Bool, 0 < SCProb.hcMu G lam σ →
      c * ∑ i, (if R0 ≤ Rsc G d c0 W (x i) then
          avgPar c0 K (Rsc G d c0 W (x i)) (fun θ =>
            termFin G d lam c0 W O (Rsc G d c0 W (x i)) θ (a i) (x i) σ) else 0) ^ 2 ≤
        c * C_term * C_SV * Z +
          ((Ω_D.card : ℝ)⁻¹) * ∑ ω ∈ Ω_D,
            c_L1 * SCLarge.lgExc G d η_L1 (t43RLg G d K c0 W O a x actI scOf K_act) (toDepth ω) σ := by
  dsimp only
  set actI : Finset ι := univ.filter (fun i => R0 ≤ Rsc G d c0 W (x i))
  set scOf : ι → ℕ := fun i => SCTransport.scIdx d c0 (SCCutsPre.Vc G d W (x i))
  set K_act : Finset ℕ := actI.image scOf
  set depSpan : ↥K_act → Finset ℕ := fun k => Icc (2 ^ (k : ℕ) - 1) (3 * 2 ^ (k : ℕ))
  set Ω_D : Finset (↥K_act → ℕ) := Fintype.piFinset depSpan
  set toDepth : (↥K_act → ℕ) → ℕ → ℕ := fun ω k => if hk : k ∈ K_act then ω ⟨k, hk⟩ else 2 ^ k
  set C_fin : ℝ := 2 * C_P7 + C_sand
  set C_term : ℝ := C_fin ^ 2 * C_10
  set C_cb : ℝ := (1 + (d : ℝ) * (2 : ℝ) ^ (2 * d + 2)) * ((1 - (d : ℝ)⁻¹)⁻¹) ^ 2
  set M_mult : ℝ := 2 * C_term * C_cb + 1
  have hM_pos : 0 < M_mult := by positivity
  set c : ℝ := c_L1 / M_mult
  have hc_pos : 0 < c := div_pos hc_L1 hM_pos
  set Z : ℝ := zBat G d Kth c0 Cj Pth + ∑ z, W z
  set R_lg := t43RLg G d K c0 W O a x actI scOf K_act
  intro σ hσ
  have hsplit_i : ∑ i, (if R0 ≤ Rsc G d c0 W (x i) then
        avgPar c0 K (Rsc G d c0 W (x i)) (fun θ =>
          termFin G d lam c0 W O (Rsc G d c0 W (x i)) θ (a i) (x i) σ) else 0) ^ 2 =
      ∑ i ∈ actI, (avgPar c0 K (Rsc G d c0 W (x i)) (fun θ =>
        termFin G d lam c0 W O (Rsc G d c0 W (x i)) θ (a i) (x i) σ)) ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  rw [hsplit_i]
  have hi_bd : ∀ i ∈ actI,
      (avgPar c0 K (Rsc G d c0 W (x i)) (fun θ =>
        termFin G d lam c0 W O (Rsc G d c0 W (x i)) θ (a i) (x i) σ)) ^ 2 ≤
      C_term * SCCutsPre.Vc G d W (x i) +
      C_term * ((Rsc G d c0 W (x i) : ℝ)⁻¹ *
        avgPar c0 K (Rsc G d c0 W (x i)) (fun θ =>
          ∑ bIdx ∈ range (nBat (Rsc G d c0 W (x i)) θ),
            ∑ u ∈ rtPre G (a i) (x i) ((batAt (Rsc G d c0 W (x i)) θ bIdx).start +
                (batAt (Rsc G d c0 W (x i)) θ bIdx).len),
              ((d : ℝ)⁻¹) ^ ((batAt (Rsc G d c0 W (x i)) θ bIdx).start +
                (batAt (Rsc G d c0 W (x i)) θ bIdx).len) *
              (if liveAt G d c0 W O (Rsc G d c0 W (x i)) θ (a i) (x i) u bIdx then
                ∑ s ∈ Icc (batAt (Rsc G d c0 W (x i)) θ bIdx).start
                    ((batAt (Rsc G d c0 W (x i)) θ bIdx).start +
                      (batAt (Rsc G d c0 W (x i)) θ bIdx).len),
                  cStep d G (Real.exp (-(η * (Rsc G d c0 W (x i) : ℝ))) / (1 - (d : ℝ)⁻¹))
                    (Rsc G d c0 W (x i)) θ (a i) (x i) u s σ
              else 0))) := by
    intro i hi
    set R := Rsc G d c0 W (x i)
    have hR0i : R0 ≤ R := (mem_filter.1 hi).2
    obtain ⟨hR2, hRh0, -, hRpow⟩ := hR_facts R hR0i
    have htf := termFin_avg_sq_le G hd hdeg hC_P7 hC_sand hP4_ball hP7_bd hSand
      hlo hc0 hc0_half hc0_H (hset.row i) hV0_le_Vc hK hR2 hRh0 hσ
    have hj10 := hJ10_K i σ hσ
    have hscale := (SCTransport.scale_bounds hd hc0 (hVc_pos (x i)) (hVc_le1 (x i))).1
    have hRcast : ((R : ℕ) : ℝ) = (2 : ℝ) ^ scOf i := by
      simp only [R, Rsc, scOf]; exact Nat.cast_pow 2 _
    have hRpow_V : ((R : ℝ) * (Real.exp (-(η * (R : ℝ))) / (1 - (d : ℝ)⁻¹))) ^ (2 * (K - 1)) ≤
        SCCutsPre.Vc G d W (x i) := by
      refine hRpow.trans ?_
      have : -(2 * (R : ℝ)) / c0 = -(2 * (2 : ℝ) ^ scOf i) / c0 := by rw [hRcast]
      rw [this]; exact hscale.le
    have hRinv_le1 : (R : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ R))
    set S_step : ℝ := avgPar c0 K R (fun θ =>
      ∑ bIdx ∈ range (nBat R θ),
        ∑ u ∈ rtPre G (a i) (x i) ((batAt R θ bIdx).start + (batAt R θ bIdx).len),
          ((d : ℝ)⁻¹) ^ ((batAt R θ bIdx).start + (batAt R θ bIdx).len) *
          (if liveAt G d c0 W O R θ (a i) (x i) u bIdx then
            ∑ s ∈ Icc (batAt R θ bIdx).start ((batAt R θ bIdx).start + (batAt R θ bIdx).len),
              cStep d G (Real.exp (-(η * (R : ℝ))) / (1 - (d : ℝ)⁻¹)) R θ (a i) (x i) u s σ
          else 0))
    calc (avgPar c0 K R (fun θ => termFin G d lam c0 W O R θ (a i) (x i) σ)) ^ 2
        ≤ (C_fin ^ 2 / (R : ℝ)) * (C_10 * (((R : ℝ) * (Real.exp (-(η * (R : ℝ))) /
            (1 - (d : ℝ)⁻¹))) ^ (2 * (K - 1)) + S_step)) :=
          htf.trans (mul_le_mul_of_nonneg_left hj10 (by positivity))
      _ = C_term * ((R : ℝ)⁻¹ * ((R : ℝ) * (Real.exp (-(η * (R : ℝ))) /
            (1 - (d : ℝ)⁻¹))) ^ (2 * (K - 1))) + C_term * ((R : ℝ)⁻¹ * S_step) := by
          simp only [C_term]; ring
      _ ≤ C_term * SCCutsPre.Vc G d W (x i) + C_term * ((R : ℝ)⁻¹ * S_step) := by
          refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) le_rfl
          calc (R : ℝ)⁻¹ * ((R : ℝ) * (Real.exp (-(η * (R : ℝ))) / (1 - (d : ℝ)⁻¹))) ^ (2 * (K - 1))
              ≤ 1 * SCCutsPre.Vc G d W (x i) :=
                mul_le_mul hRinv_le1 hRpow_V (Even.pow_nonneg ⟨K - 1, by omega⟩ _) zero_le_one
            _ = SCCutsPre.Vc G d W (x i) := one_mul _
  have hsec_bd : ∑ i ∈ actI, (Rsc G d c0 W (x i) : ℝ)⁻¹ *
        avgPar c0 K (Rsc G d c0 W (x i)) (fun θ =>
          ∑ bIdx ∈ range (nBat (Rsc G d c0 W (x i)) θ),
            ∑ u ∈ rtPre G (a i) (x i) ((batAt (Rsc G d c0 W (x i)) θ bIdx).start +
                (batAt (Rsc G d c0 W (x i)) θ bIdx).len),
              ((d : ℝ)⁻¹) ^ ((batAt (Rsc G d c0 W (x i)) θ bIdx).start +
                (batAt (Rsc G d c0 W (x i)) θ bIdx).len) *
              (if liveAt G d c0 W O (Rsc G d c0 W (x i)) θ (a i) (x i) u bIdx then
                ∑ s ∈ Icc (batAt (Rsc G d c0 W (x i)) θ bIdx).start
                    ((batAt (Rsc G d c0 W (x i)) θ bIdx).start +
                      (batAt (Rsc G d c0 W (x i)) θ bIdx).len),
                  cStep d G (Real.exp (-(η * (Rsc G d c0 W (x i) : ℝ))) / (1 - (d : ℝ)⁻¹))
                    (Rsc G d c0 W (x i)) θ (a i) (x i) u s σ
              else 0)) ≤
      2 * C_cb * (((Ω_D.card : ℝ)⁻¹) * ∑ ω ∈ Ω_D, SCLarge.lgExc G d η_L1 R_lg (toDepth ω) σ) := by
    set F_i : (↥K_act → ℕ) → ι → ℝ := fun ω i =>
      let k := scOf i
      let R := 2 ^ k
      let Tdum : Fin K → Fin (nbMax c0) → ℕ := fun _ _ => 2 * R
      (R : ℝ)⁻¹ * ((lenParSet c0 K R).card : ℝ)⁻¹ * ∑ ℓ ∈ lenParSet c0 K R,
        ∑ bIdx ∈ range (nBat R (ℓ, Tdum)),
          ∑ s ∈ Icc (batAt R (ℓ, Tdum) bIdx).start
              ((batAt R (ℓ, Tdum) bIdx).start + (batAt R (ℓ, Tdum) bIdx).len),
            ∑ u ∈ rtPre G (a i) (x i) s, ((d : ℝ)⁻¹) ^ s *
              (if GoodPrefix G d c0 W O R ℓ bIdx (a i) (x i) u then
                ∑ w ∈ kidsF G (prd (a i) u s) (vtx (x i) u s),
                  SCLarge.fwdF G d σ (toDepth ω k) (vtx (x i) u s) w ^ 2 *
                    (if Real.exp (-(η_L1 * (R : ℝ))) ≤
                        |SCLarge.fwdF G d σ (toDepth ω k) (vtx (x i) u s) w| then 1 else 0)
              else 0)
    have hterm_i : ∀ i ∈ actI,
        (Rsc G d c0 W (x i) : ℝ)⁻¹ * avgPar c0 K (Rsc G d c0 W (x i)) (fun θ =>
          ∑ bIdx ∈ range (nBat (Rsc G d c0 W (x i)) θ),
            ∑ u ∈ rtPre G (a i) (x i) ((batAt (Rsc G d c0 W (x i)) θ bIdx).start +
                (batAt (Rsc G d c0 W (x i)) θ bIdx).len),
              ((d : ℝ)⁻¹) ^ ((batAt (Rsc G d c0 W (x i)) θ bIdx).start +
                (batAt (Rsc G d c0 W (x i)) θ bIdx).len) *
              (if liveAt G d c0 W O (Rsc G d c0 W (x i)) θ (a i) (x i) u bIdx then
                ∑ s ∈ Icc (batAt (Rsc G d c0 W (x i)) θ bIdx).start
                    ((batAt (Rsc G d c0 W (x i)) θ bIdx).start +
                      (batAt (Rsc G d c0 W (x i)) θ bIdx).len),
                  cStep d G (Real.exp (-(η * (Rsc G d c0 W (x i) : ℝ))) / (1 - (d : ℝ)⁻¹))
                    (Rsc G d c0 W (x i)) θ (a i) (x i) u s σ
              else 0)) ≤
        2 * C_cb * (((Ω_D.card : ℝ)⁻¹) * ∑ ω ∈ Ω_D, F_i ω i) := by
      intro i hi
      set k := scOf i
      have hk_mem : k ∈ K_act := mem_image.2 ⟨i, hi, rfl⟩
      set R := 2 ^ k
      obtain ⟨hR2, -, hRgap, -⟩ := hR_facts R (mem_filter.1 hi).2
      change (R : ℝ)⁻¹ * avgPar c0 K R _ ≤ 2 * C_cb * (((Ω_D.card : ℝ)⁻¹) * ∑ ω ∈ Ω_D, _)
      rw [avgPar_eq_iter]
      have hfor_ℓ := fun ℓ (hℓ : ℓ ∈ lenParSet c0 K R) =>
        t43_avg_depth_bound G hd hdeg hc0 hc0_half hK W O (a i) (x i) (hset.row i).dart
          K_act k hk_mem hR2 hRgap σ hℓ
      calc (R : ℝ)⁻¹ * (((lenParSet c0 K R).card : ℝ)⁻¹ * ∑ ℓ ∈ lenParSet c0 K R, _)
          ≤ (R : ℝ)⁻¹ * (((lenParSet c0 K R).card : ℝ)⁻¹ * ∑ ℓ ∈ lenParSet c0 K R,
              (2 * C_cb * (((Ω_D.card : ℝ)⁻¹) * ∑ ω ∈ Ω_D, _))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum hfor_ℓ) (by positivity)) (by positivity)
        _ = 2 * C_cb * (((Ω_D.card : ℝ)⁻¹) * ∑ ω ∈ Ω_D,
              (R : ℝ)⁻¹ * ((lenParSet c0 K R).card : ℝ)⁻¹ * ∑ ℓ ∈ lenParSet c0 K R, _) := by
            simp_rw [← Finset.mul_sum]
            rw [Finset.sum_comm]
            ring
    calc ∑ i ∈ actI, _
        ≤ ∑ i ∈ actI, (2 * C_cb * (((Ω_D.card : ℝ)⁻¹) * ∑ ω ∈ Ω_D, F_i ω i)) :=
          Finset.sum_le_sum hterm_i
      _ = 2 * C_cb * (((Ω_D.card : ℝ)⁻¹) * ∑ ω ∈ Ω_D, ∑ i ∈ actI, F_i ω i) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
      _ = 2 * C_cb * (((Ω_D.card : ℝ)⁻¹) * ∑ ω ∈ Ω_D,
            SCLarge.lgExc G d η_L1 R_lg (toDepth ω) σ) := by
          congr 2; refine Finset.sum_congr rfl fun ω _ => ?_
          unfold SCLarge.lgExc SCLarge.excInd SCLarge.LgRows.F
          have hfib_k : ∑ i ∈ actI, F_i ω i =
              ∑ k ∈ K_act, ∑ i ∈ actI.filter (fun i => scOf i = k), F_i ω i :=
            (Finset.sum_fiberwise_of_maps_to (fun i hi => mem_image.2 ⟨i, hi, rfl⟩) _).symm
          rw [hfib_k]
          have hrhs_fib : ∑ p : t43Idx V G K_act, R_lg.wt p *
                SCLarge.fwdF G d σ (toDepth ω (R_lg.sc p)) (R_lg.tl p) (R_lg.hd p) ^ 2 *
                (if Real.exp (-(η_L1 * (2 : ℝ) ^ R_lg.sc p)) ≤
                    |SCLarge.fwdF G d σ (toDepth ω (R_lg.sc p)) (R_lg.tl p) (R_lg.hd p)| then 1 else 0) =
              ∑ k ∈ K_act, ∑ i ∈ actI.filter (fun i => scOf i = k),
                ((2 ^ k : ℕ) : ℝ)⁻¹ * ((lenParSet c0 K (2 ^ k)).card : ℝ)⁻¹ *
                  ∑ ℓ ∈ lenParSet c0 K (2 ^ k),
                    ∑ bIdx ∈ range (nBat (2 ^ k) (ℓ, (fun _ _ => 2 * 2 ^ k : Fin K → Fin (nbMax c0) → ℕ))),
                      ∑ s ∈ Icc (batAt (2 ^ k) (ℓ, (fun _ _ => 2 * 2 ^ k : Fin K → Fin (nbMax c0) → ℕ)) bIdx).start
                          ((batAt (2 ^ k) (ℓ, (fun _ _ => 2 * 2 ^ k : Fin K → Fin (nbMax c0) → ℕ)) bIdx).start +
                            (batAt (2 ^ k) (ℓ, (fun _ _ => 2 * 2 ^ k : Fin K → Fin (nbMax c0) → ℕ)) bIdx).len),
                        ∑ u ∈ rtPre G (a i) (x i) s, ((d : ℝ)⁻¹) ^ s *
                          (if GoodPrefix G d c0 W O (2 ^ k) ℓ bIdx (a i) (x i) u then
                            ∑ w ∈ kidsF G (prd (a i) u s) (vtx (x i) u s),
                              SCLarge.fwdF G d σ (toDepth ω k) (vtx (x i) u s) w ^ 2 *
                                (if Real.exp (-(η_L1 * ((2 ^ k : ℕ) : ℝ))) ≤
                                    |SCLarge.fwdF G d σ (toDepth ω k) (vtx (x i) u s) w| then 1 else 0)
                          else 0) := by
            let e : t43Idx V G K_act ≃ Σ (k : ↥K_act) (a' : V), ↥(G.neighborFinset a') :=
              { toFun := fun p => ⟨p.1.1, p.1.2.1, ⟨p.1.2.2, (G.mem_neighborFinset _ _).2 p.2⟩⟩
                invFun := fun q => ⟨(q.1, q.2.1, q.2.2.1), (G.mem_neighborFinset _ _).1 q.2.2.2⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
            rw [Fintype.sum_equiv e _ (fun q =>
              let k := (q.1 : ℕ)
              let R := 2 ^ k
              let a' := q.2.1
              let z' := q.2.2.1
              let Tdum : Fin K → Fin (nbMax c0) → ℕ := fun _ _ => 2 * R
              (((R : ℝ)⁻¹) * ∑ i ∈ actI.filter (fun i => scOf i = k),
                ((lenParSet c0 K R).card : ℝ)⁻¹ * ∑ ℓ ∈ lenParSet c0 K R,
                  ∑ bIdx ∈ range (nBat R (ℓ, Tdum)),
                    ∑ s ∈ Icc (batAt R (ℓ, Tdum) bIdx).start
                        ((batAt R (ℓ, Tdum) bIdx).start + (batAt R (ℓ, Tdum) bIdx).len),
                      ∑ _u ∈ (rtPre G (a i) (x i) s).filter (fun u =>
                          u.getLastD (x i) = a' ∧ z' ∈ kidsF G (prd (a i) u s) a' ∧
                          GoodPrefix G d c0 W O R ℓ bIdx (a i) (x i) u), ((d : ℝ)⁻¹) ^ s) *
                (SCLarge.fwdF G d σ (toDepth ω k) a' z' ^ 2 *
                  (if Real.exp (-(η_L1 * (R : ℝ))) ≤
                      |SCLarge.fwdF G d σ (toDepth ω k) a' z'| then 1 else 0)))
              (fun p => by simp only [e, R_lg, t43RLg, t43WtOf, Nat.cast_pow, Nat.cast_ofNat, mul_assoc]; rfl)]
            rw [Fintype.sum_sigma]; dsimp only
            rw [← Finset.sum_coe_sort K_act]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Fintype.sum_sigma]; dsimp only
            set R := 2 ^ (k : ℕ)
            set F_az : V → V → ℝ := fun a' z' =>
              SCLarge.fwdF G d σ (toDepth ω k.1) a' z' ^ 2 *
                (if Real.exp (-(η_L1 * (R : ℝ))) ≤ |SCLarge.fwdF G d σ (toDepth ω k.1) a' z'| then 1 else 0)
            rw [← Finset.mul_sum]
            trans ∑ a' : V, ∑ z' ∈ G.neighborFinset a',
              (((R : ℝ)⁻¹) * ∑ i ∈ actI.filter (fun i => scOf i = k.1),
                ((lenParSet c0 K R).card : ℝ)⁻¹ * ∑ ℓ ∈ lenParSet c0 K R,
                  ∑ bIdx ∈ range (nBat R (ℓ, (fun _ _ => 2 * R : Fin K → Fin (nbMax c0) → ℕ))),
                    ∑ s ∈ Icc (batAt R (ℓ, (fun _ _ => 2 * R : Fin K → Fin (nbMax c0) → ℕ)) bIdx).start
                        ((batAt R (ℓ, (fun _ _ => 2 * R : Fin K → Fin (nbMax c0) → ℕ)) bIdx).start +
                          (batAt R (ℓ, (fun _ _ => 2 * R : Fin K → Fin (nbMax c0) → ℕ)) bIdx).len),
                      ∑ _u ∈ (rtPre G (a i) (x i) s).filter (fun u =>
                          u.getLastD (x i) = a' ∧ z' ∈ kidsF G (prd (a i) u s) a' ∧
                          GoodPrefix G d c0 W O R ℓ bIdx (a i) (x i) u), ((d : ℝ)⁻¹) ^ s) * F_az a' z'
            · refine Finset.sum_congr rfl fun a' _ => ?_
              rw [← Finset.sum_coe_sort (G.neighborFinset a')]
            · exact t43_reindex_k G d K R c0 W O a x (actI.filter (fun i => scOf i = k.1)) F_az
          rw [hrhs_fib]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i hi => ?_
          have hsc : scOf i = k := (mem_filter.1 hi).2
          simp only [F_i, hsc]
  have hsum_V_act : ∑ i ∈ actI, SCCutsPre.Vc G d W (x i) ≤ C_SV * Z := by
    have hsub : ∑ i ∈ actI, SCCutsPre.Vc G d W (x i) ≤ ∑ i, SCCutsPre.Vc G d W (x i) :=
      Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _)
        fun i _ _ => Vc_nonneg' G d hd hdeg hset.W_nn (x i)
    exact hsub.trans hSVb
  have htotal : ∑ i ∈ actI, (avgPar c0 K (Rsc G d c0 W (x i)) (fun θ =>
        termFin G d lam c0 W O (Rsc G d c0 W (x i)) θ (a i) (x i) σ)) ^ 2 ≤
      C_term * (C_SV * Z) +
      (2 * C_term * C_cb) * (((Ω_D.card : ℝ)⁻¹) * ∑ ω ∈ Ω_D, SCLarge.lgExc G d η_L1 R_lg (toDepth ω) σ) := by
    calc ∑ i ∈ actI, _
        ≤ ∑ i ∈ actI, (C_term * SCCutsPre.Vc G d W (x i) + C_term * _) :=
          Finset.sum_le_sum hi_bd
      _ = C_term * ∑ i ∈ actI, SCCutsPre.Vc G d W (x i) + C_term * ∑ i ∈ actI, _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ C_term * (C_SV * Z) +
          C_term * (2 * C_cb * (((Ω_D.card : ℝ)⁻¹) * ∑ ω ∈ Ω_D, SCLarge.lgExc G d η_L1 R_lg (toDepth ω) σ)) :=
          add_le_add (mul_le_mul_of_nonneg_left hsum_V_act (by positivity))
            (mul_le_mul_of_nonneg_left hsec_bd (by positivity))
      _ = _ := by ring
  have hc_le : c * (2 * C_term * C_cb) ≤ c_L1 := by
    simp only [c, M_mult]
    rw [div_mul_eq_mul_div, div_le_iff₀ hM_pos]
    exact mul_le_mul_of_nonneg_left (by linarith only) hc_L1.le
  have hlg_nn : 0 ≤ ((Ω_D.card : ℝ)⁻¹) * ∑ ω ∈ Ω_D, SCLarge.lgExc G d η_L1 R_lg (toDepth ω) σ :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun ω _ =>
      Finset.sum_nonneg fun p _ => mul_nonneg (mul_nonneg
        (t43WtOf_nonneg G d K c0 W O a x actI scOf K_act p) (sq_nonneg _))
        (by unfold SCLarge.excInd; split_ifs <;> norm_num))
  calc c * ∑ i ∈ actI, _
      ≤ c * (C_term * (C_SV * Z) +
          (2 * C_term * C_cb) * (((Ω_D.card : ℝ)⁻¹) * ∑ ω ∈ Ω_D, SCLarge.lgExc G d η_L1 R_lg (toDepth ω) σ)) :=
        mul_le_mul_of_nonneg_left htotal hc_pos.le
    _ = c * C_term * C_SV * Z +
          (c * (2 * C_term * C_cb)) * (((Ω_D.card : ℝ)⁻¹) * ∑ ω ∈ Ω_D, SCLarge.lgExc G d η_L1 R_lg (toDepth ω) σ) := by ring
    _ ≤ c * C_term * C_SV * Z +
          c_L1 * (((Ω_D.card : ℝ)⁻¹) * ∑ ω ∈ Ω_D, SCLarge.lgExc G d η_L1 R_lg (toDepth ω) σ) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hc_le hlg_nn)
    _ = c * C_term * C_SV * Z +
          ((Ω_D.card : ℝ)⁻¹) * ∑ ω ∈ Ω_D, c_L1 * SCLarge.lgExc G d η_L1 R_lg (toDepth ω) σ := by
        rw [← Finset.mul_sum]; ring

end T43Aux

/-! ## Section 6: Proof of `T43Stmt d` -/

open T43Aux in
/-- **[T43]** (`proof/batches.md:126-167`). -/
theorem t43_proof {d : ℕ} (hd : 2 ≤ d) (hP4 : SCCutsPre.P4Stmt d) (hP4c : SCCutsPre.P4ChargeStmt d)
    (hP6 : SCCutsPre.P6Stmt d) (hP7 : SCCutsPre.P7Stmt d) (hL1 : SCLarge.LgL1Stmt d)
    (hJ8 : J8Stmt d) (hJ10 : J10Stmt d) : T43Stmt d := by
  classical
  intro lamLo Kth Cb mult hlo hKth hCb
  -- Unpack upstream constants (depending on `d`, `lamLo`, `Kth`, `Cb`, `mult` only)
  obtain ⟨C_P4, h0_P4, hC_P4, HP4⟩ := hP4
  obtain ⟨Ch, hCh, HP4c⟩ := hP4c
  obtain ⟨C_P6, hC_P6, HP6⟩ := hP6
  obtain ⟨C_P7, hC_P7, HP7⟩ := hP7
  obtain ⟨C_sand, hC_sand, HSand⟩ := fwdOcc_near_inv_d hd
  obtain ⟨CV, hCV1, HVb⟩ := SCTransport.v_bundle_node hd Ch
  obtain ⟨C_SV, hC_SV, HSV⟩ := sum_V_le_zBat d hd Kth mult
  have hd_gt1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hd_pos : (0 : ℝ) < d := by linarith
  have hlogd_pos : 0 < Real.log (d : ℝ) := Real.log_pos hd_gt1
  -- (L1) exponent `η_L1` depends only on `d, lamLo, κ, Cbias, Cs`
  set κ : ℝ := Real.log (d : ℝ) / 2
  set Cbias : ℝ := 2 * C_P7
  set Cs : ℕ := 1
  obtain ⟨η_L1, hη_L1, HL1⟩ := hL1 lamLo κ Cbias Cs hlo (by positivity) (by positivity)
  -- `c0s` from `hJ10`, `q4_overlap`, and our local exponent conditions
  obtain ⟨c0s_10, hc0s_10, HJ10⟩ := hJ10 lamLo Cb hlo hCb
  obtain ⟨c0s_ov, hc0s_ov, Hov⟩ := SCTransport.q4_overlap hd Ch 3
  have hlogCV_nn : 0 ≤ Real.logb (d : ℝ) CV := Real.logb_nonneg hd_gt1 hCV1
  set c0s : ℝ := min (min c0s_10 c0s_ov)
    (min (1 / 2) (min (1 / 600) (1 / (40 * (Real.logb (d : ℝ) CV + 1)))))
  have hc0s_pos : 0 < c0s := by
    simp only [c0s]
    exact lt_min (lt_min hc0s_10 hc0s_ov)
      (lt_min (by norm_num) (lt_min (by norm_num) (by positivity)))
  refine ⟨c0s, hc0s_pos, fun c0 hc0 hc0_le => ?_⟩
  have hc0_10 : c0 ≤ c0s_10 := hc0_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hc0_ov : c0 ≤ c0s_ov := hc0_le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hc0_half : c0 ≤ 1 / 2 := hc0_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hc0_600 : c0 ≤ 1 / 600 :=
    hc0_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hc0_CV_le : c0 ≤ 1 / (40 * (Real.logb (d : ℝ) CV + 1)) :=
    hc0_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hc0_H : 60 ≤ Hc c0 := by
    unfold Hc; rw [le_div_iff₀ (by positivity)]; linarith
  have hc0_CV : 2 * Real.logb (d : ℝ) CV ≤ Hc c0 / 2 := by
    unfold Hc
    have h1 : c0 * (40 * (Real.logb (d : ℝ) CV + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).1 hc0_CV_le
    rw [div_div, le_div_iff₀ (by positivity)]
    nlinarith
  -- Choose `η` after `c0` and before `K0`
  obtain ⟨η₀, hη₀, HJ10_η⟩ := HJ10 c0 hc0 hc0_10
  set η : ℝ := min η₀ (η_L1 / 2)
  have hη_pos : 0 < η := lt_min hη₀ (by positivity)
  have hη_le0 : η ≤ η₀ := min_le_left _ _
  have hη_half : η ≤ η_L1 / 2 := min_le_right _ _
  have hη_gap : 0 < η_L1 - η := by linarith
  -- Choose `K0` so `(K - 1) * η ≥ 2 * log d / c0` and `K ≥ 2`
  set K0 : ℕ := max 2 (⌈2 * Real.log (d : ℝ) / (c0 * η)⌉₊ + 1)
  refine ⟨K0, fun K hK => ?_⟩
  have hK2 : 2 ≤ K := (le_max_left _ _).trans hK
  have hK_exp : 2 * Real.log (d : ℝ) / c0 ≤ ((K - 1 : ℕ) : ℝ) * η := by
    have h1 : ⌈2 * Real.log (d : ℝ) / (c0 * η)⌉₊ ≤ K - 1 := by
      have : ⌈2 * Real.log (d : ℝ) / (c0 * η)⌉₊ + 1 ≤ K := (le_max_right _ _).trans hK
      omega
    have h2 : 2 * Real.log (d : ℝ) / (c0 * η) ≤ ((K - 1 : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast h1)
    rw [div_mul_eq_div_div, div_le_iff₀ hη_pos] at h2
    exact h2
  obtain ⟨C_10, hC_10, HJ10_K⟩ := HJ10_η η hη_pos hη_le0 K hK2
  -- Overlap bound `Nov` at `ρ = 3, B = Bc c0 K, C₀ = 1`
  obtain ⟨Nov, HN_ov⟩ := Hov c0 hc0 hc0_ov (Bc c0 K) 1
  -- (L1) constants `c_L1, C_L1` at `B = Bc c0 K, C₂ = 2 * d * mult, Cov = 0, Nov, m = 1`
  set C₂ : ℝ := 2 * (d : ℝ) * (mult : ℝ)
  obtain ⟨c_L1, C_L1, hc_L1, hC_L1, HL1_app⟩ :=
    HL1 (Bc c0 K) Kth C₂ Ch c0 0 Nov 1 hKth (by positivity) hCh hc0
  -- Choose `R0s` large enough for all asymptotic inequalities
  have hq_pos : (0 : ℝ) < 1 - (d : ℝ)⁻¹ := by
    have : (d : ℝ)⁻¹ ≤ 1 / 2 := inv_le_of_inv_le₀ (by positivity) (by norm_num; linarith)
    linarith
  set R_gap : ℕ := ⌈Real.log (2 * (d : ℝ) * (2 : ℝ) ^ d) / (η_L1 - η)⌉₊ + 1
  set R_lin : ℕ := ⌈8 / (η ^ 2 * (1 - (d : ℝ)⁻¹))⌉₊ + 1
  set R_h0 : ℕ := h0_P4 + 1
  set R0s : ℕ := max (max 2 R_h0) (max R_gap R_lin)
  refine ⟨R0s, fun R0 hR0 => ?_⟩
  set C_fin : ℝ := 2 * C_P7 + C_sand
  set C_term : ℝ := C_fin ^ 2 * C_10
  set C_cb : ℝ := (1 + (d : ℝ) * (2 : ℝ) ^ (2 * d + 2)) * ((1 - (d : ℝ)⁻¹)⁻¹) ^ 2
  set M_mult : ℝ := 2 * C_term * C_cb + 1
  have hM_pos : 0 < M_mult := by positivity
  set c : ℝ := c_L1 / M_mult
  have hc_pos : 0 < c := div_pos hc_L1 hM_pos
  set C_out : ℝ := c * C_term * C_SV + C_L1
  refine ⟨c, C_out, hc_pos, by positivity, ?_⟩
  -- Now the graph and row family are given
  intro V _ _ G _ hdeg Pth lam O W ι _ _ a x hset hret Cj
  have hlam0 : ∀ v, 0 ≤ lam v := fun v => by
    rcases hset.lam_ok v with h | h
    · rw [h]
    · exact hlo.le.trans h.1
  have hμ0 := SCPositive.hcMu_nonneg G hlam0
  have hμ1 := SCPositive.hcMu_sum_one G hlam0
  have hP4G := HP4 V G hdeg
  have hP4cG := HP4c V G hdeg
  have hP6G := HP6 V G hdeg
  have hVbG := HVb V G hdeg (SCCutsPre.cutCharge G d) hP4cG.1 hP4cG.2.1 W hset.W_nn
  have hV0_le_Vc : ∀ y, SCCutsPre.V0c G d y ≤ SCCutsPre.Vc G d W y := fun y => (hVbG.1 y).2.2
  have hVc_pos : ∀ y, 0 < SCCutsPre.Vc G d W y := fun y => (hVbG.1 y).1
  have hVc_le1 : ∀ y, SCCutsPre.Vc G d W y ≤ 1 := fun y => (hVbG.1 y).2.1
  have hVc_nbr : ∀ y z, G.Adj y z → SCCutsPre.Vc G d W y ≤ CV * SCCutsPre.Vc G d W z := hVbG.2.2.1
  -- Active indices and active scales
  set actI : Finset ι := univ.filter (fun i => R0 ≤ Rsc G d c0 W (x i))
  set scOf : ι → ℕ := fun i => SCTransport.scIdx d c0 (SCCutsPre.Vc G d W (x i))
  set K_act : Finset ℕ := actI.image scOf
  have hR_facts : ∀ R : ℕ, R0 ≤ R →
      2 ≤ R ∧ h0_P4 ≤ ⌊Hc c0 * (R : ℝ)⌋₊ ∧
      2 * (d : ℝ) * (2 : ℝ) ^ d ≤ Real.exp ((η_L1 - η) * (R : ℝ)) ∧
      ((R : ℝ) * (Real.exp (-(η * (R : ℝ))) / (1 - (d : ℝ)⁻¹))) ^ (2 * (K - 1)) ≤
        (d : ℝ) ^ (-(2 * (R : ℝ)) / c0) :=
    fun R hR => R_asymptotic_facts hd hc0 hc0_H hη_pos hη_gap hK_exp (hR0.trans hR)
  set depSpan : ↥K_act → Finset ℕ := fun k => Icc (2 ^ (k : ℕ) - 1) (3 * 2 ^ (k : ℕ))
  have hdepSpan_ne : ∀ k : ↥K_act, (depSpan k).Nonempty := fun k =>
    ⟨2 ^ (k : ℕ), mem_Icc.2 ⟨Nat.sub_le _ _, by omega⟩⟩
  set Ω_D : Finset (↥K_act → ℕ) := Fintype.piFinset depSpan
  have hΩ_ne : Ω_D.Nonempty := Fintype.piFinset_nonempty.2 hdepSpan_ne
  set toDepth : (↥K_act → ℕ) → ℕ → ℕ := fun ω k =>
    if hk : k ∈ K_act then ω ⟨k, hk⟩ else 2 ^ k
  set R_lg := t43RLg G d K c0 W O a x actI scOf K_act
  have hLgHyp : ∀ ω ∈ Ω_D, SCLarge.LgHyp G d lamLo κ Cbias Cs Kth C₂ c0 (Bc c0 K) 0 Nov 1
      (SCCutsPre.cutCharge G d) W Pth lam R_lg (toDepth ω) :=
    t43_lgHyp G hd hdeg hK2 hlo hc0 hc0_half hc0_CV hc0_H hCV1 hC_P7
      hP4G.2.2 hP6G.1 (HP7 V G hdeg) hset hret hV0_le_Vc hVc_nbr
      (HN_ov V G hdeg (SCCutsPre.cutCharge G d) hP4cG.1 hP4cG.2.1 W hset.W_nn
        (SCTransport.setA G Pth))
      (fun R hR => ⟨(hR_facts R hR).1, (hR_facts R hR).2.1⟩)
  have hSVb := HSV V G hdeg Pth W hset.W_nn c0 Cj ι x hset.root_A hset.mult_le
  set Z := zBat G d Kth c0 Cj Pth + ∑ z, W z
  have hpt : ∀ σ : V → Bool, 0 < SCProb.hcMu G lam σ →
      c * ∑ i, (if R0 ≤ Rsc G d c0 W (x i) then
          avgPar c0 K (Rsc G d c0 W (x i)) (fun θ =>
            termFin G d lam c0 W O (Rsc G d c0 W (x i)) θ (a i) (x i) σ) else 0) ^ 2 ≤
        c * C_term * C_SV * Z +
          ((Ω_D.card : ℝ)⁻¹) * ∑ ω ∈ Ω_D, c_L1 * SCLarge.lgExc G d η_L1 R_lg (toDepth ω) σ :=
    t43_pt_bound G hd hdeg hK2 hlo hc0 hc0_half hc0_H hC_P7 hC_sand hC_10 hC_SV hc_L1
      hP4G.2.2 (HP7 V G hdeg) (HSand V G hdeg) hset hV0_le_Vc hVc_pos hVc_le1 hSVb
      (fun i σ hσ => HJ10_K V G hdeg lam O W (a i) (x i) (hset.row i) σ hσ)
      hR_facts
  -- Apply `logMGF_mono_supp`, `logMGF_add_const`, and Jensen `logMGF_avg_le` with `hL1`
  have hL1_each : ∀ ω ∈ Ω_D,
      SCPositive.logMGF (SCProb.hcMu G lam) (fun σ => c_L1 * SCLarge.lgExc G d η_L1 R_lg (toDepth ω) σ) ≤
        C_L1 * Z := by
    intro ω hω
    have h1 := HL1_app V G hdeg (SCCutsPre.cutCharge G d) W hP4cG.1 hP4cG.2.1 hset.W_nn
      Pth lam hset.lam_ok (t43Idx V G K_act) R_lg (toDepth ω) (hLgHyp ω hω)
    have hz := zL_le_zBat G d hd hdeg Kth c0 Cj Pth
    exact h1.trans (mul_le_mul_of_nonneg_left (add_le_add hz le_rfl) hC_L1)
  calc SCPositive.logMGF (SCProb.hcMu G lam) (fun σ => c * ∑ i,
          (if R0 ≤ Rsc G d c0 W (x i) then
            avgPar c0 K (Rsc G d c0 W (x i)) (fun θ =>
              termFin G d lam c0 W O (Rsc G d c0 W (x i)) θ (a i) (x i) σ) else 0) ^ 2)
      ≤ SCPositive.logMGF (SCProb.hcMu G lam) (fun σ => c * C_term * C_SV * Z +
          ((Ω_D.card : ℝ)⁻¹) * ∑ ω ∈ Ω_D, c_L1 * SCLarge.lgExc G d η_L1 R_lg (toDepth ω) σ) :=
        logMGF_mono_supp hμ0 hμ1 hpt
    _ = c * C_term * C_SV * Z + SCPositive.logMGF (SCProb.hcMu G lam) (fun σ =>
          ((Ω_D.card : ℝ)⁻¹) * ∑ ω ∈ Ω_D, c_L1 * SCLarge.lgExc G d η_L1 R_lg (toDepth ω) σ) :=
        logMGF_add_const hμ0 hμ1 _ _
    _ ≤ c * C_term * C_SV * Z + C_L1 * Z := by
        gcongr
        exact logMGF_avg_le hμ0 hμ1 Ω_D hΩ_ne
          (fun ω σ => c_L1 * SCLarge.lgExc G d η_L1 R_lg (toDepth ω) σ) (C_L1 * Z) hL1_each
    _ = C_out * Z := by simp only [C_out]; ring

end CritFPTAS.SCBatches.N

#print axioms CritFPTAS.SCBatches.N.t43_proof
