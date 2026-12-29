import CritFPTAS.SCLargeDefs
import CritFPTAS.SCHeatFinal
import CritFPTAS.snangFinal
import CritFPTAS.IntegT4Spec
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# SC-LARGE node `reg_l8` (large.md §5): deterministic net and exponential distance bound

Proves `reg_l8_proof : RegL8Stmt d` from `PosNLStmt d`, `LgL3Stmt d`, `RegL9Stmt d` (`large.md`
§§5.1–5.3, `SCLargeNodes.lean:90`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCLarge

open Finset Walks SCPositive Matrix

/-! ## 1. Log-moment, geometric-sum, and elementary forward-prediction helpers -/

section helpers

variable {Ω : Type*} [Fintype Ω]

private lemma l8_sum_mu_exp_pos {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω, μ ω = 1)
    (F : Ω → ℝ) : 0 < ∑ ω, μ ω * Real.exp (F ω) := by
  have h0 : ∀ ω ∈ (univ : Finset Ω), 0 ≤ μ ω * Real.exp (F ω) :=
    fun ω _ => mul_nonneg (hμ ω) (Real.exp_pos _).le
  rcases (Finset.sum_nonneg h0).lt_or_eq with h | h
  · exact h
  · exfalso
    have hz := (Finset.sum_eq_zero_iff_of_nonneg h0).1 h.symm
    have : ∑ ω, μ ω = 0 := Finset.sum_eq_zero fun ω hω => by
      rcases mul_eq_zero.1 (hz ω hω) with h' | h'
      · exact h'
      · exact absurd h' (Real.exp_pos _).ne'
    linarith

private lemma l8_logE_mono {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω, μ ω = 1)
    {F F' : Ω → ℝ} (h : ∀ ω, F ω ≤ F' ω) :
    Real.log (∑ ω, μ ω * Real.exp (F ω)) ≤ Real.log (∑ ω, μ ω * Real.exp (F' ω)) :=
  Real.log_le_log (l8_sum_mu_exp_pos hμ hμ1 F) (Finset.sum_le_sum fun ω _ =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (h ω)) (hμ ω))

private lemma l8_logE_le_const {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω, μ ω = 1)
    {F : Ω → ℝ} {a : ℝ} (h : ∀ ω, F ω ≤ a) :
    Real.log (∑ ω, μ ω * Real.exp (F ω)) ≤ a := by
  refine (l8_logE_mono hμ hμ1 (F' := fun _ => a) h).trans (le_of_eq ?_)
  rw [← Finset.sum_mul, hμ1, one_mul, Real.log_exp]

private lemma l8_logE_add_const {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω, μ ω = 1)
    (a : ℝ) (F : Ω → ℝ) :
    Real.log (∑ ω, μ ω * Real.exp (a + F ω)) = a + Real.log (∑ ω, μ ω * Real.exp (F ω)) := by
  have hpos := l8_sum_mu_exp_pos hμ hμ1 F
  have e : ∑ ω, μ ω * Real.exp (a + F ω) = Real.exp a * ∑ ω, μ ω * Real.exp (F ω) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Real.exp_add]; ring
  rw [e, Real.log_mul (Real.exp_pos a).ne' hpos.ne', Real.log_exp]

private lemma l8_logE_sub_const {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω, μ ω = 1)
    (F : Ω → ℝ) (a : ℝ) :
    Real.log (∑ ω, μ ω * Real.exp (F ω - a)) = Real.log (∑ ω, μ ω * Real.exp (F ω)) - a := by
  have e : ∀ ω, F ω - a = -a + F ω := fun ω => by ring
  simp_rw [e]
  rw [l8_logE_add_const hμ hμ1 (-a) F]; ring

/-- Generalized Hölder for `logMGF` via convexity of `exp`. -/
private lemma l8_logE_convex_holder {α : Type*} [DecidableEq α] {μ : Ω → ℝ}
    (hμ : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω, μ ω = 1) (S : Finset α) (p : α → ℝ)
    (hp0 : ∀ s ∈ S, 0 ≤ p s) (hp1 : ∑ s ∈ S, p s ≤ 1) (Y : α → Ω → ℝ) :
    Real.log (∑ ω, μ ω * Real.exp (∑ s ∈ S, p s * Y s ω)) ≤
      ∑ s ∈ S, p s * Real.log (∑ ω, μ ω * Real.exp (Y s ω)) := by
  set L : α → ℝ := fun s => Real.log (∑ ω, μ ω * Real.exp (Y s ω))
  set p0 : ℝ := 1 - ∑ s ∈ S, p s
  have hp0' : 0 ≤ p0 := sub_nonneg.2 hp1
  have hnorm : ∀ s, ∑ ω, μ ω * Real.exp (Y s ω - L s) = 1 := fun s => by
    have hpos := l8_sum_mu_exp_pos hμ hμ1 (Y s)
    have e : ∑ ω, μ ω * Real.exp (Y s ω - L s) =
        (∑ ω, μ ω * Real.exp (Y s ω)) / Real.exp (L s) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [Real.exp_sub, mul_div_assoc]
    rw [e, Real.exp_log hpos, div_self hpos.ne']
  set T : Finset (Option α) := insert none (S.image some)
  have hnone : none ∉ S.image some := by simp
  set w : Option α → ℝ := fun x => Option.elim x p0 p
  have hw0 : ∀ x ∈ T, 0 ≤ w x := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hp0'
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hx
      exact hp0 s hs
  have hw1 : ∑ x ∈ T, w x = 1 := by
    rw [Finset.sum_insert hnone, Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
    simp only [w, Option.elim, p0]; ring
  have hpt : ∀ ω, Real.exp ((∑ s ∈ S, p s * Y s ω) - ∑ s ∈ S, p s * L s) ≤
      p0 + ∑ s ∈ S, p s * Real.exp (Y s ω - L s) := fun ω => by
    set v : Option α → ℝ := fun x => Option.elim x 0 (fun s => Y s ω - L s)
    have hJ := convexOn_exp.map_sum_le (t := T) (w := w) (p := v) hw0 hw1
      (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul] at hJ
    rw [Finset.sum_insert hnone, Finset.sum_image (fun _ _ _ _ h => Option.some.inj h),
      Finset.sum_insert hnone, Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)] at hJ
    simp only [w, v, Option.elim, mul_zero, zero_add, Real.exp_zero, mul_one] at hJ
    have heq : (∑ s ∈ S, p s * Y s ω) - ∑ s ∈ S, p s * L s =
        ∑ s ∈ S, p s * (Y s ω - L s) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    rwa [heq]
  have hsum : ∑ ω, μ ω * Real.exp ((∑ s ∈ S, p s * Y s ω) - ∑ s ∈ S, p s * L s) ≤ 1 := by
    calc ∑ ω, μ ω * Real.exp ((∑ s ∈ S, p s * Y s ω) - ∑ s ∈ S, p s * L s)
        ≤ ∑ ω, μ ω * (p0 + ∑ s ∈ S, p s * Real.exp (Y s ω - L s)) :=
          Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hpt ω) (hμ ω)
      _ = p0 * (∑ ω, μ ω) + ∑ s ∈ S, p s * (∑ ω, μ ω * Real.exp (Y s ω - L s)) := by
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.mul_sum]
          congr 1
          · rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun ω _ => mul_comm _ _
          · rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun ω _ => by ring
      _ = p0 * 1 + ∑ s ∈ S, p s * 1 := by
          rw [hμ1]
          congr 1
          exact Finset.sum_congr rfl fun s _ => by rw [hnorm s]
      _ = 1 := by simp [p0]
  have hlog : Real.log (∑ ω, μ ω * Real.exp ((∑ s ∈ S, p s * Y s ω) - ∑ s ∈ S, p s * L s)) ≤ 0 := by
    rw [← Real.log_one]
    exact Real.log_le_log (l8_sum_mu_exp_pos hμ hμ1 _) hsum
  rw [l8_logE_sub_const hμ hμ1] at hlog
  linarith

private lemma l8_geom_range_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ k ∈ range n, r ^ k ≤ 1 / (1 - r) := by
  have h1 : 0 < 1 - r := by linarith
  have hid : (1 - r) * ∑ k ∈ range n, r ^ k = 1 - r ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  have hrn : 0 ≤ r ^ n := pow_nonneg hr0 n
  rw [le_div_iff₀ h1, mul_comm, hid]
  linarith

private lemma l8_geom_lin_range_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ k ∈ range n, ((k : ℝ) + 1) * r ^ k ≤ 1 / (1 - r) ^ 2 := by
  have h1 : 0 < 1 - r := by linarith
  have hid : (1 - r) * ∑ k ∈ range n, ((k : ℝ) + 1) * r ^ k =
      (∑ k ∈ range n, r ^ k) - (n : ℝ) * r ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ]
      push_cast; ring
  have h2 : (1 - r) * ∑ k ∈ range n, ((k : ℝ) + 1) * r ^ k ≤ 1 / (1 - r) := by
    rw [hid]
    have hnn : 0 ≤ (n : ℝ) * r ^ n := mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hr0 n)
    linarith [l8_geom_range_le hr0 hr1 n]
  rw [le_div_iff₀ (sq_pos_of_pos h1)]
  have h3 := (le_div_iff₀ h1).1 h2
  nlinarith

private lemma l8_geom_finset_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (S : Finset ℕ) :
    ∑ k ∈ S, r ^ k ≤ 1 / (1 - r) := by
  have hsub : S ⊆ range (S.sup id + 1) := fun k hk =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => pow_nonneg hr0 k).trans
    (l8_geom_range_le hr0 hr1 _)

private lemma l8_geom_lin_finset_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (S : Finset ℕ) :
    ∑ k ∈ S, ((k : ℝ) + 1) * r ^ k ≤ 1 / (1 - r) ^ 2 := by
  have hsub : S ⊆ range (S.sup id + 1) := fun k hk =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => by positivity).trans
    (l8_geom_lin_range_le hr0 hr1 _)

private lemma l8_fwdOcc_mem {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d) (σ : V → Bool) :
    ∀ (n : ℕ) (u v : V), 0 ≤ fwdOcc G d σ n u v ∧ fwdOcc G d σ n u v ≤ 1 := by
  intro n
  induction n with
  | zero => intro u v; exact ⟨spinR_nonneg σ v, spinR_le_one σ v⟩
  | succ n ih =>
    intro u v
    have hl := (lamc_pos hd).le
    set Pr := ∏ w ∈ (G.neighborFinset v).erase u, (1 - fwdOcc G d σ n v w)
    have hP0 : 0 ≤ Pr := Finset.prod_nonneg fun w _ => by linarith [(ih v w).2]
    have hx : 0 ≤ lamc d * Pr := mul_nonneg hl hP0
    show 0 ≤ (lamc d * Pr) / (1 + lamc d * Pr) ∧ (lamc d * Pr) / (1 + lamc d * Pr) ≤ 1
    refine ⟨div_nonneg hx (by linarith), ?_⟩
    rw [div_le_one (by linarith)]; linarith

private lemma l8_fwdF_sq_le_one {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d) (σ : V → Bool) (s : ℕ) (a z : V) :
    fwdF G d σ s a z ^ 2 ≤ 1 := by
  obtain ⟨h0, h1⟩ := l8_fwdOcc_mem G hd σ s a z
  have hdi : (0 : ℝ) < (d : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast (by omega : 0 < d))
  have hdi1 : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ d))
  unfold fwdF
  rw [sq_le_one_iff_abs_le_one, abs_le]
  constructor <;> linarith

private lemma l8_fullBall_mono {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} {x : V} {l l' : ℕ} (h : SCCutsPre.FullBall G d x l)
    (hl : l' ≤ l) : SCCutsPre.FullBall G d x l' :=
  ⟨fun γ hγ hlen => h.1 γ hγ (hlen.trans hl), fun γ hγ γ' hγ' h1 h2 he =>
    h.2 γ hγ γ' hγ' (h1.trans (by omega)) (h2.trans (by omega)) he⟩

private lemma l8_lamOK_isSubcrit {V : Type} {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} (hlo : 0 < lamLo)
    {lam : V → ℝ} (hlam : SCCutsPre.LamOK d lamLo lam) : IsSubcrit d lam := by
  intro x
  rcases hlam x with h0 | ⟨h1, h2⟩
  · rw [h0]; exact ⟨le_rfl, (lamc_pos hd).le⟩
  · exact ⟨hlo.le.trans h1, h2⟩

private lemma l8_distSq_le {ι : Type} [Fintype ι] (f : ι → ℝ) (N : Finset (ι → ℝ))
    {u : ι → ℝ} (hu : u ∈ N) :
    distSq f N ≤ ∑ i, (f i - u i) ^ 2 := by
  have hne : N.Nonempty := ⟨u, hu⟩
  unfold distSq
  rw [dif_pos hne]
  exact Finset.inf'_le _ hu

end helpers

/-! ## 2. Full-ball descent (`[BALL-SUB]`), forward paths, and reversal counts -/

section ballsub

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

private def l8_bsRec (w : V) (p : List V) : List V :=
  if p.tail.head? = some w then p.tail else w :: p

private lemma l8_bs_shape {z w : V} {L : ℕ}
    (hU : ∀ γ ∈ pfrom G z, ∀ γ' ∈ pfrom G z, γ.length ≤ L + 1 → γ'.length ≤ L + 1 →
      γ.getLastD z = γ'.getLastD z → γ = γ')
    (hzw : G.Adj z w) {β : List V} (hβ : β ∈ pfrom G w) (hlen : β.length ≤ L) (hz : z ∈ β) :
    ∃ ρ, β = w :: z :: ρ := by
  obtain ⟨h1, h2, h3⟩ := mem_pfrom.1 hβ
  obtain ⟨A, ρ, rfl⟩ := List.append_of_mem hz
  have hA := List.nodup_append.1 h2
  have hzA : z ∉ A := fun h => hA.2.2 z h z List.mem_cons_self rfl
  rcases A with _ | ⟨a, A'⟩
  · simp only [List.nil_append, List.head?_cons, Option.some.injEq] at h1
    exact absurd h1 hzw.ne
  · simp only [List.cons_append, List.head?_cons, Option.some.injEq] at h1
    subst h1
    have hpre : (a :: A' ++ [z]).IsChain G.Adj := h3.prefix ⟨ρ, by simp⟩
    have hrev : (a :: A' ++ [z]).reverse.IsChain G.Adj :=
      List.isChain_reverse.2 (hpre.imp fun _ _ h => h.symm)
    have e : (a :: A' ++ [z]).reverse = z :: (A'.reverse ++ [a]) := by simp
    rw [e] at hrev
    have hp : z :: (A'.reverse ++ [a]) ∈ pfrom G z := by
      refine mem_pfrom.2 ⟨rfl, ?_, hrev⟩
      refine List.nodup_cons.2 ⟨?_, ?_⟩
      · exact fun h => hzA (by simp at h ⊢; tauto)
      · have : (a :: A').reverse.Nodup := List.nodup_reverse.2 hA.1
        simpa using this
    have hq : [z, a] ∈ pfrom G z :=
      mem_pfrom.2 ⟨rfl, by simp [hzw.ne], List.isChain_cons_cons.2 ⟨hzw, List.isChain_singleton _⟩⟩
    have hlen' : (a :: A' ++ z :: ρ).length = A'.length + ρ.length + 2 := by simp; omega
    have he : (z :: (A'.reverse ++ [a])).getLastD z = [z, a].getLastD z := by
      rw [List.getLastD_cons, List.getLastD_concat]; rfl
    have := congrArg List.length (hU _ hp _ hq (by simp; omega) (by simp; omega) he)
    simp only [List.length_cons, List.length_append, List.length_reverse, List.length_nil] at this
    have hA' : A' = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hA'
    exact ⟨ρ, rfl⟩

private lemma l8_bs_lift {z w : V} {L : ℕ}
    (hU : ∀ γ ∈ pfrom G z, ∀ γ' ∈ pfrom G z, γ.length ≤ L + 1 → γ'.length ≤ L + 1 →
      γ.getLastD z = γ'.getLastD z → γ = γ')
    (hzw : G.Adj z w) {β : List V} (hβ : β ∈ pfrom G w) (hlen : β.length ≤ L) :
    ∃ p ∈ pfrom G z, p.length ≤ β.length + 1 ∧ p.getLastD z = β.getLastD w ∧ l8_bsRec w p = β := by
  by_cases hz : z ∈ β
  · obtain ⟨ρ, rfl⟩ := l8_bs_shape hU hzw hβ hlen hz
    obtain ⟨h1, h2, h3⟩ := mem_pfrom.1 hβ
    have hwρ : w ∉ ρ := fun h => (List.nodup_cons.1 h2).1 (List.mem_cons_of_mem _ h)
    refine ⟨z :: ρ, mem_pfrom.2 ⟨rfl, h2.of_cons, h3.tail⟩, by simp,
      by simp only [List.getLastD_cons], ?_⟩
    have hn : ¬ (z :: ρ).tail.head? = some w := fun h => hwρ (List.mem_of_mem_head? h)
    unfold l8_bsRec; rw [if_neg hn]
  · obtain ⟨h1, h2, h3⟩ := mem_pfrom.1 hβ
    rcases β with _ | ⟨b, β'⟩
    · simp at h1
    · simp only [List.head?_cons, Option.some.injEq] at h1
      subst h1
      refine ⟨z :: b :: β', mem_pfrom.2 ⟨rfl, List.nodup_cons.2 ⟨hz, h2⟩,
        List.isChain_cons_cons.2 ⟨hzw, h3⟩⟩, by simp, by simp only [List.getLastD_cons], ?_⟩
      unfold l8_bsRec; simp

private lemma l8_fullBall_step {z w : V} {L : ℕ} (h : SCCutsPre.FullBall G d z L) (hzw : G.Adj z w)
    (hL : 1 ≤ L) : SCCutsPre.FullBall G d w (L - 1) := by
  refine ⟨fun β hβ hlen => ?_, fun β hβ β' hβ' h1 h2 he => ?_⟩
  · obtain ⟨p, hp, hpl, hpe, -⟩ := l8_bs_lift h.2 hzw hβ (by omega)
    rw [← hpe]; exact h.1 p hp (by omega)
  · obtain ⟨p, hp, hpl, hpe, hpr⟩ := l8_bs_lift h.2 hzw hβ (by omega)
    obtain ⟨p', hp', hpl', hpe', hpr'⟩ := l8_bs_lift h.2 hzw hβ' (by omega)
    have : p = p' := h.2 p hp p' hp' (by omega) (by omega) (by rw [hpe, hpe', he])
    rw [← hpr, ← hpr', this]

private lemma l8_ball_sub : ∀ (γ : List V) (z : V) (L : ℕ), SCCutsPre.FullBall G d z L →
    γ ∈ pfrom G z → γ.length ≤ L + 1 → SCCutsPre.FullBall G d (γ.getLastD z) (L + 1 - γ.length)
  | [], z, L, h, hγ, _ => by simp [mem_pfrom] at hγ
  | [x], z, L, h, hγ, _ => by
    have hx : x = z := by simpa [mem_pfrom] using hγ
    subst hx; simpa using h
  | x :: w :: rest, z, L, h, hγ, hlen => by
    obtain ⟨h1, h2, h3⟩ := mem_pfrom.1 hγ
    simp only [List.head?_cons, Option.some.injEq] at h1
    subst h1
    have hxw : G.Adj x w := (List.isChain_cons_cons.1 h3).1
    have hw : w :: rest ∈ pfrom G w := mem_pfrom.2 ⟨rfl, h2.of_cons, h3.tail⟩
    simp only [List.length_cons] at hlen
    have hstep := l8_fullBall_step h hxw (by omega)
    have ih := l8_ball_sub (w :: rest) w (L - 1) hstep hw (by simp; omega)
    have e1 : (x :: w :: rest).getLastD x = (w :: rest).getLastD w := by
      simp only [List.getLastD_cons]
    have e2 : L + 1 - (x :: w :: rest).length = L - 1 + 1 - (w :: rest).length := by
      simp; omega
    rw [e1, e2]; exact ih

private lemma l8_fwdPaths_decomp {a z : V} {j : ℕ} {γ : List V} (hγ : γ ∈ fwdPaths G a z j) :
    ∃ β, γ = a :: β ∧ β ∈ pfrom G z ∧ β.length = j + 1 ∧ a ∉ β ∧
      γ.getLastD a = β.getLastD z := by
  simp only [fwdPaths, Finset.mem_filter, mem_pfrom] at hγ
  obtain ⟨⟨h1, h2, h3⟩, hlen, h1'⟩ := hγ
  rcases γ with _ | ⟨x, β⟩
  · simp at h1
  · simp only [List.head?_cons, Option.some.injEq] at h1
    subst h1
    rcases β with _ | ⟨y, rest⟩
    · simp at h1'
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h1'
      subst h1'
      refine ⟨y :: rest, rfl, mem_pfrom.2 ⟨rfl, h2.of_cons, h3.tail⟩, by simp at hlen ⊢; omega,
        (List.nodup_cons.1 h2).1, by simp only [List.getLastD_cons]⟩

private lemma l8_getLastD_eq_getLast {l : List V} (h : l ≠ []) (a : V) :
    l.getLastD a = l.getLast h := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast h]; rfl

private lemma l8_isChain_adj_last {γ : List V} (hch : γ.IsChain G.Adj) {j : ℕ}
    (hlen : γ.length = j + 2) (a : V) :
    G.Adj (γ.getD j a) (γ.getLastD a) := by
  have hlt1 : j < γ.length := by omega
  have hlt2 : j + 1 < γ.length := by omega
  have h1 : γ.getD j a = γ[j] := by simp [List.getD_eq_getElem?_getD, hlt1]
  have h2 : γ.getLastD a = γ[j + 1] := by
    have hne : γ ≠ [] := by intro h; simp [h] at hlen
    rw [l8_getLastD_eq_getLast hne, List.getLast_eq_getElem]
    congr 1; omega
  rw [h1, h2]
  exact List.isChain_iff_getElem.1 hch j (by omega)

private lemma l8_fwdPaths_last_adj {a z : V} {j : ℕ} {γ : List V} (hγ : γ ∈ fwdPaths G a z j) :
    G.Adj (γ.getD j a) (γ.getLastD a) := by
  simp only [fwdPaths, Finset.mem_filter, mem_pfrom] at hγ
  exact l8_isChain_adj_last hγ.1.2.2 hγ.2.1 a

private lemma l8_fwdPaths_zero {a z : V} (haz : G.Adj a z) :
    fwdPaths G a z 0 = {[a, z]} := by
  ext γ
  simp only [fwdPaths, Finset.mem_filter, Finset.mem_singleton, mem_pfrom]
  constructor
  · rintro ⟨⟨h1, -, -⟩, hlen, h2⟩
    rcases γ with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp at h1 hlen h2
    subst h1; subst h2; rfl
  · rintro rfl
    exact ⟨⟨rfl, by simp [haz.ne], List.isChain_cons_cons.2 ⟨haz, List.isChain_singleton _⟩⟩,
      rfl, rfl⟩

private lemma l8_fwdPaths_step {a z : V} {L j : ℕ} (hB : SCCutsPre.FullBall G d z L)
    (haz : G.Adj a z) (hjL : j < L) {γ : List V} (hγ : γ ∈ fwdPaths G a z j) :
    let u := γ.getD j a
    let v := γ.getLastD a
    G.Adj u v ∧ G.degree v = d + 1 ∧ ((G.neighborFinset v).erase u).card = d ∧
      ∀ w ∈ (G.neighborFinset v).erase u,
        γ ++ [w] ∈ fwdPaths G a z (j + 1) ∧
        (γ ++ [w]).getD (j + 1) a = v ∧ (γ ++ [w]).getLastD a = w := by
  obtain ⟨β, rfl, hβ, hβlen, haβ, hlast⟩ := l8_fwdPaths_decomp hγ
  have hadj : G.Adj ((a :: β).getD j a) ((a :: β).getLastD a) := l8_fwdPaths_last_adj hγ
  have hdeg : G.degree ((a :: β).getLastD a) = d + 1 := by
    rw [hlast]; exact hB.1 β hβ (by omega)
  have hcard : ((G.neighborFinset ((a :: β).getLastD a)).erase ((a :: β).getD j a)).card = d := by
    rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).2 hadj.symm),
      SimpleGraph.card_neighborFinset_eq_degree, hdeg]
    omega
  refine ⟨hadj, hdeg, hcard, fun w hw => ?_⟩
  obtain ⟨hwu, hvw⟩ := Finset.mem_erase.1 hw
  have hvw' : G.Adj ((a :: β).getLastD a) w := (SimpleGraph.mem_neighborFinset _ _ _).1 hvw
  have hlenγ : (a :: β).length = j + 2 := by simp [hβlen]
  have hnotmem : w ∉ a :: β := by
    intro hmem
    rcases List.mem_cons.1 hmem with rfl | hwβ
    · rcases j with _ | j'
      · have hβ1 : β = [z] := by
          obtain ⟨hb1, -, -⟩ := mem_pfrom.1 hβ
          rcases β with _ | ⟨x, _ | _⟩ <;> simp at hb1 hβlen
          subst hb1; rfl
        subst hβ1
        simp at hwu
      · obtain ⟨hb1, hb2, hb3⟩ := mem_pfrom.1 hβ
        have hβw : β ++ [w] ∈ pfrom G z := by
          refine mem_pfrom.2 ⟨?_, ?_, ?_⟩
          · rcases β with _ | ⟨x, rest⟩
            · simp at hb1
            · simpa using hb1
          · exact List.nodup_append.2 ⟨hb2, List.nodup_singleton w, fun x hx y hy => by
              simp only [List.mem_singleton] at hy; subst hy; exact fun h => haβ (h ▸ hx)⟩
          · rw [List.isChain_append]
            refine ⟨hb3, List.isChain_singleton _, fun x hx y hy => ?_⟩
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy; subst hy
            have hne : β ≠ [] := by intro h; simp [h] at hβlen
            have hxlast : x = β.getLastD z := by
              rw [Option.mem_def, List.getLast?_eq_some_getLast hne, Option.some.injEq] at hx
              rw [l8_getLastD_eq_getLast hne, hx]
            rw [hxlast, ← hlast]; exact hvw'
        have hzw : [z, w] ∈ pfrom G z :=
          mem_pfrom.2 ⟨rfl, by simp [haz.ne.symm],
            List.isChain_cons_cons.2 ⟨haz.symm, List.isChain_singleton _⟩⟩
        have heq := hB.2 _ hβw _ hzw (by simp [hβlen]; omega) (by simp; omega) (by simp)
        have := congrArg List.length heq
        simp [hβlen] at this
    · obtain ⟨hb1, hb2, hb3⟩ := mem_pfrom.1 hβ
      obtain ⟨P, Q, hβeq⟩ := List.append_of_mem hwβ
      have hPQ := List.nodup_append.1 (hβeq ▸ hb2)
      have hv : (a :: β).getLastD a = β.getLastD z := hlast
      have hneQ : Q ≠ [] := by
        intro hQ
        subst hQ
        have : β.getLastD z = w := by rw [hβeq]; simp
        rw [hv, this] at hvw'
        exact G.loopless.irrefl w hvw'
      have hv_in_Q : β.getLastD z ∈ Q := by
        have hneβ : β ≠ [] := by intro h; simp [h] at hβlen
        have : β.getLastD z = Q.getLast hneQ := by
          rw [l8_getLastD_eq_getLast hneβ]
          have h1 : β.getLast hneβ = (P ++ w :: Q).getLast (by simp) := by
            congr 1
          have h2 : ∀ L : List V, (L ++ w :: Q).getLast (by simp) = Q.getLast hneQ := fun L => by
            induction L with
            | nil => exact List.getLast_cons hneQ
            | cons a t ih => exact (List.getLast_cons (by simp : t ++ w :: Q ≠ [])).trans ih
          exact h1.trans (h2 P)
        rw [this]
        exact List.getLast_mem hneQ
      have hvP : β.getLastD z ∉ P := fun h =>
        hPQ.2.2 _ h _ (List.mem_cons_of_mem w hv_in_Q) rfl
      have hvw_ne : β.getLastD z ≠ w := by rw [← hv]; exact hvw'.ne
      have hPw : (P ++ [w]).IsChain G.Adj := (hβeq ▸ hb3).prefix ⟨Q, by simp⟩
      have hPwv : P ++ [w, β.getLastD z] ∈ pfrom G z := by
        refine mem_pfrom.2 ⟨?_, ?_, ?_⟩
        · have h1 := congrArg List.head? hβeq
          rw [hb1] at h1
          rcases P with _ | ⟨x, P'⟩ <;> simpa using h1.symm
        · have hndP : (P ++ [w]).Nodup := by
            have := (hβeq ▸ hb2).sublist
              (List.Sublist.append_left (List.Sublist.cons_cons w (List.nil_sublist Q)) P)
            simpa using this
          have hnot : β.getLastD z ∉ P ++ [w] := by
            simp only [List.mem_append, List.mem_singleton, not_or]
            exact ⟨hvP, hvw_ne⟩
          have : (P ++ [w] ++ [β.getLastD z]).Nodup :=
            List.nodup_append.2 ⟨hndP, List.nodup_singleton _, fun x hx y hy => by
              simp only [List.mem_singleton] at hy; subst hy; exact fun h => hnot (h ▸ hx)⟩
          simpa [List.append_assoc] using this
        · have : ((P ++ [w]) ++ [β.getLastD z]).IsChain G.Adj := by
            rw [List.isChain_append]
            refine ⟨hPw, List.isChain_singleton _, fun x hx y hy => ?_⟩
            simp only [List.getLast?_concat, Option.mem_def, Option.some.injEq] at hx
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
            subst hx; subst hy; rw [← hv]; exact hvw'.symm
          simpa [List.append_assoc] using this
      have hlenPwv : (P ++ [w, β.getLastD z]).length ≤ L + 1 := by
        have hlenβ : β.length = P.length + 1 + Q.length := by rw [hβeq]; simp; omega
        have hQpos : 1 ≤ Q.length := List.length_pos_iff.2 hneQ
        simp; omega
      have heq := hB.2 _ hPwv _ hβ hlenPwv (by omega) (by simp)
      have hPlen : P.length = j - 1 ∧ j ≥ 1 := by
        have h1 := congrArg List.length heq
        simp [hβlen] at h1
        omega
      have hu_eq : (a :: β).getD j a = w := by
        have hjlt : j < (a :: β).length := by omega
        have hget : (a :: β).getD j a = (a :: β)[j]'hjlt := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlt]
        rw [hget]
        have hidx : (a :: β)[j]'hjlt = β[j - 1]'(by omega) := by
          rcases j with _ | j'
          · omega
          · rfl
        rw [hidx]
        have heq_idx : β[j - 1]'(by omega) = (P ++ [w, β.getLastD z])[j - 1]'(by rw [heq]; omega) := by
          congr 1; exact heq.symm
        rw [heq_idx, List.getElem_append_right (by omega : P.length ≤ j - 1)]
        simp [hPlen.1]
      exact hwu hu_eq.symm
  have hγ_pfrom : a :: β ∈ pfrom G a := (Finset.mem_filter.1 hγ).1
  obtain ⟨hg1, hg2, hg3⟩ := mem_pfrom.1 hγ_pfrom
  have hmem : (a :: β) ++ [w] ∈ fwdPaths G a z (j + 1) := by
    simp only [fwdPaths, Finset.mem_filter, mem_pfrom]
    refine ⟨⟨?_, ?_, ?_⟩, by simp [hβlen], ?_⟩
    · simp
    · exact List.nodup_append.2 ⟨hg2, List.nodup_singleton w, fun x hx y hy => by
        simp only [List.mem_singleton] at hy; subst hy; exact fun h => hnotmem (h ▸ hx)⟩
    · rw [List.isChain_append]
      refine ⟨hg3, List.isChain_singleton w, fun x hx y hy => ?_⟩
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy; subst hy
      have hne : a :: β ≠ [] := List.cons_ne_nil _ _
      rw [Option.mem_def, List.getLast?_eq_some_getLast hne, Option.some.injEq] at hx
      subst hx
      rw [← l8_getLastD_eq_getLast hne]; exact hvw'
    · have h2 := (Finset.mem_filter.1 hγ).2.2
      rcases β with _ | ⟨y, rest⟩
      · simp at hβlen
      · simpa using h2
  refine ⟨hmem, ?_, ?_⟩
  · have hlt : j + 1 < ((a :: β) ++ [w]).length := by simp [hβlen]
    have h1 : ((a :: β) ++ [w]).getD (j + 1) a = ((a :: β) ++ [w])[j + 1]'hlt := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; rfl
    have hlt2 : j + 1 < (a :: β).length := by simp [hβlen]
    rw [h1, List.getElem_append_left hlt2]
    have hne : a :: β ≠ [] := List.cons_ne_nil _ _
    rw [l8_getLastD_eq_getLast hne, List.getLast_eq_getElem]
    congr 1; simp [hβlen]
  · rw [List.cons_append, List.getLastD_cons, List.getLastD_concat]

private lemma l8_pfrom_len2_card_le (hdeg : ∀ v, G.degree v ≤ d + 1) (x : V) (k : ℕ) :
    ((pfrom G x).filter (fun γ => γ.length = k + 2)).card ≤ (d + 1) * d ^ k := by
  induction k with
  | zero =>
    have hsub : (pfrom G x).filter (fun γ => γ.length = 2) ⊆
        (G.neighborFinset x).image (fun y => [x, y]) := by
      intro γ hγ
      simp only [Finset.mem_filter, mem_pfrom, Finset.mem_image, SimpleGraph.mem_neighborFinset] at hγ ⊢
      rcases γ with _ | ⟨u, _ | ⟨v, _ | _⟩⟩ <;> simp at hγ
      obtain ⟨rfl, -, hch⟩ := hγ
      exact ⟨v, hch, rfl⟩
    calc ((pfrom G x).filter (fun γ => γ.length = 2)).card
        ≤ (G.neighborFinset x).card := (Finset.card_le_card hsub).trans Finset.card_image_le
      _ = G.degree x := SimpleGraph.card_neighborFinset_eq_degree G x
      _ ≤ (d + 1) * d ^ 0 := by simpa using hdeg x
  | succ k ih =>
    set S := (pfrom G x).filter (fun γ => γ.length = k + 2)
    have hsub : (pfrom G x).filter (fun γ => γ.length = k + 3) ⊆
        S.biUnion (fun β =>
          ((G.neighborFinset (β.getLastD x)).erase (β.getD k x)).image (fun w => β ++ [w])) := by
      intro γ hγ
      simp only [Finset.mem_filter, mem_pfrom] at hγ
      obtain ⟨⟨h1, h2, h3⟩, hlen⟩ := hγ
      have hne : γ ≠ [] := by intro h; simp [h] at hlen
      have hdl_eq : γ.dropLast ++ [γ.getLast hne] = γ := List.dropLast_append_getLast hne
      have hdl_len : γ.dropLast.length = k + 2 := by simp [hlen]
      have hdl_mem : γ.dropLast ∈ S := by
        simp only [S, Finset.mem_filter, mem_pfrom]
        refine ⟨⟨?_, h2.sublist (List.dropLast_sublist γ),
          h3.prefix (List.dropLast_prefix γ)⟩, hdl_len⟩
        rcases γ with _ | ⟨u, _ | ⟨v, rest⟩⟩ <;> simp at h1 hlen ⊢
        exact h1
      refine Finset.mem_biUnion.2 ⟨γ.dropLast, hdl_mem, Finset.mem_image.2 ⟨γ.getLast hne, ?_, hdl_eq⟩⟩
      rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset]
      have hch_app : (γ.dropLast ++ [γ.getLast hne]).IsChain G.Adj := hdl_eq.symm ▸ h3
      have hadj : G.Adj (γ.dropLast.getLastD x) (γ.getLast hne) := by
        have h := (List.isChain_append.1 hch_app).2.2
        have hne' : γ.dropLast ≠ [] := by intro he; simp [he] at hdl_len
        have h' := h (γ.dropLast.getLast hne') (List.getLast?_eq_some_getLast hne')
          (γ.getLast hne) rfl
        rwa [l8_getLastD_eq_getLast hne']
      refine ⟨?_, hadj⟩
      intro heq
      have hm : k < γ.dropLast.length := by omega
      have hmγ : k < γ.length := by omega
      have h1' : γ.dropLast.getD k x = γ[k]'hmγ := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm, Option.getD_some,
          List.getElem_dropLast]
      rw [h1', List.getLast_eq_getElem] at heq
      have hfin : (⟨γ.length - 1, by omega⟩ : Fin γ.length) = ⟨k, hmγ⟩ :=
        (List.nodup_iff_injective_getElem.1 h2) heq
      have : γ.length - 1 = k := congrArg Fin.val hfin
      omega
    calc ((pfrom G x).filter (fun γ => γ.length = k + 3)).card
        ≤ ∑ β ∈ S, (((G.neighborFinset (β.getLastD x)).erase (β.getD k x)).image
            (fun w => β ++ [w])).card :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ β ∈ S, d := by
          refine Finset.sum_le_sum fun β hβ => Finset.card_image_le.trans ?_
          simp only [S, Finset.mem_filter, mem_pfrom] at hβ
          have hadj := l8_isChain_adj_last hβ.1.2.2 hβ.2 x
          rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).2 hadj.symm),
            SimpleGraph.card_neighborFinset_eq_degree]
          have := hdeg (β.getLastD x); omega
      _ = S.card * d := by simp
      _ ≤ ((d + 1) * d ^ k) * d := Nat.mul_le_mul_right d ih
      _ = (d + 1) * d ^ (k + 1) := by ring

private lemma l8_pfrom_le_card_le (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (x : V) (L : ℕ) :
    ((pfrom G x).filter (fun γ => γ.length ≤ L + 1)).card ≤ 2 * (d + 1) * d ^ L := by
  have hsub : (pfrom G x).filter (fun γ => γ.length ≤ L + 1) ⊆
      (range (L + 1)).biUnion (fun k => (pfrom G x).filter (fun γ => γ.length = k + 1)) := by
    intro γ hγ
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range] at hγ ⊢
    have hpos : 1 ≤ γ.length := by
      obtain ⟨h1, -, -⟩ := mem_pfrom.1 hγ.1
      rcases γ with _ | _
      · simp at h1
      · simp
    exact ⟨γ.length - 1, by omega, hγ.1, by omega⟩
  have hsum : ∑ k ∈ range (L + 1), ((pfrom G x).filter (fun γ => γ.length = k + 1)).card ≤
      ∑ k ∈ range (L + 1), (d + 1) * d ^ k := by
    refine Finset.sum_le_sum fun k _ => ?_
    rcases k with _ | k'
    · have h1 : (pfrom G x).filter (fun γ => γ.length = 1) ⊆ {[x]} := by
        intro γ hγ
        simp only [Finset.mem_filter, mem_pfrom, Finset.mem_singleton] at hγ ⊢
        rcases γ with _ | ⟨y, _ | _⟩ <;> simp at hγ
        simpa using hγ
      exact (Finset.card_le_card h1).trans (by simp)
    · exact (l8_pfrom_len2_card_le hdeg x k').trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (by omega) (Nat.le_succ k')))
  have hgeom : ∀ M : ℕ, ∑ k ∈ range (M + 1), d ^ k ≤ 2 * d ^ M := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ]
      have h1 : 2 * d ^ M ≤ d ^ (M + 1) := by
        rw [pow_succ]; nlinarith [Nat.one_le_pow M d (by omega)]
      have h2 : ∑ k ∈ range (M + 1), d ^ k + d ^ (M + 1) ≤ d ^ (M + 1) + d ^ (M + 1) :=
        Nat.add_le_add_right (ih.trans h1) _
      linarith
  calc ((pfrom G x).filter (fun γ => γ.length ≤ L + 1)).card
      ≤ ∑ k ∈ range (L + 1), ((pfrom G x).filter (fun γ => γ.length = k + 1)).card :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ k ∈ range (L + 1), (d + 1) * d ^ k := hsum
    _ = (d + 1) * ∑ k ∈ range (L + 1), d ^ k := (Finset.mul_sum _ _ _).symm
    _ ≤ (d + 1) * (2 * d ^ L) := Nat.mul_le_mul_left _ (hgeom L)
    _ = 2 * (d + 1) * d ^ L := by ring

private lemma l8_fwdPaths_card_le (hdeg : ∀ v, G.degree v ≤ d + 1) (a z : V) (k : ℕ) :
    (fwdPaths G a z k).card ≤ d ^ k := by
  induction k with
  | zero =>
    have hsub : fwdPaths G a z 0 ⊆ {[a, z]} := by
      intro γ hγ
      simp only [fwdPaths, Finset.mem_filter, mem_pfrom, Finset.mem_singleton] at hγ ⊢
      rcases γ with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp at hγ
      obtain ⟨⟨rfl, -, -⟩, -, rfl⟩ := hγ; rfl
    exact (Finset.card_le_card hsub).trans (by simp)
  | succ k ih =>
    set S := fwdPaths G a z k
    have hsub : fwdPaths G a z (k + 1) ⊆
        S.biUnion (fun β =>
          ((G.neighborFinset (β.getLastD a)).erase (β.getD k a)).image (fun w => β ++ [w])) := by
      intro γ hγ
      simp only [fwdPaths, Finset.mem_filter, mem_pfrom] at hγ
      obtain ⟨⟨h1, h2, h3⟩, hlen, h1'⟩ := hγ
      have hne : γ ≠ [] := by intro h; simp [h] at hlen
      have hdl_eq : γ.dropLast ++ [γ.getLast hne] = γ := List.dropLast_append_getLast hne
      have hdl_len : γ.dropLast.length = k + 2 := by simp [hlen]
      have hdl_mem : γ.dropLast ∈ S := by
        simp only [S, fwdPaths, Finset.mem_filter, mem_pfrom]
        refine ⟨⟨?_, h2.sublist (List.dropLast_sublist γ),
          h3.prefix (List.dropLast_prefix γ)⟩, hdl_len, ?_⟩
        · rcases γ with _ | ⟨u, _ | ⟨v, _ | _⟩⟩ <;> simp at h1 hlen ⊢; exact h1
        · rcases γ with _ | ⟨u, _ | ⟨v, _ | _⟩⟩ <;> simp at h1' hlen ⊢; exact h1'
      refine Finset.mem_biUnion.2 ⟨γ.dropLast, hdl_mem, Finset.mem_image.2 ⟨γ.getLast hne, ?_, hdl_eq⟩⟩
      rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset]
      have hch_app : (γ.dropLast ++ [γ.getLast hne]).IsChain G.Adj := hdl_eq.symm ▸ h3
      have hadj : G.Adj (γ.dropLast.getLastD a) (γ.getLast hne) := by
        have h := (List.isChain_append.1 hch_app).2.2
        have hne' : γ.dropLast ≠ [] := by intro he; simp [he] at hdl_len
        have h' := h (γ.dropLast.getLast hne') (List.getLast?_eq_some_getLast hne')
          (γ.getLast hne) rfl
        rwa [l8_getLastD_eq_getLast hne']
      refine ⟨?_, hadj⟩
      intro heq
      have hm : k < γ.dropLast.length := by omega
      have hmγ : k < γ.length := by omega
      have h1'' : γ.dropLast.getD k a = γ[k]'hmγ := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm, Option.getD_some,
          List.getElem_dropLast]
      rw [h1'', List.getLast_eq_getElem] at heq
      have hfin : (⟨γ.length - 1, by omega⟩ : Fin γ.length) = ⟨k, hmγ⟩ :=
        (List.nodup_iff_injective_getElem.1 h2) heq
      have : γ.length - 1 = k := congrArg Fin.val hfin
      omega
    calc (fwdPaths G a z (k + 1)).card
        ≤ ∑ β ∈ S, (((G.neighborFinset (β.getLastD a)).erase (β.getD k a)).image
            (fun w => β ++ [w])).card :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ β ∈ S, d := by
          refine Finset.sum_le_sum fun β hβ => Finset.card_image_le.trans ?_
          have hadj := l8_fwdPaths_last_adj hβ
          rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).2 hadj.symm),
            SimpleGraph.card_neighborFinset_eq_degree]
          have := hdeg (β.getLastD a); omega
      _ = S.card * d := by simp
      _ ≤ d ^ k * d := Nat.mul_le_mul_right d ih
      _ = d ^ (k + 1) := by ring

end ballsub

/-! ## 3. Leaf flip bound `[FWD-FLIP]` via `SCHeat.heat_H13_eps` -/

section fwdflip

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

private def l8_kid (u v : V) (h : ((G.neighborFinset v).erase u).card = d) (i : Fin d) : V :=
  ((Finset.equivFinOfCardEq h).symm i).1

private lemma l8_kid_mem (u v : V) (h : ((G.neighborFinset v).erase u).card = d) (i : Fin d) :
    l8_kid G d u v h i ∈ (G.neighborFinset v).erase u :=
  ((Finset.equivFinOfCardEq h).symm i).2

private lemma l8_kid_inj (u v : V) (h : ((G.neighborFinset v).erase u).card = d) :
    Function.Injective (l8_kid G d u v h) := by
  intro i j hij
  exact (Finset.equivFinOfCardEq h).symm.injective (Subtype.ext hij)

private lemma l8_prod_kid (u v : V) (h : ((G.neighborFinset v).erase u).card = d) (f : V → ℝ) :
    ∏ i : Fin d, f (l8_kid G d u v h i) = ∏ w ∈ (G.neighborFinset v).erase u, f w := by
  rw [← Finset.prod_coe_sort ((G.neighborFinset v).erase u)]
  exact Equiv.prod_comp (Finset.equivFinOfCardEq h).symm (fun x => f x.1)

private def l8_walkPair : V → V → List (Fin d) → V × V
  | u, v, [] => (u, v)
  | u, v, i :: rest =>
    if h : ((G.neighborFinset v).erase u).card = d then
      l8_walkPair v (l8_kid G d u v h i) rest
    else (u, v)

private def l8_walkPath : V → V → List (Fin d) → List V
  | u, v, [] => [u, v]
  | u, v, i :: rest =>
    if h : ((G.neighborFinset v).erase u).card = d then
      u :: l8_walkPath v (l8_kid G d u v h i) rest
    else [u, v]

private lemma l8_walkPair_snoc (u v : V) (γ : List (Fin d)) (i : Fin d)
    (h : ∀ pre, pre <+: γ →
      ((G.neighborFinset (l8_walkPair G d u v pre).2).erase (l8_walkPair G d u v pre).1).card = d) :
    l8_walkPair G d u v (γ ++ [i]) =
      ((l8_walkPair G d u v γ).2,
        l8_kid G d (l8_walkPair G d u v γ).1 (l8_walkPair G d u v γ).2 (h γ List.prefix_rfl) i) := by
  induction γ generalizing u v with
  | nil =>
    have h0 : ((G.neighborFinset v).erase u).card = d := h [] List.prefix_rfl
    simp only [List.nil_append, l8_walkPair, dif_pos h0]
  | cons j rest ih =>
    have h0 : ((G.neighborFinset v).erase u).card = d := h [] List.nil_prefix
    have hrest : ∀ pre, pre <+: rest →
        ((G.neighborFinset (l8_walkPair G d v (l8_kid G d u v h0 j) pre).2).erase
          (l8_walkPair G d v (l8_kid G d u v h0 j) pre).1).card = d := fun pre hpre => by
      have h' := h (j :: pre) (List.cons_prefix_cons.2 ⟨rfl, hpre⟩)
      have hp : l8_walkPair G d u v (j :: pre) =
          l8_walkPair G d v (l8_kid G d u v h0 j) pre := by
        simp only [l8_walkPair, dif_pos h0]
      have htr : ∀ p q : V × V, p = q →
          ((G.neighborFinset p.2).erase p.1).card = d →
          ((G.neighborFinset q.2).erase q.1).card = d := by rintro _ _ rfl; exact id
      exact htr _ _ hp h'
    have hih := ih v (l8_kid G d u v h0 j) hrest
    simp only [List.cons_append, l8_walkPair, dif_pos h0]
    exact hih

private lemma l8_walkPath_snoc (u v : V) (γ : List (Fin d)) (i : Fin d)
    (h : ∀ pre, pre <+: γ →
      ((G.neighborFinset (l8_walkPair G d u v pre).2).erase (l8_walkPair G d u v pre).1).card = d) :
    l8_walkPath G d u v (γ ++ [i]) =
      l8_walkPath G d u v γ ++
        [l8_kid G d (l8_walkPair G d u v γ).1 (l8_walkPair G d u v γ).2 (h γ List.prefix_rfl) i] := by
  induction γ generalizing u v with
  | nil =>
    have h0 : ((G.neighborFinset v).erase u).card = d := h [] List.prefix_rfl
    simp only [List.nil_append, l8_walkPath, l8_walkPair, dif_pos h0, List.cons_append,
      List.nil_append]
  | cons j rest ih =>
    have h0 : ((G.neighborFinset v).erase u).card = d := h [] List.nil_prefix
    have hrest : ∀ pre, pre <+: rest →
        ((G.neighborFinset (l8_walkPair G d v (l8_kid G d u v h0 j) pre).2).erase
          (l8_walkPair G d v (l8_kid G d u v h0 j) pre).1).card = d := fun pre hpre => by
      have h' := h (j :: pre) (List.cons_prefix_cons.2 ⟨rfl, hpre⟩)
      have hp : l8_walkPair G d u v (j :: pre) =
          l8_walkPair G d v (l8_kid G d u v h0 j) pre := by
        simp only [l8_walkPair, dif_pos h0]
      have htr : ∀ p q : V × V, p = q →
          ((G.neighborFinset p.2).erase p.1).card = d →
          ((G.neighborFinset q.2).erase q.1).card = d := by rintro _ _ rfl; exact id
      exact htr _ _ hp h'
    have hih := ih v (l8_kid G d u v h0 j) hrest
    simp only [List.cons_append, l8_walkPath, l8_walkPair, dif_pos h0]
    rw [hih]

private lemma l8_walkPath_props {a z : V} {s : ℕ} (hB : SCCutsPre.FullBall G d z s)
    (haz : G.Adj a z) :
    ∀ k ≤ s, ∀ (γ : List (Fin d)), γ.length ≤ k →
      l8_walkPath G d a z γ ∈ fwdPaths G a z γ.length ∧
      (l8_walkPath G d a z γ).getD γ.length a = (l8_walkPair G d a z γ).1 ∧
      (l8_walkPath G d a z γ).getLastD a = (l8_walkPair G d a z γ).2 ∧
      (γ.length < s →
        ((G.neighborFinset (l8_walkPair G d a z γ).2).erase (l8_walkPair G d a z γ).1).card = d) := by
  intro k
  induction k with
  | zero =>
    intro _ γ hγ
    have hnil : γ = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hγ)
    subst hnil
    have h0 : [a, z] ∈ fwdPaths G a z 0 := by rw [l8_fwdPaths_zero haz]; simp
    exact ⟨h0, rfl, rfl, fun hs => (l8_fwdPaths_step hB haz hs h0).2.2.1⟩
  | succ k ih =>
    intro hks γ hγ
    rcases Nat.lt_or_eq_of_le hγ with hlt | heq
    · exact ih (by omega) γ (by omega)
    · have hne : γ ≠ [] := by intro h; simp [h] at heq
      have hsplit : γ.dropLast ++ [γ.getLast hne] = γ := List.dropLast_append_getLast hne
      set δ := γ.dropLast
      set i := γ.getLast hne
      have hδlen : δ.length = k := by simp [δ, heq]
      have hpre : ∀ pre, pre <+: δ →
          ((G.neighborFinset (l8_walkPair G d a z pre).2).erase
            (l8_walkPair G d a z pre).1).card = d := fun pre hpre => by
        have hplen : pre.length ≤ k := (hpre.length_le).trans (by omega)
        exact (ih (by omega) pre hplen).2.2.2 (by omega)
      have hδ := ih (by omega) δ (by omega)
      have hstep := l8_fwdPaths_step hB haz (by omega : δ.length < s) hδ.1
      have hcardδ : ((G.neighborFinset (l8_walkPair G d a z δ).2).erase
          (l8_walkPair G d a z δ).1).card = d := hpre δ List.prefix_rfl
      have hpair := l8_walkPair_snoc G d a z δ i hpre
      have hpath := l8_walkPath_snoc G d a z δ i hpre
      rw [hsplit] at hpair hpath
      have hkid_mem : l8_kid G d (l8_walkPair G d a z δ).1 (l8_walkPair G d a z δ).2 hcardδ i ∈
          (G.neighborFinset ((l8_walkPath G d a z δ).getLastD a)).erase
            ((l8_walkPath G d a z δ).getD δ.length a) := by
        rw [hδ.2.1, hδ.2.2.1]
        exact l8_kid_mem G d _ _ hcardδ i
      obtain ⟨hmem', hu', hv'⟩ := hstep.2.2.2 _ hkid_mem
      have hγlen : γ.length = δ.length + 1 := by omega
      have hmemγ : l8_walkPath G d a z γ ∈ fwdPaths G a z γ.length := by
        rw [hpath, hγlen]; exact hmem'
      refine ⟨hmemγ, ?_, ?_, fun hlt' => ?_⟩
      · rw [hpath, hγlen, hu', hδ.2.2.1, hpair]
      · rw [hpath, hv', hpair]
      · have hst := l8_fwdPaths_step hB haz hlt' hmemγ
        have hu'' : (l8_walkPath G d a z γ).getD γ.length a = (l8_walkPair G d a z γ).1 := by
          rw [hpath, hγlen, hu', hδ.2.2.1, hpair]
        have hv'' : (l8_walkPath G d a z γ).getLastD a = (l8_walkPair G d a z γ).2 := by
          rw [hpath, hv', hpair]
        rw [← hu'', ← hv'']; exact hst.2.2.1

private lemma l8_walkPath_inj {a z : V} {s : ℕ} (hB : SCCutsPre.FullBall G d z s)
    (haz : G.Adj a z) :
    ∀ (k : ℕ), k ≤ s → ∀ (γ₁ γ₂ : List (Fin d)), γ₁.length = k → γ₂.length = k →
      l8_walkPath G d a z γ₁ = l8_walkPath G d a z γ₂ → γ₁ = γ₂ := by
  intro k
  induction k with
  | zero =>
    intro _ γ₁ γ₂ h1 h2 _
    rw [List.eq_nil_of_length_eq_zero h1, List.eq_nil_of_length_eq_zero h2]
  | succ k ih =>
    intro hks γ₁ γ₂ h1 h2 heq
    have hne1 : γ₁ ≠ [] := by intro h; simp [h] at h1
    have hne2 : γ₂ ≠ [] := by intro h; simp [h] at h2
    set δ₁ := γ₁.dropLast; set i₁ := γ₁.getLast hne1
    set δ₂ := γ₂.dropLast; set i₂ := γ₂.getLast hne2
    have hsp1 : δ₁ ++ [i₁] = γ₁ := List.dropLast_append_getLast hne1
    have hsp2 : δ₂ ++ [i₂] = γ₂ := List.dropLast_append_getLast hne2
    have hpre1 : ∀ pre, pre <+: δ₁ →
        ((G.neighborFinset (l8_walkPair G d a z pre).2).erase
          (l8_walkPair G d a z pre).1).card = d := fun pre hp =>
      (l8_walkPath_props G d hB haz k (by omega) pre (hp.length_le.trans (by simp [δ₁, h1]))).2.2.2
        (by have := hp.length_le; simp [δ₁, h1] at this; omega)
    have hpre2 : ∀ pre, pre <+: δ₂ →
        ((G.neighborFinset (l8_walkPair G d a z pre).2).erase
          (l8_walkPair G d a z pre).1).card = d := fun pre hp =>
      (l8_walkPath_props G d hB haz k (by omega) pre (hp.length_le.trans (by simp [δ₂, h2]))).2.2.2
        (by have := hp.length_le; simp [δ₂, h2] at this; omega)
    have hp1 := l8_walkPath_snoc G d a z δ₁ i₁ hpre1
    have hp2 := l8_walkPath_snoc G d a z δ₂ i₂ hpre2
    rw [hsp1] at hp1; rw [hsp2] at hp2
    rw [hp1, hp2] at heq
    have ⟨hpath_eq, hlast_eq⟩ := List.append_inj' heq (by simp)
    have hδeq : δ₁ = δ₂ := ih (by omega) δ₁ δ₂ (by simp [δ₁, h1]) (by simp [δ₂, h2]) hpath_eq
    have hlast_eq' : l8_kid G d (l8_walkPair G d a z δ₁).1 (l8_walkPair G d a z δ₁).2
        (hpre1 δ₁ List.prefix_rfl) i₁ =
      l8_kid G d (l8_walkPair G d a z δ₁).1 (l8_walkPair G d a z δ₁).2
        (hpre1 δ₁ List.prefix_rfl) i₂ := by
      simp only [List.cons.injEq, and_true] at hlast_eq
      have hcast : ∀ (x y : List (Fin d))
          (hx : ((G.neighborFinset (l8_walkPair G d a z x).2).erase (l8_walkPair G d a z x).1).card = d)
          (hy : ((G.neighborFinset (l8_walkPair G d a z y).2).erase (l8_walkPair G d a z y).1).card = d),
          x = y →
          l8_kid G d (l8_walkPair G d a z x).1 (l8_walkPair G d a z x).2 hx i₂ =
          l8_kid G d (l8_walkPair G d a z y).1 (l8_walkPair G d a z y).2 hy i₂ := by
        rintro x _ hx hy rfl; rfl
      exact hlast_eq.trans (hcast δ₂ δ₁ (hpre2 δ₂ List.prefix_rfl) (hpre1 δ₁ List.prefix_rfl) hδeq.symm)
    have hi_eq : i₁ = i₂ := l8_kid_inj G d _ _ (hpre1 δ₁ List.prefix_rfl) hlast_eq'
    rw [← hsp1, ← hsp2, hδeq, hi_eq]

private lemma l8_walkLab_inj {a z : V} {s : ℕ} (hB : SCCutsPre.FullBall G d z s)
    (haz : G.Adj a z) {γ₁ γ₂ : List (Fin d)} (h1 : γ₁.length = s) (h2 : γ₂.length = s)
    (heq : (l8_walkPair G d a z γ₁).2 = (l8_walkPair G d a z γ₂).2) : γ₁ = γ₂ := by
  have hp1 := l8_walkPath_props G d hB haz s le_rfl γ₁ (by omega)
  have hp2 := l8_walkPath_props G d hB haz s le_rfl γ₂ (by omega)
  obtain ⟨β₁, hb1_eq, hb1_mem, hb1_len, -, hb1_last⟩ := l8_fwdPaths_decomp hp1.1
  obtain ⟨β₂, hb2_eq, hb2_mem, hb2_len, -, hb2_last⟩ := l8_fwdPaths_decomp hp2.1
  have hβ_last : β₁.getLastD z = β₂.getLastD z := by
    rw [← hb1_last, ← hb2_last, hp1.2.2.1, hp2.2.2.1, heq]
  have hβ_eq : β₁ = β₂ := hB.2 β₁ hb1_mem β₂ hb2_mem (by omega) (by omega) hβ_last
  have hpath_eq : l8_walkPath G d a z γ₁ = l8_walkPath G d a z γ₂ := by
    rw [hb1_eq, hb2_eq, hβ_eq]
  exact l8_walkPath_inj G d hB haz s le_rfl γ₁ γ₂ h1 h2 hpath_eq

/-- All words of length `k` over `Fin d`. -/
private def l8_words (k : ℕ) : Finset (List (Fin d)) :=
  (univ : Finset (Fin k → Fin d)).image List.ofFn

private lemma l8_mem_words {k : ℕ} {γ : List (Fin d)} :
    γ ∈ l8_words d k ↔ γ.length = k := by
  simp only [l8_words, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨f, rfl⟩; simp
  · intro h
    refine ⟨fun i => γ[i.1]'(by omega), ?_⟩
    apply List.ext_get (by simp [h])
    intro n h1 h2; simp

/-- **[FWD-FLIP]** proved via `SCHeat.heat_H13_eps` and `SCHeat.tree_rec`. -/
private theorem l8_fwd_flip {d : ℕ} (hd : 2 ≤ d) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ (a z : V) (s : ℕ), G.Adj a z →
          SCCutsPre.FullBall G d z s → ∀ (σ : V → Bool) (y : V),
            |fwdOcc G d (Function.update σ y true) s a z -
                fwdOcc G d (Function.update σ y false) s a z| ≤
              if y ∈ fwdLeaves G a z s then C * (d : ℝ) ^ (-(1 - ε) * (s : ℝ)) else 0 := by
  intro ε hε
  obtain ⟨C13, hC13, hH13⟩ := SCHeat.heat_H13_eps hd (lamc_pos hd) 1 le_rfl 1 ε hε
  refine ⟨max C13 1, le_max_of_le_right zero_le_one,
    fun V _ _ G _ hdeg a z s haz hB σ y => ?_⟩
  rcases s with _ | s'
  · -- s = 0
    have hL0 : fwdLeaves G a z 0 = {z} := by
      simp [fwdLeaves, l8_fwdPaths_zero haz]
    rw [hL0]
    by_cases hyz : y = z
    · subst hyz
      simp only [Finset.mem_singleton, Nat.cast_zero, mul_zero, Real.rpow_zero, mul_one,
        fwdOcc, Function.update_self, spinR, ↓reduceIte, Bool.false_eq_true, sub_zero, abs_one]
      exact le_max_right _ _
    · split_ifs with h
      · exact absurd (Finset.mem_singleton.1 h) hyz
      · unfold fwdOcc spinR
        rw [Function.update_of_ne (Ne.symm hyz), Function.update_of_ne (Ne.symm hyz)]
        simp
  · -- s = s' + 1 ≥ 1
    set s := s' + 1
    set S : Finset (List (Fin d)) := (range s).biUnion (l8_words d)
    set P : Finset (List (Fin d)) := l8_words d s
    set lab : List (Fin d) → V := fun γ => (l8_walkPair G d a z γ).2
    set lam : List (Fin d) → ℝ := fun _ => lamc d
    have hmemS : ∀ γ, γ ∈ S ↔ γ.length < s := fun γ => by
      simp [S, l8_mem_words]
    have hmemP : ∀ γ, γ ∈ P ↔ γ.length = s := fun γ => l8_mem_words d
    have hPT : SCHeat.PinTree d (lamc d) S P lam := {
      root_mem := (hmemS []).2 (by simp [s])
      card_le := by simp
      disj := Finset.disjoint_left.2 fun γ h1 h2 => by
        rw [hmemS] at h1; rw [hmemP] at h2; omega
      pin_par := fun γ hγ => by
        rw [hmemP] at hγ
        refine ⟨by intro h; simp [h] at hγ, (hmemS _).2 (by simp [hγ, s])⟩
      branch := fun v _ => (Finset.card_filter_le _ _).trans (by simp)
      lam_lo := fun _ _ => le_rfl
      lam_hi := fun _ _ => le_rfl }
    have hbal : SCHeat.IsBalanced 1 S P := fun v _ γ hγ γ' hγ' _ _ => by
      rw [hmemP] at hγ hγ'; rw [hγ, hγ', one_mul]
    have hmult : SCHeat.MultBound 1 P lab := fun w => Finset.card_le_one.2 fun γ₁ h1 γ₂ h2 => by
      simp only [Finset.mem_filter, hmemP] at h1 h2
      exact l8_walkLab_inj G d hB haz h1.1 h2.1 (h1.2.trans h2.2.symm)
    have hcrit : SCHeat.IsCritReg d S P lam := ⟨fun _ _ _ => rfl, fun v hv => by
      rw [hmemS] at hv
      have : univ.filter (fun i : Fin d => v ++ [i] ∈ S ∪ P) = univ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
          Finset.mem_union, hmemS, hmemP, List.length_append, List.length_singleton]
        omega
      rw [this]; simp⟩
    -- Bridge: `predObs S P lab lam τ 1 0 = fwdOcc G d τ s a z`
    have hbridge : ∀ τ : V → Bool, SCHeat.predObs S P lab lam τ 1 0 = fwdOcc G d τ s a z := by
      intro τ
      -- Prove by induction on `k = s - γ.length` that for `γ.length < s`:
      -- `occMsg (pinS S P lab τ) lam γ = fwdOcc G d τ (s - γ.length) (walkPair γ).1 (walkPair γ).2`
      have hrec_eq : ∀ k : ℕ, 1 ≤ k → k ≤ s → ∀ γ : List (Fin d), γ.length + k = s →
          SCHeat.occMsg (SCHeat.pinS S P lab τ) lam γ =
            fwdOcc G d τ k (l8_walkPair G d a z γ).1 (l8_walkPair G d a z γ).2 := by
        intro k
        induction k with
        | zero => intro h1; omega
        | succ k ih =>
          intro _ hks γ hγlen
          have hγS : γ ∈ S := (hmemS γ).2 (by omega)
          have hpre : ∀ pre, pre <+: γ →
              ((G.neighborFinset (l8_walkPair G d a z pre).2).erase
                (l8_walkPair G d a z pre).1).card = d := fun pre hp =>
            (l8_walkPath_props G d hB haz s le_rfl pre (hp.length_le.trans (by omega))).2.2.2
              (by have := hp.length_le; omega)
          have hcard := hpre γ List.prefix_rfl
          have hsnoc : ∀ i : Fin d, l8_walkPair G d a z (γ ++ [i]) =
              ((l8_walkPair G d a z γ).2,
                l8_kid G d (l8_walkPair G d a z γ).1 (l8_walkPair G d a z γ).2 hcard i) :=
            fun i => l8_walkPair_snoc G d a z γ i hpre
          have hlam0 : ∀ v ∈ SCHeat.pinS S P lab τ, 0 ≤ lam v := fun _ _ => (lamc_pos hd).le
          rw [SCHeat.tree_rec (SCHeat.pinS S P lab τ) lam hlam0 γ]
          rcases k with _ | k'
          · -- k = 0 (so γ.length = s - 1, height 1)
            by_cases hpin : γ ∈ SCHeat.pinS S P lab τ
            · rw [if_pos hpin]
              have hno_child : ∀ i : Fin d, γ ++ [i] ∉ SCHeat.pinS S P lab τ := fun i hi => by
                have := (hmemS (γ ++ [i])).1 (Finset.mem_filter.1 hi).1
                simp at this; omega
              have hch0 : ∀ i : Fin d, SCHeat.occMsg (SCHeat.pinS S P lab τ) lam (γ ++ [i]) = 0 :=
                fun i => by rw [SCHeat.tree_rec _ _ hlam0 (γ ++ [i]), if_neg (hno_child i)]
              have hall_false : ∀ i : Fin d, τ (l8_kid G d (l8_walkPair G d a z γ).1
                  (l8_walkPair G d a z γ).2 hcard i) = false := fun i => by
                have hP : γ ++ [i] ∈ P := (hmemP _).2 (by simp; omega)
                have hdl : (γ ++ [i]).dropLast = γ := by simp
                have hf := (Finset.mem_filter.1 hpin).2 (γ ++ [i]) hP hdl
                simpa [lab, hsnoc i] using hf
              simp only [SCRP.parOcc, hch0, sub_zero, Finset.prod_const_one, mul_one, lam]
              simp only [fwdOcc]
              have hPr : ∏ w ∈ (G.neighborFinset (l8_walkPair G d a z γ).2).erase
                  (l8_walkPair G d a z γ).1, (1 - spinR τ w) = 1 := by
                rw [← l8_prod_kid G d _ _ hcard]
                refine Finset.prod_eq_one fun i _ => ?_
                simp [spinR, hall_false i]
              rw [hPr, mul_one]
            · rw [if_neg hpin]
              -- Some child in P has τ (lab (γ ++ [i])) = true
              simp only [SCHeat.pinS, Finset.mem_filter, hγS, true_and, not_forall] at hpin
              obtain ⟨δ, hδP, hδdl, hδt⟩ := hpin
              have hδlen : δ.length = s := (hmemP δ).1 hδP
              have hδne : δ ≠ [] := by intro h; simp [h] at hδlen
              set i : Fin d := δ.getLast hδne
              have hδeq : γ ++ [i] = δ := by rw [← hδdl]; exact List.dropLast_append_getLast hδne
              have htrue : τ (l8_kid G d (l8_walkPair G d a z γ).1
                  (l8_walkPair G d a z γ).2 hcard i) = true := by
                have : τ (lab (γ ++ [i])) ≠ false := by rwa [hδeq]
                have : τ (lab (γ ++ [i])) = true := Bool.eq_true_of_not_eq_false this
                simpa [lab, hsnoc i] using this
              simp only [fwdOcc]
              have hPr : ∏ w ∈ (G.neighborFinset (l8_walkPair G d a z γ).2).erase
                  (l8_walkPair G d a z γ).1, (1 - spinR τ w) = 0 := by
                rw [← l8_prod_kid G d _ _ hcard]
                refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
                simp [spinR, htrue]
              rw [hPr]; simp
          · -- k = k' + 1 ≥ 1 (so γ.length ≤ s - 2, γ is always in pinS)
            have hpin : γ ∈ SCHeat.pinS S P lab τ := by
              simp only [SCHeat.pinS, Finset.mem_filter, hγS, true_and]
              intro δ hδP hδdl
              have h1 := (hmemP δ).1 hδP
              have h2 := congrArg List.length hδdl
              simp at h2; omega
            rw [if_pos hpin]
            conv_rhs => unfold fwdOcc
            simp only [SCRP.parOcc, lam]
            have hprod : ∏ i : Fin d, (1 - SCHeat.occMsg (SCHeat.pinS S P lab τ) lam (γ ++ [i])) =
                ∏ w ∈ (G.neighborFinset (l8_walkPair G d a z γ).2).erase
                  (l8_walkPair G d a z γ).1,
                  (1 - fwdOcc G d τ (k' + 1) (l8_walkPair G d a z γ).2 w) := by
              rw [← l8_prod_kid G d _ _ hcard]
              refine Finset.prod_congr rfl fun i _ => ?_
              rw [ih (by omega) (by omega) (γ ++ [i]) (by simp; omega), hsnoc i]
            rw [hprod]
      have hpred : SCHeat.predObs S P lab lam τ 1 0 =
          SCHeat.occMsg (SCHeat.pinS S P lab τ) lam [] := by
        unfold SCHeat.predObs
        rw [SCHeat.hcE_linObs]
        simp [SCHeat.occMsg_nil]
      rw [hpred]
      simpa [l8_walkPair] using hrec_eq s (by omega) le_rfl [] (by simp)
    rw [← hbridge (Function.update σ y true), ← hbridge (Function.update σ y false)]
    have h13 := hH13 (Fin d) V S P lab lam hPT hbal hmult hcrit 1 0 (by simp) σ y
    refine h13.trans ?_
    by_cases hy : y ∈ fwdLeaves G a z s
    · rw [if_pos hy]
      have hcard_le : (P.filter (fun γ => lab γ = y)).card ≤ 1 := hmult y
      have hsum_le : ∑ γ ∈ P.filter (fun γ => lab γ = y),
          C13 * (d : ℝ) ^ (-(1 - ε) * (γ.length : ℝ)) ≤
          ((P.filter (fun γ => lab γ = y)).card : ℝ) *
            (C13 * (d : ℝ) ^ (-(1 - ε) * (s : ℝ))) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun γ hγ => ?_
        have hlen : γ.length = s := (hmemP γ).1 (Finset.mem_filter.1 hγ).1
        rw [hlen]
      have h1 : ((P.filter (fun γ => lab γ = y)).card : ℝ) ≤ 1 := by exact_mod_cast hcard_le
      have hpos : 0 ≤ (d : ℝ) ^ (-(1 - ε) * (s : ℝ)) := by positivity
      calc _ ≤ ((P.filter (fun γ => lab γ = y)).card : ℝ) *
              (C13 * (d : ℝ) ^ (-(1 - ε) * (s : ℝ))) := hsum_le
        _ ≤ 1 * (C13 * (d : ℝ) ^ (-(1 - ε) * (s : ℝ))) :=
            mul_le_mul_of_nonneg_right h1 (mul_nonneg hC13 hpos)
        _ = C13 * (d : ℝ) ^ (-(1 - ε) * (s : ℝ)) := one_mul _
        _ ≤ max C13 1 * (d : ℝ) ^ (-(1 - ε) * (s : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hpos
    · rw [if_neg hy]
      have hemp : P.filter (fun γ => lab γ = y) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro γ hγ heq
        apply hy
        have hlen := (hmemP γ).1 hγ
        have hp := l8_walkPath_props G d hB haz s le_rfl γ (by omega)
        simp only [fwdLeaves, Finset.mem_image]
        exact ⟨l8_walkPath G d a z γ, hlen ▸ hp.1, by rw [hp.2.2.1]; exact heq⟩
      rw [hemp, Finset.sum_empty]

end fwdflip

/-! ## 4. Covering numbers of linear images (`[COVER]`, large.md §5.2) -/

section cover

open MeasureTheory

/-- **[COVER]** (large.md §5.2): covering number of the image of the Euclidean unit ball under `T`. -/
private theorem l8_cover :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (T : Matrix κ ι ℝ) (a : ℝ), 0 < a →
        ∃ N : Finset (κ → ℝ), N.Nonempty ∧
          Real.log N.card ≤ C * (∑ i, ∑ j, T i j ^ 2) / a ^ 2 ∧
          ∀ u : ι → ℝ, ∑ j, u j ^ 2 ≤ 1 → ∃ y ∈ N, ∑ i, (T.mulVec u i - y i) ^ 2 ≤ a ^ 2 := by
  refine ⟨32, by norm_num, fun ι κ _ _ T a ha => ?_⟩
  classical
  set A : Matrix ι ι ℝ := Tᵀ * T with hAdef
  have hAherm : A.IsHermitian := by
    ext j k
    simp only [Matrix.conjTranspose_apply, star_trivial, hAdef, Matrix.mul_apply,
      Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  set b := hAherm.eigenvectorBasis with hbdef
  set μ := hAherm.eigenvalues with hμdef
  have hμ_eq : ∀ k : ι, μ k = ∑ i, (T.mulVec ⇑(b k) i) ^ 2 := fun k => by
    have hev : A.mulVec ⇑(b k) = μ k • ⇑(b k) := hAherm.mulVec_eigenvectorBasis k
    have hnorm : ∑ j, b k j * b k j = 1 := by
      have := CritFPTAS.I4.onb_ortho b k k; rwa [if_pos rfl] at this
    have h1 : (⇑(b k) : ι → ℝ) ⬝ᵥ (A.mulVec ⇑(b k)) = μ k := by
      rw [hev, dotProduct_smul, smul_eq_mul]
      change μ k * (∑ j, b k j * b k j) = μ k
      rw [hnorm, mul_one]
    have h2 : (⇑(b k) : ι → ℝ) ⬝ᵥ (A.mulVec ⇑(b k)) = ∑ i, (T.mulVec ⇑(b k) i) ^ 2 := by
      rw [hAdef, ← Matrix.mulVec_mulVec, dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.transpose_transpose]
      simp [dotProduct, sq]
    linarith
  have hμ0 : ∀ k : ι, 0 ≤ μ k := fun k => by
    rw [hμ_eq k]; exact Finset.sum_nonneg fun i _ => sq_nonneg _
  set s : ι → ℝ := fun k => Real.sqrt (μ k) with hsdef
  have hs0 : ∀ k, 0 ≤ s k := fun k => Real.sqrt_nonneg _
  have hssq : ∀ k, s k ^ 2 = μ k := fun k => Real.sq_sqrt (hμ0 k)
  have htr : ∑ k, s k ^ 2 = ∑ i, ∑ j, T i j ^ 2 := by
    calc ∑ k, s k ^ 2 = ∑ k, μ k := Finset.sum_congr rfl fun k _ => hssq k
      _ = Matrix.trace A := hAherm.trace_eq_sum_eigenvalues.symm
      _ = ∑ j, ∑ i, T i j ^ 2 := by
          simp only [Matrix.trace, Matrix.diag, hAdef, Matrix.mul_apply, Matrix.transpose_apply, sq]
      _ = ∑ i, ∑ j, T i j ^ 2 := Finset.sum_comm
  have hT_ortho : ∀ k l : ι, (T.mulVec ⇑(b k)) ⬝ᵥ (T.mulVec ⇑(b l)) =
      if k = l then s k ^ 2 else 0 := fun k l => by
    have h1 : (T.mulVec ⇑(b k)) ⬝ᵥ (T.mulVec ⇑(b l)) = (⇑(b k) : ι → ℝ) ⬝ᵥ (A.mulVec ⇑(b l)) := by
      symm
      rw [hAdef, ← Matrix.mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    rw [h1, hAherm.mulVec_eigenvectorBasis l, dotProduct_smul, smul_eq_mul]
    have ho : (⇑(b k) : ι → ℝ) ⬝ᵥ (⇑(b l) : ι → ℝ) = if k = l then 1 else 0 :=
      CritFPTAS.I4.onb_ortho b k l
    rw [ho]
    split_ifs with hkl
    · subst hkl; rw [mul_one, hssq]
    · simp
  have hT_expand : ∀ (d_coef : ι → ℝ),
      ∑ i, (∑ k, d_coef k * T.mulVec ⇑(b k) i) ^ 2 = ∑ k, d_coef k ^ 2 * s k ^ 2 := fun d_coef => by
    have hkey : ∀ k l : ι, ∑ i, (d_coef k * T.mulVec ⇑(b k) i) * (d_coef l * T.mulVec ⇑(b l) i) =
        d_coef k * d_coef l * (if k = l then s k ^ 2 else 0) := fun k l => by
      rw [← hT_ortho k l, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    calc ∑ i, (∑ k, d_coef k * T.mulVec ⇑(b k) i) ^ 2
        = ∑ i, ∑ k, ∑ l, (d_coef k * T.mulVec ⇑(b k) i) * (d_coef l * T.mulVec ⇑(b l) i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [sq, Finset.sum_mul_sum]
      _ = ∑ k, ∑ l, ∑ i, (d_coef k * T.mulVec ⇑(b k) i) * (d_coef l * T.mulVec ⇑(b l) i) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ = ∑ k, ∑ l, d_coef k * d_coef l * (if k = l then s k ^ 2 else 0) := by simp only [hkey]
      _ = ∑ k, d_coef k ^ 2 * s k ^ 2 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_eq_single k]
          · simp [sq]
          · intro l _ hlk; rw [if_neg hlk.symm, mul_zero]
          · simp
  set J : Finset ι := univ.filter (fun k => a / 2 < s k) with hJdef
  by_cases hJ : J.Nonempty
  · -- Nonempty kept subspace `JT = {k // k ∈ J}`
    let JT := {k : ι // k ∈ J}
    have : Nonempty JT := ⟨⟨hJ.choose, hJ.choose_spec⟩⟩
    have hsJ : ∀ j : JT, a / 2 < s j.1 := fun j => (Finset.mem_filter.1 j.2).2
    have hsJ_pos : ∀ j : JT, 0 < s j.1 := fun j => lt_trans (by positivity) (hsJ j)
    let E : Set (JT → ℝ) := {x | ∑ j : JT, (x j / s j.1) ^ 2 ≤ 1}
    have h0E : (0 : JT → ℝ) ∈ E := by simp [E]
    -- Finite grid covering `E` within squared distance `a^2 / 256`
    set K : ℕ := Fintype.card JT
    have hKpos : 0 < K := Fintype.card_pos
    have hKposR : (0 : ℝ) < K := Nat.cast_pos.2 hKpos
    set step : ℝ := a / (16 * (K : ℝ))
    have hstep : 0 < step := by positivity
    let Nj : JT → ℕ := fun j => Nat.ceil (s j.1 / step)
    let grid : Finset (JT → ℝ) :=
      (Fintype.piFinset fun j : JT => Finset.Icc (-(Nj j : ℤ)) (Nj j : ℤ)).image
        (fun z j => (z j : ℝ) * step)
    have hgrid_cov : ∀ x ∈ E, ∃ g ∈ grid, ∑ j : JT, (x j - g j) ^ 2 ≤ a ^ 2 / 256 := by
      intro x hx
      let z : JT → ℤ := fun j => ⌊x j / step⌋
      have hz_mem : z ∈ Fintype.piFinset fun j : JT => Finset.Icc (-(Nj j : ℤ)) (Nj j : ℤ) := by
        rw [Fintype.mem_piFinset]
        intro j
        rw [Finset.mem_Icc]
        have hxj : (x j / s j.1) ^ 2 ≤ 1 :=
          (Finset.single_le_sum (f := fun k : JT => (x k / s k.1) ^ 2)
            (fun k _ => sq_nonneg _) (Finset.mem_univ j)).trans hx
        have habs : |x j| ≤ s j.1 := by
          have h1 : |x j / s j.1| ≤ 1 := (sq_le_one_iff_abs_le_one _).1 hxj
          rw [abs_div, abs_of_pos (hsJ_pos j), div_le_one (hsJ_pos j)] at h1
          exact h1
        have hle1 : x j / step ≤ (Nj j : ℝ) :=
          (div_le_div_of_nonneg_right (abs_le.1 habs).2 hstep.le).trans (Nat.le_ceil _)
        have hle2 : -(Nj j : ℝ) ≤ x j / step := by
          have : -(s j.1 / step) ≤ x j / step := by
            rw [← neg_div]; exact div_le_div_of_nonneg_right (abs_le.1 habs).1 hstep.le
          linarith [Nat.le_ceil (s j.1 / step)]
        refine ⟨?_, ?_⟩
        · exact Int.le_floor.2 (by exact_mod_cast hle2)
        · exact Int.floor_le_iff.2 (by
            have : x j / step < (Nj j : ℝ) + 1 := by linarith
            simpa using this)
      refine ⟨fun j => (z j : ℝ) * step, Finset.mem_image.2 ⟨z, hz_mem, rfl⟩, ?_⟩
      have hcoord : ∀ j : JT, (x j - (z j : ℝ) * step) ^ 2 ≤ step ^ 2 := fun j => by
        have h1 : (z j : ℝ) ≤ x j / step := Int.floor_le _
        have h2 : x j / step < (z j : ℝ) + 1 := Int.lt_floor_add_one _
        have h3 : 0 ≤ x j - (z j : ℝ) * step := by
          have := (le_div_iff₀ hstep).1 h1; linarith
        have h4 : x j - (z j : ℝ) * step ≤ step := by
          have := (div_lt_iff₀ hstep).1 h2; linarith
        nlinarith
      calc ∑ j : JT, (x j - (z j : ℝ) * step) ^ 2
          ≤ ∑ _j : JT, step ^ 2 := Finset.sum_le_sum fun j _ => hcoord j
        _ = (K : ℝ) * step ^ 2 := by simp [K]
        _ = a ^ 2 / (256 * (K : ℝ)) := by simp only [step]; field_simp; ring
        _ ≤ a ^ 2 / 256 := by
            refine div_le_div_of_nonneg_left (sq_nonneg a) (by norm_num) ?_
            have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hKpos
            linarith
    let Ghit : Finset (JT → ℝ) := grid.filter (fun g => ∃ x ∈ E, ∑ j : JT, (x j - g j) ^ 2 ≤ a ^ 2 / 256)
    let rep : (JT → ℝ) → (JT → ℝ) := fun g =>
      if h : ∃ x ∈ E, ∑ j : JT, (x j - g j) ^ 2 ≤ a ^ 2 / 256 then h.choose else 0
    have hrep : ∀ g ∈ Ghit, rep g ∈ E ∧ ∑ j : JT, (rep g j - g j) ^ 2 ≤ a ^ 2 / 256 := by
      intro g hg
      have hex : ∃ x ∈ E, ∑ j : JT, (x j - g j) ^ 2 ≤ a ^ 2 / 256 := (Finset.mem_filter.1 hg).2
      simpa [rep, dif_pos hex] using hex.choose_spec
    let Cand : Finset (JT → ℝ) := Ghit.image rep
    have hCandE : ∀ z ∈ Cand, z ∈ E := by
      intro z hz
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hz
      exact (hrep g hg).1
    have hCand_cov : ∀ x ∈ E, ∃ z ∈ Cand, ∑ j : JT, (x j - z j) ^ 2 ≤ a ^ 2 / 64 := by
      intro x hx
      obtain ⟨g, hg, hxg⟩ := hgrid_cov x hx
      have hg' : g ∈ Ghit := Finset.mem_filter.2 ⟨hg, x, hx, hxg⟩
      refine ⟨rep g, Finset.mem_image.2 ⟨g, hg', rfl⟩, ?_⟩
      have hrg := (hrep g hg').2
      calc ∑ j : JT, (x j - rep g j) ^ 2
          ≤ ∑ j : JT, (2 * (x j - g j) ^ 2 + 2 * (rep g j - g j) ^ 2) :=
            Finset.sum_le_sum fun j _ => by nlinarith [sq_nonneg ((x j - g j) + (rep g j - g j))]
        _ = 2 * ∑ j : JT, (x j - g j) ^ 2 + 2 * ∑ j : JT, (rep g j - g j) ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ 2 * (a ^ 2 / 256) + 2 * (a ^ 2 / 256) := by linarith
        _ = a ^ 2 / 64 := by ring
    -- Maximal `(a/4)`-separated subset `M ⊆ Cand`
    let Sep : Finset (Finset (JT → ℝ)) := Cand.powerset.filter
      (fun S => ∀ x ∈ S, ∀ y ∈ S, x ≠ y → a ^ 2 / 16 < ∑ j : JT, (x j - y j) ^ 2)
    have hSep_ne : Sep.Nonempty := ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.empty_subset _),
      fun _ h => absurd h (Finset.notMem_empty _)⟩⟩
    obtain ⟨M, hM_mem, hM_max⟩ := Finset.exists_max_image Sep Finset.card hSep_ne
    have hM_sub : M ⊆ Cand := Finset.mem_powerset.1 (Finset.mem_filter.1 hM_mem).1
    have hM_sep : ∀ x ∈ M, ∀ y ∈ M, x ≠ y → a ^ 2 / 16 < ∑ j : JT, (x j - y j) ^ 2 :=
      (Finset.mem_filter.1 hM_mem).2
    have hM_cov : ∀ x ∈ E, ∃ y ∈ M, ∑ j : JT, (x j - y j) ^ 2 ≤ a ^ 2 / 4 := by
      intro x hx
      obtain ⟨z, hzC, hxz⟩ := hCand_cov x hx
      have hzy : ∃ y ∈ M, ∑ j : JT, (z j - y j) ^ 2 ≤ a ^ 2 / 16 := by
        by_cases hzM : z ∈ M
        · exact ⟨z, hzM, by simp; positivity⟩
        · by_contra hno
          push Not at hno
          have hins : insert z M ∈ Sep := by
            refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.insert_subset hzC hM_sub), ?_⟩
            intro u hu v hv huv
            rcases Finset.mem_insert.1 hu with rfl | huM <;>
            rcases Finset.mem_insert.1 hv with rfl | hvM
            · exact absurd rfl huv
            · exact hno v hvM
            · have := hno u huM
              have e : ∑ j : JT, (u j - v j) ^ 2 = ∑ j : JT, (v j - u j) ^ 2 :=
                Finset.sum_congr rfl fun j _ => by ring
              rwa [e]
            · exact hM_sep u huM v hvM huv
          have hle := hM_max (insert z M) hins
          rw [Finset.card_insert_of_notMem hzM] at hle
          omega
      obtain ⟨y, hyM, hzy'⟩ := hzy
      refine ⟨y, hyM, ?_⟩
      calc ∑ j : JT, (x j - y j) ^ 2
          ≤ ∑ j : JT, (2 * (x j - z j) ^ 2 + 2 * (z j - y j) ^ 2) :=
            Finset.sum_le_sum fun j _ => by nlinarith [sq_nonneg ((x j - z j) - (z j - y j))]
        _ = 2 * ∑ j : JT, (x j - z j) ^ 2 + 2 * ∑ j : JT, (z j - y j) ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ 2 * (a ^ 2 / 64) + 2 * (a ^ 2 / 16) := by linarith
        _ ≤ a ^ 2 / 4 := by nlinarith
    have hM_ne : M.Nonempty := by
      obtain ⟨y, hy, -⟩ := hM_cov 0 h0E; exact ⟨y, hy⟩
    -- Volume packing bound for `M` on `JT → ℝ`
    set r : ℝ := a / 8
    have hr : 0 < r := by positivity
    let B : (JT → ℝ) → Set (JT → ℝ) := fun x => {y | ∑ j : JT, (y j - x j) ^ 2 < r ^ 2}
    have hB_open : ∀ x, IsOpen (B x) := fun x =>
      isOpen_lt (continuous_finsetSum _ fun j _ =>
        ((continuous_apply j).sub continuous_const).pow 2) continuous_const
    have hB_meas : ∀ x, MeasurableSet (B x) := fun x => (hB_open x).measurableSet
    have hB_trans : ∀ x, volume (B x) = volume (B 0) := fun x => by
      have heq : B x = (fun y : JT → ℝ => -x + y) ⁻¹' B 0 := by
        ext y
        simp only [B, Set.mem_ofPred_eq, Set.mem_preimage, Pi.add_apply, Pi.neg_apply, Pi.zero_apply,
          sub_zero]
        exact Iff.of_eq (congrArg (· < r ^ 2) (Finset.sum_congr rfl fun j _ => by ring))
      rw [heq]
      exact MeasureTheory.measure_preimage_add volume (-x) (B 0)
    have hB0_pos : 0 < volume (B 0) :=
      (hB_open 0).measure_pos volume ⟨0, by simp [B, sq_pos_of_pos hr]⟩
    have hB0_lt : volume (B 0) < ⊤ := by
      have hsub : B 0 ⊆ Metric.ball (0 : JT → ℝ) r := by
        intro y hy
        rw [Metric.mem_ball, dist_pi_lt_iff hr]
        intro j
        rw [Real.dist_eq, Pi.zero_apply, sub_zero]
        change ∑ k : JT, (y k - 0) ^ 2 < r ^ 2 at hy
        simp only [sub_zero] at hy
        have hsq : y j ^ 2 < r ^ 2 := lt_of_le_of_lt
          (Finset.single_le_sum (f := fun k : JT => y k ^ 2) (fun k _ => sq_nonneg _)
            (Finset.mem_univ j)) hy
        nlinarith [sq_abs (y j), abs_nonneg (y j)]
      exact (measure_mono hsub).trans_lt measure_ball_lt_top
    have hB_disj : Set.PairwiseDisjoint (M : Set (JT → ℝ)) B := by
      intro x hx y hy hxy
      rw [Function.onFun, Set.disjoint_left]
      intro z hzx hzy
      have hsep := hM_sep x hx y hy hxy
      have htri : ∑ j : JT, (x j - y j) ^ 2 ≤
          2 * ∑ j : JT, (z j - x j) ^ 2 + 2 * ∑ j : JT, (z j - y j) ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ => by nlinarith [sq_nonneg ((z j - x j) + (z j - y j))]
      have hzx' : ∑ j : JT, (z j - x j) ^ 2 < r ^ 2 := hzx
      have hzy' : ∑ j : JT, (z j - y j) ^ 2 < r ^ 2 := hzy
      have hr4 : 4 * r ^ 2 = a ^ 2 / 16 := by simp only [r]; ring
      linarith
    let D : (JT → ℝ) →ₗ[ℝ] (JT → ℝ) :=
      Matrix.toLin' (Matrix.diagonal (fun j : JT => 16 * s j.1 / a))
    have hB_sub : (⋃ x ∈ M, B x) ⊆ D '' B 0 := by
      intro y hy
      simp only [Set.mem_iUnion] at hy
      obtain ⟨x, hxM, hyx⟩ := hy
      have hxE : x ∈ E := hCandE x (hM_sub hxM)
      let v : JT → ℝ := fun j => y j / (16 * s j.1 / a)
      refine ⟨v, ?_, ?_⟩
      · show ∑ j : JT, (v j - 0) ^ 2 < r ^ 2
        have hv1 : ∑ j : JT, (v j - 0) ^ 2 = (a / 16) ^ 2 * ∑ j : JT, (y j / s j.1) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hne1 : s j.1 ≠ 0 := (hsJ_pos j).ne'
          have hne2 : a ≠ 0 := ha.ne'
          simp only [v, sub_zero]
          field_simp
        have hys : ∑ j : JT, (y j / s j.1) ^ 2 < 4 := by
          have h1 : ∑ j : JT, (y j / s j.1) ^ 2 ≤
              2 * ∑ j : JT, (x j / s j.1) ^ 2 + 2 * ∑ j : JT, ((y j - x j) / s j.1) ^ 2 := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun j _ => ?_
            have : y j / s j.1 = x j / s j.1 + (y j - x j) / s j.1 := by ring
            rw [this]; nlinarith [sq_nonneg (x j / s j.1 - (y j - x j) / s j.1)]
          have h2 : ∑ j : JT, ((y j - x j) / s j.1) ^ 2 ≤ (4 / a ^ 2) * ∑ j : JT, (y j - x j) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun j _ => ?_
            have hsj : a / 2 < s j.1 := hsJ j
            have hsq_le : (a / 2) ^ 2 ≤ s j.1 ^ 2 := by nlinarith
            have hinv : (s j.1 ^ 2)⁻¹ ≤ 4 / a ^ 2 := by
              rw [inv_le_iff_one_le_mul₀ (sq_pos_of_pos (hsJ_pos j))]
              rw [div_mul_eq_mul_div, one_le_div (sq_pos_of_pos ha)]
              nlinarith
            rw [div_pow, div_eq_mul_inv]
            nlinarith [sq_nonneg (y j - x j)]
          have hyx' : ∑ j : JT, (y j - x j) ^ 2 < a ^ 2 / 64 := by
            have : r ^ 2 = a ^ 2 / 64 := by simp only [r]; ring
            rwa [← this]
          have h3 : (4 / a ^ 2) * ∑ j : JT, (y j - x j) ^ 2 < 1 / 16 := by
            have hpos : 0 < 4 / a ^ 2 := by positivity
            calc (4 / a ^ 2) * ∑ j : JT, (y j - x j) ^ 2
                < (4 / a ^ 2) * (a ^ 2 / 64) := mul_lt_mul_of_pos_left hyx' hpos
              _ = 1 / 16 := by field_simp; ring
          have hxE' : ∑ j : JT, (x j / s j.1) ^ 2 ≤ 1 := hxE
          linarith
        rw [hv1]
        have hr2 : r ^ 2 = (a / 16) ^ 2 * 4 := by simp only [r]; ring
        rw [hr2]
        exact mul_lt_mul_of_pos_left hys (by positivity)
      · ext j
        simp only [D, Matrix.toLin'_apply, Matrix.mulVec_diagonal, v]
        have := hsJ_pos j
        have hne : 16 * s j.1 / a ≠ 0 := by positivity
        exact mul_div_cancel₀ _ hne
    have hdet : LinearMap.det D = ∏ j : JT, (16 * s j.1 / a) := by
      simp [D, LinearMap.det_toLin', Matrix.det_diagonal]
    have hdet_pos : 0 < LinearMap.det D := by
      rw [hdet]; exact Finset.prod_pos fun j _ => by have := hsJ_pos j; positivity
    have hvol_le : (M.card : ENNReal) * volume (B 0) ≤
        ENNReal.ofReal (LinearMap.det D) * volume (B 0) := by
      calc (M.card : ENNReal) * volume (B 0)
          = ∑ x ∈ M, volume (B x) := by
            rw [Finset.sum_congr rfl fun x _ => hB_trans x, Finset.sum_const, nsmul_eq_mul]
        _ = volume (⋃ x ∈ M, B x) :=
            (measure_biUnion_finset hB_disj (fun x _ => hB_meas x)).symm
        _ ≤ volume (D '' B 0) := measure_mono hB_sub
        _ = ENNReal.ofReal |LinearMap.det D| * volume (B 0) := volume.addHaar_image_linearMap D (B 0)
        _ = ENNReal.ofReal (LinearMap.det D) * volume (B 0) := by rw [abs_of_pos hdet_pos]
    have hcard_enn : (M.card : ENNReal) ≤ ENNReal.ofReal (LinearMap.det D) :=
      (ENNReal.mul_le_mul_iff_left hB0_pos.ne' hB0_lt.ne).1 hvol_le
    have hcard_le : (M.card : ℝ) ≤ ∏ j : JT, (16 * s j.1 / a) := by
      rw [← hdet]
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcard_enn
      simpa [ENNReal.toReal_ofReal hdet_pos.le] using this
    have hlogM : Real.log M.card ≤ 32 * (∑ i, ∑ j, T i j ^ 2) / a ^ 2 := by
      have hMpos : (0 : ℝ) < M.card := Nat.cast_pos.2 hM_ne.card_pos
      have hlog1 : Real.log M.card ≤ ∑ j : JT, Real.log (16 * s j.1 / a) := by
        calc Real.log M.card ≤ Real.log (∏ j : JT, (16 * s j.1 / a)) :=
              Real.log_le_log hMpos hcard_le
          _ = ∑ j : JT, Real.log (16 * s j.1 / a) :=
              Real.log_prod fun j _ => by have := hsJ_pos j; positivity
      have hterm : ∀ j : JT, Real.log (16 * s j.1 / a) ≤ 32 * (s j.1 ^ 2 / a ^ 2) := fun j => by
        set t : ℝ := s j.1 / a
        have ht : 1 / 2 < t := by rw [lt_div_iff₀ ha]; linarith [hsJ j]
        have h1 : Real.log (16 * t) ≤ 16 * t := by
          have := Real.log_le_sub_one_of_pos (by positivity : 0 < 16 * t); linarith
        have h2 : 16 * t ≤ 32 * t ^ 2 := by nlinarith
        have e1 : 16 * s j.1 / a = 16 * t := by simp only [t]; ring
        have e2 : s j.1 ^ 2 / a ^ 2 = t ^ 2 := by simp only [t]; ring
        rw [e1, e2]; linarith
      calc Real.log M.card ≤ ∑ j : JT, 32 * (s j.1 ^ 2 / a ^ 2) :=
            hlog1.trans (Finset.sum_le_sum fun j _ => hterm j)
        _ = 32 * (∑ j : JT, s j.1 ^ 2) / a ^ 2 := by
            rw [← Finset.mul_sum, ← Finset.sum_div]; ring
        _ = 32 * (∑ k ∈ J, s k ^ 2) / a ^ 2 := by
            congr 2
            exact Finset.sum_coe_sort J (fun k => s k ^ 2)
        _ ≤ 32 * (∑ k : ι, s k ^ 2) / a ^ 2 := by
            refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
              (Finset.sum_le_univ_sum_of_nonneg fun k => sq_nonneg _) (by norm_num)) (sq_nonneg a)
        _ = 32 * (∑ i, ∑ j, T i j ^ 2) / a ^ 2 := by rw [htr]
    -- Lift `M` to `κ → ℝ` via `Φ`
    let Φ : (JT → ℝ) → (κ → ℝ) := fun y i =>
      ∑ j : JT, (y j / s j.1) * T.mulVec ⇑(b j.1) i
    let N : Finset (κ → ℝ) := M.image Φ
    refine ⟨N, hM_ne.image Φ, ?_, ?_⟩
    · have hNpos : (0 : ℝ) < N.card := Nat.cast_pos.2 (hM_ne.image Φ).card_pos
      have hNle : (N.card : ℝ) ≤ M.card := by exact_mod_cast Finset.card_image_le
      exact (Real.log_le_log hNpos hNle).trans hlogM
    · intro u hu
      let c : ι → ℝ := fun k => ∑ j, b k j * u j
      have hcsq : ∑ k, c k ^ 2 ≤ 1 := by
        rwa [CritFPTAS.I4.onb_parseval b u]
      have hTu : ∀ i, T.mulVec u i = ∑ k, c k * T.mulVec ⇑(b k) i := fun i => by
        simp only [Matrix.mulVec, dotProduct]
        conv_lhs =>
          arg 2; ext j
          rw [CritFPTAS.I4.onb_expand b u j]
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by
          simp only [c]; ring
      let xu : JT → ℝ := fun j => c j.1 * s j.1
      have hxuE : xu ∈ E := by
        show ∑ j : JT, (c j.1 * s j.1 / s j.1) ^ 2 ≤ 1
        have e : ∑ j : JT, (c j.1 * s j.1 / s j.1) ^ 2 = ∑ k ∈ J, c k ^ 2 := by
          rw [← Finset.sum_coe_sort J (fun k => c k ^ 2)]
          exact Finset.sum_congr rfl fun j _ => by rw [mul_div_cancel_right₀ _ (hsJ_pos j).ne']
        rw [e]
        exact (Finset.sum_le_univ_sum_of_nonneg fun k => sq_nonneg _).trans hcsq
      obtain ⟨y, hyM, hxy⟩ := hM_cov xu hxuE
      refine ⟨Φ y, Finset.mem_image.2 ⟨y, hyM, rfl⟩, ?_⟩
      let d_coef : ι → ℝ := fun k => if h : k ∈ J then c k - y ⟨k, h⟩ / s k else c k
      have hdiff : ∀ i, T.mulVec u i - Φ y i = ∑ k, d_coef k * T.mulVec ⇑(b k) i := fun i => by
        rw [hTu i]
        have hΦ : Φ y i = ∑ k, (if h : k ∈ J then y ⟨k, h⟩ / s k else 0) * T.mulVec ⇑(b k) i := by
          symm
          calc ∑ k, (if h : k ∈ J then y ⟨k, h⟩ / s k else 0) * T.mulVec ⇑(b k) i
              = ∑ k, if h : k ∈ J then (y ⟨k, h⟩ / s k) * T.mulVec ⇑(b k) i else 0 :=
                Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
            _ = ∑ k ∈ univ.filter (· ∈ J),
                  if h : k ∈ J then (y ⟨k, h⟩ / s k) * T.mulVec ⇑(b k) i else 0 := by
                rw [Finset.sum_filter]
                exact Finset.sum_congr rfl fun k _ => by split_ifs <;> rfl
            _ = ∑ k ∈ J, if h : k ∈ J then (y ⟨k, h⟩ / s k) * T.mulVec ⇑(b k) i else 0 := by
                rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
            _ = ∑ j : JT, (y j / s j.1) * T.mulVec ⇑(b j.1) i := by
                rw [← Finset.sum_coe_sort J]
                dsimp only [JT]
                exact Finset.sum_congr rfl fun j _ => by simp [j.2]
        rw [hΦ, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ => by
          by_cases hk : k ∈ J <;> simp [d_coef, hk]; ring
      have hexp : ∑ i, (T.mulVec u i - Φ y i) ^ 2 = ∑ k, d_coef k ^ 2 * s k ^ 2 := by
        simp only [hdiff]; exact hT_expand d_coef
      rw [hexp, ← Finset.sum_filter_add_sum_filter_not univ (· ∈ J)]
      have hpart1 : ∑ k ∈ univ.filter (· ∈ J), d_coef k ^ 2 * s k ^ 2 =
          ∑ j : JT, (xu j - y j) ^ 2 := by
        rw [Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_coe_sort J]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [d_coef, dif_pos j.2, xu]
        have hne : s j.1 ≠ 0 := (hsJ_pos j).ne'
        field_simp
      have hpart2 : ∑ k ∈ univ.filter (fun k => k ∉ J), d_coef k ^ 2 * s k ^ 2 ≤ a ^ 2 / 4 := by
        calc ∑ k ∈ univ.filter (fun k => k ∉ J), d_coef k ^ 2 * s k ^ 2
            = ∑ k ∈ univ.filter (fun k => k ∉ J), c k ^ 2 * s k ^ 2 :=
              Finset.sum_congr rfl fun k hk => by simp [d_coef, (Finset.mem_filter.1 hk).2]
          _ ≤ ∑ k ∈ univ.filter (fun k => k ∉ J), c k ^ 2 * (a / 2) ^ 2 := by
              refine Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
              have hnot : ¬ a / 2 < s k := by
                have := (Finset.mem_filter.1 hk).2
                simpa [hJdef] using this
              have hle : s k ≤ a / 2 := not_lt.1 hnot
              nlinarith [hs0 k]
          _ = (a / 2) ^ 2 * ∑ k ∈ univ.filter (fun k => k ∉ J), c k ^ 2 := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => mul_comm _ _
          _ ≤ (a / 2) ^ 2 * 1 := mul_le_mul_of_nonneg_left
              ((Finset.sum_le_univ_sum_of_nonneg fun k => sq_nonneg _).trans hcsq) (sq_nonneg _)
          _ = a ^ 2 / 4 := by ring
      rw [hpart1]; nlinarith [sq_nonneg a]
  · -- `J = ∅`: every singular value is `≤ a / 2`, so `N = {0}` works
    rw [Finset.not_nonempty_iff_eq_empty] at hJ
    refine ⟨{0}, Finset.singleton_nonempty 0, ?_, ?_⟩
    · simp only [Finset.card_singleton, Nat.cast_one, Real.log_one]
      have hnn : 0 ≤ ∑ i, ∑ j, T i j ^ 2 :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
      positivity
    · intro u hu
      refine ⟨0, Finset.mem_singleton_self 0, ?_⟩
      let c : ι → ℝ := fun k => ∑ j, b k j * u j
      have hcsq : ∑ k, c k ^ 2 ≤ 1 := by rwa [CritFPTAS.I4.onb_parseval b u]
      have hTu : ∀ i, T.mulVec u i - (0 : κ → ℝ) i = ∑ k, c k * T.mulVec ⇑(b k) i := fun i => by
        simp only [Pi.zero_apply, sub_zero, Matrix.mulVec, dotProduct]
        conv_lhs =>
          arg 2; ext j
          rw [CritFPTAS.I4.onb_expand b u j]
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by
          simp only [c]; ring
      simp only [hTu, hT_expand]
      calc ∑ k, c k ^ 2 * s k ^ 2
          ≤ ∑ k, c k ^ 2 * (a / 2) ^ 2 := by
            refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            have hk : k ∉ J := by rw [hJ]; exact Finset.notMem_empty k
            have hle : s k ≤ a / 2 := not_lt.1 (by simpa [hJdef] using hk)
            nlinarith [hs0 k]
        _ = (a / 2) ^ 2 * ∑ k, c k ^ 2 := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => mul_comm _ _
        _ ≤ (a / 2) ^ 2 * 1 := mul_le_mul_of_nonneg_left hcsq (sq_nonneg _)
        _ ≤ a ^ 2 := by nlinarith

end cover

/-! ## 5. Deterministic evolution approximation (`[L10]`, large.md §5.2) -/

section l10

private lemma l8_proj_orth_sq {P : Type} [Fintype P] [DecidableEq P] (Pj : Matrix P P ℝ)
    (hT : Pj.transpose = Pj) (hId : Pj * Pj = Pj) (x : P → ℝ) :
    ∑ p, x p ^ 2 = ∑ p, (Pj.mulVec x p) ^ 2 + ∑ p, ((1 - Pj).mulVec x p) ^ 2 := by
  have hcross : (Pj.mulVec x) ⬝ᵥ ((1 - Pj).mulVec x) = 0 := by
    rw [dotProduct_comm, dotProduct_mulVec, ← hT, vecMul_transpose, hT,
      Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, hId, sub_self, Matrix.zero_mulVec,
      zero_dotProduct]
  have hadd : ∀ p, x p = Pj.mulVec x p + (1 - Pj).mulVec x p := fun p => by
    simp [Matrix.sub_mulVec, Matrix.one_mulVec]
  calc ∑ p, x p ^ 2
      = ∑ p, (Pj.mulVec x p + (1 - Pj).mulVec x p) ^ 2 :=
        Finset.sum_congr rfl fun p _ => by rw [hadd p]
    _ = ∑ p, (Pj.mulVec x p) ^ 2 + ∑ p, ((1 - Pj).mulVec x p) ^ 2 +
          2 * ((Pj.mulVec x) ⬝ᵥ ((1 - Pj).mulVec x)) := by
        simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun p _ => by ring
    _ = ∑ p, (Pj.mulVec x p) ^ 2 + ∑ p, ((1 - Pj).mulVec x p) ^ 2 := by rw [hcross]; ring

private lemma l8_proj_le_sq {P : Type} [Fintype P] [DecidableEq P] (Pj : Matrix P P ℝ)
    (hT : Pj.transpose = Pj) (hId : Pj * Pj = Pj) (x : P → ℝ) :
    ∑ p, (Pj.mulVec x p) ^ 2 ≤ ∑ p, x p ^ 2 := by
  have h := l8_proj_orth_sq Pj hT hId x
  have hnn : 0 ≤ ∑ p, ((1 - Pj).mulVec x p) ^ 2 := Finset.sum_nonneg fun p _ => sq_nonneg _
  linarith

private lemma l8_one_sub_proj_le_sq {P : Type} [Fintype P] [DecidableEq P] (Pj : Matrix P P ℝ)
    (hT : Pj.transpose = Pj) (hId : Pj * Pj = Pj) (x : P → ℝ) :
    ∑ p, ((1 - Pj).mulVec x p) ^ 2 ≤ ∑ p, x p ^ 2 := by
  have h := l8_proj_orth_sq Pj hT hId x
  have hnn : 0 ≤ ∑ p, (Pj.mulVec x p) ^ 2 := Finset.sum_nonneg fun p _ => sq_nonneg _
  linarith

private lemma l8_sqrt_sum_add_le {P : Type} [Fintype P] (u v : P → ℝ) :
    Real.sqrt (∑ p, (u p + v p) ^ 2) ≤ Real.sqrt (∑ p, u p ^ 2) + Real.sqrt (∑ p, v p ^ 2) := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt univ u v
  have h0u : 0 ≤ ∑ p, u p ^ 2 := Finset.sum_nonneg fun p _ => sq_nonneg _
  have h0v : 0 ≤ ∑ p, v p ^ 2 := Finset.sum_nonneg fun p _ => sq_nonneg _
  have hsq : ∑ p, (u p + v p) ^ 2 ≤ (Real.sqrt (∑ p, u p ^ 2) + Real.sqrt (∑ p, v p ^ 2)) ^ 2 := by
    have e1 : ∑ p, (u p + v p) ^ 2 = ∑ p, u p ^ 2 + ∑ p, v p ^ 2 + 2 * ∑ p, u p * v p := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ => by ring
    have e2 : (Real.sqrt (∑ p, u p ^ 2) + Real.sqrt (∑ p, v p ^ 2)) ^ 2 =
        ∑ p, u p ^ 2 + ∑ p, v p ^ 2 + 2 * (Real.sqrt (∑ p, u p ^ 2) * Real.sqrt (∑ p, v p ^ 2)) := by
      rw [add_sq, Real.sq_sqrt h0u, Real.sq_sqrt h0v]; ring
    linarith
  exact Real.sqrt_le_iff.2 ⟨by positivity, hsq⟩

private lemma l8_sqrt_sum_finset_le {P α : Type} [Fintype P] (S : Finset α) (f : α → P → ℝ) :
    Real.sqrt (∑ p, (∑ k ∈ S, f k p) ^ 2) ≤ ∑ k ∈ S, Real.sqrt (∑ p, f k p ^ 2) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (l8_sqrt_sum_add_le (f a) (fun p => ∑ k ∈ s, f k p)).trans (add_le_add le_rfl ih)

/-- **[L10]** (large.md §5.2): deterministic error bound for the projected nonlinear evolution. -/
private theorem l8_l10 :
    ∀ (ρ ρ₁ Cρ : ℝ), 0 ≤ ρ → ρ < ρ₁ → ρ₁ < 1 → 0 ≤ Cρ →
      ∃ L₀ C : ℝ, 0 < L₀ ∧ 0 ≤ C ∧
        ∀ (P : Type) [Fintype P] [DecidableEq P] (Q Pj : Matrix P P ℝ) (Nf : ℝ → ℝ) (Lip a : ℝ),
          0 ≤ Lip → Lip ≤ L₀ → 0 ≤ a →
          (∀ x : P → ℝ, ∑ p, (Q.mulVec x p) ^ 2 ≤ ∑ p, x p ^ 2) →
          Pj.transpose = Pj → Pj * Pj = Pj → Q * Pj = Pj * Q * Pj →
          (∀ (j : ℕ) (x : P → ℝ),
            ∑ p, (Matrix.mulVec (((1 - Pj) * Q * (1 - Pj)) ^ j) x) p ^ 2 ≤
              (Cρ * ρ ^ j) ^ 2 * ∑ p, x p ^ 2) →
          (∀ t t' : ℝ, |Nf t - Nf t'| ≤ Lip * |t - t'|) →
          ∀ (ℓ : ℕ) (z zh y : ℕ → P → ℝ),
            (∀ j, z (j + 1) = fun p => -(Q.mulVec (z j) p) + Nf (Q.mulVec (z j) p)) →
            (∀ j, Pj.mulVec (y j) = y j) →
            (∀ j ≤ ℓ, ∑ p, (Pj.mulVec (z j) p - y j p) ^ 2 ≤ a ^ 2) →
            zh 0 = y 0 →
            (∀ j, zh (j + 1) = fun p => y (j + 1) p +
              (1 - Pj).mulVec (fun q => -(Q.mulVec (zh j) q) + Nf (Q.mulVec (zh j) q)) p) →
            ∑ p, (z ℓ p - zh ℓ p) ^ 2 ≤ C * (ρ₁ ^ (2 * ℓ) * ∑ p, z 0 p ^ 2 + a ^ 2) := by
  intro ρ ρ₁ Cρ hρ0 hρ1 hρ1_lt hCρ
  set L₀ : ℝ := (ρ₁ - ρ) / (4 * (Cρ + 1))
  set M₁ : ℝ := 2 * max Cρ 1
  have hL₀ : 0 < L₀ := div_pos (by linarith) (by positivity)
  have hM₁ : 2 ≤ M₁ := by simp only [M₁]; linarith [le_max_right Cρ 1]
  have hCρM : Cρ ≤ M₁ / 2 := by simp only [M₁]; linarith [le_max_left Cρ 1]
  refine ⟨L₀, 2 * M₁ ^ 2 + 3, hL₀, by positivity,
    fun P _ _ Q Pj Nf Lip a hLip0 hLipL ha hQ hPjT hPjId hQPj hApow hNf ℓ z zh y hz hy hyz hzh0 hzh => ?_⟩
  set A : Matrix P P ℝ := (1 - Pj) * Q * (1 - Pj) with hAdef
  have h1PjId : (1 - Pj) * (1 - Pj) = 1 - Pj := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hPjId, sub_self, sub_zero]
  have hPj1Pj : Pj * (1 - Pj) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hPjId, sub_self]
  have h1PjQ : (1 - Pj) * Q = A := by
    rw [hAdef, Matrix.mul_sub, Matrix.mul_one]
    have h0 : (1 - Pj) * Q * Pj = 0 := by
      calc (1 - Pj) * Q * Pj
          = Q * Pj - Pj * (Q * Pj) := by rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul, Matrix.mul_assoc]
        _ = Pj * Q * Pj - Pj * (Pj * Q * Pj) := by rw [hQPj]
        _ = Pj * Q * Pj - (Pj * Pj) * Q * Pj := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hPjId, sub_self]
    rw [h0, sub_zero]
  have hPj_zh : ∀ j, Pj.mulVec (zh j) = y j := fun j => by
    cases j with
    | zero => rw [hzh0, hy 0]
    | succ j =>
      rw [hzh j]
      change Pj.mulVec (y (j + 1) + (1 - Pj).mulVec _) = y (j + 1)
      rw [Matrix.mulVec_add, hy (j + 1), Matrix.mulVec_mulVec, hPj1Pj, Matrix.zero_mulVec, add_zero]
  let dvec : ℕ → P → ℝ := fun j p => z j p - zh j p
  let evec : ℕ → P → ℝ := fun j => (1 - Pj).mulVec (dvec j)
  let rvec : ℕ → P → ℝ := fun j p => Nf (Q.mulVec (z j) p) - Nf (Q.mulVec (zh j) p)
  have hPj_d : ∀ j, Pj.mulVec (dvec j) = fun p => Pj.mulVec (z j) p - y j p := fun j => by
    change Pj.mulVec (z j - zh j) = _
    rw [Matrix.mulVec_sub, hPj_zh j]; rfl
  have h1Pj_y : ∀ j, (1 - Pj).mulVec (y j) = 0 := fun j => by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hy j, sub_self]
  have he_step : ∀ j, evec (j + 1) = -(A.mulVec (evec j)) + (1 - Pj).mulVec (rvec j) := fun j => by
    have hdiff : dvec (j + 1) =
        (fun p => -(Q.mulVec (dvec j) p) + rvec j p) - y (j + 1) +
        Pj.mulVec (fun q => -(Q.mulVec (zh j) q) + Nf (Q.mulVec (zh j) q)) := by
      funext p
      simp only [dvec, hz j, hzh j, rvec, Pi.add_apply, Pi.sub_apply, Matrix.sub_mulVec,
        Matrix.one_mulVec]
      have hQd : Q.mulVec (z j - zh j) p = Q.mulVec (z j) p - Q.mulVec (zh j) p := by
        rw [Matrix.mulVec_sub]; rfl
      change -(Q.mulVec (z j) p) + Nf (Q.mulVec (z j) p) -
          (y (j + 1) p + (-(Q.mulVec (zh j) p) + Nf (Q.mulVec (zh j) p) -
            Pj.mulVec (fun q => -(Q.mulVec (zh j) q) + Nf (Q.mulVec (zh j) q)) p)) =
        -(Q.mulVec (z j - zh j) p) + (Nf (Q.mulVec (z j) p) - Nf (Q.mulVec (zh j) p)) -
          y (j + 1) p + Pj.mulVec (fun q => -(Q.mulVec (zh j) q) + Nf (Q.mulVec (zh j) q)) p
      rw [hQd]; ring
    have h1Pj_Pj : (1 - Pj) * Pj = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hPjId, sub_self]
    have hA1Pj : A * (1 - Pj) = A := by rw [hAdef, Matrix.mul_assoc, h1PjId]
    simp only [evec]
    rw [hdiff, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_mulVec, h1Pj_Pj,
      Matrix.zero_mulVec, add_zero, h1Pj_y (j + 1), sub_zero]
    change (1 - Pj).mulVec (-(Q.mulVec (dvec j)) + rvec j) = _
    rw [Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_mulVec, h1PjQ, ← hA1Pj,
      ← Matrix.mulVec_mulVec, hA1Pj]
  -- Unroll `evec j`
  have he_unroll : ∀ j, evec j =
      ((-A) ^ j).mulVec (evec 0) +
        ∑ k ∈ range j, ((-A) ^ (j - 1 - k)).mulVec ((1 - Pj).mulVec (rvec k)) := by
    intro j
    induction j with
    | zero => simp [Matrix.one_mulVec]
    | succ j ih =>
      rw [he_step j, ih, Matrix.mulVec_add, neg_add, Finset.sum_range_succ, Nat.add_sub_cancel,
        Nat.sub_self, pow_zero, Matrix.one_mulVec]
      have hterm1 : -(A.mulVec (((-A) ^ j).mulVec (evec 0))) = ((-A) ^ (j + 1)).mulVec (evec 0) := by
        rw [pow_succ', Matrix.neg_mul, Matrix.neg_mulVec, Matrix.mulVec_mulVec]
      have hterm2 : -(A.mulVec (∑ k ∈ range j, ((-A) ^ (j - 1 - k)).mulVec ((1 - Pj).mulVec (rvec k)))) =
          ∑ k ∈ range j, ((-A) ^ (j - k)).mulVec ((1 - Pj).mulVec (rvec k)) := by
        rw [Matrix.mulVec_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkj : k < j := Finset.mem_range.1 hk
        have hexp : j - k = (j - 1 - k) + 1 := by omega
        rw [hexp, pow_succ', Matrix.neg_mul, Matrix.neg_mulVec, Matrix.mulVec_mulVec]
      rw [hterm1, hterm2]
      ext p; simp only [Pi.add_apply, Finset.sum_apply]; ring
  -- Euclidean norm `D j = √(∑ p, evec j p ^ 2)`
  let D : ℕ → ℝ := fun j => Real.sqrt (∑ p, evec j p ^ 2)
  let Z0 : ℝ := Real.sqrt (∑ p, z 0 p ^ 2)
  have hZ0 : 0 ≤ Z0 := Real.sqrt_nonneg _
  have hD0 : D 0 ≤ Z0 := by
    have he0 : evec 0 = (1 - Pj).mulVec (z 0) := by
      change (1 - Pj).mulVec (z 0 - zh 0) = _
      rw [hzh0, Matrix.mulVec_sub, h1Pj_y 0, sub_zero]
    rw [show D 0 = Real.sqrt (∑ p, evec 0 p ^ 2) from rfl, he0]
    exact Real.sqrt_le_sqrt (l8_one_sub_proj_le_sq Pj hPjT hPjId (z 0))
  have hApow_neg : ∀ (m : ℕ) (x : P → ℝ),
      Real.sqrt (∑ p, (((-A) ^ m).mulVec x p) ^ 2) ≤ Cρ * ρ ^ m * Real.sqrt (∑ p, x p ^ 2) := by
    intro m x
    have heq : ∑ p, (((-A) ^ m).mulVec x p) ^ 2 = ∑ p, ((A ^ m).mulVec x p) ^ 2 := by
      have hm : (-A) ^ m = (-1 : ℝ) ^ m • A ^ m := by
        rw [← neg_one_smul ℝ A, smul_pow]
      rw [hm, Matrix.smul_mulVec]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
      rw [← pow_mul, mul_comm m 2, pow_mul, neg_one_sq, one_pow, one_mul]
    rw [heq]
    have h1 := hApow m x
    have h2 : Real.sqrt ((Cρ * ρ ^ m) ^ 2 * ∑ p, x p ^ 2) =
        Cρ * ρ ^ m * Real.sqrt (∑ p, x p ^ 2) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hCρ (pow_nonneg hρ0 m))]
    rw [← h2]; exact Real.sqrt_le_sqrt h1
  have hr_norm : ∀ k ≤ ℓ, Real.sqrt (∑ p, ((1 - Pj).mulVec (rvec k) p) ^ 2) ≤ Lip * (D k + a) := by
    intro k hk
    have h1 : ∑ p, ((1 - Pj).mulVec (rvec k) p) ^ 2 ≤ ∑ p, rvec k p ^ 2 :=
      l8_one_sub_proj_le_sq Pj hPjT hPjId (rvec k)
    have h2 : ∑ p, rvec k p ^ 2 ≤ Lip ^ 2 * ∑ p, (Q.mulVec (dvec k) p) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p _ => ?_
      have hL := hNf (Q.mulVec (z k) p) (Q.mulVec (zh k) p)
      have hQd : Q.mulVec (dvec k) p = Q.mulVec (z k) p - Q.mulVec (zh k) p := by
        change Q.mulVec (z k - zh k) p = _; rw [Matrix.mulVec_sub]; rfl
      rw [hQd]
      have hsq : |rvec k p| ^ 2 ≤ (Lip * |Q.mulVec (z k) p - Q.mulVec (zh k) p|) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hL 2
      simpa [rvec, mul_pow, sq_abs] using hsq
    have h3 : ∑ p, (Q.mulVec (dvec k) p) ^ 2 ≤ ∑ p, dvec k p ^ 2 := hQ (dvec k)
    have h4 : ∑ p, dvec k p ^ 2 ≤ (D k + a) ^ 2 := by
      rw [l8_proj_orth_sq Pj hPjT hPjId (dvec k), hPj_d k]
      have hb := hyz k hk
      have hDnn : 0 ≤ D k := Real.sqrt_nonneg _
      have hesq : ∑ p, ((1 - Pj).mulVec (dvec k) p) ^ 2 = D k ^ 2 :=
        (Real.sq_sqrt (Finset.sum_nonneg fun p _ => sq_nonneg _)).symm
      rw [hesq]
      nlinarith
    calc Real.sqrt (∑ p, ((1 - Pj).mulVec (rvec k) p) ^ 2)
        ≤ Real.sqrt (Lip ^ 2 * (D k + a) ^ 2) :=
          Real.sqrt_le_sqrt (h1.trans (h2.trans (mul_le_mul_of_nonneg_left (h3.trans h4) (sq_nonneg Lip))))
      _ = Lip * (D k + a) := by
          rw [← mul_pow, Real.sqrt_sq (mul_nonneg hLip0 (add_nonneg (Real.sqrt_nonneg _) ha))]
  -- Strong induction: `D j ≤ M₁ * ρ₁ ^ j * Z0 + a` for all `j ≤ ℓ`
  have hD_bound : ∀ j ≤ ℓ, D j ≤ M₁ * ρ₁ ^ j * Z0 + a := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hjℓ
      rcases j with _ | j'
      · simp only [pow_zero, mul_one]
        nlinarith [hD0, hM₁, hZ0, ha]
      · have hstep_rec : D (j' + 1) ≤ Cρ * ρ ^ (j' + 1) * Z0 +
            ∑ k ∈ range (j' + 1), Cρ * ρ ^ (j' - k) * (Lip * (D k + a)) := by
          have hu := he_unroll (j' + 1)
          have htri := l8_sqrt_sum_add_le (((-A) ^ (j' + 1)).mulVec (evec 0))
            (fun p => ∑ k ∈ range (j' + 1), ((-A) ^ (j' - k)).mulVec ((1 - Pj).mulVec (rvec k)) p)
          have heq : D (j' + 1) = Real.sqrt (∑ p,
              (((-A) ^ (j' + 1)).mulVec (evec 0) p +
                ∑ k ∈ range (j' + 1), ((-A) ^ (j' - k)).mulVec ((1 - Pj).mulVec (rvec k)) p) ^ 2) := by
            simp only [D, hu, Pi.add_apply, Finset.sum_apply, Nat.add_sub_cancel]
          rw [heq]
          refine htri.trans (add_le_add ?_ ?_)
          · exact (hApow_neg (j' + 1) (evec 0)).trans
              (mul_le_mul_of_nonneg_left hD0 (mul_nonneg hCρ (pow_nonneg hρ0 _)))
          · refine (l8_sqrt_sum_finset_le (range (j' + 1)) _).trans (Finset.sum_le_sum fun k hk => ?_)
            have hkj : k ≤ j' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
            exact (hApow_neg (j' - k) _).trans
              (mul_le_mul_of_nonneg_left (hr_norm k (by omega)) (mul_nonneg hCρ (pow_nonneg hρ0 _)))
        have hρ1_pos : 0 < ρ₁ := lt_of_le_of_lt hρ0 hρ1
        have hgeom1 : ∑ k ∈ range (j' + 1), ρ ^ (j' - k) * ρ₁ ^ k ≤ ρ₁ ^ (j' + 1) / (ρ₁ - ρ) := by
          have hrat0 : 0 ≤ ρ / ρ₁ := div_nonneg hρ0 hρ1_pos.le
          have hrat1 : ρ / ρ₁ < 1 := (div_lt_one hρ1_pos).2 hρ1
          have hrew : ∑ k ∈ range (j' + 1), ρ ^ (j' - k) * ρ₁ ^ k =
              ρ₁ ^ j' * ∑ k ∈ range (j' + 1), (ρ / ρ₁) ^ (j' - k) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k hk => ?_
            have hkj : k ≤ j' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
            rw [div_pow]
            have hsplit : ρ₁ ^ j' = ρ₁ ^ (j' - k) * ρ₁ ^ k := by
              rw [← pow_add, Nat.sub_add_cancel hkj]
            rw [hsplit]
            field_simp [pow_ne_zero _ hρ1_pos.ne']
          have hrev : ∑ k ∈ range (j' + 1), (ρ / ρ₁) ^ (j' - k) =
              ∑ m ∈ range (j' + 1), (ρ / ρ₁) ^ m :=
            Finset.sum_range_reflect (fun m => (ρ / ρ₁) ^ m) (j' + 1)
          rw [hrew, hrev]
          calc ρ₁ ^ j' * ∑ m ∈ range (j' + 1), (ρ / ρ₁) ^ m
              ≤ ρ₁ ^ j' * (1 / (1 - ρ / ρ₁)) :=
                mul_le_mul_of_nonneg_left (l8_geom_range_le hrat0 hrat1 _) (pow_nonneg hρ1_pos.le _)
            _ = ρ₁ ^ (j' + 1) / (ρ₁ - ρ) := by
                have hne : ρ₁ - ρ ≠ 0 := by linarith
                rw [pow_succ]; field_simp [hρ1_pos.ne', hne]
        have hgeom2 : ∑ k ∈ range (j' + 1), ρ ^ (j' - k) ≤ 1 / (1 - ρ) := by
          have hrev : ∑ k ∈ range (j' + 1), ρ ^ (j' - k) = ∑ m ∈ range (j' + 1), ρ ^ m :=
            Finset.sum_range_reflect (fun m => ρ ^ m) (j' + 1)
          rw [hrev]
          exact l8_geom_range_le hρ0 (lt_trans hρ1 hρ1_lt) (j' + 1)
        have hsum_bd : ∑ k ∈ range (j' + 1), Cρ * ρ ^ (j' - k) * (Lip * (D k + a)) ≤
            (Cρ * Lip * M₁ * Z0) * (ρ₁ ^ (j' + 1) / (ρ₁ - ρ)) + (2 * Cρ * Lip * a) * (1 / (1 - ρ)) := by
          have hpt : ∀ k ∈ range (j' + 1), Cρ * ρ ^ (j' - k) * (Lip * (D k + a)) ≤
              (Cρ * Lip * M₁ * Z0) * (ρ ^ (j' - k) * ρ₁ ^ k) + (2 * Cρ * Lip * a) * ρ ^ (j' - k) := by
            intro k hk
            have hkj : k < j' + 1 := Finset.mem_range.1 hk
            have hDk := ih k hkj (by omega)
            have hnn : 0 ≤ Cρ * ρ ^ (j' - k) * Lip := mul_nonneg (mul_nonneg hCρ (pow_nonneg hρ0 _)) hLip0
            calc Cρ * ρ ^ (j' - k) * (Lip * (D k + a))
                = (Cρ * ρ ^ (j' - k) * Lip) * (D k + a) := by ring
              _ ≤ (Cρ * ρ ^ (j' - k) * Lip) * (M₁ * ρ₁ ^ k * Z0 + 2 * a) :=
                  mul_le_mul_of_nonneg_left (by linarith) hnn
              _ = _ := by ring
          calc ∑ k ∈ range (j' + 1), Cρ * ρ ^ (j' - k) * (Lip * (D k + a))
              ≤ ∑ k ∈ range (j' + 1),
                  ((Cρ * Lip * M₁ * Z0) * (ρ ^ (j' - k) * ρ₁ ^ k) +
                    (2 * Cρ * Lip * a) * ρ ^ (j' - k)) := Finset.sum_le_sum hpt
            _ = (Cρ * Lip * M₁ * Z0) * ∑ k ∈ range (j' + 1), ρ ^ (j' - k) * ρ₁ ^ k +
                  (2 * Cρ * Lip * a) * ∑ k ∈ range (j' + 1), ρ ^ (j' - k) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            _ ≤ _ := add_le_add
                (mul_le_mul_of_nonneg_left hgeom1 (by positivity))
                (mul_le_mul_of_nonneg_left hgeom2 (by positivity))
        have hCL1 : Cρ * Lip / (ρ₁ - ρ) ≤ 1 / 2 := by
          rw [div_le_iff₀ (by linarith : 0 < ρ₁ - ρ)]
          have h1 : Cρ * Lip ≤ Cρ * L₀ := mul_le_mul_of_nonneg_left hLipL hCρ
          have hC0 : Cρ + 1 ≠ 0 := by linarith
          have h2 : Cρ * L₀ = (Cρ / (Cρ + 1)) * ((ρ₁ - ρ) / 4) := by
            simp only [L₀]; field_simp
          have h3 : Cρ / (Cρ + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
          have h4 : (Cρ / (Cρ + 1)) * ((ρ₁ - ρ) / 4) ≤ 1 * ((ρ₁ - ρ) / 4) :=
            mul_le_mul_of_nonneg_right h3 (by linarith)
          linarith
        have hCL2 : 2 * Cρ * Lip / (1 - ρ) ≤ 1 := by
          rw [div_le_one (by linarith)]
          have h1 : 2 * Cρ * Lip ≤ 2 * Cρ * L₀ := mul_le_mul_of_nonneg_left hLipL (by positivity)
          have hC0 : Cρ + 1 ≠ 0 := by linarith
          have h2 : 2 * Cρ * L₀ = (Cρ / (Cρ + 1)) * ((ρ₁ - ρ) / 2) := by
            simp only [L₀]; field_simp; ring
          have h3 : Cρ / (Cρ + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
          have h4 : (Cρ / (Cρ + 1)) * ((ρ₁ - ρ) / 2) ≤ 1 * ((ρ₁ - ρ) / 2) :=
            mul_le_mul_of_nonneg_right h3 (by linarith)
          linarith
        have hpartA : (Cρ * Lip * M₁ * Z0) * (ρ₁ ^ (j' + 1) / (ρ₁ - ρ)) ≤
            (M₁ / 2) * ρ₁ ^ (j' + 1) * Z0 := by
          have e : (Cρ * Lip * M₁ * Z0) * (ρ₁ ^ (j' + 1) / (ρ₁ - ρ)) =
              (Cρ * Lip / (ρ₁ - ρ)) * (M₁ * ρ₁ ^ (j' + 1) * Z0) := by ring
          rw [e]
          have hnn : 0 ≤ M₁ * ρ₁ ^ (j' + 1) * Z0 := by positivity
          nlinarith
        have hpartB : (2 * Cρ * Lip * a) * (1 / (1 - ρ)) ≤ a := by
          have e : (2 * Cρ * Lip * a) * (1 / (1 - ρ)) = (2 * Cρ * Lip / (1 - ρ)) * a := by ring
          rw [e]; nlinarith
        have hinit : Cρ * ρ ^ (j' + 1) * Z0 ≤ (M₁ / 2) * ρ₁ ^ (j' + 1) * Z0 := by
          have hp : ρ ^ (j' + 1) ≤ ρ₁ ^ (j' + 1) := pow_le_pow_left₀ hρ0 hρ1.le _
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hCρM hp (pow_nonneg hρ0 _) (by linarith)) hZ0
        linarith
  have hDℓ := hD_bound ℓ le_rfl
  rw [show (∑ p, (z ℓ p - zh ℓ p) ^ 2) = ∑ p, dvec ℓ p ^ 2 from rfl,
    l8_proj_orth_sq Pj hPjT hPjId (dvec ℓ), hPj_d ℓ]
  have hbℓ := hyz ℓ le_rfl
  have heℓ : ∑ p, ((1 - Pj).mulVec (dvec ℓ) p) ^ 2 = D ℓ ^ 2 :=
    (Real.sq_sqrt (Finset.sum_nonneg fun p _ => sq_nonneg _)).symm
  rw [heℓ]
  have hZ0sq : Z0 ^ 2 = ∑ p, z 0 p ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun p _ => sq_nonneg _)
  have hDsq : D ℓ ^ 2 ≤ 2 * M₁ ^ 2 * (ρ₁ ^ (2 * ℓ) * ∑ p, z 0 p ^ 2) + 2 * a ^ 2 := by
    have hDnn : 0 ≤ D ℓ := Real.sqrt_nonneg _
    have h1 : D ℓ ^ 2 ≤ (M₁ * ρ₁ ^ ℓ * Z0 + a) ^ 2 := pow_le_pow_left₀ hDnn hDℓ 2
    have h2 : (M₁ * ρ₁ ^ ℓ * Z0 + a) ^ 2 ≤ 2 * (M₁ * ρ₁ ^ ℓ * Z0) ^ 2 + 2 * a ^ 2 := by
      nlinarith [sq_nonneg (M₁ * ρ₁ ^ ℓ * Z0 - a)]
    have h3 : (M₁ * ρ₁ ^ ℓ * Z0) ^ 2 = M₁ ^ 2 * (ρ₁ ^ (2 * ℓ) * ∑ p, z 0 p ^ 2) := by
      rw [mul_pow, mul_pow, hZ0sq, ← pow_mul, mul_comm ℓ 2]; ring
    linarith
  have hnn : 0 ≤ ρ₁ ^ (2 * ℓ) * ∑ p, z 0 p ^ 2 :=
    mul_nonneg (pow_nonneg (lt_of_le_of_lt hρ0 hρ1).le _) (Finset.sum_nonneg fun p _ => sq_nonneg _)
  nlinarith [sq_nonneg a]

end l10

open scoped Classical

/-! ## 6. Port operator `portQ`, nonlinear evolution `φ`, and sandwich invariance -/

section evolution

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}

private lemma l8_portQ_mulVec (hd : 2 ≤ d) (σs : Walks.SlotLabel G d)
    (x : V × Fin (d + 1) → ℝ) (q : V × Fin (d + 1)) :
    (portQ G d σs *ᵥ x) q = (d : ℝ)⁻¹ * ∑ r ∈ univ.erase q.2, x (σs.jmap (q.1, r)) := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have h1 := Walks.Cop_mulVec_port (by omega : 1 ≤ d) (σs.Jm *ᵥ x) q
  have h2 : (portQ G d σs *ᵥ x) q = (Walks.Cop (Walks.portU V d) (1 / d) (1 + 1 / d) *ᵥ (σs.Jm *ᵥ x)) q := by
    unfold portQ; rw [Matrix.mulVec_mulVec]
  rw [← h2] at h1
  have hsum : (∑ r : Fin (d + 1), (σs.Jm *ᵥ x) (q.1, r)) - (σs.Jm *ᵥ x) q =
      ∑ r ∈ univ.erase q.2, x (σs.jmap (q.1, r)) := by
    have hsub := Finset.sum_erase_eq_sub (s := (univ : Finset (Fin (d + 1))))
      (f := fun r => (σs.Jm *ᵥ x) (q.1, r)) (Finset.mem_univ q.2)
    rw [← hsub]
    exact Finset.sum_congr rfl fun r _ => σs.Jm_mulVec x (q.1, r)
  rw [hsum] at h1
  calc (portQ G d σs *ᵥ x) q = (d : ℝ)⁻¹ * ((d : ℝ) * (portQ G d σs *ᵥ x) q) := by
        rw [← mul_assoc, inv_mul_cancel₀ hd0, one_mul]
    _ = (d : ℝ)⁻¹ * ∑ r ∈ univ.erase q.2, x (σs.jmap (q.1, r)) := by rw [h1]

private lemma l8_portQ_sum_aux {V : Type} [Fintype V] {d : ℕ} (hd : 2 ≤ d)
    (f : V × Fin (d + 1) → ℝ) :
    (∑ q : V × Fin (d + 1), (d : ℝ)⁻¹ * ∑ r ∈ univ.erase q.2, f (q.1, r) ^ 2) =
      ∑ q : V × Fin (d + 1), f q ^ 2 := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hsum_abs : ∀ g : Fin (d + 1) → ℝ,
      ∑ r0 : Fin (d + 1), ∑ r ∈ univ.erase r0, g r = (d : ℝ) * ∑ r : Fin (d + 1), g r := fun g => by
    have he : ∀ r0 : Fin (d + 1),
        ∑ r ∈ univ.erase r0, g r = (∑ r : Fin (d + 1), g r) - g r0 :=
      fun r0 => Finset.sum_erase_eq_sub (Finset.mem_univ r0)
    rw [Finset.sum_congr rfl (fun r0 _ => he r0), Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, add_mul,
      one_mul, add_sub_cancel_right]
  rw [← Finset.mul_sum]
  rw [Fintype.sum_prod_type (fun q : V × Fin (d + 1) => ∑ r ∈ univ.erase q.2, f (q.1, r) ^ 2)]
  rw [Finset.sum_congr rfl (fun v _ => hsum_abs (fun r => f (v, r) ^ 2))]
  rw [← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ hdpos.ne', one_mul]
  exact (Fintype.sum_prod_type (fun q : V × Fin (d + 1) => f q ^ 2)).symm

private lemma l8_portQ_norm_le (hd : 2 ≤ d) (σs : Walks.SlotLabel G d)
    (x : V × Fin (d + 1) → ℝ) :
    ∑ q, (portQ G d σs *ᵥ x) q ^ 2 ≤ ∑ q, x q ^ 2 := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hcard : ∀ r0 : Fin (d + 1), ((univ : Finset (Fin (d + 1))).erase r0).card = d := fun r0 => by
    rw [Finset.card_erase_of_mem (Finset.mem_univ r0), Finset.card_univ, Fintype.card_fin]
    omega
  have hpt : ∀ q : V × Fin (d + 1),
      (portQ G d σs *ᵥ x) q ^ 2 ≤
        (d : ℝ)⁻¹ * ∑ r ∈ univ.erase q.2, x (σs.jmap (q.1, r)) ^ 2 := fun q => by
    rw [l8_portQ_mulVec G hd σs x q, mul_pow]
    have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin (d + 1))).erase q.2)
      (f := fun r => x (σs.jmap (q.1, r)))
    rw [hcard q.2] at hcs
    have h1 := mul_le_mul_of_nonneg_left hcs (sq_nonneg ((d : ℝ)⁻¹))
    have h2 : ((d : ℝ)⁻¹) ^ 2 * ((d : ℝ) * ∑ r ∈ univ.erase q.2, x (σs.jmap (q.1, r)) ^ 2) =
        (d : ℝ)⁻¹ * ∑ r ∈ univ.erase q.2, x (σs.jmap (q.1, r)) ^ 2 := by
      rw [sq, mul_assoc, ← mul_assoc (d : ℝ)⁻¹ (d : ℝ), inv_mul_cancel₀ hdpos.ne', one_mul]
    exact h1.trans_eq h2
  have hJ : ∑ q : V × Fin (d + 1), x (σs.jmap q) ^ 2 = ∑ q : V × Fin (d + 1), x q ^ 2 :=
    Equiv.sum_comp ⟨σs.jmap, σs.jmap, σs.jmap_jmap, σs.jmap_jmap⟩ (fun q => x q ^ 2)
  exact ((Finset.sum_le_sum fun q _ => hpt q).trans_eq
    (l8_portQ_sum_aux hd (fun q => x (σs.jmap q)))).trans_eq hJ

private lemma l8_portQ_fullDeg_apply (hd : 2 ≤ d) (σs : Walks.SlotLabel G d)
    (x : V × Fin (d + 1) → ℝ) {u v : V} (huv : G.Adj u v) (hdeg : G.degree v = d + 1) :
    (portQ G d σs *ᵥ x) (v, σs.slot v u) =
      (d : ℝ)⁻¹ * ∑ w ∈ (G.neighborFinset v).erase u, x (w, σs.slot w v) := by
  rw [l8_portQ_mulVec G hd σs x (v, σs.slot v u)]
  congr 1
  set S := (G.neighborFinset v).erase u
  have hS_card : S.card = d := by
    rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).2 huv.symm),
      SimpleGraph.card_neighborFinset_eq_degree, hdeg]; omega
  have hsub : S.image (σs.slot v) ⊆ univ.erase (σs.slot v u) := by
    intro r hr
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hr
    obtain ⟨hwu, hvw⟩ := Finset.mem_erase.1 hw
    refine Finset.mem_erase.2 ⟨fun heq => hwu (σs.inj ((SimpleGraph.mem_neighborFinset _ _ _).1 hvw)
      huv.symm heq), Finset.mem_univ _⟩
  have hinj : Set.InjOn (σs.slot v) (S : Set V) := fun w₁ h1 w₂ h2 heq =>
    σs.inj ((SimpleGraph.mem_neighborFinset _ _ _).1 (Finset.mem_erase.1 h1).2)
      ((SimpleGraph.mem_neighborFinset _ _ _).1 (Finset.mem_erase.1 h2).2) heq
  have him_eq : S.image (σs.slot v) = univ.erase (σs.slot v u) := by
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [Finset.card_image_of_injOn hinj, hS_card, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
    omega
  rw [← him_eq, Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun w hw => ?_
  have hvw : G.Adj v w := (SimpleGraph.mem_neighborFinset _ _ _).1 (Finset.mem_erase.1 hw).2
  rw [σs.jmap_edge hvw]

private lemma l8_pfrom_adj_step {z w : V} {L : ℕ} {β : List V} (hβ : β ∈ pfrom G z)
    (hlen : β.length ≤ L + 1) (hadj : G.Adj (β.getLastD z) w) :
    ∃ β' ∈ pfrom G z, β'.length ≤ L + 2 ∧ β'.getLastD z = w := by
  obtain ⟨h1, h2, h3⟩ := mem_pfrom.1 hβ
  by_cases hw : w ∈ β
  · obtain ⟨A, B, rfl⟩ := List.append_of_mem hw
    have hAw : A ++ [w] ∈ pfrom G z := by
      refine mem_pfrom.2 ⟨?_, ?_, ?_⟩
      · rcases A with _ | ⟨x, A'⟩ <;> simpa using h1
      · exact h2.sublist (List.Sublist.append_left (List.Sublist.cons_cons w (List.nil_sublist B)) A)
      · exact h3.prefix ⟨B, by simp⟩
    refine ⟨A ++ [w], hAw, by simp at hlen ⊢; omega, by rw [List.getLastD_concat]⟩
  · have hβw : β ++ [w] ∈ pfrom G z := by
      refine mem_pfrom.2 ⟨?_, ?_, ?_⟩
      · rcases β with _ | ⟨x, rest⟩
        · simp at h1
        · simpa using h1
      · exact List.nodup_append.2 ⟨h2, List.nodup_singleton w, fun x hx y hy => by
          simp only [List.mem_singleton] at hy; subst hy; exact fun h => hw (h ▸ hx)⟩
      · rw [List.isChain_append]
        refine ⟨h3, List.isChain_singleton w, fun x hx y hy => ?_⟩
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy; subst hy
        have hne : β ≠ [] := by intro h; simp [h] at h1
        rw [Option.mem_def, List.getLast?_eq_some_getLast hne, Option.some.injEq] at hx; subst hx
        rwa [← l8_getLastD_eq_getLast hne]
    exact ⟨β ++ [w], hβw, by simp; omega, by rw [List.getLastD_concat]⟩

private lemma l8_jmap_adj_or_eq (σs : Walks.SlotLabel G d) (p : V × Fin (d + 1)) :
    (σs.jmap p).1 = p.1 ∨ G.Adj (σs.jmap p).1 p.1 := by
  unfold Walks.SlotLabel.jmap
  split_ifs with h
  · exact Or.inr h.choose_spec.1.symm
  · exact Or.inl rfl

/-- The nonlinear map `φ(t) = -log(q + d⁻¹ e^{dt})` (large.md §5.2). -/
private def l8_phi (d : ℕ) (t : ℝ) : ℝ :=
  -Real.log (qd d + (d : ℝ)⁻¹ * Real.exp ((d : ℝ) * t))

/-- `N(t) = φ(t) + t` (the nonlinear part of `φ(t) = -t + N(t)`). -/
private def l8_N (d : ℕ) (t : ℝ) : ℝ := l8_phi d t + t

/-- Clamping to `[-M, M]`. -/
private def l8_clip (M t : ℝ) : ℝ := max (-M) (min M t)

/-- Globally Lipschitz extension of `N` outside `[-M, M]`. -/
private def l8_Nclip (d : ℕ) (M t : ℝ) : ℝ := l8_N d (l8_clip M t)

/-- Globally Lipschitz conversion from `z_ℓ` to `F_i`: `q (e^{clip_1(u)} - 1)`. -/
private def l8_gclip (d : ℕ) (u : ℝ) : ℝ := qd d * (Real.exp (l8_clip 1 u) - 1)

private lemma l8_qd_add_inv (hd : 2 ≤ d) : qd d + (d : ℝ)⁻¹ = 1 := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  unfold qd; field_simp; ring

private lemma l8_qd_eq_one_sub (hd : 2 ≤ d) : qd d = 1 - (d : ℝ)⁻¹ := by
  linarith [l8_qd_add_inv hd]

private lemma l8_phi_zero (hd : 2 ≤ d) : l8_phi d 0 = 0 := by
  unfold l8_phi
  rw [mul_zero, Real.exp_zero, mul_one, l8_qd_add_inv hd, Real.log_one, neg_zero]

private lemma l8_phi_anti (hd : 2 ≤ d) {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) :
    l8_phi d t₂ ≤ l8_phi d t₁ := by
  unfold l8_phi
  have hq : 0 < qd d := qd_pos hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hpos1 : 0 < qd d + (d : ℝ)⁻¹ * Real.exp ((d : ℝ) * t₁) := by positivity
  have hle : qd d + (d : ℝ)⁻¹ * Real.exp ((d : ℝ) * t₁) ≤
      qd d + (d : ℝ)⁻¹ * Real.exp ((d : ℝ) * t₂) := by
    gcongr
  linarith [Real.log_le_log hpos1 hle]

private lemma l8_phi_eq_fwdLog (hd : 2 ≤ d) (σ : V → Bool) (n : ℕ) {u v : V}
    (hcard : ((G.neighborFinset v).erase u).card = d)
    (hlt : ∀ w ∈ (G.neighborFinset v).erase u, fwdOcc G d σ n v w < 1) :
    fwdLog G d σ (n + 1) u v =
      l8_phi d ((d : ℝ)⁻¹ * ∑ w ∈ (G.neighborFinset v).erase u, fwdLog G d σ n v w) := by
  have hq : 0 < qd d := qd_pos hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set S := (G.neighborFinset v).erase u
  set Pr := ∏ w ∈ S, (1 - fwdOcc G d σ n v w)
  have hPr_pos : 0 < Pr := Finset.prod_pos fun w hw => sub_pos.2 (hlt w hw)
  have hexp : Real.exp ((d : ℝ) * ((d : ℝ)⁻¹ * ∑ w ∈ S, fwdLog G d σ n v w)) =
      Pr / qd d ^ d := by
    rw [← mul_assoc, mul_inv_cancel₀ hd0.ne', one_mul, Real.exp_sum]
    have hterm : ∀ w ∈ S, Real.exp (fwdLog G d σ n v w) = (1 - fwdOcc G d σ n v w) / qd d := by
      intro w hw
      unfold fwdLog
      rw [← l8_qd_eq_one_sub hd, Real.exp_log (div_pos (sub_pos.2 (hlt w hw)) hq)]
    rw [Finset.prod_congr rfl hterm, Finset.prod_div_distrib, Finset.prod_const, hcard]
  have hlamq : lamc d * qd d ^ d = (d : ℝ)⁻¹ / qd d := by
    rw [lamc_mul_qd_pow hd]
    unfold qd; field_simp
  have hlamPr : lamc d * Pr = (d : ℝ)⁻¹ * Real.exp ((d : ℝ) * ((d : ℝ)⁻¹ * ∑ w ∈ S, fwdLog G d σ n v w)) / qd d := by
    rw [hexp]
    have hqpow : qd d ^ d ≠ 0 := pow_ne_zero d hq.ne'
    calc lamc d * Pr = (lamc d * qd d ^ d) * (Pr / qd d ^ d) := by field_simp
      _ = ((d : ℝ)⁻¹ / qd d) * (Pr / qd d ^ d) := by rw [hlamq]
      _ = (d : ℝ)⁻¹ * (Pr / qd d ^ d) / qd d := by ring
  have hden_pos : 0 < 1 + lamc d * Pr := by have := lamc_pos hd; positivity
  have h1sub : 1 - fwdOcc G d σ (n + 1) u v = 1 / (1 + lamc d * Pr) := by
    unfold fwdOcc
    change 1 - (lamc d * Pr) / (1 + lamc d * Pr) = 1 / (1 + lamc d * Pr)
    field_simp; ring
  have hratio : (1 - fwdOcc G d σ (n + 1) u v) / qd d =
      (qd d + (d : ℝ)⁻¹ * Real.exp ((d : ℝ) * ((d : ℝ)⁻¹ * ∑ w ∈ S, fwdLog G d σ n v w)))⁻¹ := by
    rw [h1sub, hlamPr]
    have hpos2 : 0 < qd d + (d : ℝ)⁻¹ * Real.exp ((d : ℝ) * ((d : ℝ)⁻¹ * ∑ w ∈ S, fwdLog G d σ n v w)) := by
      positivity
    field_simp
  change Real.log ((1 - fwdOcc G d σ (n + 1) u v) / (1 - (d : ℝ)⁻¹)) = _
  rw [← l8_qd_eq_one_sub hd, hratio, Real.log_inv]
  rfl

private lemma l8_phi_sand (hd : 2 ≤ d) {x : ℝ} (hx : x < 1) :
    l8_phi d (Real.log ((1 - x) / qd d)) = Real.log ((1 - SCAng.fwd d x) / qd d) := by
  have hq : 0 < qd d := qd_pos hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have h1x : 0 < 1 - x := sub_pos.2 hx
  have hexp : Real.exp ((d : ℝ) * Real.log ((1 - x) / qd d)) = (1 - x) ^ d / qd d ^ d := by
    rw [← Real.log_pow, Real.exp_log (pow_pos (div_pos h1x hq) d), div_pow]
  have hlamq : lamc d * qd d ^ d = (d : ℝ)⁻¹ / qd d := by
    rw [lamc_mul_qd_pow hd]; unfold qd; field_simp
  have hlam_eq : lamc d * (1 - x) ^ d =
      (d : ℝ)⁻¹ * Real.exp ((d : ℝ) * Real.log ((1 - x) / qd d)) / qd d := by
    rw [hexp]
    have hqpow : qd d ^ d ≠ 0 := pow_ne_zero d hq.ne'
    calc lamc d * (1 - x) ^ d = (lamc d * qd d ^ d) * ((1 - x) ^ d / qd d ^ d) := by field_simp
      _ = ((d : ℝ)⁻¹ / qd d) * ((1 - x) ^ d / qd d ^ d) := by rw [hlamq]
      _ = _ := by ring
  have h1sub : 1 - SCAng.fwd d x = 1 / (1 + lamc d * (1 - x) ^ d) := by
    unfold SCAng.fwd
    have hpos : 0 < 1 + lamc d * (1 - x) ^ d := by have := lamc_pos hd; positivity
    field_simp; ring
  have hratio : (1 - SCAng.fwd d x) / qd d =
      (qd d + (d : ℝ)⁻¹ * Real.exp ((d : ℝ) * Real.log ((1 - x) / qd d)))⁻¹ := by
    rw [h1sub, hlam_eq]
    have hpos : 0 < qd d + (d : ℝ)⁻¹ * Real.exp ((d : ℝ) * Real.log ((1 - x) / qd d)) := by positivity
    field_simp
  unfold l8_phi
  rw [hratio, Real.log_inv]

/-- Forward critical prediction on a full tree ball lies in the sandwich interval `sandI d h`. -/
private lemma l8_fwdOcc_mem_sand (hd : 2 ≤ d) (σ : V → Bool) {u v : V} {h : ℕ}
    (hh : 1 ≤ h) (huv : G.Adj u v) (hB : SCCutsPre.FullBall G d v h) :
    fwdOcc G d σ h u v ∈ SCAng.sandI d h := by
  let q : List (Fin d) → ℝ := fun γ =>
    fwdOcc G d σ (h - γ.length) (l8_walkPair G d u v γ).1 (l8_walkPair G d u v γ).2
  have hq : SCAng.IsCritOccTree d h q := {
    recur := fun γ hγ => by
      have hpre : ∀ pre, pre <+: γ →
          ((G.neighborFinset (l8_walkPair G d u v pre).2).erase
            (l8_walkPair G d u v pre).1).card = d := fun pre hp =>
        (l8_walkPath_props G d hB huv h le_rfl pre (hp.length_le.trans (by omega))).2.2.2
          (by have := hp.length_le; omega)
      have hcard := hpre γ List.prefix_rfl
      have hsub : h - γ.length = (h - (γ.length + 1)) + 1 := by omega
      simp only [q, SCAng.fwdV]
      rw [hsub]
      conv_lhs => unfold fwdOcc
      have hprod : ∏ i : Fin d, (1 - fwdOcc G d σ (h - (γ ++ [i]).length)
          (l8_walkPair G d u v (γ ++ [i])).1 (l8_walkPair G d u v (γ ++ [i])).2) =
          ∏ w ∈ (G.neighborFinset (l8_walkPair G d u v γ).2).erase (l8_walkPair G d u v γ).1,
            (1 - fwdOcc G d σ (h - (γ.length + 1)) (l8_walkPair G d u v γ).2 w) := by
        rw [← l8_prod_kid G d _ _ hcard]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [List.length_append, List.length_singleton, l8_walkPair_snoc G d u v γ i hpre]
      rw [hprod]
    leaf_nonneg := fun γ hγ => (l8_fwdOcc_mem G hd σ _ _ _).1
    leaf_le := fun γ hγ => (l8_fwdOcc_mem G hd σ _ _ _).2 }
  simpa [q, l8_walkPair] using SCAng.sand_mem hd hh hq

private lemma l8_iter_lt_one (hd : 2 ≤ d) (k : ℕ) : (SCAng.fwd d)^[k] 0 < 1 := by
  cases k with
  | zero => simp
  | succ k =>
    rw [Function.iterate_succ_apply']
    have hm := SCAng.iter_mem hd k
    have h0 : 0 ≤ lamc d * (1 - (SCAng.fwd d)^[k] 0) ^ d :=
      mul_nonneg (lamc_pos hd).le (pow_nonneg (by linarith [hm.2]) d)
    change lamc d * (1 - (SCAng.fwd d)^[k] 0) ^ d / (1 + lamc d * (1 - (SCAng.fwd d)^[k] 0) ^ d) < 1
    rw [div_lt_one (by linarith)]; linarith

/-- The logarithmic sandwich interval `J_h = log((1 - I_h) / q)` (closed interval containing `0`). -/
private def l8_sandLog (d h : ℕ) : Set ℝ :=
  Set.uIcc (Real.log ((1 - (SCAng.fwd d)^[h] 0) / qd d))
    (Real.log ((1 - (SCAng.fwd d)^[h - 1] 0) / qd d))

private lemma l8_log_mem_sandLog (hd : 2 ≤ d) {h : ℕ} {x : ℝ} (hx : x ∈ SCAng.sandI d h) :
    Real.log ((1 - x) / qd d) ∈ l8_sandLog d h := by
  have hq : 0 < qd d := qd_pos hd
  have ha := l8_iter_lt_one hd h
  have hb := l8_iter_lt_one hd (h - 1)
  have hmono : ∀ u v : ℝ, u < 1 → v < 1 → u ≤ v →
      Real.log ((1 - v) / qd d) ≤ Real.log ((1 - u) / qd d) := fun u v hu hv huv =>
    Real.log_le_log (div_pos (sub_pos.2 hv) hq) (div_le_div_of_nonneg_right (by linarith) hq.le)
  unfold SCAng.sandI at hx
  unfold l8_sandLog
  rcases le_total ((SCAng.fwd d)^[h] 0) ((SCAng.fwd d)^[h - 1] 0) with hab | hab
  · rw [Set.uIcc_of_le hab] at hx
    have hx1 : x < 1 := lt_of_le_of_lt hx.2 hb
    rw [Set.uIcc_of_ge (hmono _ _ ha hb hab)]
    exact ⟨hmono _ _ hx1 hb hx.2, hmono _ _ ha hx1 hx.1⟩
  · rw [Set.uIcc_of_ge hab] at hx
    have hx1 : x < 1 := lt_of_le_of_lt hx.2 ha
    rw [Set.uIcc_of_le (hmono _ _ hb ha hab)]
    exact ⟨hmono _ _ hx1 ha hx.2, hmono _ _ hb hx1 hx.1⟩

private lemma l8_zero_mem_sandLog (hd : 2 ≤ d) {h : ℕ} (hh : 1 ≤ h) : (0 : ℝ) ∈ l8_sandLog d h := by
  have h := l8_log_mem_sandLog hd (SCAng.sand_fixed hd hh)
  have h1 : (1 - (1 / (d : ℝ))) / qd d = 1 := by
    have hq := (qd_pos hd).ne'
    have he := l8_qd_eq_one_sub hd
    rw [one_div, ← he, div_self hq]
  rwa [h1, Real.log_one] at h

private lemma l8_sandLog_nested (hd : 2 ≤ d) {h : ℕ} (hh : 1 ≤ h) :
    l8_sandLog d (h + 1) ⊆ l8_sandLog d h := by
  have h1 := SCAng.sand_nested hd hh
  have hm1 : (SCAng.fwd d)^[h + 1] 0 ∈ SCAng.sandI d h :=
    h1 (by simp [SCAng.sandI])
  have hm2 : (SCAng.fwd d)^[h] 0 ∈ SCAng.sandI d h :=
    h1 (by simp [SCAng.sandI])
  exact Set.uIcc_subset_uIcc (l8_log_mem_sandLog hd hm1) (l8_log_mem_sandLog hd hm2)

private lemma l8_phi_mem_sandLog (hd : 2 ≤ d) {h : ℕ} (hh : 1 ≤ h) {t : ℝ}
    (ht : t ∈ l8_sandLog d h) : l8_phi d t ∈ l8_sandLog d h := by
  have ha := l8_iter_lt_one hd h
  have hb := l8_iter_lt_one hd (h - 1)
  set la := Real.log ((1 - (SCAng.fwd d)^[h] 0) / qd d)
  set lb := Real.log ((1 - (SCAng.fwd d)^[h - 1] 0) / qd d)
  have hph_a : l8_phi d la = Real.log ((1 - (SCAng.fwd d)^[h + 1] 0) / qd d) := by
    rw [l8_phi_sand hd ha, Function.iterate_succ_apply']
  have hph_b : l8_phi d lb = Real.log ((1 - (SCAng.fwd d)^[h] 0) / qd d) := by
    rw [l8_phi_sand hd hb]
    have he : (h - 1).succ = h := by omega
    rw [← Function.iterate_succ_apply' (SCAng.fwd d) (h - 1) 0, he]
  have hin : l8_phi d t ∈ l8_sandLog d (h + 1) := by
    unfold l8_sandLog at ht ⊢
    rw [Nat.add_sub_cancel, ← hph_a, ← hph_b]
    rcases le_total la lb with hle | hle
    · rw [Set.uIcc_of_le hle] at ht
      rw [Set.uIcc_of_ge (l8_phi_anti hd hle)]
      exact ⟨l8_phi_anti hd ht.2, l8_phi_anti hd ht.1⟩
    · rw [Set.uIcc_of_ge hle] at ht
      rw [Set.uIcc_of_le (l8_phi_anti hd hle)]
      exact ⟨l8_phi_anti hd ht.2, l8_phi_anti hd ht.1⟩
  exact l8_sandLog_nested hd hh hin

private lemma l8_portQ_mem_sandLog (hd : 2 ≤ d) (σs : Walks.SlotLabel G d) {h : ℕ}
    {x : V × Fin (d + 1) → ℝ} (hx : ∀ p, x p ∈ l8_sandLog d h) (q : V × Fin (d + 1)) :
    (portQ G d σs *ᵥ x) q ∈ l8_sandLog d h := by
  rw [l8_portQ_mulVec G hd σs x q]
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hcard : ((univ : Finset (Fin (d + 1))).erase q.2).card = d := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ q.2), Finset.card_univ, Fintype.card_fin]; omega
  set a := Real.log ((1 - (SCAng.fwd d)^[h] 0) / qd d)
  set b := Real.log ((1 - (SCAng.fwd d)^[h - 1] 0) / qd d)
  have hbounds : ∀ p, min a b ≤ x p ∧ x p ≤ max a b := fun p => hx p
  have hlo : min a b ≤ (d : ℝ)⁻¹ * ∑ r ∈ univ.erase q.2, x (σs.jmap (q.1, r)) := by
    calc min a b = (d : ℝ)⁻¹ * ((d : ℝ) * min a b) := by
          rw [← mul_assoc, inv_mul_cancel₀ hd0.ne', one_mul]
      _ = (d : ℝ)⁻¹ * ∑ _r ∈ univ.erase q.2, min a b := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
      _ ≤ (d : ℝ)⁻¹ * ∑ r ∈ univ.erase q.2, x (σs.jmap (q.1, r)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => (hbounds _).1) (by positivity)
  have hhi : (d : ℝ)⁻¹ * ∑ r ∈ univ.erase q.2, x (σs.jmap (q.1, r)) ≤ max a b := by
    calc (d : ℝ)⁻¹ * ∑ r ∈ univ.erase q.2, x (σs.jmap (q.1, r))
        ≤ (d : ℝ)⁻¹ * ∑ _r ∈ univ.erase q.2, max a b :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => (hbounds _).2) (by positivity)
      _ = (d : ℝ)⁻¹ * ((d : ℝ) * max a b) := by rw [Finset.sum_const, hcard, nsmul_eq_mul]
      _ = max a b := by rw [← mul_assoc, inv_mul_cancel₀ hd0.ne', one_mul]
  exact ⟨hlo, hhi⟩

private lemma l8_log_sub_le {a b : ℝ} (ha : 1 / 2 ≤ a) (hb : 1 / 2 ≤ b) :
    |Real.log a - Real.log b| ≤ 2 * |a - b| := by
  have hmono : ∀ x y : ℝ, 1 / 2 ≤ x → x ≤ y → Real.log y - Real.log x ≤ 2 * (y - x) := by
    intro x y hx hxy
    have hx0 : 0 < x := by linarith
    have hy0 : 0 < y := by linarith
    rw [← Real.log_div hy0.ne' hx0.ne']
    have h1 : Real.log (y / x) ≤ y / x - 1 := Real.log_le_sub_one_of_pos (div_pos hy0 hx0)
    have h2 : y / x - 1 = (y - x) / x := by field_simp
    have h3 : (y - x) / x ≤ 2 * (y - x) := by
      rw [div_le_iff₀ hx0]; nlinarith
    linarith
  rcases le_total a b with hab | hba
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Real.log_le_log (by linarith) hab)),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hab)]
    exact hmono a b ha hab
  · rw [abs_of_nonneg (sub_nonneg.2 (Real.log_le_log (by linarith) hba)),
      abs_of_nonneg (sub_nonneg.2 hba)]
    exact hmono b a hb hba

private lemma l8_abs_sub_le_of_uIcc {a b x y : ℝ}
    (hx : x ∈ Set.uIcc a b) (hy : y ∈ Set.uIcc a b) : |x - y| ≤ |a - b| := by
  rcases le_total a b with hle | hle
  · rw [Set.uIcc_of_le hle] at hx hy
    rw [abs_sub_comm a b, abs_of_nonneg (sub_nonneg.2 hle), abs_le]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  · rw [Set.uIcc_of_ge hle] at hx hy
    rw [abs_of_nonneg (sub_nonneg.2 hle), abs_le]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

private lemma l8_sandLog_abs_le (hd : 2 ≤ d) {Csand : ℝ} {h : ℕ} (hh : 1 ≤ h)
    (hw : |(SCAng.fwd d)^[h] 0 - (SCAng.fwd d)^[h - 1] 0| ≤ Csand / Real.sqrt h)
    (hsmall : Csand / Real.sqrt h ≤ qd d / 2) {t : ℝ} (ht : t ∈ l8_sandLog d h) :
    |t| ≤ (2 / qd d) * (Csand / Real.sqrt h) := by
  have hq : 0 < qd d := qd_pos hd
  have hfx := SCAng.sand_fixed hd hh
  have hend : ∀ x : ℝ, (x = (SCAng.fwd d)^[h] 0 ∨ x = (SCAng.fwd d)^[h - 1] 0) →
      |Real.log ((1 - x) / qd d)| ≤ (2 / qd d) * (Csand / Real.sqrt h) := by
    intro x hx
    have hxd : |x - 1 / (d : ℝ)| ≤ Csand / Real.sqrt h := by
      have h1 : x ∈ Set.uIcc ((SCAng.fwd d)^[h] 0) ((SCAng.fwd d)^[h - 1] 0) := by
        rcases hx with rfl | rfl <;> simp
      exact (l8_abs_sub_le_of_uIcc h1 hfx).trans hw
    have h1x : 1 / 2 ≤ (1 - x) / qd d := by
      rw [le_div_iff₀ hq]
      have hqd_eq : 1 - 1 / (d : ℝ) = qd d := by rw [one_div, l8_qd_eq_one_sub hd]
      have habs := abs_le.1 hxd
      linarith
    have hlog := l8_log_sub_le h1x (by norm_num : (1 / 2 : ℝ) ≤ 1)
    rw [Real.log_one, sub_zero] at hlog
    have hdiff : (1 - x) / qd d - 1 = -(x - 1 / (d : ℝ)) / qd d := by
      have hqd_eq : qd d = 1 - 1 / (d : ℝ) := by rw [one_div, l8_qd_eq_one_sub hd]
      rw [div_sub_one hq.ne', show 1 - x - qd d = -(x - 1 / (d : ℝ)) by linarith]
    rw [hdiff, abs_div, abs_neg, abs_of_pos hq] at hlog
    calc |Real.log ((1 - x) / qd d)| ≤ 2 * (|x - 1 / (d : ℝ)| / qd d) := hlog
      _ = (2 / qd d) * |x - 1 / (d : ℝ)| := by ring
      _ ≤ (2 / qd d) * (Csand / Real.sqrt h) := mul_le_mul_of_nonneg_left hxd (by positivity)
  have h1 := hend _ (Or.inl rfl)
  have h2 := hend _ (Or.inr rfl)
  have h1' := abs_le.1 h1
  have h2' := abs_le.1 h2
  rw [abs_le]
  exact ⟨le_trans (le_min h1'.1 h2'.1) ht.1, le_trans ht.2 (max_le h1'.2 h2'.2)⟩

private lemma l8_clip_abs_le {M : ℝ} (hM : 0 ≤ M) (t : ℝ) : |l8_clip M t| ≤ M := by
  unfold l8_clip
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma l8_clip_eq_self {M t : ℝ} (h : |t| ≤ M) : l8_clip M t = t := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  unfold l8_clip
  rw [min_eq_right h2, max_eq_right h1]

private lemma l8_clip_lip (M t t' : ℝ) : |l8_clip M t - l8_clip M t'| ≤ |t - t'| := by
  unfold l8_clip
  have hmin : |min M t - min M t'| ≤ |t - t'| := by
    rcases le_total M t with h1 | h1 <;> rcases le_total M t' with h2 | h2
    · rw [min_eq_left h1, min_eq_left h2, sub_self, abs_zero]; exact abs_nonneg _
    · rw [min_eq_left h1, min_eq_right h2, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · rw [min_eq_right h1, min_eq_left h2, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · rw [min_eq_right h1, min_eq_right h2]
  have hmax : ∀ a b : ℝ, |max (-M) a - max (-M) b| ≤ |a - b| := fun a b => by
    rcases le_total (-M) a with h1 | h1 <;> rcases le_total (-M) b with h2 | h2
    · rw [max_eq_right h1, max_eq_right h2]
    · rw [max_eq_right h1, max_eq_left h2, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · rw [max_eq_left h1, max_eq_right h2, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · rw [max_eq_left h1, max_eq_left h2, sub_self, abs_zero]; exact abs_nonneg _
  exact (hmax _ _).trans hmin

private lemma l8_exp_sub_one_le {y : ℝ} (hy : |y| ≤ 1) : |Real.exp y - 1| ≤ 3 * |y| := by
  have hφ : ∀ r : ℝ, HasDerivAt (fun r => Real.exp (r * y)) (Real.exp (r * y) * y) r := fun r => by
    have h1 : HasDerivAt (fun r => r * y) y r := by simpa using (hasDerivAt_id r).mul_const y
    exact h1.exp
  have hG : ∀ r : ℝ, HasDerivAt (fun r => r * (3 * |y|)) (3 * |y|) r := fun r => by
    simpa using (hasDerivAt_id r).mul_const (3 * |y|)
  have hcmp := cs_compare hφ hG (fun r hr0 hr1 => by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hry : r * y ≤ 1 := by
      have := (abs_le.1 hy).2
      nlinarith [abs_le.1 hy]
    have hexp : Real.exp (r * y) ≤ 3 :=
      (Real.exp_le_exp.2 hry).trans (by linarith [Real.exp_one_lt_d9])
    exact mul_le_mul_of_nonneg_right hexp (abs_nonneg y))
  simpa using hcmp

private lemma l8_Nclip_lip (hd : 2 ≤ d) {M : ℝ} (hM0 : 0 ≤ M) (hdM : (d : ℝ) * M ≤ 1)
    (t t' : ℝ) : |l8_Nclip d M t - l8_Nclip d M t'| ≤ (3 * (d : ℝ) * M) * |t - t'| := by
  have hq : 0 < qd d := qd_pos hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set u := l8_clip M t
  set v := l8_clip M t'
  have hu : |u| ≤ M := l8_clip_abs_le hM0 t
  have hv : |v| ≤ M := l8_clip_abs_le hM0 t'
  have hderiv : ∀ x : ℝ, HasDerivAt (l8_N d)
      (qd d * (1 - Real.exp ((d : ℝ) * x)) / (qd d + (d : ℝ)⁻¹ * Real.exp ((d : ℝ) * x))) x := by
    intro x
    have hg_pos : qd d + (d : ℝ)⁻¹ * Real.exp ((d : ℝ) * x) ≠ 0 := by positivity
    have h1 : HasDerivAt (fun x => (d : ℝ) * x) (d : ℝ) x := by
      simpa using (hasDerivAt_id x).const_mul (d : ℝ)
    have h2 : HasDerivAt (fun x => Real.exp ((d : ℝ) * x)) (Real.exp ((d : ℝ) * x) * (d : ℝ)) x :=
      h1.exp
    have h3 : HasDerivAt (fun x => qd d + (d : ℝ)⁻¹ * Real.exp ((d : ℝ) * x))
        (Real.exp ((d : ℝ) * x)) x := by
      have h3' := (h2.const_mul (d : ℝ)⁻¹).const_add (qd d)
      have heq : (d : ℝ)⁻¹ * (Real.exp ((d : ℝ) * x) * (d : ℝ)) = Real.exp ((d : ℝ) * x) := by
        rw [mul_comm (Real.exp _), ← mul_assoc, inv_mul_cancel₀ hd0.ne', one_mul]
      rwa [heq] at h3'
    have h4 : HasDerivAt (fun x => -Real.log (qd d + (d : ℝ)⁻¹ * Real.exp ((d : ℝ) * x)) + x)
        (-(Real.exp ((d : ℝ) * x) / (qd d + (d : ℝ)⁻¹ * Real.exp ((d : ℝ) * x))) + 1) x :=
      (h3.log hg_pos).neg.add (hasDerivAt_id x)
    have h4eq : -(Real.exp ((d : ℝ) * x) / (qd d + (d : ℝ)⁻¹ * Real.exp ((d : ℝ) * x))) + 1 =
        qd d * (1 - Real.exp ((d : ℝ) * x)) / (qd d + (d : ℝ)⁻¹ * Real.exp ((d : ℝ) * x)) := by
      rw [← neg_div, div_add_one hg_pos]
      congr 1
      rw [l8_qd_eq_one_sub hd]; ring
    rw [h4eq] at h4
    exact h4
  have hline : ∀ r : ℝ, HasDerivAt (fun r => l8_N d (v + r * (u - v)))
      ((qd d * (1 - Real.exp ((d : ℝ) * (v + r * (u - v)))) /
        (qd d + (d : ℝ)⁻¹ * Real.exp ((d : ℝ) * (v + r * (u - v))))) * (u - v)) r := fun r => by
    have hg : HasDerivAt (fun r => v + r * (u - v)) (u - v) r := by
      simpa using ((hasDerivAt_id r).mul_const (u - v)).const_add v
    exact (hderiv (v + r * (u - v))).comp r hg
  have hG : ∀ r : ℝ, HasDerivAt (fun r => r * ((3 * (d : ℝ) * M) * |u - v|))
      ((3 * (d : ℝ) * M) * |u - v|) r := fun r => by
    simpa using (hasDerivAt_id r).mul_const ((3 * (d : ℝ) * M) * |u - v|)
  have hcmp := cs_compare hline hG (fun r hr0 hr1 => by
    set x := v + r * (u - v)
    have hx : |x| ≤ M := by
      have hu' := abs_le.1 hu
      have hv' := abs_le.1 hv
      rw [abs_le]
      have hx_eq : x = (1 - r) * v + r * u := by simp only [x]; ring
      rw [hx_eq]
      constructor <;> nlinarith
    have hdx : |(d : ℝ) * x| ≤ 1 := by
      rw [abs_mul, abs_of_pos hd0]; nlinarith
    have hexp := l8_exp_sub_one_le hdx
    have hden : qd d ≤ qd d + (d : ℝ)⁻¹ * Real.exp ((d : ℝ) * x) := by
      have : 0 ≤ (d : ℝ)⁻¹ * Real.exp ((d : ℝ) * x) := by positivity
      linarith
    have hden_pos : 0 < qd d + (d : ℝ)⁻¹ * Real.exp ((d : ℝ) * x) := by linarith
    have hfrac : |qd d * (1 - Real.exp ((d : ℝ) * x)) / (qd d + (d : ℝ)⁻¹ * Real.exp ((d : ℝ) * x))| ≤
        3 * (d : ℝ) * M := by
      rw [abs_div, abs_mul, abs_of_pos hq, abs_of_pos hden_pos, abs_sub_comm]
      have hqrat : qd d / (qd d + (d : ℝ)⁻¹ * Real.exp ((d : ℝ) * x)) ≤ 1 :=
        (div_le_one hden_pos).2 hden
      calc qd d * |Real.exp ((d : ℝ) * x) - 1| / (qd d + (d : ℝ)⁻¹ * Real.exp ((d : ℝ) * x))
          = (qd d / (qd d + (d : ℝ)⁻¹ * Real.exp ((d : ℝ) * x))) * |Real.exp ((d : ℝ) * x) - 1| := by ring
        _ ≤ 1 * (3 * |(d : ℝ) * x|) := mul_le_mul hqrat hexp (abs_nonneg _) zero_le_one
        _ = 3 * ((d : ℝ) * |x|) := by rw [one_mul, abs_mul, abs_of_pos hd0]
        _ ≤ 3 * ((d : ℝ) * M) := by nlinarith
        _ = 3 * (d : ℝ) * M := by ring
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hfrac (abs_nonneg _))
  have h1 : |l8_N d u - l8_N d v| ≤ (3 * (d : ℝ) * M) * |u - v| := by simpa using hcmp
  exact h1.trans (mul_le_mul_of_nonneg_left (l8_clip_lip M t t') (by positivity))

private lemma l8_gclip_lip (hd : 2 ≤ d) (u v : ℝ) :
    |l8_gclip d u - l8_gclip d v| ≤ 3 * |u - v| := by
  have hq0 : 0 < qd d := qd_pos hd
  have hq1 : qd d ≤ 1 := (qd_lt_one hd).le
  set u' := l8_clip 1 u
  set v' := l8_clip 1 v
  have hu' : |u'| ≤ 1 := l8_clip_abs_le zero_le_one u
  have hv' : |v'| ≤ 1 := l8_clip_abs_le zero_le_one v
  have hφ : ∀ r : ℝ, HasDerivAt (fun r => Real.exp (v' + r * (u' - v')))
      (Real.exp (v' + r * (u' - v')) * (u' - v')) r := fun r =>
    ((by simpa using ((hasDerivAt_id r).mul_const (u' - v')).const_add v' :
      HasDerivAt (fun r => v' + r * (u' - v')) (u' - v') r)).exp
  have hG : ∀ r : ℝ, HasDerivAt (fun r => r * (3 * |u' - v'|)) (3 * |u' - v'|) r := fun r => by
    simpa using (hasDerivAt_id r).mul_const (3 * |u' - v'|)
  have hcmp := cs_compare hφ hG (fun r hr0 hr1 => by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hx : v' + r * (u' - v') ≤ 1 := by
      have : v' + r * (u' - v') = (1 - r) * v' + r * u' := by ring
      rw [this]; nlinarith [(abs_le.1 hu').2, (abs_le.1 hv').2]
    have hexp : Real.exp (v' + r * (u' - v')) ≤ 3 :=
      (Real.exp_le_exp.2 hx).trans (by linarith [Real.exp_one_lt_d9])
    exact mul_le_mul_of_nonneg_right hexp (abs_nonneg _))
  have hexp_diff : |Real.exp u' - Real.exp v'| ≤ 3 * |u' - v'| := by simpa using hcmp
  unfold l8_gclip
  calc |qd d * (Real.exp u' - 1) - qd d * (Real.exp v' - 1)|
      = qd d * |Real.exp u' - Real.exp v'| := by
        rw [show qd d * (Real.exp u' - 1) - qd d * (Real.exp v' - 1) =
          qd d * (Real.exp u' - Real.exp v') by ring, abs_mul, abs_of_pos hq0]
    _ ≤ 1 * (3 * |u' - v'|) := mul_le_mul hq1 hexp_diff (abs_nonneg _) zero_le_one
    _ = 3 * |u' - v'| := one_mul _
    _ ≤ 3 * |u - v| := mul_le_mul_of_nonneg_left (l8_clip_lip 1 u v) (by norm_num)

private lemma l8_gclip_eq_fwdF (hd : 2 ≤ d) (σ : V → Bool) (s : ℕ) (a z : V)
    (hlt : fwdOcc G d σ s a z < 1) (hb : |fwdLog G d σ s a z| ≤ 1) :
    l8_gclip d (fwdLog G d σ s a z) = fwdF G d σ s a z := by
  unfold l8_gclip
  rw [l8_clip_eq_self hb]
  unfold fwdLog fwdF
  have hq : 0 < qd d := qd_pos hd
  rw [← l8_qd_eq_one_sub hd, Real.exp_log (div_pos (sub_pos.2 hlt) hq),
    mul_sub, mul_div_cancel₀ _ hq.ne', mul_one, l8_qd_eq_one_sub hd]
  ring

/-- Exact nonlinear port evolution `z_{j+1} = φ(Q z_j)` (large.md §5.2). -/
private def l8_zIter (d : ℕ) (σs : Walks.SlotLabel G d)
    (z₀ : V × Fin (d + 1) → ℝ) : ℕ → V × Fin (d + 1) → ℝ
  | 0 => z₀
  | j + 1 => fun p => l8_phi d ((portQ G d σs *ᵥ l8_zIter d σs z₀ j) p)

/-- Surrogate port evolution `ẑ_{j+1} = y_{j+1} + (I - P)(-Q ẑ_j + N_clip(Q ẑ_j))` (large.md §5.2). -/
private def l8_zhIter (d : ℕ) (σs : Walks.SlotLabel G d)
    (Pj : Matrix (V × Fin (d + 1)) (V × Fin (d + 1)) ℝ) (Ms : ℝ)
    (y : ℕ → V × Fin (d + 1) → ℝ) : ℕ → V × Fin (d + 1) → ℝ
  | 0 => y 0
  | j + 1 => fun p => y (j + 1) p +
      ((1 - Pj) *ᵥ fun q =>
        -(portQ G d σs *ᵥ l8_zhIter d σs Pj Ms y j) q +
          l8_Nclip d Ms ((portQ G d σs *ᵥ l8_zhIter d σs Pj Ms y j) q)) p

end evolution

/-! ## 7. Single-depth net construction and exponential tail bound (large.md §§5.2–5.3) -/

section single_depth

variable {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
  (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}

private def l8_Rs (R : RegRows ι V) (s : ℕ) : Finset ι :=
  univ.filter (fun i => R.dep i = s ∧ 0 < R.wt i)

private def l8_U0 (σs : Walks.SlotLabel G d) (R : RegRows ι V) (s ℓ : ℕ) :
    Finset (V × Fin (d + 1)) :=
  (l8_Rs R s).biUnion fun i => (fwdPaths G (R.tl i) (R.hd i) ℓ).image
    fun γ => (γ.getLastD (R.tl i), σs.slot (γ.getLastD (R.tl i)) (γ.getD ℓ (R.tl i)))

private def l8_U1 (d : ℕ) (R : RegRows ι V) (s ℓ : ℕ) : Finset (V × Fin (d + 1)) :=
  (l8_Rs R s).biUnion fun i =>
    ((pfrom G (R.hd i)).filter (fun β => β.length ≤ 2 * ℓ + 1)).biUnion
      fun β => univ.image fun r : Fin (d + 1) => (β.getLastD (R.hd i), r)

private def l8_z0 (d : ℕ) (σs : Walks.SlotLabel G d) (R : RegRows ι V) (s ℓ : ℕ)
    (σ : V → Bool) (p : V × Fin (d + 1)) : ℝ :=
  if p ∈ l8_U0 G σs R s ℓ then fwdLog G d σ (s - ℓ) (σs.jmap p).1 p.1 else 0

private def l8_Ds (d : ℕ) (σs : Walks.SlotLabel G d) (R : RegRows ι V) (ρ₁ : ℝ) (s ℓ : ℕ)
    (σ : V → Bool) : ℝ :=
  ρ₁ ^ (2 * ℓ) * ∑ p ∈ l8_U0 G σs R s ℓ, l8_z0 G d σs R s ℓ σ p ^ 2

private lemma l8_U0_card_le (hdeg : ∀ v, G.degree v ≤ d + 1) (σs : Walks.SlotLabel G d)
    (R : RegRows ι V) {δ Ccnt Z : ℝ} (hcnt : RegCount δ Ccnt Z R) (s ℓ : ℕ) :
    ((l8_U0 G σs R s ℓ).card : ℝ) ≤ Ccnt * (d : ℝ) ^ ℓ * Real.exp (δ * (s : ℝ)) * Z := by
  have hRs : ((l8_Rs R s).card : ℝ) ≤ Ccnt * Real.exp (δ * (s : ℝ)) * Z := hcnt s
  have hnat : (l8_U0 G σs R s ℓ).card ≤ (l8_Rs R s).card * d ^ ℓ := by
    calc (l8_U0 G σs R s ℓ).card
        ≤ ∑ i ∈ l8_Rs R s, ((fwdPaths G (R.tl i) (R.hd i) ℓ).image _).card := Finset.card_biUnion_le
      _ ≤ ∑ i ∈ l8_Rs R s, (fwdPaths G (R.tl i) (R.hd i) ℓ).card :=
          Finset.sum_le_sum fun _ _ => Finset.card_image_le
      _ ≤ ∑ _i ∈ l8_Rs R s, d ^ ℓ :=
          Finset.sum_le_sum fun i _ => l8_fwdPaths_card_le hdeg (R.tl i) (R.hd i) ℓ
      _ = (l8_Rs R s).card * d ^ ℓ := by simp
  have hcast : ((l8_U0 G σs R s ℓ).card : ℝ) ≤ ((l8_Rs R s).card : ℝ) * (d : ℝ) ^ ℓ := by
    exact_mod_cast hnat
  calc ((l8_U0 G σs R s ℓ).card : ℝ) ≤ ((l8_Rs R s).card : ℝ) * (d : ℝ) ^ ℓ := hcast
    _ ≤ (Ccnt * Real.exp (δ * (s : ℝ)) * Z) * (d : ℝ) ^ ℓ :=
        mul_le_mul_of_nonneg_right hRs (by positivity)
    _ = Ccnt * (d : ℝ) ^ ℓ * Real.exp (δ * (s : ℝ)) * Z := by ring

private lemma l8_U1_card_le (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (R : RegRows ι V) {δ Ccnt Z : ℝ} (hcnt : RegCount δ Ccnt Z R) (s ℓ : ℕ) :
    ((l8_U1 G d R s ℓ).card : ℝ) ≤
      (2 * ((d : ℝ) + 1) ^ 2 * Ccnt) * (d : ℝ) ^ (2 * ℓ) * Real.exp (δ * (s : ℝ)) * Z := by
  have hRs : ((l8_Rs R s).card : ℝ) ≤ Ccnt * Real.exp (δ * (s : ℝ)) * Z := hcnt s
  have hnat : (l8_U1 G d R s ℓ).card ≤ (l8_Rs R s).card * (2 * (d + 1) ^ 2 * d ^ (2 * ℓ)) := by
    calc (l8_U1 G d R s ℓ).card
        ≤ ∑ i ∈ l8_Rs R s, (((pfrom G (R.hd i)).filter (fun β => β.length ≤ 2 * ℓ + 1)).biUnion
            fun β => univ.image fun r : Fin (d + 1) => (β.getLastD (R.hd i), r)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ i ∈ l8_Rs R s, ∑ _β ∈ (pfrom G (R.hd i)).filter (fun β => β.length ≤ 2 * ℓ + 1), (d + 1) := by
          refine Finset.sum_le_sum fun i _ => Finset.card_biUnion_le.trans ?_
          refine Finset.sum_le_sum fun β _ => Finset.card_image_le.trans (by simp)
      _ = ∑ i ∈ l8_Rs R s, ((pfrom G (R.hd i)).filter (fun β => β.length ≤ 2 * ℓ + 1)).card * (d + 1) := by
          simp
      _ ≤ ∑ _i ∈ l8_Rs R s, (2 * (d + 1) * d ^ (2 * ℓ)) * (d + 1) :=
          Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right (d + 1)
            (l8_pfrom_le_card_le hd hdeg (R.hd i) (2 * ℓ))
      _ = (l8_Rs R s).card * (2 * (d + 1) ^ 2 * d ^ (2 * ℓ)) := by
          simp only [Finset.sum_const, smul_eq_mul]; ring
  have hcast : ((l8_U1 G d R s ℓ).card : ℝ) ≤
      ((l8_Rs R s).card : ℝ) * (2 * ((d : ℝ) + 1) ^ 2 * (d : ℝ) ^ (2 * ℓ)) := by
    exact_mod_cast hnat
  calc ((l8_U1 G d R s ℓ).card : ℝ)
      ≤ ((l8_Rs R s).card : ℝ) * (2 * ((d : ℝ) + 1) ^ 2 * (d : ℝ) ^ (2 * ℓ)) := hcast
    _ ≤ (Ccnt * Real.exp (δ * (s : ℝ)) * Z) * (2 * ((d : ℝ) + 1) ^ 2 * (d : ℝ) ^ (2 * ℓ)) :=
        mul_le_mul_of_nonneg_right hRs (by positivity)
    _ = (2 * ((d : ℝ) + 1) ^ 2 * Ccnt) * (d : ℝ) ^ (2 * ℓ) * Real.exp (δ * (s : ℝ)) * Z := by ring

private lemma l8_U0_mem_props (σs : Walks.SlotLabel G d) {lamLo κ cb Cbias : ℝ} {lam : V → ℝ}
    {R : RegRows ι V} (hloc : RegLocal G d lamLo κ cb Cbias lam R) {s ℓ : ℕ} (hℓ : ℓ ≤ 2 * s)
    {p : V × Fin (d + 1)} (hp : p ∈ l8_U0 G σs R s ℓ) :
    ∃ i ∈ l8_Rs R s, ∃ γ ∈ fwdPaths G (R.tl i) (R.hd i) ℓ,
      p.1 = γ.getLastD (R.tl i) ∧ (σs.jmap p).1 = γ.getD ℓ (R.tl i) ∧
      p.2 = σs.slot p.1 (σs.jmap p).1 ∧ G.Adj (σs.jmap p).1 p.1 ∧
      SCCutsPre.FullBall G d p.1 (2 * s - ℓ) := by
  obtain ⟨i, hiRs, hpi⟩ := Finset.mem_biUnion.1 hp
  obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.1 hpi
  have hadj : G.Adj (γ.getD ℓ (R.tl i)) (γ.getLastD (R.tl i)) := l8_fwdPaths_last_adj hγ
  have hjmap : σs.jmap (γ.getLastD (R.tl i), σs.slot (γ.getLastD (R.tl i)) (γ.getD ℓ (R.tl i))) =
      (γ.getD ℓ (R.tl i), σs.slot (γ.getD ℓ (R.tl i)) (γ.getLastD (R.tl i))) :=
    σs.jmap_edge hadj.symm
  obtain ⟨β, -, hβmem, hβlen, -, hβlast⟩ := l8_fwdPaths_decomp hγ
  have hiF := (Finset.mem_filter.1 hiRs).2
  have hloc_i := hloc i hiF.2
  have hBi : SCCutsPre.FullBall G d (R.hd i) (2 * s) := hiF.1 ▸ hloc_i.2.2.2.1
  have hBp : SCCutsPre.FullBall G d (γ.getLastD (R.tl i)) (2 * s - ℓ) := by
    rw [hβlast]
    exact l8_fullBall_mono G (l8_ball_sub β (R.hd i) (2 * s) hBi hβmem (by omega)) (by omega)
  refine ⟨i, hiRs, γ, hγ, rfl, by rw [hjmap], by rw [hjmap], by rw [hjmap]; exact hadj, hBp⟩

private lemma l8_U1_Pj_le (σs : Walks.SlotLabel G d)
    {Pj : Matrix (V × Fin (d + 1)) (V × Fin (d + 1)) ℝ} {Cρ γ : ℝ}
    (hPjDiag : ∀ r p, SCCutsPre.FullBall G d p.1 r →
      (∀ u, G.Adj p.1 u → σs.slot p.1 u = p.2 → SCCutsPre.FullBall G d u r) →
      Pj p p ≤ Cρ * Real.exp (-(γ * (r : ℝ))))
    {lamLo κ cb Cbias : ℝ} {lam : V → ℝ} {R : RegRows ι V}
    (hloc : RegLocal G d lamLo κ cb Cbias lam R) {s ℓ : ℕ} (hs4 : 4 ≤ s) (hℓq : 4 * ℓ ≤ s)
    {p : V × Fin (d + 1)} (hp : p ∈ l8_U1 G d R s ℓ) :
    Pj p p ≤ Cρ * Real.exp (-(γ * (s : ℝ))) := by
  obtain ⟨i, hiRs, hpi⟩ := Finset.mem_biUnion.1 hp
  obtain ⟨β, hβf, hpr⟩ := Finset.mem_biUnion.1 hpi
  obtain ⟨hβmem, hβlen⟩ := Finset.mem_filter.1 hβf
  obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 hpr
  have hiF := (Finset.mem_filter.1 hiRs).2
  have hloc_i := hloc i hiF.2
  have hBi : SCCutsPre.FullBall G d (R.hd i) (2 * s) := hiF.1 ▸ hloc_i.2.2.2.1
  have hBv : SCCutsPre.FullBall G d (β.getLastD (R.hd i)) (2 * s - 2 * ℓ) :=
    l8_fullBall_mono G (l8_ball_sub β (R.hd i) (2 * s) hBi hβmem (by omega)) (by omega)
  have hBv_s : SCCutsPre.FullBall G d (β.getLastD (R.hd i)) s :=
    l8_fullBall_mono G hBv (by omega)
  have hBu_s : ∀ u, G.Adj (β.getLastD (R.hd i)) u → σs.slot (β.getLastD (R.hd i)) u = r →
      SCCutsPre.FullBall G d u s := fun u hu _ =>
    l8_fullBall_mono G (l8_fullBall_step hBv hu (by omega)) (by omega)
  exact hPjDiag s (β.getLastD (R.hd i), r) hBv_s hBu_s

private lemma l8_zIter_mem_sandLog (hd : 2 ≤ d) (σs : Walks.SlotLabel G d)
    {lamLo κ cb Cbias : ℝ} {lam : V → ℝ} {R : RegRows ι V}
    (hloc : RegLocal G d lamLo κ cb Cbias lam R) {s ℓ : ℕ} (hs4 : 4 ≤ s) (hℓq : 4 * ℓ ≤ s)
    (σ : V → Bool) (j : ℕ) (p : V × Fin (d + 1)) :
    l8_zIter G d σs (l8_z0 G d σs R s ℓ σ) j p ∈ l8_sandLog d (s - ℓ) := by
  have hsl1 : 1 ≤ s - ℓ := by omega
  induction j generalizing p with
  | zero =>
    simp only [l8_zIter, l8_z0]
    split_ifs with hp
    · obtain ⟨-, -, -, -, -, -, -, hadj, hBp⟩ := l8_U0_mem_props G σs hloc (by omega) hp
      have hmem := l8_fwdOcc_mem_sand G hd σ hsl1 hadj (l8_fullBall_mono G hBp (by omega))
      have hlog := l8_log_mem_sandLog hd hmem
      unfold fwdLog
      rwa [← l8_qd_eq_one_sub hd]
    · exact l8_zero_mem_sandLog hd hsl1
  | succ j ih =>
    exact l8_phi_mem_sandLog hd hsl1 (l8_portQ_mem_sandLog G hd σs ih p)

private lemma l8_zIter_supp (hd : 2 ≤ d) (σs : Walks.SlotLabel G d)
    {lamLo κ cb Cbias : ℝ} {lam : V → ℝ} {R : RegRows ι V}
    (hloc : RegLocal G d lamLo κ cb Cbias lam R) {s ℓ : ℕ} (hℓ : ℓ ≤ 2 * s)
    (σ : V → Bool) {j : ℕ} (hj : j ≤ ℓ) {p : V × Fin (d + 1)}
    (hp : l8_zIter G d σs (l8_z0 G d σs R s ℓ σ) j p ≠ 0) :
    ∃ i ∈ l8_Rs R s, ∃ β ∈ pfrom G (R.hd i), β.length ≤ ℓ + j + 1 ∧ β.getLastD (R.hd i) = p.1 := by
  induction j generalizing p with
  | zero =>
    have hpU0 : p ∈ l8_U0 G σs R s ℓ := by
      by_contra hnot
      exact hp (by simp [l8_zIter, l8_z0, hnot])
    obtain ⟨i, hiRs, γ, hγ, hp1, -, -, -, -⟩ := l8_U0_mem_props G σs hloc hℓ hpU0
    obtain ⟨β, -, hβmem, hβlen, -, hβlast⟩ := l8_fwdPaths_decomp hγ
    exact ⟨i, hiRs, β, hβmem, by omega, by rw [← hβlast, hp1]⟩
  | succ j ih =>
    have hQz_ne : (portQ G d σs *ᵥ l8_zIter G d σs (l8_z0 G d σs R s ℓ σ) j) p ≠ 0 := by
      intro h0
      apply hp
      simp only [l8_zIter, h0, l8_phi_zero hd]
    rw [l8_portQ_mulVec G hd σs _ p] at hQz_ne
    have hsum_ne : ∑ r ∈ univ.erase p.2,
        l8_zIter G d σs (l8_z0 G d σs R s ℓ σ) j (σs.jmap (p.1, r)) ≠ 0 := fun h0 =>
      hQz_ne (by rw [h0, mul_zero])
    obtain ⟨r, -, hr_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
    obtain ⟨i, hiRs, β, hβmem, hβlen, hβlast⟩ := ih (by omega) hr_ne
    rcases l8_jmap_adj_or_eq G σs (p.1, r) with heq | hadj
    · exact ⟨i, hiRs, β, hβmem, by omega, hβlast.trans heq⟩
    · obtain ⟨β', hβ'mem, hβ'len, hβ'last⟩ :=
        l8_pfrom_adj_step G hβmem hβlen (hβlast.symm ▸ hadj)
      exact ⟨i, hiRs, β', hβ'mem, by omega, hβ'last⟩

private lemma l8_zIter_eq_zero_of_not_mem_U1 (hd : 2 ≤ d) (σs : Walks.SlotLabel G d)
    {lamLo κ cb Cbias : ℝ} {lam : V → ℝ} {R : RegRows ι V}
    (hloc : RegLocal G d lamLo κ cb Cbias lam R) {s ℓ : ℕ} (hℓ : ℓ ≤ 2 * s)
    (σ : V → Bool) {j : ℕ} (hj : j ≤ ℓ) {p : V × Fin (d + 1)} (hp : p ∉ l8_U1 G d R s ℓ) :
    l8_zIter G d σs (l8_z0 G d σs R s ℓ σ) j p = 0 := by
  by_contra hne
  obtain ⟨i, hiRs, β, hβmem, hβlen, hβlast⟩ := l8_zIter_supp G hd σs hloc hℓ σ hj hne
  apply hp
  refine Finset.mem_biUnion.2 ⟨i, hiRs, Finset.mem_biUnion.2
    ⟨β, Finset.mem_filter.2 ⟨hβmem, by omega⟩, Finset.mem_image.2 ⟨p.2, Finset.mem_univ _, ?_⟩⟩⟩
  exact Prod.ext hβlast rfl

private lemma l8_zIter_exact (hd : 2 ≤ d) (σs : Walks.SlotLabel G d)
    {lamLo κ cb Cbias : ℝ} {lam : V → ℝ} {R : RegRows ι V}
    (hloc : RegLocal G d lamLo κ cb Cbias lam R) {s ℓ : ℕ} (hs4 : 4 ≤ s) (hℓq : 4 * ℓ ≤ s)
    (σ : V → Bool) :
    ∀ j ≤ ℓ, ∀ i ∈ l8_Rs R s, ∀ γ ∈ fwdPaths G (R.tl i) (R.hd i) (ℓ - j),
      l8_zIter G d σs (l8_z0 G d σs R s ℓ σ) j
        (γ.getLastD (R.tl i), σs.slot (γ.getLastD (R.tl i)) (γ.getD (ℓ - j) (R.tl i))) =
      fwdLog G d σ (s - ℓ + j) (γ.getD (ℓ - j) (R.tl i)) (γ.getLastD (R.tl i)) := by
  intro j
  induction j with
  | zero =>
    intro _ i hiRs γ hγ
    simp only [Nat.sub_zero, add_zero] at hγ ⊢
    have hpU0 : (γ.getLastD (R.tl i), σs.slot (γ.getLastD (R.tl i)) (γ.getD ℓ (R.tl i))) ∈
        l8_U0 G σs R s ℓ :=
      Finset.mem_biUnion.2 ⟨i, hiRs, Finset.mem_image.2 ⟨γ, hγ, rfl⟩⟩
    have hadj := l8_fwdPaths_last_adj hγ
    have hjmap := σs.jmap_edge hadj.symm
    simp only [l8_zIter, l8_z0, if_pos hpU0, hjmap]
  | succ j ih =>
    intro hj i hiRs γ hγ
    have hiF := (Finset.mem_filter.1 hiRs).2
    have hloc_i := hloc i hiF.2
    have hBi : SCCutsPre.FullBall G d (R.hd i) (2 * s) := hiF.1 ▸ hloc_i.2.2.2.1
    have haz_i : G.Adj (R.tl i) (R.hd i) := hloc_i.2.2.1
    obtain ⟨hadj, hdeg_v, hcard_v, hstep_w⟩ :=
      l8_fwdPaths_step hBi haz_i (by omega : ℓ - (j + 1) < 2 * s) hγ
    have hsub_eq : ℓ - (j + 1) + 1 = ℓ - j := by omega
    have hQ_eq : (portQ G d σs *ᵥ l8_zIter G d σs (l8_z0 G d σs R s ℓ σ) j)
        (γ.getLastD (R.tl i), σs.slot (γ.getLastD (R.tl i)) (γ.getD (ℓ - (j + 1)) (R.tl i))) =
        (d : ℝ)⁻¹ * ∑ w ∈ (G.neighborFinset (γ.getLastD (R.tl i))).erase
          (γ.getD (ℓ - (j + 1)) (R.tl i)),
          fwdLog G d σ (s - ℓ + j) (γ.getLastD (R.tl i)) w := by
      rw [l8_portQ_fullDeg_apply G hd σs _ hadj hdeg_v]
      congr 1
      refine Finset.sum_congr rfl fun w hw => ?_
      obtain ⟨hw_mem, hwu, hwv⟩ := hstep_w w hw
      have hw_mem' : γ ++ [w] ∈ fwdPaths G (R.tl i) (R.hd i) (ℓ - j) := hsub_eq ▸ hw_mem
      have hih := ih (by omega) i hiRs (γ ++ [w]) hw_mem'
      have hwu' : (γ ++ [w]).getD (ℓ - j) (R.tl i) = γ.getLastD (R.tl i) := by
        rw [← hsub_eq]; exact hwu
      rw [hwu', hwv] at hih
      exact hih
    have hlt_w : ∀ w ∈ (G.neighborFinset (γ.getLastD (R.tl i))).erase
        (γ.getD (ℓ - (j + 1)) (R.tl i)),
        fwdOcc G d σ (s - ℓ + j) (γ.getLastD (R.tl i)) w < 1 := by
      intro w _
      obtain ⟨k, hk⟩ : ∃ k, s - ℓ + j = k + 1 := ⟨s - ℓ + j - 1, by omega⟩
      rw [hk]
      unfold fwdOcc
      have hPr0 : 0 ≤ ∏ w' ∈ (G.neighborFinset w).erase (γ.getLastD (R.tl i)),
          (1 - fwdOcc G d σ k w w') :=
        Finset.prod_nonneg fun w' _ => by linarith [(l8_fwdOcc_mem G hd σ k w w').2]
      have hx0 : 0 ≤ lamc d * ∏ w' ∈ (G.neighborFinset w).erase (γ.getLastD (R.tl i)),
          (1 - fwdOcc G d σ k w w') := mul_nonneg (lamc_pos hd).le hPr0
      rw [div_lt_one (by linarith)]; linarith
    simp only [l8_zIter]
    rw [hQ_eq, ← l8_phi_eq_fwdLog G hd σ (s - ℓ + j) hcard_v hlt_w, Nat.add_assoc]

/-- Single-depth covering net construction and deterministic [L10] approximation (large.md §5.2). -/
private lemma l8_depth_net_approx (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (σs : Walks.SlotLabel G d) (Pj : Matrix (V × Fin (d + 1)) (V × Fin (d + 1)) ℝ)
    (hPjT : Pjᵀ = Pj) (hPjId : Pj * Pj = Pj)
    {lamLo κ cb Cbias : ℝ} {lam : V → ℝ} {R : RegRows ι V}
    (hw : ∀ i, 0 ≤ R.wt i) (hloc : RegLocal G d lamLo κ cb Cbias lam R)
    {δ Ccnt Z : ℝ} (hZpos : 0 < Z) (hCc : 0 ≤ Ccnt) (hcnt : RegCount δ Ccnt Z R)
    {m : ℕ} (hmult : RegMult m R)
    {ρ₁ Cρ γ L₀ C₁₀ C_cov α Ms : ℝ}
    (hρ1_pos : 0 < ρ₁) (hCρ : 0 ≤ Cρ) (hγ : 0 < γ) (hC₁₀ : 0 ≤ C₁₀) (hC_cov : 0 ≤ C_cov)
    (hα_γ : 4 * α * Real.log (d : ℝ) ≤ γ / 2) (hδ_γ : δ ≤ γ / 16)
    (hMs_0 : 0 ≤ Ms) (hMs_1 : Ms ≤ 1) (hMs_d : (d : ℝ) * Ms ≤ 1) (hMs_L0 : 3 * (d : ℝ) * Ms ≤ L₀)
    {s ℓ : ℕ} (hs4 : 4 ≤ s) (hℓ_le : (ℓ : ℝ) ≤ α * (s : ℝ)) (hℓq : 4 * ℓ ≤ s)
    (hsandLog_bd : ∀ t ∈ l8_sandLog d (s - ℓ), |t| ≤ Ms)
    (hPjDiag : ∀ r p, SCCutsPre.FullBall G d p.1 r →
      (∀ u, G.Adj p.1 u → σs.slot p.1 u = p.2 → SCCutsPre.FullBall G d u r) →
      Pj p p ≤ Cρ * Real.exp (-(γ * (r : ℝ))))
    (hCov : ∀ (T : Matrix (V × Fin (d + 1)) {p : V × Fin (d + 1) // p ∈ l8_U1 G d R s ℓ} ℝ) (a : ℝ),
      0 < a → ∃ N : Finset (V × Fin (d + 1) → ℝ), N.Nonempty ∧
        Real.log N.card ≤ (C_cov * ∑ i, ∑ j, T i j ^ 2) / a ^ 2 ∧
        ∀ u, ∑ j, u j ^ 2 ≤ 1 → ∃ y ∈ N, ∑ i, ((T *ᵥ u) i - y i) ^ 2 ≤ a ^ 2)
    (hL10' : ∀ (Nf : ℝ → ℝ) (Lip a : ℝ), 0 ≤ Lip → Lip ≤ L₀ → 0 ≤ a →
      (∀ t t', |Nf t - Nf t'| ≤ Lip * |t - t'|) →
      ∀ (z zh y : ℕ → V × Fin (d + 1) → ℝ),
        (∀ j, z (j + 1) = fun p => -(portQ G d σs *ᵥ z j) p + Nf ((portQ G d σs *ᵥ z j) p)) →
        (∀ j, Pj *ᵥ y j = y j) →
        (∀ j ≤ ℓ, ∑ p, ((Pj *ᵥ z j) p - y j p) ^ 2 ≤ a ^ 2) →
        zh 0 = y 0 →
        (∀ j, zh (j + 1) = fun p => y (j + 1) p +
          ((1 - Pj) *ᵥ fun q => -(portQ G d σs *ᵥ zh j) q + Nf ((portQ G d σs *ᵥ zh j) q)) p) →
        ∑ p, (z ℓ p - zh ℓ p) ^ 2 ≤ C₁₀ * (ρ₁ ^ (2 * ℓ) * ∑ p, z 0 p ^ 2 + a ^ 2)) :
    ∃ Ns : Finset (ι → ℝ),
      Ns.Nonempty ∧
      (∀ v ∈ Ns, ∀ i, ¬ (R.dep i = s ∧ 0 < R.wt i) → v i = 0) ∧
      Real.log Ns.card ≤
        (C_cov * Cρ * (2 * ((d : ℝ) + 1) ^ 2 * Ccnt) ^ 2) *
          ((s : ℝ) + 1) * (Real.exp (-(γ / 4))) ^ s * Z ∧
      (∀ σ, ∃ v ∈ Ns, ∑ i ∈ l8_Rs R s, (R.fvec G d σ i - v i) ^ 2 ≤
        (9 * (m : ℝ) * C₁₀) * (l8_Ds G d σs R ρ₁ s ℓ σ + (Real.exp (-(2 * δ))) ^ s * Z)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hlogd : 0 < Real.log (d : ℝ) := Real.log_pos hd1
  set K₁ : ℝ := 2 * ((d : ℝ) + 1) ^ 2 * Ccnt
  have hK₁0 : 0 ≤ K₁ := by positivity
  have hU₁_card : ((l8_U1 G d R s ℓ).card : ℝ) ≤ K₁ * (d : ℝ) ^ (2 * ℓ) * Real.exp (δ * (s : ℝ)) * Z :=
    l8_U1_card_le G hd hdeg R hcnt s ℓ
  have hU₁_Pj : ∀ p ∈ l8_U1 G d R s ℓ, Pj p p ≤ Cρ * Real.exp (-(γ * (s : ℝ))) := fun p hp =>
    l8_U1_Pj_le G σs hPjDiag hloc hs4 hℓq hp
  have hz_abs : ∀ σ j p, |l8_zIter G d σs (l8_z0 G d σs R s ℓ σ) j p| ≤ Ms := fun σ j p =>
    hsandLog_bd _ (l8_zIter_mem_sandLog G hd σs hloc hs4 hℓq σ j p)
  have hQz_abs : ∀ σ j p, |(portQ G d σs *ᵥ l8_zIter G d σs (l8_z0 G d σs R s ℓ σ) j) p| ≤ Ms :=
    fun σ j p => hsandLog_bd _
      (l8_portQ_mem_sandLog G hd σs (l8_zIter_mem_sandLog G hd σs hloc hs4 hℓq σ j) p)
  have hz_Nclip : ∀ σ j, l8_zIter G d σs (l8_z0 G d σs R s ℓ σ) (j + 1) =
      fun p => -(portQ G d σs *ᵥ l8_zIter G d σs (l8_z0 G d σs R s ℓ σ) j) p +
        l8_Nclip d Ms ((portQ G d σs *ᵥ l8_zIter G d σs (l8_z0 G d σs R s ℓ σ) j) p) := by
    intro σ j; funext p
    simp only [l8_zIter, l8_Nclip, l8_N]
    rw [l8_clip_eq_self (hQz_abs σ j p)]; ring
  -- Covering net via `hCov`
  set R_rad : ℝ := Ms * Real.sqrt ((l8_U1 G d R s ℓ).card : ℝ)
  set a_s : ℝ := Real.exp (-(δ * (s : ℝ))) * Real.sqrt Z
  have ha_s : 0 < a_s := mul_pos (Real.exp_pos _) (Real.sqrt_pos.2 hZpos)
  let Tmat : Matrix (V × Fin (d + 1)) {p : V × Fin (d + 1) // p ∈ l8_U1 G d R s ℓ} ℝ :=
    fun q p => R_rad * Pj q p.1
  obtain ⟨Nraw, hNraw_ne, hNraw_card, hNraw_cov⟩ := hCov Tmat a_s ha_s
  let Nstep : Finset (V × Fin (d + 1) → ℝ) := Nraw.image Pj.mulVec
  have hNstep_ne : Nstep.Nonempty := hNraw_ne.image _
  have hNstep_im : ∀ y ∈ Nstep, Pj.mulVec y = y := by
    intro y hy
    obtain ⟨y₀, -, rfl⟩ := Finset.mem_image.1 hy
    rw [Matrix.mulVec_mulVec, hPjId]
  -- Frobenius norm bound on `Tmat`
  have hFrob : ∑ q : V × Fin (d + 1), ∑ p : {p // p ∈ l8_U1 G d R s ℓ}, Tmat q p ^ 2 ≤
      Cρ * K₁ ^ 2 * (d : ℝ) ^ (4 * ℓ) * Real.exp ((2 * δ - γ) * (s : ℝ)) * Z ^ 2 := by
    have hcol : ∀ p : {p // p ∈ l8_U1 G d R s ℓ}, ∑ q : V × Fin (d + 1), Pj q p.1 ^ 2 = Pj p.1 p.1 := by
      intro p
      have h1 : (Pj * Pj) p.1 p.1 = Pj p.1 p.1 := by rw [hPjId]
      rw [← h1, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun q _ => ?_
      have hsym : Pj p.1 q = Pj q p.1 := by
        simpa [Matrix.transpose_apply] using (congrFun (congrFun hPjT p.1) q).symm
      rw [hsym, sq]
    have htr : ∑ q : V × Fin (d + 1), ∑ p : {p // p ∈ l8_U1 G d R s ℓ}, Tmat q p ^ 2 =
        R_rad ^ 2 * ∑ p : {p // p ∈ l8_U1 G d R s ℓ}, Pj p.1 p.1 := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [Tmat, mul_pow, ← Finset.mul_sum, hcol p]
    have hRrad_sq : R_rad ^ 2 ≤ ((l8_U1 G d R s ℓ).card : ℝ) := by
      simp only [R_rad, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      have hMs_sq : Ms ^ 2 ≤ 1 := by nlinarith
      nlinarith [Nat.cast_nonneg (α := ℝ) (l8_U1 G d R s ℓ).card]
    have hdiag_sum : ∑ p : {p // p ∈ l8_U1 G d R s ℓ}, Pj p.1 p.1 ≤
        ((l8_U1 G d R s ℓ).card : ℝ) * (Cρ * Real.exp (-(γ * (s : ℝ)))) := by
      calc ∑ p : {p // p ∈ l8_U1 G d R s ℓ}, Pj p.1 p.1
          ≤ ∑ _p : {p // p ∈ l8_U1 G d R s ℓ}, Cρ * Real.exp (-(γ * (s : ℝ))) :=
            Finset.sum_le_sum fun p _ => hU₁_Pj p.1 p.2
        _ = ((l8_U1 G d R s ℓ).card : ℝ) * (Cρ * Real.exp (-(γ * (s : ℝ)))) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    have hdiag_nn : 0 ≤ ∑ p : {p // p ∈ l8_U1 G d R s ℓ}, Pj p.1 p.1 :=
      Finset.sum_nonneg fun p _ => by rw [← hcol p]; exact Finset.sum_nonneg fun q _ => sq_nonneg _
    have hU₁_sq : ((l8_U1 G d R s ℓ).card : ℝ) ^ 2 ≤
        K₁ ^ 2 * (d : ℝ) ^ (4 * ℓ) * Real.exp (2 * δ * (s : ℝ)) * Z ^ 2 := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hU₁_card 2
      calc ((l8_U1 G d R s ℓ).card : ℝ) ^ 2
          ≤ (K₁ * (d : ℝ) ^ (2 * ℓ) * Real.exp (δ * (s : ℝ)) * Z) ^ 2 := h1
        _ = K₁ ^ 2 * (d : ℝ) ^ (4 * ℓ) * Real.exp (2 * δ * (s : ℝ)) * Z ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, ← pow_mul, show 2 * ℓ * 2 = 4 * ℓ by ring,
              ← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (δ * (s : ℝ)) = 2 * δ * (s : ℝ) by
                push_cast; ring]
    rw [htr]
    calc R_rad ^ 2 * ∑ p : {p // p ∈ l8_U1 G d R s ℓ}, Pj p.1 p.1
        ≤ ((l8_U1 G d R s ℓ).card : ℝ) *
            (((l8_U1 G d R s ℓ).card : ℝ) * (Cρ * Real.exp (-(γ * (s : ℝ))))) :=
          mul_le_mul hRrad_sq hdiag_sum hdiag_nn (Nat.cast_nonneg _)
      _ = Cρ * ((l8_U1 G d R s ℓ).card : ℝ) ^ 2 * Real.exp (-(γ * (s : ℝ))) := by ring
      _ ≤ Cρ * (K₁ ^ 2 * (d : ℝ) ^ (4 * ℓ) * Real.exp (2 * δ * (s : ℝ)) * Z ^ 2) *
            Real.exp (-(γ * (s : ℝ))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hU₁_sq hCρ) (Real.exp_pos _).le
      _ = Cρ * K₁ ^ 2 * (d : ℝ) ^ (4 * ℓ) *
            (Real.exp (2 * δ * (s : ℝ)) * Real.exp (-(γ * (s : ℝ)))) * Z ^ 2 := by ring
      _ = Cρ * K₁ ^ 2 * (d : ℝ) ^ (4 * ℓ) * Real.exp ((2 * δ - γ) * (s : ℝ)) * Z ^ 2 := by
          rw [← Real.exp_add, show 2 * δ * (s : ℝ) + -(γ * (s : ℝ)) = (2 * δ - γ) * (s : ℝ) by ring]
  have hlog_Nstep : Real.log Nstep.card ≤ C_cov * Cρ * K₁ ^ 2 * (Real.exp (-(γ / 4))) ^ s * Z := by
    have hpos : (0 : ℝ) < Nstep.card := Nat.cast_pos.2 hNstep_ne.card_pos
    have hle : (Nstep.card : ℝ) ≤ Nraw.card := by exact_mod_cast Finset.card_image_le
    have ha_sq : a_s ^ 2 = Real.exp (-(2 * δ * (s : ℝ))) * Z := by
      simp only [a_s, mul_pow, Real.sq_sqrt hZpos.le, ← Real.exp_nat_mul]
      congr 2; push_cast; ring
    have hd_4ℓ : (d : ℝ) ^ (4 * ℓ) ≤ Real.exp ((4 * α * Real.log (d : ℝ)) * (s : ℝ)) := by
      have h1 : (d : ℝ) ^ (4 * ℓ) = Real.exp (((4 * ℓ : ℕ) : ℝ) * Real.log (d : ℝ)) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hd0]; congr 1; ring
      rw [h1]
      apply Real.exp_le_exp.2
      have h2 : ((4 * ℓ : ℕ) : ℝ) ≤ 4 * α * (s : ℝ) := by push_cast; linarith
      nlinarith
    have hexp_comb : Real.exp ((4 * α * Real.log (d : ℝ)) * (s : ℝ)) *
        Real.exp ((2 * δ - γ) * (s : ℝ)) / Real.exp (-(2 * δ * (s : ℝ))) ≤
        (Real.exp (-(γ / 4))) ^ s := by
      rw [← Real.exp_add, ← Real.exp_sub, ← Real.exp_nat_mul]
      apply Real.exp_le_exp.2
      have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
      nlinarith [hα_γ, hδ_γ]
    have hZne : Z ≠ 0 := hZpos.ne'
    have hexpne : Real.exp (-(2 * δ * (s : ℝ))) ≠ 0 := (Real.exp_pos _).ne'
    calc Real.log Nstep.card ≤ Real.log Nraw.card := Real.log_le_log hpos hle
      _ ≤ C_cov * (∑ q, ∑ p, Tmat q p ^ 2) / a_s ^ 2 := hNraw_card
      _ ≤ C_cov * (Cρ * K₁ ^ 2 * (d : ℝ) ^ (4 * ℓ) * Real.exp ((2 * δ - γ) * (s : ℝ)) * Z ^ 2) /
            (Real.exp (-(2 * δ * (s : ℝ))) * Z) := by
          rw [ha_sq]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hFrob hC_cov) (by positivity)
      _ = (C_cov * Cρ * K₁ ^ 2) * ((d : ℝ) ^ (4 * ℓ) * Real.exp ((2 * δ - γ) * (s : ℝ)) /
            Real.exp (-(2 * δ * (s : ℝ)))) * Z := by field_simp
      _ ≤ (C_cov * Cρ * K₁ ^ 2) * (Real.exp ((4 * α * Real.log (d : ℝ)) * (s : ℝ)) *
            Real.exp ((2 * δ - γ) * (s : ℝ)) / Real.exp (-(2 * δ * (s : ℝ)))) * Z := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) hZpos.le
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hd_4ℓ (Real.exp_pos _).le) (Real.exp_pos _).le
      _ ≤ C_cov * Cρ * K₁ ^ 2 * (Real.exp (-(γ / 4))) ^ s * Z := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_comb (by positivity)) hZpos.le
  -- Each `Pj *ᵥ z_iter σ j` (`j ≤ ℓ`) is within `a_s` of `Nstep`
  have hNstep_cov : ∀ σ j, j ≤ ℓ → ∃ y ∈ Nstep,
      ∑ p, (Pj.mulVec (l8_zIter G d σs (l8_z0 G d σs R s ℓ σ) j) p - y p) ^ 2 ≤ a_s ^ 2 := by
    intro σ j hj
    let u : {p : V × Fin (d + 1) // p ∈ l8_U1 G d R s ℓ} → ℝ := fun p =>
      if R_rad = 0 then 0 else l8_zIter G d σs (l8_z0 G d σs R s ℓ σ) j p.1 / R_rad
    have hu_norm : ∑ p : {p // p ∈ l8_U1 G d R s ℓ}, u p ^ 2 ≤ 1 := by
      by_cases hR0 : R_rad = 0
      · simp [u, hR0]
      · have hRpos : 0 < R_rad := lt_of_le_of_ne (by positivity) (Ne.symm hR0)
        simp only [u, if_neg hR0, div_pow, ← Finset.sum_div]
        rw [div_le_one (sq_pos_of_pos hRpos)]
        calc ∑ p : {p // p ∈ l8_U1 G d R s ℓ}, l8_zIter G d σs (l8_z0 G d σs R s ℓ σ) j p.1 ^ 2
            ≤ ∑ _p : {p // p ∈ l8_U1 G d R s ℓ}, Ms ^ 2 := Finset.sum_le_sum fun p _ => by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hz_abs σ j p.1) 2
          _ = ((l8_U1 G d R s ℓ).card : ℝ) * Ms ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
          _ = R_rad ^ 2 := by
              simp only [R_rad, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
    have hTu_eq : Tmat.mulVec u = Pj.mulVec (l8_zIter G d σs (l8_z0 G d σs R s ℓ σ) j) := by
      ext q
      simp only [Matrix.mulVec, dotProduct, Tmat, u]
      by_cases hR0 : R_rad = 0
      · simp only [hR0, zero_mul, ↓reduceIte, mul_zero, Finset.sum_const_zero]
        symm
        refine Finset.sum_eq_zero fun p _ => ?_
        by_cases hp : p ∈ l8_U1 G d R s ℓ
        · have hMs0 : Ms = 0 := by
            have hUpos : (0 : ℝ) < Real.sqrt ((l8_U1 G d R s ℓ).card : ℝ) :=
              Real.sqrt_pos.2 (Nat.cast_pos.2 (Finset.card_pos.2 ⟨p, hp⟩))
            rcases mul_eq_zero.1 hR0 with h | h
            · exact h
            · exact absurd h hUpos.ne'
          have hz0 : l8_zIter G d σs (l8_z0 G d σs R s ℓ σ) j p = 0 :=
            abs_nonpos_iff.1 (hMs0 ▸ hz_abs σ j p)
          rw [hz0, mul_zero]
        · rw [l8_zIter_eq_zero_of_not_mem_U1 G hd σs hloc (by omega) σ hj hp, mul_zero]
      · simp only [if_neg hR0]
        have hsum1 : ∑ p : {p // p ∈ l8_U1 G d R s ℓ},
              R_rad * Pj q p.1 * (l8_zIter G d σs (l8_z0 G d σs R s ℓ σ) j p.1 / R_rad) =
            ∑ p ∈ l8_U1 G d R s ℓ, Pj q p * l8_zIter G d σs (l8_z0 G d σs R s ℓ σ) j p := by
          rw [← Finset.sum_coe_sort (l8_U1 G d R s ℓ)
            (fun p => Pj q p * l8_zIter G d σs (l8_z0 G d σs R s ℓ σ) j p)]
          refine Finset.sum_congr rfl fun p _ => by field_simp [hR0]
        rw [hsum1]
        refine Finset.sum_subset (Finset.subset_univ (l8_U1 G d R s ℓ)) fun p _ hp => ?_
        rw [l8_zIter_eq_zero_of_not_mem_U1 G hd σs hloc (by omega) σ hj hp, mul_zero]
    obtain ⟨y₀, hy₀, hdist⟩ := hNraw_cov u hu_norm
    rw [hTu_eq] at hdist
    refine ⟨Pj.mulVec y₀, Finset.mem_image.2 ⟨y₀, hy₀, rfl⟩, ?_⟩
    have hproj : ∀ p, Pj.mulVec (l8_zIter G d σs (l8_z0 G d σs R s ℓ σ) j) p - Pj.mulVec y₀ p =
        Pj.mulVec (Pj.mulVec (l8_zIter G d σs (l8_z0 G d σs R s ℓ σ) j) - y₀) p := fun p => by
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hPjId]; rfl
    simp only [hproj]
    exact (l8_proj_le_sq Pj hPjT hPjId _).trans hdist
  -- Build single-depth net `Ns` from `(ℓ + 1)`-tuples in `Nstep`
  let yseqOf : (Fin (ℓ + 1) → V × Fin (d + 1) → ℝ) → ℕ → V × Fin (d + 1) → ℝ := fun g j =>
    if hj : j < ℓ + 1 then g ⟨j, hj⟩ else 0
  let toRowVec : (Fin (ℓ + 1) → V × Fin (d + 1) → ℝ) → (ι → ℝ) := fun g i =>
    if i ∈ l8_Rs R s then
      Real.sqrt (R.wt i) *
        l8_gclip d (l8_zhIter G d σs Pj Ms (yseqOf g) ℓ (R.hd i, σs.slot (R.hd i) (R.tl i)))
    else 0
  let Tuples : Finset (Fin (ℓ + 1) → V × Fin (d + 1) → ℝ) :=
    Fintype.piFinset fun _ : Fin (ℓ + 1) => Nstep
  let Ns : Finset (ι → ℝ) := Tuples.image toRowVec
  have hTup_ne : Tuples.Nonempty := by
    obtain ⟨y₀, hy₀⟩ := hNstep_ne
    exact ⟨fun _ => y₀, Fintype.mem_piFinset.2 fun _ => hy₀⟩
  have hNs_ne : Ns.Nonempty := hTup_ne.image toRowVec
  have hNs_supp : ∀ v ∈ Ns, ∀ i, ¬ (R.dep i = s ∧ 0 < R.wt i) → v i = 0 := by
    intro v hv i hi
    obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hv
    have hnot : i ∉ l8_Rs R s := fun h => hi (Finset.mem_filter.1 h).2
    simp [toRowVec, hnot]
  have hNs_card : Real.log Ns.card ≤
      (C_cov * Cρ * K₁ ^ 2) * ((s : ℝ) + 1) * (Real.exp (-(γ / 4))) ^ s * Z := by
    have hpos : (0 : ℝ) < Ns.card := Nat.cast_pos.2 hNs_ne.card_pos
    have hcard_le : (Ns.card : ℝ) ≤ (Nstep.card : ℝ) ^ (ℓ + 1) := by
      have h1 : Ns.card ≤ Tuples.card := Finset.card_image_le
      have h2 : Tuples.card = Nstep.card ^ (ℓ + 1) := by
        simp [Tuples, Fintype.card_piFinset, Finset.prod_const, Fintype.card_fin]
      exact_mod_cast h2 ▸ h1
    have hℓ1 : ((ℓ + 1 : ℕ) : ℝ) ≤ (s : ℝ) + 1 := by
      have : ℓ ≤ s := by omega
      exact_mod_cast Nat.add_le_add_right this 1
    calc Real.log Ns.card ≤ Real.log ((Nstep.card : ℝ) ^ (ℓ + 1)) := Real.log_le_log hpos hcard_le
      _ = ((ℓ + 1 : ℕ) : ℝ) * Real.log Nstep.card := Real.log_pow _ _
      _ ≤ ((ℓ + 1 : ℕ) : ℝ) * (C_cov * Cρ * K₁ ^ 2 * (Real.exp (-(γ / 4))) ^ s * Z) :=
          mul_le_mul_of_nonneg_left hlog_Nstep (Nat.cast_nonneg _)
      _ ≤ ((s : ℝ) + 1) * (C_cov * Cρ * K₁ ^ 2 * (Real.exp (-(γ / 4))) ^ s * Z) :=
          mul_le_mul_of_nonneg_right hℓ1 (by positivity)
      _ = (C_cov * Cρ * K₁ ^ 2) * ((s : ℝ) + 1) * (Real.exp (-(γ / 4))) ^ s * Z := by ring
  -- Approximation bound via `hL10'` + `l8_gclip_lip` + `RegMult`
  have hNs_approx : ∀ σ, ∃ v ∈ Ns, ∑ i ∈ l8_Rs R s, (R.fvec G d σ i - v i) ^ 2 ≤
      (9 * (m : ℝ) * C₁₀) * (l8_Ds G d σs R ρ₁ s ℓ σ + (Real.exp (-(2 * δ))) ^ s * Z) := by
    intro σ
    choose yfin hyfin_mem hyfin_dist using
      fun j : Fin (ℓ + 1) => hNstep_cov σ j.1 (Nat.lt_succ_iff.1 j.2)
    have hyfin_tup : yfin ∈ Tuples := Fintype.mem_piFinset.2 hyfin_mem
    refine ⟨toRowVec yfin, Finset.mem_image.2 ⟨yfin, hyfin_tup, rfl⟩, ?_⟩
    have hyseq_im : ∀ j, Pj.mulVec (yseqOf yfin j) = yseqOf yfin j := fun j => by
      simp only [yseqOf]
      split_ifs with hj
      · exact hNstep_im _ (hyfin_mem ⟨j, hj⟩)
      · exact Matrix.mulVec_zero Pj
    have hyseq_dist : ∀ j ≤ ℓ,
        ∑ p, (Pj.mulVec (l8_zIter G d σs (l8_z0 G d σs R s ℓ σ) j) p - yseqOf yfin j p) ^ 2 ≤ a_s ^ 2 := by
      intro j hj
      have hj' : j < ℓ + 1 := Nat.lt_succ_of_le hj
      simpa only [yseqOf, dif_pos hj'] using hyfin_dist ⟨j, hj'⟩
    have hL10_res := hL10' (l8_Nclip d Ms) (3 * (d : ℝ) * Ms) a_s
      (by positivity) hMs_L0 ha_s.le (l8_Nclip_lip hd hMs_0 hMs_d)
      (l8_zIter G d σs (l8_z0 G d σs R s ℓ σ)) (l8_zhIter G d σs Pj Ms (yseqOf yfin)) (yseqOf yfin)
      (hz_Nclip σ) hyseq_im hyseq_dist rfl (fun _ => rfl)
    have hz0_sum : ∑ p, l8_zIter G d σs (l8_z0 G d σs R s ℓ σ) 0 p ^ 2 =
        ∑ p ∈ l8_U0 G σs R s ℓ, l8_z0 G d σs R s ℓ σ p ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp => ?_
      simp [l8_z0, hp]
    have ha_sq : a_s ^ 2 = (Real.exp (-(2 * δ))) ^ s * Z := by
      simp only [a_s, mul_pow, Real.sq_sqrt hZpos.le, ← Real.exp_nat_mul]
      congr 2; push_cast; ring
    have hconv : ∑ i ∈ l8_Rs R s, (R.fvec G d σ i - toRowVec yfin i) ^ 2 ≤
        9 * (m : ℝ) * ∑ p, (l8_zIter G d σs (l8_z0 G d σs R s ℓ σ) ℓ p -
          l8_zhIter G d σs Pj Ms (yseqOf yfin) ℓ p) ^ 2 := by
      have hpt : ∀ i ∈ l8_Rs R s, (R.fvec G d σ i - toRowVec yfin i) ^ 2 ≤
          9 * (l8_zIter G d σs (l8_z0 G d σs R s ℓ σ) ℓ (R.hd i, σs.slot (R.hd i) (R.tl i)) -
            l8_zhIter G d σs Pj Ms (yseqOf yfin) ℓ (R.hd i, σs.slot (R.hd i) (R.tl i))) ^ 2 := by
        intro i hiRs
        have hiF := (Finset.mem_filter.1 hiRs).2
        have hloc_i := hloc i hiF.2
        have hwt_le : R.wt i ≤ 1 := hloc_i.1
        have haz_i : G.Adj (R.tl i) (R.hd i) := hloc_i.2.2.1
        have h0mem : [R.tl i, R.hd i] ∈ fwdPaths G (R.tl i) (R.hd i) (ℓ - ℓ) := by
          rw [Nat.sub_self, l8_fwdPaths_zero haz_i]; simp
        have hex : l8_zIter G d σs (l8_z0 G d σs R s ℓ σ) ℓ (R.hd i, σs.slot (R.hd i) (R.tl i)) =
            fwdLog G d σ s (R.tl i) (R.hd i) := by
          have h1 := l8_zIter_exact G hd σs hloc hs4 hℓq σ ℓ le_rfl i hiRs [R.tl i, R.hd i] h0mem
          have hs_eq : s - ℓ + ℓ = s := Nat.sub_add_cancel (by omega)
          have hget0 : ([R.tl i, R.hd i]).getD (ℓ - ℓ) (R.tl i) = R.tl i := by simp
          have hlast0 : ([R.tl i, R.hd i]).getLastD (R.tl i) = R.hd i := by simp
          rwa [hget0, hlast0, hs_eq] at h1
        have hocc_lt : fwdOcc G d σ s (R.tl i) (R.hd i) < 1 := by
          obtain ⟨k, hk⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
          rw [hk]; unfold fwdOcc
          have hPr0 : 0 ≤ ∏ w' ∈ (G.neighborFinset (R.hd i)).erase (R.tl i),
              (1 - fwdOcc G d σ k (R.hd i) w') :=
            Finset.prod_nonneg fun w' _ => by linarith [(l8_fwdOcc_mem G hd σ k (R.hd i) w').2]
          have hx0 : 0 ≤ lamc d * _ := mul_nonneg (lamc_pos hd).le hPr0
          rw [div_lt_one (by linarith)]; linarith
        have hlog_bd : |fwdLog G d σ s (R.tl i) (R.hd i)| ≤ 1 := by
          rw [← hex]; exact (hz_abs σ ℓ _).trans hMs_1
        have hf_eq : R.fvec G d σ i = Real.sqrt (R.wt i) *
            l8_gclip d (l8_zIter G d σs (l8_z0 G d σs R s ℓ σ) ℓ (R.hd i, σs.slot (R.hd i) (R.tl i))) := by
          unfold RegRows.fvec RegRows.F
          rw [hiF.1, hex, l8_gclip_eq_fwdF G hd σ s (R.tl i) (R.hd i) hocc_lt hlog_bd]
        rw [hf_eq]
        simp only [toRowVec, if_pos hiRs]
        have hlip := l8_gclip_lip hd
          (l8_zIter G d σs (l8_z0 G d σs R s ℓ σ) ℓ (R.hd i, σs.slot (R.hd i) (R.tl i)))
          (l8_zhIter G d σs Pj Ms (yseqOf yfin) ℓ (R.hd i, σs.slot (R.hd i) (R.tl i)))
        have hsq : (l8_gclip d (l8_zIter G d σs (l8_z0 G d σs R s ℓ σ) ℓ (R.hd i, σs.slot (R.hd i) (R.tl i))) -
            l8_gclip d (l8_zhIter G d σs Pj Ms (yseqOf yfin) ℓ (R.hd i, σs.slot (R.hd i) (R.tl i)))) ^ 2 ≤
            9 * (l8_zIter G d σs (l8_z0 G d σs R s ℓ σ) ℓ (R.hd i, σs.slot (R.hd i) (R.tl i)) -
              l8_zhIter G d σs Pj Ms (yseqOf yfin) ℓ (R.hd i, σs.slot (R.hd i) (R.tl i))) ^ 2 := by
          have := pow_le_pow_left₀ (abs_nonneg _) hlip 2
          have h3 : (3 : ℝ) ^ 2 = 9 := by norm_num
          simpa [mul_pow, sq_abs, h3] using this
        calc (Real.sqrt (R.wt i) * l8_gclip d _ - Real.sqrt (R.wt i) * l8_gclip d _) ^ 2
            = R.wt i * (l8_gclip d _ - l8_gclip d _) ^ 2 := by
              rw [← mul_sub, mul_pow, Real.sq_sqrt (hw i)]
          _ ≤ 1 * (9 * _) := mul_le_mul hwt_le hsq (sq_nonneg _) zero_le_one
          _ = 9 * _ := one_mul _
      let portOf : ι → V × Fin (d + 1) := fun i => (R.hd i, σs.slot (R.hd i) (R.tl i))
      have hfib : ∀ p : V × Fin (d + 1), ((l8_Rs R s).filter (fun i => portOf i = p)).card ≤ m := by
        intro p
        by_cases hne : ((l8_Rs R s).filter (fun i => portOf i = p)).Nonempty
        · obtain ⟨i₀, hi₀⟩ := hne
          have hi₀Rs := (Finset.mem_filter.1 hi₀).1
          have hi₀p : portOf i₀ = p := (Finset.mem_filter.1 hi₀).2
          have hsub : (l8_Rs R s).filter (fun i => portOf i = p) ⊆
              univ.filter (fun i => R.dep i = s ∧ R.tl i = R.tl i₀ ∧ R.hd i = R.hd i₀ ∧ 0 < R.wt i) := by
            intro i hi
            obtain ⟨hiRs, hip⟩ := Finset.mem_filter.1 hi
            have hiF := (Finset.mem_filter.1 hiRs).2
            have hi₀F := (Finset.mem_filter.1 hi₀Rs).2
            have hloc_i := hloc i hiF.2
            have hloc_0 := hloc i₀ hi₀F.2
            have hhd : R.hd i = R.hd i₀ := congrArg Prod.fst (hip.trans hi₀p.symm)
            have hsl : σs.slot (R.hd i₀) (R.tl i) = σs.slot (R.hd i₀) (R.tl i₀) := by
              have := congrArg Prod.snd (hip.trans hi₀p.symm)
              dsimp only [portOf] at this
              rwa [hhd] at this
            have htl : R.tl i = R.tl i₀ :=
              σs.inj (hhd ▸ hloc_i.2.2.1.symm) hloc_0.2.2.1.symm hsl
            exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hiF.1, htl, hhd, hiF.2⟩
          exact (Finset.card_le_card hsub).trans (hmult s (R.tl i₀) (R.hd i₀))
        · rw [Finset.not_nonempty_iff_eq_empty.1 hne]; simp
      calc ∑ i ∈ l8_Rs R s, (R.fvec G d σ i - toRowVec yfin i) ^ 2
          ≤ ∑ i ∈ l8_Rs R s, 9 * (l8_zIter G d σs (l8_z0 G d σs R s ℓ σ) ℓ (portOf i) -
              l8_zhIter G d σs Pj Ms (yseqOf yfin) ℓ (portOf i)) ^ 2 :=
            Finset.sum_le_sum hpt
        _ = 9 * ∑ p : V × Fin (d + 1), ∑ i ∈ (l8_Rs R s).filter (fun i => portOf i = p),
              (l8_zIter G d σs (l8_z0 G d σs R s ℓ σ) ℓ (portOf i) -
                l8_zhIter G d σs Pj Ms (yseqOf yfin) ℓ (portOf i)) ^ 2 := by
            rw [← Finset.mul_sum, Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
        _ ≤ 9 * ∑ p : V × Fin (d + 1), (m : ℝ) *
              (l8_zIter G d σs (l8_z0 G d σs R s ℓ σ) ℓ p -
                l8_zhIter G d σs Pj Ms (yseqOf yfin) ℓ p) ^ 2 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => ?_) (by norm_num)
            have heq : ∑ i ∈ (l8_Rs R s).filter (fun i => portOf i = p),
                (l8_zIter G d σs (l8_z0 G d σs R s ℓ σ) ℓ (portOf i) -
                  l8_zhIter G d σs Pj Ms (yseqOf yfin) ℓ (portOf i)) ^ 2 =
                (((l8_Rs R s).filter (fun i => portOf i = p)).card : ℝ) *
                  (l8_zIter G d σs (l8_z0 G d σs R s ℓ σ) ℓ p -
                    l8_zhIter G d σs Pj Ms (yseqOf yfin) ℓ p) ^ 2 := by
              rw [Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.1 hi).2]),
                Finset.sum_const, nsmul_eq_mul]
            rw [heq]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hfib p) (sq_nonneg _)
        _ = 9 * (m : ℝ) * ∑ p, (l8_zIter G d σs (l8_z0 G d σs R s ℓ σ) ℓ p -
              l8_zhIter G d σs Pj Ms (yseqOf yfin) ℓ p) ^ 2 := by
            rw [← Finset.mul_sum]; ring
    rw [hz0_sum, ha_sq] at hL10_res
    calc ∑ i ∈ l8_Rs R s, (R.fvec G d σ i - toRowVec yfin i) ^ 2
        ≤ 9 * (m : ℝ) * ∑ p, (l8_zIter G d σs (l8_z0 G d σs R s ℓ σ) ℓ p -
            l8_zhIter G d σs Pj Ms (yseqOf yfin) ℓ p) ^ 2 := hconv
      _ ≤ 9 * (m : ℝ) * (C₁₀ * (l8_Ds G d σs R ρ₁ s ℓ σ + (Real.exp (-(2 * δ))) ^ s * Z)) :=
          mul_le_mul_of_nonneg_left hL10_res (by positivity)
      _ = (9 * (m : ℝ) * C₁₀) * (l8_Ds G d σs R ρ₁ s ℓ σ + (Real.exp (-(2 * δ))) ^ s * Z) := by ring
  exact ⟨Ns, hNs_ne, hNs_supp, hNs_card, hNs_approx⟩

/-- Single-depth expectation bound `e^{δ s} E[D'_s] ≤ C_E Z` via (L3) (large.md §5.3). -/
private lemma l8_depth_expect_Ds (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (σs : Walks.SlotLabel G d) {lamLo κ cb Cbias : ℝ} {lam : V → ℝ}
    (hlam0 : ∀ x, 0 ≤ lam x) {R : RegRows ι V}
    (hloc : RegLocal G d lamLo κ cb Cbias lam R)
    {δ Ccnt Z : ℝ} (hZpos : 0 < Z) (hCc : 0 ≤ Ccnt) (hcnt : RegCount δ Ccnt Z R)
    {ρ₁ c₂ C₃ α C_sand : ℝ} (hρ1_pos : 0 < ρ₁) (hC₃ : 0 ≤ C₃)
    (hd_ρ1_sq : (d : ℝ) * ρ₁ ^ 2 = (d : ℝ) ^ (1 / 10 : ℝ))
    (hα_c2 : α * Real.log (d : ℝ) / 10 ≤ c₂ / 20) (hδ_c2 : δ ≤ c₂ / 16)
    {s ℓ : ℕ} (hs4 : 4 ≤ s) (hℓ_le : (ℓ : ℝ) ≤ α * (s : ℝ)) (hℓq : 4 * ℓ ≤ s)
    (hℓ_cb : ℓ ≤ ⌊cb * (s : ℝ)⌋₊)
    (hSand : |(SCAng.fwd d)^[s - ℓ] 0 - (SCAng.fwd d)^[s - ℓ - 1] 0| ≤
      C_sand / Real.sqrt ((s - ℓ : ℕ) : ℝ))
    (hCsand_q : C_sand / Real.sqrt ((s - ℓ : ℕ) : ℝ) ≤ qd d / 2)
    (hL3'' : ∀ a z, G.Adj a z → SCCutsPre.FullBall G d z (2 * s) →
      CritBranch G d lamLo lam a z s → BiasOK G d lam a z ⌊cb * (s : ℝ)⌋₊ (Cbias * Real.exp (-(κ * (s : ℝ)))) →
      ∀ γ ∈ fwdPaths G a z ℓ,
        expect (SCProb.hcMu G lam) (fun σ => |fwdF G d σ (s - ℓ) (γ.getD ℓ a) (γ.getLastD a)|) ≤
          C₃ * Real.exp (-(c₂ * (s : ℝ)))) :
    Real.exp (δ * (s : ℝ)) * expect (SCProb.hcMu G lam) (l8_Ds G d σs R ρ₁ s ℓ) ≤
      ((4 / qd d ^ 2) * C₃ * Ccnt) * Z := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hlogd : 0 < Real.log (d : ℝ) := Real.log_pos hd1
  have hqd0 : 0 < qd d := qd_pos hd
  have hμ0 : ∀ σ, 0 ≤ SCProb.hcMu G lam σ := hcMu_nonneg G hlam0
  have hsl1 : 1 ≤ s - ℓ := by omega
  have hU₀_card := l8_U0_card_le G hdeg σs R hcnt s ℓ
  have hz₀_le_F : ∀ σ, ∀ p ∈ l8_U0 G σs R s ℓ, l8_z0 G d σs R s ℓ σ p ^ 2 ≤
      (4 / qd d ^ 2) * |fwdF G d σ (s - ℓ) (σs.jmap p).1 p.1| := by
    intro σ p hp
    obtain ⟨-, -, -, -, -, -, -, hadj, hBp⟩ := l8_U0_mem_props G σs hloc (by omega) hp
    have hsand := l8_fwdOcc_mem_sand G hd σ hsl1 hadj (l8_fullBall_mono G hBp (by omega))
    have hfx := SCAng.sand_fixed hd hsl1
    have hxd : |fwdOcc G d σ (s - ℓ) (σs.jmap p).1 p.1 - 1 / (d : ℝ)| ≤ qd d / 2 :=
      (l8_abs_sub_le_of_uIcc hsand hfx).trans (hSand.trans hCsand_q)
    have h1x : 1 / 2 ≤ (1 - fwdOcc G d σ (s - ℓ) (σs.jmap p).1 p.1) / qd d := by
      rw [le_div_iff₀ hqd0]
      have hqd_eq : 1 - 1 / (d : ℝ) = qd d := by rw [one_div, l8_qd_eq_one_sub hd]
      linarith [(abs_le.1 hxd).2]
    have hlog := l8_log_sub_le h1x (by norm_num : (1 / 2 : ℝ) ≤ 1)
    rw [Real.log_one, sub_zero] at hlog
    have hdiff : (1 - fwdOcc G d σ (s - ℓ) (σs.jmap p).1 p.1) / qd d - 1 =
        fwdF G d σ (s - ℓ) (σs.jmap p).1 p.1 / qd d := by
      unfold fwdF
      rw [div_sub_one hqd0.ne', l8_qd_eq_one_sub hd]
      congr 1; ring
    rw [hdiff, abs_div, abs_of_pos hqd0] at hlog
    have hz_abs' : |l8_z0 G d σs R s ℓ σ p| ≤ (2 / qd d) * |fwdF G d σ (s - ℓ) (σs.jmap p).1 p.1| := by
      simp only [l8_z0, if_pos hp]
      unfold fwdLog
      rw [← l8_qd_eq_one_sub hd]
      exact hlog.trans_eq (by ring)
    have hF1 : |fwdF G d σ (s - ℓ) (σs.jmap p).1 p.1| ≤ 1 :=
      (sq_le_one_iff_abs_le_one _).1 (l8_fwdF_sq_le_one G hd σ _ _ _)
    calc l8_z0 G d σs R s ℓ σ p ^ 2 = |l8_z0 G d σs R s ℓ σ p| ^ 2 := (sq_abs _).symm
      _ ≤ ((2 / qd d) * |fwdF G d σ (s - ℓ) (σs.jmap p).1 p.1|) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hz_abs' 2
      _ = (4 / qd d ^ 2) * |fwdF G d σ (s - ℓ) (σs.jmap p).1 p.1| ^ 2 := by ring
      _ ≤ (4 / qd d ^ 2) * |fwdF G d σ (s - ℓ) (σs.jmap p).1 p.1| := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          nlinarith [abs_nonneg (fwdF G d σ (s - ℓ) (σs.jmap p).1 p.1)]
  have hEp : ∀ p ∈ l8_U0 G σs R s ℓ,
      expect (SCProb.hcMu G lam) (fun σ => l8_z0 G d σs R s ℓ σ p ^ 2) ≤
        (4 / qd d ^ 2) * C₃ * Real.exp (-(c₂ * (s : ℝ))) := by
    intro p hp
    obtain ⟨i, hiRs, γ, hγ, hp1, hpu, -, -, -⟩ := l8_U0_mem_props G σs hloc (by omega) hp
    have hiF := (Finset.mem_filter.1 hiRs).2
    have hloc_i := hloc i hiF.2
    have hL3_p := hL3'' (R.tl i) (R.hd i) hloc_i.2.2.1 (hiF.1 ▸ hloc_i.2.2.2.1)
      (hiF.1 ▸ hloc_i.2.2.2.2.1) (hiF.1 ▸ hloc_i.2.2.2.2.2) γ hγ
    rw [← hpu, ← hp1] at hL3_p
    calc expect (SCProb.hcMu G lam) (fun σ => l8_z0 G d σs R s ℓ σ p ^ 2)
        ≤ expect (SCProb.hcMu G lam) (fun σ => (4 / qd d ^ 2) *
            |fwdF G d σ (s - ℓ) (σs.jmap p).1 p.1|) :=
          Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hz₀_le_F σ p hp) (hμ0 σ)
      _ = (4 / qd d ^ 2) * expect (SCProb.hcMu G lam)
            (fun σ => |fwdF G d σ (s - ℓ) (σs.jmap p).1 p.1|) := by
          unfold SCPositive.expect; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun σ _ => by ring
      _ ≤ (4 / qd d ^ 2) * (C₃ * Real.exp (-(c₂ * (s : ℝ)))) :=
          mul_le_mul_of_nonneg_left hL3_p (by positivity)
      _ = (4 / qd d ^ 2) * C₃ * Real.exp (-(c₂ * (s : ℝ))) := by ring
  have hEDs_sum : expect (SCProb.hcMu G lam) (l8_Ds G d σs R ρ₁ s ℓ) =
      ρ₁ ^ (2 * ℓ) * ∑ p ∈ l8_U0 G σs R s ℓ,
        expect (SCProb.hcMu G lam) (fun σ => l8_z0 G d σs R s ℓ σ p ^ 2) := by
    unfold SCPositive.expect l8_Ds
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun σ _ => by ring
  have hpow_le : (d : ℝ) ^ ℓ * ρ₁ ^ (2 * ℓ) ≤ Real.exp ((α * Real.log (d : ℝ) / 10) * (s : ℝ)) := by
    have e1 : (d : ℝ) ^ ℓ * ρ₁ ^ (2 * ℓ) = ((d : ℝ) * ρ₁ ^ 2) ^ ℓ := by
      rw [mul_pow, ← pow_mul, mul_comm 2 ℓ]
    rw [e1, hd_ρ1_sq, ← Real.rpow_natCast, ← Real.rpow_mul hd0.le, Real.rpow_def_of_pos hd0]
    apply Real.exp_le_exp.2
    nlinarith [hℓ_le, hlogd]
  have hexp_le1 : Real.exp (δ * (s : ℝ)) * Real.exp ((α * Real.log (d : ℝ) / 10) * (s : ℝ)) *
      Real.exp (δ * (s : ℝ)) * Real.exp (-(c₂ * (s : ℝ))) ≤ 1 := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_one_iff]
    have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    nlinarith [hα_c2, hδ_c2]
  calc Real.exp (δ * (s : ℝ)) * expect (SCProb.hcMu G lam) (l8_Ds G d σs R ρ₁ s ℓ)
      = Real.exp (δ * (s : ℝ)) * (ρ₁ ^ (2 * ℓ) * ∑ p ∈ l8_U0 G σs R s ℓ,
          expect (SCProb.hcMu G lam) (fun σ => l8_z0 G d σs R s ℓ σ p ^ 2)) := by rw [hEDs_sum]
    _ ≤ Real.exp (δ * (s : ℝ)) * (ρ₁ ^ (2 * ℓ) *
          (((l8_U0 G σs R s ℓ).card : ℝ) * ((4 / qd d ^ 2) * C₃ * Real.exp (-(c₂ * (s : ℝ)))))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (Real.exp_pos _).le
        calc ∑ p ∈ l8_U0 G σs R s ℓ, expect (SCProb.hcMu G lam) (fun σ => l8_z0 G d σs R s ℓ σ p ^ 2)
            ≤ ∑ _p ∈ l8_U0 G σs R s ℓ, ((4 / qd d ^ 2) * C₃ * Real.exp (-(c₂ * (s : ℝ)))) :=
              Finset.sum_le_sum hEp
          _ = ((l8_U0 G σs R s ℓ).card : ℝ) * ((4 / qd d ^ 2) * C₃ * Real.exp (-(c₂ * (s : ℝ)))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Real.exp (δ * (s : ℝ)) * (ρ₁ ^ (2 * ℓ) *
          ((Ccnt * (d : ℝ) ^ ℓ * Real.exp (δ * (s : ℝ)) * Z) *
            ((4 / qd d ^ 2) * C₃ * Real.exp (-(c₂ * (s : ℝ)))))) := by gcongr
    _ = ((4 / qd d ^ 2) * C₃ * Ccnt) * (Real.exp (δ * (s : ℝ)) * ((d : ℝ) ^ ℓ * ρ₁ ^ (2 * ℓ)) *
          Real.exp (δ * (s : ℝ)) * Real.exp (-(c₂ * (s : ℝ)))) * Z := by ring
    _ ≤ ((4 / qd d ^ 2) * C₃ * Ccnt) * (Real.exp (δ * (s : ℝ)) *
          Real.exp ((α * Real.log (d : ℝ) / 10) * (s : ℝ)) *
          Real.exp (δ * (s : ℝ)) * Real.exp (-(c₂ * (s : ℝ)))) * Z := by gcongr
    _ ≤ ((4 / qd d ^ 2) * C₃ * Ccnt) * 1 * Z :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le1 (by positivity)) hZpos.le
    _ = ((4 / qd d ^ 2) * C₃ * Ccnt) * Z := by ring

/-- Single-depth flip bound and `ℓ_{4/3}` norm control for `e^{δ s} D'_s` (large.md §5.3). -/
private lemma l8_depth_flip_Ds (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (σs : Walks.SlotLabel G d) {lamLo κ cb Cbias : ℝ} (lam : V → ℝ) {R : RegRows ι V}
    (hloc : RegLocal G d lamLo κ cb Cbias lam R)
    {δ Ccnt Z : ℝ} (hZpos : 0 < Z) (hCc : 0 ≤ Ccnt) (hcnt : RegCount δ Ccnt Z R)
    {ρ₁ α ε C_ff C_sand Ms : ℝ} (hρ1_pos : 0 < ρ₁)
    (hd_ρ1_43 : (d : ℝ) * (ρ₁ ^ 2) ^ ((4 : ℝ) / 3) = (d : ℝ) ^ (-(1 / 5 : ℝ)))
    (hα_pos : 0 < α) (hε_pos : 0 < ε) (hε_eq : ε = α / 20)
    (hδ_α : δ ≤ α * Real.log (d : ℝ) / 30) (hC_ff : 0 ≤ C_ff) (hMs_1 : Ms ≤ 1)
    {s ℓ : ℕ} (hs4 : 4 ≤ s) (hℓ_gt : α * (s : ℝ) - 1 < (ℓ : ℝ)) (hℓq : 4 * ℓ ≤ s)
    (hSand : |(SCAng.fwd d)^[s - ℓ] 0 - (SCAng.fwd d)^[s - ℓ - 1] 0| ≤
      C_sand / Real.sqrt ((s - ℓ : ℕ) : ℝ))
    (hCsand_q : C_sand / Real.sqrt ((s - ℓ : ℕ) : ℝ) ≤ qd d / 2)
    (hsandLog_bd : ∀ t ∈ l8_sandLog d (s - ℓ), |t| ≤ Ms)
    (hFF : ∀ a z h, G.Adj a z → SCCutsPre.FullBall G d z h → ∀ σ y,
      |fwdOcc G d (Function.update σ y true) h a z - fwdOcc G d (Function.update σ y false) h a z| ≤
        if y ∈ fwdLeaves G a z h then C_ff * (d : ℝ) ^ (-(1 - ε) * (h : ℝ)) else 0) :
    ∃ h : V → ℝ, (∀ y, 0 ≤ h y) ∧
      IsFlipBound G lam (fun σ => Real.exp (δ * (s : ℝ)) * l8_Ds G d σs R ρ₁ s ℓ σ) h ∧
      ∑ y, h y ^ ((4 : ℝ) / 3) ≤
        (((8 / qd d ^ 2) * ((d : ℝ) + 1) * C_ff) ^ ((4 : ℝ) / 3) * Ccnt * (d : ℝ) ^ (1 / 5 : ℝ)) * Z := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hlogd : 0 < Real.log (d : ℝ) := Real.log_pos hd1
  have hqd0 : 0 < qd d := qd_pos hd
  have hsl1 : 1 ≤ s - ℓ := by omega
  have hU₀_card := l8_U0_card_le G hdeg σs R hcnt s ℓ
  set C_H0 : ℝ := (8 / qd d ^ 2) * ((d : ℝ) + 1) * C_ff
  let cntY : V → ℕ := fun y =>
    ((l8_U0 G σs R s ℓ).filter (fun p => y ∈ fwdLeaves G (σs.jmap p).1 p.1 (s - ℓ))).card
  let hs_y : V → ℝ := fun y =>
    (8 / qd d ^ 2) * C_ff * ρ₁ ^ (2 * ℓ) *
      (d : ℝ) ^ (-(1 - ε) * ((s - ℓ : ℕ) : ℝ)) * (cntY y : ℝ)
  have hhs_nn : ∀ y, 0 ≤ hs_y y := fun y => by positivity
  have hflip : IsFlipBound G lam (fun σ => Real.exp (δ * (s : ℝ)) * l8_Ds G d σs R ρ₁ s ℓ σ)
      (fun y => Real.exp (δ * (s : ℝ)) * hs_y y) := by
    intro σ y _ _
    rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have hstep_p : ∀ p ∈ l8_U0 G σs R s ℓ,
        |l8_z0 G d σs R s ℓ σ p ^ 2 - l8_z0 G d σs R s ℓ (SCProb.flipAt σ y) p ^ 2| ≤
        if y ∈ fwdLeaves G (σs.jmap p).1 p.1 (s - ℓ) then
          (8 / qd d ^ 2) * C_ff * (d : ℝ) ^ (-(1 - ε) * ((s - ℓ : ℕ) : ℝ))
        else 0 := by
      intro p hp
      obtain ⟨-, -, -, -, -, -, -, hadj, hBp⟩ := l8_U0_mem_props G σs hloc (by omega) hp
      have hBp' := l8_fullBall_mono G hBp (by omega : s - ℓ ≤ 2 * s - ℓ)
      have h1_bound : ∀ τ : V → Bool, |l8_z0 G d σs R s ℓ τ p| ≤ 2 / qd d := fun τ => by
        have h1 : |l8_z0 G d σs R s ℓ τ p| ≤ Ms :=
          hsandLog_bd _ (l8_zIter_mem_sandLog G hd σs hloc hs4 hℓq τ 0 p)
        have hq1 : qd d ≤ 1 := (qd_lt_one hd).le
        have : (1 : ℝ) ≤ 2 / qd d := by rw [one_le_div hqd0]; linarith
        exact h1.trans (hMs_1.trans this)
      have h1x_lb : ∀ τ : V → Bool,
          1 / 2 ≤ (1 - fwdOcc G d τ (s - ℓ) (σs.jmap p).1 p.1) / qd d := by
        intro τ
        have hsand := l8_fwdOcc_mem_sand G hd τ hsl1 hadj hBp'
        have hfx := SCAng.sand_fixed hd hsl1
        have hxd : |fwdOcc G d τ (s - ℓ) (σs.jmap p).1 p.1 - 1 / (d : ℝ)| ≤ qd d / 2 :=
          (l8_abs_sub_le_of_uIcc hsand hfx).trans (hSand.trans hCsand_q)
        rw [le_div_iff₀ hqd0]
        have hqd_eq : 1 - 1 / (d : ℝ) = qd d := by rw [one_div, l8_qd_eq_one_sub hd]
        linarith [(abs_le.1 hxd).2]
      have hlog_lip : |l8_z0 G d σs R s ℓ σ p - l8_z0 G d σs R s ℓ (SCProb.flipAt σ y) p| ≤
          (2 / qd d) * |fwdOcc G d σ (s - ℓ) (σs.jmap p).1 p.1 -
            fwdOcc G d (SCProb.flipAt σ y) (s - ℓ) (σs.jmap p).1 p.1| := by
        simp only [l8_z0, if_pos hp]
        unfold fwdLog
        rw [← l8_qd_eq_one_sub hd]
        have hl := l8_log_sub_le (h1x_lb σ) (h1x_lb (SCProb.flipAt σ y))
        have hdiff_eq : (1 - fwdOcc G d σ (s - ℓ) (σs.jmap p).1 p.1) / qd d -
            (1 - fwdOcc G d (SCProb.flipAt σ y) (s - ℓ) (σs.jmap p).1 p.1) / qd d =
            -(fwdOcc G d σ (s - ℓ) (σs.jmap p).1 p.1 -
              fwdOcc G d (SCProb.flipAt σ y) (s - ℓ) (σs.jmap p).1 p.1) / qd d := by ring
        rw [hdiff_eq, abs_div, abs_neg, abs_of_pos hqd0] at hl
        exact hl.trans_eq (by ring)
      have hff_eq : |fwdOcc G d σ (s - ℓ) (σs.jmap p).1 p.1 -
          fwdOcc G d (SCProb.flipAt σ y) (s - ℓ) (σs.jmap p).1 p.1| =
          |fwdOcc G d (Function.update σ y true) (s - ℓ) (σs.jmap p).1 p.1 -
            fwdOcc G d (Function.update σ y false) (s - ℓ) (σs.jmap p).1 p.1| := by
        unfold SCProb.flipAt
        cases hσy : σ y
        · have h1 : Function.update σ y false = σ := by
            funext x; by_cases hx : x = y
            · subst hx; simp [hσy]
            · simp [Function.update_of_ne hx]
          rw [Bool.not_false, h1, abs_sub_comm]
        · have h1 : Function.update σ y true = σ := by
            funext x; by_cases hx : x = y
            · subst hx; simp [hσy]
            · simp [Function.update_of_ne hx]
          rw [Bool.not_true, h1]
      have hff_bd := hFF (σs.jmap p).1 p.1 (s - ℓ) hadj hBp' σ y
      have hsum_bd : |l8_z0 G d σs R s ℓ σ p + l8_z0 G d σs R s ℓ (SCProb.flipAt σ y) p| ≤ 4 / qd d := by
        calc |l8_z0 G d σs R s ℓ σ p + l8_z0 G d σs R s ℓ (SCProb.flipAt σ y) p|
            ≤ |l8_z0 G d σs R s ℓ σ p| + |l8_z0 G d σs R s ℓ (SCProb.flipAt σ y) p| := abs_add_le _ _
          _ ≤ 2 / qd d + 2 / qd d := add_le_add (h1_bound σ) (h1_bound _)
          _ = 4 / qd d := by ring
      have hprod_bd : |l8_z0 G d σs R s ℓ σ p ^ 2 - l8_z0 G d σs R s ℓ (SCProb.flipAt σ y) p ^ 2| ≤
          (8 / qd d ^ 2) * |fwdOcc G d (Function.update σ y true) (s - ℓ) (σs.jmap p).1 p.1 -
            fwdOcc G d (Function.update σ y false) (s - ℓ) (σs.jmap p).1 p.1| := by
        rw [sq_sub_sq, abs_mul, ← hff_eq]
        calc |l8_z0 G d σs R s ℓ σ p + l8_z0 G d σs R s ℓ (SCProb.flipAt σ y) p| *
              |l8_z0 G d σs R s ℓ σ p - l8_z0 G d σs R s ℓ (SCProb.flipAt σ y) p|
            ≤ (4 / qd d) * ((2 / qd d) * |fwdOcc G d σ (s - ℓ) (σs.jmap p).1 p.1 -
                fwdOcc G d (SCProb.flipAt σ y) (s - ℓ) (σs.jmap p).1 p.1|) :=
              mul_le_mul hsum_bd hlog_lip (abs_nonneg _) (by positivity)
          _ = (8 / qd d ^ 2) * _ := by ring
      split_ifs at hff_bd ⊢ with hy
      · calc |l8_z0 G d σs R s ℓ σ p ^ 2 - l8_z0 G d σs R s ℓ (SCProb.flipAt σ y) p ^ 2|
            ≤ (8 / qd d ^ 2) * (C_ff * (d : ℝ) ^ (-(1 - ε) * ((s - ℓ : ℕ) : ℝ))) :=
              hprod_bd.trans (mul_le_mul_of_nonneg_left hff_bd (by positivity))
          _ = _ := by ring
      · calc |l8_z0 G d σs R s ℓ σ p ^ 2 - l8_z0 G d σs R s ℓ (SCProb.flipAt σ y) p ^ 2|
            ≤ (8 / qd d ^ 2) * |fwdOcc G d (Function.update σ y true) (s - ℓ) (σs.jmap p).1 p.1 -
                fwdOcc G d (Function.update σ y false) (s - ℓ) (σs.jmap p).1 p.1| := hprod_bd
          _ ≤ (8 / qd d ^ 2) * 0 := mul_le_mul_of_nonneg_left hff_bd (by positivity)
          _ = 0 := mul_zero _
    calc |l8_Ds G d σs R ρ₁ s ℓ σ - l8_Ds G d σs R ρ₁ s ℓ (SCProb.flipAt σ y)|
        = ρ₁ ^ (2 * ℓ) * |∑ p ∈ l8_U0 G σs R s ℓ,
            (l8_z0 G d σs R s ℓ σ p ^ 2 - l8_z0 G d σs R s ℓ (SCProb.flipAt σ y) p ^ 2)| := by
          simp only [l8_Ds, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
            abs_of_nonneg (pow_nonneg hρ1_pos.le _)]
      _ ≤ ρ₁ ^ (2 * ℓ) * ∑ p ∈ l8_U0 G σs R s ℓ,
            |l8_z0 G d σs R s ℓ σ p ^ 2 - l8_z0 G d σs R s ℓ (SCProb.flipAt σ y) p ^ 2| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (pow_nonneg hρ1_pos.le _)
      _ ≤ ρ₁ ^ (2 * ℓ) * ∑ p ∈ l8_U0 G σs R s ℓ,
            if y ∈ fwdLeaves G (σs.jmap p).1 p.1 (s - ℓ) then
              (8 / qd d ^ 2) * C_ff * (d : ℝ) ^ (-(1 - ε) * ((s - ℓ : ℕ) : ℝ))
            else 0 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hstep_p) (pow_nonneg hρ1_pos.le _)
      _ = hs_y y := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          simp only [hs_y, cntY]; ring
  -- Reversal bound: `cntY y ≤ (d + 1) * d ^ (s - ℓ)`
  have hcntY_le : ∀ y : V, cntY y ≤ (d + 1) * d ^ (s - ℓ) := fun y => by
    let S_y := (l8_U0 G σs R s ℓ).filter (fun p => y ∈ fwdLeaves G (σs.jmap p).1 p.1 (s - ℓ))
    let f : V × Fin (d + 1) → List V := fun p =>
      if h : ∃ γ ∈ fwdPaths G (σs.jmap p).1 p.1 (s - ℓ), γ.getLastD (σs.jmap p).1 = y
      then h.choose.reverse else []
    have hf_maps : ∀ p ∈ S_y, f p ∈ (pfrom G y).filter (fun β => β.length = (s - ℓ) + 2) := by
      intro p hp
      have hex : ∃ γ ∈ fwdPaths G (σs.jmap p).1 p.1 (s - ℓ), γ.getLastD (σs.jmap p).1 = y :=
        Finset.mem_image.1 (Finset.mem_filter.1 hp).2
      simp only [f, dif_pos hex]
      set γ := hex.choose
      obtain ⟨hγ_mem, hγ_last⟩ := hex.choose_spec
      have hγ_f := Finset.mem_filter.1 hγ_mem
      obtain ⟨hg1, hg2, hg3⟩ := mem_pfrom.1 hγ_f.1
      have hlen : γ.length = (s - ℓ) + 2 := hγ_f.2.1
      have hne : γ ≠ [] := by intro h; rw [h] at hlen; simp at hlen
      refine Finset.mem_filter.2 ⟨mem_pfrom.2 ⟨?_, List.nodup_reverse.2 hg2,
        List.isChain_reverse.2 (hg3.imp fun _ _ h => h.symm)⟩, by rw [List.length_reverse, hlen]⟩
      rw [List.head?_reverse, List.getLast?_eq_some_getLast hne, ← l8_getLastD_eq_getLast hne, hγ_last]
    have hf_inj : Set.InjOn f (S_y : Set (V × Fin (d + 1))) := by
      intro p₁ h1 p₂ h2 heq
      have hex1 : ∃ γ ∈ fwdPaths G (σs.jmap p₁).1 p₁.1 (s - ℓ), γ.getLastD (σs.jmap p₁).1 = y :=
        Finset.mem_image.1 (Finset.mem_filter.1 h1).2
      have hex2 : ∃ γ ∈ fwdPaths G (σs.jmap p₂).1 p₂.1 (s - ℓ), γ.getLastD (σs.jmap p₂).1 = y :=
        Finset.mem_image.1 (Finset.mem_filter.1 h2).2
      simp only [f, dif_pos hex1, dif_pos hex2] at heq
      have hγeq : hex1.choose = hex2.choose := List.reverse_injective heq
      have h1f := Finset.mem_filter.1 hex1.choose_spec.1
      have h2f := Finset.mem_filter.1 hex2.choose_spec.1
      have hu_eq : (σs.jmap p₁).1 = (σs.jmap p₂).1 := by
        have ha := (mem_pfrom.1 h1f.1).1
        have hb := (mem_pfrom.1 h2f.1).1
        rw [hγeq] at ha
        exact Option.some.inj (ha.symm.trans hb)
      have hv_eq : p₁.1 = p₂.1 := by
        have ha := h1f.2.2
        have hb := h2f.2.2
        rw [hγeq] at ha
        exact Option.some.inj (ha.symm.trans hb)
      obtain ⟨-, -, -, -, -, -, hp1_2, -, -⟩ :=
        l8_U0_mem_props G σs hloc (by omega) (Finset.mem_filter.1 h1).1
      obtain ⟨-, -, -, -, -, -, hp2_2, -, -⟩ :=
        l8_U0_mem_props G σs hloc (by omega) (Finset.mem_filter.1 h2).1
      exact Prod.ext hv_eq (by rw [hp1_2, hp2_2, hv_eq, hu_eq])
    calc cntY y = (S_y.image f).card := (Finset.card_image_of_injOn hf_inj).symm
      _ ≤ ((pfrom G y).filter (fun β => β.length = (s - ℓ) + 2)).card :=
          Finset.card_le_card (Finset.image_subset_iff.2 hf_maps)
      _ ≤ (d + 1) * d ^ (s - ℓ) := l8_pfrom_len2_card_le hdeg y (s - ℓ)
  -- `ℓ_∞` and `ℓ_1` bounds on `hs_y`
  have hd_rpow_cancel : (d : ℝ) ^ (-(1 - ε) * ((s - ℓ : ℕ) : ℝ)) * (d : ℝ) ^ (s - ℓ) =
      (d : ℝ) ^ (ε * ((s - ℓ : ℕ) : ℝ)) := by
    rw [← Real.rpow_natCast (d : ℝ) (s - ℓ), ← Real.rpow_add hd0]
    congr 1; ring
  have hd_eps_le : (d : ℝ) ^ (ε * ((s - ℓ : ℕ) : ℝ)) ≤ (d : ℝ) ^ (ε * (s : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hd1.le
      (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le s ℓ) hε_pos.le)
  have hH_inf : ∀ y, hs_y y ≤ C_H0 * ρ₁ ^ (2 * ℓ) * (d : ℝ) ^ (ε * (s : ℝ)) := fun y => by
    have hc : (cntY y : ℝ) ≤ ((d : ℝ) + 1) * (d : ℝ) ^ (s - ℓ) := by exact_mod_cast hcntY_le y
    calc hs_y y ≤ (8 / qd d ^ 2) * C_ff * ρ₁ ^ (2 * ℓ) *
          (d : ℝ) ^ (-(1 - ε) * ((s - ℓ : ℕ) : ℝ)) * (((d : ℝ) + 1) * (d : ℝ) ^ (s - ℓ)) :=
          mul_le_mul_of_nonneg_left hc (by positivity)
      _ = C_H0 * ρ₁ ^ (2 * ℓ) *
            ((d : ℝ) ^ (-(1 - ε) * ((s - ℓ : ℕ) : ℝ)) * (d : ℝ) ^ (s - ℓ)) := by
          simp only [C_H0]; ring
      _ = C_H0 * ρ₁ ^ (2 * ℓ) * (d : ℝ) ^ (ε * ((s - ℓ : ℕ) : ℝ)) := by rw [hd_rpow_cancel]
      _ ≤ C_H0 * ρ₁ ^ (2 * ℓ) * (d : ℝ) ^ (ε * (s : ℝ)) :=
          mul_le_mul_of_nonneg_left hd_eps_le (by positivity)
  have hH_l1 : ∑ y, hs_y y ≤
      C_H0 * ρ₁ ^ (2 * ℓ) * (d : ℝ) ^ (ε * (s : ℝ)) * ((l8_U0 G σs R s ℓ).card : ℝ) := by
    have hsum_cnt : ∑ y : V, cntY y ≤ (l8_U0 G σs R s ℓ).card * d ^ (s - ℓ) := by
      have heq : ∑ y : V, cntY y =
          ∑ p ∈ l8_U0 G σs R s ℓ, (fwdLeaves G (σs.jmap p).1 p.1 (s - ℓ)).card := by
        simp only [cntY, Finset.card_filter]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun p _ => by
          rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [heq]
      calc ∑ p ∈ l8_U0 G σs R s ℓ, (fwdLeaves G (σs.jmap p).1 p.1 (s - ℓ)).card
          ≤ ∑ p ∈ l8_U0 G σs R s ℓ, (fwdPaths G (σs.jmap p).1 p.1 (s - ℓ)).card :=
            Finset.sum_le_sum fun p _ => Finset.card_image_le
        _ ≤ ∑ _p ∈ l8_U0 G σs R s ℓ, d ^ (s - ℓ) :=
            Finset.sum_le_sum fun p _ => l8_fwdPaths_card_le hdeg _ _ _
        _ = (l8_U0 G σs R s ℓ).card * d ^ (s - ℓ) := by simp
    have hsum_cntR : ∑ y : V, (cntY y : ℝ) ≤ ((l8_U0 G σs R s ℓ).card : ℝ) * (d : ℝ) ^ (s - ℓ) := by
      exact_mod_cast hsum_cnt
    have h1le : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith
    calc ∑ y, hs_y y
        = (8 / qd d ^ 2) * C_ff * ρ₁ ^ (2 * ℓ) *
            (d : ℝ) ^ (-(1 - ε) * ((s - ℓ : ℕ) : ℝ)) * ∑ y, (cntY y : ℝ) := by
          simp only [hs_y, ← Finset.mul_sum]
      _ ≤ (8 / qd d ^ 2) * C_ff * ρ₁ ^ (2 * ℓ) *
            (d : ℝ) ^ (-(1 - ε) * ((s - ℓ : ℕ) : ℝ)) *
              (((l8_U0 G σs R s ℓ).card : ℝ) * (d : ℝ) ^ (s - ℓ)) :=
          mul_le_mul_of_nonneg_left hsum_cntR (by positivity)
      _ = ((8 / qd d ^ 2) * C_ff) * ρ₁ ^ (2 * ℓ) *
            (d : ℝ) ^ (ε * ((s - ℓ : ℕ) : ℝ)) * ((l8_U0 G σs R s ℓ).card : ℝ) := by
          rw [← hd_rpow_cancel]; ring
      _ ≤ C_H0 * ρ₁ ^ (2 * ℓ) * (d : ℝ) ^ (ε * (s : ℝ)) * ((l8_U0 G σs R s ℓ).card : ℝ) := by
          have hC0 : (8 / qd d ^ 2) * C_ff ≤ C_H0 := by
            simp only [C_H0]
            calc (8 / qd d ^ 2) * C_ff = (8 / qd d ^ 2) * 1 * C_ff := by ring
              _ ≤ (8 / qd d ^ 2) * ((d : ℝ) + 1) * C_ff := by gcongr
          gcongr
  -- Combine `ℓ_∞` and `ℓ_1` to bound `∑ y, (e^{δ s} hs_y y) ^ (4 / 3)`
  refine ⟨fun y => Real.exp (δ * (s : ℝ)) * hs_y y,
    fun y => mul_nonneg (Real.exp_pos _).le (hhs_nn y), hflip, ?_⟩
  set Hmax : ℝ := C_H0 * ρ₁ ^ (2 * ℓ) * (d : ℝ) ^ (ε * (s : ℝ))
  have hHmax0 : 0 ≤ Hmax := by positivity
  have hsum_43 : ∑ y, hs_y y ^ ((4 : ℝ) / 3) ≤
      Hmax ^ ((4 : ℝ) / 3) * ((l8_U0 G σs R s ℓ).card : ℝ) := by
    have hpt : ∀ y, hs_y y ^ ((4 : ℝ) / 3) ≤ Hmax ^ ((1 : ℝ) / 3) * hs_y y := fun y => by
      have he : hs_y y ^ ((4 : ℝ) / 3) = hs_y y ^ ((1 : ℝ) / 3) * hs_y y := by
        rw [show ((4 : ℝ) / 3) = (1 : ℝ) / 3 + 1 by norm_num,
          Real.rpow_add' (hhs_nn y) (by norm_num), Real.rpow_one]
      rw [he]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (hhs_nn y) (hH_inf y) (by norm_num)) (hhs_nn y)
    calc ∑ y, hs_y y ^ ((4 : ℝ) / 3)
        ≤ ∑ y, Hmax ^ ((1 : ℝ) / 3) * hs_y y := Finset.sum_le_sum fun y _ => hpt y
      _ = Hmax ^ ((1 : ℝ) / 3) * ∑ y, hs_y y := (Finset.mul_sum _ _ _).symm
      _ ≤ Hmax ^ ((1 : ℝ) / 3) * (Hmax * ((l8_U0 G σs R s ℓ).card : ℝ)) :=
          mul_le_mul_of_nonneg_left hH_l1 (Real.rpow_nonneg hHmax0 _)
      _ = Hmax ^ ((4 : ℝ) / 3) * ((l8_U0 G σs R s ℓ).card : ℝ) := by
          rw [← mul_assoc, ← Real.rpow_add_one' hHmax0 (by norm_num),
            show (1 : ℝ) / 3 + 1 = (4 : ℝ) / 3 by norm_num]
  have hHmax_pow : Hmax ^ ((4 : ℝ) / 3) =
      C_H0 ^ ((4 : ℝ) / 3) * ((ρ₁ ^ 2) ^ ((4 : ℝ) / 3)) ^ ℓ *
        Real.exp ((4 / 3) * ε * Real.log (d : ℝ) * (s : ℝ)) := by
    simp only [Hmax]
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity)]
    have e1 : (ρ₁ ^ (2 * ℓ)) ^ ((4 : ℝ) / 3) = ((ρ₁ ^ 2) ^ ((4 : ℝ) / 3)) ^ ℓ := by
      rw [pow_mul, ← Real.rpow_natCast (ρ₁ ^ 2) ℓ, ← Real.rpow_mul (sq_nonneg ρ₁),
        mul_comm (ℓ : ℝ), Real.rpow_mul (sq_nonneg ρ₁), Real.rpow_natCast]
    have e2 : ((d : ℝ) ^ (ε * (s : ℝ))) ^ ((4 : ℝ) / 3) =
        Real.exp ((4 / 3) * ε * Real.log (d : ℝ) * (s : ℝ)) := by
      rw [← Real.rpow_mul hd0.le, Real.rpow_def_of_pos hd0]; congr 1; ring
    rw [e1, e2]
  have hpow_neg : ((d : ℝ) ^ ℓ) * ((ρ₁ ^ 2) ^ ((4 : ℝ) / 3)) ^ ℓ ≤
      (d : ℝ) ^ (1 / 5 : ℝ) * Real.exp (-(α * Real.log (d : ℝ) / 5) * (s : ℝ)) := by
    rw [← mul_pow, hd_ρ1_43, ← Real.rpow_natCast, ← Real.rpow_mul hd0.le]
    have hex : -(1 / 5 : ℝ) * (ℓ : ℝ) ≤ 1 / 5 - (α * (s : ℝ)) / 5 := by linarith
    calc (d : ℝ) ^ (-(1 / 5 : ℝ) * (ℓ : ℝ))
        ≤ (d : ℝ) ^ (1 / 5 - (α * (s : ℝ)) / 5) :=
          Real.rpow_le_rpow_of_exponent_le hd1.le hex
      _ = (d : ℝ) ^ (1 / 5 : ℝ) * (d : ℝ) ^ (-(α * (s : ℝ) / 5)) := by
          rw [sub_eq_add_neg, Real.rpow_add hd0]
      _ = (d : ℝ) ^ (1 / 5 : ℝ) * Real.exp (-(α * Real.log (d : ℝ) / 5) * (s : ℝ)) := by
          congr 1; rw [Real.rpow_def_of_pos hd0]; congr 1; ring
  have hexp_le1 : Real.exp ((4 / 3) * δ * (s : ℝ)) *
      Real.exp ((4 / 3) * ε * Real.log (d : ℝ) * (s : ℝ)) *
      Real.exp (δ * (s : ℝ)) * Real.exp (-(α * Real.log (d : ℝ) / 5) * (s : ℝ)) ≤ 1 := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_one_iff]
    have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    have hcoef : (4 / 3) * δ + (4 / 3) * ε * Real.log (d : ℝ) + δ - α * Real.log (d : ℝ) / 5 ≤ 0 := by
      rw [hε_eq]; nlinarith [hδ_α, hα_pos, hlogd]
    nlinarith
  have hpull : ∑ y, (Real.exp (δ * (s : ℝ)) * hs_y y) ^ ((4 : ℝ) / 3) =
      Real.exp ((4 / 3) * δ * (s : ℝ)) * ∑ y, hs_y y ^ ((4 : ℝ) / 3) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Real.mul_rpow (Real.exp_pos _).le (hhs_nn y)]
    congr 1
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    congr 1; ring
  rw [hpull]
  calc Real.exp ((4 / 3) * δ * (s : ℝ)) * ∑ y, hs_y y ^ ((4 : ℝ) / 3)
      ≤ Real.exp ((4 / 3) * δ * (s : ℝ)) *
          (Hmax ^ ((4 : ℝ) / 3) * ((l8_U0 G σs R s ℓ).card : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_43 (Real.exp_pos _).le
    _ ≤ Real.exp ((4 / 3) * δ * (s : ℝ)) *
          (Hmax ^ ((4 : ℝ) / 3) * (Ccnt * (d : ℝ) ^ ℓ * Real.exp (δ * (s : ℝ)) * Z)) := by gcongr
    _ = C_H0 ^ ((4 : ℝ) / 3) * Ccnt *
          ((d : ℝ) ^ ℓ * ((ρ₁ ^ 2) ^ ((4 : ℝ) / 3)) ^ ℓ) *
          (Real.exp ((4 / 3) * δ * (s : ℝ)) *
            Real.exp ((4 / 3) * ε * Real.log (d : ℝ) * (s : ℝ)) *
            Real.exp (δ * (s : ℝ))) * Z := by rw [hHmax_pow]; ring
    _ ≤ C_H0 ^ ((4 : ℝ) / 3) * Ccnt *
          ((d : ℝ) ^ (1 / 5 : ℝ) * Real.exp (-(α * Real.log (d : ℝ) / 5) * (s : ℝ))) *
          (Real.exp ((4 / 3) * δ * (s : ℝ)) *
            Real.exp ((4 / 3) * ε * Real.log (d : ℝ) * (s : ℝ)) *
            Real.exp (δ * (s : ℝ))) * Z := by gcongr
    _ = (C_H0 ^ ((4 : ℝ) / 3) * Ccnt * (d : ℝ) ^ (1 / 5 : ℝ)) *
          (Real.exp ((4 / 3) * δ * (s : ℝ)) *
            Real.exp ((4 / 3) * ε * Real.log (d : ℝ) * (s : ℝ)) *
            Real.exp (δ * (s : ℝ)) * Real.exp (-(α * Real.log (d : ℝ) / 5) * (s : ℝ))) * Z := by ring
    _ ≤ (C_H0 ^ ((4 : ℝ) / 3) * Ccnt * (d : ℝ) ^ (1 / 5 : ℝ)) * 1 * Z :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le1 (by positivity)) hZpos.le
    _ = (C_H0 ^ ((4 : ℝ) / 3) * Ccnt * (d : ℝ) ^ (1 / 5 : ℝ)) * Z := by ring

/-- Assemble product net across depths `≥ s₀`, handle small depths `< s₀`, and apply Hölder. -/
private lemma l8_assemble_product_net (hd : 2 ≤ d) (lam : V → ℝ) (hlam0 : ∀ x, 0 ≤ lam x)
    (R : RegRows ι V) (hw : ∀ i, 0 ≤ R.wt i) (hloc_wt : ∀ i, 0 < R.wt i → R.wt i ≤ 1)
    {δ Ccnt Z : ℝ} (hZpos : 0 < Z) (hcnt : RegCount δ Ccnt Z R) (s₀ : ℕ)
    {C_net r_net C_N M₀ r_err C_err C_small C_D r_xi c C : ℝ}
    (hC_net0 : 0 ≤ C_net) (hr_net0 : 0 ≤ r_net) (hr_net1 : r_net < 1)
    (hC_N_eq : C_N = C_net / (1 - r_net) ^ 2)
    (hM₀ : 0 ≤ M₀) (hr_err0 : 0 ≤ r_err) (hr_err1 : r_err < 1)
    (hC_err_eq : C_err = M₀ / (1 - r_err))
    (hC_small_eq : C_small = ∑ k ∈ range s₀, Ccnt * Real.exp (δ * (k : ℝ)))
    (hC_D0 : 0 ≤ C_D) (hr_xi0 : 0 ≤ r_xi) (hr_xi1 : r_xi < 1) (hr_xi_eq : r_xi = Real.exp (-δ))
    (hc_pos : 0 < c) (hc_eq : c = (1 - r_xi) / (M₀ + 1))
    (hCN_le : C_N ≤ C) (hCD_le : c * (C_small + C_err) + C_D ≤ C)
    (hdepth : ∀ s : ℕ, s₀ ≤ s →
      ∃ (Ns : Finset (ι → ℝ)) (Ds : (V → Bool) → ℝ),
        Ns.Nonempty ∧
        (∀ v ∈ Ns, ∀ i, ¬ (R.dep i = s ∧ 0 < R.wt i) → v i = 0) ∧
        Real.log Ns.card ≤ C_net * ((s : ℝ) + 1) * r_net ^ s * Z ∧
        (∀ σ, 0 ≤ Ds σ) ∧
        (∀ σ, ∃ v ∈ Ns, ∑ i ∈ l8_Rs R s, (R.fvec G d σ i - v i) ^ 2 ≤ M₀ * (Ds σ + r_err ^ s * Z)) ∧
        logMGF (SCProb.hcMu G lam) (fun σ => Real.exp (δ * (s : ℝ)) * Ds σ) ≤ C_D * Z) :
    ∃ N : Finset (ι → ℝ), N.Nonempty ∧
      Real.log N.card ≤ C * Z ∧
      logMGF (SCProb.hcMu G lam) (fun σ => c * distSq (R.fvec G d σ) N) ≤ C * Z := by
  have hμ0 : ∀ σ, 0 ≤ SCProb.hcMu G lam σ := hcMu_nonneg G hlam0
  have hμ1 : ∑ σ, SCProb.hcMu G lam σ = 1 := hcMu_sum_one G hlam0
  let S_big : Finset ℕ := (univ.filter (fun i : ι => s₀ ≤ R.dep i ∧ 0 < R.wt i)).image R.dep
  have hSbig_ge : ∀ s ∈ S_big, s₀ ≤ s := by
    intro s hs
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hs
    exact (Finset.mem_filter.1 hi).2.1
  choose Ns Ds hNs_ne hNs_supp hNs_card hDs_nn hNs_approx hDs_exp using
    fun s : S_big => hdepth s.1 (hSbig_ge s.1 s.2)
  let ProdTup : Finset (∀ s : S_big, ι → ℝ) := Fintype.piFinset fun s : S_big => Ns s
  let combine : (∀ s : S_big, ι → ℝ) → (ι → ℝ) := fun g i => ∑ s : S_big, g s i
  let N : Finset (ι → ℝ) := ProdTup.image combine
  have hProd_ne : ProdTup.Nonempty := by
    choose v0 hv0 using hNs_ne
    exact ⟨v0, Fintype.mem_piFinset.2 hv0⟩
  have hN_ne : N.Nonempty := hProd_ne.image combine
  have hN_card : Real.log N.card ≤ C * Z := by
    have hpos : (0 : ℝ) < N.card := Nat.cast_pos.2 hN_ne.card_pos
    have hle : (N.card : ℝ) ≤ ∏ s : S_big, ((Ns s).card : ℝ) := by
      have h1 : N.card ≤ ProdTup.card := Finset.card_image_le
      have h2 : ProdTup.card = ∏ s : S_big, (Ns s).card := by
        simp [ProdTup, Fintype.card_piFinset]
      exact_mod_cast h2 ▸ h1
    have hprod_log : Real.log (∏ s : S_big, ((Ns s).card : ℝ)) =
        ∑ s : S_big, Real.log ((Ns s).card : ℝ) :=
      Real.log_prod fun s _ => (Nat.cast_pos.2 (hNs_ne s).card_pos).ne'
    have hsum_bd : ∑ s : S_big, Real.log ((Ns s).card : ℝ) ≤ C_N * Z := by
      calc ∑ s : S_big, Real.log ((Ns s).card : ℝ)
          ≤ ∑ s : S_big, C_net * ((s.1 : ℝ) + 1) * r_net ^ s.1 * Z :=
            Finset.sum_le_sum fun s _ => hNs_card s
        _ = C_net * (∑ s ∈ S_big, ((s : ℝ) + 1) * r_net ^ s) * Z := by
            rw [← Finset.sum_coe_sort S_big (fun s => ((s : ℝ) + 1) * r_net ^ s),
              Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun s _ => by ring
        _ ≤ C_net * (1 / (1 - r_net) ^ 2) * Z := by
            gcongr; exact l8_geom_lin_finset_le hr_net0 hr_net1 S_big
        _ = C_N * Z := by rw [hC_N_eq]; ring
    exact ((Real.log_le_log hpos hle).trans (hprod_log ▸ hsum_bd)).trans
      (mul_le_mul_of_nonneg_right hCN_le hZpos.le)
  have hdist_pt : ∀ σ, distSq (R.fvec G d σ) N ≤
      (C_small + C_err) * Z + M₀ * ∑ s : S_big, Ds s σ := by
    intro σ
    choose v_s hv_mem hv_bd using fun s : S_big => hNs_approx s σ
    have hv_tup : v_s ∈ ProdTup := Fintype.mem_piFinset.2 hv_mem
    have hmemN : combine v_s ∈ N := Finset.mem_image.2 ⟨v_s, hv_tup, rfl⟩
    have hsplit : ∑ i : ι, (R.fvec G d σ i - combine v_s i) ^ 2 ≤
        C_small * Z + ∑ s : S_big, ∑ i ∈ l8_Rs R s.1, (R.fvec G d σ i - v_s s i) ^ 2 := by
      have hzero_wt : ∀ i : ι, ¬ 0 < R.wt i → (R.fvec G d σ i - combine v_s i) ^ 2 = 0 := by
        intro i hi
        have hw0 : R.wt i = 0 := le_antisymm (not_lt.1 hi) (hw i)
        have hf0 : R.fvec G d σ i = 0 := by unfold RegRows.fvec; rw [hw0, Real.sqrt_zero, zero_mul]
        have hv0 : combine v_s i = 0 := Finset.sum_eq_zero fun s _ =>
          hNs_supp s (v_s s) (hv_mem s) i (fun h => hi h.2)
        rw [hf0, hv0, sub_zero, zero_pow (by norm_num)]
      have hcomb_eq : ∀ s : S_big, ∀ i ∈ l8_Rs R s.1, combine v_s i = v_s s i := by
        intro s i hi
        simp only [combine]
        rw [Finset.sum_eq_single s]
        · intro t _ hts
          refine hNs_supp t (v_s t) (hv_mem t) i (fun h => hts (Subtype.ext ?_))
          exact h.1.symm.trans (Finset.mem_filter.1 hi).2.1
        · intro h; exact absurd (Finset.mem_univ s) h
      have hcomb_small : ∀ i ∈ univ.filter (fun i => R.dep i < s₀ ∧ 0 < R.wt i),
          combine v_s i = 0 := by
        intro i hi
        refine Finset.sum_eq_zero fun s _ => hNs_supp s (v_s s) (hv_mem s) i (fun h => ?_)
        have hge := hSbig_ge s.1 s.2
        have hlt := (Finset.mem_filter.1 hi).2.1
        omega
      have hsmall_card : (univ.filter (fun i : ι => R.dep i < s₀ ∧ 0 < R.wt i)).card =
          ∑ k ∈ range s₀, (univ.filter (fun i : ι => R.dep i = k ∧ 0 < R.wt i)).card := by
        rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := R.dep) (t := range s₀)
          (fun i hi => Finset.mem_range.2 (Finset.mem_filter.1 hi).2.1)]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.card_eq_sum_ones]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hklt := Finset.mem_range.1 hk
        exact ⟨fun ⟨⟨_, hw'⟩, heq⟩ => ⟨heq, hw'⟩, fun ⟨heq, hw'⟩ => ⟨⟨heq ▸ hklt, hw'⟩, heq⟩⟩
      have hsmall_bd : ∑ i ∈ univ.filter (fun i => R.dep i < s₀ ∧ 0 < R.wt i),
          (R.fvec G d σ i - combine v_s i) ^ 2 ≤ C_small * Z := by
        have hpt : ∀ i ∈ univ.filter (fun i => R.dep i < s₀ ∧ 0 < R.wt i),
            (R.fvec G d σ i - combine v_s i) ^ 2 ≤ 1 := by
          intro i hi
          rw [hcomb_small i hi, sub_zero]
          have hwt : R.wt i ≤ 1 := hloc_wt i (Finset.mem_filter.1 hi).2.2
          unfold RegRows.fvec RegRows.F
          rw [mul_pow, Real.sq_sqrt (hw i)]
          have hF := l8_fwdF_sq_le_one G hd σ (R.dep i) (R.tl i) (R.hd i)
          nlinarith [hw i, sq_nonneg (fwdF G d σ (R.dep i) (R.tl i) (R.hd i))]
        calc ∑ i ∈ univ.filter (fun i => R.dep i < s₀ ∧ 0 < R.wt i),
              (R.fvec G d σ i - combine v_s i) ^ 2
            ≤ ∑ _i ∈ univ.filter (fun i => R.dep i < s₀ ∧ 0 < R.wt i), (1 : ℝ) :=
              Finset.sum_le_sum hpt
          _ = ((univ.filter (fun i => R.dep i < s₀ ∧ 0 < R.wt i)).card : ℝ) := by simp
          _ = ∑ k ∈ range s₀, ((univ.filter (fun i => R.dep i = k ∧ 0 < R.wt i)).card : ℝ) := by
              rw [hsmall_card, Nat.cast_sum]
          _ ≤ ∑ k ∈ range s₀, Ccnt * Real.exp (δ * (k : ℝ)) * Z :=
              Finset.sum_le_sum fun k _ => hcnt k
          _ = C_small * Z := by rw [hC_small_eq, Finset.sum_mul]
      have hbig_eq : ∑ i ∈ univ.filter (fun i => s₀ ≤ R.dep i ∧ 0 < R.wt i),
          (R.fvec G d σ i - combine v_s i) ^ 2 =
          ∑ s : S_big, ∑ i ∈ l8_Rs R s.1, (R.fvec G d σ i - v_s s i) ^ 2 := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := R.dep) (t := S_big)
          (fun i hi => Finset.mem_image.2 ⟨i, hi, rfl⟩),
          ← Finset.sum_coe_sort S_big]
        refine Finset.sum_congr rfl fun s _ => ?_
        have hfilt : (univ.filter (fun i => s₀ ≤ R.dep i ∧ 0 < R.wt i)).filter (fun i => R.dep i = s.1) =
            l8_Rs R s.1 := by
          ext i; simp only [l8_Rs, Finset.mem_filter, Finset.mem_univ, true_and]
          have hge := hSbig_ge s.1 s.2
          exact ⟨fun ⟨⟨_, hw'⟩, heq⟩ => ⟨heq, hw'⟩, fun ⟨heq, hw'⟩ => ⟨⟨heq ▸ hge, hw'⟩, heq⟩⟩
        rw [hfilt]
        exact Finset.sum_congr rfl fun i hi => by rw [hcomb_eq s i hi]
      have hdisj : Disjoint (univ.filter (fun i : ι => R.dep i < s₀ ∧ 0 < R.wt i))
          (univ.filter (fun i : ι => s₀ ≤ R.dep i ∧ 0 < R.wt i)) :=
        Finset.disjoint_filter.2 fun i _ h1 h2 => by omega
      have hunion : univ.filter (fun i : ι => R.dep i < s₀ ∧ 0 < R.wt i) ∪
          univ.filter (fun i : ι => s₀ ≤ R.dep i ∧ 0 < R.wt i) =
          univ.filter (fun i : ι => 0 < R.wt i) := by
        ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
        · intro h; rcases lt_or_ge (R.dep i) s₀ with hlt | hge
          · exact Or.inl ⟨hlt, h⟩
          · exact Or.inr ⟨hge, h⟩
      have htot : ∑ i : ι, (R.fvec G d σ i - combine v_s i) ^ 2 =
          ∑ i ∈ univ.filter (fun i => R.dep i < s₀ ∧ 0 < R.wt i),
            (R.fvec G d σ i - combine v_s i) ^ 2 +
          ∑ i ∈ univ.filter (fun i => s₀ ≤ R.dep i ∧ 0 < R.wt i),
            (R.fvec G d σ i - combine v_s i) ^ 2 := by
        rw [← Finset.sum_union hdisj, hunion]
        symm
        exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi =>
          hzero_wt i (fun hpos => hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, hpos⟩))
      rw [htot, hbig_eq]
      linarith
    have hsum_err : ∑ s : S_big, M₀ * (Ds s σ + r_err ^ s.1 * Z) ≤
        C_err * Z + M₀ * ∑ s : S_big, Ds s σ := by
      calc ∑ s : S_big, M₀ * (Ds s σ + r_err ^ s.1 * Z)
          = M₀ * ∑ s : S_big, Ds s σ + M₀ * (∑ s ∈ S_big, r_err ^ s) * Z := by
            rw [← Finset.sum_coe_sort S_big (fun s => r_err ^ s), Finset.mul_sum, Finset.mul_sum,
              Finset.sum_mul, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun s _ => by ring
        _ ≤ M₀ * ∑ s : S_big, Ds s σ + M₀ * (1 / (1 - r_err)) * Z := by
            gcongr; exact l8_geom_finset_le hr_err0 hr_err1 S_big
        _ = C_err * Z + M₀ * ∑ s : S_big, Ds s σ := by rw [hC_err_eq]; ring
    calc distSq (R.fvec G d σ) N
        ≤ ∑ i : ι, (R.fvec G d σ i - combine v_s i) ^ 2 := l8_distSq_le _ N hmemN
      _ ≤ C_small * Z + ∑ s : S_big, ∑ i ∈ l8_Rs R s.1, (R.fvec G d σ i - v_s s i) ^ 2 := hsplit
      _ ≤ C_small * Z + ∑ s : S_big, M₀ * (Ds s σ + r_err ^ s.1 * Z) :=
          add_le_add le_rfl (Finset.sum_le_sum fun s _ => hv_bd s)
      _ ≤ C_small * Z + (C_err * Z + M₀ * ∑ s : S_big, Ds s σ) := add_le_add le_rfl hsum_err
      _ = (C_small + C_err) * Z + M₀ * ∑ s : S_big, Ds s σ := by ring
  have hMGF : logMGF (SCProb.hcMu G lam) (fun σ => c * distSq (R.fvec G d σ) N) ≤ C * Z := by
    let p_w : S_big → ℝ := fun s => (1 - r_xi) * r_xi ^ s.1
    have hp0 : ∀ s ∈ (univ : Finset S_big), 0 ≤ p_w s := fun s _ =>
      mul_nonneg (by linarith) (pow_nonneg hr_xi0 _)
    have hp1 : ∑ s ∈ (univ : Finset S_big), p_w s ≤ 1 := by
      calc ∑ s : S_big, (1 - r_xi) * r_xi ^ s.1
          = (1 - r_xi) * ∑ s ∈ S_big, r_xi ^ s := by
            rw [← Finset.mul_sum, Finset.sum_coe_sort S_big (fun s => r_xi ^ s)]
        _ ≤ (1 - r_xi) * (1 / (1 - r_xi)) :=
            mul_le_mul_of_nonneg_left (l8_geom_finset_le hr_xi0 hr_xi1 S_big) (by linarith)
        _ = 1 := by field_simp [(by linarith : 1 - r_xi ≠ 0)]
    have hpt_exp : ∀ σ, c * distSq (R.fvec G d σ) N ≤
        c * ((C_small + C_err) * Z) +
          ∑ s : S_big, p_w s * (Real.exp (δ * (s.1 : ℝ)) * Ds s σ) := by
      intro σ
      have hterm : ∀ s : S_big, c * M₀ * Ds s σ ≤ p_w s * (Real.exp (δ * (s.1 : ℝ)) * Ds s σ) := by
        intro s
        have hrc : r_xi ^ s.1 * Real.exp (δ * (s.1 : ℝ)) = 1 := by
          rw [hr_xi_eq, ← Real.exp_nat_mul, ← Real.exp_add,
            show (s.1 : ℝ) * -δ + δ * (s.1 : ℝ) = 0 by ring, Real.exp_zero]
        have hcoef : c * M₀ ≤ p_w s * Real.exp (δ * (s.1 : ℝ)) := by
          simp only [p_w]
          rw [hc_eq, mul_assoc, hrc, mul_one]
          have h1 : M₀ / (M₀ + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
          calc (1 - r_xi) / (M₀ + 1) * M₀ = (1 - r_xi) * (M₀ / (M₀ + 1)) := by ring
            _ ≤ (1 - r_xi) * 1 := mul_le_mul_of_nonneg_left h1 (by linarith)
            _ = 1 - r_xi := mul_one _
        calc c * M₀ * Ds s σ ≤ (p_w s * Real.exp (δ * (s.1 : ℝ))) * Ds s σ :=
              mul_le_mul_of_nonneg_right hcoef (hDs_nn s σ)
          _ = p_w s * (Real.exp (δ * (s.1 : ℝ)) * Ds s σ) := by ring
      calc c * distSq (R.fvec G d σ) N
          ≤ c * ((C_small + C_err) * Z + M₀ * ∑ s : S_big, Ds s σ) :=
            mul_le_mul_of_nonneg_left (hdist_pt σ) hc_pos.le
        _ = c * ((C_small + C_err) * Z) + ∑ s : S_big, c * M₀ * Ds s σ := by
            rw [mul_add, ← mul_assoc c M₀, Finset.mul_sum]
        _ ≤ c * ((C_small + C_err) * Z) + ∑ s : S_big, p_w s * (Real.exp (δ * (s.1 : ℝ)) * Ds s σ) :=
            add_le_add le_rfl (Finset.sum_le_sum fun s _ => hterm s)
    unfold logMGF
    calc Real.log (∑ σ, SCProb.hcMu G lam σ * Real.exp (c * distSq (R.fvec G d σ) N))
        ≤ Real.log (∑ σ, SCProb.hcMu G lam σ * Real.exp (c * ((C_small + C_err) * Z) +
            ∑ s : S_big, p_w s * (Real.exp (δ * (s.1 : ℝ)) * Ds s σ))) :=
          l8_logE_mono hμ0 hμ1 hpt_exp
      _ = c * ((C_small + C_err) * Z) +
            Real.log (∑ σ, SCProb.hcMu G lam σ *
              Real.exp (∑ s : S_big, p_w s * (Real.exp (δ * (s.1 : ℝ)) * Ds s σ))) :=
          l8_logE_add_const hμ0 hμ1 _ _
      _ ≤ c * ((C_small + C_err) * Z) +
            ∑ s : S_big, p_w s *
              Real.log (∑ σ, SCProb.hcMu G lam σ * Real.exp (Real.exp (δ * (s.1 : ℝ)) * Ds s σ)) :=
          add_le_add le_rfl (l8_logE_convex_holder hμ0 hμ1 univ p_w hp0 hp1 _)
      _ ≤ c * ((C_small + C_err) * Z) + ∑ s : S_big, p_w s * (C_D * Z) :=
          add_le_add le_rfl (Finset.sum_le_sum fun s _ =>
            mul_le_mul_of_nonneg_left (hDs_exp s) (hp0 s (Finset.mem_univ _)))
      _ = c * ((C_small + C_err) * Z) + (∑ s : S_big, p_w s) * (C_D * Z) := by
          rw [← Finset.sum_mul]
      _ ≤ c * ((C_small + C_err) * Z) + 1 * (C_D * Z) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hp1 (mul_nonneg hC_D0 hZpos.le))
      _ = (c * (C_small + C_err) + C_D) * Z := by ring
      _ ≤ C * Z := mul_le_mul_of_nonneg_right hCD_le hZpos.le
  exact ⟨N, hN_ne, hN_card, hMGF⟩

end single_depth

/-! ## 8. Main theorem `reg_l8_proof` (large.md §§5.1–5.3) -/

/-- **[L8]** (large.md §5): deterministic finite net `𝒩` with `log|𝒩| ≤ CZ` and
`log E_μ exp(c dist(f,𝒩)²) ≤ CZ`. -/
theorem reg_l8_proof {d : ℕ} (hd : 2 ≤ d) (hNL : SCPositive.PosNLStmt d) (hL3 : LgL3Stmt d)
    (hL9 : RegL9Stmt d) : RegL8Stmt d := by
  intro lamLo κ cb hlo hκ hcb hcb4
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) < d := by linarith
  have hd0 : (0 : ℝ) < d := by linarith
  have hlogd : 0 < Real.log (d : ℝ) := Real.log_pos hd1
  have hqd0 : 0 < qd d := qd_pos hd
  -- Step 1: fix `ρ, ρ₁` depending only on `d`
  set ρ : ℝ := (d : ℝ) ^ (-(19 / 40 : ℝ))
  set ρ₁ : ℝ := (d : ℝ) ^ (-(9 / 20 : ℝ))
  have hρ_lo : Real.sqrt ((d : ℝ)⁻¹) < ρ := by
    have hsq : Real.sqrt ((d : ℝ)⁻¹) = (d : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, Real.inv_rpow hd0.le, ← Real.rpow_neg hd0.le]
    rw [hsq]
    exact Real.rpow_lt_rpow_of_exponent_lt hd1 (by norm_num)
  have hρ_pos : 0 ≤ ρ := Real.rpow_nonneg hd0.le _
  have hρ_lt_ρ1 : ρ < ρ₁ := Real.rpow_lt_rpow_of_exponent_lt hd1 (by norm_num)
  have hρ1_lt_1 : ρ₁ < 1 := by
    rw [← Real.rpow_zero (d : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt hd1 (by norm_num)
  have hρ_lt_1 : ρ < 1 := lt_trans hρ_lt_ρ1 hρ1_lt_1
  have hρ1_pos : 0 < ρ₁ := Real.rpow_pos_of_pos hd0 _
  have hρ1_sq : ρ₁ ^ 2 = (d : ℝ) ^ (-(9 / 10 : ℝ)) := by
    rw [← Real.rpow_natCast ρ₁ 2, ← Real.rpow_mul hd0.le]; norm_num
  have hd_ρ1_sq : (d : ℝ) * ρ₁ ^ 2 = (d : ℝ) ^ (1 / 10 : ℝ) := by
    rw [hρ1_sq, ← Real.rpow_one_add' hd0.le (by norm_num : (1 : ℝ) + -(9 / 10 : ℝ) ≠ 0)]; norm_num
  have hd_ρ1_43 : (d : ℝ) * (ρ₁ ^ 2) ^ ((4 : ℝ) / 3) = (d : ℝ) ^ (-(1 / 5 : ℝ)) := by
    rw [hρ1_sq, ← Real.rpow_mul hd0.le, ← Real.rpow_one_add' hd0.le
      (by norm_num : (1 : ℝ) + -(9 / 10 : ℝ) * ((4 : ℝ) / 3) ≠ 0)]
    norm_num
  -- Step 2: obtain constants from (L9), [L10], (L3), (F10), sandwich, [COVER]
  obtain ⟨Cρ, γ, hCρ, hγ, hL9'⟩ := hL9 ρ hρ_lo hρ_lt_1
  obtain ⟨L₀, C₁₀, hL₀, hC₁₀, hL10'⟩ := l8_l10 ρ ρ₁ Cρ hρ_pos hρ_lt_ρ1 hρ1_lt_1 hCρ
  obtain ⟨c₂, hc₂, hL3'⟩ := hL3 lamLo κ cb hlo hκ hcb hcb4
  obtain ⟨C_NL, hC_NL, hNL'⟩ := hNL
  obtain ⟨C_sand, hC_sand, hSand⟩ := SCAng.sand_width hd
  obtain ⟨C_cov, hC_cov, hCov⟩ := l8_cover
  -- Step 3: choose `α, ε, δ` depending ONLY on `d, lamLo, κ, cb`
  set α : ℝ := min cb (min (γ / (8 * Real.log (d : ℝ))) (c₂ / (2 * Real.log (d : ℝ))))
  have hα_pos : 0 < α := lt_min hcb (lt_min (by positivity) (by positivity))
  have hα_cb : α ≤ cb := min_le_left _ _
  have hα_4 : α ≤ 1 / 4 := hα_cb.trans hcb4
  have hα_γ : 4 * α * Real.log (d : ℝ) ≤ γ / 2 := by
    have h1 : α ≤ γ / (8 * Real.log (d : ℝ)) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : α * (8 * Real.log (d : ℝ)) ≤ γ := (le_div_iff₀ (by positivity)).1 h1
    linarith
  have hα_c2 : α * Real.log (d : ℝ) / 10 ≤ c₂ / 20 := by
    have h1 : α ≤ c₂ / (2 * Real.log (d : ℝ)) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : α * (2 * Real.log (d : ℝ)) ≤ c₂ := (le_div_iff₀ (by positivity)).1 h1
    linarith
  set ε : ℝ := α / 20
  have hε_pos : 0 < ε := by positivity
  set δ : ℝ := min (γ / 16) (min (c₂ / 16) (α * Real.log (d : ℝ) / 30))
  have hδ_pos : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hδ_γ : δ ≤ γ / 16 := min_le_left _ _
  have hδ_c2 : δ ≤ c₂ / 16 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_α : δ ≤ α * Real.log (d : ℝ) / 30 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨C_ff, hC_ff, hFF⟩ := l8_fwd_flip hd ε hε_pos
  refine ⟨δ, hδ_pos, fun Cbias Ccnt m hCb hCc => ?_⟩
  obtain ⟨C₃, hC₃, hL3''⟩ := hL3' Cbias hCb
  -- Step 4: choose threshold depth `s₀` and final constants `c, C`
  set B_min : ℝ := min (qd d / 2) ((qd d / 2) * min 1 (min ((d : ℝ)⁻¹) (L₀ / (3 * (d : ℝ)))))
  have hBmin_pos : 0 < B_min := lt_min (by positivity)
    (mul_pos (by positivity) (lt_min zero_lt_one (lt_min (by positivity) (by positivity))))
  set s₀ : ℕ := max 4 (Nat.ceil (2 * (C_sand / B_min) ^ 2) + 1)
  have hs₀_4 : 4 ≤ s₀ := le_max_left _ _
  set K₁ : ℝ := 2 * ((d : ℝ) + 1) ^ 2 * Ccnt
  set C_net : ℝ := C_cov * Cρ * K₁ ^ 2
  set r_net : ℝ := Real.exp (-(γ / 4))
  have hr_net0 : 0 ≤ r_net := (Real.exp_pos _).le
  have hr_net1 : r_net < 1 := Real.exp_lt_one_iff.2 (by linarith)
  set C_N : ℝ := C_net / (1 - r_net) ^ 2
  set M₀ : ℝ := 9 * (m : ℝ) * C₁₀
  have hM₀ : 0 ≤ M₀ := by positivity
  set r_err : ℝ := Real.exp (-(2 * δ))
  have hr_err0 : 0 ≤ r_err := (Real.exp_pos _).le
  have hr_err1 : r_err < 1 := Real.exp_lt_one_iff.2 (by linarith)
  set C_err : ℝ := M₀ / (1 - r_err)
  set C_small : ℝ := ∑ k ∈ range s₀, Ccnt * Real.exp (δ * k)
  set C_E : ℝ := (4 / qd d ^ 2) * C₃ * Ccnt
  set C_H0 : ℝ := (8 / qd d ^ 2) * ((d : ℝ) + 1) * C_ff
  set C_H : ℝ := C_H0 ^ ((4 : ℝ) / 3) * Ccnt * (d : ℝ) ^ (1 / 5 : ℝ)
  set C_D : ℝ := C_E + C_NL * C_H
  set r_xi : ℝ := Real.exp (-δ)
  have hr_xi0 : 0 ≤ r_xi := (Real.exp_pos _).le
  have hr_xi1 : r_xi < 1 := Real.exp_lt_one_iff.2 (by linarith)
  set c : ℝ := (1 - r_xi) / (M₀ + 1)
  have hc_pos : 0 < c := div_pos (by linarith) (by positivity)
  set C : ℝ := max C_N (c * (C_small + C_err) + C_D)
  have hCN0 : 0 ≤ C_N := by positivity
  have hC0 : 0 ≤ C := le_max_of_le_left hCN0
  refine ⟨c, C, hc_pos, hC0, fun V _ _ G _ hdeg lam hlam Z hZ ι _ _ R hw hloc hcnt hmult => ?_⟩
  have hZpos : 0 < Z := lt_of_lt_of_le zero_lt_one hZ
  have hsubcrit : IsSubcrit d lam := l8_lamOK_isSubcrit hd hlo hlam
  have hlam0 : ∀ x, 0 ≤ lam x := fun x => (hsubcrit x).1
  have hμ0 : ∀ σ, 0 ≤ SCProb.hcMu G lam σ := hcMu_nonneg G hlam0
  have hμ1 : ∑ σ, SCProb.hcMu G lam σ = 1 := hcMu_sum_one G hlam0
  obtain ⟨σs⟩ := Walks.exists_slotLabel G d hdeg
  obtain ⟨Pj, hPjT, hPjId, hQPj, hApow, hPjDiag⟩ := hL9' V G hdeg σs
  let S_big : Finset ℕ := (univ.filter (fun i : ι => s₀ ≤ R.dep i ∧ 0 < R.wt i)).image R.dep
  -- Step 5: single-depth net `N_s` and error `D'_s` for every `s ≥ s₀`
  have hdepth : ∀ s : ℕ, s₀ ≤ s →
      ∃ (Ns : Finset (ι → ℝ)) (Ds : (V → Bool) → ℝ),
        Ns.Nonempty ∧
        (∀ v ∈ Ns, ∀ i, ¬ (R.dep i = s ∧ 0 < R.wt i) → v i = 0) ∧
        Real.log Ns.card ≤ C_net * ((s : ℝ) + 1) * r_net ^ s * Z ∧
        (∀ σ, 0 ≤ Ds σ) ∧
        (∀ σ, ∃ v ∈ Ns, ∑ i ∈ l8_Rs R s, (R.fvec G d σ i - v i) ^ 2 ≤ M₀ * (Ds σ + r_err ^ s * Z)) ∧
        logMGF (SCProb.hcMu G lam) (fun σ => Real.exp (δ * (s : ℝ)) * Ds σ) ≤ C_D * Z := by
    intro s hs
    set ℓ : ℕ := ⌊α * (s : ℝ)⌋₊
    have hs4 : 4 ≤ s := hs₀_4.trans hs
    have hℓ_le : (ℓ : ℝ) ≤ α * (s : ℝ) := Nat.floor_le (by positivity)
    have hℓ_gt : α * (s : ℝ) - 1 < (ℓ : ℝ) := by linarith [Nat.lt_floor_add_one (α * (s : ℝ))]
    have hℓ_q : 4 * ℓ ≤ s := by
      have : (4 * ℓ : ℝ) ≤ (s : ℝ) := by
        calc (4 * ℓ : ℝ) = 4 * (ℓ : ℝ) := by ring
          _ ≤ 4 * (α * (s : ℝ)) := by linarith
          _ ≤ 4 * ((1 / 4) * (s : ℝ)) := by nlinarith
          _ = (s : ℝ) := by ring
      exact_mod_cast this
    have hsl_ge1 : 1 ≤ s - ℓ := by omega
    have hsl_half : (s : ℝ) / 2 ≤ ((s - ℓ : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : ℓ ≤ s)]
      have h4 : (4 : ℝ) * (ℓ : ℝ) ≤ (s : ℝ) := by exact_mod_cast hℓ_q
      linarith
    have hℓ_cb : ℓ ≤ ⌊cb * (s : ℝ)⌋₊ :=
      Nat.floor_mono (mul_le_mul_of_nonneg_right hα_cb (Nat.cast_nonneg s))
    set Ms : ℝ := (2 / qd d) * (C_sand / Real.sqrt ((s - ℓ : ℕ) : ℝ))
    have hsqrt_ge : C_sand / B_min ≤ Real.sqrt ((s - ℓ : ℕ) : ℝ) := by
      have hs_ge : 2 * (C_sand / B_min) ^ 2 ≤ (s : ℝ) := by
        have h1 : Nat.ceil (2 * (C_sand / B_min) ^ 2) ≤ s := by
          have : Nat.ceil (2 * (C_sand / B_min) ^ 2) + 1 ≤ s₀ := le_max_right _ _
          omega
        exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
      have hsq : (C_sand / B_min) ^ 2 ≤ ((s - ℓ : ℕ) : ℝ) := by linarith
      calc C_sand / B_min = Real.sqrt ((C_sand / B_min) ^ 2) :=
            (Real.sqrt_sq (div_nonneg hC_sand hBmin_pos.le)).symm
        _ ≤ Real.sqrt ((s - ℓ : ℕ) : ℝ) := Real.sqrt_le_sqrt hsq
    have hsqrt_pos : 0 < Real.sqrt ((s - ℓ : ℕ) : ℝ) :=
      Real.sqrt_pos.2 (Nat.cast_pos.2 (by omega))
    have hCsand_le : C_sand / Real.sqrt ((s - ℓ : ℕ) : ℝ) ≤ B_min := by
      rw [div_le_iff₀ hsqrt_pos]
      have := mul_le_mul_of_nonneg_left hsqrt_ge hBmin_pos.le
      rwa [mul_div_cancel₀ _ hBmin_pos.ne'] at this
    have hCsand_q : C_sand / Real.sqrt ((s - ℓ : ℕ) : ℝ) ≤ qd d / 2 :=
      hCsand_le.trans (min_le_left _ _)
    have hMs_0 : 0 ≤ Ms := by positivity
    have hMs_bound : Ms ≤ min 1 (min ((d : ℝ)⁻¹) (L₀ / (3 * (d : ℝ)))) := by
      have h1 : C_sand / Real.sqrt ((s - ℓ : ℕ) : ℝ) ≤
          (qd d / 2) * min 1 (min ((d : ℝ)⁻¹) (L₀ / (3 * (d : ℝ)))) :=
        hCsand_le.trans (min_le_right _ _)
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 / qd d)
      have he : (2 / qd d) * ((qd d / 2) * min 1 (min ((d : ℝ)⁻¹) (L₀ / (3 * (d : ℝ))))) =
          min 1 (min ((d : ℝ)⁻¹) (L₀ / (3 * (d : ℝ)))) := by field_simp
      rwa [he] at h2
    have hMs_1 : Ms ≤ 1 := hMs_bound.trans (min_le_left _ _)
    have hMs_d : (d : ℝ) * Ms ≤ 1 := by
      have h1 : Ms ≤ (d : ℝ)⁻¹ := hMs_bound.trans ((min_le_right _ _).trans (min_le_left _ _))
      have := mul_le_mul_of_nonneg_left h1 hd0.le
      rwa [mul_inv_cancel₀ hd0.ne'] at this
    have hMs_L0 : 3 * (d : ℝ) * Ms ≤ L₀ := by
      have h1 : Ms ≤ L₀ / (3 * (d : ℝ)) :=
        hMs_bound.trans ((min_le_right _ _).trans (min_le_right _ _))
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 3 * (d : ℝ))).1 h1
      linarith
    have hsandLog_bd : ∀ t ∈ l8_sandLog d (s - ℓ), |t| ≤ Ms := fun t ht =>
      l8_sandLog_abs_le hd hsl_ge1 (hSand (s - ℓ) hsl_ge1) hCsand_q ht
    obtain ⟨Ns, hNs_ne, hNs_supp, hNs_card, hNs_approx⟩ :=
      l8_depth_net_approx G hd hdeg σs Pj hPjT hPjId hw hloc hZpos hCc hcnt hmult
        hρ1_pos hCρ hγ hC₁₀ hC_cov hα_γ hδ_γ hMs_0 hMs_1 hMs_d hMs_L0 hs4 hℓ_le hℓ_q
        hsandLog_bd hPjDiag (fun T a ha => hCov _ _ T a ha)
        (fun Nf Lip a hL0' hLle ha hLip z zh y hz hy hyz hzh0 hzh =>
          hL10' (V × Fin (d + 1)) (portQ G d σs) Pj Nf Lip a hL0' hLle ha
            (l8_portQ_norm_le G hd σs) hPjT hPjId hQPj hApow hLip ℓ z zh y hz hy hyz hzh0 hzh)
    have hE_Ds : Real.exp (δ * (s : ℝ)) * expect (SCProb.hcMu G lam) (l8_Ds G d σs R ρ₁ s ℓ) ≤
        C_E * Z :=
      l8_depth_expect_Ds G hd hdeg σs hlam0 hloc hZpos hCc hcnt hρ1_pos hC₃ hd_ρ1_sq hα_c2 hδ_c2
        hs4 hℓ_le hℓ_q hℓ_cb (hSand (s - ℓ) hsl_ge1) hCsand_q
        (fun a z haz hB hcb' hbi γ hγ =>
          hL3'' V G hdeg lam hlam a z s haz (by omega) hB hcb' hbi ℓ hℓ_cb γ hγ)
    obtain ⟨h_y, hh_nn, hflip, hH_43⟩ :=
      l8_depth_flip_Ds G hd hdeg σs lam hloc hZpos hCc hcnt hρ1_pos hd_ρ1_43 hα_pos hε_pos rfl
        hδ_α hC_ff hMs_1 hs4 hℓ_gt hℓ_q (hSand (s - ℓ) hsl_ge1) hCsand_q hsandLog_bd
        (fun a z h haz hB σ y => hFF V G hdeg a z h haz hB σ y)
    have hDs_exp : logMGF (SCProb.hcMu G lam)
        (fun σ => Real.exp (δ * (s : ℝ)) * l8_Ds G d σs R ρ₁ s ℓ σ) ≤ C_D * Z := by
      have hnl := hNL' V G hdeg lam hsubcrit
        (fun σ => Real.exp (δ * (s : ℝ)) * l8_Ds G d σs R ρ₁ s ℓ σ) h_y hh_nn hflip
      have hcent_eq : centLogMGF (SCProb.hcMu G lam)
          (fun σ => Real.exp (δ * (s : ℝ)) * l8_Ds G d σs R ρ₁ s ℓ σ) =
          logMGF (SCProb.hcMu G lam) (fun σ => Real.exp (δ * (s : ℝ)) * l8_Ds G d σs R ρ₁ s ℓ σ) -
            Real.exp (δ * (s : ℝ)) * expect (SCProb.hcMu G lam) (l8_Ds G d σs R ρ₁ s ℓ) := by
        unfold centLogMGF logMGF
        have hEx : expect (SCProb.hcMu G lam)
            (fun σ => Real.exp (δ * (s : ℝ)) * l8_Ds G d σs R ρ₁ s ℓ σ) =
            Real.exp (δ * (s : ℝ)) * expect (SCProb.hcMu G lam) (l8_Ds G d σs R ρ₁ s ℓ) := by
          unfold SCPositive.expect; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun σ _ => by ring
        rw [hEx, l8_logE_sub_const hμ0 hμ1]
      rw [hcent_eq] at hnl
      have h2 : C_NL * ∑ y, h_y y ^ ((4 : ℝ) / 3) ≤ C_NL * (C_H * Z) :=
        mul_le_mul_of_nonneg_left hH_43 hC_NL
      simp only [C_D]; linarith
    refine ⟨Ns, l8_Ds G d σs R ρ₁ s ℓ, hNs_ne, hNs_supp, hNs_card, fun σ => ?_, hNs_approx, hDs_exp⟩
    exact mul_nonneg (pow_nonneg hρ1_pos.le _) (Finset.sum_nonneg fun p _ => sq_nonneg _)
  -- Step 6: assemble product net across `S_big` and apply generalized Hölder
  exact l8_assemble_product_net G hd lam hlam0 R hw (fun i hi => (hloc i hi).1) hZpos hcnt s₀
    (by positivity) hr_net0 hr_net1 rfl hM₀ hr_err0 hr_err1 rfl rfl (by positivity)
    hr_xi0 hr_xi1 rfl hc_pos rfl (le_max_left _ _) (le_max_right _ _) hdepth

end CritFPTAS.SCLarge
