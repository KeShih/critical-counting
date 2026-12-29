import CritFPTAS.SCClkSibMajDefs
import CritFPTAS.SCCutsPreN_p4_ball
import CritFPTAS.SCCutsPreN_p6_orig
import CritFPTAS.SCCutsPreN_p7
import CritFPTAS.SCClkHardN_nonsep_count
import CritFPTAS.SCGreenSplice

/-!
# SIB-MAJ node [ARM-NEUTRAL] `arm_neutral`: proof of `ArmNeutralStmt d`

Source: `paper/parts/pathpairs.tex:62-91` (Lemma `armneutral`); `proof/clocks.md:332-356`
((C25)–(C26)). Frozen statement: `SCClkSibMajNodes.lean:62` (`SCClkSibMajDefs.lean:1833`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace CritFPTAS
namespace SCClkSib
namespace SM
namespace N

open Finset SimpleGraph SCClkRows SCClkRows.NP

section aux

/-! ## §1. Elementary arithmetic and finite geometric series -/

/-- `d ^ (a * e + b) ≤ S ^ (2 * a + b * kd)` from `d ≤ S ^ kd` and `d ^ e ≤ S ^ 2`. -/
private lemma pow_add_mul_le {d S kd a b e : ℕ} (hdS : d ≤ S ^ kd) (hlog : d ^ e ≤ S ^ 2) :
    d ^ (a * e + b) ≤ S ^ (2 * a + b * kd) := by
  rw [pow_add, mul_comm a e, pow_mul]
  calc (d ^ e) ^ a * d ^ b
      ≤ (S ^ 2) ^ a * (S ^ kd) ^ b :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hlog a) (Nat.pow_le_pow_left hdS b)
    _ = S ^ (2 * a) * S ^ (kd * b) := by rw [← pow_mul, ← pow_mul]
    _ = S ^ (2 * a + kd * b) := (pow_add S _ _).symm
    _ = S ^ (2 * a + b * kd) := by rw [mul_comm kd b]

/-- `d ^ max h₀ (5 * (8 * presR0 d S + 2)) ≤ S ^ M` for a `d`-only exponent `M` (`S ≥ 2`). -/
private lemma arm_neutral_pow_bound {d : ℕ} (hd : 2 ≤ d) (h₀ S : ℕ) (hS : 2 ≤ S) :
    d ^ max h₀ (5 * (8 * presR0 d S + 2)) ≤
      S ^ max (h₀ * (Nat.log 2 d + 1)) (16000 + 8010 * (Nat.log 2 d + 1)) := by
  set kd := Nat.log 2 d + 1
  set M := max (h₀ * kd) (16000 + 8010 * kd)
  have hd_le_2 : d ≤ 2 ^ kd := (Nat.lt_pow_succ_log_self (by norm_num) d).le
  have hd_le_S : d ≤ S ^ kd := hd_le_2.trans (Nat.pow_le_pow_left hS kd)
  have h1 : d ^ h₀ ≤ S ^ M := calc
    d ^ h₀ ≤ (S ^ kd) ^ h₀ := Nat.pow_le_pow_left hd_le_S h₀
    _ = S ^ (h₀ * kd) := by rw [← pow_mul, mul_comm]
    _ ≤ S ^ M := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have hlog : d ^ Nat.log d (2 * S) ≤ S ^ 2 := by
    have hpow := Nat.pow_log_le_self d (by omega : 2 * S ≠ 0)
    have h2S : 2 * S ≤ S ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right S hS
    exact hpow.trans h2S
  have heq : 5 * (8 * presR0 d S + 2) = 8000 * Nat.log d (2 * S) + 8010 := by
    unfold presR0; omega
  have h2 : d ^ (5 * (8 * presR0 d S + 2)) ≤ S ^ M := by
    rw [heq]
    have hmul : d ^ (8000 * Nat.log d (2 * S) + 8010) ≤ S ^ (2 * 8000 + 8010 * kd) :=
      pow_add_mul_le hd_le_S hlog
    exact hmul.trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  rcases le_total h₀ (5 * (8 * presR0 d S + 2)) with hle | hle
  · rwa [max_eq_right hle]
  · rwa [max_eq_left hle]

/-- `8 * presR0 d S ≤ armR C₁ S` for `C₁ ≥ 3200`, `d ≥ 2`, `S ≥ 2`. -/
private lemma arm_neutral_eight_presR0_le_armR {d C₁ S : ℕ} (hd : 2 ≤ d) (hC₁ : 3200 ≤ C₁)
    (hS : 2 ≤ S) : 8 * presR0 d S ≤ armR C₁ S := by
  have hlog : Nat.log d (2 * S) ≤ Nat.log 2 S + 1 := by
    have h1 : Nat.log d (2 * S) ≤ Nat.log 2 (2 * S) := Nat.log_anti_left (by norm_num) hd
    have h2 : Nat.log 2 (2 * S) = Nat.log 2 S + 1 := by
      rw [mul_comm, Nat.log_mul_base (by norm_num) (by omega)]
    omega
  unfold presR0 armR
  have hpos : 1 ≤ Nat.log 2 S + 1 := by omega
  have h3200 : 3200 * (Nat.log 2 S + 1) ≤ C₁ * (Nat.log 2 S + 1) :=
    Nat.mul_le_mul_right _ hC₁
  omega

/-- `S ^ 2 ≤ d ^ (armR C₁ S / 2)` for `C₁ ≥ 6`, `d ≥ 2`, `S ≥ 2`. -/
private lemma arm_neutral_sq_le_pow_half_armR {d C₁ S : ℕ} (hd : 2 ≤ d) (hC₁ : 6 ≤ C₁)
    (hS : 2 ≤ S) : S ^ 2 ≤ d ^ (armR C₁ S / 2) := by
  have hSlt : S ≤ 2 ^ (Nat.log 2 S + 1) := (Nat.lt_pow_succ_log_self (by norm_num) S).le
  have hhalf : 2 * (Nat.log 2 S + 1) ≤ armR C₁ S / 2 := by
    unfold armR
    have : 6 * (Nat.log 2 S + 1) ≤ C₁ * (Nat.log 2 S + 1) := Nat.mul_le_mul_right _ hC₁
    omega
  calc S ^ 2 ≤ (2 ^ (Nat.log 2 S + 1)) ^ 2 := Nat.pow_le_pow_left hSlt 2
    _ = 2 ^ (2 * (Nat.log 2 S + 1)) := by rw [← pow_mul, mul_comm]
    _ ≤ d ^ (2 * (Nat.log 2 S + 1)) := Nat.pow_le_pow_left hd _
    _ ≤ d ^ (armR C₁ S / 2) := Nat.pow_le_pow_right (by omega) hhalf

/-- Finite odd-weighted geometric series bound: `∑_{h<N} (2h+1) r^h ≤ (1+r)/(1-r)^2` for `r ∈ [0,1)`. -/
private lemma arm_neutral_sum_odd_geom {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ h ∈ range N, ((2 * h + 1 : ℕ) : ℝ) * r ^ h ≤ (1 + r) / (1 - r) ^ 2 := by
  have hident : ∀ n : ℕ, (1 - r) ^ 2 * ∑ h ∈ range n, ((2 * h + 1 : ℕ) : ℝ) * r ^ h =
      (1 + r) - ((2 * (n : ℝ) + 1) * r ^ n - (2 * (n : ℝ) - 1) * r ^ (n + 1)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, mul_add, ih]
      push_cast
      rw [pow_succ, pow_succ]
      ring
  have hrem : 0 ≤ (2 * (N : ℝ) + 1) * r ^ N - (2 * (N : ℝ) - 1) * r ^ (N + 1) := by
    rw [pow_succ]
    have hfac : (2 * (N : ℝ) + 1) * r ^ N - (2 * (N : ℝ) - 1) * (r ^ N * r) =
        r ^ N * ((2 * (N : ℝ) + 1) - (2 * (N : ℝ) - 1) * r) := by ring
    rw [hfac]
    refine mul_nonneg (pow_nonneg hr0 N) ?_
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    nlinarith
  have hpos : (0 : ℝ) < (1 - r) ^ 2 := sq_pos_of_pos (by linarith)
  rw [le_div_iff₀' hpos, hident N]
  linarith

/-- `√(a^n) = (√a)^n` for `a ≥ 0`. -/
private lemma sqrt_pow_eq {a : ℝ} (ha : 0 ≤ a) : ∀ n : ℕ, Real.sqrt (a ^ n) = (Real.sqrt a) ^ n
  | 0 => by simp
  | n + 1 => by rw [pow_succ, Real.sqrt_mul (pow_nonneg ha n), sqrt_pow_eq ha n, pow_succ]

/-- `√(a + b) ≤ √a + √b` for `a, b ≥ 0`. -/
private lemma sqrt_add_le_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b :=
  Real.sqrt_le_iff.2 ⟨by positivity, by
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]⟩

/-- Membership in `rootsOf G T` without a `DecidableRel` instance clash. -/
private lemma mem_rootsOf {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {T : Finset V} {x : V} : x ∈ rootsOf G T ↔ x ∈ T ∧ ∃ y, y ∉ T ∧ G.Adj x y := by
  classical simp [rootsOf]

/-! ## §2. Tree ball, degrees, and absence of other roots -/

section geom

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- `FullBall G d x (h / 5)` from `bFail G d (2 * S ^ D) x ≤ S^{-D'}` via `SCCutsPre.N.p4_ball_proof`. -/
private lemma arm_neutral_fullBall_of_bFail {d h₀ S D D' : ℕ} (hd : 2 ≤ d) (hS : 2 ≤ S)
    (hdeg : ∀ v, G.degree v ≤ d + 1)
    (hp4 : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (x : V) (h : ℕ), h₀ ≤ h →
        (∀ j : ℕ, Walks.failProb G d j x ≤ 1 * (1 + (j : ℝ)) ^ 6 * ((d : ℝ)⁻¹) ^ h) →
        SCCutsPre.FullBall G d x (h / 5))
    (hD : max (h₀ * (Nat.log 2 d + 1)) (16000 + 8010 * (Nat.log 2 d + 1)) ≤ D)
    (hD' : max (h₀ * (Nat.log 2 d + 1)) (16000 + 8010 * (Nat.log 2 d + 1)) ≤ D')
    {x : V} (hbF : bFail G d (2 * S ^ D) x ≤ ((S : ℝ) ^ D')⁻¹) :
    SCCutsPre.FullBall G d x (max h₀ (5 * (8 * presR0 d S + 2)) / 5) := by
  set h := max h₀ (5 * (8 * presR0 d S + 2))
  set M := max (h₀ * (Nat.log 2 d + 1)) (16000 + 8010 * (Nat.log 2 d + 1))
  have hd1 : 1 ≤ d := by omega
  have hdh_nat : d ^ h ≤ S ^ M := arm_neutral_pow_bound hd h₀ S hS
  have hdh_R : (d : ℝ) ^ h ≤ (S : ℝ) ^ M := by exact_mod_cast hdh_nat
  have hS1 : (1 : ℝ) ≤ S := by exact_mod_cast (by omega : 1 ≤ S)
  have hSM_D : (S : ℝ) ^ M ≤ (S : ℝ) ^ D := pow_le_pow_right₀ hS1 hD
  have hSM_D' : (S : ℝ) ^ M ≤ (S : ℝ) ^ D' := pow_le_pow_right₀ hS1 hD'
  have hdpos : (0 : ℝ) < (d : ℝ) ^ h := by positivity
  refine hp4 V G hdeg x h (le_max_left _ _) fun j => ?_
  rw [one_mul]
  by_cases hj : j ≤ 2 * S ^ D
  · have hmono : Walks.failProb G d j x ≤ Walks.failProb G d (2 * S ^ D) x :=
      Walks.failProb_mono hd1 hdeg x hj
    have heq : Walks.failProb G d (2 * S ^ D) x = bFail G d (2 * S ^ D) x :=
      (Walks.sum_disp_len d x (2 * S ^ D)).symm
    have hinv : ((S : ℝ) ^ D')⁻¹ ≤ ((d : ℝ)⁻¹) ^ h := by
      rw [inv_pow]
      exact inv_anti₀ hdpos (hdh_R.trans hSM_D')
    have h1j : (1 : ℝ) ≤ (1 + (j : ℝ)) ^ 6 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) j])
    calc Walks.failProb G d j x ≤ ((S : ℝ) ^ D')⁻¹ := by linarith
      _ ≤ ((d : ℝ)⁻¹) ^ h := hinv
      _ ≤ (1 + (j : ℝ)) ^ 6 * ((d : ℝ)⁻¹) ^ h := le_mul_of_one_le_left (by positivity) h1j
  · have hfp1 : Walks.failProb G d j x ≤ 1 := by
      rw [Walks.failProb_eq]
      linarith [Walks.survLen_nonneg (G := G) d x (j + 1)]
    have hSD_lt : (S : ℝ) ^ D < 1 + (j : ℝ) := by
      have : S ^ D < 1 + j := by omega
      exact_mod_cast this
    have h1j_ge : (1 : ℝ) ≤ 1 + (j : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have hdh_le_pow6 : (d : ℝ) ^ h ≤ (1 + (j : ℝ)) ^ 6 := by
      calc (d : ℝ) ^ h ≤ (S : ℝ) ^ D := hdh_R.trans hSM_D
        _ ≤ 1 + (j : ℝ) := hSD_lt.le
        _ = (1 + (j : ℝ)) ^ 1 := (pow_one _).symm
        _ ≤ (1 + (j : ℝ)) ^ 6 := pow_le_pow_right₀ h1j_ge (by omega)
    have h1 : (1 : ℝ) ≤ (1 + (j : ℝ)) ^ 6 * ((d : ℝ)⁻¹) ^ h := by
      rw [inv_pow, ← div_eq_mul_inv, one_le_div hdpos]
      exact hdh_le_pow6
    exact hfp1.trans h1

/-- The support of a simple path `q : G.Path x y` belongs to `Walks.pfrom G x`. -/
private lemma path_support_mem_pfrom {x y : V} (q : G.Path x y) :
    q.1.support ∈ Walks.pfrom G x := by
  refine Walks.mem_pfrom.2 ⟨?_, q.2.support_nodup, q.1.isChain_adj_support⟩
  have hne : q.1.support ≠ [] := SimpleGraph.Walk.support_ne_nil q.1
  rw [← Walks.headD_eq_iff hne (a := x)]
  cases h : q.1.support with
  | nil => exact absurd h hne
  | cons a t =>
    have hh := SimpleGraph.Walk.head_support q.1
    simp [h] at hh ⊢
    exact hh

/-- The last element of `q.1.support` is `y`. -/
private lemma path_support_getLastD {x y : V} (q : G.Path x y) :
    q.1.support.getLastD x = y := by
  have hne : q.1.support ≠ [] := SimpleGraph.Walk.support_ne_nil q.1
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne, Option.getD_some]
  exact SimpleGraph.Walk.getLast_support q.1

/-- `FullBall G d x l` with `ρ + 1 ≤ l` implies `BallTree (restr G T) x ρ`. -/
private lemma arm_neutral_ballTree_of_fullBall {d l ρ : ℕ} {T : Finset V} {x : V}
    (hfb : SCCutsPre.FullBall G d x l) (hl : ρ + 1 ≤ l) :
    BallTree (restr G T) x ρ := by
  intro y c hc
  by_contra hall
  push Not at hall
  set c' := c.mapLe (restr_le G T)
  have hc' : c'.IsCycle := hc.mapLe (restr_le G T)
  have hdist_le : ∀ w ∈ c'.support, G.edist x w ≤ (ρ : ℕ∞) := by
    intro w hw
    have hw' : w ∈ c.support := by simpa [c', SimpleGraph.Walk.support_mapLe_eq_support] using hw
    exact (SimpleGraph.edist_anti (restr_le G T)).trans (hall w hw')
  have hreach : ∀ w ∈ c'.support, G.Reachable x w := fun w hw =>
    SimpleGraph.reachable_of_edist_ne_top (ne_top_of_le_ne_top (by simp) (hdist_le w hw))
  obtain ⟨w, hw_fin, hmax⟩ := Finset.exists_max_image c'.support.toFinset (G.dist x)
    ⟨y, by simp [SimpleGraph.Walk.start_mem_support]⟩
  have hw : w ∈ c'.support := List.mem_toFinset.1 hw_fin
  set m := G.dist x w with hm_def
  have hm_le : m ≤ ρ := by
    have hcoe : (m : ℕ∞) = G.edist x w := (hreach w hw).coe_dist_eq_edist
    exact_mod_cast (hcoe ▸ hdist_le w hw)
  set r := c'.rotate w hw
  have hr : r.IsCycle := hc'.rotate hw
  have hnil : ¬ r.Nil := hr.not_nil
  have ha_adj : G.Adj w r.snd := r.adj_snd hnil
  have hb_adj : G.Adj w r.penultimate := (r.adj_penultimate hnil).symm
  have hab : r.snd ≠ r.penultimate := hr.snd_ne_penultimate
  have ha_mem : r.snd ∈ c'.support := by
    rw [← SimpleGraph.Walk.mem_support_rotate_iff c' w hw]
    exact r.getVert_mem_support 1
  have hb_mem : r.penultimate ∈ c'.support := by
    rw [← SimpleGraph.Walk.mem_support_rotate_iff c' w hw]
    exact r.getVert_mem_support _
  have hda : G.dist x r.snd ≤ m := hmax _ (List.mem_toFinset.2 ha_mem)
  have hdb : G.dist x r.penultimate ≤ m := hmax _ (List.mem_toFinset.2 hb_mem)
  obtain ⟨pa, hpa_path, hpa_len⟩ := (hreach _ ha_mem).exists_path_of_dist
  obtain ⟨pb, hpb_path, hpb_len⟩ := (hreach _ hb_mem).exists_path_of_dist
  have mk_ext : ∀ {u : V} (q : G.Path x u), G.Adj w u → q.1.length ≤ m →
      q.1.support ++ [w] ∈ Walks.pfrom G x ∧ (q.1.support ++ [w]).length ≤ l + 1 ∧
        (q.1.support ++ [w]).getLastD x = w := by
    intro u q hwu hqlen
    have hw_not_mem : w ∉ q.1.support := by
      intro hmem
      have hspec := SimpleGraph.Walk.take_spec q.1 hmem
      have hlen_eq : (q.1.takeUntil w hmem).length + (q.1.dropUntil w hmem).length = q.1.length := by
        rw [← SimpleGraph.Walk.length_append, hspec]
      have hdrop_pos : 0 < (q.1.dropUntil w hmem).length := by
        cases hdrop : q.1.dropUntil w hmem with
        | nil => exact absurd rfl hwu.ne
        | cons _ _ => simp
      have hdist_le_take : G.dist x w ≤ (q.1.takeUntil w hmem).length :=
        SimpleGraph.dist_le (q.1.takeUntil w hmem)
      omega
    have hqp := Walks.mem_pfrom.1 (path_support_mem_pfrom q)
    have hqne : q.1.support ≠ [] := SimpleGraph.Walk.support_ne_nil q.1
    refine ⟨Walks.mem_pfrom.2 ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [List.head?_append_of_ne_nil _ hqne]; exact hqp.1
    · refine List.nodup_append.2 ⟨hqp.2.1, List.nodup_singleton w, fun a ha b hb => ?_⟩
      rw [List.mem_singleton] at hb; subst hb
      exact fun e => hw_not_mem (e ▸ ha)
    · refine List.isChain_append.2 ⟨hqp.2.2, List.isChain_singleton w, fun a ha b hb => ?_⟩
      rw [List.getLast?_eq_some_getLast hqne, Option.mem_def, Option.some.injEq] at ha
      rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
      subst ha; subst hb
      rw [SimpleGraph.Walk.getLast_support]
      exact hwu.symm
    · rw [List.length_append, List.length_singleton, SimpleGraph.Walk.length_support]; omega
    · simp
  let qa : G.Path x r.snd := ⟨pa, hpa_path⟩
  let qb : G.Path x r.penultimate := ⟨pb, hpb_path⟩
  obtain ⟨hγa_mem, hγa_len, hγa_last⟩ := mk_ext qa ha_adj (hpa_len.symm ▸ hda)
  obtain ⟨hγb_mem, hγb_len, hγb_last⟩ := mk_ext qb hb_adj (hpb_len.symm ▸ hdb)
  have heq : qa.1.support ++ [w] = qb.1.support ++ [w] :=
    hfb.2 _ hγa_mem _ hγb_mem hγa_len hγb_len (hγa_last.trans hγb_last.symm)
  have hsup_eq : qa.1.support = qb.1.support := List.append_cancel_right heq
  have hlast_eq : qa.1.support.getLastD x = qb.1.support.getLastD x := congrArg (·.getLastD x) hsup_eq
  rw [path_support_getLastD qa, path_support_getLastD qb] at hlast_eq
  exact hab hlast_eq

/-- `FullBall G d x l` gives `G.degree y = d + 1` for every `y` within `G`-distance `ρ` (`ρ + 1 ≤ l`). -/
private lemma arm_neutral_deg_of_fullBall {d l ρ : ℕ} {x y : V}
    (hfb : SCCutsPre.FullBall G d x l) (hl : ρ + 1 ≤ l) (hdist : G.edist x y ≤ (ρ : ℕ∞)) :
    G.degree y = d + 1 := by
  have hreach : G.Reachable x y :=
    SimpleGraph.reachable_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top ρ) hdist)
  obtain ⟨q, hq_path, hqlen⟩ := hreach.exists_path_of_dist
  let qp : G.Path x y := ⟨q, hq_path⟩
  have hq_le : qp.1.length ≤ ρ := by
    have hcoe : (qp.1.length : ℕ∞) = G.edist x y := hqlen.symm ▸ hreach.coe_dist_eq_edist
    exact_mod_cast (hcoe ▸ hdist)
  have hlen : qp.1.support.length ≤ l := by
    rw [SimpleGraph.Walk.length_support]; omega
  have hdeg := hfb.1 qp.1.support (path_support_mem_pfrom qp) hlen
  rwa [path_support_getLastD qp] at hdeg

/-- Any vertex reachable from `x ∈ T` in `restr G T` lies in `T`. -/
private lemma arm_neutral_edist_mem_T {T : Finset V} {x y : V} (hx : x ∈ T)
    (hdist : (restr G T).edist x y ≠ ⊤) : y ∈ T := by
  obtain ⟨q, -⟩ := SimpleGraph.exists_walk_of_edist_ne_top hdist
  clear hdist
  cases q with
  | nil => exact hx
  | @cons a b c hab q' =>
    have hb : b ∈ T := hab.2.2
    clear hx hab
    induction q' with
    | nil => exact hb
    | cons h _ ih => exact ih h.2.2

/-- A vertex in `T \ rootsOf G T` has the same degree in `restr G T` as in `G`. -/
private lemma arm_neutral_restr_deg_eq {T : Finset V} {y : V} (hyT : y ∈ T)
    (hyO : y ∉ rootsOf G T) : (restr G T).degree y = G.degree y := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext z
  rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
  simp only [restr]
  constructor
  · exact fun h => h.1
  · intro hadj
    refine ⟨hadj, hyT, ?_⟩
    by_contra hzT
    exact hyO (mem_rootsOf.2 ⟨hyT, z, hzT, hadj⟩)

/-- No root `y ≠ i` lies within `(restr G T)`-distance `ρ` of a vertex passing `armPass`. -/
private lemma arm_neutral_not_root_of_armPass {d S D D' ρ : ℕ} (hd : 2 ≤ d) {T : Finset V}
    {i x y : V} (hpass : armPass G T d i S D D' x) (hdist : (restr G T).edist x y ≤ (ρ : ℕ∞))
    (hyi : y ≠ i) (hρD : ρ ≤ S ^ D) (hstrict : ((S : ℝ) ^ D')⁻¹ < ((d : ℝ)⁻¹) ^ ρ) :
    y ∉ rootsOf G T := by
  intro hyO
  have hne : (restr G T).edist x y ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top ρ) hdist
  obtain ⟨q, hqlen⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne
  have hqρ : q.length ≤ ρ := Nat.cast_le.mp (hqlen.symm ▸ hdist)
  have hpow : ((d : ℝ)⁻¹) ^ ρ ≤ SCGreen.greenLe (restr G T) d (S ^ D) x y :=
    (SCClkHard.N.pow_le_greenLe (by omega) (restr G T) q hqρ).trans
      (SCGreen.greenLe_mono (restr G T) d hρD x y)
  have hsum : SCGreen.greenLe (restr G T) d (S ^ D) x y ≤
      ∑ z ∈ (rootsOf G T).erase i, SCGreen.greenLe (restr G T) d (S ^ D) x z :=
    Finset.single_le_sum
      (fun z _ => SCGreen.greenLe_nonneg (restr G T) d (S ^ D) x z) (mem_erase.2 ⟨hyi, hyO⟩)
  exact lt_irrefl _ (hstrict.trans_le (hpow.trans (hsum.trans hpass.2)))

/-- Perform the inverse power comparison before specializing the radius. -/
private lemma arm_neutral_not_root_of_nat {d S D D' ρ : ℕ} (hd : 2 ≤ d) {T : Finset V}
    {i x y : V} (hpass : armPass G T d i S D D' x) (hdist : (restr G T).edist x y ≤ (ρ : ℕ∞))
    (hyi : y ≠ i) (hρD : ρ ≤ S ^ D) (hstrict : d ^ ρ < S ^ D') :
    y ∉ rootsOf G T := by
  refine arm_neutral_not_root_of_armPass hd hpass hdist hyi hρD ?_
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hreal : (d : ℝ) ^ ρ < (S : ℝ) ^ D' := by exact_mod_cast hstrict
  rw [inv_pow]
  exact inv_strictAnti₀ (pow_pos hdpos ρ) hreal

/-! ## §3. Occupancy bridge and `bPlus` comparison -/

/-- `SCGen.occf G b (T.erase u) x = SCClock.hcOcc (restr G T) lam (univ.erase u) x` when `lam = b` on `T`. -/
private lemma arm_neutral_occf_restr_eq_hcOcc {T : Finset V} {b lam : V → ℝ}
    (hb : ∀ v, 0 ≤ b v) (hlam : ∀ v, 0 ≤ lam v) (hagree : ∀ v ∈ T, lam v = b v)
    {u x : V} (hxT : x ∈ T) (hux : u ≠ x) :
    SCGen.occf G b (T.erase u) x = SCClock.hcOcc (restr G T) lam (univ.erase u) x := by
  rw [← SCGen.occf_eq_hcOcc]
  have hsub : T.erase u ⊆ T := erase_subset u T
  have h1 : SCGen.occf G b (T.erase u) x = SCGen.occf (restr G T) lam (T.erase u) x := by
    have hind : indepSets G (T.erase u) = indepSets (restr G T) (T.erase u) := by
      ext I
      rw [SCGen.op_mem_indepSets, SCGen.op_mem_indepSets]
      simp only [IsIndep, restr]
      constructor
      · rintro ⟨hIT, hI⟩
        exact ⟨hIT, fun a ha b' hb' hadj => hI a ha b' hb' hadj.1⟩
      · rintro ⟨hIT, hI⟩
        exact ⟨hIT, fun a ha b' hb' hadj => hI a ha b' hb' ⟨hadj, hsub (hIT ha), hsub (hIT hb')⟩⟩
    have hprod : ∀ I ∈ indepSets (restr G T) (T.erase u), ∏ v ∈ I, b v = ∏ v ∈ I, lam v := by
      intro I hI
      refine Finset.prod_congr rfl fun v hv => (hagree v (hsub ((SCGen.op_mem_indepSets.1 hI).1 hv))).symm
    unfold SCGen.occf SCGen.Zf
    rw [hind]
    congr 1
    · refine Finset.sum_congr rfl fun I hI => hprod I (mem_filter.1 hI).1
    · exact Finset.sum_congr rfl hprod
  rw [h1]
  have hisol : ∀ A B : Finset V, x ∈ A → (∀ w ∈ B, w ∉ T) →
      SCGen.occf (restr G T) lam A x = SCGen.occf (restr G T) lam (A ∪ B) x := by
    intro A B hxA hBT
    induction B using Finset.induction_on with
    | empty => simp
    | @insert w B hwB ih =>
      have hwT : w ∉ T := hBT w (mem_insert_self w B)
      have hB' : ∀ z ∈ B, z ∉ T := fun z hz => hBT z (mem_insert_of_mem hz)
      rw [ih hB', union_insert]
      by_cases hwAB : w ∈ A ∪ B
      · rw [insert_eq_of_mem hwAB]
      · have hxw : x ≠ w := fun e => hwAB (e ▸ mem_union_left B hxA)
        have hZ : ∀ R ⊆ insert w (A ∪ B), SCGen.Zf (restr G T) lam R ≠ 0 := fun R _ =>
          (lt_of_lt_of_le one_pos (SCGen.one_le_Zf hlam R)).ne'
        have htot := SCGen.occf_total (G := restr G T) lam (mem_insert_self w (A ∪ B)) hxw hZ
        have her : (insert w (A ∪ B)).erase w = A ∪ B := erase_insert hwAB
        have hdel : delN (restr G T) (insert w (A ∪ B)) w = A ∪ B := by
          unfold delN
          rw [her]
          ext z
          rw [mem_filter]
          simp only [restr, and_iff_left_iff_imp]
          intro _ h; exact hwT h.2.1
        rw [hdel, her] at htot
        linarith
  have hunion : T.erase u ∪ (univ.erase u \ T.erase u) = univ.erase u :=
    union_sdiff_of_subset (fun z hz => mem_erase.2 ⟨(mem_erase.1 hz).1, mem_univ z⟩)
  rw [← hunion]
  refine hisol (T.erase u) (univ.erase u \ T.erase u) (mem_erase.2 ⟨hux.symm, hxT⟩) fun w hw => ?_
  obtain ⟨hw1, hw2⟩ := mem_sdiff.1 hw
  intro hwT
  exact hw2 (mem_erase.2 ⟨(mem_erase.1 hw1).1, hwT⟩)

/-- `IsChain G.Adj` on vertices in `T` is `IsChain (restr G T).Adj`. -/
private lemma isChain_restr_of_mem {T : Finset V} :
    ∀ {l : List V}, l.IsChain G.Adj → (∀ v ∈ l, v ∈ T) → l.IsChain (restr G T).Adj
  | [], _, _ => List.isChain_nil
  | [_], _, _ => List.isChain_singleton _
  | a :: b :: t, hch, hmem => by
    rw [List.isChain_cons_cons] at hch ⊢
    refine ⟨⟨hch.1, hmem a List.mem_cons_self, hmem b (List.mem_cons_of_mem _ List.mem_cons_self)⟩,
      isChain_restr_of_mem hch.2 (fun v hv => hmem v (List.mem_cons_of_mem _ hv))⟩

/-- Split a list at its first element satisfying `P`. -/
private lemma exists_first_mem {α : Type*} (P : α → Prop) [DecidablePred P] :
    ∀ L : List α, (∃ a ∈ L, P a) →
      ∃ L₁ z L₂, L = L₁ ++ z :: L₂ ∧ P z ∧ ∀ a ∈ L₁, ¬ P a
  | [], ⟨_, ha, _⟩ => by simp at ha
  | a :: t, h => by
    by_cases ha : P a
    · exact ⟨[], a, t, rfl, ha, by simp⟩
    · have ht : ∃ b ∈ t, P b := by
        obtain ⟨b, hb, hPb⟩ := h
        rcases List.mem_cons.1 hb with rfl | hb'
        · exact absurd hPb ha
        · exact ⟨b, hb', hPb⟩
      obtain ⟨L₁, z, L₂, rfl, hPz, hnone⟩ := exists_first_mem P t ht
      refine ⟨a :: L₁, z, L₂, rfl, hPz, fun b hb => ?_⟩
      rcases List.mem_cons.1 hb with rfl | hb'
      · exact ha
      · exact hnone b hb'

/-- Extending a simple prefix `γ` of length `≥ 2` to length `K + 1` carries weight `≤ wd d γ`. -/
private lemma arm_neutral_pfrom_ext_le {d K : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {x : V} {γ : List V} (hγ : γ ∈ Walks.pfrom G x) (hγ2 : 2 ≤ γ.length) (hγK : γ.length ≤ K + 1) :
    ∑ _l ∈ (Walks.pfrom G x).filter (fun l => γ <+: l ∧ l.length = K + 1), ((d : ℝ)⁻¹) ^ K ≤
      Walks.wd d γ := by
  classical
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hdp1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  set E := (Walks.pfrom G x).filter (fun l => γ <+: l ∧ l.length = K + 1)
  set ER := (Walks.liveSet G x).filter (fun τ => γ.reverse <:+ τ ∧ τ.length = K + 1)
  have hcard : E.card = ER.card := by
    refine Finset.card_nbij' List.reverse List.reverse ?_ ?_ ?_ ?_
    · intro l hl
      simp only [E, ER, mem_coe, mem_filter, Walks.mem_pfrom, Walks.mem_liveSet, Walks.IsLive] at hl ⊢
      exact ⟨⟨by rw [List.getLast?_reverse]; exact hl.1.1, List.nodup_reverse.2 hl.1.2.1,
        List.isChain_reverse.2 (hl.1.2.2.imp fun _ _ h => h.symm)⟩,
        List.reverse_suffix.2 hl.2.1, by simpa using hl.2.2⟩
    · intro τ hτ
      simp only [E, ER, mem_coe, mem_filter, Walks.mem_pfrom, Walks.mem_liveSet, Walks.IsLive] at hτ ⊢
      exact ⟨⟨by rw [List.head?_reverse]; exact hτ.1.1, List.nodup_reverse.2 hτ.1.2.1,
        List.isChain_reverse.2 (hτ.1.2.2.imp fun _ _ h => h.symm)⟩,
        by simpa using List.reverse_prefix.2 hτ.2.1, by simpa using hτ.2.2⟩
    · intro l _; exact List.reverse_reverse l
    · intro τ _; exact List.reverse_reverse τ
  have hγ_live : Walks.IsLive G x γ.reverse := by
    obtain ⟨h1, h2, h3⟩ := Walks.mem_pfrom.1 hγ
    exact ⟨by rwa [List.getLast?_reverse], List.nodup_reverse.2 h2,
      List.isChain_reverse.2 (h3.imp fun _ _ h => h.symm)⟩
  have hkraft := Walks.sum_ext_len_le hd hdeg x (K + 1) γ.reverse hγ_live
  have hK1 : 1 ≤ K := by omega
  have hwt : ∀ τ ∈ ER, Walks.liveWt d τ = ((d : ℝ) + 1)⁻¹ * ((d : ℝ)⁻¹) ^ (K - 1) := by
    intro τ hτ
    have hlen : τ.length = K + 1 := (mem_filter.1 hτ).2.2
    unfold Walks.liveWt
    rw [if_neg (by omega), hlen, show K + 1 - 2 = K - 1 by omega]
  have hER_eq : ∑ τ ∈ ER, Walks.liveWt d τ =
      (ER.card : ℝ) * (((d : ℝ) + 1)⁻¹ * ((d : ℝ)⁻¹) ^ (K - 1)) := by
    rw [sum_congr rfl hwt, sum_const, nsmul_eq_mul]
  have hγ_wt : Walks.liveWt d γ.reverse = ((d : ℝ) + 1)⁻¹ * ((d : ℝ)⁻¹) ^ (γ.length - 2) := by
    unfold Walks.liveWt
    rw [List.length_reverse, if_neg (by omega)]
  rw [hER_eq, hγ_wt] at hkraft
  have hmul := mul_le_mul_of_nonneg_right hkraft (show (0 : ℝ) ≤ ((d : ℝ) + 1) * (d : ℝ)⁻¹ by positivity)
  have hpowK : ((d : ℝ)⁻¹) ^ (K - 1) * (d : ℝ)⁻¹ = ((d : ℝ)⁻¹) ^ K := by
    rw [← pow_succ, Nat.sub_add_cancel hK1]
  have hpowγ : ((d : ℝ)⁻¹) ^ (γ.length - 2) * (d : ℝ)⁻¹ = ((d : ℝ)⁻¹) ^ (γ.length - 1) := by
    rw [← pow_succ, show γ.length - 2 + 1 = γ.length - 1 by omega]
  have hinv1 : ((d : ℝ) + 1)⁻¹ * ((d : ℝ) + 1) = 1 := inv_mul_cancel₀ hdp1.ne'
  have hlhs : (ER.card : ℝ) * (((d : ℝ) + 1)⁻¹ * ((d : ℝ)⁻¹) ^ (K - 1)) *
      (((d : ℝ) + 1) * (d : ℝ)⁻¹) = (ER.card : ℝ) * ((d : ℝ)⁻¹) ^ K := by
    calc _ = (ER.card : ℝ) * (((d : ℝ) + 1)⁻¹ * ((d : ℝ) + 1)) *
            (((d : ℝ)⁻¹) ^ (K - 1) * (d : ℝ)⁻¹) := by ring
      _ = _ := by rw [hinv1, hpowK, mul_one]
  have hrhs : ((d : ℝ) + 1)⁻¹ * ((d : ℝ)⁻¹) ^ (γ.length - 2) *
      (((d : ℝ) + 1) * (d : ℝ)⁻¹) = Walks.wd d γ := by
    unfold Walks.wd
    calc _ = (((d : ℝ) + 1)⁻¹ * ((d : ℝ) + 1)) * (((d : ℝ)⁻¹) ^ (γ.length - 2) * (d : ℝ)⁻¹) := by
          ring
      _ = _ := by rw [hinv1, hpowγ, one_mul]
  rw [hlhs, hrhs] at hmul
  rw [sum_const, nsmul_eq_mul, hcard]
  exact hmul

/-- First-hit decomposition comparing `bPlus (restr G T) d (rootsOf G T)` to `bPlus G d ∅`. -/
private lemma arm_neutral_bPlus_restr_le {d K : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {T : Finset V} {i u x : V} (hxT : x ∈ T) (hxO : x ∉ rootsOf G T) :
    SCCutsPre.bPlus (restr G T) d (rootsOf G T) u x K ≤
      SCCutsPre.bPlus G d ∅ u x K + Walks.greenFn (restr G T) d x i +
        ∑ y ∈ (rootsOf G T).erase i, SCGreen.greenLe (restr G T) d K x y := by
  classical
  set H := restr G T
  set O := rootsOf G T
  set AG := (Walks.pfrom G x).filter (fun l => l.length = K + 1 ∧ u ∉ l ∧ ∀ v ∈ l.tail, v ∉ (∅ : Finset V))
  set AH := (Walks.pfrom H x).filter (fun l => l.length = K + 1 ∧ u ∉ l ∧ ∀ v ∈ l.tail, v ∉ O)
  have hsub : AH ⊆ AG := by
    intro l hl
    simp only [AH, AG, mem_filter, Walks.mem_pfrom] at hl ⊢
    exact ⟨⟨hl.1.1, hl.1.2.1, hl.1.2.2.imp fun _ _ h => h.1⟩, hl.2.1, hl.2.2.1, fun _ _ => notMem_empty _⟩
  have hdiff : SCCutsPre.bPlus H d O u x K - SCCutsPre.bPlus G d ∅ u x K =
      ∑ _l ∈ AG \ AH, ((d : ℝ)⁻¹) ^ K := by
    unfold SCCutsPre.bPlus
    have hsplit : ∑ _l ∈ AG, ((d : ℝ)⁻¹) ^ K =
        ∑ _l ∈ AH, ((d : ℝ)⁻¹) ^ K + ∑ _l ∈ AG \ AH, ((d : ℝ)⁻¹) ^ K := by
      rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset hsub]
    linarith
  set Hit := (Walks.pfrom H x).filter
    (fun γ => 2 ≤ γ.length ∧ γ.length ≤ K + 1 ∧ γ.getLastD x ∈ O ∧ ∀ v ∈ γ.dropLast, v ∉ O)
  have hcover : AG \ AH ⊆
      Hit.biUnion (fun γ => (Walks.pfrom G x).filter (fun l => γ <+: l ∧ l.length = K + 1)) := by
    intro l hl
    obtain ⟨hlG, hlH⟩ := mem_sdiff.1 hl
    simp only [AG, mem_filter, Walks.mem_pfrom] at hlG
    obtain ⟨⟨hlhead, hlnd, hlch⟩, hllen, hlu, -⟩ := hlG
    have hex : ∃ v ∈ l, v ∈ O ∨ v ∉ T := by
      by_contra hno
      push Not at hno
      apply hlH
      simp only [AH, mem_filter, Walks.mem_pfrom]
      exact ⟨⟨hlhead, hlnd, isChain_restr_of_mem hlch (fun v hv => (hno v hv).2)⟩,
        hllen, hlu, fun v hv => (hno v (List.mem_of_mem_tail hv)).1⟩
    obtain ⟨L₁, z, L₂, hl_eq, hz_bad, hL₁⟩ := exists_first_mem (fun v => v ∈ O ∨ v ∉ T) l hex
    have hL₁_ne : L₁ ≠ [] := by
      rintro rfl
      rw [List.nil_append] at hl_eq
      rw [hl_eq] at hlhead
      simp only [List.head?_cons, Option.some.injEq] at hlhead
      subst hlhead
      rcases hz_bad with h | h
      · exact hxO h
      · exact h hxT
    have hzT : z ∈ T := by
      by_contra hzT
      set w := L₁.getLast hL₁_ne
      have hwL₁ : w ∈ L₁ := List.getLast_mem hL₁_ne
      have hw_good := hL₁ w hwL₁
      push Not at hw_good
      have hadj : G.Adj w z := by
        rw [hl_eq] at hlch
        exact (List.isChain_append.1 hlch).2.2 w (by rw [List.getLast?_eq_some_getLast hL₁_ne]; rfl)
          z (by simp)
      exact hw_good.1 (mem_rootsOf.2 ⟨hw_good.2, z, hzT, hadj⟩)
    have hzO : z ∈ O := by rcases hz_bad with h | h; exact h; exact absurd hzT h
    set γ := L₁ ++ [z]
    have hγ_pre : γ <+: l := ⟨L₂, by simp [γ, hl_eq]⟩
    have hγ_memT : ∀ v ∈ γ, v ∈ T := by
      intro v hv
      simp only [γ, List.mem_append, List.mem_singleton] at hv
      rcases hv with hv | rfl
      · have := hL₁ v hv; push Not at this; exact this.2
      · exact hzT
    have hγ_pfrom : γ ∈ Walks.pfrom H x := by
      refine Walks.mem_pfrom.2 ⟨?_, ?_, ?_⟩
      · have h1 := hlhead
        rw [hl_eq, List.head?_append_of_ne_nil _ hL₁_ne] at h1
        rw [List.head?_append_of_ne_nil _ hL₁_ne]; exact h1
      · rw [hl_eq] at hlnd
        have : L₁ ++ z :: L₂ = γ ++ L₂ := by simp [γ]
        rw [this] at hlnd
        exact (List.nodup_append.1 hlnd).1
      · rw [hl_eq] at hlch
        have : L₁ ++ z :: L₂ = γ ++ L₂ := by simp [γ]
        rw [this] at hlch
        exact isChain_restr_of_mem (List.isChain_append.1 hlch).1 hγ_memT
    have hγ_hit : γ ∈ Hit := by
      simp only [Hit, mem_filter]
      refine ⟨hγ_pfrom, ?_, ?_, ?_, ?_⟩
      · have : 1 ≤ L₁.length := List.length_pos_iff.2 hL₁_ne
        simp only [γ, List.length_append, List.length_singleton]; omega
      · exact hγ_pre.length_le.trans hllen.le
      · simp [γ, hzO]
      · intro v hv
        have hdl : γ.dropLast = L₁ := by simp [γ]
        rw [hdl] at hv
        have := hL₁ v hv; push Not at this; exact this.1
    refine mem_biUnion.2 ⟨γ, hγ_hit, mem_filter.2 ⟨Walks.mem_pfrom.2 ⟨hlhead, hlnd, hlch⟩, hγ_pre, hllen⟩⟩
  have hsum1 : ∑ _l ∈ AG \ AH, ((d : ℝ)⁻¹) ^ K ≤ ∑ γ ∈ Hit, Walks.wd d γ := by
    calc ∑ _l ∈ AG \ AH, ((d : ℝ)⁻¹) ^ K
        ≤ ∑ _l ∈ Hit.biUnion (fun γ => (Walks.pfrom G x).filter (fun l => γ <+: l ∧ l.length = K + 1)),
            ((d : ℝ)⁻¹) ^ K :=
          sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ => by positivity
      _ ≤ ∑ γ ∈ Hit, ∑ _l ∈ (Walks.pfrom G x).filter (fun l => γ <+: l ∧ l.length = K + 1),
            ((d : ℝ)⁻¹) ^ K :=
          Walks.sum_biUnion_le_of_nonneg _ _ _ fun _ => by positivity
      _ ≤ ∑ γ ∈ Hit, Walks.wd d γ := by
          refine sum_le_sum fun γ hγ => ?_
          simp only [Hit, mem_filter, Walks.mem_pfrom] at hγ
          have hγG : γ ∈ Walks.pfrom G x :=
            Walks.mem_pfrom.2 ⟨hγ.1.1, hγ.1.2.1, hγ.1.2.2.imp fun _ _ h => h.1⟩
          exact arm_neutral_pfrom_ext_le hd hdeg hγG hγ.2.1 hγ.2.2.1
  have hsum2 : ∑ γ ∈ Hit, Walks.wd d γ ≤ ∑ y ∈ O, SCGreen.greenLe H d K x y := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := O) (g := fun γ => γ.getLastD x)
      (fun γ hγ => (mem_filter.1 hγ).2.2.2.1)]
    refine sum_le_sum fun y _ => ?_
    rw [SCGreen.greenLe_eq_gw]
    unfold Walks.gw
    refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => Walks.wd_nonneg d _
    intro γ hγ
    simp only [Hit, mem_filter] at hγ ⊢
    refine ⟨?_, by omega⟩
    rw [Walks.pl_eq_filter]
    exact mem_filter.2 ⟨hγ.1.1, hγ.2⟩
  have hsum3 : ∑ y ∈ O, SCGreen.greenLe H d K x y ≤
      Walks.greenFn H d x i + ∑ y ∈ O.erase i, SCGreen.greenLe H d K x y := by
    by_cases hiO : i ∈ O
    · rw [← Finset.add_sum_erase O (fun y => SCGreen.greenLe H d K x y) hiO]
      gcongr
      exact SCGreen.greenLe_le_greenFn H d K x i
    · rw [erase_eq_of_notMem hiO]
      linarith [Walks.greenFn_nonneg H d x i]
  linarith

end geom

/-! ## §4. Index separation and distance-shell counting -/

/-- Strictly increasing `pos` on `< N` satisfies `n₂ - n₁ ≤ pos n₂ - pos n₁`. -/
private lemma arm_neutral_pos_sub {N : ℕ} {pos : ℕ → ℕ}
    (hinc : ∀ n, n + 1 < N → pos n < pos (n + 1)) :
    ∀ {n₁ n₂ : ℕ}, n₁ ≤ n₂ → n₂ < N → n₂ - n₁ ≤ pos n₂ - pos n₁ := by
  intro n₁ n₂ h12 h2N
  induction h12 with
  | refl => simp
  | @step m hm ih =>
    have hlt := hinc m h2N
    have ihm := ih (by omega)
    by_cases hEq : n₁ = m
    · subst hEq
      simp only [Nat.succ_eq_add_one] at *
      omega
    · simp only [Nat.succ_eq_add_one] at *
      omega

/-- At most `2h + 1` listed pivots lie at `G`-distance `h < armR C₁ S / 2` from `i`. -/
private lemma arm_neutral_card_dist_eq_le {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {pass : V → Prop} {R : ℕ} {p : List V}
    (hreg : ArmRegular G pass R p) {L : PresList V} {pos : ℕ → ℕ}
    (hpos : ∀ n < L.N, pos n < p.length ∧ p[pos n]? = some (L.x n))
    (hinc : ∀ n, n + 1 < L.N → pos n < pos (n + 1)) {i : V} {h : ℕ} (hh : h < R / 2) :
    ((range L.N).filter (fun n => G.edist (L.x n) i = (h : ℕ∞))).card ≤ 2 * h + 1 := by
  set B := (range L.N).filter (fun n => G.edist (L.x n) i = (h : ℕ∞))
  by_cases hne : B.Nonempty
  · set n₀ := B.min' hne
    have hn₀_mem : n₀ ∈ B := B.min'_mem hne
    have hn₀_lt : n₀ < L.N := mem_range.1 (mem_filter.1 hn₀_mem).1
    have hn₀_ed : G.edist (L.x n₀) i = (h : ℕ∞) := (mem_filter.1 hn₀_mem).2
    have hsub : B ⊆ Finset.Icc n₀ (n₀ + 2 * h) := by
      intro n hn
      have hn_lt : n < L.N := mem_range.1 (mem_filter.1 hn).1
      have hn_ed : G.edist (L.x n) i = (h : ℕ∞) := (mem_filter.1 hn).2
      have hle : n₀ ≤ n := B.min'_le n hn
      rw [Finset.mem_Icc]
      refine ⟨hle, ?_⟩
      by_cases heq : n₀ = n
      · omega
      · have hlt : n₀ < n := lt_of_le_of_ne hle heq
        have hed : G.edist (L.x n₀) (L.x n) ≤ ((2 * h : ℕ) : ℕ∞) := by
          calc G.edist (L.x n₀) (L.x n)
              ≤ G.edist (L.x n₀) i + G.edist i (L.x n) := G.edist_triangle
            _ = (h : ℕ∞) + (h : ℕ∞) := by rw [G.edist_comm (u := i), hn₀_ed, hn_ed]
            _ = ((2 * h : ℕ) : ℕ∞) := by push_cast; ring
        obtain ⟨q, hqlen⟩ := SimpleGraph.exists_walk_of_edist_ne_top
          (ne_top_of_le_ne_top (ENat.natCast_ne_top (2 * h)) hed)
        have hq2h : q.length ≤ 2 * h := by exact_mod_cast (hqlen.symm ▸ hed)
        have hp₀ := hpos n₀ hn₀_lt
        have hp₁ := hpos n hn_lt
        have he₀ : L.x n₀ = p[pos n₀]'(hp₀.1) := by
          have := hp₀.2; rw [List.getElem?_eq_getElem hp₀.1, Option.some.injEq] at this
          exact this.symm
        have he₁ : L.x n = p[pos n]'(hp₁.1) := by
          have := hp₁.2; rw [List.getElem?_eq_getElem hp₁.1, Option.some.injEq] at this
          exact this.symm
        have hpos_sub := arm_neutral_pos_sub hinc hle hn_lt
        have hpos_lt : pos n₀ < pos n := by omega
        have hmin := hreg.2.2 (pos n₀) (pos n) hp₀.1 hp₁.1 hpos_lt (q.copy he₀ he₁)
        simp only [SimpleGraph.Walk.length_copy] at hmin
        omega
    calc B.card ≤ (Finset.Icc n₀ (n₀ + 2 * h)).card := Finset.card_le_card hsub
      _ = 2 * h + 1 := by rw [Nat.card_Icc]; omega
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne, card_empty]
    omega

end aux

/-! ## §5. Main theorem -/

set_option maxRecDepth 2400 in
set_option maxHeartbeats 600000 in
/-- **[ARM-NEUTRAL]** (`paper/parts/pathpairs.tex:62-91`, `SCClkSibMajNodes.lean:62`). -/
theorem arm_neutral_proof {d : ℕ} (hd : 2 ≤ d) (H_far : ArmFarStmt d) : ArmNeutralStmt d := by
  obtain ⟨h₀, hp4⟩ := SCCutsPre.N.p4_ball_proof hd 1 zero_le_one
  obtain ⟨Cp6, hCp6, hp6⟩ := SCCutsPre.N.p6_orig_proof hd
  obtain ⟨Cp7, hCp7, hp7⟩ := SCCutsPre.N.p7_proof hd
  obtain ⟨C₁_far, hfar⟩ := H_far 2
  set r : ℝ := (Real.sqrt (d : ℝ))⁻¹ with hr_def
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd_ge2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hsd_gt1 : (1 : ℝ) < Real.sqrt (d : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]; linarith
  have hr0 : 0 ≤ r := inv_nonneg.2 (Real.sqrt_nonneg _)
  have hr1 : r < 1 := inv_lt_one_of_one_lt₀ hsd_gt1
  set C₀ : ℝ := Cp7 * (1 + Real.sqrt (Cp6 + 3) + (1 + r) / (1 - r) ^ 2) with hC₀_def
  have hC₀_nn : 0 ≤ C₀ := by
    have : 0 < (1 - r) ^ 2 := sq_pos_of_pos (by linarith)
    positivity
  refine ⟨C₀, hC₀_nn, max C₁_far 3200, fun C₁ hC₁ => ?_⟩
  obtain ⟨D_far, hfarD⟩ := hfar C₁ ((le_max_left _ _).trans hC₁)
  set M_ball := max (h₀ * (Nat.log 2 d + 1)) (16000 + 8010 * (Nat.log 2 d + 1)) with hM_ball_def
  refine ⟨max D_far (max 4 M_ball), fun D hD => ?_⟩
  obtain ⟨D'_far, hfarD'⟩ := hfarD D ((le_max_left _ _).trans hD)
  refine ⟨max D'_far (max 2 (M_ball + 1)), fun D' hD' => ?_⟩
  intro V _ _ G _ hdeg T b hadm hbpos i S hS p hplen hpT hpch hreg L pos hpos hinc hstep hseg
  classical
  have hC₁_3200 : 3200 ≤ C₁ := (le_max_right _ _).trans hC₁
  have hD_4 : 4 ≤ D := (le_max_left _ _).trans ((le_max_right _ _).trans hD)
  have hD_M : M_ball ≤ D := (le_max_right _ _).trans ((le_max_right _ _).trans hD)
  have hD'_2 : 2 ≤ D' := (le_max_left _ _).trans ((le_max_right _ _).trans hD')
  have hD'_M1 : M_ball + 1 ≤ D' := (le_max_right _ _).trans ((le_max_right _ _).trans hD')
  have hD'_M : M_ball ≤ D' := by omega
  have hfarS := hfarD' D' ((le_max_left _ _).trans hD') S hS V G hdeg
  set H := restr G T
  set O := rootsOf G T
  set ρ := 8 * presR0 d S
  set h_ball := max h₀ (5 * (ρ + 2))
  have hρ_le_l : ρ + 1 ≤ h_ball / 5 := by
    have : 5 * (ρ + 2) ≤ h_ball := le_max_right _ _
    omega
  have hdh_nat : d ^ h_ball ≤ S ^ M_ball := arm_neutral_pow_bound hd h₀ S hS
  have hρ_le_h : ρ ≤ h_ball := le_trans (by omega : ρ ≤ 5 * (ρ + 2)) (le_max_right _ _)
  have hρ_le_SD : ρ ≤ S ^ D := by
    have h1 : ρ < 2 ^ ρ := Nat.lt_two_pow_self
    have h2 : 2 ^ ρ ≤ d ^ ρ := Nat.pow_le_pow_left hd ρ
    have h3 : d ^ ρ ≤ d ^ h_ball := Nat.pow_le_pow_right (by omega) hρ_le_h
    have h4 : S ^ M_ball ≤ S ^ D := Nat.pow_le_pow_right (by omega) hD_M
    omega
  have hstrict_ρ : d ^ ρ < S ^ D' := by
    have h1 : d ^ ρ ≤ S ^ M_ball := (Nat.pow_le_pow_right (by omega) hρ_le_h).trans hdh_nat
    have h2 : S ^ M_ball < S ^ D' := by
      have hSp : 0 < S ^ M_ball := Nat.pow_pos (by omega)
      calc S ^ M_ball < S ^ M_ball * S := lt_mul_of_one_lt_right hSp (by omega)
        _ = S ^ (M_ball + 1) := (pow_succ S M_ball).symm
        _ ≤ S ^ D' := Nat.pow_le_pow_right (by omega) hD'_M1
    exact h1.trans_lt h2
  -- Basic facts about listed vertices
  have hLN_le : L.N ≤ S := by
    rcases Nat.eq_zero_or_pos L.N with h0 | hposN
    · omega
    · have hsub := arm_neutral_pos_sub hinc (Nat.zero_le (L.N - 1)) (by omega)
      have hlt := (hpos (L.N - 1) (by omega)).1
      omega
  have hx_mem_p : ∀ n < L.N, L.x n ∈ p := fun n hn =>
    List.mem_of_getElem? (hpos n hn).2.1
  have hx_mem_T : ∀ n < L.N, L.x n ∈ T := fun n hn => hpT _ (hx_mem_p n hn)
  have hx_pass : ∀ n < L.N, armPass G T d i S D D' (L.x n) := fun n hn =>
    hreg.2.1 _ (hx_mem_p n hn)
  have hx_fb : ∀ n < L.N, SCCutsPre.FullBall G d (L.x n) (h_ball / 5) := fun n hn =>
    arm_neutral_fullBall_of_bFail hd hS hdeg hp4 hD_M hD'_M (hx_pass n hn).1
  have hx_inj : ∀ n₁ < L.N, ∀ n₂ < L.N, L.x n₁ = L.x n₂ → n₁ = n₂ := by
    intro n₁ h₁ n₂ h₂ heq
    have hget1 := (hpos n₁ h₁).2.1
    have hget2 := (hpos n₂ h₂).2.1
    have hpos_eq : pos n₁ = pos n₂ :=
      (List.getElem?_inj (hpos n₁ h₁).1 hreg.1).1 (by rw [hget1, hget2, heq])
    rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
    · have := arm_neutral_pos_sub hinc hlt.le h₂; omega
    · rfl
    · have := arm_neutral_pos_sub hinc hgt.le h₁; omega
  have hρ_le_R : ρ ≤ armR C₁ S := arm_neutral_eight_presR0_le_armR hd hC₁_3200 hS
  -- 1. `PrescGeom d G T S L`
  have hGeom : PrescGeom d G T S L := by
    refine ⟨hS, hLN_le, hx_mem_T, hx_inj,
      fun n hn => arm_neutral_ballTree_of_fullBall (hx_fb n hn) hρ_le_l, ?_⟩
    intro n₁ h₁ n₂ h₂
    by_cases heq : n₁ = n₂
    · subst heq; simp
    · suffices hsymm : ∀ a b, a < b → b < L.N →
          ((min (b - a) ρ : ℕ) : ℕ∞) ≤ H.edist (L.x a) (L.x b) by
        rcases lt_or_gt_of_ne heq with hlt | hgt
        · simpa [show n₁ - n₂ + (n₂ - n₁) = n₂ - n₁ by omega] using hsymm n₁ n₂ hlt h₂
        · rw [H.edist_comm]
          simpa [show n₁ - n₂ + (n₂ - n₁) = n₁ - n₂ by omega] using hsymm n₂ n₁ hgt h₁
      intro a b hab hbN
      have haN : a < L.N := lt_trans hab hbN
      by_cases htop : H.edist (L.x a) (L.x b) = ⊤
      · rw [htop]; exact le_top
      · obtain ⟨q, hqlen⟩ := SimpleGraph.exists_walk_of_edist_ne_top htop
        rw [← hqlen]
        have hpa := hpos a haN
        have hpb := hpos b hbN
        have hea : L.x a = p[pos a]'(hpa.1) := by
          have := hpa.2.1; rw [List.getElem?_eq_getElem hpa.1, Option.some.injEq] at this
          exact this.symm
        have heb : L.x b = p[pos b]'(hpb.1) := by
          have := hpb.2.1; rw [List.getElem?_eq_getElem hpb.1, Option.some.injEq] at this
          exact this.symm
        have hpsub := arm_neutral_pos_sub hinc hab.le hbN
        have hplt : pos a < pos b := by omega
        have hmin := hreg.2.2 (pos a) (pos b) hpa.1 hpb.1 hplt
          ((q.mapLe (restr_le G T)).copy hea heb)
        simp only [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_mapLe] at hmin
        exact_mod_cast (show min (b - a) ρ ≤ q.length by omega)
  -- 2. `PrescDefect d G T b S 1 L {i}`
  have hDef : PrescDefect d G T b S 1 L {i} := by
    refine ⟨by simp, fun n hn => by simp [(hpos n hn).2.2], fun n hn y hyd hyi => ?_⟩
    have hyne : y ≠ i := by simpa using hyi
    have hyT : y ∈ T := arm_neutral_edist_mem_T (hx_mem_T n hn)
      (ne_top_of_le_ne_top (ENat.natCast_ne_top ρ) hyd)
    have hyO : y ∉ O :=
      arm_neutral_not_root_of_nat (ρ := ρ) hd (hx_pass n hn) hyd hyne hρ_le_SD hstrict_ρ
    have hGdist : G.edist (L.x n) y ≤ (ρ : ℕ∞) :=
      (SimpleGraph.edist_anti (restr_le G T)).trans hyd
    refine ⟨?_, hadm.2 y hyT hyO⟩
    rw [arm_neutral_restr_deg_eq hyT hyO]
    exact arm_neutral_deg_of_fullBall (hx_fb n hn) hρ_le_l hGdist
  -- 3. `PrescNeutral d G T b C₀ L`
  have hNeut : PrescNeutral d G T b C₀ L := by
    set R := armR C₁ S
    set R' := R / 2
    have hR_ge : 3200 ≤ R := by
      exact hC₁_3200.trans (Nat.le_mul_of_pos_right C₁ (Nat.succ_pos (Nat.log 2 S)))
    have hR'_2 : R' + 2 ≤ R := by omega
    have hS2_le_dR' : (S : ℝ) ^ 2 ≤ (d : ℝ) ^ R' := by
      exact_mod_cast arm_neutral_sq_le_pow_half_armR hd (by omega : 6 ≤ C₁) hS
    set lam : V → ℝ := fun v => if v ∈ T then b v else lamc d
    have hlam01 : ∀ v, 0 ≤ lam v ∧ lam v ≤ lamc d := fun v => by
      dsimp only [lam]
      split_ifs
      · exact hadm.1 v
      · exact ⟨(lamc_pos hd).le, le_rfl⟩
    have hlamO : ∀ v, v ∉ O → lam v = lamc d := fun v hvO => by
      dsimp only [lam]
      split_ifs with hvT
      · exact hadm.2 v hvT hvO
      · rfl
    have hdegH : ∀ v, H.degree v ≤ d + 1 := fun v =>
      (SimpleGraph.degree_le_of_le (restr_le G T)).trans (hdeg v)
    set J := S ^ D - 5
    have hS2_4 : 4 ≤ S ^ 2 := Nat.pow_le_pow_left hS 2
    have hSD_ge : S ^ 2 + 5 ≤ S ^ D := by
      have h1 : S ^ 4 ≤ S ^ D := Nat.pow_le_pow_right (by omega) hD_4
      have h2 : S ^ 2 + 5 ≤ S ^ 4 := by
        calc S ^ 2 + 5 ≤ S ^ 2 * 4 := by omega
          _ ≤ S ^ 2 * S ^ 2 := Nat.mul_le_mul_left _ hS2_4
          _ = S ^ 4 := by ring
      exact h2.trans h1
    have hJ1 : 1 ≤ J := by omega
    have hJS2 : (S : ℝ) ^ 2 ≤ (J : ℝ) := by exact_mod_cast (show S ^ 2 ≤ J by omega)
    have hSpos : (0 : ℝ) < S := by exact_mod_cast (by omega : 0 < S)
    have hSinv_J : 1 / Real.sqrt (J : ℝ) ≤ (S : ℝ)⁻¹ := by
      have hsS : (S : ℝ) ≤ Real.sqrt (J : ℝ) := by
        rw [← Real.sqrt_sq hSpos.le]; exact Real.sqrt_le_sqrt hJS2
      rw [one_div]
      exact inv_anti₀ hSpos hsS
    have hSinv_D' : ((S : ℝ) ^ D')⁻¹ ≤ ((S : ℝ) ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ S)) hD'_2)
    have hJ4_SD : J + 4 ≤ S ^ D := by omega
    have hJ5_2SD : J + 4 + 1 ≤ 2 * S ^ D := by omega
    -- Pointwise bound at each pivot `n < L.N`
    have hpt : ∀ n ∈ range L.N, |presOcc0 G T b L n - 1 / (d : ℝ)| ≤
        Cp7 * ((1 + Real.sqrt (Cp6 + 3)) * (S : ℝ)⁻¹ +
          if G.edist (L.x n) i < (R' : ℕ∞) then r ^ (G.dist (L.x n) i) else 0) := by
      intro n hn_mem
      have hn : n < L.N := mem_range.1 hn_mem
      set x := L.x n
      have hxT : x ∈ T := hx_mem_T n hn
      have hxi : x ≠ i := (hpos n hn).2.2
      have hxp : armPass G T d i S D D' x := hx_pass n hn
      have hxO : x ∉ O :=
        arm_neutral_not_root_of_nat (ρ := ρ) hd hxp (by simp) hxi hρ_le_SD hstrict_ρ
      have hlamx : lam x = lamc d := hlamO x hxO
      obtain ⟨u, hu_eq, hux_adj⟩ : ∃ u, L.u n = some u ∧ H.Adj u x := by
        have hsn := hseg.2 n hn
        cases hst : L.start n
        · exact ⟨L.x (n - 1), (hsn.2.1 hst).2.1, (hsn.2.1 hst).2.2⟩
        · exact hsn.2.2 hst
      have hocc_eq : presOcc0 G T b L n = SCClock.hcOcc H lam (univ.erase u) x := by
        unfold presOcc0
        rw [hu_eq]
        exact arm_neutral_occf_restr_eq_hcOcc (fun v => (hadm.1 v).1) (fun v => (hlam01 v).1)
          (fun v hv => by simp [lam, hv]) hxT (H.ne_of_adj hux_adj)
      have hp7_app := hp7 V H hdegH lam O hlam01 hlamO u x J hux_adj hlamx hJ1
      rw [hocc_eq, one_div]
      -- Bound `bPlus H d O u x (J + 4)`
      have hbPlus_le : SCCutsPre.bPlus H d O u x (J + 4) ≤
          (Cp6 + 1) * ((S : ℝ) ^ 2)⁻¹ + Walks.greenFn G d x i := by
        have h1 := arm_neutral_bPlus_restr_le (by omega) hdeg (i := i) (u := u) (K := J + 4) hxT hxO
        have h2 : SCCutsPre.bPlus G d ∅ u x (J + 4) ≤ Cp6 * ((S : ℝ) ^ 2)⁻¹ := by
          have ha := hp6 V G hdeg u x (J + 4) hux_adj.1
          have hb := Walks.failProb_mono (G := G) (by omega) hdeg x hJ5_2SD
          have hc : Walks.failProb G d (2 * S ^ D) x = bFail G d (2 * S ^ D) x :=
            (Walks.sum_disp_len d x (2 * S ^ D)).symm
          have hfail_le : Walks.failProb G d (J + 4 + 1) x ≤ ((S : ℝ) ^ 2)⁻¹ :=
            (hb.trans (hc.symm ▸ hxp.1)).trans hSinv_D'
          exact ha.trans (mul_le_mul_of_nonneg_left hfail_le hCp6)
        have h3 : ∑ y ∈ O.erase i, SCGreen.greenLe H d (J + 4) x y ≤ ((S : ℝ) ^ 2)⁻¹ := by
          have hmono : ∑ y ∈ O.erase i, SCGreen.greenLe H d (J + 4) x y ≤
              ∑ y ∈ O.erase i, SCGreen.greenLe H d (S ^ D) x y :=
            sum_le_sum fun y _ => SCGreen.greenLe_mono H d hJ4_SD x y
          exact (hmono.trans hxp.2).trans hSinv_D'
        have h4 : Walks.greenFn H d x i ≤ Walks.greenFn G d x i :=
          SCGreen.greenFn_mono_graph (restr_le G T) x i
        linarith
      -- Bound `Walks.greenFn G d x i` using `H_far 2`
      have hfar_x := hfarS x hxp.1
      have hsqrt_le : Real.sqrt (SCCutsPre.bPlus H d O u x (J + 4)) ≤
          Real.sqrt (Cp6 + 3) * (S : ℝ)⁻¹ +
            if G.edist x i < (R' : ℕ∞) then r ^ (G.dist x i) else 0 := by
        have hSinv_eq : Real.sqrt ((Cp6 + 3) * ((S : ℝ) ^ 2)⁻¹) =
            Real.sqrt (Cp6 + 3) * (S : ℝ)⁻¹ := by
          rw [Real.sqrt_mul (by linarith), Real.sqrt_inv, Real.sqrt_sq hSpos.le]
        by_cases hnear : G.edist x i < (R' : ℕ∞)
        · rw [if_pos hnear]
          have hreach : G.Reachable x i :=
            SimpleGraph.reachable_of_edist_ne_top (ne_top_of_lt hnear)
          obtain ⟨π₀, hπ_path, hπlen⟩ := hreach.exists_path_of_dist
          let πp : G.Path x i := ⟨π₀, hπ_path⟩
          have hπlt : πp.1.length < R' := by
            have hcoe : (πp.1.length : ℕ∞) = G.edist x i := hπlen.symm ▸ hreach.coe_dist_eq_edist
            exact_mod_cast (hcoe.symm ▸ hnear)
          have hG_le : Walks.greenFn G d x i ≤ ((d : ℝ)⁻¹) ^ (G.dist x i) + ((S : ℝ) ^ 2)⁻¹ := by
            have := hfar_x.2 i πp (by omega)
            change Walks.greenFn G d x i - ((d : ℝ)⁻¹) ^ π₀.length ≤ ((S : ℝ) ^ 2)⁻¹ at this
            rw [hπlen] at this
            linarith
          have hb_le : SCCutsPre.bPlus H d O u x (J + 4) ≤
              (Cp6 + 3) * ((S : ℝ) ^ 2)⁻¹ + ((d : ℝ)⁻¹) ^ (G.dist x i) := by
            have hS2_nn : (0 : ℝ) ≤ ((S : ℝ) ^ 2)⁻¹ := by positivity
            linarith
          have hsqrt_pow : Real.sqrt (((d : ℝ)⁻¹) ^ (G.dist x i)) = r ^ (G.dist x i) := by
            rw [sqrt_pow_eq (by positivity), Real.sqrt_inv, hr_def]
          calc Real.sqrt (SCCutsPre.bPlus H d O u x (J + 4))
              ≤ Real.sqrt ((Cp6 + 3) * ((S : ℝ) ^ 2)⁻¹ + ((d : ℝ)⁻¹) ^ (G.dist x i)) :=
                Real.sqrt_le_sqrt hb_le
            _ ≤ Real.sqrt ((Cp6 + 3) * ((S : ℝ) ^ 2)⁻¹) +
                  Real.sqrt (((d : ℝ)⁻¹) ^ (G.dist x i)) :=
                sqrt_add_le_add (by positivity) (by positivity)
            _ = Real.sqrt (Cp6 + 3) * (S : ℝ)⁻¹ + r ^ (G.dist x i) := by
                rw [hSinv_eq, hsqrt_pow]
        · rw [if_neg hnear, add_zero]
          have hG_le : Walks.greenFn G d x i ≤ 2 * ((S : ℝ) ^ 2)⁻¹ := by
            by_cases hveryfar : ((R - 2 : ℕ) : ℕ∞) ≤ G.edist x i
            · have h1 := hfar_x.1 i (fun q => by
                have hq := SimpleGraph.edist_le q
                exact_mod_cast (hveryfar.trans hq))
              have hS2_nn : (0 : ℝ) ≤ ((S : ℝ) ^ 2)⁻¹ := by positivity
              linarith
            · push Not at hveryfar
              have hreach : G.Reachable x i :=
                SimpleGraph.reachable_of_edist_ne_top (ne_top_of_lt hveryfar)
              obtain ⟨π₀, hπ_path, hπlen⟩ := hreach.exists_path_of_dist
              let πp : G.Path x i := ⟨π₀, hπ_path⟩
              have hcoe : (πp.1.length : ℕ∞) = G.edist x i := hπlen.symm ▸ hreach.coe_dist_eq_edist
              have hπ_lt : πp.1.length < R - 2 := by exact_mod_cast (hcoe.symm ▸ hveryfar)
              have hπ_ge : R' ≤ πp.1.length := by
                push Not at hnear
                exact_mod_cast (hcoe ▸ hnear)
              have h1 := hfar_x.2 i πp (by omega)
              have hpow : ((d : ℝ)⁻¹) ^ πp.1.length ≤ ((S : ℝ) ^ 2)⁻¹ := by
                have hle1 : ((d : ℝ)⁻¹) ^ πp.1.length ≤ ((d : ℝ)⁻¹) ^ R' :=
                  pow_le_pow_of_le_one (by positivity)
                    (inv_le_one_of_one_le₀ (by linarith)) hπ_ge
                have hle2 : ((d : ℝ)⁻¹) ^ R' ≤ ((S : ℝ) ^ 2)⁻¹ := by
                  rw [inv_pow]
                  exact inv_anti₀ (by positivity) hS2_le_dR'
                exact hle1.trans hle2
              linarith
          have hb_le : SCCutsPre.bPlus H d O u x (J + 4) ≤ (Cp6 + 3) * ((S : ℝ) ^ 2)⁻¹ := by
            linarith
          calc Real.sqrt (SCCutsPre.bPlus H d O u x (J + 4))
              ≤ Real.sqrt ((Cp6 + 3) * ((S : ℝ) ^ 2)⁻¹) := Real.sqrt_le_sqrt hb_le
            _ = Real.sqrt (Cp6 + 3) * (S : ℝ)⁻¹ := hSinv_eq
      refine hp7_app.trans (mul_le_mul_of_nonneg_left ?_ hCp7)
      linarith
    -- Sum over `n ∈ range L.N`
    have hsum_near : ∑ n ∈ range L.N,
        (if G.edist (L.x n) i < (R' : ℕ∞) then r ^ (G.dist (L.x n) i) else 0) ≤
        (1 + r) / (1 - r) ^ 2 := by
      rw [← sum_filter]
      set Snear := (range L.N).filter (fun n => G.edist (L.x n) i < (R' : ℕ∞))
      have hmaps : ∀ n ∈ Snear, G.dist (L.x n) i ∈ range R' := by
        intro n hn
        have hlt := (mem_filter.1 hn).2
        have hreach := SimpleGraph.reachable_of_edist_ne_top (ne_top_of_lt hlt)
        rw [mem_range]
        exact_mod_cast (hreach.coe_dist_eq_edist.symm ▸ hlt)
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      calc ∑ h ∈ range R', ∑ n ∈ Snear.filter (fun n => G.dist (L.x n) i = h),
              r ^ (G.dist (L.x n) i)
          = ∑ h ∈ range R', ((Snear.filter (fun n => G.dist (L.x n) i = h)).card : ℝ) * r ^ h := by
            refine sum_congr rfl fun h _ => ?_
            rw [sum_congr rfl (fun n hn => by rw [(mem_filter.1 hn).2]), sum_const, nsmul_eq_mul]
        _ ≤ ∑ h ∈ range R', ((2 * h + 1 : ℕ) : ℝ) * r ^ h := by
            refine sum_le_sum fun h hh => mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr0 h)
            have hsub : Snear.filter (fun n => G.dist (L.x n) i = h) ⊆
                (range L.N).filter (fun n => G.edist (L.x n) i = (h : ℕ∞)) := by
              intro n hn
              obtain ⟨hnS, hdh⟩ := mem_filter.1 hn
              obtain ⟨hnR, hlt⟩ := mem_filter.1 hnS
              have hreach := SimpleGraph.reachable_of_edist_ne_top (ne_top_of_lt hlt)
              exact mem_filter.2 ⟨hnR, by rw [← hreach.coe_dist_eq_edist, hdh]⟩
            have hcard := (Finset.card_le_card hsub).trans
              (arm_neutral_card_dist_eq_le hreg (fun n hn => ⟨(hpos n hn).1, (hpos n hn).2.1⟩)
                hinc (mem_range.1 hh))
            exact_mod_cast hcard
        _ ≤ (1 + r) / (1 - r) ^ 2 := arm_neutral_sum_odd_geom hr0 hr1 R'
    have hsum_const : ∑ _n ∈ range L.N, (1 + Real.sqrt (Cp6 + 3)) * (S : ℝ)⁻¹ ≤
        1 + Real.sqrt (Cp6 + 3) := by
      rw [sum_const, card_range, nsmul_eq_mul]
      have hLS : (L.N : ℝ) * (S : ℝ)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one hSpos]
        exact_mod_cast hLN_le
      calc (L.N : ℝ) * ((1 + Real.sqrt (Cp6 + 3)) * (S : ℝ)⁻¹)
          = (1 + Real.sqrt (Cp6 + 3)) * ((L.N : ℝ) * (S : ℝ)⁻¹) := by ring
        _ ≤ (1 + Real.sqrt (Cp6 + 3)) * 1 :=
            mul_le_mul_of_nonneg_left hLS (by positivity)
        _ = 1 + Real.sqrt (Cp6 + 3) := mul_one _
    unfold PrescNeutral
    calc ∑ n ∈ range L.N, |presOcc0 G T b L n - 1 / (d : ℝ)|
        ≤ ∑ n ∈ range L.N, Cp7 * ((1 + Real.sqrt (Cp6 + 3)) * (S : ℝ)⁻¹ +
            if G.edist (L.x n) i < (R' : ℕ∞) then r ^ (G.dist (L.x n) i) else 0) :=
          sum_le_sum hpt
      _ = Cp7 * (∑ _n ∈ range L.N, (1 + Real.sqrt (Cp6 + 3)) * (S : ℝ)⁻¹ +
            ∑ n ∈ range L.N, if G.edist (L.x n) i < (R' : ℕ∞) then r ^ (G.dist (L.x n) i) else 0) := by
          rw [← mul_sum, sum_add_distrib]
      _ ≤ Cp7 * ((1 + Real.sqrt (Cp6 + 3)) + (1 + r) / (1 - r) ^ 2) :=
          mul_le_mul_of_nonneg_left (add_le_add hsum_const hsum_near) hCp7
      _ = C₀ := by rw [hC₀_def]
  exact ⟨hGeom, hseg, hDef, hNeut⟩

end N
end SM
end SCClkSib
end CritFPTAS
