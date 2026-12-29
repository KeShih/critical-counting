import CritFPTAS.CA1V2_P16_alt_agyR2_Z4Mat_Chain

/-!
# CA-1 v2, P16 (`altAgyR2`). Branch-`.d` override `nablaQ` and all-case `z4DO_K` / `z4DO_Delta`

Completes the route-level `nablaQ` bounds on ALL of `dom L₀`:

1. **Override `tf` first & mixed differences along a regular chain `a` (`OverrideTF`)**:
   - `tf_none_eq_ov_of_not_prefix`, `tvO_self_eq`,
   - `tf_none_sub_ov_internal_le`,
   - `nablaQ_tf_none_sub_ov_internal_le` (via `fullV_mixed_diff_ball` + `z4f_flip_diff_le_of_rate`
     from `k = m0` down to `0`, using the exact `¬ (a <+: γ)` base-case cancellation).
2. **Override block & route `nablaQ` (`OverrideBlkAndRoute`)**:
   - `nablaQ_bA_none_sub_ov_le` (via `blkA_mixed_diff_ball`),
   - `nablaQ_bC_none_sub_ov_le` (via `QuadBound` + `poisC_sub`),
   - `k3C_none_sub_ov_le_of_rate` (unconditional first diff when `¬ (a <+: z)`),
   - `nablaQ_k3C_none_sub_ov_le_of_rate` (full route mixed second difference).
3. **All-case `z4DO_K` and `z4DO_Delta` `nablaQ` (`AllCaseZ4DO`)**:
   - `nablaQ_z4K_le_of_rate`, `nablaQ_z4KOrig_le_of_rate`, `nablaQ_z4DO_K_le_of_rate`,
   - `nablaQ_z4Delta_le_of_rate`, `nablaQ_z4DeltaOrig_le_of_rate`, `nablaQ_z4DO_Delta_le_of_rate`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.altAgyR2

open Finset AH ReadoutAsm CA2 SC.Phi SC.Phi.K4 SC.Proj SCShort
open Probe2Layout Probe2Layout.PTree

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

/-! ## 1. Override `tf` first-difference and mixed second-difference along a regular chain `a` -/

section OverrideTF

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
local notation "L₀" => (plan hd Q ε h)
local notation "s₀" => (D0.small hd ε)
local notation "Lblk" => (D0.len d (D0.small hd ε))
local notation "bblk" => (ConcreteCA1.L.bblkT d (D0.small hd ε))
local notation "Bbuf" => (D0.buffer d (D0.small hd ε))
local notation "Blast" => (D0.last d (D0.small hd ε))
local notation "dec" => (D8.decay L₀)

/-- `tf T σ none u = tf T σ (some (a, pa)) u` whenever `u` and `a` are incomparable prefixes. -/
lemma tf_none_eq_ov_of_not_prefix {n : ℕ} (T : PTree n) (σ : Pos n → Bool) (a u : Pos n) (pa : ℝ)
    (h1 : ¬ (u <+: a)) (h2 : ¬ (a <+: u)) :
    tf T σ none u = tf T σ (some (a, pa)) u := by
  have hcut_sub : ∀ (t : PTree n) (u p : Pos n),
      ¬ (u <+: p) → ¬ (p <+: u) → (cutAt t p).sub u = t.sub u ∧ ∀ δ, u ++ δ ≠ p := by
    intro t; induction t with
    | leaf =>
      intro u p hu1 hu2
      refine ⟨?_, fun δ he => hu1 ⟨δ, he⟩⟩
      cases p with
      | nil => exact (hu2 List.nil_prefix).elim
      | cons _ _ => rfl
    | node c ih =>
      intro u p hu1 hu2
      cases p with
      | nil => exact (hu2 List.nil_prefix).elim
      | cons j p' =>
        cases u with
        | nil => exact (hu1 List.nil_prefix).elim
        | cons i u' =>
          by_cases hij : i = j
          · subst hij
            simp only [cutAt, PTree.sub, ↓reduceIte]
            have h1' : ¬ (u' <+: p') := fun h' => hu1 (by simpa using h')
            have h2' : ¬ (p' <+: u') := fun h' => hu2 (by simpa using h')
            obtain ⟨hs', hd'⟩ := ih i u' p' h1' h2'
            exact ⟨hs', fun δ he => hd' δ (by simpa using he)⟩
          · simp only [cutAt, PTree.sub, if_neg hij]
            exact ⟨trivial, fun δ he => hij (by simpa using congrArg List.head? he)⟩
  obtain ⟨hsub_eq, hne_desc⟩ := hcut_sub T u a h1 h2
  simp only [tf, tv, tvO]
  unfold Bridge.occ
  rw [hsub_eq]
  cases T.sub u with
  | none => rfl
  | some su =>
    have hval_congr : ∀ (t' : PTree n) (f₁ f₂ : Pos n → ℝ),
        (∀ δ ∈ leaves t', f₁ δ = f₂ δ) → Bridge.val t' f₁ = Bridge.val t' f₂ := by
      intro t'; induction t' with
      | leaf => intro f₁ f₂ hf; exact hf [] (by simp [leaves])
      | node c ih =>
        intro f₁ f₂ hf
        have hch : ∀ i : Fin (n + 1),
            Bridge.val (c i) (fun δ => f₁ (i :: δ)) = Bridge.val (c i) (fun δ => f₂ (i :: δ)) :=
          fun i => ih i _ _ fun δ hδ => hf (i :: δ) (by
            simp only [leaves, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
            exact ⟨i, δ, hδ, rfl⟩)
        simp only [Bridge.val, hch]
    exact hval_congr su _ _ fun δ _ => by dsimp only; rw [if_neg (hne_desc δ)]

private lemma sub_isSome_of_le_mn {n : ℕ} : ∀ (s : Pos n) (t : PTree n),
    s.length ≤ t.mn → ∃ st, t.sub s = some st
  | [], .leaf, _ => ⟨.leaf, rfl⟩
  | [], .node c, _ => ⟨.node c, rfl⟩
  | _ :: _, .leaf, hle => by simp [PTree.mn] at hle
  | i :: s', .node c, hle => by
      have hmin : (Finset.univ : Finset (Fin (n + 1))).inf' Finset.univ_nonempty (fun j => (c j).mn) ≤ (c i).mn :=
        Finset.inf'_le (f := fun j => (c j).mn) (Finset.mem_univ i)
      simp only [List.length_cons, PTree.mn] at hle
      exact sub_isSome_of_le_mn s' (c i) (by omega)

private lemma promAt_sub_isSome_of_mn_ge_two {n : ℕ} :
    ∀ (u : Pos n) (T : PTree n) (st : Pos n → Bool),
      (∃ s0, T.sub u = some s0) →
      (∀ k < u.length, ∀ s', T.sub (u.take k) = some s' → 2 ≤ s'.mn) →
      ∃ su, (promAt T st).sub u = some su
  | [], T, st, _, _ => by cases promAt T st <;> exact ⟨_, rfl⟩
  | i :: u', .leaf, _, ⟨s0, hs0⟩, _ => by simp [PTree.sub] at hs0
  | i :: u', .node c, st, ⟨s0, hs0⟩, hmn => by
      have hmn0 : 2 ≤ (PTree.node c).mn := hmn 0 (by simp) (.node c) rfl
      have hno_leaf : ¬ ∃ j : Fin (n + 1), isLeaf (c j) = true ∧ st [j] = true := by
        rintro ⟨j, hj, _⟩
        have hmin : (Finset.univ : Finset (Fin (n + 1))).inf' Finset.univ_nonempty (fun l => (c l).mn) ≤ (c j).mn :=
          Finset.inf'_le (f := fun l => (c l).mn) (Finset.mem_univ j)
        simp only [PTree.mn] at hmn0
        cases hcj : c j with
        | leaf => rw [hcj] at hmin; simp [PTree.mn] at hmin; omega
        | node _ => rw [hcj] at hj; simp [isLeaf] at hj
      unfold promAt; rw [if_neg hno_leaf]
      refine promAt_sub_isSome_of_mn_ge_two u' (c i) (fun δ => st (i :: δ)) ⟨s0, hs0⟩ ?_
      intro k hk s' hs'
      exact hmn (k + 1) (by simp; omega) s' hs'

private lemma cutAt_sub_self {n : ℕ} : ∀ (u : Pos n) (T : PTree n),
    (∃ su, T.sub u = some su) → (cutAt T u).sub u = some .leaf
  | [], .leaf, _ => rfl
  | [], .node _, _ => rfl
  | _ :: _, .leaf, ⟨_, hs⟩ => by simp [PTree.sub] at hs
  | i :: u', .node c, ⟨su, hs⟩ => by
      simp only [cutAt, PTree.sub, ↓reduceIte]
      exact cutAt_sub_self u' (c i) ⟨su, hs⟩

/-- Along an `m0`-block regular chain `a` (`1 ≤ m0`) of `T0`, `tf (promAt T0 st') σ (some (a, pN)) a = pN`
for EVERY `st'`. -/
lemma tvO_self_eq {T0 : PTree (d - 1)} (st' σ : Pos (d - 1) → Bool)
    {a : Pos (d - 1)} {m0 : ℕ} (hm0 : 1 ≤ m0) (hal : a.length = m0 * Lblk)
    (hreg0 : ∀ k < m0, isRegOf Lblk bblk T0 (fun _ => false) (a.take (k * Lblk)) = true) :
    tf (promAt T0 st') σ (some (a, pN (d - 1))) a = pN (d - 1) := by
  have hL1 : 1 ≤ Lblk := le_trans (by decide : 1 ≤ 8) (le_max_left 8 _)
  have hb2 : 2 ≤ bblk := (ConcreteCA1.L.blocks_pos d s₀).2
  set v := a.take ((m0 - 1) * Lblk)
  set s := a.drop ((m0 - 1) * Lblk)
  have hvs : v ++ s = a := List.take_append_drop _ _
  have hsl : s.length = Lblk := by
    rw [List.length_drop, hal]
    have : (m0 - 1) * Lblk + Lblk = m0 * Lblk := by
      calc (m0 - 1) * Lblk + Lblk = (m0 - 1 + 1) * Lblk := by ring
        _ = m0 * Lblk := by rw [Nat.sub_add_cancel hm0]
    omega
  have hv_reg : v ∈ regRootsT0 Lblk bblk T0 := isRegOf_mem_regRootsT0 (hreg0 (m0 - 1) (by omega))
  obtain ⟨sv, hsv, hmnsv⟩ := (regRootsT0_sub hL1 hv_reg).2
  have ha_sub : ∃ sa, T0.sub a = some sa := by
    obtain ⟨sa, hsa⟩ := sub_isSome_of_le_mn s sv (by omega)
    exact ⟨sa, by rw [← hvs, sub_append v s hsv]; exact hsa⟩
  have hmn : ∀ k < a.length, ∀ s', T0.sub (a.take k) = some s' → 2 ≤ s'.mn := by
    rw [← hvs]; exact mn_ge_two_strict_prefixes hL1 hb2 hv_reg s hsl.le
  have hprom_sub := promAt_sub_isSome_of_mn_ge_two a T0 st' ha_sub hmn
  have hcut := cutAt_sub_self a (promAt T0 st') hprom_sub
  simp only [tf, tvO, Bridge.occ, hcut, Bridge.val, List.append_nil, ↓reduceIte]

/-- Constant for `z4f_flip_diff_le_of_rate`: `CflipF = (10 * s₀ / d) * d^(4 * (Lblk + bblk + 2))`. -/
def CflipF : ℝ := (10 * s₀ / (d : ℝ)) * (d : ℝ) ^ (4 * (Lblk + bblk + 2))

/-- Constant for override mixed second difference of `tf` along `a`: `CmixDF = 120 * CflipF * d`. -/
def CmixDF : ℝ := 120 * CflipF hd ε * (d : ℝ)

include h in
lemma CflipF_nonneg : 0 ≤ CflipF hd ε := by
  unfold CflipF
  have hs0 := (D0.small_pos hd h).le
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  exact mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hs0) hd_nn) (pow_nonneg hd_nn _)

include h in
lemma CmixDF_nonneg : 0 ≤ CmixDF hd ε := by
  unfold CmixDF
  exact mul_nonneg (mul_nonneg (by norm_num) (CflipF_nonneg hd ε h)) (Nat.cast_nonneg d)

/-- Block-internal and block-root first difference for `tf none - tf ov` along a regular chain `a`. -/
lemma tf_none_sub_ov_internal_le {lam : ℝ} (hlam0 : 0 < lam) (hlam_le : lam ≤ dec)
    (h150 : 150 * s₀ ≤ lam * Real.log d)
    (T0 : PTree (d - 1)) (st σ : Pos (d - 1) → Bool)
    {a : Pos (d - 1)} {m0 : ℕ} (hm0 : 1 ≤ m0) (hal : a.length = m0 * Lblk)
    (hreg0 : ∀ k < m0, isRegOf Lblk bblk T0 (fun _ => false) (a.take (k * Lblk)) = true) :
    let ov : Option (Pos (d - 1) × ℝ) := some (a, pN (d - 1))
    let T := promAt T0 st
    (∀ k ≤ m0,
      |tf T σ none (a.take (k * Lblk)) - tf T σ ov (a.take (k * Lblk))| ≤
        dpow (d - 1) ((1 - lam / 2) * ((a.length - k * Lblk : ℕ) : ℝ))) ∧
    (∀ k < m0, ∀ (l : ℕ) (p : Pos (d - 1)), p.length + l = Lblk →
      let v := a.take (k * Lblk)
      (¬ (v ++ p <+: a) →
        fullV (𝕜 := ℂ) l (fun δ => (tf T σ none (v ++ p ++ δ) : ℂ)) =
          fullV (𝕜 := ℂ) l (fun δ => (tf T σ ov (v ++ p ++ δ) : ℂ))) ∧
      (v ++ p <+: a →
        ‖fullV (𝕜 := ℂ) l (fun δ => (tf T σ none (v ++ p ++ δ) : ℂ)) -
            fullV (𝕜 := ℂ) l (fun δ => (tf T σ ov (v ++ p ++ δ) : ℂ))‖ ≤
          dpow (d - 1) ((1 - lam / 2) * ((a.length - (v ++ p).length : ℕ) : ℝ)))) := by
  classical
  dsimp only
  set ov : Option (Pos (d - 1) × ℝ) := some (a, pN (d - 1))
  set T := promAt T0 st
  have hcast : d - 1 + 1 = d := by omega
  have hcastR : ((d - 1 + 1 : ℕ) : ℝ) = (d : ℝ) := by exact_mod_cast hcast
  have hd' : 2 ≤ d - 1 + 1 := by omega
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hL8 : 8 ≤ Lblk := le_max_left 8 _
  have hL1 : 1 ≤ Lblk := by omega
  have hb2 : 2 ≤ bblk := (ConcreteCA1.L.blocks_pos d s₀).2
  have hs0_pos : 0 < s₀ := D0.small_pos hd h
  have hlog : 0 < Real.log d := ConcreteCA1.L.log_pos_of_two_le hd
  have h5s : 5 * s₀ ≤ 1 / 100 := five_small_le hd ε
  have h4le5 : ∀ z : ℂ, InBall (d - 1) (4 * s₀) z → InBall (d - 1) (5 * s₀) z := fun z hz => by
    unfold InBall at hz ⊢; exact hz.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
  -- Single-step contraction `exp(30 * s₀) / d ≤ d^(-(1 - lam/2))`:
  have hstep1 : Real.exp (6 * (5 * s₀)) / (d : ℝ) ≤ (d : ℝ) ^ (-(1 - lam / 2)) := by
    have hstep := step_contraction_le_of_rate hd ε h h150
    have hpow_lam : (d : ℝ) ^ (-lam) = Real.exp (-(lam * Real.log d)) := by
      rw [Real.rpow_def_of_pos hd0]; congr 1; ring
    have hexp_30 : Real.exp (30 * s₀) ≤ Real.exp (lam * Real.log d / 2) := by
      have hmul : Real.exp (30 * s₀ - lam * Real.log d) ≤ Real.exp (-(4 * lam * Real.log d) / 5) := by
        rw [Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg, ← hpow_lam]
        simpa [neg_mul] using hstep
      have hlin := Real.exp_le_exp.mp hmul
      exact Real.exp_le_exp.mpr (by linarith [mul_pos hlam0 hlog])
    rw [show (6 : ℝ) * (5 * s₀) = 30 * s₀ by ring, Real.rpow_def_of_pos hd0]
    have hd_eq : (d : ℝ) = Real.exp (Real.log d) := (Real.exp_log hd0).symm
    rw [div_eq_mul_inv, show (d : ℝ)⁻¹ = Real.exp (-Real.log d) by rw [Real.exp_neg, ← hd_eq],
      ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [Real.exp_le_exp.mp hexp_30])
  have hstep_pow : ∀ r : ℕ, (Real.exp (6 * (5 * s₀)) / (d : ℝ)) ^ r ≤
      dpow (d - 1) ((1 - lam / 2) * (r : ℝ)) := fun r => by
    calc (Real.exp (6 * (5 * s₀)) / (d : ℝ)) ^ r
        ≤ ((d : ℝ) ^ (-(1 - lam / 2))) ^ r := pow_le_pow_left₀ (by positivity) hstep1 r
      _ = dpow (d - 1) ((1 - lam / 2) * (r : ℝ)) := by
          unfold dpow; rw [hcastR, ← Real.rpow_natCast, ← Real.rpow_mul hd0.le]; congr 1; ring
  -- Zero-stopping setup for `shell_sandB` and `z4f_ball_and_linear_le_of_rate`:
  have hS_zero : stopSet Lblk bblk T0 (fun _ => 0) (fun _ => 1) = ∅ := by
    ext p; simp only [stopSet, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro _ _ h10; linarith
  have hf_zero : stoppedFn Lblk bblk T0 (fun _ => 0) (fun _ => 1) = fun _ => false := by
    funext p; simp [stoppedFn, hS_zero]
  have hs_zero : ∀ u, isRegOf Lblk bblk T0 (stoppedFn Lblk bblk T0 (fun _ => 0) (fun _ => 1)) u = true →
      P8.energy dec (stopSet Lblk bblk T0 (fun _ => 0) (fun _ => 1)) u ≤ 2 := fun u _ => by
    rw [hS_zero]; simp [P8.energy]
  have hw0 : (0 : ℂ) ∈ dom L₀ := by
    refine (P8.dom_tube hd Q ε h).2 ⟨0, le_rfl, zero_le_one, ?_⟩
    simp only [Complex.ofReal_zero, sub_self, norm_zero]
    exact (D0.tube_pos hd ε h).le
  have hov_z : OvOK Lblk bblk T0 (stoppedFn Lblk bblk T0 (fun _ => 0) (fun _ => 1)) ov := by
    intro a' pa' heq
    simp only [ov, Option.some.injEq, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    refine ⟨rfl, ⟨m0, hm0, hal, fun k' hk' => ?_⟩⟩
    rw [hf_zero]; exact hreg0 k' hk'
  have hov_none : OvOK Lblk bblk T0 (stoppedFn Lblk bblk T0 (fun _ => 0) (fun _ => 1)) none :=
    fun _ _ he => by cases he
  have hact_k : ∀ k < m0, P8.Active ov (a.take (k * Lblk)) := fun k hk a' pa' heq hpre => by
    simp only [ov, Option.some.injEq, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    have hv_len : (a.take (k * Lblk)).length = k * Lblk := by
      rw [List.length_take, hal, min_eq_left (Nat.mul_le_mul_right Lblk hk.le)]
    have hle := hpre.length_le; rw [hal, hv_len] at hle
    have : k * Lblk < m0 * Lblk := Nat.mul_lt_mul_of_pos_right hk (by omega)
    omega
  have hnot_pre : ∀ k < m0, ∀ s : Pos (d - 1), s.length = Lblk →
      a.take (k * Lblk) ++ s ≠ a.take ((k + 1) * Lblk) →
      tf T σ none (a.take (k * Lblk) ++ s) = tf T σ ov (a.take (k * Lblk) ++ s) := by
    intro k hk s hs hne
    have hv_len : (a.take (k * Lblk)).length = k * Lblk := by
      rw [List.length_take, hal, min_eq_left (Nat.mul_le_mul_right Lblk hk.le)]
    have hlen_u : (a.take (k * Lblk) ++ s).length = (k + 1) * Lblk := by
      rw [List.length_append, hv_len, hs]; ring
    have h1 : ¬ (a.take (k * Lblk) ++ s <+: a) := fun hpre => by
      apply hne; have e := List.prefix_iff_eq_take.mp hpre; rw [hlen_u] at e; exact e
    have h2 : ¬ (a <+: a.take (k * Lblk) ++ s) := fun hpre => by
      have hle := hpre.length_le; rw [hal, hlen_u] at hle
      have hkm : (k + 1) * Lblk ≤ m0 * Lblk := Nat.mul_le_mul_right Lblk hk
      have e := List.prefix_iff_eq_take.mp hpre
      rw [show a.length = (a.take (k * Lblk) ++ s).length by omega, List.take_length] at e
      exact h1 (e ▸ List.prefix_refl _)
    exact tf_none_eq_ov_of_not_prefix T σ a _ _ h1 h2
  -- Helper: inside block `k < m0`, `fullV l` difference at `(l, p)` with `p.length + l = Lblk`:
  have hblk_step : ∀ k < m0, ∀ (l : ℕ) (p : Pos (d - 1)), p.length + l = Lblk →
      let v := a.take (k * Lblk)
      (¬ (v ++ p <+: a) →
        fullV (𝕜 := ℂ) l (fun δ => (tf T σ none (v ++ p ++ δ) : ℂ)) =
          fullV (𝕜 := ℂ) l (fun δ => (tf T σ ov (v ++ p ++ δ) : ℂ))) ∧
      (v ++ p <+: a →
        ‖fullV (𝕜 := ℂ) l (fun δ => (tf T σ none (v ++ p ++ δ) : ℂ)) -
            fullV (𝕜 := ℂ) l (fun δ => (tf T σ ov (v ++ p ++ δ) : ℂ))‖ ≤
          dpow (d - 1) ((1 - lam / 2) * (l : ℝ)) *
            |tf T σ none (a.take ((k + 1) * Lblk)) - tf T σ ov (a.take ((k + 1) * Lblk))|) := by
    intro k hk l p hpl
    dsimp only
    set v := a.take (k * Lblk)
    have hv_len : v.length = k * Lblk := by
      rw [List.length_take, hal, min_eq_left (Nat.mul_le_mul_right Lblk hk.le)]
    have hv_reg_z : isRegOf Lblk bblk T0 (stoppedFn Lblk bblk T0 (fun _ => 0) (fun _ => 1)) v = true := by
      rw [hf_zero]; exact hreg0 k hk
    constructor
    · intro hnp
      refine fullV_congr_len l _ _ fun δ hδ => ?_
      rw [List.append_assoc]; congr 1
      refine hnot_pre k hk (p ++ δ) (by rw [List.length_append, hδ]; omega) fun he => hnp ?_
      have hpre1 : v ++ p <+: v ++ (p ++ δ) := by
        rw [← List.append_assoc]; exact List.prefix_append _ _
      exact hpre1.trans (he ▸ List.take_prefix _ _)
    · intro hvp_pre
      have hbl_none := (z4f_ball_and_linear_le_of_rate hd Q ε h hlam0 hlam_le h150
        T0 (fun _ => 0) (fun _ => 1) st σ none hs_zero hov_none hw0 v hv_reg_z (fun _ _ he => by cases he)).2.2
      have hbl_ov := (z4f_ball_and_linear_le_of_rate hd Q ε h hlam0 hlam_le h150
        T0 (fun _ => 0) (fun _ => 1) st σ ov hs_zero hov_z hw0 v hv_reg_z (hact_k k hk)).2.2
      have hlip := fullV_lip_ball hd' (by linarith : 0 ≤ 5 * s₀) h5s l
        (fun δ => (tf T σ none (v ++ p ++ δ) : ℂ)) (fun δ => (tf T σ ov (v ++ p ++ δ) : ℂ))
        (fun k' q hq => by
          have h1 := hbl_none k' (p ++ q) (by rw [List.length_append]; omega)
          have h2 := hbl_ov k' (p ++ q) (by rw [List.length_append]; omega)
          exact ⟨by simpa [List.append_assoc] using h4le5 _ h1.2.1,
            by simpa [List.append_assoc] using h4le5 _ h2.2.1⟩)
      rw [hcastR] at hlip
      set δ₀ : Pos (d - 1) := (a.take ((k + 1) * Lblk)).drop (k * Lblk + p.length)
      have hδ₀_len : δ₀.length = l := by
        have hle : (k + 1) * Lblk ≤ m0 * Lblk := Nat.mul_le_mul_right Lblk hk
        rw [List.length_drop, List.length_take, hal, min_eq_left hle,
          show (k + 1) * Lblk = k * Lblk + Lblk by ring]
        omega
      have hδ₀_mem : δ₀ ∈ leaves (PTree.full l : PTree (d - 1)) := (SC.Proj.mem_leaves_full l δ₀).mpr hδ₀_len
      have hvp_eq : v ++ p = a.take (k * Lblk + p.length) := by
        have e := List.prefix_iff_eq_take.mp hvp_pre
        rw [List.length_append, hv_len] at e; exact e
      have hvpδ₀ : v ++ p ++ δ₀ = a.take ((k + 1) * Lblk) := by
        have h1 : a.take (k * Lblk + p.length) = (a.take ((k + 1) * Lblk)).take (k * Lblk + p.length) := by
          rw [List.take_take, min_eq_left (by rw [show (k + 1) * Lblk = k * Lblk + Lblk by ring]; omega)]
        rw [hvp_eq, h1, List.take_append_drop]
      have hsum_eq : ∑ δ ∈ leaves (PTree.full l : PTree (d - 1)),
          ‖(tf T σ none (v ++ p ++ δ) : ℂ) - (tf T σ ov (v ++ p ++ δ) : ℂ)‖ =
          |tf T σ none (a.take ((k + 1) * Lblk)) - tf T σ ov (a.take ((k + 1) * Lblk))| := by
        rw [Finset.sum_eq_single_of_mem δ₀ hδ₀_mem]
        · rw [hvpδ₀, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        · intro δ hδ hne
          have hδl : δ.length = l := (SC.Proj.mem_leaves_full l δ).mp hδ
          rw [List.append_assoc]
          rw [hnot_pre k hk (p ++ δ) (by rw [List.length_append, hδl]; omega) (fun he => by
            apply hne
            have h2 : v ++ p ++ δ = v ++ p ++ δ₀ := by rw [List.append_assoc, he, ← hvpδ₀]
            exact List.append_cancel_left h2), sub_self, norm_zero]
      rw [hsum_eq] at hlip
      exact hlip.trans (mul_le_mul_of_nonneg_right (hstep_pow l) (abs_nonneg _))
  -- Reverse induction for block roots `k = m0 - j`:
  have hroots : ∀ j ≤ m0,
      |tf T σ none (a.take ((m0 - j) * Lblk)) - tf T σ ov (a.take ((m0 - j) * Lblk))| ≤
        dpow (d - 1) ((1 - lam / 2) * ((a.length - (m0 - j) * Lblk : ℕ) : ℝ)) := by
    intro j; induction j with
    | zero =>
      intro _
      simp only [Nat.sub_zero, ← hal, List.take_length, Nat.sub_self, Nat.cast_zero, mul_zero]
      rw [show dpow (d - 1) 0 = 1 by unfold dpow; simp]
      have h1 : 0 ≤ tf T σ none a ∧ tf T σ none a ≤ 1 :=
        Bridge.occ_mem hd' T (σ := sp σ) (fun p => by unfold sp bv; split_ifs <;> norm_num) a
      have h2 : 0 ≤ tf T σ ov a ∧ tf T σ ov a ≤ 1 := by
        rw [tvO_self_eq hd ε st σ hm0 hal hreg0]
        unfold pN; rw [hcastR]; exact ⟨by positivity, (div_le_one hd0).mpr (by exact_mod_cast (show 1 ≤ d by omega))⟩
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    | succ j ih =>
      intro hj
      set k := m0 - (j + 1)
      have hkm : k < m0 := by omega
      have hk1 : k + 1 = m0 - j := by omega
      set v := a.take (k * Lblk)
      have hv_reg_z : isRegOf Lblk bblk T0 (stoppedFn Lblk bblk T0 (fun _ => 0) (fun _ => 1)) v = true := by
        rw [hf_zero]; exact hreg0 k hkm
      have hstep := (hblk_step k hkm Lblk [] (by simp)).2 (by simpa using List.take_prefix (k * Lblk) a)
      simp only [List.append_nil] at hstep
      have hexp_none : (tf T σ none v : ℂ) = fullV (𝕜 := ℂ) Lblk (fun s => (tf T σ none (v ++ s) : ℂ)) := by
        rw [(SC.Proj.k1_ofReal (n := d - 1) Lblk _).1]; congr 1
        exact (shell_sandB hd' hL1 hb2 T0 (fun _ => 0) (fun _ => 1) st σ none
          hov_none v hv_reg_z (fun _ _ he => by cases he) (fun _ _ he => by cases he)).2.1
      have hexp_ov : (tf T σ ov v : ℂ) = fullV (𝕜 := ℂ) Lblk (fun s => (tf T σ ov (v ++ s) : ℂ)) := by
        rw [(SC.Proj.k1_ofReal (n := d - 1) Lblk _).1]; congr 1
        exact (shell_sandB hd' hL1 hb2 T0 (fun _ => 0) (fun _ => 1) st σ ov
          hov_z v hv_reg_z (fun a' pa' he hp => hact_k k hkm a' pa' he hp.1)
          (fun a' pa' he heq => hact_k k hkm a' pa' he (heq ▸ List.prefix_refl _))).2.1
      rw [← hexp_none, ← hexp_ov, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hk1] at hstep
      have hsub_eq : Lblk + (a.length - (m0 - j) * Lblk) = a.length - k * Lblk := by
        rw [hal, ← hk1]
        have hle1 : (k + 1) * Lblk ≤ m0 * Lblk := Nat.mul_le_mul_right Lblk hkm
        have hle2 : (k + 1) * Lblk = k * Lblk + Lblk := by ring
        omega
      calc |tf T σ none v - tf T σ ov v|
          ≤ dpow (d - 1) ((1 - lam / 2) * (Lblk : ℝ)) *
              dpow (d - 1) ((1 - lam / 2) * ((a.length - (m0 - j) * Lblk : ℕ) : ℝ)) :=
            hstep.trans (mul_le_mul_of_nonneg_left (ih (by omega)) (SC.Proj.dpow_nonneg _ _))
        _ = dpow (d - 1) ((1 - lam / 2) * ((a.length - k * Lblk : ℕ) : ℝ)) := by
            rw [← dpow_add_eq, ← hsub_eq]; congr 1; push_cast; ring
  have hroots' : ∀ k ≤ m0,
      |tf T σ none (a.take (k * Lblk)) - tf T σ ov (a.take (k * Lblk))| ≤
        dpow (d - 1) ((1 - lam / 2) * ((a.length - k * Lblk : ℕ) : ℝ)) := fun k hk => by
    have h1 := hroots (m0 - k) (by omega)
    rwa [Nat.sub_sub_self hk] at h1
  refine ⟨hroots', fun k hk l p hpl => ⟨(hblk_step k hk l p hpl).1, fun hvp_pre => ?_⟩⟩
  have h1 := (hblk_step k hk l p hpl).2 hvp_pre
  have h2 := hroots' (k + 1) hk
  have hv_len : (a.take (k * Lblk)).length = k * Lblk := by
    rw [List.length_take, hal, min_eq_left (Nat.mul_le_mul_right Lblk hk.le)]
  have hsum_eq : l + (a.length - (k + 1) * Lblk) = a.length - (a.take (k * Lblk) ++ p).length := by
    rw [List.length_append, hv_len, hal]
    have hle : (k + 1) * Lblk ≤ m0 * Lblk := Nat.mul_le_mul_right Lblk hk
    have he : (k + 1) * Lblk = k * Lblk + Lblk := by ring
    omega
  calc _ ≤ dpow (d - 1) ((1 - lam / 2) * (l : ℝ)) *
        dpow (d - 1) ((1 - lam / 2) * ((a.length - (k + 1) * Lblk : ℕ) : ℝ)) :=
      h1.trans (mul_le_mul_of_nonneg_left h2 (SC.Proj.dpow_nonneg _ _))
    _ = dpow (d - 1) ((1 - lam / 2) * ((a.length - (a.take (k * Lblk) ++ p).length : ℕ) : ℝ)) := by
      rw [← dpow_add_eq, ← hsum_eq]; congr 1; push_cast; ring

/-- **Core mixed second difference for `tf none - tf ov` along a regular chain `a`**,
when `γ ∈ leaves T0` and `¬ (a <+: γ)`. Covers ALL block roots `a.take (k * Lblk)` AND ALL
internal positions `(l, p)` inside each block `k < m0`. -/
theorem nablaQ_tf_none_sub_ov_internal_le {lam : ℝ} (hlam0 : 0 < lam) (hlam_le : lam ≤ dec)
    (h150 : 150 * s₀ ≤ lam * Real.log d)
    (T0 : PTree (d - 1)) (hbal : Balanced 4 T0) (st σ : Pos (d - 1) → Bool)
    {a : Pos (d - 1)} {m0 : ℕ} (hm0 : 1 ≤ m0) (hal : a.length = m0 * Lblk)
    (hreg0 : ∀ k < m0, isRegOf Lblk bblk T0 (fun _ => false) (a.take (k * Lblk)) = true)
    {γ : Pos (d - 1)} (hγ : γ ∈ leaves T0) (hnot_aγ : ¬ (a <+: γ)) :
    let ov : Option (Pos (d - 1) × ℝ) := some (a, pN (d - 1))
    let st₁ := Function.update st γ true
    let st₀ := Function.update st γ false
    ∀ k < m0, ∀ (l : ℕ) (p : Pos (d - 1)), p.length + l = Lblk →
      let v := a.take (k * Lblk)
      (¬ (v ++ p <+: a) ∨ ¬ (v ++ p <+: γ) →
        (fullV (𝕜 := ℂ) l (fun δ => (tf (promAt T0 st₁) σ none (v ++ p ++ δ) : ℂ)) -
          fullV (𝕜 := ℂ) l (fun δ => (tf (promAt T0 st₀) σ none (v ++ p ++ δ) : ℂ))) -
        (fullV (𝕜 := ℂ) l (fun δ => (tf (promAt T0 st₁) σ ov (v ++ p ++ δ) : ℂ)) -
          fullV (𝕜 := ℂ) l (fun δ => (tf (promAt T0 st₀) σ ov (v ++ p ++ δ) : ℂ))) = 0) ∧
      (v ++ p <+: a → v ++ p <+: γ →
        ‖(fullV (𝕜 := ℂ) l (fun δ => (tf (promAt T0 st₁) σ none (v ++ p ++ δ) : ℂ)) -
            fullV (𝕜 := ℂ) l (fun δ => (tf (promAt T0 st₀) σ none (v ++ p ++ δ) : ℂ))) -
          (fullV (𝕜 := ℂ) l (fun δ => (tf (promAt T0 st₁) σ ov (v ++ p ++ δ) : ℂ)) -
            fullV (𝕜 := ℂ) l (fun δ => (tf (promAt T0 st₀) σ ov (v ++ p ++ δ) : ℂ)))‖ ≤
          CmixDF hd ε * dpow (d - 1) ((1 - lam) * (unionLenFrom (v ++ p) [a, γ] : ℝ))) := by
  classical
  dsimp only
  set ov : Option (Pos (d - 1) × ℝ) := some (a, pN (d - 1))
  set st₁ := Function.update st γ true
  set st₀ := Function.update st γ false
  set T₁ := promAt T0 st₁
  set T₀ := promAt T0 st₀
  have hcast : d - 1 + 1 = d := by omega
  have hcastR : ((d - 1 + 1 : ℕ) : ℝ) = (d : ℝ) := by exact_mod_cast hcast
  have hd' : 2 ≤ d - 1 + 1 := by omega
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hL8 : 8 ≤ Lblk := le_max_left 8 _
  have hL1 : 1 ≤ Lblk := by omega
  have hb2 : 2 ≤ bblk := (ConcreteCA1.L.blocks_pos d s₀).2
  have hs0_pos : 0 < s₀ := D0.small_pos hd h
  have hlog : 0 < Real.log d := ConcreteCA1.L.log_pos_of_two_le hd
  have h5s : 5 * s₀ ≤ 1 / 100 := five_small_le hd ε
  have hlam1 : lam ≤ 1 := hlam_le.trans (by
    have hb := beta_le_tiny_log hd ε h
    unfold D8.decay; change D0.beta hd ε / (4 * Real.log d) ≤ 1
    rw [div_le_one (by positivity)]; linarith)
  have h4le5 : ∀ z : ℂ, InBall (d - 1) (4 * s₀) z → InBall (d - 1) (5 * s₀) z := fun z hz => by
    unfold InBall at hz ⊢; exact hz.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
  have hstep1 : Real.exp (6 * (5 * s₀)) / (d : ℝ) ≤ (d : ℝ) ^ (-(1 - lam / 2)) := by
    have hstep := step_contraction_le_of_rate hd ε h h150
    have hpow_lam : (d : ℝ) ^ (-lam) = Real.exp (-(lam * Real.log d)) := by
      rw [Real.rpow_def_of_pos hd0]; congr 1; ring
    have hexp_30 : Real.exp (30 * s₀) ≤ Real.exp (lam * Real.log d / 2) := by
      have hmul : Real.exp (30 * s₀ - lam * Real.log d) ≤ Real.exp (-(4 * lam * Real.log d) / 5) := by
        rw [Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg, ← hpow_lam]
        simpa [neg_mul] using hstep
      exact Real.exp_le_exp.mpr (by linarith [Real.exp_le_exp.mp hmul, mul_pos hlam0 hlog])
    rw [show (6 : ℝ) * (5 * s₀) = 30 * s₀ by ring, Real.rpow_def_of_pos hd0]
    have hd_eq : (d : ℝ) = Real.exp (Real.log d) := (Real.exp_log hd0).symm
    rw [div_eq_mul_inv, show (d : ℝ)⁻¹ = Real.exp (-Real.log d) by rw [Real.exp_neg, ← hd_eq], ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [Real.exp_le_exp.mp hexp_30])
  have hstep_pow : ∀ r : ℕ, (Real.exp (6 * (5 * s₀)) / (d : ℝ)) ^ r ≤
      dpow (d - 1) ((1 - lam) * (r : ℝ)) := fun r => by
    calc (Real.exp (6 * (5 * s₀)) / (d : ℝ)) ^ r
        ≤ ((d : ℝ) ^ (-(1 - lam / 2))) ^ r := pow_le_pow_left₀ (by positivity) hstep1 r
      _ = dpow (d - 1) ((1 - lam / 2) * (r : ℝ)) := by
          unfold dpow; rw [hcastR, ← Real.rpow_natCast, ← Real.rpow_mul hd0.le]; congr 1; ring
      _ ≤ dpow (d - 1) ((1 - lam) * (r : ℝ)) := dpow_mono_le hd' (by nlinarith only [hlam0, Nat.cast_nonneg (α := ℝ) r])
  -- Zero-stopping setup for `z4f_flip_diff_le_of_rate` and `z4f_ball_and_linear_le_of_rate`:
  have hS_zero : stopSet Lblk bblk T0 (fun _ => 0) (fun _ => 1) = ∅ := by
    ext p; simp only [stopSet, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro _ _ h10; linarith
  have hf_zero : stoppedFn Lblk bblk T0 (fun _ => 0) (fun _ => 1) = fun _ => false := by
    funext p; simp [stoppedFn, hS_zero]
  have hshort_zero : shortAt bblk T0 (stoppedFn Lblk bblk T0 (fun _ => 0) (fun _ => 1)) = T0 := by
    rw [hf_zero]; exact shortAt_eq_self_of_all_false T0 _ (fun _ => rfl)
  have hs_zero : ∀ u, isRegOf Lblk bblk T0 (stoppedFn Lblk bblk T0 (fun _ => 0) (fun _ => 1)) u = true →
      P8.energy dec (stopSet Lblk bblk T0 (fun _ => 0) (fun _ => 1)) u ≤ 2 := fun u _ => by
    rw [hS_zero]; simp [P8.energy]
  have hw0 : (0 : ℂ) ∈ dom L₀ := by
    refine (P8.dom_tube hd Q ε h).2 ⟨0, le_rfl, zero_le_one, ?_⟩
    simp only [Complex.ofReal_zero, sub_self, norm_zero]
    exact (D0.tube_pos hd ε h).le
  have hov_z : OvOK Lblk bblk T0 (stoppedFn Lblk bblk T0 (fun _ => 0) (fun _ => 1)) ov := by
    intro a' pa' heq
    simp only [ov, Option.some.injEq, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    refine ⟨rfl, ⟨m0, hm0, hal, fun k' hk' => ?_⟩⟩
    rw [hf_zero]; exact hreg0 k' hk'
  have hov_none : OvOK Lblk bblk T0 (stoppedFn Lblk bblk T0 (fun _ => 0) (fun _ => 1)) none :=
    fun _ _ he => by cases he
  have hact_k : ∀ k < m0, P8.Active ov (a.take (k * Lblk)) := fun k hk a' pa' heq hpre => by
    simp only [ov, Option.some.injEq, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    have hv_len : (a.take (k * Lblk)).length = k * Lblk := by
      rw [List.length_take, hal, min_eq_left (Nat.mul_le_mul_right Lblk hk.le)]
    have hle := hpre.length_le; rw [hal, hv_len] at hle
    have : k * Lblk < m0 * Lblk := Nat.mul_lt_mul_of_pos_right hk (by omega)
    omega
  have hov1 := tf_none_sub_ov_internal_le hd Q ε h hlam0 hlam_le h150 T0 st₁ σ hm0 hal hreg0
  have hov0 := tf_none_sub_ov_internal_le hd Q ε h hlam0 hlam_le h150 T0 st₀ σ hm0 hal hreg0
  have hfl_none := z4f_flip_diff_le_of_rate hd Q ε h hlam0 hlam_le h150
    T0 hbal (fun _ => 0) (fun _ => 1) st σ none hs_zero hov_none hw0 (hshort_zero.symm ▸ hγ)
  have hfl_ov := z4f_flip_diff_le_of_rate hd Q ε h hlam0 hlam_le h150
    T0 hbal (fun _ => 0) (fun _ => 1) st σ ov hs_zero hov_z hw0 (hshort_zero.symm ▸ hγ)
  dsimp only at hov1 hov0 hfl_none hfl_ov
  set c := (routeE a ∩ routeE γ).card
  have hc_le_a : c ≤ a.length := inter_card_le_left _ _
  have hc_le_γ : c ≤ γ.length := inter_card_le_right _ _
  have hCf_nn : 0 ≤ CflipF hd ε := CflipF_nonneg hd ε h
  -- Core one-block mixed-diff step for ANY `k < m0` and ANY `(l, p)` with `p.length + l = Lblk`:
  -- bounds the mixed diff at `v ++ p` (when `v ++ p <+: a` and `v ++ p <+: γ`) by
  -- `dpow ((1-lam)*l) * ‖mixed_diff at a.take ((k+1)*Lblk)‖ + 24 * CflipF * d * dpow ((1-lam)*unionLenFrom (v++p) [a,γ]) * ∑_{r ∈ Ico |v++p| (min ((k+1)*Lblk) (c+1))} dpow ((1-lam)*(c-r))`.
  have hstep_mixed : ∀ k < m0, ∀ (l : ℕ) (p : Pos (d - 1)), p.length + l = Lblk →
      let v := a.take (k * Lblk)
      v ++ p <+: a → v ++ p <+: γ →
      ‖(fullV (𝕜 := ℂ) l (fun δ => (tf T₁ σ none (v ++ p ++ δ) : ℂ)) -
          fullV (𝕜 := ℂ) l (fun δ => (tf T₀ σ none (v ++ p ++ δ) : ℂ))) -
        (fullV (𝕜 := ℂ) l (fun δ => (tf T₁ σ ov (v ++ p ++ δ) : ℂ)) -
          fullV (𝕜 := ℂ) l (fun δ => (tf T₀ σ ov (v ++ p ++ δ) : ℂ)))‖ ≤
        dpow (d - 1) ((1 - lam) * (l : ℝ)) *
          ‖((tf T₁ σ none (a.take ((k + 1) * Lblk)) : ℂ) - (tf T₀ σ none (a.take ((k + 1) * Lblk)) : ℂ)) -
            ((tf T₁ σ ov (a.take ((k + 1) * Lblk)) : ℂ) - (tf T₀ σ ov (a.take ((k + 1) * Lblk)) : ℂ))‖ +
        (24 * CflipF hd ε * (d : ℝ)) * dpow (d - 1) ((1 - lam) * (unionLenFrom (v ++ p) [a, γ] : ℝ)) *
          ∑ r ∈ Ico (k * Lblk + p.length) (min ((k + 1) * Lblk) (c + 1)),
            dpow (d - 1) ((1 - lam) * ((c - r : ℕ) : ℝ)) := by
    intro k hk l p hpl
    dsimp only
    intro hvp_a hvp_γ
    set v := a.take (k * Lblk)
    have hv_len : v.length = k * Lblk := by
      rw [List.length_take, hal, min_eq_left (Nat.mul_le_mul_right Lblk hk.le)]
    have hvp_len : (v ++ p).length = k * Lblk + p.length := by rw [List.length_append, hv_len]
    have hv_reg_z : isRegOf Lblk bblk T0 (stoppedFn Lblk bblk T0 (fun _ => 0) (fun _ => 1)) v = true := by
      rw [hf_zero]; exact hreg0 k hk
    set δ₀ : Pos (d - 1) := (a.take ((k + 1) * Lblk)).drop (k * Lblk + p.length)
    have hδ₀_len : δ₀.length = l := by
      have hle : (k + 1) * Lblk ≤ m0 * Lblk := Nat.mul_le_mul_right Lblk hk
      rw [List.length_drop, List.length_take, hal, min_eq_left hle,
        show (k + 1) * Lblk = k * Lblk + Lblk by ring]; omega
    have hvp_eq : v ++ p = a.take (k * Lblk + p.length) := by
      have e := List.prefix_iff_eq_take.mp hvp_a; rw [hvp_len] at e; exact e
    have hvpδ₀ : v ++ p ++ δ₀ = a.take ((k + 1) * Lblk) := by
      have h1 : a.take (k * Lblk + p.length) = (a.take ((k + 1) * Lblk)).take (k * Lblk + p.length) := by
        rw [List.take_take, min_eq_left (by rw [show (k + 1) * Lblk = k * Lblk + Lblk by ring]; omega)]
      rw [hvp_eq, h1, List.take_append_drop]
    -- Apply `fullV_mixed_diff_ball` with `(t₁, t₀, u₁, u₀) = (T₁ none, T₁ ov, T₀ none, T₀ ov)`!
    set t₁ : Pos (d - 1) → ℂ := fun δ => (tf T₁ σ none (v ++ p ++ δ) : ℂ)
    set t₀ : Pos (d - 1) → ℂ := fun δ => (tf T₁ σ ov (v ++ p ++ δ) : ℂ)
    set u₁ : Pos (d - 1) → ℂ := fun δ => (tf T₀ σ none (v ++ p ++ δ) : ℂ)
    set u₀ : Pos (d - 1) → ℂ := fun δ => (tf T₀ σ ov (v ++ p ++ δ) : ℂ)
    have hswap : (fullV (𝕜 := ℂ) l t₁ - fullV (𝕜 := ℂ) l u₁) - (fullV (𝕜 := ℂ) l t₀ - fullV (𝕜 := ℂ) l u₀) =
        (fullV (𝕜 := ℂ) l t₁ - fullV (𝕜 := ℂ) l t₀) - (fullV (𝕜 := ℂ) l u₁ - fullV (𝕜 := ℂ) l u₀) := by ring
    rw [hswap]
    have hbl_1n := (z4f_ball_and_linear_le_of_rate hd Q ε h hlam0 hlam_le h150
      T0 (fun _ => 0) (fun _ => 1) st₁ σ none hs_zero hov_none hw0 v hv_reg_z (fun _ _ he => by cases he)).2.2
    have hbl_1o := (z4f_ball_and_linear_le_of_rate hd Q ε h hlam0 hlam_le h150
      T0 (fun _ => 0) (fun _ => 1) st₁ σ ov hs_zero hov_z hw0 v hv_reg_z (hact_k k hk)).2.2
    have hbl_0n := (z4f_ball_and_linear_le_of_rate hd Q ε h hlam0 hlam_le h150
      T0 (fun _ => 0) (fun _ => 1) st₀ σ none hs_zero hov_none hw0 v hv_reg_z (fun _ _ he => by cases he)).2.2
    have hbl_0o := (z4f_ball_and_linear_le_of_rate hd Q ε h hlam0 hlam_le h150
      T0 (fun _ => 0) (fun _ => 1) st₀ σ ov hs_zero hov_z hw0 v hv_reg_z (hact_k k hk)).2.2
    have hagree : ∀ s : Pos (d - 1), s.length = l → s ≠ δ₀ → t₁ s = t₀ s ∧ u₁ s = u₀ s := by
      intro s hsl hne
      have hnp : ¬ (v ++ (p ++ s) <+: a) := fun hpre => by
        apply hne
        have heq := List.prefix_iff_eq_take.mp hpre
        have hlen : (v ++ (p ++ s)).length = (k + 1) * Lblk := by
          have : (k + 1) * Lblk = k * Lblk + Lblk := by ring
          rw [List.length_append, List.length_append, hv_len, hsl]; omega
        rw [hlen] at heq
        have h2 : v ++ p ++ s = v ++ p ++ δ₀ := by rw [List.append_assoc, heq, ← hvpδ₀]
        exact List.append_cancel_left h2
      have h1 := (hov1.2 k hk 0 (p ++ s) (by rw [List.length_append, hsl]; omega)).1 hnp
      have h0 := (hov0.2 k hk 0 (p ++ s) (by rw [List.length_append, hsl]; omega)).1 hnp
      simp only [fullV, List.append_nil, ← List.append_assoc] at h1 h0
      exact ⟨h1, h0⟩
    have hfm := fullV_mixed_diff_ball hd' (by linarith : 0 ≤ 5 * s₀) h5s l δ₀ hδ₀_len t₁ t₀ u₁ u₀ hagree
      (fun k' q hq => by
        have h1 := hbl_1n k' (p ++ q) (by rw [List.length_append]; omega)
        have h2 := hbl_1o k' (p ++ q) (by rw [List.length_append]; omega)
        have h3 := hbl_0n k' (p ++ q) (by rw [List.length_append]; omega)
        have h4 := hbl_0o k' (p ++ q) (by rw [List.length_append]; omega)
        exact ⟨by simpa [t₁, List.append_assoc] using h4le5 _ h1.2.1,
          by simpa [t₀, List.append_assoc] using h4le5 _ h2.2.1,
          by simpa [u₁, List.append_assoc] using h4le5 _ h3.2.1,
          by simpa [u₀, List.append_assoc] using h4le5 _ h4.2.1⟩)
    rw [hcastR] at hfm
    refine hfm.trans (add_le_add ?_ ?_)
    · have heq_b : (t₁ δ₀ - t₀ δ₀) - (u₁ δ₀ - u₀ δ₀) =
          ((tf T₁ σ none (a.take ((k + 1) * Lblk)) : ℂ) - (tf T₀ σ none (a.take ((k + 1) * Lblk)) : ℂ)) -
          ((tf T₁ σ ov (a.take ((k + 1) * Lblk)) : ℂ) - (tf T₀ σ ov (a.take ((k + 1) * Lblk)) : ℂ)) := by
        dsimp only [t₁, t₀, u₁, u₀]; rw [hvpδ₀]; ring
      rw [heq_b]
      exact mul_le_mul_of_nonneg_right (hstep_pow l) (norm_nonneg _)
    · -- Bilinear sum over `t ∈ range l`: nonzero only when `k * Lblk + p.length + t ≤ c`!
      set R_set := Ico (k * Lblk + p.length) (min ((k + 1) * Lblk) (c + 1))
      have hterm_t : ∀ t ∈ range l,
          (Real.exp (6 * (5 * s₀)) / (d : ℝ)) ^ t * (8 / (d : ℝ)) *
            ‖fullV (𝕜 := ℂ) (l - (t + 1)) (fun δ => u₁ (δ₀.take (t + 1) ++ δ)) -
              fullV (𝕜 := ℂ) (l - (t + 1)) (fun δ => u₀ (δ₀.take (t + 1) ++ δ))‖ *
            (‖fullV (𝕜 := ℂ) (l - (t + 1)) (fun δ => t₁ (δ₀.take (t + 1) ++ δ)) -
                fullV (𝕜 := ℂ) (l - (t + 1)) (fun δ => u₁ (δ₀.take (t + 1) ++ δ))‖ +
             ‖fullV (𝕜 := ℂ) (l - (t + 1)) (fun δ => t₀ (δ₀.take (t + 1) ++ δ)) -
                fullV (𝕜 := ℂ) (l - (t + 1)) (fun δ => u₀ (δ₀.take (t + 1) ++ δ))‖ +
             ∑ i ∈ univ.erase (δ₀.getD t ⟨0, Nat.succ_pos _⟩),
               ‖fullV (𝕜 := ℂ) (l - (t + 1)) (fun δ => t₁ (δ₀.take t ++ i :: δ)) -
                 fullV (𝕜 := ℂ) (l - (t + 1)) (fun δ => u₁ (δ₀.take t ++ i :: δ))‖) ≤
          if k * Lblk + p.length + t ≤ c then
            (24 * CflipF hd ε * (d : ℝ)) * dpow (d - 1) ((1 - lam) * (unionLenFrom (v ++ p) [a, γ] : ℝ)) *
              dpow (d - 1) ((1 - lam) * ((c - (k * Lblk + p.length + t) : ℕ) : ℝ))
          else 0 := by
        intro t ht
        have htl := Finset.mem_range.mp ht
        have hdt_len : (δ₀.take t).length = t := by rw [List.length_take, hδ₀_len, min_eq_left htl.le]
        have hdt1_len : (δ₀.take (t + 1)).length = t + 1 := by rw [List.length_take, hδ₀_len, min_eq_left htl]
        have hvp_t_a : v ++ (p ++ δ₀.take t) <+: a := by
          have h1 : v ++ (p ++ δ₀.take t) = (v ++ p ++ δ₀).take (k * Lblk + p.length + t) := by
            rw [← List.append_assoc, List.take_append, hvp_len, Nat.add_sub_cancel_left]
            congr 1; rw [List.take_of_length_le (by rw [hvp_len]; omega)]
          rw [h1, hvpδ₀]; exact (List.take_prefix _ _).trans (List.take_prefix _ _)
        have hvp_t1_a : v ++ (p ++ δ₀.take (t + 1)) <+: a := by
          have h1 : v ++ (p ++ δ₀.take (t + 1)) = (v ++ p ++ δ₀).take (k * Lblk + p.length + (t + 1)) := by
            rw [← List.append_assoc, List.take_append, hvp_len, Nat.add_sub_cancel_left]
            congr 1; rw [List.take_of_length_le (by rw [hvp_len]; omega)]
          rw [h1, hvpδ₀]; exact (List.take_prefix _ _).trans (List.take_prefix _ _)
        have hvp_t_eq : v ++ (p ++ δ₀.take t) = a.take (k * Lblk + p.length + t) := by
          have e := List.prefix_iff_eq_take.mp hvp_t_a
          rw [List.length_append, List.length_append, hv_len, hdt_len] at e
          simpa [Nat.add_assoc] using e
        have hfl_n := (hfl_none v hv_reg_z (fun _ _ he => by cases he)).2
        have hfl_o := (hfl_ov v hv_reg_z (hact_k k hk)).2
        have hpar_le : ∀ q : Pos (d - 1), q.length = Lblk - (l - (t + 1)) →
            (¬ (v ++ q <+: γ) →
              fullV (𝕜 := ℂ) (l - (t + 1)) (fun δ => (tf T₁ σ none (v ++ q ++ δ) : ℂ)) =
                fullV (𝕜 := ℂ) (l - (t + 1)) (fun δ => (tf T₀ σ none (v ++ q ++ δ) : ℂ)) ∧
              fullV (𝕜 := ℂ) (l - (t + 1)) (fun δ => (tf T₁ σ ov (v ++ q ++ δ) : ℂ)) =
                fullV (𝕜 := ℂ) (l - (t + 1)) (fun δ => (tf T₀ σ ov (v ++ q ++ δ) : ℂ))) ∧
            (v ++ q <+: γ →
              ‖fullV (𝕜 := ℂ) (l - (t + 1)) (fun δ => (tf T₁ σ none (v ++ q ++ δ) : ℂ)) -
                  fullV (𝕜 := ℂ) (l - (t + 1)) (fun δ => (tf T₀ σ none (v ++ q ++ δ) : ℂ))‖ ≤
                CflipF hd ε * dpow (d - 1) ((1 - lam / 2) * ((γ.length - (v ++ q).length : ℕ) : ℝ)) ∧
              ‖fullV (𝕜 := ℂ) (l - (t + 1)) (fun δ => (tf T₁ σ ov (v ++ q ++ δ) : ℂ)) -
                  fullV (𝕜 := ℂ) (l - (t + 1)) (fun δ => (tf T₀ σ ov (v ++ q ++ δ) : ℂ))‖ ≤
                CflipF hd ε * dpow (d - 1) ((1 - lam / 2) * ((γ.length - (v ++ q).length : ℕ) : ℝ))) := fun q hql => by
          have hn := hfl_n (l - (t + 1)) q (by omega)
          have ho := hfl_o (l - (t + 1)) q (by omega)
          exact ⟨fun hnp => ⟨(hn.1 hnp).1, (ho.1 hnp).1⟩, fun hpr => ⟨(hn.2 hpr).1, (ho.2 hpr).1⟩⟩
        by_cases htc : k * Lblk + p.length + t ≤ c
        · rw [if_pos htc]
          -- First bound `‖u₁_sub - u₀_sub‖`:
          have hu_sub : ‖fullV (𝕜 := ℂ) (l - (t + 1)) (fun δ => u₁ (δ₀.take (t + 1) ++ δ)) -
              fullV (𝕜 := ℂ) (l - (t + 1)) (fun δ => u₀ (δ₀.take (t + 1) ++ δ))‖ ≤
              dpow (d - 1) ((1 - lam) * ((a.length - (k * Lblk + p.length + t + 1) : ℕ) : ℝ)) := by
            have h1 := (hov0.2 k hk (l - (t + 1)) (p ++ δ₀.take (t + 1)) (by rw [List.length_append, hdt1_len]; omega)).2 hvp_t1_a
            have hlen : (v ++ (p ++ δ₀.take (t + 1))).length = k * Lblk + p.length + t + 1 := by
              rw [List.length_append, List.length_append, hv_len, hdt1_len]; omega
            rw [hlen] at h1
            have heq1 : (fun δ => u₁ (δ₀.take (t + 1) ++ δ)) = fun δ => (tf T₀ σ none (v ++ (p ++ δ₀.take (t + 1)) ++ δ) : ℂ) := by
              funext δ; simp [u₁, List.append_assoc]
            have heq0 : (fun δ => u₀ (δ₀.take (t + 1) ++ δ)) = fun δ => (tf T₀ σ ov (v ++ (p ++ δ₀.take (t + 1)) ++ δ) : ℂ) := by
              funext δ; simp [u₀, List.append_assoc]
            rw [heq1, heq0]
            exact h1.trans (dpow_mono_le hd' (by nlinarith only [hlam0, Nat.cast_nonneg (α := ℝ) (a.length - (k * Lblk + p.length + t + 1))]))
          -- Next bound the parenthesized flip sum: ZERO if `γ.length < k*Lblk + p.length + t + 1`,
          -- else `≤ 2 * CflipF * dpow ((1 - lam) * (γ.length - (k*Lblk + p.length + t + 1)))`!
          by_cases hγ_deep : k * Lblk + p.length + t + 1 ≤ γ.length
          · -- At most ONE child `i` of `v ++ (p ++ δ₀.take t)` satisfies `... ++ [i] <+: γ`:
            have hflip_paren :
                ‖fullV (𝕜 := ℂ) (l - (t + 1)) (fun δ => t₁ (δ₀.take (t + 1) ++ δ)) -
                    fullV (𝕜 := ℂ) (l - (t + 1)) (fun δ => u₁ (δ₀.take (t + 1) ++ δ))‖ +
                ‖fullV (𝕜 := ℂ) (l - (t + 1)) (fun δ => t₀ (δ₀.take (t + 1) ++ δ)) -
                    fullV (𝕜 := ℂ) (l - (t + 1)) (fun δ => u₀ (δ₀.take (t + 1) ++ δ))‖ +
                ∑ i ∈ univ.erase (δ₀.getD t ⟨0, Nat.succ_pos _⟩),
                  ‖fullV (𝕜 := ℂ) (l - (t + 1)) (fun δ => t₁ (δ₀.take t ++ i :: δ)) -
                    fullV (𝕜 := ℂ) (l - (t + 1)) (fun δ => u₁ (δ₀.take t ++ i :: δ))‖ ≤
                2 * CflipF hd ε * dpow (d - 1) ((1 - lam) * ((γ.length - (k * Lblk + p.length + t + 1) : ℕ) : ℝ)) := by
              have hlen_t1 : (p ++ δ₀.take (t + 1)).length = Lblk - (l - (t + 1)) := by
                rw [List.length_append, hdt1_len]; omega
              have hlen_sib : ∀ i : Fin (d - 1 + 1), (p ++ (δ₀.take t ++ [i])).length = Lblk - (l - (t + 1)) := fun i => by
                rw [List.length_append, List.length_append, hdt_len, List.length_singleton]; omega
              have hdt1_split : δ₀.take (t + 1) = δ₀.take t ++ [δ₀.getD t ⟨0, Nat.succ_pos _⟩] := by
                have hlt' : t < δ₀.length := by omega
                rw [List.take_add_one, List.getElem?_eq_getElem hlt', List.getD_eq_getElem _ _ hlt']; rfl
              have heq_t1 : ∀ (q : Pos (d - 1)) (f' : Pos (d - 1) → ℝ),
                  (fun δ => (f' (v ++ p ++ (q ++ δ)) : ℂ)) = fun δ => (f' (v ++ (p ++ q) ++ δ) : ℂ) := fun q f' => by
                funext δ; simp [List.append_assoc]
              have heq_sib : ∀ (i : Fin (d - 1 + 1)) (f' : Pos (d - 1) → ℝ),
                  (fun δ => (f' (v ++ p ++ (δ₀.take t ++ i :: δ)) : ℂ)) =
                    fun δ => (f' (v ++ (p ++ (δ₀.take t ++ [i])) ++ δ) : ℂ) := fun i f' => by
                funext δ; simp [List.append_assoc]
              by_cases hmain_pre : v ++ (p ++ δ₀.take (t + 1)) <+: γ
              · -- Main branch is a prefix of `γ` ⇒ EVERY sibling `i ≠ δ₀[t]` is NOT a prefix of `γ`!
                have hsib0 : ∑ i ∈ univ.erase (δ₀.getD t ⟨0, Nat.succ_pos _⟩),
                    ‖fullV (𝕜 := ℂ) (l - (t + 1)) (fun δ => t₁ (δ₀.take t ++ i :: δ)) -
                      fullV (𝕜 := ℂ) (l - (t + 1)) (fun δ => u₁ (δ₀.take t ++ i :: δ))‖ = 0 := by
                  refine Finset.sum_eq_zero fun i hi => ?_
                  have hne : i ≠ δ₀.getD t ⟨0, Nat.succ_pos _⟩ := (Finset.mem_erase.mp hi).1
                  have hnp : ¬ (v ++ (p ++ (δ₀.take t ++ [i])) <+: γ) := fun hpr => by
                    have e1 := List.prefix_iff_eq_take.mp hmain_pre
                    have e2 := List.prefix_iff_eq_take.mp hpr
                    have hl1 : (v ++ (p ++ δ₀.take (t + 1))).length = k * Lblk + p.length + t + 1 := by
                      rw [List.length_append, List.length_append, hv_len, hdt1_len]; omega
                    have hl2 : (v ++ (p ++ (δ₀.take t ++ [i]))).length = k * Lblk + p.length + t + 1 := by
                      rw [List.length_append, List.length_append, List.length_append, hv_len, hdt_len, List.length_singleton]; omega
                    rw [hl1] at e1; rw [hl2] at e2
                    have heq := e2.trans e1.symm
                    rw [hdt1_split] at heq
                    have h3 := List.append_cancel_left (List.append_cancel_left (List.append_cancel_left heq))
                    exact hne (List.cons.inj h3).1
                  have h0 := ((hpar_le _ (hlen_sib i)).1 hnp).1
                  dsimp only [t₁, u₁]; rw [heq_sib i, heq_sib i, h0, sub_self, norm_zero]
                rw [hsib0, add_zero]
                have hb := (hpar_le _ hlen_t1).2 hmain_pre
                have hl1 : (v ++ (p ++ δ₀.take (t + 1))).length = k * Lblk + p.length + t + 1 := by
                  rw [List.length_append, List.length_append, hv_len, hdt1_len]; omega
                rw [hl1] at hb
                dsimp only [t₁, t₀, u₁, u₀]; rw [heq_t1, heq_t1, heq_t1, heq_t1]
                have hdp : dpow (d - 1) ((1 - lam / 2) * ((γ.length - (k * Lblk + p.length + t + 1) : ℕ) : ℝ)) ≤
                    dpow (d - 1) ((1 - lam) * ((γ.length - (k * Lblk + p.length + t + 1) : ℕ) : ℝ)) :=
                  dpow_mono_le hd' (by nlinarith only [hlam0, Nat.cast_nonneg (α := ℝ) (γ.length - (k * Lblk + p.length + t + 1))])
                linarith [hb.1.trans (mul_le_mul_of_nonneg_left hdp hCf_nn),
                  hb.2.trans (mul_le_mul_of_nonneg_left hdp hCf_nn)]
              · -- Main branch is NOT a prefix of `γ` ⇒ first two terms are 0; at most ONE sibling `i` is a prefix of `γ`!
                have h0 := (hpar_le _ hlen_t1).1 hmain_pre
                dsimp only [t₁, t₀, u₁, u₀]; rw [heq_t1, heq_t1, heq_t1, heq_t1, h0.1, h0.2,
                  sub_self, sub_self, norm_zero, zero_add, zero_add]
                by_cases hex : ∃ i ∈ univ.erase (δ₀.getD t ⟨0, Nat.succ_pos _⟩), v ++ (p ++ (δ₀.take t ++ [i])) <+: γ
                · obtain ⟨i₀, hi₀_mem, hi₀_pre⟩ := hex
                  rw [Finset.sum_eq_single_of_mem i₀ hi₀_mem]
                  · have hb := ((hpar_le _ (hlen_sib i₀)).2 hi₀_pre).1
                    have hl2 : (v ++ (p ++ (δ₀.take t ++ [i₀]))).length = k * Lblk + p.length + t + 1 := by
                      rw [List.length_append, List.length_append, List.length_append, hv_len, hdt_len, List.length_singleton]; omega
                    rw [hl2] at hb
                    rw [heq_sib i₀, heq_sib i₀]
                    have hdp : dpow (d - 1) ((1 - lam / 2) * ((γ.length - (k * Lblk + p.length + t + 1) : ℕ) : ℝ)) ≤
                        dpow (d - 1) ((1 - lam) * ((γ.length - (k * Lblk + p.length + t + 1) : ℕ) : ℝ)) :=
                      dpow_mono_le hd' (by nlinarith only [hlam0, Nat.cast_nonneg (α := ℝ) (γ.length - (k * Lblk + p.length + t + 1))])
                    linarith [hb.trans (mul_le_mul_of_nonneg_left hdp hCf_nn),
                      mul_nonneg hCf_nn (SC.Proj.dpow_nonneg (d - 1) ((1 - lam) * ((γ.length - (k * Lblk + p.length + t + 1) : ℕ) : ℝ)))]
                  · intro i _ hne
                    have hnp : ¬ (v ++ (p ++ (δ₀.take t ++ [i])) <+: γ) := fun hpr => by
                      have e1 := List.prefix_iff_eq_take.mp hi₀_pre
                      have e2 := List.prefix_iff_eq_take.mp hpr
                      have hl1 : (v ++ (p ++ (δ₀.take t ++ [i₀]))).length = k * Lblk + p.length + t + 1 := by
                        rw [List.length_append, List.length_append, List.length_append, hv_len, hdt_len, List.length_singleton]; omega
                      have hl2 : (v ++ (p ++ (δ₀.take t ++ [i]))).length = k * Lblk + p.length + t + 1 := by
                        rw [List.length_append, List.length_append, List.length_append, hv_len, hdt_len, List.length_singleton]; omega
                      rw [hl1] at e1; rw [hl2] at e2
                      have h3 := List.append_cancel_left (List.append_cancel_left (List.append_cancel_left (e2.trans e1.symm)))
                      exact hne (List.cons.inj h3).1
                    have hs0 := ((hpar_le _ (hlen_sib i)).1 hnp).1
                    rw [heq_sib i, heq_sib i, hs0, sub_self, norm_zero]
                · push Not at hex
                  have hsum0 : ∑ i ∈ univ.erase (δ₀.getD t ⟨0, Nat.succ_pos _⟩),
                      ‖fullV (𝕜 := ℂ) (l - (t + 1)) (fun δ => (tf T₁ σ none (v ++ p ++ (δ₀.take t ++ i :: δ)) : ℂ)) -
                        fullV (𝕜 := ℂ) (l - (t + 1)) (fun δ => (tf T₀ σ none (v ++ p ++ (δ₀.take t ++ i :: δ)) : ℂ))‖ = 0 :=
                    Finset.sum_eq_zero fun i hi => by
                      have hs0 := ((hpar_le _ (hlen_sib i)).1 (hex i hi)).1
                      rw [heq_sib i, heq_sib i, hs0, sub_self, norm_zero]
                  rw [hsum0]; exact mul_nonneg (by linarith) (SC.Proj.dpow_nonneg _ _)
            -- Combine all 4 factors:
            have h8d : 8 / (d : ℝ) ≤ 8 * dpow (d - 1) ((1 - lam) * (1 : ℝ)) := by
              have h1d : 1 / (d : ℝ) = dpow (d - 1) (1 : ℝ) := by
                unfold dpow; rw [hcastR, Real.rpow_neg_one, one_div]
              have hle : dpow (d - 1) (1 : ℝ) ≤ dpow (d - 1) ((1 - lam) * 1) :=
                dpow_mono_le hd' (by linarith)
              calc 8 / (d : ℝ) = 8 * (1 / (d : ℝ)) := by ring
                _ = 8 * dpow (d - 1) 1 := by rw [h1d]
                _ ≤ 8 * dpow (d - 1) ((1 - lam) * 1) := mul_le_mul_of_nonneg_left hle (by norm_num)
            have hpre_le : (Real.exp (6 * (5 * s₀)) / (d : ℝ)) ^ t * (8 / (d : ℝ)) ≤
                8 * dpow (d - 1) ((1 - lam) * ((t + 1 : ℕ) : ℝ)) := by
              calc _ ≤ dpow (d - 1) ((1 - lam) * (t : ℝ)) * (8 * dpow (d - 1) ((1 - lam) * 1)) :=
                    mul_le_mul (hstep_pow t) h8d (by positivity) (SC.Proj.dpow_nonneg _ _)
                _ = 8 * dpow (d - 1) ((1 - lam) * ((t + 1 : ℕ) : ℝ)) := by
                    rw [mul_left_comm, ← dpow_add_eq]; congr 2; push_cast; ring
            have hexp_ge : unionLenFrom (v ++ p) [a, γ] + (c - (k * Lblk + p.length + t)) ≤
                (t + 1) + (a.length - (k * Lblk + p.length + t + 1)) +
                  (γ.length - (k * Lblk + p.length + t + 1)) + 1 := by
              have hlen1 := length_add_unionLenFrom_eq hvp_a hvp_γ
              have hlen2 := unionLen_pair_eq a γ
              rw [hvp_len] at hlen1
              have ha_deep : k * Lblk + p.length + t + 1 ≤ a.length := by
                rw [hal]; have : (k + 1) * Lblk ≤ m0 * Lblk := Nat.mul_le_mul_right Lblk hk
                have : (k + 1) * Lblk = k * Lblk + Lblk := by ring
                omega
              omega
            have hdp_comb : dpow (d - 1) ((1 - lam) * ((t + 1 : ℕ) : ℝ)) *
                dpow (d - 1) ((1 - lam) * ((a.length - (k * Lblk + p.length + t + 1) : ℕ) : ℝ)) *
                dpow (d - 1) ((1 - lam) * ((γ.length - (k * Lblk + p.length + t + 1) : ℕ) : ℝ)) ≤
                (d : ℝ) * dpow (d - 1) ((1 - lam) * (unionLenFrom (v ++ p) [a, γ] : ℝ)) *
                  dpow (d - 1) ((1 - lam) * ((c - (k * Lblk + p.length + t) : ℕ) : ℝ)) := by
              rw [← dpow_add_eq, ← dpow_add_eq, mul_assoc (d : ℝ), ← dpow_add_eq]
              have hshift1 : ∀ x y : ℕ, x ≤ y + 1 →
                  dpow (d - 1) ((1 - lam) * (y : ℝ)) ≤ (d : ℝ) * dpow (d - 1) ((1 - lam) * (x : ℝ)) := by
                intro x y hxy
                unfold dpow; rw [hcastR]
                conv_rhs => arg 1; rw [← Real.rpow_one (d : ℝ)]
                rw [← Real.rpow_add hd0]
                apply Real.rpow_le_rpow_of_exponent_le (by linarith)
                have hxyR : (x : ℝ) ≤ (y : ℝ) + 1 := by exact_mod_cast hxy
                nlinarith only [hxyR, hlam0, hlam1]
              have h1 := hshift1 _ _ hexp_ge
              convert h1 using 2 <;> push_cast <;> ring
            calc _ ≤ (8 * dpow (d - 1) ((1 - lam) * ((t + 1 : ℕ) : ℝ))) *
                  dpow (d - 1) ((1 - lam) * ((a.length - (k * Lblk + p.length + t + 1) : ℕ) : ℝ)) *
                  (2 * CflipF hd ε * dpow (d - 1) ((1 - lam) * ((γ.length - (k * Lblk + p.length + t + 1) : ℕ) : ℝ))) :=
                mul_le_mul (mul_le_mul hpre_le hu_sub (norm_nonneg _) (mul_nonneg (by norm_num) (SC.Proj.dpow_nonneg _ _))) hflip_paren
                  (add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (sum_nonneg fun _ _ => norm_nonneg _))
                  (mul_nonneg (mul_nonneg (by norm_num) (SC.Proj.dpow_nonneg _ _)) (SC.Proj.dpow_nonneg _ _))
              _ = 16 * CflipF hd ε * (dpow (d - 1) ((1 - lam) * ((t + 1 : ℕ) : ℝ)) *
                    dpow (d - 1) ((1 - lam) * ((a.length - (k * Lblk + p.length + t + 1) : ℕ) : ℝ)) *
                    dpow (d - 1) ((1 - lam) * ((γ.length - (k * Lblk + p.length + t + 1) : ℕ) : ℝ))) := by ring
              _ ≤ 16 * CflipF hd ε * ((d : ℝ) * dpow (d - 1) ((1 - lam) * (unionLenFrom (v ++ p) [a, γ] : ℝ)) *
                    dpow (d - 1) ((1 - lam) * ((c - (k * Lblk + p.length + t) : ℕ) : ℝ))) :=
                mul_le_mul_of_nonneg_left hdp_comb (by linarith)
              _ ≤ (24 * CflipF hd ε * (d : ℝ)) * dpow (d - 1) ((1 - lam) * (unionLenFrom (v ++ p) [a, γ] : ℝ)) *
                    dpow (d - 1) ((1 - lam) * ((c - (k * Lblk + p.length + t) : ℕ) : ℝ)) := by
                have hnn : 0 ≤ CflipF hd ε * (d : ℝ) * dpow (d - 1) ((1 - lam) * (unionLenFrom (v ++ p) [a, γ] : ℝ)) *
                    dpow (d - 1) ((1 - lam) * ((c - (k * Lblk + p.length + t) : ℕ) : ℝ)) :=
                  mul_nonneg (mul_nonneg (mul_nonneg hCf_nn hd0.le) (SC.Proj.dpow_nonneg _ _)) (SC.Proj.dpow_nonneg _ _)
                linarith
          · -- `γ.length < k * Lblk + p.length + t + 1` ⇒ EVERY length-(k*Lblk+p.length+t+1) path fails `<+: γ` ⇒ 0!
            have hlen_t1 : (p ++ δ₀.take (t + 1)).length = Lblk - (l - (t + 1)) := by
              rw [List.length_append, hdt1_len]; omega
            have hnp1 : ¬ (v ++ (p ++ δ₀.take (t + 1)) <+: γ) := fun hpr => by
              have hle := hpr.length_le; rw [List.length_append, List.length_append, hv_len, hdt1_len] at hle; omega
            have h0 := (hpar_le _ hlen_t1).1 hnp1
            have heq_t1 : ∀ (f' : Pos (d - 1) → ℝ),
                (fun δ => (f' (v ++ p ++ (δ₀.take (t + 1) ++ δ)) : ℂ)) =
                  fun δ => (f' (v ++ (p ++ δ₀.take (t + 1)) ++ δ) : ℂ) := fun f' => by
              funext δ; simp [List.append_assoc]
            have hsib0 : ∑ i ∈ univ.erase (δ₀.getD t ⟨0, Nat.succ_pos _⟩),
                ‖fullV (𝕜 := ℂ) (l - (t + 1)) (fun δ => t₁ (δ₀.take t ++ i :: δ)) -
                  fullV (𝕜 := ℂ) (l - (t + 1)) (fun δ => u₁ (δ₀.take t ++ i :: δ))‖ = 0 :=
              Finset.sum_eq_zero fun i _ => by
                have hnp : ¬ (v ++ (p ++ (δ₀.take t ++ [i])) <+: γ) := fun hpr => by
                  have hle := hpr.length_le
                  rw [List.length_append, List.length_append, List.length_append, hv_len, hdt_len, List.length_singleton] at hle; omega
                have hs0 := ((hpar_le _ (by rw [List.length_append, List.length_append, hdt_len, List.length_singleton]; omega)).1 hnp).1
                have heq_s : ∀ (f' : Pos (d - 1) → ℝ),
                    (fun δ => (f' (v ++ p ++ (δ₀.take t ++ i :: δ)) : ℂ)) =
                      fun δ => (f' (v ++ (p ++ (δ₀.take t ++ [i])) ++ δ) : ℂ) := fun f' => by
                  funext δ; simp [List.append_assoc]
                dsimp only [t₁, u₁]; rw [heq_s, heq_s, hs0, sub_self, norm_zero]
            dsimp only [t₁, t₀, u₁, u₀]; rw [heq_t1, heq_t1, heq_t1, heq_t1, h0.1, h0.2,
              sub_self, sub_self, norm_zero, hsib0, add_zero, add_zero, mul_zero]
            exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCf_nn) hd0.le)
              (SC.Proj.dpow_nonneg _ _)) (SC.Proj.dpow_nonneg _ _)
        · -- `c < k * Lblk + p.length + t`: `¬ (v ++ (p ++ δ₀.take t) <+: γ)` ⇒ ALL children fail `<+: γ` ⇒ 0!
          rw [if_neg htc]
          have hnp_base : ¬ (v ++ (p ++ δ₀.take t) <+: γ) := by
            rw [hvp_t_eq, take_prefix_iff_le_inter a γ (by
              rw [hal]; have : (k + 1) * Lblk ≤ m0 * Lblk := Nat.mul_le_mul_right Lblk hk
              have : (k + 1) * Lblk = k * Lblk + Lblk := by ring
              omega)]
            exact htc
          have hpre_l : ∀ (u w₁ w₂ : Pos (d - 1)), w₁ <+: w₂ → u ++ w₁ <+: u ++ w₂ :=
            fun u w₁ w₂ ⟨r, hr⟩ => ⟨r, by rw [← hr, List.append_assoc]⟩
          have hdt1_pre : v ++ (p ++ δ₀.take t) <+: v ++ (p ++ δ₀.take (t + 1)) := by
            refine hpre_l v _ _ (hpre_l p _ _ ?_)
            rw [show δ₀.take t = (δ₀.take (t + 1)).take t by rw [List.take_take, min_eq_left (Nat.le_succ t)]]
            exact List.take_prefix _ _
          have hnp1 : ¬ (v ++ (p ++ δ₀.take (t + 1)) <+: γ) := fun hpr => hnp_base (hdt1_pre.trans hpr)
          have h0 := (hpar_le _ (by rw [List.length_append, hdt1_len]; omega)).1 hnp1
          have heq_t1 : ∀ (f' : Pos (d - 1) → ℝ),
              (fun δ => (f' (v ++ p ++ (δ₀.take (t + 1) ++ δ)) : ℂ)) =
                fun δ => (f' (v ++ (p ++ δ₀.take (t + 1)) ++ δ) : ℂ) := fun f' => by
            funext δ; simp [List.append_assoc]
          have hsib0 : ∑ i ∈ univ.erase (δ₀.getD t ⟨0, Nat.succ_pos _⟩),
              ‖fullV (𝕜 := ℂ) (l - (t + 1)) (fun δ => t₁ (δ₀.take t ++ i :: δ)) -
                fullV (𝕜 := ℂ) (l - (t + 1)) (fun δ => u₁ (δ₀.take t ++ i :: δ))‖ = 0 :=
            Finset.sum_eq_zero fun i _ => by
              have hnp : ¬ (v ++ (p ++ (δ₀.take t ++ [i])) <+: γ) := fun hpr =>
                hnp_base ((hpre_l v _ _ (hpre_l p _ _ (List.prefix_append _ _))).trans hpr)
              have hs0 := ((hpar_le _ (by rw [List.length_append, List.length_append, hdt_len, List.length_singleton]; omega)).1 hnp).1
              have heq_s : ∀ (f' : Pos (d - 1) → ℝ),
                  (fun δ => (f' (v ++ p ++ (δ₀.take t ++ i :: δ)) : ℂ)) =
                    fun δ => (f' (v ++ (p ++ (δ₀.take t ++ [i])) ++ δ) : ℂ) := fun f' => by
                funext δ; simp [List.append_assoc]
              dsimp only [t₁, u₁]; rw [heq_s, heq_s, hs0, sub_self, norm_zero]
          dsimp only [t₁, t₀, u₁, u₀]; rw [heq_t1, heq_t1, heq_t1, heq_t1, h0.1, h0.2,
            sub_self, sub_self, norm_zero, hsib0, add_zero, add_zero, mul_zero]
      refine (Finset.sum_le_sum hterm_t).trans ?_
      rw [← Finset.sum_filter, ← Finset.mul_sum]
      refine le_of_eq ?_
      congr 1
      refine Finset.sum_bij (fun t _ => k * Lblk + p.length + t) ?_ ?_ ?_ ?_
      · intro t ht
        obtain ⟨htr, htc⟩ := Finset.mem_filter.mp ht
        have htl := Finset.mem_range.mp htr
        have hkl : (k + 1) * Lblk = k * Lblk + Lblk := by ring
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro t₁ _ t₂ _ he; omega
      · intro r hr
        obtain ⟨hr1, hr2⟩ := Finset.mem_Ico.mp hr
        have hkl : (k + 1) * Lblk = k * Lblk + Lblk := by ring
        refine ⟨r - (k * Lblk + p.length), Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
      · intro t _; rfl
  -- Reverse induction for block roots `v_k := a.take (k * Lblk)` (`k = m0 - j`, `j ≤ m0`):
  have hroots_mix : ∀ j ≤ m0,
      a.take ((m0 - j) * Lblk) <+: γ →
      ‖((tf T₁ σ none (a.take ((m0 - j) * Lblk)) : ℂ) - (tf T₀ σ none (a.take ((m0 - j) * Lblk)) : ℂ)) -
        ((tf T₁ σ ov (a.take ((m0 - j) * Lblk)) : ℂ) - (tf T₀ σ ov (a.take ((m0 - j) * Lblk)) : ℂ))‖ ≤
        (24 * CflipF hd ε * (d : ℝ)) * dpow (d - 1) ((1 - lam) * (unionLenFrom (a.take ((m0 - j) * Lblk)) [a, γ] : ℝ)) *
          ∑ r ∈ Ico ((m0 - j) * Lblk) (c + 1), dpow (d - 1) ((1 - lam) * ((c - r : ℕ) : ℝ)) := by
    intro j; induction j with
    | zero =>
      intro _ hpre
      simp only [Nat.sub_zero, ← hal, List.take_length] at hpre
      exact (hnot_aγ hpre).elim
    | succ j ih =>
      intro hj hvk_γ
      set k := m0 - (j + 1)
      have hkm : k < m0 := by omega
      have hk1 : k + 1 = m0 - j := by omega
      set v := a.take (k * Lblk)
      have hv_reg_z : isRegOf Lblk bblk T0 (stoppedFn Lblk bblk T0 (fun _ => 0) (fun _ => 1)) v = true := by
        rw [hf_zero]; exact hreg0 k hkm
      have hst := hstep_mixed k hkm Lblk [] (by simp) (by simpa using List.take_prefix (k * Lblk) a) (by simpa using hvk_γ)
      simp only [List.append_nil, List.length_nil, add_zero] at hst
      have hexp_none : ∀ st', (tf (promAt T0 st') σ none v : ℂ) =
          fullV (𝕜 := ℂ) Lblk (fun s => (tf (promAt T0 st') σ none (v ++ s) : ℂ)) := fun st' => by
        rw [(SC.Proj.k1_ofReal (n := d - 1) Lblk _).1]; congr 1
        exact (shell_sandB hd' hL1 hb2 T0 (fun _ => 0) (fun _ => 1) st' σ none
          hov_none v hv_reg_z (fun _ _ he => by cases he) (fun _ _ he => by cases he)).2.1
      have hexp_ov : ∀ st', (tf (promAt T0 st') σ ov v : ℂ) =
          fullV (𝕜 := ℂ) Lblk (fun s => (tf (promAt T0 st') σ ov (v ++ s) : ℂ)) := fun st' => by
        rw [(SC.Proj.k1_ofReal (n := d - 1) Lblk _).1]; congr 1
        exact (shell_sandB hd' hL1 hb2 T0 (fun _ => 0) (fun _ => 1) st' σ ov
          hov_z v hv_reg_z (fun a' pa' he hp => hact_k k hkm a' pa' he hp.1)
          (fun a' pa' he heq => hact_k k hkm a' pa' he (heq ▸ List.prefix_refl _))).2.1
      rw [← hexp_none st₁, ← hexp_none st₀, ← hexp_ov st₁, ← hexp_ov st₀] at hst
      by_cases hvk1_γ : a.take ((k + 1) * Lblk) <+: γ
      · have hih := ih (by omega) (hk1 ▸ hvk1_γ)
        rw [← hk1] at hih
        have hlen_add : Lblk + unionLenFrom (a.take ((k + 1) * Lblk)) [a, γ] = unionLenFrom v [a, γ] := by
          have h1 := length_add_unionLenFrom_eq (List.take_prefix (k * Lblk) a) hvk_γ
          have h2 := length_add_unionLenFrom_eq (List.take_prefix ((k + 1) * Lblk) a) hvk1_γ
          have hl1 : (a.take (k * Lblk)).length = k * Lblk := by rw [List.length_take, hal, min_eq_left (Nat.mul_le_mul_right Lblk hkm.le)]
          have hl2 : (a.take ((k + 1) * Lblk)).length = (k + 1) * Lblk := by
            rw [List.length_take, hal, min_eq_left (Nat.mul_le_mul_right Lblk hkm)]
          rw [hl1] at h1; rw [hl2] at h2
          have : (k + 1) * Lblk = k * Lblk + Lblk := by ring
          dsimp only [v]; omega
        have hk1_le_c : (k + 1) * Lblk ≤ c :=
          (take_prefix_iff_le_inter a γ (by rw [hal]; exact Nat.mul_le_mul_right Lblk hkm)).mp hvk1_γ
        have hterm1 : dpow (d - 1) ((1 - lam) * (Lblk : ℝ)) *
            ‖((tf T₁ σ none (a.take ((k + 1) * Lblk)) : ℂ) - (tf T₀ σ none (a.take ((k + 1) * Lblk)) : ℂ)) -
              ((tf T₁ σ ov (a.take ((k + 1) * Lblk)) : ℂ) - (tf T₀ σ ov (a.take ((k + 1) * Lblk)) : ℂ))‖ ≤
            (24 * CflipF hd ε * (d : ℝ)) * dpow (d - 1) ((1 - lam) * (unionLenFrom v [a, γ] : ℝ)) *
              ∑ r ∈ Ico ((k + 1) * Lblk) (c + 1), dpow (d - 1) ((1 - lam) * ((c - r : ℕ) : ℝ)) := by
          refine (mul_le_mul_of_nonneg_left hih (SC.Proj.dpow_nonneg _ _)).trans_eq ?_
          rw [← mul_assoc, ← mul_assoc, mul_comm (dpow _ _) (24 * CflipF hd ε * (d : ℝ)),
            mul_assoc (24 * CflipF hd ε * (d : ℝ)), ← dpow_add_eq, ← mul_add]
          congr 2; congr 2; exact_mod_cast hlen_add
        have hmin_eq : min ((k + 1) * Lblk) (c + 1) = (k + 1) * Lblk := min_eq_left (by omega)
        rw [hmin_eq] at hst
        have hdisj : Disjoint (Ico (k * Lblk) ((k + 1) * Lblk)) (Ico ((k + 1) * Lblk) (c + 1)) := by
          rw [Finset.disjoint_left]; intro r hr1 hr2
          have := (Finset.mem_Ico.mp hr1).2; have := (Finset.mem_Ico.mp hr2).1; omega
        have hunion : Ico (k * Lblk) ((k + 1) * Lblk) ∪ Ico ((k + 1) * Lblk) (c + 1) = Ico (k * Lblk) (c + 1) := by
          ext r; simp only [Finset.mem_union, Finset.mem_Ico]
          have : k * Lblk ≤ (k + 1) * Lblk := Nat.mul_le_mul_right Lblk (Nat.le_succ k)
          omega
        refine hst.trans ((add_le_add hterm1 le_rfl).trans_eq ?_)
        rw [add_comm, ← mul_add, ← Finset.sum_union hdisj, hunion]
      · -- `¬ (a.take ((k + 1) * Lblk) <+: γ)` ⇒ Term 1 is 0 and `c + 1 ≤ (k + 1) * Lblk`!
        have hlt_c : c < (k + 1) * Lblk := by
          by_contra hge; push Not at hge
          exact hvk1_γ ((take_prefix_iff_le_inter a γ (by rw [hal]; exact Nat.mul_le_mul_right Lblk hkm)).mpr hge)
        have hmin_eq : min ((k + 1) * Lblk) (c + 1) = c + 1 := min_eq_right (by omega)
        set s0 := (a.take ((k + 1) * Lblk)).drop (k * Lblk)
        have hs0l : s0.length = Lblk := by
          rw [List.length_drop, List.length_take, hal, min_eq_left (Nat.mul_le_mul_right Lblk hkm),
            show (k + 1) * Lblk = k * Lblk + Lblk by ring, Nat.add_sub_cancel_left]
        have hvs0 : v ++ s0 = a.take ((k + 1) * Lblk) := by
          have h1 : v = (a.take ((k + 1) * Lblk)).take (k * Lblk) := by
            rw [List.take_take, min_eq_left (Nat.mul_le_mul_right Lblk (Nat.le_succ k))]
          rw [h1, List.take_append_drop]
        have hfl_n0 := ((hfl_none v hv_reg_z (fun _ _ he => by cases he)).2 0 s0 (by omega)).1 (hvs0.symm ▸ hvk1_γ)
        have hfl_o0 := ((hfl_ov v hv_reg_z (hact_k k hkm)).2 0 s0 (by omega)).1 (hvs0.symm ▸ hvk1_γ)
        simp only [fullV, List.append_nil, hvs0] at hfl_n0 hfl_o0
        rw [hfl_n0.1, hfl_o0.1, sub_self, sub_self, sub_self, norm_zero, mul_zero, zero_add, hmin_eq] at hst
        exact hst
  -- Helper: `∑ r ∈ Ico a0 (c + 1), dpow ((1 - lam) * (c - r)) ≤ 3`
  have hgeom_Ico : ∀ a0 b0 : ℕ, b0 ≤ c + 1 →
      ∑ r ∈ Ico a0 b0, dpow (d - 1) ((1 - lam) * ((c - r : ℕ) : ℝ)) ≤ 3 := by
    intro a0 b0 hb0
    let f : ℕ → ℕ := fun r => c - r
    have hinj : Set.InjOn f ((Ico a0 b0 : Finset ℕ) : Set ℕ) := by
      intro r₁ hr₁ r₂ hr₂ heq
      have h1 := (Finset.mem_Ico.mp hr₁).2; have h2 := (Finset.mem_Ico.mp hr₂).2
      dsimp only [f] at heq; omega
    have hsub : (Ico a0 b0).image f ⊆ range (c + 1) := by
      intro x hx; obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_range.mpr (by dsimp only [f]; omega)
    calc ∑ r ∈ Ico a0 b0, dpow (d - 1) ((1 - lam) * ((c - r : ℕ) : ℝ))
        = ∑ x ∈ (Ico a0 b0).image f, dpow (d - 1) ((1 - lam) * (x : ℝ)) :=
          (Finset.sum_image (f := fun x : ℕ => dpow (d - 1) ((1 - lam) * (x : ℝ))) hinj).symm
      _ ≤ ∑ x ∈ range (c + 1), dpow (d - 1) ((1 - lam) * (x : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => SC.Proj.dpow_nonneg _ _
      _ ≤ 3 := geom_dpow_one_sub_rate_le hd Q ε h hlam_le (c + 1)
  -- Assemble for every `k < m0`, `(l, p)` with `p.length + l = Lblk`:
  intro k hk l p hpl
  set v := a.take (k * Lblk)
  have hv_reg_z : isRegOf Lblk bblk T0 (stoppedFn Lblk bblk T0 (fun _ => 0) (fun _ => 1)) v = true := by
    rw [hf_zero]; exact hreg0 k hk
  constructor
  · rintro (hnp_a | hnp_γ)
    · have h1 := (hov1.2 k hk l p hpl).1 hnp_a
      have h0 := (hov0.2 k hk l p hpl).1 hnp_a
      rw [h1, h0]; ring
    · have h1 := ((hfl_none v hv_reg_z (fun _ _ he => by cases he)).2 l p hpl).1 hnp_γ
      have h0 := ((hfl_ov v hv_reg_z (hact_k k hk)).2 l p hpl).1 hnp_γ
      rw [h1.1, h0.1, sub_self, sub_self, sub_self]
  · intro hvp_a hvp_γ
    have hst := hstep_mixed k hk l p hpl hvp_a hvp_γ
    have hterm2 : (24 * CflipF hd ε * (d : ℝ)) * dpow (d - 1) ((1 - lam) * (unionLenFrom (v ++ p) [a, γ] : ℝ)) *
        ∑ r ∈ Ico (k * Lblk + p.length) (min ((k + 1) * Lblk) (c + 1)),
          dpow (d - 1) ((1 - lam) * ((c - r : ℕ) : ℝ)) ≤
        (72 * CflipF hd ε * (d : ℝ)) * dpow (d - 1) ((1 - lam) * (unionLenFrom (v ++ p) [a, γ] : ℝ)) := by
      have hg := hgeom_Ico (k * Lblk + p.length) (min ((k + 1) * Lblk) (c + 1)) (min_le_right _ _)
      have hnn : 0 ≤ (24 * CflipF hd ε * (d : ℝ)) * dpow (d - 1) ((1 - lam) * (unionLenFrom (v ++ p) [a, γ] : ℝ)) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCf_nn) hd0.le) (SC.Proj.dpow_nonneg _ _)
      calc _ ≤ (24 * CflipF hd ε * (d : ℝ)) * dpow (d - 1) ((1 - lam) * (unionLenFrom (v ++ p) [a, γ] : ℝ)) * 3 :=
            mul_le_mul_of_nonneg_left hg hnn
        _ = _ := by ring
    by_cases hvk1_γ : a.take ((k + 1) * Lblk) <+: γ
    · have hih := hroots_mix (m0 - (k + 1)) (by omega) (by rwa [Nat.sub_sub_self hk])
      rw [Nat.sub_sub_self hk] at hih
      have hlen_add : l + unionLenFrom (a.take ((k + 1) * Lblk)) [a, γ] = unionLenFrom (v ++ p) [a, γ] := by
        have h1 := length_add_unionLenFrom_eq hvp_a hvp_γ
        have h2 := length_add_unionLenFrom_eq (List.take_prefix ((k + 1) * Lblk) a) hvk1_γ
        have hl1 : (v ++ p).length = k * Lblk + p.length := by
          rw [List.length_append, List.length_take, hal, min_eq_left (Nat.mul_le_mul_right Lblk hk.le)]
        have hl2 : (a.take ((k + 1) * Lblk)).length = (k + 1) * Lblk := by
          rw [List.length_take, hal, min_eq_left (Nat.mul_le_mul_right Lblk hk)]
        rw [hl1] at h1; rw [hl2] at h2
        have : (k + 1) * Lblk = k * Lblk + Lblk := by ring
        omega
      have hk1_le_c : (k + 1) * Lblk ≤ c :=
        (take_prefix_iff_le_inter a γ (by rw [hal]; exact Nat.mul_le_mul_right Lblk hk)).mp hvk1_γ
      have hmin_eq : min ((k + 1) * Lblk) (c + 1) = (k + 1) * Lblk := min_eq_left (by omega)
      rw [hmin_eq] at hst
      have ht1 : dpow (d - 1) ((1 - lam) * (l : ℝ)) *
          ‖((tf T₁ σ none (a.take ((k + 1) * Lblk)) : ℂ) - (tf T₀ σ none (a.take ((k + 1) * Lblk)) : ℂ)) -
            ((tf T₁ σ ov (a.take ((k + 1) * Lblk)) : ℂ) - (tf T₀ σ ov (a.take ((k + 1) * Lblk)) : ℂ))‖ ≤
          (24 * CflipF hd ε * (d : ℝ)) * dpow (d - 1) ((1 - lam) * (unionLenFrom (v ++ p) [a, γ] : ℝ)) *
            ∑ r ∈ Ico ((k + 1) * Lblk) (c + 1), dpow (d - 1) ((1 - lam) * ((c - r : ℕ) : ℝ)) := by
        refine (mul_le_mul_of_nonneg_left hih (SC.Proj.dpow_nonneg _ _)).trans_eq ?_
        rw [← mul_assoc, ← mul_assoc, mul_comm (dpow _ _) (24 * CflipF hd ε * (d : ℝ)),
          mul_assoc (24 * CflipF hd ε * (d : ℝ)), ← dpow_add_eq, ← mul_add]
        congr 2; congr 2; exact_mod_cast hlen_add
      have hdisj : Disjoint (Ico (k * Lblk + p.length) ((k + 1) * Lblk)) (Ico ((k + 1) * Lblk) (c + 1)) := by
        rw [Finset.disjoint_left]; intro r hr1 hr2
        have := (Finset.mem_Ico.mp hr1).2; have := (Finset.mem_Ico.mp hr2).1; omega
      have hunion : Ico (k * Lblk + p.length) ((k + 1) * Lblk) ∪ Ico ((k + 1) * Lblk) (c + 1) =
          Ico (k * Lblk + p.length) (c + 1) := by
        ext r; simp only [Finset.mem_union, Finset.mem_Ico]
        have : (k + 1) * Lblk = k * Lblk + Lblk := by ring
        omega
      have hnn : 0 ≤ (24 * CflipF hd ε * (d : ℝ)) * dpow (d - 1) ((1 - lam) * (unionLenFrom (v ++ p) [a, γ] : ℝ)) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCf_nn) hd0.le) (SC.Proj.dpow_nonneg _ _)
      calc _ ≤ (24 * CflipF hd ε * (d : ℝ)) * dpow (d - 1) ((1 - lam) * (unionLenFrom (v ++ p) [a, γ] : ℝ)) *
              ∑ r ∈ Ico (k * Lblk + p.length) (c + 1), dpow (d - 1) ((1 - lam) * ((c - r : ℕ) : ℝ)) := by
            refine hst.trans ((add_le_add ht1 le_rfl).trans_eq ?_)
            rw [add_comm, ← mul_add, ← Finset.sum_union hdisj, hunion]
        _ ≤ (24 * CflipF hd ε * (d : ℝ)) * dpow (d - 1) ((1 - lam) * (unionLenFrom (v ++ p) [a, γ] : ℝ)) * 3 :=
            mul_le_mul_of_nonneg_left (hgeom_Ico _ _ le_rfl) hnn
        _ ≤ CmixDF hd ε * dpow (d - 1) ((1 - lam) * (unionLenFrom (v ++ p) [a, γ] : ℝ)) := by
            unfold CmixDF; linarith
    · set s0 := (a.take ((k + 1) * Lblk)).drop (k * Lblk)
      have hs0l : s0.length = Lblk := by
        rw [List.length_drop, List.length_take, hal, min_eq_left (Nat.mul_le_mul_right Lblk hk),
          show (k + 1) * Lblk = k * Lblk + Lblk by ring, Nat.add_sub_cancel_left]
      have hvs0 : v ++ s0 = a.take ((k + 1) * Lblk) := by
        have h1 : v = (a.take ((k + 1) * Lblk)).take (k * Lblk) := by
          rw [List.take_take, min_eq_left (Nat.mul_le_mul_right Lblk (Nat.le_succ k))]
        rw [h1, List.take_append_drop]
      have hfl_n0 := ((hfl_none v hv_reg_z (fun _ _ he => by cases he)).2 0 s0 (by omega)).1 (hvs0.symm ▸ hvk1_γ)
      have hfl_o0 := ((hfl_ov v hv_reg_z (hact_k k hk)).2 0 s0 (by omega)).1 (hvs0.symm ▸ hvk1_γ)
      simp only [fullV, List.append_nil, hvs0] at hfl_n0 hfl_o0
      rw [hfl_n0.1, hfl_o0.1, sub_self, sub_self, sub_self, norm_zero, mul_zero, zero_add] at hst
      refine hst.trans (hterm2.trans ?_)
      have hnn : 0 ≤ CflipF hd ε * (d : ℝ) * dpow (d - 1) ((1 - lam) * (unionLenFrom (v ++ p) [a, γ] : ℝ)) :=
        mul_nonneg (mul_nonneg hCf_nn hd0.le) (SC.Proj.dpow_nonneg _ _)
      unfold CmixDF; linarith

end OverrideTF

/-! ## 2. Override block (`bA`, `bC`) and route (`k3C none - k3C ov`) `nablaQ` bounds -/

section OverrideBlkAndRoute

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
local notation "L₀" => (plan hd Q ε h)
local notation "s₀" => (D0.small hd ε)
local notation "Lblk" => (D0.len d (D0.small hd ε))
local notation "bblk" => (ConcreteCA1.L.bblkT d (D0.small hd ε))
local notation "Bbuf" => (D0.buffer d (D0.small hd ε))
local notation "Blast" => (D0.last d (D0.small hd ε))
local notation "dec" => (D8.decay L₀)

def CdiffAD : ℝ :=
  (Lblk : ℝ) * 32 ^ Lblk * (20000 * (d : ℝ)) * (d : ℝ) ^ Lblk

def CmixAD : ℝ :=
  ((Lblk : ℝ) * 32 ^ Lblk * (40000 * (d : ℝ) * (CmixDF hd ε * (d : ℝ) ^ Lblk) +
      20000000 * (d : ℝ) ^ 2 * (CflipF hd ε * (d : ℝ) ^ Lblk) * (d : ℝ) ^ Lblk) +
    (Lblk : ℝ) ^ 2 * 32 ^ Lblk * (20000 * (d : ℝ) * (CflipF hd ε * (d : ℝ) ^ Lblk)) *
      (20000 * (d : ℝ) * (d : ℝ) ^ Lblk))

def CdiffBCD : ℝ :=
  2 * poisMax hd ε * (1 + (d : ℝ) ^ Lblk * (2 * CdiffAD hd ε + (d : ℝ) ^ Lblk))

def CmixBCD : ℝ :=
  2 * poisMax hd ε * (CmixDF hd ε + (d : ℝ) ^ Lblk *
    (2 * CmixAD hd ε + CmixDF hd ε * (d : ℝ) ^ Lblk +
      2 * CflipA hd ε * (d : ℝ) ^ Lblk +
      2 * CdiffAD hd ε * (CflipF hd ε * (d : ℝ) ^ Lblk)))

def CdiffCD : ℝ :=
  (4 * CdiffAD hd ε * max (CbC hd ε) (lastMax hd ε) + CdiffBCD hd ε) * (d : ℝ) ^ (3 * Blast)

def CmixQD : ℝ :=
  3 * CmixAD hd ε + 12 * CdiffAD hd ε * CflipA hd ε

def CmixCD : ℝ :=
  (CmixQD hd ε * max (CbC hd ε) (lastMax hd ε) + CmixBCD hd ε +
    3 * CflipA hd ε * CdiffBCD hd ε + 4 * CdiffAD hd ε * CflipBC hd ε +
    2 * CflipC hd ε h + 2 * CdiffCD hd ε) * (d : ℝ) ^ (3 * Blast)

lemma CdiffAD_nonneg : 0 ≤ CdiffAD hd ε := by
  unfold CdiffAD
  have hL : (0 : ℝ) ≤ (Lblk : ℝ) := Nat.cast_nonneg _
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  exact mul_nonneg (mul_nonneg (mul_nonneg hL (pow_nonneg (by norm_num) _)) (mul_nonneg (by norm_num) hd_nn))
    (pow_nonneg hd_nn _)

include h in
lemma CmixAD_nonneg : 0 ≤ CmixAD hd ε := by
  unfold CmixAD
  have hL : (0 : ℝ) ≤ (Lblk : ℝ) := Nat.cast_nonneg _
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hCf := CflipF_nonneg hd ε h
  have hCm := CmixDF_nonneg hd ε h
  refine add_nonneg ?_ ?_
  · exact mul_nonneg (mul_nonneg hL (pow_nonneg (by norm_num) _))
      (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hd_nn) (mul_nonneg hCm (pow_nonneg hd_nn _)))
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hd_nn _))
          (mul_nonneg hCf (pow_nonneg hd_nn _))) (pow_nonneg hd_nn _)))
  · exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hL _) (pow_nonneg (by norm_num) _))
      (mul_nonneg (mul_nonneg (by norm_num) hd_nn) (mul_nonneg hCf (pow_nonneg hd_nn _))))
      (mul_nonneg (mul_nonneg (by norm_num) hd_nn) (pow_nonneg hd_nn _))

lemma CdiffBCD_nonneg : 0 ≤ CdiffBCD hd ε := by
  unfold CdiffBCD
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  exact mul_nonneg (mul_nonneg (by norm_num) (poisMax_nonneg hd ε))
    (add_nonneg zero_le_one (mul_nonneg (pow_nonneg hd_nn _)
      (add_nonneg (mul_nonneg (by norm_num) (CdiffAD_nonneg hd ε)) (pow_nonneg hd_nn _))))

include h in
lemma CmixBCD_nonneg : 0 ≤ CmixBCD hd ε := by
  unfold CmixBCD
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hCf := CflipF_nonneg hd ε h
  have hCm := CmixDF_nonneg hd ε h
  have hCA := CmixAD_nonneg hd ε h
  have hFA := CflipA_nonneg hd ε h
  have hDA := CdiffAD_nonneg hd ε
  refine mul_nonneg (mul_nonneg (by norm_num) (poisMax_nonneg hd ε)) (add_nonneg hCm (mul_nonneg (pow_nonneg hd_nn _) ?_))
  refine add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) hCA) (mul_nonneg hCm (pow_nonneg hd_nn _)))
    (mul_nonneg (mul_nonneg (by norm_num) hFA) (pow_nonneg hd_nn _)))
    (mul_nonneg (mul_nonneg (by norm_num) hDA) (mul_nonneg hCf (pow_nonneg hd_nn _)))

lemma CdiffCD_nonneg : 0 ≤ CdiffCD hd ε := by
  unfold CdiffCD
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hmax : 0 ≤ max (CbC hd ε) (lastMax hd ε) := le_trans (CbC_nonneg hd ε) (le_max_left _ _)
  exact mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (CdiffAD_nonneg hd ε)) hmax)
    (CdiffBCD_nonneg hd ε)) (pow_nonneg hd_nn _)

include h in
lemma CmixQD_nonneg : 0 ≤ CmixQD hd ε := by
  unfold CmixQD
  exact add_nonneg (mul_nonneg (by norm_num) (CmixAD_nonneg hd ε h))
    (mul_nonneg (mul_nonneg (by norm_num) (CdiffAD_nonneg hd ε)) (CflipA_nonneg hd ε h))

include h in
lemma CmixCD_nonneg : 0 ≤ CmixCD hd ε h := by
  unfold CmixCD
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hmax : 0 ≤ max (CbC hd ε) (lastMax hd ε) := le_trans (CbC_nonneg hd ε) (le_max_left _ _)
  refine mul_nonneg ?_ (pow_nonneg hd_nn _)
  refine add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (mul_nonneg (CmixQD_nonneg hd ε h) hmax) (CmixBCD_nonneg hd ε h))
    (mul_nonneg (mul_nonneg (by norm_num) (CflipA_nonneg hd ε h)) (CdiffBCD_nonneg hd ε)))
    (mul_nonneg (mul_nonneg (by norm_num) (CdiffAD_nonneg hd ε)) (CflipBC_nonneg hd ε h)))
    (mul_nonneg (by norm_num) (CflipC_nonneg hd ε h)))
    (mul_nonneg (by norm_num) (CdiffCD_nonneg hd ε))

/-- Helper: `blkA` depends only on shell values at length `h`. -/
private lemma blkA_congr_shell {n : ℕ} {𝕜 : Type} [RCLike 𝕜] :
    ∀ (h : ℕ) (t₁ t₂ : Pos n → 𝕜) (τ : Pos n → Bool) (s : Pos n),
      s.length = h → (∀ δ : Pos n, δ.length = h → t₁ δ = t₂ δ) →
      blkA (𝕜 := 𝕜) h t₁ τ s = blkA (𝕜 := 𝕜) h t₂ τ s
  | 0, _, _, _, [], _, _ => rfl
  | 0, _, _, _, _ :: _, hs, _ => by simp at hs
  | _ + 1, _, _, _, [], hs, _ => by simp at hs
  | h + 1, t₁, t₂, τ, j :: s', hs, heq => by
      simp only [blkA]
      have hs' : s'.length = h := by simpa using hs
      have hrec := blkA_congr_shell h (fun δ => t₁ (j :: δ)) (fun δ => t₂ (j :: δ))
        (fun δ => τ (j :: δ)) s' hs' fun δ hδ => heq (j :: δ) (by simp [hδ])
      have hk2 : k2F (𝕜 := 𝕜) h t₁ τ j (j :: s') = k2F (𝕜 := 𝕜) h t₂ τ j (j :: s') := by
        unfold k2F hK
        have hfv : ∀ i : Fin (n + 1),
            fullV (𝕜 := 𝕜) h (fun δ => t₁ (i :: δ)) = fullV (𝕜 := 𝕜) h (fun δ => t₂ (i :: δ)) :=
          fun i => fullV_congr_len h _ _ fun δ hδ => heq (i :: δ) (by simp [hδ])
        have hfv_top : fullV (𝕜 := 𝕜) (h + 1) t₁ = fullV (𝕜 := 𝕜) (h + 1) t₂ :=
          fullV_congr_len (h + 1) t₁ t₂ heq
        simp only [hfv, hfv_top]
      rw [hk2, hrec]

/-- Helper: if `¬ (v <+: a)` and `P8.Active (some (a, pa)) v` and `Lblk ∣ v.length` and `Lblk ∣ a.length`,
then `tf T σ none (v ++ δ) = tf T σ (some (a, pa)) (v ++ δ)` for EVERY `δ` of length `Lblk`. -/
private lemma tf_none_eq_ov_shell_of_not_prefix {n L : ℕ} (hL : 1 ≤ L)
    (T : PTree n) (σ : Pos n → Bool) {a v : Pos n} {pa : ℝ}
    (ha_dvd : L ∣ a.length) (hv_dvd : L ∣ v.length)
    (hact : P8.Active (some (a, pa)) v) (hnp : ¬ (v <+: a))
    (δ : Pos n) (hδ : δ.length = L) :
    tf T σ none (v ++ δ) = tf T σ (some (a, pa)) (v ++ δ) := by
  have _ := hL
  refine tf_none_eq_ov_of_not_prefix T σ a (v ++ δ) pa
    (fun h1 => hnp ((List.prefix_append v δ).trans h1)) ?_
  intro h2
  have hna : ¬ (a <+: v) := fun hp => hact a pa rfl hp
  have hle1 : a.length ≤ v.length + L := by simpa [List.length_append, hδ] using h2.length_le
  by_cases hle2 : a.length ≤ v.length
  · apply hna
    have e := List.prefix_iff_eq_take.mp h2
    rw [List.take_append_of_le_length hle2] at e
    rw [e]; exact List.take_prefix _ _
  · obtain ⟨qa, hqa⟩ := ha_dvd; obtain ⟨qv, hqv⟩ := hv_dvd
    have : qa = qv + 1 := by nlinarith only [hqa, hqv, hle1, hle2, hL]
    have heq_len : a.length = (v ++ δ).length := by
      rw [List.length_append, hδ, hqa, hqv, this]; ring
    have e := List.prefix_iff_eq_take.mp h2
    rw [heq_len, List.take_length] at e
    exact hnp (e ▸ List.prefix_append v δ)

/-- **Block-transfer override `nablaQ` (`bA none` vs `bA ov`)** at any regular root `v` of `T0`. -/
theorem nablaQ_bA_none_sub_ov_le {lam : ℝ} (hlam0 : 0 < lam) (hlam_le : lam ≤ dec)
    (h150 : 150 * s₀ ≤ lam * Real.log d)
    (T0 : PTree (d - 1)) (hbal : Balanced 4 T0) (st : Pos (d - 1) → Bool)
    (σu : Bool) (σ : Pos (d - 1) → Bool)
    {a : Pos (d - 1)} {m0 : ℕ} (hm0 : 1 ≤ m0) (hal : a.length = m0 * Lblk)
    (hreg0 : ∀ k < m0, isRegOf Lblk bblk T0 (fun _ => false) (a.take (k * Lblk)) = true)
    {γ : Pos (d - 1)} (hγ : γ ∈ leaves T0) (hnot_aγ : ¬ (a <+: γ))
    (v s : Pos (d - 1)) (hv : isRegOf Lblk bblk T0 (fun _ => false) v = true)
    (hact : P8.Active (some (a, pN (d - 1))) v) (hsLen : s.length = Lblk) :
    let ov : Option (Pos (d - 1) × ℝ) := some (a, pN (d - 1))
    let st₁ := Function.update st γ true
    let st₀ := Function.update st γ false
    (¬ (v <+: a) →
      bA Lblk (promAt T0 st₁) none σu σ v s = bA Lblk (promAt T0 st₁) ov σu σ v s ∧
      bA Lblk (promAt T0 st₀) none σu σ v s = bA Lblk (promAt T0 st₀) ov σu σ v s) ∧
    (v <+: a →
      |bA Lblk (promAt T0 st₁) none σu σ v s - bA Lblk (promAt T0 st₁) ov σu σ v s| ≤
        CdiffAD hd ε * dpow (d - 1) ((1 - lam) * (unionLenFrom v [v ++ s, a] : ℝ)) ∧
      |bA Lblk (promAt T0 st₀) none σu σ v s - bA Lblk (promAt T0 st₀) ov σu σ v s| ≤
        CdiffAD hd ε * dpow (d - 1) ((1 - lam) * (unionLenFrom v [v ++ s, a] : ℝ)) ∧
      (¬ (v <+: γ) →
        bA Lblk (promAt T0 st₁) none σu σ v s = bA Lblk (promAt T0 st₀) none σu σ v s ∧
        bA Lblk (promAt T0 st₁) ov σu σ v s = bA Lblk (promAt T0 st₀) ov σu σ v s) ∧
      (v <+: γ →
        ‖((bA Lblk (promAt T0 st₁) none σu σ v s : ℂ) - (bA Lblk (promAt T0 st₀) none σu σ v s : ℂ)) -
          ((bA Lblk (promAt T0 st₁) ov σu σ v s : ℂ) - (bA Lblk (promAt T0 st₀) ov σu σ v s : ℂ))‖ ≤
        CmixAD hd ε * dpow (d - 1) ((1 - lam) * ((Lblk + unionLenFrom v [γ, a] : ℕ) : ℝ)))) := by
  classical
  dsimp only
  set ov : Option (Pos (d - 1) × ℝ) := some (a, pN (d - 1))
  set st₁ := Function.update st γ true
  set st₀ := Function.update st γ false
  have hcast : d - 1 + 1 = d := by omega
  have hcastR : ((d - 1 + 1 : ℕ) : ℝ) = (d : ℝ) := by exact_mod_cast hcast
  have hd' : 2 ≤ d - 1 + 1 := by omega
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hL1 : 1 ≤ Lblk := le_trans (by decide : 1 ≤ 8) (le_max_left 8 _)
  have hb2 : 2 ≤ bblk := (ConcreteCA1.L.blocks_pos d s₀).2
  have hs0 : 0 < s₀ := D0.small_pos hd h
  have h5s : 5 * s₀ ≤ 1 / 100 := five_small_le hd ε
  have hlam1 : lam ≤ 1 := hlam_le.trans (by
    have hb := beta_le_tiny_log hd ε h
    have hlog := ConcreteCA1.L.log_pos_of_two_le hd
    unfold D8.decay; change D0.beta hd ε / (4 * Real.log d) ≤ 1
    rw [div_le_one (by positivity)]; linarith)
  have hv_dvd : Lblk ∣ v.length := ((mem_regRootsT0_iff hL1 T0 v).mp (isRegOf_mem_regRootsT0 hv)).1
  have ha_dvd : Lblk ∣ a.length := ⟨m0, by rw [hal]; ring⟩
  have hreal_bA : ∀ (st' : Pos (d - 1) → Bool) (ov' : Option (Pos (d - 1) × ℝ)),
      (blkA (𝕜 := ℝ) Lblk (fun δ => tf (promAt T0 st') σ ov' (v ++ δ)) (fun δ => σ (v ++ δ)) s : ℂ) =
      blkA (𝕜 := ℂ) Lblk (fun δ => (tf (promAt T0 st') σ ov' (v ++ δ) : ℂ)) (fun δ => σ (v ++ δ)) s :=
    fun st' ov' => ((SC.Proj.k1_ofReal (n := d - 1) Lblk _).2.1 (fun δ => σ (v ++ δ)) s).symm
  constructor
  · intro hnp
    unfold bA
    by_cases hpar : parS σu σ v = true
    · simp [hpar]
    · simp only [hpar, Bool.false_eq_true, ↓reduceIte]
      exact ⟨blkA_congr_shell Lblk _ _ _ s hsLen fun δ hδ => tf_none_eq_ov_shell_of_not_prefix hL1 _ σ ha_dvd hv_dvd hact hnp δ hδ,
        blkA_congr_shell Lblk _ _ _ s hsLen fun δ hδ => tf_none_eq_ov_shell_of_not_prefix hL1 _ σ ha_dvd hv_dvd hact hnp δ hδ⟩
  · intro hva
    obtain ⟨kv, hkv_len⟩ := hv_dvd
    have hkv_lt : kv < m0 := by
      have hna : ¬ (a <+: v) := fun hp => hact a (pN (d - 1)) rfl hp
      have hlt : v.length < a.length := lt_of_le_of_ne hva.length_le fun he =>
        hna (by rw [List.prefix_iff_eq_take.mp hva, he, List.take_length])
      rw [hkv_len, hal] at hlt; nlinarith only [hlt, hL1]
    have hv_eq : v = a.take (kv * Lblk) := by
      have e := List.prefix_iff_eq_take.mp hva; rw [hkv_len, mul_comm] at e; exact e
    -- Zero-stopping setup:
    have hS_zero : stopSet Lblk bblk T0 (fun _ => 0) (fun _ => 1) = ∅ := by
      ext p; simp only [stopSet, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro _ _ h10; linarith
    have hf_zero : stoppedFn Lblk bblk T0 (fun _ => 0) (fun _ => 1) = fun _ => false := by
      funext p; simp [stoppedFn, hS_zero]
    have hshort_zero : shortAt bblk T0 (stoppedFn Lblk bblk T0 (fun _ => 0) (fun _ => 1)) = T0 := by
      rw [hf_zero]; exact shortAt_eq_self_of_all_false T0 _ (fun _ => rfl)
    have hs_zero : ∀ u, isRegOf Lblk bblk T0 (stoppedFn Lblk bblk T0 (fun _ => 0) (fun _ => 1)) u = true →
        P8.energy dec (stopSet Lblk bblk T0 (fun _ => 0) (fun _ => 1)) u ≤ 2 := fun u _ => by
      rw [hS_zero]; simp [P8.energy]
    have hw0 : (0 : ℂ) ∈ dom L₀ := by
      refine (P8.dom_tube hd Q ε h).2 ⟨0, le_rfl, zero_le_one, ?_⟩
      simp only [Complex.ofReal_zero, sub_self, norm_zero]
      exact (D0.tube_pos hd ε h).le
    have hv_reg_z : isRegOf Lblk bblk T0 (stoppedFn Lblk bblk T0 (fun _ => 0) (fun _ => 1)) v = true := by
      rw [hf_zero]; exact hv
    have hov_z : OvOK Lblk bblk T0 (stoppedFn Lblk bblk T0 (fun _ => 0) (fun _ => 1)) ov := by
      intro a' pa' heq
      simp only [ov, Option.some.injEq, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      refine ⟨rfl, ⟨m0, hm0, hal, fun k' hk' => ?_⟩⟩
      rw [hf_zero]; exact hreg0 k' hk'
    have hov_none : OvOK Lblk bblk T0 (stoppedFn Lblk bblk T0 (fun _ => 0) (fun _ => 1)) none :=
      fun _ _ he => by cases he
    have h4le5 : ∀ z : ℂ, InBall (d - 1) (4 * s₀) z → InBall (d - 1) (5 * s₀) z := fun z hz => by
      unfold InBall at hz ⊢; exact hz.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
    have hball_norm_le1 : ∀ z : ℂ, InBall (d - 1) (5 * s₀) z → ‖z‖ ≤ 1 := fun z hz => by
      unfold InBall at hz; rw [hcastR] at hz
      have hp : ‖((pN (d - 1) : ℝ) : ℂ)‖ = 1 / (d : ℝ) := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by unfold pN; positivity)]; unfold pN; rw [hcastR]
      have htri := norm_add_le ((pN (d - 1) : ℝ) : ℂ) (z - ((pN (d - 1) : ℝ) : ℂ))
      rw [add_sub_cancel, hp] at htri
      have h1 : (1 + 5 * s₀) / (d : ℝ) ≤ 1 := by rw [div_le_one hd0]; linarith [five_small_le hd ε, show (2 : ℝ) ≤ d by exact_mod_cast hd]
      linarith [show 1 / (d : ℝ) + 5 * s₀ / (d : ℝ) = (1 + 5 * s₀) / (d : ℝ) by ring]
    have hdp_shiftL : ∀ {x y : ℕ}, x ≤ y + Lblk →
        dpow (d - 1) ((1 - lam) * (y : ℝ)) ≤ (d : ℝ) ^ Lblk * dpow (d - 1) ((1 - lam) * (x : ℝ)) := by
      intro x y hxy
      unfold dpow; rw [hcastR, ← Real.rpow_natCast (d : ℝ) Lblk, ← Real.rpow_add hd0]
      apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ d by omega))
      have hxyR : (x : ℝ) ≤ (y : ℝ) + (Lblk : ℝ) := by exact_mod_cast hxy
      nlinarith only [hxyR, hlam0, hlam1]
    have hbl_1n := (z4f_ball_and_linear_le_of_rate hd Q ε h hlam0 hlam_le h150
      T0 (fun _ => 0) (fun _ => 1) st₁ σ none hs_zero hov_none hw0 v hv_reg_z (fun _ _ he => by cases he)).2.2
    have hbl_1o := (z4f_ball_and_linear_le_of_rate hd Q ε h hlam0 hlam_le h150
      T0 (fun _ => 0) (fun _ => 1) st₁ σ ov hs_zero hov_z hw0 v hv_reg_z hact).2.2
    have hbl_0n := (z4f_ball_and_linear_le_of_rate hd Q ε h hlam0 hlam_le h150
      T0 (fun _ => 0) (fun _ => 1) st₀ σ none hs_zero hov_none hw0 v hv_reg_z (fun _ _ he => by cases he)).2.2
    have hbl_0o := (z4f_ball_and_linear_le_of_rate hd Q ε h hlam0 hlam_le h150
      T0 (fun _ => 0) (fun _ => 1) st₀ σ ov hs_zero hov_z hw0 v hv_reg_z hact).2.2
    have hov1 := (tf_none_sub_ov_internal_le hd Q ε h hlam0 hlam_le h150 T0 st₁ σ hm0 hal hreg0).2 kv hkv_lt
    have hov0 := (tf_none_sub_ov_internal_le hd Q ε h hlam0 hlam_le h150 T0 st₀ σ hm0 hal hreg0).2 kv hkv_lt
    have hfl_none := (z4f_flip_diff_le_of_rate hd Q ε h hlam0 hlam_le h150
      T0 hbal (fun _ => 0) (fun _ => 1) st σ none hs_zero hov_none hw0 (hshort_zero.symm ▸ hγ) v hv_reg_z (fun _ _ he => by cases he)).2
    have hfl_ov := (z4f_flip_diff_le_of_rate hd Q ε h hlam0 hlam_le h150
      T0 hbal (fun _ => 0) (fun _ => 1) st σ ov hs_zero hov_z hw0 (hshort_zero.symm ▸ hγ) v hv_reg_z hact).2
    have hmix_f := nablaQ_tf_none_sub_ov_internal_le hd Q ε h hlam0 hlam_le h150 T0 hbal st σ hm0 hal hreg0 hγ hnot_aγ kv hkv_lt
    dsimp only at hov1 hov0 hfl_none hfl_ov hmix_f
    rw [← hv_eq] at hov1 hov0 hmix_f
    -- Build uniform `QuadBound 1 E D M` across all `(k, p)` with `p.length + k = Lblk`:
    set Eblk : ℝ := (d : ℝ) ^ Lblk * dpow (d - 1) ((1 - lam) * ((a.length - v.length : ℕ) : ℝ))
    set Dblk : ℝ := if v <+: γ then CflipF hd ε * (d : ℝ) ^ Lblk * dpow (d - 1) ((1 - lam) * ((γ.length - v.length : ℕ) : ℝ)) else 0
    set Mblk : ℝ := if v <+: γ then CmixDF hd ε * (d : ℝ) ^ Lblk * dpow (d - 1) ((1 - lam) * (unionLenFrom v [γ, a] : ℝ)) else 0
    have hE_nn : 0 ≤ Eblk := mul_nonneg (pow_nonneg hd0.le _) (SC.Proj.dpow_nonneg _ _)
    have hD_nn : 0 ≤ Dblk := by
      dsimp only [Dblk]; split_ifs
      · exact mul_nonneg (mul_nonneg (CflipF_nonneg hd ε h) (pow_nonneg hd0.le _)) (SC.Proj.dpow_nonneg _ _)
      · exact le_rfl
    have hM_nn : 0 ≤ Mblk := by
      dsimp only [Mblk]; split_ifs
      · exact mul_nonneg (mul_nonneg (CmixDF_nonneg hd ε h) (pow_nonneg hd0.le _)) (SC.Proj.dpow_nonneg _ _)
      · exact le_rfl
    set t₁ : Pos (d - 1) → ℂ := fun δ => (tf (promAt T0 st₁) σ none (v ++ δ) : ℂ)
    set t₀ : Pos (d - 1) → ℂ := fun δ => (tf (promAt T0 st₀) σ none (v ++ δ) : ℂ)
    set u₁ : Pos (d - 1) → ℂ := fun δ => (tf (promAt T0 st₁) σ ov (v ++ δ) : ℂ)
    set u₀ : Pos (d - 1) → ℂ := fun δ => (tf (promAt T0 st₀) σ ov (v ++ δ) : ℂ)
    set τ : Pos (d - 1) → Bool := fun δ => σ (v ++ δ)
    have hQ_all : ∀ (k : ℕ) (p : Pos (d - 1)), p.length + k = Lblk →
        InBall (d - 1) (5 * s₀) (fullV (𝕜 := ℂ) k (fun δ => t₁ (p ++ δ))) ∧
        InBall (d - 1) (5 * s₀) (fullV (𝕜 := ℂ) k (fun δ => t₀ (p ++ δ))) ∧
        InBall (d - 1) (5 * s₀) (fullV (𝕜 := ℂ) k (fun δ => u₁ (p ++ δ))) ∧
        InBall (d - 1) (5 * s₀) (fullV (𝕜 := ℂ) k (fun δ => u₀ (p ++ δ))) ∧
        QuadBound 1 Eblk Dblk Mblk
          (fullV (𝕜 := ℂ) k (fun δ => t₁ (p ++ δ))) (fullV (𝕜 := ℂ) k (fun δ => t₀ (p ++ δ)))
          (fullV (𝕜 := ℂ) k (fun δ => u₁ (p ++ δ))) (fullV (𝕜 := ℂ) k (fun δ => u₀ (p ++ δ))) := by
      intro k p hpk
      have hb1 := h4le5 _ (hbl_1n k p hpk).2.1
      have hb2' := h4le5 _ (hbl_0n k p hpk).2.1
      have hb3 := h4le5 _ (hbl_1o k p hpk).2.1
      have hb4 := h4le5 _ (hbl_0o k p hpk).2.1
      have hrew : ∀ (st' : Pos (d - 1) → Bool) (ov' : Option (Pos (d - 1) × ℝ)),
          (fun δ => (tf (promAt T0 st') σ ov' (v ++ (p ++ δ)) : ℂ)) =
            fun δ => (tf (promAt T0 st') σ ov' (v ++ p ++ δ) : ℂ) := fun _ _ => by funext δ; simp [List.append_assoc]
      refine ⟨by simpa [t₁] using hb1, by simpa [t₀] using hb2', by simpa [u₁] using hb3, by simpa [u₀] using hb4, ?_⟩
      refine ⟨zero_le_one, hE_nn, hD_nn, hM_nn,
        hball_norm_le1 _ (by simpa [t₁] using hb1), hball_norm_le1 _ (by simpa [t₀] using hb2'),
        hball_norm_le1 _ (by simpa [u₁] using hb3), hball_norm_le1 _ (by simpa [u₀] using hb4),
        ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [t₁, u₁]; rw [hrew, hrew]
        by_cases hpa : v ++ p <+: a
        · exact ((hov1 k p hpk).2 hpa).trans
            ((dpow_mono_le (x := (1 - lam) * ((a.length - (v ++ p).length : ℕ) : ℝ)) hd'
              (by nlinarith only [hlam0, Nat.cast_nonneg (α := ℝ) (a.length - (v ++ p).length)])).trans
            (hdp_shiftL (y := a.length - (v ++ p).length) (by rw [List.length_append]; omega)))
        · rw [(hov1 k p hpk).1 hpa, sub_self, norm_zero]; exact hE_nn
      · dsimp only [t₀, u₀]; rw [hrew, hrew]
        by_cases hpa : v ++ p <+: a
        · exact ((hov0 k p hpk).2 hpa).trans
            ((dpow_mono_le (x := (1 - lam) * ((a.length - (v ++ p).length : ℕ) : ℝ)) hd'
              (by nlinarith only [hlam0, Nat.cast_nonneg (α := ℝ) (a.length - (v ++ p).length)])).trans
            (hdp_shiftL (y := a.length - (v ++ p).length) (by rw [List.length_append]; omega)))
        · rw [(hov0 k p hpk).1 hpa, sub_self, norm_zero]; exact hE_nn
      · dsimp only [t₁, t₀]; rw [hrew, hrew]
        by_cases hpγ : v ++ p <+: γ
        · have hvγ : v <+: γ := (List.prefix_append v p).trans hpγ
          dsimp only [Dblk]; rw [if_pos hvγ]
          have h1 := ((hfl_none k p hpk).2 hpγ).1
          have h2 : dpow (d - 1) ((1 - lam / 2) * ((γ.length - (v ++ p).length : ℕ) : ℝ)) ≤
              (d : ℝ) ^ Lblk * dpow (d - 1) ((1 - lam) * ((γ.length - v.length : ℕ) : ℝ)) :=
            (dpow_mono_le (x := (1 - lam) * ((γ.length - (v ++ p).length : ℕ) : ℝ)) hd'
              (by nlinarith only [hlam0, Nat.cast_nonneg (α := ℝ) (γ.length - (v ++ p).length)])).trans
              (hdp_shiftL (y := γ.length - (v ++ p).length) (by rw [List.length_append]; omega))
          calc _ ≤ CflipF hd ε * ((d : ℝ) ^ Lblk * dpow (d - 1) ((1 - lam) * ((γ.length - v.length : ℕ) : ℝ))) :=
                h1.trans (mul_le_mul_of_nonneg_left h2 (CflipF_nonneg hd ε h))
            _ = _ := by ring
        · rw [((hfl_none k p hpk).1 hpγ).1, sub_self, norm_zero]; exact hD_nn
      · dsimp only [u₁, u₀]; rw [hrew, hrew]
        by_cases hpγ : v ++ p <+: γ
        · have hvγ : v <+: γ := (List.prefix_append v p).trans hpγ
          dsimp only [Dblk]; rw [if_pos hvγ]
          have h1 := ((hfl_ov k p hpk).2 hpγ).1
          have h2 : dpow (d - 1) ((1 - lam / 2) * ((γ.length - (v ++ p).length : ℕ) : ℝ)) ≤
              (d : ℝ) ^ Lblk * dpow (d - 1) ((1 - lam) * ((γ.length - v.length : ℕ) : ℝ)) :=
            (dpow_mono_le (x := (1 - lam) * ((γ.length - (v ++ p).length : ℕ) : ℝ)) hd'
              (by nlinarith only [hlam0, Nat.cast_nonneg (α := ℝ) (γ.length - (v ++ p).length)])).trans
              (hdp_shiftL (y := γ.length - (v ++ p).length) (by rw [List.length_append]; omega))
          calc _ ≤ CflipF hd ε * ((d : ℝ) ^ Lblk * dpow (d - 1) ((1 - lam) * ((γ.length - v.length : ℕ) : ℝ))) :=
                h1.trans (mul_le_mul_of_nonneg_left h2 (CflipF_nonneg hd ε h))
            _ = _ := by ring
        · rw [((hfl_ov k p hpk).1 hpγ).1, sub_self, norm_zero]; exact hD_nn
      · dsimp only [t₁, t₀, u₁, u₀]; rw [hrew, hrew, hrew, hrew]
        by_cases hboth : v ++ p <+: a ∧ v ++ p <+: γ
        · have hvγ : v <+: γ := (List.prefix_append v p).trans hboth.2
          dsimp only [Mblk]; rw [if_pos hvγ]
          have h1 := (hmix_f k p hpk).2 hboth.1 hboth.2
          have hcomm : unionLenFrom (v ++ p) [a, γ] = unionLenFrom (v ++ p) [γ, a] := by
            unfold unionLenFrom unionLen; simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Finset.union_empty]
            congr 1; exact Finset.union_comm _ _
          have hlen_le : unionLenFrom v [γ, a] ≤ unionLenFrom (v ++ p) [a, γ] + Lblk := by
            rw [hcomm]
            have h1' := length_add_unionLenFrom_eq hvγ hva
            have h2' := length_add_unionLenFrom_eq hboth.2 hboth.1
            rw [List.length_append] at h2'; omega
          calc _ ≤ CmixDF hd ε * ((d : ℝ) ^ Lblk * dpow (d - 1) ((1 - lam) * (unionLenFrom v [γ, a] : ℝ))) :=
                h1.trans (mul_le_mul_of_nonneg_left (hdp_shiftL hlen_le) (CmixDF_nonneg hd ε h))
            _ = _ := by ring
        · have hdisj : ¬ (v ++ p <+: a) ∨ ¬ (v ++ p <+: γ) := not_and_or.mp hboth
          rw [(hmix_f k p hpk).1 hdisj, norm_zero]; exact hM_nn
    have hblk := blkA_mixed_diff_ball hd' (by linarith : 0 ≤ 5 * s₀) h5s Lblk t₁ t₀ u₁ u₀ τ s hsLen hE_nn hD_nn hM_nn hQ_all
    dsimp only at hblk
    rw [hcastR] at hblk
    have hneut := blkA_neutral_le_dpow hd ε h τ s hsLen
    have hrate := blkA_rate_le_of_rate hd ε h (lam := lam) (by linarith only [h150, hs0]) Lblk
    have hneut_lam : |blkA (𝕜 := ℝ) Lblk (fun _ => pN (d - 1)) τ s| ≤
        dpow (d - 1) ((1 - lam) * (Lblk : ℝ)) := by
      have h1 : |blkA (𝕜 := ℝ) Lblk (fun _ => pN (d - 1)) τ s| ≤
          Real.exp (12 * (5 * s₀) * (Lblk : ℝ)) * |blkA (𝕜 := ℝ) Lblk (fun _ => pN (d - 1)) τ s| :=
        le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp (by positivity))
      exact (h1.trans ((mul_le_mul_of_nonneg_left hneut (Real.exp_pos _).le).trans hrate)).trans
        (dpow_mono_le hd' (by nlinarith only [hlam0, Nat.cast_nonneg (α := ℝ) Lblk]))
    have hdiff_bound : ∀ {z1 z2 : ℂ}, ‖z1 - z2‖ ≤
        |blkA (𝕜 := ℝ) Lblk (fun _ => pN (d - 1)) τ s| * (Lblk : ℝ) * 32 ^ Lblk * (20000 * (d : ℝ) * Eblk) →
        ‖z1 - z2‖ ≤ CdiffAD hd ε * dpow (d - 1) ((1 - lam) * (unionLenFrom v [v ++ s, a] : ℝ)) := by
      intro z1 z2 hz
      have hlen_le : unionLenFrom v [v ++ s, a] ≤ Lblk + (a.length - v.length) := by
        have h1 := unionLenFrom_le_sub_add_sub (v := v) (γ := v ++ s) (y := a)
        rw [List.length_append, hsLen, Nat.add_sub_cancel_left] at h1; exact h1
      have hdp_le : dpow (d - 1) ((1 - lam) * (Lblk : ℝ)) *
          dpow (d - 1) ((1 - lam) * ((a.length - v.length : ℕ) : ℝ)) ≤
          dpow (d - 1) ((1 - lam) * (unionLenFrom v [v ++ s, a] : ℝ)) := by
        rw [← dpow_add_eq]
        refine dpow_mono_le hd' ?_
        have hR : (unionLenFrom v [v ++ s, a] : ℝ) ≤ (Lblk : ℝ) + ((a.length - v.length : ℕ) : ℝ) := by exact_mod_cast hlen_le
        nlinarith only [hR, hlam0, hlam1]
      calc ‖z1 - z2‖
          ≤ |blkA (𝕜 := ℝ) Lblk (fun _ => pN (d - 1)) τ s| * (Lblk : ℝ) * 32 ^ Lblk * (20000 * (d : ℝ) * Eblk) := hz
        _ = CdiffAD hd ε * (|blkA (𝕜 := ℝ) Lblk (fun _ => pN (d - 1)) τ s| *
              dpow (d - 1) ((1 - lam) * ((a.length - v.length : ℕ) : ℝ))) := by unfold CdiffAD Eblk; ring
        _ ≤ CdiffAD hd ε * (dpow (d - 1) ((1 - lam) * (Lblk : ℝ)) *
              dpow (d - 1) ((1 - lam) * ((a.length - v.length : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hneut_lam (SC.Proj.dpow_nonneg _ _)) (CdiffAD_nonneg hd ε)
        _ ≤ CdiffAD hd ε * dpow (d - 1) ((1 - lam) * (unionLenFrom v [v ++ s, a] : ℝ)) :=
            mul_le_mul_of_nonneg_left hdp_le (CdiffAD_nonneg hd ε)
    unfold bA
    by_cases hpar : parS σu σ v = true
    · simp only [hpar, ↓reduceIte, sub_self, abs_zero, Complex.ofReal_zero, norm_zero]
      exact ⟨mul_nonneg (CdiffAD_nonneg hd ε) (SC.Proj.dpow_nonneg _ _),
        mul_nonneg (CdiffAD_nonneg hd ε) (SC.Proj.dpow_nonneg _ _),
        fun _ => ⟨trivial, trivial⟩,
        fun _ => mul_nonneg (CmixAD_nonneg hd ε h) (SC.Proj.dpow_nonneg _ _)⟩
    · simp only [hpar, Bool.false_eq_true, ↓reduceIte]
      refine ⟨?_, ?_, ?_, ?_⟩
      · have h1 := hdiff_bound hblk.hE₁
        rwa [← hreal_bA st₁ none, ← hreal_bA st₁ ov, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h1
      · have h0 := hdiff_bound hblk.hE₀
        rwa [← hreal_bA st₀ none, ← hreal_bA st₀ ov, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h0
      · intro hnpγ
        have hloc : ∀ δ : Pos (d - 1), δ.length = Lblk →
            tf (promAt T0 st₁) σ none (v ++ δ) = tf (promAt T0 st₀) σ none (v ++ δ) ∧
            tf (promAt T0 st₁) σ ov (v ++ δ) = tf (promAt T0 st₀) σ ov (v ++ δ) := fun δ hδ => by
          have h1 := (hfl_none 0 δ (by omega)).1 (fun hp => hnpγ ((List.prefix_append v δ).trans hp))
          have h2 := (hfl_ov 0 δ (by omega)).1 (fun hp => hnpγ ((List.prefix_append v δ).trans hp))
          simp only [fullV, List.append_nil, Complex.ofReal_inj] at h1 h2
          exact ⟨h1.1, h2.1⟩
        exact ⟨blkA_congr_shell Lblk _ _ _ s hsLen fun δ hδ => (hloc δ hδ).1,
          blkA_congr_shell Lblk _ _ _ s hsLen fun δ hδ => (hloc δ hδ).2⟩
      · intro hvγ
        rw [hreal_bA st₁ none, hreal_bA st₀ none, hreal_bA st₁ ov, hreal_bA st₀ ov]
        have hM := hblk.hM
        dsimp only [Dblk, Mblk] at hM
        rw [if_pos hvγ, if_pos hvγ] at hM
        have hDE_le : dpow (d - 1) ((1 - lam) * ((γ.length - v.length : ℕ) : ℝ)) *
            dpow (d - 1) ((1 - lam) * ((a.length - v.length : ℕ) : ℝ)) ≤
            dpow (d - 1) ((1 - lam) * (unionLenFrom v [γ, a] : ℝ)) := by
          rw [← dpow_add_eq]
          refine dpow_mono_le hd' ?_
          have hR : (unionLenFrom v [γ, a] : ℝ) ≤ ((γ.length - v.length : ℕ) : ℝ) + ((a.length - v.length : ℕ) : ℝ) := by
            exact_mod_cast (unionLenFrom_le_sub_add_sub (v := v) (γ := γ) (y := a))
          nlinarith only [hR, hlam0, hlam1]
        have hDP_tot : |blkA (𝕜 := ℝ) Lblk (fun _ => pN (d - 1)) τ s| *
            dpow (d - 1) ((1 - lam) * (unionLenFrom v [γ, a] : ℝ)) ≤
            dpow (d - 1) ((1 - lam) * ((Lblk + unionLenFrom v [γ, a] : ℕ) : ℝ)) := by
          calc _ ≤ dpow (d - 1) ((1 - lam) * (Lblk : ℝ)) *
                dpow (d - 1) ((1 - lam) * (unionLenFrom v [γ, a] : ℝ)) :=
              mul_le_mul_of_nonneg_right hneut_lam (SC.Proj.dpow_nonneg _ _)
            _ = _ := by rw [← dpow_add_eq]; congr 1; push_cast; ring
        have hM_bound : (Lblk : ℝ) * 32 ^ Lblk * (40000 * (d : ℝ) * (CmixDF hd ε * (d : ℝ) ^ Lblk * dpow (d - 1) ((1 - lam) * (unionLenFrom v [γ, a] : ℝ))) +
              20000000 * (d : ℝ) ^ 2 * (CflipF hd ε * (d : ℝ) ^ Lblk * dpow (d - 1) ((1 - lam) * ((γ.length - v.length : ℕ) : ℝ))) *
                ((d : ℝ) ^ Lblk * dpow (d - 1) ((1 - lam) * ((a.length - v.length : ℕ) : ℝ)))) +
            (Lblk : ℝ) ^ 2 * 32 ^ Lblk * (20000 * (d : ℝ) * (CflipF hd ε * (d : ℝ) ^ Lblk * dpow (d - 1) ((1 - lam) * ((γ.length - v.length : ℕ) : ℝ)))) *
              (20000 * (d : ℝ) * ((d : ℝ) ^ Lblk * dpow (d - 1) ((1 - lam) * ((a.length - v.length : ℕ) : ℝ)))) ≤
            CmixAD hd ε * dpow (d - 1) ((1 - lam) * (unionLenFrom v [γ, a] : ℝ)) := by
          have hCf := CflipF_nonneg hd ε h
          have h1 : 20000000 * (d : ℝ) ^ 2 * (CflipF hd ε * (d : ℝ) ^ Lblk * dpow (d - 1) ((1 - lam) * ((γ.length - v.length : ℕ) : ℝ))) *
              ((d : ℝ) ^ Lblk * dpow (d - 1) ((1 - lam) * ((a.length - v.length : ℕ) : ℝ))) ≤
              20000000 * (d : ℝ) ^ 2 * (CflipF hd ε * (d : ℝ) ^ Lblk) * (d : ℝ) ^ Lblk *
                dpow (d - 1) ((1 - lam) * (unionLenFrom v [γ, a] : ℝ)) := by
            calc _ = 20000000 * (d : ℝ) ^ 2 * (CflipF hd ε * (d : ℝ) ^ Lblk) * (d : ℝ) ^ Lblk *
                  (dpow (d - 1) ((1 - lam) * ((γ.length - v.length : ℕ) : ℝ)) *
                    dpow (d - 1) ((1 - lam) * ((a.length - v.length : ℕ) : ℝ))) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left hDE_le (by positivity)
          have h2 : (Lblk : ℝ) ^ 2 * 32 ^ Lblk * (20000 * (d : ℝ) * (CflipF hd ε * (d : ℝ) ^ Lblk * dpow (d - 1) ((1 - lam) * ((γ.length - v.length : ℕ) : ℝ)))) *
              (20000 * (d : ℝ) * ((d : ℝ) ^ Lblk * dpow (d - 1) ((1 - lam) * ((a.length - v.length : ℕ) : ℝ)))) ≤
              (Lblk : ℝ) ^ 2 * 32 ^ Lblk * (20000 * (d : ℝ) * (CflipF hd ε * (d : ℝ) ^ Lblk)) *
                (20000 * (d : ℝ) * (d : ℝ) ^ Lblk) *
                dpow (d - 1) ((1 - lam) * (unionLenFrom v [γ, a] : ℝ)) := by
            calc _ = (Lblk : ℝ) ^ 2 * 32 ^ Lblk * (20000 * (d : ℝ) * (CflipF hd ε * (d : ℝ) ^ Lblk)) *
                  (20000 * (d : ℝ) * (d : ℝ) ^ Lblk) *
                  (dpow (d - 1) ((1 - lam) * ((γ.length - v.length : ℕ) : ℝ)) *
                    dpow (d - 1) ((1 - lam) * ((a.length - v.length : ℕ) : ℝ))) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left hDE_le (by positivity)
          unfold CmixAD
          have hL32 : 0 ≤ (Lblk : ℝ) * 32 ^ Lblk := by positivity
          have hstep1 := mul_le_mul_of_nonneg_left
            (add_le_add (le_refl (40000 * (d : ℝ) * (CmixDF hd ε * (d : ℝ) ^ Lblk * dpow (d - 1) ((1 - lam) * (unionLenFrom v [γ, a] : ℝ))))) h1) hL32
          linarith [add_le_add hstep1 h2]
        calc _ ≤ |blkA (𝕜 := ℝ) Lblk (fun _ => pN (d - 1)) τ s| *
              (CmixAD hd ε * dpow (d - 1) ((1 - lam) * (unionLenFrom v [γ, a] : ℝ))) :=
            hM.trans (mul_le_mul_of_nonneg_left hM_bound (abs_nonneg _))
          _ = CmixAD hd ε * (|blkA (𝕜 := ℝ) Lblk (fun _ => pN (d - 1)) τ s| *
              dpow (d - 1) ((1 - lam) * (unionLenFrom v [γ, a] : ℝ))) := by ring
          _ ≤ CmixAD hd ε * dpow (d - 1) ((1 - lam) * ((Lblk + unionLenFrom v [γ, a] : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hDP_tot (CmixAD_nonneg hd ε h)

/-- **Block-interior override `nablaQ` (`bC none` vs `bC ov`)** at any regular root `v` of `T0`. -/
theorem nablaQ_bC_none_sub_ov_le {lam : ℝ} (hlam0 : 0 < lam) (hlam_le : lam ≤ dec)
    (h150 : 150 * s₀ ≤ lam * Real.log d)
    (T0 : PTree (d - 1)) (hbal : Balanced 4 T0) (st : Pos (d - 1) → Bool)
    (σu : Bool) (σ : Pos (d - 1) → Bool)
    {a : Pos (d - 1)} {m0 : ℕ} (hm0 : 1 ≤ m0) (hal : a.length = m0 * Lblk)
    (hreg0 : ∀ k < m0, isRegOf Lblk bblk T0 (fun _ => false) (a.take (k * Lblk)) = true)
    {γ : Pos (d - 1)} (hγ : γ ∈ leaves T0) (hnot_aγ : ¬ (a <+: γ))
    (v z' : Pos (d - 1)) (hv : isRegOf Lblk bblk T0 (fun _ => false) v = true)
    (hact : P8.Active (some (a, pN (d - 1))) v) :
    let ov : Option (Pos (d - 1) × ℝ) := some (a, pN (d - 1))
    let st₁ := Function.update st γ true
    let st₀ := Function.update st γ false
    (¬ (v <+: a) →
      bC Lblk (promAt T0 st₁) none σu σ v z' = bC Lblk (promAt T0 st₁) ov σu σ v z' ∧
      bC Lblk (promAt T0 st₀) none σu σ v z' = bC Lblk (promAt T0 st₀) ov σu σ v z') ∧
    (v <+: a →
      |bC Lblk (promAt T0 st₁) none σu σ v z' - bC Lblk (promAt T0 st₁) ov σu σ v z'| ≤
        CdiffBCD hd ε * dpow (d - 1) ((1 - lam) * ((a.length - v.length : ℕ) : ℝ)) ∧
      |bC Lblk (promAt T0 st₀) none σu σ v z' - bC Lblk (promAt T0 st₀) ov σu σ v z'| ≤
        CdiffBCD hd ε * dpow (d - 1) ((1 - lam) * ((a.length - v.length : ℕ) : ℝ)) ∧
      (¬ (v <+: γ) →
        bC Lblk (promAt T0 st₁) none σu σ v z' = bC Lblk (promAt T0 st₀) none σu σ v z' ∧
        bC Lblk (promAt T0 st₁) ov σu σ v z' = bC Lblk (promAt T0 st₀) ov σu σ v z') ∧
      (v <+: γ →
        ‖((bC Lblk (promAt T0 st₁) none σu σ v z' : ℂ) - (bC Lblk (promAt T0 st₀) none σu σ v z' : ℂ)) -
          ((bC Lblk (promAt T0 st₁) ov σu σ v z' : ℂ) - (bC Lblk (promAt T0 st₀) ov σu σ v z' : ℂ))‖ ≤
        CmixBCD hd ε * dpow (d - 1) ((1 - lam) * (unionLenFrom v [γ, a] : ℝ)))) := by
  classical
  dsimp only
  set ov : Option (Pos (d - 1) × ℝ) := some (a, pN (d - 1))
  set st₁ := Function.update st γ true
  set st₀ := Function.update st γ false
  have hcast : d - 1 + 1 = d := by omega
  have hcastR : ((d - 1 + 1 : ℕ) : ℝ) = (d : ℝ) := by exact_mod_cast hcast
  have hd' : 2 ≤ d - 1 + 1 := by omega
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hL1 : 1 ≤ Lblk := le_trans (by decide : 1 ≤ 8) (le_max_left 8 _)
  have hb2 : 2 ≤ bblk := (ConcreteCA1.L.blocks_pos d s₀).2
  have hs0 : 0 < s₀ := D0.small_pos hd h
  have hlam1 : lam ≤ 1 := hlam_le.trans (by
    have hb := beta_le_tiny_log hd ε h
    have hlog := ConcreteCA1.L.log_pos_of_two_le hd
    unfold D8.decay; change D0.beta hd ε / (4 * Real.log d) ≤ 1
    rw [div_le_one (by positivity)]; linarith)
  have hv_dvd : Lblk ∣ v.length := ((mem_regRootsT0_iff hL1 T0 v).mp (isRegOf_mem_regRootsT0 hv)).1
  have ha_dvd : Lblk ∣ a.length := ⟨m0, by rw [hal]; ring⟩
  set τ : Pos (d - 1) → Bool := fun δ => σ (v ++ δ)
  have hreal_bC : ∀ (st' : Pos (d - 1) → Bool) (ov' : Option (Pos (d - 1) × ℝ)),
      (blkC (𝕜 := ℝ) Lblk (fun δ => tf (promAt T0 st') σ ov' (v ++ δ)) τ z' : ℂ) =
      blkC (𝕜 := ℂ) Lblk (fun δ => (tf (promAt T0 st') σ ov' (v ++ δ) : ℂ)) τ z' :=
    fun st' ov' => ((SC.Proj.k1_ofReal (n := d - 1) Lblk _).2.2 τ z').symm
  have hreal_bA : ∀ (st' : Pos (d - 1) → Bool) (ov' : Option (Pos (d - 1) × ℝ)) (s : Pos (d - 1)),
      (blkA (𝕜 := ℝ) Lblk (fun δ => tf (promAt T0 st') σ ov' (v ++ δ)) τ s : ℂ) =
      blkA (𝕜 := ℂ) Lblk (fun δ => (tf (promAt T0 st') σ ov' (v ++ δ) : ℂ)) τ s :=
    fun st' ov' s => ((SC.Proj.k1_ofReal (n := d - 1) Lblk _).2.1 τ s).symm
  have hFree_sub : blkFree Lblk τ ⊆ nodes (PTree.full Lblk : PTree (d - 1)) := Finset.filter_subset _ _
  have hcard_leaves : (leaves (PTree.full Lblk : PTree (d - 1))).card = d ^ Lblk := by
    rw [card_leaves_full, hcast]
  have hdp_L_ge1 : (1 : ℝ) ≤ (d : ℝ) ^ Lblk := one_le_pow₀ (by exact_mod_cast (show 1 ≤ d by omega))
  have h1b_le : ∀ b : Bool, ‖1 - bK (𝕜 := ℂ) b‖ ≤ 1 := fun b => by cases b <;> simp [bK]
  have hbK_le : ∀ b : Bool, ‖bK (𝕜 := ℂ) b‖ ≤ 1 := fun b => by cases b <;> simp [bK]
  constructor
  · intro hnp
    unfold bC
    by_cases hpar : parS σu σ v = true
    · simp [hpar]
    · simp only [hpar, Bool.false_eq_true, ↓reduceIte]
      have hloc : ∀ (st' : Pos (d - 1) → Bool) (δ : Pos (d - 1)), δ.length = Lblk →
          tf (promAt T0 st') σ none (v ++ δ) = tf (promAt T0 st') σ ov (v ++ δ) := fun st' δ hδ =>
        tf_none_eq_ov_shell_of_not_prefix hL1 _ σ ha_dvd hv_dvd hact hnp δ hδ
      have hW_eq : ∀ st' : Pos (d - 1) → Bool,
          (fun I : SCAn.Poisson.hcΩ (tG (d - 1)) (blkFree Lblk τ) =>
            blkW (𝕜 := ℝ) Lblk (fun δ => tf (promAt T0 st') σ none (v ++ δ)) τ I.1) =
          (fun I => blkW (𝕜 := ℝ) Lblk (fun δ => tf (promAt T0 st') σ ov (v ++ δ)) τ I.1) := fun st' => by
        funext I; unfold blkW
        rw [fullV_congr_len Lblk _ _ fun δ hδ => hloc st' δ hδ]
        congr 1; refine Finset.sum_congr rfl fun s hsm => ?_
        have hsl := (SC.Proj.mem_leaves_full Lblk s).mp hsm
        dsimp only
        rw [blkA_congr_shell Lblk _ _ _ s hsl (fun δ hδ => hloc st' δ hδ), hloc st' s hsl]
      unfold blkC; exact ⟨congrArg (fun W => poisC W _ _) (hW_eq st₁), congrArg (fun W => poisC W _ _) (hW_eq st₀)⟩
  · intro hva
    obtain ⟨kv, hkv_len⟩ := hv_dvd
    have hkv_lt : kv < m0 := by
      have hna : ¬ (a <+: v) := fun hp => hact a (pN (d - 1)) rfl hp
      have hlt : v.length < a.length := lt_of_le_of_ne hva.length_le fun he =>
        hna (by rw [List.prefix_iff_eq_take.mp hva, he, List.take_length])
      rw [hkv_len, hal] at hlt; nlinarith only [hlt, hL1]
    have hv_eq : v = a.take (kv * Lblk) := by
      have e := List.prefix_iff_eq_take.mp hva; rw [hkv_len, mul_comm] at e; exact e
    have hS_zero : stopSet Lblk bblk T0 (fun _ => 0) (fun _ => 1) = ∅ := by
      ext p; simp only [stopSet, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro _ _ h10; linarith
    have hf_zero : stoppedFn Lblk bblk T0 (fun _ => 0) (fun _ => 1) = fun _ => false := by
      funext p; simp [stoppedFn, hS_zero]
    have hshort_zero : shortAt bblk T0 (stoppedFn Lblk bblk T0 (fun _ => 0) (fun _ => 1)) = T0 := by
      rw [hf_zero]; exact shortAt_eq_self_of_all_false T0 _ (fun _ => rfl)
    have hs_zero : ∀ u, isRegOf Lblk bblk T0 (stoppedFn Lblk bblk T0 (fun _ => 0) (fun _ => 1)) u = true →
        P8.energy dec (stopSet Lblk bblk T0 (fun _ => 0) (fun _ => 1)) u ≤ 2 := fun u _ => by
      rw [hS_zero]; simp [P8.energy]
    have hw0 : (0 : ℂ) ∈ dom L₀ := by
      refine (P8.dom_tube hd Q ε h).2 ⟨0, le_rfl, zero_le_one, ?_⟩
      simp only [Complex.ofReal_zero, sub_self, norm_zero]
      exact (D0.tube_pos hd ε h).le
    have hv_reg_z : isRegOf Lblk bblk T0 (stoppedFn Lblk bblk T0 (fun _ => 0) (fun _ => 1)) v = true := by
      rw [hf_zero]; exact hv
    have hov_z : OvOK Lblk bblk T0 (stoppedFn Lblk bblk T0 (fun _ => 0) (fun _ => 1)) ov := by
      intro a' pa' heq
      simp only [ov, Option.some.injEq, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      refine ⟨rfl, ⟨m0, hm0, hal, fun k' hk' => ?_⟩⟩
      rw [hf_zero]; exact hreg0 k' hk'
    have hov_none : OvOK Lblk bblk T0 (stoppedFn Lblk bblk T0 (fun _ => 0) (fun _ => 1)) none :=
      fun _ _ he => by cases he
    have hdp_shiftL : ∀ {x y : ℕ}, x ≤ y + Lblk →
        dpow (d - 1) ((1 - lam) * (y : ℝ)) ≤ (d : ℝ) ^ Lblk * dpow (d - 1) ((1 - lam) * (x : ℝ)) := by
      intro x y hxy
      unfold dpow; rw [hcastR, ← Real.rpow_natCast (d : ℝ) Lblk, ← Real.rpow_add hd0]
      apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ d by omega))
      have hxyR : (x : ℝ) ≤ (y : ℝ) + (Lblk : ℝ) := by exact_mod_cast hxy
      nlinarith only [hxyR, hlam0, hlam1]
    have h4le5 : ∀ z : ℂ, InBall (d - 1) (4 * s₀) z → InBall (d - 1) (5 * s₀) z := fun z hz => by
      unfold InBall at hz ⊢; exact hz.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
    have hball_norm_le1 : ∀ z : ℂ, InBall (d - 1) (5 * s₀) z → ‖z‖ ≤ 1 := fun z hz => by
      unfold InBall at hz; rw [hcastR] at hz
      have hp : ‖((pN (d - 1) : ℝ) : ℂ)‖ = 1 / (d : ℝ) := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by unfold pN; positivity)]; unfold pN; rw [hcastR]
      have htri := norm_add_le ((pN (d - 1) : ℝ) : ℂ) (z - ((pN (d - 1) : ℝ) : ℂ))
      rw [add_sub_cancel, hp] at htri
      have h1 : (1 + 5 * s₀) / (d : ℝ) ≤ 1 := by rw [div_le_one hd0]; linarith [five_small_le hd ε, show (2 : ℝ) ≤ d by exact_mod_cast hd]
      linarith [show 1 / (d : ℝ) + 5 * s₀ / (d : ℝ) = (1 + 5 * s₀) / (d : ℝ) by ring]
    unfold bC
    by_cases hpar : parS σu σ v = true
    · simp only [hpar, ↓reduceIte, sub_self, abs_zero, Complex.ofReal_zero, norm_zero]
      exact ⟨mul_nonneg (CdiffBCD_nonneg hd ε) (SC.Proj.dpow_nonneg _ _),
        mul_nonneg (CdiffBCD_nonneg hd ε) (SC.Proj.dpow_nonneg _ _),
        fun _ => ⟨trivial, trivial⟩,
        fun _ => mul_nonneg (CmixBCD_nonneg hd ε h) (SC.Proj.dpow_nonneg _ _)⟩
    · simp only [hpar, Bool.false_eq_true, ↓reduceIte]
      set t₁ : Pos (d - 1) → ℂ := fun δ => (tf (promAt T0 st₁) σ none (v ++ δ) : ℂ)
      set t₀ : Pos (d - 1) → ℂ := fun δ => (tf (promAt T0 st₀) σ none (v ++ δ) : ℂ)
      set u₁ : Pos (d - 1) → ℂ := fun δ => (tf (promAt T0 st₁) σ ov (v ++ δ) : ℂ)
      set u₀ : Pos (d - 1) → ℂ := fun δ => (tf (promAt T0 st₀) σ ov (v ++ δ) : ℂ)
      have hA_le1 : ∀ (st' : Pos (d - 1) → Bool) (ov' : Option (Pos (d - 1) × ℝ)) (s : Pos (d - 1)),
          s ∈ leaves (PTree.full Lblk : PTree (d - 1)) →
          OvOK Lblk bblk T0 (stoppedFn Lblk bblk T0 (fun _ => 0) (fun _ => 1)) ov' →
          P8.Active ov' v →
          ‖blkA (𝕜 := ℂ) Lblk (fun δ => (tf (promAt T0 st') σ ov' (v ++ δ) : ℂ)) τ s‖ ≤ 1 := fun st' ov' s hsm hov' hact' => by
        have hsl := (SC.Proj.mem_leaves_full Lblk s).mp hsm
        have h1 := (z4bA_norm_and_diff_le_of_rate hd Q ε h hlam0 hlam_le h150 T0 (fun _ => 0) (fun _ => 1)
          st' ov' σu σ hs_zero hov' hw0 v s hv_reg_z hact' hsl).2.1
        simp only [bA, hpar, Bool.false_eq_true, ↓reduceIte] at h1
        rw [hreal_bA st' ov' s] at h1
        exact h1.trans ((dpow_mono_le (x := 0) hd' (mul_nonneg (by linarith) (Nat.cast_nonneg _))).trans_eq (by unfold dpow; simp))
      have ht_le1 : ∀ (st' : Pos (d - 1) → Bool) (ov' : Option (Pos (d - 1) × ℝ)) (s : Pos (d - 1)),
          s ∈ leaves (PTree.full Lblk : PTree (d - 1)) →
          OvOK Lblk bblk T0 (stoppedFn Lblk bblk T0 (fun _ => 0) (fun _ => 1)) ov' →
          P8.Active ov' v →
          ‖(tf (promAt T0 st') σ ov' (v ++ s) : ℂ)‖ ≤ 1 := fun st' ov' s hsm hov' hact' => by
        have hsl := (SC.Proj.mem_leaves_full Lblk s).mp hsm
        have hb := (z4f_ball_and_linear_le_of_rate hd Q ε h hlam0 hlam_le h150 T0 (fun _ => 0) (fun _ => 1)
          st' σ ov' hs_zero hov' hw0 v hv_reg_z hact').2.2 0 s (by omega)
        simp only [fullV, List.append_nil] at hb
        exact hball_norm_le1 _ (h4le5 _ hb.2.1)
      have hdiff_st : ∀ (st' : Pos (d - 1) → Bool),
          ‖(blkC (𝕜 := ℝ) Lblk (fun δ => tf (promAt T0 st') σ none (v ++ δ)) τ z' : ℂ) -
            (blkC (𝕜 := ℝ) Lblk (fun δ => tf (promAt T0 st') σ ov (v ++ δ)) τ z' : ℂ)‖ ≤
          CdiffBCD hd ε * dpow (d - 1) ((1 - lam) * ((a.length - v.length : ℕ) : ℝ)) := by
        intro st'
        rw [hreal_bC st' none, hreal_bC st' ov]
        unfold blkC; rw [poisC_sub]
        refine (norm_poisC_le hd ε hFree_sub _ _ z').trans ?_
        have hov' := (tf_none_sub_ov_internal_le hd Q ε h hlam0 hlam_le h150 T0 st' σ hm0 hal hreg0).2 kv hkv_lt
        dsimp only at hov'; rw [← hv_eq] at hov'
        set Da : ℝ := dpow (d - 1) ((1 - lam) * ((a.length - v.length : ℕ) : ℝ))
        have hDa_nn : 0 ≤ Da := SC.Proj.dpow_nonneg _ _
        have hW_le : ∀ I : SCAn.Poisson.hcΩ (tG (d - 1)) (blkFree Lblk τ),
            ‖blkW (𝕜 := ℂ) Lblk (fun δ => (tf (promAt T0 st') σ none (v ++ δ) : ℂ)) τ I.1 -
              blkW (𝕜 := ℂ) Lblk (fun δ => (tf (promAt T0 st') σ ov (v ++ δ) : ℂ)) τ I.1‖ ≤
            (1 + (d : ℝ) ^ Lblk * (2 * CdiffAD hd ε + (d : ℝ) ^ Lblk)) * Da := by
          intro I; unfold blkW
          have hsub2 : ∀ (a₁ a₂ c s₁ s₂ : ℂ), (a₁ - c - s₁) - (a₂ - c - s₂) = (a₁ - a₂) - (s₁ - s₂) :=
            fun _ _ _ _ _ => by ring
          rw [hsub2, ← Finset.sum_sub_distrib]
          refine (norm_sub_le _ _).trans ?_
          have hfv_le : ‖fullV (𝕜 := ℂ) Lblk (fun δ => (tf (promAt T0 st') σ none (v ++ δ) : ℂ)) -
              fullV (𝕜 := ℂ) Lblk (fun δ => (tf (promAt T0 st') σ ov (v ++ δ) : ℂ))‖ ≤ Da := by
            have hfv := (hov' Lblk [] (by simp)).2 (by simpa using hva)
            simp only [List.append_nil] at hfv
            exact hfv.trans (dpow_mono_le hd' (by nlinarith only [hlam0, Nat.cast_nonneg (α := ℝ) (a.length - v.length)]))
          have hsum_le : ‖∑ s ∈ leaves (PTree.full Lblk : PTree (d - 1)),
              (blkA (𝕜 := ℂ) Lblk (fun δ => (tf (promAt T0 st') σ none (v ++ δ) : ℂ)) τ s *
                ((tf (promAt T0 st') σ none (v ++ s) : ℂ) * (1 - bK (parS false (blkSpin Lblk τ I.1) s)) - bK (τ s)) -
               blkA (𝕜 := ℂ) Lblk (fun δ => (tf (promAt T0 st') σ ov (v ++ δ) : ℂ)) τ s *
                ((tf (promAt T0 st') σ ov (v ++ s) : ℂ) * (1 - bK (parS false (blkSpin Lblk τ I.1) s)) - bK (τ s)))‖ ≤
              (d : ℝ) ^ Lblk * (2 * CdiffAD hd ε + (d : ℝ) ^ Lblk) * Da := by
            refine (norm_sum_le _ _).trans ?_
            have hterm : ∀ s ∈ leaves (PTree.full Lblk : PTree (d - 1)),
                ‖blkA (𝕜 := ℂ) Lblk (fun δ => (tf (promAt T0 st') σ none (v ++ δ) : ℂ)) τ s *
                    ((tf (promAt T0 st') σ none (v ++ s) : ℂ) * (1 - bK (parS false (blkSpin Lblk τ I.1) s)) - bK (τ s)) -
                 blkA (𝕜 := ℂ) Lblk (fun δ => (tf (promAt T0 st') σ ov (v ++ δ) : ℂ)) τ s *
                    ((tf (promAt T0 st') σ ov (v ++ s) : ℂ) * (1 - bK (parS false (blkSpin Lblk τ I.1) s)) - bK (τ s))‖ ≤
                (2 * CdiffAD hd ε + (d : ℝ) ^ Lblk) * Da := by
              intro s hsm
              have hsl := (SC.Proj.mem_leaves_full Lblk s).mp hsm
              have hA_d : ‖blkA (𝕜 := ℂ) Lblk (fun δ => (tf (promAt T0 st') σ none (v ++ δ) : ℂ)) τ s -
                  blkA (𝕜 := ℂ) Lblk (fun δ => (tf (promAt T0 st') σ ov (v ++ δ) : ℂ)) τ s‖ ≤ CdiffAD hd ε * Da := by
                have hule : a.length - v.length ≤ unionLenFrom v [v ++ s, a] := by
                  have h1 := length_add_unionLenFrom_eq (List.prefix_append v s) hva
                  have h2 : a.length ≤ unionLen [v ++ s, a] := by
                    have : routeE a ⊆ routeE (v ++ s) ∪ routeE a := Finset.subset_union_right
                    simpa [unionLen, routeE_card] using Finset.card_le_card this
                  omega
                have hdp_u : dpow (d - 1) ((1 - lam) * (unionLenFrom v [v ++ s, a] : ℝ)) ≤ Da :=
                  dpow_mono_le hd' (mul_le_mul_of_nonneg_left (by exact_mod_cast hule) (by linarith))
                have hnb_all := (nablaQ_bA_none_sub_ov_le hd Q ε h hlam0 hlam_le h150 T0 hbal st' σu σ hm0 hal hreg0 hγ hnot_aγ v s hv hact hsl).2 hva
                by_cases hsg : st' γ = true
                · have hnb := hnb_all.1
                  have hu : Function.update st' γ true = st' := by
                    funext p; by_cases hp : p = γ
                    · rw [hp, Function.update_self, hsg]
                    · rw [Function.update_of_ne hp]
                  rw [hu] at hnb; simp only [bA, hpar, Bool.false_eq_true, ↓reduceIte] at hnb
                  rw [← hreal_bA st' none s, ← hreal_bA st' ov s, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
                  exact hnb.trans (mul_le_mul_of_nonneg_left hdp_u (CdiffAD_nonneg hd ε))
                · have hnb := hnb_all.2.1
                  have hu : Function.update st' γ false = st' := by
                    funext p; by_cases hp : p = γ
                    · rw [hp, Function.update_self, Bool.eq_false_iff.mpr hsg]
                    · rw [Function.update_of_ne hp]
                  rw [hu] at hnb; simp only [bA, hpar, Bool.false_eq_true, ↓reduceIte] at hnb
                  rw [← hreal_bA st' none s, ← hreal_bA st' ov s, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
                  exact hnb.trans (mul_le_mul_of_nonneg_left hdp_u (CdiffAD_nonneg hd ε))
              have ht_d : ‖(tf (promAt T0 st') σ none (v ++ s) : ℂ) - (tf (promAt T0 st') σ ov (v ++ s) : ℂ)‖ ≤
                  (d : ℝ) ^ Lblk * Da := by
                by_cases hvs : v ++ s <+: a
                · have h1 := (hov' 0 s (by omega)).2 hvs; simp only [fullV, List.append_nil] at h1
                  exact h1.trans
                    ((dpow_mono_le (x := (1 - lam) * ((a.length - (v ++ s).length : ℕ) : ℝ)) hd'
                      (by nlinarith only [hlam0, Nat.cast_nonneg (α := ℝ) (a.length - (v ++ s).length)])).trans
                    (hdp_shiftL (y := a.length - (v ++ s).length) (by rw [List.length_append, hsl]; omega)))
                · have h1 := (hov' 0 s (by omega)).1 hvs; simp only [fullV, List.append_nil] at h1
                  rw [h1, sub_self, norm_zero]; exact mul_nonneg (pow_nonneg hd0.le _) hDa_nn
              have hA1 := hA_le1 st' none s hsm hov_none (fun _ _ he => by cases he)
              have ht0 := ht_le1 st' ov s hsm hov_z hact
              have hg0 : ‖(tf (promAt T0 st') σ ov (v ++ s) : ℂ) * (1 - bK (parS false (blkSpin Lblk τ I.1) s)) - bK (τ s)‖ ≤ 2 := by
                refine (norm_sub_le _ _).trans ?_; rw [norm_mul]
                have := mul_le_mul ht0 (h1b_le (parS false (blkSpin Lblk τ I.1) s)) (norm_nonneg _) zero_le_one
                linarith [hbK_le (τ s)]
              set A1 := blkA (𝕜 := ℂ) Lblk (fun δ => (tf (promAt T0 st') σ none (v ++ δ) : ℂ)) τ s
              set A0 := blkA (𝕜 := ℂ) Lblk (fun δ => (tf (promAt T0 st') σ ov (v ++ δ) : ℂ)) τ s
              set g1 := (tf (promAt T0 st') σ none (v ++ s) : ℂ) * (1 - bK (parS false (blkSpin Lblk τ I.1) s)) - bK (τ s)
              set g0 := (tf (promAt T0 st') σ ov (v ++ s) : ℂ) * (1 - bK (parS false (blkSpin Lblk τ I.1) s)) - bK (τ s)
              rw [show A1 * g1 - A0 * g0 = (A1 - A0) * g0 + A1 * (g1 - g0) by ring]
              have hgd : ‖g1 - g0‖ ≤ (d : ℝ) ^ Lblk * Da := by
                dsimp only [g1, g0]; rw [show _ - _ = ((tf (promAt T0 st') σ none (v ++ s) : ℂ) - (tf (promAt T0 st') σ ov (v ++ s) : ℂ)) * (1 - bK (parS false (blkSpin Lblk τ I.1) s)) by ring, norm_mul]
                exact (mul_le_mul ht_d (h1b_le _) (norm_nonneg _) (mul_nonneg (pow_nonneg hd0.le _) hDa_nn)).trans_eq (mul_one _)
              refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
              have h1 := mul_le_mul hA_d hg0 (norm_nonneg _) (mul_nonneg (CdiffAD_nonneg hd ε) hDa_nn)
              have h2 := mul_le_mul hA1 hgd (norm_nonneg _) zero_le_one
              linarith
            calc _ ≤ ∑ _s ∈ leaves (PTree.full Lblk : PTree (d - 1)), ((2 * CdiffAD hd ε + (d : ℝ) ^ Lblk) * Da) := Finset.sum_le_sum hterm
              _ = _ := by rw [Finset.sum_const, hcard_leaves, nsmul_eq_mul]; push_cast; ring
          linarith [add_le_add hfv_le hsum_le]
        have hbd := (pi_norm_le_iff_of_nonneg (mul_nonneg (add_nonneg zero_le_one (mul_nonneg (pow_nonneg hd0.le _)
          (add_nonneg (mul_nonneg (by norm_num) (CdiffAD_nonneg hd ε)) (pow_nonneg hd0.le _)))) hDa_nn)).mpr hW_le
        calc _ ≤ 2 * poisMax hd ε * ((1 + (d : ℝ) ^ Lblk * (2 * CdiffAD hd ε + (d : ℝ) ^ Lblk)) * Da) :=
              mul_le_mul_of_nonneg_left hbd (by linarith [poisMax_nonneg hd ε])
          _ = CdiffBCD hd ε * Da := by unfold CdiffBCD; ring
      refine ⟨?_, ?_, ?_, ?_⟩
      · have h1 := hdiff_st st₁; rwa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h1
      · have h0 := hdiff_st st₀; rwa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h0
      · intro hnpγ
        have hfl_n := (z4f_flip_diff_le_of_rate hd Q ε h hlam0 hlam_le h150
          T0 hbal (fun _ => 0) (fun _ => 1) st σ none hs_zero hov_none hw0 (hshort_zero.symm ▸ hγ) v hv_reg_z (fun _ _ he => by cases he)).2
        have hfl_o := (z4f_flip_diff_le_of_rate hd Q ε h hlam0 hlam_le h150
          T0 hbal (fun _ => 0) (fun _ => 1) st σ ov hs_zero hov_z hw0 (hshort_zero.symm ▸ hγ) v hv_reg_z hact).2
        have hloc : ∀ δ : Pos (d - 1), δ.length = Lblk →
            tf (promAt T0 st₁) σ none (v ++ δ) = tf (promAt T0 st₀) σ none (v ++ δ) ∧
            tf (promAt T0 st₁) σ ov (v ++ δ) = tf (promAt T0 st₀) σ ov (v ++ δ) := fun δ hδ => by
          have h1 := (hfl_n 0 δ (by omega)).1 (fun hp => hnpγ ((List.prefix_append v δ).trans hp))
          have h2 := (hfl_o 0 δ (by omega)).1 (fun hp => hnpγ ((List.prefix_append v δ).trans hp))
          simp only [fullV, List.append_nil, Complex.ofReal_inj] at h1 h2
          exact ⟨h1.1, h2.1⟩
        have hW_n : (fun I : SCAn.Poisson.hcΩ (tG (d - 1)) (blkFree Lblk τ) =>
              blkW (𝕜 := ℝ) Lblk (fun δ => tf (promAt T0 st₁) σ none (v ++ δ)) τ I.1) =
            (fun I => blkW (𝕜 := ℝ) Lblk (fun δ => tf (promAt T0 st₀) σ none (v ++ δ)) τ I.1) := by
          funext I; unfold blkW
          rw [fullV_congr_len Lblk _ _ fun δ hδ => (hloc δ hδ).1]
          congr 1; refine Finset.sum_congr rfl fun s hsm => ?_
          have hsl := (SC.Proj.mem_leaves_full Lblk s).mp hsm
          dsimp only
          rw [blkA_congr_shell Lblk _ _ _ s hsl (fun δ hδ => (hloc δ hδ).1), (hloc s hsl).1]
        have hW_o : (fun I : SCAn.Poisson.hcΩ (tG (d - 1)) (blkFree Lblk τ) =>
              blkW (𝕜 := ℝ) Lblk (fun δ => tf (promAt T0 st₁) σ ov (v ++ δ)) τ I.1) =
            (fun I => blkW (𝕜 := ℝ) Lblk (fun δ => tf (promAt T0 st₀) σ ov (v ++ δ)) τ I.1) := by
          funext I; unfold blkW
          rw [fullV_congr_len Lblk _ _ fun δ hδ => (hloc δ hδ).2]
          congr 1; refine Finset.sum_congr rfl fun s hsm => ?_
          have hsl := (SC.Proj.mem_leaves_full Lblk s).mp hsm
          dsimp only
          rw [blkA_congr_shell Lblk _ _ _ s hsl (fun δ hδ => (hloc δ hδ).2), (hloc s hsl).2]
        unfold blkC; exact ⟨congrArg (fun W => poisC W _ _) hW_n, congrArg (fun W => poisC W _ _) hW_o⟩
      · intro hvγ
        rw [hreal_bC st₁ none, hreal_bC st₀ none, hreal_bC st₁ ov, hreal_bC st₀ ov]
        unfold blkC; rw [poisC_sub, poisC_sub, poisC_sub]
        refine (norm_poisC_le hd ε hFree_sub _ _ z').trans ?_
        set Da : ℝ := dpow (d - 1) ((1 - lam) * ((a.length - v.length : ℕ) : ℝ))
        set Dg : ℝ := dpow (d - 1) ((1 - lam) * ((γ.length - v.length : ℕ) : ℝ))
        set Du : ℝ := dpow (d - 1) ((1 - lam) * (unionLenFrom v [γ, a] : ℝ))
        have hDa_nn : 0 ≤ Da := SC.Proj.dpow_nonneg _ _
        have hDg_nn : 0 ≤ Dg := SC.Proj.dpow_nonneg _ _
        have hDu_nn : 0 ≤ Du := SC.Proj.dpow_nonneg _ _
        have hDg_Da : Dg * Da ≤ Du := by
          unfold Dg Da Du; rw [← dpow_add_eq]
          refine dpow_mono_le hd' ?_
          have hR : (unionLenFrom v [γ, a] : ℝ) ≤ ((γ.length - v.length : ℕ) : ℝ) + ((a.length - v.length : ℕ) : ℝ) := by
            exact_mod_cast (unionLenFrom_le_sub_add_sub (v := v) (γ := γ) (y := a))
          nlinarith only [hR, hlam0, hlam1]
        have hov1 := (tf_none_sub_ov_internal_le hd Q ε h hlam0 hlam_le h150 T0 st₁ σ hm0 hal hreg0).2 kv hkv_lt
        have hov0 := (tf_none_sub_ov_internal_le hd Q ε h hlam0 hlam_le h150 T0 st₀ σ hm0 hal hreg0).2 kv hkv_lt
        have hfl_n := (z4f_flip_diff_le_of_rate hd Q ε h hlam0 hlam_le h150
          T0 hbal (fun _ => 0) (fun _ => 1) st σ none hs_zero hov_none hw0 (hshort_zero.symm ▸ hγ) v hv_reg_z (fun _ _ he => by cases he)).2
        have hfl_o := (z4f_flip_diff_le_of_rate hd Q ε h hlam0 hlam_le h150
          T0 hbal (fun _ => 0) (fun _ => 1) st σ ov hs_zero hov_z hw0 (hshort_zero.symm ▸ hγ) v hv_reg_z hact).2
        have hmix_f := nablaQ_tf_none_sub_ov_internal_le hd Q ε h hlam0 hlam_le h150 T0 hbal st σ hm0 hal hreg0 hγ hnot_aγ kv hkv_lt
        dsimp only at hov1 hov0 hmix_f
        rw [← hv_eq] at hov1 hov0 hmix_f
        have hcomm_v : unionLenFrom v [a, γ] = unionLenFrom v [γ, a] := by
          unfold unionLenFrom unionLen; simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Finset.union_empty]
          congr 1; exact Finset.union_comm _ _
        have hW_mix : ∀ I : SCAn.Poisson.hcΩ (tG (d - 1)) (blkFree Lblk τ),
            ‖(blkW (𝕜 := ℂ) Lblk t₁ τ I.1 - blkW (𝕜 := ℂ) Lblk t₀ τ I.1) -
              (blkW (𝕜 := ℂ) Lblk u₁ τ I.1 - blkW (𝕜 := ℂ) Lblk u₀ τ I.1)‖ ≤
            (CmixDF hd ε + (d : ℝ) ^ Lblk *
              (2 * CmixAD hd ε + CmixDF hd ε * (d : ℝ) ^ Lblk +
                2 * CflipA hd ε * (d : ℝ) ^ Lblk +
                2 * CdiffAD hd ε * (CflipF hd ε * (d : ℝ) ^ Lblk))) * Du := by
          intro I; unfold blkW
          have hsub4 : ∀ (a₁ a₀ b₁ b₀ c p₁ p₀ q₁ q₀ : ℂ),
              ((a₁ - c - p₁) - (a₀ - c - p₀)) - ((b₁ - c - q₁) - (b₀ - c - q₀)) =
              ((a₁ - a₀) - (b₁ - b₀)) - ((p₁ - p₀) - (q₁ - q₀)) := fun _ _ _ _ _ _ _ _ _ => by ring
          rw [hsub4, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          refine (norm_sub_le _ _).trans ?_
          have hfv_m : ‖(fullV (𝕜 := ℂ) Lblk t₁ - fullV (𝕜 := ℂ) Lblk t₀) -
              (fullV (𝕜 := ℂ) Lblk u₁ - fullV (𝕜 := ℂ) Lblk u₀)‖ ≤ CmixDF hd ε * Du := by
            have h1 := (hmix_f Lblk [] (by simp)).2 (by simpa using hva) (by simpa using hvγ)
            simp only [List.append_nil, hcomm_v] at h1; exact h1
          have hterm_s : ∀ s ∈ leaves (PTree.full Lblk : PTree (d - 1)),
              ‖(blkA (𝕜 := ℂ) Lblk t₁ τ s * (t₁ s * (1 - bK (parS false (blkSpin Lblk τ I.1) s)) - bK (τ s)) -
                blkA (𝕜 := ℂ) Lblk t₀ τ s * (t₀ s * (1 - bK (parS false (blkSpin Lblk τ I.1) s)) - bK (τ s))) -
               (blkA (𝕜 := ℂ) Lblk u₁ τ s * (u₁ s * (1 - bK (parS false (blkSpin Lblk τ I.1) s)) - bK (τ s)) -
                blkA (𝕜 := ℂ) Lblk u₀ τ s * (u₀ s * (1 - bK (parS false (blkSpin Lblk τ I.1) s)) - bK (τ s)))‖ ≤
              (2 * CmixAD hd ε + CmixDF hd ε * (d : ℝ) ^ Lblk +
                2 * CflipA hd ε * (d : ℝ) ^ Lblk +
                2 * CdiffAD hd ε * (CflipF hd ε * (d : ℝ) ^ Lblk)) * Du := by
            intro s hsm
            have hsl := (SC.Proj.mem_leaves_full Lblk s).mp hsm
            have hnbA := (nablaQ_bA_none_sub_ov_le hd Q ε h hlam0 hlam_le h150 T0 hbal st σu σ hm0 hal hreg0 hγ hnot_aγ v s hv hact hsl).2 hva
            have hule : a.length - v.length ≤ unionLenFrom v [v ++ s, a] := by
              have h1 := length_add_unionLenFrom_eq (List.prefix_append v s) hva
              have h2 : a.length ≤ unionLen [v ++ s, a] := by
                have : routeE a ⊆ routeE (v ++ s) ∪ routeE a := Finset.subset_union_right
                simpa [unionLen, routeE_card] using Finset.card_le_card this
              omega
            have hdp_u : dpow (d - 1) ((1 - lam) * (unionLenFrom v [v ++ s, a] : ℝ)) ≤ Da :=
              dpow_mono_le hd' (mul_le_mul_of_nonneg_left (by exact_mod_cast hule) (by linarith))
            have hA_E1 : ‖blkA (𝕜 := ℂ) Lblk t₁ τ s - blkA (𝕜 := ℂ) Lblk u₁ τ s‖ ≤ CdiffAD hd ε * Da := by
              have h1 := hnbA.1; simp only [bA, hpar, Bool.false_eq_true, ↓reduceIte] at h1
              rw [← hreal_bA st₁ none s, ← hreal_bA st₁ ov s, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
              exact h1.trans (mul_le_mul_of_nonneg_left hdp_u (CdiffAD_nonneg hd ε))
            have hA_E0 : ‖blkA (𝕜 := ℂ) Lblk t₀ τ s - blkA (𝕜 := ℂ) Lblk u₀ τ s‖ ≤ CdiffAD hd ε * Da := by
              have h0 := hnbA.2.1; simp only [bA, hpar, Bool.false_eq_true, ↓reduceIte] at h0
              rw [← hreal_bA st₀ none s, ← hreal_bA st₀ ov s, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
              exact h0.trans (mul_le_mul_of_nonneg_left hdp_u (CdiffAD_nonneg hd ε))
            have hA_D1 : ‖blkA (𝕜 := ℂ) Lblk t₁ τ s - blkA (𝕜 := ℂ) Lblk t₀ τ s‖ ≤ CflipA hd ε * Dg := by
              have h1 := ((nablaQ_z4bA_le_of_rate hd Q ε h hlam0 hlam_le h150 T0 hbal (fun _ => 0) (fun _ => 1)
                st none σu σ hs_zero hov_none hw0 (hshort_zero.symm ▸ hγ) v s hv_reg_z (fun _ _ he => by cases he) hsl).2 hvγ).2.1
              simp only [bA, hpar, Bool.false_eq_true, ↓reduceIte] at h1
              rw [hreal_bA st₁ none s, hreal_bA st₀ none s] at h1
              refine h1.trans (mul_le_mul_of_nonneg_left (dpow_mono_le hd' ?_) (CflipA_nonneg hd ε h))
              have hle : γ.length - v.length ≤ Lblk + (γ.length - v.length) := Nat.le_add_left _ _
              have hleR : ((γ.length - v.length : ℕ) : ℝ) ≤ ((Lblk + (γ.length - v.length) : ℕ) : ℝ) := by exact_mod_cast hle
              nlinarith only [hleR, hlam0, hlam1]
            have hA_D0 : ‖blkA (𝕜 := ℂ) Lblk u₁ τ s - blkA (𝕜 := ℂ) Lblk u₀ τ s‖ ≤ CflipA hd ε * Dg := by
              have h1 := ((nablaQ_z4bA_le_of_rate hd Q ε h hlam0 hlam_le h150 T0 hbal (fun _ => 0) (fun _ => 1)
                st ov σu σ hs_zero hov_z hw0 (hshort_zero.symm ▸ hγ) v s hv_reg_z hact hsl).2 hvγ).2.1
              simp only [bA, hpar, Bool.false_eq_true, ↓reduceIte] at h1
              rw [hreal_bA st₁ ov s, hreal_bA st₀ ov s] at h1
              refine h1.trans (mul_le_mul_of_nonneg_left (dpow_mono_le hd' ?_) (CflipA_nonneg hd ε h))
              have hle : γ.length - v.length ≤ Lblk + (γ.length - v.length) := Nat.le_add_left _ _
              have hleR : ((γ.length - v.length : ℕ) : ℝ) ≤ ((Lblk + (γ.length - v.length) : ℕ) : ℝ) := by exact_mod_cast hle
              nlinarith only [hleR, hlam0, hlam1]
            have hA_M : ‖(blkA (𝕜 := ℂ) Lblk t₁ τ s - blkA (𝕜 := ℂ) Lblk t₀ τ s) -
                (blkA (𝕜 := ℂ) Lblk u₁ τ s - blkA (𝕜 := ℂ) Lblk u₀ τ s)‖ ≤ CmixAD hd ε * Du := by
              have hm := hnbA.2.2.2 hvγ
              simp only [bA, hpar, Bool.false_eq_true, ↓reduceIte] at hm
              rw [hreal_bA st₁ none s, hreal_bA st₀ none s, hreal_bA st₁ ov s, hreal_bA st₀ ov s] at hm
              have hleR : (unionLenFrom v [γ, a] : ℝ) ≤ ((Lblk + unionLenFrom v [γ, a] : ℕ) : ℝ) := by
                exact_mod_cast Nat.le_add_left (unionLenFrom v [γ, a]) Lblk
              exact hm.trans (mul_le_mul_of_nonneg_left (dpow_mono_le hd'
                (mul_le_mul_of_nonneg_left hleR (by linarith))) (CmixAD_nonneg hd ε h))
            have hQA : QuadBound 1 (CdiffAD hd ε * Da) (CflipA hd ε * Dg) (CmixAD hd ε * Du)
                (blkA (𝕜 := ℂ) Lblk t₁ τ s) (blkA (𝕜 := ℂ) Lblk t₀ τ s)
                (blkA (𝕜 := ℂ) Lblk u₁ τ s) (blkA (𝕜 := ℂ) Lblk u₀ τ s) :=
              ⟨zero_le_one, mul_nonneg (CdiffAD_nonneg hd ε) hDa_nn, mul_nonneg (CflipA_nonneg hd ε h) hDg_nn,
               mul_nonneg (CmixAD_nonneg hd ε h) hDu_nn,
               hA_le1 st₁ none s hsm hov_none (fun _ _ he => by cases he),
               hA_le1 st₀ none s hsm hov_none (fun _ _ he => by cases he),
               hA_le1 st₁ ov s hsm hov_z hact, hA_le1 st₀ ov s hsm hov_z hact,
               hA_E1, hA_E0, hA_D1, hA_D0, hA_M⟩
            have ht_E1 : ‖t₁ s - u₁ s‖ ≤ (d : ℝ) ^ Lblk * Da := by
              by_cases hvs : v ++ s <+: a
              · have h1 := (hov1 0 s (by omega)).2 hvs; simp only [fullV, List.append_nil] at h1
                exact h1.trans
                  ((dpow_mono_le (x := (1 - lam) * ((a.length - (v ++ s).length : ℕ) : ℝ)) hd'
                    (by nlinarith only [hlam0, Nat.cast_nonneg (α := ℝ) (a.length - (v ++ s).length)])).trans
                  (hdp_shiftL (y := a.length - (v ++ s).length) (by rw [List.length_append, hsl]; omega)))
              · have h1 := (hov1 0 s (by omega)).1 hvs; simp only [fullV, List.append_nil] at h1
                dsimp only [t₁, u₁]; rw [h1, sub_self, norm_zero]; exact mul_nonneg (pow_nonneg hd0.le _) hDa_nn
            have ht_E0 : ‖t₀ s - u₀ s‖ ≤ (d : ℝ) ^ Lblk * Da := by
              by_cases hvs : v ++ s <+: a
              · have h0 := (hov0 0 s (by omega)).2 hvs; simp only [fullV, List.append_nil] at h0
                exact h0.trans
                  ((dpow_mono_le (x := (1 - lam) * ((a.length - (v ++ s).length : ℕ) : ℝ)) hd'
                    (by nlinarith only [hlam0, Nat.cast_nonneg (α := ℝ) (a.length - (v ++ s).length)])).trans
                  (hdp_shiftL (y := a.length - (v ++ s).length) (by rw [List.length_append, hsl]; omega)))
              · have h0 := (hov0 0 s (by omega)).1 hvs; simp only [fullV, List.append_nil] at h0
                dsimp only [t₀, u₀]; rw [h0, sub_self, norm_zero]; exact mul_nonneg (pow_nonneg hd0.le _) hDa_nn
            have ht_D1 : ‖t₁ s - t₀ s‖ ≤ CflipF hd ε * (d : ℝ) ^ Lblk * Dg := by
              by_cases hvs : v ++ s <+: γ
              · have h1 := ((hfl_n 0 s (by omega)).2 hvs).1; simp only [fullV, List.append_nil] at h1
                have h2 : dpow (d - 1) ((1 - lam / 2) * ((γ.length - (v ++ s).length : ℕ) : ℝ)) ≤ (d : ℝ) ^ Lblk * Dg :=
                  (dpow_mono_le (x := (1 - lam) * ((γ.length - (v ++ s).length : ℕ) : ℝ)) hd'
                    (by nlinarith only [hlam0, Nat.cast_nonneg (α := ℝ) (γ.length - (v ++ s).length)])).trans
                    (hdp_shiftL (y := γ.length - (v ++ s).length) (by rw [List.length_append, hsl]; omega))
                calc _ ≤ CflipF hd ε * ((d : ℝ) ^ Lblk * Dg) := h1.trans (mul_le_mul_of_nonneg_left h2 (CflipF_nonneg hd ε h))
                  _ = _ := by ring
              · have h1 := ((hfl_n 0 s (by omega)).1 hvs).1; simp only [fullV, List.append_nil] at h1
                dsimp only [t₁, t₀]; rw [h1, sub_self, norm_zero]
                exact mul_nonneg (mul_nonneg (CflipF_nonneg hd ε h) (pow_nonneg hd0.le _)) hDg_nn
            have ht_D0 : ‖u₁ s - u₀ s‖ ≤ CflipF hd ε * (d : ℝ) ^ Lblk * Dg := by
              by_cases hvs : v ++ s <+: γ
              · have h1 := ((hfl_o 0 s (by omega)).2 hvs).1; simp only [fullV, List.append_nil] at h1
                have h2 : dpow (d - 1) ((1 - lam / 2) * ((γ.length - (v ++ s).length : ℕ) : ℝ)) ≤ (d : ℝ) ^ Lblk * Dg :=
                  (dpow_mono_le (x := (1 - lam) * ((γ.length - (v ++ s).length : ℕ) : ℝ)) hd'
                    (by nlinarith only [hlam0, Nat.cast_nonneg (α := ℝ) (γ.length - (v ++ s).length)])).trans
                    (hdp_shiftL (y := γ.length - (v ++ s).length) (by rw [List.length_append, hsl]; omega))
                calc _ ≤ CflipF hd ε * ((d : ℝ) ^ Lblk * Dg) := h1.trans (mul_le_mul_of_nonneg_left h2 (CflipF_nonneg hd ε h))
                  _ = _ := by ring
              · have h1 := ((hfl_o 0 s (by omega)).1 hvs).1; simp only [fullV, List.append_nil] at h1
                dsimp only [u₁, u₀]; rw [h1, sub_self, norm_zero]
                exact mul_nonneg (mul_nonneg (CflipF_nonneg hd ε h) (pow_nonneg hd0.le _)) hDg_nn
            have ht_M : ‖(t₁ s - t₀ s) - (u₁ s - u₀ s)‖ ≤ CmixDF hd ε * (d : ℝ) ^ Lblk * Du := by
              by_cases hboth : v ++ s <+: a ∧ v ++ s <+: γ
              · have hm := (hmix_f 0 s (by omega)).2 hboth.1 hboth.2
                simp only [fullV, List.append_nil] at hm
                have hcomm_s : unionLenFrom (v ++ s) [a, γ] = unionLenFrom (v ++ s) [γ, a] := by
                  unfold unionLenFrom unionLen; simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Finset.union_empty]
                  congr 1; exact Finset.union_comm _ _
                have hlen_le : unionLenFrom v [γ, a] ≤ unionLenFrom (v ++ s) [a, γ] + Lblk := by
                  rw [hcomm_s]
                  have h1' := length_add_unionLenFrom_eq hvγ hva
                  have h2' := length_add_unionLenFrom_eq hboth.2 hboth.1
                  rw [List.length_append, hsl] at h2'; omega
                calc _ ≤ CmixDF hd ε * ((d : ℝ) ^ Lblk * Du) :=
                      hm.trans (mul_le_mul_of_nonneg_left (hdp_shiftL hlen_le) (CmixDF_nonneg hd ε h))
                  _ = _ := by ring
              · have h0 := (hmix_f 0 s (by omega)).1 (not_and_or.mp hboth)
                simp only [fullV, List.append_nil] at h0
                dsimp only [t₁, t₀, u₁, u₀]; rw [h0, norm_zero]
                exact mul_nonneg (mul_nonneg (CmixDF_nonneg hd ε h) (pow_nonneg hd0.le _)) hDu_nn
            have hQt : QuadBound 1 ((d : ℝ) ^ Lblk * Da) (CflipF hd ε * (d : ℝ) ^ Lblk * Dg)
                (CmixDF hd ε * (d : ℝ) ^ Lblk * Du) (t₁ s) (t₀ s) (u₁ s) (u₀ s) :=
              ⟨zero_le_one, mul_nonneg (pow_nonneg hd0.le _) hDa_nn,
               mul_nonneg (mul_nonneg (CflipF_nonneg hd ε h) (pow_nonneg hd0.le _)) hDg_nn,
               mul_nonneg (mul_nonneg (CmixDF_nonneg hd ε h) (pow_nonneg hd0.le _)) hDu_nn,
               ht_le1 st₁ none s hsm hov_none (fun _ _ he => by cases he),
               ht_le1 st₀ none s hsm hov_none (fun _ _ he => by cases he),
               ht_le1 st₁ ov s hsm hov_z hact, ht_le1 st₀ ov s hsm hov_z hact,
               ht_E1, ht_E0, ht_D1, ht_D0, ht_M⟩
            set c1 : ℂ := 1 - bK (parS false (blkSpin Lblk τ I.1) s)
            set c2 : ℂ := bK (τ s)
            have hc1 : ‖c1‖ ≤ 1 := h1b_le (parS false (blkSpin Lblk τ I.1) s)
            have hc2 : ‖c2‖ ≤ 1 := hbK_le (τ s)
            have hQg : QuadBound 2 ((d : ℝ) ^ Lblk * Da) (CflipF hd ε * (d : ℝ) ^ Lblk * Dg)
                (CmixDF hd ε * (d : ℝ) ^ Lblk * Du)
                (t₁ s * c1 - c2) (t₀ s * c1 - c2) (u₁ s * c1 - c2) (u₀ s * c1 - c2) := by
              have h1 : QuadBound 2 ((d : ℝ) ^ Lblk * Da) (CflipF hd ε * (d : ℝ) ^ Lblk * Dg)
                  (CmixDF hd ε * (d : ℝ) ^ Lblk * Du)
                  (c1 * t₁ s - c2) (c1 * t₀ s - c2) (c1 * u₁ s - c2) (c1 * u₀ s - c2) :=
                ((hQt.smul c1).sub (QuadBound.const c2)).weaken (by linarith)
                  (by rw [add_zero]; exact mul_le_of_le_one_left (mul_nonneg (pow_nonneg hd0.le _) hDa_nn) hc1)
                  (by rw [add_zero]; exact mul_le_of_le_one_left (mul_nonneg (mul_nonneg (CflipF_nonneg hd ε h) (pow_nonneg hd0.le _)) hDg_nn) hc1)
                  (by rw [add_zero]; exact mul_le_of_le_one_left (mul_nonneg (mul_nonneg (CmixDF_nonneg hd ε h) (pow_nonneg hd0.le _)) hDu_nn) hc1)
              simpa only [mul_comm c1] using h1
            have hQprod := (hQA.mul hQg).hM
            refine hQprod.trans ?_
            have h1 : (CflipA hd ε * Dg) * ((d : ℝ) ^ Lblk * Da) ≤ CflipA hd ε * (d : ℝ) ^ Lblk * Du := by
              calc _ = CflipA hd ε * (d : ℝ) ^ Lblk * (Dg * Da) := by ring
                _ ≤ _ := mul_le_mul_of_nonneg_left hDg_Da (mul_nonneg (CflipA_nonneg hd ε h) (pow_nonneg hd0.le _))
            have h2 : (CdiffAD hd ε * Da) * (CflipF hd ε * (d : ℝ) ^ Lblk * Dg) ≤
                CdiffAD hd ε * (CflipF hd ε * (d : ℝ) ^ Lblk) * Du := by
              calc _ = CdiffAD hd ε * (CflipF hd ε * (d : ℝ) ^ Lblk) * (Dg * Da) := by ring
                _ ≤ _ := mul_le_mul_of_nonneg_left hDg_Da
                    (mul_nonneg (CdiffAD_nonneg hd ε) (mul_nonneg (CflipF_nonneg hd ε h) (pow_nonneg hd0.le _)))
            have hnn1 : 0 ≤ CflipA hd ε * (d : ℝ) ^ Lblk * Du :=
              mul_nonneg (mul_nonneg (CflipA_nonneg hd ε h) (pow_nonneg hd0.le _)) hDu_nn
            have hnn2 : 0 ≤ CdiffAD hd ε * (CflipF hd ε * (d : ℝ) ^ Lblk) * Du :=
              mul_nonneg (mul_nonneg (CdiffAD_nonneg hd ε) (mul_nonneg (CflipF_nonneg hd ε h) (pow_nonneg hd0.le _))) hDu_nn
            linarith
          have hsum_m : ‖∑ s ∈ leaves (PTree.full Lblk : PTree (d - 1)),
              ((blkA (𝕜 := ℂ) Lblk t₁ τ s * (t₁ s * (1 - bK (parS false (blkSpin Lblk τ I.1) s)) - bK (τ s)) -
                blkA (𝕜 := ℂ) Lblk t₀ τ s * (t₀ s * (1 - bK (parS false (blkSpin Lblk τ I.1) s)) - bK (τ s))) -
               (blkA (𝕜 := ℂ) Lblk u₁ τ s * (u₁ s * (1 - bK (parS false (blkSpin Lblk τ I.1) s)) - bK (τ s)) -
                blkA (𝕜 := ℂ) Lblk u₀ τ s * (u₀ s * (1 - bK (parS false (blkSpin Lblk τ I.1) s)) - bK (τ s))))‖ ≤
              (d : ℝ) ^ Lblk * (2 * CmixAD hd ε + CmixDF hd ε * (d : ℝ) ^ Lblk +
                2 * CflipA hd ε * (d : ℝ) ^ Lblk +
                2 * CdiffAD hd ε * (CflipF hd ε * (d : ℝ) ^ Lblk)) * Du := by
            refine (norm_sum_le _ _).trans ?_
            calc _ ≤ ∑ _s ∈ leaves (PTree.full Lblk : PTree (d - 1)),
                  ((2 * CmixAD hd ε + CmixDF hd ε * (d : ℝ) ^ Lblk +
                    2 * CflipA hd ε * (d : ℝ) ^ Lblk +
                    2 * CdiffAD hd ε * (CflipF hd ε * (d : ℝ) ^ Lblk)) * Du) := Finset.sum_le_sum hterm_s
              _ = _ := by rw [Finset.sum_const, hcard_leaves, nsmul_eq_mul]; push_cast; ring
          linarith [add_le_add hfv_m hsum_m]
        have hW_nn : 0 ≤ (CmixDF hd ε + (d : ℝ) ^ Lblk *
            (2 * CmixAD hd ε + CmixDF hd ε * (d : ℝ) ^ Lblk +
              2 * CflipA hd ε * (d : ℝ) ^ Lblk +
              2 * CdiffAD hd ε * (CflipF hd ε * (d : ℝ) ^ Lblk))) * Du := by
          have hCm := CmixDF_nonneg hd ε h; have hCA := CmixAD_nonneg hd ε h
          have hFA := CflipA_nonneg hd ε h; have hDA := CdiffAD_nonneg hd ε; have hCf := CflipF_nonneg hd ε h
          exact mul_nonneg (add_nonneg hCm (mul_nonneg (pow_nonneg hd0.le _)
            (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) hCA) (mul_nonneg hCm (pow_nonneg hd0.le _)))
              (mul_nonneg (mul_nonneg (by norm_num) hFA) (pow_nonneg hd0.le _)))
              (mul_nonneg (mul_nonneg (by norm_num) hDA) (mul_nonneg hCf (pow_nonneg hd0.le _)))))) hDu_nn
        calc _ ≤ 2 * poisMax hd ε * ((CmixDF hd ε + (d : ℝ) ^ Lblk *
              (2 * CmixAD hd ε + CmixDF hd ε * (d : ℝ) ^ Lblk +
                2 * CflipA hd ε * (d : ℝ) ^ Lblk +
                2 * CdiffAD hd ε * (CflipF hd ε * (d : ℝ) ^ Lblk))) * Du) :=
              mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg hW_nn).mpr hW_mix) (by linarith [poisMax_nonneg hd ε])
          _ = CmixBCD hd ε * Du := by unfold CmixBCD; ring

private lemma lC_abs_le_lastMaxD (T : PTree (d - 1)) (r γ : Pos (d - 1))
    (hmx : ((T.sub r).getD PTree.leaf).mx ≤ Blast) (σu : Bool) (σ : Pos (d - 1) → Bool) :
    |lC T σu σ r γ| ≤ lastMax hd ε := by
  unfold lC
  split_ifs
  · simp [lastMax_nonneg hd ε]
  · cases hsub : T.sub r with
    | none => simp [lastMax_nonneg hd ε]
    | some s =>
      rw [hsub, Option.getD_some] at hmx
      exact lastC_abs_le_lastMax hd ε s hmx _ γ

private lemma sub_mem_nodes_of_mem_nodes_appendD {n : ℕ} :
    ∀ (t : PTree n) (u p : Pos n), u ++ p ∈ nodes t → ∃ s, t.sub u = some s ∧ p ∈ nodes s
  | .leaf, _, _, hp => by simp [nodes] at hp
  | .node c, [], p, hp => ⟨.node c, rfl, hp⟩
  | .node c, i :: u', p, hp => by
      simp only [List.cons_append, nodes, Finset.mem_insert, reduceCtorEq, false_or,
        Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, List.cons.injEq] at hp
      obtain ⟨j, q, hq, rfl, rfl⟩ := hp
      exact sub_mem_nodes_of_mem_nodes_appendD (c j) u' p hq

private lemma promAt_sub_le_mxD {n : ℕ} : ∀ (t : PTree n) (st : Pos n → Bool) (u : Pos n) (sa : PTree n),
    (promAt t st).sub u = some sa → ∃ sb, t.sub u = some sb ∧ sa.mx ≤ sb.mx
  | .leaf, _, [], sa, hsa => by
      simp only [promAt, PTree.sub, Option.some.injEq] at hsa; subst hsa
      exact ⟨.leaf, rfl, le_rfl⟩
  | .leaf, _, _ :: _, _, hsa => by simp [promAt, PTree.sub] at hsa
  | .node c, st, u, sa, hsa => by
      unfold promAt at hsa; split_ifs at hsa
      · cases u with
        | nil => simp only [PTree.sub, Option.some.injEq] at hsa; subst hsa; exact ⟨.node c, rfl, Nat.zero_le _⟩
        | cons _ _ => simp [PTree.sub] at hsa
      · cases u with
        | nil =>
          simp only [PTree.sub, Option.some.injEq] at hsa; subst hsa
          refine ⟨.node c, rfl, ?_⟩; simp only [PTree.mx]
          have hch : ∀ i : Fin (n + 1), (promAt (c i) (fun δ => st (i :: δ))).mx ≤ (c i).mx := fun i => by
            obtain ⟨sb, hsb, hle⟩ := promAt_sub_le_mxD (c i) _ [] (promAt (c i) (fun δ => st (i :: δ))) (by cases promAt (c i) _ <;> rfl)
            have hnil : (c i).sub [] = some (c i) := by cases c i <;> rfl
            rw [hnil] at hsb; cases hsb; exact hle
          have := Finset.sup_le fun i (_ : i ∈ Finset.univ) =>
            (hch i).trans (Finset.le_sup (f := fun j => (c j).mx) (Finset.mem_univ i))
          omega
        | cons i u' => exact promAt_sub_le_mxD (c i) _ u' sa hsa

private lemma T0_sub_mx_le_BlastD {T0 : PTree (d - 1)} (hbal : Balanced 4 T0)
    {z : Pos (d - 1)} {m : ℕ} (hmL : m * Lblk ≤ z.length)
    (hreg_lt : ∀ k < m, isRegOf Lblk bblk T0 (fun _ => false) (z.take (k * Lblk)) = true)
    (hnr : isRegOf Lblk bblk T0 (fun _ => false) (z.take (m * Lblk)) = false)
    {s0 : PTree (d - 1)} (hs0 : T0.sub (z.take (m * Lblk)) = some s0) :
    s0.mx ≤ Blast := by
  have hBlast_eq : Blast = 4 * (Lblk + bblk + 1) := rfl
  have hL1 : 1 ≤ Lblk := le_trans (by decide : 1 ≤ 8) (le_max_left 8 _)
  set vm := z.take (m * Lblk)
  have hvm_len : vm.length = m * Lblk := by rw [List.length_take, min_eq_left hmL]
  have hbal_s0 : s0.mx ≤ 4 * s0.mn := (hbal.sub vm hs0).mx_le
  have hmn_lt : s0.mn < Lblk + bblk + 2 := by
    by_contra hge; push Not at hge
    have hvm_regR : vm ∈ regRootsT0 Lblk bblk T0 := by
      rw [mem_regRootsT0_iff hL1 T0 vm]
      refine ⟨⟨m, by rw [hvm_len]; ring⟩, fun k hk => ?_⟩
      rw [hvm_len, Nat.mul_div_cancel _ (by omega)] at hk
      by_cases hkm : k = m
      · subst hkm; rw [← hvm_len, List.take_length]; exact ⟨s0, hs0, hge⟩
      · have hlt : k < m := by omega
        have htake : vm.take (k * Lblk) = z.take (k * Lblk) := by
          dsimp only [vm]; rw [List.take_take, min_eq_left (Nat.mul_le_mul_right Lblk hlt.le)]
        rw [htake]; exact (regRootsT0_sub hL1 (isRegOf_mem_regRootsT0 (hreg_lt k hlt))).2
    have hreg_t : isRegOf Lblk bblk T0 (fun _ => false) vm = true :=
      (isRegOf_false_iff_mem_regRootsT0 T0 vm).mpr hvm_regR
    rw [hnr] at hreg_t; exact Bool.noConfusion hreg_t
  omega

/-- **Unconditional first-difference bound for `k3C none - k3C ov`** whenever `¬ (a <+: z)`
(needs NO `TFeas`!). -/
theorem k3C_none_sub_ov_le_of_rate {lam : ℝ} (hlam0 : 0 < lam) (hlam_le : lam ≤ dec)
    (h150 : 150 * s₀ ≤ lam * Real.log d)
    (T0 : PTree (d - 1)) (hbal : Balanced 4 T0) (st : Pos (d - 1) → Bool)
    (σu : Bool) (σ : Pos (d - 1) → Bool)
    {a : Pos (d - 1)} {m0 : ℕ} (hm0 : 1 ≤ m0) (hal : a.length = m0 * Lblk)
    (hreg0 : ∀ k < m0, isRegOf Lblk bblk T0 (fun _ => false) (a.take (k * Lblk)) = true)
    {γ : Pos (d - 1)} (hγ : γ ∈ leaves T0) (hnot_aγ : ¬ (a <+: γ))
    {z : Pos (d - 1)} (hnot_az : ¬ (a <+: z)) :
    let ov : Option (Pos (d - 1) × ℝ) := some (a, pN (d - 1))
    |k3C Lblk (promAt T0 st) (isRegOf Lblk bblk T0 (fun _ => false)) none σu σ z -
      k3C Lblk (promAt T0 st) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ z| ≤
      CdiffCD hd ε * dpow (d - 1) ((1 - lam) * (unionLen [z, a] : ℝ)) := by
  classical
  dsimp only
  set ov : Option (Pos (d - 1) × ℝ) := some (a, pN (d - 1))
  have hcast : d - 1 + 1 = d := by omega
  have hcastR : ((d - 1 + 1 : ℕ) : ℝ) = (d : ℝ) := by exact_mod_cast hcast
  have hd' : 2 ≤ d - 1 + 1 := by omega
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hL8 : 8 ≤ Lblk := le_max_left 8 _
  have hL1 : 1 ≤ Lblk := by omega
  have hb2 : 2 ≤ bblk := (ConcreteCA1.L.blocks_pos d s₀).2
  have hBlast_eq : Blast = 4 * (Lblk + bblk + 1) := rfl
  have hlam1 : lam ≤ 1 := hlam_le.trans (by
    have hb := beta_le_tiny_log hd ε h
    have hlog := ConcreteCA1.L.log_pos_of_two_le hd
    unfold D8.decay; change D0.beta hd ε / (4 * Real.log d) ≤ 1
    rw [div_le_one (by positivity)]; linarith)
  have hdp_shift : ∀ {x y k : ℕ}, x ≤ y + k →
      dpow (d - 1) ((1 - lam) * (y : ℝ)) ≤ (d : ℝ) ^ k * dpow (d - 1) ((1 - lam) * (x : ℝ)) := by
    intro x y k hxy
    unfold dpow; rw [hcastR, ← Real.rpow_natCast (d : ℝ) k, ← Real.rpow_add hd0]
    apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ d by omega))
    have h1 : (x : ℝ) ≤ (y : ℝ) + (k : ℝ) := by exact_mod_cast hxy
    nlinarith only [h1, hlam0, hlam1]
  have hpow_mono : ∀ {x y : ℕ}, x ≤ y → (d : ℝ) ^ x ≤ (d : ℝ) ^ y := fun hxy =>
    pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ d by omega)) hxy
  by_cases hzn : z ∈ nodes (promAt T0 st)
  · set mMax := z.length / Lblk
    set m := if hex : ∃ k ≤ mMax, isRegOf Lblk bblk T0 (fun _ => false) (z.take (k * Lblk)) = false
             then Nat.find hex else mMax
    have hm_le : m ≤ mMax := by dsimp only [m]; split_ifs with hex; exact (Nat.find_spec hex).1; exact le_rfl
    have hmL_le : m * Lblk ≤ z.length := (Nat.le_div_iff_mul_le (by omega : 0 < Lblk)).mp hm_le
    have hm_le_mL : m ≤ m * Lblk := Nat.le_mul_of_pos_right m (by omega)
    have hreg_lt : ∀ k < m, isRegOf Lblk bblk T0 (fun _ => false) (z.take (k * Lblk)) = true := by
      intro k hk; dsimp only [m] at hk
      by_cases hex : ∃ k' ≤ mMax, isRegOf Lblk bblk T0 (fun _ => false) (z.take (k' * Lblk)) = false
      · rw [dif_pos hex] at hk
        have hne := Nat.find_min hex hk; push Not at hne
        exact Bool.eq_true_of_not_eq_false (hne (hk.le.trans (Nat.find_spec hex).1))
      · rw [dif_neg hex] at hk; push Not at hex
        exact Bool.eq_true_of_not_eq_false (hex k hk.le)
    have hreg_end : isRegOf Lblk bblk T0 (fun _ => false) (z.take (m * Lblk)) = false ∨
        (isRegOf Lblk bblk T0 (fun _ => false) (z.take (m * Lblk)) = true ∧ z.length < m * Lblk + Lblk) := by
      dsimp only [m]
      by_cases hex : ∃ k ≤ mMax, isRegOf Lblk bblk T0 (fun _ => false) (z.take (k * Lblk)) = false
      · rw [dif_pos hex]; exact Or.inl (Nat.find_spec hex).2
      · rw [dif_neg hex]; push Not at hex
        refine Or.inr ⟨Bool.eq_true_of_not_eq_false (hex mMax le_rfl), ?_⟩
        have := Nat.lt_div_mul_add (a := z.length) (b := Lblk) (by omega)
        dsimp only [mMax]; omega
    set vm : Pos (d - 1) := z.take (m * Lblk)
    have hvm_len : vm.length = m * Lblk := by rw [List.length_take, min_eq_left hmL_le]
    have hvm_pre_z : vm <+: z := List.take_prefix _ _
    have hno_ov_hit : ∀ k < m, ov.map Prod.fst ≠ some (z.take ((k + 1) * Lblk)) := fun k _ heq => by
      simp only [ov, Option.map_some, Option.some.injEq] at heq
      exact hnot_az (heq ▸ List.take_prefix _ _)
    have hact_le : ∀ k ≤ m, P8.Active ov (z.take (k * Lblk)) := fun k _ a' pa' heq hpre => by
      simp only [ov, Option.some.injEq, Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
      exact hnot_az (hpre.trans (List.take_prefix _ _))
    have hS_zero : stopSet Lblk bblk T0 (fun _ => 0) (fun _ => 1) = ∅ := by
      ext p; simp only [stopSet, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro _ _ h10; linarith
    have hf_zero : stoppedFn Lblk bblk T0 (fun _ => 0) (fun _ => 1) = fun _ => false := by
      funext p; simp [stoppedFn, hS_zero]
    have hs_zero : ∀ u, isRegOf Lblk bblk T0 (stoppedFn Lblk bblk T0 (fun _ => 0) (fun _ => 1)) u = true →
        P8.energy dec (stopSet Lblk bblk T0 (fun _ => 0) (fun _ => 1)) u ≤ 2 := fun u _ => by
      rw [hS_zero]; simp [P8.energy]
    have hw0 : (0 : ℂ) ∈ dom L₀ := by
      refine (P8.dom_tube hd Q ε h).2 ⟨0, le_rfl, zero_le_one, ?_⟩
      simp only [Complex.ofReal_zero, sub_self, norm_zero]
      exact (D0.tube_pos hd ε h).le
    have hov_z : OvOK Lblk bblk T0 (stoppedFn Lblk bblk T0 (fun _ => 0) (fun _ => 1)) ov := by
      intro a' pa' heq; simp only [ov, Option.some.injEq, Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
      exact ⟨rfl, ⟨m0, hm0, hal, fun k' hk' => by rw [hf_zero]; exact hreg0 k' hk'⟩⟩
    have hov_none : OvOK Lblk bblk T0 (stoppedFn Lblk bblk T0 (fun _ => 0) (fun _ => 1)) none :=
      fun _ _ he => by cases he
    have hst_eq : ∀ b, st γ = b → Function.update st γ b = st := fun b hb => by
      funext p; by_cases hp : p = γ
      · rw [hp, Function.update_self, hb]
      · rw [Function.update_of_ne hp]
    set f₁ : ℕ → ℂ := fun k => (bA Lblk (promAt T0 st) none σu σ (z.take (k * Lblk)) ((z.take ((k + 1) * Lblk)).drop (k * Lblk)) : ℂ)
    set f₀ : ℕ → ℂ := fun k => (bA Lblk (promAt T0 st) ov σu σ (z.take (k * Lblk)) ((z.take ((k + 1) * Lblk)).drop (k * Lblk)) : ℂ)
    set Q₁ : ℂ := ∏ k ∈ range m, f₁ k
    set Q₀ : ℂ := ∏ k ∈ range m, f₀ k
    have hs_len : ∀ k < m, ((z.take ((k + 1) * Lblk)).drop (k * Lblk)).length = Lblk := fun k hk => by
      rw [List.length_drop, List.length_take, min_eq_left (by nlinarith),
        show (k + 1) * Lblk = k * Lblk + Lblk by ring, Nat.add_sub_cancel_left]
    have hvk_app : ∀ k < m, z.take (k * Lblk) ++ (z.take ((k + 1) * Lblk)).drop (k * Lblk) =
        z.take ((k + 1) * Lblk) := fun k _ => by
      have h1 : z.take (k * Lblk) = (z.take ((k + 1) * Lblk)).take (k * Lblk) := by
        rw [List.take_take, min_eq_left (Nat.mul_le_mul_right Lblk (Nat.le_succ k))]
      rw [h1, List.take_append_drop]
    have hnorm : ∀ k < m, ‖f₁ k‖ ≤ dpow (d - 1) ((1 - lam) * (Lblk : ℝ)) ∧ ‖f₀ k‖ ≤ dpow (d - 1) ((1 - lam) * (Lblk : ℝ)) := fun k hk => by
      have h1 := (z4bA_norm_and_diff_le_of_rate hd Q ε h hlam0 hlam_le h150 T0 (fun _ => 0) (fun _ => 1)
        st none σu σ hs_zero hov_none hw0 (z.take (k * Lblk)) _ (by rw [hf_zero]; exact hreg_lt k hk) (fun _ _ he => by cases he) (hs_len k hk)).2.1
      have h0 := (z4bA_norm_and_diff_le_of_rate hd Q ε h hlam0 hlam_le h150 T0 (fun _ => 0) (fun _ => 1)
        st ov σu σ hs_zero hov_z hw0 (z.take (k * Lblk)) _ (by rw [hf_zero]; exact hreg_lt k hk) (hact_le k hk.le) (hs_len k hk)).2.1
      have hle := dpow_mono_le hd' (by nlinarith only [hlam0, Nat.cast_nonneg (α := ℝ) Lblk] : (1 - lam) * (Lblk : ℝ) ≤ (1 - lam / 2) * (Lblk : ℝ))
      exact ⟨h1.trans hle, h0.trans hle⟩
    have hprod_le : ∀ (A : Finset ℕ) (g : ℕ → ℂ), (∀ i ∈ A, i < m ∧ ‖g i‖ ≤ dpow (d - 1) ((1 - lam) * (Lblk : ℝ))) →
        ‖∏ i ∈ A, g i‖ ≤ dpow (d - 1) ((1 - lam) * ((A.card * Lblk : ℕ) : ℝ)) := fun A g hg => by
      calc ‖∏ i ∈ A, g i‖ ≤ ∏ i ∈ A, ‖g i‖ := Finset.norm_prod_le _ _
        _ ≤ ∏ _i ∈ A, dpow (d - 1) ((1 - lam) * (Lblk : ℝ)) := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i hi => (hg i hi).2
        _ = dpow (d - 1) ((1 - lam) * ((A.card * Lblk : ℕ) : ℝ)) := by
            rw [Finset.prod_const, ← dpow_nat_mul_eq]; congr 1; push_cast; ring
    have hQ0_norm : ‖Q₀‖ ≤ dpow (d - 1) ((1 - lam) * (vm.length : ℝ)) := by
      have h1 := hprod_le (range m) f₀ fun i hi => ⟨Finset.mem_range.mp hi, (hnorm i (Finset.mem_range.mp hi)).2⟩
      rwa [Finset.card_range, ← hvm_len] at h1
    have hQ_diff : ‖Q₁ - Q₀‖ ≤
        4 * CdiffAD hd ε * dpow (d - 1) ((1 - lam) * (unionLen [vm, a] : ℝ)) := by
      rw [prod_range_sub_eq_sum m]
      set ca := (routeE vm ∩ routeE a).card
      have hca_le_a : ca ≤ a.length := inter_card_le_right _ _
      have hvk_take : ∀ k ≤ m, vm.take (k * Lblk) = z.take (k * Lblk) := fun k hk => by
        dsimp only [vm]; rw [List.take_take, min_eq_left (Nat.mul_le_mul_right Lblk hk)]
      have hdiff_k : ∀ k < m,
          (¬ (z.take (k * Lblk) <+: a) → f₁ k = f₀ k) ∧
          (z.take (k * Lblk) <+: a →
            ‖f₁ k - f₀ k‖ ≤ CdiffAD hd ε *
              dpow (d - 1) ((1 - lam) * (unionLenFrom (z.take (k * Lblk)) [z.take ((k + 1) * Lblk), a] : ℝ))) := fun k hk => by
        have hnb := nablaQ_bA_none_sub_ov_le hd Q ε h hlam0 hlam_le h150 T0 hbal st σu σ hm0 hal hreg0 hγ hnot_aγ
          (z.take (k * Lblk)) _ (hreg_lt k hk) (hact_le k hk.le) (hs_len k hk)
        constructor
        · intro hnp
          cases hsg : st γ
          · have h0 := (hnb.1 hnp).2; rw [hst_eq false hsg] at h0; exact congrArg Complex.ofReal h0
          · have h1 := (hnb.1 hnp).1; rw [hst_eq true hsg] at h1; exact congrArg Complex.ofReal h1
        · intro hpre
          have hstep_bd : |bA Lblk (promAt T0 st) none σu σ (z.take (k * Lblk)) ((z.take ((k + 1) * Lblk)).drop (k * Lblk)) -
              bA Lblk (promAt T0 st) ov σu σ (z.take (k * Lblk)) ((z.take ((k + 1) * Lblk)).drop (k * Lblk))| ≤
              CdiffAD hd ε * dpow (d - 1) ((1 - lam) * (unionLenFrom (z.take (k * Lblk)) [z.take ((k + 1) * Lblk), a] : ℝ)) := by
            cases hsg : st γ
            · have h0 := (hnb.2 hpre).2.1; rw [hst_eq false hsg, hvk_app k hk] at h0; exact h0
            · have h1 := (hnb.2 hpre).1; rw [hst_eq true hsg, hvk_app k hk] at h1; exact h1
          simpa only [f₁, f₀, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using hstep_bd
      have hfilt : ∑ k ∈ range m, (∏ i ∈ range k, f₁ i) * (f₁ k - f₀ k) * (∏ i ∈ Ico (k + 1) m, f₀ i) =
          ∑ k ∈ (range m).filter (fun k => k * Lblk ≤ ca),
            (∏ i ∈ range k, f₁ i) * (f₁ k - f₀ k) * (∏ i ∈ Ico (k + 1) m, f₀ i) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkm := Finset.mem_range.mp hk
        by_cases hkc : k * Lblk ≤ ca
        · rw [if_pos hkc]
        · rw [if_neg hkc]
          have hnp : ¬ (z.take (k * Lblk) <+: a) := by
            rw [← hvk_take k hkm.le, take_prefix_iff_le_inter vm a (by rw [hvm_len]; exact Nat.mul_le_mul_right Lblk hkm.le)]
            exact hkc
          rw [(hdiff_k k hkm).1 hnp, sub_self, mul_zero, zero_mul]
      rw [hfilt]
      refine (norm_sum_le _ _).trans ?_
      have hterm_k : ∀ k ∈ (range m).filter (fun k => k * Lblk ≤ ca),
          ‖(∏ i ∈ range k, f₁ i) * (f₁ k - f₀ k) * (∏ i ∈ Ico (k + 1) m, f₀ i)‖ ≤
          CdiffAD hd ε * dpow (d - 1) ((1 - lam) * (unionLen [vm, a] : ℝ)) *
            dpow (d - 1) ((1 - lam) * ((ca - (k + 1) * Lblk : ℕ) : ℝ)) := by
        intro k hk
        obtain ⟨hkm', hkc⟩ := Finset.mem_filter.mp hk
        have hkm := Finset.mem_range.mp hkm'
        have hpre : z.take (k * Lblk) <+: a := by
          rw [← hvk_take k hkm.le, take_prefix_iff_le_inter vm a (by rw [hvm_len]; exact Nat.mul_le_mul_right Lblk hkm.le)]
          exact hkc
        have hA := hprod_le (range k) f₁ fun i hi => ⟨(Finset.mem_range.mp hi).trans hkm, (hnorm i ((Finset.mem_range.mp hi).trans hkm)).1⟩
        have hB := hprod_le (Ico (k + 1) m) f₀ fun i hi => ⟨(Finset.mem_Ico.mp hi).2, (hnorm i (Finset.mem_Ico.mp hi).2).2⟩
        rw [Finset.card_range] at hA; rw [Nat.card_Ico] at hB
        have hD := (hdiff_k k hkm).2 hpre
        have hst := unionLen_step_ge_add_tail hkm hmL_le hpre
        change Lblk + (a.length - ca) + (ca - (k + 1) * Lblk) ≤
          unionLenFrom (z.take (k * Lblk)) [z.take ((k + 1) * Lblk), a] at hst
        have hun_eq := unionLen_pair_eq vm a
        rw [hvm_len] at hun_eq
        have hm_split : k * Lblk + (m - (k + 1)) * Lblk + Lblk = m * Lblk := by
          have : k + (m - (k + 1)) + 1 = m := by omega
          calc k * Lblk + (m - (k + 1)) * Lblk + Lblk = (k + (m - (k + 1)) + 1) * Lblk := by ring
            _ = m * Lblk := by rw [this]
        have hexp : unionLen [vm, a] + (ca - (k + 1) * Lblk) ≤
            k * Lblk + unionLenFrom (z.take (k * Lblk)) [z.take ((k + 1) * Lblk), a] + (m - (k + 1)) * Lblk := by
          omega
        rw [norm_mul, norm_mul]
        calc _ ≤ dpow (d - 1) ((1 - lam) * ((k * Lblk : ℕ) : ℝ)) *
              (CdiffAD hd ε * dpow (d - 1) ((1 - lam) * (unionLenFrom (z.take (k * Lblk)) [z.take ((k + 1) * Lblk), a] : ℝ))) *
              dpow (d - 1) ((1 - lam) * (((m - (k + 1)) * Lblk : ℕ) : ℝ)) :=
              mul_le_mul (mul_le_mul hA hD (norm_nonneg _) (SC.Proj.dpow_nonneg _ _)) hB (norm_nonneg _)
                (mul_nonneg (SC.Proj.dpow_nonneg _ _) (mul_nonneg (CdiffAD_nonneg hd ε) (SC.Proj.dpow_nonneg _ _)))
          _ = CdiffAD hd ε * dpow (d - 1) ((1 - lam) * ((k * Lblk +
                unionLenFrom (z.take (k * Lblk)) [z.take ((k + 1) * Lblk), a] + (m - (k + 1)) * Lblk : ℕ) : ℝ)) := by
              rw [mul_left_comm (dpow _ _), mul_assoc (CdiffAD hd ε), ← dpow_add_eq, ← dpow_add_eq]
              congr 2; push_cast; ring
          _ ≤ CdiffAD hd ε * dpow (d - 1) ((1 - lam) * ((unionLen [vm, a] + (ca - (k + 1) * Lblk) : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left (dpow_mono_le hd' (mul_le_mul_of_nonneg_left (by exact_mod_cast hexp) (by linarith)))
                (CdiffAD_nonneg hd ε)
          _ = _ := by rw [mul_assoc, ← dpow_add_eq]; congr 2; push_cast; ring
      calc _ ≤ ∑ k ∈ (range m).filter (fun k => k * Lblk ≤ ca),
              (CdiffAD hd ε * dpow (d - 1) ((1 - lam) * (unionLen [vm, a] : ℝ)) *
                dpow (d - 1) ((1 - lam) * ((ca - (k + 1) * Lblk : ℕ) : ℝ))) := Finset.sum_le_sum hterm_k
        _ = CdiffAD hd ε * dpow (d - 1) ((1 - lam) * (unionLen [vm, a] : ℝ)) *
              ∑ k ∈ (range m).filter (fun k => k * Lblk ≤ ca),
                dpow (d - 1) ((1 - lam) * ((ca - (k + 1) * Lblk : ℕ) : ℝ)) := by rw [← Finset.mul_sum]
        _ ≤ CdiffAD hd ε * dpow (d - 1) ((1 - lam) * (unionLen [vm, a] : ℝ)) * 4 :=
              mul_le_mul_of_nonneg_left (sum_geom_dpow_shift_le hd Q ε h hlam_le hL1 m ca)
                (mul_nonneg (CdiffAD_nonneg hd ε) (SC.Proj.dpow_nonneg _ _))
        _ = 4 * CdiffAD hd ε * dpow (d - 1) ((1 - lam) * (unionLen [vm, a] : ℝ)) := by ring
    obtain ⟨fm, hfm⟩ : ∃ fm, z.length + 1 - m = fm + 1 := ⟨z.length + 1 - m - 1, by omega⟩
    have hsp_none : (k3C Lblk (promAt T0 st) (isRegOf Lblk bblk T0 (fun _ => false)) none σu σ z : ℂ) =
        Q₁ * (expC Lblk (promAt T0 st) (isRegOf Lblk bblk T0 (fun _ => false)) none σu σ (fm + 1) vm z : ℂ) := by
      unfold k3C; rw [if_pos hzn]
      have h1 := expC_split_regular hd ε (promAt T0 st) (isRegOf Lblk bblk T0 (fun _ => false))
        none σu σ z m (z.length + 1) 0 (Nat.zero_le _) hmL_le (by omega)
        (fun k _ hk => hreg_lt k hk) (fun _ _ _ he => by cases he)
      simp only [zero_mul, List.take_zero, Nat.sub_zero, Nat.Ico_zero_eq_range, hfm] at h1
      rw [h1, Complex.ofReal_mul, Complex.ofReal_prod]
    have hsp_ov : (k3C Lblk (promAt T0 st) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ z : ℂ) =
        Q₀ * (expC Lblk (promAt T0 st) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ (fm + 1) vm z : ℂ) := by
      unfold k3C; rw [if_pos hzn]
      have h1 := expC_split_regular hd ε (promAt T0 st) (isRegOf Lblk bblk T0 (fun _ => false))
        ov σu σ z m (z.length + 1) 0 (Nat.zero_le _) hmL_le (by omega)
        (fun k _ hk => hreg_lt k hk) (fun k _ hk => hno_ov_hit k hk)
      simp only [zero_mul, List.take_zero, Nat.sub_zero, Nat.Ico_zero_eq_range, hfm] at h1
      rw [h1, Complex.ofReal_mul, Complex.ofReal_prod]
    rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, hsp_none, hsp_ov]
    rcases hreg_end with hnr | ⟨hreg_vm, hlt_vm⟩
    · -- Branch A: `isRegOf (fun _ => false) vm = false` ⇒ identical `lC` tail!
      have hsub_mx : ((promAt T0 st).sub vm |>.getD PTree.leaf).mx ≤ Blast := by
        cases ha : (promAt T0 st).sub vm with
        | none => simp
        | some sa =>
          obtain ⟨sb, hsb, hle⟩ := promAt_sub_le_mxD T0 st vm sa ha
          have hmxB := T0_sub_mx_le_BlastD hd ε hbal hmL_le hreg_lt hnr hsb
          simp only [Option.getD_some]; omega
      have hz_le : z.length ≤ vm.length + Blast := by
        have happ : vm ++ z.drop (m * Lblk) = z := List.take_append_drop _ _
        obtain ⟨sa, hsa, hmem_sa⟩ := sub_mem_nodes_of_mem_nodes_appendD (promAt T0 st) vm (z.drop (m * Lblk)) (happ.symm ▸ hzn)
        have hlt_sa := length_lt_mx_of_mem_nodes hmem_sa
        rw [hsa, Option.getD_some] at hsub_mx; rw [List.length_drop] at hlt_sa; omega
      have hL_norm : ‖(lC (promAt T0 st) σu σ vm (z.drop (m * Lblk)) : ℂ)‖ ≤ lastMax hd ε := by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact lC_abs_le_lastMaxD hd ε _ vm _ hsub_mx σu σ
      have he1 : (expC Lblk (promAt T0 st) (isRegOf Lblk bblk T0 (fun _ => false)) none σu σ (fm + 1) vm z : ℂ) =
          (lC (promAt T0 st) σu σ vm (z.drop (m * Lblk)) : ℂ) := by
        rw [expC, if_pos hvm_pre_z, if_neg (by rw [hnr]; simp), hvm_len]
      have he0 : (expC Lblk (promAt T0 st) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ (fm + 1) vm z : ℂ) =
          (lC (promAt T0 st) σu σ vm (z.drop (m * Lblk)) : ℂ) := by
        rw [expC, if_pos hvm_pre_z, if_neg (by rw [hnr]; simp), hvm_len]
      rw [he1, he0, ← sub_mul, norm_mul]
      have hun_le : unionLen [z, a] ≤ unionLen [vm, a] + Blast := by
        have := unionLen_pair_le_take_add_sub (γ := a) hvm_pre_z; omega
      have hc_le : 4 * CdiffAD hd ε * lastMax hd ε * (d : ℝ) ^ Blast ≤ CdiffCD hd ε := by
        unfold CdiffCD
        have h1 : lastMax hd ε ≤ max (CbC hd ε) (lastMax hd ε) := le_max_right _ _
        have h2 : (d : ℝ) ^ Blast ≤ (d : ℝ) ^ (3 * Blast) := hpow_mono (by omega)
        calc 4 * CdiffAD hd ε * lastMax hd ε * (d : ℝ) ^ Blast
            ≤ 4 * CdiffAD hd ε * max (CbC hd ε) (lastMax hd ε) * (d : ℝ) ^ (3 * Blast) :=
              mul_le_mul (mul_le_mul_of_nonneg_left h1 (by linarith [CdiffAD_nonneg hd ε])) h2
                (pow_nonneg hd0.le _) (mul_nonneg (by linarith [CdiffAD_nonneg hd ε]) (le_trans (CbC_nonneg hd ε) (le_max_left _ _)))
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (CdiffBCD_nonneg hd ε)) (pow_nonneg hd0.le _)
      calc _ ≤ (4 * CdiffAD hd ε * dpow (d - 1) ((1 - lam) * (unionLen [vm, a] : ℝ))) * lastMax hd ε :=
            mul_le_mul hQ_diff hL_norm (norm_nonneg _) (mul_nonneg (by linarith [CdiffAD_nonneg hd ε]) (SC.Proj.dpow_nonneg _ _))
        _ ≤ 4 * CdiffAD hd ε * lastMax hd ε * ((d : ℝ) ^ Blast * dpow (d - 1) ((1 - lam) * (unionLen [z, a] : ℝ))) := by
            rw [mul_right_comm]; exact mul_le_mul_of_nonneg_left (hdp_shift hun_le)
              (mul_nonneg (by linarith [CdiffAD_nonneg hd ε]) (lastMax_nonneg hd ε))
        _ = (4 * CdiffAD hd ε * lastMax hd ε * (d : ℝ) ^ Blast) * dpow (d - 1) ((1 - lam) * (unionLen [z, a] : ℝ)) := by ring
        _ ≤ CdiffCD hd ε * dpow (d - 1) ((1 - lam) * (unionLen [z, a] : ℝ)) :=
            mul_le_mul_of_nonneg_right hc_le (SC.Proj.dpow_nonneg _ _)
    · -- Branch B: `isRegOf (fun _ => false) vm = true` and `z.length < m * Lblk + Lblk`
      set c₁ : ℂ := (bC Lblk (promAt T0 st) none σu σ vm (z.drop (m * Lblk)) : ℂ)
      set c₀ : ℂ := (bC Lblk (promAt T0 st) ov σu σ vm (z.drop (m * Lblk)) : ℂ)
      have he1 : (expC Lblk (promAt T0 st) (isRegOf Lblk bblk T0 (fun _ => false)) none σu σ (fm + 1) vm z : ℂ) = c₁ := by
        rw [expC, if_pos hvm_pre_z, if_pos hreg_vm, if_pos (by rw [hvm_len]; exact hlt_vm), hvm_len]
      have he0 : (expC Lblk (promAt T0 st) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ (fm + 1) vm z : ℂ) = c₀ := by
        rw [expC, if_pos hvm_pre_z, if_pos hreg_vm, if_pos (by rw [hvm_len]; exact hlt_vm), hvm_len]
      rw [he1, he0, show Q₁ * c₁ - Q₀ * c₀ = (Q₁ - Q₀) * c₁ + Q₀ * (c₁ - c₀) by ring]
      have hc1_n : ‖c₁‖ ≤ CbC hd ε :=
        (z4bC_norm_and_diff_le_of_rate hd Q ε h hlam0 hlam_le h150 T0 (fun _ => 0) (fun _ => 1)
          st none σu σ hs_zero hov_none hw0 vm (z.drop (m * Lblk)) (by rw [hf_zero]; exact hreg_vm)
          (fun _ _ he => by cases he) (by rw [List.length_drop]; omega)).2.1
      have hnbC := nablaQ_bC_none_sub_ov_le hd Q ε h hlam0 hlam_le h150 T0 hbal st σu σ hm0 hal hreg0 hγ hnot_aγ
        vm (z.drop (m * Lblk)) hreg_vm (hact_le m le_rfl)
      have hun_le : unionLen [z, a] ≤ unionLen [vm, a] + Lblk := by
        have := unionLen_pair_le_take_add_sub (γ := a) hvm_pre_z; omega
      have hT1 : ‖(Q₁ - Q₀) * c₁‖ ≤
          4 * CdiffAD hd ε * CbC hd ε * (d : ℝ) ^ Lblk * dpow (d - 1) ((1 - lam) * (unionLen [z, a] : ℝ)) := by
        rw [norm_mul]
        calc _ ≤ (4 * CdiffAD hd ε * dpow (d - 1) ((1 - lam) * (unionLen [vm, a] : ℝ))) * CbC hd ε :=
              mul_le_mul hQ_diff hc1_n (norm_nonneg _) (mul_nonneg (by linarith [CdiffAD_nonneg hd ε]) (SC.Proj.dpow_nonneg _ _))
          _ ≤ 4 * CdiffAD hd ε * CbC hd ε * ((d : ℝ) ^ Lblk * dpow (d - 1) ((1 - lam) * (unionLen [z, a] : ℝ))) := by
              rw [mul_right_comm]; exact mul_le_mul_of_nonneg_left (hdp_shift hun_le)
                (mul_nonneg (by linarith [CdiffAD_nonneg hd ε]) (CbC_nonneg hd ε))
          _ = _ := by ring
      have hT2 : ‖Q₀ * (c₁ - c₀)‖ ≤
          CdiffBCD hd ε * (d : ℝ) ^ Lblk * dpow (d - 1) ((1 - lam) * (unionLen [z, a] : ℝ)) := by
        by_cases hvma : vm <+: a
        · rw [norm_mul]
          have hc_diff : ‖c₁ - c₀‖ ≤ CdiffBCD hd ε * dpow (d - 1) ((1 - lam) * ((a.length - vm.length : ℕ) : ℝ)) := by
            have hstep_bd : |bC Lblk (promAt T0 st) none σu σ vm (z.drop (m * Lblk)) -
                bC Lblk (promAt T0 st) ov σu σ vm (z.drop (m * Lblk))| ≤
                CdiffBCD hd ε * dpow (d - 1) ((1 - lam) * ((a.length - vm.length : ℕ) : ℝ)) := by
              cases hsg : st γ
              · have h0 := (hnbC.2 hvma).2.1; rwa [hst_eq false hsg] at h0
              · have h1 := (hnbC.2 hvma).1; rwa [hst_eq true hsg] at h1
            simpa only [c₁, c₀, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using hstep_bd
          have hadd : vm.length + (a.length - vm.length) = unionLen [vm, a] := by
            have hu := unionLen_pair_eq vm a
            have hi : (routeE vm ∩ routeE a).card = vm.length :=
              le_antisymm (inter_card_le_left _ _) ((take_prefix_iff_le_inter vm a le_rfl).mp (by simpa using hvma))
            have hle := hvma.length_le; omega
          calc _ ≤ dpow (d - 1) ((1 - lam) * (vm.length : ℝ)) *
                (CdiffBCD hd ε * dpow (d - 1) ((1 - lam) * ((a.length - vm.length : ℕ) : ℝ))) :=
                mul_le_mul hQ0_norm hc_diff (norm_nonneg _) (SC.Proj.dpow_nonneg _ _)
            _ = CdiffBCD hd ε * dpow (d - 1) ((1 - lam) * (unionLen [vm, a] : ℝ)) := by
                rw [← mul_assoc, mul_comm (dpow _ _) (CdiffBCD hd ε), mul_assoc, ← dpow_add_eq, ← hadd]
                congr 2; push_cast; ring
            _ ≤ CdiffBCD hd ε * ((d : ℝ) ^ Lblk * dpow (d - 1) ((1 - lam) * (unionLen [z, a] : ℝ))) :=
                mul_le_mul_of_nonneg_left (hdp_shift hun_le) (CdiffBCD_nonneg hd ε)
            _ = _ := by ring
        · have heq : c₁ = c₀ := by
            cases hsg : st γ
            · have h0 := (hnbC.1 hvma).2; rw [hst_eq false hsg] at h0; exact congrArg Complex.ofReal h0
            · have h1 := (hnbC.1 hvma).1; rw [hst_eq true hsg] at h1; exact congrArg Complex.ofReal h1
          rw [heq, sub_self, mul_zero, norm_zero]
          exact mul_nonneg (mul_nonneg (CdiffBCD_nonneg hd ε) (pow_nonneg hd0.le _)) (SC.Proj.dpow_nonneg _ _)
      have hc_le : (4 * CdiffAD hd ε * CbC hd ε + CdiffBCD hd ε) * (d : ℝ) ^ Lblk ≤ CdiffCD hd ε := by
        unfold CdiffCD
        have h1 : CbC hd ε ≤ max (CbC hd ε) (lastMax hd ε) := le_max_left _ _
        have h2 : (d : ℝ) ^ Lblk ≤ (d : ℝ) ^ (3 * Blast) := hpow_mono (by omega)
        have h3 : 4 * CdiffAD hd ε * CbC hd ε + CdiffBCD hd ε ≤
            4 * CdiffAD hd ε * max (CbC hd ε) (lastMax hd ε) + CdiffBCD hd ε := by
          have := CdiffAD_nonneg hd ε; nlinarith [h1]
        have hnn : 0 ≤ 4 * CdiffAD hd ε * CbC hd ε + CdiffBCD hd ε :=
          add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (CdiffAD_nonneg hd ε)) (CbC_nonneg hd ε)) (CdiffBCD_nonneg hd ε)
        exact mul_le_mul h3 h2 (pow_nonneg hd0.le _) (by linarith)
      calc _ ≤ (4 * CdiffAD hd ε * CbC hd ε + CdiffBCD hd ε) * (d : ℝ) ^ Lblk *
            dpow (d - 1) ((1 - lam) * (unionLen [z, a] : ℝ)) := by linarith [(norm_add_le _ _).trans (add_le_add hT1 hT2)]
        _ ≤ CdiffCD hd ε * dpow (d - 1) ((1 - lam) * (unionLen [z, a] : ℝ)) :=
            mul_le_mul_of_nonneg_right hc_le (SC.Proj.dpow_nonneg _ _)
  · unfold k3C; rw [if_neg hzn, if_neg hzn, sub_self, abs_zero]
    exact mul_nonneg (CdiffCD_nonneg hd ε) (SC.Proj.dpow_nonneg _ _)

end OverrideBlkAndRoute

end CritFPTAS.CA1V2J.P16.altAgyR2
end
