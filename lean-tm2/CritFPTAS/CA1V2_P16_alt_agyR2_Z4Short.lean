import CritFPTAS.CA1V2_P16_alt_agyR2_Z4Bounds
import CritFPTAS.CA1V2_P16_alt_agyR2_Demand

/-!
# CA-1 v2, P16 (`altAgyR2`). `epsZ8` parameters and linear-in-`energy` `(Z4)` bounds for `.stop` and `z4C`/`z4DO_K`/`z4DO_Delta`

Builds on `Z4Bounds` and `Demand` to prove, at the exact installed `D0` parameters
(`Lblk = D0.len`, `bblk = bblkT`, on ALL of `dom L₀`) and at ANY rate `lam ∈ (0, dec]` with
`150 * s₀ ≤ lam * log d` (and in particular at `lam = epsZ8`):
1. **Exact `(Z2)`/`(Z8)`/`(Z9)`/`(Z10)` parameter inequalities**: defines `aZ2`, `etaZ8`,
   `decRate`, `epsZ8` and verifies `0 < epsZ8 ≤ dec / 2`, `150 * s₀ ≤ epsZ8 * log d`,
   `2 * epsZ8 * log d ≤ etaZ8 = aZ2 / 4`, `D0.deltaZ1 ≤ GeomG2.delta0 CmT`, and
   `dec * log d + 2 * aZ2 * Cp < SCGeom.gammaG1 CmT / 128 * log d`.
2. **`.stop` `.z4` linear bounds**: `z4DO_U_linear_le_of_rate`, `unitChange_stop_linear_le_of_rate`,
   `entryTotal_stop_z4_linear_le_of_rate`, and `entryTotal_stop_z4_eq_zero_large_g` (via
   `SCShort.switch_vanish`).
3. **Uniform `(d, ε)` `poisMax`/`lastMax` bounds and linear `z4bC`/`z4C`/`z4DO_K`/`z4DO_Delta`
   bounds**: `z4bC_norm_and_diff_le_of_rate`, `z4C_norm_and_diff_le_of_rate`,
   `z4DO_K_linear_le_of_rate`, `z4DO_Delta_linear_le_of_rate`, and `z4DO_Delta_eq_zero_large_g`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.altAgyR2

open Finset AH ReadoutAsm CA2 SC.Phi SC.Proj SCShort
open Probe2Layout Probe2Layout.PTree

set_option maxHeartbeats 800000
set_option maxRecDepth 2048

/-! ## 1. Exact `(Z2)`/`(Z8)`/`(Z9)`/`(Z10)` rate parameters (`aZ2`, `etaZ8`, `epsZ8`) -/

section Z8Params

variable {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)

lemma decRate_eq {m : ℕ} (Q : Quadrature d m) :
    decRate hd ε = D8.decay (plan hd Q ε h) := rfl

lemma etaZ8_pos : 0 < etaZ8 hd ε := by
  unfold etaZ8; linarith [aZ2_pos hd ε]

include h in
lemma epsZ8_pos : 0 < epsZ8 hd ε := by
  have hlog := ConcreteCA1.L.log_pos_of_two_le hd
  exact lt_min (by linarith [decRate_pos hd ε h]) (div_pos (etaZ8_pos hd ε) (by positivity))

lemma epsZ8_le_decRate_half : epsZ8 hd ε ≤ decRate hd ε / 2 := min_le_left _ _

include h in
lemma epsZ8_le_decRate : epsZ8 hd ε ≤ decRate hd ε :=
  (epsZ8_le_decRate_half hd ε).trans (by linarith [decRate_pos hd ε h])

lemma two_epsZ8_log_le_etaZ8 : 2 * epsZ8 hd ε * Real.log d ≤ etaZ8 hd ε := by
  have hlog := ConcreteCA1.L.log_pos_of_two_le hd
  have h1 : epsZ8 hd ε ≤ etaZ8 hd ε / (6 * Real.log d) := min_le_right _ _
  have h2 : epsZ8 hd ε * Real.log d ≤ etaZ8 hd ε / 6 := by
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  linarith [etaZ8_pos hd ε]

include h in
/-- Crucial rate admissibility: `150 * D0.small hd ε ≤ epsZ8 hd ε * log d`, so EVERY
`Z4Linear` / `Z4Bounds` / `Z4Short` theorem applies directly at `lam = epsZ8 hd ε`. -/
lemma small_150_le_epsZ8_log : 150 * D0.small hd ε ≤ epsZ8 hd ε * Real.log d := by
  have hlog := ConcreteCA1.L.log_pos_of_two_le hd
  have hbeta := D0.beta_pos hd h
  have hcp97 : (97 : ℝ) ≤ (D0.cap hd ε : ℝ) := by exact_mod_cast D0.cap_ge hd ε
  have hcp0 : (0 : ℝ) < (D0.cap hd ε : ℝ) := by linarith
  have hcp1 : (D0.cap hd ε : ℝ) ≤ (D0.cap hd ε : ℝ) + 1 := by linarith
  unfold epsZ8
  rw [min_mul_of_nonneg _ _ hlog.le]
  refine le_min ?_ ?_
  · -- Branch 1: `150 * s₀ ≤ (decRate / 2) * log d = beta / 8`
    have hrhs : decRate hd ε / 2 * Real.log d = D0.beta hd ε / 8 := by
      unfold decRate; field_simp [hlog.ne']; ring
    rw [hrhs]
    have hs : D0.small hd ε ≤ D0.beta hd ε / (64 * 98) :=
      div_le_div_of_nonneg_left hbeta.le (by positivity) (by linarith)
    linarith
  · -- Branch 2: `150 * s₀ ≤ (etaZ8 / (6 log d)) * log d = log d / (9600000 * Cp)`
    have hrhs : etaZ8 hd ε / (6 * Real.log d) * Real.log d =
        Real.log d / (9600000 * (D0.cap hd ε : ℝ)) := by
      unfold etaZ8 aZ2; field_simp [hlog.ne', hcp0.ne']; ring
    rw [hrhs]
    have hb_tiny := beta_le_tiny_log hd ε h
    have hs_le : D0.small hd ε ≤ D0.beta hd ε / (64 * (D0.cap hd ε : ℝ)) :=
      div_le_div_of_nonneg_left hbeta.le (by positivity) (by linarith)
    calc 150 * D0.small hd ε
        ≤ 150 * (D0.beta hd ε / (64 * (D0.cap hd ε : ℝ))) :=
          mul_le_mul_of_nonneg_left hs_le (by norm_num)
      _ ≤ 150 * ((Real.log d / (10 ^ 12 : ℝ)) / (64 * (D0.cap hd ε : ℝ))) := by
          gcongr
      _ = (150 / (64 * (10 ^ 12 : ℝ))) * (Real.log d / (D0.cap hd ε : ℝ)) := by ring
      _ ≤ (1 / 9600000) * (Real.log d / (D0.cap hd ε : ℝ)) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = Real.log d / (9600000 * (D0.cap hd ε : ℝ)) := by ring

include h in
lemma alphaK5T_ge_one_sub_rate {lam : ℝ} (h150 : 150 * D0.small hd ε ≤ lam * Real.log d) :
    1 - lam ≤ ConcreteCA1.L.alphaK5T d (D0.small hd ε) := by
  have hlog := ConcreteCA1.L.log_pos_of_two_le hd
  have hs0 := D0.small_pos hd h
  unfold ConcreteCA1.L.alphaK5T
  have hdiv : D0.small hd ε / (4 * Real.log d) ≤ lam := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  linarith

end Z8Params

/-! ## 2. `.stop` `.z4` linear-in-`energy` bounds (`z4DO_U`) -/

section StopZ4

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
local notation "L₀" => (plan hd Q ε h)
local notation "s₀" => (D0.small hd ε)
local notation "Lblk" => (D0.len d (D0.small hd ε))
local notation "bblk" => (ConcreteCA1.L.bblkT d (D0.small hd ε))
local notation "Bbuf" => (D0.buffer d (D0.small hd ε))
local notation "dec" => (D8.decay L₀)

/-- Relationship between `k4case2` on `stopped` and on `False`. -/
lemma k4case2_orig_of_eq {n L b B : ℕ} {ω : ℝ} {g : ℕ} {T0 : PTree n}
    {J : ℕ → Fin (n + 1)} {stopped : Pos n → Bool} :
    (SC.Phi.K4.k4case2 L b B ω g T0 J (fun p => stopped p = true) = .a →
      SC.Phi.K4.k4case2 L b B ω g T0 J (fun _ => False) = .a) ∧
    (SC.Phi.K4.k4case2 L b B ω g T0 J (fun p => stopped p = true) = .b →
      SC.Phi.K4.k4case2 L b B ω g T0 J (fun _ => False) = .b) ∧
    (SC.Phi.K4.k4case2 L b B ω g T0 J (fun p => stopped p = true) = .d →
      SC.Phi.K4.k4case2 L b B ω g T0 J (fun _ => False) = .c ∧
      ∃ k ≤ la L (lamK ω g B) / L, stopped (SC.Phi.K4.chainPath J (k * L)) = true) ∧
    (SC.Phi.K4.k4case2 L b B ω g T0 J (fun p => stopped p = true) = .c →
      SC.Phi.K4.k4case2 L b B ω g T0 J (fun _ => False) = .c) := by
  unfold SC.Phi.K4.k4case2
  dsimp only
  split_ifs with h1 h2 h3 <;> simp_all

lemma abs_one_sub_bv (σu : Bool) : |1 - bv σu| ≤ 1 := by
  cases σu <;> simp [bv]

lemma abs_yT_pN {n : ℕ} (hd : 2 ≤ n + 1) (σu : Bool) (σ : Pos n → Bool) (a : Pos n) :
    |yT (pN n) σu σ a| ≤ 1 := by
  have hd2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hd
  have hp0 : 0 ≤ pN n := by unfold pN; positivity
  have hp1 : pN n ≤ 1 := by unfold pN; rw [div_le_one (by linarith)]; linarith
  unfold yT
  cases hp : parS σu σ a <;> cases hs : σ a <;> simp [bv, sp, hs] <;>
    rw [abs_le] <;> constructor <;> linarith

/-- Along an `m0`-block regular chain `a` of `T0`, overriding `tf` at `a` to `pN` perturbs
`tf (promAt T0 st) σ` at `[]` by at most `dpow (d - 1) ((1 - lam / 2) * |a|)`. -/
lemma tf_none_sub_ov_le_of_rate {lam : ℝ} (hlam0 : 0 < lam) (hlam_le : lam ≤ dec)
    (h150 : 150 * s₀ ≤ lam * Real.log d)
    (T0 : PTree (d - 1)) (st σ : Pos (d - 1) → Bool)
    (a : Pos (d - 1)) (m0 : ℕ) (hal : a.length = m0 * Lblk)
    (hreg0 : ∀ k < m0, isRegOf Lblk bblk T0 (fun _ => false) (a.take (k * Lblk)) = true) :
    let ov : Option (Pos (d - 1) × ℝ) := some (a, pN (d - 1))
    |tf (promAt T0 st) σ none [] - tf (promAt T0 st) σ ov []| ≤
      dpow (d - 1) ((1 - lam / 2) * (a.length : ℝ)) := by
  dsimp only
  set ov : Option (Pos (d - 1) × ℝ) := some (a, pN (d - 1))
  set T := promAt T0 st
  have hcast : d - 1 + 1 = d := by omega
  have hcastR : ((d - 1 + 1 : ℕ) : ℝ) = (d : ℝ) := by exact_mod_cast hcast
  have hd' : 2 ≤ d - 1 + 1 := by omega
  have hL8 : 8 ≤ Lblk := le_max_left 8 _
  have hL1 : 1 ≤ Lblk := by omega
  have hb2 : 2 ≤ bblk := (ConcreteCA1.L.blocks_pos d s₀).2
  have hs0_pos : 0 < s₀ := D0.small_pos hd h
  have hlog : 0 < Real.log d := ConcreteCA1.L.log_pos_of_two_le hd
  have h5s : 5 * s₀ ≤ 1 / 100 := five_small_le hd ε
  -- Helper: `tf T σ none (v ++ s)` and `tf T σ ov (v ++ s)` agree when `v ++ s` is not a prefix of `a`.
  have hnot_pre : ∀ (k : ℕ), k < m0 → ∀ s : Pos (d - 1), s.length = Lblk →
      a.take (k * Lblk) ++ s ≠ a.take ((k + 1) * Lblk) →
      tf T σ none (a.take (k * Lblk) ++ s) = tf T σ ov (a.take (k * Lblk) ++ s) := by
    intro k hk s hs hne
    have hv_len : (a.take (k * Lblk)).length = k * Lblk := by
      rw [List.length_take, hal, min_eq_left (Nat.mul_le_mul_right Lblk hk.le)]
    have hlen_u : (a.take (k * Lblk) ++ s).length = (k + 1) * Lblk := by
      rw [List.length_append, hv_len, hs]; ring
    have hnot : ¬ (a.take (k * Lblk) ++ s <+: a) := by
      intro hpre
      apply hne
      have e := List.prefix_iff_eq_take.mp hpre
      rw [hlen_u] at e
      exact e
    have hnot2 : ¬ (a <+: a.take (k * Lblk) ++ s) := by
      intro hpre
      have hle := hpre.length_le
      rw [hal, hlen_u] at hle
      have hkm : (k + 1) * Lblk ≤ m0 * Lblk := Nat.mul_le_mul_right Lblk hk
      have heq_len : a.length = (a.take (k * Lblk) ++ s).length := by omega
      have e := List.prefix_iff_eq_take.mp hpre
      rw [heq_len, List.take_length] at e
      exact hnot (e ▸ List.prefix_rfl)
    have hcut_sub : ∀ (t : PTree (d - 1)) (u p : Pos (d - 1)),
        ¬ (u <+: p) → ¬ (p <+: u) →
        (cutAt t p).sub u = t.sub u ∧
          ∀ δ, u ++ δ ≠ p := by
      intro t u
      induction t generalizing u with
      | leaf =>
        intro p h1 h2
        refine ⟨?_, fun δ he => h1 ⟨δ, he⟩⟩
        cases p with
        | nil => exact (h2 (List.nil_prefix)).elim
        | cons _ _ => rfl
      | node c ih =>
        intro p h1 h2
        cases p with
        | nil => exact (h2 (List.nil_prefix)).elim
        | cons j p' =>
          cases u with
          | nil => exact (h1 (List.nil_prefix)).elim
          | cons i u' =>
            by_cases hij : i = j
            · subst hij
              simp only [cutAt, PTree.sub, ↓reduceIte]
              have h1' : ¬ (u' <+: p') := fun h => h1 (by simpa using h)
              have h2' : ¬ (p' <+: u') := fun h => h2 (by simpa using h)
              obtain ⟨hs', hd'⟩ := ih i u' p' h1' h2'
              exact ⟨hs', fun δ he => hd' δ (by simpa using he)⟩
            · simp only [cutAt, PTree.sub, if_neg hij]
              exact ⟨trivial, fun δ he => hij (by simpa using congrArg List.head? he)⟩
    obtain ⟨hsub_eq, hne_desc⟩ := hcut_sub T (a.take (k * Lblk) ++ s) a hnot hnot2
    simp only [tf, tv, tvO, ov]
    unfold Bridge.occ
    rw [hsub_eq]
    cases hs_opt : T.sub (a.take (k * Lblk) ++ s) with
    | none => rfl
    | some su =>
      have hval_congr : ∀ (t' : PTree (d - 1)) (f₁ f₂ : Pos (d - 1) → ℝ),
          (∀ δ ∈ leaves t', f₁ δ = f₂ δ) → Bridge.val t' f₁ = Bridge.val t' f₂ := by
        intro t'
        induction t' with
        | leaf => intro f₁ f₂ hf; exact hf [] (by simp [leaves])
        | node c ih =>
          intro f₁ f₂ hf
          have hch : ∀ i : Fin (d - 1 + 1),
              Bridge.val (c i) (fun δ => f₁ (i :: δ)) = Bridge.val (c i) (fun δ => f₂ (i :: δ)) :=
            fun i => ih i _ _ fun δ hδ => hf (i :: δ) (by
              simp only [leaves, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
              exact ⟨i, δ, hδ, rfl⟩)
          simp only [Bridge.val, hch]
      exact hval_congr su _ _ fun δ _ => by
        dsimp only
        rw [if_neg (hne_desc δ)]
  -- Contraction factor per block of length `Lblk`
  have hstep_rate : (Real.exp (6 * (5 * s₀)) / (d : ℝ)) ^ Lblk ≤
      dpow (d - 1) ((1 - lam / 2) * (Lblk : ℝ)) := by
    have hstep := step_contraction_le_of_rate hd ε h h150
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    have hpow_lam : (d : ℝ) ^ (-lam) = Real.exp (-(lam * Real.log d)) := by
      rw [Real.rpow_def_of_pos hd0]; congr 1; ring
    have hexp_30 : Real.exp (30 * s₀) ≤ Real.exp (lam * Real.log d / 2) := by
      have hmul : Real.exp (30 * s₀ - lam * Real.log d) ≤ Real.exp (-(4 * lam * Real.log d) / 5) := by
        rw [Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg, ← hpow_lam]
        simpa [neg_mul] using hstep
      have hlin := Real.exp_le_exp.mp hmul
      exact Real.exp_le_exp.mpr (by linarith [mul_pos hlam0 hlog])
    have hexp_le : Real.exp (6 * (5 * s₀)) / (d : ℝ) ≤ (d : ℝ) ^ (-(1 - lam / 2)) := by
      rw [show (6 : ℝ) * (5 * s₀) = 30 * s₀ by ring]
      rw [Real.rpow_def_of_pos hd0]
      have hd_eq : (d : ℝ) = Real.exp (Real.log d) := (Real.exp_log hd0).symm
      rw [div_eq_mul_inv, show (d : ℝ)⁻¹ = Real.exp (-Real.log d) by rw [Real.exp_neg, ← hd_eq]]
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hlin := Real.exp_le_exp.mp hexp_30
      linarith
    have hpow := pow_le_pow_left₀ (by positivity) hexp_le Lblk
    calc (Real.exp (6 * (5 * s₀)) / (d : ℝ)) ^ Lblk
        ≤ ((d : ℝ) ^ (-(1 - lam / 2))) ^ Lblk := hpow
      _ = dpow (d - 1) ((1 - lam / 2) * (Lblk : ℝ)) := by
          unfold dpow
          rw [hcastR, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          congr 1; ring
  -- Helper zero-stopping setup for `shell_sandB` and `z4f_ball_and_linear_le_of_rate`
  have hS_zero : stopSet Lblk bblk T0 (fun _ => 0) (fun _ => 1) = ∅ := by
    ext p; simp only [stopSet, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro _ _ h10; linarith
  have hf_zero : stoppedFn Lblk bblk T0 (fun _ => 0) (fun _ => 1) = fun _ => false := by
    funext p; unfold stoppedFn; rw [hS_zero]; simp
  have hs_zero : ∀ u, isRegOf Lblk bblk T0 (stoppedFn Lblk bblk T0 (fun _ => 0) (fun _ => 1)) u = true →
      P8.energy dec (stopSet Lblk bblk T0 (fun _ => 0) (fun _ => 1)) u ≤ 2 := by
    intro u _; rw [hS_zero]; simp [P8.energy]
  have hw0 : (0 : ℂ) ∈ dom L₀ := by
    have ht0 : (0 : ℂ) ∈ InterpLog.tube (L₀).K.rv :=
      ⟨0, le_rfl, zero_le_one, by simp only [Complex.ofReal_zero, sub_self, norm_zero]; exact (D0.tube_pos hd ε h).le⟩
    exact (P8.dom_tube hd Q ε h).2 ht0
  -- Reverse induction on `k` from `m0` down to `0`
  suffices hrev : ∀ j ≤ m0,
      |tf T σ none (a.take ((m0 - j) * Lblk)) - tf T σ ov (a.take ((m0 - j) * Lblk))| ≤
        dpow (d - 1) ((1 - lam / 2) * ((j * Lblk : ℕ) : ℝ)) by
    have h0 := hrev m0 le_rfl
    simpa [hal] using h0
  intro j
  induction j with
  | zero =>
    intro _
    have hdp0 : dpow (d - 1) 0 = 1 := by unfold dpow; simp
    simp only [Nat.sub_zero, ← hal, List.take_length, zero_mul, Nat.cast_zero, mul_zero, hdp0]
    have h1 : 0 ≤ tf T σ none a ∧ tf T σ none a ≤ 1 := by
      simp only [tf, tv]
      exact Bridge.occ_mem hd' T (fun p => by unfold sp bv; split_ifs <;> norm_num) a
    have h2 : 0 ≤ tf T σ ov a ∧ tf T σ ov a ≤ 1 := by
      simp only [tf, tvO, ov]
      refine Bridge.occ_mem hd' (cutAt T a) (fun p => ?_) a
      split_ifs
      · have hd2 : (2 : ℝ) ≤ ((d - 1 + 1 : ℕ) : ℝ) := by exact_mod_cast hd'
        unfold pN; exact ⟨by positivity, (div_le_one (by linarith)).2 (by linarith)⟩
      · unfold sp bv; split_ifs <;> norm_num
    rw [abs_le]; constructor <;> linarith
  | succ j ih =>
    intro hj
    set k := m0 - (j + 1)
    have hkm : k < m0 := by omega
    have hk1 : k + 1 = m0 - j := by omega
    set v := a.take (k * Lblk)
    have hv_reg0 : isRegOf Lblk bblk T0 (fun _ => false) v = true := hreg0 k hkm
    have hv_reg_z : isRegOf Lblk bblk T0
        (stoppedFn Lblk bblk T0 (fun _ => 0) (fun _ => 1)) v = true := by
      rw [hf_zero]; exact hv_reg0
    have hv_len : v.length = k * Lblk := by
      rw [List.length_take, hal, min_eq_left (Nat.mul_le_mul_right Lblk hkm.le)]
    have hact_v : P8.Active ov v := by
      intro a' pa' heq hpre
      simp only [ov, Option.some.injEq, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      have hle := hpre.length_le; rw [hal, hv_len] at hle
      have : k * Lblk < m0 * Lblk := Nat.mul_lt_mul_of_pos_right hkm (by omega)
      omega
    have hnb_v : NotBelowOv ov v := fun a' pa' he hpre => hact_v a' pa' he hpre.1
    have hap_v : P8.Layout.Apart ov v := fun a' pa' he heq => hact_v a' pa' he (heq ▸ List.prefix_rfl)
    have hov_z : OvOK Lblk bblk T0 (stoppedFn Lblk bblk T0 (fun _ => 0) (fun _ => 1)) ov := by
      intro a' pa' heq
      simp only [ov, Option.some.injEq, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      refine ⟨rfl, ⟨m0, by omega, hal, fun k' hk' => ?_⟩⟩
      rw [hf_zero]; exact hreg0 k' hk'
    have hov_none : OvOK Lblk bblk T0 (stoppedFn Lblk bblk T0 (fun _ => 0) (fun _ => 1)) none :=
      fun _ _ he => by cases he
    have hact_none : P8.Active (none : Option (Pos (d - 1) × ℝ)) v := fun _ _ he => by cases he
    have hnb_none : NotBelowOv (none : Option (Pos (d - 1) × ℝ)) v := fun _ _ he => by cases he
    have hap_none : P8.Layout.Apart (none : Option (Pos (d - 1) × ℝ)) v := fun _ _ he => by cases he
    -- Expand both `tf T σ none v` and `tf T σ ov v` as `fullV Lblk` via `shell_sandB`
    have hexp_none : (tf T σ none v : ℂ) =
        fullV (𝕜 := ℂ) Lblk (fun s => (tf T σ none (v ++ s) : ℂ)) := by
      rw [(SC.Proj.k1_ofReal (n := d - 1) Lblk _).1]
      congr 1
      exact (shell_sandB hd' hL1 hb2 T0 (fun _ => 0) (fun _ => 1) st σ none
        hov_none v hv_reg_z hnb_none hap_none).2.1
    have hexp_ov : (tf T σ ov v : ℂ) =
        fullV (𝕜 := ℂ) Lblk (fun s => (tf T σ ov (v ++ s) : ℂ)) := by
      rw [(SC.Proj.k1_ofReal (n := d - 1) Lblk _).1]
      congr 1
      exact (shell_sandB hd' hL1 hb2 T0 (fun _ => 0) (fun _ => 1) st σ ov
        hov_z v hv_reg_z hnb_v hap_v).2.1
    -- Both interior `fullV k` trees lie in `InBall (d - 1) (5 * s₀)` via `z4f_ball_and_linear_le_of_rate`
    have hbl_none := (z4f_ball_and_linear_le_of_rate hd Q ε h hlam0 hlam_le h150
      T0 (fun _ => 0) (fun _ => 1) st σ none hs_zero hov_none hw0 v hv_reg_z hact_none).2.2
    have hbl_ov := (z4f_ball_and_linear_le_of_rate hd Q ε h hlam0 hlam_le h150
      T0 (fun _ => 0) (fun _ => 1) st σ ov hs_zero hov_z hw0 v hv_reg_z hact_v).2.2
    have h4le5 : ∀ z : ℂ, InBall (d - 1) (4 * s₀) z → InBall (d - 1) (5 * s₀) z := by
      intro z hz; unfold InBall at hz ⊢
      exact hz.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
    have hlip := fullV_lip_ball hd' (by linarith : 0 ≤ 5 * s₀) h5s Lblk
      (fun s => (tf T σ none (v ++ s) : ℂ)) (fun s => (tf T σ ov (v ++ s) : ℂ))
      (fun k' p hp => ⟨by simpa [List.append_assoc] using h4le5 _ (hbl_none k' p hp).2.1,
        by simpa [List.append_assoc] using h4le5 _ (hbl_ov k' p hp).2.1⟩)
    rw [← hexp_none, ← hexp_ov, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      hcastR] at hlip
    set s0 : Pos (d - 1) := (a.take ((k + 1) * Lblk)).drop (k * Lblk)
    have hs0_len : s0.length = Lblk := by
      have hle : (k + 1) * Lblk ≤ m0 * Lblk := Nat.mul_le_mul_right Lblk hkm
      rw [List.length_drop, List.length_take, hal, min_eq_left hle,
        Nat.add_mul, one_mul, Nat.add_sub_cancel_left]
    have hs0_mem : s0 ∈ leaves (PTree.full Lblk : PTree (d - 1)) := by
      rwa [SC.Proj.mem_leaves_full]
    have hvs0 : v ++ s0 = a.take ((k + 1) * Lblk) := by
      have h1 : v = (a.take ((k + 1) * Lblk)).take (k * Lblk) := by
        rw [List.take_take, min_eq_left (Nat.mul_le_mul_right Lblk (Nat.le_succ k))]
      rw [h1, List.take_append_drop]
    have hsum_eq : ∑ s ∈ leaves (PTree.full Lblk : PTree (d - 1)),
        ‖(tf T σ none (v ++ s) : ℂ) - (tf T σ ov (v ++ s) : ℂ)‖ =
        |tf T σ none (a.take ((k + 1) * Lblk)) - tf T σ ov (a.take ((k + 1) * Lblk))| := by
      rw [Finset.sum_eq_single_of_mem s0 hs0_mem]
      · rw [hvs0, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      · intro s hs hne
        have hsl : s.length = Lblk := (SC.Proj.mem_leaves_full Lblk s).mp hs
        have hvs_ne : v ++ s ≠ a.take ((k + 1) * Lblk) := fun he => by
          apply hne
          have h2 : v ++ s = v ++ s0 := he.trans hvs0.symm
          exact List.append_cancel_left h2
        rw [hnot_pre k hkm s hsl hvs_ne, sub_self, norm_zero]
    rw [hsum_eq, hk1] at hlip
    calc |tf T σ none v - tf T σ ov v|
        ≤ (Real.exp (6 * (5 * s₀)) / (d : ℝ)) ^ Lblk *
            |tf T σ none (a.take ((m0 - j) * Lblk)) - tf T σ ov (a.take ((m0 - j) * Lblk))| := hlip
      _ ≤ dpow (d - 1) ((1 - lam / 2) * (Lblk : ℝ)) *
            dpow (d - 1) ((1 - lam / 2) * ((j * Lblk : ℕ) : ℝ)) :=
          mul_le_mul hstep_rate (ih (by omega)) (abs_nonneg _) (SC.Proj.dpow_nonneg _ _)
      _ = dpow (d - 1) ((1 - lam / 2) * (((j + 1) * Lblk : ℕ) : ℝ)) := by
          rw [← dpow_add_eq]; congr 1; push_cast; ring

set_option maxHeartbeats 1300000 in
/-- **Exact linear-in-`energy` bound for `z4DO_U`** on ALL of `dom L₀` at any rate `lam ∈ (0, dec]`
with `150 * s₀ ≤ lam * log d`, covering all 4 cases of `k4case2` (`.a`, `.b`, `.c`, `.d`). -/
theorem z4DO_U_linear_le_of_rate {lam : ℝ} (hlam0 : 0 < lam) (hlam_le : lam ≤ dec)
    (h150 : 150 * s₀ ≤ lam * Real.log d) (ω : ℝ)
    (T0 : PTree (d - 1)) (W θ : Pos (d - 1) → ℝ)
    (J : ℕ → Fin (d - 1 + 1)) (st : Pos (d - 1) → Bool)
    (σu : Bool) (σ : Pos (d - 1) → Bool) (g : ℕ)
    (hs : ∀ v, isRegOf Lblk bblk T0 (stoppedFn Lblk bblk T0 W θ) v = true →
      P8.energy dec (stopSet Lblk bblk T0 W θ) v ≤ 2)
    {w : ℂ} (hw : w ∈ dom L₀) :
    ‖SCShort.z4DO_U Lblk bblk Bbuf ω g T0 J (stoppedFn Lblk bblk T0 W θ) st σu σ w‖ ≤
      6913 * P8.energy lam (stopSet Lblk bblk T0 W θ) [] := by
  classical
  set f := stoppedFn Lblk bblk T0 W θ
  set S := stopSet Lblk bblk T0 W θ
  have hd' : 2 ≤ d - 1 + 1 := by omega
  have hcastR : ((d - 1 + 1 : ℕ) : ℝ) = (d : ℝ) := by exact_mod_cast (show d - 1 + 1 = d by omega)
  have hL1 : 1 ≤ Lblk := le_trans (by decide : 1 ≤ 8) (le_max_left 8 _)
  have hs0_pos : 0 < s₀ := D0.small_pos hd h
  have hs0_le1 : s₀ ≤ 1 := by
    have := five_small_le hd ε; linarith
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hE_eq : P8.energy lam S [] = ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (y.length : ℝ)) := by
    unfold P8.energy dpow
    rw [Finset.filter_true_of_mem (fun y _ => List.nil_prefix)]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [List.length_nil, Nat.sub_zero]
    congr 1; ring
  have hE_nn : 0 ≤ P8.energy lam S [] := P8.energy_nn _ _ _
  unfold SCShort.z4DO_U SCShort.z4U SCShort.z4UOrig SC.Proj.k4U
  cases hc : SC.Phi.K4.k4case2 Lblk bblk Bbuf ω g T0 J (fun p => f p = true) with
  | a =>
    have hc0 := k4case2_orig_of_eq.1 hc
    rw [hc0]
    simp only [yT, parS, ↓reduceIte]
    have hsub : (z4f Lblk bblk T0 f st none σ w [] * ((1 - bv σu : ℝ) : ℂ) - (sp σ [] : ℂ)) -
        ((tv (promAt T0 st) σ [] * (1 - bv σu) - sp σ [] : ℝ) : ℂ) =
        SCShort.z4DO_f Lblk bblk T0 f st σ w * ((1 - bv σu : ℝ) : ℂ) := by
      unfold SCShort.z4DO_f tf; push_cast; ring
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hf_le := z4DO_f_linear_le_of_rate hd Q ε h hlam0 hlam_le h150 T0 W θ st σ hs hw
    calc _ ≤ ((9 * s₀ / (d : ℝ)) * P8.energy lam S []) * 1 :=
          mul_le_mul hf_le (abs_one_sub_bv σu) (abs_nonneg _) (by positivity)
      _ ≤ 6913 * P8.energy lam S [] := by
          rw [mul_one]
          refine mul_le_mul_of_nonneg_right ?_ hE_nn
          have : 9 * s₀ / (d : ℝ) ≤ 9 := by
            rw [div_le_iff₀ (by linarith)]; nlinarith
          linarith
  | b =>
    have hc0 := k4case2_orig_of_eq.2.1 hc
    rw [hc0]; simp only [Complex.ofReal_zero, sub_self, norm_zero]
    positivity
  | c =>
    have hc0 := k4case2_orig_of_eq.2.2.2 hc
    rw [hc0]
    set a := k4a Lblk Bbuf ω g J
    set ov : Option (Pos (d - 1) × ℝ) := some (a, pN (d - 1))
    have hReach : Reach Lblk (isRegOf Lblk bblk T0 f) a := SC.Proj.k4c_reach hL1 hc
    obtain ⟨m0, hm1, hal, hreg⟩ := hReach
    have hpf : (fun p : Pos (d - 1) => (false : Bool) = true) = fun _ => False := by
      funext p; simp
    have hReach0 : Reach Lblk (isRegOf Lblk bblk T0 (fun _ => false)) a :=
      SC.Proj.k4c_reach hL1 (by rw [hpf]; exact hc0)
    obtain ⟨m1, _, hal1, hreg0⟩ := hReach0
    have hm_eq : m1 = m0 := Nat.eq_of_mul_eq_mul_right (by omega) (hal1.symm.trans hal)
    rw [hm_eq] at hreg0
    have hov : OvOK Lblk bblk T0 f ov := fun a' pa' heq => by
      simp only [ov, Option.some.injEq, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      exact ⟨rfl, ⟨m0, hm1, hal, hreg⟩⟩
    have hact_k : ∀ k < m0, P8.Active ov (a.take (k * Lblk)) := by
      intro k hk a' pa' heq
      simp only [ov, Option.some.injEq, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      intro hpre
      have hle := hpre.length_le
      have hkl : (a.take (k * Lblk)).length = k * Lblk := by
        rw [List.length_take, hal, min_eq_left (Nat.mul_le_mul_right Lblk hk.le)]
      rw [hal, hkl] at hle
      have : k * Lblk < m0 * Lblk := Nat.mul_lt_mul_of_pos_right hk (by omega)
      omega
    have hreg_nil : isRegOf Lblk bblk T0 f [] = true := by
      simpa using hreg 0 (by omega)
    have hact_nil : P8.Active ov [] := by simpa using hact_k 0 (by omega)
    have hsplit :
        ((z4f Lblk bblk T0 f st none σ w [] - z4f Lblk bblk T0 f st ov σ w []) *
            ((1 - bv σu : ℝ) : ℂ) +
          z4Q Lblk bblk T0 f st ov σu σ w a * (yT (pN (d - 1)) σu σ a : ℂ)) -
        (((tv (promAt T0 st) σ [] - tvO (promAt T0 st) σ a (pN (d - 1)) []) * (1 - bv σu) +
          k3Q Lblk (promAt T0 st) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ a *
            yT (pN (d - 1)) σu σ a : ℝ) : ℂ) =
        ((z4f Lblk bblk T0 f st none σ w [] - (tf (promAt T0 st) σ none [] : ℂ)) -
          (z4f Lblk bblk T0 f st ov σ w [] - (tf (promAt T0 st) σ ov [] : ℂ))) *
            ((1 - bv σu : ℝ) : ℂ) +
        (z4Q Lblk bblk T0 f st ov σu σ w a -
          (k3Q Lblk (promAt T0 st) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ a : ℂ)) *
            (yT (pN (d - 1)) σu σ a : ℂ) := by
      simp only [tf]; push_cast; ring
    rw [hsplit]
    have hf1 := z4DO_f_linear_le_of_rate hd Q ε h hlam0 hlam_le h150 T0 W θ st σ hs hw
    have hf2 := (z4f_ball_and_linear_le_of_rate hd Q ε h hlam0 hlam_le h150
      T0 W θ st σ ov hs hov hw [] hreg_nil hact_nil).1
    have hQ := (z4Q_norm_and_diff_le_of_rate hd Q ε h hlam0 hlam_le h150
      T0 W θ st ov σu σ hs hov hw a m0 hal hreg hreg0 hact_k).2
    have hQ_le : ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [a, y] : ℝ)) ≤ P8.energy lam S [] := by
      rw [hE_eq]
      refine Finset.sum_le_sum fun y _ => dpow_mono_le hd' ?_
      have hyl : y.length ≤ unionLen [a, y] := by
        have h1 := unionLen_pair_eq a y
        have h2 := inter_card_le_left a y
        omega
      have hlam1 : lam ≤ 1 := hlam_le.trans (by
        have hb := beta_le_tiny_log hd ε h
        have hlog := ConcreteCA1.L.log_pos_of_two_le hd
        unfold D8.decay
        change D0.beta hd ε / (4 * Real.log d) ≤ 1
        rw [div_le_one (by positivity)]; linarith)
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hyl) (by linarith)
    have hB1 : ‖((z4f Lblk bblk T0 f st none σ w [] - (tf (promAt T0 st) σ none [] : ℂ)) -
          (z4f Lblk bblk T0 f st ov σ w [] - (tf (promAt T0 st) σ ov [] : ℂ))) *
            ((1 - bv σu : ℝ) : ℂ)‖ ≤
        2 * (9 * s₀ / (d : ℝ)) * P8.energy lam S [] := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc _ ≤ (‖z4f Lblk bblk T0 f st none σ w [] - (tf (promAt T0 st) σ none [] : ℂ)‖ +
              ‖z4f Lblk bblk T0 f st ov σ w [] - (tf (promAt T0 st) σ ov [] : ℂ)‖) * 1 :=
            mul_le_mul (norm_sub_le _ _) (abs_one_sub_bv σu) (abs_nonneg _) (by positivity)
        _ ≤ ((9 * s₀ / (d : ℝ)) * P8.energy lam S [] + (9 * s₀ / (d : ℝ)) * P8.energy lam S []) * 1 := by
            unfold SCShort.z4DO_f at hf1
            have := add_le_add hf1 hf2; linarith
        _ = 2 * (9 * s₀ / (d : ℝ)) * P8.energy lam S [] := by ring
    have hB2 : ‖(z4Q Lblk bblk T0 f st ov σu σ w a -
          (k3Q Lblk (promAt T0 st) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ a : ℂ)) *
            (yT (pN (d - 1)) σu σ a : ℂ)‖ ≤
        6912 * s₀ * P8.energy lam S [] := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc _ ≤ (6912 * s₀ * P8.energy lam S []) * 1 :=
            mul_le_mul (hQ.trans (mul_le_mul_of_nonneg_left hQ_le (by positivity)))
              (abs_yT_pN hd' σu σ a) (abs_nonneg _) (by positivity)
        _ = 6912 * s₀ * P8.energy lam S [] := mul_one _
    calc _ ≤ 2 * (9 * s₀ / (d : ℝ)) * P8.energy lam S [] + 6912 * s₀ * P8.energy lam S [] :=
          (norm_add_le _ _).trans (add_le_add hB1 hB2)
      _ = (18 * s₀ / (d : ℝ) + 6912 * s₀) * P8.energy lam S [] := by ring
      _ ≤ 6913 * P8.energy lam S [] := by
          refine mul_le_mul_of_nonneg_right ?_ hE_nn
          have hs_tiny : s₀ ≤ 1 / 500 := by
            have := five_small_le hd ε; linarith
          have h18 : 18 * s₀ / (d : ℝ) ≤ 18 * s₀ :=
            div_le_self (by positivity) (by linarith)
          linarith
  | d =>
    obtain ⟨hc0, k0, hk0_le, hk0_stop⟩ := k4case2_orig_of_eq.2.2.1 hc
    rw [hc0, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    set a := k4a Lblk Bbuf ω g J
    set ov : Option (Pos (d - 1) × ℝ) := some (a, pN (d - 1))
    have hpf : (fun p : Pos (d - 1) => (false : Bool) = true) = fun _ => False := by
      funext p; simp
    have hReach0 : Reach Lblk (isRegOf Lblk bblk T0 (fun _ => false)) a :=
      SC.Proj.k4c_reach hL1 (by rw [hpf]; exact hc0)
    obtain ⟨m0, hm1, hal, hreg0⟩ := hReach0
    -- Stopped prefix `y₀ := chainPath J (k0 * Lblk) ∈ S` with `y₀.length ≤ a.length`
    set y0 : Pos (d - 1) := SC.Phi.K4.chainPath J (k0 * Lblk)
    have hy0_S : y0 ∈ S := by
      simpa [f, stoppedFn, S] using hk0_stop
    have hy0_len : y0.length ≤ a.length := by
      have ha_len : a.length = la Lblk (lamK ω g Bbuf) := by simp [a, k4a, SC.Phi.K4.chainPath]
      have hy_len : y0.length = k0 * Lblk := by simp [y0, SC.Phi.K4.chainPath]
      have h1 : k0 * Lblk ≤ la Lblk (lamK ω g Bbuf) :=
        (Nat.le_div_iff_mul_le (by omega : 0 < Lblk)).mp hk0_le
      omega
    -- Bound `|tf none [] - tf ov []| ≤ dpow ((1 - lam/2) |a|)` and `|k3Q ov a| ≤ dpow ((1 - lam/2) |a|)`
    have hdiff_f := tf_none_sub_ov_le_of_rate hd Q ε h hlam0 hlam_le h150 T0 st σ a m0 hal hreg0
    -- For `k3Q`: apply `z4Q_norm_and_diff_le_of_rate` with `W' = 0, θ' = 1` (so `stopped = false`)
    have hQ0 : |k3Q Lblk (promAt T0 st) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ a| ≤
        dpow (d - 1) ((1 - lam / 2) * (a.length : ℝ)) := by
      have hS_zero : stopSet Lblk bblk T0 (fun _ => 0) (fun _ => 1) = ∅ := by
        ext p; simp only [stopSet, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro _ _ h10; linarith
      have hf_zero : stoppedFn Lblk bblk T0 (fun _ => 0) (fun _ => 1) = fun _ => false := by
        funext p; unfold stoppedFn; rw [hS_zero]; simp
      have hs_zero : ∀ v, isRegOf Lblk bblk T0 (stoppedFn Lblk bblk T0 (fun _ => 0) (fun _ => 1)) v = true →
          P8.energy dec (stopSet Lblk bblk T0 (fun _ => 0) (fun _ => 1)) v ≤ 2 := by
        intro v _; rw [hS_zero]; simp [P8.energy]
      have hreg_z : ∀ k < m0, isRegOf Lblk bblk T0
          (stoppedFn Lblk bblk T0 (fun _ => 0) (fun _ => 1)) (a.take (k * Lblk)) = true := by
        rw [hf_zero]; exact hreg0
      have hov_z : OvOK Lblk bblk T0 (stoppedFn Lblk bblk T0 (fun _ => 0) (fun _ => 1)) ov := by
        intro a' pa' heq
        simp only [ov, Option.some.injEq, Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        exact ⟨rfl, ⟨m0, hm1, hal, hreg_z⟩⟩
      have hact_z : ∀ k < m0, P8.Active ov (a.take (k * Lblk)) := by
        intro k hk a' pa' heq
        simp only [ov, Option.some.injEq, Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        intro hpre
        have hle := hpre.length_le
        have hkl : (a.take (k * Lblk)).length = k * Lblk := by
          rw [List.length_take, hal, min_eq_left (Nat.mul_le_mul_right Lblk hk.le)]
        rw [hal, hkl] at hle
        have : k * Lblk < m0 * Lblk := Nat.mul_lt_mul_of_pos_right hk (by omega)
        omega
      have hw0 : (0 : ℂ) ∈ dom L₀ := by
        have ht0 : (0 : ℂ) ∈ InterpLog.tube (L₀).K.rv :=
          ⟨0, le_rfl, zero_le_one, by simp only [Complex.ofReal_zero, sub_self, norm_zero]; exact (D0.tube_pos hd ε h).le⟩
        exact (P8.dom_tube hd Q ε h).2 ht0
      have hq := z4Q_norm_and_diff_le_of_rate hd Q ε h hlam0 hlam_le h150
        T0 (fun _ => 0) (fun _ => 1) st ov σu σ hs_zero hov_z hw0 a m0 hal hreg_z hreg0 hact_z
      have hdiff0 : z4Q Lblk bblk T0 (stoppedFn Lblk bblk T0 (fun _ => 0) (fun _ => 1))
          st ov σu σ 0 a -
          (k3Q Lblk (promAt T0 st) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ a : ℂ) = 0 := by
        have hle0 := hq.2
        rw [hS_zero, Finset.sum_empty, mul_zero] at hle0
        exact norm_le_zero_iff.mp hle0
      have heqQ : (k3Q Lblk (promAt T0 st) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ a : ℂ) =
          z4Q Lblk bblk T0 (stoppedFn Lblk bblk T0 (fun _ => 0) (fun _ => 1)) st ov σu σ 0 a :=
        (sub_eq_zero.mp hdiff0).symm
      rw [← Real.norm_eq_abs, ← Complex.norm_real, heqQ]
      exact hq.1
    have hdp_le : dpow (d - 1) ((1 - lam / 2) * (a.length : ℝ)) ≤
        dpow (d - 1) ((1 - lam) * (y0.length : ℝ)) := by
      refine dpow_mono_le hd' ?_
      have h1 : (1 - lam) * (y0.length : ℝ) ≤ (1 - lam / 2) * (y0.length : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
      have h2 : (1 - lam / 2) * (y0.length : ℝ) ≤ (1 - lam / 2) * (a.length : ℝ) := by
        have hlam1 : lam ≤ 1 := hlam_le.trans (by
          have hb := beta_le_tiny_log hd ε h
          have hlog := ConcreteCA1.L.log_pos_of_two_le hd
          unfold D8.decay
          change D0.beta hd ε / (4 * Real.log d) ≤ 1
          rw [div_le_one (by positivity)]; linarith)
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hy0_len) (by linarith)
      exact h1.trans h2
    have hy0_sum : dpow (d - 1) ((1 - lam) * (y0.length : ℝ)) ≤ P8.energy lam S [] := by
      rw [hE_eq]
      exact Finset.single_le_sum (s := S) (f := fun y : Pos (d - 1) => dpow (d - 1) ((1 - lam) * (y.length : ℝ)))
        (fun _ _ => SC.Proj.dpow_nonneg _ _) hy0_S
    calc |(tv (promAt T0 st) σ [] - tvO (promAt T0 st) σ a (pN (d - 1)) []) * (1 - bv σu) +
            k3Q Lblk (promAt T0 st) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ a *
              yT (pN (d - 1)) σu σ a|
        ≤ |(tv (promAt T0 st) σ [] - tvO (promAt T0 st) σ a (pN (d - 1)) []) * (1 - bv σu)| +
            |k3Q Lblk (promAt T0 st) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ a *
              yT (pN (d - 1)) σu σ a| := abs_add_le _ _
      _ ≤ dpow (d - 1) ((1 - lam / 2) * (a.length : ℝ)) * 1 +
            dpow (d - 1) ((1 - lam / 2) * (a.length : ℝ)) * 1 := by
          rw [abs_mul, abs_mul]
          exact add_le_add
            (mul_le_mul hdiff_f (abs_one_sub_bv σu) (abs_nonneg _) (SC.Proj.dpow_nonneg _ _))
            (mul_le_mul hQ0 (abs_yT_pN hd' σu σ a) (abs_nonneg _) (SC.Proj.dpow_nonneg _ _))
      _ = 2 * dpow (d - 1) ((1 - lam / 2) * (a.length : ℝ)) := by ring
      _ ≤ 2 * P8.energy lam S [] := mul_le_mul_of_nonneg_left (hdp_le.trans hy0_sum) (by norm_num)
      _ ≤ 6913 * P8.energy lam S [] := mul_le_mul_of_nonneg_right (by norm_num) hE_nn

/-- `promAt T st` depends only on the values of `st` at leaves of `T`. -/
lemma promAt_congr_leaves {n : ℕ} : ∀ (T : PTree n) (st₁ st₂ : Pos n → Bool),
    (∀ γ ∈ leaves T, st₁ γ = st₂ γ) → promAt T st₁ = promAt T st₂
  | .leaf, _, _, _ => rfl
  | .node c, st₁, st₂, h => by
      have hch_eq : ∀ i : Fin (n + 1),
          (c i = .leaf ∧ st₁ [i] = true) ↔ (c i = .leaf ∧ st₂ [i] = true) := by
        intro i
        constructor <;> rintro ⟨hci, hs⟩ <;> refine ⟨hci, ?_⟩
        · have hi : [i] ∈ leaves (.node c) := by
            simp only [leaves, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
            exact ⟨i, [], by simp [hci, leaves], rfl⟩
          rwa [← h [i] hi]
        · have hi : [i] ∈ leaves (.node c) := by
            simp only [leaves, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
            exact ⟨i, [], by simp [hci, leaves], rfl⟩
          rwa [h [i] hi]
      have hcond : (∃ i, isLeaf (c i) = true ∧ st₁ [i] = true) ↔
          (∃ i, isLeaf (c i) = true ∧ st₂ [i] = true) := by
        refine exists_congr fun i => ?_
        have his : isLeaf (c i) = true ↔ c i = .leaf := by cases c i <;> simp [isLeaf]
        rw [his]; exact hch_eq i
      unfold promAt
      by_cases hp : ∃ i, isLeaf (c i) = true ∧ st₁ [i] = true
      · rw [if_pos hp, if_pos (hcond.mp hp)]
      · rw [if_neg hp, if_neg (mt hcond.mpr hp)]
        congr 1; funext i
        refine promAt_congr_leaves (c i) (fun δ => st₁ (i :: δ)) (fun δ => st₂ (i :: δ)) fun δ hδ => ?_
        exact h (i :: δ) (by
          simp only [leaves, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
          exact ⟨i, δ, hδ, rfl⟩)

/-- On leaves of `T0D D`, `marks` with `terminals s ∪ terminals none` agrees with `marks`
with `terminals none ∪ terminals none`. -/
lemma marks_eq_on_leaves (x : Instc d) (D : D8.SlotD x.V d) (K : PhiConst2) (s : D8.Deform d)
    (pm : D8.Dart x → Bool) {γ : Pos (d - 1)} (hγ : γ ∈ leaves (D8.T0D D)) :
    D8.marks x D (D8.terminals x K D s ∪ D8.terminals x K D none) pm γ =
      D8.marks x D (D8.terminals x K D none ∪ D8.terminals x K D none) pm γ := by
  unfold D8.marks
  congr 1
  simp only [Finset.union_idempotent, decide_eq_decide, Finset.mem_union]
  constructor
  · rintro (hs | h0)
    · unfold D8.terminals at hs ⊢
      exact Finset.mem_filter.mpr ⟨hγ, (Finset.mem_filter.mp hs).2⟩
    · exact h0
  · exact Or.inr

/-- Concrete `unitChange` bound for `.stop` `.z4` rows at any rate `lam ∈ (0, dec]` with
`150 * s₀ ≤ lam * log d`, on ALL of `dom L₀`. -/
theorem unitChange_stop_linear_le_of_rate (p : Par) (x : Instc d)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam_le : lam ≤ dec)
    (h150 : 150 * s₀ ≤ lam * Real.log d)
    (η : D6.Sample L₀ p x) (a : D8.Request x)
    (hch : a.inc.1.ch = .stop) (B : D8.Mask d)
    (hs : P8.Sparse L₀ x a (D8.stopped L₀ x a B)) {v : ℂ} (hv : v ∈ dom L₀) :
    ‖altAgy.unitChange L₀ p x η a B v‖ ≤
      6913 * P8.energy lam
        (stopSet Lblk bblk (D8.T0D (D8.tree x a)) (fun z => if z ∈ B then 1 else 0) (fun _ => 1))
        [] := by
  have hst_eq : D8.stopped L₀ x a B =
      stoppedFn Lblk bblk (D8.T0D (D8.tree x a)) (fun z => if z ∈ B then 1 else 0) (fun _ => 1) := rfl
  set y₀ := P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)
  set K := D6.Grid L₀ p x
  set D := D8.tree x a
  set draw := D6.observed x L₀ p η
  set pm := D8.status L₀ p x a.path y₀ a.idx
  set s := some (D8.stopped L₀ x a B, v)
  set st1 := D8.marks x D (D8.terminals x K D s ∪ D8.terminals x K D none) pm
  set st0 := D8.marks x D (D8.terminals x K D none ∪ D8.terminals x K D none) pm
  have hprom_eq : promAt (D8.T0D D) st0 = promAt (D8.T0D D) st1 :=
    (promAt_congr_leaves (D8.T0D D) st1 st0 (fun γ hγ => marks_eq_on_leaves x D K s pm hγ)).symm
  have hU_eq : altAgy.unitChange L₀ p x η a B v =
      SCShort.z4DO_U Lblk bblk Bbuf K.omegaK4 (D5.stopGap a.recd.base a.inc.1.pos)
        (D8.T0D D) D.J (stoppedFn Lblk bblk (D8.T0D D) (fun z => if z ∈ B then 1 else 0) (fun _ => 1))
        st1 (decide (D.u ∈ draw.spin)) (D8.sigTD D draw.spin) v := by
    unfold altAgy.unitChange altAgy.unitAtDepth D8.link
    simp only [hch]
    show SCShort.z4U K.Lblk K.bblk K.Bbuf K.omegaK4 (D5.stopGap a.recd.base a.inc.1.pos)
        (D8.T0D D) D.J (D8.stopped L₀ x a B) st1 (decide (D.u ∈ draw.spin)) (D8.sigTD D draw.spin) v -
      (SCShort.z4UOrig K.Lblk K.bblk K.Bbuf K.omegaK4 (D5.stopGap a.recd.base a.inc.1.pos)
        (D8.T0D D) D.J st0 (decide (D.u ∈ draw.spin)) (D8.sigTD D draw.spin) : ℂ) = _
    have hL_eq : K.Lblk = Lblk := rfl
    have hb_eq : K.bblk = bblk := rfl
    have hB_eq : K.Bbuf = Bbuf := rfl
    rw [hL_eq, hb_eq, hB_eq, hst_eq]
    unfold SCShort.z4DO_U SCShort.z4UOrig
    rw [hprom_eq]
  rw [hU_eq]
  have hsparse : ∀ u, isRegOf Lblk bblk (D8.T0D D)
      (stoppedFn Lblk bblk (D8.T0D D) (fun z => if z ∈ B then 1 else 0) (fun _ => 1)) u = true →
      P8.energy dec (stopSet Lblk bblk (D8.T0D D) (fun z => if z ∈ B then 1 else 0) (fun _ => 1)) u ≤ 2 := by
    classical
    intro u hu
    have he : (stopSet Lblk bblk (D8.T0D D)
        (fun z => if z ∈ B then 1 else 0) (fun _ => 1)).filter (u <+: ·) =
        P8.below L₀ x a (D8.stopped L₀ x a B) u := by
      ext z
      have hzf : (D8.stopped L₀ x a B z = true) ↔
          z ∈ stopSet Lblk bblk (D8.T0D D) (fun z => if z ∈ B then 1 else 0) (fun _ => 1) := by
        rw [hst_eq]; simp [SCShort.stoppedFn]
      simp only [Finset.mem_filter, P8.below, D8.roots, hzf]
      exact ⟨fun ⟨h1, h2⟩ => ⟨(Finset.mem_filter.mp h1).1, h1, h2⟩, fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩⟩
    unfold P8.energy
    rw [he, show ((d - 1 + 1 : ℕ) : ℝ) = (d : ℝ) by exact_mod_cast (show d - 1 + 1 = d by omega)]
    exact hs u hu
  exact z4DO_U_linear_le_of_rate hd Q ε h hlam0 hlam_le h150 K.omegaK4
    (D8.T0D D) (fun z => if z ∈ B then 1 else 0) (fun _ => 1) D.J st1 _ _ _ hsparse hv

/-- Concrete `entryTotal` linear-in-`energy` bound for `.stop` `.z4` rows on `InterpLog.tube`. -/
theorem entryTotal_stop_z4_linear_le_of_rate (p : Par) (x : Instc d)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam_le : lam ≤ dec)
    (h150 : 150 * s₀ ≤ lam * Real.log d)
    (w : Word d x.t) (c : List (Part d x.t))
    (η : D6.Sample L₀ p x) {v : ℂ} (hv : v ∈ InterpLog.tube (L₀).K.rv)
    (B : P7.Occ x c → D8.Mask d) (occ : P7.Occ x c)
    (hB : Readers.Concrete x w c hd Q ε h occ (B occ))
    (hch : ((P7.ordered x c).get occ).2.1.ch = .stop)
    (hz : ((P7.ordered x c).get occ).2.1.term = .z4) :
    let a := P7.reader x w c hd occ
    ‖altAgy.entryTotal L₀ p x w c hd η v B occ‖ ≤
      ((d : ℝ) - 1) * 6913 *
        P8.energy lam
          (stopSet Lblk bblk (D8.T0D (D8.tree x a))
            (fun z => if z ∈ B occ then 1 else 0) (fun _ => 1)) [] := by
  dsimp only
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hRHS_nn : 0 ≤ ((d : ℝ) - 1) * 6913 *
      P8.energy lam
        (stopSet Lblk bblk (D8.T0D (D8.tree x (P7.reader x w c hd occ)))
          (fun z => if z ∈ B occ then 1 else 0) (fun _ => 1)) [] :=
    mul_nonneg (mul_nonneg (by linarith only [hd']) (by norm_num)) (P8.energy_nn _ _ _)
  unfold altAgy.entryTotal
  rw [norm_mul]
  have hf := altAgy.unitFixedRow_z4_norm_le hd Q ε h p x w η ((P7.ordered x c).get occ) hz
  split_ifs with hact
  · have hc := unitChange_stop_linear_le_of_rate hd Q ε h p x hlam0 hlam_le h150
      η (P7.reader x w c hd occ) hch (B occ) hB.2.2 ((P8.dom_tube hd Q ε h).2 hv)
    calc _ ≤ ((d : ℝ) - 1) * (6913 * P8.energy lam _ []) :=
          mul_le_mul hf hc (norm_nonneg _) (by linarith only [hd'])
      _ = _ := by ring
  · have hzero : altAgy.unitFixedRow L₀ p x w hd η ((P7.ordered x c).get occ) = 0 := by
      unfold altAgy.unitFixedRow
      cases hi : D6.index x ((P7.ordered x c).get occ).1 ((P7.ordered x c).get occ).2 with
      | none => rfl
      | some i =>
        simp only [hz, ↓reduceIte]
        rw [if_neg]
        · rw [mul_zero]
        · intro hcond
          exact hact (by classical exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcond⟩)
    rw [hzero, norm_zero, zero_mul]
    exact hRHS_nn

/-- Large-`g` vanishing of `.stop` `.z4` `unitChange` via `SCShort.switch_vanish`. -/
theorem unitChange_stop_eq_zero_large_g (p : Par) (x : Instc d)
    (η : D6.Sample L₀ p x) (a : D8.Request x)
    (hch : a.inc.1.ch = .stop) (B : D8.Mask d) (v : ℂ) {R : ℕ}
    (hR : ∀ u ∈ allPos (D8.T0D (D8.tree x a)), u.length ≤ R)
    (hg : R < la Lblk (lamK (D6.Grid L₀ p x).omegaK4 (D5.stopGap a.recd.base a.inc.1.pos) Bbuf)) :
    altAgy.unitChange L₀ p x η a B v = 0 := by
  set y₀ := P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)
  set K := D6.Grid L₀ p x
  set D := D8.tree x a
  set draw := D6.observed x L₀ p η
  set pm := D8.status L₀ p x a.path y₀ a.idx
  set s := some (D8.stopped L₀ x a B, v)
  set st1 := D8.marks x D (D8.terminals x K D s ∪ D8.terminals x K D none) pm
  set st0 := D8.marks x D (D8.terminals x K D none ∪ D8.terminals x K D none) pm
  have hprom_eq : promAt (D8.T0D D) st0 = promAt (D8.T0D D) st1 :=
    (promAt_congr_leaves (D8.T0D D) st1 st0 (fun γ hγ => marks_eq_on_leaves x D K s pm hγ)).symm
  have hU_eq : altAgy.unitChange L₀ p x η a B v =
      SCShort.z4DO_U Lblk bblk Bbuf K.omegaK4 (D5.stopGap a.recd.base a.inc.1.pos)
        (D8.T0D D) D.J (D8.stopped L₀ x a B) st1
        (decide (D.u ∈ draw.spin)) (D8.sigTD D draw.spin) v := by
    unfold altAgy.unitChange altAgy.unitAtDepth D8.link
    simp only [hch]
    show SCShort.z4U K.Lblk K.bblk K.Bbuf K.omegaK4 (D5.stopGap a.recd.base a.inc.1.pos)
        (D8.T0D D) D.J (D8.stopped L₀ x a B) st1 (decide (D.u ∈ draw.spin)) (D8.sigTD D draw.spin) v -
      (SCShort.z4UOrig K.Lblk K.bblk K.Bbuf K.omegaK4 (D5.stopGap a.recd.base a.inc.1.pos)
        (D8.T0D D) D.J st0 (decide (D.u ∈ draw.spin)) (D8.sigTD D draw.spin) : ℂ) = _
    have hL_eq : K.Lblk = Lblk := rfl
    have hb_eq : K.bblk = bblk := rfl
    have hB_eq : K.Bbuf = Bbuf := rfl
    rw [hL_eq, hb_eq, hB_eq]
    unfold SCShort.z4DO_U SCShort.z4UOrig
    rw [hprom_eq]
  rw [hU_eq]
  exact (SCShort.switch_vanish (d - 1) Lblk bblk Bbuf K.omegaK4
    (D5.stopGap a.recd.base a.inc.1.pos) (D8.T0D D) R D.J
    (D8.stopped L₀ x a B) st1 _ _ v [] hR hg).2.2.2.2.2

end StopZ4

end CritFPTAS.CA1V2J.P16.altAgyR2
end
