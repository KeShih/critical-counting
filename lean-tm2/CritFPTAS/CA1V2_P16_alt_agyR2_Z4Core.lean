import CritFPTAS.CA1V2_P16_alt_agyR2_Kernel
import CritFPTAS.SCProjFinal
import CritFPTAS.SCShortFinal

/-!
# CA-1 v2, P16 (`altAgyR2`). Linear-in-energy `(Z4)` decay at exact `D0` parameters

Dissolves Obstruction 3 (`Z5DiskStmt` / `Z6Stmt` threshold mismatch against `D0.len` / `D0.bblk`)
completely at the installed `D0` parameters `L = D0.len d (D0.small hd ε)`,
`b = ConcreteCA1.L.bblkT d (D0.small hd ε)`, on ALL of `dom L₀`:

1. **`sandI_width_of_k5_chain`**: Applying `ConcreteCA1.L.blocks_spec_chain` at `b = bblkT` on a
   chain of length `m → ∞` with uniform even-depth side subtrees `full b_e` forces the 1D chain
   fixed point `x_*` to satisfy `x_* ≤ d^{-α}`, which by exact `d/(d-1)` cancellation yields
   `d * |y - 1/d| ≤ 4 * D0.small hd ε` for every `y ∈ SCAng.sandI d b`.
2. **`blkA_neutral_le_dpow`**: Applying `ConcreteCA1.L.blocks_spec_k5` at `L = D0.len` and
   differencing `σ a ∈ {false, true}` on a periodic chain `s^m` (sending `b' → ∞` and `m → ∞`)
   yields `|blkA L (fun _ => pN (d - 1)) τ s| ≤ d^{-α L}` for every shell step `s` and spin `τ`.
3. **Polydisc `psiK` Lipschitz & `k2F`/`blkA` perturbation (`psiK_lip_ball`, `k2F_ratio_ball`,
   `blkA_ball_norm_le`, `blkA_ball_diff_le`)**: On the `r = 5 * small` complex polydisc
   `‖z - p*‖ ≤ r / d`, every single `psiK` step contracts by `e^{5r} / d` and every `k2F` factor
   scales by at most `e^{15r}` relative to neutrality — uniformly in `d`, `h`, and `L` — giving
   `‖blkA L z τ s‖ ≤ d^{-(1 - decay / 2) L}` and a clean factor-telescoped difference bound.
4. **Linear-in-energy `(Z4)` bounds on `dom L₀`**: Combining `P8.descend` (which keeps every
   internal level of every regular block within `4 * small / (d+2)^4` of `sandI d b`) with (1)–(3)
   proves linear-in-`energy` bounds for `z4f`, `z4DO_f`, `z4DO_U`, and `z4DO_K` across all of
   `dom L₀` with zero new assumptions on `D0.len`, `D0.bblk`, or `D0.tube`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.altAgyR2

open Finset Filter Topology AH ReadoutAsm CA2 SC.Phi SC.Proj SCShort
open Probe2Layout Probe2Layout.PTree
open private P8.ang_lip P8.psi_angle from CritFPTAS.CA1V2_P8_Step

set_option maxHeartbeats 800000
set_option maxRecDepth 2048

private lemma abs_sub_le_of_mem_uIcc {a b x y : ℝ}
    (hx : x ∈ Set.uIcc a b) (hy : y ∈ Set.uIcc a b) : |x - y| ≤ |a - b| := by
  simp only [Set.mem_uIcc] at hx hy
  rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;> rcases hy with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩ <;>
  (rw [abs_le]; constructor <;>
    linarith only [hx1, hx2, hy1, hy2, le_abs_self (a - b), neg_abs_le (a - b)])

private lemma actT_false_eq {n : ℕ} (b : ℕ) (T : PTree n) :
    actT b T (fun _ => false) (fun _ => false) = T := by
  have hsh : ∀ t : PTree n, shortAt b t (fun _ => false) = t := by
    intro t; induction t with
    | leaf => rfl
    | node c ih => simp only [shortAt, Bool.false_eq_true, ↓reduceIte]; congr 1; funext i; exact ih i
  have hpr : ∀ t : PTree n, promAt t (fun _ => false) = t := by
    intro t; induction t with
    | leaf => rfl
    | node c ih => simp only [promAt, Bool.false_eq_true, and_false, exists_false, ↓reduceIte]; congr 1; funext i; exact ih i
  rw [actT, hsh, hpr]

/-! ## 1. `sandI` width at `b = bblkT d (D0.small hd ε)` from `blocks_spec_chain` -/

section SandWidth

variable {d : ℕ}

private lemma lamc_mul_one_sub_pN_pow (hd : 2 ≤ d) :
    lamc d * (1 - (1 / (d : ℝ))) ^ d = 1 / ((d : ℝ) - 1) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith
  have hfix := SCAng.fwd_fixed hd
  unfold SCAng.fwd at hfix
  set P := lamc d * (1 - 1 / (d : ℝ)) ^ d
  have hP0 : 0 ≤ P := mul_nonneg (lamc_pos hd).le (pow_nonneg (by
    rw [sub_nonneg, div_le_one (by linarith)]; linarith) d)
  have hden : 1 + P ≠ 0 := by linarith
  have h1 : P = (1 / (d : ℝ)) * (1 + P) := (div_eq_iff hden).mp hfix
  have h2 : P * ((d : ℝ) - 1) = 1 := by
    have := congrArg (· * (d : ℝ)) h1
    field_simp [hd0] at this
    linarith
  exact (eq_div_iff hd1).mpr h2

/-- Exact algebraic relation for `u = d * x - 1` and `v = 1 - d * fwd d x`:
`(1 - v) / (1 + v / (d - 1)) = (1 - u / (d - 1)) ^ d`. -/
private lemma fwd_rel_eq (hd : 2 ≤ d) (x : ℝ) (hx : x ≤ 1) :
    let u := (d : ℝ) * x - 1
    let v := 1 - (d : ℝ) * SCAng.fwd d x
    (1 - v) / (1 + v / ((d : ℝ) - 1)) = (1 - u / ((d : ℝ) - 1)) ^ d := by
  dsimp only
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith
  set q := SCAng.fwd d x
  have hq0 : 0 ≤ q := SCAng.fwd_nonneg hd hx
  have hq1 : q < 1 := by
    unfold q SCAng.fwd
    have hp : 0 ≤ lamc d * (1 - x) ^ d := mul_nonneg (lamc_pos hd).le (pow_nonneg (by linarith) d)
    rw [div_lt_one (by linarith)]
    linarith
  have hodd : q / (1 - q) = lamc d * (1 - x) ^ d := by
    unfold q SCAng.fwd
    set P := lamc d * (1 - x) ^ d
    have hp : 0 ≤ P := mul_nonneg (lamc_pos hd).le (pow_nonneg (by linarith) d)
    field_simp [show 1 + P ≠ 0 by linarith]
    ring
  have hbase : 1 - ((d : ℝ) * x - 1) / ((d : ℝ) - 1) = (1 - x) / (1 - 1 / (d : ℝ)) := by
    field_simp [hd0, hd1]; ring
  rw [hbase, div_pow]
  have hpow : (1 - 1 / (d : ℝ)) ^ d ≠ 0 := pow_ne_zero d (by
    rw [sub_ne_zero]; intro h; have : (d : ℝ) = 1 := by field_simp [hd0] at h; linarith
    linarith)
  have hlhs : (1 - (1 - (d : ℝ) * q)) / (1 + (1 - (d : ℝ) * q) / ((d : ℝ) - 1)) =
      ((d : ℝ) - 1) * (q / (1 - q)) := by
    have h1q : 1 - q ≠ 0 := by linarith
    have hden_eq : 1 + (1 - (d : ℝ) * q) / ((d : ℝ) - 1) = (d : ℝ) * (1 - q) / ((d : ℝ) - 1) := by
      field_simp [hd1]; ring
    rw [hden_eq]
    field_simp [hd0, hd1, h1q]
    ring
  rw [hlhs, hodd]
  have hlm := lamc_mul_one_sub_pN_pow hd
  have hlam : lamc d = (1 / ((d : ℝ) - 1)) / (1 - 1 / (d : ℝ)) ^ d :=
    eq_div_of_mul_eq hpow hlm
  rw [hlam]
  field_simp [hd1, hpow]

/-- Exact backward step bound: whenever `|d * (fwd d x - 1/d)| ≤ 1/10`, we have
`|d * (x - 1/d)| ≤ (10 / 9) * |d * (fwd d x - 1/d)|`. -/
private lemma fwd_step_back (hd : 2 ≤ d) {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hv : |(d : ℝ) * (SCAng.fwd d x - 1 / (d : ℝ))| ≤ 1 / 10) :
    |(d : ℝ) * (x - 1 / (d : ℝ))| ≤ (10 / 9 : ℝ) * |(d : ℝ) * (SCAng.fwd d x - 1 / (d : ℝ))| := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  have hd1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by linarith
  set u := (d : ℝ) * x - 1 with hu_def
  set v := 1 - (d : ℝ) * SCAng.fwd d x with hv_def
  have hu_eq : (d : ℝ) * (x - 1 / (d : ℝ)) = u := by rw [hu_def]; field_simp [hd0]
  have hv_eq : (d : ℝ) * (SCAng.fwd d x - 1 / (d : ℝ)) = -v := by rw [hv_def]; field_simp [hd0]; ring
  rw [hv_eq, abs_neg] at hv
  rw [hu_eq, hv_eq, abs_neg]
  have hrel := fwd_rel_eq hd x hx1
  change (1 - v) / (1 + v / ((d : ℝ) - 1)) = (1 - u / ((d : ℝ) - 1)) ^ d at hrel
  have hv_le : v ≤ 1 / 10 := (le_abs_self v).trans hv
  have hv_ge : -(1 / 10 : ℝ) ≤ v := by linarith [neg_abs_le v]
  have hy0 : 0 ≤ 1 - u / ((d : ℝ) - 1) := by
    have : 1 - u / ((d : ℝ) - 1) = (d : ℝ) * (1 - x) / ((d : ℝ) - 1) := by
      rw [hu_def]; field_simp [show (d : ℝ) - 1 ≠ 0 by linarith]; ring
    rw [this]; positivity
  by_cases hu : 0 ≤ u
  · -- `u ≥ 0` implies `v ≥ 0`
    have hpow_le1 : (1 - u / ((d : ℝ) - 1)) ^ d ≤ 1 :=
      pow_le_one₀ hy0 (by
        have : 0 ≤ u / ((d : ℝ) - 1) := by positivity
        linarith)
    have hden_pos : 0 < 1 + v / ((d : ℝ) - 1) := by
      have : -(1 / 10 : ℝ) ≤ v / ((d : ℝ) - 1) := by
        rw [le_div_iff₀ (by linarith)]; nlinarith
      linarith
    have hv0 : 0 ≤ v := by
      have h1 := (div_le_one hden_pos).mp (hrel.trans_le hpow_le1)
      have : 0 ≤ v * (1 + 1 / ((d : ℝ) - 1)) := by
        have := sub_nonneg.mpr h1
        have heq : 1 + v / ((d : ℝ) - 1) - (1 - v) = v * (1 + 1 / ((d : ℝ) - 1)) := by ring
        linarith
      exact nonneg_of_mul_nonneg_left this (by positivity)
    -- `(1 - u/(d-1)) * (1 + u/(d-1)) ≤ 1` and Bernoulli `(1 + u/(d-1))^d ≥ 1 + d/(d-1) * u`
    have hu_div_nn : 0 ≤ u / ((d : ℝ) - 1) := by positivity
    have hbern : 1 + (d : ℝ) * (u / ((d : ℝ) - 1)) ≤ (1 + u / ((d : ℝ) - 1)) ^ d :=
      one_add_mul_le_pow (by linarith) d
    have hprod_le1 : ((1 - u / ((d : ℝ) - 1)) * (1 + u / ((d : ℝ) - 1))) ^ d ≤ 1 := by
      refine pow_le_one₀ (mul_nonneg hy0 (by positivity)) ?_
      nlinarith [sq_nonneg (u / ((d : ℝ) - 1))]
    rw [mul_pow] at hprod_le1
    have h1 : (1 - v) / (1 + v / ((d : ℝ) - 1)) * (1 + (d : ℝ) * (u / ((d : ℝ) - 1))) ≤ 1 := by
      calc (1 - v) / (1 + v / ((d : ℝ) - 1)) * (1 + (d : ℝ) * (u / ((d : ℝ) - 1)))
          ≤ (1 - u / ((d : ℝ) - 1)) ^ d * (1 + u / ((d : ℝ) - 1)) ^ d := by
            rw [hrel]
            exact mul_le_mul_of_nonneg_left hbern (pow_nonneg hy0 d)
        _ ≤ 1 := hprod_le1
    have h2 : (1 - v) * (1 + (d : ℝ) / ((d : ℝ) - 1) * u) ≤ 1 + v / ((d : ℝ) - 1) := by
      rw [div_mul_eq_mul_div, div_le_one hden_pos] at h1
      have heq : (d : ℝ) * (u / ((d : ℝ) - 1)) = (d : ℝ) / ((d : ℝ) - 1) * u := by ring
      rwa [← heq]
    have h3 : (1 - v) * ((d : ℝ) / ((d : ℝ) - 1)) * u ≤ ((d : ℝ) / ((d : ℝ) - 1)) * v := by
      have heq : 1 + v / ((d : ℝ) - 1) - (1 - v) = (d : ℝ) / ((d : ℝ) - 1) * v := by
        field_simp [show (d : ℝ) - 1 ≠ 0 by linarith]; ring
      nlinarith
    have h4 : (1 - v) * u ≤ v := by
      have hfac : 0 < (d : ℝ) / ((d : ℝ) - 1) := by positivity
      nlinarith
    rw [abs_of_nonneg hu, abs_of_nonneg hv0]
    nlinarith
  · -- `u < 0`, write `w = -u > 0`, `r = -v ≥ 0`
    push Not at hu
    set w := -u
    set r := -v
    have hw0 : 0 < w := by linarith
    have h1w : 1 - u / ((d : ℝ) - 1) = 1 + w / ((d : ℝ) - 1) := by unfold w; ring
    rw [h1w] at hrel
    have hw_div_nn : 0 ≤ w / ((d : ℝ) - 1) := by positivity
    have hbern : 1 + (d : ℝ) * (w / ((d : ℝ) - 1)) ≤ (1 + w / ((d : ℝ) - 1)) ^ d :=
      one_add_mul_le_pow (by linarith) d
    have hden_pos : 0 < 1 - r / ((d : ℝ) - 1) := by
      have : r / ((d : ℝ) - 1) ≤ 1 / 10 := by
        rw [div_le_iff₀ (by linarith)]; nlinarith [show r ≤ 1 / 10 by linarith]
      linarith
    have hrel' : (1 + r) / (1 - r / ((d : ℝ) - 1)) = (1 + w / ((d : ℝ) - 1)) ^ d := by
      rw [← hrel]; unfold r; ring
    have hr0 : 0 ≤ r := by
      have hgt1 : 1 ≤ (1 + r) / (1 - r / ((d : ℝ) - 1)) := by
        rw [hrel']; exact le_trans (by linarith [show 0 ≤ (d : ℝ) * (w / ((d : ℝ) - 1)) by positivity]) hbern
      have h1 := (one_le_div hden_pos).mp hgt1
      have : 0 ≤ r * (1 + 1 / ((d : ℝ) - 1)) := by
        have heq : 1 + r - (1 - r / ((d : ℝ) - 1)) = r * (1 + 1 / ((d : ℝ) - 1)) := by ring
        linarith
      exact nonneg_of_mul_nonneg_left this (by positivity)
    have hle : 1 + (d : ℝ) / ((d : ℝ) - 1) * w ≤ (1 + r) / (1 - r / ((d : ℝ) - 1)) := by
      rw [hrel']
      have heq : (d : ℝ) / ((d : ℝ) - 1) * w = (d : ℝ) * (w / ((d : ℝ) - 1)) := by ring
      rwa [heq]
    have hmul := (le_div_iff₀ hden_pos).mp hle
    have h3 : (1 - r / ((d : ℝ) - 1)) * ((d : ℝ) / ((d : ℝ) - 1)) * w ≤
        ((d : ℝ) / ((d : ℝ) - 1)) * r := by
      have heq : (1 + r) - (1 - r / ((d : ℝ) - 1)) = (d : ℝ) / ((d : ℝ) - 1) * r := by
        field_simp [show (d : ℝ) - 1 ≠ 0 by linarith]; ring
      nlinarith
    have h4 : (1 - r / ((d : ℝ) - 1)) * w ≤ r := by
      have hfac : 0 < (d : ℝ) / ((d : ℝ) - 1) := by positivity
      nlinarith
    have hr_le : r / ((d : ℝ) - 1) ≤ 1 / 10 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith [show r ≤ 1 / 10 by linarith]
    rw [abs_of_neg hu, abs_of_nonpos (show v ≤ 0 by linarith)]
    change w ≤ (10 / 9 : ℝ) * r
    nlinarith

/-- Parity of `fwd^[k] 0` relative to the fixed point `1 / d`. -/
private lemma fwd_iter_parity (hd : 2 ≤ d) :
    ∀ k : ℕ, (Even k → (SCAng.fwd d)^[k] 0 < 1 / (d : ℝ)) ∧
      (Odd k → 1 / (d : ℝ) < (SCAng.fwd d)^[k] 0) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hstrict : ∀ {x y : ℝ}, 0 ≤ x → x < y → y ≤ 1 → SCAng.fwd d y < SCAng.fwd d x := by
    intro x y hx hxy hy
    unfold SCAng.fwd
    have hpow : (1 - y) ^ d < (1 - x) ^ d :=
      pow_lt_pow_left₀ (by linarith) (by linarith) (by omega : d ≠ 0)
    have hP : lamc d * (1 - y) ^ d < lamc d * (1 - x) ^ d :=
      mul_lt_mul_of_pos_left hpow (lamc_pos hd)
    have h1 : 0 < 1 + lamc d * (1 - y) ^ d := by
      have := mul_nonneg (lamc_pos hd).le (pow_nonneg (by linarith : 0 ≤ 1 - y) d); linarith
    have h2 : 0 < 1 + lamc d * (1 - x) ^ d := by
      have := mul_nonneg (lamc_pos hd).le (pow_nonneg (by linarith : 0 ≤ 1 - x) d); linarith
    rw [div_lt_div_iff₀ h1 h2]
    nlinarith
  intro k
  induction k with
  | zero =>
    refine ⟨fun _ => by simp; positivity, fun h => absurd h (by decide)⟩
  | succ k ih =>
    have hm := SCAng.iter_mem hd k
    have hp0 : (0 : ℝ) ≤ 1 / (d : ℝ) := by positivity
    have hp1 : 1 / (d : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    constructor
    · intro hev
      have hodd : Odd k := Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hev)
      rw [Function.iterate_succ_apply', ← SCAng.fwd_fixed hd]
      exact hstrict hp0 (ih.2 hodd) hm.2
    · intro hodd
      have hev : Even k := by
        by_contra hne
        exact (Nat.not_odd_iff_even.mpr (Nat.even_add_one.mpr hne)) hodd
      rw [Function.iterate_succ_apply', ← SCAng.fwd_fixed hd]
      exact hstrict hm.1 (ih.1 hev) hp1

/-- Test tree of chain length `m` with uniform off-chain subtrees `full be` and bottom
`full (be + 1)`. -/
private def chainTree (be : ℕ) : ℕ → PTree (d - 1)
  | 0 => PTree.full (be + 1)
  | m + 1 => PTree.node fun i : Fin (d - 1 + 1) =>
      if i = ⟨0, Nat.succ_pos _⟩ then chainTree be m else PTree.full be

private lemma mn_full {n : ℕ} : ∀ h : ℕ, (PTree.full (n := n) h).mn = h
  | 0 => rfl
  | h + 1 => by
      simp only [PTree.full, PTree.mn]
      have hinf : (Finset.univ : Finset (Fin (n + 1))).inf' Finset.univ_nonempty
          (fun _ : Fin (n + 1) => (PTree.full (n := n) h).mn) = h := by
        rw [Finset.inf'_const]
        exact mn_full h
      rw [hinf]; omega

private lemma chainTree_mn (hd : 2 ≤ d) (be : ℕ) : ∀ m : ℕ, (chainTree (d := d) be m).mn = be + 1
  | 0 => mn_full (be + 1)
  | m + 1 => by
      simp only [chainTree, PTree.mn]
      have ih := chainTree_mn hd be m
      have hfull := mn_full (n := d - 1) be
      let g : Fin (d - 1 + 1) → ℕ := fun i =>
        (if i = ⟨0, Nat.succ_pos _⟩ then chainTree (d := d) be m else PTree.full be).mn
      have h1 : (Finset.univ : Finset (Fin (d - 1 + 1))).inf' Finset.univ_nonempty g = be := by
        apply le_antisymm
        · have hne : (⟨1, by omega⟩ : Fin (d - 1 + 1)) ≠ ⟨0, Nat.succ_pos _⟩ := by
            intro h; simp at h
          have hle := Finset.inf'_le g (Finset.mem_univ (⟨1, by omega⟩ : Fin (d - 1 + 1)))
          dsimp only [g] at hle
          rw [if_neg hne, hfull] at hle
          exact hle
        · refine Finset.le_inf' _ _ fun i _ => ?_
          dsimp only [g]
          split_ifs <;> omega
      change 1 + (Finset.univ : Finset (Fin (d - 1 + 1))).inf' Finset.univ_nonempty g = be + 1
      rw [h1]; omega

private lemma chainPath_zero_succ {n : ℕ} (k : ℕ) :
    SC.Phi.K4.chainPath (fun _ => (⟨0, Nat.succ_pos _⟩ : Fin (n + 1))) (k + 1) =
      ⟨0, Nat.succ_pos _⟩ :: SC.Phi.K4.chainPath (fun _ => (⟨0, Nat.succ_pos _⟩ : Fin (n + 1))) k := by
  apply List.ext_getElem
  · simp [SC.Phi.K4.chainPath]
  · intro i hi1 hi2
    cases i <;> simp [SC.Phi.K4.chainPath]

private lemma chainTree_sub (be : ℕ) :
    ∀ (m k : ℕ), k ≤ m →
      (chainTree (d := d) be m).sub (SC.Phi.K4.chainPath (fun _ => (⟨0, Nat.succ_pos _⟩ : Fin (d - 1 + 1))) k) =
        some (chainTree (d := d) be (m - k))
  | m, 0, _ => by simp [SC.Phi.K4.chainPath]
  | 0, k + 1, hk => by omega
  | m + 1, k + 1, hk => by
      rw [chainPath_zero_succ, chainTree, PTree.sub_cons, if_pos rfl]
      simpa [Nat.succ_sub_succ] using chainTree_sub be m k (by omega)

private lemma val_full_false (hd : 2 ≤ d) :
    ∀ h : ℕ, Bridge.val (PTree.full (n := d - 1) h) (sp (fun _ => false)) = (SCAng.fwd d)^[h] 0
  | 0 => by simp [PTree.full, Bridge.val, sp, bv]
  | h + 1 => by
      simp only [PTree.full, Bridge.val, Function.iterate_succ_apply']
      have ih := val_full_false hd h
      have hcast : d - 1 + 1 = d := by omega
      have hsp : ∀ i : Fin (d - 1 + 1),
          (fun δ : Pos (d - 1) => sp (fun _ => false) (i :: δ)) = sp (fun _ => false) :=
        fun _ => rfl
      simp_rw [hsp, ih]
      unfold SCAng.fwdV SCAng.fwd
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hcast]

private lemma chainTree_tv_eq (hd : 2 ≤ d) (be : ℕ) :
    let qs := (SCAng.fwd d)^[be] 0
    let f : ℝ → ℝ := fun x =>
      SCAng.fwdV (lamc d) (fun i : Fin d => if i = ⟨0, by omega⟩ then x else qs)
    ∀ m : ℕ,
      tv (chainTree (d := d) be m) (fun _ => false) [] = f^[m] ((SCAng.fwd d)^[be + 1] 0) ∧
      tvO (chainTree (d := d) be m) (fun _ => false)
        (SC.Phi.K4.chainPath (fun _ => (⟨0, Nat.succ_pos _⟩ : Fin (d - 1 + 1))) m) (pN (d - 1)) [] =
        f^[m] (1 / (d : ℝ)) := by
  intro qs f m
  have hcast : d - 1 + 1 = d := by omega
  have hpN : pN (d - 1) = 1 / (d : ℝ) := by simp [pN, hcast]
  induction m with
  | zero =>
    constructor
    · simp only [chainTree, tv, Bridge.occ, PTree.sub_nil, Function.iterate_zero_apply]
      exact val_full_false hd (be + 1)
    · simp [SC.Phi.K4.chainPath, tvO, cutAt, Bridge.occ, Bridge.val, hpN]
  | succ m ih =>
    have hval_prod : ∀ (g : Fin (d - 1 + 1) → ℝ) (x : ℝ),
        (∀ i : Fin (d - 1 + 1), g i = if i = ⟨0, Nat.succ_pos _⟩ then x else qs) →
        SCAng.fwdV (lamc (d - 1 + 1)) g = f x := by
      intro g x hg
      unfold f SCAng.fwdV
      have hlam : lamc (d - 1 + 1) = lamc d := by rw [hcast]
      have hprod : ∏ i : Fin (d - 1 + 1), (1 - g i) =
          ∏ i : Fin d, (1 - if i = ⟨0, by omega⟩ then x else qs) := by
        refine Fintype.prod_equiv (finCongr hcast) _ _ fun i => ?_
        rw [hg i]
        by_cases h0 : i = ⟨0, Nat.succ_pos _⟩
        · subst h0
          have h0' : finCongr hcast (⟨0, Nat.succ_pos _⟩ : Fin (d - 1 + 1)) = ⟨0, by omega⟩ :=
            Fin.ext rfl
          rw [if_pos rfl, if_pos h0']
        · have h0' : finCongr hcast i ≠ ⟨0, by omega⟩ := by
            intro h; apply h0; ext; simpa using congrArg Fin.val h
          rw [if_neg h0, if_neg h0']
      rw [hlam, hprod]
    constructor
    · rw [Function.iterate_succ_apply']
      simp only [tv, Bridge.occ, PTree.sub_nil, chainTree, Bridge.val]
      refine hval_prod _ _ fun i => ?_
      have hsp : (fun δ : Pos (d - 1) => sp (fun _ => false) ([] ++ (i :: δ))) =
          sp (fun _ => false) := rfl
      split_ifs with h0
      · rw [hsp]; simpa [tv, Bridge.occ, PTree.sub_nil] using ih.1
      · rw [hsp]; exact val_full_false hd be
    · rw [Function.iterate_succ_apply', chainPath_zero_succ]
      simp only [tvO, Bridge.occ, PTree.sub_nil, chainTree, cutAt, Bridge.val]
      refine hval_prod _ _ fun i => ?_
      split_ifs with h0
      · subst h0
        have hfn : (fun δ : Pos (d - 1) =>
            if [] ++ (⟨0, Nat.succ_pos _⟩ :: δ) =
              ⟨0, Nat.succ_pos _⟩ :: SC.Phi.K4.chainPath (fun _ => (⟨0, Nat.succ_pos _⟩ : Fin (d - 1 + 1))) m
            then pN (d - 1) else sp (fun _ => false) ([] ++ (⟨0, Nat.succ_pos _⟩ :: δ))) =
            (fun δ : Pos (d - 1) =>
              if δ = SC.Phi.K4.chainPath (fun _ => (⟨0, Nat.succ_pos _⟩ : Fin (d - 1 + 1))) m
              then pN (d - 1) else sp (fun _ => false) δ) := by
          funext δ; simp only [List.nil_append, List.cons.injEq, true_and]; rfl
        rw [hfn]
        simpa [tvO, Bridge.occ, PTree.sub_nil] using ih.2
      · have hne : ∀ δ : Pos (d - 1),
            i :: δ ≠ ⟨0, Nat.succ_pos _⟩ ::
              SC.Phi.K4.chainPath (fun _ => (⟨0, Nat.succ_pos _⟩ : Fin (d - 1 + 1))) m := by
          intro δ h; exact h0 (List.cons.inj h).1
        have hfn : (fun δ : Pos (d - 1) =>
            if i :: δ = ⟨0, Nat.succ_pos _⟩ ::
                SC.Phi.K4.chainPath (fun _ => (⟨0, Nat.succ_pos _⟩ : Fin (d - 1 + 1))) m
            then pN (d - 1) else sp (fun _ => false) (i :: δ)) = sp (fun _ => false) := by
          funext δ; rw [if_neg (hne δ)]; rfl
        simp only [List.nil_append]
        rw [hfn]
        exact val_full_false hd be

private lemma sandI_chain_xstar_le (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε) :
    let s₀ := D0.small hd ε
    let b := ConcreteCA1.L.bblkT d s₀
    let be := if Even (b + 2) then b + 2 else b + 3
    let qs := (SCAng.fwd d)^[be] 0
    let c := lamc d * (1 - qs) ^ (d - 1)
    ∃ xstar : ℝ, 1 / (d : ℝ) < xstar ∧ xstar < 1 ∧
      c * (1 - xstar) / (1 + c * (1 - xstar)) = xstar ∧
      xstar ≤ dpow (d - 1) (ConcreteCA1.L.alphaK5T d s₀) := by
  intro s₀ b be qs c
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hcast : d - 1 + 1 = d := by omega
  have hs₀_pos : 0 < s₀ := D0.small_pos hd h
  have hb2 : 2 ≤ b := (ConcreteCA1.L.blocks_pos d s₀).2
  have hbe_even : Even be := by
    unfold be; split_ifs with he
    · exact he
    · rw [show b + 3 = (b + 2) + 1 by omega]; exact Nat.even_add_one.mpr he
  have hbe_lo : b + 2 ≤ be := by unfold be; split_ifs <;> omega
  set q1 := (SCAng.fwd d)^[be + 1] 0
  have hqs_mem := SCAng.iter_mem hd be
  have hq1_mem := SCAng.iter_mem hd (be + 1)
  have hqs_lt : qs < 1 / (d : ℝ) := (fwd_iter_parity hd be).1 hbe_even
  have hq1_gt : 1 / (d : ℝ) < q1 := (fwd_iter_parity hd (be + 1)).2 (Even.add_one hbe_even)
  have hc_pos : 0 < c := mul_pos (lamc_pos hd) (pow_pos (by
    have hinv : 1 / (d : ℝ) ≤ 1 / 2 := by rw [one_div_le_one_div hd0 (by norm_num)]; exact hd2
    linarith) (d - 1))
  -- 1D chain map `f x = c * (1 - x) / (1 + c * (1 - x))`
  let f : ℝ → ℝ := fun x =>
    SCAng.fwdV (lamc d) (fun i : Fin d => if i = ⟨0, by omega⟩ then x else qs)
  have hf_eq : ∀ x : ℝ, f x = c * (1 - x) / (1 + c * (1 - x)) := by
    intro x
    unfold f SCAng.fwdV
    have hprod : ∏ i : Fin d, (1 - if i = ⟨0, by omega⟩ then x else qs) =
        (1 - x) * (1 - qs) ^ (d - 1) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin d))]
      simp only [↓reduceIte]
      congr 1
      have hcongr : ∀ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin d),
          (1 - if i = ⟨0, by omega⟩ then x else qs) = 1 - qs := by
        intro i hi; simp [Finset.ne_of_mem_erase hi]
      rw [Finset.prod_congr rfl hcongr, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    rw [hprod]
    have : lamc d * ((1 - x) * (1 - qs) ^ (d - 1)) = c * (1 - x) := by unfold c; ring
    rw [this]
  -- Fixed point `xstar ∈ (1/d, 1)` of `f`
  have hf_cont : ContinuousOn (fun x => f x - x) (Set.Icc (1 / (d : ℝ)) 1) := by
    have h1 : ∀ x ∈ Set.Icc (1 / (d : ℝ)) 1, f x - x = c * (1 - x) / (1 + c * (1 - x)) - x :=
      fun x _ => by rw [hf_eq]
    refine ContinuousOn.congr ?_ h1
    have hnum : ContinuousOn (fun x : ℝ => c * (1 - x)) (Set.Icc (1 / (d : ℝ)) 1) := by fun_prop
    have hden : ContinuousOn (fun x : ℝ => 1 + c * (1 - x)) (Set.Icc (1 / (d : ℝ)) 1) := by fun_prop
    refine (hnum.div hden fun x hx => ?_).sub continuousOn_id
    exact (add_pos_of_pos_of_nonneg one_pos (mul_nonneg hc_pos.le (sub_nonneg.mpr hx.2))).ne'
  have hf_p : 0 < f (1 / (d : ℝ)) - 1 / (d : ℝ) := by
    rw [hf_eq]
    have hgt : 1 / ((d : ℝ) - 1) < c * (1 - 1 / (d : ℝ)) := by
      rw [← lamc_mul_one_sub_pN_pow hd]
      have hpow : (1 - 1 / (d : ℝ)) ^ (d - 1) < (1 - qs) ^ (d - 1) :=
        pow_lt_pow_left₀ (by linarith) (by
          rw [sub_nonneg, div_le_one hd0]; linarith) (by omega)
      have h1 : (1 - 1 / (d : ℝ)) ^ d = (1 - 1 / (d : ℝ)) ^ (d - 1) * (1 - 1 / (d : ℝ)) := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      rw [h1]
      have h1p : 0 < 1 - 1 / (d : ℝ) := by rw [sub_pos, div_lt_one hd0]; linarith
      unfold c
      have hlam_pos := lamc_pos hd
      rw [← mul_assoc]
      exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hpow hlam_pos) h1p
    have hden : 0 < 1 + c * (1 - 1 / (d : ℝ)) := by
      have : 0 < 1 / ((d : ℝ) - 1) := div_pos one_pos (by linarith)
      linarith
    rw [sub_pos, lt_div_iff₀ hden]
    have hmul_id : 1 / (d : ℝ) * (1 + 1 / ((d : ℝ) - 1)) = 1 / ((d : ℝ) - 1) := by
      field_simp [show (d : ℝ) ≠ 0 by linarith, show (d : ℝ) - 1 ≠ 0 by linarith]; ring
    have h1d : 0 < 1 - 1 / (d : ℝ) := by rw [sub_pos, div_lt_one hd0]; linarith
    have hinv_lt : 1 / (d : ℝ) < 1 := by rw [div_lt_one hd0]; linarith
    nlinarith only [hgt, hmul_id, hinv_lt]
  have hf_1 : f 1 - 1 < 0 := by rw [hf_eq]; norm_num
  have h0_mem : (0 : ℝ) ∈ Set.Icc (f 1 - 1) (f (1 / (d : ℝ)) - 1 / (d : ℝ)) :=
    ⟨hf_1.le, hf_p.le⟩
  obtain ⟨xstar, hxstar_mem, hxstar_eq⟩ :=
    intermediate_value_Icc' (show 1 / (d : ℝ) ≤ 1 by rw [div_le_one hd0]; linarith) hf_cont h0_mem
  have hxstar_fix : f xstar = xstar := sub_eq_zero.mp hxstar_eq
  have hxstar_gt : 1 / (d : ℝ) < xstar := lt_of_le_of_ne hxstar_mem.1 fun he => by
    rw [← he] at hxstar_eq; linarith
  have hxstar_lt1 : xstar < 1 := lt_of_le_of_ne hxstar_mem.2 fun he => by
    rw [he] at hxstar_eq; linarith
  -- Live invariant for iterates of `f`
  have hf_live : ∀ x, 0 ≤ x → x ≤ 1 → P8.Live (f x) := by
    intro x hx0 hx1
    have hfn : f x = psiK (n := d - 1) (𝕜 := ℝ) (fun i =>
        if (finCongr hcast i : Fin d) = ⟨0, by omega⟩ then x else qs) := by
      unfold f psiK SCAng.fwdV
      have hlam : lamc (d - 1 + 1) = lamc d := congrArg lamc hcast
      have hprod : ∏ i : Fin (d - 1 + 1),
          (1 - if (finCongr hcast i : Fin d) = ⟨0, by omega⟩ then x else qs) =
          ∏ i : Fin d, (1 - if i = ⟨0, by omega⟩ then x else qs) :=
        Fintype.prod_equiv (finCongr hcast) _ _ fun _ => rfl
      rw [hlam, hprod]
      simp only [RCLike.ofReal_real_eq_id, id_eq]
    rw [hfn]
    exact P8.live_psi (by omega) _ fun i => by split_ifs <;> exact ⟨by linarith [hqs_mem.1], by linarith [hqs_mem.2]⟩
  have hxstar_live : P8.Live xstar := hxstar_fix ▸ hf_live xstar (by linarith [hxstar_mem.1, show (0 : ℝ) ≤ 1 / d by positivity]) hxstar_mem.2
  have hqs_live : P8.Live qs := by
    have : ∃ k, be = k + 1 := ⟨be - 1, by omega⟩
    obtain ⟨k, hk⟩ := this
    have hq : qs = SCAng.fwd d ((SCAng.fwd d)^[k] 0) := by
      unfold qs; rw [hk, Function.iterate_succ_apply']
    rw [hq, SCAng.fwd_eq]
    have hmem := SCAng.iter_mem hd k
    have : SCAng.fwdV (lamc d) (fun _ : Fin d => (SCAng.fwd d)^[k] 0) =
        psiK (n := d - 1) (𝕜 := ℝ) (fun _ => (SCAng.fwd d)^[k] 0) := by
      unfold psiK SCAng.fwdV; rw [hcast]; simp
    rw [this]
    exact P8.live_psi (by omega) _ fun _ => hmem
  have hq1_live : P8.Live q1 := by
    have hq : q1 = SCAng.fwd d qs := Function.iterate_succ_apply' (SCAng.fwd d) be 0
    rw [hq, SCAng.fwd_eq]
    have : SCAng.fwdV (lamc d) (fun _ : Fin d => qs) = psiK (n := d - 1) (𝕜 := ℝ) (fun _ => qs) := by
      unfold psiK SCAng.fwdV; rw [hcast]; simp
    rw [this]
    exact P8.live_psi (by omega) _ fun _ => hqs_mem
  have hp_live : P8.Live (1 / (d : ℝ)) := ⟨by positivity, by
    rw [div_le_iff₀ hd0]; linarith⟩
  -- Contraction of `f` in `P8.angle` gives `f^[n] x → xstar`
  have hf_contract : ∀ x y, P8.Live x → P8.Live y →
      |P8.angle (f x) - P8.angle (f y)| ≤ (1 / Real.sqrt d) * |P8.angle x - P8.angle y| := by
    intro x y hx hy
    have hfx : P8.angle (f x) = CriticalCounting.angF (lamc d)
        (fun i : Fin d => P8.angle (if i = ⟨0, by omega⟩ then x else qs)) := by
      have hfx1 : f x = psiK (n := d - 1) (𝕜 := ℝ)
          (fun i => if (finCongr hcast i : Fin d) = ⟨0, by omega⟩ then x else qs) := by
        unfold f psiK SCAng.fwdV
        have hlam : lamc (d - 1 + 1) = lamc d := congrArg lamc hcast
        have hprod : ∏ i : Fin (d - 1 + 1),
            (1 - if (finCongr hcast i : Fin d) = ⟨0, by omega⟩ then x else qs) =
            ∏ i : Fin d, (1 - if i = ⟨0, by omega⟩ then x else qs) :=
          Fintype.prod_equiv (finCongr hcast) _ _ fun _ => rfl
        rw [hlam, hprod]
        simp only [RCLike.ofReal_real_eq_id, id_eq]
      rw [hfx1]
      have hpa := P8.psi_angle (n := d - 1) (by omega)
        (fun i => if (finCongr hcast i : Fin d) = ⟨0, by omega⟩ then x else qs)
        (fun i => by split_ifs <;> assumption)
      rw [hpa]
      unfold CriticalCounting.angF
      have hlam : lamc (d - 1 + 1) = lamc d := congrArg lamc hcast
      rw [hlam]
      congr 2
      exact Fintype.prod_equiv (finCongr hcast) _ _ fun _ => rfl
    have hfy : P8.angle (f y) = CriticalCounting.angF (lamc d)
        (fun i : Fin d => P8.angle (if i = ⟨0, by omega⟩ then y else qs)) := by
      have hfy1 : f y = psiK (n := d - 1) (𝕜 := ℝ)
          (fun i => if (finCongr hcast i : Fin d) = ⟨0, by omega⟩ then y else qs) := by
        unfold f psiK SCAng.fwdV
        have hlam : lamc (d - 1 + 1) = lamc d := congrArg lamc hcast
        have hprod : ∏ i : Fin (d - 1 + 1),
            (1 - if (finCongr hcast i : Fin d) = ⟨0, by omega⟩ then y else qs) =
            ∏ i : Fin d, (1 - if i = ⟨0, by omega⟩ then y else qs) :=
          Fintype.prod_equiv (finCongr hcast) _ _ fun _ => rfl
        rw [hlam, hprod]
        simp only [RCLike.ofReal_real_eq_id, id_eq]
      rw [hfy1]
      have hpa := P8.psi_angle (n := d - 1) (by omega)
        (fun i => if (finCongr hcast i : Fin d) = ⟨0, by omega⟩ then y else qs)
        (fun i => by split_ifs <;> assumption)
      rw [hpa]
      unfold CriticalCounting.angF
      have hlam : lamc (d - 1 + 1) = lamc d := congrArg lamc hcast
      rw [hlam]
      congr 2
      exact Fintype.prod_equiv (finCongr hcast) _ _ fun _ => rfl
    rw [hfx, hfy]
    have hrms := SCAng.rms_le hd (lamc_pos hd).le le_rfl
      (fun i : Fin d => P8.angle (if i = ⟨0, by omega⟩ then x else qs))
      (fun i : Fin d => P8.angle (if i = ⟨0, by omega⟩ then y else qs))
    have hsum : ∑ i : Fin d,
        (P8.angle (if i = ⟨0, by omega⟩ then x else qs) -
          P8.angle (if i = ⟨0, by omega⟩ then y else qs)) ^ 2 =
        (P8.angle x - P8.angle y) ^ 2 := by
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin d)]
      · simp
      · intro i _ hi; simp [hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum] at hrms
    have hsq : |CriticalCounting.angF (lamc d) (fun i : Fin d => P8.angle (if i = ⟨0, by omega⟩ then x else qs)) -
          CriticalCounting.angF (lamc d) (fun i : Fin d => P8.angle (if i = ⟨0, by omega⟩ then y else qs))| ^ 2 ≤
        ((1 / Real.sqrt d) * |P8.angle x - P8.angle y|) ^ 2 := by
      rw [sq_abs, mul_pow, one_div, inv_pow, Real.sq_sqrt hd0.le, sq_abs, inv_mul_eq_div]
      exact hrms
    exact le_of_sq_le_sq hsq (by positivity)
  have hf_iter_live : ∀ (x : ℝ), P8.Live x → ∀ n : ℕ, P8.Live (f^[n] x) := by
    intro x hx n
    induction n with
    | zero => simpa using hx
    | succ n ih => rw [Function.iterate_succ_apply']; exact hf_live _ ih.1 ih.lt.le
  have hf_tendsto : ∀ x, P8.Live x → Tendsto (fun n => f^[n] x) atTop (𝓝 xstar) := by
    intro x hx
    rw [Metric.tendsto_atTop]
    intro δ hδ
    have hq_lt : 1 / Real.sqrt d < 1 := by
      rw [div_lt_one (Real.sqrt_pos.mpr hd0)]
      exact (Real.lt_sqrt zero_le_one).mpr (by linarith)
    have ht0 : Tendsto (fun n : ℕ => 4 * (1 / Real.sqrt d) ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hq_lt).const_mul (4 : ℝ)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp ht0) δ hδ
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq]
    have hang_n : ∀ k : ℕ, |P8.angle (f^[k] x) - P8.angle xstar| ≤
        (1 / Real.sqrt d) ^ k * |P8.angle x - P8.angle xstar| := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        conv_lhs => rw [Function.iterate_succ_apply', ← hxstar_fix]
        rw [pow_succ']
        exact (hf_contract _ _ (hf_iter_live x hx k) hxstar_live).trans
          (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ih (by positivity))
    have hlip := P8.ang_lip (hf_iter_live x hx n) hxstar_live
    have hdiff2 : |P8.angle x - P8.angle xstar| ≤ 2 := by
      have ha1 := hx.ang; have ha2 := hxstar_live.ang
      rw [abs_le]; constructor <;> linarith only [ha1, ha2]
    have h4 := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h4
    calc |f^[n] x - xstar| ≤ 2 * |P8.angle (f^[n] x) - P8.angle xstar| := hlip
      _ ≤ 2 * ((1 / Real.sqrt d) ^ n * 2) := by
          gcongr; exact (hang_n n).trans (mul_le_mul_of_nonneg_left hdiff2 (by positivity))
      _ = 4 * (1 / Real.sqrt d) ^ n := by ring
      _ < δ := h4
  -- Divided difference of `f`
  let μ : ℝ → ℝ → ℝ := fun x y => c / ((1 + c * (1 - x)) * (1 + c * (1 - y)))
  have hf_sub : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      f x - f y = -(x - y) * μ x y := by
    intro x y _ hx1 _ hy1
    rw [hf_eq, hf_eq]
    have h1 : 1 + c * (1 - x) ≠ 0 := by have := mul_nonneg hc_pos.le (sub_nonneg.mpr hx1); linarith
    have h2 : 1 + c * (1 - y) ≠ 0 := by have := mul_nonneg hc_pos.le (sub_nonneg.mpr hy1); linarith
    unfold μ
    field_simp [h1, h2]
    ring
  have hμ_star : μ xstar xstar = xstar := by
    have hx := hf_eq xstar
    rw [hxstar_fix] at hx
    have h1 : 1 + c * (1 - xstar) ≠ 0 := by
      have := mul_nonneg hc_pos.le (sub_nonneg.mpr hxstar_mem.2); linarith
    have h1x : 1 - xstar ≠ 0 := by linarith
    unfold μ
    have hc_eq : c * (1 - xstar) = xstar * (1 + c * (1 - xstar)) := (div_eq_iff h1).mp hx.symm
    have h1mc : 1 - xstar = 1 / (1 + c * (1 - xstar)) := by
      rw [eq_div_iff h1]; linarith
    calc c / ((1 + c * (1 - xstar)) * (1 + c * (1 - xstar)))
        = (c * (1 - xstar) / (1 + c * (1 - xstar))) * (1 / ((1 - xstar) * (1 + c * (1 - xstar)))) := by
          field_simp [h1, h1x]
      _ = xstar * (1 / 1) := by
          rw [← hx, show (1 - xstar) * (1 + c * (1 - xstar)) = 1 by
            have := (eq_div_iff h1).mp h1mc; linarith]
      _ = xstar := by ring
  -- Apply `blocks_spec_chain` to `chainTree be m` for all `m ≥ 1`
  obtain ⟨Cch, hCch_nn, hchain⟩ := ConcreteCA1.L.blocks_spec_chain hd hs₀_pos
  set α := ConcreteCA1.L.alphaK5T d s₀
  have hchain_m : ∀ m : ℕ, 1 ≤ m →
      |f^[m] q1 - f^[m] (1 / (d : ℝ))| ≤ Cch / Real.sqrt b * dpow (d - 1) (α * (m : ℝ)) := by
    intro m hm
    let J : ℕ → Fin (d - 1 + 1) := fun _ => ⟨0, Nat.succ_pos _⟩
    have hlam : lamK 0 (m + 5) 0 = (m : ℝ) + 1 := by unfold lamK; push_cast; ring
    have hla : la 1 (lamK 0 (m + 5) 0) = m := by
      rw [hlam]; unfold la; simp
    have hk4c : SC.Phi.K4.k4case2 1 b 0 0 (m + 5) (chainTree (d := d) be m) J
        (fun p => (fun _ : Pos (d - 1) => false) p = true) = .c := by
      unfold SC.Phi.K4.k4case2
      simp only [hla, Nat.div_one, show m ≠ 0 by omega, Bool.false_eq_true, and_false,
        exists_false, ↓reduceIte]
      rw [if_neg]
      rintro (⟨k, hk, hnr⟩ | ⟨j, hj, hex⟩)
      · rw [hla, Nat.div_one] at hk
        unfold SC.Phi.K4.notRegAt at hnr
        rw [mul_one, chainTree_sub be m k hk] at hnr
        dsimp only at hnr
        rw [chainTree_mn hd be (m - k)] at hnr
        omega
      · rw [hla] at hj
        unfold SC.Phi.K4.exitsAt at hex
        rw [chainTree_sub be m j hj] at hex
        rcases hex with h1 | h2
        · have hmn := chainTree_mn hd be (m - j)
          rw [Option.some.inj h1] at hmn; simp [PTree.mn] at hmn
        · cases h2
    have hstop : StopOK 1 b (chainTree (d := d) be m) (fun _ => false) := by
      intro r hr; simp at hr
    have hact : actT b (chainTree (d := d) be m) (fun _ => false) (fun _ => false) =
        chainTree (d := d) be m := actT_false_eq b _
    have hres := hchain b le_rfl 1 0 le_rfl 0 (m + 5) (chainTree (d := d) be m)
      (fun _ => false) hstop (fun _ => false) J (fun _ => false) hk4c
    rw [hact, show k4a 1 0 0 (m + 5) J = SC.Phi.K4.chainPath J m by unfold k4a; rw [hla],
      (chainTree_tv_eq hd be m).1, (chainTree_tv_eq hd be m).2, hla] at hres
    exact hres
  -- Deduce `xstar ≤ dpow (d - 1) α`
  have hxstar_le : xstar ≤ dpow (d - 1) α := by
    by_contra hlt
    push Not at hlt
    set ρ := (xstar + dpow (d - 1) α) / 2
    have hρ_gt : dpow (d - 1) α < ρ := by unfold ρ; linarith only [hlt]
    have hρ_lt : ρ < xstar := by unfold ρ; linarith only [hlt]
    have hρ_pos : 0 < ρ := lt_trans (by unfold dpow; positivity) hρ_gt
    -- `μ (f^[n] q1) (f^[n] (1/d)) → μ xstar xstar = xstar`
    have hμ_tend : Tendsto (fun n => μ (f^[n] q1) (f^[n] (1 / (d : ℝ)))) atTop (𝓝 xstar) := by
      rw [← hμ_star]
      unfold μ
      have h1 : 0 < 1 + c * (1 - xstar) := by
        have := mul_nonneg hc_pos.le (sub_nonneg.mpr hxstar_mem.2); linarith only [this]
      exact tendsto_const_nhds.div
        ((tendsto_const_nhds.add (tendsto_const_nhds.mul
            (tendsto_const_nhds.sub (hf_tendsto q1 hq1_live)))).mul
          (tendsto_const_nhds.add (tendsto_const_nhds.mul
            (tendsto_const_nhds.sub (hf_tendsto (1 / (d : ℝ)) hp_live)))))
        (by positivity)
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hμ_tend) (xstar - ρ) (by linarith only [hρ_lt])
    have hstep_ge : ∀ n ≥ N₀, ρ ≤ μ (f^[n] q1) (f^[n] (1 / (d : ℝ))) := by
      intro n hn
      have hdist := hN₀ n hn
      rw [Real.dist_eq, abs_lt] at hdist
      linarith only [hdist.1]
    have hdiff_pos : ∀ n : ℕ, 0 < |f^[n] q1 - f^[n] (1 / (d : ℝ))| := by
      intro n
      induction n with
      | zero => simp only [Function.iterate_zero_apply, abs_pos, sub_ne_zero]; exact ne_of_gt hq1_gt
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          hf_sub _ _ (hf_iter_live q1 hq1_live k).1 (hf_iter_live q1 hq1_live k).lt.le
            (hf_iter_live _ hp_live k).1 (hf_iter_live _ hp_live k).lt.le,
          abs_mul, abs_neg]
        have hμp : 0 < μ (f^[k] q1) (f^[k] (1 / (d : ℝ))) := by
          unfold μ
          have h1 : 0 < 1 + c * (1 - f^[k] q1) := by
            have := mul_nonneg hc_pos.le (sub_nonneg.mpr (hf_iter_live q1 hq1_live k).lt.le)
            linarith only [this]
          have h2 : 0 < 1 + c * (1 - f^[k] (1 / (d : ℝ))) := by
            have := mul_nonneg hc_pos.le (sub_nonneg.mpr (hf_iter_live _ hp_live k).lt.le)
            linarith only [this]
          positivity
        rw [abs_of_pos hμp]
        exact mul_pos ih hμp
    have hgrow : ∀ k : ℕ, |f^[N₀] q1 - f^[N₀] (1 / (d : ℝ))| * ρ ^ k ≤
        |f^[N₀ + k] q1 - f^[N₀ + k] (1 / (d : ℝ))| := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show N₀ + (k + 1) = (N₀ + k) + 1 by omega,
          Function.iterate_succ_apply', Function.iterate_succ_apply',
          hf_sub _ _ (hf_iter_live q1 hq1_live _).1 (hf_iter_live q1 hq1_live _).lt.le
            (hf_iter_live _ hp_live _).1 (hf_iter_live _ hp_live _).lt.le,
          abs_mul, abs_neg, pow_succ, ← mul_assoc]
        have hge := hstep_ge (N₀ + k) (Nat.le_add_right N₀ k)
        rw [abs_of_pos (lt_of_lt_of_le hρ_pos hge)]
        exact mul_le_mul ih hge hρ_pos.le (abs_nonneg _)
    -- Compare exponential growth `ρ ^ k` against `dpow (d - 1) α ^ k`
    set r_rat := dpow (d - 1) α / ρ
    have hr_lt : r_rat < 1 := (div_lt_one hρ_pos).mpr hρ_gt
    have hr_nn : 0 ≤ r_rat := div_nonneg (SC.Proj.dpow_nonneg _ _) hρ_pos.le
    have hlim : Tendsto (fun k : ℕ =>
        (Cch / Real.sqrt b * dpow (d - 1) α ^ N₀ / |f^[N₀] q1 - f^[N₀] (1 / (d : ℝ))|) * r_rat ^ k)
        atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt).const_mul _
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hlim) (1 / 2) (by norm_num)
    have hk1 : 1 ≤ N₀ + (K + 1) := by omega
    have hupper := hchain_m (N₀ + (K + 1)) hk1
    have hdp : dpow (d - 1) (α * ((N₀ + (K + 1) : ℕ) : ℝ)) = dpow (d - 1) α ^ (N₀ + (K + 1)) := by
      unfold dpow
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1; ring
    rw [hdp, pow_add] at hupper
    have hlow := hgrow (K + 1)
    have hcomb : |f^[N₀] q1 - f^[N₀] (1 / (d : ℝ))| * ρ ^ (K + 1) ≤
        Cch / Real.sqrt b * (dpow (d - 1) α ^ N₀ * dpow (d - 1) α ^ (K + 1)) := hlow.trans hupper
    have hpos_den : 0 < |f^[N₀] q1 - f^[N₀] (1 / (d : ℝ))| * ρ ^ (K + 1) :=
      mul_pos (hdiff_pos N₀) (pow_pos hρ_pos _)
    have hge1 : 1 ≤ (Cch / Real.sqrt b * dpow (d - 1) α ^ N₀ /
        |f^[N₀] q1 - f^[N₀] (1 / (d : ℝ))|) * r_rat ^ (K + 1) := by
      rw [show r_rat ^ (K + 1) = dpow (d - 1) α ^ (K + 1) / ρ ^ (K + 1) by
        unfold r_rat; rw [div_pow]]
      rw [div_mul_div_comm, one_le_div hpos_den]
      linarith only [hcomb]
    have hlt_half := hK (K + 1) (Nat.le_succ K)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by
      have : 0 ≤ Cch / Real.sqrt b := div_nonneg hCch_nn (Real.sqrt_nonneg _)
      have : 0 ≤ dpow (d - 1) α ^ N₀ := pow_nonneg (SC.Proj.dpow_nonneg _ _) _
      have : 0 ≤ |f^[N₀] q1 - f^[N₀] (1 / (d : ℝ))| := abs_nonneg _
      positivity)] at hlt_half
    linarith only [hge1, hlt_half]
  exact ⟨xstar, hxstar_gt, hxstar_lt1, by rw [← hf_eq, hxstar_fix], hxstar_le⟩

/-- **Key width theorem at `D0`'s exact `b = bblkT d (D0.small hd ε)`**:
From `ConcreteCA1.L.blocks_spec_chain` alone, every value `y ∈ SCAng.sandI d b` satisfies
`d * |y - 1/d| ≤ 4 * D0.small hd ε`. -/
theorem sandI_width_of_k5_chain (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε) :
    ∀ y ∈ SCAng.sandI d (ConcreteCA1.L.bblkT d (D0.small hd ε)),
      (d : ℝ) * |y - 1 / (d : ℝ)| ≤ 4 * D0.small hd ε := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hcast : d - 1 + 1 = d := by omega
  set s₀ := D0.small hd ε
  have hs₀_pos : 0 < s₀ := D0.small_pos hd h
  have hs₀_small : s₀ ≤ 1 / (64 * 98 * 64 : ℝ) := by
    have hcap : (98 : ℝ) ≤ (D0.cap hd ε : ℝ) + 1 := by
      have := D0.cap_ge hd ε; exact_mod_cast (by omega : 98 ≤ D0.cap hd ε + 1)
    have hbeta : D0.beta hd ε ≤ 1 / 64 := by
      have h1 : D0.beta hd ε ≤ D0.early hd ε := min_le_left _ _
      have h4 : D0.early hd ε ≤ (1 - CritFPTAS.thetaW d * Real.sqrt d) / 64 :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      have h5 : 0 ≤ CritFPTAS.thetaW d * Real.sqrt d :=
        mul_nonneg (CritFPTAS.thetaW_pos hd).le (Real.sqrt_nonneg _)
      linarith
    have hdef : s₀ = D0.beta hd ε / (64 * ((D0.cap hd ε : ℝ) + 1)) := rfl
    rw [hdef]
    calc D0.beta hd ε / (64 * ((D0.cap hd ε : ℝ) + 1))
        ≤ (1 / 64) / (64 * 98) :=
          div_le_div₀ (by norm_num) hbeta (by positivity) (by linarith)
      _ = 1 / (64 * 98 * 64 : ℝ) := by ring
  set b := ConcreteCA1.L.bblkT d s₀
  have hb2 : 2 ≤ b := (ConcreteCA1.L.blocks_pos d s₀).2
  set be := if Even (b + 2) then b + 2 else b + 3
  have hbe_even : Even be := by
    unfold be; split_ifs with he
    · exact he
    · rw [show b + 3 = (b + 2) + 1 by omega]; exact Nat.even_add_one.mpr he
  have hbe_lo : b + 2 ≤ be := by unfold be; split_ifs <;> omega
  have hbe_hi : be ≤ b + 3 := by unfold be; split_ifs <;> omega
  set qs := (SCAng.fwd d)^[be] 0
  have hqs_lt : qs < 1 / (d : ℝ) := (fwd_iter_parity hd be).1 hbe_even
  set c := lamc d * (1 - qs) ^ (d - 1)
  have hc_pos : 0 < c := mul_pos (lamc_pos hd) (pow_pos (by
    have hinv : 1 / (d : ℝ) ≤ 1 / 2 := by rw [one_div_le_one_div hd0 (by norm_num)]; exact hd2
    linarith) (d - 1))
  set α := ConcreteCA1.L.alphaK5T d s₀
  obtain ⟨xstar, hxstar_gt, hxstar_lt1, hxstar_eq_frac, hxstar_le⟩ :=
    sandI_chain_xstar_le hd ε h
  -- Step 2: Convert `xstar ≤ d^{-α}` into `d * (1/d - qs) ≤ 2 * s₀`
  set t := (d : ℝ) * xstar - 1
  have ht_pos : 0 < t := by
    unfold t
    have h1 : 1 < (d : ℝ) * xstar := by rw [← div_lt_iff₀' hd0]; exact hxstar_gt
    linarith only [h1]
  have hdp_eq : (d : ℝ) * dpow (d - 1) α = Real.exp (s₀ / 4) := by
    unfold dpow α ConcreteCA1.L.alphaK5T
    rw [hcast, Real.rpow_def_of_pos hd0]
    have hlog : Real.log d ≠ 0 := (ConcreteCA1.L.log_pos_of_two_le hd).ne'
    calc (d : ℝ) * Real.exp (Real.log d * -(1 - s₀ / (4 * Real.log d)))
        = Real.exp (Real.log d) * Real.exp (Real.log d * -(1 - s₀ / (4 * Real.log d))) := by
          rw [Real.exp_log hd0]
      _ = Real.exp (Real.log d + Real.log d * -(1 - s₀ / (4 * Real.log d))) := (Real.exp_add _ _).symm
      _ = Real.exp (s₀ / 4) := by congr 1; field_simp [hlog]; ring
  have ht_le : t ≤ s₀ / 2 := by
    have h1 : (d : ℝ) * xstar ≤ Real.exp (s₀ / 4) := by
      rw [← hdp_eq]; exact mul_le_mul_of_nonneg_left hxstar_le hd0.le
    have h2 : Real.exp (s₀ / 4) ≤ 1 + s₀ / 2 := by
      have hexp := Real.exp_bound (x := s₀ / 4) (n := 2) (by
        rw [abs_of_pos (by linarith only [hs₀_pos])]; linarith only [hs₀_small]) (by decide)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
        pow_zero, pow_one, zero_add, Nat.cast_one, div_one,
        abs_of_pos (show 0 < s₀ / 4 by linarith only [hs₀_pos]),
        Nat.succ_eq_add_one] at hexp
      norm_num at hexp
      rw [abs_le] at hexp
      have hsq : (s₀ / 4) ^ 2 ≤ s₀ / 16 := by nlinarith only [hs₀_pos, hs₀_small]
      linarith only [hexp.2, hsq, hs₀_pos]
    unfold t; linarith only [h1, h2]
  have ht_tiny : t ≤ 1 / 200 := by linarith only [ht_le, hs₀_small]
  set η := 1 / (d : ℝ) - qs
  have hη_pos : 0 < η := by unfold η; linarith only [hqs_lt]
  -- Exact fixed-point identity: `(1 + t) / (1 - t / (d - 1))^2 = (1 + d*η / (d - 1))^(d - 1)`
  have hfix_id : (1 + t) / (1 - t / ((d : ℝ) - 1)) ^ 2 =
      (1 + (d : ℝ) * η / ((d : ℝ) - 1)) ^ (d - 1) := by
    have h1 : xstar / (1 - xstar) = c * (1 - xstar) := by
      have hden : 1 + c * (1 - xstar) ≠ 0 := by
        have := mul_nonneg hc_pos.le (sub_nonneg.mpr hxstar_lt1.le); linarith
      have h1x : 1 - xstar ≠ 0 := by linarith
      have hmul := (div_eq_iff hden).mp hxstar_eq_frac
      rw [div_eq_iff h1x]
      linarith
    have h1mt : 1 - t / ((d : ℝ) - 1) = (d : ℝ) * (1 - xstar) / ((d : ℝ) - 1) := by
      unfold t; field_simp [show (d : ℝ) - 1 ≠ 0 by linarith]; ring
    have h1pη : 1 + (d : ℝ) * η / ((d : ℝ) - 1) = (1 - qs) / (1 - 1 / (d : ℝ)) := by
      unfold η; field_simp [show (d : ℝ) ≠ 0 by linarith, show (d : ℝ) - 1 ≠ 0 by linarith]; ring
    have h1pt : 1 + t = (d : ℝ) * xstar := by unfold t; ring
    have hpow_ne : (1 - 1 / (d : ℝ)) ^ (d - 1) ≠ 0 := pow_ne_zero _ (by
      rw [sub_ne_zero]; intro he; field_simp [hd0.ne'] at he; linarith)
    have hlm := lamc_mul_one_sub_pN_pow hd
    have hc_ratio : c * (1 - 1 / (d : ℝ)) =
        (1 / ((d : ℝ) - 1)) * ((1 - qs) / (1 - 1 / (d : ℝ))) ^ (d - 1) := by
      have hlm' : lamc d * (1 - 1 / (d : ℝ)) ^ (d - 1) * (1 - 1 / (d : ℝ)) = 1 / ((d : ℝ) - 1) := by
        have hpow_d : (1 - 1 / (d : ℝ)) ^ d = (1 - 1 / (d : ℝ)) ^ (d - 1) * (1 - 1 / (d : ℝ)) := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        rw [hpow_d] at hlm; linarith only [hlm]
      unfold c
      rw [div_pow]
      calc lamc d * (1 - qs) ^ (d - 1) * (1 - 1 / (d : ℝ))
          = (lamc d * (1 - 1 / (d : ℝ)) ^ (d - 1) * (1 - 1 / (d : ℝ))) *
              ((1 - qs) ^ (d - 1) / (1 - 1 / (d : ℝ)) ^ (d - 1)) := by
            rw [mul_div_assoc', eq_div_iff hpow_ne]; ring
        _ = (1 / ((d : ℝ) - 1)) * ((1 - qs) ^ (d - 1) / (1 - 1 / (d : ℝ)) ^ (d - 1)) := by rw [hlm']
    rw [h1mt, h1pη, h1pt]
    have h1x : 1 - xstar ≠ 0 := by linarith
    have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith
    have h1d : 1 - 1 / (d : ℝ) = ((d : ℝ) - 1) / (d : ℝ) := by field_simp [hd0.ne']
    have hEq2 : xstar / (1 - xstar) ^ 2 = c := by
      rw [div_eq_iff (pow_ne_zero 2 h1x)]
      have h1' := (div_eq_iff h1x).mp h1
      nlinarith only [h1']
    calc (d : ℝ) * xstar / ((d : ℝ) * (1 - xstar) / ((d : ℝ) - 1)) ^ 2
        = ((d : ℝ) - 1) ^ 2 / (d : ℝ) * (xstar / (1 - xstar) ^ 2) := by
          field_simp [hd0.ne', hd1, h1x]
      _ = ((d : ℝ) - 1) * (c * (1 - 1 / (d : ℝ))) := by
          rw [hEq2, h1d]; field_simp [hd0.ne', hd1]
      _ = ((1 - qs) / (1 - 1 / (d : ℝ))) ^ (d - 1) := by
          rw [hc_ratio]; field_simp [hd1]
  have hdη_le : (d : ℝ) * η ≤ 2 * s₀ := by
    have hη_div_nn : 0 ≤ (d : ℝ) * η / ((d : ℝ) - 1) :=
      div_nonneg (mul_nonneg hd0.le hη_pos.le) (by linarith)
    have hbern : 1 + (d : ℝ) * η ≤ (1 + (d : ℝ) * η / ((d : ℝ) - 1)) ^ (d - 1) := by
      have h1 := one_add_mul_le_pow (a := (d : ℝ) * η / ((d : ℝ) - 1)) (by linarith) (d - 1)
      have hcast' : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      rw [hcast', mul_div_cancel₀ _ (show (d : ℝ) - 1 ≠ 0 by linarith)] at h1
      exact h1
    have hden_ge : 1 - 2 * t ≤ (1 - t / ((d : ℝ) - 1)) ^ 2 := by
      have htd : t / ((d : ℝ) - 1) ≤ t := div_le_self ht_pos.le (by linarith)
      nlinarith only [htd, ht_pos, sq_nonneg (t / ((d : ℝ) - 1))]
    have hfrac_le : (1 + t) / (1 - t / ((d : ℝ) - 1)) ^ 2 ≤ 1 + 4 * t := by
      rw [div_le_iff₀ (by linarith only [hden_ge, ht_tiny])]
      nlinarith only [hden_ge, ht_pos, ht_tiny]
    linarith only [hbern, hfrac_le, hfix_id, ht_le]
  -- Step 3: Pull back `d * |fwd^[k] 0 - 1/d|` from `k = be` to `k = b` and `k = b - 1`
  have hback : ∀ j : ℕ, j ≤ 4 → j ≤ be →
      (d : ℝ) * |(SCAng.fwd d)^[be - j] 0 - 1 / (d : ℝ)| ≤ (10 / 9 : ℝ) ^ j * (2 * s₀) := by
    intro j hj hjle
    induction j with
    | zero =>
      simp only [Nat.sub_zero, pow_zero, one_mul]
      rw [abs_of_neg (show qs - 1 / (d : ℝ) < 0 by linarith)]
      have hneg : -(qs - 1 / (d : ℝ)) = η := by unfold η; ring
      rw [hneg]
      exact hdη_le
    | succ j ih =>
      have ih' := ih (by omega) (by omega)
      have hstep_eq : (SCAng.fwd d)^[be - j] 0 = SCAng.fwd d ((SCAng.fwd d)^[be - (j + 1)] 0) := by
        rw [← Function.iterate_succ_apply' (SCAng.fwd d) (be - (j + 1)) 0,
          show (be - (j + 1)).succ = be - j by omega]
      have hv_small : |(d : ℝ) * (SCAng.fwd d ((SCAng.fwd d)^[be - (j + 1)] 0) - 1 / (d : ℝ))| ≤
          1 / 10 := by
        rw [← hstep_eq, abs_mul, abs_of_pos hd0]
        have hpow_le : (10 / 9 : ℝ) ^ j ≤ (10 / 9 : ℝ) ^ 4 :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have : (10 / 9 : ℝ) ^ 4 * (2 * s₀) ≤ 1 / 10 := by norm_num at hs₀_small ⊢; linarith
        exact ih'.trans ((mul_le_mul_of_nonneg_right hpow_le (by positivity)).trans this)
      have hm := SCAng.iter_mem hd (be - (j + 1))
      have hb1 := fwd_step_back hd hm.1 hm.2 hv_small
      rw [abs_mul, abs_of_pos hd0, abs_mul, abs_of_pos hd0, ← hstep_eq] at hb1
      calc (d : ℝ) * |(SCAng.fwd d)^[be - (j + 1)] 0 - 1 / (d : ℝ)|
          ≤ (10 / 9 : ℝ) * ((d : ℝ) * |(SCAng.fwd d)^[be - j] 0 - 1 / (d : ℝ)|) := hb1
        _ ≤ (10 / 9 : ℝ) * ((10 / 9 : ℝ) ^ j * (2 * s₀)) :=
            mul_le_mul_of_nonneg_left ih' (by norm_num)
        _ = (10 / 9 : ℝ) ^ (j + 1) * (2 * s₀) := by rw [pow_succ']; ring
  have hb_end1 : (d : ℝ) * |(SCAng.fwd d)^[b] 0 - 1 / (d : ℝ)| ≤ 4 * s₀ := by
    have h1 := hback (be - b) (by omega) (by omega)
    rw [Nat.sub_sub_self (by omega)] at h1
    have hpow : (10 / 9 : ℝ) ^ (be - b) ≤ 2 := by
      have : (10 / 9 : ℝ) ^ (be - b) ≤ (10 / 9 : ℝ) ^ 4 :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at this ⊢; linarith
    exact h1.trans (by nlinarith only [hpow, hs₀_pos])
  have hb_end2 : (d : ℝ) * |(SCAng.fwd d)^[b - 1] 0 - 1 / (d : ℝ)| ≤ 4 * s₀ := by
    have h1 := hback (be - (b - 1)) (by omega) (by omega)
    rw [Nat.sub_sub_self (by omega)] at h1
    have hpow : (10 / 9 : ℝ) ^ (be - (b - 1)) ≤ 2 := by
      have : (10 / 9 : ℝ) ^ (be - (b - 1)) ≤ (10 / 9 : ℝ) ^ 4 :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at this ⊢; linarith
    exact h1.trans (by nlinarith only [hpow, hs₀_pos])
  -- Step 4: Every `y ∈ sandI d b = uIcc (fwd^[b] 0) (fwd^[b-1] 0)` lies between the two endpoints
  intro y hy
  have h1 : |y - 1 / (d : ℝ)| ≤ max |(SCAng.fwd d)^[b] 0 - 1 / (d : ℝ)|
      |(SCAng.fwd d)^[b - 1] 0 - 1 / (d : ℝ)| := by
    simp only [SCAng.sandI, Set.mem_uIcc] at hy
    set e1 := (SCAng.fwd d)^[b] 0 - 1 / (d : ℝ)
    set e2 := (SCAng.fwd d)^[b - 1] 0 - 1 / (d : ℝ)
    have hle1 := le_max_left |e1| |e2|
    have hle2 := le_max_right |e1| |e2|
    rcases hy with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ <;>
    (rw [abs_le]; constructor <;>
      linarith only [hlo, hhi, hle1, hle2, le_abs_self e1, neg_abs_le e1, le_abs_self e2, neg_abs_le e2])
  calc (d : ℝ) * |y - 1 / (d : ℝ)|
      ≤ (d : ℝ) * max |(SCAng.fwd d)^[b] 0 - 1 / (d : ℝ)| |(SCAng.fwd d)^[b - 1] 0 - 1 / (d : ℝ)| :=
        mul_le_mul_of_nonneg_left h1 hd0.le
    _ = max ((d : ℝ) * |(SCAng.fwd d)^[b] 0 - 1 / (d : ℝ)|)
          ((d : ℝ) * |(SCAng.fwd d)^[b - 1] 0 - 1 / (d : ℝ)|) := by
        rw [mul_max_of_nonneg _ _ hd0.le]
    _ ≤ 4 * s₀ := max_le hb_end1 hb_end2

end SandWidth

/-! ## 2. Neutral block transfer bound `|blkA L p* τ s| ≤ d^{-α L}` from `blocks_spec_k5` -/

section NeutralBlkA

variable {d : ℕ} (hd : 2 ≤ d)

private lemma sub_full_eq {n : ℕ} :
    ∀ (h : ℕ) (p : Pos n), p.length ≤ h → (PTree.full (n := n) h).sub p = some (PTree.full (h - p.length))
  | h, [], _ => by simp
  | 0, _ :: _, hp => by simp at hp
  | h + 1, i :: p, hp => by
      simp only [PTree.full, PTree.sub_cons, List.length_cons, Nat.succ_sub_succ]
      exact sub_full_eq h p (by simpa using hp)

private lemma continuousAt_prod_finset {α ι : Type*} [TopologicalSpace α] [DecidableEq ι]
    (s : Finset ι) {f : ι → α → ℝ} {x : α} (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun a => ∏ i ∈ s, f i a) x := by
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a s ha ih =>
    have h1 : (fun y => ∏ i ∈ insert a s, f i y) = fun y => f a y * ∏ i ∈ s, f i y := by
      funext y; exact Finset.prod_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self _ _)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuousAt_fullV {n : ℕ} (hd' : 2 ≤ n + 1) :
    ∀ h : ℕ, ContinuousAt (fun t : Pos n → ℝ => fullV (𝕜 := ℝ) h t) (fun _ => pN n)
  | 0 => by
    unfold fullV
    exact continuousAt_apply [] _
  | h + 1 => by
    have ih := continuousAt_fullV hd' h
    have hval : fullV (𝕜 := ℝ) h (fun _ : Pos n => pN n) = pN n := by
      clear ih
      induction h with
      | zero => rfl
      | succ k ihk =>
        simp only [fullV, ihk]
        have hfix := SCAng.fwd_fixed hd'
        simpa [psiK, SCAng.fwd, pN, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hfix
    have hch (i : Fin (n + 1)) :
        ContinuousAt (fun t : Pos n → ℝ => fullV (𝕜 := ℝ) h (fun δ => t (i :: δ))) (fun _ => pN n) :=
      ih.comp (continuousAt_pi.mpr fun δ => continuousAt_apply (i :: δ) _)
    have hprod := continuousAt_prod_finset (Finset.univ : Finset (Fin (n + 1)))
      (f := fun i (t : Pos n → ℝ) => 1 - fullV (𝕜 := ℝ) h (fun δ => t (i :: δ)))
      (x := fun _ => pN n) (fun i _ => continuousAt_const.sub (hch i))
    have hscale : ContinuousAt (fun _ : Pos n → ℝ => lamc (n + 1)) (fun _ => pN n) :=
      continuousAt_const
    have hone : ContinuousAt (fun _ : Pos n → ℝ => (1 : ℝ)) (fun _ => pN n) :=
      continuousAt_const
    unfold fullV psiK
    refine (hscale.mul hprod).div (hone.add (hscale.mul hprod)) ?_
    have hp : 0 ≤ lamc (n + 1) * ∏ _i : Fin (n + 1), (1 - pN n) := by
      have hl := lamc_pos hd'
      have hp1 := pN_lt_one hd'
      exact mul_nonneg hl.le (Finset.prod_nonneg fun _ _ => by linarith)
    change 1 + lamc (n + 1) * ∏ _i : Fin (n + 1), (1 - fullV (𝕜 := ℝ) h (fun _ => pN n)) ≠ 0
    rw [hval]
    linarith

private lemma fullV_bK_mem01 {n : ℕ} (hd' : 2 ≤ n + 1) :
    ∀ (h : ℕ) (τ : Pos n → Bool),
      0 ≤ fullV (𝕜 := ℝ) h (fun δ => bK (𝕜 := ℝ) (τ δ)) ∧
        fullV (𝕜 := ℝ) h (fun δ => bK (𝕜 := ℝ) (τ δ)) ≤ 1
  | 0, τ => by cases h : τ [] <;> simp [fullV, bK, h]
  | h + 1, τ => by
      simp only [fullV]
      have hlive := P8.live_psi hd'
        (fun i => fullV (𝕜 := ℝ) h (fun δ => bK (𝕜 := ℝ) (τ (i :: δ))))
        (fun i => fullV_bK_mem01 hd' h (fun δ => τ (i :: δ)))
      exact ⟨hlive.1, hlive.lt.le⟩

private lemma continuousAt_blkA {n : ℕ} (hd' : 2 ≤ n + 1) :
    ∀ (h : ℕ) (τ : Pos n → Bool) (s : Pos n),
      ContinuousAt (fun t : Pos n → ℝ => blkA (𝕜 := ℝ) h t τ s) (fun _ => pN n) := by
  intro h
  induction h with
  | zero => intro τ s; unfold blkA; exact continuousAt_const
  | succ h ih =>
    intro τ s
    cases s with
    | nil => unfold blkA; exact continuousAt_const
    | cons j s' =>
      unfold blkA
      have hfull_eq : ∀ k : ℕ, fullV (𝕜 := ℝ) k (fun _ : Pos n => pN n) = pN n := by
        intro k
        induction k with
        | zero => rfl
        | succ k ihk =>
          simp only [fullV, ihk]
          have hfix := SCAng.fwd_fixed hd'
          simpa [psiK, SCAng.fwd, pN, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hfix
      have hp_pos := pN_pos hd'
      have hp_lt1 := pN_lt_one hd'
      have hch (k : Fin (n + 1)) :
          ContinuousAt (fun t : Pos n → ℝ => fullV (𝕜 := ℝ) h (fun δ => t (k :: δ))) (fun _ => pN n) :=
        (continuousAt_fullV hd' h).comp (continuousAt_pi.mpr fun δ => continuousAt_apply (k :: δ) _)
      have hhK (τ' : Pos n → Bool) (k : Fin (n + 1)) :
          ContinuousAt (fun t : Pos n → ℝ => hK (𝕜 := ℝ) h t τ' k) (fun _ => pN n) := by
        unfold hK
        have hden : ContinuousAt
            (fun t : Pos n → ℝ => 1 - fullV (𝕜 := ℝ) h (fun δ => t (k :: δ))) (fun _ => pN n) :=
          continuousAt_const.sub (hch k)
        exact continuousAt_const.div hden (by
          dsimp only
          rw [hfull_eq]
          exact (sub_pos.mpr hp_lt1).ne')
      have hhK_nn (τ' : Pos n → Bool) (k : Fin (n + 1)) :
          0 ≤ hK (𝕜 := ℝ) h (fun _ => pN n) τ' k := by
        unfold hK
        rw [hfull_eq]
        have hpin := (fullV_bK_mem01 hd' h (fun δ => τ' (k :: δ))).2
        exact div_nonneg (by linarith) (by linarith)
      have hk2 : ContinuousAt (fun t : Pos n → ℝ => k2F (𝕜 := ℝ) h t τ j (j :: s')) (fun _ => pN n) := by
        unfold k2F
        have htop := continuousAt_fullV hd' (h + 1)
        refine (((((htop.mul (continuousAt_const.sub htop)).div
            (continuousAt_const.sub (hch j)) (by simp [hfull_eq]; linarith)).neg).mul
            (continuousAt_prod_finset _ fun k _ => hhK τ k)).div
            ((continuousAt_const.sub htop).add (htop.mul (continuousAt_prod_finset _ fun k _ =>
              hhK (Function.update τ (j :: s') true) k))) ?_)
        simp only [hfull_eq]
        have hprod : 0 ≤ ∏ k : Fin (n + 1), hK (𝕜 := ℝ) h (fun _ => pN n)
            (Function.update τ (j :: s') true) k :=
          Finset.prod_nonneg fun k _ => hhK_nn _ k
        nlinarith
      have htail : ContinuousAt (fun t : Pos n → ℝ => blkA (𝕜 := ℝ) h (fun δ => t (j :: δ)) (fun δ => τ (j :: δ)) s') (fun _ => pN n) := by
        have hcomp := ContinuousAt.comp
          (g := fun t : Pos n → ℝ => blkA (𝕜 := ℝ) h t (fun δ => τ (j :: δ)) s')
          (f := fun (t : Pos n → ℝ) (δ : Pos n) => t (j :: δ))
          (x := fun _ => pN n)
          (ih (fun δ => τ (j :: δ)) s')
          (continuousAt_pi.mpr fun δ => continuousAt_apply (j :: δ) _)
        exact hcomp
      exact hk2.mul htail

private lemma fullV_eq_of_eq_len {n : ℕ} :
    ∀ (h : ℕ) (t₁ t₂ : Pos n → ℝ),
      (∀ γ, γ.length = h → t₁ γ = t₂ γ) →
      fullV (𝕜 := ℝ) h t₁ = fullV (𝕜 := ℝ) h t₂
  | 0, t₁, t₂, ht => by simp [fullV, ht [] rfl]
  | h + 1, t₁, t₂, ht => by
      simp only [fullV]
      congr 1; funext i
      exact fullV_eq_of_eq_len h _ _ fun γ hγ => ht (i :: γ) (by simp [hγ])

private lemma blkA_eq_of_eq_len {n : ℕ} :
    ∀ (h : ℕ) (t₁ t₂ : Pos n → ℝ) (τ : Pos n → Bool) (s : Pos n),
      (∀ γ, γ.length = h → t₁ γ = t₂ γ) →
      blkA (𝕜 := ℝ) h t₁ τ s = blkA (𝕜 := ℝ) h t₂ τ s
  | 0, _, _, _, _, _ => rfl
  | h + 1, t₁, t₂, τ, [], _ => rfl
  | h + 1, t₁, t₂, τ, j :: s', ht => by
      simp only [blkA]
      have hk2 : k2F (𝕜 := ℝ) h t₁ τ j (j :: s') = k2F (𝕜 := ℝ) h t₂ τ j (j :: s') := by
        have htop := fullV_eq_of_eq_len (h + 1) t₁ t₂ ht
        have hch : ∀ k : Fin (n + 1),
            fullV (𝕜 := ℝ) h (fun δ => t₁ (k :: δ)) = fullV (𝕜 := ℝ) h (fun δ => t₂ (k :: δ)) :=
          fun k => fullV_eq_of_eq_len h _ _ fun γ hγ => ht (k :: γ) (by simp [hγ])
        unfold k2F hK
        simp only [htop, hch]
      rw [hk2, blkA_eq_of_eq_len h _ _ _ s' fun γ hγ => ht (j :: γ) (by simp [hγ])]

/-- **Exact neutral block transfer bound at `D0.len d (D0.small hd ε)`**:
From `ConcreteCA1.L.blocks_spec_k5` alone, for every shell step `s` of length `L = D0.len` and
every spin table `τ`, `|blkA L (fun _ => pN (d - 1)) τ s| ≤ d^{-α L}`. -/
theorem blkA_neutral_le_dpow (ε : ℝ) (h : 0 < ε)
    (τ : Pos (d - 1) → Bool) (s : Pos (d - 1))
    (hs : s.length = D0.len d (D0.small hd ε)) :
    |blkA (𝕜 := ℝ) (D0.len d (D0.small hd ε)) (fun _ => pN (d - 1)) τ s| ≤
      dpow (d - 1) (ConcreteCA1.L.alphaK5T d (D0.small hd ε) * (D0.len d (D0.small hd ε) : ℝ)) := by
  have hd' : 2 ≤ d - 1 + 1 := by omega
  have hcast : d - 1 + 1 = d := by omega
  set s₀ := D0.small hd ε
  have hs₀_pos : 0 < s₀ := D0.small_pos hd h
  set L := D0.len d s₀
  have hL8 : 8 ≤ L := le_max_left 8 _
  have hL1 : 1 ≤ L := by omega
  have hL_ge : ConcreteCA1.L.LblkT d s₀ ≤ L := le_max_right 8 _
  set α := ConcreteCA1.L.alphaK5T d s₀
  set b₀ := ConcreteCA1.L.bblkT d s₀
  have hb₀2 : 2 ≤ b₀ := (ConcreteCA1.L.blocks_pos d s₀).2
  -- Step 1: For every `m ≥ 1`, `|blkA L p* τ s| ^ m ≤ 2 * CK5 (d - 1) L 0 * d^{-α (m * L + 5)}`
  have hm_bound : ∀ m : ℕ, 1 ≤ m →
      |blkA (𝕜 := ℝ) L (fun _ => pN (d - 1)) τ s| ^ m ≤
        2 * CK5 (d - 1) L 0 * dpow (d - 1) (α * ((m * L + 5 : ℕ) : ℝ)) := by
    intro m hm
    let J : ℕ → Fin (d - 1 + 1) := fun k => s.getD (k % L) ⟨0, Nat.succ_pos _⟩
    have hJ_seg : ∀ k : ℕ,
        ((SC.Phi.K4.chainPath J (m * L)).take ((k + 1) * L)).drop (k * L) =
          if k < m then s else [] := by
      intro k
      by_cases hk : k < m
      · rw [if_pos hk]
        apply List.ext_getElem
        · simp only [SC.Phi.K4.chainPath, List.length_drop, List.length_take, List.length_map,
            List.length_range]
          have h1 : (k + 1) * L ≤ m * L := Nat.mul_le_mul_right L hk
          have h2 : (k + 1) * L = k * L + L := by ring
          rw [min_eq_left h1, hs]; omega
        · intro i hi1 hi2
          simp only [List.getElem_drop, List.getElem_take, SC.Phi.K4.chainPath,
            List.getElem_map, List.getElem_range]
          have hiL : i < L := by omega
          have hmod : (k * L + i) % L = i := by
            rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hiL]
          simp only [J, hmod, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2,
            Option.getD_some]
      · rw [if_neg hk]
        apply List.eq_nil_of_length_eq_zero
        simp only [SC.Phi.K4.chainPath, List.length_drop, List.length_take, List.length_map,
          List.length_range]
        have : m * L ≤ k * L := Nat.mul_le_mul_right L (by omega)
        omega
    -- Define `σ_base` carrying `τ` on every shell `chainPath J (k * L) ++ u` (`k < m, u.length = L`)
    let σ_base : Pos (d - 1) → Bool := fun p =>
      if hlen : L ≤ p.length ∧ p.length % L = 0 ∧ p.length ≤ m * L then
        τ (p.drop (p.length - L))
      else false
    have hlam : lamK 0 (m * L + 5) 0 = (m * L : ℝ) + 1 := by
      unfold lamK; push_cast; ring
    have hla : la L (lamK 0 (m * L + 5) 0) = m * L := by
      rw [hlam]; unfold la
      have hL0 : (L : ℝ) ≠ 0 := by positivity
      have hdiv : ((m * L : ℝ) + 1 - 1) / (L : ℝ) = (m : ℝ) := by
        rw [add_sub_cancel_right]; field_simp [hL0]
      rw [hdiv, Nat.floor_natCast, mul_comm]
    have ha_eq : k4a L 0 0 (m * L + 5) J = SC.Phi.K4.chainPath J (m * L) := by
      unfold k4a; rw [hla]
    have ha_len : (k4a L 0 0 (m * L + 5) J).length = m * L := by
      rw [ha_eq, SC.Phi.K4.chainPath, List.length_map, List.length_range]
    -- For every `b' ≥ b₀`, build `T = full (m * L + L + b' + 2)` and extract `|Q_a(b')|`
    have hb'_bound : ∀ b' : ℕ, b₀ ≤ b' →
        let T := PTree.full (n := d - 1) (m * L + L + b' + 2)
        let a := k4a L 0 0 (m * L + 5) J
        |∏ k ∈ range m, blkA (𝕜 := ℝ) L
            (fun γ => tf T σ_base (some (a, pN (d - 1))) (a.take (k * L) ++ γ)) τ s| ≤
          2 * CK5 (d - 1) L 0 * dpow (d - 1) (α * ((m * L + 5 : ℕ) : ℝ)) := by
      intro b' hb'
      dsimp only
      set T := PTree.full (n := d - 1) (m * L + L + b' + 2)
      set a := k4a L 0 0 (m * L + 5) J
      have hstop : StopOK L b' T (fun _ => false) := fun _ hr => by simp at hr
      have hk4c : SC.Phi.K4.k4case2 L b' 0 0 (m * L + 5) T J (fun p => (fun _ : Pos (d - 1) => false) p = true) = .c := by
        unfold SC.Phi.K4.k4case2
        have hpos : m * L ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
        have hdiv : m * L / L = m := Nat.mul_div_cancel m (by omega)
        simp only [hla, hpos, hdiv, Bool.false_eq_true, and_false, exists_false, ↓reduceIte]
        rw [if_neg]
        rintro (⟨k, hk, hnr⟩ | ⟨j, hj, hex⟩)
        · rw [hla, Nat.mul_div_cancel m (by omega)] at hk
          unfold SC.Phi.K4.notRegAt at hnr
          have hlen : (SC.Phi.K4.chainPath J (k * L)).length = k * L := by
            simp [SC.Phi.K4.chainPath]
          have hle : k * L ≤ m * L + L + b' + 2 := by
            have := Nat.mul_le_mul_right L hk; omega
          rw [sub_full_eq _ _ (by omega), hlen] at hnr
          dsimp only at hnr
          rw [mn_full] at hnr
          have := Nat.mul_le_mul_right L hk
          omega
        · rw [hla] at hj
          unfold SC.Phi.K4.exitsAt at hex
          have hlen : (SC.Phi.K4.chainPath J j).length = j := by simp [SC.Phi.K4.chainPath]
          rw [sub_full_eq _ _ (by omega), hlen] at hex
          rcases hex with h1 | h2
          · have hmn := mn_full (n := d - 1) (m * L + L + b' + 2 - j)
            rw [Option.some.inj h1] at hmn; simp [PTree.mn] at hmn; omega
          · cases h2
      have hk4cF : SC.Phi.K4.k4case2 L b' 0 0 (m * L + 5) T J (fun _ => False) = .c := by
        simpa using hk4c
      have hact : actT b' T (fun _ => false) (fun _ => false) = T := actT_false_eq b' T
      have hk5_at : ∀ σ' : Pos (d - 1) → Bool,
          |k4U L b' 0 0 (m * L + 5) T J (fun _ => False) T (isRegOf L b' T (fun _ => false)) false σ'| ≤
            CK5 (d - 1) L 0 * dpow (d - 1) (α * ((m * L + 5 : ℕ) : ℝ)) := by
        intro σ'
        have h5 := ConcreteCA1.L.blocks_spec_k5 hd hs₀_pos L hL_ge b' hb' 0 0 le_rfl one_pos
          (m * L + 5) T (fun _ => false) hstop (fun _ => false) J false σ'
        rw [hact, sub_zero, mul_one] at h5
        simpa using h5
      -- Difference between `σ0 := update σ_base a false` and `σ1 := update σ_base a true`
      let σ0 := Function.update σ_base a false
      let σ1 := Function.update σ_base a true
      have hdiff_le : |k4U L b' 0 0 (m * L + 5) T J (fun _ => False) T
            (isRegOf L b' T (fun _ => false)) false σ0 -
          k4U L b' 0 0 (m * L + 5) T J (fun _ => False) T
            (isRegOf L b' T (fun _ => false)) false σ1| ≤
          2 * CK5 (d - 1) L 0 * dpow (d - 1) (α * ((m * L + 5 : ℕ) : ℝ)) := by
        have h1 := hk5_at σ0
        have h2 := hk5_at σ1
        have htri := abs_sub (k4U L b' 0 0 (m * L + 5) T J (fun _ => False) T
            (isRegOf L b' T (fun _ => false)) false σ0)
          (k4U L b' 0 0 (m * L + 5) T J (fun _ => False) T
            (isRegOf L b' T (fun _ => false)) false σ1)
        linarith
      -- `tv` and `tvO` agree on `σ0`, `σ1`, and `σ_base` because `a.length = m * L < m * L + L + b' + 2`
      have hval_eq : ∀ (h : ℕ) (f₁ f₂ : Pos (d - 1) → ℝ),
          (∀ p, p.length = h → f₁ p = f₂ p) →
          Bridge.val (PTree.full (n := d - 1) h) f₁ = Bridge.val (PTree.full (n := d - 1) h) f₂ := by
        intro h
        induction h with
        | zero => intro f₁ f₂ hf; simp [PTree.full, Bridge.val, hf [] rfl]
        | succ h ih =>
          intro f₁ f₂ hf
          simp only [PTree.full, Bridge.val]
          congr 1; funext i
          exact ih _ _ fun p hp => hf (i :: p) (by simp [hp])
      have htv_eq : ∀ σ' : Pos (d - 1) → Bool, (∀ p, p.length = m * L + L + b' + 2 → σ' p = σ_base p) →
          tv T σ' [] = tv T σ_base [] := by
        intro σ' hσ'
        simp only [tv, Bridge.occ, PTree.sub_nil, T]
        exact hval_eq _ _ _ fun p hp => by simp [sp, hσ' p hp]
      have htvO_eq : ∀ σ' : Pos (d - 1) → Bool, (∀ p, p ≠ a → σ' p = σ_base p) →
          ∀ q, tvO T σ' a (pN (d - 1)) q = tvO T σ_base a (pN (d - 1)) q := by
        intro σ' hσ' q
        have hcut_val : ∀ (t : PTree (d - 1)) (pre : Pos (d - 1)),
            Bridge.val t (fun δ => if pre ++ δ = a then pN (d - 1) else sp σ' (pre ++ δ)) =
            Bridge.val t (fun δ => if pre ++ δ = a then pN (d - 1) else sp σ_base (pre ++ δ)) := by
          intro t
          induction t with
          | leaf =>
            intro pre; simp only [Bridge.val, List.append_nil]
            split_ifs with h1
            · rfl
            · simp [sp, hσ' pre h1]
          | node c ih =>
            intro pre; simp only [Bridge.val]
            congr 1; funext i
            have := ih i (pre ++ [i])
            simpa [List.append_assoc] using this
        unfold tvO Bridge.occ
        cases hsub : (cutAt T a).sub q with
        | none => rfl
        | some s' => exact hcut_val s' q
      have hσ0_ne : ∀ p, p ≠ a → σ0 p = σ_base p := fun p hp => Function.update_of_ne hp false σ_base
      have hσ1_ne : ∀ p, p ≠ a → σ1 p = σ_base p := fun p hp => Function.update_of_ne hp true σ_base
      have hσ0_leaf : ∀ p, p.length = m * L + L + b' + 2 → σ0 p = σ_base p := fun p hp =>
        hσ0_ne p fun he => by rw [he, ha_len] at hp; omega
      have hσ1_leaf : ∀ p, p.length = m * L + L + b' + 2 → σ1 p = σ_base p := fun p hp =>
        hσ1_ne p fun he => by rw [he, ha_len] at hp; omega
      -- Evaluate `k3Q` on `σ0` and `σ1` via `k3Q_prod`
      have hreach := k4c_reach (n := d - 1) hL1 hk4c
      obtain ⟨m', hm'1, hm'len, hm'reg⟩ := hreach
      have hm'_eq : m' = m := by
        have h1 : m' * L = m * L := by rw [← hm'len, ha_len]
        exact Nat.eq_of_mul_eq_mul_right (by omega) h1
      rw [hm'_eq] at hm'1 hm'len hm'reg
      have hQ_eq : ∀ σ' : Pos (d - 1) → Bool, (∀ p, p ≠ a → σ' p = σ_base p) →
          k3Q L T (isRegOf L b' T (fun _ => false)) (some (a, pN (d - 1))) false σ' a =
          ∏ k ∈ range m, blkA (𝕜 := ℝ) L
            (fun γ => tf T σ_base (some (a, pN (d - 1))) (a.take (k * L) ++ γ)) τ s := by
        intro σ' hσ'
        rw [k3Q_prod L hL1 T _ _ false σ' a m ha_len hm'reg]
        refine Finset.prod_congr rfl fun k hk => ?_
        have hkm : k < m := Finset.mem_range.mp hk
        have hparF : parS false σ' (a.take (k * L)) = false := by
          unfold parS
          by_cases hk0 : k = 0
          · subst hk0; simp
          · have hne : a.take (k * L) ≠ [] := by
              intro h0
              have hlen0 := congrArg List.length h0
              rw [List.length_take, ha_len, min_eq_left (Nat.mul_le_mul_right L hkm.le),
                List.length_nil] at hlen0
              have : 1 ≤ k * L := Nat.mul_pos (by omega) (by omega)
              omega
            rw [if_neg hne]
            have hdl_len : (a.take (k * L)).dropLast.length = k * L - 1 := by
              rw [List.length_dropLast, List.length_take, ha_len,
                min_eq_left (Nat.mul_le_mul_right L hkm.le)]
            have hne_a : (a.take (k * L)).dropLast ≠ a := by
              intro he; rw [he, ha_len] at hdl_len
              have hle1 := Nat.mul_le_mul_right L hkm.le
              have hpos1 : 1 ≤ m * L := Nat.mul_pos (by omega) (by omega)
              omega
            rw [hσ' _ hne_a]
            simp only [σ_base]
            rw [dif_neg]
            rintro ⟨_, hmod, _⟩
            rw [hdl_len] at hmod
            have h1 : k * L - 1 = (k - 1) * L + (L - 1) := by
              cases k with
              | zero => omega
              | succ k' => simp [Nat.succ_mul]; omega
            rw [h1, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod,
              Nat.mod_eq_of_lt (by omega : L - 1 < L)] at hmod
            omega
        have hseg : (a.take ((k + 1) * L)).drop (k * L) = s := by
          rw [ha_eq, hJ_seg k, if_pos hkm]
        rw [bA, if_neg (by rw [hparF]; decide), hseg]
        -- Show `blkA` agrees after replacing `σ'` with `τ` and `tf σ'` with `tf σ_base`
        have htf_eq : (fun γ => tf T σ' (some (a, pN (d - 1))) (a.take (k * L) ++ γ)) =
            (fun γ => tf T σ_base (some (a, pN (d - 1))) (a.take (k * L) ++ γ)) := by
          funext γ; exact htvO_eq σ' hσ' _
        rw [htf_eq]
        -- `blkA` only depends on shell spins at length `L` except at `s` (`blkA_omit`)
        have hblkA_congr : ∀ (h : ℕ) (t : Pos (d - 1) → ℝ) (τ₁ τ₂ : Pos (d - 1) → Bool) (u : Pos (d - 1)),
            (∀ w, w.length = h → w ≠ u → τ₁ w = τ₂ w) →
            blkA (𝕜 := ℝ) h t τ₁ u = blkA (𝕜 := ℝ) h t τ₂ u := by
          intro h
          induction h with
          | zero => intro t τ₁ τ₂ u _; rfl
          | succ h ih =>
            intro t τ₁ τ₂ u hτ
            cases u with
            | nil => rfl
            | cons j u' =>
              simp only [blkA]
              have hk2_eq : k2F (𝕜 := ℝ) h t τ₁ j (j :: u') = k2F (𝕜 := ℝ) h t τ₂ j (j :: u') := by
                unfold k2F
                have hhK1 : ∀ i ∈ Finset.univ.filter (· < j), hK (𝕜 := ℝ) h t τ₁ i = hK (𝕜 := ℝ) h t τ₂ i := by
                  intro i hi
                  have hij : i ≠ j := ne_of_lt (Finset.mem_filter.mp hi).2
                  unfold hK; congr 2
                  have hfv : ∀ (r : ℕ) (f₁ f₂ : Pos (d - 1) → ℝ),
                      (∀ w, w.length = r → f₁ w = f₂ w) → fullV (𝕜 := ℝ) r f₁ = fullV (𝕜 := ℝ) r f₂ := by
                    intro r; induction r with
                    | zero => intro f₁ f₂ hf; simp [fullV, hf [] rfl]
                    | succ r ihr =>
                      intro f₁ f₂ hf; simp only [fullV]; congr 1; funext x
                      exact ihr _ _ fun w hw => hf (x :: w) (by simp [hw])
                  exact hfv h _ _ fun w hw => by
                    rw [hτ (i :: w) (by simp [hw]) (fun he => hij (List.cons.inj he).1)]
                have hhK2 : ∀ i : Fin (d - 1 + 1),
                    hK (𝕜 := ℝ) h t (Function.update τ₁ (j :: u') true) i =
                    hK (𝕜 := ℝ) h t (Function.update τ₂ (j :: u') true) i := by
                  intro i
                  unfold hK; congr 2
                  have hfv : ∀ (r : ℕ) (f₁ f₂ : Pos (d - 1) → ℝ),
                      (∀ w, w.length = r → f₁ w = f₂ w) → fullV (𝕜 := ℝ) r f₁ = fullV (𝕜 := ℝ) r f₂ := by
                    intro r; induction r with
                    | zero => intro f₁ f₂ hf; simp [fullV, hf [] rfl]
                    | succ r ihr =>
                      intro f₁ f₂ hf; simp only [fullV]; congr 1; funext x
                      exact ihr _ _ fun w hw => hf (x :: w) (by simp [hw])
                  exact hfv h _ _ fun w hw => by
                    by_cases he : i :: w = j :: u'
                    · simp [he]
                    · simp [he, hτ (i :: w) (by simp [hw]) he]
                rw [Finset.prod_congr rfl hhK1, Finset.prod_congr rfl fun i _ => hhK2 i]
              rw [hk2_eq, ih _ _ _ u' fun w hw hne => hτ (j :: w) (by simp [hw]) (by simpa)]
        refine hblkA_congr L _ _ τ s fun w hw hne => ?_
        have hlen_aw : (a.take (k * L) ++ w).length = (k + 1) * L := by
          rw [List.length_append, List.length_take, ha_len,
            min_eq_left (Nat.mul_le_mul_right L hkm.le), hw]; ring
        have hne_a : a.take (k * L) ++ w ≠ a := by
          intro he
          by_cases hkm1 : k + 1 = m
          · have htake : a.take (k * L) ++ (a.take ((k + 1) * L)).drop (k * L) = a := by
              rw [hkm1, ← ha_len, List.take_length, List.take_append_drop]
            rw [hseg] at htake
            exact hne (List.append_cancel_left (he.trans htake.symm))
          · have := congrArg List.length he
            rw [hlen_aw, ha_len] at this
            have : k + 1 = m := Nat.eq_of_mul_eq_mul_right (by omega) this
            exact hkm1 this
        rw [hσ' _ hne_a]
        simp only [σ_base]
        rw [dif_pos]
        · have hsub : (a.take (k * L) ++ w).length - L = k * L := by
            rw [hlen_aw, Nat.add_mul, one_mul, Nat.add_sub_cancel]
          rw [hsub]
          have htake_len : (a.take (k * L)).length = k * L := by
            rw [List.length_take, ha_len, min_eq_left (Nat.mul_le_mul_right L hkm.le)]
          have hdrop := List.drop_left (l₁ := a.take (k * L)) (l₂ := w)
          rw [htake_len] at hdrop
          rw [hdrop]
        · refine ⟨by rw [hlen_aw]; exact Nat.le_mul_of_pos_left L (by omega),
            by rw [hlen_aw]; exact Nat.mul_mod_left (k + 1) L,
            by rw [hlen_aw]; exact Nat.mul_le_mul_right L hkm⟩
      -- Evaluate `yT` on `σ0` vs `σ1`
      have hpar_a : ∀ σ' : Pos (d - 1) → Bool, (∀ p, p ≠ a → σ' p = σ_base p) →
          parS false σ' a = false := by
        intro σ' hσ'
        unfold parS
        have hmL_pos : 1 ≤ m * L := Nat.mul_pos (by omega) (by omega)
        have ha_ne : a ≠ [] := fun h0 => by rw [h0, List.length_nil] at ha_len; omega
        rw [if_neg ha_ne]
        have hdl_len : a.dropLast.length = m * L - 1 := by rw [List.length_dropLast, ha_len]
        have hne : a.dropLast ≠ a := fun he => by rw [he, ha_len] at hdl_len; omega
        rw [hσ' _ hne]
        simp only [σ_base]
        rw [dif_neg]
        rintro ⟨_, hmod, _⟩
        rw [hdl_len] at hmod
        have h1 : m * L - 1 = (m - 1) * L + (L - 1) := by
          cases m with
          | zero => omega
          | succ m' => simp [Nat.succ_mul]; omega
        rw [h1, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod,
          Nat.mod_eq_of_lt (by omega : L - 1 < L)] at hmod
        omega
      have hy0 : yT (pN (d - 1)) false σ0 a = pN (d - 1) := by
        unfold yT sp; rw [hpar_a σ0 hσ0_ne]; simp [σ0, bv]
      have hy1 : yT (pN (d - 1)) false σ1 a = pN (d - 1) - 1 := by
        unfold yT sp; rw [hpar_a σ1 hσ1_ne]; simp [σ1, bv]
      have hk4_diff : k4U L b' 0 0 (m * L + 5) T J (fun _ => False) T
            (isRegOf L b' T (fun _ => false)) false σ0 -
          k4U L b' 0 0 (m * L + 5) T J (fun _ => False) T
            (isRegOf L b' T (fun _ => false)) false σ1 =
          ∏ k ∈ range m, blkA (𝕜 := ℝ) L
            (fun γ => tf T σ_base (some (a, pN (d - 1))) (a.take (k * L) ++ γ)) τ s := by
        unfold k4U
        rw [hk4cF]
        dsimp only
        rw [htv_eq σ0 hσ0_leaf, htv_eq σ1 hσ1_leaf,
          htvO_eq σ0 hσ0_ne [], htvO_eq σ1 hσ1_ne [],
          hQ_eq σ0 hσ0_ne, hQ_eq σ1 hσ1_ne, hy0, hy1]
        ring
      rwa [hk4_diff] at hdiff_le
    -- Step 2: Send `b' → ∞` in `hb'_bound` using `SC.Proj.shell_in_sand`, `SCAng.sand_width`,
    -- and `continuousAt_blkA` on the clamped shell table `tClamp`
    let tClamp : ℕ → ℕ → Pos (d - 1) → ℝ := fun b' k γ =>
      if γ.length = L then
        tf (PTree.full (n := d - 1) (m * L + L + b' + 2)) σ_base
          (some (k4a L 0 0 (m * L + 5) J, pN (d - 1))) ((k4a L 0 0 (m * L + 5) J).take (k * L) ++ γ)
      else pN (d - 1)
    let g : ℕ → ℝ := fun b' =>
      |∏ k ∈ range m, blkA (𝕜 := ℝ) L (tClamp b' k) τ s|
    have hg_tend : Tendsto g atTop (𝓝 (|blkA (𝕜 := ℝ) L (fun _ => pN (d - 1)) τ s| ^ m)) := by
      have hlim_val : |blkA (𝕜 := ℝ) L (fun _ => pN (d - 1)) τ s| ^ m =
          |∏ _k ∈ range m, blkA (𝕜 := ℝ) L (fun _ => pN (d - 1)) τ s| := by
        rw [Finset.prod_const, Finset.card_range, abs_pow]
      rw [hlim_val]
      refine (continuous_abs.tendsto _).comp (tendsto_finsetProd (range m) fun k hk => ?_)
      have hkm : k < m := Finset.mem_range.mp hk
      refine (continuousAt_blkA hd' L τ s).tendsto.comp (tendsto_pi_nhds.mpr fun γ => ?_)
      by_cases hγL : γ.length = L
      · obtain ⟨Cw, hCw, hw⟩ := SCAng.sand_width hd
        rw [Metric.tendsto_atTop]
        intro δ hδ
        obtain ⟨N, hN⟩ := exists_nat_gt ((Cw / δ) ^ 2)
        refine ⟨max b₀ (max 1 N), fun b' hb' => ?_⟩
        have hb'1 : 1 ≤ b' := le_trans (le_trans (le_max_left 1 N) (le_max_right b₀ _)) hb'
        have hb'N : N ≤ b' := le_trans (le_trans (le_max_right 1 N) (le_max_right b₀ _)) hb'
        set T := PTree.full (n := d - 1) (m * L + L + b' + 2)
        have hstop : StopOK L b' T (fun _ => false) := fun _ hr => by simp at hr
        have hact : actT b' T (fun _ => false) (fun _ => false) = T := actT_false_eq b' T
        have hk4c : SC.Phi.K4.k4case2 L b' 0 0 (m * L + 5) T J
            (fun p => (fun _ : Pos (d - 1) => false) p = true) = .c := by
          unfold SC.Phi.K4.k4case2
          have hpos : m * L ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
          have hdiv : m * L / L = m := Nat.mul_div_cancel m (by omega)
          simp only [hla, hpos, hdiv, Bool.false_eq_true, and_false, exists_false, ↓reduceIte]
          rw [if_neg]
          rintro (⟨k', hk', hnr⟩ | ⟨j, hj, hex⟩)
          · rw [hla, Nat.mul_div_cancel m (by omega)] at hk'
            unfold SC.Phi.K4.notRegAt at hnr
            have hlen : (SC.Phi.K4.chainPath J (k' * L)).length = k' * L := by
              simp [SC.Phi.K4.chainPath]
            have hle : k' * L ≤ m * L + L + b' + 2 := by
              have := Nat.mul_le_mul_right L hk'; omega
            rw [sub_full_eq _ _ (by omega), hlen] at hnr
            dsimp only at hnr
            rw [mn_full] at hnr
            have := Nat.mul_le_mul_right L hk'
            omega
          · rw [hla] at hj
            unfold SC.Phi.K4.exitsAt at hex
            have hlen : (SC.Phi.K4.chainPath J j).length = j := by simp [SC.Phi.K4.chainPath]
            rw [sub_full_eq _ _ (by omega), hlen] at hex
            rcases hex with h1 | h2
            · have hmn := mn_full (n := d - 1) (m * L + L + b' + 2 - j)
              rw [Option.some.inj h1] at hmn; simp [PTree.mn] at hmn; omega
            · cases h2
        have hshell := SC.Proj.shell_in_sand (n := d - 1) hd' hL1 hb'1 hstop (fun _ => false)
          hk4c σ_base k
          (by rw [hla, Nat.mul_div_cancel m (by omega)]; exact hkm)
          γ ((SC.Proj.mem_leaves_full L γ).mpr hγL)
        rw [hact] at hshell
        have htake_eq : (k4a L 0 0 (m * L + 5) J).take (k * L) = SC.Phi.K4.chainPath J (k * L) := by
          rw [ha_eq]
          apply List.ext_getElem
          · simp only [List.length_take, SC.Phi.K4.chainPath, List.length_map, List.length_range]
            exact min_eq_left (Nat.mul_le_mul_right L hkm.le)
          · intro i hi1 hi2
            simp [SC.Phi.K4.chainPath]
        have hmem_sand : tClamp b' k γ ∈ SCAng.sandI d b' := by
          simp only [tClamp, hγL, ↓reduceIte, htake_eq]
          simpa [hcast] using hshell
        have hp_sand : pN (d - 1) ∈ SCAng.sandI d b' := by
          have := SCAng.sand_fixed hd hb'1
          simpa [pN, hcast] using this
        have hdist : |tClamp b' k γ - pN (d - 1)| ≤ Cw / Real.sqrt b' :=
          (abs_sub_le_of_mem_uIcc hmem_sand hp_sand).trans (hw b' hb'1)
        rw [Real.dist_eq]
        have hsqrt_pos : 0 < Real.sqrt (b' : ℝ) := Real.sqrt_pos.mpr (by positivity)
        have hCw_lt : Cw / Real.sqrt (b' : ℝ) < δ := by
          rw [div_lt_iff₀ hsqrt_pos]
          have hN_le : (N : ℝ) ≤ (b' : ℝ) := Nat.cast_le.mpr hb'N
          have hsq : (Cw / δ) ^ 2 < (b' : ℝ) := lt_of_lt_of_le hN hN_le
          have h1 : Cw / δ < Real.sqrt (b' : ℝ) := by
            have := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
            rwa [Real.sqrt_sq (div_nonneg hCw hδ.le)] at this
          linarith [(div_lt_iff₀ hδ).mp h1]
        exact lt_of_le_of_lt hdist hCw_lt
      · simp only [tClamp, hγL, ↓reduceIte]
        exact tendsto_const_nhds
    have hle_ev : ∀ᶠ b' in atTop,
        g b' ≤ 2 * CK5 (d - 1) L 0 * dpow (d - 1) (α * ((m * L + 5 : ℕ) : ℝ)) := by
      filter_upwards [eventually_ge_atTop b₀] with b' hb'
      have hgeq : g b' = |∏ k ∈ range m, blkA (𝕜 := ℝ) L
          (fun γ => tf (PTree.full (n := d - 1) (m * L + L + b' + 2)) σ_base
            (some (k4a L 0 0 (m * L + 5) J, pN (d - 1))) ((k4a L 0 0 (m * L + 5) J).take (k * L) ++ γ)) τ s| := by
        dsimp only [g]
        congr 1
        refine Finset.prod_congr rfl fun k _ => blkA_eq_of_eq_len L _ _ τ s fun γ hγ => ?_
        simp [tClamp, hγ]
      rw [hgeq]
      exact hb'_bound b' hb'
    exact le_of_tendsto hg_tend hle_ev
  -- Step 3: Send `m → ∞` to drop `2 * CK5 * d^{-5 α}`
  by_contra hlt
  push Not at hlt
  set x := |blkA (𝕜 := ℝ) L (fun _ => pN (d - 1)) τ s|
  set y := dpow (d - 1) (α * (L : ℝ))
  have hy_pos : 0 < y := by unfold y dpow; positivity
  have hx_pos : 0 < x := lt_trans hy_pos hlt
  have hrat_lt : y / x < 1 := (div_lt_one hx_pos).mpr hlt
  have hlim : Tendsto (fun m : ℕ =>
      (2 * CK5 (d - 1) L 0 * dpow (d - 1) (α * 5)) * (y / x) ^ m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hrat_lt).const_mul _
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hlim) (1 / 2) (by norm_num)
  have hm1 := hm_bound (M + 1) (by omega)
  have hdp_split : dpow (d - 1) (α * (((M + 1) * L + 5 : ℕ) : ℝ)) =
      dpow (d - 1) (α * 5) * y ^ (M + 1) := by
    unfold y dpow
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_add (by positivity)]
    congr 1; push_cast; ring
  rw [hdp_split] at hm1
  have hge1 : 1 ≤ (2 * CK5 (d - 1) L 0 * dpow (d - 1) (α * 5)) * (y / x) ^ (M + 1) := by
    rw [div_pow, mul_div_assoc', one_le_div (pow_pos hx_pos _)]
    linarith only [hm1]
  have hlt_half := hM (M + 1) (Nat.le_succ M)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by
    have : 0 ≤ CK5 (d - 1) L 0 := by unfold CK5; positivity
    have : 0 ≤ dpow (d - 1) (α * 5) := SC.Proj.dpow_nonneg _ _
    positivity)] at hlt_half
  linarith only [hge1, hlt_half]

end NeutralBlkA

end CritFPTAS.CA1V2J.P16.altAgyR2
end
