import CritFPTAS.AlgBridge

/-!
# Milestone A, layer 5: the size of every representation of the run is polynomial in `n` and `1/ε`

`CritFPTAS.AlgRun.repRun_sizes` bounds the sizes of all representations built during the run by
explicit expressions in `n`, `⌈1/ηC⌉`, `⌈1/ηL⌉` and `sizeQ R`, using the size clauses of the three
specifications.  Here the concrete rational parameters of `CritFPTAS.AlgBridge` (at the rounded
accuracy `ε = 1/N`, `N = ⌈1/ε⌉`, as used by `fptasEst`) are shown to be polynomial in `n + N`:

* `PolyQ f`: `0 ≤ f n N ≤ κ (n + N + 2)^e`; closed under `+`, `·`, powers, constants
  (`PolyQ.add/mul/pow/const`), upper bounds (`PolyQ.mono`) and equalities (`PolyQ.congr`), and
  `PolyQ.le_pow`: `f n N ≤ (n + N + 2)^D` for one `D`.
* `AlgConsts.poly_*`: the inverse accuracies `1/η, 1/δ, 1/s, 1/γ, 1/ξ, 1/ηC, 1/ηL`, the gauge radius
  `R`, the bound `B`, the step count and the bit length `sizeQ R` are all `PolyQ`.
* **`run_size_poly`**: for procedures meeting the three specs there is one constant `D` (before
  every input) such that on every directed problem with `n` vertices in the graph and every `N ≥ 1`,
  the step count is `≤ (n + N + 2)^D`, and at every step `j` the iterate, the contact objectives and
  the oracle outputs all have size `≤ (n + N + 2)^D`.
* **`fptas_of_specs`**: accuracy (`algorithm_accuracy_of_specs`) and these size bounds together, for
  one choice of constants `c` and every triple of procedures meeting the specs.

Together with `algorithm_accuracy_of_specs` this is the full content of the procedure layer that is
expressible without a cost semantics: the estimator is accurate, and every object it builds, as well
as the number of Frank–Wolfe steps, is polynomial in `n` and `1/ε`.  (The running time of the
procedures themselves is not addressed here; see `CritFPTAS.AlgScalar` for why that needs a
deep-embedded program model.)
-/

namespace CritFPTAS

open Finset
open CriticalCounting.Ising.Cost (sizeQ sizeQ_pos sizeQ_mul_le sizeQ_div_le sizeQ_pow_le
  sizeQ_natCast sizeQ_inv_le)

/-! ## Polynomially bounded quantities -/

/-- `f n N` is nonnegative and at most `κ (n + N + 2)^e`, for all `n` and `N ≥ 1`. -/
def PolyQ (f : ℕ → ℕ → ℚ) : Prop :=
  ∃ (κ : ℚ) (e : ℕ), 0 ≤ κ ∧ ∀ n N : ℕ, 1 ≤ N → 0 ≤ f n N ∧ f n N ≤ κ * ((n : ℚ) + N + 2) ^ e

namespace PolyQ

theorem two_le_X (n N : ℕ) : (2 : ℚ) ≤ (n : ℚ) + N + 2 := by
  have := (Nat.cast_nonneg n : (0 : ℚ) ≤ n)
  have := (Nat.cast_nonneg N : (0 : ℚ) ≤ N)
  linarith

theorem one_le_X (n N : ℕ) : (1 : ℚ) ≤ (n : ℚ) + N + 2 := by
  have := two_le_X n N; linarith

theorem const {a : ℚ} (ha : 0 ≤ a) : PolyQ (fun _ _ => a) :=
  ⟨a, 0, ha, fun _ _ _ => ⟨ha, by simp⟩⟩

theorem nsucc : PolyQ (fun n _ => (n : ℚ) + 1) := by
  refine ⟨1, 1, zero_le_one, fun n N _ => ⟨by positivity, ?_⟩⟩
  have := (Nat.cast_nonneg N : (0 : ℚ) ≤ N)
  simp only [pow_one, one_mul]
  linarith

theorem bigN : PolyQ (fun _ N => (N : ℚ)) := by
  refine ⟨1, 1, zero_le_one, fun n N _ => ⟨by positivity, ?_⟩⟩
  have := (Nat.cast_nonneg n : (0 : ℚ) ≤ n)
  simp only [pow_one, one_mul]
  linarith

theorem congr {f g : ℕ → ℕ → ℚ} (hf : PolyQ f) (h : ∀ n N, 1 ≤ N → g n N = f n N) : PolyQ g := by
  obtain ⟨κ, e, hκ, hfb⟩ := hf
  exact ⟨κ, e, hκ, fun n N hN => by rw [h n N hN]; exact hfb n N hN⟩

theorem mono {f g : ℕ → ℕ → ℚ} (hf : PolyQ f) (h : ∀ n N, 1 ≤ N → 0 ≤ g n N ∧ g n N ≤ f n N) :
    PolyQ g := by
  obtain ⟨κ, e, hκ, hfb⟩ := hf
  exact ⟨κ, e, hκ, fun n N hN => ⟨(h n N hN).1, (h n N hN).2.trans (hfb n N hN).2⟩⟩

theorem add {f g : ℕ → ℕ → ℚ} (hf : PolyQ f) (hg : PolyQ g) :
    PolyQ (fun n N => f n N + g n N) := by
  obtain ⟨κ1, e1, hκ1, h1⟩ := hf
  obtain ⟨κ2, e2, hκ2, h2⟩ := hg
  refine ⟨κ1 + κ2, e1 + e2, by positivity, fun n N hN => ?_⟩
  obtain ⟨a0, a1⟩ := h1 n N hN
  obtain ⟨b0, b1⟩ := h2 n N hN
  have hX := one_le_X n N
  have p1 : ((n : ℚ) + N + 2) ^ e1 ≤ ((n : ℚ) + N + 2) ^ (e1 + e2) :=
    pow_le_pow_right₀ hX (by omega)
  have p2 : ((n : ℚ) + N + 2) ^ e2 ≤ ((n : ℚ) + N + 2) ^ (e1 + e2) :=
    pow_le_pow_right₀ hX (by omega)
  refine ⟨by linarith, ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left p1 hκ1, mul_le_mul_of_nonneg_left p2 hκ2]

theorem mul {f g : ℕ → ℕ → ℚ} (hf : PolyQ f) (hg : PolyQ g) :
    PolyQ (fun n N => f n N * g n N) := by
  obtain ⟨κ1, e1, hκ1, h1⟩ := hf
  obtain ⟨κ2, e2, hκ2, h2⟩ := hg
  refine ⟨κ1 * κ2, e1 + e2, by positivity, fun n N hN => ?_⟩
  obtain ⟨a0, a1⟩ := h1 n N hN
  obtain ⟨b0, b1⟩ := h2 n N hN
  refine ⟨mul_nonneg a0 b0, ?_⟩
  calc f n N * g n N ≤ (κ1 * ((n : ℚ) + N + 2) ^ e1) * (κ2 * ((n : ℚ) + N + 2) ^ e2) :=
        mul_le_mul a1 b1 b0 (by positivity)
    _ = κ1 * κ2 * ((n : ℚ) + N + 2) ^ (e1 + e2) := by rw [pow_add]; ring

theorem pow {f : ℕ → ℕ → ℚ} (hf : PolyQ f) (k : ℕ) : PolyQ (fun n N => f n N ^ k) := by
  induction k with
  | zero => exact (const zero_le_one).congr fun n N _ => by simp
  | succ k ih => exact (ih.mul hf).congr fun n N _ => by rw [pow_succ]

theorem smul {f : ℕ → ℕ → ℚ} (hf : PolyQ f) {a : ℚ} (ha : 0 ≤ a) : PolyQ (fun n N => a * f n N) :=
  (const ha).mul hf

/-- A `PolyQ` quantity is at most `(n + N + 2)^D` for one `D`. -/
theorem le_pow {f : ℕ → ℕ → ℚ} (hf : PolyQ f) :
    ∃ D : ℕ, ∀ n N : ℕ, 1 ≤ N → f n N ≤ ((n : ℚ) + N + 2) ^ D := by
  obtain ⟨κ, e, hκ, h⟩ := hf
  refine ⟨⌈κ⌉₊ + e, fun n N hN => (h n N hN).2.trans ?_⟩
  have hX := two_le_X n N
  have h1 : κ ≤ ((n : ℚ) + N + 2) ^ ⌈κ⌉₊ := by
    calc κ ≤ (⌈κ⌉₊ : ℚ) := Nat.le_ceil κ
      _ ≤ (2 : ℚ) ^ ⌈κ⌉₊ := by exact_mod_cast (Nat.lt_two_pow_self).le
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hX _
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right h1 (by positivity)

end PolyQ

/-! ## The rational parameters are polynomial in `n + N` -/

/-- The rounded accuracy `ε = 1/N`. -/
def epsN (N : ℕ) : ℚ := (N : ℚ)⁻¹

theorem epsRound_eq (ε : ℚ) : epsRound ε = epsN ⌈ε⁻¹⌉₊ := rfl

theorem epsN_pos {N : ℕ} (hN : 1 ≤ N) : 0 < epsN N := by
  unfold epsN; have : (0 : ℚ) < N := by exact_mod_cast hN
  positivity

namespace AlgConsts

variable (c : AlgConsts) {d : ℕ}

/-- The constant of `M = κM (n+1)²`. -/
def κM (d : ℕ) : ℚ := lamcQ d * (d + 1) * ((qdQ d)⁻¹ ^ d * (d + 1) * c.Kb)

theorem M_eq (n : ℕ) : c.M d n = c.κM d * ((n : ℚ) + 1) ^ 2 := by
  unfold M κM; ring

theorem κM_pos (hd : 2 ≤ d) (hKb : 1 ≤ c.Kb) : 0 < c.κM d := by
  have h1 := qdQ_pos hd
  have h2 := lamcQ_pos hd
  have h3 : (0 : ℚ) < c.Kb := by exact_mod_cast hKb
  unfold κM; positivity

theorem poly_M (hd : 2 ≤ d) (hKb : 1 ≤ c.Kb) : PolyQ (fun n _ => c.M d n) :=
  ((PolyQ.nsucc.pow 2).smul (c.κM_pos hd hKb).le).congr fun n _ _ => c.M_eq n

theorem poly_etaInv (hd : 2 ≤ d) (hKb : 1 ≤ c.Kb) :
    PolyQ (fun n N => (c.eta d n (epsN N))⁻¹) := by
  refine ((((c.poly_M hd hKb).mul PolyQ.bigN).smul (show (0 : ℚ) ≤ 2 by norm_num))).congr ?_
  intro n N hN
  have hM := c.M_pos n hd hKb
  have hNp : (0 : ℚ) < N := by exact_mod_cast hN
  simp only [eta, epsN]
  field_simp

theorem eta_pos' (hd : 2 ≤ d) (hKb : 1 ≤ c.Kb) {n N : ℕ} (hN : 1 ≤ N) :
    0 < c.eta d n (epsN N) := c.eta_pos n hd hKb (epsN_pos hN)

theorem poly_deltaInv (hd : 2 ≤ d) (hKb : 1 ≤ c.Kb) :
    PolyQ (fun n N => (c.delta d n (epsN N))⁻¹) := by
  refine ((PolyQ.const zero_le_one).add (((c.poly_etaInv hd hKb).pow 2).smul
    (show (0 : ℚ) ≤ 2 by norm_num))).mono ?_
  intro n N hN
  have hη := c.eta_pos' hd hKb (n := n) hN
  have hδ := c.delta_pos n hd hKb (epsN_pos hN)
  refine ⟨(inv_pos.2 hδ).le, ?_⟩
  simp only [delta, min_def]
  split_ifs with h
  · simp only [inv_one]; nlinarith [sq_nonneg (c.eta d n (epsN N))⁻¹]
  · rw [inv_div, div_eq_mul_inv, inv_pow, mul_comm]; linarith

theorem poly_A : PolyQ (fun n _ => (c.Cf : ℚ) * ((n : ℚ) + 1) + 1) :=
  (PolyQ.nsucc.smul (Nat.cast_nonneg _)).add (PolyQ.const zero_le_one)

theorem poly_sInv (hd : 2 ≤ d) (hKb : 1 ≤ c.Kb) :
    PolyQ (fun n N => (c.s d n (epsN N))⁻¹) := by
  refine ((PolyQ.const (show (0 : ℚ) ≤ 4 by norm_num)).add
    ((c.poly_A.mul (c.poly_etaInv hd hKb)).smul (show (0 : ℚ) ≤ 2 by norm_num))).mono ?_
  intro n N hN
  have hη := c.eta_pos' hd hKb (n := n) hN
  have hs := c.s_pos n hd hKb (epsN_pos hN)
  have hA : (0 : ℚ) < c.Cf * ((n : ℚ) + 1) + 1 := by positivity
  refine ⟨(inv_pos.2 hs).le, ?_⟩
  simp only [s, min_def]
  split_ifs with h
  · have : (0 : ℚ) ≤ 2 * ((c.Cf * ((n : ℚ) + 1) + 1) * (c.eta d n (epsN N))⁻¹) := by positivity
    norm_num; linarith
  · rw [inv_div]
    have : 2 * (c.Cf * ((n : ℚ) + 1) + 1) / c.eta d n (epsN N) =
        2 * ((c.Cf * ((n : ℚ) + 1) + 1) * (c.eta d n (epsN N))⁻¹) := by ring
    linarith

theorem poly_R (hd : 2 ≤ d) (hKb : 1 ≤ c.Kb) : PolyQ (fun n N => c.R d n (epsN N)) := by
  refine (((PolyQ.nsucc.smul (show (0 : ℚ) ≤ 2 by norm_num)).mul (c.poly_sInv hd hKb)).pow c.Cg).congr ?_
  intro n N _
  simp only [R]
  congr 1
  ring

theorem poly_B (hd : 2 ≤ d) (hKb : 1 ≤ c.Kb) : PolyQ (fun n N => c.B d n (epsN N)) := by
  refine ((PolyQ.nsucc.smul (show (0 : ℚ) ≤ 3 by norm_num)).mul (c.poly_R hd hKb)).mul
    (PolyQ.const (Nat.cast_nonneg c.Kop)) |>.congr ?_
  intro n N _
  simp only [B]

theorem B_pos (hd : 2 ≤ d) (hKb : 1 ≤ c.Kb) (hK : 1 ≤ c.Kop) {n N : ℕ} (hN : 1 ≤ N) :
    0 < c.B d n (epsN N) := by
  have hR := c.one_le_R n hd hKb (epsN_pos hN)
  have hK' : (1 : ℚ) ≤ c.Kop := by exact_mod_cast hK
  unfold B; positivity

theorem poly_gammaInv (hd : 2 ≤ d) (hKb : 1 ≤ c.Kb) :
    PolyQ (fun n N => (c.gamma d n (epsN N))⁻¹) := by
  refine ((((PolyQ.const (Nat.cast_nonneg c.Kop)).pow 2).mul ((c.poly_B hd hKb).pow 2)).mul
    (c.poly_deltaInv hd hKb)).smul (show (0 : ℚ) ≤ 8 by norm_num) |>.congr ?_
  intro n N _
  simp only [gamma]
  rw [inv_div]; ring

theorem poly_xiInv (hd : 2 ≤ d) (hKb : 1 ≤ c.Kb) :
    PolyQ (fun n N => (c.xi d n (epsN N))⁻¹) := by
  refine ((((c.poly_B hd hKb).mul (PolyQ.const (Nat.cast_nonneg c.Kop))).mul
    (c.poly_gammaInv hd hKb)).mul (c.poly_deltaInv hd hKb)).smul
    (show (0 : ℚ) ≤ 16 by norm_num) |>.congr ?_
  intro n N _
  simp only [xi]
  rw [inv_div, div_eq_mul_inv, mul_inv]; ring

theorem poly_etaCInv (hd : 2 ≤ d) (hKb : 1 ≤ c.Kb) :
    PolyQ (fun n N => (c.etaC d n (epsN N))⁻¹) := by
  refine ((c.poly_R hd hKb).mul (c.poly_xiInv hd hKb)).smul (show (0 : ℚ) ≤ 2 by norm_num)
    |>.congr ?_
  intro n N _
  simp only [etaC]
  rw [inv_div]; ring

theorem poly_etaLInv (hd : 2 ≤ d) (hKb : 1 ≤ c.Kb) :
    PolyQ (fun n N => (c.etaL d n (epsN N))⁻¹) := by
  refine ((c.poly_R hd hKb).mul (c.poly_deltaInv hd hKb)).smul (show (0 : ℚ) ≤ 48 by norm_num)
    |>.congr ?_
  intro n N _
  simp only [etaL]
  rw [inv_div]; ring

theorem poly_steps (hd : 2 ≤ d) (hKb : 1 ≤ c.Kb) (hK : 1 ≤ c.Kop) :
    PolyQ (fun n N => (c.steps d n (epsN N) : ℚ)) := by
  refine (((((c.poly_B hd hKb).pow 2).mul (c.poly_deltaInv hd hKb)).mul
    (c.poly_gammaInv hd hKb)).smul (show (0 : ℚ) ≤ 8 / 5 by norm_num)).add
    (PolyQ.const zero_le_one) |>.mono ?_
  intro n N hN
  have hδ := c.delta_pos n hd hKb (epsN_pos hN)
  have hB := c.B_pos hd hKb hK (n := n) hN
  have hγ : 0 < c.gamma d n (epsN N) := by
    have hK' : (0 : ℚ) < c.Kop := by exact_mod_cast hK
    unfold gamma; positivity
  refine ⟨Nat.cast_nonneg _, ?_⟩
  have h := Nat.ceil_lt_add_one (show (0 : ℚ) ≤ 8 * c.B d n (epsN N) ^ 2 /
    (5 * c.delta d n (epsN N)) / c.gamma d n (epsN N) by positivity)
  have e : 8 * c.B d n (epsN N) ^ 2 / (5 * c.delta d n (epsN N)) / c.gamma d n (epsN N) =
      8 / 5 * (c.B d n (epsN N) ^ 2 * (c.delta d n (epsN N))⁻¹ * (c.gamma d n (epsN N))⁻¹) := by
    field_simp
  simp only [steps]
  linarith

end AlgConsts

/-! ## Bit length of the gauge radius -/

theorem sizeQ_min_le (a b : ℚ) : sizeQ (min a b) ≤ sizeQ a + sizeQ b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h]; omega
  · rw [min_eq_right h]; omega

theorem sizeQ_natCast_le (m : ℕ) : sizeQ (m : ℚ) ≤ m + 1 := by
  rw [sizeQ_natCast]
  have : m.size ≤ m := Nat.size_le.2 Nat.lt_two_pow_self
  omega

namespace AlgConsts

variable (c : AlgConsts) {d : ℕ}

/-- `sizeQ R` is bounded linearly in `n + N` (with constants depending on `c` and `d`). -/
theorem sizeQ_R_le (n N : ℕ) :
    sizeQ (c.R d n (epsN N)) ≤ c.Cg * ((2 * n + 2 + 1) + (sizeQ (1 / 4 : ℚ) +
      ((N + 1) + (sizeQ (2 : ℚ) + (sizeQ (c.κM d) + (2 * (n + 1 + 1) + 2))) +
        (2 * (c.Cf * (n + 1) + 1) + 1)))) + 2 := by
  have hR : c.R d n (epsN N) = (((2 * n + 2 : ℕ) : ℚ) / c.s d n (epsN N)) ^ c.Cg := by
    simp [R]
  have hs : c.s d n (epsN N) = min (1 / 4) (c.eta d n (epsN N) /
      ((2 * (c.Cf * (n + 1) + 1) : ℕ) : ℚ)) := by
    simp [s]
  have hη : c.eta d n (epsN N) = ((N : ℚ))⁻¹ / (2 * (c.κM d * (((n + 1 : ℕ) : ℚ)) ^ 2)) := by
    simp only [eta, epsN, M_eq]; push_cast; ring
  rw [hR]
  refine (sizeQ_pow_le _ _).trans ?_
  have h1 := sizeQ_div_le (((2 * n + 2 : ℕ) : ℚ)) (c.s d n (epsN N))
  have h2 := sizeQ_natCast_le (2 * n + 2)
  have h3 : sizeQ (c.s d n (epsN N)) ≤ sizeQ (1 / 4 : ℚ) + ((N + 1) + (sizeQ (2 : ℚ) +
      (sizeQ (c.κM d) + (2 * (n + 1 + 1) + 2))) + (2 * (c.Cf * (n + 1) + 1) + 1)) := by
    rw [hs]
    refine (sizeQ_min_le _ _).trans (Nat.add_le_add_left ?_ _)
    refine (sizeQ_div_le _ _).trans (Nat.add_le_add ?_ (sizeQ_natCast_le _))
    rw [hη]
    refine (sizeQ_div_le _ _).trans (Nat.add_le_add ?_ ?_)
    · exact (sizeQ_inv_le _).trans (sizeQ_natCast_le N)
    · refine (sizeQ_mul_le _ _).trans (Nat.add_le_add_left ?_ _)
      refine (sizeQ_mul_le _ _).trans (Nat.add_le_add_left ?_ _)
      refine (sizeQ_pow_le _ _).trans ?_
      have := sizeQ_natCast_le (n + 1)
      omega
  have : sizeQ (((2 * n + 2 : ℕ) : ℚ) / c.s d n (epsN N)) ≤ (2 * n + 2 + 1) +
      (sizeQ (1 / 4 : ℚ) + ((N + 1) + (sizeQ (2 : ℚ) + (sizeQ (c.κM d) + (2 * (n + 1 + 1) + 2))) +
        (2 * (c.Cf * (n + 1) + 1) + 1))) := by omega
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ this) _

theorem poly_sizeQ_R : PolyQ (fun n N => (sizeQ (c.R d n (epsN N)) : ℚ)) := by
  -- the bound of `sizeQ_R_le` is affine in `n` and `N`
  set K0 : ℕ := sizeQ (1 / 4 : ℚ) + sizeQ (2 : ℚ) + sizeQ (c.κM d)
  refine (((PolyQ.nsucc.add PolyQ.bigN).smul
      (show (0 : ℚ) ≤ (c.Cg : ℚ) * (2 * c.Cf + 6) by positivity)).add
    (PolyQ.const (show (0 : ℚ) ≤ (c.Cg : ℚ) * (K0 + 10) + 2 by positivity))).mono ?_
  intro n N _
  refine ⟨Nat.cast_nonneg _, ?_⟩
  have h := c.sizeQ_R_le (d := d) n N
  have h' : (sizeQ (c.R d n (epsN N)) : ℚ) ≤ (c.Cg : ℚ) * ((2 * n + 2 + 1) + (sizeQ (1 / 4 : ℚ) +
      ((N + 1) + (sizeQ (2 : ℚ) + (sizeQ (c.κM d) + (2 * (n + 1 + 1) + 2))) +
        (2 * (c.Cf * (n + 1) + 1) + 1)))) + 2 := by exact_mod_cast h
  have hn : (0 : ℚ) ≤ n := Nat.cast_nonneg n
  have hNn : (0 : ℚ) ≤ N := Nat.cast_nonneg N
  have hCg : (0 : ℚ) ≤ c.Cg := Nat.cast_nonneg _
  have hCf : (0 : ℚ) ≤ c.Cf := Nat.cast_nonneg _
  have hK0 : (K0 : ℚ) = sizeQ (1 / 4 : ℚ) + sizeQ (2 : ℚ) + sizeQ (c.κM d) := by
    simp [K0]
  refine h'.trans ?_
  rw [hK0]
  nlinarith [mul_nonneg hCg hCf, mul_nonneg (mul_nonneg hCg hCf) hn, mul_nonneg hCg hn,
    mul_nonneg hCg hNn]

end AlgConsts


/-! ## The run is polynomial in `n` and `1/ε` -/

namespace AlgConsts

variable (c : AlgConsts) {d : ℕ}

theorem gamma_pos_le (hd : 2 ≤ d) (hKb : 1 ≤ c.Kb) (hK : 1 ≤ c.Kop) {n N : ℕ} (hN : 1 ≤ N) :
    0 < c.gamma d n (epsN N) ∧ c.gamma d n (epsN N) ≤ 1 := by
  have hδ := c.delta_pos n hd hKb (epsN_pos hN)
  have hδ1 : c.delta d n (epsN N) ≤ 1 := c.delta_le_one n
  have hB := c.B_pos hd hKb hK (n := n) hN
  have hB1 : 1 ≤ c.B d n (epsN N) := by
    have hR := c.one_le_R n hd hKb (epsN_pos hN)
    have hK' : (1 : ℚ) ≤ c.Kop := by exact_mod_cast hK
    have hn : (1 : ℚ) ≤ 3 * ((n : ℚ) + 1) := by
      have := (Nat.cast_nonneg n : (0 : ℚ) ≤ n); linarith
    unfold B
    calc (1 : ℚ) = 1 * 1 * 1 := by ring
      _ ≤ 3 * ((n : ℚ) + 1) * c.R d n (epsN N) * c.Kop := by gcongr
  have hK' : (1 : ℚ) ≤ c.Kop := by exact_mod_cast hK
  refine ⟨by unfold gamma; positivity, ?_⟩
  unfold gamma
  rw [div_le_one (by positivity)]
  have h1 : (1 : ℚ) ≤ (c.Kop : ℚ) ^ 2 := one_le_pow₀ hK'
  have h2 : (1 : ℚ) ≤ c.B d n (epsN N) ^ 2 := one_le_pow₀ hB1
  nlinarith

theorem etaL_pos (hd : 2 ≤ d) (hKb : 1 ≤ c.Kb) {n N : ℕ} (hN : 1 ≤ N) :
    0 < c.etaL d n (epsN N) := by
  have hδ := c.delta_pos n hd hKb (epsN_pos hN)
  have hR := c.one_le_R n hd hKb (epsN_pos hN)
  unfold etaL; positivity

theorem etaC_pos (hd : 2 ≤ d) (hKb : 1 ≤ c.Kb) (hK : 1 ≤ c.Kop) {n N : ℕ} (hN : 1 ≤ N) :
    0 < c.etaC d n (epsN N) := by
  have hδ := c.delta_pos n hd hKb (epsN_pos hN)
  have hR := c.one_le_R n hd hKb (epsN_pos hN)
  have hγ := (c.gamma_pos_le hd hKb hK (n := n) hN).1
  have hB := c.B_pos hd hKb hK (n := n) hN
  have hK' : (0 : ℚ) < c.Kop := by exact_mod_cast hK
  unfold etaC xi; positivity

theorem poly_ceil {f : ℕ → ℕ → ℚ} (hf : PolyQ f) : PolyQ (fun n N => (⌈f n N⌉₊ : ℚ)) := by
  refine (hf.add (PolyQ.const zero_le_one)).mono fun n N hN => ⟨Nat.cast_nonneg _, ?_⟩
  obtain ⟨κ, e, -, h⟩ := hf
  exact (Nat.ceil_lt_add_one (h n N hN).1).le

end AlgConsts

theorem PolyQ.natN : PolyQ (fun n _ => (n : ℚ)) :=
  PolyQ.nsucc.mono fun n _ _ => ⟨Nat.cast_nonneg n, by linarith⟩

/-- **Every representation built by the run, and the number of steps, is polynomial in `n + N`**
(`ε = 1/N`; `fptasEst` runs at `epsN ⌈1/ε⌉`, `epsRound_eq`).  For procedures meeting the three
specs and natural constants `c` (with `Kop, Kb ≥ 1`) there is one `D` such that on every directed
problem `P` of a graph with `n` vertices and every `N ≥ 1`: the step count is `≤ (n + N + 2)^D`, and at
every step `j` the iterate, the contact objectives and the linear-oracle outputs have total size
`≤ (n + N + 2)^D`. -/
theorem run_size_poly (hd : 2 ≤ d) {ρ k ρo rt : ℕ} (tab : LocalTable d rt)
    {compress : CompressProc d ρ k} {linOracle : LinOracleProc d ρ k ρo}
    {contactInt : ContactIntProc d ρ k ρo} (hC : CompressSpec hd compress)
    (hL : LinOracleSpec linOracle) (hI : ContactIntSpec hd tab contactInt) (c : AlgConsts)
    (hK : 1 ≤ c.Kop) (hKb : 1 ≤ c.Kb) :
    ∃ D : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (N : ℕ), 1 ≤ N →
      c.steps d (Fintype.card V) (epsN N) ≤ (Fintype.card V + N + 2) ^ D ∧
      ∀ j : ℕ,
        (repIter compress linOracle contactInt V P (c.R d (Fintype.card V) (epsN N))
            (c.gamma d (Fintype.card V) (epsN N)) (c.etaL d (Fintype.card V) (epsN N))
            (c.etaC d (Fintype.card V) (epsN N)) j).1.size +
          (repIter compress linOracle contactInt V P (c.R d (Fintype.card V) (epsN N))
            (c.gamma d (Fintype.card V) (epsN N)) (c.etaL d (Fintype.card V) (epsN N))
            (c.etaC d (Fintype.card V) (epsN N)) j).2.size ≤ (Fintype.card V + N + 2) ^ D ∧
        (contactInt V P (scalePair (c.R d (Fintype.card V) (epsN N))
            (repIter compress linOracle contactInt V P (c.R d (Fintype.card V) (epsN N))
              (c.gamma d (Fintype.card V) (epsN N)) (c.etaL d (Fintype.card V) (epsN N))
              (c.etaC d (Fintype.card V) (epsN N)) j)) (c.etaL d (Fintype.card V) (epsN N))).1.size +
          (contactInt V P (scalePair (c.R d (Fintype.card V) (epsN N))
            (repIter compress linOracle contactInt V P (c.R d (Fintype.card V) (epsN N))
              (c.gamma d (Fintype.card V) (epsN N)) (c.etaL d (Fintype.card V) (epsN N))
              (c.etaC d (Fintype.card V) (epsN N)) j)) (c.etaL d (Fintype.card V) (epsN N))).2.size
          ≤ (Fintype.card V + N + 2) ^ D ∧
        (linPair contactInt linOracle V P (scalePair (c.R d (Fintype.card V) (epsN N))
            (repIter compress linOracle contactInt V P (c.R d (Fintype.card V) (epsN N))
              (c.gamma d (Fintype.card V) (epsN N)) (c.etaL d (Fintype.card V) (epsN N))
              (c.etaC d (Fintype.card V) (epsN N)) j)) (c.etaL d (Fintype.card V) (epsN N))).1.size +
          (linPair contactInt linOracle V P (scalePair (c.R d (Fintype.card V) (epsN N))
            (repIter compress linOracle contactInt V P (c.R d (Fintype.card V) (epsN N))
              (c.gamma d (Fintype.card V) (epsN N)) (c.etaL d (Fintype.card V) (epsN N))
              (c.etaC d (Fintype.card V) (epsN N)) j)) (c.etaL d (Fintype.card V) (epsN N))).2.size
          ≤ (Fintype.card V + N + 2) ^ D := by
  obtain ⟨C0, hS⟩ := repRun_sizes hd tab hC hL hI
  -- the composite bounds, as functions of `(n, N)`
  have pC := AlgConsts.poly_ceil (c.poly_etaCInv hd hKb)
  have pL := AlgConsts.poly_ceil (c.poly_etaLInv hd hKb)
  have pR := c.poly_sizeQ_R (d := d)
  have two : PolyQ (fun _ _ => (2 : ℚ)) := PolyQ.const (by norm_num)
  have pS := ((PolyQ.natN.add pC).add two).pow C0 |>.smul (show (0 : ℚ) ≤ 2 by norm_num)
  have pO := ((PolyQ.natN.add (pS.mul ((PolyQ.const zero_le_one).add pR))).add pL |>.add two).pow C0
  have pLin := ((PolyQ.natN.add pO).add pL |>.add two).pow C0 |>.smul (show (0 : ℚ) ≤ 2 by norm_num)
  obtain ⟨D1, h1⟩ := (c.poly_steps hd hKb hK).le_pow
  obtain ⟨D2, h2⟩ := pS.le_pow
  obtain ⟨D3, h3⟩ := pO.le_pow
  obtain ⟨D4, h4⟩ := pLin.le_pow
  refine ⟨max (max D1 D2) (max D3 D4), ?_⟩
  intro V _ _ P N hN
  set n := Fintype.card V
  have hX : (1 : ℚ) ≤ (n : ℚ) + N + 2 := PolyQ.one_le_X n N
  have up : ∀ {D' : ℕ}, D' ≤ max (max D1 D2) (max D3 D4) →
      ((n : ℚ) + N + 2) ^ D' ≤ ((n : ℚ) + N + 2) ^ max (max D1 D2) (max D3 D4) :=
    fun h => pow_le_pow_right₀ hX h
  have cast : ∀ m : ℕ, (m : ℚ) ≤ ((n : ℚ) + N + 2) ^ max (max D1 D2) (max D3 D4) →
      m ≤ (n + N + 2) ^ max (max D1 D2) (max D3 D4) := fun m h => by exact_mod_cast h
  obtain ⟨hγ0, hγ1⟩ := c.gamma_pos_le hd hKb hK (n := n) hN
  refine ⟨cast _ ((h1 n N hN).trans (up (by omega))), fun j => ?_⟩
  obtain ⟨s1, s2, s3⟩ := hS V P (c.R d n (epsN N)) (c.gamma d n (epsN N)) (c.etaL d n (epsN N))
    (c.etaC d n (epsN N)) hγ0.le hγ1 (c.etaL_pos hd hKb hN) (c.etaC_pos hd hKb hK hN) j
  refine ⟨cast _ ?_, cast _ ?_, cast _ ?_⟩
  · have e : ((2 * (n + ⌈(c.etaC d n (epsN N))⁻¹⌉₊ + 2) ^ C0 : ℕ) : ℚ) ≤
        ((n : ℚ) + N + 2) ^ max (max D1 D2) (max D3 D4) := by
      push_cast; exact (h2 n N hN).trans (up (by omega))
    exact (by exact_mod_cast s1 : _ ≤ ((2 * (n + ⌈(c.etaC d n (epsN N))⁻¹⌉₊ + 2) ^ C0 : ℕ) : ℚ)).trans e
  · have e : (((n + 2 * (n + ⌈(c.etaC d n (epsN N))⁻¹⌉₊ + 2) ^ C0 *
        (1 + sizeQ (c.R d n (epsN N))) + ⌈(c.etaL d n (epsN N))⁻¹⌉₊ + 2) ^ C0 : ℕ) : ℚ) ≤
        ((n : ℚ) + N + 2) ^ max (max D1 D2) (max D3 D4) := by
      push_cast; exact (h3 n N hN).trans (up (by omega))
    exact (Nat.cast_le.2 s2).trans e
  · have e : ((2 * (n + (n + 2 * (n + ⌈(c.etaC d n (epsN N))⁻¹⌉₊ + 2) ^ C0 *
        (1 + sizeQ (c.R d n (epsN N))) + ⌈(c.etaL d n (epsN N))⁻¹⌉₊ + 2) ^ C0 +
        ⌈(c.etaL d n (epsN N))⁻¹⌉₊ + 2) ^ C0 : ℕ) : ℚ) ≤
        ((n : ℚ) + N + 2) ^ max (max D1 D2) (max D3 D4) := by
      push_cast; exact (h4 n N hN).trans (up (by omega))
    exact (Nat.cast_le.2 s3).trans e


/-- The conclusion of `run_size_poly` for one exponent `D`. -/
def RunPolyBound {d ρ k ρo : ℕ} (c : AlgConsts) (compress : CompressProc d ρ k)
    (linOracle : LinOracleProc d ρ k ρo) (contactInt : ContactIntProc d ρ k ρo) (D : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (N : ℕ), 1 ≤ N →
    c.steps d (Fintype.card V) (epsN N) ≤ (Fintype.card V + N + 2) ^ D ∧
    ∀ j : ℕ,
      (repIter compress linOracle contactInt V P (c.R d (Fintype.card V) (epsN N))
          (c.gamma d (Fintype.card V) (epsN N)) (c.etaL d (Fintype.card V) (epsN N))
          (c.etaC d (Fintype.card V) (epsN N)) j).1.size +
        (repIter compress linOracle contactInt V P (c.R d (Fintype.card V) (epsN N))
          (c.gamma d (Fintype.card V) (epsN N)) (c.etaL d (Fintype.card V) (epsN N))
          (c.etaC d (Fintype.card V) (epsN N)) j).2.size ≤ (Fintype.card V + N + 2) ^ D ∧
      (contactInt V P (scalePair (c.R d (Fintype.card V) (epsN N))
          (repIter compress linOracle contactInt V P (c.R d (Fintype.card V) (epsN N))
            (c.gamma d (Fintype.card V) (epsN N)) (c.etaL d (Fintype.card V) (epsN N))
            (c.etaC d (Fintype.card V) (epsN N)) j)) (c.etaL d (Fintype.card V) (epsN N))).1.size +
        (contactInt V P (scalePair (c.R d (Fintype.card V) (epsN N))
          (repIter compress linOracle contactInt V P (c.R d (Fintype.card V) (epsN N))
            (c.gamma d (Fintype.card V) (epsN N)) (c.etaL d (Fintype.card V) (epsN N))
            (c.etaC d (Fintype.card V) (epsN N)) j)) (c.etaL d (Fintype.card V) (epsN N))).2.size
        ≤ (Fintype.card V + N + 2) ^ D ∧
      (linPair contactInt linOracle V P (scalePair (c.R d (Fintype.card V) (epsN N))
          (repIter compress linOracle contactInt V P (c.R d (Fintype.card V) (epsN N))
            (c.gamma d (Fintype.card V) (epsN N)) (c.etaL d (Fintype.card V) (epsN N))
            (c.etaC d (Fintype.card V) (epsN N)) j)) (c.etaL d (Fintype.card V) (epsN N))).1.size +
        (linPair contactInt linOracle V P (scalePair (c.R d (Fintype.card V) (epsN N))
          (repIter compress linOracle contactInt V P (c.R d (Fintype.card V) (epsN N))
            (c.gamma d (Fintype.card V) (epsN N)) (c.etaL d (Fintype.card V) (epsN N))
            (c.etaC d (Fintype.card V) (epsN N)) j)) (c.etaL d (Fintype.card V) (epsN N))).2.size
        ≤ (Fintype.card V + N + 2) ^ D

/-- **Milestone A, conditional FPTAS statement for the procedure layer.**  From `MomentBound` and the
fixed-radius UA-DA conclusion there are natural constants `c` such that for **every** triple of
procedures meeting `CompressSpec`, `LinOracleSpec`, `ContactIntSpec`: (accuracy) the rational
estimate `fptasEst` has relative error `≤ ε` on every graph of maximum degree `≤ d+1`, every
complete duplicate-free elimination order and every rational `ε ∈ (0, 1]`; and (size) there is one
exponent `D` such that every representation the run builds, and its number of steps, is at most
`(n + N + 2)^D` at the accuracy `1/N` (`fptasEst` uses `N = ⌈1/ε⌉`, `epsRound_eq`). -/
theorem fptas_of_specs (hd : 2 ≤ d) {ρ rt : ℕ} (tab : LocalTable d rt) {Kb Cg : ℝ} (hKb : 1 ≤ Kb)
    (hMB : ∀ (V : Type) [DecidableEq V] (P : DirectedProblem V d),
      MomentBound (P.toTree hd) Kb (P.tableFactor tab))
    (hUADA : UADAAt hd tab ρ Cg) :
    ∃ c : AlgConsts, ∀ {k ρo : ℕ} (compress : CompressProc d ρ k)
      (linOracle : LinOracleProc d ρ k ρo) (contactInt : ContactIntProc d ρ k ρo),
      CompressSpec hd compress → LinOracleSpec linOracle → ContactIntSpec hd tab contactInt →
      (∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (nbl : V → List V) (hnbl : ∀ v u, u ∈ nbl v ↔ G.Adj v u) (hnodup : ∀ v, (nbl v).Nodup)
        (hdeg : ∀ v, (nbl v).length ≤ d + 1) (order : List V), (∀ v, v ∈ order) → order.Nodup →
        ∀ ε : ℚ, 0 < ε → ε ≤ 1 →
        |((fptasEst c compress linOracle contactInt G nbl hnbl hnodup hdeg order ε : ℚ) : ℝ) /
            Z G (lamc d) Finset.univ - 1| ≤ ε) ∧
      ∃ D : ℕ, RunPolyBound c compress linOracle contactInt D := by
  obtain ⟨c, hK, hKb', hacc⟩ := algorithm_accuracy_of_specs hd tab hKb hMB hUADA
  refine ⟨c, fun compress linOracle contactInt hC hL hI => ⟨?_, ?_⟩⟩
  · exact hacc compress linOracle contactInt hC hL hI
  · exact run_size_poly hd tab hC hL hI c hK hKb'

end CritFPTAS
