import CritFPTAS.LOPercLemmas

/-!
# loperc node M2d `hfPtM_time_le` (time of the value search)

Frozen statement: `LOPercNodes.lean:629` (`CritFPTAS.LOPerc.hfPtM_time_le`, v1 sub-node of M2;
frozen copy `frozen/loperc/LOPercNodes.lean`, sha256
`d8536ef442a378380abcddab6b7e60ac46d85bd814727564318dcc2c0d69f3d9`); design report
`formalization/reports/LOPERC-design.md` §4, §12, §13.  `may_assume` used: M2c `relaxQM_time_le`
(`LOPercNodes.lean:609`), S1 `prm_bits` (`:330`), S1K `prm_K_le` (`:389`), taken below as explicit
hypotheses `H_<node>` whose types are verbatim the frozen statements at the same `d` (M2c with its
own `hK_*` binders as arrows; the S4/M2 convention of `lopercN_lmoPercM_time_le.lean`).  The fourth
allowed node, M1g `hfPtM_val`, is **not** needed: the final index of the search is bounded by
`bisect_le` for every test, whatever its value.  The four K-LA interface hypotheses `hK_*` are
those of the frozen statement, verbatim (all four are passed to M2c).

Source: learner.md §5.3 *Cost*: "There are `O(log(c/η₀))` bisection rounds, each with
`⌈4R²/ρ²⌉ = poly(c, t, r, m, 1/η₀)` iterations".

## Proof

`hfPtM` is `bisectM (bisTestM …) nb 0 Hb`, then `castQ k`, `mulQ k δb`, one more `relaxQM` at the
found index `k`, and a `match` returning `pure` (time `0`).  `bisTestM j` is `castQ j`, `mulQ j δb`,
`relaxQM` at `θ' = j·δb` and a `match` (time `0`), so its time is
`size j + 1 + (sizeQ j + sizeQ δb + 1)² + relax` (`hfT_bisTestM_time`).
* `hfT_time_generic` (any parameter record `P`): with `S ≥ size Hb + 1 + sizeQ δb` and a bound `T`
  on the relaxation time at every `θ' = j·δb`, `j ≤ Hb`, each test costs
  `≤ c := size Hb + 1 + (S+1)² + T`, so `bisectM_time_le` gives `≤ nb·(c + 6(size Hb + 3)²)`; the
  found index is `≤ Hb` (`bisectM_val`, `bisect_le`), so the final call costs `≤ c`.
* `hfT_time_P`: `T` from M2c at `k = K`, `H = hsPt ε` and the bit bound
  `s = sizeQ ε + 3 + size Hb + 1 + sizeQ δb + sizeQ ρ + size Ng`: `sizeQ (j·δb) ≤ size Hb + 1 +
  sizeQ δb` (`sizeQ_mul_le`, `sizeQ_natCast`), the strict point has entries `ε/2` or `0`, of
  magnitude `≤ 1` and size `≤ sizeQ ε + 3` (`sizeQ_div_le`).
* `hfT_prm_facts`: `0 < ρ ≤ 1`, `1 ≤ Ng`, `0 ≤ ε ≤ 1` for `prmOf o t η₀`, `η₀ > 0`, from `prm_eta`,
  `one_le_cO` and the free-variable inequality `hfT_rat_facts` (fields by `rfl`, the S1K lesson:
  no `set` on the unfolded record).
* The node: `nb = clog₂ Hb ≤ size Hb` (`clog_le_size`); every atom (`size Hb`, `sizeQ δb`,
  `sizeQ ε`, `sizeQ ρ`, `size Ng` by S1, `K` by S1K, `size o + t`) is `≤ M := X^(C₁+C_K+1)`,
  `X = size o + t + c(o) + ⌈η₀⁻¹⌉₊ + 2`, so the bound is `≤ hfT_G Cr M ≤ (M+2)^{K_G}`
  (`hfT_expr_le`, the polynomial closure `hfT_P1`), and `M + 2 ≤ X^(C₁+C_K+2)`.
  The constant is `C = (C₁ + C_K + 2)·K_G`, chosen before all inputs.

Reused (exact names): `CriticalCounting.Walks.Cost.bisectM_time_le`, `bisectM_val`
(`Walks/Cost/HCPoly.lean:374, 362`), `CriticalCounting.Walks.Cost.bisect_le`
(`Walks/Cost/HCArith.lean:260`); `CriticalCounting.Ising.Cost.clog_le_size`, `size_mono`,
`sizeQ_mul_le`, `sizeQ_div_le`, `sizeQ_natCast`, `sizeQ_zero`, `TimeM.time_bind`, `time_charge`,
`val_charge`, `time_pure` (`Ising/Cost/TimeM.lean`); `CritFPTAS.LOPerc.prm_eta`, `one_le_cO`
(`LOPercLemmas`); the polynomial closure `lmoT_P1*` of `lopercN_lmoPercM_time_le.lean` (copied and
renamed `hfT_P1*`, node files do not import each other).

No hypothesis beyond the frozen statements (three allowed `may_assume` nodes and the frozen `hK_*`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.LOPerc.N

open Matrix
open CritFPTAS.KLA
open CriticalCounting.Ising.Cost
open CriticalCounting.Ising.Cost.TimeM

section Obj

variable {V : Type} [DecidableEq V] {d : ℕ}

/-! ## Small facts -/

/-- `sizeQ (k·δ) ≤ size k + 1 + sizeQ δ`. -/
theorem hfT_theta_size (k : ℕ) (δ : ℚ) : sizeQ ((k : ℚ) * δ) ≤ Nat.size k + 1 + sizeQ δ := by
  have := sizeQ_mul_le (k : ℚ) δ
  rw [sizeQ_natCast] at this
  exact this

/-- The strict point has entries of magnitude `≤ 1` when `0 ≤ ε ≤ 1`. -/
theorem hfT_hsPt_abs (o : ObjRepT V d) (t : ℕ) {ε : ℚ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    ∀ j x y, |hsPt o t ε j x y| ≤ 1 := by
  intro j x y
  show |(if (x : ℕ) = y then ε / 2 else 0)| ≤ 1
  split_ifs
  · rw [abs_le]; constructor <;> linarith
  · simp

/-- The strict point has entries of size `≤ sizeQ ε + 3`. -/
theorem hfT_hsPt_size (o : ObjRepT V d) (t : ℕ) (ε : ℚ) :
    ∀ j x y, sizeQ (hsPt o t ε j x y) ≤ sizeQ ε + 3 := by
  intro j x y
  show sizeQ (if (x : ℕ) = y then ε / 2 else 0) ≤ sizeQ ε + 3
  split_ifs
  · have h := sizeQ_div_le ε 2
    have h2 : sizeQ (2 : ℚ) = 3 := by decide
    omega
  · rw [sizeQ_zero]; omega

/-- The rational parameter inequalities used by the relaxation bound (free variables). -/
theorem hfT_rat_facts (η c tq rq mq Nq σ ε B lam θ ρ R ζ : ℚ) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hc : 1 ≤ c) (ht : 0 ≤ tq) (hr : 0 ≤ rq) (hm : 0 ≤ mq) (hN : 0 ≤ Nq)
    (hσ : σ = η / (24 * c * (tq + 1) * (rq + 1))) (hε : ε = σ * σ)
    (hB : B = 18 * (c * c * (c * c))) (hl : lam = η * η / (64 * B))
    (hθ : θ = 1 + 1 / (tq + 1)) (hρ : ρ = lam * ε / (2 * (1 + θ * θ)))
    (hR : R = 20 * (tq + 1) * (mq + 1) * (rq + 1) * (c * c)) (hζ : ζ = ρ * ρ / (16 * R)) :
    0 < ρ ∧ ρ ≤ 1 ∧ 0 ≤ ε ∧ ε ≤ 1 ∧ 0 < (tq * Nq * Nq + 1) / ζ := by
  have hc0 : 0 < c := by linarith
  have hden : 1 ≤ 24 * c * (tq + 1) * (rq + 1) := by
    have h1 : 1 ≤ c * (tq + 1) := by nlinarith
    have h2 : 1 ≤ c * (tq + 1) * (rq + 1) := by nlinarith
    nlinarith
  have hσ0 : 0 < σ := by rw [hσ]; positivity
  have hσ1 : σ ≤ 1 := by
    rw [hσ, div_le_one (by linarith)]; linarith
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hε1 : ε ≤ 1 := by rw [hε]; nlinarith
  have hB0 : 0 < B := by rw [hB]; positivity
  have hB1 : 1 ≤ B := by
    have h2 : 1 ≤ c * c := by nlinarith
    have h4 : 1 ≤ c * c * (c * c) := by nlinarith
    rw [hB]; linarith
  have hl0 : 0 < lam := by rw [hl]; positivity
  have hl1 : lam ≤ 1 := by
    rw [hl, div_le_one (by positivity)]
    have : η * η ≤ 1 := by nlinarith
    linarith
  have hθ0 : 0 ≤ θ := by rw [hθ]; positivity
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hρ1 : ρ ≤ 1 := by
    rw [hρ, div_le_one (by positivity)]
    have : lam * ε ≤ 1 := by nlinarith
    nlinarith
  have hR0 : 0 < R := by rw [hR]; positivity
  have hζ0 : 0 < ζ := by rw [hζ]; positivity
  refine ⟨hρ0, hρ1, hε0.le, hε1, ?_⟩
  have : 0 < tq * Nq * Nq + 1 := by positivity
  positivity

/-- **Parameter facts** for the relaxation bound: `0 < ρ ≤ 1`, `1 ≤ Ng`, `0 ≤ ε ≤ 1`. -/
theorem hfT_prm_facts (o : ObjRepT V d) (t : ℕ) {η₀ : ℚ} (hη : 0 < η₀) :
    0 < (prmOf o t η₀).ρ ∧ (prmOf o t η₀).ρ ≤ 1 ∧ 1 ≤ (prmOf o t η₀).Ng ∧
      0 ≤ (prmOf o t η₀).ε ∧ (prmOf o t η₀).ε ≤ 1 := by
  obtain ⟨hη0, -, hη1⟩ := prm_eta o t hη
  have hc1 : (1 : ℚ) ≤ (cO o : ℚ) := by exact_mod_cast one_le_cO o
  obtain ⟨hρ0, hρ1, hε0, hε1, hx⟩ := hfT_rat_facts (prmOf o t η₀).η (cO o : ℚ) (t : ℚ)
    (o.r : ℚ) (o.ent.length : ℚ) ((nH o : ℕ) : ℚ) (prmOf o t η₀).σ (prmOf o t η₀).ε
    (prmOf o t η₀).B (prmOf o t η₀).lam (prmOf o t η₀).θ (prmOf o t η₀).ρ (prmOf o t η₀).R
    (prmOf o t η₀).ζ hη0 hη1 hc1 (by positivity) (by positivity) (by positivity) (by positivity)
    rfl rfl rfl rfl rfl rfl rfl rfl
  refine ⟨hρ0, hρ1, ?_, hε0, hε1⟩
  show 1 ≤ ⌈((t : ℚ) * ((nH o : ℕ) : ℚ) * ((nH o : ℕ) : ℚ) + 1) / (prmOf o t η₀).ζ⌉₊
  exact Nat.one_le_iff_ne_zero.2 (Nat.pos_iff_ne_zero.1 (Nat.ceil_pos.2 hx))

/-! ## Polynomial closure (copied from `lopercN_lmoPercM_time_le`, `lmoT_P1`, renamed) -/

/-- `f Z` is at most a fixed power of `Z + 2`. -/
def hfT_P1 (f : ℕ → ℕ) : Prop := ∃ K : ℕ, ∀ Z, f Z ≤ (Z + 2) ^ K

theorem hfT_P1.const (c : ℕ) : hfT_P1 (fun _ => c) :=
  ⟨c, fun _ => (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left (by omega) c)⟩

theorem hfT_P1.var : hfT_P1 (fun Z => Z) :=
  ⟨1, fun Z => by show Z ≤ _; rw [pow_one]; omega⟩

theorem hfT_P1.add {f g : ℕ → ℕ} (hf : hfT_P1 f) (hg : hfT_P1 g) :
    hfT_P1 (fun Z => f Z + g Z) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨a + b + 1, fun Z => ?_⟩
  show f Z + g Z ≤ _
  have hX : 1 ≤ Z + 2 := by omega
  have h1 : (Z + 2) ^ a ≤ (Z + 2) ^ (a + b) := Nat.pow_le_pow_right hX (by omega)
  have h2 : (Z + 2) ^ b ≤ (Z + 2) ^ (a + b) := Nat.pow_le_pow_right hX (by omega)
  have h3 : (Z + 2) ^ (a + b) * 2 ≤ (Z + 2) ^ (a + b) * (Z + 2) :=
    Nat.mul_le_mul_left _ (by omega)
  rw [pow_succ]
  have := ha Z
  have := hb Z
  omega

theorem hfT_P1.mul {f g : ℕ → ℕ} (hf : hfT_P1 f) (hg : hfT_P1 g) :
    hfT_P1 (fun Z => f Z * g Z) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨a + b, fun Z => by rw [pow_add]; exact Nat.mul_le_mul (ha Z) (hb Z)⟩

theorem hfT_P1.pow {f : ℕ → ℕ} (hf : hfT_P1 f) (k : ℕ) : hfT_P1 (fun Z => f Z ^ k) := by
  obtain ⟨a, ha⟩ := hf
  exact ⟨a * k, fun Z => by rw [pow_mul]; exact Nat.pow_le_pow_left (ha Z) k⟩

/-- The cost of one test at the common bound `Z` (castQ, mulQ, the relaxation). -/
def hfT_c (Cr Z : ℕ) : ℕ := Z + 1 + (2 * Z + 2) ^ 2 + (Z + 1) * (7 * Z + 6) ^ Cr

/-- The cost of the value search at the common bound `Z`. -/
def hfT_G (Cr Z : ℕ) : ℕ := Z * (hfT_c Cr Z + 6 * (Z + 3) ^ 2) + hfT_c Cr Z

theorem hfT_P1_G (Cr : ℕ) : hfT_P1 (hfT_G Cr) := by
  have h : hfT_G Cr = fun Z => Z * ((Z + 1 + (2 * Z + 2) ^ 2 + (Z + 1) * (7 * Z + 6) ^ Cr) +
      6 * (Z + 3) ^ 2) + (Z + 1 + (2 * Z + 2) ^ 2 + (Z + 1) * (7 * Z + 6) ^ Cr) := rfl
  rw [h]
  repeat' (first
    | with_reducible exact hfT_P1.var
    | with_reducible apply hfT_P1.add
    | with_reducible apply hfT_P1.mul
    | with_reducible apply hfT_P1.pow
    | with_reducible apply hfT_P1.const)

/-- The explicit bound of `hfT_time_generic` is at most `hfT_G Cr M` when every atom is `≤ M`
(free natural variables: `a = size Hb`, `b = sizeQ δb`, `c = sizeQ ε`, `e = sizeQ ρ`,
`f = size Ng`, `w = size o + t`). -/
theorem hfT_expr_le (Cr M nb a b c e f K w : ℕ) (hnb : nb ≤ M) (ha : a ≤ M) (hb : b ≤ M)
    (hc : c ≤ M) (he : e ≤ M) (hf : f ≤ M) (hK : K ≤ M) (hw : w ≤ M) :
    nb * ((a + 1 + (a + 1 + b + 1) ^ 2 +
        (K + 1) * (w + (c + 3 + a + 1 + b + e + f) + K + 2) ^ Cr) + 6 * (a + 3) ^ 2) +
      (a + 1 + (a + 1 + b + 1) ^ 2 + (K + 1) * (w + (c + 3 + a + 1 + b + e + f) + K + 2) ^ Cr) ≤
      hfT_G Cr M := by
  have h1 : a + 1 + b + 1 ≤ 2 * M + 2 := by omega
  have h2 : w + (c + 3 + a + 1 + b + e + f) + K + 2 ≤ 7 * M + 6 := by omega
  have hcc : a + 1 + (a + 1 + b + 1) ^ 2 +
      (K + 1) * (w + (c + 3 + a + 1 + b + e + f) + K + 2) ^ Cr ≤ hfT_c Cr M := by
    unfold hfT_c
    have h3 : (a + 1 + b + 1) ^ 2 ≤ (2 * M + 2) ^ 2 := Nat.pow_le_pow_left h1 2
    have h4 : (K + 1) * (w + (c + 3 + a + 1 + b + e + f) + K + 2) ^ Cr ≤
        (M + 1) * (7 * M + 6) ^ Cr :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left h2 Cr)
    omega
  unfold hfT_G
  have h5 : (a + 3) ^ 2 ≤ (M + 3) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h6 : nb * ((a + 1 + (a + 1 + b + 1) ^ 2 +
        (K + 1) * (w + (c + 3 + a + 1 + b + e + f) + K + 2) ^ Cr) + 6 * (a + 3) ^ 2) ≤
      M * (hfT_c Cr M + 6 * (M + 3) ^ 2) :=
    Nat.mul_le_mul hnb (by omega)
  omega

/-! ## The value search -/

/-- Time of one bisection test. -/
theorem hfT_bisTestM_time (o : ObjRepT V d) (t : ℕ) (P : LPrm) (k : ℕ) :
    (bisTestM o t P (fun j => vmat o j) (hsPt o t P.ε) k).time =
      (Nat.size k + 1) + (sizeQ (k : ℚ) + sizeQ P.δb + 1) ^ 2 +
        (relaxQM o t P.ε ((k : ℚ) * P.δb) P.ρ P.Ng (fun j => vmat o j) P.K
          (hsPt o t P.ε)).time := by
  unfold bisTestM
  simp only [time_bind, castQ, mulQ, time_charge, val_charge, sizeN]
  split <;> simp only [time_pure] <;> omega

/-- Time of the value search, for an arbitrary parameter record. -/
theorem hfT_time_generic (o : ObjRepT V d) (t : ℕ) (P : LPrm) (S T : ℕ)
    (hS : Nat.size P.Hb + 1 + sizeQ P.δb ≤ S)
    (hr : ∀ k : ℕ, k ≤ P.Hb →
      (relaxQM o t P.ε ((k : ℚ) * P.δb) P.ρ P.Ng (fun j => vmat o j) P.K
        (hsPt o t P.ε)).time ≤ T) :
    (hfPtM o t P (fun j => vmat o j) (hsPt o t P.ε)).time ≤
      P.nb * ((Nat.size P.Hb + 1 + (S + 1) ^ 2 + T) + 6 * (Nat.size P.Hb + 3) ^ 2) +
        (Nat.size P.Hb + 1 + (S + 1) ^ 2 + T) := by
  have hc : ∀ j, j ≤ P.Hb →
      (bisTestM o t P (fun j => vmat o j) (hsPt o t P.ε) j).time ≤
        Nat.size P.Hb + 1 + (S + 1) ^ 2 + T := by
    intro j hj
    rw [hfT_bisTestM_time]
    have h1 := size_mono hj
    have h2 : (sizeQ (j : ℚ) + sizeQ P.δb + 1) ^ 2 ≤ (S + 1) ^ 2 :=
      Nat.pow_le_pow_left (by rw [sizeQ_natCast]; omega) 2
    have h3 := hr j hj
    omega
  have hb := CriticalCounting.Walks.Cost.bisectM_time_le _ hc P.nb 0 P.Hb le_rfl (Nat.zero_le _)
  have hk : (CriticalCounting.Walks.Cost.bisectM
      (bisTestM o t P (fun j => vmat o j) (hsPt o t P.ε)) P.nb 0 P.Hb).val ≤ P.Hb := by
    rw [CriticalCounting.Walks.Cost.bisectM_val]
    exact CriticalCounting.Walks.Cost.bisect_le _ _ _ _ (Nat.zero_le _)
  unfold hfPtM
  simp only [time_bind, castQ, mulQ, time_charge, val_charge, sizeN]
  generalize hK : (CriticalCounting.Walks.Cost.bisectM
      (bisTestM o t P (fun j => vmat o j) (hsPt o t P.ε)) P.nb 0 P.Hb).val = k at hk ⊢
  have h1 := size_mono hk
  have h2 : (sizeQ (k : ℚ) + sizeQ P.δb + 1) ^ 2 ≤ (S + 1) ^ 2 :=
    Nat.pow_le_pow_left (by rw [sizeQ_natCast]; omega) 2
  have h3 := hr k hk
  split <;> simp only [time_pure] <;> omega

/-- The bound of `hfT_time_generic` at the bit bound `s` of the relaxation calls (the sum of the
parameter sizes), from the relaxation time bound at a fixed `Cr` (the conclusion of M2c at one
objective) and the parameter facts `0 < ρ ≤ 1`, `1 ≤ Ng`, `0 ≤ ε ≤ 1`. -/
theorem hfT_time_P (Cr : ℕ) (o : ObjRepT V d) (t : ℕ) (P : LPrm)
    (hr : ∀ (ε θ' ρ : ℚ) (Ng k s : ℕ) (H : Pt o t), 0 < ρ → ρ ≤ 1 → 1 ≤ Ng → sizeQ ε ≤ s →
      sizeQ θ' ≤ s → sizeQ ρ ≤ s → Nat.size Ng ≤ s → (∀ j x y, |H j x y| ≤ 1) →
      (∀ j x y, sizeQ (H j x y) ≤ s) →
      (relaxQM o t ε θ' ρ Ng (fun j => vmat o j) k H).time ≤
        (k + 1) * (o.size + t + s + k + 2) ^ Cr)
    (hρ0 : 0 < P.ρ) (hρ1 : P.ρ ≤ 1) (hNg1 : 1 ≤ P.Ng) (hε0 : 0 ≤ P.ε) (hε1 : P.ε ≤ 1) :
    (hfPtM o t P (fun j => vmat o j) (hsPt o t P.ε)).time ≤
      P.nb * ((Nat.size P.Hb + 1 + (Nat.size P.Hb + 1 + sizeQ P.δb + 1) ^ 2 +
          (P.K + 1) * (o.size + t + (sizeQ P.ε + 3 + Nat.size P.Hb + 1 + sizeQ P.δb + sizeQ P.ρ +
            Nat.size P.Ng) + P.K + 2) ^ Cr) + 6 * (Nat.size P.Hb + 3) ^ 2) +
        (Nat.size P.Hb + 1 + (Nat.size P.Hb + 1 + sizeQ P.δb + 1) ^ 2 +
          (P.K + 1) * (o.size + t + (sizeQ P.ε + 3 + Nat.size P.Hb + 1 + sizeQ P.δb + sizeQ P.ρ +
            Nat.size P.Ng) + P.K + 2) ^ Cr) := by
  apply hfT_time_generic o t P _ _ le_rfl
  intro k hk
  apply hr _ _ _ _ _ _ _ hρ0 hρ1 hNg1 (by omega) ?_ (by omega) (by omega)
    (hfT_hsPt_abs o t hε0 hε1) ?_
  · have h1 := hfT_theta_size k P.δb
    have h2 := size_mono hk
    omega
  · intro j x y
    have := hfT_hsPt_size o t P.ε j x y
    omega

end Obj

/-! ## The node -/

/-- **[PROVED] M2d. Time of the value search** (frozen statement `hfPtM_time_le`,
`LOPercNodes.lean:629`; learner.md §5.3 *Cost*: "There are `O(log(c/η₀))` bisection rounds, each
with `⌈4R²/ρ²⌉ = poly(c, t, r, m, 1/η₀)` iterations"), as the implication from the frozen nodes
M2c `relaxQM_time_le`, S1 `prm_bits` and S1K `prm_K_le` (allowed `may_assume`, verbatim, at the
same `d`; M2c with its own `hK_*` binders as arrows).  The K-LA interface hypotheses `hK_*` are
those of the frozen statement, verbatim. -/
theorem hfPtM_time_le_proof {d : ℕ}
    (H_relaxQM_time_le :
      (hK_ldlQ_bits : ∃ C : ℕ, ∀ (n s : ℕ) (S : Matrix (Fin n) (Fin n) ℚ), (∀ i j, sizeQ (S i j) ≤ s) →
        (ldlQ n S).AllQ (fun q => sizeQ q ≤ (n + s + 2) ^ C)) →
      (hK_ldlQM_time_le : ∃ C : ℕ, ∀ (n s : ℕ) (S : Matrix (Fin n) (Fin n) ℚ), (∀ i j, sizeQ (S i j) ≤ s) →
        (ldlQM n S).time ≤ (n + s + 2) ^ C) →
      (hK_sqrtM_time_le : ∃ C : ℕ, ∀ (s : ℕ) (x τ : ℚ), sizeQ x ≤ s → sizeQ τ ≤ s →
        (sqrtHiM x τ).time ≤ (s + 2) ^ C ∧ (sqrtLoRelM x τ).time ≤ (s + 2) ^ C) →
      (hK_shrinkRoundM_time_le : ∃ C : ℕ, ∀ (r s N : ℕ) (γ : ℚ) (A : Matrix (Fin r) (Fin r) ℚ), (∀ i j, sizeQ (A i j) ≤ s) →
        sizeQ γ ≤ s → Nat.size N ≤ s → (shrinkRoundM γ N A).time ≤ (r + s + 2) ^ C) →
      ∃ C : ℕ, ∀ (V : Type) [DecidableEq V] (o : ObjRepT V d) (t : ℕ) (ε θ' ρ : ℚ) (Ng k s : ℕ)
        (H : Pt o t), 0 < ρ → ρ ≤ 1 → 1 ≤ Ng → sizeQ ε ≤ s → sizeQ θ' ≤ s → sizeQ ρ ≤ s →
        Nat.size Ng ≤ s → (∀ j x y, |H j x y| ≤ 1) → (∀ j x y, sizeQ (H j x y) ≤ s) →
        (relaxQM o t ε θ' ρ Ng (fun j => vmat o j) k H).time ≤
          (k + 1) * (o.size + t + s + k + 2) ^ C)
    (H_prm_bits :
      ∃ C : ℕ, ∀ (V : Type) [DecidableEq V] (o : ObjRepT V d) (t : ℕ) (η₀ : ℚ), 0 < η₀ →
        (∀ q ∈ [(prmOf o t η₀).η, (prmOf o t η₀).c, (prmOf o t η₀).θ, (prmOf o t η₀).σ,
            (prmOf o t η₀).ε, (prmOf o t η₀).B, (prmOf o t η₀).lam, (prmOf o t η₀).ρ,
            (prmOf o t η₀).R, (prmOf o t η₀).ζ, (prmOf o t η₀).δb, (prmOf o t η₀).τ,
            (prmOf o t η₀).τa], sizeQ q ≤ (o.size + t + ⌈η₀⁻¹⌉₊ + 2) ^ C) ∧
          Nat.size (prmOf o t η₀).Ng ≤ (o.size + t + ⌈η₀⁻¹⌉₊ + 2) ^ C ∧
          Nat.size (prmOf o t η₀).K ≤ (o.size + t + ⌈η₀⁻¹⌉₊ + 2) ^ C ∧
          Nat.size (prmOf o t η₀).Hb ≤ (o.size + t + ⌈η₀⁻¹⌉₊ + 2) ^ C)
    (H_prm_K_le :
      ∃ C : ℕ, ∀ (V : Type) [DecidableEq V] (o : ObjRepT V d) (t : ℕ) (η₀ : ℚ), 0 < η₀ →
        (prmOf o t η₀).K ≤ (o.size + t + cO o + ⌈η₀⁻¹⌉₊ + 2) ^ C)
    (hK_ldlQ_bits : ∃ C : ℕ, ∀ (n s : ℕ) (S : Matrix (Fin n) (Fin n) ℚ), (∀ i j, sizeQ (S i j) ≤ s) →
      (ldlQ n S).AllQ (fun q => sizeQ q ≤ (n + s + 2) ^ C))
    (hK_ldlQM_time_le : ∃ C : ℕ, ∀ (n s : ℕ) (S : Matrix (Fin n) (Fin n) ℚ), (∀ i j, sizeQ (S i j) ≤ s) →
      (ldlQM n S).time ≤ (n + s + 2) ^ C)
    (hK_sqrtM_time_le : ∃ C : ℕ, ∀ (s : ℕ) (x τ : ℚ), sizeQ x ≤ s → sizeQ τ ≤ s →
      (sqrtHiM x τ).time ≤ (s + 2) ^ C ∧ (sqrtLoRelM x τ).time ≤ (s + 2) ^ C)
    (hK_shrinkRoundM_time_le : ∃ C : ℕ, ∀ (r s N : ℕ) (γ : ℚ) (A : Matrix (Fin r) (Fin r) ℚ), (∀ i j, sizeQ (A i j) ≤ s) →
      sizeQ γ ≤ s → Nat.size N ≤ s → (shrinkRoundM γ N A).time ≤ (r + s + 2) ^ C) :
    ∃ C : ℕ, ∀ (V : Type) [DecidableEq V] (o : ObjRepT V d) (t : ℕ) (η₀ : ℚ), 0 < η₀ →
      (hfPtM o t (prmOf o t η₀) (fun j => vmat o j) (hsPt o t (prmOf o t η₀).ε)).time ≤
        (o.size + t + cO o + ⌈η₀⁻¹⌉₊ + 2) ^ C := by
  obtain ⟨Cr, hr⟩ := H_relaxQM_time_le hK_ldlQ_bits hK_ldlQM_time_le hK_sqrtM_time_le
    hK_shrinkRoundM_time_le
  obtain ⟨C1, h1⟩ := H_prm_bits
  obtain ⟨Ck, hk⟩ := H_prm_K_le
  obtain ⟨KG, hKG⟩ := hfT_P1_G Cr
  refine ⟨(C1 + Ck + 2) * KG, fun V _ o t η₀ hη => ?_⟩
  obtain ⟨hρ0, hρ1, hNg1, hε0, hε1⟩ := hfT_prm_facts o t hη
  obtain ⟨hq, hNg, -, hHb⟩ := h1 V o t η₀ hη
  have hKX := hk V o t η₀ hη
  have sε := hq (prmOf o t η₀).ε (by simp)
  have sδ := hq (prmOf o t η₀).δb (by simp)
  have sρ := hq (prmOf o t η₀).ρ (by simp)
  have hT := hfT_time_P Cr o t (prmOf o t η₀) (hr V o t) hρ0 hρ1 hNg1 hε0 hε1
  have hnb : (prmOf o t η₀).nb ≤ Nat.size (prmOf o t η₀).Hb := clog_le_size (prmOf o t η₀).Hb
  obtain ⟨X, hX⟩ : ∃ X, X = o.size + t + cO o + ⌈η₀⁻¹⌉₊ + 2 := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = X ^ (C1 + Ck + 1) := ⟨_, rfl⟩
  have hX2 : 2 ≤ X := by omega
  have hYX : (o.size + t + ⌈η₀⁻¹⌉₊ + 2) ^ C1 ≤ M := by
    rw [hM]
    calc (o.size + t + ⌈η₀⁻¹⌉₊ + 2) ^ C1 ≤ X ^ C1 := Nat.pow_le_pow_left (by omega) _
      _ ≤ X ^ (C1 + Ck + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hKM : (prmOf o t η₀).K ≤ M := by
    rw [hM]
    refine hKX.trans ?_
    rw [← hX]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hXM : X ≤ M := by
    rw [hM]
    calc X = X ^ 1 := (pow_one X).symm
      _ ≤ X ^ (C1 + Ck + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hwM : o.size + t ≤ M := by omega
  have hE := hfT_expr_le Cr M _ _ _ _ _ _ _ _ (hnb.trans (hHb.trans hYX)) (hHb.trans hYX)
    (sδ.trans hYX) (sε.trans hYX) (sρ.trans hYX) (hNg.trans hYX) hKM hwM
  have hM2 : M + 2 ≤ X ^ (C1 + Ck + 2) := by
    rw [pow_succ, ← hM]
    have : 2 ≤ M := le_trans hX2 hXM
    nlinarith
  calc (hfPtM o t (prmOf o t η₀) (fun j => vmat o j) (hsPt o t (prmOf o t η₀).ε)).time
      ≤ hfT_G Cr M := hT.trans hE
    _ ≤ (M + 2) ^ KG := hKG M
    _ ≤ (X ^ (C1 + Ck + 2)) ^ KG := Nat.pow_le_pow_left hM2 KG
    _ = (o.size + t + cO o + ⌈η₀⁻¹⌉₊ + 2) ^ ((C1 + Ck + 2) * KG) := by rw [← pow_mul, hX]

end CritFPTAS.LOPerc.N
