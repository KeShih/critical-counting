import CritFPTAS.SCZ12
import CritFPTAS.ahm2bN_r20_sum

/-!
# Probe 2, tracks A6/A4, part (a): (R18) as a literal product of local prices, LENGTH, (Z12)

Probe file, **outside the root** (`CritFPTAS.lean` does not import it).  Report:
`formalization/reports/simplify/probe2/A6A4-lean.md`.  Inputs: the two independent derivations
`reports/simplify/probe2/A6A4-derivation-A.md` (§§2.1–2.6, 4, 5) and `-B.md` (§§2.1–2.5).

Source (`proof/readout.md:29–39`):
> Fix a length `m`, a scheduled interval and its class. For a preceding stretch put `G` equal to the
> distance from its first `D` issuer to its final stop […] All its individual gaps sum to `G`. If `k`
> is the summed original degree and `l` the summed number of continuations, then `k ≥ 1, 0 ≤ G ≤ m,
> m ≤ G + l + Ck`. […] For fixed `k,l,G` the total variation of coefficients, omitting terminal
> forecast factors and before dividing by (R16), is bounded for arbitrarily small `ε > 0` by
> `(C_ε t₀)^k e^{ε(m+l+G)} θ^l d^{-G}`, `θ < d^{-1/2}`.   (R18)
> Use (W3) and (U5) with smaller losses. The number of allocations of gaps among at most `k` links is
> bounded by `C_ε^k e^{εG/4}` […] Specifying the terminal side names, subinterval and offsets costs at
> most polynomial factors […] Use (A20) on the footprints, counting each union only once, and (Z12) on
> actual emissions with small enough modulus overhead. […] The forbidden-name factor has modulus at
> most two.

## What is formalized (all sorry-free)

1. Generic total-variation steps (derivation A F11/F12, B F10/F11): `tv_piProd` (the TV of a literal
   product over a product index set is the product of the local TVs), `tv_mix_le` (Repair-A
   relabelling mixture: TV ≤ sup), `tv_name_le` (name phase `|1+ξ_a| ≤ 2` shared by the histories).
2. The skeleton count (`readout.md:39`, "allocations of gaps among at most `k` links", the
   `(k_a)`/`(l_a)`/`(g_a)` sums of A §2.6): `skelSum_le` — for word prices `≤ A^{k'} X^{l'}` and
   link prices `≤ B Y^g`, the sum over all skeletons (any `r < k` stretch words, degrees `≥ 1`,
   continuations `≥ 0`, gaps `≥ 1`) of shape `(k,l,G)` is `≤ (1−s)^{-1}(4A(1+β))^k (X/s)^l (Y/s)^G`,
   `β = Bs/(1−s)²`, for every `s ∈ (0,1)`.
3. The implicit-interval term model `ImplModel` (the weight `termWt` is **defined** as the product of
   the local factors F1–F12 of derivation A §2.1) and the per-factor hypotheses `LocalPrices` (one
   field per named step), the read-charge condition `ReadCharge`, and the assembled bound
   `r18_of_local`: `tvImpl ≤ (r18Const)^k e^{ε(m+l+G)} θ^l d^{-G}` under explicit loss inequalities.
4. (Z12): `emitProd_union`, `readProd_union`, `phaseProd_noRead`, `implicit_z12_le` (the
   per-interval factor is a literal factor of the global phase product; with `R_I = ∅` and
   `|D_I| ≤ 2` it has modulus `≤ e^{2ε_Z}`); `z12_field_of_phaseProd` (the root `SC.Z12.z12_bound`
   supplies the `z12` field);
   `readCharge_of_noRead` (`R_I = ∅` gives the condition with `c = 0`); the counterexample
   `r18_fails_without_readCharge` (with one read of large charge, the bound fails for **every**
   constant) built on the root `phaseProd` at a positive-probability outcome (`bad_outcome_pos`).
5. FIX-2 (parameter order): `r18_underivable_of_eta_gt` — with the (W3) loss `η > ε`, the frozen
   (R18) shape at loss `ε` fails for an instance attaining (W3), for every constant;
   `r18_underivable_of_eta_gt_two` — the same with `m = l` (so `l ≤ m`) once `η > 2ε`.
6. LENGTH: `length_abstract` (the exact identity `m − G = (i₁−f) + (e₀−μ) + g + 1`, the bound,
   `0 ≤ G ≤ m`, `ℓ₀`-independence), `length_offsetD`, `length_sharp`.
7. Consumer check: `r18_to_r20` — the assembled (R18) bound and LENGTH feed the proved node
   `CritFPTAS.AH.N.r20_sum`; the (W3) loss must lie below the `ε₀` that `r20_sum` returns.
-/

noncomputable section

namespace CritFPTAS.Probe2A6A4

open Finset

/-! ## 1. Generic total-variation steps -/

/-- **Literal product ⇒ product of local TVs** (derivation A §2.1 "the weight of an implicit term is
literally the product F1–F12"; B §2.2): over a product index set, the total variation of a product
of local weights equals the product of the local total variations. -/
theorem tv_piProd {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : ι → Type*}
    (S : ∀ i, Finset (κ i)) (w : ∀ i, κ i → ℂ) :
    ∑ τ ∈ Fintype.piFinset S, ‖∏ i, w i (τ i)‖ = ∏ i, ∑ t ∈ S i, ‖w i t‖ := by
  simp_rw [norm_prod]
  exact (Finset.prod_univ_sum S (fun i t => ‖w i t‖)).symm

/-- **Repair A, the relabelling mixture** (derivation A FIX-5, F12; B F11): a mixture of mass one
has total variation at most the supremum of the total variations of its components. -/
theorem tv_mix_le {M T : Type*} (Ms : Finset M) (Ts : Finset T) (π : M → ℝ)
    (hπ0 : ∀ β ∈ Ms, 0 ≤ π β) (hπ1 : ∑ β ∈ Ms, π β = 1) (F : M → T → ℂ) {b : ℝ}
    (hb : ∀ β ∈ Ms, ∑ τ ∈ Ts, ‖F β τ‖ ≤ b) :
    ∑ τ ∈ Ts, ‖∑ β ∈ Ms, (π β : ℂ) * F β τ‖ ≤ b := by
  calc ∑ τ ∈ Ts, ‖∑ β ∈ Ms, (π β : ℂ) * F β τ‖
      ≤ ∑ τ ∈ Ts, ∑ β ∈ Ms, π β * ‖F β τ‖ := by
        refine Finset.sum_le_sum fun τ _ => (norm_sum_le _ _).trans (le_of_eq ?_)
        refine Finset.sum_congr rfl fun β hβ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hπ0 β hβ)]
    _ = ∑ β ∈ Ms, π β * ∑ τ ∈ Ts, ‖F β τ‖ := by
        rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
    _ ≤ ∑ β ∈ Ms, π β * b :=
        Finset.sum_le_sum fun β hβ => mul_le_mul_of_nonneg_left (hb β hβ) (hπ0 β hβ)
    _ = b := by rw [← Finset.sum_mul, hπ1, one_mul]

/-- **The forbidden-name factor** (`readout.md:39`, "The forbidden-name factor has modulus at most
two. It depends only on […] the class and the designated site. Distinct histories at one such name
use this same factor inside their sum"; derivation A §2.3): the total variation over names is at
most twice the total variation over histories. -/
theorem tv_name_le {N H : Type*} (Ns : Finset N) (hist : N → Finset H) (ξ : N → ℂ)
    (hξ : ∀ n ∈ Ns, ‖1 + ξ n‖ ≤ 2) (w : H → ℂ) :
    ∑ n ∈ Ns, ‖(1 + ξ n) * ∑ h ∈ hist n, w h‖ ≤ 2 * ∑ n ∈ Ns, ∑ h ∈ hist n, ‖w h‖ := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn => ?_
  rw [norm_mul]
  exact mul_le_mul (hξ n hn) (norm_sum_le _ _) (norm_nonneg _) (by norm_num)

/-! ## 2. The skeleton count -/

/-- **The skeleton sum** of shape `(k,l,G)`: `r` stretch `D` words (index `b.succ`) plus the terminal
word (index `0`), degrees `kk a ≥ 1` (`words.md:27`, positive input degree), continuations
`ll a ≥ 0`, gaps `gg b ≥ 1` (pivots strictly increasing up to the final stop), with
`Σ kk = k`, `Σ ll = l`, `Σ gg = G` (`readout.md:29`, "All its individual gaps sum to `G`").  The
terminal carries the price `P0`, a stretch word with its stopped link the price `P1`.  Since every
word has degree `≥ 1`, `r < k`. -/
def skelSum (P0 : ℕ → ℕ → ℝ) (P1 : ℕ → ℕ → ℕ → ℝ) (k l G : ℕ) : ℝ :=
  ∑ r ∈ range k, ∑ kk ∈ Fintype.piFinset (fun _ : Fin (r + 1) => Ico 1 (k + 1)),
    ∑ ll ∈ Fintype.piFinset (fun _ : Fin (r + 1) => range (l + 1)),
      ∑ gg ∈ Fintype.piFinset (fun _ : Fin r => Ico 1 (G + 1)),
        if ∑ a, kk a = k ∧ ∑ a, ll a = l ∧ ∑ b, gg b = G then
          P0 (kk 0) (ll 0) * ∏ b : Fin r, P1 (kk b.succ) (ll b.succ) (gg b)
        else 0

/-- Geometric sums used by the tilt. -/
theorem geom_Ico_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (m n : ℕ) :
    ∑ j ∈ Ico m n, x ^ j ≤ x ^ m / (1 - x) := geom_sum_Ico_le_of_lt_one hx0 hx1

theorem half_sum_le_one (k : ℕ) : ∑ j ∈ Ico 1 (k + 1), (1 / 2 : ℝ) ^ j ≤ 1 := by
  have h := geom_Ico_le (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num) 1 (k + 1)
  have : (1 / 2 : ℝ) ^ 1 / (1 - 1 / 2) = 1 := by norm_num
  linarith

/-- The per-`r` bound: the tilt by `(1/2)^{kk}`, `s^{ll}`, `s^{gg}`. -/
theorem skel_r_le {A X B Y s : ℝ} (hA : 0 ≤ A) (hX : 0 ≤ X) (hB : 0 ≤ B) (hY : 0 ≤ Y)
    (hs0 : 0 < s) (hs1 : s < 1) (P0 : ℕ → ℕ → ℝ) (P1 : ℕ → ℕ → ℕ → ℝ)
    (hP0 : ∀ k' l', 1 ≤ k' → 0 ≤ P0 k' l' ∧ P0 k' l' ≤ A ^ k' * X ^ l')
    (hP1 : ∀ k' l' g, 1 ≤ k' → 1 ≤ g →
      0 ≤ P1 k' l' g ∧ P1 k' l' g ≤ A ^ k' * X ^ l' * (B * Y ^ g))
    (k l G r : ℕ) :
    ∑ kk ∈ Fintype.piFinset (fun _ : Fin (r + 1) => Ico 1 (k + 1)),
      ∑ ll ∈ Fintype.piFinset (fun _ : Fin (r + 1) => range (l + 1)),
        ∑ gg ∈ Fintype.piFinset (fun _ : Fin r => Ico 1 (G + 1)),
          (if ∑ a, kk a = k ∧ ∑ a, ll a = l ∧ ∑ b, gg b = G then
            P0 (kk 0) (ll 0) * ∏ b : Fin r, P1 (kk b.succ) (ll b.succ) (gg b) else 0)
      ≤ (2 * A) ^ k * (X / s) ^ l * (Y / s) ^ G * B ^ r *
          ((1 - s)⁻¹) ^ (r + 1) * (s / (1 - s)) ^ r := by
  set c : ℝ := (2 * A) ^ k * (X / s) ^ l * (Y / s) ^ G * B ^ r with hc
  have hc0 : 0 ≤ c := by
    have : 0 ≤ X / s := div_nonneg hX hs0.le
    have : 0 ≤ Y / s := div_nonneg hY hs0.le
    positivity
  set Fk : (Fin (r + 1) → ℕ) → ℝ := fun kk => ∏ a, (1 / 2 : ℝ) ^ kk a with hFk
  set Fl : (Fin (r + 1) → ℕ) → ℝ := fun ll => ∏ a, s ^ ll a with hFl
  set Fg : (Fin r → ℕ) → ℝ := fun gg => ∏ b, s ^ gg b with hFg
  have hFk0 : ∀ kk, 0 ≤ Fk kk := fun kk => prod_nonneg fun _ _ => by positivity
  have hFl0 : ∀ ll, 0 ≤ Fl ll := fun ll => prod_nonneg fun _ _ => pow_nonneg hs0.le _
  have hFg0 : ∀ gg, 0 ≤ Fg gg := fun gg => prod_nonneg fun _ _ => pow_nonneg hs0.le _
  -- Step A: each summand is below the tilted product
  have hterm : ∀ kk ∈ Fintype.piFinset (fun _ : Fin (r + 1) => Ico 1 (k + 1)),
      ∀ ll ∈ Fintype.piFinset (fun _ : Fin (r + 1) => range (l + 1)),
      ∀ gg ∈ Fintype.piFinset (fun _ : Fin r => Ico 1 (G + 1)),
      (if ∑ a, kk a = k ∧ ∑ a, ll a = l ∧ ∑ b, gg b = G then
        P0 (kk 0) (ll 0) * ∏ b : Fin r, P1 (kk b.succ) (ll b.succ) (gg b) else 0)
        ≤ c * (Fk kk * Fl ll * Fg gg) := by
    intro kk hkk ll _ gg hgg
    have hkk1 : ∀ a, 1 ≤ kk a := fun a => (mem_Ico.1 (Fintype.mem_piFinset.1 hkk a)).1
    have hgg1 : ∀ b, 1 ≤ gg b := fun b => (mem_Ico.1 (Fintype.mem_piFinset.1 hgg b)).1
    split_ifs with hcond
    · obtain ⟨hk, hl, hG⟩ := hcond
      have h1 : P0 (kk 0) (ll 0) * ∏ b : Fin r, P1 (kk b.succ) (ll b.succ) (gg b) ≤
          A ^ kk 0 * X ^ ll 0 *
            ∏ b : Fin r, (A ^ kk b.succ * X ^ ll b.succ * (B * Y ^ gg b)) := by
        refine mul_le_mul (hP0 _ _ (hkk1 0)).2 ?_ (prod_nonneg fun b _ =>
          (hP1 _ _ _ (hkk1 _) (hgg1 b)).1) (by positivity)
        exact prod_le_prod₀ (fun b _ => (hP1 _ _ _ (hkk1 _) (hgg1 b)).1)
          fun b _ => (hP1 _ _ _ (hkk1 _) (hgg1 b)).2
      have h2 : A ^ kk 0 * X ^ ll 0 *
            ∏ b : Fin r, (A ^ kk b.succ * X ^ ll b.succ * (B * Y ^ gg b)) =
          A ^ k * X ^ l * (B ^ r * Y ^ G) := by
        rw [prod_mul_distrib, prod_mul_distrib, prod_mul_distrib, prod_const, card_univ,
          Fintype.card_fin, prod_pow_eq_pow_sum, prod_pow_eq_pow_sum, prod_pow_eq_pow_sum]
        rw [← hk, ← hl, ← hG, Fin.sum_univ_succ, Fin.sum_univ_succ, pow_add, pow_add]
        ring
      have h3 : c * (Fk kk * Fl ll * Fg gg) = A ^ k * X ^ l * (B ^ r * Y ^ G) := by
        simp only [hc, hFk, hFl, hFg]
        rw [prod_pow_eq_pow_sum, prod_pow_eq_pow_sum, prod_pow_eq_pow_sum, hk, hl, hG]
        have hs : s ≠ 0 := hs0.ne'
        rw [mul_pow, div_pow, div_pow]
        field_simp
        rw [show (2 : ℝ) ^ k * A ^ k * X ^ l * Y ^ G * B ^ r * (1 / 2) ^ k =
            ((2 : ℝ) * (1 / 2)) ^ k * (A ^ k * X ^ l * Y ^ G * B ^ r) by rw [mul_pow]; ring]
        norm_num
      rw [h3]; exact h1.trans h2.le
    · exact mul_nonneg hc0 (mul_nonneg (mul_nonneg (hFk0 kk) (hFl0 ll)) (hFg0 gg))
  -- Step B: factorize the tilted sum
  have hfac : ∑ kk ∈ Fintype.piFinset (fun _ : Fin (r + 1) => Ico 1 (k + 1)),
      ∑ ll ∈ Fintype.piFinset (fun _ : Fin (r + 1) => range (l + 1)),
        ∑ gg ∈ Fintype.piFinset (fun _ : Fin r => Ico 1 (G + 1)), c * (Fk kk * Fl ll * Fg gg) =
      c * ((∑ j ∈ Ico 1 (k + 1), (1 / 2 : ℝ) ^ j) ^ (r + 1) *
        (∑ j ∈ range (l + 1), s ^ j) ^ (r + 1) * (∑ j ∈ Ico 1 (G + 1), s ^ j) ^ r) := by
    have ek : ∑ kk ∈ Fintype.piFinset (fun _ : Fin (r + 1) => Ico 1 (k + 1)), Fk kk =
        (∑ j ∈ Ico 1 (k + 1), (1 / 2 : ℝ) ^ j) ^ (r + 1) :=
      (Finset.prod_univ_sum (fun _ : Fin (r + 1) => Ico 1 (k + 1))
        (fun _ j => (1 / 2 : ℝ) ^ j)).symm.trans (Fin.prod_const _ _)
    have el : ∑ ll ∈ Fintype.piFinset (fun _ : Fin (r + 1) => range (l + 1)), Fl ll =
        (∑ j ∈ range (l + 1), s ^ j) ^ (r + 1) :=
      (Finset.prod_univ_sum (fun _ : Fin (r + 1) => range (l + 1))
        (fun _ j => s ^ j)).symm.trans (Fin.prod_const _ _)
    have eg : ∑ gg ∈ Fintype.piFinset (fun _ : Fin r => Ico 1 (G + 1)), Fg gg =
        (∑ j ∈ Ico 1 (G + 1), s ^ j) ^ r :=
      (Finset.prod_univ_sum (fun _ : Fin r => Ico 1 (G + 1))
        (fun _ j => s ^ j)).symm.trans (Fin.prod_const _ _)
    have hprod : (∑ kk ∈ Fintype.piFinset (fun _ : Fin (r + 1) => Ico 1 (k + 1)), Fk kk) *
        (∑ ll ∈ Fintype.piFinset (fun _ : Fin (r + 1) => range (l + 1)), Fl ll) *
        (∑ gg ∈ Fintype.piFinset (fun _ : Fin r => Ico 1 (G + 1)), Fg gg) =
        ∑ kk ∈ Fintype.piFinset (fun _ : Fin (r + 1) => Ico 1 (k + 1)),
          ∑ ll ∈ Fintype.piFinset (fun _ : Fin (r + 1) => range (l + 1)),
            ∑ gg ∈ Fintype.piFinset (fun _ : Fin r => Ico 1 (G + 1)), Fk kk * Fl ll * Fg gg := by
      rw [Finset.sum_mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun kk _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun ll _ => ?_
      rw [Finset.mul_sum]
    rw [← ek, ← el, ← eg, hprod, Finset.mul_sum]
    refine Finset.sum_congr rfl fun kk _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ll _ => ?_
    rw [Finset.mul_sum]
  -- Step C: the geometric bounds
  have hk' : (∑ j ∈ Ico 1 (k + 1), (1 / 2 : ℝ) ^ j) ^ (r + 1) ≤ 1 :=
    pow_le_one₀ (sum_nonneg fun _ _ => by positivity) (half_sum_le_one k)
  have hl' : (∑ j ∈ range (l + 1), s ^ j) ^ (r + 1) ≤ ((1 - s)⁻¹) ^ (r + 1) := by
    refine pow_le_pow_left₀ (sum_nonneg fun _ _ => pow_nonneg hs0.le _) ?_ _
    have := geom_Ico_le hs0.le hs1 0 (l + 1)
    rw [← range_eq_Ico, pow_zero] at this
    simpa [one_div] using this
  have hg' : (∑ j ∈ Ico 1 (G + 1), s ^ j) ^ r ≤ (s / (1 - s)) ^ r := by
    refine pow_le_pow_left₀ (sum_nonneg fun _ _ => pow_nonneg hs0.le _) ?_ _
    simpa using geom_Ico_le hs0.le hs1 1 (G + 1)
  calc _ ≤ ∑ kk ∈ Fintype.piFinset (fun _ : Fin (r + 1) => Ico 1 (k + 1)),
      ∑ ll ∈ Fintype.piFinset (fun _ : Fin (r + 1) => range (l + 1)),
        ∑ gg ∈ Fintype.piFinset (fun _ : Fin r => Ico 1 (G + 1)), c * (Fk kk * Fl ll * Fg gg) :=
        Finset.sum_le_sum fun kk hkk => Finset.sum_le_sum fun ll hll =>
          Finset.sum_le_sum fun gg hgg => hterm kk hkk ll hll gg hgg
    _ = _ := hfac
    _ ≤ c * (1 * ((1 - s)⁻¹) ^ (r + 1) * (s / (1 - s)) ^ r) := by
        refine mul_le_mul_of_nonneg_left ?_ hc0
        have h1s : 0 ≤ (1 - s)⁻¹ := inv_nonneg.2 (by linarith)
        have hss : 0 ≤ s / (1 - s) := div_nonneg hs0.le (by linarith)
        refine mul_le_mul (mul_le_mul hk' hl' (pow_nonneg (sum_nonneg fun _ _ =>
          pow_nonneg hs0.le _) _) (by norm_num)) hg' (pow_nonneg (sum_nonneg fun _ _ =>
          pow_nonneg hs0.le _) _) (by positivity)
    _ = _ := by rw [hc]; ring

/-- `Σ_{r<k} β^r ≤ 2^k (1+β)^k`. -/
theorem sum_pow_range_le {β : ℝ} (hβ : 0 ≤ β) (k : ℕ) :
    ∑ r ∈ range k, β ^ r ≤ 2 ^ k * (1 + β) ^ k := by
  have h1 : ∀ r ∈ range k, β ^ r ≤ (1 + β) ^ k := fun r hr =>
    (pow_le_pow_left₀ hβ (by linarith) r).trans
      (pow_le_pow_right₀ (by linarith) (le_of_lt (mem_range.1 hr)))
  calc ∑ r ∈ range k, β ^ r ≤ ∑ _r ∈ range k, (1 + β) ^ k := sum_le_sum h1
    _ = k * (1 + β) ^ k := by rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ 2 ^ k * (1 + β) ^ k := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast Nat.lt_two_pow_self.le

/-- **The skeleton count** (`readout.md:39`; derivation A §2.6, B §2.3).  For word prices
`P0, P1 ≤ A^{k'}X^{l'}` (degree `k' ≥ 1`) and link prices `≤ BY^g` (gap `g ≥ 1`), for every tilt
`s ∈ (0,1)`:
`skelSum ≤ (1−s)^{-1} (4A(1+β))^k (X/s)^l (Y/s)^G`, `β = Bs/(1−s)²`.  With `s = e^{−δ}` this is
`C_δ^k e^{δ(l+G)} X^l Y^G`: the arbitrarily small rate `δ` costs only a constant per degree. -/
theorem skelSum_le {A X B Y s : ℝ} (hA : 0 ≤ A) (hX : 0 ≤ X) (hB : 0 ≤ B) (hY : 0 ≤ Y)
    (hs0 : 0 < s) (hs1 : s < 1) (P0 : ℕ → ℕ → ℝ) (P1 : ℕ → ℕ → ℕ → ℝ)
    (hP0 : ∀ k' l', 1 ≤ k' → 0 ≤ P0 k' l' ∧ P0 k' l' ≤ A ^ k' * X ^ l')
    (hP1 : ∀ k' l' g, 1 ≤ k' → 1 ≤ g →
      0 ≤ P1 k' l' g ∧ P1 k' l' g ≤ A ^ k' * X ^ l' * (B * Y ^ g))
    (k l G : ℕ) :
    skelSum P0 P1 k l G ≤
      (1 - s)⁻¹ * (4 * A * (1 + B * s / (1 - s) ^ 2)) ^ k * (X / s) ^ l * (Y / s) ^ G := by
  set β := B * s / (1 - s) ^ 2 with hβ
  have h1s : 0 < 1 - s := by linarith
  have hβ0 : 0 ≤ β := by positivity
  have hXs : 0 ≤ X / s := div_nonneg hX hs0.le
  have hYs : 0 ≤ Y / s := div_nonneg hY hs0.le
  unfold skelSum
  calc _ ≤ ∑ r ∈ range k, (2 * A) ^ k * (X / s) ^ l * (Y / s) ^ G * B ^ r *
          ((1 - s)⁻¹) ^ (r + 1) * (s / (1 - s)) ^ r :=
        sum_le_sum fun r _ => skel_r_le hA hX hB hY hs0 hs1 P0 P1 hP0 hP1 k l G r
    _ = (2 * A) ^ k * (X / s) ^ l * (Y / s) ^ G * (1 - s)⁻¹ * ∑ r ∈ range k, β ^ r := by
        rw [Finset.mul_sum]
        refine sum_congr rfl fun r _ => ?_
        rw [hβ, div_eq_mul_inv (B * s), ← inv_pow, pow_succ]
        ring
    _ ≤ (2 * A) ^ k * (X / s) ^ l * (Y / s) ^ G * (1 - s)⁻¹ * (2 ^ k * (1 + β) ^ k) :=
        mul_le_mul_of_nonneg_left (sum_pow_range_le hβ0 k) (by positivity)
    _ = _ := by
        have h4 : (4 * A * (1 + β)) ^ k = 2 ^ k * (2 * A) ^ k * (1 + β) ^ k := by
          rw [show (4 : ℝ) * A * (1 + β) = 2 * (2 * A) * (1 + β) by ring, mul_pow, mul_pow]
        rw [h4]; ring


/-! ## 3. The implicit-interval term model and its local prices -/

/-- The data of one implicit term: `r` stretch words, degrees `kk`, continuations `ll`, gaps `gg`,
and one (W3) description per word (index `0` = terminal word `W₀`, `b.succ` = stretch word). -/
structure TermData (Desc : Type*) where
  r : ℕ
  kk : Fin (r + 1) → ℕ
  ll : Fin (r + 1) → ℕ
  gg : Fin r → ℕ
  τ : Fin (r + 1) → Desc

/-- **An implicit-interval term model** at one scheduled interval of length `m` and one class, at
fixed hidden data (`readout.md:29`; derivation A §2.1, table F1–F12; derivation B §2.2, table
F1–F11).  The term weight `termWt` below is **defined** as the product of these local factors; the
model records no other factor, which is the content of A6.1 ([SKETCH] relative to the frozen D6
term set, which is not yet written: derivation A §14, B §2.2). -/
structure ImplModel (Side Desc RA L : Type*) where
  /-- terminal side names, subintervals and offsets (`readout.md:39`) -/
  sides : Finset Side
  /-- the (W3) descriptions of a word of degree `k'` with `l'` continuations (W-L Lemma N) -/
  descs : ℕ → ℕ → Finset Desc
  /-- F4, terminal: formal coefficient times the sup norm of its (integrated) multiplier -/
  w0 : Side → ℕ → ℕ → Desc → ℂ
  /-- F5: the centred priority product of a `P` terminal -/
  pr : Side → ℕ → Desc → ℂ
  /-- F4, stretch `D` word -/
  w1 : Side → ℕ → ℕ → Desc → ℂ
  /-- slot multiplier of a stretch `D` word (the `U`-row at the successor slot, `d·1 − 1`) -/
  sl : Side → ℕ → ℕ → Desc → ℂ
  /-- F6: the static stopped link `(1−d)B_{ig}` factor `B_{ig}` at gap `g` -/
  lk : Side → ℕ → ℕ → Desc → ℕ → ℂ
  /-- F11: the name phase `1 + ξ_a` -/
  nm : Side → TermData Desc → ℂ
  /-- F9: the (A20) `Y` product over the declared sets of the interval -/
  yf : Side → TermData Desc → ℂ
  /-- the number of (A20) tags of the declared sets (a shared tag counted once per set) -/
  ntag : Side → TermData Desc → ℕ
  /-- F10: the (Z12) phase product of the interval -/
  zf : Side → TermData Desc → ℂ
  /-- the actual emitting labels `D_I` of the interval -/
  Dset : Side → TermData Desc → Finset L
  /-- the reads `R_I` requested by the interval -/
  Rset : Side → TermData Desc → Finset RA
  /-- the read charges `ℓ_a` -/
  chg : RA → ℕ

variable {Side Desc RA L : Type*}

/-- **The weight of one implicit term**: the literal product of the local factors. -/
def termWt (M : ImplModel Side Desc RA L) (s : Side) (t : TermData Desc) : ℂ :=
  M.nm s t * M.yf s t * M.zf s t * (M.pr s (t.kk 0) (t.τ 0) * M.w0 s (t.kk 0) (t.ll 0) (t.τ 0)) *
    ∏ b : Fin t.r, (M.sl s (t.kk b.succ) (t.ll b.succ) (t.τ b.succ) *
      M.w1 s (t.kk b.succ) (t.ll b.succ) (t.τ b.succ) *
      M.lk s (t.kk b.succ) (t.ll b.succ) (t.τ b.succ) (t.gg b))

/-- **The total variation of shape `(k,l,G)`**: the sum of the moduli of all implicit terms of
that shape over side names, skeletons and description tuples (the triangle inequality gives the
`ℓ¹` norm of the coefficient sum from this). -/
def tvImpl (M : ImplModel Side Desc RA L) (k l G : ℕ) : ℝ :=
  ∑ s ∈ M.sides, ∑ r ∈ range k, ∑ kk ∈ Fintype.piFinset (fun _ : Fin (r + 1) => Ico 1 (k + 1)),
    ∑ ll ∈ Fintype.piFinset (fun _ : Fin (r + 1) => range (l + 1)),
      ∑ gg ∈ Fintype.piFinset (fun _ : Fin r => Ico 1 (G + 1)),
        if ∑ a, kk a = k ∧ ∑ a, ll a = l ∧ ∑ b, gg b = G then
          ∑ τ ∈ Fintype.piFinset (fun a : Fin (r + 1) => M.descs (kk a) (ll a)),
            ‖termWt M s ⟨r, kk, ll, gg, τ⟩‖
        else 0

/-- **The local prices**: one field per named step of the informal argument (constants first:
`d θ C_W η C_pr C_U ε₁ ε_A C_tag ε_Z C_z C_side p`, then the interval length `m`). -/
structure LocalPrices (M : ImplModel Side Desc RA L) (d : ℕ)
    (θ CW η Cpr CU ε₁ εA Ctag εZ Cz Cside : ℝ) (p m : ℕ) : Prop where
  /-- **(W3)** for the terminal word (`words.md`; W-L Lemma N; derivation A F4): summed over the
  descriptions, `Σ |κ|·‖f‖ ≤ C_η^{1+k} e^{ηl} θ^l`, with the (W8) runs integrated (FIX-3). -/
  w3_term : ∀ s ∈ M.sides, ∀ k' l', 1 ≤ k' →
    ∑ δ ∈ M.descs k' l', ‖M.w0 s k' l' δ‖ ≤ CW ^ (1 + k') * Real.exp (η * l') * θ ^ l'
  /-- **(W3)** for a stretch `D` word. -/
  w3_str : ∀ s ∈ M.sides, ∀ k' l', 1 ≤ k' →
    ∑ δ ∈ M.descs k' l', ‖M.w1 s k' l' δ‖ ≤ CW ^ (1 + k') * Real.exp (η * l') * θ ^ l'
  /-- **F5, the priority product** (pivots §4, ties §3; derivation A F5): `≤ C_pr^{k₀}`. -/
  prio : ∀ s ∈ M.sides, ∀ k' δ, ‖M.pr s k' δ‖ ≤ Cpr ^ k'
  /-- **The slot multiplier** of a stretch `D` word (derivation B F5): `|d·1 − 1| = d − 1`. -/
  slot : ∀ s ∈ M.sides, ∀ k' l' δ, ‖M.sl s k' l' δ‖ ≤ (d : ℝ) - 1
  /-- **F6, the static link** (`combination.md:47`, "A wholly static link has the stronger estimate
  `C_ε d^{-g}e^{εg}`"; (K5) for every `α < 1`, probe round 1): `|B_{ig}| ≤ C_U d^{-g} e^{ε₁g}`. -/
  link : ∀ s ∈ M.sides, ∀ k' l' δ g, 1 ≤ g →
    ‖M.lk s k' l' δ g‖ ≤ CU * ((d : ℝ) ^ g)⁻¹ * Real.exp (ε₁ * g)
  /-- **F11, the name phase** (`readout.md:39`, "modulus at most two"). -/
  name : ∀ s ∈ M.sides, ∀ t, ‖M.nm s t‖ ≤ 2
  /-- **F9, (A20)** (A20-fin, `SCAnA20`: `|Y| = e^{ε_A}` per tag). -/
  a20 : ∀ s ∈ M.sides, ∀ t, ‖M.yf s t‖ ≤ Real.exp (εA * M.ntag s t)
  /-- **The tag count** (cover §§2–3, "counting each union only once"; derivation A §2.3:
  `≤ C_tag m`, `C_tag = 3(d+2)d^{D₀+1}`). -/
  tags : ∀ s ∈ M.sides, ∀ t, (M.ntag s t : ℝ) ≤ Ctag * m
  /-- **F10, (Z12)** (`SC.Z12.z12_bound`): `|Π| ≤ exp(ε_Z|D| + C_z Σ_{a∈R} ℓ_a)`. -/
  z12 : ∀ s ∈ M.sides, ∀ t, ‖M.zf s t‖ ≤
    Real.exp (εZ * (M.Dset s t).card + Cz * ∑ a ∈ M.Rset s t, (M.chg a : ℝ))
  /-- **The emitting labels** (`shortening.md:3`, "one entry per ordinary role"): `|D_I| ≤ 2`. -/
  emit : ∀ s ∈ M.sides, ∀ t, (M.Dset s t).card ≤ 2
  /-- **Side names** (`readout.md:39`, "polynomial factors in the corresponding spans"; R-AC11
  "at most `Cm³`"): `#sides ≤ C_side (1+m)^p`. -/
  side : (M.sides.card : ℝ) ≤ Cside * (1 + m) ^ p

/-- **The (Z12) read-charge condition** (`GAPS.md` 2026-12-23, "(Z12) consumer obligations",
bullet 2: "the (R18) shape `C_ε^k` needs `Σ_{a∈R} ℓ_a ≤ c·k`"): the reads of a term have total
charge at most `c` times its degree. -/
def ReadCharge (M : ImplModel Side Desc RA L) (c : ℝ) : Prop :=
  ∀ s ∈ M.sides, ∀ t : TermData Desc, (∀ a, 1 ≤ t.kk a) →
    ∑ a ∈ M.Rset s t, (M.chg a : ℝ) ≤ c * ((∑ i, t.kk i : ℕ) : ℝ)

/-- An implicit interval requests no read (`packets.md:85, 98`; derivations A §2.2, B §2.5):
then the read-charge condition holds with `c = 0`. -/
theorem readCharge_of_noRead (M : ImplModel Side Desc RA L)
    (h : ∀ s ∈ M.sides, ∀ t, M.Rset s t = ∅) : ReadCharge M 0 := by
  intro s hs t _
  rw [h s hs t, sum_empty, zero_mul]

/-- `(1+m)^p ≤ t^{-p} e^{pt} e^{ptm}` for `t > 0` (the polynomial side-name factor). -/
theorem poly_le_exp {tp : ℝ} (htp : 0 < tp) (p m : ℕ) :
    ((1 : ℝ) + m) ^ p ≤ (tp⁻¹) ^ p * Real.exp (p * tp) * Real.exp (p * tp * m) := by
  have h1 : (1 : ℝ) + m ≤ tp⁻¹ * Real.exp (tp * (1 + m)) := by
    have := Real.add_one_le_exp (tp * (1 + m))
    rw [le_inv_mul_iff₀ htp]
    nlinarith [Real.exp_pos (tp * (1 + m))]
  calc ((1 : ℝ) + m) ^ p ≤ (tp⁻¹ * Real.exp (tp * (1 + m))) ^ p :=
        pow_le_pow_left₀ (by positivity) h1 p
    _ = _ := by
        rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
        congr 2; ring

/-- The explicit (R18) constant (depends only on constants; constants before inputs). -/
def r18Const (d : ℕ) (CW Cpr CU εZ Cz c Cside : ℝ) (p : ℕ) (tp δ : ℝ) : ℝ :=
  max 1 (Cside * (tp⁻¹) ^ p * Real.exp (p * tp) * 2 * Real.exp (2 * εZ) *
      (1 - Real.exp (-δ))⁻¹) *
    (4 * (Cpr * CW ^ 2) * (1 + ((d : ℝ) - 1) * CU * Real.exp (-δ) / (1 - Real.exp (-δ)) ^ 2) *
      Real.exp (Cz * c))


/-! ## 4. Assembly of (R18) -/

/-- **One skeleton**: the literal product factorizes over the words (`tv_piProd`), and each factor
is replaced by its named price.  Output: `G₀ · P0(k₀,l₀) · Π_b P1(k_b,l_b,g_b)`, with
`G₀ = 2·e^{ε_A C_tag m}·e^{2ε_Z + C_z c k}` (name, (A20), (Z12) with the read-charge condition). -/
theorem skel_tv_le (M : ImplModel Side Desc RA L) {d : ℕ} (hd : 1 ≤ d)
    {θ CW η Cpr CU ε₁ εA Ctag εZ Cz Cside c : ℝ} {p m : ℕ}
    (hθ : 0 ≤ θ) (hCW : 0 ≤ CW) (hCpr : 0 ≤ Cpr) (hCU : 0 ≤ CU) (hεA : 0 ≤ εA)
    (hεZ : 0 ≤ εZ) (hCz : 0 ≤ Cz)
    (hM : LocalPrices M d θ CW η Cpr CU ε₁ εA Ctag εZ Cz Cside p m) (hR : ReadCharge M c)
    {s : Side} (hs : s ∈ M.sides) {k r : ℕ} (kk ll : Fin (r + 1) → ℕ) (gg : Fin r → ℕ)
    (hkk1 : ∀ a, 1 ≤ kk a) (hgg1 : ∀ b, 1 ≤ gg b) (hk : ∑ a, kk a = k) :
    ∑ τ ∈ Fintype.piFinset (fun a : Fin (r + 1) => M.descs (kk a) (ll a)),
        ‖termWt M s ⟨r, kk, ll, gg, τ⟩‖ ≤
      (2 * Real.exp (εA * (Ctag * m)) * Real.exp (2 * εZ + Cz * (c * k))) *
        (Cpr ^ kk 0 * (CW ^ (1 + kk 0) * Real.exp (η * ll 0) * θ ^ ll 0) *
          ∏ b : Fin r, ((((d : ℝ) - 1) * (CU * ((d : ℝ) ^ gg b)⁻¹ * Real.exp (ε₁ * gg b))) *
            (CW ^ (1 + kk b.succ) * Real.exp (η * ll b.succ) * θ ^ ll b.succ))) := by
  set G0 := 2 * Real.exp (εA * (Ctag * m)) * Real.exp (2 * εZ + Cz * (c * k)) with hG0
  set LB : ℕ → ℝ := fun g => CU * ((d : ℝ) ^ g)⁻¹ * Real.exp (ε₁ * g) with hLB
  set W3f : ℕ → ℕ → ℝ := fun k' l' => CW ^ (1 + k') * Real.exp (η * l') * θ ^ l' with hW3f
  set φ : Fin (r + 1) → Desc → ℝ := fun a δ =>
    if a = 0 then ‖M.w0 s (kk a) (ll a) δ‖ else ‖M.w1 s (kk a) (ll a) δ‖ with hφ
  have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hLB0 : ∀ g, 0 ≤ LB g := fun g => by simp only [hLB]; positivity
  set U := G0 * Cpr ^ kk 0 * ∏ b : Fin r, (((d : ℝ) - 1) * LB (gg b)) with hU
  have hU0 : 0 ≤ U := by
    have : 0 ≤ ∏ b : Fin r, (((d : ℝ) - 1) * LB (gg b)) :=
      prod_nonneg fun b _ => mul_nonneg hd1 (hLB0 _)
    positivity
  have hterm : ∀ τ : Fin (r + 1) → Desc,
      ‖termWt M s ⟨r, kk, ll, gg, τ⟩‖ ≤ U * ∏ a, φ a (τ a) := by
    intro τ
    have hφprod : ∏ a, φ a (τ a) = ‖M.w0 s (kk 0) (ll 0) (τ 0)‖ *
        ∏ b : Fin r, ‖M.w1 s (kk b.succ) (ll b.succ) (τ b.succ)‖ := by
      rw [Fin.prod_univ_succ]
      simp only [hφ, if_pos rfl, Fin.succ_ne_zero, if_false]
    rw [hφprod]
    simp only [termWt]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_prod]
    have h_nm := hM.name s hs ⟨r, kk, ll, gg, τ⟩
    have h_yf : ‖M.yf s ⟨r, kk, ll, gg, τ⟩‖ ≤ Real.exp (εA * (Ctag * m)) :=
      (hM.a20 s hs _).trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hM.tags s hs _) hεA))
    have h_zf : ‖M.zf s ⟨r, kk, ll, gg, τ⟩‖ ≤ Real.exp (2 * εZ + Cz * (c * k)) := by
      refine (hM.z12 s hs _).trans (Real.exp_le_exp.2 ?_)
      have hD : ((M.Dset s ⟨r, kk, ll, gg, τ⟩).card : ℝ) ≤ 2 := by exact_mod_cast hM.emit s hs _
      have hRc := hR s hs ⟨r, kk, ll, gg, τ⟩ hkk1
      simp only at hRc
      rw [hk] at hRc
      nlinarith [mul_le_mul_of_nonneg_left hD hεZ, mul_le_mul_of_nonneg_left hRc hCz]
    have h_pr := hM.prio s hs (kk 0) (τ 0)
    have h_str : ∏ b : Fin r, ‖M.sl s (kk b.succ) (ll b.succ) (τ b.succ) *
          M.w1 s (kk b.succ) (ll b.succ) (τ b.succ) *
          M.lk s (kk b.succ) (ll b.succ) (τ b.succ) (gg b)‖ ≤
        (∏ b : Fin r, (((d : ℝ) - 1) * LB (gg b))) *
          ∏ b : Fin r, ‖M.w1 s (kk b.succ) (ll b.succ) (τ b.succ)‖ := by
      rw [← prod_mul_distrib]
      refine prod_le_prod₀ (fun b _ => norm_nonneg _) fun b _ => ?_
      rw [norm_mul, norm_mul]
      have h1 := hM.slot s hs (kk b.succ) (ll b.succ) (τ b.succ)
      have h2 := hM.link s hs (kk b.succ) (ll b.succ) (τ b.succ) (gg b) (hgg1 b)
      have h3 : ‖M.sl s (kk b.succ) (ll b.succ) (τ b.succ)‖ *
          ‖M.w1 s (kk b.succ) (ll b.succ) (τ b.succ)‖ *
          ‖M.lk s (kk b.succ) (ll b.succ) (τ b.succ) (gg b)‖ ≤
          ((d : ℝ) - 1) * ‖M.w1 s (kk b.succ) (ll b.succ) (τ b.succ)‖ * LB (gg b) := by
        gcongr
      calc _ ≤ _ := h3
        _ = _ := by ring
    have hstr0 : 0 ≤ ∏ b : Fin r, ‖M.sl s (kk b.succ) (ll b.succ) (τ b.succ) *
          M.w1 s (kk b.succ) (ll b.succ) (τ b.succ) *
          M.lk s (kk b.succ) (ll b.succ) (τ b.succ) (gg b)‖ :=
      prod_nonneg fun _ _ => norm_nonneg _
    calc ‖M.nm s ⟨r, kk, ll, gg, τ⟩‖ * ‖M.yf s ⟨r, kk, ll, gg, τ⟩‖ * ‖M.zf s ⟨r, kk, ll, gg, τ⟩‖ *
          (‖M.pr s (kk 0) (τ 0)‖ * ‖M.w0 s (kk 0) (ll 0) (τ 0)‖) *
          ∏ b : Fin r, ‖M.sl s (kk b.succ) (ll b.succ) (τ b.succ) *
            M.w1 s (kk b.succ) (ll b.succ) (τ b.succ) *
            M.lk s (kk b.succ) (ll b.succ) (τ b.succ) (gg b)‖
        ≤ 2 * Real.exp (εA * (Ctag * m)) * Real.exp (2 * εZ + Cz * (c * k)) *
          (Cpr ^ kk 0 * ‖M.w0 s (kk 0) (ll 0) (τ 0)‖) *
          ((∏ b : Fin r, (((d : ℝ) - 1) * LB (gg b))) *
            ∏ b : Fin r, ‖M.w1 s (kk b.succ) (ll b.succ) (τ b.succ)‖) := by
          gcongr
      _ = _ := by rw [hU, hG0]; ring
  -- the (W3) sums
  have hφ0 : ∀ a δ, 0 ≤ φ a δ := fun a δ => by simp only [hφ]; split_ifs <;> exact norm_nonneg _
  have hsumφ : ∏ a, ∑ δ ∈ M.descs (kk a) (ll a), φ a δ ≤
      W3f (kk 0) (ll 0) * ∏ b : Fin r, W3f (kk b.succ) (ll b.succ) := by
    rw [Fin.prod_univ_succ]
    have e0 : ∑ δ ∈ M.descs (kk 0) (ll 0), φ 0 δ = ∑ δ ∈ M.descs (kk 0) (ll 0),
        ‖M.w0 s (kk 0) (ll 0) δ‖ := sum_congr rfl fun δ _ => by simp only [hφ, if_pos rfl]
    have e1 : ∀ b : Fin r, ∑ δ ∈ M.descs (kk b.succ) (ll b.succ), φ b.succ δ =
        ∑ δ ∈ M.descs (kk b.succ) (ll b.succ), ‖M.w1 s (kk b.succ) (ll b.succ) δ‖ := fun b =>
      sum_congr rfl fun δ _ => by simp only [hφ, Fin.succ_ne_zero, if_false]
    rw [e0]
    simp_rw [e1]
    refine mul_le_mul (hM.w3_term s hs _ _ (hkk1 0)) ?_
      (prod_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) (by simp only [hW3f]; positivity)
    exact prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _)
      fun b _ => hM.w3_str s hs _ _ (hkk1 _)
  calc ∑ τ ∈ Fintype.piFinset (fun a : Fin (r + 1) => M.descs (kk a) (ll a)),
        ‖termWt M s ⟨r, kk, ll, gg, τ⟩‖
      ≤ ∑ τ ∈ Fintype.piFinset (fun a : Fin (r + 1) => M.descs (kk a) (ll a)),
          U * ∏ a, φ a (τ a) := sum_le_sum fun τ _ => hterm τ
    _ = U * ∏ a, ∑ δ ∈ M.descs (kk a) (ll a), φ a δ := by
        rw [← Finset.mul_sum, Finset.prod_univ_sum]
    _ ≤ U * (W3f (kk 0) (ll 0) * ∏ b : Fin r, W3f (kk b.succ) (ll b.succ)) :=
        mul_le_mul_of_nonneg_left hsumφ hU0
    _ = _ := by
        conv_rhs => rw [prod_mul_distrib]
        rw [hU]
        simp only [hW3f, hLB]
        ring


/-- The final arithmetic of (R18), over plain real variables. -/
theorem r18_arith {TV card G0 sk s K1 Xs Ys θ dG Cside tp εA Ctag εZ Cz c ε : ℝ} {p m k l G : ℕ}
    (hk : 1 ≤ k) (hs0 : 0 < s) (hs1 : s < 1) (hK1 : 0 ≤ K1) (hXs : 0 ≤ Xs) (hYs : 0 ≤ Ys)
    (hθ : 0 ≤ θ) (hdG : 0 ≤ dG) (hCside : 0 ≤ Cside) (htp : 0 < tp) (hsk : 0 ≤ sk)
    (h1 : TV ≤ card * (G0 * sk)) (hsk' : sk ≤ (1 - s)⁻¹ * K1 ^ k * Xs ^ l * Ys ^ G)
    (hcard : card ≤ Cside * ((tp⁻¹) ^ p * Real.exp (p * tp) * Real.exp (p * tp * m)))
    (hG0 : G0 = 2 * Real.exp (εA * (Ctag * m)) * Real.exp (2 * εZ) * Real.exp (Cz * c) ^ k)
    (hXl : Xs ^ l ≤ θ ^ l * Real.exp (ε * l)) (hYG : Ys ^ G ≤ Real.exp (ε * G) * dG)
    (hm : Real.exp (p * tp * m) * Real.exp (εA * (Ctag * m)) ≤ Real.exp (ε * m)) :
    TV ≤ (max 1 (Cside * (tp⁻¹) ^ p * Real.exp (p * tp) * 2 * Real.exp (2 * εZ) * (1 - s)⁻¹) *
        (K1 * Real.exp (Cz * c))) ^ k * Real.exp (ε * ((m : ℝ) + l + G)) * θ ^ l * dG := by
  have h1s : 0 < 1 - s := by linarith
  set K0' := Cside * (tp⁻¹) ^ p * Real.exp (p * tp) * 2 * Real.exp (2 * εZ) * (1 - s)⁻¹ with hK0'
  have hK0'0 : 0 ≤ K0' := by positivity
  have hG00 : 0 ≤ G0 := by rw [hG0]; positivity
  calc TV ≤ card * (G0 * sk) := h1
    _ ≤ (Cside * ((tp⁻¹) ^ p * Real.exp (p * tp) * Real.exp (p * tp * m))) *
          (G0 * ((1 - s)⁻¹ * K1 ^ k * Xs ^ l * Ys ^ G)) :=
        mul_le_mul hcard (mul_le_mul_of_nonneg_left hsk' hG00) (mul_nonneg hG00 hsk)
          (by positivity)
    _ = K0' * (K1 * Real.exp (Cz * c)) ^ k *
          (Real.exp (p * tp * m) * Real.exp (εA * (Ctag * m))) * Xs ^ l * Ys ^ G := by
        rw [hG0, hK0', mul_pow]; ring
    _ ≤ K0' * (K1 * Real.exp (Cz * c)) ^ k * Real.exp (ε * m) *
          (θ ^ l * Real.exp (ε * l)) * (Real.exp (ε * G) * dG) := by
        have hA0 : 0 ≤ K0' * (K1 * Real.exp (Cz * c)) ^ k := by positivity
        refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hm hA0) hXl (by positivity)
          (by positivity)) hYG (by positivity) (by positivity)
    _ ≤ (max 1 K0') ^ k * (K1 * Real.exp (Cz * c)) ^ k * Real.exp (ε * m) *
          (θ ^ l * Real.exp (ε * l)) * (Real.exp (ε * G) * dG) := by
        have hK : K0' ≤ (max 1 K0') ^ k :=
          calc K0' ≤ max 1 K0' := le_max_right _ _
            _ = (max 1 K0') ^ 1 := (pow_one _).symm
            _ ≤ (max 1 K0') ^ k := pow_le_pow_right₀ (le_max_left _ _) hk
        have : 0 ≤ (K1 * Real.exp (Cz * c)) ^ k * Real.exp (ε * m) *
            (θ ^ l * Real.exp (ε * l)) * (Real.exp (ε * G) * dG) := by positivity
        nlinarith
    _ = _ := by
        rw [mul_pow (max 1 K0'), show ε * ((m : ℝ) + l + G) = ε * m + ε * l + ε * G by ring,
          Real.exp_add, Real.exp_add]
        ring

/-- **(R18) from the local prices** (`readout.md:33–39`; derivation A §2.6, B §2.3), at the
coefficient level (on the `t₀`-circle multiply by `t₀^k`).  Constants first; then the loss
inequalities (derivation A FIX-2, B R-A6-6): the (W3) loss `η`, the static-link loss `ε₁`, and the
`m`-rates of (A20) and of the side-name polynomial, each plus the counting tilt `δ`, are at most
the (R18) loss `ε`; then any model with the named local prices and the read-charge condition. -/
theorem r18_of_local (M : ImplModel Side Desc RA L) {d : ℕ} (hd : 1 ≤ d)
    {θ CW η Cpr CU ε₁ εA Ctag εZ Cz Cside c tp δ ε : ℝ} {p m : ℕ}
    (hθ : 0 ≤ θ) (hCW : 1 ≤ CW) (hCpr : 1 ≤ Cpr) (hCU : 0 ≤ CU) (hεA : 0 ≤ εA)
    (hεZ : 0 ≤ εZ) (hCz : 0 ≤ Cz) (hCside : 0 ≤ Cside) (htp : 0 < tp) (hδ : 0 < δ)
    (hloss_l : η + δ ≤ ε) (hloss_G : ε₁ + δ ≤ ε) (hloss_m : εA * Ctag + p * tp ≤ ε)
    (hM : LocalPrices M d θ CW η Cpr CU ε₁ εA Ctag εZ Cz Cside p m) (hR : ReadCharge M c)
    (k l G : ℕ) :
    tvImpl M k l G ≤ r18Const d CW Cpr CU εZ Cz c Cside p tp δ ^ k *
      Real.exp (ε * ((m : ℝ) + l + G)) * θ ^ l * ((d : ℝ) ^ G)⁻¹ := by
  have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hs0 : 0 < Real.exp (-δ) := Real.exp_pos _
  have hs1 : Real.exp (-δ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1s : 0 < 1 - Real.exp (-δ) := by linarith
  rcases Nat.eq_zero_or_pos k with hk0 | hk1
  · subst hk0
    have : tvImpl M 0 l G = 0 := by simp [tvImpl]
    rw [this]
    have : 0 ≤ r18Const d CW Cpr CU εZ Cz c Cside p tp δ := by
      unfold r18Const
      have : 0 ≤ ((d : ℝ) - 1) * CU * Real.exp (-δ) / (1 - Real.exp (-δ)) ^ 2 := by positivity
      exact mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (by positivity)
    positivity
  -- the word and link prices
  have hCWpow : ∀ k', 1 ≤ k' → CW ^ (1 + k') ≤ (CW ^ 2) ^ k' := fun k' hk' => by
    rw [← pow_mul]; exact pow_le_pow_right₀ hCW (by omega)
  have hexpX : ∀ l' : ℕ, Real.exp (η * l') * θ ^ l' = (θ * Real.exp η) ^ l' := fun l' => by
    rw [mul_pow, ← Real.exp_nat_mul, mul_comm (l' : ℝ) η, mul_comm]
  have hP0 : ∀ k' l' : ℕ, 1 ≤ k' →
      0 ≤ Cpr ^ k' * (CW ^ (1 + k') * Real.exp (η * l') * θ ^ l') ∧
      Cpr ^ k' * (CW ^ (1 + k') * Real.exp (η * l') * θ ^ l') ≤
        (Cpr * CW ^ 2) ^ k' * (θ * Real.exp η) ^ l' := by
    intro k' l' hk'
    refine ⟨by positivity, ?_⟩
    rw [mul_assoc (CW ^ (1 + k')), hexpX, mul_pow Cpr, ← mul_assoc]
    have := hCWpow k' hk'
    gcongr
  have hP1 : ∀ k' l' g : ℕ, 1 ≤ k' → 1 ≤ g →
      0 ≤ (((d : ℝ) - 1) * (CU * ((d : ℝ) ^ g)⁻¹ * Real.exp (ε₁ * g))) *
        (CW ^ (1 + k') * Real.exp (η * l') * θ ^ l') ∧
      (((d : ℝ) - 1) * (CU * ((d : ℝ) ^ g)⁻¹ * Real.exp (ε₁ * g))) *
        (CW ^ (1 + k') * Real.exp (η * l') * θ ^ l') ≤
        (Cpr * CW ^ 2) ^ k' * (θ * Real.exp η) ^ l' *
          ((((d : ℝ) - 1) * CU) * (Real.exp ε₁ / d) ^ g) := by
    intro k' l' g hk' _
    refine ⟨by positivity, ?_⟩
    have hYg : (Real.exp ε₁ / d) ^ g = ((d : ℝ) ^ g)⁻¹ * Real.exp (ε₁ * g) := by
      rw [div_pow, ← Real.exp_nat_mul, mul_comm (g : ℝ) ε₁, div_eq_inv_mul]
    rw [mul_assoc (CW ^ (1 + k')), hexpX, hYg, mul_pow Cpr]
    have h1 : CW ^ (1 + k') ≤ Cpr ^ k' * (CW ^ 2) ^ k' := by
      calc CW ^ (1 + k') ≤ (CW ^ 2) ^ k' := hCWpow k' hk'
        _ = 1 * (CW ^ 2) ^ k' := (one_mul _).symm
        _ ≤ Cpr ^ k' * (CW ^ 2) ^ k' :=
            mul_le_mul_of_nonneg_right (one_le_pow₀ hCpr) (by positivity)
    have h2 : 0 ≤ ((d : ℝ) - 1) * (CU * ((d : ℝ) ^ g)⁻¹ * Real.exp (ε₁ * g)) := by positivity
    have h3 : 0 ≤ (θ * Real.exp η) ^ l' := by positivity
    calc ((d : ℝ) - 1) * (CU * ((d : ℝ) ^ g)⁻¹ * Real.exp (ε₁ * g)) *
          (CW ^ (1 + k') * (θ * Real.exp η) ^ l')
        ≤ ((d : ℝ) - 1) * (CU * ((d : ℝ) ^ g)⁻¹ * Real.exp (ε₁ * g)) *
            (Cpr ^ k' * (CW ^ 2) ^ k' * (θ * Real.exp η) ^ l') :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 h3) h2
      _ = _ := by ring
  -- Step 1: the term sum is below the skeleton sum
  have hstep1 : tvImpl M k l G ≤ ∑ _s ∈ M.sides,
      (2 * Real.exp (εA * (Ctag * m)) * Real.exp (2 * εZ + Cz * (c * k))) *
        skelSum (fun k' l' => Cpr ^ k' * (CW ^ (1 + k') * Real.exp (η * l') * θ ^ l'))
          (fun k' l' g => (((d : ℝ) - 1) * (CU * ((d : ℝ) ^ g)⁻¹ * Real.exp (ε₁ * g))) *
            (CW ^ (1 + k') * Real.exp (η * l') * θ ^ l')) k l G := by
    unfold tvImpl skelSum
    refine sum_le_sum fun s hs => ?_
    rw [mul_sum]; refine sum_le_sum fun r _ => ?_
    rw [mul_sum]; refine sum_le_sum fun kk hkk => ?_
    rw [mul_sum]; refine sum_le_sum fun ll _ => ?_
    rw [mul_sum]; refine sum_le_sum fun gg hgg => ?_
    have hkk1 : ∀ a, 1 ≤ kk a := fun a => (mem_Ico.1 (Fintype.mem_piFinset.1 hkk a)).1
    have hgg1 : ∀ b, 1 ≤ gg b := fun b => (mem_Ico.1 (Fintype.mem_piFinset.1 hgg b)).1
    split_ifs with hcond
    · exact skel_tv_le M hd hθ (by linarith) (by linarith) hCU hεA hεZ hCz hM hR hs kk ll gg
        hkk1 hgg1 hcond.1
    · rw [mul_zero]
  -- Step 2: the skeleton count
  have hstep2 := skelSum_le (A := Cpr * CW ^ 2) (X := θ * Real.exp η) (B := ((d : ℝ) - 1) * CU)
    (Y := Real.exp ε₁ / d) (by positivity) (by positivity) (by positivity) (by positivity)
    hs0 hs1 _ _ hP0 hP1 k l G
  have hsk0 : 0 ≤ skelSum (fun k' l' => Cpr ^ k' * (CW ^ (1 + k') * Real.exp (η * l') * θ ^ l'))
      (fun k' l' g => (((d : ℝ) - 1) * (CU * ((d : ℝ) ^ g)⁻¹ * Real.exp (ε₁ * g))) *
        (CW ^ (1 + k') * Real.exp (η * l') * θ ^ l')) k l G := by
    unfold skelSum
    refine sum_nonneg fun r _ => sum_nonneg fun kk hkk => sum_nonneg fun ll _ =>
      sum_nonneg fun gg hgg => ?_
    split_ifs
    · positivity
    · exact le_rfl
  -- Step 3: arithmetic
  have hXl : (θ * Real.exp η / Real.exp (-δ)) ^ l ≤ θ ^ l * Real.exp (ε * l) := by
    rw [mul_div_assoc, ← Real.exp_sub, sub_neg_eq_add, mul_pow, ← Real.exp_nat_mul]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    nlinarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
  have hYG : (Real.exp ε₁ / d / Real.exp (-δ)) ^ G ≤ Real.exp (ε * G) * ((d : ℝ) ^ G)⁻¹ := by
    rw [div_right_comm, ← Real.exp_sub, sub_neg_eq_add, div_pow, ← Real.exp_nat_mul,
      div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (by positivity)
    nlinarith [(Nat.cast_nonneg G : (0 : ℝ) ≤ G)]
  have hcard : (M.sides.card : ℝ) ≤
      Cside * ((tp⁻¹) ^ p * Real.exp (p * tp) * Real.exp (p * tp * m)) :=
    hM.side.trans (mul_le_mul_of_nonneg_left (poly_le_exp htp p m) hCside)
  have hm' : Real.exp (p * tp * m) * Real.exp (εA * (Ctag * m)) ≤ Real.exp (ε * m) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hG0eq : 2 * Real.exp (εA * (Ctag * m)) * Real.exp (2 * εZ + Cz * (c * k)) =
      2 * Real.exp (εA * (Ctag * m)) * Real.exp (2 * εZ) * Real.exp (Cz * c) ^ k := by
    rw [Real.exp_add, ← Real.exp_nat_mul, show (k : ℝ) * (Cz * c) = Cz * (c * k) by ring]
    ring
  rw [sum_const, nsmul_eq_mul] at hstep1
  have hfin := r18_arith (θ := θ) hk1 hs0 hs1 (by positivity) (by positivity) (by positivity) hθ
    (by positivity) hCside htp hsk0 hstep1 hstep2 hcard hG0eq hXl hYG hm'
  refine hfin.trans (le_of_eq ?_)
  unfold r18Const
  ring


theorem r18Const_nonneg {d : ℕ} (hd : 1 ≤ d) {CW Cpr CU εZ Cz c Cside tp δ : ℝ} {p : ℕ}
    (hCpr : 0 ≤ Cpr) (hCU : 0 ≤ CU) (hδ : 0 < δ) :
    0 ≤ r18Const d CW Cpr CU εZ Cz c Cside p tp δ := by
  have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have h1s : 0 < 1 - Real.exp (-δ) := by
    have := Real.exp_lt_one_iff.mpr (by linarith : -δ < 0); linarith
  unfold r18Const
  have : 0 ≤ ((d : ℝ) - 1) * CU * Real.exp (-δ) / (1 - Real.exp (-δ)) ^ 2 := by positivity
  exact mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (by positivity)

/-! ## 5. (Z12): the root phase product, `R_I = ∅`, and the counterexample without `Σℓ ≤ ck` -/

open CritFPTAS.SC.Z12 in
/-- **The `z12` field from the root node** (`SC.Z12.z12_bound`, `shortening.md:145–159`): if the
(Z12) factor of every term is the root phase product at the term's emitting labels and reads (at any
trial outcome), the field holds with `C_z = z12Ceps ε_Z C`. -/
theorem z12_field_of_phaseProd {A' L' : Type*} [Fintype A'] [DecidableEq A'] [DecidableEq L']
    {εZ C : ℝ} (hεZ : 0 < εZ) (hC : 0 ≤ C) (J : A' → Finset L') (ℓ : A' → ℕ)
    (hℓ : ∀ a, 1 ≤ ℓ a) (hJ : ∀ a, ((J a).card : ℝ) ≤ Real.exp (C * ℓ a))
    (hcount : ∀ (j : L') (l : ℕ), ((univ.filter fun a => j ∈ J a ∧ ℓ a = l).card : ℝ) ≤
      Real.exp (C * l))
    (u : A' → L' → ℂ) (hu : ∀ a j, ‖u a j‖ ≤ 1) (M : ImplModel Side Desc A' L')
    (hchg : M.chg = ℓ) (ω : Side → TermData Desc → Omega (z12B εZ C) J ℓ)
    (hzf : ∀ s t, M.zf s t = phaseProd (z12B εZ C) J ℓ u (M.Dset s t) (M.Rset s t) (ω s t)) :
    ∀ s ∈ M.sides, ∀ t, ‖M.zf s t‖ ≤
      Real.exp (εZ * (M.Dset s t).card + z12Ceps εZ C * ∑ a ∈ M.Rset s t, (M.chg a : ℝ)) := by
  intro s _ t
  rw [hzf, hchg]
  exact z12_bound hεZ hC J ℓ hℓ hJ hcount u hu _ _ _

open CritFPTAS.SC.Z12 in
/-- **The emissions factor over disjoint label sets** (derivation A §2.2, B §2.5): the global
emission product over the labels of all intervals is the product of the per-interval ones, so the
per-interval factor `emitProd(D_I)` is a literal factor of the global (Z12) phase product. -/
theorem emitProd_union {A' L' : Type*} [Fintype A'] [DecidableEq A'] [DecidableEq L'] (B : ℝ)
    (J : A' → Finset L') (ℓ : A' → ℕ) (u : A' → L' → ℂ) {D₁ D₂ : Finset L'}
    (h : Disjoint D₁ D₂) (ω : Omega B J ℓ) :
    emitProd B J ℓ u (D₁ ∪ D₂) ω = emitProd B J ℓ u D₁ ω * emitProd B J ℓ u D₂ ω := by
  unfold emitProd
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun a _ => ?_
  rw [union_inter_distrib_right, prod_union (disjoint_of_subset_left inter_subset_left
    (disjoint_of_subset_right inter_subset_left h))]

open CritFPTAS.SC.Z12 in
/-- The read factors over disjoint read families multiply. -/
theorem readProd_union {A' L' : Type*} [Fintype A'] [DecidableEq A'] (B : ℝ)
    (J : A' → Finset L') (ℓ : A' → ℕ) {R₁ R₂ : Finset A'} (h : Disjoint R₁ R₂)
    (ω : Omega B J ℓ) :
    readProd B J ℓ (R₁ ∪ R₂) ω = readProd B J ℓ R₁ ω * readProd B J ℓ R₂ ω := by
  unfold readProd
  rw [prod_union h]

open CritFPTAS.SC.Z12 in
/-- **No read, no read factor** (`R_I = ∅`, `packets.md:85, 98`): the phase product is the
emission product alone. -/
theorem phaseProd_noRead {A' L' : Type*} [Fintype A'] [DecidableEq A'] [DecidableEq L'] (B : ℝ)
    (J : A' → Finset L') (ℓ : A' → ℕ) (u : A' → L' → ℂ) (D : Finset L') (ω : Omega B J ℓ) :
    phaseProd B J ℓ u D ∅ ω = emitProd B J ℓ u D ω := by
  simp [phaseProd, readProd]

open CritFPTAS.SC.Z12 in
/-- **The implicit-interval (Z12) factor** (derivation A FIX-1, B R-A6-1): with no read and at
most two emitting labels, the per-interval factor has modulus `≤ e^{2ε_Z}` at every outcome. -/
theorem implicit_z12_le {A' L' : Type*} [Fintype A'] [DecidableEq A'] [DecidableEq L']
    {εZ C : ℝ} (hεZ : 0 < εZ) (hC : 0 ≤ C) (J : A' → Finset L') (ℓ : A' → ℕ)
    (hℓ : ∀ a, 1 ≤ ℓ a)
    (hcount : ∀ (j : L') (l : ℕ), ((univ.filter fun a => j ∈ J a ∧ ℓ a = l).card : ℝ) ≤
      Real.exp (C * l))
    (u : A' → L' → ℂ) (hu : ∀ a j, ‖u a j‖ ≤ 1) (D : Finset L') (hD : D.card ≤ 2)
    (ω : Omega (z12B εZ C) J ℓ) :
    ‖phaseProd (z12B εZ C) J ℓ u D ∅ ω‖ ≤ Real.exp (2 * εZ) := by
  rw [phaseProd_noRead]
  refine (emitProd_norm_le hεZ hC J ℓ hℓ hcount u hu D ω).trans (Real.exp_le_exp.2 ?_)
  have : (D.card : ℝ) ≤ 2 := by exact_mod_cast hD
  nlinarith

/-- **The one-term model** used by the two counterexamples: one side, one description, no stretch
word factors, trivial name/(A20) factors, terminal word weight `w0v`, (Z12) factor `zfv`, reads `Rs`
of charge `ℓv`. -/
def oneTermModel (w0v : ℕ → ℕ → ℂ) (zfv : ℂ) (Rs : Finset Unit) (ℓv : ℕ) :
    ImplModel Unit Unit Unit Unit where
  sides := {()}
  descs := fun _ _ => {()}
  w0 := fun _ k' l' _ => w0v k' l'
  pr := fun _ _ _ => 1
  w1 := fun _ _ _ _ => 0
  sl := fun _ _ _ _ => 0
  lk := fun _ _ _ _ _ => 0
  nm := fun _ _ => 1
  yf := fun _ _ => 1
  ntag := fun _ _ => 0
  zf := fun _ _ => zfv
  Dset := fun _ _ => ∅
  Rset := fun _ _ => Rs
  chg := fun _ => ℓv

/-- A single term of shape `(1, l, 0)` is a lower bound for the total variation. -/
theorem tvImpl_one_ge (M : ImplModel Side Desc RA L) {s : Side} (hs : s ∈ M.sides) (l : ℕ)
    {δ : Desc} (hδ : δ ∈ M.descs 1 l) :
    ‖termWt M s ⟨0, fun _ => 1, fun _ => l, Fin.elim0, fun _ => δ⟩‖ ≤ tvImpl M 1 l 0 := by
  unfold tvImpl
  have hin : ∀ (s' : Side) (r : ℕ) (kk ll : Fin (r + 1) → ℕ) (gg : Fin r → ℕ),
      0 ≤ (if ∑ a, kk a = 1 ∧ ∑ a, ll a = l ∧ ∑ b, gg b = 0 then
        ∑ τ ∈ Fintype.piFinset (fun a : Fin (r + 1) => M.descs (kk a) (ll a)),
          ‖termWt M s' ⟨r, kk, ll, gg, τ⟩‖ else 0) := by
    intro s' r kk ll gg
    split_ifs
    · exact sum_nonneg fun _ _ => norm_nonneg _
    · exact le_rfl
  refine le_trans ?_ (single_le_sum (fun s' _ => sum_nonneg fun r _ => sum_nonneg fun kk _ =>
    sum_nonneg fun ll _ => sum_nonneg fun gg _ => hin s' r kk ll gg) hs)
  refine le_trans ?_ (single_le_sum (fun r _ => sum_nonneg fun kk _ =>
    sum_nonneg fun ll _ => sum_nonneg fun gg _ => hin s r kk ll gg)
    (mem_range.2 zero_lt_one : 0 ∈ range 1))
  refine le_trans ?_ (single_le_sum (fun kk _ => sum_nonneg fun ll _ => sum_nonneg fun gg _ =>
    hin s 0 kk ll gg) (Fintype.mem_piFinset.2 fun _ => by simp : (fun _ : Fin 1 => 1) ∈
      Fintype.piFinset (fun _ : Fin (0 + 1) => Ico 1 (1 + 1))))
  refine le_trans ?_ (single_le_sum (fun ll _ => sum_nonneg fun gg _ =>
    hin s 0 (fun _ => 1) ll gg) (Fintype.mem_piFinset.2 fun _ => by simp : (fun _ : Fin 1 => l) ∈
      Fintype.piFinset (fun _ : Fin (0 + 1) => range (l + 1))))
  refine le_trans ?_ (single_le_sum (fun gg _ => hin s 0 (fun _ => 1) (fun _ => l) gg)
    (Fintype.mem_piFinset.2 fun b => Fin.elim0 b : (Fin.elim0 : Fin 0 → ℕ) ∈
      Fintype.piFinset (fun _ : Fin 0 => Ico 1 (0 + 1))))
  rw [if_pos ⟨by simp, by simp, by simp⟩]
  exact single_le_sum (f := fun τ => ‖termWt M s ⟨0, fun _ => 1, fun _ => l, Fin.elim0, τ⟩‖)
    (fun τ _ => norm_nonneg _) (Fintype.mem_piFinset.2 fun _ => hδ)

/-- The weight of the single term of the one-term model. -/
theorem oneTerm_wt (w0v : ℕ → ℕ → ℂ) (zfv : ℂ) (Rs : Finset Unit) (ℓv l : ℕ) :
    termWt (oneTermModel w0v zfv Rs ℓv) () ⟨0, fun _ => 1, fun _ => l, Fin.elim0, fun _ => ()⟩ =
      zfv * w0v 1 l := by
  simp [termWt, oneTermModel]

/-- The local prices of the one-term model, with `C_W = C_pr = C_side = 1`, `C_U = ε₁ = ε_A =
C_tag = 0`, `p = 0`: they hold iff the terminal weight obeys (W3) and the (Z12) factor obeys the
(Z12) cost at its reads. -/
theorem oneTerm_prices {d : ℕ} (hd : 1 ≤ d) {θ η εZ Cz : ℝ} (hθ : 0 ≤ θ) (w0v : ℕ → ℕ → ℂ)
    (hw : ∀ k' l', ‖w0v k' l'‖ ≤ Real.exp (η * l') * θ ^ l') (zfv : ℂ) (Rs : Finset Unit)
    (ℓv : ℕ) (hz : ‖zfv‖ ≤ Real.exp (Cz * ∑ _a ∈ Rs, (ℓv : ℝ))) (m : ℕ) :
    LocalPrices (oneTermModel w0v zfv Rs ℓv) d θ 1 η 1 0 0 0 0 εZ Cz 1 0 m := by
  have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s _ k' l' _
    simpa [oneTermModel] using hw k' l'
  · intro s _ k' l' _
    simp only [oneTermModel, norm_zero, sum_const_zero, one_pow, one_mul]
    positivity
  · intro s _ k' δ; simp [oneTermModel]
  · intro s _ k' l' δ; simpa [oneTermModel] using hd1
  · intro s _ k' l' δ g _; simp [oneTermModel]
  · intro s _ t; simp [oneTermModel]
  · intro s _ t; simp [oneTermModel]
  · intro s _ t; simp [oneTermModel]
  · intro s _ t; simpa [oneTermModel] using hz
  · intro s _ t; simp [oneTermModel]
  · simp [oneTermModel]

open CritFPTAS.SC.Z12 in
/-- The bad trial outcome: success with phase `X = 1` at the read. -/
def badOutcome (B : ℝ) (n : ℕ) :
    Omega B (fun _ : Unit => (∅ : Finset Unit)) (fun _ => n) :=
  fun _ => (true, ⟨0, by omega⟩)

open CritFPTAS.SC.Z12 in
/-- At the bad outcome, the phase product with one read of charge `n` and no emission is exactly
`1/p = e^{B′n}`. -/
theorem phaseProd_bad (B : ℝ) (n : ℕ) :
    phaseProd B (fun _ : Unit => (∅ : Finset Unit)) (fun _ => n) (fun _ _ => 1) ∅ {()}
      (badOutcome B n) = (Real.exp (B * n) : ℂ) := by
  simp only [phaseProd, emitProd, readProd, z12Read, badOutcome, empty_inter, prod_empty,
    prod_const_one, one_mul, prod_singleton, if_true, card_empty, zero_add, range_one,
    sum_singleton, pow_zero, mul_one, z12p]
  rw [one_div, ← Complex.ofReal_inv, ← Real.exp_neg, neg_neg]

open CritFPTAS.SC.Z12 in
/-- The bad outcome has positive probability under the (Z12) trial law (`P(succ, X = ω^0) =
p/N > 0`): it is a genuine value of the hidden data, not a null event. -/
theorem bad_outcome_pos (B : ℝ) (n : ℕ) :
    0 < law B (fun _ : Unit => (∅ : Finset Unit)) (fun _ => n) (badOutcome B n) := by
  unfold law
  rw [Fintype.prod_unique]
  simp only [badOutcome, z12Wt, if_true]
  have := z12p_pos B n
  positivity

open CritFPTAS.SC.Z12 in
/-- **Counterexample: (R18) fails without the read-charge condition.**  For every candidate
constant `K` and loss `ε`, there is a model that satisfies **all** local prices (`LocalPrices`, with
its (Z12) factor the genuine root phase product at a positive-probability outcome, `z12` field from
`SC.Z12.z12_bound`), one read of charge `n` and no emission, such that every admissible read-charge
constant is `c ≥ n`, and whose total variation at the shape `(k,l,G) = (1,0,0)` exceeds
`K^1 e^{ε(m+l+G)} θ^0 d^0` at `m = 1` (LENGTH holds there: `1 ≤ 0 + 0 + C·1` for `C ≥ 1`).  So
`Σ_{a∈R} ℓ_a ≤ c·k` with a fixed `c` cannot be dropped from a (Z12)-with-reads (R18). -/
theorem r18_fails_without_readCharge {εZ C : ℝ} (hεZ : 0 < εZ) (hC : 0 ≤ C) {d : ℕ}
    (hd : 1 ≤ d) {θ η : ℝ} (hθ : 0 ≤ θ) (K ε : ℝ) :
    ∃ n : ℕ, 1 ≤ n ∧
      LocalPrices (oneTermModel (fun _ l' => if l' = 0 then 1 else 0)
        (phaseProd (z12B εZ C) (fun _ : Unit => (∅ : Finset Unit)) (fun _ => n) (fun _ _ => 1)
          ∅ {()} (badOutcome (z12B εZ C) n)) {()} n) d θ 1 η 1 0 0 0 0 εZ (z12Ceps εZ C) 1 0 1 ∧
      (∀ c : ℝ, ReadCharge (oneTermModel (fun _ l' => if l' = 0 then 1 else 0)
        (phaseProd (z12B εZ C) (fun _ : Unit => (∅ : Finset Unit)) (fun _ => n) (fun _ _ => 1)
          ∅ {()} (badOutcome (z12B εZ C) n)) {()} n) c → (n : ℝ) ≤ c) ∧
      K ^ 1 * Real.exp (ε * ((1 : ℝ) + (0 : ℕ) + (0 : ℕ))) * θ ^ 0 * ((d : ℝ) ^ 0)⁻¹ <
        tvImpl (oneTermModel (fun _ l' => if l' = 0 then 1 else 0)
          (phaseProd (z12B εZ C) (fun _ : Unit => (∅ : Finset Unit)) (fun _ => n) (fun _ _ => 1)
            ∅ {()} (badOutcome (z12B εZ C) n)) {()} n) 1 0 0 := by
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  set n : ℕ := ⌈K * Real.exp ε / Real.log 4⌉₊ + 1 with hn
  have hn1 : 1 ≤ n := by omega
  have hnK : K * Real.exp ε < Real.log 4 * n := by
    have h1 : K * Real.exp ε / Real.log 4 < n := by
      have := Nat.le_ceil (K * Real.exp ε / Real.log 4)
      rw [hn]; push_cast; linarith
    rw [div_lt_iff₀ hlog4] at h1; linarith
  refine ⟨n, hn1, ?_, ?_, ?_⟩
  · refine oneTerm_prices hd hθ _ (fun k' l' => ?_) _ _ _ ?_ 1
    · split_ifs with h
      · subst h; simp
      · simp only [norm_zero]; positivity
    · have h := z12_bound hεZ hC (fun _ : Unit => (∅ : Finset Unit)) (fun _ => n) (fun _ => hn1)
        (fun _ => by simp; positivity) (fun j l => by simp; positivity) (fun _ _ => 1)
        (fun _ _ => by simp) ∅ {()} (badOutcome (z12B εZ C) n)
      simpa using h
  · intro c hc
    have := hc () (Finset.mem_singleton_self ()) ⟨0, fun _ => 1, fun _ => 0, Fin.elim0,
      fun _ => ()⟩ (fun _ => le_rfl)
    simpa [oneTermModel] using this
  · refine lt_of_lt_of_le ?_ (tvImpl_one_ge _ (Finset.mem_singleton_self ()) 0
      (Finset.mem_singleton_self ()))
    rw [oneTerm_wt, phaseProd_bad]
    simp only [if_true, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), pow_zero, inv_one, pow_one, Nat.cast_zero, add_zero]
    have hB : Real.log 4 ≤ z12B εZ C := z12B_ge_log4 hεZ hC
    have h1 : Real.log 4 * n ≤ z12B εZ C * n :=
      mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg n)
    have h2 := Real.add_one_le_exp (z12B εZ C * n)
    linarith

/-- **FIX-2, the parameter order** (derivation A §5): with the (W3) loss `η` strictly above the
(R18) loss `ε`, the frozen (R18) shape at `ε` is not derivable from (W3): a model satisfying all
local prices with (W3) attained, no reads, and every constant `K`, has total variation above
`K e^{ε(m+l)} θ^l` at some shape `(1,l,0)`, `m = 1`. -/
theorem r18_underivable_of_eta_gt {d : ℕ} (hd : 1 ≤ d) {θ η ε : ℝ} (hθ : 0 < θ) (hεη : ε < η)
    (εZ Cz K : ℝ) :
    ∃ l : ℕ,
      LocalPrices (oneTermModel (fun _ l' => ((Real.exp (η * l') * θ ^ l' : ℝ) : ℂ)) 1 ∅ 1)
        d θ 1 η 1 0 0 0 0 εZ Cz 1 0 1 ∧
      ReadCharge (oneTermModel (fun _ l' => ((Real.exp (η * l') * θ ^ l' : ℝ) : ℂ)) 1 ∅ 1) 0 ∧
      K ^ 1 * Real.exp (ε * ((1 : ℝ) + l + (0 : ℕ))) * θ ^ l * ((d : ℝ) ^ 0)⁻¹ <
        tvImpl (oneTermModel (fun _ l' => ((Real.exp (η * l') * θ ^ l' : ℝ) : ℂ)) 1 ∅ 1) 1 l 0 := by
  have hηε : 0 < η - ε := by linarith
  set l : ℕ := ⌈K * Real.exp ε / (η - ε)⌉₊ + 1 with hl
  have hlK : K * Real.exp ε < (η - ε) * l := by
    have h1 : K * Real.exp ε / (η - ε) < l := by
      have := Nat.le_ceil (K * Real.exp ε / (η - ε))
      rw [hl]; push_cast; linarith
    rw [div_lt_iff₀ hηε] at h1; linarith
  refine ⟨l, ?_, ?_, ?_⟩
  · refine oneTerm_prices hd hθ.le _ (fun k' l' => ?_) _ _ _ ?_ 1
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    · simp
  · exact readCharge_of_noRead _ fun _ _ _ => rfl
  · refine lt_of_lt_of_le ?_ (tvImpl_one_ge _ (Finset.mem_singleton_self ()) l
      (Finset.mem_singleton_self ()))
    rw [oneTerm_wt, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    simp only [pow_one, pow_zero, inv_one, mul_one, Nat.cast_zero, add_zero]
    have hθl : 0 < θ ^ l := pow_pos hθ l
    have h2 := Real.add_one_le_exp ((η - ε) * l)
    have h3 : K * Real.exp ε < Real.exp ((η - ε) * l) := by linarith
    have h4 : K * Real.exp (ε * (1 + l)) = K * Real.exp ε * Real.exp (ε * l) := by
      rw [mul_add, mul_one, Real.exp_add]; ring
    have h5 : Real.exp (η * l) = Real.exp ((η - ε) * l) * Real.exp (ε * l) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h4, h5]
    have h6 : 0 < Real.exp (ε * l) := Real.exp_pos _
    have := mul_lt_mul_of_pos_right h3 h6
    nlinarith


/-- **FIX-2, robust form**: even with `l ≤ m` (here `m = l`, so LENGTH `m ≤ G + l + Ck` holds),
a (W3) loss `η > 2ε` makes the frozen (R18) shape at loss `ε` underivable, for every constant. -/
theorem r18_underivable_of_eta_gt_two {d : ℕ} (hd : 1 ≤ d) {θ η ε : ℝ} (hθ : 0 < θ)
    (hεη : 2 * ε < η) (εZ Cz K : ℝ) :
    ∃ l : ℕ,
      LocalPrices (oneTermModel (fun _ l' => ((Real.exp (η * l') * θ ^ l' : ℝ) : ℂ)) 1 ∅ 1)
        d θ 1 η 1 0 0 0 0 εZ Cz 1 0 l ∧
      K ^ 1 * Real.exp (ε * ((l : ℝ) + l + (0 : ℕ))) * θ ^ l * ((d : ℝ) ^ 0)⁻¹ <
        tvImpl (oneTermModel (fun _ l' => ((Real.exp (η * l') * θ ^ l' : ℝ) : ℂ)) 1 ∅ 1) 1 l 0 := by
  have hηε : 0 < η - 2 * ε := by linarith
  set l : ℕ := ⌈K / (η - 2 * ε)⌉₊ + 1 with hl
  have hlK : K < (η - 2 * ε) * l := by
    have h1 : K / (η - 2 * ε) < l := by
      have := Nat.le_ceil (K / (η - 2 * ε))
      rw [hl]; push_cast; linarith
    rw [div_lt_iff₀ hηε] at h1; linarith
  refine ⟨l, ?_, ?_⟩
  · refine oneTerm_prices hd hθ.le _ (fun k' l' => ?_) _ _ _ ?_ l
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    · simp
  · refine lt_of_lt_of_le ?_ (tvImpl_one_ge _ (Finset.mem_singleton_self ()) l
      (Finset.mem_singleton_self ()))
    rw [oneTerm_wt, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    simp only [pow_one, pow_zero, inv_one, mul_one, Nat.cast_zero, add_zero]
    have h2 := Real.add_one_le_exp ((η - 2 * ε) * l)
    have h3 : K < Real.exp ((η - 2 * ε) * l) := by linarith
    have h5 : Real.exp (η * l) = Real.exp ((η - 2 * ε) * l) * Real.exp (ε * (l + l)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h5]
    have h6 : 0 < Real.exp (ε * (l + l)) * θ ^ l := by positivity
    nlinarith [mul_lt_mul_of_pos_right h3 h6]

/-! ## 6. LENGTH -/

/-- **LENGTH, nonempty stretch** (`readout.md:29–31`, "`k ≥ 1, 0 ≤ G ≤ m, m ≤ G + l + Ck`. Indeed
the part outside the string between these two marks costs just the outer portions of the original
padded spans"; R-G1/R-AC1 Convention P; derivation A §4, B §2.1).  Positions in `ℤ`:
* `[f, e₁]` is the span of the first stretch word `W₁`, with its pivot `i₁ ∈ [f, e₁]`
  (`cover.md:7`, the mark of a `D` word is its pivot);
* `[s₀, e₀]` is the span of the terminal `W₀`, with its mark `μ ∈ [s₀ − 1, e₀]` (`s₀ − 1` for an
  `O`/`P` terminal by R04 F2/(D4*), the pivot for `D`), and `i₁ ≤ μ`;
* the padded span is `π = [f − ℓ₀, e₀ + g − ℓ₀]`, so `m = |π|`; `G = μ − i₁`;
* W-L **Lemma C** for the two free words: `span(w) ≤ (c₁+g+4)k_w + l_w`;
* `k₁ + k₀ ≤ k`, `l₁ + l₀ ≤ l`, `k ≥ 1`, `g ≥ 0`, `c₁ + g + 4 ≥ 0`.
Conclusion: `m` does not depend on `ℓ₀`; the exact identity `m − G = (i₁−f) + (e₀−μ) + g + 1`; the
bound `m − G ≤ l + (c₁+2g+4)k`; and `0 ≤ G ≤ m`. -/
theorem length_abstract {f i₁ e₁ s₀ e₀ μ g ℓ₀ c₁ k₁ l₁ k₀ l₀ k l : ℤ}
    (hfi : f ≤ i₁) (hie : i₁ ≤ e₁) (hμ0 : s₀ - 1 ≤ μ) (hμ1 : μ ≤ e₀) (hiμ : i₁ ≤ μ)
    (hC₁ : e₁ - f + 1 ≤ (c₁ + g + 4) * k₁ + l₁) (hC₀ : e₀ - s₀ + 1 ≤ (c₁ + g + 4) * k₀ + l₀)
    (hk : k₁ + k₀ ≤ k) (hl : l₁ + l₀ ≤ l) (hk1 : 1 ≤ k) (hg : 0 ≤ g) (hc : 0 ≤ c₁ + g + 4) :
    (e₀ + g - ℓ₀) - (f - ℓ₀) + 1 = e₀ - f + g + 1 ∧
    ((e₀ + g - ℓ₀) - (f - ℓ₀) + 1) - (μ - i₁) = (i₁ - f) + (e₀ - μ) + g + 1 ∧
    ((e₀ + g - ℓ₀) - (f - ℓ₀) + 1) - (μ - i₁) ≤ l + (c₁ + 2 * g + 4) * k ∧
    0 ≤ μ - i₁ ∧ μ - i₁ ≤ (e₀ + g - ℓ₀) - (f - ℓ₀) + 1 := by
  refine ⟨by ring, by ring, ?_, by omega, by omega⟩
  have h1 : (c₁ + g + 4) * (k₁ + k₀) ≤ (c₁ + g + 4) * k := mul_le_mul_of_nonneg_left hk hc
  have h2 : g * 1 ≤ g * k := mul_le_mul_of_nonneg_left hk1 hg
  nlinarith

/-- **LENGTH, empty stretch** (`r = 0`: `G = 0`, `f = s₀`, `m = span(W₀) + g`). -/
theorem length_abstract_empty {s₀ e₀ g ℓ₀ c₁ k₀ l₀ k l : ℤ}
    (hC₀ : e₀ - s₀ + 1 ≤ (c₁ + g + 4) * k₀ + l₀) (hk : k₀ ≤ k) (hl : l₀ ≤ l) (hk1 : 1 ≤ k)
    (hg : 0 ≤ g) (hc : 0 ≤ c₁ + g + 4) :
    (e₀ + g - ℓ₀) - (s₀ - ℓ₀) + 1 ≤ l + (c₁ + 2 * g + 4) * k := by
  have h1 : (c₁ + g + 4) * k₀ ≤ (c₁ + g + 4) * k := mul_le_mul_of_nonneg_left hk hc
  have h2 : g * 1 ≤ g * k := mul_le_mul_of_nonneg_left hk1 hg
  nlinarith

/-- **LENGTH, class `D`** (`readout.md:72, 83`, "`Σ_{1≤G≤j−s}`"): with the final stop at the pivot
`j`, `G = j − i₁ ≤ j − (f − ℓ₀)`, the offset of the pivot in the padded interval. -/
theorem length_offsetD {f i₁ j ℓ₀ : ℤ} (hfi : f ≤ i₁) (hℓ₀ : 0 ≤ ℓ₀) :
    j - i₁ ≤ j - (f - ℓ₀) := by omega

/-- **LENGTH is attained** (derivation A §4, "sharp"): an empty stretch with one word of degree
`1`, no continuation, span `c₁ + g + 4` at Lemma C equality (`c₁ = 0, g = 6, ℓ₀ = 1`). -/
theorem length_sharp :
    ((9 : ℤ) + 6 - 1) - (0 - 1) + 1 = 0 + (0 + 2 * 6 + 4) * 1 ∧
      (9 : ℤ) - 0 + 1 = (0 + 6 + 4) * 1 + 0 := by norm_num

/-- **The gaps sum to `G`** when every link stops at the next mark (`readout.md:29`, "All its
individual gaps sum to `G`"; R04 F2/(D4*)): with marks `i 0 < i 1 < … < i r` (the last one the final
stop `μ`), the gaps `i (a+1) − i a` telescope to `μ − i₁`. -/
theorem gaps_telescope (i : ℕ → ℤ) (r : ℕ) :
    ∑ a ∈ range r, (i (a + 1) - i a) = i r - i 0 := Finset.sum_range_sub i r

/-- **An earlier prescribed stop leaves gaps uncharged** (derivation B §2.1(c), repair R-A6-5): if
the link at `a` stops at `st a ≤ i (a+1)`, the charged gaps sum to `G` minus the uncharged parts
`Σ_a (i (a+1) − st a)`, which no price at fixed `(k, l, G)` controls. -/
theorem gaps_early_stop (i st : ℕ → ℤ) (r : ℕ) :
    ∑ a ∈ range r, (st a - i a) = (i r - i 0) - ∑ a ∈ range r, (i (a + 1) - st a) := by
  rw [← gaps_telescope i r, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ => by ring

/-! ## 7. Consumer check: (R18) and LENGTH feed the proved node (R20) -/

/-- **(R18) + LENGTH ⇒ (R20)**: the assembled bound `r18_of_local` (times `t₀^k` on the circle) and
LENGTH on the shapes feed the proved node `CritFPTAS.AH.N.r20_sum` (`readout.md:52–57`).  The
quantifier order makes FIX-2 explicit: `ε₀` is produced from `(θ, ϑ, d)` **before** the (W3) loss
`η`, the static loss `ε₁`, the tilt `δ` and the (A20)/side rates are chosen, and all of them must sit
below `ε ≤ ε₀`.  So (W3) must be available at a loss `η < ε₀` (derivation A FIX-2: either (W3)
for every `η`, or `η₀` fixed after `R.eps_prime`). -/
theorem r18_to_r20 {d : ℕ} (hd : 2 ≤ d) {θ ϑ : ℝ} (hθ : 0 < θ)
    (hϑ : max θ (1 / (d : ℝ)) < ϑ) (hϑ1 : ϑ < 1) :
    ∃ ε₀ ξ₀ : ℝ, 0 < ε₀ ∧ 0 < ξ₀ ∧ ξ₀ < 1 ∧
      ∀ ε ξ : ℝ, 0 < ε → ε ≤ ε₀ → 0 < ξ → ξ ≤ ξ₀ →
      ∀ {CW η Cpr CU ε₁ εA Ctag εZ Cz Cside c tp δ : ℝ} {p : ℕ},
        1 ≤ CW → 1 ≤ Cpr → 0 ≤ CU → 0 ≤ εA → 0 ≤ εZ → 0 ≤ Cz → 0 ≤ Cside → 0 < tp → 0 < δ →
        η + δ ≤ ε → ε₁ + δ ≤ ε → εA * Ctag + p * tp ≤ ε →
        ∀ Clen : ℕ, ∃ C₂₀ t₂₀ : ℝ, 0 ≤ C₂₀ ∧ 0 < t₂₀ ∧ ∀ t₀ : ℝ, 0 < t₀ → t₀ ≤ t₂₀ →
          ∀ mm : ℕ, 1 ≤ mm → ∀ (M : ImplModel Side Desc RA L),
            LocalPrices M d θ CW η Cpr CU ε₁ εA Ctag εZ Cz Cside p mm → ReadCharge M c →
            ∀ S : Finset (ℕ × ℕ × ℕ),
              (∀ x ∈ S, 1 ≤ x.1 ∧ x.2.2 ≤ mm ∧ mm ≤ x.2.2 + x.2.1 + Clen * x.1) →
              (∑ x ∈ S, t₀ ^ x.1 * tvImpl M x.1 x.2.1 x.2.2) / AH.pm ξ mm ≤
                C₂₀ * t₀ * ϑ ^ mm := by
  obtain ⟨ε₀, ξ₀, hε₀, hξ₀, hξ₀1, H⟩ := AH.N.r20_sum hd hθ hϑ hϑ1
  refine ⟨ε₀, ξ₀, hε₀, hξ₀, hξ₀1, ?_⟩
  intro ε ξ hε hεε₀ hξ hξξ₀ CW η Cpr CU ε₁ εA Ctag εZ Cz Cside c tp δ p hCW hCpr hCU hεA hεZ
    hCz hCside htp hδ hl hG hm Clen
  have hd1 : 1 ≤ d := by omega
  obtain ⟨C₂₀, t₂₀, hC₂₀, ht₂₀, H'⟩ := H ε ξ (r18Const d CW Cpr CU εZ Cz c Cside p tp δ) hε hεε₀
    hξ hξξ₀ (r18Const_nonneg hd1 (by linarith) hCU hδ) Clen
  refine ⟨C₂₀, t₂₀, hC₂₀, ht₂₀, fun t₀ ht₀ ht₀' mm hmm M hM hR S hS => ?_⟩
  have hpm : 0 ≤ AH.pm ξ mm := by
    unfold AH.pm
    have : 0 ≤ 1 - ξ := by linarith
    positivity
  refine le_trans (div_le_div_of_nonneg_right (sum_le_sum fun x _ => ?_) hpm)
    (H' t₀ ht₀ ht₀' mm hmm S hS)
  have h := r18_of_local M hd1 hθ.le hCW hCpr hCU hεA hεZ hCz hCside htp hδ hl hG hm hM hR
    x.1 x.2.1 x.2.2
  calc t₀ ^ x.1 * tvImpl M x.1 x.2.1 x.2.2
      ≤ t₀ ^ x.1 * (r18Const d CW Cpr CU εZ Cz c Cside p tp δ ^ x.1 *
          Real.exp (ε * ((mm : ℝ) + x.2.1 + x.2.2)) * θ ^ x.2.1 * ((d : ℝ) ^ x.2.2)⁻¹) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by rw [mul_pow]; ring

end CritFPTAS.Probe2A6A4
