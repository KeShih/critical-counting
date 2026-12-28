import CritFPTAS.Probe3LEVELSN15

/-!
# Probe round 3, track LEVELS: (N13) from (N11), and the (N14) consequence

Written 2026-12-23 (AI work, not a human check). Outside the root.

The hypotheses `hN13` and `hN14` of `n15_level` are the source's (N13) and the consequence of (N14)
(`levels.md:203–215`). This module derives both from their probabilistic inputs, so that the only
remaining inputs of the levels engine are (N11) (an exponential moment), the (N14) probability bound,
and the deterministic counts.

* `entR_le_cross` — Gibbs: `H_ν(Rec) ≤ E_ν[−log q(Rec)]` for every positive probability `q`.
* `entR_le_weights` — (N13) entropy step (`levels.md:207`, "Give it weight e^{−Aln} … The sum over
  collections of distinct sets with product weights is at most e^{CZ}. Comparison to these normalized
  weights bounds entropy by CZ plus A times the expected sum of level times size"):
  `H_ν(Rec) ≤ Σ_S w_S + E_ν Σ_{S∈Rec} log(1/w_S)` for a record of sets with weights `w_S > 0`.
* `n13_size_level` — (N13) size step (`levels.md:207`, "for the size apply entropy duality in (N11)"):
  `log E_μ e^{sN} ≤ sQ` ⇒ `E_ν N ≤ Q + K/s`.
* `n13_record` — (N13) assembled: `E_ν Σ_{S∈Rec} |S| + H_ν(Rec) ≤ C_W + (1 + A r) Σ_{l≤r}(Q_l + K/s_l)`.
* `n13_hyp`, `n14_hyp` — the exact `hN13`/`hN14` shapes of `n15_level`; `n14_rows_of_labels` —
  the transfer from distinct labels of one list to row-changes (cost: the label multiplicity).
* `n14_count` — (N14) consequence (`levels.md:215`, "expand the exponential of the count at e^{cr}/2
  over all subsets, then use entropy duality"): if every subset `I` of a fixed candidate set `C` has
  `P_μ(all of I are unretained marks) ≤ e^{−Λ|I|}`, then
  `E_ν #(unretained marks in C) ≤ (2/Λ)(KL(ν‖μ) + |C| e^{−Λ/2})`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset Real CritFPTAS.SCProb
open Classical

namespace CritFPTAS.Probe3LEVELS

variable {Ω : Type*} [Fintype Ω]

/-! ## (N13): entropy by weights -/

/-- **Gibbs for a record**: for every probability `q > 0` on the record values,
`H_ν(Rec) ≤ Σ_σ ν(σ)(−log q(Rec σ))`. -/
theorem entR_le_cross {ρ : Type*} [Fintype ρ] [DecidableEq ρ] (ν : Ω → ℝ) (hν : ∀ ω, 0 ≤ ν ω)
    (hν1 : ∑ ω, ν ω = 1) (Rec : Ω → ρ) (q : ρ → ℝ) (hq : ∀ c, 0 < q c) (hq1 : ∑ c, q c = 1) :
    entR ν Rec ≤ ∑ ω, ν ω * (-Real.log (q (Rec ω))) := by
  set p : ρ → ℝ := fun c => ∑ ω ∈ univ.filter (fun ω => Rec ω = c), ν ω with hp
  have hp0 : ∀ c, 0 ≤ p c := fun c => sum_nonneg fun ω _ => hν ω
  have hp1 : ∑ c, p c = 1 := by
    rw [← hν1]; exact sum_fiberwise univ Rec ν
  have hkl := kl_nonneg_of_le p q hp0 (fun c => (hq c).le) (fun c h => absurd h (hq c).ne')
    (by rw [hq1, hp1])
  have hsplit : kl p q = ∑ c, p c * Real.log (p c) - ∑ c, p c * Real.log (q c) := by
    rw [kl, ← sum_sub_distrib]
    refine sum_congr rfl fun c _ => ?_
    rcases (hp0 c).eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · rw [Real.log_div hpos.ne' (hq c).ne']; ring
  have hfib : ∑ ω, ν ω * (-Real.log (q (Rec ω))) = ∑ c, p c * (-Real.log (q c)) := by
    rw [← sum_fiberwise univ Rec (fun ω => ν ω * (-Real.log (q (Rec ω))))]
    refine sum_congr rfl fun c _ => ?_
    rw [sum_congr rfl fun ω hω => by rw [(mem_filter.1 hω).2], ← sum_mul]
  rw [hfib]
  unfold entR
  have : ∑ c, p c * (-Real.log (q c)) = -∑ c, p c * Real.log (q c) := by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun c _ => by ring
  rw [this]
  have e : -∑ c, (∑ ω ∈ univ.filter (fun ω => Rec ω = c), ν ω) *
      Real.log (∑ ω ∈ univ.filter (fun ω => Rec ω = c), ν ω) = -∑ c, p c * Real.log (p c) := rfl
  rw [e]
  linarith

/-- **(N13), entropy step.** For a record `Rec σ` that is a finite collection of sets `S` from a
finite family `T`, and weights `w_S > 0`:
`H_ν(Rec) ≤ Σ_S w_S + E_ν Σ_{S∈Rec} log(1/w_S)`. (With `w_S = e^{−A l_S|S|}` the last sum is
`A E_ν Σ l_S|S|`.) -/
theorem entR_le_weights {T : Type*} [Fintype T] [DecidableEq T] (ν : Ω → ℝ)
    (hν : ∀ ω, 0 ≤ ν ω) (hν1 : ∑ ω, ν ω = 1) (Rec : Ω → Finset T) (w : T → ℝ)
    (hw : ∀ S, 0 < w S) :
    entR ν Rec ≤ ∑ S, w S + ∑ ω, ν ω * ∑ S ∈ Rec ω, Real.log (1 / w S) := by
  set Zw := ∏ S, (1 + w S) with hZw
  have hZw0 : 0 < Zw := prod_pos fun S _ => by linarith [hw S]
  set q : Finset T → ℝ := fun c => (∏ S ∈ c, w S) / Zw with hq
  have hq0 : ∀ c, 0 < q c := fun c => div_pos (prod_pos fun S _ => hw S) hZw0
  have hq1 : ∑ c, q c = 1 := by
    simp only [hq]
    rw [← sum_div, div_eq_one_iff_eq hZw0.ne']
    rw [hZw]
    have := Fintype.prod_add (fun S => w S) (fun _ => (1 : ℝ))
    simp only [prod_const_one, mul_one] at this
    rw [show ∏ S, (1 + w S) = ∏ S, (w S + 1) from prod_congr rfl fun S _ => add_comm _ _, this]
  have h := entR_le_cross ν hν hν1 Rec q hq0 hq1
  refine h.trans ?_
  have hpt : ∀ c : Finset T, -Real.log (q c) ≤ ∑ S, w S + ∑ S ∈ c, Real.log (1 / w S) := by
    intro c
    simp only [hq]
    rw [Real.log_div (prod_pos fun S _ => hw S).ne' hZw0.ne', hZw,
      Real.log_prod (fun S _ => (hw S).ne'), Real.log_prod (fun S _ => by linarith [hw S])]
    have h1 : ∑ S, Real.log (1 + w S) ≤ ∑ S, w S := sum_le_sum fun S _ => by
      have := Real.log_le_sub_one_of_pos (by linarith [hw S] : (0 : ℝ) < 1 + w S); linarith
    have h2 : ∑ S ∈ c, Real.log (1 / w S) = -∑ S ∈ c, Real.log (w S) := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun S _ => by rw [one_div, Real.log_inv]
    rw [h2]; linarith
  have hsum := sum_le_sum fun ω (_ : ω ∈ univ) => mul_le_mul_of_nonneg_left (hpt (Rec ω)) (hν ω)
  calc ∑ ω, ν ω * (-Real.log (q (Rec ω)))
      ≤ ∑ ω, ν ω * (∑ S, w S + ∑ S ∈ Rec ω, Real.log (1 / w S)) := hsum
    _ = ∑ S, w S + ∑ ω, ν ω * ∑ S ∈ Rec ω, Real.log (1 / w S) := by
        simp only [mul_add, sum_add_distrib]
        rw [← sum_mul, hν1, one_mul]

/-! ## (N13): size by entropy duality in (N11), and the assembly -/

/-- **(N13), size step**: (N11) at one level, `log E_μ e^{sN} ≤ sQ` with `s > 0`, gives
`E_ν N ≤ Q + KL(ν‖μ)/s` (entropy duality, `SCProb.dv_gibbs`). -/
theorem n13_size_level (μ ν : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (hν : ∀ ω, 0 ≤ ν ω)
    (hν1 : ∑ ω, ν ω = 1) (hac : ∀ ω, μ ω = 0 → ν ω = 0) (N : Ω → ℝ) {s Q : ℝ} (hs : 0 < s)
    (hN11 : Real.log (∑ ω, μ ω * Real.exp (s * N ω)) ≤ s * Q) :
    ∑ ω, ν ω * N ω ≤ Q + kl ν μ / s := by
  have h := dv_gibbs ν μ (fun ω => s * N ω) hν hν1 hμ hac
  have e : ∑ ω, ν ω * (s * N ω) = s * ∑ ω, ν ω * N ω := by
    rw [mul_sum]; exact sum_congr rfl fun ω _ => by ring
  rw [e] at h
  rw [add_div' _ _ _ hs.ne', le_div_iff₀ hs]
  nlinarith

/-- **(N13), assembled** (`levels.md:203–207`). Hypotheses (named steps):
* `hsize` — the recorded sets through depth `r` are the large marked components, so their total
  size is at most `Σ_{l≤r} N_l` (`levels.md:151, 203`);
* `hlev` — every recorded set sits at a level `l_S ≤ r`;
* `hN11` — (N11) at each level `l ≤ r`: `log E_μ e^{s_l N_l} ≤ s_l Q_l` (`levels.md:153`);
* `hW` — the weight count `Σ_S e^{−A l_S |S|} ≤ C_W` (`levels.md:207`, "the weight sum per list over
  all potential sets, slabs and levels is O(Z) at large A").
Conclusion: `E_ν Σ_{S∈Rec}|S| + H_ν(Rec) ≤ C_W + (1 + A r) Σ_{l≤r}(Q_l + K/s_l)`. -/
theorem n13_record {T : Type*} [Fintype T] [DecidableEq T] (μ ν : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω)
    (hν : ∀ ω, 0 ≤ ν ω) (hν1 : ∑ ω, ν ω = 1) (hac : ∀ ω, μ ω = 0 → ν ω = 0)
    (Rec : Ω → Finset T) (sz lev : T → ℝ) (r : ℕ) (N : ℕ → Ω → ℝ) (s Q : ℕ → ℝ) {A CW : ℝ}
    (hA : 0 ≤ A) (hsz : ∀ S, 0 ≤ sz S) (hs : ∀ l, 0 < s l)
    (hsize : ∀ ω, ∑ S ∈ Rec ω, sz S ≤ ∑ l ∈ range (r + 1), N l ω)
    (hlev : ∀ ω, ∀ S ∈ Rec ω, lev S ≤ r)
    (hN11 : ∀ l ∈ range (r + 1), Real.log (∑ ω, μ ω * Real.exp (s l * N l ω)) ≤ s l * Q l)
    (hW : ∑ S, Real.exp (-(A * lev S * sz S)) ≤ CW) :
    ∑ ω, ν ω * ∑ S ∈ Rec ω, sz S + entR ν Rec ≤
      CW + (1 + A * r) * ∑ l ∈ range (r + 1), (Q l + kl ν μ / s l) := by
  have hent := entR_le_weights ν hν hν1 Rec (fun S => Real.exp (-(A * lev S * sz S)))
    (fun S => Real.exp_pos _)
  have hlog : ∀ ω, ∑ S ∈ Rec ω, Real.log (1 / Real.exp (-(A * lev S * sz S))) ≤
      A * r * ∑ S ∈ Rec ω, sz S := by
    intro ω
    rw [mul_sum]
    refine sum_le_sum fun S hS => ?_
    rw [one_div, ← Real.exp_neg, Real.log_exp, neg_neg]
    have := hlev ω S hS
    have h1 : A * lev S ≤ A * r := mul_le_mul_of_nonneg_left this hA
    exact mul_le_mul_of_nonneg_right h1 (hsz S)
  have hsizeE : ∑ ω, ν ω * ∑ S ∈ Rec ω, sz S ≤ ∑ l ∈ range (r + 1), (Q l + kl ν μ / s l) := by
    calc ∑ ω, ν ω * ∑ S ∈ Rec ω, sz S ≤ ∑ ω, ν ω * ∑ l ∈ range (r + 1), N l ω :=
          sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hsize ω) (hν ω)
      _ = ∑ l ∈ range (r + 1), ∑ ω, ν ω * N l ω := by
          simp only [mul_sum]; rw [sum_comm]
      _ ≤ _ := sum_le_sum fun l hl =>
          n13_size_level μ ν hμ hν hν1 hac (N l) (hs l) (hN11 l hl)
  have hE0 : 0 ≤ ∑ ω, ν ω * ∑ S ∈ Rec ω, sz S :=
    sum_nonneg fun ω _ => mul_nonneg (hν ω) (sum_nonneg fun S _ => hsz S)
  have hAr : 0 ≤ A * r := mul_nonneg hA (Nat.cast_nonneg r)
  have hlogE : ∑ ω, ν ω * ∑ S ∈ Rec ω, Real.log (1 / Real.exp (-(A * lev S * sz S))) ≤
      A * r * ∑ ω, ν ω * ∑ S ∈ Rec ω, sz S := by
    rw [mul_sum]
    refine sum_le_sum fun ω _ => ?_
    have := mul_le_mul_of_nonneg_left (hlog ω) (hν ω)
    linarith
  have h3 : A * r * ∑ ω, ν ω * ∑ S ∈ Rec ω, sz S ≤
      A * r * ∑ l ∈ range (r + 1), (Q l + kl ν μ / s l) := mul_le_mul_of_nonneg_left hsizeE hAr
  nlinarith

/-- **(N13) in the source's exponential form** (`levels.md:205`): with `s_l = c e^{−B₁δl}` and
`Q_l ≤ Q`, the bound of `n13_record` is at most
`C_W + (1 + A r)(r + 1)(Q + c^{−1}e^{B₁δr} K)`. (Absorbing the polynomial `(1 + Ar)(r+1)` into
`e^{δr}` gives the source's `B₂ = B₁ + 1`.) -/
theorem n13_exp {K Q c B1δ : ℝ} (r : ℕ) (hc : 0 < c) (hB : 0 ≤ B1δ) (hK : 0 ≤ K)
    (Ql : ℕ → ℝ) (hQ : ∀ l ∈ range (r + 1), Ql l ≤ Q) :
    ∑ l ∈ range (r + 1), (Ql l + K / (c * Real.exp (-B1δ * l))) ≤
      (r + 1) * (Q + Real.exp (B1δ * r) / c * K) := by
  have h : ∀ l ∈ range (r + 1), Ql l + K / (c * Real.exp (-B1δ * l)) ≤
      Q + Real.exp (B1δ * r) / c * K := by
    intro l hl
    have hlr : (l : ℝ) ≤ r := by
      have := mem_range.1 hl; exact_mod_cast Nat.lt_succ_iff.1 this
    have e : K / (c * Real.exp (-B1δ * l)) = Real.exp (B1δ * l) / c * K := by
      rw [show -B1δ * (l : ℝ) = -(B1δ * l) by ring, Real.exp_neg]; field_simp
    rw [e]
    have : Real.exp (B1δ * l) ≤ Real.exp (B1δ * r) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hlr hB)
    have : Real.exp (B1δ * l) / c * K ≤ Real.exp (B1δ * r) / c * K :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right this hc.le) hK
    linarith [hQ l hl]
  calc ∑ l ∈ range (r + 1), (Ql l + K / (c * Real.exp (-B1δ * l)))
      ≤ ∑ l ∈ range (r + 1), (Q + Real.exp (B1δ * r) / c * K) := sum_le_sum h
    _ = (r + 1) * (Q + Real.exp (B1δ * r) / c * K) := by
        rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

/-! ## (N14): from the probability bound to the expected count -/

/-- `e^{λ·1[p]} = 1 + (e^λ − 1)·1[p]`. -/
theorem exp_ind (lam : ℝ) (p : Prop) : Real.exp (lam * ind p) = 1 + (Real.exp lam - 1) * ind p := by
  by_cases h : p
  · rw [ind_true h]; ring_nf
  · rw [ind_false h]; simp

/-- **(N14), consequence** (`levels.md:215`). Hypothesis `hP`: for every subset `I` of the fixed
candidate set `C`, `P_μ(all of I are unretained marks) ≤ e^{−Λ|I|}` — the display (N14) with
`Λ = e^{cr}`. Conclusion, for every law `ν ≪ μ`:
`E_ν #{x ∈ C : unretained mark} ≤ (2/Λ)(KL(ν‖μ) + |C| e^{−Λ/2})`. -/
theorem n14_count {χ : Type*} (μ ν : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (hν : ∀ ω, 0 ≤ ν ω)
    (hν1 : ∑ ω, ν ω = 1) (hac : ∀ ω, μ ω = 0 → ν ω = 0) (C : Finset χ) (U : χ → Ω → Prop)
    {Λ : ℝ} (hΛ : 0 < Λ)
    (hP : ∀ I ∈ C.powerset, ∑ ω, μ ω * ∏ x ∈ I, ind (U x ω) ≤ Real.exp (-(Λ * I.card))) :
    ∑ ω, ν ω * ∑ x ∈ C, ind (U x ω) ≤ 2 / Λ * (kl ν μ + C.card * Real.exp (-(Λ / 2))) := by
  set lam := Λ / 2 with hlam
  have hlam0 : 0 < lam := by positivity
  set a := Real.exp lam - 1 with ha
  have ha0 : 0 ≤ a := by
    have := Real.add_one_le_exp lam; linarith
  set X : Ω → ℝ := fun ω => ∑ x ∈ C, ind (U x ω) with hX
  -- the exponential of the count, expanded over subsets
  have hexp : ∀ ω, Real.exp (lam * X ω) =
      ∑ I ∈ C.powerset, a ^ I.card * ∏ x ∈ I, ind (U x ω) := by
    intro ω
    simp only [hX, mul_sum, Real.exp_sum]
    rw [prod_congr rfl fun x _ => exp_ind lam (U x ω)]
    have := Finset.prod_add (fun x => a * ind (U x ω)) (fun _ => (1 : ℝ)) C
    simp only [prod_const_one, mul_one] at this
    rw [prod_congr rfl fun x _ => add_comm (1 : ℝ) (a * ind (U x ω)), this]
    exact sum_congr rfl fun I _ => by rw [prod_mul_distrib, prod_const]
  have hmom : ∑ ω, μ ω * Real.exp (lam * X ω) ≤ (1 + Real.exp (-lam)) ^ C.card := by
    calc ∑ ω, μ ω * Real.exp (lam * X ω)
        = ∑ I ∈ C.powerset, a ^ I.card * ∑ ω, μ ω * ∏ x ∈ I, ind (U x ω) := by
          simp only [hexp, mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun I _ => sum_congr rfl fun ω _ => by ring
      _ ≤ ∑ I ∈ C.powerset, a ^ I.card * Real.exp (-(Λ * I.card)) :=
          sum_le_sum fun I hI => mul_le_mul_of_nonneg_left (hP I hI) (pow_nonneg ha0 _)
      _ = ∑ I ∈ C.powerset, (a * Real.exp (-Λ)) ^ I.card * 1 ^ (C.card - I.card) := by
          refine sum_congr rfl fun I _ => ?_
          rw [one_pow, mul_one, mul_pow, ← Real.exp_nat_mul]; ring_nf
      _ = (a * Real.exp (-Λ) + 1) ^ C.card := Finset.sum_pow_mul_eq_add_pow _ _ _
      _ ≤ (1 + Real.exp (-lam)) ^ C.card := by
          have h1 : a * Real.exp (-Λ) ≤ Real.exp (-lam) := by
            have h2 : a ≤ Real.exp lam := by linarith
            have h3 : Real.exp lam * Real.exp (-Λ) = Real.exp (-lam) := by
              rw [← Real.exp_add]; congr 1; rw [hlam]; ring
            calc a * Real.exp (-Λ) ≤ Real.exp lam * Real.exp (-Λ) :=
                  mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
              _ = _ := h3
          have h4 : 0 ≤ a * Real.exp (-Λ) + 1 := by positivity
          exact pow_le_pow_left₀ h4 (by linarith) _
  have hpos : 0 < (1 + Real.exp (-lam)) ^ C.card := by positivity
  have hlogmom : Real.log (∑ ω, μ ω * Real.exp (lam * X ω)) ≤ C.card * Real.exp (-lam) := by
    have hW : 0 < ∑ ω, μ ω * Real.exp (lam * X ω) ∨ ∑ ω, μ ω * Real.exp (lam * X ω) = 0 := by
      rcases (sum_nonneg fun ω (_ : ω ∈ univ) =>
        mul_nonneg (hμ ω) (Real.exp_pos (lam * X ω)).le).eq_or_lt with h | h
      · exact Or.inr h.symm
      · exact Or.inl h
    rcases hW with hW | hW
    · calc Real.log (∑ ω, μ ω * Real.exp (lam * X ω))
          ≤ Real.log ((1 + Real.exp (-lam)) ^ C.card) := Real.log_le_log hW hmom
        _ = C.card * Real.log (1 + Real.exp (-lam)) := by rw [Real.log_pow]
        _ ≤ C.card * Real.exp (-lam) := by
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + Real.exp (-lam))
            linarith
    · rw [hW, Real.log_zero]; positivity
  have hdv := dv_gibbs ν μ (fun ω => lam * X ω) hν hν1 hμ hac
  have e : ∑ ω, ν ω * (lam * X ω) = lam * ∑ ω, ν ω * X ω := by
    rw [mul_sum]; exact sum_congr rfl fun ω _ => by ring
  rw [e] at hdv
  have hfin : lam * ∑ ω, ν ω * X ω ≤ kl ν μ + C.card * Real.exp (-lam) := by linarith
  have : ∑ ω, ν ω * X ω ≤ (kl ν μ + C.card * Real.exp (-lam)) / lam := by
    rw [le_div_iff₀ hlam0]; linarith
  calc ∑ ω, ν ω * ∑ x ∈ C, ind (U x ω) = ∑ ω, ν ω * X ω := rfl
    _ ≤ (kl ν μ + C.card * Real.exp (-lam)) / lam := this
    _ = 2 / Λ * (kl ν μ + C.card * Real.exp (-(Λ / 2))) := by rw [hlam]; field_simp

/-! ## Closing the loop: the `hN13` and `hN14` shapes of `n15_level` -/

/-- **`hN13` of `n15_level` from (N11).** With `s_l = c e^{−B₁δ l}`, `Q_l ≤ C_Q Z`, the weight count
`Σ_S e^{−A l_S|S|} ≤ C_W Z` and the polynomial absorption `(1 + Ar)(r+1) ≤ C_p e^{δ′r}`
(`levels.md:207`, "Absorb polynomials in r by increasing B₂"):
`E_ν Σ_{S∈Rec}|S| + H_ν(Rec) ≤ (C_W + C_pC_Q + C_p/c) e^{(B₁δ+δ′)r}(Z + K)` — the shape of `hN13`
with `C₁₃ = C_W + C_pC_Q + C_p/c` and `g₁₃ = B₁δ + δ′` (the source's `B₂δ`). -/
theorem n13_hyp {T : Type*} [Fintype T] [DecidableEq T] (μ ν : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω)
    (hμ1 : ∑ ω, μ ω = 1) (hν : ∀ ω, 0 ≤ ν ω) (hν1 : ∑ ω, ν ω = 1)
    (hac : ∀ ω, μ ω = 0 → ν ω = 0)
    (Rec : Ω → Finset T) (sz lev : T → ℝ) (r : ℕ) (N : ℕ → Ω → ℝ) (Ql : ℕ → ℝ)
    {A c B1δ δ' CQ CWZ Cp Zc : ℝ} (hA : 0 ≤ A) (hc : 0 < c) (hB : 0 ≤ B1δ) (hδ' : 0 ≤ δ')
    (hCQ : 0 ≤ CQ) (hCWZ : 0 ≤ CWZ) (hCp : 0 ≤ Cp) (hZ : 0 ≤ Zc) (hsz : ∀ S, 0 ≤ sz S)
    (hsize : ∀ ω, ∑ S ∈ Rec ω, sz S ≤ ∑ l ∈ range (r + 1), N l ω)
    (hlev : ∀ ω, ∀ S ∈ Rec ω, lev S ≤ r)
    (hN11 : ∀ l ∈ range (r + 1), Real.log (∑ ω, μ ω * Real.exp ((c * Real.exp (-B1δ * l)) *
      N l ω)) ≤ (c * Real.exp (-B1δ * l)) * Ql l)
    (hQ : ∀ l ∈ range (r + 1), Ql l ≤ CQ * Zc)
    (hW : ∑ S, Real.exp (-(A * lev S * sz S)) ≤ CWZ * Zc)
    (hpoly : (1 + A * r) * (r + 1) ≤ Cp * Real.exp (δ' * r)) :
    ∑ ω, ν ω * ∑ S ∈ Rec ω, sz S + entR ν Rec ≤
      (CWZ + Cp * CQ + Cp / c) * Real.exp ((B1δ + δ') * r) * (Zc + kl ν μ) := by
  have hK : 0 ≤ kl ν μ := kl_nonneg_of_le ν μ hν hμ hac (by rw [hμ1, hν1])
  have h1 := n13_record μ ν hμ hν hν1 hac Rec sz lev r N (fun l => c * Real.exp (-B1δ * l)) Ql
    hA hsz (fun l => mul_pos hc (Real.exp_pos _)) hsize hlev hN11 hW
  have h2 := n13_exp (K := kl ν μ) (Q := CQ * Zc) r hc hB hK Ql hQ
  set Y := CQ * Zc + Real.exp (B1δ * r) / c * kl ν μ with hY
  have hY0 : 0 ≤ Y := by positivity
  have hAr : 0 ≤ 1 + A * r := by have := mul_nonneg hA (Nat.cast_nonneg (α := ℝ) r); linarith
  have h3 : (1 + A * r) * ∑ l ∈ range (r + 1), (Ql l + kl ν μ / (c * Real.exp (-B1δ * l))) ≤
      Cp * Real.exp (δ' * r) * Y := by
    calc (1 + A * r) * ∑ l ∈ range (r + 1), (Ql l + kl ν μ / (c * Real.exp (-B1δ * l)))
        ≤ (1 + A * r) * ((r + 1) * Y) := mul_le_mul_of_nonneg_left h2 hAr
      _ = ((1 + A * r) * (r + 1)) * Y := by ring
      _ ≤ Cp * Real.exp (δ' * r) * Y := mul_le_mul_of_nonneg_right hpoly hY0
  have hE1 : Real.exp (δ' * r) ≤ Real.exp ((B1δ + δ') * r) :=
    Real.exp_le_exp.2 (by nlinarith [Nat.cast_nonneg (α := ℝ) r])
  have hE0 : 1 ≤ Real.exp ((B1δ + δ') * r) :=
    Real.one_le_exp (by positivity)
  have hprod : Real.exp (δ' * r) * Real.exp (B1δ * r) = Real.exp ((B1δ + δ') * r) := by
    rw [← Real.exp_add]; ring_nf
  have t1 : CWZ * Zc ≤ CWZ * Real.exp ((B1δ + δ') * r) * (Zc + kl ν μ) := by
    have : Zc ≤ Real.exp ((B1δ + δ') * r) * (Zc + kl ν μ) := by nlinarith
    calc CWZ * Zc ≤ CWZ * (Real.exp ((B1δ + δ') * r) * (Zc + kl ν μ)) :=
          mul_le_mul_of_nonneg_left this hCWZ
      _ = _ := by ring
  have t2 : Cp * Real.exp (δ' * r) * Y ≤
      (Cp * CQ + Cp / c) * Real.exp ((B1δ + δ') * r) * (Zc + kl ν μ) := by
    have e : Cp * Real.exp (δ' * r) * Y = Cp * CQ * (Real.exp (δ' * r) * Zc) +
        Cp / c * (Real.exp (δ' * r) * Real.exp (B1δ * r)) * kl ν μ := by
      rw [hY]; field_simp
    rw [e, hprod]
    have a1 : Cp * CQ * (Real.exp (δ' * r) * Zc) ≤
        Cp * CQ * (Real.exp ((B1δ + δ') * r) * Zc) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hE1 hZ) (mul_nonneg hCp hCQ)
    have hcp : 0 ≤ Cp / c := div_nonneg hCp hc.le
    have hex : 0 ≤ Real.exp ((B1δ + δ') * r) := (Real.exp_pos _).le
    nlinarith [mul_nonneg (mul_nonneg hcp hex) hK, mul_nonneg (mul_nonneg (mul_nonneg hCp hCQ) hex) hK,
      mul_nonneg (mul_nonneg hcp hex) hZ]
  linarith

/-- **`hN14` of `n15_level` from the (N14) probability bound.** For a deterministic candidate set `C`
in the size class `|C| ≤ C_cand e^{b r} Z`, with `b r ≤ e^{cr}/2` (large `r`) and (N14) for every
subset of `C` at `Λ = e^{cr}`: `E_ν #(unretained marks in C) ≤ 2 max(1, C_cand) e^{−cr}(Z + K)` — the
shape of `hN14` with `C₁₄ = 2 max(1, C_cand)`, `c₁₄ = c`. -/
theorem n14_hyp {χ : Type*} (μ ν : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω, μ ω = 1)
    (hν : ∀ ω, 0 ≤ ν ω) (hν1 : ∑ ω, ν ω = 1) (hac : ∀ ω, μ ω = 0 → ν ω = 0) (C : Finset χ)
    (U : χ → Ω → Prop) (r : ℕ) {c Ccand bcand Zc : ℝ} (hCcand : 0 ≤ Ccand) (hZ : 0 ≤ Zc)
    (hcard : (C.card : ℝ) ≤ Ccand * Real.exp (bcand * r) * Zc)
    (hr : bcand * r ≤ Real.exp (c * r) / 2)
    (hP : ∀ I ∈ C.powerset, ∑ ω, μ ω * ∏ x ∈ I, ind (U x ω) ≤
      Real.exp (-(Real.exp (c * r) * I.card))) :
    ∑ ω, ν ω * ∑ x ∈ C, ind (U x ω) ≤ (2 * max 1 Ccand) * Real.exp (-c * r) * (Zc + kl ν μ) := by
  have hK : 0 ≤ kl ν μ := kl_nonneg_of_le ν μ hν hμ hac (by rw [hμ1, hν1])
  set Λ := Real.exp (c * r) with hΛ
  have hΛ0 : 0 < Λ := Real.exp_pos _
  have h := n14_count μ ν hμ hν hν1 hac C U hΛ0 hP
  have hc1 : (C.card : ℝ) * Real.exp (-(Λ / 2)) ≤ Ccand * Zc := by
    calc (C.card : ℝ) * Real.exp (-(Λ / 2)) ≤ Ccand * Real.exp (bcand * r) * Zc *
          Real.exp (-(Λ / 2)) := mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
      _ = Ccand * Zc * Real.exp (bcand * r + -(Λ / 2)) := by rw [Real.exp_add]; ring
      _ ≤ Ccand * Zc * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hCcand hZ)
          rw [Real.exp_le_one_iff]; linarith
      _ = Ccand * Zc := by ring
  have h2 : 2 / Λ = 2 * Real.exp (-c * r) := by
    rw [hΛ, show -c * (r : ℝ) = -(c * r) by ring, Real.exp_neg]; ring
  have hm1 : (1 : ℝ) ≤ max 1 Ccand := le_max_left _ _
  have hm2 : Ccand ≤ max 1 Ccand := le_max_right _ _
  have hek : 0 ≤ Real.exp (-c * r) := (Real.exp_pos _).le
  calc ∑ ω, ν ω * ∑ x ∈ C, ind (U x ω) ≤ 2 / Λ * (kl ν μ + C.card * Real.exp (-(Λ / 2))) := h
    _ ≤ 2 * Real.exp (-c * r) * (kl ν μ + Ccand * Zc) := by
        rw [h2]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ (2 * max 1 Ccand) * Real.exp (-c * r) * (Zc + kl ν μ) := by
        have : kl ν μ + Ccand * Zc ≤ max 1 Ccand * (Zc + kl ν μ) := by
          nlinarith [mul_le_mul_of_nonneg_right hm2 hZ, mul_le_mul_of_nonneg_right hm1 hK]
        nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 * Real.exp (-c * r))]

/-- **From labels to row-changes** (modeling note of `reports/simplify/probe3/LEVELS-lean.md` §4).
(N14) is a statement about distinct candidate labels of one list (`levels.md:209`); rows and nested
changes map to labels `lab` with multiplicity at most `m′` on `I`. Then the expected number of
row-changes in `I` whose label is an unretained mark is at most `m′` times the expected number of
unretained labels in `lab(I)`, a label set of size `≤ |I|`. Apply `n14_hyp` on `lab(I)` (distinct
labels) and this lemma to obtain `hN14` of `n15_level` with `C₁₄ = m′·2 max(1, C_cand)`. -/
theorem n14_rows_of_labels {χ T : Type*} [DecidableEq T] (ν : Ω → ℝ) (hν : ∀ ω, 0 ≤ ν ω)
    (I : Finset χ) (lab : χ → T) (U' : T → Ω → Prop) {m' : ℝ}
    (hm : ∀ l, ((I.filter (fun x => lab x = l)).card : ℝ) ≤ m') :
    ∑ ω, ν ω * ∑ x ∈ I, ind (U' (lab x) ω) ≤
      m' * ∑ ω, ν ω * ∑ l ∈ I.image lab, ind (U' l ω) := by
  have hpt : ∀ ω, ∑ x ∈ I, ind (U' (lab x) ω) ≤ m' * ∑ l ∈ I.image lab, ind (U' l ω) := by
    intro ω
    have e := Finset.sum_comp (s := I) (f := fun l => ind (U' l ω)) (g := lab)
    rw [e, mul_sum]
    refine sum_le_sum fun l _ => ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hm l) (ind_nonneg _)
  calc ∑ ω, ν ω * ∑ x ∈ I, ind (U' (lab x) ω)
      ≤ ∑ ω, ν ω * (m' * ∑ l ∈ I.image lab, ind (U' l ω)) :=
        sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hpt ω) (hν ω)
    _ = m' * ∑ ω, ν ω * ∑ l ∈ I.image lab, ind (U' l ω) := by
        rw [mul_sum]; exact sum_congr rfl fun ω _ => by ring

end CritFPTAS.Probe3LEVELS
