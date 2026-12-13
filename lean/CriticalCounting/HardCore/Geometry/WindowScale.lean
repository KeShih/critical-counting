import CriticalCounting.HardCore.Walk.AppendixC

/-!
# Explicit polynomial size of the common partition in (G5)

The auxiliary exponent e is chosen before the tail exponent A, the graph,
the starting history and the reciprocal tolerance scale m. No second
exceptional event is introduced.

Integration notes (review). This module is a deterministic rescaling of the count conjunct of `WindowReady` (Geometry/StoppedG5.lean), composed with `Walk.appendixC_windows`. It adds no probability estimate, and the exceptional event is the one from appendixC_windows. `windowCost_poly`: for 1 ≤ n, L ≥ 2 + log(n+2), ε > 0 and ε⁻¹ ≤ L^m, we have windowCost d n ⌈Cb L⌉ H (B log 2n) (L^κ) ε ≤ L^(κ+4+e+3m). Here e is the least power of 2 exceeding windowCoeff d Cb H B, so it depends only on d once Cb, H and B are fixed by appendixC_windows, and it is independent of n, κ, m, L and ε. `stopped_windows_of_degree` restates appendixC_windows with this polynomial count (`AnytimeWindows`) in place of the explicit `windowCost` bound. Its event E is existentially fresh: a consumer who needs both the explicit windowCost bound and this form on one event should use appendixC_windows and apply `windowCost_poly` deterministically. With ε₀⁻¹ = P = L^κ (m = κ) the count is K ≤ P⁴·L^(4+e). That is polynomial, as in the paper's proof, but it is not the literal 'P intervals' of the (G5) statement. D.2 does not use the count. This module does NOT formalize the closing 'consequently' clause of (G5): if J ⊆ I is an interval and G(y,N_J) ≥ a > 4ε₀, then G_{≤C_d(2b₀+1)/a}(y,N_J) ≥ a/2. That clause remains open, and the README / Walk.AppendixC caveat stands. The count bounds the size of the partition, not the cost of constructing it; the project has no cost model.

Contributed through the Dot helper handoff resumed-forecast-20261213/hc-window-scale (sha256 c117421a...; lint rename hb0 → _hb0); rechecked here.
-/

noncomputable section

open Finset Real
open scoped Classical

namespace CriticalCounting.HardCore.Geometry

/-- Constants in the partition estimate are independent of n and ε. -/
def windowCoeff (d : ℕ) (Cb H B : ℝ) : ℝ :=
  1 + B * (8 * (256*H*((d:ℝ)+1)/d) + 8 +
    2 * (128*H*((d:ℝ)+1)*((d:ℝ)+2)/d) * (2*Cb+3))

private lemma cost_bracket {u v Cb L t b x X : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hCb : 0 ≤ Cb) (hL : 1 ≤ L)
    (ht0 : 0 ≤ t) (ht : t ≤ 2*L) (_hb0 : 0 ≤ b) (hb : b ≤ Cb*L+1)
    (hx : 0 ≤ x) (hxX : x ≤ X) (hX : 1 ≤ X) :
    u*t^3*x^2 + 8*x^2 + v*(2*b+1)*t*x^3 ≤
      (8*u + 8 + 2*v*(2*Cb+3)) * L^3 * X^3 := by
  have hL0 : 0 ≤ L := by linarith
  have hX0 : 0 ≤ X := by linarith
  have hx2 : x^2 ≤ X^3 := (pow_le_pow_left₀ hx hxX 2).trans
    (pow_le_pow_right₀ hX (by norm_num))
  have ht3 := pow_le_pow_left₀ ht0 ht 3
  have hb' : 2*b+1 ≤ (2*Cb+3)*L := by linarith
  have h1 : u*t^3*x^2 ≤ 8*u*L^3*X^3 := calc
    _ ≤ u*(2*L)^3*X^3 := mul_le_mul (mul_le_mul_of_nonneg_left ht3 hu) hx2
      (sq_nonneg _) (by positivity)
    _ = _ := by ring
  have h2 : 8*x^2 ≤ 8*L^3*X^3 :=
    mul_le_mul (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hL))
      hx2 (sq_nonneg _) (by positivity)
  have h3 : v*(2*b+1)*t*x^3 ≤ 2*v*(2*Cb+3)*L^3*X^3 := calc
    _ ≤ v*((2*Cb+3)*L)*(2*L)*X^3 :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hb' hv) ht ht0 (by positivity))
        (pow_le_pow_left₀ hx hxX 3) (by positivity) (by positivity)
    _ = 2*v*(2*Cb+3)*L^2*X^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by norm_num)) (by positivity))
      (by positivity)
  calc
    _ ≤ 8*u*L^3*X^3 + 8*L^3*X^3 + 2*v*(2*Cb+3)*L^3*X^3 :=
      add_le_add (add_le_add h1 h2) h3
    _ = _ := by ring

/-- Finite-n bound with an arbitrary reciprocal-tolerance envelope X ≥ 1. -/
theorem windowCost_scale {d n κ : ℕ} {Cb H B L ε X : ℝ}
    (hCb : 0 < Cb) (hH : 0 < H) (hB : 0 < B) (hn : 1 ≤ n)
    (hL : 2 + log ((n:ℝ)+2) ≤ L) (hε : 0 < ε) (hx : ε⁻¹ ≤ X) (hX : 1 ≤ X) :
    windowCost d n ⌈Cb*L⌉₊ H (B * log (2*n)) (L^κ) ε ≤
      windowCoeff d Cb H B * L^(κ+4) * X^3 := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hL2 : 2 ≤ L := by linarith [log_nonneg (by linarith : (1:ℝ) ≤ n+2)]
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hX0 : 0 ≤ X := by linarith
  have hlog : log (2*(n:ℝ)) ≤ L := by
    rw [log_mul (by norm_num) hn0.ne']
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),
      log_le_log hn0 (by linarith : (n:ℝ) ≤ n+2)]
  have ht : (Nat.log 2 n : ℝ)+1 ≤ 2*L :=
    (natLog_succ_le n hn).trans (by linarith)
  have hb : (⌈Cb*L⌉₊:ℝ) ≤ Cb*L+1 := (Nat.ceil_lt_add_one (by positivity)).le
  let u := 256*H*((d:ℝ)+1)/d
  let v := 128*H*((d:ℝ)+1)*((d:ℝ)+2)/d
  let D := 8*u + 8 + 2*v*(2*Cb+3)
  have hu : 0 ≤ u := by unfold u; positivity
  have hv : 0 ≤ v := by unfold v; positivity
  have hbr := cost_bracket hu hv hCb.le hL1 (by positivity) ht (by positivity) hb
    (inv_nonneg.mpr hε.le) hx hX
  have hbase : 1 ≤ L^(κ+4) * X^3 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hL1) (one_le_pow₀ hX)
  have hpre : L^κ * (B * log (2*n)) ≤ L^κ * (B * L) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog hB.le) (by positivity)
  calc
    1 + L^κ * (B * log (2*n)) *
      (u*((Nat.log 2 n:ℝ)+1)^3*(ε⁻¹)^2 + 8*(ε⁻¹)^2 +
       v*(2*(⌈Cb*L⌉₊:ℝ)+1)*((Nat.log 2 n:ℝ)+1)*(ε⁻¹)^3) ≤
      L^(κ+4) * X^3 + L^κ * (B*L) * (D * L^3 * X^3) :=
      add_le_add hbase (mul_le_mul hpre hbr (by positivity) (by positivity))
    _ = _ := by
      change _ = (1+B*D) * L^(κ+4) * X^3
      rw [pow_add]
      ring

/-- All residual constants fit into a single exponent e, independent
of the profile exponent κ and the inverse-tolerance exponent m. -/
theorem windowCost_poly (d : ℕ) {Cb H B : ℝ}
    (hCb : 0 < Cb) (hH : 0 < H) (hB : 0 < B) :
    ∃ e : ℕ, ∀ {n κ m : ℕ} {L ε : ℝ}, 1 ≤ n → 2 + log ((n:ℝ)+2) ≤ L →
      0 < ε → ε⁻¹ ≤ L^m →
      windowCost d n ⌈Cb*L⌉₊ H (B * log (2*n)) (L^κ) ε ≤ L^(κ+4+e+3*m) := by
  obtain ⟨e, he⟩ := pow_unbounded_of_one_lt (windowCoeff d Cb H B)
    (by norm_num : (1:ℝ)<2)
  refine ⟨e, ?_⟩
  intro n κ m L ε hn hL hε hx
  have hL2 : 2 ≤ L := by
    linarith [log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1:ℝ) ≤ n+2)]
  have hL0 : 0 ≤ L := by linarith
  have hC : windowCoeff d Cb H B ≤ L^e :=
    he.le.trans (pow_le_pow_left₀ (by norm_num) hL2 e)
  calc
    _ ≤ windowCoeff d Cb H B * L^(κ+4) * (L^m)^3 :=
      windowCost_scale (d := d) (κ := κ) hCb hH hB hn hL hε hx (one_le_pow₀ (by linarith))
    _ ≤ L^e * L^(κ+4) * (L^m)^3 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (by positivity)) (by positivity)
    _ = _ := by
      rw [pow_add L (κ+4+e) (3*m), pow_add L (κ+4) e, Nat.mul_comm 3 m, pow_mul L m 3]
      ring

/-- The event keeps both (G4) tests. For every positive tolerance a
single partition works for all y, and every admissible polynomial scale
bounds its size. In particular neither ε nor m has to be fixed before
the trajectory is revealed. -/
def AnytimeWindows {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d b κ e : ℕ)
    (L : ℝ) (w : List V) : Prop :=
  (∀ y, profile G d w y ≤ L^κ) ∧
  (∀ k : ℕ, 2^k ≤ 4*Fintype.card V → pairSum G d b (4*2^k) w ≤ L^κ*2^k) ∧
  ∀ ε : ℝ, 0 < ε → ∃ (K : ℕ) (a : ℕ → ℕ),
    (∀ m : ℕ, ε⁻¹ ≤ L^m → (K:ℝ) ≤ L^(κ+4+e+3*m)) ∧
    a 0 = 0 ∧ a K = w.length ∧ (∀ k < K, a k < a (k+1)) ∧
    ∀ k < K, ∀ y, ∃ c,
      ((Ico (a k) (a (k+1))).filter (fun i => ¬Far b c i)).card ≤ 2*b+1 ∧
      ∑ i ∈ (Ico (a k) (a (k+1))).filter (fun i => Far b c i),
        greenN G d y (nbAt G w i) ≤ ε

/-- With probability at least 1-exp(−AL), every prefix of the bare
stopped word, including any retrospective prefix, has a common
short-window partition into at most L^(κ+4+e+3m) cells whenever
1/ε ≤ L^m. The overhead e depends only on d. -/
theorem stopped_windows_of_degree {d : ℕ} (hd : 2 ≤ d) :
    ∃ (Cb : ℝ) (e : ℕ), 0 < Cb ∧
    ∀ A : ℝ, 1 ≤ A → ∃ κ : ℕ, ∀ (W : Type) [Fintype W] [DecidableEq W]
      (G : SimpleGraph W) [DecidableRel G.Adj], (∀ v, G.degree v ≤ d+1) →
      ∀ L : ℝ, 2 + log (Fintype.card W + 2) ≤ L →
      ∀ q ∈ SP G, ∃ (E : List W → Prop) (dec : DecidablePred E),
        @runProb W _ _ G _ d q E dec ≤ exp (-(A*L)) ∧
        ∀ l, ¬E l → ∀ p, AnytimeWindows G d ⌈Cb * L⌉₊ κ e L ((word q l).take p) := by
  obtain ⟨Cb, H, B, hCb, hH, hB, hw⟩ :=
    Walk.appendixC_windows hd
  obtain ⟨e, he⟩ := windowCost_poly d hCb hH hB
  refine ⟨Cb, e, hCb, ?_⟩
  intro A hA
  obtain ⟨κ, hκ⟩ := hw A hA
  refine ⟨κ, ?_⟩
  intro W _ _ G _ hdeg L hL q hq
  have hn : 1 ≤ Fintype.card W := by
    obtain ⟨x, _, _⟩ := List.exists_cons_of_ne_nil (ne_nil_of_mem_SP hq)
    exact Fintype.card_pos_iff.2 ⟨x⟩
  obtain ⟨E, dec, hE, hg⟩ := hκ W G hdeg L hL q hq
  refine ⟨E, dec, hE, ?_⟩
  intro l hl p
  obtain ⟨hp, ht, hw'⟩ := hg l hl p
  refine ⟨hp, ht, ?_⟩
  intro ε hε
  obtain ⟨K, a, hK, hrest⟩ := hw' ε hε
  exact ⟨K, a, fun m hm => hK.trans (he (κ := κ) (m := m) hn hL hε hm), hrest⟩

end CriticalCounting.HardCore.Geometry
