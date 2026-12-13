import CriticalCounting.HardCore.Geometry.G5Viol

/-!
# The common short-window partition (G5) (Appendix C.2)

Paper, Appendix C.2:

> A common short-window partition. Given `ϵ0^{−1} = P`, partition a word obeying (G4) into `P`
> intervals `I` so that at every `y` some `D_I(y) ⊆ I` of length at most `2b0 + 1` satisfies
> `G(y, N_{I∖D_I(y)}) ≤ ϵ0`.  (G5)
> [...] End each interval just before it would violate one such dyadic threshold, or before its
> distant-pair sum with length cap `2r0` would exceed `c′_d ϵ0²/log(2n)`. [...] Set
> `u_i = G_{<r0}(y, N_i)`. For the fixed endpoint `y`, the first-intersection convolution costs
> only the bubble `Σ_z G(z, y)²` summed over possible cut vertices on a trunk, without a length
> factor. Thus the short threshold gives `Σ_{|i−j|>b0} u_i u_j ≤ ϵ0²/4`. Averaging a center with
> weights `u_i` bounds the mass outside its radius-`b0` window by
> `min(Σ_i u_i, ϵ0²/(4 Σ_i u_i)) ≤ ϵ0/2`, proving (G5).

## Main results

* `sum_trunk_sq_le`, `greenLe_mul_le`: the first-intersection convolution at a fixed endpoint
  costs the bubble once, without a length factor.
* `far_uu_le`: `Σ_{|i−j|>b0} u_i u_j ≤ β · (distant-pair sum at cap 2r0)`.
* `exists_center`: the averaging step (`min(U, ε²/(4U)) ≤ ε/2`).
* `good_window`: (G5) on a good interval.
* `sum_pairI_le`: each distant pair lies in at most one of the witnesses `[a_k, a_{k+1}]`.
* `one_lt_potential`, `good_single`: a bad interval has potential `> 1` (via the violation lemma
  of `G5Viol.lean`); single indices are good.
* `G5`: **(G5)** with an explicit polynomial number of intervals,
  `K ≤ (log₂ n + 1) P/γ + P 2^{k0−1}/θ + 1`, `s = ε0/(2(log₂ n + 1))`, `θ = ε0²/(4β)`,
  `γ = s² d/(64 C_pt (d + 1) β)`, `r0 = 2^{k0} ≥ 16(2b0+1)(d+2)(d+1) C_pt/(s d)`.

## Deviations

* The conclusion is stated in the (stronger) summed form `Σ_{i∈I∖D} G(y, N_i) ≤ ε0`, which bounds
  `G(y, N_{I∖D})` by the union bound.
* The word need not be simple; (G4) is a hypothesis for all dyadic `r ≤ 4n`, with `P ≥ 0`
  arbitrary (`P = L^{O(1)}`, `ε0 = 1/P` in the paper).
* The paper's closing "Consequently ... `G_{≤C(2b0+1)/a}(y, N_J) ≥ a/2`" is not formalized here;
  it is proved, in a stronger form, in `Geometry/G5Capture.lean` (`SmallCell.capture`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Real

namespace CriticalCounting.HardCore.Geometry

open CriticalCounting.HardCore.Walk

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ}

/-- The cut vertices of a simple trunk cost at most the bubble at `y`. -/
lemma sum_trunk_sq_le {β : ℝ} (hβ : ∀ u, ∑ w, green G d u w ^ 2 ≤ β) {T : List V}
    (hT : T ∈ SP G) (x y : V) (b : ℕ) :
    ∑ c ∈ range (b + 1), (if c < T.length then green G d (T.getD c x) y ^ 2 else 0) ≤ β := by
  have hnd := (mem_SP.1 hT).2.1
  calc ∑ c ∈ range (b + 1), (if c < T.length then green G d (T.getD c x) y ^ 2 else 0)
      = ∑ c ∈ (range (b + 1)).filter (fun c => c < T.length), green G d (T.getD c x) y ^ 2 := by
        rw [sum_filter]
    _ ≤ ∑ v, green G d v y ^ 2 := by
        refine sum_le_sum_of_injOn' (fun c => T.getD c x) ?_ (fun _ _ => mem_univ _)
          (fun _ _ => le_rfl) fun _ _ => sq_nonneg _
        intro c hc c' hc' h
        rw [coe_filter] at hc hc'
        simp only [Set.mem_ofPred_eq, mem_range] at hc hc'
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc.2,
          List.getElem?_eq_getElem hc'.2, Option.getD_some] at h
        exact (hnd.getElem_inj_iff).1 h
    _ = ∑ v, green G d y v ^ 2 := sum_congr rfl fun v _ => by rw [green_symm]
    _ ≤ β := hβ y

/-- **First-intersection convolution at a fixed endpoint**:
`G_{≤a}(y, u) G_{≤a}(y, v) ≤ β G_{≤2a}(u, v)`. -/
lemma greenLe_mul_le {β : ℝ} (hβ : ∀ u, ∑ w, green G d u w ^ 2 ≤ β) (a : ℕ) (y u v : V) :
    greenLe G d a y u * greenLe G d a y v ≤ β * greenLe G d (2 * a) u v := by
  have hβ0 : 0 ≤ β := le_trans (sum_nonneg fun _ _ => sq_nonneg _) (hβ y)
  rw [greenLe_symm a y u, greenLe_symm a y v, greenLe_mul_greenLe]
  refine (meet_le a a u v y).trans ?_
  rw [greenLe_eq_sum_SP, mul_sum]
  refine sum_le_sum fun T hT => ?_
  rw [show a + a = 2 * a by ring]
  split_ifs
  · rw [mul_comm β]
    exact mul_le_mul_of_nonneg_left (sum_trunk_sq_le hβ hT u y a) (wt_nonneg _ _)
  · simp

/-- **The short threshold**: with `u_i = G_{<r0}(y, N_i)` (`r0 ≥ 1`),
`Σ_{i,j∈J, |i−j|>b0} u_i u_j ≤ β · pairI J (2 r0)`. -/
lemma far_uu_le {β : ℝ} (hβ : ∀ u, ∑ w, green G d u w ^ 2 ≤ β) (w : List V) (b0 : ℕ)
    (J : Finset ℕ) {r0 : ℕ} (hr0 : 1 ≤ r0) (y : V) :
    ∑ i ∈ J, ∑ j ∈ J, (if Far b0 i j then
      gN G d w (range r0) y i * gN G d w (range r0) y j else 0) ≤
      β * pairI G d w b0 (2 * r0) J := by
  have hβ0 : 0 ≤ β := le_trans (sum_nonneg fun _ _ => sq_nonneg _) (hβ y)
  rw [pairI, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  split_ifs
  · rw [gN, gN, sum_mul_sum, mul_sum]
    refine sum_le_sum fun u _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun v _ => ?_
    have hr : range r0 = range (r0 - 1 + 1) := by congr 1; omega
    have := greenLe_mul_le (G := G) (d := d) hβ (r0 - 1) y u v
    rw [greenLe, greenLe, ← hr] at this
    refine this.trans (mul_le_mul_of_nonneg_left (greenLe_mono (by omega) u v) hβ0)
  · simp

/-- **Averaging a center.** If `u ≥ 0` and `Σ_{i,j∈J, far} u_i u_j ≤ ε²/4` (`ε > 0`), some
center `c` has `Σ_{j∈J, |j−c|>b0} u_j ≤ ε/2`. -/
lemma exists_center (u : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i) (b0 : ℕ) (J : Finset ℕ) {ε : ℝ}
    (hε : 0 < ε)
    (h : ∑ i ∈ J, ∑ j ∈ J, (if Far b0 i j then u i * u j else 0) ≤ ε ^ 2 / 4) :
    ∃ c, ∑ j ∈ J.filter (fun j => Far b0 c j), u j ≤ ε / 2 := by
  set U := ∑ i ∈ J, u i with hU
  have hU0 : 0 ≤ U := sum_nonneg fun i _ => hu i
  rcases hU0.lt_or_eq with hUp | hUz
  · by_cases hsmall : U ≤ ε / 2
    · refine ⟨0, le_trans ?_ hsmall⟩
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j _ _ => hu j
    push Not at hsmall
    by_contra hall
    push Not at hall
    have hlt : ∑ i ∈ J, u i * (ε ^ 2 / (4 * U)) <
        ∑ i ∈ J, u i * ∑ j ∈ J.filter (fun j => Far b0 i j), u j := by
      have hex : ∃ i ∈ J, 0 < u i := by
        by_contra hno; push Not at hno
        have : U ≤ 0 := sum_nonpos fun i hi => hno i hi
        linarith
      obtain ⟨i0, hi0, hui0⟩ := hex
      refine sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left ?_ (hu i)) ⟨i0, hi0, ?_⟩
      · have := hall i
        have h2 : ε ^ 2 / (4 * U) < ε / 2 := by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
        linarith
      · refine mul_lt_mul_of_pos_left ?_ hui0
        have := hall i0
        have h2 : ε ^ 2 / (4 * U) < ε / 2 := by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
        linarith
    have heq : ∑ i ∈ J, u i * ∑ j ∈ J.filter (fun j => Far b0 i j), u j =
        ∑ i ∈ J, ∑ j ∈ J, (if Far b0 i j then u i * u j else 0) := by
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum, sum_filter]
    have hl : ∑ i ∈ J, u i * (ε ^ 2 / (4 * U)) = ε ^ 2 / 4 := by
      rw [← sum_mul, ← hU]; field_simp
    linarith
  · refine ⟨0, le_of_eq_of_le ?_ (by positivity : (0 : ℝ) ≤ ε / 2)⟩
    refine sum_eq_zero fun j hj => ?_
    have := (sum_eq_zero_iff_of_nonneg (fun i _ => hu i)).1 hUz.symm j (mem_filter.1 hj).1
    exact this

/-! ### Good intervals -/

/-- The dyadic blocks `[2^κ, 2^{κ+1})`, `k0 ≤ κ ≤ log₂ n`, cover the lengths `[2^{k0}, n)`. -/
lemma Ico_subset_dyadic' (k0 n : ℕ) :
    Ico (2 ^ k0) n ⊆ (Ico k0 (Nat.log 2 n + 1)).biUnion (fun k => Ico (2 ^ k) (2 * 2 ^ k)) := by
  intro ℓ hℓ
  rw [mem_Ico] at hℓ
  rw [mem_biUnion]
  have hℓ0 : ℓ ≠ 0 := by have := Nat.one_le_two_pow (n := k0); omega
  refine ⟨Nat.log 2 ℓ, mem_Ico.2 ⟨Nat.le_log_of_pow_le (by norm_num) hℓ.1, ?_⟩, mem_Ico.2
    ⟨Nat.pow_log_le_self 2 hℓ0, ?_⟩⟩
  · have := Nat.log_mono_right (b := 2) hℓ.2.le; omega
  · have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ℓ
    rw [pow_succ] at this; omega

variable (G d) in
/-- A good interval `J`: every long dyadic block contributes at most `s` from every `y`, and the
distant-pair sum at cap `2r0 = 2^{k0+1}` is at most `θ`. -/
def Good (w : List V) (b0 k0 : ℕ) (s θ : ℝ) (J : Finset ℕ) : Prop :=
  (∀ y, ∀ κ ∈ Ico k0 (Nat.log 2 (Fintype.card V) + 1),
    ∑ i ∈ J, gN G d w (Ico (2 ^ κ) (2 * 2 ^ κ)) y i ≤ s) ∧
    pairI G d w b0 (2 * 2 ^ k0) J ≤ θ

/-- **(G5) on a good interval**: for every `y` some center `c` has
`Σ_{i∈J, |i−c|>b0} G(y, N_i) ≤ ε0`, provided `s (log₂ n + 1) ≤ ε0/2` and `β θ ≤ ε0²/4`. -/
theorem good_window {β : ℝ} (hβ : ∀ u, ∑ w, green G d u w ^ 2 ≤ β) (w : List V)
    (b0 k0 : ℕ) {s θ ε0 : ℝ} (hε0 : 0 < ε0) (hs : ((Nat.log 2 (Fintype.card V) : ℝ) + 1) * s ≤
      ε0 / 2) (hs0 : 0 ≤ s) (hθ : β * θ ≤ ε0 ^ 2 / 4) (J : Finset ℕ)
    (hJ : Good G d w b0 k0 s θ J) (y : V) :
    ∃ c, ∑ i ∈ J.filter (fun i => Far b0 c i), gN G d w (range (Fintype.card V)) y i ≤ ε0 := by
  have hβ0 : 0 ≤ β := le_trans (sum_nonneg fun _ _ => sq_nonneg _) (hβ y)
  set r0 := 2 ^ k0
  have hr0 : 1 ≤ r0 := Nat.one_le_two_pow
  set u : ℕ → ℝ := fun i => gN G d w (range r0) y i
  have hfar := far_uu_le (G := G) (d := d) hβ w b0 J hr0 y
  have hfar' : ∑ i ∈ J, ∑ j ∈ J, (if Far b0 i j then u i * u j else 0) ≤ ε0 ^ 2 / 4 :=
    hfar.trans ((mul_le_mul_of_nonneg_left hJ.2 hβ0).trans hθ)
  obtain ⟨c, hc⟩ := exists_center u (fun i => gN_nonneg _ _ _ _) b0 J hε0 hfar'
  refine ⟨c, ?_⟩
  -- split into short and long lengths
  have hsplit : ∀ i, gN G d w (range (Fintype.card V)) y i ≤
      u i + ∑ κ ∈ Ico k0 (Nat.log 2 (Fintype.card V) + 1),
        gN G d w (Ico (2 ^ κ) (2 * 2 ^ κ)) y i := by
    intro i
    simp only [u, gN]
    rw [sum_comm, ← sum_add_distrib]
    refine sum_le_sum fun z _ => ?_
    have h1 := green_le_short_long (G := G) (d := d) r0 y z
    rw [green_eq_greenS] at h1
    refine h1.trans (add_le_add le_rfl ?_)
    calc greenS G d (Ico r0 (Fintype.card V)) y z
        ≤ greenS G d ((Ico k0 (Nat.log 2 (Fintype.card V) + 1)).biUnion
            (fun k => Ico (2 ^ k) (2 * 2 ^ k))) y z :=
          greenS_mono (Ico_subset_dyadic' k0 _) y z
      _ = _ := by rw [greenS, sum_biUnion (dyadic_disjoint _)]; rfl
  calc ∑ i ∈ J.filter (fun i => Far b0 c i), gN G d w (range (Fintype.card V)) y i
      ≤ ∑ i ∈ J.filter (fun i => Far b0 c i), (u i + ∑ κ ∈ Ico k0 (Nat.log 2 (Fintype.card V) + 1),
          gN G d w (Ico (2 ^ κ) (2 * 2 ^ κ)) y i) := sum_le_sum fun i _ => hsplit i
    _ = ∑ i ∈ J.filter (fun i => Far b0 c i), u i +
          ∑ i ∈ J.filter (fun i => Far b0 c i), ∑ κ ∈ Ico k0 (Nat.log 2 (Fintype.card V) + 1),
            gN G d w (Ico (2 ^ κ) (2 * 2 ^ κ)) y i := sum_add_distrib
    _ ≤ ε0 / 2 + ∑ κ ∈ Ico k0 (Nat.log 2 (Fintype.card V) + 1),
          ∑ i ∈ J, gN G d w (Ico (2 ^ κ) (2 * 2 ^ κ)) y i := by
        refine add_le_add hc ?_
        rw [sum_comm]
        exact sum_le_sum fun κ _ => sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun i _ _ => gN_nonneg _ _ _ _
    _ ≤ ε0 / 2 + ∑ _κ ∈ Ico k0 (Nat.log 2 (Fintype.card V) + 1), s :=
        add_le_add le_rfl (sum_le_sum fun κ hκ => hJ.1 y κ hκ)
    _ ≤ ε0 / 2 + ((Nat.log 2 (Fintype.card V) : ℝ) + 1) * s := by
        refine add_le_add le_rfl ?_
        rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ hs0
        have : Nat.log 2 (Fintype.card V) + 1 - k0 ≤ Nat.log 2 (Fintype.card V) + 1 := by omega
        exact_mod_cast this
    _ ≤ ε0 := by linarith

/-! ### Superadditivity of distant-pair sums over a chain of intervals -/

lemma pairI_eq_filter (w : List V) (b0 R : ℕ) (J : Finset ℕ) :
    pairI G d w b0 R J = ∑ p ∈ (J ×ˢ J).filter (fun p => Far b0 p.1 p.2),
      ∑ u ∈ nbAt G w p.1, ∑ v ∈ nbAt G w p.2, greenLe G d R u v := by
  rw [pairI, sum_filter, sum_product]

lemma pairI_mono_set (w : List V) (b0 R : ℕ) {J J' : Finset ℕ} (h : J ⊆ J') :
    pairI G d w b0 R J ≤ pairI G d w b0 R J' := by
  rw [pairI_eq_filter, pairI_eq_filter]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (product_subset_product h h))
    fun _ _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => greenS_nonneg _ _ _

lemma pairI_mono_cap (w : List V) (b0 : ℕ) {R R' : ℕ} (h : R ≤ R') (J : Finset ℕ) :
    pairI G d w b0 R J ≤ pairI G d w b0 R' J := by
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  split_ifs
  · exact sum_le_sum fun u _ => sum_le_sum fun v _ => greenLe_mono h u v
  · exact le_rfl

lemma pairI_cap_eq (w : List V) (b0 : ℕ) {R R' : ℕ} (h : Fintype.card V ≤ R + 1)
    (h' : Fintype.card V ≤ R' + 1) (J : Finset ℕ) :
    pairI G d w b0 R J = pairI G d w b0 R' J := by
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split_ifs
  · exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by
      rw [greenLe_eq_green h, greenLe_eq_green h']
  · rfl

/-- Monotone sequences: `a i ≤ a j` for `i ≤ j ≤ M`. -/
lemma seq_mono {a : ℕ → ℕ} {M : ℕ} (h : ∀ k < M, a k < a (k + 1)) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ M) : a i ≤ a j := by
  induction j with
  | zero => rw [Nat.le_zero.1 hij]
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with hi | hi
    · exact (ih (by omega) (by omega)).trans (h j (by omega)).le
    · rw [show i = j + 1 by omega]

/-- **Superadditivity**: for `a 0 < a 1 < ⋯ < a M < m`, the closed intervals `[a k, a (k+1)]`
(consecutive ones share an endpoint) have distant-pair sums adding up to at most that of
`[0, m)`. -/
theorem sum_pairI_le (w : List V) (b0 R : ℕ) {a : ℕ → ℕ} {M m : ℕ}
    (hmono : ∀ k < M, a k < a (k + 1)) (hlast : a M < m) :
    ∑ k ∈ range M, pairI G d w b0 R (Icc (a k) (a (k + 1))) ≤ pairI G d w b0 R (range m) := by
  simp_rw [pairI_eq_filter]
  rw [← sum_biUnion]
  · refine sum_le_sum_of_subset_of_nonneg ?_
      fun _ _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => greenS_nonneg _ _ _
    intro p hp
    simp only [mem_biUnion, mem_range, mem_filter, mem_product, mem_Icc] at hp ⊢
    obtain ⟨k, hk, ⟨⟨h1, h2⟩, h3, h4⟩, hf⟩ := hp
    have := seq_mono hmono (i := k + 1) (j := M) (by omega) le_rfl
    exact ⟨⟨by omega, by omega⟩, hf⟩
  · intro k hk k' hk' hkk'
    rw [Function.onFun, disjoint_left]
    intro p hp hp'
    simp only [mem_filter, mem_product, mem_Icc] at hp hp'
    simp only [coe_range, Set.mem_Iio] at hk hk'
    rcases Nat.lt_or_gt_of_ne hkk' with hlt | hlt
    · have := seq_mono hmono (i := k + 1) (j := k') (by omega) (by omega)
      have hp1 : p.1 = p.2 := by omega
      rcases hp.2 with h | h <;> omega
    · have := seq_mono hmono (i := k' + 1) (j := k) (by omega) (by omega)
      have hp1 : p.1 = p.2 := by omega
      rcases hp.2 with h | h <;> omega

/-- The violation constant: `s²/(8ρ(4h + 1)β) ≥ γ · 2h` with `γ = s² d/(64 C_pt (d + 1) β)`. -/
lemma viol_const_ge {s Cpt β : ℝ} (hCpt : 0 < Cpt) (hβ : 0 < β) (hd : 1 ≤ d) (h : ℕ) :
    s ^ 2 * d / (64 * Cpt * ((d : ℝ) + 1) * β) * (2 * h) ≤
      s ^ 2 / (8 * (Cpt / ((h : ℝ) + 1) ^ 2 * (((d : ℝ) + 1) / d)) * (4 * (h : ℝ) + 1) * β) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have e : s ^ 2 / (8 * (Cpt / ((h : ℝ) + 1) ^ 2 * (((d : ℝ) + 1) / d)) * (4 * (h : ℝ) + 1) * β) =
      s ^ 2 * d * ((h : ℝ) + 1) ^ 2 / (8 * Cpt * ((d : ℝ) + 1) * (4 * h + 1) * β) := by
    field_simp
  rw [e, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have hs2 : 0 ≤ s ^ 2 * d := by positivity
  have key : (2 * (h : ℝ)) * (8 * (4 * h + 1)) ≤ ((h : ℝ) + 1) ^ 2 * 64 := by nlinarith
  have := mul_le_mul_of_nonneg_left key (mul_nonneg hs2 (show 0 ≤ Cpt * ((d : ℝ) + 1) * β by
    positivity))
  nlinarith

/-! ### Bad intervals carry potential; the greedy partition -/

/-- The potential of an index set: long dyadic distant-pair sums against `γ r`, and the short
one against `θ`. A bad interval has potential `> 1`. -/
def potential (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (w : List V) (b0 k0 : ℕ)
    (γ θ : ℝ) (J : Finset ℕ) : ℝ :=
  ∑ κ ∈ Ico k0 (Nat.log 2 (Fintype.card V) + 1),
    pairI G d w b0 (4 * 2 ^ κ) J / (γ * 2 ^ κ) + pairI G d w b0 (2 * 2 ^ k0) J / θ

section Partition

variable (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {Cpt β : ℝ} (hCpt : 0 < Cpt)
  (hpt : ∀ j x y, greenJ G d j x y ≤ Cpt / ((j : ℝ) + 1) ^ 2)
  (hβ : ∀ u, ∑ w, green G d u w ^ 2 ≤ β) (hβ0 : 0 < β) (w : List V) (b0 : ℕ)
  {s θ : ℝ} (hs : 0 < s) (hθ : 0 < θ) {k0 : ℕ} (hk0 : 1 ≤ k0)
  (hr0 : 8 * (2 * (b0 : ℝ) + 1) * ((d : ℝ) + 2) * ((d : ℝ) + 1) * Cpt / (s * d) ≤ 2 ^ (k0 - 1))
include hd hdeg hCpt hpt hβ hβ0 hs hθ hk0 hr0

/-- A dyadic violation at `κ ≥ k0` forces `pairI J (4·2^κ) > γ 2^κ`. -/
lemma pairI_gt_of_viol' {J : Finset ℕ} {y : V} {κ : ℕ} (hκ : k0 ≤ κ)
    (hv : s < ∑ i ∈ J, gN G d w (Ico (2 ^ κ) (2 * 2 ^ κ)) y i) :
    s ^ 2 * d / (64 * Cpt * ((d : ℝ) + 1) * β) * 2 ^ κ < pairI G d w b0 (4 * 2 ^ κ) J := by
  set h := 2 ^ (κ - 1) with hhdef
  have h2 : 2 ^ κ = 2 * h := by
    rw [hhdef, ← pow_succ']; congr 1; omega
  have hh : 8 * (2 * (b0 : ℝ) + 1) * ((d : ℝ) + 2) * ((d : ℝ) + 1) * Cpt / (s * d) ≤
      (h : ℝ) + 1 := by
    have : (2 : ℝ) ^ (k0 - 1) ≤ (h : ℝ) := by
      rw [hhdef]; push_cast; exact pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  rw [h2, show 2 * (2 * h) = 4 * h by ring] at hv
  have hA := pairI_gt_of_violation hd hdeg hCpt hpt hβ hβ0 w b0 J y hs hh hv
  rw [show 4 * 2 ^ κ = 8 * h by rw [h2]; ring]
  have hC := viol_const_ge (s := s) hCpt hβ0 hd h
  calc s ^ 2 * d / (64 * Cpt * ((d : ℝ) + 1) * β) * 2 ^ κ
      = s ^ 2 * d / (64 * Cpt * ((d : ℝ) + 1) * β) * (2 * h) := by
        have h2' : (2 : ℝ) ^ κ = 2 * (h : ℝ) := by exact_mod_cast h2
        rw [h2']
    _ ≤ _ := hC
    _ < _ := hA

/-- **A bad interval has potential `> 1`.** -/
lemma one_lt_potential {J : Finset ℕ} (hJ : ¬ Good G d w b0 k0 s θ J) :
    1 < potential G d w b0 k0 (s ^ 2 * d / (64 * Cpt * ((d : ℝ) + 1) * β)) θ J := by
  set γ := s ^ 2 * d / (64 * Cpt * ((d : ℝ) + 1) * β)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hγ : 0 < γ := by positivity
  have hterm : ∀ κ, 0 ≤ pairI G d w b0 (4 * 2 ^ κ) J / (γ * 2 ^ κ) := fun κ =>
    div_nonneg (pairI_nonneg _ _ _ _) (by positivity)
  unfold Good at hJ
  rw [not_and_or] at hJ
  rcases hJ with h1 | h2
  · push Not at h1
    obtain ⟨y, κ, hκ, hv⟩ := h1
    have hκ' := (mem_Ico.1 hκ).1
    have hgt := pairI_gt_of_viol' hd hdeg hCpt hpt hβ hβ0 w b0 hs hθ hk0 hr0 hκ' hv
    have h1 : 1 < pairI G d w b0 (4 * 2 ^ κ) J / (γ * 2 ^ κ) := by
      rw [one_lt_div (by positivity)]; exact hgt
    have h2 : pairI G d w b0 (4 * 2 ^ κ) J / (γ * 2 ^ κ) ≤
        ∑ κ' ∈ Ico k0 (Nat.log 2 (Fintype.card V) + 1),
          pairI G d w b0 (4 * 2 ^ κ') J / (γ * 2 ^ κ') :=
      single_le_sum (fun κ' _ => hterm κ') hκ
    have h3 : 0 ≤ pairI G d w b0 (2 * 2 ^ k0) J / θ := div_nonneg (pairI_nonneg _ _ _ _) hθ.le
    unfold potential; linarith
  · push Not at h2
    have h1 : 1 < pairI G d w b0 (2 * 2 ^ k0) J / θ := by rw [one_lt_div hθ]; exact h2
    have h3 : 0 ≤ ∑ κ' ∈ Ico k0 (Nat.log 2 (Fintype.card V) + 1),
        pairI G d w b0 (4 * 2 ^ κ') J / (γ * 2 ^ κ') := sum_nonneg fun κ' _ => hterm κ'
    unfold potential; linarith

/-- Single indices form good intervals (no distant pairs). -/
lemma good_single (a : ℕ) : Good G d w b0 k0 s θ (Ico a (a + 1)) := by
  by_contra h
  have := one_lt_potential hd hdeg hCpt hpt hβ hβ0 w b0 hs hθ hk0 hr0 h
  have hz : ∀ R, pairI G d w b0 R (Ico a (a + 1)) = 0 := by
    intro R
    rw [Nat.Ico_succ_singleton, pairI, sum_singleton, sum_singleton, if_neg]
    simp [Far]
  simp only [potential, hz, zero_div, sum_const_zero, add_zero] at this
  linarith

end Partition

/-- The short distant-pair sum is bounded through (G4) also when the cap exceeds the graph
("the largest nontrivial dyad used if a cap exceeds the graph size"). -/
lemma pairI_r0_le (w : List V) (b0 k0 : ℕ) (hk0 : 1 ≤ k0) {P : ℝ} (hP : 0 ≤ P)
    (hG4 : ∀ κ, 2 ^ κ ≤ 4 * Fintype.card V → pairSum G d b0 (4 * 2 ^ κ) w ≤ P * 2 ^ κ) :
    pairI G d w b0 (2 * 2 ^ k0) (range w.length) ≤ P * 2 ^ (k0 - 1) := by
  have e : 2 * 2 ^ k0 = 4 * 2 ^ (k0 - 1) := by
    conv_lhs => rw [show k0 = (k0 - 1) + 1 by omega]
    rw [pow_succ]; ring
  by_cases hsmall : 2 ^ (k0 - 1) ≤ 4 * Fintype.card V
  · rw [e, ← pairSum_eq_pairI]; exact_mod_cast hG4 (k0 - 1) hsmall
  · push Not at hsmall
    set n := Fintype.card V
    set κs := Nat.log 2 (4 * n)
    rcases Nat.eq_zero_or_pos n with h0 | hn
    · have hV : IsEmpty V := Fintype.card_eq_zero_iff.1 h0
      have : pairI G d w b0 (2 * 2 ^ k0) (range w.length) = 0 := by
        unfold pairI; refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
        split_ifs
        · rw [Finset.eq_empty_of_isEmpty (nbAt G w i), sum_empty]
        · rfl
      rw [this]; positivity
    have h1 : 2 ^ κs ≤ 4 * n := Nat.pow_log_le_self 2 (by omega)
    have h2 : 4 * n < 2 ^ (κs + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    rw [pairI_cap_eq (G := G) (d := d) w b0 (R' := 4 * 2 ^ κs) (by omega) (by
      rw [pow_succ] at h2; omega), ← pairSum_eq_pairI]
    calc pairSum G d b0 (4 * 2 ^ κs) w ≤ P * 2 ^ κs := hG4 κs h1
      _ ≤ P * 2 ^ (k0 - 1) := by
          refine mul_le_mul_of_nonneg_left ?_ hP
          have : 2 ^ κs ≤ 2 ^ (k0 - 1) := by omega
          exact_mod_cast this

/-- The parameters of (G5): `s = ε0/(2(log₂ n + 1))`, `θ = ε0²/(4β)`,
`γ = s² d/(64 C_pt (d + 1) β)`. -/
def g5s (n : ℕ) (ε0 : ℝ) : ℝ := ε0 / (2 * ((Nat.log 2 n : ℝ) + 1))

/-- **(G5): the common short-window partition.** Let the word `w = x_0 … x_{m−1}` obey (G4):
`Σ_{|i−j|>b0} Σ_{u∈N_i,v∈N_j} G_{≤4r}(u, v) ≤ P r` for every dyadic `r = 2^κ ≤ 4n`. Assume
the bounds of (G1) (`G_j ≤ C_pt/(1 + j)²`, row bubbles `≤ β`), `ε0 > 0`, and
`r0 = 2^{k0}` (`k0 ≥ 1`) dyadic above `16(2b0 + 1)(d + 2)(d + 1) C_pt/(s d)`. Then `[0, m)` is
partitioned into `K` consecutive intervals `[a_k, a_{k+1})` with
`K ≤ (log₂ n + 1) P/γ + P 2^{k0−1}/θ + 1`, such that on every interval and at every `y`
some center `c` has `Σ_{i ∈ I, |i − c| > b0} G(y, N_i) ≤ ε0`, i.e.
`G(y, N_{I∖D_I(y)}) ≤ ε0` for the window `D_I(y) = {i ∈ I : |i − c| ≤ b0}` of at most `2b0 + 1`
indices. -/
theorem G5 (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {Cpt β : ℝ} (hCpt : 0 < Cpt)
    (hpt : ∀ j x y, greenJ G d j x y ≤ Cpt / ((j : ℝ) + 1) ^ 2)
    (hβ : ∀ u, ∑ w, green G d u w ^ 2 ≤ β) (hβ0 : 0 < β) (w : List V) (b0 : ℕ)
    {P ε0 : ℝ} (hP : 0 ≤ P) (hε0 : 0 < ε0) {k0 : ℕ} (hk0 : 1 ≤ k0)
    (hr0 : 8 * (2 * (b0 : ℝ) + 1) * ((d : ℝ) + 2) * ((d : ℝ) + 1) * Cpt /
      (g5s (Fintype.card V) ε0 * d) ≤ 2 ^ (k0 - 1))
    (hG4 : ∀ κ, 2 ^ κ ≤ 4 * Fintype.card V → pairSum G d b0 (4 * 2 ^ κ) w ≤ P * 2 ^ κ) :
    ∃ (K : ℕ) (a : ℕ → ℕ),
      (K : ℝ) ≤ ((Nat.log 2 (Fintype.card V) : ℝ) + 1) * P /
          (g5s (Fintype.card V) ε0 ^ 2 * d / (64 * Cpt * ((d : ℝ) + 1) * β)) +
        P * 2 ^ (k0 - 1) / (ε0 ^ 2 / (4 * β)) + 1 ∧
      a 0 = 0 ∧ a K = w.length ∧ (∀ k < K, a k < a (k + 1)) ∧
      ∀ k < K, ∀ y, ∃ c, ∑ i ∈ (Ico (a k) (a (k + 1))).filter (fun i => Far b0 c i),
        gN G d w (range (Fintype.card V)) y i ≤ ε0 := by
  classical
  set n := Fintype.card V
  set m := w.length
  set s := g5s n ε0 with hsdef
  set θ := ε0 ^ 2 / (4 * β) with hθdef
  set γ := s ^ 2 * d / (64 * Cpt * ((d : ℝ) + 1) * β) with hγdef
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hs : 0 < s := by rw [hsdef, g5s]; positivity
  have hθ : 0 < θ := by positivity
  have hγ : 0 < γ := by positivity
  have hsL : ((Nat.log 2 n : ℝ) + 1) * s ≤ ε0 / 2 := by
    rw [hsdef, g5s]; field_simp; rfl
  have hβθ : β * θ ≤ ε0 ^ 2 / 4 := by rw [hθdef]; field_simp; rfl
  -- the greedy step
  let Gd : ℕ → ℕ → Prop := fun a b => Good G d w b0 k0 s θ (Ico a b)
  have hsingle : ∀ a, Gd a (a + 1) := fun a =>
    good_single hd hdeg hCpt hpt hβ hβ0 w b0 hs hθ hk0 hr0 a
  obtain ⟨nxt, hnxt⟩ : ∃ nxt : ℕ → ℕ, ∀ a < m, (a < nxt a ∧ Gd a (nxt a)) ∧ nxt a ≤ m ∧
      (nxt a < m → ¬ Gd a (nxt a + 1)) := by
    refine ⟨fun a => Nat.findGreatest (fun b => a < b ∧ Gd a b) m, fun a ha => ?_⟩
    beta_reduce
    have hsp : a < Nat.findGreatest (fun b => a < b ∧ Gd a b) m ∧
        Gd a (Nat.findGreatest (fun b => a < b ∧ Gd a b) m) :=
      Nat.findGreatest_spec (P := fun b => a < b ∧ Gd a b) (m := a + 1) (by omega)
        ⟨by omega, hsingle a⟩
    refine ⟨hsp, Nat.findGreatest_le m, fun hlt hg => ?_⟩
    exact Nat.findGreatest_is_greatest (P := fun b => a < b ∧ Gd a b) (Nat.lt_succ_self _)
      (by omega) ⟨by omega, hg⟩
  have hn1 : ∀ a < m, a < nxt a ∧ Gd a (nxt a) := fun a ha => (hnxt a ha).1
  have hn2 : ∀ a < m, nxt a ≤ m := fun a ha => (hnxt a ha).2.1
  have hn3 : ∀ a < m, nxt a < m → ¬ Gd a (nxt a + 1) := fun a ha => (hnxt a ha).2.2
  let seq : ℕ → ℕ := fun k => Nat.rec (motive := fun _ => ℕ) 0
    (fun _ a => if a < m then nxt a else a) k
  have hseq0 : seq 0 = 0 := rfl
  have hseqs : ∀ k : ℕ, seq (k + 1) = if (seq k : ℕ) < m then nxt (seq k) else seq k :=
    fun k => rfl
  have hle : ∀ k, seq k ≤ m := by
    intro k; induction k with
    | zero => rw [hseq0]; exact Nat.zero_le _
    | succ k ih =>
      rw [hseqs]
      split_ifs with hk
      · exact hn2 _ hk
      · exact ih
  have hge : ∀ k, min k m ≤ seq k := by
    intro k; induction k with
    | zero => simp [hseq0]
    | succ k ih =>
      rw [hseqs]
      split_ifs with hk
      · have := (hn1 _ hk).1; omega
      · have := hle k; omega
  have hex : ∃ k, seq k = m := ⟨m, le_antisymm (hle m) (by have := hge m; simpa using this)⟩
  set K := Nat.find hex
  have hK : seq K = m := Nat.find_spec hex
  have hbelow : ∀ k < K, seq k < m := fun k hk =>
    lt_of_le_of_ne (hle k) (Nat.find_min hex hk)
  have hstep : ∀ k < K, seq k < seq (k + 1) ∧ Gd (seq k) (seq (k + 1)) := by
    intro k hk
    rw [hseqs, if_pos (hbelow k hk)]
    exact hn1 _ (hbelow k hk)
  refine ⟨K, seq, ?_, hseq0, hK, fun k hk => (hstep k hk).1, fun k hk y => ?_⟩
  swap
  · exact good_window hβ w b0 k0 hε0 hsL hs.le hβθ _ (hstep k hk).2 y
  -- counting the intervals
  set Bnd := ((Nat.log 2 n : ℝ) + 1) * P / γ + P * 2 ^ (k0 - 1) / θ
  have hBnd : 0 ≤ Bnd := by positivity
  rcases Nat.lt_or_ge K 2 with hK2 | hK2
  · have : (K : ℝ) ≤ 1 := by exact_mod_cast (by omega : K ≤ 1)
    linarith
  set M := K - 1
  have hMK : M + 1 = K := by omega
  have hbad : ∀ k < M, ¬ Good G d w b0 k0 s θ (Icc (seq k) (seq (k + 1))) := by
    intro k hk
    have h1 := hbelow (k + 1) (by omega)
    have h2 : nxt (seq k) = seq (k + 1) := by rw [hseqs, if_pos (hbelow k (by omega))]
    have := hn3 (seq k) (hbelow k (by omega)) (by rw [h2]; exact h1)
    rw [h2] at this
    rwa [show Icc (seq k) (seq (k + 1)) = Ico (seq k) (seq (k + 1) + 1) from rfl]
  have hpot : ∀ k < M, 1 < potential G d w b0 k0 γ θ (Icc (seq k) (seq (k + 1))) :=
    fun k hk => one_lt_potential hd hdeg hCpt hpt hβ hβ0 w b0 hs hθ hk0 hr0 (hbad k hk)
  have hmono : ∀ k < M, seq k < seq (k + 1) := fun k hk => (hstep k (by omega)).1
  have hlastM : seq M < m := hbelow M (by omega)
  have hsum : ∑ k ∈ range M, potential G d w b0 k0 γ θ (Icc (seq k) (seq (k + 1))) ≤ Bnd := by
    unfold potential
    rw [sum_add_distrib, sum_comm, ← sum_div]
    refine add_le_add ?_ ?_
    · calc ∑ κ ∈ Ico k0 (Nat.log 2 n + 1), ∑ k ∈ range M,
            pairI G d w b0 (4 * 2 ^ κ) (Icc (seq k) (seq (k + 1))) / (γ * 2 ^ κ)
          ≤ ∑ κ ∈ Ico k0 (Nat.log 2 n + 1), P / γ := by
            refine sum_le_sum fun κ hκ => ?_
            rw [← sum_div]
            have hκn : 2 ^ κ ≤ 4 * n := by
              have h1 : 2 ^ κ ≤ 2 ^ Nat.log 2 n :=
                Nat.pow_le_pow_right (by norm_num) (by have := (mem_Ico.1 hκ).2; omega)
              have h2 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by
                intro h0; have := (mem_Ico.1 hκ); simp [h0] at this; omega)
              omega
            have hsup := sum_pairI_le (G := G) (d := d) w b0 (4 * 2 ^ κ) hmono hlastM
            have hg4 := hG4 κ hκn
            rw [pairSum_eq_pairI] at hg4
            rw [div_le_div_iff₀ (by positivity) hγ]
            have : (∑ k ∈ range M, pairI G d w b0 (4 * 2 ^ κ) (Icc (seq k) (seq (k + 1)))) * γ ≤
                P * 2 ^ κ * γ := mul_le_mul_of_nonneg_right (hsup.trans hg4) hγ.le
            nlinarith
        _ = (Nat.log 2 n + 1 - k0 : ℕ) * (P / γ) := by rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
        _ ≤ ((Nat.log 2 n : ℝ) + 1) * P / γ := by
            rw [mul_div_assoc]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have : Nat.log 2 n + 1 - k0 ≤ Nat.log 2 n + 1 := by omega
            exact_mod_cast this
    · refine div_le_div_of_nonneg_right ?_ hθ.le
      exact (sum_pairI_le (G := G) (d := d) w b0 _ hmono hlastM).trans
        (pairI_r0_le w b0 k0 hk0 hP hG4)
  have hlt : (M : ℝ) < Bnd := by
    have hMpos : (range M).Nonempty := ⟨0, by rw [mem_range]; omega⟩
    have := sum_lt_sum_of_nonempty hMpos (fun k hk => hpot k (mem_range.1 hk))
    simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at this
    linarith
  have : (K : ℝ) = M + 1 := by rw [← hMK]; push_cast; ring
  linarith

end CriticalCounting.HardCore.Geometry
