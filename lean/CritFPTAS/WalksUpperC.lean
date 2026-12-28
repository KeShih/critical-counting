import CritFPTAS.WalksUpperB

/-!
# The decreasing-index count (green.tex proof of `lem:upperflow`, last two paragraphs)

Source: `paper/parts/green.tex` lines 192–197: "Call an index `i` decreasing if some `i<j<T`
with `j-i ≤ 4r_i` has `R_j < R_i/8`. In that case `X_j` lies in the set `{h > e^{-R_i/4}}`, which
has size at most `B e^{R_i/2}`. The expected number of decreasing indices from `S_R` is at most
`C_d e^{1-R}(4r+1) B e^{R/2}` … After division by `r` these estimates sum to a constant on
`R ≥ 4 log(B+2)`. On smaller scales at most `4r` indices per scale contribute …, giving at most
`C log(B+2)` in all. Finally take the first contributing index `i` that is not decreasing … this
part costs at most `32`."

Indices of the display are its live suffixes `τ` (launch prefixes); `τ` contributes when
`|P| < |τ| + 4r(τ)`.

* `launch_le_disp`: `π(τ) - Σ_{l ⊒ τ, |l| = |τ|+N} π(l) ≤ Pr(τ ⊑ P, |P| < |τ| + N)`;
* `cnt_le` (pathwise): `Σ_{τ contributing} 1/r(τ) ≤ 4(R_* + 1) + 32 + Σ_{τ large} dsum(τ)/r(τ)`,
  where `dsum` counts the witnesses of "decreasing";
* `dec_expect`: `E Σ_{τ large} dsum(τ)/r(τ) ≤ Σ_{R ≥ R_*} 8 e B e^{-3R/4}`
  (domination by the unrestricted walk, column sums of `W_R`, `|{h > e^{-R/8}}| ≤ B e^{R/4}`);
* `sum_launch_div_le`: `Σ_τ (π(τ) - Σ_{|l| = |τ|+4r(τ)} π(l))/r(τ) ≤ 16 log(B+2) + 36 + 40 e`.
-/

namespace CritFPTAS
namespace Walks

open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

variable (G) in
/-- Class of the head of a launch prefix. -/
noncomputable def kT (d : ℕ) (a : V) (τ : List V) : ℕ := kOf (G := G) (d := d) a τ

variable (G) in
/-- `r = D₀ R` of a launch prefix. -/
noncomputable def rT (d : ℕ) (a : V) (D₀ : ℕ) (τ : List V) : ℕ := rr D₀ (kT G d a τ)

variable (G) in
/-- Vertices of much larger visitation probability than class `k`: `R(w) < 2^k/8`. -/
noncomputable def Hset (d : ℕ) (a : V) (k : ℕ) : Finset V :=
  Finset.univ.filter (fun w => 0 < visit G d a w ∧ scaleIdx (visit G d a w) + 3 < k)

variable (G) in
/-- Witnesses that the launch `τ` of the display `l` is decreasing. -/
noncomputable def dsum (d : ℕ) (a : V) (D₀ : ℕ) (l τ : List V) : ℝ :=
  ∑ ρ ∈ liveSet G a, if τ <:+ ρ ∧ ρ <:+ l ∧ ρ ≠ τ ∧ ρ.length ≤ τ.length + 4 * rT G d a D₀ τ ∧
    ρ.headD a ∈ Hset G d a (kT G d a τ) then (1 : ℝ) else 0

lemma kT_eq {d : ℕ} {a x : V} {τ : List V} (hh : τ.head? = some x) :
    kT G d a τ = scaleIdx (visit G d a x) := by
  unfold kT kOf; rw [List.headD_eq_head?_getD, hh]; rfl

omit [Fintype V] [DecidableEq V] in
lemma liveWt_pos {d : ℕ} (hd : 1 ≤ d) (l : List V) : 0 < liveWt d l := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  unfold liveWt; split_ifs <;> positivity

lemma visit_pos_of_live {d : ℕ} (hd : 1 ≤ d) {a : V} {τ : List V} (hτ : IsLive G a τ) :
    0 < visit G d a (τ.headD a) := by
  obtain ⟨x, t, rfl⟩ := List.exists_cons_of_ne_nil (live_ne_nil hτ)
  unfold visit
  have hmem : x :: t ∈ (liveSet G a).filter (fun l => l.head? = some ((x :: t).headD a)) :=
    Finset.mem_filter.2 ⟨(mem_liveSet G).2 hτ, by simp⟩
  exact lt_of_lt_of_le (liveWt_pos hd _)
    (Finset.single_le_sum (fun l _ => liveWt_nonneg d l) hmem)

lemma rT_pos {d : ℕ} {a : V} {D₀ : ℕ} (hD : 1 ≤ D₀) (τ : List V) :
    (0 : ℝ) < rT G d a D₀ τ := by
  have := one_le_rr hD (kT G d a τ)
  unfold rT; exact_mod_cast this

omit [Fintype V] [DecidableEq V] in
lemma suffix_eq_of_length {l τ₁ τ₂ : List V} (h1 : τ₁ <:+ l) (h2 : τ₂ <:+ l)
    (h : τ₁.length = τ₂.length) : τ₁ = τ₂ := by
  rw [List.suffix_iff_eq_drop] at h1 h2; rw [h1, h2, h]

omit [Fintype V] [DecidableEq V] in
lemma card_suffixes_le {l : List V} (S : Finset (List V)) (hS : ∀ τ ∈ S, τ <:+ l) (lo n : ℕ)
    (hlen : ∀ τ ∈ S, lo ≤ τ.length ∧ τ.length < lo + n) : S.card ≤ n := by
  have := Finset.card_le_card_of_injOn List.length (t := Finset.Ico lo (lo + n))
    (fun τ hτ => by
      simp only [Finset.coe_Ico, Set.mem_Ico]; exact hlen τ hτ)
    (fun τ₁ h1 τ₂ h2 h => suffix_eq_of_length (hS τ₁ h1) (hS τ₂ h2) h)
  simpa using this

/-! ### From the failing mass of a launch to the display -/

/-- `π(τ) - Σ_{l ⊒ τ, |l| = |τ|+N} π(l) ≤ Σ_{l ⊒ τ, |l| < |τ|+N} Pr(P = l)`. -/
lemma launch_le_disp {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {a : V}
    {τ : List V} (hτ : IsLive G a τ) (N : ℕ) :
    liveWt d τ - ∑ l ∈ levSet G a τ N, liveWt d l ≤
      ∑ l ∈ liveSet G a, (if τ <:+ l ∧ l.length < τ.length + N then disp G d l else 0) := by
  have h1 := sum_disp_ext (G := G) (d := d) a τ hτ
  have hsplit := Finset.sum_filter_add_sum_filter_not ((liveSet G a).filter (fun l => τ <:+ l))
    (fun l => l.length < τ.length + N) (disp G d)
  rw [h1, Finset.filter_filter, Finset.filter_filter] at hsplit
  have hcov : (liveSet G a).filter (fun l => τ <:+ l ∧ ¬ l.length < τ.length + N) ⊆
      (levSet G a τ N).biUnion (fun ρ => (liveSet G a).filter (fun l => ρ <:+ l)) := by
    intro l hl
    simp only [Finset.mem_filter, mem_liveSet] at hl
    obtain ⟨hll, hs, hlen⟩ := hl
    set ρ := l.drop (l.length - (τ.length + N)) with hρ
    have hρs : ρ <:+ l := List.drop_suffix _ _
    have hρlen : ρ.length = τ.length + N := by rw [hρ, List.length_drop]; omega
    have hρne : ρ ≠ [] := by
      intro h0; rw [h0] at hρlen
      have := List.length_pos_iff.2 (live_ne_nil hτ); simp at hρlen; omega
    refine Finset.mem_biUnion.2 ⟨ρ, mem_levSet.2 ⟨live_of_suffix hll hρs hρne,
      List.suffix_of_suffix_length_le hs hρs (by omega), hρlen⟩, ?_⟩
    exact Finset.mem_filter.2 ⟨(mem_liveSet G).2 hll, hρs⟩
  have hbig : ∑ l ∈ (liveSet G a).filter (fun l => τ <:+ l ∧ ¬ l.length < τ.length + N),
      disp G d l ≤ ∑ l ∈ levSet G a τ N, liveWt d l := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hcov fun l hl _ => ?_).trans ?_
    · obtain ⟨ρ, -, hl'⟩ := Finset.mem_biUnion.1 hl
      exact disp_nonneg a hd hdeg (Finset.mem_filter.1 hl').1
    have hmax : ∀ s : Finset (List V), (∀ l ∈ s, l ∈ liveSet G a) →
        ∑ l ∈ s, disp G d l = ∑ l ∈ s, max (disp G d l) 0 := fun s hs =>
      Finset.sum_congr rfl fun l hl => (max_eq_left (disp_nonneg a hd hdeg (hs l hl))).symm
    rw [hmax _ fun l hl => by
      obtain ⟨ρ, -, hl'⟩ := Finset.mem_biUnion.1 hl; exact (Finset.mem_filter.1 hl').1]
    refine (sum_biUnion_le_of_nonneg _ _ _ fun l => le_max_right _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    rw [← hmax _ fun l hl => (Finset.mem_filter.1 hl).1]
    exact sum_disp_ext (G := G) (d := d) a ρ (mem_levSet.1 hρ).1
  rw [← Finset.sum_filter]
  linarith

/-! ### The pathwise count -/

/-- **Pathwise count of contributing launches** (green.tex: small scales cost `≤ 4` each, the
first non-decreasing large launch and everything after it cost `≤ 32`). -/
lemma cnt_le {d : ℕ} (hd : 1 ≤ d) {a : V} {D₀ : ℕ} (hD : 1 ≤ D₀) (l : List V)
    {Rs : ℝ} (hRs : 0 ≤ Rs) :
    ∑ τ ∈ liveSet G a, (if τ <:+ l ∧ l.length < τ.length + 4 * rT G d a D₀ τ then
      1 / (rT G d a D₀ τ : ℝ) else 0) ≤
      4 * (Rs + 1) + 32 + ∑ τ ∈ liveSet G a, (if τ <:+ l ∧ ¬ (2 : ℝ) ^ kT G d a τ < Rs then
        dsum G d a D₀ l τ / rT G d a D₀ τ else 0) := by
  classical
  have hr := fun τ => rT_pos (G := G) (d := d) (a := a) hD τ
  set C := (liveSet G a).filter
    (fun τ => τ <:+ l ∧ l.length < τ.length + 4 * rT G d a D₀ τ) with hC
  rw [← Finset.sum_filter]
  rw [← Finset.sum_filter_add_sum_filter_not C (fun τ => (2 : ℝ) ^ kT G d a τ < Rs)]
  set Cb := C.filter (fun τ => ¬ (2 : ℝ) ^ kT G d a τ < Rs) with hCb
  rw [← Finset.sum_filter_add_sum_filter_not Cb (fun τ => ∃ ρ ∈ liveSet G a, τ <:+ ρ ∧ ρ <:+ l ∧
    ρ ≠ τ ∧ ρ.length ≤ τ.length + 4 * rT G d a D₀ τ ∧ ρ.headD a ∈ Hset G d a (kT G d a τ))]
  have hdsum0 : ∀ τ, 0 ≤ dsum G d a D₀ l τ := fun τ =>
    Finset.sum_nonneg fun ρ _ => by split_ifs <;> norm_num
  -- small scales
  have hsmall : ∑ τ ∈ C.filter (fun τ => (2 : ℝ) ^ kT G d a τ < Rs), 1 / (rT G d a D₀ τ : ℝ) ≤
      4 * (Rs + 1) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := kT G d a) (t := Finset.range ⌈Rs⌉₊)]
    · calc ∑ k ∈ Finset.range ⌈Rs⌉₊, ∑ τ ∈ (C.filter (fun τ => (2 : ℝ) ^ kT G d a τ < Rs)).filter
            (fun τ => kT G d a τ = k), 1 / (rT G d a D₀ τ : ℝ)
          ≤ ∑ _k ∈ Finset.range ⌈Rs⌉₊, (4 : ℝ) := Finset.sum_le_sum fun k _ => by
            set S := (C.filter (fun τ => (2 : ℝ) ^ kT G d a τ < Rs)).filter
              (fun τ => kT G d a τ = k)
            have hrk : ∀ τ ∈ S, rT G d a D₀ τ = rr D₀ k := fun τ hτ => by
              unfold rT; rw [(Finset.mem_filter.1 hτ).2]
            have hcard : S.card ≤ 4 * rr D₀ k := by
              refine card_suffixes_le (l := l) S (fun τ hτ => ?_) (l.length + 1 - 4 * rr D₀ k)
                (4 * rr D₀ k) fun τ hτ => ?_
              · exact (Finset.mem_filter.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hτ).1).1).2.1
              · have h1 := (Finset.mem_filter.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hτ).1).1).2
                have h2 := h1.1.length_le
                rw [hrk τ hτ] at h1
                omega
            have hrk0 : (0 : ℝ) < rr D₀ k := by exact_mod_cast one_le_rr hD k
            calc ∑ τ ∈ S, 1 / (rT G d a D₀ τ : ℝ) = ∑ _τ ∈ S, 1 / (rr D₀ k : ℝ) :=
                  Finset.sum_congr rfl fun τ hτ => by rw [hrk τ hτ]
              _ = S.card * (1 / (rr D₀ k : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (4 * rr D₀ k : ℕ) * (1 / (rr D₀ k : ℝ)) :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
              _ = 4 := by push_cast; field_simp
        _ = 4 * ⌈Rs⌉₊ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
        _ ≤ 4 * (Rs + 1) := by
            have := Nat.ceil_lt_add_one hRs
            linarith
    · intro τ hτ
      have h := (Finset.mem_filter.1 hτ).2
      rw [Finset.mem_range, Nat.lt_ceil]
      have : ((kT G d a τ : ℕ) : ℝ) < (2 : ℝ) ^ kT G d a τ := by
        exact_mod_cast Nat.lt_two_pow_self
      linarith
  -- decreasing large launches
  have hdec : ∑ τ ∈ Cb.filter (fun τ => ∃ ρ ∈ liveSet G a, τ <:+ ρ ∧ ρ <:+ l ∧
      ρ ≠ τ ∧ ρ.length ≤ τ.length + 4 * rT G d a D₀ τ ∧ ρ.headD a ∈ Hset G d a (kT G d a τ)),
      1 / (rT G d a D₀ τ : ℝ) ≤
      ∑ τ ∈ liveSet G a, (if τ <:+ l ∧ ¬ (2 : ℝ) ^ kT G d a τ < Rs then
        dsum G d a D₀ l τ / rT G d a D₀ τ else 0) := by
    refine le_trans (Finset.sum_le_sum fun τ hτ => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (fun τ hτ =>
        (Finset.mem_filter.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hτ).1).1).1)
        fun τ _ _ => by
          split_ifs
          · exact div_nonneg (hdsum0 τ) (hr τ).le
          · exact le_rfl)
    obtain ⟨hτCb, ρ, hρ, hcond⟩ := Finset.mem_filter.1 hτ
    have hτC := (Finset.mem_filter.1 hτCb)
    rw [if_pos ⟨(Finset.mem_filter.1 hτC.1).2.1, hτC.2⟩]
    have h1 : 1 ≤ dsum G d a D₀ l τ := by
      unfold dsum
      have := Finset.single_le_sum (f := fun ρ => if τ <:+ ρ ∧ ρ <:+ l ∧ ρ ≠ τ ∧
        ρ.length ≤ τ.length + 4 * rT G d a D₀ τ ∧ ρ.headD a ∈ Hset G d a (kT G d a τ)
          then (1 : ℝ) else 0) (fun ρ _ => by split_ifs <;> norm_num) hρ
      simp only [if_pos hcond] at this
      exact this
    exact div_le_div_of_nonneg_right h1 (hr τ).le
  -- the first non-decreasing large launch and everything after it
  have hnd : ∑ τ ∈ Cb.filter (fun τ => ¬ ∃ ρ ∈ liveSet G a, τ <:+ ρ ∧ ρ <:+ l ∧
      ρ ≠ τ ∧ ρ.length ≤ τ.length + 4 * rT G d a D₀ τ ∧ ρ.headD a ∈ Hset G d a (kT G d a τ)),
      1 / (rT G d a D₀ τ : ℝ) ≤ 32 := by
    set N := Cb.filter (fun τ => ¬ ∃ ρ ∈ liveSet G a, τ <:+ ρ ∧ ρ <:+ l ∧
      ρ ≠ τ ∧ ρ.length ≤ τ.length + 4 * rT G d a D₀ τ ∧ ρ.headD a ∈ Hset G d a (kT G d a τ))
    rcases N.eq_empty_or_nonempty with h | hne
    · rw [h, Finset.sum_empty]; norm_num
    obtain ⟨τ₀, h₀, hmin⟩ := N.exists_min_image List.length hne
    obtain ⟨hτ₀Cb, hnot⟩ := Finset.mem_filter.1 h₀
    have hτ₀C := (Finset.mem_filter.1 hτ₀Cb).1
    obtain ⟨hτ₀L, hτ₀l, hτ₀len⟩ := Finset.mem_filter.1 hτ₀C
    set r₀ := rT G d a D₀ τ₀ with hr₀
    set S₀ := C.filter (fun τ => τ₀ <:+ τ)
    have hNS : N ⊆ S₀ := by
      intro τ hτ
      have hτC := (Finset.mem_filter.1 (Finset.mem_filter.1 hτ).1).1
      refine Finset.mem_filter.2 ⟨hτC, ?_⟩
      exact List.suffix_of_suffix_length_le hτ₀l (Finset.mem_filter.1 hτC).2.1 (hmin τ hτ)
    have hbound : ∀ τ ∈ S₀, 1 / (rT G d a D₀ τ : ℝ) ≤ 8 / r₀ := by
      intro τ hτ
      obtain ⟨hτC, hsuf⟩ := Finset.mem_filter.1 hτ
      obtain ⟨hτL, hτl, -⟩ := Finset.mem_filter.1 hτC
      have hr0 : (0 : ℝ) < r₀ := hr τ₀
      by_cases he : τ = τ₀
      · rw [he, ← hr₀]
        exact div_le_div_of_nonneg_right (by norm_num) hr0.le
      · have hk : kT G d a τ₀ ≤ kT G d a τ + 3 := by
          by_contra hlt
          push Not at hlt
          apply hnot
          refine ⟨τ, hτL, hsuf, hτl, he, ?_, ?_⟩
          · have := hτl.length_le; omega
          · simp only [Hset, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨visit_pos_of_live hd ((mem_liveSet G).1 hτL), ?_⟩
            have : kT G d a τ = scaleIdx (visit G d a (τ.headD a)) := rfl
            omega
        have h8 : (r₀ : ℝ) ≤ 8 * rT G d a D₀ τ := by
          have : r₀ ≤ 8 * rT G d a D₀ τ := by
            simp only [hr₀, rT, rr]
            calc D₀ * 2 ^ kT G d a τ₀ ≤ D₀ * 2 ^ (kT G d a τ + 3) :=
                  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hk)
              _ = 8 * (D₀ * 2 ^ kT G d a τ) := by ring
          exact_mod_cast this
        rw [div_le_div_iff₀ (hr τ) hr0]
        linarith
    have hcard : S₀.card ≤ 4 * r₀ := by
      refine card_suffixes_le (l := l) S₀ (fun τ hτ =>
        (Finset.mem_filter.1 (Finset.mem_filter.1 hτ).1).2.1) τ₀.length (4 * r₀) fun τ hτ => ?_
      obtain ⟨hτC, hsuf⟩ := Finset.mem_filter.1 hτ
      have h1 := hsuf.length_le
      have h2 := (Finset.mem_filter.1 hτC).2.1.length_le
      omega
    have hr0 : (0 : ℝ) < r₀ := hr τ₀
    calc ∑ τ ∈ N, 1 / (rT G d a D₀ τ : ℝ) ≤ ∑ τ ∈ S₀, 1 / (rT G d a D₀ τ : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hNS fun τ _ _ => (one_div_pos.2 (hr τ)).le
      _ ≤ ∑ _τ ∈ S₀, 8 / (r₀ : ℝ) := Finset.sum_le_sum hbound
      _ = S₀.card * (8 / (r₀ : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 * r₀ : ℕ) * (8 / (r₀ : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = 32 := by push_cast; field_simp; ring
  linarith

/-! ### Expected number of decreasing launches -/

/-- `|{w : R(w) < R/8}| ≤ B e^{R/4}` (Markov on `Σ h²`). -/
lemma card_Hset_le {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (a : V) (k : ℕ) :
    ((Hset G d a k).card : ℝ) ≤ (∑ v, visit G d a v ^ 2) * Real.exp (2 ^ k / 4) := by
  have hpt : ∀ w ∈ Hset G d a k, Real.exp (-(2 ^ k / 4)) ≤ visit G d a w ^ 2 := by
    intro w hw
    simp only [Hset, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    obtain ⟨hpos, hk⟩ := hw
    have hb := (scaleIdx_bounds hpos (visit_le_one hd hdeg a w)).1
    have h2 : (2 : ℝ) * 2 ^ scaleIdx (visit G d a w) ≤ 2 ^ k / 8 := by
      have : 2 ^ (scaleIdx (visit G d a w) + 4) ≤ 2 ^ k :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have h' : ((2 : ℕ) : ℝ) ^ (scaleIdx (visit G d a w) + 4) ≤ ((2 : ℕ) : ℝ) ^ k := by
        exact_mod_cast this
      push_cast at h'
      rw [pow_add] at h'
      linarith
    have h3 : Real.exp (-(2 ^ k / 8)) < visit G d a w :=
      lt_of_le_of_lt (Real.exp_le_exp.2 (by linarith)) hb
    have h4 : Real.exp (-(2 ^ k / 4)) = Real.exp (-(2 ^ k / 8)) ^ 2 := by
      rw [← Real.exp_nat_mul]; ring_nf
    rw [h4]
    exact pow_le_pow_left₀ (Real.exp_pos _).le h3.le 2
  have h1 : ((Hset G d a k).card : ℝ) * Real.exp (-(2 ^ k / 4)) ≤ ∑ v, visit G d a v ^ 2 := by
    calc ((Hset G d a k).card : ℝ) * Real.exp (-(2 ^ k / 4))
        = ∑ _w ∈ Hset G d a k, Real.exp (-(2 ^ k / 4)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ w ∈ Hset G d a k, visit G d a w ^ 2 := Finset.sum_le_sum hpt
      _ ≤ ∑ v, visit G d a v ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  have he : Real.exp (-(2 ^ k / 4)) * Real.exp (2 ^ k / 4) = 1 := by
    rw [← Real.exp_add]; simp
  calc ((Hset G d a k).card : ℝ) = ((Hset G d a k).card : ℝ) * Real.exp (-(2 ^ k / 4)) *
        Real.exp (2 ^ k / 4) := by rw [mul_assoc, he, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le

/-- Column sums of `W_R`: `Σ_v W_R(v,w) = 4r+1`. -/
lemma sum_Wmat_col {d : ℕ} (hd : 1 ≤ d) (σ : SlotLabel G d) (D₀ k : ℕ) (w : V) :
    ∑ v, Wmat σ D₀ k v w = 4 * rr D₀ k + 1 := by
  simp only [Wmat_symm σ D₀ k _ w]
  unfold Wmat
  rw [Finset.sum_comm]
  simp only [walkP_sum σ hd, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  push_cast; ring

/-- Domination for the decreasing witnesses of one launch. -/
lemma witness_le {d : ℕ} (hd : 1 ≤ d) (σ : SlotLabel G d) {a : V} (D₀ : ℕ) {τ : List V}
    (hτ : IsLive G a τ) :
    ∑ ρ ∈ liveSet G a, (if τ <:+ ρ ∧ ρ ≠ τ ∧ ρ.length ≤ τ.length + 4 * rT G d a D₀ τ ∧
      ρ.headD a ∈ Hset G d a (kT G d a τ) then liveWt d ρ else 0) ≤
      (1 + 1 / (d : ℝ)) * liveWt d τ *
        ∑ w ∈ Hset G d a (kT G d a τ), Wmat σ D₀ (kT G d a τ) (τ.headD a) w := by
  classical
  set r := rT G d a D₀ τ with hr
  set H := Hset G d a (kT G d a τ)
  set x := τ.headD a with hx
  have hh : τ.head? = some x := by
    obtain ⟨y, t, rfl⟩ := List.exists_cons_of_ne_nil (live_ne_nil hτ); simp [hx]
  rw [← Finset.sum_filter]
  have hcov : (liveSet G a).filter (fun ρ => τ <:+ ρ ∧ ρ ≠ τ ∧ ρ.length ≤ τ.length + 4 * r ∧
      ρ.headD a ∈ H) ⊆ ((Finset.Icc 1 (4 * r)) ×ˢ H).biUnion
        (fun mw => (levSet G a τ mw.1).filter (fun ρ => ρ.head? = some mw.2)) := by
    intro ρ hρ
    simp only [Finset.mem_filter, mem_liveSet] at hρ
    obtain ⟨hρl, hs, hne, hlen, hH⟩ := hρ
    have hlt : τ.length < ρ.length := by
      rcases Nat.lt_or_ge τ.length ρ.length with h | h
      · exact h
      · exact absurd (hs.eq_of_length (le_antisymm hs.length_le h)).symm hne
    refine Finset.mem_biUnion.2 ⟨(ρ.length - τ.length, ρ.headD a), ?_, ?_⟩
    · rw [Finset.mem_product, Finset.mem_Icc]; exact ⟨⟨by omega, by omega⟩, hH⟩
    · refine Finset.mem_filter.2 ⟨mem_levSet.2 ⟨hρl, hs, by omega⟩, ?_⟩
      obtain ⟨y, t, rfl⟩ := List.exists_cons_of_ne_nil (live_ne_nil hρl); simp
  refine (Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ => liveWt_nonneg d _).trans ?_
  refine (sum_biUnion_le_of_nonneg _ _ _ fun _ => liveWt_nonneg d _).trans ?_
  rw [Finset.sum_product]
  calc ∑ m ∈ Finset.Icc 1 (4 * r), ∑ w ∈ H, ∑ ρ ∈ (levSet G a τ m).filter
        (fun ρ => ρ.head? = some w), liveWt d ρ
      ≤ ∑ m ∈ Finset.Icc 1 (4 * r), ∑ w ∈ H, (1 + 1 / (d : ℝ)) * liveWt d τ * walkP σ m x w :=
        Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun w _ =>
          ext_head_le σ hd hτ hh (Finset.mem_Icc.1 hm).1 w
    _ = (1 + 1 / (d : ℝ)) * liveWt d τ * ∑ w ∈ H, ∑ m ∈ Finset.Icc 1 (4 * r), walkP σ m x w := by
        rw [Finset.sum_comm, Finset.mul_sum]
        exact Finset.sum_congr rfl fun w _ => by rw [Finset.mul_sum]
    _ ≤ (1 + 1 / (d : ℝ)) * liveWt d τ * ∑ w ∈ H, Wmat σ D₀ (kT G d a τ) x w := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => ?_)
          (mul_nonneg (by positivity) (liveWt_nonneg d τ))
        unfold Wmat
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_)
          fun m _ _ => walkP_nonneg σ hd m x w
        rw [Finset.mem_Icc] at hm; rw [Finset.mem_range]
        have : r = rr D₀ (kT G d a τ) := rfl
        omega

/-- **Expected decreasing launches** (green.tex: "sum the probabilities of visiting `v ∈ S_R`,
each at most `e^{1-R}`, times the unrestricted visitation bounds `(1+1/d) W_R(v,w)` to the indicated
set, and use the column sums of `W_R`"). -/
lemma dec_expect {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (σ : SlotLabel G d)
    (a : V) {D₀ : ℕ} (hD : 1 ≤ D₀) (Rs : ℝ) :
    ∑ l ∈ liveSet G a, disp G d l * ∑ τ ∈ liveSet G a,
      (if τ <:+ l ∧ ¬ (2 : ℝ) ^ kT G d a τ < Rs then dsum G d a D₀ l τ / rT G d a D₀ τ else 0) ≤
      ∑ k ∈ Finset.univ.image (fun v => scaleIdx (visit G d a v)),
        (if Rs ≤ 2 ^ k then 8 * Real.exp 1 * (∑ v, visit G d a v ^ 2) *
          Real.exp (-(3 / 4 * 2 ^ k)) else 0) := by
  classical
  have hd1 : 1 ≤ d := by omega
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hr := fun τ => rT_pos (G := G) (d := d) (a := a) hD τ
  set B := ∑ v, visit G d a v ^ 2 with hB
  set big : List V → Prop := fun τ => ¬ (2 : ℝ) ^ kT G d a τ < Rs with hbig
  set c' : List V → List V → Prop := fun τ ρ => τ <:+ ρ ∧ ρ ≠ τ ∧
    ρ.length ≤ τ.length + 4 * rT G d a D₀ τ ∧ ρ.headD a ∈ Hset G d a (kT G d a τ) with hc'
  -- (s1) swap to the launch and the witness prefix
  have hX : ∀ l τ, (if τ <:+ l ∧ big τ then dsum G d a D₀ l τ / rT G d a D₀ τ else 0) =
      ∑ ρ ∈ liveSet G a, (if big τ ∧ c' τ ρ then
        (if ρ <:+ l then 1 / (rT G d a D₀ τ : ℝ) else 0) else 0) := by
    intro l τ
    by_cases h : τ <:+ l ∧ big τ
    · rw [if_pos h, dsum, Finset.sum_div]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      by_cases hc : c' τ ρ
      · obtain ⟨h1, h2, h3, h4⟩ := hc
        by_cases hρl : ρ <:+ l
        · rw [if_pos ⟨h1, hρl, h2, h3, h4⟩, if_pos ⟨h.2, h1, h2, h3, h4⟩, if_pos hρl]
        · rw [if_neg (fun hh => hρl hh.2.1), if_pos ⟨h.2, h1, h2, h3, h4⟩, if_neg hρl, zero_div]
      · rw [if_neg (fun hh => hc ⟨hh.1, hh.2.2.1, hh.2.2.2.1, hh.2.2.2.2⟩),
          if_neg (fun hh => hc hh.2), zero_div]
    · rw [if_neg h]
      refine (Finset.sum_eq_zero fun ρ _ => ?_).symm
      by_cases hc : big τ ∧ c' τ ρ
      · rw [if_pos hc, if_neg]
        intro hρl; exact h ⟨hc.2.1.trans hρl, hc.1⟩
      · rw [if_neg hc]
  have hs1 : ∑ l ∈ liveSet G a, disp G d l * ∑ τ ∈ liveSet G a,
      (if τ <:+ l ∧ big τ then dsum G d a D₀ l τ / rT G d a D₀ τ else 0) =
      ∑ τ ∈ liveSet G a, ∑ ρ ∈ liveSet G a,
        (if big τ ∧ c' τ ρ then liveWt d ρ / rT G d a D₀ τ else 0) := by
    simp only [hX, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    by_cases hc : big τ ∧ c' τ ρ
    · simp only [if_pos hc]
      rw [← sum_disp_ext (G := G) (d := d) a ρ ((mem_liveSet G).1 hρ), Finset.sum_div,
        Finset.sum_filter]
      exact Finset.sum_congr rfl fun l _ => by split_ifs <;> ring
    · simp only [if_neg hc, mul_zero, Finset.sum_const_zero]
  -- (s2) domination of the witnesses
  set Φv : V → ℝ := fun v => if ¬ (2 : ℝ) ^ scaleIdx (visit G d a v) < Rs then
    (1 + 1 / (d : ℝ)) * (∑ w ∈ Hset G d a (scaleIdx (visit G d a v)),
      Wmat σ D₀ (scaleIdx (visit G d a v)) v w) / (rr D₀ (scaleIdx (visit G d a v)) : ℝ)
    else 0 with hΦv
  have hΦ0 : ∀ v, 0 ≤ Φv v := fun v => by
    simp only [hΦv]
    by_cases h : (2 : ℝ) ^ scaleIdx (visit G d a v) < Rs
    · rw [if_neg (not_not.2 h)]
    · rw [if_pos h]
      exact div_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun w _ =>
        Wmat_nonneg σ hd1 _ _ _ _)) (by positivity)
  have hs2 : ∀ τ ∈ liveSet G a, ∑ ρ ∈ liveSet G a,
      (if big τ ∧ c' τ ρ then liveWt d ρ / rT G d a D₀ τ else 0) ≤ liveWt d τ * Φv (τ.headD a) := by
    intro τ hτ
    by_cases hb : big τ
    · have e : ∑ ρ ∈ liveSet G a, (if big τ ∧ c' τ ρ then liveWt d ρ / rT G d a D₀ τ else 0) =
          (∑ ρ ∈ liveSet G a, if c' τ ρ then liveWt d ρ else 0) / rT G d a D₀ τ := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun ρ _ => by
          by_cases hc : c' τ ρ
          · rw [if_pos ⟨hb, hc⟩, if_pos hc]
          · rw [if_neg (fun h => hc h.2), if_neg hc, zero_div]
      rw [e]
      have hw := witness_le hd1 σ D₀ ((mem_liveSet G).1 hτ)
      have hΦ : Φv (τ.headD a) = (1 + 1 / (d : ℝ)) * (∑ w ∈ Hset G d a (kT G d a τ),
          Wmat σ D₀ (kT G d a τ) (τ.headD a) w) / (rT G d a D₀ τ : ℝ) := by
        simp only [hΦv]
        rw [if_pos (show ¬ (2 : ℝ) ^ scaleIdx (visit G d a (τ.headD a)) < Rs from hb)]; rfl
      rw [hΦ, mul_div_assoc', ← mul_assoc, mul_comm (liveWt d τ)]
      exact div_le_div_of_nonneg_right hw (hr τ).le
    · refine le_trans (le_of_eq (Finset.sum_eq_zero fun ρ _ => if_neg fun h => hb h.1))
        (mul_nonneg (liveWt_nonneg d τ) (hΦ0 _))
  -- (s3) group the launches by their head
  have hs3 : ∑ τ ∈ liveSet G a, liveWt d τ * Φv (τ.headD a) = ∑ v, visit G d a v * Φv v := by
    rw [← sum_head_fiber (liveSet G a) (fun l hl => live_ne_nil ((mem_liveSet G).1 hl))]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [visit, Finset.sum_mul]
    refine Finset.sum_congr rfl fun τ hτ => ?_
    obtain ⟨y, t, rfl⟩ := List.exists_cons_of_ne_nil
      (live_ne_nil ((mem_liveSet G).1 (Finset.mem_filter.1 hτ).1))
    have : y = v := by simpa using (Finset.mem_filter.1 hτ).2
    subst this; rfl
  -- (s4)–(s6) the class sum
  have hs4 : ∑ v, visit G d a v * Φv v ≤ ∑ v, Real.exp (1 - 2 ^ scaleIdx (visit G d a v)) * Φv v :=
    Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right
      (visit_class_bounds a hd1 hdeg v).2 (hΦ0 v)
  have hs5 : ∑ v, Real.exp (1 - 2 ^ scaleIdx (visit G d a v)) * Φv v ≤
      ∑ k ∈ Finset.univ.image (fun v => scaleIdx (visit G d a v)),
        (if Rs ≤ 2 ^ k then 8 * Real.exp 1 * B * Real.exp (-(3 / 4 * 2 ^ k)) else 0) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun v => scaleIdx (visit G d a v))
      (t := Finset.univ.image (fun v => scaleIdx (visit G d a v)))
      (fun v _ => Finset.mem_image_of_mem _ (Finset.mem_univ v))]
    refine Finset.sum_le_sum fun k _ => ?_
    have hfib : ∀ v ∈ Finset.univ.filter (fun v => scaleIdx (visit G d a v) = k),
        Real.exp (1 - 2 ^ scaleIdx (visit G d a v)) * Φv v =
        if ¬ (2 : ℝ) ^ k < Rs then Real.exp (1 - 2 ^ k) * ((1 + 1 / (d : ℝ)) *
          (∑ w ∈ Hset G d a k, Wmat σ D₀ k v w) / (rr D₀ k : ℝ)) else 0 := by
      intro v hv
      have hk := (Finset.mem_filter.1 hv).2
      simp only [hΦv, hk]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hfib]
    by_cases hbk : (2 : ℝ) ^ k < Rs
    · simp only [hbk, not_true_eq_false, if_false, Finset.sum_const_zero]
      split_ifs <;> [linarith; exact le_rfl]
    · simp only [hbk, not_false_eq_true, if_true]
      rw [if_pos (not_lt.1 hbk)]
      have hrk : (1 : ℝ) ≤ rr D₀ k := by exact_mod_cast one_le_rr hD k
      have hcol : ∑ v ∈ Finset.univ.filter (fun v => scaleIdx (visit G d a v) = k),
          ∑ w ∈ Hset G d a k, Wmat σ D₀ k v w ≤
          ((Hset G d a k).card : ℝ) * (4 * rr D₀ k + 1) := by
        rw [Finset.sum_comm]
        calc ∑ w ∈ Hset G d a k, ∑ v ∈ Finset.univ.filter
              (fun v => scaleIdx (visit G d a v) = k), Wmat σ D₀ k v w
            ≤ ∑ w ∈ Hset G d a k, ∑ v, Wmat σ D₀ k v w :=
              Finset.sum_le_sum fun w _ => Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.filter_subset _ _) fun v _ _ => Wmat_nonneg σ hd1 D₀ k v w
          _ = ((Hset G d a k).card : ℝ) * (4 * rr D₀ k + 1) := by
              simp only [sum_Wmat_col hd1 σ D₀ k, Finset.sum_const, nsmul_eq_mul]
      have hcard := card_Hset_le hd1 hdeg a k
      have hde : (1 + 1 / (d : ℝ)) ≤ 3 / 2 := by
        have h2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
        have : (1 : ℝ) / d ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hd0 (by norm_num)]; linarith
        linarith
      have hratio : (4 * (rr D₀ k : ℝ) + 1) / rr D₀ k ≤ 5 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      have hE : Real.exp (1 - 2 ^ k) * Real.exp (2 ^ k / 4) =
          Real.exp 1 * Real.exp (-(3 / 4 * 2 ^ k)) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      have hB0 : 0 ≤ B := Finset.sum_nonneg fun v _ => sq_nonneg _
      calc ∑ v ∈ Finset.univ.filter (fun v => scaleIdx (visit G d a v) = k),
            Real.exp (1 - 2 ^ k) * ((1 + 1 / (d : ℝ)) *
              (∑ w ∈ Hset G d a k, Wmat σ D₀ k v w) / (rr D₀ k : ℝ))
          = Real.exp (1 - 2 ^ k) * (1 + 1 / (d : ℝ)) / (rr D₀ k : ℝ) *
              ∑ v ∈ Finset.univ.filter (fun v => scaleIdx (visit G d a v) = k),
                ∑ w ∈ Hset G d a k, Wmat σ D₀ k v w := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring
        _ ≤ Real.exp (1 - 2 ^ k) * (1 + 1 / (d : ℝ)) / (rr D₀ k : ℝ) *
              (((Hset G d a k).card : ℝ) * (4 * rr D₀ k + 1)) :=
            mul_le_mul_of_nonneg_left hcol (by positivity)
        _ = Real.exp (1 - 2 ^ k) * (1 + 1 / (d : ℝ)) * ((4 * (rr D₀ k : ℝ) + 1) / rr D₀ k) *
              ((Hset G d a k).card : ℝ) := by ring
        _ ≤ Real.exp (1 - 2 ^ k) * (3 / 2) * 5 * (B * Real.exp (2 ^ k / 4)) := by
            gcongr
        _ = 15 / 2 * B * (Real.exp (1 - 2 ^ k) * Real.exp (2 ^ k / 4)) := by ring
        _ ≤ 8 * Real.exp 1 * B * Real.exp (-(3 / 4 * 2 ^ k)) := by
            rw [hE]
            have : 0 ≤ B * (Real.exp 1 * Real.exp (-(3 / 4 * 2 ^ k))) := by positivity
            nlinarith
  calc _ = ∑ τ ∈ liveSet G a, ∑ ρ ∈ liveSet G a,
        (if big τ ∧ c' τ ρ then liveWt d ρ / rT G d a D₀ τ else 0) := hs1
    _ ≤ ∑ τ ∈ liveSet G a, liveWt d τ * Φv (τ.headD a) := Finset.sum_le_sum hs2
    _ = ∑ v, visit G d a v * Φv v := hs3
    _ ≤ _ := hs4.trans hs5

/-! ### Summation over large scales and assembly -/

lemma exp_neg_quarter_le : Real.exp (-(1 / 4)) ≤ 4 / 5 := by
  have h := Real.add_one_le_exp (1 / 4)
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  linarith

/-- `Σ_{R = 2^k ≥ 4 log(B+2)} 8 e B e^{-3R/4} ≤ 40 e`. -/
lemma tail_le {B : ℝ} (hB : 0 ≤ B) (S : Finset ℕ) :
    ∑ k ∈ S, (if 4 * Real.log (B + 2) ≤ 2 ^ k then 8 * Real.exp 1 * B *
      Real.exp (-(3 / 4 * 2 ^ k)) else 0) ≤ 40 * Real.exp 1 := by
  set x := Real.exp (-(1 / 4)) with hx
  have hx0 : 0 ≤ x := (Real.exp_pos _).le
  have hx1 : x ≤ 4 / 5 := exp_neg_quarter_le
  have hy : (0 : ℝ) < B + 2 := by linarith
  have he1 := Real.exp_pos 1
  have hpt : ∀ k, (if 4 * Real.log (B + 2) ≤ 2 ^ k then 8 * Real.exp 1 * B *
      Real.exp (-(3 / 4 * 2 ^ k)) else 0) ≤ 8 * Real.exp 1 * x ^ k := by
    intro k
    split_ifs with hk
    · have h1 : Real.exp (-(3 / 4 * 2 ^ k)) ≤ Real.exp (-(2 * Real.log (B + 2))) *
          Real.exp (-((2 : ℝ) ^ k / 4)) := by
        rw [← Real.exp_add]; apply Real.exp_le_exp.2; linarith
      have h2 : Real.exp (-(2 * Real.log (B + 2))) = 1 / (B + 2) ^ 2 := by
        rw [Real.exp_neg, show 2 * Real.log (B + 2) = ((2 : ℕ) : ℝ) * Real.log (B + 2) by norm_num,
          Real.exp_nat_mul, Real.exp_log hy, one_div]
      have h3 : Real.exp (-((2 : ℝ) ^ k / 4)) ≤ x ^ k := by
        rw [hx, ← Real.exp_nat_mul]; apply Real.exp_le_exp.2
        have : (k : ℝ) ≤ 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self.le
        linarith
      have h4 : B * (1 / (B + 2) ^ 2) ≤ 1 := by
        rw [mul_one_div, div_le_one (by positivity)]; nlinarith
      calc 8 * Real.exp 1 * B * Real.exp (-(3 / 4 * 2 ^ k))
          ≤ 8 * Real.exp 1 * B * (1 / (B + 2) ^ 2 * x ^ k) := by
            rw [← h2]; refine mul_le_mul_of_nonneg_left (h1.trans ?_) (by positivity)
            exact mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
        _ = 8 * Real.exp 1 * (B * (1 / (B + 2) ^ 2)) * x ^ k := by ring
        _ ≤ 8 * Real.exp 1 * 1 * x ^ k := by gcongr
        _ = 8 * Real.exp 1 * x ^ k := by ring
    · positivity
  refine (Finset.sum_le_sum fun k _ => hpt k).trans ?_
  rw [← Finset.mul_sum]
  have h := sum_pow_le_of_ge hx0 (by linarith) S 0 (fun _ _ => Nat.zero_le _)
  rw [pow_zero] at h
  have h5 : 1 / (1 - x) ≤ 5 := by rw [div_le_iff₀ (by linarith)]; linarith
  calc 8 * Real.exp 1 * ∑ k ∈ S, x ^ k ≤ 8 * Real.exp 1 * 5 :=
        mul_le_mul_of_nonneg_left (h.trans h5) (by positivity)
    _ = 40 * Real.exp 1 := by ring

/-- **The decreasing-index count**:
`Σ_τ (π(τ) - Σ_{l ⊒ τ, |l| = |τ|+4r(τ)} π(l))/r(τ) ≤ 16 log(B+2) + 36 + 40 e`. -/
theorem sum_launch_div_le {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (σ : SlotLabel G d) (a : V) {D₀ : ℕ} (hD : 1 ≤ D₀) :
    ∑ τ ∈ liveSet G a, (liveWt d τ - ∑ l ∈ levSet G a τ (4 * rT G d a D₀ τ), liveWt d l) /
      (rT G d a D₀ τ : ℝ) ≤
      16 * Real.log (∑ v, visit G d a v ^ 2 + 2) + 36 + 40 * Real.exp 1 := by
  classical
  have hd1 : 1 ≤ d := by omega
  have hr := fun τ => rT_pos (G := G) (d := d) (a := a) hD τ
  set B := ∑ v, visit G d a v ^ 2 with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun v _ => sq_nonneg _
  set Rs := 4 * Real.log (B + 2) with hRs
  have hRs0 : 0 ≤ Rs := by
    have : 0 ≤ Real.log (B + 2) := Real.log_nonneg (by linarith)
    linarith
  -- to the display
  have h1 : ∑ τ ∈ liveSet G a, (liveWt d τ - ∑ l ∈ levSet G a τ (4 * rT G d a D₀ τ), liveWt d l) /
      (rT G d a D₀ τ : ℝ) ≤ ∑ l ∈ liveSet G a, disp G d l * ∑ τ ∈ liveSet G a,
        (if τ <:+ l ∧ l.length < τ.length + 4 * rT G d a D₀ τ then
          1 / (rT G d a D₀ τ : ℝ) else 0) := by
    calc _ ≤ ∑ τ ∈ liveSet G a, (∑ l ∈ liveSet G a, (if τ <:+ l ∧
            l.length < τ.length + 4 * rT G d a D₀ τ then disp G d l else 0)) /
              (rT G d a D₀ τ : ℝ) :=
          Finset.sum_le_sum fun τ hτ => div_le_div_of_nonneg_right
            (launch_le_disp hd1 hdeg ((mem_liveSet G).1 hτ) _) (hr τ).le
      _ = _ := by
          simp only [Finset.sum_div, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun τ _ => by
            split_ifs <;> simp [div_eq_mul_inv, mul_comm]
  -- the pathwise count
  have h2 : ∑ l ∈ liveSet G a, disp G d l * ∑ τ ∈ liveSet G a,
      (if τ <:+ l ∧ l.length < τ.length + 4 * rT G d a D₀ τ then
        1 / (rT G d a D₀ τ : ℝ) else 0) ≤
      ∑ l ∈ liveSet G a, disp G d l * (4 * (Rs + 1) + 32 + ∑ τ ∈ liveSet G a,
        (if τ <:+ l ∧ ¬ (2 : ℝ) ^ kT G d a τ < Rs then
          dsum G d a D₀ l τ / rT G d a D₀ τ else 0)) :=
    Finset.sum_le_sum fun l hl => mul_le_mul_of_nonneg_left (cnt_le hd1 hD l hRs0)
      (disp_nonneg a hd1 hdeg hl)
  have h3 : ∑ l ∈ liveSet G a, disp G d l * (4 * (Rs + 1) + 32 + ∑ τ ∈ liveSet G a,
        (if τ <:+ l ∧ ¬ (2 : ℝ) ^ kT G d a τ < Rs then
          dsum G d a D₀ l τ / rT G d a D₀ τ else 0)) =
      4 * (Rs + 1) + 32 + ∑ l ∈ liveSet G a, disp G d l * ∑ τ ∈ liveSet G a,
        (if τ <:+ l ∧ ¬ (2 : ℝ) ^ kT G d a τ < Rs then
          dsum G d a D₀ l τ / rT G d a D₀ τ else 0) := by
    rw [Finset.sum_congr rfl (fun l _ => mul_add (disp G d l) (4 * (Rs + 1) + 32) _),
      Finset.sum_add_distrib, ← Finset.sum_mul, sum_disp, one_mul]
  have h4 := dec_expect hd hdeg σ a hD Rs
  have h5 := tail_le hB0 (Finset.univ.image (fun v => scaleIdx (visit G d a v)))
  rw [← hRs] at h5
  linarith

/-- **Lemma `lem:upperflow`** (core form): `Φ ≤ C √B log(B+2)` with
`C = 2(d+1)(1+1/d) K₀ (88 + 80 e)`. -/
theorem upperflow_core {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (σ : SlotLabel G d) (a : V) {K₀ : ℝ} (hK : 0 ≤ K₀) {D₀ : ℕ} (hD : 1 ≤ D₀) :
    Phi σ a K₀ D₀ ≤ 2 * (((d : ℝ) + 1) * ((1 + 1 / (d : ℝ)) * K₀)) * (88 + 80 * Real.exp 1) *
      Real.sqrt (∑ v, visit G d a v ^ 2) * Real.log (∑ v, visit G d a v ^ 2 + 2) := by
  have hd1 : 1 ≤ d := by omega
  set B := ∑ v, visit G d a v ^ 2 with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun v _ => sq_nonneg _
  have hlog : 1 / 2 ≤ Real.log (B + 2) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have h := Real.add_one_le_exp (-(1 / 2))
    have : Real.exp (1 / 2) ≤ 2 := by
      have e : Real.exp (1 / 2) = (Real.exp (-(1 / 2)))⁻¹ := by
        rw [← Real.exp_neg]; norm_num
      rw [e, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
    linarith
  have h1 := Phi_le_launch σ a hd1 hdeg hK hD
  have h2 := sum_launch_div_le hd hdeg σ a hD
  have hS : ∑ τ ∈ liveSet G a, (liveWt d τ - ∑ l ∈ levSet G a τ
      (4 * rr D₀ (kOf (G := G) (d := d) a τ)), liveWt d l) /
        (rr D₀ (kOf (G := G) (d := d) a τ) : ℝ) ≤ (88 + 80 * Real.exp 1) * Real.log (B + 2) := by
    refine le_trans (le_of_eq rfl) (h2.trans ?_)
    have he := Real.exp_pos 1
    nlinarith
  have hc : 0 ≤ 2 * (((d : ℝ) + 1) * ((1 + 1 / (d : ℝ)) * (K₀ * Real.sqrt B))) := by positivity
  calc Phi σ a K₀ D₀ ≤ 2 * (((d : ℝ) + 1) * ((1 + 1 / (d : ℝ)) * (K₀ * Real.sqrt B))) *
        ∑ τ ∈ liveSet G a, (liveWt d τ - ∑ l ∈ levSet G a τ
          (4 * rr D₀ (kOf (G := G) (d := d) a τ)), liveWt d l) /
            (rr D₀ (kOf (G := G) (d := d) a τ) : ℝ) := h1
    _ ≤ 2 * (((d : ℝ) + 1) * ((1 + 1 / (d : ℝ)) * (K₀ * Real.sqrt B))) *
        ((88 + 80 * Real.exp 1) * Real.log (B + 2)) := mul_le_mul_of_nonneg_left hS hc
    _ = _ := by ring

end Walks
end CritFPTAS
