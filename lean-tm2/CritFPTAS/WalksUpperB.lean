import CritFPTAS.WalksUpperA

/-!
# The true-continuation bound (green.tex proof of `lem:upperflow`, eq. `truecontinuation`)

Source: `paper/parts/green.tex` lines 176–186: "By symmetry of `Q_R`, at a factor two we may take
the target vertex of a term in the pairing to occur no later on `P` than its launch vertex. Drop
the retention condition at the launch and allow every arrival port at the target. If the target
was retained at the end, it was retained on the prefix `P_i` through the launch, by (retain). Thus
the enlarged term is measurable from that prefix and the unrestricted transition probabilities.
The allowed departure ports sum to at most `d+1` times the conditional first-step law."

* `kOf τ`, `rOf τ`: class and `r = D₀ 2^k` of the head of a launch prefix `τ`;
* `Theta τ`: the enlarged term of a launch `τ` (allowed departures at the head of `τ`, targets
  anywhere in the retained set `F_{R}(τ)` of the prefix);
* `Fset_mono`: retention at the end implies retention on the prefix;
* `Phi_le_Theta`: `Φ ≤ 2 Σ_τ π(τ) Θ(τ)`;
* `Phi_le_launch` (with `nearend_tau`): `Φ ≤ 2(d+1)(1+1/d) K Σ_τ (1/r(τ)) (π(τ) - Σ_{l ⊒ τ,
  |l| = |τ|+4r(τ)} π(l))`, i.e. eq. `nearend` in path-sum form.
-/

namespace CritFPTAS
namespace Walks

open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {d : ℕ} (σ : SlotLabel G d) (a : V)

/-! ### Retained sets on prefixes -/

lemma mem_goodIn_iff {D₀ k : ℕ} {l : List V} {v : V} :
    v ∈ goodIn (G := G) (d := d) a D₀ k l ↔
      v ∈ l ∧ scaleIdx (visit G d a v) = k ∧ isGood G d D₀ k v := by
  classical
  unfold goodIn
  rw [Finset.mem_filter, List.mem_toFinset]

lemma mem_Fset_iff {K₀ : ℝ} {D₀ k : ℕ} {l : List V} {v : V} :
    v ∈ Fset σ a K₀ D₀ k l ↔ v ∈ goodIn (G := G) (d := d) a D₀ k l ∧
      ∑ w ∈ goodIn (G := G) (d := d) a D₀ k l, Wmat σ D₀ k v w ≤
        K₀ * Real.sqrt (∑ x, visit G d a x ^ 2) := by
  classical
  unfold Fset
  rw [Finset.mem_filter]

lemma goodIn_mono {D₀ k : ℕ} {τ l : List V} (hs : τ <:+ l) :
    goodIn (G := G) (d := d) a D₀ k τ ⊆ goodIn (G := G) (d := d) a D₀ k l := by
  intro v hv
  rw [mem_goodIn_iff] at hv ⊢
  exact ⟨hs.subset hv.1, hv.2⟩

/-- **Retention at the end implies retention on the prefix** (the retention sum only grows). -/
lemma Fset_mono (hd : 1 ≤ d) {K₀ : ℝ} {D₀ k : ℕ} {τ l : List V} (hs : τ <:+ l) {v : V}
    (hv : v ∈ Fset σ a K₀ D₀ k l) (hvτ : v ∈ τ) : v ∈ Fset σ a K₀ D₀ k τ := by
  rw [mem_Fset_iff] at hv ⊢
  obtain ⟨hg, hsum⟩ := hv
  rw [mem_goodIn_iff] at hg
  refine ⟨(mem_goodIn_iff a).2 ⟨hvτ, hg.2⟩, le_trans ?_ hsum⟩
  exact Finset.sum_le_sum_of_subset_of_nonneg (goodIn_mono a hs)
    fun w _ _ => Wmat_nonneg σ hd D₀ k v w

lemma Fset_sub {K₀ : ℝ} {D₀ k : ℕ} {τ : List V} {v : V} (hv : v ∈ Fset σ a K₀ D₀ k τ) :
    v ∈ τ := ((mem_goodIn_iff a).1 ((mem_Fset_iff σ a).1 hv).1).1

lemma Fset_retain (hd : 1 ≤ d) {K₀ : ℝ} {D₀ k : ℕ} {τ : List V} {v : V}
    (hv : v ∈ Fset σ a K₀ D₀ k τ) :
    ∑ w ∈ Fset σ a K₀ D₀ k τ, Wmat σ D₀ k v w ≤ K₀ * Real.sqrt (∑ x, visit G d a x ^ 2) := by
  have h := ((mem_Fset_iff σ a).1 hv).2
  refine le_trans ?_ h
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun w _ _ => Wmat_nonneg σ hd D₀ k v w
  intro w hw; exact ((mem_Fset_iff σ a).1 hw).1

/-! ### Launch prefixes -/

omit [Fintype V] [DecidableRel G.Adj] in
/-- In a nodup list, a suffix is determined by its head. -/
lemma suffix_eq_drop_idxOf {l τ : List V} (hl : l.Nodup) (hs : τ <:+ l) {v : V}
    (hh : τ.head? = some v) : τ = l.drop (l.idxOf v) := by
  have hne : τ ≠ [] := by rintro rfl; simp at hh
  rw [List.suffix_iff_eq_drop] at hs
  set i := l.length - τ.length
  have hi : i < l.length := by
    have : 0 < τ.length := List.length_pos_iff.2 hne
    have := hs ▸ (List.length_drop (l := l) (i := i)); omega
  have e1 : l[i] = v := by
    rw [hs, List.head?_drop, List.getElem?_eq_getElem hi] at hh; simpa using hh
  have : l.idxOf v = i := by rw [← e1]; exact List.Nodup.idxOf_getElem hl i hi
  rw [this]; exact hs

/-- Regrouping a sum over ports at vertices of a display by their launch prefixes. -/
lemma sum_ports_launch {l : List V} (hl : IsLive G a l)
    (Ψ : V × Fin (d + 1) → List V → ℝ) :
    ∑ q, (if q.1 ∈ l then Ψ q (l.drop (l.idxOf q.1)) else 0) =
      ∑ τ ∈ liveSet G a, (if τ <:+ l then
        ∑ q, (if τ.head? = some q.1 then Ψ q τ else 0) else 0) := by
  have e : ∀ τ ∈ liveSet G a, (if τ <:+ l then
      ∑ q, (if τ.head? = some q.1 then Ψ q τ else 0) else 0) =
      ∑ q, (if τ <:+ l ∧ τ.head? = some q.1 then Ψ q τ else 0) := by
    intro τ _
    split_ifs with h
    · exact Finset.sum_congr rfl fun q _ => by simp [h]
    · exact (Finset.sum_eq_zero fun q _ => by simp [h]).symm
  rw [Finset.sum_congr rfl e, Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hq : q.1 ∈ l
  · rw [if_pos hq]
    have hmem : l.drop (l.idxOf q.1) ∈ liveSet G a := by
      rw [mem_liveSet]
      refine live_of_suffix hl (List.drop_suffix _ _) ?_
      intro h0; have := head_drop_idx hq; rw [h0] at this; simp at this
    rw [Finset.sum_eq_single (l.drop (l.idxOf q.1))]
    · rw [if_pos ⟨List.drop_suffix _ _, head_drop_idx hq⟩]
    · intro τ _ hτ
      rw [if_neg]
      rintro ⟨hs, hh⟩
      exact hτ (suffix_eq_drop_idxOf hl.2.1 hs hh)
    · intro h; exact absurd hmem h
  · rw [if_neg hq]
    refine (Finset.sum_eq_zero fun τ _ => if_neg ?_).symm
    rintro ⟨hs, hh⟩
    exact hq (hs.subset (List.mem_of_mem_head? hh))

/-- Class of the head of a launch prefix. -/
noncomputable def kOf (τ : List V) : ℕ := scaleIdx (visit G d a (τ.headD a))

/-- The enlarged term of a launch `τ`: allowed departures at the head, targets in `F_R(τ)`. -/
noncomputable def Theta (K₀ : ℝ) (D₀ : ℕ) (τ : List V) : ℝ :=
  ∑ q : V × Fin (d + 1), if τ.head? = some q.1 ∧ allowedPort σ τ q.2 then
    ∑ p, (if p.1 ∈ Fset σ a K₀ D₀ (kOf (G := G) (d := d) a τ) τ then
      Qop σ D₀ (kOf (G := G) (d := d) a τ) p q else 0) else 0

lemma Theta_nonneg (hd : 1 ≤ d) (K₀ : ℝ) (D₀ : ℕ) (τ : List V) : 0 ≤ Theta σ a K₀ D₀ τ :=
  Finset.sum_nonneg fun q _ => by
    split_ifs
    · exact Finset.sum_nonneg fun p _ => by
        split_ifs
        · exact Qop_nonneg σ hd _ _ p q
        · exact le_rfl
    · exact le_rfl

lemma bP_cases (K₀ : ℝ) (D₀ k : ℕ) (l : List V) (q : V × Fin (d + 1)) :
    (bP σ a K₀ D₀ k l q = 1 ∧ q.1 ∈ Fset σ a K₀ D₀ k l ∧ allowedIn σ l q) ∨
      bP σ a K₀ D₀ k l q = 0 := by
  classical
  unfold bP
  split_ifs with h
  · exact Or.inl ⟨rfl, h⟩
  · exact Or.inr rfl

/-- **Symmetrization** (one display, one scale):
`⟨b_{l,k}, Q_k b_{l,k}⟩ ≤ 2 Σ_{τ ⊑ l, class(τ) = k} Θ(τ)`. -/
lemma pair_le_Theta (hd : 1 ≤ d) (K₀ : ℝ) (D₀ k : ℕ) {l : List V} (hl : IsLive G a l) :
    bP σ a K₀ D₀ k l ⬝ᵥ (Qop σ D₀ k *ᵥ bP σ a K₀ D₀ k l) ≤
      2 * ∑ τ ∈ liveSet G a, (if τ <:+ l then
        (if kOf (G := G) (d := d) a τ = k then Theta σ a K₀ D₀ τ else 0) else 0) := by
  classical
  set b := bP σ a K₀ D₀ k l with hb
  set Q := Qop σ D₀ k with hQ
  have hQ0 : ∀ p q, 0 ≤ Q p q := Qop_nonneg σ hd D₀ k
  have hQs : ∀ p q, Q p q = Q q p := fun p q => by
    have := congrFun (congrFun (Qop_transpose σ D₀ k) q) p
    rw [Matrix.transpose_apply] at this; exact this
  set Gf : V × Fin (d + 1) → V × Fin (d + 1) → ℝ := fun p q =>
    if b p = 1 ∧ b q = 1 ∧ p.1 ∈ l.drop (l.idxOf q.1) then Q p q else 0 with hGf
  have hb01 : ∀ q, b q = 0 ∨ b q = 1 := fun q => by
    rcases bP_cases σ a K₀ D₀ k l q with h | h
    · exact Or.inr h.1
    · exact Or.inl h
  have hbmem : ∀ q, b q = 1 → q.1 ∈ Fset σ a K₀ D₀ k l ∧ allowedIn σ l q := fun q h => by
    rcases bP_cases σ a K₀ D₀ k l q with h' | h'
    · exact h'.2
    · rw [hb, h'] at h; norm_num at h
  have hpt : ∀ p q, b p * (Q p q * b q) ≤ Gf p q + Gf q p := by
    intro p q
    have hG0 : ∀ p q, 0 ≤ Gf p q := fun p q => by
      simp only [hGf]; split_ifs
      · exact hQ0 p q
      · exact le_rfl
    rcases hb01 p with hp | hp
    · rw [hp, zero_mul]; exact add_nonneg (hG0 p q) (hG0 q p)
    rcases hb01 q with hq | hq
    · rw [hq, mul_zero, mul_zero]; exact add_nonneg (hG0 p q) (hG0 q p)
    rw [hp, hq, one_mul, mul_one]
    have hpl : p.1 ∈ l := Fset_sub σ a (hbmem p hp).1
    have hql : q.1 ∈ l := Fset_sub σ a (hbmem q hq).1
    rcases le_total (l.idxOf q.1) (l.idxOf p.1) with hle | hle
    · have : Gf p q = Q p q := by
        simp only [hGf]; rw [if_pos ⟨hp, hq, mem_drop_idx hql hpl hle⟩]
      rw [this]; linarith [hG0 q p]
    · have : Gf q p = Q q p := by
        simp only [hGf]; rw [if_pos ⟨hq, hp, mem_drop_idx hpl hql hle⟩]
      rw [this, hQs]; linarith [hG0 p q]
  set Ψ : V × Fin (d + 1) → List V → ℝ := fun q τ =>
    if kOf (G := G) (d := d) a τ = k ∧ allowedPort σ τ q.2 then
      ∑ p, (if p.1 ∈ Fset σ a K₀ D₀ k τ then Q p q else 0) else 0 with hΨ
  have hG_le : ∀ q, ∑ p, Gf p q ≤ if q.1 ∈ l then Ψ q (l.drop (l.idxOf q.1)) else 0 := by
    intro q
    by_cases hq : b q = 1
    · obtain ⟨hqF, hqal⟩ := hbmem q hq
      have hql : q.1 ∈ l := Fset_sub σ a hqF
      rw [if_pos hql]
      set τ := l.drop (l.idxOf q.1) with hτ
      have hτs : τ <:+ l := List.drop_suffix _ _
      have hτh : τ.head? = some q.1 := head_drop_idx hql
      have hk : kOf (G := G) (d := d) a τ = k := by
        have h1 := ((mem_goodIn_iff a).1 ((mem_Fset_iff σ a).1 hqF).1).2.1
        unfold kOf
        rw [List.headD_eq_head?_getD, hτh]; exact h1
      have hal : allowedPort σ τ q.2 := by
        obtain ⟨τ', hs', hh', hal'⟩ := hqal
        have e := suffix_eq_drop_idxOf hl.2.1 hs' hh'
        rw [← hτ] at e; rw [← e]; exact hal'
      simp only [hΨ]
      rw [if_pos (And.intro hk hal)]
      refine Finset.sum_le_sum fun p _ => ?_
      simp only [hGf]
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (Fset_mono σ a hd hτs (hbmem p h1.1).1 h1.2.2) h2
      · exact hQ0 p q
      · exact le_rfl
    · have : ∀ p, Gf p q = 0 := fun p => by
        simp only [hGf]; rw [if_neg]; exact fun h => hq h.2.1
      simp only [this, Finset.sum_const_zero]
      split_ifs
      · simp only [hΨ]; split_ifs
        · exact Finset.sum_nonneg fun p _ => by split_ifs; exact hQ0 p q; exact le_rfl
        · exact le_rfl
      · exact le_rfl
  have hΘ : ∀ τ ∈ liveSet G a, ∑ q, (if τ.head? = some q.1 then Ψ q τ else 0) =
      if kOf (G := G) (d := d) a τ = k then Theta σ a K₀ D₀ τ else 0 := by
    intro τ _
    unfold Theta
    split_ifs with hk
    · refine Finset.sum_congr rfl fun q _ => ?_
      simp only [hΨ, hk, true_and, hQ]
      by_cases h1 : τ.head? = some q.1 <;> by_cases h2 : allowedPort σ τ q.2 <;> simp [h1, h2]
    · refine Finset.sum_eq_zero fun q _ => ?_
      simp only [hΨ, hk, false_and, if_false, ite_self]
  calc b ⬝ᵥ (Q *ᵥ b) = ∑ p, ∑ q, b p * (Q p q * b q) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    _ ≤ ∑ p, ∑ q, (Gf p q + Gf q p) := Finset.sum_le_sum fun p _ =>
        Finset.sum_le_sum fun q _ => hpt p q
    _ = 2 * ∑ q, ∑ p, Gf p q := by
        rw [two_mul]; simp only [Finset.sum_add_distrib]
        rw [Finset.sum_comm]
    _ ≤ 2 * ∑ q, (if q.1 ∈ l then Ψ q (l.drop (l.idxOf q.1)) else 0) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ => hG_le q) (by norm_num)
    _ = 2 * ∑ τ ∈ liveSet G a, (if τ <:+ l then
          ∑ q, (if τ.head? = some q.1 then Ψ q τ else 0) else 0) := by
        rw [sum_ports_launch a hl Ψ]
    _ = _ := by
        congr 1
        refine Finset.sum_congr rfl fun τ hτ => ?_
        rw [hΘ τ hτ]

/-- **eq. `truecontinuation`** (path-sum form): `Φ ≤ 2 Σ_τ π(τ) Θ(τ)`. -/
theorem Phi_le_Theta (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (K₀ : ℝ) (D₀ : ℕ) :
    Phi σ a K₀ D₀ ≤ 2 * ∑ τ ∈ liveSet G a, liveWt d τ * Theta σ a K₀ D₀ τ := by
  classical
  have hT0 := Theta_nonneg σ a hd K₀ D₀
  have step : ∀ l ∈ liveSet G a, ∑ k ∈ scaleSet G d a, disp G d l *
      (bP σ a K₀ D₀ k l ⬝ᵥ (Qop σ D₀ k *ᵥ bP σ a K₀ D₀ k l)) ≤
      disp G d l * (2 * ∑ τ ∈ liveSet G a, (if τ <:+ l then Theta σ a K₀ D₀ τ else 0)) := by
    intro l hl
    have hD := disp_nonneg a hd hdeg hl
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hD
    refine (Finset.sum_le_sum fun k _ =>
      pair_le_Theta σ a hd K₀ D₀ k ((mem_liveSet G).1 hl)).trans ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun τ _ => ?_) (by norm_num)
    split_ifs with hs
    · rw [Finset.sum_ite_eq]
      split_ifs
      · exact le_rfl
      · exact hT0 τ
    · simp
  calc Phi σ a K₀ D₀ = ∑ l ∈ liveSet G a, ∑ k ∈ scaleSet G d a, disp G d l *
        (bP σ a K₀ D₀ k l ⬝ᵥ (Qop σ D₀ k *ᵥ bP σ a K₀ D₀ k l)) := by
        unfold Phi; rw [Finset.sum_comm]
    _ ≤ ∑ l ∈ liveSet G a, disp G d l *
          (2 * ∑ τ ∈ liveSet G a, (if τ <:+ l then Theta σ a K₀ D₀ τ else 0)) :=
        Finset.sum_le_sum step
    _ = 2 * ∑ τ ∈ liveSet G a, liveWt d τ * Theta σ a K₀ D₀ τ := by
        rw [sum_prefix_eq_disp a (Theta σ a K₀ D₀), Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring

/-! ### From the enlarged terms to the near-end bound -/

lemma depVec_zero {τ : List V} (hτ : IsLive G a τ) (q : V × Fin (d + 1)) :
    depVec σ a τ 0 q = if τ.head? = some q.1 then
      liveWt d τ * (if allowedPort σ τ q.2 then 1 else 0) /
        (if τ.length ≤ 1 then (d : ℝ) + 1 else d) else 0 := by
  rw [depVec, levSet_zero hτ, Finset.sum_singleton]

lemma one_le_rr {D₀ : ℕ} (hD : 1 ≤ D₀) (k : ℕ) : 1 ≤ rr D₀ k := by
  simp only [rr]; exact Nat.mul_le_mul hD Nat.one_le_two_pow

lemma depVec_nonneg (hd : 1 ≤ d) (τ : List V) (s : ℕ) (q : V × Fin (d + 1)) :
    0 ≤ depVec σ a τ s q := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  refine Finset.sum_nonneg fun l _ => ?_
  by_cases h : l.head? = some q.1
  · rw [if_pos h]
    exact div_nonneg (mul_nonneg (liveWt_nonneg d l) (by split_ifs <;> norm_num))
      (by split_ifs <;> positivity)
  · rw [if_neg h]

lemma levSet_sum_le (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {τ : List V}
    (hτ : IsLive G a τ) (L : ℕ) : ∑ l ∈ levSet G a τ L, liveWt d l ≤ liveWt d τ := by
  have := sum_ext_len_le hd hdeg a (τ.length + L) τ hτ
  unfold levSet; exact this

/-- One launch: `π(τ) Θ(τ) ≤ ((d+1)/r) (1+1/d) K (π(τ) - Σ_{l ⊒ τ, |l| = |τ|+4r} π(l))`. -/
lemma Theta_le (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {K₀ : ℝ} (hK : 0 ≤ K₀) {D₀ : ℕ}
    (hD : 1 ≤ D₀) {τ : List V} (hτ : IsLive G a τ) :
    liveWt d τ * Theta σ a K₀ D₀ τ ≤
      ((d : ℝ) + 1) / (rr D₀ (kOf (G := G) (d := d) a τ) : ℝ) * ((1 + 1 / (d : ℝ)) *
        (K₀ * Real.sqrt (∑ x, visit G d a x ^ 2))) * (liveWt d τ -
          ∑ l ∈ levSet G a τ (4 * rr D₀ (kOf (G := G) (d := d) a τ)), liveWt d l) := by
  classical
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  set k := kOf (G := G) (d := d) a τ with hk
  set r := rr D₀ k with hr
  have hr1 : 1 ≤ r := one_le_rr hD k
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr1
  set F := Fset σ a K₀ D₀ k τ with hF
  set K := K₀ * Real.sqrt (∑ x, visit G d a x ^ 2) with hKdef
  have hK0 : 0 ≤ K := mul_nonneg hK (Real.sqrt_nonneg _)
  set den : ℝ := if τ.length ≤ 1 then (d : ℝ) + 1 else d with hden
  have hden0 : 0 < den := by rw [hden]; split_ifs <;> positivity
  have hden1 : den ≤ (d : ℝ) + 1 := by rw [hden]; split_ifs <;> linarith
  set D := depVec σ a τ 0 with hDdef
  have hD0 : ∀ q, 0 ≤ D q := depVec_nonneg σ a hd τ 0
  set g : ℕ → ℝ := fun t => ∑ p ∈ Finset.univ.filter (fun p : V × Fin (d + 1) => p.1 ∈ F),
    (KK σ t *ᵥ D) p with hg
  have hg0 : ∀ t, 0 ≤ g t := fun t => Finset.sum_nonneg fun p _ =>
    Finset.sum_nonneg fun q _ => mul_nonneg (KK_nonneg σ hd t p q) (hD0 q)
  set A : V × Fin (d + 1) → Prop := fun q => τ.head? = some q.1 ∧ allowedPort σ τ q.2 with hA
  set T : ℕ → V × Fin (d + 1) → V × Fin (d + 1) → ℝ := fun j p q =>
    if p.1 ∈ F ∧ A q then liveWt d τ / r * KK σ (2 * j) p q else 0 with hT
  have hQ : ∀ p q, Qop σ D₀ k p q = 1 / (r : ℝ) * ∑ j ∈ Finset.Ico r (2 * r), KK σ (2 * j) p q :=
    fun p q => by simp only [Qop, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, hr]
  have hL : liveWt d τ * Theta σ a K₀ D₀ τ =
      ∑ j ∈ Finset.Ico r (2 * r), ∑ p, ∑ q, T j p q := by
    have hpt : ∀ q, liveWt d τ * (if A q then ∑ p, (if p.1 ∈ F then Qop σ D₀ k p q else 0)
        else 0) = ∑ p, ∑ j ∈ Finset.Ico r (2 * r), T j p q := by
      intro q
      by_cases hq : A q
      · rw [if_pos hq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases hp : p.1 ∈ F
        · rw [if_pos hp, hQ, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [hT, if_pos (And.intro hp hq)]; ring
        · rw [if_neg hp, mul_zero]
          exact (Finset.sum_eq_zero fun j _ => by simp only [hT]; rw [if_neg]; exact fun h => hp h.1).symm
      · rw [if_neg hq, mul_zero]
        exact (Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun j _ => by
          simp only [hT]; rw [if_neg]; exact fun h => hq h.2).symm
    unfold Theta
    rw [← hk, ← hF, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun q _ => hpt q]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.Ico r (2 * r))]
  have hR : den / r * ∑ j ∈ Finset.Ico r (2 * r), g (2 * j) =
      ∑ j ∈ Finset.Ico r (2 * r), ∑ p, ∑ q, T j p q := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hg, Matrix.mulVec, dotProduct]
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : p.1 ∈ F
    · rw [if_pos hp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [hT, hDdef, depVec_zero σ a hτ, hA]
      rw [← hden]
      by_cases h1 : τ.head? = some q.1 <;> by_cases h2 : allowedPort σ τ q.2 <;>
        simp only [h1, h2, hp, and_true, and_false, if_true, if_false, mul_zero,
          mul_one, zero_div]
      field_simp
    · rw [if_neg hp]
      exact (Finset.sum_eq_zero fun q _ => by simp only [hT]; rw [if_neg]; exact fun h => hp h.1).symm
  have e1 : liveWt d τ * Theta σ a K₀ D₀ τ = den / r * ∑ j ∈ Finset.Ico r (2 * r), g (2 * j) := by
    rw [hL, hR]
  -- the window `{2j : r ≤ j < 2r}` lies in `[1, 4r]`
  have hwin : ∑ j ∈ Finset.Ico r (2 * r), g (2 * j) ≤ ∑ t ∈ Finset.Ico 1 (4 * r + 1), g t := by
    rw [← Finset.sum_image (g := fun j => 2 * j) (f := g)
      (fun x _ y _ h => by simp only at h; omega)]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun t _ _ => hg0 t
    intro t ht
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 ht
    rw [Finset.mem_Ico] at hj ⊢
    omega
  have hret : ∀ w ∈ F, ∑ w' ∈ F, ∑ m ∈ Finset.range (4 * r + 1), walkP σ m w w' ≤ K :=
    fun w hw => Fset_retain σ a hd hw
  have hnear := nearend_tau σ hd hτ F (fun w hw => Fset_sub σ a hw) (L := 4 * r) (by omega) hK0 hret
  rw [e1]
  have hfac : 0 ≤ den / r := div_nonneg hden0.le hr0.le
  have hD' : 0 ≤ liveWt d τ - ∑ l ∈ levSet G a τ (4 * r), liveWt d l := by
    linarith [levSet_sum_le a hd hdeg hτ (4 * r)]
  calc den / r * ∑ j ∈ Finset.Ico r (2 * r), g (2 * j)
      ≤ den / r * ∑ t ∈ Finset.Ico 1 (4 * r + 1), g t := mul_le_mul_of_nonneg_left hwin hfac
    _ ≤ den / r * ((1 + 1 / (d : ℝ)) * K * (liveWt d τ - ∑ l ∈ levSet G a τ (4 * r), liveWt d l)) :=
        mul_le_mul_of_nonneg_left hnear hfac
    _ ≤ ((d : ℝ) + 1) / r * ((1 + 1 / (d : ℝ)) * K * (liveWt d τ -
          ∑ l ∈ levSet G a τ (4 * r), liveWt d l)) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hden1 hr0.le)
          (mul_nonneg (by positivity) hD')
    _ = _ := by ring

/-- **eq. `nearend`** (path-sum form): `Φ ≤ 2(d+1)(1+1/d) K Σ_τ (1/r(τ)) (π(τ) - Σ_{l ⊒ τ,
|l| = |τ| + 4r(τ)} π(l))`. -/
theorem Phi_le_launch (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {K₀ : ℝ} (hK : 0 ≤ K₀)
    {D₀ : ℕ} (hD : 1 ≤ D₀) :
    Phi σ a K₀ D₀ ≤ 2 * (((d : ℝ) + 1) * ((1 + 1 / (d : ℝ)) *
      (K₀ * Real.sqrt (∑ x, visit G d a x ^ 2)))) *
      ∑ τ ∈ liveSet G a, (liveWt d τ - ∑ l ∈ levSet G a τ (4 * rr D₀ (kOf (G := G) (d := d) a τ)),
        liveWt d l) / (rr D₀ (kOf (G := G) (d := d) a τ) : ℝ) := by
  refine (Phi_le_Theta σ a hd hdeg K₀ D₀).trans ?_
  set X := ((d : ℝ) + 1) * ((1 + 1 / (d : ℝ)) * (K₀ * Real.sqrt (∑ x, visit G d a x ^ 2)))
  have h : ∑ τ ∈ liveSet G a, liveWt d τ * Theta σ a K₀ D₀ τ ≤ X * ∑ τ ∈ liveSet G a,
      (liveWt d τ - ∑ l ∈ levSet G a τ (4 * rr D₀ (kOf (G := G) (d := d) a τ)), liveWt d l) /
        (rr D₀ (kOf (G := G) (d := d) a τ) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun τ hτ => ?_
    refine (Theta_le σ a hd hdeg hK hD ((mem_liveSet G).1 hτ)).trans (le_of_eq ?_)
    ring
  linarith

end Walks
end CritFPTAS
