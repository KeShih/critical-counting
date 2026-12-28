import CritFPTAS.InterWalk

/-!
# §5 of `intersection.md`: the tail bound from Lemmas 1–4 and the facts of §4

`tail_assembly` proves the tail bound of `IntersectionBound.tail_bound` from the statements of
Lemma 1 (`s ≥ 0`), Lemma 3, Lemma 4, `many_marks`, `walk_lemma2` and `few_changes`, given as
hypotheses (with exactly the statements of `CritFPTAS.IntersectionBound`):

* pairs with `k ≥ c'h` marks and `s ≥ δk` have mass `≤ C₃ (n+1)^{C₃} 2^{-δ c' h}` (Lemma 3);
* the other pairs are split by the first path, the first dart and the length of the second path;
  for each of these the walk mass is at most that of `{k < c'h}` (`many_marks`), plus, for every
  `k ≥ c'h`, the masses of `{b(D) > C₂ (s + 3 + δk)}` (`walk_lemma2`) and of
  `{gaps ≤ ηk}` (`few_changes`, via Lemma 4 `gaps ≤ C₅ b(D)` and `δ` small);
* bounded `h` is absorbed into the constants (total mass `≤ (n+1)^6`).
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.IntersectionBound

open CritFPTAS.Intersection Finset

theorem skel_M_symm {k : ℕ} (sk : Skel k) : sk.M.IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, Skel.M]
  by_cases hij : i = j
  · subst hij; rfl
  · rw [if_neg hij, if_neg (Ne.symm hij)]
    rcases lt_or_gt_of_ne hij with h | h
    · rw [if_neg (not_lt.2 h.le), if_pos h]
    · rw [if_pos h, if_neg (not_lt.2 h.le)]

theorem twoPowS_eq_rpow {V : Type*} [DecidableEq V] (P Q : List V)
    (h1 : 2 ^ nullity ((decomp P Q).sk.M + 1) ≤ Nm (decomp P Q).sk.M) :
    twoPowS P Q = (2 : ℝ) ^ (surplus (decomp P Q).sk.M) := by
  have hN : (0 : ℝ) < Nm (decomp P Q).sk.M := by
    have : 0 < Nm (decomp P Q).sk.M := lt_of_lt_of_le (by positivity) h1
    exact_mod_cast this
  unfold twoPowS surplus Skel.a
  rw [Real.rpow_sub (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hN,
    Real.rpow_natCast]

theorem geom_tail (a : ℝ) (ha : 0 < a) (x : ℝ) (N : ℕ) :
    ∑ k ∈ (range N).filter (fun k : ℕ => x ≤ k), Real.exp (-a * k) ≤
      Real.exp (-a * x / 2) / (1 - Real.exp (-a / 2)) := by
  set r := Real.exp (-a / 2) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by rw [hr, Real.exp_lt_one_iff]; linarith
  have hpt : ∀ k ∈ (range N).filter (fun k : ℕ => x ≤ k),
      Real.exp (-a * k) ≤ Real.exp (-a * x / 2) * r ^ k := by
    intro k hk
    have hxk := (mem_filter.1 hk).2
    rw [hr, ← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.2
    nlinarith
  calc ∑ k ∈ (range N).filter (fun k : ℕ => x ≤ k), Real.exp (-a * k)
      ≤ ∑ k ∈ (range N).filter (fun k : ℕ => x ≤ k), Real.exp (-a * x / 2) * r ^ k :=
        sum_le_sum hpt
    _ ≤ ∑ k ∈ range N, Real.exp (-a * x / 2) * r ^ k :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ = Real.exp (-a * x / 2) * ∑ k ∈ range N, r ^ k := by rw [mul_sum]
    _ ≤ Real.exp (-a * x / 2) * (1 / (1 - r)) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        rw [le_div_iff₀ (by linarith)]
        have := geom_sum_mul r N
        have hp : 0 ≤ r ^ N := pow_nonneg hr0 _
        nlinarith
    _ = Real.exp (-a * x / 2) / (1 - r) := by ring

section Assembly

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem walkMass_zero (d : ℕ) (u₀ u₁ : V) (E : List V → Prop) [DecidablePred E] :
    walkMass G d u₀ u₁ 0 E = 0 := by
  rw [walkMass_eq]
  apply sum_eq_zero
  intro Q hQ
  obtain ⟨hs, ht, hp⟩ := mem_wbase.1 hQ
  exfalso
  have : Q.length ≤ 1 := by unfold plen at hp; omega
  have := congrArg List.length ht
  simp at this
  omega

theorem sum_wt_spaths_le {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) :
    ∑ P ∈ spaths G, wt d P ≤ ((Fintype.card V : ℝ) + 1) ^ 3 := by
  have := sum_nbw_le (G := G) hd hdeg (spaths G) (Fintype.card V) (fun P hP => by
    have hs := (mem_spaths G).1 hP
    refine ⟨isNBW_of_spath hs, ?_⟩
    have := hs.2.1.length_le_card
    unfold plen; omega)
  have hn : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  refine le_trans (le_of_eq_of_le rfl this) ?_
  nlinarith [sq_nonneg (Fintype.card V : ℝ), mul_nonneg hn (sq_nonneg (Fintype.card V : ℝ))]

end Assembly

theorem cube_bound (x : ℝ) (hx : 0 ≤ x) : x * x * (x + 1) ≤ (x + 1) ^ 3 := by
  nlinarith [mul_nonneg hx hx]

theorem rpow_mono_exp {N a b : ℝ} (hN : 1 ≤ N) (hab : a ≤ b) : N ^ a ≤ N ^ b :=
  Real.rpow_le_rpow_of_exponent_le hN hab

/-- **§5, the tail bound**, from the statements of Lemma 1 (`s ≥ 0`), Lemma 3, Lemma 4 and the
three facts of §4. -/
theorem tail_assembly (d : ℕ) (hd : 2 ≤ d)
    (H1 : ∀ {k : ℕ} (M : Matrix (Fin k) (Fin k) (ZMod 2)), M.IsSymm → 2 ^ nullity (M + 1) ≤ Nm M)
    (H3 : ∃ C : ℝ, 0 < C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) →
        ∑ P ∈ spaths G, ∑ Q ∈ spaths G, wt d P * wt d Q * twoPowS P Q ≤
          C * ((Fintype.card V : ℝ) + 1) ^ C)
    (H4 : ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) (sk : Skel k), (gaps sk : ℝ) ≤ C * bcut (sk.M + 1))
    (HM : ∃ c' c C : ℝ, 0 < c' ∧ 0 < c ∧ 0 < C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) →
        ∀ (P : List V), IsSPath G P → ∀ (u₀ u₁ : V) (l h : ℕ), 1 ≤ l →
          walkMass G d u₀ u₁ l (fun Q => h ≤ common P Q ∧ ((decomp P Q).k : ℝ) < c' * h) ≤
            C * Real.exp (-c * h))
    (HW : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) →
        ∀ (P : List V), IsSPath G P → ∀ (u₀ u₁ : V) (l k : ℕ) (δ : ℝ), 1 ≤ l → 0 < δ → δ < 1 →
          walkMass G d u₀ u₁ l (fun Q => (decomp P Q).k = k ∧
            (bcut ((decomp P Q).sk.M + 1) : ℝ) >
              C * (surplus (decomp P Q).sk.M + 3 + δ * k)) ≤ C * Real.exp (-c * δ ^ 2 * k))
    (HF : ∃ η c C : ℝ, 0 < η ∧ 0 < c ∧ 0 < C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) →
        ∀ (P : List V), IsSPath G P → ∀ (u₀ u₁ : V) (l k : ℕ), 1 ≤ l →
          walkMass G d u₀ u₁ l (fun Q => (decomp P Q).k = k ∧
            (gaps (decomp P Q).sk : ℝ) ≤ η * k) ≤
            C * ((Fintype.card V : ℝ) + 1) ^ C * Real.exp (-c * k)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ h : ℕ,
        ∑ P ∈ spaths G, ∑ Q ∈ (spaths G).filter (fun Q => h ≤ common P Q), wt d P * wt d Q ≤
          C * ((Fintype.card V : ℝ) + 1) ^ C * Real.exp (-c * h) := by
  obtain ⟨C₃, hC₃, h3⟩ := H3
  obtain ⟨C₅, hC₅, h4⟩ := H4
  obtain ⟨c', c₁, C₁, hc', hc₁, hC₁, hm⟩ := HM
  obtain ⟨c₂, C₂, hc₂, hC₂, hw⟩ := HW
  obtain ⟨η, c₄, C₄, hη, hc₄, hC₄, hf⟩ := HF
  -- constants
  set δ : ℝ := min (1 / 2) (η / (4 * C₅ * C₂)) with hδ
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hδη : δ ≤ η / (4 * C₅ * C₂) := min_le_right _ _
  set K₀ : ℝ := 6 * C₅ * C₂ / η with hK₀
  set H₀ : ℝ := max 2 (K₀ / c') with hH₀
  set a₂ : ℝ := c₂ * δ ^ 2 with ha₂
  have ha₂0 : 0 < a₂ := by positivity
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c : ℝ := min (min (δ * c' * Real.log 2) c₁) (min (a₂ * c' / 2) (c₄ * c' / 2)) with hc
  have hc0 : 0 < c := lt_min (lt_min (by positivity) hc₁) (lt_min (by positivity) (by positivity))
  have hcA : c ≤ δ * c' * Real.log 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hcB : c ≤ c₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hcC : c ≤ a₂ * c' / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hcD : c ≤ c₄ * c' / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hq2 : 0 < 1 - Real.exp (-a₂ / 2) := by
    have : Real.exp (-a₂ / 2) < 1 := by rw [Real.exp_lt_one_iff]; linarith
    linarith
  have hq4 : 0 < 1 - Real.exp (-c₄ / 2) := by
    have : Real.exp (-c₄ / 2) < 1 := by rw [Real.exp_lt_one_iff]; linarith
    linarith
  set KA : ℝ := C₁ + C₂ / (1 - Real.exp (-a₂ / 2)) + C₄ / (1 - Real.exp (-c₄ / 2)) with hKA
  have hKA0 : 0 < KA := by positivity
  set Cf : ℝ := C₃ + KA + Real.exp (c * H₀) + C₄ + 7 with hCf
  have hCf0 : 0 < Cf := by positivity
  refine ⟨c, Cf, hc0, hCf0, fun V _ _ G _ hdeg h => ?_⟩
  set n := Fintype.card V with hn
  set N : ℝ := (n : ℝ) + 1 with hN
  have hN1 : 1 ≤ N := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg _; linarith
  have hN0 : 0 < N := by linarith
  have hd1 : 1 ≤ d := by omega
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd1
  have hwt : ∀ P : List V, 0 ≤ wt d P := fun P => by unfold wt; positivity
  have hW1 := sum_wt_spaths_le (G := G) hd1 hdeg
  have hW0 : 0 ≤ ∑ P ∈ spaths G, wt d P := sum_nonneg fun P _ => hwt P
  -- powers of `N`
  have hpow : ∀ x : ℝ, x ≤ Cf → N ^ x ≤ N ^ Cf := fun x hx => rpow_mono_exp hN1 hx
  have hN6 : N ^ 6 = N ^ (6 : ℝ) := by exact_mod_cast (Real.rpow_natCast N 6).symm
  have hT0 : 0 ≤ ∑ P ∈ spaths G, ∑ Q ∈ (spaths G).filter (fun Q => h ≤ common P Q),
      wt d P * wt d Q := sum_nonneg fun P _ => sum_nonneg fun Q _ => mul_nonneg (hwt P) (hwt Q)
  -- the total mass of pairs
  have htot : ∑ P ∈ spaths G, ∑ Q ∈ (spaths G).filter (fun Q => h ≤ common P Q),
      wt d P * wt d Q ≤ N ^ (6 : ℝ) := by
    calc _ ≤ ∑ P ∈ spaths G, ∑ Q ∈ spaths G, wt d P * wt d Q :=
          sum_le_sum fun P _ => sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            (fun Q _ _ => mul_nonneg (hwt P) (hwt Q))
      _ = (∑ P ∈ spaths G, wt d P) ^ 2 := by rw [sq, sum_mul_sum]
      _ ≤ (N ^ 3) ^ 2 := pow_le_pow_left₀ hW0 hW1 2
      _ = N ^ (6 : ℝ) := by rw [← hN6]; ring
  by_cases hh : (h : ℝ) < H₀
  · -- bounded `h`
    have h1 : 1 ≤ Real.exp (c * H₀) * Real.exp (-c * h) := by
      rw [← Real.exp_add]; apply Real.one_le_exp; nlinarith
    calc _ ≤ N ^ (6 : ℝ) := htot
      _ ≤ N ^ Cf := hpow 6 (by linarith [Real.exp_pos (c * H₀)])
      _ ≤ N ^ Cf * (Real.exp (c * H₀) * Real.exp (-c * h)) :=
          le_mul_of_one_le_right (by positivity) h1
      _ ≤ Cf * N ^ Cf * Real.exp (-c * h) := by
          have : Real.exp (c * H₀) ≤ Cf := by linarith
          have hp : 0 ≤ N ^ Cf := by positivity
          have he : 0 ≤ Real.exp (-c * h) := (Real.exp_pos _).le
          calc N ^ Cf * (Real.exp (c * H₀) * Real.exp (-c * h))
              = Real.exp (c * H₀) * N ^ Cf * Real.exp (-c * h) := by ring
            _ ≤ Cf * N ^ Cf * Real.exp (-c * h) := by gcongr
  push Not at hh
  have hh2 : (2 : ℝ) ≤ h := le_trans (le_max_left _ _) hh
  have hK₀h : K₀ ≤ c' * h := by
    have := le_trans (le_max_right _ _) hh
    rw [div_le_iff₀ hc'] at this
    linarith
  have hh0 : (0 : ℝ) ≤ h := by linarith
  -- the walk-mass bound for the pairs outside the Lemma 3 event
  set Bh : ℝ := KA * N ^ C₄ * Real.exp (-c * h) with hBh
  have hBh0 : 0 ≤ Bh := by positivity
  have hNC4 : 1 ≤ N ^ C₄ := Real.one_le_rpow hN1 hC₄.le
  have hwm : ∀ P ∈ spaths G, ∀ u₀ u₁ : V, ∀ l : ℕ,
      walkMass G d u₀ u₁ l (fun Q => h ≤ common P Q ∧
        ¬ (c' * h ≤ (decomp P Q).k ∧ δ * (decomp P Q).k ≤ surplus (decomp P Q).sk.M)) ≤ Bh := by
    intro P hP u₀ u₁ l
    have hPs := (mem_spaths G).1 hP
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · rw [walkMass_zero]; exact hBh0
    set M := (wbase G u₀ u₁ l).sup (fun Q => (decomp P Q).k) + 1 with hM
    set Ks := (range M).filter (fun k : ℕ => c' * h ≤ k) with hKs
    have hsplit := walkMass_le_sum (G := G) d u₀ u₁ l (fun Q => h ≤ common P Q ∧
        ¬ (c' * h ≤ (decomp P Q).k ∧ δ * (decomp P Q).k ≤ surplus (decomp P Q).sk.M))
      (fun Q => h ≤ common P Q ∧ ((decomp P Q).k : ℝ) < c' * h) Ks
      (fun k Q => ((decomp P Q).k = k ∧ (bcut ((decomp P Q).sk.M + 1) : ℝ) >
          C₂ * (surplus (decomp P Q).sk.M + 3 + δ * k)) ∨
        ((decomp P Q).k = k ∧ (gaps (decomp P Q).sk : ℝ) ≤ η * k)) (by
      rintro Q hQ ⟨hcom, hnot⟩
      by_cases hk : ((decomp P Q).k : ℝ) < c' * h
      · exact Or.inl ⟨hcom, hk⟩
      · right
        push Not at hk
        have hs : surplus (decomp P Q).sk.M < δ * (decomp P Q).k := by
          by_contra hs; push Not at hs; exact hnot ⟨hk, hs⟩
        refine ⟨(decomp P Q).k, ?_, ?_⟩
        · rw [hKs, mem_filter, mem_range]
          exact ⟨Nat.lt_succ_of_le (le_sup (f := fun Q => (decomp P Q).k) hQ), hk⟩
        · by_cases hb : (bcut ((decomp P Q).sk.M + 1) : ℝ) >
              C₂ * (surplus (decomp P Q).sk.M + 3 + δ * (decomp P Q).k)
          · exact Or.inl ⟨rfl, hb⟩
          · right
            refine ⟨rfl, ?_⟩
            push Not at hb
            have hg := h4 _ (decomp P Q).sk
            set kk : ℝ := ((decomp P Q).k : ℝ) with hkk
            have hkK : K₀ ≤ kk := le_trans hK₀h hk
            have e1 : δ * (4 * C₅ * C₂) ≤ η := (le_div_iff₀ (by positivity)).1 hδη
            have e2 : 6 * C₅ * C₂ ≤ kk * η := (div_le_iff₀ hη).1 hkK
            have e3 : (C₅ : ℝ) * bcut ((decomp P Q).sk.M + 1) ≤
                C₅ * (C₂ * (surplus (decomp P Q).sk.M + 3 + δ * kk)) :=
              mul_le_mul_of_nonneg_left hb hC₅.le
            have e4 : C₅ * C₂ * surplus (decomp P Q).sk.M ≤ C₅ * C₂ * (δ * kk) :=
              mul_le_mul_of_nonneg_left hs.le (by positivity)
            have hk0 : 0 ≤ kk := le_trans (by positivity) hkK
            have e5 : δ * (4 * C₅ * C₂) * kk ≤ η * kk := mul_le_mul_of_nonneg_right e1 hk0
            have e6 : C₅ * (C₂ * (surplus (decomp P Q).sk.M + 3 + δ * kk)) =
                C₅ * C₂ * surplus (decomp P Q).sk.M + 3 * (C₅ * C₂) + C₅ * C₂ * (δ * kk) := by
              ring
            have e7 : δ * (4 * C₅ * C₂) * kk = 4 * (C₅ * C₂ * (δ * kk)) := by ring
            linarith)
    have hMM := hm V G hdeg P hPs u₀ u₁ l h hl
    have hK : ∑ k ∈ Ks, walkMass G d u₀ u₁ l (fun Q => ((decomp P Q).k = k ∧
        (bcut ((decomp P Q).sk.M + 1) : ℝ) > C₂ * (surplus (decomp P Q).sk.M + 3 + δ * k)) ∨
          ((decomp P Q).k = k ∧ (gaps (decomp P Q).sk : ℝ) ≤ η * k)) ≤
        ∑ k ∈ Ks, (C₂ * Real.exp (-a₂ * k) + C₄ * N ^ C₄ * Real.exp (-c₄ * k)) := by
      refine sum_le_sum fun k _ => ?_
      refine le_trans (walkMass_le_add (G := G) d u₀ u₁ l _ _ _ (fun Q _ hQ => hQ)) ?_
      have h1 := hw V G hdeg P hPs u₀ u₁ l k δ hl hδ0 hδ1
      have h2 := hf V G hdeg P hPs u₀ u₁ l k hl
      have e : -c₂ * δ ^ 2 * (k : ℝ) = -a₂ * k := by rw [ha₂]; ring
      rw [e] at h1
      exact add_le_add h1 h2
    have hg2 := geom_tail a₂ ha₂0 (c' * h) M
    have hg4 := geom_tail c₄ hc₄ (c' * h) M
    rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hK
    have hx1 : Real.exp (-c₁ * h) ≤ Real.exp (-c * h) := Real.exp_le_exp.2 (by
      have := mul_le_mul_of_nonneg_right hcB hh0; linarith)
    have hx2 : Real.exp (-a₂ * (c' * h) / 2) ≤ Real.exp (-c * h) := Real.exp_le_exp.2 (by
      have := mul_le_mul_of_nonneg_right hcC hh0
      have e : a₂ * c' / 2 * h = a₂ * (c' * h) / 2 := by ring
      linarith)
    have hx4 : Real.exp (-c₄ * (c' * h) / 2) ≤ Real.exp (-c * h) := Real.exp_le_exp.2 (by
      have := mul_le_mul_of_nonneg_right hcD hh0
      have e : c₄ * c' / 2 * h = c₄ * (c' * h) / 2 := by ring
      linarith)
    have hE : 0 ≤ Real.exp (-c * h) := (Real.exp_pos _).le
    have t1 : C₂ * ∑ k ∈ Ks, Real.exp (-a₂ * k) ≤
        C₂ / (1 - Real.exp (-a₂ / 2)) * Real.exp (-c * h) := by
      calc C₂ * ∑ k ∈ Ks, Real.exp (-a₂ * k)
          ≤ C₂ * (Real.exp (-a₂ * (c' * h) / 2) / (1 - Real.exp (-a₂ / 2))) :=
            mul_le_mul_of_nonneg_left hg2 hC₂.le
        _ ≤ C₂ * (Real.exp (-c * h) / (1 - Real.exp (-a₂ / 2))) := by gcongr
        _ = C₂ / (1 - Real.exp (-a₂ / 2)) * Real.exp (-c * h) := by ring
    have t2 : C₄ * N ^ C₄ * ∑ k ∈ Ks, Real.exp (-c₄ * k) ≤
        C₄ / (1 - Real.exp (-c₄ / 2)) * N ^ C₄ * Real.exp (-c * h) := by
      calc C₄ * N ^ C₄ * ∑ k ∈ Ks, Real.exp (-c₄ * k)
          ≤ C₄ * N ^ C₄ * (Real.exp (-c₄ * (c' * h) / 2) / (1 - Real.exp (-c₄ / 2))) :=
            mul_le_mul_of_nonneg_left hg4 (by positivity)
        _ ≤ C₄ * N ^ C₄ * (Real.exp (-c * h) / (1 - Real.exp (-c₄ / 2))) := by gcongr
        _ = C₄ / (1 - Real.exp (-c₄ / 2)) * N ^ C₄ * Real.exp (-c * h) := by ring
    have t0 : C₁ * Real.exp (-c₁ * h) ≤ C₁ * N ^ C₄ * Real.exp (-c * h) := by
      calc C₁ * Real.exp (-c₁ * h) ≤ C₁ * Real.exp (-c * h) :=
            mul_le_mul_of_nonneg_left hx1 hC₁.le
        _ ≤ C₁ * N ^ C₄ * Real.exp (-c * h) := by
            have : C₁ * Real.exp (-c * h) * 1 ≤ C₁ * Real.exp (-c * h) * N ^ C₄ :=
              mul_le_mul_of_nonneg_left hNC4 (by positivity)
            linarith
    have t1' : C₂ / (1 - Real.exp (-a₂ / 2)) * Real.exp (-c * h) ≤
        C₂ / (1 - Real.exp (-a₂ / 2)) * N ^ C₄ * Real.exp (-c * h) := by
      have : C₂ / (1 - Real.exp (-a₂ / 2)) * Real.exp (-c * h) * 1 ≤
          C₂ / (1 - Real.exp (-a₂ / 2)) * Real.exp (-c * h) * N ^ C₄ :=
        mul_le_mul_of_nonneg_left hNC4 (by positivity)
      linarith
    calc _ ≤ _ := hsplit
      _ ≤ C₁ * Real.exp (-c₁ * h) + (C₂ * ∑ k ∈ Ks, Real.exp (-a₂ * k) +
            C₄ * N ^ C₄ * ∑ k ∈ Ks, Real.exp (-c₄ * k)) := add_le_add hMM hK
      _ ≤ Bh := by
          have hBe : Bh = C₁ * N ^ C₄ * Real.exp (-c * h) +
              C₂ / (1 - Real.exp (-a₂ / 2)) * N ^ C₄ * Real.exp (-c * h) +
              C₄ / (1 - Real.exp (-c₄ / 2)) * N ^ C₄ * Real.exp (-c * h) := by
            rw [hBh, hKA]; ring
          linarith [t0, t1, t1', t2]
  -- splitting off the Lemma 3 event
  set eI : ℝ := Real.exp (-(δ * c' * h) * Real.log 2) with heI
  have hspl : ∀ P ∈ spaths G, ∑ Q ∈ (spaths G).filter (fun Q => h ≤ common P Q),
      wt d P * wt d Q ≤
        ∑ Q ∈ spaths G, wt d P * wt d Q * twoPowS P Q * eI + wt d P * (N ^ 3 * Bh) := by
    intro P hP
    rw [← sum_filter_add_sum_filter_not ((spaths G).filter (fun Q => h ≤ common P Q))
      (fun Q => c' * h ≤ (decomp P Q).k ∧ δ * (decomp P Q).k ≤ surplus (decomp P Q).sk.M)]
    apply add_le_add
    · have hpt : ∀ Q ∈ ((spaths G).filter (fun Q => h ≤ common P Q)).filter
          (fun Q => c' * h ≤ (decomp P Q).k ∧ δ * (decomp P Q).k ≤ surplus (decomp P Q).sk.M),
          wt d P * wt d Q ≤ wt d P * wt d Q * twoPowS P Q * eI := by
        intro Q hQ
        obtain ⟨hk, hs⟩ := (mem_filter.1 hQ).2
        rw [twoPowS_eq_rpow P Q (H1 _ (skel_M_symm _)), Real.rpow_def_of_pos (by norm_num), heI,
          mul_assoc (wt d P * wt d Q), ← Real.exp_add]
        have : 0 ≤ Real.log 2 * surplus (decomp P Q).sk.M + -(δ * c' * h) * Real.log 2 := by
          have h1 : δ * (c' * h) ≤ δ * (decomp P Q).k := mul_le_mul_of_nonneg_left hk hδ0.le
          have h2 : δ * c' * h ≤ surplus (decomp P Q).sk.M := by
            have e : δ * (c' * h) = δ * c' * h := by ring
            linarith
          have h3 := mul_nonneg (sub_nonneg.2 h2) hl2.le
          have e : Real.log 2 * surplus (decomp P Q).sk.M + -(δ * c' * h) * Real.log 2 =
              (surplus (decomp P Q).sk.M - δ * c' * h) * Real.log 2 := by ring
          rw [e]; exact h3
        have := Real.one_le_exp this
        have h0 : 0 ≤ wt d P * wt d Q := mul_nonneg (hwt P) (hwt Q)
        exact le_mul_of_one_le_right h0 this
      refine le_trans (sum_le_sum hpt) (sum_le_sum_of_subset_of_nonneg
        (fun Q hQ => (mem_filter.1 (mem_filter.1 hQ).1).1) (fun Q _ _ => ?_))
      have : 0 ≤ twoPowS P Q := by unfold twoPowS; positivity
      have := hwt P; have := hwt Q
      positivity
    · rw [filter_filter, ← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (hwt P)
      refine le_trans (sum_spaths_le (G := G) hd1 _) ?_
      have hc0' : ((spaths G).filter (fun Q => (h ≤ common P Q ∧
          ¬ (c' * h ≤ (decomp P Q).k ∧ δ * (decomp P Q).k ≤ surplus (decomp P Q).sk.M)) ∧
            plen Q = 0)).card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        rintro Q hQ ⟨⟨hcom, -⟩, hp⟩
        have hs := (mem_spaths G).1 hQ
        have hlen : Q.length = 1 := by
          unfold plen at hp
          have := List.length_pos_of_ne_nil hs.1
          omega
        have : common P Q ≤ 1 := by
          unfold common
          refine (card_le_card inter_subset_right).trans ?_
          exact (List.toFinset_card_le Q).trans hlen.le
        have : (h : ℝ) ≤ 1 := by exact_mod_cast hcom.trans this
        linarith
      rw [hc0', Nat.cast_zero, zero_add]
      have hle : ∀ u₀ u₁ : V, ∀ l ∈ range (n + 1), (d : ℝ)⁻¹ * walkMass G d u₀ u₁ l
          (fun Q => h ≤ common P Q ∧
            ¬ (c' * h ≤ (decomp P Q).k ∧ δ * (decomp P Q).k ≤ surplus (decomp P Q).sk.M)) ≤ Bh := by
        intro u₀ u₁ l _
        have hw0 := walkMass_nonneg (G := G) d u₀ u₁ l (fun Q => h ≤ common P Q ∧
            ¬ (c' * h ≤ (decomp P Q).k ∧ δ * (decomp P Q).k ≤ surplus (decomp P Q).sk.M))
        have hdi : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hd1)
        have := hwm P hP u₀ u₁ l
        calc (d : ℝ)⁻¹ * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hdi hw0
          _ ≤ Bh := by rw [one_mul]; exact this
      calc ∑ u₀ : V, ∑ u₁ : V, ∑ l ∈ range (n + 1), (d : ℝ)⁻¹ * walkMass G d u₀ u₁ l _
          ≤ ∑ u₀ : V, ∑ u₁ : V, ∑ l ∈ range (n + 1), Bh :=
            sum_le_sum fun u₀ _ => sum_le_sum fun u₁ _ => sum_le_sum fun l hl => hle u₀ u₁ l hl
        _ = (n : ℝ) * n * (n + 1) * Bh := by
            simp only [sum_const, card_range, card_univ, nsmul_eq_mul]; push_cast; ring
        _ ≤ N ^ 3 * Bh := by
            apply mul_le_mul_of_nonneg_right _ hBh0
            rw [hN]; exact cube_bound _ (Nat.cast_nonneg _)
  -- summing over the first path
  have hI := h3 V G hdeg
  have hsum : ∑ P ∈ spaths G, ∑ Q ∈ (spaths G).filter (fun Q => h ≤ common P Q),
      wt d P * wt d Q ≤ eI * (C₃ * N ^ C₃) + N ^ 3 * Bh * N ^ 3 := by
    calc _ ≤ ∑ P ∈ spaths G, (∑ Q ∈ spaths G, wt d P * wt d Q * twoPowS P Q * eI +
          wt d P * (N ^ 3 * Bh)) := sum_le_sum hspl
      _ = eI * ∑ P ∈ spaths G, ∑ Q ∈ spaths G, wt d P * wt d Q * twoPowS P Q +
          N ^ 3 * Bh * ∑ P ∈ spaths G, wt d P := by
          rw [sum_add_distrib, mul_sum, mul_sum]
          congr 1
          · refine sum_congr rfl fun P _ => ?_
            rw [mul_sum]; exact sum_congr rfl fun Q _ => by ring
          · exact sum_congr rfl fun P _ => by ring
      _ ≤ eI * (C₃ * N ^ C₃) + N ^ 3 * Bh * N ^ 3 := by
          gcongr
  -- final constants
  have heI : eI ≤ Real.exp (-c * h) := Real.exp_le_exp.2 (by
    have := mul_le_mul_of_nonneg_right hcA hh0
    have e : δ * c' * Real.log 2 * h = δ * c' * h * Real.log 2 := by ring
    linarith)
  have hE0 : 0 ≤ Real.exp (-c * h) := (Real.exp_pos _).le
  have hp3 : N ^ C₃ ≤ N ^ Cf := hpow C₃ (by linarith [Real.exp_pos (c * H₀)])
  have hp6 : N ^ 3 * N ^ C₄ * N ^ 3 ≤ N ^ Cf := by
    have e : N ^ 3 * N ^ C₄ * N ^ 3 = N ^ (C₄ + 6) := by
      rw [Real.rpow_add hN0, ← hN6]
      ring
    rw [e]
    exact hpow _ (by linarith [Real.exp_pos (c * H₀)])
  calc _ ≤ eI * (C₃ * N ^ C₃) + N ^ 3 * Bh * N ^ 3 := hsum
    _ ≤ Real.exp (-c * h) * (C₃ * N ^ Cf) +
        KA * (N ^ 3 * N ^ C₄ * N ^ 3) * Real.exp (-c * h) := by
        apply add_le_add
        · exact mul_le_mul heI (mul_le_mul_of_nonneg_left hp3 hC₃.le) (by positivity) hE0
        · rw [hBh]; apply le_of_eq; ring
    _ ≤ Real.exp (-c * h) * (C₃ * N ^ Cf) + KA * N ^ Cf * Real.exp (-c * h) := by
        gcongr
    _ ≤ Cf * N ^ Cf * Real.exp (-c * h) := by
        have hNf : 0 ≤ N ^ Cf := by positivity
        have : C₃ + KA ≤ Cf := by linarith [Real.exp_pos (c * H₀)]
        have e : Real.exp (-c * h) * (C₃ * N ^ Cf) + KA * N ^ Cf * Real.exp (-c * h) =
            (C₃ + KA) * (N ^ Cf * Real.exp (-c * h)) := by ring
        rw [e, mul_assoc]
        exact mul_le_mul_of_nonneg_right this (by positivity)

end CritFPTAS.IntersectionBound
