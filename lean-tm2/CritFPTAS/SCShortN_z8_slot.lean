import CritFPTAS.SCShortDefs

/-!
# Proof of `z8_slot` (`SCShortN_z8_slot`, sorry-free)

Source: `proof/shortening.md:105–112`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCShort

open Finset
open CritFPTAS.Probe2Layout
open CritFPTAS.SC.Proj

private lemma routeE_card {n : ℕ} (z : Pos n) : (routeE z).card = z.length := by
  unfold routeE
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb hab
  simp only [Finset.mem_coe, Finset.mem_range] at ha hb
  have hlen := congrArg List.length hab
  simp only [List.length_take, Nat.min_eq_left (by omega : a + 1 ≤ z.length),
    Nat.min_eq_left (by omega : b + 1 ≤ z.length)] at hlen
  omega

private lemma unionLen_singleton {n : ℕ} (z : Pos n) : unionLen [z] = z.length := by
  simp [unionLen, routeE_card]

private lemma unionLen_pair_le {n : ℕ} (z q : Pos n) :
    unionLen [z, q] ≤ z.length + q.length := by
  simp only [unionLen, List.foldr_cons, List.foldr_nil, Finset.union_empty]
  exact (Finset.card_union_le _ _).trans (by rw [routeE_card, routeE_card])

private lemma m0_le_two_mul {n : ℕ} {T0 : PTree n} {R : ℕ}
    (hR : ∀ p ∈ allPos T0, p.length ≤ R) (ℓ : ShortLabel n)
    (hℓ : ∀ z ∈ ℓ.routes, z ∈ allPos T0) : ℓ.m0 ≤ 2 * R := by
  rcases ℓ with ⟨z, _ | q⟩ | ⟨z, _ | q, g⟩ | g | _
  · have hz := hR z (hℓ z (by simp [ShortLabel.routes]))
    simp only [ShortLabel.m0, ShortLabel.routes, unionLen_singleton]
    omega
  · have hz := hR z (hℓ z (by simp [ShortLabel.routes]))
    have hq := hR q (hℓ q (by simp [ShortLabel.routes]))
    have hpair := unionLen_pair_le z q
    simp only [ShortLabel.m0, ShortLabel.routes]
    omega
  · have hz := hR z (hℓ z (by simp [ShortLabel.routes]))
    simp only [ShortLabel.m0, ShortLabel.routes, unionLen_singleton]
    omega
  · have hz := hR z (hℓ z (by simp [ShortLabel.routes]))
    have hq := hR q (hℓ q (by simp [ShortLabel.routes]))
    have hpair := unionLen_pair_le z q
    simp only [ShortLabel.m0, ShortLabel.routes]
    omega
  · simp [ShortLabel.m0, ShortLabel.routes, unionLen]
  · simp [ShortLabel.m0, ShortLabel.routes, unionLen]

private lemma z1W_nonneg {n : ℕ} (d Blast : ℕ) (lam : ℝ) (T0 : PTree n)
    (Ostar : Finset ℕ) (mult : ℕ → ℕ) (isWit : Pos n → ℕ → Prop) (v : Pos n) :
    0 ≤ z1W d Blast lam T0 Ostar mult isWit v := by
  unfold z1W
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun w _ => Finset.sum_nonneg fun o _ => ?_)
  split_ifs
  · exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · exact le_rfl

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {s t : Finset α}
    {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hi : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg fun x _ => hf x
  linarith

private lemma pow6_le_exp {α : ℝ} (hα : 0 < α) (R : ℕ) :
    ((R : ℝ) + 1) ^ 6 ≤ (720 * Real.exp α / α ^ 6) * Real.exp (α * (R : ℝ)) := by
  have hx : 0 ≤ α * ((R : ℝ) + 1) := by positivity
  have h := Real.pow_div_factorial_le_exp (α * ((R : ℝ) + 1)) hx 6
  have hfact : ((Nat.factorial 6 : ℕ) : ℝ) = 720 := by norm_num [Nat.factorial]
  rw [hfact, mul_pow, show α * ((R : ℝ) + 1) = α + α * (R : ℝ) by ring, Real.exp_add] at h
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 720)] at h
  have hα6 : 0 < α ^ 6 := pow_pos hα 6
  rw [show (720 * Real.exp α / α ^ 6) * Real.exp (α * (R : ℝ)) =
      (Real.exp α * Real.exp (α * (R : ℝ)) * 720) / α ^ 6 by ring]
  rw [le_div_iff₀ hα6, mul_comm]
  exact h

/-- Proof of node `z8_slot` (`proof/shortening.md:105`). -/
theorem z8_slot_proof (n : ℕ) : Z3Stmt n → TreeExtSumStmt n → Z8Stmt n := by
  intro hZ3 hExt hn lam η Cg hlam0 hlam1 hη hCg
  have hd_gt1 : (1 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 < n + 1 by omega)
  have hd_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := lt_trans zero_lt_one hd_gt1
  have hd1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := hd_gt1.le
  have hlog_pos : 0 < Real.log ((n + 1 : ℕ) : ℝ) := Real.log_pos hd_gt1
  set ε : ℝ := min (lam / 2) (η / (6 * Real.log ((n + 1 : ℕ) : ℝ)))
  set c : ℝ := η / (3 * ((Cg : ℝ) + 2))
  set Cη : ℝ := 8 * ((Cg : ℝ) + 2) * Real.exp (c * (Cg : ℝ)) *
    (720 * Real.exp (η / 3) / (η / 3) ^ 6)
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  have hε_lt_lam : ε < lam := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hε_lt1 : ε < 1 := lt_trans hε_lt_lam hlam1
  have hc_pos : 0 < c := by positivity
  have hCη_nn : 0 ≤ Cη := by positivity
  refine ⟨ε, c, Cη, hε_pos, hε_lt_lam, hc_pos, hCη_nn, ?_⟩
  intro Blast L b T0 R hR Ostar mult isWit hMult W labs Dsup Cz hCz hLabs hD
  set H : Finset (Pos n) := (halfSet L b T0 W).filter (fun y => y.length ≤ R)
  set P : Finset (Pos n) := allPos T0
  set G : Finset ℕ := Finset.range (Cg * (1 + R) + 1)
  have hInner : ∀ y ∈ H,
      ∑ ℓ ∈ labs, dpow n ((1 - ε) * (unionLen (y :: ℓ.routes) : ℝ)) ≤
        4 * ((Cg : ℝ) + 2) * ((R : ℝ) + 1) ^ 5 * ((n + 1 : ℕ) : ℝ) ^ (2 * ε * (R : ℝ)) *
          dpow n ((1 - ε) * (y.length : ℝ)) := by
    intro y hy
    have hyR : y.length ≤ R := (Finset.mem_filter.mp hy).2
    let f : ShortLabel n → ℝ := fun ℓ => dpow n ((1 - ε) * (unionLen (y :: ℓ.routes) : ℝ))
    have hf_nn : ∀ ℓ, 0 ≤ f ℓ := fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
    let U1 : Finset (ShortLabel n) := P.image (fun z => ShortLabel.unswitched z none)
    let U2 : Finset (ShortLabel n) := (P ×ˢ P).image (fun p => ShortLabel.unswitched p.1 (some p.2))
    let U3 : Finset (ShortLabel n) := (G ×ˢ P).image (fun p => ShortLabel.switchDiff p.2 none p.1)
    let U4 : Finset (ShortLabel n) :=
      (G ×ˢ (P ×ˢ P)).image (fun p => ShortLabel.switchDiff p.2.1 (some p.2.2) p.1)
    let U5 : Finset (ShortLabel n) := G.image ShortLabel.stoppedLink
    let U6 : Finset (ShortLabel n) := {ShortLabel.forecast}
    have hsub : labs ⊆ U1 ∪ U2 ∪ U3 ∪ U4 ∪ U5 ∪ U6 := by
      intro ℓ hℓ
      obtain ⟨hroutes, hg⟩ := hLabs ℓ hℓ
      rcases ℓ with ⟨z, _ | q⟩ | ⟨z, _ | q, g⟩ | g | _
      · have hz : z ∈ P := hroutes z (by simp [ShortLabel.routes])
        have h1 : ShortLabel.unswitched z none ∈ U1 := Finset.mem_image.mpr ⟨z, hz, rfl⟩
        simp only [Finset.mem_union]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h1))))
      · have hz : z ∈ P := hroutes z (by simp [ShortLabel.routes])
        have hq : q ∈ P := hroutes q (by simp [ShortLabel.routes])
        have h2 : ShortLabel.unswitched z (some q) ∈ U2 :=
          Finset.mem_image.mpr ⟨(z, q), Finset.mem_product.mpr ⟨hz, hq⟩, rfl⟩
        simp only [Finset.mem_union]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h2))))
      · have hz : z ∈ P := hroutes z (by simp [ShortLabel.routes])
        have hgG : g ∈ G := Finset.mem_range.mpr (by simp only [ShortLabel.gDist] at hg; omega)
        have h3 : ShortLabel.switchDiff z none g ∈ U3 :=
          Finset.mem_image.mpr ⟨(g, z), Finset.mem_product.mpr ⟨hgG, hz⟩, rfl⟩
        simp only [Finset.mem_union]
        exact Or.inl (Or.inl (Or.inl (Or.inr h3)))
      · have hz : z ∈ P := hroutes z (by simp [ShortLabel.routes])
        have hq : q ∈ P := hroutes q (by simp [ShortLabel.routes])
        have hgG : g ∈ G := Finset.mem_range.mpr (by simp only [ShortLabel.gDist] at hg; omega)
        have h4 : ShortLabel.switchDiff z (some q) g ∈ U4 :=
          Finset.mem_image.mpr
            ⟨(g, (z, q)), Finset.mem_product.mpr ⟨hgG, Finset.mem_product.mpr ⟨hz, hq⟩⟩, rfl⟩
        simp only [Finset.mem_union]
        exact Or.inl (Or.inl (Or.inr h4))
      · have hgG : g ∈ G := Finset.mem_range.mpr (by simp only [ShortLabel.gDist] at hg; omega)
        have h5 : ShortLabel.stoppedLink g ∈ U5 := Finset.mem_image.mpr ⟨g, hgG, rfl⟩
        simp only [Finset.mem_union]
        exact Or.inl (Or.inr h5)
      · simp only [Finset.mem_union, U6, Finset.mem_singleton]
        exact Or.inr trivial
    set E1 : ℝ := ∑ z ∈ P, dpow n ((1 - ε) * (unionLen [y, z] : ℝ))
    set E2 : ℝ := ∑ z ∈ P, ∑ q ∈ P, dpow n ((1 - ε) * (unionLen [y, z, q] : ℝ))
    set Ey : ℝ := dpow n ((1 - ε) * (y.length : ℝ))
    have hU1 : ∑ ℓ ∈ U1, f ℓ = E1 := by
      rw [Finset.sum_image (by intro a _ b _ h; cases h; rfl)]
      rfl
    have hU2 : ∑ ℓ ∈ U2, f ℓ = E2 := by
      rw [Finset.sum_image (by rintro ⟨a1, a2⟩ _ ⟨b1, b2⟩ _ h; cases h; rfl), Finset.sum_product]
      rfl
    have hU3 : ∑ ℓ ∈ U3, f ℓ = (G.card : ℝ) * E1 := by
      rw [Finset.sum_image (by rintro ⟨g1, z1⟩ _ ⟨g2, z2⟩ _ h; cases h; rfl), Finset.sum_product]
      simp [f, ShortLabel.routes, E1, Finset.sum_const, nsmul_eq_mul]
    have hU4 : ∑ ℓ ∈ U4, f ℓ = (G.card : ℝ) * E2 := by
      rw [Finset.sum_image (by rintro ⟨g1, z1, q1⟩ _ ⟨g2, z2, q2⟩ _ h; cases h; rfl),
        Finset.sum_product]
      simp only [Finset.sum_product, f, ShortLabel.routes]
      rw [Finset.sum_const, nsmul_eq_mul]
    have hU5 : ∑ ℓ ∈ U5, f ℓ = (G.card : ℝ) * Ey := by
      rw [Finset.sum_image (by intro g1 _ g2 _ h; cases h; rfl)]
      simp [f, ShortLabel.routes, unionLen_singleton, Ey, Finset.sum_const, nsmul_eq_mul]
    have hU6 : ∑ ℓ ∈ U6, f ℓ = Ey := by
      simp [U6, f, ShortLabel.routes, unionLen_singleton, Ey]
    have hsum_le : ∑ ℓ ∈ labs, f ℓ ≤ (1 + (G.card : ℝ)) * (E1 + E2 + Ey) := by
      have hs0 : ∑ ℓ ∈ labs, f ℓ ≤ ∑ ℓ ∈ U1 ∪ U2 ∪ U3 ∪ U4 ∪ U5 ∪ U6, f ℓ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => hf_nn x
      have hs1 := sum_union_le_of_nonneg (s := U1 ∪ U2 ∪ U3 ∪ U4 ∪ U5) (t := U6) hf_nn
      have hs2 := sum_union_le_of_nonneg (s := U1 ∪ U2 ∪ U3 ∪ U4) (t := U5) hf_nn
      have hs3 := sum_union_le_of_nonneg (s := U1 ∪ U2 ∪ U3) (t := U4) hf_nn
      have hs4 := sum_union_le_of_nonneg (s := U1 ∪ U2) (t := U3) hf_nn
      have hs5 := sum_union_le_of_nonneg (s := U1) (t := U2) hf_nn
      linarith [hU1, hU2, hU3, hU4, hU5, hU6]
    have hExt_y := hExt hn ε hε_pos hε_lt1 T0 R hR y hyR
    have hr1 : (1 : ℝ) ≤ (R : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) R]
    have hEy_nn : 0 ≤ Ey := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hB1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ (2 * ε * (R : ℝ)) :=
      Real.one_le_rpow hd1 (by positivity)
    have hB_le : ((n + 1 : ℕ) : ℝ) ^ (ε * (R : ℝ)) ≤
        ((n + 1 : ℕ) : ℝ) ^ (2 * ε * (R : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hd1 (by nlinarith [Nat.cast_nonneg (α := ℝ) R])
    have hr24 : ((R : ℝ) + 1) ^ 2 ≤ ((R : ℝ) + 1) ^ 4 :=
      pow_le_pow_right₀ hr1 (by norm_num)
    have hr14 : (1 : ℝ) ≤ ((R : ℝ) + 1) ^ 4 := one_le_pow₀ hr1
    have hE1_le : E1 ≤ ((R : ℝ) + 1) ^ 4 * ((n + 1 : ℕ) : ℝ) ^ (2 * ε * (R : ℝ)) * Ey := by
      have h1 : E1 ≤ ((R : ℝ) + 1) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ (ε * (R : ℝ)) * Ey := by
        simpa [P, E1, Ey, Nat.cast_add, Nat.cast_one] using hExt_y.1
      have h2 : ((R : ℝ) + 1) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ (ε * (R : ℝ)) ≤
          ((R : ℝ) + 1) ^ 4 * ((n + 1 : ℕ) : ℝ) ^ (2 * ε * (R : ℝ)) :=
        mul_le_mul hr24 hB_le (by positivity) (by positivity)
      exact h1.trans (mul_le_mul_of_nonneg_right h2 hEy_nn)
    have hE2_le : E2 ≤ 2 * ((R : ℝ) + 1) ^ 4 * ((n + 1 : ℕ) : ℝ) ^ (2 * ε * (R : ℝ)) * Ey := by
      simpa [P, E2, Ey, Nat.cast_add, Nat.cast_one] using hExt_y.2
    have hEy_le : Ey ≤ ((R : ℝ) + 1) ^ 4 * ((n + 1 : ℕ) : ℝ) ^ (2 * ε * (R : ℝ)) * Ey := by
      have h1 : (1 : ℝ) ≤ ((R : ℝ) + 1) ^ 4 * ((n + 1 : ℕ) : ℝ) ^ (2 * ε * (R : ℝ)) :=
        one_le_mul_of_one_le_of_one_le hr14 hB1
      simpa using mul_le_mul_of_nonneg_right h1 hEy_nn
    have hGcard : 1 + (G.card : ℝ) ≤ ((Cg : ℝ) + 2) * ((R : ℝ) + 1) := by
      have hc : G.card = Cg * (1 + R) + 1 := Finset.card_range _
      rw [hc]
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) R]
    have hsumE : E1 + E2 + Ey ≤
        4 * ((R : ℝ) + 1) ^ 4 * ((n + 1 : ℕ) : ℝ) ^ (2 * ε * (R : ℝ)) * Ey := by
      linarith
    have hsumE_nn : 0 ≤ E1 + E2 + Ey := by
      have hE1_nn : 0 ≤ E1 := Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
      have hE2_nn : 0 ≤ E2 := Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
      linarith
    calc ∑ ℓ ∈ labs, f ℓ
        ≤ (1 + (G.card : ℝ)) * (E1 + E2 + Ey) := hsum_le
      _ ≤ (((Cg : ℝ) + 2) * ((R : ℝ) + 1)) *
            (4 * ((R : ℝ) + 1) ^ 4 * ((n + 1 : ℕ) : ℝ) ^ (2 * ε * (R : ℝ)) * Ey) :=
          mul_le_mul hGcard hsumE hsumE_nn (by positivity)
      _ = 4 * ((Cg : ℝ) + 2) * ((R : ℝ) + 1) ^ 5 * ((n + 1 : ℕ) : ℝ) ^ (2 * ε * (R : ℝ)) * Ey := by
          ring
  have hH_sum : ∑ y ∈ H, dpow n ((1 - ε) * (y.length : ℝ)) ≤ 2 * ((R : ℝ) + 1) * W [] := by
    have hZ3_inst := hZ3 Blast L b lam hlam0 hlam1 hn T0 Ostar mult isWit (fun _ => 1)
      (fun _ => ⟨by norm_num, le_rfl⟩) hMult
    have hZ3_half := hZ3_inst.2.2.2.2 [] R
    have hH_eq :
        (halfSet L b T0 W).filter (fun y => ([] : Pos n) <+: y ∧ y.length - ([] : Pos n).length ≤ R) =
          H := by
      ext y
      simp [H]
    rw [hH_eq] at hZ3_half
    simp only [List.length_nil, Nat.sub_zero] at hZ3_half
    have hterm : ∑ y ∈ H, dpow n ((1 - ε) * (y.length : ℝ)) ≤
        ∑ y ∈ H, ((n + 1 : ℕ) : ℝ) ^ (-(1 - lam) * (y.length : ℝ)) := by
      refine Finset.sum_le_sum fun y _ => ?_
      unfold dpow
      exact Real.rpow_le_rpow_of_exponent_le hd1 (by nlinarith [Nat.cast_nonneg (α := ℝ) y.length])
    linarith
  have hSwap : ∑ ℓ ∈ labs, Dsup ℓ ≤
      Cz * (4 * ((Cg : ℝ) + 2) * ((R : ℝ) + 1) ^ 5 * ((n + 1 : ℕ) : ℝ) ^ (2 * ε * (R : ℝ)) *
        (2 * ((R : ℝ) + 1) * W [])) := by
    calc ∑ ℓ ∈ labs, Dsup ℓ
        ≤ ∑ ℓ ∈ labs, Cz * ∑ y ∈ H, dpow n ((1 - ε) * (unionLen (y :: ℓ.routes) : ℝ)) :=
          Finset.sum_le_sum fun ℓ hℓ => (hD ℓ hℓ).2
      _ = Cz * ∑ ℓ ∈ labs, ∑ y ∈ H, dpow n ((1 - ε) * (unionLen (y :: ℓ.routes) : ℝ)) := by
          rw [← Finset.mul_sum]
      _ = Cz * ∑ y ∈ H, ∑ ℓ ∈ labs, dpow n ((1 - ε) * (unionLen (y :: ℓ.routes) : ℝ)) := by
          rw [Finset.sum_comm]
      _ ≤ Cz * ∑ y ∈ H, (4 * ((Cg : ℝ) + 2) * ((R : ℝ) + 1) ^ 5 *
            ((n + 1 : ℕ) : ℝ) ^ (2 * ε * (R : ℝ)) * dpow n ((1 - ε) * (y.length : ℝ))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hInner) hCz
      _ = Cz * (4 * ((Cg : ℝ) + 2) * ((R : ℝ) + 1) ^ 5 * ((n + 1 : ℕ) : ℝ) ^ (2 * ε * (R : ℝ)) *
            ∑ y ∈ H, dpow n ((1 - ε) * (y.length : ℝ))) := by
          rw [← Finset.mul_sum]
      _ ≤ Cz * (4 * ((Cg : ℝ) + 2) * ((R : ℝ) + 1) ^ 5 * ((n + 1 : ℕ) : ℝ) ^ (2 * ε * (R : ℝ)) *
            (2 * ((R : ℝ) + 1) * W [])) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hH_sum (by positivity)) hCz
  have hZ8_pre : z8Sum c labs ShortLabel.m0 ShortLabel.gDist Dsup ≤
      Real.exp (c * (Cg : ℝ)) * Real.exp ((η / 3) * (R : ℝ)) * ∑ ℓ ∈ labs, Dsup ℓ := by
    unfold z8Sum
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ℓ hℓ => ?_
    have hm0 : ℓ.m0 ≤ 2 * R := m0_le_two_mul hR ℓ (hLabs ℓ hℓ).1
    have hg : ℓ.gDist ≤ Cg * (1 + R) := (hLabs ℓ hℓ).2
    have hmg : ((ℓ.m0 : ℝ) + (ℓ.gDist : ℝ)) ≤ (Cg : ℝ) + ((Cg : ℝ) + 2) * (R : ℝ) := by
      have hm0' : (ℓ.m0 : ℝ) ≤ 2 * (R : ℝ) := by exact_mod_cast hm0
      have hg' : (ℓ.gDist : ℝ) ≤ (Cg : ℝ) * (1 + (R : ℝ)) := by exact_mod_cast hg
      linarith
    have hexp : Real.exp (c * ((ℓ.m0 : ℝ) + (ℓ.gDist : ℝ))) ≤
        Real.exp (c * (Cg : ℝ)) * Real.exp ((η / 3) * (R : ℝ)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hc_eq : c * ((Cg : ℝ) + 2) = η / 3 := by
        dsimp [c]
        have hpos : (0 : ℝ) < (Cg : ℝ) + 2 := by positivity
        field_simp [hpos.ne']
      calc c * ((ℓ.m0 : ℝ) + (ℓ.gDist : ℝ))
          ≤ c * ((Cg : ℝ) + ((Cg : ℝ) + 2) * (R : ℝ)) := mul_le_mul_of_nonneg_left hmg hc_pos.le
        _ = c * (Cg : ℝ) + (c * ((Cg : ℝ) + 2)) * (R : ℝ) := by ring
        _ = c * (Cg : ℝ) + (η / 3) * (R : ℝ) := by rw [hc_eq]
    exact mul_le_mul_of_nonneg_right hexp (hD ℓ hℓ).1
  have hd_rpow : ((n + 1 : ℕ) : ℝ) ^ (2 * ε * (R : ℝ)) ≤ Real.exp ((η / 3) * (R : ℝ)) := by
    rw [Real.rpow_def_of_pos hd_pos]
    apply Real.exp_le_exp.mpr
    have hε_le : ε ≤ η / (6 * Real.log ((n + 1 : ℕ) : ℝ)) := min_le_right _ _
    have h2ε : 2 * ε * Real.log ((n + 1 : ℕ) : ℝ) ≤ η / 3 := by
      have hmul := mul_le_mul_of_nonneg_right hε_le hlog_pos.le
      have hsimp : η / (6 * Real.log ((n + 1 : ℕ) : ℝ)) * Real.log ((n + 1 : ℕ) : ℝ) = η / 6 := by
        field_simp [hlog_pos.ne']
      linarith
    nlinarith [Nat.cast_nonneg (α := ℝ) R]
  have hpow6 := pow6_le_exp (show 0 < η / 3 by positivity) R
  have hW0 : 0 ≤ W [] := z1W_nonneg _ _ _ _ _ _ _ _
  have hexp3 : Real.exp ((η / 3) * (R : ℝ)) * Real.exp ((η / 3) * (R : ℝ)) *
      Real.exp ((η / 3) * (R : ℝ)) = Real.exp (η * (R : ℝ)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  calc z8Sum c labs ShortLabel.m0 ShortLabel.gDist Dsup
      ≤ Real.exp (c * (Cg : ℝ)) * Real.exp ((η / 3) * (R : ℝ)) *
          (Cz * (4 * ((Cg : ℝ) + 2) * ((R : ℝ) + 1) ^ 5 *
            ((n + 1 : ℕ) : ℝ) ^ (2 * ε * (R : ℝ)) * (2 * ((R : ℝ) + 1) * W []))) :=
        hZ8_pre.trans (mul_le_mul_of_nonneg_left hSwap (by positivity))
    _ = (8 * ((Cg : ℝ) + 2) * Real.exp (c * (Cg : ℝ)) * Cz) *
          (((R : ℝ) + 1) ^ 6 * ((n + 1 : ℕ) : ℝ) ^ (2 * ε * (R : ℝ))) *
          Real.exp ((η / 3) * (R : ℝ)) * W [] := by ring
    _ ≤ (8 * ((Cg : ℝ) + 2) * Real.exp (c * (Cg : ℝ)) * Cz) *
          (((720 * Real.exp (η / 3) / (η / 3) ^ 6) * Real.exp ((η / 3) * (R : ℝ))) *
            Real.exp ((η / 3) * (R : ℝ))) *
          Real.exp ((η / 3) * (R : ℝ)) * W [] :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (mul_le_mul hpow6 hd_rpow (by positivity) (by positivity))
              (by positivity))
            (by positivity))
          hW0
    _ = Cη * Cz * (Real.exp ((η / 3) * (R : ℝ)) * Real.exp ((η / 3) * (R : ℝ)) *
          Real.exp ((η / 3) * (R : ℝ))) * W [] := by dsimp [Cη]; ring
    _ = Cη * Cz * Real.exp (η * (R : ℝ)) * W [] := by rw [hexp3]

end CritFPTAS.SCShort
