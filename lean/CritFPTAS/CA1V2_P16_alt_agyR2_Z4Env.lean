import CritFPTAS.CA1V2_P16_alt_agyR2_Z4Env_Z2
import CritFPTAS.CA1V2_P16_alt_agyR2_Z4Mat
import CritFPTAS.CA1V2_P16_Sparse

/-!
# CA-1 v2, P16 (`altAgyR2`). Explicit `(Z8)`/`(Z9)`/`(Z10)` 5-channel `.z4` envelopes and `bZ4`

Wires the concrete 5-channel `.z4` `unitChange` bounds (`Z4Bounds`, `Z4Short`, `Z4Mat`) through:
1. **Explicit `(Z8)` slot theorem (`z8_slot_explicit`)** exposing `ε = epsZ8 hd ε`,
   `c = cZ8 hd ε Cg`, and `Cη = CetaZ8 hd ε Cg` (replaying `SCShortN_z8_slot` via
   `SCShort.z3_dom` and `SCShort.tree_ext_sum`), plus `gDist_le_of_la_le` at `CgZ4 hd ε`.
2. **Concrete `D8` ↔ `SCShort` geometric & witness bridges**:
   - `thDens_ok`: `SCShort.ThDensOK (plan hd Q ε h).block.thDens`,
   - `stoppedProb_pos_subset_halfSet`: `D8.stoppedProb ≠ 0 → B ⊆ halfSet.filter (·.length ≤ R)`,
   - `nonnatural_to_isNonNatArm` and `mass_le_z1W` (with `mult := fun _ => 2`),
   - `allPos_slot_length_le`, `realizeInj_of_isCut`, `rho_le_caps_of_rhoN4`.
3. **Uniform 5-channel `.z4` bounds (`unitChange_fore_norm_le_two`, `unitChange_stop_norm_le_eight`,
   `unitChange_all_z4_bounds`)** at `lam = epsZ8 hd ε` with constant `Cz4All hd ε h`.
4. **Concrete `(Z2)` + `(Z8)` + `(Z9)` + `(Z10)` `Paid1` envelope (`bZ4_paid1_and_z9_z10`)**:
   constructs ONE explicit `altNamed.Paid1` vector `bZ4` (independent of `Ostar`, `D`, `B`, `v`,
   `θ`) dominating ALL 5 channels' `.z4` `(Z8)`/`(Z9)`/`(Z10)` slot sums and forecast changes,
   and combines `bStat`, `bWall`, and `bZ4` via `paid1_combine_fin`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.altAgyR2

open Finset AH ReadoutAsm CA2 SC.Phi SC.Proj SCShort D8 P8 P16 altAgy altNamed
open Probe2Layout Probe2Layout.PTree

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

/-! ## 1. Explicit `(Z8)` slot theorem and `gDist` ceiling `CgZ4` -/

section ExplicitZ8

variable {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)

/-- Explicit `(Z8)` exponential rate `c = η / (3 * (Cg + 2))` at `η = etaZ8 hd ε`. -/
def cZ8 (Cg : ℕ) : ℝ := etaZ8 hd ε / (3 * ((Cg : ℝ) + 2))

/-- Explicit `(Z8)` prefactor `Cη` matching `SCShortN_z8_slot`. -/
def CetaZ8 (Cg : ℕ) : ℝ :=
  8 * ((Cg : ℝ) + 2) * Real.exp (cZ8 hd ε Cg * (Cg : ℝ)) *
    (720 * Real.exp (etaZ8 hd ε / 3) / (etaZ8 hd ε / 3) ^ 6)

/-- Explicit `gDist` linear ceiling `CgZ4` for non-vanishing `(K4)` switches:
`la Lblk (lamK ω g Bbuf) ≤ R → g ≤ CgZ4 * (1 + R)` whenever `ω ≤ 1 / 2`. -/
def CgZ4 : ℕ :=
  2 * D0.len d (D0.small hd ε) + 8 * D0.buffer d (D0.small hd ε) + 10

lemma cZ8_pos (Cg : ℕ) : 0 < cZ8 hd ε Cg := by
  unfold cZ8
  have hη := etaZ8_pos hd ε
  positivity

lemma CetaZ8_nonneg (Cg : ℕ) : 0 ≤ CetaZ8 hd ε Cg := by
  unfold CetaZ8
  have hη := etaZ8_pos hd ε
  positivity

lemma one_le_CgZ4 : 1 ≤ CgZ4 hd ε := by
  unfold CgZ4; omega

private lemma routeE_card_env {n : ℕ} (z : Pos n) : (routeE z).card = z.length := by
  unfold routeE
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb hab
  simp only [Finset.mem_coe, Finset.mem_range] at ha hb
  have hlen := congrArg List.length hab
  simp only [List.length_take, Nat.min_eq_left (by omega : a + 1 ≤ z.length),
    Nat.min_eq_left (by omega : b + 1 ≤ z.length)] at hlen
  omega

private lemma unionLen_singleton_env {n : ℕ} (z : Pos n) : unionLen [z] = z.length := by
  simp [unionLen, routeE_card_env]

private lemma unionLen_pair_le_env {n : ℕ} (z q : Pos n) :
    unionLen [z, q] ≤ z.length + q.length := by
  simp only [unionLen, List.foldr_cons, List.foldr_nil, Finset.union_empty]
  exact (Finset.card_union_le _ _).trans (by rw [routeE_card_env, routeE_card_env])

lemma shortLabel_m0_le_two_mul {n : ℕ} {T0 : PTree n} {R : ℕ}
    (hR : ∀ p ∈ allPos T0, p.length ≤ R) (ℓ : ShortLabel n)
    (hℓ : ∀ z ∈ ℓ.routes, z ∈ allPos T0) : ℓ.m0 ≤ 2 * R := by
  rcases ℓ with ⟨z, _ | q⟩ | ⟨z, _ | q, g⟩ | g | _
  · have hz := hR z (hℓ z (by simp [ShortLabel.routes]))
    simp only [ShortLabel.m0, ShortLabel.routes, unionLen_singleton_env]; omega
  · have hz := hR z (hℓ z (by simp [ShortLabel.routes]))
    have hq := hR q (hℓ q (by simp [ShortLabel.routes]))
    have hpair := unionLen_pair_le_env z q
    simp only [ShortLabel.m0, ShortLabel.routes]; omega
  · have hz := hR z (hℓ z (by simp [ShortLabel.routes]))
    simp only [ShortLabel.m0, ShortLabel.routes, unionLen_singleton_env]; omega
  · have hz := hR z (hℓ z (by simp [ShortLabel.routes]))
    have hq := hR q (hℓ q (by simp [ShortLabel.routes]))
    have hpair := unionLen_pair_le_env z q
    simp only [ShortLabel.m0, ShortLabel.routes]; omega
  · simp [ShortLabel.m0, ShortLabel.routes, unionLen]
  · simp [ShortLabel.m0, ShortLabel.routes, unionLen]

private lemma z1W_nonneg_env {n : ℕ} (d0 Blast : ℕ) (lam : ℝ) (T0 : PTree n)
    (Ostar : Finset ℕ) (mult : ℕ → ℕ) (isWit : Pos n → ℕ → Prop) (v : Pos n) :
    0 ≤ z1W d0 Blast lam T0 Ostar mult isWit v := by
  unfold z1W
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun w _ => Finset.sum_nonneg fun o _ => ?_)
  split_ifs
  · exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · exact le_rfl

private lemma sum_union_le_env {α : Type*} [DecidableEq α] {s t : Finset α}
    {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hi : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg fun x _ => hf x
  linarith

private lemma pow6_le_exp_env {α : ℝ} (hα : 0 < α) (R : ℕ) :
    ((R : ℝ) + 1) ^ 6 ≤ (720 * Real.exp α / α ^ 6) * Real.exp (α * (R : ℝ)) := by
  have hx : 0 ≤ α * ((R : ℝ) + 1) := by positivity
  have h1 := Real.pow_div_factorial_le_exp (α * ((R : ℝ) + 1)) hx 6
  have hfact : ((Nat.factorial 6 : ℕ) : ℝ) = 720 := by norm_num [Nat.factorial]
  rw [hfact, mul_pow, show α * ((R : ℝ) + 1) = α + α * (R : ℝ) by ring, Real.exp_add] at h1
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 720)] at h1
  have hα6 : 0 < α ^ 6 := pow_pos hα 6
  rw [show (720 * Real.exp α / α ^ 6) * Real.exp (α * (R : ℝ)) =
      (Real.exp α * Real.exp (α * (R : ℝ)) * 720) / α ^ 6 by ring]
  rw [le_div_iff₀ hα6, mul_comm]
  exact h1

include h in
/-- **Explicit `(Z8)` slot theorem** exposing `ε = epsZ8 hd ε`, `c = cZ8 hd ε Cg`, and
`Cη = CetaZ8 hd ε Cg` (replaying `SCShortN_z8_slot` directly from `SCShort.z3_dom` and
`SCShort.tree_ext_sum`). -/
theorem z8_slot_explicit (Cg Blast L b : ℕ) (T0 : PTree (d - 1)) (R : ℕ)
    (hR : ∀ p ∈ allPos T0, p.length ≤ R)
    (Ostar : Finset ℕ) (mult : ℕ → ℕ) (isWit : Pos (d - 1) → ℕ → Prop)
    (hMult : MultOK Ostar mult)
    (labs : Finset (ShortLabel (d - 1))) (Dsup : ShortLabel (d - 1) → ℝ) (Cz : ℝ)
    (hCz : 0 ≤ Cz)
    (hLabs : ∀ ℓ ∈ labs, (∀ z ∈ ℓ.routes, z ∈ allPos T0) ∧ ℓ.gDist ≤ Cg * (1 + R))
    (hD : ∀ ℓ ∈ labs, 0 ≤ Dsup ℓ ∧
      Dsup ℓ ≤ Cz *
        ∑ y ∈ (halfSet L b T0 (z1W d Blast (decRate hd ε) T0 Ostar mult isWit)).filter
          (fun y => y.length ≤ R),
          dpow (d - 1) ((1 - epsZ8 hd ε) * (unionLen (y :: ℓ.routes) : ℝ))) :
    z8Sum (cZ8 hd ε Cg) labs ShortLabel.m0 ShortLabel.gDist Dsup ≤
      CetaZ8 hd ε Cg * Cz * Real.exp (etaZ8 hd ε * (R : ℝ)) *
        z1W d Blast (decRate hd ε) T0 Ostar mult isWit [] := by
  classical
  have hcast : d - 1 + 1 = d := by omega
  have hcastR : ((d - 1 + 1 : ℕ) : ℝ) = (d : ℝ) := by exact_mod_cast hcast
  have hn : 2 ≤ d - 1 + 1 := by omega
  have hd_gt1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (show 1 < d by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := lt_trans zero_lt_one hd_gt1
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := hd_gt1.le
  have hlog_pos : 0 < Real.log (d : ℝ) := Real.log_pos hd_gt1
  set lam := decRate hd ε
  set η := etaZ8 hd ε
  set eps := epsZ8 hd ε
  set c := cZ8 hd ε Cg
  set Cη := CetaZ8 hd ε Cg
  have hlam0 : 0 < lam := decRate_pos hd ε h
  have hlam1 : lam < 1 := by
    have hb := beta_le_tiny_log hd ε h
    unfold lam decRate; rw [div_lt_one (by positivity)]; linarith
  have hη : 0 < η := etaZ8_pos hd ε
  have hε_pos : 0 < eps := epsZ8_pos hd ε h
  have hε_lt_lam : eps < lam := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hε_lt1 : eps < 1 := lt_trans hε_lt_lam hlam1
  have hc_pos : 0 < c := cZ8_pos hd ε Cg
  set W := z1W d Blast lam T0 Ostar mult isWit
  set H : Finset (Pos (d - 1)) := (halfSet L b T0 W).filter (fun y => y.length ≤ R)
  set P : Finset (Pos (d - 1)) := allPos T0
  set G : Finset ℕ := Finset.range (Cg * (1 + R) + 1)
  have hInner : ∀ y ∈ H,
      ∑ ℓ ∈ labs, dpow (d - 1) ((1 - eps) * (unionLen (y :: ℓ.routes) : ℝ)) ≤
        4 * ((Cg : ℝ) + 2) * ((R : ℝ) + 1) ^ 5 * (d : ℝ) ^ (2 * eps * (R : ℝ)) *
          dpow (d - 1) ((1 - eps) * (y.length : ℝ)) := by
    intro y hy
    have hyR : y.length ≤ R := (Finset.mem_filter.mp hy).2
    let f : ShortLabel (d - 1) → ℝ := fun ℓ =>
      dpow (d - 1) ((1 - eps) * (unionLen (y :: ℓ.routes) : ℝ))
    have hf_nn : ∀ ℓ, 0 ≤ f ℓ := fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
    let U1 : Finset (ShortLabel (d - 1)) := P.image (fun z => ShortLabel.unswitched z none)
    let U2 : Finset (ShortLabel (d - 1)) :=
      (P ×ˢ P).image (fun p => ShortLabel.unswitched p.1 (some p.2))
    let U3 : Finset (ShortLabel (d - 1)) :=
      (G ×ˢ P).image (fun p => ShortLabel.switchDiff p.2 none p.1)
    let U4 : Finset (ShortLabel (d - 1)) :=
      (G ×ˢ (P ×ˢ P)).image (fun p => ShortLabel.switchDiff p.2.1 (some p.2.2) p.1)
    let U5 : Finset (ShortLabel (d - 1)) := G.image ShortLabel.stoppedLink
    let U6 : Finset (ShortLabel (d - 1)) := {ShortLabel.forecast}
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
    set E1 : ℝ := ∑ z ∈ P, dpow (d - 1) ((1 - eps) * (unionLen [y, z] : ℝ))
    set E2 : ℝ := ∑ z ∈ P, ∑ q ∈ P, dpow (d - 1) ((1 - eps) * (unionLen [y, z, q] : ℝ))
    set Ey : ℝ := dpow (d - 1) ((1 - eps) * (y.length : ℝ))
    have hU1 : ∑ ℓ ∈ U1, f ℓ = E1 := by
      rw [Finset.sum_image (by intro a _ b _ h'; cases h'; rfl)]; rfl
    have hU2 : ∑ ℓ ∈ U2, f ℓ = E2 := by
      rw [Finset.sum_image (by rintro ⟨a1, a2⟩ _ ⟨b1, b2⟩ _ h'; cases h'; rfl), Finset.sum_product]; rfl
    have hU3 : ∑ ℓ ∈ U3, f ℓ = (G.card : ℝ) * E1 := by
      rw [Finset.sum_image (by rintro ⟨g1, z1⟩ _ ⟨g2, z2⟩ _ h'; cases h'; rfl), Finset.sum_product]
      simp [f, ShortLabel.routes, E1, Finset.sum_const, nsmul_eq_mul]
    have hU4 : ∑ ℓ ∈ U4, f ℓ = (G.card : ℝ) * E2 := by
      rw [Finset.sum_image (by rintro ⟨g1, z1, q1⟩ _ ⟨g2, z2, q2⟩ _ h'; cases h'; rfl),
        Finset.sum_product]
      simp only [Finset.sum_product, f, ShortLabel.routes]
      rw [Finset.sum_const, nsmul_eq_mul]
    have hU5 : ∑ ℓ ∈ U5, f ℓ = (G.card : ℝ) * Ey := by
      rw [Finset.sum_image (by intro g1 _ g2 _ h'; cases h'; rfl)]
      simp [f, ShortLabel.routes, unionLen_singleton_env, Ey, Finset.sum_const, nsmul_eq_mul]
    have hU6 : ∑ ℓ ∈ U6, f ℓ = Ey := by
      simp [U6, f, ShortLabel.routes, unionLen_singleton_env, Ey]
    have hsum_le : ∑ ℓ ∈ labs, f ℓ ≤ (1 + (G.card : ℝ)) * (E1 + E2 + Ey) := by
      have hs0 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => hf_nn x
      have hs1 := sum_union_le_env (s := U1 ∪ U2 ∪ U3 ∪ U4 ∪ U5) (t := U6) hf_nn
      have hs2 := sum_union_le_env (s := U1 ∪ U2 ∪ U3 ∪ U4) (t := U5) hf_nn
      have hs3 := sum_union_le_env (s := U1 ∪ U2 ∪ U3) (t := U4) hf_nn
      have hs4 := sum_union_le_env (s := U1 ∪ U2) (t := U3) hf_nn
      have hs5 := sum_union_le_env (s := U1) (t := U2) hf_nn
      linarith [hU1, hU2, hU3, hU4, hU5, hU6]
    have hExt_y := SCShort.tree_ext_sum (d - 1) hn eps hε_pos hε_lt1 T0 R hR y hyR
    rw [hcastR] at hExt_y
    have hr1 : (1 : ℝ) ≤ (R : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) R]
    have hEy_nn : 0 ≤ Ey := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hB1 : (1 : ℝ) ≤ (d : ℝ) ^ (2 * eps * (R : ℝ)) := Real.one_le_rpow hd1 (by positivity)
    have hB_le : (d : ℝ) ^ (eps * (R : ℝ)) ≤ (d : ℝ) ^ (2 * eps * (R : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hd1 (by nlinarith [Nat.cast_nonneg (α := ℝ) R])
    have hr24 : ((R : ℝ) + 1) ^ 2 ≤ ((R : ℝ) + 1) ^ 4 := pow_le_pow_right₀ hr1 (by norm_num)
    have hr14 : (1 : ℝ) ≤ ((R : ℝ) + 1) ^ 4 := one_le_pow₀ hr1
    have hE1_le : E1 ≤ ((R : ℝ) + 1) ^ 4 * (d : ℝ) ^ (2 * eps * (R : ℝ)) * Ey := by
      have h1 : E1 ≤ ((R : ℝ) + 1) ^ 2 * (d : ℝ) ^ (eps * (R : ℝ)) * Ey := by
        simpa [P, E1, Ey, Nat.cast_add, Nat.cast_one] using hExt_y.1
      have h2 : ((R : ℝ) + 1) ^ 2 * (d : ℝ) ^ (eps * (R : ℝ)) ≤
          ((R : ℝ) + 1) ^ 4 * (d : ℝ) ^ (2 * eps * (R : ℝ)) :=
        mul_le_mul hr24 hB_le (by positivity) (by positivity)
      exact h1.trans (mul_le_mul_of_nonneg_right h2 hEy_nn)
    have hE2_le : E2 ≤ 2 * ((R : ℝ) + 1) ^ 4 * (d : ℝ) ^ (2 * eps * (R : ℝ)) * Ey := by
      simpa [P, E2, Ey, Nat.cast_add, Nat.cast_one] using hExt_y.2
    have hEy_le : Ey ≤ ((R : ℝ) + 1) ^ 4 * (d : ℝ) ^ (2 * eps * (R : ℝ)) * Ey := by
      simpa using mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le hr14 hB1) hEy_nn
    have hGcard : 1 + (G.card : ℝ) ≤ ((Cg : ℝ) + 2) * ((R : ℝ) + 1) := by
      have hc : G.card = Cg * (1 + R) + 1 := Finset.card_range _
      rw [hc]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) R]
    have hsumE : E1 + E2 + Ey ≤ 4 * ((R : ℝ) + 1) ^ 4 * (d : ℝ) ^ (2 * eps * (R : ℝ)) * Ey := by
      linarith
    have hsumE_nn : 0 ≤ E1 + E2 + Ey := by
      have hE1_nn : 0 ≤ E1 := Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
      have hE2_nn : 0 ≤ E2 := Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
      linarith
    calc ∑ ℓ ∈ labs, f ℓ
        ≤ (1 + (G.card : ℝ)) * (E1 + E2 + Ey) := hsum_le
      _ ≤ (((Cg : ℝ) + 2) * ((R : ℝ) + 1)) *
            (4 * ((R : ℝ) + 1) ^ 4 * (d : ℝ) ^ (2 * eps * (R : ℝ)) * Ey) :=
          mul_le_mul hGcard hsumE hsumE_nn (by positivity)
      _ = 4 * ((Cg : ℝ) + 2) * ((R : ℝ) + 1) ^ 5 * (d : ℝ) ^ (2 * eps * (R : ℝ)) * Ey := by ring
  have hH_sum : ∑ y ∈ H, dpow (d - 1) ((1 - eps) * (y.length : ℝ)) ≤ 2 * ((R : ℝ) + 1) * W [] := by
    have hZ3_inst := SCShort.z3_dom (d - 1) Blast L b lam hlam0 hlam1 hn T0 Ostar mult isWit
      (fun _ => 1) (fun _ => ⟨by norm_num, le_rfl⟩) hMult
    have hZ3_half := hZ3_inst.2.2.2.2 [] R
    simp only [hcast] at hZ3_half
    have hH_eq :
        (halfSet L b T0 W).filter (fun y => ([] : Pos (d - 1)) <+: y ∧
          y.length - ([] : Pos (d - 1)).length ≤ R) = H := by
      ext y; simp [H]
    rw [hH_eq] at hZ3_half
    simp only [List.length_nil, Nat.sub_zero] at hZ3_half
    have hterm : ∑ y ∈ H, dpow (d - 1) ((1 - eps) * (y.length : ℝ)) ≤
        ∑ y ∈ H, (d : ℝ) ^ (-(1 - lam) * (y.length : ℝ)) := by
      refine Finset.sum_le_sum fun y _ => ?_
      unfold dpow; rw [hcastR]
      exact Real.rpow_le_rpow_of_exponent_le hd1 (by nlinarith [Nat.cast_nonneg (α := ℝ) y.length])
    linarith
  have hSwap : ∑ ℓ ∈ labs, Dsup ℓ ≤
      Cz * (4 * ((Cg : ℝ) + 2) * ((R : ℝ) + 1) ^ 5 * (d : ℝ) ^ (2 * eps * (R : ℝ)) *
        (2 * ((R : ℝ) + 1) * W [])) := by
    calc ∑ ℓ ∈ labs, Dsup ℓ
        ≤ ∑ ℓ ∈ labs, Cz * ∑ y ∈ H, dpow (d - 1) ((1 - eps) * (unionLen (y :: ℓ.routes) : ℝ)) :=
          Finset.sum_le_sum fun ℓ hℓ => (hD ℓ hℓ).2
      _ = Cz * ∑ ℓ ∈ labs, ∑ y ∈ H, dpow (d - 1) ((1 - eps) * (unionLen (y :: ℓ.routes) : ℝ)) := by
          rw [← Finset.mul_sum]
      _ = Cz * ∑ y ∈ H, ∑ ℓ ∈ labs, dpow (d - 1) ((1 - eps) * (unionLen (y :: ℓ.routes) : ℝ)) := by
          rw [Finset.sum_comm]
      _ ≤ Cz * ∑ y ∈ H, (4 * ((Cg : ℝ) + 2) * ((R : ℝ) + 1) ^ 5 * (d : ℝ) ^ (2 * eps * (R : ℝ)) *
            dpow (d - 1) ((1 - eps) * (y.length : ℝ))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hInner) hCz
      _ = Cz * (4 * ((Cg : ℝ) + 2) * ((R : ℝ) + 1) ^ 5 * (d : ℝ) ^ (2 * eps * (R : ℝ)) *
            ∑ y ∈ H, dpow (d - 1) ((1 - eps) * (y.length : ℝ))) := by
          rw [← Finset.mul_sum]
      _ ≤ Cz * (4 * ((Cg : ℝ) + 2) * ((R : ℝ) + 1) ^ 5 * (d : ℝ) ^ (2 * eps * (R : ℝ)) *
            (2 * ((R : ℝ) + 1) * W [])) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hH_sum (by positivity)) hCz
  have hZ8_pre : z8Sum c labs ShortLabel.m0 ShortLabel.gDist Dsup ≤
      Real.exp (c * (Cg : ℝ)) * Real.exp ((η / 3) * (R : ℝ)) * ∑ ℓ ∈ labs, Dsup ℓ := by
    unfold z8Sum
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ℓ hℓ => ?_
    have hm0 : ℓ.m0 ≤ 2 * R := shortLabel_m0_le_two_mul hR ℓ (hLabs ℓ hℓ).1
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
        dsimp [c, cZ8, η]
        have hpos : (0 : ℝ) < (Cg : ℝ) + 2 := by positivity
        field_simp [hpos.ne']
      calc c * ((ℓ.m0 : ℝ) + (ℓ.gDist : ℝ))
          ≤ c * ((Cg : ℝ) + ((Cg : ℝ) + 2) * (R : ℝ)) := mul_le_mul_of_nonneg_left hmg hc_pos.le
        _ = c * (Cg : ℝ) + (c * ((Cg : ℝ) + 2)) * (R : ℝ) := by ring
        _ = c * (Cg : ℝ) + (η / 3) * (R : ℝ) := by rw [hc_eq]
    exact mul_le_mul_of_nonneg_right hexp (hD ℓ hℓ).1
  have hd_rpow : (d : ℝ) ^ (2 * eps * (R : ℝ)) ≤ Real.exp ((η / 3) * (R : ℝ)) := by
    rw [Real.rpow_def_of_pos hd_pos]
    apply Real.exp_le_exp.mpr
    have hε_le : eps ≤ η / (6 * Real.log (d : ℝ)) := min_le_right _ _
    have h2ε : 2 * eps * Real.log (d : ℝ) ≤ η / 3 := by
      have hmul := mul_le_mul_of_nonneg_right hε_le hlog_pos.le
      have hsimp : η / (6 * Real.log (d : ℝ)) * Real.log (d : ℝ) = η / 6 := by
        field_simp [hlog_pos.ne']
      linarith
    nlinarith [Nat.cast_nonneg (α := ℝ) R]
  have hpow6 := pow6_le_exp_env (show 0 < η / 3 by positivity) R
  have hW0 : 0 ≤ W [] := z1W_nonneg_env _ _ _ _ _ _ _ _
  have hexp3 : Real.exp ((η / 3) * (R : ℝ)) * Real.exp ((η / 3) * (R : ℝ)) *
      Real.exp ((η / 3) * (R : ℝ)) = Real.exp (η * (R : ℝ)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc z8Sum c labs ShortLabel.m0 ShortLabel.gDist Dsup
      ≤ Real.exp (c * (Cg : ℝ)) * Real.exp ((η / 3) * (R : ℝ)) *
          (Cz * (4 * ((Cg : ℝ) + 2) * ((R : ℝ) + 1) ^ 5 * (d : ℝ) ^ (2 * eps * (R : ℝ)) *
            (2 * ((R : ℝ) + 1) * W []))) :=
        hZ8_pre.trans (mul_le_mul_of_nonneg_left hSwap (by positivity))
    _ = (8 * ((Cg : ℝ) + 2) * Real.exp (c * (Cg : ℝ)) * Cz) *
          (((R : ℝ) + 1) ^ 6 * (d : ℝ) ^ (2 * eps * (R : ℝ))) *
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
          Real.exp ((η / 3) * (R : ℝ))) * W [] := by dsimp [Cη, CetaZ8]; ring
    _ = Cη * Cz * Real.exp (η * (R : ℝ)) * W [] := by rw [hexp3]

/-- Non-vanishing switch distance bound: if `la Lblk (lamK ω g₀ Bbuf) ≤ R` and `ω ≤ 1 / 2`,
then `g₀ ≤ CgZ4 hd ε * (1 + R)`. -/
lemma gDist_le_of_la_le {ω : ℝ} (hω : ω ≤ 1 / 2) {g₀ R : ℕ}
    (hla : la (D0.len d (D0.small hd ε))
      (lamK ω g₀ (D0.buffer d (D0.small hd ε))) ≤ R) :
    g₀ ≤ CgZ4 hd ε * (1 + R) := by
  set Lblk := D0.len d (D0.small hd ε)
  set Bbuf := D0.buffer d (D0.small hd ε)
  have hL1 : 1 ≤ Lblk := le_trans (by decide : 1 ≤ 8) (le_max_left 8 _)
  have hlam_lt : lamK ω g₀ Bbuf ≤ 1 + (R : ℝ) + (Lblk : ℝ) := by
    by_cases h1 : 1 ≤ lamK ω g₀ Bbuf
    · have hspec := (Probe2Layout.la_spec hL1 h1).2
      have hla' : (la Lblk (lamK ω g₀ Bbuf) : ℝ) ≤ (R : ℝ) := by exact_mod_cast hla
      have hexp : (Lblk * (⌊(lamK ω g₀ Bbuf - 1) / Lblk⌋₊ + 1) : ℝ) =
          (la Lblk (lamK ω g₀ Bbuf) : ℝ) + (Lblk : ℝ) := by
        unfold la; push_cast; ring
      linarith
    · push Not at h1
      have : (0 : ℝ) ≤ (R : ℝ) + (Lblk : ℝ) := by positivity
      linarith
  have h1m : (1 / 2 : ℝ) * (g₀ : ℝ) ≤ (1 - ω) * (g₀ : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg g₀)
  have hbound : (g₀ : ℝ) ≤ (CgZ4 hd ε : ℝ) * (1 + (R : ℝ)) := by
    have hlam_def : lamK ω g₀ Bbuf = (1 - ω) * (g₀ : ℝ) - 4 * (Bbuf : ℝ) - 4 := rfl
    have hg_le : (g₀ : ℝ) ≤ 2 * (Lblk : ℝ) + 8 * (Bbuf : ℝ) + 10 + 2 * (R : ℝ) := by linarith
    have hCg : (CgZ4 hd ε : ℝ) = 2 * (Lblk : ℝ) + 8 * (Bbuf : ℝ) + 10 := by
      unfold CgZ4; push_cast; rfl
    have hCg2 : (2 : ℝ) ≤ (CgZ4 hd ε : ℝ) := by
      have h0 : (0 : ℝ) ≤ 2 * (Lblk : ℝ) + 8 * (Bbuf : ℝ) := by positivity
      linarith
    nlinarith [Nat.cast_nonneg (α := ℝ) R]
  exact_mod_cast hbound

lemma grid_omegaK4_le_half {m : ℕ} (Q : Quadrature d m) (p : Par) (x : Instc d) :
    (D6.Grid (plan hd Q ε h) p x).omegaK4 ≤ 1 / 2 := by
  change ConcreteCA1.L.omegaT d (D0.early hd ε) ≤ 1 / 2
  exact (min_le_left _ _).trans (by norm_num)

end ExplicitZ8

/-! ## 2. Concrete `D8` ↔ `SCShort` geometric & witness bridges -/

section ConcreteBridges

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "s₀" => (D0.small hd ε)
local notation "Lblk" => (D0.len d (D0.small hd ε))
local notation "bblk" => (ConcreteCA1.L.bblkT d (D0.small hd ε))
local notation "Bbuf" => (D0.buffer d (D0.small hd ε))
local notation "dec" => (D8.decay L₀)

include p x in
/-- `ThDensOK` for `(plan hd Q ε h).block.thDens`, discharged unconditionally via `P6.grid`. -/
lemma thDens_ok : SCShort.ThDensOK (L₀).block.thDens := by
  obtain ⟨_, _, _, _, _, _, _, _, h1, h2, h3, h4, _⟩ := (P6.grid hd Q ε h p x).2.1
  exact ⟨h1, h2, h3, h4⟩

/-- Every regular root of `T0` is an internal node (hence lies in `allPos T0`). -/
lemma regRootsT0_subset_allPos {n L b : ℕ} (hL : 1 ≤ L) (T0 : PTree n) :
    regRootsT0 L b T0 ⊆ allPos T0 := by
  intro y hy
  obtain ⟨sy, hsy, hmn⟩ := (regRootsT0_sub hL hy).2
  refine Finset.mem_union_left _ ?_
  have hmem : ∀ (t : PTree n) (v : Pos n) (sv : PTree n),
      t.sub v = some sv → 1 ≤ sv.mn → v ∈ nodes t := by
    intro t
    induction t with
    | leaf =>
      intro v sv hsv hmn'
      cases v with
      | nil => cases hsv; simp [PTree.mn] at hmn'
      | cons _ _ => simp [PTree.sub] at hsv
    | node c ih =>
      intro v sv hsv hmn'
      cases v with
      | nil => simp [nodes]
      | cons j v' =>
        simp only [nodes, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Finset.mem_image]
        exact Or.inr ⟨j, v', ih j v' sv hsv hmn', rfl⟩
  exact hmem T0 y sy hsy (by omega)

include p in
/-- Any supported mask `B ⊆ D8.roots L₀ x a` with `D8.stoppedProb L₀ x a D B ≠ 0` lies inside
`(halfSet Lblk bblk (T0D (D8.tree x a)) W).filter (·.length ≤ R)` for any dominating `W`. -/
lemma stoppedProb_pos_subset_halfSet (a : D8.Request x) (D : D8.Labels x) (B : D8.Mask d)
    {R : ℕ} (hB : B ⊆ D8.roots L₀ x a) (hprob : D8.stoppedProb L₀ x a D B ≠ 0)
    (hR : ∀ u ∈ allPos (D8.T0D (D8.tree x a)), u.length ≤ R)
    (W : Pos (d - 1) → ℝ) (hW : ∀ z ∈ D8.roots L₀ x a, P8.mass L₀ x a D z ≤ W z) :
    B ⊆ (SCShort.halfSet Lblk bblk (D8.T0D (D8.tree x a)) W).filter (fun y => y.length ≤ R) := by
  classical
  have hL1 : 1 ≤ Lblk := le_trans (by decide : 1 ≤ 8) (le_max_left 8 _)
  have hr := thDens_ok hd Q ε h p x
  intro y hy
  have hy_root : y ∈ D8.roots L₀ x a := hB hy
  have hge : (1 / 2 : ℝ) ≤ P8.mass L₀ x a D y := by
    have hm := (P8.mask_iff L₀ x a D B hr hprob y hy_root).mp hy
    simpa [P8.threshold, hy] using hm
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hy_root, hge.trans (hW y hy_root)⟩, ?_⟩
  exact hR y (regRootsT0_subset_allPos hL1 (D8.T0D (D8.tree x a)) hy_root)

/-- `D8.nonnatural` at backbone vertex `D6.vertex x w o` (`o ≤ x.t`) implies `SCShort.IsNonNatArm`
at `C0 = 0` on `SCB25.bareVtx x.P w`. -/
lemma nonnatural_to_isNonNatArm (w : Word d x.t) (i o : ℕ) (ho : o ≤ x.t) (A : List x.V)
    (hnn : D8.nonnatural L₀ x w i A (D6.vertex x w o)) :
    SCShort.IsNonNatArm x.P.GS (SCB25.bareVtx x.P w) (D8.geodesic x) (L₀).block.deltaZ1 0 i o A := by
  unfold D8.nonnatural at hnn
  dsimp only at hnn
  obtain ⟨hne_v, hchain, hnodup, hhead, hlen2, hnoback, ⟨l, hed, hl_le⟩, hback, hfwd⟩ := hnn
  have hAne : A ≠ [] := by intro h0; simp [h0] at hlen2
  obtain ⟨y, hy_last⟩ : ∃ y, A.getLast? = some y := Option.ne_none_iff_exists'.mp (by
    rw [List.getLast?_eq_some_getLast hAne]; simp)
  have hy_getD : A.getLast?.getD (D6.vertex x w i) = y := by rw [hy_last]; rfl
  rw [hy_getD] at hed hback hfwd
  refine ⟨fun hio => hne_v (hio ▸ rfl), ⟨hAne, hchain⟩, hnodup, hhead, hlen2, hnoback,
    y, l, hy_last, hed, by simpa only [Nat.cast_zero, add_zero] using hl_le, ?_⟩
  intro heq
  set B := (SCShort.cancelJoin A (D8.geodesic x y (D6.vertex x w o))).2
  change B = SCShort.bbSeg (D6.vertex x w) i o at heq
  by_cases hio : i ≤ o
  · have hBlen : B.length = o - i + 1 := by
      rw [heq]; unfold SCShort.bbSeg; simp [hio]
    have hn : B.length - 1 = o - i := by omega
    have hin : i + (B.length - 1) ≤ x.t := by omega
    have hin_eq : i + (B.length - 1) = o := by omega
    exact hfwd hin (by rw [hin_eq]; exact heq)
  · have hBlen : B.length = i - o + 1 := by
      rw [heq]; unfold SCShort.bbSeg; simp [hio]
    have hn : B.length - 1 = i - o := by omega
    have hni : B.length - 1 ≤ i := by omega
    have hni_eq : i - (B.length - 1) = o := by omega
    exact hback hni (by rw [hni_eq]; exact heq)

/-- Monotonicity of `z1W` in the piece displacement `Blast`. -/
lemma z1W_Blast_mono {n : ℕ} {d0 B₁ B₂ : ℕ} (hd0 : 1 ≤ d0) (hB : B₁ ≤ B₂)
    (lam : ℝ) (T0 : PTree n) (Ostar : Finset ℕ) (mult : ℕ → ℕ)
    (isWit : Pos n → ℕ → Prop) (z : Pos n) :
    z1W d0 B₁ lam T0 Ostar mult isWit z ≤ z1W d0 B₂ lam T0 Ostar mult isWit z := by
  unfold z1W
  refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
    split_ifs <;> positivity)
  exact pow_le_pow_right₀ (by exact_mod_cast hd0) (by omega)

/-- Concrete domination of `P8.mass L₀ x a D z` by `z1W` at `Blast' = 4 * (Lblk + bblk + 2)` and
`mult := fun _ => 2` on ANY backbone pivot set `Ostar ⊆ range (x.t + 1)` covering `D`. -/
lemma mass_le_z1W (a : D8.Request x) (D : D8.Labels x)
    (hDu : (D8.tree x a).u = SCB25.bareVtx x.P a.path a.inc.1.pos)
    (hR : CompT11.IsRealize x.P.GS (SCB25.bareVtx x.P a.path a.inc.1.pos)
      (D8.T0D (D8.tree x a)) (CompT11.layLab (D8.tree x a).c))
    (Ostar : Finset ℕ) (hOs : Ostar ⊆ range (x.t + 1))
    (hD : ∀ lab ∈ D, ∃ o ∈ Ostar, lab.1 = SCB25.bareVtx x.P a.path o)
    (z : Pos (d - 1)) :
    P8.mass L₀ x a D z ≤
      SCShort.z1W d (4 * (Lblk + bblk + 2)) (decRate hd ε) (D8.T0D (D8.tree x a))
        Ostar (fun _ => 2)
        (SCShort.IsWitness x.P.GS (SCB25.bareVtx x.P a.path) (D8.geodesic x)
          (L₀).block.deltaZ1 a.inc.1.pos (CompT11.mkRealize hR)) z := by
  classical
  have hBlast_le : (L₀).block.Blast ≤ 4 * (Lblk + bblk + 2) := by
    change Probe2Layout.Blast Lblk bblk ≤ 4 * (Lblk + bblk + 2)
    unfold Probe2Layout.Blast; omega
  have hdec_eq : D8.decay L₀ = decRate hd ε := rfl
  set T0 := D8.T0D (D8.tree x a)
  set Rlab := CompT11.mkRealize hR
  set isWit := SCShort.IsWitness x.P.GS (SCB25.bareVtx x.P a.path) (D8.geodesic x)
    (L₀).block.deltaZ1 a.inc.1.pos Rlab
  have hD_sub : D ⊆ Ostar.biUnion (fun o =>
      ({(SCB25.bareVtx x.P a.path o, (0 : Fin 2)), (SCB25.bareVtx x.P a.path o, (1 : Fin 2))} :
        Finset (D8.Label x))) := by
    intro lab hlab
    obtain ⟨o, ho, h1⟩ := hD lab hlab
    refine Finset.mem_biUnion.mpr ⟨o, ho, ?_⟩
    rcases lab with ⟨v, r⟩
    dsimp only at h1; subst h1
    fin_cases r <;> simp
  have hmass_nn : ∀ lab : D8.Label x, 0 ≤ D8.massAt L₀ x a z lab := fun lab => by
    unfold D8.massAt; split_ifs
    · exact le_rfl
    · exact z1W_nonneg_env _ _ _ _ _ _ _ _
  have hmass_le_one : ∀ (o : ℕ), o ∈ Ostar → ∀ (r : Fin 2),
      D8.massAt L₀ x a z (SCB25.bareVtx x.P a.path o, r) ≤
        ((d : ℝ) ^ (3 * (L₀).block.Blast + 3)) *
          ∑ w' ∈ subPos T0 z,
            if isWit w' o then
              (d : ℝ) ^ (-(1 - decRate hd ε) * ((w'.length - z.length : ℕ) : ℝ))
            else 0 := by
    intro o ho r
    have ho_le : o ≤ x.t := Nat.lt_succ_iff.mp (Finset.mem_range.mp (hOs ho))
    unfold D8.massAt
    split_ifs with hex
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
    · unfold z1W; rw [hdec_eq]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w' hw' => ?_) (by positivity)
      simp only [Finset.sum_singleton, Nat.cast_one, one_mul]
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; apply h2
        obtain ⟨A, hAarm, hAnn⟩ := h1
        have hw'_all : w' ∈ allPos T0 := (Finset.mem_filter.mp hw').1
        refine ⟨hw'_all, A, ?_, nonnatural_to_isNonNatArm hd Q ε h x a.path a.inc.1.pos o ho_le A hAnn⟩
        simpa [Rlab, CompT11.mkRealize, hDu] using hAarm
      · positivity
      · exact le_rfl
  calc P8.mass L₀ x a D z
      = ∑ lab ∈ D, D8.massAt L₀ x a z lab := rfl
    _ ≤ ∑ lab ∈ Ostar.biUnion (fun o =>
          ({(SCB25.bareVtx x.P a.path o, (0 : Fin 2)),
            (SCB25.bareVtx x.P a.path o, (1 : Fin 2))} : Finset (D8.Label x))),
          D8.massAt L₀ x a z lab :=
        Finset.sum_le_sum_of_subset_of_nonneg hD_sub fun lab _ _ => hmass_nn lab
    _ ≤ ∑ o ∈ Ostar, ∑ lab ∈ ({(SCB25.bareVtx x.P a.path o, (0 : Fin 2)),
          (SCB25.bareVtx x.P a.path o, (1 : Fin 2))} : Finset (D8.Label x)),
          D8.massAt L₀ x a z lab := by
        have hbi : ∀ (s : Finset ℕ) (g : ℕ → Finset (D8.Label x)),
            ∑ lab ∈ s.biUnion g, D8.massAt L₀ x a z lab ≤
              ∑ o ∈ s, ∑ lab ∈ g o, D8.massAt L₀ x a z lab := by
          intro s g
          induction s using Finset.induction_on with
          | empty => simp
          | insert o s ho ih =>
            rw [Finset.biUnion_insert, Finset.sum_insert ho]
            have hu := Finset.sum_union_inter (s₁ := g o) (s₂ := s.biUnion g)
              (f := fun lab => D8.massAt L₀ x a z lab)
            have hi : 0 ≤ ∑ lab ∈ g o ∩ s.biUnion g, D8.massAt L₀ x a z lab :=
              Finset.sum_nonneg fun lab _ => hmass_nn lab
            linarith
        exact hbi Ostar _
    _ ≤ ∑ o ∈ Ostar, (2 * (((d : ℝ) ^ (3 * (L₀).block.Blast + 3)) *
          ∑ w' ∈ subPos T0 z,
            if isWit w' o then
              (d : ℝ) ^ (-(1 - decRate hd ε) * ((w'.length - z.length : ℕ) : ℝ))
            else 0)) := by
        refine Finset.sum_le_sum fun o ho => ?_
        have hne : (SCB25.bareVtx x.P a.path o, (0 : Fin 2)) ≠
            (SCB25.bareVtx x.P a.path o, (1 : Fin 2)) := by simp
        rw [Finset.sum_pair hne]
        linarith [hmass_le_one o ho 0, hmass_le_one o ho 1]
    _ = z1W d (L₀).block.Blast (decRate hd ε) T0 Ostar (fun _ => 2) isWit z := by
        unfold z1W
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun o _ => ?_
        calc 2 * ((d : ℝ) ^ (3 * (L₀).block.Blast + 3) *
              ∑ w' ∈ subPos T0 z,
                if isWit w' o then (d : ℝ) ^ (-(1 - decRate hd ε) * ((w'.length - z.length : ℕ) : ℝ)) else 0)
            = (d : ℝ) ^ (3 * (L₀).block.Blast + 3) * (2 *
              ∑ w' ∈ subPos T0 z,
                if isWit w' o then (d : ℝ) ^ (-(1 - decRate hd ε) * ((w'.length - z.length : ℕ) : ℝ)) else 0) := by ring
          _ = (d : ℝ) ^ (3 * (L₀).block.Blast + 3) * ∑ w' ∈ subPos T0 z,
                if isWit w' o then ((fun _ => (2 : ℕ)) o : ℝ) * (d : ℝ) ^ (-(1 - decRate hd ε) * ((w'.length - z.length : ℕ) : ℝ))
                else 0 := by
              congr 1; rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun w' _ => by split_ifs <;> simp
    _ ≤ z1W d (4 * (Lblk + bblk + 2)) (decRate hd ε) T0 Ostar (fun _ => 2) isWit z :=
        z1W_Blast_mono (by omega) hBlast_le (decRate hd ε) T0 Ostar (fun _ => 2) isWit z

include hd in
/-- Every position in `allPos (D8.T0D (D8.slot x w i n))` has length at most `n`. -/
lemma allPos_slot_length_le (w : Word d x.t) (i : D6.Index d x.t) (n : ℕ) :
    ∀ u ∈ allPos (D8.T0D (D8.slot x w i n)), u.length ≤ n := by
  have hcast : d = d - 1 + 1 := by omega
  have hS_len : ∀ γ ∈ (D8.slot x w i n).c.S, γ.length < n := by
    intro γ hγ
    have hDc : (D8.slot x w i n).c =
        D8.cutC x.P (SCLevels.truncCut (D6.cut x w i (D6.physical x w i)) n) := rfl
    rw [hDc] at hγ
    have hmem : ∀ (T : SCCutsPre.Cut x.V d),
        (∀ α ∈ T.S, α.length < n) → ∀ β ∈ (D8.cutC x.P T).S, β.length < n := by
      intro T hT β hβ
      unfold D8.cutC at hβ
      rw [dif_pos hcast] at hβ
      have htrans : ∀ (k : ℕ) (hk : d = k) (C : SCCutsPre.Cut x.V d)
          (hC : ∀ α ∈ C.S, α.length < n),
          ∀ β ∈ (cast (congrArg (SCCutsPre.Cut x.V) hk) C).S, β.length < n := by
        rintro _ rfl C hC β hβ; exact hC β hβ
      exact htrans (d - 1 + 1) hcast T hT β hβ
    refine hmem _ (fun α hα => ?_) γ hγ
    exact (Finset.mem_filter.mp hα).2
  have hnode_lt : ∀ u ∈ nodes (D8.T0D (D8.slot x w i n)), u.length < n := by
    intro u hu
    obtain ⟨γ, hγS, _, hlen⟩ := CompT11.nodes_layT_t11 (D8.slot x w i n).c hu
    rw [← hlen]; exact hS_len γ hγS
  intro u hu
  rcases Finset.mem_union.mp hu with hN | hL
  · exact (hnode_lt u hN).le
  · by_cases hne : u = []
    · subst hne; simp
    · have hpar := P7.altAgy.wordOf_parent_mem_nodes (T := (D8.slot x w i n).c) hu hne
      have hlt := hnode_lt u.dropLast hpar
      rw [List.length_dropLast] at hlt
      have hpos : 0 < u.length := List.length_pos_of_ne_nil hne
      omega

/-- Child-slot uniqueness `RealizeInj` holds for `CompT11.mkRealize hR` on every cut `D.c`. -/
lemma realizeInj_of_isCut {u : x.V} {D : D8.SlotD x.V d}
    (hcut : SCCutsPre.IsCut x.P.GS (d - 1 + 1) u (some D.u) D.c)
    (hR : CompT11.IsRealize x.P.GS D.u (D8.T0D D) (CompT11.layLab D.c)) :
    SCShort.RealizeInj x.P.GS D.u (CompT11.mkRealize hR) := by
  intro γ hγ a₁ a₂ v h₁ h₂
  change CompT11.layLab D.c (γ ++ [a₁]) = some v at h₁
  change CompT11.layLab D.c (γ ++ [a₂]) = some v at h₂
  obtain ⟨wγ, _, hwγ, _⟩ := CompT11.nodes_layT_t11 D.c hγ
  simp only [CompT11.layLab, CompT11.N.wordOf_append_t11, hwγ, Option.bind_some,
    CompT11.wordOf_cons_t11, CompT11.wordOf] at h₁ h₂
  cases hs₁ : CompT11.slotOf D.c wγ a₁ with
  | none => simp [hs₁] at h₁
  | some i₁ =>
    cases hs₂ : CompT11.slotOf D.c wγ a₂ with
    | none => simp [hs₂] at h₂
    | some i₂ =>
      simp only [hs₁, hs₂, Option.bind_some, Option.map_some, Option.some.injEq] at h₁ h₂
      have hi : i₁ = i₂ := hcut.kids_inj wγ i₁ i₂
        (CompT11.slotOf_mem_t11 D.c hs₁) (CompT11.slotOf_mem_t11 D.c hs₂) (h₁.trans h₂.symm)
      subst hi
      exact CompT11.slotOf_inj_t11 D.c hs₁ hs₂

/-- Any `n ≤ Geo3.rhoN4 G v R Cm Cp N i` satisfies BOTH `(n : ℕ∞) ≤ capFi` and
`(n : ℕ∞) ≤ capHi`. -/
lemma rho_le_caps_of_rhoN4 {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : ℕ → V) {n R Cm Cp N i : ℕ}
    (hn : n ≤ SC.Phi.Geo3.rhoN4 G v R Cm Cp N i) :
    (n : ℕ∞) ≤ SC.Phi.Geo3.capFi G v Cp N i ∧ (n : ℕ∞) ≤ SC.Phi.Geo3.capHi G v Cm i := by
  set m := min (R : ℕ∞) (min (SC.Phi.Geo3.capHi G v Cm i) (SC.Phi.Geo3.capFi G v Cp N i))
  have hm_ne : m ≠ ⊤ := ne_top_of_le_ne_top (ENat.coe_ne_top R) (min_le_left _ _)
  have hcast_eq : ((SC.Phi.Geo3.rhoN4 G v R Cm Cp N i : ℕ) : ℕ∞) = m :=
    ENat.coe_toNat hm_ne
  have hle : (n : ℕ∞) ≤ m := (Nat.cast_le.mpr hn).trans_eq hcast_eq
  exact ⟨hle.trans ((min_le_right _ _).trans (min_le_right _ _)),
    hle.trans ((min_le_right _ _).trans (min_le_left _ _))⟩

end ConcreteBridges

/-! ## 3. Uniform 5-channel `.z4` bounds at `lam = epsZ8 hd ε` -/

section UniformFiveChannel

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "K₀" => (D6.Grid L₀ p x)
local notation "s₀" => (D0.small hd ε)
local notation "Lblk" => (D0.len d (D0.small hd ε))
local notation "bblk" => (ConcreteCA1.L.bblkT d (D0.small hd ε))
local notation "Bbuf" => (D0.buffer d (D0.small hd ε))
local notation "dec" => (D8.decay L₀)

/-- Unified 5-channel `.z4` constant `Cz4All ≥ max (9*s₀/d, 6913, CmatZ4)`. -/
def Cz4All : ℝ := max (max (9 * s₀ / (d : ℝ)) 6913) (CmatZ4 hd ε h)

lemma Cz4All_ge_eight : 8 ≤ Cz4All hd ε h :=
  le_trans (by norm_num) (le_trans (le_max_right _ _) (le_max_left _ _))

lemma Cz4All_nonneg : 0 ≤ Cz4All hd ε h :=
  le_trans (by norm_num) (Cz4All_ge_eight hd ε h)

private lemma z4f_norm_le_one_of_root (T0 : PTree (d - 1)) (W θ : Pos (d - 1) → ℝ)
    (st σ : Pos (d - 1) → Bool) (ov : Option (Pos (d - 1) × ℝ))
    (hs : ∀ v, isRegOf Lblk bblk T0 (stoppedFn Lblk bblk T0 W θ) v = true →
      P8.energy dec (stopSet Lblk bblk T0 W θ) v ≤ 2)
    (hov : OvOK Lblk bblk T0 (stoppedFn Lblk bblk T0 W θ) ov)
    (hact : P8.Active ov []) {w : ℂ} (hw : w ∈ dom L₀) :
    ‖z4f Lblk bblk T0 (stoppedFn Lblk bblk T0 W θ) st ov σ w []‖ ≤ 1 := by
  have hd' : 2 ≤ d - 1 + 1 := by omega
  have hcastR : ((d - 1 + 1 : ℕ) : ℝ) = (d : ℝ) := by exact_mod_cast (show d - 1 + 1 = d by omega)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  by_cases hreg : isRegOf Lblk bblk T0 (stoppedFn Lblk bblk T0 W θ) [] = true
  · have hlam0 := epsZ8_pos hd ε h
    have hlam_le : epsZ8 hd ε ≤ dec := epsZ8_le_decRate hd ε h
    have h150 := small_150_le_epsZ8_log hd ε h
    have hz_ball : InBall (d - 1) (5 * s₀) (z4f Lblk bblk T0 (stoppedFn Lblk bblk T0 W θ) st ov σ w []) :=
      (z4f_ball_and_linear_le_of_rate hd Q ε h hlam0 hlam_le h150
        T0 W θ st σ ov hs hov hw [] hreg hact).2.1
    unfold InBall at hz_ball; rw [hcastR] at hz_ball
    have hp : ‖((pN (d - 1) : ℝ) : ℂ)‖ = 1 / (d : ℝ) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by unfold pN; positivity)]
      unfold pN; rw [hcastR]
    have htri := norm_add_le ((pN (d - 1) : ℝ) : ℂ)
      (z4f Lblk bblk T0 (stoppedFn Lblk bblk T0 W θ) st ov σ w [] - ((pN (d - 1) : ℝ) : ℂ))
    rw [add_sub_cancel, hp] at htri
    have h1 : (1 + 5 * s₀) / (d : ℝ) ≤ 1 := by
      rw [div_le_one hd0]; linarith [five_small_le hd ε, show (2 : ℝ) ≤ d by exact_mod_cast hd]
    linarith [show 1 / (d : ℝ) + 5 * s₀ / (d : ℝ) = (1 + 5 * s₀) / (d : ℝ) by ring]
  · have hneq : z4f Lblk bblk T0 (stoppedFn Lblk bblk T0 W θ) st ov σ w [] =
        (tf (actT bblk T0 (stoppedFn Lblk bblk T0 W θ) st) σ ov [] : ℂ) := by
      unfold z4f z4fAux
      cases ov with
      | none => simp [hreg]
      | some ap =>
        rcases ap with ⟨a, pa⟩
        have hne : ([] : Pos (d - 1)) ≠ a := fun he => hact a pa rfl (he ▸ List.prefix_rfl)
        simp [hne, hreg]
    rw [hneq, Complex.norm_real, Real.norm_eq_abs]
    have hsp_mem : ∀ δ, 0 ≤ sp σ δ ∧ sp σ δ ≤ 1 := fun δ => by cases hσ : σ δ <;> simp [sp, bv, hσ]
    have hmem : 0 ≤ tf (actT bblk T0 (stoppedFn Lblk bblk T0 W θ) st) σ ov [] ∧
        tf (actT bblk T0 (stoppedFn Lblk bblk T0 W θ) st) σ ov [] ≤ 1 := by
      cases ov with
      | none => exact Bridge.occ_mem hd' _ (σ := sp σ) hsp_mem []
      | some ap =>
        exact Bridge.occ_mem hd' _ (σ := fun δ => if δ = ap.1 then ap.2 else sp σ δ)
          (fun δ => by
            split_ifs with hδ
            · have hpa : ap.2 = pN (d - 1) := (hov ap.1 ap.2 rfl).1
              rw [hpa]; unfold pN; rw [hcastR]
              exact ⟨by positivity, by rw [div_le_one hd0]; linarith [show (2 : ℝ) ≤ d by exact_mod_cast hd]⟩
            · exact hsp_mem δ) []
    rw [abs_of_nonneg hmem.1]; exact hmem.2

include hd in
private lemma tf_norm_le_one_root (T : PTree (d - 1)) (σ : Pos (d - 1) → Bool)
    (ov : Option (Pos (d - 1) × ℝ)) (hp : ∀ a pa, ov = some (a, pa) → pa = pN (d - 1)) :
    ‖(tf T σ ov [] : ℂ)‖ ≤ 1 := by
  have hd' : 2 ≤ d - 1 + 1 := by omega
  have hcastR : ((d - 1 + 1 : ℕ) : ℝ) = (d : ℝ) := by exact_mod_cast (show d - 1 + 1 = d by omega)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  rw [Complex.norm_real, Real.norm_eq_abs]
  have hsp_mem : ∀ δ, 0 ≤ sp σ δ ∧ sp σ δ ≤ 1 := fun δ => by cases hσ : σ δ <;> simp [sp, bv, hσ]
  have hmem : 0 ≤ tf T σ ov [] ∧ tf T σ ov [] ≤ 1 := by
    cases ov with
    | none => exact Bridge.occ_mem hd' _ (σ := sp σ) hsp_mem []
    | some ap =>
      exact Bridge.occ_mem hd' _ (σ := fun δ => if δ = ap.1 then ap.2 else sp σ δ)
        (fun δ => by
          split_ifs with hδ
          · rw [hp ap.1 ap.2 rfl]; unfold pN; rw [hcastR]
            exact ⟨by positivity, by rw [div_le_one hd0]; linarith [show (2 : ℝ) ≤ d by exact_mod_cast hd]⟩
          · exact hsp_mem δ) []
  rw [abs_of_nonneg hmem.1]; exact hmem.2

private lemma sparse_to_energy_env (a : D8.Request x) (B : D8.Mask d)
    (hsp : P8.Sparse L₀ x a (D8.stopped L₀ x a B)) :
    ∀ v, isRegOf Lblk bblk (D8.T0D (D8.tree x a)) (D8.stopped L₀ x a B) v = true →
      P8.energy dec (stopSet Lblk bblk (D8.T0D (D8.tree x a))
        (fun z => if z ∈ B then 1 else 0) (fun _ => 1)) v ≤ 2 := by
  classical
  intro v hv
  have h1 := hsp v hv
  have he : (stopSet Lblk bblk (D8.T0D (D8.tree x a))
      (fun z => if z ∈ B then 1 else 0) (fun _ => 1)).filter (v <+: ·) =
      P8.below L₀ x a (D8.stopped L₀ x a B) v := by
    ext y
    simp only [P8.below, Finset.mem_filter, D8.roots, D8.stopped, SCShort.stoppedFn, decide_eq_true_eq]
    constructor
    · rintro ⟨hyS, hvy⟩; exact ⟨(Finset.mem_filter.mp hyS).1, hyS, hvy⟩
    · rintro ⟨_, hyS, hvy⟩; exact ⟨hyS, hvy⟩
  unfold P8.energy
  rw [he, show ((d - 1 + 1 : ℕ) : ℝ) = (d : ℝ) by exact_mod_cast (show d - 1 + 1 = d by omega)]
  exact h1

/-- Uniform bound `‖unitChange‖ ≤ 2` for `.fore` `.z4` rows on ALL of `dom L₀`. -/
lemma unitChange_fore_norm_le_two (η : D6.Sample L₀ p x) (a : D8.Request x)
    (hch : a.inc.1.ch = .fore) (B : D8.Mask d)
    (hs : P8.Sparse L₀ x a (D8.stopped L₀ x a B)) {v : ℂ} (hv : v ∈ dom L₀) :
    ‖altAgy.unitChange L₀ p x η a B v‖ ≤ 2 := by
  set T0 := D8.T0D (D8.tree x a)
  set W : Pos (d - 1) → ℝ := fun z => if z ∈ B then 1 else 0
  set θ : Pos (d - 1) → ℝ := fun _ => 1
  unfold altAgy.unitChange altAgy.unitAtDepth
  simp only [hch]
  split
  · rw [sub_self, norm_zero]; norm_num
  · rw [mul_sub, sub_sub_cancel_left, norm_neg, norm_mul]
    have hvac := altAgy.vacancy_norm_le L₀ p x a.path
      (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)) a.inc.1.pos
    have hs_en := sparse_to_energy_env hd Q ε h x a B hs
    set D := D8.tree x a
    set y₀ := P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)
    set draw := D6.observed x L₀ p η
    set pm := D8.status L₀ p x a.path y₀ a.idx
    set st := D8.marks x D (D8.terminals x K₀ D (some (D8.stopped L₀ x a B, v)) ∪ D8.terminals x K₀ D none) pm
    set σ := D8.sigTD D draw.redraw
    have h1 := z4f_norm_le_one_of_root hd Q ε h T0 W θ st σ none hs_en
      (fun _ _ he => by cases he) (fun _ _ he => by cases he) hv
    have h2 := tf_norm_le_one_root hd (promAt T0 st) σ none (fun _ _ he => by cases he)
    have hdiff : ‖z4DO_f Lblk bblk T0 (stoppedFn Lblk bblk T0 W θ) st σ v‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by linarith)
    calc _ ≤ 1 * 2 := mul_le_mul hvac hdiff (norm_nonneg _) zero_le_one
      _ = 2 := one_mul 2

/-- Uniform bound `‖unitChange‖ ≤ 8` for `.stop` `.z4` rows on ALL of `dom L₀`. -/
lemma unitChange_stop_norm_le_eight (η : D6.Sample L₀ p x) (a : D8.Request x)
    (hch : a.inc.1.ch = .stop) (B : D8.Mask d)
    (hs : P8.Sparse L₀ x a (D8.stopped L₀ x a B)) {v : ℂ} (hv : v ∈ dom L₀) :
    ‖altAgy.unitChange L₀ p x η a B v‖ ≤ 8 := by
  classical
  have hL1 : 1 ≤ Lblk := le_trans (by decide : 1 ≤ 8) (le_max_left 8 _)
  have hd' : 2 ≤ d - 1 + 1 := by omega
  set y₀ := P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)
  set D := D8.tree x a
  set T0 := D8.T0D D
  set W : Pos (d - 1) → ℝ := fun z => if z ∈ B then 1 else 0
  set θ : Pos (d - 1) → ℝ := fun _ => 1
  set f := stoppedFn Lblk bblk T0 W θ
  set draw := D6.observed x L₀ p η
  set pm := D8.status L₀ p x a.path y₀ a.idx
  set s := some (D8.stopped L₀ x a B, v)
  set st1 := D8.marks x D (D8.terminals x K₀ D s ∪ D8.terminals x K₀ D none) pm
  set st0 := D8.marks x D (D8.terminals x K₀ D none ∪ D8.terminals x K₀ D none) pm
  have hprom_eq : promAt T0 st0 = promAt T0 st1 :=
    (promAt_congr_leaves T0 st1 st0 (fun γ hγ => marks_eq_on_leaves x D K₀ s pm hγ)).symm
  have hU_eq : altAgy.unitChange L₀ p x η a B v =
      z4DO_U Lblk bblk Bbuf (K₀).omegaK4 (D5.stopGap a.recd.base a.inc.1.pos)
        T0 D.J f st1 (decide (D.u ∈ draw.spin)) (D8.sigTD D draw.spin) v := by
    unfold altAgy.unitChange altAgy.unitAtDepth D8.link; simp only [hch]
    show z4U Lblk bblk Bbuf (K₀).omegaK4 _ T0 D.J f st1 _ _ v -
      z4UOrig Lblk bblk Bbuf (K₀).omegaK4 _ T0 D.J st0 _ _ = _
    unfold z4DO_U z4UOrig; rw [hprom_eq]; rfl
  rw [hU_eq]
  have hs_en := sparse_to_energy_env hd Q ε h x a B hs
  set σu := decide (D.u ∈ draw.spin)
  set σ := D8.sigTD D draw.spin
  set g := D5.stopGap a.recd.base a.inc.1.pos
  unfold z4DO_U z4U z4UOrig k4U
  cases hc : SC.Phi.K4.k4case2 Lblk bblk Bbuf (K₀).omegaK4 g T0 D.J (fun q => f q = true) with
  | a =>
    have hc0 := k4case2_orig_of_eq.1 hc; rw [hc0]
    simp only [yT, parS, ↓reduceIte]
    have hsub : (z4f Lblk bblk T0 f st1 none σ v [] * ((1 - bv σu : ℝ) : ℂ) - (sp σ [] : ℂ)) -
        ((tv (promAt T0 st1) σ [] * (1 - bv σu) - sp σ [] : ℝ) : ℂ) =
        (z4f Lblk bblk T0 f st1 none σ v [] - (tf (promAt T0 st1) σ none [] : ℂ)) *
          ((1 - bv σu : ℝ) : ℂ) := by unfold tf; push_cast; ring
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 := z4f_norm_le_one_of_root hd Q ε h T0 W θ st1 σ none hs_en
      (fun _ _ he => by cases he) (fun _ _ he => by cases he) hv
    have h2 := tf_norm_le_one_root hd (promAt T0 st1) σ none (fun _ _ he => by cases he)
    have hbv : |1 - bv σu| ≤ 1 := by cases σu <;> simp [bv]
    calc _ ≤ 2 * 1 := mul_le_mul ((norm_sub_le _ _).trans (by linarith)) hbv (abs_nonneg _) (by norm_num)
      _ ≤ 8 := by norm_num
  | b =>
    have hc0 := k4case2_orig_of_eq.2.1 hc; rw [hc0]; simp
  | d =>
    obtain ⟨hc0, _⟩ := k4case2_orig_of_eq.2.2.1 hc; rw [hc0, zero_sub, norm_neg]
    set a_pos := k4a Lblk Bbuf (K₀).omegaK4 g D.J
    set ov : Option (Pos (d - 1) × ℝ) := some (a_pos, pN (d - 1))
    have hpf : (fun q : Pos (d - 1) => (false : Bool) = true) = fun _ => False := by funext q; simp
    obtain ⟨m0, hm1, hal, hreg0⟩ := SC.Proj.k4c_reach hL1 (by rw [hpf]; exact hc0)
    have hact_k : ∀ k < m0, P8.Active ov (a_pos.take (k * Lblk)) := fun k hk a' pa' heq hpre => by
      simp only [ov, Option.some.injEq, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      have hle := hpre.length_le
      have hkl : (a_pos.take (k * Lblk)).length = k * Lblk := by
        rw [List.length_take, hal, min_eq_left (Nat.mul_le_mul_right Lblk hk.le)]
      rw [hal, hkl] at hle
      have : k * Lblk < m0 * Lblk := Nat.mul_lt_mul_of_pos_right hk (by omega)
      omega
    have hdp_le1 : dpow (d - 1) ((1 - epsZ8 hd ε / 2) * (a_pos.length : ℝ)) ≤ 1 := by
      have h1 : dpow (d - 1) 0 = 1 := by unfold dpow; simp
      rw [← h1]
      apply dpow_mono_le hd'
      have hle : epsZ8 hd ε ≤ 1 := (epsZ8_le_decRate hd ε h).trans (by
        have hb := beta_le_tiny_log hd ε h; have hlog := ConcreteCA1.L.log_pos_of_two_le hd
        unfold decRate; rw [div_le_one (by positivity)]; linarith)
      nlinarith [Nat.cast_nonneg (α := ℝ) a_pos.length]
    have hQ0 : ‖(k3Q Lblk (promAt T0 st1) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ a_pos : ℂ)‖ ≤ 1 := by
      have hS_zero : stopSet Lblk bblk T0 (fun _ => 0) (fun _ => 1) = ∅ := by
        ext p'; simp only [stopSet, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro _ _ h10; linarith
      have hf_zero : stoppedFn Lblk bblk T0 (fun _ => 0) (fun _ => 1) = fun _ => false := by
        funext p'; unfold stoppedFn; rw [hS_zero]; simp
      have hs_zero : ∀ v', isRegOf Lblk bblk T0 (stoppedFn Lblk bblk T0 (fun _ => 0) (fun _ => 1)) v' = true →
          P8.energy dec (stopSet Lblk bblk T0 (fun _ => 0) (fun _ => 1)) v' ≤ 2 := by
        intro v' _; rw [hS_zero]; simp [P8.energy]
      have hreg_z : ∀ k < m0, isRegOf Lblk bblk T0
          (stoppedFn Lblk bblk T0 (fun _ => 0) (fun _ => 1)) (a_pos.take (k * Lblk)) = true := by
        rw [hf_zero]; exact hreg0
      have hov_z : OvOK Lblk bblk T0 (stoppedFn Lblk bblk T0 (fun _ => 0) (fun _ => 1)) ov := by
        intro a' pa' heq
        simp only [ov, Option.some.injEq, Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        exact ⟨rfl, ⟨m0, hm1, hal, hreg_z⟩⟩
      have hw0 : (0 : ℂ) ∈ dom L₀ := by
        have ht0 : (0 : ℂ) ∈ InterpLog.tube (L₀).K.rv :=
          ⟨0, le_rfl, zero_le_one, by simp only [Complex.ofReal_zero, sub_self, norm_zero]; exact (D0.tube_pos hd ε h).le⟩
        exact (P8.dom_tube hd Q ε h).2 ht0
      have hq := z4Q_norm_and_diff_le_of_rate hd Q ε h (epsZ8_pos hd ε h) (epsZ8_le_decRate hd ε h)
        (small_150_le_epsZ8_log hd ε h) T0 (fun _ => 0) (fun _ => 1) st1 ov σu σ hs_zero hov_z hw0
        a_pos m0 hal hreg_z hreg0 hact_k
      have hdiff0 : z4Q Lblk bblk T0 (stoppedFn Lblk bblk T0 (fun _ => 0) (fun _ => 1))
          st1 ov σu σ 0 a_pos -
          (k3Q Lblk (promAt T0 st1) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ a_pos : ℂ) = 0 := by
        have hle0 := hq.2; rw [hS_zero, Finset.sum_empty, mul_zero] at hle0; exact norm_le_zero_iff.mp hle0
      have heqQ : (k3Q Lblk (promAt T0 st1) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ a_pos : ℂ) =
          z4Q Lblk bblk T0 (stoppedFn Lblk bblk T0 (fun _ => 0) (fun _ => 1)) st1 ov σu σ 0 a_pos :=
        (sub_eq_zero.mp hdiff0).symm
      rw [heqQ]; exact hq.1.trans hdp_le1
    have ht1 := tf_norm_le_one_root hd (promAt T0 st1) σ none (fun _ _ he => by cases he)
    have ht2 := tf_norm_le_one_root hd (promAt T0 st1) σ ov (fun a' pa' he => by
      simp only [ov, Option.some.injEq, Prod.mk.injEq] at he; exact he.2.symm)
    have hbv : ‖((1 - bv σu : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]; cases σu <;> simp [bv]
    have hyT : ‖(yT (pN (d - 1)) σu σ a_pos : ℂ)‖ ≤ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      unfold yT
      have hp : 0 ≤ pN (d - 1) ∧ pN (d - 1) ≤ 1 := by
        unfold pN
        have hd0 : (0 : ℝ) < (d - 1 + 1 : ℕ) := by positivity
        exact ⟨by positivity, by rw [div_le_one hd0]; exact_mod_cast (show 1 ≤ d - 1 + 1 by omega)⟩
      have hsp : 0 ≤ sp σ a_pos ∧ sp σ a_pos ≤ 1 := by cases hσ : σ a_pos <;> simp [sp, bv, hσ]
      have hpar : 0 ≤ 1 - bv (parS σu σ a_pos) ∧ 1 - bv (parS σu σ a_pos) ≤ 1 := by
        cases parS σu σ a_pos <;> simp [bv]
      rw [abs_le]; constructor <;> nlinarith only [hp.1, hp.2, hsp.1, hsp.2, hpar.1, hpar.2]
    have hrew : (((tv (promAt T0 st1) σ [] - tvO (promAt T0 st1) σ a_pos (pN (d - 1)) []) * (1 - bv σu) +
          k3Q Lblk (promAt T0 st1) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ a_pos *
            yT (pN (d - 1)) σu σ a_pos : ℝ) : ℂ) =
        ((tf (promAt T0 st1) σ none [] : ℂ) - (tf (promAt T0 st1) σ ov [] : ℂ)) * ((1 - bv σu : ℝ) : ℂ) +
        (k3Q Lblk (promAt T0 st1) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ a_pos : ℂ) *
          (yT (pN (d - 1)) σu σ a_pos : ℂ) := by unfold tf; push_cast; ring
    rw [hrew]
    have h1 := norm_add_le
      (((tf (promAt T0 st1) σ none [] : ℂ) - (tf (promAt T0 st1) σ ov [] : ℂ)) * ((1 - bv σu : ℝ) : ℂ))
      ((k3Q Lblk (promAt T0 st1) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ a_pos : ℂ) *
        (yT (pN (d - 1)) σu σ a_pos : ℂ))
    rw [norm_mul, norm_mul] at h1
    have hA : ‖(tf (promAt T0 st1) σ none [] : ℂ) - (tf (promAt T0 st1) σ ov [] : ℂ)‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by linarith)
    have hM1 : ‖(tf (promAt T0 st1) σ none [] : ℂ) - (tf (promAt T0 st1) σ ov [] : ℂ)‖ *
        ‖((1 - bv σu : ℝ) : ℂ)‖ ≤ 2 * 1 := mul_le_mul hA hbv (norm_nonneg _) (by norm_num)
    have hM2 : ‖(k3Q Lblk (promAt T0 st1) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ a_pos : ℂ)‖ *
        ‖(yT (pN (d - 1)) σu σ a_pos : ℂ)‖ ≤ 1 * 2 := mul_le_mul hQ0 hyT (norm_nonneg _) (by norm_num)
    linarith
  | c =>
    have hc0 := k4case2_orig_of_eq.2.2.2 hc; rw [hc0]
    set a_pos := k4a Lblk Bbuf (K₀).omegaK4 g D.J
    set ov : Option (Pos (d - 1) × ℝ) := some (a_pos, pN (d - 1))
    obtain ⟨m0, hm1, hal, hreg⟩ := SC.Proj.k4c_reach hL1 hc
    have hpf : (fun q : Pos (d - 1) => (false : Bool) = true) = fun _ => False := by funext q; simp
    obtain ⟨m1, _, hal1, hreg0⟩ := SC.Proj.k4c_reach hL1 (by rw [hpf]; exact hc0)
    have hm_eq : m1 = m0 := Nat.eq_of_mul_eq_mul_right (by omega) (hal1.symm.trans hal)
    rw [hm_eq] at hreg0
    have hov : OvOK Lblk bblk T0 f ov := fun a' pa' heq => by
      simp only [ov, Option.some.injEq, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩; exact ⟨rfl, ⟨m0, hm1, hal, hreg⟩⟩
    have hact_k : ∀ k < m0, P8.Active ov (a_pos.take (k * Lblk)) := fun k hk a' pa' heq hpre => by
      simp only [ov, Option.some.injEq, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      have hle := hpre.length_le
      have hkl : (a_pos.take (k * Lblk)).length = k * Lblk := by
        rw [List.length_take, hal, min_eq_left (Nat.mul_le_mul_right Lblk hk.le)]
      rw [hal, hkl] at hle
      have : k * Lblk < m0 * Lblk := Nat.mul_lt_mul_of_pos_right hk (by omega)
      omega
    have hact0 : P8.Active ov [] := by simpa using hact_k 0 (by omega)
    have hQ := (z4Q_norm_and_diff_le_of_rate hd Q ε h (epsZ8_pos hd ε h) (epsZ8_le_decRate hd ε h)
      (small_150_le_epsZ8_log hd ε h) T0 W θ st1 ov σu σ hs_en hov hv a_pos m0 hal hreg hreg0 hact_k).1
    have hdp_le1 : dpow (d - 1) ((1 - epsZ8 hd ε / 2) * (a_pos.length : ℝ)) ≤ 1 := by
      have h1 : dpow (d - 1) 0 = 1 := by unfold dpow; simp
      rw [← h1]
      apply dpow_mono_le hd'
      have hle : epsZ8 hd ε ≤ 1 := (epsZ8_le_decRate hd ε h).trans (by
        have hb := beta_le_tiny_log hd ε h; have hlog := ConcreteCA1.L.log_pos_of_two_le hd
        unfold decRate; rw [div_le_one (by positivity)]; linarith)
      nlinarith [Nat.cast_nonneg (α := ℝ) a_pos.length]
    have hQ1 : ‖z4Q Lblk bblk T0 f st1 ov σu σ v a_pos‖ ≤ 1 := hQ.trans hdp_le1
    have hQ0 : ‖(k3Q Lblk (promAt T0 st1) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ a_pos : ℂ)‖ ≤ 1 := by
      have hS_zero : stopSet Lblk bblk T0 (fun _ => 0) (fun _ => 1) = ∅ := by
        ext p'; simp only [stopSet, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro _ _ h10; linarith
      have hf_zero : stoppedFn Lblk bblk T0 (fun _ => 0) (fun _ => 1) = fun _ => false := by
        funext p'; unfold stoppedFn; rw [hS_zero]; simp
      have hs_zero : ∀ v', isRegOf Lblk bblk T0 (stoppedFn Lblk bblk T0 (fun _ => 0) (fun _ => 1)) v' = true →
          P8.energy dec (stopSet Lblk bblk T0 (fun _ => 0) (fun _ => 1)) v' ≤ 2 := by
        intro v' _; rw [hS_zero]; simp [P8.energy]
      have hreg_z : ∀ k < m0, isRegOf Lblk bblk T0
          (stoppedFn Lblk bblk T0 (fun _ => 0) (fun _ => 1)) (a_pos.take (k * Lblk)) = true := by
        rw [hf_zero]; exact hreg0
      have hov_z : OvOK Lblk bblk T0 (stoppedFn Lblk bblk T0 (fun _ => 0) (fun _ => 1)) ov := by
        intro a' pa' heq
        simp only [ov, Option.some.injEq, Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        exact ⟨rfl, ⟨m0, hm1, hal, hreg_z⟩⟩
      have hw0 : (0 : ℂ) ∈ dom L₀ := by
        have ht0 : (0 : ℂ) ∈ InterpLog.tube (L₀).K.rv :=
          ⟨0, le_rfl, zero_le_one, by simp only [Complex.ofReal_zero, sub_self, norm_zero]; exact (D0.tube_pos hd ε h).le⟩
        exact (P8.dom_tube hd Q ε h).2 ht0
      have hq := z4Q_norm_and_diff_le_of_rate hd Q ε h (epsZ8_pos hd ε h) (epsZ8_le_decRate hd ε h)
        (small_150_le_epsZ8_log hd ε h) T0 (fun _ => 0) (fun _ => 1) st1 ov σu σ hs_zero hov_z hw0
        a_pos m0 hal hreg_z hreg0 hact_k
      have hdiff0 : z4Q Lblk bblk T0 (stoppedFn Lblk bblk T0 (fun _ => 0) (fun _ => 1))
          st1 ov σu σ 0 a_pos -
          (k3Q Lblk (promAt T0 st1) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ a_pos : ℂ) = 0 := by
        have hle0 := hq.2; rw [hS_zero, Finset.sum_empty, mul_zero] at hle0; exact norm_le_zero_iff.mp hle0
      have heqQ : (k3Q Lblk (promAt T0 st1) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ a_pos : ℂ) =
          z4Q Lblk bblk T0 (stoppedFn Lblk bblk T0 (fun _ => 0) (fun _ => 1)) st1 ov σu σ 0 a_pos :=
        (sub_eq_zero.mp hdiff0).symm
      rw [heqQ]; exact hq.1.trans hdp_le1
    have hf1 := z4f_norm_le_one_of_root hd Q ε h T0 W θ st1 σ none hs_en
      (fun _ _ he => by cases he) (fun _ _ he => by cases he) hv
    have hf2 := z4f_norm_le_one_of_root hd Q ε h T0 W θ st1 σ ov hs_en hov hact0 hv
    have ht1 := tf_norm_le_one_root hd (promAt T0 st1) σ none (fun _ _ he => by cases he)
    have ht2 := tf_norm_le_one_root hd (promAt T0 st1) σ ov (fun a' pa' he => by
      simp only [ov, Option.some.injEq, Prod.mk.injEq] at he; exact he.2.symm)
    have hbv : ‖((1 - bv σu : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]; cases σu <;> simp [bv]
    have hyT : ‖(yT (pN (d - 1)) σu σ a_pos : ℂ)‖ ≤ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      unfold yT
      have hp : 0 ≤ pN (d - 1) ∧ pN (d - 1) ≤ 1 := by
        unfold pN
        have hd0 : (0 : ℝ) < (d - 1 + 1 : ℕ) := by positivity
        exact ⟨by positivity, by rw [div_le_one hd0]; exact_mod_cast (show 1 ≤ d - 1 + 1 by omega)⟩
      have hsp : 0 ≤ sp σ a_pos ∧ sp σ a_pos ≤ 1 := by cases hσ : σ a_pos <;> simp [sp, bv, hσ]
      have hpar : 0 ≤ 1 - bv (parS σu σ a_pos) ∧ 1 - bv (parS σu σ a_pos) ≤ 1 := by
        cases parS σu σ a_pos <;> simp [bv]
      rw [abs_le]; constructor <;> nlinarith only [hp.1, hp.2, hsp.1, hsp.2, hpar.1, hpar.2]
    have hrew : ((z4f Lblk bblk T0 f st1 none σ v [] - z4f Lblk bblk T0 f st1 ov σ v []) *
          ((1 - bv σu : ℝ) : ℂ) +
        z4Q Lblk bblk T0 f st1 ov σu σ v a_pos * (yT (pN (d - 1)) σu σ a_pos : ℂ)) -
        (((tv (promAt T0 st1) σ [] - tvO (promAt T0 st1) σ a_pos (pN (d - 1)) []) * (1 - bv σu) +
          k3Q Lblk (promAt T0 st1) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ a_pos *
            yT (pN (d - 1)) σu σ a_pos : ℝ) : ℂ) =
        ((z4f Lblk bblk T0 f st1 none σ v [] - (tf (promAt T0 st1) σ none [] : ℂ)) -
          (z4f Lblk bblk T0 f st1 ov σ v [] - (tf (promAt T0 st1) σ ov [] : ℂ))) *
            ((1 - bv σu : ℝ) : ℂ) +
        (z4Q Lblk bblk T0 f st1 ov σu σ v a_pos -
          (k3Q Lblk (promAt T0 st1) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ a_pos : ℂ)) *
            (yT (pN (d - 1)) σu σ a_pos : ℂ) := by simp only [tf]; push_cast; ring
    rw [hrew]
    have hA : ‖((z4f Lblk bblk T0 f st1 none σ v [] - (tf (promAt T0 st1) σ none [] : ℂ)) -
          (z4f Lblk bblk T0 f st1 ov σ v [] - (tf (promAt T0 st1) σ ov [] : ℂ))) *
          ((1 - bv σu : ℝ) : ℂ)‖ ≤ 4 := by
      rw [norm_mul]
      have hsub1 : ‖z4f Lblk bblk T0 f st1 none σ v [] - (tf (promAt T0 st1) σ none [] : ℂ)‖ ≤ 2 :=
        (norm_sub_le _ _).trans (by linarith)
      have hsub2 : ‖z4f Lblk bblk T0 f st1 ov σ v [] - (tf (promAt T0 st1) σ ov [] : ℂ)‖ ≤ 2 :=
        (norm_sub_le _ _).trans (by linarith)
      calc _ ≤ 4 * 1 := mul_le_mul ((norm_sub_le _ _).trans (by linarith)) hbv (norm_nonneg _) (by norm_num)
        _ = 4 := mul_one 4
    have hB : ‖(z4Q Lblk bblk T0 f st1 ov σu σ v a_pos -
          (k3Q Lblk (promAt T0 st1) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ a_pos : ℂ)) *
          (yT (pN (d - 1)) σu σ a_pos : ℂ)‖ ≤ 4 := by
      rw [norm_mul]
      calc _ ≤ 2 * 2 := mul_le_mul ((norm_sub_le _ _).trans (by linarith)) hyT (norm_nonneg _) (by norm_num)
        _ = 4 := by norm_num
    exact (norm_add_le _ _).trans (by linarith)

/-- Canonical `B`-independent `ShortLabel (d - 1)` for EVERY `.z4` request `a` across all 5 channels
(`.fore`, `.stop`, `.phys`, `.aux`, `.mat`), returning `none` when a short row has no matching
internal tree node (in which case `unitChange = 0`). -/
def reqShortLabel (a : D8.Request x) : Option (ShortLabel (d - 1)) := by
  classical
  let r := a.inc.1
  let D := D8.tree x a
  let T0 := D8.T0D D
  exact match r.ch with
  | .fore => some ShortLabel.forecast
  | .stop => some (ShortLabel.stoppedLink (D5.stopGap a.recd.base r.pos))
  | .phys | .aux | .mat =>
    if hz : ∃ z ∈ nodes T0, D8.arm x D z = some (D4.mainLeg r) then
      some (rowShortLabel hd Q ε h p x D r hz.choose)
    else none

/-- **Unified 5-channel `.z4` `unitChange` bound** at `lam = epsZ8 hd ε` on ALL of `dom L₀`:
for every `.z4` request `a` on a realized balanced cut with `η.spin ∈ indepSets` and sparse `B`:
- if `reqShortLabel a = none` (or `ℓ.gDist > CgZ4 * (1 + R)`), then `unitChange = 0`;
- if `reqShortLabel a = some ℓ` and `unitChange ≠ 0`, then `ℓ.routes ⊆ allPos T0`,
  `ℓ.gDist ≤ CgZ4 hd ε * (1 + R)`, AND BOTH the `(Z8)` linear-in-`B` bound and the `(Z9)`/`(Z10)`
  uniform `m0` bound hold at constant `Cz4All hd ε h`! -/
theorem unitChange_all_z4_bounds (η : D6.Sample L₀ p x) (a : D8.Request x)
    {u : x.V} (hbal : Balanced 4 (D8.T0D (D8.tree x a)))
    (hR : CompT11.IsRealize x.P.GS (D8.tree x a).u (D8.T0D (D8.tree x a)) (CompT11.layLab (D8.tree x a).c))
    (hcut : SCCutsPre.IsCut x.P.GS (d - 1 + 1) u (some (D8.tree x a).u) (D8.tree x a).c)
    (hη : (D6.observed x L₀ p η).spin ∈ indepSets x.P.G x.P.S)
    {B : D8.Mask d} (hsp : P8.Sparse L₀ x a (D8.stopped L₀ x a B))
    {v : ℂ} (hv : v ∈ dom L₀) {R : ℕ}
    (hRlen : ∀ q ∈ allPos (D8.T0D (D8.tree x a)), q.length ≤ R) :
    match reqShortLabel hd Q ε h p x a with
    | none => altAgy.unitChange L₀ p x η a B v = 0
    | some ℓ =>
      (∀ q ∈ ℓ.routes, q ∈ allPos (D8.T0D (D8.tree x a))) ∧
      (CgZ4 hd ε * (1 + R) < ℓ.gDist → altAgy.unitChange L₀ p x η a B v = 0) ∧
      ‖altAgy.unitChange L₀ p x η a B v‖ ≤
        Cz4All hd ε h * ∑ y ∈ B,
          dpow (d - 1) ((1 - epsZ8 hd ε) * (unionLen (y :: ℓ.routes) : ℝ)) ∧
      ‖altAgy.unitChange L₀ p x η a B v‖ ≤
        Cz4All hd ε h * dpow (d - 1) ((1 - epsZ8 hd ε) * (ℓ.m0 : ℝ)) := by
  classical
  have hlam0 := epsZ8_pos hd ε h
  have hlam_le : epsZ8 hd ε ≤ dec := epsZ8_le_decRate hd ε h
  have h150 := small_150_le_epsZ8_log hd ε h
  have hω := grid_omegaK4_le_half hd ε h Q p x
  have hS_sub_B : stopSet Lblk bblk (D8.T0D (D8.tree x a)) (fun z => if z ∈ B then 1 else 0) (fun _ => 1) ⊆ B :=
    stopSet_mask_subset (D8.T0D (D8.tree x a)) B
  have hEn_le_B : P8.energy (epsZ8 hd ε)
      (stopSet Lblk bblk (D8.T0D (D8.tree x a)) (fun z => if z ∈ B then 1 else 0) (fun _ => 1)) [] ≤
      ∑ y ∈ B, dpow (d - 1) ((1 - epsZ8 hd ε) * (unionLen [y] : ℝ)) := by
    have hE_eq : P8.energy (epsZ8 hd ε)
        (stopSet Lblk bblk (D8.T0D (D8.tree x a)) (fun z => if z ∈ B then 1 else 0) (fun _ => 1)) [] =
        ∑ y ∈ stopSet Lblk bblk (D8.T0D (D8.tree x a)) (fun z => if z ∈ B then 1 else 0) (fun _ => 1),
          dpow (d - 1) ((1 - epsZ8 hd ε) * (unionLen [y] : ℝ)) := by
      unfold P8.energy dpow
      rw [Finset.filter_true_of_mem (fun y _ => List.nil_prefix)]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [show ((d - 1 + 1 : ℕ) : ℝ) = (d : ℝ) by exact_mod_cast (show d - 1 + 1 = d by omega)]
      simp only [List.length_nil, Nat.sub_zero, unionLen_singleton_env]; congr 1; ring
    rw [hE_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg hS_sub_B fun _ _ _ => SC.Proj.dpow_nonneg _ _
  have hdp0 : dpow (d - 1) ((1 - epsZ8 hd ε) * (0 : ℝ)) = 1 := by unfold dpow; simp
  cases hch : a.inc.1.ch with
  | fore =>
    simp only [reqShortLabel, hch]
    refine ⟨by simp [ShortLabel.routes], fun hlt => by simp [ShortLabel.gDist] at hlt, ?_, ?_⟩
    · have hf := unitChange_fore_linear_le_of_rate hd Q ε h p x hlam0 hlam_le h150 η a hch B hsp hv
      have hC : 9 * s₀ / (d : ℝ) ≤ Cz4All hd ε h :=
        le_trans (le_max_left _ _) (le_max_left _ _)
      exact hf.trans (mul_le_mul hC hEn_le_B (P8.energy_nn _ _ _) (Cz4All_nonneg hd ε h))
    · simp only [ShortLabel.m0, ShortLabel.routes, unionLen, List.foldr_nil, Finset.card_empty,
        Nat.cast_zero, hdp0, mul_one]
      exact (unitChange_fore_norm_le_two hd Q ε h p x η a hch B hsp hv).trans
        (by linarith [Cz4All_ge_eight hd ε h])
  | stop =>
    simp only [reqShortLabel, hch]
    refine ⟨by simp [ShortLabel.routes], ?_, ?_, ?_⟩
    · intro hlt
      simp only [ShortLabel.gDist] at hlt
      have hla : R < la Lblk (lamK (K₀).omegaK4 (D5.stopGap a.recd.base a.inc.1.pos) Bbuf) := by
        by_contra hle; push Not at hle
        exact absurd (gDist_le_of_la_le hd ε hω hle) (not_le.mpr hlt)
      exact unitChange_stop_eq_zero_large_g hd Q ε h p x η a hch B v hRlen hla
    · have hs := unitChange_stop_linear_le_of_rate hd Q ε h p x hlam0 hlam_le h150 η a hch B hsp hv
      have hC : (6913 : ℝ) ≤ Cz4All hd ε h := le_trans (le_max_right _ _) (le_max_left _ _)
      exact hs.trans (mul_le_mul hC hEn_le_B (P8.energy_nn _ _ _) (Cz4All_nonneg hd ε h))
    · simp only [ShortLabel.m0, ShortLabel.routes, unionLen, List.foldr_nil, Finset.card_empty,
        Nat.cast_zero, hdp0, mul_one]
      exact (unitChange_stop_norm_le_eight hd Q ε h p x η a hch B hsp hv).trans
        (Cz4All_ge_eight hd ε h)
  | phys | aux | mat =>
    have hch3 : a.inc.1.ch = .phys ∨ a.inc.1.ch = .aux ∨ a.inc.1.ch = .mat := by
      first | exact Or.inl hch | exact Or.inr (Or.inl hch) | exact Or.inr (Or.inr hch)
    have hmain := unitChange_short_z4_linear_le_of_rate hd Q ε h p x hlam0 hlam_le h150
      η a hch3 hbal hR hcut hη hsp hv
    simp only [reqShortLabel, hch]
    split_ifs with hex
    · set z := hex.choose
      obtain ⟨hzN, hzA⟩ := hex.choose_spec
      obtain ⟨hroutes, hlin, hunif⟩ := hmain.2 z hzN hzA
      have hC : CmatZ4 hd ε h ≤ Cz4All hd ε h := le_max_right _ _
      refine ⟨hroutes, ?_, ?_, ?_⟩
      · intro hlt
        cases halt : a.inc.1.alt with
        | none =>
          have hg0 : (rowShortLabel hd Q ε h p x (D8.tree x a) a.inc.1 z).gDist = 0 := by
            unfold rowShortLabel; dsimp only; rw [halt]; rfl
          rw [hg0] at hlt; omega
        | some gp =>
          rcases gp with ⟨g₀, pos⟩
          have hgeq : (rowShortLabel hd Q ε h p x (D8.tree x a) a.inc.1 z).gDist = g₀ := by
            unfold rowShortLabel; dsimp only; rw [halt]; rfl
          rw [hgeq] at hlt
          have hla : R < la Lblk (lamK (K₀).omegaK4 g₀ Bbuf) := by
            by_contra hle; push Not at hle
            exact absurd (gDist_le_of_la_le hd ε hω hle) (not_le.mpr hlt)
          exact unitChange_short_z4_eq_zero_large_g hd Q ε h p x η a B v hch3 halt hRlen hla
      · exact hlin.trans (mul_le_mul_of_nonneg_right hC
          (Finset.sum_nonneg fun _ _ => SC.Proj.dpow_nonneg _ _))
      · exact hunif.trans (mul_le_mul_of_nonneg_right hC (SC.Proj.dpow_nonneg _ _))
    · push Not at hex
      exact hmain.1 hex

end UniformFiveChannel

/-! ## 4. Concrete `(Z2)` + `(Z8)` + `(Z9)` + `(Z10)` + `Paid1` envelope `bZ4` -/

section ConcreteZ4Envelope

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "Lblk" => (D0.len d (D0.small hd ε))
local notation "bblk" => (ConcreteCA1.L.bblkT d (D0.small hd ε))

/-- Explicit `(Z2)` constant at `D0` parameters (`Cdisp = 1`). -/
def C_Z2_D0 : ℝ := (z2_explicit_at_D0 hd ε h 1).choose

lemma C_Z2_D0_nonneg : 0 ≤ C_Z2_D0 hd ε h := (z2_explicit_at_D0 hd ε h 1).choose_spec.1

/-- Explicit `(Z9)` constants `(cZ9, C_Z9)` instantiated at `a = aZ2`, `c8 = cZ8 (CgZ4)`,
`C2 = C_Z2_D0`, `C6 = Cz4All`, `C8 = CetaZ8 (CgZ4) * Cz4All`, `ε = epsZ8`. -/
private lemma z9_inst_spec :
    ∃ c' C : ℝ, 0 < c' ∧ 0 ≤ C ∧
      ∀ {ι α : Type} [Fintype ι] [DecidableEq ι] (I : Finset ι)
        (R : ι → ℕ) (Wx bstar : ι → ℝ) (Ocard : ℝ),
        0 ≤ Ocard →
        (∀ i ∈ I, 0 ≤ Wx i ∧ Real.exp (aZ2 hd ε * (R i : ℝ)) * Wx i ≤ bstar i) →
        ∑ i ∈ I, Real.exp (aZ2 hd ε * (R i : ℝ)) * Wx i ≤ C_Z2_D0 hd ε h * Ocard →
        ∀ (labs : ι → Finset α) (m0 g : ι → α → ℕ) (Dsup : ι → α → ℝ),
          (∀ i ∈ I, ∀ ℓ ∈ labs i, 0 ≤ Dsup i ℓ ∧ m0 i ℓ ≤ 2 * R i ∧
            Dsup i ℓ ≤ Cz4All hd ε h * dpow (d - 1) ((1 - epsZ8 hd ε) * (m0 i ℓ : ℝ))) →
          (∀ i ∈ I, z8Sum (cZ8 hd ε (CgZ4 hd ε)) (labs i) (m0 i) (g i) (Dsup i) ≤
            (CetaZ8 hd ε (CgZ4 hd ε) * Cz4All hd ε h) * Real.exp ((aZ2 hd ε / 4) * (R i : ℝ)) * Wx i) →
          (∀ i ∈ I, z9RowSum d c' (R i) (labs i) (m0 i) (g i) (Dsup i) ≤ C * bstar i) ∧
          ∑ i ∈ I, z9RowSum d c' (R i) (labs i) (m0 i) (g i) (Dsup i) ≤ C * Ocard := by
  have hcast : d - 1 + 1 = d := by omega
  have hcastR : ((d - 1 + 1 : ℕ) : ℝ) = (d : ℝ) := by exact_mod_cast hcast
  have h2eps : 2 * epsZ8 hd ε * Real.log ((d - 1 + 1 : ℕ) : ℝ) ≤ aZ2 hd ε / 4 := by
    rw [hcastR]; exact two_epsZ8_log_le_etaZ8 hd ε
  have hz9 := SCShort.z9_sq (d - 1) (by omega) (aZ2 hd ε) (cZ8 hd ε (CgZ4 hd ε))
    (C_Z2_D0 hd ε h) (Cz4All hd ε h) (CetaZ8 hd ε (CgZ4 hd ε) * Cz4All hd ε h)
    (aZ2_pos hd ε) (cZ8_pos hd ε (CgZ4 hd ε)) (C_Z2_D0_nonneg hd ε h) (Cz4All_nonneg hd ε h)
    (mul_nonneg (CetaZ8_nonneg hd ε (CgZ4 hd ε)) (Cz4All_nonneg hd ε h))
    (epsZ8 hd ε) (epsZ8_pos hd ε h) h2eps
  simpa only [hcast] using hz9

def cZ9 : ℝ := (z9_inst_spec hd ε h).choose
def C_Z9 : ℝ := (z9_inst_spec hd ε h).choose_spec.choose

lemma cZ9_pos : 0 < cZ9 hd ε h := (z9_inst_spec hd ε h).choose_spec.choose_spec.1
lemma C_Z9_nonneg : 0 ≤ C_Z9 hd ε h := (z9_inst_spec hd ε h).choose_spec.choose_spec.2.1

/-- Explicit `(Z10)` parameters `D1 = 5 * (log d + 1) / aZ2`, `τ1 = 2 * epsZ8 * log d`,
and `(τ2_Z10, C_Z10)`. -/
def D1_Z10 : ℝ := 5 * (Real.log d + 1) / aZ2 hd ε
def tau1_Z10 : ℝ := 2 * epsZ8 hd ε * Real.log d

lemma z10_inst_spec :
    ∃ τ2 C : ℝ, 0 < τ2 ∧ 0 ≤ C ∧
      (∀ (R m0 : ℕ) (Dval Wx bstar : ℝ),
        0 ≤ Dval → 0 ≤ Wx → Real.exp (aZ2 hd ε * (R : ℝ)) * Wx ≤ bstar →
        Dval ≤ Cz4All hd ε h * dpow (d - 1) ((1 - epsZ8 hd ε) * (m0 : ℝ)) →
        Dval ≤ (CetaZ8 hd ε (CgZ4 hd ε) * Cz4All hd ε h) *
          Real.exp ((aZ2 hd ε / 4) * (R : ℝ)) * Wx →
        Real.exp (τ2 * (R : ℝ)) * Dval ≤
          C * dpow (d - 1) (m0 : ℝ) * Real.exp (tau1_Z10 hd ε * (m0 : ℝ)) *
            (if (R : ℝ) ≤ D1_Z10 hd ε * (m0 : ℝ) then 1 else bstar)) ∧
      (∀ (R : ℕ) (Dval Wx bstar : ℝ),
        0 ≤ Dval → 0 ≤ Wx → Real.exp (aZ2 hd ε * (R : ℝ)) * Wx ≤ bstar →
        Dval ≤ (CetaZ8 hd ε (CgZ4 hd ε) * Cz4All hd ε h) *
          Real.exp ((aZ2 hd ε / 4) * (R : ℝ)) * Wx →
        Real.exp (τ2 * (R : ℝ)) * Dval ≤ C * bstar) := by
  have hcast : d - 1 + 1 = d := by omega
  have hcastR : ((d - 1 + 1 : ℕ) : ℝ) = (d : ℝ) := by exact_mod_cast hcast
  have hlog := ConcreteCA1.L.log_pos_of_two_le hd
  have ha0 := aZ2_pos hd ε
  have hD1 : 4 * (Real.log ((d - 1 + 1 : ℕ) : ℝ) + 1) / aZ2 hd ε < D1_Z10 hd ε := by
    rw [hcastR]; unfold D1_Z10
    exact div_lt_div_of_pos_right (by linarith) ha0
  have hτ1 : 0 < tau1_Z10 hd ε := by unfold tau1_Z10; have := epsZ8_pos hd ε h; positivity
  have hepsτ : epsZ8 hd ε * Real.log ((d - 1 + 1 : ℕ) : ℝ) ≤ tau1_Z10 hd ε / 2 := by
    rw [hcastR]; unfold tau1_Z10; linarith
  obtain ⟨τ2, C, hτ2, hC, h1, h2, _⟩ := SCShort.z10_cases (d - 1) (by omega)
    (aZ2 hd ε) (D1_Z10 hd ε) (tau1_Z10 hd ε) (Cz4All hd ε h)
    (CetaZ8 hd ε (CgZ4 hd ε) * Cz4All hd ε h) ha0 hD1 hτ1 (Cz4All_nonneg hd ε h)
    (mul_nonneg (CetaZ8_nonneg hd ε (CgZ4 hd ε)) (Cz4All_nonneg hd ε h))
    (epsZ8 hd ε) (epsZ8_pos hd ε h) hepsτ
  exact ⟨τ2, C, hτ2, hC, h1, h2⟩

def tau2_Z10 : ℝ := (z10_inst_spec hd ε h).choose
def C_Z10 : ℝ := (z10_inst_spec hd ε h).choose_spec.choose

lemma tau2_Z10_pos : 0 < tau2_Z10 hd ε h := (z10_inst_spec hd ε h).choose_spec.choose_spec.1
lemma C_Z10_nonneg : 0 ≤ C_Z10 hd ε h := (z10_inst_spec hd ε h).choose_spec.choose_spec.2.1

/-- **Main concrete `.z4` `Paid1` + `(Z8)`/`(Z9)`/`(Z10)` envelope**:
for every bare-live walk `w`, sample `η`, and cover `a`, there is ONE explicit normalized
`altNamed.Paid1` vector `bZ4 : Fin x.t → ℝ` (independent of `Ostar`, `D`, `B`, `v`, `θ`, and the
label family!) dominating EVERY 5-channel `.z4` slot family simultaneously in:
- `(Z2)` raw weight: `exp (aZ2 * (1 + rho i)) * W_i [] ≤ √(C_Z2_D0 + 1) * bZ4 (Fin.rev i)` and
  `∑_i exp (aZ2 * (1 + rho i)) * W_i [] ≤ C_Z2_D0 * Ostar.card`,
- `(Z9)` per-slot `L¹ + L²`: `z9RowSum d cZ9 (rho i) (labs i) m0 gDist (Dsup i) ≤ C_Z9 * √(C_Z2_D0 + 1) * bZ4 (Fin.rev i)`
  and `∑_i z9RowSum ... ≤ C_Z9 * Ostar.card`,
- `(Z10)` scalar/forecast & individual bounds! -/
theorem bZ4_paid1_and_z9_z10 (w : Word d x.t) (hw : (x.P.bareRun w).isSome)
    (η : D6.Sample L₀ p x) (a : D7.Cover L₀ p x) :
    ∃ bZ4 : Fin x.t → ℝ,
      altNamed.Paid1 hd Q ε h p x w η a bZ4 ∧
      ∀ (Ostar : Finset ℕ) (hOs : Ostar ⊆ range (x.t + 1))
        (T0 : ℕ → PTree (d - 1))
        (Rlab : ∀ i, SC.Proj.Realize x.P.GS (SCB25.bareVtx x.P w i) (T0 i))
        (rho : ℕ → ℕ),
        (∀ i ≤ x.t, SCShort.RealizeInj x.P.GS (SCB25.bareVtx x.P w i) (Rlab i)) →
        (∀ i ≤ x.t, (rho i : ℕ∞) ≤ SC.Phi.Geo3.capFi x.P.GS (SCB25.bareVtx x.P w) (D0.cap hd ε) x.t i) →
        (∀ i ≤ x.t, (rho i : ℕ∞) ≤ SC.Phi.Geo3.capHi x.P.GS (SCB25.bareVtx x.P w) ConcreteCA1.L.CmT i) →
        (∀ i ≤ x.t, ∀ q ∈ allPos (T0 i), q.length ≤ rho i) →
        let Wx : ℕ → ℝ := fun i =>
          z1W d (4 * (Lblk + bblk + 2)) (decRate hd ε) (T0 i) Ostar (fun _ => 2)
            (SCShort.IsWitness x.P.GS (SCB25.bareVtx x.P w) (D8.geodesic x)
              (L₀).block.deltaZ1 i (Rlab i)) []
        -- (1) `(Z2)` per-slot & `L¹` bounds:
        (∀ i : Fin x.t,
          Real.exp (aZ2 hd ε * ((1 + rho i.val : ℕ) : ℝ)) * Wx i.val ≤
            Real.sqrt (C_Z2_D0 hd ε h + 1) * bZ4 (Fin.rev i)) ∧
        (∑ i ∈ range (x.t + 1),
          Real.exp (aZ2 hd ε * ((1 + rho i : ℕ) : ℝ)) * Wx i ≤
            C_Z2_D0 hd ε h * (Ostar.card : ℝ)) ∧
        -- (2) `(Z9)` per-slot & global `L¹ + L²` bounds for ANY admissible 5-channel `.z4` family:
        (∀ (labs : Fin x.t → Finset (ShortLabel (d - 1)))
           (Dsup : Fin x.t → ShortLabel (d - 1) → ℝ),
          (∀ i : Fin x.t, ∀ ℓ ∈ labs i,
            (∀ q ∈ ℓ.routes, q ∈ allPos (T0 i.val)) ∧
            ℓ.gDist ≤ CgZ4 hd ε * (1 + rho i.val) ∧
            0 ≤ Dsup i ℓ ∧
            Dsup i ℓ ≤ Cz4All hd ε h *
              ∑ y ∈ (halfSet Lblk bblk (T0 i.val)
                (z1W d (4 * (Lblk + bblk + 2)) (decRate hd ε) (T0 i.val) Ostar (fun _ => 2)
                  (SCShort.IsWitness x.P.GS (SCB25.bareVtx x.P w) (D8.geodesic x)
                    (L₀).block.deltaZ1 i.val (Rlab i.val)))).filter (fun y => y.length ≤ rho i.val),
                dpow (d - 1) ((1 - epsZ8 hd ε) * (unionLen (y :: ℓ.routes) : ℝ)) ∧
            Dsup i ℓ ≤ Cz4All hd ε h * dpow (d - 1) ((1 - epsZ8 hd ε) * (ℓ.m0 : ℝ))) →
          (∀ i : Fin x.t,
            z9RowSum d (cZ9 hd ε h) (rho i.val) (labs i) ShortLabel.m0 ShortLabel.gDist (Dsup i) ≤
              C_Z9 hd ε h * Real.sqrt (C_Z2_D0 hd ε h + 1) * bZ4 (Fin.rev i)) ∧
          ∑ i : Fin x.t,
            z9RowSum d (cZ9 hd ε h) (rho i.val) (labs i) ShortLabel.m0 ShortLabel.gDist (Dsup i) ≤
              C_Z9 hd ε h * (Ostar.card : ℝ) ∧
          -- (3) `(Z10)` individual & scalar bounds at every slot `i` and label `ℓ ∈ labs i`:
          (∀ i : Fin x.t, ∀ ℓ ∈ labs i,
            Real.exp (tau2_Z10 hd ε h * (rho i.val : ℝ)) * Dsup i ℓ ≤
              C_Z10 hd ε h * dpow (d - 1) (ℓ.m0 : ℝ) * Real.exp (tau1_Z10 hd ε * (ℓ.m0 : ℝ)) *
                (if (rho i.val : ℝ) ≤ D1_Z10 hd ε * (ℓ.m0 : ℝ) then 1
                 else Real.sqrt (C_Z2_D0 hd ε h + 1) * bZ4 (Fin.rev i)) ∧
            Real.exp (tau2_Z10 hd ε h * (rho i.val : ℝ)) * Dsup i ℓ ≤
              C_Z10 hd ε h * Real.sqrt (C_Z2_D0 hd ε h + 1) * bZ4 (Fin.rev i))) := by
  classical
  obtain ⟨hbb, _⟩ := ConcreteD.N.bb_backbone_proof x.P w hw
  have hvtx : SCB25.bareVtx x.P w = ConcreteD.bbOf x.P w := D6.vertex_eq x w hw
  have hbb' : SCLevels.IsBackbone x.P.GS (SCB25.bareVtx x.P w) x.t := hvtx ▸ hbb
  have hZ2_spec := (z2_explicit_at_D0 hd ε h 1).choose_spec
  change 0 ≤ C_Z2_D0 hd ε h ∧ _ at hZ2_spec
  obtain ⟨bstar, hbstar_nn, hbstar_sq, hbstar_all⟩ :=
    hZ2_spec.2 x.V x.P.GS x.P.GS_degree_le (SCB25.bareVtx x.P w) x.t hbb'
      (D8.geodesic x) (geodesic_isGeoMap x)
  have hC1 : 0 < C_Z2_D0 hd ε h + 1 := by linarith [hZ2_spec.1]
  let bZ4 : Fin x.t → ℝ := fun j => bstar (Fin.rev j).val / Real.sqrt (C_Z2_D0 hd ε h + 1)
  have hbZ4_paid : altNamed.Paid1 hd Q ε h p x w η a bZ4 := by
    refine paid1_of_zG_sq hd Q ε h p x w hw η a hC1 (fun j => hbstar_nn (Fin.rev j).val) ?_
    have hrev : (∑ j : Fin x.t, bstar (Fin.rev j).val ^ 2) ≤ ∑ i ∈ range (x.t + 1), bstar i ^ 2 := by
      have h1 : (∑ j : Fin x.t, bstar (Fin.rev j).val ^ 2) = ∑ i : Fin x.t, bstar i.val ^ 2 :=
        Equiv.sum_comp Fin.revPerm (fun i : Fin x.t => bstar i.val ^ 2)
      rw [h1, ← Fin.sum_univ_eq_sum_range (fun i => bstar i ^ 2) (x.t + 1), Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      linarith [sq_nonneg (bstar x.t)]
    have hzG_nn : 0 ≤ GeomG2.zG x.P.GS d (SCB25.bareVtx x.P w) x.t :=
      GeomG2.zG_nonneg x.P.GS hd x.P.GS_degree_le (SCB25.bareVtx x.P w) x.t
    calc ∑ j : Fin x.t, bstar (Fin.rev j).val ^ 2
        ≤ ∑ i ∈ range (x.t + 1), bstar i ^ 2 := hrev
      _ ≤ C_Z2_D0 hd ε h * GeomG2.zG x.P.GS d (SCB25.bareVtx x.P w) x.t := hbstar_sq
      _ ≤ (C_Z2_D0 hd ε h + 1) * GeomG2.zG x.P.GS d (SCB25.bareVtx x.P w) x.t :=
          mul_le_mul_of_nonneg_right (by linarith) hzG_nn
  refine ⟨bZ4, hbZ4_paid, ?_⟩
  intro Ostar hOs T0 Rlab rho hRinj hFi hHi hlen
  dsimp only
  have hMult : MultOK Ostar (fun _ => 2) := fun _ _ => ⟨Nat.le_succ 1, le_rfl⟩
  have hHi_pos : ∀ i ≤ x.t, ∀ q ∈ allPos (T0 i),
      ((q.length + 1 - 1 : ℕ) : ℕ∞) ≤ SC.Phi.Geo3.capHi x.P.GS (SCB25.bareVtx x.P w) ConcreteCA1.L.CmT i := by
    intro i hi q hq
    simp only [Nat.add_sub_cancel]
    exact (Nat.cast_le.mpr (hlen i hi q hq)).trans (hHi i hi)
  obtain ⟨hrow_z2, hcol_z2⟩ := hbstar_all Ostar (fun _ => 2) hOs hMult T0 Rlab rho hRinj hFi hHi_pos hlen
  have hb_eq : ∀ i : Fin x.t, Real.sqrt (C_Z2_D0 hd ε h + 1) * bZ4 (Fin.rev i) = bstar i.val := by
    intro i
    dsimp only [bZ4]
    rw [Fin.rev_rev, mul_div_cancel₀ _ (Real.sqrt_pos.mpr hC1).ne']
  set Wx : ℕ → ℝ := fun i =>
    z1W d (4 * (Lblk + bblk + 2)) (decRate hd ε) (T0 i) Ostar (fun _ => 2)
      (SCShort.IsWitness x.P.GS (SCB25.bareVtx x.P w) (D8.geodesic x)
        (L₀).block.deltaZ1 i (Rlab i)) []
  have hWx_nn : ∀ i, 0 ≤ Wx i := fun i => z1W_nonneg_env _ _ _ _ _ _ _ _
  have hexp_le : ∀ i : Fin x.t, Real.exp (aZ2 hd ε * (rho i.val : ℝ)) * Wx i.val ≤ bstar i.val := by
    intro i
    have h1 := hrow_z2 i.val i.isLt.le
    have h2 : Real.exp (aZ2 hd ε * (rho i.val : ℝ)) ≤ Real.exp (aZ2 hd ε * ((1 + rho i.val : ℕ) : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have ha0 := aZ2_pos hd ε
      push_cast; linarith
    exact (mul_le_mul_of_nonneg_right h2 (hWx_nn i.val)).trans h1
  refine ⟨fun i => by rw [hb_eq i]; exact hrow_z2 i.val i.isLt.le, hcol_z2, ?_⟩
  intro labs Dsup hData
  have hZ8_all : ∀ i : Fin x.t,
      z8Sum (cZ8 hd ε (CgZ4 hd ε)) (labs i) ShortLabel.m0 ShortLabel.gDist (Dsup i) ≤
        (CetaZ8 hd ε (CgZ4 hd ε) * Cz4All hd ε h) * Real.exp ((aZ2 hd ε / 4) * (rho i.val : ℝ)) *
          Wx i.val := fun i =>
    z8_slot_explicit hd ε h (CgZ4 hd ε) (4 * (Lblk + bblk + 2)) Lblk bblk (T0 i.val) (rho i.val)
      (hlen i.val i.isLt.le) Ostar (fun _ => 2) _ hMult (labs i) (Dsup i) (Cz4All hd ε h)
      (Cz4All_nonneg hd ε h)
      (fun ℓ hℓ => ⟨(hData i ℓ hℓ).1, (hData i ℓ hℓ).2.1⟩)
      (fun ℓ hℓ => ⟨(hData i ℓ hℓ).2.2.1, (hData i ℓ hℓ).2.2.2.1⟩)
  have hcol_fin : ∑ i : Fin x.t, Real.exp (aZ2 hd ε * (rho i.val : ℝ)) * Wx i.val ≤
      C_Z2_D0 hd ε h * (Ostar.card : ℝ) := by
    have h1 : ∑ i : Fin x.t, Real.exp (aZ2 hd ε * (rho i.val : ℝ)) * Wx i.val ≤
        ∑ i ∈ range (x.t + 1), Real.exp (aZ2 hd ε * ((1 + rho i : ℕ) : ℝ)) * Wx i := by
      rw [← Fin.sum_univ_eq_sum_range _ (x.t + 1), Fin.sum_univ_castSucc]
      have hterm : ∑ i : Fin x.t, Real.exp (aZ2 hd ε * (rho i.val : ℝ)) * Wx i.val ≤
          ∑ i : Fin x.t, Real.exp (aZ2 hd ε * ((1 + rho i.val : ℕ) : ℝ)) * Wx i.val :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by
          have ha0 := aZ2_pos hd ε; push_cast; linarith)) (hWx_nn i.val)
      have hlast : 0 ≤ Real.exp (aZ2 hd ε * ((1 + rho x.t : ℕ) : ℝ)) * Wx x.t :=
        mul_nonneg (Real.exp_pos _).le (hWx_nn x.t)
      simp only [Fin.val_castSucc, Fin.val_last]
      linarith
    exact h1.trans hcol_z2
  have hZ9 := (z9_inst_spec hd ε h).choose_spec.choose_spec.2.2
    (Finset.univ : Finset (Fin x.t)) (fun i => rho i.val) (fun i => Wx i.val)
    (fun i => bstar i.val) (Ostar.card : ℝ) (Nat.cast_nonneg _)
    (fun i _ => ⟨hWx_nn i.val, hexp_le i⟩) hcol_fin labs
    (fun _ => ShortLabel.m0) (fun _ => ShortLabel.gDist) Dsup
    (fun i _ ℓ hℓ => ⟨(hData i ℓ hℓ).2.2.1,
      shortLabel_m0_le_two_mul (hlen i.val i.isLt.le) ℓ (hData i ℓ hℓ).1,
      (hData i ℓ hℓ).2.2.2.2⟩)
    (fun i _ => hZ8_all i)
  have hZ10_spec := (z10_inst_spec hd ε h).choose_spec.choose_spec.2.2
  refine ⟨fun i => by rw [mul_assoc, hb_eq i]; exact hZ9.1 i (Finset.mem_univ i), hZ9.2, fun i ℓ hℓ => ?_⟩
  have hD_le_z8 : Dsup i ℓ ≤
      (CetaZ8 hd ε (CgZ4 hd ε) * Cz4All hd ε h) * Real.exp ((aZ2 hd ε / 4) * (rho i.val : ℝ)) *
        Wx i.val := by
    have h1 : Dsup i ℓ ≤ Real.exp (cZ8 hd ε (CgZ4 hd ε) * ((ℓ.m0 : ℝ) + (ℓ.gDist : ℝ))) * Dsup i ℓ :=
      le_mul_of_one_le_left (hData i ℓ hℓ).2.2.1 (Real.one_le_exp (mul_nonneg (cZ8_pos hd ε (CgZ4 hd ε)).le (by positivity)))
    have h2 : Real.exp (cZ8 hd ε (CgZ4 hd ε) * ((ℓ.m0 : ℝ) + (ℓ.gDist : ℝ))) * Dsup i ℓ ≤
        z8Sum (cZ8 hd ε (CgZ4 hd ε)) (labs i) ShortLabel.m0 ShortLabel.gDist (Dsup i) :=
      Finset.single_le_sum (f := fun ℓ' => Real.exp (cZ8 hd ε (CgZ4 hd ε) * ((ℓ'.m0 : ℝ) + (ℓ'.gDist : ℝ))) * Dsup i ℓ')
        (fun ℓ' hℓ' => mul_nonneg (Real.exp_pos _).le (hData i ℓ' hℓ').2.2.1) hℓ
    exact (h1.trans h2).trans (hZ8_all i)
  rw [hb_eq i]
  constructor
  · exact hZ10_spec.1 (rho i.val) ℓ.m0 (Dsup i ℓ) (Wx i.val) (bstar i.val)
      (hData i ℓ hℓ).2.2.1 (hWx_nn i.val) (hexp_le i) (hData i ℓ hℓ).2.2.2.2 hD_le_z8
  · rw [mul_assoc, hb_eq i]
    exact hZ10_spec.2 (rho i.val) (Dsup i ℓ) (Wx i.val) (bstar i.val)
      (hData i ℓ hℓ).2.2.1 (hWx_nn i.val) (hexp_le i) hD_le_z8

/-- Combine `bStat`, `bWall`, and `bZ4` into ONE unified `altNamed.Paid1` envelope (losing `√3`). -/
theorem bAll_three_paid1 (ht : 1 ≤ x.t) (w : Word d x.t) (hw : (x.P.bareRun w).isSome)
    (η : D6.Sample L₀ p x) (a : D7.Cover L₀ p x) {bZ4 : Fin x.t → ℝ}
    (hbZ4 : altNamed.Paid1 hd Q ε h p x w η a bZ4) :
    ∃ bAll : Fin x.t → ℝ, altNamed.Paid1 hd Q ε h p x w η a bAll ∧
      (∀ j, bStat hd Q ε h p x w η j ≤ Real.sqrt 3 * bAll j) ∧
      (∀ j, bWall x w j ≤ Real.sqrt 3 * bAll j) ∧
      (∀ j, bZ4 j ≤ Real.sqrt 3 * bAll j) := by
  let bs : Fin 3 → Fin x.t → ℝ
    | ⟨0, _⟩ => bStat hd Q ε h p x w η
    | ⟨1, _⟩ => bWall x w
    | ⟨2, _⟩ => bZ4
  have hbs : ∀ r : Fin 3, altNamed.Paid1 hd Q ε h p x w η a (bs r) := by
    intro r
    fin_cases r
    · exact bStat_paid1 hd Q ε h p x ht w hw η a
    · exact bWall_paid1 hd Q ε h p x w hw η a
    · exact hbZ4
  obtain ⟨bAll, hbAll, hle⟩ := paid1_combine_fin hd Q ε h p x w η a (k := 3) (by omega) bs hbs
  refine ⟨bAll, hbAll, ?_, ?_, ?_⟩
  · simpa using hle ⟨0, by omega⟩
  · simpa using hle ⟨1, by omega⟩
  · simpa using hle ⟨2, by omega⟩

end ConcreteZ4Envelope

end CritFPTAS.CA1V2J.P16.altAgyR2
end
