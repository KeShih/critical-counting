import CritFPTAS.CA1V2_P16_alt_agyR2_Z4Env
import CritFPTAS.CA1V2_P16_alt_agy_W2ReqComp

/-!
# CA-1 v2, P16 (`altAgyR2`). Exact `.z4` Emission-Graph Kernel (`z4EdgeW`) and `SiteFineCore` `hdom`

Eliminates the `halfSet` coupling from `(Z8)` by summing `D8.massAt y lab * dpow ((1 - epsZ8) * |y|)`
directly over all regular roots `y ∈ D8.roots`:

1. **Root-sum lemma (`sum_regRoots_z1W_mul_dpow_le`)**:
   Since `epsZ8 ≤ decRate`, every prefix `y <+: w'` satisfies
   `d^{-(1 - dec) (|w'| - |y|)} * d^{-(1 - epsZ8) |y|} ≤ d^{-(1 - dec) |w'|}`,
   and `w'` has at most `R + 1` prefixes in `regRootsT0`, yielding
   `∑ y ∈ regRootsT0, z1W y * dpow ((1 - epsZ8) * |y|) ≤ (R + 1) * z1W []`
   with ZERO `halfSet` / `(Z3)` dependence!
2. **Label-to-slot coupling kernel (`edgeMass`, `z8_edgeMass_le`)**:
   - `edgeMass x a lab ℓ := ∑ y ∈ D8.roots L₀ x a, D8.massAt L₀ x a y lab * dpow ((1 - epsZ8) * unionLen (y :: ℓ.routes))`
   - Satisfies exact `(Z8)` for EVERY single emitted label `lab`:
     `z8Sum (cZ8 (CgZ4)) labs m0 gDist (edgeMass x a lab) ≤ CetaZ8 (CgZ4) * exp (etaZ8 * R) * D8.massAt L₀ x a [] lab`.
   - Dominates `‖altAgy.unitChange‖` unconditionally across ALL 5 channels (discharging trivial slots
     via `unitChange_empty_eq_zero` and nontrivial slots via `slot_geom` + `unitChange_all_z4_bounds`).
3. **Exact `hdom` for `W2ReqComp` / `SiteGas.SiteFineCore` (`z4EdgeW`, `z4PartW`, `rawExact_dom_validChoices`)**:
   Proves that for EVERY `r : W2.PlacedReq hd Q ε h p x w`, `δ ≥ 0`, `η.1 ∈ indepSets`,
   `v ∈ InterpLog.tube (L₀).K.rv`, and ANY `θ : Fin x.t → Fin m`:
   `‖rawExact r.1.1.2‖ * exp (δ * |footprint' r.1.1.2|) ≤ ∑ f ∈ validChoices η r, ∏ i, nodeWeight z4PartW z4EdgeW (mkNode r f i)`
   with `z4PartW` and `z4EdgeW` completely independent of `θ`!
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.altAgyR2

open Finset AH ReadoutAsm CA2 SC.Phi SC.Proj SCShort D8 P8 P16 altAgy altNamed
open Probe2Layout Probe2Layout.PTree

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

/-! ## 1. Ancestor-prefix root-sum lemma and `edgeMass` `(Z8)` bound -/

section EdgeMass

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "s₀" => (D0.small hd ε)
local notation "Lblk" => (D0.len d (D0.small hd ε))
local notation "bblk" => (ConcreteCA1.L.bblkT d (D0.small hd ε))

include hd in
/-- Exact ancestor-prefix root-sum bound: for `0 ≤ eps ≤ lam`, summing
`z1W d Blast lam T0 Ostar mult isWit y * dpow (d - 1) ((1 - eps) * y.length)` over ALL
`y ∈ regRootsT0 L b T0` is bounded by `(R + 1) * z1W d Blast lam T0 Ostar mult isWit []`. -/
lemma sum_regRoots_z1W_mul_dpow_le {Blast L b : ℕ} {lam eps : ℝ} (hle : eps ≤ lam)
    (T0 : PTree (d - 1)) (R : ℕ) (hR : ∀ u ∈ allPos T0, u.length ≤ R)
    (Ostar : Finset ℕ) (mult : ℕ → ℕ) (isWit : Pos (d - 1) → ℕ → Prop) :
    ∑ y ∈ regRootsT0 L b T0,
      z1W d Blast lam T0 Ostar mult isWit y * dpow (d - 1) ((1 - eps) * (y.length : ℝ)) ≤
      ((R : ℝ) + 1) * z1W d Blast lam T0 Ostar mult isWit [] := by
  classical
  have hcastR : ((d - 1 + 1 : ℕ) : ℝ) = (d : ℝ) := by exact_mod_cast (show d - 1 + 1 = d by omega)
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  have hd0 : (0 : ℝ) < (d : ℝ) := lt_of_lt_of_le zero_lt_one hd1
  set C0 : ℝ := (d : ℝ) ^ (3 * Blast + 3)
  have hC0 : 0 ≤ C0 := by positivity
  have hsub_nil : subPos T0 [] = allPos T0 := by
    ext u; simp [subPos]
  have hrew : ∑ y ∈ regRootsT0 L b T0,
      z1W d Blast lam T0 Ostar mult isWit y * dpow (d - 1) ((1 - eps) * (y.length : ℝ)) =
      C0 * ∑ w' ∈ allPos T0, ∑ o ∈ Ostar,
        if isWit w' o then
          (mult o : ℝ) * ∑ y ∈ (regRootsT0 L b T0).filter (fun y => y <+: w'),
            (d : ℝ) ^ (-(1 - lam) * ((w'.length - y.length : ℕ) : ℝ)) *
              dpow (d - 1) ((1 - eps) * (y.length : ℝ))
        else 0 := by
    have hlhs : ∀ y ∈ regRootsT0 L b T0,
        z1W d Blast lam T0 Ostar mult isWit y * dpow (d - 1) ((1 - eps) * (y.length : ℝ)) =
        C0 * ∑ w' ∈ allPos T0, ∑ o ∈ Ostar,
          if y <+: w' then
            (if isWit w' o then
              (mult o : ℝ) * ((d : ℝ) ^ (-(1 - lam) * ((w'.length - y.length : ℕ) : ℝ)) *
                dpow (d - 1) ((1 - eps) * (y.length : ℝ)))
            else 0)
          else 0 := by
      intro y _
      unfold z1W subPos
      rw [mul_assoc, Finset.sum_mul, Finset.sum_filter]
      congr 1
      refine Finset.sum_congr rfl fun w' _ => ?_
      split_ifs with hpre
      · rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun o _ => ?_
        split_ifs
        · ring
        · simp
      · simp
    rw [Finset.sum_congr rfl hlhs, ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun w' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun o _ => ?_
    by_cases hw : isWit w' o
    · simp only [hw, ↓reduceIte, Finset.mul_sum, Finset.sum_filter]
      exact Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
    · simp [hw]
  rw [hrew]
  have hrhs : ((R : ℝ) + 1) * z1W d Blast lam T0 Ostar mult isWit [] =
      C0 * ∑ w' ∈ allPos T0, ∑ o ∈ Ostar,
        if isWit w' o then
          (mult o : ℝ) * (((R : ℝ) + 1) * (d : ℝ) ^ (-(1 - lam) * (w'.length : ℝ)))
        else 0 := by
    unfold z1W
    rw [hsub_nil, mul_left_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun w' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun o _ => ?_
    simp only [List.length_nil, Nat.sub_zero]
    split_ifs <;> ring
  rw [hrhs]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w' hw' => Finset.sum_le_sum fun o _ => ?_) hC0
  split_ifs with hw
  · refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hcard_le : ((regRootsT0 L b T0).filter (fun y => y <+: w')).card ≤ R + 1 := by
      have hinj : Set.InjOn List.length
          (((regRootsT0 L b T0).filter (fun y => y <+: w')) : Set (Pos (d - 1))) := by
        intro y₁ hy₁ y₂ hy₂ hlen
        have h1 := List.prefix_iff_eq_take.mp (Finset.mem_filter.mp hy₁).2
        have h2 := List.prefix_iff_eq_take.mp (Finset.mem_filter.mp hy₂).2
        rw [h1, h2, hlen]
      have hsub : ((regRootsT0 L b T0).filter (fun y => y <+: w')).image List.length ⊆
          Finset.range (w'.length + 1) := by
        intro k hk
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hk
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hy).2.length_le)
      calc ((regRootsT0 L b T0).filter (fun y => y <+: w')).card
          = (((regRootsT0 L b T0).filter (fun y => y <+: w')).image List.length).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range (w'.length + 1)).card := Finset.card_le_card hsub
        _ = w'.length + 1 := Finset.card_range _
        _ ≤ R + 1 := Nat.add_le_add_right (hR w' hw') 1
    have hterm : ∀ y ∈ (regRootsT0 L b T0).filter (fun y => y <+: w'),
        (d : ℝ) ^ (-(1 - lam) * ((w'.length - y.length : ℕ) : ℝ)) *
          dpow (d - 1) ((1 - eps) * (y.length : ℝ)) ≤
        (d : ℝ) ^ (-(1 - lam) * (w'.length : ℝ)) := by
      intro y hy
      have hpre := (Finset.mem_filter.mp hy).2
      unfold dpow; rw [hcastR, ← Real.rpow_add hd0]
      apply Real.rpow_le_rpow_of_exponent_le hd1
      have hle_len : y.length ≤ w'.length := hpre.length_le
      have hsub_cast : ((w'.length - y.length : ℕ) : ℝ) = (w'.length : ℝ) - (y.length : ℝ) :=
        Nat.cast_sub hle_len
      rw [hsub_cast]
      nlinarith [Nat.cast_nonneg (α := ℝ) y.length]
    calc ∑ y ∈ (regRootsT0 L b T0).filter (fun y => y <+: w'),
          (d : ℝ) ^ (-(1 - lam) * ((w'.length - y.length : ℕ) : ℝ)) *
            dpow (d - 1) ((1 - eps) * (y.length : ℝ))
        ≤ ∑ _y ∈ (regRootsT0 L b T0).filter (fun y => y <+: w'),
            (d : ℝ) ^ (-(1 - lam) * (w'.length : ℝ)) := Finset.sum_le_sum hterm
      _ = (((regRootsT0 L b T0).filter (fun y => y <+: w')).card : ℝ) *
            (d : ℝ) ^ (-(1 - lam) * (w'.length : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((R : ℝ) + 1) * (d : ℝ) ^ (-(1 - lam) * (w'.length : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (Real.rpow_nonneg hd0.le _)
  · exact le_rfl

/-- Concrete `D8.massAt` ancestor-prefix root sum:
`∑ y ∈ D8.roots L₀ x a, D8.massAt L₀ x a y lab * dpow ((1 - epsZ8) * |y|) ≤ (R + 1) * D8.massAt L₀ x a [] lab`. -/
lemma sum_roots_massAt_mul_dpow_le (a : D8.Request x) (lab : D8.Label x) {R : ℕ}
    (hR : ∀ u ∈ allPos (D8.T0D (D8.tree x a)), u.length ≤ R) :
    ∑ y ∈ D8.roots L₀ x a,
      D8.massAt L₀ x a y lab * dpow (d - 1) ((1 - epsZ8 hd ε) * (y.length : ℝ)) ≤
      ((R : ℝ) + 1) * D8.massAt L₀ x a [] lab := by
  unfold D8.massAt
  split_ifs with hex
  · simp
  · exact sum_regRoots_z1W_mul_dpow_le hd (epsZ8_le_decRate hd ε h) (D8.T0D (D8.tree x a)) R hR _ _ _

/-- Label-to-slot coupling weight `edgeMass x a lab ℓ`:
linear in each emitted label `lab`, independent of `D`, `B`, `v`, `θ`! -/
def edgeMass (a : D8.Request x) (lab : D8.Label x) (ℓ : ShortLabel (d - 1)) : ℝ :=
  ∑ y ∈ D8.roots L₀ x a,
    D8.massAt L₀ x a y lab *
      dpow (d - 1) ((1 - epsZ8 hd ε) * (unionLen (y :: ℓ.routes) : ℝ))

lemma edgeMass_nonneg (a : D8.Request x) (lab : D8.Label x) (ℓ : ShortLabel (d - 1)) :
    0 ≤ edgeMass hd Q ε h x a lab ℓ := by
  unfold edgeMass
  refine Finset.sum_nonneg fun y _ => mul_nonneg ?_ (SC.Proj.dpow_nonneg _ _)
  unfold D8.massAt; split_ifs
  · exact le_rfl
  · unfold z1W; refine mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)

private lemma unionLen_singleton_em {n : ℕ} (z : Pos n) : unionLen [z] = z.length := by
  unfold unionLen routeE
  simp only [List.foldr_cons, List.foldr_nil, Finset.union_empty]
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb hab
  simp only [Finset.mem_coe, Finset.mem_range] at ha hb
  have hlen := congrArg List.length hab
  simp only [List.length_take, Nat.min_eq_left (by omega : a + 1 ≤ z.length),
    Nat.min_eq_left (by omega : b + 1 ≤ z.length)] at hlen
  omega

private lemma sum_union_le_em {α : Type*} [DecidableEq α] {s t : Finset α}
    {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hi : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg fun x _ => hf x
  linarith

private lemma pow6_le_exp_em {α : ℝ} (hα : 0 < α) (R : ℕ) :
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

/-- **Exact `(Z8)` for `edgeMass` at ANY single emitted label `lab`** (zero `halfSet` required!):
`z8Sum (cZ8 Cg) labs m0 gDist (edgeMass x a lab) ≤ CetaZ8 Cg * exp (etaZ8 * R) * D8.massAt L₀ x a [] lab`. -/
theorem z8_edgeMass_le (Cg : ℕ) (a : D8.Request x) (lab : D8.Label x) {R : ℕ}
    (hR : ∀ u ∈ allPos (D8.T0D (D8.tree x a)), u.length ≤ R)
    (labs : Finset (ShortLabel (d - 1)))
    (hLabs : ∀ ℓ ∈ labs, (∀ z ∈ ℓ.routes, z ∈ allPos (D8.T0D (D8.tree x a))) ∧ ℓ.gDist ≤ Cg * (1 + R)) :
    z8Sum (cZ8 hd ε Cg) labs ShortLabel.m0 ShortLabel.gDist (edgeMass hd Q ε h x a lab) ≤
      CetaZ8 hd ε Cg * Real.exp (etaZ8 hd ε * (R : ℝ)) * D8.massAt L₀ x a [] lab := by
  classical
  have hcast : d - 1 + 1 = d := by omega
  have hcastR : ((d - 1 + 1 : ℕ) : ℝ) = (d : ℝ) := by exact_mod_cast hcast
  have hn : 2 ≤ d - 1 + 1 := by omega
  have hL1 : 1 ≤ Lblk := le_trans (by decide : 1 ≤ 8) (le_max_left 8 _)
  have hd_gt1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (show 1 < d by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := lt_trans zero_lt_one hd_gt1
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := hd_gt1.le
  have hlog_pos : 0 < Real.log (d : ℝ) := Real.log_pos hd_gt1
  set T0 := D8.T0D (D8.tree x a)
  set η := etaZ8 hd ε
  set eps := epsZ8 hd ε
  set c := cZ8 hd ε Cg
  set Cη := CetaZ8 hd ε Cg
  have hη : 0 < η := etaZ8_pos hd ε
  have hε_pos : 0 < eps := epsZ8_pos hd ε h
  have hlam1 : decRate hd ε < 1 := by
    have hb := beta_le_tiny_log hd ε h
    unfold decRate; rw [div_lt_one (by positivity)]; linarith
  have hε_lt1 : eps < 1 := lt_of_le_of_lt (epsZ8_le_decRate hd ε h) hlam1
  have hc_pos : 0 < c := cZ8_pos hd ε Cg
  set P : Finset (Pos (d - 1)) := allPos T0
  set G : Finset ℕ := Finset.range (Cg * (1 + R) + 1)
  have hInner : ∀ y ∈ D8.roots L₀ x a,
      ∑ ℓ ∈ labs, dpow (d - 1) ((1 - eps) * (unionLen (y :: ℓ.routes) : ℝ)) ≤
        4 * ((Cg : ℝ) + 2) * ((R : ℝ) + 1) ^ 5 * (d : ℝ) ^ (2 * eps * (R : ℝ)) *
          dpow (d - 1) ((1 - eps) * (y.length : ℝ)) := by
    intro y hy
    have hyR : y.length ≤ R := hR y (regRootsT0_subset_allPos hL1 T0 hy)
    let f : ShortLabel (d - 1) → ℝ := fun ℓ =>
      dpow (d - 1) ((1 - eps) * (unionLen (y :: ℓ.routes) : ℝ))
    have hf_nn : ∀ ℓ, 0 ≤ f ℓ := fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
    let U1 : Finset (ShortLabel (d - 1)) := P.image (fun z => ShortLabel.unswitched z none)
    let U2 : Finset (ShortLabel (d - 1)) := (P ×ˢ P).image (fun q => ShortLabel.unswitched q.1 (some q.2))
    let U3 : Finset (ShortLabel (d - 1)) := (G ×ˢ P).image (fun q => ShortLabel.switchDiff q.2 none q.1)
    let U4 : Finset (ShortLabel (d - 1)) :=
      (G ×ˢ (P ×ˢ P)).image (fun q => ShortLabel.switchDiff q.2.1 (some q.2.2) q.1)
    let U5 : Finset (ShortLabel (d - 1)) := G.image ShortLabel.stoppedLink
    let U6 : Finset (ShortLabel (d - 1)) := {ShortLabel.forecast}
    have hsub : labs ⊆ U1 ∪ U2 ∪ U3 ∪ U4 ∪ U5 ∪ U6 := by
      intro ℓ hℓ
      obtain ⟨hroutes, hg⟩ := hLabs ℓ hℓ
      rcases ℓ with ⟨z, _ | q⟩ | ⟨z, _ | q, g⟩ | g | _
      · have hz : z ∈ P := hroutes z (by simp [ShortLabel.routes])
        simp only [Finset.mem_union]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Finset.mem_image.mpr ⟨z, hz, rfl⟩)))))
      · have hz : z ∈ P := hroutes z (by simp [ShortLabel.routes])
        have hq : q ∈ P := hroutes q (by simp [ShortLabel.routes])
        simp only [Finset.mem_union]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
          (Finset.mem_image.mpr ⟨(z, q), Finset.mem_product.mpr ⟨hz, hq⟩, rfl⟩)))))
      · have hz : z ∈ P := hroutes z (by simp [ShortLabel.routes])
        have hgG : g ∈ G := Finset.mem_range.mpr (by simp only [ShortLabel.gDist] at hg; omega)
        simp only [Finset.mem_union]
        exact Or.inl (Or.inl (Or.inl (Or.inr
          (Finset.mem_image.mpr ⟨(g, z), Finset.mem_product.mpr ⟨hgG, hz⟩, rfl⟩))))
      · have hz : z ∈ P := hroutes z (by simp [ShortLabel.routes])
        have hq : q ∈ P := hroutes q (by simp [ShortLabel.routes])
        have hgG : g ∈ G := Finset.mem_range.mpr (by simp only [ShortLabel.gDist] at hg; omega)
        simp only [Finset.mem_union]
        exact Or.inl (Or.inl (Or.inr
          (Finset.mem_image.mpr ⟨(g, (z, q)),
            Finset.mem_product.mpr ⟨hgG, Finset.mem_product.mpr ⟨hz, hq⟩⟩, rfl⟩)))
      · have hgG : g ∈ G := Finset.mem_range.mpr (by simp only [ShortLabel.gDist] at hg; omega)
        simp only [Finset.mem_union]
        exact Or.inl (Or.inr (Finset.mem_image.mpr ⟨g, hgG, rfl⟩))
      · simp only [Finset.mem_union, U6, Finset.mem_singleton]; exact Or.inr trivial
    set E1 : ℝ := ∑ z ∈ P, dpow (d - 1) ((1 - eps) * (unionLen [y, z] : ℝ))
    set E2 : ℝ := ∑ z ∈ P, ∑ q ∈ P, dpow (d - 1) ((1 - eps) * (unionLen [y, z, q] : ℝ))
    set Ey : ℝ := dpow (d - 1) ((1 - eps) * (y.length : ℝ))
    have hU1 : ∑ ℓ ∈ U1, f ℓ = E1 := by rw [Finset.sum_image (by intro a _ b _ h'; cases h'; rfl)]; rfl
    have hU2 : ∑ ℓ ∈ U2, f ℓ = E2 := by
      rw [Finset.sum_image (by rintro ⟨a1, a2⟩ _ ⟨b1, b2⟩ _ h'; cases h'; rfl), Finset.sum_product]; rfl
    have hU3 : ∑ ℓ ∈ U3, f ℓ = (G.card : ℝ) * E1 := by
      rw [Finset.sum_image (by rintro ⟨g1, z1⟩ _ ⟨g2, z2⟩ _ h'; cases h'; rfl), Finset.sum_product]
      simp [f, ShortLabel.routes, E1, Finset.sum_const, nsmul_eq_mul]
    have hU4 : ∑ ℓ ∈ U4, f ℓ = (G.card : ℝ) * E2 := by
      rw [Finset.sum_image (by rintro ⟨g1, z1, q1⟩ _ ⟨g2, z2, q2⟩ _ h'; cases h'; rfl),
        Finset.sum_product]
      simp only [Finset.sum_product, f, ShortLabel.routes]; rw [Finset.sum_const, nsmul_eq_mul]
    have hU5 : ∑ ℓ ∈ U5, f ℓ = (G.card : ℝ) * Ey := by
      rw [Finset.sum_image (by intro g1 _ g2 _ h'; cases h'; rfl)]
      simp [f, ShortLabel.routes, unionLen_singleton_em, Ey, Finset.sum_const, nsmul_eq_mul]
    have hU6 : ∑ ℓ ∈ U6, f ℓ = Ey := by
      simp [U6, f, ShortLabel.routes, unionLen_singleton_em, Ey]
    have hsum_le : ∑ ℓ ∈ labs, f ℓ ≤ (1 + (G.card : ℝ)) * (E1 + E2 + Ey) := by
      have hs0 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ => hf_nn z
      have hs1 := sum_union_le_em (s := U1 ∪ U2 ∪ U3 ∪ U4 ∪ U5) (t := U6) hf_nn
      have hs2 := sum_union_le_em (s := U1 ∪ U2 ∪ U3 ∪ U4) (t := U5) hf_nn
      have hs3 := sum_union_le_em (s := U1 ∪ U2 ∪ U3) (t := U4) hf_nn
      have hs4 := sum_union_le_em (s := U1 ∪ U2) (t := U3) hf_nn
      have hs5 := sum_union_le_em (s := U1) (t := U2) hf_nn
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
      exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul hr24 hB_le (by positivity) (by positivity)) hEy_nn)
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
  have hmass_nn : ∀ y, 0 ≤ D8.massAt L₀ x a y lab := fun y => by
    unfold D8.massAt; split_ifs
    · exact le_rfl
    · unfold z1W; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
  have hH_sum : ∑ y ∈ D8.roots L₀ x a,
      D8.massAt L₀ x a y lab * dpow (d - 1) ((1 - eps) * (y.length : ℝ)) ≤
      2 * ((R : ℝ) + 1) * D8.massAt L₀ x a [] lab := by
    have h1 := sum_roots_massAt_mul_dpow_le hd Q ε h x a lab hR
    have hm0 := hmass_nn []
    nlinarith [Nat.cast_nonneg (α := ℝ) R]
  have hSwap : ∑ ℓ ∈ labs, edgeMass hd Q ε h x a lab ℓ ≤
      4 * ((Cg : ℝ) + 2) * ((R : ℝ) + 1) ^ 5 * (d : ℝ) ^ (2 * eps * (R : ℝ)) *
        (2 * ((R : ℝ) + 1) * D8.massAt L₀ x a [] lab) := by
    unfold edgeMass
    rw [Finset.sum_comm]
    calc ∑ y ∈ D8.roots L₀ x a, ∑ ℓ ∈ labs,
          D8.massAt L₀ x a y lab * dpow (d - 1) ((1 - eps) * (unionLen (y :: ℓ.routes) : ℝ))
        = ∑ y ∈ D8.roots L₀ x a, D8.massAt L₀ x a y lab *
            ∑ ℓ ∈ labs, dpow (d - 1) ((1 - eps) * (unionLen (y :: ℓ.routes) : ℝ)) :=
          Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ y ∈ D8.roots L₀ x a, D8.massAt L₀ x a y lab *
            (4 * ((Cg : ℝ) + 2) * ((R : ℝ) + 1) ^ 5 * (d : ℝ) ^ (2 * eps * (R : ℝ)) *
              dpow (d - 1) ((1 - eps) * (y.length : ℝ))) :=
          Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (hInner y hy) (hmass_nn y)
      _ = 4 * ((Cg : ℝ) + 2) * ((R : ℝ) + 1) ^ 5 * (d : ℝ) ^ (2 * eps * (R : ℝ)) *
            ∑ y ∈ D8.roots L₀ x a, D8.massAt L₀ x a y lab *
              dpow (d - 1) ((1 - eps) * (y.length : ℝ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hH_sum (by positivity)
  have hZ8_pre : z8Sum c labs ShortLabel.m0 ShortLabel.gDist (edgeMass hd Q ε h x a lab) ≤
      Real.exp (c * (Cg : ℝ)) * Real.exp ((η / 3) * (R : ℝ)) *
        ∑ ℓ ∈ labs, edgeMass hd Q ε h x a lab ℓ := by
    unfold z8Sum; rw [Finset.mul_sum]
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
    exact mul_le_mul_of_nonneg_right hexp (edgeMass_nonneg hd Q ε h x a lab ℓ)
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
  have hpow6 := pow6_le_exp_em (show 0 < η / 3 by positivity) R
  have hexp3 : Real.exp ((η / 3) * (R : ℝ)) * Real.exp ((η / 3) * (R : ℝ)) *
      Real.exp ((η / 3) * (R : ℝ)) = Real.exp (η * (R : ℝ)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc z8Sum c labs ShortLabel.m0 ShortLabel.gDist (edgeMass hd Q ε h x a lab)
      ≤ Real.exp (c * (Cg : ℝ)) * Real.exp ((η / 3) * (R : ℝ)) *
          (4 * ((Cg : ℝ) + 2) * ((R : ℝ) + 1) ^ 5 * (d : ℝ) ^ (2 * eps * (R : ℝ)) *
            (2 * ((R : ℝ) + 1) * D8.massAt L₀ x a [] lab)) :=
        hZ8_pre.trans (mul_le_mul_of_nonneg_left hSwap (by positivity))
    _ = (8 * ((Cg : ℝ) + 2) * Real.exp (c * (Cg : ℝ))) *
          (((R : ℝ) + 1) ^ 6 * (d : ℝ) ^ (2 * eps * (R : ℝ))) *
          Real.exp ((η / 3) * (R : ℝ)) * D8.massAt L₀ x a [] lab := by ring
    _ ≤ (8 * ((Cg : ℝ) + 2) * Real.exp (c * (Cg : ℝ))) *
          (((720 * Real.exp (η / 3) / (η / 3) ^ 6) * Real.exp ((η / 3) * (R : ℝ))) *
            Real.exp ((η / 3) * (R : ℝ))) *
          Real.exp ((η / 3) * (R : ℝ)) * D8.massAt L₀ x a [] lab :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (mul_le_mul hpow6 hd_rpow (by positivity) (by positivity))
              (by positivity))
            (by positivity))
          (hmass_nn [])
    _ = Cη * (Real.exp ((η / 3) * (R : ℝ)) * Real.exp ((η / 3) * (R : ℝ)) *
          Real.exp ((η / 3) * (R : ℝ))) * D8.massAt L₀ x a [] lab := by dsimp [Cη, CetaZ8]; ring
    _ = Cη * Real.exp (η * (R : ℝ)) * D8.massAt L₀ x a [] lab := by rw [hexp3]

end EdgeMass

/-! ## 2. Unconditional `unitChange` domination by `edgeMass` and `z4EdgeW` -/

section ConcreteEdgeDom

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "Lblk" => (D0.len d (D0.small hd ε))
local notation "bblk" => (ConcreteCA1.L.bblkT d (D0.small hd ε))

/-- Canonical emission labels delivered by a single `W2.CanonPart`. -/
def canonDeliveries (w : Word d x.t) (u : W2.CanonPart d x.t) : D8.Labels x :=
  ((emissions x u.core).map (D5.emEnc x w)).toFinset.image (D8.decodeLabel x)

lemma canonDeliveries_canonPart (w : Word d x.t) (I : Part d x.t) :
    canonDeliveries x w (W2.canonPart L₀ p I) =
      (P7.emitsAt x w I).image (D8.decodeLabel x) := by
  unfold canonDeliveries P7.emitsAt emissions
  rfl

lemma deliveries_subset_biUnion_canon (w : Word d x.t) (c : List (Part d x.t)) :
    P7.deliveries x w c ⊆
      (Finset.univ : Finset (Fin c.length)).biUnion fun j =>
        canonDeliveries x w (W2.canonPart L₀ p (c.get j)) := by
  intro lab hlab
  obtain ⟨code, hcode, rfl⟩ := Finset.mem_image.mp hlab
  obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hcode
  refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ?_⟩
  rw [canonDeliveries_canonPart]
  exact Finset.mem_image_of_mem _ hj

/-- Exact reader-emitter `.z4` edge weight `z4EdgeW e tgt` for `W2ReqComp` / `SiteGas.SiteFineCore`.
Completely independent of `D`, `B`, `v`, and `θ`! -/
def z4EdgeW (w : Word d x.t) (e : P7.Entry d) (tgt : W2.CanonPart d x.t) : ℝ :=
  let a := P7.ask x w hd e
  match reqShortLabel hd Q ε h p x a with
  | none => 0
  | some ℓ =>
    2 * ((d : ℝ) - 1) * Cz4All hd ε h *
      ∑ lab ∈ canonDeliveries x w tgt, edgeMass hd Q ε h x a lab ℓ

lemma z4EdgeW_nonneg (w : Word d x.t) (e : P7.Entry d) (tgt : W2.CanonPart d x.t) :
    0 ≤ z4EdgeW hd Q ε h p x w e tgt := by
  unfold z4EdgeW; dsimp only
  cases reqShortLabel hd Q ε h p x (P7.ask x w hd e) with
  | none => exact le_rfl
  | some ℓ =>
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (Cz4All_nonneg hd ε h))
      (Finset.sum_nonneg fun lab _ => edgeMass_nonneg hd Q ε h x _ lab ℓ)

/-- **Unconditional single-mask `.z4` domination by `edgeMass`** (discharges BOTH trivial slots via
`unitChange_empty_eq_zero` AND nontrivial slots via `P7.altAgy.slot_geom` + `unitChange_all_z4_bounds`!). -/
theorem unitChange_le_edgeMass_uncond (ht : 1 ≤ x.t) (w : Word d x.t)
    (hw : (x.P.bareRun w).isSome) (η : D6.Sample L₀ p x)
    (hη : η.1 ∈ indepSets x.P.G x.P.S) (a : D8.Request x) (hap : a.path = w)
    (D : D8.Labels x) (B : D8.Mask d) (hB : B ⊆ D8.roots L₀ x a)
    (hprob : D8.stoppedProb L₀ x a D B ≠ 0)
    (hsp : P8.Sparse L₀ x a (D8.stopped L₀ x a B))
    {v : ℂ} (hv : v ∈ dom L₀) :
    ‖altAgy.unitChange L₀ p x η a B v‖ ≤
      match reqShortLabel hd Q ε h p x a with
      | none => 0
      | some ℓ => 2 * Cz4All hd ε h * ∑ lab ∈ D, edgeMass hd Q ε h x a lab ℓ := by
  have hRHS_nn : 0 ≤ match reqShortLabel hd Q ε h p x a with
      | none => 0
      | some ℓ => 2 * Cz4All hd ε h * ∑ lab ∈ D, edgeMass hd Q ε h x a lab ℓ := by
    cases reqShortLabel hd Q ε h p x a with
    | none => exact le_rfl
    | some ℓ =>
      exact mul_nonneg (mul_nonneg (by norm_num) (Cz4All_nonneg hd ε h))
        (Finset.sum_nonneg fun lab _ => edgeMass_nonneg hd Q ε h x a lab ℓ)
  have htriv_case : (D8.tree x a).c.S = ∅ →
      ‖altAgy.unitChange L₀ p x η a B v‖ ≤
        match reqShortLabel hd Q ε h p x a with
        | none => 0
        | some ℓ => 2 * Cz4All hd ε h * ∑ lab ∈ D, edgeMass hd Q ε h x a lab ℓ := by
    intro hS
    have hleaf : D8.T0D (D8.tree x a) = PTree.leaf := by
      unfold D8.T0D CompT11.layT; simp [CompT11.treeOf, hS]
    have hroots : D8.roots L₀ x a = ∅ := by
      unfold D8.roots; rw [hleaf]
      ext y; simp only [Finset.notMem_empty, iff_false]
      intro hy
      have hL1 : 1 ≤ Lblk := le_trans (by decide : 1 ≤ 8) (le_max_left 8 _)
      obtain ⟨sy, hsy, hmn⟩ := (regRootsT0_sub hL1 hy).2
      cases y with
      | nil => cases hsy; simp [PTree.mn] at hmn
      | cons _ _ => simp [PTree.sub] at hsy
    have hB_empty : B = ∅ := Finset.subset_empty.mp (hroots ▸ hB)
    rw [hB_empty, unitChange_empty_eq_zero hd Q ε h p x η a v, norm_zero]
    exact hRHS_nn
  have hS_triv : a.inc.1.rho = 0 ∨ D6.physical x a.path a.idx = none ∨
      (∃ j s, D6.physical x a.path a.idx = some (j, s) ∧
        (D4.slotRoot x a.path j s = none ∨ D6.weight x a.path a.idx (some (j, s)) = 1)) →
      (D8.tree x a).c.S = ∅ := by
    intro htriv
    have hDc : (D8.tree x a).c =
        D8.cutC x.P (SCLevels.truncCut (D6.cut x a.path a.idx (D6.physical x a.path a.idx)) a.inc.1.rho) := rfl
    rw [hDc]
    apply P7.altAgy.cutC_S_empty x hd
    rcases htriv with h0 | hnone | ⟨j, s, hphys, htr⟩
    · rw [h0]; ext γ; simp [SCLevels.truncCut]
    · rw [hnone]; ext γ; simp [D6.cut, D6.pin, SCLevels.truncCut]
    · rw [hphys]
      have hw1 : D6.weight x a.path a.idx (some (j, s)) = 1 := by
        rcases htr with hr | hw1
        · simp [D6.weight, hr]
        · exact hw1
      ext γ; simp [D6.cut, hw1, D6.pin, SCLevels.truncCut]
  by_cases hn : a.inc.1.rho = 0
  · exact htriv_case (hS_triv (Or.inl hn))
  cases hphys : D6.physical x a.path a.idx with
  | none => exact htriv_case (hS_triv (Or.inr (Or.inl hphys)))
  | some js =>
    rcases js with ⟨j, s⟩
    cases hroot : D4.slotRoot x a.path j s with
    | none => exact htriv_case (hS_triv (Or.inr (Or.inr ⟨j, s, hphys, Or.inl hroot⟩)))
    | some u =>
      by_cases hw1 : D6.weight x a.path a.idx (some (j, s)) = 1
      · exact htriv_case (hS_triv (Or.inr (Or.inr ⟨j, s, hphys, Or.inr hw1⟩)))
      · have hjle := d6_physical_pos_le x a.path a.idx hphys
        have hadj : x.P.GS.Adj (D6.vertex x a.path j) u :=
          (P15.chosen_adj x ht a.path (hap ▸ hw) (j, s) u hroot hjle).1
        obtain ⟨_, hcut, _, hbal, hR⟩ :=
          P7.altAgy.slot_geom x a.path hd a.idx hphys hroot hadj hw1 (n := a.inc.1.rho) (by omega)
        have hlen := allPos_slot_length_le hd x a.path a.idx a.inc.1.rho
        have hall := unitChange_all_z4_bounds hd Q ε h p x η a hbal hR hcut hη hsp hv hlen
        cases hlbl : reqShortLabel hd Q ε h p x a with
        | none =>
          rw [hlbl] at hall; rw [hall, norm_zero]
        | some ℓ =>
          rw [hlbl] at hall
          have hlin := hall.2.2.1
          have hr := thDens_ok hd Q ε h p x
          have hmass_ge : ∀ y ∈ B, (1 : ℝ) ≤ 2 * ∑ lab ∈ D, D8.massAt L₀ x a y lab := fun y hy => by
            have hm := (P8.mask_iff L₀ x a D B hr hprob y (hB hy)).mp hy
            have h12 : (1 / 2 : ℝ) ≤ P8.mass L₀ x a D y := by simpa [P8.threshold, hy] using hm
            change (1 / 2 : ℝ) ≤ ∑ lab ∈ D, D8.massAt L₀ x a y lab at h12
            linarith
          have hsum_le : ∑ y ∈ B, dpow (d - 1) ((1 - epsZ8 hd ε) * (unionLen (y :: ℓ.routes) : ℝ)) ≤
              2 * ∑ lab ∈ D, edgeMass hd Q ε h x a lab ℓ := by
            calc ∑ y ∈ B, dpow (d - 1) ((1 - epsZ8 hd ε) * (unionLen (y :: ℓ.routes) : ℝ))
                ≤ ∑ y ∈ B, (2 * ∑ lab ∈ D, D8.massAt L₀ x a y lab) *
                    dpow (d - 1) ((1 - epsZ8 hd ε) * (unionLen (y :: ℓ.routes) : ℝ)) :=
                  Finset.sum_le_sum fun y hy =>
                    le_mul_of_one_le_left (SC.Proj.dpow_nonneg _ _) (hmass_ge y hy)
              _ ≤ ∑ y ∈ D8.roots L₀ x a, (2 * ∑ lab ∈ D, D8.massAt L₀ x a y lab) *
                    dpow (d - 1) ((1 - epsZ8 hd ε) * (unionLen (y :: ℓ.routes) : ℝ)) :=
                  Finset.sum_le_sum_of_subset_of_nonneg hB fun y _ _ =>
                    mul_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun lab _ => by
                      unfold D8.massAt; split_ifs
                      · exact le_rfl
                      · unfold z1W; exact mul_nonneg (by positivity)
                          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)))
                      (SC.Proj.dpow_nonneg _ _)
              _ = 2 * ∑ lab ∈ D, edgeMass hd Q ε h x a lab ℓ := by
                  unfold edgeMass
                  calc ∑ y ∈ D8.roots L₀ x a, (2 * ∑ lab ∈ D, D8.massAt L₀ x a y lab) *
                         dpow (d - 1) ((1 - epsZ8 hd ε) * (unionLen (y :: ℓ.routes) : ℝ))
                      = ∑ y ∈ D8.roots L₀ x a, ∑ lab ∈ D,
                          2 * (D8.massAt L₀ x a y lab * dpow (d - 1) ((1 - epsZ8 hd ε) * (unionLen (y :: ℓ.routes) : ℝ))) :=
                        Finset.sum_congr rfl fun y _ => by
                          rw [Finset.mul_sum, Finset.sum_mul]
                          exact Finset.sum_congr rfl fun lab _ => by ring
                    _ = ∑ lab ∈ D, ∑ y ∈ D8.roots L₀ x a,
                          2 * (D8.massAt L₀ x a y lab * dpow (d - 1) ((1 - epsZ8 hd ε) * (unionLen (y :: ℓ.routes) : ℝ))) :=
                        Finset.sum_comm
                    _ = 2 * ∑ lab ∈ D, ∑ y ∈ D8.roots L₀ x a,
                          D8.massAt L₀ x a y lab * dpow (d - 1) ((1 - epsZ8 hd ε) * (unionLen (y :: ℓ.routes) : ℝ)) := by
                        rw [Finset.mul_sum]
                        exact Finset.sum_congr rfl fun lab _ => (Finset.mul_sum ..).symm
          calc ‖altAgy.unitChange L₀ p x η a B v‖
              ≤ Cz4All hd ε h * ∑ y ∈ B, dpow (d - 1) ((1 - epsZ8 hd ε) * (unionLen (y :: ℓ.routes) : ℝ)) := hlin
            _ ≤ Cz4All hd ε h * (2 * ∑ lab ∈ D, edgeMass hd Q ε h x a lab ℓ) :=
                mul_le_mul_of_nonneg_left hsum_le (Cz4All_nonneg hd ε h)
            _ = 2 * Cz4All hd ε h * ∑ lab ∈ D, edgeMass hd Q ε h x a lab ℓ := by ring

/-- **Active `.z4` row factor domination by `∑ j : Fin c.length, z4EdgeW e (canonPart (c.get j))`**! -/
theorem active_z4_row_le_sum_edgeW (ht : 1 ≤ x.t) (w : Word d x.t)
    (hw : (x.P.bareRun w).isSome) (c : List (Part d x.t))
    (η : D6.Sample L₀ p x) (hη : η.1 ∈ indepSets x.P.G x.P.S)
    {v : ℂ} (hv : v ∈ InterpLog.tube (L₀).K.rv)
    (e : P7.Entry d)
    (hact : P7.Active L₀ p x w hd (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)) e) :
    ‖altAgy.unitFixedRow L₀ p x w hd η e *
      ∑ B ∈ (D8.roots L₀ x (P7.ask x w hd e)).powerset,
        (D8.stoppedProb L₀ x (P7.ask x w hd e) (P7.deliveries x w c) B : ℂ) *
        altAgy.unitChange L₀ p x η (P7.ask x w hd e) B v‖ ≤
      ∑ j : Fin c.length, z4EdgeW hd Q ε h p x w e (W2.canonPart L₀ p (c.get j)) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hr := thDens_ok hd Q ε h p x
  set a := P7.ask x w hd e
  set D := P7.deliveries x w c
  -- Pick the maximizing supported mask `B` via `Readers.select_mask` (applied to `unitChange`)!
  obtain ⟨B₀, hB₀_mem, hB₀_pos⟩ := Readers.positive_mask L₀ x a D
  let S := (D8.roots L₀ x a).powerset.filter fun B => 0 < D8.stoppedProb L₀ x a D B
  have hS_ne : S.Nonempty := ⟨B₀, Finset.mem_filter.mpr ⟨hB₀_mem, hB₀_pos⟩⟩
  obtain ⟨B, hB_mem, hB_max⟩ :=
    Finset.exists_max_image S (fun B => ‖altAgy.unitChange L₀ p x η a B v‖) hS_ne
  obtain ⟨hB_pow, hB_pos⟩ := Finset.mem_filter.mp hB_mem
  have hB_sub : B ⊆ D8.roots L₀ x a := Finset.mem_powerset.mp hB_pow
  have hB_sp : P8.Sparse L₀ x a (D8.stopped L₀ x a B) :=
    P8.sparse_stopped L₀ x a D B hd (P8.plan_decay hd Q ε h) hr hB_pos.ne'
  have hsum_le_B : ‖∑ A ∈ (D8.roots L₀ x a).powerset,
      (D8.stoppedProb L₀ x a D A : ℂ) * altAgy.unitChange L₀ p x η a A v‖ ≤
      ‖altAgy.unitChange L₀ p x η a B v‖ := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ A ∈ (D8.roots L₀ x a).powerset,
          ‖(D8.stoppedProb L₀ x a D A : ℂ) * altAgy.unitChange L₀ p x η a A v‖
        ≤ ∑ A ∈ (D8.roots L₀ x a).powerset,
            D8.stoppedProb L₀ x a D A * ‖altAgy.unitChange L₀ p x η a B v‖ := by
          refine Finset.sum_le_sum fun A hA => ?_
          have hc := Readers.prob_nn L₀ x a D hr A
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
          rcases hc.eq_or_lt with h0 | hpos
          · rw [← h0, zero_mul, zero_mul]
          · exact mul_le_mul_of_nonneg_left (hB_max A (Finset.mem_filter.mpr ⟨hA, hpos⟩)) hc
      _ = (∑ A ∈ (D8.roots L₀ x a).powerset, D8.stoppedProb L₀ x a D A) *
            ‖altAgy.unitChange L₀ p x η a B v‖ := (Finset.sum_mul _ _ _).symm
      _ = ‖altAgy.unitChange L₀ p x η a B v‖ := by rw [Readers.prob_one, one_mul]
  have hfix : ‖altAgy.unitFixedRow L₀ p x w hd η e‖ ≤ (d : ℝ) - 1 :=
    altAgy.unitFixedRow_z4_norm_le hd Q ε h p x w η e hact.2.1
  have huc := unitChange_le_edgeMass_uncond hd Q ε h p x ht w hw η hη a rfl D B
    hB_sub hB_pos.ne' hB_sp ((P8.dom_tube hd Q ε h).2 hv)
  rw [norm_mul]
  have h1 : ‖altAgy.unitFixedRow L₀ p x w hd η e‖ *
      ‖∑ A ∈ (D8.roots L₀ x a).powerset,
        (D8.stoppedProb L₀ x a D A : ℂ) * altAgy.unitChange L₀ p x η a A v‖ ≤
      ((d : ℝ) - 1) * ‖altAgy.unitChange L₀ p x η a B v‖ :=
    mul_le_mul hfix hsum_le_B (norm_nonneg _) (by linarith)
  refine h1.trans ?_
  unfold z4EdgeW; dsimp only
  change ((d : ℝ) - 1) * ‖altAgy.unitChange L₀ p x η a B v‖ ≤ _
  cases hlbl : reqShortLabel hd Q ε h p x a with
  | none =>
    rw [hlbl] at huc
    simp only [Finset.sum_const_zero]
    have : ‖altAgy.unitChange L₀ p x η a B v‖ = 0 := le_antisymm huc (norm_nonneg _)
    rw [this, mul_zero]
  | some ℓ =>
    rw [hlbl] at huc
    have hD_le : ∑ lab ∈ D, edgeMass hd Q ε h x a lab ℓ ≤
        ∑ j : Fin c.length, ∑ lab ∈ canonDeliveries x w (W2.canonPart L₀ p (c.get j)),
          edgeMass hd Q ε h x a lab ℓ := by
      have hbi : ∀ (s : Finset (Fin c.length)) (g : Fin c.length → Finset (D8.Label x)),
          ∑ lab ∈ s.biUnion g, edgeMass hd Q ε h x a lab ℓ ≤
            ∑ j ∈ s, ∑ lab ∈ g j, edgeMass hd Q ε h x a lab ℓ := by
        intro s g
        induction s using Finset.induction_on with
        | empty => simp
        | insert j s hj ih =>
          rw [Finset.biUnion_insert, Finset.sum_insert hj]
          have hu := Finset.sum_union_inter (s₁ := g j) (s₂ := s.biUnion g)
            (f := fun lab => edgeMass hd Q ε h x a lab ℓ)
          have hi : 0 ≤ ∑ lab ∈ g j ∩ s.biUnion g, edgeMass hd Q ε h x a lab ℓ :=
            Finset.sum_nonneg fun lab _ => edgeMass_nonneg hd Q ε h x a lab ℓ
          linarith
      exact (Finset.sum_le_sum_of_subset_of_nonneg (deliveries_subset_biUnion_canon hd Q ε h p x w c)
        fun lab _ _ => edgeMass_nonneg hd Q ε h x a lab ℓ).trans (hbi Finset.univ _)
    rw [← Finset.mul_sum]
    calc ((d : ℝ) - 1) * ‖altAgy.unitChange L₀ p x η a B v‖
        ≤ ((d : ℝ) - 1) * (2 * Cz4All hd ε h * ∑ lab ∈ D, edgeMass hd Q ε h x a lab ℓ) :=
          mul_le_mul_of_nonneg_left huc (by linarith)
      _ = 2 * ((d : ℝ) - 1) * Cz4All hd ε h * ∑ lab ∈ D, edgeMass hd Q ε h x a lab ℓ := by ring
      _ ≤ 2 * ((d : ℝ) - 1) * Cz4All hd ε h *
            ∑ j : Fin c.length, ∑ lab ∈ canonDeliveries x w (W2.canonPart L₀ p (c.get j)),
              edgeMass hd Q ε h x a lab ℓ :=
          mul_le_mul_of_nonneg_left hD_le
            (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (Cz4All_nonneg hd ε h))

end ConcreteEdgeDom

/-! ## 3. Exact `hdom` of `SiteGas.SiteFineCore` (`z4PartW`, `rawExact_dom_validChoices`) -/

section SiteCoreDom

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
  (u : U3) (z_v : ℂ)
local notation "L₀" => (plan hd Q ε h)

open Classical in
/-- Single-part non-active weight norm (independent of `v`, `θ`, and other parts). -/
def partRawNorm (δ : ℝ) (I : Part d x.t) : ℝ :=
  let y := Readers.atTail L₀ p x η a (P8.basePoint L₀ p x).2.2.2
  ‖mon I.intrinsic u‖ * ‖z_v‖ ^ I.cost *
    (‖D9.replay L₀ p x w y false I‖ * ‖D8.coverFactor L₀ p x w y I‖) *
    ((D4.rows I.recd).map fun q =>
      if P7.Active L₀ p x w hd (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)) (I.recd, q) then
        (1 : ℝ)
      else ‖altAgy.unitFixedRow L₀ p x w hd η (I.recd, q)‖).prod *
    Real.exp (δ * ((altAgy.sites' L₀ x I).card : ℝ))

lemma partRawNorm_nonneg (δ : ℝ) (I : Part d x.t) :
    0 ≤ partRawNorm hd Q ε h p x w η a u z_v δ I := by
  classical
  unfold partRawNorm; dsimp only
  have hprod : 0 ≤ ((D4.rows I.recd).map fun q =>
      if P7.Active L₀ p x w hd (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)) (I.recd, q) then
        (1 : ℝ)
      else ‖altAgy.unitFixedRow L₀ p x w hd η (I.recd, q)‖).prod :=
    List.prod_nonneg fun r hr => by
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hr
      split_ifs <;> [exact zero_le_one; exact norm_nonneg _]
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _))
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))) hprod) (Real.exp_pos _).le

open Classical in
/-- Opaque finset of all parts appearing in `W2.PlacedReq` (prevents `whnf` from unfolding
`Fintype (W2.PlacedReq)` / `D8.placements` / `D2.tables`). -/
def allPlacedReqParts : Finset (Part d x.t) :=
  (Finset.univ : Finset (W2.PlacedReq hd Q ε h p x w)).biUnion fun r =>
    (Finset.univ : Finset (Fin r.1.1.2.length)).image fun i => r.1.1.2.get i

lemma mem_allPlacedReqParts_iff (I : Part d x.t) :
    I ∈ allPlacedReqParts hd Q ε h p x w ↔
      ∃ (r : W2.PlacedReq hd Q ε h p x w) (i : Fin r.1.1.2.length), r.1.1.2.get i = I := by
  classical
  unfold allPlacedReqParts
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]

attribute [irreducible] allPlacedReqParts

open Classical in
/-- Canonical per-part weight `z4PartW`: finite supremum of `partRawNorm` over all parts occurring
in `W2.PlacedReq` with canonical record `cp` (`0` if none). -/
def z4PartW (δ : ℝ) (cp : W2.CanonPart d x.t) : ℝ :=
  let S : Finset (Part d x.t) :=
    (allPlacedReqParts hd Q ε h p x w).filter fun I => W2.canonPart L₀ p I = cp
  if hne : S.Nonempty then S.sup' hne (partRawNorm hd Q ε h p x w η a u z_v δ) else 0

lemma z4PartW_nonneg (δ : ℝ) (cp : W2.CanonPart d x.t) :
    0 ≤ z4PartW hd Q ε h p x w η a u z_v δ cp := by
  classical
  unfold z4PartW; dsimp only
  split_ifs with hne
  · obtain ⟨I, hI⟩ := hne
    exact (partRawNorm_nonneg hd Q ε h p x w η a u z_v δ I).trans (Finset.le_sup' _ hI)
  · exact le_rfl

lemma partRawNorm_le_z4PartW (δ : ℝ) (r : W2.PlacedReq hd Q ε h p x w) (i : Fin r.1.1.2.length) :
    partRawNorm hd Q ε h p x w η a u z_v δ (r.1.1.2.get i) ≤
      z4PartW hd Q ε h p x w η a u z_v δ (W2.canonPart L₀ p (r.1.1.2.get i)) := by
  classical
  unfold z4PartW; dsimp only
  have hmem : r.1.1.2.get i ∈
      ((allPlacedReqParts hd Q ε h p x w).filter
        fun I => W2.canonPart L₀ p I = W2.canonPart L₀ p (r.1.1.2.get i)) :=
    Finset.mem_filter.mpr ⟨(mem_allPlacedReqParts_iff hd Q ε h p x w _).mpr ⟨r, i, rfl⟩, rfl⟩
  rw [dif_pos ⟨_, hmem⟩]
  exact Finset.le_sup' _ hmem

lemma z4PartW_le_of_forall (δ : ℝ) (cp : W2.CanonPart d x.t) {B : ℝ} (hB : 0 ≤ B)
    (hle : ∀ (r : W2.PlacedReq hd Q ε h p x w) (i : Fin r.1.1.2.length),
      W2.canonPart L₀ p (r.1.1.2.get i) = cp →
      partRawNorm hd Q ε h p x w η a u z_v δ (r.1.1.2.get i) ≤ B) :
    z4PartW hd Q ε h p x w η a u z_v δ cp ≤ B := by
  classical
  unfold z4PartW; dsimp only
  split_ifs with hne
  · refine Finset.sup'_le hne _ fun I hI => ?_
    obtain ⟨hbi, hcp⟩ := Finset.mem_filter.mp hI
    obtain ⟨r, i, rfl⟩ := (mem_allPlacedReqParts_iff hd Q ε h p x w I).mp hbi
    exact hle r i hcp
  · exact hB

private lemma list_prod_fin_eq {α : Type*} [CommMonoid α] (l : List β) (f : β → α) :
    (l.map f).prod = ∏ i : Fin l.length, f (l.get i) := by
  rw [← List.ofFn_getElem_eq_map, Fin.prod_ofFn]; rfl

open Classical in
private lemma norm_unitStoppedRows_le_prod_parts (ht : 1 ≤ x.t)
    (hw : (x.P.bareRun w).isSome) (hη : η.1 ∈ indepSets x.P.G x.P.S)
    {v : ℂ} (hv : v ∈ InterpLog.tube (L₀).K.rv) (c : List (Part d x.t)) :
    ‖altAgy.unitStoppedRows L₀ p x w c hd η v‖ ≤
      ∏ i : Fin c.length,
        (((D4.rows (c.get i).recd).map fun q =>
          if P7.Active L₀ p x w hd (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)) ((c.get i).recd, q) then
            (1 : ℝ)
          else ‖altAgy.unitFixedRow L₀ p x w hd η ((c.get i).recd, q)‖).prod *
        ∏ q : Fin (D4.rows (c.get i).recd).length,
          if P7.Active L₀ p x w hd (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x))
            ((c.get i).recd, (D4.rows (c.get i).recd).get q) then
            ∑ j : Fin c.length,
              z4EdgeW hd Q ε h p x w ((c.get i).recd, (D4.rows (c.get i).recd).get q)
                (W2.canonPart L₀ p (c.get j))
          else 1) := by
  -- Rewrite `unitStoppedRows` as a product over `e ∈ P7.ordered x c`, then flatMap over `c`!
  let act := P7.Active L₀ p x w hd (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x))
  let F : P7.Entry d → ℂ := fun e =>
    altAgy.unitFixedRow L₀ p x w hd η e *
      if act e then
        ∑ B ∈ (D8.roots L₀ x (P7.ask x w hd e)).powerset,
          (D8.stoppedProb L₀ x (P7.ask x w hd e) (P7.deliveries x w c) B : ℂ) *
          altAgy.unitChange L₀ p x η (P7.ask x w hd e) B v
      else 1
  have hus_eq : altAgy.unitStoppedRows L₀ p x w c hd η v =
      ((P7.ordered x c).map F).prod := by
    unfold altAgy.unitStoppedRows altAgy.unitFixedProduct
    rw [list_prod_fin_eq (P7.ordered x c) F]
    have hprod_split :
        (∏ j : P7.Occ x c, F ((P7.ordered x c).get j)) =
        (∏ j : P7.Occ x c, altAgy.unitFixedRow L₀ p x w hd η ((P7.ordered x c).get j)) *
        (∏ j : P7.Occ x c,
          if act ((P7.ordered x c).get j) then
            ∑ B ∈ (D8.roots L₀ x (P7.reader x w c hd j)).powerset,
              (D8.stoppedProb L₀ x (P7.reader x w c hd j) (P7.deliveries x w c) B : ℂ) *
              altAgy.unitChange L₀ p x η (P7.reader x w c hd j) B v
          else 1) := by
      rw [← Finset.prod_mul_distrib]; rfl
    rw [hprod_split, ← Finset.prod_filter]; rfl
  rw [hus_eq]
  have hord_map : ∀ (l : List (Part d x.t)),
      ‖((P7.ordered x l).map F).prod‖ =
      ∏ i : Fin l.length,
        ∏ q : Fin (D4.rows (l.get i).recd).length,
          ‖F ((l.get i).recd, (D4.rows (l.get i).recd).get q)‖ := by
    intro l
    rw [← list_prod_fin_eq l (fun I => ∏ q : Fin (D4.rows I.recd).length, ‖F (I.recd, (D4.rows I.recd).get q)‖)]
    induction l with
    | nil => simp [P7.ordered]
    | cons I l ih =>
      simp only [P7.ordered, List.flatMap_cons, List.map_append, List.prod_append, norm_mul,
        List.map_cons, List.prod_cons]
      unfold P7.ordered at ih; rw [ih]
      congr 1
      rw [List.map_map, list_prod_fin_eq (D4.rows I.recd) (F ∘ fun q => (I.recd, q)), norm_prod]; rfl
  rw [hord_map c]
  refine Finset.prod_le_prod₀ (fun i _ => Finset.prod_nonneg fun q _ => norm_nonneg _) fun i _ => ?_
  rw [list_prod_fin_eq (D4.rows (c.get i).recd), ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun q _ => norm_nonneg _) fun q _ => ?_
  by_cases ha : act ((c.get i).recd, (D4.rows (c.get i).recd).get q)
  · simp only [F, act, ha, ↓reduceIte, one_mul]
    exact active_z4_row_le_sum_edgeW hd Q ε h p x ht w hw c η hη hv _ ha
  · simp only [F, act, ha, ↓reduceIte, mul_one]
    exact le_rfl

open Classical in
/-- **Exact `hdom` of `SiteGas.SiteFineCore`** for EVERY `r : W2.PlacedReq`, `δ ≥ 0`,
`η.1 ∈ indepSets`, `v ∈ InterpLog.tube (L₀).K.rv`, and ANY `θ : Fin x.t → Fin m`! -/
theorem rawExact_dom_validChoices (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hη : η.1 ∈ indepSets x.P.G x.P.S) {v : ℂ} (hv : v ∈ InterpLog.tube (L₀).K.rv)
    (θ : Fin x.t → Fin m) {δ : ℝ} (hδ : 0 ≤ δ) (r : W2.PlacedReq hd Q ε h p x w) :
    ‖altAgy.rawExact hd Q ε h p x w η a u z_v v θ r.1.1.2‖ *
        Real.exp (δ * ((altAgy.footprint' L₀ x r.1.1.2).card : ℝ)) ≤
      ∑ f ∈ W2.validChoices hd Q ε h p x w η r,
        ∏ i : Fin r.1.1.2.length,
          W2.nodeWeight (z4PartW hd Q ε h p x w η a u z_v δ) (z4EdgeW hd Q ε h p x w)
            (W2.mkNode hd Q ε h p x w r f i) := by
  set c := r.1.1.2
  let act := P7.Active L₀ p x w hd (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x))
  let y := Readers.atTail L₀ p x η a (P8.basePoint L₀ p x).2.2.2
  -- Step 1: Bound `‖rawExact c‖ * exp (δ * |footprint' c|)` by the per-part factored product!
  have hfp_card : (altAgy.footprint' L₀ x c).card ≤
      ∑ i : Fin c.length, (altAgy.sites' L₀ x (c.get i)).card := by
    have haux : ∀ l : List (Part d x.t),
        (altAgy.footprint' L₀ x l).card ≤ (l.map fun I => (altAgy.sites' L₀ x I).card).sum := by
      intro l
      induction l with
      | nil => simp [altAgy.footprint']
      | cons I l ih =>
        rw [altAgy.footprint'_cons, List.map_cons, List.sum_cons]
        exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left ih _)
    have hsum_eq : (c.map fun I => (altAgy.sites' L₀ x I).card).sum =
        ∑ i : Fin c.length, (altAgy.sites' L₀ x (c.get i)).card := by
      rw [← List.ofFn_getElem_eq_map, Fin.sum_ofFn]; rfl
    exact hsum_eq ▸ haux c
  have hexp_le : Real.exp (δ * ((altAgy.footprint' L₀ x c).card : ℝ)) ≤
      ∏ i : Fin c.length, Real.exp (δ * ((altAgy.sites' L₀ x (c.get i)).card : ℝ)) := by
    rw [← Real.exp_sum, ← Finset.mul_sum]
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hfp_card) hδ
  have hmon_eq : ‖mon (D8.uGrade c) u‖ = ∏ i : Fin c.length, ‖mon (c.get i).intrinsic u‖ := by
    have haux : ∀ l : List (Part d x.t),
        mon (D8.uGrade l) u = (l.map fun I => mon I.intrinsic u).prod := by
      intro l
      induction l with
      | nil => simp [D8.uGrade, mon]
      | cons I l ih =>
        rw [D8.uGrade, List.map_cons, List.sum_cons, List.map_cons, List.prod_cons, ← ih]
        change mon (I.intrinsic + D8.uGrade l) u = mon I.intrinsic u * mon (D8.uGrade l) u
        simp only [mon, Prod.fst_add, Prod.snd_add, pow_add]; ring
    rw [haux c, list_prod_fin_eq, norm_prod]
  have hz_eq : ‖z_v ^ D8.zGrade c‖ = ∏ i : Fin c.length, ‖z_v‖ ^ (c.get i).cost := by
    rw [norm_pow]
    have haux : D8.zGrade c = ∑ i : Fin c.length, (c.get i).cost := by
      unfold D8.zGrade; rw [← List.ofFn_getElem_eq_map, Fin.sum_ofFn]; rfl
    rw [haux, Finset.prod_pow_eq_pow_sum]
  have houter_eq : ‖Readers.outer L₀ p x w c η a‖ =
      ∏ i : Fin c.length, (‖D9.replay L₀ p x w y false (c.get i)‖ *
        ‖D8.coverFactor L₀ p x w y (c.get i)‖) := by
    unfold Readers.outer
    rw [list_prod_fin_eq, norm_prod]
    exact Finset.prod_congr rfl fun i _ => norm_mul _ _
  have hnodup_le : ‖if (P7.Matrix.darts x (P7.matrixRows x c)).Nodup then (1 : ℂ) else 0‖ ≤ 1 := by
    split_ifs <;> simp
  have hsc_le : ‖Copies.scalar Q L₀ p x.P w θ c‖ ≤ 1 := Copies.scalar_bound Q L₀ p x.P w hd θ c
  have hraw_le : ‖altAgy.rawExact hd Q ε h p x w η a u z_v v θ c‖ *
      Real.exp (δ * ((altAgy.footprint' L₀ x c).card : ℝ)) ≤
      ∏ i : Fin c.length,
        (z4PartW hd Q ε h p x w η a u z_v δ (W2.canonPart L₀ p (c.get i)) *
          ∏ q : Fin (D4.rows (c.get i).recd).length,
            if act ((c.get i).recd, (D4.rows (c.get i).recd).get q) then
              ∑ j : Fin c.length,
                z4EdgeW hd Q ε h p x w ((c.get i).recd, (D4.rows (c.get i).recd).get q)
                  (W2.canonPart L₀ p (c.get j))
            else 1) := by
    unfold altAgy.rawExact
    simp only [norm_mul]
    rw [hmon_eq, hz_eq, houter_eq]
    have h1 : ‖if (P7.Matrix.darts x (P7.matrixRows x c)).Nodup then (1 : ℂ) else 0‖ *
        ‖altAgy.unitStoppedRows L₀ p x w c hd η v‖ ≤ ‖altAgy.unitStoppedRows L₀ p x w c hd η v‖ :=
      mul_le_of_le_one_left (norm_nonneg _) hnodup_le
    have h2 := norm_unitStoppedRows_le_prod_parts hd Q ε h p x w η ht hw hη hv c
    have h3 : (∏ i : Fin c.length, ‖mon (c.get i).intrinsic u‖) *
        (∏ i : Fin c.length, ‖z_v‖ ^ (c.get i).cost) *
        ((∏ i : Fin c.length, ‖D9.replay L₀ p x w y false (c.get i)‖ * ‖D8.coverFactor L₀ p x w y (c.get i)‖) *
          (‖if (P7.Matrix.darts x (P7.matrixRows x c)).Nodup then (1 : ℂ) else 0‖ *
            ‖altAgy.unitStoppedRows L₀ p x w c hd η v‖)) *
        ‖Copies.scalar Q L₀ p x.P w θ c‖ *
        Real.exp (δ * ((altAgy.footprint' L₀ x c).card : ℝ)) ≤
        (∏ i : Fin c.length, ‖mon (c.get i).intrinsic u‖) *
        (∏ i : Fin c.length, ‖z_v‖ ^ (c.get i).cost) *
        ((∏ i : Fin c.length, ‖D9.replay L₀ p x w y false (c.get i)‖ * ‖D8.coverFactor L₀ p x w y (c.get i)‖) *
          (∏ i : Fin c.length,
            (((D4.rows (c.get i).recd).map fun q =>
              if act ((c.get i).recd, q) then (1 : ℝ)
              else ‖altAgy.unitFixedRow L₀ p x w hd η ((c.get i).recd, q)‖).prod *
            ∏ q : Fin (D4.rows (c.get i).recd).length,
              if act ((c.get i).recd, (D4.rows (c.get i).recd).get q) then
                ∑ j : Fin c.length,
                  z4EdgeW hd Q ε h p x w ((c.get i).recd, (D4.rows (c.get i).recd).get q)
                    (W2.canonPart L₀ p (c.get j))
              else 1))) *
        1 *
        (∏ i : Fin c.length, Real.exp (δ * ((altAgy.sites' L₀ x (c.get i)).card : ℝ))) := by
      have hnnA : 0 ≤ (∏ i : Fin c.length, ‖mon (c.get i).intrinsic u‖) *
          (∏ i : Fin c.length, ‖z_v‖ ^ (c.get i).cost) :=
        mul_nonneg (Finset.prod_nonneg fun _ _ => norm_nonneg _)
          (Finset.prod_nonneg fun _ _ => pow_nonneg (norm_nonneg _) _)
      have hnnB : 0 ≤ ∏ i : Fin c.length, ‖D9.replay L₀ p x w y false (c.get i)‖ *
          ‖D8.coverFactor L₀ p x w y (c.get i)‖ :=
        Finset.prod_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
      have hnnC : 0 ≤ ‖if (P7.Matrix.darts x (P7.matrixRows x c)).Nodup then (1 : ℂ) else 0‖ *
          ‖altAgy.unitStoppedRows L₀ p x w c hd η v‖ :=
        mul_nonneg (norm_nonneg _) (norm_nonneg _)
      refine mul_le_mul (mul_le_mul ?_ hsc_le (norm_nonneg _) ?_) hexp_le (Real.exp_pos _).le ?_
      · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h1.trans h2) hnnB) hnnA
      · exact mul_nonneg hnnA (mul_nonneg hnnB ((h1.trans h2).trans' hnnC))
      · exact mul_nonneg (mul_nonneg hnnA (mul_nonneg hnnB ((h1.trans h2).trans' hnnC))) zero_le_one
    refine h3.trans ?_
    rw [mul_one, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun i _ => ?_) fun i _ => ?_
    · have hp1 : 0 ≤ ((D4.rows (c.get i).recd).map fun q =>
          if act ((c.get i).recd, q) then (1 : ℝ)
          else ‖altAgy.unitFixedRow L₀ p x w hd η ((c.get i).recd, q)‖).prod :=
        List.prod_nonneg fun r' hr' => by
          obtain ⟨q, _, rfl⟩ := List.mem_map.mp hr'; split_ifs <;> [exact zero_le_one; exact norm_nonneg _]
      have hp2 : 0 ≤ ∏ q : Fin (D4.rows (c.get i).recd).length,
          if act ((c.get i).recd, (D4.rows (c.get i).recd).get q) then
            ∑ j : Fin c.length,
              z4EdgeW hd Q ε h p x w ((c.get i).recd, (D4.rows (c.get i).recd).get q)
                (W2.canonPart L₀ p (c.get j))
          else 1 :=
        Finset.prod_nonneg fun q _ => by
          split_ifs
          · exact Finset.sum_nonneg fun j _ => z4EdgeW_nonneg hd Q ε h p x w _ _
          · exact zero_le_one
      exact mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _))
        (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg hp1 hp2))) (Real.exp_pos _).le
    · have hre : ‖mon (c.get i).intrinsic u‖ * ‖z_v‖ ^ (c.get i).cost *
          (‖D9.replay L₀ p x w y false (c.get i)‖ * ‖D8.coverFactor L₀ p x w y (c.get i)‖ *
            (((D4.rows (c.get i).recd).map fun q =>
                if act ((c.get i).recd, q) then (1 : ℝ)
                else ‖altAgy.unitFixedRow L₀ p x w hd η ((c.get i).recd, q)‖).prod *
              ∏ q : Fin (D4.rows (c.get i).recd).length,
                if act ((c.get i).recd, (D4.rows (c.get i).recd).get q) then
                  ∑ j : Fin c.length,
                    z4EdgeW hd Q ε h p x w ((c.get i).recd, (D4.rows (c.get i).recd).get q)
                      (W2.canonPart L₀ p (c.get j))
                else 1)) *
          Real.exp (δ * ((altAgy.sites' L₀ x (c.get i)).card : ℝ)) =
          partRawNorm hd Q ε h p x w η a u z_v δ (c.get i) *
            ∏ q : Fin (D4.rows (c.get i).recd).length,
              if act ((c.get i).recd, (D4.rows (c.get i).recd).get q) then
                ∑ j : Fin c.length,
                  z4EdgeW hd Q ε h p x w ((c.get i).recd, (D4.rows (c.get i).recd).get q)
                    (W2.canonPart L₀ p (c.get j))
              else 1 := by unfold partRawNorm; ring
      rw [hre]
      refine mul_le_mul_of_nonneg_right (partRawNorm_le_z4PartW hd Q ε h p x w η a u z_v δ r i) ?_
      exact Finset.prod_nonneg fun q _ => by
        split_ifs
        · exact Finset.sum_nonneg fun j _ => z4EdgeW_nonneg hd Q ε h p x w _ _
        · exact zero_le_one
  -- Step 2: Expand the product of sums over active rows into `∑ f ∈ validChoices η r`!
  refine hraw_le.trans_eq ?_
  let RowIdx := (i : Fin c.length) × Fin (D4.rows (c.get i).recd).length
  let opts : RowIdx → Finset (Option (Fin c.length)) := fun iq =>
    if act ((c.get iq.1).recd, (D4.rows (c.get iq.1).recd).get iq.2) then
      (Finset.univ : Finset (Fin c.length)).image some
    else {none}
  let term : (iq : RowIdx) → Option (Fin c.length) → ℝ := fun iq opt =>
    match opt with
    | none => 1
    | some j => z4EdgeW hd Q ε h p x w ((c.get iq.1).recd, (D4.rows (c.get iq.1).recd).get iq.2)
        (W2.canonPart L₀ p (c.get j))
  have hprod_expand :
      (∏ i : Fin c.length,
        ∏ q : Fin (D4.rows (c.get i).recd).length,
          if act ((c.get i).recd, (D4.rows (c.get i).recd).get q) then
            ∑ j : Fin c.length,
              z4EdgeW hd Q ε h p x w ((c.get i).recd, (D4.rows (c.get i).recd).get q)
                (W2.canonPart L₀ p (c.get j))
          else 1) =
      ∑ f ∈ W2.validChoices hd Q ε h p x w η r,
        ∏ i : Fin c.length,
          (List.zipWith (fun q opt =>
            match opt with
            | none => (1 : ℝ)
            | some tgt => z4EdgeW hd Q ε h p x w ((c.get i).recd, q) tgt)
            (D4.rows (c.get i).recd)
            ((List.finRange (D4.rows (c.get i).recd).length).map fun q =>
              (f i q).map fun j => W2.canonPart L₀ p (c.get j))).prod := by
    have hsigma :
        (∏ i : Fin c.length,
          ∏ q : Fin (D4.rows (c.get i).recd).length,
            if act ((c.get i).recd, (D4.rows (c.get i).recd).get q) then
              ∑ j : Fin c.length,
                z4EdgeW hd Q ε h p x w ((c.get i).recd, (D4.rows (c.get i).recd).get q)
                  (W2.canonPart L₀ p (c.get j))
            else 1) =
        ∏ iq : RowIdx, ∑ opt ∈ opts iq, term iq opt := by
      rw [Fintype.prod_sigma]
      refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun q _ => ?_
      dsimp only [opts, term]
      split_ifs with ha
      · rw [Finset.sum_image (fun _ _ _ _ he => Option.some.inj he)]
      · simp
    rw [hsigma, Finset.prod_univ_sum]
    -- Biject `g ∈ Fintype.piFinset opts` with `W2.validChoices η r`:
    refine Finset.sum_bij (fun g _ i q => g ⟨i, q⟩) ?_ ?_ ?_ ?_
    · intro g hg
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i q => ?_⟩
      have hmem := Fintype.mem_piFinset.mp hg ⟨i, q⟩
      dsimp only [opts] at hmem
      by_cases ha : act ((c.get i).recd, (D4.rows (c.get i).recd).get q)
      · rw [if_pos ha] at hmem
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
        dsimp only; rw [← hj]; exact iff_of_true rfl ha
      · rw [if_neg ha] at hmem
        dsimp only; rw [Finset.mem_singleton.mp hmem]; exact iff_of_false Bool.false_ne_true ha
    · intro g₁ _ g₂ _ he
      funext ⟨i, q⟩
      exact congrFun (congrFun he i) q
    · intro f hf
      have hvc := (Finset.mem_filter.mp hf).2
      refine ⟨fun iq => f iq.1 iq.2, Fintype.mem_piFinset.mpr fun iq => ?_, rfl⟩
      dsimp only [opts]
      by_cases ha : act ((c.get iq.1).recd, (D4.rows (c.get iq.1).recd).get iq.2)
      · rw [if_pos ha]
        cases hfiq : f iq.1 iq.2 with
        | none => have := (hvc iq.1 iq.2).mpr ha; simp [hfiq] at this
        | some j => exact Finset.mem_image_of_mem some (Finset.mem_univ j)
      · rw [if_neg ha]
        cases hfiq : f iq.1 iq.2 with
        | none => exact Finset.mem_singleton_self none
        | some j => exact absurd ((hvc iq.1 iq.2).mp (by simp [hfiq])) ha
    · intro g _
      rw [Fintype.prod_sigma]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hzip : ∀ (l : List (D4.Inc d)) (f0 : Fin l.length → Option (Fin c.length)),
          (List.zipWith (fun q opt =>
            match opt with
            | none => (1 : ℝ)
            | some tgt => z4EdgeW hd Q ε h p x w ((c.get i).recd, q) tgt)
            l ((List.finRange l.length).map fun q => (f0 q).map fun j => W2.canonPart L₀ p (c.get j))).prod =
          ∏ q : Fin l.length,
            match f0 q with
            | none => 1
            | some j => z4EdgeW hd Q ε h p x w ((c.get i).recd, l.get q) (W2.canonPart L₀ p (c.get j)) := by
        intro l f0
        rw [← Fin.prod_ofFn]
        congr 1
        refine List.ext_getElem (by simp) fun k hk₁ hk₂ => ?_
        simp only [List.getElem_zipWith, List.getElem_map, List.getElem_finRange, List.getElem_ofFn,
          Fin.cast_mk]
        cases f0 ⟨k, by simpa using hk₂⟩ <;> rfl
      exact (hzip (D4.rows (c.get i).recd) (fun q => g ⟨i, q⟩)).symm
  rw [Finset.prod_mul_distrib, hprod_expand, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold W2.nodeWeight W2.mkNode
  dsimp only [c]
  have hrecd : (W2.canonPart L₀ p (r.1.1.2.get i)).core.recd = (r.1.1.2.get i).recd := rfl
  rw [hrecd]
  congr 3
  funext q opt
  cases opt <;> rfl

end SiteCoreDom

end CritFPTAS.CA1V2J.P16.altAgyR2
end
