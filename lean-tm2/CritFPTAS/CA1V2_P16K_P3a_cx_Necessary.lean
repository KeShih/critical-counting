import CritFPTAS.CA1V2_P16K_P3a_cx_Forecast
import CritFPTAS.CA1V2_P16K_P2_cx_Cut

/-!
# Necessary tests for P3a

The guard puts a pointwise ceiling on any forecast, including a
forecast that depends on the complex point. The B20 square then bounds
the cost at every time site. This reasoning uses the signed gas itself.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K.P3acx
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words Predict P16
open altAgy altAgy.DartHardCore Classical
set_option maxHeartbeats 400000
set_option maxRecDepth 2400
attribute [local irreducible] D0.tube D0.variation D0.envelope

lemma linear_le_guard {d t : ℕ} (hd : 2 ≤ d) (r : Policy d) (w : Word d t) :
    linear r w ≤ t * (d : ℝ)^2 + variation r w := by
  rw [linear_eq_sum_slotMul, variation, ← Fin.sum_univ_eq_sum_range,
    ← show ∑ _j : Fin t, (d : ℝ)^2 = t * (d : ℝ)^2 by simp,
    ← Finset.sum_add_distrib]
  refine sum_le_sum fun j _ =>
    (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_))
  let v := r ((wordToList w).take j.val)
  let c := ∑ s, ‖v s‖
  refine le_trans (b := d * c) ?_ ?_
  · unfold c
    rw [Finset.mul_sum]
    refine sum_le_sum fun s _ => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (slotMul_le hd _ _) (norm_nonneg _)
  · change (d : ℝ) * c ≤ (d : ℝ)^2 + c^2
    nlinarith only [sq_nonneg ((d : ℝ) - c),sq_nonneg c,sq_nonneg (d : ℝ)]

section Load
variable {ι : Type} [Fintype ι] [DecidableEq ι] (Z : Finset ι → ℂ) (δ : ℝ)

def loadAt (i : ι) : ℝ :=
  (Connected.system ι).load δ (fun C => ‖Connected.coeff Z C.val‖) univ i

lemma mass_le_load (hδ : 0 ≤ δ) :
    ‖∑ C : Connected.Piece ι, Connected.coeff Z C.val‖ ≤ ∑ i, loadAt Z δ i := by
  refine (norm_sum_le _ _).trans ?_
  unfold loadAt SCCube.PlacementSys.load
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine sum_le_sum fun C _ => ?_
  obtain ⟨i,hi⟩ := C.property
  refine le_trans ?_ (single_le_sum (a := i) (fun j _ => ?_) (mem_univ i))
  · rw [if_pos (show i ∈ (Connected.system ι).supp C from hi)]
    exact le_mul_of_one_le_left (norm_nonneg _)
      (Real.one_le_exp (mul_nonneg hδ (Nat.cast_nonneg _)))
  · unfold SCCube.PlacementSys.vw
    split <;> positivity

lemma load_square_le (hδ : 0 < δ) (i : ι) :
    loadAt Z δ i ^ 2 ≤ Fintype.card ι + Connected.exponent Z δ := by
  let l := loadAt Z δ
  let q := ∑ j, l j ^ 2
  let S := ∑ C : Connected.Piece ι, Connected.coeff Z C.val
  have hm : -S.re ≤ ∑ j, l j :=
    (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans (mass_le_load Z δ hδ.le))
  have hs : ∑ j, l j ≤ Fintype.card ι + q := by
    have h1 : (Fintype.card ι : ℝ) = ∑ _j : ι, (1 : ℝ) := by simp
    rw [h1,show q = ∑ j, l j ^ 2 from rfl,← Finset.sum_add_distrib]
    exact sum_le_sum fun j _ => by nlinarith only [sq_nonneg (l j - 1),sq_nonneg (l j)]
  have hi : l i ^ 2 ≤ q := single_le_sum (f := fun j => l j ^ 2)
    (fun j _ => sq_nonneg _) (mem_univ i)
  have hp : 2 * q ≤ SCCube.b20C δ * q := by
    refine mul_le_mul_of_nonneg_right ?_ (le_trans (sq_nonneg _) hi)
    unfold SCCube.b20C
    exact le_add_of_le_of_nonneg (by norm_num) (by positivity)
  change l i ^ 2 ≤ (Fintype.card ι : ℝ) + (S.re + SCCube.b20C δ * q)
  linarith only [hi, hm, hs, hp]

end Load

section Site
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)
  (a : D7.Cover (plan hd Q ε h) p x) (θ : Fin x.t → Fin m)
local notation "L₀" => (plan hd Q ε h)
local notation "τ₀" => (D0.tolerance hd ε h)
local notation "E₀" => (scoreE hd Q ε h p x w η a)
local notation "δ₀" => (δK hd ε h)

def ceiling : ℝ :=
  Real.sqrt (((x.t + 1 : ℕ) : ℝ) + (x.t * (d : ℝ)^2 + (τ₀).ξ * E₀ + (τ₀).χ * E₀ / 4))

theorem forced_load (h3 : P3a) (hx : OK (L₀).K ε p x) (ht : (L₀).block.g < x.t)
    (hn : x.t < x.P.S.card) (hw : x.P.live w) (hm : maskBare x.P x.n x.T w ≠ 0)
    (hη : η.1 ∈ indepSets x.P.G x.P.S)
    (u : U3) (hu : u ≠ 0) (hu' : ∀ j, ‖u j‖ ≤ (L₀).K.ρu)
    (z : ℂ) (hz : z ≠ 0) (hz' : ‖z‖ ≤ Real.exp (L₀).K.ν)
    (v : ℂ) (hv : v ∈ InterpLog.tube (L₀).K.rv) (i : Fin (x.t + 1)) :
    loadAt (Fibre.optional hd Q ε h p x w η a u z v θ) δ₀ i ≤ ceiling hd Q ε h p x w η a := by
  obtain ⟨r,hr⟩ := h3 hd Q ε h p x hx ht hn ⟨w,hw,hm⟩ u hu hu' z hz hz' v hv
  let q := Score.view hd Q ε h p x η
  let b := play hd Q ε h p x (euStatic hd Q ε h p x) r q a u z v
  have hg : Good x w := ⟨x.P.sdl_bareLive_of_live w hw,hm⟩
  have hb : variation b w ≤ (τ₀).ξ * E₀ :=
    guarded_variation (Good x) (allowance hd Q ε h p x (euStatic hd Q ε h p x) q a)
      (r q a u z v) w hg (mul_nonneg (D0.tolerance_pos hd ε h).2.2.2.1.le
        (P4R.scoreE_nonneg hd Q ε h p x w η a))
  apply Real.le_sqrt_of_sq_le
  refine (load_square_le _ δ₀ (δK_pos hd ε h) i).trans ?_
  rw [Fintype.card_fin]
  exact add_le_add le_rfl ((hr w hw hm η hη a θ).trans
    (add_le_add ((linear_le_guard hd b w).trans (add_le_add le_rfl hb)) le_rfl))

end Site


section Gas
open Polynomial
variable {ι D Ω : Type} [Fintype ι] [DecidableEq ι] [DecidableEq D]

lemma required_site (G : DartGas ι D Ω) (he : Erase G) (i : ι) (T : Finset ι) :
    Connected.required G.Z (fun U => G.Z U - G.Z (U.erase i)) T =
      ∑ γ ∈ G.P.filter (fun γ => i ∈ G.F γ ∧ G.F γ ⊆ T),
        G.w γ * Connected.required G.Z (G.Zavoid (G.Q γ)) (T \ G.F γ) := by
  let s := G.P.filter (fun γ => i ∈ G.F γ)
  have heq : (fun U => G.Z U - G.Z (U.erase i)) =
      fun U => ∑ γ ∈ s, G.w γ * shiftAvoid G (G.F γ) (G.Q γ) U := by
    funext U
    refine (he i U).trans ?_
    rw [Finset.sum_filter]
    exact sum_congr rfl fun γ _ => by unfold shiftAvoid; split <;> simp
  rw [heq, required_sum G.Z G.hZ s (fun γ U => G.w γ * shiftAvoid G (G.F γ) (G.Q γ) U)]
  unfold s
  rw [sum_filter,sum_filter]
  refine sum_congr rfl fun γ _ => ?_
  rw [required_smul G.Z _ G.hZ, show Connected.required G.Z
    (shiftAvoid G (G.F γ) (G.Q γ)) T = _ from
      required_shift G.Z (G.Zavoid (G.Q γ)) G.hZ (G.F γ) T]
  by_cases h : i ∈ G.F γ <;> by_cases ht : G.F γ ⊆ T <;> simp [h,ht]

variable (P : Finset Ω) (F : Ω → Finset ι) (Q : Ω → Finset D)
  (n : Ω → ℕ) (b : Ω → ℂ) (G : ℂ → DartGas ι D Ω)
  (hP : ∀ s, (G s).P = P) (hF : ∀ s, (G s).F = F) (hQ : ∀ s, (G s).Q = Q)
  (hw : ∀ s γ, (G s).w γ = b γ * s ^ n γ)
  (he : ∀ s, Erase (G s)) (m : ℕ) (hn : ∀ γ ∈ P, (Q γ).Nonempty → m ≤ n γ)

include hP hF hQ hw he hn in
/-- The first possible nonlinear contribution requires two components
with darts. No minimum degree is imposed on a dart-free component. -/
theorem site_polynomial (i : ι) (T : Finset ι) :
    ∃ p : ℂ[X], (∀ s, p.eval s =
      Connected.required (G s).Z (fun U => (G s).Z U - (G s).Z (U.erase i)) T) ∧
      ∀ k < 2*m, p.coeff k = P2cx.Series.atom P F F n b {i} T k := by
  let S := P.filter (fun γ => i ∈ F γ ∧ F γ ⊆ T)
  choose f hf hfc using fun γ => P2cx.Series.polynomial P F Q n b G hP hF hQ hw m hn
    (T \ F γ) (Q γ)
  refine ⟨∑ γ ∈ S, C (b γ) * (X ^ n γ * f γ), ?_, ?_⟩
  · intro s
    rw [required_site _ (he s), hP, hF, hQ, eval_finsetSum]
    refine sum_congr rfl fun γ _ => ?_
    rw [eval_mul, eval_mul, eval_C, eval_pow, eval_X, hf, hw, mul_assoc]
  intro k hk
  have hs : P2cx.Series.atom P F F n b {i} T k =
      ∑ γ ∈ S, if F γ = T ∧ n γ = k then b γ else 0 := by
    unfold P2cx.Series.atom S
    rw [sum_filter,sum_filter]
    refine sum_congr rfl fun γ _ => ?_
    by_cases h : F γ = T <;> simp [h,disjoint_singleton_right,ite_and]
  rw [hs,finsetSum_coeff]
  refine sum_congr rfl fun γ hγ => ?_
  rw [coeff_C_mul,coeff_X_pow_mul']
  by_cases hle : n γ ≤ k
  · have hz : P2cx.Series.atom P F Q n b (Q γ) (T \ F γ) (k - n γ) = 0 := by
      refine sum_eq_zero fun β hβ => ?_
      obtain ⟨hb,hdj,_,heq⟩ := mem_filter.mp hβ
      have h₁ := hn γ (mem_filter.mp hγ).1 (by
        by_contra hh
        exact hdj (by simp [not_nonempty_iff_eq_empty.mp hh]))
      have h₂ := hn β hb (by
        by_contra hh
        exact hdj (by simp [not_nonempty_iff_eq_empty.mp hh]))
      omega
    have ht : T \ F γ = ∅ ↔ F γ = T :=
      ⟨fun h => Subset.antisymm (mem_filter.mp hγ).2.2 (sdiff_eq_empty_iff_subset.mp h),
        fun h => by rw [h,Finset.sdiff_self]⟩
    rw [if_pos hle, hfc γ _ (by omega),hz,sub_zero]
    by_cases h : n γ = k
    · simp [ht,h]
    · simp [h,show k - n γ ≠ 0 by omega]
  · simp [hle,show n γ ≠ k by omega]

include hP hF hQ hw he hn in
theorem site_degree_le (i : ι) (δ : ℝ) {R M : ℝ} (hR : 0 < R)
    (hB : ∀ s : ℂ, ‖s‖ = R → loadAt (G s).Z δ i ≤ M) {k : ℕ} (hk : k < 2*m) :
    ∑ T ∈ (univ : Finset (Finset ι)).erase ∅,
      ‖P2cx.Series.atom P F F n b {i} T k‖ * Real.exp (δ * T.card) ≤ M / R ^ k := by
  choose p hp hpc using site_polynomial P F Q n b G hP hF hQ hw he m hn i
  simp_rw [← fun T => hpc T k hk]
  refine P2cx.Series.weighted_cauchy _ p (fun T => Real.exp (δ * T.card))
    (fun _ => (Real.exp_pos _).le) hR ?_ k
  intro s hs
  have hb := hB s hs
  unfold loadAt at hb
  rw [load_eq_cost_erase_site _ (G s).hZ] at hb
  simp_rw [hp]
  exact (sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
    (fun _ _ _ => by positivity)).trans hb

end Gas


section Slices
open altAgy.W2
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)
  (a : D7.Cover (plan hd Q ε h) p x) (θ : Fin x.t → Fin m)
local notation "L₀" => (plan hd Q ε h)
local notation "Γ" => (OptComp hd Q ε h p x w)
local notation "F₀" => (optF hd Q ε h p x w)
local notation "τ" => (D0.tube hd ε h)

/-- This slice retains all components on the support, including those
without any matrix row and those with a stopped link. -/
def siteSlice (i : Fin (x.t + 1)) (T : Finset (Fin (x.t + 1))) (k j : ℕ) : ℂ :=
  P2cx.Series.atom univ F₀ F₀ (fun γ => degTotal (D8.uGrade γ.1.1.2))
    (fun γ => if D8.zGrade γ.1.1.2 = j then optW hd Q ε h p x w η a 1 1 0 θ γ else 0)
    {i} T k

theorem p3a_forces_slices (h3 : P3a)
    (hx : OK (L₀).K ε p x) (ht : (L₀).block.g < x.t) (hn : x.t < x.P.S.card)
    (hw : x.P.live w) (hm : maskBare x.P x.n x.T w ≠ 0) (hη : η.1 ∈ indepSets x.P.G x.P.S)
    (i : Fin (x.t + 1)) {k : ℕ} (hk : k < 4) (j : ℕ) :
    ∑ T ∈ (univ : Finset (Finset (Fin (x.t + 1)))).erase ∅,
      ‖siteSlice hd Q ε h p x w η a θ i T k j‖ * Real.exp (δK hd ε h * T.card) ≤
      ceiling hd Q ε h p x w η a / τ ^ k / (Real.exp τ) ^ j := by
  let n (γ : Γ) := degTotal (D8.uGrade γ.1.1.2)
  let r (γ : Γ) := D8.zGrade γ.1.1.2
  let b := optW hd Q ε h p x w η a 1 1 0 θ
  have hτ := D0.tube_pos hd ε h
  refine P2cx.Series.slice_bound univ F₀ F₀ n b {i} (δK hd ε h) k r (Real.exp_pos _) ?_ j
  intro z hz
  let G (s : ℂ) := optGas hd Q ε h p x w η a (fun _ => s) z 1 θ
  have hG (s : ℂ) (γ : Γ) : (G s).w γ = b γ * z ^ r γ * s ^ n γ := by
    change optW hd Q ε h p x w η a (fun _ => s) z 1 θ γ = _
    rw [P2cx.optW_scale hd Q ε h p x w η a θ γ (fun _ => s) z 1]
    simp only [mon,n,degTotal,pow_add,b,r]
  refine site_degree_le univ F₀ (optQ hd Q ε h p x w) n (fun γ => b γ * z ^ r γ)
    G (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hG
    (fun s => erase_mk univ F₀ (fun γ _ => optF_nonempty hd Q ε h p x w γ)
      (optQ hd Q ε h p x w) (optW hd Q ε h p x w η a (fun _ => s) z 1 θ))
    2 ?_ i (δK hd ε h) hτ ?_ hk
  · intro γ _ hne
    obtain ⟨q,hq⟩ := hne
    exact P2cx.degree_of_dart hd Q ε h p x w hx hw γ hq
  · intro s hs
    have hu : (fun _ : Fin 3 => s) ≠ (0 : U3) := by
      intro he
      exact (norm_pos_iff.mp (show 0 < ‖s‖ by rw [hs]; exact hτ)) (congrFun he 0)
    have hz' := norm_pos_iff.mp (show 0 < ‖z‖ by rw [hz]; exact Real.exp_pos _)
    have hb := forced_load hd Q ε h p x w η a θ h3 hx ht hn hw hm hη
      _ hu (fun _ => hs.le) z hz' hz.le 1 (one_mem_tube hτ.le) i
    rw [optional_eq_Z hd Q ε h p x w η a (fun _ => s) z 1 θ hx hw] at hb
    exact hb


open scoped ComplexConjugate
local notation "wt" => (optW hd Q ε h p x w η a 1 1 0 θ)

def Aligned (γ : Γ) : Prop :=
  ∀ β : Γ, F₀ β = F₀ γ →
    degTotal (D8.uGrade β.1.1.2) = degTotal (D8.uGrade γ.1.1.2) →
    D8.zGrade β.1.1.2 = D8.zGrade γ.1.1.2 → 0 ≤ (wt β * conj (wt γ)).re

lemma atom_aligned {ι Ω : Type} [Fintype Ω] [DecidableEq ι]
    (F : Ω → Finset ι) (n r : Ω → ℕ) (W : Ω → ℂ) (γ : Ω) {i : ι} (hi : i ∈ F γ)
    (ha : ∀ β : Ω, F β = F γ → n β = n γ → r β = r γ → 0 ≤ (W β * conj (W γ)).re) :
    ‖W γ‖ ≤ ‖P2cx.Series.atom univ F F n (fun β => if r β = r γ then W β else 0)
      {i} (F γ) (n γ)‖ := by
  let f (β : Ω) := if r β = r γ then W β else 0
  have he : f γ = W γ := if_pos rfl
  unfold P2cx.Series.atom
  refine le_trans (le_of_eq (congrArg (fun z : ℂ => ‖z‖) he.symm))
    (P2cx.Binary.sum_norm_lower _ f γ ?_ ?_)
  · exact mem_filter.mpr ⟨mem_univ _,by simp [hi],rfl,rfl⟩
  · intro β hβ
    obtain ⟨_,_,hb,hk'⟩ := mem_filter.mp hβ
    rw [he]
    unfold f
    split
    · exact ha β hb hk' (by assumption)
    · simp

theorem aligned_bound (h3 : P3a)
    (hx : OK (L₀).K ε p x) (hn : x.t < x.P.S.card)
    (hw : x.P.live w) (hm : maskBare x.P x.n x.T w ≠ 0) (hη : η.1 ∈ indepSets x.P.G x.P.S)
    (γ : Γ) (hk : degTotal (D8.uGrade γ.1.1.2) < 4) (ha : Aligned hd Q ε h p x w η a θ γ) :
    ‖wt γ‖ ≤ ceiling hd Q ε h p x w η a / τ ^ degTotal (D8.uGrade γ.1.1.2) /
        (Real.exp τ) ^ D8.zGrade γ.1.1.2 := by
  let T := F₀ γ
  let k := degTotal (D8.uGrade γ.1.1.2)
  let j := D8.zGrade γ.1.1.2
  obtain ⟨i,hi⟩ := optF_nonempty hd Q ε h p x w γ
  have ht : (L₀).block.g < x.t := by
    have := room_of_free x w (free_of_component hd Q ε h p x w γ)
    omega
  have hs := p3a_forces_slices hd Q ε h p x w η a θ h3 hx ht hn hw hm hη i hk j
  have hmem : T ∈ (univ : Finset (Finset (Fin (x.t + 1)))).erase ∅ :=
    mem_erase.mpr ⟨(optF_nonempty hd Q ε h p x w γ).ne_empty,mem_univ _⟩
  have hw₀ : ‖wt γ‖ ≤ ‖siteSlice hd Q ε h p x w η a θ i T k j‖ :=
    atom_aligned F₀ (fun β => degTotal (D8.uGrade β.1.1.2)) (fun β => D8.zGrade β.1.1.2)
      wt γ hi ha
  refine hw₀.trans (le_trans ?_ ((single_le_sum (f := fun U =>
    ‖siteSlice hd Q ε h p x w η a θ i U k j‖ * Real.exp (δK hd ε h * U.card))
    (fun _ _ => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) hmem).trans hs))
  exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp
    (mul_nonneg (δK_pos hd ε h).le (Nat.cast_nonneg _)))

theorem ceiling_pos : 0 < ceiling hd Q ε h p x w η a := by
  have he := P4R.scoreE_nonneg hd Q ε h p x w η a
  have hχ := (D0.tolerance_pos hd ε h).1
  have hξ := (D0.tolerance_pos hd ε h).2.2.2.1
  unfold ceiling
  positivity

end Slices

open altAgy.W2

/-- A test for the frozen claim. The cofactor is the actual weight
with one stopped factor removed. Polynomial losses in the level,
the score and the length of the word are allowed. -/
def CrossingFamily (ε : ℝ) (h : 0 < ε) (k r : ℕ) (c : ℝ) : Prop :=
  ∀ N : ℕ, ∃ (j : ℕ) (_ : N ≤ j) (m : ℕ) (Q : Quadrature 2 m) (p : Par) (x : Instc 2)
      (w : Word 2 x.t) (η : D6.Sample (plan le_rfl Q ε h) p x)
      (a : D7.Cover (plan le_rfl Q ε h) p x) (θ : Fin x.t → Fin m)
      (γ : OptComp le_rfl Q ε h p x w) (l : P7.Occ x γ.1.1.2) (i : D6.Index 2 x.t),
    OK (plan le_rfl Q ε h).K ε p x ∧ x.t < x.P.S.card ∧
    x.P.live w ∧ maskBare x.P x.n x.T w ≠ 0 ∧ η.1 ∈ indepSets x.P.G x.P.S ∧
    degTotal (D8.uGrade γ.1.1.2) = k ∧ Aligned le_rfl Q ε h p x w η a θ γ ∧
    P2cx.Binary.Crosses (plan le_rfl Q ε h) p x w η ((P7.ordered x γ.1.1.2).get l) i j ∧
    c * ceiling le_rfl Q ε h p x w η a ≤
      (D8.zGrade γ.1.1.2 : ℝ) ^ r * ‖P2cx.Binary.cofactor le_rfl Q ε h p x w η a θ γ l‖

theorem not_p3a_of_crossings (ε : ℝ) (h : 0 < ε) {k : ℕ} (hk : k < 4) (r : ℕ)
    (c : ℝ) (hc : 0 < c) (H : CrossingFamily ε h k r c) : ¬ P3a := by
  intro h3
  let τ := D0.tube (le_refl 2) ε h
  have hτ : 0 < τ := D0.tube_pos _ ε h
  have ht := tendsto_pow_const_div_const_pow_of_one_lt (r+1) (Real.one_lt_exp_iff.mpr hτ)
  have hp : 0 < c * τ ^ k / 2 := by positivity
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 (ht.eventually (eventually_lt_nhds hp))
  obtain ⟨j,hj,m,Q,p,x,w,η,a,θ,γ,l,i,hx,hn,hw,hm,hη,hk',ha,hcross,hco⟩ := H N
  obtain ⟨hz,hlink⟩ := P2cx.Binary.link_cost le_rfl Q ε h p x w η a θ γ l i j
    (P2cx.Binary.checks_crosses _ (P2cx.Binary.min_gap Q ε h) p x w η _ i j hcross)
  have hu := aligned_bound le_rfl Q ε h p x w η a θ h3 hx hn hw hm hη γ (hk'.symm ▸ hk) ha
  rw [hk'] at hu
  let z := D8.zGrade γ.1.1.2
  let M := ceiling le_rfl Q ε h p x w η a
  have hM : 0 < M := ceiling_pos le_rfl Q ε h p x w η a
  have hle : c * M ≤ (z : ℝ)^r * (2 * z * (M / τ^k / (Real.exp τ)^z)) :=
    hco.trans (mul_le_mul_of_nonneg_left (hlink.trans
      (mul_le_mul_of_nonneg_left hu (by positivity))) (by positivity))
  have hlt : (z : ℝ)^(r+1) / (Real.exp τ)^z < c * τ ^ k / 2 :=
    hN z (hj.trans ((Nat.le_succ _).trans hz))
  apply hle.not_gt
  calc
    _ = ((z : ℝ)^(r+1) / (Real.exp τ)^z) * (2 * M / τ^k) := by rw [pow_succ]; ring
    _ < c * τ^k / 2 * (2 * M / τ^k) := mul_lt_mul_of_pos_right hlt (by positivity)
    _ = _ := by have : τ ^ k ≠ 0 := by positivity
                field_simp

end CritFPTAS.CA1V2J.P16.P16K.P3acx
