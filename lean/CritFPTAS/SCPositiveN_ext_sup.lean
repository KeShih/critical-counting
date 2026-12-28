import CritFPTAS.SCPositiveBasic

/-!
# SC-POSITIVE node `[EXT-SUP]` (sorry-free)

Design report: `formalization/reports/SCPOSITIVE-design.md` §5. Proves `ext_sup_proof : PosExtSupStmt d`.
Source (positive.md §2): "Use equality in (F4) recursively, with zero at missing and repeated heads.
Call the initial value `u_a`. These numbers are uniformly bounded by the constant supersolution … Then
`u+cu³ ≤ C b_head+(Nu^q)^{1/q}` by forgetting the exclusions of the first step."

Proof: (1) `cubInv` facts: `cubInv c Y + c·cubInv c Y³ = Y` for `Y ≥ 0` (intermediate value
theorem; `z ↦ z + cz³` is strictly increasing), monotonicity, and `cubInv c Y ≤ w` when
`Y ≤ w + cw³`; (2) `extUN` is monotone in the fuel and antitone in the history ("forgetting
exclusions" increases the value); (3) along a path (the head's predecessor adjacent, so at most `d`
children) the values are at most `U₀ = C₄/c + 1` (`c U₀³ ≥ c U₀ ≥ C₄`); (4) at a dart `x → y` the
equality `u + cu³ = C₄b(y) + (d^{-1}Σ_{w∼y, w∉{y,x}} u[w,y,x]^q)^{1/q}` and `u[w,y,x] ≤ u[w,y]`
give `IsDartSuper`.

Reused: `CritFPTAS.IntersectionBound.nbr`, `mem_nbr`; Mathlib `intermediate_value_Icc`,
`csSup_Icc`, `csSup_le`, `csSup_le_csSup`, `Real.rpow_le_rpow`, `Real.rpow_rpow_inv`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCPositive

open Finset

section cub

lemma cub_strictMono {c : ℝ} (hc : 0 < c) {z w : ℝ} (hz : 0 ≤ z) (hzw : z < w) :
    z + c * z ^ 3 < w + c * w ^ 3 := by
  have : z ^ 3 ≤ w ^ 3 := pow_le_pow_left₀ hz hzw.le 3
  nlinarith [mul_le_mul_of_nonneg_left this hc.le]

/-- `cubInv c Y + c (cubInv c Y)³ = Y` for `Y ≥ 0` ("equality in (F4)"). -/
lemma cubInv_spec {c : ℝ} (hc : 0 < c) {Y : ℝ} (hY : 0 ≤ Y) :
    cubInv c Y + c * cubInv c Y ^ 3 = Y := by
  have hcont : ContinuousOn (fun z : ℝ => z + c * z ^ 3) (Set.Icc 0 Y) := by fun_prop
  have hmem : Y ∈ Set.Icc ((fun z : ℝ => z + c * z ^ 3) 0) ((fun z : ℝ => z + c * z ^ 3) Y) := by
    simp only [Set.mem_Icc]
    constructor <;> nlinarith [pow_nonneg hY 3]
  obtain ⟨z₀, hz₀, hz₀Y⟩ := intermediate_value_Icc hY hcont hmem
  simp only at hz₀Y
  have hS : {z : ℝ | 0 ≤ z ∧ z + c * z ^ 3 ≤ Y} = Set.Icc 0 z₀ := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · rintro ⟨hz, hzY⟩
      refine ⟨hz, ?_⟩
      by_contra hlt; push Not at hlt
      have := cub_strictMono hc hz₀.1 hlt
      linarith
    · rintro ⟨hz, hzz⟩
      refine ⟨hz, ?_⟩
      rcases hzz.lt_or_eq with h | h
      · have := cub_strictMono hc hz h; linarith
      · rw [h]; linarith
  unfold cubInv
  rw [hS, csSup_Icc hz₀.1]
  exact hz₀Y

lemma cubInv_mono {c : ℝ} (hc : 0 < c) {Y Y' : ℝ} (hY : 0 ≤ Y) (h : Y ≤ Y') :
    cubInv c Y ≤ cubInv c Y' := by
  unfold cubInv
  have hbdd : BddAbove {z : ℝ | 0 ≤ z ∧ z + c * z ^ 3 ≤ Y'} := by
    refine ⟨Y', fun z hz => ?_⟩
    have := pow_nonneg hz.1 3
    nlinarith [hz.2, mul_nonneg hc.le this]
  have hne : ({z : ℝ | 0 ≤ z ∧ z + c * z ^ 3 ≤ Y} : Set ℝ).Nonempty :=
    ⟨0, by simp only [Set.mem_ofPred_eq]; exact ⟨le_refl 0, by simpa using hY⟩⟩
  exact csSup_le_csSup hbdd hne fun z hz => ⟨hz.1, hz.2.trans h⟩

lemma cubInv_le {c : ℝ} (hc : 0 < c) {Y w : ℝ} (hw : 0 ≤ w) (hY : 0 ≤ Y)
    (h : Y ≤ w + c * w ^ 3) : cubInv c Y ≤ w := by
  unfold cubInv
  have hne : ({z : ℝ | 0 ≤ z ∧ z + c * z ^ 3 ≤ Y} : Set ℝ).Nonempty :=
    ⟨0, by simp only [Set.mem_ofPred_eq]; exact ⟨le_refl 0, by simpa using hY⟩⟩
  refine csSup_le hne fun z hz => ?_
  by_contra hlt; push Not at hlt
  have := cub_strictMono hc hw hlt
  linarith [hz.2]

end cub

section ext

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
variable {q c C₄ : ℝ} {b : V → ℝ}

lemma extArg_nonneg (hC₄ : 0 ≤ C₄) (hb0 : ∀ x, 0 ≤ b x) (v : V) (S : Finset V) (F : V → ℝ)
    (hF : ∀ w, 0 ≤ F w) :
    0 ≤ C₄ * b v + ((d : ℝ)⁻¹ * ∑ w ∈ S, F w ^ q) ^ (1 / q) :=
  add_nonneg (mul_nonneg hC₄ (hb0 v)) (Real.rpow_nonneg (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg d))
    (Finset.sum_nonneg fun w _ => Real.rpow_nonneg (hF w) _)) _)

/-- Monotonicity in the fuel. -/
lemma extUN_mono_fuel (hc : 0 < c) (hq : 0 < q) (hC₄ : 0 ≤ C₄) (hb0 : ∀ x, 0 ≤ b x) :
    ∀ (n m : ℕ) (l : List V), n ≤ m → extUN G d q c C₄ b n l ≤ extUN G d q c C₄ b m l := by
  intro n
  induction n with
  | zero => intro m l _; simp only [extUN]; exact extUN_nonneg G d q c C₄ b m l
  | succ n ih =>
    intro m l hnm
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rcases l with _ | ⟨v, hist⟩
    · simp [extUN]
    · simp only [extUN]
      refine cubInv_mono hc (extArg_nonneg d hC₄ hb0 v _ _ fun w => extUN_nonneg G d q c C₄ b n _) ?_
      refine add_le_add le_rfl (Real.rpow_le_rpow ?_ (mul_le_mul_of_nonneg_left ?_
        (inv_nonneg.2 (Nat.cast_nonneg d))) (by positivity))
      · exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg d))
          (Finset.sum_nonneg fun w _ => Real.rpow_nonneg (extUN_nonneg G d q c C₄ b n _) _)
      · exact Finset.sum_le_sum fun w _ => Real.rpow_le_rpow (extUN_nonneg G d q c C₄ b n _)
          (ih m' _ (by omega)) hq.le

/-- Antitone in the history ("forgetting exclusions" increases the value). -/
lemma extUN_anti_hist (hc : 0 < c) (hq : 0 < q) (hC₄ : 0 ≤ C₄) (hb0 : ∀ x, 0 ≤ b x) :
    ∀ (n : ℕ) (v : V) (hist hist' : List V), (∀ y ∈ hist, y ∈ hist') →
      extUN G d q c C₄ b n (v :: hist') ≤ extUN G d q c C₄ b n (v :: hist) := by
  intro n
  induction n with
  | zero => intro v hist hist' _; simp [extUN]
  | succ n ih =>
    intro v hist hist' hsub
    simp only [extUN]
    refine cubInv_mono hc (extArg_nonneg d hC₄ hb0 v _ _ fun w => extUN_nonneg G d q c C₄ b n _) ?_
    refine add_le_add le_rfl (Real.rpow_le_rpow ?_ (mul_le_mul_of_nonneg_left ?_
      (inv_nonneg.2 (Nat.cast_nonneg d))) (by positivity))
    · exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg d))
        (Finset.sum_nonneg fun w _ => Real.rpow_nonneg (extUN_nonneg G d q c C₄ b n _) _)
    · calc ∑ w ∈ (G.neighborFinset v).filter (fun w => w ∉ v :: hist'),
            extUN G d q c C₄ b n (w :: v :: hist') ^ q
          ≤ ∑ w ∈ (G.neighborFinset v).filter (fun w => w ∉ v :: hist'),
              extUN G d q c C₄ b n (w :: v :: hist) ^ q :=
            Finset.sum_le_sum fun w _ => Real.rpow_le_rpow (extUN_nonneg G d q c C₄ b n _)
              (ih w (v :: hist) (v :: hist') (fun y hy => by
                rcases List.mem_cons.1 hy with h | h
                · exact h ▸ List.mem_cons_self
                · exact List.mem_cons_of_mem _ (hsub y h))) hq.le
        _ ≤ ∑ w ∈ (G.neighborFinset v).filter (fun w => w ∉ v :: hist),
              extUN G d q c C₄ b n (w :: v :: hist) ^ q := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun w _ _ =>
              Real.rpow_nonneg (extUN_nonneg G d q c C₄ b n _) _
            intro w hw
            rw [Finset.mem_filter] at hw ⊢
            refine ⟨hw.1, fun hmem => hw.2 ?_⟩
            rcases List.mem_cons.1 hmem with h | h
            · exact h ▸ List.mem_cons_self
            · exact List.mem_cons_of_mem _ (hsub w h)

/-- The constant supersolution `U₀ = C₄/c + 1` along paths (at most `d` children). -/
lemma extUN_le_U0 (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (hc : 0 < c) (hq : 0 < q)
    (hC₄ : 0 ≤ C₄) (hb : ∀ x, 0 ≤ b x ∧ b x ≤ 1) :
    ∀ (n : ℕ) (v w : V) (hist : List V), G.Adj w v →
      extUN G d q c C₄ b n (v :: w :: hist) ≤ C₄ / c + 1 := by
  have hb0 : ∀ x, 0 ≤ b x := fun x => (hb x).1
  have hU0 : 0 ≤ C₄ / c + 1 := by positivity
  intro n
  induction n with
  | zero => intro v w hist _; simp only [extUN]; exact hU0
  | succ n ih =>
    intro v w hist hwv
    simp only [extUN]
    refine cubInv_le hc hU0 (extArg_nonneg d hC₄ hb0 v _ _ fun w => extUN_nonneg G d q c C₄ b n _) ?_
    set U₀ := C₄ / c + 1 with hU₀
    have hS : ((G.neighborFinset v).filter (fun w' => w' ∉ v :: w :: hist)).card ≤ d := by
      have hsub : (G.neighborFinset v).filter (fun w' => w' ∉ v :: w :: hist) ⊆
          (G.neighborFinset v).erase w := by
        intro w' hw'
        rw [Finset.mem_filter] at hw'
        refine Finset.mem_erase.2 ⟨fun h => hw'.2 (h ▸ List.mem_cons_of_mem _ List.mem_cons_self),
          hw'.1⟩
      have hw : w ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset _ _ _).2 hwv.symm
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hw, SimpleGraph.card_neighborFinset_eq_degree] at this
      have := hdeg v
      omega
    have hterm : ∀ w' ∈ (G.neighborFinset v).filter (fun w' => w' ∉ v :: w :: hist),
        extUN G d q c C₄ b n (w' :: v :: w :: hist) ^ q ≤ U₀ ^ q := by
      intro w' hw'
      have hadj : G.Adj v w' := (SimpleGraph.mem_neighborFinset _ _ _).1 (Finset.mem_filter.1 hw').1
      exact Real.rpow_le_rpow (extUN_nonneg G d q c C₄ b n _) (ih w' v (w :: hist) hadj) hq.le
    have hsum : (d : ℝ)⁻¹ * ∑ w' ∈ (G.neighborFinset v).filter (fun w' => w' ∉ v :: w :: hist),
        extUN G d q c C₄ b n (w' :: v :: w :: hist) ^ q ≤ U₀ ^ q := by
      have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
      have h1 := Finset.sum_le_sum hterm
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      have h2 : (((G.neighborFinset v).filter (fun w' => w' ∉ v :: w :: hist)).card : ℝ) * U₀ ^ q ≤
          (d : ℝ) * U₀ ^ q :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hS) (Real.rpow_nonneg hU0 _)
      rw [inv_mul_le_iff₀ hd0]
      linarith
    have hroot : ((d : ℝ)⁻¹ * ∑ w' ∈ (G.neighborFinset v).filter (fun w' => w' ∉ v :: w :: hist),
        extUN G d q c C₄ b n (w' :: v :: w :: hist) ^ q) ^ (1 / q) ≤ U₀ := by
      calc ((d : ℝ)⁻¹ * ∑ w' ∈ (G.neighborFinset v).filter (fun w' => w' ∉ v :: w :: hist),
            extUN G d q c C₄ b n (w' :: v :: w :: hist) ^ q) ^ (1 / q)
          ≤ (U₀ ^ q) ^ (1 / q) := Real.rpow_le_rpow (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg d))
              (Finset.sum_nonneg fun w' _ => Real.rpow_nonneg (extUN_nonneg G d q c C₄ b n _) _))
              hsum (by positivity)
        _ = U₀ := by rw [one_div, Real.rpow_rpow_inv hU0 hq.ne']
    have hcU : C₄ ≤ c * U₀ ^ 3 := by
      have hC0 : 0 ≤ C₄ / c := by positivity
      have h1 : 1 ≤ U₀ := by rw [hU₀]; linarith
      have h3 : U₀ ≤ U₀ ^ 3 := by
        nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ U₀) (by linarith : (0 : ℝ) ≤ U₀ - 1))
          (by linarith : (0 : ℝ) ≤ U₀ + 1)]
      have h4 : c * U₀ = C₄ + c := by rw [hU₀]; field_simp
      nlinarith [mul_le_mul_of_nonneg_left h3 hc.le]
    have hbv : C₄ * b v ≤ C₄ := by nlinarith [(hb v).2, hb0 v]
    linarith

end ext

/-- **[EXT-SUP]** (positive.md §2, quoted in the module docstring). -/
theorem ext_sup_proof {d : ℕ} (hd : 2 ≤ d) : PosExtSupStmt d := by
  intro q c C₄ hq1 hq2 hc hC₄
  have hq : 0 < q := by linarith
  refine ⟨C₄ / c + 1, by positivity, fun V _ _ G _ hdeg b hb => ?_⟩
  have hb0 : ∀ x, 0 ≤ b x := fun x => (hb x).1
  -- the fuel at a dart
  have hfuel : ∀ x y : V, G.Adj x y →
      extDart G d q c C₄ b x y = extUN G d q c C₄ b (Fintype.card V - 2 + 1) [y, x] := by
    intro x y hxy
    have h2 : 2 ≤ Fintype.card V := by
      have : ({x, y} : Finset V).card = 2 := Finset.card_pair hxy.ne
      rw [← this]; exact Finset.card_le_univ _
    unfold extDart extU
    congr 1
    simp only [List.length_cons, List.length_nil]
    omega
  refine ⟨fun x y hxy => ⟨extDart_nonneg G d q c C₄ b x y, ?_⟩, fun x y hxy => ?_⟩
  · rw [hfuel x y hxy]
    exact extUN_le_U0 G d (by omega) hdeg hc hq hC₄ hb _ y x [] hxy
  · -- the dart inequality
    set n := Fintype.card V - 2 with hn
    rw [hfuel x y hxy]
    simp only [extUN]
    have hY := extArg_nonneg (q := q) d hC₄ hb0 y ((G.neighborFinset y).filter (fun w => w ∉ [y, x]))
      (fun w => extUN G d q c C₄ b n [w, y, x]) (fun w => extUN_nonneg G d q c C₄ b n _)
    rw [cubInv_spec hc hY]
    refine add_le_add le_rfl (Real.rpow_le_rpow ?_ ?_ (by positivity))
    · exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg d))
        (Finset.sum_nonneg fun w _ => Real.rpow_nonneg (extUN_nonneg G d q c C₄ b n _) _)
    · unfold SCGen.nbAvg
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Nat.cast_nonneg d))
      calc ∑ w ∈ (G.neighborFinset y).filter (fun w => w ∉ [y, x]),
            extUN G d q c C₄ b n [w, y, x] ^ q
          ≤ ∑ w ∈ (G.neighborFinset y).filter (fun w => w ∉ [y, x]),
              extDart G d q c C₄ b y w ^ q := by
            refine Finset.sum_le_sum fun w hw => Real.rpow_le_rpow (extUN_nonneg G d q c C₄ b n _)
              ?_ hq.le
            have hyw : G.Adj y w := (SimpleGraph.mem_neighborFinset _ _ _).1 (Finset.mem_filter.1 hw).1
            rw [hfuel y w hyw]
            calc extUN G d q c C₄ b n [w, y, x]
                ≤ extUN G d q c C₄ b n [w, y] :=
                  extUN_anti_hist G d hc hq hC₄ hb0 n w [y] [y, x] (fun z hz => by simp_all)
              _ ≤ extUN G d q c C₄ b (n + 1) [w, y] :=
                  extUN_mono_fuel G d hc hq hC₄ hb0 n (n + 1) _ (Nat.le_succ n)
        _ ≤ ∑ w ∈ CritFPTAS.IntersectionBound.nbr G x y, extDart G d q c C₄ b y w ^ q := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun w _ _ =>
              Real.rpow_nonneg (extDart_nonneg G d q c C₄ b y w) _
            intro w hw
            rw [Finset.mem_filter] at hw
            rw [CritFPTAS.IntersectionBound.mem_nbr]
            refine ⟨(SimpleGraph.mem_neighborFinset _ _ _).1 hw.1, fun h => hw.2 ?_⟩
            simp [h]

end CritFPTAS.SCPositive
