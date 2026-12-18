import CriticalCounting.Walks.Prop31.FC.AOPaper
import CriticalCounting.Walks.Prop31.Sec8.HoloTube

/-!
# Sec8/HoloTD: Taylor data and the input package of the analytic observation (§8 rows)

Lane L8 (analytic inputs of §8). Paper (§7, "Checking the perturbation bounds", tex 583):

> Suppose each entry of a row is analytic on a tube of width `r` about the real box of its inputs
> and of the Taylor segments used below, bounded there by a polynomial, and that
> `B² ≥ c(|X|² + l²)` … each entry is constant in `Y` at `X = 0`, and the derivative of its slot
> mean there is `O(Cl)` in `X`, uniformly also in the complex parameters.

and (§8, tex 678): "For the first factor use centered offsets `z_i − z̄` at a moving mean."

* `constTD`: Taylor data with a constant neutral point `p ≡ n₀` (offsets `ξ_j = ζ_j − n₀_j`,
  directions `v_j = e_j`) — used for the chord rows (S8.7) and second-factor rows (S8.21);
* `meanTD`: Taylor data with the moving mean `p(ζ) = (E_l ζ_l) 𝟏` (offsets `ξ_j = ζ_j − E ζ`,
  `v_j = e_j`) — case (b) of B2 S7.3, used for the first-factor rows (S8.17);
* `AOIn lo hi r T U κ M κ0 C l`: every hypothesis of `FC.analytic_observation` that does not
  involve the operator data (`S`, `D`, `B`), with `V = 1`;
* `AOIn.pert`: `AOIn` + the operator data ⇒ the conclusion of `FC.analytic_observation`
  (a one-line application; it certifies that the package matches L7's interface).

## Deviations

None.
-/

noncomputable section

namespace CriticalCounting.Walks.Prop31.Sec8.Holo

open Complex Set CriticalCounting.Walks.Prop31.FC CriticalCounting.Nonlinear

variable {N : ℕ}

lemma eq_sum_single (x : Fin N → ℂ) : x = ∑ j, x j • (Pi.single j (1 : ℂ) : Fin N → ℂ) := by
  funext k; simp [Finset.sum_apply, Pi.single_apply]

lemma l1n_single (j : Fin N) : l1n (Pi.single j (1 : ℂ) : Fin N → ℂ) = 1 := by
  unfold l1n
  rw [Finset.sum_eq_single j (fun k _ hk => by simp [Pi.single_eq_of_ne hk])
    (fun h => absurd (Finset.mem_univ j) h)]
  simp

/-- Taylor data with a constant neutral point. -/
def constTD (lo hi : Fin N → ℝ) (r : ℝ) (n0 : Fin N → ℂ)
    (hn0 : n0 ∈ polyRect lo hi (r / 2)) : TaylorData lo hi r N where
  p := fun _ => n0
  hp := differentiable_const _
  hpR := fun _ _ => hn0
  ξ := fun j ζ => ζ j - n0 j
  v := fun j => Pi.single j 1
  hξ := fun ζ _ => eq_sum_single (ζ - n0)

lemma constTD_p (lo hi : Fin N → ℝ) (r : ℝ) (n0 : Fin N → ℂ)
    (hn0 : n0 ∈ polyRect lo hi (r / 2)) (ζ : Fin N → ℂ) : (constTD lo hi r n0 hn0).p ζ = n0 :=
  rfl

/-- The slot mean of a complex tuple. -/
def meanV (ζ : Fin N → ℂ) : ℂ := (N : ℂ)⁻¹ * ∑ l, ζ l

lemma mean_mem_Icc {a b : ℝ} (hN : 0 < N) {f : Fin N → ℝ} (hf : ∀ l, f l ∈ Icc a b) :
    (N : ℝ)⁻¹ * ∑ l, f l ∈ Icc a b := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h1 : ∑ _l : Fin N, a ≤ ∑ l, f l := Finset.sum_le_sum fun l _ => (hf l).1
  have h2 : ∑ l, f l ≤ ∑ _l : Fin N, b := Finset.sum_le_sum fun l _ => (hf l).2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1 h2
  constructor
  · rw [le_inv_mul_iff₀ hN']; linarith
  · rw [inv_mul_le_iff₀ hN']; linarith

lemma meanV_re (ζ : Fin N → ℂ) : (meanV ζ).re = (N : ℝ)⁻¹ * ∑ l, (ζ l).re := by
  rw [meanV, show ((N : ℂ)⁻¹) = (((N : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul,
    Complex.re_sum]

lemma meanV_im (ζ : Fin N → ℂ) : (meanV ζ).im = (N : ℝ)⁻¹ * ∑ l, (ζ l).im := by
  rw [meanV, show ((N : ℂ)⁻¹) = (((N : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.im_ofReal_mul,
    Complex.im_sum]

/-- Taylor data with the moving mean `p(ζ) = (E ζ) 𝟏` (box `[lo, hi]` in every coordinate). -/
def meanTD (hN : 0 < N) (lo hi : ℝ) (r : ℝ) :
    TaylorData (fun _ : Fin N => lo) (fun _ => hi) r N where
  p := fun ζ _ => meanV ζ
  hp := by
    rw [differentiable_pi]
    intro _
    unfold meanV
    fun_prop
  hpR := fun ζ hζ l => by
    refine ⟨?_, ?_⟩
    · rw [meanV_re]; exact mean_mem_Icc hN fun l => (hζ l).1
    · rw [meanV_im]; exact mean_mem_Icc hN fun l => (hζ l).2
  ξ := fun j ζ => ζ j - meanV ζ
  v := fun j => Pi.single j 1
  hξ := fun ζ _ => eq_sum_single (ζ - fun _ => meanV ζ)

lemma meanTD_p (hN : 0 < N) (lo hi r : ℝ) (ζ : Fin N → ℂ) :
    (meanTD hN lo hi r).p ζ = fun _ => meanV ζ := rfl

/-- **Input package of the analytic observation** (all hypotheses of
`FC.analytic_observation` except the operator data `S`, `D`, `B`; `V = 1`). -/
structure AOIn (lo hi : Fin N → ℝ) (r : ℝ) {n : ℕ} (T : TaylorData lo hi r n)
    (U : Set (Fin N → ℂ)) {d : ℕ} (κ : Fin d → (Fin N → ℂ) → ℂ) (M : ℝ) (κ0 : Fin d → ℂ)
    (C l : ℝ) : Prop where
  hr : 0 < r
  hU : IsOpen U
  hRU : polyRect lo hi r ⊆ U
  hκ : ∀ i, AnalyticOnNhd ℂ (κ i) U
  hM : ∀ i, ∀ ζ ∈ polyRect lo hi r, ‖κ i ζ‖ ≤ M
  h0 : ∀ i, ∀ ζ ∈ polyRect lo hi (r / 2), κ i (T.p ζ) = κ0 i
  hV : ∀ j, l1n (T.v j) ≤ 1
  hC : 0 ≤ C
  hl : 0 ≤ l
  hH1 : ∀ j, ∀ ζ ∈ polyBdry lo hi (r / 2),
    ‖T.c (fun y => (d : ℂ)⁻¹ * ∑ i, κ i y) j ζ‖ ≤ C * l

/-- `AOIn` feeds `FC.analytic_observation` (with `V = 1`). -/
theorem AOIn.pert {ι : Type*} [Fintype ι] [DecidableEq ι] (S : LiftSetting ι N) {r : ℝ}
    (hρr : S.ρ = r / 2) {n d : ℕ} (hd : 0 < d) {T : TaylorData S.lo S.hi r n}
    {U : Set (Fin N → ℂ)} {κ : Fin d → (Fin N → ℂ) → ℂ} {M : ℝ} {κ0 : Fin d → ℂ} {C l : ℝ}
    (h : AOIn S.lo S.hi r T U κ M κ0 C l)
    (bB : ι → ℝ) {cB : ℝ} (hcB : 0 < cB)
    (hB : ∀ a j, cB * ‖T.ξ j (fun l => (S.z l a : ℂ))‖ ≤ bB a) (hBl : ∀ a, cB * l ≤ bB a)
    (D : EuclideanSpace ℂ ι → ℝ) (hD0 : ∀ u, 0 ≤ D u)
    (hD : ∀ j u, ‖(S.lift (T.ξ j) - S.diag (T.ξ j)) u‖ ≤ D u ∧
      ‖ContinuousLinearMap.adjoint (S.lift (T.ξ j) - S.diag (T.ξ j)) u‖ ≤ D u) :
    (∀ i u, ‖(S.lift (κ i) - S.diag (κ i)) u‖ +
        ‖ContinuousLinearMap.adjoint (S.lift (κ i) - S.diag (κ i)) u‖ ≤
        aoConst n (K0 S.lo S.hi S.ρ) (K1 S.lo S.hi S.ρ) 1 M r C cB *
          (D u + S.γ * ‖diagCLM (fun a => (bB a : ℂ)) u‖)) ∧
    (∀ u v, ‖inner ℂ v (((d : ℂ)⁻¹ • ∑ i, (S.lift (κ i) - S.diag (κ i))) u)‖ ≤
        aoConst n (K0 S.lo S.hi S.ρ) (K1 S.lo S.hi S.ρ) 1 M r C cB *
          (D v * D u + ‖diagCLM (fun a => (bB a : ℂ)) v‖ * D u +
            D v * ‖diagCLM (fun a => (bB a : ℂ)) u‖ +
            S.γ * ‖diagCLM (fun a => (bB a : ℂ)) v‖ * ‖diagCLM (fun a => (bB a : ℂ)) u‖)) :=
  analytic_observation S hρr hd T h.hU h.hRU κ h.hκ h.hM κ0 h.h0 zero_le_one h.hV h.hC h.hl
    h.hH1 bB hcB hB hBl D hD0 hD

end CriticalCounting.Walks.Prop31.Sec8.Holo
