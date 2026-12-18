import CriticalCounting.Walks.Prop31.Sec8.ChordT

/-!
# Sec8/Unroll: unrolling the chord recursion and Cauchy–Schwarz (B3 S8.19, S8.25)

Lane L8. Paper (§8, proof of Lemma 8.1, "Summation", tex 679–680):

> Unroll the exact chord recursion to each stop and test against a unit vector. Commute the first
> product onto `u`, leave the bounded terminal difference in the middle and put the adjoint second
> product on the test. Cauchy–Schwarz and (eq:event) multiply the first-product square by at most
> `P (h_j/a)^{2σ_1}`.

Formalization. Products along a path are lifts of the **path symbol** `pathSym K v x`
(the pointwise product of the row symbols `K (v·x_{<k}) x_k`), so commutation and adjoints are
those of single lifts. The unrolling is L4's `duality` (`⟨X_v, Z_v⟩ = E ⟨X_σ, Z_σ⟩` for the
adjoint forward process `X`). With the factorization `K^{ch}_i = K^*_i Q_i` of the chord
coefficient into a first factor `K^*` and a second factor `Q` (S8.19, pointwise; then
`K̃^{ch} = K̃^* Q̃` by multiplicativity of the lift):

* `pathSym`, `pathSym_append`, `pathSym_mul`, `fwdProc` (the adjoint product process);
* `tE_cs` (Cauchy–Schwarz for path expectations);
* `unroll_pair`: at a terminal node, `Re⟨X_ω, Z_ω⟩ ≤ (2+2β) ‖F2_ω‖ ‖F1_ω‖` where
  `F1_ω = (∏ K̃^{*,s}) u` (first product, given sign) and `F2_ω = (∏ Q̃^{¬s}) w` (adjoint second
  product);
* **`unroll_bound` (S8.25)**: if every nonzero stop is a target stop (`tgt = 1`) or a cutoff
  (`ct = 1`), and the second product obeys `E[tgt ‖F2‖²] ≤ S2 ‖w‖²` for every `w`, then
  `‖U u‖² ≤ 2(2+2β)² (S2 · E[tgt ‖F1‖²] + C'_ch E[ct] ‖u‖²)`.

(Following the review note on S8.25, a terminal row of `D^{(j)}`-type contributes `Z = 0`, so it
needs no class; a target or cutoff terminal is counted in the class it is assigned to.)
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Real
open CriticalCounting CriticalCounting.AngularLoss

namespace CriticalCounting.Walks.Prop31.Sec8

open Transport

variable {d : ℕ} {ι : Type} [Fintype ι] {w : ι → ℝ}

/-! ### Path symbols -/

/-- The path symbol from `y` along the slots `x`: `Π_k K(y·x_{<k}, x_k)`. -/
def pathSym (K : Word d → Fin d → ι → ℝ) : Word d → List (Fin d) → ι → ℝ
  | _, [] => 1
  | y, i :: x => K y i * pathSym K (y ++ [i]) x

lemma pathSym_append (K : Word d → Fin d → ι → ℝ) :
    ∀ (x : List (Fin d)) (y : Word d) (i : Fin d),
      pathSym K y (x ++ [i]) = pathSym K y x * K (y ++ x) i
  | [], y, i => by simp [pathSym]
  | j :: x, y, i => by
    simp only [List.cons_append, pathSym]
    rw [pathSym_append K x (y ++ [j]) i]
    simp [mul_assoc]

lemma pathSym_mul {K K1 K2 : Word d → Fin d → ι → ℝ} (h : ∀ y i, K y i = K1 y i * K2 y i) :
    ∀ (x : List (Fin d)) (y : Word d), pathSym K y x = pathSym K1 y x * pathSym K2 y x
  | [], y => by simp [pathSym]
  | j :: x, y => by
    simp only [pathSym]
    rw [pathSym_mul h x (y ++ [j]), h]
    ring

/-- The adjoint forward process `X_y = Λ.Lr σ (pathSym K v (y - v)) w`. -/
def fwdProc (Λ : LiftSys ι w) (σ : Bool) (K : Word d → Fin d → ι → ℝ) (v : Word d)
    (w0 : ι → ℂ) (y : Word d) : ι → ℂ :=
  Λ.Lr σ (pathSym K v (y.drop v.length)) w0

lemma fwdProc_root (Λ : LiftSys ι w) (σ : Bool) (K : Word d → Fin d → ι → ℝ) (v : Word d)
    (w0 : ι → ℂ) : fwdProc Λ σ K v w0 v = w0 := by
  simp only [fwdProc, List.drop_length, pathSym, LiftSys.Lr]
  have : cx (1 : ι → ℝ) = 1 := by funext x; simp [cx]
  rw [this, Λ.map_one]; rfl

lemma fwdProc_child (Λ : LiftSys ι w) (σ : Bool) (K : Word d → Fin d → ι → ℝ) (v x : Word d)
    (i : Fin d) (w0 : ι → ℂ) :
    fwdProc Λ σ K v w0 (v ++ x ++ [i]) = Λ.Lr σ (K (v ++ x) i) (fwdProc Λ σ K v w0 (v ++ x)) := by
  simp only [fwdProc, List.append_assoc, List.drop_left, LiftSys.Lr]
  rw [pathSym_append]
  have : cx (pathSym K v x * K (v ++ x) i) = cx (pathSym K v x) * cx (K (v ++ x) i) := by
    funext y; simp [cx]
  rw [this, Λ.mul_apply, Λ.comm_apply]

/-! ### Cauchy–Schwarz for path expectations -/

lemma le_sqrt_mul_of_forall {X A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ t : ℝ, 0 < t → X ≤ (t * A + B / t) / 2) : X ≤ √A * √B := by
  rcases eq_or_lt_of_le hA with hA0 | hApos
  · -- A = 0: X ≤ B/(2t) for all t
    by_contra hX
    push Not at hX
    rw [← hA0, Real.sqrt_zero, zero_mul] at hX
    have := h ((B + 1) / X) (by positivity)
    rw [← hA0, mul_zero, zero_add, div_div_eq_mul_div] at this
    have h2 : B * X / (B + 1) / 2 < X := by
      rw [div_div, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  · rcases eq_or_lt_of_le hB with hB0 | hBpos
    · by_contra hX
      push Not at hX
      rw [← hB0, Real.sqrt_zero, mul_zero] at hX
      have := h (X / (A + 1)) (by positivity)
      rw [← hB0, zero_div, add_zero] at this
      have h2 : X / (A + 1) * A / 2 < X := by
        rw [div_mul_eq_mul_div, div_div, div_lt_iff₀ (by positivity)]
        nlinarith
      linarith
    · have hsA := Real.sqrt_pos.mpr hApos
      have hsB := Real.sqrt_pos.mpr hBpos
      have := h (√B / √A) (div_pos hsB hsA)
      have e1 : √B / √A * A = √A * √B := by
        calc √B / √A * A = √B / √A * (√A * √A) := by rw [Real.mul_self_sqrt hA]
          _ = √A * √B := by rw [div_mul_eq_mul_div, div_eq_iff hsA.ne']; ring
      have e2 : B / (√B / √A) = √A * √B := by
        calc B / (√B / √A) = (√B * √B) / (√B / √A) := by rw [Real.mul_self_sqrt hB]
          _ = √A * √B := by rw [div_div_eq_mul_div, div_eq_iff hsB.ne']; ring
      rw [e1, e2] at this
      linarith

/-- Cauchy–Schwarz for `tE`. -/
lemma tE_cs (stop : Word d → Bool) {f g : Word d → ℝ} (hf : ∀ y, 0 ≤ f y) (hg : ∀ y, 0 ≤ g y)
    (v : Word d) (n : ℕ) :
    tE stop (fun y => f y * g y) v n ≤
      √(tE stop (fun y => f y ^ 2) v n) * √(tE stop (fun y => g y ^ 2) v n) := by
  apply le_sqrt_mul_of_forall (tE_nonneg' _ (fun y => sq_nonneg _) _ _)
    (tE_nonneg' _ (fun y => sq_nonneg _) _ _)
  intro t ht
  have hpt : ∀ y, f y * g y ≤ (t * f y ^ 2 + g y ^ 2 / t) / 2 := by
    intro y
    have : 0 ≤ (t * f y - g y) ^ 2 / t := div_nonneg (sq_nonneg _) ht.le
    have e : (t * f y - g y) ^ 2 / t = t * f y ^ 2 - 2 * (f y * g y) + g y ^ 2 / t := by
      field_simp; ring
    linarith
  calc tE stop (fun y => f y * g y) v n
      ≤ tE stop (fun y => (t * f y ^ 2 + g y ^ 2 / t) / 2) v n :=
        tE_mono _ fun x _ _ => hpt _
    _ = (t * tE stop (fun y => f y ^ 2) v n + tE stop (fun y => g y ^ 2) v n / t) / 2 := by
        have e : (fun y => (t * f y ^ 2 + g y ^ 2 / t) / 2) =
            fun y => (1 / 2 * t) * f y ^ 2 + (1 / (2 * t)) * g y ^ 2 := by
          funext y; field_simp
        rw [e, tE_add, tE_mul_left, tE_mul_left]
        field_simp

/-! ### Unrolling the chord recursion -/

variable {P : CmpData d ι}

/-- The chord rows of either sign satisfy the hypotheses of Lemma 7.1 (rows and car). -/
lemma chord_RHyp (hd : 2 ≤ d) (hw : ∀ x, 0 ≤ w x) (Λ : LiftSys ι w) (s : Bool)
    (H : CmpHyp P) {β γJ Cp γ : ℝ}
    (h1 : TrialSub Λ P.Y1 β) (h2 : TrialSub Λ P.Y2 β) (hJ : TrialSub Λ P.J γJ)
    (hAO : ∀ p, P.stop p = false → PertHyp w Cp γ (chordR hw Λ s P p))
    (hγ0 : 0 ≤ γ) (hγ : (2 * (2 * (d : ℝ) + 1)) ^ 2 * (d * β ^ 2 + γJ ^ 2) ≤ γ ^ 2)
    (v : Word d) (n : ℕ) :
    RHyp w (max (CCh d) Cp) (cCh d) γ P.stop (chordR hw Λ s P) v n :=
  (chord_THyp hd hw Λ s H h1 h2 hJ hAO hγ0 hγ 0 v n).toRHyp

/-- The terminal pairing after factorization. With `K^{ch} = K^* Q` pointwise and
`X = (∏ K̃^{ch,¬s}) w`, `Re⟨X_ω, Z_ω⟩ ≤ (2+2β) ‖(∏ Q̃^{¬s}) w‖ ‖(∏ K̃^{*,s}) u‖`. -/
theorem unroll_pair (hw : ∀ x, 0 ≤ w x) (Λ : LiftSys ι w) (s : Bool) (H : CmpHyp P) {β : ℝ}
    (hβ : 0 ≤ β) (h1 : TrialSub Λ P.Y1 β) (h2 : TrialSub Λ P.Y2 β)
    {Kst Q : Word d → Fin d → ι → ℝ} (hfac : ∀ y i, P.Kch y i = Kst y i * Q y i)
    (v : Word d) (u w0 : ι → ℂ) (ω : Word d) :
    (ip w (fwdProc Λ (!s) P.Kch v w0 ω) (Zc Λ s P u ω)).re ≤
      (2 + 2 * β) * nrm w (fwdProc Λ (!s) Q v w0 ω) * nrm w (fwdProc Λ s Kst v u ω) := by
  have hX : fwdProc Λ (!s) P.Kch v w0 ω =
      Λ.Lr (!s) (pathSym Kst v (ω.drop v.length)) (fwdProc Λ (!s) Q v w0 ω) := by
    simp only [fwdProc, LiftSys.Lr]
    rw [pathSym_mul hfac]
    have : cx (pathSym Kst v (ω.drop v.length) * pathSym Q v (ω.drop v.length)) =
        cx (pathSym Kst v (ω.drop v.length)) * cx (pathSym Q v (ω.drop v.length)) := by
      funext y; simp [cx]
    rw [this, Λ.mul_apply]
  have hZ : Λ.Lr s (pathSym Kst v (ω.drop v.length)) (Zc Λ s P u ω) =
      Zc Λ s P (fwdProc Λ s Kst v u ω) ω := by
    simp only [Zc, fwdProc, map_smul, LinearMap.sub_apply, map_sub, LiftSys.Lr]
    rw [Λ.comm_apply s (cx (pathSym Kst v (ω.drop v.length))) (cx (P.Y2 ω)),
      Λ.comm_apply s (cx (pathSym Kst v (ω.drop v.length))) (cx (P.Y1 ω))]
  rw [hX]
  have hadj := Λ.Lr_adj (!s) (pathSym Kst v (ω.drop v.length)) (fwdProc Λ (!s) Q v w0 ω)
    (Zc Λ s P u ω)
  rw [Bool.not_not] at hadj
  rw [hadj, hZ]
  have hb := Zc_nsq_le hw Λ s H hβ h1 h2 (fwdProc Λ s Kst v u ω) ω
  have hn : nrm w (Zc Λ s P (fwdProc Λ s Kst v u ω) ω) ≤
      (2 + 2 * β) * nrm w (fwdProc Λ s Kst v u ω) := by
    have h0 : 0 ≤ (2 + 2 * β) * nrm w (fwdProc Λ s Kst v u ω) :=
      mul_nonneg (by linarith) (nrm_nonneg _)
    rw [← Real.sqrt_sq h0, mul_pow, nrm_sq hw]
    exact Real.sqrt_le_sqrt hb
  calc (ip w (fwdProc Λ (!s) Q v w0 ω) (Zc Λ s P (fwdProc Λ s Kst v u ω) ω)).re
      ≤ nrm w (fwdProc Λ (!s) Q v w0 ω) * nrm w (Zc Λ s P (fwdProc Λ s Kst v u ω) ω) :=
        re_ip_le hw _ _
    _ ≤ nrm w (fwdProc Λ (!s) Q v w0 ω) * ((2 + 2 * β) * nrm w (fwdProc Λ s Kst v u ω)) :=
        mul_le_mul_of_nonneg_left hn (nrm_nonneg _)
    _ = _ := by ring

/-- `nrm w u = √(nsq w u)` squared forms used below. -/
lemma nrm_mul_nrm_le_of {a b : ι → ℂ} : nrm w a * nrm w b = √(nsq w a) * √(nsq w b) := rfl

/-- **S8.25 (unrolled chord recursion and Cauchy–Schwarz).** Let every nonzero stop be a target
stop (`tgt = 1`) or a cutoff (`ct = 1`), let the chord coefficient factor as `K^{ch} = K^* Q`,
and let the adjoint second product satisfy `E[tgt ‖(∏ Q̃^{¬s}) w‖²] ≤ S2 ‖w‖²` for every `w`.
Then `‖U u‖² ≤ 2(2+2β)² (S2 · E[tgt ‖(∏ K̃^{*,s}) u‖²] + C'_ch E[ct] ‖u‖²)`. -/
theorem unroll_bound (hd : 2 ≤ d) (hw : ∀ x, 0 ≤ w x) (Λ : LiftSys ι w) (s : Bool)
    (H : CmpHyp P) {β γJ Cp γ : ℝ} (hβ : 0 ≤ β)
    (h1 : TrialSub Λ P.Y1 β) (h2 : TrialSub Λ P.Y2 β) (hJ : TrialSub Λ P.J γJ)
    (hAO : ∀ p, P.stop p = false → PertHyp w Cp γ (chordR hw Λ s P p))
    (hγ0 : 0 ≤ γ) (hγ : (2 * (2 * (d : ℝ) + 1)) ^ 2 * (d * β ^ 2 + γJ ^ 2) ≤ γ ^ 2)
    (n : ℕ) (hsmall : T71Small n (max (CCh d) Cp) (cCh d) γ)
    {Kst Q : Word d → Fin d → ι → ℝ} (hfac : ∀ y i, P.Kch y i = Kst y i * Q y i)
    (tgt ct : Word d → ℝ) (htgt : ∀ y, tgt y = 0 ∨ tgt y = 1) (hct : ∀ y, ct y = 0 ∨ ct y = 1)
    (hclass : ∀ y, tgt y = 0 → nzStop P y = 1 → ct y = 1)
    (v : Word d) {S2 : ℝ} (hS2 : 0 ≤ S2)
    (hsec : ∀ w0 : ι → ℂ,
      tE P.stop (fun y => tgt y * nsq w (fwdProc Λ (!s) Q v w0 y)) v n ≤ S2 * nsq w w0)
    (u : ι → ℂ) :
    nsq w (Zc Λ s P u v) ≤ 2 * (2 + 2 * β) ^ 2 *
      (S2 * tE P.stop (fun y => tgt y * nsq w (fwdProc Λ s Kst v u y)) v n +
        CprCh d Cp * tE P.stop ct v n * nsq w u) := by
  have : NeZero d := ⟨by omega⟩
  set M := 2 + 2 * β with hMdef
  have hM : 0 ≤ M := by linarith
  have hT := chord_THyp hd hw Λ s H h1 h2 hJ hAO hγ0 hγ u v n
  set w0 := Zc Λ s P u v with hw0
  set X := fwdProc Λ (!s) P.Kch v w0 with hXdef
  have hXc : ∀ x : Word d, x.length < n → P.stop (v ++ x) = false → ∀ i,
      X (v ++ x ++ [i]) = (chordR hw Λ s P (v ++ x)).opS i (X (v ++ x)) := by
    intro x _ _ i
    rw [hXdef, fwdProc_child]
    simp only [Row.opS, chordR, chordRow, LiftSys.err, LinearMap.sub_apply, dgL_apply]
    abel
  have hdual := duality (R := chordR hw Λ s P) (stop := P.stop) n v
    (fun x hx hs => hT.row x hx hs) hXc (fun x hx hs => hT.recur x hx hs)
  rw [hXdef, fwdProc_root] at hdual
  -- forward bound for X
  have hfwd : tE P.stop (fun y => nsq w (X y)) v n ≤ CprCh d Cp * nsq w w0 := by
    have := forward' hT.toRHyp ((one_le_CCh hd).trans (le_max_left _ _)) (cCh_pos hd)
      cCh_le_one hγ0 hsmall hXc
    rwa [hXdef, fwdProc_root] at this
  -- pointwise terminal bound
  set F1 := fwdProc Λ s Kst v u
  set F2 := fwdProc Λ (!s) Q v w0
  have hpt : ∀ y, (ip w (X y) (Zc Λ s P u y)).re ≤
      M * (tgt y * nrm w (F2 y) * (tgt y * nrm w (F1 y))) +
        M * nrm w u * (ct y * nrm w (X y)) := by
    intro y
    have hp := unroll_pair hw Λ s H hβ h1 h2 hfac v u w0 y
    have hA : 0 ≤ M * nrm w u * (ct y * nrm w (X y)) :=
      mul_nonneg (mul_nonneg hM (nrm_nonneg _))
        (mul_nonneg (by rcases hct y with h | h <;> rw [h] <;> norm_num) (nrm_nonneg _))
    rcases htgt y with ht | ht
    · rw [ht]
      simp only [zero_mul, mul_zero, zero_add]
      by_cases hz : P.Y1 y = P.Y2 y
      · rw [Zc_eq_zero_of_eq Λ s u hz, ip_zero_right, Complex.zero_re]; exact hA
      · have hc := hclass y ht (by simp [nzStop, hz])
        rw [hc, one_mul]
        have hZ := Zc_nsq_le hw Λ s H hβ h1 h2 u y
        have hn : nrm w (Zc Λ s P u y) ≤ M * nrm w u := by
          rw [← Real.sqrt_sq (mul_nonneg hM (nrm_nonneg (w := w) u)), mul_pow, nrm_sq hw]
          exact Real.sqrt_le_sqrt hZ
        calc (ip w (X y) (Zc Λ s P u y)).re ≤ nrm w (X y) * nrm w (Zc Λ s P u y) :=
              re_ip_le hw _ _
          _ ≤ nrm w (X y) * (M * nrm w u) := mul_le_mul_of_nonneg_left hn (nrm_nonneg _)
          _ = _ := by ring
    · rw [ht]
      simp only [one_mul]
      have : (ip w (X y) (Zc Λ s P u y)).re ≤ M * nrm w (F2 y) * nrm w (F1 y) := hp
      linarith
  have hE := tE_mono P.stop (v := v) (n := n)
    (g := fun y => (ip w (X y) (Zc Λ s P u y)).re)
    (g' := fun y => M * (tgt y * nrm w (F2 y) * (tgt y * nrm w (F1 y))) +
        M * nrm w u * (ct y * nrm w (X y))) (fun x _ _ => hpt (v ++ x))
  rw [← hdual, tE_add, tE_mul_left, tE_mul_left] at hE
  rw [show (ip w w0 (Zc Λ s P u v)).re = nsq w w0 from re_ip_self w w0] at hE
  -- Cauchy–Schwarz
  have hcs1 := tE_cs P.stop (f := fun y => tgt y * nrm w (F2 y))
    (g := fun y => tgt y * nrm w (F1 y)) (fun y => mul_nonneg (by rcases htgt y with h | h <;> rw [h] <;> norm_num) (nrm_nonneg _))
    (fun y => mul_nonneg (by rcases htgt y with h | h <;> rw [h] <;> norm_num) (nrm_nonneg _)) v n
  have hcs2 := tE_cs P.stop (f := ct) (g := fun y => nrm w (X y))
    (fun y => by rcases hct y with h | h <;> rw [h] <;> norm_num) (fun y => nrm_nonneg _) v n
  have hsq : ∀ (t : Word d → ℝ) (ht : ∀ y, t y = 0 ∨ t y = 1) (F : Word d → ι → ℂ) (y : Word d),
      (t y * nrm w (F y)) ^ 2 = t y * nsq w (F y) := by
    intro t ht F y
    rcases ht y with h | h <;> rw [h] <;> simp [nrm_sq hw]
  simp only [hsq tgt htgt] at hcs1
  simp only [nrm_sq hw] at hcs2
  have hct2 : (fun y => ct y ^ 2) = ct := by
    funext y; rcases hct y with h | h <;> rw [h] <;> norm_num
  rw [hct2] at hcs2
  -- assemble
  set A := tE P.stop (fun y => tgt y * nsq w (F1 y)) v n
  set Pc := tE P.stop ct v n
  set N := nsq w w0
  have hN : 0 ≤ N := nsq_nonneg hw _
  have hA0 : 0 ≤ A := tE_nonneg' _ (fun y => by
    rcases htgt y with h | h <;> rw [h] <;> simp [nsq_nonneg hw]) _ _
  have hPc : 0 ≤ Pc := tE_nonneg' _ (fun y => by rcases hct y with h | h <;> rw [h] <;> norm_num) _ _
  have hC : 0 ≤ CprCh d Cp := by
    unfold CprCh
    have := cCh_pos hd; have := (one_le_CCh hd).trans (le_max_left (CCh d) Cp)
    positivity
  have hb2 : √(tE P.stop (fun y => tgt y * nsq w (F2 y)) v n) ≤ √S2 * √N := by
    rw [← Real.sqrt_mul hS2]; exact Real.sqrt_le_sqrt (hsec w0)
  have hbX : √(tE P.stop (fun y => nsq w (X y)) v n) ≤ √(CprCh d Cp) * √N := by
    rw [← Real.sqrt_mul hC]; exact Real.sqrt_le_sqrt hfwd
  have key : N ≤ M * (√S2 * √N * √A) + M * nrm w u * (√Pc * (√(CprCh d Cp) * √N)) := by
    have e1 := hcs1.trans (mul_le_mul_of_nonneg_right hb2 (Real.sqrt_nonneg _))
    have e2 := hcs2.trans (mul_le_mul_of_nonneg_left hbX (Real.sqrt_nonneg _))
    have := add_le_add (mul_le_mul_of_nonneg_left e1 hM)
      (mul_le_mul_of_nonneg_left e2 (mul_nonneg hM (nrm_nonneg (w := w) u)))
    linarith
  -- divide by √N
  have hsN : √N * √N = N := Real.mul_self_sqrt hN
  have key2 : √N ≤ M * (√S2 * √A + nrm w u * √Pc * √(CprCh d Cp)) := by
    rcases eq_or_lt_of_le (Real.sqrt_nonneg N) with h0 | hpos
    · rw [← h0]
      exact mul_nonneg hM (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        (mul_nonneg (mul_nonneg (nrm_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)))
    · have : √N * √N ≤ √N * (M * (√S2 * √A + nrm w u * √Pc * √(CprCh d Cp))) := by
        rw [hsN]; nlinarith [key]
      exact le_of_mul_le_mul_left this hpos
  have hsq2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) key2 2
  rw [Real.sq_sqrt hN] at hsq2
  have hab : (√S2 * √A + nrm w u * √Pc * √(CprCh d Cp)) ^ 2 ≤
      2 * (S2 * A + CprCh d Cp * Pc * nsq w u) := by
    have e1 : (√S2 * √A) ^ 2 = S2 * A := by
      rw [mul_pow, Real.sq_sqrt hS2, Real.sq_sqrt hA0]
    have e2 : (nrm w u * √Pc * √(CprCh d Cp)) ^ 2 = CprCh d Cp * Pc * nsq w u := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hPc, Real.sq_sqrt hC, nrm_sq hw]; ring
    nlinarith [sq_nonneg (√S2 * √A - nrm w u * √Pc * √(CprCh d Cp))]
  calc N ≤ (M * (√S2 * √A + nrm w u * √Pc * √(CprCh d Cp))) ^ 2 := hsq2
    _ = M ^ 2 * (√S2 * √A + nrm w u * √Pc * √(CprCh d Cp)) ^ 2 := by ring
    _ ≤ M ^ 2 * (2 * (S2 * A + CprCh d Cp * Pc * nsq w u)) :=
        mul_le_mul_of_nonneg_left hab (sq_nonneg _)
    _ = _ := by ring

end CriticalCounting.Walks.Prop31.Sec8
