import CritFPTAS.SCProjDefs

noncomputable section

namespace CritFPTAS.SC.Proj.N

open Finset CritFPTAS.Probe2Layout CritFPTAS.Probe2Layout.PTree CritFPTAS.SCAn.Poisson
open CritFPTAS.SC.Proj Topology

variable {n : ℕ}

private lemma pN_pos' (hd : 2 ≤ n + 1) : 0 < pN n := by
  unfold pN
  positivity

private lemma pN_lt_one' (hd : 2 ≤ n + 1) : pN n < 1 := by
  unfold pN
  have : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hd
  rw [div_lt_one (by linarith)]
  linarith

private def neutT (L : ℕ) : Pos n → ℝ := fun γ => if γ.length = L then pN n else 0

private lemma extV_neut (L : ℕ) (γ : Pos n) :
    extV (neut n L) γ = ((neutT L γ : ℝ) : ℂ) := by
  unfold extV neut neutT
  split_ifs <;> simp

private def shiftShell (j : Fin (n + 1)) (L : ℕ) (x : ShellIx n (L + 1) → ℂ) :
    ShellIx n L → ℂ := fun v => x ⟨j :: v.1, by simp [v.2]⟩

private lemma shiftShell_neut (j : Fin (n + 1)) (L : ℕ) :
    shiftShell j L (neut n (L + 1)) = neut n L := rfl

private lemma extV_shift (j : Fin (n + 1)) (L : ℕ) (x : ShellIx n (L + 1) → ℂ) (δ : Pos n) :
    extV (shiftShell j L x) δ = extV x (j :: δ) := by
  simp only [extV, shiftShell, List.length_cons]
  split_ifs with h₁ h₂ h₃
  · congr 1
  · omega
  · omega
  · rfl

private lemma extV_shift_fun (j : Fin (n + 1)) (L : ℕ) (x : ShellIx n (L + 1) → ℂ) :
    (fun δ => extV x (j :: δ)) = extV (shiftShell j L x) := by
  funext δ
  exact (extV_shift j L x δ).symm

private lemma contDiffAt_extV (L : ℕ) (γ : Pos n) :
    ContDiffAt ℂ 2 (fun x : ShellIx n L → ℂ => extV x γ) (neut n L) := by
  unfold extV
  split_ifs with h
  · fun_prop
  · exact contDiffAt_const

private lemma contDiffAt_shiftShell (j : Fin (n + 1)) (L : ℕ)
    (x : ShellIx n (L + 1) → ℂ) :
    ContDiffAt ℂ 2 (shiftShell j L) x := by
  rw [contDiffAt_pi]
  intro v
  change ContDiffAt ℂ 2 (fun x : ShellIx n (L + 1) → ℂ =>
    x (⟨j :: v.1, by simp [v.2]⟩ : ShellIx n (L + 1))) x
  fun_prop

private lemma fullV_ofReal (h : ℕ) (t : Pos n → ℝ) :
    fullV (𝕜 := ℂ) h (fun γ => (t γ : ℂ)) = (fullV (𝕜 := ℝ) h t : ℂ) := by
  induction h generalizing t with
  | zero => rfl
  | succ h ih =>
      simp only [fullV, psiK]
      have hi (i : Fin (n + 1)) := ih (fun δ => t (i :: δ))
      simp_rw [hi]
      simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_prod,
        Complex.ofReal_sub, Complex.ofReal_one]
      rfl

private lemma fullV_neut_real (hd : 2 ≤ n + 1) :
    ∀ L : ℕ, fullV (n := n) (𝕜 := ℝ) L (neutT (n := n) L) = pN n := by
  intro L
  induction L with
  | zero => simp [fullV, neutT]
  | succ L ih =>
      rw [show neutT (L + 1) = (fun γ => (neutT (L + 1) γ)) from rfl]
      change SCAng.fwdV (lamc (n + 1))
        (fun i => fullV (𝕜 := ℝ) L (fun δ => neutT (L + 1) (i :: δ))) = pN n
      have hshift (i : Fin (n + 1)) :
          (fun δ => neutT (L + 1) (i :: δ)) = neutT L := by
        funext δ
        simp [neutT]
      simp_rw [hshift, ih]
      rw [← SCAng.fwd_eq]
      simpa [pN] using SCAng.fwd_fixed hd

private lemma fullV_neut (hd : 2 ≤ n + 1) (L : ℕ) :
    fullV (𝕜 := ℂ) L (extV (neut n L)) = ((pN n : ℝ) : ℂ) := by
  have hreal := fullV_neut_real hd L
  have hof := fullV_ofReal (n := n) L (neutT L)
  rw [show (fun γ => ((neutT L γ : ℝ) : ℂ)) = extV (neut n L) by
    funext γ
    exact (extV_neut L γ).symm] at hof
  rw [hof, hreal]

private lemma fullV_bool_mem (hd : 2 ≤ n + 1) (h : ℕ) (τ : Pos n → Bool) :
    0 ≤ fullV (𝕜 := ℝ) h (fun δ => bK (τ δ)) ∧
      fullV (𝕜 := ℝ) h (fun δ => bK (τ δ)) ≤ 1 := by
  induction h generalizing τ with
  | zero =>
      simp only [fullV, bK]
      split_ifs <;> norm_num
  | succ h ih =>
      change 0 ≤ SCAng.fwdV (lamc (n + 1))
        (fun i => fullV (𝕜 := ℝ) h (fun δ => bK (τ (i :: δ)))) ∧
        SCAng.fwdV (lamc (n + 1))
          (fun i => fullV (𝕜 := ℝ) h (fun δ => bK (τ (i :: δ)))) ≤ 1
      exact Bridge.fwdV_mem01 (lamc_pos hd).le (fun i => ih (fun δ => τ (i :: δ)))

private lemma contDiffAt_fullV (hd : 2 ≤ n + 1) :
    ∀ L : ℕ, ContDiffAt ℂ 2 (fun x : ShellIx n L → ℂ => fullV (𝕜 := ℂ) L (extV x))
      (neut n L) := by
  intro L
  induction L with
  | zero => exact contDiffAt_extV 0 []
  | succ L ih =>
      have hrec (j : Fin (n + 1)) : ContDiffAt ℂ 2
          (fun x : ShellIx n (L + 1) → ℂ =>
            fullV (𝕜 := ℂ) L (fun δ => extV x (j :: δ))) (neut n (L + 1)) := by
        have hc := ih.comp (neut n (L + 1)) (contDiffAt_shiftShell j L (neut n (L + 1)))
        simpa only [Function.comp_def, ← extV_shift_fun] using hc
      have hprod : ContDiffAt ℂ 2
          (fun x : ShellIx n (L + 1) → ℂ =>
            ∏ i, (1 - fullV (𝕜 := ℂ) L (fun δ => extV x (i :: δ)))) (neut n (L + 1)) := by
        fun_prop (disch := exact hrec _)
      have hden : (1 : ℂ) + ((lamc (n + 1) : ℝ) : ℂ) *
          ∏ i, (1 - fullV (𝕜 := ℂ) L (fun δ => extV (neut n (L + 1)) (i :: δ))) ≠ 0 := by
        have hs (i : Fin (n + 1)) :
            (fun δ => extV (neut n (L + 1)) (i :: δ)) = extV (neut n L) := by
          funext δ
          rw [← extV_shift, shiftShell_neut]
        simp_rw [hs, fullV_neut hd]
        have hp : 0 ≤ pN n := (pN_pos' hd).le
        have hl : 0 ≤ lamc (n + 1) := (lamc_pos hd).le
        have hr : (1 : ℝ) + lamc (n + 1) * ∏ _i : Fin (n + 1), (1 - pN n) ≠ 0 := by
          have : 0 ≤ ∏ _i : Fin (n + 1), (1 - pN n) :=
            prod_nonneg fun _ _ => sub_nonneg.2 (pN_lt_one' hd).le
          positivity
        exact_mod_cast hr
      exact (contDiffAt_const.mul hprod).div
        (contDiffAt_const.add (contDiffAt_const.mul hprod)) hden

private lemma hK_ofReal (h : ℕ) (t : Pos n → ℝ) (τ : Pos n → Bool) (k : Fin (n + 1)) :
    hK (𝕜 := ℂ) h (fun γ => (t γ : ℂ)) τ k = (hK (𝕜 := ℝ) h t τ k : ℂ) := by
  have hb (δ : Pos n) : bK (𝕜 := ℂ) (τ (k :: δ)) = ((bK (𝕜 := ℝ) (τ (k :: δ)) : ℝ) : ℂ) := by
    cases τ (k :: δ) <;> rfl
  unfold hK
  simp_rw [hb, fullV_ofReal]
  norm_cast

private lemma hK_neut_real (hd : 2 ≤ n + 1) (h : ℕ) (τ : Pos n → Bool) (k : Fin (n + 1)) :
    hK (n := n) (𝕜 := ℝ) h (neutT (n := n) (h + 1)) τ k =
      (1 - fullV (𝕜 := ℝ) h (fun δ => bK (τ (k :: δ)))) / (1 - pN n) := by
  have hs : (fun δ => neutT (h + 1) (k :: δ)) = neutT h := by
    funext δ
    simp [neutT]
  unfold hK
  rw [hs, fullV_neut_real hd]

private lemma hK_neut_nonneg (hd : 2 ≤ n + 1) (h : ℕ) (τ : Pos n → Bool) (k : Fin (n + 1)) :
    0 ≤ hK (n := n) (𝕜 := ℝ) h (neutT (n := n) (h + 1)) τ k := by
  rw [hK_neut_real hd]
  exact div_nonneg (sub_nonneg.2 (fullV_bool_mem hd h (fun δ => τ (k :: δ))).2)
    (sub_nonneg.2 (pN_lt_one' hd).le)

private lemma contDiffAt_hK (hd : 2 ≤ n + 1) (h : ℕ) (τ : Pos n → Bool) (k : Fin (n + 1)) :
    ContDiffAt ℂ 2
      (fun x : ShellIx n (h + 1) → ℂ => hK (𝕜 := ℂ) h (extV x) τ k) (neut n (h + 1)) := by
  have hv : ContDiffAt ℂ 2
      (fun x : ShellIx n (h + 1) → ℂ => fullV (𝕜 := ℂ) h (fun δ => extV x (k :: δ)))
      (neut n (h + 1)) := by
    have hc := (contDiffAt_fullV hd h).comp (neut n (h + 1))
      (contDiffAt_shiftShell k h (neut n (h + 1)))
    simpa only [Function.comp_def, ← extV_shift_fun] using hc
  apply contDiffAt_const.div (contDiffAt_const.sub hv)
  have hs : (fun δ => extV (neut n (h + 1)) (k :: δ)) = extV (neut n h) := by
    funext δ
    rw [← extV_shift, shiftShell_neut]
  rw [hs, fullV_neut hd]
  exact sub_ne_zero.mpr (by exact_mod_cast (pN_lt_one' hd).ne')

private lemma k2F_denom_pos_real (hd : 2 ≤ n + 1) (h : ℕ) (τ : Pos n → Bool)
    (j : Fin (n + 1)) (s : Pos n) :
    0 < (1 - fullV (n := n) (𝕜 := ℝ) (h + 1) (neutT (n := n) (h + 1))) +
      fullV (n := n) (𝕜 := ℝ) (h + 1) (neutT (n := n) (h + 1)) *
        ∏ k, hK (n := n) (𝕜 := ℝ) h (neutT (n := n) (h + 1))
          (Function.update τ s true) k := by
  rw [fullV_neut_real hd]
  have hp : 0 < 1 - pN n := sub_pos.2 (pN_lt_one' hd)
  have hprod : 0 ≤ ∏ k, hK (n := n) (𝕜 := ℝ) h (neutT (n := n) (h + 1))
      (Function.update τ s true) k :=
    prod_nonneg fun k _ => hK_neut_nonneg hd h (Function.update τ s true) k
  have hp0 : 0 ≤ pN n := (pN_pos' hd).le
  positivity

private lemma contDiffAt_k2F (hd : 2 ≤ n + 1) (h : ℕ) (τ : Pos n → Bool)
    (j : Fin (n + 1)) (s : Pos n) :
    ContDiffAt ℂ 2 (fun x : ShellIx n (h + 1) → ℂ => k2F (𝕜 := ℂ) h (extV x) τ j s)
      (neut n (h + 1)) := by
  have hv := contDiffAt_fullV hd (h + 1)
  have hvj : ContDiffAt ℂ 2
      (fun x : ShellIx n (h + 1) → ℂ => fullV (𝕜 := ℂ) h (fun δ => extV x (j :: δ)))
      (neut n (h + 1)) := by
    have hc := (contDiffAt_fullV hd h).comp (neut n (h + 1))
      (contDiffAt_shiftShell j h (neut n (h + 1)))
    simpa only [Function.comp_def, ← extV_shift_fun] using hc
  have hh (τ' : Pos n → Bool) (k : Fin (n + 1)) := contDiffAt_hK hd h τ' k
  have hp1 : ContDiffAt ℂ 2
      (fun x : ShellIx n (h + 1) → ℂ => ∏ k ∈ univ.filter (· < j), hK (𝕜 := ℂ) h (extV x) τ k)
      (neut n (h + 1)) := by
    fun_prop (disch := exact hh _ _)
  have hp2 : ContDiffAt ℂ 2
      (fun x : ShellIx n (h + 1) → ℂ =>
        ∏ k, hK (𝕜 := ℂ) h (extV x) (Function.update τ s true) k) (neut n (h + 1)) := by
    fun_prop (disch := exact hh _ _)
  have hden : ((1 - fullV (𝕜 := ℂ) (h + 1) (extV (neut n (h + 1)))) +
      fullV (𝕜 := ℂ) (h + 1) (extV (neut n (h + 1))) *
        ∏ k, hK (𝕜 := ℂ) h (extV (neut n (h + 1))) (Function.update τ s true) k) ≠ 0 := by
    have he : (fun γ => ((neutT (h + 1) γ : ℝ) : ℂ)) = extV (neut n (h + 1)) := by
      funext γ
      exact (extV_neut (h + 1) γ).symm
    rw [← he]
    simp_rw [hK_ofReal, fullV_ofReal]
    exact_mod_cast (k2F_denom_pos_real hd h τ j s).ne'
  exact (((hv.mul (contDiffAt_const.sub hv)).div (contDiffAt_const.sub hvj)
      (by
        have hs : (fun δ => extV (neut n (h + 1)) (j :: δ)) = extV (neut n h) := by
          funext δ
          rw [← extV_shift, shiftShell_neut]
        rw [hs, fullV_neut hd]
        exact sub_ne_zero.mpr (by exact_mod_cast (pN_lt_one' hd).ne'))).neg.mul hp1).div
      ((contDiffAt_const.sub hv).add (hv.mul hp2)) hden

private lemma k2F_ofReal (h : ℕ) (t : Pos n → ℝ) (τ : Pos n → Bool)
    (j : Fin (n + 1)) (s : Pos n) :
    k2F (𝕜 := ℂ) h (fun γ => (t γ : ℂ)) τ j s = (k2F (𝕜 := ℝ) h t τ j s : ℂ) := by
  unfold k2F
  simp_rw [fullV_ofReal, hK_ofReal]
  norm_cast

private lemma blkA_ofReal (L : ℕ) (t : Pos n → ℝ) (τ : Pos n → Bool) (s : Pos n) :
    blkA (𝕜 := ℂ) L (fun γ => (t γ : ℂ)) τ s = (blkA (𝕜 := ℝ) L t τ s : ℂ) := by
  induction L generalizing t τ s with
  | zero =>
      simp only [blkA]
      split_ifs <;> norm_cast
  | succ L ih =>
      cases s with
      | nil => rfl
      | cons j s' =>
          simp only [blkA]
          rw [k2F_ofReal, ih]
          norm_cast

private lemma contDiffAt_blkA (hd : 2 ≤ n + 1) :
    ∀ (L : ℕ) (τ : Pos n → Bool) (s : Pos n),
      ContDiffAt ℂ 2 (fun x : ShellIx n L → ℂ => blkA (𝕜 := ℂ) L (extV x) τ s)
        (neut n L) := by
  intro L
  induction L with
  | zero =>
      intro τ s
      simp only [blkA]
      split_ifs <;> exact contDiffAt_const
  | succ L ih =>
      intro τ s
      cases s with
      | nil => exact contDiffAt_const
      | cons j s' =>
          have hrec : ContDiffAt ℂ 2
              (fun x : ShellIx n (L + 1) → ℂ =>
                blkA (𝕜 := ℂ) L (fun δ => extV x (j :: δ)) (fun δ => τ (j :: δ)) s')
              (neut n (L + 1)) := by
            have hc := (ih (fun δ => τ (j :: δ)) s').comp (neut n (L + 1))
              (contDiffAt_shiftShell j L (neut n (L + 1)))
            simpa only [Function.comp_def, ← extV_shift_fun] using hc
          simpa only [blkA] using (contDiffAt_k2F hd L τ j (j :: s')).mul hrec

private lemma fullV_ext_shell (L : ℕ) (t u : Pos n → ℂ)
    (h : ∀ δ : Pos n, δ.length = L → t δ = u δ) : fullV (𝕜 := ℂ) L t = fullV (𝕜 := ℂ) L u := by
  induction L generalizing t u with
  | zero => exact h [] (by simp)
  | succ L ih =>
      simp only [fullV]
      have hi (i : Fin (n + 1)) : fullV (𝕜 := ℂ) L (fun δ => t (i :: δ)) =
          fullV (𝕜 := ℂ) L (fun δ => u (i :: δ)) :=
        ih _ _ (fun δ hδ => h (i :: δ) (by simp [hδ]))
      simp_rw [hi]

private lemma hK_ext {h : ℕ} {τ τ' : Pos n → Bool}
    (hτ : ∀ δ : Pos n, δ.length = h + 1 → τ δ = τ' δ) (t : Pos n → ℂ) (k : Fin (n + 1)) :
    hK (𝕜 := ℂ) h t τ k = hK (𝕜 := ℂ) h t τ' k := by
  unfold hK
  rw [fullV_ext_shell h (fun δ => bK (𝕜 := ℂ) (τ (k :: δ)))
    (fun δ => bK (𝕜 := ℂ) (τ' (k :: δ)))
    (fun δ hδ => by rw [hτ (k :: δ) (by simp [hδ])])]

private lemma k2F_ext {h : ℕ} {τ τ' : Pos n → Bool}
    (hτ : ∀ δ : Pos n, δ.length = h + 1 → τ δ = τ' δ) (t : Pos n → ℂ)
    (j : Fin (n + 1)) (s : Pos n) :
    k2F (𝕜 := ℂ) h t τ j s = k2F (𝕜 := ℂ) h t τ' j s := by
  have h1 (k : Fin (n + 1)) : hK (𝕜 := ℂ) h t τ k = hK (𝕜 := ℂ) h t τ' k :=
    hK_ext hτ t k
  have h2 (k : Fin (n + 1)) : hK (𝕜 := ℂ) h t (Function.update τ s true) k =
      hK (𝕜 := ℂ) h t (Function.update τ' s true) k := by
    apply hK_ext _ t k
    intro δ hδ
    classical
    by_cases hδs : δ = s
    · subst δ
      simp
    · simp [Function.update_of_ne hδs, hτ δ hδ]
  unfold k2F
  simp_rw [h1, h2]

private lemma blkA_ext_shell (L : ℕ) (t : Pos n → ℂ) (τ τ' : Pos n → Bool)
    (hτ : ∀ δ : Pos n, δ.length = L → τ δ = τ' δ) (s : Pos n) :
    blkA (𝕜 := ℂ) L t τ s = blkA (𝕜 := ℂ) L t τ' s := by
  induction L generalizing t τ τ' s with
  | zero => rfl
  | succ L ih =>
      cases s with
      | nil => rfl
      | cons j s' =>
          simp only [blkA]
          rw [k2F_ext hτ t j (j :: s')]
          congr 1
          exact ih (fun δ => t (j :: δ)) (fun δ => τ (j :: δ)) (fun δ => τ' (j :: δ))
            (fun δ hδ => hτ (j :: δ) (by simp [hδ])) s'

private lemma blkA_zero_of_length_ne (L : ℕ) (t : Pos n → ℂ) (τ : Pos n → Bool) (s : Pos n)
    (hs : s.length ≠ L) : blkA (𝕜 := ℂ) L t τ s = 0 := by
  induction L generalizing t τ s with
  | zero =>
      cases s with
      | nil => exact (hs rfl).elim
      | cons j s => rfl
  | succ L ih =>
      cases s with
      | nil => rfl
      | cons j s' =>
          simp only [blkA]
          rw [ih (fun δ => t (j :: δ)) (fun δ => τ (j :: δ)) s' (by simp at hs; omega), mul_zero]

private abbrev Leaf (n L : ℕ) := {s : Pos n // s ∈ leaves (full L : PTree n)}

private def leafSpin (τ : Leaf n L → Bool) (γ : Pos n) : Bool :=
  if h : γ ∈ leaves (full L : PTree n) then τ ⟨γ, h⟩ else false

private abbrev AIdx (n L : ℕ) := Option ((Leaf n L → Bool) × Leaf n L)

private def aFun (q : AIdx n L) (x : ShellIx n L → ℂ) : ℂ :=
  match q with
  | none => 0
  | some (τ, s) => blkA (𝕜 := ℂ) L (extV x) (leafSpin τ) s.1

private lemma contDiffAt_aFun (hd : 2 ≤ n + 1) (L : ℕ) (q : AIdx n L) :
    ContDiffAt ℂ 2 (aFun (L := L) q) (neut n L) := by
  rcases q with _ | ⟨τ, s⟩
  · exact contDiffAt_const
  · exact contDiffAt_blkA hd L (leafSpin τ) s.1

private lemma blkA_eq_aFun (L : ℕ) (x : ShellIx n L → ℂ) (τ : Pos n → Bool) (s : Pos n) :
    blkA (𝕜 := ℂ) L (extV x) τ s =
      aFun (if h : s ∈ leaves (full L : PTree n) then some ((fun v : Leaf n L => τ v.1), ⟨s, h⟩)
        else none) x := by
  split_ifs with h
  · apply blkA_ext_shell
    intro δ hδ
    have hmem : δ ∈ leaves (full L : PTree n) := by simpa only [mem_leaves_full] using hδ
    simp [leafSpin, hmem]
  · exact blkA_zero_of_length_ne L (extV x) τ s (fun hlen => h (by simpa only [mem_leaves_full] using hlen))

private lemma contDiffAt_blkW (hd : 2 ≤ n + 1) (L : ℕ) (σ : Pos n → Bool)
    (I : Finset (Pos n)) :
    ContDiffAt ℂ 2 (fun x : ShellIx n L → ℂ => blkW (𝕜 := ℂ) L (extV x) σ I)
      (neut n L) := by
  apply ContDiffAt.sub
  · exact (contDiffAt_fullV hd L).sub contDiffAt_const
  · apply ContDiffAt.sum
    intro s hs
    apply (contDiffAt_blkA hd L σ s).mul
    exact ((contDiffAt_extV L s).mul
      (contDiffAt_const.sub contDiffAt_const)).sub contDiffAt_const

private lemma mem_blockPos' (L : ℕ) (γ : Pos n) :
    γ ∈ blockPos n L ↔ γ.length ≤ L := by
  simp only [blockPos, mem_union, mem_nodes_full, mem_leaves_full]
  omega

private lemma blkSpin_ext {L : ℕ} {σ σ' : Pos n → Bool}
    (h : ∀ γ ∈ blockPos n L, σ γ = σ' γ) (I : Finset (Pos n)) (γ : Pos n)
    (hγ : γ ∈ blockPos n L) : blkSpin L σ I γ = blkSpin L σ' I γ := by
  unfold blkSpin
  split_ifs with hl
  · exact h γ hγ
  · rfl

private lemma blkFree_ext {L : ℕ} {σ σ' : Pos n → Bool}
    (h : ∀ γ ∈ blockPos n L, σ γ = σ' γ) : blkFree L σ = blkFree L σ' := by
  ext γ
  simp only [blkFree, mem_filter]
  apply and_congr_right
  intro hγ
  have hs (i : Fin (n + 1)) :
      (γ ++ [i] ∈ leaves (full L : PTree n) ∧ σ (γ ++ [i]) = true) ↔
        (γ ++ [i] ∈ leaves (full L : PTree n) ∧ σ' (γ ++ [i]) = true) := by
    by_cases hl : γ ++ [i] ∈ leaves (full L : PTree n)
    · have hm : γ ++ [i] ∈ blockPos n L := mem_union_right _ hl
      simp [hl, h _ hm]
    · simp [hl]
  simp_rw [hs]

private lemma blkOcc_ext {L : ℕ} {σ σ' : Pos n → Bool}
    (h : ∀ γ ∈ blockPos n L, σ γ = σ' γ) : blkOcc L σ = blkOcc L σ' := by
  ext γ
  by_cases hγ : γ ∈ nodes (full L : PTree n)
  · have hm : γ ∈ blockPos n L := mem_union_left _ hγ
    simp [blkOcc, hγ, h _ hm]
  · simp [blkOcc, hγ]

private lemma blkW_ext {L : ℕ} {σ σ' : Pos n → Bool}
    (h : ∀ γ ∈ blockPos n L, σ γ = σ' γ) (t : Pos n → ℂ) (I : Finset (Pos n)) :
    blkW (𝕜 := ℂ) L t σ I = blkW (𝕜 := ℂ) L t σ' I := by
  have hτ : ∀ δ : Pos n, δ.length = L → σ δ = σ' δ := by
    intro δ hδ
    exact h δ (mem_union_right _ (by simpa only [mem_leaves_full] using hδ))
  have hp (s : Pos n) (hs : s ∈ leaves (full L : PTree n)) :
      parS false (blkSpin L σ I) s = parS false (blkSpin L σ' I) s := by
    unfold parS
    split_ifs with hs0
    · rfl
    · apply blkSpin_ext h
      apply (mem_blockPos' L _).2
      have hlen : s.length = L := by simpa only [mem_leaves_full] using hs
      rw [List.length_dropLast, hlen]
      omega
  unfold blkW
  rw [blkSpin_ext h I [] ((mem_blockPos' L []).2 (by simp))]
  apply congrArg (fun q => (fullV (𝕜 := ℂ) L t - bK (blkSpin L σ' I [])) - q)
  apply sum_congr rfl
  intro s hs
  rw [blkA_ext_shell L t σ σ' hτ s, hp s hs,
    h s (mem_union_right _ hs)]

private lemma blkC_ext {L : ℕ} {σ σ' : Pos n → Bool}
    (h : ∀ γ ∈ blockPos n L, σ γ = σ' γ) (t : Pos n → ℂ) (z : Pos n) :
    blkC (𝕜 := ℂ) L t σ z = blkC (𝕜 := ℂ) L t σ' z := by
  unfold blkC
  rw [blkFree_ext h, blkOcc_ext h]
  congr 1
  funext I
  exact blkW_ext h t I.1

private lemma poisC_outside {S I : Finset (Pos n)} {z : Pos n}
    (hzS : z ∉ S) (hzI : z ∉ I) (W : hcΩ (tG n) S → ℂ) :
    poisC W I z = -gExt (tG n)
      (poissonSolve (hcWt (tG n) S (fun _ => lamc (n + 1))) (hcAgree (tG n) S) S W) I := by
  unfold poisC
  rw [Finset.erase_eq_of_notMem hzI]
  have hbad : insert z I ∉ indepSets (tG n) S := by
    intro hmem
    exact hzS (((mem_indepSets_iff (tG n)).1 hmem).1 (mem_insert_self z I))
  simp [poisC, gExt, hbad]

private lemma blkC_outside (L : ℕ) (t : Pos n → ℂ) (σ : Pos n → Bool) {z w : Pos n}
    (hz : z ∉ blockPos n L) (hw : w ∉ blockPos n L) :
    blkC (𝕜 := ℂ) L t σ z = blkC (𝕜 := ℂ) L t σ w := by
  have hzS : z ∉ blkFree L σ := fun hmem => hz (mem_union_left _ (mem_filter.1 hmem).1)
  have hwS : w ∉ blkFree L σ := fun hmem => hw (mem_union_left _ (mem_filter.1 hmem).1)
  have hzI : z ∉ blkOcc L σ := fun hmem => hz (mem_union_left _ (mem_filter.1 hmem).1)
  have hwI : w ∉ blkOcc L σ := fun hmem => hw (mem_union_left _ (mem_filter.1 hmem).1)
  unfold blkC
  rw [poisC_outside hzS hzI, poisC_outside hwS hwI]

private lemma contDiffAt_blkC (hd : 2 ≤ n + 1) (L : ℕ) (σ : Pos n → Bool) (z : Pos n) :
    ContDiffAt ℂ 2 (fun x : ShellIx n L → ℂ => blkC (𝕜 := ℂ) L (extV x) σ z)
      (neut n L) := by
  classical
  let S := blkFree L σ
  let μ := hcWt (tG n) S (fun _ => lamc (n + 1))
  let P := poissonSolve (𝕜 := ℂ) μ (hcAgree (tG n) S) S
  have hW : ContDiffAt ℂ 2
      (fun x : ShellIx n L → ℂ => fun I : hcΩ (tG n) S => blkW (𝕜 := ℂ) L (extV x) σ I.1)
      (neut n L) := by
    rw [contDiffAt_pi]
    intro I
    exact contDiffAt_blkW hd L σ I.1
  have hP : ContDiffAt ℂ 2
      (fun x : ShellIx n L → ℂ => P (fun I : hcΩ (tG n) S => blkW (𝕜 := ℂ) L (extV x) σ I.1))
      (neut n L) :=
    (LinearMap.toContinuousLinearMap P).contDiff.contDiffAt.comp _ hW
  unfold blkC poisC
  apply ContDiffAt.sub <;> unfold gExt <;> split_ifs with h
  · exact (contDiffAt_apply ℂ ℂ (⟨insert z ((blkOcc (n := n) L σ).erase z), h⟩ : hcΩ (tG n) S) _).comp _ hP
  · exact contDiffAt_const
  · exact (contDiffAt_apply ℂ ℂ (⟨(blkOcc (n := n) L σ).erase z, h⟩ : hcΩ (tG n) S) _).comp _ hP
  · exact contDiffAt_const

private abbrev BIdx (n L : ℕ) := ((blockPos n L) → Bool) × Option (blockPos n L)

private def blockSpin (σ : blockPos n L → Bool) (γ : Pos n) : Bool :=
  if h : γ ∈ blockPos n L then σ ⟨γ, h⟩ else false

private def outPos (L : ℕ) : Pos n := List.replicate (L + 1) 0

private lemma outPos_not_mem (L : ℕ) : outPos (n := n) L ∉ blockPos n L := by
  rw [mem_blockPos']
  simp [outPos]

private def cFun (q : BIdx n L) (x : ShellIx n L → ℂ) : ℂ :=
  blkC (𝕜 := ℂ) L (extV x) (blockSpin q.1)
    (match q.2 with | none => outPos L | some z => z.1)

private lemma contDiffAt_cFun (hd : 2 ≤ n + 1) (L : ℕ) (q : BIdx n L) :
    ContDiffAt ℂ 2 (cFun (L := L) q) (neut n L) := by
  rcases q with ⟨σ, _ | z⟩
  · exact contDiffAt_blkC hd L (blockSpin σ) (outPos L)
  · exact contDiffAt_blkC hd L (blockSpin σ) z.1

private lemma blkC_eq_cFun (L : ℕ) (x : ShellIx n L → ℂ) (σ : Pos n → Bool) (z : Pos n) :
    blkC (𝕜 := ℂ) L (extV x) σ z =
      cFun ((fun v : blockPos n L => σ v.1),
        if h : z ∈ blockPos n L then some ⟨z, h⟩ else none) x := by
  have he : blkC (𝕜 := ℂ) L (extV x) σ z =
      blkC (𝕜 := ℂ) L (extV x) (blockSpin (fun v : blockPos n L => σ v.1)) z := by
    apply blkC_ext
    intro γ hγ
    simp [blockSpin, hγ]
  rw [he]
  split_ifs with h
  · rfl
  · exact blkC_outside L (extV x) (blockSpin (fun v : blockPos n L => σ v.1)) h (outPos_not_mem L)

private lemma local_c2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {c : E} (hf : ContDiffAt ℂ 2 f c) :
    ∃ r M : ℝ, 0 < r ∧ 0 ≤ M ∧ DifferentiableOn ℂ f (Metric.ball c r) ∧
      ∀ k : ℕ, k ≤ 2 → ∀ x ∈ Metric.ball c r, ‖iteratedFDeriv ℂ k f x‖ ≤ M := by
  let M := max (‖iteratedFDeriv ℂ 0 f c‖ + 1)
    (max (‖iteratedFDeriv ℂ 1 f c‖ + 1) (‖iteratedFDeriv ℂ 2 f c‖ + 1))
  have h0 : ∀ᶠ x in 𝓝 c, ‖iteratedFDeriv ℂ 0 f x‖ < ‖iteratedFDeriv ℂ 0 f c‖ + 1 :=
    Filter.Tendsto.eventually_lt_const (lt_add_one _)
      (hf.continuousAt_iteratedFDeriv (k := 0) (by norm_num)).norm
  have h1 : ∀ᶠ x in 𝓝 c, ‖iteratedFDeriv ℂ 1 f x‖ < ‖iteratedFDeriv ℂ 1 f c‖ + 1 :=
    Filter.Tendsto.eventually_lt_const (lt_add_one _)
      (hf.continuousAt_iteratedFDeriv (k := 1) (by norm_num)).norm
  have h2 : ∀ᶠ x in 𝓝 c, ‖iteratedFDeriv ℂ 2 f x‖ < ‖iteratedFDeriv ℂ 2 f c‖ + 1 :=
    Filter.Tendsto.eventually_lt_const (lt_add_one _)
      (hf.continuousAt_iteratedFDeriv (k := 2) (by norm_num)).norm
  have hev : ∀ᶠ x in 𝓝 c, ContDiffAt ℂ 2 f x ∧ ∀ k : ℕ, k ≤ 2 →
      ‖iteratedFDeriv ℂ k f x‖ ≤ M := by
    filter_upwards [hf.eventually (by simp), h0, h1, h2] with x hx hx0 hx1 hx2
    refine ⟨hx, fun k hk => ?_⟩
    interval_cases k
    · exact hx0.le.trans (le_max_left _ _)
    · exact hx1.le.trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact hx2.le.trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨r, M, hr, by positivity, fun x hx => (hb hx).1.differentiableAt (by norm_num) |>.differentiableWithinAt,
    fun k hk x hx => (hb hx).2 k hk⟩

private lemma finite_c2 {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s : Finset ι) (f : ι → E → ℂ) (c : E)
    (h : ∀ i, ContDiffAt ℂ 2 (f i) c) :
    ∃ r M : ℝ, 0 < r ∧ 0 ≤ M ∧ ∀ i ∈ s,
      DifferentiableOn ℂ (f i) (Metric.ball c r) ∧
        ∀ k : ℕ, k ≤ 2 → ∀ x ∈ Metric.ball c r, ‖iteratedFDeriv ℂ k (f i) x‖ ≤ M := by
  classical
  induction s using Finset.induction with
  | empty =>
      refine ⟨1, 0, zero_lt_one, le_rfl, ?_⟩
      simp
  | @insert a s ha ih =>
      obtain ⟨ra, Ma, hra, hMa, hfa⟩ := local_c2 (h a)
      obtain ⟨rs, Ms, hrs, hMs, hfs⟩ := ih
      refine ⟨min ra rs, max Ma Ms, lt_min hra hrs, hMa.trans (le_max_left _ _), ?_⟩
      intro i hi
      rw [mem_insert] at hi
      rcases hi with rfl | hi
      · refine ⟨hfa.1.mono (Metric.ball_subset_ball (min_le_left _ _)), fun k hk x hx => ?_⟩
        exact ((hfa.2 k hk x (Metric.ball_subset_ball (min_le_left _ _) hx)).trans
          (le_max_left _ _))
      · refine ⟨(hfs i hi).1.mono (Metric.ball_subset_ball (min_le_right _ _)), fun k hk x hx => ?_⟩
        exact ((hfs i hi).2 k hk x (Metric.ball_subset_ball (min_le_right _ _) hx)).trans
          (le_max_right _ _)

private lemma finite_value {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s : Finset ι) (f : ι → E → ℂ) (c : E) (B : ℝ)
    (h : ∀ i, ∀ᶠ x in 𝓝 c, ‖f i x‖ < B) :
    ∃ r : ℝ, 0 < r ∧ ∀ i ∈ s, ∀ x ∈ Metric.ball c r, ‖f i x‖ < B := by
  classical
  induction s using Finset.induction with
  | empty =>
      refine ⟨1, zero_lt_one, ?_⟩
      simp
  | @insert a s ha ih =>
      obtain ⟨ra, hra, hfa⟩ := Metric.eventually_nhds_iff.1 (h a)
      obtain ⟨rs, hrs, hfs⟩ := ih
      refine ⟨min ra rs, lt_min hra hrs, ?_⟩
      intro i hi x hx
      rw [mem_insert] at hi
      rcases hi with rfl | hi
      · exact hfa (Metric.ball_subset_ball (min_le_left _ _) hx)
      · exact hfs i hi x (Metric.ball_subset_ball (min_le_right _ _) hx)

/-- Frozen K1-HOLO conclusion, with the preceding Lemma T node as its interface hypothesis. -/
theorem k1_holo_proof (hd : 2 ≤ n + 1) (hT : LemmaTStmt n) :
    ∀ α : ℝ, α < 1 → ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∃ r M : ℝ, 0 < r ∧ 0 ≤ M ∧
      (∀ (τ : Pos n → Bool) (s : Pos n),
        DifferentiableOn ℂ (fun x : ShellIx n L → ℂ => blkA (𝕜 := ℂ) L (extV x) τ s)
          (Metric.ball (neut n L) r) ∧
        (∀ x ∈ Metric.ball (neut n L) r, ‖blkA (𝕜 := ℂ) L (extV x) τ s‖ ≤ dpow n (α * L)) ∧
        ∀ k : ℕ, k ≤ 2 → ∀ x ∈ Metric.ball (neut n L) r,
          ‖iteratedFDeriv ℂ k (fun x : ShellIx n L → ℂ => blkA (𝕜 := ℂ) L (extV x) τ s) x‖ ≤ M) ∧
      (∀ (σ : Pos n → Bool) (z : Pos n),
        DifferentiableOn ℂ (fun x : ShellIx n L → ℂ => blkC (𝕜 := ℂ) L (extV x) σ z)
          (Metric.ball (neut n L) r) ∧
        ∀ k : ℕ, k ≤ 2 → ∀ x ∈ Metric.ball (neut n L) r,
          ‖iteratedFDeriv ℂ k (fun x : ShellIx n L → ℂ => blkC (𝕜 := ℂ) L (extV x) σ z) x‖ ≤ M) ∧
      (DifferentiableOn ℂ (fun x : ShellIx n L → ℂ => fullV (𝕜 := ℂ) L (extV x))
          (Metric.ball (neut n L) r) ∧
        ∀ k : ℕ, k ≤ 2 → ∀ x ∈ Metric.ball (neut n L) r,
          ‖iteratedFDeriv ℂ k (fun x : ShellIx n L → ℂ => fullV (𝕜 := ℂ) L (extV x)) x‖ ≤ M) ∧
      ∃ b₀ : ℕ, 1 ≤ b₀ ∧ ∀ b : ℕ, b₀ ≤ b → ∀ y ∈ SCAng.sandI (n + 1) b,
        ‖((y : ℝ) : ℂ) - ((pN n : ℝ) : ℂ)‖ < r / 2 := by
  intro α hα
  let β := (α + 1) / 2
  have hαβ : α < β := by dsimp [β]; linarith
  have hβ : β < 1 := by dsimp [β]; linarith
  obtain ⟨LT, bT, hLT1, hbT1, hTb⟩ := hT β hβ
  refine ⟨max 1 LT, le_max_left _ _, fun L hL => ?_⟩
  have hLLT : LT ≤ L := (le_max_right _ _).trans hL
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hd1 : (1 : ℝ) < ((n + 1 : ℕ) : ℝ) := by
    have : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hd
    linarith
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hstrict : dpow n (β * (L : ℝ)) < dpow n (α * (L : ℝ)) := by
    apply (Real.rpow_lt_rpow_left_iff hd1).2
    nlinarith
  have he : (fun γ => ((neutT L γ : ℝ) : ℂ)) = extV (neut n L) := by
    funext γ
    exact (extV_neut L γ).symm
  have hneutral (τ : Pos n → Bool) (s : Pos n) :
      ‖blkA (𝕜 := ℂ) L (extV (neut n L)) τ s‖ < dpow n (α * (L : ℝ)) := by
    have ht : ∀ u ∈ leaves (full L : PTree n), neutT L u ∈ SCAng.sandI (n + 1) (max 1 bT) := by
      intro u hu
      have hlen : u.length = L := by simpa only [mem_leaves_full] using hu
      simpa only [neutT, hlen, if_pos, pN, Nat.cast_add, Nat.cast_one, one_div] using
        (SCAng.sand_fixed (d := n + 1) (h := max 1 bT) hd (le_max_left _ _))
    have hb := hTb L hLLT (max 1 bT) (le_max_right _ _) (neutT L) ht τ s
    have hb' : |blkA (𝕜 := ℝ) L (neutT L) τ s| ≤ dpow n (β * (L : ℝ)) := by
      simpa only [dpow] using hb
    rw [← he, blkA_ofReal, Complex.norm_real, Real.norm_eq_abs]
    exact hb'.trans_lt hstrict
  have hneutralA (q : AIdx n L) :
      ‖aFun (L := L) q (neut n L)‖ < dpow n (α * (L : ℝ)) := by
    rcases q with _ | ⟨τ, s⟩
    · have hp : 0 < dpow n (α * (L : ℝ)) := by
        unfold dpow
        positivity
      simpa [aFun] using hp
    · exact hneutral (leafSpin τ) s.1
  have hAevent (q : AIdx n L) : ∀ᶠ x in 𝓝 (neut n L),
      ‖aFun (L := L) q x‖ < dpow n (α * (L : ℝ)) :=
    Filter.Tendsto.eventually_lt_const (hneutralA q) (contDiffAt_aFun hd L q).continuousAt.norm
  obtain ⟨rv, hrv, hAv⟩ := finite_value univ (aFun (n := n) (L := L)) (neut n L)
    (dpow n (α * (L : ℝ))) hAevent
  obtain ⟨ra, Ma, hra, hMa, hA⟩ := finite_c2 univ (aFun (n := n) (L := L)) (neut n L)
    (contDiffAt_aFun hd L)
  obtain ⟨rc, Mc, hrc, hMc, hC⟩ := finite_c2 univ (cFun (n := n) (L := L)) (neut n L)
    (contDiffAt_cFun hd L)
  obtain ⟨rf, Mf, hrf, hMf, hF⟩ := local_c2 (contDiffAt_fullV hd L)
  let r := min ra (min rv (min rc rf))
  let M := max Ma (max Mc Mf)
  have hr : 0 < r := lt_min hra (lt_min hrv (lt_min hrc hrf))
  have hM : 0 ≤ M := hMa.trans (le_max_left _ _)
  have hsubA : Metric.ball (neut n L) r ⊆ Metric.ball (neut n L) ra :=
    Metric.ball_subset_ball (min_le_left _ _)
  have hsubV : Metric.ball (neut n L) r ⊆ Metric.ball (neut n L) rv :=
    Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
  have hsubC : Metric.ball (neut n L) r ⊆ Metric.ball (neut n L) rc :=
    Metric.ball_subset_ball ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hsubF : Metric.ball (neut n L) r ⊆ Metric.ball (neut n L) rf :=
    Metric.ball_subset_ball ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨r, M, hr, hM, ?_, ?_, ?_, ?_⟩
  · intro τ s
    let q : AIdx n L := if h : s ∈ leaves (full L : PTree n) then
      some ((fun v : Leaf n L => τ v.1), ⟨s, h⟩) else none
    have hq (x : ShellIx n L → ℂ) : blkA (𝕜 := ℂ) L (extV x) τ s = aFun q x :=
      blkA_eq_aFun L x τ s
    have hfun : (fun x : ShellIx n L → ℂ => blkA (𝕜 := ℂ) L (extV x) τ s) = aFun q :=
      funext hq
    refine ⟨?_, ?_, ?_⟩
    · have hdif := (hA q (mem_univ q)).1.mono hsubA
      simpa only [hq] using hdif
    · intro x hx
      rw [hq]
      exact (hAv q (mem_univ q) x (hsubV hx)).le
    · intro k hk x hx
      rw [hfun]
      exact ((hA q (mem_univ q)).2 k hk x (hsubA hx)).trans (le_max_left _ _)
  · intro σ z
    let q : BIdx n L := ((fun v : blockPos n L => σ v.1),
      if h : z ∈ blockPos n L then some ⟨z, h⟩ else none)
    have hq (x : ShellIx n L → ℂ) : blkC (𝕜 := ℂ) L (extV x) σ z = cFun q x :=
      blkC_eq_cFun L x σ z
    have hfun : (fun x : ShellIx n L → ℂ => blkC (𝕜 := ℂ) L (extV x) σ z) = cFun q :=
      funext hq
    refine ⟨?_, ?_⟩
    · have hdif := (hC q (mem_univ q)).1.mono hsubC
      simpa only [hq] using hdif
    · intro k hk x hx
      rw [hfun]
      exact ((hC q (mem_univ q)).2 k hk x (hsubC hx)).trans
        ((le_max_left _ _).trans (le_max_right _ _))
  · refine ⟨hF.1.mono hsubF, fun k hk x hx => ?_⟩
    exact (hF.2 k hk x (hsubF hx)).trans ((le_max_right _ _).trans (le_max_right _ _))
  · obtain ⟨C, hC0, hnear⟩ := K5.sandI_near hd
    obtain ⟨b₀, hb₀, hb⟩ := K5.exists_b0 hC0 (show 0 < r / 4 by positivity)
    refine ⟨b₀, hb₀, fun b hbb y hy => ?_⟩
    have hy' := (hnear b (hb₀.trans hbb) y hy).trans (hb b hbb)
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hy'.trans_lt (by linarith)

end CritFPTAS.SC.Proj.N
