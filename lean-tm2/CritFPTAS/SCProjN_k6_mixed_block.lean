import CritFPTAS.SCProjDefs

/-!
# SC-PROJECTION node proof: K6-MIXED-BLOCK (`SCProjN_k6_mixed_block`)

Proves verbatim the frozen node `k6_mixed_block` of `SCProjNodes.lean` (namespace
`CritFPTAS.SC.Proj.N`). Imports only the sorry-free definition module `SCProjDefs`. Sorry-free.

The block coefficients `blkA`, `blkC` and the `L`-level update `fullV` depend on the shell
probabilities only through their values on `leaves (full L)`, a finite set; on the compact convex
box `I_1 = [0, β]^{leaves}` (`β = f(0) = λ_c/(1+λ_c) < 1`) every denominator of the recursion is
positive, so each coefficient is `C²` at every box point. A mean-value argument applied twice (to
the function and to its derivative, both bounded on the box by compactness) turns that into the
required first and mixed second difference bounds, uniformly in the spins because the spins enter
only through finitely many restrictions.
-/

noncomputable section

namespace CritFPTAS.SC.Proj.N

open Finset CritFPTAS.Probe2Layout CritFPTAS.Probe2Layout.PTree CritFPTAS.SCAn.Poisson
open CritFPTAS.SC.Proj

variable {n : ℕ}

/-! ### The shell box `[0, β]`, `β = f(0) = λ/(1+λ)` -/

private def bet (n : ℕ) : ℝ := SCAng.fwd (n + 1) 0

private lemma bet_nonneg (hd : 2 ≤ n + 1) : 0 ≤ bet n :=
  SCAng.fwd_nonneg hd (by norm_num)

private lemma bet_lt_one (hd : 2 ≤ n + 1) : bet n < 1 := by
  have hl := lamc_pos hd
  have h1 : (1 : ℝ) - 0 = 1 := by norm_num
  unfold bet SCAng.fwd
  rw [h1, one_pow, mul_one, div_lt_one (by linarith)]
  linarith

private lemma mem_sand_iff (hd : 2 ≤ n + 1) (x : ℝ) :
    x ∈ SCAng.sandI (n + 1) 1 ↔ 0 ≤ x ∧ x ≤ bet n := by
  rw [SCAng.sandI_one, show SCAng.fwd (n + 1) 0 = bet n from rfl,
    Set.uIcc_of_ge (bet_nonneg hd)]
  exact Set.mem_Icc

private lemma psiK_realN (q : Fin (n + 1) → ℝ) :
    psiK (n := n) (𝕜 := ℝ) q = SCAng.fwdV (lamc (n + 1)) q := by
  simp [psiK, SCAng.fwdV, RCLike.ofReal_real_eq_id]

private lemma fullV_mem01N (hd : 2 ≤ n + 1) : ∀ (h : ℕ) (t : Pos n → ℝ),
    (∀ δ : Pos n, 0 ≤ t δ ∧ t δ ≤ 1) →
      0 ≤ fullV (𝕜 := ℝ) h t ∧ fullV (𝕜 := ℝ) h t ≤ 1 := by
  intro h
  induction h with
  | zero => intro t ht; exact ht []
  | succ h ih =>
      intro t ht
      have hc : ∀ i : Fin (n + 1), 0 ≤ fullV (𝕜 := ℝ) h (fun δ => t (i :: δ)) ∧
          fullV (𝕜 := ℝ) h (fun δ => t (i :: δ)) ≤ 1 :=
        fun i => ih _ (fun δ => ht (i :: δ))
      simp only [fullV, psiK_realN]
      exact Bridge.fwdV_mem01 (lamc_pos hd).le hc

private lemma fullV_le_bet (hd : 2 ≤ n + 1) : ∀ (h : ℕ) (t : Pos n → ℝ),
    (∀ δ : Pos n, 0 ≤ t δ ∧ t δ ≤ bet n) →
      0 ≤ fullV (𝕜 := ℝ) h t ∧ fullV (𝕜 := ℝ) h t ≤ bet n := by
  intro h
  induction h with
  | zero => intro t ht; exact ht []
  | succ h ih =>
      intro t ht
      have hb1 := bet_lt_one hd
      have hc : ∀ i : Fin (n + 1), 0 ≤ fullV (𝕜 := ℝ) h (fun δ => t (i :: δ)) ∧
          fullV (𝕜 := ℝ) h (fun δ => t (i :: δ)) ≤ bet n :=
        fun i => ih _ (fun δ => ht (i :: δ))
      have hc1 : ∀ i : Fin (n + 1), 0 ≤ fullV (𝕜 := ℝ) h (fun δ => t (i :: δ)) ∧
          fullV (𝕜 := ℝ) h (fun δ => t (i :: δ)) ≤ 1 :=
        fun i => ⟨(hc i).1, le_trans (hc i).2 hb1.le⟩
      simp only [fullV, psiK_realN]
      refine ⟨(Bridge.fwdV_mem01 (lamc_pos hd).le hc1).1, ?_⟩
      have hmono := SCAng.fwdV_anti (d := n + 1) (lam := lamc (n + 1)) (lamc_pos hd).le
        (q := fun _ => 0) (q' := fun i => fullV (𝕜 := ℝ) h (fun δ => t (i :: δ)))
        (fun _ => le_rfl) (fun i => (hc1 i).1) (fun i => (hc1 i).2)
      rwa [← SCAng.fwd_eq] at hmono

/-! ### Shell coordinates indexed by the shell sites -/

private abbrev Shl (n L : ℕ) : Type := {s : Pos n // s ∈ leaves (full L : PTree n)}

private def extL {L : ℕ} (x : Shl n L → ℝ) (γ : Pos n) : ℝ :=
  if h : γ ∈ leaves (full L : PTree n) then x ⟨γ, h⟩ else 0

private def resL (L : ℕ) (t : Pos n → ℝ) : Shl n L → ℝ := fun v => t v.1

private lemma extL_mem {L : ℕ} (x : Shl n L → ℝ) {γ : Pos n}
    (h : γ ∈ leaves (full L : PTree n)) : extL x γ = x ⟨γ, h⟩ := by
  simp [extL, h]

private lemma extL_not_mem {L : ℕ} (x : Shl n L → ℝ) {γ : Pos n}
    (h : γ ∉ leaves (full L : PTree n)) : extL x γ = 0 := by
  simp [extL, h]

private lemma extL_resL {L : ℕ} (t : Pos n → ℝ) {δ : Pos n} (h : δ.length = L) :
    extL (resL L t) δ = t δ := by
  rw [extL_mem _ ((mem_leaves_full L δ).2 h)]; rfl

private def shiftL (j : Fin (n + 1)) (L : ℕ) (x : Shl n (L + 1) → ℝ) : Shl n L → ℝ :=
  fun v => x ⟨j :: v.1, (mem_leaves_full (L + 1) (j :: v.1)).2
    (by simp [(mem_leaves_full L v.1).1 v.2])⟩

private lemma extL_shiftL (j : Fin (n + 1)) (L : ℕ) (x : Shl n (L + 1) → ℝ) (δ : Pos n) :
    extL (shiftL j L x) δ = extL x (j :: δ) := by
  by_cases h : δ.length = L
  · rw [extL_mem _ ((mem_leaves_full L δ).2 h),
      extL_mem _ ((mem_leaves_full (L + 1) (j :: δ)).2 (by simp [h]))]
    rfl
  · rw [extL_not_mem _ (fun hc => h ((mem_leaves_full L δ).1 hc)),
      extL_not_mem _ (fun hc => h (by
        have := (mem_leaves_full (L + 1) (j :: δ)).1 hc
        simp at this
        omega))]

private lemma extL_shiftL_fun (j : Fin (n + 1)) (L : ℕ) (x : Shl n (L + 1) → ℝ) :
    (fun δ => extL x (j :: δ)) = extL (shiftL j L x) := by
  funext δ; exact (extL_shiftL j L x δ).symm

private def boxL (n L : ℕ) : Set (Shl n L → ℝ) := Set.univ.pi fun _ => Set.Icc 0 (bet n)

private lemma mem_boxL {L : ℕ} {x : Shl n L → ℝ} :
    x ∈ boxL n L ↔ ∀ v, x v ∈ Set.Icc (0 : ℝ) (bet n) := by
  constructor
  · intro hx v; exact hx v (Set.mem_univ v)
  · intro hx v _; exact hx v

private lemma shiftL_mem (j : Fin (n + 1)) (L : ℕ) {x : Shl n (L + 1) → ℝ}
    (hx : x ∈ boxL n (L + 1)) : shiftL j L x ∈ boxL n L :=
  mem_boxL.2 fun _v => mem_boxL.1 hx _

private lemma extL_bounds (hd : 2 ≤ n + 1) {L : ℕ} {x : Shl n L → ℝ} (hx : x ∈ boxL n L) :
    ∀ δ : Pos n, 0 ≤ extL x δ ∧ extL x δ ≤ bet n := by
  intro δ
  unfold extL
  split_ifs with h
  · exact mem_boxL.1 hx ⟨δ, h⟩
  · exact ⟨le_rfl, bet_nonneg hd⟩

/-! ### Bumps in shell coordinates -/

private lemma bump_apply (t : Pos n → ℝ) (s γ : Pos n) (d : ℝ) :
    bump t s d γ = t γ + d * (if γ = s then 1 else 0) := by
  simp [bump, Pi.single_apply]

private lemma resL_bump {L : ℕ} (t : Pos n → ℝ) {s : Pos n}
    (hs : s ∈ leaves (full L : PTree n)) (d : ℝ) :
    resL L (bump t s d)
      = resL L t + d • (Pi.single (⟨s, hs⟩ : Shl n L) (1 : ℝ) : Shl n L → ℝ) := by
  funext v
  show bump t s d v.1
      = resL L t v + d * (Pi.single (⟨s, hs⟩ : Shl n L) (1 : ℝ) : Shl n L → ℝ) v
  rw [bump_apply]
  by_cases hv : v = (⟨s, hs⟩ : Shl n L)
  · subst hv
    rw [Pi.single_eq_same]
    simp [resL]
  · rw [Pi.single_eq_of_ne hv, if_neg (fun h => hv (Subtype.ext h))]
    simp [resL]

private lemma resL_bump_ne {L : ℕ} (t : Pos n → ℝ) {s : Pos n}
    (hs : s ∉ leaves (full L : PTree n)) (d : ℝ) : resL L (bump t s d) = resL L t := by
  funext v
  have hv : v.1 ≠ s := fun h => hs (h ▸ v.2)
  simp [resL, bump_apply, hv]

private lemma resL_bump_of_eq {L : ℕ} {u u' : Pos n → ℝ} (h : resL L u = resL L u')
    (s : Pos n) (d : ℝ) : resL L (bump u s d) = resL L (bump u' s d) := by
  funext v
  have hv := congrFun h v
  simp only [resL] at hv ⊢
  simp [bump_apply, hv]

/-! ### Agreement on the shell -/

private lemma fullV_ext_t : ∀ (h : ℕ) (t u : Pos n → ℝ),
    (∀ δ : Pos n, δ.length = h → t δ = u δ) →
      fullV (𝕜 := ℝ) h t = fullV (𝕜 := ℝ) h u := by
  intro h
  induction h with
  | zero => intro t u htu; exact htu [] (by simp)
  | succ h ih =>
      intro t u htu
      simp only [fullV]
      have hi (i : Fin (n + 1)) : fullV (𝕜 := ℝ) h (fun δ => t (i :: δ)) =
          fullV (𝕜 := ℝ) h (fun δ => u (i :: δ)) :=
        ih _ _ (fun δ hδ => htu (i :: δ) (by simp [hδ]))
      simp_rw [hi]

private lemma hK_ext_t {h : ℕ} {t u : Pos n → ℝ}
    (htu : ∀ δ : Pos n, δ.length = h + 1 → t δ = u δ) (τ : Pos n → Bool) (k : Fin (n + 1)) :
    hK (𝕜 := ℝ) h t τ k = hK (𝕜 := ℝ) h u τ k := by
  unfold hK
  rw [fullV_ext_t h (fun δ => t (k :: δ)) (fun δ => u (k :: δ))
    (fun δ hδ => htu (k :: δ) (by simp [hδ]))]

private lemma k2F_ext_t {h : ℕ} {t u : Pos n → ℝ}
    (htu : ∀ δ : Pos n, δ.length = h + 1 → t δ = u δ) (τ : Pos n → Bool) (j : Fin (n + 1))
    (s : Pos n) : k2F (𝕜 := ℝ) h t τ j s = k2F (𝕜 := ℝ) h u τ j s := by
  have h1 (τ' : Pos n → Bool) (k : Fin (n + 1)) :
      hK (𝕜 := ℝ) h t τ' k = hK (𝕜 := ℝ) h u τ' k := hK_ext_t htu τ' k
  unfold k2F
  rw [fullV_ext_t (h + 1) t u htu, fullV_ext_t h (fun δ => t (j :: δ)) (fun δ => u (j :: δ))
    (fun δ hδ => htu (j :: δ) (by simp [hδ]))]
  simp_rw [h1]

private lemma blkA_ext_t : ∀ (L : ℕ) (t u : Pos n → ℝ),
    (∀ δ : Pos n, δ.length = L → t δ = u δ) → ∀ (τ : Pos n → Bool) (s : Pos n),
      blkA (𝕜 := ℝ) L t τ s = blkA (𝕜 := ℝ) L u τ s := by
  intro L
  induction L with
  | zero => intro t u _ τ s; rfl
  | succ L ih =>
      intro t u htu τ s
      cases s with
      | nil => rfl
      | cons j s' =>
          simp only [blkA]
          rw [k2F_ext_t htu τ j (j :: s'),
            ih (fun δ => t (j :: δ)) (fun δ => u (j :: δ))
              (fun δ hδ => htu (j :: δ) (by simp [hδ])) (fun δ => τ (j :: δ)) s']

private lemma blkW_ext_t {L : ℕ} {t u : Pos n → ℝ}
    (htu : ∀ δ : Pos n, δ.length = L → t δ = u δ) (σ : Pos n → Bool) (I : Finset (Pos n)) :
    blkW (𝕜 := ℝ) L t σ I = blkW (𝕜 := ℝ) L u σ I := by
  unfold blkW
  rw [fullV_ext_t L t u htu]
  congr 1
  refine sum_congr rfl fun s hs => ?_
  have hlen : s.length = L := (mem_leaves_full L s).1 hs
  rw [blkA_ext_t L t u htu σ s, htu s hlen]

private lemma blkC_ext_t {L : ℕ} {t u : Pos n → ℝ}
    (htu : ∀ δ : Pos n, δ.length = L → t δ = u δ) (σ : Pos n → Bool) (z : Pos n) :
    blkC (𝕜 := ℝ) L t σ z = blkC (𝕜 := ℝ) L u σ z := by
  unfold blkC
  congr 1
  funext I
  exact blkW_ext_t htu σ I.1


/-! ### Differentiability at a box point -/

private lemma cda_extL (L : ℕ) (γ : Pos n) (x₀ : Shl n L → ℝ) :
    ContDiffAt ℝ 2 (fun x : Shl n L → ℝ => extL x γ) x₀ := by
  unfold extL
  split_ifs with h
  · fun_prop
  · exact contDiffAt_const

private lemma cda_shiftL (j : Fin (n + 1)) (L : ℕ) (x₀ : Shl n (L + 1) → ℝ) :
    ContDiffAt ℝ 2 (shiftL j L) x₀ := by
  rw [contDiffAt_pi]
  intro v
  simp only [shiftL]
  fun_prop

private lemma cda_fullV (hd : 2 ≤ n + 1) : ∀ (L : ℕ) (x₀ : Shl n L → ℝ), x₀ ∈ boxL n L →
    ContDiffAt ℝ 2 (fun x : Shl n L → ℝ => fullV (𝕜 := ℝ) L (extL x)) x₀ := by
  intro L
  induction L with
  | zero => intro x₀ _; exact cda_extL 0 [] x₀
  | succ L ih =>
      intro x₀ hx₀
      have hrec (j : Fin (n + 1)) : ContDiffAt ℝ 2
          (fun x : Shl n (L + 1) → ℝ => fullV (𝕜 := ℝ) L (fun δ => extL x (j :: δ))) x₀ := by
        have hc := (ih (shiftL j L x₀) (shiftL_mem j L hx₀)).comp x₀ (cda_shiftL j L x₀)
        simpa only [Function.comp_def, ← extL_shiftL_fun] using hc
      have hprod : ContDiffAt ℝ 2
          (fun x : Shl n (L + 1) → ℝ =>
            ∏ i, (1 - fullV (𝕜 := ℝ) L (fun δ => extL x (i :: δ)))) x₀ := by
        fun_prop (disch := exact hrec _)
      have hp0 : 0 ≤ ∏ i : Fin (n + 1),
          (1 - fullV (𝕜 := ℝ) L (fun δ => extL x₀ (i :: δ))) := by
        refine prod_nonneg fun i _ => ?_
        have h2 := (fullV_le_bet hd L (fun δ => extL x₀ (i :: δ))
          (fun δ => extL_bounds hd hx₀ (i :: δ))).2
        have hb := bet_lt_one hd
        linarith
      have hden : (1 : ℝ) + lamc (n + 1) *
          ∏ i, (1 - fullV (𝕜 := ℝ) L (fun δ => extL x₀ (i :: δ))) ≠ 0 := by
        have h3 : 0 ≤ lamc (n + 1) * ∏ i : Fin (n + 1),
            (1 - fullV (𝕜 := ℝ) L (fun δ => extL x₀ (i :: δ))) :=
          mul_nonneg (lamc_pos hd).le hp0
        intro hcon; linarith
      have hfun : (fun x : Shl n (L + 1) → ℝ => fullV (𝕜 := ℝ) (L + 1) (extL x))
          = fun x : Shl n (L + 1) → ℝ => SCAng.fwdV (lamc (n + 1))
              (fun i => fullV (𝕜 := ℝ) L (fun δ => extL x (i :: δ))) := by
        funext x
        simp only [fullV]
        exact psiK_realN _
      rw [hfun]
      unfold SCAng.fwdV
      exact (contDiffAt_const.mul hprod).div
        (contDiffAt_const.add (contDiffAt_const.mul hprod)) hden

private lemma fullV_shift_lt_one (hd : 2 ≤ n + 1) {L : ℕ} {x₀ : Shl n L → ℝ}
    (hx₀ : x₀ ∈ boxL n L) (h : ℕ) (k : Fin (n + 1)) :
    (1 : ℝ) - fullV (𝕜 := ℝ) h (fun δ => extL x₀ (k :: δ)) ≠ 0 := by
  have h2 := (fullV_le_bet hd h (fun δ => extL x₀ (k :: δ))
    (fun δ => extL_bounds hd hx₀ (k :: δ))).2
  have hb := bet_lt_one hd
  intro hcon; linarith

private lemma cda_hK (hd : 2 ≤ n + 1) (h : ℕ) (τ : Pos n → Bool) (k : Fin (n + 1))
    (x₀ : Shl n (h + 1) → ℝ) (hx₀ : x₀ ∈ boxL n (h + 1)) :
    ContDiffAt ℝ 2 (fun x : Shl n (h + 1) → ℝ => hK (𝕜 := ℝ) h (extL x) τ k) x₀ := by
  have hv : ContDiffAt ℝ 2
      (fun x : Shl n (h + 1) → ℝ => fullV (𝕜 := ℝ) h (fun δ => extL x (k :: δ))) x₀ := by
    have hc := (cda_fullV hd h (shiftL k h x₀) (shiftL_mem k h hx₀)).comp x₀ (cda_shiftL k h x₀)
    simpa only [Function.comp_def, ← extL_shiftL_fun] using hc
  exact contDiffAt_const.div (contDiffAt_const.sub hv) (fullV_shift_lt_one hd hx₀ h k)

private lemma k2F_den_pos (hd : 2 ≤ n + 1) (h : ℕ) (τ : Pos n → Bool) (s : Pos n)
    (t : Pos n → ℝ) (ht : ∀ δ : Pos n, 0 ≤ t δ ∧ t δ ≤ bet n) :
    0 < (1 - fullV (𝕜 := ℝ) (h + 1) t) + fullV (𝕜 := ℝ) (h + 1) t *
      ∏ k, hK (𝕜 := ℝ) h t (Function.update τ s true) k := by
  have hV := fullV_le_bet hd (h + 1) t ht
  have hb := bet_lt_one hd
  have hprod : 0 ≤ ∏ k, hK (𝕜 := ℝ) h t (Function.update τ s true) k := by
    refine prod_nonneg fun k _ => ?_
    unfold hK
    refine div_nonneg ?_ ?_
    · have hnum := (fullV_mem01N hd h (fun δ => bK (𝕜 := ℝ) (Function.update τ s true (k :: δ)))
        (fun δ => by unfold bK; split_ifs <;> norm_num)).2
      linarith
    · have := (fullV_le_bet hd h (fun δ => t (k :: δ)) (fun δ => ht (k :: δ))).2
      linarith
  have hmul : 0 ≤ fullV (𝕜 := ℝ) (h + 1) t *
      ∏ k, hK (𝕜 := ℝ) h t (Function.update τ s true) k := mul_nonneg hV.1 hprod
  linarith [hV.2]

private lemma cda_k2F (hd : 2 ≤ n + 1) (h : ℕ) (τ : Pos n → Bool) (j : Fin (n + 1)) (s : Pos n)
    (x₀ : Shl n (h + 1) → ℝ) (hx₀ : x₀ ∈ boxL n (h + 1)) :
    ContDiffAt ℝ 2 (fun x : Shl n (h + 1) → ℝ => k2F (𝕜 := ℝ) h (extL x) τ j s) x₀ := by
  have hv := cda_fullV hd (h + 1) x₀ hx₀
  have hvj : ContDiffAt ℝ 2
      (fun x : Shl n (h + 1) → ℝ => fullV (𝕜 := ℝ) h (fun δ => extL x (j :: δ))) x₀ := by
    have hc := (cda_fullV hd h (shiftL j h x₀) (shiftL_mem j h hx₀)).comp x₀ (cda_shiftL j h x₀)
    simpa only [Function.comp_def, ← extL_shiftL_fun] using hc
  have hh (τ' : Pos n → Bool) (k : Fin (n + 1)) := cda_hK hd h τ' k x₀ hx₀
  have hp1 : ContDiffAt ℝ 2
      (fun x : Shl n (h + 1) → ℝ =>
        ∏ k ∈ univ.filter (· < j), hK (𝕜 := ℝ) h (extL x) τ k) x₀ := by
    fun_prop (disch := exact hh _ _)
  have hp2 : ContDiffAt ℝ 2
      (fun x : Shl n (h + 1) → ℝ =>
        ∏ k, hK (𝕜 := ℝ) h (extL x) (Function.update τ s true) k) x₀ := by
    fun_prop (disch := exact hh _ _)
  have hden : ((1 - fullV (𝕜 := ℝ) (h + 1) (extL x₀)) + fullV (𝕜 := ℝ) (h + 1) (extL x₀) *
      ∏ k, hK (𝕜 := ℝ) h (extL x₀) (Function.update τ s true) k) ≠ 0 :=
    (k2F_den_pos hd h τ s (extL x₀) (extL_bounds hd hx₀)).ne'
  exact (((hv.mul (contDiffAt_const.sub hv)).div (contDiffAt_const.sub hvj)
      (fullV_shift_lt_one hd hx₀ h j)).neg.mul hp1).div
      ((contDiffAt_const.sub hv).add (hv.mul hp2)) hden

private lemma cda_blkA (hd : 2 ≤ n + 1) : ∀ (L : ℕ) (τ : Pos n → Bool) (s : Pos n)
    (x₀ : Shl n L → ℝ), x₀ ∈ boxL n L →
      ContDiffAt ℝ 2 (fun x : Shl n L → ℝ => blkA (𝕜 := ℝ) L (extL x) τ s) x₀ := by
  intro L
  induction L with
  | zero =>
      intro τ s x₀ _
      simp only [blkA]
      split_ifs <;> exact contDiffAt_const
  | succ L ih =>
      intro τ s x₀ hx₀
      cases s with
      | nil => exact contDiffAt_const
      | cons j s' =>
          have hrec : ContDiffAt ℝ 2
              (fun x : Shl n (L + 1) → ℝ =>
                blkA (𝕜 := ℝ) L (fun δ => extL x (j :: δ)) (fun δ => τ (j :: δ)) s') x₀ := by
            have hc := (ih (fun δ => τ (j :: δ)) s' (shiftL j L x₀)
              (shiftL_mem j L hx₀)).comp x₀ (cda_shiftL j L x₀)
            simpa only [Function.comp_def, ← extL_shiftL_fun] using hc
          simpa only [blkA] using (cda_k2F hd L τ j (j :: s') x₀ hx₀).mul hrec

private lemma cda_blkW (hd : 2 ≤ n + 1) (L : ℕ) (σ : Pos n → Bool) (I : Finset (Pos n))
    (x₀ : Shl n L → ℝ) (hx₀ : x₀ ∈ boxL n L) :
    ContDiffAt ℝ 2 (fun x : Shl n L → ℝ => blkW (𝕜 := ℝ) L (extL x) σ I) x₀ := by
  apply ContDiffAt.sub
  · exact (cda_fullV hd L x₀ hx₀).sub contDiffAt_const
  · apply ContDiffAt.sum
    intro s _
    apply (cda_blkA hd L σ s x₀ hx₀).mul
    exact ((cda_extL L s x₀).mul (contDiffAt_const.sub contDiffAt_const)).sub contDiffAt_const

private lemma cda_blkC (hd : 2 ≤ n + 1) (L : ℕ) (σ : Pos n → Bool) (z : Pos n)
    (x₀ : Shl n L → ℝ) (hx₀ : x₀ ∈ boxL n L) :
    ContDiffAt ℝ 2 (fun x : Shl n L → ℝ => blkC (𝕜 := ℝ) L (extL x) σ z) x₀ := by
  classical
  let S := blkFree L σ
  let μ := hcWt (tG n) S (fun _ => lamc (n + 1))
  let P := poissonSolve (𝕜 := ℝ) μ (hcAgree (tG n) S) S
  have hW : ContDiffAt ℝ 2
      (fun x : Shl n L → ℝ => fun I : hcΩ (tG n) S => blkW (𝕜 := ℝ) L (extL x) σ I.1) x₀ := by
    rw [contDiffAt_pi]
    intro I
    exact cda_blkW hd L σ I.1 x₀ hx₀
  have hP : ContDiffAt ℝ 2
      (fun x : Shl n L → ℝ => P (fun I : hcΩ (tG n) S => blkW (𝕜 := ℝ) L (extL x) σ I.1)) x₀ :=
    (LinearMap.toContinuousLinearMap P).contDiff.contDiffAt.comp _ hW
  unfold blkC poisC
  apply ContDiffAt.sub <;> unfold gExt <;> split_ifs with hmem
  · exact contDiffAt_pi.mp hP (⟨insert z ((blkOcc (n := n) L σ).erase z), hmem⟩ : hcΩ (tG n) S)
  · exact contDiffAt_const
  · exact contDiffAt_pi.mp hP (⟨(blkOcc (n := n) L σ).erase z, hmem⟩ : hcΩ (tG n) S)
  · exact contDiffAt_const


/-! ### Agreement in the spins -/

private lemma hK_ext_tau {h : ℕ} {τ τ' : Pos n → Bool}
    (hτ : ∀ δ : Pos n, δ.length = h + 1 → τ δ = τ' δ) (t : Pos n → ℝ) (k : Fin (n + 1)) :
    hK (𝕜 := ℝ) h t τ k = hK (𝕜 := ℝ) h t τ' k := by
  unfold hK
  rw [fullV_ext_t h (fun δ => bK (𝕜 := ℝ) (τ (k :: δ))) (fun δ => bK (𝕜 := ℝ) (τ' (k :: δ)))
    (fun δ hδ => by rw [hτ (k :: δ) (by simp [hδ])])]

private lemma k2F_ext_tau {h : ℕ} {τ τ' : Pos n → Bool}
    (hτ : ∀ δ : Pos n, δ.length = h + 1 → τ δ = τ' δ) (t : Pos n → ℝ)
    (j : Fin (n + 1)) (s : Pos n) :
    k2F (𝕜 := ℝ) h t τ j s = k2F (𝕜 := ℝ) h t τ' j s := by
  classical
  have h1 (k : Fin (n + 1)) : hK (𝕜 := ℝ) h t τ k = hK (𝕜 := ℝ) h t τ' k := hK_ext_tau hτ t k
  have h2 (k : Fin (n + 1)) : hK (𝕜 := ℝ) h t (Function.update τ s true) k =
      hK (𝕜 := ℝ) h t (Function.update τ' s true) k := by
    refine hK_ext_tau ?_ t k
    intro δ hδ
    by_cases hδs : δ = s
    · subst hδs; simp
    · simp [Function.update_of_ne hδs, hτ δ hδ]
  unfold k2F
  simp_rw [h1, h2]

private lemma blkA_ext_tau : ∀ (L : ℕ) (t : Pos n → ℝ) (τ τ' : Pos n → Bool),
    (∀ δ : Pos n, δ.length = L → τ δ = τ' δ) → ∀ s : Pos n,
      blkA (𝕜 := ℝ) L t τ s = blkA (𝕜 := ℝ) L t τ' s := by
  intro L
  induction L with
  | zero => intro t τ τ' _ s; rfl
  | succ L ih =>
      intro t τ τ' hτ s
      cases s with
      | nil => rfl
      | cons j s' =>
          simp only [blkA]
          rw [k2F_ext_tau hτ t j (j :: s')]
          congr 1
          exact ih (fun δ => t (j :: δ)) (fun δ => τ (j :: δ)) (fun δ => τ' (j :: δ))
            (fun δ hδ => hτ (j :: δ) (by simp [hδ])) s'

private lemma blkA_zero_len : ∀ (L : ℕ) (t : Pos n → ℝ) (τ : Pos n → Bool) (s : Pos n),
    s.length ≠ L → blkA (𝕜 := ℝ) L t τ s = 0 := by
  intro L
  induction L with
  | zero =>
      intro t τ s hs
      cases s with
      | nil => exact (hs rfl).elim
      | cons j s => rfl
  | succ L ih =>
      intro t τ s hs
      cases s with
      | nil => rfl
      | cons j s' =>
          simp only [blkA]
          rw [ih (fun δ => t (j :: δ)) (fun δ => τ (j :: δ)) s' (by simp at hs; omega), mul_zero]

private lemma mem_blockPosL (L : ℕ) (γ : Pos n) : γ ∈ blockPos n L ↔ γ.length ≤ L := by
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
  refine and_congr_right fun hγ => ?_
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

private lemma blkW_ext_sigma {L : ℕ} {σ σ' : Pos n → Bool}
    (h : ∀ γ ∈ blockPos n L, σ γ = σ' γ) (t : Pos n → ℝ) (I : Finset (Pos n)) :
    blkW (𝕜 := ℝ) L t σ I = blkW (𝕜 := ℝ) L t σ' I := by
  have hτ : ∀ δ : Pos n, δ.length = L → σ δ = σ' δ := by
    intro δ hδ
    exact h δ (mem_union_right _ (by simpa only [mem_leaves_full] using hδ))
  have hp (s : Pos n) (hs : s ∈ leaves (full L : PTree n)) :
      parS false (blkSpin L σ I) s = parS false (blkSpin L σ' I) s := by
    unfold parS
    split_ifs with hs0
    · rfl
    · refine blkSpin_ext h I _ ?_
      refine (mem_blockPosL L _).2 ?_
      have hlen : s.length = L := by simpa only [mem_leaves_full] using hs
      rw [List.length_dropLast, hlen]
      omega
  unfold blkW
  rw [blkSpin_ext h I [] ((mem_blockPosL L []).2 (by simp))]
  refine congrArg (fun q => (fullV (𝕜 := ℝ) L t - bK (blkSpin L σ' I [])) - q) ?_
  refine sum_congr rfl fun s hs => ?_
  rw [blkA_ext_tau L t σ σ' hτ s, hp s hs, h s (mem_union_right _ hs)]

private lemma blkC_ext_sigma {L : ℕ} {σ σ' : Pos n → Bool}
    (h : ∀ γ ∈ blockPos n L, σ γ = σ' γ) (t : Pos n → ℝ) (z : Pos n) :
    blkC (𝕜 := ℝ) L t σ z = blkC (𝕜 := ℝ) L t σ' z := by
  unfold blkC
  rw [blkFree_ext h, blkOcc_ext h]
  congr 1
  funext I
  exact blkW_ext_sigma h t I.1

private lemma poisC_outsideL {S I : Finset (Pos n)} {z : Pos n}
    (hzS : z ∉ S) (hzI : z ∉ I) (W : hcΩ (tG n) S → ℝ) :
    poisC W I z = -gExt (tG n)
      (poissonSolve (hcWt (tG n) S (fun _ => lamc (n + 1))) (hcAgree (tG n) S) S W) I := by
  unfold poisC
  rw [Finset.erase_eq_of_notMem hzI]
  have hbad : insert z I ∉ indepSets (tG n) S := by
    intro hmem
    exact hzS (((mem_indepSets_iff (tG n)).1 hmem).1 (mem_insert_self z I))
  simp [gExt, hbad]

private lemma blkC_outsideL (L : ℕ) (t : Pos n → ℝ) (σ : Pos n → Bool) {z w : Pos n}
    (hz : z ∉ blockPos n L) (hw : w ∉ blockPos n L) :
    blkC (𝕜 := ℝ) L t σ z = blkC (𝕜 := ℝ) L t σ w := by
  have hzS : z ∉ blkFree L σ := fun hmem => hz (mem_union_left _ (mem_filter.1 hmem).1)
  have hwS : w ∉ blkFree L σ := fun hmem => hw (mem_union_left _ (mem_filter.1 hmem).1)
  have hzI : z ∉ blkOcc L σ := fun hmem => hz (mem_union_left _ (mem_filter.1 hmem).1)
  have hwI : w ∉ blkOcc L σ := fun hmem => hw (mem_union_left _ (mem_filter.1 hmem).1)
  unfold blkC
  rw [poisC_outsideL hzS hzI, poisC_outsideL hwS hwI]

/-! ### The finite index families -/

private def leafSpinL {L : ℕ} (τ : Shl n L → Bool) (γ : Pos n) : Bool :=
  if h : γ ∈ leaves (full L : PTree n) then τ ⟨γ, h⟩ else false

private abbrev AIdxL (n L : ℕ) : Type := Option ((Shl n L → Bool) × Shl n L)

private def aFunL {L : ℕ} (q : AIdxL n L) (x : Shl n L → ℝ) : ℝ :=
  match q with
  | none => 0
  | some (τ, s) => blkA (𝕜 := ℝ) L (extL x) (leafSpinL τ) s.1

private def qA (L : ℕ) (τ : Pos n → Bool) (s : Pos n) : AIdxL n L :=
  if h : s ∈ leaves (full L : PTree n) then some ((fun v : Shl n L => τ v.1), ⟨s, h⟩) else none

private lemma blkA_eq_aFunL (L : ℕ) (u : Pos n → ℝ) (τ : Pos n → Bool) (s : Pos n) :
    blkA (𝕜 := ℝ) L u τ s = aFunL (qA L τ s) (resL L u) := by
  classical
  rw [blkA_ext_t L u (extL (resL L u)) (fun δ hδ => (extL_resL u hδ).symm) τ s]
  unfold qA
  split_ifs with h
  · refine blkA_ext_tau L (extL (resL L u)) τ (leafSpinL (fun v : Shl n L => τ v.1)) ?_ s
    intro δ hδ
    have hm : δ ∈ leaves (full L : PTree n) := (mem_leaves_full L δ).2 hδ
    simp [leafSpinL, hm]
  · exact blkA_zero_len L _ τ s fun hlen => h ((mem_leaves_full L s).2 hlen)

private abbrev Blk (n L : ℕ) : Type := {γ : Pos n // γ ∈ blockPos n L}

private def blockSpinL {L : ℕ} (σ : Blk n L → Bool) (γ : Pos n) : Bool :=
  if h : γ ∈ blockPos n L then σ ⟨γ, h⟩ else false

private def outPosL (n L : ℕ) : Pos n := List.replicate (L + 1) 0

private lemma outPosL_not_mem (L : ℕ) : outPosL n L ∉ blockPos n L := by
  rw [mem_blockPosL]
  simp [outPosL]

private abbrev BIdxL (n L : ℕ) : Type := (Blk n L → Bool) × Option (Blk n L)

private def cFunL {L : ℕ} (q : BIdxL n L) (x : Shl n L → ℝ) : ℝ :=
  blkC (𝕜 := ℝ) L (extL x) (blockSpinL q.1)
    (match q.2 with | none => outPosL n L | some z => z.1)

private def qC (L : ℕ) (σ : Pos n → Bool) (z : Pos n) : BIdxL n L :=
  ((fun v : Blk n L => σ v.1), if h : z ∈ blockPos n L then some ⟨z, h⟩ else none)

private lemma blkC_eq_cFunL (L : ℕ) (u : Pos n → ℝ) (σ : Pos n → Bool) (z : Pos n) :
    blkC (𝕜 := ℝ) L u σ z = cFunL (qC L σ z) (resL L u) := by
  classical
  rw [blkC_ext_t (L := L) (t := u) (u := extL (resL L u))
    (fun δ hδ => (extL_resL u hδ).symm) σ z,
    blkC_ext_sigma (σ' := blockSpinL (fun v : Blk n L => σ v.1))
      (fun γ hγ => by simp [blockSpinL, hγ]) (extL (resL L u)) z]
  unfold cFunL qC
  split_ifs with h
  · rfl
  · exact blkC_outsideL L _ _ h (outPosL_not_mem L)

private def vFunL (L : ℕ) (x : Shl n L → ℝ) : ℝ := fullV (𝕜 := ℝ) L (extL x)

private lemma fullV_eq_vFunL (L : ℕ) (u : Pos n → ℝ) :
    fullV (𝕜 := ℝ) L u = vFunL L (resL L u) :=
  fullV_ext_t L u (extL (resL L u)) (fun _ hδ => (extL_resL u hδ).symm)


/-! ### The mean-value bound on a compact convex set -/

section
variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set X} {f : X → E}

private theorem compact_increment_bound (hK : IsCompact K) (hconv : Convex ℝ K)
    (hdiff : ∀ x ∈ K, DifferentiableAt ℝ f x) (hc : ContinuousOn (fderiv ℝ f) K) :
    ∃ M : ℝ, ∀ x ∈ K, ∀ v : X, x + v ∈ K → ‖f (x + v) - f x‖ ≤ M * ‖v‖ := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨M, ?_⟩
  intro x hx v hv
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℝ) (f := f) (x := x) (y := x + v) hdiff hM hconv hx hv
  rw [add_sub_cancel_left] at h
  exact h

set_option maxHeartbeats 600000 in
/-- Apply the mean-value bound to a translated difference on a segment. -/
private theorem mixed_increment_bound (hconv : Convex ℝ K)
    (hdiff : ∀ x ∈ K, DifferentiableAt ℝ f x) {M : ℝ}
    (hL : ∀ x ∈ K, ∀ w : X, x + w ∈ K →
      ‖fderiv ℝ f (x + w) - fderiv ℝ f x‖ ≤ M * ‖w‖)
    {x v w : X} (hx : x ∈ K) (hv : x + v ∈ K)
    (hw : x + w ∈ K) (hvw : x + v + w ∈ K) :
    ‖f (x + v + w) - f (x + v) - f (x + w) + f x‖ ≤ M * ‖v‖ * ‖w‖ := by
  let S := segment ℝ x (x + v)
  let g : X → E := (fun z => f (z + w)) - f
  let D := fun z : X => fderiv ℝ f (z + w) - fderiv ℝ f z
  have hSK : S ⊆ K := hconv.segment_subset hx hv
  have hshift : ∀ y ∈ S, y + w ∈ K := by
    intro y hy
    refine hconv.segment_subset hw hvw ?_
    rw [add_comm y w, add_comm x w, add_comm (x + v) w]
    exact (mem_segment_translate ℝ w (x := y) (b := x) (c := x + v)).mpr hy
  have hg : ∀ y ∈ S, HasFDerivWithinAt g (D y) S y := by
    intro y hy
    have h1 : HasFDerivAt (fun z => f (z + w)) (fderiv ℝ f (y + w)) y :=
      (hasFDerivAt_comp_add_right (𝕜 := ℝ) (f := f) (x := y) w).mpr
        (hdiff (y + w) (hshift y hy)).hasFDerivAt
    exact (h1.sub (hdiff y (hSK hy)).hasFDerivAt).hasFDerivWithinAt
  have hD : ∀ y ∈ S, ‖D y‖ ≤ M * ‖w‖ :=
    fun y hy => hL y (hSK hy) w (hshift y hy)
  have hm := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (𝕜 := ℝ) (f := g) (f' := D) (s := S) (x := x) (y := x + v) hg hD
    (convex_segment x (x + v)) (left_mem_segment ℝ x (x + v))
    (right_mem_segment ℝ x (x + v))
  rw [add_sub_cancel_left, mul_right_comm M] at hm
  have hrw : f (x + v + w) - f (x + v) - f (x + w) + f x =
      (f (x + v + w) - f (x + v)) - (f (x + w) - f x) := by abel
  rw [hrw]
  exact hm

end

set_option maxHeartbeats 600000 in
private theorem diff2_bound {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (ι → ℝ) → E) (K : Set (ι → ℝ)) (hK : IsCompact K) (hconv : Convex ℝ K)
    (hf : ∀ x ∈ K, ContDiffAt ℝ 2 f x) :
    ∃ M : ℝ, 0 ≤ M ∧
      (∀ x ∈ K, ∀ (i : ι) (a : ℝ), x + a • Pi.single i 1 ∈ K →
        ‖f (x + a • Pi.single i 1) - f x‖ ≤ M * |a|) ∧
      (∀ x ∈ K, ∀ (i j : ι) (a b : ℝ), x + a • Pi.single i 1 ∈ K →
        x + b • Pi.single j 1 ∈ K → x + a • Pi.single i 1 + b • Pi.single j 1 ∈ K →
        ‖f (x + a • Pi.single i 1 + b • Pi.single j 1) - f (x + a • Pi.single i 1)
          - f (x + b • Pi.single j 1) + f x‖ ≤ M * |a| * |b|) := by
  classical
  have hdiff : ∀ x ∈ K, DifferentiableAt ℝ f x :=
    fun x hx => (hf x hx).differentiableAt (by norm_num)
  have hfd1 : ∀ x ∈ K, ContDiffAt ℝ 1 (fderiv ℝ f) x :=
    fun x hx => (hf x hx).fderiv_right (by norm_num)
  have hdiff2 : ∀ x ∈ K, DifferentiableAt ℝ (fderiv ℝ f) x :=
    fun x hx => (hfd1 x hx).differentiableAt (by norm_num)
  obtain ⟨M₁, hM₁⟩ := compact_increment_bound (f := f) hK hconv hdiff
    (fun x hx => (hfd1 x hx).continuousAt.continuousWithinAt)
  obtain ⟨M₂, hM₂⟩ := compact_increment_bound (f := fderiv ℝ f) hK hconv hdiff2
    (fun x hx =>
      ((hfd1 x hx).fderiv_right (m := 0) (by norm_num)).continuousAt.continuousWithinAt)
  refine ⟨max (max M₁ M₂) 0, le_max_right _ _, ?_, ?_⟩
  · intro x hx i a hxa
    have h := hM₁ x hx (a • Pi.single i 1) hxa
    simp only [norm_smul, Pi.norm_single, norm_one, mul_one, Real.norm_eq_abs] at h
    exact h.trans (mul_le_mul_of_nonneg_right ((le_max_left M₁ M₂).trans (le_max_left _ _))
      (abs_nonneg a))
  · intro x hx i j a b hxa hxb hxab
    have h := mixed_increment_bound (f := f) (x := x)
      (v := a • Pi.single i 1) (w := b • Pi.single j 1)
      hconv hdiff hM₂ hx hxa hxb hxab
    simp only [norm_smul, Pi.norm_single, norm_one, mul_one, Real.norm_eq_abs] at h
    have hle : M₂ ≤ max (max M₁ M₂) 0 := (le_max_right M₁ M₂).trans (le_max_left _ _)
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hle (abs_nonneg a)) (abs_nonneg b))

private lemma mono_bound {M M' a b c : ℝ} (h : a ≤ M * b * c) (hMM : M ≤ M') (hb : 0 ≤ b)
    (hc : 0 ≤ c) : a ≤ M' * b * c :=
  h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMM hb) hc)

private lemma mono_bound1 {M M' a b : ℝ} (h : a ≤ M * b) (hMM : M ≤ M') (hb : 0 ≤ b) :
    a ≤ M' * b := h.trans (mul_le_mul_of_nonneg_right hMM hb)

private lemma abs_four_le {ι : Type*} [Fintype ι] {u v w y : ι → ℝ} {C : ℝ}
    (h : ‖u - v - w + y‖ ≤ C) (q : ι) : |u q - v q - w q + y q| ≤ C := by
  refine le_trans ?_ h
  have hle := norm_le_pi_norm (u - v - w + y) q
  simpa using hle

private lemma abs_two_le {ι : Type*} [Fintype ι] {u v : ι → ℝ} {C : ℝ}
    (h : ‖u - v‖ ≤ C) (q : ι) : |u q - v q| ≤ C := by
  refine le_trans ?_ h
  have hle := norm_le_pi_norm (u - v) q
  simpa using hle

/-! ### The uniform block bound -/

private lemma box_diff_bound (hd : 2 ≤ n + 1) {L : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (F : (Shl n L → ℝ) → E)
    (hF : ∀ x ∈ boxL n L, ContDiffAt ℝ 2 F x) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (t : Pos n → ℝ) (s₁ s₂ : Pos n) (δ₁ δ₂ : ℝ),
      (∀ s ∈ leaves (full L : PTree n), t s ∈ SCAng.sandI (n + 1) 1 ∧
        bump t s₁ δ₁ s ∈ SCAng.sandI (n + 1) 1 ∧ bump t s₂ δ₂ s ∈ SCAng.sandI (n + 1) 1 ∧
        bump (bump t s₁ δ₁) s₂ δ₂ s ∈ SCAng.sandI (n + 1) 1) →
      ‖F (resL L (bump (bump t s₁ δ₁) s₂ δ₂)) - F (resL L (bump t s₁ δ₁))
          - F (resL L (bump t s₂ δ₂)) + F (resL L t)‖ ≤ M * |δ₁| * |δ₂| ∧
        ‖F (resL L (bump t s₁ δ₁)) - F (resL L t)‖ ≤ M * |δ₁| := by
  classical
  obtain ⟨M, hM0, h1, h2⟩ := diff2_bound F (boxL n L)
    (isCompact_univ_pi fun _ => isCompact_Icc) (convex_pi fun _ _ => convex_Icc _ _) hF
  refine ⟨M, hM0, ?_⟩
  intro t s₁ s₂ δ₁ δ₂ hmem
  have hbox : ∀ u : Pos n → ℝ, (∀ s ∈ leaves (full L : PTree n), u s ∈ SCAng.sandI (n + 1) 1) →
      resL L u ∈ boxL n L := by
    intro u hu
    exact mem_boxL.2 fun v => Set.mem_Icc.2 ((mem_sand_iff hd _).1 (hu v.1 v.2))
  have hx : resL L t ∈ boxL n L := hbox t fun s hs => (hmem s hs).1
  have hx1 : resL L (bump t s₁ δ₁) ∈ boxL n L := hbox _ fun s hs => (hmem s hs).2.1
  have hx2 : resL L (bump t s₂ δ₂) ∈ boxL n L := hbox _ fun s hs => (hmem s hs).2.2.1
  have hx12 : resL L (bump (bump t s₁ δ₁) s₂ δ₂) ∈ boxL n L :=
    hbox _ fun s hs => (hmem s hs).2.2.2
  by_cases hs₁ : s₁ ∈ leaves (full L : PTree n)
  · have e1 := resL_bump t hs₁ δ₁
    rw [e1] at hx1
    by_cases hs₂ : s₂ ∈ leaves (full L : PTree n)
    · have e2 := resL_bump t hs₂ δ₂
      have e12 : resL L (bump (bump t s₁ δ₁) s₂ δ₂)
          = resL L t + δ₁ • (Pi.single (⟨s₁, hs₁⟩ : Shl n L) (1 : ℝ) : Shl n L → ℝ)
            + δ₂ • (Pi.single (⟨s₂, hs₂⟩ : Shl n L) (1 : ℝ) : Shl n L → ℝ) := by
        rw [resL_bump _ hs₂ δ₂, e1]
      rw [e2] at hx2
      rw [e12] at hx12
      rw [e1, e2, e12]
      exact ⟨h2 _ hx _ _ δ₁ δ₂ hx1 hx2 hx12, h1 _ hx _ δ₁ hx1⟩
    · have e2 := resL_bump_ne t hs₂ δ₂
      have e12 : resL L (bump (bump t s₁ δ₁) s₂ δ₂) = resL L (bump t s₁ δ₁) :=
        resL_bump_ne _ hs₂ δ₂
      refine ⟨?_, ?_⟩
      · have hz : F (resL L (bump (bump t s₁ δ₁) s₂ δ₂)) - F (resL L (bump t s₁ δ₁))
            - F (resL L (bump t s₂ δ₂)) + F (resL L t) = 0 := by
          rw [e12, e2]; abel
        rw [hz, norm_zero]
        exact mul_nonneg (mul_nonneg hM0 (abs_nonneg _)) (abs_nonneg _)
      · rw [e1]
        exact h1 _ hx _ δ₁ hx1
  · have e1 := resL_bump_ne t hs₁ δ₁
    have e12 : resL L (bump (bump t s₁ δ₁) s₂ δ₂) = resL L (bump t s₂ δ₂) :=
      resL_bump_of_eq e1 s₂ δ₂
    refine ⟨?_, ?_⟩
    · have hz : F (resL L (bump (bump t s₁ δ₁) s₂ δ₂)) - F (resL L (bump t s₁ δ₁))
          - F (resL L (bump t s₂ δ₂)) + F (resL L t) = 0 := by
        rw [e12, e1]; abel
      rw [hz, norm_zero]
      exact mul_nonneg (mul_nonneg hM0 (abs_nonneg _)) (abs_nonneg _)
    · have hz : F (resL L (bump t s₁ δ₁)) - F (resL L t) = 0 := by rw [e1]; abel
      rw [hz, norm_zero]
      exact mul_nonneg hM0 (abs_nonneg _)

/-! ### The node -/

/-- **Node K6-MIXED-BLOCK** (`SCProjNodes.lean:633`; source `proof/projection.md:89`). -/
theorem k6_mixed_block_proof (hd : 2 ≤ n + 1) : MixedBlock n := by
  classical
  intro L
  have hFA : ∀ x ∈ boxL n L,
      ContDiffAt ℝ 2 (fun x : Shl n L → ℝ => fun q : AIdxL n L => aFunL q x) x := by
    intro x hx
    rw [contDiffAt_pi]
    rintro (_ | ⟨τ, s⟩)
    · exact contDiffAt_const
    · exact cda_blkA hd L (leafSpinL τ) s.1 x hx
  have hFB : ∀ x ∈ boxL n L,
      ContDiffAt ℝ 2 (fun x : Shl n L → ℝ => fun q : BIdxL n L => cFunL q x) x := by
    intro x hx
    rw [contDiffAt_pi]
    rintro ⟨σ, z⟩
    cases z with
    | none => exact cda_blkC hd L (blockSpinL σ) (outPosL n L) x hx
    | some z => exact cda_blkC hd L (blockSpinL σ) z.1 x hx
  have hFV : ∀ x ∈ boxL n L, ContDiffAt ℝ 2 (fun x : Shl n L → ℝ => vFunL L x) x :=
    fun x hx => cda_fullV hd L x hx
  obtain ⟨MA, hMA0, hMA⟩ := box_diff_bound hd
    (F := fun x : Shl n L → ℝ => fun q : AIdxL n L => aFunL q x) hFA
  obtain ⟨MB, hMB0, hMB⟩ := box_diff_bound hd
    (F := fun x : Shl n L → ℝ => fun q : BIdxL n L => cFunL q x) hFB
  obtain ⟨MV, hMV0, hMV⟩ := box_diff_bound hd
    (F := fun x : Shl n L → ℝ => vFunL L x) hFV
  refine ⟨max (max MA MB) MV, le_trans hMV0 (le_max_right _ _), ?_⟩
  intro t s₁ s₂ δ₁ δ₂ hmem
  have hleA : MA ≤ max (max MA MB) MV := le_trans (le_max_left _ _) (le_max_left _ _)
  have hleB : MB ≤ max (max MA MB) MV := le_trans (le_max_right _ _) (le_max_left _ _)
  have hleV : MV ≤ max (max MA MB) MV := le_max_right _ _
  obtain ⟨hA2, hA1⟩ := hMA t s₁ s₂ δ₁ δ₂ hmem
  obtain ⟨hB2, hB1⟩ := hMB t s₁ s₂ δ₁ δ₂ hmem
  obtain ⟨hV2, hV1⟩ := hMV t s₁ s₂ δ₁ δ₂ hmem
  refine ⟨fun τ s => ⟨?_, ?_⟩, fun σ z => ⟨?_, ?_⟩, ?_, ?_⟩
  · refine mono_bound ?_ hleA (abs_nonneg δ₁) (abs_nonneg δ₂)
    simpa only [sd2, blkA_eq_aFunL] using abs_four_le hA2 (qA L τ s)
  · refine mono_bound1 ?_ hleA (abs_nonneg δ₁)
    simpa only [blkA_eq_aFunL] using abs_two_le hA1 (qA L τ s)
  · refine mono_bound ?_ hleB (abs_nonneg δ₁) (abs_nonneg δ₂)
    simpa only [sd2, blkC_eq_cFunL] using abs_four_le hB2 (qC L σ z)
  · refine mono_bound1 ?_ hleB (abs_nonneg δ₁)
    simpa only [blkC_eq_cFunL] using abs_two_le hB1 (qC L σ z)
  · refine mono_bound ?_ hleV (abs_nonneg δ₁) (abs_nonneg δ₂)
    simpa only [sd2, fullV_eq_vFunL, Real.norm_eq_abs] using hV2
  · refine mono_bound1 ?_ hleV (abs_nonneg δ₁)
    simpa only [fullV_eq_vFunL, Real.norm_eq_abs] using hV1

end CritFPTAS.SC.Proj.N
