import CritFPTAS.CA1V2_P16K_I

/-!
# P16K-P4. R2 at components: kernel form, the frozen squared form, the corrected squared form

reports/P16K-pieces.md §2 (P4); reports/P16K-plan.md §4; ties.md:24–29 ((M1)–(M3));
combination.md:103–118 (the priority square).

Target piece: `P16K.P4` (frozen, `CA1V2_P16K_I.lean:323`, SHA-256 `affd0083…`):
`∑_j markedAtC(cperm) j ² ≤ (C_PI ρu)² ℰ`.

## What is proved here (no `sorry`, standard axioms)

* `markedAtC_nonneg`, `markedAtC_perm` (the loads vanish at permanent sites), `markedAtC_le`
  (the `A`-sum costs at most `2^{|marks|}` per component).
* **Kernel form** `KernelAt C` (per instance) and `P4K := KernelAt C_PI` everywhere: the component
  loads at `j` are bounded by agy's word charges (`ch`, name `i`, degree `k+1`, continuation `l`,
  `sep j i ≤ G_R2 (k+1) + l`, per-degree price `ρu · 3 replayUnit · Γ_PI`) plus a class-1
  envelope `C ρu b_j` with `Paid1 b`. This is the R2 part of `altCore.FineCore` for the concrete
  system of `CA1V2_P16K_I`, with `b` chosen after `θ`.
* `sq_le_of_kernel`: kernel bound at `C` ⇒ `∑_j F_j² ≤ 2 (C ρu)² M ℰ`, `M = schurM =
  bound(½, θR2, G_R2)² · envelope + 1` (`altNamed.weight_le_rateP`, `altNamed.loadsP`,
  `altOpusPI.degreeTube_PI`).
* `p4K_of_p4`: the frozen `P4` implies `P4K` (`ch = 0`, `b = load/(C_PI ρu)`), so `P4` is the
  class-1-only case of the kernel form at `C_PI`.
* `p4_of_p4Ks`: the kernel form at the scaled constant `C_PI / √(2M)` implies the frozen `P4`;
  `kernelAt_mono`, `p4K_of_p4Ks`. Chain: `P4Ks ⇒ P4 ⇒ P4K ⇒ P4c`.
* **Corrected squared form** `P4c`: `∑_j markedAtC(cperm) j ² ≤ 2 (C_PI ρu)² M ℰ`.
  `p4c_of_p4K : P4K → P4c`, `p4c_of_p4 : P4 → P4c`.
* **`P4c` suffices downstream** (with the same (T2) of the coordinator's assembly):
  `FineReqCoreC`/`FineCoreInteriorC` (R2 with the factor `2M`), `fineCoreInteriorC_of_pieces :
  P1a → P1b → P2 → P3 → P4c → FineCoreInteriorC C_PI`, `kbd_of_fineCoreC` ((T2) through
  `altAgyR2.constR2_of_tube`), `kbdGoal_of_T2_piecesC : (T2) → P1a → P1b → P2 → P3 → P4c →
  P16.KbdGoal`, `kbdGoal_of_T2_piecesK` (with `P4K`), and `fineCoreInteriorC_of_fineCoreInterior`
  (the corrected target is a weakening of the frozen one).

## Truth (details in the final answer of p16k-P4 and scratch/p7k-status/P16K-P4.md)

* `P4` is not refuted. It is the kernel form at `C_PI` with all of the load put in the class-1
  envelope. The natural route (word charges at `C_PI`, Schur, R3) gives only `P4c`, which is
  weaker by the factor `2M`. At leading order (degree-one marked components) both sides of `P4`
  scale like `ρu²`, so no choice of the tube absorbs that factor.
* `P4c` is exactly the budget that (T2) pays (`altAgyR2.ConstR2 (1/2) C_PI G_R2`); it is `P4`
  with `C_PI` replaced by `C_PI √(2M)`.
* Open: `P4K` (equivalently, for this route, the word-charge bound of the component loads).

## Dependencies to keep under revisions

* `altOpusPI.degreeTube_PI` ((T1) at the installed D0; used in `sq_le_of_kernel`) must survive
  the (T2) revision of `D0.tube` under the same name and statement.
* No definition here unfolds `D7.sampleLaw`, `Hid2.muPhi2` or `N2.nuD` (Revision 6).
  `kbd_of_fineCoreC` uses `altAgyR2.square_of_live_indep`, as `altCore.kbd_of_fineCore` does.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K.P4R
open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words Predict P16
open Classical

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

/-! ## 1. Elementary facts on the component loads -/

section Loads
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
  (x : Instc d) (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)
  (a : D7.Cover (plan hd Q ε h) p x) (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m)

theorem markedAtC_nonneg {c : ℝ} (hc : 0 ≤ c) (j : Fin x.t) :
    0 ≤ markedAtC hd Q ε h p x w η a u z v θ c j := by
  unfold markedAtC
  refine sum_nonneg fun γ _ => sum_nonneg fun A _ => ?_
  split_ifs
  · exact mul_nonneg (WC_nonneg hd Q ε h p x w η a u z v θ γ) (pow_nonneg hc _)
  · exact le_rfl

/-- At a permanent site no component is marked (`Copies.key` is empty there), so the load
vanishes. -/
theorem markedAtC_perm (c : ℝ) (j : Fin x.t) (hj : (Fin.rev j).val ∈ permBare x.P w) :
    markedAtC hd Q ε h p x w η a u z v θ c j = 0 := by
  unfold markedAtC
  refine sum_eq_zero fun γ _ => sum_eq_zero fun A _ => if_neg ?_
  rintro ⟨hjA, -, hA⟩
  have hm := hA hjA
  simp only [marksC, mem_filter, mem_univ, true_and] at hm
  apply hm
  simp only [Copies.label, Copies.key, if_pos hj]

/-- The `A`-sum of a load costs at most `2^{|marks|}` per component marked at `j`. -/
theorem markedAtC_le {c : ℝ} (hc : 0 ≤ c) (j : Fin x.t) :
    markedAtC hd Q ε h p x w η a u z v θ c j ≤
      ∑ γ : Comp hd Q ε h p x w, if j ∈ marksC hd Q ε h p x w γ then
        2 ^ (marksC hd Q ε h p x w γ).card *
          (WC hd Q ε h p x w η a u z v θ γ * c ^ (sigC hd Q ε h p x w γ).card) else 0 := by
  unfold markedAtC
  refine sum_le_sum fun γ _ => ?_
  have hW := mul_nonneg (WC_nonneg hd Q ε h p x w η a u z v θ γ)
    (pow_nonneg hc (sigC hd Q ε h p x w γ).card)
  set M := marksC hd Q ε h p x w γ
  set Wt := WC hd Q ε h p x w η a u z v θ γ * c ^ (sigC hd Q ε h p x w γ).card
  have hsub : ∑ A : Finset (Fin x.t),
      (if j ∈ A ∧ singlesC hd Q ε h p x w γ ⊆ A ∧ A ⊆ M then Wt else 0) ≤
      ∑ A ∈ M.powerset, (if j ∈ M then Wt else 0) := by
    rw [← sum_filter_add_sum_filter_not univ (fun A => A ⊆ M)]
    have h2 : ∑ A ∈ univ.filter (fun A : Finset (Fin x.t) => ¬ A ⊆ M),
        (if j ∈ A ∧ singlesC hd Q ε h p x w γ ⊆ A ∧ A ⊆ M then Wt else 0) = 0 :=
      sum_eq_zero fun A hA => if_neg fun hc' => (mem_filter.mp hA).2 hc'.2.2
    rw [h2, add_zero]
    have hfilt : univ.filter (fun A : Finset (Fin x.t) => A ⊆ M) = M.powerset := by
      ext A
      simp
    rw [hfilt]
    refine sum_le_sum fun A hA => ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (h1.2.2 h1.1) h2
    · exact hW
    · exact le_rfl
  refine hsub.trans ?_
  rw [sum_const, card_powerset, nsmul_eq_mul]
  push_cast
  split_ifs
  · exact le_rfl
  · simp

end Loads

/-! ## 2. The kernel form and the squared forms -/

section Kernel
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
  (x : Instc d)

/-- The Schur budget factor of `altAgyR2.ConstR2 (1/2) C G_R2`:
`M = bound(1/2, θR2, G_R2)² · envelope + 1` (`altNamed.loadsP`). -/
def schurM {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε) : ℝ :=
  altNamed.bound (1 / 2) (altAgyR2.thetaR2 hd ε) (altAgyR2.G_R2 hd ε) ^ 2 *
    D0.envelope hd ε h + 1

theorem one_le_schurM {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε) : 1 ≤ schurM hd ε h := by
  have he := (D0.envelope_pos hd ε h).le
  unfold schurM
  have : 0 ≤ altNamed.bound (1 / 2) (altAgyR2.thetaR2 hd ε) (altAgyR2.G_R2 hd ε) ^ 2 *
      D0.envelope hd ε h := mul_nonneg (sq_nonneg _) he
  linarith

/-- **The kernel form of R2 at the components, prefactor `C`** (one instance). For every
admissible `(u, z, v, w, η, a, θ)` there are a class-1 envelope `b` (`Paid1`) and word charges
`ch j i k l` (name `i`, degree `k+1`, continuation `l`) bounding the component load at `j`
(the R2 part of `altCore.FineCore` for the concrete component system, `b` after `θ`). -/
def KernelAt (C : ℝ) : Prop :=
  OK (plan hd Q ε h).K ε p x → (plan hd Q ε h).block.g < x.t → x.t < x.P.S.card →
  ∀ u : U3, u ≠ 0 → (∀ j, ‖u j‖ ≤ (plan hd Q ε h).K.ρu) →
  ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (plan hd Q ε h).K.ν →
  ∀ v ∈ InterpLog.tube (plan hd Q ε h).K.rv,
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ (a : D7.Cover (plan hd Q ε h) p x) (θ : Fin x.t → Fin m),
  ∃ b : Fin x.t → ℝ, altNamed.Paid1 hd Q ε h p x w η a b ∧
  ∃ ch : Fin x.t → Fin x.t → ℕ → ℕ → ℝ,
    (∀ j, markedAtC hd Q ε h p x w η a u z v θ (altCore.cperm hd ε h) j ≤
      (∑ i, ∑ k ∈ range (altNamed.cutoff hd Q ε h p x),
        ∑ l ∈ range (altNamed.cutoff hd Q ε h p x), ch j i k l) +
        C * (plan hd Q ε h).K.ρu * b j) ∧
    ∀ j i k l, ch j i k l ≤ if altNamed.sep j i ≤ altAgyR2.G_R2 hd ε * (k + 1) + l then
      C * (plan hd Q ε h).K.ρu *
        ((plan hd Q ε h).K.ρu * (3 * altAgy.replayUnit d * altOpusPI.Γ_PI hd ε h)) ^ k *
          altAgyR2.thetaR2 hd ε ^ l * altNamed.Wone hd Q ε h p x w η i else 0

/-- **The Schur step**: loads bounded by word charges at prefactor `C` and a paid class-1
envelope have square sum at most `2 (C ρu)² M ℰ`. -/
theorem sq_le_of_kernel {C : ℝ} (hC : 0 ≤ C) (ht : (plan hd Q ε h).block.g < x.t)
    {w : Word d x.t} (hw : x.P.live w) (η : D6.Sample (plan hd Q ε h) p x)
    (a : D7.Cover (plan hd Q ε h) p x) {b : Fin x.t → ℝ}
    (hb : altNamed.Paid1 hd Q ε h p x w η a b) (ch : Fin x.t → Fin x.t → ℕ → ℕ → ℝ)
    (F : Fin x.t → ℝ) (hF : ∀ j, 0 ≤ F j)
    (hM : ∀ j, F j ≤ (∑ i, ∑ k ∈ range (altNamed.cutoff hd Q ε h p x),
        ∑ l ∈ range (altNamed.cutoff hd Q ε h p x), ch j i k l) +
        C * (plan hd Q ε h).K.ρu * b j)
    (hch : ∀ j i k l, ch j i k l ≤ if altNamed.sep j i ≤ altAgyR2.G_R2 hd ε * (k + 1) + l then
      C * (plan hd Q ε h).K.ρu *
        ((plan hd Q ε h).K.ρu * (3 * altAgy.replayUnit d * altOpusPI.Γ_PI hd ε h)) ^ k *
          altAgyR2.thetaR2 hd ε ^ l * altNamed.Wone hd Q ε h p x w η i else 0) :
    ∑ j, F j ^ 2 ≤ 2 * (C * (plan hd Q ε h).K.ρu) ^ 2 * schurM hd ε h *
      scoreE hd Q ε h p x w η a := by
  have ht1 : 1 ≤ x.t := by omega
  have hbr : (x.P.bareRun w).isSome := x.P.sdl_bareLive_of_live w hw
  have hT' : (plan hd Q ε h).K.ρu * (3 * altAgy.replayUnit d * altOpusPI.Γ_PI hd ε h) ≤ 1 / 2 :=
    altOpusPI.degreeTube_PI hd ε h
  have hΓ' : 0 ≤ 3 * altAgy.replayUnit d * altOpusPI.Γ_PI hd ε h := by
    have := altAgy.replayUnit_pos d
    have := altOpusPI.one_le_Γ_PI hd ε h
    positivity
  let q : Fin x.t → Finset (Fin x.t) → ℝ := fun j A => if A = ∅ then F j else 0
  have hqw : ∀ j, Copies.weight q j = F j := by
    intro j
    unfold Copies.weight
    rw [Finset.sum_eq_single (∅ : Finset (Fin x.t))]
    · simp [q]
    · intro A _ hA
      simp [q, hA]
    · simp
  have hrate : ∀ j, F j ≤ altNamed.rateP hd Q ε h p x (1 / 2) (altAgyR2.thetaR2 hd ε) C
      (altAgyR2.G_R2 hd ε) w η b j := by
    intro j
    have hw' := altNamed.weight_le_rateP hd Q ε h p x hT' hΓ' hC
      (altAgyR2.thetaR2_pos hd ε).le (altAgyR2.G_R2 hd ε) w η b q ch
      (fun j => by rw [hqw j]; exact hM j) hch j
    rwa [hqw j] at hw'
  have hsq : ∑ j, F j ^ 2 ≤ ∑ j, altNamed.rateP hd Q ε h p x (1 / 2)
      (altAgyR2.thetaR2 hd ε) C (altAgyR2.G_R2 hd ε) w η b j ^ 2 :=
    sum_le_sum fun j _ => pow_le_pow_left₀ (hF j) (hrate j) 2
  have hL := altNamed.loadsP hd Q ε h p x ht1 (pd := 1 / 2) (by norm_num) (by norm_num)
    (altAgyR2.thetaR2_pos hd ε).le (altAgyR2.thetaR2_lt_one hd ε h) (altAgyR2.G_R2 hd ε) w hbr
    η a hb (C := C)
  refine hsq.trans (hL.trans_eq ?_)
  unfold schurM
  ring

/-- The kernel form is monotone in the prefactor (same `b`, same charges). -/
theorem kernelAt_mono {C C' : ℝ} (hCC : C ≤ C') (hK : KernelAt hd Q ε h p x C) :
    KernelAt hd Q ε h p x C' := by
  intro hx ht hn u hu hu' z hz hz' v hv w hw hm η hη a θ
  obtain ⟨b, hb, ch, hM, hch⟩ := hK hx ht hn u hu hu' z hz hz' v hv w hw hm η hη a θ
  have hρ : 0 ≤ (plan hd Q ε h).K.ρu := (D0.tube_pos hd ε h).le
  refine ⟨b, hb, ch, fun j => (hM j).trans ?_, fun j i k l => (hch j i k l).trans ?_⟩
  · have : C * (plan hd Q ε h).K.ρu * b j ≤ C' * (plan hd Q ε h).K.ρu * b j :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC hρ) (hb.1 j)
    linarith
  · have hΓ : 0 ≤ (plan hd Q ε h).K.ρu * (3 * altAgy.replayUnit d * altOpusPI.Γ_PI hd ε h) := by
      have := altAgy.replayUnit_pos d
      have := altOpusPI.one_le_Γ_PI hd ε h
      positivity
    have hθ := (altAgyR2.thetaR2_pos hd ε).le
    have hW := altNamed.Wone_nonneg hd Q ε h p x w η i
    split_ifs
    · have hrest : 0 ≤ (plan hd Q ε h).K.ρu *
          ((plan hd Q ε h).K.ρu * (3 * altAgy.replayUnit d * altOpusPI.Γ_PI hd ε h)) ^ k *
            altAgyR2.thetaR2 hd ε ^ l * altNamed.Wone hd Q ε h p x w η i := by positivity
      have := mul_le_mul_of_nonneg_right hCC hrest
      calc C * (plan hd Q ε h).K.ρu *
            ((plan hd Q ε h).K.ρu * (3 * altAgy.replayUnit d * altOpusPI.Γ_PI hd ε h)) ^ k *
              altAgyR2.thetaR2 hd ε ^ l * altNamed.Wone hd Q ε h p x w η i
          = C * ((plan hd Q ε h).K.ρu *
            ((plan hd Q ε h).K.ρu * (3 * altAgy.replayUnit d * altOpusPI.Γ_PI hd ε h)) ^ k *
              altAgyR2.thetaR2 hd ε ^ l * altNamed.Wone hd Q ε h p x w η i) := by ring
        _ ≤ C' * ((plan hd Q ε h).K.ρu *
            ((plan hd Q ε h).K.ρu * (3 * altAgy.replayUnit d * altOpusPI.Γ_PI hd ε h)) ^ k *
              altAgyR2.thetaR2 hd ε ^ l * altNamed.Wone hd Q ε h p x w η i) := this
        _ = _ := by ring
    · exact le_rfl

end Kernel

/-- **(P4K) The kernel form at `C_PI`** (open; the word-charge content of (M3)/(W3)). -/
def P4K : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
    KernelAt hd Q ε h p x (altOpusPI.C_PI hd ε h)

/-- The kernel form at the scaled constant `C_PI / √(2M)`; it implies the frozen `P4`. -/
def P4Ks : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
    KernelAt hd Q ε h p x (altOpusPI.C_PI hd ε h / Real.sqrt (2 * schurM hd ε h))

/-- **(P4c) The corrected squared form**: `P4` with the Schur budget factor `2M` that (T2)
pays (`altAgyR2.ConstR2 (1/2) C_PI G_R2`). -/
def P4c : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
  OK (plan hd Q ε h).K ε p x → (plan hd Q ε h).block.g < x.t → x.t < x.P.S.card →
  ∀ u : U3, u ≠ 0 → (∀ j, ‖u j‖ ≤ (plan hd Q ε h).K.ρu) →
  ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (plan hd Q ε h).K.ν →
  ∀ v ∈ InterpLog.tube (plan hd Q ε h).K.rv,
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ (a : D7.Cover (plan hd Q ε h) p x) (θ : Fin x.t → Fin m),
    ∑ j, markedAtC hd Q ε h p x w η a u z v θ (altCore.cperm hd ε h) j ^ 2 ≤
      2 * (altOpusPI.C_PI hd ε h * (plan hd Q ε h).K.ρu) ^ 2 * schurM hd ε h *
        scoreE hd Q ε h p x w η a

theorem scoreE_nonneg {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)
    (a : D7.Cover (plan hd Q ε h) p x) : 0 ≤ scoreE hd Q ε h p x w η a :=
  zero_le_one.trans (scoreB26_ge_one _ _ _ _
    (fun w _ _ a => altAgy.euStatic_nonneg hd Q ε h p x w a _) (obstacle_ge hd ε) w η a)

theorem p4c_of_p4K (hK : P4K) : P4c := by
  intro d m hd Q ε h p x hx ht hn u hu hu' z hz hz' v hv w hw hm η hη a θ
  obtain ⟨b, hb, ch, hM, hch⟩ := hK hd Q ε h p x hx ht hn u hu hu' z hz hz' v hv w hw hm η hη a θ
  exact sq_le_of_kernel hd Q ε h p x (altOpusPI.C_PI_pos hd ε h).le ht hw η a hb ch _
    (markedAtC_nonneg hd Q ε h p x w η a u z v θ (altCore.cperm_pos hd ε h).le) hM hch

theorem p4_of_p4Ks (hK : P4Ks) : P4 := by
  intro d m hd Q ε h p x hx ht hn u hu hu' z hz hz' v hv w hw hm η hη a θ
  obtain ⟨b, hb, ch, hM, hch⟩ := hK hd Q ε h p x hx ht hn u hu hu' z hz hz' v hv w hw hm η hη a θ
  have hM1 := one_le_schurM hd ε h
  have hs : 0 < Real.sqrt (2 * schurM hd ε h) := Real.sqrt_pos.mpr (by linarith)
  have hC0 : 0 ≤ altOpusPI.C_PI hd ε h / Real.sqrt (2 * schurM hd ε h) :=
    div_nonneg (altOpusPI.C_PI_pos hd ε h).le hs.le
  have hsq := sq_le_of_kernel hd Q ε h p x hC0 ht hw η a hb ch _
    (markedAtC_nonneg hd Q ε h p x w η a u z v θ (altCore.cperm_pos hd ε h).le) hM hch
  refine hsq.trans_eq ?_
  have h2 : Real.sqrt (2 * schurM hd ε h) ^ 2 = 2 * schurM hd ε h :=
    Real.sq_sqrt (by linarith)
  have hne : Real.sqrt (2 * schurM hd ε h) ≠ 0 := hs.ne'
  rw [div_mul_eq_mul_div, div_pow, h2]
  field_simp

/-- The scaled kernel form implies the kernel form at `C_PI` (`kernelAt_mono`). -/
theorem p4K_of_p4Ks (hK : P4Ks) : P4K := by
  intro d m hd Q ε h p x
  have hM1 := one_le_schurM hd ε h
  have hs : 1 ≤ Real.sqrt (2 * schurM hd ε h) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (by linarith)
  refine kernelAt_mono hd Q ε h p x ?_ (hK hd Q ε h p x)
  exact div_le_self (altOpusPI.C_PI_pos hd ε h).le hs

theorem p4c_of_p4 (h4 : P4) : P4c := by
  intro d m hd Q ε h p x hx ht hn u hu hu' z hz hz' v hv w hw hm η hη a θ
  refine (h4 hd Q ε h p x hx ht hn u hu hu' z hz hz' v hv w hw hm η hη a θ).trans ?_
  have hE := scoreE_nonneg hd Q ε h p x w η a
  have hM1 := one_le_schurM hd ε h
  have hsq := sq_nonneg (altOpusPI.C_PI hd ε h * (plan hd Q ε h).K.ρu)
  have : (altOpusPI.C_PI hd ε h * (plan hd Q ε h).K.ρu) ^ 2 ≤
      2 * (altOpusPI.C_PI hd ε h * (plan hd Q ε h).K.ρu) ^ 2 * schurM hd ε h :=
        (le_mul_of_one_le_left hsq (by norm_num : (1 : ℝ) ≤ 2)).trans
          (le_mul_of_one_le_right (mul_nonneg (by norm_num) hsq) hM1)
  exact mul_le_mul_of_nonneg_right this hE

/-- The frozen `P4` is the class-1-only case of the kernel form at `C_PI`. -/
theorem p4K_of_p4 (h4 : P4) : P4K := by
  intro d m hd Q ε h p x hx ht hn u hu hu' z hz hz' v hv w hw hm η hη a θ
  have hsq := h4 hd Q ε h p x hx ht hn u hu hu' z hz hz' v hv w hw hm η hη a θ
  set c := altOpusPI.C_PI hd ε h * (plan hd Q ε h).K.ρu with hc
  have hc0 : 0 < c := mul_pos (altOpusPI.C_PI_pos hd ε h) (D0.tube_pos hd ε h)
  set F := markedAtC hd Q ε h p x w η a u z v θ (altCore.cperm hd ε h)
  have hF : ∀ j, 0 ≤ F j :=
    markedAtC_nonneg hd Q ε h p x w η a u z v θ (altCore.cperm_pos hd ε h).le
  refine ⟨fun j => F j / c, ⟨fun j => div_nonneg (hF j) hc0.le, ?_⟩, fun _ _ _ _ => 0,
    fun j => ?_, fun j i k l => ?_⟩
  · have : ∑ j, (F j / c) ^ 2 = (∑ j, F j ^ 2) / c ^ 2 := by
      rw [Finset.sum_div]
      exact sum_congr rfl fun j _ => div_pow _ _ _
    rw [this, div_le_iff₀ (pow_pos hc0 2)]
    linarith
  · simp only [sum_const_zero, zero_add]
    rw [mul_div_cancel₀ _ hc0.ne']
  · have hρ := (D0.tube_pos hd ε h).le
    have hΓ : 0 ≤ (plan hd Q ε h).K.ρu * (3 * altAgy.replayUnit d * altOpusPI.Γ_PI hd ε h) := by
      have := altAgy.replayUnit_pos d
      have := altOpusPI.one_le_Γ_PI hd ε h
      have : 0 ≤ (plan hd Q ε h).K.ρu := hρ
      positivity
    have hC := (altOpusPI.C_PI_pos hd ε h).le
    have hθ := (altAgyR2.thetaR2_pos hd ε).le
    have hW := altNamed.Wone_nonneg hd Q ε h p x w η i
    split_ifs
    · have : 0 ≤ (plan hd Q ε h).K.ρu := hρ
      positivity
    · exact le_rfl

/-! ## 3. The corrected target suffices downstream -/

section Downstream
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
  (x : Instc d)

/-- `altCore.FineReqCore` with the squared R2 at the Schur budget `2 (C ρu)² M ℰ`. -/
def FineReqCoreC (r : Input hd Q ε h p x) (u : U3) (z v : ℂ) (C : ℝ) : Prop :=
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  ∀ (η : D6.Sample (plan hd Q ε h) p x), η.1 ∈ indepSets x.P.G x.P.S →
  ∀ a : D7.Cover (plan hd Q ε h) p x,
  ∀ θ : Fin x.t → Fin m, ∃ δ : ℝ, 0 < δ ∧
    ∃ S : altCore.Fine hd Q ε h p x w η a u z v θ δ,
      Connected.exponent (Fibre.optional hd Q ε h p x w η a u z v θ) δ +
          S.unmarked (altCore.cperm hd ε h) ≤
        linear (play hd Q ε h p x (altAgy.euStatic hd Q ε h p x) r
            (Score.view hd Q ε h p x η) a u z v) w +
          (D0.tolerance hd ε h).χ * scoreE hd Q ε h p x w η a / 2 +
            Real.log (D0.base0 hd ε h) ∧
      ∑ j, S.markedAt (altCore.cperm hd ε h) j ^ 2 ≤
        2 * (C * (plan hd Q ε h).K.ρu) ^ 2 * schurM hd ε h * scoreE hd Q ε h p x w η a

/-- `altCore.FineCoreInterior` with `FineReqCoreC` (constants first). -/
def FineCoreInteriorC (C : ℝ) : Prop :=
  (plan hd Q ε h).block.g < x.t → x.t < x.P.S.card →
  (∃ w : Word d x.t, x.P.live w ∧ maskBare x.P x.n x.T w ≠ 0) →
  ∀ u : U3, u ≠ 0 → (∀ j, ‖u j‖ ≤ (plan hd Q ε h).K.ρu) →
  ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (plan hd Q ε h).K.ν →
  ∀ v ∈ InterpLog.tube (plan hd Q ε h).K.rv,
  ∃ r : Input hd Q ε h p x, FineReqCoreC hd Q ε h p x r u z v C

/-- The corrected target is a weakening of the frozen one. -/
theorem fineCoreInteriorC_of_fineCoreInterior {C : ℝ}
    (hc : altCore.FineCoreInterior hd Q ε h p x C) : FineCoreInteriorC hd Q ε h p x C := by
  intro ht hn hex u hu hu' z hz hz' v hv
  obtain ⟨r, hr⟩ := hc ht hn hex u hu hu' z hz hz' v hv
  refine ⟨r, fun w hw hm η hη a θ => ?_⟩
  obtain ⟨δ, hδ, S, hR5, hsq⟩ := hr w hw hm η hη a θ
  refine ⟨δ, hδ, S, hR5, hsq.trans ?_⟩
  have hE := scoreE_nonneg hd Q ε h p x w η a
  have hM1 := one_le_schurM hd ε h
  have hs := sq_nonneg (C * (plan hd Q ε h).K.ρu)
  have : (C * (plan hd Q ε h).K.ρu) ^ 2 ≤
      2 * (C * (plan hd Q ε h).K.ρu) ^ 2 * schurM hd ε h :=
        (le_mul_of_one_le_left hs (by norm_num : (1 : ℝ) ≤ 2)).trans
          (le_mul_of_one_le_right (mul_nonneg (by norm_num) hs) hM1)
  exact mul_le_mul_of_nonneg_right this hE

/-- **The corrected interior from the pieces**: `P1a, P1b, P2, P3, P4c`. -/
theorem fineCoreInteriorC_of_pieces (h1a : P1a) (h1b : P1b) (h2 : P2) (h3 : P3) (h4 : P4c)
    (hx : OK (plan hd Q ε h).K ε p x) :
    FineCoreInteriorC hd Q ε h p x (altOpusPI.C_PI hd ε h) := by
  intro ht hn hex u hu hu' z hz hz' v hv
  obtain ⟨r, hr⟩ := h3 hd Q ε h p x hx ht hn hex u hu hu' z hz hz' v hv
  refine ⟨r, fun w hw hm η hη a θ => ?_⟩
  have hdom := fineSys_dom hd Q ε h p x h1a h1b h2 hx ht hn hu hu' hz hz' hv hw hm hη a θ
  refine ⟨δK hd ε h, δK_pos hd ε h, sysOf hd Q ε h p x hdom, ?_, ?_⟩
  · rw [sysOf_unmarked]
    exact hr w hw hm η hη a θ
  · simp_rw [sysOf_markedAt]
    exact h4 hd Q ε h p x hx ht hn u hu hu' z hz hz' v hv w hw hm η hη a θ

/-- `out.kbd` at one instance from (T2) at `C` and the corrected interior
(`altCore.kbd_of_fineCore` with `ConstR2` in place of `(C ρu)² ≤ χ`). -/
theorem kbd_of_fineCoreC (hx : OK (plan hd Q ε h).K ε p x) {C : ℝ}
    (hT2 : D0.tube hd ε h ≤ altAgyR2.tubeR2 hd ε h C (altAgyR2.G_R2 hd ε))
    (hc : FineCoreInteriorC hd Q ε h p x C) :
    KBDBody hd x.P Q (make hd Q ε h p x).kit.model.base.phiAt
      (plan hd Q ε h).K.ρu (plan hd Q ε h).K.ν (plan hd Q ε h).K.rv (plan hd Q ε h).K.CB
        x.n x.T := by
  by_cases ht : x.t ≤ (plan hd Q ε h).block.g
  · exact Short.kbd_short hd Q ε h p x hx ht
  by_cases hn : x.P.S.card ≤ x.t
  · exact kbd_long hd Q ε h p x hx hn
  by_cases hm : ∃ w : Word d x.t, x.P.live w ∧ maskBare x.P x.n x.T w ≠ 0
  · intro u hu z hz v hv
    by_cases hz' : z = 0
    · subst z
      exact zero_cost_bound hd Q ε h p x hx u hv
    by_cases hu' : u = 0
    · subst u
      exact zero_input_bound hd Q ε h p x hx z hv
    obtain ⟨r, hr⟩ := hc (lt_of_not_ge ht) (lt_of_not_ge hn) hm u hu' hu z hz' hz v hv
    have ht1 : 1 ≤ x.t := by omega
    have hconst := altAgyR2.constR2_of_tube hd ε h Q (altAgyR2.G_R2 hd ε) hT2 (C := C)
    have hB := zero_lt_one.trans_le (D0.base0_ge hd ε h)
    have hρ := (D0.tolerance_pos hd ε h).2.2.2.2.1
    refine altAgyR2.square_of_live_indep hd Q ε h p x hx hu hz hv
      (altAgy.euStatic hd Q ε h p x) r
      (altAgy.euStatic_nonneg hd Q ε h p x) (altAgy.euStatic_paid hd Q ε h p x ht1) ?_
    intro w hw hmask η hη a θ D
    obtain ⟨δ, hδ, S, hR5, hsq⟩ := hr w hw hmask η hη a θ
    have hE0 := scoreE_nonneg hd Q ε h p x w η a
    refine S.budget hB hρ (Copies.names hd Q ε h p x w) D _ (E := Connected.exponent
      (Fibre.optional hd Q ε h p x w η a u z v θ) δ) (fun k _ =>
        Fibre.signed_bound hd Q ε h p x w η a u z v θ hx hw hδ D k) hR5 ?_
    refine hsq.trans (mul_le_mul_of_nonneg_right ?_ hE0)
    have hc' : 2 * (C * (plan hd Q ε h).K.ρu) ^ 2 *
        (altNamed.bound (1 / 2) (altAgyR2.thetaR2 hd ε) (altAgyR2.G_R2 hd ε) ^ 2 *
          D0.envelope hd ε h + 1) ≤ (D0.tolerance hd ε h).χ := hconst
    unfold schurM
    exact hc'
  · exact kbd_zero_mask hd Q ε h p x hx fun w hw => by_contra fun he => hm ⟨w, hw, he⟩

end Downstream

/-- **`P16.KbdGoal` from (T2) and the corrected interior at `C_PI`.** -/
theorem kbdGoal_of_T2_fineCoreC
    (hT2 : ∀ {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε),
      D0.tube hd ε h ≤ altAgyR2.tubeR2 hd ε h (altOpusPI.C_PI hd ε h) (altAgyR2.G_R2 hd ε))
    (hc : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (p : Par) (x : Instc d), OK (plan hd Q ε h).K ε p x →
        FineCoreInteriorC hd Q ε h p x (altOpusPI.C_PI hd ε h)) :
    P16.KbdGoal :=
  fun hd Q ε h p x hx => kbd_of_fineCoreC hd Q ε h p x hx (hT2 hd ε h) (hc hd Q ε h p x hx)

/-- **`P16.KbdGoal` from (T2) and the pieces with the corrected `P4c`.** -/
theorem kbdGoal_of_T2_piecesC
    (hT2 : ∀ {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε),
      D0.tube hd ε h ≤ altAgyR2.tubeR2 hd ε h (altOpusPI.C_PI hd ε h) (altAgyR2.G_R2 hd ε))
    (h1a : P1a) (h1b : P1b) (h2 : P2) (h3 : P3) (h4 : P4c) : P16.KbdGoal :=
  kbdGoal_of_T2_fineCoreC hT2 fun hd Q ε h p x hx =>
    fineCoreInteriorC_of_pieces hd Q ε h p x h1a h1b h2 h3 h4 hx

/-- **`P16.KbdGoal` from (T2) and the pieces with the kernel form `P4K`.** -/
theorem kbdGoal_of_T2_piecesK
    (hT2 : ∀ {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε),
      D0.tube hd ε h ≤ altAgyR2.tubeR2 hd ε h (altOpusPI.C_PI hd ε h) (altAgyR2.G_R2 hd ε))
    (h1a : P1a) (h1b : P1b) (h2 : P2) (h3 : P3) (h4 : P4K) : P16.KbdGoal :=
  kbdGoal_of_T2_piecesC hT2 h1a h1b h2 h3 (p4c_of_p4K h4)

end CritFPTAS.CA1V2J.P16.P16K.P4R
end
