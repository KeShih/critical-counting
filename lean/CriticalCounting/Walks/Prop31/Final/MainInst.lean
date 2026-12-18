import CriticalCounting.Walks.Prop31.Final.Inst
import CriticalCounting.Walks.Prop31.Final.Small2
import CriticalCounting.Walks.Prop31.Final.ThirdFin
import CriticalCounting.Walks.Prop31.Final.Atoms4
import CriticalCounting.Walks.Prop31.Final.Unit
import CriticalCounting.Walks.Prop31.Final.ThirdGlue
import CriticalCounting.Walks.Prop31.Concrete8.Final

/-!
# Walks Prop 3.1, lane L18 (Final): Proposition 6.1 for one call, as a polynomial bound

Blueprint B4.4 (Proposition 6.1): for a unit input, `oneWord ≤ c_T L^{k_T}` with `c_T, k_T`
depending only on `d, c_S, K_S` and the fixed constants of the lanes, for every `L` above an explicit
threshold.

## Main statement
**`inst_bound`**.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Real

namespace CriticalCounting.Walks.Prop31.Final

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale CriticalCounting.Walks.Prop31.Word
  CriticalCounting.Walks.Prop31.WordA CriticalCounting.Walks.Prop31.Wire9
  CriticalCounting.Walks.Prop31.Moment CriticalCounting.Walks.Prop31.FC
  CriticalCounting.HardCore.Walk CriticalCounting.Walks.Prop31.Predict

variable {d : ℕ}

/-- The size threshold `c₀` for `S = c_S L^{K_S}` (`K_S ≥ 5`). -/
def c0f (d : ℕ) : ℝ :=
  3 * Geom.pathConst d + 2 * Geom.cmax d + ((d : ℝ) + 2) * √(bubbleConst d) + 1

/-- The size conditions on `S = c_S L^{K_S}`. -/
lemma sizes (hd : 2 ≤ d) {cS : ℝ} {KS : ℕ} (hcS : c0f d ≤ cS) (hKS : 5 ≤ KS)
    {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (P : PortNumbering G d) (Sst : Finset V) {L : ℝ}
    (hLn : 2 + log ((Fintype.card V : ℝ) + 2) ≤ L) :
    Geom.pathConst d * 3 * L ^ 5 + 2 * Geom.cmax d ≤ cS * L ^ KS ∧
      2 * cloc (Fintype.card V) d ≤ 97 * (cS * L ^ KS) ∧
      ∀ z, AccLe G d Sst (Geom.nbW G [z]) (cS * L ^ KS) := by
  have hL1 : 1 ≤ L := by linarith [Geom.two_le_L hLn]
  have hp := Geom.pathConst_pos d
  have hcm := Geom.cmax_nonneg d
  have hK := (Geom.bubbleConst_pos d).le
  have hsK : 0 ≤ ((d : ℝ) + 2) * √(bubbleConst d) := by positivity
  have hL5 : L ^ 5 ≤ L ^ KS := pow_le_pow_right₀ hL1 hKS
  have hL15 : 1 ≤ L ^ 5 := one_le_pow₀ hL1
  have hLK : L ≤ L ^ KS := by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ KS := pow_le_pow_right₀ hL1 (by omega)
  have hcS0 : 0 ≤ cS := le_trans (by unfold c0f; positivity) hcS
  have hloc1 : ((d : ℝ) + 2) * √(bubbleConst d * Geom.ell (Fintype.card V)) ≤ cS * L ^ KS := by
    have h1 := sqrt_bub_ell_le (d := d) hLn hK
    calc ((d : ℝ) + 2) * √(bubbleConst d * Geom.ell (Fintype.card V))
        ≤ ((d : ℝ) + 2) * (√(bubbleConst d) * L) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (((d : ℝ) + 2) * √(bubbleConst d)) * L := by ring
      _ ≤ cS * L ^ KS := by
          apply mul_le_mul _ hLK (by linarith) hcS0
          unfold c0f at hcS; linarith
  refine ⟨?_, ?_, fun z => (accLe_nbW_single hd P Sst z).mono (fun _ => le_rfl) hloc1⟩
  · have : (3 * Geom.pathConst d + 2 * Geom.cmax d) * L ^ 5 ≤ cS * L ^ KS := by
      apply mul_le_mul _ hL5 (by positivity) hcS0
      unfold c0f at hcS; linarith
    nlinarith
  · have hcl : cloc (Fintype.card V) d ≤ ((d : ℝ) + 2) * √(bubbleConst d * Geom.ell (Fintype.card V)) := by
      unfold cloc
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    have : 0 ≤ cS * L ^ KS := by positivity
    linarith

/-- The constant of the error threshold. -/
def cEf (d : ℕ) (cS Cm : ℝ) : ℝ :=
  cE d (cNf d * cS) (cPc d Cm * cbf d ^ 3) ((2 + 2 * Cm) * (64 * exp 5) * cbf d ^ 2)
    (√(22 + 18 * (d : ℝ))) (320 * exp 5 * cbf d ^ 2) (convR d ^ 2)
/-- The constant `c_{E_b}` of the weighted-join error. -/
def cEbf (d : ℕ) (C₈ : ℝ) : ℝ := (64 * exp 5 * cbf d ^ 2) ^ 2 * C₈ * (4 * cR1 d + 15)

lemma PB_six_N1 {L N1 cN cS : ℝ} {KS : ℕ} (hN : N1 ≤ cN * L ^ 4 * (cS * L ^ KS)) :
    PB (6 * N1) L (6 * (cN * cS)) (4 + KS) := by
  unfold PB; rw [pow_add]; nlinarith

set_option maxHeartbeats 4000000 in
/-- **Proposition 6.1 for one call of `Prop61At`, unit input.** -/
theorem inst_bound (hd : 2 ≤ d)
    {L₈ C₈ : ℝ} {Cβ₈ K₈ : ℕ} (hL₈ : 1 ≤ L₈) (hC₈ : 1 ≤ C₈) (hcore : JCoreProp d L₈ C₈ Cβ₈ K₈)
    (hw : JWProp d L₈ C₈ Cβ₈ K₈) {Cm γm : ℝ} (hCm : 0 < Cm) (hγm : 0 < γm)
    (hmdiv : ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
      (Ψ : EuclideanSpace ℂ ι ≃L[ℂ] EuclideanSpace ℂ ι) (β : ℝ), 0 ≤ β → β ≤ γm →
      ∀ (Y0 Y1 : ι → ℝ), InpOK Ψ β Y0 → InpOK Ψ β Y1 →
        ‖liftCLM Ψ (fun a => ((Join.mDiv (Y0 a) (Y1 a) : ℝ) : ℂ))‖ ≤ 2 + 2 * Cm * β)
    {cS : ℝ} {KS : ℕ} (hcS : c0f d ≤ cS) (hKS : 5 ≤ KS)
    {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (P : PortNumbering G d) (hinj : PortInj P) (Sst : Finset V) {L : ℝ}
    (hLn : 2 + log ((Fintype.card V : ℝ) + 2) ≤ L)
    (hL8 : L₈ + log ((Fintype.card V : ℝ) + 2) ≤ L)
    (hth1 : 8 * cbf d ≤ L) (hth2 : γm⁻¹ ≤ L) (hth3 : (convG d)⁻¹ ≤ L)
    (hth5 : (cCar1 d + 1) * cγ d hd ≤ L) (hth6 : 2 * ((d : ℝ) + 2) * cS ≤ L)
    (hth7 : cCar2 d * cR1 d * cS ≤ L) (h13 : 13 ≤ L)
    (hthE : 2 + 4 + 2 * cEf d cS Cm * ((2 * (4 + KS) + 12).factorial : ℝ) ≤ L)
    (hthT4 : 2 + 4 + cX d hd cS Cm * c2 d * (c7 d cS C₈ + 2) *
      ((kX d KS + 8 + k7 KS K₈).factorial : ℝ) ≤ L)
    (hthTT : 2 + 5 + cTT (cM8 d C₈) cS (√(bubbleConst d)) (cEbf d C₈) *
      (((8 + K₈) + 2 * KS + 12).factorial : ℝ) ≤ L)
    {m : ℕ} (hm : m ≤ 2 * (Fintype.card V + 2)) {ℓ : Fin m → ℕ} {σ : Fin m → Dart V d}
    {q : Fin m → V} {ρ : Anova.PW (fun j => Word d (ℓ j))}
    (hq : ∀ j, P.nbr (σ j).1 (σ j).2 = some (q j)) (hℓ : ∀ j, 1 ≤ ℓ j)
    (hW3 : ∀ j v, ρ.p j v ≠ 0 → (σ j).1 ∈ Sst ∧ (σ j).1 ≠ q j ∧
      (P.runF ⟨Sst.erase (q j), (σ j).1, (σ j).2⟩ (ℓ j) v).isSome)
    (hdens : ∀ j v, ρ.p j v ≤ Real.exp (2 * L ^ 2) * ((d : ℝ)⁻¹) ^ (ℓ j))
    (hW1 : ∀ j v, ρ.p j v ≠ 0 → AccLe G d Sst
      (Geom.nbW G (Geom.nomPath P (σ j).1 (σ j).2 (q j) (ℓ j) v)) (cS * L ^ KS))
    (hW2 : AccLe G d Sst (fun z => ∑ j, ∑ v, ρ.p j v *
      Geom.nbW G (Geom.nomPath P (σ j).1 (σ j).2 (q j) (ℓ j) v) z) (cS * L ^ KS))
    {s : ℕ} (hs : (s : ℝ) ≤ L) {Vb : ℝ} (hVb1 : cS * L ^ KS ≤ Vb)
    (hVb2 : Vb ≤ 2000 * (L + 2) * (cS * L ^ KS))
    {β : ℝ} (hβ0 : 0 < β) (hβ : β ≤ (L ^ Cβf d Cβ₈)⁻¹) {α : ℝ} (hα0 : 0 < α)
    (hα : α ≤ (β / L) ^ (KS + 6))
    (hT : (sysOf P Sst ℓ σ q ρ).Trial α (cS * L ^ KS) s Vb β)
    {st : HState V d} {D : Finset V} (hA : (sysOf P Sst ℓ σ q ρ).Adm st D)
    (hC : (sysOf P Sst ℓ σ q ρ).Cst D Vb) (σs : Sgn) (u : Asg (Supp ρ) → ℂ)
    (hu : nrm2 (rhoS ρ) s u = 1) :
    (sysOf P Sst ℓ σ q ρ).oneWord α s σs st D u ≤
      cT d hd cS C₈ Cm * L ^ kT d KS K₈ := by
  classical
  have hL1 : 1 ≤ L := by linarith [Geom.two_le_L hLn]
  have hc0 : 1 ≤ c0f d := by
    unfold c0f
    have := Geom.pathConst_pos d; have := Geom.cmax_nonneg d
    have : 0 ≤ ((d : ℝ) + 2) * √(bubbleConst d) := by positivity
    linarith
  have hcS1 : 1 ≤ cS := hc0.trans hcS
  obtain ⟨hβb, hβ1, hβm, hβc, hβγ, hβ8, hcar, hαm, hαS, hmask, hα1⟩ :=
    small_all (V := V) hd hγm hcS1 hLn hth1 hth2 hth3 hth5 hth6 hth7 (convG_pos hd) hβ0 hβ hα0 hα
  obtain ⟨hthr, hloc, hlocN⟩ := sizes hd hcS hKS P Sst hLn
  obtain ⟨u₀, hdir, hu₀⟩ := hA.1
  set S := cS * L ^ KS with hSdef
  set c0 := ctx0 P Sst σ q ρ α s σs u st D S (κf d) (bf d L) (R0f d (bf d L)) (τf d (bf d L))
    with hc0def
  have h0 : Inst0 P Sst σ q ρ c0 S Vb β :=
    inst0_ctx0 hT hα0 hA hC (κf_pos hd).le κf_le (one_le_bf L) hβ0.le hβb hβ1 hq
  have hmain := oneWord_le_rhs hd hinj h0 rfl rfl rfl rfl hdir hu₀ hW3 hdens hW1 hW2 hm hLn hthr
    hloc hlocN hs hVb1 hα1 hβ0 hCm.le (fun Ψ Y0 Y1 h1 h2 => hmdiv Ψ β hβ0.le hβm Y0 Y1 h1 h2) hβm hβc
    hβγ hcar hαm hαS hmask hL₈ hC₈ hcore hw hL8 hβ8 hu
  refine (le_of_eq (oneWord_ctx0 (P := P) (Sst := Sst) (σ := σ) (q := q) (ρ := ρ) α s σs u st D S
    (κf d) (bf d L) (R0f d (bf d L)) (τf d (bf d L)))).trans (hmain.trans ?_)
  have hu' : nrm2 c0.ρw c0.s c0.u = 1 := hu
  have hn1 : nrm c0.ρw c0.s c0.u = 1 := by simp [nrm, hu']
  rw [hn1, hu']
  -- basic facts
  set n := Fintype.card V with hn_def
  have hlogn : log ((n : ℝ) + 2) ≤ L := by linarith [Geom.two_le_L hLn]
  have hne : (n : ℝ) + 2 ≤ exp L := card_add_two_le_exp hlogn
  have hS1 : 1 ≤ S := by have := one_le_pow₀ (n := KS) hL1; rw [hSdef]; nlinarith
  have hS0 : 0 ≤ S := by linarith
  have hcS0 : 0 ≤ cS := by linarith
  have hC₈0 : 0 ≤ C₈ := by linarith
  have hcb := one_le_cbf (d := d)
  have hb1 : 1 ≤ c0.b := one_le_bf L
  have hτpos : 0 < c0.τ₀ := by
    show 0 < τf d (bf d L); unfold τf; have := lam0_pos hd (bf_pos (d := d) L); positivity
  have hm0 : (0 : ℝ) ≤ convR d ^ 2 := sq_nonneg _
  have hCb0 : 0 ≤ CbC d := le_trans zero_le_one (le_max_left _ _)
  have hstS : st.S ⊆ Sst := by rw [hdir.2.2]; exact erase_subset _ _
  have hxS : st.x ∈ Sst := hstS hdir.1.1
  -- word lengths
  have hℓn : ∀ j, ℓ j ≤ n := fun j => ((len_lt_card P hq hW3 j).le.trans (card_le_univ Sst))
  have hSl0 : (0 : ℝ) ≤ ∑ j, (ℓ j : ℝ) := Finset.sum_nonneg fun j _ => Nat.cast_nonneg _
  have hSl : ∑ j, (ℓ j : ℝ) ≤ 2 * ((n : ℝ) + 2) ^ 2 := by
    have hmR : (m : ℝ) ≤ 2 * ((n : ℝ) + 2) := by exact_mod_cast hm
    calc ∑ j, (ℓ j : ℝ) ≤ ∑ _j : Fin m, (n : ℝ) :=
          Finset.sum_le_sum fun j _ => by exact_mod_cast hℓn j
      _ = m * n := by simp
      _ ≤ (2 * ((n : ℝ) + 2)) * ((n : ℝ) + 2) := by
          apply mul_le_mul hmR (by linarith) (Nat.cast_nonneg _) (by positivity)
      _ = _ := by ring
  have ht1 := t1_le (by linarith) hne hSl0 hSl
  -- the atoms
  set N1 : ℝ := ((⌈2 * (kf L : ℝ) * (Vb + S) + c0.τ₀⁻¹ * S⌉₊ : ℕ) : ℝ) + 1 with hN1def
  have hN1 : N1 ≤ cNf d * L ^ 4 * S := N1_le hd hL1 hS1 hVb1 hVb2
  have hN10 : 0 ≤ N1 := by positivity
  have h6N := PB_six_N1 (L := L) (KS := KS) (cS := cS) hN1
  have hconv : PB (convR d ^ 2) L (convR d ^ 2) 0 := PB.const le_rfl
  have hcoefR0 : 0 ≤ coefR (d := d) (√(22 + 18 * d)) (cM c0.b * 1) (ηf L)
      (Pcan d c0.b (2 + 2 * Cm * β)) (kf L) := by unfold coefR; positivity
  have hcoefR' : PB (coefR (d := d) (√(22 + 18 * d)) (cM c0.b * 1) (ηf L)
      (Pcan d c0.b (2 + 2 * Cm * β)) (kf L)) L (cCR d Cm) 22 := by
    rw [mul_one]; exact coefR_PB hL1 hCm.le hβ0.le hβ1
  have hCrb := Crb_PB hd hL1 n
  have hrb0 := rbConst_nonneg' (γ := γf d hd L n) (cc := cM0 d (bf d L)) hd
    (one_le_CcalR (d := d) (κ₀ := κf d) (b := bf d L) (le_max_right (Ccal d hd (bf d L)) 1))
    (four_le_P1f L)
  have hCrb0 := mul_nonneg hCb0 hrb0
  have hcNS : 0 ≤ 6 * (cNf d * cS) := by unfold cNf; positivity
  have hcCR : 0 ≤ cCR d Cm := by
    unfold cCR cPc; have := hCm.le; positivity
  have hX := ((h6N.mul hconv (by positivity) hm0 hcNS).mul hcoefR' (by positivity) hcoefR0
    (by positivity)).mul hCrb (by positivity) hCrb0 (by positivity)
  have hX0 : 0 ≤ 6 * N1 * convR d ^ 2 * coefR (d := d) (√(22 + 18 * d)) (cM c0.b * 1) (ηf L)
      (Pcan d c0.b (2 + 2 * Cm * β)) (kf L) * (CbC d * rbConst d
        (Ctx'.CcalR (d := d) c0.κ₀ c0.b (max (Ccal d hd c0.b) 1)) (cR d) (P1f L)
        (Ctx'.CKc d (Ctx'.CcalR (d := d) c0.κ₀ c0.b (max (Ccal d hd c0.b) 1)) (γf d hd L n))
        (max 1 (2 * cM0 d c0.b))) := by positivity
  have hcM1 := cM_ge_one hb1
  have hCr' : PB ((cM c0.b * 1) ^ rP (P1f L)) L (c2 d) 8 := by
    rw [mul_one]; exact Cr_PB hL1 (rf_lt_two L).le
  have hCr0 : 0 ≤ (cM c0.b * 1) ^ rP (P1f L) := Real.rpow_nonneg (by linarith) _
  have hτR : PB (c0.τ₀⁻¹ * ((c0.R₀ : ℝ) + 1)) L (c3 d) 8 :=
    (τinv_PB (d := d) hd hL1).mul (R1_PB hd hL1) (inv_nonneg.2 hτpos.le) (by positivity)
      (by positivity)
  have hτR0 : 0 ≤ c0.τ₀⁻¹ * ((c0.R₀ : ℝ) + 1) := mul_nonneg (inv_nonneg.2 hτpos.le) (by positivity)
  -- `B₁`, `B₂`
  have hδ0 : (0 : ℝ) ≤ 2 * ((n : ℝ) + 2) * exp (-(L ^ 2)) := by positivity
  have hB1le := B1_le (d := d) (V := V) (ℓ := ℓ) hL1 (C₈ := C₈) (K₈ := K₈) hC₈0 hS0 hδ0
    (by linarith)
  have hB10 : 0 ≤ B1 (d := d) (ℓ := ℓ) (calK c0.b * C₈ * L ^ K₈ * 1)
      (2 * ((n : ℝ) + 2) * exp (-(L ^ 2))) S := by
    unfold B1; have := calK_nonneg c0.b; positivity
  have hB1 : PB (B1 (d := d) (ℓ := ℓ) (calK c0.b * C₈ * L ^ K₈ * 1)
      (2 * ((n : ℝ) + 2) * exp (-(L ^ 2))) S) L (c7 d cS C₈) (k7 KS K₈) := by
    unfold PB c7 k7
    refine hB1le.trans (le_of_eq ?_)
    rw [hSdef, pow_add, pow_add]; ring
  have hB2 := B2_le (V := V) (d := d) hLn hS0
  have hgp := (Predict.greenPowConst_pos d).le
  have hB20 : 0 ≤ B2 (V := V) (d := d) (exp 4) S := by
    unfold B2
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hgp (exp_pos 4).le) (sq_nonneg _))
      (Geom.ell_pos _).le) hS0
  have hk73 : L ^ (3 + KS) ≤ L ^ (k7 KS K₈) := pow_le_pow_right₀ hL1 (by unfold k7; omega)
  have hB12 : PB (B1 (d := d) (ℓ := ℓ) (calK c0.b * C₈ * L ^ K₈ * 1)
      (2 * ((n : ℝ) + 2) * exp (-(L ^ 2))) S + B2 (V := V) (d := d) (exp 4) S) L
      (c4 d cS C₈) (k7 KS K₈) := by
    unfold PB at hB1 ⊢
    have h2 : B2 (V := V) (d := d) (exp 4) S ≤ 16 * Predict.greenPowConst d * exp 4 * cS * L ^ (k7 KS K₈) := by
      refine hB2.trans ?_
      rw [hSdef]
      calc 16 * greenPowConst d * exp 4 * L ^ 3 * (cS * L ^ KS) =
            16 * greenPowConst d * exp 4 * cS * L ^ (3 + KS) := by rw [pow_add]; ring
        _ ≤ _ := by gcongr
    unfold c4; linarith
  -- the third term
  have hMj0 : 0 ≤ calK c0.b * C₈ * L ^ K₈ := by have := calK_nonneg c0.b; positivity
  have hMj : calK c0.b * C₈ * L ^ K₈ ≤ cM8 d C₈ * L ^ (8 + K₈) := by
    have h := calK_PB (d := d) hL1
    unfold PB at h
    rw [pow_add]; unfold cM8
    calc calK c0.b * C₈ * L ^ K₈ ≤ ((64 * exp 5 * cbf d ^ 2) ^ 2 * L ^ 8) * C₈ * L ^ K₈ := by
          gcongr; exact h
      _ = _ := by ring
  have hnuJ0 : ∀ z, 0 ≤ (fun z => nrm2 c0.ρw c0.s (lift c0.ρw c0.α c0.s c0.sg (mask c0.Dw ∅ z) c0.u)) z :=
    fun z => nrm2_nonneg (rhoS_pos ρ) _ _
  have hnuJ := nuJ_sum_le P Sst σ q ρ hq hW3 hS1 hW1 hW2 hα0 hα1 hαS s σs u hu hxS
  have hKmx := sqrt_bub_ell_le (d := d) hLn (Geom.bubbleConst_pos d).le
  have hEb0 : 0 ≤ calK c0.b * C₈ * (4 * ((c0.R₀ + 1 : ℕ) : ℝ) + 15) * ((n : ℝ) + 2) ^ 2 *
      exp (-(L ^ 2)) * 1 := by have := calK_nonneg c0.b; positivity
  have hthird := thirdRHS_le P Sst σ ρ hd c0 (x := c0.st.x) (M := calK c0.b * C₈ * L ^ K₈) (nu := 1) (S := S)
    (ε₀ := 2 * ((n : ℝ) + 2) * exp (-(L ^ 2)))
    (L := L) (Eb := calK c0.b * C₈ * (4 * ((c0.R₀ + 1 : ℕ) : ℝ) + 15) * ((n : ℝ) + 2) ^ 2 *
      exp (-(L ^ 2)) * 1) (Vb := Vb) (NJ := 2 * s * S + 8 * S) (NJ' := 10 * ((n : ℝ) + 2) * S)
    (Kmx := √(bubbleConst d) * L) hMj0 zero_le_one hS0 (by positivity) c0.R₀ (n + 1)
    (fun z => nrm2 c0.ρw c0.s (lift c0.ρw c0.α c0.s c0.sg (mask c0.Dw ∅ z) c0.u)) hnuJ0
    (sum_D_green_le Sst h0.costD hxS) (hS_W2 P Sst σ q ρ c0 hstS hdir.1 hq hW3 hW2)
    hnuJ.1 hnuJ.2 hKmx
  have hL1S : S ≤ L * S := le_mul_of_one_le_left hS0 hL1
  have hVS : Vb + S ≤ 6003 * L * S := by
    have h1 : L + 2 ≤ 3 * L := by linarith
    have h2 : (L + 2) * S ≤ 3 * L * S := mul_le_mul_of_nonneg_right h1 hS0
    have h3 : Vb ≤ 2000 * ((L + 2) * S) := by linarith [hVb2]
    linarith
  have hsS : (s : ℝ) * S ≤ L * S := mul_le_mul_of_nonneg_right hs hS0
  have hNJ : 2 * s * S + 8 * S ≤ 10 * L * S := by linarith
  have hmain3 := third_main_le (d := d) (R₀ := c0.R₀) (K₈ := K₈) (Kb := bubbleConst d * Geom.ell n)
    (Vb := Vb) (NJ := 2 * s * S + 8 * S) hC₈0 hL1 hS1 hMj0 hMj (R1_PB hd hL1)
    (mul_nonneg (Geom.bubbleConst_pos d).le (Geom.ell_pos _).le)
    (mul_le_mul_of_nonneg_left (Geom.ell_le_L hLn) (Geom.bubbleConst_pos d).le) (by linarith)
    hVS (by positivity) hNJ
  have hEb : calK c0.b * C₈ * (4 * ((c0.R₀ + 1 : ℕ) : ℝ) + 15) * ((n : ℝ) + 2) ^ 2 *
      exp (-(L ^ 2)) * 1 ≤ cEbf d C₈ * L ^ 12 * ((n : ℝ) + 2) ^ 2 * exp (-(L ^ 2)) := by
    have h := calK_PB (d := d) hL1
    unfold PB at h
    have hR := R1_PB (d := d) hd hL1
    unfold PB at hR
    have hR' : 4 * ((c0.R₀ + 1 : ℕ) : ℝ) + 15 ≤ (4 * cR1 d + 15) * L ^ 4 := by
      push_cast
      have : (1 : ℝ) ≤ L ^ 4 := one_le_pow₀ hL1
      show 4 * ((R0f d (bf d L) : ℝ) + 1) + 15 ≤ _
      have h15 : (15 : ℝ) ≤ 15 * L ^ 4 := by linarith
      have h4 : 4 * ((R0f d (bf d L) : ℝ) + 1) ≤ 4 * (cR1 d * L ^ 4) := by unfold cR1; linarith
      linarith
    unfold cEbf
    calc calK c0.b * C₈ * (4 * ((c0.R₀ + 1 : ℕ) : ℝ) + 15) * ((n : ℝ) + 2) ^ 2 *
          exp (-(L ^ 2)) * 1
        ≤ ((64 * exp 5 * cbf d ^ 2) ^ 2 * L ^ 8) * C₈ * ((4 * cR1 d + 15) * L ^ 4) *
            ((n : ℝ) + 2) ^ 2 * exp (-(L ^ 2)) * 1 := by gcongr; exact h
      _ = _ := by ring
  have htiny := third_tiny_le (L := L) hL1 hne (M := calK c0.b * C₈ * L ^ K₈) (S := S)
    (ε₀ := 2 * ((n : ℝ) + 2) * exp (-(L ^ 2)))
    (Kmx := √(bubbleConst d) * L) (Sl := ∑ j, (ℓ j : ℝ)) (cM8 := cM8 d C₈) (cS := cS)
    (cK := √(bubbleConst d)) (cEb := cEbf d C₈) (kM := 8 + K₈) (kS := KS) (H := n + 1)
    hMj0 hMj hS0 (by rw [hSdef]) rfl (by positivity) le_rfl hSl0 hSl hEb0 hEb
    (by push_cast; linarith) (by positivity) le_rfl hthTT
  have h3le : thirdRHS P Sst σ ρ c0 c0.st.x (calK c0.b * C₈ * L ^ K₈) 1 S
      (2 * ((n : ℝ) + 2) * exp (-(L ^ 2))) 1 L
      (calK c0.b * C₈ * (4 * ((c0.R₀ + 1 : ℕ) : ℝ) + 15) * ((n : ℝ) + 2) ^ 2 * exp (-(L ^ 2)) * 1)
      c0.R₀ (c0.R₀ + 1) (n + 1) Sst
      (fun z => nrm2 c0.ρw c0.s (lift c0.ρw c0.α c0.s c0.sg (mask c0.Dw ∅ z) c0.u)) (sbW P σ ρ) ≤
        cmain d C₈ * L ^ (16 + K₈) * S ^ 2 + 1 := by
    refine hthird.trans ?_
    have := abs_of_nonneg hEb0
    linarith
  -- `B₁ + c_M · thirdRHS`
  have hcM0 := cM0_PB (d := d) hd hL1
  unfold PB at hcM0
  have hcM00 : 0 ≤ cM0 d c0.b := cM0_nonneg hd (by linarith)
  have hcmain : 0 ≤ cmain d C₈ := by
    unfold cmain cM8 cR1
    have := (Geom.bubbleConst_pos d).le
    have := AngularLoss.four_le_decayDen hd
    positivity
  have hB3 : PB (B1 (d := d) (ℓ := ℓ) (calK c0.b * C₈ * L ^ K₈ * 1)
      (2 * ((n : ℝ) + 2) * exp (-(L ^ 2))) S + cM0 d c0.b *
        thirdRHS P Sst σ ρ c0 c0.st.x (calK c0.b * C₈ * L ^ K₈) 1 S
          (2 * ((n : ℝ) + 2) * exp (-(L ^ 2))) 1 L
          (calK c0.b * C₈ * (4 * ((c0.R₀ + 1 : ℕ) : ℝ) + 15) * ((n : ℝ) + 2) ^ 2 *
            exp (-(L ^ 2)) * 1) c0.R₀ (c0.R₀ + 1) (n + 1) Sst
          (fun z => nrm2 c0.ρw c0.s (lift c0.ρw c0.α c0.s c0.sg (mask c0.Dw ∅ z) c0.u))
          (sbW P σ ρ)) L (c5 d cS C₈) (k5 KS K₈) := by
    unfold PB at hB1 ⊢
    have hk : L ^ (k7 KS K₈) ≤ L ^ (k5 KS K₈) := pow_le_pow_right₀ hL1 (by unfold k7 k5; omega)
    have hbound : cmain d C₈ * L ^ (16 + K₈) * S ^ 2 + 1 ≤
        (cmain d C₈ * cS ^ 2 + 1) * L ^ (16 + K₈ + 2 * KS) := by
      have h1 : (1 : ℝ) ≤ L ^ (16 + K₈ + 2 * KS) := one_le_pow₀ hL1
      have e : cmain d C₈ * L ^ (16 + K₈) * S ^ 2 = cmain d C₈ * cS ^ 2 * L ^ (16 + K₈ + 2 * KS) := by
        rw [hSdef]; ring
      rw [e]; linarith
    have h3 := h3le.trans hbound
    have hb0 : 0 ≤ (cmain d C₈ * cS ^ 2 + 1) * L ^ (16 + K₈ + 2 * KS) := by positivity
    have hc3 : cM0 d c0.b * thirdRHS P Sst σ ρ c0 c0.st.x (calK c0.b * C₈ * L ^ K₈) 1 S
          (2 * ((n : ℝ) + 2) * exp (-(L ^ 2))) 1 L
          (calK c0.b * C₈ * (4 * ((c0.R₀ + 1 : ℕ) : ℝ) + 15) * ((n : ℝ) + 2) ^ 2 *
            exp (-(L ^ 2)) * 1) c0.R₀ (c0.R₀ + 1) (n + 1) Sst
          (fun z => nrm2 c0.ρw c0.s (lift c0.ρw c0.α c0.s c0.sg (mask c0.Dw ∅ z) c0.u))
          (sbW P σ ρ) ≤
        128 * d * (d + 1) * cbf d ^ 2 * (cmain d C₈ * cS ^ 2 + 1) * L ^ (k5 KS K₈) := by
      calc _ ≤ cM0 d c0.b * ((cmain d C₈ * cS ^ 2 + 1) * L ^ (16 + K₈ + 2 * KS)) :=
            mul_le_mul_of_nonneg_left h3 hcM00
        _ ≤ (128 * d * (d + 1) * cbf d ^ 2 * L ^ 4) *
              ((cmain d C₈ * cS ^ 2 + 1) * L ^ (16 + K₈ + 2 * KS)) :=
            mul_le_mul_of_nonneg_right hcM0 hb0
        _ = _ := by unfold k5; rw [pow_add L 4]; ring
    have hc7 : c7 d cS C₈ * L ^ (k7 KS K₈) ≤ c7 d cS C₈ * L ^ (k5 KS K₈) :=
      mul_le_mul_of_nonneg_left hk (by unfold c7; positivity)
    unfold c5
    linarith
  -- `Y`
  have hcoefM' := coefM_PB (d := d) hL1 hCm.le hβ0.le hβ1
  have hcoefM0 : 0 ≤ coefM (d := d) (cD Cm β c0.b) (kf L) := by
    unfold coefM; have := sq_nonneg (kappa d); positivity
  have hY := (h6N.mul hconv (by positivity) hm0 hcNS).mul hcoefM' (by positivity) hcoefM0
    (by positivity)
  -- the cutoff term
  have hSl3 : ∑ p ∈ prefTree P c0.st, Hist.mu P c0.st p.1 p.2 * ∑ j, (ℓ j : ℝ) ≤
      2 * exp (3 * L) := by
    have hpm := sum_prefTree_mu_le P (by omega : 0 < d) c0.st
    rw [← Finset.sum_mul]
    calc (∑ p ∈ prefTree P c0.st, Hist.mu P c0.st p.1 p.2) * ∑ j, (ℓ j : ℝ)
        ≤ ((n : ℝ) + 2) * (2 * ((n : ℝ) + 2) ^ 2) := by
          apply mul_le_mul (by linarith) hSl hSl0 (by positivity)
      _ = 2 * ((n : ℝ) + 2) ^ 3 := by ring
      _ ≤ 2 * exp L ^ 3 := by gcongr
      _ = 2 * exp (3 * L) := by rw [← exp_nat_mul]; norm_num
  have hSlp0 : 0 ≤ ∑ p ∈ prefTree P c0.st, Hist.mu P c0.st p.1 p.2 * ∑ j, (ℓ j : ℝ) :=
    Finset.sum_nonneg fun p _ => mul_nonneg (Hist.mu_nonneg _ _ _ _) hSl0
  have hεc : (((n + 1 : ℕ)) : ℝ) * exp (-(L ^ 4)) ≤ exp L * exp (-(L ^ 4)) := by
    gcongr; push_cast; linarith
  have hT4 := T4_le hL1 hX0 hX hCr0 hCr' hB10 hB1 hSlp0 hSl3 (by positivity) hεc hthT4
  -- the error term
  have hCcr : (8 * ((m : ℝ) + 1)) ^ c0.s ≤ exp (2 * L ^ 2) :=
    Concrete8.crude_pow_le (by linarith : (4 : ℝ) ≤ L) hne hm hs
  have hCcr0 : (0 : ℝ) ≤ 4 * (8 * ((m : ℝ) + 1)) ^ c0.s * 1 := by positivity
  have hCcr' : 4 * (8 * ((m : ℝ) + 1)) ^ c0.s * 1 ≤ 4 * exp (2 * L ^ 2) := by
    rw [mul_one]; linarith
  have hCMB := cMb_PB (d := d) hL1
  unfold PB at hCMB
  have hPc := Pcan_PB (d := d) hCm.le hβ0.le hβ1 hb1 (bf_PB' hL1) (by linarith) (by unfold cPc; have := hCm.le; positivity)
  unfold PB at hPc
  have hCD := cD_PB hCm.le hβ0.le hβ1 (bf_PB' (d := d) hL1) (bf_pos L).le (by linarith)
  unfold PB at hCD
  have hPc0 : 0 ≤ Pcan d c0.b (2 + 2 * Cm * β) := by
    unfold Pcan Kc
    have := KT_nonneg (d := d)
    have : 0 ≤ 2 + 2 * Cm * β := by positivity
    have : 0 ≤ c0.b := by linarith
    positivity
  have hCc0 : 0 ≤ cD Cm β c0.b := by
    unfold cD; have : 0 ≤ 2 + 2 * Cm * β := by positivity
    positivity
  have hf : ∀ j, 6 * N1 * N1 * convR d ^ 2 * errW (d := d) (Pcan d c0.b (2 + 2 * Cm * β))
        (cD Cm β c0.b) (ηf L) (kf L) (ℓ j) +
      errT (4 * (8 * ((m : ℝ) + 1)) ^ c0.s * 1) (exp (2 * L ^ 2)) (√(22 + 18 * d))
        (cM c0.b * 1) (ηf L) ((1 / 2 : ℝ) ^ kf L) (kf L) (kf L) (ℓ j) ≤
      cEf d cS Cm * L ^ (2 * (4 + KS) + 12) * exp (2 * L) * exp (-(L ^ 2)) := by
    intro j
    refine perj_le hL1 (hℓ j) (hℓn j) hlogn hne hN10 ?_ hPc0 hPc hCc0 hCD
      one_le_Cβ (by rw [mul_one]; exact hcM1) (by rw [mul_one]; exact hCMB)
      hCcr0 hCcr' hm0
    calc N1 ≤ cNf d * L ^ 4 * S := hN1
      _ = cNf d * cS * L ^ (4 + KS) := by rw [hSdef, pow_add]; ring
  have hcEf : 0 ≤ cEf d cS Cm := by
    unfold cEf cE cNf cPc; have := hCm.le
    positivity
  have hErr := err_total_le (prefTree P c0.st) (fun p => Hist.mu P c0.st p.1 p.2)
    (fun p _ => Hist.mu_nonneg _ _ _ _) (sum_prefTree_mu_le P (by omega : 0 < d) c0.st)
    (fun j => 6 * N1 * N1 * convR d ^ 2 * errW (d := d) (Pcan d c0.b (2 + 2 * Cm * β))
        (cD Cm β c0.b) (ηf L) (kf L) (ℓ j) +
      errT (4 * (8 * ((m : ℝ) + 1)) ^ c0.s * 1) (exp (2 * L ^ 2)) (√(22 + 18 * d))
        (cM c0.b * 1) (ηf L) ((1 / 2 : ℝ) ^ kf L) (kf L) (kf L) (ℓ j))
    hcEf hf hm hne hthE h13 hCcr0 hCcr'
  -- assemble
  have hc7' : 0 ≤ c7 d cS C₈ := by
    unfold c7; exact mul_nonneg (mul_nonneg (by positivity) hC₈0) hcS0
  have hc5' : 0 ≤ c5 d cS C₈ := by
    unfold c5; have : 0 ≤ 128 * (d : ℝ) * (d + 1) * cbf d ^ 2 * (cmain d C₈ * cS ^ 2 + 1) := by
      positivity
    linarith
  have hcX' : 0 ≤ cX d hd cS Cm := by
    unfold cX; exact mul_nonneg (mul_nonneg (mul_nonneg hcNS hm0) hcCR) (cCrb_nonneg hd)
  have hc6' : 0 ≤ c6 d cS Cm := by
    unfold c6; exact mul_nonneg (mul_nonneg hcNS hm0) (by unfold cCMf; positivity)
  refine le_trans (rhs_shape hL1 (cX := cX d hd cS Cm) (c2 := c2 d) (c3 := c3 d)
    (c4 := c4 d cS C₈) (c5 := c5 d cS C₈) (c6 := c6 d cS Cm) (c7 := c7 d cS C₈) (kX := kX d KS)
    (k2 := 8) (k3 := 8) (k4 := k7 KS K₈) (k5 := k5 KS K₈) (k6 := k6 KS) (k7 := k7 KS K₈)
    hX0 hCr0 hτR0 (add_nonneg hB10 hB20) (by positivity) hB10
    hc5' hcX' (by unfold c2; positivity)
    (by unfold c3 cR1; have := AngularLoss.four_le_decayDen hd; positivity)
    hc6' hX hCr' hτR hB12 hB3 hY hB1 hT4 hErr) (le_of_eq rfl)

end CriticalCounting.Walks.Prop31.Final
