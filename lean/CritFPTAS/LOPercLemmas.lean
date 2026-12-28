import CritFPTAS.LOPercMirror
import CritFPTAS.klakitDefsLA
import CritFPTAS.AlgTSDP

/-!
# LO-PERC: the proved nodes (sorry-free)

Obligation `loperc`; design log `formalization/reports/LOPERC-design.md` §3–§4.  Every theorem here
is **[PROVED]**; `#print axioms` = `[propext, Classical.choice, Quot.sound]` (checked in
`scratch/loperc/ConsumerCheck.lean`).  Node proof files `lean/CritFPTAS/LOPercN_<node>.lean` import
this module (never the skeleton `LOPercNodes.lean`).  No hypothesis is a source input: every
statement is about the fixed definitions of `LOPercDefs.lean` / `LOPercMirror.lean` or is a general
fact.

Contents: `theta_pow_le_three` (`θ_t^t ≤ e < 3`), `exists_gram` (re-export of the private
`GramSDP.gramSDP_exists_gram`, proof copied verbatim), `regFeas_mono`, admissibility and gauge of the
output for every input (`outRepAt_admissible`, `lmoPerc_admissible`, `lmoPerc_gauge`), the
parameter facts `prm_eta`, the combinatorial half of the relaxation loop (`relaxQ_sep_none`), the
value of a single product (`valRep_single`), and the leaf value theorems of the mirror.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.LOPerc

open Matrix
open CritFPTAS.KLA
open scoped RealInnerProductSpace
open CriticalCounting.Ising.Cost
open CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Solve (readM readV tabM readM_val readV_val tabM_val)
open CriticalCounting.Walks.Cost (sumF sumF_val)

/-! ## 1. Real facts -/

/-- **`θ_t^t ≤ 3`** (learner.md §5.1: "The default is `θ = θ_t := 1 + 1/(t+1)`, so `θ^t ≤ e`"). -/
theorem theta_pow_le_three (t : ℕ) : (1 + 1 / ((t : ℝ) + 1)) ^ t ≤ 3 := by
  have hpos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have h1 : 1 + 1 / ((t : ℝ) + 1) ≤ Real.exp (1 / ((t : ℝ) + 1)) := by
    have := Real.add_one_le_exp (1 / ((t : ℝ) + 1)); linarith
  have h0 : (0 : ℝ) ≤ 1 + 1 / ((t : ℝ) + 1) := by positivity
  have h2 : (t : ℝ) * (1 / ((t : ℝ) + 1)) ≤ 1 := by
    rw [mul_one_div, div_le_one hpos]; linarith
  calc (1 + 1 / ((t : ℝ) + 1)) ^ t ≤ (Real.exp (1 / ((t : ℝ) + 1))) ^ t :=
        pow_le_pow_left₀ h0 h1 t
    _ = Real.exp ((t : ℝ) * (1 / ((t : ℝ) + 1))) := by rw [← Real.exp_nat_mul]
    _ ≤ Real.exp 1 := Real.exp_le_exp.2 h2
    _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith

open scoped MatrixOrder in
/-- **Gram vectors of a PSD matrix** (re-export of the private `GramSDP.gramSDP_exists_gram`; the
proof is copied verbatim, `GramSDP.lean` is not edited). -/
theorem exists_gram {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) (hM : M.PosSemidef) :
    ∃ y : ι → EuclideanSpace ℝ (Option ι), ∀ a b, ⟪y a, y b⟫ = M a b := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.nonneg
  refine ⟨fun a => WithLp.toLp 2 (fun o => Option.elim o 0 (fun c => B c a)), fun a b => ?_⟩
  rw [hB, PiLp.inner_apply, Fintype.sum_option]
  simp [Matrix.mul_apply, Matrix.star_eq_conjTranspose, mul_comm]

section Feas

variable {V : Type} [DecidableEq V] {d : ℕ}

/-- **Monotonicity of feasibility** in the regularization and the threshold. -/
theorem regFeas_mono {o : ObjRepT V d} {t : ℕ} {ε ε' θ' θ'' : ℝ} (hε : ε ≤ ε') (hθ : θ'' ≤ θ')
    {H : PtR o t} (h : RegFeas o t ε θ' H) : RegFeas o t ε' θ'' H := by
  refine ⟨h.1, fun j i x => ?_, hθ.trans h.2.2⟩
  have key := h.2.1 j i x
  have e : sR o t ε' H j i = sR o t ε H j i + (ε' - ε) • (1 : Matrix (Fin o.r) (Fin o.r) ℝ) := by
    ext q q'
    by_cases hq : q = q'
    · subst hq; simp [sR]; ring
    · simp [sR, hq, Matrix.one_apply_ne hq]
  rw [e, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
    smul_eq_mul]
  have : 0 ≤ (ε' - ε) * (x ⬝ᵥ x) :=
    mul_nonneg (by linarith) (by simp only [dotProduct]; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
  linarith

end Feas

/-! ## 2. Admissibility and gauge for every input -/

section Adm

variable {V : Type} [DecidableEq V] {d : ℕ}

/-- The certified entry is certified. -/
theorem certEnt_cert {r : ℕ} (κ : TKey V d) (A : Matrix (Fin r) (Fin r) ℚ) :
    ContrCert (certEnt κ A).A (certEnt κ A).L (certEnt κ A).D := by
  unfold certEnt
  cases h : contrCertOfLDL A with
  | none => exact contrCert_zero
  | some LD =>
    obtain ⟨L, D⟩ := LD
    exact contrCertOfLDL_sound A h

/-- The certified entry keeps its key. -/
@[simp] theorem certEnt_key {r : ℕ} (κ : TKey V d) (A : Matrix (Fin r) (Fin r) ℚ) :
    (certEnt κ A).key = κ := by
  unfold certEnt
  cases contrCertOfLDL A with
  | none => rfl
  | some LD => rfl

/-- A certified matrix is kept (`certEnt` changes only matrices without certificate). -/
theorem certEnt_A_of_contr {r : ℕ} (κ : TKey V d) {A : Matrix (Fin r) (Fin r) ℚ}
    (hA : IsContrQ A) : (certEnt κ A).A = A := by
  obtain ⟨L, D, h⟩ := contrCertOfLDL_complete A hA
  unfold certEnt
  rw [h]

/-- **The output product is admissible for every input** (COMPUTABLE-SIMPLIFIED §1.2 status:
"admissibility, gauge and size for all objectives … `H^s` is always certified, so extraction always
yields certified contractions"; here by the certificate fallback of `certEnt`). -/
theorem outRepAt_admissible (o : ObjRepT V d) (t : ℕ) (P : LPrm) (hτ : 0 < P.τa) (Hf : Pt o t) :
    (outRepAt o t P Hf).Admissible := by
  refine ⟨?_, ?_, ?_⟩
  · show ∑ α, uvec o t α ^ 2 ≤ 1
    have : ∀ α : Fin (wdt o t), uvec o t α ^ 2 = if α = uIdx o t then 1 else 0 := by
      intro α
      unfold uvec
      by_cases h : α = uIdx o t
      · simp [h]
      · have h' : (α : ℕ) ≠ (uIdx o t : ℕ) := fun e => h (Fin.ext e)
        simp [h, h']
    simp only [this, Finset.sum_ite_eq', Finset.mem_univ, if_true, le_refl]
  · show ∑ α, (wvec o t (facs o t P Hf) α /
        sqrtHi (∑ α, wvec o t (facs o t P Hf) α * wvec o t (facs o t P Hf) α) P.τa) ^ 2 ≤ 1
    set w := wvec o t (facs o t P Hf)
    set x := ∑ α, w α * w α
    have hx : 0 ≤ x := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    obtain ⟨h0, -, -, hd⟩ := sqrt_bracket hx hτ
    have hpos : 0 < sqrtHi x P.τa := by linarith
    have hsq := (sqrt_bracket_sq hx hτ).2
    simp only [div_pow, ← Finset.sum_div]
    rw [div_le_one (by positivity)]
    calc ∑ α, w α ^ 2 = x := Finset.sum_congr rfl fun _ _ => sq _
      _ ≤ _ := hsq
  · intro e he
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
    exact certEnt_cert _ _

/-- The sanitized accuracy `η = 1/⌈η₀⁻¹⌉₊` (v1, statement review P1): `0 < η ≤ min(η₀, 1)`.
(Statement unchanged from v0; the proof follows the new definition.) -/
theorem prm_eta (o : ObjRepT V d) (t : ℕ) {η₀ : ℚ} (hη : 0 < η₀) :
    0 < (prmOf o t η₀).η ∧ (prmOf o t η₀).η ≤ η₀ ∧ (prmOf o t η₀).η ≤ 1 := by
  show 0 < 1 / ((⌈η₀⁻¹⌉₊ : ℕ) : ℚ) ∧ 1 / ((⌈η₀⁻¹⌉₊ : ℕ) : ℚ) ≤ η₀ ∧
    1 / ((⌈η₀⁻¹⌉₊ : ℕ) : ℚ) ≤ 1
  have hi : 0 < η₀⁻¹ := inv_pos.2 hη
  have hc : η₀⁻¹ ≤ ((⌈η₀⁻¹⌉₊ : ℕ) : ℚ) := Nat.le_ceil _
  have hc1 : (1 : ℚ) ≤ ((⌈η₀⁻¹⌉₊ : ℕ) : ℚ) := by
    have : 0 < ⌈η₀⁻¹⌉₊ := Nat.ceil_pos.2 hi
    exact_mod_cast this
  have hcpos : (0 : ℚ) < ((⌈η₀⁻¹⌉₊ : ℕ) : ℚ) := by linarith
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_le_iff₀ hcpos]
    calc (1 : ℚ) = η₀ * η₀⁻¹ := (mul_inv_cancel₀ hη.ne').symm
      _ ≤ η₀ * ((⌈η₀⁻¹⌉₊ : ℕ) : ℚ) := mul_le_mul_of_nonneg_left hc hη.le
  · rw [div_le_one hcpos]; exact hc1

/-- The endpoint scale is at least `1`. -/
theorem one_le_cO (o : ObjRepT V d) : 1 ≤ cO o := by
  unfold cO
  have : (1 : ℚ) ≤ maxQ 1 (maxQ (sqrtHi (∑ p, o.f p * o.f p) 1) (sqrtHi (∑ p, o.e p * o.e p) 1)) := by
    unfold maxQ; split_ifs with h <;> linarith
  exact Nat.one_le_iff_ne_zero.2 (by
    intro h0
    have := Nat.ceil_eq_zero.1 h0
    linarith)

/-- **A18 [PROVED]. Parameter facts used by the assembly** (learner.md §5.3 "*Parameters.*",
"`λ = λ' = η₀²/(576c⁴)` … `√(λ'·9c⁴) = η₀/8`"; here `λ = η²/(64B)`): `λ·B = η²/64`, `0 ≤ λ ≤ 1`,
and `B ≥ 0`. -/
theorem prm_lam (o : ObjRepT V d) (t : ℕ) {η₀ : ℚ} (hη : 0 < η₀) :
    0 ≤ (prmOf o t η₀).lam ∧ (prmOf o t η₀).lam ≤ 1 ∧ 0 ≤ (prmOf o t η₀).B ∧
      (prmOf o t η₀).lam * (prmOf o t η₀).B = (prmOf o t η₀).η ^ 2 / 64 := by
  obtain ⟨hη0, -, hη1⟩ := prm_eta o t hη
  have hc1 : (1 : ℚ) ≤ (cO o : ℚ) := by exact_mod_cast one_le_cO o
  set c : ℚ := (cO o : ℚ) with hc
  set η := (prmOf o t η₀).η
  have hB : (prmOf o t η₀).B = 18 * (c * c * (c * c)) := rfl
  have hl : (prmOf o t η₀).lam = η * η / (64 * (prmOf o t η₀).B) := rfl
  have hc4 : 1 ≤ c * c * (c * c) := by
    have h2 : 1 ≤ c * c := by nlinarith
    nlinarith
  have hBpos : 0 < (prmOf o t η₀).B := by rw [hB]; positivity
  refine ⟨?_, ?_, hBpos.le, ?_⟩
  · rw [hl]; positivity
  · rw [hl, div_le_one (by positivity)]
    have : η * η ≤ 1 := by nlinarith
    rw [hB]; nlinarith
  · rw [hl]; field_simp

/-- The readout tolerance is positive. -/
theorem prm_tau_pos (o : ObjRepT V d) (t : ℕ) {η₀ : ℚ} (hη : 0 < η₀) : 0 < (prmOf o t η₀).τa := by
  show 0 < (prmOf o t η₀).η / 16
  have := (prm_eta o t hη).1
  positivity

/-- **Admissibility of `lmoPerc` for every objective** (the first clause of `LinOracleSpecCCP`). -/
theorem lmoPerc_admissible (V : Type) [Fintype V] [DecidableEq V] (o : ObjRepT V d) (t : ℕ)
    {η₀ : ℚ} (hη : 0 < η₀) : (lmoPerc (d := d) V o t η₀).Admissible :=
  MixRepT.single_admissible 1
    (outRepAt_admissible _ t _ (prm_tau_pos (LOT.ObjMerge.merge o) t hη) _)

/-- **Gauge `≤ 1` for every objective** (the second clause of `LinOracleSpecCCP`). -/
theorem lmoPerc_gauge (V : Type) [Fintype V] [DecidableEq V] (o : ObjRepT V d) (t : ℕ) (η₀ : ℚ) :
    (lmoPerc (d := d) V o t η₀).gauge ≤ 1 := by
  show (MixRepT.single 1 _ : MixRepT V d).gauge ≤ 1
  rw [MixRepT.gauge_single]; norm_num

/-- The value of a single product with coefficient `1`. -/
theorem valRep_single (o : ObjRepT V d) (t : ℕ) (c : CPRepT V d) :
    o.valRep t (MixRepT.single 1 c) = o.valT t c.ops (ratVec c.u) (ratVec c.v) := by
  show ∑ _j : Fin 1, ((1 : ℚ) : ℝ) * o.valT t c.ops (ratVec c.u) (ratVec c.v) = _
  simp

end Adm

/-! ## 3. The relaxation loop returns only certified points (combinatorial half) -/

section Relax

variable {V : Type} [DecidableEq V] {d : ℕ}

/-- **`relaxQ` returns only points that the separation oracle certifies.** -/
theorem relaxQ_sep_none (o : ObjRepT V d) (t : ℕ) (ε θ' ρ : ℚ) (Ng : ℕ) :
    ∀ (k : ℕ) (H0 H : Pt o t), relaxQ o t ε θ' ρ Ng k H0 = some H → sepQ o t ε θ' H = none := by
  intro k
  induction k with
  | zero =>
    intro H0 H h
    simp only [relaxQ] at h
    split at h
    · rename_i hs; cases h; exact hs
    · cases h
  | succ k ih =>
    intro H0 H h
    simp only [relaxQ] at h
    split at h
    · rename_i hs; cases h; exact hs
    · split_ifs at h
      · exact ih _ _ h

end Relax

/-! ## 4. Leaf value theorems of the mirror -/

section Val

variable {V : Type} [DecidableEq V] {d : ℕ}

theorem maxQM_val (a b : ℚ) : (maxQM a b).val = maxQ a b := by
  unfold maxQM maxQ; by_cases h : a < b <;> simp [h, ltQ]

theorem minQM_val (a b : ℚ) : (minQM a b).val = minQ a b := by
  unfold minQM minQ; by_cases h : a < b <;> simp [h, ltQ]

theorem symQM_val {n : ℕ} (S : Matrix (Fin n) (Fin n) ℚ) : (symQM S).val = symQ S := by
  simp only [symQM, tabM_val, val_bind, readM_val, addQ, divQ, val_charge]; rfl

theorem outerQM_val {n : ℕ} (y : Fin n → ℚ) : (outerQM y).val = outerQ y := by
  simp only [outerQM, tabM_val, val_bind, readV_val, mulQ, val_charge]; rfl

theorem negVecM_val {n : ℕ} (res : LDLRes n) : (negVecM res).val = negVec res := by
  cases res with
  | psd L D => simp only [negVecM, negVec, zeroVecM_val]
  | neg x => rfl

theorem negIndM_val {n : ℕ} (res : LDLRes n) : (negIndM res).val = negInd res := by
  cases res <;> rfl

theorem vmatM_val (o : ObjRepT V d) (j : ℕ) : (vmatM o j).val = vmat o j := by
  simp only [vmatM, tabM_val, coreEntryM_val]; rfl

theorem vsM_val (o : ObjRepT V d) (t : ℕ) : (vsM o t).val = fun j : Fin t => vmat o j := by
  unfold vsM; erw [tabM_val]; funext j; exact vmatM_val o j

theorem congrVM_val (o : ObjRepT V d) (j : ℕ) (H : Matrix (Fin (nH o)) (Fin (nH o)) ℚ) :
    (congrVM (vmat o j) H).val = congrV o j H := by
  simp only [congrVM, tabM_val, sumF_val, val_bind, readM_val, mulQ, val_charge]; rfl

theorem vtqM_val (o : ObjRepT V d) (j : ℕ) (y : Fin o.r → ℚ) : (vtqM (vmat o j) y).val = vtq o j y := by
  simp only [vtqM, tabM_val, sumF_val, val_bind, readM_val, readV_val, mulQ, val_charge]; rfl

theorem nrm2M_val (o : ObjRepT V d) (t : ℕ) (a : Pt o t) : (nrm2M o t a).val = nrm2 o t a := by
  simp only [nrm2M, sumF_val, val_bind, readV_val, readM_val, mulQ, val_charge]; rfl

theorem facQM_val {n : ℕ} (τ : ℚ) (H : Matrix (Fin n) (Fin n) ℚ) : (facQM τ H).val = facQ τ H := by
  simp only [facQM, val_bind, symQM_val, ldlQM_val, facQ]
  cases ldlQ n (symQ H) with
  | psd L D =>
    simp only [val_bind, tabM_val, readV_val, sqrtLoRelM_val, readM_val, mulQ, val_charge]; rfl
  | neg x => exact zeroMatM_val n

theorem facsM_val (o : ObjRepT V d) (t : ℕ) (P : LPrm) (Ho : Pt o t) :
    (facsM o t P Ho).val = fun j => facQ P.τ (Ho j) := by
  unfold facsM; erw [tabM_val]; funext j; simp only [val_bind, readV_val, facQM_val]

theorem ghatM_val {r W : ℕ} (Zh : Fin r → Fin W → ℚ) :
    (ghatM Zh).val = fun q q' => ∑ α, Zh q α * Zh q' α := by
  simp only [ghatM, tabM_val, sumF_val, val_bind, readV_val, mulQ, val_charge]
  rfl

theorem certEntM_val {r : ℕ} (κ : TKey V d) (A : Matrix (Fin r) (Fin r) ℚ) :
    (certEntM κ A).val = certEnt κ A := by
  simp only [certEntM, val_bind, contrCertOfLDLM_val, certEnt]
  cases contrCertOfLDL A with
  | some LD => rfl
  | none =>
    simp only [val_bind, zeroMatM_val, tabM_val, eqN_val, val_pure]
    congr 1
    funext a b
    by_cases h : (a : ℕ) = b
    · have : a = b := Fin.ext h
      simp [this, Matrix.one_apply]
    · have : a ≠ b := fun e => h (congrArg Fin.val e)
      simp [h, Matrix.one_apply_ne this]

theorem uvecM_val (o : ObjRepT V d) (t : ℕ) : (uvecM o t).val = uvec o t := by
  simp only [uvecM, tabM_val, val_bind, eqN_val]
  funext α
  by_cases h : (α : ℕ) = uIdx o t <;> simp [uvec, h]

end Val

end CritFPTAS.LOPerc
