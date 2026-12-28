import CritFPTAS.CompCDefs
import CritFPTAS.IntegT5Nodes
import CritFPTAS.klakitDefsLA
import CritFPTAS.klakitDefsEnum

/-!
# COMP-C: specification, analysis objects and proved helpers (sorry-free)

Design log `formalization/reports/COMPC-design.md` (§2 target, §3 DAG).  Everything here is a
definition on concrete objects or a proved lemma (standard axioms).

* `CompressSpecTAtS` — `CompressSpecTAt` (SpecV3Defs.lean:194) for procedures with a support
  enumeration (D-P1), the body verbatim with `∀ sE` added; `compressSpecTAt_of_S` instantiates it.
* `CITAcc` — the accuracy conjunct of `CITN.citN_spec` (citnFinal.lean:609) at fixed constants.
* `CutSqAt` — the body of `I5.cut_sq_err` (IntegT5Sub.lean:474) with a given exponent;
  `cutSqAt_mono` (monotone in the exponent).
* `PrR`, `chainR`, `cutY` — the real projections of a cut list, the projected chain of
  `I5.echain` (IntegT5Sub.lean:598) and the discarded part at a cut.
* `CutOK`, `CutsOK` — the structure of SEL-HS output: `Q = 1 − Σ_b bbᵀ/(bᵀb)` with nonzero,
  pairwise orthogonal kept vectors of squared length `≤ r` (compress.md §4.4, Lemma D).

## Hypotheses

None (definitions).  `CITAcc` and `CutSqAt` are discharged in `CompC.lean` by the root theorems
`CITN.citN_spec` and `I5.cut_sq_err`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.CompC

open Finset Matrix
open scoped RealInnerProductSpace
open CritFPTAS.KLA CritFPTAS.KEnum

variable {d : ℕ}

/-! ## The specification with a support enumeration -/

/-- **`CompressSpecTAt` for procedures with a support enumeration** (SpecV3Defs.lean:194, body
verbatim, `∀ sE` after the table; decision D-P1). -/
def CompressSpecTAtS (hd : 2 ≤ d) (a CJ : ℝ) (k₀ : ℕ) (cp : CompressProcS d) : Prop :=
  ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗) (t : ℕ) (m : MixRepT V d) (η : ℚ), 0 < η →
    TabConst a CJ k₀ 𝔗 → m.Admissible → m.gauge ≤ 1 →
      (cp V P 𝔗 sE t m η).Admissible ∧ (cp V P 𝔗 sE t m η).gauge ≤ 1 ∧
      (∀ K Ns mm B : ℕ, TabBound 𝔗 K Ns mm B →
        (cp V P 𝔗 sE t m η).size ≤ (Fintype.card V + tabW d K Ns mm B + t + ⌈η⁻¹⌉₊ + 2) ^ C) ∧
      (P.toTree hd).levelNormSq (m.eval P 𝔗 - (cp V P 𝔗 sE t m η).eval P 𝔗) t ≤ (η : ℝ) ^ 2

/-- **Instantiation**: with any fixed choice of enumerations, an S-procedure meeting
`CompressSpecTAtS` gives a `CompressProcT` meeting `CompressSpecTAt`. -/
theorem compressSpecTAt_of_S (hd : 2 ≤ d) {a CJ : ℝ} {k₀ : ℕ} {cp : CompressProcS d}
    (sEf : ∀ (V : Type) [Fintype V] [DecidableEq V] (𝔗 : PublicTable V d), SuppEnum 𝔗)
    (h : CompressSpecTAtS hd a CJ k₀ cp) :
    CompressSpecTAt hd a CJ k₀ (fun V _ _ P 𝔗 => cp V P 𝔗 (sEf V 𝔗)) := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, fun V _ _ P 𝔗 t m η hη htc hm hg => hC V P 𝔗 (sEf V 𝔗) t m η hη htc hm hg⟩

/-! ## The named inputs -/

/-- **CIT accuracy at fixed table constants**: verbatim the accuracy conjunct of `CITN.citN_spec`
(citnFinal.lean:609; COMPUTABLE-SIMPLIFIED.md §3 Step 5). -/
def CITAcc (a CJ : ℝ) (k₀ : ℕ) (cit : CITN.CITProc d) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (𝔗 : PublicTable V d)
    (sE : SuppEnum 𝔗) (h : ℕ) (η : ℚ), 0 < η → TabConst a CJ k₀ 𝔗 →
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (u v : E)
      (M : TKey V d → E →L[ℝ] E), UnitData u v M →
      |(cit V P 𝔗 sE h η).valT h M u v - I4.liveInt P 𝔗 h u v M| ≤ η

open Classical in
/-- **CUTSQ with a given exponent**: the body of `I5.cut_sq_err` (IntegT5Sub.lean:474) with the
exponent `C`. -/
def CutSqAt (_hd : 2 ≤ d) (a CJ : ℝ) (k₀ C : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    (𝔗 : PublicTable V d), TabConst a CJ k₀ 𝔗 →
    ∀ (r : ℕ) (A : TKey V d → Matrix (Fin r) (Fin r) ℚ), (∀ κ, IsContrQ (A κ)) →
    ∀ (v : EuclideanSpace ℝ (Fin r)), ‖v‖ ≤ 1 →
    ∀ (s : ℕ) (Y : (t : ℕ) → Word d t → EuclideanSpace ℝ (Fin r)),
      (∀ t, s ≤ t → ∀ w : Word d (t + 1),
        Y (t + 1) w = tableStep P 𝔗 (toTM (fun κ => ratOp (A κ)) 𝔗.k) (Fin.tail w) (w 0)
          (Y t (Fin.tail w))) →
      (∀ p, ‖Y s p‖ ≤ 1) →
      ∀ (ε γ : ℝ), 0 < ε → ε ≤ 1 → 0 ≤ γ →
      ∑ p : Word d s, ∑ p' : Word d s, (if P.live p then mass d s else 0) *
          (if P.live p' then mass d s else 0) * ⟪Y s p, Y s p'⟫ ^ 2 ≤ γ ^ 4 →
      ∀ m : ℕ, ∑ w : Word d (s + m), (if P.live w then mass d (s + m) else 0) *
          ⟪v, Y (s + m) w⟫ ^ 2 ≤
        ((Fintype.card V : ℝ) + 1) ^ 2 *
          (ε + (((Fintype.card V : ℝ) + 2) / ε) ^ C * γ)

/-- `I5.cut_sq_err` is `∃ C, CutSqAt …` (definitional). -/
theorem exists_cutSqAt (hd : 2 ≤ d) (a CJ : ℝ) (k₀ : ℕ) (ha : 0 < a) (hCJ : 0 ≤ CJ) :
    ∃ C : ℕ, CutSqAt hd a CJ k₀ C :=
  I5.cut_sq_err hd a CJ k₀ ha hCJ

/-- **CUTSQ is monotone in the exponent** (`(n+2)/ε ≥ 1`). -/
theorem cutSqAt_mono {hd : 2 ≤ d} {a CJ : ℝ} {k₀ C C' : ℕ} (h : CutSqAt hd a CJ k₀ C)
    (hCC : C ≤ C') : CutSqAt hd a CJ k₀ C' := by
  intro V _ _ P 𝔗 htc r A hA v hv s Y hY hY1 ε γ hε hε1 hγ hΓ m
  refine (h V P 𝔗 htc r A hA v hv s Y hY hY1 ε γ hε hε1 hγ hΓ m).trans ?_
  have hx : (1 : ℝ) ≤ ((Fintype.card V : ℝ) + 2) / ε := by
    rw [le_div_iff₀ hε]; have : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _; linarith
  have hp : (((Fintype.card V : ℝ) + 2) / ε) ^ C ≤ (((Fintype.card V : ℝ) + 2) / ε) ^ C' :=
    pow_le_pow_right₀ hx hCC
  have hn : (0 : ℝ) ≤ ((Fintype.card V : ℝ) + 1) ^ 2 := by positivity
  gcongr

/-! ## Materialized copies are the same matrices -/

theorem aget_mkArr {m n : ℕ} (f : Fin m → Fin n → ℚ) (i : Fin m) (k : Fin n) :
    CITN.aget (CITN.mkArr f) i.val k.val = f i k := by
  simp [CITN.aget, CITN.mkArr]

theorem matA_eq {r : ℕ} (A : Matrix (Fin r) (Fin r) ℚ) : matA A = A := by
  funext i k
  exact aget_mkArr A i k

theorem vecA_eq {r : ℕ} (x : Fin r → ℚ) : vecA x = x := by
  funext i
  simp [vecA, CITN.vget, CITN.mkVec]

/-! ## The structure of the cuts -/

/-- The rank-one projector `bbᵀ/(bᵀb)`. -/
def rk1 {r : ℕ} (b : Fin r → ℚ) : Matrix (Fin r) (Fin r) ℚ := (b ⬝ᵥ b)⁻¹ • vecMulVec b b

/-- **The structure of one cut** (compress.md §4.4, Lemma D and Theorem SEL "the `b_i` nonzero,
rational and pairwise orthogonal"): `Q = 1 − Σ_b bbᵀ/(bᵀb)`, the kept vectors nonzero, pairwise
orthogonal, of squared length `≤ r` (entries of the rounded columns lie in `[−1, 1]`). -/
def CutOK {r : ℕ} (c : CutQ r) : Prop :=
  (∀ b ∈ c.bs, 0 < b ⬝ᵥ b ∧ b ⬝ᵥ b ≤ r) ∧ c.bs.Pairwise (fun b b' => b ⬝ᵥ b' = 0) ∧
    c.Q = 1 - (c.bs.map rk1).sum

/-- Every cut of a list has the structure `CutOK`. -/
def CutsOK {r : ℕ} (cs : List (CutQ r)) : Prop := ∀ c ∈ cs, CutOK c

/-! ## The real objects of the analysis -/

section Real

variable {V : Type} [DecidableEq V]

/-- The real projection family of a cut list (`ratOp` of `projAtQ`: identity at the root). -/
noncomputable def PrR {r : ℕ} (cs : List (CutQ r)) (j : ℕ) :
    EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r) :=
  ratOp (projAtQ cs j)

/-- **The projected chain** of the merged product, projected at the cuts `< s`
(`I5.echain`, IntegT5Sub.lean:598). -/
noncomputable def chainR (P : DirectedProblem V d) (𝔗 : PublicTable V d) (f : RProd V d)
    (cs : List (CutQ f.r)) (s : ℕ) : (t : ℕ) → Word d t → EuclideanSpace ℝ (Fin f.r) :=
  I5.echain P 𝔗 (toTM (fun κ => ratOp (f.A κ)) 𝔗.k) (PrR cs) (ratVec f.u) s

/-- **The discarded part at cut `s`**: `x_s − Π_s x_s` for the prefix vectors `x_s` of the chain
projected at the cuts `< s` (compress.md §4.5: "`Y_s = (I − Pr s) pre_s`"). -/
noncomputable def cutY (P : DirectedProblem V d) (𝔗 : PublicTable V d) (f : RProd V d)
    (cs : List (CutQ f.r)) (s : ℕ) (p : Word d s) : EuclideanSpace ℝ (Fin f.r) :=
  chainR P 𝔗 f cs s s p - PrR cs s (chainR P 𝔗 f cs s s p)

/-- **The live prefix covariance** at cut `s` (compress.md §4.2: "`Cov_s := Σ_{|w|=s} μ_s(w)
pre_s(w) pre_s(w)ᵀ`, `μ_s = 1{live}·mass d s`"). -/
noncomputable def covR (P : DirectedProblem V d) (𝔗 : PublicTable V d) (f : RProd V d)
    (cs : List (CutQ f.r)) (s : ℕ) : Matrix (Fin f.r) (Fin f.r) ℝ :=
  fun a b => ∑ p : Word d s, I5.liveμ P s p * (chainR P 𝔗 f cs s s p).ofLp a *
    (chainR P 𝔗 f cs s s p).ofLp b

/-- The Hilbert–Schmidt distance squared `Σ_{ab} (X_ab − Y_ab)²` of a rational and a real matrix. -/
noncomputable def hsSq {r : ℕ} (X : Matrix (Fin r) (Fin r) ℚ) (Y : Matrix (Fin r) (Fin r) ℝ) : ℝ :=
  ∑ a, ∑ b, ((X a b : ℝ) - Y a b) ^ 2

end Real

/-! ## The two branches of the procedure -/

/-- The output for `t ≥ 1`. -/
theorem compressWith_pos (cit : CITN.CITProc d) (kc : ℕ) (V : Type) [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗) {t : ℕ} (ht : t ≠ 0)
    (m : MixRepT V d) (η : ℚ) :
    compressWith cit kc V P 𝔗 sE t m η = MixRepT.single 1 (outRep P sE (mixQ m (tauMix η m.len))
      (cutsQ cit kc P 𝔗 sE (bigX (Fintype.card V) t η) (mixQ m (tauMix η m.len)) (t - 1)) t η) := by
  simp only [compressWith, if_neg ht]

/-- The output for `t = 0`. -/
theorem compressWith_zero (cit : CITN.CITProc d) (kc : ℕ) (V : Type) [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗) (m : MixRepT V d) (η : ℚ) :
    compressWith cit kc V P 𝔗 sE 0 m η =
      MixRepT.single 1 ⟨1, [], fun _ => rootVal (mixQ m (tauMix η m.len)) η, fun _ => 1⟩ := by
  simp [compressWith]

/-! ## Endpoints and certificates of the output -/

/-- The block unit vectors have `Σ x_i² ≤ 1`. -/
theorem blkUnit_sq_le {r : ℕ} (cs : List (CutQ r)) (t s : ℕ) : ∑ x, blkUnit cs t s x ^ 2 ≤ 1 := by
  unfold blkUnit
  split_ifs with h h'
  · set c := (finSigmaFinEquiv (⟨⟨s, h⟩, ⟨0, h'⟩⟩ : BIdx cs t)).val
    have e : ∀ x : Fin (widthD cs t), (if x.val = c then (1 : ℚ) else 0) ^ 2 =
        if x.val = c then 1 else 0 := by
      intro x; split_ifs <;> norm_num
    simp only [e]
    rw [Finset.sum_boole]
    have hc : ((Finset.univ.filter fun x : Fin (widthD cs t) => x.val = c).card : ℚ) ≤ 1 := by
      have : (Finset.univ.filter fun x : Fin (widthD cs t) => x.val = c).card ≤ 1 :=
        Finset.card_le_one.2 fun a ha b hb => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          exact Fin.ext (ha.trans hb.symm)
      exact_mod_cast this
    simpa using hc
  · simp
  · simp

/-- Every output entry carries a valid certificate. -/
theorem outEnt_cert {V : Type*} (f : RProd V d) (cs : List (CutQ f.r)) (t : ℕ) (η : ℚ)
    (κ : TKey V d) :
    ContrCert (outEnt f cs t η κ).1 (outEnt f cs t η κ).2.1 (outEnt f cs t η κ).2.2 := by
  unfold outEnt
  split_ifs
  · dsimp only
    rcases h : contrCertOfLDL (matA (roundG f cs t η κ)) with _ | ⟨L, D⟩
    · exact contrCert_zero
    · exact contrCertOfLDL_sound _ h
  · exact contrCert_zero

/-! ## Elementary parameter facts -/

theorem one_le_c0 (η : ℚ) : 1 ≤ c0 η := le_max_left _ _

theorem c0_pos (η : ℚ) : 0 < c0 η := one_le_c0 η

/-- `1/c₀ ≤ η` for `η > 0`. -/
theorem inv_c0_le {η : ℚ} (hη : 0 < η) : 1 / (c0 η : ℚ) ≤ η := by
  have h1 : η⁻¹ ≤ (⌈η⁻¹⌉₊ : ℚ) := Nat.le_ceil _
  have h2 : (⌈η⁻¹⌉₊ : ℚ) ≤ (c0 η : ℚ) := by exact_mod_cast le_max_right _ _
  have h3 : η⁻¹ ≤ (c0 η : ℚ) := h1.trans h2
  have hc : (0 : ℚ) < c0 η := by exact_mod_cast c0_pos η
  rw [div_le_iff₀ hc]
  calc (1 : ℚ) = η * η⁻¹ := (mul_inv_cancel₀ hη.ne').symm
    _ ≤ η * c0 η := mul_le_mul_of_nonneg_left h3 hη.le

/-- `c₀ ≤ ⌈1/η⌉ + 1`. -/
theorem c0_le (η : ℚ) : c0 η ≤ ⌈η⁻¹⌉₊ + 1 := by
  unfold c0; omega

end CritFPTAS.CompC
