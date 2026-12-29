import CritFPTAS.CITNSem

/-!
# CIT-N (obligation `citn`, v1): shared definitions, statement propositions, conditional assembly
# (sorry-free)

Design log: `formalization/reports/CITN-design.md` §12 (statement review v1 and the parallel proving
plan).  This module is **sorry-free**.  Node proof files `lean/CritFPTAS/citnN_<node>.lean` import it
(never the skeleton `CITNNodes.lean`, which contains the open nodes).

## Contents

1. **Definitions used by the node statements**, moved verbatim (v1) from the v0 skeleton
   `CITNNodes.lean`: `gExact`, `gamTgt`; and the new run of the counter automaton `cRun` (used by
   the v1 sub-nodes `cinst_target`, `crun_live`).
2. **Proved lemmas** moved verbatim from the v0 skeleton: `inv_Xb_le`, `final_arith` (node CN-G5,
   from `CITNNodes.lean`), `cutAt_citCuts_zero`, `citU_zero` (from `CITN.lean`).
3. **The frozen node statements as propositions** `P_<node>`: the exact type of the frozen node
   `<node>` of `CITNNodes.lean` (checked there by `example : P_<node> := @<node>`, so the two cannot
   drift apart).  A node proof file proves `N.<node> : P_<a> → … → P_<node>`, taking the nodes it
   may assume as explicit hypotheses (design report §12.5).  These propositions appear only as
   hypotheses of the conditional assembly and of node files, never in a target.
4. **Conditional assembly** `citN_spec_of_nodes`: the skeleton proof of the target `citN_spec_of`
   (v1 statement), with the nodes it uses as explicit hypotheses.  The skeleton `CITN.lean` and the
   final assembly `citnFinal.lean` instantiate it.
-/

set_option linter.unusedSectionVars false

universe u v

namespace CritFPTAS.CITN

open Finset
open scoped RealInnerProductSpace
open CritFPTAS.EngA CritFPTAS.KLA CritFPTAS.KEnum
open CriticalCounting.Walks.Cost (OnGrid)
open scoped Matrix

/-! ## 1. Definitions used by the node statements -/

section Walks

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-- The exact (normalized) centre Gram `⟨g_p, g_{p'}⟩/B² = E_raw[live(q)·1{N_p(q) = N_{p'}(q) ≤ J}
(1+θ)^{2N_p(q)}]/B²` (contact.md Theorem 5 (1)), for type lists `D = D(p)`, `D' = D(p')`. -/
noncomputable def gExact (P : DirectedProblem V d) (θ B : ℝ) (J s : ℕ)
    (D D' : List (V × MoveType V d)) : ℝ :=
  ∑ q : Word d s, lm P q *
    (if nCnt P q D = nCnt P q D' ∧ nCnt P q D ≤ J then (1 + θ) ^ (2 * nCnt P q D) / B ^ 2 else 0)

/-- The **target version** of `gamT` (Engine A replaced by its exact target): the quantity that
Proposition 11 identifies with the exact core inner product. -/
noncomputable def gamTgt (P : DirectedProblem V d) (𝔗 : PublicTable V d) (θ B : ℚ) (J t : ℕ)
    (last : Bool) (κ : TKey V d) (ca cb : HRec V d) : ℚ :=
  match P.slots κ.2.2.1 κ.2.1 (κ.2.2.2.1.1 κ.2.2.2.1.2) with
  | none => 0
  | some y =>
    if y ∈ P.S then
      match mkReq κ.2.2.2.2.flatten with
      | none => 0
      | some R =>
        (1 / (nL d : ℚ)) *
          (∏ i : Fin 𝔗.k, 𝔗.law i t κ.2.1 κ.2.2.1 κ.2.2.2.1
            ((κ.2.2.2.2.getD i.val []).map Prod.fst)) * B ^ 2 *
          target (cInst P ⟨J, ca.D, cb.D, R, some y⟩ R.length t
              (gamFin θ B J R.length κ.2.1 κ.2.2.1 y κ.2.2.2.1 last ca.u.toDart ca.D cb.u.toDart
                (nReq R))) [cStart P J R.length]
    else 0

end Walks

section Run

variable {V : Type} [DecidableEq V] {d : ℕ}

/-- **The run of the counter automaton** `cStep` (specification `cs`, tracker cap `K`) on a word
`q` (most recent letter first) from the start state `cStart` (root dart, counters `0`): the final
automaton state, the accumulated erased list (the erased sets `c :: earlierL` of all moves), and the
product of the unary weights of all moves.  (v1, for the sub-nodes `cinst_target`, `crun_live`;
the plain-walk run `aRun` of `CITNSem` is the analogue without counters.) -/
def cRun (P : DirectedProblem V d) (cs : CSpec V d) (K : ℕ) :
    {m : ℕ} → Word d m → CSt V cs.J K × List V × ℚ
  | 0, _ => ((.dart none P.root, 0, 0, 0), [], 1)
  | _ + 1, q =>
    let R := cRun P cs K (Fin.tail q)
    let st := cStep P cs K R.1 (q 0)
    (st.1, R.2.1 ++ st.2.2.1, R.2.2 * st.2.2.2)

end Run

/-! ## 2. Proved lemmas (moved verbatim from the v0 skeleton) -/

section Proved

/-- `1/X ≤ min(η,1)/(256(h+1))` for `X = Xb n h η`. -/
theorem inv_Xb_le (n h : ℕ) (η : ℚ) (hη : 0 < η) :
    1 / (Xb n h η : ℝ) ≤ min (η : ℝ) 1 / (256 * ((h : ℝ) + 1)) := by
  have hc : (η⁻¹ : ℚ) ≤ ⌈η⁻¹⌉₊ := Nat.le_ceil _
  have hcR : ((η : ℝ))⁻¹ ≤ (⌈η⁻¹⌉₊ : ℝ) := by exact_mod_cast hc
  have hηR : (0 : ℝ) < η := by exact_mod_cast hη
  have hX : (Xb n h η : ℝ) = 64 * ((n : ℝ) + 2) ^ 2 * ((h : ℝ) + 1) * ((⌈η⁻¹⌉₊ : ℝ) + 1) := by
    simp [Xb]
  have hn : (4 : ℝ) ≤ ((n : ℝ) + 2) ^ 2 := by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hh : (0 : ℝ) < (h : ℝ) + 1 := by positivity
  have hm : 0 < min (η : ℝ) 1 := lt_min hηR one_pos
  -- `1/min(η,1) ≤ ⌈1/η⌉ + 1`
  have hinv : 1 / min (η : ℝ) 1 ≤ (⌈η⁻¹⌉₊ : ℝ) + 1 := by
    rcases le_total (η : ℝ) 1 with h1 | h1
    · rw [min_eq_left h1, one_div]; linarith
    · rw [min_eq_right h1]; have : (0 : ℝ) ≤ ⌈η⁻¹⌉₊ := Nat.cast_nonneg _; linarith
  rw [hX, div_le_div_iff₀ (by positivity) (by positivity)]
  have hc0 : (0 : ℝ) ≤ (⌈η⁻¹⌉₊ : ℝ) + 1 := by positivity
  have key : 1 ≤ min (η : ℝ) 1 * ((⌈η⁻¹⌉₊ : ℝ) + 1) := by
    rw [one_div, inv_le_iff_one_le_mul₀ hm] at hinv; linarith
  nlinarith [mul_le_mul_of_nonneg_left hn (le_of_lt hh)]

/-- **[PROVED] Node CN-G5 (the final arithmetic).**  At `κ = ζ = 1/X` and
`ε = min(η,1)/(8(h+1))` the bound of Theorem 10 is `≤ η`, and the CCP bound holds:
`(1+κ)² + ζ ≤ 1 + 1/(h+1)` (contact.md §5.9 "Theorem 10 then gives error `≤ η`"; §5.10 "With
`κ, ζ ≤ 1/(8h)` this is the CCP bound"). -/
theorem final_arith (n h : ℕ) (η : ℚ) (hη : 0 < η) :
    ((((h - 1 : ℕ) : ℝ) * (1 + 1 / (Xb n h η : ℝ)) *
        (min (η : ℝ) 1 / (8 * ((h : ℝ) + 1)) + 1 / (Xb n h η : ℝ)) + 1 / (Xb n h η : ℝ)) *
      ((1 + 1 / (Xb n h η : ℝ)) ^ 2 + 1 / (Xb n h η : ℝ)) ^ (h - 1) ≤ (η : ℝ)) ∧
    (1 + 1 / (Xb n h η : ℝ)) ^ 2 + 1 / (Xb n h η : ℝ) ≤ 1 + 1 / ((h : ℝ) + 1) := by
  set x := 1 / (Xb n h η : ℝ) with hx
  set m := min (η : ℝ) 1 with hm
  have hηR : (0 : ℝ) < η := by exact_mod_cast hη
  have hm0 : 0 < m := lt_min hηR one_pos
  have hm1 : m ≤ 1 := min_le_right _ _
  have hmη : m ≤ η := min_le_left _ _
  have hh : (0 : ℝ) < (h : ℝ) + 1 := by positivity
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hxle : x ≤ m / (256 * ((h : ℝ) + 1)) := inv_Xb_le n h η hη
  have hxle1 : x ≤ 1 / 256 := by
    refine hxle.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  -- `Γ := (1+x)² + x ≤ 1 + 4x`
  have hΓ : (1 + x) ^ 2 + x ≤ 1 + 4 * x := by nlinarith
  have h4x : 4 * x ≤ 1 / (64 * ((h : ℝ) + 1)) := by
    have : 4 * x ≤ 4 * (m / (256 * ((h : ℝ) + 1))) := by linarith
    refine this.trans ?_
    rw [show 4 * (m / (256 * ((h : ℝ) + 1))) = m / (64 * ((h : ℝ) + 1)) by field_simp; ring]
    exact div_le_div_of_nonneg_right hm1 (by positivity)
  refine ⟨?_, ?_⟩
  · -- the power is at most `3`
    have hpow : ((1 + x) ^ 2 + x) ^ (h - 1) ≤ 3 := by
      have hb : (1 + x) ^ 2 + x ≤ Real.exp (4 * x) := hΓ.trans (by
        have := Real.add_one_le_exp (4 * x); linarith)
      have h0 : 0 ≤ (1 + x) ^ 2 + x := by positivity
      calc ((1 + x) ^ 2 + x) ^ (h - 1) ≤ (Real.exp (4 * x)) ^ (h - 1) :=
            pow_le_pow_left₀ h0 hb _
        _ = Real.exp ((h - 1 : ℕ) * (4 * x)) := by rw [← Real.exp_nat_mul]
        _ ≤ Real.exp 1 := by
            refine Real.exp_le_exp.2 ?_
            have hh1 : ((h - 1 : ℕ) : ℝ) ≤ (h : ℝ) + 1 := by
              have : ((h - 1 : ℕ) : ℝ) ≤ h := by exact_mod_cast Nat.sub_le h 1
              linarith
            calc ((h - 1 : ℕ) : ℝ) * (4 * x) ≤ ((h : ℝ) + 1) * (1 / (64 * ((h : ℝ) + 1))) :=
                  mul_le_mul hh1 h4x (by positivity) (by positivity)
              _ ≤ 1 := by rw [mul_one_div, div_le_one (by positivity)]; nlinarith
        _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith
    have hfirst : ((h - 1 : ℕ) : ℝ) * (1 + x) * (m / (8 * ((h : ℝ) + 1)) + x) + x ≤ m / 3 := by
      have hh1 : ((h - 1 : ℕ) : ℝ) ≤ (h : ℝ) + 1 := by
        have : ((h - 1 : ℕ) : ℝ) ≤ h := by exact_mod_cast Nat.sub_le h 1
        linarith
      have hx2 : x ≤ m / (256 * ((h : ℝ) + 1)) := hxle
      have hA : m / (8 * ((h : ℝ) + 1)) + x ≤ (33 / 256) * (m / ((h : ℝ) + 1)) := by
        have e1 : m / (8 * ((h : ℝ) + 1)) = (1 / 8) * (m / ((h : ℝ) + 1)) := by field_simp
        have e2 : m / (256 * ((h : ℝ) + 1)) = (1 / 256) * (m / ((h : ℝ) + 1)) := by field_simp
        rw [e1]; rw [e2] at hx2; linarith
      have hB0 : 0 ≤ m / (8 * ((h : ℝ) + 1)) + x := by positivity
      have hq : 0 ≤ m / ((h : ℝ) + 1) := by positivity
      have hqm : ((h : ℝ) + 1) * (m / ((h : ℝ) + 1)) = m := by field_simp
      have hx3 : x ≤ (1 / 256) * m := by
        refine hx2.trans ?_
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      have h1x : 1 + x ≤ 257 / 256 := by linarith
      calc ((h - 1 : ℕ) : ℝ) * (1 + x) * (m / (8 * ((h : ℝ) + 1)) + x) + x
          ≤ ((h : ℝ) + 1) * (257 / 256) * ((33 / 256) * (m / ((h : ℝ) + 1))) + (1 / 256) * m := by
            gcongr
        _ = (257 / 256) * (33 / 256) * (((h : ℝ) + 1) * (m / ((h : ℝ) + 1))) + (1 / 256) * m := by
            ring
        _ ≤ m / 3 := by rw [hqm]; nlinarith
    have hfirst0 : 0 ≤ ((h - 1 : ℕ) : ℝ) * (1 + x) * (m / (8 * ((h : ℝ) + 1)) + x) + x := by
      positivity
    calc (((h - 1 : ℕ) : ℝ) * (1 + x) * (m / (8 * ((h : ℝ) + 1)) + x) + x) *
          ((1 + x) ^ 2 + x) ^ (h - 1) ≤ (m / 3) * 3 := mul_le_mul hfirst hpow (by positivity)
            (by positivity)
      _ = m := by ring
      _ ≤ η := hmη
  · have : 1 / (64 * ((h : ℝ) + 1)) ≤ 1 / ((h : ℝ) + 1) :=
      one_div_le_one_div_of_le hh (by linarith)
    linarith

variable {d : ℕ}

/-- The first cut of CIT-N is the root cut `cut0`. -/
theorem cutAt_citCuts_zero {V : Type} [DecidableEq V] (P : DirectedProblem V d) (q : Par)
    (h : ℕ) : cutAt P (citCuts P q h) 0 = cut0 P := by
  unfold cutAt citCuts
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · simp
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
    simp [hh, cutD]

/-- **`U₀ = [1]`** for CIT-N's columns. -/
theorem citU_zero {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (q : Par)
    (h : ℕ) (k : Fin (widthOf P (citCuts P q h) h)) (w : Word d 0) :
    citU P q h 0 k w = if k.val = 0 then 1 else 0 := by
  have hroot : I14.endDart P w = some (none, P.root) := by
    simp [I14.endDart, DirectedProblem.run]
  unfold citU
  rw [cutAt_citCuts_zero]
  unfold uCol
  by_cases hk : k.val = 0
  · have hk1 : k.val < (cut0 P).cs.length := by simp [cut0, hk]
    rw [dif_pos hk1, if_pos hk]
    have e : ∀ i : Fin (cut0 P).cs.length, i = ⟨k.val, hk1⟩ := fun i =>
      Fin.ext (by
        have h1 : i.val < 1 := by simpa [cut0] using i.isLt
        show i.val = k.val
        omega)
    rw [Fintype.sum_eq_single ⟨k.val, hk1⟩ (fun i hi => absurd (e i) hi)]
    simp [cut0, rootRec, yC, hroot, nCnt, CutD.W, arrMat, aget, hk]
  · have hk1 : ¬ k.val < (cut0 P).cs.length := by simp [cut0]; omega
    rw [dif_neg hk1, if_neg hk]

end Proved

/-! ## 3. The frozen node statements as propositions

`P_<node>` is literally the type of `@<node>` in `CITNNodes.lean` (checked there by
`example : P_<node> := @<node>`).  Section variables of the skeleton appear as the leading
binders `{V : Type} [Fintype V] [DecidableEq V] {d : ℕ}` (walk nodes) or `{d : ℕ}` (bundles). -/

section Props

/-- Type of node CN-H1 `herd_approx`. -/
def P_herd_approx : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {s : ℕ}
    (M : ℕ) (_hM : 1 ≤ M) (w : Fin s → ℚ) (K : Fin s → Fin s → ℚ) (f : Fin s → E) (β ζ : ℝ)
    (_hf : ∀ i, ‖f i‖ ≤ β) (_hw0 : ∀ i, 0 ≤ w i) (_hw1 : ∑ i, w i = 1)
    (_hK : ∀ i j, |(K i j : ℝ) - ⟪f i, f j⟫| ≤ ζ),
    ‖(M : ℝ)⁻¹ • ((CriticalCounting.Walks.herd M w K).map f).sum - ∑ i, (w i : ℝ) • f i‖ ≤
      β / Real.sqrt M + Real.sqrt (16 * ζ)

/-- Type of node CN-C2 `nys_resid`. -/
def P_nys_resid : Prop :=
  ∀ {ι : Type u} {σ : Type v} [Fintype ι] [Fintype σ] (μ : ι → ℝ) (_hμ : ∀ p, 0 ≤ μ p)
    (v : σ → ι → ℝ) (K₀ : ι → ι → ℝ) (_hK₀ : ∀ p q, K₀ p q = K₀ q p) {m : ℕ}
    (y : Fin m → ι → ℝ) (c : Fin m → ℝ) (_hc : ∀ i, 0 < c i ∧ c i ≤ 1) (δ δ₁ δ₂ : ℝ)
    (_hδ : 0 < δ) (_hδ₁ : 0 ≤ δ₁) (_hδ₂ : 0 ≤ δ₂)
    (_h1 : hsSq μ (fun p q => ∑ S, v S p * v S q - K₀ p q) ≤ δ₁ ^ 2)
    (_h2 : hsSq μ (fun p q => ∑ i, c i * y i p * y i q - ∑ r, μ r * K₀ p r * K₀ r q) ≤ δ₂ ^ 2)
    (a : σ → ℝ),
    wsq μ (fun p => (∑ S, a S * v S p) -
        nysProj μ y (fun i => δ ^ 2 / c i) (fun p' => ∑ S, a S * v S p') p) ≤
      (Real.sqrt (δ₂ + δ ^ 2 / 4) + δ₁) * ∑ S, a S ^ 2

/-- Type of node CN-C2a `nys_contr`. -/
def P_nys_contr : Prop :=
  ∀ {ι : Type u} [Fintype ι] (μ : ι → ℝ) (_hμ : ∀ p, 0 ≤ μ p) {m : ℕ}
    (y : Fin m → ι → ℝ) (Λ : Fin m → ℝ) (_hΛ : ∀ i, 0 < Λ i) (f : ι → ℝ),
    wsq μ (fun p => f p - nysProj μ y Λ f p) ≤ wsq μ f

/-- Type of node CN-C3 `ldl_whiten`. -/
def P_ldl_whiten : Prop :=
  ∀ {ι : Type u} [Fintype ι] (μ : ι → ℝ) (_hμ : ∀ p, 0 ≤ μ p) {m : ℕ}
    (y : Fin m → ι → ℝ) (c : Fin m → ℚ) (_hc : ∀ i, 0 < c i ∧ c i ≤ 1) (δ : ℚ) (_hδ : 0 < δ)
    (Gt : Matrix (Fin m) (Fin m) ℚ) (_hGs : ∀ i k, Gt i k = Gt k i) (ζG : ℝ) (_hζ0 : 0 ≤ ζG)
    (_hζ : ζG ≤ (δ : ℝ) ^ 2 / 2)
    (_hG : ∀ x : Fin m → ℝ,
      |∑ i, ∑ k, x i * x k * ((Gt i k : ℝ) - gramM μ y i k)| ≤ ζG * ∑ i, x i ^ 2)
    (L : Matrix (Fin m) (Fin m) ℚ) (D : Fin m → ℚ)
    (_hLDL : Gt + Matrix.diagonal (fun i => δ ^ 2 / c i) = L * Matrix.diagonal D * Lᵀ)
    (Li : Matrix (Fin m) (Fin m) ℚ) (_hLi : L * Li = 1)
    (dh : Fin m → ℚ) (ρ : ℝ) (_hρ0 : 0 ≤ ρ) (_hρ : ρ ≤ 1 / 2)
    (_hdh : ∀ i, |(dh i : ℝ) ^ 2 * (D i : ℝ) - 1| ≤ ρ),
    (∀ x : Fin m → ℝ, wsq μ (fun p => ∑ k, x k * ∑ i, ((dh k * Li k i : ℚ) : ℝ) * y i p) ≤
        (1 + ρ + 4 * ζG / (δ : ℝ) ^ 2) * ∑ k, x k ^ 2) ∧
    ∀ f : ι → ℝ,
      wsq μ (fun p => colProj μ (fun k p' => ∑ i, ((dh k * Li k i : ℚ) : ℝ) * y i p') f p -
          nysProj μ y (fun i => (δ : ℝ) ^ 2 / (c i : ℝ)) f p) ≤
        (2 * ζG / (δ : ℝ) ^ 2 + ρ * (1 + 2 * ζG / (δ : ℝ) ^ 2)) ^ 2 * wsq μ f

/-- Type of node CN-C1 `clip_tail`. -/
def P_clip_tail : Prop :=
  ∀ {d : ℕ} (_hd : 2 ≤ d), ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (θ : ℝ), 0 ≤ θ →
      4 * Real.log (1 + θ) ≤ c → ∀ (s J : ℕ),
        hsSq (lm P) (fun q q' : Word d s => Kf P θ q q' - K0 P θ J q q') ≤
            (Fintype.card (Option V × V) : ℝ) * C * ((Fintype.card V : ℝ) + 1) ^ C *
              Real.exp (-(c * J / 2)) ∧
        hsSq (lm P) (fun q q' : Word d s => Kf P θ q q') ≤
            (Fintype.card (Option V × V) : ℝ) * C * ((Fintype.card V : ℝ) + 1) ^ C

open Classical in
/-- Type of node CN-B1 `kcol_split`. -/
def P_kcol_split : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d) (θ : ℝ)
    (_hθ : 0 ≤ θ) (J : ℕ) {j m : ℕ}
    (p : Word d j) (x : Word d m) (q : Word d (j + m)) (st : WalkState V)
    (_hst : P.run p = some st),
    K0 P θ J q (I14.joinW x p) * (if P.live (I14.joinW x p) then 1 else 0) =
      ∑ a ∈ Finset.range (J + 1), alphaE P (ersOf P p) (.dart st.pred st.cur) x *
        (if (I14.typeSet P q ∩ I14.typeSet P p).card = a then (1 + θ) ^ a else 0) *
        mMul P θ J (st.pred, st.cur) x q a

/-- Type of node CN-F1 `ghat_target`. -/
def P_ghat_target : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (_hd : 1 ≤ d) (P : DirectedProblem V d)
    (θ B : ℚ) (J s : ℕ) (D D' : List (V × MoveType V d)),
    (target (cInst P ⟨J, D, D', [], none⟩ 0 s (cgFin θ B J)) [cStart P J 0] : ℝ) =
      gExact P θ B J s D D'

/-- Type of node CN-F2 `gEnt_target`. -/
def P_gEnt_target : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (_hd : 1 ≤ d) (P : DirectedProblem V d)
    (θ B : ℚ) (_hB : B ≠ 0) (J s : ℕ) (c c' : HRec V d),
    (B : ℝ) ^ 2 * (target (cInst P ⟨J, c.D, c'.D, [], none⟩ 0 s
        (ygFin θ B J c.u.toDart c'.u.toDart)) [cStart P J 0] : ℝ) =
      ∑ q : Word d s, lm P q * yC P θ J c q * yC P θ J c' q

/-- Type of node CN-F3 `gamT_target`. -/
def P_gamT_target : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (_hd : 1 ≤ d) (P : DirectedProblem V d)
    (𝔗 : PublicTable V d) (θ B : ℚ)
    (_hB : B ≠ 0) (J t : ℕ) (last : Bool) (κ : TKey V d) (_hκ : κ.1 = t)
    (_hlen : κ.2.2.2.2.length = 𝔗.k) (ca cb : HRec V d),
    (gamTgt P 𝔗 θ B J t last κ ca cb : ℝ) =
      ∑ w : Word d (t + 1), lm P w * (if last then 1 else yC P θ J ca w) *
        stepK P 𝔗 κ (Fin.tail w) (w 0) * yC P θ J cb (Fin.tail w)

/-- Type of node CN-A `engA_err_c`. -/
def P_engA_err_c : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (_hEA : EngASpecStmt) (_hd : 1 ≤ d)
    (P : DirectedProblem V d) (cs : CSpec V d)
    (K s : ℕ) (fin : CSt V cs.J K → ℚ) (D : ℕ) (_hD : 0 < D) (_hfin : ∀ u, OnGrid D 1 (fin u))
    (M : ℕ) (_hM : 1 ≤ M),
    |(engA (cInst P cs K s fin) M [cStart P cs.J K] : ℝ) -
        (target (cInst P cs K s fin) [cStart P cs.J K] : ℝ)| ≤ (s : ℝ) / Real.sqrt (M : ℝ)

/-- Type of node CN-B2 `centre_hs`. -/
def P_centre_hs : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (_hd : 1 ≤ d) (P : DirectedProblem V d)
    (θ : ℚ) (_hθ : 0 < θ) (J MA Mc s : ℕ)
    (_hMc : 1 ≤ Mc) (ζA : ℝ) (_hζA0 : 0 ≤ ζA) (_hζA1 : ζA ≤ 1)
    (_hA : ∀ D D' : List (V × MoveType V d),
      |(ghat P θ ((1 + θ) ^ J) J s MA D D' : ℝ) - gExact P θ ((1 + θ) ^ J) J s D D'| ≤ ζA),
    hsSq (lm P) (fun q q' : Word d s =>
        ((centres P θ ((1 + θ) ^ J) J MA Mc s).map fun c =>
          (c.m : ℝ) * yC P θ J c q * yC P θ J c q').sum -
        ∑ W : Word d s, lm P W * K0 P θ J q W * K0 P θ J q' W) ≤
      ((s : ℝ) * ((J : ℝ) + 1) * (1 + (θ : ℝ)) ^ (4 * J) *
        (1 / Real.sqrt (Mc : ℝ) + Real.sqrt (48 * ζA))) ^ 2

/-- Type of node CN-D `sub_nys`. -/
def P_sub_nys : Prop :=
  ∀ {d : ℕ} (_hd : 2 ≤ d) (a CJ : ℝ) (k₀ : ℕ) (_ha : 0 < a) (_hCJ : 0 ≤ CJ) (θ : ℝ)
    (_hθ0 : 0 < θ) (_hθ1 : θ < 1),
    ∃ Cθ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
      (𝔗 : PublicTable V d), TabConst a CJ k₀ 𝔗 →
      ∀ (h s r : ℕ) (u : Fin r → Word d s → ℝ) (β ρ' ε₁ : ℝ), 0 ≤ β → 0 ≤ ρ' → 0 < ε₁ → ε₁ ≤ 1 →
        (∀ x : (Option V × V) × Finset (V × MoveType V d) → ℝ,
          wsq (lm P) (fun q => ∑ y, x y * vD P θ y q -
              colProj (lm P) u (fun q' => ∑ y, x y * vD P θ y q') q) ≤ β ^ 2 * ∑ y, x y ^ 2) →
        (∀ f : Word d s → ℝ,
          wsq (lm P) (fun q => f q - colProj (lm P) u f q) ≤ (1 + ρ') ^ 2 * wsq (lm P) f) →
        SubAt P 𝔗 h s u
          ((1 + ρ') * Real.sqrt (Fintype.card (Option V × V)) * ε₁ +
            β * Real.sqrt (Fintype.card (Option V × V)) *
              Real.sqrt ((((Fintype.card V : ℝ) + 2) / ε₁) ^ Cθ))

/-- Type of node CN-E `hyb_error`. -/
def P_hyb_error : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (_hd : 1 ≤ d) (P : DirectedProblem V d)
    (𝔗 : PublicTable V d) (h r : ℕ)
    (_hr : 1 ≤ r) (u : (j : ℕ) → Fin r → Word d j → ℝ) (ks : ℕ → List (TKey V d))
    (core : ℕ → TKey V d → Matrix (Fin r) (Fin r) ℚ) (κ ε ζ : ℝ) (_hκ : 0 ≤ κ) (_hε : 0 ≤ ε)
    (_hζ : 0 ≤ ζ) (_hU0 : ∀ (k : Fin r) (w : Word d 0), u 0 k w = if k.val = 0 then 1 else 0)
    (_hNC : ∀ j < h, NCAt P (u j) κ) (_hSUB : ∀ j, 1 ≤ j → j < h → SubAt P 𝔗 h j (u j) ε)
    (_hK : KeysOK P 𝔗 ks h) (_hC : CoreErr P 𝔗 h r u ks core ζ),
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (u₀ v : E)
      (M : TKey V d → E →L[ℝ] E), UnitData u₀ v M →
        |(mkObj r h ks core).valT h M u₀ v - I4.liveInt P 𝔗 h u₀ v M| ≤
          (((h - 1 : ℕ) : ℝ) * (1 + κ) * (ε + ζ) + ζ) * ((1 + κ) ^ 2 + ζ) ^ (h - 1)

/-- Type of node CN-P13 `layer_ccp`. -/
def P_layer_ccp : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (_hd : 1 ≤ d) (P : DirectedProblem V d)
    (𝔗 : PublicTable V d) (h r : ℕ)
    (_hr : 1 ≤ r) (u : (j : ℕ) → Fin r → Word d j → ℝ) (ks : ℕ → List (TKey V d))
    (core : ℕ → TKey V d → Matrix (Fin r) (Fin r) ℚ) (κ ζ : ℝ) (_hκ : 0 ≤ κ) (_hζ : 0 ≤ ζ)
    (_hNC : ∀ j < h, NCAt P (u j) κ) (_hK : KeysOK P 𝔗 ks h)
    (_hC : CoreErr P 𝔗 h r u ks core ζ)
    (_hθ : (1 + κ) ^ 2 + ζ ≤ 1 + 1 / ((h : ℝ) + 1)),
    (mkObj r h ks core).LayerCCP h

/-- Type of node CN-G1 `cuts_nc`. -/
def P_cuts_nc : Prop :=
  ∀ {d : ℕ} (_hEA : EngASpecStmt) (_hInv : InvQUnitLowerStmt) (_hd : 2 ≤ d) (p : Prec)
    (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (h : ℕ) (η : ℚ)
    (_hη : 0 < η),
    ∀ j < h, NCAt P (citU P (mkPar p (Fintype.card V) h η) h j)
      (1 / (Xb (Fintype.card V) h η : ℝ))

/-- Type of node CN-G2 `cuts_sub`. -/
def P_cuts_sub : Prop :=
  ∀ {d : ℕ} (_hEA : EngASpecStmt) (_hInv : InvQUnitLowerStmt) (_hd : 2 ≤ d),
    ∃ kθ₀ : ℕ, ∀ kθ : ℕ, kθ₀ ≤ kθ → ∀ (a CJ : ℝ) (k₀ : ℕ), 0 < a → 0 ≤ CJ →
      ∃ kp₀ : ℕ, ∀ kp kc : ℕ, kp₀ ≤ kp →
        ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
          (𝔗 : PublicTable V d), TabConst a CJ k₀ 𝔗 → ∀ (h : ℕ) (η : ℚ), 0 < η →
          ∀ j, 1 ≤ j → j < h →
            SubAt P 𝔗 h j (citU P (mkPar ⟨kθ, kp, kc⟩ (Fintype.card V) h η) h j)
              (min (η : ℝ) 1 / (8 * ((h : ℝ) + 1)))

/-- Type of node CN-G3 `cuts_core`. -/
def P_cuts_core : Prop :=
  ∀ {d : ℕ} (_hEA : EngASpecStmt) (_hInv : InvQUnitLowerStmt) (_hd : 2 ≤ d) (p : Prec)
    (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (𝔗 : PublicTable V d)
    (sE : SuppEnum 𝔗) (h : ℕ) (η : ℚ) (_hη : 0 < η),
    CoreErr P 𝔗 h (widthOf P (citCuts P (mkPar p (Fintype.card V) h η) h) h)
      (citU P (mkPar p (Fintype.card V) h η) h) (citKs P sE)
      (coreOf P 𝔗 sE (mkPar p (Fintype.card V) h η) h
        (citCuts P (mkPar p (Fintype.card V) h η) h)
        (widthOf P (citCuts P (mkPar p (Fintype.card V) h η) h) h))
      (1 / (Xb (Fintype.card V) h η : ℝ))

/-- Type of node CN-G6 `citN_size`. -/
def P_citN_size : Prop :=
  ∀ {d : ℕ} (_hd : 2 ≤ d) (kθ kp : ℕ), ∃ C : ℕ, ∀ (kc : ℕ) (V : Type) [Fintype V]
    [DecidableEq V] (P : DirectedProblem V d) (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗) (h : ℕ)
    (η : ℚ), 0 < η → ∀ K Ns mm B : ℕ, TabBound 𝔗 K Ns mm B →
      (citN ⟨kθ, kp, kc⟩ V P 𝔗 sE h η).size ≤
        (Fintype.card V + tabW d K Ns mm B + h + ⌈η⁻¹⌉₊ + 2) ^ C

/-! ### v1 sub-nodes (statement review, design report §12.1) -/

/-- Type of node CN-H2 `hrun_error` (v1). -/
def P_hrun_error : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (_hd : 1 ≤ d) (P : DirectedProblem V d)
    (θ B : ℚ) (J s MA Mc : ℕ)
    (_hMc : 1 ≤ Mc) {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (Inv : ℕ → WSt V → List V → List (V × MoveType V d) → Prop)
    (Ψ : ℕ → WSt V → List V → List (V × MoveType V d) → F) (Λ : ℕ → WSt V → F)
    (β γ ζ : ℝ) (_hβ : 0 ≤ β) (_hγ : 0 ≤ γ) (_hζ : 0 ≤ ζ)
    (_hI0 : Inv 0 (rootRec P).u (rootRec P).E (rootRec P).D)
    (_hIS : ∀ j < s, ∀ c : HRec V d, Inv j c.u c.E c.D → ∀ x ∈ hExtend P c,
      Inv (j + 1) x.2.u x.2.E x.2.D)
    (_hΨ : ∀ j ≤ s, ∀ u E D, Inv j u E D → ‖Ψ j u E D‖ ≤ β)
    (_hΛ : ∀ j ≤ s, ∀ u, ‖Λ j u‖ ≤ γ)
    (_hcons : ∀ j < s, ∀ c : HRec V d, Inv j c.u c.E c.D →
      ⟪Ψ j c.u c.E c.D, Λ j c.u⟫ =
        ((hExtend P c).map fun x => ⟪Ψ (j + 1) x.2.u x.2.E x.2.D, Λ (j + 1) x.2.u⟫).sum /
          (nL d : ℝ))
    (_hGr : ∀ j < s, ∀ c c' : HRec V d, Inv (j + 1) c.u c.E c.D →
      Inv (j + 1) c'.u c'.E c'.D → c.u = c'.u →
      |(hGram P θ B J s MA (s - (j + 1)) c.u c c' : ℝ) -
          ⟪Ψ (j + 1) c.u c.E c.D, Ψ (j + 1) c'.u c'.E c'.D⟫| ≤ ζ),
    |((centres P θ B J MA Mc s).map fun c => (c.m : ℝ) * ⟪Ψ s c.u c.E c.D, Λ s c.u⟫).sum -
        ⟪Ψ 0 (rootRec P).u (rootRec P).E (rootRec P).D, Λ 0 (rootRec P).u⟫| ≤
      (s : ℝ) * γ * (β / Real.sqrt (Mc : ℝ) + Real.sqrt (16 * ζ))

/-- Type of node CN-H3 `centres_mass` (v1). -/
def P_centres_mass : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (_hd : 1 ≤ d) (P : DirectedProblem V d)
    (θ B : ℚ) (J MA Mc s : ℕ) (_hMc : 1 ≤ Mc),
    (∀ c ∈ centres P θ B J MA Mc s, 0 < c.m) ∧
      ((centres P θ B J MA Mc s).map HRec.m).sum ≤ 1

/-- Type of node CN-B0 `avoid_eq` (v1). -/
def P_avoid_eq : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (_hd : 1 ≤ d) (P : DirectedProblem V d)
    (F : List V) (u : WSt V) (r : ℕ),
    (avoid (wInst P) F (u, 0, 0, 0) r : ℝ) = ∑ x : Word d r, mass d r * alphaE P F u x

/-- Type of node CN-F0 `cinst_target` (v1). -/
def P_cinst_target : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (_hd : 1 ≤ d) (P : DirectedProblem V d)
    (cs : CSpec V d) (K s : ℕ) (fin : CSt V cs.J K → ℚ),
    (target (cInst P cs K s fin) [cStart P cs.J K] : ℝ) =
      ∑ q : Word d s, lm P q * ((cRun P cs K q).2.2 : ℝ) * (fin (cRun P cs K q).1 : ℝ)

/-- Type of node CN-F0b `crun_live` (v1). -/
def P_crun_live : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d) (cs : CSpec V d)
    (K : ℕ) {s : ℕ} (q : Word d s) (st : WalkState V) (_hst : P.run q = some st),
    (cRun P cs K q).1.1 = .dart st.pred st.cur ∧
    ((cRun P cs K q).1.2.1 : ℕ) = min (nCnt P q cs.Da) (cs.J + 1) ∧
    ((cRun P cs K q).1.2.2.1 : ℕ) = min (nCnt P q cs.Db) (cs.J + 1) ∧
    ((cRun P cs K q).2.2 = 0 ∨ (cRun P cs K q).2.2 = 1) ∧
    ((cs.req.map Prod.fst).Nodup → cs.req.length ≤ K → (∀ y, cs.xa = some y → y ∈ P.S) →
      ((cRun P cs K q).2.2 = 1 ∧ ((cRun P cs K q).1.2.2.2 : ℕ) = nReq cs.req ↔
        (∀ x ∈ cs.req, P.pastType q x.1 = x.2) ∧ ∀ y, cs.xa = some y → y ∈ st.R))

open Classical in
/-- Type of node CN-F3a `stepK_eq` (v1). -/
def P_stepK_eq : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)
    (𝔗 : PublicTable V d) (κ : TKey V d) {t : ℕ} (p : Word d t) (ℓ : Letter d)
    (st : WalkState V) (_hst : P.run p = some st) (_hκ : κ.1 = t)
    (_hlen : κ.2.2.2.2.length = 𝔗.k),
    stepK P 𝔗 κ p ℓ =
      if κ.2.1 = st.pred ∧ κ.2.2.1 = st.cur ∧ κ.2.2.2.1 = ℓ ∧
          ∀ x ∈ κ.2.2.2.2.flatten, P.pastType p x.1 = x.2 then
        ∏ i : Fin 𝔗.k,
          (𝔗.law i t st.pred st.cur ℓ ((κ.2.2.2.2.getD i.val []).map Prod.fst) : ℝ)
      else 0

end Props

/-! ## 4. Conditional assembly of the target (the skeleton proof, nodes as hypotheses) -/

section Assembly

variable {d : ℕ}

/-- **The target `citN_spec_of` (v1 statement) from its nodes**: the v0 skeleton proof of
`CITN.citN_spec_of`, with `kθ ≥ kθ₀` in place of `kθ₀` (monotone form, design report §12.1 S1),
taking the nodes `cuts_nc`, `cuts_sub`, `cuts_core`, `citN_size`, `hyb_error`, `layer_ccp` as
hypotheses; the proved pieces `citKs_ok`, `final_arith`, `citU_zero`, `citN_endpointLE` are used
directly. -/
theorem citN_spec_of_nodes (H_cuts_nc : P_cuts_nc) (H_cuts_sub : P_cuts_sub)
    (H_cuts_core : P_cuts_core) (H_citN_size : P_citN_size) (H_hyb_error : P_hyb_error)
    (H_layer_ccp : P_layer_ccp) (hEA : EngASpecStmt) (hInv : InvQUnitLowerStmt) (hd : 2 ≤ d) :
    ∃ kθ₀ : ℕ, ∀ kθ : ℕ, kθ₀ ≤ kθ → ∀ (a CJ : ℝ) (k₀ : ℕ), 0 < a → 0 ≤ CJ →
      ∃ kp₀ : ℕ, ∀ kp kc : ℕ, kp₀ ≤ kp →
      ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
        (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗) (h : ℕ) (η : ℚ), 0 < η → TabConst a CJ k₀ 𝔗 →
        (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (u v : E)
            (M : TKey V d → E →L[ℝ] E), UnitData u v M →
          |(citN ⟨kθ, kp, kc⟩ V P 𝔗 sE h η).valT h M u v - I4.liveInt P 𝔗 h u v M| ≤ η) ∧
        (∀ K Ns mm B : ℕ, TabBound 𝔗 K Ns mm B →
          (citN ⟨kθ, kp, kc⟩ V P 𝔗 sE h η).size ≤
            (Fintype.card V + tabW d K Ns mm B + h + ⌈η⁻¹⌉₊ + 2) ^ C) ∧
        (citN ⟨kθ, kp, kc⟩ V P 𝔗 sE h η).LayerCCP h ∧
        (citN ⟨kθ, kp, kc⟩ V P 𝔗 sE h η).EndpointLE 1 := by
  obtain ⟨kθ₀, hsub⟩ := H_cuts_sub hEA hInv hd
  refine ⟨kθ₀, fun kθ hkθ a CJ k₀ ha hCJ => ?_⟩
  obtain ⟨kp₀, hsub'⟩ := hsub kθ hkθ a CJ k₀ ha hCJ
  refine ⟨kp₀, fun kp kc hkp => ?_⟩
  obtain ⟨C, hC⟩ := H_citN_size hd kθ kp
  refine ⟨C, fun V _ _ P 𝔗 sE h η hη hT => ?_⟩
  have hd1 : 1 ≤ d := by omega
  have hNC := H_cuts_nc hEA hInv hd ⟨kθ, kp, kc⟩ V P h η hη
  have hS := hsub' kp kc hkp V P 𝔗 hT h η hη
  have hCo := H_cuts_core hEA hInv hd ⟨kθ, kp, kc⟩ V P 𝔗 sE h η hη
  have hK := citKs_ok P 𝔗 sE h
  obtain ⟨hfin, hccp⟩ := final_arith (Fintype.card V) h η hη
  have hX : (0 : ℝ) ≤ 1 / (Xb (Fintype.card V) h η : ℝ) := by positivity
  have hηR : (0 : ℝ) < η := by exact_mod_cast hη
  have hε : (0 : ℝ) ≤ min (η : ℝ) 1 / (8 * ((h : ℝ) + 1)) := by
    have : 0 ≤ min (η : ℝ) 1 := le_min hηR.le zero_le_one
    positivity
  refine ⟨fun E _ _ _ u v M hU => ?_, hC kc V P 𝔗 sE h η hη, ?_, citN_endpointLE _ _ _ _ _ _⟩
  · rw [citN_eq]
    exact (H_hyb_error hd1 P 𝔗 h _ (one_le_widthOf _ _ _) _ _ _ _ _ _ hX hε hX
      (citU_zero P _ h) hNC hS hK hCo E u v M hU).trans hfin
  · rw [citN_eq]
    exact H_layer_ccp hd1 P 𝔗 h _ (one_le_widthOf _ _ _) _ _ _ _ _ hX hX hNC hK hCo hccp

end Assembly

end CritFPTAS.CITN
