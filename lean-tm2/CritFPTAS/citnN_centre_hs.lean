import CritFPTAS.citnDefsNodes

/-!
# citn node `centre_hs` (Node CN-B2: contact.md Theorem 5, centre herding replaces (I16))

Frozen statement: `lean/CritFPTAS/CITNNodes.lean:209`, theorem `CritFPTAS.CITN.centre_hs` (v1);
its type is `P_centre_hs` (`citnDefsNodes.lean:349`).  Proved here as
`N.centre_hs : P_hrun_error → P_kcol_split → P_avoid_eq → P_centre_hs`, and as
`N.centre_hs_proof` with the frozen binders written out.  `may_assume` = `hrun_error`,
`kcol_split`, `avoid_eq`, `herd_approx`; `herd_approx` is not used directly (it enters only through
`hrun_error`), so it is dropped (design report §12.5.2).

Source (contact.md Theorem 5): "Suppose the Gram entries are computed with Engine-A error `ζ_A` on
`⟨g,g'⟩/B²`. Then the final lists `(W_i, c_i)` at cut `s` satisfy
`‖Ĉ − C₀‖_HS ≤ s(J₀+1)B⁴(1/√M_c + √(24ζ_A))`, where `Ĉ = Σ_i c_i y_{W_i} ⊗ y_{W_i}`;
`C₀ = E_raw[y_W ⊗ y_W] = K₀ ∘ K₀`" — with `√(48ζ_A)` for the main line's `herd` (CN-H1's constant
`16`).

## Proof (Theorem 2 = `hrun_error`, instantiated)

* **Feature space** `F = EuclideanSpace ℝ (CentreHSIdx d s J)`, one fixed index type for all cuts:
  `Σ m : Fin (s+1), Word d m × (Word d s × Fin (J+1)) × (Word d s × Fin (J+1))` (continuation
  length `m`, continuation `x`, `(q, a)`, `(q', a')`).  `Ψ_j(u,E,D)` lives on the block
  `m = s − j`: `√mass(m)·α_E(u,x)·√μ(q) g_D(q,a)·√μ(q') g_D(q',a') / B²`, with
  `g_D(q,a) = 1{N_D(q) = a}(1+θ)^a` (`centre_hs_g`); `Λ_{j,u}` (for a dart `u = δ`):
  `B²·√mass(m)·√μ(q) m_a(x,q)·√μ(q') m_{a'}(x,q')·H(q,q')` (`mMul`), `0` on the dead state.
* **Invariant** `Inv j u E D` (`centre_hs_Inv`): some live prefix `p` of length `j` realizes the
  record: `aRun` state `u` = its end dart, `E = ersOf p`, `R = S \ E`, `D.toFinset = D(p)`, departed
  vertices erased.  Root: `centre_hs_inv_root`; one letter: `centre_hs_step` (the `hExtend`
  candidate of `ℓ` is realized by `ℓ :: p`, otherwise `ℓ :: p` is dead).
* **Gram** (`centre_hs_gram`): `⟨Ψ_j(u,E,D), Ψ_j(u,E',D')⟩ = (Σ_x mass·α_{E++E'}) · gExact(D,D')²`;
  with `avoid_eq` this is `avoid(E++E') · gExact²`, so `|hGram − ⟨Ψ,Ψ'⟩| ≤ 3ζ_A`
  (`centre_hs_gram_err`; `0 ≤ gExact ≤ 1`, `0 ≤ avoid ≤ 1`, `ζ_A ≤ 1`).  `β = 1`
  (`centre_hs_psi_norm`), `γ = (J+1)B⁴‖H‖_HS` (`centre_hs_lam_norm`; `0 ≤ m_a ≤ B`), `ζ = 3ζ_A`.
* **Consistency** (`centre_hs_cons`): by `kcol_split` (Lemma 4, `centre_hs_kcol`) the potential at a
  realized record is `Σ_x mass(x)·G(x ++ p)` with `G(w) = Σ_{q,q'} μμ' H y_w y_w`
  (`centre_hs_pot`); the first-letter recursion of continuations (`centre_hs_sum_first`) and
  `mass(m+1) = mass(m)/|L|` give the identity; dead and hitting letters contribute `0`.
* **Ends**: at `j = s` the potential of any record is `⟨y_c ⊗ y_c, H⟩` (`centre_hs_pot_top`), at
  `j = 0` it is `⟨C₀, H⟩` (`centre_hs_pot_root`); with `H = Ĉ − C₀` the telescope gives
  `‖H‖²_HS ≤ s(J+1)B⁴‖H‖_HS(1/√M_c + √(48ζ_A))`, hence the claim.

## Reuse

`CritFPTAS.I14.sum_word_succ`, `I14.joinW`, `I14.live_of_live_joinW`, `I4.card_word_mass`,
`DirectedProblem.run_ext`, `DirectedProblem.run_inv`, `DirectedProblem.mem_earlier`,
`DirectedProblem.pastType_succ_of_run`, `KEnum.mem_lettersQ`, `KEnum.length_lettersQ`; Mathlib
`EuclideanSpace.inner_toLp_toLp`, `real_inner_self_eq_norm_sq`, `Fintype.sum_sigma`,
`Fintype.sum_prod_type`, `Fintype.sum_unique`, `Fin.sum_univ_eq_sum_range`, `List.sum_toFinset`,
`List.dedup_sublist`, `List.Sublist.eq_of_length`, `List.map_flatMap`, `Finset.sum_mul_sum`,
`Real.mul_self_sqrt`, `pow_le_pow_iff_left₀`, `sq_le_one_iff_abs_le_one`.  The node hypotheses:
`P_hrun_error` (CN-H2), `P_kcol_split` (CN-B1), `P_avoid_eq` (CN-B0), verbatim types from
`citnDefsNodes.lean`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.CITN.N

open Finset
open scoped RealInnerProductSpace
open CritFPTAS CritFPTAS.CITN CritFPTAS.EngA CritFPTAS.KEnum

section CentreHS

/-! ### Letters, masses -/

theorem centre_hs_card_letter (d : ℕ) : Fintype.card (Letter d) = d.factorial * d := by
  simp [Letter, Fintype.card_prod, Fintype.card_perm]

theorem centre_hs_toFinset_lettersQ (d : ℕ) : (lettersQ d).toFinset = Finset.univ :=
  Finset.eq_univ_iff_forall.2 fun ℓ => List.mem_toFinset.2 (mem_lettersQ d ℓ)

theorem centre_hs_lettersQ_nodup (d : ℕ) : (lettersQ d).Nodup := by
  have hlen : (lettersQ d).dedup.length = (lettersQ d).length := by
    rw [← List.card_toFinset, centre_hs_toFinset_lettersQ, Finset.card_univ,
      centre_hs_card_letter, length_lettersQ]
  have := (List.dedup_sublist (lettersQ d)).eq_of_length hlen
  rw [← this]
  exact List.nodup_dedup _

theorem centre_hs_sum_lettersQ {X : Type*} [AddCommMonoid X] (d : ℕ) (f : Letter d → X) :
    ((lettersQ d).map f).sum = ∑ ℓ, f ℓ := by
  rw [← List.sum_toFinset f (centre_hs_lettersQ_nodup d), centre_hs_toFinset_lettersQ]

theorem centre_hs_nL (d : ℕ) : nL d = d.factorial * d := length_lettersQ d

theorem centre_hs_sum_mass {d : ℕ} (hd : 1 ≤ d) (r : ℕ) : ∑ _x : Word d r, mass d r = 1 := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact I4.card_word_mass hd r

theorem centre_hs_mass_nonneg (d r : ℕ) : 0 ≤ mass d r := by
  unfold mass; positivity

theorem centre_hs_mass_succ (d r : ℕ) :
    mass d (r + 1) = mass d r / (nL d : ℝ) := by
  rw [centre_hs_nL]; unfold mass; rw [pow_succ, div_eq_mul_inv]

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

theorem centre_hs_lm_nonneg (P : DirectedProblem V d) {s : ℕ} (q : Word d s) : 0 ≤ lm P q := by
  unfold lm; split_ifs
  · exact centre_hs_mass_nonneg d s
  · exact le_rfl

theorem centre_hs_lm_le (P : DirectedProblem V d) {s : ℕ} (q : Word d s) : lm P q ≤ mass d s := by
  unfold lm; split_ifs
  · exact le_rfl
  · exact centre_hs_mass_nonneg d s

theorem centre_hs_sum_lm_le (hd : 1 ≤ d) (P : DirectedProblem V d) (s : ℕ) :
    ∑ q : Word d s, lm P q ≤ 1 :=
  (Finset.sum_le_sum fun q _ => centre_hs_lm_le P q).trans (centre_hs_sum_mass hd s).le

/-! ### The crossing factor -/

theorem centre_hs_alphaE_01 (P : DirectedProblem V d) (E : List V) (u : WSt V) {m : ℕ}
    (x : Word d m) : alphaE P E u x = 0 ∨ alphaE P E u x = 1 := by
  unfold alphaE; split_ifs <;> simp

theorem centre_hs_alphaE_nonneg (P : DirectedProblem V d) (E : List V) (u : WSt V) {m : ℕ}
    (x : Word d m) : 0 ≤ alphaE P E u x := by
  rcases centre_hs_alphaE_01 P E u x with h | h <;> simp [h]

theorem centre_hs_alphaE_le (P : DirectedProblem V d) (E : List V) (u : WSt V) {m : ℕ}
    (x : Word d m) : alphaE P E u x ≤ 1 := by
  rcases centre_hs_alphaE_01 P E u x with h | h <;> simp [h]

theorem centre_hs_alphaE_sq (P : DirectedProblem V d) (E : List V) (u : WSt V) {m : ℕ}
    (x : Word d m) : alphaE P E u x * alphaE P E u x = alphaE P E u x := by
  rcases centre_hs_alphaE_01 P E u x with h | h <;> rw [h] <;> norm_num

theorem centre_hs_alphaE_append (P : DirectedProblem V d) (E E' : List V) (u : WSt V) {m : ℕ}
    (x : Word d m) : alphaE P (E ++ E') u x = alphaE P E u x * alphaE P E' u x := by
  unfold alphaE
  have key : ((aRun P u x).2.2.1.all fun y => !decide (y ∈ E ++ E')) =
      (((aRun P u x).2.2.1.all fun y => !decide (y ∈ E)) &&
        ((aRun P u x).2.2.1.all fun y => !decide (y ∈ E'))) := by
    rw [Bool.eq_iff_iff]
    simp only [List.all_eq_true, Bool.and_eq_true, List.mem_append, Bool.not_eq_true',
      decide_eq_false_iff_not, not_or]
    constructor
    · intro h; exact ⟨fun y hy => (h y hy).1, fun y hy => (h y hy).2⟩
    · intro h y hy; exact ⟨h.1 y hy, h.2 y hy⟩
  rw [key]
  cases (aRun P u x).2.2.1.all fun y => !decide (y ∈ E) <;>
    cases (aRun P u x).2.2.1.all fun y => !decide (y ∈ E') <;> simp

/-- The total avoidance mass is in `[0, 1]`. -/
theorem centre_hs_avoid_bounds (hd : 1 ≤ d) (P : DirectedProblem V d) (E : List V) (u : WSt V)
    (m : ℕ) : 0 ≤ ∑ x : Word d m, mass d m * alphaE P E u x ∧
      ∑ x : Word d m, mass d m * alphaE P E u x ≤ 1 := by
  refine ⟨Finset.sum_nonneg fun x _ =>
    mul_nonneg (centre_hs_mass_nonneg d m) (centre_hs_alphaE_nonneg P E u x), ?_⟩
  refine (Finset.sum_le_sum fun x _ => ?_).trans (centre_hs_sum_mass hd m).le
  exact mul_le_of_le_one_right (centre_hs_mass_nonneg d m) (centre_hs_alphaE_le P E u x)

/-! ### The multiplier -/

theorem centre_hs_mMul_nonneg (P : DirectedProblem V d) (θ : ℝ) (hθ : 0 ≤ θ) (J : ℕ)
    (δ : Option V × V) {m s : ℕ} (x : Word d m) (q : Word d s) (a : ℕ) :
    0 ≤ mMul P θ J δ x q a := by
  unfold mMul; dsimp only; split_ifs
  · positivity
  · exact le_rfl

theorem centre_hs_mMul_le (P : DirectedProblem V d) (θ : ℝ) (hθ : 0 ≤ θ) (J : ℕ)
    (δ : Option V × V) {m s : ℕ} (x : Word d m) (q : Word d s) (a : ℕ) :
    mMul P θ J δ x q a ≤ (1 + θ) ^ J := by
  unfold mMul; dsimp only; split_ifs with h
  · exact pow_le_pow_right₀ (by linarith) (by omega)
  · positivity

/-! ### The feature space -/

/-- `g_D(q, a) = 1{N_D(q) = a}(1+θ)^a`. -/
noncomputable def centre_hs_g (P : DirectedProblem V d) (θ : ℝ) {J s : ℕ}
    (D : List (V × MoveType V d)) (q : Word d s) (a : Fin (J + 1)) : ℝ :=
  if nCnt P q D = a.val then (1 + θ) ^ a.val else 0

/-- The index set of the feature space: (continuation length `m ≤ s`, continuation `x`, `(q, a)`,
`(q', a')`). -/
abbrev CentreHSIdx (d s J : ℕ) : Type :=
  Σ m : Fin (s + 1), Word d m.val × (Word d s × Fin (J + 1)) × (Word d s × Fin (J + 1))

/-- The coordinates of `Ψ_j(u, E, D)`. -/
noncomputable def centre_hs_psiF (P : DirectedProblem V d) (θ : ℝ) (J s j : ℕ) (u : WSt V)
    (E : List V) (D : List (V × MoveType V d)) (i : CentreHSIdx d s J) : ℝ :=
  if i.1.val + j = s then
    Real.sqrt (mass d i.1.val) * alphaE P E u i.2.1 *
      (Real.sqrt (lm P i.2.2.1.1) * centre_hs_g P θ D i.2.2.1.1 i.2.2.1.2) *
      (Real.sqrt (lm P i.2.2.2.1) * centre_hs_g P θ D i.2.2.2.1 i.2.2.2.2) / ((1 + θ) ^ J) ^ 2
  else 0

/-- The coordinates of `Λ_{j,u}` on its block. -/
noncomputable def centre_hs_lamU (P : DirectedProblem V d) (θ : ℝ) (J s : ℕ)
    (H : Word d s → Word d s → ℝ) (u : WSt V) (i : CentreHSIdx d s J) : ℝ :=
  match u with
  | .dead => 0
  | .dart pr cu => ((1 + θ) ^ J) ^ 2 * Real.sqrt (mass d i.1.val) *
      (Real.sqrt (lm P i.2.2.1.1) * mMul P θ J (pr, cu) i.2.1 i.2.2.1.1 i.2.2.1.2.val) *
      (Real.sqrt (lm P i.2.2.2.1) * mMul P θ J (pr, cu) i.2.1 i.2.2.2.1 i.2.2.2.2.val) *
      H i.2.2.1.1 i.2.2.2.1

/-- The coordinates of `Λ_{j,u}`. -/
noncomputable def centre_hs_lamF (P : DirectedProblem V d) (θ : ℝ) (J s : ℕ)
    (H : Word d s → Word d s → ℝ) (j : ℕ) (u : WSt V) (i : CentreHSIdx d s J) : ℝ :=
  if i.1.val + j = s then centre_hs_lamU P θ J s H u i else 0

/-- `Ψ_j(u, E, D)`. -/
noncomputable def centre_hs_Psi (P : DirectedProblem V d) (θ : ℝ) (J s j : ℕ) (u : WSt V)
    (E : List V) (D : List (V × MoveType V d)) : EuclideanSpace ℝ (CentreHSIdx d s J) :=
  WithLp.toLp 2 (centre_hs_psiF P θ J s j u E D)

/-- `Λ_{j,u}`. -/
noncomputable def centre_hs_Lam (P : DirectedProblem V d) (θ : ℝ) (J s : ℕ)
    (H : Word d s → Word d s → ℝ) (j : ℕ) (u : WSt V) : EuclideanSpace ℝ (CentreHSIdx d s J) :=
  WithLp.toLp 2 (centre_hs_lamF P θ J s H j u)

theorem centre_hs_inner {ι : Type*} [Fintype ι] (f g : ι → ℝ) :
    ⟪(WithLp.toLp 2 f : EuclideanSpace ℝ ι), WithLp.toLp 2 g⟫ = ∑ i, f i * g i := by
  rw [EuclideanSpace.inner_toLp_toLp]
  simp [dotProduct, mul_comm]

theorem centre_hs_sum_idx {s J : ℕ} (m : ℕ) (hm : m ≤ s) (φ : CentreHSIdx d s J → ℝ)
    (hφ : ∀ i : CentreHSIdx d s J, i.1.val ≠ m → φ i = 0) :
    ∑ i, φ i = ∑ x : Word d m, ∑ q : Word d s, ∑ a : Fin (J + 1), ∑ q' : Word d s,
      ∑ a' : Fin (J + 1), φ ⟨⟨m, Nat.lt_succ_of_le hm⟩, (x, (q, a), (q', a'))⟩ := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single (⟨m, Nat.lt_succ_of_le hm⟩ : Fin (s + 1))]
  · simp only [Fintype.sum_prod_type]
  · intro k _ hk
    exact Finset.sum_eq_zero fun r _ => hφ _ fun h => hk (Fin.ext h)
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `Σ_{a ≤ J} 1{n = a} f(a) = 1{n ≤ J} f(n)`. -/
theorem centre_hs_sum_fin_ite (J n : ℕ) (f : ℕ → ℝ) :
    ∑ a : Fin (J + 1), (if n = a.val then f a.val else 0) = if n ≤ J then f n else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨n, Nat.lt_succ_of_le h⟩ : Fin (J + 1))]
    · simp
    · intro a _ ha
      rw [if_neg]
      intro h'; exact ha (Fin.ext h'.symm)
    · simp
  · refine Finset.sum_eq_zero fun a _ => ?_
    rw [if_neg]
    intro h'; exact h (h' ▸ Nat.lt_succ_iff.1 a.isLt)

/-- `Σ_{q,a} μ(q) g_D(q,a) g_{D'}(q,a)/B² = gExact(D, D')`. -/
theorem centre_hs_gram_g (P : DirectedProblem V d) (θ : ℝ) (J s : ℕ)
    (D D' : List (V × MoveType V d)) :
    ∑ q : Word d s, ∑ a : Fin (J + 1),
        lm P q * centre_hs_g P θ D q a * centre_hs_g P θ D' q a / ((1 + θ) ^ J) ^ 2 =
      gExact P θ ((1 + θ) ^ J) J s D D' := by
  unfold gExact
  refine Finset.sum_congr rfl fun q _ => ?_
  have e : ∀ a : Fin (J + 1), lm P q * centre_hs_g P θ D q a * centre_hs_g P θ D' q a /
      ((1 + θ) ^ J) ^ 2 = if nCnt P q D = a.val then
        (if nCnt P q D = nCnt P q D' then lm P q * (1 + θ) ^ (2 * a.val) / ((1 + θ) ^ J) ^ 2
          else 0) else 0 := by
    intro a
    unfold centre_hs_g
    by_cases h1 : nCnt P q D = a.val
    · by_cases h2 : nCnt P q D' = a.val
      · rw [if_pos h1, if_pos h2, if_pos h1, if_pos (h1.trans h2.symm)]
        rw [two_mul, pow_add]; ring
      · rw [if_pos h1, if_neg h2, if_pos h1, if_neg (fun h => h2 (h.symm.trans h1))]
        ring
    · rw [if_neg h1, if_neg h1]; ring
  simp only [e]
  rw [centre_hs_sum_fin_ite J (nCnt P q D) (fun a => if nCnt P q D = nCnt P q D' then
    lm P q * (1 + θ) ^ (2 * a) / ((1 + θ) ^ J) ^ 2 else 0)]
  by_cases h1 : nCnt P q D = nCnt P q D' <;> by_cases h2 : nCnt P q D ≤ J <;>
    simp [h1, h2, mul_div_assoc]

/-- **The Gram factorization**: `⟨Ψ_j(u,E,D), Ψ_j(u,E',D')⟩ = Pr_x[x avoids E ∪ E'] ·
gExact(D, D')²`. -/
theorem centre_hs_gram (P : DirectedProblem V d) (θ : ℝ) (J s : ℕ) (j m : ℕ) (hm : m + j = s)
    (u : WSt V) (E E' : List V) (D D' : List (V × MoveType V d)) :
    ⟪centre_hs_Psi P θ J s j u E D, centre_hs_Psi P θ J s j u E' D'⟫ =
      (∑ x : Word d m, mass d m * alphaE P (E ++ E') u x) *
        gExact P θ ((1 + θ) ^ J) J s D D' ^ 2 := by
  unfold centre_hs_Psi
  rw [centre_hs_inner, centre_hs_sum_idx m (by omega) _ (fun i hi => by
    simp only [centre_hs_psiF]; rw [if_neg (by omega)]; ring)]
  rw [← centre_hs_gram_g P θ J s D D', Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [sq, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun q' _ => Finset.sum_congr rfl fun a' _ => ?_
  simp only [centre_hs_psiF, if_pos hm]
  have h1 := Real.mul_self_sqrt (centre_hs_mass_nonneg d m)
  have h2 := Real.mul_self_sqrt (centre_hs_lm_nonneg P q)
  have h3 := Real.mul_self_sqrt (centre_hs_lm_nonneg P q')
  rw [centre_hs_alphaE_append]
  calc _ = (Real.sqrt (mass d m) * Real.sqrt (mass d m)) * (alphaE P E u x * alphaE P E' u x) *
        ((Real.sqrt (lm P q) * Real.sqrt (lm P q)) * centre_hs_g P θ D q a *
          centre_hs_g P θ D' q a / ((1 + θ) ^ J) ^ 2) *
        ((Real.sqrt (lm P q') * Real.sqrt (lm P q')) * centre_hs_g P θ D q' a' *
          centre_hs_g P θ D' q' a' / ((1 + θ) ^ J) ^ 2) := by ring
    _ = _ := by rw [h1, h2, h3]; ring

/-! ### Clipped kernel columns of full words (length-polymorphic), and Lemma 4 -/

/-- `K₀(q, w)` for words of any lengths (same body as `K0`). -/
noncomputable def centre_hs_K0g (P : DirectedProblem V d) (θ : ℝ) (J : ℕ) {n n' : ℕ}
    (q : Word d n) (w : Word d n') : ℝ :=
  if (I14.typeSet P q ∩ I14.typeSet P w).card ≤ J then
    (if I14.endDart P q = I14.endDart P w then
      (1 + θ) ^ (I14.typeSet P q ∩ I14.typeSet P w).card else 0)
  else 0

open Classical in
/-- The clipped kernel column `y_w(q) = K₀(q, w)·live(w)` of a full word `w`. -/
noncomputable def centre_hs_Y (P : DirectedProblem V d) (θ : ℝ) (J : ℕ) {n s : ℕ}
    (w : Word d n) (q : Word d s) : ℝ :=
  centre_hs_K0g P θ J q w * (if P.live w then 1 else 0)

/-- `G(w) = Σ_{q,q'} μ(q) μ(q') H(q,q') y_w(q) y_w(q')` (the integrand of the potential). -/
noncomputable def centre_hs_G (P : DirectedProblem V d) (θ : ℝ) (J s : ℕ)
    (H : Word d s → Word d s → ℝ) (n : ℕ) (w : Word d n) : ℝ :=
  ∑ q : Word d s, ∑ q' : Word d s,
    lm P q * lm P q' * H q q' * (centre_hs_Y P θ J w q * centre_hs_Y P θ J w q')

theorem centre_hs_K0_eq (P : DirectedProblem V d) (θ : ℝ) (J : ℕ) {s : ℕ} (q w : Word d s) :
    K0 P θ J q w = centre_hs_K0g P θ J q w := rfl

/-- **Lemma 4 (node `kcol_split`), for a column word of any length `n = j + m`.** -/
theorem centre_hs_kcol (H_kcol_split : P_kcol_split) (P : DirectedProblem V d) (θ : ℝ)
    (hθ : 0 ≤ θ) (J : ℕ) {j m n : ℕ} (hn : n = j + m) (p : Word d j) (x : Word d m)
    (q : Word d n) (st : WalkState V) (hst : P.run p = some st) :
    centre_hs_Y P θ J (I14.joinW x p) q =
      ∑ a : Fin (J + 1), alphaE P (ersOf P p) (.dart st.pred st.cur) x *
        (if (I14.typeSet P q ∩ I14.typeSet P p).card = a.val then (1 + θ) ^ a.val else 0) *
        mMul P θ J (st.pred, st.cur) x q a.val := by
  subst hn
  have h := H_kcol_split P θ hθ J p x q st hst
  rw [Fin.sum_univ_eq_sum_range (fun a => alphaE P (ersOf P p) (.dart st.pred st.cur) x *
    (if (I14.typeSet P q ∩ I14.typeSet P p).card = a then (1 + θ) ^ a else 0) *
    mMul P θ J (st.pred, st.cur) x q a) (J + 1)]
  rw [← h]
  rfl

/-- **The potential of one record, as an integral over continuations** (before Lemma 4). -/
theorem centre_hs_core (P : DirectedProblem V d) (θ : ℝ) (hθ : 0 ≤ θ) (J s : ℕ)
    (H : Word d s → Word d s → ℝ) (j m : ℕ) (hm : m + j = s) (pr : Option V) (cu : V)
    (E : List V) (D : List (V × MoveType V d)) :
    ⟪centre_hs_Psi P θ J s j (.dart pr cu) E D, centre_hs_Lam P θ J s H j (.dart pr cu)⟫ =
      ∑ x : Word d m, mass d m * ∑ q : Word d s, ∑ q' : Word d s, lm P q * lm P q' * H q q' *
        ((∑ a : Fin (J + 1), alphaE P E (.dart pr cu) x * centre_hs_g P θ D q a *
            mMul P θ J (pr, cu) x q a.val) *
          (∑ a' : Fin (J + 1), alphaE P E (.dart pr cu) x * centre_hs_g P θ D q' a' *
            mMul P θ J (pr, cu) x q' a'.val)) := by
  unfold centre_hs_Psi centre_hs_Lam
  rw [centre_hs_inner, centre_hs_sum_idx m (by omega) _ (fun i hi => by
    simp only [centre_hs_psiF]; rw [if_neg (by omega)]; ring)]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp_rw [Finset.sum_mul_sum]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q' _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun a' _ => ?_
  simp only [centre_hs_psiF, centre_hs_lamF, centre_hs_lamU, if_pos hm]
  have h1 := Real.mul_self_sqrt (centre_hs_mass_nonneg d m)
  have h2 := Real.mul_self_sqrt (centre_hs_lm_nonneg P q)
  have h3 := Real.mul_self_sqrt (centre_hs_lm_nonneg P q')
  have hB : ((1 + θ) ^ J) ^ 2 ≠ 0 := by positivity
  rcases centre_hs_alphaE_01 P E (.dart pr cu) x with hα | hα <;> rw [hα]
  · simp
  · calc _ = (Real.sqrt (mass d m) * Real.sqrt (mass d m)) *
          (Real.sqrt (lm P q) * Real.sqrt (lm P q)) *
          (Real.sqrt (lm P q') * Real.sqrt (lm P q')) *
          ((centre_hs_g P θ D q a * mMul P θ J (pr, cu) x q a.val) *
            (centre_hs_g P θ D q' a' * mMul P θ J (pr, cu) x q' a'.val) * H q q') *
          (((1 + θ) ^ J) ^ 2 / ((1 + θ) ^ J) ^ 2) := by ring
      _ = _ := by rw [h1, h2, h3, div_self hB]; ring

/-- **The potential at a reachable record** (Lemma 4 applied): for a live prefix `p` with end dart
`u`, erased list `E(p)` and type set `D(p)`, `⟨Ψ_j, Λ_{j,u}⟩ = Σ_x mass(x) G(x ++ p)`. -/
theorem centre_hs_pot (H_kcol_split : P_kcol_split) (P : DirectedProblem V d) (θ : ℝ)
    (hθ : 0 ≤ θ) (J s : ℕ) (H : Word d s → Word d s → ℝ) {j : ℕ} (m : ℕ) (hm : m + j = s)
    (p : Word d j) (st : WalkState V) (hst : P.run p = some st) (D : List (V × MoveType V d))
    (hD : D.toFinset = I14.typeSet P p) :
    ⟪centre_hs_Psi P θ J s j (.dart st.pred st.cur) (ersOf P p) D,
        centre_hs_Lam P θ J s H j (.dart st.pred st.cur)⟫ =
      ∑ x : Word d m, mass d m * centre_hs_G P θ J s H (j + m) (I14.joinW x p) := by
  rw [centre_hs_core P θ hθ J s H j m hm]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold centre_hs_G
  congr 1
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun q' _ => ?_
  rw [centre_hs_kcol H_kcol_split P θ hθ J (by omega) p x q st hst,
    centre_hs_kcol H_kcol_split P θ hθ J (by omega) p x q' st hst]
  simp only [centre_hs_g, nCnt, hD]

theorem centre_hs_alphaE_zero (P : DirectedProblem V d) (E : List V) (u : WSt V)
    (x : Word d 0) : alphaE P E u x = 1 := by
  simp [alphaE, aRun]

theorem centre_hs_mMul_zero (P : DirectedProblem V d) (θ : ℝ) (J : ℕ) (pr : Option V) (cu : V)
    {s : ℕ} (x : Word d 0) (q : Word d s) (a : Fin (J + 1)) :
    mMul P θ J (pr, cu) x q a.val = if I14.endDart P q = some (pr, cu) then 1 else 0 := by
  have ha : a.val ≤ J := Nat.lt_succ_iff.1 a.isLt
  simp only [mMul, aRun, WSt.toDart, List.toFinset_nil, Finset.inter_empty, Finset.card_empty,
    add_zero, pow_zero]
  by_cases h : I14.endDart P q = some (pr, cu)
  · rw [if_pos ⟨ha, trivial, h.symm⟩, if_pos h]
  · rw [if_neg (fun h' => h h'.2.2.symm), if_neg h]

/-- **The potential at the last cut**: `⟨Ψ_s(c), Λ_{s,c.u}⟩ = ⟨y_c ⊗ y_c, H⟩` for every record. -/
theorem centre_hs_pot_top (P : DirectedProblem V d) (θ : ℝ) (hθ : 0 ≤ θ) (J s : ℕ)
    (H : Word d s → Word d s → ℝ) (c : HRec V d) :
    ⟪centre_hs_Psi P θ J s s c.u c.E c.D, centre_hs_Lam P θ J s H s c.u⟫ =
      ∑ q : Word d s, ∑ q' : Word d s, lm P q * lm P q' * H q q' *
        (yC P θ J c q * yC P θ J c q') := by
  rcases c with ⟨u, E, D, mc⟩
  cases u with
  | dead =>
    unfold centre_hs_Psi centre_hs_Lam
    rw [centre_hs_inner]
    simp [centre_hs_lamF, centre_hs_lamU, yC]
  | dart pr cu =>
    dsimp only
    rw [centre_hs_core P θ hθ J s H s 0 (by omega) pr cu E D, Fintype.sum_unique]
    have hm0 : mass d 0 = 1 := by simp [mass]
    rw [hm0, one_mul]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun q' _ => ?_
    have hy : ∀ q : Word d s, yC P θ J ⟨.dart pr cu, E, D, mc⟩ q =
        ∑ a : Fin (J + 1), alphaE P E (.dart pr cu) (default : Word d 0) *
          centre_hs_g P θ D q a * mMul P θ J (pr, cu) (default : Word d 0) q a.val := by
      intro q
      simp only [centre_hs_alphaE_zero, one_mul, centre_hs_mMul_zero, centre_hs_g]
      have e : ∀ a : Fin (J + 1), ((if nCnt P q D = a.val then (1 + θ) ^ a.val else 0) *
          if I14.endDart P q = some (pr, cu) then (1 : ℝ) else 0) =
          if nCnt P q D = a.val then
            (fun n => (1 + θ) ^ n * if I14.endDart P q = some (pr, cu) then (1 : ℝ) else 0) a.val
          else 0 := by
        intro a; split_ifs <;> simp
      simp only [e]
      rw [centre_hs_sum_fin_ite J (nCnt P q D)
        (fun n => (1 + θ) ^ n * if I14.endDart P q = some (pr, cu) then (1 : ℝ) else 0)]
      unfold yC
      dsimp only
      by_cases h1 : I14.endDart P q = some (pr, cu) <;> by_cases h2 : nCnt P q D ≤ J <;>
        simp [h1, h2]
    rw [hy q, hy q']

end CentreHS

section Sums

variable {d : ℕ}

/-- Joining with the empty prefix does not change a sum over words. -/
theorem centre_hs_sum_joinW_zero (p0 : Word d 0) : ∀ (m : ℕ) (F : (n : ℕ) → Word d n → ℝ),
    ∑ x : Word d m, F (0 + m) (I14.joinW x p0) = ∑ x : Word d m, F m x
  | 0, F => by
    rw [Fintype.sum_unique, Fintype.sum_unique]
    exact congrArg (F 0) (Subsingleton.elim _ _)
  | m + 1, F => by
    calc ∑ x : Word d (m + 1), F (0 + (m + 1)) (I14.joinW x p0)
        = ∑ ℓ : Letter d, ∑ w : Word d m, F (0 + m + 1) (Fin.cons ℓ (I14.joinW w p0)) := by
          rw [I14.sum_word_succ]; rfl
      _ = ∑ ℓ : Letter d, ∑ w : Word d m, F (m + 1) (Fin.cons ℓ w) := by
          refine Finset.sum_congr rfl fun ℓ _ => ?_
          exact centre_hs_sum_joinW_zero p0 m (fun n w => F (n + 1) (Fin.cons ℓ w))
      _ = ∑ x : Word d (m + 1), F (m + 1) x := (I14.sum_word_succ m _).symm

/-- **The first-letter recursion of continuations**: a continuation of length `m + 1` after `p`
is a first letter `ℓ` (applied right after `p`) and a continuation of length `m` after `ℓ :: p`. -/
theorem centre_hs_sum_first {j : ℕ} (p : Word d j) : ∀ (m : ℕ) (F : (n : ℕ) → Word d n → ℝ),
    ∑ x : Word d (m + 1), F (j + (m + 1)) (I14.joinW x p) =
      ∑ ℓ : Letter d, ∑ x' : Word d m, F (j + 1 + m) (I14.joinW x' (Fin.cons ℓ p))
  | 0, F => by
    rw [I14.sum_word_succ]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [Fintype.sum_unique, Fintype.sum_unique]
    rfl
  | m + 1, F => by
    calc ∑ x : Word d (m + 1 + 1), F (j + (m + 1 + 1)) (I14.joinW x p)
        = ∑ ℓ' : Letter d, ∑ w : Word d (m + 1),
            F (j + (m + 1) + 1) (Fin.cons ℓ' (I14.joinW w p)) := by
          rw [I14.sum_word_succ]; rfl
      _ = ∑ ℓ' : Letter d, ∑ ℓ : Letter d, ∑ x' : Word d m,
            F (j + 1 + m + 1) (Fin.cons ℓ' (I14.joinW x' (Fin.cons ℓ p))) := by
          refine Finset.sum_congr rfl fun ℓ' _ => ?_
          exact centre_hs_sum_first p m (fun n w => F (n + 1) (Fin.cons ℓ' w))
      _ = ∑ ℓ : Letter d, ∑ ℓ' : Letter d, ∑ x' : Word d m,
            F (j + 1 + m + 1) (Fin.cons ℓ' (I14.joinW x' (Fin.cons ℓ p))) := Finset.sum_comm
      _ = ∑ ℓ : Letter d, ∑ x' : Word d (m + 1),
            F (j + 1 + (m + 1)) (I14.joinW x' (Fin.cons ℓ p)) := by
          refine Finset.sum_congr rfl fun ℓ _ => ?_
          rw [I14.sum_word_succ]; rfl

end Sums

section Inv

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-! ### The reachability invariant and the first-letter recursion of the records -/

/-- The data of a record realized by a live prefix `p` (run state `st`): end dart, erased list
`E = E(p)` (`ersOf`), the remaining set `R = S \ E`, the type list with `toFinset = D(p)`, and every
departed vertex erased. -/
def centre_hs_InvD (P : DirectedProblem V d) {j : ℕ} (u : WSt V) (E : List V)
    (D : List (V × MoveType V d)) (p : Word d j) (st : WalkState V) : Prop :=
  P.run p = some st ∧ (aRun P (.dart none P.root) p).1 = u ∧ u = .dart st.pred st.cur ∧
    E = ersOf P p ∧ (∀ v, v ∈ st.R ↔ v ∈ P.S ∧ v ∉ E) ∧ D.toFinset = I14.typeSet P p ∧
    ∀ x ∈ D, x.1 ∈ E

/-- **The reachability invariant** `Inv j u E D`: some live prefix of length `j` realizes the
record. -/
def centre_hs_Inv (P : DirectedProblem V d) (j : ℕ) (u : WSt V) (E : List V)
    (D : List (V × MoveType V d)) : Prop :=
  ∃ (p : Word d j) (st : WalkState V), centre_hs_InvD P u E D p st

theorem centre_hs_inv_root (P : DirectedProblem V d) :
    centre_hs_Inv P 0 (rootRec P).u (rootRec P).E (rootRec P).D := by
  refine ⟨hroot d, ⟨P.S, P.root, none⟩, rfl, rfl, rfl, rfl, fun v => by simp [rootRec], ?_,
    fun x hx => by simp [rootRec] at hx⟩
  ext x
  simp [rootRec, I14.typeSet, DirectedProblem.pastType]

theorem centre_hs_mem_earlier (P : DirectedProblem V d) (st : WalkState V) (ℓ : Letter d)
    (v : V) : v ∈ P.earlier st ℓ.1 ℓ.2 ↔ v ∈ earlierL P st.pred st.cur ℓ := by
  rw [DirectedProblem.mem_earlier]
  simp [earlierL, List.mem_filterMap, List.mem_filter]

theorem centre_hs_aRun_cons (P : DirectedProblem V d) (u : WSt V) {j : ℕ} (p : Word d j)
    (ℓ : Letter d) :
    (aRun P u (Fin.cons ℓ p : Word d (j + 1))).1 = (cStep P wSpec 0 ((aRun P u p).1, 0, 0, 0) ℓ).1.1 ∧
    (aRun P u (Fin.cons ℓ p : Word d (j + 1))).2.1 =
      (aRun P u p).2.1 ++ (cStep P wSpec 0 ((aRun P u p).1, 0, 0, 0) ℓ).2.2.1 := by
  exact ⟨rfl, rfl⟩

/-- **One letter after a reachable record**: either the letter gives the `hExtend` candidate, which
is realized by `ℓ :: p`, or `ℓ :: p` is dead. -/
theorem centre_hs_step (P : DirectedProblem V d) {j : ℕ} {u : WSt V} {E : List V}
    {D : List (V × MoveType V d)} {p : Word d j} {st : WalkState V}
    (hI : centre_hs_InvD P u E D p st) (ℓ : Letter d) :
    (((cStep P wSpec 0 (u, 0, 0, 0) ℓ).2.2.2 ≠ 0 ∧
        hit (cStep P wSpec 0 (u, 0, 0, 0) ℓ).2.1 E = false) →
      ∃ st', centre_hs_InvD P (cStep P wSpec 0 (u, 0, 0, 0) ℓ).1.1
        (E ++ (cStep P wSpec 0 (u, 0, 0, 0) ℓ).2.2.1) (D ++ hType u ℓ)
        (Fin.cons ℓ p : Word d (j + 1)) st') ∧
    (¬ ((cStep P wSpec 0 (u, 0, 0, 0) ℓ).2.2.2 ≠ 0 ∧
        hit (cStep P wSpec 0 (u, 0, 0, 0) ℓ).2.1 E = false) →
      P.run (Fin.cons ℓ p : Word d (j + 1)) = none) := by
  obtain ⟨hrun, haR, rfl, rfl, hR, hD, hDE⟩ := hI
  have hrunc : P.run (Fin.cons ℓ p : Word d (j + 1)) = P.step st ℓ := by
    have h := P.run_ext p ℓ
    rw [hrun] at h
    exact h
  have hcur : st.cur ∈ st.R := (P.run_inv p st hrun).cur_mem
  have hcurE : st.cur ∉ ersOf P p := fun h => ((hR st.cur).1 hcur).2 h
  cases hsl : P.slots st.cur st.pred (ℓ.1 ℓ.2) with
  | none =>
    have h0 : (cStep P wSpec 0 (.dart st.pred st.cur, 0, 0, 0) ℓ).2.2.2 = 0 := by
      simp [cStep, hsl]
    refine ⟨fun h => absurd h0 h.1, fun _ => ?_⟩
    rw [hrunc]
    simp [DirectedProblem.step, hsl]
  | some y =>
    by_cases hyS : y ∈ P.S
    · have e1 : (cStep P wSpec 0 (.dart st.pred st.cur, 0, 0, 0) ℓ).1.1 = .dart (some st.cur) y := by
        simp [cStep, hsl, hyS]
      have e2 : (cStep P wSpec 0 (.dart st.pred st.cur, 0, 0, 0) ℓ).2.1 = some y := by
        simp [cStep, hsl, hyS]
      have e3 : (cStep P wSpec 0 (.dart st.pred st.cur, 0, 0, 0) ℓ).2.2.1 =
          st.cur :: earlierL P st.pred st.cur ℓ := by
        simp [cStep, hsl, hyS]
      have e4 : (cStep P wSpec 0 (.dart st.pred st.cur, 0, 0, 0) ℓ).2.2.2 = 1 := by
        simp [cStep, hsl, hyS, wSpec, trkStep]
      rw [e1, e2, e3, e4]
      by_cases hyE : y ∈ ersOf P p
      · have hh : hit (some y) (ersOf P p) = true := by simp [hit, hyE]
        refine ⟨fun h => by rw [hh] at h; exact absurd h.2 (by simp), fun _ => ?_⟩
        rw [hrunc]
        have hyR : y ∉ st.R := fun h => ((hR y).1 h).2 hyE
        simp [DirectedProblem.step, hsl, hyR]
      · have hyR : y ∈ st.R := (hR y).2 ⟨hyS, hyE⟩
        have hh : hit (some y) (ersOf P p) = false := by simp [hit, hyE]
        refine ⟨fun _ => ⟨⟨(st.R.erase st.cur) \ P.earlier st ℓ.1 ℓ.2, y, some st.cur⟩, ?_⟩,
          fun h => absurd ⟨one_ne_zero, hh⟩ h⟩
        have hA := centre_hs_aRun_cons P (.dart none P.root) p ℓ
        rw [haR, e1] at hA
        refine ⟨?_, hA.1, rfl, ?_, ?_, ?_, ?_⟩
        · rw [hrunc]
          simp [DirectedProblem.step, hsl, hyR]
        · unfold ersOf
          rw [hA.2, e3]
        · intro v
          simp only [Finset.mem_sdiff, Finset.mem_erase, List.mem_append, List.mem_cons,
            centre_hs_mem_earlier, hR v]
          tauto
        · ext x
          have hts : x ∈ I14.typeSet P (Fin.cons ℓ p : Word d (j + 1)) ↔
              (if st.cur = x.1 then some (st.pred, ℓ) else P.pastType p x.1) = some x.2 := by
            simp only [I14.typeSet, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [DirectedProblem.pastType_succ_of_run P _ (by rw [Fin.tail_cons]; exact hrun)]
            simp only [Fin.tail_cons, Fin.cons_zero]
          have hp : x ∈ D ↔ P.pastType p x.1 = some x.2 := by
            rw [← List.mem_toFinset, hD]
            simp [I14.typeSet]
          rw [hts]
          simp only [hType, List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
            insert_empty_eq, Finset.mem_union, List.mem_toFinset, Finset.mem_singleton]
          by_cases hx : st.cur = x.1
          · rw [if_pos hx]
            have hxD : x ∉ D := fun h => hcurE (hx ▸ hDE x h)
            constructor
            · rintro (h | h)
              · exact absurd h hxD
              · rw [h]
            · intro h
              right
              rcases x with ⟨x1, x2⟩
              simp only [Option.some.injEq] at h
              simp only at hx
              rw [hx, h]
          · rw [if_neg hx, ← hp]
            constructor
            · rintro (h | h)
              · exact h
              · exact absurd (by rw [h]) hx
            · exact Or.inl
        · intro x hx
          simp only [List.mem_append, List.mem_cons]
          simp only [hType, List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | hx
          · exact Or.inl (hDE x hx)
          · rw [hx]; exact Or.inr (Or.inl rfl)
    · have h0 : (cStep P wSpec 0 (.dart st.pred st.cur, 0, 0, 0) ℓ).2.2.2 = 0 := by
        simp [cStep, hsl, hyS]
      refine ⟨fun h => absurd h0 h.1, fun _ => ?_⟩
      rw [hrunc]
      have hyR : y ∉ st.R := fun h => hyS ((hR y).1 h).1
      simp [DirectedProblem.step, hsl, hyR]

/-- The invariant is preserved by `hExtend` (hypothesis `_hIS` of `hrun_error`). -/
theorem centre_hs_inv_ext (P : DirectedProblem V d) {j : ℕ} (c : HRec V d)
    (hc : centre_hs_Inv P j c.u c.E c.D) :
    ∀ x ∈ hExtend P c, centre_hs_Inv P (j + 1) x.2.u x.2.E x.2.D := by
  obtain ⟨p, st, hI⟩ := hc
  intro x hx
  unfold hExtend at hx
  rw [List.mem_flatMap] at hx
  obtain ⟨ℓ, _, hx⟩ := hx
  dsimp only at hx
  split_ifs at hx with h1 h2
  · simp at hx
  · simp at hx
  · rw [List.mem_singleton] at hx
    subst hx
    obtain ⟨st', hI'⟩ := (centre_hs_step P hI ℓ).1 ⟨h1, by simpa using h2⟩
    exact ⟨Fin.cons ℓ p, st', hI'⟩

theorem centre_hs_list_sum_flatMap {α β : Type*} (l : List α) (g : α → List β) (f : β → ℝ) :
    ((l.flatMap g).map f).sum = (l.map fun a => ((g a).map f).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

theorem centre_hs_G_dead (P : DirectedProblem V d) (θ : ℝ) (J s : ℕ)
    (H : Word d s → Word d s → ℝ) {n : ℕ} (w : Word d n) (hw : ¬ P.live w) :
    centre_hs_G P θ J s H n w = 0 := by
  unfold centre_hs_G centre_hs_Y
  simp [hw]

/-- **The consistency identity** (hypothesis `_hcons` of `hrun_error`): Lemma 4 at `p` and at
every `ℓ :: p`, the first-letter recursion of the continuation, dead and hitting letters giving
`0`. -/
theorem centre_hs_cons (H_kcol_split : P_kcol_split) (P : DirectedProblem V d) (θ : ℝ)
    (hθ : 0 ≤ θ) (J s : ℕ) (H : Word d s → Word d s → ℝ) (j : ℕ) (hj : j < s) (c : HRec V d)
    (hc : centre_hs_Inv P j c.u c.E c.D) :
    ⟪centre_hs_Psi P θ J s j c.u c.E c.D, centre_hs_Lam P θ J s H j c.u⟫ =
      ((hExtend P c).map fun x =>
        ⟪centre_hs_Psi P θ J s (j + 1) x.2.u x.2.E x.2.D, centre_hs_Lam P θ J s H (j + 1) x.2.u⟫).sum /
        (nL d : ℝ) := by
  obtain ⟨p, st, hI⟩ := hc
  obtain ⟨hrun, _, hu, hE, _, hD, _⟩ := hI
  set m := s - (j + 1) with hm
  have hL : ⟪centre_hs_Psi P θ J s j c.u c.E c.D, centre_hs_Lam P θ J s H j c.u⟫ =
      ∑ x : Word d (m + 1), mass d (m + 1) * centre_hs_G P θ J s H (j + (m + 1)) (I14.joinW x p) := by
    rw [hu, hE]
    exact centre_hs_pot H_kcol_split P θ hθ J s H (m + 1) (by omega) p st hrun c.D hD
  -- the value of each letter
  set T : Letter d → ℝ := fun ℓ => ∑ x' : Word d m, mass d m *
    centre_hs_G P θ J s H (j + 1 + m) (I14.joinW x' (Fin.cons ℓ p)) with hT
  have hRℓ : ∀ ℓ : Letter d,
      (((let st := cStep P wSpec 0 (c.u, 0, 0, 0) ℓ
        if st.2.2.2 = 0 then [] else if hit st.2.1 c.E = true then [] else
          [(st.1.1, (⟨st.1.1, c.E ++ st.2.2.1, c.D ++ hType c.u ℓ, c.m / nL d⟩ : HRec V d))]).map
        fun x : WSt V × HRec V d =>
          ⟪centre_hs_Psi P θ J s (j + 1) x.2.u x.2.E x.2.D,
            centre_hs_Lam P θ J s H (j + 1) x.2.u⟫).sum) = T ℓ := by
    intro ℓ
    have hdead : P.run (Fin.cons ℓ p : Word d (j + 1)) = none → T ℓ = 0 := by
      intro hn
      refine Finset.sum_eq_zero fun x' _ => ?_
      rw [centre_hs_G_dead P θ J s H _ (fun hl => by
        have := I14.live_of_live_joinW P x' _ hl
        unfold DirectedProblem.live at this
        rw [hn] at this
        exact absurd this (by simp)), mul_zero]
    have hS := centre_hs_step P ⟨hrun, ‹_›, hu, hE, ‹_›, hD, ‹_›⟩ ℓ
    dsimp only
    split_ifs with h1 h2
    · rw [hdead (hS.2 fun h => h.1 h1)]
      simp
    · rw [hdead (hS.2 fun h => by rw [h2] at h; exact absurd h.2 (by simp))]
      simp
    · obtain ⟨st', hI'⟩ := hS.1 ⟨h1, by simpa using h2⟩
      obtain ⟨hrun', _, hu', hE', _, hD', _⟩ := hI'
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [hu', hE']
      exact centre_hs_pot H_kcol_split P θ hθ J s H m (by omega) _ st' hrun' _ hD'
  have hRsum : ((hExtend P c).map fun x =>
      ⟪centre_hs_Psi P θ J s (j + 1) x.2.u x.2.E x.2.D,
        centre_hs_Lam P θ J s H (j + 1) x.2.u⟫).sum = ∑ ℓ : Letter d, T ℓ := by
    unfold hExtend
    rw [centre_hs_list_sum_flatMap, ← centre_hs_sum_lettersQ d T]
    congr 1
    exact List.map_congr_left fun ℓ _ => hRℓ ℓ
  rw [hL, hRsum, ← Finset.mul_sum,
    centre_hs_sum_first p m (fun n w => centre_hs_G P θ J s H n w), centre_hs_mass_succ,
    Finset.sum_div]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [hT]
  dsimp only
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun x' _ => ?_
  ring

end Inv

section Bounds

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-! ### Norm bounds, the Gram error, the two ends of the telescope -/

theorem centre_hs_gExact_bounds (hd : 1 ≤ d) (P : DirectedProblem V d) (θ : ℝ) (hθ : 0 ≤ θ)
    (J s : ℕ) (D D' : List (V × MoveType V d)) :
    0 ≤ gExact P θ ((1 + θ) ^ J) J s D D' ∧ gExact P θ ((1 + θ) ^ J) J s D D' ≤ 1 := by
  unfold gExact
  refine ⟨Finset.sum_nonneg fun q _ =>
    mul_nonneg (centre_hs_lm_nonneg P q) (by split_ifs <;> positivity), ?_⟩
  refine (Finset.sum_le_sum fun q _ =>
    mul_le_of_le_one_right (centre_hs_lm_nonneg P q) ?_).trans (centre_hs_sum_lm_le hd P s)
  split_ifs with h
  · rw [div_le_one (by positivity), ← pow_mul, mul_comm J 2]
    exact pow_le_pow_right₀ (by linarith) (by omega)
  · exact zero_le_one

theorem centre_hs_hsSq_nonneg (P : DirectedProblem V d) {s : ℕ} (H : Word d s → Word d s → ℝ) :
    0 ≤ hsSq (lm P) H :=
  Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ =>
    mul_nonneg (mul_nonneg (centre_hs_lm_nonneg P p) (centre_hs_lm_nonneg P q)) (sq_nonneg _)

/-- `‖Ψ_j(u,E,D)‖ ≤ 1` (`β = 1`). -/
theorem centre_hs_psi_norm (hd : 1 ≤ d) (P : DirectedProblem V d) (θ : ℝ) (hθ : 0 ≤ θ)
    (J s j : ℕ) (hj : j ≤ s) (u : WSt V) (E : List V) (D : List (V × MoveType V d)) :
    ‖centre_hs_Psi P θ J s j u E D‖ ≤ 1 := by
  have h := centre_hs_gram P θ J s j (s - j) (by omega) u E E D D
  rw [real_inner_self_eq_norm_sq] at h
  have hA := centre_hs_avoid_bounds hd P (E ++ E) u (s - j)
  have hg := centre_hs_gExact_bounds hd P θ hθ J s D D
  have h2 : ‖centre_hs_Psi P θ J s j u E D‖ ^ 2 ≤ 1 := by
    rw [h]
    calc _ ≤ 1 * 1 := mul_le_mul hA.2 (pow_le_one₀ hg.1 hg.2) (sq_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have := (sq_le_one_iff_abs_le_one _).1 h2
  rwa [abs_of_nonneg (norm_nonneg _)] at this

theorem centre_hs_sum_bound (hd : 1 ≤ d) (P : DirectedProblem V d) {s J : ℕ}
    (H : Word d s → Word d s → ℝ) (m : ℕ) (c : ℝ) :
    ∑ _x : Word d m, ∑ q : Word d s, ∑ _a : Fin (J + 1), ∑ q' : Word d s, ∑ _a' : Fin (J + 1),
        (c * mass d m) * (lm P q * lm P q' * H q q' ^ 2) =
      ((J : ℝ) + 1) ^ 2 * c * hsSq (lm P) H := by
  have hc1 : ∀ q q' : Word d s, ∑ _a' : Fin (J + 1), (c * mass d m) * (lm P q * lm P q' * H q q' ^ 2) =
      ((J : ℝ) + 1) * ((c * mass d m) * (lm P q * lm P q' * H q q' ^ 2)) := fun q q' => by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  simp only [hc1]
  have hc2 : ∀ q : Word d s, ∑ _a : Fin (J + 1), ∑ q' : Word d s,
      ((J : ℝ) + 1) * ((c * mass d m) * (lm P q * lm P q' * H q q' ^ 2)) =
      ((J : ℝ) + 1) * ∑ q' : Word d s,
        ((J : ℝ) + 1) * ((c * mass d m) * (lm P q * lm P q' * H q q' ^ 2)) := fun q => by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  simp only [hc2]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcm := I4.card_word_mass hd m
  unfold hsSq
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun q' _ => ?_
  linear_combination (((J : ℝ) + 1) ^ 2 * c * (lm P q * lm P q' * H q q' ^ 2)) * hcm

/-- `‖Λ_{j,u}‖ ≤ (J+1)B⁴‖H‖_HS` (`γ`; `0 ≤ m_a ≤ B`). -/
theorem centre_hs_lam_norm (hd : 1 ≤ d) (P : DirectedProblem V d) (θ : ℝ) (hθ : 0 ≤ θ)
    (J s : ℕ) (H : Word d s → Word d s → ℝ) (j : ℕ) (hj : j ≤ s) (u : WSt V) :
    ‖centre_hs_Lam P θ J s H j u‖ ≤
      ((J : ℝ) + 1) * ((1 + θ) ^ J) ^ 4 * Real.sqrt (hsSq (lm P) H) := by
  have hHS := centre_hs_hsSq_nonneg P H
  have hK : 0 ≤ ((J : ℝ) + 1) * ((1 + θ) ^ J) ^ 4 := by positivity
  have h2 : ‖centre_hs_Lam P θ J s H j u‖ ^ 2 ≤
      (((J : ℝ) + 1) * ((1 + θ) ^ J) ^ 4) ^ 2 * hsSq (lm P) H := by
    rw [← real_inner_self_eq_norm_sq]
    unfold centre_hs_Lam
    rw [centre_hs_inner]
    cases u with
    | dead =>
      simp only [centre_hs_lamF, centre_hs_lamU, ite_self, mul_zero, Finset.sum_const_zero]
      positivity
    | dart pr cu =>
      rw [centre_hs_sum_idx (s - j) (by omega) _ (fun i hi => by
        simp only [centre_hs_lamF]; rw [if_neg (by omega)]; ring)]
      have hB0 : 0 ≤ (1 + θ) ^ J := by positivity
      calc _ ≤ ∑ x : Word d (s - j), ∑ q : Word d s, ∑ a : Fin (J + 1), ∑ q' : Word d s,
            ∑ a' : Fin (J + 1), ((((1 + θ) ^ J) ^ 8) * mass d (s - j)) *
              (lm P q * lm P q' * H q q' ^ 2) := by
            refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun q _ =>
              Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun q' _ =>
                Finset.sum_le_sum fun a' _ => ?_
            simp only [centre_hs_lamF, centre_hs_lamU, if_pos (show s - j + j = s by omega)]
            have h1 := Real.mul_self_sqrt (centre_hs_mass_nonneg d (s - j))
            have hq := Real.mul_self_sqrt (centre_hs_lm_nonneg P q)
            have hq' := Real.mul_self_sqrt (centre_hs_lm_nonneg P q')
            have m0 := centre_hs_mMul_nonneg P θ hθ J (pr, cu) x q a.val
            have m1 := centre_hs_mMul_le P θ hθ J (pr, cu) x q a.val
            have m0' := centre_hs_mMul_nonneg P θ hθ J (pr, cu) x q' a'.val
            have m1' := centre_hs_mMul_le P θ hθ J (pr, cu) x q' a'.val
            have hX : 0 ≤ ((1 + θ) ^ J) ^ 4 * mass d (s - j) * lm P q * lm P q' * H q q' ^ 2 :=
              mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
                (centre_hs_mass_nonneg d (s - j))) (centre_hs_lm_nonneg P q))
                (centre_hs_lm_nonneg P q')) (sq_nonneg _)
            calc _ = ((1 + θ) ^ J) ^ 4 * (Real.sqrt (mass d (s - j)) * Real.sqrt (mass d (s - j))) *
                  (Real.sqrt (lm P q) * Real.sqrt (lm P q)) *
                  (Real.sqrt (lm P q') * Real.sqrt (lm P q')) * H q q' ^ 2 *
                  ((mMul P θ J (pr, cu) x q a.val * mMul P θ J (pr, cu) x q a.val) *
                    (mMul P θ J (pr, cu) x q' a'.val * mMul P θ J (pr, cu) x q' a'.val)) := by ring
              _ = (((1 + θ) ^ J) ^ 4 * mass d (s - j) * lm P q * lm P q' * H q q' ^ 2) *
                  ((mMul P θ J (pr, cu) x q a.val * mMul P θ J (pr, cu) x q a.val) *
                    (mMul P θ J (pr, cu) x q' a'.val * mMul P θ J (pr, cu) x q' a'.val)) := by
                  rw [h1, hq, hq']
              _ ≤ (((1 + θ) ^ J) ^ 4 * mass d (s - j) * lm P q * lm P q' * H q q' ^ 2) *
                  (((1 + θ) ^ J * (1 + θ) ^ J) * ((1 + θ) ^ J * (1 + θ) ^ J)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul (mul_self_le_mul_self m0 m1)
                    (mul_self_le_mul_self m0' m1') (mul_self_nonneg _)
                    (mul_self_nonneg _)) hX
              _ = _ := by ring
        _ = ((J : ℝ) + 1) ^ 2 * ((1 + θ) ^ J) ^ 8 * hsSq (lm P) H :=
            centre_hs_sum_bound hd P H (s - j) (((1 + θ) ^ J) ^ 8)
        _ = _ := by ring
  have hR : (((J : ℝ) + 1) * ((1 + θ) ^ J) ^ 4 * Real.sqrt (hsSq (lm P) H)) ^ 2 =
      (((J : ℝ) + 1) * ((1 + θ) ^ J) ^ 4) ^ 2 * hsSq (lm P) H := by
    rw [mul_pow, Real.sq_sqrt hHS]
  rw [← hR] at h2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2

/-- The centre Gram computed by the procedure is within `3ζ_A` of `⟨Ψ, Ψ'⟩`. -/
theorem centre_hs_gram_err (H_avoid_eq : P_avoid_eq) (hd : 1 ≤ d) (P : DirectedProblem V d)
    (θ : ℚ) (hθ : 0 < θ) (J MA s : ℕ) (ζA : ℝ) (hζA0 : 0 ≤ ζA) (hζA1 : ζA ≤ 1)
    (hA : ∀ D D' : List (V × MoveType V d),
      |(ghat P θ ((1 + θ) ^ J) J s MA D D' : ℝ) - gExact P θ ((1 + θ) ^ J) J s D D'| ≤ ζA)
    (j m : ℕ) (hm : m + j = s) (c c' : HRec V d) :
    |(hGram P θ ((1 + θ) ^ J) J s MA m c.u c c' : ℝ) -
        ⟪centre_hs_Psi P θ J s j c.u c.E c.D, centre_hs_Psi P θ J s j c.u c'.E c'.D⟫| ≤
      3 * ζA := by
  have hθr : (0 : ℝ) ≤ θ := by exact_mod_cast hθ.le
  rw [centre_hs_gram P θ J s j m hm c.u c.E c'.E c.D c'.D]
  have hG : (hGram P θ ((1 + θ) ^ J) J s MA m c.u c c' : ℝ) =
      (avoid (wInst P) (c.E ++ c'.E) (c.u, 0, 0, 0) m : ℝ) *
        (ghat P θ ((1 + θ) ^ J) J s MA c.D c'.D : ℝ) ^ 2 := by
    unfold hGram; push_cast; ring
  rw [hG, H_avoid_eq hd P (c.E ++ c'.E) c.u m]
  set A := ∑ x : Word d m, mass d m * alphaE P (c.E ++ c'.E) c.u x
  set gh := (ghat P θ ((1 + θ) ^ J) J s MA c.D c'.D : ℝ)
  set gE := gExact P θ ((1 + θ) ^ J) J s c.D c'.D
  have hAb := centre_hs_avoid_bounds hd P (c.E ++ c'.E) c.u m
  have hg := centre_hs_gExact_bounds hd P θ hθr J s c.D c'.D
  have h1 : |gh - gE| ≤ ζA := hA c.D c'.D
  have h2 : |gh + gE| ≤ 3 := by
    calc |gh + gE| = |(gh - gE) + 2 * gE| := by ring_nf
      _ ≤ |gh - gE| + |2 * gE| := abs_add_le _ _
      _ ≤ 1 + 2 := by
          gcongr
          · exact h1.trans hζA1
          · rw [abs_of_nonneg (by linarith [hg.1])]; linarith [hg.2]
      _ = 3 := by norm_num
  calc |A * gh ^ 2 - A * gE ^ 2| = |A| * (|gh - gE| * |gh + gE|) := by
        rw [show A * gh ^ 2 - A * gE ^ 2 = A * ((gh - gE) * (gh + gE)) by ring, abs_mul, abs_mul]
    _ ≤ 1 * (ζA * 3) := by
        rw [abs_of_nonneg hAb.1]
        exact mul_le_mul hAb.2 (mul_le_mul h1 h2 (abs_nonneg _) hζA0)
          (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one
    _ = 3 * ζA := by ring

/-- Exchanging a list sum (over centres) with a double word sum. -/
theorem centre_hs_list_swap {α : Type*} {s : ℕ} (L : List α) (w : α → ℝ)
    (f : α → Word d s → Word d s → ℝ) (k : Word d s → Word d s → ℝ) :
    (L.map fun a => w a * ∑ q : Word d s, ∑ q' : Word d s, k q q' * f a q q').sum =
      ∑ q : Word d s, ∑ q' : Word d s, k q q' * (L.map fun a => w a * f a q q').sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons, List.sum_cons, ih]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q' _ => ?_
    rw [List.map_cons, List.sum_cons]
    ring

end Bounds

section Main

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-- **The potential at cut `0`**: `⟨Ψ_0(root), Λ_0⟩ = ⟨C₀, H⟩_{μ⊗μ}`, `C₀ = E_raw[y_W ⊗ y_W]`. -/
theorem centre_hs_pot_root (H_kcol_split : P_kcol_split) (P : DirectedProblem V d) (θ : ℝ)
    (hθ : 0 ≤ θ) (J s : ℕ) (H : Word d s → Word d s → ℝ) :
    ⟪centre_hs_Psi P θ J s 0 (rootRec P).u (rootRec P).E (rootRec P).D,
        centre_hs_Lam P θ J s H 0 (rootRec P).u⟫ =
      ∑ q : Word d s, ∑ q' : Word d s, lm P q * lm P q' * H q q' *
        ∑ W : Word d s, lm P W * K0 P θ J q W * K0 P θ J q' W := by
  have hD0 : ([] : List (V × MoveType V d)).toFinset = I14.typeSet P (hroot d) := by
    ext x; simp [I14.typeSet, DirectedProblem.pastType]
  have h := centre_hs_pot H_kcol_split P θ hθ J s H (j := 0) s (by omega) (hroot d)
    ⟨P.S, P.root, none⟩ rfl [] hD0
  refine h.trans ?_
  rw [centre_hs_sum_joinW_zero (hroot d) s (fun n w => mass d s * centre_hs_G P θ J s H n w)]
  unfold centre_hs_G
  calc ∑ x : Word d s, mass d s * ∑ q : Word d s, ∑ q' : Word d s, lm P q * lm P q' * H q q' *
        (centre_hs_Y P θ J x q * centre_hs_Y P θ J x q')
      = ∑ x : Word d s, ∑ q : Word d s, ∑ q' : Word d s, mass d s * (lm P q * lm P q' * H q q' *
        (centre_hs_Y P θ J x q * centre_hs_Y P θ J x q')) := by simp only [Finset.mul_sum]
    _ = ∑ q : Word d s, ∑ q' : Word d s, ∑ x : Word d s, mass d s * (lm P q * lm P q' * H q q' *
        (centre_hs_Y P θ J x q * centre_hs_Y P θ J x q')) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun q _ => Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun q' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun W _ => ?_
        unfold centre_hs_Y
        rw [← centre_hs_K0_eq, ← centre_hs_K0_eq]
        by_cases hW : P.live W
        · have e : lm P W = mass d s := by unfold lm; rw [if_pos hW]
          rw [e, if_pos hW]
          ring
        · have e : lm P W = 0 := by unfold lm; rw [if_neg hW]
          rw [e, if_neg hW]
          ring

/-- **Node CN-B2 (contact.md Theorem 5, centre herding replaces (I16))**, from the nodes
`hrun_error` (CN-H2), `kcol_split` (CN-B1) and `avoid_eq` (CN-B0).  Source: "Suppose the Gram
entries are computed with Engine-A error `ζ_A` on `⟨g,g'⟩/B²`. Then the final lists `(W_i, c_i)`
at cut `s` satisfy `‖Ĉ − C₀‖_HS ≤ s(J₀+1)B⁴(1/√M_c + √(24ζ_A))`, where
`Ĉ = Σ_i c_i y_{W_i} ⊗ y_{W_i}`; `C₀ = E_raw[y_W ⊗ y_W] = K₀ ∘ K₀`" — with `√(48ζ_A)` for the
main line's `herd` (CN-H1's constant `16`).  Proof: Theorem 2 (`hrun_error`) in the feature space
`EuclideanSpace ℝ (CentreHSIdx d s J)` with `Ψ_j(u,E,D) = Φ^{⊗2}/B²` (`centre_hs_Psi`),
`Λ_{j,u}` (`centre_hs_Lam`, built from `m_a` and `H = Ĉ − C₀`), `β = 1`,
`γ = (J+1)B⁴‖H‖_HS`, `ζ = 3ζ_A`; then `‖H‖²_HS ≤ s γ (1/√M_c + √(48ζ_A))`. -/
theorem centre_hs (H_hrun_error : P_hrun_error) (H_kcol_split : P_kcol_split)
    (H_avoid_eq : P_avoid_eq) : P_centre_hs := by
  intro V _ _ d hd P θ hθ J MA Mc s hMc ζA hζA0 hζA1 hA
  have hθr : (0 : ℝ) ≤ (θ : ℝ) := by exact_mod_cast hθ.le
  obtain ⟨H, hH⟩ : ∃ H : Word d s → Word d s → ℝ, H = fun q q' =>
      ((centres P θ ((1 + θ) ^ J) J MA Mc s).map fun c =>
          (c.m : ℝ) * yC P θ J c q * yC P θ J c q').sum -
        ∑ W : Word d s, lm P W * K0 P θ J q W * K0 P θ J q' W := ⟨_, rfl⟩
  rw [← hH]
  have hHS := centre_hs_hsSq_nonneg P H
  set γ : ℝ := ((J : ℝ) + 1) * ((1 + (θ : ℝ)) ^ J) ^ 4 * Real.sqrt (hsSq (lm P) H) with hγ
  have hγ0 : 0 ≤ γ := by positivity
  have key := H_hrun_error hd P θ ((1 + θ) ^ J) J s MA Mc hMc (centre_hs_Inv P)
    (fun j u E D => centre_hs_Psi P θ J s j u E D) (fun j u => centre_hs_Lam P θ J s H j u)
    1 γ (3 * ζA) zero_le_one hγ0 (by positivity) (centre_hs_inv_root P)
    (fun j _ c hc => centre_hs_inv_ext P c hc)
    (fun j hj u E D _ => centre_hs_psi_norm hd P θ hθr J s j hj u E D)
    (fun j hj u => centre_hs_lam_norm hd P θ hθr J s H j hj u)
    (fun j hj c hc => centre_hs_cons H_kcol_split P θ hθr J s H j hj c hc)
    (fun j hj c c' _ _ hcu => by
      rw [← hcu]
      exact centre_hs_gram_err H_avoid_eq hd P θ hθ J MA s ζA hζA0 hζA1 hA (j + 1)
        (s - (j + 1)) (by omega) c c')
  -- the two ends of the telescope
  have htop : ((centres P θ ((1 + θ) ^ J) J MA Mc s).map fun c =>
      (c.m : ℝ) * ⟪centre_hs_Psi P θ J s s c.u c.E c.D, centre_hs_Lam P θ J s H s c.u⟫).sum =
      ∑ q : Word d s, ∑ q' : Word d s, lm P q * lm P q' * H q q' *
        ((centres P θ ((1 + θ) ^ J) J MA Mc s).map fun c =>
          (c.m : ℝ) * yC P θ J c q * yC P θ J c q').sum := by
    have e : ∀ c ∈ centres P θ ((1 + θ) ^ J) J MA Mc s,
        (c.m : ℝ) * ⟪centre_hs_Psi P θ J s s c.u c.E c.D, centre_hs_Lam P θ J s H s c.u⟫ =
        (c.m : ℝ) * ∑ q : Word d s, ∑ q' : Word d s, lm P q * lm P q' * H q q' *
          (yC P θ J c q * yC P θ J c q') := fun c _ => by
      rw [centre_hs_pot_top P θ hθr J s H c]
    rw [List.map_congr_left e, centre_hs_list_swap]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun q' _ => ?_
    congr 2
    exact List.map_congr_left fun c _ => (mul_assoc _ _ _).symm
  have hroot := centre_hs_pot_root H_kcol_split P θ hθr J s H
  have hdiff : ((centres P θ ((1 + θ) ^ J) J MA Mc s).map fun c =>
      (c.m : ℝ) * ⟪centre_hs_Psi P θ J s s c.u c.E c.D, centre_hs_Lam P θ J s H s c.u⟫).sum -
      ⟪centre_hs_Psi P θ J s 0 (rootRec P).u (rootRec P).E (rootRec P).D,
        centre_hs_Lam P θ J s H 0 (rootRec P).u⟫ = hsSq (lm P) H := by
    rw [htop, hroot]
    unfold hsSq
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q' _ => ?_
    have hq : H q q' = ((centres P θ ((1 + θ) ^ J) J MA Mc s).map fun c =>
          (c.m : ℝ) * yC P θ J c q * yC P θ J c q').sum -
        ∑ W : Word d s, lm P W * K0 P θ J q W * K0 P θ J q' W := by rw [hH]
    rw [hq]
    ring
  rw [hdiff, abs_of_nonneg hHS, show (16 : ℝ) * (3 * ζA) = 48 * ζA by ring] at key
  -- `‖H‖² ≤ K ‖H‖`, hence `‖H‖ ≤ K`
  set t := Real.sqrt (hsSq (lm P) H) with ht
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have htt : t ^ 2 = hsSq (lm P) H := Real.sq_sqrt hHS
  set K : ℝ := (s : ℝ) * ((J : ℝ) + 1) * (1 + (θ : ℝ)) ^ (4 * J) *
    (1 / Real.sqrt (Mc : ℝ) + Real.sqrt (48 * ζA)) with hK
  have hK0 : 0 ≤ K := by positivity
  have hkey : t * t ≤ K * t := by
    have e : (s : ℝ) * γ * (1 / Real.sqrt (Mc : ℝ) + Real.sqrt (48 * ζA)) = K * t := by
      rw [hγ, hK, ← pow_mul, mul_comm J 4]
      ring
    rw [← e, ← pow_two, htt]
    exact key
  have htK : t ≤ K := by
    by_contra hcon
    rw [not_le] at hcon
    nlinarith [mul_pos (sub_pos.2 hcon) (sub_pos.2 hcon), mul_nonneg (sub_pos.2 hcon).le hK0]
  rw [← htt]
  exact pow_le_pow_left₀ ht0 htK 2

/-- **Node CN-B2 `centre_hs`, the frozen statement written out** (`CITNNodes.lean:209`), from the
nodes it may assume (`hrun_error`, `kcol_split`, `avoid_eq`; `herd_approx` is used only through
`hrun_error`). -/
theorem centre_hs_proof (H_hrun_error : P_hrun_error) (H_kcol_split : P_kcol_split)
    (H_avoid_eq : P_avoid_eq) (hd : 1 ≤ d) (P : DirectedProblem V d) (θ : ℚ) (hθ : 0 < θ)
    (J MA Mc s : ℕ) (hMc : 1 ≤ Mc) (ζA : ℝ) (hζA0 : 0 ≤ ζA) (hζA1 : ζA ≤ 1)
    (hA : ∀ D D' : List (V × MoveType V d),
      |(ghat P θ ((1 + θ) ^ J) J s MA D D' : ℝ) - gExact P θ ((1 + θ) ^ J) J s D D'| ≤ ζA) :
    hsSq (lm P) (fun q q' : Word d s =>
        ((centres P θ ((1 + θ) ^ J) J MA Mc s).map fun c =>
          (c.m : ℝ) * yC P θ J c q * yC P θ J c q').sum -
        ∑ W : Word d s, lm P W * K0 P θ J q W * K0 P θ J q' W) ≤
      ((s : ℝ) * ((J : ℝ) + 1) * (1 + (θ : ℝ)) ^ (4 * J) *
        (1 / Real.sqrt (Mc : ℝ) + Real.sqrt (48 * ζA))) ^ 2 :=
  centre_hs H_hrun_error H_kcol_split H_avoid_eq hd P θ hθ J MA Mc s hMc ζA hζA0 hζA1 hA

end Main

end CritFPTAS.CITN.N
