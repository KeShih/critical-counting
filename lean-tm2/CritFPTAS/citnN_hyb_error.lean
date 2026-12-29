import CritFPTAS.citnDefsNodes

/-!
# citn node `hyb_error` (Node CN-E: contact.md Theorem 10, the whitened projected chain)

Frozen statement: `lean/CritFPTAS/CITNNodes.lean`, theorem `CritFPTAS.CITN.hyb_error` (v1); its
type is `P_hyb_error` (`citnDefsNodes.lean:380`).  Proved here as `N.hyb_error : P_hyb_error` and,
with the frozen binders written out verbatim, as `N.hyb_error_proof`.  `may_assume` is empty; no
other node is used, and no hypothesis is added.

Source (contact.md §5.7, Theorem 10): "1. **Setup.** Put `c_0 = u ∈ E` and
`c_j = Σ_κ(Ĉ_{j,κ} ⊗ M_κ)c_{j−1}` … Let `H_j = ⟨b_j, (U_j⊗1)c_j⟩`. Then `H_0 = liveInt`.
2. **One cut** … `|H_{j−1} − H_j| ≤ ε‖Z_j‖ + ‖b_j‖(1+κ)ζ‖c_{j−1}‖`. 3. **Last layer.** …
`|H_{h−1} − o.valT| ≤ ζ‖c_{h−1}‖`. 4. **Norms.** `‖Z_j‖ ≤ (1+κ)‖c_{j−1}‖`, `‖b_j‖ ≤ 1`,
`‖c_j‖ ≤ ((1+κ)² + ζ)‖c_{j−1}‖`. 5. Summing the telescope gives the bound."

## Proof (the five steps, in Lean)

* **Setup** (`hybC`, `hybC_zero`, `hybC_succ`, `hyb_valT`).  `c_t = agg` of `mkObj` (`hybC`);
  `c_0 = e₀ ⊗ u`; for `t < h`, `c_{t+1}[p] = Σ_{κ ∈ ks t} Σ_q core_t(κ)[p,q] M_κ c_t[q]`: the
  entries of `mkObj` of key time `t` are exactly `(κ, core t κ)`, `κ ∈ ks t` (`KeysOK`: times and
  `Nodup`; `hyb_entry_sum`).  `valT = ⟨v, c_h[0]⟩` (`e = e₀`).
* **Split identity** (`hybProc`, `hyb_split_at`, `hyb_split_step`).  `I4.split_gen` for the process
  started at cut `t` from any `X` (`hybProc`) gives `⟨b_t, X⟩_{μ_t} = ⟨b_{t+1}, stepF X⟩_{μ_{t+1}}`,
  `b_t = I14.contVec … v t (h − t)`.
* **Exact layer** (`hyb_tableStep_eq`, `hyb_exact_layer`).  On a live history the table step is the
  key sum `Σ_{κ ∈ ks t} stepK κ • M_κ` (`KeysOK` coverage and `Nodup`, `Finset.sum_ite_eq`), so
  `Σ_κ Σ_i exactCore[k,i] M_κ c_i = Σ_w μ(w) ρ_k(w) stepF((U_t ⊗ 1)c)(w)` with the row factor
  `ρ_k = u_{t+1,k}` inside and `1{k = 0}` at the last layer ("integration against one").  Hence the
  layer defect `c_{t+1} − (exact layer)` is `Σ_κ Σ_i (core − exactCore) M_κ c_t[i]`, of `ℓ²` norm
  `≤ ζ‖c_t‖` (entrywise `ℓ¹`, `hyb_layer_diff`, `hyb_layer_diff_le`).
* **One cut** (`hyb_step`, `t + 1 < h`).  With `Z = stepF((U_t ⊗ 1)c_t)`, `U^*Z = I4.wC μ u Z` and
  `colProjE μ u Z = (U ⊗ 1)U^*Z` (by `rfl`): `(U_{t+1} ⊗ 1)c_{t+1} = colProjE Z + (U_{t+1} ⊗ 1)Δ`,
  so `H_t − H_{t+1} = ⟨b, Z − colProjE Z⟩ − ⟨b, (U ⊗ 1)Δ⟩`; the first term by (SUB) at `t + 1`,
  the second by `‖b‖ ≤ 1` (`hyb_abs_pair_le`) and `NCAt` (`hyb_nc_vec_sqrt`).  Norms:
  `‖Z‖_μ ≤ ‖(U_t⊗1)c_t‖_μ ≤ (1+κ)‖c_t‖` (`I4.stepF_contr`, `NCAt` tensored by `I4.vec_quad_le`),
  `‖U^*Z‖ ≤ (1+κ)‖Z‖_μ` (`hyb_ustar_le`: `‖U^*Z‖² = ⟨Z, UU^*Z⟩_μ`, `I4.sum_inner_wP`), and the
  triangle inequality in `PiLp 2` (`hybL2_add_le`).
* **Last layer** (`hyb_last`, horizon `t + 1`): `H_t = ⟨v, Σ_w μ(w) stepF(…)(w)⟩` (split identity
  at `t`, terminal `b_{t+1} = v`), and the exact row `0` is that vector, so
  `|valT − H_t| ≤ ‖v‖·Σ_κ Σ_i |δ_{κ,0,i}|·‖c_t‖ ≤ ζ‖c_t‖`.
* **First cut** (`hyb_first`): `(U_0 ⊗ 1)c_0 = u` (`hU0`, `r ≥ 1`) and the split identity at `0`
  for `tableAgg` give `H_0 = liveInt`.
* **Telescope** (`hyb_error_proof`): `h = 0` directly (the empty history is live, so both sides
  are `⟨v, u⟩` and the bound is `ζ ≥ 0`); for `h = t₀ + 1`, `‖c_t‖ ≤ A^t` (`A = (1+κ)² + ζ ≥ 1`,
  `‖c_0‖ = ‖u‖ ≤ 1`) and `Finset.sum_range_sub'`.

## Reuse

Root: `I4.split_gen`, `I4.stepF`, `I4.stepF_contr` (IntegT4Chain); `I4.vec_quad_le`,
`I4.abs_sum_inner_le`, `I4.sum_inner_wP`, `I4.wP`, `I4.wC` (IntegT4Spec); `I4.card_word_mass`
(IntegT4MPSB); `I4.liveInt` (IntegT4Base); `I14.contVec`, `I14.sufProd` (IntegT14);
`tableStep_norm_le` (PublicTableLemmas); `tableAgg`, `tableStep`, `readFn`, `toTM`, `UnitData`;
`ObjRepT.valT`, `agg`, `mpObjective` (AlgTSpec, GramSDP); the CITN definitions `mkObj`, `e0`, `lm`,
`stepK`, `exactCore`, `colProjE`, `NCAt`, `SubAt`, `KeysOK`, `CoreErr`.  Adapted copies (the
originals are in `IntegT5Sub`, outside this file's import closure `citnDefsNodes`):
`hyb_norm_sufProd_le`, `hyb_norm_contVec_le` (= `I5.norm_sufProd_le`, `I5.norm_contVec_le`),
`hyb_sum_lm_le` (= `I5.sum_liveμ_le` for `lm`).  Proof pattern of `I4.chain_err`/`I4.pchain_diff`
(telescope over the cuts, one cut by `split_gen`).  Mathlib: `List.sum_toFinset`,
`List.toFinset_range`, `List.ofFn_get`, `List.map_ofFn`, `List.sum_ofFn`, `List.map_map`,
`List.sum_eq_zero`, `Finset.sum_eq_single`, `Finset.sum_ite_eq`, `Finset.sum_comm`,
`Finset.sum_range_sub'`, `Finset.sum_sq_le_sq_sum_of_nonneg`, `Finset.single_le_sum`,
`PiLp.norm_eq_of_L2`, `WithLp.toLp_add`, `norm_add_le`, `norm_sum_le`, `abs_real_inner_le_norm`,
`ContinuousLinearMap.le_of_opNorm_le`, `ContinuousLinearMap.opNorm_comp_le`,
`LinearIsometryEquiv.norm_map` (adjoint), `Real.sqrt_le_sqrt`, `Real.sqrt_sq`, `Real.sqrt_mul`,
`Real.mul_self_sqrt`, `pow_le_pow_right₀`, `Fintype.sum_unique`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.CITN.N

open Finset
open scoped RealInnerProductSpace
open CritFPTAS CritFPTAS.CITN

/-! ## 1. Generic facts: the live measure, processes started at a cut, the split identity -/

section HybProc

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
variable (P : DirectedProblem V d) (𝔗 : PublicTable V d)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem hyb_lm_nonneg {s : ℕ} (w : Word d s) : 0 ≤ lm P w := by
  unfold lm; split_ifs
  · unfold mass; positivity
  · exact le_rfl

theorem hyb_sum_lm_le (hd : 1 ≤ d) (j : ℕ) : ∑ w : Word d j, lm P w ≤ 1 := by
  calc ∑ w : Word d j, lm P w ≤ ∑ _w : Word d j, mass d j := Finset.sum_le_sum fun w _ => by
        unfold lm; split_ifs
        · exact le_rfl
        · unfold mass; positivity
    _ = 1 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, I4.card_word_mass hd]

/-- **A process started at cut `s` from `X`** and evolved by table steps afterwards. -/
noncomputable def hybProc (M : TableMats V d 𝔗.k E) (s : ℕ) (X : Word d s → E) :
    (t : ℕ) → Word d t → E
  | 0 => if h : s = 0 then fun w => X (fun i => w (Fin.cast h i)) else fun _ => 0
  | t + 1 => if h : s = t + 1 then fun w => X (fun i => w (Fin.cast h i))
      else I4.stepF P 𝔗 M (hybProc M s X t)

theorem hybProc_self (M : TableMats V d 𝔗.k E) (s : ℕ) (X : Word d s → E) :
    hybProc P 𝔗 M s X s = X := by
  cases s with
  | zero => simp only [hybProc]; rfl
  | succ t => simp only [hybProc]; rfl

theorem hybProc_succ (M : TableMats V d 𝔗.k E) (s : ℕ) (X : Word d s → E) {t : ℕ} (ht : s ≤ t) :
    hybProc P 𝔗 M s X (t + 1) = I4.stepF P 𝔗 M (hybProc P 𝔗 M s X t) := by
  simp only [hybProc, dif_neg (show s ≠ t + 1 by omega)]

variable [CompleteSpace E]

/-- `I4.split_gen` with the horizon `n ≥ s` (no `s + m` cast). -/
theorem hyb_split_at (M : TableMats V d 𝔗.k E) (v : E) (D : (t : ℕ) → Word d t → E) {s n : ℕ}
    (hsn : s ≤ n)
    (hD : ∀ t, s ≤ t → ∀ w : Word d (t + 1),
      D (t + 1) w = tableStep P 𝔗 M (Fin.tail w) (w 0) (D t (Fin.tail w))) :
    ∑ w : Word d n, lm P w * ⟪v, D n w⟫ =
      ∑ p : Word d s, lm P p * ⟪I14.contVec P 𝔗 M v s (n - s) p, D s p⟫ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hsn
  rw [Nat.add_sub_cancel_left]
  exact I4.split_gen P 𝔗 M v D s hD m

/-- **One step of the split identity**: `⟨b_t, X⟩_{μ_t} = ⟨b_{t+1}, stepF X⟩_{μ_{t+1}}`. -/
theorem hyb_split_step (M : TableMats V d 𝔗.k E) (v : E) {t n : ℕ} (htn : t + 1 ≤ n)
    (X : Word d t → E) :
    ∑ p : Word d t, lm P p * ⟪I14.contVec P 𝔗 M v t (n - t) p, X p⟫ =
      ∑ w : Word d (t + 1), lm P w *
        ⟪I14.contVec P 𝔗 M v (t + 1) (n - (t + 1)) w, I4.stepF P 𝔗 M X w⟫ := by
  have hD : ∀ t', t ≤ t' → ∀ w : Word d (t' + 1),
      hybProc P 𝔗 M t X (t' + 1) w =
        tableStep P 𝔗 M (Fin.tail w) (w 0) (hybProc P 𝔗 M t X t' (Fin.tail w)) := by
    intro t' ht' w
    rw [hybProc_succ P 𝔗 M t X ht']
    rfl
  have e1 := hyb_split_at P 𝔗 M v (hybProc P 𝔗 M t X) (by omega : t ≤ n) hD
  have e2 := hyb_split_at P 𝔗 M v (hybProc P 𝔗 M t X) htn (fun t' ht' => hD t' (by omega))
  rw [hybProc_self] at e1
  rw [hybProc_succ P 𝔗 M t X le_rfl, hybProc_self] at e2
  rw [← e1, e2]

end HybProc

/-! ## 2. The objective `mkObj`: aggregates, layers and value -/

section HybObj

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem hyb_sum_fin_get {α X : Type*} [AddCommMonoid X] (l : List α) (G : α → X) :
    ∑ i : Fin l.length, G (l.get i) = (l.map G).sum := by
  conv_rhs => rw [← List.ofFn_get l, List.map_ofFn, List.sum_ofFn]
  rfl

theorem hyb_sum_flatMap_map {α β X : Type*} [AddCommMonoid X] (L : List α) (f : α → List β)
    (G : β → X) : ((L.flatMap f).map G).sum = (L.map fun a => ((f a).map G).sum).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [List.flatMap_cons, List.sum_append, ih]

/-- The entries of `mkObj` with key time `j < h` are exactly `(κ, core j κ)`, `κ ∈ ks j`. -/
theorem hyb_entry_sum {r h : ℕ} {ks : ℕ → List (TKey V d)}
    {core : ℕ → TKey V d → Matrix (Fin r) (Fin r) ℚ}
    (hk : ∀ t < h, (ks t).Nodup ∧ ∀ κ ∈ ks t, κ.1 = t) {j : ℕ} (hj : j < h) {X : Type*}
    [AddCommMonoid X] (G : TKey V d × Matrix (Fin r) (Fin r) ℚ → X)
    (hG : ∀ e, e.1.1 ≠ j → G e = 0) :
    ∑ i : Fin (mkObj r h ks core).ent.length, G ((mkObj r h ks core).ent.get i) =
      ∑ κ ∈ (ks j).toFinset, G (κ, core j κ) := by
  have e : ∑ i : Fin (mkObj r h ks core).ent.length, G ((mkObj r h ks core).ent.get i) =
      (((List.range h).flatMap fun t => (ks t).map fun κ => (κ, core t κ)).map G).sum :=
    hyb_sum_fin_get ((List.range h).flatMap fun t => (ks t).map fun κ => (κ, core t κ)) G
  rw [e, hyb_sum_flatMap_map, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range,
    Finset.sum_eq_single j]
  · rw [List.map_map, ← List.sum_toFinset _ (hk j hj).1]
    rfl
  · intro t ht htj
    apply List.sum_eq_zero
    intro x hx
    rw [List.map_map, List.mem_map] at hx
    obtain ⟨κ, hκ, rfl⟩ := hx
    exact hG _ (by
      show κ.1 ≠ j
      rw [(hk t (Finset.mem_range.1 ht)).2 κ hκ]
      exact htj)
  · intro hj'
    exact absurd (Finset.mem_range.2 hj) hj'

/-- The aggregate vectors `c_t` of `mkObj` (contact.md Theorem 10, step 1). -/
noncomputable def hybC (r h : ℕ) (ks : ℕ → List (TKey V d))
    (core : ℕ → TKey V d → Matrix (Fin r) (Fin r) ℚ) (M : TKey V d → E →L[ℝ] E) (u₀ : E)
    (t : ℕ) : Fin r → E :=
  agg (mkObj r h ks core).cores (mkObj r h ks core).fR ((mkObj r h ks core).keyOps M) u₀ t

theorem hybC_zero (r h : ℕ) (ks : ℕ → List (TKey V d))
    (core : ℕ → TKey V d → Matrix (Fin r) (Fin r) ℚ) (M : TKey V d → E →L[ℝ] E) (u₀ : E)
    (k : Fin r) : hybC r h ks core M u₀ 0 k = ((e0 r k : ℚ) : ℝ) • u₀ :=
  rfl

/-- **One layer of `mkObj`** (`ObjRepT.agg_succ_eq_layerApply`, unfolded): for `j < h`,
`c_{j+1}[p] = Σ_{κ ∈ ks j} Σ_q core_j(κ)[p,q] M_κ c_j[q]`. -/
theorem hybC_succ {r h : ℕ} {ks : ℕ → List (TKey V d)}
    {core : ℕ → TKey V d → Matrix (Fin r) (Fin r) ℚ}
    (hk : ∀ t < h, (ks t).Nodup ∧ ∀ κ ∈ ks t, κ.1 = t) (M : TKey V d → E →L[ℝ] E) (u₀ : E)
    {j : ℕ} (hj : j < h) (p : Fin r) :
    hybC r h ks core M u₀ (j + 1) p =
      ∑ κ ∈ (ks j).toFinset, ∑ q : Fin r, ((core j κ p q : ℚ) : ℝ) •
        M κ (hybC r h ks core M u₀ j q) := by
  set c := hybC r h ks core M u₀ j
  have e0' : hybC r h ks core M u₀ (j + 1) p =
      ∑ i : Fin (mkObj r h ks core).ent.length, ∑ q : Fin r,
        (mkObj r h ks core).cores j i p q • M ((mkObj r h ks core).ent.get i).1 (c q) :=
    rfl
  have hi : ∀ i : Fin (mkObj r h ks core).ent.length,
      ∑ q : Fin r, (mkObj r h ks core).cores j i p q • M ((mkObj r h ks core).ent.get i).1 (c q) =
        (fun e : TKey V d × Matrix (Fin r) (Fin r) ℚ =>
          if e.1.1 = j then ∑ q : Fin r, ((e.2 p q : ℚ) : ℝ) • M e.1 (c q) else 0)
          ((mkObj r h ks core).ent.get i) := by
    intro i
    unfold ObjRepT.cores
    dsimp only
    split_ifs with hij
    · rfl
    · exact Finset.sum_eq_zero fun x _ => zero_smul ℝ _
  refine e0'.trans ((Finset.sum_congr rfl fun i _ => hi i).trans
    ((hyb_entry_sum (r := r) (core := core) hk hj
      (fun e : TKey V d × Matrix (Fin r) (Fin r) ℚ =>
        if e.1.1 = j then ∑ q : Fin r, ((e.2 p q : ℚ) : ℝ) • M e.1 (c q) else 0)
      (fun e he => if_neg he)).trans ?_))
  refine Finset.sum_congr rfl fun κ hκ => ?_
  dsimp only
  rw [if_pos ((hk j hj).2 κ (List.mem_toFinset.1 hκ))]

/-- The value of `mkObj` is `⟨v, c_t[0]⟩`. -/
theorem hyb_valT {r h : ℕ} (hr : 1 ≤ r) (ks : ℕ → List (TKey V d))
    (core : ℕ → TKey V d → Matrix (Fin r) (Fin r) ℚ) (t : ℕ) (M : TKey V d → E →L[ℝ] E)
    (u₀ v : E) :
    (mkObj r h ks core).valT t M u₀ v = ⟪v, hybC r h ks core M u₀ t ⟨0, hr⟩⟫ := by
  show ⟪v, ∑ p : Fin r, ((e0 r p : ℚ) : ℝ) • hybC r h ks core M u₀ t p⟫ = _
  congr 1
  rw [Finset.sum_eq_single (⟨0, hr⟩ : Fin r)]
  · simp [e0]
  · intro b _ hb
    have : b.val ≠ 0 := fun h0 => hb (Fin.ext h0)
    simp [e0, this]
  · simp

end HybObj

/-! ## 3. Table steps as key sums; the exact layer -/

section HybExact

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
variable (P : DirectedProblem V d) (𝔗 : PublicTable V d)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **`KeysOK` turns the table step into the key sum of the scalar step operators.** -/
theorem hyb_tableStep_eq {ks : ℕ → List (TKey V d)} {h : ℕ} (hK : KeysOK P 𝔗 ks h) {t : ℕ}
    (ht : t < h) (M : TKey V d → E →L[ℝ] E) (p : Word d t) {st : WalkState V}
    (hst : P.run p = some st) (ℓ : Letter d) (x : E) :
    tableStep P 𝔗 (toTM M 𝔗.k) p ℓ x = ∑ κ ∈ (ks t).toFinset, stepK P 𝔗 κ p ℓ • M κ x := by
  obtain ⟨_, _, hcov⟩ := hK t ht
  unfold tableStep stepK
  rw [hst]
  simp only [_root_.sum_apply, smul_apply, Finset.sum_smul,
    ite_smul, zero_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T hT => ?_
  rw [Finset.sum_ite_eq, if_pos (List.mem_toFinset.2
    (hcov p st hst ℓ T (fun i => Fintype.mem_piFinset.1 hT i)))]
  rfl

/-- The row factor of `exactCore`: `u_{t+1,k}` inside, `1{k = 0}` at the last layer. -/
noncomputable def hybRow (h r : ℕ) (u : (j : ℕ) → Fin r → Word d j → ℝ) (t : ℕ) (k : Fin r)
    (w : Word d (t + 1)) : ℝ :=
  if t + 1 < h then u (t + 1) k w else if k.val = 0 then 1 else 0

/-- `(U ⊗ 1) c`: `w ↦ Σ_k u_k(w) c_k`. -/
noncomputable def hybU {r j : ℕ} (u : Fin r → Word d j → ℝ) (c : Fin r → E) (w : Word d j) : E :=
  ∑ k, u k w • c k

/-- **The exact layer**: `Σ_κ Σ_i exactCore[k,i] M_κ c_i = Σ_w μ(w) ρ_k(w) stepF(Uc)(w)`
(contact.md Theorem 10, step 2: `Σ_κ U^*L_κU ⊗ M_κ = (U^*⊗1)∘stepF∘(U⊗1)`). -/
theorem hyb_exact_layer {h r : ℕ} {u : (j : ℕ) → Fin r → Word d j → ℝ}
    {ks : ℕ → List (TKey V d)} (hK : KeysOK P 𝔗 ks h) {t : ℕ} (ht : t < h)
    (M : TKey V d → E →L[ℝ] E) (c : Fin r → E) (k : Fin r) :
    ∑ κ ∈ (ks t).toFinset, ∑ i, exactCore P 𝔗 h r u t κ k i • M κ (c i) =
      ∑ w : Word d (t + 1), (lm P w * hybRow h r u t k w) •
        I4.stepF P 𝔗 (toTM M 𝔗.k) (hybU (u t) c) w := by
  have hw : ∀ w : Word d (t + 1), (lm P w * hybRow h r u t k w) •
      I4.stepF P 𝔗 (toTM M 𝔗.k) (hybU (u t) c) w =
      ∑ κ ∈ (ks t).toFinset, ∑ i, (lm P w * hybRow h r u t k w *
        stepK P 𝔗 κ (Fin.tail w) (w 0) * u t i (Fin.tail w)) • M κ (c i) := by
    intro w
    cases hr : P.run (Fin.tail w) with
    | none =>
      have h0 : lm P w = 0 := by
        unfold lm
        rw [if_neg]
        unfold DirectedProblem.live
        rw [show P.run w = (P.run (Fin.tail w)).bind (fun st => P.step st (w 0)) from rfl, hr]
        simp
      simp [h0]
    | some st =>
      show (lm P w * hybRow h r u t k w) •
        tableStep P 𝔗 (toTM M 𝔗.k) (Fin.tail w) (w 0) (hybU (u t) c (Fin.tail w)) = _
      rw [hyb_tableStep_eq P 𝔗 hK ht M (Fin.tail w) hr]
      simp only [hybU, map_sum, map_smul, Finset.smul_sum, smul_smul]
      refine Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun i _ => ?_
      congr 1
      ring
  symm
  rw [Finset.sum_congr rfl fun w _ => hw w, Finset.sum_comm]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [exactCore, Finset.sum_smul]
  rfl

end HybExact

/-! ## 4. Norms -/

section HybNorm

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
variable (P : DirectedProblem V d) (𝔗 : PublicTable V d)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The `ℓ²` norm on `E^r`, `‖c‖ = (Σ_k ‖c_k‖²)^{1/2}`. -/
noncomputable def hybL2 {r : ℕ} (x : Fin r → E) : ℝ := Real.sqrt (∑ k, ‖x k‖ ^ 2)

theorem hybL2_nonneg {r : ℕ} (x : Fin r → E) : 0 ≤ hybL2 x := Real.sqrt_nonneg _

theorem hybL2_eq_norm {r : ℕ} (x : Fin r → E) :
    hybL2 x = ‖(WithLp.toLp 2 x : PiLp 2 fun _ : Fin r => E)‖ := by
  rw [PiLp.norm_eq_of_L2]
  rfl

theorem hybL2_add_le {r : ℕ} (a b : Fin r → E) : hybL2 (a + b) ≤ hybL2 a + hybL2 b := by
  rw [hybL2_eq_norm, hybL2_eq_norm, hybL2_eq_norm, WithLp.toLp_add]
  exact norm_add_le _ _

theorem norm_le_hybL2 {r : ℕ} (x : Fin r → E) (i : Fin r) : ‖x i‖ ≤ hybL2 x := by
  unfold hybL2
  calc ‖x i‖ = Real.sqrt (‖x i‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (∑ k, ‖x k‖ ^ 2) := Real.sqrt_le_sqrt
        (Finset.single_le_sum (f := fun k => ‖x k‖ ^ 2) (fun k _ => sq_nonneg _)
          (Finset.mem_univ i))

theorem hybL2_le_sum {r : ℕ} (x : Fin r → E) : hybL2 x ≤ ∑ k, ‖x k‖ := by
  unfold hybL2
  calc Real.sqrt (∑ k, ‖x k‖ ^ 2) ≤ Real.sqrt ((∑ k, ‖x k‖) ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_sq_le_sq_sum_of_nonneg fun k _ => norm_nonneg _)
    _ = ∑ k, ‖x k‖ := Real.sqrt_sq (Finset.sum_nonneg fun k _ => norm_nonneg _)

/-- A key sum of contractions applied to `x` is bounded by its entrywise `ℓ¹` mass times `‖x‖`. -/
theorem hyb_norm_keySum_le {r : ℕ} (K : Finset (TKey V d)) (a : TKey V d → Fin r → ℝ)
    (M : TKey V d → E →L[ℝ] E) (hM : ∀ κ, ‖M κ‖ ≤ 1) (x : Fin r → E) :
    ‖∑ κ ∈ K, ∑ i, a κ i • M κ (x i)‖ ≤ (∑ κ ∈ K, ∑ i, |a κ i|) * hybL2 x := by
  calc ‖∑ κ ∈ K, ∑ i, a κ i • M κ (x i)‖ ≤ ∑ κ ∈ K, ‖∑ i, a κ i • M κ (x i)‖ := norm_sum_le _ _
    _ ≤ ∑ κ ∈ K, ∑ i, |a κ i| * hybL2 x := Finset.sum_le_sum fun κ _ =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
          rw [norm_smul, Real.norm_eq_abs]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          calc ‖M κ (x i)‖ ≤ 1 * ‖x i‖ := (M κ).le_of_opNorm_le (hM κ) _
            _ = ‖x i‖ := one_mul _
            _ ≤ hybL2 x := norm_le_hybL2 x i)
    _ = (∑ κ ∈ K, ∑ i, |a κ i|) * hybL2 x := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun κ _ => (Finset.sum_mul _ _ _).symm

/-- **Near-contraction, tensored with `E`** (`I4.vec_quad_le`): `‖(U ⊗ 1) c‖_μ ≤ (1+κ)‖c‖`. -/
theorem hyb_nc_vec {j r : ℕ} {u : Fin r → Word d j → ℝ} {κ : ℝ} (h : NCAt P u κ)
    (c : Fin r → E) : ∑ w, lm P w * ‖hybU u c w‖ ^ 2 ≤ (1 + κ) ^ 2 * ∑ k, ‖c k‖ ^ 2 := by
  refine I4.vec_quad_le (lm P) (fun w k => u k w) ((1 + κ) ^ 2) (fun z => ?_) c
  have e : ∀ w, (∑ k, u k w * z k) = ∑ k, z k * u k w := fun w =>
    Finset.sum_congr rfl fun k _ => mul_comm _ _
  simp only [e]
  exact h z

theorem hyb_nc_vec_sqrt {j r : ℕ} {u : Fin r → Word d j → ℝ} {κ : ℝ} (hκ : 0 ≤ κ)
    (h : NCAt P u κ) (c : Fin r → E) :
    Real.sqrt (∑ w, lm P w * ‖hybU u c w‖ ^ 2) ≤ (1 + κ) * hybL2 c := by
  calc Real.sqrt (∑ w, lm P w * ‖hybU u c w‖ ^ 2) ≤ Real.sqrt ((1 + κ) ^ 2 * ∑ k, ‖c k‖ ^ 2) :=
        Real.sqrt_le_sqrt (hyb_nc_vec P h c)
    _ = (1 + κ) * hybL2 c := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
        rfl

/-- **The adjoint of a near-contraction**: `‖U^* Z‖ ≤ (1+κ)‖Z‖_μ`, with
`U^* Z = I4.wC μ u Z` (`colProjE = U ∘ U^*`). -/
theorem hyb_ustar_le {j r : ℕ} {u : Fin r → Word d j → ℝ} {κ : ℝ} (hκ : 0 ≤ κ)
    (h : NCAt P u κ) (Z : Word d j → E) :
    hybL2 (I4.wC (lm P) u Z) ≤ (1 + κ) * Real.sqrt (∑ w, lm P w * ‖Z w‖ ^ 2) := by
  set S := ∑ k, ‖I4.wC (lm P) u Z k‖ ^ 2 with hSdef
  set a := Real.sqrt (∑ w, lm P w * ‖Z w‖ ^ 2) with ha
  have hS : S = ∑ w, lm P w * ⟪Z w, hybU u (I4.wC (lm P) u Z) w⟫ := by
    have e := I4.sum_inner_wP (lm P) u Z Z
    have e' : ∀ w, hybU u (I4.wC (lm P) u Z) w = I4.wP (lm P) u Z w := fun w => rfl
    simp only [e']
    rw [e, hSdef]
    exact Finset.sum_congr rfl fun k _ => (real_inner_self_eq_norm_sq _).symm
  have h1 : S ≤ a * ((1 + κ) * hybL2 (I4.wC (lm P) u Z)) := by
    rw [hS]
    refine (le_abs_self _).trans ((I4.abs_sum_inner_le (lm P) (hyb_lm_nonneg P) _ _).trans ?_)
    exact mul_le_mul_of_nonneg_left (hyb_nc_vec_sqrt P hκ h _) (Real.sqrt_nonneg _)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => sq_nonneg _
  have hL : hybL2 (I4.wC (lm P) u Z) * hybL2 (I4.wC (lm P) u Z) = S := by
    unfold hybL2; exact Real.mul_self_sqrt hS0
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  rcases (hybL2_nonneg (I4.wC (lm P) u Z)).lt_or_eq with hpos | hzero
  · have : hybL2 (I4.wC (lm P) u Z) * hybL2 (I4.wC (lm P) u Z) ≤
        ((1 + κ) * a) * hybL2 (I4.wC (lm P) u Z) := by
      rw [hL]; linarith
    exact le_of_mul_le_mul_right this hpos
  · rw [← hzero]; positivity

theorem hyb_norm_sufProd_le {M : TableMats V d 𝔗.k E} (hM : ∀ t p c ℓ o, ‖M t p c ℓ o‖ ≤ 1)
    {j : ℕ} : ∀ {m : ℕ} (w : Word d (j + m)), ‖I14.sufProd P 𝔗 M w‖ ≤ 1
  | 0, _ => ContinuousLinearMap.norm_id_le
  | m + 1, w => by
    show ‖tableStep P 𝔗 M (Fin.tail w) (w 0) ∘L I14.sufProd P 𝔗 M (m := m) (Fin.tail w)‖ ≤ 1
    calc _ ≤ ‖tableStep P 𝔗 M (Fin.tail w) (w 0)‖ * ‖I14.sufProd P 𝔗 M (m := m) (Fin.tail w)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * 1 := mul_le_mul (tableStep_norm_le P 𝔗 hM _ _) (hyb_norm_sufProd_le hM _)
          (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

/-- `‖b(P)‖ ≤ 1` (contact.md Theorem 10 step 4: "an average of adjoint contractions applied to
`v`, with subprobability masses"). -/
theorem hyb_norm_contVec_le (hd : 1 ≤ d) [CompleteSpace E] {M : TableMats V d 𝔗.k E}
    (hM : ∀ t p c ℓ o, ‖M t p c ℓ o‖ ≤ 1) {v : E} (hv : ‖v‖ ≤ 1) (j m : ℕ) (p : Word d j) :
    ‖I14.contVec P 𝔗 M v j m p‖ ≤ 1 := by
  classical
  unfold I14.contVec
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ _q : Word d m, mass d m := Finset.sum_le_sum fun q _ => ?_
    _ = 1 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, I4.card_word_mass hd]
  have hx : ‖ContinuousLinearMap.adjoint (I14.sufProd P 𝔗 M (I14.joinW q p)) v‖ ≤ 1 := by
    calc _ ≤ ‖ContinuousLinearMap.adjoint (I14.sufProd P 𝔗 M (I14.joinW q p))‖ * ‖v‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖I14.sufProd P 𝔗 M (I14.joinW q p)‖ * ‖v‖ := by rw [LinearIsometryEquiv.norm_map]
      _ ≤ 1 * 1 := mul_le_mul (hyb_norm_sufProd_le P 𝔗 hM _) hv (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hm : 0 ≤ mass d m := by unfold mass; positivity
  rw [norm_smul]
  split_ifs
  · rw [Real.norm_eq_abs, abs_of_nonneg hm]
    calc mass d m * _ ≤ mass d m * 1 := mul_le_mul_of_nonneg_left hx hm
      _ = mass d m := mul_one _
  · rw [norm_zero, zero_mul]; exact hm

/-- Pairing with `b_j` costs at most the live norm: `|⟨b_j, Y⟩_μ| ≤ ‖Y‖_μ`. -/
theorem hyb_abs_pair_le (hd : 1 ≤ d) [CompleteSpace E] {M : TableMats V d 𝔗.k E}
    (hM : ∀ t p c ℓ o, ‖M t p c ℓ o‖ ≤ 1) {v : E} (hv : ‖v‖ ≤ 1) (j m : ℕ) (Y : Word d j → E) :
    |∑ w, lm P w * ⟪I14.contVec P 𝔗 M v j m w, Y w⟫| ≤
      Real.sqrt (∑ w, lm P w * ‖Y w‖ ^ 2) := by
  refine (I4.abs_sum_inner_le (lm P) (hyb_lm_nonneg P) _ _).trans ?_
  have hb : Real.sqrt (∑ w, lm P w * ‖I14.contVec P 𝔗 M v j m w‖ ^ 2) ≤ 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    refine Real.sqrt_le_sqrt ?_
    calc ∑ w, lm P w * ‖I14.contVec P 𝔗 M v j m w‖ ^ 2 ≤ ∑ w : Word d j, lm P w :=
          Finset.sum_le_sum fun w _ => by
            have h1 := hyb_norm_contVec_le P 𝔗 hd hM hv j m w
            have h2 : ‖I14.contVec P 𝔗 M v j m w‖ ^ 2 ≤ 1 := by
              nlinarith [norm_nonneg (I14.contVec P 𝔗 M v j m w)]
            have h3 := hyb_lm_nonneg P w
            nlinarith
      _ ≤ 1 := hyb_sum_lm_le P hd j
  calc _ ≤ 1 * Real.sqrt (∑ w, lm P w * ‖Y w‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg _)
    _ = _ := one_mul _

end HybNorm

/-! ## 5. The chain: `H_j = ⟨b_j, (U_j ⊗ 1) c_j⟩`, one cut, the last layer, the first cut -/

section HybChain

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
variable (P : DirectedProblem V d) (𝔗 : PublicTable V d)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **`H_j = ⟨b_j, (U_j ⊗ 1) c_j⟩_{μ_j}`** (contact.md Theorem 10, step 1), with
`b_j = I14.contVec … v j (h − j)`. -/
noncomputable def hybH (h r : ℕ) (u : (j : ℕ) → Fin r → Word d j → ℝ) (ks : ℕ → List (TKey V d))
    (core : ℕ → TKey V d → Matrix (Fin r) (Fin r) ℚ) (M : TKey V d → E →L[ℝ] E) (u₀ v : E)
    (t : ℕ) : ℝ :=
  ∑ p : Word d t, lm P p *
    ⟪I14.contVec P 𝔗 (toTM M 𝔗.k) v t (h - t) p, hybU (u t) (hybC r h ks core M u₀ t) p⟫

omit [CompleteSpace E] in
/-- (CORES) as a `Finset` sum (the key lists are duplicate-free). -/
theorem hyb_coreErr_fin {h r : ℕ} {u : (j : ℕ) → Fin r → Word d j → ℝ}
    {ks : ℕ → List (TKey V d)} {core : ℕ → TKey V d → Matrix (Fin r) (Fin r) ℚ} {ζ : ℝ}
    (hK : KeysOK P 𝔗 ks h) (hC : CoreErr P 𝔗 h r u ks core ζ) {t : ℕ} (ht : t < h) :
    ∑ κ ∈ (ks t).toFinset, ∑ k, ∑ i, |(core t κ k i : ℝ) - exactCore P 𝔗 h r u t κ k i| ≤ ζ := by
  rw [List.sum_toFinset _ (hK t ht).1]
  exact hC t ht

omit [CompleteSpace E] in
/-- **The layer defect**: the computed layer minus the exact layer is the core error applied to
`c_t`. -/
theorem hyb_layer_diff {h r : ℕ} {u : (j : ℕ) → Fin r → Word d j → ℝ}
    {ks : ℕ → List (TKey V d)} {core : ℕ → TKey V d → Matrix (Fin r) (Fin r) ℚ}
    (hK : KeysOK P 𝔗 ks h) (M : TKey V d → E →L[ℝ] E) (u₀ : E) {t : ℕ} (ht : t < h)
    (k : Fin r) :
    hybC r h ks core M u₀ (t + 1) k -
        ∑ w : Word d (t + 1), (lm P w * hybRow h r u t k w) •
          I4.stepF P 𝔗 (toTM M 𝔗.k) (hybU (u t) (hybC r h ks core M u₀ t)) w =
      ∑ κ ∈ (ks t).toFinset, ∑ i, ((core t κ k i : ℝ) - exactCore P 𝔗 h r u t κ k i) •
        M κ (hybC r h ks core M u₀ t i) := by
  rw [hybC_succ (fun t ht => ⟨(hK t ht).1, (hK t ht).2.1⟩) M u₀ ht k,
    ← hyb_exact_layer P 𝔗 hK ht M _ k, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => (sub_smul _ _ _).symm

omit [CompleteSpace E] in
theorem hyb_layer_diff_le {h r : ℕ} {u : (j : ℕ) → Fin r → Word d j → ℝ}
    {ks : ℕ → List (TKey V d)} {core : ℕ → TKey V d → Matrix (Fin r) (Fin r) ℚ} {ζ : ℝ}
    (hK : KeysOK P 𝔗 ks h) (hC : CoreErr P 𝔗 h r u ks core ζ) (M : TKey V d → E →L[ℝ] E)
    (hM : ∀ κ, ‖M κ‖ ≤ 1) (u₀ : E) {t : ℕ} (ht : t < h) :
    hybL2 (fun k => hybC r h ks core M u₀ (t + 1) k -
        ∑ w : Word d (t + 1), (lm P w * hybRow h r u t k w) •
          I4.stepF P 𝔗 (toTM M 𝔗.k) (hybU (u t) (hybC r h ks core M u₀ t)) w) ≤
      ζ * hybL2 (hybC r h ks core M u₀ t) := by
  refine (hybL2_le_sum _).trans ?_
  simp only [hyb_layer_diff P 𝔗 hK M u₀ ht]
  calc ∑ k, ‖∑ κ ∈ (ks t).toFinset, ∑ i, ((core t κ k i : ℝ) - exactCore P 𝔗 h r u t κ k i) •
          M κ (hybC r h ks core M u₀ t i)‖
      ≤ ∑ k : Fin r, (∑ κ ∈ (ks t).toFinset, ∑ i,
          |(core t κ k i : ℝ) - exactCore P 𝔗 h r u t κ k i|) * hybL2 (hybC r h ks core M u₀ t) :=
        Finset.sum_le_sum fun k _ => hyb_norm_keySum_le _ _ M hM _
    _ = (∑ κ ∈ (ks t).toFinset, ∑ k, ∑ i,
          |(core t κ k i : ℝ) - exactCore P 𝔗 h r u t κ k i|) * hybL2 (hybC r h ks core M u₀ t) := by
        rw [← Finset.sum_mul, Finset.sum_comm]
    _ ≤ ζ * hybL2 (hybC r h ks core M u₀ t) :=
        mul_le_mul_of_nonneg_right (hyb_coreErr_fin P 𝔗 hK hC ht) (hybL2_nonneg _)

/-- **The first cut**: `H_0 = liveInt` (`U_0 = e₀`, `c_0 = e₀ ⊗ u`; the split identity at `0`). -/
theorem hyb_first {h r : ℕ} (hr : 1 ≤ r) {u : (j : ℕ) → Fin r → Word d j → ℝ}
    (hU0 : ∀ (k : Fin r) (w : Word d 0), u 0 k w = if k.val = 0 then 1 else 0)
    (ks : ℕ → List (TKey V d)) (core : ℕ → TKey V d → Matrix (Fin r) (Fin r) ℚ)
    (M : TKey V d → E →L[ℝ] E) (u₀ v : E) :
    hybH P 𝔗 h r u ks core M u₀ v 0 = I4.liveInt P 𝔗 h u₀ v M := by
  have hX : ∀ p : Word d 0, hybU (u 0) (hybC r h ks core M u₀ 0) p = u₀ := by
    intro p
    unfold hybU
    simp only [hybC_zero, hU0]
    rw [Finset.sum_eq_single (⟨0, hr⟩ : Fin r)]
    · simp [e0]
    · intro b _ hb
      have : b.val ≠ 0 := fun h0 => hb (Fin.ext h0)
      simp [this]
    · simp
  have e := hyb_split_at P 𝔗 (toTM M 𝔗.k) v (tableAgg P 𝔗 u₀ (toTM M 𝔗.k)) (Nat.zero_le h)
    (fun t _ w => rfl)
  unfold hybH
  simp only [hX]
  unfold I4.liveInt readFn
  exact e.symm

/-- **One cut** (contact.md Theorem 10, step 2, `1 ≤ t + 1 ≤ h − 1`):
`|H_t − H_{t+1}| ≤ (1+κ)(ε+ζ)‖c_t‖` and `‖c_{t+1}‖ ≤ ((1+κ)² + ζ)‖c_t‖` (step 4). -/
theorem hyb_step (hd : 1 ≤ d) {h r : ℕ} {u : (j : ℕ) → Fin r → Word d j → ℝ}
    {ks : ℕ → List (TKey V d)} {core : ℕ → TKey V d → Matrix (Fin r) (Fin r) ℚ} {κ ε ζ : ℝ}
    (hκ : 0 ≤ κ) (hε : 0 ≤ ε) (hNC : ∀ j < h, NCAt P (u j) κ)
    (hSUB : ∀ j, 1 ≤ j → j < h → SubAt P 𝔗 h j (u j) ε) (hK : KeysOK P 𝔗 ks h)
    (hC : CoreErr P 𝔗 h r u ks core ζ) {u₀ v : E} {M : TKey V d → E →L[ℝ] E} (hv : ‖v‖ ≤ 1)
    (hM : ∀ κ, ‖M κ‖ ≤ 1) {t : ℕ} (ht : t + 1 < h) :
    |hybH P 𝔗 h r u ks core M u₀ v t - hybH P 𝔗 h r u ks core M u₀ v (t + 1)| ≤
        (1 + κ) * (ε + ζ) * hybL2 (hybC r h ks core M u₀ t) ∧
      hybL2 (hybC r h ks core M u₀ (t + 1)) ≤
        ((1 + κ) ^ 2 + ζ) * hybL2 (hybC r h ks core M u₀ t) := by
  have ht' : t < h := by omega
  have hM' : ∀ t p c ℓ o, ‖toTM M 𝔗.k t p c ℓ o‖ ≤ 1 := fun _ _ _ _ _ => hM _
  obtain ⟨Z, hZ⟩ : ∃ Z : Word d (t + 1) → E,
      Z = I4.stepF P 𝔗 (toTM M 𝔗.k) (hybU (u t) (hybC r h ks core M u₀ t)) := ⟨_, rfl⟩
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : Fin r → E,
      Δ = fun k => hybC r h ks core M u₀ (t + 1) k - I4.wC (lm P) (u (t + 1)) Z k := ⟨_, rfl⟩
  have hΔ' : Δ = fun k => hybC r h ks core M u₀ (t + 1) k -
      ∑ w : Word d (t + 1), (lm P w * hybRow h r u t k w) •
        I4.stepF P 𝔗 (toTM M 𝔗.k) (hybU (u t) (hybC r h ks core M u₀ t)) w := by
    rw [hΔ, hZ]
    funext k
    unfold I4.wC hybRow
    simp only [if_pos ht]
  have hΔle : hybL2 Δ ≤ ζ * hybL2 (hybC r h ks core M u₀ t) := by
    rw [hΔ']; exact hyb_layer_diff_le P 𝔗 hK hC M hM u₀ ht'
  have hcsplit : hybC r h ks core M u₀ (t + 1) =
      fun k => I4.wC (lm P) (u (t + 1)) Z k + Δ k := by
    funext k
    rw [hΔ]
    simp
  -- norms
  have hZn : Real.sqrt (∑ w, lm P w * ‖Z w‖ ^ 2) ≤ (1 + κ) * hybL2 (hybC r h ks core M u₀ t) := by
    rw [hZ]
    calc _ ≤ Real.sqrt (∑ p, lm P p * ‖hybU (u t) (hybC r h ks core M u₀ t) p‖ ^ 2) :=
          Real.sqrt_le_sqrt (I4.stepF_contr P 𝔗 hd _ hM' _)
      _ ≤ _ := hyb_nc_vec_sqrt P hκ (hNC t ht') _
  have hExn : hybL2 (I4.wC (lm P) (u (t + 1)) Z) ≤
      (1 + κ) * Real.sqrt (∑ w, lm P w * ‖Z w‖ ^ 2) :=
    hyb_ustar_le P hκ (hNC (t + 1) ht) Z
  -- the two values
  have hHt : hybH P 𝔗 h r u ks core M u₀ v t = ∑ w : Word d (t + 1), lm P w *
      ⟪I14.contVec P 𝔗 (toTM M 𝔗.k) v (t + 1) (h - (t + 1)) w, Z w⟫ := by
    rw [hZ]
    exact hyb_split_step P 𝔗 (toTM M 𝔗.k) v (by omega : t + 1 ≤ h) _
  have hY : ∀ w, hybU (u (t + 1)) (hybC r h ks core M u₀ (t + 1)) w =
      colProjE (lm P) (u (t + 1)) Z w + hybU (u (t + 1)) Δ w := by
    intro w
    rw [hcsplit]
    unfold hybU
    simp only [smul_add, Finset.sum_add_distrib]
    rfl
  have hdiff : hybH P 𝔗 h r u ks core M u₀ v t - hybH P 𝔗 h r u ks core M u₀ v (t + 1) =
      ∑ w, lm P w * ⟪I14.contVec P 𝔗 (toTM M 𝔗.k) v (t + 1) (h - (t + 1)) w,
        Z w - colProjE (lm P) (u (t + 1)) Z w⟫ -
      ∑ w, lm P w * ⟪I14.contVec P 𝔗 (toTM M 𝔗.k) v (t + 1) (h - (t + 1)) w,
        hybU (u (t + 1)) Δ w⟫ := by
    rw [hHt]
    unfold hybH
    simp only [hY, inner_add_right, inner_sub_right, mul_add, mul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    ring
  have hsub := hSUB (t + 1) (by omega) ht E M v hM hv Z
  have hsec := hyb_abs_pair_le P 𝔗 hd hM' hv (t + 1) (h - (t + 1)) (hybU (u (t + 1)) Δ)
  have hUΔ := hyb_nc_vec_sqrt P hκ (hNC (t + 1) ht) Δ
  have hL0 := hybL2_nonneg (hybC r h ks core M u₀ t)
  have hκ1 : 0 ≤ 1 + κ := by linarith
  refine ⟨?_, ?_⟩
  · rw [hdiff]
    calc _ ≤ |∑ w, lm P w * ⟪I14.contVec P 𝔗 (toTM M 𝔗.k) v (t + 1) (h - (t + 1)) w,
            Z w - colProjE (lm P) (u (t + 1)) Z w⟫| +
          |∑ w, lm P w * ⟪I14.contVec P 𝔗 (toTM M 𝔗.k) v (t + 1) (h - (t + 1)) w,
            hybU (u (t + 1)) Δ w⟫| := abs_sub _ _
      _ ≤ ε * ((1 + κ) * hybL2 (hybC r h ks core M u₀ t)) +
          (1 + κ) * (ζ * hybL2 (hybC r h ks core M u₀ t)) := by
        exact add_le_add (hsub.trans (mul_le_mul_of_nonneg_left hZn hε))
          (hsec.trans (hUΔ.trans (mul_le_mul_of_nonneg_left hΔle hκ1)))
      _ = (1 + κ) * (ε + ζ) * hybL2 (hybC r h ks core M u₀ t) := by ring
  · rw [hcsplit]
    calc hybL2 (fun k => I4.wC (lm P) (u (t + 1)) Z k + Δ k)
        ≤ hybL2 (I4.wC (lm P) (u (t + 1)) Z) + hybL2 Δ := hybL2_add_le _ _
      _ ≤ (1 + κ) * ((1 + κ) * hybL2 (hybC r h ks core M u₀ t)) +
          ζ * hybL2 (hybC r h ks core M u₀ t) :=
        add_le_add (hExn.trans (mul_le_mul_of_nonneg_left hZn hκ1)) hΔle
      _ = ((1 + κ) ^ 2 + ζ) * hybL2 (hybC r h ks core M u₀ t) := by ring

/-- **The last layer** (contact.md Theorem 10, step 3; horizon `t + 1`):
`|o.valT − H_t| ≤ ζ‖c_t‖` (the final row is "integration against one", `1{k = 0}`). -/
theorem hyb_last {r t : ℕ} (hr : 1 ≤ r) {u : (j : ℕ) → Fin r → Word d j → ℝ}
    {ks : ℕ → List (TKey V d)} {core : ℕ → TKey V d → Matrix (Fin r) (Fin r) ℚ} {ζ : ℝ}
    (hK : KeysOK P 𝔗 ks (t + 1)) (hC : CoreErr P 𝔗 (t + 1) r u ks core ζ) {u₀ v : E}
    {M : TKey V d → E →L[ℝ] E} (hv : ‖v‖ ≤ 1) (hM : ∀ κ, ‖M κ‖ ≤ 1) :
    |(mkObj r (t + 1) ks core).valT (t + 1) M u₀ v - hybH P 𝔗 (t + 1) r u ks core M u₀ v t| ≤
      ζ * hybL2 (hybC r (t + 1) ks core M u₀ t) := by
  have ht : t < t + 1 := Nat.lt_succ_self t
  have hD : ∀ t', t ≤ t' → ∀ w : Word d (t' + 1),
      hybProc P 𝔗 (toTM M 𝔗.k) t (hybU (u t) (hybC r (t + 1) ks core M u₀ t)) (t' + 1) w =
        tableStep P 𝔗 (toTM M 𝔗.k) (Fin.tail w) (w 0)
          (hybProc P 𝔗 (toTM M 𝔗.k) t (hybU (u t) (hybC r (t + 1) ks core M u₀ t)) t'
            (Fin.tail w)) := by
    intro t' ht' w
    rw [hybProc_succ P 𝔗 _ t _ ht']
    rfl
  have e := hyb_split_at P 𝔗 (toTM M 𝔗.k) v
    (hybProc P 𝔗 (toTM M 𝔗.k) t (hybU (u t) (hybC r (t + 1) ks core M u₀ t)))
    (Nat.le_succ t) hD
  rw [hybProc_succ P 𝔗 _ t _ le_rfl, hybProc_self] at e
  have hrow : ∀ w : Word d (t + 1), hybRow (t + 1) r u t ⟨0, hr⟩ w = 1 := fun w => by
    simp [hybRow]
  have hH : hybH P 𝔗 (t + 1) r u ks core M u₀ v t =
      ⟪v, ∑ w : Word d (t + 1), (lm P w * hybRow (t + 1) r u t ⟨0, hr⟩ w) •
        I4.stepF P 𝔗 (toTM M 𝔗.k) (hybU (u t) (hybC r (t + 1) ks core M u₀ t)) w⟫ := by
    unfold hybH
    rw [← e, inner_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [inner_smul_right, hrow, mul_one]
  rw [hyb_valT hr, hH, ← inner_sub_right, hyb_layer_diff P 𝔗 hK M u₀ ht ⟨0, hr⟩]
  have hL0 := hybL2_nonneg (hybC r (t + 1) ks core M u₀ t)
  calc _ ≤ ‖v‖ * ‖∑ κ ∈ (ks t).toFinset, ∑ i,
        ((core t κ ⟨0, hr⟩ i : ℝ) - exactCore P 𝔗 (t + 1) r u t κ ⟨0, hr⟩ i) •
          M κ (hybC r (t + 1) ks core M u₀ t i)‖ := abs_real_inner_le_norm _ _
    _ ≤ 1 * ((∑ κ ∈ (ks t).toFinset, ∑ i,
          |(core t κ ⟨0, hr⟩ i : ℝ) - exactCore P 𝔗 (t + 1) r u t κ ⟨0, hr⟩ i|) *
          hybL2 (hybC r (t + 1) ks core M u₀ t)) :=
        mul_le_mul hv (hyb_norm_keySum_le _ _ M hM _) (norm_nonneg _) zero_le_one
    _ ≤ ζ * hybL2 (hybC r (t + 1) ks core M u₀ t) := by
        rw [one_mul]
        refine mul_le_mul_of_nonneg_right (le_trans (Finset.sum_le_sum fun κ _ => ?_)
          (hyb_coreErr_fin P 𝔗 hK hC ht)) hL0
        exact Finset.single_le_sum (f := fun k => ∑ i,
          |(core t κ k i : ℝ) - exactCore P 𝔗 (t + 1) r u t κ k i|)
          (fun k _ => Finset.sum_nonneg fun i _ => abs_nonneg _) (Finset.mem_univ _)

omit [CompleteSpace E] in
theorem hybL2_zero {r h : ℕ} (hr : 1 ≤ r) (ks : ℕ → List (TKey V d))
    (core : ℕ → TKey V d → Matrix (Fin r) (Fin r) ℚ) (M : TKey V d → E →L[ℝ] E) (u₀ : E) :
    hybL2 (hybC r h ks core M u₀ 0) = ‖u₀‖ := by
  unfold hybL2
  rw [Finset.sum_eq_single (⟨0, hr⟩ : Fin r)]
  · rw [hybC_zero]
    simp [e0]
  · intro b _ hb
    have : b.val ≠ 0 := fun h0 => hb (Fin.ext h0)
    rw [hybC_zero]
    simp [e0, this]
  · simp

end HybChain

/-! ## 6. The node -/

section HybMain

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-- **Node CN-E (contact.md Theorem 10, whitened projected chain; generalizes `I4.chain_err`).**
Source: "Near-contractions `U_j : ℝ^{r_j} → L²(μ_j)` …, with `U_0` the identity on `ℝ = L²(μ_0)`
and `‖U_j‖ ≤ 1 + κ`. **(SUB)** For `1 ≤ j ≤ h−1` and all `Z`: `|⟨b_j, (1 − U_jU_j^*)Z⟩_{μ_j}| ≤
ε‖Z‖`. **(CORES)** … `Σ_κ ‖Ĉ_{j,κ} − U_j^*L_{j,κ}U_{j−1}‖ ≤ ζ` and `Σ_κ‖ê_κ − e_κ‖ ≤ ζ` …
*Conclusion.* For unit data `(u, v, M)` in a complete space,
`|o.valT h M u v − liveInt| ≤ ((h−1)(1+κ)(ε + ζ) + ζ)·((1+κ)² + ζ)^{h−1}`."  The frozen statement
(`CITNNodes.lean`, `CritFPTAS.CITN.hyb_error`), verbatim. -/
theorem hyb_error_proof (hd : 1 ≤ d) (P : DirectedProblem V d) (𝔗 : PublicTable V d) (h r : ℕ)
    (hr : 1 ≤ r) (u : (j : ℕ) → Fin r → Word d j → ℝ) (ks : ℕ → List (TKey V d))
    (core : ℕ → TKey V d → Matrix (Fin r) (Fin r) ℚ) (κ ε ζ : ℝ) (hκ : 0 ≤ κ) (hε : 0 ≤ ε)
    (hζ : 0 ≤ ζ) (hU0 : ∀ (k : Fin r) (w : Word d 0), u 0 k w = if k.val = 0 then 1 else 0)
    (hNC : ∀ j < h, NCAt P (u j) κ) (hSUB : ∀ j, 1 ≤ j → j < h → SubAt P 𝔗 h j (u j) ε)
    (hK : KeysOK P 𝔗 ks h) (hC : CoreErr P 𝔗 h r u ks core ζ) :
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (u₀ v : E)
      (M : TKey V d → E →L[ℝ] E), UnitData u₀ v M →
        |(mkObj r h ks core).valT h M u₀ v - I4.liveInt P 𝔗 h u₀ v M| ≤
          (((h - 1 : ℕ) : ℝ) * (1 + κ) * (ε + ζ) + ζ) * ((1 + κ) ^ 2 + ζ) ^ (h - 1) := by
  intro E _ _ _ u₀ v M hU
  obtain ⟨hu₀, hv, hM⟩ := hU
  rcases Nat.eq_zero_or_pos h with rfl | hpos
  · -- `h = 0`: both sides are `⟨v, u⟩` (the empty history is live)
    have hlive : I4.liveInt P 𝔗 0 u₀ v M = ⟪v, u₀⟫ := by
      unfold I4.liveInt readFn
      rw [Fintype.sum_unique]
      have hl : P.live (default : Word d 0) := rfl
      rw [if_pos hl]
      simp [mass, tableAgg]
    have hc0 : hybC r 0 ks core M u₀ 0 ⟨0, hr⟩ = u₀ := by
      rw [hybC_zero]; simp [e0]
    rw [hyb_valT hr, hlive, hc0, sub_self, abs_zero]
    simp only [Nat.zero_sub, Nat.cast_zero, zero_mul, zero_add, pow_zero, mul_one]
    exact hζ
  · obtain ⟨t₀, rfl⟩ : ∃ t₀, h = t₀ + 1 := ⟨h - 1, by omega⟩
    set A := (1 + κ) ^ 2 + ζ with hA
    have hA1 : 1 ≤ A := by nlinarith
    have hstep := fun t (ht : t + 1 < t₀ + 1) =>
      hyb_step P 𝔗 hd hκ hε hNC hSUB hK hC (u₀ := u₀) hv hM ht
    have hnorm : ∀ t, t ≤ t₀ → hybL2 (hybC r (t₀ + 1) ks core M u₀ t) ≤ A ^ t := by
      intro t
      induction t with
      | zero =>
        intro _
        rw [pow_zero, hybL2_zero hr]
        exact hu₀
      | succ t ih =>
        intro ht
        calc hybL2 (hybC r (t₀ + 1) ks core M u₀ (t + 1))
            ≤ A * hybL2 (hybC r (t₀ + 1) ks core M u₀ t) := (hstep t (by omega)).2
          _ ≤ A * A ^ t := mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity)
          _ = A ^ (t + 1) := by ring
    have hfirst := hyb_first P 𝔗 (h := t₀ + 1) hr hU0 ks core M u₀ v
    have hlast := hyb_last P 𝔗 hr hK hC hv hM (t := t₀) (u₀ := u₀)
    set H := hybH P 𝔗 (t₀ + 1) r u ks core M u₀ v with hH
    have htele : H 0 - H t₀ = ∑ s ∈ Finset.range t₀, (H s - H (s + 1)) :=
      (Finset.sum_range_sub' H t₀).symm
    rw [← hfirst, Nat.add_sub_cancel]
    have hsplit : (mkObj r (t₀ + 1) ks core).valT (t₀ + 1) M u₀ v - H 0 =
        ((mkObj r (t₀ + 1) ks core).valT (t₀ + 1) M u₀ v - H t₀) -
          ∑ s ∈ Finset.range t₀, (H s - H (s + 1)) := by
      rw [← htele]; ring
    rw [hsplit]
    have hκε : 0 ≤ (1 + κ) * (ε + ζ) := by
      have : 0 ≤ 1 + κ := by linarith
      positivity
    calc _ ≤ |(mkObj r (t₀ + 1) ks core).valT (t₀ + 1) M u₀ v - H t₀| +
          |∑ s ∈ Finset.range t₀, (H s - H (s + 1))| := abs_sub _ _
      _ ≤ ζ * A ^ t₀ + ∑ _s ∈ Finset.range t₀, (1 + κ) * (ε + ζ) * A ^ t₀ := by
        refine add_le_add (hlast.trans (mul_le_mul_of_nonneg_left (hnorm t₀ le_rfl) hζ))
          ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s hs => ?_))
        have hs' : s < t₀ := Finset.mem_range.1 hs
        refine (hstep s (by omega)).1.trans (mul_le_mul_of_nonneg_left ?_ hκε)
        exact (hnorm s hs'.le).trans (pow_le_pow_right₀ hA1 hs'.le)
      _ = ((t₀ : ℝ) * (1 + κ) * (ε + ζ) + ζ) * A ^ t₀ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

/-- **Node CN-E `hyb_error`**, as the frozen proposition. -/
theorem hyb_error : P_hyb_error := @hyb_error_proof

example : P_hyb_error := @hyb_error_proof

end HybMain

end CritFPTAS.CITN.N
