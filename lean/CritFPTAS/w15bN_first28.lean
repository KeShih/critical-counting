import CritFPTAS.WalksT2Stmts
import CritFPTAS.WalksT2Help

/-!
# WALKS-15 (T2), node (28): the first-moment bound for `sup_{t<T} Y(P_t)` (round w15b)

Frozen statement: `First28Stmt` at `lean/CritFPTAS/WalksT2Stmts.lean:165` (template `first28_node`
at `lean/CritFPTAS/WalksT2Sub.lean:78`). Proved here as `first28_proof`, with the verbatim type
`{d : ℕ} (hd : 2 ≤ d) (h26 : Ear26Stmt d) (hsq : OrdSqStmt d) : First28Stmt d` of the template
(its `may_assume` statements (26) and (27) are explicit hypotheses), and restated under the template
name as `first28_node`.

Source: `proof/walks.md` lines 279–297 (sha256 `f99aa840…`).

## Proof

Fix the stopped display `l = [X_{T-1}, …, X_0]` from the vertex start `a`. Rows are indexed by the
live suffixes `ρ = P_i` of `l` and the scales `r = 2^j`, `1 ≤ j < |V|`; write `x = X_i = head ρ`,
`f_{x,j} = G_{[r,2r)}(x,·)` (`w15bF28_f`, a windowed `gw`).

* **Ears as a suffix sum** (`w15bF28_earFwd_eq`). For a live prefix `σ₀ = P_t` and `ρ ⊑ σ₀`,
  `h_{i,r}(P_t) = earFwd = Σ_{ρ ⊏ σ ⊑ σ₀} K^{(t)}_{ρ,σ}` with `K^{(t)}_{ρ,σ} = earW σ₀ x (head σ) r`
  (group the ears by their last vertex, then index the later sites by their suffixes).
  Hence `Y(P_t) ≤ Σ_{ρ ⊑ σ₀} Σ_j h²/2^j` (`w15bF28_earY_le`).
* **Large rows** (`r ≥ 4` and `E_r(x) ≥ 3·2^{-r/4}`, which bounds the diagonal `diagJ_le`): there
  `‖f‖² ≤ A_r(x)² = E_r(x) + diag ≤ 2E_r(x)`, and `h ≤ Σ_{ρ ⊑ κ ⊑ l} f(head κ)` for every `t`.
* **Other rows**: order the square (`w15bF28_sq_order`), keep the earlier ear with its restriction
  through time `j` (`K^{(t)} ≤ K^{(j)}`) and bound the later one by `f`:
  `h² ≤ 2 Σ_{ρ ⊏ σ ⊑ l} K^{(j)}_{ρ,σ} Σ_{σ ⊑ κ ⊑ l} f(head κ)`; here `‖f‖² ≤ (96+4B)4^{-j}`.
* These row bounds do not depend on `t`, so `sup_{t<T} Y(P_t) ≤ Φ(l)` (`w15bF28_dom`).
* **Expectation of the large rows**: (27) `hsq`, Cauchy–Schwarz with `green_square_sum`, then
  `Σ_j E_r/r ≤ H` and REM-GREEN from the start with (14) `green_cycle_H_bound`: at most `4B·C₁₄`.
* **Expectation of the other rows**: after the swap of the three sums (`w15bF28_swap3`), REM-GREEN
  and Cauchy–Schwarz give `E[Σ_{κ ⊒ σ} f(head κ) | F_σ] ≤ √(B(96+4B))·2^{-j}`; (26) `h26` bounds
  `E Σ_{ρ ⊏ σ} K^{(j)}_{ρ,σ}` by `r` times the repeat probability (`w15bF28_count`, with
  `kraft_backs`); `Σ_j 2^{-j} ≤ 1`. Total at most `2√(B(96+4B))`.

So the constant is `C = 4·B·C₁₄ + 2√(B(96+4B))`, `B = max(B_{T1}, 0)`, chosen before the graph.

Hypotheses: exactly the two `may_assume` statements of the template, `Ear26Stmt d` ((26)) and
`OrdSqStmt d` ((27)), both frozen and both proved by their own nodes (`w15bN_ear26.lean`,
`w15bN_ordsq.lean`); no other hypothesis, no `sorry`. `2 ≤ d` is used by `green_square_sum`,
`green_cycle_H_bound` and `diagJ_le`; the degree bound by `diagJ_le`, `disp_nonneg`, `kraft_backs`
and the two hypotheses.

Reused (exact names): `Walks.green_square_sum` (Walks), `Walks.green_cycle_H_bound`
(WalksCycleFull), `Walks.rem_green`, `Walks.sufCls`, `Walks.mem_sufCls`, `Walks.sufCls_start`
(Walks15), `Walks.sum_disp_ext`, `Walks.live_of_suffix` (WalksDisp), `Walks.disp_nonneg`
(WalksPhiFacts), `Walks.kraft_backs` (WalksCycleD), `Walks.diagJ_le` (WalksCycleC),
`Walks.offJ`, `Walks.offJ_nonneg`, `Walks.A2`, `Walks.gJ`, `Walks.gw`, `Walks.gw_nonneg`,
`Walks.gw_le_green`, `Walks.Hc`, `Walks.Hc_nonneg`, `Walks.cycD_nonneg`, `Walks.sum_pfrom`,
`Walks.sum_le_of_inj`, `Walks.sum_suffix_eq`, `Walks.wd_nonneg` (WalksCycleA),
`Walks.getLastD_of_mem_pl` (WalksCycleB), `Walks.supPref_attained` (WalksT2Help),
`Walks.live_ne_nil` (WalksT4), `Walks.singleton_live` (WalksPorts), `Walks.liveWt_singleton`,
`Walks.greenFn_nonneg`, `Walks.liveWt_nonneg`, `Walks.mem_liveSet`; Mathlib
`Finset.sum_comm'`, `Finset.sum_mul_sq_le_sq_mul_sq`, `Real.abs_le_sqrt`,
`geom_sum_Ico_le_of_lt_one`, `Finset.card_le_card_of_injOn`, `List.suffix_of_suffix_length_le`,
`List.Nodup.getElem_inj_iff`.
-/

namespace CritFPTAS
namespace Walks
namespace W15b

open Finset

section first28

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {d : ℕ}

/-! ### Objects -/

/-- `f_{x,j}(y) = G_{[r,2r)}(x,y)`, `r = 2^j`: simple paths of length in `[2^j, 2^{j+1})`. -/
noncomputable def w15bF28_f (G : SimpleGraph V) [DecidableRel G.Adj] (d j : ℕ) (x y : V) : ℝ :=
  gw G d (fun L => 2 ^ j ≤ L ∧ L < 2 ^ (j + 1)) x y

/-- A large row (walks.md line 286): `r = 2^j ≥ 4` and the distinct-pair part `E_r(x)` dominates the
diagonal bound `3·2^{-2^{j-2}}` of `diagJ_le`. -/
def w15bF28_large (G : SimpleGraph V) [DecidableRel G.Adj] (d j : ℕ) (x : V) : Prop :=
  2 ≤ j ∧ 3 * (1 / 2 : ℝ) ^ (2 ^ (j - 2)) ≤ offJ G d j x

noncomputable instance (G : SimpleGraph V) [DecidableRel G.Adj] (d j : ℕ) (x : V) :
    Decidable (w15bF28_large G d j x) := by
  unfold w15bF28_large; infer_instance

/-- The live prefixes that are suffixes of `l`. -/
noncomputable def w15bF28_S (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) (l : List V) :
    Finset (List V) :=
  (liveSet G a).filter (fun σ => σ <:+ l)

/-- The live prefixes `σ` with `ρ ⊏ σ ⊑ l` (proper). -/
noncomputable def w15bF28_T (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) (l ρ : List V) :
    Finset (List V) :=
  (liveSet G a).filter (fun σ => σ <:+ l ∧ ρ <:+ σ ∧ σ ≠ ρ)

/-- The live prefixes `κ` with `σ ⊑ κ ⊑ l`. -/
noncomputable def w15bF28_U (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) (l σ : List V) :
    Finset (List V) :=
  (liveSet G a).filter (fun κ => κ <:+ l ∧ σ <:+ κ)

/-- `h_{i,r}(P_t)` as a suffix sum: `Σ_{ρ ⊏ σ ⊑ σ₀} K^{(t)}_{ρ,σ}`. -/
noncomputable def w15bF28_h (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (a : V)
    (σ₀ ρ : List V) (r : ℕ) : ℝ :=
  ∑ σ ∈ w15bF28_T G a σ₀ ρ, earW G d σ₀ (ρ.headD a) (σ.headD a) r

/-- The bound of the row `(ρ, j)` on the display `l`, valid for every live prefix of `l`. -/
noncomputable def w15bF28_RB (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (a : V)
    (l ρ : List V) (j : ℕ) : ℝ :=
  if w15bF28_large G d j (ρ.headD a) then
    (∑ κ ∈ w15bF28_U G a l ρ, w15bF28_f G d j (ρ.headD a) (κ.headD a)) ^ 2 / (2 : ℝ) ^ j
  else
    2 / (2 : ℝ) ^ j * ∑ σ ∈ w15bF28_T G a l ρ, earW G d σ (ρ.headD a) (σ.headD a) (2 ^ j) *
      ∑ κ ∈ w15bF28_U G a l σ, w15bF28_f G d j (ρ.headD a) (κ.headD a)

/-- The dominating functional `Φ(l) ≥ sup_{t<T} Y(P_t)`. -/
noncomputable def w15bF28_Phi (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (a : V)
    (l : List V) : ℝ :=
  ∑ ρ ∈ w15bF28_S G a l, ∑ j ∈ Ico 1 (Fintype.card V), w15bF28_RB G d a l ρ j

/-! ### Nonnegativity -/

lemma w15bF28_f_nonneg (j : ℕ) (x y : V) : 0 ≤ w15bF28_f G d j x y := gw_nonneg d _ x y

lemma w15bF28_earW_nonneg (P : List V) (x y : V) (r : ℕ) : 0 ≤ earW G d P x y r :=
  sum_nonneg fun _ _ => wd_nonneg d _

lemma w15bF28_earFwd_nonneg (P : List V) (i : ℕ) (x : V) (r : ℕ) : 0 ≤ earFwd G d P i x r :=
  sum_nonneg fun _ _ => wd_nonneg d _

lemma w15bF28_earY_nonneg (P : List V) : 0 ≤ earY G d P :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity

lemma w15bF28_RB_nonneg (a : V) (l ρ : List V) (j : ℕ) : 0 ≤ w15bF28_RB G d a l ρ j := by
  unfold w15bF28_RB
  split_ifs
  · positivity
  · refine mul_nonneg (by positivity) (sum_nonneg fun σ _ => mul_nonneg
      (w15bF28_earW_nonneg _ _ _ _) (sum_nonneg fun κ _ => w15bF28_f_nonneg _ _ _))

lemma w15bF28_Phi_nonneg (a : V) (l : List V) : 0 ≤ w15bF28_Phi G d a l :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => w15bF28_RB_nonneg a l _ _

/-! ### Elementary facts -/

/-- **Ordering the two indices in the square**: for a family totally preordered by `R`,
`(Σ w)² ≤ 2 Σ_i w_i Σ_{k : R i k} w_k`. -/
lemma w15bF28_sq_order {ι : Type*} (s : Finset ι) (R : ι → ι → Prop) [DecidableRel R]
    (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (htot : ∀ i ∈ s, ∀ k ∈ s, R i k ∨ R k i) :
    (∑ i ∈ s, w i) ^ 2 ≤ 2 * ∑ i ∈ s, w i * ∑ k ∈ s.filter (R i), w k := by
  have h1 : (∑ i ∈ s, w i) ^ 2 = ∑ i ∈ s, ∑ k ∈ s, w i * w k := by
    rw [sq, Finset.sum_mul_sum]
  have h2 : ∀ i ∈ s, ∀ k ∈ s, w i * w k ≤
      (if R i k then w i * w k else 0) + (if R k i then w i * w k else 0) := by
    intro i hi k hk
    have := mul_nonneg (hw i hi) (hw k hk)
    rcases htot i hi k hk with h | h
    · rw [if_pos h]; split_ifs <;> linarith
    · rw [if_pos h]; split_ifs <;> linarith
  have h3 : ∑ i ∈ s, ∑ k ∈ s, (if R k i then w i * w k else 0) =
      ∑ i ∈ s, ∑ k ∈ s, (if R i k then w i * w k else 0) := by
    rw [Finset.sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
    rw [mul_comm]
  have h4 : ∀ i ∈ s, ∑ k ∈ s, (if R i k then w i * w k else 0) =
      w i * ∑ k ∈ s.filter (R i), w k := by
    intro i _
    rw [Finset.sum_filter, Finset.mul_sum]
    refine sum_congr rfl fun k _ => ?_
    split_ifs <;> simp
  calc (∑ i ∈ s, w i) ^ 2 = ∑ i ∈ s, ∑ k ∈ s, w i * w k := h1
    _ ≤ ∑ i ∈ s, ∑ k ∈ s,
          ((if R i k then w i * w k else 0) + (if R k i then w i * w k else 0)) :=
        sum_le_sum fun i hi => sum_le_sum fun k hk => h2 i hi k hk
    _ = 2 * ∑ i ∈ s, w i * ∑ k ∈ s.filter (R i), w k := by
        simp only [Finset.sum_add_distrib]
        rw [h3, two_mul, sum_congr rfl h4]

omit [Fintype V] [DecidableEq V] in
/-- Two suffixes of one list are comparable. -/
lemma w15bF28_suffix_total {l ρ₁ ρ₂ : List V} (h₁ : ρ₁ <:+ l) (h₂ : ρ₂ <:+ l) :
    ρ₁ <:+ ρ₂ ∨ ρ₂ <:+ ρ₁ := by
  rcases le_total ρ₁.length ρ₂.length with h | h
  · exact Or.inl (List.suffix_of_suffix_length_le h₁ h₂ h)
  · exact Or.inr (List.suffix_of_suffix_length_le h₂ h₁ h)

omit [Fintype V] [DecidableEq V] in
/-- Suffixes of one list are determined by their length. -/
lemma w15bF28_suffix_len_inj {l ρ₁ ρ₂ : List V} (h₁ : ρ₁ <:+ l) (h₂ : ρ₂ <:+ l)
    (h : ρ₁.length = ρ₂.length) : ρ₁ = ρ₂ := by
  rw [List.suffix_iff_eq_drop] at h₁ h₂
  rw [h₁, h₂, h]

omit [Fintype V] [DecidableEq V] in
/-- Nonempty suffixes of a list without repetition are determined by their head. -/
lemma w15bF28_suffix_head_inj {a : V} {l ρ₁ ρ₂ : List V} (hl : l.Nodup) (h₁ : ρ₁ <:+ l)
    (h₂ : ρ₂ <:+ l) (hn₁ : ρ₁ ≠ []) (hn₂ : ρ₂ ≠ []) (hh : ρ₁.headD a = ρ₂.headD a) :
    ρ₁ = ρ₂ := by
  have hp₁ : 0 < ρ₁.length := List.length_pos_iff.2 hn₁
  have hp₂ : 0 < ρ₂.length := List.length_pos_iff.2 hn₂
  have hl₁ := h₁.length_le
  have hl₂ := h₂.length_le
  rw [List.suffix_iff_eq_drop] at h₁ h₂
  have hk₁ : l.length - ρ₁.length < l.length := by omega
  have hk₂ : l.length - ρ₂.length < l.length := by omega
  have e₁ : ρ₁.headD a = l[l.length - ρ₁.length] := by
    conv_lhs => rw [h₁, List.drop_eq_getElem_cons hk₁]
    rfl
  have e₂ : ρ₂.headD a = l[l.length - ρ₂.length] := by
    conv_lhs => rw [h₂, List.drop_eq_getElem_cons hk₂]
    rfl
  have hidx : l.length - ρ₁.length = l.length - ρ₂.length :=
    (List.Nodup.getElem_inj_iff hl).1 (e₁.symm.trans (hh.trans e₂))
  rw [h₁, h₂, hidx]

omit [Fintype V] [DecidableEq V] in
/-- The head of a proper nonempty suffix of `σ` lies in `σ.tail`. -/
lemma w15bF28_head_mem_tail {a : V} {ρ σ : List V} (hs : ρ <:+ σ) (hne : σ ≠ ρ) (hρ : ρ ≠ []) :
    ρ.headD a ∈ σ.tail := by
  obtain ⟨e, rfl⟩ := hs
  rcases e with _ | ⟨u, e⟩
  · exact absurd rfl hne
  · obtain ⟨x, ρ', rfl⟩ := List.exists_cons_of_ne_nil hρ
    simp

/-! ### Ears, windows and the large/small split -/

/-- An ear of length in `[r, 2r)`, `r = 2^j`, is a simple path counted by `f_{x,j}`. -/
lemma w15bF28_earW_le_f (P : List V) (x y : V) (j : ℕ) :
    earW G d P x y (2 ^ j) ≤ w15bF28_f G d j x y := by
  unfold earW w15bF28_f gw
  refine sum_le_sum_of_subset_of_nonneg (fun γ hγ => ?_) fun _ _ _ => wd_nonneg d _
  rw [mem_filter] at hγ ⊢
  refine ⟨hγ.1, ?_, ?_⟩
  · omega
  · rw [pow_succ]; omega

/-- Ears with interior off a longer prefix are ears with interior off a shorter one. -/
lemma w15bF28_earW_mono {P P' : List V} (h : P' <:+ P) (x y : V) (r : ℕ) :
    earW G d P x y r ≤ earW G d P' x y r := by
  unfold earW
  refine sum_le_sum_of_subset_of_nonneg (fun γ hγ => ?_) fun _ _ _ => wd_nonneg d _
  rw [mem_filter] at hγ ⊢
  exact ⟨hγ.1, hγ.2.1, hγ.2.2.1, hγ.2.2.2.1, fun z hz hzP => hγ.2.2.2.2 z hz (h.subset hzP)⟩

/-- `f_{x,j} ≤ G_{J_j}(x, ·)`: the window `[2^j, 2^{j+1})` lies in `J_j = [2^{j-2}, 2^{j+1}]`. -/
lemma w15bF28_f_le_gJ (j : ℕ) (x y : V) : w15bF28_f G d j x y ≤ gJ G d j x y := by
  unfold w15bF28_f gJ gw
  refine sum_le_sum_of_subset_of_nonneg (fun γ hγ => ?_) fun _ _ _ => wd_nonneg d _
  rw [mem_filter] at hγ ⊢
  refine ⟨hγ.1, le_trans (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le j 2)) hγ.2.1, ?_⟩
  exact hγ.2.2.le

/-- `‖f_{x,j}‖² ≤ A_r(x)² = E_r(x) + diag`. -/
lemma w15bF28_nrm_le_A2 (j : ℕ) (x : V) :
    ∑ y, w15bF28_f G d j x y ^ 2 ≤ offJ G d j x + diagJ G d j x := by
  have : offJ G d j x + diagJ G d j x = A2 G d j x := by unfold offJ; ring
  rw [this]
  unfold A2
  exact sum_le_sum fun y _ => pow_le_pow_left₀ (w15bF28_f_nonneg j x y) (w15bF28_f_le_gJ j x y) 2

/-- `‖f_{x,j}‖² ≤ B`. -/
lemma w15bF28_nrm_le_B {B : ℝ} (hB : ∀ x, ∑ y, greenFn G d x y ^ 2 ≤ B) (j : ℕ) (x : V) :
    ∑ y, w15bF28_f G d j x y ^ 2 ≤ B :=
  le_trans (sum_le_sum fun y _ => pow_le_pow_left₀ (w15bF28_f_nonneg j x y)
    (gw_le_green d _ x y) 2) (hB x)

/-- On a large row `‖f_{x,j}‖² ≤ 2 E_r(x)` (walks.md line 286). -/
lemma w15bF28_nrm_large (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {j : ℕ} {x : V}
    (hl : w15bF28_large G d j x) : ∑ y, w15bF28_f G d j x y ^ 2 ≤ 2 * offJ G d j x := by
  have h1 := w15bF28_nrm_le_A2 (G := G) (d := d) j x
  have h2 := diagJ_le (G := G) hd hdeg (j := j) x
  have h3 := hl.2
  linarith

lemma w15bF28_two_mul_le_pow (m : ℕ) : 2 * m ≤ 2 ^ m := by
  rcases m with _ | m
  · simp
  · rw [pow_succ]
    have := Nat.lt_two_pow_self (n := m)
    omega

/-- On the other rows (`j ≥ 1`) `‖f_{x,j}‖² ≤ (96 + 4B) 4^{-j}` (walks.md line 286: "The other rows
satisfy `‖f_{i,r}‖₂ ≤ C'_d d^{-r/2}`, allowing a change of the constant for `r = 2`"). -/
lemma w15bF28_nrm_small (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {B : ℝ}
    (hB : ∀ x, ∑ y, greenFn G d x y ^ 2 ≤ B) (hB0 : 0 ≤ B) {j : ℕ} (hj : 1 ≤ j) {x : V}
    (hs : ¬ w15bF28_large G d j x) :
    ∑ y, w15bF28_f G d j x y ^ 2 ≤ (96 + 4 * B) * (1 / 4 : ℝ) ^ j := by
  rcases Nat.lt_or_ge j 2 with hj2 | hj2
  · have hj1 : j = 1 := by omega
    subst hj1
    have := w15bF28_nrm_le_B (G := G) (d := d) hB 1 x
    norm_num
    linarith
  · have hoff : offJ G d j x < 3 * (1 / 2 : ℝ) ^ (2 ^ (j - 2)) := by
      by_contra h
      exact hs ⟨hj2, not_lt.1 h⟩
    have h1 := w15bF28_nrm_le_A2 (G := G) (d := d) j x
    have h2 := diagJ_le (G := G) hd hdeg (j := j) x
    have h3 : (1 / 2 : ℝ) ^ (2 ^ (j - 2)) ≤ (1 / 4 : ℝ) ^ (j - 2) := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, ← pow_mul]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (by have := w15bF28_two_mul_le_pow (j - 2); linarith)
    have h4 : (1 / 4 : ℝ) ^ (j - 2) = 16 * (1 / 4 : ℝ) ^ j := by
      conv_rhs => rw [show j = (j - 2) + 2 by omega, pow_add]
      ring
    have h5 : 0 ≤ (1 / 4 : ℝ) ^ j := by positivity
    nlinarith

/-- **Cauchy–Schwarz with the squared Green rows**: `Σ_y G(w,y) f(y) ≤ √(B ‖f‖²)`. -/
lemma w15bF28_cs {B : ℝ} (hB : ∀ x, ∑ y, greenFn G d x y ^ 2 ≤ B) (f : V → ℝ) (w : V) :
    ∑ y, greenFn G d w y * f y ≤ Real.sqrt (B * ∑ y, f y ^ 2) := by
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq univ (fun y => greenFn G d w y) f
  have h2 : (∑ y, greenFn G d w y ^ 2) * ∑ y, f y ^ 2 ≤ B * ∑ y, f y ^ 2 :=
    mul_le_mul_of_nonneg_right (hB w) (sum_nonneg fun _ _ => sq_nonneg _)
  exact le_trans (le_abs_self _) (Real.abs_le_sqrt (h1.trans h2))

/-! ### The ears of a row as a suffix sum, and the domination of `sup_t Y(P_t)` -/

/-- **Ears as a suffix sum** (walks.md line 263: `h_{i,r}(P_t) = Σ_{i<j≤t} K^{(t)}_{ij,r}`): for a live
prefix `σ₀ = P_t` and a suffix `ρ = P_i` of it, the row entry of `earY σ₀.reverse` at `i = |ρ| - 1`
is the sum over the later sites `σ = P_j` of the ears from `X_i` to `X_j` with interior off `P_t`. -/
lemma w15bF28_earFwd_eq {a : V} {σ₀ ρ : List V} (hσ₀ : IsLive G a σ₀) (hρ : ρ <:+ σ₀)
    (hρne : ρ ≠ []) (r : ℕ) :
    earFwd G d σ₀.reverse (ρ.length - 1) (ρ.headD a) r = w15bF28_h G d a σ₀ ρ r := by
  obtain ⟨e, rfl⟩ := hρ
  set x := ρ.headD a with hx
  have hD : (e ++ ρ).reverse.drop (ρ.length - 1 + 1) = e.reverse := by
    have h : ρ.length - 1 + 1 = ρ.reverse.length := by
      rw [List.length_reverse]; have := List.length_pos_iff.2 hρne; omega
    rw [h, List.reverse_append, List.drop_left' rfl]
  have step1 : earFwd G d (e ++ ρ).reverse (ρ.length - 1) x r =
      ∑ y, if y ∈ e then earW G d (e ++ ρ) x y r else 0 := by
    unfold earFwd
    rw [Finset.sum_filter, sum_pfrom]
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold earW
    by_cases hy : y ∈ e
    · rw [if_pos hy, Finset.sum_filter]
      refine Finset.sum_congr rfl fun γ hγ => ?_
      have hlast : γ.getLastD x = y := getLastD_of_mem_pl hγ
      rw [hD, hlast]
      simp only [List.mem_reverse, hy, true_and]
    · rw [if_neg hy]
      refine Finset.sum_eq_zero fun γ hγ => ?_
      have hlast : γ.getLastD x = y := getLastD_of_mem_pl hγ
      rw [hD, hlast, if_neg]
      simp [List.mem_reverse, hy]
  rw [step1, ← Finset.sum_filter]
  unfold w15bF28_h
  symm
  have hnd : (e ++ ρ).Nodup := hσ₀.2.1
  refine Finset.sum_bij (fun σ _ => σ.headD a) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro σ hσ
    unfold w15bF28_T at hσ
    rw [mem_filter, mem_liveSet] at hσ
    obtain ⟨hσl, hσs, hρσ, hne⟩ := hσ
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    obtain ⟨e₁, rfl⟩ := hρσ
    rcases e₁ with _ | ⟨u, e₁⟩
    · exact absurd rfl hne
    · have hu : u ∉ ρ := by
        have h := hσl.2.1
        rw [List.cons_append, List.nodup_cons] at h
        intro hu; exact h.1 (List.mem_append_right _ hu)
      have hue : u ∈ e ++ ρ := hσs.subset (by simp)
      rcases List.mem_append.1 hue with h | h
      · simpa using h
      · exact absurd h hu
  · intro σ₁ hσ₁ σ₂ hσ₂ h
    unfold w15bF28_T at hσ₁ hσ₂
    rw [mem_filter, mem_liveSet] at hσ₁ hσ₂
    exact w15bF28_suffix_head_inj hnd hσ₁.2.1 hσ₂.2.1 (live_ne_nil hσ₁.1) (live_ne_nil hσ₂.1) h
  · intro y hy
    rw [mem_filter] at hy
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hy.2
    have hdrop : (e ++ ρ).drop k = e.drop k ++ ρ := List.drop_append_of_le_length hk.le
    have hsuf : e.drop k ++ ρ <:+ e ++ ρ := by rw [← hdrop]; exact List.drop_suffix _ _
    have hne' : e.drop k ++ ρ ≠ [] := by simp [hρne]
    refine ⟨e.drop k ++ ρ, ?_, ?_⟩
    · unfold w15bF28_T
      rw [mem_filter, mem_liveSet]
      refine ⟨live_of_suffix hσ₀ hsuf hne', hsuf, List.suffix_append _ _, ?_⟩
      intro h
      have := congrArg List.length h
      simp only [List.length_append, List.length_drop] at this
      omega
    · show (e.drop k ++ ρ).headD a = e[k]
      rw [List.drop_eq_getElem_cons hk]
      rfl

/-- `Y(P_t) ≤ Σ_{ρ ⊑ P_t} Σ_j h_{ρ,2^j}(P_t)² / 2^j` (in fact equality: the rows of `earY` are
indexed by the suffixes of the display). -/
lemma w15bF28_earY_le {a : V} {σ₀ : List V} (hσ₀ : IsLive G a σ₀) :
    earY G d σ₀.reverse ≤ ∑ ρ ∈ w15bF28_S G a σ₀, ∑ j ∈ Ico 1 (Fintype.card V),
      w15bF28_h G d a σ₀ ρ (2 ^ j) ^ 2 / (2 : ℝ) ^ j := by
  unfold earY
  refine sum_le_of_inj (fun i : Fin σ₀.reverse.length => σ₀.drop (σ₀.length - 1 - i)) ?_ ?_ ?_ ?_
  · intro ρ _; exact sum_nonneg fun j _ => by positivity
  · intro i _
    have hi : (i : ℕ) < σ₀.length := by simpa using i.2
    unfold w15bF28_S
    rw [mem_filter, mem_liveSet]
    refine ⟨live_of_suffix hσ₀ (List.drop_suffix _ _) ?_, List.drop_suffix _ _⟩
    intro h
    have := congrArg List.length h
    simp only [List.length_drop, List.length_nil] at this
    omega
  · intro i _ i' _ h
    have := congrArg List.length h
    simp only [List.length_drop] at this
    have hi : (i : ℕ) < σ₀.length := by simpa using i.2
    have hi' : (i' : ℕ) < σ₀.length := by simpa using i'.2
    exact Fin.ext (by omega)
  · intro i _
    have hi : (i : ℕ) < σ₀.length := by simpa using i.2
    have hne : σ₀.drop (σ₀.length - 1 - i) ≠ [] := by
      intro h
      have := congrArg List.length h
      simp only [List.length_drop, List.length_nil] at this
      omega
    have hlen : (σ₀.drop (σ₀.length - 1 - i)).length - 1 = i := by
      simp only [List.length_drop]; omega
    have hhead : (σ₀.drop (σ₀.length - 1 - i)).headD a = σ₀.reverse.get i := by
      rw [List.drop_eq_getElem_cons (by omega), List.get_eq_getElem, List.getElem_reverse]
      rfl
    refine le_of_eq (sum_congr rfl fun j _ => ?_)
    have key := w15bF28_earFwd_eq (G := G) (d := d) hσ₀ (List.drop_suffix _ _) hne (2 ^ j)
    rw [← key, hlen, hhead]

/-- **The row bound** (walks.md lines 288–292): for a live prefix `σ₀ = P_t` of the display `l` and
a row `ρ = P_i ⊑ σ₀`, `h_{ρ,2^j}(P_t)² / 2^j ≤ RB(l, ρ, j)`, uniformly in `t`. -/
lemma w15bF28_row_le {a : V} {l σ₀ ρ : List V} (hσl : σ₀ <:+ l) (j : ℕ) :
    w15bF28_h G d a σ₀ ρ (2 ^ j) ^ 2 / (2 : ℝ) ^ j ≤ w15bF28_RB G d a l ρ j := by
  set x := ρ.headD a with hx
  have hh0 : 0 ≤ w15bF28_h G d a σ₀ ρ (2 ^ j) :=
    sum_nonneg fun _ _ => w15bF28_earW_nonneg _ _ _ _
  have hTsub : w15bF28_T G a σ₀ ρ ⊆ w15bF28_T G a l ρ := by
    intro σ hσ
    unfold w15bF28_T at hσ ⊢
    rw [mem_filter] at hσ ⊢
    exact ⟨hσ.1, hσ.2.1.trans hσl, hσ.2.2⟩
  unfold w15bF28_RB
  split_ifs with hlarge
  · -- large row: `h ≤ Σ_{ρ ⊑ κ ⊑ l} f(head κ)`
    have h1 : w15bF28_h G d a σ₀ ρ (2 ^ j) ≤
        ∑ κ ∈ w15bF28_U G a l ρ, w15bF28_f G d j x (κ.headD a) := by
      unfold w15bF28_h
      refine le_trans (sum_le_sum fun σ _ => w15bF28_earW_le_f σ₀ x _ j) ?_
      refine sum_le_sum_of_subset_of_nonneg (fun σ hσ => ?_)
        fun _ _ _ => w15bF28_f_nonneg _ _ _
      unfold w15bF28_T at hσ
      unfold w15bF28_U
      rw [mem_filter] at hσ ⊢
      exact ⟨hσ.1, hσ.2.1.trans hσl, hσ.2.2.1⟩
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hh0 h1 2) (by positivity)
  · -- other rows: order the square, keep the earlier ear, bound the later one by `f`
    have hord := w15bF28_sq_order (w15bF28_T G a σ₀ ρ) (fun σ κ => σ <:+ κ)
      (fun σ => earW G d σ₀ x (σ.headD a) (2 ^ j))
      (fun _ _ => w15bF28_earW_nonneg _ _ _ _) (fun σ hσ κ hκ => by
        unfold w15bF28_T at hσ hκ
        rw [mem_filter] at hσ hκ
        exact w15bF28_suffix_total hσ.2.1 hκ.2.1)
    have h2 : ∑ σ ∈ w15bF28_T G a σ₀ ρ, earW G d σ₀ x (σ.headD a) (2 ^ j) *
          ∑ κ ∈ (w15bF28_T G a σ₀ ρ).filter (fun κ => σ <:+ κ),
            earW G d σ₀ x (κ.headD a) (2 ^ j) ≤
        ∑ σ ∈ w15bF28_T G a l ρ, earW G d σ x (σ.headD a) (2 ^ j) *
          ∑ κ ∈ w15bF28_U G a l σ, w15bF28_f G d j x (κ.headD a) := by
      refine le_trans (sum_le_sum fun σ hσ => ?_) (sum_le_sum_of_subset_of_nonneg hTsub
        fun σ _ _ => mul_nonneg (w15bF28_earW_nonneg _ _ _ _)
          (sum_nonneg fun _ _ => w15bF28_f_nonneg _ _ _))
      have hσ' := hσ
      unfold w15bF28_T at hσ'
      rw [mem_filter] at hσ'
      refine mul_le_mul (w15bF28_earW_mono hσ'.2.1 _ _ _) ?_
        (sum_nonneg fun _ _ => w15bF28_earW_nonneg _ _ _ _) (w15bF28_earW_nonneg _ _ _ _)
      refine le_trans (sum_le_sum fun κ _ => w15bF28_earW_le_f σ₀ x _ j) ?_
      refine sum_le_sum_of_subset_of_nonneg (fun κ hκ => ?_)
        fun _ _ _ => w15bF28_f_nonneg _ _ _
      rw [mem_filter] at hκ
      have hκ' := hκ.1
      unfold w15bF28_T at hκ'
      unfold w15bF28_U
      rw [mem_filter] at hκ' ⊢
      exact ⟨hκ'.1, hκ'.2.1.trans hσl, hκ.2⟩
    have h3 : w15bF28_h G d a σ₀ ρ (2 ^ j) ^ 2 ≤
        2 * ∑ σ ∈ w15bF28_T G a l ρ, earW G d σ x (σ.headD a) (2 ^ j) *
          ∑ κ ∈ w15bF28_U G a l σ, w15bF28_f G d j x (κ.headD a) := by
      unfold w15bF28_h
      linarith
    calc w15bF28_h G d a σ₀ ρ (2 ^ j) ^ 2 / (2 : ℝ) ^ j
        ≤ (2 * ∑ σ ∈ w15bF28_T G a l ρ, earW G d σ x (σ.headD a) (2 ^ j) *
          ∑ κ ∈ w15bF28_U G a l σ, w15bF28_f G d j x (κ.headD a)) / (2 : ℝ) ^ j :=
          div_le_div_of_nonneg_right h3 (by positivity)
      _ = _ := by ring

/-- **Domination** (walks.md line 292: "The following quantity dominates their contribution
simultaneously for all `t`"): `sup_{t<T} Y(P_t) ≤ Φ(l)` on every display. -/
lemma w15bF28_dom {a : V} {l : List V} (hl : l ∈ liveSet G a) :
    supPref (fun σ => earY G d σ.reverse) l ≤ w15bF28_Phi G d a l := by
  have hll := (mem_liveSet G).1 hl
  obtain ⟨σ₀, hσl, hne, he⟩ := supPref_attained (fun σ => w15bF28_earY_nonneg (G := G) (d := d)
    σ.reverse) l (live_ne_nil hll)
  rw [he]
  have hσ₀ : IsLive G a σ₀ := live_of_suffix hll hσl hne
  refine (w15bF28_earY_le hσ₀).trans ?_
  unfold w15bF28_Phi
  refine le_trans (sum_le_sum fun ρ _ => sum_le_sum fun j _ => w15bF28_row_le hσl j)
    (sum_le_sum_of_subset_of_nonneg (fun ρ hρ => ?_)
      fun ρ _ _ => sum_nonneg fun j _ => w15bF28_RB_nonneg a l ρ j)
  · unfold w15bF28_S at hρ ⊢
    rw [mem_filter] at hρ ⊢
    exact ⟨hρ.1, hρ.2.trans hσl⟩

/-! ### Expectations -/

omit [Fintype V] [DecidableEq V] in
lemma w15bF28_pathSum_take (g : V → ℝ) (a : V) (l : List V) :
    ∀ m : ℕ, m ≤ l.length → pathSum g (l.take m) = ∑ k ∈ range m, g (l.getD k a)
  | 0, _ => by simp [pathSum]
  | m + 1, h => by
    have hgd : l.getD m a = l[m] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      rfl
    rw [List.take_add_one, sum_range_succ, ← w15bF28_pathSum_take g a l m (by omega),
      List.getElem?_eq_getElem (by omega), hgd]
    simp only [pathSum, List.map_append, List.sum_append, Option.toList_some, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero]

/-- On a display `l ⊒ ρ`, the suffix sum over `ρ ⊑ κ ⊑ l` is the path sum over the vertices of
`l` from the current vertex of `ρ` on (the form of (27)). -/
lemma w15bF28_U_eq {a : V} {l ρ : List V} (hl : IsLive G a l) (hρ : ρ <:+ l) (hρne : ρ ≠ [])
    (g : V → ℝ) :
    ∑ κ ∈ w15bF28_U G a l ρ, g (κ.headD a) = pathSum g (l.take (l.length + 1 - ρ.length)) := by
  have hρl := hρ.length_le
  have hρp : 0 < ρ.length := List.length_pos_iff.2 hρne
  have hU : w15bF28_U G a l ρ =
      ((liveSet G a).filter (fun κ => κ <:+ l)).filter (fun κ => ρ <:+ κ) := by
    unfold w15bF28_U; rw [Finset.filter_filter]
  rw [hU, Finset.sum_filter]
  have e1 : ∀ κ ∈ (liveSet G a).filter (fun κ => κ <:+ l),
      (if ρ <:+ κ then g (κ.headD a) else 0) =
        if l.length - κ.length < l.length + 1 - ρ.length then g (κ.headD a) else 0 := by
    intro κ hκ
    rw [mem_filter] at hκ
    have hκl := hκ.2.length_le
    have hiff : ρ <:+ κ ↔ l.length - κ.length < l.length + 1 - ρ.length := by
      constructor
      · intro h; have := h.length_le; omega
      · intro h; exact List.suffix_of_suffix_length_le hρ hκ.2 (by omega)
    by_cases h : ρ <:+ κ
    · rw [if_pos h, if_pos (hiff.1 h)]
    · rw [if_neg h, if_neg (fun h' => h (hiff.2 h'))]
  rw [sum_congr rfl e1,
    sum_suffix_eq a hl (fun k v => if k < l.length + 1 - ρ.length then g v else 0),
    Finset.sum_ite, Finset.sum_const_zero, add_zero,
    w15bF28_pathSum_take g a l _ (by omega)]
  congr 1
  ext k
  simp only [mem_filter, mem_range]
  omega

/-- Swapping the display with the rows: `E Φ = Σ_ρ Σ_j Σ_{l ⊒ ρ} Pr(P = l) RB(l, ρ, j)`. -/
lemma w15bF28_swap1 (a : V) :
    ∑ l ∈ liveSet G a, disp G d l * w15bF28_Phi G d a l =
      ∑ ρ ∈ liveSet G a, ∑ j ∈ Ico 1 (Fintype.card V),
        ∑ l ∈ sufCls G a ρ, disp G d l * w15bF28_RB G d a l ρ j := by
  unfold w15bF28_Phi w15bF28_S
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm' (t' := liveSet G a) (s' := fun ρ => sufCls G a ρ)]
  · exact sum_congr rfl fun ρ _ => Finset.sum_comm
  · intro l ρ
    simp only [mem_filter, sufCls]
    constructor
    · rintro ⟨hl, hρ, hs⟩; exact ⟨⟨hl, hs⟩, hρ⟩
    · rintro ⟨⟨hl, hs⟩, hρ⟩; exact ⟨hl, hρ, hs⟩

/-- Swapping the three sums of a small row: the display `l`, the later site `σ = P_j`, the
current vertex `κ = P_k`, `ρ ⊏ σ ⊑ κ ⊑ l`; the inner display sum is `Pr(P ⊒ κ) = π(κ)`. -/
lemma w15bF28_swap3 (a : V) (ρ : List V) (e g : List V → ℝ) :
    ∑ l ∈ sufCls G a ρ, disp G d l *
        ∑ σ ∈ w15bF28_T G a l ρ, e σ * ∑ κ ∈ w15bF28_U G a l σ, g κ =
      ∑ σ ∈ (sufCls G a ρ).filter (fun σ => σ ≠ ρ),
        e σ * ∑ κ ∈ sufCls G a σ, liveWt d κ * g κ := by
  calc ∑ l ∈ sufCls G a ρ, disp G d l *
        ∑ σ ∈ w15bF28_T G a l ρ, e σ * ∑ κ ∈ w15bF28_U G a l σ, g κ
      = ∑ l ∈ sufCls G a ρ, ∑ σ ∈ w15bF28_T G a l ρ, ∑ κ ∈ w15bF28_U G a l σ,
          disp G d l * e σ * g κ := by
        refine sum_congr rfl fun l _ => ?_
        rw [Finset.mul_sum]
        refine sum_congr rfl fun σ _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact sum_congr rfl fun κ _ => by ring
    _ = ∑ σ ∈ (sufCls G a ρ).filter (fun σ => σ ≠ ρ), ∑ l ∈ sufCls G a σ,
          ∑ κ ∈ w15bF28_U G a l σ, disp G d l * e σ * g κ := by
        refine Finset.sum_comm' fun l σ => ?_
        simp only [sufCls, w15bF28_T, mem_filter]
        constructor
        · rintro ⟨⟨hl, hρl⟩, hσ, hσl, hρσ, hne⟩
          exact ⟨⟨hl, hσl⟩, ⟨hσ, hρσ⟩, hne⟩
        · rintro ⟨⟨hl, hσl⟩, ⟨hσ, hρσ⟩, hne⟩
          exact ⟨⟨hl, hρσ.trans hσl⟩, hσ, hσl, hρσ, hne⟩
    _ = ∑ σ ∈ (sufCls G a ρ).filter (fun σ => σ ≠ ρ), ∑ κ ∈ sufCls G a σ,
          ∑ l ∈ sufCls G a κ, disp G d l * e σ * g κ := by
        refine sum_congr rfl fun σ _ => Finset.sum_comm' fun l κ => ?_
        simp only [sufCls, w15bF28_U, mem_filter]
        constructor
        · rintro ⟨⟨hl, hσl⟩, hκ, hκl, hσκ⟩
          exact ⟨⟨hl, hκl⟩, hκ, hσκ⟩
        · rintro ⟨⟨hl, hκl⟩, hκ, hσκ⟩
          exact ⟨⟨hl, hσκ.trans hκl⟩, hκ, hκl, hσκ⟩
    _ = _ := by
        refine sum_congr rfl fun σ _ => ?_
        rw [Finset.mul_sum]
        refine sum_congr rfl fun κ hκ => ?_
        have hκl : IsLive G a κ := (mem_liveSet G).1 (mem_sufCls.1 hκ).1
        have hD : ∑ l ∈ sufCls G a κ, disp G d l = liveWt d κ := sum_disp_ext a κ hκl
        rw [← hD, Finset.sum_mul, Finset.mul_sum]
        exact sum_congr rfl fun l _ => by ring

/-- **Large rows in expectation** (walks.md line 290: "Equations (27) and (14) give bounded
expected total squared cost with weights `1/r`"): `E[RB] ≤ 4B π(ρ) E_r(x)/r` from the prefix `ρ`. -/
lemma w15bF28_large_E (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (hsq : OrdSqStmt d)
    {B : ℝ} (hB : ∀ x, ∑ y, greenFn G d x y ^ 2 ≤ B) (hB0 : 0 ≤ B) {a : V} {ρ : List V}
    (hρ : ρ ∈ liveSet G a) {j : ℕ} (hl : w15bF28_large G d j (ρ.headD a)) :
    ∑ l ∈ sufCls G a ρ, disp G d l * w15bF28_RB G d a l ρ j ≤
      4 * B * liveWt d ρ * offJ G d j (ρ.headD a) / (2 : ℝ) ^ j := by
  set x := ρ.headD a with hx
  set g : V → ℝ := w15bF28_f G d j x with hg
  have hg0 : ∀ v, 0 ≤ g v := fun v => w15bF28_f_nonneg j x v
  have hρl := (mem_liveSet G).1 hρ
  have hL0 := liveWt_nonneg d ρ
  have e : ∀ l ∈ sufCls G a ρ, disp G d l * w15bF28_RB G d a l ρ j =
      disp G d l * (pathSum g (l.take (l.length + 1 - ρ.length))) ^ 2 / (2 : ℝ) ^ j := by
    intro l hlS
    have hl' := mem_sufCls.1 hlS
    unfold w15bF28_RB
    rw [if_pos (show w15bF28_large G d j (ρ.headD a) from hl),
      w15bF28_U_eq ((mem_liveSet G).1 hl'.1) hl'.2 (live_ne_nil hρl) g]
    ring
  rw [sum_congr rfl e, ← Finset.sum_div]
  have hOS := hsq V G hdeg a g hg0 ρ hρ
  set nrm := ∑ y, g y ^ 2 with hnrm
  have hnrm0 : 0 ≤ nrm := sum_nonneg fun _ _ => sq_nonneg _
  set s := Real.sqrt (B * nrm) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hcs : ∀ w, ∑ y, greenFn G d w y * g y ≤ s := fun w => w15bF28_cs hB g w
  have hGG : ∑ z, greenFn G d x z * g z * ∑ y, greenFn G d z y * g y ≤ B * nrm := by
    calc ∑ z, greenFn G d x z * g z * ∑ y, greenFn G d z y * g y
        ≤ ∑ z, greenFn G d x z * g z * s :=
          sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hcs z)
            (mul_nonneg (greenFn_nonneg G d _ _) (hg0 z))
      _ = s * ∑ z, greenFn G d x z * g z := by
          rw [Finset.mul_sum]
          exact sum_congr rfl fun z _ => by ring
      _ ≤ s * s := mul_le_mul_of_nonneg_left (hcs x) hs0
      _ = B * nrm := Real.mul_self_sqrt (mul_nonneg hB0 hnrm0)
  have hlarge := w15bF28_nrm_large (G := G) (d := d) hd hdeg hl
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  calc ∑ l ∈ sufCls G a ρ, disp G d l * pathSum g (l.take (l.length + 1 - ρ.length)) ^ 2
      ≤ 2 * liveWt d ρ * ∑ z, greenFn G d (ρ.headD a) z * g z * ∑ y, greenFn G d z y * g y :=
        hOS
    _ ≤ 2 * liveWt d ρ * (B * nrm) :=
        mul_le_mul_of_nonneg_left hGG (mul_nonneg (by norm_num) hL0)
    _ ≤ 2 * liveWt d ρ * (B * (2 * offJ G d j x)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlarge hB0)
          (mul_nonneg (by norm_num) hL0)
    _ = 4 * B * liveWt d ρ * offJ G d j x := by ring

/-- **Small rows in expectation** (walks.md lines 293–296: "Conditionally at `j` the final sum has
expectation at most `C_d d^{-r/2}`"). -/
lemma w15bF28_small_E (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {B : ℝ}
    (hB : ∀ x, ∑ y, greenFn G d x y ^ 2 ≤ B) (hB0 : 0 ≤ B) {a : V} {ρ : List V}
    {j : ℕ} (hj : 1 ≤ j) (hs : ¬ w15bF28_large G d j (ρ.headD a)) :
    ∑ l ∈ sufCls G a ρ, disp G d l * w15bF28_RB G d a l ρ j ≤
      2 * Real.sqrt (B * (96 + 4 * B)) * (1 / 4 : ℝ) ^ j *
        ∑ σ ∈ (sufCls G a ρ).filter (fun σ => σ ≠ ρ),
          liveWt d σ * earW G d σ (ρ.headD a) (σ.headD a) (2 ^ j) := by
  have hd1 : 1 ≤ d := by omega
  set x := ρ.headD a with hx
  set g : V → ℝ := w15bF28_f G d j x with hg
  have hg0 : ∀ v, 0 ≤ g v := fun v => w15bF28_f_nonneg j x v
  set M := Real.sqrt (B * (96 + 4 * B)) with hM
  have hM0 : 0 ≤ M := Real.sqrt_nonneg _
  -- the conditional expectation of the later sum, from every current vertex
  have hcond : ∀ w, ∑ v, greenFn G d w v * g v ≤ M * (1 / 2 : ℝ) ^ j := by
    intro w
    refine (w15bF28_cs hB g w).trans ?_
    have hn := w15bF28_nrm_small (G := G) (d := d) hd hdeg hB hB0 hj hs
    have h1 : B * ∑ y, g y ^ 2 ≤ B * (96 + 4 * B) * ((1 / 2 : ℝ) ^ j) ^ 2 := by
      rw [mul_assoc, show ((1 / 2 : ℝ) ^ j) ^ 2 = (1 / 4 : ℝ) ^ j by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num]
      exact mul_le_mul_of_nonneg_left hn hB0
    calc Real.sqrt (B * ∑ y, g y ^ 2) ≤ Real.sqrt (B * (96 + 4 * B) * ((1 / 2 : ℝ) ^ j) ^ 2) :=
          Real.sqrt_le_sqrt h1
      _ = M * (1 / 2 : ℝ) ^ j := by
          rw [Real.sqrt_mul (mul_nonneg hB0 (by linarith)), Real.sqrt_sq (by positivity)]
  have e : ∀ l ∈ sufCls G a ρ, disp G d l * w15bF28_RB G d a l ρ j =
      2 / (2 : ℝ) ^ j * (disp G d l * ∑ σ ∈ w15bF28_T G a l ρ,
        earW G d σ x (σ.headD a) (2 ^ j) * ∑ κ ∈ w15bF28_U G a l σ, g (κ.headD a)) := by
    intro l _
    unfold w15bF28_RB
    rw [if_neg hs]
    ring
  rw [sum_congr rfl e, ← Finset.mul_sum,
    w15bF28_swap3 a ρ (fun σ => earW G d σ x (σ.headD a) (2 ^ j)) (fun κ => g (κ.headD a))]
  have h2 : ∀ σ ∈ (sufCls G a ρ).filter (fun σ => σ ≠ ρ),
      earW G d σ x (σ.headD a) (2 ^ j) * ∑ κ ∈ sufCls G a σ, liveWt d κ * g (κ.headD a) ≤
        M * (1 / 2 : ℝ) ^ j * (liveWt d σ * earW G d σ x (σ.headD a) (2 ^ j)) := by
    intro σ hσ
    have hσL := (mem_sufCls.1 (mem_filter.1 hσ).1).1
    have hr := rem_green hd1 a g hg0 hσL
    have h0 := w15bF28_earW_nonneg (G := G) (d := d) σ x (σ.headD a) (2 ^ j)
    calc earW G d σ x (σ.headD a) (2 ^ j) * ∑ κ ∈ sufCls G a σ, liveWt d κ * g (κ.headD a)
        ≤ earW G d σ x (σ.headD a) (2 ^ j) *
            (liveWt d σ * ∑ v, greenFn G d (σ.headD a) v * g v) :=
          mul_le_mul_of_nonneg_left hr h0
      _ ≤ earW G d σ x (σ.headD a) (2 ^ j) * (liveWt d σ * (M * (1 / 2 : ℝ) ^ j)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hcond _) (liveWt_nonneg d σ)) h0
      _ = M * (1 / 2 : ℝ) ^ j * (liveWt d σ * earW G d σ x (σ.headD a) (2 ^ j)) := by ring
  have hfac : 2 / (2 : ℝ) ^ j * (M * (1 / 2 : ℝ) ^ j) = 2 * M * (1 / 4 : ℝ) ^ j := by
    rw [show (1 / 4 : ℝ) ^ j = (1 / 2 : ℝ) ^ j * (1 / 2 : ℝ) ^ j by rw [← mul_pow]; norm_num,
      div_eq_mul_one_div 2 ((2 : ℝ) ^ j), ← one_div_pow]
    ring
  calc 2 / (2 : ℝ) ^ j * ∑ σ ∈ (sufCls G a ρ).filter (fun σ => σ ≠ ρ),
        earW G d σ x (σ.headD a) (2 ^ j) * ∑ κ ∈ sufCls G a σ, liveWt d κ * g (κ.headD a)
      ≤ 2 / (2 : ℝ) ^ j * ∑ σ ∈ (sufCls G a ρ).filter (fun σ => σ ≠ ρ),
          M * (1 / 2 : ℝ) ^ j * (liveWt d σ * earW G d σ x (σ.headD a) (2 ^ j)) :=
        mul_le_mul_of_nonneg_left (sum_le_sum h2) (by positivity)
    _ = 2 * M * (1 / 4 : ℝ) ^ j * ∑ σ ∈ (sufCls G a ρ).filter (fun σ => σ ≠ ρ),
          liveWt d σ * earW G d σ x (σ.headD a) (2 ^ j) := by
        rw [← Finset.mul_sum, ← mul_assoc, hfac]

/-- **The ear count** (walks.md line 295: "For each `r`, (26) bounds the expected sum over
`i<j<T` of `K^{(j)}_{ij,r}` by `r`, since at most `r` indices satisfy `r ≤ T−j < 2r`"):
`Σ_{ρ ⊏ σ} π(σ) K^{(j)}_{ρ,σ,r} ≤ r`. -/
lemma w15bF28_count (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (h26 : Ear26Stmt d) (a : V)
    (r : ℕ) :
    ∑ ρ ∈ liveSet G a, ∑ σ ∈ (sufCls G a ρ).filter (fun σ => σ ≠ ρ),
      liveWt d σ * earW G d σ (ρ.headD a) (σ.headD a) r ≤ r := by
  set L := liveSet G a with hL
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  -- step 1: the later site outside
  have s1 : ∑ ρ ∈ L, ∑ σ ∈ (sufCls G a ρ).filter (fun σ => σ ≠ ρ),
        liveWt d σ * earW G d σ (ρ.headD a) (σ.headD a) r =
      ∑ σ ∈ L, ∑ ρ ∈ L.filter (fun ρ => ρ <:+ σ ∧ σ ≠ ρ),
        liveWt d σ * earW G d σ (ρ.headD a) (σ.headD a) r := by
    refine Finset.sum_comm' fun ρ σ => ?_
    simp only [hL, sufCls, mem_filter]
    constructor
    · rintro ⟨hρ, ⟨hσ, hρσ⟩, hne⟩; exact ⟨⟨hρ, hρσ, hne⟩, hσ⟩
    · rintro ⟨⟨hρ, hρσ, hne⟩, hσ⟩; exact ⟨hρ, ⟨hσ, hρσ⟩, hne⟩
  -- step 2: (26) at every pair
  have s2 : ∀ σ ∈ L, ∑ ρ ∈ L.filter (fun ρ => ρ <:+ σ ∧ σ ≠ ρ),
        liveWt d σ * earW G d σ (ρ.headD a) (σ.headD a) r ≤
      ∑ l ∈ (sufCls G a σ).filter (fun l => r + σ.length ≤ l.length + 1 ∧
          l.length + 1 < 2 * r + σ.length), ((backs G l).card : ℝ) * (liveWt d l / d) := by
    intro σ hσ
    have hσl := (mem_liveSet G).1 hσ
    calc ∑ ρ ∈ L.filter (fun ρ => ρ <:+ σ ∧ σ ≠ ρ),
          liveWt d σ * earW G d σ (ρ.headD a) (σ.headD a) r
        ≤ ∑ ρ ∈ L.filter (fun ρ => ρ <:+ σ ∧ σ ≠ ρ),
            ∑ l ∈ (sufCls G a σ).filter (fun l => r + σ.length ≤ l.length + 1 ∧
              l.length + 1 < 2 * r + σ.length ∧ ρ.headD a ∈ backs G l), liveWt d l / d := by
          refine sum_le_sum fun ρ hρ => ?_
          rw [mem_filter] at hρ
          exact h26 V G hdeg a σ hσ (ρ.headD a)
            (w15bF28_head_mem_tail hρ.2.1 hρ.2.2 (live_ne_nil ((mem_liveSet G).1 hρ.1))) r
      _ = ∑ l ∈ (sufCls G a σ).filter (fun l => r + σ.length ≤ l.length + 1 ∧
              l.length + 1 < 2 * r + σ.length),
            ∑ ρ ∈ (L.filter (fun ρ => ρ <:+ σ ∧ σ ≠ ρ)).filter
              (fun ρ => ρ.headD a ∈ backs G l), liveWt d l / d := by
          refine Finset.sum_comm' fun ρ l => ?_
          simp only [mem_filter]
          constructor
          · rintro ⟨hρ, hl, h1, h2, h3⟩; exact ⟨⟨hρ, h3⟩, hl, h1, h2⟩
          · rintro ⟨⟨hρ, h3⟩, hl, h1, h2⟩; exact ⟨hρ, hl, h1, h2, h3⟩
      _ ≤ _ := by
          refine sum_le_sum fun l _ => ?_
          rw [sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (liveWt_nonneg d l) hd0.le)
          refine Nat.cast_le.2 (Finset.card_le_card_of_injOn (fun ρ => ρ.headD a) ?_ ?_)
          · intro ρ hρ
            simp only [Finset.mem_coe, Finset.mem_filter] at hρ ⊢
            exact hρ.2
          · intro ρ₁ hρ₁ ρ₂ hρ₂ h
            simp only [Finset.mem_coe, Finset.mem_filter] at hρ₁ hρ₂
            exact w15bF28_suffix_head_inj hσl.2.1 hρ₁.1.2.1 hρ₂.1.2.1
              (live_ne_nil ((mem_liveSet G).1 hρ₁.1.1))
              (live_ne_nil ((mem_liveSet G).1 hρ₂.1.1)) h
  -- step 3: the display outside; at most `r` sites lie in the window
  have s3 : ∑ σ ∈ L, ∑ l ∈ (sufCls G a σ).filter (fun l => r + σ.length ≤ l.length + 1 ∧
          l.length + 1 < 2 * r + σ.length), ((backs G l).card : ℝ) * (liveWt d l / d) ≤
      ∑ l ∈ L, (r : ℝ) * (((backs G l).card : ℝ) * (liveWt d l / d)) := by
    rw [Finset.sum_comm' (t' := L) (s' := fun l => L.filter (fun σ => σ <:+ l ∧
        r + σ.length ≤ l.length + 1 ∧ l.length + 1 < 2 * r + σ.length))]
    · refine sum_le_sum fun l _ => ?_
      rw [sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_
        (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (liveWt_nonneg d l) hd0.le))
      have hcard : (L.filter (fun σ => σ <:+ l ∧ r + σ.length ≤ l.length + 1 ∧
          l.length + 1 < 2 * r + σ.length)).card ≤
            (Ico (l.length + 2 - 2 * r) (l.length + 2 - r)).card := by
        refine Finset.card_le_card_of_injOn (fun σ => σ.length) ?_ ?_
        · intro σ hσ
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hσ ⊢
          omega
        · intro σ₁ hσ₁ σ₂ hσ₂ h
          simp only [Finset.mem_coe, Finset.mem_filter] at hσ₁ hσ₂
          exact w15bF28_suffix_len_inj hσ₁.2.1 hσ₂.2.1 h
      rw [Nat.card_Ico] at hcard
      exact_mod_cast hcard.trans (by omega)
    · intro σ l
      simp only [sufCls, mem_filter]
      constructor
      · rintro ⟨hσ, ⟨hl, hσl⟩, h1, h2⟩; exact ⟨⟨hσ, hσl, h1, h2⟩, hl⟩
      · rintro ⟨⟨hσ, hσl, h1, h2⟩, hl⟩; exact ⟨hσ, ⟨hl, hσl⟩, h1, h2⟩
  -- step 4: Kraft for the repeats
  have s4 : ∑ l ∈ L, (r : ℝ) * (((backs G l).card : ℝ) * (liveWt d l / d)) ≤ r := by
    rw [← Finset.mul_sum]
    have hk := kraft_backs hd hdeg a
    have e : ∑ l ∈ L, ((backs G l).card : ℝ) * (liveWt d l / d) =
        ∑ Q ∈ liveSet G a, ∑ _w ∈ backs G Q, liveWt d Q / d := by
      refine sum_congr rfl fun Q _ => ?_
      rw [sum_const, nsmul_eq_mul]
    rw [e]
    calc (r : ℝ) * ∑ Q ∈ liveSet G a, ∑ _w ∈ backs G Q, liveWt d Q / d ≤ r * 1 :=
          mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg r)
      _ = r := mul_one _
  rw [s1]
  exact ((sum_le_sum s2).trans s3).trans s4

/-- The `H` charge along the walk from the start: `Σ_ρ π(ρ) H(head ρ) ≤ Σ_v G(a,v) H(v) ≤ C₁₄`. -/
lemma w15bF28_H_le (hd : 1 ≤ d) (a : V) {C : ℝ}
    (hC : ∑ v, greenFn G d a v * (cycD G d v + Hc G d v) ≤ C) :
    ∑ ρ ∈ liveSet G a, liveWt d ρ * Hc G d (ρ.headD a) ≤ C := by
  have h := rem_green hd a (Hc G d) (fun v => Hc_nonneg (G := G) d v) (singleton_live (G := G) a)
  rw [sufCls_start, liveWt_singleton, one_mul] at h
  refine h.trans (le_trans (sum_le_sum fun v _ => ?_) hC)
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (cycD_nonneg d v))
    (greenFn_nonneg G d _ _)

end first28

/-! ### The node -/

/-- **(28)** (walks.md lines 279–297: "Summing over `r` proves
`sup_{starts} E sup_{t<T} Y(P_t) ≤ C_d`"), at every vertex start, from (26) and (27). Verbatim
type of the frozen template `first28_node` (`WalksT2Sub.lean:78`). -/
theorem first28_proof {d : ℕ} (hd : 2 ≤ d) (h26 : Ear26Stmt d) (hsq : OrdSqStmt d) :
    First28Stmt d := by
  obtain ⟨B₀, hB₀⟩ := green_square_sum.{0} d hd
  obtain ⟨C₁₄, hC₁₄⟩ := green_cycle_H_bound hd
  set B : ℝ := max B₀ 0 with hBdef
  have hB0 : 0 ≤ B := le_max_right _ _
  set M : ℝ := Real.sqrt (B * (96 + 4 * B)) with hMdef
  have hM0 : 0 ≤ M := Real.sqrt_nonneg _
  refine ⟨4 * B * C₁₄ + 2 * M, fun V _ _ G _ hdeg a => ?_⟩
  have hd1 : 1 ≤ d := by omega
  have hB : ∀ x : V, ∑ y, greenFn G d x y ^ 2 ≤ B :=
    fun x => (hB₀ V G hdeg x).trans (le_max_left _ _)
  set L := liveSet G a with hL
  set N := Fintype.card V with hN
  set LB : List V → ℕ → ℝ := fun ρ j => if w15bF28_large G d j (ρ.headD a) then
    4 * B * liveWt d ρ * offJ G d j (ρ.headD a) / (2 : ℝ) ^ j else 0 with hLB
  set SB : List V → ℕ → ℝ := fun ρ j => 2 * M * (1 / 4 : ℝ) ^ j *
    ∑ σ ∈ (sufCls G a ρ).filter (fun σ => σ ≠ ρ),
      liveWt d σ * earW G d σ (ρ.headD a) (σ.headD a) (2 ^ j) with hSB
  have hSB0 : ∀ ρ j, 0 ≤ SB ρ j := fun ρ j => mul_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) hM0) (by positivity))
    (sum_nonneg fun σ _ => mul_nonneg (liveWt_nonneg d σ) (w15bF28_earW_nonneg _ _ _ _))
  have hrow : ∀ ρ ∈ L, ∀ j ∈ Ico 1 N,
      ∑ l ∈ sufCls G a ρ, disp G d l * w15bF28_RB G d a l ρ j ≤ LB ρ j + SB ρ j := by
    intro ρ hρ j hj
    have hj1 : 1 ≤ j := (mem_Ico.1 hj).1
    by_cases hl : w15bF28_large G d j (ρ.headD a)
    · have h := w15bF28_large_E hd hdeg hsq hB hB0 hρ hl
      have e : LB ρ j = 4 * B * liveWt d ρ * offJ G d j (ρ.headD a) / (2 : ℝ) ^ j := by
        simp only [hLB]; rw [if_pos hl]
      linarith [hSB0 ρ j]
    · have h := w15bF28_small_E (a := a) (ρ := ρ) hd hdeg hB hB0 hj1 hl
      have e : LB ρ j = 0 := by simp only [hLB]; rw [if_neg hl]
      rw [e, zero_add]
      exact h
  have hLBsum : ∑ ρ ∈ L, ∑ j ∈ Ico 1 N, LB ρ j ≤ 4 * B * C₁₄ := by
    have hrowH : ∀ ρ ∈ L, ∑ j ∈ Ico 1 N, LB ρ j ≤ 4 * B * (liveWt d ρ * Hc G d (ρ.headD a)) := by
      intro ρ _
      have hL0 := liveWt_nonneg d ρ
      calc ∑ j ∈ Ico 1 N, LB ρ j
          = ∑ j ∈ (Ico 1 N).filter (fun j => w15bF28_large G d j (ρ.headD a)),
              4 * B * liveWt d ρ * offJ G d j (ρ.headD a) / (2 : ℝ) ^ j := by
            rw [Finset.sum_filter]
        _ ≤ ∑ j ∈ Ico 2 N, 4 * B * liveWt d ρ * offJ G d j (ρ.headD a) / (2 : ℝ) ^ j := by
            refine sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j _ _ => ?_
            · rw [mem_filter, mem_Ico] at hj
              rw [mem_Ico]
              exact ⟨hj.2.1, hj.1.2⟩
            · exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hB0) hL0)
                (offJ_nonneg d j _)) (by positivity)
        _ = 4 * B * (liveWt d ρ * Hc G d (ρ.headD a)) := by
            unfold Hc
            rw [Finset.mul_sum, Finset.mul_sum]
            refine sum_congr rfl fun j _ => ?_
            rw [one_div_pow]
            ring
    calc ∑ ρ ∈ L, ∑ j ∈ Ico 1 N, LB ρ j
        ≤ ∑ ρ ∈ L, 4 * B * (liveWt d ρ * Hc G d (ρ.headD a)) := sum_le_sum hrowH
      _ = 4 * B * ∑ ρ ∈ L, liveWt d ρ * Hc G d (ρ.headD a) := by rw [Finset.mul_sum]
      _ ≤ 4 * B * C₁₄ := mul_le_mul_of_nonneg_left (w15bF28_H_le hd1 a (hC₁₄ V G hdeg a))
          (mul_nonneg (by norm_num) hB0)
  have hSBsum : ∑ ρ ∈ L, ∑ j ∈ Ico 1 N, SB ρ j ≤ 2 * M := by
    rw [Finset.sum_comm]
    have hj : ∀ j ∈ Ico 1 N, ∑ ρ ∈ L, SB ρ j ≤ 2 * M * (1 / 2 : ℝ) ^ j := by
      intro j _
      have hc := w15bF28_count hd1 hdeg h26 a (2 ^ j)
      push_cast at hc
      calc ∑ ρ ∈ L, SB ρ j
          = 2 * M * (1 / 4 : ℝ) ^ j * ∑ ρ ∈ L, ∑ σ ∈ (sufCls G a ρ).filter (fun σ => σ ≠ ρ),
              liveWt d σ * earW G d σ (ρ.headD a) (σ.headD a) (2 ^ j) := by
            rw [Finset.mul_sum]
        _ ≤ 2 * M * (1 / 4 : ℝ) ^ j * (2 : ℝ) ^ j :=
            mul_le_mul_of_nonneg_left hc
              (mul_nonneg (mul_nonneg (by norm_num) hM0) (by positivity))
        _ = 2 * M * (1 / 2 : ℝ) ^ j := by
            rw [mul_assoc, ← mul_pow]; norm_num
    calc ∑ j ∈ Ico 1 N, ∑ ρ ∈ L, SB ρ j ≤ ∑ j ∈ Ico 1 N, 2 * M * (1 / 2 : ℝ) ^ j := sum_le_sum hj
      _ = 2 * M * ∑ j ∈ Ico 1 N, (1 / 2 : ℝ) ^ j := by rw [Finset.mul_sum]
      _ ≤ 2 * M * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num) hM0)
          have := geom_sum_Ico_le_of_lt_one (x := (1 / 2 : ℝ)) (m := 1) (n := N)
            (by norm_num) (by norm_num)
          norm_num at this ⊢
          linarith
      _ = 2 * M := mul_one _
  unfold stopE
  calc ∑ l ∈ liveSet G a, disp G d l * supPref (fun σ => earY G d σ.reverse) l
      ≤ ∑ l ∈ L, disp G d l * w15bF28_Phi G d a l :=
        sum_le_sum fun l hl => mul_le_mul_of_nonneg_left (w15bF28_dom hl)
          (disp_nonneg a hd1 hdeg hl)
    _ = ∑ ρ ∈ L, ∑ j ∈ Ico 1 N, ∑ l ∈ sufCls G a ρ, disp G d l * w15bF28_RB G d a l ρ j :=
        w15bF28_swap1 a
    _ ≤ ∑ ρ ∈ L, ∑ j ∈ Ico 1 N, (LB ρ j + SB ρ j) :=
        sum_le_sum fun ρ hρ => sum_le_sum fun j hj => hrow ρ hρ j hj
    _ = ∑ ρ ∈ L, ∑ j ∈ Ico 1 N, LB ρ j + ∑ ρ ∈ L, ∑ j ∈ Ico 1 N, SB ρ j := by
        simp only [Finset.sum_add_distrib]
    _ ≤ 4 * B * C₁₄ + 2 * M := add_le_add hLBsum hSBsum

/-- **(28)** under the template name (`WalksT2Sub.lean:78`), for the prover contract of report
§8.1 ("same name and same type as the template"); never import together with `WalksT2Sub`. -/
theorem first28_node {d : ℕ} (hd : 2 ≤ d) (h26 : Ear26Stmt d) (hsq : OrdSqStmt d) :
    First28Stmt d := first28_proof hd h26 hsq

end W15b
end Walks
end CritFPTAS
