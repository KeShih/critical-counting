import CritFPTAS.WalksT2Stmts
import CritFPTAS.WalksT2Help
import Mathlib.Data.List.GetD

/-!
# WALKS-15 (T2), node (29): the conditional increase of `Y` from a live prefix

Proves `incr29_proof : Incr29Stmt d` for `2 ≤ d` from the `may_assume` statements (28), (22), (26)
and BRIDGE (explicit hypotheses, verbatim as in the template `incr29_node` of `WalksT2Sub.lean`),
and restates it under the template's name `incr29_node` (same type).

Source: `proof/walks.md` (sha256 `f99aa840…`) lines 299–318: "Fix a prefix through time `t<T` and
write `S` for its vertex set. We claim `E[sup_{t≤l<T}(Y(P_l)−Y(P_t)) | F_t] ≤ C_d`. The rows with
`i>t` are covered by (28) from a fresh start after time `t`. … In a row `i≤t` the old entries can
only decrease. On expanding the square of the old sum plus the new entries, the sum of the squares
of the new parts with weights `1/r` is bounded by (22) … Finally an upper bound for half the mixed
contribution, for all later prefixes, is `Σ_{i≤t,r} (h_{i,r}(P_t)/r) Σ_{t<j<T} K^{(j)}_{ij,r}`. At
time `j` use (26) … This proves (29)."

**Proof** (unnormalized, from the live prefix `τ = P_t`; a display extending `τ` is `l = e ++ τ`).
1. *Deterministic expansion* (`w15bI29_det`). For a later prefix `σ = e' ++ τ`, split the rows of
   `Y(σ)` at `t` (`Finset.sum_range_add`). New rows `i > t` are at most the rows of the continuation
   alone (`w15bI29_new_row`: dropping `S` only adds ears), so they sum to `≤ Y(e')`. Old rows satisfy
   `h_{i,r}(σ) ≤ h_{i,r}(τ) + n_{i,r}(e')` (`w15bI29_old_row`), `n` = new ears to endpoints in `e'`
   (`w15bI29_nNew`), so `h(σ)² ≤ h(τ)² + 2 h(τ) n + n²`.
2. *Rows `i > t`*: `Y(e') ≤ supPref Y e`. Summed against the display law over `sufCls (u :: τ)` this is
   BRIDGE (b) at `Φ = supPref Y` (`supPref` is idempotent, `w15bI29_supPref_idem`), then
   `dartStopE_le` and (28): at most `liveWt(u :: τ)·((d+1)/d)·C₂₈`.
3. *Squares*: `n_{i,r}(e') ≤ Σ_{x∈e'} K_{X_i,r}(x)` (`w15bI29_nNew_le_kB`: a new ear read backwards
   is a path to `X_i ∈ S` with all earlier vertices off `S`), hence `Σ_{i,r} n²/r ≤ kSq S |V| e' ≤
   kSq S |V| e` (`w15bI29_sq_le_kSq`, `w15bI29_kSq_mono`). BRIDGE (a) turns the sum over
   `sufCls (u :: τ)` into the exterior dart walk from `u` with tail `head τ`, and (22) (dart part)
   bounds it by `liveWt(u :: τ)·C₂₂`.
4. *Mixed term*: `n_{i,r}(e') ≤ Σ_{τ ⊊ σ'' ⊑ e' ++ τ} K^{(σ'')}_{X_i, head σ'', r}`
   (`w15bI29_nNew_le_sufSum`, by induction on `e'`), uniformly bounded by the same sum up to `l`
   (`w15bI29_sufSum_mono`). Against the display law this is `Σ_{σ'' ⊋ τ} liveWt σ'' · g σ''`
   (`w15bI29_sum_disp_sufSum`, via `sum_disp_ext`). Then (26) at every `σ''`, at most `r` later
   prefixes per window (`w15bI29_count`), the dyadic Kraft row bound
   `Σ_r h_{i,r}(τ) ≤ (d+1)/d` (`w15bI29_row_kraft`), and `Σ_i 1{X_i ∈ backs l} ≤ |backs l|`,
   `liveWt l·|backs l|/d ≤ disp l` (`disp_ge_backs`): at most `2((d+1)/d)·liveWt τ`
   (`w15bI29_mixed`).
5. The three parts and `Σ_u liveWt(u :: τ) ≤ liveWt τ` (`sum_fresh_le`) give
   `C = ((d+1)/d)·max(C₂₈,0) + max(C₂₂,0) + 2(d+1)/d`, a constant chosen before the graph.

`2 ≤ d` is used only as `1 ≤ d`. All four hypotheses are used.

Reused (`CritFPTAS` root): `Walks.sufCls`, `Walks.mem_sufCls`, `Walks.sufCls_split`,
`Walks.sum_disp_ext`, `Walks.disp_nonneg`, `Walks.disp_ge_backs`, `Walks.sum_fresh_le`,
`Walks.dartStopE_le`, `Walks.live_of_suffix`, `Walks.live_ne_nil`, `Walks.mem_liveSet`,
`Walks.liveWt_nonneg`, `Walks.singleton_live`, `Walks.liveWt_singleton`, `Walks.suffix_start`,
`Walks.sum_ext_le_of_antichain`, `Walks.mem_pfrom`, `Walks.pl_eq_filter`, `Walks.pl_reverse`,
`Walks.wd_nonneg`, `Walks.sum_le_of_inj`, `Walks.sum_biUnion_le'`, `Walks.pathSum_mono`;
`WalksT2Help`: `supPref_nonneg`, `le_supPref`, `supPref_mono`, `supPref_attained`. Adapted from the
parallel node JUMP (`w15bN_jump.lean`, not importable from a node file; copied with the prefix
`w15bI29_`): `w15bJump_{pfrom_rev_live, live_rev_pfrom, wd_eq, kraft, earsW, ear_antichain,
earsW_le, earY_eq_range}`, and `w15bJump_earFwd_append_le` generalized from one step `[u]` to a
continuation `e` (`w15bI29_old_row`). No `sorry`; standard axioms only.
-/

namespace CritFPTAS
namespace Walks
namespace W15b

open Finset

section incr

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Kraft for ears (adapted from node JUMP, `w15bJump_*`, with the prefix `w15bI29_`) -/

/-- A simple path from `x`, reversed, is a live prefix from `x`. -/
lemma w15bI29_pfrom_rev_live {x : V} {γ : List V} (h : γ ∈ pfrom G x) :
    γ.reverse ∈ liveSet G x := by
  rw [mem_pfrom] at h
  rw [mem_liveSet]
  exact ⟨by rw [List.getLast?_reverse]; exact h.1, List.nodup_reverse.2 h.2.1,
    List.isChain_reverse.2 (h.2.2.imp fun _ _ h => h.symm)⟩

/-- A live prefix from `x`, reversed, is a simple path from `x`. -/
lemma w15bI29_live_rev_pfrom {x : V} {l : List V} (h : l ∈ liveSet G x) :
    l.reverse ∈ pfrom G x := by
  rw [mem_liveSet] at h
  rw [mem_pfrom]
  exact ⟨by rw [List.head?_reverse]; exact h.1, List.nodup_reverse.2 h.2.1,
    List.isChain_reverse.2 (h.2.2.imp fun _ _ h => h.symm)⟩

omit [Fintype V] [DecidableEq V] in
/-- `wd = ((d+1)/d) · liveWt` on lists with at least one edge. -/
lemma w15bI29_wd_eq {d : ℕ} (hd : 1 ≤ d) {l : List V} (hl : 2 ≤ l.length) :
    wd d l = ((d : ℝ) + 1) / d * liveWt d l := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
  unfold wd liveWt
  rw [if_neg (by omega)]
  obtain ⟨k, hk⟩ : ∃ k, l.length = k + 2 := ⟨l.length - 2, by omega⟩
  rw [hk, show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega, pow_succ]
  field_simp

/-- **Kraft for prefix-free path families**: simple paths from `x` with at least one edge, no one a
proper prefix of another, carry total weight `Σ d^{-|γ|} ≤ (d+1)/d`. -/
theorem w15bI29_kraft {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (x : V)
    (F : List V → Prop) [DecidablePred F] (h2 : ∀ γ, F γ → 2 ≤ γ.length)
    (hF : ∀ γ γ' : List V, γ <+: γ' → F γ → F γ' → γ = γ') :
    ∑ γ ∈ (pfrom G x).filter F, wd d γ ≤ ((d : ℝ) + 1) / d := by
  have hrev : ∑ γ ∈ (pfrom G x).filter F, wd d γ =
      ∑ l ∈ (liveSet G x).filter (fun l => [x] <:+ l ∧ F l.reverse), wd d l := by
    refine Finset.sum_nbij' List.reverse List.reverse ?_ ?_ ?_ ?_ ?_
    · intro γ hγ
      rw [mem_filter] at hγ ⊢
      have hl := w15bI29_pfrom_rev_live hγ.1
      exact ⟨hl, suffix_start ((mem_liveSet G).1 hl), by rw [List.reverse_reverse]; exact hγ.2⟩
    · intro l hl
      rw [mem_filter] at hl ⊢
      exact ⟨w15bI29_live_rev_pfrom hl.1, hl.2.2⟩
    · intro γ _; exact List.reverse_reverse γ
    · intro l _; exact List.reverse_reverse l
    · intro γ _; simp [wd]
  rw [hrev]
  have hw : ∀ l ∈ (liveSet G x).filter (fun l => [x] <:+ l ∧ F l.reverse),
      wd d l = ((d : ℝ) + 1) / d * liveWt d l := by
    intro l hl
    rw [mem_filter] at hl
    have h := h2 _ hl.2.2
    rw [List.length_reverse] at h
    exact w15bI29_wd_eq hd h
  rw [Finset.sum_congr rfl hw, ← Finset.mul_sum]
  have hK := sum_ext_le_of_antichain hd hdeg x (fun l => F l.reverse)
    (fun l l' _ hs h h' => List.reverse_injective (hF _ _ (List.reverse_prefix.2 hs) h h'))
    [x] ((mem_liveSet G).1 (singleton_live x))
  rw [liveWt_singleton] at hK
  have hpos : (0 : ℝ) ≤ ((d : ℝ) + 1) / d := by positivity
  calc ((d : ℝ) + 1) / d * ∑ l ∈ (liveSet G x).filter (fun l => [x] <:+ l ∧ F l.reverse),
        liveWt d l ≤ ((d : ℝ) + 1) / d * 1 := mul_le_mul_of_nonneg_left hK hpos
    _ = ((d : ℝ) + 1) / d := mul_one _

/-- Weight of the ears from `x` with respect to the vertex list `A`: simple paths from `x` with at
least one edge, ending in `A`, with interior off `A`. -/
noncomputable def w15bI29_earsW (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (x : V)
    (A : List V) : ℝ :=
  ∑ γ ∈ (pfrom G x).filter (fun γ => 2 ≤ γ.length ∧ γ.getLastD x ∈ A ∧
      ∀ z ∈ γ.tail.dropLast, z ∉ A), wd d γ

omit [Fintype V] [DecidableEq V] in
/-- Ears are prefix-free: a proper prefix of an ear ends at an interior vertex, off `A`. -/
lemma w15bI29_ear_antichain (x : V) (A : List V) (γ γ' : List V) (hs : γ <+: γ')
    (h : 2 ≤ γ.length ∧ γ.getLastD x ∈ A ∧ ∀ z ∈ γ.tail.dropLast, z ∉ A)
    (h' : 2 ≤ γ'.length ∧ γ'.getLastD x ∈ A ∧ ∀ z ∈ γ'.tail.dropLast, z ∉ A) : γ = γ' := by
  obtain ⟨t, rfl⟩ := hs
  rcases t with _ | ⟨c, t⟩
  · simp
  · exfalso
    cases γ with
    | nil => simp at h
    | cons b m =>
      have hm : m ≠ [] := by rintro rfl; simp at h
      have hlast : (b :: m).getLastD x = m.getLast hm := by
        rw [List.getLastD_cons, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hm]; rfl
      have hmem : m.getLast hm ∈ (b :: m ++ c :: t).tail.dropLast := by
        rw [List.cons_append, List.tail_cons, List.dropLast_append_of_ne_nil (by simp)]
        exact List.mem_append_left _ (List.getLast_mem hm)
      exact h'.2.2 _ hmem (hlast ▸ h.2.1)

/-- **Kraft for ears**: `earsW x A ≤ (d+1)/d` (walks.md line 266). -/
theorem w15bI29_earsW_le {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (x : V)
    (A : List V) : w15bI29_earsW G d x A ≤ ((d : ℝ) + 1) / d :=
  w15bI29_kraft hd hdeg x _ (fun _ h => h.1)
    (fun γ γ' hs h h' => w15bI29_ear_antichain x A γ γ' hs h h')

lemma w15bI29_earFwd_nonneg (d : ℕ) (P : List V) (i : ℕ) (x : V) (r : ℕ) :
    0 ≤ earFwd G d P i x r :=
  sum_nonneg fun _ _ => wd_nonneg d _

lemma w15bI29_earW_nonneg (d : ℕ) (P : List V) (x y : V) (r : ℕ) :
    0 ≤ earW G d P x y r :=
  sum_nonneg fun _ _ => wd_nonneg d _

lemma w15bI29_kB_nonneg (d : ℕ) (S : Finset V) (b : V) (r : ℕ) (x : V) :
    0 ≤ kB G d S b r x :=
  sum_nonneg fun _ _ => wd_nonneg d _

/-- **Row sums** (walks.md line 266: "By first return to the prefix,
`Σ_r h_{i,r}(P_t) ≤ (d+1)/d`"): the dyadic windows are disjoint, so the row sum is at most the
weight of all ears from `X_i`. -/
theorem w15bI29_row_kraft {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (P : List V)
    (i : ℕ) (x : V) (n : ℕ) :
    ∑ j ∈ Ico 1 n, earFwd G d P i x (2 ^ j) ≤ ((d : ℝ) + 1) / d := by
  set T : ℕ → Finset (List V) := fun j => (pfrom G x).filter (fun γ => 3 ≤ γ.length ∧
      2 ^ j + 1 ≤ γ.length ∧ γ.length ≤ 2 * 2 ^ j ∧ γ.getLastD x ∈ P.drop (i + 1) ∧
      ∀ z ∈ γ.tail.dropLast, z ∉ P) with hT
  have hdisj : Set.PairwiseDisjoint (↑(Ico 1 n) : Set ℕ) T := by
    intro j _ k _ hjk
    rw [Function.onFun, hT, Finset.disjoint_filter]
    intro γ _ h1 h2
    rcases Nat.lt_or_gt_of_ne hjk with h | h
    · have : 2 ^ (j + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) h
      rw [pow_succ] at this; omega
    · have : 2 ^ (k + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) h
      rw [pow_succ] at this; omega
  have heq : ∑ j ∈ Ico 1 n, earFwd G d P i x (2 ^ j) = ∑ γ ∈ (Ico 1 n).biUnion T, wd d γ := by
    rw [Finset.sum_biUnion hdisj]
    rfl
  rw [heq]
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => wd_nonneg d _)
    (w15bI29_earsW_le hd hdeg x P)
  intro γ hγ
  obtain ⟨j, _, hγ⟩ := Finset.mem_biUnion.1 hγ
  rw [hT] at hγ
  simp only [Finset.mem_filter] at hγ ⊢
  obtain ⟨hp, h3, _, _, hlast, hint⟩ := hγ
  exact ⟨hp, by omega, List.mem_of_mem_drop hlast, hint⟩

/-! ### Rows of `Y` along a continuation -/

/-- `Y` as a sum over row indices `i < |P|` (as in node JUMP). -/
lemma w15bI29_earY_eq_range (d : ℕ) (P : List V) (a : V) :
    earY G d P = ∑ i ∈ range P.length, ∑ j ∈ Ico 1 (Fintype.card V),
      earFwd G d P i (P.getD i a) (2 ^ j) ^ 2 / (2 : ℝ) ^ j := by
  unfold earY
  rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ Ico 1 (Fintype.card V),
      earFwd G d P i (P.getD i a) (2 ^ j) ^ 2 / (2 : ℝ) ^ j) P.length]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [List.get_eq_getElem, List.getElem_eq_getD a]

lemma w15bI29_earY_nonneg (d : ℕ) (P : List V) : 0 ≤ earY G d P :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (by positivity)

/-- The new ears of a row: ears from `x` ending in `A` with interior off `B`, of length in
`[r, 2r)`. With `A = e` the continuation after `τ` and `B = e ++ τ` these are the "new entries"
`n_{i,r}` of walks.md lines 307–309. -/
noncomputable def w15bI29_nNew (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (A B : List V)
    (x : V) (r : ℕ) : ℝ :=
  ∑ γ ∈ (pfrom G x).filter (fun γ => 3 ≤ γ.length ∧ r + 1 ≤ γ.length ∧ γ.length ≤ 2 * r ∧
      γ.getLastD x ∈ A ∧ ∀ z ∈ γ.tail.dropLast, z ∉ B), wd d γ

lemma w15bI29_nNew_nonneg (d : ℕ) (A B : List V) (x : V) (r : ℕ) :
    0 ≤ w15bI29_nNew G d A B x r :=
  sum_nonneg fun _ _ => wd_nonneg d _

/-- **Old rows** (walks.md line 307: "In a row `i ≤ t` the old entries can only decrease"):
`h_{i,r}(P_s) ≤ h_{i,r}(P_t) + n_{i,r}`. -/
lemma w15bI29_old_row (d : ℕ) (τ e : List V) {i : ℕ} (hi : i < τ.length) (x : V) (r : ℕ) :
    earFwd G d (τ.reverse ++ e.reverse) i x r ≤
      earFwd G d τ.reverse i x r + w15bI29_nNew G d e (e ++ τ) x r := by
  unfold earFwd w15bI29_nNew
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun γ => γ.getLastD x ∈ τ.reverse.drop (i + 1))]
  refine add_le_add (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => wd_nonneg d _)
    (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => wd_nonneg d _)
  · intro γ hγ
    simp only [Finset.mem_filter] at hγ ⊢
    obtain ⟨⟨hp, h3, hr1, hr2, _, hint⟩, hlast⟩ := hγ
    exact ⟨hp, h3, hr1, hr2, hlast, fun z hz hzP => hint z hz (List.mem_append_left _ hzP)⟩
  · intro γ hγ
    simp only [Finset.mem_filter] at hγ ⊢
    obtain ⟨⟨hp, h3, hr1, hr2, hlast, hint⟩, hnot⟩ := hγ
    rw [List.drop_append_of_le_length (by rw [List.length_reverse]; omega), List.mem_append]
      at hlast
    refine ⟨hp, h3, hr1, hr2, List.mem_reverse.1 (hlast.resolve_left hnot),
      fun z hz hzB => hint z hz ?_⟩
    rw [List.mem_append, List.mem_reverse, List.mem_reverse]
    rw [List.mem_append] at hzB
    tauto

/-- **New rows** (walks.md line 303: "ignoring `S` only adds possible ears between its vertices"):
a row `i > t` of `Y(P_s)` is at most the corresponding row of the continuation alone. -/
lemma w15bI29_new_row (d : ℕ) (P Q : List V) (k : ℕ) (x : V) (r : ℕ) :
    earFwd G d (P ++ Q) (P.length + k) x r ≤ earFwd G d Q k x r := by
  unfold earFwd
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => wd_nonneg d _
  intro γ hγ
  simp only [Finset.mem_filter] at hγ ⊢
  obtain ⟨hp, h3, hr1, hr2, hlast, hint⟩ := hγ
  have hdrop : (P ++ Q).drop (P.length + k + 1) = Q.drop (k + 1) := by
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
      show P.length + k + 1 - P.length = k + 1 by omega]
  rw [hdrop] at hlast
  exact ⟨hp, h3, hr1, hr2, hlast, fun z hz hzQ => hint z hz (List.mem_append_right _ hzQ)⟩

/-- **The deterministic expansion** (walks.md lines 303–309): for a continuation `e` of `τ`
(newest first), `Y(e ++ τ) ≤ Y(τ) + Y(e) + Σ_{i ≤ t, r} (2 h_{i,r} n_{i,r} + n_{i,r}²)/r`. -/
theorem w15bI29_det (d : ℕ) (a : V) (τ e : List V) :
    earY G d (e ++ τ).reverse ≤ earY G d τ.reverse + earY G d e.reverse +
      ∑ i ∈ range τ.length, ∑ j ∈ Ico 1 (Fintype.card V),
        (2 * earFwd G d τ.reverse i (τ.reverse.getD i a) (2 ^ j) *
            w15bI29_nNew G d e (e ++ τ) (τ.reverse.getD i a) (2 ^ j) +
          w15bI29_nNew G d e (e ++ τ) (τ.reverse.getD i a) (2 ^ j) ^ 2) / (2 : ℝ) ^ j := by
  rw [List.reverse_append, w15bI29_earY_eq_range d _ a, w15bI29_earY_eq_range d τ.reverse a,
    w15bI29_earY_eq_range d e.reverse a, List.length_append, Finset.sum_range_add]
  have hnew : ∑ k ∈ range e.reverse.length, ∑ j ∈ Ico 1 (Fintype.card V),
      earFwd G d (τ.reverse ++ e.reverse) (τ.reverse.length + k)
        ((τ.reverse ++ e.reverse).getD (τ.reverse.length + k) a) (2 ^ j) ^ 2 / (2 : ℝ) ^ j ≤
      ∑ k ∈ range e.reverse.length, ∑ j ∈ Ico 1 (Fintype.card V),
        earFwd G d e.reverse k (e.reverse.getD k a) (2 ^ j) ^ 2 / (2 : ℝ) ^ j := by
    refine sum_le_sum fun k _ => sum_le_sum fun j _ => ?_
    rw [List.getD_append_right _ _ _ _ (by omega),
      show τ.reverse.length + k - τ.reverse.length = k by omega]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact pow_le_pow_left₀ (w15bI29_earFwd_nonneg _ _ _ _ _) (w15bI29_new_row _ _ _ _ _ _) 2
  have hold : ∑ i ∈ range τ.reverse.length, ∑ j ∈ Ico 1 (Fintype.card V),
      earFwd G d (τ.reverse ++ e.reverse) i ((τ.reverse ++ e.reverse).getD i a) (2 ^ j) ^ 2 /
        (2 : ℝ) ^ j ≤
      ∑ i ∈ range τ.reverse.length, ∑ j ∈ Ico 1 (Fintype.card V),
        earFwd G d τ.reverse i (τ.reverse.getD i a) (2 ^ j) ^ 2 / (2 : ℝ) ^ j +
      ∑ i ∈ range τ.length, ∑ j ∈ Ico 1 (Fintype.card V),
        (2 * earFwd G d τ.reverse i (τ.reverse.getD i a) (2 ^ j) *
            w15bI29_nNew G d e (e ++ τ) (τ.reverse.getD i a) (2 ^ j) +
          w15bI29_nNew G d e (e ++ τ) (τ.reverse.getD i a) (2 ^ j) ^ 2) / (2 : ℝ) ^ j := by
    rw [List.length_reverse, ← Finset.sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    rw [← Finset.sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    rw [mem_range] at hi
    rw [List.getD_append _ _ _ _ (by rw [List.length_reverse]; exact hi), ← add_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h0 := w15bI29_earFwd_nonneg (G := G) d (τ.reverse ++ e.reverse) i
      (τ.reverse.getD i a) (2 ^ j)
    have h1 := w15bI29_old_row (G := G) d τ e hi (τ.reverse.getD i a) (2 ^ j)
    have hh0 := w15bI29_earFwd_nonneg (G := G) d τ.reverse i (τ.reverse.getD i a) (2 ^ j)
    have hm0 := w15bI29_nNew_nonneg (G := G) d e (e ++ τ) (τ.reverse.getD i a) (2 ^ j)
    nlinarith
  linarith

/-! ### The squares of the new parts: the functional of (22) -/

omit [Fintype V] [DecidableEq V] in
lemma w15bI29_mem_tail {γ : List V} {x z : V} (hz : z ∈ γ.tail) :
    z ∈ γ.tail.dropLast ∨ z = γ.getLastD x := by
  cases γ with
  | nil => simp at hz
  | cons b m =>
    rw [List.tail_cons] at hz ⊢
    have hm : m ≠ [] := by rintro rfl; simp at hz
    have hlast : (b :: m).getLastD x = m.getLast hm := by
      rw [List.getLastD_cons, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hm]; rfl
    rw [hlast]
    have e := List.dropLast_append_getLast hm
    rw [← e, List.mem_append, List.mem_singleton] at hz
    rcases hz with h | h
    · exact Or.inl h
    · exact Or.inr h

/-- **New ears are exterior paths** (walks.md lines 307–309: "Every new ear to `X_i` has its interior
outside `S`, so its sum over the new endpoints is bounded by `Σ_{x∈Q} K_{X_i,r}(x)` from
Section 3"). -/
lemma w15bI29_nNew_le_kB (d : ℕ) (τ e : List V) (hnd : (e ++ τ).Nodup) (x : V) (r : ℕ) :
    w15bI29_nNew G d e (e ++ τ) x r ≤ pathSum (kB G d τ.toFinset x r) e := by
  have he : e.Nodup := hnd.of_append_left
  have hdisj : ∀ y ∈ e, y ∉ τ := fun y hy hyτ => (List.disjoint_of_nodup_append hnd) hy hyτ
  unfold pathSum
  rw [← List.sum_toFinset _ he]
  have hk : ∀ y, kB G d τ.toFinset x r y = ∑ γ ∈ (pl G y x).filter (fun γ =>
      (∀ z ∈ γ.dropLast, z ∉ τ.toFinset) ∧ r + 1 ≤ γ.length ∧ γ.length ≤ 2 * r), wd d γ :=
    fun y => rfl
  simp only [hk]
  unfold w15bI29_nNew
  set T := e.toFinset.biUnion (fun y => (pl G y x).filter
      (fun γ => (∀ z ∈ γ.dropLast, z ∉ τ.toFinset) ∧ r + 1 ≤ γ.length ∧ γ.length ≤ 2 * r)) with hT
  have h2 : ∑ γ ∈ T, wd d γ ≤ ∑ y ∈ e.toFinset, ∑ γ ∈ (pl G y x).filter
      (fun γ => (∀ z ∈ γ.dropLast, z ∉ τ.toFinset) ∧ r + 1 ≤ γ.length ∧ γ.length ≤ 2 * r), wd d γ :=
    sum_biUnion_le' _ _ _ fun _ _ _ _ => wd_nonneg d _
  refine le_trans ?_ h2
  refine sum_le_of_inj List.reverse (fun _ _ => wd_nonneg d _) ?_ ?_ ?_
  · intro γ hγ
    simp only [Finset.mem_filter] at hγ
    obtain ⟨hp, _, hr1, hr2, hlast, hint⟩ := hγ
    rw [hT, Finset.mem_biUnion]
    refine ⟨γ.getLastD x, List.mem_toFinset.2 hlast, ?_⟩
    rw [Finset.mem_filter]
    have hpl : γ ∈ pl G x (γ.getLastD x) := by rw [pl_eq_filter, mem_filter]; exact ⟨hp, rfl⟩
    refine ⟨pl_reverse hpl, ?_, by rw [List.length_reverse]; exact hr1,
      by rw [List.length_reverse]; exact hr2⟩
    intro z hz hzS
    rw [List.mem_toFinset] at hzS
    rw [List.dropLast_reverse, List.mem_reverse] at hz
    rcases w15bI29_mem_tail (x := x) hz with h | h
    · exact hint z h (List.mem_append_right _ hzS)
    · exact hdisj z (h ▸ hlast) hzS
  · intro γ _ γ' _ h; exact List.reverse_injective h
  · intro γ _; simp [wd]

omit [Fintype V] in
/-- Re-indexing the rows of a simple path by its vertices. -/
lemma w15bI29_sum_range_getD {M : Type*} [AddCommMonoid M] (P : List V) (hP : P.Nodup) (a : V)
    (f : V → M) : ∑ i ∈ range P.length, f (P.getD i a) = ∑ b ∈ P.toFinset, f b := by
  have hinj : ∀ i ∈ range P.length, ∀ j ∈ range P.length, P.getD i a = P.getD j a → i = j := by
    intro i hi j hj h
    rw [mem_range] at hi hj
    rw [← List.getElem_eq_getD (h := hi), ← List.getElem_eq_getD (h := hj)] at h
    exact (List.Nodup.getElem_inj_iff hP).1 h
  rw [← Finset.sum_image hinj]
  congr 1
  ext b
  simp only [Finset.mem_image, Finset.mem_range, List.mem_toFinset]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [← List.getElem_eq_getD (h := hi)]; exact List.getElem_mem hi
  · intro hb
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    exact ⟨i, hi, (List.getElem_eq_getD (h := hi) a).symm⟩

/-- **The squared new parts are bounded by the functional of (22)** on the continuation, uniformly
over the later prefix. -/
lemma w15bI29_sq_le_kSq (d : ℕ) (a : V) (τ e : List V) (hnd : (e ++ τ).Nodup) :
    ∑ i ∈ range τ.length, ∑ j ∈ Ico 1 (Fintype.card V),
      w15bI29_nNew G d e (e ++ τ) (τ.reverse.getD i a) (2 ^ j) ^ 2 / (2 : ℝ) ^ j ≤
    kSq G d τ.toFinset (Fintype.card V) e := by
  have hτnd : τ.reverse.Nodup := List.nodup_reverse.2 hnd.of_append_right
  calc _ ≤ ∑ i ∈ range τ.reverse.length, ∑ j ∈ range (Fintype.card V),
        pathSum (kB G d τ.toFinset (τ.reverse.getD i a) (2 ^ j)) e ^ 2 / (2 : ℝ) ^ j := by
        rw [List.length_reverse]
        refine sum_le_sum fun i _ => ?_
        refine (sum_le_sum fun j _ => ?_).trans (sum_le_sum_of_subset_of_nonneg
          (by rw [range_eq_Ico]; exact Ico_subset_Ico_left (by norm_num))
          fun j _ _ => div_nonneg (sq_nonneg _) (by positivity))
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact pow_le_pow_left₀ (w15bI29_nNew_nonneg _ _ _ _ _)
          (w15bI29_nNew_le_kB d τ e hnd _ _) 2
    _ = ∑ b ∈ τ.reverse.toFinset, ∑ j ∈ range (Fintype.card V),
          pathSum (kB G d τ.toFinset b (2 ^ j)) e ^ 2 / (2 : ℝ) ^ j :=
        w15bI29_sum_range_getD τ.reverse hτnd a (fun b => ∑ j ∈ range (Fintype.card V),
          pathSum (kB G d τ.toFinset b (2 ^ j)) e ^ 2 / (2 : ℝ) ^ j)
    _ = kSq G d τ.toFinset (Fintype.card V) e := by rw [List.toFinset_reverse]; rfl

omit [Fintype V] [DecidableEq V] in
lemma w15bI29_pathSum_nonneg {g : V → ℝ} (hg : ∀ v, 0 ≤ g v) (l : List V) : 0 ≤ pathSum g l := by
  have h := pathSum_mono hg (List.nil_suffix (l := l))
  simpa [pathSum] using h

lemma w15bI29_kSq_nonneg (d : ℕ) (S : Finset V) (N : ℕ) (l : List V) : 0 ≤ kSq G d S N l :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (by positivity)

lemma w15bI29_kSq_mono (d : ℕ) (S : Finset V) (N : ℕ) {l l' : List V} (h : l <:+ l') :
    kSq G d S N l ≤ kSq G d S N l' := by
  unfold kSq
  refine sum_le_sum fun b _ => sum_le_sum fun j _ => div_le_div_of_nonneg_right ?_ (by positivity)
  exact pow_le_pow_left₀ (w15bI29_pathSum_nonneg (fun v => w15bI29_kB_nonneg d S b _ v) l)
    (pathSum_mono (fun v => w15bI29_kB_nonneg d S b _ v) h) 2

/-! ### Charges summed over the live prefixes strictly after `τ` -/

/-- `Σ_{τ ⊊ σ ⊑ L, σ live} f(σ)`. -/
noncomputable def w15bI29_sufSum (G : SimpleGraph V) [DecidableRel G.Adj] (a : V)
    (f : List V → ℝ) (τ L : List V) : ℝ :=
  ∑ σ ∈ (sufCls G a τ).filter (fun σ => σ <:+ L ∧ σ ≠ τ), f σ

lemma w15bI29_sufSum_nonneg (a : V) {f : List V → ℝ} (hf : ∀ σ, 0 ≤ f σ) (τ L : List V) :
    0 ≤ w15bI29_sufSum G a f τ L :=
  sum_nonneg fun σ _ => hf σ

lemma w15bI29_sufSum_mono (a : V) {f : List V → ℝ} (hf : ∀ σ, 0 ≤ f σ) (τ : List V)
    {L L' : List V} (h : L <:+ L') : w15bI29_sufSum G a f τ L ≤ w15bI29_sufSum G a f τ L' :=
  sum_le_sum_of_subset_of_nonneg (fun σ hσ => by
    simp only [mem_filter] at hσ ⊢; exact ⟨hσ.1, hσ.2.1.trans h, hσ.2.2⟩) (fun _ _ _ => hf _)

lemma w15bI29_sufSum_cons (a : V) (f : List V → ℝ) {τ L : List V} (y : V) (hτL : τ <:+ L)
    (hyL : y :: L ∈ liveSet G a) :
    w15bI29_sufSum G a f τ (y :: L) = f (y :: L) + w15bI29_sufSum G a f τ L := by
  unfold w15bI29_sufSum
  have hset : (sufCls G a τ).filter (fun σ => σ <:+ y :: L ∧ σ ≠ τ) =
      insert (y :: L) ((sufCls G a τ).filter (fun σ => σ <:+ L ∧ σ ≠ τ)) := by
    ext σ
    simp only [mem_filter, mem_insert, List.suffix_cons_iff]
    constructor
    · rintro ⟨h1, h2 | h2, h3⟩
      · exact Or.inl h2
      · exact Or.inr ⟨h1, h2, h3⟩
    · rintro (rfl | ⟨h1, h2, h3⟩)
      · refine ⟨mem_sufCls.2 ⟨hyL, hτL.trans (List.suffix_cons y L)⟩, Or.inl rfl, ?_⟩
        intro h
        have := hτL.length_le
        rw [← h] at this
        simp at this
      · exact ⟨h1, Or.inr h2, h3⟩
  have hnot : y :: L ∉ (sufCls G a τ).filter (fun σ => σ <:+ L ∧ σ ≠ τ) := by
    intro h
    have := (mem_filter.1 h).2.1.length_le
    simp at this
  rw [hset, sum_insert hnot]

/-- **The new entries are dominated by the ears at the later endpoints** (walks.md lines 311–313:
"Finally an upper bound for half the mixed contribution, for all later prefixes, is
`Σ_{i≤t,r} (h_{i,r}(P_t)/r) Σ_{t<j<T} K^{(j)}_{ij,r}`"): a new ear from `x` ending at a later site
`X_j` has its interior off `P_j`, so it is counted in `K^{(j)}`. -/
lemma w15bI29_nNew_le_sufSum (d : ℕ) (a : V) (τ : List V) (hτ : τ ≠ []) (x : V) (r : ℕ) :
    ∀ e : List V, e ++ τ ∈ liveSet G a →
      w15bI29_nNew G d e (e ++ τ) x r ≤
        w15bI29_sufSum G a (fun σ => earW G d σ x (σ.headD a) r) τ (e ++ τ)
  | [], _ => by
    have h0 : w15bI29_nNew G d [] ([] ++ τ) x r = 0 := by
      unfold w15bI29_nNew
      refine sum_eq_zero fun γ hγ => ?_
      simp only [mem_filter, List.not_mem_nil] at hγ
      exact absurd hγ.2.2.2.2.1 id
    rw [h0]
    exact w15bI29_sufSum_nonneg a (fun σ => w15bI29_earW_nonneg d σ x _ r) τ _
  | y :: e, hl => by
    have hl' : e ++ τ ∈ liveSet G a := (mem_liveSet G).2 (live_of_suffix ((mem_liveSet G).1 hl)
      (by rw [List.cons_append]; exact List.suffix_cons _ _) (by simp [hτ]))
    have ih := w15bI29_nNew_le_sufSum d a τ hτ x r e hl'
    rw [List.cons_append] at hl ⊢
    rw [w15bI29_sufSum_cons a _ y (List.suffix_append e τ) hl]
    refine le_trans ?_ (add_le_add le_rfl ih)
    simp only [List.headD_cons]
    unfold w15bI29_nNew earW
    rw [pl_eq_filter, Finset.filter_filter,
      ← Finset.sum_filter_add_sum_filter_not _ (fun γ => γ.getLastD x = y)]
    refine add_le_add (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => wd_nonneg d _))
      (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => wd_nonneg d _))
    · intro γ hγ
      simp only [mem_filter] at hγ ⊢
      obtain ⟨⟨hp, h3, hr1, hr2, _, hint⟩, hy⟩ := hγ
      exact ⟨hp, hy, h3, hr1, hr2, hint⟩
    · intro γ hγ
      simp only [mem_filter] at hγ ⊢
      obtain ⟨⟨hp, h3, hr1, hr2, hlast, hint⟩, hy⟩ := hγ
      rw [List.mem_cons] at hlast
      exact ⟨hp, h3, hr1, hr2, hlast.resolve_left hy,
        fun z hz hzB => hint z hz (List.mem_cons_of_mem _ hzB)⟩

/-- Summing a charge over the strict later prefixes against the display law: each later prefix
`σ` collects the mass `liveWt σ` of its own suffix class (`sum_disp_ext`). -/
lemma w15bI29_sum_disp_sufSum (d : ℕ) (a : V) (f : List V → ℝ) (τ : List V) :
    ∑ l ∈ sufCls G a τ, disp G d l * w15bI29_sufSum G a f τ l =
      ∑ σ ∈ (sufCls G a τ).filter (fun σ => σ ≠ τ), liveWt d σ * f σ := by
  unfold w15bI29_sufSum
  simp_rw [Finset.mul_sum]
  have hswap : ∑ l ∈ sufCls G a τ, ∑ σ ∈ (sufCls G a τ).filter (fun σ => σ <:+ l ∧ σ ≠ τ),
      disp G d l * f σ =
      ∑ σ ∈ (sufCls G a τ).filter (fun σ => σ ≠ τ),
        ∑ l ∈ (sufCls G a τ).filter (fun l => σ <:+ l), disp G d l * f σ :=
    Finset.sum_comm' (fun l σ => by simp only [mem_filter]; tauto)
  rw [hswap]
  refine sum_congr rfl fun σ hσ => ?_
  rw [← Finset.sum_mul]
  obtain ⟨hσ1, -⟩ := mem_filter.1 hσ
  have hσl := mem_sufCls.1 hσ1
  have hset : (sufCls G a τ).filter (fun l => σ <:+ l) =
      (liveSet G a).filter (fun l => σ <:+ l) := by
    ext l
    simp only [mem_filter, mem_sufCls]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨⟨h1, hσl.2.trans h3⟩, h3⟩
  rw [hset, sum_disp_ext a σ ((mem_liveSet G).1 hσl.1)]

/-- **At most `r` later prefixes in a window** (walks.md line 315: "For each realized failure, only
the earlier index `I` can occur, with at most `r` choices of `j` for each `r`"). -/
lemma w15bI29_count (a : V) (τ : List V) (x : V) (r : ℕ) (F : List V → ℝ)
    (hF : ∀ l, 0 ≤ F l) :
    ∑ σ ∈ (sufCls G a τ).filter (fun σ => σ ≠ τ),
      ∑ l ∈ (sufCls G a σ).filter (fun l => r + σ.length ≤ l.length + 1 ∧
          l.length + 1 < 2 * r + σ.length ∧ x ∈ backs G l), F l ≤
    r * ∑ l ∈ (sufCls G a τ).filter (fun l => x ∈ backs G l), F l := by
  have hswap : ∑ σ ∈ (sufCls G a τ).filter (fun σ => σ ≠ τ),
      ∑ l ∈ (sufCls G a σ).filter (fun l => r + σ.length ≤ l.length + 1 ∧
          l.length + 1 < 2 * r + σ.length ∧ x ∈ backs G l), F l =
      ∑ l ∈ (sufCls G a τ).filter (fun l => x ∈ backs G l),
        ∑ σ ∈ (sufCls G a τ).filter (fun σ => σ ≠ τ ∧ σ <:+ l ∧
          r + σ.length ≤ l.length + 1 ∧ l.length + 1 < 2 * r + σ.length), F l := by
    refine Finset.sum_comm' (fun σ l => ?_)
    simp only [mem_filter, mem_sufCls]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, ⟨h4, h5⟩, h6, h7, h8⟩
      exact ⟨⟨⟨h1, h2⟩, h3, h5, h6, h7⟩, ⟨h4, h2.trans h5⟩, h8⟩
    · rintro ⟨⟨⟨h1, h2⟩, h3, h5, h6, h7⟩, ⟨h4, _⟩, h8⟩
      exact ⟨⟨⟨h1, h2⟩, h3⟩, ⟨h4, h5⟩, h6, h7, h8⟩
  rw [hswap, Finset.mul_sum]
  refine sum_le_sum fun l _ => ?_
  rw [sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hF l)
  have hcard : ((sufCls G a τ).filter (fun σ => σ ≠ τ ∧ σ <:+ l ∧
      r + σ.length ≤ l.length + 1 ∧ l.length + 1 < 2 * r + σ.length)).card ≤ r := by
    refine (Finset.card_le_card_of_injOn List.length
      (t := Ico (l.length + 2 - 2 * r) (l.length + 2 - r)) ?_ ?_).trans ?_
    · intro σ hσ
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hσ ⊢
      omega
    · intro σ hσ σ' hσ' h
      simp only [Finset.mem_coe, Finset.mem_filter] at hσ hσ'
      exact (List.suffix_of_suffix_length_le hσ.2.2.1 hσ'.2.2.1 (le_of_eq h)).eq_of_length h
    · rw [Nat.card_Ico]; omega
  exact_mod_cast hcard

/-- The swap of a charge sum with the row/scale sums. -/
lemma w15bI29_swap {α : Type*} (A : Finset α) (I J : Finset ℕ) (c : ℕ → ℕ → ℝ)
    (k : ℕ → ℕ → α → ℝ) :
    ∑ σ ∈ A, ∑ i ∈ I, ∑ j ∈ J, c i j * k i j σ =
      ∑ i ∈ I, ∑ j ∈ J, c i j * ∑ σ ∈ A, k i j σ := by
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]

/-- The mixed-term charge at a later live prefix `σ`:
`Σ_{i ≤ t, r} (2 h_{i,r}(P_t)/r) K^{(σ)}_{i,head σ, r}` (walks.md lines 311–315). -/
noncomputable def w15bI29_g (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (a : V)
    (τ σ : List V) : ℝ :=
  ∑ i ∈ range τ.length, ∑ j ∈ Ico 1 (Fintype.card V),
    2 * earFwd G d τ.reverse i (τ.reverse.getD i a) (2 ^ j) / (2 : ℝ) ^ j *
      earW G d σ (τ.reverse.getD i a) (σ.headD a) (2 ^ j)

lemma w15bI29_g_nonneg (d : ℕ) (a : V) (τ σ : List V) : 0 ≤ w15bI29_g G d a τ σ := by
  unfold w15bI29_g
  refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
  have h1 := w15bI29_earFwd_nonneg (G := G) d τ.reverse i (τ.reverse.getD i a) (2 ^ j)
  have h2 := w15bI29_earW_nonneg (G := G) d σ (τ.reverse.getD i a) (σ.headD a) (2 ^ j)
  positivity

/-- **The mixed contribution** (walks.md lines 311–317: "At time `j` use (26), and then take
conditional expectations given `F_t`. For each realized failure, only the earlier index `I` can
occur, with at most `r` choices of `j` for each `r`. The conditional expectation is thus bounded by
`E[1_{I ≤ t, repeat} Σ_r h_{I,r}(P_t) | F_t] ≤ (d+1)/d`"), in the unnormalized form, with the
factor `2` of the expanded square. -/
theorem w15bI29_mixed {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (h26 : Ear26Stmt d) (a : V) (τ : List V) (hτ : τ ∈ liveSet G a) :
    ∑ σ ∈ (sufCls G a τ).filter (fun σ => σ ≠ τ), liveWt d σ * w15bI29_g G d a τ σ ≤
      2 * (((d : ℝ) + 1) / d) * liveWt d τ := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hτl := (mem_liveSet G).1 hτ
  set Qf : ℕ → ℝ := fun i => ∑ l ∈ (sufCls G a τ).filter
    (fun l => τ.reverse.getD i a ∈ backs G l), liveWt d l / d with hQf
  have hQ0 : ∀ i, 0 ≤ Qf i := fun i =>
    sum_nonneg fun l _ => div_nonneg (liveWt_nonneg d l) hd0.le
  have hXmem : ∀ i ∈ range τ.length, τ.reverse.getD i a ∈ τ := by
    intro i hi
    rw [mem_range] at hi
    have hi' : i < τ.reverse.length := by rw [List.length_reverse]; exact hi
    rw [← List.getElem_eq_getD (h := hi')]
    exact List.mem_reverse.1 (List.getElem_mem hi')
  -- (26) at every later prefix, then the window count
  have hrow : ∀ i ∈ range τ.length, ∀ j ∈ Ico 1 (Fintype.card V),
      ∑ σ ∈ (sufCls G a τ).filter (fun σ => σ ≠ τ),
        liveWt d σ * earW G d σ (τ.reverse.getD i a) (σ.headD a) (2 ^ j) ≤
        (2 : ℝ) ^ j * Qf i := by
    intro i hi j _
    calc ∑ σ ∈ (sufCls G a τ).filter (fun σ => σ ≠ τ),
          liveWt d σ * earW G d σ (τ.reverse.getD i a) (σ.headD a) (2 ^ j)
        ≤ ∑ σ ∈ (sufCls G a τ).filter (fun σ => σ ≠ τ),
            ∑ l ∈ (sufCls G a σ).filter (fun l => 2 ^ j + σ.length ≤ l.length + 1 ∧
              l.length + 1 < 2 * 2 ^ j + σ.length ∧ τ.reverse.getD i a ∈ backs G l),
              liveWt d l / d := by
          refine sum_le_sum fun σ hσ => ?_
          obtain ⟨hσ1, hσne⟩ := mem_filter.1 hσ
          obtain ⟨hσl, hτσ⟩ := mem_sufCls.1 hσ1
          have hytail : τ.reverse.getD i a ∈ σ.tail := by
            obtain ⟨c, hc⟩ := hτσ
            have hc0 : c ≠ [] := by
              rintro rfl
              exact hσne (by simpa using hc.symm)
            obtain ⟨y, c', rfl⟩ := List.exists_cons_of_ne_nil hc0
            rw [← hc, List.cons_append, List.tail_cons]
            exact List.mem_append_right _ (hXmem i hi)
          exact h26 V G hdeg a σ hσl _ hytail (2 ^ j)
      _ ≤ ((2 ^ j : ℕ) : ℝ) * Qf i :=
          w15bI29_count a τ _ (2 ^ j) (fun l => liveWt d l / d)
            (fun l => div_nonneg (liveWt_nonneg d l) hd0.le)
      _ = (2 : ℝ) ^ j * Qf i := by push_cast; ring
  -- the repeat indices: `Σ_i Pr(I = i) ≤ Σ_l Pr(P = l) ≤ π(τ)`
  have hsum4 : ∑ i ∈ range τ.length, Qf i ≤ liveWt d τ := by
    have e2 : ∑ i ∈ range τ.length, Qf i = ∑ l ∈ sufCls G a τ,
        (((range τ.length).filter (fun i => τ.reverse.getD i a ∈ backs G l)).card : ℝ) *
          (liveWt d l / d) := by
      simp only [hQf, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun l _ => ?_
      rw [← Finset.sum_filter, sum_const, nsmul_eq_mul]
    rw [e2]
    refine le_trans (sum_le_sum fun l hl => ?_) (le_of_eq (sum_disp_ext a τ hτl))
    have hll := (mem_liveSet G).1 (mem_sufCls.1 hl).1
    have hcard : ((range τ.length).filter (fun i => τ.reverse.getD i a ∈ backs G l)).card ≤
        (backs G l).card := by
      refine Finset.card_le_card_of_injOn (fun i => τ.reverse.getD i a) ?_ ?_
      · intro i hi
        simp only [Finset.mem_coe, Finset.mem_filter] at hi ⊢
        exact hi.2
      · intro i hi j hj h
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi hj
        have hi' : i < τ.reverse.length := by rw [List.length_reverse]; exact hi.1
        have hj' : j < τ.reverse.length := by rw [List.length_reverse]; exact hj.1
        simp only at h
        rw [← List.getElem_eq_getD (h := hi'), ← List.getElem_eq_getD (h := hj')] at h
        exact (List.Nodup.getElem_inj_iff (List.nodup_reverse.2 hτl.2.1)).1 h
    have hdb := disp_ge_backs hd hdeg hll
    calc (((range τ.length).filter (fun i => τ.reverse.getD i a ∈ backs G l)).card : ℝ) *
          (liveWt d l / d) ≤ ((backs G l).card : ℝ) * (liveWt d l / d) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
            (div_nonneg (liveWt_nonneg d l) hd0.le)
      _ = liveWt d l * (backs G l).card / d := by ring
      _ ≤ disp G d l := hdb
  clear_value Qf
  have e1 : ∀ σ ∈ (sufCls G a τ).filter (fun σ => σ ≠ τ), liveWt d σ * w15bI29_g G d a τ σ =
      ∑ i ∈ range τ.length, ∑ j ∈ Ico 1 (Fintype.card V),
        2 * earFwd G d τ.reverse i (τ.reverse.getD i a) (2 ^ j) / (2 : ℝ) ^ j *
          (liveWt d σ * earW G d σ (τ.reverse.getD i a) (σ.headD a) (2 ^ j)) := by
    intro σ _
    unfold w15bI29_g
    rw [Finset.mul_sum]; refine sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; refine sum_congr rfl fun j _ => ?_
    ring
  calc ∑ σ ∈ (sufCls G a τ).filter (fun σ => σ ≠ τ), liveWt d σ * w15bI29_g G d a τ σ
      = ∑ i ∈ range τ.length, ∑ j ∈ Ico 1 (Fintype.card V),
          2 * earFwd G d τ.reverse i (τ.reverse.getD i a) (2 ^ j) / (2 : ℝ) ^ j *
            ∑ σ ∈ (sufCls G a τ).filter (fun σ => σ ≠ τ),
              liveWt d σ * earW G d σ (τ.reverse.getD i a) (σ.headD a) (2 ^ j) := by
        rw [sum_congr rfl e1]
        exact w15bI29_swap _ _ _
          (fun i j => 2 * earFwd G d τ.reverse i (τ.reverse.getD i a) (2 ^ j) / (2 : ℝ) ^ j)
          (fun i j σ => liveWt d σ * earW G d σ (τ.reverse.getD i a) (σ.headD a) (2 ^ j))
    _ ≤ ∑ i ∈ range τ.length, ∑ j ∈ Ico 1 (Fintype.card V),
          2 * earFwd G d τ.reverse i (τ.reverse.getD i a) (2 ^ j) / (2 : ℝ) ^ j *
            ((2 : ℝ) ^ j * Qf i) := by
        refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
        refine mul_le_mul_of_nonneg_left (hrow i hi j hj) ?_
        have := w15bI29_earFwd_nonneg (G := G) d τ.reverse i (τ.reverse.getD i a) (2 ^ j)
        positivity
    _ = ∑ i ∈ range τ.length, 2 * (∑ j ∈ Ico 1 (Fintype.card V),
          earFwd G d τ.reverse i (τ.reverse.getD i a) (2 ^ j)) * Qf i := by
        refine sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine sum_congr rfl fun j _ => ?_
        field_simp
    _ ≤ ∑ i ∈ range τ.length, 2 * (((d : ℝ) + 1) / d) * Qf i := by
        refine sum_le_sum fun i _ => ?_
        refine mul_le_mul_of_nonneg_right ?_ (hQ0 i)
        linarith [w15bI29_row_kraft hd hdeg τ.reverse i (τ.reverse.getD i a) (Fintype.card V)]
    _ = 2 * (((d : ℝ) + 1) / d) * ∑ i ∈ range τ.length, Qf i := by rw [Finset.mul_sum]
    _ ≤ 2 * (((d : ℝ) + 1) / d) * liveWt d τ :=
        mul_le_mul_of_nonneg_left hsum4 (by positivity)

/-! ### The pointwise bound along one display -/

omit [Fintype V] [DecidableEq V] in
/-- `supPref` is idempotent. -/
lemma w15bI29_supPref_idem (F : List V → ℝ) : ∀ l, supPref (supPref F) l = supPref F l
  | [] => rfl
  | x :: l => by
    show max (supPref F (x :: l)) (supPref (supPref F) l) = supPref F (x :: l)
    rw [w15bI29_supPref_idem F l]
    exact max_eq_left (supPref_mono F (List.suffix_cons x l))

/-- **The pointwise bound** (walks.md lines 301–315). Along a live display `l = e ++ τ` extending
the live prefix `τ`, the increase `sup_{τ ⊑ σ ⊑ l} Y(σ) − Y(τ)` is at most
* the supremum of `Y` over the prefixes of the continuation `e` alone (the rows `i > t`),
* the functional of (22) on `e` (the squares of the new parts), and
* the mixed charge `g` summed over the live prefixes strictly between `τ` and `l`. -/
theorem w15bI29_pointwise (d : ℕ) (a : V) (τ : List V) (hτ : τ ∈ liveSet G a) (e : List V)
    (hl : e ++ τ ∈ liveSet G a) :
    supFrom (fun σ => earY G d σ.reverse) τ (e ++ τ) - earY G d τ.reverse ≤
      supPref (fun σ => earY G d σ.reverse) e + kSq G d τ.toFinset (Fintype.card V) e +
        w15bI29_sufSum G a (w15bI29_g G d a τ) τ (e ++ τ) := by
  have hτne : τ ≠ [] := live_ne_nil ((mem_liveSet G).1 hτ)
  have hF : ∀ σ : List V, 0 ≤ (fun σ => if τ <:+ σ then earY G d σ.reverse else 0) σ := by
    intro σ
    dsimp only
    split_ifs
    · exact w15bI29_earY_nonneg d _
    · exact le_refl 0
  obtain ⟨σ, hs, -, heq⟩ := supPref_attained hF (e ++ τ) (by simp [hτne])
  have hsf : supFrom (fun σ => earY G d σ.reverse) τ (e ++ τ) =
      supPref (fun σ => if τ <:+ σ then earY G d σ.reverse else 0) (e ++ τ) := rfl
  rw [hsf, heq]
  have hA0 := supPref_nonneg (fun σ : List V => earY G d σ.reverse) e
  have hB0 := w15bI29_kSq_nonneg (G := G) d τ.toFinset (Fintype.card V) e
  have hM0 := w15bI29_sufSum_nonneg (G := G) a (fun σ => w15bI29_g_nonneg (G := G) d a τ σ) τ (e ++ τ)
  have hY0 := w15bI29_earY_nonneg (G := G) d τ.reverse
  by_cases hτσ : τ <:+ σ
  · obtain ⟨e', rfl⟩ := hτσ
    simp only [if_pos (List.suffix_append e' τ)]
    -- the continuation `e'` is a suffix of `e`
    have he' : e' <:+ e := by
      obtain ⟨c, hc⟩ := hs
      exact ⟨c, List.append_cancel_right (by rw [List.append_assoc]; exact hc)⟩
    have hl' : e' ++ τ ∈ liveSet G a := (mem_liveSet G).2
      (live_of_suffix ((mem_liveSet G).1 hl) hs (by simp [hτne]))
    have hnd : (e' ++ τ).Nodup := ((mem_liveSet G).1 hl').2.1
    have hD := w15bI29_det (G := G) d a τ e'
    have hsplit : ∑ i ∈ range τ.length, ∑ j ∈ Ico 1 (Fintype.card V),
        (2 * earFwd G d τ.reverse i (τ.reverse.getD i a) (2 ^ j) *
            w15bI29_nNew G d e' (e' ++ τ) (τ.reverse.getD i a) (2 ^ j) +
          w15bI29_nNew G d e' (e' ++ τ) (τ.reverse.getD i a) (2 ^ j) ^ 2) / (2 : ℝ) ^ j =
        ∑ i ∈ range τ.length, ∑ j ∈ Ico 1 (Fintype.card V),
          2 * earFwd G d τ.reverse i (τ.reverse.getD i a) (2 ^ j) / (2 : ℝ) ^ j *
            w15bI29_nNew G d e' (e' ++ τ) (τ.reverse.getD i a) (2 ^ j) +
        ∑ i ∈ range τ.length, ∑ j ∈ Ico 1 (Fintype.card V),
          w15bI29_nNew G d e' (e' ++ τ) (τ.reverse.getD i a) (2 ^ j) ^ 2 / (2 : ℝ) ^ j := by
      rw [← Finset.sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      ring
    have hsq := w15bI29_sq_le_kSq (G := G) d a τ e' hnd
    have hmix : ∑ i ∈ range τ.length, ∑ j ∈ Ico 1 (Fintype.card V),
        2 * earFwd G d τ.reverse i (τ.reverse.getD i a) (2 ^ j) / (2 : ℝ) ^ j *
          w15bI29_nNew G d e' (e' ++ τ) (τ.reverse.getD i a) (2 ^ j) ≤
        w15bI29_sufSum G a (w15bI29_g G d a τ) τ (e' ++ τ) := by
      have hlin : w15bI29_sufSum G a (w15bI29_g G d a τ) τ (e' ++ τ) =
          ∑ i ∈ range τ.length, ∑ j ∈ Ico 1 (Fintype.card V),
            2 * earFwd G d τ.reverse i (τ.reverse.getD i a) (2 ^ j) / (2 : ℝ) ^ j *
              w15bI29_sufSum G a (fun σ => earW G d σ (τ.reverse.getD i a) (σ.headD a) (2 ^ j))
                τ (e' ++ τ) := by
        unfold w15bI29_sufSum w15bI29_g
        exact w15bI29_swap _ _ _
          (fun i j => 2 * earFwd G d τ.reverse i (τ.reverse.getD i a) (2 ^ j) / (2 : ℝ) ^ j)
          (fun i j σ => earW G d σ (τ.reverse.getD i a) (σ.headD a) (2 ^ j))
      rw [hlin]
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      have hc := w15bI29_earFwd_nonneg (G := G) d τ.reverse i (τ.reverse.getD i a) (2 ^ j)
      exact mul_le_mul_of_nonneg_left
        (w15bI29_nNew_le_sufSum d a τ hτne (τ.reverse.getD i a) (2 ^ j) e' hl')
        (by positivity)
    have hA : earY G d e'.reverse ≤ supPref (fun σ => earY G d σ.reverse) e := by
      rcases e' with _ | ⟨x, t⟩
      · have : earY G d ([] : List V).reverse = 0 := by
          rw [w15bI29_earY_eq_range d _ a]; simp
        rw [this]; exact hA0
      · exact (le_supPref (fun σ => earY G d σ.reverse) x t).trans
          (supPref_mono (fun σ : List V => earY G d σ.reverse) he')
    have hBq := w15bI29_kSq_mono (G := G) d τ.toFinset (Fintype.card V) he'
    have hMm := w15bI29_sufSum_mono (G := G) a (fun σ => w15bI29_g_nonneg (G := G) d a τ σ) τ
      hs
    linarith
  · simp only [if_neg hτσ]
    linarith

end incr

/-! ### The node -/

/-- **(29)** (walks.md lines 299–318: "Fix a prefix through time `t<T` and write `S` for its vertex
set. We claim `E[sup_{t≤l<T}(Y(P_l)−Y(P_t)) | F_t] ≤ C_d`. … This proves (29). The bound holds at
every stopping time at which the prefix is still live."), in the unnormalized form from every live
prefix, from (28), (22), (26) and BRIDGE. The constant is
`C = ((d+1)/d)·max(C₂₈,0) + max(C₂₂,0) + 2(d+1)/d`. -/
theorem incr29_proof {d : ℕ} (hd : 2 ≤ d) (h28 : First28Stmt d) (h22 : Ext22Stmt d)
    (h26 : Ear26Stmt d) (hbr : BridgeStmt d) : Incr29Stmt d := by
  obtain ⟨C28, hC28⟩ := h28
  obtain ⟨C22, hC22⟩ := h22
  have hd1 : 1 ≤ d := by omega
  have hB0 : (0 : ℝ) ≤ ((d : ℝ) + 1) / d := by positivity
  refine ⟨((d : ℝ) + 1) / d * max C28 0 + max C22 0 + 2 * (((d : ℝ) + 1) / d), ?_⟩
  intro V _ _ G _ hdeg a τ hτ
  have hτl := (mem_liveSet G).1 hτ
  have hτne : τ ≠ [] := live_ne_nil hτl
  -- the three functionals of the continuation
  set A : List V → ℝ := fun l =>
    supPref (fun σ => earY G d σ.reverse) (l.take (l.length - τ.length)) with hA
  set Q : List V → ℝ := fun l =>
    kSq G d τ.toFinset (Fintype.card V) (l.take (l.length - τ.length)) with hQ
  set M : List V → ℝ := fun l => w15bI29_sufSum G a (w15bI29_g G d a τ) τ l with hM
  -- pointwise
  have hpt : ∀ l ∈ sufCls G a τ,
      disp G d l * (supFrom (fun σ => earY G d σ.reverse) τ l - earY G d τ.reverse) ≤
        disp G d l * (A l + Q l + M l) := by
    intro l hl
    obtain ⟨hll, hsuf⟩ := mem_sufCls.1 hl
    obtain ⟨e, rfl⟩ := hsuf
    have htake : (e ++ τ).take ((e ++ τ).length - τ.length) = e :=
      List.take_left' (by simp)
    refine mul_le_mul_of_nonneg_left ?_ (disp_nonneg a hd1 hdeg hll)
    simp only [hA, hQ, hM, htake]
    exact w15bI29_pointwise d a τ hτ e hll
  -- the fresh neighbours of the head
  have hfresh : ∀ u ∈ freshNbrs G τ, G.Adj u (τ.headD a) ∧ u ∉ τ := by
    intro u hu
    obtain ⟨v, t, hvt⟩ := List.exists_cons_of_ne_nil hτne
    rw [hvt] at hu ⊢
    simp only [freshNbrs, mem_filter, SimpleGraph.mem_neighborFinset] at hu
    exact ⟨hu.1.symm, hu.2⟩
  -- rows `i > t`: (28) for the fresh dart walk (BRIDGE (b), `dartStopE_le`)
  have hApart : ∑ l ∈ sufCls G a τ, disp G d l * A l ≤
      ((d : ℝ) + 1) / d * max C28 0 * liveWt d τ := by
    rw [sufCls_split a hτl (fun l => disp G d l * A l)]
    have hAτ : A τ = 0 := by simp [hA, supPref]
    rw [hAτ, mul_zero, zero_add]
    calc ∑ u ∈ freshNbrs G τ, ∑ l ∈ sufCls G a (u :: τ), disp G d l * A l
        ≤ ∑ u ∈ freshNbrs G τ, liveWt d (u :: τ) * (((d : ℝ) + 1) / d * max C28 0) := by
          refine sum_le_sum fun u hu => ?_
          obtain ⟨hadj, _⟩ := hfresh u hu
          have hb := (hbr V G hdeg a τ hτ u hu).2 (supPref (fun σ => earY G d σ.reverse))
            (supPref_nonneg _)
          rw [funext (w15bI29_supPref_idem (fun σ => earY G d σ.reverse))] at hb
          have h1 := dartStopE_le hd1 hdeg hadj (supPref (fun σ => earY G d σ.reverse))
            (supPref_nonneg _)
          have h2 := hC28 V G hdeg u
          refine hb.trans (mul_le_mul_of_nonneg_left ?_ (liveWt_nonneg d _))
          exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans (le_max_left _ _)) hB0)
      _ = (∑ u ∈ freshNbrs G τ, liveWt d (u :: τ)) * (((d : ℝ) + 1) / d * max C28 0) := by
          rw [Finset.sum_mul]
      _ ≤ liveWt d τ * (((d : ℝ) + 1) / d * max C28 0) :=
          mul_le_mul_of_nonneg_right (sum_fresh_le hd1 hdeg hτl)
            (mul_nonneg hB0 (le_max_right _ _))
      _ = ((d : ℝ) + 1) / d * max C28 0 * liveWt d τ := by ring
  -- squares of the new parts: (22) for the exterior dart walk (BRIDGE (a))
  have hQpart : ∑ l ∈ sufCls G a τ, disp G d l * Q l ≤ max C22 0 * liveWt d τ := by
    rw [sufCls_split a hτl (fun l => disp G d l * Q l)]
    have hQτ : Q τ = 0 := by simp [hQ, kSq, pathSum]
    rw [hQτ, mul_zero, zero_add]
    calc ∑ u ∈ freshNbrs G τ, ∑ l ∈ sufCls G a (u :: τ), disp G d l * Q l
        ≤ ∑ u ∈ freshNbrs G τ, liveWt d (u :: τ) * max C22 0 := by
          refine sum_le_sum fun u hu => ?_
          obtain ⟨hadj, huτ⟩ := hfresh u hu
          have ha := (hbr V G hdeg a τ hτ u hu).1 Q
          have hfun : (fun l' => Q (l' ++ τ)) = kSq G d τ.toFinset (Fintype.card V) := by
            funext l'
            simp only [hQ]
            rw [List.take_left' (by simp)]
          rw [ha, hfun]
          have h2 := (hC22 V G hdeg τ.toFinset u (by simpa using huτ) (Fintype.card V)).2
            (τ.headD a) hadj
          exact mul_le_mul_of_nonneg_left (h2.trans (le_max_left _ _)) (liveWt_nonneg d _)
      _ = (∑ u ∈ freshNbrs G τ, liveWt d (u :: τ)) * max C22 0 := by rw [Finset.sum_mul]
      _ ≤ liveWt d τ * max C22 0 :=
          mul_le_mul_of_nonneg_right (sum_fresh_le hd1 hdeg hτl) (le_max_right _ _)
      _ = max C22 0 * liveWt d τ := by ring
  -- the mixed term: (26) at every later prefix
  have hMpart : ∑ l ∈ sufCls G a τ, disp G d l * M l ≤ 2 * (((d : ℝ) + 1) / d) * liveWt d τ := by
    simp only [hM]
    rw [w15bI29_sum_disp_sufSum d a (w15bI29_g G d a τ) τ]
    exact w15bI29_mixed hd1 hdeg h26 a τ hτ
  calc ∑ l ∈ sufCls G a τ,
        disp G d l * (supFrom (fun σ => earY G d σ.reverse) τ l - earY G d τ.reverse)
      ≤ ∑ l ∈ sufCls G a τ, disp G d l * (A l + Q l + M l) := sum_le_sum hpt
    _ = ∑ l ∈ sufCls G a τ, disp G d l * A l + ∑ l ∈ sufCls G a τ, disp G d l * Q l +
          ∑ l ∈ sufCls G a τ, disp G d l * M l := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine sum_congr rfl fun l _ => ?_
        ring
    _ ≤ ((d : ℝ) + 1) / d * max C28 0 * liveWt d τ + max C22 0 * liveWt d τ +
          2 * (((d : ℝ) + 1) / d) * liveWt d τ := by linarith
    _ = (((d : ℝ) + 1) / d * max C28 0 + max C22 0 + 2 * (((d : ℝ) + 1) / d)) * liveWt d τ := by
        ring

/-- The template `incr29_node` of `WalksT2Sub.lean` (same name, same type), for `w15bFinal.lean`,
which imports the proof files and never `WalksT2Sub`. -/
theorem incr29_node {d : ℕ} (hd : 2 ≤ d) (h28 : First28Stmt d) (h22 : Ext22Stmt d)
    (h26 : Ear26Stmt d) (hbr : BridgeStmt d) : Incr29Stmt d :=
  incr29_proof hd h28 h22 h26 hbr

end W15b
end Walks
end CritFPTAS
