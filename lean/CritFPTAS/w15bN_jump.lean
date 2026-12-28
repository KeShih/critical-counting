import CritFPTAS.WalksT2Stmts
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Data.List.GetD

/-!
# WALKS-15 (T2), node JUMP: the upward jump of `Y` at an arrival is bounded

Proves `jump_proof : JumpStmt d` for `2 ≤ d`, the node `jump_node` of `WalksT2Sub.lean` (same
type; no `may_assume`), and restates it under the template's name `jump_node`.

Source: `proof/walks.md` (sha256 `f99aa840…`) line 320: "The upward jump of `Y` at any arrival
`X_j` is bounded by a constant. The old entries can only decrease, each old row sum is bounded,
and the added entries sum to at most one by (26)."; line 266: "By first return to the prefix,
`Σ_r h_{i,r}(P_t) ≤ (d+1)/d`".

**Proof.** Let `P = τ.reverse = [X_0, …, X_t]`, so `(u :: τ).reverse = P ++ [u]`.

* *Rows.* For `i < |P|`, an ear of `P ++ [u]` from `X_i` either ends in `P.drop (i+1)` (then it is
  an ear of `P`: its interior avoids `P ++ [u] ⊇ P`), or it ends at `u`. Hence
  `h'_{i,r} ≤ h_{i,r} + k_i` with `k_i = kEar` the weight of all ears from `X_i` to `u` with
  interior off `P ++ [u]` (`w15bJump_earFwd_append_le`). The new row `i = |P|` is `0`: there is no
  later site (`w15bJump_earFwd_append_last`).
* *Kraft* (`w15bJump_kraft`). A family of simple paths from `x`, each with at least one edge, no
  one a proper prefix of another, has `Σ wd ≤ (d+1)/d`: reversed, the paths are live prefixes
  from `x` forming an antichain, `wd = ((d+1)/d)·liveWt` for at least one edge, and
  `sum_ext_le_of_antichain` at `[x]` gives `Σ liveWt ≤ 1`. Ears with respect to a vertex list `A`
  (end in `A`, interior off `A`) form such a family (`w15bJump_ear_antichain`), so
  `earsW x A ≤ (d+1)/d` (`w15bJump_earsW_le`). In particular `h_{i,r} ≤ B` and `k_i ≤ B`,
  `B = (d+1)/d`.
* *Added entries.* Reversed, the ears from the `X_i` to `u` are ears from `u` w.r.t. `P ++ [u]`
  (`w15bJump_kEar_eq_rev`); the `X_i` are distinct, so `Σ_i k_i ≤ earsW u (P ++ [u]) ≤ B`
  (`w15bJump_sum_kEar_le`).
* *Arithmetic.* `h'² ≤ (h + k)² ≤ h² + 3Bk` and `Σ_{j ≥ 1} 2^{-j} ≤ 1` give
  `Y(P ++ [u]) ≤ Y(P) + 3B·Σ_i k_i ≤ Y(P) + 3B²`. So `J = 3((d+1)/d)²`.

Reused (`CritFPTAS` root): `Walks.sum_ext_le_of_antichain`, `Walks.liveWt_singleton`,
`Walks.singleton_live`, `Walks.suffix_start`, `Walks.mem_liveSet`, `Walks.mem_pfrom`,
`Walks.pl_eq_filter`, `Walks.pl_reverse`, `Walks.wd`, `Walks.wd_nonneg`, `Walks.liveWt`; Mathlib
`geom_sum_Ico_le_of_lt_one`, `Fin.sum_univ_eq_sum_range`, `Finset.sum_image`,
`Finset.sum_ite_eq`, `List.getD_append` (hence the two Mathlib imports `Algebra.Order.Field.GeomSum`,
`Data.List.GetD`, both outside the `WalksT2Stmts` closure). No hypotheses remain; no `sorry`. The
proof uses `2 ≤ d` only through `1 ≤ d` (Kraft), and does not use `u ∈ freshNbrs G τ`.
-/

namespace CritFPTAS
namespace Walks
namespace W15b

open Finset

section jump

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Kraft for prefix-free families of simple paths from a fixed start -/

/-- A simple path from `x`, reversed, is a live prefix from `x`. -/
lemma w15bJump_pfrom_rev_live {x : V} {γ : List V} (h : γ ∈ pfrom G x) :
    γ.reverse ∈ liveSet G x := by
  rw [mem_pfrom] at h
  rw [mem_liveSet]
  exact ⟨by rw [List.getLast?_reverse]; exact h.1, List.nodup_reverse.2 h.2.1,
    List.isChain_reverse.2 (h.2.2.imp fun _ _ h => h.symm)⟩

/-- A live prefix from `x`, reversed, is a simple path from `x`. -/
lemma w15bJump_live_rev_pfrom {x : V} {l : List V} (h : l ∈ liveSet G x) :
    l.reverse ∈ pfrom G x := by
  rw [mem_liveSet] at h
  rw [mem_pfrom]
  exact ⟨by rw [List.head?_reverse]; exact h.1, List.nodup_reverse.2 h.2.1,
    List.isChain_reverse.2 (h.2.2.imp fun _ _ h => h.symm)⟩

omit [Fintype V] [DecidableEq V] in
/-- `wd = ((d+1)/d) · liveWt` on lists with at least one edge. -/
lemma w15bJump_wd_eq {d : ℕ} (hd : 1 ≤ d) {l : List V} (hl : 2 ≤ l.length) :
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
theorem w15bJump_kraft {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (x : V)
    (F : List V → Prop) [DecidablePred F] (h2 : ∀ γ, F γ → 2 ≤ γ.length)
    (hF : ∀ γ γ' : List V, γ <+: γ' → F γ → F γ' → γ = γ') :
    ∑ γ ∈ (pfrom G x).filter F, wd d γ ≤ ((d : ℝ) + 1) / d := by
  have hrev : ∑ γ ∈ (pfrom G x).filter F, wd d γ =
      ∑ l ∈ (liveSet G x).filter (fun l => [x] <:+ l ∧ F l.reverse), wd d l := by
    refine Finset.sum_nbij' List.reverse List.reverse ?_ ?_ ?_ ?_ ?_
    · intro γ hγ
      rw [mem_filter] at hγ ⊢
      have hl := w15bJump_pfrom_rev_live hγ.1
      exact ⟨hl, suffix_start ((mem_liveSet G).1 hl), by rw [List.reverse_reverse]; exact hγ.2⟩
    · intro l hl
      rw [mem_filter] at hl ⊢
      exact ⟨w15bJump_live_rev_pfrom hl.1, hl.2.2⟩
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
    exact w15bJump_wd_eq hd h
  rw [Finset.sum_congr rfl hw, ← Finset.mul_sum]
  have hK := sum_ext_le_of_antichain hd hdeg x (fun l => F l.reverse)
    (fun l l' _ hs h h' => List.reverse_injective (hF _ _ (List.reverse_prefix.2 hs) h h'))
    [x] ((mem_liveSet G).1 (singleton_live x))
  rw [liveWt_singleton] at hK
  have hpos : (0 : ℝ) ≤ ((d : ℝ) + 1) / d := by positivity
  calc ((d : ℝ) + 1) / d * ∑ l ∈ (liveSet G x).filter (fun l => [x] <:+ l ∧ F l.reverse),
        liveWt d l ≤ ((d : ℝ) + 1) / d * 1 := mul_le_mul_of_nonneg_left hK hpos
    _ = ((d : ℝ) + 1) / d := mul_one _

/-! ### Ears with respect to a vertex list -/

/-- Weight of the ears from `x` with respect to the vertex list `A`: simple paths from `x` with at
least one edge, ending in `A`, with interior off `A`. -/
noncomputable def w15bJump_earsW (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (x : V)
    (A : List V) : ℝ :=
  ∑ γ ∈ (pfrom G x).filter (fun γ => 2 ≤ γ.length ∧ γ.getLastD x ∈ A ∧
      ∀ z ∈ γ.tail.dropLast, z ∉ A), wd d γ

omit [Fintype V] [DecidableEq V] in
/-- Ears are prefix-free: a proper prefix of an ear ends at an interior vertex, off `A`. -/
lemma w15bJump_ear_antichain (x : V) (A : List V) (γ γ' : List V) (hs : γ <+: γ')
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

/-- **Kraft for ears**: `earsW x A ≤ (d+1)/d` (walks.md line 266, "By first return to the prefix,
`Σ_r h_{i,r}(P_t) ≤ (d+1)/d`"). -/
theorem w15bJump_earsW_le {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (x : V)
    (A : List V) : w15bJump_earsW G d x A ≤ ((d : ℝ) + 1) / d :=
  w15bJump_kraft hd hdeg x _ (fun _ h => h.1)
    (fun γ γ' hs h h' => w15bJump_ear_antichain x A γ γ' hs h h')

/-- Ears from `x` ending at `u`, with interior off `Q`. -/
noncomputable def w15bJump_kEar (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (Q : List V)
    (u x : V) : ℝ :=
  ∑ γ ∈ (pfrom G x).filter (fun γ => 2 ≤ γ.length ∧ γ.getLastD x = u ∧
      ∀ z ∈ γ.tail.dropLast, z ∉ Q), wd d γ

lemma w15bJump_kEar_nonneg (d : ℕ) (Q : List V) (u x : V) : 0 ≤ w15bJump_kEar G d Q u x :=
  sum_nonneg fun _ _ => wd_nonneg d _

lemma w15bJump_earFwd_nonneg (d : ℕ) (P : List V) (i : ℕ) (x : V) (r : ℕ) :
    0 ≤ earFwd G d P i x r :=
  sum_nonneg fun _ _ => wd_nonneg d _

/-! ### The rows of `P ++ [u]` -/

/-- Old rows: `h'_{i,r} ≤ h_{i,r} + k_i` (the old entries can only decrease; the ears ending at the
new vertex `u` are added). -/
lemma w15bJump_earFwd_append_le (d : ℕ) (P : List V) (u : V) {i : ℕ} (hi : i < P.length) (x : V)
    (r : ℕ) :
    earFwd G d (P ++ [u]) i x r ≤ earFwd G d P i x r + w15bJump_kEar G d (P ++ [u]) u x := by
  unfold earFwd w15bJump_kEar
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun γ => γ.getLastD x ∈ P.drop (i + 1))]
  refine add_le_add (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => wd_nonneg d _)
    (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => wd_nonneg d _)
  · intro γ hγ
    simp only [Finset.mem_filter] at hγ ⊢
    obtain ⟨⟨hp, h3, hr1, hr2, _, hint⟩, hlast⟩ := hγ
    exact ⟨hp, h3, hr1, hr2, hlast, fun z hz hzP => hint z hz (List.mem_append_left _ hzP)⟩
  · intro γ hγ
    simp only [Finset.mem_filter] at hγ ⊢
    obtain ⟨⟨hp, h3, _, _, hlast, hint⟩, hnot⟩ := hγ
    rw [List.drop_append_of_le_length (by omega), List.mem_append, List.mem_singleton] at hlast
    exact ⟨hp, by omega, hlast.resolve_left hnot, hint⟩

/-- The new row `i = |P|` of `P ++ [u]` vanishes: there is no later site. -/
lemma w15bJump_earFwd_append_last (d : ℕ) (P : List V) (u x : V) (r : ℕ) :
    earFwd G d (P ++ [u]) P.length x r = 0 := by
  unfold earFwd
  refine Finset.sum_eq_zero fun γ hγ => ?_
  simp only [Finset.mem_filter] at hγ
  have h : (P ++ [u]).drop (P.length + 1) = [] := by simp
  rw [h] at hγ
  simp at hγ

/-- `h_{i,r} ≤ earsW X_i P`. -/
lemma w15bJump_earFwd_le_earsW (d : ℕ) (P : List V) (i : ℕ) (x : V) (r : ℕ) :
    earFwd G d P i x r ≤ w15bJump_earsW G d x P := by
  unfold earFwd w15bJump_earsW
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => wd_nonneg d _
  intro γ hγ
  simp only [Finset.mem_filter] at hγ ⊢
  obtain ⟨hp, h3, _, _, hlast, hint⟩ := hγ
  exact ⟨hp, by omega, List.mem_of_mem_drop hlast, hint⟩

/-- `k_i ≤ earsW X_i (P ++ [u])`. -/
lemma w15bJump_kEar_le_earsW (d : ℕ) (P : List V) (u x : V) :
    w15bJump_kEar G d (P ++ [u]) u x ≤ w15bJump_earsW G d x (P ++ [u]) := by
  unfold w15bJump_kEar w15bJump_earsW
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => wd_nonneg d _
  intro γ hγ
  simp only [Finset.mem_filter] at hγ ⊢
  obtain ⟨hp, h2, hlast, hint⟩ := hγ
  exact ⟨hp, h2, by rw [hlast]; simp, hint⟩

/-! ### The added entries: ears to `u` read backwards -/

omit [Fintype V] [DecidableEq V] in
lemma w15bJump_interior_reverse (l : List V) (z : V) :
    z ∈ l.reverse.tail.dropLast ↔ z ∈ l.tail.dropLast := by
  rw [List.tail_reverse, List.dropLast_reverse, List.mem_reverse, List.tail_dropLast]

/-- A simple path from `x` to `y`, reversed, is a simple path from `y` to `x`. -/
lemma w15bJump_pfrom_reverse {x y : V} {γ : List V} (hp : γ ∈ pfrom G x)
    (hl : γ.getLastD x = y) : γ.reverse ∈ pfrom G y ∧ γ.reverse.getLastD y = x := by
  have h : γ ∈ pl G x y := by rw [pl_eq_filter, mem_filter]; exact ⟨hp, hl⟩
  have h' := pl_reverse h
  rw [pl_eq_filter, mem_filter] at h'
  exact h'

/-- The ears from `x` to `u`, read backwards, are the ears from `u` to `x`. -/
lemma w15bJump_kEar_eq_rev (d : ℕ) (Q : List V) (u x : V) :
    w15bJump_kEar G d Q u x =
      ∑ γ ∈ ((pfrom G u).filter (fun γ => 2 ≤ γ.length ∧ ∀ z ∈ γ.tail.dropLast, z ∉ Q)).filter
        (fun γ => γ.getLastD u = x), wd d γ := by
  unfold w15bJump_kEar
  refine Finset.sum_nbij' List.reverse List.reverse ?_ ?_ ?_ ?_ ?_
  · intro γ hγ
    simp only [Finset.mem_filter] at hγ ⊢
    obtain ⟨hp, h2, hlast, hint⟩ := hγ
    obtain ⟨hp', hl'⟩ := w15bJump_pfrom_reverse hp hlast
    exact ⟨⟨hp', by rw [List.length_reverse]; exact h2,
      fun z hz => hint z ((w15bJump_interior_reverse γ z).1 hz)⟩, hl'⟩
  · intro γ hγ
    simp only [Finset.mem_filter] at hγ ⊢
    obtain ⟨⟨hp, h2, hint⟩, hlast⟩ := hγ
    obtain ⟨hp', hl'⟩ := w15bJump_pfrom_reverse hp hlast
    exact ⟨hp', by rw [List.length_reverse]; exact h2, hl',
      fun z hz => hint z ((w15bJump_interior_reverse γ z).1 hz)⟩
  · intro γ _; exact List.reverse_reverse γ
  · intro γ _; exact List.reverse_reverse γ
  · intro γ _; simp [wd]

/-- **The added entries sum to at most `(d+1)/d`**: summed over the distinct old sites `X_i`, the
ears to `u` are, read backwards, ears from `u` with respect to `P ++ [u]`. -/
lemma w15bJump_sum_kEar_le {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (P : List V)
    (hP : P.Nodup) (u a : V) :
    ∑ i ∈ range P.length, w15bJump_kEar G d (P ++ [u]) u (P.getD i a) ≤ ((d : ℝ) + 1) / d := by
  set S := (pfrom G u).filter (fun γ => 2 ≤ γ.length ∧ ∀ z ∈ γ.tail.dropLast, z ∉ P ++ [u])
    with hS
  have hinj : ∀ i ∈ range P.length, ∀ j ∈ range P.length, P.getD i a = P.getD j a → i = j := by
    intro i hi j hj h
    rw [mem_range] at hi hj
    rw [← List.getElem_eq_getD (h := hi), ← List.getElem_eq_getD (h := hj)] at h
    exact (List.Nodup.getElem_inj_iff hP).1 h
  have hrw : ∀ i ∈ range P.length, w15bJump_kEar G d (P ++ [u]) u (P.getD i a) =
      ∑ γ ∈ S.filter (fun γ => γ.getLastD u = P.getD i a), wd d γ :=
    fun i _ => w15bJump_kEar_eq_rev d (P ++ [u]) u (P.getD i a)
  rw [Finset.sum_congr rfl hrw,
    ← Finset.sum_image (f := fun v => ∑ γ ∈ S.filter (fun γ => γ.getLastD u = v), wd d γ) hinj]
  set T := (range P.length).image (fun i => P.getD i a) with hT
  have hcomm : ∑ v ∈ T, ∑ γ ∈ S.filter (fun γ => γ.getLastD u = v), wd d γ =
      ∑ γ ∈ S.filter (fun γ => γ.getLastD u ∈ T), wd d γ := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ => ?_
    exact Finset.sum_ite_eq T (γ.getLastD u) (fun _ => wd d γ)
  rw [hcomm]
  have hsub : S.filter (fun γ => γ.getLastD u ∈ T) ⊆ (pfrom G u).filter (fun γ => 2 ≤ γ.length ∧
      γ.getLastD u ∈ P ++ [u] ∧ ∀ z ∈ γ.tail.dropLast, z ∉ P ++ [u]) := by
    intro γ hγ
    simp only [S, Finset.mem_filter] at hγ ⊢
    obtain ⟨⟨hp, h2, hint⟩, hTm⟩ := hγ
    refine ⟨hp, h2, ?_, hint⟩
    obtain ⟨i, hi, hi'⟩ := Finset.mem_image.1 hTm
    rw [← hi']
    rw [mem_range] at hi
    rw [← List.getElem_eq_getD (h := hi)]
    exact List.mem_append_left _ (List.getElem_mem hi)
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => wd_nonneg d _).trans
    (w15bJump_earsW_le hd hdeg u (P ++ [u]))

/-! ### Assembly -/

/-- `Y` as a sum over row indices `i < |P|`. -/
lemma w15bJump_earY_eq_range (d : ℕ) (P : List V) (a : V) :
    earY G d P = ∑ i ∈ range P.length, ∑ j ∈ Ico 1 (Fintype.card V),
      earFwd G d P i (P.getD i a) (2 ^ j) ^ 2 / (2 : ℝ) ^ j := by
  unfold earY
  rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ Ico 1 (Fintype.card V),
      earFwd G d P i (P.getD i a) (2 ^ j) ^ 2 / (2 : ℝ) ^ j) P.length]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [List.get_eq_getElem, List.getElem_eq_getD a]

/-- `Σ_{1 ≤ j < n} c/2^j ≤ c`. -/
lemma w15bJump_sum_div_two_pow_le (c : ℝ) (hc : 0 ≤ c) (n : ℕ) :
    ∑ j ∈ Ico 1 n, c / (2 : ℝ) ^ j ≤ c := by
  have h := geom_sum_Ico_le_of_lt_one (x := (1 / 2 : ℝ)) (m := 1) (n := n) (by norm_num)
    (by norm_num)
  have h' : ∑ j ∈ Ico 1 n, c / (2 : ℝ) ^ j = c * ∑ j ∈ Ico 1 n, (1 / 2 : ℝ) ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [one_div_pow, div_eq_mul_one_div]
  rw [h']
  calc c * ∑ j ∈ Ico 1 n, (1 / 2 : ℝ) ^ j ≤ c * ((1 / 2) ^ 1 / (1 - 1 / 2)) :=
        mul_le_mul_of_nonneg_left h hc
    _ = c := by norm_num

/-- One old row: `Σ_j h'²/2^j ≤ Σ_j h²/2^j + 3B·k_i`, `B = (d+1)/d`. -/
lemma w15bJump_row_le {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (P : List V) (u : V)
    {i : ℕ} (hi : i < P.length) (x : V) (n : ℕ) :
    ∑ j ∈ Ico 1 n, earFwd G d (P ++ [u]) i x (2 ^ j) ^ 2 / (2 : ℝ) ^ j ≤
      ∑ j ∈ Ico 1 n, earFwd G d P i x (2 ^ j) ^ 2 / (2 : ℝ) ^ j +
        3 * (((d : ℝ) + 1) / d) * w15bJump_kEar G d (P ++ [u]) u x := by
  set B := ((d : ℝ) + 1) / d with hB
  set k := w15bJump_kEar G d (P ++ [u]) u x with hk
  have hk0 : 0 ≤ k := w15bJump_kEar_nonneg d _ u x
  have hkB : k ≤ B := (w15bJump_kEar_le_earsW d P u x).trans (w15bJump_earsW_le hd hdeg x _)
  have hterm : ∀ j ∈ Ico 1 n, earFwd G d (P ++ [u]) i x (2 ^ j) ^ 2 / (2 : ℝ) ^ j ≤
      earFwd G d P i x (2 ^ j) ^ 2 / (2 : ℝ) ^ j + (3 * B * k) / (2 : ℝ) ^ j := by
    intro j _
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h0 := w15bJump_earFwd_nonneg (G := G) d (P ++ [u]) i x (2 ^ j)
    have h1 := w15bJump_earFwd_append_le (G := G) d P u hi x (2 ^ j)
    have hh0 := w15bJump_earFwd_nonneg (G := G) d P i x (2 ^ j)
    have hhB : earFwd G d P i x (2 ^ j) ≤ B :=
      (w15bJump_earFwd_le_earsW d P i x _).trans (w15bJump_earsW_le hd hdeg x P)
    rw [← hk] at h1
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (by linarith : (0 : ℝ) ≤
        earFwd G d P i x (2 ^ j) + k + earFwd G d (P ++ [u]) i x (2 ^ j)),
      mul_nonneg (sub_nonneg.2 hhB) hk0, mul_nonneg (sub_nonneg.2 hkB) hk0]
  calc _ ≤ ∑ j ∈ Ico 1 n, (earFwd G d P i x (2 ^ j) ^ 2 / (2 : ℝ) ^ j +
          (3 * B * k) / (2 : ℝ) ^ j) := sum_le_sum hterm
    _ = ∑ j ∈ Ico 1 n, earFwd G d P i x (2 ^ j) ^ 2 / (2 : ℝ) ^ j +
          ∑ j ∈ Ico 1 n, (3 * B * k) / (2 : ℝ) ^ j := sum_add_distrib
    _ ≤ _ := add_le_add le_rfl (w15bJump_sum_div_two_pow_le _ (by positivity) n)

/-- **The jump bound on chronological paths**: `Y(P ++ [u]) ≤ Y(P) + 3((d+1)/d)²`. -/
theorem w15bJump_core {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (P : List V)
    (hP : P.Nodup) (u a : V) :
    earY G d (P ++ [u]) ≤ earY G d P + 3 * (((d : ℝ) + 1) / d) * (((d : ℝ) + 1) / d) := by
  rw [w15bJump_earY_eq_range d (P ++ [u]) a, w15bJump_earY_eq_range d P a, List.length_append,
    List.length_singleton, Finset.sum_range_succ]
  have hlast : ∑ j ∈ Ico 1 (Fintype.card V), earFwd G d (P ++ [u]) P.length
      ((P ++ [u]).getD P.length a) (2 ^ j) ^ 2 / (2 : ℝ) ^ j = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [w15bJump_earFwd_append_last]
    simp
  rw [hlast, add_zero]
  have hB : (0 : ℝ) ≤ 3 * (((d : ℝ) + 1) / d) := by positivity
  calc ∑ i ∈ range P.length, ∑ j ∈ Ico 1 (Fintype.card V),
        earFwd G d (P ++ [u]) i ((P ++ [u]).getD i a) (2 ^ j) ^ 2 / (2 : ℝ) ^ j
      ≤ ∑ i ∈ range P.length, (∑ j ∈ Ico 1 (Fintype.card V),
          earFwd G d P i (P.getD i a) (2 ^ j) ^ 2 / (2 : ℝ) ^ j +
          3 * (((d : ℝ) + 1) / d) * w15bJump_kEar G d (P ++ [u]) u (P.getD i a)) := by
        refine sum_le_sum fun i hi => ?_
        rw [mem_range] at hi
        rw [List.getD_append _ _ _ _ hi]
        exact w15bJump_row_le hd hdeg P u hi _ _
    _ = ∑ i ∈ range P.length, ∑ j ∈ Ico 1 (Fintype.card V),
          earFwd G d P i (P.getD i a) (2 ^ j) ^ 2 / (2 : ℝ) ^ j +
        3 * (((d : ℝ) + 1) / d) *
          ∑ i ∈ range P.length, w15bJump_kEar G d (P ++ [u]) u (P.getD i a) := by
        rw [sum_add_distrib, mul_sum]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (w15bJump_sum_kEar_le hd hdeg P hP u a) hB)

end jump

/-- **JUMP** (walks.md line 320: "The upward jump of `Y` at any arrival `X_j` is bounded by a
constant. The old entries can only decrease, each old row sum is bounded, and the added entries
sum to at most one by (26)."; line 266: "By first return to the prefix,
`Σ_r h_{i,r}(P_t) ≤ (d+1)/d`"). Here `J = 3((d+1)/d)²`. -/
theorem jump_proof {d : ℕ} (hd : 2 ≤ d) : JumpStmt d := by
  refine ⟨3 * (((d : ℝ) + 1) / d) * (((d : ℝ) + 1) / d), ?_⟩
  intro V _ _ G _ hdeg a τ hτ u _
  have hnd : τ.reverse.Nodup := List.nodup_reverse.2 ((mem_liveSet G).1 hτ).2.1
  rw [List.reverse_cons]
  exact w15bJump_core (by omega) hdeg τ.reverse hnd u a

/-- The template `jump_node` of `WalksT2Sub.lean` (same name, same type), for `w15bFinal.lean`,
which imports the proof files and never `WalksT2Sub`. -/
theorem jump_node {d : ℕ} (hd : 2 ≤ d) : JumpStmt d := jump_proof hd

end W15b
end Walks
end CritFPTAS
