import CritFPTAS.WalksT2Stmts
import CritFPTAS.WalksT2Help

/-!
# WALKS-15, part (T2), node DET35: the deterministic part of walks.md (35)

Proof of the frozen node `det35_node` (template in `WalksT2Sub.lean`, statement `Det35Stmt` of
`WalksT2Stmts.lean` = the frozen type of `t2_det35` in `WalksT2Nodes.lean`). Imports only
sorry-free modules (`WalksT2Stmts`, `WalksT2Help`).

Source (walks.md lines 445–457): "In either direction let `e^±_{i,s}` be the total weight of these
edges or the ears at scale `s` from `X_i` to later or earlier sites, respectively. … Write
`a_{i,r} = Σ_{s≤r}(e^+_{i,s}+e^-_{i,s})`, `F_{i,r} = b_r(X_i)+a_{i,r}`. For any sequence `u_s` on
dyadic scales, `Σ_r (1/r)(Σ_{s≤r}u_s)² ≤ (1−2^{−1/2})^{−2} Σ_s u_s²/s`. … Applying this to the two
directions …".

## Proof (with `A = 96`)

For a simple path `P = [X_0, …, X_t]` and an index `i`, with `x = X_i`:

1. `F_{i,r}² ≤ 2 b_r(x)² + 2 a_{i,r}²`; the `b` part sums to `2 Σ_i J_N(X_i)`.
2. **Scale decomposition** (`retW_le_sum`): `a_{i,2^j} ≤ Σ_{k ≤ j} u_k` with `u_0 = a_{i,1}` (the
   two-vertex paths to non-path-neighbour members: the chords) and, for `k ≥ 1`,
   `u_k = earFwd P i x 2^k + earFwd P.reverse (t−i) x 2^k` (ears with vertex count in
   `[2^k+1, 2^{k+1}]` to later, resp. earlier, sites). Vertex counts `{2} ∪ ⋃_{k=1}^j [2^k+1,2^{k+1}]`
   cover `[2, 2^{j+1}]`; the endpoint of a path from `x` is a member `≠ x`, hence in
   `P.drop (i+1)` or in `P.reverse.drop (t−i+1) = (P.take i).reverse`.
3. `dyadic_hardy` (constant 12): `Σ_{j<N} a_{i,2^j}²/2^j ≤ 12 Σ_{k<N} u_k²/2^k`, and
   `u_k² ≤ 2 (earFwd⁺)² + 2 (earFwd⁻)²` for `k ≥ 1`. Ears vanish at `k = 0` and for `k ≥ |V|`
   (a simple path has at most `|V|` vertices), so the ear sums are bounded by the rows of
   `earY P` and (after the reflection `i ↦ t − i`) of `earY P.reverse`.
4. **Chords** (`sum_c0_le`): `0 ≤ u_0 ≤ deg(x)/d ≤ (d+1)/d ≤ 2`, so `u_0² ≤ 2 u_0`; and
   `Σ_i u_0(i) ≤ (1/d) #{(i,l) : |i−l| ≥ 2, X_i ~ X_l} = (2/d) #{(i,l) : l ≤ i−2, X_i ~ X_l}
   ≤ 2 chordSum P.reverse`, each backward chord at `i` being a member of `backs` of the live prefix
   `P.reverse.drop (t−i) = [X_i, X_{i−1}, …, X_0]` (injective since `P` is `Nodup`).

Total: `costT2N ≤ 2 ΣJ + 24 Σu_0² + 48 Y(P) + 48 Y(P^rev) ≤ 96 (ΣJ + Y(P) + Y(P^rev) + chordSum)`.

**Reused (exact names):** `Walks.dyadic_hardy` (WalksT2Help), `Walks.sum_le_of_surj`,
`Walks.sum_biUnion_le'`, `Walks.mem_pfrom`, `Walks.wd`, `Walks.wd_nonneg`, `Walks.mem_backs_iff`
(WalksCycleA), `Walks.prefCharge_cons` (Walks15), `Walks.backs` (WalksPaths); Mathlib/core:
`Finset.sum_range_reflect`, `Fin.sum_univ_eq_sum_range`, `Finset.sum_filter_ne_zero`,
`Finset.card_le_card_of_injOn`, `Finset.sum_union_inter`, `Finset.sum_comm`, `List.drop_reverse`,
`List.drop_eq_getElem_cons`, `List.getElem_reverse`, `List.Nodup.getElem_inj_iff`,
`List.Nodup.length_le_card`, `List.mem_take_iff_getElem`, `List.mem_drop_iff_getElem`,
`Nat.pow_log_le_self`, `Nat.lt_pow_succ_log_self`, `Nat.lt_two_pow_self`.

All helper lemmas live in the namespace `CritFPTAS.Walks.W15b.Det35` (no clash with other node
files). No hypotheses beyond the frozen statement; no `sorry`.
-/

namespace CritFPTAS
namespace Walks
namespace W15b
namespace Det35

open Finset

/-! ### List bookkeeping -/

section lists

variable {V : Type*}

lemma getD_eq_getElem' {l : List V} {i : ℕ} (h : i < l.length) (x0 : V) :
    l.getD i x0 = l[i] := by
  simp [List.getD_eq_getElem?_getD, h]

/-- Sums over `Fin l.length` along `l.get` as range sums along `l.getD · x0`. -/
lemma sum_fin_get (l : List V) (x0 : V) (f : ℕ → V → ℝ) :
    ∑ i : Fin l.length, f i (l.get i) = ∑ i ∈ range l.length, f i (l.getD i x0) := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => f i (l.getD i x0))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [getD_eq_getElem' i.isLt]
  rfl

lemma pathSum_eq_range (f : V → ℝ) (x0 : V) : ∀ l : List V,
    pathSum f l = ∑ i ∈ range l.length, f (l.getD i x0)
  | [] => by simp [pathSum]
  | x :: l => by
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [← pathSum_eq_range f x0 l]
    simp [pathSum, add_comm]

lemma prefCharge_eq_range (f : List V → ℝ) : ∀ l : List V,
    prefCharge f l = ∑ m ∈ range l.length, f (l.drop m)
  | [] => by simp
  | x :: l => by
    rw [prefCharge_cons, prefCharge_eq_range f l, List.length_cons, Finset.sum_range_succ']
    simp [add_comm]

lemma getD_reverse {l : List V} {i : ℕ} (hi : i < l.length) (x0 : V) :
    l.reverse.getD (l.length - 1 - i) x0 = l.getD i x0 := by
  rw [getD_eq_getElem' (by simp; omega), getD_eq_getElem' hi, List.getElem_reverse]
  simp only [show l.length - 1 - (l.length - 1 - i) = i by omega]

/-- A member `y ≠ X_i` of `P` is a later site or an earlier one (read on the reversed path). -/
lemma mem_drop_or_rev {P : List V} {i : ℕ} (hi : i < P.length) {y : V} (hy : y ∈ P)
    (hne : y ≠ P[i]) : y ∈ P.drop (i + 1) ∨ y ∈ P.reverse.drop (P.length - 1 - i + 1) := by
  obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.1 hy
  have hmi : m ≠ i := by rintro rfl; exact hne rfl
  rcases lt_or_gt_of_ne hmi with h | h
  · right
    rw [List.drop_reverse, List.mem_reverse, List.mem_take_iff_getElem]
    exact ⟨m, by omega, rfl⟩
  · left
    rw [List.mem_drop_iff_getElem]
    refine ⟨m - (i + 1), by omega, ?_⟩
    simp only [show i + 1 + (m - (i + 1)) = m by omega]

/-- The endpoint of a simple path with at least two vertices differs from its start. -/
lemma getLastD_ne_head {γ : List V} {x : V} (hh : γ.head? = some x) (hn : γ.Nodup)
    (hl : 2 ≤ γ.length) : γ.getLastD x ≠ x := by
  match γ, hh, hn, hl with
  | a :: b :: rest, hh, hn, _ =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    have hmem : (a :: b :: rest).getLastD a ∈ b :: rest := by
      rw [List.getLastD_cons, List.getLastD_cons]
      exact List.getLastD_mem_cons
    exact fun h => (List.nodup_cons.1 hn).1 (h ▸ hmem)

end lists

/-- Ranges sums of a nonnegative sequence vanishing at `0` and from `C` on are bounded by the sum
over `Ico 1 C`. -/
lemma sum_range_le_Ico (g : ℕ → ℝ) (hg : ∀ k, 0 ≤ g k) (h0 : g 0 = 0) {C : ℕ}
    (hC : ∀ k, C ≤ k → g k = 0) (N : ℕ) : ∑ k ∈ range N, g k ≤ ∑ k ∈ Ico 1 C, g k := by
  rw [← sum_filter_ne_zero]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => hg k
  intro k hk
  rw [mem_filter] at hk
  rw [mem_Ico]
  refine ⟨Nat.one_le_iff_ne_zero.2 fun h => hk.2 (h ▸ h0), ?_⟩
  by_contra h
  exact hk.2 (hC k (not_lt.1 h))

/-! ### Paths, ears and chords -/

section graph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {d : ℕ}

/-- The paths counted by `retW G d P i x r`. -/
noncomputable def retSet (P : List V) (i : ℕ) (x : V) (r : ℕ) : Finset (List V) :=
  (pfrom G x).filter (fun γ => 2 ≤ γ.length ∧ γ.length ≤ 2 * r ∧ γ.getLastD x ∈ P ∧
      (∀ z ∈ γ.tail.dropLast, z ∉ P) ∧ ¬ (γ.length = 2 ∧ IsPathNbr P i (γ.getLastD x)))

/-- The paths counted by `earFwd G d P i x r`. -/
noncomputable def earSet (P : List V) (i : ℕ) (x : V) (r : ℕ) : Finset (List V) :=
  (pfrom G x).filter (fun γ => 3 ≤ γ.length ∧ r + 1 ≤ γ.length ∧ γ.length ≤ 2 * r ∧
      γ.getLastD x ∈ P.drop (i + 1) ∧ ∀ z ∈ γ.tail.dropLast, z ∉ P)

variable {G} in
lemma retW_eq (P : List V) (i : ℕ) (x : V) (r : ℕ) :
    retW G d P i x r = ∑ γ ∈ retSet G P i x r, wd d γ := rfl

variable {G} in
lemma earFwd_eq (P : List V) (i : ℕ) (x : V) (r : ℕ) :
    earFwd G d P i x r = ∑ γ ∈ earSet G P i x r, wd d γ := rfl

variable {G}

lemma retW_nonneg (P : List V) (i : ℕ) (x : V) (r : ℕ) : 0 ≤ retW G d P i x r :=
  sum_nonneg fun _ _ => wd_nonneg d _

lemma earFwd_nonneg (P : List V) (i : ℕ) (x : V) (r : ℕ) : 0 ≤ earFwd G d P i x r :=
  sum_nonneg fun _ _ => wd_nonneg d _

/-- No ear at scale `r = 1`. -/
lemma earFwd_one (P : List V) (i : ℕ) (x : V) : earFwd G d P i x (2 ^ 0) = 0 := by
  rw [earFwd_eq]
  refine Finset.sum_eq_zero fun γ hγ => ?_
  rw [earSet, mem_filter] at hγ
  simp only [pow_zero] at hγ
  omega

/-- No ear with more than `|V|` vertices. -/
lemma earFwd_big (P : List V) (i : ℕ) (x : V) {k : ℕ} (hk : Fintype.card V ≤ k) :
    earFwd G d P i x (2 ^ k) = 0 := by
  rw [earFwd_eq]
  refine Finset.sum_eq_zero fun γ hγ => ?_
  rw [earSet, mem_filter] at hγ
  have h1 := (mem_pfrom.1 hγ.1).2.1.length_le_card
  have h2 : k < 2 ^ k := Nat.lt_two_pow_self
  omega

/-- Two-vertex simple paths from `x`. -/
lemma eq_pair_of_mem {γ : List V} {x : V} (hp : γ ∈ pfrom G x) (h2 : γ.length = 2) :
    ∃ y, γ = [x, y] ∧ G.Adj x y := by
  obtain ⟨hh, _, hc⟩ := mem_pfrom.1 hp
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 h2
  simp only [List.head?_cons, Option.some.injEq] at hh
  subst hh
  exact ⟨b, rfl, by simpa using hc⟩

/-- **Scale decomposition** of `a_{i,2^j}`: chords (`k = 0`) plus ears to later and earlier sites
at the scales `2^k`, `1 ≤ k ≤ j`. -/
lemma retW_le_sum (P : List V) (x0 : V) (i : ℕ) (hi : i < P.length) (j : ℕ) :
    retW G d P i (P.getD i x0) (2 ^ j) ≤ ∑ k ∈ range (j + 1),
      (if k = 0 then retW G d P i (P.getD i x0) 1 else
        earFwd G d P i (P.getD i x0) (2 ^ k) +
          earFwd G d P.reverse (P.length - 1 - i) (P.getD i x0) (2 ^ k)) := by
  have hx : P.getD i x0 = P[i] := getD_eq_getElem' hi x0
  set x := P.getD i x0 with hxdef
  let U : ℕ → Finset (List V) := fun k => if k = 0 then retSet G P i x 1 else
    earSet G P i x (2 ^ k) ∪ earSet G P.reverse (P.length - 1 - i) x (2 ^ k)
  calc retW G d P i x (2 ^ j) = ∑ γ ∈ retSet G P i x (2 ^ j), wd d γ := rfl
    _ ≤ ∑ γ ∈ (range (j + 1)).biUnion U, wd d γ := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => wd_nonneg d _
        intro γ hγ
        rw [retSet, mem_filter] at hγ
        obtain ⟨hp, h2, hlen, hlast, hint, hnb⟩ := hγ
        rw [mem_biUnion]
        by_cases h2' : γ.length = 2
        · refine ⟨0, mem_range.2 (Nat.succ_pos j), ?_⟩
          simp only [U, if_pos rfl, retSet, mem_filter]
          exact ⟨hp, h2, by omega, hlast, hint, hnb⟩
        · have hpf := mem_pfrom.1 hp
          have hne : γ.getLastD x ≠ P[i] := hx ▸ getLastD_ne_head hpf.1 hpf.2.1 h2
          set k := Nat.log 2 (γ.length - 1) with hkdef
          have hk1 : 2 ^ k ≤ γ.length - 1 := Nat.pow_log_le_self 2 (by omega)
          have hk2 : γ.length - 1 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
          rw [pow_succ] at hk2
          have hk0 : k ≠ 0 := by
            intro h
            rw [h] at hk2
            simp only [pow_zero, one_mul] at hk2
            omega
          have hkj : k < j + 1 := by
            by_contra hc
            have := Nat.pow_le_pow_right (by norm_num : 2 > 0) (not_lt.1 hc)
            rw [pow_succ] at this
            omega
          refine ⟨k, mem_range.2 hkj, ?_⟩
          simp only [U, if_neg hk0, mem_union, earSet, mem_filter]
          rcases mem_drop_or_rev hi hlast hne with h | h
          · exact Or.inl ⟨hp, by omega, by omega, by omega, h, hint⟩
          · refine Or.inr ⟨hp, by omega, by omega, by omega, h, fun z hz => ?_⟩
            rw [List.mem_reverse]
            exact hint z hz
    _ ≤ ∑ k ∈ range (j + 1), ∑ γ ∈ U k, wd d γ :=
        sum_biUnion_le' _ _ _ fun _ _ _ _ => wd_nonneg d _
    _ ≤ _ := by
        refine sum_le_sum fun k _ => ?_
        by_cases hk : k = 0
        · subst hk
          simp only [U, if_pos rfl]
          exact le_of_eq rfl
        · simp only [U, if_neg hk]
          have h := sum_union_inter (s₁ := earSet G P i x (2 ^ k))
            (s₂ := earSet G P.reverse (P.length - 1 - i) x (2 ^ k)) (f := wd d)
          have h0 : 0 ≤ ∑ γ ∈ earSet G P i x (2 ^ k) ∩
              earSet G P.reverse (P.length - 1 - i) x (2 ^ k), wd d γ :=
            sum_nonneg fun _ _ => wd_nonneg d _
          rw [earFwd_eq, earFwd_eq]
          linarith

/-- The chord weight is at most `deg(x)/d`. -/
lemma c0_le_deg (P : List V) (i : ℕ) (x : V) :
    retW G d P i x 1 ≤ (G.degree x : ℝ) * (d : ℝ)⁻¹ := by
  rw [retW_eq, ← SimpleGraph.card_neighborFinset_eq_degree, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_of_surj (fun y => [x, y]) (fun _ => wd_nonneg d _) ?_ ?_
  · intro γ hγ
    rw [retSet, mem_filter] at hγ
    obtain ⟨y, rfl, hy⟩ := eq_pair_of_mem hγ.1 (by omega)
    exact ⟨y, (G.mem_neighborFinset x y).2 hy, rfl⟩
  · intro y _
    simp [wd]

lemma c0_le_two (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (P : List V) (i : ℕ) (x : V) :
    retW G d P i x 1 ≤ 2 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 := c0_le_deg (G := G) (d := d) P i x
  have h2 : (G.degree x : ℝ) ≤ d + 1 := by exact_mod_cast hdeg x
  have h3 : (G.degree x : ℝ) * (d : ℝ)⁻¹ ≤ 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hd0]
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  linarith

/-- The chord weight at `i` is at most `#{l : |l − i| ≥ 2, X_i ~ X_l}/d`. -/
lemma c0_le_card (P : List V) (x0 : V) (i : ℕ) (hi : i < P.length) :
    retW G d P i (P.getD i x0) 1 ≤
      (((range P.length).filter (fun l => (l + 2 ≤ i ∨ i + 2 ≤ l) ∧
        G.Adj (P.getD i x0) (P.getD l x0))).card : ℝ) * (d : ℝ)⁻¹ := by
  rw [retW_eq, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_of_surj (fun l => [P.getD i x0, P.getD l x0]) (fun _ => wd_nonneg d _) ?_ ?_
  · intro γ hγ
    rw [retSet, mem_filter] at hγ
    obtain ⟨hp, h2, h2', hlast, -, hnb⟩ := hγ
    obtain ⟨y, rfl, hy⟩ := eq_pair_of_mem hp (by omega)
    simp only [List.getLastD_cons, List.getLastD_nil, List.length_cons, List.length_nil,
      true_and] at hlast hnb
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.1 hlast
    refine ⟨m, ?_, by rw [getD_eq_getElem' hm]⟩
    rw [mem_filter, mem_range]
    refine ⟨hm, ?_, by rwa [getD_eq_getElem' hm]⟩
    have hmi : m ≠ i := by
      rintro rfl
      rw [getD_eq_getElem' hm] at hy
      exact G.irrefl hy
    have hm1 : m ≠ i + 1 := by
      rintro rfl
      exact hnb (Or.inr (List.getElem?_eq_getElem hm))
    have hm2 : i = 0 ∨ m + 1 ≠ i := by
      by_contra hc
      push Not at hc
      refine hnb (Or.inl ⟨hc.1, ?_⟩)
      rw [show i - 1 = m by omega]
      exact List.getElem?_eq_getElem hm
    omega
  · intro l _
    simp [wd]

omit [Fintype V] [DecidableEq V] in
lemma card_split (n i : ℕ) (X : ℕ → V) :
    ((range n).filter (fun l => (l + 2 ≤ i ∨ i + 2 ≤ l) ∧ G.Adj (X i) (X l))).card ≤
      ((range n).filter (fun l => l + 2 ≤ i ∧ G.Adj (X i) (X l))).card +
      ((range n).filter (fun l => i + 2 ≤ l ∧ G.Adj (X i) (X l))).card := by
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro l
  simp only [mem_filter, mem_union]
  tauto

omit [Fintype V] [DecidableEq V] in
/-- Each chord is counted once from each endpoint. -/
lemma sum_fwd_eq_bwd (n : ℕ) (X : ℕ → V) :
    ∑ i ∈ range n, ((range n).filter (fun l => i + 2 ≤ l ∧ G.Adj (X i) (X l))).card =
      ∑ i ∈ range n, ((range n).filter (fun l => l + 2 ≤ i ∧ G.Adj (X i) (X l))).card := by
  simp only [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
  exact if_congr (and_congr Iff.rfl (G.adj_comm _ _)) rfl rfl

/-- The backward chords at `i` are members of `backs` of the live prefix through `X_i`. -/
lemma card_bwd_le_backs (P : List V) (hnd : P.Nodup) (x0 : V) (i : ℕ) (hi : i < P.length) :
    ((range P.length).filter (fun l => l + 2 ≤ i ∧ G.Adj (P.getD i x0) (P.getD l x0))).card ≤
      (backs G (P.reverse.drop (P.length - 1 - i))).card := by
  refine card_le_card_of_injOn (fun l => P.getD l x0) ?_ ?_
  · intro l hl
    simp only [coe_filter, Set.mem_ofPred_eq, mem_range] at hl
    obtain ⟨hln, hli, hadj⟩ := hl
    rw [mem_coe, mem_backs_iff]
    refine ⟨P.getD i x0, P.getD (i - 1) x0, P.reverse.drop (P.length - 1 - i + 1 + 1), ?_,
      hadj, ?_⟩
    · rw [List.drop_eq_getElem_cons (by simp; omega),
        List.drop_eq_getElem_cons (by simp; omega)]
      rw [getD_eq_getElem' hi, getD_eq_getElem' (by omega), List.getElem_reverse,
        List.getElem_reverse]
      simp only [show P.length - 1 - (P.length - 1 - i) = i by omega,
        show P.length - 1 - (P.length - 1 - i + 1) = i - 1 by omega]
    · rw [List.drop_reverse, List.mem_reverse, List.mem_take_iff_getElem]
      exact ⟨l, by omega, (getD_eq_getElem' hln x0).symm⟩
  · intro l hl l' hl' h
    simp only [coe_filter, Set.mem_ofPred_eq, mem_range] at hl hl'
    simp only at h
    rw [getD_eq_getElem' hl.1, getD_eq_getElem' hl'.1] at h
    exact (hnd.getElem_inj_iff).1 h

lemma chordSum_eq (P : List V) : chordSum G d P.reverse =
    ∑ i ∈ range P.length, ((backs G (P.reverse.drop (P.length - 1 - i))).card : ℝ) * (d : ℝ)⁻¹ := by
  unfold chordSum
  rw [prefCharge_eq_range, List.length_reverse]
  have := sum_range_reflect (fun m => ((backs G (P.reverse.drop m)).card : ℝ) * (d : ℝ)⁻¹)
    P.length
  rw [this]
  simp only [div_eq_mul_inv]

/-- **Chord count**: `Σ_i u_0(i) ≤ 2 chordSum P.reverse`. -/
lemma sum_c0_le (P : List V) (hnd : P.Nodup) (x0 : V) :
    ∑ i ∈ range P.length, retW G d P i (P.getD i x0) 1 ≤ 2 * chordSum G d P.reverse := by
  have hdi : (0 : ℝ) ≤ (d : ℝ)⁻¹ := by positivity
  set X : ℕ → V := fun l => P.getD l x0 with hX
  have hsym := sum_fwd_eq_bwd (G := G) P.length X
  have hsymR : ∑ i ∈ range P.length,
      ((((range P.length).filter (fun l => i + 2 ≤ l ∧ G.Adj (X i) (X l))).card : ℕ) : ℝ) =
      ∑ i ∈ range P.length,
      ((((range P.length).filter (fun l => l + 2 ≤ i ∧ G.Adj (X i) (X l))).card : ℕ) : ℝ) := by
    exact_mod_cast hsym
  calc ∑ i ∈ range P.length, retW G d P i (P.getD i x0) 1
      ≤ ∑ i ∈ range P.length, (((range P.length).filter (fun l => (l + 2 ≤ i ∨ i + 2 ≤ l) ∧
          G.Adj (X i) (X l))).card : ℝ) * (d : ℝ)⁻¹ :=
        sum_le_sum fun i hi => c0_le_card P x0 i (mem_range.1 hi)
    _ ≤ ∑ i ∈ range P.length,
          ((((range P.length).filter (fun l => l + 2 ≤ i ∧ G.Adj (X i) (X l))).card : ℝ) +
          (((range P.length).filter (fun l => i + 2 ≤ l ∧ G.Adj (X i) (X l))).card : ℝ)) *
            (d : ℝ)⁻¹ := by
        refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ hdi
        exact_mod_cast card_split P.length i X
    _ = 2 * ∑ i ∈ range P.length,
          (((range P.length).filter (fun l => l + 2 ≤ i ∧ G.Adj (X i) (X l))).card : ℝ) *
            (d : ℝ)⁻¹ := by
        rw [← sum_mul, ← sum_mul, sum_add_distrib, hsymR]
        ring
    _ ≤ 2 * ∑ i ∈ range P.length,
          ((backs G (P.reverse.drop (P.length - 1 - i))).card : ℝ) * (d : ℝ)⁻¹ := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => ?_) (by norm_num)
        refine mul_le_mul_of_nonneg_right ?_ hdi
        exact_mod_cast card_bwd_le_backs P hnd x0 i (mem_range.1 hi)
    _ = 2 * chordSum G d P.reverse := by rw [chordSum_eq]

/-- **The row bound** at an index `i` (`x = X_i`). -/
lemma row_le (P : List V) (x0 : V) (i : ℕ) (hi : i < P.length) (N : ℕ) :
    ∑ j ∈ range N, costF G d P i (P.getD i x0) (2 ^ j) ^ 2 / (2 : ℝ) ^ j ≤
      2 * Jdy G d N (P.getD i x0) + 24 * retW G d P i (P.getD i x0) 1 ^ 2 +
      48 * ∑ k ∈ Ico 1 (Fintype.card V),
        earFwd G d P i (P.getD i x0) (2 ^ k) ^ 2 / (2 : ℝ) ^ k +
      48 * ∑ k ∈ Ico 1 (Fintype.card V),
        earFwd G d P.reverse (P.length - 1 - i) (P.getD i x0) (2 ^ k) ^ 2 / (2 : ℝ) ^ k := by
  set x := P.getD i x0 with hxdef
  set eF : ℕ → ℝ := fun k => earFwd G d P i x (2 ^ k) with heF
  set eB : ℕ → ℝ := fun k => earFwd G d P.reverse (P.length - 1 - i) x (2 ^ k) with heB
  set c0 := retW G d P i x 1 with hc0
  set u : ℕ → ℝ := fun k => if k = 0 then c0 else eF k + eB k with hu
  -- step 1: `F² ≤ 2b² + 2a²`
  have h1 : ∑ j ∈ range N, costF G d P i x (2 ^ j) ^ 2 / (2 : ℝ) ^ j ≤
      2 * Jdy G d N x + 2 * ∑ j ∈ range N, retW G d P i x (2 ^ j) ^ 2 / (2 : ℝ) ^ j := by
    unfold Jdy
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    unfold costF
    have hp : (0 : ℝ) < 2 ^ j := by positivity
    rw [mul_div_assoc', mul_div_assoc', ← add_div]
    refine div_le_div_of_nonneg_right ?_ hp.le
    nlinarith [sq_nonneg (failProb G d (2 ^ j) x - retW G d P i x (2 ^ j))]
  -- step 2: scale decomposition
  have h2 : ∑ j ∈ range N, retW G d P i x (2 ^ j) ^ 2 / (2 : ℝ) ^ j ≤
      ∑ j ∈ range N, (∑ k ∈ range (j + 1), u k) ^ 2 / (2 : ℝ) ^ j := by
    refine sum_le_sum fun j _ => div_le_div_of_nonneg_right ?_ (by positivity)
    exact pow_le_pow_left₀ (retW_nonneg P i x _) (retW_le_sum P x0 i hi j) 2
  -- step 3: Hardy
  have h3 := dyadic_hardy u N
  -- step 4: split the scales
  have h4 : ∑ k ∈ range N, u k ^ 2 / (2 : ℝ) ^ k ≤ c0 ^ 2 +
      2 * ∑ k ∈ range N, eF k ^ 2 / (2 : ℝ) ^ k + 2 * ∑ k ∈ range N, eB k ^ 2 / (2 : ℝ) ^ k := by
    have hpt : ∀ k ∈ range N, u k ^ 2 / (2 : ℝ) ^ k ≤
        (if k = 0 then c0 ^ 2 else 0) + (2 * (eF k ^ 2 / (2 : ℝ) ^ k) +
          2 * (eB k ^ 2 / (2 : ℝ) ^ k)) := by
      intro k _
      have hp : (0 : ℝ) < 2 ^ k := by positivity
      have hF : 0 ≤ eF k ^ 2 / (2 : ℝ) ^ k := by positivity
      have hB : 0 ≤ eB k ^ 2 / (2 : ℝ) ^ k := by positivity
      by_cases hk : k = 0
      · subst hk
        simp only [hu, ↓reduceIte, pow_zero, div_one]
        linarith
      · simp only [hu, if_neg hk, zero_add]
        rw [mul_div_assoc', mul_div_assoc', ← add_div]
        refine div_le_div_of_nonneg_right ?_ hp.le
        nlinarith [sq_nonneg (eF k - eB k)]
    have hsum := sum_le_sum hpt
    rw [sum_add_distrib, sum_add_distrib, sum_ite_eq', ← mul_sum, ← mul_sum] at hsum
    have hite : (if 0 ∈ range N then c0 ^ 2 else 0) ≤ c0 ^ 2 := by
      split_ifs
      · exact le_refl _
      · exact sq_nonneg _
    linarith
  -- step 5: ear sums inside the rows of `earY`
  have h5 : ∑ k ∈ range N, eF k ^ 2 / (2 : ℝ) ^ k ≤
      ∑ k ∈ Ico 1 (Fintype.card V), eF k ^ 2 / (2 : ℝ) ^ k := by
    refine sum_range_le_Ico _ (fun k => by positivity) ?_ ?_ N
    · simp only [heF, earFwd_one, zero_pow two_ne_zero, zero_div]
    · intro k hk
      simp only [heF, earFwd_big P i x hk, zero_pow two_ne_zero, zero_div]
  have h6 : ∑ k ∈ range N, eB k ^ 2 / (2 : ℝ) ^ k ≤
      ∑ k ∈ Ico 1 (Fintype.card V), eB k ^ 2 / (2 : ℝ) ^ k := by
    refine sum_range_le_Ico _ (fun k => by positivity) ?_ ?_ N
    · simp only [heB, earFwd_one, zero_pow two_ne_zero, zero_div]
    · intro k hk
      simp only [heB, earFwd_big _ _ x hk, zero_pow two_ne_zero, zero_div]
  linarith

end graph

/-! ### The node -/

/-- **DET35** (walks.md lines 445–457), the frozen type `Det35Stmt d` (= `t2_det35`), `A = 96`. -/
theorem det35_main {d : ℕ} (hd : 2 ≤ d) : Det35Stmt d := by
  refine ⟨96, ?_⟩
  intro V _ _ G _ hdeg N P hnd _
  -- nonnegativity
  have hJ0 : 0 ≤ pathSum (Jdy G d N) P :=
    List.sum_nonneg fun y hy => by
      obtain ⟨v, -, rfl⟩ := List.mem_map.1 hy
      exact sum_nonneg fun j _ => by positivity
  have hY0 : 0 ≤ earY G d P := sum_nonneg fun i _ => sum_nonneg fun j _ => by positivity
  have hY0' : 0 ≤ earY G d P.reverse := sum_nonneg fun i _ => sum_nonneg fun j _ => by positivity
  have hch0 : 0 ≤ chordSum G d P.reverse :=
    prefCharge_nonneg (fun _ => by positivity) _
  by_cases hP : P = []
  · subst hP
    have h0 : costT2N G d N ([] : List V) = 0 := Finset.sum_eq_zero fun i _ => i.elim0
    rw [h0]
    positivity
  obtain ⟨x0, -⟩ := List.exists_mem_of_ne_nil P hP
  have hd1 : 1 ≤ d := by omega
  -- range forms
  have hcost : costT2N G d N P = ∑ i ∈ range P.length,
      ∑ j ∈ range N, costF G d P i (P.getD i x0) (2 ^ j) ^ 2 / (2 : ℝ) ^ j :=
    sum_fin_get P x0 (fun i x => ∑ j ∈ range N, costF G d P i x (2 ^ j) ^ 2 / (2 : ℝ) ^ j)
  have hJ : pathSum (Jdy G d N) P = ∑ i ∈ range P.length, Jdy G d N (P.getD i x0) :=
    pathSum_eq_range _ x0 P
  have hY : earY G d P = ∑ i ∈ range P.length, ∑ k ∈ Ico 1 (Fintype.card V),
      earFwd G d P i (P.getD i x0) (2 ^ k) ^ 2 / (2 : ℝ) ^ k :=
    sum_fin_get P x0 (fun i x => ∑ k ∈ Ico 1 (Fintype.card V),
      earFwd G d P i x (2 ^ k) ^ 2 / (2 : ℝ) ^ k)
  have hY' : earY G d P.reverse = ∑ i ∈ range P.length, ∑ k ∈ Ico 1 (Fintype.card V),
      earFwd G d P.reverse (P.length - 1 - i) (P.getD i x0) (2 ^ k) ^ 2 / (2 : ℝ) ^ k := by
    have e1 := sum_fin_get P.reverse x0 (fun i x => ∑ k ∈ Ico 1 (Fintype.card V),
      earFwd G d P.reverse i x (2 ^ k) ^ 2 / (2 : ℝ) ^ k)
    have e2 := sum_range_reflect (fun i => ∑ k ∈ Ico 1 (Fintype.card V),
      earFwd G d P.reverse i (P.reverse.getD i x0) (2 ^ k) ^ 2 / (2 : ℝ) ^ k) P.length
    simp only [List.length_reverse] at e1
    unfold earY
    rw [e1, ← e2]
    refine sum_congr rfl fun i hi => ?_
    rw [getD_reverse (mem_range.1 hi)]
  -- the rows
  have hrow := sum_le_sum fun i (hi : i ∈ range P.length) =>
    row_le (G := G) (d := d) P x0 i (mem_range.1 hi) N
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
    ← mul_sum] at hrow
  -- chords
  have hc0sq : ∑ i ∈ range P.length, retW G d P i (P.getD i x0) 1 ^ 2 ≤
      2 * ∑ i ∈ range P.length, retW G d P i (P.getD i x0) 1 := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    have h0 := retW_nonneg (G := G) (d := d) P i (P.getD i x0) 1
    have h2 := c0_le_two hd1 hdeg P i (P.getD i x0)
    nlinarith
  have hc0 := sum_c0_le (G := G) (d := d) P hnd x0
  rw [hcost]
  rw [← hJ, ← hY, ← hY'] at hrow
  linarith

end Det35

/-- **DET35** (walks.md lines 445–457: "Write `a_{i,r} = Σ_{s≤r}(e^+_{i,s}+e^-_{i,s})`,
`F_{i,r} = b_r(X_i)+a_{i,r}`. For any sequence `u_s` on dyadic scales, `Σ_r (1/r)(Σ_{s≤r}u_s)² ≤
(1−2^{−1/2})^{−2} Σ_s u_s²/s`. … Applying this to the two directions …"). The node statement
`Det35Stmt d`, verbatim the type of the template `det35_node` (`WalksT2Sub.lean`), whose body is the
frozen type of `t2_det35` (`WalksT2Nodes.lean`). PROVED, with `A = 96`. -/
theorem det35_proof {d : ℕ} (hd : 2 ≤ d) : Det35Stmt d := Det35.det35_main hd

/-- The template `det35_node` of `WalksT2Sub.lean`: same name, same type. -/
theorem det35_node {d : ℕ} (hd : 2 ≤ d) : Det35Stmt d := det35_proof hd

/-- `det35_proof` has verbatim the frozen type of `t2_det35` (`WalksT2Nodes.lean` line 329). -/
example {d : ℕ} (hd : 2 ≤ d) : ∃ A : ℝ, ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj], (∀ v, G.degree v ≤ d + 1) →
      ∀ (N : ℕ) (P : List V), P.Nodup → P.IsChain G.Adj →
        costT2N G d N P ≤ A * (pathSum (Jdy G d N) P + earY G d P + earY G d P.reverse +
          chordSum G d P.reverse) :=
  det35_proof hd

end W15b
end Walks
end CritFPTAS
