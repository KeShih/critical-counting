import CritFPTAS.SCClkSibMajN_presc_tree_sign_tree
import CritFPTAS.SCClockEst

/-!
# SIB-MAJ node PRESC-SIGN `presc_tree_sign` (C23) (sorry-free)

Design report `reports/SIBMAJ-design.md` §4 (PRESC-SIGN) and §7.3. Source: clocks.md (C23);
prescribed.tex Lemma `treesigndrift`. AI work, not human-reviewed.

Proof (prescribed.tex Lemma `treesigndrift`):
1. the rooted `d`-ary tree of depth `H = M + D + 1`, activity `λ_c` and `1/(d-1)` at the leaves, a ray
   of `M+1` sites from the root with the parent excluded, exponents `1` at the ends and `2` inside;
   all forward occupancies are `1/d` (`TSAux.occ_fixed`), so the initial product is `1`;
2. after one step, averaging over the `d^M` rays with the powered angular inequality
   (`SCAng.c5t_raised`, `TSAux.ray_sum_le`) gives `Σ_rays E Y_1 ≤ d^M e^{-2hMt}`, so some ray has
   `E Y_1 ≤ e^{-2hMt}` (this replaces the automorphism invariance of the source); PRESC-EXP then
   gives the drift bound `𝓛 ≤ -2hM + 1` for a small step `ε`;
3. PRESC-TRUNC (tree clause) bounds the truncation error by `C(M+1)e^{-cR}`, the truncated drift is
   the sum of the assigned sums (`drift_eq_sum_assigned`), the interior ray pivots are bulk
   (`ray_bulk`), so `BulkValue` gives `assigned ≈ b_R` there, and the CR clause bounds the others;
4. dividing by `M` and letting `M → ∞`: `b_R ≤ -2h + Ce^{-cR}`, hence `b_R ≤ -h` for `R ≥ R₁`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCClkSib
namespace SM
namespace N
namespace TSAux

open Finset SimpleGraph SCClkRows SCClkRows.NP

/-! ### The truncated drift is the sum of the assigned sums -/

section assigned

variable {V : Type} [Fintype V] [DecidableEq V] (M : SCClock.ClockData V) (L : PresList V)
  (kt : ℕ → ℕ)

theorem nearest_unique {R k : ℕ} {z : V} {n n' : ℕ} (h : presNearest M L kt R k z n)
    (h' : presNearest M L kt R k z n') : n = n' := by
  rcases h.2.2 n' h'.1 with h1 | ⟨h1, h2⟩ <;> rcases h'.2.2 n h.1 with h3 | ⟨h3, h4⟩
  · exact absurd (h1.trans h3) (lt_irrefl _)
  · exact absurd h1 (by rw [h3]; exact lt_irrefl _)
  · exact absurd h3 (by rw [h1]; exact lt_irrefl _)
  · omega

theorem nearest_exists {R k : ℕ} {z : V} {n₀ : ℕ} (hn₀ : n₀ ∈ presAct L kt k)
    (hz : (restr M.G M.S).edist (L.x n₀) z ≤ (R : ℕ∞)) : ∃ n, presNearest M L kt R k z n := by
  classical
  obtain ⟨n₁, hn₁, hmin⟩ := exists_min_image (presAct L kt k)
    (fun n => (restr M.G M.S).edist (L.x n) z) ⟨n₀, hn₀⟩
  set S₀ := (presAct L kt k).filter
    (fun n => (restr M.G M.S).edist (L.x n) z = (restr M.G M.S).edist (L.x n₁) z) with hS₀
  have hne : S₀.Nonempty := ⟨n₁, mem_filter.2 ⟨hn₁, rfl⟩⟩
  have hm : S₀.min' hne ∈ presAct L kt k ∧ (restr M.G M.S).edist (L.x (S₀.min' hne)) z =
      (restr M.G M.S).edist (L.x n₁) z := mem_filter.1 (min'_mem S₀ hne)
  refine ⟨S₀.min' hne, hm.1, ?_, fun n' hn' => ?_⟩
  · rw [hm.2]; exact (hmin n₀ hn₀).trans hz
  · rcases lt_or_eq_of_le (hmin n' hn') with h | h
    · left; rw [hm.2]; exact h
    · right
      refine ⟨by rw [hm.2, h], min'_le _ _ (mem_filter.2 ⟨hn', h.symm⟩)⟩

/-- **Assignment to the nearest active pivot** (prescribed.tex §`treesigndrift`: "Sites farther
than `R` from all active sites have zero contribution"): `𝓛^{(R)} = Σ_n assigned_n`. -/
theorem drift_eq_sum_assigned {R : ℕ} (hR : 1 ≤ R) (A : Finset V) (k : ℕ) :
    presDrift M L kt (some R) A k = ∑ n ∈ presAct L kt k, presAssigned M L kt R A k n := by
  classical
  unfold presDrift presAssigned
  rw [Finset.sum_comm]
  refine sum_congr rfl fun z _ => ?_
  by_cases hz : ∃ n ∈ presAct L kt k, (restr M.G M.S).edist (L.x n) z ≤ (R : ℕ∞)
  · obtain ⟨n₀, hn₀, hz₀⟩ := hz
    obtain ⟨n, hn⟩ := nearest_exists M L kt hn₀ hz₀
    rw [sum_eq_single n]
    · rw [if_pos hn]
    · intro b _ hb
      rw [if_neg]
      exact fun h => hb (nearest_unique M L kt h hn)
    · intro h; exact absurd hn.1 h
  · push Not at hz
    have hU : ∀ n ∈ presAct L kt k, presUR M L (some R) n A k z = 0 := by
      intro n hn; simp only [presUR, if_neg (not_le.2 (hz n hn))]
    have hJ : presJ M L kt (some R) A k z = 1 := by
      unfold presJ
      rw [if_neg]
      · rw [prod_congr rfl fun n hn => by rw [hU n hn, add_zero, one_pow]]
        simp
      · rintro ⟨n, hn, h1⟩
        exact absurd (h1.trans (show (1 : ℕ∞) ≤ (R : ℕ∞) by exact_mod_cast hR)) (not_le.2 (hz n hn))
    have h1 : ∑ n ∈ presAct L kt k, (L.ex n : ℝ) * presUR M L (some R) n A k z = 0 :=
      sum_eq_zero fun n hn => by rw [hU n hn, mul_zero]
    have h2 : ∑ n ∈ presAct L kt k, (L.ex n : ℝ) * (presP M A k z - presPv M L n A k z) *
        presUR M L (some R) n A k z = 0 :=
      sum_eq_zero fun n hn => by rw [hU n hn, mul_zero]
    have h0 : presTerm M L kt (some R) A k z = 0 := by
      unfold presTerm; rw [hJ, h1, h2]; ring
    rw [h0]
    refine (sum_eq_zero fun n _ => ?_).symm
    rw [if_neg]
    exact fun h => absurd h.2.1 (not_le.2 (hz n h.1))

end assigned

/-! ### The tree instance -/

section inst

variable {d H : ℕ}

/-- The root. -/
def rootT : DTree d H := ⟨[], by simp⟩

/-- The `i`-th child (the vertex itself at the bottom layer). -/
def nxtT (v : DTree d H) (i : Fin d) : DTree d H :=
  if h : v.1.length < H then dChild v h i else v

/-- Activities: `λ_c` inside, `1/(d-1)` at the leaves (prescribed.tex Lemma `treesigndrift`). -/
def tb (d H : ℕ) (v : DTree d H) : ℝ := if v.1.length = H then 1 / ((d : ℝ) - 1) else lamc d

/-- The ray following the letters of `g` from the root. -/
def xr (z : Fin d) {M : ℕ} (g : Fin M → Fin d) (j : ℕ) : DTree d H :=
  path (nxtT (H := H)) rootT (ext z g) j

/-- The ray pivot list: `M+1` sites, the parent excluded (none at the root), one segment,
exponents `1` at both ends and `2` inside. -/
def rayL (z : Fin d) {M : ℕ} (g : Fin M → Fin d) : PresList (DTree d H) where
  N := M + 1
  x n := xr z g n
  u n := if n = 0 then none else some (xr z g (n - 1))
  start n := decide (n = 0)
  ex n := if n = 0 ∨ n = M then 1 else 2

theorem xr_len (z : Fin d) {M : ℕ} (g : Fin M → Fin d) :
    ∀ j, j ≤ H → (xr (H := H) z g j).1.length = j
  | 0, _ => rfl
  | j + 1, hj => by
    have ih := xr_len z g j (by omega)
    show (nxtT (xr z g j) (ext z g j)).1.length = j + 1
    unfold nxtT; rw [dif_pos (by omega)]; simp [dChild_val, ih]

theorem xr_succ (z : Fin d) {M : ℕ} (g : Fin M → Fin d) {j : ℕ} (hj : j < H) :
    xr (H := H) z g (j + 1) =
      dChild (xr z g j) (by rw [xr_len z g j hj.le]; exact hj) (ext z g j) := by
  show nxtT (xr z g j) (ext z g j) = _
  unfold nxtT; rw [dif_pos]

theorem xr_adj (z : Fin d) {M : ℕ} (g : Fin M → Fin d) {j : ℕ} (hj : j < H) :
    (dTreeG d H).Adj (xr z g j) (xr z g (j + 1)) := by
  rw [xr_succ z g hj]
  right
  exact ⟨by simp [dChild_val], rfl⟩

theorem xr_inj (z : Fin d) {M : ℕ} (g : Fin M → Fin d) {i j : ℕ} (hi : i ≤ H) (hj : j ≤ H)
    (h : xr (H := H) z g i = xr z g j) : i = j := by
  have := congrArg (fun v : DTree d H => v.1.length) h
  simp only [xr_len z g i hi, xr_len z g j hj] at this
  exact this

/-- `|height difference| ≤ edist`. -/
theorem len_le_edist (u v : DTree d H) :
    ((u.1.length - v.1.length + (v.1.length - u.1.length) : ℕ) : ℕ∞) ≤ (dTreeG d H).edist u v := by
  by_contra hlt
  push Not at hlt
  obtain ⟨D, hD⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_lt hlt)
  have h1 := dTreeG_len_of_edist (le_of_eq hD.symm)
  rw [← hD] at hlt
  have h2 : D < u.1.length - v.1.length + (v.1.length - u.1.length) := by exact_mod_cast hlt
  omega

theorem xr_edist (z : Fin d) {M : ℕ} (g : Fin M → Fin d) {i j : ℕ} (hi : i ≤ H) (hj : j ≤ H) :
    ((i - j + (j - i) : ℕ) : ℕ∞) ≤ (dTreeG d H).edist (xr z g i) (xr z g j) := by
  have := len_le_edist (xr (H := H) z g i) (xr z g j)
  rwa [xr_len z g i hi, xr_len z g j hj] at this

theorem tb_bounds (hd : 2 ≤ d) : ∀ x ∈ (univ : Finset (DTree d H)), 0 < tb d H x ∧ tb d H x ≤ lamc d := by
  intro x _
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  unfold tb
  split_ifs
  · have : (0 : ℝ) < d - 1 := by linarith
    exact ⟨by positivity, leaf_le_lamc hd⟩
  · exact ⟨lamc_pos hd, le_rfl⟩

theorem rdA_tb : rdA (univ : Finset (DTree d H)) (tb d H) = tb d H := by
  funext v; simp [rdA]

theorem presM_valid (hd : 2 ≤ d) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (presM (dTreeG d H) univ (tb d H) ε).Valid :=
  ⟨fun v => by
    show 0 ≤ rdA univ (tb d H) v
    rw [rdA_tb]; exact (tb_bounds hd v (mem_univ v)).1.le, hε0, hε1⟩

/-- The occupancy of the root in `W` is its forward occupancy. -/
theorem sub_root (W : Finset (DTree d H)) : sub W rootT = W := by
  ext w; rw [mem_sub]; simp [rootT, List.nil_suffix]

/-- Excluding the parent separates the forward subtree (prescribed.tex: "surviving child branches
are exactly the forward cavities"). -/
theorem occf_erase_par {a : DTree d H → ℝ} (ha : ∀ v, 0 ≤ a v) (W : Finset (DTree d H))
    {x p : DTree d H} (hx : x.1 ≠ []) (hp : p.1 = x.1.tail) :
    SCGen.occf (dTreeG d H) a (W.erase p) x = SCGen.occf (dTreeG d H) a (sub W x) x := by
  have hpx : ¬ x.1 <:+ p.1 := by
    rw [hp]; apply not_suffix_of_lt
    rw [List.length_tail]; have := List.length_pos_iff.2 hx; omega
  have hXsub : sub W x ⊆ W.erase p := by
    intro w hw
    rw [mem_sub] at hw
    rw [mem_erase]
    exact ⟨by rintro rfl; exact hpx hw.2, hw.1⟩
  rw [show W.erase p = sub W x ∪ (W.erase p \ sub W x) from (union_sdiff_of_subset hXsub).symm]
  refine occf_union disjoint_sdiff ?_ ha ?_
  · intro u hu w hw huw
    rw [mem_sdiff, mem_erase] at hw
    have hw' : ¬ x.1 <:+ w.1 := fun h => hw.2 (mem_sub.2 ⟨hw.1.2, h⟩)
    obtain ⟨-, e⟩ := adj_out huw (mem_sub.1 hu).2 hw'
    exact hw.1.1 (Subtype.ext (e.trans hp.symm))
  · intro h
    rw [mem_sdiff, mem_erase] at h
    exact h.2 (mem_sub.2 ⟨h.1.2, List.suffix_refl _⟩)

/-- **`π_n` on the ray** is the forward occupancy of `x_n` in the available set. -/
theorem presOcc_ray (hd : 2 ≤ d) (z : Fin d) {M : ℕ} (g : Fin M → Fin d) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (A : Finset (DTree d H)) (k : ℕ) {n : ℕ} (hn : n ≤ H) :
    presOcc (presM (dTreeG d H) univ (tb d H) ε) (rayL z g) n A k =
      SCGen.occf (dTreeG d H) ((presM (dTreeG d H) univ (tb d H) ε).actK k)
        (sub ((presM (dTreeG d H) univ (tb d H) ε).avail A) (xr z g n)) (xr z g n) := by
  have ha := SCClock.ClockData.actK_nonneg (presM_valid (H := H) hd hε0 hε1) k
  unfold presOcc presK
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0
    have hu : (rayL (H := H) z g).u 0 = none := by simp [rayL]
    rw [hu]
    show SCGen.occf (dTreeG d H) _ _ (xr z g 0) = _
    rw [show xr (H := H) z g 0 = rootT from rfl, sub_root]
  · have hu : (rayL (H := H) z g).u n = some (xr z g (n - 1)) := by
      simp [rayL, show n ≠ 0 by omega]
    rw [hu]
    show SCGen.occf (dTreeG d H) _ _ (xr z g n) = _
    have hs := xr_succ (H := H) z g (j := n - 1) (by omega)
    rw [show n - 1 + 1 = n by omega] at hs
    refine occf_erase_par ha _ ?_ ?_
    · rw [hs]; simp [dChild_val]
    · rw [hs]; simp [dChild_val]

/-- The step weight of the ray product: `d² π(v) π(child)`. -/
def wF (a : DTree d H → ℝ) (W : Finset (DTree d H)) (v : DTree d H) (i : Fin d) : ℝ :=
  if h : v.1.length < H then (d : ℝ) ^ 2 * SCGen.occf (dTreeG d H) a (sub W v) v *
    SCGen.occf (dTreeG d H) a (sub W (dChild v h i)) (dChild v h i) else 0

/-- The exponents `1, 2, …, 2, 1` give the product of consecutive pairs. -/
theorem prod_ends (q : ℕ → ℝ) {M : ℕ} (hM : 1 ≤ M) :
    ∏ n ∈ range (M + 1), q n ^ (if n = 0 ∨ n = M then 1 else 2) =
      ∏ j ∈ range M, (q j * q (j + 1)) := by
  have e : ∀ n ∈ range (M + 1), q n ^ (if n = 0 ∨ n = M then 1 else 2) =
      q n ^ (if n < M then 1 else 0) * q n ^ (if 1 ≤ n then 1 else 0) := by
    intro n hn
    rw [mem_range] at hn
    rw [← pow_add]
    congr 1
    split_ifs <;> omega
  rw [prod_congr rfl e, prod_mul_distrib, prod_mul_distrib, prod_range_succ, prod_range_succ' _ M]
  have h1 : ∏ x ∈ range M, q x ^ (if x < M then 1 else 0) = ∏ j ∈ range M, q j :=
    prod_congr rfl fun j hj => by rw [if_pos (mem_range.1 hj), pow_one]
  have h2 : ∏ x ∈ range M, q (x + 1) ^ (if 1 ≤ x + 1 then 1 else 0) = ∏ j ∈ range M, q (j + 1) :=
    prod_congr rfl fun j _ => by rw [if_pos (by omega), pow_one]
  rw [h1, h2]
  simp

/-- **`Y_1` on the ray** as a product of step weights. -/
theorem presY_ray_one (hd : 2 ≤ d) (z : Fin d) {M : ℕ} (hM : 1 ≤ M) (hMH : M < H)
    (g : Fin M → Fin d) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (N : Finset (DTree d H)) :
    presY d (presM (dTreeG d H) univ (tb d H) ε) (rayL z g) (fun _ => 1) [N] =
      ∏ j ∈ range M, wF ((presM (dTreeG d H) univ (tb d H) ε).actK 1)
        ((presM (dTreeG d H) univ (tb d H) ε).avail (SCClock.annSet [N]))
        (path nxtT rootT (ext z g) j) (ext z g j) := by
  unfold presY
  simp only [List.length_singleton, min_self]
  have hrp : recPre [N] 1 = [N] := by simp [recPre]
  rw [hrp]
  show ∏ n ∈ range (M + 1), _ = _
  rw [show (fun n => ((d : ℝ) * presOcc (presM (dTreeG d H) univ (tb d H) ε) (rayL z g) n
      (SCClock.annSet [N]) 1) ^ (rayL (H := H) z g).ex n) =
      (fun n => ((d : ℝ) * presOcc (presM (dTreeG d H) univ (tb d H) ε) (rayL z g) n
      (SCClock.annSet [N]) 1) ^ (if n = 0 ∨ n = M then 1 else 2)) from rfl, prod_ends _ hM]
  refine prod_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  rw [presOcc_ray hd z g hε0 hε1 _ _ (by omega), presOcc_ray hd z g hε0 hε1 _ _ (by omega)]
  have hlen : (path nxtT rootT (ext z g) j : DTree d H).1.length < H := by
    rw [show (path nxtT rootT (ext z g) j : DTree d H) = xr z g j from rfl,
      xr_len z g j (by omega)]; omega
  unfold wF
  rw [dif_pos hlen]
  have hs := xr_succ (H := H) z g (j := j) (by omega)
  rw [hs]
  simp only [xr]
  ring

/-- `Y_0 = 1` on the ray: every forward occupancy is `1/d` at time zero. -/
theorem presY_ray_zero (hd : 2 ≤ d) (z : Fin d) {M : ℕ} (hMH : M < H) (g : Fin M → Fin d)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (kt : ℕ → ℕ) :
    presY d (presM (dTreeG d H) univ (tb d H) ε) (rayL z g) kt [] = 1 := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  unfold presY
  refine prod_eq_one fun n hn => ?_
  rw [mem_range] at hn
  simp only [List.length_nil, Nat.zero_le, min_eq_left]
  have hrp : recPre ([] : List (Finset (DTree d H))) 0 = [] := rfl
  rw [hrp, presOcc_ray hd z g hε0 hε1 _ _ (show n ≤ H by simp [rayL] at hn; omega)]
  rw [show SCClock.annSet ([] : List (Finset (DTree d H))) = ∅ from rfl,
    SCClock.ClockData.avail_empty, SCClock.ClockData.actK_zero]
  show ((d : ℝ) * SCGen.occf (dTreeG d H) (rdA univ (tb d H)) (sub univ _) _) ^ _ = 1
  rw [rdA_tb, occ_fixed hd (tb d H) (fun v => rfl), mul_one_div_cancel hd0, one_pow]

/-! ### The averaged one-step bound -/

/-- The default letter. -/
def z0 (hd : 2 ≤ d) : Fin d := ⟨0, by omega⟩

theorem occf_le_pbar (hd : 2 ≤ d) {a : DTree d H → ℝ} (ha : ∀ v, 0 ≤ a v)
    (hal : ∀ v, a v ≤ lamc d) (T : Finset (DTree d H)) (v : DTree d H) :
    0 ≤ SCGen.occf (dTreeG d H) a T v ∧ SCGen.occf (dTreeG d H) a T v ≤ lamc d / (1 + lamc d) := by
  have h1 := SCPositive.ext_dom_one_sub_occf (G := dTreeG d H) ha T v
  have h2 := SCGen.vacf_bounds (G := dTreeG d H) ha hal T v
  have hl := lamc_pos hd
  constructor
  · linarith [h2.2]
  · have : lamc d / (1 + lamc d) = 1 - 1 / (1 + lamc d) := by field_simp; ring
    linarith [h2.1]

theorem wF_nonneg (hd : 2 ≤ d) {a : DTree d H → ℝ} (ha : ∀ v, 0 ≤ a v)
    (hal : ∀ v, a v ≤ lamc d) (W : Finset (DTree d H)) (v : DTree d H) (i : Fin d) :
    0 ≤ wF a W v i := by
  unfold wF
  split_ifs
  · have := (occf_le_pbar hd ha hal (sub W v) v).1
    have := (occf_le_pbar hd ha hal (sub W (dChild v ‹_› i)) (dChild v ‹_› i)).1
    positivity
  · exact le_rfl

/-- **The row bound** from the powered angular inequality (prescribed.tex: "(raised) applies at
each step including the root, whose initial number of slots is `d`"): at parent activity
`λ_c e^{-t}`, `Σ_i d² π(v) p_i ≤ d e^{-2ht}`. -/
theorem row_bound (hd : 2 ≤ d) {ρ c' : ℝ} (hρ : 2 < ρ) (hc' : 0 < c')
    (hraise : ∀ b : ℝ, 2 ≤ b → b ≤ ρ → ∀ lam s : ℝ, 0 ≤ lam → lam ≤ lamc d → 0 ≤ s →
      ∀ p : Fin d → ℝ, (∀ i, 0 ≤ p i) → (∀ i, p i ≤ lamc d / (1 + lamc d)) →
        SCAng.rowMean b (fun i => Real.exp (SCAng.scH d * min s 1) *
          SCAng.angW d (lam * Real.exp (-s)) p i) ≤ 1 - c' * SCAng.angDef p)
    {a : DTree d H → ℝ} (ha : ∀ v, 0 ≤ a v) (hal : ∀ v, a v ≤ lamc d) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) (hat : ∀ v : DTree d H, v.1.length < H → a v = lamc d * Real.exp (-t))
    (W : Finset (DTree d H)) (v : DTree d H) :
    ∑ i, wF a W v i ≤ d * Real.exp (-(2 * SCAng.scH d * t)) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hB0 : 0 ≤ (d : ℝ) * Real.exp (-(2 * SCAng.scH d * t)) := by positivity
  by_cases hv : v.1.length < H
  swap
  · simp only [wF, dif_neg hv, sum_const_zero]; exact hB0
  by_cases hvW : v ∈ W
  swap
  · simp only [wF, dif_pos hv, occ_notMem W hvW, mul_zero, zero_mul, sum_const_zero]; exact hB0
  set p : Fin d → ℝ := fun i => SCGen.occf (dTreeG d H) a (sub W (dChild v hv i)) (dChild v hv i)
    with hp
  have hp0 : ∀ i, 0 ≤ p i := fun i => (occf_le_pbar hd ha hal _ _).1
  have hpb : ∀ i, p i ≤ lamc d / (1 + lamc d) := fun i => (occf_le_pbar hd ha hal _ _).2
  have hrec := occ_rec ha W v hv hvW
  have hP : parentOcc (lamc d * Real.exp (-t)) p = SCGen.occf (dTreeG d H) a (sub W v) v := by
    rw [hrec, hat v hv]
  have hP0 : 0 ≤ parentOcc (lamc d * Real.exp (-t)) p := by
    rw [hP]; exact (occf_le_pbar hd ha hal _ _).1
  have hw : ∀ i, wF a W v i = (d : ℝ) ^ 2 * (parentOcc (lamc d * Real.exp (-t)) p * p i) := by
    intro i
    unfold wF
    rw [dif_pos hv]
    show (d : ℝ) ^ 2 * SCGen.occf (dTreeG d H) a (sub W v) v * p i = _
    rw [← hP]; ring
  have hr := hraise 2 le_rfl hρ.le (lamc d) t (lamc_pos hd).le le_rfl ht0 p hp0 hpb
  have hdef : 0 ≤ SCAng.angDef p := by unfold SCAng.angDef; positivity
  have hsq : ∀ i, (Real.exp (SCAng.scH d * min t 1) * SCAng.angW d (lamc d * Real.exp (-t)) p i) ^
      (2 : ℝ) = Real.exp (2 * SCAng.scH d * t) * wF a W v i := by
    intro i
    rw [Real.rpow_two, min_eq_left ht1, SCAng.angW, mul_pow, mul_pow,
      Real.sq_sqrt (mul_nonneg hP0 (hp0 i)), hw i, ← Real.exp_nat_mul]
    push_cast; ring_nf
  have hEE : Real.exp (-(2 * SCAng.scH d * t)) * Real.exp (2 * SCAng.scH d * t) = 1 := by
    rw [← Real.exp_add]; simp
  have hrm : SCAng.rowMean 2 (fun i => Real.exp (SCAng.scH d * min t 1) *
      SCAng.angW d (lamc d * Real.exp (-t)) p i) =
      (d : ℝ)⁻¹ * (Real.exp (2 * SCAng.scH d * t) * ∑ i, wF a W v i) := by
    unfold SCAng.rowMean
    simp only [hsq, ← mul_sum]
  rw [hrm] at hr
  have hS0 : 0 ≤ ∑ i, wF a W v i := sum_nonneg fun i _ => wF_nonneg hd ha hal W v i
  calc ∑ i, wF a W v i
      = (d : ℝ) * Real.exp (-(2 * SCAng.scH d * t)) *
          ((d : ℝ)⁻¹ * (Real.exp (2 * SCAng.scH d * t) * ∑ i, wF a W v i)) := by
        rw [show (d : ℝ) * Real.exp (-(2 * SCAng.scH d * t)) *
            ((d : ℝ)⁻¹ * (Real.exp (2 * SCAng.scH d * t) * ∑ i, wF a W v i)) =
            ((d : ℝ) * (d : ℝ)⁻¹) * (Real.exp (-(2 * SCAng.scH d * t)) *
              Real.exp (2 * SCAng.scH d * t)) * ∑ i, wF a W v i by ring,
          hEE, mul_inv_cancel₀ hd0]
        ring
    _ ≤ (d : ℝ) * Real.exp (-(2 * SCAng.scH d * t)) * 1 := by
        refine mul_le_mul_of_nonneg_left (hr.trans ?_) hB0
        nlinarith
    _ = _ := mul_one _

/-- **Averaging over rays** of the one-step product (prescribed.tex Lemma `treesigndrift`). -/
theorem avg_bound (hd : 2 ≤ d) {M : ℕ} (hM : 1 ≤ M) (hMH : M < H) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε ≤ 1 / 2) (N : Finset (DTree d H)) :
    ∑ g : Fin M → Fin d, presY d (presM (dTreeG d H) univ (tb d H) ε) (rayL (z0 hd) g)
        (fun _ => 1) [N] ≤
      ((d : ℝ) * Real.exp (-(2 * SCAng.scH d * SCClock.gridT ε 1))) ^ M := by
  have hl := lamc_pos hd
  have hp0 : (0 : ℝ) ≤ lamc d / (1 + lamc d) := by positivity
  have hp1 : lamc d / (1 + lamc d) < 1 := by rw [div_lt_one (by linarith)]; linarith
  obtain ⟨ρ, c', hρ, hc', hraise⟩ := SCAng.c5t_raised hd hp0 hp1
  have hV := presM_valid (H := H) hd hε0.le (by linarith)
  have hε1' : ε < 1 := by linarith
  have htb := SCClock.gridT_bounds hε1' 1
  simp only [Nat.cast_one, one_mul] at htb
  have ht0 : 0 ≤ SCClock.gridT ε 1 := by linarith [htb.1]
  have ht1 : SCClock.gridT ε 1 ≤ 1 := by
    have h2 := htb.2
    have : ε / (1 - ε) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  have ha : ∀ v, 0 ≤ (presM (dTreeG d H) univ (tb d H) ε).actK 1 v :=
    SCClock.ClockData.actK_nonneg hV 1
  have hact : ∀ v, (presM (dTreeG d H) univ (tb d H) ε).actK 1 v =
      tb d H v * Real.exp (-(SCClock.gridT ε 1)) := by
    intro v
    rw [SCClock.ClockData.actK_eq_exp hε1']
    show (if v ∈ (univ : Finset (DTree d H)) then rdA univ (tb d H) v *
      Real.exp (-SCClock.gridT ε 1) else rdA univ (tb d H) v) = _
    rw [if_pos (mem_univ v), rdA_tb]
  have hal : ∀ v, (presM (dTreeG d H) univ (tb d H) ε).actK 1 v ≤ lamc d := by
    intro v
    rw [hact v]
    have h1 := tb_bounds (H := H) hd v (mem_univ v)
    have h2 : Real.exp (-(SCClock.gridT ε 1)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    nlinarith [Real.exp_pos (-(SCClock.gridT ε 1))]
  have hat : ∀ v : DTree d H, v.1.length < H →
      (presM (dTreeG d H) univ (tb d H) ε).actK 1 v = lamc d * Real.exp (-(SCClock.gridT ε 1)) := by
    intro v hv
    rw [hact v]; unfold tb; rw [if_neg (by omega)]
  simp only [presY_ray_one hd _ hM hMH _ hε0.le (by linarith) N]
  exact ray_sum_le _ nxtT _ (wF_nonneg hd ha hal _)
    (row_bound hd hρ hc' hraise ha hal ht0 ht1 hat _) M rootT

/-- The scalar step of `exists_good_ray`: `1 + εL ≤ e^{-2htM} + ε²K` with `ε ≤ t ≤ 2ε` small gives
`L ≤ -2hM + 1`. -/
theorem final_alg {h M ε t L Ks Q E : ℝ} (hh0 : 0 < h) (hM0 : 0 ≤ M) (hε0 : 0 < ε)
    (ht_lo : ε ≤ t) (ht_hi : t ≤ 2 * ε) (hε4 : ε * (4 * h * M + 1) ≤ 1) (hεQ : ε * (Q + 1) ≤ 1)
    (hQ : Q = 16 * h ^ 2 * M ^ 2 + Ks) (hs : 1 + ε * L ≤ E + ε ^ 2 * Ks)
    (hE : E ≤ Real.exp (-(2 * h * t * M))) : L ≤ -(2 * h * M) + 1 := by
  have hFa : 2 * h * M * ε ≤ 2 * h * M * t := mul_le_mul_of_nonneg_left ht_lo (by positivity)
  have hFb : 2 * h * M * t ≤ 2 * h * M * (2 * ε) := mul_le_mul_of_nonneg_left ht_hi (by positivity)
  have hx0 : 0 ≤ 2 * h * t * M := by
    have : 0 ≤ t := by linarith
    positivity
  have hx1 : 2 * h * t * M ≤ 1 := by nlinarith
  have hex : Real.exp (-(2 * h * t * M)) ≤ 1 - 2 * h * t * M + (2 * h * t * M) ^ 2 := by
    have h3 := Real.abs_exp_sub_one_sub_id_le (x := -(2 * h * t * M))
      (by rw [abs_neg, abs_of_nonneg hx0]; exact hx1)
    have h4 := (abs_le.1 h3).2
    nlinarith
  have hx2 : (2 * h * t * M) ^ 2 ≤ (4 * h * ε * M) ^ 2 :=
    pow_le_pow_left₀ hx0 (by nlinarith) 2
  have hmain : ε * L ≤ ε * (-(2 * h * M) + ε * Q) := by
    rw [hQ]; nlinarith
  have h5 := le_of_mul_le_mul_left hmain hε0
  have h6 : ε * Q ≤ 1 := by nlinarith
  linarith

/-- **The drift sign at time zero on some ray** (prescribed.tex Lemma `treesigndrift`: "The initial
product is one, so its relative drift at time zero is at most `-2γ(n-1)`"), from PRESC-EXP. -/
theorem exists_good_ray (hd : 2 ≤ d) (H_exp : PrescDriftExpStmt d) {M : ℕ} (hM : 1 ≤ M)
    (hMH : M < H) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ ∃ g : Fin M → Fin d,
      presDrift (presM (dTreeG d H) univ (tb d H) ε) (rayL (z0 hd) g) (fun _ => 1) none ∅ 0 ≤
        -(2 * SCAng.scH d * M) + 1 := by
  have hpos : ∀ x ∈ (univ : Finset (DTree d H)), 0 < tb d H x :=
    fun x hx => (tb_bounds hd x hx).1
  have hL : ∀ g : Fin M → Fin d, ∀ n < (rayL (H := H) (z0 hd) g).N,
      (rayL (H := H) (z0 hd) g).x n ∈ (univ : Finset (DTree d H)) ∧
        1 ≤ (rayL (H := H) (z0 hd) g).ex n ∧
        ∀ y, (rayL (H := H) (z0 hd) g).u n = some y →
          (dTreeG d H).Adj y ((rayL (H := H) (z0 hd) g).x n) := by
    intro g n hn
    have hn' : n < M + 1 := hn
    refine ⟨mem_univ _, by simp only [rayL]; split_ifs <;> omega, fun y hy => ?_⟩
    simp only [rayL] at hy
    split_ifs at hy with h0
    cases hy
    have := xr_adj (H := H) (z0 hd) g (j := n - 1) (by omega)
    rwa [show n - 1 + 1 = n by omega] at this
  choose K₀ hK₀ hexp using fun g : Fin M → Fin d =>
    H_exp (DTree d H) (dTreeG d H) univ (tb d H) hpos (rayL (z0 hd) g) (hL g)
  have hh0 : 0 < SCAng.scH d := SCAng.scH_pos hd
  have hKs0 : 0 ≤ ∑ g, K₀ g := sum_nonneg fun g _ => hK₀ g
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  set Q : ℝ := 16 * SCAng.scH d ^ 2 * (M : ℝ) ^ 2 + ∑ g, K₀ g with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set ε : ℝ := min (1 / 2 : ℝ) (min (1 / (4 * SCAng.scH d * M + 1)) (1 / (Q + 1))) with hεdef
  have hε0 : 0 < ε := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hε12 : ε ≤ 1 / 2 := min_le_left _ _
  have hε4 : ε ≤ 1 / (4 * SCAng.scH d * M + 1) := (min_le_right _ _).trans (min_le_left _ _)
  have hεQ : ε ≤ 1 / (Q + 1) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε, hε0, hε12, ?_⟩
  have hV := presM_valid (H := H) hd hε0.le (by linarith)
  have hstep : ∀ g : Fin M → Fin d, 1 + ε * presDrift (presM (dTreeG d H) univ (tb d H) ε) (rayL (z0 hd) g)
      (fun _ => 1) none ∅ 0 ≤ (∑ N ∈ (univ : Finset (DTree d H)).powerset,
        (presM (dTreeG d H) univ (tb d H) ε).transProb ∅ 0 N *
          presY d (presM (dTreeG d H) univ (tb d H) ε) (rayL (z0 hd) g) (fun _ => 1) [N]) +
        ε ^ 2 * ∑ g, K₀ g := by
    intro g
    have hr : ([] : List (Finset (DTree d H))) ∈ (presM (dTreeG d H) univ (tb d H) ε).recs 0 := by
      simp [SCClock.ClockData.recs]
    have hrp : (presM (dTreeG d H) univ (tb d H) ε).recordProb [] ≠ 0 := by
      have := SCClock.ClockData.sum_recordProb hV 0
      simp only [SCClock.ClockData.recs, sum_singleton] at this
      rw [this]; norm_num
    have h := hexp g ε hε0 hε12 (fun _ => 1) 0 (by simp [SCClock.gridT]) [] hr hrp
    rw [presY_ray_zero hd (z0 hd) hMH g hε0.le (by linarith)] at h
    have hKg : K₀ g ≤ ∑ g, K₀ g := single_le_sum (fun g _ => hK₀ g) (mem_univ g)
    have h1 := (abs_le.1 h).1
    have h2 : ε ^ 2 * K₀ g ≤ ε ^ 2 * ∑ g, K₀ g := mul_le_mul_of_nonneg_left hKg (by positivity)
    change -(ε ^ 2 * K₀ g * 1) ≤ (∑ N ∈ (univ : Finset (DTree d H)).powerset,
        (presM (dTreeG d H) univ (tb d H) ε).transProb ∅ 0 N *
          presY d (presM (dTreeG d H) univ (tb d H) ε) (rayL (z0 hd) g) (fun _ => 1) [N]) -
        1 * (1 + ε * presDrift (presM (dTreeG d H) univ (tb d H) ε) (rayL (z0 hd) g)
          (fun _ => 1) none ∅ 0) at h1
    linarith
  have hsum1 : ∑ N ∈ (univ : Finset (DTree d H)).powerset,
      (presM (dTreeG d H) univ (tb d H) ε).transProb ∅ 0 N = 1 :=
    SCClock.ClockData.sum_transProb hV (by simp [indepSets, IsIndep]) 0
  have hP0 : ∀ N, 0 ≤ (presM (dTreeG d H) univ (tb d H) ε).transProb ∅ 0 N :=
    SCClock.ClockData.transProb_nonneg hV ∅ 0
  have havg : ∑ g : Fin M → Fin d, (∑ N ∈ (univ : Finset (DTree d H)).powerset,
        (presM (dTreeG d H) univ (tb d H) ε).transProb ∅ 0 N *
          presY d (presM (dTreeG d H) univ (tb d H) ε) (rayL (z0 hd) g) (fun _ => 1) [N]) ≤
      ∑ _g : Fin M → Fin d, Real.exp (-(2 * SCAng.scH d * SCClock.gridT ε 1)) ^ M := by
    rw [sum_comm]
    calc ∑ N ∈ (univ : Finset (DTree d H)).powerset, ∑ g : Fin M → Fin d,
          (presM (dTreeG d H) univ (tb d H) ε).transProb ∅ 0 N *
            presY d (presM (dTreeG d H) univ (tb d H) ε) (rayL (z0 hd) g) (fun _ => 1) [N]
        ≤ ∑ N ∈ (univ : Finset (DTree d H)).powerset,
          (presM (dTreeG d H) univ (tb d H) ε).transProb ∅ 0 N *
            ((d : ℝ) * Real.exp (-(2 * SCAng.scH d * SCClock.gridT ε 1))) ^ M :=
          sum_le_sum fun N _ => by
            rw [← mul_sum]
            exact mul_le_mul_of_nonneg_left (avg_bound hd hM hMH hε0 hε12 N) (hP0 N)
      _ = ((d : ℝ) * Real.exp (-(2 * SCAng.scH d * SCClock.gridT ε 1))) ^ M := by
          rw [← sum_mul, hsum1, one_mul]
      _ = _ := by
          rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
            nsmul_eq_mul, mul_pow]
          push_cast; ring
  obtain ⟨g, -, hg⟩ := exists_le_of_sum_le ⟨fun _ => z0 hd, mem_univ _⟩ havg
  refine ⟨g, ?_⟩
  have hs := hstep g
  have hε1' : ε < 1 := by linarith
  have htb := SCClock.gridT_bounds hε1' 1
  simp only [Nat.cast_one, one_mul] at htb
  have ht_hi : SCClock.gridT ε 1 ≤ 2 * ε := by
    have h2 := htb.2
    have : ε / (1 - ε) ≤ 2 * ε := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  have hexp_eq : Real.exp (-(2 * SCAng.scH d * SCClock.gridT ε 1)) ^ M =
      Real.exp (-(2 * SCAng.scH d * SCClock.gridT ε 1 * M)) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hexp_eq] at hg
  have hε4' : ε * (4 * SCAng.scH d * M + 1) ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hε4; exact hε4
  have hεQ' : ε * (Q + 1) ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hεQ; exact hεQ
  exact final_alg hh0 hM0 hε0 htb.1 ht_hi hε4' hεQ' hQ hs hg

/-! ### The ray instance satisfies the hypotheses of PRESC-TRUNC and `IsBulk` -/

theorem ray_geom {M : ℕ} (hMH : M < H) (z : Fin d) (g : Fin M → Fin d) {S : ℕ} (hS2 : 2 ≤ S)
    (hSM : M + 1 ≤ S) : PrescGeom d (dTreeG d H) univ S (rayL z g) := by
  refine ⟨hS2, hSM, fun n _ => mem_univ _, fun n₁ h₁ n₂ h₂ e => ?_, fun n _ => ?_,
    fun n₁ h₁ n₂ h₂ => ?_⟩
  · have h₁' : n₁ < M + 1 := h₁
    have h₂' : n₂ < M + 1 := h₂
    exact xr_inj z g (by omega) (by omega) e
  · rw [restr_univ_eq]; intro y c hc; exact absurd hc (dTreeG_noCycle d H y c)
  · have h₁' : n₁ < M + 1 := h₁
    have h₂' : n₂ < M + 1 := h₂
    rw [restr_univ_eq]
    exact (Nat.cast_le.2 (min_le_left _ _)).trans (xr_edist z g (by omega) (by omega))

theorem ray_state (_hd : 2 ≤ d) {M : ℕ} (hMH : M < H) (z : Fin d) (g : Fin M → Fin d) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) {S : ℕ} (hS2 : 2 ≤ S) (hSM : M + 1 ≤ S) :
    PrescState d (dTreeG d H) univ (tb d H) S (rayL z g) ε (fun _ => 1) ∅ 0 := by
  refine ⟨ray_geom hMH z g hS2 hSM, fun n hn => ?_, hε0, hε1, by simp [SCClock.gridT],
    by simp [indepSets, IsIndep], fun n hn => ?_⟩
  · have hn' : n < M + 1 := hn
    show tb d H (xr z g n) = lamc d
    unfold tb; rw [if_neg (by rw [xr_len z g n (by omega)]; omega)]
  · have hn' : n < M + 1 := mem_range.1 (mem_filter.1 hn).1
    unfold presK
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      have hu : (rayL (H := H) z g).u 0 = none := by simp [rayL]
      rw [hu]
      simp [SCClock.ClockData.mem_avail, presM]
    · have hu : (rayL (H := H) z g).u n = some (xr z g (n - 1)) := by
        simp [rayL, show n ≠ 0 by omega]
      rw [hu, mem_erase]
      refine ⟨fun e => ?_, by simp [SCClock.ClockData.mem_avail, presM]⟩
      have := xr_inj (H := H) z g (i := n) (j := n - 1) (by omega) (by omega) e
      omega

theorem ray_treecase {M : ℕ} (hMH : M < H) (z : Fin d) (g : Fin M → Fin d) :
    PrescTreeCase (dTreeG d H) univ (rayL z g) := by
  refine ⟨?_, fun n₁ h₁ n₂ h₂ => ?_⟩
  · rw [restr_univ_eq]; exact dTreeG_noCycle d H
  · have h₁' : n₁ < M + 1 := h₁
    have h₂' : n₂ < M + 1 := h₂
    rw [restr_univ_eq]
    exact xr_edist z g (by omega) (by omega)

/-- **The interior ray pivots are bulk** (prescribed.tex: "Along the interior, local probabilities
converge to those with the critical messages"). -/
theorem ray_bulk (_hd : 2 ≤ d) {R D M : ℕ} (hH : H = M + D + 1) (z : Fin d) (g : Fin M → Fin d)
    (ε : ℝ) {n : ℕ} (hlo : D + 2 * R + 3 ≤ n) (hhi : n + 2 * R + 3 ≤ M) :
    IsBulk (presM (dTreeG d H) univ (tb d H) ε) (rayL z g) (fun _ => 1) d R D ∅ 0 n := by
  have hG : restr (presM (dTreeG d H) univ (tb d H) ε).G (presM (dTreeG d H) univ (tb d H) ε).S =
      dTreeG d H := restr_univ_eq _
  refine ⟨?_, ?_, by omega, show n + 2 * R + 2 < M + 1 by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [presAct, rayL, mem_filter, mem_range]; omega
  · simp [SCClock.ClockData.mem_avail, presM]
  · intro n' h1 h2
    refine ⟨rfl, ?_⟩
    show (if n' = 0 ∨ n' = M then 1 else 2) = 2
    rw [if_neg (by omega)]
  · intro n' h1 h2
    have hn1 : n' ≠ 0 := by omega
    refine ⟨by simp [rayL, hn1], by simp [rayL, hn1], ?_⟩
    rw [hG]
    have := xr_adj (H := H) z g (j := n' - 1) (by omega)
    rwa [show n' - 1 + 1 = n' by omega] at this
  · intro n₁ n₂ h1 h2 h3 h4 e
    exact xr_inj z g (by omega) (by omega) e
  · intro n' hn' h
    have hn'' : n' < M + 1 := by
      simp only [presAct, rayL, mem_filter, mem_range] at hn'; omega
    rw [hG]
    refine lt_of_lt_of_le ?_ (xr_edist z g (i := n) (j := n') (by omega) (by omega))
    exact_mod_cast (by omega : 2 * R + 2 < n - n' + (n' - n))
  · rw [hG]; intro y c hc; exact absurd hc (dTreeG_noCycle d H y c)
  · intro y hy
    rw [hG] at hy
    change (restr (dTreeG d H) univ).degree y = d + 1 ∧ _
    rw [restr_univ_degree]
    have hlen := dTreeG_len_of_edist hy
    rw [show (rayL (H := H) z g).x n = xr z g n from rfl, xr_len z g n (by omega)] at hlen
    refine ⟨dTreeG_degree_eq d H y (by omega) (by omega), ?_⟩
    show rdA univ (tb d H) y = lamc d
    rw [rdA_tb]; unfold tb; rw [if_neg (by omega)]
  · intro y hy; simp at hy

end inst

/-- At most `D + 4R + 6` ray pivots are not bulk. -/
theorem nonbulk_card (D R M : ℕ) :
    ((range (M + 1)).filter (fun n => ¬ (D + 2 * R + 3 ≤ n ∧ n + 2 * R + 3 ≤ M))).card ≤
      D + 4 * R + 6 := by
  calc ((range (M + 1)).filter (fun n => ¬ (D + 2 * R + 3 ≤ n ∧ n + 2 * R + 3 ≤ M))).card
      ≤ (range (D + 2 * R + 3) ∪ Ico (M - (2 * R + 2)) (M + 1)).card := by
        refine card_le_card fun n hn => ?_
        rw [mem_filter, mem_range] at hn
        rw [mem_union, mem_range, mem_Ico]
        omega
    _ ≤ (range (D + 2 * R + 3)).card + (Ico (M - (2 * R + 2)) (M + 1)).card := card_union_le _ _
    _ ≤ D + 4 * R + 6 := by rw [card_range, Nat.card_Ico]; omega

/-- The final count (prescribed.tex: "Dividing by `n` and taking `R` sufficiently large"). -/
theorem count_alg {b nb m bR X θ CR SB SN Lt Q K : ℝ} (hθ : 0 < θ) (hb0 : 0 ≤ b) (hnb0 : 0 ≤ nb)
    (hbn : b + nb = m) (hnbK : nb ≤ K) (hCR : 0 ≤ CR)
    (h1 : b * (bR - θ / 2) ≤ SB) (h2 : nb * -CR ≤ SN) (hsum : SB + SN ≤ Lt)
    (hLt : Lt = m * X + Q - K * (CR + |X| + θ / 2)) (hQ : Q < m * (θ / 2)) (hcon : X + θ < bR) :
    False := by
  have F8 : b * (X + θ / 2) ≤ b * (bR - θ / 2) := mul_le_mul_of_nonneg_left (by linarith) hb0
  have F5a : nb * (CR + X + θ / 2) ≤ nb * (CR + |X| + θ / 2) :=
    mul_le_mul_of_nonneg_left (by linarith [le_abs_self X]) hnb0
  have F5b : nb * (CR + |X| + θ / 2) ≤ K * (CR + |X| + θ / 2) :=
    mul_le_mul_of_nonneg_right hnbK (by linarith [abs_nonneg X])
  have e1 : b * (X + θ / 2) = m * (X + θ / 2) - nb * (X + θ / 2) := by rw [← hbn]; ring
  nlinarith

end TSAux

open Finset TSAux

/-- **[PRESC-SIGN] (C23)** (prescribed.tex Lemma `treesigndrift`; clocks.md (C23)): every bulk value
is `≤ −c_*` for `R ≥ R₁`, with `c_* = scH d`. -/
theorem presc_tree_sign_proof {d : ℕ} (hd : 2 ≤ d) (H_exp : PrescDriftExpStmt d)
    (H_trunc : PrescTruncStmt d) : PrescTreeSignStmt d := by
  obtain ⟨C, c, hC, hc, hT1, hT2⟩ := H_trunc
  have hh0 : 0 < SCAng.scH d := SCAng.scH_pos hd
  obtain ⟨R₁, hR₁1, hR₁⟩ : ∃ R₁ : ℕ, 1 ≤ R₁ ∧ C * Real.exp (-(c * R₁)) ≤ SCAng.scH d := by
    set y := Real.log ((C + 1) / SCAng.scH d) / c with hy
    refine ⟨⌈y⌉₊ + 1, by omega, ?_⟩
    have h1 : y ≤ ((⌈y⌉₊ + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.le_ceil y]
    have h2 : Real.log ((C + 1) / SCAng.scH d) ≤ c * ((⌈y⌉₊ + 1 : ℕ) : ℝ) := by
      rw [hy, div_le_iff₀ hc] at h1; linarith
    have h3 : Real.exp (-(c * ((⌈y⌉₊ + 1 : ℕ) : ℝ))) ≤ SCAng.scH d / (C + 1) := by
      calc Real.exp (-(c * ((⌈y⌉₊ + 1 : ℕ) : ℝ)))
          ≤ Real.exp (-(Real.log ((C + 1) / SCAng.scH d))) := Real.exp_le_exp.2 (by linarith)
        _ = SCAng.scH d / (C + 1) := by
          rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    calc C * Real.exp (-(c * ((⌈y⌉₊ + 1 : ℕ) : ℝ))) ≤ C * (SCAng.scH d / (C + 1)) :=
          mul_le_mul_of_nonneg_left h3 hC
      _ ≤ SCAng.scH d := by
          rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
  refine ⟨SCAng.scH d, hh0, R₁, fun R hR bR hbR => ?_⟩
  have hR1 : 1 ≤ R := le_trans hR₁1 hR
  have hCe : C * Real.exp (-(c * R)) ≤ SCAng.scH d := by
    refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC) hR₁
    have : (R₁ : ℝ) ≤ R := by exact_mod_cast hR
    nlinarith
  obtain ⟨CR, hCR0, hCRb⟩ := hT2 R hR1
  suffices key : ∀ θ : ℝ, 0 < θ → bR ≤ (-(2 * SCAng.scH d) + C * Real.exp (-(c * R))) + θ by
    have := le_of_forall_pos_le_add key
    linarith
  intro θ hθ
  obtain ⟨D, s₀, hs₀, hbulk⟩ := hbR (θ / 2) (by positivity)
  set X := -(2 * SCAng.scH d) + C * Real.exp (-(c * R)) with hX
  set Q : ℝ := 2 * SCAng.scH d + 1 + ((D + 4 * R + 6 : ℕ) : ℝ) * (CR + |X| + θ / 2) with hQ
  obtain ⟨M, hM1, hMbig⟩ : ∃ M : ℕ, 1 ≤ M ∧ Q < ((M : ℝ) + 1) * (θ / 2) := by
    refine ⟨⌈2 * Q / θ⌉₊ + 1, by omega, ?_⟩
    have h1 := Nat.le_ceil (2 * Q / θ)
    have h2 : 2 * Q / θ * (θ / 2) ≤ (⌈2 * Q / θ⌉₊ : ℝ) * (θ / 2) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have e : 2 * Q / θ * (θ / 2) = Q := by field_simp
    push_cast
    nlinarith
  have hMH : M < M + D + 1 := by omega
  obtain ⟨ε, hε0, hε12, g, hdrift⟩ := exists_good_ray (H := M + D + 1) hd H_exp hM1 hMH
  have hε1 : ε < 1 := by linarith
  have hS2 : 2 ≤ M + 2 + d ^ R := by omega
  have hSM : M + 1 ≤ M + 2 + d ^ R := by omega
  have hstate := ray_state (H := M + D + 1) hd hMH (z0 hd) g hε0 hε1 hS2 hSM
  have hex : ∀ n < (rayL (H := M + D + 1) (z0 hd) g).N,
      1 ≤ (rayL (H := M + D + 1) (z0 hd) g).ex n ∧ (rayL (H := M + D + 1) (z0 hd) g).ex n ≤ 2 := by
    intro n _; simp only [rayL]; split_ifs <;> omega
  have hdeg := dTreeG_degree_le d (M + D + 1)
  have hb := tb_bounds (H := M + D + 1) hd
  obtain ⟨-, -, -, htr⟩ := hT1 (DTree d (M + D + 1)) (dTreeG d (M + D + 1)) hdeg univ
    (tb d (M + D + 1)) hb (M + 2 + d ^ R) _ ε (fun _ => 1) ∅ 0 hstate hex
  have htrunc := htr (ray_treecase hMH (z0 hd) g) rfl rfl R hR1
  have hRS : R < presR0 d (M + 2 + d ^ R) := by
    unfold presR0
    have : R ≤ Nat.log d (2 * (M + 2 + d ^ R)) := Nat.le_log_of_pow_le (by omega) (by omega)
    omega
  have hCRn := hCRb (DTree d (M + D + 1)) (dTreeG d (M + D + 1)) hdeg univ (tb d (M + D + 1)) hb
    (M + 2 + d ^ R) _ ε (fun _ => 1) ∅ 0 hstate hex hRS
  have hact : presAct (rayL (H := M + D + 1) (z0 hd) g) (fun _ => 1) 0 = range (M + 1) := by
    unfold presAct; exact filter_true_of_mem fun n _ => Nat.zero_lt_one
  have hdec := drift_eq_sum_assigned (presM (dTreeG d (M + D + 1)) univ (tb d (M + D + 1)) ε)
    (rayL (z0 hd) g) (fun _ => 1) hR1 ∅ 0
  rw [hact] at hdec htrunc hCRn
  rw [card_range] at htrunc
  have hsum : ∑ n ∈ range (M + 1), presAssigned (presM (dTreeG d (M + D + 1)) univ
      (tb d (M + D + 1)) ε) (rayL (z0 hd) g) (fun _ => 1) R ∅ 0 n ≤
      -(2 * SCAng.scH d * M) + 1 + C * ((M + 1 : ℕ) : ℝ) * Real.exp (-(c * R)) := by
    rw [← hdec]; have := (abs_le.1 htrunc).1; linarith
  rw [← sum_filter_add_sum_filter_not (range (M + 1))
    (fun n => D + 2 * R + 3 ≤ n ∧ n + 2 * R + 3 ≤ M)] at hsum
  have hbk : ∀ n ∈ (range (M + 1)).filter (fun n => D + 2 * R + 3 ≤ n ∧ n + 2 * R + 3 ≤ M),
      bR - θ / 2 ≤ presAssigned (presM (dTreeG d (M + D + 1)) univ (tb d (M + D + 1)) ε)
        (rayL (z0 hd) g) (fun _ => 1) R ∅ 0 n := by
    intro n hn
    rw [mem_filter] at hn
    have := hbulk (DTree d (M + D + 1)) (dTreeG d (M + D + 1)) hdeg univ (tb d (M + D + 1)) hb
      (rayL (z0 hd) g) (fun _ => 1) ε hε0 hε1 ∅ 0 n (by simp [indepSets, IsIndep])
      (by simp only [SCClock.gridT, Nat.cast_zero, zero_mul, neg_zero]; exact hs₀.le)
      (ray_bulk hd rfl (z0 hd) g ε hn.2.1 hn.2.2)
    linarith [(abs_le.1 this).1]
  have hnb : ∀ n ∈ (range (M + 1)).filter
      (fun n => ¬ (D + 2 * R + 3 ≤ n ∧ n + 2 * R + 3 ≤ M)),
      -CR ≤ presAssigned (presM (dTreeG d (M + D + 1)) univ (tb d (M + D + 1)) ε)
        (rayL (z0 hd) g) (fun _ => 1) R ∅ 0 n := by
    intro n hn
    have := hCRn n (mem_filter.1 hn).1
    linarith [(abs_le.1 this).1]
  have h1 := card_nsmul_le_sum _ _ _ hbk
  have h2 := card_nsmul_le_sum _ _ _ hnb
  rw [nsmul_eq_mul] at h1 h2
  have hcard := card_filter_add_card_filter_not (s := range (M + 1))
    (fun n => D + 2 * R + 3 ≤ n ∧ n + 2 * R + 3 ≤ M)
  rw [card_range] at hcard
  have hcard' : (((range (M + 1)).filter (fun n => D + 2 * R + 3 ≤ n ∧ n + 2 * R + 3 ≤ M)).card :
      ℝ) + (((range (M + 1)).filter
        (fun n => ¬ (D + 2 * R + 3 ≤ n ∧ n + 2 * R + 3 ≤ M))).card : ℝ) = (M : ℝ) + 1 := by
    exact_mod_cast hcard
  have hnbK : (((range (M + 1)).filter
      (fun n => ¬ (D + 2 * R + 3 ≤ n ∧ n + 2 * R + 3 ≤ M))).card : ℝ) ≤
      ((D + 4 * R + 6 : ℕ) : ℝ) := by
    exact_mod_cast nonbulk_card D R M
  by_contra hcon
  push Not at hcon
  refine count_alg hθ (Nat.cast_nonneg _) (Nat.cast_nonneg _) hcard' hnbK hCR0 h1 h2 hsum ?_ hMbig hcon
  rw [hQ, hX]; push_cast; ring
end N
end SM
end SCClkSib
end CritFPTAS
