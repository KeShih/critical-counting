import CriticalCounting.Walks.Prop31.Geom.Restart
import CriticalCounting.Walks.Prop31.Geom.Green

/-!
# Walks paper, Lemma 5.1, the path bound `b(A) ≤ P₀` off mass `e^{-c₀L⁴}`

Paper (§4, eq:green and "The estimate on erasures"; §5, Lemma 5.1 and the last paragraph of its
proof; Lemma 5.2's proof: "We can make the exceptional masses here and in Lemma 5.1 at most
`e^{-c₀L⁴}` for any fixed `c₀` by increasing the polynomials"):

> For a vertex list or nonnegative weight `D` measure its accessibility by [...]
> `b(D) = max_x (G D)(x)`. [...] Its list `A_j` comprises the closed neighborhoods of its
> vertices, including the predecessor and last vertex. Lists count multiplicities [...]
>
> For a raw nonreversing walk stopped before death or the first repeat, the list `A` of closed
> neighborhoods satisfies `b(A) ≤ P₀` except on mass `e^{-L⁴}`.
>
> Proof. [...] Charge each visit to `z` the value `G(y, N[z])`. For fixed `y` its expected total
> from `x` is bounded by `Σ_z G(x,z) G(y,N[z]) ≲ ℓ` by bounded degree and Cauchy–Schwarz. After
> each increase of twice this bound restart the estimate, dropping earlier restrictions. The
> overshoot is bounded. Each additional increase costs probability at most `1/2`. Take a union
> over `y`.

## Objects

* The walk: the bare run from a simple start `q = x :: p` (`p = []`: loose start; `p = [u]`: start
  on the dart `u → x` with predecessor `u`), final simple word `l`, positions `word q l`.
* For a list `w` of vertices, `profile G d w y = Σ_i G(y, N[w_i])` (old `Geometry.profile`) is
  `(G A)(y)` for the list `A` of the closed neighbourhoods of `w` (`profile_eq_green_nbW`, with
  `nbW G w z = #{i : z ∈ N[w_i]}`), so `b(A) ≤ P` is `∀ y, profile G d w y ≤ P`.
* The list `A` of the paper (closed neighbourhoods of all vertices including the predecessor) is
  that of `l.reverse = p.reverse ++ word q l`.

## Results

* `green_nbCharge_le`: `Σ_z G(x,z) G(y,N[z]) ≤ (d+2) K_d ℓ` (bounded degree and Cauchy–Schwarz).
* `pathBound_u`: for every `u`, `Pr[∃ y, (G A_word)(y) > P₀(u)] ≤ n e^{-u}` with
  `P₀(u) = 2e((d+2)K_d ℓ + (d+2)(d+1)/d)(u+2)`.
* `pathBound`: **Lemma 5.1, path bound**: for every `c₀ ≥ 0` and `L ≥ 2 + log(n+2)`,
  `Pr[∃ y, (G A_word)(y) > pathConst d · (c₀+2) · L⁵] ≤ e^{-c₀ L⁴}`.
* `pathBound_pred`: the same for the full list including the start's earlier vertices (the
  predecessor), threshold `pathConst d (c₀+2) L⁵ + |p| (d+2)(d+1)/d`.

Constants: `pathConst d = 2e(d+2)(K_d + (d+1)/d)` with `K_d = bubbleConst d`; exponent `5`.

## Deviations

* Proof method: exponential moment (`Restart.lean`) instead of restart/doubling (same content).
* The graph is arbitrary of maximum degree `≤ d+1`; for the current graph apply it to `onSet G S`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Real
open scoped Classical

namespace CriticalCounting.Walks.Prop31.Geom

open CriticalCounting.HardCore.Walk CriticalCounting.HardCore.Geometry

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ}

/-! ### Profiles as charges and as `(G A)(y)` -/

lemma profile_cons (x : V) (w : List V) (y : V) :
    profile G d (x :: w) y = greenN G d y (nbhd G x) + profile G d w y := by
  rw [profile, List.length_cons, sum_range_succ', add_comm]
  simp [profile, nbAt]

/-- The charge of one visit to `z`: `G(y, N[z])`. -/
def nbCharge (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (y z : V) : ℝ :=
  greenN G d y (nbhd G z)

lemma profile_eq_chg (w : List V) (y : V) : profile G d w y = chg (nbCharge G d y) w := by
  induction w with
  | nil => simp [profile, chg]
  | cons x w ih => rw [profile_cons, chg_cons, ih]; rfl

lemma profile_append (u w : List V) (y : V) :
    profile G d (u ++ w) y = profile G d u y + profile G d w y := by
  simp only [profile_eq_chg, chg_append]

/-- The multiplicity weight of the list of closed neighbourhoods of `w`. -/
def nbW (G : SimpleGraph V) [DecidableRel G.Adj] (w : List V) (z : V) : ℝ :=
  (w.countP (fun v => decide (z ∈ nbhd G v)) : ℝ)

/-- `profile G d w y = (G A)(y)` for the list `A` of closed neighbourhoods of `w`. -/
theorem profile_eq_green_nbW (w : List V) (y : V) :
    profile G d w y = ∑ z, green G d y z * nbW G w z := by
  induction w with
  | nil => simp [profile, nbW]
  | cons x w ih =>
    rw [profile_cons, ih]
    have h : ∀ z, nbW G (x :: w) z = (if z ∈ nbhd G x then 1 else 0) + nbW G w z := by
      intro z
      simp only [nbW, List.countP_cons, decide_eq_true_eq, Nat.cast_add]
      split_ifs <;> simp [add_comm]
    simp_rw [h, mul_add, sum_add_distrib]
    congr 1
    simp [greenN, mul_ite, sum_ite_mem]

/-! ### The two bounds on the charge -/

lemma card_nbhd_le (hdeg : ∀ v, G.degree v ≤ d + 1) (z : V) :
    ((nbhd G z).card : ℝ) ≤ (d : ℝ) + 2 := by
  have : (nbhd G z).card ≤ d + 2 := by
    refine (card_insert_le _ _).trans ?_
    rw [G.card_neighborFinset_eq_degree]
    exact Nat.succ_le_succ (hdeg z)
  exact_mod_cast this

/-- `c_max = (d+2)(d+1)/d`. -/
def cmax (d : ℕ) : ℝ := ((d : ℝ) + 2) * (((d : ℝ) + 1) / d)

lemma cmax_nonneg (d : ℕ) : 0 ≤ cmax d := by unfold cmax; positivity

lemma nbCharge_nonneg (y z : V) : 0 ≤ nbCharge G d y z :=
  sum_nonneg fun _ _ => green_nonneg _ _

/-- A single visit costs at most `(d+2)(d+1)/d` (the first-visit bound `G ≤ (d+1)/d`). -/
lemma nbCharge_le (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (y z : V) :
    nbCharge G d y z ≤ cmax d := by
  unfold nbCharge greenN cmax
  calc ∑ z' ∈ nbhd G z, green G d y z' ≤ ∑ _z' ∈ nbhd G z, ((d : ℝ) + 1) / d :=
        sum_le_sum fun z' _ => green_le hd hdeg y z'
    _ = ((nbhd G z).card : ℝ) * (((d : ℝ) + 1) / d) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (card_nbhd_le hdeg z) (by positivity)

lemma mem_nbhd_comm {z z' : V} : z' ∈ nbhd G z ↔ z ∈ nbhd G z' := by
  simp only [nbhd, mem_insert, SimpleGraph.mem_neighborFinset]
  constructor
  · rintro (h | h)
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  · rintro (h | h)
    · exact Or.inl h.symm
    · exact Or.inr h.symm

/-- `Σ_z Σ_{z' ∈ N[z]} f(z) ≤ (d+2) Σ_z f(z)` and the same with the roles swapped. -/
private lemma sum_nbhd_le (hdeg : ∀ v, G.degree v ≤ d + 1) (f : V → ℝ) (hf : ∀ z, 0 ≤ f z) :
    ∑ z, ∑ _z' ∈ nbhd G z, f z ≤ ((d : ℝ) + 2) * ∑ z, f z := by
  rw [mul_sum]
  refine sum_le_sum fun z _ => ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (card_nbhd_le hdeg z) (hf z)

private lemma sum_nbhd_swap (f : V → ℝ) :
    ∑ z, ∑ z' ∈ nbhd G z, f z' = ∑ z', ∑ _z ∈ nbhd G z', f z' :=
  Finset.sum_comm' fun z z' => by
    simp only [mem_univ, true_and, and_true]
    exact mem_nbhd_comm

/-- **Expected charge**: `Σ_z G(x,z) G(y,N[z]) ≤ (d+2) K_d ℓ` (bounded degree and
Cauchy–Schwarz). -/
theorem green_nbCharge_le (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (x y : V) :
    ∑ z, green G d x z * nbCharge G d y z ≤
      ((d : ℝ) + 2) * (bubbleConst d * ell (Fintype.card V)) := by
  set B := bubbleConst d * ell (Fintype.card V)
  have hx := bubble hd hdeg x
  have hy := bubble hd hdeg y
  unfold nbCharge greenN
  calc ∑ z, green G d x z * ∑ z' ∈ nbhd G z, green G d y z'
      = ∑ z, ∑ z' ∈ nbhd G z, green G d x z * green G d y z' := by
        simp_rw [mul_sum]
    _ ≤ ∑ z, ∑ z' ∈ nbhd G z, (green G d x z ^ 2 + green G d y z' ^ 2) / 2 :=
        sum_le_sum fun z _ => sum_le_sum fun z' _ => by
          nlinarith [sq_nonneg (green G d x z - green G d y z')]
    _ = (∑ z, ∑ _z' ∈ nbhd G z, green G d x z ^ 2 +
          ∑ z, ∑ z' ∈ nbhd G z, green G d y z' ^ 2) / 2 := by
        rw [← sum_add_distrib, sum_div]
        refine sum_congr rfl fun z _ => ?_
        rw [← sum_add_distrib, sum_div]
    _ ≤ (((d : ℝ) + 2) * B + ((d : ℝ) + 2) * B) / 2 := by
        gcongr
        · exact (sum_nbhd_le hdeg _ fun _ => sq_nonneg _).trans
            (mul_le_mul_of_nonneg_left hx (by positivity))
        · rw [sum_nbhd_swap (fun z' => green G d y z' ^ 2)]
          exact (sum_nbhd_le hdeg _ fun _ => sq_nonneg _).trans
            (mul_le_mul_of_nonneg_left hy (by positivity))
    _ = ((d : ℝ) + 2) * B := by ring

/-! ### The path bound -/

/-- The expected-charge bound `M = (d+2) K_d ℓ`. -/
def Mpath (d n : ℕ) : ℝ := ((d : ℝ) + 2) * (bubbleConst d * ell n)

/-- The threshold `P₀(u) = 2e(M + c_max)(u + 2)`. -/
def P0u (d n : ℕ) (u : ℝ) : ℝ := 2 * exp 1 * (Mpath d n + cmax d) * (u + 2)

lemma Mpath_pos (d n : ℕ) : 0 < Mpath d n := by
  unfold Mpath; have := bubbleConst_pos d; have := ell_pos n; positivity

/-- **Path bound, explicit form**: from every simple start, for every `u`,
`Pr[∃ y, Σ_i G(y, N[X_i]) > P₀(u)] ≤ n e^{-u}`. -/
theorem pathBound_u (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {q : List V}
    (hq : q ∈ SP G) (u : ℝ) :
    runProb G d q (fun l => ∃ y, P0u d (Fintype.card V) u < profile G d (word q l) y) ≤
      Fintype.card V * exp (-u) := by
  have hd1 : 1 ≤ d := by omega
  have hunion := runProb_finset_union hd1 hdeg hq (Finset.univ : Finset V)
    (fun y l => P0u d (Fintype.card V) u < chg (nbCharge G d y) (word q l))
    (fun l => ∃ y, P0u d (Fintype.card V) u < profile G d (word q l) y)
    (fun t l _ ⟨y, hy⟩ => ⟨y, mem_univ _, by rwa [← profile_eq_chg]⟩)
  refine hunion.trans ?_
  calc ∑ y, runProb G d q (fun l => P0u d (Fintype.card V) u < chg (nbCharge G d y) (word q l))
      ≤ ∑ _y : V, exp (-u) := sum_le_sum fun y _ =>
        restart_green hd1 hdeg (nbCharge_nonneg y) (cmax_nonneg d) (nbCharge_le hd1 hdeg y)
          (Mpath_pos d _) (fun x => green_nbCharge_le hd hdeg x y) hq u
    _ = Fintype.card V * exp (-u) := by rw [sum_const, nsmul_eq_mul, card_univ]

/-- The constant of the path bound: `pathConst d = 2e(d+2)(K_d + (d+1)/d)`. -/
def pathConst (d : ℕ) : ℝ := 2 * exp 1 * ((d : ℝ) + 2) * (bubbleConst d + ((d : ℝ) + 1) / d)

lemma ell_le_L {n : ℕ} {L : ℝ} (hL : 2 + log ((n : ℝ) + 2) ≤ L) : ell n ≤ L := by
  unfold ell
  have h2 : log 2 ≤ 1 := by
    have := log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have : log (2 * (n : ℝ) + 2) = log 2 + log ((n : ℝ) + 1) := by
    rw [← log_mul (by norm_num) (by positivity)]; ring_nf
  rw [this]
  have : log ((n : ℝ) + 1) ≤ log ((n : ℝ) + 2) := log_le_log (by positivity) (by linarith)
  linarith

lemma two_le_L {n : ℕ} {L : ℝ} (hL : 2 + log ((n : ℝ) + 2) ≤ L) : 2 ≤ L := by
  have : 0 ≤ log ((n : ℝ) + 2) := log_nonneg (by have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith)
  linarith

lemma card_le_exp_L {n : ℕ} {L : ℝ} (hL : 2 + log ((n : ℝ) + 2) ≤ L) : (n : ℝ) ≤ exp L := by
  have : (n : ℝ) + 2 ≤ exp L := by
    rw [← exp_log (by positivity : (0 : ℝ) < n + 2)]; exact exp_le_exp.2 (by linarith)
  linarith

lemma P0u_le {n : ℕ} {L c₀ : ℝ} (hL : 2 + log ((n : ℝ) + 2) ≤ L) (hc₀ : 0 ≤ c₀) :
    P0u d n (c₀ * L ^ 4 + L) ≤ pathConst d * (c₀ + 2) * L ^ 5 := by
  have hL2 := two_le_L hL
  have hell := ell_le_L hL
  have hK := bubbleConst_pos d
  have hdd : 0 ≤ ((d : ℝ) + 1) / d := by positivity
  have h1 : Mpath d n + cmax d ≤ ((d : ℝ) + 2) * (bubbleConst d + ((d : ℝ) + 1) / d) * L := by
    unfold Mpath cmax
    have : bubbleConst d * ell n ≤ bubbleConst d * L := mul_le_mul_of_nonneg_left hell hK.le
    have : ((d : ℝ) + 1) / d ≤ ((d : ℝ) + 1) / d * L := le_mul_of_one_le_right hdd (by linarith)
    nlinarith
  have hL4 : L ≤ L ^ 4 := by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h2 : c₀ * L ^ 4 + L + 2 ≤ (c₀ + 2) * L ^ 4 := by nlinarith
  unfold P0u pathConst
  have hM : 0 ≤ Mpath d n + cmax d := (add_pos_of_pos_of_nonneg (Mpath_pos d n) (cmax_nonneg d)).le
  calc 2 * exp 1 * (Mpath d n + cmax d) * (c₀ * L ^ 4 + L + 2)
      ≤ 2 * exp 1 * (((d : ℝ) + 2) * (bubbleConst d + ((d : ℝ) + 1) / d) * L) *
          ((c₀ + 2) * L ^ 4) := by
        gcongr
    _ = _ := by ring

/-- **Lemma 5.1, path bound.** For every `c₀ ≥ 0`, every graph of maximum degree `≤ d+1`
(`d ≥ 2`), every simple start and every `L ≥ 2 + log(n+2)`: except on mass `e^{-c₀ L⁴}` the list
`A` of closed neighbourhoods of the walk's positions has
`b(A) = max_y (G A)(y) ≤ pathConst d · (c₀ + 2) · L⁵`. -/
theorem pathBound (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {q : List V} (hq : q ∈ SP G)
    {L c₀ : ℝ} (hL : 2 + log ((Fintype.card V : ℝ) + 2) ≤ L) (hc₀ : 0 ≤ c₀) :
    runProb G d q (fun l => ∃ y, pathConst d * (c₀ + 2) * L ^ 5 < profile G d (word q l) y) ≤
      exp (-(c₀ * L ^ 4)) := by
  have hd1 : 1 ≤ d := by omega
  have hmono := runProb_mono hd1 hdeg hq
    (A := fun l => ∃ y, pathConst d * (c₀ + 2) * L ^ 5 < profile G d (word q l) y)
    (B := fun l => ∃ y, P0u d (Fintype.card V) (c₀ * L ^ 4 + L) < profile G d (word q l) y)
    fun t l _ ⟨y, hy⟩ => ⟨y, lt_of_le_of_lt (P0u_le hL hc₀) hy⟩
  refine hmono.trans ((pathBound_u hd hdeg hq _).trans ?_)
  rw [neg_add, exp_add]
  calc (Fintype.card V : ℝ) * (exp (-(c₀ * L ^ 4)) * exp (-L))
      = exp (-(c₀ * L ^ 4)) * ((Fintype.card V : ℝ) * exp (-L)) := by ring
    _ ≤ exp (-(c₀ * L ^ 4)) * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
        rw [exp_neg, mul_inv_le_iff₀ (exp_pos L), one_mul]
        exact card_le_exp_L hL
    _ = _ := mul_one _

/-- **Lemma 5.1, path bound, with the predecessor**: for a start `x :: p` (`p = [u]` for a start
on the dart `u → x`), the list of closed neighbourhoods of *all* vertices of the final path
`l` (`l.reverse = p.reverse ++ word`, the predecessor included) satisfies
`b(A) ≤ pathConst d (c₀+2) L⁵ + |p| (d+2)(d+1)/d` except on mass `e^{-c₀ L⁴}`. -/
theorem pathBound_pred (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {x : V} {p : List V}
    (hq : x :: p ∈ SP G) {L c₀ : ℝ} (hL : 2 + log ((Fintype.card V : ℝ) + 2) ≤ L)
    (hc₀ : 0 ≤ c₀) :
    runProb G d (x :: p) (fun l => ∃ y,
      pathConst d * (c₀ + 2) * L ^ 5 + p.length * cmax d < profile G d l.reverse y) ≤
      exp (-(c₀ * L ^ 4)) := by
  have hd1 : 1 ≤ d := by omega
  refine le_trans (runProb_mono hd1 hdeg hq ?_) (pathBound hd hdeg hq hL hc₀)
  intro t l hl ⟨y, hy⟩
  refine ⟨y, ?_⟩
  have hrev : l.reverse = p.reverse ++ word (x :: p) l := by
    have h := (ScoreStopped.stem_of_ext hq hl).2
    conv_lhs => rw [← h]
    rw [List.reverse_append, List.reverse_reverse]
  rw [hrev, profile_append] at hy
  have hp : profile G d p.reverse y ≤ p.length * cmax d := by
    rw [profile_eq_chg]
    have : ∀ w : List V, chg (nbCharge G d y) w ≤ w.length * cmax d := by
      intro w
      induction w with
      | nil => simp [chg]
      | cons z w ih =>
        rw [chg_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        linarith [nbCharge_le hd1 hdeg y z]
    simpa using this p.reverse
  linarith

end CriticalCounting.Walks.Prop31.Geom
