import CritFPTAS.WalksT2Stmts

/-!
# WALKS-15 (T2), node CAP32: the capacity half of (32)

Source: `proof/walks.md` lines 378–387 ("For any set `A` of original vertices and any `g` equal to one
on `A` and zero at `∂`, `w_∂ Pr_∂{visit A before ζ} ≤ 𝓔(g)`. In fact the harmonic extension of those
boundary values minimizes the energy, by expanding the square against any function vanishing on the
boundary. Its energy is the current into `∂`, which by first-step decomposition is the displayed left
side. Take `A_k = {x : |f(x)| ≥ 2^k}` and `g_k = min(1, 2^{1−k}(|f| − 2^{k−1})_+)` … Hence
`Σ_k 4^k 𝓔(g_k) ≤ 4𝓔(f)`. Bounding the excursion maximum squared by `4Σ_k 4^k 1{visit A_k before ζ}`
…"). Frozen statement: `Cap32Stmt` (`WalksT2Stmts.lean`), template `cap32_node` (`WalksT2Sub.lean`).
Result: `cap32_proof` / `cap32_node` with `C = 16`; `may_assume`: none; no hypotheses beyond those of
the frozen statement (`2 ≤ d` is not used; `deg ≤ d+1` is used only for `λ ≥ 0`).

## Proof

Notation: `w_x = 1 + D(x)`, `P(x,y) = cdg G d x = (d+1)⁻¹/w_x` for `y ∼ x`, `P(x,∂) = λ(x)/w_x`.

* **Head decomposition of walks** (`sum_listsLen_succ`, `sum_chainLists_succ`, `hsum`, `hsum_zero`,
  `hsum_succ`): `hsum G k Φ x = Σ_{e ∈ chainLists G (k+1), head e = x} Φ e` satisfies
  `hsum 0 Φ x = Φ [x]` and `hsum (k+1) Φ x = Σ_{y∼x} hsum k (Φ ∘ (x :: ·)) y`.
* **Excursions split at the head** (`tailW`, `excW_cons`, `excSum_eq`): `excW (x :: e) = λ(x) ·
  tailW (x :: e)`, `tailW (x :: e) = P(x,·) · tailW e`. With `ind A e = 1{e visits A}`, the excursion
  mass of interiors with `k+1` vertices visiting `A` is `Σ_x λ(x) hsum k (tailW · ind A) x`.
* **First-step decomposition** (`sumT_le_one`, `sumA_le`): the exit mass from `x` within `n` steps is
  `≤ 1` (`λ(x) + deg(x)/(d+1) = w_x`), and the exit mass after a visit to `A` within `n` steps is
  `≤ u(x)` for every `u ≥ 0` with `u = 1` on `A` and `u = Pu` off `A` (induction on `n`).
* **Harmonic function** (`uN`, `uLim`, `uLim_harm`): `uN n` (hit `A` within `n` steps before `∂`) is
  monotone in `n` and in `[0,1]`; its limit `uLim` (`tendsto_atTop_ciSup`) is `1` on `A` and harmonic off
  `A`. No connectivity to `∂` is needed (on a component without exits `uLim = 0`).
* **Dirichlet principle** (`green`, `bil_add`, `dirichlet`): `𝓔(a,b) = Σ_x b(x)(La)(x)` with
  `(La)(x) = w_x a(x) − (d+1)⁻¹Σ_{y∼x} a(y)`; for `u = 1` on `A`, `Lu = 0` off `A` and `g = 1` on `A`,
  `𝓔(g) = 𝓔(u) + 2𝓔(u, g−u) + 𝓔(g−u) ≥ 𝓔(u) = 𝓔(u, 1) = Σ_x λ(x)u(x)`.
  Together: `capacity` (`Σ_{k<L} Σ_e excW e · ind A e ≤ 𝓔(g)`).
* **Level sets** (`phi`, `phi_sum`, `phi_sq_sum`, `gl`, `level_energy`): with `T_j = s2^j/2`,
  `φ_T(a) = min((a−T)_+, T)` and `g_j = φ_{T_j}(|f|)/T_j` (`= 1` on `A_j = {|f| ≥ s2^j}`); the
  `φ_{T_j}` changes on an interval are disjoint pieces of it (`phi_sum`: closed form of the sum), so
  `Σ_j (φ_j(a) − φ_j(b))² ≤ (a−b)²` and `Σ_j (s2^j)² 𝓔(g_j) ≤ 4𝓔(f)` (edges and `λ`-terms alike).
* **Excursion maximum** (`maxSq_cases`, `dyadic`, `maxSq_le_levels`): with `s` the least nonzero `|f|`
  and `|f| < s2^N`, `maxSq f e ≤ 4 Σ_{j<N} (s2^j)² 1{e visits A_j}` (only finitely many levels occur).
* **Assembly** (`cap_main`): `excMax ≤ 4 Σ_j (s2^j)² 𝓔(g_j) ≤ 16 𝓔(f)`; if `f ≡ 0` both sides vanish.

## Reused (exact names)

Root: `Walks.cycD_nonneg`. Mathlib/core: `tendsto_atTop_ciSup`, `monotone_nat_of_le_succ`,
`ge_of_tendsto'`, `tendsto_nhds_unique`, `tendsto_finsetSum`, `Filter.Tendsto.const_mul`,
`Filter.tendsto_add_atTop_nat`, `Finset.sum_sq_le_sq_sum_of_nonneg`, `Finset.exists_min_image`,
`pow_unbounded_of_one_lt`, `abs_abs_sub_abs_le_abs_sub`, `SimpleGraph.neighborFinset_eq_filter`,
`SimpleGraph.card_neighborFinset_eq_degree`, `List.isChain_cons_cons`, `List.IsChain.tail`,
`List.ofFn_getElem`, `List.getLast?_cons_cons`, `List.getLast?_eq_some_getLast`,
`List.mem_of_mem_head?`, `List.prod_nonneg`, `Finset.sum_image`, `Finset.sum_product`,
`Finset.sum_comm`, `Finset.sum_filter`, `Finset.sum_ite_eq`, `Finset.sum_ite_eq'`.
Negative searches (one line each, details in `reports/WALKS15-design.md`): Dirichlet principle /
harmonic extension / capacity / conductance chain: none in CritFPTAS, CriticalCounting or Mathlib;
dyadic level-set (layer-cake) decomposition for a discrete energy: none (Mathlib `Layercake` is the
measure-theoretic formula; CriticalCounting `Transport.dyadic_sq_le` is a different, time-dyadic bound).
-/

namespace CritFPTAS
namespace Walks
namespace W15b

open Finset

namespace Cap32

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Lists of a given length, walks, and the head decomposition -/

lemma mem_listsLen {n : ℕ} {e : List V} : e ∈ listsLen V n ↔ e.length = n := by
  unfold listsLen
  rw [Finset.mem_image]
  constructor
  · rintro ⟨f, -, rfl⟩
    exact List.length_ofFn
  · rintro rfl
    exact ⟨fun i => e[i], Finset.mem_univ _, List.ofFn_getElem⟩

lemma sum_listsLen_succ {n : ℕ} (φ : List V → ℝ) :
    ∑ e ∈ listsLen V (n + 1), φ e = ∑ x, ∑ e ∈ listsLen V n, φ (x :: e) := by
  have hset : listsLen V (n + 1) =
      ((univ : Finset V) ×ˢ listsLen V n).image (fun p => p.1 :: p.2) := by
    ext e
    simp only [mem_listsLen, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and]
    constructor
    · intro h
      cases e with
      | nil => simp at h
      | cons x e' => exact ⟨(x, e'), by simpa using h, rfl⟩
    · rintro ⟨⟨x, e'⟩, h, rfl⟩
      simp [h]
  rw [hset, Finset.sum_image, Finset.sum_product]
  rintro ⟨x, e⟩ _ ⟨y, e'⟩ _ h
  simp only [List.cons.injEq] at h
  rw [h.1, h.2]

variable (G : SimpleGraph V) [DecidableRel G.Adj]

lemma mem_chainLists {n : ℕ} {e : List V} :
    e ∈ chainLists G n ↔ e.length = n ∧ e.IsChain G.Adj := by
  unfold chainLists
  rw [Finset.mem_filter, mem_listsLen]

lemma sum_chainLists_succ {n : ℕ} (F : List V → ℝ) :
    ∑ e ∈ chainLists G (n + 1), F e =
      ∑ x, ∑ e ∈ chainLists G n, if (x :: e).IsChain G.Adj then F (x :: e) else 0 := by
  unfold chainLists
  rw [Finset.sum_filter, sum_listsLen_succ]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h : (x :: e).IsChain G.Adj
  · have h' : e.IsChain G.Adj := by simpa using h.tail
    rw [if_pos h, if_pos h']
  · rw [if_neg h]
    split_ifs <;> rfl

lemma chainLists_zero : chainLists G 0 = {[]} := by
  ext e
  rw [mem_chainLists, Finset.mem_singleton]
  constructor
  · rintro ⟨h, -⟩
    exact List.length_eq_zero_iff.1 h
  · rintro rfl
    exact ⟨rfl, List.isChain_nil⟩

/-- Walk sum with prescribed head: `Σ_{e ∈ chainLists G (k+1), head e = x} Φ e`. -/
noncomputable def hsum (k : ℕ) (Φ : List V → ℝ) (x : V) : ℝ :=
  ∑ e ∈ chainLists G (k + 1), if e.head? = some x then Φ e else 0

lemma hsum_zero (Φ : List V → ℝ) (x : V) : hsum G 0 Φ x = Φ [x] := by
  unfold hsum
  rw [sum_chainLists_succ, chainLists_zero]
  simp only [Finset.sum_singleton, List.isChain_singleton, if_true, List.head?_cons,
    Option.some.injEq]
  rw [Finset.sum_ite_eq']
  simp

lemma hsum_succ (k : ℕ) (Φ : List V → ℝ) (x : V) :
    hsum G (k + 1) Φ x = ∑ y ∈ G.neighborFinset x, hsum G k (fun e => Φ (x :: e)) y := by
  unfold hsum
  rw [sum_chainLists_succ, Finset.sum_eq_single x]
  · simp only [List.head?_cons, if_true]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e he => ?_
    obtain ⟨hlen, hch⟩ := (mem_chainLists G).1 he
    cases e with
    | nil => simp at hlen
    | cons y e' =>
      simp only [List.head?_cons, Option.some.injEq]
      rw [Finset.sum_ite_eq]
      by_cases hxy : G.Adj x y
      · rw [if_pos (List.isChain_cons_cons.2 ⟨hxy, hch⟩),
          if_pos ((SimpleGraph.mem_neighborFinset G x y).2 hxy)]
      · rw [if_neg (fun h => hxy (List.isChain_cons_cons.1 h).1),
          if_neg (fun h => hxy ((SimpleGraph.mem_neighborFinset G x y).1 h))]
  · intro z _ hzx
    refine Finset.sum_eq_zero fun e _ => ?_
    split_ifs with h1 h2
    · exact absurd (by simpa using h2) hzx
    · rfl
    · rfl
  · intro h
    exact absurd (Finset.mem_univ x) h

lemma hsum_congr {k : ℕ} {Φ Ψ : List V → ℝ} {x : V}
    (h : ∀ e : List V, e.length = k + 1 → e.head? = some x → Φ e = Ψ e) :
    hsum G k Φ x = hsum G k Ψ x := by
  unfold hsum
  refine Finset.sum_congr rfl fun e he => ?_
  split_ifs with hx
  · exact h e ((mem_chainLists G).1 he).1 hx
  · rfl

lemma hsum_mul (k : ℕ) (c : ℝ) (Φ : List V → ℝ) (x : V) :
    hsum G k (fun e => c * Φ e) x = c * hsum G k Φ x := by
  unfold hsum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> simp

/-! ### The conductance chain: excursion weights split at the head -/

variable (d : ℕ)

/-- The tail weight `λ(e_k) Π_i w_{e_i}⁻¹ (d+1)^{-(k-1)}` of a walk `e = [e₁, …, e_k]`, so that
`excW G d e = λ(e₁) · tailW G d e`; it is the probability that the conductance chain started at
`e₁` follows `e` and then steps to `∂`. -/
noncomputable def tailW (e : List V) : ℝ :=
  match e.getLast? with
  | some y => lamC G d y * (e.map (fun v => (1 + cycD G d v)⁻¹)).prod *
      (((d : ℝ) + 1)⁻¹) ^ (e.length - 1)
  | none => 0

/-- The edge transition factor `P(x,y) = (d+1)⁻¹ / w_x`. -/
noncomputable def cdg (x : V) : ℝ := ((d : ℝ) + 1)⁻¹ / (1 + cycD G d x)

lemma w_pos (x : V) : 0 < 1 + cycD G d x := by
  linarith [cycD_nonneg (G := G) d x]

lemma cdg_nonneg (x : V) : 0 ≤ cdg G d x :=
  div_nonneg (inv_nonneg.2 (by positivity)) (w_pos G d x).le

lemma lamC_nonneg (hdeg : ∀ v, G.degree v ≤ d + 1) (x : V) : 0 ≤ lamC G d x := by
  unfold lamC mChg
  have h : (G.degree x : ℝ) / ((d : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast hdeg x
  linarith [cycD_nonneg (G := G) d x]

lemma tailW_single (x : V) : tailW G d [x] = lamC G d x * (1 + cycD G d x)⁻¹ := by
  simp [tailW]

lemma tailW_cons (x : V) {e : List V} (he : e ≠ []) :
    tailW G d (x :: e) = cdg G d x * tailW G d e := by
  obtain ⟨y, e', rfl⟩ := List.exists_cons_of_ne_nil he
  unfold tailW cdg
  rw [List.getLast?_cons_cons]
  split
  · next z _ =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    rw [show e'.length + 1 + 1 - 1 = (e'.length + 1 - 1) + 1 by omega, pow_succ]
    ring
  · simp

lemma excW_cons (x : V) (e : List V) : excW G d (x :: e) = lamC G d x * tailW G d (x :: e) := by
  unfold excW tailW
  rw [List.head?_cons, List.getLast?_eq_some_getLast (List.cons_ne_nil x e)]
  ring

lemma tailW_nonneg (hdeg : ∀ v, G.degree v ≤ d + 1) (e : List V) : 0 ≤ tailW G d e := by
  unfold tailW
  split
  · next y _ =>
    refine mul_nonneg (mul_nonneg (lamC_nonneg G d hdeg y) ?_) (by positivity)
    refine List.prod_nonneg fun a ha => ?_
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 ha
    exact (inv_pos.2 (w_pos G d v)).le
  · exact le_rfl

lemma excW_nonneg (hdeg : ∀ v, G.degree v ≤ d + 1) (e : List V) : 0 ≤ excW G d e := by
  cases e with
  | nil => simp [excW]
  | cons x e =>
    rw [excW_cons]
    exact mul_nonneg (lamC_nonneg G d hdeg x) (tailW_nonneg G d hdeg _)

/-- Indicator that the walk `e` visits `A`. -/
noncomputable def ind (A : Finset V) (e : List V) : ℝ := if ∃ v ∈ e, v ∈ A then 1 else 0

omit [Fintype V] in
lemma ind_nonneg (A : Finset V) (e : List V) : 0 ≤ ind A e := by
  unfold ind
  split_ifs <;> norm_num

omit [Fintype V] in
lemma ind_cons_of_not_mem {A : Finset V} {x : V} (hx : x ∉ A) (e : List V) :
    ind A (x :: e) = ind A e := by
  unfold ind
  have h' : (∃ v ∈ x :: e, v ∈ A) ↔ ∃ v ∈ e, v ∈ A := by simp [hx]
  by_cases h : ∃ v ∈ e, v ∈ A
  · rw [if_pos (h'.2 h), if_pos h]
  · rw [if_neg (fun h'' => h (h'.1 h'')), if_neg h]

omit [Fintype V] in
lemma ind_eq_one {A : Finset V} {e : List V} {v : V} (hv : v ∈ e) (hA : v ∈ A) : ind A e = 1 := by
  unfold ind
  rw [if_pos ⟨v, hv, hA⟩]

/-! ### Exit sums: the first-step recursions -/

lemma hsumT_zero (x : V) : hsum G 0 (tailW G d) x = lamC G d x * (1 + cycD G d x)⁻¹ := by
  rw [hsum_zero, tailW_single]

lemma hsumT_succ (k : ℕ) (x : V) :
    hsum G (k + 1) (tailW G d) x = cdg G d x * ∑ y ∈ G.neighborFinset x, hsum G k (tailW G d) y := by
  rw [hsum_succ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← hsum_mul]
  refine hsum_congr G fun e hlen _ => ?_
  have he : e ≠ [] := by
    rintro rfl
    simp at hlen
  rw [tailW_cons G d x he]

lemma hsumA_zero {A : Finset V} {x : V} (hx : x ∉ A) :
    hsum G 0 (fun e => tailW G d e * ind A e) x = 0 := by
  rw [hsum_zero]
  have : ind A [x] = 0 := by
    unfold ind
    rw [if_neg]
    simp [hx]
  rw [this, mul_zero]

lemma hsumA_succ {A : Finset V} {x : V} (hx : x ∉ A) (k : ℕ) :
    hsum G (k + 1) (fun e => tailW G d e * ind A e) x =
      cdg G d x * ∑ y ∈ G.neighborFinset x, hsum G k (fun e => tailW G d e * ind A e) y := by
  rw [hsum_succ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← hsum_mul]
  refine hsum_congr G fun e hlen _ => ?_
  have he : e ≠ [] := by
    rintro rfl
    simp at hlen
  rw [tailW_cons G d x he, ind_cons_of_not_mem hx]
  ring

lemma hsumA_of_mem {A : Finset V} {x : V} (hx : x ∈ A) (k : ℕ) :
    hsum G k (fun e => tailW G d e * ind A e) x = hsum G k (tailW G d) x := by
  refine hsum_congr G fun e _ hhead => ?_
  rw [ind_eq_one (List.mem_of_mem_head? hhead) hx, mul_one]

/-- The exit probability within `n` steps is at most one (`= hitP G d n x`). -/
lemma sumT_le_one (n : ℕ) :
    ∀ x : V, ∑ k ∈ range n, hsum G k (tailW G d) x ≤ 1 := by
  induction n with
  | zero => intro x; simp
  | succ n ih =>
    intro x
    rw [Finset.sum_range_succ']
    simp_rw [hsumT_succ, hsumT_zero]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have h1 : ∑ y ∈ G.neighborFinset x, ∑ k ∈ range n, hsum G k (tailW G d) y ≤ G.degree x := by
      refine (Finset.sum_le_sum fun y _ => ih y).trans ?_
      simp [SimpleGraph.card_neighborFinset_eq_degree]
    have key : cdg G d x * G.degree x + lamC G d x * (1 + cycD G d x)⁻¹ = 1 := by
      have hw := (w_pos G d x).ne'
      have hd : ((d : ℝ) + 1) ≠ 0 := by positivity
      unfold cdg lamC mChg
      field_simp
      ring
    have := mul_le_mul_of_nonneg_left h1 (cdg_nonneg G d x)
    linarith

/-! ### The hitting probability of `A`: a harmonic function -/

variable (A : Finset V)

/-- `uN n x = Pr_x(hit A within n steps, before ∂)`. -/
noncomputable def uN : ℕ → V → ℝ
  | 0, x => if x ∈ A then 1 else 0
  | n + 1, x => if x ∈ A then 1 else cdg G d x * ∑ y ∈ G.neighborFinset x, uN n y

lemma uN_nonneg (n : ℕ) : ∀ x, 0 ≤ uN G d A n x := by
  induction n with
  | zero => intro x; simp only [uN]; split_ifs <;> norm_num
  | succ n ih =>
    intro x
    simp only [uN]
    split_ifs
    · norm_num
    · exact mul_nonneg (cdg_nonneg G d x) (Finset.sum_nonneg fun y _ => ih y)

lemma uN_le_one (hdeg : ∀ v, G.degree v ≤ d + 1) (n : ℕ) : ∀ x, uN G d A n x ≤ 1 := by
  induction n with
  | zero => intro x; simp only [uN]; split_ifs <;> norm_num
  | succ n ih =>
    intro x
    simp only [uN]
    split_ifs
    · exact le_rfl
    · have h1 : ∑ y ∈ G.neighborFinset x, uN G d A n y ≤ G.degree x := by
        refine (Finset.sum_le_sum fun y _ => ih y).trans ?_
        simp [SimpleGraph.card_neighborFinset_eq_degree]
      have h2 : cdg G d x * G.degree x ≤ 1 := by
        unfold cdg
        rw [div_mul_eq_mul_div, div_le_one (w_pos G d x)]
        have : ((d : ℝ) + 1)⁻¹ * G.degree x ≤ 1 := by
          rw [inv_mul_le_iff₀ (by positivity), mul_one]
          exact_mod_cast hdeg x
        linarith [cycD_nonneg (G := G) d x]
      have := mul_le_mul_of_nonneg_left h1 (cdg_nonneg G d x)
      linarith

lemma uN_mono (n : ℕ) : ∀ x, uN G d A n x ≤ uN G d A (n + 1) x := by
  induction n with
  | zero =>
    intro x
    simp only [uN]
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (cdg_nonneg G d x) (Finset.sum_nonneg fun y _ => uN_nonneg G d A 0 y)
  | succ n ih =>
    intro x
    rw [uN, uN]
    split_ifs
    · exact le_rfl
    · exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ih y) (cdg_nonneg G d x)

/-- `u_A(x) = Pr_x(hit A before ∂) = lim_n uN n x`. -/
noncomputable def uLim (x : V) : ℝ := ⨆ n, uN G d A n x

lemma uN_tendsto (hdeg : ∀ v, G.degree v ≤ d + 1) (x : V) :
    Filter.Tendsto (fun n => uN G d A n x) Filter.atTop (nhds (uLim G d A x)) :=
  tendsto_atTop_ciSup (monotone_nat_of_le_succ fun n => uN_mono G d A n x)
    ⟨1, by rintro _ ⟨n, rfl⟩; exact uN_le_one G d A hdeg n x⟩

lemma uLim_nonneg (hdeg : ∀ v, G.degree v ≤ d + 1) (x : V) : 0 ≤ uLim G d A x :=
  ge_of_tendsto' (uN_tendsto G d A hdeg x) fun n => uN_nonneg G d A n x

lemma uLim_one (hdeg : ∀ v, G.degree v ≤ d + 1) {x : V} (hx : x ∈ A) : uLim G d A x = 1 := by
  have h : (fun n => uN G d A n x) = fun _ => 1 := by
    funext n
    cases n <;> simp [uN, hx]
  have := uN_tendsto G d A hdeg x
  rw [h] at this
  exact tendsto_nhds_unique this tendsto_const_nhds

lemma uLim_harm (hdeg : ∀ v, G.degree v ≤ d + 1) {x : V} (hx : x ∉ A) :
    uLim G d A x = cdg G d x * ∑ y ∈ G.neighborFinset x, uLim G d A y := by
  have h1 : Filter.Tendsto (fun n => uN G d A (n + 1) x) Filter.atTop (nhds (uLim G d A x)) :=
    (uN_tendsto G d A hdeg x).comp (Filter.tendsto_add_atTop_nat 1)
  have heq : (fun n => uN G d A (n + 1) x) =
      fun n => cdg G d x * ∑ y ∈ G.neighborFinset x, uN G d A n y := by
    funext n
    simp [uN, hx]
  rw [heq] at h1
  have h2 : Filter.Tendsto (fun n => cdg G d x * ∑ y ∈ G.neighborFinset x, uN G d A n y)
      Filter.atTop (nhds (cdg G d x * ∑ y ∈ G.neighborFinset x, uLim G d A y)) :=
    (tendsto_finsetSum _ fun y _ => uN_tendsto G d A hdeg y).const_mul _
  exact tendsto_nhds_unique h1 h2

/-- First-step decomposition: the exit mass after visiting `A` within `n` steps is at most any
nonnegative function equal to one on `A` and harmonic off `A`. -/
lemma sumA_le (u : V → ℝ) (hu0 : ∀ x, 0 ≤ u x)
    (hu1 : ∀ x ∈ A, u x = 1) (hharm : ∀ x ∉ A, u x = cdg G d x * ∑ y ∈ G.neighborFinset x, u y)
    (n : ℕ) : ∀ x, ∑ k ∈ range n, hsum G k (fun e => tailW G d e * ind A e) x ≤ u x := by
  induction n with
  | zero => intro x; simpa using hu0 x
  | succ n ih =>
    intro x
    by_cases hx : x ∈ A
    · rw [hu1 x hx]
      rw [Finset.sum_congr rfl fun k _ => hsumA_of_mem G d hx k]
      exact sumT_le_one G d (n + 1) x
    · rw [Finset.sum_range_succ', hsumA_zero G d hx, add_zero]
      simp_rw [hsumA_succ G d hx]
      rw [← Finset.mul_sum, Finset.sum_comm, hharm x hx]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ih y) (cdg_nonneg G d x)

/-- The excursion sum over interiors with `k+1` vertices that visit `A`, split at the head. -/
lemma excSum_eq (k : ℕ) :
    ∑ e ∈ chainLists G (k + 1), excW G d e * ind A e =
      ∑ x, lamC G d x * hsum G k (fun e => tailW G d e * ind A e) x := by
  unfold hsum
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e he => ?_
  obtain ⟨hlen, -⟩ := (mem_chainLists G).1 he
  cases e with
  | nil => simp at hlen
  | cons y e' =>
    rw [Finset.sum_eq_single y]
    · rw [if_pos (by simp), excW_cons]
      ring
    · intro x _ hxy
      rw [if_neg (by simp [Ne.symm hxy]), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ y) h

/-! ### The Dirichlet principle -/

/-- `(Lu)(x) = w_x u(x) − (d+1)⁻¹ Σ_{y∼x} u(y)` (the generator, weighted by `w_x`). -/
noncomputable def Lop (u : V → ℝ) (x : V) : ℝ :=
  (1 + cycD G d x) * u x - ((d : ℝ) + 1)⁻¹ * ∑ y ∈ G.neighborFinset x, u y

/-- The bilinear form of `𝓔`. -/
noncomputable def bil (a b : V → ℝ) : ℝ :=
  (1 / 2) * (∑ x, ∑ y ∈ G.neighborFinset x, (a x - a y) * (b x - b y)) / ((d : ℝ) + 1) +
    ∑ x, lamC G d x * (a x * b x)

omit [DecidableEq V] in
lemma nbr_swap (F : V → V → ℝ) :
    ∑ x, ∑ y ∈ G.neighborFinset x, F x y = ∑ x, ∑ y ∈ G.neighborFinset x, F y x := by
  simp_rw [SimpleGraph.neighborFinset_eq_filter, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases h : G.Adj x y
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (fun h' => h h'.symm)]

/-- Discrete Green formula: `𝓔(a, b) = Σ_x b(x) (La)(x)`. -/
lemma green (a b : V → ℝ) : bil G d a b = ∑ x, b x * Lop G d a x := by
  have h1 : ∑ x, ∑ y ∈ G.neighborFinset x, (a x - a y) * (b x - b y) =
      2 * ∑ x, b x * ∑ y ∈ G.neighborFinset x, (a x - a y) := by
    have hs : ∑ x, ∑ y ∈ G.neighborFinset x, (a x - a y) * (b x - b y) =
        ∑ x, ∑ y ∈ G.neighborFinset x, (a x - a y) * b x +
          ∑ x, ∑ y ∈ G.neighborFinset x, (a y - a x) * b y := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      ring
    rw [hs, nbr_swap G (fun x y => (a y - a x) * b y), ← two_mul]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  unfold bil
  rw [h1, ← mul_assoc, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_mul, Finset.sum_div,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_sub_distrib, Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree,
    nsmul_eq_mul]
  unfold Lop lamC mChg
  ring

lemma energy_eq_bil (a : V → ℝ) : energy G d a = bil G d a a := by
  unfold energy edgeE bil
  simp only [sq]

lemma bil_add (a b : V → ℝ) :
    bil G d (fun x => a x + b x) (fun x => a x + b x) =
      bil G d a a + 2 * bil G d a b + bil G d b b := by
  simp only [bil]
  have e1 : ∑ x, ∑ y ∈ G.neighborFinset x, (a x + b x - (a y + b y)) * (a x + b x - (a y + b y)) =
      ∑ x, ∑ y ∈ G.neighborFinset x, (a x - a y) * (a x - a y) +
        2 * ∑ x, ∑ y ∈ G.neighborFinset x, (a x - a y) * (b x - b y) +
        ∑ x, ∑ y ∈ G.neighborFinset x, (b x - b y) * (b x - b y) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  have e2 : ∑ x, lamC G d x * ((a x + b x) * (a x + b x)) =
      ∑ x, lamC G d x * (a x * a x) + 2 * ∑ x, lamC G d x * (a x * b x) +
        ∑ x, lamC G d x * (b x * b x) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  rw [e1, e2]
  ring

lemma energy_nonneg (hdeg : ∀ v, G.degree v ≤ d + 1) (a : V → ℝ) : 0 ≤ energy G d a := by
  unfold energy edgeE
  have h1 : 0 ≤ ∑ x, ∑ y ∈ G.neighborFinset x, (a x - a y) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : 0 ≤ ∑ x, lamC G d x * a x ^ 2 :=
    Finset.sum_nonneg fun x _ => mul_nonneg (lamC_nonneg G d hdeg x) (sq_nonneg _)
  exact add_nonneg (div_nonneg (mul_nonneg (by norm_num) h1) (by positivity)) h2

/-- **Dirichlet principle.** If `u = 1` on `A` and `Lu = 0` off `A`, then
`Σ_x λ(x) u(x) = 𝓔(u) ≤ 𝓔(g)` for every `g` equal to one on `A`. -/
lemma dirichlet (hdeg : ∀ v, G.degree v ≤ d + 1) (u g : V → ℝ) (hu1 : ∀ x ∈ A, u x = 1)
    (hg1 : ∀ x ∈ A, g x = 1) (hharm : ∀ x ∉ A, Lop G d u x = 0) :
    ∑ x, lamC G d x * u x ≤ energy G d g := by
  have hbil : bil G d u (fun x => g x - u x) = 0 := by
    rw [green]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hx : x ∈ A
    · rw [hu1 x hx, hg1 x hx, sub_self, zero_mul]
    · rw [hharm x hx, mul_zero]
  have hone : bil G d u (fun _ => 1) = ∑ x, lamC G d x * u x := by
    unfold bil
    simp
  have huu : bil G d u u = ∑ x, lamC G d x * u x := by
    rw [← hone, green, green]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ A
    · rw [hu1 x hx]
    · rw [hharm x hx, mul_zero, mul_zero]
  have key := bil_add G d u (fun x => g x - u x)
  have hfun : (fun x => u x + (g x - u x)) = g := funext fun x => by ring
  rw [hfun, hbil, huu] at key
  have := energy_nonneg G d hdeg (fun x => g x - u x)
  rw [energy_eq_bil] at this ⊢
  linarith

/-- **Capacity bound** (walks.md line 380): the excursion mass of interiors with at most `L`
vertices that visit `A` is at most `𝓔(g)` for every `g` equal to one on `A`. -/
theorem capacity (hdeg : ∀ v, G.degree v ≤ d + 1) (g : V → ℝ) (hg : ∀ x ∈ A, g x = 1) (L : ℕ) :
    ∑ k ∈ range L, ∑ e ∈ chainLists G (k + 1), excW G d e * ind A e ≤ energy G d g := by
  simp_rw [excSum_eq G d A]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  calc ∑ x, lamC G d x * ∑ k ∈ range L, hsum G k (fun e => tailW G d e * ind A e) x
      ≤ ∑ x, lamC G d x * uLim G d A x :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
          (sumA_le G d A (uLim G d A) (uLim_nonneg G d A hdeg) (fun x hx => uLim_one G d A hdeg hx)
            (fun x hx => uLim_harm G d A hdeg hx) L x) (lamC_nonneg G d hdeg x)
    _ ≤ energy G d g := by
        refine dirichlet G d A hdeg (uLim G d A) g (fun x hx => uLim_one G d A hdeg hx) hg
          fun x hx => ?_
        unfold Lop
        rw [uLim_harm G d A hdeg hx]
        unfold cdg
        have hw := (w_pos G d x).ne'
        field_simp
        ring

/-! ### Dyadic level sets (walks.md lines 384–387) -/

/-- `φ_T(a) = min((a − T)_+, T)`, the length of `[T, 2T] ∩ (−∞, a]`. -/
noncomputable def phi (T a : ℝ) : ℝ := min (max (a - T) 0) T

lemma phi_sum {t : ℝ} (ht : 0 < t) (a : ℝ) (n : ℕ) :
    ∑ j ∈ range n, phi (t * 2 ^ j) a = min (max (a - t) 0) (t * (2 ^ n - 1)) := by
  induction n with
  | zero =>
    simp only [Finset.sum_range_zero, pow_zero, sub_self, mul_zero]
    exact (min_eq_right (le_max_right _ _)).symm
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    unfold phi
    have hT1 : t ≤ t * 2 ^ n := le_mul_of_one_le_right ht.le (one_le_pow₀ (by norm_num))
    have e : t * (2 ^ (n + 1) - 1) = 2 * (t * 2 ^ n) - t := by rw [pow_succ]; ring
    have e' : t * (2 ^ n - 1) = t * 2 ^ n - t := by ring
    rw [e, e']
    generalize t * 2 ^ n = T at hT1 ⊢
    rcases le_total a T with h | h
    · have m1 : max (a - T) 0 = 0 := max_eq_right (by linarith)
      have m2 : min (max (a - t) 0) (T - t) = max (a - t) 0 :=
        min_eq_left (max_le (by linarith) (by linarith))
      have m3 : min (max (a - t) 0) (2 * T - t) = max (a - t) 0 :=
        min_eq_left (max_le (by linarith) (by linarith))
      rw [m1, m2, m3, min_eq_left (by linarith : (0 : ℝ) ≤ T), add_zero]
    · have m0 : max (a - t) 0 = a - t := max_eq_left (by linarith)
      have m1 : max (a - T) 0 = a - T := max_eq_left (by linarith)
      rw [m0, m1, min_eq_right (by linarith : T - t ≤ a - t)]
      rcases le_total (a - T) T with h2 | h2
      · rw [min_eq_left h2, min_eq_left (by linarith : a - t ≤ 2 * T - t)]
        ring
      · rw [min_eq_right h2, min_eq_right (by linarith : 2 * T - t ≤ a - t)]
        ring

lemma phi_mono (T : ℝ) {a b : ℝ} (h : a ≤ b) : phi T a ≤ phi T b :=
  min_le_min (max_le_max (by linarith) le_rfl) le_rfl

lemma phi_zero {T : ℝ} (hT : 0 < T) : phi T 0 = 0 := by
  unfold phi
  rw [max_eq_right (by linarith), min_eq_left hT.le]

lemma phi_eq_self {T a : ℝ} (hT : 0 < T) (h : 2 * T ≤ a) : phi T a = T := by
  unfold phi
  rw [max_eq_left (by linarith), min_eq_right (by linarith)]

lemma clamp_lip {t K p q : ℝ} (h : q ≤ p) :
    min (max (p - t) 0) K - min (max (q - t) 0) K ≤ p - q := by
  have h1 : max (p - t) 0 ≤ max (q - t) 0 + (p - q) :=
    max_le (by linarith [le_max_left (q - t) 0]) (by linarith [le_max_right (q - t) 0])
  rcases le_total (max (q - t) 0) K with h2 | h2
  · rw [min_eq_left h2]
    linarith [min_le_left (max (p - t) 0) K]
  · rw [min_eq_right h2]
    linarith [min_le_right (max (p - t) 0) K]

/-- On any interval `[b, a]`, the changes of the `φ_{t2^j}` are the lengths of disjoint pieces, so
their squares sum to at most `(a − b)²`. -/
lemma phi_sq_sum {t : ℝ} (ht : 0 < t) (a b : ℝ) (n : ℕ) :
    ∑ j ∈ range n, (phi (t * 2 ^ j) a - phi (t * 2 ^ j) b) ^ 2 ≤ (a - b) ^ 2 := by
  wlog hab : b ≤ a generalizing a b
  · have := this b a (le_of_not_ge hab)
    calc ∑ j ∈ range n, (phi (t * 2 ^ j) a - phi (t * 2 ^ j) b) ^ 2
        = ∑ j ∈ range n, (phi (t * 2 ^ j) b - phi (t * 2 ^ j) a) ^ 2 :=
          Finset.sum_congr rfl fun j _ => by ring
      _ ≤ (b - a) ^ 2 := this
      _ = (a - b) ^ 2 := by ring
  have hnn : ∀ j ∈ range n, 0 ≤ phi (t * 2 ^ j) a - phi (t * 2 ^ j) b :=
    fun j _ => sub_nonneg.2 (phi_mono _ hab)
  have hs : ∑ j ∈ range n, (phi (t * 2 ^ j) a - phi (t * 2 ^ j) b) ≤ a - b := by
    rw [Finset.sum_sub_distrib, phi_sum ht, phi_sum ht]
    exact clamp_lip hab
  have hs0 : 0 ≤ ∑ j ∈ range n, (phi (t * 2 ^ j) a - phi (t * 2 ^ j) b) := Finset.sum_nonneg hnn
  calc ∑ j ∈ range n, (phi (t * 2 ^ j) a - phi (t * 2 ^ j) b) ^ 2
      ≤ (∑ j ∈ range n, (phi (t * 2 ^ j) a - phi (t * 2 ^ j) b)) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg hnn
    _ ≤ (a - b) ^ 2 := pow_le_pow_left₀ hs0 hs 2

omit [DecidableEq V] in
/-- `g_j = min(1, 2^{1−j}s⁻¹(|f| − 2^{j−1}s)_+)`, the level function of `A_j = {|f| ≥ s 2^j}`. -/
noncomputable def gl (f : V → ℝ) (s : ℝ) (j : ℕ) (x : V) : ℝ :=
  phi (s / 2 * 2 ^ j) |f x| / (s / 2 * 2 ^ j)

omit [Fintype V] [DecidableEq V] in
lemma gl_one {f : V → ℝ} {s : ℝ} (hs : 0 < s) {j : ℕ} {x : V} (hx : s * 2 ^ j ≤ |f x|) :
    gl f s j x = 1 := by
  unfold gl
  have hT : 0 < s / 2 * 2 ^ j := by positivity
  rw [phi_eq_self hT (by linarith), div_self hT.ne']

lemma level_energy (hdeg : ∀ v, G.degree v ≤ d + 1) (f : V → ℝ) {s : ℝ} (hs : 0 < s) (N : ℕ) :
    ∑ j ∈ range N, (s * 2 ^ j) ^ 2 * energy G d (gl f s j) ≤ 4 * energy G d f := by
  have hloc : ∀ g : V → ℝ, energy G d g = ∑ x, ((1 / 2) * ((d : ℝ) + 1)⁻¹ *
      ∑ y ∈ G.neighborFinset x, (g x - g y) ^ 2 + lamC G d x * g x ^ 2) := by
    intro g
    unfold energy edgeE
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  have ht : 0 < s / 2 := by positivity
  have hpair : ∀ j x y, (s * 2 ^ j) ^ 2 * (gl f s j x - gl f s j y) ^ 2 =
      4 * (phi (s / 2 * 2 ^ j) |f x| - phi (s / 2 * 2 ^ j) |f y|) ^ 2 := by
    intro j x y
    unfold gl
    have hT : (s / 2 * 2 ^ j) ≠ 0 := by positivity
    field_simp
    ring
  have hself : ∀ j x, (s * 2 ^ j) ^ 2 * gl f s j x ^ 2 =
      4 * (phi (s / 2 * 2 ^ j) |f x| - phi (s / 2 * 2 ^ j) 0) ^ 2 := by
    intro j x
    unfold gl
    have hT : 0 < s / 2 * 2 ^ j := by positivity
    rw [phi_zero hT, sub_zero]
    field_simp
    ring
  have hedge : ∀ x y, ∑ j ∈ range N, (s * 2 ^ j) ^ 2 * (gl f s j x - gl f s j y) ^ 2 ≤
      4 * (f x - f y) ^ 2 := by
    intro x y
    rw [Finset.sum_congr rfl fun j _ => hpair j x y, ← Finset.mul_sum]
    have h1 := phi_sq_sum ht |f x| |f y| N
    have h2 : (|f x| - |f y|) ^ 2 ≤ (f x - f y) ^ 2 := by
      calc (|f x| - |f y|) ^ 2 = |(|f x| - |f y|)| ^ 2 := (sq_abs _).symm
        _ ≤ |f x - f y| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (abs_abs_sub_abs_le_abs_sub _ _) 2
        _ = (f x - f y) ^ 2 := sq_abs _
    linarith
  have hlam : ∀ x, ∑ j ∈ range N, (s * 2 ^ j) ^ 2 * gl f s j x ^ 2 ≤ 4 * f x ^ 2 := by
    intro x
    rw [Finset.sum_congr rfl fun j _ => hself j x, ← Finset.mul_sum]
    have h1 := phi_sq_sum ht |f x| 0 N
    rw [sub_zero, sq_abs] at h1
    linarith
  have hD : (0 : ℝ) ≤ (1 / 2) * ((d : ℝ) + 1)⁻¹ := by positivity
  have hL : ∑ j ∈ range N, (s * 2 ^ j) ^ 2 * energy G d (gl f s j) =
      ∑ x, ∑ j ∈ range N, (s * 2 ^ j) ^ 2 * ((1 / 2) * ((d : ℝ) + 1)⁻¹ *
        ∑ y ∈ G.neighborFinset x, (gl f s j x - gl f s j y) ^ 2 + lamC G d x * gl f s j x ^ 2) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hloc, Finset.mul_sum]
  rw [hL, hloc f, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  have hsplit : ∑ j ∈ range N, (s * 2 ^ j) ^ 2 * ((1 / 2) * ((d : ℝ) + 1)⁻¹ *
        ∑ y ∈ G.neighborFinset x, (gl f s j x - gl f s j y) ^ 2 + lamC G d x * gl f s j x ^ 2) =
      (1 / 2) * ((d : ℝ) + 1)⁻¹ * ∑ y ∈ G.neighborFinset x,
          ∑ j ∈ range N, (s * 2 ^ j) ^ 2 * (gl f s j x - gl f s j y) ^ 2 +
        lamC G d x * ∑ j ∈ range N, (s * 2 ^ j) ^ 2 * gl f s j x ^ 2 := by
    rw [Finset.sum_comm (s := G.neighborFinset x), Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum]
    ring
  rw [hsplit]
  have e1 : (1 / 2) * ((d : ℝ) + 1)⁻¹ * ∑ y ∈ G.neighborFinset x,
      ∑ j ∈ range N, (s * 2 ^ j) ^ 2 * (gl f s j x - gl f s j y) ^ 2 ≤
      (1 / 2) * ((d : ℝ) + 1)⁻¹ * ∑ y ∈ G.neighborFinset x, 4 * (f x - f y) ^ 2 :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => hedge x y) hD
  have e2 := mul_le_mul_of_nonneg_left (hlam x) (lamC_nonneg G d hdeg x)
  rw [← Finset.mul_sum] at e1
  nlinarith

/-! ### The excursion maximum and the level sets -/

omit [Fintype V] [DecidableEq V] in
lemma maxSq_cons (f : V → ℝ) (v : V) (e : List V) :
    maxSq f (v :: e) = max (f v ^ 2) (maxSq f e) := by
  simp [maxSq]

omit [Fintype V] [DecidableEq V] in
lemma maxSq_cases (f : V → ℝ) (e : List V) : maxSq f e = 0 ∨ ∃ v ∈ e, maxSq f e = f v ^ 2 := by
  induction e with
  | nil => left; simp [maxSq]
  | cons v e ih =>
    rw [maxSq_cons]
    rcases max_choice (f v ^ 2) (maxSq f e) with hm | hm
    · right
      exact ⟨v, List.mem_cons_self, hm⟩
    · rw [hm]
      rcases ih with h0 | ⟨w, hw, hw'⟩
      · left; exact h0
      · right; exact ⟨w, List.mem_cons_of_mem _ hw, hw'⟩

lemma dyadic {s a : ℝ} (N : ℕ) (h1 : s ≤ a) (h2 : a < s * 2 ^ N) :
    ∃ j < N, s * 2 ^ j ≤ a ∧ a < s * 2 ^ (j + 1) := by
  induction N with
  | zero => simp at h2; linarith
  | succ N ih =>
    by_cases h : a < s * 2 ^ N
    · obtain ⟨j, hj, hj'⟩ := ih h
      exact ⟨j, by omega, hj'⟩
    · exact ⟨N, by omega, le_of_not_gt h, h2⟩

omit [DecidableEq V] in
/-- The level set `A_j = {x : |f(x)| ≥ s 2^j}`. -/
noncomputable def lev (f : V → ℝ) (s : ℝ) (j : ℕ) : Finset V :=
  univ.filter fun v => s * 2 ^ j ≤ |f v|

/-- `max_{v∈e} f(v)² ≤ 4 Σ_j (s2^j)² 1{e visits A_j}` when `s` is at most every nonzero `|f|` and
`|f| < s 2^N`. -/
lemma maxSq_le_levels (f : V → ℝ) {s : ℝ} {N : ℕ} (hmin : ∀ v, f v ≠ 0 → s ≤ |f v|)
    (hmax : ∀ v, |f v| < s * 2 ^ N) (e : List V) :
    maxSq f e ≤ 4 * ∑ j ∈ range N, (s * 2 ^ j) ^ 2 * ind (lev f s j) e := by
  have hR : 0 ≤ ∑ j ∈ range N, (s * 2 ^ j) ^ 2 * ind (lev f s j) e :=
    Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (ind_nonneg _ _)
  rcases maxSq_cases f e with h0 | ⟨v, hv, hm⟩
  · rw [h0]
    linarith
  · by_cases hfv : f v = 0
    · rw [hm, hfv]
      linarith
    · obtain ⟨j, hj, hj1, hj2⟩ := dyadic N (hmin v hfv) (hmax v)
      have hterm : (s * 2 ^ j) ^ 2 * ind (lev f s j) e = (s * 2 ^ j) ^ 2 := by
        rw [ind_eq_one hv (by simp [lev, hj1]), mul_one]
      have hle := Finset.single_le_sum (f := fun j => (s * 2 ^ j) ^ 2 * ind (lev f s j) e)
        (fun j _ => mul_nonneg (sq_nonneg _) (ind_nonneg _ _)) (Finset.mem_range.2 hj)
      rw [hterm] at hle
      have hsq : f v ^ 2 ≤ 4 * (s * 2 ^ j) ^ 2 := by
        calc f v ^ 2 = |f v| ^ 2 := (sq_abs _).symm
          _ ≤ (s * 2 ^ (j + 1)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hj2.le 2
          _ = 4 * (s * 2 ^ j) ^ 2 := by rw [pow_succ]; ring
      rw [hm]
      linarith

/-- **(32), capacity half**, with `C = 16`, for every `d` and every graph of maximum degree at
most `d + 1`. -/
theorem cap_main (hdeg : ∀ v, G.degree v ≤ d + 1) (f : V → ℝ) (L : ℕ) :
    excMax G d f L ≤ 16 * energy G d f := by
  by_cases hf : ∀ v, f v = 0
  · have h0 : excMax G d f L = 0 := by
      unfold excMax
      refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun e _ => ?_
      rcases maxSq_cases f e with h | ⟨v, _, h⟩
      · rw [h, mul_zero]
      · rw [h, hf v]
        ring
    rw [h0]
    linarith [energy_nonneg G d hdeg f]
  obtain ⟨v1, hv1⟩ := not_forall.1 hf
  obtain ⟨v0, hv0, hmin0⟩ := Finset.exists_min_image (univ.filter fun v => f v ≠ 0)
    (fun v => |f v|) ⟨v1, by simp [hv1]⟩
  have hs : 0 < |f v0| := abs_pos.2 (Finset.mem_filter.1 hv0).2
  have hmin : ∀ v, f v ≠ 0 → |f v0| ≤ |f v| := fun v hv => hmin0 v (by simp [hv])
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ((∑ v, |f v|) / |f v0|) (by norm_num : (1 : ℝ) < 2)
  have hmax : ∀ v, |f v| < |f v0| * 2 ^ N := by
    intro v
    have h1 : |f v| ≤ ∑ v, |f v| :=
      Finset.single_le_sum (f := fun v => |f v|) (fun v _ => abs_nonneg (f v)) (Finset.mem_univ v)
    rw [div_lt_iff₀ hs] at hN
    linarith
  set s := |f v0| with hsdef
  calc excMax G d f L
      = ∑ k ∈ range L, ∑ e ∈ chainLists G (k + 1), excW G d e * maxSq f e := rfl
    _ ≤ ∑ k ∈ range L, ∑ e ∈ chainLists G (k + 1), excW G d e *
          (4 * ∑ j ∈ range N, (s * 2 ^ j) ^ 2 * ind (lev f s j) e) :=
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun e _ =>
          mul_le_mul_of_nonneg_left (maxSq_le_levels f hmin hmax e) (excW_nonneg G d hdeg e)
    _ = 4 * ∑ j ∈ range N, (s * 2 ^ j) ^ 2 *
          ∑ k ∈ range L, ∑ e ∈ chainLists G (k + 1), excW G d e * ind (lev f s j) e := by
        rw [Finset.mul_sum]
        have hj : ∀ j ∈ range N, 4 * ((s * 2 ^ j) ^ 2 *
            ∑ k ∈ range L, ∑ e ∈ chainLists G (k + 1), excW G d e * ind (lev f s j) e) =
            ∑ k ∈ range L, ∑ e ∈ chainLists G (k + 1),
              excW G d e * (4 * ((s * 2 ^ j) ^ 2 * ind (lev f s j) e)) := by
          intro j _
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => ?_
          ring
        rw [Finset.sum_congr rfl hj, Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
    _ ≤ 4 * ∑ j ∈ range N, (s * 2 ^ j) ^ 2 * energy G d (gl f s j) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by norm_num)
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        exact capacity G d (lev f s j) hdeg (gl f s j)
          (fun x hx => gl_one hs (by simpa [lev] using hx)) L
    _ ≤ 4 * (4 * energy G d f) :=
        mul_le_mul_of_nonneg_left (level_energy G d hdeg f hs N) (by norm_num)
    _ = 16 * energy G d f := by ring

end Cap32

/-- `Cap32Stmt d` holds for every `d` (the proof never uses `2 ≤ d`). -/
theorem cap32_all (d : ℕ) : Cap32Stmt d :=
  ⟨16, fun _ _ _ G _ hdeg f L => Cap32.cap_main G d hdeg f L⟩

set_option linter.unusedVariables false in
/-- **CAP32 = (32), capacity half** (walks.md lines 378–387), the frozen statement `Cap32Stmt`,
with `C = 16`. The hypothesis `2 ≤ d` of the template is not needed. -/
theorem cap32_proof {d : ℕ} (hd : 2 ≤ d) : Cap32Stmt d := cap32_all d

/-- The template `cap32_node` of `WalksT2Sub.lean` (same name, same type). -/
theorem cap32_node {d : ℕ} (hd : 2 ≤ d) : Cap32Stmt d := cap32_proof hd

end W15b
end Walks
end CritFPTAS
