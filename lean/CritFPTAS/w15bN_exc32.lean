import CritFPTAS.WalksT2Stmts

/-!
# WALKS-15 (T2), node (32a): the excursion half of (32)

Proves `exc32_proof : Exc32Stmt d` for `2 ≤ d`, the node `exc32_node` of `WalksT2Sub.lean` (same
type; no `may_assume`), and restates it under the template's name `exc32_node`.

Source: `proof/walks.md` (sha256 `f99aa840…`) lines 370–376: "Reversing the initial portion of an
excursion gives `Σ_x w_x f(x)² h_l(x)² = w_∂ E_∂ Σ_{0<j<ζ} f(Z_j)² 1{j ≤ l, ζ−j ≤ l}`. … For any
one excursion the sum over dyadic `r` of the right-hand integrand at `l = Mr`, with weights `1/r`,
is at most `4M max_{j<ζ} f(Z_j)²`. This follows since `ζ ≤ 2Mr` is necessary."

**Proof.** Write `w_x = 1 + D(x)` and `c = (d+1)⁻¹`.

* *Walk expansion of `h_l`* (`w15bExc_hitP_eq`). `h_l(x) = Σ_{a<l} R_a(x)`, where `R_a = R^λ_a`
  is defined by recursion: `R^ψ_0(x) = w_x⁻¹ ψ(x)`, `R^ψ_{a+1}(x) = w_x⁻¹ c Σ_{y∼x} R^ψ_a(y)`
  (`w15bExc_R`). The recursion of `hitP` is exactly this, summed over `a < l`.
* *Detailed balance* (`w15bExc_R_succ`): `R^ψ_{a+1} = R^{Kψ}_a` with
  `(Kψ)(z) = Σ_{y∼z} c w_y⁻¹ ψ(y)` (the time reversal of the chain, as an identity of recursions).
* *Excursion identity with a marked position* (`w15bExc_Z`, `w15bExc_Q`). For walks
  `e = [e₀, …, e_k]` let `tw^ψ(e) = Π_i w_{e_i}⁻¹ c^k ψ(e_k)` (`w15bExc_tw`), so that
  `excW e = λ(e₀) tw^λ(e)` (`w15bExc_excW_eq`). Then for all `a, b` and all `φ, ψ, g`,
  `Σ_{e ∈ chainLists (a+b+1)} φ(e₀) tw^ψ(e) g(e_a) = Σ_x g(x) w_x R^φ_a(x) R^ψ_b(x)`,
  by induction on `a` (peeling the first vertex, `w15bExc_sum_CL_cons`, turns `φ` into `Kφ`) with
  base case `a = 0` an induction on `b`. With `φ = ψ = λ`, `g = f²` this is the reversal identity of
  walks.md line 372, split by the two half-lengths `a + 1`, `b + 1`.
* *One scale* (`w15bExc_pair`, `w15bExc_diag`). Summing over `a, b < l` and bounding
  `f(e_a)² ≤ max_{v∈e} f(v)²`: `Σ_x w_x f(x)² h_l(x)² ≤ Σ_{a,b<l} E_{a+b} ≤ Σ_{k<2l} (k+1) E_k`,
  where `E_k = Σ_{e ∈ chainLists (k+1)} excW e · maxSq f e ≥ 0`.
* *Dyadic sum* (`w15bExc_geo`, `w15bExc_dyad`). With `l = M 2^j`, for each `k`,
  `(k+1) Σ_{j<N, k < 2M2^j} 2^{-j} ≤ 2 min(k+1, 2M) ≤ 4M` (an induction on `N`), so the weighted
  sum is at most `4M Σ_{k < 2M2^N} E_k = 4M · excMax G d f (2M·2^N)`.
* `w_x ≥ 1` (`cycD_nonneg`) drops the weight on the left.

Constant: `C = 4M` (independent of `d`, `N`, the graph and `f`). The hypothesis `2 ≤ d` is not
needed; `deg ≤ d + 1` is used only for `λ ≥ 0` (so `excW ≥ 0`).

Reused (`CritFPTAS` root, exact names): `Walks.cycD_nonneg`; Mathlib `Finset.sum_comm'`,
`Finset.sum_image`, `Finset.sum_filter`, `Finset.sum_product_right`, `Finset.sum_mul_sum`,
`List.isChain_cons_cons`, `List.ofFn_getElem`, `List.mem_of_getElem?`, `List.prod_nonneg`.
-/

namespace CritFPTAS
namespace Walks
namespace W15b

open Finset

section exc32

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

/-- `w_x = 1 + D(x) > 0`. -/
lemma w15bExc_w_pos (x : V) : 0 < 1 + cycD G d x := by
  have := cycD_nonneg (G := G) d x
  linarith

/-- Weight of a walk `e = [e₀, …, e_k]` with end weight `ψ`: `Π_i w_{e_i}⁻¹ (d+1)^{-k} ψ(e_k)`. -/
noncomputable def w15bExc_tw (ψ : V → ℝ) (e : List V) : ℝ :=
  (e.map (fun v => (1 + cycD G d v)⁻¹)).prod * (((d : ℝ) + 1)⁻¹) ^ (e.length - 1) *
    e.getLast?.elim 0 ψ

/-- `R^ψ_a(x)`: the total `tw^ψ` weight of the walks from `x` with `a` steps, by recursion. -/
noncomputable def w15bExc_R (ψ : V → ℝ) : ℕ → V → ℝ
  | 0, x => (1 + cycD G d x)⁻¹ * ψ x
  | a + 1, x => (1 + cycD G d x)⁻¹ * ((d : ℝ) + 1)⁻¹ *
      ∑ y ∈ G.neighborFinset x, w15bExc_R ψ a y

/-- The one-step operator `(Kφ)(z) = Σ_{y ∼ z} (d+1)⁻¹ w_y⁻¹ φ(y)`. -/
noncomputable def w15bExc_K (φ : V → ℝ) (z : V) : ℝ :=
  ∑ y ∈ G.neighborFinset z, ((d : ℝ) + 1)⁻¹ * (1 + cycD G d y)⁻¹ * φ y

lemma w15bExc_R_zero (ψ : V → ℝ) (x : V) :
    w15bExc_R G d ψ 0 x = (1 + cycD G d x)⁻¹ * ψ x := rfl

lemma w15bExc_R_succ_def (ψ : V → ℝ) (a : ℕ) (x : V) :
    w15bExc_R G d ψ (a + 1) x =
      (1 + cycD G d x)⁻¹ * ((d : ℝ) + 1)⁻¹ * ∑ y ∈ G.neighborFinset x, w15bExc_R G d ψ a y := rfl

/-- Time reversal as an identity of recursions: `R^ψ_{a+1} = R^{Kψ}_a`. -/
lemma w15bExc_R_succ (a : ℕ) : ∀ (ψ : V → ℝ) (x : V),
    w15bExc_R G d ψ (a + 1) x = w15bExc_R G d (w15bExc_K G d ψ) a x := by
  induction a with
  | zero =>
    intro ψ x
    rw [w15bExc_R_succ_def, w15bExc_R_zero, w15bExc_K, mul_sum, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [w15bExc_R_zero]
    ring
  | succ a ih =>
    intro ψ x
    rw [w15bExc_R_succ_def, w15bExc_R_succ_def]
    congr 1
    exact sum_congr rfl fun y _ => ih ψ y

/-- The walk expansion `h_l(x) = Σ_{a<l} R^λ_a(x)`. -/
lemma w15bExc_hitP_eq (l : ℕ) : ∀ x : V,
    hitP G d l x = ∑ a ∈ range l, w15bExc_R G d (lamC G d) a x := by
  induction l with
  | zero => intro x; simp [hitP]
  | succ l ih =>
    intro x
    rw [sum_range_succ']
    simp only [hitP, ih, w15bExc_R_succ_def, w15bExc_R_zero]
    rw [← mul_sum, ← mul_sum, sum_comm, div_eq_mul_inv]
    ring

/-! ### Walks as lists -/

lemma w15bExc_tw_single (ψ : V → ℝ) (x : V) :
    w15bExc_tw G d ψ [x] = (1 + cycD G d x)⁻¹ * ψ x := by
  simp [w15bExc_tw]

lemma w15bExc_tw_cons (ψ : V → ℝ) (y z : V) (r : List V) :
    w15bExc_tw G d ψ (y :: z :: r) =
      (1 + cycD G d y)⁻¹ * ((d : ℝ) + 1)⁻¹ * w15bExc_tw G d ψ (z :: r) := by
  simp only [w15bExc_tw, List.map_cons, List.prod_cons, List.length_cons, List.getLast?_cons_cons,
    Nat.add_sub_cancel]
  rw [pow_succ]
  ring

lemma w15bExc_mem_listsLen {n : ℕ} {e : List V} : e ∈ listsLen V n ↔ e.length = n := by
  unfold listsLen
  simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨g, rfl⟩
    simp
  · rintro rfl
    exact ⟨fun i => e[i.1], List.ofFn_getElem⟩

lemma w15bExc_mem_CL {n : ℕ} {e : List V} :
    e ∈ chainLists G n ↔ e.length = n ∧ e.IsChain G.Adj := by
  unfold chainLists
  rw [mem_filter, w15bExc_mem_listsLen]

lemma w15bExc_CL_succ (n : ℕ) : chainLists G (n + 1) =
    ((univ ×ˢ chainLists G n).filter (fun p : V × List V => (p.1 :: p.2).IsChain G.Adj)).image
      (fun p => p.1 :: p.2) := by
  ext e
  simp only [w15bExc_mem_CL, mem_image, mem_filter, mem_product, mem_univ, true_and,
    Prod.exists]
  constructor
  · rintro ⟨hlen, hch⟩
    cases e with
    | nil => simp at hlen
    | cons y r =>
      exact ⟨y, r, ⟨⟨by simpa using hlen, hch.tail⟩, hch⟩, rfl⟩
  · rintro ⟨y, r, ⟨⟨hlen, -⟩, hch⟩, rfl⟩
    exact ⟨by simp [hlen], hch⟩

/-- Sums over walks with `n + 1` vertices, by the first vertex. -/
lemma w15bExc_sum_CL_succ (n : ℕ) (F : List V → ℝ) :
    ∑ e ∈ chainLists G (n + 1), F e =
      ∑ r ∈ chainLists G n, ∑ y, if (y :: r).IsChain G.Adj then F (y :: r) else 0 := by
  rw [w15bExc_CL_succ, sum_image, sum_filter, sum_product_right]
  intro p _ q _ h
  simp only [List.cons.injEq] at h
  exact Prod.ext h.1 h.2

lemma w15bExc_CL_zero : chainLists G 0 = {[]} := by
  ext e
  simp only [w15bExc_mem_CL, mem_singleton, List.length_eq_zero_iff]
  constructor
  · rintro ⟨h, -⟩
    exact h
  · rintro rfl
    exact ⟨rfl, List.isChain_nil⟩

/-- Peeling the first vertex of a walk with at least two vertices: the start weight `φ` becomes
`Kφ`. -/
lemma w15bExc_sum_CL_cons (n : ℕ) (φ ψ : V → ℝ) (m : List V → ℝ) :
    ∑ e ∈ chainLists G (n + 1 + 1), e.head?.elim 0 φ * w15bExc_tw G d ψ e * m e.tail =
      ∑ r ∈ chainLists G (n + 1),
        r.head?.elim 0 (w15bExc_K G d φ) * w15bExc_tw G d ψ r * m r := by
  rw [w15bExc_sum_CL_succ]
  refine sum_congr rfl fun r hr => ?_
  rw [w15bExc_mem_CL] at hr
  obtain ⟨hlen, hch⟩ := hr
  cases r with
  | nil => simp at hlen
  | cons z t =>
    simp only [List.isChain_cons_cons, hch, and_true, List.head?_cons, Option.elim,
      List.tail_cons, w15bExc_tw_cons, w15bExc_K, sum_mul]
    rw [← sum_filter]
    have hN : (univ.filter fun y => G.Adj y z) = G.neighborFinset z := by
      ext y
      simp [G.adj_comm]
    rw [hN]
    refine sum_congr rfl fun y _ => ?_
    ring

/-- The excursion identity at the first vertex. -/
lemma w15bExc_Z (ψ : V → ℝ) (b : ℕ) : ∀ φ : V → ℝ,
    ∑ e ∈ chainLists G (b + 1), e.head?.elim 0 φ * w15bExc_tw G d ψ e =
      ∑ x, φ x * w15bExc_R G d ψ b x := by
  induction b with
  | zero =>
    intro φ
    rw [w15bExc_sum_CL_succ, w15bExc_CL_zero, sum_singleton]
    refine sum_congr rfl fun y _ => ?_
    simp [w15bExc_tw_single, w15bExc_R_zero]
  | succ b ih =>
    intro φ
    have h := w15bExc_sum_CL_cons G d b φ ψ (fun _ => 1)
    simp only [mul_one] at h
    rw [h, ih]
    simp only [w15bExc_K, sum_mul]
    rw [sum_comm' (t' := univ) (s' := fun y => G.neighborFinset y)
      (fun x y => by simp [SimpleGraph.mem_neighborFinset, G.adj_comm])]
    refine sum_congr rfl fun y _ => ?_
    rw [w15bExc_R_succ_def, mul_sum, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    ring

/-- The excursion identity with a marked position `a`:
`Σ_{e} φ(e₀) tw^ψ(e) g(e_a) = Σ_x g(x) w_x R^φ_a(x) R^ψ_b(x)` over walks with `a + b + 1`
vertices. -/
lemma w15bExc_Q (ψ g : V → ℝ) (b a : ℕ) : ∀ φ : V → ℝ,
    ∑ e ∈ chainLists G (a + b + 1), e.head?.elim 0 φ * w15bExc_tw G d ψ e * e[a]?.elim 0 g =
      ∑ x, g x * ((1 + cycD G d x) * w15bExc_R G d φ a x) * w15bExc_R G d ψ b x := by
  induction a with
  | zero =>
    intro φ
    rw [zero_add]
    have h := w15bExc_Z G d ψ b (fun x => φ x * g x)
    rw [show (∑ e ∈ chainLists G (b + 1),
        e.head?.elim 0 φ * w15bExc_tw G d ψ e * e[0]?.elim 0 g) =
        ∑ e ∈ chainLists G (b + 1), e.head?.elim 0 (fun x => φ x * g x) * w15bExc_tw G d ψ e from
      sum_congr rfl fun e _ => by
        rcases e with _ | ⟨y, r⟩
        · simp
        · simp only [List.head?_cons, Option.elim, List.getElem?_cons_zero]
          ring]
    rw [h]
    refine sum_congr rfl fun x _ => ?_
    have hw := (w15bExc_w_pos G d x).ne'
    rw [w15bExc_R_zero, show (1 + cycD G d x) * ((1 + cycD G d x)⁻¹ * φ x) = φ x by
      rw [← mul_assoc, mul_inv_cancel₀ hw, one_mul]]
    ring
  | succ a ih =>
    intro φ
    rw [show a + 1 + b + 1 = a + b + 1 + 1 by omega]
    have h := w15bExc_sum_CL_cons G d (a + b) φ ψ (fun r : List V => r[a]?.elim 0 g)
    rw [show (∑ e ∈ chainLists G (a + b + 1 + 1),
        e.head?.elim 0 φ * w15bExc_tw G d ψ e * e[a + 1]?.elim 0 g) =
        ∑ e ∈ chainLists G (a + b + 1 + 1),
          e.head?.elim 0 φ * w15bExc_tw G d ψ e * e.tail[a]?.elim 0 g from
      sum_congr rfl fun e _ => by rcases e with _ | ⟨y, r⟩ <;> simp]
    rw [h, ih]
    refine sum_congr rfl fun x _ => ?_
    rw [w15bExc_R_succ]

/-- `excW e = λ(e₀) · tw^λ(e)`. -/
lemma w15bExc_excW_eq (e : List V) :
    excW G d e = e.head?.elim 0 (lamC G d) * w15bExc_tw G d (lamC G d) e := by
  rcases e with _ | ⟨x, r⟩
  · simp [excW]
  · simp only [excW, w15bExc_tw, List.head?_cons, List.getLast?_cons, Option.elim]
    ring

/-! ### Nonnegativity and the maximum -/

/-- `λ(x) ≥ 0` when `deg ≤ d + 1`. -/
lemma w15bExc_lamC_nonneg (hdeg : ∀ v, G.degree v ≤ d + 1) (x : V) : 0 ≤ lamC G d x := by
  unfold lamC mChg
  have h1 : (G.degree x : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast hdeg x
  have h2 : (G.degree x : ℝ) / ((d : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact h1
  have h3 := cycD_nonneg (G := G) d x
  linarith

lemma w15bExc_tw_nonneg {ψ : V → ℝ} (hψ : ∀ x, 0 ≤ ψ x) (e : List V) :
    0 ≤ w15bExc_tw G d ψ e := by
  unfold w15bExc_tw
  refine mul_nonneg (mul_nonneg ?_ (by positivity)) ?_
  · apply List.prod_nonneg
    intro a ha
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 ha
    exact inv_nonneg.2 (w15bExc_w_pos G d v).le
  · rcases e.getLast? with _ | v
    · simp
    · exact hψ v

lemma w15bExc_excW_nonneg (hdeg : ∀ v, G.degree v ≤ d + 1) (e : List V) : 0 ≤ excW G d e := by
  rw [w15bExc_excW_eq]
  refine mul_nonneg ?_ (w15bExc_tw_nonneg G d (w15bExc_lamC_nonneg G d hdeg) e)
  rcases e with _ | ⟨x, r⟩
  · simp
  · exact w15bExc_lamC_nonneg G d hdeg x

omit [Fintype V] [DecidableEq V] in
lemma w15bExc_maxSq_nonneg (f : V → ℝ) (e : List V) : 0 ≤ maxSq f e := by
  induction e with
  | nil => simp [maxSq]
  | cons v e ih =>
    simp only [maxSq, List.foldr_cons] at ih ⊢
    exact le_max_of_le_right ih

omit [Fintype V] [DecidableEq V] in
lemma w15bExc_le_maxSq (f : V → ℝ) {e : List V} {v : V} (hv : v ∈ e) : f v ^ 2 ≤ maxSq f e := by
  induction e with
  | nil => simp at hv
  | cons u e ih =>
    simp only [maxSq, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.1 hv with rfl | h
    · exact le_max_left _ _
    · exact le_max_of_le_right (ih h)

omit [Fintype V] [DecidableEq V] in
lemma w15bExc_mark_le (f : V → ℝ) (e : List V) (a : ℕ) :
    e[a]?.elim 0 (fun v => f v ^ 2) ≤ maxSq f e := by
  cases h : e[a]? with
  | none => simpa using w15bExc_maxSq_nonneg f e
  | some v => exact w15bExc_le_maxSq f (List.mem_of_getElem? h)

/-! ### One scale -/

/-- `Σ_x w_x f(x)² h_l(x)² ≤ Σ_{a,b<l} E_{a+b}`. -/
lemma w15bExc_pair (hdeg : ∀ v, G.degree v ≤ d + 1) (f : V → ℝ) (l : ℕ) :
    ∑ x, (1 + cycD G d x) * f x ^ 2 * hitP G d l x ^ 2 ≤
      ∑ a ∈ range l, ∑ b ∈ range l,
        ∑ e ∈ chainLists G (a + b + 1), excW G d e * maxSq f e := by
  have key : ∀ x, (1 + cycD G d x) * f x ^ 2 * hitP G d l x ^ 2 =
      ∑ a ∈ range l, ∑ b ∈ range l, f x ^ 2 *
        ((1 + cycD G d x) * w15bExc_R G d (lamC G d) a x) * w15bExc_R G d (lamC G d) b x := by
    intro x
    rw [w15bExc_hitP_eq, sq (∑ a ∈ range l, w15bExc_R G d (lamC G d) a x), sum_mul_sum, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun b _ => ?_
    ring
  calc ∑ x, (1 + cycD G d x) * f x ^ 2 * hitP G d l x ^ 2
      = ∑ x, ∑ a ∈ range l, ∑ b ∈ range l, f x ^ 2 *
          ((1 + cycD G d x) * w15bExc_R G d (lamC G d) a x) * w15bExc_R G d (lamC G d) b x :=
        sum_congr rfl fun x _ => key x
    _ = ∑ a ∈ range l, ∑ b ∈ range l, ∑ x, f x ^ 2 *
          ((1 + cycD G d x) * w15bExc_R G d (lamC G d) a x) * w15bExc_R G d (lamC G d) b x := by
        rw [sum_comm]
        exact sum_congr rfl fun a _ => sum_comm
    _ = ∑ a ∈ range l, ∑ b ∈ range l, ∑ e ∈ chainLists G (a + b + 1),
          e.head?.elim 0 (lamC G d) * w15bExc_tw G d (lamC G d) e *
            e[a]?.elim 0 (fun v => f v ^ 2) :=
        sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
          (w15bExc_Q G d (lamC G d) (fun v => f v ^ 2) b a (lamC G d)).symm
    _ ≤ ∑ a ∈ range l, ∑ b ∈ range l,
          ∑ e ∈ chainLists G (a + b + 1), excW G d e * maxSq f e := by
        refine sum_le_sum fun a _ => sum_le_sum fun b _ => sum_le_sum fun e _ => ?_
        rw [← w15bExc_excW_eq]
        exact mul_le_mul_of_nonneg_left (w15bExc_mark_le f e a)
          (w15bExc_excW_nonneg G d hdeg e)

end exc32

/-! ### The dyadic bookkeeping (pure real analysis) -/

/-- `Σ_{a,b<l} E_{a+b} ≤ Σ_{k<2l} (k+1) E_k` for `E ≥ 0`. -/
lemma w15bExc_diag (E : ℕ → ℝ) (hE : ∀ k, 0 ≤ E k) (l : ℕ) :
    ∑ a ∈ range l, ∑ b ∈ range l, E (a + b) ≤ ∑ k ∈ range (2 * l), ((k : ℝ) + 1) * E k := by
  have h1 : ∀ a ∈ range l, ∑ b ∈ range l, E (a + b) ≤
      ∑ k ∈ range (2 * l), if a ≤ k then E k else 0 := by
    intro a ha
    rw [← sum_filter]
    have hi : ∑ b ∈ range l, E (a + b) = ∑ k ∈ (range l).image (a + ·), E k := by
      rw [sum_image]
      intro x _ y _ h
      simpa using h
    rw [hi]
    apply sum_le_sum_of_subset_of_nonneg
    · intro k hk
      simp only [mem_image, mem_range] at hk
      obtain ⟨b, hb, rfl⟩ := hk
      have := mem_range.1 ha
      simp only [mem_filter, mem_range]
      omega
    · intro k _ _
      exact hE k
  calc ∑ a ∈ range l, ∑ b ∈ range l, E (a + b)
      ≤ ∑ a ∈ range l, ∑ k ∈ range (2 * l), if a ≤ k then E k else 0 := sum_le_sum h1
    _ = ∑ k ∈ range (2 * l), ∑ a ∈ range l, if a ≤ k then E k else 0 := sum_comm
    _ ≤ ∑ k ∈ range (2 * l), ((k : ℝ) + 1) * E k := by
      refine sum_le_sum fun k _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (hE k)
      have hc : ((range l).filter (fun a => a ≤ k)).card ≤ k + 1 := by
        calc ((range l).filter (fun a => a ≤ k)).card ≤ (range (k + 1)).card :=
              card_le_card (fun a ha => by
                simp only [mem_filter, mem_range] at ha ⊢
                omega)
          _ = k + 1 := card_range _
      exact_mod_cast hc

/-- `Σ_{j<N, x ≤ A 2^j} x/2^j ≤ 2 min(x, A)` for `x ≥ 0`, `A > 0`. -/
lemma w15bExc_geo (N : ℕ) : ∀ x A : ℝ, 0 ≤ x → 0 < A →
    ∑ j ∈ range N, (if x ≤ A * 2 ^ j then x / 2 ^ j else 0) ≤ 2 * min x A := by
  induction N with
  | zero =>
    intro x A hx hA
    simp only [range_zero, sum_empty]
    have := le_min hx hA.le
    linarith
  | succ N ih =>
    intro x A hx hA
    rw [sum_range_succ']
    have hs : ∑ j ∈ range N, (if x ≤ A * 2 ^ (j + 1) then x / 2 ^ (j + 1) else 0) =
        ∑ j ∈ range N, (if x / 2 ≤ A * 2 ^ j then x / 2 / 2 ^ j else 0) := by
      refine sum_congr rfl fun j _ => ?_
      have e1 : (x ≤ A * 2 ^ (j + 1)) ↔ (x / 2 ≤ A * 2 ^ j) := by
        rw [pow_succ, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
        constructor <;> intro h <;> linarith
      have e2 : x / 2 ^ (j + 1) = x / 2 / 2 ^ j := by
        rw [pow_succ]
        ring
      by_cases hj : x ≤ A * 2 ^ (j + 1)
      · rw [if_pos hj, if_pos (e1.1 hj), e2]
      · rw [if_neg hj, if_neg (fun h => hj (e1.2 h))]
    rw [hs]
    have h1 := ih (x / 2) A (by positivity) hA
    simp only [pow_zero, mul_one, div_one]
    by_cases hxA : x ≤ A
    · rw [if_pos hxA, min_eq_left hxA]
      have : min (x / 2) A ≤ x / 2 := min_le_left _ _
      linarith
    · rw [if_neg hxA, min_eq_right (le_of_lt (not_le.1 hxA))]
      have : min (x / 2) A ≤ A := min_le_right _ _
      linarith

/-- The dyadic sum: `Σ_{j<N} 2^{-j} Σ_{k < 2M2^j} (k+1) E_k ≤ 4M Σ_{k < 2M2^N} E_k`. -/
lemma w15bExc_dyad (E : ℕ → ℝ) (hE : ∀ k, 0 ≤ E k) (M N : ℕ) (hM : 1 ≤ M) :
    ∑ j ∈ range N, (∑ k ∈ range (2 * M * 2 ^ j), ((k : ℝ) + 1) * E k) / 2 ^ j ≤
      4 * M * ∑ k ∈ range (2 * M * 2 ^ N), E k := by
  have hMpos : (0 : ℝ) < 2 * M := by
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  -- extend every inner range to `range (2M2^N)`
  have hext : ∀ j ∈ range N, (∑ k ∈ range (2 * M * 2 ^ j), ((k : ℝ) + 1) * E k) / 2 ^ j =
      ∑ k ∈ range (2 * M * 2 ^ N),
        E k * (if k < 2 * M * 2 ^ j then ((k : ℝ) + 1) / 2 ^ j else 0) := by
    intro j hj
    have hjN : j < N := mem_range.1 hj
    have hsub : (range (2 * M * 2 ^ N)).filter (fun k => k < 2 * M * 2 ^ j) =
        range (2 * M * 2 ^ j) := by
      ext k
      simp only [mem_filter, mem_range]
      have : 2 * M * 2 ^ j ≤ 2 * M * 2 ^ N :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hjN.le)
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨lt_of_lt_of_le h this, h⟩
    rw [sum_div]
    simp only [mul_ite, mul_zero]
    rw [← sum_filter, hsub]
    refine sum_congr rfl fun k _ => ?_
    ring
  rw [sum_congr rfl hext, sum_comm, mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [← mul_sum, mul_comm (4 * (M : ℝ))]
  apply mul_le_mul_of_nonneg_left _ (hE k)
  have hc : ∀ j, (k < 2 * M * 2 ^ j) ↔ ((k : ℝ) + 1 ≤ (2 * M : ℝ) * 2 ^ j) := by
    intro j
    rw [Nat.lt_iff_add_one_le]
    constructor
    · intro h
      exact_mod_cast h
    · intro h
      exact_mod_cast h
  have hrw : ∑ j ∈ range N, (if k < 2 * M * 2 ^ j then ((k : ℝ) + 1) / 2 ^ j else 0) =
      ∑ j ∈ range N, (if (k : ℝ) + 1 ≤ (2 * M : ℝ) * 2 ^ j then ((k : ℝ) + 1) / 2 ^ j else 0) := by
    refine sum_congr rfl fun j _ => ?_
    by_cases h : k < 2 * M * 2 ^ j
    · rw [if_pos h, if_pos ((hc j).1 h)]
    · rw [if_neg h, if_neg (fun h' => h ((hc j).2 h'))]
  rw [hrw]
  have hg := w15bExc_geo N ((k : ℝ) + 1) (2 * M) (by positivity) hMpos
  have hm : min ((k : ℝ) + 1) (2 * M) ≤ 2 * M := min_le_right _ _
  linarith

/-! ### The node -/

set_option linter.unusedVariables false in
/-- **(32a), excursions** (walks.md lines 370–376): for every `M ≥ 1`, with `C = 4M`,
`Σ_x f(x)² Σ_{j<N} h_{M2^j}(x)²/2^j ≤ C · excMax G d f (2M·2^N)`. (`hd` is not needed.) -/
theorem exc32_proof {d : ℕ} (hd : 2 ≤ d) : Exc32Stmt d := by
  intro M hM
  refine ⟨4 * M, ?_⟩
  intro V _ _ G _ hdeg f N
  set E : ℕ → ℝ := fun k => ∑ e ∈ chainLists G (k + 1), excW G d e * maxSq f e with hEdef
  have hE : ∀ k, 0 ≤ E k := fun k => sum_nonneg fun e _ =>
    mul_nonneg (w15bExc_excW_nonneg G d hdeg e) (w15bExc_maxSq_nonneg f e)
  have hstep : ∀ j : ℕ, ∑ x, (1 + cycD G d x) * f x ^ 2 * hitP G d (M * 2 ^ j) x ^ 2 ≤
      ∑ k ∈ range (2 * M * 2 ^ j), ((k : ℝ) + 1) * E k := by
    intro j
    calc ∑ x, (1 + cycD G d x) * f x ^ 2 * hitP G d (M * 2 ^ j) x ^ 2
        ≤ ∑ a ∈ range (M * 2 ^ j), ∑ b ∈ range (M * 2 ^ j), E (a + b) :=
          w15bExc_pair G d hdeg f (M * 2 ^ j)
      _ ≤ ∑ k ∈ range (2 * (M * 2 ^ j)), ((k : ℝ) + 1) * E k := w15bExc_diag E hE _
      _ = ∑ k ∈ range (2 * M * 2 ^ j), ((k : ℝ) + 1) * E k := by rw [mul_assoc]
  calc ∑ x, f x ^ 2 * ∑ j ∈ range N, hitP G d (M * 2 ^ j) x ^ 2 / (2 : ℝ) ^ j
      ≤ ∑ x, (1 + cycD G d x) * f x ^ 2 * ∑ j ∈ range N, hitP G d (M * 2 ^ j) x ^ 2 / (2 : ℝ) ^ j := by
        refine sum_le_sum fun x _ => ?_
        have h0 : 0 ≤ f x ^ 2 * ∑ j ∈ range N, hitP G d (M * 2 ^ j) x ^ 2 / (2 : ℝ) ^ j := by
          positivity
        have h1 := cycD_nonneg (G := G) d x
        nlinarith
    _ = ∑ j ∈ range N, (∑ x, (1 + cycD G d x) * f x ^ 2 * hitP G d (M * 2 ^ j) x ^ 2) /
          (2 : ℝ) ^ j := by
        simp only [mul_sum, sum_div]
        rw [sum_comm]
        refine sum_congr rfl fun j _ => sum_congr rfl fun x _ => ?_
        ring
    _ ≤ ∑ j ∈ range N, (∑ k ∈ range (2 * M * 2 ^ j), ((k : ℝ) + 1) * E k) / (2 : ℝ) ^ j :=
        sum_le_sum fun j _ => div_le_div_of_nonneg_right (hstep j) (by positivity)
    _ ≤ 4 * M * ∑ k ∈ range (2 * M * 2 ^ N), E k := w15bExc_dyad E hE M N hM
    _ = 4 * M * excMax G d f (2 * M * 2 ^ N) := rfl

/-- The template `exc32_node` of `WalksT2Sub.lean` (same name, same type). -/
theorem exc32_node {d : ℕ} (hd : 2 ≤ d) : Exc32Stmt d := exc32_proof hd

end W15b
end Walks
end CritFPTAS
