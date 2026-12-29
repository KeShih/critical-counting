import CriticalCounting.Walks.Ising.RatioCycles
import CriticalCounting.Walks.Ising.RatioInduction
import CriticalCounting.Ising.Algorithm

/-!
# Walks/Ising/RatioLemma: Lemma 2.1 on the port network

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §2
(`paper/critical-counting-walks.tex`, lines ~118–133):

> **Lemma 2.1.** At `x` choose an arrival `c₀` and depart along the other edge `b₀`. The
> insertion ratio is `1 + Q_{c₀b₀} [F_{b₀}({x})]_{c₀}` (2.5).
>
> *Proof.* In the spin expansion precisely the even subgraphs survive. Here these are disjoint
> simple cycles. Write `Z_D` for their total weight in an induced subgraph `D`, including the
> empty family. Solving (2.4) introduces the positive divisor `1 + Q_cb [F_b(S+v)]_c`. We claim it
> is `Z_D/Z_{D−v}` for `D = H − S`. ... Induct on `|D|`. ... The same argument starts at the
> degree-two vertex `x` with no frozen vertices.

together with the sentence before (line ~90): "Removing `e` leaves `x` a leaf whose spin
integrates out, so the ratio equals `Z_H/Z_{H−x}`" (the insertion form is `RatioInsert.lean`).

Here `X = H.expand Δ pf ps`, `N = portNet H pf ps`, and `Z_D = X.ZEven D` (the even-subgraph sum
of `X[D]`, equal to the normalized Ising partition function of `X[D]` by `Z_induce`).

## Main results

* `ZEven_pos`: `Z_D > 0` for every `D` (for `|t_e| ≤ 1/d`, `d ≥ 2`).
* `portNet_divisorId`: the cycle identity in numerator form at every frozen configuration.
* `portNet_F_eq_sum_paths`: the path expansion `[F_a(S)]_e = ∑_π wt(π) Z_{D−V(π)} / Z_D`.
* `portNet_divisor_eq`: `1 + ∑_{c≠a} Q_cb [F_b(S+v)]_c = Z_D / Z_{D−v}` (`D = Sᶜ`, `v = head a`,
  `tail a ∈ S`, `Q_ab ≠ 0`); `portNet_divisor_pos`.
* **`portNet_ratio_eq` (Lemma 2.1)**: for a port `x` of degree at most two, `c₀` into `x` and
  `b₀` out of `x` along the other edge, `ratio x c₀ b₀ = Z_V / Z_{V−x}`;
  `portNet_ratio_eq_Z`: the same with `Z_V = Z_I(H)` and `Z_{V−x} = Z_I(X − x)`.

## Hypotheses beyond the paper

* `3 ≤ Δ` (the paper's `Δ ≥ 3`), `endPort` injective (distinct ports for distinct edge-ends),
  `|t_e| ≤ 1/(Δ−1)` (the paper's input condition); these give positivity of every `Z_D`.
* Lemma 2.1 is stated for a port `x` of degree at most two in `X` (the paper: "the degree-two
  vertex `x`"); `c₀` and `b₀` must use distinct edges (`b₀` "along the other edge").
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Ising

open CriticalCounting.Ising CriticalCounting.Ising.Proposal WeightedMultigraph
open CriticalCounting.Ising.WalkNorm

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {Δ : ℕ}
variable (H : WeightedMultigraph V E) (pf ps : E → Fin Δ)

local notation "X" => H.expand Δ pf ps

lemma portNet_supp (hΔ : 2 ≤ Δ) (a b : XDart V E Δ) (h : (portNet H pf ps).Q a b ≠ 0) :
    (portNet H pf ps).tail b = (portNet H pf ps).head a :=
  ((portNet_Q_ne_zero_iff H pf ps hΔ a b).1 h).1

/-- **Positivity of the residual partition functions.** -/
theorem ZEven_pos (hΔ : 3 ≤ Δ) (ht : ∀ e, |H.t e| ≤ 1 / dR Δ) (U : Finset (V × Fin Δ)) :
    0 < (X).ZEven U := by
  rw [← ZPoly_one]
  refine (X).ZPoly_one_pos (fun e => ?_) U
  have hd2 : (2 : ℝ) ≤ dR Δ := by
    unfold dR; exact_mod_cast (show 2 ≤ Δ - 1 by omega)
  have hd : 1 / dR Δ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hd2
  rcases e with p | e
  · change -1 < (1 : ℝ) ∧ (1 : ℝ) ≤ 1
    norm_num
  · change -1 < H.t e ∧ H.t e ≤ 1
    have := abs_le.1 ((ht e).trans hd)
    constructor <;> linarith [this.1, this.2]

/-- **The cycle identity at every frozen configuration** (numerator form of the divisor claim).
-/
theorem portNet_divisorId (hΔ : 2 ≤ Δ) (hinj : Function.Injective (H.endPort pf ps)) :
    (portNet H pf ps).DivisorId (X).ZEven := by
  intro U a b ha hta hq
  have hb : dartTail X b = dartHead X a := portNet_supp H pf ps hΔ a b hq
  rw [sum_erase]
  · exact cycle_identity H pf ps hΔ hinj ha hb (two_edges_of_arrival H pf ps hΔ hinj hta hq)
  · have hab : a ≠ b := by
      rintro rfl
      exact dartTail_ne_dartHead H pf ps hinj a hb
    rw [TurnNet.num_eq_zero_of _ _ (portNet_supp H pf ps hΔ) _ _ _ hab
      (fun h => hta (mem_of_mem_erase h)), mul_zero]

variable (hΔ : 3 ≤ Δ) (hinj : Function.Injective (H.endPort pf ps))
  (ht : ∀ e, |H.t e| ≤ 1 / dR Δ)

include hΔ hinj ht

/-- **Path expansion of the first-hit vector** on the port network: for `tail a ∈ S`,
`[F_a(S)]_e = ∑_π wt(π) Z_{D−V(π)} / Z_D` with `D = Sᶜ`, the sum over the simple dart paths
`π` from `a` to `e` with all heads but the last in `D`. -/
theorem portNet_F_eq_sum_paths (S : Finset (V × Fin Δ)) (a : XDart V E Δ)
    (ha : dartTail X a ∈ S ∨ dartHead X a ∈ S) (e : XDart V E Δ) :
    (portNet H pf ps).F S a e =
      (∑ π ∈ (portNet H pf ps).paths Sᶜ a e,
        (portNet H pf ps).pathWt π * (X).ZEven (Sᶜ \ (portNet H pf ps).heads π)) / (X).ZEven Sᶜ :=
  TurnNet.F_eq_sum_paths _ _ (portNet_supp H pf ps (by omega))
    (fun U => (ZEven_pos H pf ps hΔ ht U).ne') (portNet_divisorId H pf ps (by omega) hinj) S a ha e

/-- **The divisor claim of Lemma 2.1.** For `v = head a ∉ S`, `tail a ∈ S` and an allowed turn
`a → b`: `1 + ∑_{c ≠ a} Q_cb [F_b(S+v)]_c = Z_D / Z_{D−v}` with `D = Sᶜ`. -/
theorem portNet_divisor_eq {S : Finset (V × Fin Δ)} {a b : XDart V E Δ}
    (hv : dartHead X a ∉ S) (hta : dartTail X a ∈ S) (hq : (portNet H pf ps).Q a b ≠ 0) :
    1 + ∑ c ∈ univ.erase a, (portNet H pf ps).Q c b * (portNet H pf ps).F (insert (dartHead X a) S) b c =
      (X).ZEven Sᶜ / (X).ZEven (Sᶜ.erase (dartHead X a)) :=
  TurnNet.divisor_eq _ _ (portNet_supp H pf ps (by omega))
    (fun U => (ZEven_pos H pf ps hΔ ht U).ne') (portNet_divisorId H pf ps (by omega) hinj) hv hta hq

/-- The divisor is positive. -/
theorem portNet_divisor_pos {S : Finset (V × Fin Δ)} {a b : XDart V E Δ}
    (hv : dartHead X a ∉ S) (hta : dartTail X a ∈ S) (hq : (portNet H pf ps).Q a b ≠ 0) :
    0 < 1 + ∑ c ∈ univ.erase a, (portNet H pf ps).Q c b * (portNet H pf ps).F (insert (dartHead X a) S) b c := by
  rw [portNet_divisor_eq H pf ps hΔ hinj ht hv hta hq]
  exact div_pos (ZEven_pos H pf ps hΔ ht _) (ZEven_pos H pf ps hΔ ht _)

/-- **Lemma 2.1.** For a port `x` of the expansion of degree at most two, an arrival `c₀` at `x`
and the departure `b₀` from `x` along the other edge, the insertion ratio (2.5) is
`1 + Q_{c₀b₀} [F_{b₀}({x})]_{c₀} = Z_V / Z_{V−x}`. -/
theorem portNet_ratio_eq {x : V × Fin Δ} (hx : (X).degree x ≤ 2) {c₀ b₀ : XDart V E Δ}
    (hc₀ : dartHead X c₀ = x) (hb₀ : dartTail X b₀ = x) (hne : b₀.1 ≠ c₀.1) :
    (portNet H pf ps).ratio x c₀ b₀ = (X).ZEven univ / (X).ZEven (univ.erase x) := by
  have hΔ2 : 2 ≤ Δ := by omega
  refine TurnNet.ratio_eq_of_cycle _ _ (portNet_supp H pf ps hΔ2)
    (fun U => (ZEven_pos H pf ps hΔ ht U).ne') (portNet_divisorId H pf ps hΔ2 hinj) x c₀ b₀ hb₀ ?_
  have hcyc := cycle_identity H pf ps hΔ2 hinj (mem_univ x) hb₀
    (fun f g hf hg _ _ hfg => two_edges_of_degree_le_two H pf ps hinj hx hb₀ f g hf hg hfg)
  rw [sum_eq_single c₀] at hcyc
  · exact hcyc
  · -- every other arrival `c` at `x` has `Q_{c b₀} = 0`
    intro c _ hcc₀
    by_cases hq : (portNet H pf ps).Q c b₀ = 0
    · rw [hq, zero_mul]
    exfalso
    obtain ⟨h1, h2⟩ := (portNet_Q_ne_zero_iff H pf ps hΔ2 c b₀).1 hq
    have hcx : dartHead X c = x := h1.symm.trans hb₀
    have hd1 : b₀ ≠ rev c₀ := fun h => hne (by rw [h]; rfl)
    have hd2 : b₀ ≠ rev c := h2
    have hd3 : rev c₀ ≠ rev c := fun h => hcc₀ (rev_inj' h).symm
    have hcard := card_le_degree H pf ps hinj x {b₀, rev c₀, rev c} (by
      intro y hy
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact hb₀
      · rw [dartTail_rev']; exact hc₀
      · rw [dartTail_rev']; exact hcx)
    have h3 : ({b₀, rev c₀, rev c} : Finset (XDart V E Δ)).card = 3 := by
      rw [card_insert_of_notMem, card_pair hd3]
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨hd1, hd2⟩
    omega
  · intro h; exact absurd (mem_univ c₀) h

/-- **Lemma 2.1, partition-function form.** The ratio is `Z_I(H) / Z_I(X − x)`. -/
theorem portNet_ratio_eq_Z {x : V × Fin Δ} (hx : (X).degree x ≤ 2) {c₀ b₀ : XDart V E Δ}
    (hc₀ : dartHead X c₀ = x) (hb₀ : dartTail X b₀ = x) (hne : b₀.1 ≠ c₀.1) :
    (portNet H pf ps).ratio x c₀ b₀ = H.Z / ((X).induce (univ.erase x)).Z := by
  rw [portNet_ratio_eq H pf ps hΔ hinj ht hx hc₀ hb₀ hne, Z_induce, ← Z_eq_ZEven_univ, Z_expand]

end CriticalCounting.Walks.Ising
