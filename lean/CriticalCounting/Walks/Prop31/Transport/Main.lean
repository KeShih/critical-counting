import CriticalCounting.Walks.Prop31.Transport.Back
import CriticalCounting.Walks.Prop31.Transport.Forward
import CriticalCounting.Walks.Prop31.Transport.Weighted
import CriticalCounting.Walks.Prop31.Transport.Prime

/-!
# Transport/Main: Lemma 7.1 of the walks paper ("A squared norm estimate on trees")

Lane L4 of the Prop 3.1 campaign (paper `critical-counting-walks.tex`, §7, `lem:transport`):

> Use `d` uniform slots per node in a finite tree of depth at most `H`. … All diagonal multipliers
> use one basis. Freeze at a stop by taking `K_i = 1` and `A_i = B = D = 0` thereafter. At each row
> let `K_i` be nonnegative diagonal operators and `B` a nonnegative diagonal multiplier satisfying
> (eq:row) … Suppose the errors `A_i` in the row obey, for a seminorm `D` varying with the row,
> (eq:pert), and (eq:car) from every subtree root for every fixed `u`. … Take `γ` sufficiently small
> by an inverse polynomial.
>
> **Lemma 7.1.** Let `Z = E_i(K_i + A_i)Z_i` at each nonterminal row, with terminal vector `Z_σ`.
> Then `‖Z_0‖² + E ∑_{j<σ} S_j' ≤ C' E‖Z_σ‖²` (eq:back). In particular forward products of the
> adjoints have terminal mean square at most `C'‖u‖²` on input `u`. For `1 ≤ r ≤ 2`, `a > 0`, …
> `E ∑_{j<σ} m_j^{r−2} D_j(Z_j)² ⪯ γ² (l_0^{r−2}‖Z_0‖² + E ∑_{j<σ} m_j^{r−2} S_j')` (eq:weighted).

## Clause map

| paper | Lean |
| --- | --- |
| finite tree, `d` slots, depth `≤ H`, stop `σ` | words `Word d = List (Fin d)`, root `v`, fuel `n`, `stop : Word d → Bool` (stopping native; "freezing" equivalent) |
| `E` along a path, `E‖Z_σ‖²` | `tE stop g v n` (terminal node), `E ∑_{j<σ} f_j` = `tS stop f v n` |
| Hilbert space, one basis, diagonal `K_i, B ≥ 0` | weighted `ℓ²` on `ι → ℂ` (`ip`, `nsq`, `nrm`, weights `w ≥ 0`), diagonal `dg k` (covers `ℋ_s`) |
| `A_i`, `A_i^*` | `Row.A i`, adjoint data `Row.As i` with `⟪A u, z⟫ = ⟪u, As z⟫` (`RowHyp.adj`) |
| (eq:row), (eq:pert) at each row | `RowHyp w C c γ (R y)` at every nonstopped `y = v ++ x`, `|x| < n` (`RHyp.row`) |
| (eq:car) from every subtree root | `RHyp.car`: `tS stop (D(·)(u)²) (v ++ x) (n − |x|) ≤ γ²‖u‖²`, `|x| ≤ n` |
| `Z = E_i(K_i + A_i)Z_i` | `THyp.recur` |
| `e²`, `S'` | `eSq`, `Sp` (node versions `eSqN`, `SpN`) |
| `γ ≤` inverse polynomial | `(K+1)² γ² · 3·10⁷ C⁷ ≤ c³` with `n ≤ 2^K` |
| `C'` polynomial in `C, c⁻¹` | `32 C / c` |
| `l_j`, `m_j` | `lW`, `mW` |
| `⪯ γ²` in (eq:weighted) | `betaW d C c γ K = (8 + 128A₂ + 16d)·2A₂(K+1)²γ² + 4dγ²`, `A₂ = 3·176C³/c + 1296C²/c` |

Assumptions `C ≥ 1`, `0 < c ≤ 1` are harmless normalisations (enlarge `C`, shrink `c`).

## Results
* `lemma71` (this file): (eq:back), the forward corollary and (eq:weighted) together.
* Separately: `back`, `forward`, `weighted`, `variation` and `J_bound` ((eq:variation)),
  `dyadic_J` ((eq:dyadic)), `local_square` ((eq:square)), `local_lower`, `local_abs`,
  `local_weak` ((eq:weak)), `local_prime1`, `local_prime2` ((eq:prime)).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace CriticalCounting.Walks.Prop31.Transport

variable {ι : Type*} [Fintype ι] {d : ℕ} [NeZero d]
variable {w : ι → ℝ} {C c γ : ℝ} {stop : Word d → Bool} {R : Word d → Row d ι}
  {Z : Word d → ι → ℂ} {v : Word d} {n : ℕ}

/-- **Lemma 7.1** (transport on trees): (eq:back), the forward corollary, and (eq:weighted). -/
theorem lemma71 (h : THyp w C c γ stop R Z v n) (hC : 1 ≤ C) (hc : 0 < c) (hc1 : c ≤ 1)
    (hγ0 : 0 ≤ γ) {K : ℕ} (hK : n ≤ 2 ^ K)
    (hsmall : ((K : ℝ) + 1) ^ 2 * γ ^ 2 * (3 * 10 ^ 7 * C ^ 7) ≤ c ^ 3) :
    (nsq w (Z v) + tS stop (SpN w R Z) v n ≤ 32 * C / c * tE stop (fun y => nsq w (Z y)) v n) ∧
    (∀ X : Word d → ι → ℂ, (∀ x : Word d, x.length < n → stop (v ++ x) = false → ∀ i,
        X (v ++ x ++ [i]) = (R (v ++ x)).opS i (X (v ++ x))) →
      tE stop (fun y => nsq w (X y)) v n ≤ 32 * C / c * nsq w (X v)) ∧
    (∀ r a : ℝ, 1 ≤ r → r ≤ 2 → 0 < a →
      tS stop (fun y => mW w Z a y ^ (r - 2) * (R y).D (Z y) ^ 2) v n ≤
        betaW d C c γ K * (lW w Z a v ^ (r - 2) * nsq w (Z v) +
          tS stop (fun y => mW w Z a y ^ (r - 2) * SpN w R Z y) v n)) :=
  ⟨back h hC hc hc1 hγ0 hK hsmall,
    fun _ hX => forward h.toRHyp hC hc hc1 hγ0 hK hsmall hX,
    fun _ _ hr1 hr2 ha => weighted h hC hc hc1 hγ0 hK hsmall ha hr1 hr2⟩

/-! ### Sanity: the hypotheses are consistent -/

/-- The trivial row `K_i = 1`, `A_i = A_i^* = 0`, `B = 0`, `D = 0` (a frozen row). -/
def trivRow (d : ℕ) (ι : Type*) : Row d ι := ⟨fun _ _ => 1, fun _ => 0, fun _ => 0, fun _ => 0, 0⟩

/-- Trivial rows and a constant process satisfy `THyp` (any stop predicate, root, depth). -/
lemma THyp_trivial (hw : ∀ x, 0 ≤ w x) (hC : 0 ≤ C) (z0 : ι → ℂ) :
    THyp w C c γ stop (fun _ => trivRow d ι) (fun _ => z0) v n where
  w_nonneg := hw
  row x _ _ :=
    { K_nonneg := fun _ _ => zero_le_one
      B_nonneg := fun _ => le_rfl
      row1 := fun x => by
        have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
        simp [Row.K2, trivRow, hd]
      row2 := fun i x => by
        have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
        simp [Row.Kbar, trivRow, hd]
      adj := fun i u z => by simp [trivRow, ip]
      pert1 := fun i u => by simp [trivRow, nrm, nsq, dg]
      pert2 := fun z u => by simp [trivRow, Row.Abar, vavg, ip, nrm, nsq, dg] }
  car x _ u := by
    have : tS stop (fun y => ((fun _ => trivRow d ι) y).D u ^ 2) (v ++ x) (n - x.length) = 0 := by
      have := tS_mul_left stop 0 (fun _ => (0 : ℝ)) (v ++ x) (n - x.length)
      simpa [trivRow] using this
    rw [this]; exact mul_nonneg (sq_nonneg _) (nsq_nonneg hw u)
  recur x _ _ := by
    show z0 = vavg fun i => (trivRow d ι).op i z0
    have : (fun i : Fin d => (trivRow d ι).op i z0) = fun _ => z0 := by
      funext i; ext y; simp [Row.op, trivRow, dg]
    rw [this, vavg_const (d := d)]

end CriticalCounting.Walks.Prop31.Transport
