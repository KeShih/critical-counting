import CriticalCounting.Walks.Ising.RatioPaths

/-!
# Walks/Ising/RatioInduction: the induction of Lemma 2.1 (abstract form)

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §2, proof of
Lemma 2.1 (`paper/critical-counting-walks.tex`, lines ~124–133):

> Solving (2.4) introduces the positive divisor `1 + Q_cb [F_b(S+v)]_c`. We claim it is
> `Z_D / Z_{D−v}` for `D = H − S`. ... Induct on `|D|`. Expand `F_b(S+v)` using (2.3) and the
> solved form of (2.4) until the first hit of `S+v`. ... The reciprocal divisors therefore
> telescope by induction to `Z_{D−V(C)}/Z_{D−v}`. ... Summing according to the cycle at `v`
> proves the claim. The same argument starts at the degree-two vertex `x` with no frozen
> vertices.

The induction is carried out here for an arbitrary turn network `N` and an arbitrary nonvanishing
function `Zf` on vertex sets, assuming the **cycle identity in numerator form** (`DivisorId`):
for `v = head a ∈ D`, `tail a ∉ D` and an allowed turn `a → b`,
`Z_{D−v} + ∑_{c ≠ a} Q_cb · num Zf (D−v) b c = Z_D`,
where `num` is the path numerator of `RatioPaths.lean`.  For the port network this identity is
proved in `RatioCycles.lean` from the cycle deletion identity; the combination is
`RatioLemma.lean`.

## Main results

* `F_mul_eq_num`: `[F_a(S)]_e · Z_{Sᶜ} = num Zf Sᶜ a e` whenever `tail a ∈ S` or `head a ∈ S`;
  with `num_eq_sum_paths` this is the paper's path expansion of `F` (`F_eq_sum_paths`).
* `divisor_eq`: the divisor of the solved form of (2.4) is `Z_D / Z_{D−v}`.
* `ratio_eq_of_cycle`: if the cycle identity holds at the start `x`, the insertion ratio (2.5)
  equals `Z_V / Z_{V−x}`.

## Deviations

* `D = Sᶜ` (complement in the vertex type); `D − v = Sᶜ.erase v`.
* The claim is proved for every arrival `a` with `tail a ∈ S` (as in the paper) or `head a ∈ S`
  (the trivial case of (2.3)).
* The divisor sums over all `c ≠ a` (see `Net.lean`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Ising

namespace TurnNet

variable {V D : Type*} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
variable (N : TurnNet V D ℝ) (Zf : Finset V → ℝ)

/-- The cycle identity in numerator form, at every frozen configuration:
`Z_{D−v} + ∑_{c ≠ a} Q_cb num(D−v) b c = Z_D` for `v = head a ∈ D`, `tail a ∉ D`, `Q_ab ≠ 0`. -/
def DivisorId : Prop :=
  ∀ (U : Finset V) (a b : D), N.head a ∈ U → N.tail a ∉ U → N.Q a b ≠ 0 →
    Zf (U.erase (N.head a)) +
        ∑ c ∈ univ.erase a, N.Q c b * N.num Zf (U.erase (N.head a)) b c = Zf U

lemma F_apply_of_notMem {S : Finset V} {a : D} (h : N.head a ∉ S) (e : D) :
    N.F S a e = N.r a * ∑ b, N.Q a b *
      ((1 + ∑ c ∈ univ.erase a, N.Q c b * N.F (insert (N.head a) S) b c)⁻¹ *
        (if N.head e ∈ S then N.F (insert (N.head a) S) b e else 0)) := by
  rw [F, firstHit_of_notMem _ _ _ h]
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, cont, projS, neg_one_mul,
    sub_neg_eq_add]
  rfl

lemma F_apply_of_mem {S : Finset V} {a : D} (h : N.head a ∈ S) (e : D) :
    N.F S a e = if a = e then N.r a else 0 := by
  rw [F, firstHit_of_mem _ _ _ h]
  simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  by_cases hae : a = e
  · subst hae; simp
  · rw [if_neg (Ne.symm hae), if_neg hae, mul_zero]

/-- **The first-hit vector times `Z_D` is the path numerator.** -/
theorem F_mul_eq_num (hsupp : ∀ a b, N.Q a b ≠ 0 → N.tail b = N.head a)
    (hpos : ∀ U, Zf U ≠ 0) (hdiv : N.DivisorId Zf) (S : Finset V) (a : D)
    (ha : N.tail a ∈ S ∨ N.head a ∈ S) (e : D) :
    N.F S a e * Zf Sᶜ = N.num Zf Sᶜ a e := by
  by_cases hv : N.head a ∈ S
  · rw [F_apply_of_mem N hv, num_of_notMem N Zf (fun h => (mem_compl.1 h) hv)]
    split_ifs <;> simp
  have hta : N.tail a ∈ S := ha.resolve_right hv
  have hvc : N.head a ∈ Sᶜ := mem_compl.2 hv
  have htc : N.tail a ∉ Sᶜ := fun h => (mem_compl.1 h) hta
  rw [F_apply_of_notMem N hv, num_of_mem N Zf hvc]
  -- termwise identity
  have key : ∀ b, N.Q a b *
      ((1 + ∑ c ∈ univ.erase a, N.Q c b * N.F (insert (N.head a) S) b c)⁻¹ *
        (if N.head e ∈ S then N.F (insert (N.head a) S) b e else 0)) * Zf Sᶜ =
      N.Q a b * (if N.head e ∈ S then N.num Zf (Sᶜ.erase (N.head a)) b e else 0) := by
    intro b
    by_cases hq : N.Q a b = 0
    · simp [hq]
    have htb : N.tail b ∈ insert (N.head a) S := by
      rw [hsupp a b hq]; exact mem_insert_self _ _
    have IH := fun e' => F_mul_eq_num hsupp hpos hdiv (insert (N.head a) S) b (Or.inl htb) e'
    rw [compl_insert] at IH
    set s := ∑ c ∈ univ.erase a, N.Q c b * N.F (insert (N.head a) S) b c with hs
    have hsum : s * Zf (Sᶜ.erase (N.head a)) =
        ∑ c ∈ univ.erase a, N.Q c b * N.num Zf (Sᶜ.erase (N.head a)) b c := by
      rw [hs, sum_mul]
      refine sum_congr rfl fun c _ => ?_
      rw [mul_assoc, IH c]
    have hd := hdiv Sᶜ a b hvc htc hq
    rw [← hsum] at hd
    have hprod : (1 + s) * Zf (Sᶜ.erase (N.head a)) = Zf Sᶜ := by rw [← hd]; ring
    have h1s : 1 + s ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hprod
      exact hpos _ hprod.symm
    rw [← hprod]
    split_ifs
    · rw [← IH e]
      field_simp
    · simp
  have hsum : (N.r a * ∑ b, N.Q a b *
      ((1 + ∑ c ∈ univ.erase a, N.Q c b * N.F (insert (N.head a) S) b c)⁻¹ *
        (if N.head e ∈ S then N.F (insert (N.head a) S) b e else 0))) * Zf Sᶜ =
      N.r a * ∑ b, N.Q a b * (if N.head e ∈ S then N.num Zf (Sᶜ.erase (N.head a)) b e else 0) := by
    rw [mul_assoc, sum_mul]
    congr 1
    exact sum_congr rfl fun b _ => key b
  rw [hsum]
  by_cases he : N.head e ∈ S
  · rw [if_neg (fun h => (mem_compl.1 h) he)]
    simp only [if_pos he]
  · rw [if_pos (mem_compl.2 he)]
    simp [if_neg he]
termination_by Sᶜ.card
decreasing_by
  rw [compl_insert]
  exact card_erase_lt_of_mem hvc

/-- **Path expansion of `F` (proof of Lemma 2.1).** For `tail a ∈ S` (or `head a ∈ S`),
`[F_a(S)]_e = ∑_π wt(π) Z_{D−V(π)} / Z_D` over the simple dart paths from `a` to `e` with heads
in `D = Sᶜ` except the last. -/
theorem F_eq_sum_paths (hsupp : ∀ a b, N.Q a b ≠ 0 → N.tail b = N.head a)
    (hpos : ∀ U, Zf U ≠ 0) (hdiv : N.DivisorId Zf) (S : Finset V) (a : D)
    (ha : N.tail a ∈ S ∨ N.head a ∈ S) (e : D) :
    N.F S a e = (∑ π ∈ N.paths Sᶜ a e, N.pathWt π * Zf (Sᶜ \ N.heads π)) / Zf Sᶜ := by
  rw [← num_eq_sum_paths, ← F_mul_eq_num N Zf hsupp hpos hdiv S a ha e, mul_div_cancel_right₀ _
    (hpos _)]

/-- **The divisor is `Z_D / Z_{D−v}`.** For `v = head a ∉ S`, `tail a ∈ S` and an allowed turn
`a → b`, `1 + ∑_{c ≠ a} Q_cb [F_b(S+v)]_c = Z_{Sᶜ} / Z_{Sᶜ − v}`. -/
theorem divisor_eq (hsupp : ∀ a b, N.Q a b ≠ 0 → N.tail b = N.head a)
    (hpos : ∀ U, Zf U ≠ 0) (hdiv : N.DivisorId Zf) {S : Finset V} {a b : D}
    (hv : N.head a ∉ S) (hta : N.tail a ∈ S) (hq : N.Q a b ≠ 0) :
    1 + ∑ c ∈ univ.erase a, N.Q c b * N.F (insert (N.head a) S) b c =
      Zf Sᶜ / Zf (Sᶜ.erase (N.head a)) := by
  have htb : N.tail b ∈ insert (N.head a) S := by
    rw [hsupp a b hq]; exact mem_insert_self _ _
  have IH := fun e' => F_mul_eq_num N Zf hsupp hpos hdiv (insert (N.head a) S) b (Or.inl htb) e'
  rw [compl_insert] at IH
  have hd := hdiv Sᶜ a b (mem_compl.2 hv) (fun h => (mem_compl.1 h) hta) hq
  rw [eq_div_iff (hpos _), ← hd, add_mul, one_mul, sum_mul]
  congr 1
  refine sum_congr rfl fun c _ => ?_
  rw [mul_assoc, IH c]

/-- **The insertion ratio (abstract form of Lemma 2.1).** If the cycle identity holds at the
start `x` (`Z_{V−x} + Q_{c₀b₀} num(V−x) b₀ c₀ = Z_V`), the ratio (2.5) is `Z_V / Z_{V−x}`. -/
theorem ratio_eq_of_cycle (hsupp : ∀ a b, N.Q a b ≠ 0 → N.tail b = N.head a)
    (hpos : ∀ U, Zf U ≠ 0) (hdiv : N.DivisorId Zf) (x : V) (c₀ b₀ : D) (hb₀ : N.tail b₀ = x)
    (hcyc : Zf (univ.erase x) + N.Q c₀ b₀ * N.num Zf (univ.erase x) b₀ c₀ = Zf univ) :
    N.ratio x c₀ b₀ = Zf univ / Zf (univ.erase x) := by
  have h := F_mul_eq_num N Zf hsupp hpos hdiv {x} b₀ (Or.inl (by rw [hb₀]; exact mem_singleton_self x)) c₀
  have hc : ({x} : Finset V)ᶜ = univ.erase x := by
    ext y; simp
  rw [hc] at h
  rw [ratio, eq_div_iff (hpos _), ← hcyc, ← h]
  ring

end TurnNet

end CriticalCounting.Walks.Ising
