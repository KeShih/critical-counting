import CriticalCounting.Walks.Prop31.Away.Bridge

/-!
# Away/Third: the third term of (eq:remaining) (B4.3.4 + B4.3.6)

Lane L14 (paper §9.3, blueprint B4.3.4, B4.3.6, review R-B4b). Paper (§9.3): "We supply `I_s` in
(eq:rbound) and bound the last term of (eq:remaining)."

**`third_term_le`**: for the row functional of B4.3.3 (for `s ≥ 1`; the `s = 0` term `I⁰ = ‖Z_0‖²`
is kept apart, it is L13's (eq:M) quantity)
`J = I⁰ + c ((K(y,D) + K(y,A_χ)) ‖Z_s‖² + Ret + 2 Σ_{z ∈ T} K(y,z) ‖W̃_s J̃_z u‖²)`,
`Σ_p P(p) contSum(J) ≤ Σ_p P(p) contSum(I⁰) + c (B_perm + B_fresh + B_ret + 2 B_vary)` with the
explicit bounds of `perm_term_le`, `fresh_term_le`, `return_terms_le_S` and `vary_term_le`; the
cross-lane inputs are the joins `hJ`, `hJz` (I7(a)) and `hJW` (I7(b)), the pivot masses
`hpivS`, `hpivA` (O4 (iii)/(iv)) and `hsb` (definition of `s̄`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalCounting.Walks.Prop31.Away

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Scale
  CriticalCounting.HardCore.Walk CriticalCounting.HardCore.Geometry CriticalCounting.Walks.Prop31.Geom

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d)

variable {m : ℕ} {ℓ : Fin m → ℕ} {ρw : ∀ j, Word d (ℓ j) → ℝ} {Tt : ∀ j, Word d (ℓ j) → Finset ℕ}
  {cst : ∀ j, Word d (ℓ j) → ℕ → HState V d} {N : ℕ} {Sst : Finset V} {Pr : Type*}
  {Pre : Finset Pr} {Pw : Pr → ℝ}

lemma contSum_add (X Y : ∀ j, Word d (ℓ j) → ℕ → ∀ s, Word d s → ℝ) :
    contSum P ρw Tt cst N (fun j χ t s γ => X j χ t s γ + Y j χ t s γ) =
      contSum P ρw Tt cst N X + contSum P ρw Tt cst N Y := by
  unfold contSum
  simp only [mul_add, sum_add_distrib]

omit [Fintype V] [DecidableEq V] in
lemma sum_lin5 {Pr : Type*} (Pre : Finset Pr) (Pw X a b r e : Pr → ℝ) (c : ℝ) :
    ∑ p ∈ Pre, Pw p * (X p + c * (a p + b p + r p + 2 * e p)) =
      ∑ p ∈ Pre, Pw p * X p + c * (∑ p ∈ Pre, Pw p * a p + ∑ p ∈ Pre, Pw p * b p +
        ∑ p ∈ Pre, Pw p * r p + 2 * ∑ p ∈ Pre, Pw p * e p) := by
  simp only [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun p _ => by ring

set_option maxHeartbeats 1000000 in
/-- **The third term of (eq:remaining).** -/
theorem third_term_le (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (hinj : PortInj P)
    (hρ : ∀ j χ, 0 ≤ ρw j χ) (hPw : ∀ p ∈ Pre, 0 ≤ Pw p) (qf : ∀ j, Word d (ℓ j) → ℕ → V)
    (hroot : ∀ j χ t, t ∈ Tt j χ → (cst j χ t).S ⊆ Sst ∧ (cst j χ t).x ∈ (cst j χ t).S ∧
      P.nbr (cst j χ t).x (cst j χ t).inc = some (qf j χ t) ∧ qf j χ t ∉ (cst j χ t).S)
    (x : V) {M ε₀ nu S c : ℝ} (hM : 0 ≤ M) (hε : 0 ≤ ε₀) (hnu : 0 ≤ nu) (hS : 0 ≤ S) (hc : 0 ≤ c)
    (hpivS : ∀ y, ∑ j, ∑ χ : Word d (ℓ j), ρw j χ * ∑ t ∈ Tt j χ,
      green (Geom.onSet G Sst) d (cst j χ t).x y ≤ S)
    (hpivA : ∀ j χ y, ∑ t ∈ Tt j χ, green (Geom.onSet G Sst) d (cst j χ t).x y ≤ S)
    (Aχ : ∀ j, Word d (ℓ j) → V → ℝ) (hA : ∀ j χ z, 0 ≤ Aχ j χ z) (sb : V → ℝ)
    (hsb : ∀ z, ∑ j, ∑ χ : Word d (ℓ j), ρw j χ * Aχ j χ z ≤ sb z)
    (R₀ : ℕ) (D T : Finset V) (nuJ : V → ℝ) (hnuJ : ∀ z, 0 ≤ nuJ z)
    {W : ℕ} (hW : 1 ≤ W) {L c₀ Eb : ℝ}
    (hL : 2 + Real.log ((Fintype.card V : ℝ) + 2) ≤ L) (hc₀ : 0 ≤ c₀)
    (I0 NZ Ret : Pr → ∀ j, Word d (ℓ j) → ℕ → ∀ s, Word d s → ℝ)
    (NJ : Pr → ∀ j, Word d (ℓ j) → ℕ → ∀ s, Word d s → V → ℝ)
    (hJ : ∀ j χ t, t ∈ Tt j χ → ∀ s (γ : Word d s), ∑ p ∈ Pre, Pw p * NZ p j χ t s γ ≤
      M * (green (Geom.onSet G Sst) d x (endV P (cst j χ t) s γ) + ε₀) * nu)
    (hJz : ∀ z ∈ T, ∀ j χ t, t ∈ Tt j χ → ∀ s (γ : Word d s),
      ∑ p ∈ Pre, Pw p * NJ p j χ t s γ z ≤
        M * (green (Geom.onSet G Sst) d x (endV P (cst j χ t) s γ) + ε₀) * nuJ z)
    (hJW : ∀ j χ t, t ∈ Tt j χ → ∀ s (γ : Word d s),
      ∑ p ∈ Pre, Pw p * Ret p j χ t s γ ≤
        M * ∑ ω ∈ Wd (Geom.onSet G Sst) x (endV P (cst j χ t) s γ),
          ((d : ℝ) ^ (ω.length - 1))⁻¹ * Fret (Geom.onSet G Sst) d W (gOf P cst qf j χ t s γ) ω +
        Eb) :
    ∑ p ∈ Pre, Pw p * contSum P ρw Tt cst N (fun j χ t s γ => I0 p j χ t s γ + c *
        ((∑ z ∈ D, Kle (Geom.onSet G Sst) d R₀ (endV P (cst j χ t) s γ) z) * NZ p j χ t s γ +
          (∑ z, Kle (Geom.onSet G Sst) d R₀ (endV P (cst j χ t) s γ) z * Aχ j χ z) *
            NZ p j χ t s γ + Ret p j χ t s γ +
          2 * ∑ z ∈ T, Kle (Geom.onSet G Sst) d R₀ (endV P (cst j χ t) s γ) z * NJ p j χ t s γ z))
    ≤ ∑ p ∈ Pre, Pw p * contSum P ρw Tt cst N (I0 p) + c * (
      M * nu * S * ((R₀ + 1) * (bubbleConst d * ell (Fintype.card V)) *
        ∑ z ∈ D, green (Geom.onSet G Sst) d x z +
        ε₀ * ∑ y, ∑ z ∈ D, Kle (Geom.onSet G Sst) d R₀ y z) +
      M * nu * S * ((R₀ + 1) * (bubbleConst d * ell (Fintype.card V)) *
        ∑ z, green (Geom.onSet G Sst) d x z * sb z +
        ε₀ * ∑ y, ∑ z, Kle (Geom.onSet G Sst) d R₀ y z * sb z) +
      (M * (3 * ((c₀ + 7) * L ^ 4 * W) * S + 12 * (Fintype.card V : ℝ) ^ 2 *
        Real.exp (-(c₀ * L ^ 4)) * ∑ j, ∑ χ : Word d (ℓ j), ρw j χ * (Tt j χ).card) +
        Eb * contSum P ρw Tt cst N (fun _ _ _ _ _ => 1)) +
      2 * (M * S * ∑ z ∈ T, nuJ z * ((R₀ + 1) * (bubbleConst d * ell (Fintype.card V)) *
        green (Geom.onSet G Sst) d x z + ε₀ * ∑ y, Kle (Geom.onSet G Sst) d R₀ y z))) := by
  have hroot' : ∀ j χ t, t ∈ Tt j χ → (cst j χ t).S ⊆ Sst ∧ (cst j χ t).x ∈ (cst j χ t).S ∧
      ∃ q, P.nbr (cst j χ t).x (cst j χ t).inc = some q ∧ q ∉ (cst j χ t).S :=
    fun j χ t ht => let h := hroot j χ t ht; ⟨h.1, h.2.1, qf j χ t, h.2.2.1, h.2.2.2⟩
  have h1 := perm_term_le (N := N) P hd hdeg hinj hρ hPw hroot' x hM hε hnu hpivS R₀ D NZ hJ
  have h2 := fresh_term_le (N := N) P hd hdeg hinj hρ hPw hroot' x hM hε hnu hS Aχ hA sb hpivA
    hsb R₀ NZ hJ
  have h3 := return_terms_le_S (N := N) P hd hdeg hinj hρ hPw qf hroot x hW hL hc₀ hM hpivS Ret hJW
  have h4 := vary_term_le (N := N) P hd hdeg hinj hρ hPw hroot' x hM hε hpivS R₀ T nuJ hnuJ NJ hJz
  -- linearity
  have lin : ∀ (I0' A B R E : ∀ j, Word d (ℓ j) → ℕ → ∀ s, Word d s → ℝ),
      contSum P ρw Tt cst N (fun j χ t s γ => I0' j χ t s γ + c * (A j χ t s γ + B j χ t s γ +
        R j χ t s γ + 2 * E j χ t s γ)) =
      contSum P ρw Tt cst N I0' + c * (contSum P ρw Tt cst N A + contSum P ρw Tt cst N B +
        contSum P ρw Tt cst N R + 2 * contSum P ρw Tt cst N E) := by
    intro I0' A B R E
    have := contSum_add P (ρw := ρw) (Tt := Tt) (cst := cst) (N := N)
    have hm := contSum_mul P (ρw := ρw) (Tt := Tt) (cst := cst) (N := N)
    rw [this, hm, this, this, this, hm]
  simp only [lin]
  rw [sum_lin5]
  gcongr ?_ + c * (?_ + ?_ + ?_ + 2 * ?_)
  all_goals first | exact le_rfl | exact h1 | exact h2 | exact h3 | exact h4

end CriticalCounting.Walks.Prop31.Away
