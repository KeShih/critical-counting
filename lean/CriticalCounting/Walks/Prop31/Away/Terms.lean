import CriticalCounting.Walks.Prop31.Away.Jextra

/-!
# Away/Terms: the first three terms (B4.3.4)

Lane L14 (paper §9.3 "The first three terms", blueprint B4.3.4 with Rep-5, review R-B4b).
Paper (§9.3):

> For fixed `χ, t, γ` through `y`, apply (eq:join) to sum the squared responses over `p`. All
> earlier fresh and continuation erasures are fixed, and the exponential factor in
> (eq:calibration) is bounded after lifting. This costs `P(G(x,y) + nδ)` times the squared input
> norm. The total mass of continuation visits at `y` is at most `(G s̄)(y) ≤ P`, and at `s = 0` at
> most `s̄(y)`. Hence the initial term and the permanent term cost `⪯ 1` using `b(D) ≤ P` and
> (eq:bubble). The same applies to the varying term. Indeed the list `z ↦ ‖J̃_z u‖²` has
> polynomial accessibility by (eq:J) and the fact that every realized `U` is covered by at most `R`
> lists of accessibility `≤ S`. For the fresh term, at fixed `χ` the visit mass summed over launches
> is at most `G(y, A_χ) ≤ S`. Integrate `K(y, A_χ)` over `χ` and use `(GK s̄)(x) ≤ P`.

## Setting
* Outer prefixes `p ∈ Pre` with weights `Pw p ≥ 0` (`P(p) = µ(p)`); word types `j`, words `χ` with
  weights `ρw j χ ≥ 0`; departures `t ∈ Tt j χ` (the ordinary ones).
* **Rep-5**: the continuation from departure `t` is summed over the live words of a
  `p`-independent directed state `cst j χ t` (alive set `⊆ S_*`, its predecessor deleted): the
  `p`-dependent stops only shrink the set of continuation prefixes, so the sum over the live words
  of `cst` is an upper bound (all terms are nonnegative). `contSum X = Σ_j Σ_χ ρ Σ_t Σ_{s<N} Σ_γ µ X`.
* (eq:join) (**I7(a)**, cross-lane: L9 `join_bound_paper` with L8's Lemma 8.1) enters as the
  hypotheses `hJ`/`hJz`: for every node and fixed input, `Σ_p P(p) ‖W̃_s w‖² ≤ M (G(x, y_s) + ε₀) ‖w‖²`.
* Pivot visits (**O4 (iii), (iv)**: `b(A_χ) ≤ S`, `b(s̄) ≤ S`) enter as `hpivA`, `hpivS`.

## Results
* `contSum_sum` (exchange of `Σ_p` with the node sums), `contSum_le_visit` (continuation visit mass
  `≤ G(a_t, y)`, from `cont_visit`).
* **`perm_term_le`**: `Σ_p P(p) contSum(K(y,D) ‖Z‖²) ≤ M ν S ((R₀+1)K_dℓ Σ_{z∈D} G(x,z) + ε₀ Σ_y K(y,D))`.
* **`fresh_term_le`**: `Σ_p P(p) contSum(K(y,A_χ) ‖Z‖²) ≤ M ν S ((R₀+1)K_dℓ Σ_z G(x,z)s̄(z) + ε₀ Σ_y (Ks̄)(y))`.
* **`vary_term_le`**: `Σ_p P(p) contSum(Σ_{z∈T} K(y,z) ‖W̃J̃_z u‖²) ≤ M S Σ_{z∈T} ((R₀+1)K_dℓ G(x,z) + ε₀ Σ_y K(y,z)) ν_z`.

## Deviations
`ε₀` is the join's error (`(n+2)δ` in B3 S8.29); all bounds explicit (no `⪯`).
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

section ContSum

variable {m : ℕ} {ℓ : Fin m → ℕ}

/-- The continuation-node sum `Σ_j Σ_χ ρ Σ_t Σ_{s<N} Σ_γ µ_{cst}(γ) X`. -/
def contSum (ρw : ∀ j, Word d (ℓ j) → ℝ) (Tt : ∀ j, Word d (ℓ j) → Finset ℕ)
    (cst : ∀ j, Word d (ℓ j) → ℕ → HState V d) (N : ℕ)
    (X : ∀ j, Word d (ℓ j) → ℕ → ∀ s, Word d s → ℝ) : ℝ :=
  ∑ j, ∑ χ : Word d (ℓ j), ρw j χ * ∑ t ∈ Tt j χ, ∑ s ∈ range N, ∑ γ : Word d s,
    Hist.mu P (cst j χ t) s γ * X j χ t s γ

variable {ρw : ∀ j, Word d (ℓ j) → ℝ} {Tt : ∀ j, Word d (ℓ j) → Finset ℕ}
  {cst : ∀ j, Word d (ℓ j) → ℕ → HState V d} {N : ℕ}

lemma contSum_mono (hρ : ∀ j χ, 0 ≤ ρw j χ) {X Y : ∀ j, Word d (ℓ j) → ℕ → ∀ s, Word d s → ℝ}
    (h : ∀ j χ t, t ∈ Tt j χ → ∀ s γ, X j χ t s γ ≤ Y j χ t s γ) :
    contSum P ρw Tt cst N X ≤ contSum P ρw Tt cst N Y :=
  sum_le_sum fun j _ => sum_le_sum fun χ _ => mul_le_mul_of_nonneg_left
    (sum_le_sum fun t ht => sum_le_sum fun s _ => sum_le_sum fun γ _ =>
      mul_le_mul_of_nonneg_left (h j χ t ht s γ) (Hist.mu_nonneg _ _ _ _)) (hρ j χ)

/-- Exchange of the sum over outer prefixes with the node sums. -/
lemma contSum_sum {Pr : Type*} (Pre : Finset Pr) (Pw : Pr → ℝ)
    (X : Pr → ∀ j, Word d (ℓ j) → ℕ → ∀ s, Word d s → ℝ) :
    ∑ p ∈ Pre, Pw p * contSum P ρw Tt cst N (X p) =
      contSum P ρw Tt cst N (fun j χ t s γ => ∑ p ∈ Pre, Pw p * X p j χ t s γ) := by
  unfold contSum
  simp only [mul_sum]
  refine Finset.sum_comm.trans (sum_congr rfl fun j _ => ?_)
  refine Finset.sum_comm.trans (sum_congr rfl fun χ _ => ?_)
  refine Finset.sum_comm.trans (sum_congr rfl fun t _ => ?_)
  refine Finset.sum_comm.trans (sum_congr rfl fun s _ => ?_)
  refine Finset.sum_comm.trans (sum_congr rfl fun γ _ => ?_)
  exact sum_congr rfl fun p _ => by ring

/-- Constants come out. -/
lemma contSum_mul (c : ℝ) (X : ∀ j, Word d (ℓ j) → ℕ → ∀ s, Word d s → ℝ) :
    contSum P ρw Tt cst N (fun j χ t s γ => c * X j χ t s γ) =
      c * contSum P ρw Tt cst N X := by
  unfold contSum
  simp only [mul_sum]
  exact sum_congr rfl fun j _ => sum_congr rfl fun χ _ => sum_congr rfl fun t _ =>
    sum_congr rfl fun s _ => sum_congr rfl fun γ _ => by ring

/-- **Continuation visit masses** (O2-fact): a function of the site of the continuation node
costs at most its `G(a_t, ·)`-average. -/
theorem contSum_le_visit (hinj : PortInj P) {Sst : Finset V} (hρ : ∀ j χ, 0 ≤ ρw j χ)
    (hroot : ∀ j χ t, t ∈ Tt j χ → (cst j χ t).S ⊆ Sst ∧ (cst j χ t).x ∈ (cst j χ t).S ∧
      ∃ q, P.nbr (cst j χ t).x (cst j χ t).inc = some q ∧ q ∉ (cst j χ t).S)
    (f : ∀ j, Word d (ℓ j) → V → ℝ) (hf : ∀ j χ y, 0 ≤ f j χ y) :
    contSum P ρw Tt cst N (fun j χ t s γ => f j χ (endV P (cst j χ t) s γ)) ≤
      ∑ j, ∑ χ : Word d (ℓ j), ρw j χ * ∑ t ∈ Tt j χ,
        ∑ y, green (Geom.onSet G Sst) d (cst j χ t).x y * f j χ y := by
  unfold contSum
  refine sum_le_sum fun j _ => sum_le_sum fun χ _ => mul_le_mul_of_nonneg_left
    (sum_le_sum fun t ht => ?_) (hρ j χ)
  obtain ⟨hRT, hx, q, hq, hqR⟩ := hroot j χ t ht
  set st := cst j χ t
  have e : ∀ s, ∑ γ : Word d s, Hist.mu P st s γ * f j χ (endV P st s γ) =
      ∑ y, f j χ y * ∑ γ : Word d s, (if (P.runF st s γ).map HState.x = some y
        then Hist.mu P st s γ else 0) := fun s => sum_mu_endV P st s (f j χ)
  rw [sum_congr rfl fun s _ => e s, sum_comm]
  refine sum_le_sum fun y _ => ?_
  rw [← mul_sum, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (hf j χ y)
  have := cont_visit P hinj hRT hx hq hqR N y
  exact this

end ContSum

/-! ### The three terms -/

section Three

variable {m : ℕ} {ℓ : Fin m → ℕ} {ρw : ∀ j, Word d (ℓ j) → ℝ} {Tt : ∀ j, Word d (ℓ j) → Finset ℕ}
  {cst : ∀ j, Word d (ℓ j) → ℕ → HState V d} {N : ℕ} {Sst : Finset V} {Pr : Type*}
  {Pre : Finset Pr} {Pw : Pr → ℝ}

omit [Fintype V] [DecidableEq V] in
lemma sum_jχ_comm {α : Type*} (s : Finset α) (g : ∀ j, Word d (ℓ j) → α → ℝ) :
    ∑ j, ∑ χ : Word d (ℓ j), ∑ y ∈ s, g j χ y = ∑ y ∈ s, ∑ j, ∑ χ : Word d (ℓ j), g j χ y := by
  calc ∑ j, ∑ χ : Word d (ℓ j), ∑ y ∈ s, g j χ y
      = ∑ j, ∑ y ∈ s, ∑ χ : Word d (ℓ j), g j χ y := sum_congr rfl fun j _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- `Σ_y G(x,y) K(y,z) ≤ (R₀+1) K_d ℓ G(x,z)` (L3 `conv_onSet`). -/
lemma conv_K (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (R₀ : ℕ) (x z : V) :
    ∑ y, green (Geom.onSet G Sst) d x y * Kle (Geom.onSet G Sst) d R₀ y z ≤
      (R₀ + 1) * (bubbleConst d * ell (Fintype.card V)) * green (Geom.onSet G Sst) d x z :=
  conv_onSet hd hdeg Sst R₀ x z

/-- The common chain of the three terms: join, visit masses, pivot masses. -/
theorem node_term_le (hinj : PortInj P) (hρ : ∀ j χ, 0 ≤ ρw j χ) (hPw : ∀ p ∈ Pre, 0 ≤ Pw p)
    (hroot : ∀ j χ t, t ∈ Tt j χ → (cst j χ t).S ⊆ Sst ∧ (cst j χ t).x ∈ (cst j χ t).S ∧
      ∃ q, P.nbr (cst j χ t).x (cst j χ t).inc = some q ∧ q ∉ (cst j χ t).S)
    (x : V) {M ε₀ nu : ℝ} (hM : 0 ≤ M) (hε : 0 ≤ ε₀) (hnu : 0 ≤ nu)
    (c : ∀ j, Word d (ℓ j) → V → ℝ) (hc : ∀ j χ y, 0 ≤ c j χ y)
    (NZ : Pr → ∀ j, Word d (ℓ j) → ℕ → ∀ s, Word d s → ℝ)
    (hJ : ∀ j χ t, t ∈ Tt j χ → ∀ s (γ : Word d s), ∑ p ∈ Pre, Pw p * NZ p j χ t s γ ≤
      M * (green (Geom.onSet G Sst) d x (endV P (cst j χ t) s γ) + ε₀) * nu) :
    ∑ p ∈ Pre, Pw p * contSum P ρw Tt cst N
        (fun j χ t s γ => c j χ (endV P (cst j χ t) s γ) * NZ p j χ t s γ) ≤
      M * nu * ∑ j, ∑ χ : Word d (ℓ j), ρw j χ * ∑ t ∈ Tt j χ, ∑ y,
        green (Geom.onSet G Sst) d (cst j χ t).x y * (c j χ y *
          (green (Geom.onSet G Sst) d x y + ε₀)) := by
  rw [contSum_sum]
  have h1 : ∀ j χ t, t ∈ Tt j χ → ∀ s (γ : Word d s),
      ∑ p ∈ Pre, Pw p * (c j χ (endV P (cst j χ t) s γ) * NZ p j χ t s γ) ≤
        M * nu * (c j χ (endV P (cst j χ t) s γ) *
          (green (Geom.onSet G Sst) d x (endV P (cst j χ t) s γ) + ε₀)) := by
    intro j χ t ht s γ
    have := hJ j χ t ht s γ
    have e : ∑ p ∈ Pre, Pw p * (c j χ (endV P (cst j χ t) s γ) * NZ p j χ t s γ) =
        c j χ (endV P (cst j χ t) s γ) * ∑ p ∈ Pre, Pw p * NZ p j χ t s γ := by
      rw [mul_sum]; exact sum_congr rfl fun p _ => by ring
    rw [e]
    have hc' := hc j χ (endV P (cst j χ t) s γ)
    calc c j χ (endV P (cst j χ t) s γ) * ∑ p ∈ Pre, Pw p * NZ p j χ t s γ
        ≤ c j χ (endV P (cst j χ t) s γ) *
            (M * (green (Geom.onSet G Sst) d x (endV P (cst j χ t) s γ) + ε₀) * nu) :=
          mul_le_mul_of_nonneg_left this hc'
      _ = _ := by ring
  refine (contSum_mono P hρ h1).trans ?_
  rw [contSum_mul]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hM hnu)
  exact contSum_le_visit P hinj hρ hroot (fun j χ y => c j χ y *
    (green (Geom.onSet G Sst) d x y + ε₀))
    (fun j χ y => mul_nonneg (hc j χ y) (add_nonneg (green_nonneg _ _) hε))

/-- **The permanent term** (B4.3.4): `c = K(y, D)`. -/
theorem perm_term_le (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (hinj : PortInj P)
    (hρ : ∀ j χ, 0 ≤ ρw j χ) (hPw : ∀ p ∈ Pre, 0 ≤ Pw p)
    (hroot : ∀ j χ t, t ∈ Tt j χ → (cst j χ t).S ⊆ Sst ∧ (cst j χ t).x ∈ (cst j χ t).S ∧
      ∃ q, P.nbr (cst j χ t).x (cst j χ t).inc = some q ∧ q ∉ (cst j χ t).S)
    (x : V) {M ε₀ nu S : ℝ} (hM : 0 ≤ M) (hε : 0 ≤ ε₀) (hnu : 0 ≤ nu)
    (hpivS : ∀ y, ∑ j, ∑ χ : Word d (ℓ j), ρw j χ * ∑ t ∈ Tt j χ,
      green (Geom.onSet G Sst) d (cst j χ t).x y ≤ S)
    (R₀ : ℕ) (D : Finset V) (NZ : Pr → ∀ j, Word d (ℓ j) → ℕ → ∀ s, Word d s → ℝ)
    (hJ : ∀ j χ t, t ∈ Tt j χ → ∀ s (γ : Word d s), ∑ p ∈ Pre, Pw p * NZ p j χ t s γ ≤
      M * (green (Geom.onSet G Sst) d x (endV P (cst j χ t) s γ) + ε₀) * nu) :
    ∑ p ∈ Pre, Pw p * contSum P ρw Tt cst N (fun j χ t s γ =>
        (∑ z ∈ D, Kle (Geom.onSet G Sst) d R₀ (endV P (cst j χ t) s γ) z) * NZ p j χ t s γ) ≤
      M * nu * S * ((R₀ + 1) * (bubbleConst d * ell (Fintype.card V)) *
        ∑ z ∈ D, green (Geom.onSet G Sst) d x z +
        ε₀ * ∑ y, ∑ z ∈ D, Kle (Geom.onSet G Sst) d R₀ y z) := by
  set H := Geom.onSet G Sst
  set KD : V → ℝ := fun y => ∑ z ∈ D, Kle H d R₀ y z
  have hKD : ∀ y, 0 ≤ KD y := fun y => sum_nonneg fun z _ => Kle_nonneg _ _ _ _
  refine (node_term_le P hinj hρ hPw hroot x hM hε hnu (fun _ _ y => KD y)
    (fun _ _ y => hKD y) NZ hJ).trans ?_
  rw [mul_assoc (M * nu)]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hM hnu)
  -- regroup by `y`
  have e : ∑ j, ∑ χ : Word d (ℓ j), ρw j χ * ∑ t ∈ Tt j χ, ∑ y,
      green H d (cst j χ t).x y * (KD y * (green H d x y + ε₀)) =
      ∑ y, (∑ j, ∑ χ : Word d (ℓ j), ρw j χ * ∑ t ∈ Tt j χ, green H d (cst j χ t).x y) *
        (KD y * (green H d x y + ε₀)) := by
    simp only [sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun χ _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun t _ => sum_congr rfl fun y _ => by ring
  rw [e]
  calc ∑ y, (∑ j, ∑ χ : Word d (ℓ j), ρw j χ * ∑ t ∈ Tt j χ, green H d (cst j χ t).x y) *
        (KD y * (green H d x y + ε₀))
      ≤ ∑ y, S * (KD y * (green H d x y + ε₀)) :=
        sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hpivS y)
          (mul_nonneg (hKD y) (add_nonneg (green_nonneg _ _) hε))
    _ = S * (∑ z ∈ D, ∑ y, green H d x y * Kle H d R₀ y z + ε₀ * ∑ y, KD y) := by
        rw [← mul_sum]; congr 1
        simp only [mul_add, sum_add_distrib, KD, sum_mul, mul_sum]
        rw [sum_comm]
        congr 1
        · exact sum_congr rfl fun z _ => sum_congr rfl fun y _ => by ring
        · exact sum_congr rfl fun y _ => sum_congr rfl fun z _ => by ring
    _ ≤ S * ((R₀ + 1) * (bubbleConst d * ell (Fintype.card V)) * ∑ z ∈ D, green H d x z +
          ε₀ * ∑ y, KD y) := by
        have hS : 0 ≤ S := le_trans (sum_nonneg fun j _ => sum_nonneg fun χ _ =>
          mul_nonneg (hρ j χ) (sum_nonneg fun t _ => green_nonneg _ _)) (hpivS x)
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) hS
        rw [mul_sum]
        exact sum_le_sum fun z _ => conv_K hd hdeg R₀ x z
    _ = S * ((R₀ + 1) * (bubbleConst d * ell (Fintype.card V)) * ∑ z ∈ D, green H d x z +
          ε₀ * ∑ y, ∑ z ∈ D, Kle H d R₀ y z) := rfl

/-- **The fresh term** (B4.3.4): `c = K(y, A_χ)`; at fixed `χ` the launch visit mass is `≤ S`. -/
theorem fresh_term_le (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (hinj : PortInj P)
    (hρ : ∀ j χ, 0 ≤ ρw j χ) (hPw : ∀ p ∈ Pre, 0 ≤ Pw p)
    (hroot : ∀ j χ t, t ∈ Tt j χ → (cst j χ t).S ⊆ Sst ∧ (cst j χ t).x ∈ (cst j χ t).S ∧
      ∃ q, P.nbr (cst j χ t).x (cst j χ t).inc = some q ∧ q ∉ (cst j χ t).S)
    (x : V) {M ε₀ nu S : ℝ} (hM : 0 ≤ M) (hε : 0 ≤ ε₀) (hnu : 0 ≤ nu) (hS : 0 ≤ S)
    (Aχ : ∀ j, Word d (ℓ j) → V → ℝ) (hA : ∀ j χ z, 0 ≤ Aχ j χ z) (sb : V → ℝ)
    (hpivA : ∀ j χ y, ∑ t ∈ Tt j χ, green (Geom.onSet G Sst) d (cst j χ t).x y ≤ S)
    (hsb : ∀ z, ∑ j, ∑ χ : Word d (ℓ j), ρw j χ * Aχ j χ z ≤ sb z)
    (R₀ : ℕ) (NZ : Pr → ∀ j, Word d (ℓ j) → ℕ → ∀ s, Word d s → ℝ)
    (hJ : ∀ j χ t, t ∈ Tt j χ → ∀ s (γ : Word d s), ∑ p ∈ Pre, Pw p * NZ p j χ t s γ ≤
      M * (green (Geom.onSet G Sst) d x (endV P (cst j χ t) s γ) + ε₀) * nu) :
    ∑ p ∈ Pre, Pw p * contSum P ρw Tt cst N (fun j χ t s γ =>
        (∑ z, Kle (Geom.onSet G Sst) d R₀ (endV P (cst j χ t) s γ) z * Aχ j χ z) *
          NZ p j χ t s γ) ≤
      M * nu * S * ((R₀ + 1) * (bubbleConst d * ell (Fintype.card V)) *
        ∑ z, green (Geom.onSet G Sst) d x z * sb z +
        ε₀ * ∑ y, ∑ z, Kle (Geom.onSet G Sst) d R₀ y z * sb z) := by
  set H := Geom.onSet G Sst
  set CK := (R₀ + 1) * (bubbleConst d * ell (Fintype.card V))
  have hCK : 0 ≤ CK := by have := bubbleConst_pos d; have := ell_pos (Fintype.card V); positivity
  set KA : ∀ j, Word d (ℓ j) → V → ℝ := fun j χ y => ∑ z, Kle H d R₀ y z * Aχ j χ z
  have hKA : ∀ j χ y, 0 ≤ KA j χ y := fun j χ y =>
    sum_nonneg fun z _ => mul_nonneg (Kle_nonneg _ _ _ _) (hA j χ z)
  have hsb0 : ∀ z, 0 ≤ sb z := fun z => le_trans (sum_nonneg fun j _ => sum_nonneg fun χ _ =>
    mul_nonneg (hρ j χ) (hA j χ z)) (hsb z)
  refine (node_term_le P hinj hρ hPw hroot x hM hε hnu KA hKA NZ hJ).trans ?_
  rw [mul_assoc (M * nu)]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hM hnu)
  calc ∑ j, ∑ χ : Word d (ℓ j), ρw j χ * ∑ t ∈ Tt j χ, ∑ y,
        green H d (cst j χ t).x y * (KA j χ y * (green H d x y + ε₀))
      = ∑ j, ∑ χ : Word d (ℓ j), ρw j χ * ∑ y, (∑ t ∈ Tt j χ, green H d (cst j χ t).x y) *
          (KA j χ y * (green H d x y + ε₀)) := by
        refine sum_congr rfl fun j _ => sum_congr rfl fun χ _ => ?_
        congr 1
        rw [Finset.sum_comm]
        exact sum_congr rfl fun y _ => (sum_mul _ _ _).symm
    _ ≤ ∑ j, ∑ χ : Word d (ℓ j), ρw j χ * ∑ y, S * (KA j χ y * (green H d x y + ε₀)) :=
        sum_le_sum fun j _ => sum_le_sum fun χ _ => mul_le_mul_of_nonneg_left
          (sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hpivA j χ y)
            (mul_nonneg (hKA j χ y) (add_nonneg (green_nonneg _ _) hε))) (hρ j χ)
    _ = S * ∑ y, (green H d x y + ε₀) * ∑ z, Kle H d R₀ y z *
          (∑ j, ∑ χ : Word d (ℓ j), ρw j χ * Aχ j χ z) := by
        have e1 : ∀ j (χ : Word d (ℓ j)), ρw j χ * ∑ y, S * (KA j χ y * (green H d x y + ε₀)) =
            ∑ y, ∑ z, S * ((green H d x y + ε₀) * (Kle H d R₀ y z * (ρw j χ * Aχ j χ z))) := by
          intro j χ
          rw [mul_sum]
          refine sum_congr rfl fun y _ => ?_
          simp only [KA, sum_mul, mul_sum]
          exact sum_congr rfl fun z _ => by ring
        simp only [e1]
        rw [sum_jχ_comm]
        rw [mul_sum]
        refine sum_congr rfl fun y _ => ?_
        rw [sum_jχ_comm, mul_sum, mul_sum]
        refine sum_congr rfl fun z _ => ?_
        simp only [mul_sum]
    _ ≤ S * ∑ y, (green H d x y + ε₀) * ∑ z, Kle H d R₀ y z * sb z := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
          (sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hsb z) (Kle_nonneg _ _ _ _))
          (add_nonneg (green_nonneg _ _) hε)) hS
    _ = S * (∑ z, sb z * ∑ y, green H d x y * Kle H d R₀ y z +
          ε₀ * ∑ y, ∑ z, Kle H d R₀ y z * sb z) := by
        congr 1
        simp only [add_mul, sum_add_distrib, mul_sum]
        congr 1
        · rw [sum_comm]; exact sum_congr rfl fun z _ => sum_congr rfl fun y _ => by ring
    _ ≤ S * (CK * ∑ z, green H d x z * sb z + ε₀ * ∑ y, ∑ z, Kle H d R₀ y z * sb z) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) hS
        rw [mul_sum]
        exact sum_le_sum fun z _ => by
          have := mul_le_mul_of_nonneg_left (conv_K (Sst := Sst) hd hdeg R₀ x z) (hsb0 z)
          linarith [show sb z * (CK * green H d x z) = CK * (green H d x z * sb z) by ring]

/-- **The varying term** (B4.3.4): `Σ_{z ∈ T} K(y,z) ‖W̃_s J̃_z u‖²`, the join applied to the
inputs `J̃_z u` (`ν_z = ‖J̃_z u‖²`). -/
theorem vary_term_le (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (hinj : PortInj P)
    (hρ : ∀ j χ, 0 ≤ ρw j χ) (hPw : ∀ p ∈ Pre, 0 ≤ Pw p)
    (hroot : ∀ j χ t, t ∈ Tt j χ → (cst j χ t).S ⊆ Sst ∧ (cst j χ t).x ∈ (cst j χ t).S ∧
      ∃ q, P.nbr (cst j χ t).x (cst j χ t).inc = some q ∧ q ∉ (cst j χ t).S)
    (x : V) {M ε₀ S : ℝ} (hM : 0 ≤ M) (hε : 0 ≤ ε₀)
    (hpivS : ∀ y, ∑ j, ∑ χ : Word d (ℓ j), ρw j χ * ∑ t ∈ Tt j χ,
      green (Geom.onSet G Sst) d (cst j χ t).x y ≤ S)
    (R₀ : ℕ) (T : Finset V) (nuJ : V → ℝ) (hnuJ : ∀ z, 0 ≤ nuJ z)
    (NJ : Pr → ∀ j, Word d (ℓ j) → ℕ → ∀ s, Word d s → V → ℝ)
    (hJz : ∀ z ∈ T, ∀ j χ t, t ∈ Tt j χ → ∀ s (γ : Word d s),
      ∑ p ∈ Pre, Pw p * NJ p j χ t s γ z ≤
        M * (green (Geom.onSet G Sst) d x (endV P (cst j χ t) s γ) + ε₀) * nuJ z) :
    ∑ p ∈ Pre, Pw p * contSum P ρw Tt cst N (fun j χ t s γ =>
        ∑ z ∈ T, Kle (Geom.onSet G Sst) d R₀ (endV P (cst j χ t) s γ) z * NJ p j χ t s γ z) ≤
      M * S * ∑ z ∈ T, nuJ z * ((R₀ + 1) * (bubbleConst d * ell (Fintype.card V)) *
        green (Geom.onSet G Sst) d x z + ε₀ * ∑ y, Kle (Geom.onSet G Sst) d R₀ y z) := by
  have e1 : ∀ p, contSum P ρw Tt cst N (fun j χ t s γ =>
      ∑ z ∈ T, Kle (Geom.onSet G Sst) d R₀ (endV P (cst j χ t) s γ) z * NJ p j χ t s γ z) =
      ∑ z ∈ T, contSum P ρw Tt cst N (fun j χ t s γ =>
        (∑ z' ∈ ({z} : Finset V), Kle (Geom.onSet G Sst) d R₀ (endV P (cst j χ t) s γ) z') *
          NJ p j χ t s γ z) := by
    intro p
    have := contSum_sum (ρw := ρw) (Tt := Tt) (cst := cst) (N := N) P T (fun _ => (1 : ℝ))
      (fun z j χ t s γ => (∑ z' ∈ ({z} : Finset V),
        Kle (Geom.onSet G Sst) d R₀ (endV P (cst j χ t) s γ) z') * NJ p j χ t s γ z)
    simp only [one_mul, sum_singleton] at this ⊢
    exact this.symm
  simp only [e1, mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun z hz => ?_
  have h := perm_term_le (N := N) P hd hdeg hinj hρ hPw hroot x hM hε (hnuJ z) hpivS R₀ {z}
    (fun p j χ t s γ => NJ p j χ t s γ z) (hJz z hz)
  simp only [sum_singleton] at h ⊢
  calc ∑ p ∈ Pre, Pw p * contSum P ρw Tt cst N (fun j χ t s γ =>
        Kle (Geom.onSet G Sst) d R₀ (endV P (cst j χ t) s γ) z * NJ p j χ t s γ z)
      ≤ M * nuJ z * S * ((R₀ + 1) * (bubbleConst d * ell (Fintype.card V)) *
          green (Geom.onSet G Sst) d x z + ε₀ * ∑ y, Kle (Geom.onSet G Sst) d R₀ y z) := h
    _ = _ := by rw [← mul_sum]; ring

end Three

end CriticalCounting.Walks.Prop31.Away
