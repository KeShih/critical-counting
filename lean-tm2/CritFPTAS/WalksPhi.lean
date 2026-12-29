import CritFPTAS.WalksT4

/-!
# The flux `Φ` of green.tex §`sec:greenrows` (definitions)

All objects of green.tex §§`sec:portuse`–`sec:greenrows`, on the finite port space
`V × Fin (d+1)` with the bounce completion (see `WalksPorts.lean`). Fixed: `d`, a graph `G` of
maximum degree `≤ d+1`, a slot labelling `σ`, a start `a`, parameters `K₀ : ℝ`, `D₀ : ℕ`.
`h = visit G d a`, `B = Σ_v h(v)²`.

* `scaleIdx x = k` with `R = 2^k`, `R ≤ max(1, log(1/x)) < 2R` (classes `S_R`); `rr D₀ k = D₀·2^k`.
* `walkP t v w`: unrestricted (bounce-completed) nonbacktracking walk from a fresh vertex start at
  `v` is at `w` at time `t`; `Wmat D₀ k v w = Σ_{t ≤ 4r} walkP t v w` (`W_R`).
* `failProb r v = b_r(v)`: the fresh stopped walk from `v` fails within `r` steps.
* `isGood D₀ k v`: `b_{8r}(v) ≤ r^{-4}`.
* `Fset`: retained set `F_R(P)` (eq. `retain`); `bP`: `b_{P,R}`; `disp l = Pr(P = l)`;
  `Qop D₀ k = (1/r) Σ_{j=r}^{2r-1} K_{2j}`; `Phi = Σ_R E ⟨b_{P,R}, Q_R b_{P,R}⟩`.
-/

namespace CritFPTAS
namespace Walks

open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {d : ℕ} (σ : SlotLabel G d) (a : V)

/-- Dyadic class index: `R = 2^k` with `R ≤ max(1, log(1/x)) < 2R`. -/
noncomputable def scaleIdx (x : ℝ) : ℕ := Nat.log 2 ⌊max 1 (Real.log (1 / x))⌋₊

/-- `r = D₀ R`. -/
def rr (D₀ k : ℕ) : ℕ := D₀ * 2 ^ k

/-- `K_t` (`t ≥ 1`) on ports: `Kop (t-1)` with `b = 1/d`, `ρ = 1 + 1/d`. -/
noncomputable def KK (t : ℕ) : Matrix (V × Fin (d + 1)) (V × Fin (d + 1)) ℝ :=
  Kop σ.Jm (portU V d) (1 / d) (1 + 1 / d) (t - 1)

/-- Unrestricted walk from a fresh vertex start at `v`: probability of being at `w` at time `t`. -/
noncomputable def walkP (t : ℕ) (v w : V) : ℝ :=
  if t = 0 then (if v = w then 1 else 0) else
    (1 / ((d : ℝ) + 1)) * ∑ q ∈ Finset.univ.filter (fun q : V × Fin (d + 1) => q.1 = v),
      ∑ p ∈ Finset.univ.filter (fun p : V × Fin (d + 1) => p.1 = w), KK σ t p q

/-- `W_R(v,w) = Σ_{t=0}^{4r} walkP t v w`. -/
noncomputable def Wmat (D₀ k : ℕ) (v w : V) : ℝ :=
  ∑ t ∈ Finset.range (4 * rr D₀ k + 1), walkP σ t v w

/-- `b_r(v)`: failure within `r` steps of the stopped walk from a fresh vertex start at `v`. -/
noncomputable def failProb (G : SimpleGraph V) [DecidableRel G.Adj] (d r : ℕ) (v : V) : ℝ :=
  1 - ∑ l ∈ (liveSet G v).filter (fun l => l.length = r + 1), liveWt d l

/-- Good vertices on scale `k`: `b_{8r}(v) ≤ r^{-4}`. -/
def isGood (G : SimpleGraph V) [DecidableRel G.Adj] (d D₀ k : ℕ) (v : V) : Prop :=
  failProb G d (8 * rr D₀ k) v ≤ ((rr D₀ k : ℝ)⁻¹) ^ 4

/-- Good vertices of class `k` on a display `l`. -/
noncomputable def goodIn (D₀ k : ℕ) (l : List V) : Finset V := by
  classical exact l.toFinset.filter (fun w => scaleIdx (visit G d a w) = k ∧ isGood G d D₀ k w)

/-- The retained set `F_R(P)` (green.tex eq. `retain`), with `K = K₀ √B`. -/
noncomputable def Fset (K₀ : ℝ) (D₀ k : ℕ) (l : List V) : Finset V := by
  classical exact (goodIn (G := G) (d := d) a D₀ k l).filter (fun v =>
    ∑ w ∈ goodIn (G := G) (d := d) a D₀ k l, Wmat σ D₀ k v w ≤
      K₀ * Real.sqrt (∑ x, visit G d a x ^ 2))

/-- Port `q` is an allowed departure at its visit on the display `l`. -/
def allowedIn (l : List V) (q : V × Fin (d + 1)) : Prop :=
  ∃ τ, τ <:+ l ∧ τ.head? = some q.1 ∧ allowedPort σ τ q.2

/-- `b_{P,R}`: allowed departure ports at retained vertices of the display. -/
noncomputable def bP (K₀ : ℝ) (D₀ k : ℕ) (l : List V) (q : V × Fin (d + 1)) : ℝ := by
  classical exact if q.1 ∈ Fset σ a K₀ D₀ k l ∧ allowedIn σ l q then 1 else 0

/-- `Pr(P = l)` for the display `P` of the stopped walk from `a`. -/
noncomputable def disp (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (l : List V) : ℝ :=
  liveWt d l - ∑ u ∈ freshNbrs G l, liveWt d (u :: l)

/-- `Q_R = (1/r) Σ_{j=r}^{2r-1} K_{2j}`. -/
noncomputable def Qop (D₀ k : ℕ) : Matrix (V × Fin (d + 1)) (V × Fin (d + 1)) ℝ :=
  (1 / (rr D₀ k : ℝ)) • ∑ j ∈ Finset.Ico (rr D₀ k) (2 * rr D₀ k), KK σ (2 * j)

/-- The classes present: `{scaleIdx (h v) : h v > 0}`. -/
noncomputable def scaleSet (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (a : V) :
    Finset ℕ :=
  ((Finset.univ : Finset V).filter (fun v => 0 < visit G d a v)).image
    (fun v : V => scaleIdx (visit G d a v))

/-- `Φ = Σ_R E ⟨b_{P,R}, Q_R b_{P,R}⟩` (green.tex §`sec:greenrows`). -/
noncomputable def Phi (K₀ : ℝ) (D₀ : ℕ) : ℝ :=
  ∑ k ∈ scaleSet G d a, ∑ l ∈ liveSet G a,
    disp G d l * (bP σ a K₀ D₀ k l ⬝ᵥ (Qop σ D₀ k *ᵥ bP σ a K₀ D₀ k l))

end Walks
end CritFPTAS
