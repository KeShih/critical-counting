import CritFPTAS.w15bFinal
import CritFPTAS.SCPos0
import CritFPTAS.SCGenDart
import CritFPTAS.SCProbMaximal

/-!
# SC-TRANSPORT-A (obligation `sctransport`): definitions and path-cost closure lemmas

Design report: `formalization/reports/SCTRANSPORT-design.md`. Source: `proof/transport.md` (Q1)–(Q5)
(sha256 `ccfc4b56…54759`), with `reports/WK-theta.md` Lemma 1 / Theorem 2 (CORRECTIONS R-G15), the
restricted (Q2) of `G2-transport-positive-large.md` S5 (SPINCORE-SIMPLIFIED R-7) and the dyadic `Θ`
of G2 S6. This module is **sorry-free**: definitions plus the elementary closure lemmas of (Q1).

## Objects (all fixed definitions; P16)

* `PathFam`, `IsPathCost d Z` — transport.md line 3: "A path cost `Z(P) ≥ 1` has
  `E_bare[1_live exp(cZ(P))] ≤ (2n+2)^C` for some fixed `c, C > 0`, allowing any vertex or incoming
  dart as start." Constants `c, C` come before the graph; the expectation is the **unnormalized**
  fixed-horizon mass `vertE`/`dartE` of `Walks15Defs` (the binding (T2) convention,
  LOCAL_WORKFLOW §6). Paths are chronological lists `P = l.reverse = [X_0, …, X_t]`.
* `resolv G d s = (L + s I)⁻¹ = ((1+s) I − P₀)⁻¹` with `P₀ = SCGen.holdP0` (the symmetric walk with
  holding at missing slots, reused from `SCGenDart`), `ind S = 1_S`,
  `Hset G d K s A = {x ∈ A : R_s 1_A(x) > K}`, `thetaDy G d K A = Σ_k 2^{-k-1} |H_{2^{-k}}|`
  (G2 S6: `Θ_dy ≤ Θ = ∫|H_s| ds ≤ 2Θ_dy`), `setA G P = P ∪ N(P)`.
* `nbMat G d j = N_j` (uniform nonreversing averages on the padded graph) by the recurrence of
  transport.md §3, `N_0 = I`, `N_1 = P₀`, `d N_{j+2} = Δ P₀ N_{j+1} − N_j`; the node `nbMat_walk`
  identifies it with the walk definition `Walks.walkP`. `qPoly d j z = Q_j(z)` is the scalar
  polynomial of the same recurrence.
* `maxFn G d f = Mf = sup_k P₀^k f`, `mIdx d j = m_j` (the integer of parity `j` nearest to
  `Δ j/(d−1)`: `m_j = j + 2·round(j/(d−1))`), `errFn G d f = E_f` (the square function
  `(Σ_j ((N_j − P₀^{m_j}) f)²)^{1/2}`).
* `Sop G d h = 𝒮h = Σ_l (1+l)^{-4} G_l h` (simple paths have `< |V|` edges, so `l < |V|`),
  `V0 G d h = min(1, 𝒮(e + 1/n + h))` (transport.md §2: `e` = `SCPos0.posE`, plus a fixed extra
  charge `h` chosen by the consumer, e.g. cuts' `D + m + Σ_j (1+j)^{-6} b_j`),
  `Vfun G d h W = V = min(1, V₀ + 𝒮W)`, `rIdx d v = ⌈log_d(1/v)⌉`, `scIdx d c₀ v = k` with
  `R(x) = 2^k = max{1, dyadic lower rounding of c₀ log_d(1/V(x))}`, `srcSet = A_R`,
  `retSet = A_R ∖ H_{1/R}` (retained sources, R-7), `q4Maj` = the (Q4) majorant
  `R^{-1} 1{V(z) ≤ d^{-HR}} Σ_{x∈S} Σ_{j≤BR} G_j(x,z)` with `H = 1/(10 c₀)`, `nearBy`.
* W-K Lemma 1 objects: `mthVisit`, `killTail G d s S m v = P_v(N_S ≥ m)` for the padded walk killed
  with probability `s/(1+s)` before each transition, `wkW G d P i r = Σ_h d^{-|h-i|} F_{h,16r}`.

## Proved here

`isPathCost_of_vert`, `isPathCost_mono_live`, `isPathCost_add`, `isPathCost_const_mul`,
`isPathCost_add_const`, `isPathCost_one` (closure of (Q1): "A finite sum of such costs has the same
property").
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCTransport

open Finset Walks Matrix

/-! ## (Q1) path costs -/

/-- A family of path functionals: on every finite simple graph, a real function of chronological
paths `P = [X_0, …, X_t]`. -/
abbrev PathFam : Type 1 :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], List V → ℝ

/-- A simple path (chronological list): no repeated vertex, consecutive vertices adjacent. -/
def IsSimplePath {V : Type*} (G : SimpleGraph V) (P : List V) : Prop :=
  P.Nodup ∧ P.IsChain G.Adj

/-- **(Q1) path cost** (transport.md line 3). "A path cost `Z(P) ≥ 1` has
`E_bare[1_live exp(cZ(P))] ≤ (2n+2)^C` for some fixed `c, C > 0`, allowing any vertex or incoming
dart as start." The constants precede the graph; the expectation is the original (unnormalized)
mass at a fixed horizon `t` (never conditioned on survival). -/
def IsPathCost (d : ℕ) (Z : PathFam) : Prop :=
  ∃ (c : ℝ) (C : ℕ), 0 < c ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], (∀ v, G.degree v ≤ d + 1) →
      (∀ P : List V, 1 ≤ Z V G P) ∧
      (∀ (a : V) (t : ℕ), vertE G d a t (fun l => Real.exp (c * Z V G l.reverse)) ≤
        (2 * (Fintype.card V : ℝ) + 2) ^ C) ∧
      (∀ x p : V, G.Adj x p → ∀ t : ℕ,
        dartE G d x p t (fun l => Real.exp (c * Z V G l.reverse)) ≤
          (2 * (Fintype.card V : ℝ) + 2) ^ C)

section closure

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

lemma vertE_mono_live (a : V) (t : ℕ) {F F' : List V → ℝ}
    (h : ∀ l ∈ liveSet G a, F l ≤ F' l) : vertE G d a t F ≤ vertE G d a t F' := by
  unfold vertE
  exact Finset.sum_le_sum fun l hl =>
    mul_le_mul_of_nonneg_left (h l (Finset.mem_filter.1 hl).1) (liveWt_nonneg d l)

lemma dartE_mono_live (x p : V) (t : ℕ) {F F' : List V → ℝ}
    (h : ∀ l ∈ liveSet G x, F l ≤ F' l) : dartE G d x p t F ≤ dartE G d x p t F' := by
  unfold dartE
  refine Finset.sum_le_sum fun l hl => ?_
  have hl' : l ∈ liveSet G x := (Finset.mem_filter.1 (Finset.mem_filter.1 hl).1).1
  exact mul_le_mul_of_nonneg_left (h l hl') (by unfold dartWt; positivity)

lemma vertE_add (a : V) (t : ℕ) (F F' : List V → ℝ) :
    vertE G d a t (fun l => F l + F' l) = vertE G d a t F + vertE G d a t F' := by
  unfold vertE; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun l _ => by ring

lemma dartE_add (x p : V) (t : ℕ) (F F' : List V → ℝ) :
    dartE G d x p t (fun l => F l + F' l) = dartE G d x p t F + dartE G d x p t F' := by
  unfold dartE; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun l _ => by ring

lemma vertE_smul (a : V) (t : ℕ) (k : ℝ) (F : List V → ℝ) :
    vertE G d a t (fun l => k * F l) = k * vertE G d a t F := by
  unfold vertE; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring

lemma dartE_smul (x p : V) (t : ℕ) (k : ℝ) (F : List V → ℝ) :
    dartE G d x p t (fun l => k * F l) = k * dartE G d x p t F := by
  unfold dartE; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring

/-- Live displays reverse to simple chronological paths. -/
lemma isSimplePath_reverse_of_live {a : V} {l : List V} (hl : l ∈ liveSet G a) :
    IsSimplePath G l.reverse := by
  have h := (mem_liveSet G).1 hl
  refine ⟨List.nodup_reverse.2 h.2.1, ?_⟩
  exact List.isChain_reverse.2 (h.2.2.imp fun _ _ hab => hab.symm)

end closure

lemma two_n_two_ge_one (n : ℕ) : (1 : ℝ) ≤ 2 * (n : ℝ) + 2 := by
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

lemma pow_le_pow_of_le' (n : ℕ) {C C' : ℕ} (h : C ≤ C') :
    (2 * (n : ℝ) + 2) ^ C ≤ (2 * (n : ℝ) + 2) ^ C' :=
  pow_le_pow_right₀ (two_n_two_ge_one n) h

/-- **(Q1) from vertex starts.** The dart-start clause follows from the vertex-start clause
(`Walks.dartE_le`: the dart law is at most `(d+1)/d` times the vertex law). -/
theorem isPathCost_of_vert {d : ℕ} (hd : 1 ≤ d) {Z : PathFam} {c : ℝ} {C : ℕ} (hc : 0 < c)
    (h : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → (∀ P : List V, 1 ≤ Z V G P) ∧
        ∀ (a : V) (t : ℕ), vertE G d a t (fun l => Real.exp (c * Z V G l.reverse)) ≤
          (2 * (Fintype.card V : ℝ) + 2) ^ C) :
    IsPathCost d Z := by
  refine ⟨c, C + 1, hc, fun V _ _ G _ hdeg => ?_⟩
  obtain ⟨h1, h2⟩ := h V G hdeg
  refine ⟨h1, fun a t => (h2 a t).trans (pow_le_pow_of_le' _ (Nat.le_succ C)), ?_⟩
  intro x p _ t
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hdd : ((d : ℝ) + 1) / d ≤ 2 := by
    rw [div_le_iff₀ hd0]; have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hb := dartE_le (G := G) hd x p t (fun l => Real.exp (c * Z V G l.reverse))
    (fun l => (Real.exp_pos _).le)
  have hv0 : 0 ≤ vertE G d x t (fun l => Real.exp (c * Z V G l.reverse)) := by
    unfold vertE
    exact Finset.sum_nonneg fun l _ => mul_nonneg (liveWt_nonneg d l) (Real.exp_pos _).le
  have hN := two_n_two_ge_one (Fintype.card V)
  calc dartE G d x p t (fun l => Real.exp (c * Z V G l.reverse))
      ≤ ((d : ℝ) + 1) / d * vertE G d x t (fun l => Real.exp (c * Z V G l.reverse)) := hb
    _ ≤ 2 * (2 * (Fintype.card V : ℝ) + 2) ^ C :=
        mul_le_mul hdd (h2 x t) hv0 (by norm_num)
    _ ≤ (2 * (Fintype.card V : ℝ) + 2) * (2 * (Fintype.card V : ℝ) + 2) ^ C := by
        have : (2 : ℝ) ≤ 2 * (Fintype.card V : ℝ) + 2 := by
          have : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
          linarith
        exact mul_le_mul_of_nonneg_right this (pow_nonneg (by linarith) _)
    _ = (2 * (Fintype.card V : ℝ) + 2) ^ (C + 1) := by ring

/-- **Monotonicity on simple paths.** A family bounded on simple paths by a path cost, and `≥ 1`
everywhere, is a path cost (only live displays carry mass). -/
theorem isPathCost_mono_live {d : ℕ} {Z Z' : PathFam}
    (h1 : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ P : List V, 1 ≤ Z V G P)
    (hle : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ P : List V, IsSimplePath G P → Z V G P ≤ Z' V G P)
    (h : IsPathCost d Z') : IsPathCost d Z := by
  obtain ⟨c, C, hc, hZ'⟩ := h
  refine ⟨c, C, hc, fun V _ _ G _ hdeg => ⟨h1 V G hdeg, fun a t => ?_, fun x p hxp t => ?_⟩⟩
  · refine le_trans (vertE_mono_live a t fun l hl => ?_) ((hZ' V G hdeg).2.1 a t)
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
      (hle V G hdeg _ (isSimplePath_reverse_of_live hl)) hc.le)
  · refine le_trans (dartE_mono_live x p t fun l hl => ?_) ((hZ' V G hdeg).2.2 x p hxp t)
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
      (hle V G hdeg _ (isSimplePath_reverse_of_live hl)) hc.le)

lemma exp_add_le_half (a b : ℝ) : Real.exp (a + b) ≤ (Real.exp (2 * a) + Real.exp (2 * b)) / 2 := by
  have h1 : Real.exp (2 * a) = Real.exp a ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
  have h2 : Real.exp (2 * b) = Real.exp b ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
  rw [Real.exp_add, h1, h2]
  nlinarith [sq_nonneg (Real.exp a - Real.exp b)]

/-- **Closure under sums** (transport.md line 3: "A finite sum of such costs has the same
property"), by convexity of `exp`. -/
theorem isPathCost_add {d : ℕ} {Z₁ Z₂ : PathFam} (h₁ : IsPathCost d Z₁) (h₂ : IsPathCost d Z₂) :
    IsPathCost d (fun V _ _ G _ P => Z₁ V G P + Z₂ V G P) := by
  obtain ⟨c₁, C₁, hc₁, H₁⟩ := h₁
  obtain ⟨c₂, C₂, hc₂, H₂⟩ := h₂
  set c := min c₁ c₂ / 2 with hc
  have hc0 : 0 < c := by positivity
  have hc1 : 2 * c ≤ c₁ := by rw [hc]; linarith [min_le_left c₁ c₂]
  have hc2 : 2 * c ≤ c₂ := by rw [hc]; linarith [min_le_right c₁ c₂]
  refine ⟨c, max C₁ C₂, hc0, fun V _ _ G _ hdeg => ?_⟩
  obtain ⟨a1, b1, e1⟩ := H₁ V G hdeg
  obtain ⟨a2, b2, e2⟩ := H₂ V G hdeg
  set N := 2 * (Fintype.card V : ℝ) + 2
  have hP1 : N ^ C₁ ≤ N ^ max C₁ C₂ := pow_le_pow_of_le' _ (le_max_left _ _)
  have hP2 : N ^ C₂ ≤ N ^ max C₁ C₂ := pow_le_pow_of_le' _ (le_max_right _ _)
  have key : ∀ l : List V, Real.exp (c * (Z₁ V G l.reverse + Z₂ V G l.reverse)) ≤
      (1 / 2 : ℝ) * Real.exp (c₁ * Z₁ V G l.reverse) +
        (1 / 2 : ℝ) * Real.exp (c₂ * Z₂ V G l.reverse) := by
    intro l
    have z1 : 0 ≤ Z₁ V G l.reverse := le_trans zero_le_one (a1 _)
    have z2 : 0 ≤ Z₂ V G l.reverse := le_trans zero_le_one (a2 _)
    have h := exp_add_le_half (c * Z₁ V G l.reverse) (c * Z₂ V G l.reverse)
    rw [← mul_add] at h
    have k1 : Real.exp (2 * (c * Z₁ V G l.reverse)) ≤ Real.exp (c₁ * Z₁ V G l.reverse) :=
      Real.exp_le_exp.2 (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hc1 z1)
    have k2 : Real.exp (2 * (c * Z₂ V G l.reverse)) ≤ Real.exp (c₂ * Z₂ V G l.reverse) :=
      Real.exp_le_exp.2 (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hc2 z2)
    linarith
  refine ⟨fun P => by linarith [a1 P, a2 P], fun a t => ?_, fun x p hxp t => ?_⟩
  · refine le_trans (vertE_mono_live a t fun l _ => key l) ?_
    rw [vertE_add, vertE_smul, vertE_smul]
    linarith [b1 a t, b2 a t]
  · refine le_trans (dartE_mono_live x p t fun l _ => key l) ?_
    rw [dartE_add, dartE_smul, dartE_smul]
    linarith [e1 x p hxp t, e2 x p hxp t]

/-- **Scaling** a path cost by a constant `k ≥ 1`. -/
theorem isPathCost_const_mul {d : ℕ} {Z : PathFam} (h : IsPathCost d Z) {k : ℝ} (hk : 1 ≤ k) :
    IsPathCost d (fun V _ _ G _ P => k * Z V G P) := by
  obtain ⟨c, C, hc, H⟩ := h
  have hk0 : 0 < k := lt_of_lt_of_le one_pos hk
  refine ⟨c / k, C, div_pos hc hk0, fun V _ _ G _ hdeg => ?_⟩
  obtain ⟨a1, b1, e1⟩ := H V G hdeg
  have e : ∀ l : List V, c / k * (k * Z V G l.reverse) = c * Z V G l.reverse := fun l => by
    field_simp
  refine ⟨fun P => by nlinarith [a1 P], fun a t => ?_, fun x p hxp t => ?_⟩
  · simp only [e]; exact b1 a t
  · simp only [e]; exact e1 x p hxp t

/-- **Adding a constant** `k ≥ 0` to a path cost: `Z + k ≤ (1+k) Z` since `Z ≥ 1`. -/
theorem isPathCost_add_const {d : ℕ} {Z : PathFam} (h : IsPathCost d Z) {k : ℝ} (hk : 0 ≤ k) :
    IsPathCost d (fun V _ _ G _ P => Z V G P + k) := by
  have h' := isPathCost_const_mul h (k := 1 + k) (by linarith)
  obtain ⟨c, C, hc, H⟩ := h
  refine isPathCost_mono_live (Z' := fun V _ _ G _ P => (1 + k) * Z V G P)
    (fun V _ _ G _ hdeg P => ?_) (fun V _ _ G _ hdeg P _ => ?_) h'
  · linarith [(H V G hdeg).1 P]
  · have := (H V G hdeg).1 P; nlinarith

/-- The constant family `1` is a path cost (`c = log 2`, survival mass `≤ 1`). -/
theorem isPathCost_one {d : ℕ} (hd : 1 ≤ d) : IsPathCost d (fun _ _ _ _ _ _ => 1) := by
  refine isPathCost_of_vert hd (c := Real.log 2) (C := 1) (Real.log_pos (by norm_num))
    (fun V _ _ G _ hdeg => ⟨fun _ => le_rfl, fun a t => ?_⟩)
  simp only [mul_one, Real.exp_log (show (0 : ℝ) < 2 by norm_num)]
  rw [show (fun _ : List V => (2 : ℝ)) = (fun l => 2 * (fun _ : List V => (1 : ℝ)) l) by
    funext l; simp, vertE_smul]
  have hs : vertE G d a t (fun _ => (1 : ℝ)) ≤ 1 := by
    have := survLen_le_one (G := G) hd hdeg a (t + 1)
    unfold survLen at this; unfold vertE; simpa using this
  have : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  rw [pow_one]
  linarith

/-! ## The padded walk, the resolvent and the dyadic `Θ` (transport.md §1) -/

section defs

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

/-- `1_S`. -/
def ind (S : Finset V) : V → ℝ := fun x => if x ∈ S then 1 else 0

/-- `R_s = (L + sI)^{-1}`, `L = I − P₀` (transport.md §1), as the matrix inverse of
`(1+s) I − P₀`; `P₀ = SCGen.holdP0 G d` (`1/(d+1)` on edges, `m(x) = 1 − deg x/(d+1)` on the
diagonal). For `s > 0` the matrix is invertible (node `resolv_basic`). -/
noncomputable def resolv (s : ℝ) : Matrix V V ℝ :=
  ((1 + s) • (1 : Matrix V V ℝ) - SCGen.holdP0 G d)⁻¹

/-- `H_s = {x ∈ A : R_s 1_A(x) > K}` (transport.md §1). -/
noncomputable def Hset (K s : ℝ) (A : Finset V) : Finset V :=
  A.filter (fun x => K < (resolv G d s *ᵥ ind A) x)

/-- **Dyadic `Θ`** (G2 S6): `Θ_dy = Σ_{k ≥ 0} 2^{-k-1} |H_{2^{-k}}| = Σ_{x ∈ A} 2^{-k_x}`, where
`k_x = min{k : x ∈ H_{2^{-k}}}`; `Θ_dy ≤ Θ = ∫_0^∞ |H_s| ds ≤ 2 Θ_dy` since `H_s` decreases in `s`.
-/
noncomputable def thetaDy (K : ℝ) (A : Finset V) : ℝ :=
  ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * ((Hset G d K ((1 / 2 : ℝ) ^ k) A).card : ℝ)

/-- `A = P ∪ N(P)` (transport.md line 3). -/
def setA (P : List V) : Finset V :=
  P.toFinset ∪ P.toFinset.biUnion (fun x => G.neighborFinset x)

/-! ## Spheres and the maximal function (transport.md §§2–3) -/

/-- `N_j`, the uniform nonreversing averages on the padded graph, by the recurrence of
transport.md §3 ("`N_j = Q_j(P₀)` … `Q_0 = 1, Q_1 = z, d Q_{j+1} = Δ z Q_j − Q_{j−1}`"); node
`nbMat_walk` proves `nbMat G d j = walkP σ j` for every slot labelling `σ`. -/
noncomputable def nbMat : ℕ → Matrix V V ℝ
  | 0 => 1
  | 1 => SCGen.holdP0 G d
  | j + 2 => (d : ℝ)⁻¹ • (((d : ℝ) + 1) • (SCGen.holdP0 G d * nbMat (j + 1)) - nbMat j)

/-- The scalar polynomials `Q_j` (transport.md §3). -/
noncomputable def qPoly (d : ℕ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, z => z
  | j + 2, z => (d : ℝ)⁻¹ * (((d : ℝ) + 1) * z * qPoly d (j + 1) z - qPoly d j z)

/-- `M f = sup_{k ≥ 0} P₀^k f` (transport.md (Q5)). -/
noncomputable def maxFn (f : V → ℝ) (x : V) : ℝ := ⨆ k : ℕ, ((SCGen.holdP0 G d ^ k) *ᵥ f) x

/-- `m_j`: the nonnegative integer of parity `j` nearest to `Δ j/(d−1) = j + 2j/(d−1)`, namely
`j + 2·round(j/(d−1))` with `round(y) = ⌊y + 1/2⌋` (transport.md §3). -/
def mIdx (d j : ℕ) : ℕ := j + 2 * ((2 * j + (d - 1)) / (2 * (d - 1)))

/-- `E_f`: the square function `(Σ_j ((N_j − P₀^{m_j}) f)(x)²)^{1/2}` (transport.md §3, "The spectral
theorem applied to the square function proves (Q5)"). -/
noncomputable def errFn (f : V → ℝ) (x : V) : ℝ :=
  Real.sqrt (∑' j : ℕ, (((nbMat G d j - SCGen.holdP0 G d ^ mIdx d j) *ᵥ f) x) ^ 2)

/-! ## `𝒮`, `V₀`, `V` and the scales of (Q4) (transport.md §2) -/

/-- `𝒮h = Σ_{l ≥ 0} (1+l)^{-4} G_l h` (simple paths have fewer than `|V|` edges). -/
noncomputable def Sop (h : V → ℝ) (x : V) : ℝ :=
  ∑ l ∈ range (Fintype.card V), (((1 : ℝ) + l) ^ 4)⁻¹ * ∑ y, greenLen G d l x y * h y

/-- `V₀ = min(1, 𝒮(e + 1/n + h))` (transport.md §2: "apply `𝒮` to their sum including `e, 1/n`,
then cap at one"); `h` is the sum of the consumer's fixed finite list of extra charges. -/
noncomputable def V0 (h : V → ℝ) (x : V) : ℝ :=
  min 1 (Sop G d (fun y => SCPos0.posE G d y + (Fintype.card V : ℝ)⁻¹ + h y) x)

/-- `V = min(1, V₀ + 𝒮W)` for a nonnegative `W` chosen for the path (transport.md §2). -/
noncomputable def Vfun (h W : V → ℝ) (x : V) : ℝ := min 1 (V0 G d h x + Sop G d W x)

/-- `r_x = ⌈log_d(1/V(x))⌉`. -/
noncomputable def rIdx (d : ℕ) (v : ℝ) : ℕ := ⌈Real.logb d (1 / v)⌉₊

/-- The dyadic scale index: `R(x) = 2^{scIdx}` is `max{1, dyadic lower rounding of
c₀ log_d(1/V(x))}` (the rounding of zero is zero). -/
noncomputable def scIdx (d : ℕ) (c₀ v : ℝ) : ℕ := Nat.log 2 ⌊c₀ * Real.logb d (1 / v)⌋₊

/-- `A_R = {x ∈ A : R(x) = R}`, `R = 2^k`. -/
noncomputable def srcSet (c₀ : ℝ) (h W : V → ℝ) (A : Finset V) (k : ℕ) : Finset V :=
  A.filter (fun x => scIdx d c₀ (Vfun G d h W x) = k)

/-- Retained sources `A_R ∖ H_{1/R}` (`t_x ≤ 1/R`; R-7, G2 S5/S6). -/
noncomputable def retSet (K c₀ : ℝ) (h W : V → ℝ) (A : Finset V) (k : ℕ) : Finset V :=
  srcSet G d c₀ h W A k \ Hset G d K ((1 / 2 : ℝ) ^ k) A

/-- The (Q4) majorant at scale `R = 2^k` from the source set `S`, with `H = 1/(10 c₀)`:
`R^{-1} 1{V(z) ≤ d^{-HR}} Σ_{x ∈ S} Σ_{j ≤ BR} G_j(x,z)`. A weight `w_R` is of type (Q4) when
`w_R ≤ C · q4Maj … (srcSet … k) k`. -/
noncomputable def q4Maj (c₀ : ℝ) (B : ℕ) (h W : V → ℝ) (S : Finset V) (k : ℕ) (z : V) : ℝ :=
  ((2 : ℝ) ^ k)⁻¹ *
    (if Vfun G d h W z ≤ (d : ℝ) ^ (-((2 : ℝ) ^ k) / (10 * c₀)) then 1 else 0) *
      ∑ x ∈ S, ∑ j ∈ range (B * 2 ^ k + 1), greenLen G d j x z

/-- `z'` is within graph distance `m` of `z`. -/
def nearBy (m : ℕ) (z z' : V) : Prop := ∃ p : G.Walk z z', p.length ≤ m

/-! ## Objects of W-K Lemma 1 -/

/-- `mthVisit G d S m t v = Pr_v(the m-th visit of the padded walk to S happens at time t)`
(time 0 counts). -/
noncomputable def mthVisit (S : Finset V) : ℕ → ℕ → V → ℝ
  | m, 0, v => if v ∈ S ∧ m = 1 then 1 else 0
  | m, t + 1, v =>
      if v ∈ S then (if 2 ≤ m then ∑ y, SCGen.holdP0 G d v y * mthVisit S (m - 1) t y else 0)
      else ∑ y, SCGen.holdP0 G d v y * mthVisit S m t y

/-- `P_v(N_S ≥ m)` for the padded walk killed independently with probability `s/(1+s)` before
each transition (W-K §3.1 Step 1; survival to time `t` has probability `(1+s)^{-t}`). -/
noncomputable def killTail (s : ℝ) (S : Finset V) (m : ℕ) (v : V) : ℝ :=
  ∑' t : ℕ, ((1 + s)⁻¹) ^ t * mthVisit G d S m t v

/-- `W_{i,r} = Σ_h d^{-|h-i|} F_{h,16r}` with `F_{h,r} = b_r(X_h) + a_{h,r}` = `Walks.costF`
(W-K §3.1 Step 4). `P` is chronological. -/
noncomputable def wkW (P : List V) (i r : ℕ) : ℝ :=
  ∑ h : Fin P.length, ((d : ℝ)⁻¹) ^ (Int.natAbs ((h : ℤ) - i)) * costF G d P h (P.get h) (16 * r)

end defs

/-! ## Charges and their path sums (transport.md §2: "Its sum on `A` is a path cost up to addition
of one, by bounded potential and the ordered moment estimate for the remaining path after every
live prefix") -/

/-- A family of vertex charges: on every finite simple graph, a real function of vertices. -/
abbrev ChargeFam : Type 1 :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], V → ℝ

section charges

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

/-- **[CHG] Exponential moment of a charge with bounded Green potential** (the ordered-moment
argument of `Walks.walks15_walk`, with the charge `D + H` replaced by any `g ≥ 0` with
`Gg ≤ M`): `E[1_{t<T} exp(Σ_{v ∈ P_t} g(v)/(2M))] ≤ 2` from every vertex start. -/
theorem charge_pathCost (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {M : ℝ} (hM : 0 < M)
    (g : V → ℝ) (hg : ∀ v, 0 ≤ g v) (hGg : ∀ x, ∑ v, greenFn G d x v * g v ≤ M) (a : V)
    (t : ℕ) : vertE G d a t (fun l => Real.exp (1 / (2 * M) * pathSum g l)) ≤ 2 := by
  have hd1 : 1 ≤ d := by omega
  set θ : ℝ := 1 / (2 * M) with hθdef
  have hθ0 : 0 < θ := by positivity
  have hθM : θ * M = 1 / 2 := by rw [hθdef]; field_simp
  have hpath : ∀ l : List V, pathSum g l = prefCharge (fun σ => g (σ.headD a)) l :=
    fun l => (prefCharge_head g a l).symm
  have hMb : ∀ τ ∈ liveSet G a,
      ∑ l ∈ sufCls G a τ, liveWt d l * g (l.headD a) ≤ M * liveWt d τ := by
    intro τ hτ
    refine (rem_green hd1 a g hg hτ).trans ?_
    rw [mul_comm M]
    exact mul_le_mul_of_nonneg_left (hGg _) (liveWt_nonneg d τ)
  have hroot : stopE G d a (fun l => Real.exp (θ * pathSum g l)) ≤ 2 := by
    have h := om_list_root hd1 a _ (fun l => hg _) hMb hθ0.le (by rw [hθM]; norm_num)
    rw [hθM] at h
    simp only [hpath]
    linarith [show (1 : ℝ) / (1 - 1 / 2) = 2 by norm_num]
  have hmono : ∀ τ l : List V, τ <:+ l →
      Real.exp (θ * pathSum g τ) ≤ Real.exp (θ * pathSum g l) := by
    intro τ l hs
    rw [Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left (pathSum_mono hg hs) hθ0.le
  exact (vertE_le_stopE hd1 hdeg a t _ (fun _ => (Real.exp_pos _).le) hmono).trans hroot

/-- **[NBRS] Neighbour sums keep a bounded Green potential**: with the bubble bound `B`,
`Σ_v G(x,v) Σ_{y ∼ v} g(y) ≤ (d+1)(d+√B) Σ_y G(x,y) g(y)` (neighbour comparison
`SCGreen.nbr_green_le` and symmetry of `G`). -/
theorem green_nbrSum_le (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {B : ℝ}
    (hB : ∀ x, ∑ y, greenFn G d x y ^ 2 ≤ B) (g : V → ℝ) (hg : ∀ v, 0 ≤ g v) (x : V) :
    ∑ v, greenFn G d x v * ∑ y ∈ G.neighborFinset v, g y ≤
      ((d : ℝ) + 1) * ((d : ℝ) + Real.sqrt B) * ∑ y, greenFn G d x y * g y := by
  have hswap : ∑ v, greenFn G d x v * ∑ y ∈ G.neighborFinset v, g y =
      ∑ y, g y * ∑ v ∈ G.neighborFinset y, greenFn G d x v := by
    simp_rw [Finset.mul_sum]
    rw [SCGen.sum_nbr_swap G (fun v y => greenFn G d x v * g y)]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun v _ => ?_
    ring
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  have hcmp : ∀ v ∈ G.neighborFinset y,
      greenFn G d x v ≤ ((d : ℝ) + Real.sqrt B) * greenFn G d x y := by
    intro v hv
    rw [SimpleGraph.mem_neighborFinset] at hv
    rw [greenFn_symm G d x v, greenFn_symm G d x y]
    exact SCGreen.nbr_green_le hd hB hv.symm x
  have hsum : ∑ v ∈ G.neighborFinset y, greenFn G d x v ≤
      (G.neighborFinset y).card * (((d : ℝ) + Real.sqrt B) * greenFn G d x y) := by
    have := Finset.sum_le_sum hcmp
    simpa [Finset.sum_const, nsmul_eq_mul] using this
  have hcard : ((G.neighborFinset y).card : ℝ) ≤ (d : ℝ) + 1 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; exact_mod_cast hdeg y
  have hG0 : 0 ≤ greenFn G d x y := greenFn_nonneg G d x y
  have hc0 : 0 ≤ (d : ℝ) + Real.sqrt B := by positivity
  calc g y * ∑ v ∈ G.neighborFinset y, greenFn G d x v
      ≤ g y * ((G.neighborFinset y).card * (((d : ℝ) + Real.sqrt B) * greenFn G d x y)) :=
        mul_le_mul_of_nonneg_left hsum (hg y)
    _ ≤ g y * (((d : ℝ) + 1) * (((d : ℝ) + Real.sqrt B) * greenFn G d x y)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard (by positivity)) (hg y)
    _ = ((d : ℝ) + 1) * ((d : ℝ) + Real.sqrt B) * (greenFn G d x y * g y) := by ring

lemma sum_biUnion_le_of_nonneg {ι : Type*} [DecidableEq ι] (g : V → ℝ) (hg : ∀ v, 0 ≤ g v)
    (s : Finset ι) (t : ι → Finset V) :
    ∑ v ∈ s.biUnion t, g v ≤ ∑ i ∈ s, ∑ v ∈ t i, g v := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hu : ∑ v ∈ t a ∪ s.biUnion t, g v ≤ ∑ v ∈ t a, g v + ∑ v ∈ s.biUnion t, g v := by
      rw [← Finset.sum_union_inter]
      have : 0 ≤ ∑ v ∈ t a ∩ s.biUnion t, g v := Finset.sum_nonneg fun v _ => hg v
      linarith
    linarith

/-- **[SETA]** `Σ_{v ∈ P ∪ N(P)} g(v) ≤ Σ_{x ∈ P} (g(x) + Σ_{y ∼ x} g(y))` for a list without
repetitions and `g ≥ 0`. -/
theorem setA_sum_le (g : V → ℝ) (hg : ∀ v, 0 ≤ g v) {P : List V} (hP : P.Nodup) :
    ∑ v ∈ setA G P, g v ≤ pathSum (fun x => g x + ∑ y ∈ G.neighborFinset x, g y) P := by
  unfold setA
  have h1 : ∑ v ∈ P.toFinset ∪ P.toFinset.biUnion (fun x => G.neighborFinset x), g v ≤
      ∑ v ∈ P.toFinset, g v + ∑ v ∈ P.toFinset.biUnion (fun x => G.neighborFinset x), g v := by
    rw [← Finset.sum_union_inter]
    have : 0 ≤ ∑ v ∈ P.toFinset ∩ P.toFinset.biUnion (fun x => G.neighborFinset x), g v :=
      Finset.sum_nonneg fun v _ => hg v
    linarith
  have h2 : ∑ v ∈ P.toFinset.biUnion (fun x => G.neighborFinset x), g v ≤
      ∑ x ∈ P.toFinset, ∑ y ∈ G.neighborFinset x, g y :=
    sum_biUnion_le_of_nonneg g hg _ _
  have h3 : pathSum (fun x => g x + ∑ y ∈ G.neighborFinset x, g y) P =
      ∑ x ∈ P.toFinset, (g x + ∑ y ∈ G.neighborFinset x, g y) := by
    unfold pathSum
    rw [List.sum_toFinset _ hP]
  rw [h3, Finset.sum_add_distrib]
  linarith

end charges

end SCTransport
end CritFPTAS
