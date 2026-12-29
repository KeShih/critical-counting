import CritFPTAS.InterChain
import Mathlib.Analysis.Real.Sqrt

/-!
# `few_changes`, part 2: the value functions of the comparison chain and their decay

Abstract part of the Markov decomposition (`intersection.md` §4, (11)) on the ports
`PortI m d = Fin m × Fin (d - 1)` (position along `P` × external port), for any kernel `Rk`
(excursion from a departure port to an arrival port, recording factor `2/d` included) and any
vector `Ek` (excursion ending at an endpoint of `P`):

* `Rs s`: `Rk` restricted to the arrivals on the side `s` of the departure position;
* `Wv L τ`: the value at a recorded arrival when the comparisons `τ` remain (`L` the value after a
  visit to an endpoint, one budget level lower); `Dep`, `MkL`: values at a departure port and
  along a mark; `Lam b τ`: a common upper bound for budget `b` (number of endpoint visits still
  allowed, plus one);
* `mkOf_step`: the one-step recursion along a mark (continue along `P` or leave);
* `Wv_le_chain`: `Wv L (s :: τ) ≤ C R_s (Wv L τ) + 2 L τ` with `C = segC` (the segment kernel);
* `Wv_bound`, `Lam_bound`: with `γ τ = ψ₂^{pairs τ}`, `ψ₂² = 2d/(2d+1)`, the decay
  `Lam b τ ≤ M_b γ τ`, from `spectral_norm` for `R_s` (row plus column sums `≤ 1`).
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.FewCh

open CritFPTAS.InterSpectral Finset

/-- Ports: position along `P` × one of the `d - 1` external ports. -/
abbrev PortI (m d : ℕ) := Fin m × Fin (d - 1)

/-- Strict comparison of positions in the direction `s` (`true`: increasing). -/
def sgnOK (s : Bool) (i j : ℕ) : Prop := if s then i < j else j < i

instance (s : Bool) (i j : ℕ) : Decidable (sgnOK s i j) := by unfold sgnOK; split <;> infer_instance

theorem sgnOK_iff {s : Bool} {i j : ℕ} (h : i ≠ j) : sgnOK s i j ↔ decide (i < j) = s := by
  unfold sgnOK; cases s <;> simp <;> omega

theorem not_sgnOK_both (s : Bool) (i j : ℕ) : ¬ (sgnOK s i j ∧ sgnOK s j i) := by
  unfold sgnOK; cases s <;> simp <;> omega

noncomputable section Defs

variable {m d : ℕ} (Rk : PortI m d → PortI m d → ℝ) (Ek : PortI m d → ℝ)

/-- `R_s`: the excursion kernel restricted to arrivals strictly on side `s`. -/
def Rs (s : Bool) (y x : PortI m d) : ℝ := if sgnOK s y.1 x.1 then Rk y x else 0

/-- Value at a departure port: excursion to an arrival on side `s` (value `W` there) or to an
endpoint (value `l`). -/
def depOf (s : Bool) (W : PortI m d → ℝ) (l : ℝ) (y : PortI m d) : ℝ :=
  ∑ x, Rs Rk s y x * W x + Ek y * l

variable (m) in
/-- Sum of a port vector over the ports at position `j`. -/
def depSum {d : ℕ} (D : PortI m d → ℝ) (j : ℕ) : ℝ := if h : j < m then ∑ β, D (⟨j, h⟩, β) else 0

/-- Position after `t` steps in direction `dir`. -/
def mv (p : ℕ) (dir : Bool) (t : ℕ) : ℕ := if dir then p + t else p - t

variable (m) in
/-- Number of steps from position `p` to the endpoint of `P` in direction `dir`. -/
def tlen (p : ℕ) (dir : Bool) : ℕ := if dir then m - 1 - p else p

variable (m d) in
/-- Value along a mark at position `p` heading `dir`: leave at position `mv p dir t` through any
external port (weight `d^{-(t+1)}`), or reach the endpoint (weight `d^{-tlen}`, value `l`). -/
def mkOf (D : PortI m d → ℝ) (l : ℝ) (p : ℕ) (dir : Bool) : ℝ :=
  ∑ t ∈ range (tlen m p dir), ((d : ℝ)⁻¹) ^ (t + 1) * depSum m D (mv p dir t) +
    ((d : ℝ)⁻¹) ^ (tlen m p dir) * l

variable (m) in
/-- Internal positions. -/
def intPos (i : ℕ) : Prop := 0 < i ∧ i + 1 < m

instance (i : ℕ) : Decidable (intPos m i) := by unfold intPos; infer_instance

/-- Arrival values. -/
def Wv (L : List Bool → ℝ) : List Bool → PortI m d → ℝ
  | [] => fun _ => 1
  | s :: τ => fun x => if intPos m x.1 then
      (mkOf m d (depOf Rk Ek s (Wv L τ) (L τ)) (L τ) (x.1 + 1) true +
        mkOf m d (depOf Rk Ek s (Wv L τ) (L τ)) (L τ) (x.1 - 1) false) / 2 else 0

/-- Departure values. -/
def Dep (L : List Bool → ℝ) : List Bool → PortI m d → ℝ
  | [] => fun _ => 1
  | s :: τ => depOf Rk Ek s (Wv Rk Ek L τ) (L τ)

/-- Values along a mark. -/
def MkL (L : List Bool → ℝ) : List Bool → ℕ → Bool → ℝ
  | [], _, _ => 1
  | s :: τ, p, dir => mkOf m d (Dep Rk Ek L (s :: τ)) (L τ) p dir

/-- The common bound `Λ_b` (`b` = number of endpoint visits still allowed, plus one). -/
def Lam : ℕ → List Bool → ℝ
  | 0, _ => 0
  | _ + 1, [] => 1
  | b + 1, s :: τ => ∑ p ∈ range m, ∑ dir : Bool, MkL Rk Ek (Lam b) (s :: τ) p dir +
      Lam b (s :: τ) + Lam b τ

theorem Wv_cons (L : List Bool → ℝ) (s : Bool) (τ : List Bool) (x : PortI m d) :
    Wv Rk Ek L (s :: τ) x = if intPos m x.1 then
      (MkL Rk Ek L (s :: τ) (x.1 + 1) true + MkL Rk Ek L (s :: τ) (x.1 - 1) false) / 2 else 0 :=
  rfl

end Defs

section Basic

variable {m d : ℕ} {Rk : PortI m d → PortI m d → ℝ} {Ek : PortI m d → ℝ}
  (hR0 : ∀ y x, 0 ≤ Rk y x) (hE0 : ∀ y, 0 ≤ Ek y)
include hR0 hE0

theorem Rs_nonneg (s : Bool) (y x : PortI m d) : 0 ≤ Rs Rk s y x := by
  unfold Rs; split_ifs; exact hR0 y x; exact le_rfl

theorem depOf_nonneg {s : Bool} {W : PortI m d → ℝ} (hW : ∀ x, 0 ≤ W x) {l : ℝ} (hl : 0 ≤ l)
    (y : PortI m d) : 0 ≤ depOf Rk Ek s W l y :=
  add_nonneg (sum_nonneg fun x _ => mul_nonneg (Rs_nonneg hR0 hE0 s y x) (hW x))
    (mul_nonneg (hE0 y) hl)

omit hR0 hE0 in
theorem depSum_nonneg {D : PortI m d → ℝ} (hD : ∀ y, 0 ≤ D y) (j : ℕ) : 0 ≤ depSum m D j := by
  unfold depSum; split_ifs
  · exact sum_nonneg fun β _ => hD _
  · exact le_rfl

omit hR0 hE0 in
theorem mkOf_nonneg {D : PortI m d → ℝ} (hD : ∀ y, 0 ≤ D y) {l : ℝ} (hl : 0 ≤ l) (p : ℕ)
    (dir : Bool) : 0 ≤ mkOf m d D l p dir :=
  add_nonneg (sum_nonneg fun t _ => mul_nonneg (by positivity) (depSum_nonneg hD _))
    (mul_nonneg (by positivity) hl)

theorem Wv_nonneg {L : List Bool → ℝ} (hL : ∀ τ, 0 ≤ L τ) :
    ∀ (τ : List Bool) (x : PortI m d), 0 ≤ Wv Rk Ek L τ x
  | [], x => zero_le_one
  | s :: τ, x => by
    simp only [Wv]
    split_ifs
    · have hD := depOf_nonneg hR0 hE0 (s := s) (Wv_nonneg hL τ) (hL τ)
      exact div_nonneg (add_nonneg (mkOf_nonneg hD (hL τ) _ _) (mkOf_nonneg hD (hL τ) _ _))
        zero_le_two
    · exact le_rfl

theorem Dep_nonneg {L : List Bool → ℝ} (hL : ∀ τ, 0 ≤ L τ) :
    ∀ (τ : List Bool) (y : PortI m d), 0 ≤ Dep Rk Ek L τ y
  | [], y => zero_le_one
  | s :: τ, y => depOf_nonneg hR0 hE0 (Wv_nonneg hR0 hE0 hL τ) (hL τ) y

theorem MkL_nonneg {L : List Bool → ℝ} (hL : ∀ τ, 0 ≤ L τ) :
    ∀ (τ : List Bool) (p : ℕ) (dir : Bool), 0 ≤ MkL Rk Ek L τ p dir
  | [], p, dir => zero_le_one
  | s :: τ, p, dir => mkOf_nonneg (Dep_nonneg hR0 hE0 hL (s :: τ)) (hL τ) p dir

theorem Lam_nonneg : ∀ (b : ℕ) (τ : List Bool), 0 ≤ Lam Rk Ek b τ
  | 0, τ => le_rfl
  | b + 1, [] => zero_le_one
  | b + 1, s :: τ => by
    simp only [Lam]
    have := Lam_nonneg b (s :: τ)
    have := Lam_nonneg b τ
    have : 0 ≤ ∑ p ∈ range m, ∑ dir : Bool, MkL Rk Ek (Lam Rk Ek b) (s :: τ) p dir :=
      sum_nonneg fun p _ => sum_nonneg fun dir _ =>
        MkL_nonneg hR0 hE0 (Lam_nonneg b) (s :: τ) p dir
    linarith

omit hR0 hE0 in
theorem Lam_nil_le_one : ∀ b, Lam Rk Ek b [] ≤ 1
  | 0 => zero_le_one
  | b + 1 => le_rfl

omit hR0 hE0 in
theorem Lam_succ_nil (b : ℕ) : Lam Rk Ek (b + 1) [] = 1 := rfl

/-- `Λ_{b+1}` dominates the mark values with lower budget. -/
theorem MkL_le_Lam (b : ℕ) (τ : List Bool) {p : ℕ} (hp : p < m) (dir : Bool) :
    MkL Rk Ek (Lam Rk Ek b) τ p dir ≤ Lam Rk Ek (b + 1) τ := by
  cases τ with
  | nil => exact le_rfl
  | cons s τ =>
    simp only [Lam]
    have h1 : MkL Rk Ek (Lam Rk Ek b) (s :: τ) p dir ≤
        ∑ p ∈ range m, ∑ dir : Bool, MkL Rk Ek (Lam Rk Ek b) (s :: τ) p dir := by
      refine le_trans ?_ (single_le_sum (f := fun p => ∑ dir : Bool,
        MkL Rk Ek (Lam Rk Ek b) (s :: τ) p dir) (fun p _ => sum_nonneg fun dir _ =>
          MkL_nonneg hR0 hE0 (Lam_nonneg hR0 hE0 b) _ _ _) (mem_range.2 hp))
      exact single_le_sum (f := fun dir => MkL Rk Ek (Lam Rk Ek b) (s :: τ) p dir)
        (fun dir _ => MkL_nonneg hR0 hE0 (Lam_nonneg hR0 hE0 b) _ _ _) (mem_univ dir)
    have := Lam_nonneg hR0 hE0 b (s :: τ)
    have := Lam_nonneg hR0 hE0 b τ
    linarith

theorem Lam_le_succ (b : ℕ) (τ : List Bool) : Lam Rk Ek b τ ≤ Lam Rk Ek (b + 1) τ := by
  cases τ with
  | nil => exact Lam_nil_le_one b
  | cons s τ =>
    simp only [Lam]
    have : 0 ≤ ∑ p ∈ range m, ∑ dir : Bool, MkL Rk Ek (Lam Rk Ek b) (s :: τ) p dir :=
      sum_nonneg fun p _ => sum_nonneg fun dir _ =>
        MkL_nonneg hR0 hE0 (Lam_nonneg hR0 hE0 b) (s :: τ) p dir
    have := Lam_nonneg hR0 hE0 b τ
    linarith

theorem Lam_tail_le_succ (b : ℕ) (τ : List Bool) : Lam Rk Ek b τ.tail ≤ Lam Rk Ek (b + 1) τ := by
  cases τ with
  | nil => exact Lam_nil_le_one b
  | cons s τ =>
    simp only [Lam, List.tail_cons]
    have : 0 ≤ ∑ p ∈ range m, ∑ dir : Bool, MkL Rk Ek (Lam Rk Ek b) (s :: τ) p dir :=
      sum_nonneg fun p _ => sum_nonneg fun dir _ =>
        MkL_nonneg hR0 hE0 (Lam_nonneg hR0 hE0 b) (s :: τ) p dir
    have := Lam_nonneg hR0 hE0 b (s :: τ)
    linarith

theorem Lam_mono {b b' : ℕ} (h : b ≤ b') (τ : List Bool) : Lam Rk Ek b τ ≤ Lam Rk Ek b' τ := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (Lam_le_succ hR0 hE0 _ τ)

end Basic

section Steps

variable {m d : ℕ}

theorem tlen_pos {p : ℕ} (hp : intPos m p) (dir : Bool) : 1 ≤ tlen m p dir := by
  unfold tlen intPos at *; cases dir <;> simp <;> omega

theorem tlen_mv {p : ℕ} (hp : intPos m p) (dir : Bool) :
    tlen m (mv p dir 1) dir = tlen m p dir - 1 := by
  unfold tlen mv intPos at *; cases dir <;> simp <;> omega

theorem mv_mv (p : ℕ) (dir : Bool) (t : ℕ) : mv (mv p dir 1) dir t = mv p dir (t + 1) := by
  unfold mv; cases dir <;> simp <;> omega

/-- **One step along a mark**: leave at the current position or continue. -/
theorem mkOf_step (hd : 1 ≤ d) (D : PortI m d → ℝ) (l : ℝ) {p : ℕ} (hp : intPos m p)
    (dir : Bool) :
    (d : ℝ) * mkOf m d D l p dir = depSum m D p + mkOf m d D l (mv p dir 1) dir := by
  have hT := tlen_pos hp dir
  have hT' := tlen_mv hp dir
  unfold mkOf
  obtain ⟨T, hTe⟩ : ∃ T, tlen m p dir = T + 1 := ⟨tlen m p dir - 1, by omega⟩
  rw [hTe, hT', hTe, Nat.add_sub_cancel, sum_range_succ']
  have hdpos : (d : ℝ) ≠ 0 := by have : (1 : ℝ) ≤ d := by exact_mod_cast hd
                                 linarith
  have hm0 : mv p dir 0 = p := by unfold mv; cases dir <;> simp
  simp_rw [mv_mv, hm0]
  rw [mul_add, mul_add, mul_sum]
  have e1 : ∀ t, (d : ℝ) * (((d : ℝ)⁻¹) ^ (t + 1 + 1) * depSum m D (mv p dir (t + 1))) =
      ((d : ℝ)⁻¹) ^ (t + 1) * depSum m D (mv p dir (t + 1)) := by
    intro t; rw [pow_succ]; field_simp
  simp_rw [e1]
  have e2 : (d : ℝ) * (((d : ℝ)⁻¹) ^ (0 + 1) * depSum m D p) = depSum m D p := by
    rw [zero_add, pow_one, ← mul_assoc, mul_inv_cancel₀ hdpos, one_mul]
  have e3 : (d : ℝ) * (((d : ℝ)⁻¹) ^ (T + 1) * l) = ((d : ℝ)⁻¹) ^ T * l := by
    rw [pow_succ]; field_simp
  rw [e2, e3]; ring

/-- At the endpoint (no steps left) the mark value is the endpoint value. -/
theorem mkOf_end (D : PortI m d → ℝ) (l : ℝ) {p : ℕ} {dir : Bool} (h : tlen m p dir = 0) :
    mkOf m d D l p dir = l := by
  unfold mkOf; rw [h]; simp

end Steps

/-! ### Euclidean norms -/

section Norms

variable {ι : Type*} [Fintype ι]

/-- The Euclidean norm `√⟨v, v⟩`. -/
noncomputable def nrm (v : ι → ℝ) : ℝ := Real.sqrt (ip v v)

theorem nrm_nonneg (v : ι → ℝ) : 0 ≤ nrm v := Real.sqrt_nonneg _

theorem nrm_sq (v : ι → ℝ) : nrm v ^ 2 = ip v v := Real.sq_sqrt (ip_self_nonneg v)

theorem nrm_le_of_ip_le {x : ι → ℝ} {c : ℝ} (h : ip x x ≤ c ^ 2) (hc : 0 ≤ c) : nrm x ≤ c := by
  unfold nrm
  calc Real.sqrt (ip x x) ≤ Real.sqrt (c ^ 2) := Real.sqrt_le_sqrt h
    _ = c := Real.sqrt_sq hc

theorem ip_le_nrm_mul (x y : ι → ℝ) : ip x y ≤ nrm x * nrm y := by
  have h := sum_mul_sq_le_sq_mul_sq univ x y
  have h' : ip x y ^ 2 ≤ (nrm x * nrm y) ^ 2 := by
    rw [mul_pow, nrm_sq, nrm_sq]
    unfold ip
    simpa [sq] using h
  have h1 := nrm_nonneg x
  have h2 := nrm_nonneg y
  have h3 : 0 ≤ nrm x * nrm y := mul_nonneg h1 h2
  by_contra hc
  push Not at hc
  nlinarith

theorem nrm_add_le (x y : ι → ℝ) : nrm (fun i => x i + y i) ≤ nrm x + nrm y := by
  apply nrm_le_of_ip_le _ (add_nonneg (nrm_nonneg x) (nrm_nonneg y))
  have hxy := ip_le_nrm_mul x y
  have e : ip (fun i => x i + y i) (fun i => x i + y i) = ip x x + 2 * ip x y + ip y y := by
    simp only [ip]
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [e, ← nrm_sq x, ← nrm_sq y]
  nlinarith

theorem nrm_mono {x y : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (hxy : ∀ i, x i ≤ y i) : nrm x ≤ nrm y := by
  unfold nrm
  apply Real.sqrt_le_sqrt
  unfold ip
  exact sum_le_sum fun i _ => mul_le_mul (hxy i) (hxy i) (hx i) ((hx i).trans (hxy i))

theorem nrm_const {a : ℝ} (ha : 0 ≤ a) :
    nrm (fun _ : ι => a) = a * Real.sqrt (Fintype.card ι) := by
  unfold nrm ip
  rw [sum_const, card_univ, nsmul_eq_mul, Real.sqrt_mul' _ (mul_self_nonneg a),
    Real.sqrt_mul_self ha, mul_comm]

theorem le_nrm (x : ι → ℝ) (i : ι) : x i ≤ nrm x := by
  unfold nrm
  calc x i ≤ |x i| := le_abs_self _
    _ = Real.sqrt (x i * x i) := (Real.sqrt_mul_self_eq_abs _).symm
    _ ≤ Real.sqrt (ip x x) := Real.sqrt_le_sqrt
        (single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg _) (mem_univ i))

theorem sum_le_nrm (x : ι → ℝ) : ∑ i, x i ≤ Real.sqrt (Fintype.card ι) * nrm x := by
  have h := ip_le_nrm_mul (fun _ => (1 : ℝ)) x
  rw [nrm_const zero_le_one, one_mul] at h
  unfold ip at h
  simpa using h

/-- Pointwise `X ≤ Y + a` gives `‖X‖ ≤ ‖Y‖ + a √|ι|`. -/
theorem nrm_le_add_const {X Y : ι → ℝ} {a : ℝ} (hX : ∀ i, 0 ≤ X i) (ha : 0 ≤ a)
    (h : ∀ i, X i ≤ Y i + a) : nrm X ≤ nrm Y + a * Real.sqrt (Fintype.card ι) := by
  calc nrm X ≤ nrm (fun i => Y i + a) := nrm_mono hX h
    _ ≤ nrm Y + nrm (fun _ : ι => a) := nrm_add_le Y (fun _ => a)
    _ = nrm Y + a * Real.sqrt (Fintype.card ι) := by rw [nrm_const ha]

theorem nrm_app_le (A : ι → ι → ℝ) (h0 : ∀ i j, 0 ≤ A i j) (hrow : ∀ i, ∑ j, A i j ≤ 1)
    (hcol : ∀ j, ∑ i, A i j ≤ 1) (v : ι → ℝ) : nrm (app A v) ≤ nrm v := by
  unfold nrm
  exact Real.sqrt_le_sqrt (norm_app_le A h0 hrow hcol v)

theorem app_nonneg' {A : ι → ι → ℝ} (h0 : ∀ i j, 0 ≤ A i j) {v : ι → ℝ} (hv : ∀ j, 0 ≤ v j)
    (i : ι) : 0 ≤ app A v i :=
  sum_nonneg fun j _ => mul_nonneg (h0 i j) (hv j)

theorem app_mono {A : ι → ι → ℝ} (h0 : ∀ i j, 0 ≤ A i j) {v w : ι → ℝ} (h : ∀ j, v j ≤ w j)
    (i : ι) : app A v i ≤ app A w i :=
  sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (h0 i j)

theorem app_add_const (A : ι → ι → ℝ) (v : ι → ℝ) (a : ℝ) (i : ι) :
    app A (fun j => v j + a) i = app A v i + a * ∑ j, A i j := by
  unfold app
  rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by ring

theorem app_le_const {A : ι → ι → ℝ} (h0 : ∀ i j, 0 ≤ A i j) {i : ι} (hrow : ∑ j, A i j ≤ 1)
    {v : ι → ℝ} {a : ℝ} (ha : 0 ≤ a) (hv : ∀ j, v j ≤ a) : app A v i ≤ a := by
  unfold app
  calc ∑ j, A i j * v j ≤ ∑ j, A i j * a := sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hv j) (h0 i j)
    _ = (∑ j, A i j) * a := by rw [sum_mul]
    _ ≤ 1 * a := mul_le_mul_of_nonneg_right hrow ha
    _ = a := one_mul a

end Norms

/-! ### Pairs of equal consecutive signs -/

theorem pairs_cons_bounds : ∀ (τ : List Bool) (s : Bool),
    pairs τ ≤ pairs (s :: τ) ∧ pairs (s :: τ) ≤ pairs τ + 1
  | [], s => by simp [pairs]
  | t :: τ, s => by
    have ih := pairs_cons_bounds τ t
    by_cases h : s = t
    · subst h; simp only [pairs, if_true]; omega
    · simp only [pairs, h, if_false]; omega

/-! ### The chain inequality -/

section Chain

variable {m d : ℕ} {Rk : PortI m d → PortI m d → ℝ} {Ek : PortI m d → ℝ}
  (hR0 : ∀ y x, 0 ≤ Rk y x) (hRs : ∀ y x, Rk y x = Rk x y)
  (hRrow : ∀ y, ∑ x, Rk y x + Ek y ≤ 1) (hE0 : ∀ y, 0 ≤ Ek y)
include hR0 hRrow hE0

theorem Rk_row_le (y : PortI m d) : ∑ x, Rk y x ≤ 1 := by
  have := hRrow y; have := hE0 y; linarith

theorem Ek_le_one (y : PortI m d) : Ek y ≤ 1 := by
  have := hRrow y
  have : 0 ≤ ∑ x, Rk y x := sum_nonneg fun x _ => hR0 y x
  linarith

include hRs in
theorem Rs_row_col (s : Bool) (y : PortI m d) : ∑ x, Rs Rk s y x + ∑ x, Rs Rk s x y ≤ 1 := by
  refine le_trans ?_ (Rk_row_le hR0 hRrow hE0 y)
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  unfold Rs
  rw [hRs x y]
  have := hR0 y x
  have hn := not_sgnOK_both s y.1 x.1
  split_ifs with h1 h2 h2
  · exact absurd ⟨h1, h2⟩ hn
  · linarith
  · linarith
  · linarith

include hRs in
theorem Rs_row (s : Bool) (y : PortI m d) : ∑ x, Rs Rk s y x ≤ 1 := by
  have := Rs_row_col hR0 hRs hRrow hE0 s y
  have : 0 ≤ ∑ x, Rs Rk s x y := sum_nonneg fun x _ => Rs_nonneg hR0 hE0 s x y
  linarith

include hRs in
theorem Rs_col (s : Bool) (y : PortI m d) : ∑ x, Rs Rk s x y ≤ 1 := by
  have := Rs_row_col hR0 hRs hRrow hE0 s y
  have : 0 ≤ ∑ x, Rs Rk s y x := sum_nonneg fun x _ => Rs_nonneg hR0 hE0 s y x
  linarith

omit hR0 hRrow hE0 in
/-- `2 (C D)(x) = Σ_{j ≠ x.1} d^{-|x.1 - j|} depSum D j`. -/
theorem two_app_segC (D : PortI m d → ℝ) (x : PortI m d) :
    2 * app (segC d m (d - 1)) D x = ∑ j ∈ range m,
      (if j = (x.1 : ℕ) then 0 else ((d : ℝ)⁻¹) ^ pdist x.1 j * depSum m D j) := by
  rw [← Fin.sum_univ_eq_sum_range (fun j => if j = (x.1 : ℕ) then 0 else
    ((d : ℝ)⁻¹) ^ pdist x.1 j * depSum m D j) m]
  unfold app
  rw [Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have hdep : depSum m D j = ∑ β, D (j, β) := by unfold depSum; rw [dif_pos j.isLt]
  rw [hdep]
  unfold segC
  by_cases h : x.1 = j
  · subst h; simp
  · have h' : (j : ℕ) ≠ (x.1 : ℕ) := fun e => h (Fin.ext e.symm)
    simp only [if_neg h, if_neg h', mul_sum]
    exact sum_congr rfl fun β _ => by ring

omit hR0 hRrow hE0 in
theorem fwd_bwd_le (g : ℕ → ℝ) (hg : ∀ j, 0 ≤ g j) (i m A B : ℕ) (hA : i + 1 + A ≤ m)
    (hB : B ≤ i) :
    ∑ t ∈ range A, g (i + 1 + t) + ∑ t ∈ range B, g (i - 1 - t) ≤
      ∑ j ∈ range m, (if j = i then 0 else g j) := by
  have h1 : ∑ t ∈ range A, g (i + 1 + t) = ∑ j ∈ (range A).image (fun t => i + 1 + t), g j :=
    (sum_image (fun a _ b _ h => by omega)).symm
  have h2 : ∑ t ∈ range B, g (i - 1 - t) = ∑ j ∈ (range B).image (fun t => i - 1 - t), g j :=
    (sum_image (fun a ha b hb h => by
      simp only [coe_range, Set.mem_Iio] at ha hb; omega)).symm
  have hdisj : Disjoint ((range A).image (fun t => i + 1 + t))
      ((range B).image (fun t => i - 1 - t)) := by
    rw [disjoint_left]
    intro j hj hj'
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hj
    obtain ⟨t', ht', he⟩ := mem_image.1 hj'
    rw [mem_range] at ht ht'
    omega
  rw [h1, h2, ← sum_union hdisj]
  have hsub : (range A).image (fun t => i + 1 + t) ∪ (range B).image (fun t => i - 1 - t) ⊆
      range m := by
    intro j hj
    rcases mem_union.1 hj with hj | hj
    · obtain ⟨t, ht, rfl⟩ := mem_image.1 hj; rw [mem_range] at ht ⊢; omega
    · obtain ⟨t, ht, rfl⟩ := mem_image.1 hj; rw [mem_range] at ht ⊢; omega
  have hni : ∀ j ∈ (range A).image (fun t => i + 1 + t) ∪ (range B).image (fun t => i - 1 - t),
      j ≠ i := by
    intro j hj
    rcases mem_union.1 hj with hj | hj
    · obtain ⟨t, ht, rfl⟩ := mem_image.1 hj; omega
    · obtain ⟨t, ht, rfl⟩ := mem_image.1 hj; rw [mem_range] at ht; omega
  calc ∑ j ∈ (range A).image (fun t => i + 1 + t) ∪ (range B).image (fun t => i - 1 - t), g j
      = ∑ j ∈ (range A).image (fun t => i + 1 + t) ∪ (range B).image (fun t => i - 1 - t),
          (if j = i then 0 else g j) := sum_congr rfl fun j hj => by rw [if_neg (hni j hj)]
    _ ≤ ∑ j ∈ range m, (if j = i then 0 else g j) :=
        sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => by
          split_ifs; exact le_rfl; exact hg j

/-- **The chain inequality**: `W(s :: τ) ≤ C R_s W(τ) + 2 L(τ)`. -/
theorem Wv_le_chain (hd : 2 ≤ d) {L : List Bool → ℝ} (hL : ∀ τ, 0 ≤ L τ) (s : Bool)
    (τ : List Bool) (x : PortI m d) :
    Wv Rk Ek L (s :: τ) x ≤ app (segC d m (d - 1)) (app (Rs Rk s) (Wv Rk Ek L τ)) x + 2 * L τ := by
  set W := Wv Rk Ek L τ with hWdef
  set D := depOf Rk Ek s W (L τ) with hDdef
  have hW0 : ∀ x, 0 ≤ W x := Wv_nonneg hR0 hE0 hL τ
  have hD0 : ∀ y, 0 ≤ D y := depOf_nonneg hR0 hE0 hW0 (hL τ)
  have hRW0 : ∀ y, 0 ≤ app (Rs Rk s) W y := app_nonneg' (Rs_nonneg hR0 hE0 s) hW0
  have hC0 : 0 ≤ app (segC d m (d - 1)) (app (Rs Rk s) W) x :=
    app_nonneg' (segC_nonneg d m (d - 1)) hRW0 x
  have hLt := hL τ
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hr0 : (0 : ℝ) ≤ (d : ℝ)⁻¹ := by positivity
  have hr1 : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  show (if intPos m x.1 then (mkOf m d D (L τ) ((x.1 : ℕ) + 1) true +
      mkOf m d D (L τ) ((x.1 : ℕ) - 1) false) / 2 else 0) ≤ _
  split_ifs with hx
  · obtain ⟨hx0, hx1⟩ := hx
    have hf : mkOf m d D (L τ) ((x.1 : ℕ) + 1) true = ∑ t ∈ range (m - 1 - ((x.1 : ℕ) + 1)),
        ((d : ℝ)⁻¹) ^ (t + 1) * depSum m D ((x.1 : ℕ) + 1 + t) +
          ((d : ℝ)⁻¹) ^ (m - 1 - ((x.1 : ℕ) + 1)) * L τ := by
      simp [mkOf, tlen, mv]
    have hb : mkOf m d D (L τ) ((x.1 : ℕ) - 1) false = ∑ t ∈ range ((x.1 : ℕ) - 1),
        ((d : ℝ)⁻¹) ^ (t + 1) * depSum m D ((x.1 : ℕ) - 1 - t) + ((d : ℝ)⁻¹) ^ ((x.1 : ℕ) - 1) * L τ := by
      simp [mkOf, tlen, mv]
    set g : ℕ → ℝ := fun j => ((d : ℝ)⁻¹) ^ pdist x.1 j * depSum m D j with hgdef
    have hg0 : ∀ j, 0 ≤ g j := fun j => mul_nonneg (pow_nonneg hr0 _) (depSum_nonneg hD0 j)
    have key := fwd_bwd_le g hg0 (x.1 : ℕ) m (m - 1 - ((x.1 : ℕ) + 1)) ((x.1 : ℕ) - 1) (by omega) (by omega)
    have ef : ∀ t, ((d : ℝ)⁻¹) ^ (t + 1) * depSum m D ((x.1 : ℕ) + 1 + t) = g ((x.1 : ℕ) + 1 + t) := by
      intro t; simp only [hgdef]; congr 2; unfold pdist; split_ifs <;> omega
    have eb : ∀ t ∈ range ((x.1 : ℕ) - 1), ((d : ℝ)⁻¹) ^ (t + 1) * depSum m D ((x.1 : ℕ) - 1 - t) =
        g ((x.1 : ℕ) - 1 - t) := by
      intro t ht; rw [mem_range] at ht
      simp only [hgdef]; congr 2; unfold pdist; split_ifs <;> omega
    have hseg := two_app_segC D x
    have hcongr : ∑ j ∈ range m, (if j = (x.1 : ℕ) then 0 else g j) =
        ∑ j ∈ range m, (if j = (x.1 : ℕ) then 0 else ((d : ℝ)⁻¹) ^ pdist x.1 j * depSum m D j) :=
      rfl
    have hsum : ∑ t ∈ range (m - 1 - ((x.1 : ℕ) + 1)), ((d : ℝ)⁻¹) ^ (t + 1) * depSum m D ((x.1 : ℕ) + 1 + t) +
        ∑ t ∈ range ((x.1 : ℕ) - 1), ((d : ℝ)⁻¹) ^ (t + 1) * depSum m D ((x.1 : ℕ) - 1 - t) ≤
        2 * app (segC d m (d - 1)) D x := by
      rw [sum_congr rfl fun t _ => ef t, sum_congr rfl eb, hseg, ← hcongr]
      exact key
    -- the endpoint terms
    have he1 : ((d : ℝ)⁻¹) ^ (m - 1 - ((x.1 : ℕ) + 1)) * L τ ≤ L τ :=
      mul_le_of_le_one_left hLt (pow_le_one₀ hr0 hr1)
    have he2 : ((d : ℝ)⁻¹) ^ ((x.1 : ℕ) - 1) * L τ ≤ L τ :=
      mul_le_of_le_one_left hLt (pow_le_one₀ hr0 hr1)
    -- `C D ≤ C R_s W + L`
    have hCD : app (segC d m (d - 1)) D x ≤ app (segC d m (d - 1)) (app (Rs Rk s) W) x + L τ := by
      have e : D = fun y => app (Rs Rk s) W y + Ek y * L τ := rfl
      have h1 : app (segC d m (d - 1)) D x = app (segC d m (d - 1)) (app (Rs Rk s) W) x +
          app (segC d m (d - 1)) (fun y => Ek y * L τ) x := by
        rw [e]; unfold app; rw [← sum_add_distrib]; exact sum_congr rfl fun y _ => by ring
      have h2 : app (segC d m (d - 1)) (fun y => Ek y * L τ) x ≤ L τ :=
        app_le_const (segC_nonneg d m (d - 1)) (segC_row d m (d - 1) hd le_rfl x) hLt
          fun y => mul_le_of_le_one_left hLt (Ek_le_one hR0 hRrow hE0 y)
      linarith
    rw [hf, hb]
    linarith
  · linarith

end Chain

/-! ### Decay of the values -/

/-- `ψ₂ = (2d/(2d+1))^{1/2}`: the contraction factor of `R_s C R_s`. -/
noncomputable def psi2 (d : ℕ) : ℝ := Real.sqrt (2 * d / (2 * d + 1))

theorem psi2_pos {d : ℕ} (hd : 1 ≤ d) : 0 < psi2 d := by
  unfold psi2
  have : (1 : ℝ) ≤ d := by exact_mod_cast hd
  exact Real.sqrt_pos.2 (by positivity)

theorem psi2_le_one (d : ℕ) : psi2 d ≤ 1 := by
  unfold psi2
  rw [Real.sqrt_le_one]
  have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  rw [div_le_one (by linarith)]; linarith

theorem psi2_sq (d : ℕ) : psi2 d ^ 2 = 2 * d / (2 * d + 1) := by
  unfold psi2
  have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  exact Real.sq_sqrt (by positivity)

theorem pow_pairs_cons_le {ψ : ℝ} (h0 : 0 ≤ ψ) (h1 : ψ ≤ 1) (s : Bool) (τ : List Bool) :
    ψ ^ pairs (s :: τ) ≤ ψ ^ pairs τ :=
  pow_le_pow_of_le_one h0 h1 (pairs_cons_bounds τ s).1

theorem pow_pairs_le_cons {ψ : ℝ} (h0 : 0 ≤ ψ) (h1 : ψ ≤ 1) (s : Bool) (τ : List Bool) :
    ψ * ψ ^ pairs τ ≤ ψ ^ pairs (s :: τ) := by
  rw [← pow_succ']
  exact pow_le_pow_of_le_one h0 h1 (by have := (pairs_cons_bounds τ s).2; omega)

section Decay

variable {m d : ℕ} {Rk : PortI m d → PortI m d → ℝ} {Ek : PortI m d → ℝ}
  (hR0 : ∀ y x, 0 ≤ Rk y x) (hRs : ∀ y x, Rk y x = Rk x y)
  (hRrow : ∀ y, ∑ x, Rk y x + Ek y ≤ 1) (hE0 : ∀ y, 0 ≤ Ek y) (hd : 2 ≤ d)
include hR0 hRs hRrow hE0 hd

omit hR0 hRs hRrow hE0 in
theorem segC_col (y : PortI m d) : ∑ x, segC d m (d - 1) x y ≤ 1 := by
  have := segC_row d m (d - 1) hd le_rfl y
  simpa [segC_symm d m (d - 1) _ y] using this

omit hR0 hRs hRrow hE0 in
theorem nrm_C_le (v : PortI m d → ℝ) : nrm (app (segC d m (d - 1)) v) ≤ nrm v :=
  nrm_app_le _ (segC_nonneg d m (d - 1)) (segC_row d m (d - 1) hd le_rfl) (segC_col hd) v

theorem nrm_Rs_le (s : Bool) (v : PortI m d → ℝ) : nrm (app (Rs Rk s) v) ≤ nrm v :=
  nrm_app_le _ (Rs_nonneg hR0 hE0 s) (Rs_row hR0 hRs hRrow hE0 s) (Rs_col hR0 hRs hRrow hE0 s) v

/-- **The spectral contraction**: `‖R_s C R_s v‖ ≤ ψ₂ ‖v‖`. -/
theorem nrm_RCR_le (s : Bool) (v : PortI m d → ℝ) :
    nrm (app (Rs Rk s) (app (segC d m (d - 1)) (app (Rs Rk s) v))) ≤ psi2 d * nrm v := by
  have h := spectral_norm d m hd (Rs Rk s) (Rs_nonneg hR0 hE0 s)
    (Rs_row_col hR0 hRs hRrow hE0 s) v
  apply nrm_le_of_ip_le _ (mul_nonneg (psi2_pos (by omega)).le (nrm_nonneg v))
  rw [mul_pow, psi2_sq, nrm_sq]
  have hdR : (0 : ℝ) < 2 * d + 1 := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hdR]
  linarith

omit hR0 hRs hRrow hE0 hd in
theorem app_shift_le (A : PortI m d → PortI m d → ℝ) (h0 : ∀ i j, 0 ≤ A i j)
    (hrow : ∀ i, ∑ j, A i j ≤ 1) (f : PortI m d → ℝ) {a : ℝ} (ha : 0 ≤ a) (i : PortI m d) :
    app A (fun j => f j + a) i ≤ app A f i + a := by
  rw [app_add_const]
  have := hrow i
  nlinarith

theorem Wv_one_step {L : List Bool → ℝ} (hL : ∀ τ, 0 ≤ L τ) (s : Bool) (τ : List Bool) :
    nrm (Wv Rk Ek L (s :: τ)) ≤ nrm (Wv Rk Ek L τ) +
      2 * L τ * Real.sqrt (Fintype.card (PortI m d)) := by
  have h := nrm_le_add_const (Wv_nonneg hR0 hE0 hL (s :: τ)) (by linarith [hL τ])
    (Wv_le_chain hR0 hRrow hE0 hd hL s τ)
  refine h.trans (add_le_add ?_ le_rfl)
  exact (nrm_C_le hd _).trans (nrm_Rs_le hR0 hRs hRrow hE0 hd s _)

theorem Wv_two_step {L : List Bool → ℝ} (hL : ∀ τ, 0 ≤ L τ) (s : Bool) (τ : List Bool) :
    nrm (Wv Rk Ek L (s :: s :: τ)) ≤ psi2 d * nrm (Wv Rk Ek L τ) +
      (2 * L τ + 2 * L (s :: τ)) * Real.sqrt (Fintype.card (PortI m d)) := by
  set C := segC d m (d - 1)
  set W := Wv Rk Ek L τ
  have hC0 := segC_nonneg d m (d - 1)
  have hCr := segC_row d m (d - 1) hd le_rfl
  have hRs0 := Rs_nonneg hR0 hE0 (Rk := Rk) s
  have hRsr := Rs_row hR0 hRs hRrow hE0 s
  have hLa := hL τ
  have hLb := hL (s :: τ)
  have hpt : ∀ x, Wv Rk Ek L (s :: s :: τ) x ≤
      app C (app (Rs Rk s) (app C (app (Rs Rk s) W))) x + (2 * L τ + 2 * L (s :: τ)) := by
    intro x
    refine (Wv_le_chain hR0 hRrow hE0 hd hL s (s :: τ) x).trans ?_
    have h1 : ∀ y, app (Rs Rk s) (Wv Rk Ek L (s :: τ)) y ≤
        app (Rs Rk s) (app C (app (Rs Rk s) W)) y + 2 * L τ := by
      intro y
      refine (app_mono hRs0 (Wv_le_chain hR0 hRrow hE0 hd hL s τ) y).trans ?_
      exact app_shift_le _ hRs0 hRsr _ (by linarith) y
    have h2 := (app_mono hC0 h1 x).trans (app_shift_le _ hC0 hCr _ (by linarith) x)
    linarith
  have h := nrm_le_add_const (Wv_nonneg hR0 hE0 hL _) (by linarith) hpt
  refine h.trans (add_le_add ?_ le_rfl)
  exact (nrm_C_le hd _).trans (nrm_RCR_le hR0 hRs hRrow hE0 hd s W)

/-- **Decay of the arrival values.** -/
theorem Wv_bound {L : List Bool → ℝ} (hL : ∀ τ, 0 ≤ L τ) (T : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hLb : ∀ τ : List Bool, τ.length ≤ T → L τ ≤ M * psi2 d ^ pairs τ) :
    ∀ τ : List Bool, τ.length ≤ T → nrm (Wv Rk Ek L τ) ≤
      Real.sqrt (Fintype.card (PortI m d)) * (1 + 2 / psi2 d * M * τ.length) * psi2 d ^ pairs τ
  | [], _ => by
    have : Wv Rk Ek L [] = fun _ => 1 := rfl
    rw [this, nrm_const zero_le_one]; simp [pairs]
  | [s], h => by
    have hψ := psi2_pos (d := d) (by omega)
    have hψ1 := psi2_le_one d
    have h1 := Wv_one_step hR0 hRs hRrow hE0 hd hL s []
    have h0 : Wv Rk Ek L [] = fun _ => 1 := rfl
    rw [h0, nrm_const zero_le_one] at h1
    have hLn := hLb [] (by simp)
    simp only [pairs, pow_zero, mul_one] at hLn
    have hsq := Real.sqrt_nonneg (Fintype.card (PortI m d) : ℝ)
    have hc : 2 ≤ 2 / psi2 d := by rw [le_div_iff₀ hψ]; linarith
    simp only [pairs, pow_zero, mul_one, List.length_singleton, Nat.cast_one]
    have h2 : 2 * L [] ≤ 2 / psi2 d * M := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left h2 hsq
    nlinarith
  | s :: s' :: τ, h => by
    have hψ := psi2_pos (d := d) (by omega)
    have hψ1 := psi2_le_one d
    have hsq := Real.sqrt_nonneg (Fintype.card (PortI m d) : ℝ)
    set sq := Real.sqrt (Fintype.card (PortI m d) : ℝ)
    set c := 2 / psi2 d with hcdef
    have hc : 2 ≤ c := by rw [hcdef, le_div_iff₀ hψ]; linarith
    have hcψ : c * psi2 d = 2 := by rw [hcdef]; field_simp
    simp only [List.length_cons] at h ⊢
    by_cases hss : s = s'
    · subst hss
      have ih := Wv_bound hL T hM hLb τ (by omega)
      have h2 := Wv_two_step hR0 hRs hRrow hE0 hd hL s τ
      have hL1 := hLb τ (by omega)
      have hL2 := hLb (s :: τ) (by simp; omega)
      have hγ := pow_pairs_cons_le hψ.le hψ1 s τ
      have hγ0 : 0 ≤ psi2 d ^ pairs τ := pow_nonneg hψ.le _
      have hp : pairs (s :: s :: τ) = pairs τ + 1 := by simp [pairs]; omega
      rw [hp, pow_succ]
      have hlen : (0 : ℝ) ≤ τ.length := Nat.cast_nonneg _
      have hL2' : L (s :: τ) ≤ M * psi2 d ^ pairs τ :=
        hL2.trans (mul_le_mul_of_nonneg_left hγ hM)
      calc nrm (Wv Rk Ek L (s :: s :: τ))
          ≤ psi2 d * nrm (Wv Rk Ek L τ) + (2 * L τ + 2 * L (s :: τ)) * sq := h2
        _ ≤ psi2 d * (sq * (1 + c * M * τ.length) * psi2 d ^ pairs τ) +
            (2 * (M * psi2 d ^ pairs τ) + 2 * (M * psi2 d ^ pairs τ)) * sq := by
            gcongr
        _ = sq * (psi2 d * (1 + c * M * τ.length) + 4 * M) * psi2 d ^ pairs τ := by ring
        _ = sq * (1 + c * M * ((τ.length + 1 + 1 : ℕ) : ℝ)) * (psi2 d ^ pairs τ * psi2 d) := by
            push_cast
            have : 4 * M = 2 * M * (c * psi2 d) := by rw [hcψ]; ring
            rw [this]; ring
    · have ih := Wv_bound hL T hM hLb (s' :: τ) (by simp; omega)
      have h1 := Wv_one_step hR0 hRs hRrow hE0 hd hL s (s' :: τ)
      have hL1 := hLb (s' :: τ) (by simp; omega)
      have hp : pairs (s :: s' :: τ) = pairs (s' :: τ) := by simp [pairs, hss]
      rw [hp]
      have hγ0 : 0 ≤ psi2 d ^ pairs (s' :: τ) := pow_nonneg hψ.le _
      simp only [List.length_cons] at ih
      calc nrm (Wv Rk Ek L (s :: s' :: τ))
          ≤ nrm (Wv Rk Ek L (s' :: τ)) + 2 * L (s' :: τ) * sq := h1
        _ ≤ sq * (1 + c * M * ((τ.length + 1 : ℕ) : ℝ)) * psi2 d ^ pairs (s' :: τ) +
            2 * (M * psi2 d ^ pairs (s' :: τ)) * sq := by gcongr
        _ ≤ sq * (1 + c * M * ((τ.length + 1 + 1 : ℕ) : ℝ)) * psi2 d ^ pairs (s' :: τ) := by
            push_cast
            have : 0 ≤ (c - 2) * M * sq * psi2 d ^ pairs (s' :: τ) :=
              mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hM) hsq) hγ0
            nlinarith

omit hR0 hRs hRrow hE0 hd in
theorem depSum_le_sum {D : PortI m d → ℝ} (hD : ∀ y, 0 ≤ D y) (j : ℕ) :
    depSum m D j ≤ ∑ y, D y := by
  unfold depSum
  split_ifs with h
  · rw [Fintype.sum_prod_type]
    exact single_le_sum (f := fun i : Fin m => ∑ β, D (i, β))
      (fun i _ => sum_nonneg fun β _ => hD _) (mem_univ (⟨j, h⟩ : Fin m))
  · exact sum_nonneg fun y _ => hD y

omit hRs in
theorem mkOf_le {D : PortI m d → ℝ} (hD : ∀ y, 0 ≤ D y) {l : ℝ} (hl : 0 ≤ l) (p : ℕ)
    (dir : Bool) : mkOf m d D l p dir ≤ ∑ y, D y + l := by
  unfold mkOf
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set r : ℝ := (d : ℝ)⁻¹ with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by rw [hr]; exact inv_lt_one_of_one_lt₀ (by linarith)
  have hr2 : r ≤ 1 / 2 := by rw [hr]; rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hS := sum_nonneg fun y (_ : y ∈ univ) => hD y
  have hgeom : ∑ t ∈ range (tlen m p dir), r ^ (t + 1) ≤ 1 := by
    have := sum_pow_le_geom r hr0 hr1 (range (tlen m p dir))
    have e : ∑ t ∈ range (tlen m p dir), r ^ (t + 1) = r * ∑ t ∈ range (tlen m p dir), r ^ t := by
      rw [mul_sum]; exact sum_congr rfl fun t _ => by ring
    rw [e]
    calc r * ∑ t ∈ range (tlen m p dir), r ^ t ≤ r * (1 / (1 - r)) :=
          mul_le_mul_of_nonneg_left this hr0
      _ ≤ 1 := by rw [mul_one_div, div_le_one (by linarith)]; linarith
  have h1 : ∑ t ∈ range (tlen m p dir), r ^ (t + 1) * depSum m D (mv p dir t) ≤
      ∑ t ∈ range (tlen m p dir), r ^ (t + 1) * ∑ y, D y :=
    sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (depSum_le_sum hD _)
      (pow_nonneg hr0 _)
  rw [← sum_mul] at h1
  have h2 : r ^ (tlen m p dir) * l ≤ l := mul_le_of_le_one_left hl (pow_le_one₀ hr0 hr1.le)
  nlinarith

theorem sum_Dep_le {L : List Bool → ℝ} (hL : ∀ τ, 0 ≤ L τ) (s : Bool) (τ : List Bool) :
    ∑ y, Dep Rk Ek L (s :: τ) y ≤ Real.sqrt (Fintype.card (PortI m d)) * nrm (Wv Rk Ek L τ) +
      (Fintype.card (PortI m d)) * L τ := by
  show ∑ y, (∑ x, Rs Rk s y x * Wv Rk Ek L τ x + Ek y * L τ) ≤ _
  rw [sum_add_distrib, sum_comm]
  have hW0 := Wv_nonneg hR0 hE0 hL τ
  have h1 : ∑ x, ∑ y, Rs Rk s y x * Wv Rk Ek L τ x ≤ ∑ x, Wv Rk Ek L τ x := by
    refine sum_le_sum fun x _ => ?_
    rw [← sum_mul]
    exact mul_le_of_le_one_left (hW0 x) (Rs_col hR0 hRs hRrow hE0 s x)
  have h2 : ∑ y, Ek y * L τ ≤ (Fintype.card (PortI m d)) * L τ := by
    rw [← sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hL τ)
    calc ∑ y, Ek y ≤ ∑ _y : PortI m d, (1 : ℝ) :=
          sum_le_sum fun y _ => Ek_le_one hR0 hRrow hE0 y
      _ = Fintype.card (PortI m d) := by simp
  have h3 := sum_le_nrm (Wv Rk Ek L τ)
  linarith

/-- **Decay of the common bound**, one budget level. -/
theorem Lam_step_bound (b T : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ τ : List Bool, τ.length ≤ T → Lam Rk Ek b τ ≤ M * psi2 d ^ pairs τ) :
    ∀ τ : List Bool, τ.length ≤ T → Lam Rk Ek (b + 1) τ ≤
      ((2 * m * (Fintype.card (PortI m d) * (1 + 2 / psi2 d * M * T) +
        (Fintype.card (PortI m d) + 1) * M) + 2 * M) / psi2 d + 1) * psi2 d ^ pairs τ := by
  have hψ := psi2_pos (d := d) (by omega)
  have hψ1 := psi2_le_one d
  set card : ℝ := (Fintype.card (PortI m d) : ℝ)
  have hcard : 0 ≤ card := Nat.cast_nonneg _
  have hc : 0 ≤ 2 / psi2 d := by positivity
  have hT : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  set K := 2 * m * (card * (1 + 2 / psi2 d * M * T) + (card + 1) * M) + 2 * M with hK
  have hK0 : 0 ≤ K := by positivity
  intro τ hτ
  cases τ with
  | nil =>
    simp only [pairs, pow_zero, mul_one, Lam]
    have : 0 ≤ K / psi2 d := div_nonneg hK0 hψ.le
    linarith
  | cons s τ =>
    simp only [List.length_cons] at hτ
    have hL0 := Lam_nonneg hR0 hE0 (Rk := Rk) (Ek := Ek) b
    have hγ0 : 0 ≤ psi2 d ^ pairs τ := pow_nonneg hψ.le _
    have hW := Wv_bound hR0 hRs hRrow hE0 hd hL0 T hM hb τ (by omega)
    have hLt := hb τ (by omega)
    have hLst := (hb (s :: τ) (by simp; omega)).trans
      (mul_le_mul_of_nonneg_left (pow_pairs_cons_le hψ.le hψ1 s τ) hM)
    have hsqsq : Real.sqrt card * Real.sqrt card = card := Real.mul_self_sqrt hcard
    have hsq0 := Real.sqrt_nonneg card
    have hlenT : (τ.length : ℝ) ≤ T := by exact_mod_cast (by omega : τ.length ≤ T)
    have hMk : ∀ p dir, MkL Rk Ek (Lam Rk Ek b) (s :: τ) p dir ≤
        (card * (1 + 2 / psi2 d * M * T) + (card + 1) * M) * psi2 d ^ pairs τ := by
      intro p dir
      have h1 := mkOf_le hR0 hRrow hE0 hd (Dep_nonneg hR0 hE0 hL0 (s :: τ)) (hL0 τ) p dir
      have h2 := sum_Dep_le hR0 hRs hRrow hE0 hd hL0 s τ
      show mkOf m d (Dep Rk Ek (Lam Rk Ek b) (s :: τ)) (Lam Rk Ek b τ) p dir ≤ _
      have h3 : Real.sqrt card * nrm (Wv Rk Ek (Lam Rk Ek b) τ) ≤
          card * (1 + 2 / psi2 d * M * T) * psi2 d ^ pairs τ := by
        calc Real.sqrt card * nrm (Wv Rk Ek (Lam Rk Ek b) τ)
            ≤ Real.sqrt card * (Real.sqrt card * (1 + 2 / psi2 d * M * τ.length) *
                psi2 d ^ pairs τ) := mul_le_mul_of_nonneg_left hW hsq0
          _ = (Real.sqrt card * Real.sqrt card) * (1 + 2 / psi2 d * M * τ.length) *
                psi2 d ^ pairs τ := by ring
          _ = card * (1 + 2 / psi2 d * M * τ.length) * psi2 d ^ pairs τ := by rw [hsqsq]
          _ ≤ card * (1 + 2 / psi2 d * M * T) * psi2 d ^ pairs τ := by gcongr
      nlinarith
    have hsum : ∑ p ∈ range m, ∑ dir : Bool, MkL Rk Ek (Lam Rk Ek b) (s :: τ) p dir ≤
        2 * m * (card * (1 + 2 / psi2 d * M * T) + (card + 1) * M) * psi2 d ^ pairs τ := by
      calc ∑ p ∈ range m, ∑ dir : Bool, MkL Rk Ek (Lam Rk Ek b) (s :: τ) p dir
          ≤ ∑ _p ∈ range m, ∑ _dir : Bool,
            (card * (1 + 2 / psi2 d * M * T) + (card + 1) * M) * psi2 d ^ pairs τ :=
            sum_le_sum fun p _ => sum_le_sum fun dir _ => hMk p dir
        _ = 2 * m * (card * (1 + 2 / psi2 d * M * T) + (card + 1) * M) * psi2 d ^ pairs τ := by
            simp only [sum_const, card_range, card_univ, Fintype.card_bool, nsmul_eq_mul]
            push_cast; ring
    have htot : Lam Rk Ek (b + 1) (s :: τ) ≤ K * psi2 d ^ pairs τ := by
      simp only [Lam]
      rw [hK]; nlinarith
    have hγ := pow_pairs_le_cons hψ.le hψ1 s τ
    have : K * psi2 d ^ pairs τ ≤ K / psi2 d * psi2 d ^ pairs (s :: τ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hψ]
      nlinarith
    have : 0 ≤ psi2 d ^ pairs (s :: τ) := pow_nonneg hψ.le _
    nlinarith

/-- **The decay of `Λ_3`**: `Λ_3 τ ≤ 3 A³ ψ₂^{pairs τ}` for `|τ| ≤ T`, `A` the one-level growth
constant. -/
theorem Lam3_le (T : ℕ) {A : ℝ}
    (hA : (2 * m * (Fintype.card (PortI m d) * (1 + 2 / psi2 d * T) +
      Fintype.card (PortI m d) + 1) + 2) / psi2 d + 1 ≤ A)
    (τ : List Bool) (hτ : τ.length ≤ T) : Lam Rk Ek 3 τ ≤ 3 * A ^ 3 * psi2 d ^ pairs τ := by
  have hψ := psi2_pos (d := d) (by omega)
  set card : ℝ := (Fintype.card (PortI m d) : ℝ)
  have hcard : 0 ≤ card := Nat.cast_nonneg _
  have hT : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hc : 0 ≤ 2 / psi2 d := by positivity
  have hA1 : 1 ≤ A := by
    have : 0 ≤ (2 * m * (card * (1 + 2 / psi2 d * T) + card + 1) + 2) / psi2 d := by positivity
    linarith
  -- one level: `F M ≤ A (1 + M)`
  have hF : ∀ M : ℝ, 0 ≤ M →
      (2 * m * (card * (1 + 2 / psi2 d * M * T) + (card + 1) * M) + 2 * M) / psi2 d + 1 ≤
        A * (1 + M) := by
    intro M hM
    have e : (2 * m * (card * (1 + 2 / psi2 d * M * T) + (card + 1) * M) + 2 * M) / psi2 d + 1
        = (2 * m * card / psi2 d + 1) +
          M * ((2 * m * (card * (2 / psi2 d * T) + card + 1) + 2) / psi2 d) := by
      field_simp; ring
    have h1 : 2 * m * card / psi2 d + 1 ≤ A := by
      refine le_trans ?_ hA
      have : 2 * m * card ≤ 2 * m * (card * (1 + 2 / psi2 d * T) + card + 1) + 2 := by
        have : 0 ≤ 2 * m * (card * (2 / psi2 d * T) + card + 1) + 2 := by positivity
        nlinarith
      have := div_le_div_of_nonneg_right this hψ.le
      linarith
    have h2 : (2 * m * (card * (2 / psi2 d * T) + card + 1) + 2) / psi2 d ≤ A := by
      refine le_trans ?_ hA
      have : 2 * m * (card * (2 / psi2 d * T) + card + 1) + 2 ≤
          2 * m * (card * (1 + 2 / psi2 d * T) + card + 1) + 2 := by nlinarith
      have := div_le_div_of_nonneg_right this hψ.le
      linarith
    rw [e]
    nlinarith
  have h0 : ∀ τ : List Bool, τ.length ≤ T → Lam Rk Ek 0 τ ≤ 0 * psi2 d ^ pairs τ :=
    fun τ _ => by simp [Lam]
  have h1 := Lam_step_bound hR0 hRs hRrow hE0 hd 0 T le_rfl h0
  have h1' : ∀ τ : List Bool, τ.length ≤ T → Lam Rk Ek 1 τ ≤ A * psi2 d ^ pairs τ := by
    intro τ hτ
    refine (h1 τ hτ).trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hψ.le _))
    exact (hF 0 le_rfl).trans (le_of_eq (by ring))
  have h2 := Lam_step_bound hR0 hRs hRrow hE0 hd 1 T (by linarith) h1'
  have h2' : ∀ τ : List Bool, τ.length ≤ T → Lam Rk Ek 2 τ ≤ (A * (1 + A)) * psi2 d ^ pairs τ :=
    fun τ hτ => (h2 τ hτ).trans (mul_le_mul_of_nonneg_right (hF A (by linarith))
      (pow_nonneg hψ.le _))
  have h3 := Lam_step_bound hR0 hRs hRrow hE0 hd 2 T (by positivity) h2'
  refine (h3 τ hτ).trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hψ.le _))
  refine (hF _ (by positivity)).trans ?_
  have a0 : 0 ≤ A := by linarith
  have a1 : A ≤ A ^ 2 := by nlinarith
  have a2 : A ^ 2 ≤ A ^ 3 := by nlinarith
  calc A * (1 + A * (1 + A)) = A + A ^ 2 + A ^ 3 := by ring
    _ ≤ 3 * A ^ 3 := by nlinarith

end Decay

end CritFPTAS.FewCh
