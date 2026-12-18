import CriticalCounting.Walks.Prop31.Wire9.OneWordAO

/-!
# Walks Prop 3.1, lane L17 (Wire9): `b'² ≤ C_b S'` on the continuation rows (L16 `bpN_sq_le`)

Blueprint B4.2.13 ("along the continuation the nodes, `Z`, `M`, `b'` coincide with the
continuation's"), B4.2.4 (`b'_t = √S'_t`), B4.0.4 (`|X| ≲ B`).

L16 proves the cancellation bound for the concrete node functional `bpN` (L13's `bp` must be `bpN`,
L16's `BpIs`), and `bpN_sq_le`: `bpN² ≤ max(1,(d+1)C_X²)(E_k‖w+w_k‖² + ‖Bw‖² + D²)` when the node and
child offsets are `≤ C_X B` and `D` dominates the node's and the children's input errors. Here
these are verified for the rows of the continuation tree, so `b'² ≤ C_b · S'` with Lemma 7.1's
`S' = e² + D(Z)²` (`SpN`).

## Main statements
* `errN_eq`: L16's `errN` is the norm of L12's `LiftSys` error on `𝒜_s`.
* `ax_child_le`, `ax_parent_le`: `|X_k| ≤ C_X B`, `|X| ≤ C_X B` (`C_X = 2y_* + √(2(32d²+2)) + √(2d)`;
  parent: `node_rec_pt` + L10 `parent_sq_le` when `J = 0`, `Y⁰ = Y¹ = 0`, `B ≥ 1` when `J = 1`).
* `Ctx'.err_le`: the node's and children's input errors are `≤ D_y(res W)` (all are among `D⁰_y`'s).
* **`Ctx'.hbp_node`**: `bpN² ≤ max(1,(d+1)C_X²) · SpN` at every nonstopped tree row.
* **`Ctx'.hbp_cont`**: `c_B(γ,k)² ≤ max(1,(d+1)C_X²) · SpN(pl [] γ k)` for `k < σ`, under `BpIs`.

## Deviations
None: `B` is the row's own `B = √(B₀² + J)` and `D` the row's own seminorm `D_y = D⁰_y + Dx_y`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Wire9

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale CriticalCounting.Walks.Prop31.Word
  CriticalCounting.Walks.Prop31.Transport CriticalCounting.Walks.Prop31.Glue
  CriticalCounting.Walks.Prop31.Sec8 CriticalCounting.Walks.Prop31.Moment
  CriticalCounting.Walks.Prop31.WordA CriticalCounting.Walks.Prop31.Predict
  CriticalCounting.HardCore.Walk

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d)

section Err

variable {m : ℕ} {ℓ : Fin m → ℕ} (ρ : Anova.PW (fun j => Word d (ℓ j))) {α : ℝ} (hα : 0 < α)
  (s : ℕ)

/-- L16's `errN` of a real symbol is the norm of L12's `LiftSys` error. -/
lemma errN_eq (sg : Sgn) (g : Asg (Supp ρ) → ℝ) (W : Asg (Supp ρ) → ℂ) :
    errN (rhoS ρ) α s sg (fun a => (g a : ℂ)) W =
      Transport.nrm (piW (rhoS ρ) s) ((liftSysL6 (rhoS_pos ρ) s hα).err (sgnB sg)
        (fun a : AsgS (Supp ρ) s => g a.1) (res s W)) := by
  have hcx : cx (fun a : AsgS (Supp ρ) s => g a.1) = res s (fun a => (g a : ℂ)) := by
    funext a; simp [cx, res]
  unfold errN Word.nrm Transport.nrm
  congr 1
  rw [nrm2_eq (rhoS_pos ρ) s]
  congr 1
  simp only [LiftSys.err, LinearMap.sub_apply, LiftSys.Lr, hcx, liftSysL6_L, dgL_apply]
  funext a
  simp [res, dg, mulF]

end Err

/-- The offset bound constant. -/
def CXc (d : ℕ) : ℝ := 2 * yStar d + √(2 * (32 * (d : ℝ) ^ 2 + 2)) + √(2 * d)

lemma CXc_nonneg {d : ℕ} (hd : 2 ≤ d) : 0 ≤ CXc d := by
  unfold CXc; have := yStar_pos hd
  positivity

/-- `|a| + |b| ≤ √(2K(e+e'))` when `a² ≤ K e`, `b² ≤ K e'`. -/
lemma abs_add_le_sqrt {a b K e e' : ℝ} (hK : 0 ≤ K)
    (ha : a ^ 2 ≤ K * e) (hb : b ^ 2 ≤ K * e') : |a| + |b| ≤ √(2 * K) * √(e + e') := by
  rw [← Real.sqrt_mul (by positivity)]
  apply Real.le_sqrt_of_sq_le
  have h1 : (|a| + |b|) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
    nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]
  nlinarith

/-! ### The offsets `|X|`, `|X_k|` against `B` (B4.0.4) -/

/-- Child offsets: `|y_k − y_*| + |y'_k − y_*| ≤ √(2d) √(B₀²)`. -/
lemma child_off_le (hd : 2 ≤ d) (y y' : Fin d → ℝ) (k : Fin d) :
    |y k - yStar d| + |y' k - yStar d| ≤ √(2 * d) * √(B0sq y y') := by
  have hd0 : (0 : ℝ) < d := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have h1 := energy_ge_single hd y k
  have h2 := energy_ge_single hd y' k
  rw [div_le_iff₀ hd0] at h1 h2
  unfold B0sq
  exact abs_add_le_sqrt hd0.le (by linarith) (by linarith)

/-- Parent offsets after the Gibbs recursion: `|F(y) − y_*| + |F(y') − y_*| ≤ √(2(32d²+2)) √(B₀²)`
(L10 `parent_sq_le`). -/
lemma parent_off_le (hd : 2 ≤ d) (y y' : Fin d → ℝ) (hy : AngularLoss.Chord.Box y)
    (hy' : AngularLoss.Chord.Box y') :
    |angF (lamC d) y - yStar d| + |angF (lamC d) y' - yStar d| ≤
      √(2 * (32 * (d : ℝ) ^ 2 + 2)) * √(B0sq y y') := by
  have : NeZero d := ⟨by omega⟩
  unfold B0sq
  exact abs_add_le_sqrt (by positivity) (parent_sq_le hd hy) (parent_sq_le hd hy')

section Offsets

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {Ω : κ → Type*} [∀ j, DecidableEq (Ω j)]
  [∀ j, Fintype (Ω j)] (Dw : ∀ j, Ω j → Finset V) (s : ℕ) (v : V) (Wf : Asg Ω → Finset V)

/-- **`|X_k| ≤ C_X B`** at every candidate child. -/
lemma ax_child_le (hd : 2 ≤ d) (β : Option (Dart V d)) (k : Fin d) (a : AsgS Ω s) :
    ‖axF G d v (WordA.chF P Wf β k) (slotNbO P β k) a.1‖ ≤ CXc d * nB P Dw s v Wf β a := by
  have h := child_off_le hd (fun k => cY0 P s Wf β k a) (fun k => cY1 P s v Wf β k a) k
  have hJ : 0 ≤ nJ Dw s β a := by rcases nJ_01 Dw s β a with h | h <;> simp [h]
  have hnB : √(B0sq (fun k => cY0 P s Wf β k a) (fun k => cY1 P s v Wf β k a)) ≤
      nB P Dw s v Wf β a := Real.sqrt_le_sqrt (by linarith)
  have hC : √(2 * (d : ℝ)) ≤ CXc d := by
    unfold CXc
    have := yStar_pos hd
    have := Real.sqrt_nonneg (2 * (32 * (d : ℝ) ^ 2 + 2))
    linarith
  simp only [axF, Complex.norm_real, Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity)]
  calc _ ≤ √(2 * (d : ℝ)) * √(B0sq (fun k => cY0 P s Wf β k a) (fun k => cY1 P s v Wf β k a)) := h
    _ ≤ √(2 * (d : ℝ)) * nB P Dw s v Wf β a := mul_le_mul_of_nonneg_left hnB (Real.sqrt_nonneg _)
    _ ≤ CXc d * nB P Dw s v Wf β a := mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg _)

/-- **`|X| ≤ C_X B`** at a node with the hard-core recursion (`node_rec_pt`): if `J = 0` by
`parent_sq_le`, if `J = 1` then `Y⁰ = Y¹ = 0` and `B ≥ 1`. -/
lemma ax_parent_le (hd : 2 ≤ d) (bt : Dart V d)
    (hmem : ∀ a, bt.1 ∈ Wf a ↔ bt.1 ∉ Asg.U Dw a)
    (hpred : ∀ u, P.nbr bt.1 bt.2 = some u → ∀ a, u ∉ Wf a) (hv : bt.1 ≠ v) (a : AsgS Ω s) :
    ‖axF G d v Wf ((some bt).map Prod.fst) a.1‖ ≤ CXc d * nB P Dw s v Wf (some bt) a := by
  obtain ⟨h0, h1⟩ := node_rec_pt P Dw s hd v Wf bt hmem hpred hv a
  have hX : axF G d v Wf ((some bt).map Prod.fst) a.1 =
      ((|nY0 G s Wf (some bt) a - yStar d| + |nY1 G s v Wf (some bt) a - yStar d| : ℝ) : ℂ) := rfl
  have hys := yStar_pos hd
  have hs1 := Real.sqrt_nonneg (2 * (32 * (d : ℝ) ^ 2 + 2))
  have hs2 := Real.sqrt_nonneg (2 * (d : ℝ))
  have hB0 := B0sq_nonneg (fun k => cY0 P s Wf (some bt) k a) (fun k => cY1 P s v Wf (some bt) k a)
  rw [hX, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), h0, h1]
  rcases nJ_01 Dw s (some bt) a with hJ | hJ
  · rw [hJ, sub_zero, one_mul, one_mul]
    have hbox0 : AngularLoss.Chord.Box (fun k => cY0 P s Wf (some bt) k a) :=
      fun k => Ctx'.angO_box hd _ _
    have hbox1 : AngularLoss.Chord.Box (fun k => cY1 P s v Wf (some bt) k a) :=
      fun k => Ctx'.angO_box hd _ _
    have h := parent_off_le hd _ _ hbox0 hbox1
    have hnB : √(B0sq (fun k => cY0 P s Wf (some bt) k a) (fun k => cY1 P s v Wf (some bt) k a)) =
        nB P Dw s v Wf (some bt) a := by
      unfold nB; rw [hJ, add_zero]
    rw [hnB] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    unfold CXc; linarith
  · rw [hJ, sub_self, zero_mul, zero_mul, zero_sub, abs_neg, abs_of_pos hys]
    have hnB : 1 ≤ nB P Dw s v Wf (some bt) a := by
      unfold nB; rw [hJ, Real.one_le_sqrt]; linarith
    calc yStar d + yStar d = 2 * yStar d * 1 := by ring
      _ ≤ CXc d * nB P Dw s v Wf (some bt) a :=
          mul_le_mul (by unfold CXc; linarith) hnB zero_le_one (CXc_nonneg hd)

end Offsets

/-! ### The continuation rows -/

namespace Ctx'

variable {m : ℕ} {ℓ : Fin m → ℕ} {ρ : Anova.PW (fun j => Word d (ℓ j))}
  (c : Ctx V d (Supp ρ)) {L : ℕ} (χ : Word d L) (t : ℕ) (hα : 0 < c.α)

/-- The node facts at a nonstopped tree node (as in `cal_recur`). -/
lemma node_facts (hτ1 : c.τ₀ ≤ 1) {q₀ : V} (hq₀ : P.nbr c.σ₀.1 c.σ₀.2 = some q₀)
    (hq₀D : q₀ ∈ c.D) (y : List (Fin d)) (hns : tstop P c χ t y = false) :
    ∃ bt : Dart V d, tβ P c χ t y = some bt ∧
      (∀ a, bt.1 ∈ tWf P c χ t y a ↔ bt.1 ∉ Asg.U c.Dw a) ∧
      (∀ u', P.nbr bt.1 bt.2 = some u' → ∀ a, u' ∉ tWf P c χ t y a) ∧ bt.1 ≠ c.vT P := by
  classical
  have hns' : ¬ c.cStop P χ t (wordOf y) y.length := by
    simp only [tstop, decide_eq_false_iff_not, not_exists, not_and] at hns
    exact hns _ le_rfl
  obtain ⟨bt, hbt, hbR, hbv, -⟩ := nonstop_site P c χ t (wordOf y) y.length hτ1 hns'
  have hbt' : tβ P c χ t y = some bt := hbt
  refine ⟨bt, hbt', ?_, ?_, hbv⟩
  · intro a; rw [tWf_eq]; simp only [mem_sdiff]
    exact ⟨fun h => h.2, fun h => ⟨hbR, h⟩⟩
  · obtain ⟨u₁, hu₁, hu₁R⟩ := tβ_pred P c χ t hq₀ hq₀D y hbt'
    intro u' hu' a hmem'
    have : u' = u₁ := Option.some_injective _ (hu'.symm.trans hu₁)
    subst this
    rw [tWf_eq] at hmem'
    exact hu₁R (mem_sdiff.1 hmem').1

/-- `Z_y = (−1)^{|y|} res(W̃_y u)`. -/
lemma Zt_eq (y : List (Fin d)) :
    Zt P c χ t hα y = ((-1 : ℂ) ^ y.length) • res c.s (lift (rhoS ρ) c.α c.s c.sg
      (nodeW G d c.κ₀ c.b (c.vT P) (tWf P c χ t y) ((tβ P c χ t y).map Prod.fst)) c.u) := by
  simp only [Zt, calZ, nW_eq_res]
  rw [liftSysL6_L]

/-- `Z_{y·k} − Z_y = −(−1)^{|y|} res(W̃_y u + W̃_k u)`. -/
lemma Zt_sub (y : List (Fin d)) (k : Fin d) :
    Zt P c χ t hα (y ++ [k]) - Zt P c χ t hα y = (-(-1 : ℂ) ^ y.length) • res c.s
      (lift (rhoS ρ) c.α c.s c.sg (nodeW G d c.κ₀ c.b (c.vT P) (tWf P c χ t y)
          ((tβ P c χ t y).map Prod.fst)) c.u +
        lift (rhoS ρ) c.α c.s c.sg (nodeW G d c.κ₀ c.b (c.vT P)
          (fun a => chRes P (tWf P c χ t y a) (tβ P c χ t y) k) (slotNbO P (tβ P c χ t y) k)) c.u) := by
  rw [Zt_eq P c χ t hα y]
  simp only [Zt, calZ, nW_snoc, cW_eq_res, List.length_append, List.length_singleton]
  rw [liftSysL6_L]
  funext a
  simp only [res, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, pow_succ]
  ring

/-- The selected input errors (parent and children, one sign) are among all of them. -/
lemma sel_le (g : CIx d → ℝ) (hg : ∀ x, 0 ≤ g x) (σ' : Bool) :
    g (σ', some (none, false)) + g (σ', some (none, true)) +
      ∑ k, (g (σ', some (some k, false)) + g (σ', some (some k, true))) ≤ ∑ x, g x := by
  classical
  have hF : ∀ b : Bool, 0 ≤ ∑ o : Option (Option (Fin d) × Bool), g (b, o) :=
    fun b => sum_nonneg fun o _ => hg _
  rw [Fintype.sum_prod_type]
  refine le_trans ?_ (single_le_sum (fun b _ => hF b) (mem_univ σ'))
  rw [Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_option]
  simp only [Fintype.sum_bool]
  rw [sum_add_distrib, sum_add_distrib]
  linarith [hg (σ', none)]

/-- **The input errors of the node and its children are `≤ D_y`** (`D_y ≥ D⁰_y ≥` each). -/
lemma err_le (Sst : Finset V) (R₀ : ℕ) (y : List (Fin d)) (W : Asg (Supp ρ) → ℂ) :
    errN (rhoS ρ) c.α c.s c.sg (ang0F G d (tWf P c χ t y) ((tβ P c χ t y).map Prod.fst)) W ^ 2 +
      errN (rhoS ρ) c.α c.s c.sg
        (ang1F G d (c.vT P) (tWf P c χ t y) ((tβ P c χ t y).map Prod.fst)) W ^ 2 +
      ∑ k, (errN (rhoS ρ) c.α c.s c.sg (ang0F G d (WordA.chF P (tWf P c χ t y) (tβ P c χ t y) k)
          (slotNbO P (tβ P c χ t y) k)) W ^ 2 +
        errN (rhoS ρ) c.α c.s c.sg (ang1F G d (c.vT P)
          (WordA.chF P (tWf P c χ t y) (tβ P c χ t y) k) (slotNbO P (tβ P c χ t y) k)) W ^ 2) ≤
      DsL P ρ hα c.s c χ t Sst R₀ y (res c.s W) ^ 2 := by
  classical
  have hw : ∀ a, 0 ≤ piW (rhoS ρ) c.s a := fun a => (piW_pos (rhoS_pos ρ) c.s a).le
  have e0 : errN (rhoS ρ) c.α c.s c.sg
      (ang0F G d (tWf P c χ t y) ((tβ P c χ t y).map Prod.fst)) W =
      Transport.nrm (piW (rhoS ρ) c.s) (calErr P c χ t (liftSysL6 (rhoS_pos ρ) c.s hα) y
        (sgnB c.sg, some (none, false)) (res c.s W)) :=
    errN_eq ρ hα c.s c.sg (fun a => angO G d (tWf P c χ t y a) ((tβ P c χ t y).map Prod.fst)) W
  have e1 : errN (rhoS ρ) c.α c.s c.sg
      (ang1F G d (c.vT P) (tWf P c χ t y) ((tβ P c χ t y).map Prod.fst)) W =
      Transport.nrm (piW (rhoS ρ) c.s) (calErr P c χ t (liftSysL6 (rhoS_pos ρ) c.s hα) y
        (sgnB c.sg, some (none, true)) (res c.s W)) :=
    errN_eq ρ hα c.s c.sg
      (fun a => angO G d ((tWf P c χ t y a).erase (c.vT P)) ((tβ P c χ t y).map Prod.fst)) W
  have ec0 : ∀ k, errN (rhoS ρ) c.α c.s c.sg (ang0F G d
      (WordA.chF P (tWf P c χ t y) (tβ P c χ t y) k) (slotNbO P (tβ P c χ t y) k)) W =
      Transport.nrm (piW (rhoS ρ) c.s) (calErr P c χ t (liftSysL6 (rhoS_pos ρ) c.s hα) y
        (sgnB c.sg, some (some k, false)) (res c.s W)) := fun k =>
    errN_eq ρ hα c.s c.sg
      (fun a => angO G d (chRes P (tWf P c χ t y a) (tβ P c χ t y) k) (slotNbO P (tβ P c χ t y) k)) W
  have ec1 : ∀ k, errN (rhoS ρ) c.α c.s c.sg (ang1F G d (c.vT P)
      (WordA.chF P (tWf P c χ t y) (tβ P c χ t y) k) (slotNbO P (tβ P c χ t y) k)) W =
      Transport.nrm (piW (rhoS ρ) c.s) (calErr P c χ t (liftSysL6 (rhoS_pos ρ) c.s hα) y
        (sgnB c.sg, some (some k, true)) (res c.s W)) := fun k =>
    errN_eq ρ hα c.s c.sg (fun a => angO G d ((chRes P (tWf P c χ t y a) (tβ P c χ t y) k).erase
      (c.vT P)) (slotNbO P (tβ P c χ t y) k)) W
  rw [e0, e1]
  simp only [ec0, ec1]
  have hn : ∀ x, 0 ≤ Transport.nrm (piW (rhoS ρ) c.s)
      (calErr P c χ t (liftSysL6 (rhoS_pos ρ) c.s hα) y x (res c.s W)) := fun x => nrm_nonneg _
  refine (sel_le (fun x => Transport.nrm (piW (rhoS ρ) c.s)
      (calErr P c χ t (liftSysL6 (rhoS_pos ρ) c.s hα) y x (res c.s W)) ^ 2)
      (fun x => sq_nonneg _) (sgnB c.sg)).trans ?_
  have hD0 : calD0 P c χ t hw (liftSysL6 (rhoS_pos ρ) c.s hα) y (res c.s W) =
      ∑ x, Transport.nrm (piW (rhoS ρ) c.s)
        (calErr P c χ t (liftSysL6 (rhoS_pos ρ) c.s hα) y x (res c.s W)) := rfl
  have hDs : DsL P ρ hα c.s c χ t Sst R₀ y (res c.s W) =
      calD0 P c χ t hw (liftSysL6 (rhoS_pos ρ) c.s hα) y (res c.s W) +
        calDx P c χ t hw (liftSysL6 (rhoS_pos ρ) c.s hα) Sst R₀ y (res c.s W) := rfl
  have hx0 : 0 ≤ calDx P c χ t hw (liftSysL6 (rhoS_pos ρ) c.s hα) Sst R₀ y (res c.s W) :=
    apply_nonneg _ _
  have hs0 : 0 ≤ calD0 P c χ t hw (liftSysL6 (rhoS_pos ρ) c.s hα) y (res c.s W) := by
    rw [hD0]; exact sum_nonneg fun x _ => hn x
  calc _ ≤ (∑ x, Transport.nrm (piW (rhoS ρ) c.s)
        (calErr P c χ t (liftSysL6 (rhoS_pos ρ) c.s hα) y x (res c.s W))) ^ 2 :=
        sum_sq_le_sq_sum_of_nonneg fun x _ => hn x
    _ = calD0 P c χ t hw (liftSysL6 (rhoS_pos ρ) c.s hα) y (res c.s W) ^ 2 := by rw [hD0]
    _ ≤ _ := by rw [hDs]; exact pow_le_pow_left₀ hs0 (by linarith) 2

/-- **`b'² ≤ C_b S'`** at every nonstopped row of the continuation tree (L16 `bpN_sq_le`), with
`C_b = max(1, (d+1)C_X²)`. -/
theorem hbp_node (hd : 2 ≤ d) (hτ1 : c.τ₀ ≤ 1) {q₀ : V} (hq₀ : P.nbr c.σ₀.1 c.σ₀.2 = some q₀)
    (hq₀D : q₀ ∈ c.D) (Sst : Finset V) (R₀ : ℕ) (y : List (Fin d))
    (hns : tstop P c χ t y = false) :
    bpN P (rhoS ρ) c.α c.s c.sg c.κ₀ c.b c.u (c.vT P) (tWf P c χ t y) (tβ P c χ t y) ^ 2 ≤
      max 1 ((d + 1) * CXc d ^ 2) *
        SpN (piW (rhoS ρ) c.s) (Rt' P c χ t hα Sst R₀) (Zt P c χ t hα) y := by
  classical
  obtain ⟨bt, hbt, hmem, hpred, hv⟩ := node_facts P c χ t hτ1 hq₀ hq₀D y hns
  have hXp : ∀ a : AsgS (Supp ρ) c.s, ‖axF G d (c.vT P) (tWf P c χ t y)
      ((tβ P c χ t y).map Prod.fst) a.1‖ ≤
      CXc d * nB P c.Dw c.s (c.vT P) (tWf P c χ t y) (tβ P c χ t y) a := by
    intro a; rw [hbt]
    exact ax_parent_le P c.Dw c.s (c.vT P) (tWf P c χ t y) hd bt hmem hpred hv a
  have hXc : ∀ k (a : AsgS (Supp ρ) c.s), ‖axF G d (c.vT P)
      (WordA.chF P (tWf P c χ t y) (tβ P c χ t y) k) (slotNbO P (tβ P c χ t y) k) a.1‖ ≤
      CXc d * nB P c.Dw c.s (c.vT P) (tWf P c χ t y) (tβ P c χ t y) a :=
    fun k a => ax_child_le P c.Dw c.s (c.vT P) (tWf P c χ t y) hd (tβ P c χ t y) k a
  have hZn : DsL P ρ hα c.s c χ t Sst R₀ y (Zt P c χ t hα y) =
      DsL P ρ hα c.s c χ t Sst R₀ y (res c.s (lift (rhoS ρ) c.α c.s c.sg
        (nodeW G d c.κ₀ c.b (c.vT P) (tWf P c χ t y) ((tβ P c χ t y).map Prod.fst)) c.u)) := by
    rw [Zt_eq P c χ t hα y, map_smul_eq_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have hD := err_le P c χ t hα Sst R₀ y (lift (rhoS ρ) c.α c.s c.sg
    (nodeW G d c.κ₀ c.b (c.vT P) (tWf P c χ t y) ((tβ P c χ t y).map Prod.fst)) c.u)
  rw [← hZn] at hD
  refine (bpN_sq_le P (rhoS_pos ρ) c.s c.α c.sg c.κ₀ c.b c.u (c.vT P) (tWf P c χ t y)
    (tβ P c χ t y) (nB P c.Dw c.s (c.vT P) (tWf P c χ t y) (tβ P c χ t y))
    (fun a => Real.sqrt_nonneg _) hXp hXc hD).trans (le_of_eq ?_)
  have hS : SpN (piW (rhoS ρ) c.s) (Rt' P c χ t hα Sst R₀) (Zt P c χ t hα) y =
      (∑ k, Transport.nsq (piW (rhoS ρ) c.s) (Zt P c χ t hα (y ++ [k]) - Zt P c χ t hα y)) / d +
        Transport.nsq (piW (rhoS ρ) c.s)
          (dg (nB P c.Dw c.s (c.vT P) (tWf P c χ t y) (tβ P c χ t y)) (Zt P c χ t hα y)) +
        DsL P ρ hα c.s c χ t Sst R₀ y (Zt P c χ t hα y) ^ 2 := rfl
  have hA : ∀ k, Transport.nsq (piW (rhoS ρ) c.s) (Zt P c χ t hα (y ++ [k]) - Zt P c χ t hα y) =
      Word.nrm (rhoS ρ) c.s (lift (rhoS ρ) c.α c.s c.sg (nodeW G d c.κ₀ c.b (c.vT P)
        (tWf P c χ t y) ((tβ P c χ t y).map Prod.fst)) c.u + lift (rhoS ρ) c.α c.s c.sg
          (nodeW G d c.κ₀ c.b (c.vT P) (WordA.chF P (tWf P c χ t y) (tβ P c χ t y) k)
            (slotNbO P (tβ P c χ t y) k)) c.u) ^ 2 := by
    intro k
    rw [Zt_sub P c χ t hα y k, Transport.nsq_smul, WordA.nrm_sq_eq (rhoS_pos ρ)]
    simp
  have hB : Transport.nsq (piW (rhoS ρ) c.s)
      (dg (nB P c.Dw c.s (c.vT P) (tWf P c χ t y) (tβ P c χ t y)) (Zt P c χ t hα y)) =
      Transport.nsq (piW (rhoS ρ) c.s) (dg (nB P c.Dw c.s (c.vT P) (tWf P c χ t y) (tβ P c χ t y))
        (res c.s (lift (rhoS ρ) c.α c.s c.sg (nodeW G d c.κ₀ c.b (c.vT P) (tWf P c χ t y)
          ((tβ P c χ t y).map Prod.fst)) c.u))) := by
    rw [Zt_eq P c χ t hα y, Transport.dg_smul, Transport.nsq_smul]
    simp
  rw [hS, hB]
  simp only [hA]

/-- **`hbp` on the continuation** (`k < σ`): `c_B(γ,k)² ≤ C_b S'` at the tree node after `k`
letters, under L16's `BpIs` (`bp = bpN`). -/
theorem hbp_cont (hρw : c.ρw = rhoS ρ) (hbpI : WordA.BpIs P c) (hd : 2 ≤ d) (hτ1 : c.τ₀ ≤ 1)
    {q₀ : V} (hq₀ : P.nbr c.σ₀.1 c.σ₀.2 = some q₀) (hq₀D : q₀ ∈ c.D) (Sst : Finset V) (R₀ : ℕ)
    {H : ℕ} (γ' : Word d H) (k : ℕ) (hk : k < c.cSig P χ t γ') :
    c.cB P χ t γ' k ^ 2 ≤ max 1 ((d + 1) * CXc d ^ 2) *
      SpN (piW (rhoS ρ) c.s) (Rt' P c χ t hα Sst R₀) (Zt P c χ t hα) (pl [] γ' k) := by
  classical
  have hkH : k ≤ H := hk.le.trans (by unfold Ctx.cSig; exact hitTime_le _ _)
  have hns : tstop P c χ t (pl [] γ' k) = false := by
    rw [tstop_pl_iff P c χ t γ' hkH]
    intro k' hk'
    unfold Ctx.cSig at hk
    exact not_of_lt_hitTime (T := H) (by omega)
  have h := hbp_node P c χ t hα hd hτ1 hq₀ hq₀D Sst R₀ (pl [] γ' k) hns
  rw [tWf_pl P c χ t γ' hkH, tβ_pl P c χ t γ' hkH] at h
  have hcB : c.cB P χ t γ' k = bpN P c.ρw c.α c.s c.sg c.κ₀ c.b c.u (c.vT P)
      (c.cWf P χ t γ' k) (c.cDart P χ t γ' k) := by
    unfold Ctx.cB; rw [hbpI]
  rw [hcB, hρw]
  exact h

end Ctx'

end CriticalCounting.Walks.Prop31.Wire9
