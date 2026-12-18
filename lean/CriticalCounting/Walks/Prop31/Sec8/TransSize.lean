import CriticalCounting.Walks.Prop31.Sec8.TransOff

/-!
# Sec8/TransSize: the offset through the intermediate tuple and its operator norm (B3 S8.20)

Lane L8, sub-task "transverse". Paper (§8, tex 676): "Apply (eq:transverse) to `π b` via the
intermediate diagonal tuple". Blueprint B3 S8.20 (not in the paper, needed for (eq:pert) and the
crude bound of S8.23): "If at row `r` the reference prior satisfies `D^{(j)} △ D^{ref} ⊆ N`,
`s_N(r) < a` and `s_j(r) < a`, then `‖w̃‖ ≤ C_w(β + √a)`, `C_w` fixed."

Setting: a Setting-C comparison `P` (target pair `(D^{(j)}, D^{(j)+})`) and a reference angle
system `Yr` (in Lemma 8.1 the reference of the current stage). The offset symbol is
`wS P Yr y i = π a(z)_i − π b(y,y')_i` (`SecD.lean`), `z` = reference children.

* `wS_split`: `w = −κ₁(y,y') − κ₂(z,y)` pointwise (`κ₁ = πb(y,y') − πb(y,y)`,
  `κ₂ = πb(y',y') − πb(y,y)` applied to `(z, y)`; uses `b(z,z) = a(z)`), hence
  `Lr_wS_split`: `w̃ = −κ̃₁ − κ̃₂` and `nsq_wS_le`: `‖w̃u‖² ≤ 2‖κ̃₁u‖² + 2‖κ̃₂u‖²`.
* **`offset_size` (S8.20)**: if `|y' − y| ≤ η` and `|y − z| ≤ η` at the children (pointwise),
  then `‖w̃_i‖ ≤ 2(8dMη/r + 4 K₁(r) M β)` (`LiftFC.bound_iv` + `kappa_pt_le`).
* `offset_size_hit`: `η = 2√(da)` when the nonzero-stop probabilities `ρ₁(y)`, `ρ₂(y)` of the
  target comparison and of the reference comparison `(Yr, Y¹)` are `≤ a` at a row live for both
  (S8.9 + S8.13(e) at the children).
* `wPart` (the offset part of the second-row seminorm squared) and `wPart_crude`: at such a row,
  `wPart(v) ≤ 2d (C_w(η, β))² ‖v‖²` — the crude per-row bound used after a fresh cutoff.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Set Real
open CriticalCounting CriticalCounting.AngularLoss CriticalCounting.AngularLoss.RealPair
open CriticalCounting.AngularLoss.Chord

namespace CriticalCounting.Walks.Prop31.Sec8

open Transport FC

variable {d : ℕ} {ι : Type} [Fintype ι] {w : ι → ℝ}

lemma wS_congr {P P' : CmpData d ι} (h1 : P.Y1 = P'.Y1) (h2 : P.Y2 = P'.Y2)
    (Yr : Word d → ι → ℝ) : wS P Yr = wS P' Yr := by
  funext y i x; unfold wS CmpData.ch1 CmpData.ch2; rw [h1, h2]

/-- The offset through the intermediate diagonal tuple: `w = −κ₁(y,y') − κ₂(z,y)`. -/
lemma wS_split (hd : 2 ≤ d) {bC : Fin d → (Fin (d + d) → ℂ) → ℂ} {r M : ℝ} (hb : HoloB bC r M)
    {P : CmpData d ι} (H : CmpHyp P) {Yr : Word d → ι → ℝ}
    (hYr : ∀ q x, Yr q x ∈ Icc (0 : ℝ) 2) (y : Word d) (i : Fin d) :
    cx (wS P Yr y i) = fun x => -(kap1 bC i (pr2 (P.ch1 y x) (P.ch2 y x)) +
      kap2 bC i (pr2 (refCh Yr y x) (P.ch1 y x))) := by
  funext x
  have hz : Box (refCh Yr y x) := fun k => hYr _ x
  rw [(trans1 hd hb i).real _ _ (H.ch1_box y x) (H.ch2_box y x),
    (trans2 hd hb i).real _ _ hz (H.ch1_box y x)]
  have e : secant (refCh Yr y x) (refCh Yr y x) = AngularLoss.slope (refCh Yr y x) := by
    funext k; exact secant_self _ k
  simp only [cx, wS, kapR1, kapR2, e]
  push_cast; ring

/-- `w̃ = −κ̃₁ − κ̃₂`, hence `‖w̃u‖² ≤ 2‖κ̃₁u‖² + 2‖κ̃₂u‖²`. -/
lemma nsq_wS_le (hd : 2 ≤ d) (hw : ∀ x, 0 ≤ w x) (Λ : LiftSys ι w) (σ : Bool)
    {bC : Fin d → (Fin (d + d) → ℂ) → ℂ} {r M : ℝ} (hb : HoloB bC r M)
    {P : CmpData d ι} (H : CmpHyp P) {Yr : Word d → ι → ℝ}
    (hYr : ∀ q x, Yr q x ∈ Icc (0 : ℝ) 2) (y : Word d) (i : Fin d) (u : ι → ℂ) :
    nsq w (Λ.Lr σ (wS P Yr y i) u) ≤
      2 * nsq w (Λ.L σ (fun x => kap1 bC i (pr2 (P.ch1 y x) (P.ch2 y x))) u) +
      2 * nsq w (Λ.L σ (fun x => kap2 bC i (pr2 (refCh Yr y x) (P.ch1 y x))) u) := by
  have e : Λ.Lr σ (wS P Yr y i) u =
      -(Λ.L σ (fun x => kap1 bC i (pr2 (P.ch1 y x) (P.ch2 y x))) u +
        Λ.L σ (fun x => kap2 bC i (pr2 (refCh Yr y x) (P.ch1 y x))) u) := by
    unfold LiftSys.Lr
    rw [wS_split hd hb H hYr y i]
    have e2 : (fun x => -(kap1 bC i (pr2 (P.ch1 y x) (P.ch2 y x)) +
        kap2 bC i (pr2 (refCh Yr y x) (P.ch1 y x)))) =
        -((fun x => kap1 bC i (pr2 (P.ch1 y x) (P.ch2 y x))) +
          fun x => kap2 bC i (pr2 (refCh Yr y x) (P.ch1 y x))) := rfl
    rw [e2, Λ.map_neg, Λ.map_add]; rfl
  rw [e, nsq_neg]
  exact nsq_add_le hw _ _

/-- `C_w(η, β) = 2(8dMη/r + 4K₁(r)Mβ)`. -/
def CwOff (d : ℕ) (r M η β : ℝ) : ℝ :=
  2 * (2 * (4 * M) / r * (d * η) + K1 (lo2 d) (hi2 d) r * (4 * M) * β)

/-- One transverse function at one row: `‖κ̃‖ ≤ (2·4M/r)·dη + K₁ 4M β` (FC.8(iv) form). -/
lemma kap_lift_le (hw : ∀ x, 0 ≤ w x) {Λ : LiftSys ι w} (hFC : LiftFC Λ) (σ : Bool)
    {κC : (Fin (d + d) → ℂ) → ℂ} {κR : (Fin d → ℝ) → (Fin d → ℝ) → ℝ} {r M : ℝ}
    (hT : TransHyp κC κR r M) {ya yb : Fin d → ι → ℝ}
    (ha : ∀ k x, ya k x ∈ Icc (0 : ℝ) 2) (hb : ∀ k x, yb k x ∈ Icc (0 : ℝ) 2) {β η : ℝ}
    (hβ0 : 0 ≤ β) (hβr : β ≤ r / 4) (hea : ∀ k, OpLe w (Λ.err σ (ya k)) β)
    (heb : ∀ k, OpLe w (Λ.err σ (yb k)) β) (hη0 : 0 ≤ η)
    (hη : ∀ k x, |yb k x - ya k x| ≤ η) (hM0 : 0 ≤ M) :
    OpLe w (Λ.L σ (fun x => κC (ptX ya yb x)))
      (2 * M / r * (d * η) + K1 (lo2 d) (hi2 d) r * M * β) := by
  obtain ⟨U, hU, hRU, hκ⟩ := hT.holo
  have hr := hT.r_pos
  refine LiftFC.bound_iv hw hFC σ hr hβ0 hβr lo_le_hi2 (Xs ya yb) (Xs_box ha hb)
    (Xs_err Λ σ hea heb) hU hRU hκ.differentiableOn
    (fun ζ hζ => hT.bound ζ (polyBdry_subset_polyRect hr.le lo_le_hi2 hζ)) (by positivity)
    fun x => ?_
  have h := kappa_pt_le hT (y := fun k => ya k x) (y' := fun k => yb k x) (fun k => ha k x)
    (fun k => hb k x)
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  calc ∑ i, |yb i x - ya i x| ≤ ∑ _i : Fin d, η := sum_le_sum fun i _ => hη i x
    _ = d * η := by simp

/-- **S8.20 (size of the offset)**: `‖w̃_i‖ ≤ C_w(η, β)` if the children are `η`-close. -/
theorem offset_size (hd : 2 ≤ d) (hw : ∀ x, 0 ≤ w x) {Λ : LiftSys ι w} (hFC : LiftFC Λ)
    (σ : Bool) {P : CmpData d ι} (H : CmpHyp P) {Yr : Word d → ι → ℝ}
    (hYr : ∀ q x, Yr q x ∈ Icc (0 : ℝ) 2) {β : ℝ} (hβ0 : 0 ≤ β)
    (h1 : TrialSub Λ P.Y1 β) (h2 : TrialSub Λ P.Y2 β) (hr : TrialSub Λ Yr β)
    {bC : Fin d → (Fin (d + d) → ℂ) → ℂ} {r M : ℝ} (hb : HoloB bC r M) (hβr : β ≤ r / 4)
    (y : Word d) {η : ℝ} (hη0 : 0 ≤ η)
    (h12 : ∀ k x, |P.Y2 (y ++ [k]) x - P.Y1 (y ++ [k]) x| ≤ η)
    (h1r : ∀ k x, |P.Y1 (y ++ [k]) x - Yr (y ++ [k]) x| ≤ η) (i : Fin d) :
    OpLe w (Λ.Lr σ (wS P Yr y i)) (CwOff d r M η β) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hb.bound i _ (qst_mem hd hb.r_pos.le))
  have ea : ∀ k, OpLe w (Λ.err σ (P.Y1 (y ++ [k]))) β := fun k v => TrialSub.nrm_le hw hβ0 h1 σ _ v
  have eb : ∀ k, OpLe w (Λ.err σ (P.Y2 (y ++ [k]))) β := fun k v => TrialSub.nrm_le hw hβ0 h2 σ _ v
  have er : ∀ k, OpLe w (Λ.err σ (Yr (y ++ [k]))) β := fun k v => TrialSub.nrm_le hw hβ0 hr σ _ v
  have hA := kap_lift_le hw hFC σ (trans1 hd hb i) (ya := chA P y) (yb := chB P y)
    (fun k x => H.box1 _ x) (fun k x => H.box2 _ x) hβ0 hβr ea eb hη0 h12 (by linarith)
  have hB := kap_lift_le hw hFC σ (trans2 hd hb i) (ya := fun k => Yr (y ++ [k]))
    (yb := chA P y) (fun k x => hYr _ x) (fun k x => H.box1 _ x) hβ0 hβr er ea hη0
    (fun k x => h1r k x) (by linarith)
  intro u
  have e : Λ.Lr σ (wS P Yr y i) u =
      -(Λ.L σ (fun x => kap1 bC i (ptX (chA P y) (chB P y) x)) u +
        Λ.L σ (fun x => kap2 bC i (ptX (fun k => Yr (y ++ [k])) (chA P y) x)) u) := by
    unfold LiftSys.Lr
    rw [wS_split hd hb H hYr y i]
    have e2 : (fun x => -(kap1 bC i (pr2 (P.ch1 y x) (P.ch2 y x)) +
        kap2 bC i (pr2 (refCh Yr y x) (P.ch1 y x)))) =
        -((fun x => kap1 bC i (ptX (chA P y) (chB P y) x)) +
          fun x => kap2 bC i (ptX (fun k => Yr (y ++ [k])) (chA P y) x)) := rfl
    rw [e2, Λ.map_neg, Λ.map_add]; rfl
  rw [e]
  have hneg : ∀ z : ι → ℂ, nrm w (-z) = nrm w z := fun z => by unfold nrm; rw [nsq_neg]
  rw [hneg]
  refine (nrm_add_le hw _ _).trans ?_
  have hAu := hA u
  have hBu := hB u
  have hcw : CwOff d r M η β * nrm w u = (2 * (4 * M) / r * (d * η) +
      K1 (lo2 d) (hi2 d) r * (4 * M) * β) * nrm w u +
      (2 * (4 * M) / r * (d * η) + K1 (lo2 d) (hi2 d) r * (4 * M) * β) * nrm w u := by
    unfold CwOff; ring
  rw [hcw]
  exact add_le_add hAu hBu

/-- **S8.20 with hitting probabilities**: `‖w̃_i‖ ≤ C_w(2√(da), β)` at a row `y` live for the
target comparison `P₁` and the reference comparison `P₂ = (Yr, Y¹)`, where both nonzero-stop
probabilities are `≤ a`. -/
theorem offset_size_hit (hd : 2 ≤ d) (hw : ∀ x, 0 ≤ w x) {Λ : LiftSys ι w} (hFC : LiftFC Λ)
    (σ : Bool) {P1 P2 : CmpData d ι} (H1 : CmpHyp P1) (H2 : CmpHyp P2) (h21 : P2.Y2 = P1.Y1)
    {β : ℝ} (hβ0 : 0 ≤ β) (h1 : TrialSub Λ P1.Y1 β) (h2 : TrialSub Λ P1.Y2 β)
    (hr : TrialSub Λ P2.Y1 β) {bC : Fin d → (Fin (d + d) → ℂ) → ℂ} {r M : ℝ}
    (hb : HoloB bC r M) (hβr : β ≤ r / 4) {y : Word d} (hy1 : P1.stop y = false)
    (hy2 : P2.stop y = false) (n : ℕ) {a : ℝ}
    (hρ1 : tE P1.stop (nzStop P1) y (n + 1) ≤ a) (hρ2 : tE P2.stop (nzStop P2) y (n + 1) ≤ a)
    (i : Fin d) :
    OpLe w (Λ.Lr σ (wS P1 P2.Y1 y i)) (CwOff d r M (2 * √(d * a)) β) := by
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hmono : ∀ ρ, ρ ≤ a → 2 * √(d * ρ) ≤ 2 * √(d * a) := fun ρ hρ => by
    have := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hρ hd0); linarith
  refine offset_size hd hw hFC σ H1 (fun q x => H2.box1 q x) hβ0 h1 h2 hr hb hβr y
    (by positivity) (fun k x => (pointwise_child hd H1 hy1 n k x).trans (hmono _ hρ1))
    (fun k x => ?_) i
  have := (pointwise_child hd H2 hy2 n k x).trans (hmono _ hρ2)
  rw [h21] at this
  exact this

/-- The offset part of the second-row seminorm squared, both signs:
`wPart(v)(y) = Σ_σ Σ_i ‖w̃^σ_i v‖²`. -/
def wPart (Λ : LiftSys ι w) (P : CmpData d ι) (Yr : Word d → ι → ℝ) (v : ι → ℂ) (y : Word d) :
    ℝ :=
  ∑ σ : Bool, ∑ i, nsq w (Λ.Lr σ (wS P Yr y i) v)

lemma wPart_nonneg (hw : ∀ x, 0 ≤ w x) (Λ : LiftSys ι w) (P : CmpData d ι)
    (Yr : Word d → ι → ℝ) (v : ι → ℂ) (y : Word d) : 0 ≤ wPart Λ P Yr v y :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => nsq_nonneg hw _

/-- Crude per-row bound: `wPart(v) ≤ 2d C_w² ‖v‖²` where `‖w̃^σ_i‖ ≤ C_w`. -/
lemma wPart_crude (hw : ∀ x, 0 ≤ w x) (Λ : LiftSys ι w) (P : CmpData d ι)
    (Yr : Word d → ι → ℝ) (y : Word d) {Cw : ℝ}
    (h : ∀ σ i, OpLe w (Λ.Lr σ (wS P Yr y i)) Cw) (v : ι → ℂ) :
    wPart Λ P Yr v y ≤ 2 * d * Cw ^ 2 * nsq w v := by
  unfold wPart
  have hterm : ∀ σ i, nsq w (Λ.Lr σ (wS P Yr y i) v) ≤ Cw ^ 2 * nsq w v := fun σ i => by
    have := nsq_le_of_nrm_le hw (h σ i v)
    rwa [mul_pow, nrm_sq hw] at this
  calc ∑ σ : Bool, ∑ i, nsq w (Λ.Lr σ (wS P Yr y i) v)
      ≤ ∑ _σ : Bool, ∑ _i : Fin d, Cw ^ 2 * nsq w v :=
        sum_le_sum fun σ _ => sum_le_sum fun i _ => hterm σ i
    _ = 2 * d * Cw ^ 2 * nsq w v := by simp; ring

end CriticalCounting.Walks.Prop31.Sec8
