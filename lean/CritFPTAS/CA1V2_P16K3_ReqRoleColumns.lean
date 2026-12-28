import CritFPTAS.CA1V2_P16K3_ReqRoleIncoming

/-! # The incoming tree budget

A receiver contributes its actual size. The sending modes can be summed
independently of it, since their geometric length decay survives summing
over clipped rows and bare scalar labels. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRole
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 P16K P16K2Skeptic.DartCX
open altAgy altAgy.W2 ReqLand D0.Time SC.Hrel
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 4096
variable {d t m : ℕ} {p : Par} {P : ReqSeries.Rates} {ν : ℝ}

/-- Coefficient chosen before the quadrature, instance and receiver. -/
def columnC (d D : ℕ) (C : ℝ) :=
  1 + 240 * ((16 + 2 * P25.Volume.cap d D : ℕ) : ℝ) * C * g4 d (D+1) (extPrice d)

theorem columnC_pos (d D : ℕ) {C : ℝ} (hc : 0 ≤ C) : 0 < columnC d D C := by
  have hg : 0 ≤ g4 d (D+1) (extPrice d) :=
    (show (0:ℝ) ≤ 2 by norm_num).trans (g4_ge _ _ _)
  unfold columnC
  positivity

theorem Mode.card_ten (P : ReqSeries.Rates) (T : Finset Mode) (ht : ∀ M ∈ T, M.Valid P)
    (b : ReqSeries.Code) :
    ((T.filter fun M => M.code = b).card : ℝ) ≤ 240 * (ReqSeries.X P b : ℝ)^10 := by
  have h : 1 ≤ ReqSeries.X P b := by
    rcases b with ⟨n,l,G,m,g,r⟩|⟨H,m,g,r⟩ <;> simp only [ReqSeries.X,ReqSeries.size] <;> omega
  exact_mod_cast (Mode.card P T ht b).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right h (by decide : 5 ≤ 10)))

theorem Mode.columns (hp : ReqSeries.Ready P) (hν : 0 ≤ ν)
    (d D : ℕ) (C : ℝ) (hc : 0 ≤ C) (hcap : ν ≤ ReqSeries.cap P (columnC d D C) P.σ)
    (T : Finset Mode) (V : Mode → ℝ) (z : Atom d t)
    (ht : ∀ M ∈ T, M.Valid P)
    (hv : ∀ M ∈ T, V M ≤ (((16 + 2 * P25.Volume.cap d D) * receiverSize z : ℕ) : ℝ) *
      (C * ReqSeries.price P ν M.code * g4 d (D+1) (extPrice d))) :
    ∑ M ∈ T, V M ≤ P.σ * receiverSize z := by
  let B := ((16 + 2 * P25.Volume.cap d D : ℕ) : ℝ) * C * g4 d (D+1) (extPrice d)
  have hC := columnC_pos d D hc
  obtain ⟨hD,hU⟩ := ReqSeries.budget hp hC hp.hσ.le hcap
  have hg : 0 ≤ g4 d (D+1) (extPrice d) :=
    (show (0:ℝ) ≤ 2 by norm_num).trans (g4_ge _ _ _)
  have hb : 0 ≤ B := by unfold B; positivity
  refine (ReqSeries.menu hp hν hD T Mode.code V (by norm_num : (0:ℝ) ≤ 240)
    (mul_nonneg hb (Nat.cast_nonneg (α := ℝ) (receiverSize z)))
    (fun b _ => Mode.card_ten P T ht b) ?_).trans ?_
  · intro M hM
    refine (hv M hM).trans_eq ?_
    unfold B
    rw [Nat.cast_mul]
    ring
  · have hc' : 240 * B ≤ columnC d D C := by unfold B columnC; linarith only
    have hu := ReqSeries.U_pos hp
    calc
      _ = (240 * B * ReqSeries.U P * Real.sqrt ν) * receiverSize z := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc' hu.le)
          (Real.sqrt_nonneg _)).trans hU) (Nat.cast_nonneg _)

/-- A bound for unraised fibres pays the receiver size tilt once per
sending mode. The same representative is used for all receiving roles. -/
theorem Mode.tree_budget (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (x : Instc d) (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)
    (hx : OK (plan hd Q ε h).K ε p x) (hw : x.P.live w)
    (hp : ReqSeries.Ready P) (hν : 0 ≤ ν)
    (C : ℝ) (hc : 0 ≤ C)
    (hcap : ν ≤ ReqSeries.cap P (columnC d (plan hd Q ε h).block.Dc C) P.σ)
    (S : Finset (Atom d x.t)) (q : Atom d x.t → D4.Inc d)
    (b : Atom d x.t → Mode) (W : Atom d x.t → ℝ) (z : Atom d x.t)
    (hW : ∀ u ∈ S, 0 ≤ W u)
    (hS : ∀ u ∈ S, Supported x w (q u) ∧ (b u).Shape (plan hd Q ε h) x w (q u) ∧
      D4.demand (q u).1 = true)
    (hmem : ∀ u ∈ S, u.row = some (q u) ∧ sends u z ∧
      ∃ γ, ReqSelf.goodSelf hd Q ε h p x w η γ ∧ u ∈ ReqRole.encode γ ∧ z ∈ ReqRole.encode γ)
    (hs : ∀ u ∈ S, (b u).Valid P ∧ receiverSize u ≤ ReqSeries.X P (b u).code)
    (fee : Mode → ℝ) (hn : ∀ M, 0 ≤ fee M)
    (hfee : ∀ M ∈ S.image b, Real.exp (P.σ * (ReqSeries.X P M.code : ℝ)) * fee M *
      Real.exp (-(64 * D0.beta hd ε) * M.m) ≤ ReqSeries.price P ν M.code)
    (hfibre : ∀ T ⊆ S, ∀ M r, (∀ u ∈ T, q u = r ∧ b u = M) →
      (∑ u ∈ T, W u) ≤ C * fee M * nominal d M.m) :
    ∑ u ∈ S, W u * Real.exp (P.σ * receiverSize u) ≤ P.σ * receiverSize z := by
  let L := plan hd Q ε h
  let V (u : Atom d x.t) := W u * Real.exp (P.σ * receiverSize u)
  have hv (M) (hM : M ∈ S.image b) : M.Valid P := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hM
    exact (hs u hu).1
  rw [← sum_fiberwise_of_maps_to (g := b) (t := S.image b) (fun _ hu => mem_image_of_mem _ hu)]
  refine Mode.columns hp hν d L.block.Dc C hc hcap (S.image b)
    (fun M => ∑ u ∈ S with b u = M, V u) z hv ?_
  intro M hM
  let T := S.filter fun u => b u = M
  let E := Real.exp (P.σ * (ReqSeries.X P M.code : ℝ))
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hT (u) (hu : u ∈ T) : u ∈ S ∧ b u = M := mem_filter.mp hu
  have hT' (u) (hu : u ∈ T) : Supported x w (q u) ∧ M.Shape L x w (q u) ∧
      D4.demand (q u).1 = true := by
    rw [← (hT u hu).2]
    exact hS u (hT u hu).1
  have hF (r) (_ : r ∈ T.image q) :
      (∑ u ∈ T with q u = r, V u) ≤ E * (C * fee M) * nominal d M.m := by
    have sub : T.filter (fun u => q u = r) ⊆ S :=
      (filter_subset _ _).trans (filter_subset _ _)
    rw [mul_assoc E]
    refine le_trans (b := E * ∑ u ∈ T with q u = r, W u) ?_
      (mul_le_mul_of_nonneg_left (hfibre _ sub M r fun u hu =>
        ⟨(mem_filter.mp hu).2,(hT u (mem_filter.mp hu).1).2⟩) hE)
    rw [mul_sum]
    refine sum_le_sum fun u hu => ?_
    have he := (hs u (sub hu)).2
    rw [(hT u (mem_filter.mp hu).1).2] at he
    dsimp only [V]
    rw [mul_comm E]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr he) hp.hσ.le)) (hW u (sub hu))
  refine (Mode.incoming_sum hd Q ε h x w η hx hw M T q V z (E * (C * fee M))
    (mul_nonneg hE (mul_nonneg hc (hn M))) hT' hF
    (fun u hu => hmem u (hT u hu).1)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hg : 0 ≤ g4 d (L.block.Dc+1) (extPrice d) :=
    (show (0:ℝ) ≤ 2 by norm_num).trans (g4_ge _ _ _)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hfee M hM) hc) hg)
  dsimp only [E,L]
  ring

end CritFPTAS.CA1V2J.P16.P16K3.ReqRole
end
