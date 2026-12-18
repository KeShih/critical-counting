import CriticalCounting.Walks.Prop31.Wire9.CalLive

/-!
# Walks Prop 3.1, lane L17 (Wire9): (eq:car) for the extra term of the seminorm (B4.3.1)

Paper (§9.3, tex 826–829): "From any subtree root its expected sum is bounded by
`C α² (G K s̄)(root) ⪯ α²` for unit `w`, by (eq:J) and (eq:bubble)."

Blueprint B4.3.1 (eq:Jextra): from every node of the continuation tree and every fixed `u`,
`E Σ_{s} Σ_± Σ_z K(y_s,z) ‖(J̃^±_z − J_z) u‖² ≤ 2 · 4α²(R₀+1)K_d ℓ · B · ‖u‖²`, where
`B ≥ Σ_z G(x,z) s̄(z)` on `S_*`. Lane L14's `jextra_sum` gives the bound for the full live tree of
a directed root; here the stopped L4-tree sum is reduced to it (`tS_le_words`, `live_below`).

## Main statements
* `nsq_err_mask`: L12's `LiftSys` error of the mask on `𝒜_s` is L6's `‖(J̃ − J)ũ‖²`.
* `calDx_sq_jx`: at a node with a live dart, `Dx_y(u)² = Σ_± jx(y_s, ũ)` (L14's `jx`).
* **`car_Dx`**: (eq:car) for `Dx` from every subtree root.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Wire9

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale CriticalCounting.Walks.Prop31.Word
  CriticalCounting.Walks.Prop31.Transport CriticalCounting.Walks.Prop31.Glue
  CriticalCounting.Walks.Prop31.Sec8 CriticalCounting.HardCore.Walk

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) {m : ℕ} {ℓ : Fin m → ℕ}
  (ρ : Anova.PW (fun j => Word d (ℓ j))) {α : ℝ} (hα : 0 < α) (s : ℕ)

/-- The mask error in L12's model is L6's mask error. -/
lemma nsq_err_mask (Dw : ∀ j, Supp ρ j → Finset V) (z : V) (σ' : Bool) (u : AsgS (Supp ρ) s → ℂ) :
    nsq (piW (rhoS ρ) s) ((liftSysL6 (rhoS_pos ρ) s hα).err σ' (maskS Dw ∅ z s) u) =
      nrm2 (rhoS ρ) s (fun a => lift (rhoS ρ) α s (sgnOf σ') (mask Dw ∅ z) (extZ s u) a -
        mulF (mask Dw ∅ z) (extZ s u) a) := by
  rw [nrm2_eq (rhoS_pos ρ) s]
  congr 1
  have hcx : cx (maskS Dw ∅ z s) = res s (mask Dw ∅ z) := by
    funext a; simp [cx, res, mask_eq_maskS]
  have hL := liftSysL6_L (rhoS_pos ρ) s hα (sgnOf σ') (mask Dw ∅ z) (extZ s u)
  rw [sgnB_sgnOf, res_extZ] at hL
  simp only [LiftSys.err, LinearMap.sub_apply, LiftSys.Lr, hcx, hL, dgL_apply]
  funext a
  simp only [Pi.sub_apply, res, dg, mulF, mask_eq_maskS]
  congr 2
  conv_lhs => rw [← res_extZ s u]
  rfl

namespace Ctx'

variable (c : Ctx V d (Supp ρ)) {L : ℕ} (χ : Word d L) (t : ℕ)

/-- **`Dx_y(u)² = Σ_± jx(y_s, ũ)`** at a node whose dart vertex is `y`. -/
lemma calDx_sq_jx (Sst : Finset V) (R₀ : ℕ) (y : List (Fin d)) {bt : Dart V d}
    (hbt : tβ P c χ t y = some bt) (u : AsgS (Supp ρ) s → ℂ) :
    calDx P c χ t (fun a => (piW_pos (rhoS_pos ρ) s a).le) (liftSysL6 (rhoS_pos ρ) s hα)
        Sst R₀ y u ^ 2 =
      ∑ σ' : Bool, Away.jx G d (rhoS ρ) α s (sgnOf σ') c.Dw Sst R₀ bt.1 (extZ s u) := by
  rw [calDx_sq, Fintype.sum_prod_type]
  refine sum_congr rfl fun σ' _ => ?_
  unfold Away.jx kW
  rw [hbt]
  simp only
  rw [← sum_filter_add_sum_filter_not univ (fun z => z ∈ Sst)]
  have h0 : ∑ z ∈ univ.filter (fun z => z ∉ Sst), (if z ∈ Sst then
      Away.Kle (Geom.onSet G Sst) d R₀ bt.1 z else 0) *
      nsq (piW (rhoS ρ) s) ((liftSysL6 (rhoS_pos ρ) s hα).err σ' (maskS c.Dw ∅ z s) u) = 0 :=
    sum_eq_zero fun z hz => by rw [if_neg (mem_filter.1 hz).2, zero_mul]
  rw [h0, add_zero, filter_mem_eq_inter, univ_inter]
  refine sum_congr rfl fun z hz => ?_
  rw [if_pos hz, nsq_err_mask ρ hα s]

/-- **(eq:car) for the extra term** from every subtree root. -/
theorem car_Dx (hd : 2 ≤ d) (hinj : PortInj P) (hτ1 : c.τ₀ ≤ 1) {Sst : Finset V}
    (hstS : c.st.S ⊆ Sst) {q₀ : V} (hq₀ : P.nbr c.σ₀.1 c.σ₀.2 = some q₀) (hq₀D : q₀ ∈ c.D)
    (R₀ : ℕ) (sb : V → ℝ) (hsb : ∀ z, 0 ≤ sb z)
    (hcov : ∀ z ∈ Sst, ∑ j, ∑ ω, rhoS ρ j ω * (if z ∈ c.Dw j ω then 1 else 0) ≤ sb z)
    (hsmall : ∀ z ∈ Sst, α * √(sb z) ≤ 1) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ x ∈ Sst, ∑ z ∈ Sst, green (Geom.onSet G Sst) d x z * sb z ≤ B)
    (q : List (Fin d)) (n : ℕ) (u : AsgS (Supp ρ) s → ℂ) :
    tS (tstop P c χ t) (fun y => calDx P c χ t (fun a => (piW_pos (rhoS_pos ρ) s a).le)
        (liftSysL6 (rhoS_pos ρ) s hα) Sst R₀ y u ^ 2) q n ≤
      2 * (4 * α ^ 2 * ((R₀ + 1) * (bubbleConst d * Geom.ell (Fintype.card V))) * B) *
        nsq (piW (rhoS ρ) s) u := by
  classical
  set hw : ∀ a, 0 ≤ piW (rhoS ρ) s a := fun a => (piW_pos (rhoS_pos ρ) s a).le
  set Λ := liftSysL6 (rhoS_pos ρ) s hα
  set CK := (R₀ + 1) * (bubbleConst d * Geom.ell (Fintype.card V))
  have hCK : 0 ≤ CK := by
    have := Geom.bubbleConst_pos d; have := Geom.ell_pos (Fintype.card V); positivity
  have hu := nsq_nonneg hw u
  have hRHS : 0 ≤ 2 * (4 * α ^ 2 * CK * B) * nsq (piW (rhoS ρ) s) u := by positivity
  by_cases hq : tstop P c χ t q = true
  · rw [tS_of_stop _ hq]; exact hRHS
  have hq' : tstop P c χ t q = false := by simpa using hq
  obtain ⟨bt, hbt, hbR, -, -⟩ := nonstop_site P c χ t (wordOf q) q.length hτ1
    (not_cStop_of_tstop P c χ t hq' le_rfl)
  have hbt' : tβ P c χ t q = some bt := hbt
  obtain ⟨u₁, hu₁, hu₁R⟩ := tβ_pred P c χ t hq₀ hq₀D q hbt'
  have hRS : tR P c χ t q ⊆ Sst := fun z hz => by
    simp only [tR, Ctx.cR, cRes, Ctx.Rt, wRes, mem_sdiff] at hz
    exact hstS (pSet_subset P c.st c.p hz.1.1.1)
  set st : HState V d := ⟨tR P c χ t q, bt.1, bt.2⟩
  refine (tS_le_words _ (fun y => sq_nonneg _) n q).trans ?_
  have hterm : ∀ k (r : Fin k → Fin d),
      ((d : ℝ)⁻¹) ^ k * (if tstop P c χ t (q ++ List.ofFn r) = true then 0 else
        calDx P c χ t hw Λ Sst R₀ (q ++ List.ofFn r) u ^ 2) ≤
      ∑ σ' : Bool, Hist.mu P st k r *
        Away.jx G d (rhoS ρ) α s (sgnOf σ') c.Dw Sst R₀ (Away.endV P st k r) (extZ s u) := by
    intro k r
    split_ifs with hs
    · rw [mul_zero]
      exact sum_nonneg fun σ' _ => mul_nonneg (Hist.mu_nonneg _ _ _ _)
        (sum_nonneg fun z _ => mul_nonneg (Away.Kle_nonneg _ _ _ _) (nrm2_nonneg (rhoS_pos ρ) _ _))
    · have hL := live_below P c χ t hτ1 q hbt' r (by simpa using hs)
      have hlive := (runF_isSome_iff P _ bt.1 bt.2 r).2 hL
      have hmu : Hist.mu P st k r = ((d : ℝ)⁻¹) ^ k := by simp [Hist.mu, st, hlive]
      have hend := endV_of_live P hL
      obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.1 (Live.drt_isSome P hL k)
      have hb1 : b'.1 = Away.endV P st k r := by
        rw [hb'] at hend; simpa using hend
      have htb : tβ P c χ t (q ++ List.ofFn r) = some b' := by rw [tβ_append, hbt', hb']
      rw [calDx_sq_jx P ρ hα s c χ t Sst R₀ _ htb, mul_sum, hmu, hb1]
  calc _ ≤ ∑ k ∈ range n, ∑ r : Fin k → Fin d, ∑ σ' : Bool, Hist.mu P st k r *
        Away.jx G d (rhoS ρ) α s (sgnOf σ') c.Dw Sst R₀ (Away.endV P st k r) (extZ s u) :=
        sum_le_sum fun k _ => sum_le_sum fun r _ => hterm k r
    _ = ∑ σ' : Bool, ∑ k ∈ range n, ∑ r : Fin k → Fin d, Hist.mu P st k r *
        Away.jx G d (rhoS ρ) α s (sgnOf σ') c.Dw Sst R₀ (Away.endV P st k r) (extZ s u) := by
        rw [sum_comm]; exact sum_congr rfl fun k _ => sum_comm
    _ ≤ ∑ _σ' : Bool, 4 * α ^ 2 * CK * B * nsq (piW (rhoS ρ) s) u := by
        refine sum_le_sum fun σ' _ => ?_
        have h := Away.jextra_sum P hd (degree_le_of_portNumbering P) hinj (rhoS_pos ρ) hα s
          (sgnOf σ') c.Dw hRS hbR hu₁ hu₁R R₀ n sb hsb hcov hsmall (extZ s u)
        refine h.trans ?_
        rw [nrm2_eq (rhoS_pos ρ) s, res_extZ]
        have hα2 : 0 ≤ 4 * α ^ 2 * CK := by positivity
        have := hB bt.1 (hRS hbR)
        calc 4 * α ^ 2 * CK * (∑ z ∈ Sst, green (Geom.onSet G Sst) d bt.1 z * sb z) *
              nsq (piW (rhoS ρ) s) u
            ≤ 4 * α ^ 2 * CK * B * nsq (piW (rhoS ρ) s) u := by gcongr
          _ = _ := rfl
    _ = 2 * (4 * α ^ 2 * CK * B) * nsq (piW (rhoS ρ) s) u := by
        simp only [sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul]; push_cast; ring

end Ctx'

end CriticalCounting.Walks.Prop31.Wire9
