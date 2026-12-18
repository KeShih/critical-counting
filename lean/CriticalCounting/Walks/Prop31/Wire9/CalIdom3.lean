import CriticalCounting.Walks.Prop31.Wire9.CalIdom2

/-!
# Walks Prop 3.1, lane L17 (Wire9): `Itr(γ|_k) = Icont γ k` before the stop

See `CalIdom.lean` / `CalIdom2.lean`. Main statement **`hIdom_cont`** (the input `hIdom` of
`rb_tree` for L13's `I = Icont`, with `T = S_*` and the markers `M0c`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Wire9

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale CriticalCounting.Walks.Prop31.Word
  CriticalCounting.Walks.Prop31.Transport CriticalCounting.Walks.Prop31.Glue
  CriticalCounting.Walks.Prop31.Sec8 CriticalCounting.Walks.Prop31.Away

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) (Sst : Finset V) {m : ℕ} {ℓ : Fin m → ℕ}
  (σ : Fin m → Dart V d) (ρ : Anova.PW (fun j => Word d (ℓ j))) (c0 : Ctx V d (Supp ρ))

namespace Ctx'

variable (p : Pref d) (j : Fin m) (χ : Word d (ℓ j)) (t : ℕ)

/-- **`hIdom` for L13's `I = Icont`.** -/
theorem hIdom_cont (hτ1 : c0.τ₀ ≤ 1) (hst : c0.st.S ⊆ Sst)
    (hρw : (ctxOf σ ρ c0 p j).ρw = rhoS ρ) (hα : 0 < (ctxOf σ ρ c0 p j).α) (R₀ W : ℕ) (cc : ℝ) (H : ℕ) (γ : Word d H) (k : ℕ)
    (hk : k < (ctxOf σ ρ c0 p j).cSig P χ t γ) :
    Itr P (ctxOf σ ρ c0 p j) χ t hα Sst R₀ cc (M0c P Sst σ ρ c0 p j χ t R₀ W) (pl [] γ k) ≤
      Icont P Sst σ ρ c0 cc R₀ W Sst H p j t χ γ k := by
  classical
  set c := ctxOf σ ρ c0 p j with hcdef
  have hkH : k ≤ H := hk.le.trans (by unfold Ctx.cSig; exact hitTime_le _ _)
  have hns : ∀ k' ≤ k, ¬ c.cStop P χ t γ k' := by
    intro k' hk'
    unfold Ctx.cSig at hk
    exact not_of_lt_hitTime (T := H) (by omega)
  -- the root dart and liveness of the prefix
  obtain ⟨bt₀, hbt₀, -, -, -⟩ := nonstop_site P c χ t γ 0 hτ1 (hns 0 (Nat.zero_le _))
  have hw0 : wDart P (σ j) χ t = some bt₀ := hbt₀
  have hlive := live_of_lt_cSig P Sst σ ρ c0 hst p j χ t hw0 γ hk hkH
  have hcst : cstF P Sst σ c0.D j χ t = ⟨(Sst \ c0.D) \ emit P (σ j) χ t, bt₀.1, bt₀.2⟩ :=
    cst_of_wDart P hw0
  have hL : Live P ((Sst \ c0.D) \ emit P (σ j) χ t) (some bt₀) (pre γ k hkH) := by
    rw [hcst] at hlive; exact (runF_isSome_iff P _ _ _ _).1 hlive
  have hli : liveI P Sst σ ρ c0 j χ t k (pre γ k hkH) = 1 := by
    simp [liveI, hlive]
  -- the site is `endV`
  have hdrt : drt P (some bt₀) (pre γ k hkH) k = c.cDart P χ t γ k := by
    rw [← cDart_pre P ρ t c χ γ hkH]
    simp [Ctx.cDart, c, ctxOf, hw0]
  obtain ⟨bt, hbt⟩ := Option.isSome_iff_exists.1 (Live.drt_isSome P hL k)
  have hend : endV P (cstF P Sst σ c0.D j χ t) k (pre γ k hkH) = bt.1 := by
    have := endV_of_live P hL
    rw [hbt] at this
    rw [hcst]; simpa using this.symm
  have htb : tβ P c χ t (pl [] γ k) = some bt := by
    rw [tβ_pl P c χ t γ hkH, ← hdrt, hbt]
  -- the stop indicator of the return term
  have hgood : goodP P σ ρ c0 p j χ t k (pre γ k hkH) := fun s' hs' h =>
    hns s' hs' ((cStop_pre P ρ t c χ γ hkH hs').1 h)
  -- the norms
  have hZ : nsq (piW (rhoS ρ) c.s) (Zt P c χ t hα (pl [] γ k)) = c.cZ P χ t (pre γ k hkH) k ^ 2 := by
    have hw : ∀ a, 0 ≤ piW (rhoS ρ) c.s a := fun a => (piW_pos (rhoS_pos ρ) _ a).le
    rw [← nrm_sq hw, ← cZ_eq P c χ t hρw hα γ hkH, cZ_pre P ρ t c χ γ hkH]
  have hJ : ∀ z, nsq (piW (rhoS ρ) c.s) ((liftSysL6 (rhoS_pos ρ) c.s hα).L (sgnB c.sg)
      (cx (maskS c.Dw ∅ z c.s)) (Zt P c χ t hα (pl [] γ k))) = zJ P Sst σ ρ c0 p j χ t k (pre γ k hkH) z := by
    intro z
    rw [nsq_mask_Zt P ρ c χ t hρw hα (pl [] γ k) z, zJ, hli, one_mul]
    have e1 : c.cWf P χ t (wordOf (pl [] γ k)) (pl [] γ k).length = c.cWf P χ t (pre γ k hkH) k := by
      exact (tWf_pl P c χ t γ hkH).trans (cWf_pre P ρ t c χ γ hkH).symm
    have e2 : c.cSite P χ t (wordOf (pl [] γ k)) (pl [] γ k).length = c.cSite P χ t (pre γ k hkH) k := by
      rw [cSite_pre P ρ t c χ γ hkH]
      show ((tβ P c χ t (pl [] γ k)).map Prod.fst) = _
      rw [tβ_pl P c χ t γ hkH]
    rw [e1, e2]
    rfl
  have hkW : ∀ z ∈ Sst, kW P c χ t Sst R₀ (pl [] γ k) z =
      Kle (Geom.onSet G Sst) d R₀ (endV P (cstF P Sst σ c0.D j χ t) k (pre γ k hkH)) z := by
    intro z hz
    simp only [kW, htb, if_pos hz, hend]
  have hM : M0c P Sst σ ρ c0 p j χ t R₀ W (pl [] γ k) =
      (∑ z ∈ c0.D, Kle (Geom.onSet G Sst) d R₀ (endV P (cstF P Sst σ c0.D j χ t) k (pre γ k hkH)) z) +
      (∑ z, Kle (Geom.onSet G Sst) d R₀ (endV P (cstF P Sst σ c0.D j χ t) k (pre γ k hkH)) z *
        Aχ P σ j χ z) + retM P Sst σ ρ c0 W p j χ t k (pre γ k hkH) := by
    rw [pl_nil γ hkH]
    exact transport_ofFn (fun n w => (∑ z ∈ c0.D, Kle (Geom.onSet G Sst) d R₀
      (endV P (cstF P Sst σ c0.D j χ t) n w) z) + (∑ z, Kle (Geom.onSet G Sst) d R₀
      (endV P (cstF P Sst σ c0.D j χ t) n w) z * Aχ P σ j χ z) +
      retM P Sst σ ρ c0 W p j χ t n w) (pre γ k hkH)
  -- assemble
  refine le_of_eq ?_
  unfold Icont
  rw [dif_pos hkH]
  unfold Itr Jn i0N retN zN
  try simp only [← hcdef]
  rw [if_pos hgood, hli, one_mul, hM, hZ]
  have hnil : (pl [] γ k = []) ↔ k = 0 := by
    rw [← List.length_eq_zero_iff, pl_length γ hkH]
  have hsum : ∑ z ∈ Sst, kW P c χ t Sst R₀ (pl [] γ k) z *
      nsq (piW (rhoS ρ) c.s) ((liftSysL6 (rhoS_pos ρ) c.s hα).L (sgnB c.sg)
        (cx (maskS c.Dw ∅ z c.s)) (Zt P c χ t hα (pl [] γ k))) =
      ∑ z ∈ Sst, Kle (Geom.onSet G Sst) d R₀ (endV P (cstF P Sst σ c0.D j χ t) k (pre γ k hkH)) z *
        zJ P Sst σ ρ c0 p j χ t k (pre γ k hkH) z :=
    sum_congr rfl fun z hz => by rw [hkW z hz, hJ z]
  rw [hsum]
  by_cases h0 : k = 0
  · rw [if_pos (hnil.2 h0), if_pos h0]; ring
  · rw [if_neg (fun h => h0 (hnil.1 h)), if_neg h0]; ring

end Ctx'

end CriticalCounting.Walks.Prop31.Wire9
