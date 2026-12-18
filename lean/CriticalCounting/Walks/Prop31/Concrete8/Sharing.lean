import CriticalCounting.Walks.Prop31.Concrete8.Rho
import CriticalCounting.Walks.Prop31.Concrete8.FixSim

/-!
# Concrete8/Sharing: Lemma 8.1 (eq:sharing) and the individual bound on the concrete objects

Lane L15. Paper (§8, Lemma 8.1, tex 637–643):

> Take a simple word `(X_j)` with `b(N_all) ≤ S` satisfying Lemma 5.2 for the inverse polynomial
> chosen below. At each index emit a subset of `N_j` containing `X_j`. For a directed query at `y`
> use a common fixed prior, the earlier emissions, and possibly extra sites of `N_j`. … Under
> (eq:trial) within the prior range described above, `Σ_j ‖U_j u‖²/(h_j+δ) ⪯ ‖u‖²` (eq:sharing).
> … Hence (eq:back) bounds each individual summand by `C‖u‖²` without the partition assumption.

## Statements
* `Small81 …` — the smallness conditions of L8's `lemma81_simC` (chord, first and second factors,
  `Θ₀`, cutoff), as one `Prop` in the parameters `β, γ_J, a, ε₀, ε_w, δ, γ, γ₁, γ₂, σ₁`
  (discharged from `L` in `Const.lean`).
* **`sharing_C`**: for the query start `st` (a directed start, predecessor `u₀ ∈ D_c`), a word `X`
  with an emission rule, a Lemma 5.2 partition `pd` (window `b`, mass `ε₀`), `b(N_all) ≤ S` and
  `b(D_c) ≤ V + 93S`, every retained set `J`:
  `Σ_{j∈J} ‖Z_j(root)‖²/(G_{V∖D^{(j)}}(y,z_j) + δ) ≤ P₈ ‖u‖²` with L8's explicit `P₈`
  (number of pieces `K`, `C_L = 2b+1`), via `lemma81_simC` with every graph-level hypothesis proved
  here (`Model`, `Stage`, `Pairs`, `Rho`).
* **`individual_C`**: `‖Z_j(root)‖² ≤ C'_ch (2+2β)² ‖u‖² (G_{V∖D^{(j)}}(y,z_j) + ε_w)` (no partition).

## Hypotheses carried (cross-lane or standing)
`Trial` (L6, inside Prop 6.1), the mask data `s̄` of Glue's `trialSub_mask` (Prop 6.1's (W2)),
`DirStart`, admissibility of `D_c`, the path-bound threshold `≤ S` and `b(N[y]) ≤ S`, `L ≥ 2 + log(n+2)`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalCounting.Walks.Prop31.Concrete8

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Scale
open CriticalCounting.Walks.Prop31.Glue CriticalCounting.Walks.Prop31.Lift Transport Sec8
open CriticalCounting.HardCore.Walk CriticalCounting.HardCore.Geometry

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ}

/-- **The smallness conditions of Lemma 8.1** (those of L8's `lemma81_simC`). -/
structure Small81 (d : ℕ) (hd : 2 ≤ d) (n Jc : ℕ) (β γJ a ε0 εw δ γ γ1 γ2 σ1 : ℝ) : Prop where
  β0 : 0 ≤ β
  γJ0 : 0 ≤ γJ
  γ0 : 0 ≤ γ
  γge : (2 * (2 * (d : ℝ) + 1)) ^ 2 * (d * β ^ 2 + γJ ^ 2) ≤ γ ^ 2
  γr : γ ≤ Holo.rCh d / 4
  small : T71Small n (max (CCh d) (Holo.Cch d hd)) (cCh d) γ
  γ10 : 0 ≤ γ1
  γ1s : (2 * (d : ℝ)) ^ 2 * (d * β ^ 2) ≤ γ1 ^ 2
  γ1r : γ1 ≤ Holo.rF d hd / 4
  sm1 : T71Small n (max (C1F d) (Holo.CFst d hd)) (c1F d) γ1
  Θ : CE d (Holo.CFst d hd) * (ε0 / a) ^ (2 * thetaF d) ≤ 1 / 4
  βr : β ≤ rB d / 8
  εw0 : 0 ≤ εw
  ε00 : 0 ≤ ε0
  σ0 : 0 < σ1
  σ1h : σ1 < 1 / 2
  γ20 : 0 ≤ γ2
  γ2r : γ2 ≤ Holo.rS2 d hd / 4
  Cw : CwOff d (rB d) (MB d) (2 * √(d * (a + εw))) β ≤ γ2
  sm2 : T71Small n (max (C2S d) (Holo.CSec d hd)) (c2S d σ1) γ2
  γ2c : 2 * (3 * (d : ℝ) + 1) * (2 * γJ ^ 2 + 4 * (d : ℝ) ^ 2 * β ^ 2 +
      CWin d (rB d) (MB d) (Holo.Cch d hd) β * (2 * (a + εw)) * (1 + a / (a - ε0))) ≤ γ2 ^ 2
  a0 : 0 < a
  a1 : a ≤ 1
  εa : ε0 < a
  δ0 : 0 < δ
  cut : (Jc : ℝ) * (2 * (2 + 2 * β) ^ 2 * CprCh d (Holo.Cch d hd) * εw) ≤ δ

/-- The constant of (eq:sharing) (L8's, with `C_L = 2b + 1` and `K` pieces). -/
def P8C (d : ℕ) (hd : 2 ≤ d) (β a δ σ1 : ℝ) (b : ℕ) (K : ℝ) : ℝ :=
  1 + 2 * (2 + 2 * β) ^ 2 * (32 * max (C2S d) (Holo.CSec d hd) / c2S d σ1) * a⁻¹ *
    δ ^ (2 * σ1 - 1) * (3 * CE d (Holo.CFst d hd) ^ 2 * (2 * b + 1) * K)

section Main

variable (P : PortNumbering G d) {Sst : Finset V} {m : ℕ} {ℓ : Fin m → ℕ}
  {σw : Fin m → Dart V d} {qw : Fin m → V} {ρ : Anova.PW (fun j => Word d (ℓ j))}

/-- **Lemma 8.1 (eq:sharing)** on the concrete objects, for one word with its partition. -/
theorem sharing_C (hd : 2 ≤ d) (hinj : PortInj P) {α Sp Vb β : ℝ} (hα : 0 < α) (sl : ℕ)
    (hT : (sysOf P Sst ℓ σw qw ρ).Trial α Sp sl Vb β) (hSp : 0 ≤ Sp)
    {st : HState V d} {u₀ : V} (hdir : DirStart P Sst st u₀)
    {X : List V} {E X' : ℕ → Finset V} {z : ℕ → V} {Dc : Finset V} (hE : Join.EmitOK G X E X' z)
    (hu₀ : u₀ ∈ Dc) (hq : ∀ j, qw j ∈ Dc) (hDc : AccLe G d Sst (indS Dc) (Vb + 93 * Sp))
    (hX : AccLe G d Sst (Geom.nbW G X) Sp)
    {b : ℕ} {ε0 : ℝ} {pd : PartData V} (hpd : pd.OK G d b ε0 X)
    (sbar : V → ℝ) (hs0 : ∀ z, 0 ≤ sbar z)
    (hcov : ∀ z ∈ Sst, ∑ j, ∑ ω, rhoS ρ j ω *
      (if z ∈ (sysOf P Sst ℓ σw qw ρ).Dw j ω then 1 else 0) ≤ sbar z)
    (hsmall : ∀ z ∈ Sst, α * √(sbar z) ≤ 1) {B : ℝ}
    (hB : ∀ x ∈ Sst, ∑ z, green (Geom.onSet G Sst) d x z * sbar z ≤ B) {γJ : ℝ}
    (hγJ : 4 * α ^ 2 * B ≤ γJ ^ 2)
    {L c₀ : ℝ} (hthr : Geom.pathConst d * (c₀ + 2) * L ^ 5 + Geom.cmax d ≤ Sp)
    (hloc : AccLe G d Sst (Geom.nbW G [st.x]) Sp)
    (hL : 2 + Real.log ((Fintype.card V : ℝ) + 2) ≤ L) (hc₀ : 0 ≤ c₀)
    {a δ γ γ1 γ2 σ1 : ℝ}
    {Jc : ℕ} (hsm : Small81 d hd (Fintype.card V) Jc β γJ a ε0
      (((Fintype.card V : ℝ) + 1) * Real.exp (-(c₀ * L ^ 4))) δ γ γ1 γ2 σ1)
    (sg : Bool) (u : Lift.AsgS (Supp ρ) sl → ℂ) (J : Finset (Fin X.length)) (hJc : J.card ≤ Jc) :
    ∑ j ∈ J, nsq (piW (rhoS ρ) sl)
        (Zc (liftSysL6 (rhoS_pos ρ) sl hα) sg
          (PC P st Sst Sp a (Fintype.card V) X E X' z Dc (sysOf P Sst ℓ σw qw ρ).Dw sl j) u []) /
        (Join.resG G d (univ \ Dj X E X' Dc j) st.x (z j) + δ) ≤
      P8C d hd β a δ σ1 b pd.K * nsq (piW (rhoS ρ) sl) u := by
  have : NeZero d := ⟨by omega⟩
  set n := Fintype.card V with hn
  set Dw := (sysOf P Sst ℓ σw qw ρ).Dw
  have hst : P.Good st := hdir.1
  have hu : P.nbr st.x st.inc = some u₀ := hdir.2.1
  have hstS : st.S ⊆ Sst := by rw [hdir.2.2]; exact erase_subset _ _
  have hw := piW_pos (rhoS_pos ρ) sl
  have hnV : Fintype.card V ≤ n := le_rfl
  have hTr : ∀ D : Finset V, Dc ⊆ D → D ⊆ Dc ∪ NK G X univ →
      TrialSub (liftSysL6 (rhoS_pos ρ) sl hα) (Yfam P Dw st D (keepC P st Sst Sp) sl) β :=
    fun D hcD hD => trialSub_C P hα sl hSp hT hdir (hcD hu₀) (fun j => hcD (hq j))
      (cost_of_sub X Dc hDc hX hD)
  have hcDj : ∀ j : Fin X.length, Dc ⊆ Dj X E X' Dc j := fun j v hv => by
    unfold Dj Join.prior; exact mem_union_left _ (mem_union_left _ hv)
  have hcDref : ∀ I : Finset (Fin X.length), Dc ⊆ Dref X E Dc I := fun I v hv => by
    unfold Dref; exact mem_union_left _ hv
  have hmask := trialSub_mask P hinj Sst hα sl hdir ∅ (keepC P st Sst Sp) sbar hs0 hcov hsmall hB
    hγJ
  refine (lemma81_simC hd hw (liftSysL6 (rhoS_pos ρ) sl hα) sg
    (isSimLift_bool (rhoS_pos ρ) sl hα sg) J
    (PC P st Sst Sp a n X E X' z Dc Dw sl)
    (fun j => cmpHyp_PC P st Sst Sp a n X E X' z Dc Dw sl hd hst hSp j)
    hsm.β0 hsm.γJ0
    (fun j => hTr _ (hcDj j) (Dj_sub X E X' z Dc hE j))
    (fun j => hTr _ ((hcDj j).trans (Dj_sub_Djp X E X' z Dc j)) (Djp_sub X E X' z Dc hE j))
    (fun j => hmask) hsm.γ0 hsm.γge hsm.γr n hsm.small
    (stageC P st Sst Sp a n b pd X E X' z Dc Dw sl)
    (stageHyp_C P st Sst Sp a n b pd X E X' z Dc Dw sl hinj hpd hE hsm.a0 hsm.a1 hsm.εa J)
    (fun j => rfl)
    (card_pieces_C P st Sst Sp a n b pd X E X' z Dc Dw sl hpd J)
    (fun I y x => Yfam_mem P hd Dw st _ _ sl y x)
    (fun I _ => hTr _ (hcDref I) (Dref_sub X E X' z Dc hE I))
    hsm.γ10 hsm.γ1s hsm.γ1r hsm.sm1 hsm.Θ
    (tgtC P st a n X E X' z Dc) (ctC P st Sst Sp a n X E X' z Dc Dw sl)
    (fun j y => by unfold tgtC ind; split_ifs <;> simp)
    (fun j y => by unfold ctC ind; split_ifs <;> simp)
    (fun j y h1 h2 => by unfold ctC; exact ind_pos ⟨h1, h2⟩)
    (fun j _ y h => stopO_C P st Sst Sp a n X E X' z Dc j y h)
    (fun j _ y h => stopT_C P st Sst Sp a n X E X' z Dc j y h)
    (fun j _ y h => by
      unfold tgtC at h
      by_contra hc
      have hc' : ¬ a ≤ cp n (Hit P st {z j} (Dj X E X' Dc j)) y := hc
      rw [ind_neg hc'] at h; norm_num at h)
    (fun j _ y => cp_nonneg _ _ _)
    (fun j _ y hy _ => cp_mart hy)
    (fun j => Join.resG G d (univ \ Dj X E X' Dc j) st.x (z j))
    (fun j _ => sjh_C P st n X E X' z Dc hinj j)
    (fun j _ => Join.resG_nonneg _ _ _)
    (stop1C P st Sst Sp n X E X' z Dc) (stop2C P st Sst Sp a n X E X' z Dc)
    (fun j _ => cmpHyp_W1 P st Sst Sp a n X E X' z Dc Dw sl hd hst j)
    (fun j _ I hI hj => cmpHyp_W2 P st Sst Sp a n b pd X E X' z Dc Dw sl hd hst hE j I
      hI.choose_spec.2.2 hj)
    hsm.βr (fun y hy => depth_C P st Sst Sp n y hy)
    (fun j _ y i h => her_C P st Sst Sp a n X E X' z Dc j y i h)
    (fun j _ y h => st1_C P st Sst Sp a n X E X' z Dc hSp j y h)
    (fun j _ I y h => st2_C P st Sst Sp a n X E X' z Dc hSp hsm.a1 j I y h)
    hsm.εw0
    (fun j _ y hy => rho1_C P st Sst Sp a n X E X' z Dc Dw sl hd hinj hst hu hstS hnV hthr hL hc₀
      hSp j y hy)
    (fun j _ I _ hj y hy => rho2_C P st Sst Sp a n b pd X E X' z Dc Dw sl hd hinj hst hu hstS hnV
      hthr hL hc₀ hSp j I hj y hy)
    hsm.ε00 hsm.σ0 hsm.σ1h hsm.γ20 hsm.γ2r hsm.Cw hsm.sm2 hsm.γ2c u hsm.a1 hsm.δ0
    (fun j _ => pc_C P st Sst Sp a n X E X' z Dc Dw sl hd hinj hst hu hstS hnV hthr hloc hL hc₀
      hsm.a1 j)
    ?_).trans (le_of_eq rfl)
  refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hJc) ?_) hsm.cut
  have : 0 ≤ CprCh d (Holo.Cch d hd) := by
    unfold CprCh
    have := cCh_pos hd; have := (one_le_CCh hd).trans (le_max_left (CCh d) (Holo.Cch d hd))
    positivity
  have : 0 ≤ ((n : ℝ) + 1) * Real.exp (-(c₀ * L ^ 4)) := by positivity
  positivity

end Main

end CriticalCounting.Walks.Prop31.Concrete8
