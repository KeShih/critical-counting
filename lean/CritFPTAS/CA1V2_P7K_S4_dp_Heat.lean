import CritFPTAS.CA1V2_P7K_S4_dp_Tree
import CritFPTAS.CA1V2_P7_alt_agy_TreeLoc

/-!
# CA-1 v2, P7K, Step 4 (piece 4d, physical half). The heat-bath pairing at one node

`heat_pair`: at a node `z` of a slot layout labelled by the heat-bath site `y`, in the pairing
context (`PairCtx`: `y ∉ σ`, `σ` independent, status in the support, `y` active for the cube),
the value of `D8.heat` satisfies

    spinLaw σ · heat(σ) + spinLaw (σ ∪ {y}) · heat(σ ∪ {y}) = 0.

Proof (plan reports/P7K-S4-plan.md §4, 4d2–4d4): at `v = 1` the heat is the real coefficient
`gapCoeff` times the tree residual `SC.Proj.trD` (agy `heat_eval_at_one`);
* 4d3: the coefficient does not change when `σ_y` is flipped (`k3C_flip`; no pin of the actual tree
  is labelled `y`, `leaf_label_ne`), and it vanishes at an occupied issuing pivot
  (`SC.Proj.k3C_occ_zero`);
* 4d2: at a vacant issuing pivot the tree residual is the graph residual
  `SCAn.Poisson.hcD x.P.G λ_c y` (agy `trD_eq_hcD_G`, from the realization of the slot);
* 4d4: `spinLaw σ · hcD(σ) + spinLaw (σ ∪ {y}) · hcD(σ ∪ {y}) = 0` (`hcD_pair`), and `hcD(σ) = 0`
  when `σ ∪ {y}` is not independent (`hcD_zero`).

The risk point of the plan (a node of a shortened layout that was a pin of the original cut) does
not arise: `SC.Proj.shortAt` replaces subtrees by truncations (`PTree.cap`), so the nodes of every
layout are interior words of the cut (agy `allPos_shortAt_sub`), whose children are the used slots.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S4.DP
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words
open CritFPTAS.Probe2Layout CritFPTAS.Probe2Layout.PTree
open ConcreteC (vEnc vDec)

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d : ℕ}

/-! ## 1. The coefficient `gapCoeff` -/

section Coeff
variable (x : Instc d)

/-- `gapCoeff` reads the spins only through `k3C`. -/
theorem gapCoeff_congr (K : PhiConst2) (D : D8.SlotD x.V d) (sp : D8.Stops d)
    (T : PTree (d - 1)) (σ σ' : Finset x.V) (g : Option ℕ) (z : SC.Proj.Pos (d - 1))
    (h : ∀ ov, SC.Proj.k3C K.Lblk T (SC.Proj.isRegOf K.Lblk K.bblk (D8.T0D D) sp) ov
        (decide (D.u ∈ σ')) (D8.sigTD D σ') z =
      SC.Proj.k3C K.Lblk T (SC.Proj.isRegOf K.Lblk K.bblk (D8.T0D D) sp) ov
        (decide (D.u ∈ σ)) (D8.sigTD D σ) z) :
    P7.altAgy.gapCoeff x K D sp T σ' g z = P7.altAgy.gapCoeff x K D sp T σ g z := by
  unfold P7.altAgy.gapCoeff
  cases g with
  | none => exact h none
  | some g0 =>
    dsimp only
    unfold SC.Proj.k4C
    cases SC.Phi.K4.k4case2 K.Lblk K.bblk K.Bbuf K.omegaK4 g0 (D8.T0D D) D.J
        (fun q => sp q = true) with
    | a => rfl
    | b => exact h none
    | c => exact h _
    | d => exact h none

/-- At an occupied issuing pivot every coefficient vanishes (root `SC.Proj.k3C_occ_zero`,
projection.md:46: "At an occupied incoming parent use zero for all coefficients"). -/
theorem gapCoeff_occ (K : PhiConst2) (D : D8.SlotD x.V d) (sp : D8.Stops d)
    (T : PTree (d - 1)) (σ : Finset x.V) (g : Option ℕ) (z : SC.Proj.Pos (d - 1))
    (hu : D.u ∈ σ) : P7.altAgy.gapCoeff x K D sp T σ g z = 0 := by
  have h0 : ∀ ov, SC.Proj.k3C K.Lblk T (SC.Proj.isRegOf K.Lblk K.bblk (D8.T0D D) sp) ov
      (decide (D.u ∈ σ)) (D8.sigTD D σ) z = 0 := by
    intro ov
    rw [decide_eq_true hu]
    exact SC.Proj.k3C_occ_zero _ _ _ _ _ _
  unfold P7.altAgy.gapCoeff
  cases g with
  | none => exact h0 none
  | some g0 =>
    dsimp only
    unfold SC.Proj.k4C
    cases SC.Phi.K4.k4case2 K.Lblk K.bblk K.Bbuf K.omegaK4 g0 (D8.T0D D) D.J
        (fun q => sp q = true) with
    | a => rfl
    | b => exact h0 none
    | c => exact h0 _
    | d => exact h0 none

end Coeff

/-! ## 2. The heat-bath identity for the graph residual (4d4) -/

section HeatBath
variable (x : Instc d)

/-- **The heat-bath pairing** `μ(σ) D_y(σ) + μ(σ ∪ {y}) D_y(σ ∪ {y}) = 0` when both sets are
independent (the conditional law of `σ_y` given the rest is the single-site law used in `D_y`,
projection.md:175). -/
theorem hcD_pair (hd : 2 ≤ d) {σ : Finset x.V} (hσ : σ ∈ indepSets x.P.G x.P.S) {y : x.V}
    (hy : y ∉ σ) (h1 : insert y σ ∈ indepSets x.P.G x.P.S) :
    Hid2.spinLaw x.P σ * SCAn.Poisson.hcD x.P.G (fun _ => lamc d) y σ +
      Hid2.spinLaw x.P (insert y σ) *
        SCAn.Poisson.hcD x.P.G (fun _ => lamc d) y (insert y σ) = 0 := by
  have hind : ∀ w ∈ insert y σ, ¬ x.P.G.Adj y w := by
    have := (mem_filter.mp h1).2
    exact fun w hw => this y (mem_insert_self y σ) w hw
  have hind' : ∀ w ∈ σ, ¬ x.P.G.Adj y w := fun w hw => hind w (mem_insert_of_mem hw)
  have hl : 0 < lamc d := lamc_pos hd
  unfold Hid2.spinLaw AH.gibbsW SCAn.Poisson.hcD
  rw [if_pos hσ, if_pos h1, if_neg hy, if_pos (mem_insert_self y σ), if_pos hind', if_pos hind,
    card_insert_of_notMem hy, pow_succ]
  field_simp
  ring

/-- **The residual vanishes when the flip is forbidden**: if `σ ∪ {y}` is not independent, some
neighbour of `y` is occupied. -/
theorem hcD_zero {σ : Finset x.V} (hσ : σ ∈ indepSets x.P.G x.P.S) {y : x.V} (hy : y ∉ σ)
    (hyS : y ∈ x.P.S) (h1 : insert y σ ∉ indepSets x.P.G x.P.S) :
    SCAn.Poisson.hcD x.P.G (fun _ => lamc d) y σ = 0 := by
  have hall : ¬ ∀ w ∈ σ, ¬ x.P.G.Adj y w := by
    intro hall
    apply h1
    obtain ⟨hσS, hσI⟩ := mem_filter.mp hσ
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hyS (mem_powerset.mp hσS)), ?_⟩
    intro a ha b hb hab
    rcases mem_insert.mp ha with ha' | ha' <;> rcases mem_insert.mp hb with hb' | hb'
    · subst ha'
      subst hb'
      exact x.P.G.irrefl hab
    · subst ha'
      exact hall b hb' hab
    · subst hb'
      exact hall a ha' hab.symm
    · exact hσI a ha' b hb' hab
  unfold SCAn.Poisson.hcD
  rw [if_neg hy, if_neg hall]
  ring

end HeatBath

/-! ## 3. The pairing of `D8.heat` at a heat-bath node -/

section Heat
variable (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

/-- Nodes of a layout are interior nodes of `T⁰`. -/
theorem layout_nodes_sub (K : PhiConst2) (D : D8.SlotD x.V d) (e : D8.Deform d) :
    SC.Proj.nodes (D8.layout x K D e) ⊆ SC.Proj.nodes (D8.T0D D) := by
  cases e with
  | none => exact subset_rfl
  | some sv => exact (P7.altAgy.allPos_shortAt_sub K.bblk sv.1 (D8.T0D D)).1

theorem layout_eq (K : PhiConst2) (D : D8.SlotD x.V d) (e : D8.Deform d) :
    D8.layout x K D e = SC.Proj.shortAt K.bblk (D8.T0D D) (P7.altAgy.deformStops e) := by
  cases e <;> simp [P7.altAgy.deformStops, D8.layout, CompT11.shortAt_false_t11]

/-- **The heat pairing at a heat-bath node** (4d2–4d4), in the scaled form used by the linear
lemmas of CA1V2_P7K_S4_d.lean: `heat(σ ∪ {y}) · μ(σ ∪ {y}) = −μ(σ) · heat(σ)`. -/
theorem heat_pair (hd : 2 ≤ d) (hK : (D6.Grid L p x).Ok) (hb : 2 ≤ (D6.Grid L p x).bblk)
    (hw : x.P.live w) {i : D6.Index d x.t} {n : ℕ} (e : D8.Deform d)
    (he : ∀ sp v, e = some (sp, v) →
      v = 1 ∧ SCShort.StopRootsOK (D6.Grid L p x).Lblk (D6.Grid L p x).bblk
        (D8.T0D (D8.slot x w i n)) sp)
    {y : x.V} (η : Ω L p x) (hctx : PairCtx L p x y η.1)
    {z : SC.Proj.Pos (d - 1)}
    (hz : z ∈ SC.Proj.nodes (D8.layout x (D6.Grid L p x) (D8.slot x w i n) e))
    (hzv : D8.zVD (D8.slot x w i n) z = y) (g : Option ℕ) :
    D8.heat x (D6.Grid L p x) (D8.slot x w i n) e
        (D8.terminals x (D6.Grid L p x) (D8.slot x w i n) e) (insert y η.1.1) g z
        (D8.status L p x w η i) * (Hid2.spinLaw x.P (insert y η.1.1) : ℂ) =
      -(Hid2.spinLaw x.P η.1.1 : ℂ) *
        D8.heat x (D6.Grid L p x) (D8.slot x w i n) e
          (D8.terminals x (D6.Grid L p x) (D8.slot x w i n) e) η.1.1 g z
          (D8.status L p x w η i) := by
  obtain ⟨hyσ, hσ, hst, hyA, -⟩ := hctx
  have hzT0 : z ∈ SC.Proj.nodes (D8.T0D (D8.slot x w i n)) := layout_nodes_sub x _ _ e hz
  obtain ⟨j, s₀, u₀, hph, hpre, hpre_adj, hadj, hcut, hreal⟩ := slot_geom' x w hd hw hzT0
  -- the node is labelled by the heat-bath site
  have hlab : CompT11.layLab (D8.slot x w i n).c z = some y := by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hreal.1 z hzT0)
    unfold D8.zVD at hzv
    rw [hv, Option.getD_some] at hzv
    rw [hv, hzv]
  -- the issuing pivot is not the heat-bath site
  have hDu_ne : (D8.slot x w i n).u ≠ y := by
    intro h
    have h2 := (P7.altAgy.layLab_inj_nodes hcut).2 z hzT0
    rw [h] at h2
    exact h2 hlab
  have hb_eq : decide ((D8.slot x w i n).u ∈ insert y η.1.1) =
      decide ((D8.slot x w i n).u ∈ η.1.1) := by
    simp [mem_insert, hDu_ne]
  -- the actual tree
  have hstop : SCShort.StopRootsOK (D6.Grid L p x).Lblk (D6.Grid L p x).bblk
      (D8.T0D (D8.slot x w i n)) (P7.altAgy.deformStops e) := by
    cases e with
    | none => intro r hr; simp [P7.altAgy.deformStops] at hr
    | some sv =>
      obtain ⟨sp0, v0⟩ := sv
      exact (he sp0 v0 rfl).2
  have hP := P7.altAgy.piecesOK_of_stopRootsOK hK.2.1 hb (D8.T0D (D8.slot x w i n))
    (P7.altAgy.deformStops e)
    (D8.marks x (D8.slot x w i n)
      (D8.terminals x (D6.Grid L p x) (D8.slot x w i n) e ∪
        D8.terminals x (D6.Grid L p x) (D8.slot x w i n) none)
      (fun q => if q.2 = D8.zVD (D8.slot x w i n) z then false else
        D8.status L p x w η i q)) hstop
  have hsubT := (P7.altAgy.nodes_promAt_sub (SC.Proj.shortAt (D6.Grid L p x).bblk
      (D8.T0D (D8.slot x w i n)) (P7.altAgy.deformStops e))
      (D8.marks x (D8.slot x w i n)
        (D8.terminals x (D6.Grid L p x) (D8.slot x w i n) e ∪
          D8.terminals x (D6.Grid L p x) (D8.slot x w i n) none)
        (fun q => if q.2 = D8.zVD (D8.slot x w i n) z then false else
          D8.status L p x w η i q))).trans
    (P7.altAgy.allPos_shortAt_sub (D6.Grid L p x).bblk (P7.altAgy.deformStops e)
      (D8.T0D (D8.slot x w i n))).1
  have hleaf := leaf_label_ne L p x w hph hpre hpre_adj hcut e
    (Hid2.cube (D6.Grid L p x) (D6.hidden x L p).toV2 η.1)
    (Hid2.status (D6.Grid L p x) (D6.hidden x L p).toV2 η.1) hst hyA
  have hleafT : ∀ γ ∈ SC.Proj.leaves (SC.Proj.actT (D6.Grid L p x).bblk (D8.T0D (D8.slot x w i n))
      (P7.altAgy.deformStops e)
      (D8.marks x (D8.slot x w i n)
        (D8.terminals x (D6.Grid L p x) (D8.slot x w i n) e ∪
          D8.terminals x (D6.Grid L p x) (D8.slot x w i n) none)
        (fun q => if q.2 = D8.zVD (D8.slot x w i n) z then false else
          D8.status L p x w η i q))),
      CompT11.layLab (D8.slot x w i n).c γ ≠ some y := by
    intro γ hγ
    apply hleaf γ
    unfold SC.Proj.actT at hγ
    rw [← layout_eq x, hzv] at hγ
    exact hγ
  -- 4d3: the coefficient omits `σ_y`
  have hC : P7.altAgy.gapCoeff x (D6.Grid L p x) (D8.slot x w i n) (P7.altAgy.deformStops e)
      (SC.Proj.actT (D6.Grid L p x).bblk (D8.T0D (D8.slot x w i n)) (P7.altAgy.deformStops e)
        (D8.marks x (D8.slot x w i n)
          (D8.terminals x (D6.Grid L p x) (D8.slot x w i n) e ∪
            D8.terminals x (D6.Grid L p x) (D8.slot x w i n) none)
          (fun q => if q.2 = D8.zVD (D8.slot x w i n) z then false else
            D8.status L p x w η i q))) (insert y η.1.1) g z =
      P7.altAgy.gapCoeff x (D6.Grid L p x) (D8.slot x w i n) (P7.altAgy.deformStops e)
      (SC.Proj.actT (D6.Grid L p x).bblk (D8.T0D (D8.slot x w i n)) (P7.altAgy.deformStops e)
        (D8.marks x (D8.slot x w i n)
          (D8.terminals x (D6.Grid L p x) (D8.slot x w i n) e ∪
            D8.terminals x (D6.Grid L p x) (D8.slot x w i n) none)
          (fun q => if q.2 = D8.zVD (D8.slot x w i n) z then false else
            D8.status L p x w η i q))) η.1.1 g z := by
    apply gapCoeff_congr
    intro ov
    rw [hb_eq]
    refine k3C_flip ov _ hP hsubT fun γ hγz hne => ?_
    have hγy : CompT11.layLab (D8.slot x w i n).c γ = some y := by
      unfold D8.sigTD SC.Proj.pullS at hne
      cases hl : CompT11.layLab (D8.slot x w i n).c γ with
      | none => rw [hl] at hne; exact absurd rfl hne
      | some v =>
        rw [hl] at hne
        by_cases hvy : v = y
        · rw [hvy]
        · simp [mem_insert, hvy] at hne
    refine ⟨fun hγN => hγz ?_, fun hγL => hleafT γ hγL hγy⟩
    exact (P7.altAgy.layLab_inj_nodes hcut).1 hγN hzT0 (hγy.trans hlab.symm)
  -- evaluate the two heats at `v = 1`
  rw [P7.altAgy.heat_eval_at_one L p x hd hK hb e he (insert y η.1.1) g z,
    P7.altAgy.heat_eval_at_one L p x hd hK hb e he η.1.1 g z, hC]
  by_cases hu : (D8.slot x w i n).u ∈ η.1.1
  · rw [gapCoeff_occ x _ _ _ _ _ g z hu]
    simp
  · obtain ⟨v, hv, hvS, htr0⟩ := P7.altAgy.trD_eq_hcD_G x hd hcut hadj hreal
      (layout_nodes_sub x _ _ e) hσ hu hz
    have hvy : v = y := by
      rw [hlab] at hv
      exact (Option.some.inj hv).symm
    rw [hvy] at hvS htr0
    rw [htr0]
    by_cases h1 : insert y η.1.1 ∈ indepSets x.P.G x.P.S
    · have hu1 : (D8.slot x w i n).u ∉ insert y η.1.1 := by
        simp [mem_insert, hDu_ne, hu]
      obtain ⟨v', hv', -, htr1⟩ := P7.altAgy.trD_eq_hcD_G x hd hcut hadj hreal
        (layout_nodes_sub x _ _ e) h1 hu1 hz
      have hv'y : v' = y := by
        rw [hlab] at hv'
        exact (Option.some.inj hv').symm
      rw [hv'y] at htr1
      rw [htr1]
      have hpair := hcD_pair x hd hσ hyσ h1
      have hpairC : (Hid2.spinLaw x.P η.1.1 : ℂ) *
            (SCAn.Poisson.hcD x.P.G (fun _ => lamc d) y η.1.1 : ℂ) +
          (Hid2.spinLaw x.P (insert y η.1.1) : ℂ) *
            (SCAn.Poisson.hcD x.P.G (fun _ => lamc d) y (insert y η.1.1) : ℂ) = 0 := by
        exact_mod_cast hpair
      push_cast
      linear_combination
        (P7.altAgy.gapCoeff x (D6.Grid L p x) (D8.slot x w i n) (P7.altAgy.deformStops e)
          (SC.Proj.actT (D6.Grid L p x).bblk (D8.T0D (D8.slot x w i n))
            (P7.altAgy.deformStops e)
            (D8.marks x (D8.slot x w i n)
              (D8.terminals x (D6.Grid L p x) (D8.slot x w i n) e ∪
                D8.terminals x (D6.Grid L p x) (D8.slot x w i n) none)
              (fun q => if q.2 = D8.zVD (D8.slot x w i n) z then false else
                D8.status L p x w η i q))) η.1.1 g z : ℂ) * hpairC
    · rw [S4.spinLaw_zero x h1, hcD_zero x hσ hyσ hvS h1]
      simp

end Heat

end CritFPTAS.CA1V2J.P7K.S4.DP
end
