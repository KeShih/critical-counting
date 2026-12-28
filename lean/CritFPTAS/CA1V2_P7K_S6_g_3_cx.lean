import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P7K_S6_g_I
import CritFPTAS.CA1V2_P7K_S6_g_5
import CritFPTAS.CA1V2_P7K_S6_f
import CritFPTAS.CA1V2_P7K_S6_L
import CritFPTAS.CA1V2_P7_Shuffle
import CritFPTAS.CA1V2_P7_alt_agy_Disint
import CritFPTAS.CA1V2_P7_alt_agy_FilterGeom
import CritFPTAS.SCB25XN_bareVtx_eq_pivAt

/-!
# P7K Step 6g3. Incidence values at fixed spins (projection.md:134–153)

We evaluate the canonical rows of `G.optVal` on the support of their Bernoulli law.
Each slot uses one common request for all its labels. We average the 6f fields over
the stopped masks, then combine the slots with the weights of (K9). The extra stopped
option cancels exactly the contribution subtracted at the successor.

Adapted from the local CA1V2_P7_alt_agy_R_Pure, R_K10_Disint and R_K10_Inc arguments,
using the frozen `G.z4V` and the redraw kernel on `D7.PS` directly.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S6.G
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words
open AH.N.RD8S (slotL)
open CritFPTAS.SCCutsPre (IsCut)
open F6 (undart_dart)
open private P7.Shuffle.word_mem from CritFPTAS.CA1V2_P7_Shuffle
open private P7.atDepth_endpoint from CritFPTAS.CA1V2_P7_Rows

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

variable {d m : ℕ}

section Requests

private def capDet (L : Plan d) (x : Instc d) (w : Word d x.t) (i : D6.Index d x.t) : ℕ :=
  Geo3.rhoN4 x.P.GS (D6.vertex x w)
    (SCTransport.rIdx d (D6.weight x w i (D6.physical x w i)))
    L.Cm L.Cp x.t (((D6.physical x w i).map Prod.fst).getD i.st)

private theorem capH_ge_one {C : ℕ} (hC : 1 ≤ C) (a : ℕ∞) :
    (1 : ℕ∞) ≤ Probe3LEVELS.capH C a := by
  unfold Probe3LEVELS.capH
  calc (1 : ℕ∞) = (1 : ℕ∞) * 1 := by simp
    _ ≤ (C : ℕ∞) * (1 + a) := mul_le_mul' (by exact_mod_cast hC) le_self_add

private theorem capDet_pos_of_weight_ne_one (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (x : Instc d) (w : Word d x.t) {i : D6.Index d x.t} {j : ℕ} {s₀ : Fin d} {u₀ : x.V}
    (hphys : D6.physical x w i = some (j, s₀))
    (hroot : D4.slotRoot x w j s₀ = some u₀)
    (hw1 : D6.weight x w i (some (j, s₀)) ≠ 1) :
    1 ≤ capDet (plan hd Q ε h) x w i := by
  have hV0_pos : 0 < D6.originalWeight x u₀ :=
    SCCutsPre.V0c_pos hd x.V x.P.GS x.P.GS_degree_le u₀
  have hV0_le1 : D6.originalWeight x u₀ ≤ 1 := by
    unfold D6.originalWeight SCCutsPre.V0c SCTransport.V0
    exact min_le_left _ _
  have hW_pos : 0 < D6.weight x w i (some (j, s₀)) := by
    unfold D6.weight
    dsimp only
    rw [hroot]
    dsimp only
    cases i with
    | inr _ => exact hV0_pos
    | inl _ => exact lt_min zero_lt_one (add_pos_of_pos_of_nonneg hV0_pos (D6.markSum_nonneg x w _ _))
  have hW_le1 : D6.weight x w i (some (j, s₀)) ≤ 1 := by
    unfold D6.weight
    dsimp only
    rw [hroot]
    dsimp only
    cases i with
    | inr _ => exact hV0_le1
    | inl _ => exact min_le_left _ _
  have hW_lt1 : D6.weight x w i (some (j, s₀)) < 1 := lt_of_le_of_ne hW_le1 hw1
  have hR_ge1 : 1 ≤ SCTransport.rIdx d (D6.weight x w i (D6.physical x w i)) := by
    rw [hphys]
    have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
    exact Nat.ceil_pos.mpr (Real.logb_pos hd1 ((one_lt_div hW_pos).mpr hW_lt1))
  have hCm : 1 ≤ (plan hd Q ε h).Cm := by change 1 ≤ ConcreteCA1.L.CmT; decide
  have hCp : 1 ≤ (plan hd Q ε h).Cp := le_trans (by decide : 1 ≤ 97) (D0.cap_ge hd ε)
  unfold capDet Geo3.rhoN4 Probe3LEVELS.rhoCap
  set R := SCTransport.rIdx d (D6.weight x w i (D6.physical x w i))
  set H := Geo3.capHi x.P.GS (D6.vertex x w) (plan hd Q ε h).Cm
    (((D6.physical x w i).map Prod.fst).getD i.st)
  set F := Geo3.capFi x.P.GS (D6.vertex x w) (plan hd Q ε h).Cp x.t
    (((D6.physical x w i).map Prod.fst).getD i.st)
  have hH1 : (1 : ℕ∞) ≤ H := capH_ge_one hCm _
  have hF1 : (1 : ℕ∞) ≤ F := capH_ge_one hCp _
  have hR1 : (1 : ℕ∞) ≤ (R : ℕ∞) := by exact_mod_cast hR_ge1
  have hmin_ge1 : (1 : ℕ∞) ≤ min (R : ℕ∞) (min H F) := le_min hR1 (le_min hH1 hF1)
  have hmin_ne_top : min (R : ℕ∞) (min H F) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top R) (min_le_left _ _)
  cases hm : min (R : ℕ∞) (min H F) with
  | top => exact absurd hm hmin_ne_top
  | coe k =>
    rw [hm] at hmin_ge1
    simpa using (Nat.cast_le (α := ℕ∞)).mp hmin_ge1

/-- At the initial tail `S6.embed0`, `D8.matrixW` is identically `2`. -/
private theorem matrixW_embed0 (L : Plan d) (p : Par) (x : Instc d) (z : D6.Sample L p x) (q : D8.Dart x) :
    D8.matrixW L p x (S6.embed0 L p x z) q = 2 := by
  unfold D8.matrixW
  rw [dif_pos (P7.Matrix.reserved L p x q)]
  simp [D7.W, D7.collisions, S6.embed0, P7.embed, P7.Matrix.initial, wV, AH.unitRoot]

private theorem stoppedProb_congr (L : Plan d) (x : Instc d) {a₁ a₂ : D8.Request x} (D : D8.Labels x)
    (hpath : a₁.path = a₂.path) (hidx : a₁.idx = a₂.idx) (hrho : a₁.inc.1.rho = a₂.inc.1.rho)
    (hpos : a₁.inc.1.pos = a₂.inc.1.pos) (hex : D8.exempt x a₁ = D8.exempt x a₂) :
    D8.roots L x a₁ = D8.roots L x a₂ ∧
    (D8.possible L x a₁ ↔ D8.possible L x a₂) ∧
    (∀ B, D8.stopped L x a₁ B = D8.stopped L x a₂ B) ∧
    (∀ B, D8.stoppedProb L x a₁ D B = D8.stoppedProb L x a₂ D B) := by
  have htr : D8.tree x a₁ = D8.tree x a₂ := by unfold D8.tree; rw [hpath, hidx, hrho]
  have hr : D8.roots L x a₁ = D8.roots L x a₂ := by unfold D8.roots; rw [htr]
  have hwit : D8.witness L x a₁ = D8.witness L x a₂ := by
    funext z v; unfold D8.witness; rw [htr, hpath, hpos]
  have hp : D8.possible L x a₁ ↔ D8.possible L x a₂ := by unfold D8.possible; rw [htr, hpath, hwit]
  have hst : ∀ B, D8.stopped L x a₁ B = D8.stopped L x a₂ B := fun B => by unfold D8.stopped; rw [htr]
  have hmass : ∀ z j, D8.massAt L x a₁ z j = D8.massAt L x a₂ z j := fun z j => by
    unfold D8.massAt; rw [hex, htr, hwit]
  refine ⟨hr, hp, hst, fun B => ?_⟩
  unfold D8.stoppedProb
  rw [hr]
  refine Finset.prod_congr rfl fun z _ => ?_
  simp only [hmass]

variable (L : Plan d) (x : Instc d) (w : Word d x.t)

/-- Deterministic request for row `(I, q)` at index `i` (using `capDet`). -/
private def reqDet (I : IRec2 d) (q : D4.Inc d) (i : D6.Index d x.t) : D8.Request x :=
  let z : RowD := {q.1 with traj := legsEdgeCount q.1, term := .z4, rho := capDet L x w i}
  ⟨w, I, (z, {(D4.annotate q.2.wd q.2.nm z).2 with out := q.2.out, rcv := q.2.rcv}), i⟩

open Classical in
/-- Deterministic deformation at mask `B`. -/
private def sdefDet (I : IRec2 d) (q : D4.Inc d) (i : D6.Index d x.t) (B : D8.Mask d) : D8.Deform d :=
  if D8.possible L x (reqDet L x w I q i) then
    some (D8.stopped L x (reqDet L x w I q i) B, (1 : ℂ))
  else none

end Requests

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "K₀" => (D6.Grid (plan hd Q ε h) p x)

private theorem z4Geom_of_clean {w : Word d x.t} (hw : x.P.live w) {i : D6.Index d x.t}
    {j : ℕ} {s : Fin d} {u₀ : x.V}
    (hj1 : 1 ≤ j) (hjt : j < x.t)
    (hphys : D6.physical x w i = some (j, s))
    (hroot : D4.slotRoot x w j s = some u₀) :
    S6.z4Geom x w i j s u₀ (capDet L₀ x w i) := by
  have hadj : x.P.GS.Adj (D6.vertex x w j) u₀ := P7.altAgy.slotRoot_adj x w hw (le_of_lt hjt) hroot
  have hbp := SCB25.bare_path_props x.P w ((SC.KID.bare_path_simple x.P w).1 hw)
  have hpre : D6.previous x w j = none → D6.vertex x w j = x.P.root := by
    intro h0; unfold D6.previous at h0; simp [show j ≠ 0 by omega] at h0
  have hpre_adj : ∀ v', D6.previous x w j = some v' → x.P.G.Adj v' (D6.vertex x w j) := by
    intro v' hv'
    unfold D6.previous at hv'
    rw [if_neg (by omega)] at hv'
    cases hv'
    have hgs := hbp.2.1 (j - 1) (by omega)
    rw [show j - 1 + 1 = j by omega] at hgs
    exact hgs.1
  exact ⟨hadj, hpre, hpre_adj, fun hw1 =>
    capDet_pos_of_weight_ne_one hd Q ε h x w hphys hroot hw1⟩

/-- Fix the cube and phases. The slot formulas take their status as a separate argument. -/
private def etaU (σ : Finset x.V) (u φ : D8.Dart x → ℝ) : Ω L₀ p x :=
  etaOf L₀ p x σ (fun _ => false) u φ

private theorem etaU_cube (σ : Finset x.V) {u : D8.Dart x → ℝ}
    (hu : u ∈ SCCube.unitCube (D8.Dart x)) (φ : D8.Dart x → ℝ) :
    D8.cube L₀ p x (etaU hd Q ε h p x σ u φ) = u := by
  funext q
  change max 0 (min 1 (u q)) = u q
  exact (congrArg (max 0) (min_eq_right (hu.2 q))).trans (max_eq_right (hu.1 q))

/-- On a positive-mass status vector, the canonical redraw of the same spin configuration
has positive probability for the restricted problem. -/
private theorem etaOf_support {σ : Finset x.V} (hσ : σ ∈ indepSets x.P.G x.P.S)
    (u φ : D8.Dart x → ℝ) (pm : D8.Dart x → Bool)
    (hp : SCCube.statusWt (fun e => (K₀).hProm (u e)) pm ≠ 0) :
    onSupport L₀ p x (etaOf L₀ p x σ pm u φ) := by
  refine ⟨hσ, hσ, ?_, ?_⟩
  · have hh : ∀ a, 0 ≤ (K₀).hProm a ∧ (K₀).hProm a ≤ 1 :=
      (P7.altAgy.plan_grid_ok hd Q ε h p x).2.2.2.2.2.2.2.1
    refine lt_of_le_of_ne (N2.statusLaw_nonneg hh _ _ _) (Ne.symm ?_)
    unfold Hid2.statusLaw
    unfold SCCube.statusWt at hp
    exact prod_ne_zero_iff.mpr fun k _ =>
      prod_ne_zero_iff.mp hp ((D6.hidden x L₀ p).toV2.stDart k) (mem_univ _)
  · rw [D7.redrawK_PS]
    unfold Hid2.redrawK
    rw [if_pos ⟨hσ, rfl⟩]
    exact div_pos (N2.gibbsW_pos x.P hd σ)
      (sum_pos (fun τ _ => N2.gibbsW_pos x.P hd τ) ⟨σ, mem_filter.mpr ⟨hσ, rfl⟩⟩)

/-- Every terminal edge `D8.occEdgeD D γ` of a valid cut `IsCut x.P.GS ...` is `x.P.G`-adjacent. -/
private theorem occEdgeD_adj {w : Word d x.t} {i : D6.Index d x.t} {j : ℕ} {u₀ : x.V}
    {n : ℕ} (hDu : (D8.slot x w i n).u = D6.vertex x w j)
    (hadj : x.P.GS.Adj (D6.vertex x w j) u₀)
    (hcut : IsCut x.P.GS (d - 1 + 1) u₀ (some (D8.slot x w i n).u) (D8.slot x w i n).c)
    (sdef : D8.Deform d) {γ : SC.Proj.Pos (d - 1)}
    (hγ : γ ∈ D8.terminals x K₀ (D8.slot x w i n) sdef) :
    x.P.G.Adj (D8.occEdgeD (D8.slot x w i n) γ).1 (D8.occEdgeD (D8.slot x w i n) γ).2 := by
  set D := D8.slot x w i n
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hγ).2
  by_cases hne : γ = []
  · subst hne
    have hyu : y = u₀ := by
      have hlab0 : CompT11.layLab D.c [] = some u₀ := by
        simp only [CompT11.layLab, CompT11.wordOf, Option.map_some]
        exact congrArg some hcut.root_lab
      exact Option.some.inj (hy.symm.trans hlab0)
    have hocc : D8.occEdgeD D [] = (u₀, D.u) := by
      unfold D8.occEdgeD D8.zVD; simp [hy, hyu]
    rw [hocc, hDu]
    exact hadj.1.symm
  · obtain ⟨δ, hδ, hwδ, hlabδ⟩ := CompT11.layLab_word_t11 D.c hcut.root_mem hy
    obtain ⟨α, i₀, hwa, rfl⟩ := P7.altAgy.wordOf_dropLast hne hwδ
    have hadj_gs := hcut.adj (α ++ [i₀]) hδ (by simp)
    rw [List.dropLast_concat] at hadj_gs
    have hocc : D8.occEdgeD D γ = (y, D.c.lab α) := by
      unfold D8.occEdgeD D8.zVD
      rw [if_neg hne, hy]
      simp [CompT11.layLab, hwa]
    rw [hocc, ← hlabδ]
    exact hadj_gs.1.symm

/-- Statuses on the slot tree agree with the free Bernoulli sample, including after
forcing a single remote matrix input. See projection.md:104–113. -/
private theorem slot_status {w : Word d x.t} {i : D6.Index d x.t} {j : ℕ} {s : Fin d} {u₀ : x.V}
    (hphys : D6.physical x w i = some (j, s))
    (hroot : D4.slotRoot x w j s = some u₀)
    (hgeom : z4Geom x w i j s u₀ (capDet L₀ x w i))
    (σ : Finset x.V) (pm : D8.Dart x → Bool) (u φ : D8.Dart x → ℝ) (sd : D8.Deform d) :
    let n := capDet L₀ x w i
    let η := etaOf L₀ p x σ pm u φ
    let pm₁ := D8.status L₀ p x w η i
    foreF L₀ p x w σ i j s u₀ n sd pm₁ = foreF L₀ p x w σ i j s u₀ n sd pm ∧
    (∀ a, stopF L₀ p x w σ i j s n sd (some a) pm₁ = stopF L₀ p x w σ i j s n sd (some a) pm) ∧
    ∀ g lab, outZ L₀ p x w η i n sd g lab pm₁ =
      outZ L₀ p x w (etaU hd Q ε h p x σ u φ) i n sd g lab pm := by
  intro n η pm₁
  have hpm : ∀ e : D8.Dart x, x.P.G.Adj e.1 e.2 → pm₁ e = pm e := by
    intro e he
    unfold pm₁ D8.status
    rw [hphys]
    exact (P7.altAgy.slotStKey_spec L₀ p x w j s e hgeom.2.1 hgeom.2.2.1 he
      (fun k => pm ((D6.hidden x L₀ p).toV2.stDart k))).2
  let D := D8.slot x w i n
  by_cases hw1 : D6.weight x w i (some (j, s)) = 1
  · refine ⟨by simp [foreF, hw1], fun a => by simp [stopF, hw1], fun g lab => ?_⟩
    unfold outZ
    dsimp only
    rw [F6.nodes_empty x w hd hphys hroot hw1 K₀ sd (n := n)]
    simp
  · obtain ⟨hDu, hcut, -⟩ := P7.altAgy.slot_geom x w hd i hphys hroot hgeom.1 hw1 (hgeom.2.2.2 hw1)
    have hmarks_eq : ∀ (sdef : D8.Deform d) (f₁ f₂ : D8.Dart x → Bool),
        (∀ e : D8.Dart x, x.P.G.Adj e.1 e.2 → f₁ e = f₂ e) →
        D8.marks x D (D8.terminals x K₀ D sdef ∪ D8.terminals x K₀ D none) f₁ =
        D8.marks x D (D8.terminals x K₀ D sdef ∪ D8.terminals x K₀ D none) f₂ := by
      intro sdef f₁ f₂ hf
      funext γ; unfold D8.marks
      by_cases hγ : γ ∈ D8.terminals x K₀ D sdef ∪ D8.terminals x K₀ D none
      · simp only [hγ, decide_true, Bool.true_and]
        rcases Finset.mem_union.mp hγ with h1 | h2
        · exact hf _ (occEdgeD_adj hd Q ε h p x hDu hgeom.1 hcut sdef h1)
        · exact hf _ (occEdgeD_adj hd Q ε h p x hDu hgeom.1 hcut none h2)
      · simp [hγ]
    have hheat_eq : ∀ (sdef : D8.Deform d) (g : Option ℕ) (z : SC.Proj.Pos (d - 1))
        (f₁ f₂ : D8.Dart x → Bool),
        (∀ e : D8.Dart x, x.P.G.Adj e.1 e.2 → f₁ e = f₂ e) →
        D8.heat x K₀ D sdef (D8.terminals x K₀ D sdef) σ g z f₁ =
        D8.heat x K₀ D sdef (D8.terminals x K₀ D sdef) σ g z f₂ := by
      intro sdef g z f₁ f₂ hf
      unfold D8.heat
      have hm := hmarks_eq sdef (fun e => if e.2 = D8.zVD D z then false else f₁ e)
        (fun e => if e.2 = D8.zVD D z then false else f₂ e)
        (fun e he => by split_ifs <;> simp [hf e he])
      dsimp only
      rw [hm]

    refine ⟨?_, fun a => ?_, fun g lab => ?_⟩
    · unfold foreF
      dsimp only
      rw [hmarks_eq sd pm₁ pm hpm]
    · unfold stopF
      dsimp only
      rw [hmarks_eq sd pm₁ pm hpm]
    · unfold outZ
      refine sum_congr rfl fun z _ => ?_
      split_ifs
      · let R := D8.heat x K₀ D sd (D8.terminals x K₀ D sd) σ g z
        have heq : R pm₁ = R pm := hheat_eq sd g z _ _ hpm
        have hup : ∀ e b, R (Function.update pm₁ e b) = R (Function.update pm e b) := by
          intro e b
          refine hheat_eq sd g z _ _ fun e' he' => ?_
          by_cases h1 : e' = e
          · subst h1; simp
          · simp [Function.update_of_ne h1, hpm e' he']
        change D8.output L₀ p x η lab D _ z pm₁ R = D8.output L₀ p x η lab D _ z pm R
        unfold D8.output
        simp only [heq, hup]
      · rfl

private theorem reqDet_congr (w : Word d x.t) (I : IRec2 d) (q₁ q₂ : D4.Inc d)
    (i : D6.Index d x.t) (hpos : q₁.1.pos = q₂.1.pos) (hnm : q₁.2.nm.isSome = q₂.2.nm.isSome) :
    let req₁ := reqDet L₀ x w I q₁ i
    let req₂ := reqDet L₀ x w I q₂ i
    D8.roots L₀ x req₁ = D8.roots L₀ x req₂ ∧
    (∀ B, sdefDet L₀ x w I q₁ i B = sdefDet L₀ x w I q₂ i B) ∧
    (∀ D_del B, D8.stoppedProb L₀ x req₁ D_del B = D8.stoppedProb L₀ x req₂ D_del B) := by
  intro req₁ req₂
  have hex : D8.exempt x req₁ = D8.exempt x req₂ := by
    unfold D8.exempt req₁ req₂ reqDet
    simp only [D4.annotate, hnm]
  have hsc0 := stoppedProb_congr L₀ x (a₁ := req₁) (a₂ := req₂) ∅ rfl rfl rfl hpos hex
  refine ⟨hsc0.1, fun B => ?_, fun D_del B =>
    (stoppedProb_congr L₀ x (a₁ := req₁) (a₂ := req₂) D_del rfl rfl rfl hpos hex).2.2.2 B⟩
  classical
  unfold sdefDet
  exact if_congr hsc0.2.1 (by rw [hsc0.2.2.1 B]) rfl

/-- A short row uses the same request for either kind of probe. Its status is still
the sampled status of the slot. -/
private theorem short_probe {w : Word d x.t} (D : D8.Labels x) (gap : Option ℕ)
    (η : Ω L₀ p x) (I : IRec2 d) (q : D4.Inc d) {i : D6.Index d x.t}
    (hi : D6.index x I q = some i) (hr : recombinable x w i q)
    (halt : q.1.alt = none) (hc : q.1.ch ≠ .fore ∧ q.1.ch ≠ .stop) :
    let req := reqDet L₀ x w I q i
    let g := if q.2.nm.isNone && D8.successor x w q.1 then gap else none
    z4V L₀ p x w D gap η (I, q) =
      D8.multiplier x w q * ∑ B ∈ (D8.roots L₀ x req).powerset,
        (D8.stoppedProb L₀ x req D B : ℂ) * outZ L₀ p x w η i (capDet L₀ x w i)
          (sdefDet L₀ x w I q i B) g q.1 (D8.status L₀ p x w η i) := by
  classical
  intro req g
  rw [z4V_of_collapsed L₀ p x w D gap η I q hc]
  have hs : D4.short q.1 = true := by
    cases he : q.1.ch with
    | fore => exact (hc.1 he).elim
    | stop => exact (hc.2 he).elim
    | _ => simp [D4.short, he]
  unfold collapsedV
  simp only [hi, hr, ↓reduceIte]
  apply congrArg (D8.multiplier x w q * ·)
  by_cases hnm : q.2.nm.isNone = true
  · rw [if_pos (show b22Row q from ⟨hnm, hs⟩)]
    have hg : g = (if D8.successor x w q.1 then gap else none) := by simp [g, hnm]
    rw [← hg]
    let a := P7.dirReq L₀ p x w η I i q.2.wd q.1
    have hex : D8.exempt x a = D8.exempt x req := by
      simp [D8.exempt, a, req, P7.dirReq, reqDet, D4.annotate, Option.isNone_iff_eq_none.mp hnm]
    obtain ⟨hroots, hposs, hstopped, hprob⟩ :=
      stoppedProb_congr L₀ x (a₁ := a) (a₂ := req) D rfl rfl rfl rfl hex
    unfold P7.gapProbe
    dsimp only
    rw [hroots]
    refine sum_congr rfl fun B _ => ?_
    rw [hprob B]
    have hdef : (if D8.possible L₀ x a then some (D8.stopped L₀ x a B, (1 : ℂ))
        else none) = sdefDet L₀ x w I q i B := by
      unfold sdefDet
      exact if_congr hposs (by rw [hstopped B]) rfl
    rw [hdef]
    rfl
  · rw [if_neg (show ¬ b22Row q from fun h => hnm h.1)]
    have hg : g = none := by simp [g, hnm]
    rw [hg]
    unfold P7.lawProbe
    refine sum_congr rfl fun B _ => congrArg ((D8.stoppedProb L₀ x req D B : ℂ) * ·) ?_
    let z := (changeInc L₀ p x w η i q).1
    have hz : D4.short z = true := hs
    have ha : z.alt = none := halt
    refine (P7.atDepth_endpoint L₀ p x w η I i z (sdefDet L₀ x w I q i B) hz).trans ?_
    unfold D8.endpoint
    rw [ha]
    rfl

/-- Canonical row evaluation with the `fore` label as the common reference request.
Terms with zero Bernoulli weight need no support assumption. -/
private theorem optVal_slot {w : Word d x.t} {r : Replay d x.t}
    {σ : Finset x.V} (hσ : σ ∈ indepSets x.P.G x.P.S) (u φ : D8.Dart x → ℝ)
    (k : Inc r) (q ref : D4.Inc d)
    {i : D6.Index d x.t} {j : ℕ} {s : Fin d} {u₀ : x.V}
    (hi : D6.index x (recOf x (P7.slot0 hd) r k) q = some i)
    (hp : q.1.pos = j) (hs : q.1.slot = some s.val) (halt : q.1.alt = none)
    (hpos : q.1.pos = ref.1.pos) (hnm : q.2.nm.isSome = ref.2.nm.isSome)
    (hphys : D6.physical x w i = some (j, s))
    (hroot : D4.slotRoot x w j s = some u₀)
    (hgeom : z4Geom x w i j s u₀ (capDet L₀ x w i)) :
    let I := recOf x (P7.slot0 hd) r k
    let req := reqDet L₀ x w I ref i
    let sd := sdefDet L₀ x w I ref i
    let n := capDet L₀ x w i
    let g := if q.2.nm.isNone && D8.successor x w q.1 then gapOf x r k else none
    optVal L₀ p x w (P7.slot0 hd) σ r u φ k q =
      D8.multiplier x w q * SCCube.statusAvg (fun e => (K₀).hProm (u e)) (fun pm =>
        ∑ B ∈ (D8.roots L₀ x req).powerset, (D8.stoppedProb L₀ x req (D0 x w r) B : ℂ) *
          (if q.1.ch = .fore then foreF L₀ p x w σ i j s u₀ n (sd B) pm
           else if q.1.ch = .stop then
             stopF L₀ p x w σ i j s n (sd B) (some (D5.stopGap I.base q.1.pos)) pm
           else outZ L₀ p x w (etaU hd Q ε h p x σ u φ) i n (sd B) g q.1 pm)) := by
  classical
  intro I req sd n g
  have hr : recombinable x w i q :=
    ⟨s, by simp [slotFin, hs, s.isLt], by rw [hp, hphys]⟩
  have hreq := reqDet_congr hd Q ε h x w I q ref i hpos hnm
  rw [← F6.statusAvg_mul_left]
  unfold optVal SCCube.statusAvg
  refine sum_congr rfl fun pm _ => ?_
  by_cases hw : SCCube.statusWt (fun e => (K₀).hProm (u e)) pm = 0
  · rw [hw, Complex.ofReal_zero, zero_mul, zero_mul]
  apply congrArg (_ * ·)
  let η := etaOf L₀ p x σ pm u φ
  have hst := slot_status hd Q ε h p x hphys hroot hgeom σ pm u φ
  by_cases hch : q.1.ch = .fore ∨ q.1.ch = .stop
  · have hnb : ¬ b22Row q := by
      intro hb
      rcases hch with hq | hq <;> simpa [D4.short, hq] using hb.2
    have hsupp := etaOf_support hd Q ε h p x hσ u φ pm hw
    unfold z4V
    simp only [hi, hphys, hroot]
    rw [if_pos ⟨hr, hnb, hch, hsupp, hgeom⟩]
    apply congrArg (D8.multiplier x w q * ·)
    have hR : (⟨w, I, changeInc L₀ p x w η i q, i⟩ : D8.Request x) = reqDet L₀ x w I q i := rfl
    rw [hR, hreq.1]
    refine sum_congr rfl fun B _ => ?_
    rw [hreq.2.2 (D0 x w r) B]
    apply congrArg ((D8.stoppedProb L₀ x req (D0 x w r) B : ℂ) * ·)
    have he := hreq.2.1 B
    unfold sdefDet at he
    rw [he]
    rcases hch with hf | ht
    · rw [if_pos hf, if_pos hf]
      exact (hst _).1
    · have hf : q.1.ch ≠ .fore := by simp [ht]
      rw [if_neg hf, if_neg hf, if_pos ht]
      exact (hst _).2.1 _
  · have hc := not_or.mp hch
    refine (short_probe hd Q ε h p x (D0 x w r) (gapOf x r k) η I q hi hr halt hc).trans ?_
    dsimp only
    rw [hreq.1]
    apply congrArg (D8.multiplier x w q * ·)
    refine sum_congr rfl fun B _ => ?_
    rw [hreq.2.2 (D0 x w r) B, hreq.2.1 B, if_neg hc.1, if_neg hc.2]
    exact congrArg ((D8.stoppedProb L₀ x req (D0 x w r) B : ℂ) * ·) ((hst _).2.2 g q.1)

/-! ### Averaging the smooth fields in 6f over the stopped masks -/

private theorem outputs_mat_props (x : Instc d) {w : Word d x.t} {j : ℕ} {s : Fin d} {lab : RowD}
    (hlab : lab ∈ D4.outputs x w j s) (hm : lab.ch = .mat) :
    ∃ q e : D8.Dart x, q ≠ e ∧ lab.matIO = some (D4.dart q, D4.dart e) := by
  unfold D4.outputs at hlab
  obtain ⟨path, _, hl⟩ := List.mem_flatMap.mp hlab
  rcases List.mem_cons.mp hl with rfl | hl
  · simp [D4.vacant] at hm
  · obtain ⟨q, _, hl⟩ := List.mem_flatMap.mp hl
    rcases List.mem_cons.mp hl with rfl | hl
    · simp at hm
    · obtain ⟨⟨e, test⟩, _, hl⟩ := List.mem_filterMap.mp hl
      by_cases hqe : q = e
      · simp [hqe] at hl
      · simp only [hqe, ↓reduceIte, Option.some.injEq] at hl
        subst hl; exact ⟨q, e, hqe, rfl⟩

private theorem Bmat_lin_sum {α : Type*} (S : Finset α) (c : α → ℂ)
    (F : α → D8.Dart x → (D8.Dart x → ℝ) → ℂ)
    (hF : ∀ a ∈ S, ∀ q, ContDiff ℝ 2 (F a q))
    (q e : D8.Dart x) (u : D8.Dart x → ℝ) :
    SCCube.Bmat (fun _ : Unit => fun q' u' => ∑ a ∈ S, c a * F a q' u') () q e u =
      ∑ a ∈ S, c a * SCCube.Bmat (fun _ : Unit => F a) () q e u := by
  unfold SCCube.Bmat SCCube.pderiv
  have hdiff : ∀ a ∈ S, DifferentiableAt ℝ (fun t : ℝ => c a * F a q (Function.update u e t)) (u e) := by
    intro a ha
    have h1 : DifferentiableAt ℝ (F a q) (Function.update u e (u e)) :=
      (hF a ha q).differentiable (by norm_num) _
    have h2 : DifferentiableAt ℝ (Function.update u e) (u e) := (hasDerivAt_update u e (u e)).differentiableAt
    exact (h1.comp (u e) h2).const_mul (c a)
  rw [deriv_fun_sum hdiff, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a ha => ?_
  have h1 : DifferentiableAt ℝ (fun t : ℝ => F a q (Function.update u e t)) (u e) :=
    ((hF a ha q).differentiable (by norm_num) _).comp (u e) (hasDerivAt_update u e (u e)).differentiableAt
  rw [deriv_const_mul (c a) h1, mul_neg]

private theorem sum_fin_filter {α : Type*} (l : List α) (P : α → Bool) (f : α → ℂ) :
    (∑ o ∈ (univ : Finset (Fin l.length)).filter (fun o => P (l.get o) = true), f (l.get o)) =
      ((l.filter P).map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [Finset.sum_filter]
    have hsucc : (∑ o : Fin (a :: l).length, if P ((a :: l).get o) = true then f ((a :: l).get o) else 0) =
        (if P a = true then f a else 0) +
          ∑ o : Fin l.length, if P (l.get o) = true then f (l.get o) else 0 :=
      Fin.sum_univ_succ (n := l.length) (fun o : Fin (l.length + 1) =>
        if P ((a :: l).get o) = true then f ((a :: l).get o) else 0)
    rw [hsucc, ← Finset.sum_filter, ih, List.filter_cons]
    cases P a <;> simp

private theorem sum_map_finRange {n : ℕ} (g : Fin n → ℂ) :
    ((List.finRange n).map g).sum = ∑ i : Fin n, g i := by
  rw [← List.sum_toFinset g (List.nodup_finRange n)]
  congr 1; ext i; simp

private theorem stopRootsOK_sdefDet_local (w : Word d x.t) (I : IRec2 d) (q : D4.Inc d)
    (i : D6.Index d x.t) (B : D8.Mask d) :
    ∀ sp v, sdefDet L₀ x w I q i B = some (sp, v) →
      v = 1 ∧ SCShort.StopRootsOK (K₀).Lblk (K₀).bblk (D8.T0D (D8.slot x w i (capDet L₀ x w i))) sp := by
  intro sp v hsp
  unfold sdefDet at hsp
  split_ifs at hsp with hpos
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsp)
    refine ⟨rfl, ?_⟩
    have hL : (K₀).Lblk = (L₀).block.Lblk := by rw [P7.altAgy.plan_grid_eq hd Q ε h p x]
    have hb : (K₀).bblk = (L₀).block.bblk := by rw [P7.altAgy.plan_grid_eq hd Q ε h p x]
    rw [hL, hb]
    exact P7.altAgy.stopRootsOK_stopped L₀ x (reqDet L₀ x w I q i) B

private theorem statusAvg_finset_sum {E ι : Type*} [Fintype E] [DecidableEq E]
    (π : E → ℝ) (S : Finset ι) (c : ι → ℂ) (F : ι → (E → Bool) → ℂ) :
    SCCube.statusAvg π (fun pm => ∑ a ∈ S, c a * F a pm) =
      ∑ a ∈ S, c a * SCCube.statusAvg π (F a) := by
  rw [F6.statusAvg_sum]
  exact sum_congr rfl fun a _ => F6.statusAvg_mul_left _ _ _

/-- Average the 6f field over the stopped masks. The same field gives the scalar and matrix
sums because the mask probabilities are independent of the cube coordinates. -/
private theorem slot_mask_sum (h6f : P7K.S6.K3K8Slot hd Q ε h p x)
    (hx : OK (L₀).K ε p x) {w : Word d x.t} (hw : x.P.live w)
    {σ : Finset x.V} (hσ : σ ∈ indepSets x.P.G x.P.S)
    (D_del : D8.Labels x) (I : IRec2 d) (q_ref : D4.Inc d)
    {i : D6.Index d x.t} {j : ℕ} {s₀ : Fin d} {u₀ : x.V}
    (hphys : D6.physical x w i = some (j, s₀))
    (hroot : D4.slotRoot x w j s₀ = some u₀)
    (hgeom : S6.z4Geom x w i j s₀ u₀ (capDet L₀ x w i))
    (g : Option ℕ) :
    let n := capDet L₀ x w i
    let req := reqDet L₀ x w I q_ref i
    let F : D8.Dart x → (D8.Dart x → ℝ) → ℂ := fun q u =>
      ∑ B ∈ (D8.roots L₀ x req).powerset,
        (D8.stoppedProb L₀ x req D_del B : ℂ) *
          P7.altAgy.slotField L₀ p x (D8.slot x w i n) (sdefDet L₀ x w I q_ref i B) σ g q u
    (∀ q, ContDiff ℝ 2 (F q)) ∧
    (∀ q u, (u q = 0 ∨ u q = 1) → F q u = 0) ∧
    (∀ u ∈ SCCube.unitCube (D8.Dart x), ∀ φ : D8.Dart x → ℝ,
      let π : D8.Dart x → ℝ := fun q => (K₀).hProm (u q)
      (SCCube.statusAvg π (fun pm => ∑ B ∈ (D8.roots L₀ x req).powerset,
          (D8.stoppedProb L₀ x req D_del B : ℂ) *
            S6.foreF L₀ p x w σ i j s₀ u₀ n (sdefDet L₀ x w I q_ref i B) pm) +
        (((D4.outputs x w j s₀).filter fun lab => decide (lab.ch ≠ .mat)).map fun lab =>
          SCCube.statusAvg π (fun pm => ∑ B ∈ (D8.roots L₀ x req).powerset,
            (D8.stoppedProb L₀ x req D_del B : ℂ) *
              outZ L₀ p x w (etaU hd Q ε h p x σ u φ) i n (sdefDet L₀ x w I q_ref i B) g lab pm)).sum =
        ((SC.Words.yInc d (spinV σ (D6.vertex x w j)) (spinV σ u₀) : ℝ) : ℂ) -
          (∑ B ∈ (D8.roots L₀ x req).powerset,
            (D8.stoppedProb L₀ x req D_del B : ℂ) *
              SCCube.statusAvg π (S6.stopF L₀ p x w σ i j s₀ n (sdefDet L₀ x w I q_ref i B) g)) +
          ∑ q : D8.Dart x, Hid2.phaseVal (φ q) * SCCube.Bmat (fun _ : Unit => F) () q q u) ∧
      ∀ q e : D8.Dart x,
        (((D4.outputs x w j s₀).filter fun lab =>
            decide (lab.ch = .mat ∧ D4.undart x (lab.matIO.getD (0, 0)).1 = q ∧
              D4.undart x (lab.matIO.getD (0, 0)).2 = e)).map fun lab =>
          SCCube.statusAvg π (fun pm => ∑ B ∈ (D8.roots L₀ x req).powerset,
            (D8.stoppedProb L₀ x req D_del B : ℂ) *
              outZ L₀ p x w (etaU hd Q ε h p x σ u φ) i n (sdefDet L₀ x w I q_ref i B) g lab pm)).sum =
        if q = e then 0 else 2 * Hid2.phaseVal (φ q) * SCCube.Bmat (fun _ : Unit => F) () q e u) := by
  classical
  intro n req F
  have hK := P7.altAgy.plan_grid_ok hd Q ε h p x
  have hC2_B : ∀ B ∈ (D8.roots L₀ x req).powerset, ∀ q,
      ContDiff ℝ 2 (P7.altAgy.slotField L₀ p x (D8.slot x w i n) (sdefDet L₀ x w I q_ref i B) σ g q) :=
    fun B _ q => P7.altAgy.slotField_C2 L₀ p x hK _ _ σ g q
  refine ⟨fun q => ContDiff.sum fun B hB => contDiff_const.mul (hC2_B B hB q),
    fun q u hu => Finset.sum_eq_zero fun B _ => by
      rw [P7.altAgy.slotField_face L₀ p x hK _ _ σ g q u hu, mul_zero], ?_⟩
  intro u hu φ π
  have hsum1 : ∑ B ∈ (D8.roots L₀ x req).powerset, (D8.stoppedProb L₀ x req D_del B : ℂ) = 1 :=
    P7.stopped_mass L₀ x req D_del
  let η := etaU hd Q ε h p x σ u φ
  have hηu : D8.cube L₀ p x η = u := etaU_cube hd Q ε h p x σ hu φ
  have hηρ : D8.phase L₀ p x η = fun q => Hid2.phaseVal (φ q) := rfl
  have hηW : ∀ q, D8.matrixW L₀ p x η q = 2 := fun q => matrixW_embed0 L₀ p x _ q
  have hησ : η.1.1 = σ := rfl
  have hBmat : ∀ q e, SCCube.Bmat (fun _ : Unit => F) () q e u =
      ∑ B ∈ (D8.roots L₀ x req).powerset, (D8.stoppedProb L₀ x req D_del B : ℂ) *
        SCCube.Bmat (fun _ : Unit =>
          P7.altAgy.slotField L₀ p x (D8.slot x w i n) (sdefDet L₀ x w I q_ref i B) σ g) () q e u :=
    fun q e => Bmat_lin_sum x _ _ _ hC2_B q e u
  have hmap : ∀ lab,
      SCCube.statusAvg π (fun pm => ∑ B ∈ (D8.roots L₀ x req).powerset,
        (D8.stoppedProb L₀ x req D_del B : ℂ) *
          outZ L₀ p x w (etaU hd Q ε h p x σ u φ) i n (sdefDet L₀ x w I q_ref i B) g lab pm) =
      ∑ B ∈ (D8.roots L₀ x req).powerset, (D8.stoppedProb L₀ x req D_del B : ℂ) *
        SCCube.statusAvg π (S6.outZ L₀ p x w η i n (sdefDet L₀ x w I q_ref i B) g lab) := by
    intro lab
    rw [statusAvg_finset_sum]
  constructor
  · -- Scalar identity
    rw [statusAvg_finset_sum]
    rw [List.map_congr_left fun lab _ => hmap lab, list_sum_finset, ← Finset.sum_add_distrib]
    have hB_each : ∀ B ∈ (D8.roots L₀ x req).powerset,
        (D8.stoppedProb L₀ x req D_del B : ℂ) *
            SCCube.statusAvg π (S6.foreF L₀ p x w σ i j s₀ u₀ n (sdefDet L₀ x w I q_ref i B)) +
          (((D4.outputs x w j s₀).filter fun lab => decide (lab.ch ≠ .mat)).map fun lab =>
            (D8.stoppedProb L₀ x req D_del B : ℂ) *
              SCCube.statusAvg π (S6.outZ L₀ p x w η i n (sdefDet L₀ x w I q_ref i B) g lab)).sum =
        (D8.stoppedProb L₀ x req D_del B : ℂ) *
          (((SC.Words.yInc d (spinV σ (D6.vertex x w j)) (spinV σ u₀) : ℝ) : ℂ) -
            SCCube.statusAvg π (S6.stopF L₀ p x w σ i j s₀ n (sdefDet L₀ x w I q_ref i B) g) +
            ∑ q : D8.Dart x, Hid2.phaseVal (φ q) *
              SCCube.Bmat (fun _ : Unit =>
                P7.altAgy.slotField L₀ p x (D8.slot x w i n) (sdefDet L₀ x w I q_ref i B) σ g) () q q u) := by
      intro B _
      rw [List.sum_map_mul_left, ← mul_add]
      congr 1
      have hk := (h6f hx w hw i j s₀ u₀ n hphys hroot hgeom η hσ
        (sdefDet L₀ x w I q_ref i B) (stopRootsOK_sdefDet_local hd Q ε h p x w I q_ref i B) g).1
      simpa only [hηu, hηρ, hησ] using hk
    rw [Finset.sum_congr rfl hB_each]
    simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      hsum1, one_mul]
    congr 1
    simp_rw [hBmat, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun B _ => ?_
    refine Finset.sum_congr rfl fun q _ => by ring
  · -- Matrix identity
    intro q e
    by_cases hqe : q = e
    · rw [if_pos hqe]
      refine List.sum_eq_zero fun v hv => ?_
      obtain ⟨lab, hlab, -⟩ := List.mem_map.mp hv
      obtain ⟨hlab_o, hcond⟩ := List.mem_filter.mp hlab
      obtain ⟨hm, hq1, he1⟩ := of_decide_eq_true hcond
      obtain ⟨q', e', hne', hio⟩ := outputs_mat_props x hlab_o hm
      rw [hio] at hq1 he1
      simp only [Option.getD_some, undart_dart] at hq1 he1
      exact absurd (hq1.trans (hqe.trans he1.symm)) hne'
    · rw [if_neg hqe]
      have hfilt : ((D4.outputs x w j s₀).filter fun lab =>
            decide (lab.ch = .mat ∧ D4.undart x (lab.matIO.getD (0, 0)).1 = q ∧
              D4.undart x (lab.matIO.getD (0, 0)).2 = e)) =
          ((D4.outputs x w j s₀).filter fun lab =>
            decide (lab.ch = .mat ∧ lab.matIO = some (D4.dart q, D4.dart e))) := by
        refine List.filter_congr fun lab hlab => ?_
        simp only [decide_eq_decide]
        constructor
        · rintro ⟨hm, hq1, he1⟩
          obtain ⟨q', e', _, hio⟩ := outputs_mat_props x hlab hm
          rw [hio] at hq1 he1
          simp only [Option.getD_some, undart_dart] at hq1 he1
          exact ⟨hm, by rw [hio, hq1, he1]⟩
        · rintro ⟨hm, hio⟩
          exact ⟨hm, by rw [hio]; simp [undart_dart], by rw [hio]; simp [undart_dart]⟩
      rw [hfilt]
      rw [List.map_congr_left fun lab _ => hmap lab, list_sum_finset, hBmat, Finset.mul_sum]
      refine Finset.sum_congr rfl fun B _ => ?_
      rw [List.sum_map_mul_left]
      have hk := (h6f hx w hw i j s₀ u₀ n hphys hroot hgeom η hσ
        (sdefDet L₀ x w I q_ref i B) (stopRootsOK_sdefDet_local hd Q ε h p x w I q_ref i B) g).2 q e hqe
      simp only [hηu, hηρ, hηW, hησ] at hk
      rw [hk]; ring

/-- Filtering `sideMenuL` to a single target slot `some s.val` yields `atSlotL` at `s`. -/
private theorem sideMenuL_filter_slot {w : Word d x.t} {r : Replay d x.t}
    {v : WWord d} {ro : Role} {a : Side d} (hpt : a.piv < x.t)
    (l₀ : Fin (d - 1)) (hc : ⟨a.piv, hpt⟩ ∈ r.src.centered → l₀ = a.lab) :
    let J := slotL (letterAt w ⟨a.piv, hpt⟩)
    let s := D2.sideSlot J l₀
    let nm : TieName d := ⟨v.hist, v.s, ro, false⟩
    (sideMenuL x w r v ro a).filter (fun q => decide (q.1.slot = some s.val)) =
      atSlotL x w v.s a.piv (some nm) s := by
  intro J s nm
  have hinj : Function.Injective (D2.sideSlot J) := by
    obtain ⟨n, hn⟩ : ∃ n, d = n + 1 := ⟨d - 1, by have := J.isLt; omega⟩
    subst hn; exact Fin.succAbove_right_injective
  have hfilt_at : ∀ l : Fin (d - 1),
      (atSlotL x w v.s a.piv (some nm) (D2.sideSlot J l)).filter
          (fun q => decide (q.1.slot = some s.val)) =
        if l = l₀ then atSlotL x w v.s a.piv (some nm) s else [] := by
    intro l
    by_cases hl : l = l₀
    · subst hl; rw [if_pos rfl, List.filter_eq_self]
      intro q hq; obtain ⟨lab, hlab, rfl⟩ := List.mem_map.mp hq
      exact decide_eq_true (labelsAt_props x w hlab).2
    · rw [if_neg hl, List.filter_eq_nil_iff]
      intro q hq hdec
      obtain ⟨lab, hlab, rfl⟩ := List.mem_map.mp hq
      have h1 := (labelsAt_props x w hlab).2
      have h2 : lab.slot = some s.val := of_decide_eq_true hdec
      rw [h1] at h2
      exact hl (hinj (Fin.ext (Option.some.inj h2)))
  unfold sideMenuL
  rw [dif_pos hpt, List.filter_flatMap]
  split_ifs with hcen
  · rw [List.flatMap_singleton, ← hc hcen, hfilt_at l₀, if_pos rfl]
  · rw [show ((List.finRange (d - 1)).flatMap fun l =>
        (atSlotL x w v.s a.piv (some nm) (D2.sideSlot J l)).filter
          fun q => decide (q.1.slot = some s.val)) =
        (List.finRange (d - 1)).flatMap fun l =>
          if l = l₀ then atSlotL x w v.s a.piv (some nm) s else [] from
      List.flatMap_congr fun l _ => hfilt_at l]
    have hmem : l₀ ∈ List.finRange (d - 1) := List.mem_finRange l₀
    have hnd : (List.finRange (d - 1)).Nodup := List.nodup_finRange (d - 1)
    obtain ⟨L₁, L₂, hsp⟩ := List.append_of_mem hmem
    have hnot : ∀ l ∈ L₁ ++ L₂, l ≠ l₀ := by
      intro l hl heq
      rw [heq] at hl
      rw [hsp, List.nodup_append] at hnd
      rcases List.mem_append.mp hl with h1 | h2
      · exact hnd.2.2 l₀ h1 l₀ List.mem_cons_self rfl
      · exact (List.nodup_cons.mp hnd.2.1).1 h2
    rw [hsp, List.flatMap_append, List.flatMap_cons, if_pos rfl]
    have h1 : (L₁.flatMap fun l => if l = l₀ then atSlotL x w v.s a.piv (some nm) s else []) = [] :=
      List.flatMap_eq_nil_iff.mpr fun l hl => if_neg (hnot l (List.mem_append_left _ hl))
    have h2 : (L₂.flatMap fun l => if l = l₀ then atSlotL x w v.s a.piv (some nm) s else []) = [] :=
      List.flatMap_eq_nil_iff.mpr fun l hl => if_neg (hnot l (List.mem_append_right _ hl))
    rw [h1, h2, List.nil_append, List.append_nil]

/-! ### From the indexed option sums to the label menus -/

private def matLabel (q e : D8.Dart x) (o : D4.Inc d) : Bool :=
  decide (o.1.ch = .mat ∧ outRow x o = q ∧ inRow x o = e)

section Menus
variable (L : Plan d) (p' : Par) (w : Word d x.t) (s0 : Fin d) (σ : Finset x.V)
  (r : Replay d x.t) (js : List (Option ℕ)) (u φ : D8.Dart x → ℝ) (k : Inc r)

private theorem scalC_list :
    scalC L p' x w s0 σ r js u φ k =
      (((optList x w r js k).filter fun o => !isMatRow o).map
        (optVal L p' x w s0 σ r u φ k)).sum := by
  unfold scalC scalSum
  rw [← sum_fin_filter]
  simp

private theorem matC_list (q e : D8.Dart x) :
    matC L p' x w s0 σ r js u φ k q e =
      (((optList x w r js k).filter (matLabel x q e)).map
        (optVal L p' x w s0 σ r u φ k)).sum := by
  unfold matC matSum
  rw [← sum_fin_filter]
  simp only [matLabel, isMatRow, decide_eq_true_eq]

variable (wd j : ℕ) (nm : Option (TieName d)) (s : Fin d) (f : D4.Inc d → ℂ)

private theorem slot_scalar :
    (((atSlotL x w wd j nm s).filter fun o => !isMatRow o).map f).sum =
    f (D4.annotate wd nm (D4.vacant j s .fore)) +
      (((D4.outputs x w j s).filter fun lab => decide (lab.ch ≠ .mat)).map fun lab =>
        f (D4.annotate wd nm lab)).sum := by
  rw [atSlotL, labelsAt, List.map_cons, List.filter_cons_of_pos (by rfl),
    List.map_cons, List.sum_cons, List.filter_map, List.map_map]
  simp only [decide_not]
  rfl

private theorem slot_matrix (q e : D8.Dart x) :
    (((atSlotL x w wd j nm s).filter (matLabel x q e)).map f).sum =
      (((D4.outputs x w j s).filter fun lab =>
        decide (lab.ch = .mat ∧ D4.undart x (lab.matIO.getD (0, 0)).1 = q ∧
          D4.undart x (lab.matIO.getD (0, 0)).2 = e)).map fun lab =>
        f (D4.annotate wd nm lab)).sum := by
  rw [atSlotL, labelsAt, List.map_cons, List.filter_cons_of_neg (by
    simp [matLabel, D4.annotate, D4.vacant]), List.filter_map, List.map_map]
  rfl

end Menus

/-- One field for each ordinary side and each directional word, with the option sums
of (K9) from projection.md:134–153 and words.md:9–13. -/
theorem incValues_proof_cx : IncValues hd Q ε h p x := by
  intro h6f hx w hw r hr σ hσ js hjs
  classical
  have hR : 1 ≤ p.R := hx.1
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  have hfin : r ∈ finals L₀ p x (permanents x.P w) := (List.mem_filter.mp hr).1
  obtain ⟨β, _, hβ⟩ := Finset.mem_image.mp hjs
  have hfin_u : ∀ v ∈ words r.work, v.st.unfinished = false := by
    have hu := D3.finished L₀ p x _ r hfin
    intro v hv
    have hv' : Item.wd v ∈ r.work := P7.Shuffle.word_mem hv
    simpa [Item.isUnf] using List.any_eq_false.mp hu _ hv'
  have hjs_eq : js = (sideIncs (words r.work)).map (fun z => D8.imageSlot x w r.src β z.2.2) := by
    rw [← hβ, P7.joint, leaves_eq _ hfin_u, List.map_map]; rfl
  suffices h_each : ∀ k : Inc r, ∃ F : D8.Dart x → (D8.Dart x → ℝ) → ℂ,
      (∀ q, ContDiff ℝ 2 (F q)) ∧
      (∀ q u, (u q = 0 ∨ u q = 1) → F q u = 0) ∧
      ∀ u ∈ SCCube.unitCube (D8.Dart x), ∀ φ : D8.Dart x → ℝ,
        scalC L₀ p x w (P7.slot0 hd) σ r js u φ k =
          Yinc x w σ r js k + ∑ q, Hid2.phaseVal (φ q) * SCCube.Bmat (fun _ : Unit => F) () q q u ∧
        ∀ q e, matC L₀ p x w (P7.slot0 hd) σ r js u φ k q e =
          if q = e then 0 else 2 * Hid2.phaseVal (φ q) * SCCube.Bmat (fun _ : Unit => F) () q e u by
    choose V hV1 hV2 hV3 using h_each
    refine ⟨V, hV1, fun k q u _ hu => hV2 k q u hu, fun u hu φ =>
      ⟨fun k => (hV3 k u hu φ).1, fun k q e => (hV3 k u hu φ).2 q e⟩⟩
  intro k
  cases k with
  | inl k =>
    -- Side incidence `(v, ro, a)`
    set z := (sideIncs (words r.work)).get k with hz_def
    rcases z with ⟨v, ro, a⟩
    have hmem : (v, ro, a) ∈ sideIncs (words r.work) := hz_def ▸ List.get_mem _ k
    obtain ⟨v₀, hv, hvv, hcases⟩ := mem_sideIncs hmem
    simp only at hvv hcases; subst hvv
    have hvw : Item.wd v ∈ r.work := P7.Shuffle.word_mem hv
    obtain ⟨hs1, hse, het, _, hclean⟩ := P7.altAgy.word_clean L₀ p x w hR hg hw hfin hvw
    have hpos := word_facts hd Q ε h p x hx hr hv
    have hpiv : a.piv ∈ Icc v.s v.e := by
      have hst := hpos.2; unfold WWord.StPos at hst
      rcases hcases with ⟨a', b', hst', hab⟩ | ⟨a', hst', _, hza⟩
      · rw [hst'] at hst
        rcases hab with ⟨_, hza⟩ | ⟨_, hzb⟩
        · rw [hza]; exact mem_Icc.mpr ⟨hst.2.1, hst.2.2.1⟩
        · rw [hzb]; exact mem_Icc.mpr ⟨hst.2.2.2.1, hst.2.2.2.2⟩
      · rw [hst'] at hst; rw [hza]; exact mem_Icc.mpr hst
    have hpt : a.piv < x.t := by have := mem_Icc.mp hpiv; omega
    have hj1 : 1 ≤ a.piv := by have := mem_Icc.mp hpiv; omega
    let i_fin : Fin x.t := ⟨a.piv, hpt⟩
    let J := slotL (letterAt w i_fin)
    let l₀ := if i_fin ∈ r.src.centered then a.lab else β i_fin a.lab
    let s₀ := D2.sideSlot J l₀
    let nm : TieName d := ⟨v.hist, v.s, ro, false⟩
    have hjs_k : js.getD k none = some s₀.val := by
      rw [hjs_eq, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem k.isLt]
      simp only [Option.map_some, Option.getD_some]
      have hget_a : ((sideIncs (words r.work))[k.val]'k.isLt).2.2 = a := by
        simpa [List.get_eq_getElem] using congrArg (fun t => t.2.2) hz_def.symm
      rw [hget_a]; unfold D8.imageSlot; rw [dif_pos hpt]
    have hopt_eq : optList x w r js (.inl k) = atSlotL x w v.s a.piv (some nm) s₀ := by
      unfold optList; simp only [← hz_def, hjs_k]
      exact sideMenuL_filter_slot x hpt l₀ (fun hc => if_pos hc)
    -- Compute index, physical, slotRoot, z4Geom for this slot
    have hcl_f := P7.altAgy.clean_slot_full x w hw hs1 (by omega) hclean hpiv
    obtain ⟨u₀, hroot, hslotAt, -⟩ := hcl_f.1 s₀
    let q_ref := D4.annotate v.s (some nm) (D4.vacant a.piv s₀ .fore)
    have hq_ref_mem : q_ref ∈ optList x w r js (.inl k) := by
      rw [hopt_eq]; exact List.mem_map_of_mem List.mem_cons_self
    have ha_get : ((sideIncs (words r.work)).get k).2.2 = a := congrArg (fun t => t.2.2) hz_def.symm
    obtain ⟨s', win, _, _, hlab_ref, _, _, hidx_ref, _, _, hphys_ref⟩ :=
      side_data hd Q ε h p x hx hw hr k hq_ref_mem
    rw [ha_get] at hphys_ref
    have hs'_eq : s' = s₀ := Fin.ext (Option.some.inj (labelsAt_props x w hlab_ref).2.symm)
    subst hs'_eq
    have hgeom : S6.z4Geom x w (.inl win) a.piv s₀ u₀ (capDet L₀ x w (.inl win)) :=
      z4Geom_of_clean hd Q ε h x hw hj1 hpt hphys_ref hroot
    have hslot := slot_mask_sum hd Q ε h p x h6f hx hw hσ (D0 x w r)
      (recOf x (P7.slot0 hd) r (.inl k)) q_ref hphys_ref hroot hgeom none
    refine ⟨_, hslot.1, hslot.2.1, fun u hu φ => ?_⟩
    obtain ⟨hS, hM⟩ := hslot.2.2 u hu φ
    have hidx_lab : ∀ lab ∈ labelsAt x w a.piv s₀,
        D6.index x (recOf x (P7.slot0 hd) r (.inl k)) (D4.annotate v.s (some nm) lab) = some (.inl win) := by
      intro lab hlab
      have hlp := labelsAt_props x w hlab
      have hsame : D6.index x (recOf x (P7.slot0 hd) r (.inl k)) (D4.annotate v.s (some nm) lab) =
          D6.index x (recOf x (P7.slot0 hd) r (.inl k)) q_ref := by
        unfold D6.index; simp only [q_ref, D4.annotate, hlp.1, hlp.2]; rfl
      rw [hsame, hidx_ref]
    have hmult_lab : ∀ lab : RowD, D8.multiplier x w (D4.annotate v.s (some nm) lab) = 1 := fun lab => by
      simp [D8.multiplier, D4.annotate]
    have hval_fore : optVal L₀ p x w (P7.slot0 hd) σ r u φ (.inl k) q_ref =
        SCCube.statusAvg (fun q => (K₀).hProm (u q)) (fun pm =>
          ∑ B ∈ (D8.roots L₀ x (reqDet L₀ x w (recOf x (P7.slot0 hd) r (.inl k)) q_ref (.inl win))).powerset,
            (D8.stoppedProb L₀ x (reqDet L₀ x w (recOf x (P7.slot0 hd) r (.inl k)) q_ref (.inl win)) (D0 x w r) B : ℂ) *
              S6.foreF L₀ p x w σ (.inl win) a.piv s₀ u₀ (capDet L₀ x w (.inl win))
                (sdefDet L₀ x w (recOf x (P7.slot0 hd) r (.inl k)) q_ref (.inl win) B) pm) := by
      rw [optVal_slot hd Q ε h p x (r := r) hσ u φ (.inl k) q_ref q_ref hidx_ref rfl rfl rfl rfl rfl
        hphys_ref hroot hgeom, show D8.multiplier x w q_ref = 1 from hmult_lab _, one_mul]
      rfl
    have hval_out : ∀ lab ∈ D4.outputs x w a.piv s₀,
        optVal L₀ p x w (P7.slot0 hd) σ r u φ (.inl k) (D4.annotate v.s (some nm) lab) =
        SCCube.statusAvg (fun q => (K₀).hProm (u q)) (fun pm =>
          ∑ B ∈ (D8.roots L₀ x (reqDet L₀ x w (recOf x (P7.slot0 hd) r (.inl k)) q_ref (.inl win))).powerset,
            (D8.stoppedProb L₀ x (reqDet L₀ x w (recOf x (P7.slot0 hd) r (.inl k)) q_ref (.inl win)) (D0 x w r) B : ℂ) *
              outZ L₀ p x w (etaU hd Q ε h p x σ u φ) (.inl win) (capDet L₀ x w (.inl win))
                (sdefDet L₀ x w (recOf x (P7.slot0 hd) r (.inl k)) q_ref (.inl win) B) none lab pm) := by
      intro lab hlab
      have hch := outputs_ch x hlab
      have hlp := labelsAt_props x w (List.mem_cons_of_mem _ hlab)
      have hi := hidx_lab lab (List.mem_cons_of_mem _ hlab)
      have ha := (labelsAt_label x w a.piv s₀ lab (List.mem_cons_of_mem _ hlab)).2.1
      rw [optVal_slot hd Q ε h p x (r := r) hσ u φ (.inl k) (D4.annotate v.s (some nm) lab) q_ref hi hlp.1 hlp.2 ha hlp.1 rfl
        hphys_ref hroot hgeom, hmult_lab, one_mul]
      have hq1 : (D4.annotate v.s (some nm) lab).1 = lab := rfl
      simp only [hq1, if_neg hch.1, if_neg hch.2]
      rfl
    have hY_eq : Yinc x w σ r js (.inl k) =
        ((SC.Words.yInc d (spinV σ (D6.vertex x w a.piv)) (spinV σ u₀) : ℝ) : ℂ) := by
      unfold Yinc P7.slotSpin
      simp only [← hz_def, hjs_k, dif_pos hpt, s₀.isLt, ↓reduceDIte]
      have hvx : D6.vertex x w a.piv = pivAt x.P w i_fin :=
        SCB25.bareVtx_eq_pivAt_proof x.P w a.piv hpt
      rw [hvx, hslotAt]; rfl
    have hstop0 : (∑ B ∈ (D8.roots L₀ x (reqDet L₀ x w (recOf x (P7.slot0 hd) r (.inl k)) q_ref (.inl win))).powerset,
        (D8.stoppedProb L₀ x (reqDet L₀ x w (recOf x (P7.slot0 hd) r (.inl k)) q_ref (.inl win)) (D0 x w r) B : ℂ) *
          SCCube.statusAvg (fun q => (K₀).hProm (u q))
            (S6.stopF L₀ p x w σ (.inl win) a.piv s₀ (capDet L₀ x w (.inl win))
              (sdefDet L₀ x w (recOf x (P7.slot0 hd) r (.inl k)) q_ref (.inl win) B) none)) = 0 := by
      refine Finset.sum_eq_zero fun B _ => ?_
      simp [S6.stopF, SCCube.statusAvg]
    constructor
    · -- `scalC (.inl k)`
      rw [scalC_list, hopt_eq, slot_scalar, hval_fore,
        List.map_congr_left fun lab hlab => hval_out lab (List.mem_filter.mp hlab).1,
        hS, hstop0, sub_zero, hY_eq]
    · intro q e
      rw [matC_list, hopt_eq, slot_matrix,
        List.map_congr_left fun lab hlab => hval_out lab (List.mem_filter.mp hlab).1]
      exact hM q e
  | inr k =>
    -- Directional incidence `v = (dirIncs (words r.work)).get k`, `v.st = .CD i_c`
    set v := (dirIncs (words r.work)).get k with hv_def
    have hv_mem : v ∈ dirIncs (words r.work) := hv_def ▸ List.get_mem _ k
    obtain ⟨hv_w, hv_cd⟩ := List.mem_filter.mp hv_mem
    obtain ⟨i_c, hi_c⟩ : ∃ i_c, v.st = .CD i_c := by
      cases hst : v.st <;> simp [hst, WSt.cdPiv] at hv_cd ⊢
    have hpiv_eq : pivOf v = i_c := by simp [pivOf, hi_c, WSt.cdPiv]
    have hvm_eq : P7.Stretch.vm v = i_c := by simp [P7.Stretch.vm, D4.mark, hi_c, WSt.cdPiv]
    have hvw : Item.wd v ∈ r.work := P7.Shuffle.word_mem hv_w
    obtain ⟨hs1, hse, het, _, hclean⟩ := P7.altAgy.word_clean L₀ p x w hR hg hw hfin hvw
    have hpos := word_facts hd Q ε h p x hx hr hv_w
    have hic_in : i_c ∈ Icc v.s v.e := by
      have hst := hpos.2; unfold WWord.StPos at hst; rw [hi_c] at hst; exact mem_Icc.mpr hst
    have hic_1 : 1 ≤ i_c := by have := mem_Icc.mp hic_in; omega
    have hic_t : i_c < x.t := by have := mem_Icc.mp hic_in; omega
    have hic_t1 : i_c + 1 < x.t := by have := mem_Icc.mp hic_in; omega
    let i_fin : Fin x.t := ⟨i_c, hic_t⟩
    let J := slotL (letterAt w i_fin)
    have hcl_f := P7.altAgy.clean_slot_full x w hw hs1 (by omega) hclean hic_in
    choose u₀_s hroot_s hslotAt_s hadj_s using hcl_f.1
    let idx_s : Fin d → D6.Index d x.t := fun s => .inr (⟨i_c, by omega⟩, s)
    let mult_s : Fin d → ℂ := fun s => if s = J then 1 - (d : ℂ) else 1
    let g_v : ℕ := P7.Stretch.following r v - i_c
    let g_s : Fin d → Option ℕ := fun s => if s = J then some g_v else none
    let q_ref : Fin d → D4.Inc d := fun s => D4.annotate i_c none (D4.vacant i_c s .fore)
    have hphys_s : ∀ s : Fin d, D6.physical x w (idx_s s) = some (i_c, s) := fun _ => rfl
    have hgeom_s : ∀ s : Fin d, S6.z4Geom x w (idx_s s) i_c s (u₀_s s) (capDet L₀ x w (idx_s s)) :=
      fun s => z4Geom_of_clean hd Q ε h x hw hic_1 hic_t (hphys_s s) (hroot_s s)
    let F_s : Fin d → D8.Dart x → (D8.Dart x → ℝ) → ℂ := fun s q u =>
      ∑ B ∈ (D8.roots L₀ x (reqDet L₀ x w (recOf x (P7.slot0 hd) r (.inr k)) (q_ref s) (idx_s s))).powerset,
        (D8.stoppedProb L₀ x (reqDet L₀ x w (recOf x (P7.slot0 hd) r (.inr k)) (q_ref s) (idx_s s)) (D0 x w r) B : ℂ) *
          P7.altAgy.slotField L₀ p x (D8.slot x w (idx_s s) (capDet L₀ x w (idx_s s)))
            (sdefDet L₀ x w (recOf x (P7.slot0 hd) r (.inr k)) (q_ref s) (idx_s s) B) σ (g_s s) q u
    let F_tot : D8.Dart x → (D8.Dart x → ℝ) → ℂ := fun q u => ∑ s : Fin d, mult_s s * F_s s q u
    have hslot_s := fun (s : Fin d) => slot_mask_sum hd Q ε h p x h6f hx hw hσ (D0 x w r)
        (recOf x (P7.slot0 hd) r (.inr k)) (q_ref s) (hphys_s s) (hroot_s s) (hgeom_s s) (g_s s)
    refine ⟨F_tot,
      fun q => ContDiff.sum fun s _ => contDiff_const.mul ((hslot_s s).1 q),
      fun q u hu => Finset.sum_eq_zero fun s _ =>
        mul_eq_zero.mpr (.inr ((hslot_s s).2.1 q u hu)), ?_⟩
    intro u hu φ
    have hB_tot : ∀ q e, SCCube.Bmat (fun _ : Unit => F_tot) () q e u =
        ∑ s : Fin d, mult_s s * SCCube.Bmat (fun _ : Unit => F_s s) () q e u :=
      fun q e => Bmat_lin_sum x univ mult_s F_s (fun s _ => (hslot_s s).1) q e u
    have hsucc_eq : ∀ (s : Fin d) (lab : RowD), lab.pos = i_c → lab.slot = some s.val →
        D8.successor x w lab = decide (s = J) := by
      intro s lab hp hs
      unfold D8.successor slotChron
      rw [hp, dif_pos hic_t, hs]
      simp only [Option.map_some, Option.some.injEq, Fin.val_inj]
      exact decide_eq_decide.mpr eq_comm
    have hmult_eq : ∀ (s : Fin d) (lab : RowD), lab.pos = i_c → lab.slot = some s.val →
        D8.multiplier x w (D4.annotate i_c none lab) = mult_s s := by
      intro s lab hp hs
      unfold D8.multiplier mult_s
      simp only [D4.annotate, Option.isNone_none, Bool.true_and, hsucc_eq s lab hp hs]
      by_cases h1 : s = J <;> simp [h1]
    have hidx_dir : ∀ (s : Fin d) (lab : RowD), lab.pos = i_c → lab.slot = some s.val →
        D6.index x (recOf x (P7.slot0 hd) r (.inr k)) (D4.annotate i_c none lab) = some (idx_s s) := by
      intro s lab hp hs
      simp [D6.index, D4.annotate, hp, hs, D6.atFin, show i_c < x.t + 1 by omega, s.isLt, idx_s]
    have hval_fore : ∀ s : Fin d,
        optVal L₀ p x w (P7.slot0 hd) σ r u φ (.inr k) (q_ref s) =
        mult_s s * SCCube.statusAvg (fun q => (K₀).hProm (u q)) (fun pm =>
          ∑ B ∈ (D8.roots L₀ x (reqDet L₀ x w (recOf x (P7.slot0 hd) r (.inr k)) (q_ref s) (idx_s s))).powerset,
            (D8.stoppedProb L₀ x (reqDet L₀ x w (recOf x (P7.slot0 hd) r (.inr k)) (q_ref s) (idx_s s)) (D0 x w r) B : ℂ) *
              S6.foreF L₀ p x w σ (idx_s s) i_c s (u₀_s s) (capDet L₀ x w (idx_s s))
                (sdefDet L₀ x w (recOf x (P7.slot0 hd) r (.inr k)) (q_ref s) (idx_s s) B) pm) := by
      intro s
      rw [optVal_slot hd Q ε h p x (r := r) hσ u φ (.inr k) (q_ref s) (q_ref s) (hidx_dir s (D4.vacant i_c s .fore) rfl rfl)
        rfl rfl rfl rfl rfl (hphys_s s) (hroot_s s) (hgeom_s s),
        show D8.multiplier x w (q_ref s) = mult_s s from hmult_eq s _ rfl rfl]
      rfl
    have hval_out : ∀ (s : Fin d) (lab : RowD), lab ∈ D4.outputs x w i_c s →
        optVal L₀ p x w (P7.slot0 hd) σ r u φ (.inr k) (D4.annotate i_c none lab) =
        mult_s s * SCCube.statusAvg (fun q => (K₀).hProm (u q)) (fun pm =>
          ∑ B ∈ (D8.roots L₀ x (reqDet L₀ x w (recOf x (P7.slot0 hd) r (.inr k)) (q_ref s) (idx_s s))).powerset,
            (D8.stoppedProb L₀ x (reqDet L₀ x w (recOf x (P7.slot0 hd) r (.inr k)) (q_ref s) (idx_s s)) (D0 x w r) B : ℂ) *
              outZ L₀ p x w (etaU hd Q ε h p x σ u φ) (idx_s s) (capDet L₀ x w (idx_s s))
                (sdefDet L₀ x w (recOf x (P7.slot0 hd) r (.inr k)) (q_ref s) (idx_s s) B) (g_s s) lab pm) := by
      intro s lab hlab
      have hch := outputs_ch x hlab
      have hlp := labelsAt_props x w (List.mem_cons_of_mem _ hlab)
      have ha := (labelsAt_label x w i_c s lab (List.mem_cons_of_mem _ hlab)).2.1
      rw [optVal_slot hd Q ε h p x (r := r) hσ u φ (.inr k) (D4.annotate i_c none lab) (q_ref s) (hidx_dir s lab hlp.1 hlp.2)
        hlp.1 hlp.2 ha hlp.1 rfl (hphys_s s) (hroot_s s) (hgeom_s s),
        hmult_eq s lab hlp.1 hlp.2]
      have hq1 : (D4.annotate i_c (none : Option (TieName d)) lab).1 = lab := rfl
      have hgap_eq : (if (D4.annotate i_c (none : Option (TieName d)) lab).2.nm.isNone &&
          D8.successor x w lab then gapOf x r (.inr k) else none) = g_s s := by
        simp only [D4.annotate, Option.isNone_none, Bool.true_and, hsucc_eq s lab hlp.1 hlp.2,
          gapOf, ← hv_def, hvm_eq, g_s, g_v]
        by_cases hs : s = J <;> simp [hs]
      simp only [hq1, if_neg hch.1, if_neg hch.2, hgap_eq]
    have hstop_gap : D5.stopGap (recOf x (P7.slot0 hd) r (.inr k)).base i_c = g_v := by
      unfold D5.stopGap recOf canonRec
      simp only [← hv_def, hpiv_eq, List.tail_cons, List.nil_append, List.zip_cons_cons,
        List.zip_nil_right, List.find?_cons_of_pos, beq_self_eq_true, Option.map_some,
        Option.getD_some, g_v]
    have hval_stop : optVal L₀ p x w (P7.slot0 hd) σ r u φ (.inr k)
          (D4.annotate i_c none (D4.vacant i_c J .stop)) =
        mult_s J * ∑ B ∈ (D8.roots L₀ x (reqDet L₀ x w (recOf x (P7.slot0 hd) r (.inr k)) (q_ref J) (idx_s J))).powerset,
          (D8.stoppedProb L₀ x (reqDet L₀ x w (recOf x (P7.slot0 hd) r (.inr k)) (q_ref J) (idx_s J)) (D0 x w r) B : ℂ) *
            SCCube.statusAvg (fun q => (K₀).hProm (u q))
              (S6.stopF L₀ p x w σ (idx_s J) i_c J (capDet L₀ x w (idx_s J))
                (sdefDet L₀ x w (recOf x (P7.slot0 hd) r (.inr k)) (q_ref J) (idx_s J) B) (some g_v)) := by
      have hq_ch : (D4.annotate i_c (none : Option (TieName d)) (D4.vacant i_c J .stop)).1.ch = .stop := rfl
      have hq_pos : (D4.annotate i_c (none : Option (TieName d)) (D4.vacant i_c J .stop)).1.pos = i_c := rfl
      rw [optVal_slot hd Q ε h p x (r := r) hσ u φ (.inr k)
        (D4.annotate i_c none (D4.vacant i_c J .stop)) (q_ref J)
        (hidx_dir J (D4.vacant i_c J .stop) rfl rfl)
        rfl rfl rfl rfl rfl (hphys_s J) (hroot_s J) (hgeom_s J), hmult_eq J (D4.vacant i_c J .stop) rfl rfl,
        ← statusAvg_finset_sum]
      simp only [hq_ch, hq_pos, hstop_gap, ↓reduceIte, reduceCtorEq]
    -- The physical direction uses the next pivot at J and the unpermuted sides elsewhere.
    have hY_eq : Yinc x w σ r js (.inr k) =
        ∑ s : Fin d, mult_s s * ((SC.Words.yInc d (spinV σ (D6.vertex x w i_c)) (spinV σ (u₀_s s)) : ℝ) : ℂ) := by
      unfold mult_s
      rw [← P7.altAgy.dirM_eq_sum_yInc hd (spinV σ (D6.vertex x w i_c)) (fun s => spinV σ (u₀_s s)) J]
      unfold Yinc D3.Spins.forward SC.Words.dirM
      simp only [← hv_def, hpiv_eq]
      congr 1
      have ha_i : (D3.physical x w r.src 1 σ).a i_c = spinV σ (D6.vertex x w i_c) := by
        simp only [D3.physical, dif_pos hic_t]
        exact congrArg (spinV σ) (SCB25.bareVtx_eq_pivAt_proof x.P w i_c hic_t).symm
      have ha_i1 : (D3.physical x w r.src 1 σ).a (i_c + 1) = spinV σ (u₀_s J) := by
        have huJ : u₀_s J = D6.vertex x w (i_c + 1) :=
          Option.some.inj ((hroot_s J).symm.trans hcl_f.2.1)
        rw [huJ]; simp only [D3.physical, dif_pos hic_t1]
        exact congrArg (spinV σ) (SCB25.bareVtx_eq_pivAt_proof x.P w (i_c + 1) hic_t1).symm
      rw [ha_i, ha_i1]
      congr 1
      obtain ⟨n, hn⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
      have hcast_sum : ∀ {n' : ℕ} (hn' : d = n' + 1),
          (∑ j : Fin (d - 1), (D3.physical x w r.src 1 σ).side ⟨i_c, j⟩) =
            ∑ s ∈ univ.erase J, SC.Words.yInc d (spinV σ (D6.vertex x w i_c)) (spinV σ (u₀_s s)) := by
        intro n' hn'; subst hn'
        have hs_er : ∑ s ∈ univ.erase J,
            SC.Words.yInc (n' + 1) (spinV σ (D6.vertex x w i_c)) (spinV σ (u₀_s s)) =
            ∑ j : Fin n', SC.Words.yInc (n' + 1) (spinV σ (D6.vertex x w i_c))
              (spinV σ (u₀_s (J.succAbove j))) := by
          rw [Finset.sum_erase_eq_sub (Finset.mem_univ J), Fin.sum_univ_succAbove _ J]; ring
        rw [hs_er]
        refine Finset.sum_congr rfl fun j _ => ?_
        unfold D3.Spins.side
        rw [ha_i]
        congr 1
        have h1 : (1 : D3.Beta (n' + 1) x.t) ⟨i_c, hic_t⟩ j = j := rfl
        simp only [D3.physical, hic_t, ↓reduceDIte, h1, ite_self, D2.sideSlot]
        rw [hslotAt_s (J.succAbove j)]; rfl
      exact hcast_sum hn
    have hopt_def : optList x w r js (.inr k) =
        ((List.finRange d).flatMap fun s => atSlotL x w i_c i_c none s) ++
          [D4.annotate i_c none (D4.vacant i_c J .stop)] := by
      unfold optList stoppedL; simp only [← hv_def, hpiv_eq, dif_pos hic_t]; rfl
    constructor
    · -- `scalC (.inr k)`
      rw [scalC_list, hopt_def, List.filter_append, List.map_append, List.sum_append]
      have hstop_f : ([D4.annotate i_c (none : Option (TieName d)) (D4.vacant i_c J .stop)].filter
          fun q => !isMatRow q) =
          [D4.annotate i_c (none : Option (TieName d)) (D4.vacant i_c J .stop)] := by
        simp [isMatRow, D4.annotate, D4.vacant]
      rw [hstop_f, List.map_singleton, List.sum_singleton, hval_stop,
        List.filter_flatMap, P7K.S6.F6.sum_map_flatMap, sum_map_finRange]
      have hslot_term : ∀ s : Fin d,
          (((atSlotL x w i_c i_c none s).filter fun q => !isMatRow q).map
            (optVal L₀ p x w (P7.slot0 hd) σ r u φ (.inr k))).sum =
          mult_s s * (((SC.Words.yInc d (spinV σ (D6.vertex x w i_c)) (spinV σ (u₀_s s)) : ℝ) : ℂ) -
            (∑ B ∈ (D8.roots L₀ x (reqDet L₀ x w (recOf x (P7.slot0 hd) r (.inr k)) (q_ref s) (idx_s s))).powerset,
              (D8.stoppedProb L₀ x (reqDet L₀ x w (recOf x (P7.slot0 hd) r (.inr k)) (q_ref s) (idx_s s)) (D0 x w r) B : ℂ) *
                SCCube.statusAvg (fun q => (K₀).hProm (u q))
                  (S6.stopF L₀ p x w σ (idx_s s) i_c s (capDet L₀ x w (idx_s s))
                    (sdefDet L₀ x w (recOf x (P7.slot0 hd) r (.inr k)) (q_ref s) (idx_s s) B) (g_s s))) +
            ∑ q : D8.Dart x, Hid2.phaseVal (φ q) * SCCube.Bmat (fun _ : Unit => F_s s) () q q u) := by
        intro s
        rw [slot_scalar, hval_fore s,
          List.map_congr_left fun lab hlab => hval_out s lab (List.mem_filter.mp hlab).1,
          List.sum_map_mul_left, ← mul_add, ((hslot_s s).2.2 u hu φ).1]
      rw [Finset.sum_congr rfl fun s _ => hslot_term s]
      -- Cancel the `stopF` sum at `s = J` (and `0` for `s ≠ J`)
      have hstop_sum : (∑ s : Fin d, mult_s s *
          ∑ B ∈ (D8.roots L₀ x (reqDet L₀ x w (recOf x (P7.slot0 hd) r (.inr k)) (q_ref s) (idx_s s))).powerset,
            (D8.stoppedProb L₀ x (reqDet L₀ x w (recOf x (P7.slot0 hd) r (.inr k)) (q_ref s) (idx_s s)) (D0 x w r) B : ℂ) *
              SCCube.statusAvg (fun q => (K₀).hProm (u q))
                (S6.stopF L₀ p x w σ (idx_s s) i_c s (capDet L₀ x w (idx_s s))
                  (sdefDet L₀ x w (recOf x (P7.slot0 hd) r (.inr k)) (q_ref s) (idx_s s) B) (g_s s))) =
          mult_s J * ∑ B ∈ (D8.roots L₀ x (reqDet L₀ x w (recOf x (P7.slot0 hd) r (.inr k)) (q_ref J) (idx_s J))).powerset,
            (D8.stoppedProb L₀ x (reqDet L₀ x w (recOf x (P7.slot0 hd) r (.inr k)) (q_ref J) (idx_s J)) (D0 x w r) B : ℂ) *
              SCCube.statusAvg (fun q => (K₀).hProm (u q))
                (S6.stopF L₀ p x w σ (idx_s J) i_c J (capDet L₀ x w (idx_s J))
                  (sdefDet L₀ x w (recOf x (P7.slot0 hd) r (.inr k)) (q_ref J) (idx_s J) B) (some g_v)) := by
        rw [Finset.sum_eq_single J]
        · simp [g_s]
        · intro s _ hs
          have hgs : g_s s = none := if_neg hs
          simp [hgs, S6.stopF, SCCube.statusAvg]
        · intro h; exact absurd (Finset.mem_univ J) h
      simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, hstop_sum]
      rw [hY_eq]
      have hB_swap : (∑ s : Fin d, mult_s s * ∑ q : D8.Dart x, Hid2.phaseVal (φ q) *
            SCCube.Bmat (fun _ : Unit => F_s s) () q q u) =
          ∑ q : D8.Dart x, Hid2.phaseVal (φ q) * SCCube.Bmat (fun _ : Unit => F_tot) () q q u := by
        simp_rw [hB_tot, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun q _ => by ring
      rw [hB_swap]; ring
    · -- `matC (.inr k)`
      intro q e
      rw [matC_list, hopt_def, List.filter_append, List.map_append, List.sum_append]
      have hstop_f : ([D4.annotate i_c (none : Option (TieName d)) (D4.vacant i_c J .stop)].filter
          (matLabel x q e)) = [] := by simp [matLabel, D4.annotate, D4.vacant]
      rw [hstop_f, List.map_nil, List.sum_nil, add_zero, List.filter_flatMap,
        P7K.S6.F6.sum_map_flatMap, sum_map_finRange]
      have hslot_m : ∀ s : Fin d,
          (((atSlotL x w i_c i_c none s).filter (matLabel x q e)).map
            (optVal L₀ p x w (P7.slot0 hd) σ r u φ (.inr k))).sum =
          mult_s s * (if q = e then 0 else
            2 * Hid2.phaseVal (φ q) * SCCube.Bmat (fun _ : Unit => F_s s) () q e u) := by
        intro s
        rw [slot_matrix, List.map_congr_left fun lab hlab => hval_out s lab (List.mem_filter.mp hlab).1,
          List.sum_map_mul_left, ((hslot_s s).2.2 u hu φ).2 q e]
      rw [Finset.sum_congr rfl fun s _ => hslot_m s]
      by_cases hqe : q = e
      · simp [hqe]
      · rw [if_neg hqe, hB_tot, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => by rw [if_neg hqe]; ring

end CritFPTAS.CA1V2J.P7K.S6.G
end
