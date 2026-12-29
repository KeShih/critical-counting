import CritFPTAS.CA1V2_P7K_S4_c_StopRow

/-!
# CA-1 v2, P7K, Step 4 (piece 4c, physical half: stop rows are spin-local)

Every stop row of every part of a pre-placement (`stop_row`) has its depth values unchanged by
flipping an active uncovered site `y` (`stop_depthEq`): `y` avoids the backbone and stretch sets
of the stretch of the part (`stretch_vertex`, `stretch_strSet`: a stretch declaration admits every
demand, cover.md:32 "A preceding stretch is a different set even from the terminal word it leads
to"), and the stop link reads only these and inactive pins (`link_inv`).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S4c
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words
open ConcreteC (vEnc vDec)
open P7K.S4 (rowValue flipTo Uncov decls PreOf PairCtx)

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d m : ℕ}

section Index
variable (x : Instc d)

theorem atFin_some {n k : ℕ} {f : Fin n} (h : D6.atFin n k = some f) : f.val = k := by
  unfold D6.atFin at h
  split_ifs at h
  · cases h; rfl

/-- An unnamed row has a directional index at its own pivot and slot. -/
theorem index_inr {I : IRec2 d} {q : D4.Inc d} {i : D6.Index d x.t} (h : D6.index x I q = some i)
    (hnm : q.2.nm = none) :
    ∃ (a : Fin (x.t + 1)) (b : Fin d), i = .inr (a, b) ∧ a.val = q.1.pos ∧ q.1.slot = some b.val := by
  unfold D6.index at h
  cases hs : q.1.slot with
  | none => simp [hs] at h
  | some k =>
    simp only [hs, hnm, Option.bind_some, bind, pure] at h
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact ⟨a, b, rfl, atFin_some ha, by rw [atFin_some hb]⟩

end Index

section Depth
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)

theorem plan_bblk_two : 2 ≤ (plan hd Q ε h).block.bblk := by
  change 2 ≤ ConcreteCA1.L.bblkT d (D0.small hd ε)
  unfold ConcreteCA1.L.bblkT
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

theorem pairCtx_status {y : x.V} {z : D6.Sample L₀ p x} (hc : PairCtx L₀ p x y z) :
    0 < Hid2.statusLaw (D6.Grid L₀ p x).hProm (D6.hidden x L₀ p).toV2.stDart
      (Hid2.cube (D6.Grid L₀ p x) (D6.hidden x L₀ p).toV2 z)
      (Hid2.status (D6.Grid L₀ p x) (D6.hidden x L₀ p).toV2 z) :=
  lt_of_le_of_ne (SC.Phi.N2.statusLaw_nonneg (P6.grid hd Q ε h p x).2.1.2.2.2.2.2.2.2.1 _ _ _)
    (Ne.symm hc.2.2.1)

/-- **The stop rows of a pre-placement do not read an active uncovered site.** -/
theorem stop_depthEq (hx : OK (L₀).K ε p x) {w : Word d x.t} (hw : x.P.live w)
    {e : List (Part d x.t)} (he : PreOf hd Q ε h p x w e) {I : Part d x.t} {q : D4.Inc d}
    {y : x.V} (hU : Uncov L₀ x w e I q (D4.physical y))
    {J : Part d x.t} (hJ : J ∈ e) {q' : D4.Inc d} (hq' : q' ∈ D4.rows J.recd) (hc : q'.1.ch = .stop)
    {η : Ω L₀ p x} (hctx : PairCtx L₀ p x y η.1) {i : D6.Index d x.t}
    (hi : D6.index x J.recd q' = some i) :
    DepthEq L₀ p x w (insert y η.1.1) η J.recd q' i := by
  obtain ⟨r, hr, bs, hbs, hpre⟩ := he
  have hdec := S4.pre_mem L₀ p x w hpre
  have hR : 1 ≤ p.R := hx.1
  have hg := S3w.plan_gap_two hd Q ε h
  have hK : (D6.Grid L₀ p x).Ok := (P6.grid hd Q ε h p x).2.1
  have hb : 2 ≤ (D6.Grid L₀ p x).bblk := plan_bblk_two hd Q ε h
  obtain ⟨i₁, rest, next, hsp, hi₁, hnext, hnt, htm, hgap, hnm, hpos, hslot⟩ :=
    stop_row L₀ p x w hd hR hg hr hbs hdec hJ hq' hc
  obtain ⟨a, b, rfl, ha, hb'⟩ := index_inr x hi hnm
  have hbv : b = AH.N.RD8S.slotL (letterAt w ⟨q'.1.pos, hpos⟩) := by
    apply Fin.ext
    rw [hslot] at hb'
    exact (Option.some.inj hb').symm
  have hphys : D6.physical x w (.inr (a, b)) =
      some (q'.1.pos, AH.N.RD8S.slotL (letterAt w ⟨q'.1.pos, hpos⟩)) := by
    simp [D6.physical, ha, hbv]
  have hv : ∀ k, i₁ ≤ k → k ≤ next → y ≠ D6.vertex x w k := fun k hk1 hk2 =>
    stretch_vertex hU hJ hsp hk1 (hk2.trans hnt)
  have hstr : ∀ k, i₁ ≤ k → k < next →
      y ∉ SC.Cover.strSet x.P.GS ((D6.Grid L₀ p x).Dc - 1) (D6.vertex x w) k (k + 1) :=
    fun k hk1 hk2 => stretch_strSet hU hJ hsp hk1 (lt_of_lt_of_le hk2 hnt)
  have hstat := pairCtx_status hd Q ε h p x hctx
  have hlink : ∀ n (s : D8.Deform d), (∀ sp v, s = some (sp, v) →
      SCShort.StopRootsOK (D6.Grid L₀ p x).Lblk (D6.Grid L₀ p x).bblk
        (D8.T0D (D8.slot x w (.inr (a, b)) n)) sp) →
      D8.atDepth L₀ p x w (flipTo L₀ p x (insert y η.1.1) η) J.recd q'.1 (.inr (a, b)) n s =
        D8.atDepth L₀ p x w η J.recd q'.1 (.inr (a, b)) n s := by
    intro n s hs
    refine stop_atDepth_eq L₀ p x w _ η J.recd hc _ n s ?_
    rw [hgap]
    exact link_inv L₀ p x w hd hK hb hw hpos hphys hi₁ hnext (hnt.trans htm) hv hstr η hctx.1
      hctx.2.2.2.1 (ne_of_gt hstat) n s hs
  refine ⟨fun n => hlink n none (fun _ _ h => by cases h), fun B v => hlink _ _ ?_⟩
  intro sp v' hsv
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hsv)
  exact P7.altAgy.stopRootsOK_stopped L₀ x ⟨w, J.recd, q', .inr (a, b)⟩ B

end Depth

end CritFPTAS.CA1V2J.P7K.S4c
end
