import CritFPTAS.CA1V2_P16K3_ArrowReceiveMass

/-!
# Scalar incoming load on the optional archive

Only arrows realized by a common block are used for attachment. Each
such arrow is covered by one slot and the wiring menu of its receiver.
The full sum is charged to the time support and terminal size of that
receiver.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Arrow
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2
open P16K P16K.P3acx P16K2Skeptic.DartCX P7K P7K.S2w P21
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 4096

variable {d m t : ℕ}
section
variable {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}

def scalarEdge (G : Finset (Finset (CanonPart d t))) (u v : CanonPart d t) : Prop :=
  ∃ T ∈ G, u ∈ T ∧ v ∈ T ∧ Parent u v ∧ Scalar u

theorem scalarEdge_of_parent (G : Finset (Finset (CanonPart d t))) :
    ∀ T ∈ G, ∀ u ∈ T, ∀ v ∈ T, Parent u v → Scalar u → scalarEdge G u v :=
  fun T hT _ hu _ hv hp hs => ⟨T,hT,hu,hv,hp,hs⟩

theorem scalarEdge_cover (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (G : Finset (Finset (CanonPart d x.t)))
    (hG : ∀ T ∈ G, ∃ c, Context L p x w c ∧ isOpt L p x c ∧
      Cluster.Closed adj (records L p c) T ∧ Cluster.Linked adj T ∧
      ∀ I ∈ c, EmptySource L p x I)
    (v : CanonPart d x.t) (q : D4.Inc d) (hq : Terminal v.core.recd q) :
    (G.biUnion id).filter (fun u => scalarEdge G u v) ⊆
      (demandMenu L x w).biUnion (fun r =>
        (wireMenu L x w (node v).1 v.core.recd.base.strPiv.head? (unw q) r).biUnion
          (fun b => (G.biUnion id).filter (fun u => Terminal u.core.recd b))) := by
  intro u hu
  obtain ⟨hu',T,hT,hu,hv,hp,hs⟩ := mem_filter.mp hu
  obtain ⟨c,hc,ho,hb,_,hsrc⟩ := hG T hT
  obtain ⟨b,hq',hdm⟩ : ∃ b, Terminal u.core.recd b ∧ D4.demand (unw b).1 = true := by
    rcases hs with ⟨b,ht,h⟩ | ⟨b,ht,h⟩
    · refine ⟨b,ht,?_⟩
      change D4.demand b.1 = true
      simp [D4.demand,h]
    · refine ⟨b,ht,?_⟩
      change D4.demand b.1 = true
      simp [D4.demand,h]
  obtain ⟨l,hl,_,_,he⟩ := hc.label hd hr hg ho hsrc (hb.1 hu)
  refine mem_biUnion.mpr ⟨unw b,(mem_demandMenu L x w).mpr ⟨⟨l.1,l.2.1,?_⟩,hdm⟩,
    mem_biUnion.mpr ⟨b,hc.wire_menu ho (hb.1 hu) (hb.1 hv) hp hq' hq,
      mem_filter.mpr ⟨hu',hq'⟩⟩⟩
  rw [he b hq']
  exact (mem_labelMenu _).mp hl

theorem scalarEdge_load (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (G : Finset (Finset (CanonPart d x.t)))
    (hG : ∀ T ∈ G, ∃ c, Context L p x w c ∧ isOpt L p x c ∧
      Cluster.Closed adj (records L p c) T ∧ Cluster.Linked adj T ∧
      ∀ I ∈ c, EmptySource L p x I)
    (W : CanonPart d x.t → ℝ) (hW : ∀ u, 0 ≤ W u) (F : D4.Inc d → ℝ)
    (hF : ∀ q, 0 ≤ F q) (B K : ℝ) (hB : 0 ≤ B)
    (hcol : ∀ a, ReqScalar.incoming x (demandMenu L x w) id F a ≤ K)
    (hrow : ∀ b : D4.Inc d, b.1.ch = .phys ∨ b.1.ch = .aux →
      ∑ u ∈ (G.biUnion id).filter (fun u => Terminal u.core.recd b), W u ≤ B * F (unw b))
    (v : CanonPart d x.t) (q : D4.Inc d) (hq : Terminal v.core.recd q) :
    ∑ u ∈ (G.biUnion id).filter (fun u => scalarEdge G u v), W u ≤
      B * (K * ReqScalar.volume x
        (wireDecls L x w (node v).1 v.core.recd.base.strPiv.head? (unw q))) := by
  let U (b : D4.Inc d) := (G.biUnion id).filter (fun u => Terminal u.core.recd b)
  let E := wireMenu L x w (node v).1 v.core.recd.base.strPiv.head? (unw q)
  let J := wireDecls L x w (node v).1 v.core.recd.base.strPiv.head? (unw q)
  have hc := scalarEdge_cover hd hr hg G hG v q hq
  refine (sum_le_sum_of_subset_of_nonneg hc (fun u _ _ => hW u)).trans ?_
  refine (SCArms.N.geo_cnt_sum_biUnion_le _ (fun r => (E r).biUnion U) W hW).trans ?_
  have hr' := ReqScalar.rate_sum x (demandMenu L x w) id F
    (fun r _ => hF r) (fun r h => (mem_filter.mp h).2) hcol J
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hr' hB)
  rw [mul_sum]
  refine sum_le_sum fun r hr => ?_
  exact (SCArms.N.geo_cnt_sum_biUnion_le (E r) U W hW).trans
    (wire_row_bound L x w _ _ _ r hr hB hF (fun b => ∑ u ∈ U b, W u) hrow)

end

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t)
    (G : Finset (Finset (CanonPart d x.t)))
local notation "L₀" => (plan hd Q ε h)

theorem inflationAt_le
    (hG : ∀ T ∈ G, ∃ c, Context L₀ p x w c ∧ isOpt L₀ p x c ∧
      Cluster.Closed adj (records L₀ p c) T ∧ Cluster.Linked adj T ∧
      ∀ I ∈ c, EmptySource L₀ p x I) :
    ∀ u ∈ G.biUnion id, ∀ q, Terminal u.core.recd q →
    inflationAt hd Q ε h u ≤ D0.small hd ε / 128 *
      (((sites L₀ u).card : ℝ) + (P16K3.Terminal.size q.1 : ℝ) + 1) := by
  intro u hu q hq
  obtain ⟨T,hT,hu⟩ := mem_biUnion.mp hu
  obtain ⟨c,hc,ho,hb,_,hs⟩ := hG T hT
  exact (hc.inflationAt_eq hd Q ε h ho hs (hb.1 hu) hq).le

theorem incoming_load_bare
    (hG : ∀ T ∈ G, ∃ c, Context L₀ p x w c ∧ isOpt L₀ p x c ∧
      Cluster.Closed adj (records L₀ p c) T ∧ Cluster.Linked adj T ∧
      ∀ I ∈ c, EmptySource L₀ p x I)
    (hr : 1 ≤ p.R) (hw : (x.P.bareRun w).isSome)
    (W : CanonPart d x.t → ℝ) (hW : ∀ u, 0 ≤ W u) (F : D4.Inc d → ℝ)
    (hF : ∀ q, 0 ≤ F q) (B K : ℝ) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hslot : ∀ j : Fin x.t, ∀ s a r c (A : List x.V) y,
      j.val ∈ P2cx.pivots x w r c → A ∈ SCGeom.armsTo (P2cx.backbone x w) j.val r y →
      ∑ q ∈ (D4.atSlot L₀ x w j.val j.val none s).toFinset.filter (fun q =>
        D4.tagOf x q.1 = some a ∧ q.1.legs = [A.map ConcreteC.vEnc]), F q ≤ K * P2cx.allowance d r c)
    (hrow : ∀ b : D4.Inc d, b.1.ch = .phys ∨ b.1.ch = .aux →
      ∑ u ∈ (G.biUnion id).filter (fun u => Terminal u.core.recd b), W u ≤ B * F (unw b))
    (hsmall : 4 * (P25.Volume.cap d (D0.layout hd ε).Dc : ℝ) * (d * K) * B ≤
      D0.small hd ε / 128) :
    ∀ v, ∑ u ∈ (G.biUnion id).filter (fun u => scalarEdge G u v), W u ≤ inflationAt hd Q ε h v := by
  intro v
  by_cases hv : v ∈ G.biUnion id
  · obtain ⟨T,hT,hv⟩ := mem_biUnion.mp hv
    obtain ⟨c,hc,ho,hb,_,hs⟩ := hG T hT
    have hrec := hb.1 hv
    obtain ⟨q,hq⟩ : ∃ q, Terminal v.core.recd q := by
      obtain ⟨I,hI,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hrec)
      exact (hc.unique_terminal ho hI).exists
    have hg := two_le_plan_g hd Q ε h
    have hD : 1 ≤ (L₀).block.Dc := Nat.succ_le_succ (Nat.zero_le _)
    have hcol := demand_column_bare L₀ x w hd hw F hF K hK hslot
    have hvol := hc.wire_volume hd hr hg hD ho hs hrec hq
    rw [hc.inflationAt_eq hd Q ε h ho hs hrec hq]
    refine (scalarEdge_load hd hr hg G hG W hW F hF B (d*K) hB hcol hrow v q hq).trans ?_
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hvol (by positivity : 0 ≤ (d:ℝ) * K)) hB).trans ?_
    change 4 * (P25.Volume.cap d (L₀).block.Dc : ℝ) * (d * K) * B ≤ _ at hsmall
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hsmall
      (by positivity : 0 ≤ ((sites L₀ v).card : ℝ) + (P16K3.Terminal.size q.1 : ℝ) + 1))
    ring
  have he : (G.biUnion id).filter (fun u => scalarEdge G u v) = ∅ := by
    refine eq_empty_of_forall_notMem fun u hu => ?_
    obtain ⟨_,T,hT,_,hu,-⟩ := mem_filter.mp hu
    exact hv (mem_biUnion.mpr ⟨T,hT,hu⟩)
  rw [he,sum_empty]
  exact inflationAt_nonneg hd Q ε h v

theorem incoming_load
    (hG : ∀ T ∈ G, ∃ c, Context L₀ p x w c ∧ isOpt L₀ p x c ∧
      Cluster.Closed adj (records L₀ p c) T ∧ Cluster.Linked adj T ∧
      ∀ I ∈ c, EmptySource L₀ p x I)
    (hr : 1 ≤ p.R) (hw : x.P.live w)
    (W : CanonPart d x.t → ℝ) (hW : ∀ u, 0 ≤ W u) (F : D4.Inc d → ℝ)
    (hF : ∀ q, 0 ≤ F q) (B K : ℝ) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hslot : ∀ j : Fin x.t, ∀ s a r c (A : List x.V) y,
      j.val ∈ P2cx.pivots x w r c → A ∈ SCGeom.armsTo (P2cx.backbone x w) j.val r y →
      ∑ q ∈ (D4.atSlot L₀ x w j.val j.val none s).toFinset.filter (fun q =>
        D4.tagOf x q.1 = some a ∧ q.1.legs = [A.map ConcreteC.vEnc]), F q ≤ K * P2cx.allowance d r c)
    (hrow : ∀ b : D4.Inc d, b.1.ch = .phys ∨ b.1.ch = .aux →
      ∑ u ∈ (G.biUnion id).filter (fun u => Terminal u.core.recd b), W u ≤ B * F (unw b))
    (hsmall : 4 * (P25.Volume.cap d (D0.layout hd ε).Dc : ℝ) * (d * K) * B ≤
      D0.small hd ε / 128) :
    ∀ v, ∑ u ∈ (G.biUnion id).filter (fun u => scalarEdge G u v), W u ≤ inflationAt hd Q ε h v := by
  exact incoming_load_bare hd Q ε h p x w G hG hr ((SC.KID.bare_path_simple x.P w).1 hw) W hW F hF B K hB hK hslot hrow hsmall

end CritFPTAS.CA1V2J.P16.P16K3.Arrow
