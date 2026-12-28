import CritFPTAS.CA1V2_P16K3_ReqRoleArc
import CritFPTAS.CA1V2_P16K3_TimeColumns

/-! # One incoming scalar column at a fixed required port

A physical tag fixes its vertex, a phase fixes a vertex within one step,
and a translated socket fixes the displaced backbone vertex. We keep the
receiving port fixed when counting the sending rows. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRole.Mode.Menu

open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 P16K P16K2Skeptic.DartCX
open ReqLand D0.Time SC.Hrel SCGeom ConcreteCA1.L GeomG37
open private TimeGeo.Arms.ball from CritFPTAS.CA1V2_P16K3_TimeColumns
open private DemandSum.tags DemandSum.atSlot_shape from CritFPTAS.CA1V2_P16K3_DemandSlot
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 660000
set_option maxRecDepth 4096

variable {d : ℕ} {x : Instc d} {w : Word d x.t} {L : Plan d} {M : Mode}
    {Λ : Type} [Fintype Λ] {p : Λ → Fin x.t} {q : Λ → D4.Inc d} {μ : Λ → ℝ}
set_option quotPrecheck false in
local notation "D₀" => (L.block.Dc+1 : ℕ)
local notation "C₀" => (g4 d D₀ (extPrice d))

private theorem scalar_decay (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε) (m : ℕ) :
    dneg (Real.log d) (gammaT * m) ≤ Real.exp (-(64 * D0.beta hd ε) * m) := by
  have hs : 0 < D0.slope hd ε :=
    Nat.ceil_pos.mpr (one_div_pos.mpr (paramOK_T hd (D0.early_pos hd h)).1)
  have hs' : (1:ℝ) ≤ D0.slope hd ε := by exact_mod_cast hs
  have hk : D0.gain hd ε ≤ gammaT * Real.log d := by
    unfold D0.gain kappaGeo
    apply mul_le_mul_of_nonneg_right _ (log_pos_of_two_le hd).le
    apply (div_le_iff₀ (by positivity)).mpr
    exact (mul_le_of_le_one_right gammaT_pos.le
      (by norm_num [c1G7,gammaT,CmT])).trans
        (le_mul_of_one_le_right gammaT_pos.le (by linarith only [hs']))
  have hb : D0.beta hd ε ≤ D0.gain hd ε / 64 := min_le_right _ _
  have he : 64 * D0.beta hd ε ≤ gammaT * Real.log d := by linarith only [hb,hk]
  unfold dneg
  rw [Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) m)]

private theorem socket_center (x : Instc d) (w : Word d x.t) (D : ℕ)
    (y : D4.Inc d) (z : Socket) :
    ∃ v : x.V, ∀ u : D4.Inc d, z.touch x w D u y →
      ∃ t, (sendPath x u).getLast? = some t ∧ x.P.GS.edist t v ≤ (D : ℕ∞) := by
  have hdir (z : Socket) (u : D4.Inc d)
      (h : RelUn (P2cx.backbone x w) D u.1.pos (sendPath x u) y.1.pos (z.recv x w y)) :
      ∃ t, (sendPath x u).getLast? = some t ∧
        x.P.GS.edist t ((z.recv x w y).getLastD x.P.root) ≤ (D : ℕ∞) := by
    obtain ⟨_,_,t,v,ht,hv,hg⟩ := edist_last_of_relUn (P2cx.backbone x w) h
    rw [List.getLastD_eq_getLast?,hv]
    exact ⟨t,ht,hg⟩
  cases z with
  | main n => exact ⟨_,fun u h => hdir (.main n) u h⟩
  | test n => exact ⟨_,fun u h => hdir (.test n) u h⟩
  | shift e =>
    refine ⟨(P2cx.backbone x w).v ((y.1.pos:ℤ) + e).toNat,?_⟩
    intro u hu
    obtain ⟨k,_,he,hk⟩ := hu
    rw [he,Int.toNat_natCast]
    exact (edist_last_of_g3Sh (P2cx.backbone x w) hk).2.2

private theorem key_center {u : D4.Inc d} {a : Key x.V} {j wd : ℕ}
    {nm : Option (TieName d)} {s : Fin d}
    (hs : core u ∈ D4.atSlot L x w wd j nm s)
    (ht : D4.tagOf x u.1 = some a) :
    ∃ t, (sendPath x u).getLast? = some t ∧ x.P.GS.edist t a.1 ≤ 1 := by
  have hd : D4.demand u.1 := by
    cases e : u.1.ch <;> simp [D4.demand,D4.tagOf,e] at ht ⊢
  have hm : u.1.ch ≠ .mat := by
    intro e
    simp [D4.demand,e] at hd
  obtain ⟨A,hA,b,hb,hk,hleg⟩ := DemandSum.atSlot_shape L x w hs hd
  change D4.tagOf x u.1 = some b at hk
  obtain rfl := Option.some.inj (ht.symm.trans hk)
  change u.1.legs = [A.map ConcreteC.vEnc] at hleg
  have hu : sendPath x u = A := by
    rw [sendPath,if_neg hm]
    change MatJoint.decode x (D4.mainLeg u.1) = A
    have he : D4.mainLeg u.1 = A.map ConcreteC.vEnc := by rw [D4.mainLeg,hleg]; rfl
    simp [he,MatJoint.decode,List.map_map,Function.comp_def,ConcreteC.vDec_vEnc]
  rw [hu]
  obtain ⟨v,_,r,hvr⟩ := P7K.S1.Geo.arms_shape x w hA
  have hne : A ≠ [] := by rw [hvr]; simp
  obtain ⟨t,hend⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hne)
  refine ⟨t,hend,?_⟩
  unfold DemandSum.tags at hb
  simp only [hend,Option.getD_some,mem_insert,mem_image] at hb
  rcases hb with rfl | ⟨e,he,rfl⟩
  · simp [D4.physical]
  · have he' : e ∈ SC.Cover.incTags x.P.GS e.1 :=
      mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2.1,Or.inl rfl⟩
    exact P7K.S1.G9.incTags_edist he he'

variable (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε) (hw : (x.P.bareRun w).isSome)
include h hw

/-- Scalar senders from one mode whose endpoints lie in a prescribed ball. -/
theorem scalar_ball (hmenu : M.Menu L x w p q μ) (hn : M.ch ≠ .fore) (hm : M.ch ≠ .mat)
    (v : x.V) (S : Finset Λ)
    (hs : ∀ i ∈ S, 0 < μ i → ∃ t, (sendPath x (q i)).getLast? = some t ∧
      x.P.GS.edist t v ≤ (D₀ : ℕ∞)) :
    ∑ i ∈ S, μ i ≤ C₀ * Real.exp (-(64 * D0.beta hd ε) * M.m) := by
  have hc : 0 ≤ C₀ := (show (0:ℝ) ≤ 2 by norm_num).trans (g4_ge _ _ _)
  by_cases ha : ∃ i, 0 < μ i
  · obtain ⟨i,hi⟩ := ha
    obtain ⟨hu,hshape,_⟩ := hmenu.live i hi
    have hl : M.sendLen = M.m := by rw [hshape.single_length hu hm,Mode.sendLen,if_neg hm]
    let f (i : Λ) : ℝ := if i ∈ S ∧ 0 < μ i then 1 else 0
    have hcol : ∑ i, μ i * f i ≤ C₀ * dneg (Real.log d) (gammaT * M.sendLen) := by
      refine TimeGeo.Arms.ball hd hw (sends hd hw hmenu hn) v f ?_
      intro j hj
      have hp : j ∈ S ∧ 0 < μ j := by
        by_contra hh
        exact hj (if_neg hh)
      exact ⟨(if_pos hp).le,hs j hp.1 hp.2⟩
    rw [hl] at hcol
    refine le_trans ?_ (hcol.trans (mul_le_mul_of_nonneg_left (scalar_decay hd ε h _) hc))
    rw [show S = univ.filter (fun i => i ∈ S) by ext; simp,sum_filter]
    refine sum_le_sum fun j _ => ?_
    by_cases hj : j ∈ S
    · by_cases ht : 0 < μ j
      · simp [f,hj,ht]
      · simp [f,hj,le_antisymm (le_of_not_gt ht) (hmenu.nn j)]
    · simp [f,hj]
  · exact (sum_nonpos fun i _ => le_of_not_gt fun hi => ha ⟨i,hi⟩).trans
      (mul_nonneg hc (Real.exp_pos _).le)

/-- One specified receiving socket, including either sign of a shift. -/
theorem scalar_socket (hmenu : M.Menu L x w p q μ) (hn : M.ch ≠ .fore) (hm : M.ch ≠ .mat)
    (y : D4.Inc d) (z : Socket) (S : Finset Λ)
    (hs : ∀ i ∈ S, 0 < μ i → z.touch x w D₀ (q i) y) :
    ∑ i ∈ S, μ i ≤ C₀ * Real.exp (-(64 * D0.beta hd ε) * M.m) := by
  obtain ⟨v,hv⟩ := socket_center x w D₀ y z
  exact scalar_ball hd ε h hw hmenu hn hm v S fun i hi hp => hv _ (hs i hi hp)

/-- One specified wall tag. This also covers phase keys at any other port. -/
theorem scalar_key (hmenu : M.Menu L x w p q μ) (hn : M.ch ≠ .fore) (hm : M.ch ≠ .mat)
    (a : Key x.V) (S : Finset Λ)
    (hs : ∀ i ∈ S, 0 < μ i → D4.tagOf x (q i).1 = some a) :
    ∑ i ∈ S, μ i ≤ C₀ * Real.exp (-(64 * D0.beta hd ε) * M.m) := by
  refine scalar_ball hd ε h hw hmenu hn hm a.1 S fun i hi hp => ?_
  obtain ⟨s,hslot⟩ := (hmenu.slots i hp).2
  obtain ⟨t,ht,hg⟩ := key_center hslot (hs i hi hp)
  exact ⟨t,ht,hg.trans (by simp)⟩

end CritFPTAS.CA1V2J.P16.P16K3.ReqRole.Mode.Menu
end
