import CritFPTAS.CA1V2_P16K3_ReqRoleColumns
import CritFPTAS.CA1V2_P16K3_ReqRoleBranch
import CritFPTAS.CA1V2_P16K3_ReqRoleMax

/-! # Columns of the clipped scalar rows

Use a single attaining placement per role. Its history sets the mode.
The contact itself may be seen in any component containing both roles.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRole
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 P16K P16K2Skeptic.DartCX
open altAgy altAgy.W2 ReqLand
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096
variable {d m t : ℕ} {P : ReqSeries.Rates} {ν : ℝ}

def Mode.columnFee (P : ReqSeries.Rates) (ν : ℝ) (M : Mode) : ℝ :=
  match M.code with
  | .inl (n,l,G,u,g,r) => ReqSeries.primaryPrice P ν (n+1) l G M.H u g r
  | .inr (H,u,g,r) => ReqSeries.secondaryPrice P ν H u g r

theorem Mode.columnFee_nn (hp : ReqSeries.Ready P) (hn : 0 ≤ ν) (M : Mode) :
    0 ≤ M.columnFee P ν := by
  have ht := hp.hθ
  have hD := hp.hD
  unfold Mode.columnFee
  split
  · unfold ReqSeries.primaryPrice
    positivity
  · unfold ReqSeries.secondaryPrice
    positivity

theorem Mode.columnFee_le (hp : ReqSeries.Ready P) (hn : 0 ≤ ν)
    {u : Atom d t} {q : D4.Inc d} (k l G : ℕ) (hf : q.1.ch ≠ .fore)
    (hH : u.span ≤ P.K*k+l) :
    let M := mode u q k l G
    Real.exp (P.σ * (ReqSeries.X P M.code : ℝ)) * M.columnFee P ν *
      Real.exp (-(64 * P.β) * M.m) ≤ ReqSeries.price P ν M.code := by
  let M := mode u q k l G
  change Real.exp _ * M.columnFee P ν * Real.exp _ ≤ _
  have he : -(64 * P.β) * M.m ≤ -(63 * P.β) * M.m := by
    exact mul_le_mul_of_nonneg_right (by linarith only [hp.hβ]) (Nat.cast_nonneg _)
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he)
    (mul_nonneg (Real.exp_pos _).le (Mode.columnFee_nn hp hn M))).trans ?_
  cases hu : u.hdr with
  | none =>
    have h : ¬u.hdr.isSome := by simp [hu]
    simp only [M,Mode.columnFee,Mode.m,mode,if_neg h,if_neg hf,
      ReqSeries.secondary,ReqSeries.X,Mode.indices,ReqSeries.price,le_refl]
  | some a =>
    have h : u.hdr.isSome := by simp [hu]
    have hH' := hH.trans (Nat.add_le_add_right
      (Nat.mul_le_mul_left P.K (show k ≤ k-1+1 by omega)) l)
    have hpr := ReqSeries.primary_le hp hn (k := k-1+1) (G := G) (m := MatJoint.length q.1)
      (g := (ReqRead.slotCode q).2.1) (r := (ReqRead.slotCode q).2.2) (by omega) hH'
    simp only [M,Mode.columnFee,Mode.m,mode,h,if_true,if_neg hf,
      ReqSeries.primary,ReqSeries.X,Mode.indices]
    simpa only [ReqSeries.primary,Nat.add_sub_cancel] using hpr

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t)
    (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
    (ξ : ℂ) (H : Fin (x.t+1) → ℝ)
    (hx : OK (plan hd Q ε h).K ε p x) (hw : x.P.live w)
local notation "L₀" => (plan hd Q ε h)
local notation "W₀" => (ReqRead.partW hd Q ε h p x w η a ξ H)
local notation "F₀" => (canonPart L₀ p)
local notation "A₀" => (Atom d x.t)
set_option quotPrecheck false in
local notation "D₀" => ((L₀).block.Dc)

include hx hw in
theorem incoming_of_fibres (hp : ReqSeries.Ready P) (hb : P.β = D0.beta hd ε) (hν : 0 ≤ ν)
    (C : ℝ) (hc : 0 ≤ C) (hcap : ν ≤ ReqSeries.cap P (columnC d D₀ C) P.σ)
    (F : Part d x.t → A₀ → ℝ)
    (hF : ∀ I u, 0 ≤ F I u)
    (hH : ∀ I : Part d x.t, (∃ c ∈ D8.placements L₀ p x w, I ∈ c) →
      I.recd.base.tkind ≠ .wall →
      I.recd.base.term.span ≤ P.K*I.recd.base.kDeg + I.recd.base.lCont)
    (hfibre : ∀ (T : Finset A₀) (f : A₀ → Part d x.t) (q : D4.Inc d) (M : Mode),
      q.1.ch ≠ .fore →
      (∀ u ∈ T, ∃ c ∈ D8.placements L₀ p x w, f u ∈ c ∧
        (f u).recd.base.tkind ≠ .wall ∧ u ∈ atoms (F₀ (f u))) →
      (∀ u ∈ T, u.mark = q.2.wd) → (∀ u ∈ T, u.row = some q) →
      (∀ u ∈ T, mode u q (f u).recd.base.kDeg (f u).recd.base.lCont (f u).recd.base.Gst = M) →
      (∑ u ∈ T, F (f u) u) ≤ C * M.columnFee P ν * ((d:ℝ)⁻¹)^MatJoint.length q.1)
    (G : Finset (Finset A₀)) (v : A₀ → ℝ)
    (hG : ∀ B ∈ G, ∃ γ, ReqSelf.goodSelf hd Q ε h p x w η γ ∧ B ⊆ encode γ)
    (hrep : ∀ u ∈ verts G, ∃ I, Eligible L₀ p x w W₀ I u ∧
      (u.row ≠ none → v u = F I u)) :
    incoming G v (fun z => P.σ * receiverSize z) := by
  intro z
  let S := (verts G).filter fun u => inbound G u z
  change ∑ u ∈ S, v u * Real.exp (P.σ * receiverSize u) ≤ P.σ * receiverSize z
  rcases S.eq_empty_or_nonempty with hnil|⟨u₀,hu₀⟩
  · rw [hnil,sum_empty]
    exact mul_nonneg hp.hσ.le (Nat.cast_nonneg _)
  have mem (u) (hu : u ∈ S) : u ∈ verts G ∧ inbound G u z := mem_filter.mp hu
  have qr (u) (hu : u ∈ S) := (mem u hu).2.1
  have fr (u) (hu : u ∈ S) := hrep u (mem u hu).1
  have : Nonempty (D4.Inc d) := ⟨(qr u₀ hu₀).choose⟩
  have : Nonempty (Part d x.t) := ⟨(fr u₀ hu₀).choose⟩
  choose! q hq hdemand using (fun u hu => qr u hu)
  choose! f hel heq using (fun u hu => fr u hu)
  let b (u : A₀) := mode u (q u) (f u).recd.base.kDeg (f u).recd.base.lCont (f u).recd.base.Gst
  have hg := P1.g_two hd Q ε h
  have hbare := x.P.sdl_bareLive_of_live w hw
  have hnf (u) (hu : u ∈ S) : (q u).1.ch ≠ .fore := by
    intro h'
    have h'' := hdemand u hu
    simp [D4.demand,h'] at h''
  have hpaid (u) (hu : u ∈ S) : v u = F (f u) u :=
    heq u hu (by simp [hq u hu])
  have ha (u) (hu : u ∈ S) :
      ∃ c ∈ D8.placements L₀ p x w, f u ∈ c ∧ (f u).recd.base.tkind ≠ .wall ∧
        u ∈ atoms (F₀ (f u)) := by
    obtain ⟨⟨c,hc,hi⟩,_,ha⟩ := hel u hu
    refine ⟨c,hc,hi,?_,ha⟩
    intro hk
    have hr := (row_empty (ReqWall.block_of_placed hc hi).1 hi ha).mpr hk
    rw [hq u hu] at hr
    contradiction
  have hs (u) (hu : u ∈ S) :
      u.span ≤ P.K*(f u).recd.base.kDeg + (f u).recd.base.lCont := by
    obtain ⟨c,hc,hi,hn,ha⟩ := ha u hu
    have he : u.span = (f u).recd.base.term.span := by
      rcases mem_atoms.mp ha with he|⟨r,_,he⟩
      · exact congrArg Atom.span he
      · exact congrArg Atom.span he.symm
    exact he.trans_le (hH _ ⟨c,hc,hi⟩ hn)
  have hlive (u) (hu : u ∈ S) : Supported x w (q u) ∧ (b u).Shape L₀ x w (q u) := by
    obtain ⟨⟨c,hc,hi⟩,hp,ha⟩ := hel u hu
    have hs := role_supported hd Q ε h p x w η ξ a H hx.1 hbare hc hi hp ha (hq u hu)
    exact ⟨hs,mode_shape_clip _ _ _ hx.1 hg hc hi ha (hq u hu) hs⟩
  have size (u) (hu : u ∈ S) :
      (b u).Valid P ∧ receiverSize u ≤ ReqSeries.X P (b u).code := by
    obtain ⟨c,hc,hi,_,ha⟩ := ha u hu
    refine ⟨mode_valid _ _ _ _ hx.1 hg hc hi ha (hq u hu) (hlive u hu).1 (fun _ => hs u hu),
      (hlive u hu).2.receiverSize_le P (hq u hu) ?_⟩
    have hk := Nat.mul_le_mul_left P.K (show (f u).recd.base.kDeg ≤
      (f u).recd.base.kDeg-1+1 by omega)
    have hsp := hs u hu
    by_cases hh : u.hdr.isSome
    · have hw' : stretchWidth u = (f u).recd.base.Gst := by
        have he : u = primary (F₀ (f u)) := by
          rcases mem_atoms.mp ha with he|⟨r,_,he⟩
          · exact he
          · rw [← he] at hh; contradiction
        exact (congrArg stretchWidth he).trans
          (primary_width (ReqWall.block_of_placed hc hi).1 hi)
      simp only [b,Mode.pad,mode_primary (x := x) (f u).recd.base.kDeg (f u).recd.base.lCont (f u).recd.base.Gst hh (hnf u hu),ReqSeries.primary,
        ReqSeries.pad,hw']
      omega
    · have hh' : u.hdr = none := by simpa using hh
      simp only [b,Mode.pad,mode_secondary (x := x) (f u).recd.base.kDeg (f u).recd.base.lCont (f u).recd.base.Gst hh' (hnf u hu),ReqSeries.secondary,
        stretchWidth,hh',Nat.add_zero,le_refl]
  refine Mode.tree_budget hd Q ε h x w η hx hw hp hν C hc hcap S q b v z
    (fun u hu => (hF _ _).trans_eq (hpaid u hu).symm)
    (fun u hu => ⟨(hlive u hu).1,(hlive u hu).2,hdemand u hu⟩) ?_ size
    (Mode.columnFee P ν) (Mode.columnFee_nn hp hν) ?_ ?_
  · intro u hu
    obtain ⟨_,he,B,hB,hu',hz⟩ := (mem u hu).2
    obtain ⟨γ,hγ,hsub⟩ := hG B hB
    exact ⟨hq u hu,he,γ,hγ,hsub hu',hsub hz⟩
  · intro M hM
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hM
    rw [← hb]
    exact Mode.columnFee_le hp hν _ _ _ (hnf u hu) (hs u hu)
  · intro T hT M r ht
    rcases T.eq_empty_or_nonempty with hnil|⟨u,hu⟩
    · rw [hnil,sum_empty]
      exact mul_nonneg (mul_nonneg hc (Mode.columnFee_nn hp hν M)) (nominal_nn ..)
    have hr (y) (hy : y ∈ T) : y.row = some r :=
      (hq y (hT hy)).trans (congrArg some (ht y hy).1)
    have hm (y) (hy : y ∈ T) : y.mark = r.2.wd := by
      obtain ⟨c,hc,hi,_,ha⟩ := ha y (hT hy)
      exact (core_role_slot hc hi ha (hr y hy)).1.symm
    have hmo (y) (hy : y ∈ T) :
        mode y r (f y).recd.base.kDeg (f y).recd.base.lCont (f y).recd.base.Gst = M := by
      rw [← (ht y hy).1]
      exact (ht y hy).2
    have hnf' : r.1.ch ≠ .fore := by rw [← (ht u hu).1]; exact hnf u (hT hu)
    have hm' : MatJoint.length r.1 = M.m := by
      rw [← (ht u hu).1,← (ht u hu).2]
      exact (hlive u (hT hu)).2.length
    rw [nominal,← hm']
    refine le_trans (le_of_eq ?_) (hfibre T f r M hnf' (fun y hy => ha y (hT hy)) hm hr hmo)
    exact sum_congr rfl fun y hy => hpaid y (hT hy)

end CritFPTAS.CA1V2J.P16.P16K3.ReqRole
end
