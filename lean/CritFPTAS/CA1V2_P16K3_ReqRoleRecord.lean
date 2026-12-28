import CritFPTAS.CA1V2_P16K3_ReqRoleSample
import CritFPTAS.CA1V2_P16K3_ReqRoleDimensions

/-! Record a genuine path of non-wall roles. The selected representative
determines the local mode. The actual edges, which may come from a different
placement, determine the receiving ports and the two output types. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRole.Fibre
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2
open P16K2Skeptic.DartCX Function ReqLand Mode
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

variable {d m k : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)
    (hx : OK (plan hd Q ε h).K ε p x) (hw : x.P.live w)
    (A : Finset (CanonComp d x.t))
    (hA : ∀ γ ∈ A, ReqSelf.goodSelf hd Q ε h p x w η γ ∧
      ∃ (a : D7.Cover (plan hd Q ε h) p x) (v : ℂ) (H : Fin (x.t+1) → ℝ)
        (E : P7.Entry d → CanonPart d x.t → ℝ),
        compWeight (ReqRead.partW hd Q ε h p x w η a v H) E γ ≠ 0)
    {need : Prop} {r : Fin (k+1)} {u : Fin (k+1) → Atom d x.t}
local notation "L₀" => (plan hd Q ε h)
include hx hw hA

/-- The size premise is exactly the conclusion of `Fibre.dimensions` on
the selected representatives. No extra choices of incoming edges are made. -/
theorem record_spine (P : ReqSeries.Rates) (f : Atom d x.t → Part d x.t)
    (marks : Fin (k+1) → Option (Fin (x.t+1)))
    (hsp : spine ((Cluster.blocks adj (A.image encode)).filter fun B => ¬ wall B) need k r u)
    (hf : ∀ i, ∃ c ∈ D8.placements L₀ p x w, f (u i) ∈ c ∧
      (f (u i)).recd.base.tkind ≠ .wall ∧ u i ∈ atoms (canonPart L₀ p (f (u i))))
    (hdims : ∀ i, (u i).span ≤ P.K * (f (u i)).recd.base.kDeg + (f (u i)).recd.base.lCont ∧
      ((f (u i)).recd.base.pad (L₀).block.toV1).card ≤ ReqSeries.pad P
        (f (u i)).recd.base.kDeg (f (u i)).recd.base.lCont (f (u i)).recd.base.Gst)
    (hmarks : ∀ i t, marks i = some t → t ∈ ReqRole.g L₀ (u i)) :
    ∃ C : Fin (k+1) → Coupon, (∀ i, (C i).Valid P) ∧ Recorded L₀ x w f C r u ∧
      (∀ i, marks i = none → (C i).anchor = none) ∧
      ∀ i t, marks i = some t → ∀ q, (u i).row = some q → ∀ j : Fin x.t,
        j.val = q.1.pos → ∃ e, (C i).anchor = some e ∧ shiftMap x.t e j = t.val := by
  obtain ⟨γ,hγ,q,hq,_,hstem,htail⟩ := spine_shape hd Q ε h p x w η hx hw A
    (fun z hz => (hA z hz).1) hsp
  obtain ⟨hg,a,v,H,E,hp⟩ := hA γ hγ
  have hs (i) : Supported x w (q i) :=
    encoded_supported hd Q ε h p x w η hx hw hg hp (hq i).1 (hq i).2
  have he (i) (hi : (q i).1.ch ≠ .fore) : sends (u i) (u (ArrowForest.step r i)) := by
    rcases lt_or_ge i r with hl|hr
    · exact (hstem i hl).2
    rcases htail with ⟨hLast,hfore⟩|hdemand|⟨_,hmat⟩
    · have hir : i = r := Fin.ext (by omega)
      exact (hi (hir.symm ▸ hfore)).elim
    · exact (hdemand i hr).2
    · exact (hmat i hr).2
  let ms (i) := recordedMode f (u i) (q i)
  have hdata (i) : (ms i).Valid P ∧ (ms i).Shape L₀ x w (core (q i)) ∧
      MatJoint.length (q i).1 ≤ ReqSeries.X P (ms i).code ∧
      (u i).span + stretchWidth (u i) + 1 ≤ ReqSeries.X P (ms i).code ∧
      anchorRadius L₀ (u i) (q i) ≤ ReqSeries.X P (ms i).code := by
    obtain ⟨c,hc,hi,_,ha⟩ := hf i
    have hg₂ := P16K.P1.g_two hd Q ε h
    let b := (f (u i)).recd.base
    exact ⟨mode_valid P b.kDeg b.lCont b.Gst hx.1 hg₂ hc hi ha (hq i).2 (hs i)
      (fun _ => (hdims i).1),
      mode_shape b.kDeg b.lCont b.Gst hx.1 hg₂ hc hi ha (hq i).2 (hs i),
      mode_width P b.kDeg b.lCont b.Gst hx.1 hg₂ hc hi ha (hq i).2 (hs i)
        (fun _ => (hdims i).1) (fun _ => rfl) (fun _ => (hdims i).2)⟩
  obtain ⟨C,hC,hM,hN,hT,_,hR⟩ :=
    Coupon.assign_real hd Q ε h p x w η hx hw hg r ms q u (fun i => declBit (q i)) marks
      (fun i => (hdata i).1) (fun i => (hdata i).2.1) hq (fun i => (hs i).pos)
      (fun i => (hdata i).2.2) hmarks he
  refine ⟨C,hC,⟨q,fun i => ⟨(hq i).2,(hM i).symm⟩,hR⟩,hN,?_⟩
  intro i t hit y hy j hj
  rw [Option.some.inj (hy.symm.trans (hq i).2)] at hj
  rw [show j = ⟨(q i).1.pos,(hs i).pos⟩ from Fin.ext hj]
  exact hT i t hit

/-- Displacement at the initial pivot of the path, used for the marked sum.
Every label of a fixed coupon tuple uses the same displacement. -/
def Anchored (L : Plan d) (x : Instc d) (w : Word d x.t)
    (f : Atom d x.t → Part d x.t) (C : Fin (k+1) → Coupon) (r : Fin (k+1))
    (u : Fin (k+1) → Atom d x.t) (t : Fin (x.t+1)) : Prop :=
  Recorded L x w f C r u ∧
    ∀ q, (u 0).row = some q → ∀ j : Fin x.t, j.val = q.1.pos →
      shiftMap x.t ((C 0).anchor.getD 0) j = t.val

theorem record_marked (P : ReqSeries.Rates) (f : Atom d x.t → Part d x.t)
    (hsp : spine ((Cluster.blocks adj (A.image encode)).filter fun B => ¬ wall B) need k r u)
    (hf : ∀ i, ∃ c ∈ D8.placements L₀ p x w, f (u i) ∈ c ∧
      (f (u i)).recd.base.tkind ≠ .wall ∧ u i ∈ atoms (canonPart L₀ p (f (u i))))
    (hdims : ∀ i, (u i).span ≤ P.K * (f (u i)).recd.base.kDeg + (f (u i)).recd.base.lCont ∧
      ((f (u i)).recd.base.pad (L₀).block.toV1).card ≤ ReqSeries.pad P
        (f (u i)).recd.base.kDeg (f (u i)).recd.base.lCont (f (u i)).recd.base.Gst)
    {t : Fin (x.t+1)} (ht : t ∈ ReqRole.g L₀ (u 0)) :
    ∃ C : Fin (k+1) → Coupon, (∀ i, (C i).Valid P) ∧ Anchored L₀ x w f C r u t := by
  let marks (i : Fin (k+1)) := if i = 0 then some t else none
  have hm : ∀ i b, marks i = some b → b ∈ ReqRole.g L₀ (u i) := by
    intro i b hb
    by_cases hi : i = 0
    · subst i
      simp [marks] at hb
      rwa [← hb]
    · simp [marks,hi] at hb
  obtain ⟨C,hC,hR,_,hshift⟩ :=
    record_spine hd Q ε h p x w η hx hw A hA P f marks hsp hf hdims hm
  refine ⟨C,hC,hR,?_⟩
  intro q hq j hj
  obtain ⟨e,he,hs⟩ := hshift 0 t (by simp [marks]) q hq j hj
  rw [he]
  exact hs

theorem record_plain (P : ReqSeries.Rates) (f : Atom d x.t → Part d x.t)
    (hsp : spine ((Cluster.blocks adj (A.image encode)).filter fun B => ¬ wall B) need k r u)
    (hf : ∀ i, ∃ c ∈ D8.placements L₀ p x w, f (u i) ∈ c ∧
      (f (u i)).recd.base.tkind ≠ .wall ∧ u i ∈ atoms (canonPart L₀ p (f (u i))))
    (hdims : ∀ i, (u i).span ≤ P.K * (f (u i)).recd.base.kDeg + (f (u i)).recd.base.lCont ∧
      ((f (u i)).recd.base.pad (L₀).block.toV1).card ≤ ReqSeries.pad P
        (f (u i)).recd.base.kDeg (f (u i)).recd.base.lCont (f (u i)).recd.base.Gst) :
    ∃ C : Fin (k+1) → Coupon, (∀ i, (C i).Valid P) ∧ Recorded L₀ x w f C r u := by
  obtain ⟨C,hC,hR,_⟩ := record_spine hd Q ε h p x w η hx hw A hA P f
    (fun _ => none) hsp hf hdims (fun _ _ hbad => by contradiction)
  exact ⟨C,hC,hR⟩

omit hx hw hA in
theorem anchored_label {L : Plan d}
    {N : Finset (Fin (k+1) → Atom d x.t)} {f : Atom d x.t → Part d x.t}
    {U : Finset (D4.Inc d)} {C : Fin (k+1) → Coupon} {t : Fin (x.t+1)}
    {ℓ : Fin (k+1) → ↥U} (ha : ∀ u ∈ N, Anchored L x w f C r u t)
    (hl : ℓ ∈ labels N U) (j : Fin x.t) (hj : j.val = (ℓ 0).val.1.pos) :
    shiftMap x.t ((C 0).anchor.getD 0) j = t.val := by
  obtain ⟨u,hu,hm⟩ := mem_labels.mp hl
  obtain ⟨q,hq,hc⟩ := hm 0
  rw [← hc] at hj
  exact (ha u hu).2 q hq j hj

end CritFPTAS.CA1V2J.P16.P16K3.ReqRole.Fibre
end
