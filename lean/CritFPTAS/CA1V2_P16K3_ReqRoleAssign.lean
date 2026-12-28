import CritFPTAS.CA1V2_P16K3_ReqRoleCoupon
import CritFPTAS.CA1V2_P16K3_ArrowSpine

/-! On a path ending at its first repetition, the incoming ordinary edge
and closing edge have distinct addresses even when they meet the same row. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRole.Mode.Coupon
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 ReqLand altAgy altAgy.W2 P16K2Skeptic.DartCX
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

variable {d k : ℕ} {x : Instc d} {w : Word d x.t} {L : Plan d} {P : ReqSeries.Rates}

def sock (C : Fin (k+1) → Coupon) (r i : Fin (k+1)) : Option (Socket × Bool) :=
  if i.val < k then (C (ArrowForest.step r i)).first else (C (ArrowForest.step r i)).second

def ofStep (r : Fin (k+1)) (ms : Fin (k+1) → Mode)
    (edges : Fin (k+1) → Option (Socket × Bool))
    (anchors : Fin (k+1) → Option ℤ) (i : Fin (k+1)) : Coupon :=
  ⟨ms i,if i.val = 0 then none else edges ⟨i.val-1,by omega⟩,
    if i = r then edges (Fin.last k) else none,anchors i⟩

theorem sock_ofStep (r : Fin (k+1)) (ms : Fin (k+1) → Mode)
    (edges : Fin (k+1) → Option (Socket × Bool))
    (anchors : Fin (k+1) → Option ℤ) (i : Fin (k+1)) :
    sock (ofStep r ms edges anchors) r i = edges i := by
  refine Classical.byContradiction fun hn => hn ?_
  by_cases hi : i.val < k
  · simp [sock,ofStep,ArrowForest.step,hi]
  have he : i = Fin.last k := Fin.ext (by simp; omega)
  simp [sock,ofStep,ArrowForest.step,he]

theorem valid_ofStep (r : Fin (k+1)) (ms : Fin (k+1) → Mode)
    (edges : Fin (k+1) → Option (Socket × Bool))
    (anchors : Fin (k+1) → Option ℤ)
    (hm : ∀ i, (ms i).Valid P)
    (ha : ∀ i (a : ℤ), anchors i = some a → a.natAbs ≤ ReqSeries.X P (ms i).code)
    (he : ∀ i, Allowed P (ms (ArrowForest.step r i)) (edges i)) (i : Fin (k+1)) :
    (ofStep r ms edges anchors i).Valid P := by
  refine Classical.byContradiction fun hn => hn ?_
  refine ⟨hm i,?_,?_,ha i⟩
  · by_cases hi : i.val = 0
    · simpa only [ofStep,if_pos hi] using (allowed_none (P := P) (M := ms i))
    let j : Fin (k+1) := ⟨i.val-1,by omega⟩
    have hj : j.val < k := by dsimp [j]; omega
    have hji : ArrowForest.step r j = i := by
      rw [ArrowForest.step,dif_pos hj]
      apply Fin.ext
      dsimp [j]
      omega
    have hh := he j
    rw [hji] at hh
    simpa only [ofStep,if_neg hi] using hh
  · by_cases hi : i = r
    · subst i
      simpa [ofStep,ArrowForest.step] using he (Fin.last k)
    simpa only [ofStep,if_neg hi] using (allowed_none (P := P) (M := ms i))

theorem assign (r : Fin (k+1)) (ms : Fin (k+1) → Mode)
    (rows : Fin (k+1) → D4.Inc d) (nodes : Fin (k+1) → Atom d x.t)
    (bits : Fin (k+1) → Bool) (anchors : Fin (k+1) → Option ℤ)
    (hm : ∀ i, (ms i).Valid P)
    (hs : ∀ i, (ms i).Shape L x w (rows i))
    (hw : ∀ i, MatJoint.length (rows i).1 ≤ ReqSeries.X P (ms i).code ∧
      (nodes i).span + stretchWidth (nodes i) + 1 ≤ ReqSeries.X P (ms i).code)
    (ha : ∀ i (a : ℤ), anchors i = some a → a.natAbs ≤ ReqSeries.X P (ms i).code)
    (he : ∀ i, (rows i).1.ch ≠ .fore →
      ∃ z, Route L x w (nodes i) (nodes (ArrowForest.step r i)) (rows i) (rows (ArrowForest.step r i)) z) :
    ∃ C : Fin (k+1) → Coupon,
      (∀ i, (C i).Valid P) ∧ (∀ i, (C i).M = ms i) ∧
      (∀ i, (C i).anchor = anchors i) ∧
      (∀ i, (rows i).1.ch = .fore → sock C r i = none) ∧
      ∀ i, (rows i).1.ch ≠ .fore → ∃ z, sock C r i = some (z,bits i) ∧
        Route L x w (nodes i) (nodes (ArrowForest.step r i)) (rows i) (rows (ArrowForest.step r i)) z := by
  let edges (i : Fin (k+1)) : Option (Socket × Bool) :=
    if hf : (rows i).1.ch = .fore then none else some ((he i hf).choose,bits i)
  have hed (i) : Allowed P (ms (ArrowForest.step r i)) (edges i) := by
    unfold edges
    split
    · exact allowed_none
    · next hf =>
      have hr := (he i hf).choose_spec
      exact allowed_some (hs (ArrowForest.step r i)) (hw (ArrowForest.step r i)).1
        (hw (ArrowForest.step r i)).2 hr.valid hr.width (bits i)
  refine ⟨ofStep r ms edges anchors,valid_ofStep r ms edges anchors hm ha hed,
    fun _ => rfl,fun _ => rfl,?_,?_⟩
  · intro i hi
    rw [sock_ofStep]
    unfold edges
    rw [dif_pos hi]
  · intro i hi
    refine ⟨(he i hi).choose,?_,(he i hi).choose_spec⟩
    rw [sock_ofStep]
    unfold edges
    rw [dif_neg hi]

theorem sock_allowed {C : Fin (k+1) → Coupon}
    (hv : ∀ i, (C i).Valid P) (r i : Fin (k+1)) :
    Allowed P (C (ArrowForest.step r i)).M (sock C r i) := by
  refine Classical.byContradiction fun hn => hn ?_
  unfold sock
  split
  · exact (hv _).first
  · exact (hv _).second

section Real
variable {m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t)
    (η : D6.Sample (plan hd Q ε h) p x)
    (hx : OK (plan hd Q ε h).K ε p x) (hw : x.P.live w)
    {γ : CanonComp d x.t}
local notation "L₀" => (plan hd Q ε h)
include hx hw

/-- Place the displacement attached to each marked row, preserving unused
anchors as none. A genuine send determines the port at its destination. -/
theorem assign_real (hγ : ReqSelf.goodSelf hd Q ε h p x w η γ)
    (r : Fin (k+1)) (ms : Fin (k+1) → Mode)
    (rows : Fin (k+1) → D4.Inc d) (nodes : Fin (k+1) → Atom d x.t)
    (bits : Fin (k+1) → Bool) (marks : Fin (k+1) → Option (Fin (x.t+1)))
    (hv : ∀ i, (ms i).Valid P)
    (hs : ∀ i, (ms i).Shape L₀ x w (core (rows i)))
    (hq : ∀ i, nodes i ∈ encode γ ∧ (nodes i).row = some (rows i))
    (hpos : ∀ i, (rows i).1.pos < x.t)
    (hsize : ∀ i, MatJoint.length (rows i).1 ≤ ReqSeries.X P (ms i).code ∧
      (nodes i).span + stretchWidth (nodes i) + 1 ≤ ReqSeries.X P (ms i).code ∧
      anchorRadius L₀ (nodes i) (rows i) ≤ ReqSeries.X P (ms i).code)
    (hm : ∀ i t, marks i = some t → t ∈ ReqRole.g L₀ (nodes i))
    (he : ∀ i, (rows i).1.ch ≠ .fore → sends (nodes i) (nodes (ArrowForest.step r i))) :
    ∃ C : Fin (k+1) → Coupon,
      (∀ i, (C i).Valid P) ∧ (∀ i, (C i).M = ms i) ∧
      (∀ i, marks i = none → (C i).anchor = none) ∧
      (∀ i t, marks i = some t → ∃ e, (C i).anchor = some e ∧
        shiftMap x.t e ⟨(rows i).1.pos,hpos i⟩ = t.val) ∧
      (∀ i, (rows i).1.ch = .fore → sock C r i = none) ∧
      ∀ i, (rows i).1.ch ≠ .fore → ∃ z, sock C r i = some (z,bits i) ∧
        Route L₀ x w (nodes i) (nodes (ArrowForest.step r i))
          (core (rows i)) (core (rows (ArrowForest.step r i))) z := by
  have hchoose (i : Fin (k+1)) : ∃ a : Option ℤ,
      (∀ e : ℤ, a = some e → e.natAbs ≤ ReqSeries.X P (ms i).code) ∧
      (marks i = none → a = none) ∧
      ∀ t, marks i = some t → ∃ e, a = some e ∧
        shiftMap x.t e ⟨(rows i).1.pos,hpos i⟩ = t.val := by
    cases ht : marks i with
    | none => exact ⟨none,fun _ hbad => by contradiction,fun _ => rfl,fun _ hbad => by contradiction⟩
    | some t =>
      obtain ⟨e,he,heq⟩ :=
        encoded_anchor hd Q ε h p x w η hx hw hγ (hq i).1 (hq i).2 (hm i t ht)
          (j := ⟨(rows i).1.pos,hpos i⟩) rfl (hsize i).2.2
      refine ⟨some e,?_,fun hbad => by contradiction,?_⟩
      · intro e' he'
        cases he'
        obtain ⟨hlo,hhi⟩ := mem_Icc.mp he
        omega
      · intro t' ht'
        cases ht'
        exact ⟨e,rfl,heq⟩
  choose anchors ha hu ht using hchoose
  have hedge (i) (hi : (core (rows i)).1.ch ≠ .fore) :
      ∃ z, Route L₀ x w (nodes i) (nodes (ArrowForest.step r i))
        (core (rows i)) (core (rows (ArrowForest.step r i))) z := by
    obtain ⟨z,hz⟩ := encoded_socket hd Q ε h p x w η hx hw hγ
      (hq i).1 (hq (ArrowForest.step r i)).1 (he i hi) (hq i).2 (hq (ArrowForest.step r i)).2
    exact ⟨z,core_route hz⟩
  obtain ⟨C,hC,hM,hA,hN,hR⟩ := assign r ms (fun i => core (rows i)) nodes bits anchors
    hv hs (fun i => ⟨(hsize i).1,(hsize i).2.1⟩) ha hedge
  refine ⟨C,hC,hM,fun i h0 => (hA i).trans (hu i h0),?_,hN,hR⟩
  intro i t hit
  obtain ⟨e,he',hshift⟩ := ht i t hit
  exact ⟨e,(hA i).trans he',hshift⟩

end Real

end CritFPTAS.CA1V2J.P16.P16K3.ReqRole.Mode.Coupon
end
