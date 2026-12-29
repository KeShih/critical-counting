import CritFPTAS.CA1V2_P16K3_ReqRoleShape
import CritFPTAS.CA1V2_P16K3_ReqRoleFibre

/-! A projected label on a wall-free spine inherits its support, recorded
geometry and classification from a single actual placement. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRole.Fibre
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2
open P16K2Skeptic.DartCX Function ArrowForest
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
variable {d m k : ℕ}

structure Sample (L : Plan d) (x : Instc d) (w : Word d x.t)
    (C : Fin (k+1) → Mode.Coupon) (r : Fin (k+1)) (need : Prop)
    (u : Fin (k+1) → Atom d x.t) (q : Fin (k+1) → D4.Inc d) : Prop where
  live : ∀ i, ReqLand.Supported x w (q i)
  shape : ∀ i, (C i).M.Shape L x w (q i)
  route : ∀ i, (C i).M.ch ≠ .fore →
    ReqLand.Route L x w (u i) (u (ArrowForest.step r i))
      (q i) (q (ArrowForest.step r i)) (port C r i)
  pair : need → (q 0).2.nm ≠ none ∧ (r = 0 → 2 ≤ k)
  stem : ∀ i, i < r → D4.demand (q i).1 = true
  tail : (r = Fin.last k ∧ (q (Fin.last k)).1.ch = .fore) ∨
    (∀ i, r ≤ i → D4.demand (q i).1 = true) ∨
    (r.val < k ∧ ∀ i, r ≤ i → (q i).1.ch = .mat)

section Real
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)
    (hx : OK (plan hd Q ε h).K ε p x) (hw : x.P.live w)
    (A : Finset (CanonComp d x.t))
    (hA : ∀ γ ∈ A, ReqSelf.goodSelf hd Q ε h p x w η γ ∧
      ∃ (a : D7.Cover (plan hd Q ε h) p x) (v : ℂ) (H : Fin (x.t+1) → ℝ)
        (E : P7.Entry d → CanonPart d x.t → ℝ),
        compWeight (ReqRead.partW hd Q ε h p x w η a v H) E γ ≠ 0)
    {need : Prop} {C : Fin (k+1) → Mode.Coupon} {r : Fin (k+1)}
    {f : Atom d x.t → Part d x.t} {U : Finset (D4.Inc d)} {ℓ : Fin (k+1) → ↥U}
local notation "L₀" => (plan hd Q ε h)
include hx hw hA

theorem Sample.of_rows {u : Fin (k+1) → Atom d x.t}
    (hrows :
      ∃ γ ∈ A, ∃ q : Fin (k+1) → D4.Inc d,
        (∀ i, u i ∈ encode γ ∧ (u i).row = some (q i)) ∧
        (need → (q 0).2.nm ≠ none ∧ (r = 0 → 2 ≤ k)) ∧
        (∀ i < r, D4.demand (q i).1 = true ∧ sends (u i) (u (ArrowForest.step r i))) ∧
        ((r.val = k ∧ (q r).1.ch = .fore) ∨
          (∀ i ≥ r, D4.demand (q i).1 = true ∧ sends (u i) (u (ArrowForest.step r i))) ∨
          (r.val < k ∧ ∀ i ≥ r, (q i).1.ch = .mat ∧ sends (u i) (u (ArrowForest.step r i)))))
    (hrec : Recorded L₀ x w f C r u) (hmatch : Matches u ℓ) :
    Sample L₀ x w C r need u (fun i => (ℓ i).val) := by
  obtain ⟨γ,hγ,q,hq,hpair,hstem,htail⟩ := hrows
  obtain ⟨hg,a,v,H,E,hp⟩ := hA γ hγ
  have hcore (i) : core (q i) = (ℓ i).val := by
    obtain ⟨y,hy,hc⟩ := hmatch i
    rwa [Option.some.inj (hy.symm.trans (hq i).2)] at hc
  have hs (i) : ReqLand.Supported x w (q i) :=
    ReqLand.encoded_supported hd Q ε h p x w η hx hw hg hp (hq i).1 (hq i).2
  refine ⟨?_,?_,recorded_route hrec hmatch,?_,?_,?_⟩
  · intro i
    rw [← hcore i]
    exact ReqLand.core_supported (hs i)
  · intro i
    obtain ⟨y,hy,_⟩ := hrec
    have hm := (hy i).2
    rw [Option.some.inj ((hy i).1.symm.trans (hq i).2)] at hm
    rw [← hcore i,← hm]
    obtain ⟨j,_,_,hj⟩ := real_rep hd Q ε h x w η hx hw hg
    have ha := (hq i).1
    unfold encode at ha
    rw [← hj] at ha
    obtain ⟨I,hi,hai⟩ := ungroup ha
    exact mode_shape (f (u i)).recd.base.kDeg (f (u i)).recd.base.lCont
      (f (u i)).recd.base.Gst hx.1 (P16K.P1.g_two hd Q ε h)
      (List.get_mem (D8.placements L₀ p x w) j.1) hi hai (hq i).2 (hs i)
  · intro hn
    rw [← hcore 0]
    exact hpair hn
  · intro i hi
    rw [← hcore i]
    exact (hstem i hi).1
  · rcases htail with ⟨hr,hf⟩ | hdemand | ⟨hr,hmat⟩
    · have he : r = Fin.last k := Fin.ext hr
      refine Or.inl ⟨he,?_⟩
      rw [← he,← hcore r]
      exact hf
    · refine Or.inr (.inl ?_)
      intro i hi
      rw [← hcore i]
      exact (hdemand i hi).1
    · refine Or.inr (.inr ⟨hr,?_⟩)
      intro i hi
      rw [← hcore i]
      exact (hmat i hi).1


theorem sample {u : Fin (k+1) → Atom d x.t}
    (hsp : spine ((Cluster.blocks adj (A.image encode)).filter fun B => ¬ wall B) need k r u)
    (hrec : Recorded L₀ x w f C r u) (hmatch : Matches u ℓ) :
    Sample L₀ x w C r need u (fun i => (ℓ i).val) := by
  exact Sample.of_rows hd Q ε h p x w η hx hw A hA
    (spine_shape hd Q ε h p x w η hx hw A (fun z hz => (hA z hz).1) hsp) hrec hmatch

theorem sample_label {N : Finset (Fin (k+1) → Atom d x.t)}
    (hN : ∀ u ∈ N, spine ((Cluster.blocks adj (A.image encode)).filter
      fun B => ¬ wall B) need k r u)
    (hr : ∀ u ∈ N, Recorded L₀ x w f C r u)
    (hℓ : ℓ ∈ labels N U) :
    ∃ u ∈ N, Sample L₀ x w C r need u (fun i => (ℓ i).val) := by
  obtain ⟨u,hu,he⟩ := mem_labels.mp hℓ
  exact ⟨u,hu,sample hd Q ε h p x w η hx hw A hA (hN u hu) (hr u hu) he⟩

end Real


end CritFPTAS.CA1V2J.P16.P16K3.ReqRole.Fibre
end
