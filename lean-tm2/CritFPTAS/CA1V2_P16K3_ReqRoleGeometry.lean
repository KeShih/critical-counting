import CritFPTAS.CA1V2_P16K3_ReqRoleDiagram
import CritFPTAS.CA1V2_P16K3_TimeRoleG5
import CritFPTAS.CA1V2_P16K3_TimeRoleG6
import CritFPTAS.CA1V2_P16K3_TimeRoleG10

/-! Apply the three geometric estimates to one actual representative.
The common menu can include labels from any number of placements. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRole.Fibre
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 P16K
open SCGen D0.Time ArrowForest ReqLand P16K2Skeptic.DartCX
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 4096

variable {d m k : ℕ} {x : Instc d} {w : Word d x.t}
    {C : Fin (k+1) → Mode.Coupon} {r : Fin (k+1)} {need : Prop}
    {u : Fin (k+1) → Atom d x.t} {q : Fin (k+1) → D4.Inc d}
    {U : Finset (D4.Inc d)} {piv : ↥U → Fin x.t}
    {μ : Fin (k+1) → ↥U → ℝ} {V : D4.Inc d → ℝ}
local notation "M₀" => (fun i => Mode.m (Mode.Coupon.M (C i)))
local notation "R₀" => (fun i => Mode.sendLen (Mode.Coupon.M (C i)))
local notation "O₀" => (fun i => Mode.outLen (Mode.Coupon.M (C i)))
local notation "T₀" => (fun i => Socket.depth (port C r i))
local notation "N₀" => (Fin.last k)
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (hw : (x.P.bareRun w).isSome)
local notation "L₀" => (plan hd Q ε h)
local notation "J₀" => (diagram L₀ x w C r μ V)
local notation "β₀" => (D0.beta hd ε)
local notation "K₀" => (geomPrice hd ε h)
include hw

theorem diagram_g6
    (hm : ∀ i, (C i).M.Menu (plan hd Q ε h) x w piv Subtype.val (μ i))
    (hv : ∀ z, 0 ≤ V z)
    (hs : Sample L₀ x w C 0 need u q)
    (hk : 1 ≤ k) (z : ↥U) :
    ((diagram L₀ x w C 0 μ V).pin 0 z).massOn z univ ≤
      K₀ ^ k * Real.exp (-(64 * β₀) * (∑ i ∈ univ.erase 0, (M₀ i:ℝ))) := by
  have hr := hs.tail.resolve_left (fun h0 => by
    have he : 0 = k := congrArg Fin.val h0.1
    omega)
  obtain ⟨ha,_,_,_,ho,hm',_⟩ := Sample.ring (V := V) (piv := piv) (μ := μ) hd hw hs hm hr
  have hJ : (diagram L₀ x w C 0 μ V).Pos :=
    diagram_pos (L := L₀) (x := x) (w := w) (C := C)
      (piv := piv) (μ := μ) (V := V) (r := 0) hm hv
  exact TimeGeo.g6_roles (J := (diagram L₀ x w C 0 μ V)) (x := x) (w := w)
    hd ε h hw (p := piv) hJ z rfl hk
    M₀ R₀ (fun i => (port C 0 i).depth) O₀ ha ho hm' z

theorem diagram_g5
    (hm : ∀ i, (C i).M.Menu (plan hd Q ε h) x w piv Subtype.val (μ i))
    (hv : ∀ z, 0 ≤ V z)
    {E : ℝ} (hZE : graphZ x w ≤ 2 * E)
    (hf : (C (Fin.last k)).M.ch = .fore →
      ∑ z : ↥U, μ (Fin.last k) z * (V z.val)^2 ≤ foreSq hd ε h * E)
    (hs : Sample L₀ x w C r need u q) (ℓ₀ : ↥U) :
    ∑ j, (∑ z ∈ univ.filter (fun z => piv z = j),
      (J₀).μ 0 z * ((J₀).pin 0 z).massOn ℓ₀ univ)^2 ≤
      (K₀ ^ (k+1) * Real.exp (-(95 * β₀) * (∑ i, (M₀ i:ℝ))))^2 * E := by
  have hJ : (J₀).Pos :=
    diagram_pos (L := L₀) (x := x) (w := w) (C := C)
      (piv := piv) (μ := μ) (V := V) (r := r) hm hv
  refine TimeGeo.g5_roles (J := J₀) (x := x) (w := w)
    hd ε h hw hZE (p := piv) hJ ℓ₀
    (b₀ := r) rfl M₀ R₀ T₀ O₀ ?_
  rcases hs.tail with ⟨hr',hfore⟩ | hr
  · subst r
    obtain ⟨h0,ha,hp,_⟩ := Sample.fore (piv := piv) (μ := μ) hd hw hs hm hfore V
    refine Or.inl ⟨rfl,h0,ha,hp,?_⟩
    have hc := (hs.shape N₀).ch.symm.trans hfore
    simpa only [diagram,kernel,hc,if_true] using hf hc
  · obtain ⟨ha,hR,hT,hs',ho,hl,hb,_⟩ := Sample.ring (V := V) (piv := piv) (μ := μ) hd hw hs hm hr
    exact Or.inr ⟨ha,hR,hT,hs',ho,hl,hb⟩

theorem diagram_g10
    (hm : ∀ i, (C i).M.Menu (plan hd Q ε h) x w piv Subtype.val (μ i))
    (hv : ∀ z, 0 ≤ V z)
    {E : ℝ} (hZE : graphZ x w ≤ 2 * E)
    (hf : (C (Fin.last k)).M.ch = .fore →
      ∑ z : ↥U, μ (Fin.last k) z * (V z.val)^2 ≤ foreSq hd ε h * E)
    (hs : Sample L₀ x w C r True u q) (ℓ₀ : ↥U) :
    (J₀).massOn ℓ₀ univ ≤ g10Price hd ε h ^ (k+1) * (1+2*(∑ i, (M₀ i:ℝ)))^4 *
      Real.exp (-(64 * β₀) * (∑ i, (M₀ i:ℝ))) * E := by
  obtain ⟨hn,hcy⟩ := hs.pair trivial
  have hJ : (J₀).Pos :=
    diagram_pos (L := L₀) (x := x) (w := w) (C := C)
      (piv := piv) (μ := μ) (V := V) (r := r) hm hv
  refine TimeGeo.g10_roles (J := J₀) (x := x) (w := w)
    hd ε h hw hZE hJ ℓ₀
    (p := piv) (b₀ := r) rfl M₀ R₀ T₀ O₀ hcy ?_
  rcases hs.tail with ⟨hr',hfore⟩ | hr
  · subst r
    obtain ⟨h0,ha,_,ht⟩ := Sample.fore (piv := piv) (μ := μ) hd hw hs hm hfore V
    have hk : 1 ≤ k := by
      by_contra! hu
      have he : Fin.last k = 0 := Fin.ext (by simp; omega)
      have := hcy he
      omega
    refine Or.inl ⟨rfl,h0,ha,ht _ ?_,?_⟩
    · simp only [Fin.lt_def,Fin.val_last]
      omega
    · have hc := (hs.shape N₀).ch.symm.trans hfore
      simpa only [diagram,kernel,hc,if_true] using hf hc
  · obtain ⟨ha,hR,hT,hs',ho,hl,hb,hg⟩ := Sample.ring (V := V) (piv := piv) (μ := μ) hd hw hs hm hr
    exact Or.inr ⟨ha,hR,hT,hs',ho,hl,hb,fun hp _ => hg hn hp⟩

end CritFPTAS.CA1V2J.P16.P16K3.ReqRole.Fibre
end
