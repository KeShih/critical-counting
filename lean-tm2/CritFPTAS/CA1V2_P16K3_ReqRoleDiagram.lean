import CritFPTAS.CA1V2_P16K3_ReqRoleSample

/-! A common diagram for all paths in a fixed coupon class. At the last
coordinate a forecast has its own value instead of a contact test. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRole.Fibre
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 P16K
open SCGen D0.Time ArrowForest ReqLand
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 4096

variable {d m k : ℕ} {L : Plan d} {x : Instc d} {w : Word d x.t}
    {C : Fin (k+1) → Mode.Coupon} {r : Fin (k+1)} {need : Prop}
    {u : Fin (k+1) → Atom d x.t} {q : Fin (k+1) → D4.Inc d}
    {U : Finset (D4.Inc d)} {piv : ↥U → Fin x.t}
    {μ : Fin (k+1) → ↥U → ℝ} {V : D4.Inc d → ℝ}
local notation "M₀" => (fun i => Mode.m (Mode.Coupon.M (C i)))
local notation "R₀" => (fun i => Mode.sendLen (Mode.Coupon.M (C i)))
local notation "O₀" => (fun i => Mode.outLen (Mode.Coupon.M (C i)))
local notation "T₀" => (fun i => Socket.depth (port C r i))
local notation "N₀" => (Fin.last k)

def diagram (L : Plan d) (x : Instc d) (w : Word d x.t)
    (C : Fin (k+1) → Mode.Coupon) (r : Fin (k+1))
    (μ : Fin (k+1) → ↥U → ℝ) (V : D4.Inc d → ℝ) : Diagram (Fin (k+1)) (↥U) :=
  ⟨ArrowForest.step r,μ,kernel L x w C r μ V⟩

local notation "J₀" => (diagram L x w C r μ V)

theorem diagram_pos (hm : ∀ i, (C i).M.Menu L x w piv Subtype.val (μ i))
    (hv : ∀ z, 0 ≤ V z) : (J₀).Pos := by
  refine ⟨fun i => (hm i).nn,?_⟩
  intro i a b
  change 0 ≤ kernel L x w C r μ V i a b
  unfold kernel
  split
  · exact hv _
  · exact Mode.contact_nn _ _

theorem Sample.ring (hd : 2 ≤ d) (hw : (x.P.bareRun w).isSome)
    (hs : Sample L x w C r need u q)
    (hm : ∀ i, (C i).M.Menu L x w piv Subtype.val (μ i))
    (hr : (∀ i, r ≤ i → D4.demand (q i).1 = true) ∨
      (r.val < k ∧ ∀ i, r ≤ i → (q i).1.ch = .mat)) :
    (∀ i, TimeGeo.Arc x w (L.block.Dc+1) (extPrice d) (R₀ i) (T₀ i)
      piv piv ((J₀).μ i) ((J₀).μ ((J₀).π i)) ((J₀).A i)) ∧
    (∀ i, R₀ i ≤ M₀ i) ∧ (∀ i, T₀ i ≤ M₀ ((J₀).π i)) ∧
    (∀ i < r, R₀ i = M₀ i) ∧ (∀ i, r ≤ i → O₀ ((J₀).π i) ≤ T₀ i) ∧
    (∀ i, r ≤ i → M₀ i ≤ R₀ i + O₀ i) ∧ (r = N₀ → R₀ r = M₀ r) ∧
    ((q 0).2.nm ≠ none → 0 < r → T₀ 0 ≤ L.block.S9 * (M₀ 0 + L.block.K9)) := by
  have hn (i) : (C i).M.ch ≠ .fore := by
    intro hf
    have he := (hs.shape i).ch.trans hf
    rcases lt_or_ge i r with hi|hi
    · have := hs.stem i hi
      simp [D4.demand,he] at this
    rcases hr with h | h
    · have := h i hi
      simp [D4.demand,he] at this
    · have := h.2 i hi
      simp [he] at this
  have hπ (i) (hi : r ≤ i) : r ≤ ArrowForest.step r i := by
    unfold ArrowForest.step
    split
    · simp only [Fin.le_def] at hi ⊢
      omega
    · exact le_rfl
  obtain ⟨ha,hh⟩ := Mode.ring_arcs (nodes := u) (π := ArrowForest.step r) hd hw
    (ms := fun i => (C i).M) (ports := port C r)
    hm hπ hs.live hs.shape (fun i => hs.route i (hn i)) hs.stem hr
  refine ⟨?_,hh⟩
  intro i
  change TimeGeo.Arc _ _ _ _ _ _ _ _ _ _ (kernel L x w C r μ V i)
  unfold kernel
  simp only [hn i,if_false]
  exact ha i

theorem Sample.fore (hd : 2 ≤ d) (hw : (x.P.bareRun w).isSome)
    (hs : Sample L x w C N₀ need u q)
    (hm : ∀ i, (C i).M.Menu L x w piv Subtype.val (μ i))
    (hf : (q N₀).1.ch = .fore) (V : D4.Inc d → ℝ) :
    let J := diagram L x w C N₀ μ V
    M₀ N₀ = 0 ∧
    (∀ i, i < N₀ → TimeGeo.Arc x w (L.block.Dc+1) (extPrice d) (M₀ i)
      (port C N₀ i).depth piv piv (J.μ i) (J.μ (J.π i)) (J.A i)) ∧
    (∀ j, ∑ z ∈ univ.filter (fun z => piv z = j), J.μ N₀ z ≤ 1) ∧
    (∀ i, i < N₀ → (port C N₀ i).depth ≤ ∑ t, M₀ t) := by
  have hn (i) (hi : i < N₀) : (C i).M.ch ≠ .fore := by
    intro he
    have := hs.stem i hi
    simp [D4.demand,(hs.shape i).ch,he] at this
  obtain ⟨h0,ha,hh⟩ := Mode.fore_arcs hd hw (ms := fun i => (C i).M)
    (ports := port C N₀) (π := ArrowForest.step N₀) hm hs.live hs.shape
    (fun i hi => hs.route i (hn i hi)) hs.stem hf
  refine ⟨h0,?_,hh⟩
  intro i hi
  change TimeGeo.Arc _ _ _ _ _ _ _ _ _ _ (kernel L x w C N₀ μ V i)
  unfold kernel
  simp only [hn i hi,if_false]
  exact ha i hi

end CritFPTAS.CA1V2J.P16.P16K3.ReqRole.Fibre
end
