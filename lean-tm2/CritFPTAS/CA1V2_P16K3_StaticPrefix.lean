import CritFPTAS.CA1V2_P16_alt_agy_Matrix
import CritFPTAS.CA1V2_P22K_FacRows_Depth
import CritFPTAS.CA1V2_P6

/-!
# P16. Prefix dependence of static demand and matrix rows

At a directional index the short flag is false. The static term therefore
uses the past cap and the retained level, independently of the future cap.
For a finite B22 alternative the successor slot is read strictly before the
horizon, and the K4 coefficient only sees the chain up to that horizon.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.altAgy
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words
open AH.N.RD8S (slotL)
open P22.K.A1.P2.FR (heat_agree layout_eq terminals_eq)

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)

private theorem static_endpoint_congr {w w' : Word d x.t}
    (η : D6.Sample L₀ p x) (r : RowD) (j : ℕ)
    (halt : ∀ g b, r.alt = some (g,b) → 1 ≤ g ∧ r.pos + g ≤ j)
    (hsl : ∀ k : Fin x.t, k.val < j → slotL (letterAt w k) = slotL (letterAt w' k))
    {D E : D8.SlotD x.V d} (hu : D.u = E.u) (hc : D.c = E.c)
    (hJ : ∀ k, r.pos + 2 + k ≤ j → D.J k = E.J k)
    (pins : D8.Mask d) (z : SC.Proj.Pos (d-1)) (pm : D8.Dart x → Bool) (σ : Finset x.V) :
    D8.endpoint x w r (fun g => unitOutput L₀ p x η r D pins z pm
      (D8.heat x (D6.Grid L₀ p x) D none pins σ g z)) =
    D8.endpoint x w' r (fun g => unitOutput L₀ p x η r E pins z pm
      (D8.heat x (D6.Grid L₀ p x) E none pins σ g z)) := by
  have hgrid := (P6.grid hd Q ε h p x).2.1
  have hω : 0 ≤ (D6.Grid L₀ p x).omegaK4 := by
    linarith [hgrid.2.2.2.1.pos, hgrid.2.2.2.1.two_le]
  have hout : unitOutput L₀ p x η r D pins z pm = unitOutput L₀ p x η r E pins z pm := by
    rcases D with ⟨u, c, J⟩
    rcases E with ⟨u', c', J'⟩
    dsimp only at hu hc
    subst hu hc
    rfl
  have hn := heat_agree x _ hω D E hu hc none pins σ none z (fun t ht => by simp at ht)
  unfold D8.endpoint
  cases ha : r.alt with
  | none => simp only [hout, hn]
  | some gb =>
    obtain ⟨g,b⟩ := gb
    obtain ⟨hg,hj⟩ := halt g b ha
    have hslot : slotChron w r.pos = slotChron w' r.pos := by
      unfold slotChron
      by_cases ht : r.pos < x.t
      · rw [dif_pos ht, dif_pos ht]
        exact congrArg some (hsl ⟨r.pos,ht⟩ (by dsimp; omega))
      · rw [dif_neg ht, dif_neg ht]
    have hf := heat_agree x _ hω D E hu hc none pins σ (some g) z (by
      intro t ht k hk
      have he : g = t := Option.some.inj ht
      exact hJ k (by omega))
    simp only [D8.successor, hslot, hout, hn, hf]

/-- A directional static row is fixed by the vertex prefix and the chosen
slots strictly before the horizon covering its optional B22 endpoint. -/
theorem demand_static_pred_congr {w w' : Word d x.t}
    (η : D6.Sample L₀ p x) (I : IRec2 d) (r : RowD) (jPos : Fin (x.t+1)) (s : Fin d) (j : ℕ)
    (hch : r.ch = .phys ∨ r.ch = .aux ∨ r.ch = .mat) (hterm : r.term = .static)
    (hpos : r.pos = jPos.val) (hbound : r.pos ≤ j)
    (halt : ∀ g b, r.alt = some (g,b) → 1 ≤ g ∧ r.pos + g ≤ j)
    (hv : ∀ k ≤ j, SCB25.bareVtx x.P w k = SCB25.bareVtx x.P w' k)
    (hsl : ∀ k : Fin x.t, k.val < j → slotL (letterAt w k) = slotL (letterAt w' k)) :
    unitBefore L₀ p x w η I r (.inr (jPos,s)) =
      unitBefore L₀ p x w' η I r (.inr (jPos,s)) := by
  let idx : D6.Index d x.t := .inr (jPos,s)
  let y₀ := P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)
  let draw := D6.observed x L₀ p η
  have hv' : ∀ k ≤ j, D6.vertex x w k = D6.vertex x w' k := hv
  have hvi := hv' jPos.val (by omega)
  have hvp := hv' (jPos.val - 1) (by omega)
  have hsr : D4.slotRoot x w jPos.val s = D4.slotRoot x w' jPos.val s := by
    simp only [D4.slotRoot, hv jPos.val (by omega), hv (jPos.val - 1) (by omega)]
  have hw : D6.weight x w idx (some (jPos.val,s)) =
      D6.weight x w' idx (some (jPos.val,s)) := by simp only [D6.weight, idx, hsr]
  have hcut : D6.cut x w idx (some (jPos.val,s)) =
      D6.cut x w' idx (some (jPos.val,s)) := by
    simp only [D6.cut, hw, hvi, hsr, idx, D6.tree]
  have hprev : D6.previous x w jPos.val = D6.previous x w' jPos.val := by
    simp only [D6.previous, hvp]
  have hprom : D6.promote x w draw.status (some (jPos.val,s)) =
      D6.promote x w' draw.status (some (jPos.val,s)) := by
    simp only [D6.promote, hvi, hprev]
  have hl : D6.physical x w idx = some (jPos.val,s) := rfl
  have hr : D6.physical x w' idx = some (jPos.val,s) := rfl
  have hR : (D6.actual x w L₀ draw.status).F.R idx =
      (D6.actual x w' L₀ draw.status).F.R idx := by
    simp only [D6.actual, D6.represent, SCLevels.LvRows.R, D6.frame, hl, hr, hw]
  have hcap : Geo3.capHi x.P.GS (D6.vertex x w) (L₀).Cm r.pos =
      Geo3.capHi x.P.GS (D6.vertex x w') (L₀).Cm r.pos :=
    Geo3.capHi_congr x.P.GS _ fun k hk => hv' k (hk.trans hbound)
  have hfirst : D8.first L₀ p x w y₀ idx = D8.first L₀ p x w' y₀ idx := by
    have hsite : D6.site x w (jPos.val,s) = D6.site x w' (jPos.val,s) := by
      simp only [D6.site, hvi, hprev]
    have hFT : (D6.actual x w L₀ draw.status).F.T idx =
        (D6.actual x w' L₀ draw.status).F.T idx := hcut
    have hFpm : (D6.actual x w L₀ draw.status).F.pm idx =
        (D6.actual x w' L₀ draw.status).F.pm idx := hprom
    have hret : D8.retained L₀ p x w y₀ hd idx = D8.retained L₀ p x w' y₀ hd idx := by
      funext reach n
      have hobs : D6.observed x L₀ p y₀.1 = draw := rfl
      simp only [D8.retained, hobs, hl, hr, hsite, hFT]
      congr 1
      ext
      simp only [SCLevels.rowS, SCLevels.LvRows.apre, hFT, hFpm,
        show (D6.actual x w L₀ draw.status).F.pos idx = jPos.val from rfl,
        show (D6.actual x w' L₀ draw.status).F.pos idx = jPos.val from rfl, hvi]
    funext g R reach
    simp only [D8.first, dif_pos hd, hret]
  have hstat : D8.status L₀ p x w y₀ idx = D8.status L₀ p x w' y₀ idx := by
    funext e
    exact congrArg (fun pm => pm e.1 e.2) hprom
  unfold y₀ at hstat
  have hat (n : ℕ) : unitAtDepth L₀ p x w η I r idx n none =
      unitAtDepth L₀ p x w' η I r idx n none := by
    have hu : (D8.slot x w idx n).u = (D8.slot x w' idx n).u := hvi
    have hc : (D8.slot x w idx n).c = (D8.slot x w' idx n).c := by
      simp only [D8.slot, hl, hr, hcut]
    have hJ (k : ℕ) (hk : r.pos + 2 + k ≤ j) :
        (D8.slot x w idx n).J k = (D8.slot x w' idx n).J k := by
      have hchain : D8.chain (D8.slot x w idx n).c (D6.vertex x w) jPos.val k =
          D8.chain (D8.slot x w' idx n).c (D6.vertex x w') jPos.val k := by
        induction k with
        | zero => rfl
        | succ k ih =>
          simp only [D8.chain]
          rw [ih (by omega), hc, hv' (jPos.val + 2 + k) (by omega)]
      change D8.nextIdx (D8.slot x w idx n).c (D6.vertex x w (jPos.val + 2 + k))
          (D8.chain (D8.slot x w idx n).c (D6.vertex x w) jPos.val k) =
        D8.nextIdx (D8.slot x w' idx n).c (D6.vertex x w' (jPos.val + 2 + k))
          (D8.chain (D8.slot x w' idx n).c (D6.vertex x w') jPos.val k)
      rw [hchain, hc, hv' (jPos.val + 2 + k) (by omega)]
    have ha (z : SC.Proj.Pos (d-1)) :
        D8.arm x (D8.slot x w idx n) z = D8.arm x (D8.slot x w' idx n) z := by
      simp only [D8.arm, hu, hc]
    rcases hch with he|he|he <;>
      simp only [unitAtDepth, he, layout_eq x _ hc none, terminals_eq x _ hc none, hstat] <;>
      refine sum_congr rfl fun z _ => ?_ <;> rw [ha]
    all_goals
      split
      · exact static_endpoint_congr hd Q ε h p x η r j halt hsl hu hc hJ _ _ _ _
      · rfl
  have hshort (u : Word d x.t) : (D6.actual x u L₀ draw.status).short idx = false := rfl
  change unitBefore L₀ p x w η I r idx = unitBefore L₀ p x w' η I r idx
  unfold draw at hR hshort
  unfold y₀ at hfirst
  rcases hch with he|he|he <;>
    simp only [unitBefore, he, hterm, hshort, Bool.false_eq_true, ↓reduceIte,
      SC.KID.RowSplitKind.termVal, hR, hcap, hfirst, hat]

end CritFPTAS.CA1V2J.P16.altAgy
end
