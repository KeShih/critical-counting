import CritFPTAS.CA1V2_P15_Agreement
import CritFPTAS.CA1V2_P15_Routes
import CritFPTAS.CA1V2_P15_Labels

/-!
# CA-1 v2, P15. Regular labels depend only on the site

For a long row on a regular slab, both the level and the window length
are small compared with the radius of the full tree ball. Thus no
new mark has affected either tree used by any of the three changes.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P15.Labels
open Finset ConcreteD SCLevels SCLevelsN1518 SC.Phi ReadoutAsm SCTransport CA2 AH
open SCCutsPre (V0c dyScale FullBall)
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
variable {d : ℕ} (hd : 2 ≤ d) (x : Instc d) (w : Word d x.t) (L : Plan d)
    (s : D6.Status x) (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)

local notation "rp" => D6.auxiliary x w L s
local notation "bb" => bbOf x.P w

private theorem ball (u : x.V) (l n : ℕ)
    (hl : D0.firstTest hd ≤ l)
    (hbig : (D0.geometry hd).Cstar * l ≤ dyScale (D6.originalDepth x u))
    (hdeep : D6.shortScale L * (1+n) < D6.originalDepth x u) :
    ∃ r, FullBall x.P.GS d u r ∧ 2*l+2 ≤ r ∧ n+3 ≤ r := by
  let R := D6.originalDepth x u
  have h0 : (SCCutsPre.p4 hd).choose_spec.choose + 20 ≤ l := by
    unfold D0.firstTest at hl; omega
  have h1 : 1 ≤ R := Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt hdeep)
  have h2 : 40 ≤ (D0.geometry hd).Cstar := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h⟩ := D0.geometry_ok hd
    rw [show (D0.geometry hd).cstar = 1 / 20 from (D0.labBase hd).choose_spec.2.2.2.2.1] at h
    exact_mod_cast (show (40 : ℝ) ≤ (D0.geometry hd).Cstar by linarith)
  have h3 : 40*l ≤ R :=
    (Nat.mul_le_mul_right _ h2).trans (hbig.trans (SCCutsPre.N.p15_large_aux.dyScale_le_self h1))
  have h4 : 24 * (1+n) < R := by
    apply lt_of_le_of_lt _ hdeep
    apply Nat.mul_le_mul_right
    rw [D6.shortScale,dif_pos hd]
    omega
  have hpow : V0c x.P.GS d u ≤ ((d : ℝ)⁻¹) ^ (R - 1) := by
    have hd' : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
    have hs := SCCutsPre.N.rIdx_upper hd (SCCutsPre.V0c_pos hd x.V x.P.GS x.P.GS_degree_le u)
      (min_le_left _ _)
    apply hs.trans
    change (d : ℝ) * ((d : ℝ)⁻¹) ^ R ≤ _
    conv_lhs => rhs; rw [show R = R - 1 + 1 by omega,pow_succ']
    rw [← mul_assoc,mul_inv_cancel₀ (by linarith),one_mul]
  have hf := ((SCCutsPre.p4 hd).choose_spec.choose_spec.2 x.V x.P.GS
    x.P.GS_degree_le).2.2 u (R-1) (by omega) hpow
  exact ⟨_,hf,by omega,by omega⟩

include ht hw in
private theorem trunc (l j : ℕ) (hl : D0.firstTest hd ≤ l) (hj : 0 < j) (hj' : j ≤ l+1)
    (i : D6.Index d x.t) (hi : i ∈ rowsL (rp)) (hlo : (rp).short i = false)
    (hr : l < (rp).F.R i) (hreg : ¬ small hd x w l i) :
    truncCut ((rp).F.T i) j = truncCut ((D6.graphFrame x s).T (site hd x w i)) j := by
  have hn : D6.weight x w i (D6.book x w i) ≠ 1 := of_decide_eq_false (mem_filter.mp hi).2
  obtain ⟨a,v,ha,hv,hjv⟩ := chosen_slot x w i hn
  have hk : key hd x w i = a := by simp [key,ha]
  have he : D6.center x (D6.site x w a) = v := by
    simp only [D6.center,D6.site,Contact.slot x w hv,Option.getD_some]
  change ¬ dyScale (D6.originalDepth x (D6.center x (D6.site x w (key hd x w i)))) <
    (D0.geometry hd).Cstar * l at hreg
  change D6.short x w L i (D6.book x w i) = false at hlo
  change l < rIdx d (D6.weight x w i (D6.book x w i)) at hr
  change truncCut (D6.cut x w i (D6.book x w i)) j = truncCut
    (D6.forward x (D6.vertex x w (key hd x w i).1)
      (D6.center x (D6.site x w (key hd x w i)))) j
  rw [hk,he] at hreg ⊢
  rw [ha] at hr hn hlo ⊢
  have htree : D6.tree x w a = D6.forward x (D6.vertex x w a.1) v := by
    simp only [D6.tree,hv]
  cases i with
  | inr q => simp only [D6.cut,if_neg hn,htree]
  | inl p =>
    let i : D6.Index d x.t := .inl p
    have hf : D6.fill x w p = some a := by
      simp only [D6.book] at ha
      split at ha
      · contradiction
      · exact ha
    have ha' := Contact.fill_spec x w p
    rw [hf] at ha'
    obtain ⟨hpos,hside⟩ := ha'
    rw [← hpos] at hside
    have hpos' : a.1 = i.st + i.off := hpos
    have ho : i.off ≤ i.len :=
      Nat.le_of_lt_succ (mem_filter.mp (mem_filter.mp hi).1).2.2.2
    have hdeep : D6.shortScale L * (1+i.len) < D6.originalDepth x v := by
      simp only [D6.short,D4.depth,hv,decide_eq_false_iff_not] at hlo
      exact lt_of_not_ge hlo
    obtain ⟨r,hball,hll,hwin⟩ := ball hd x L v l i.len hl (le_of_not_gt hreg) hdeep
    have hno := Contact.no_early hd x w hw ht i hside (by omega) (by omega) hv hball hll hwin
    have hT := forward hd x _ _ (chosen_adj x ht w hw a v hv hjv).1
    simp only [D6.cut,if_neg hn]
    rw [← htree] at hT ⊢
    exact early_cut (by omega) hT.cut hT.bal hj (hj'.trans hr)
      (fun γ hγ hlen => hno γ hγ (by omega))

private theorem change_eq {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (a : V) (pm : V → V → Bool) (l : ℕ) (k : Fin 3) (σ : V → Bool)
    {T U : SCCutsPre.Cut V d} (h : truncCut T l = truncCut U l)
    (h' : truncCut T (l+1) = truncCut U (l+1)) :
    chg3 G d a T [] pm l k σ = chg3 G d a U [] pm l k σ := by
  fin_cases k <;> simp [chg3,treeP,treeU,h,h']

include ht hw in
theorem stable : Stable hd x w L s := by
  intro n o l hl z hz σ
  let i := z.1.1.1
  let b := site hd x w i
  obtain ⟨hi,_,_,hlo⟩ := mem_filter.mp z.1.1.2
  obtain ⟨ha,_,hb,_⟩ := facts hd x w L s ht hw i hi
  have hpm : (rp).F.pm i = (D6.graphFrame x s).pm b := by
    change D6.promote x w s (D6.book x w i) = _
    rw [ha]; rfl
  have he : (rp).F.apre bb i = b.1 := by
    rw [LvRows.apre,if_pos (show (rp).F.y i = [] from rfl)]
    exact hb.symm
  change chg3 x.P.GS d ((rp).F.apre bb i) ((rp).F.T i) [] ((rp).F.pm i) l z.1.2 σ =
    chg3 x.P.GS d b.1 ((D6.graphFrame x s).T b) [] ((D6.graphFrame x s).pm b) l z.1.2 σ
  rw [he,hpm]
  exact change_eq _ _ _ _ _ _
    (trunc hd x w L s ht hw l l hl (by unfold D0.firstTest at hl; omega)
      (Nat.le_succ _) i hi hlo z.2 hz)
    (trunc hd x w L s ht hw l (l+1) hl (Nat.succ_pos _) le_rfl i hi hlo z.2 hz)

end CritFPTAS.CA1V2J.P15.Labels
end
