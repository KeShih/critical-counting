import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P21_Extraction
import CritFPTAS.CA1V2_P21_Length
import CritFPTAS.CA1V2_P21_Marks

/-!
# P21. The actual numerical fibre of a cut

No alternative is selected by its projected name alone. The local
branch of the decorated cut supplies a particular D9 list occurrence.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P21.Fibre
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words D4 Transport Transport.Triple
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
variable {d m : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
  {U V : List (Block d)} {B : Block d}

theorem fits (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (u : Separate L p x w U B V) (n : Name L p x)
    (he : D7.project (D6.Grid L p x) u.2.val.mid = n.val)
    (hz : u.2.val.mid.cost ≤ H p x)
    (hv : u.2.val.mid.recd.base.ProvOK L.block.toV1) :
    D9.fits L p x n u.2.val.mid := by
  let I := u.2.val.mid
  have h := u.2.property
  have hi : I.recd.base.implicitShape = true := h.2.1.2.1
  have hn := ne_wall_of_implicitShape hi
  have hw : WF4 L.block x.t I.recd := (h.2.1.1.1 _ (by simp [I,Triple.all])).1
  have hs : I.hist = restrictTo L.block.g p.R (Path.replayAt L p x ∅ u.1.2.val) B := h.1.2.1
  obtain ⟨hf,hl,hk,_,hc,hu⟩ := Extraction.shape (c := [I]) h.2.2.2 List.mem_cons_self hs
  have hp := Marks.centered hd hr hg (hk ▸ hn : D4.kind B.terminal ≠ .wall) u.1.2
  have hd' := D9.iv_data L p x n
  have hkey : n.val.key = I.recd.key (D6.Grid L p x) := congrArg D7.Numerical.key he.symm
  have hkind : n.val.key.kind = I.recd.base.nk := congrArg NameKey.kind hkey
  have ht : (D7.scheduled L p x n).times = I.recd.base.pad L.block.toV1 := by
    change (iv L p x n).times = _
    rw [SchedInterval.times,hd'.1,hd'.2.1,hkey]
    exact (IRec2.pad_eq_key (D6.Grid L p x) I.recd (hw.2.1.resolve_right hn)).symm
  refine ⟨hi,hz,he,?_,?_,?_,?_,?_⟩
  · obtain ⟨_,_,_,_,hf'⟩ := hv
    change I.intrinsic.1 + I.intrinsic.2.1 + I.intrinsic.2.2 = _
    rw [hu,hkey]
    exact hf'.1
  · change (iv L p x n).len ≤ I.cost
    rw [hd'.2.1,hkey,hc,IRec.cost,if_neg hn]
    change I.recd.base.padLen L.block.toV1 ≤ _
    simp only [IRec.padLen,IRec.padStart,IRec.pad,padIv,Nat.card_Icc]
    omega
  · change ∀ k ∈ I.hist.src.centered, k.val ∈ (D7.scheduled L p x n).times
    rw [hs,ht]
    intro k hmem
    have h₁ := of_decide_eq_true (mem_filter.mp hmem).2
    change k.val ∈ padIv L.block.g _ _
    simp only [padIv,mem_Icc,ell0]
    omega
  · rw [hkind,IRec.nk,hk]
    change _ → I.hist.src.centered.Nonempty
    rw [hs]
    intro hv'
    apply hp.1
    split at hv' <;> first | assumption | contradiction
  · change (iv L p x n).cls = true → I.hist.src.centered = ∅
    rw [hd'.2.2.2,hkind,IRec.nk,hk,hs]
    intro hv'
    obtain ⟨_,hD⟩ := of_decide_eq_true hv'
    apply hp.2
    split at hD <;> first | assumption | contradiction

theorem local_mem (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (u : Separate L p x w U B V) (n : Name L p x)
    (he : D7.project (D6.Grid L p x) u.2.val.mid = n.val)
    (hz : u.2.val.mid.cost ≤ H p x)
    (hv : u.2.val.mid.recd.base.ProvOK L.block.toV1) :
    (u.1.2.val,u.2.val.mid) ∈ Occurrence.localPositions L p x n :=
  (Occurrence.local_mem L p x n).mpr ⟨(Occurrence.isolated_mem L p x).mp
    (Extraction.local_single u),fits hd hr hg u n he hz hv⟩

section Projection
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)

theorem admitted (hx : OK (L₀).K ε p x) {w : Word d x.t} (hw : x.P.live w)
    (i : Joint L₀ p x w U B V) (u : Separate L₀ p x w U B V)
    (hm : u.2.val = i.2.val.move (Path.replayAt L₀ p x (permanents x.P w) u.1.1.val)
      (Path.replayAt L₀ p x ∅ u.1.2.val))
    (hz : D8.zGrade i.2.val.all ≤ H p x) :
    ∃ n : Name L₀ p x, D7.project (D6.Grid L₀ p x) i.2.val.mid = n.val ∧
      (u.1.2.val,u.2.val.mid) ∈ Occurrence.localPositions L₀ p x n := by
  classical
  have hg : 2 ≤ (L₀).block.g := (show 2 ≤ 6 by decide).trans (le_max_left _ _)
  have hi := Extraction.joint_placed hd hx.1 hg i
  have hc : i.2.val.all ∈ D8.placements L₀ p x w := by
    rw [← Occurrence.placed_map]
    exact List.mem_map_of_mem hi
  have hmid : i.2.val.mid ∈ i.2.val.all := by simp [Triple.all]
  have hv := (i.2.property.2.1.1.1 _ hmid).1
  have hI := i.2.property.2.1.2.1
  have hn := ne_wall_of_implicitShape hI
  have hp := placement_provenance hd Q ε h p x hx hw hc hmid hn
  have hcost : i.2.val.mid.cost = i.2.val.mid.recd.base.cost (L₀).block.toV1 :=
    (Extraction.shape i.2.property.2.2 hmid i.2.property.1.2.1).2.2.2.2.1
  have hz' : i.2.val.mid.cost ≤ H p x :=
    le_trans (List.le_sum_of_mem (List.mem_map_of_mem hmid)) hz
  have hl := placement_legal hd Q ε h p x hx hw hc hmid hv hn (hcost ▸ hz')
  have hpart : i.2.val.mid ∈ parts L₀ p x := mem_biUnion.mpr
    ⟨w,mem_univ _,List.mem_toFinset.mpr (List.mem_flatten.mpr
      ⟨_,(List.mem_filter.mp hc).1,hmid⟩)⟩
  let n : Name L₀ p x := ⟨D7.project (D6.Grid L₀ p x) i.2.val.mid,
    (D7.mem_names L₀ p x _).mpr ⟨⟨_,mem_filter.mpr ⟨hpart,hI,hz'⟩,rfl⟩,hl⟩⟩
  refine ⟨n,rfl,local_mem hd hx.1 hg u n ?_ ?_ ?_⟩
  · rw [hm]
    rfl
  · rw [hm]
    exact hz'
  · rw [hm]
    exact hp

end Projection
end CritFPTAS.CA1V2J.P21.Fibre
end
