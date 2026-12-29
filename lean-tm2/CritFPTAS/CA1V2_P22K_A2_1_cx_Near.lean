import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P15_Window
import CritFPTAS.CA1V2_P22K_A2_1_cx_Rows
import CritFPTAS.SCLevelsN_n6_col
import CritFPTAS.SCShortN_witness_cap

/-!
# Side contacts in the N2 window

The midpoint construction for P15 supplies a simple alternative path.
The two paths fit in one ball, so a shallow comparison forces a cycle
unless there is already a permanent obstacle.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A2.CX
open Finset AH AH.N ReadoutAsm CA2 SC.Phi ConcreteD SCLevels SCCutsPre Walks
open private SCLevels.N.eq_of_nodup_chain_in_acyclic from CritFPTAS.SCLevelsN_n6_col
open private SCShort.bbSeg_spec SCShort.listToWalk SCShort.listToWalk_support
  SCShort.listToWalk_length SCShort.edist_le_length_of_mem_support SCShort.aOf_le
  from CritFPTAS.SCShortN_witness_cap
open private P7.success_trace from CritFPTAS.CA1V2_P7_Window
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

variable {d : ℕ} {x : Instc d} {w : Word d x.t} {i : D6.Index d x.t}
  {a c : D6.Label d} {z y : x.V}

section Paths
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {j k u v a b : V} {A B N : List V} {R : ℕ}

theorem path_ball (h : A ∈ pl G u v) (hu : G.Adj j u) (hl : A.length ≤ R) :
    ∀ t ∈ A, t ∈ Geo3.ballLv G j R := by
  obtain ⟨hh,ht,_,hc⟩ := mem_pl.mp h
  have hne : A ≠ [] := by rintro rfl; contradiction
  let p := SCShort.listToWalk A ⟨hne,hc⟩ hh ht
  have hs : p.support = A := SCShort.listToWalk_support ..
  have hp : p.length = A.length-1 := SCShort.listToWalk_length ..
  intro t hmem
  have hle := SCShort.edist_le_length_of_mem_support p t (hs.symm ▸ hmem)
  refine (G.edist_triangle (u := j) (v := u) (w := t)).trans ?_
  rw [SimpleGraph.edist_eq_one_iff_adj.mpr hu]
  refine (add_le_add_right hle 1).trans ?_
  rw [hp,← Nat.cast_one (R := ℕ∞),← Nat.cast_add]
  exact ENat.natCast_le_natCast.mpr (by have := List.length_pos_of_ne_nil hne; omega)

theorem path_cons (h : A ∈ pl G u v) (hu : G.Adj j u) (hn : j ∉ A) :
    j :: A ∈ pl G j v := by
  obtain ⟨hh,ht,hd,hc⟩ := mem_pl.mp h
  cases A with
  | nil => contradiction
  | cons y s =>
    cases hh
    exact mem_pl.mpr ⟨rfl,ht,List.nodup_cons.mpr ⟨hn,hd⟩,List.isChain_cons_cons.mpr ⟨hu,hc⟩⟩

theorem path_snoc (h : A ∈ pl G u v) (hv : G.Adj v j) (hn : j ∉ A) :
    A ++ [j] ∈ pl G u j := by
  simpa using pl_reverse (path_cons (pl_reverse h) hv.symm (by simpa using hn))

theorem cycle_of_join (ha : A ∈ pl G u v) (hb : B ∈ pl G a b)
    (hge : G.dist u v = A.length - 1) (hba : B.length ≤ A.length)
    (he : v = a ∨ G.Adj v a) (hA : j ∉ A) (hB : k ∉ B) (hN : N[1]? = some j)
    (hM : k ∈ N) (hl : 3 ≤ N.length) (hn : N ∈ pl G u b) (hj : G.Adj j u)
    (hr : N.length ≤ R) (hs : 2 * A.length ≤ R) :
    ¬ (G.induce (Geo3.ballLv G j R)).IsAcyclic := by
  obtain ⟨π,hπ,hne,hmid,_⟩ := P15.Contact.join ha hb hge hba he hA hB hN hM hl
  have hπl : π.length ≤ R := by unfold P15.Contact.mid at hmid; omega
  have hp := path_ball hπ hj hπl
  have hn' := path_ball hn hj hr
  obtain ⟨h₁,h₂,h₃,h₄⟩ := mem_pl.mp hπ
  obtain ⟨h₅,h₆,h₇,h₈⟩ := mem_pl.mp hn
  intro hac
  exact hne (SCLevels.N.eq_of_nodup_chain_in_acyclic hac
    (by rintro rfl; contradiction) (by rintro rfl; contradiction)
    h₃ h₇ h₄ h₈ hp hn' (h₁.trans h₅.symm) (h₂.trans h₆.symm))

end Paths

/-- No identification with any pivot of the backbone. -/
def Clean (x : Instc d) (w : Word d x.t) (j : ℕ) : Prop :=
  ∀ k ≤ x.t, ¬ identP x.P.GS (D6.vertex x w) j k

structure Branch (x : Instc d) (w : Word d x.t) (a : D6.Label d) (z : x.V) : Prop where
  le : a.1 ≤ x.t
  adj : x.P.GS.Adj (D6.vertex x w a.1) z
  fresh : ∀ j ≤ x.t, z ≠ D6.vertex x w j
  cut : IsCut x.P.GS d z (some (D6.vertex x w a.1)) (D6.tree x w a)
  geod : IsGeod d x.P.GS z (D6.tree x w a)
  clean : Clean x w a.1
  root : D4.slotRoot x w a.1 a.2 = some z

theorem branch (hd : 2 ≤ d) (hw : x.P.live w) (ht : 1 ≤ x.t) (hj : a.1 ≤ x.t)
    (ha : a.2 ∈ D6.sides x w a.1) (hz : D4.slotRoot x w a.1 a.2 = some z)
    (hc : Clean x w a.1) : Branch x w a z := by
  classical
  have hv := x.P.sdl_bareLive_of_live w hw
  have ht' := P15.Contact.side_tree x w hv ht (a := a) ha hz hd
  have hadj := P15.chosen_adj x ht w hv a z hz hj
  refine ⟨hj,hadj.1,?_,by rw [D6.vertex_eq x w hv]; exact ht'.1,ht'.2,hc,hz⟩
  intro l hl he
  by_cases hh : l = a.1
  · exact hadj.1.ne (by rw [← hh]; exact he.symm)
  by_cases hp : l = a.1-1 ∧ 1 ≤ a.1
  · exact hadj.2 hp.2 (hp.1 ▸ he)
  by_cases hn : l = a.1+1
  · obtain ⟨u,hu,_,hno⟩ := (mem_filter.mp ha).2.2.2
    rw [hz] at hu
    cases hu
    apply hno
    rw [P7.success_trace x w hv _ (by omega),he,hn]
  exact hc l hl ⟨Ne.symm hh,.inl ⟨by omega,he ▸ hadj.1⟩⟩

theorem Branch.distinct (ha : Branch x w a z) (hc : Branch x w c y) (hne : c ≠ a) : y ≠ z := by
  intro h
  subst y
  by_cases he : a.1 = c.1
  · exact hne (P15.Contact.slot_inj x w c a hc.root ha.root he.symm)
  refine ha.clean c.1 hc.le ⟨he,.inr ⟨z,ha.adj,hc.adj,?_⟩⟩
  rintro (⟨h,e⟩|⟨h,e⟩)
  · exact ha.fresh _ (by have := hc.le; omega) e
  · exact ha.fresh _ (by have := ha.le; omega) e

theorem Branch.off (ha : Branch x w a z) {j k : ℕ} (hj : j ≤ x.t) (hk : k ≤ x.t) :
    z ∉ SCShort.bbSeg (D6.vertex x w) j k := by
  intro h
  unfold SCShort.bbSeg at h
  split at h <;> obtain ⟨l,hl,he⟩ := List.mem_map.mp h <;>
    rw [List.mem_range] at hl <;> exact ha.fresh _ (by omega) he.symm

theorem backbone (hw : x.P.live w) : IsBackbone x.P.GS (D6.vertex x w) x.t := by
  have hv := x.P.sdl_bareLive_of_live w hw
  rw [D6.vertex_eq x w hv]
  exact (ConcreteD.N.bb_backbone_proof x.P w hv).1

theorem Branch.base (ha : Branch x w a z) (hw : x.P.live w) {k : ℕ} (hk : k ≤ x.t) :
    z :: SCShort.bbSeg (D6.vertex x w) a.1 k ∈ pl x.P.GS z (D6.vertex x w k) := by
  obtain ⟨hh,hnd,hhd,hlt,_⟩ := SCShort.bbSeg_spec x.P.GS (backbone hw) ha.le hk
  exact path_cons (mem_pl.mpr ⟨hhd,hlt,hnd,hh.2⟩) ha.adj.symm (ha.off ha.le hk)


theorem Branch.meet (ha : Branch x w a z) (hc : Branch x w c y) (hne : c ≠ a)
    (hw : x.P.live w) {γ δ : Wd d} (hγ : γ ∈ (D6.tree x w a).S)
    (hδ : δ ∈ (D6.tree x w c).S) (hle : δ.length ≤ γ.length)
    (he : (D6.tree x w a).lab γ = (D6.tree x w c).lab δ ∨
      x.P.GS.Adj ((D6.tree x w a).lab γ) ((D6.tree x w c).lab δ))
    {R : ℕ} (hl : 2 * (γ.length + 1) ≤ R)
    (h₁ : a.1 + 3 ≤ c.1 + R) (h₂ : c.1 + 3 ≤ a.1 + R) :
    ¬ (x.P.GS.induce (Geo3.ballLv x.P.GS (D6.vertex x w a.1) R)).IsAcyclic := by
  let B := SCShort.bbSeg (D6.vertex x w) a.1 c.1
  obtain ⟨_,_,hh,ht,hlen⟩ := SCShort.bbSeg_spec x.P.GS (backbone hw) ha.le hc.le
  have hn : y ∉ z :: B :=
    List.not_mem_cons_of_ne_of_not_mem (ha.distinct hc hne) (hc.off ha.le hc.le)
  have hp := path_snoc (ha.base hw hc.le) hc.adj hn
  obtain ⟨hpa,hna⟩ := P15.Contact.arm (P := x.P) ha.cut hγ
  obtain ⟨hpc,hnc⟩ := P15.Contact.arm (P := x.P) hc.cut hδ
  refine cycle_of_join hpa (pl_reverse hpc) ?_ ?_ he hna
    (fun h => hnc (List.mem_reverse.mp h)) ?_ ?_ ?_ hp ha.adj ?_ ?_
  · rw [length_route,Nat.add_sub_cancel]
    exact ha.geod γ (mem_union_left _ hγ)
  · rw [List.length_reverse,length_route,length_route]; omega
  · rw [List.getElem?_append_left (by simp only [List.length_cons,hlen]; omega)]
    exact (List.head?_eq_getElem?.symm.trans hh)
  · exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_of_getLast? ht))
  · simp only [List.length_append,List.length_cons,hlen,List.length_nil]; omega
  · simp only [List.length_append,List.length_cons,hlen,List.length_nil]; split <;> omega
  · rw [length_route]; exact hl

theorem Branch.protected (ha : Branch x w a z) (hw : x.P.live w)
    {γ : Wd d} (hγ : γ ∈ (D6.tree x w a).S) {k : ℕ} (hk : k ≤ x.t)
    (he : (D6.tree x w a).lab γ = D6.vertex x w k)
    {R : ℕ} (hl : 2 * (γ.length + 1) ≤ R)
    (h₁ : a.1 + 2 ≤ k + R) (h₂ : k + 2 ≤ a.1 + R) :
    ¬ (x.P.GS.induce (Geo3.ballLv x.P.GS (D6.vertex x w a.1) R)).IsAcyclic := by
  obtain ⟨_,_,hh,_,hlen⟩ := SCShort.bbSeg_spec x.P.GS (backbone hw) ha.le hk
  obtain ⟨hpa,hna⟩ := P15.Contact.arm (P := x.P) ha.cut hγ
  have hn : D6.vertex x w a.1 ≠ D6.vertex x w k := fun e =>
    ha.cut.pre_out _ rfl _ hγ (he.trans e.symm)
  have hne : a.1 ≠ k := fun e => hn (congrArg _ e)
  have hp : [D6.vertex x w k] ∈ pl x.P.GS (D6.vertex x w k) (D6.vertex x w k) := by
    simp [mem_pl]
  refine cycle_of_join hpa hp ?_ ?_ (.inl he) hna (by simpa using hn :
    D6.vertex x w a.1 ∉ [D6.vertex x w k]) ?_ ?_ ?_ (ha.base hw hk) ha.adj ?_ ?_
  · rw [length_route,Nat.add_sub_cancel]
    exact ha.geod γ (mem_union_left _ hγ)
  · simp [length_route]
  · exact List.head?_eq_getElem?.symm.trans hh
  · exact List.mem_cons_of_mem _ (List.mem_of_mem_head? hh)
  · simp only [List.length_cons,hlen]; split <;> omega
  · simp only [List.length_cons,hlen]; split <;> omega
  · rw [length_route]; exact hl

theorem comparison_cap (hd : 2 ≤ d) (hw : x.P.live w) (ht : 1 ≤ x.t)
    (ha : Branch x w a z) (hal : i.st ≤ a.1) (har : a.1 < i.st + i.len)
    (hit : i.st + i.len ≤ x.t + 1)
    (hclean : ∀ k, i.st ≤ k → k < i.st+i.len → Clean x w k)
    {γ : Wd d} (hγ : γ ∈ (D6.tree x w a).S) (hsh : γ.length < i.len + 10)
    (hcomp : D6.comparisons x w i a γ ≠ 0) {R : ℕ} (hr : 2*i.len + 22 ≤ R) :
    Geo3.aPlus x.P.GS (D6.vertex x w) x.t a.1 ≤ (R : ℕ∞) := by
  classical
  refine SCShort.aOf_le (by omega) (.inl ?_)
  dsimp only [D6.comparisons] at hcomp
  split at hcomp
  · rename_i hm
    obtain ⟨k,hk,he⟩ := mem_image.mp hm
    obtain ⟨hk,hkt⟩ := mem_filter.mp hk
    have := mem_Icc.mp hk
    exact ha.protected hw hγ hkt he.symm (by omega) (by omega) (by omega)
  · rw [Nat.add_zero] at hcomp
    obtain ⟨c,hc,hn⟩ := exists_ne_zero_of_sum_ne_zero hcomp
    obtain ⟨hne,hcm⟩ := mem_erase.mp hc
    obtain ⟨hidx,hside⟩ := mem_filter.mp hcm
    have hidx' := mem_Ico.mp (mem_product.mp hidx).1
    obtain ⟨y,hy,_⟩ := (mem_filter.mp hside).2.2.2
    have hb := branch (a := c) hd hw ht (by omega) hside hy
      (hclean _ hidx'.1 hidx'.2)
    obtain ⟨δ,hδ⟩ := card_pos.mp (Nat.pos_of_ne_zero hn)
    obtain ⟨hδ,hle,he⟩ := mem_filter.mp hδ
    rw [insert_eq_of_mem hb.cut.root_mem] at hδ
    exact ha.meet hb hne hw hγ hδ hle he (by omega) (by omega) (by omega)

end CritFPTAS.CA1V2J.P22.K.A2.CX
end
