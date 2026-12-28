import CritFPTAS.CA1V2_P15_Local
import CritFPTAS.CA1V2_P15_Cuts

/-!
# CA-1 v2, P15. Pathwise labels for the D6 graph test

Use separate short and regular labels at every level. Short labels carry
the actual cut of the row. Regular labels keep their graph addresses,
with all graph labels in the relevant balls admitted as witnesses.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P15.Labels
open Finset ConcreteD SCLevels SCLevelsN1518 SC.Phi ReadoutAsm CA2 AH ConcreteD4
open scoped Classical
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

variable {d : ℕ} (hd : 2 ≤ d) (x : Instc d) (w : Word d x.t) (L : Plan d)
    (s : D6.Status x) (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (n o l : ℕ)

local notation "rp" => D6.auxiliary x w L s
local notation "P₀" => D0.geometry hd
local notation "bb" => bbOf x.P w

abbrev Active (n o l : ℕ) :=
  {z : {i // i ∈ winLongRows (rp) n o} × Fin 3 // l < (rp).F.R z.1.1}

def key (i : D6.Index d x.t) :=
  (D6.book x w i).getD (0,⟨0,lt_of_lt_of_le (by decide : 0 < 2) hd⟩)

def site (i : D6.Index d x.t) : D6.Site x := D6.site x w (key hd x w i)

def small (l : ℕ) (i : D6.Index d x.t) :=
  D6.slab x (site hd x w i) < (P₀).Cstar * l

abbrev Short (n o l : ℕ) :=
  {z : Active x w L s n o l // small hd x w l z.1.1.1}

abbrev Full (l : ℕ) := ↥(D6.potential x (P₀) l)

/-- Include all centers within one slab radius of a path neighbour
in that slab, regardless of which departures were actually made. -/
def region (l : ℕ) : Finset (Full hd x l) :=
  univ.filter fun z =>
    let R := D6.slab x z.1.1
    ∃ j, j ≤ x.t ∧ ∃ u, x.P.GS.Adj (bb j) u ∧ SCCutsPre.dyScale (D6.originalDepth x u) = R ∧
      x.P.GS.edist u (D6.center x z.1.1) ≤ (R : ℕ∞)

def pathList (n o l : ℕ) : LabLevel x.V d (Short hd x w L s n o l) where
  lst z := z.1.1.2.val
  slab _ := l
  sh _ := true
  ctr z := (rp).F.x z.1.1.1.1
  aPre z := (rp).F.apre (bb) z.1.1.1.1
  T₁ z := (rowPair (rp).F l (z.1.1.1.1,z.1.1.2)).1
  T₂ z := (rowPair (rp).F l (z.1.1.1.1,z.1.1.2)).2
  sgn z := rowSign z.1.1.2

abbrev Space (n o l : ℕ) := Short hd x w L s n o l ⊕ ↥(region hd x w l)

def levels (n o l : ℕ) : LabLevel x.V d (Space hd x w L s n o l) :=
  Local.combine (pathList hd x w L s n o l) (D6.graphLabels x s P₀ l) (region hd x w l)

include ht hw in
theorem facts (i : D6.Index d x.t) (hi : i ∈ rowsL (rp)) :
    let a := key hd x w i
    let b := site hd x w i
    let u := D6.center x b
    D6.book x w i = some a ∧ a.1 = (rp).F.pos i ∧
      b.1 = bb ((rp).F.pos i) ∧ u = (rp).F.x i ∧ D6.incoming x b ∧ b.2.1 ≠ some u ∧
      (rp).F.R i ≤ D6.originalDepth x u := by
  intro a b u
  have hn : D6.weight x w i (D6.book x w i) ≠ 1 := of_decide_eq_false (mem_filter.mp hi).2
  obtain ⟨a',v,ha',hv,hj⟩ := chosen_slot x w i hn
  have he : a = a' := by simp [a,key,ha']
  subst a'
  have ha : a.1 = (rp).F.pos i := by
    change a.1 = ((D6.book x w i).map Prod.fst).getD i.st
    rw [ha']; rfl
  have hb : b.1 = bb ((rp).F.pos i) := by
    change D6.vertex x w a.1 = _
    rw [D6.vertex_eq x w hw,ha]
  have hs : x.P.slots (D6.vertex x w a.1) (D6.previous x w a.1) a.2 = some v := by
    change (x.P.slots (D6.vertex x w a.1) (D6.previous x w a.1) a.2).bind
      (fun y => if y ∈ x.P.S then some y else none) = _ at hv
    obtain ⟨y,hy,he⟩ := Option.bind_eq_some_iff.mp hv
    split at he
    · cases he
      exact hy
    · contradiction
  have huv : u = v := by
    change (x.P.slots (D6.vertex x w a.1) (D6.previous x w a.1) a.2).getD _ = _
    rw [hs]; rfl
  obtain ⟨hr,htree⟩ := Certs.initial hd x ht w hw L s i hi
  have hadj := (chosen_adj x ht w hw a v hv hj).1
  have heq : u = (rp).F.x i := by
    rw [huv]
    change v = (D6.cut x w i (D6.book x w i)).lab []
    rw [ha'] at hn ⊢
    have hf := (forward hd x _ v hadj).cut.root_lab
    cases i with
    | inr q =>
      simp only [D6.cut,if_neg hn,D6.tree,hv]
      exact hf.symm
    | inl p =>
      have hlt : D6.weight x w (.inl p) (some a) < 1 := by
        apply lt_of_le_of_ne _ hn
        simp only [D6.weight,hv]
        exact min_le_left _ _
      exact (marked_cut hd x w p a v hv hadj hlt).1.cut.root_lab.symm
  refine ⟨ha',ha,hb,heq,?_,huv.symm ▸ (x.P.slot_adj _ _ _ _ hs).2,?_⟩
  · change D6.incoming x (D6.site x w a)
    by_cases h : a.1 = 0
    · simp only [D6.incoming,D6.site,D6.previous,if_pos h]
      rw [h]
      exact SCB25.bareVtx_zero x.P w
    · simp only [D6.incoming,D6.site,D6.previous,if_neg h]
      rw [D6.vertex_eq x w hw]
      have h := (bbOf_isBackbone x.P w hw).1 (a.1-1) (by omega)
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ a.1)] at h
  · rw [heq]
    have hpos := SCCutsPre.V0c_pos hd x.V x.P.GS x.P.GS_degree_le ((rp).F.x i)
    exact Nat.ceil_mono (Real.logb_le_logb_of_le (by exact_mod_cast (show 1 < d by omega) :
      (1:ℝ) < d) (one_div_pos.mpr (hpos.trans_le hr.wlo))
        (one_div_le_one_div_of_le hpos hr.wlo))

include ht hw in
theorem potential (z : Active x w L s n o l) (hz : ¬small hd x w l z.1.1.1) :
    (site hd x w z.1.1.1,z.1.2) ∈ D6.potential x P₀ l := by
  let i := z.1.1.1
  have hi := (mem_filter.mp z.1.1.2).1
  have hr := (Certs.initial hd x ht w hw L s i hi).1
  obtain ⟨_,_,hb,hu,hinc,hprev,hdep⟩ := facts hd x w L s ht hw i hi
  exact mem_filter.mpr ⟨mem_univ _,hinc,by dsimp only; rw [hb,hu]; exact hr.adj,hprev,
    z.2.trans_le hdep,le_of_not_gt hz⟩

include ht hw in
theorem near (z : Active x w L s n o l)
    (y : Full hd x l) (hR : D6.slab x y.1.1 = D6.slab x (site hd x w z.1.1.1))
    (he : x.P.GS.edist (D6.center x (site hd x w z.1.1.1)) (D6.center x y.1.1) ≤
      (D6.slab x (site hd x w z.1.1.1) : ℕ∞)) :
    y ∈ region hd x w l := by
  let i := z.1.1.1
  have hi := (mem_filter.mp z.1.1.2).1
  have hr := (Certs.initial hd x ht w hw L s i hi).1
  obtain ⟨_,_,_,hu,_⟩ := facts hd x w L s ht hw i hi
  exact mem_filter.mpr ⟨mem_univ _,_,hr.pos_le,_,hu.symm ▸ hr.adj,hR.symm,hR.symm ▸ he⟩

def regKey (z : Active x w L s n o l) (hz : ¬small hd x w l z.1.1.1) :
    ↥(region hd x w l) :=
  ⟨⟨_,potential hd x w L s ht hw n o l z hz⟩,
    near hd x w L s ht hw n o l z _ rfl (by simp)⟩

def assign (z : Active x w L s n o l) : Space hd x w L s n o l :=
  if hz : small hd x w l z.1.1.1 then .inl ⟨z,hz⟩
  else .inr (regKey hd x w L s ht hw n o l z hz)


def Sound : Prop :=
  ∀ n o l, D0.firstTest hd ≤ l →
    LabLevelOK x.P.GS d P₀ (D0.walkLen hd) l (zN5 x.P.GS d (bbList bb x.t))
      (levels hd x w L s n o l)

/-- On regular slabs the two relevant truncations are determined by
the site. Only their signed changes are needed in the record. -/
def Stable : Prop :=
  ∀ n o l, D0.firstTest hd ≤ l → ∀ z : Active x w L s n o l,
    ¬ small hd x w l z.1.1.1 → ∀ σ,
    rowS x.P.GS bb (rp).F l (z.1.1.1,z.1.2) σ =
      rowS x.P.GS (fun _ => (site hd x w z.1.1.1).1) (D6.graphFrame x s)
        l (site hd x w z.1.1.1,z.1.2) σ

include ht hw in
theorem changes (hst : Stable hd x w L s) (hl : D0.firstTest hd ≤ l)
    (z : Active x w L s n o l) (σ : x.V → Bool) :
    rowS x.P.GS bb (rp).F l (z.1.1.1,z.1.2) σ =
      (levels hd x w L s n o l).S x.P.GS (assign hd x w L s ht hw n o l z) σ := by
  unfold assign
  split
  · rw [rowS_eq]; rfl
  · rename_i h
    rw [hst n o l hl z h σ,rowS_eq]
    rfl

include ht hw in
theorem pivot (z : Active x w L s n o l) :
    (levels hd x w L s n o l).aPre (assign hd x w L s ht hw n o l z) =
      bb ((rp).F.pos z.1.1.1) := by
  unfold assign
  split
  · rfl
  · exact (facts hd x w L s ht hw _ (mem_filter.mp z.1.1.2).1).2.2.1

include ht hw in
theorem multiplicity (α : Space hd x w L s n o l) :
    (univ.filter (fun z : Active x w L s n o l =>
      assign hd x w L s ht hw n o l z = α)).card ≤ D0.labMult d := by
  let f (z : Active x w L s n o l) := (role z.1.1.1,z.1.2)
  let U := univ.filter (fun z : Active x w L s n o l => assign hd x w L s ht hw n o l z = α)
  have hi : Set.InjOn f ↑U := by
    intro z hz y hy he
    obtain ⟨iz,hn,ho,_⟩ := mem_filter.mp z.1.1.2
    obtain ⟨iy,hn',ho',_⟩ := mem_filter.mp y.1.1.2
    have hp := pivot hd x w L s ht hw n o l
    have hpos := (bbOf_isBackbone x.P w hw).2 _ _
      (Certs.initial hd x ht w hw L s _ iz).1.pos_le
      (Certs.initial hd x ht w hw L s _ iy).1.pos_le
      (by rw [← hp z,← hp y,(mem_filter.mp hz).2,(mem_filter.mp hy).2])
    rw [book_pos x w s L _ iz,book_pos x w s L _ iy] at hpos
    exact Subtype.ext (Prod.ext
      (Subtype.ext (role_inj _ _ (by omega) (hn.trans hn'.symm) (ho.trans ho'.symm)
        (Prod.mk.inj he).1)) (Prod.mk.inj he).2)
  have hc : U.card ≤ (D0.roles d + d) * 3 := by
    simpa using (card_le_card_of_injOn f (fun _ _ => mem_univ _) hi)
  apply hc.trans
  unfold D0.labMult D0.copies
  nlinarith [Nat.zero_le (d * D0.roles d)]

-- The two-cut spin locality argument of ConcreteCA1S2RowsLabels.
private theorem cut_on_S {a u : x.V} {T : SCCutsPre.Cut x.V d}
    (hadj : x.P.GS.Adj a u) (h : IsCutOrPin x.P.GS d u a T) (σ : x.V → Bool) :
    fcCut x.P.GS d a T σ = fcCut x.P.GS d a T (restrictS4 x.P.S σ) := by
  apply SCLevels.N.tree_fcCut_congr
  intro z hz
  obtain ⟨γ,hγ,rfl⟩ := mem_image.mp hz
  have hm : T.lab γ ∈ x.P.S := by
    rcases h with h | ⟨_,hp,hroot⟩
    · by_cases hnil : γ = []
      · rw [hnil,h.root_lab]
        exact hadj.2.2
      · exact (h.adj _ (mem_union_right _ hγ) hnil).2.2
    · rw [hp,mem_singleton] at hγ
      rw [hγ,hroot]
      exact hadj.2.2
  simp [restrictS4,hm]

private theorem on_S (hok : Sound hd x w L s) (hl : D0.firstTest hd ≤ l)
    (α : Space hd x w L s n o l) (σ : x.V → Bool) :
    let M := levels hd x w L s n o l
    M.S x.P.GS α σ = M.S x.P.GS α (restrictS4 x.P.S σ) := by
  intro M
  have ht := (hok n o l hl).2.2.2.1 α
  unfold LabLevel.S nestS
  rw [cut_on_S x ht.1 ht.2.1 σ,cut_on_S x ht.1 (Or.inl ht.2.2.1) σ]

theorem restrict (hok : Sound hd x w L s) (hl : D0.firstTest hd ≤ l)
    (α : Space hd x w L s n o l) (a : ℝ) (σ : x.V → Bool) :
    let M := levels hd x w L s n o l
    isRetained (M.prox x.P.GS (P₀).K0 l) (M.mR (P₀).c0 l) a (M.S x.P.GS) α σ ↔
      isRetained (M.prox x.P.GS (P₀).K0 l) (M.mR (P₀).c0 l) a (M.S x.P.GS) α
        (restrictS4 x.P.S σ) := by
  intro M
  have he := on_S hd x w L s n o l hok hl
  have hm : markedSet a (M.S x.P.GS) σ = markedSet a (M.S x.P.GS) (restrictS4 x.P.S σ) := by
    ext β
    unfold markedSet
    rw [mem_filter,mem_filter,isMark,isMark,he β σ]
  unfold isRetained isMark
  rw [hm,he α σ]

end CritFPTAS.CA1V2J.P15.Labels
end
