import CritFPTAS.CA1V2_P15_Pairs
import CritFPTAS.CA1V2_P15_Labels
import CritFPTAS.CA1V2_P15_Geo

/-!
# CA-1 v2, P15. Geometry of the combined lists

The active rows pay the short classes directly. In a regular class
there are at most d+1 issuing pivots at a center, and at most d+2
choices of predecessor at each pivot. The list index fixes the change.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P15.Labels
open Finset ConcreteD SCLevels SCLevelsN1518 SC.Phi ReadoutAsm CA2 AH
open SCCutsPre (V0c dyScale)
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {d : ℕ} (hd : 2 ≤ d) (x : Instc d) (w : Word d x.t) (L : Plan d)
    (s : D6.Status x) (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (n o l : ℕ)

local notation "rp" => D6.auxiliary x w L s
local notation "P₀" => D0.geometry hd
local notation "bb" => bbOf x.P w
local notation "M₀" => levels hd x w L s n o l
local notation "Z₀" => zN5 x.P.GS d (bbList bb x.t)
local notation "rc" => Certs.certRows hd D0.initialCap

private theorem reg_count (j : ℕ) (T : Finset ↥(region hd x w l)) (u : x.V)
    (hj : ∀ a ∈ T, a.1.1.2.val = j)
    (hu : ∀ a ∈ T, D6.center x a.1.1.1 = u) :
    T.card ≤ (d+1) * D0.labMult d := by
  let f (a : ↥(region hd x w l)) := a.1.1.1.1
  apply le_trans _ (Nat.mul_le_mul_right _ (x.P.GS_degree_le u))
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  apply Geo.by_fibers T _ f
  · intro a ha
    rw [SimpleGraph.mem_neighborFinset,← hu a ha]
    exact (mem_filter.mp a.1.2).2.2.1.symm
  intro y _
  let I := insert none ((x.P.GS.neighborFinset y).image some)
  let F := T.filter (fun a => f a = y)
  have hmap : ∀ a ∈ F, a.1.1.1.2 ∈ I ×ˢ (univ : Finset (Fin d)) := by
    intro a ha
    refine mem_product.mpr ⟨?_,mem_univ _⟩
    have h : D6.incoming x a.1.1.1 := (mem_filter.mp a.1.2).2.1
    unfold D6.incoming at h
    cases he : a.1.1.1.2.1 with
    | none => exact mem_insert_self _ _
    | some z =>
      rw [he] at h
      refine mem_insert_of_mem (mem_image.mpr ⟨z,?_,rfl⟩)
      rw [SimpleGraph.mem_neighborFinset,← (mem_filter.mp ha).2]
      exact SimpleGraph.Adj.symm h
  have hi : Set.InjOn (fun a : ↥(region hd x w l) => a.1.1.1.2) ↑F := by
    intro a ha b hb he
    obtain ⟨ha,hay⟩ := mem_filter.mp ha
    obtain ⟨hb,hby⟩ := mem_filter.mp hb
    exact Subtype.ext (Subtype.ext (Prod.ext (Prod.ext (hay.trans hby.symm) he)
      (Fin.ext ((hj a ha).trans (hj b hb).symm))))
  apply (card_le_card_of_injOn _ hmap hi).trans
  rw [card_product,card_univ,Fintype.card_fin]
  have hI : I.card ≤ d+2 := by
    apply (card_insert_le ..).trans
    apply Nat.add_le_add_right
    exact card_image_le.trans ((SimpleGraph.card_neighborFinset_eq_degree ..).le.trans
      (x.P.GS_degree_le y))
  apply (Nat.mul_le_mul_right _ hI).trans
  unfold D0.labMult D0.copies D0.roles
  nlinarith

private theorem reg_slab (hl : D0.firstTest hd ≤ l) (j R : ℕ) (T : Finset ↥(region hd x w l))
    (hj : ∀ a ∈ T, a.1.1.2.val = j)
    (hR : ∀ a ∈ T, D6.slab x a.1.1.1 = R) :
    (T.card : ℝ) ≤ (P₀).Ccnt * Real.exp ((P₀).bcnt * R) * Z₀ := by
  let C := (D0.comparison hd).choose
  let M := D0.labMult d
  let E := Real.exp ((P₀).bcnt * R)
  have hc : 0 ≤ C := zero_le_one.trans (D0.comparison hd).choose_spec.1
  have hz : 0 ≤ Z₀ := zero_le_one.trans (zN5_ge_one x.P.GS hd x.P.GS_degree_le _)
  have hp : 0 ≤ E := (Real.exp_pos _).le
  have hc' : C * M ≤ (P₀).Ccnt :=
    mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one))
      (Nat.cast_nonneg _)
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc' hp) hz)
  rcases T.eq_empty_or_nonempty with he | ⟨a,ha⟩
  · rw [he,card_empty,Nat.cast_zero]; positivity
  have hr : 20 ≤ R := by
    have hle : (P₀).Cstar * l ≤ D6.slab x a.1.1.1 := (mem_filter.mp a.1.2).2.2.2.2.2
    rw [hR a ha] at hle
    have hb : 1 ≤ (P₀).Cstar := (D0.geometry_ok hd).2.2.2.2.2.2.2.2.2.1
    exact (show 20 ≤ l by unfold D0.firstTest at hl; omega).trans
      ((Nat.le_mul_of_pos_left l hb).trans hle)
  let B := (d+1) * (3*d^R) * ((d+1)*M)
  have hcard : T.card ≤ (Geo.origin x w R).card * B := by
    unfold B
    rw [← Nat.mul_assoc]
    apply le_trans _ (Nat.mul_le_mul_right _ (Geo.reach_card hd x w R))
    apply Geo.by_fibers T _ (fun z => D6.center x z.1.1.1)
    · intro z hz
      obtain ⟨i,hi,u,hu,hv,he⟩ := (mem_filter.mp z.2).2
      rw [hR z hz] at hv he
      exact mem_biUnion.mpr ⟨bb i,mem_filter.mpr ⟨List.mem_toFinset.mpr
        (List.mem_map.mpr ⟨i,List.mem_range.mpr (Nat.lt_succ_of_le hi),rfl⟩),u,hu,hv⟩,
        mem_biUnion.mpr ⟨u,(SimpleGraph.mem_neighborFinset ..).mpr hu,SCArms.N.geo_cnt_mem_ball.mpr he⟩⟩
    · intro u _
      exact reg_count hd x w l j _ u (fun b hb => hj b (mem_filter.mp hb).1)
        (fun _ hb => (mem_filter.mp hb).2)
  apply (Nat.cast_le.mpr hcard).trans
  rw [Nat.cast_mul]
  apply (mul_le_mul_of_nonneg_right (Geo.origin_card hd x w R) (Nat.cast_nonneg B)).trans
  have hcost : (d : ℝ) ^ (2*R) * B ≤ E * M := Geo.cost hd R hr
  calc
    _ = C * Z₀ * ((d : ℝ) ^ (2*R) * B) := by unfold C; ring
    _ ≤ C * Z₀ * (E * M) := mul_le_mul_of_nonneg_left hcost (mul_nonneg hc hz)
    _ = _ := by ring

private theorem single_class (T : Finset (Space hd x w L s n o l)) (b : Bool)
    (hb : ∀ z ∈ T, (M₀).sh z = b) :
    (b = true ∧ T.card ≤ (T.toLeft.image Subtype.val).card) ∨
    (b = false ∧ T.card ≤ T.toRight.card) := by
  cases b with
  | true =>
    left
    refine ⟨rfl,?_⟩
    rw [card_image_of_injective _ Subtype.val_injective]
    apply le_trans _ (card_image_le (s := T.toLeft) (f := (Sum.inl : _ → Space hd x w L s n o l)))
    apply card_le_card
    rintro (z | z) hz
    · exact mem_image.mpr ⟨z,mem_toLeft.mpr hz,rfl⟩
    · exact (Bool.false_ne_true (hb _ hz)).elim
  | false =>
    right
    refine ⟨rfl,?_⟩
    apply le_trans _ (card_image_le (s := T.toRight) (f := (Sum.inr : _ → Space hd x w L s n o l)))
    apply card_le_card
    rintro (z | z) hz
    · exact ((by decide : true ≠ false) (hb _ hz)).elim
    · exact mem_image.mpr ⟨z,mem_toRight.mpr hz,rfl⟩


private theorem win (v : ℕ → x.V) (N : ℕ) (hv : IsBackbone x.P.GS v N)
    {ι : Type} (F : LvRows x.V d ι) (i : ι)
    (hi : RowOK x.P.GS d v N 4 (SCCutsPre.p1 hd).choose 3 1 F i)
    (hl : D0.firstTest hd ≤ l) (hR : l < F.R i) (k : Fin 3) :
    TreePairOK x.P.GS d (P₀).K (P₀).ct (P₀).C0 (P₀).C1 l (F.apre v i)
      (rowPair F l (i,k)).1 (rowPair F l (i,k)).2 := by
  have hp := ((D0.win hd).choose_spec.2 x.V x.P.GS x.P.GS_degree_le v N hv F 1 l i hi
    (by unfold D0.firstTest at hl; omega) hR k).2.1
  obtain ⟨a,b,c,e,_⟩ := (D0.labBase hd).choose_spec
  simp only [D0.geometry,a,b,c,e]
  norm_num at hp ⊢
  exact hp

private theorem graph_row (a : Full hd x l) :
    RowOK x.P.GS d (fun _ => a.1.1.1) 0 4 (SCCutsPre.p1 hd).choose 3 1
      (D6.graphFrame x s) a.1.1 := by
  let b := a.1.1
  let u := D6.center x b
  let F := D6.graphFrame x s
  have hadj : x.P.GS.Adj b.1 u := (mem_filter.mp a.2).2.2.1
  have hf := forward hd x _ _ hadj
  have hx : F.x b = u := hf.cut.root_lab
  change RowOK _ _ (fun _ => b.1) _ _ _ _ _ F b
  refine ⟨le_rfl,?_,fun h => (Nat.not_succ_le_zero _ h).elim,?_,min_le_left _ _,?_,
    hf.cut.root_mem,Nat.zero_le _⟩
  · rw [hx]; exact hadj
  · rw [hx]; exact le_rfl
  · rw [hx]; exact hf

private theorem reg_pair (hl : D0.firstTest hd ≤ l) (a : Full hd x l) :
    let G := D6.graphLabels x s P₀ l
    TreePairOK x.P.GS d (P₀).K (P₀).ct (P₀).C0 (P₀).C1 l (G.aPre a) (G.T₁ a) (G.T₂ a) := by
  intro G
  have hv : IsBackbone x.P.GS (fun _ => a.1.1.1) 0 :=
    ⟨fun k hk => (Nat.not_lt_zero _ hk).elim, fun i j hi hj _ => by omega⟩
  exact win hd x l _ _ hv (D6.graphFrame x s) a.1.1 (graph_row hd x s l a) hl
    (mem_filter.mp a.2).2.2.2.2.1 a.1.2

private theorem base_card : ⌈3 * (rc).mult⌉₊ ≤ D0.labMult d := by
  change ⌈3 * (D0.copies d : ℝ)⌉₊ ≤ 3 * D0.copies d + 1
  rw [← Nat.cast_ofNat (n := 3),← Nat.cast_mul,Nat.ceil_natCast]
  exact Nat.le_succ _

private theorem center_bound (hr : RepOK (P := x.P) rc w rp)
    (j R : ℕ) (b : Bool) (u : x.V) (hw : (x.P.bareRun w).isSome) :
    (univ.filter (fun z => (M₀).lst z = j ∧ (M₀).slab z = R ∧
      (M₀).sh z = b ∧ (M₀).ctr z = u)).card ≤ (P₀).Mctr := by
  let T := univ.filter (fun z => (M₀).lst z = j ∧ (M₀).slab z = R ∧ (M₀).sh z = b ∧ (M₀).ctr z = u)
  apply le_trans _ (Nat.le_succ ((d+1)*D0.labMult d))
  rcases single_class hd x w L s n o l T b (fun _ h => (mem_filter.mp h).2.2.2.1)
    with ⟨_,he⟩|⟨_,he⟩
  · apply he.trans
    apply le_trans _ (Nat.mul_le_mul_left _ (base_card hd))
    apply Geo.center_card x.P w rc rp hw hr _ u
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    exact (mem_filter.mp (mem_toLeft.mp hy)).2.2.2.2
  · exact he.trans (reg_count hd x w l j _ u (fun _ h => (mem_filter.mp (mem_toRight.mp h)).2.1)
      (fun _ h => (mem_filter.mp (mem_toRight.mp h)).2.2.2.2))


include ht in
private theorem slab_bound (hr : RepOK (P := x.P) rc w rp)
    (j R : ℕ) (b : Bool) (hw : (x.P.bareRun w).isSome) (hl : D0.firstTest hd ≤ l) :
    ((univ.filter (fun z => (M₀).lst z = j ∧ (M₀).slab z = R ∧ (M₀).sh z = b)).card : ℝ) ≤
      (P₀).Ccnt * Real.exp ((P₀).bcnt * R) * Z₀ := by
  let T := univ.filter (fun z => (M₀).lst z = j ∧ (M₀).slab z = R ∧ (M₀).sh z = b)
  rcases single_class hd x w L s n o l T b (fun _ h => (mem_filter.mp h).2.2.2)
    with ⟨_,he⟩|⟨_,he⟩
  · apply (Nat.cast_le.mpr he).trans
    have hc := (D0.comparison hd).choose_spec.1
    have hm : (D0.comparison hd).choose * (⌈3 * (rc).mult⌉₊ : ℝ) ≤ (P₀).Ccnt :=
      mul_le_mul ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one))
        (Nat.cast_le.mpr (base_card hd)) (by positivity) (by positivity)
    apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le)
      (zero_le_one.trans (zN5_ge_one x.P.GS hd x.P.GS_degree_le _)))
    apply Geo.slab_count (l := l) x.P w rc rp hd hw hr P₀
      (D0.geometry_ok hd).2.2.2.2.2.2.2.2.2.1 hc (Geo.radii hd x.P)
    intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    have hu := (facts hd x w L s ht hw _
      (mem_filter.mp a.1.1.1.2).1).2.2.2.1
    have hsmall := a.2
    unfold small D6.slab at hsmall
    rw [hu] at hsmall
    change dyScale (Geo.radius x.P ((rp).F.x a.1.1.1.1)) < (P₀).Cstar * l at hsmall
    unfold Geo.slabAt
    split
    · exact (mem_filter.mp (mem_toLeft.mp ha)).2.2.1
    · rename_i hnot
      exact (hnot hsmall).elim
  · exact (Nat.cast_le.mpr he).trans (reg_slab hd x w l hl j R _
      (fun _ h => (mem_filter.mp (mem_toRight.mp h)).2.1)
      (fun _ h => (mem_filter.mp (mem_toRight.mp h)).2.2.1))

private theorem reg_geom (z : Space hd x w L s n o l) (hz : (M₀).sh z = false) :
    (M₀).slab z = dyScale (Geo.radius x.P ((M₀).ctr z)) ∧ (P₀).Cstar * l ≤ (M₀).slab z := by
  cases z with
  | inl a => exact ((by decide : true ≠ false) hz).elim
  | inr a => exact ⟨rfl,(mem_filter.mp a.1.2).2.2.2.2.2⟩

include ht hw in
theorem sound : Sound hd x w L s := by
  intro n o l hl
  have hr := Certs.rep_ok hd x ht w hw L s D0.initialCap (layer_price hd x ht w hw)
  have hreg := reg_geom hd x w L s n o l
  have hl1 : 1 ≤ l := by unfold D0.firstTest at hl; omega
  have hB : 2 * (D0.neighbourGap hd * (2+D0.walkLen hd)) + 2 ≤ (P₀).Cstar := le_max_right _ _
  have h3 : 3 ≤ (P₀).nList := by
    change 3 ≤ D0.labMult d
    unfold D0.labMult D0.copies D0.roles
    nlinarith
  refine ⟨?_,?_,?_,?_,?_,fun z hz => (hreg z hz).2,?_,?_,?_,?_⟩
  · rintro (a|a)
    · change rowSign a.1.1.2 = 1 ∨ rowSign a.1.1.2 = -1
      unfold rowSign; split <;> simp
    · change rowSign a.1.1.2 = 1 ∨ rowSign a.1.1.2 = -1
      unfold rowSign; split <;> simp
  · rintro (a|a) <;> exact a.1.1.2.isLt.trans_le h3
  · rintro (a|a)
    · let i := a.1.1.1.1
      change (rp).F.x i = (rowPair (rp).F l (i,a.1.1.2)).2.lab []
      have hy : (rp).F.y i = [] := rfl
      generalize a.1.1.2 = k
      fin_cases k <;> simp [rowPair,treeU,subCut,truncCut,hy,LvRows.x]
    · let b := a.1.1.1
      let F := D6.graphFrame x s
      have hx : D6.center x b = F.x b := (forward hd x _ _ (mem_filter.mp a.1.2).2.2.1).cut.root_lab.symm
      change D6.center x b = (rowPair F l (b,a.1.1.2)).2.lab []
      have hy : F.y b = [] := rfl
      rw [hx]
      generalize a.1.1.2 = k
      fin_cases k <;> simp [rowPair,treeU,subCut,truncCut,hy,LvRows.x]
  · rintro (a|a)
    · exact short_pair hd x w L s ht hw l hl _ (mem_filter.mp a.1.1.1.2).1 a.1.2 a.1.1.2
    · exact reg_pair hd x s l hl a.1
  · rintro (a|a) ha
    · rfl
    · exact (Bool.false_ne_true ha).elim
  · intro z hz
    obtain ⟨he,hbig⟩ := hreg z hz
    have hs : (P₀).cstar = 1/20 := (D0.labBase hd).choose_spec.2.2.2.2.1
    rw [hs]
    have hlr := (Nat.le_mul_of_pos_left l (by omega : 0 < (P₀).Cstar)).trans hbig
    apply (Geo.radii hd x.P).tree _ _ (hl.trans hlr)
    rw [he] at hbig ⊢
    apply SCCutsPre.N.p15_large_aux.dyScale_le_self
    by_contra! hh
    rw [show Geo.radius x.P ((levels hd x w L s n o l).ctr z) = 0 by omega] at hbig
    have : 2*1 ≤ dyScale 0 := (Nat.mul_le_mul (by omega : 2 ≤ (P₀).Cstar) hl1).trans hbig
    exact (by decide : ¬ 2*1 ≤ dyScale 0) this
  · exact fun j R b u => center_bound hd x w L s n o l hr j R b u hw
  · intro j u
    apply Geo.overlap x.P (Geo.radii hd x.P) l (2+D0.walkLen hd) (P₀).Cstar hl1 hB u
    intro R hR
    obtain ⟨a,_,he,hsh,hz⟩ := (mem_filter.mp hR).2
    obtain ⟨hs,hle⟩ := hreg a hsh
    refine ⟨(levels hd x w L s n o l).ctr a,he.symm.trans hs,hle.trans he.le,?_⟩
    have hc : (P₀).C1 = 2 := (D0.labBase hd).choose_spec.2.2.2.1
    change x.P.GS.edist ((levels hd x w L s n o l).ctr a) u ≤ (⌈((P₀).C1 + (D0.walkLen hd : ℝ)) * (l : ℝ)⌉₊ : ℕ∞) at hz
    rw [hc,← Nat.cast_ofNat (n := 2),← Nat.cast_add,← Nat.cast_mul,Nat.ceil_natCast] at hz
    exact hz
  · exact fun j R b => slab_bound hd x w L s ht n o l hr j R b hw hl

end CritFPTAS.CA1V2J.P15.Labels
end
