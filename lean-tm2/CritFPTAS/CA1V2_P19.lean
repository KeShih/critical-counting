import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_D13
import CritFPTAS.CA1V2_P0
import CritFPTAS.CA1V2_P18
import CritFPTAS.CA1V2_P15
import CritFPTAS.CA1V2_P19_Directional
import CritFPTAS.ahm2bN_rd8_S
import CritFPTAS.SCB25N_bare_path_props
import CritFPTAS.ConcreteDN_bb_backbone
import CritFPTAS.GeomG2Defs
import CritFPTAS.snprobFinal
import CritFPTAS.SCPathCountBasic
import CritFPTAS.SCCutsPreFinal
import CritFPTAS.CA1V2_P19_Shifted

/-!
# CA-1 v2, P19. Counting and disintegration for the issued contours

CA1V2JSelected.lean:125–136 and packets.md:94–102. Use the same redraw and
status table for every row and every success test. The numerical endpoints
come from the odd channel, including on paths without geometric events.
-/

/-!
## Counts for the deterministic side of D10

At radius r a token either lies within r of a permanent pivot or it
has a short original slot. Identifications charge the N5 test at 2.
Missing slots and short depths charge the V0c sum in the path cost.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P19
open Finset AH ReadoutAsm CA2 SC.Phi RD14L ConcreteD SCLevels
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)

local notation "L₀" => (plan hd Q ε h)
local notation "Zw" => (Probe2A5.zWord x.P (D0.path hd ε))

/-- N5 on any finite range of radii, ConcreteDN_geo_inst.lean:38–48. -/
private theorem geo_count (a b : ℕ) :
    GeoCount (t := x.t) x.P (Probe2A5.zWord x.P (D0.path hd ε)) (D0.n5 hd).choose
      (ConcreteD.EGD x.P a b) := by
  have hg := (D0.n5 hd).choose_spec.2 x.V x.P x.t (ConcreteD.EGD x.P a b) fun w hw => by
    obtain ⟨hbb,hlist⟩ := ConcreteD.N.bb_backbone_proof x.P w hw
    refine ⟨ConcreteD.bbOf x.P w,hbb,hlist,fun e he => ?_⟩
    simp only [ConcreteD.EGD, mem_filter, mem_product, mem_range] at he
    exact ⟨Nat.lt_succ_iff.mp he.1.1, he.2⟩
  intro w hw r
  exact (hg w hw r).trans (mul_le_mul_of_nonneg_left
    (D0.path_N5 hd ε x.V x.P.GS x.P.GS_degree_le (SCGreen.barePath x.P w).reverse)
    (mul_nonneg (D0.n5 hd).choose_spec.1 (Real.exp_pos _).le))

private theorem cap {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v : ℕ → V} {t i j : ℕ} (hb : IsBackbone G v t)
    (hi : i ≤ t) (hj : j ≤ t) (hij : identP G v i j) :
    Geo3.aPlus G v t i ≤ ((2 : ℕ) : ℕ∞) := by
  classical
  suffices ∃ r, (1 ≤ r ∧ Geo3.capTestP G v t i r) ∧ r ≤ 2 by
    obtain ⟨r,ht,hr⟩ := this
    have hex : ∃ r, 1 ≤ r ∧ Geo3.capTestP G v t i r := ⟨r,ht⟩
    rw [Geo3.aPlus,Geo3.aOf,dif_pos hex]
    exact_mod_cast (Nat.find_min' hex ht).trans hr
  rcases hij with ⟨hne,⟨lag,ha⟩ | ⟨z,ha,hb',hz⟩⟩
  · exact ⟨1,⟨le_rfl,.inr ⟨j,hj,by omega,by
      show G.edist (v i) (v j) ≤ ((1 : ℕ) : ℕ∞)
      simp [G.edist_eq_one_iff_adj.mpr ha]⟩⟩,by decide⟩
  have hne' : v i ≠ v j := fun he => hne (hb.2 _ _ hi hj he)
  let B := Geo3.ballLv G (v i) 2
  have h₁ : v i ∈ B := by simp [B, Geo3.ballLv]
  have h₂ (u : V) (hu : G.Adj (v i) u) : u ∈ B := by
    simp [B, Geo3.ballLv, G.edist_eq_one_iff_adj.mpr hu]
  have h₃ : v j ∈ B := by
    apply (G.edist_triangle (v := z)).trans
    rw [G.edist_eq_one_iff_adj.mpr ha,G.edist_eq_one_iff_adj.mpr hb'.symm]
    norm_num
  refine ⟨2,⟨by decide,?_⟩,le_rfl⟩
  by_cases hl : j+2 < i ∨ i+2 < j
  · exact .inr ⟨j,hj,hl,h₃⟩
  left
  intro hac
  have hu (Y : List V) := GeomG2.list_eq_of_acyclic_induce hac (L' := Y) (L := [v i,z,v j]) (a := v i) (b := v j)
    (by simp [ha.ne,hb'.symm.ne,hne']) (by simp [ha,hb'.symm]) rfl rfl
  have hs : ∀ u ∈ [v i,z,v j], u ∈ B := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro u (rfl | rfl | rfl)
    · exact h₁
    · exact h₂ _ ha
    · exact h₃
  by_cases h : j = i+1 ∨ i = j+1
  · have ha' : G.Adj (v i) (v j) := by
      rcases h with h|h
      · rw [h]; exact hb.1 i (by omega)
      · rw [h]; exact (hb.1 j (by omega)).symm
    have he := hu [v i,v j] (by simp [hne']) (by simp [ha']) rfl rfl hs
      (by simp [show v i ∈ Geo3.ballLv G (v i) 2 from h₁,
        show v j ∈ Geo3.ballLv G (v i) 2 from h₃])
    simp at he
  have heq (y : V) (ay : G.Adj (v i) y) (by' : G.Adj (v j) y) : z = y := by
    have he := hu [v i,y,v j] (by simp [ay.ne,by'.symm.ne,hne'])
      (by simp [ay,by'.symm]) rfl rfl hs (by
        change ∀ u ∈ [v i,y,v j], u ∈ B
        simp [h₁,h₂ y ay,h₃])
    simpa using he
  apply hz
  rcases (show j = i+2 ∨ i = j+2 by omega) with h|h
  · exact .inl ⟨h,heq _ (hb.1 i (by omega)) (by rw [h]; exact (hb.1 (i+1) (by omega)).symm)⟩
  · exact .inr ⟨h,heq _ (by rw [h]; exact (hb.1 (j+1) (by omega)).symm) (hb.1 j (by omega))⟩

private theorem perm (w : Word d x.t) (hw : (x.P.bareRun w).isSome) :
    ((permanents x.P w).card : ℝ) ≤
      2 + (d+1 : ℝ) * Zw w + (D0.n5 hd).choose * Real.exp ((D0.n5 hd).choose * 2) * Zw w := by
  classical
  let A := (EGD x.P 1 2 w).filter fun z => z.2 = 2
  have hsub : permanents x.P w ⊆ ({0,x.t} ∪ P15.deficient x w) ∪ A.image Prod.fst := by
    intro i hi
    change i ∈ PermOf x.P.GS (D6.vertex x w) (SCB25.missBare x.P w) x.t at hi
    unfold PermOf at hi
    rw [D6.vertex_eq x w hw] at hi
    rcases mem_union.mp hi with he|he
    · apply mem_union_left
      rcases mem_union.mp he with h₀|h₀
      · exact mem_union_left _ h₀
      apply mem_union_right
      have ⟨h1,h2⟩ := mem_Icc.mp (mem_filter.mp h₀).1
      have h3 := ((SCB25.bare_path_props_proof x.P w hw).2.2.2 i h1 (by omega)).mp h₀
      change x.P.GS.degree (D6.vertex x w i) ≠ _ at h3
      rw [D6.vertex_eq x w hw] at h3
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),lt_of_le_of_ne (x.P.GS_degree_le _) h3
        |> Nat.le_of_lt_succ⟩
    · obtain ⟨hi,j,hj⟩ := mem_filter.mp he
      obtain ⟨hj,hi'⟩ := mem_filter.mp hj
      apply mem_union_right
      refine mem_image.mpr ⟨(i,2),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
        ⟨hi,mem_range.mpr (by change 2 < 1 * 2 + 1; decide)⟩,.inr ?_⟩,rfl⟩,rfl⟩
      exact cap (N.bb_backbone_proof x.P w hw).1 (Nat.le_of_lt_succ (mem_range.mp hi))
        (Nat.le_of_lt_succ (mem_range.mp hj)) hi'
  have hn : (permanents x.P w).card ≤
      2 + (P15.deficient x w).card + evCnt (EGD x.P 1 2 w) 2 := by
    exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add_right
        ((card_insert_le _ _).trans (by simp)) _)) card_image_le))
  have hz := (D0.path_bounds hd ε).2.2 x.V x.P.GS x.P.GS_degree_le (bbList (bbOf x.P w) x.t)
  rw [(N.bb_backbone_proof x.P w hw).2] at hz
  have hj := geo_count hd ε x 1 2 w hw 2
  push_cast at hj
  apply (Nat.cast_le (α := ℝ) |>.mpr hn).trans
  push_cast
  apply add_le_add _ hj
  apply add_le_add le_rfl
  have hd' := P15.deficient_price hd x w hw
  rw [(N.bb_backbone_proof x.P w hw).2] at hd'
  exact hd'.trans (mul_le_mul_of_nonneg_left hz (by positivity))

open Classical in
private def short (L : Plan d) (w : Word d x.t) (r : ℕ) :=
  (range (x.t+1)).filter fun i => ∃ k, D10.shortAt L x w i r k

private theorem short_price (L : Plan d) (ht : 1 ≤ x.t) (w : Word d x.t)
    (hw : (x.P.bareRun w).isSome) (r : ℕ) :
    ((short x L w r).card : ℝ) ≤
      (d : ℝ) ^ (D6.shortScale L * (1+r)) * (D0.comparison hd).choose * Zw w := by
  classical
  let bb := bbOf x.P w
  let l := bbList bb x.t
  let C := (D0.comparison hd).choose
  let M := D6.shortScale L * (1+r)
  have hc : 0 ≤ C := zero_le_one.trans (D0.comparison hd).choose_spec.1
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hd0 := zero_lt_one.trans_le hd1
  obtain ⟨hb,hl⟩ := N.bb_backbone_proof x.P w hw
  have he : l.toFinset = (range (x.t+1)).image bb := by ext u; simp [l, bbList]
  have hinj : Set.InjOn bb ↑(range (x.t+1)) := fun i hi j hj =>
    hb.2 i j (Nat.le_of_lt_succ (mem_range.mp hi)) (Nat.le_of_lt_succ (mem_range.mp hj))
  have hsum : ∑ j ∈ range (x.t+1), SCCutsPre.V0c x.P.GS d (bb j) ≤ Zw w := by
    apply le_trans _ (D0.path_N5 hd ε x.V x.P.GS x.P.GS_degree_le (SCGreen.barePath x.P w).reverse)
    rw [← hl]
    apply le_add_of_nonneg_of_le
      (zero_le_one.trans (SCLevels.pcN1a_ge_one x.P.GS hd x.P.GS_degree_le l))
    rw [he,sum_image hinj]
  have hp := SCCutsPre.V0c_pos hd x.V x.P.GS x.P.GS_degree_le
  have hnn := mul_nonneg (pow_nonneg hd0.le M) hc
  apply le_trans _ (mul_le_mul_of_nonneg_left hsum hnn)
  rw [mul_sum, ← mul_one ((short x L w r).card : ℝ), ← nsmul_eq_mul, ← sum_const]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (show short x L w r ⊆ range (x.t+1) from filter_subset _ _) (fun j _ _ =>
      mul_nonneg hnn (hp _).le))
  apply sum_le_sum
  intro i hi
  obtain ⟨hi,k,hk,hk'⟩ := mem_filter.mp hi
  obtain ⟨u,hu⟩ := Option.isSome_iff_exists.mp hk
  have ha := (P15.chosen_adj x ht w hw (i,k) u hu (Nat.le_of_lt_succ (mem_range.mp hi))).1
  rw [D6.vertex_eq x w hw] at ha
  have hle : P15.Geo.radius x.P u ≤ M := by
    unfold D4.depth at hk'
    rw [hu] at hk'
    exact hk'
  have hx := SCCutsPre.inv_pow_rIdx_le hd (hp u)
  rw [inv_pow] at hx
  have hb' : (d : ℝ)^P15.Geo.radius x.P u ≤ (d : ℝ)^M := pow_le_pow_right₀ hd1 hle
  rw [mul_assoc,mul_comm,← inv_le_iff_one_le_mul₀ (by positivity : 0 < (d : ℝ)^M)]
  exact ((inv_anti₀ (by positivity) hb').trans hx).trans ((P15.Geo.radii hd x.P).nbr _ _ ha.symm)

private theorem counts (L : Plan d) (w : Word d x.t) (r : ℕ) :
    evCnt (D10.supplement L p x w) r ≤
      (permanents x.P w).card * (2*r+1) + (short x L w r).card := by
  classical
  let f (j : ℕ) := (j,r)
  let A (o : ℕ) := (Icc (o-r) (o+r)).image f
  let S := permanents x.P w
  have hm (o : ℕ) (ho : o ∈ S) (j : ℕ) (hj : D10.near j o r) :
      (j,r) ∈ S.biUnion A := by
    exact mem_biUnion.mpr ⟨o,ho,mem_image.mpr ⟨j,mem_Icc.mpr
      ⟨Nat.sub_le_iff_le_add.mpr hj.2,hj.1⟩,rfl⟩⟩
  have hsub : ((D10.supplement L p x w).filter fun z => z.2 = r) ⊆
      S.biUnion A ∪ (short x L w r).image f := by
    rintro ⟨j,b⟩ hz
    obtain ⟨hz,hbr⟩ := mem_filter.mp hz
    change b = r at hbr
    subst b
    rcases mem_union.mp hz with h₀|h₀
    · apply mem_union_left
      have hends := SCB25.mem_permBare_ends x.P w
      simp only [SlotD7Diag.ends,mem_insert,mem_singleton,Prod.mk.injEq] at h₀
      rcases h₀ with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hm _ hends.1 _ (by simp [D10.near])
      · exact hm _ hends.2 _ (by simp [D10.near])
    obtain ⟨ha,hb⟩ := mem_filter.mp h₀
    rcases hb with ⟨o,ho,hj⟩|hs
    · exact mem_union_left _ (hm o ho j hj)
    · exact mem_union_right _ (mem_image.mpr ⟨j,mem_filter.mpr ⟨(mem_product.mp ha).1,hs⟩,rfl⟩)
  apply (card_le_card hsub).trans
  apply (card_union_le _ _).trans
  apply Nat.add_le_add _ card_image_le
  apply card_biUnion_le.trans
  change _ ≤ S.card * (2*r+1)
  rw [← Nat.cast_id S.card, ← nsmul_eq_mul, ← Finset.sum_const]
  apply sum_le_sum
  intro i _
  exact card_image_le.trans (by rw [Nat.card_Icc]; omega)

/-! The large ball price is shared by all deterministic events. -/

private theorem coeff_cmp : (D0.comparison hd).choose ≤ |D0.coeff3 hd 1| := by
  let C := (D0.comparison hd).choose
  have hc : 0 ≤ C := zero_le_one.trans (D0.comparison hd).choose_spec.1
  have hc1 : (1 : ℝ) ≤ D0.copies d := by
    exact_mod_cast (show 1 ≤ D0.copies d from Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
  apply le_trans _ (le_abs_self _)
  unfold D0.coeff3
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (le_max_left _ _))
  refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
  refine le_trans ?_ (le_abs_self _)
  apply le_trans _ (le_mul_of_one_le_left _ hc1)
  · exact (le_mul_of_one_le_left hc (le_add_of_nonneg_left (Nat.cast_nonneg d))).trans
      (le_max_left _ _)
  · exact le_max_of_le_left (mul_nonneg (by positivity) hc)

private theorem nbr_le : (D0.neighbourGap hd : ℝ) ≤ 2 * (D0.comparison hd).choose + 2 := by
  let C := (D0.comparison hd).choose
  have hc : 1 ≤ C := (D0.comparison hd).choose_spec.1
  have hc0 := zero_lt_one.trans_le hc
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) < d := by linarith
  have hd0 : (0 : ℝ) < d := by linarith
  have hl : 1/2 ≤ Real.log d := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hd0)
    rw [Real.log_inv] at h
    have ha := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) hd2
    rw [one_div] at ha
    linarith
  have h₁ : Real.logb d C ≤ 2 * C := by
    rw [Real.logb, div_le_iff₀ (Real.log_pos hd1)]
    nlinarith [Real.log_le_sub_one_of_pos hc0]
  have h₂ := Nat.ceil_lt_add_one (Real.logb_nonneg hd1 hc)
  change ((⌈Real.logb d C⌉₊ + 1 : ℕ) : ℝ) ≤ 2*C + 2
  push_cast
  linarith

private theorem grow (a : ℝ) (ha : 2 ≤ a) (R : ℕ) (hr : 3 ≤ R) :
    1024 * (R + 1 : ℝ) * (a+2)^2 ≤ (a+2)^(2*R+4) := by
  have h4 : 4 ≤ a+2 := by linarith
  have ha1 : 1 ≤ a+2 := by linarith
  have h₁ : (R + 1 : ℝ) ≤ (a+2)^R := by
    apply le_trans _ (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1+1)
      (by linarith : (1:ℝ)+1 ≤ a+2) R)
    simpa only [mul_one,add_comm] using one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1) R
  have h₂ : 1024 ≤ (a+2)^(R+2) := by
    apply le_trans _ (pow_le_pow_right₀ ha1 (by omega : 5 ≤ R+2))
    exact le_trans (by norm_num : (1024:ℝ) ≤ 4^5) (pow_le_pow_left₀ (by norm_num) h4 _)
  rw [show 2*R+4 = (R+2)+R+2 by omega, pow_add, pow_add]
  exact mul_le_mul_of_nonneg_right (mul_le_mul h₂ h₁ (by positivity) (by positivity)) (sq_nonneg _)

private theorem prices (D C g B S F : ℝ) (R : ℕ) (hd : 2 ≤ D)
    (hb : 1 ≤ B) (hc : C ≤ B) (hg : g ≤ B) (hf : F ≤ R) (hr : 3 ≤ R)
    (hs : S ≤ 97 + 8 * (2*C + 2 + F + D + 1)) :
    2*(D+3+g)+C ≤ B * (D+2)^(2*R+4) ∧ 1+2*g ≤ B * (D+2)^(2*R+4) ∧
      2*S*D ≤ B * (D+2)^(2*R+4) := by
  let T := B * (R+1 : ℝ) * (D+2)
  have hB := zero_le_one.trans hb
  have hd1 : 1 ≤ D+2 := by linarith
  have hR : 1 ≤ (R : ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg R)
  have ht := le_mul_of_one_le_right (mul_nonneg hB (zero_le_one.trans hR)) hd1
  have hbt : B ≤ T := (le_mul_of_one_le_right hB hR).trans ht
  have hft : F ≤ T := hf.trans ((le_add_of_nonneg_right zero_le_one).trans
    ((le_mul_of_one_le_left (zero_le_one.trans hR) hb).trans ht))
  have hdt : D ≤ T := (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2)).trans
    (le_mul_of_one_le_left (by linarith) (one_le_mul_of_one_le_of_one_le hb hR))
  have ht0 := hB.trans hbt
  have hl : 1024*T*(D+2) ≤ B * (D+2)^(2*R+4) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (grow D hd R hr) hB)
    unfold T
    exact le_of_eq (by ring)
  have htt : 1024*T ≤ 1024*T*(D+2) := le_mul_of_one_le_right (by positivity) hd1
  refine ⟨le_trans ?_ (htt.trans hl),le_trans ?_ (htt.trans hl),le_trans ?_ hl⟩
  · linarith
  · linarith
  · have hst : S ≤ 200*T := by linarith
    nlinarith [mul_le_mul_of_nonneg_right hst (by linarith : 0 ≤ D)]

private theorem bounds :
    let J := D0.supplement hd ε - 2 * D0.coeff3 hd 1
    let g := (D0.n5 hd).choose
    2*((d:ℝ)+3+g)+(D0.comparison hd).choose ≤ J ∧ 1+2*g ≤ J ∧
      2 * D6.shortScale L₀ * (d:ℝ) ≤ J := by
  let C := (D0.comparison hd).choose
  let g := (D0.n5 hd).choose
  let B := 1 + |g| + |D0.coeff3 hd 1|
  let R := D0.radius hd ε
  have hb : 1 ≤ B := by unfold B; linarith [abs_nonneg g,abs_nonneg (D0.coeff3 hd 1)]
  have hc : C ≤ B := (coeff_cmp hd).trans (le_add_of_nonneg_left (by positivity))
  have hg : g ≤ B := (le_abs_self _).trans
    ((le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (abs_nonneg _)))
  have hr : 3 ≤ R ∧ D0.firstTest hd ≤ R := by
    have hs := D0.stopSlope_ge hd
    have hl : 2 * (D0.margin hd ε + 1) ≤ R := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    unfold D0.margin at hl
    constructor <;> omega
  have hs : (D6.shortScale L₀ : ℝ) ≤
      97 + 8 * (2 * C + 2 + D0.firstTest hd + d + 1) := by
    rw [D6.shortScale,dif_pos hd]
    have hcm : (L₀).Cm = 97 := rfl
    rw [hcm]
    push_cast
    linarith only [show (D0.neighbourGap hd : ℝ) ≤ 2*C+2 from nbr_le hd]
  obtain ⟨ha,he,hf⟩ := prices d C g B (D6.shortScale L₀) (D0.firstTest hd) R
    (by exact_mod_cast hd) hb hc hg (Nat.cast_le.mpr hr.2) hr.1 hs
  have hj : B * ((d:ℝ)+2)^(2*R+4) ≤ D0.supplement hd ε - 2 * D0.coeff3 hd 1 := by
    have hcp : (2:ℝ) ≤ D0.copies d := by
      exact_mod_cast hd.trans ((Nat.le_succ d).trans
        (Nat.le_mul_of_pos_right (d+1) (Nat.succ_pos (D0.roles d))))
    let P := ((d:ℝ)+2)^(2*R+4)
    have hp : 1 ≤ P := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) d])
    have hbp : D0.coeff3 hd 1 ≤ B * P :=
      (le_abs_self _).trans ((le_add_of_nonneg_left (by positivity : 0 ≤ 1+|g|)).trans
        (le_mul_of_one_le_right (zero_le_one.trans hb) hp))
    have hcp' := mul_le_mul_of_nonneg_right hcp (mul_nonneg (zero_le_one.trans hb) (zero_le_one.trans hp))
    change B*P ≤ 2+B*(D0.copies d+1 : ℝ)*P - 2*D0.coeff3 hd 1
    linarith only [hbp,hcp']
  exact ⟨ha.trans hj,he.trans hj,hf.trans hj⟩

private theorem combine (J z g C a : ℝ) (S r : ℕ)
    (hz : 1 ≤ z) (hg : 0 ≤ g) (hc : 0 ≤ C) (ha : 1 ≤ a) (hr : 1 ≤ r)
    (h₁ : 2*(a+3+g)+C ≤ J) (h₂ : 1+2*g ≤ J) (h₃ : 2*S*a ≤ J) :
    (2 + (a+1) * z + g * Real.exp (g * 2) * z) * (2*r+1 : ℝ) +
      a ^ (S*(1+r)) * C * z ≤ J * Real.exp (J*r) * z := by
  have hz0 := zero_le_one.trans hz
  have hr1 : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hR := Nat.cast_nonneg (α := ℝ) r
  have hR' : 1 ≤ Real.exp (g*2) := Real.one_le_exp_iff.mpr (by positivity)
  have hE : Real.exp (g*2) * Real.exp r ≤ Real.exp (J*r) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right h₂ hR, mul_le_mul_of_nonneg_left hr1 hg]
  have hP : 2 + (a+1) * z + g * Real.exp (g*2) * z ≤
      (a+3+g) * Real.exp (g*2) * z := by
    rw [add_mul (a+3),add_mul ((a+3)*Real.exp (g*2))]
    apply add_le_add_left
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by linarith : 0 ≤ a+3) hR') hz0)
    linarith
  have hp : a^(S*(1+r)) ≤ Real.exp (J*r) := by
    have ha0 := zero_lt_one.trans_le ha
    rw [← Real.rpow_natCast,Real.rpow_def_of_pos ha0,Real.exp_le_exp]
    push_cast
    have hlog : Real.log a ≤ a := (Real.log_le_sub_one_of_pos ha0).trans (sub_le_self _ zero_le_one)
    apply le_trans (mul_le_mul_of_nonneg_right hlog (by positivity))
    apply le_trans _ (mul_le_mul_of_nonneg_right h₃ hR)
    nlinarith only [mul_le_mul_of_nonneg_left hr1 (by positivity : 0 ≤ a*S)]
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le) hz0)
  rw [add_mul (2*(a+3+g)),add_mul (2*(a+3+g)*Real.exp (J*r))]
  apply add_le_add
  · apply le_trans (mul_le_mul hP
      (show (2*r+1:ℝ) ≤ 2*Real.exp r by linarith [Real.add_one_le_exp r])
      (by positivity) (by positivity))
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ 2*(a+3+g))) hz0)
    exact le_of_eq (by ring)
  · rw [mul_comm _ C]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hc) hz0

private theorem supplement (ht : 1 ≤ x.t) :
    GeoCount x.P Zw (D0.supplement hd ε - 2 * D0.coeff3 hd 1) (D10.supplement L₀ p x) := by
  classical
  intro w hw r
  have hz : 1 ≤ Zw w :=
    ((D0.path_cost hd ε).choose_spec.choose_spec.2 x.V x.P.GS x.P.GS_degree_le).1 _
  obtain ⟨ha,hb,hc⟩ := bounds hd Q ε h
  have h₀ := (show 0 ≤ 1+2*(D0.n5 hd).choose by
    have := (D0.n5 hd).choose_spec.1
    positivity).trans hb
  by_cases hr : r = 0
  · subst r
    have hzero : evCnt (D10.supplement L₀ p x w) 0 = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨h₁,h₂⟩ := mem_filter.mp ha
      rcases mem_union.mp h₁ with he|he
      · simp only [SlotD7Diag.ends,mem_insert,mem_singleton] at he
        rcases he with rfl|rfl <;> contradiction
      · have := (mem_Icc.mp (mem_product.mp (mem_filter.mp he).1).2).1
        omega
    rw [hzero,Nat.cast_zero]
    exact mul_nonneg (mul_nonneg h₀ (Real.exp_pos _).le) (zero_le_one.trans hz)
  have hn := Nat.cast_le (α := ℝ) |>.mpr (counts p x L₀ w r)
  push_cast at hn
  apply hn.trans
  apply le_trans _ (combine _ _ _ _ _ _ _ hz (D0.n5 hd).choose_spec.1
    (zero_le_one.trans (D0.comparison hd).choose_spec.1)
    (by exact_mod_cast (by omega : 1 ≤ d)) (Nat.one_le_iff_ne_zero.mpr hr) ha hb hc)
  exact add_le_add (mul_le_mul_of_nonneg_right (perm hd ε x w hw) (by positivity))
    (short_price hd ε x L₀ ht w hw r)

end CritFPTAS.CA1V2J.P19
end

/-!
## The spin lift and summation of static gates

Specialize the private lift and radius summation from
ConcreteD4D7RN_d7_stat.lean:16–433 to D6's physical representation.
The level estimates can use the booked representation. The lift uses
the same redraw as the issued events, with the exterior left at equilibrium.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P19
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
open ReadoutAsm CA2

open Finset Real
open CritFPTAS.AH CritFPTAS.SC.Phi CritFPTAS.ConcreteD CritFPTAS.ConcreteD4 CritFPTAS.ConcreteD4.D7

section Helpers

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

omit [Fintype V] in
private lemma isIndep_GS_split (P : DirectedProblem V d) (I : Finset V) :
    IsIndep P.GS I ↔ IsIndep P.G (I ∩ P.S) := by
  unfold IsIndep DirectedProblem.GS
  constructor
  · intro h u hu v hv hadj
    exact h u (mem_inter.1 hu).1 v (mem_inter.1 hv).1 ⟨hadj, (mem_inter.1 hu).2, (mem_inter.1 hv).2⟩
  · intro h u hu v hv hadj
    exact h u (mem_inter.2 ⟨hu, hadj.2.1⟩) v (mem_inter.2 ⟨hv, hadj.2.2⟩) hadj.1

private def occBvEquiv (V : Type) [Fintype V] [DecidableEq V] : (V → Bool) ≃ Finset V where
  toFun := SCProb.occSet
  invFun := bv
  left_inv σ := by funext z; simp [SCProb.occSet, bv]
  right_inv I := by ext z; simp [SCProb.occSet, bv]

private lemma sum_occSet (g : Finset V → ℝ) :
    ∑ σ : V → Bool, g (SCProb.occSet σ) = ∑ I : Finset V, g I :=
  Fintype.sum_equiv (occBvEquiv V) _ _ fun _ => rfl

private lemma restrictS4_occSet_inter (S : Finset V) (σ : V → Bool) :
    restrictS4 S σ = bv (SCProb.occSet σ ∩ S) := by
  funext u
  unfold restrictS4 bv SCProb.occSet
  by_cases hu : u ∈ S <;> simp [hu]

private lemma sum_finset_split (S : Finset V) (g : Finset V → Finset V → ℝ) :
    ∑ I : Finset V, g (I ∩ S) (I \ S) =
      ∑ J ∈ S.powerset, ∑ K ∈ Sᶜ.powerset, g J K := by
  rw [← sum_product']
  refine Finset.sum_bij' (fun I _ => (I ∩ S, I \ S)) (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
  · intro I _
    rw [mem_product, mem_powerset, mem_powerset]
    exact ⟨inter_subset_right, fun x hx => mem_compl.2 (mem_sdiff.1 hx).2⟩
  · intro _ _; exact mem_univ _
  · intro I _
    ext x; simp only [mem_union, mem_inter, mem_sdiff]
    by_cases hx : x ∈ S <;> simp [hx]
  · intro p hp
    rw [mem_product, mem_powerset, mem_powerset] at hp
    ext x
    · simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨hx1 | hx2, hxS⟩
        · exact hx1
        · exact absurd hxS (mem_compl.1 (hp.2 hx2))
      · intro hx1; exact ⟨Or.inl hx1, hp.1 hx1⟩
    · simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨hx1 | hx2, hxS⟩
        · exact absurd (hp.1 hx1) hxS
        · exact hx2
      · intro hx2; exact ⟨Or.inr hx2, mem_compl.1 (hp.2 hx2)⟩
  · intro _ _; rfl

/-- Factorization of `SCCutsPre.muC P.GS d` across `P.S` and `P.Sᶜ` (`ConcreteD4N_n17_rows4.lean:160`). -/
private lemma muC_GS_factor (hd : 2 ≤ d) (P : DirectedProblem V d) (σ : V → Bool) :
    SCCutsPre.muC P.GS d σ =
      Hid2.spinLaw P (SCProb.occSet σ ∩ P.S) *
        (lamc d ^ (SCProb.occSet σ \ P.S).card / ∑ K ∈ P.Sᶜ.powerset, lamc d ^ K.card) := by
  have hlam : 0 < lamc d := lamc_pos hd
  set Cout := ∑ K ∈ P.Sᶜ.powerset, lamc d ^ K.card
  have hCout : 0 < Cout := by
    have h0 : (∅ : Finset V) ∈ P.Sᶜ.powerset := empty_mem_powerset _
    have hle := single_le_sum (f := fun K : Finset V => lamc d ^ K.card)
      (fun K _ => pow_nonneg hlam.le _) h0
    simp only [card_empty, pow_zero] at hle
    linarith
  have hZpos : 0 < CritFPTAS.Z P.G (lamc d) P.S := Z_pos hlam.le P.S
  have hwt : ∀ τ : V → Bool, SCProb.hcWeight P.GS (fun _ => lamc d) τ =
      (if SCProb.occSet τ ∩ P.S ∈ indepSets P.G P.S then lamc d ^ (SCProb.occSet τ ∩ P.S).card else 0) *
        lamc d ^ (SCProb.occSet τ \ P.S).card := by
    intro τ
    set I := SCProb.occSet τ
    have hcard : I.card = (I ∩ P.S).card + (I \ P.S).card := by
      have hdisj : Disjoint (I ∩ P.S) (I \ P.S) :=
        disjoint_left.2 fun x h1 h2 => (mem_sdiff.1 h2).2 (mem_inter.1 h1).2
      have hunion : (I ∩ P.S) ∪ (I \ P.S) = I := by
        ext x; simp only [mem_union, mem_inter, mem_sdiff]
        by_cases hx : x ∈ P.S <;> simp [hx]
      rw [← card_union_of_disjoint hdisj, hunion]
    have hind : IsIndep P.GS I ↔ I ∩ P.S ∈ indepSets P.G P.S := by
      rw [isIndep_GS_split P I]
      simp [indepSets, inter_subset_right]
    unfold SCProb.hcWeight
    simp only [Finset.prod_const]
    by_cases h1 : IsIndep P.GS I
    · rw [if_pos h1, if_pos (hind.1 h1), hcard, pow_add]
    · rw [if_neg h1, if_neg (mt hind.2 h1), zero_mul]
  have hden : ∑ τ : V → Bool, SCProb.hcWeight P.GS (fun _ => lamc d) τ =
      CritFPTAS.Z P.G (lamc d) P.S * Cout := by
    simp_rw [hwt]
    rw [sum_occSet (fun I : Finset V =>
      (if I ∩ P.S ∈ indepSets P.G P.S then lamc d ^ (I ∩ P.S).card else 0) *
        lamc d ^ (I \ P.S).card)]
    rw [sum_finset_split P.S (fun J K =>
      (if J ∈ indepSets P.G P.S then lamc d ^ J.card else 0) * lamc d ^ K.card)]
    simp_rw [← mul_sum]
    rw [← sum_mul]
    congr 1
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext J; simp [indepSets]
  unfold SCCutsPre.muC SCProb.hcMu Hid2.spinLaw AH.gibbsW
  rw [hwt σ, hden]
  split_ifs
  · field_simp [hZpos.ne', hCout.ne']
  · simp

/-- Product lift of `ν ≪ Hid2.spinLaw P` to `νB ≪ SCCutsPre.muC P.GS d`, preserving KL and `P.S`-local means. -/
private lemma lift_spinLaw_to_muC (hd : 2 ≤ d) (P : DirectedProblem V d) (ν : Finset V → ℝ)
    (hν : Probe2A5.ProbAC ν (Hid2.spinLaw P)) :
    ∃ νB : (V → Bool) → ℝ,
      (∀ σ, 0 ≤ νB σ) ∧
      ∑ σ, νB σ = 1 ∧
      (∀ σ, SCCutsPre.muC P.GS d σ = 0 → νB σ = 0) ∧
      SCProb.kl νB (SCCutsPre.muC P.GS d) = SCProb.kl ν (Hid2.spinLaw P) ∧
      ∀ f : (V → Bool) → ℝ, (∀ σ, f σ = f (restrictS4 P.S σ)) →
        ∑ σ : V → Bool, νB σ * f σ = ∑ J : Finset V, ν J * f (bv J) := by
  have hlam : 0 < lamc d := lamc_pos hd
  set Cout := ∑ K ∈ P.Sᶜ.powerset, lamc d ^ K.card
  have hCout : 0 < Cout := by
    have h0 : (∅ : Finset V) ∈ P.Sᶜ.powerset := empty_mem_powerset _
    have hle := single_le_sum (f := fun K : Finset V => lamc d ^ K.card)
      (fun K _ => pow_nonneg hlam.le _) h0
    simp only [card_empty, pow_zero] at hle
    linarith
  have hCout_sum : ∑ K ∈ P.Sᶜ.powerset, lamc d ^ K.card / Cout = 1 := by
    rw [← sum_div, div_self hCout.ne']
  have hν_out : ∀ J : Finset V, ¬ J ⊆ P.S → ν J = 0 := by
    intro J hsub
    apply hν.2.2 J
    have hnot : J ∉ indepSets P.G P.S := fun hmem => hsub (mem_powerset.1 (mem_filter.1 hmem).1)
    unfold Hid2.spinLaw
    rw [if_neg hnot]
  have hsum_P_pow : ∀ g : Finset V → ℝ, (∀ J, ¬ J ⊆ P.S → g J = 0) →
      ∑ J ∈ P.S.powerset, g J = ∑ J : Finset V, g J := fun g hg =>
    sum_subset (subset_univ _) fun J _ hJ => hg J (fun hsub => hJ (mem_powerset.2 hsub))
  let νB : (V → Bool) → ℝ := fun σ =>
    ν (SCProb.occSet σ ∩ P.S) * (lamc d ^ (SCProb.occSet σ \ P.S).card / Cout)
  have hνB0 : ∀ σ, 0 ≤ νB σ := fun σ =>
    mul_nonneg (hν.1 _) (div_nonneg (pow_nonneg hlam.le _) hCout.le)
  have hνBac : ∀ σ, SCCutsPre.muC P.GS d σ = 0 → νB σ = 0 := by
    intro σ h0
    rw [muC_GS_factor hd P σ] at h0
    have hpos : 0 < lamc d ^ (SCProb.occSet σ \ P.S).card / Cout :=
      div_pos (pow_pos hlam _) hCout
    rcases mul_eq_zero.1 h0 with hsp | hq
    · simp [νB, hν.2.2 _ hsp]
    · exact absurd hq hpos.ne'
  have hνB1 : ∑ σ : V → Bool, νB σ = 1 := by
    rw [sum_occSet (fun I : Finset V => ν (I ∩ P.S) * (lamc d ^ (I \ P.S).card / Cout))]
    rw [sum_finset_split P.S (fun J K => ν J * (lamc d ^ K.card / Cout))]
    simp_rw [← mul_sum, hCout_sum, mul_one]
    rw [hsum_P_pow ν hν_out, hν.2.1]
  have hkl : SCProb.kl νB (SCCutsPre.muC P.GS d) = SCProb.kl ν (Hid2.spinLaw P) := by
    unfold SCProb.kl
    have hterm : ∀ σ : V → Bool,
        νB σ * Real.log (νB σ / SCCutsPre.muC P.GS d σ) =
          (ν (SCProb.occSet σ ∩ P.S) * Real.log (ν (SCProb.occSet σ ∩ P.S) /
            Hid2.spinLaw P (SCProb.occSet σ ∩ P.S))) *
          (lamc d ^ (SCProb.occSet σ \ P.S).card / Cout) := by
      intro σ
      rw [muC_GS_factor hd P σ]
      dsimp [νB]
      have hpos : 0 < lamc d ^ (SCProb.occSet σ \ P.S).card / Cout :=
        div_pos (pow_pos hlam _) hCout
      rw [mul_div_mul_right _ _ hpos.ne']
      ring
    simp_rw [hterm]
    rw [sum_occSet (fun I : Finset V =>
      (ν (I ∩ P.S) * Real.log (ν (I ∩ P.S) / Hid2.spinLaw P (I ∩ P.S))) *
        (lamc d ^ (I \ P.S).card / Cout))]
    rw [sum_finset_split P.S (fun J K =>
      (ν J * Real.log (ν J / Hid2.spinLaw P J)) * (lamc d ^ K.card / Cout))]
    simp_rw [← mul_sum, hCout_sum, mul_one]
    exact hsum_P_pow (fun J => ν J * Real.log (ν J / Hid2.spinLaw P J))
      (fun J hsub => by rw [hν_out J hsub, zero_mul])
  refine ⟨νB, hνB0, hνB1, hνBac, hkl, fun f hf => ?_⟩
  have hfloc : ∀ σ : V → Bool, f σ = f (bv (SCProb.occSet σ ∩ P.S)) := fun σ => by
    rw [hf σ, restrictS4_occSet_inter]
  have heq : ∀ σ : V → Bool, νB σ * f σ =
      (ν (SCProb.occSet σ ∩ P.S) * f (bv (SCProb.occSet σ ∩ P.S))) *
        (lamc d ^ (SCProb.occSet σ \ P.S).card / Cout) := fun σ => by
    rw [hfloc σ]; dsimp [νB]; ring
  simp_rw [heq]
  rw [sum_occSet (fun I : Finset V =>
    (ν (I ∩ P.S) * f (bv (I ∩ P.S))) * (lamc d ^ (I \ P.S).card / Cout))]
  rw [sum_finset_split P.S (fun J K => (ν J * f (bv J)) * (lamc d ^ K.card / Cout))]
  simp_rw [← mul_sum, hCout_sum, mul_one]
  exact hsum_P_pow (fun J => ν J * f (bv J)) (fun J hsub => by rw [hν_out J hsub, zero_mul])

private lemma valid_off_lt {t co nR : ℕ} {i : Idx13 d t co nR}
    (hi : i ∈ rowsV d t co nR) : i.off < i.len + (co + 1) := by
  classical
  simp only [rowsV, mem_filter, mem_univ, true_and] at hi
  cases i with
  | inl p =>
    simp only [Idx13.valid] at hi
    change (p.2.2.1 : ℕ) < (p.2.1 : ℕ) + (co + 1)
    omega
  | inr p =>
    simp [Idx13.off, Idx13.len]

omit [Fintype V] [DecidableEq V] in
open Classical in
/-- Radius-`R` event count of `evRows` decomposes over lengths `m₁ ≤ R` and offsets `o₁ < m₁ + co + 1`. -/
private lemma evCnt_evRows_le {t co nR : ℕ} (rp : RowRep V d t co nR) (σb : V → Bool) (R : ℕ) :
    RD14L.evCnt (evRows rp σb) R ≤
      ∑ m₁ ∈ range (R + 1), ∑ o₁ ∈ range (m₁ + (co + 1)),
        ((rowsL rp).filter (fun i => i.len = m₁ ∧ i.off = o₁ ∧ rp.short i = false ∧
          ellC rp i σb ≤ R - m₁ ∧ R - m₁ < rp.F.R i)).card := by
  unfold RD14L.evCnt
  set T := (range (R + 1)).biUnion fun m₁ =>
    (range (m₁ + (co + 1))).biUnion fun o₁ =>
      ((rowsL rp).filter (fun i => i.len = m₁ ∧ i.off = o₁ ∧ rp.short i = false ∧
        ellC rp i σb ≤ R - m₁ ∧ R - m₁ < rp.F.R i)).image fun i =>
          (Nat.pair (Encodable.encode i) (R - m₁), R)
  have hsub : (evRows rp σb).filter (fun e => e.2 = R) ⊆ T := by
    intro e he
    simp only [mem_filter, evRows, mem_biUnion, mem_image, mem_range] at he
    obtain ⟨⟨i, ⟨hiL, hsh⟩, r, ⟨hrR, hell⟩, rfl⟩, hsum⟩ := he
    have hm1 : i.len < R + 1 := by omega
    have hr_eq : r = R - i.len := by omega
    have ho1 : i.off < i.len + (co + 1) := valid_off_lt (mem_filter.1 hiL).1
    simp only [T, mem_biUnion, mem_range, mem_image, mem_filter]
    refine ⟨i.len, hm1, i.off, ho1, i, ⟨hiL, rfl, rfl, hsh, ?_, ?_⟩, ?_⟩
    · rw [← hr_eq]; exact hell
    · rw [← hr_eq]; exact hrR
    · exact Prod.ext (by rw [hr_eq]) hsum.symm
  calc ((evRows rp σb).filter (fun e => e.2 = R)).card
      ≤ T.card := card_le_card hsub
    _ ≤ ∑ m₁ ∈ range (R + 1),
          ((range (m₁ + (co + 1))).biUnion fun o₁ =>
            ((rowsL rp).filter (fun i => i.len = m₁ ∧ i.off = o₁ ∧ rp.short i = false ∧
              ellC rp i σb ≤ R - m₁ ∧ R - m₁ < rp.F.R i)).image fun i =>
                (Nat.pair (Encodable.encode i) (R - m₁), R)).card := card_biUnion_le
    _ ≤ ∑ m₁ ∈ range (R + 1), ∑ o₁ ∈ range (m₁ + (co + 1)),
          (((rowsL rp).filter (fun i => i.len = m₁ ∧ i.off = o₁ ∧ rp.short i = false ∧
            ellC rp i σb ≤ R - m₁ ∧ R - m₁ < rp.F.R i)).image fun i =>
              (Nat.pair (Encodable.encode i) (R - m₁), R)).card :=
        sum_le_sum fun _ _ => card_biUnion_le
    _ ≤ ∑ m₁ ∈ range (R + 1), ∑ o₁ ∈ range (m₁ + (co + 1)),
          ((rowsL rp).filter (fun i => i.len = m₁ ∧ i.off = o₁ ∧ rp.short i = false ∧
            ellC rp i σb ≤ R - m₁ ∧ R - m₁ < rp.F.R i)).card :=
        sum_le_sum fun _ _ => sum_le_sum fun _ _ => card_image_le

end Helpers

variable {d : ℕ}

/-- Keep every physical gate, even when a comparison sets that row to
one. A gate still belongs to either the live booked rows or the static
rows at its own length and offset. -/
private theorem cover (x : Instc d) (L : Plan d) (w : Word d x.t) (s : D6.Status x)
    (u : D6.Index d x.t → Bool) (n o r : ℕ) (σ : x.V → Bool) :
    let q := { D6.auxiliary x w L s with stat := u }
    (active (x := x) (D6.actual x w L s) n o r σ).card ≤
      (active (x := x) q n o r σ).card +
        ((rowsV d x.t 1 (D0.roles d)).filter fun i =>
          u i = true ∧ i.len = n ∧ i.off = o).card := by
  classical
  intro q
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro i hi
  obtain ⟨hi,hm,ho,hs,he,hr⟩ := mem_filter.mp hi
  obtain ⟨hv,ht⟩ := mem_filter.mp hi
  by_cases hu : u i = true
  · exact mem_union_right _ (mem_filter.mpr ⟨hv,hu,hm,ho⟩)
  apply mem_union_left
  have hne : D6.weight x w i (D6.physical x w i) ≠ 1 := of_decide_eq_false ht
  have heq : D6.physical x w i = D6.book x w i := by
    cases h : D6.physical x w i with
    | none => exact (hne (by rw [h]; rfl)).elim
    | some a => exact h.symm.trans (D6.book_eq x w i a h hne)
  rw [D6.common_level x w L s i heq σ] at he
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨hv,Bool.eq_false_iff.mpr hu⟩,hm,ho,?_,he,?_⟩
  · simpa only [q,D6.actual,D6.auxiliary,D6.represent,heq] using hs
  · simpa only [q,D6.actual,D6.auxiliary,D6.represent,SCLevels.LvRows.R,D6.frame,heq] using hr

section Reduction
open SCLevels SCLevelsN1518
variable (hd : 2 ≤ d) (x : Instc d) (w : Word d x.t) (rp : D6.Rep x)
  (u : D6.Index d x.t → Bool)

/-- Restrict the existing label assignment and its multiplicity bound. -/
private theorem restrict_record (hu : ∀ i, rp.stat i = true → u i = true)
    (hr : RowRecAt x.P.GS d x.t (bbOf x.P w) (D0.rawRows hd D0.initialCap)
      (D0.geometry hd) (D0.walkLen hd) (D0.labMult d) (D0.firstTest hd) (D0.markLoss hd) rp) :
    RowRecAt x.P.GS d x.t (bbOf x.P w) (D0.rawRows hd D0.initialCap)
      (D0.geometry hd) (D0.walkLen hd) (D0.labMult d) (D0.firstTest hd) (D0.markLoss hd) { rp with stat := u } := by
  dsimp only [RowRecAt,D0.rawRows] at hr ⊢
  intro n o
  let J := winLongRows { rp with stat := u } n o
  let J₀ := winLongRows rp n o
  have hJ : J ⊆ J₀ := by
    intro i hi
    obtain ⟨hi,h⟩ := mem_filter.mp hi
    obtain ⟨hv,hf⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hv,Bool.eq_false_iff.mpr fun ht =>
      Bool.eq_false_iff.mp hf (hu i ht)⟩,h⟩
  let f (i : {i // i ∈ J}) : {i // i ∈ J₀} := ⟨i.1,hJ i.2⟩
  let g (l : ℕ) (y : {y : {i // i ∈ J} × Fin 3 // l < rp.F.R y.1.1}) :
      {z : {i // i ∈ J₀} × Fin 3 // l < rp.F.R z.1.1} := ⟨(f y.1.1,y.1.2),y.2⟩
  obtain ⟨Λ,ft,de,Ls,lab,hok,hlo,heq,hr,hu,hm⟩ := hr n o
  let _ := de
  refine ⟨Λ,ft,de,Ls,fun l y => lab l (g l y),hok,?_,?_,?_,?_,?_⟩
  · exact fun i hi => hlo i (hJ hi)
  · exact fun l hl y => heq l hl (f y.1,y.2)
  · exact fun r hN σ i => hr r hN σ (f i)
  · exact fun r hN σ y => hu r hN σ (f y.1,y.2)
  · intro l hl α
    apply le_trans _ (hm l hl α)
    apply card_le_card_of_injOn (g l)
    · intro y hy
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2⟩
    · intro y _ z _ h
      exact Subtype.ext (Prod.ext (Subtype.ext (congrArg (fun a => a.val.1.val) h))
        (congrArg (fun a => a.val.2) h))

end Reduction

private def LevelPrice (hd : 2 ≤ d) (ε : ℝ) (x : Instc d) (w : Word d x.t) (rp : D6.Rep x) :=
  ∀ ν : (x.V → Bool) → ℝ, (∀ σ, 0 ≤ ν σ) → ∑ σ, ν σ = 1 →
    (∀ σ, SCCutsPre.muC x.P.GS d σ = 0 → ν σ = 0) → ∀ (n o r : ℕ),
    ∑ σ, ν σ * ((active (x := x) rp n o r σ).card : ℝ) ≤
      D0.perLevel hd * Real.exp ((D0.perLevel hd + D0.coeff3 hd 1) * r) *
        (SCLevels.zN5 x.P.GS d (SCLevels.bbList (bbOf x.P w) x.t) +
          SCProb.kl ν (SCCutsPre.muC x.P.GS d)) +
        D0.coeff3 hd 1 * Real.exp (n + D0.coeff3 hd 1 * r) * Probe2A5.zWord x.P (D0.path hd ε) w

private theorem level_price (hd : 2 ≤ d) (ε : ℝ) (x : Instc d)
    (L : Plan d) (w : Word d x.t) (hw : (x.P.bareRun w).isSome) (s : D6.Status x)
    (u : D6.Index d x.t → Bool)
    (hc : PerLevelN18 x.P (D0.perLevel hd) w { D6.auxiliary x w L s with stat := u })
    (hunits : ∀ n o : ℕ,
      (((rowsV d x.t 1 (D0.roles d)).filter
        (fun i => u i = true ∧ i.len = n ∧ i.off = o)).card : ℝ) ≤
        D0.coeff3 hd 1 * Real.exp (1*n) *
          D0.rowPath hd x.V x.P.GS (SCLevels.bbList (bbOf x.P w) x.t)) :
    LevelPrice hd ε x w (D6.actual x w L s) := by
  classical
  intro ν hn hv ha n o r
  let A := (rowsV d x.t 1 (D0.roles d)).filter fun i => u i = true ∧ i.len = n ∧ i.off = o
  have hh : (A.card : ℝ) ≤ D0.coeff3 hd 1 * Real.exp (1*n) *
      D0.rowPath hd x.V x.P.GS (SCLevels.bbList (bbOf x.P w) x.t) := hunits n o
  rw [one_mul,(ConcreteD.N.bb_backbone_proof x.P w hw).2] at hh
  have hpath := (D0.path_bounds hd ε).2.2 x.V x.P.GS x.P.GS_degree_le (SCGreen.barePath x.P w).reverse
  have hnn := D0.coeff3_nonneg hd 1
  have he : Real.exp n ≤ Real.exp (n + D0.coeff3 hd 1 * r) :=
    Real.exp_le_exp.mpr (le_add_of_nonneg_right (mul_nonneg hnn (Nat.cast_nonneg r)))
  have hz := zero_le_one.trans (P15.row_path_one hd x (SCGreen.barePath x.P w).reverse)
  have hm : D0.perLevel hd ≤ D0.perLevel hd + D0.coeff3 hd 1 := le_add_of_nonneg_right hnn
  have he' := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α := ℝ) r))
  have hK := SCProb.kl_nonneg_of_le ν _ hn (SCLevels.muC_nonneg x.P.GS hd) ha
    (by rw [SCLevels.muC_sum x.P.GS hd,hv])
  have hpos := add_nonneg (zero_le_one.trans (SCLevels.zN5_ge_one x.P.GS hd x.P.GS_degree_le
    (SCLevels.bbList (bbOf x.P w) x.t))) hK
  refine le_trans ?_ (add_le_add ((hc ν hn hv ha n o r).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he' (D0.perLevel_pos hd).le) hpos))
    (hh.trans (mul_le_mul (mul_le_mul_of_nonneg_left he hnn) hpath hz (by positivity))))
  conv_rhs => rhs; rw [← one_mul (A.card : ℝ),← hv,sum_mul]
  rw [← sum_add_distrib]
  refine sum_le_sum fun σ _ => ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hn σ)
  exact (Nat.cast_le.mpr (cover x L w s u n o r σ)).trans (by rw [Nat.cast_add]; exact le_rfl)

section Deep
variable (hd : 2 ≤ d) (ε : ℝ) (x : Instc d) (w : Word d x.t)

/-- The number of starts and roles in one layer, compared with the path
budget after the first possible test. -/
def affordable : Prop :=
  (((x.t+1) * (D0.roles d + d) : ℕ) : ℝ) ≤
    D0.coeff3 hd 1 * Real.exp (D0.coeff3 hd 1 * D0.firstTest hd) *
      Probe2A5.zWord x.P (D0.path hd ε) w

private theorem deep_price (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (L : Plan d) (s : D6.Status x)
    (hdeep : ¬ affordable hd ε x w → DeepBound hd x w (D6.actual x w L s)) :
    LevelPrice hd ε x w (D6.actual x w L s) := by
  classical
  intro ν hn hv ha n o r
  let A := active (x := x) (D6.actual x w L s) n o r
  let C := D0.coeff3 hd 1
  let E := Real.exp (C * r)
  let Z := Probe2A5.zWord x.P (D0.path hd ε) w
  let B := C * Real.exp (n + C*r) * Z
  have hc : 0 ≤ C := D0.coeff3_nonneg hd 1
  have hz : 0 ≤ Z := zero_le_one.trans
    (((D0.path_cost hd ε).choose_spec.choose_spec.2 x.V x.P.GS x.P.GS_degree_le).1 _)
  have hZ₅ := zero_le_one.trans
    (SCLevels.zN5_ge_one x.P.GS hd x.P.GS_degree_le (SCLevels.bbList (bbOf x.P w) x.t))
  have hK := SCProb.kl_nonneg_of_le ν _ hn (SCLevels.muC_nonneg x.P.GS hd) ha
    (by rw [SCLevels.muC_sum x.P.GS hd, hv])
  have hdirect (hu : ∀ σ, ((A σ).card : ℝ) ≤ B) :
      ∑ σ, ν σ * ((A σ).card : ℝ) ≤ B := by
    simpa only [← sum_mul,hv,one_mul] using
      (sum_le_sum (s := univ) fun σ _ => mul_le_mul_of_nonneg_left (hu σ) (hn σ))
  have hnn := mul_nonneg (mul_nonneg (D0.perLevel_pos hd).le
    (Real.exp_pos ((D0.perLevel hd + D0.coeff3 hd 1) * r)).le) (add_nonneg hZ₅ hK)
  by_cases hN : D0.firstTest hd ≤ r
  · by_cases hp : affordable hd ε x w
    · apply le_add_of_nonneg_of_le hnn
      apply hdirect
      intro σ
      apply le_trans (Nat.cast_le.mpr (P15.count_layer (n := n) (o := o) _ (by
        intro i hi
        exact ⟨(mem_filter.mp hi).2.1,(mem_filter.mp hi).2.2.1⟩)))
      apply hp.trans
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (le_add_of_nonneg_of_le (Nat.cast_nonneg n)
          (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hN) hc))) hc) hz
    have hs := P15.scaled_layer_price hd x ht w hw 1 zero_lt_one n o
    rw [one_mul,(ConcreteD.N.bb_backbone_proof x.P w hw).2] at hs
    have hpath := (D0.path_bounds hd ε).2.2 x.V x.P.GS x.P.GS_degree_le
      (SCGreen.barePath x.P w).reverse
    let cost (i : D6.Index d x.t) := E * (((d : ℝ)+1)*D6.weight x w i (D6.placed x w i))
    have he : 0 ≤ E := (Real.exp_pos _).le
    have hcost : ∑ i ∈ P15.layer d x.t n o, cost i ≤ B := by
      unfold cost B
      rw [← mul_sum,← mul_sum,Real.exp_add]
      apply le_trans (mul_le_mul_of_nonneg_left
        (hs.trans (mul_le_mul_of_nonneg_left hpath (mul_nonneg hc (Real.exp_pos _).le))) he)
      unfold E C Z Probe2A5.zWord
      exact le_of_eq (by ring)
    apply le_trans _ (add_le_add (hdeep hp ν hn hv ha n o r hN) (le_refl B))
    conv_rhs => rhs; rw [← one_mul B,← hv,sum_mul]
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro σ _
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hn σ)
    let S := (A σ).filter fun i => ¬ deep hd x w r i
    have hsub : S ⊆ P15.layer d x.t n o := by
      intro i hi
      obtain ⟨hi,h₁,h₂,_⟩ := mem_filter.mp (mem_filter.mp hi).1
      exact mem_filter.mpr ⟨(mem_filter.mp hi).1,h₁,h₂⟩
    have hcard : (S.card : ℝ) ≤ B := by
      apply le_trans _ hcost
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ =>
        mul_nonneg he (mul_nonneg (by positivity) (P15.weight_nn hd x w i _))))
      rw [← mul_one (S.card : ℝ),← nsmul_eq_mul,← sum_const]
      exact sum_le_sum fun _ hi => le_of_not_gt (mem_filter.mp hi).2
    apply le_trans _ (add_le_add (le_refl _) hcard)
    exact le_of_eq (by rw [← Nat.cast_add,card_filter_add_card_filter_not])
  · apply le_add_of_nonneg_of_le hnn
    apply hdirect
    intro σ
    have hem : A σ = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨_,_,_,_,he,hr⟩ := mem_filter.mp hi
      obtain ⟨_,h₁,h₂,_⟩ := (D6.gate_iff x w hd L (D6.physical x w) s i σ hr).mp he
      exact hN (h₁.trans h₂)
    rw [hem,card_empty,Nat.cast_zero]
    exact mul_nonneg (mul_nonneg hc (Real.exp_pos _).le) hz

end Deep

private theorem aggregated (hd : 2 ≤ d) (ε : ℝ) (x : Instc d) (w : Word d x.t)
    (hw : (x.P.bareRun w).isSome) (rp : D6.Rep x)
    (hES : EllOnS4 x.P rp) (hN18 : LevelPrice hd ε x w rp)
    (ν : Finset x.V → ℝ) (hν : Probe2A5.ProbAC ν (Hid2.spinLaw x.P)) (R : ℕ) :
    let C := D0.perLevel hd + D0.coeff3 hd 1
    let K := (((1 : ℕ) : ℝ) + 1) * (max C 0 + 2)
    ∑ σ, ν σ * (RD14L.evCnt (evRows rp (bv σ)) R : ℝ) ≤
      K * Real.exp (K * R) * (SCProb.kl ν (Hid2.spinLaw x.P) +
        (Probe2A5.zWord x.P (D0.path hd ε) w + Probe2A5.biasBare x.P w)) := by
  classical
  let co : ℕ := 1
  let C := D0.perLevel hd + D0.coeff3 hd 1
  set M : ℝ := max C 0
  have hM0 : 0 ≤ M := le_max_right _ _
  set C18 : ℝ := ((co : ℝ) + 1) * (M + 2)
  have hC18_0 : 0 ≤ C18 := by positivity
  obtain ⟨νB, hνB0, hνB1, hνBac, hkl_eq, hE_eq⟩ := lift_spinLaw_to_muC hd x.P ν hν
  have hZ5_0 : 0 ≤ SCLevels.zN5 x.P.GS d (SCLevels.bbList (bbOf x.P w) x.t) :=
    zero_le_one.trans (SCLevels.zN5_ge_one x.P.GS hd x.P.GS_degree_le _)
  have hprob := SCProb.hcMu_prob x.P.GS (fun _ => lamc d) (fun _ => (lamc_pos hd).le)
  have hkl_0 : 0 ≤ SCProb.kl νB (SCCutsPre.muC x.P.GS d) :=
    SCProb.kl_nonneg_of_le νB _ hνB0 hprob.1 hνBac
      (by change ∑ σ, SCProb.hcMu x.P.GS _ σ ≤ _; rw [hprob.2, hνB1])
  have hZK_0 : 0 ≤ SCLevels.zN5 x.P.GS d (SCLevels.bbList (bbOf x.P w) x.t) +
      SCProb.kl νB (SCCutsPre.muC x.P.GS d) := add_nonneg hZ5_0 hkl_0
  have hZ5_le : SCLevels.zN5 x.P.GS d (SCLevels.bbList (bbOf x.P w) x.t) ≤
      Probe2A5.zWord x.P (D0.path hd ε) w := by
    rw [(ConcreteD.N.bb_backbone_proof x.P w hw).2]
    exact D0.path_N5 hd ε x.V x.P.GS x.P.GS_degree_le (SCGreen.barePath x.P w).reverse
  have hbias_0 : 0 ≤ Probe2A5.biasBare x.P w := Probe2A5.biasBare_nonneg x.P w
  set RHS_ZK : ℝ := SCProb.kl ν (Hid2.spinLaw x.P) + (Probe2A5.zWord x.P (D0.path hd ε) w + Probe2A5.biasBare x.P w)
  have hZK_le : SCLevels.zN5 x.P.GS d (SCLevels.bbList (bbOf x.P w) x.t) +
      SCProb.kl νB (SCCutsPre.muC x.P.GS d) ≤ RHS_ZK := by
    rw [hkl_eq]
    change _ ≤ SCProb.kl ν (Hid2.spinLaw x.P) + _
    linarith
  have hRHS_0 : 0 ≤ RHS_ZK := le_trans hZK_0 hZK_le
  let cnt : ℕ → ℕ → ℕ → (x.V → Bool) → ℝ := fun m₁ o₁ r σb =>
    (((rowsL rp).filter (fun i => i.len = m₁ ∧ i.off = o₁ ∧ rp.short i = false ∧
      ellC rp i σb ≤ r ∧ r < rp.F.R i)).card : ℝ)
  have hcnt_loc : ∀ m₁ o₁ r (σb : x.V → Bool), cnt m₁ o₁ r σb = cnt m₁ o₁ r (restrictS4 x.P.S σb) := by
    intro m₁ o₁ r σb
    dsimp only [cnt]
    congr 2
    ext i
    simp only [mem_filter]
    constructor
    · rintro ⟨hiL, h1, h2, hsh, h3, h4⟩
      exact ⟨hiL, h1, h2, hsh, hES i hiL hsh σb ▸ h3, h4⟩
    · rintro ⟨hiL, h1, h2, hsh, h3, h4⟩
      exact ⟨hiL, h1, h2, hsh, (hES i hiL hsh σb).symm ▸ h3, h4⟩
  have hper : ∀ m₁ o₁ : ℕ, m₁ ≤ R →
      ∑ σ : Finset x.V, ν σ * cnt m₁ o₁ (R - m₁) (bv σ) ≤
        M * Real.exp (M * (R : ℝ)) * RHS_ZK := by
    intro m₁ o₁ hm
    rw [← hE_eq (cnt m₁ o₁ (R - m₁)) (hcnt_loc m₁ o₁ (R - m₁))]
    have hb := (D0.perLevel_pos hd).le
    have hc := D0.coeff3_nonneg hd 1
    have hc1 : 1 ≤ D0.coeff3 hd 1 := by
      have h := (D0.comparison hd).choose_spec.1.trans (coeff_cmp hd)
      rwa [abs_of_nonneg hc] at h
    have hle : D0.perLevel hd + D0.coeff3 hd 1 ≤ M := le_max_left _ _
    have hm1 : 1 ≤ M := (hc1.trans (le_add_of_nonneg_left hb)).trans (le_max_left _ _)
    have hz : Probe2A5.zWord x.P (D0.path hd ε) w ≤ RHS_ZK := by
      rw [hkl_eq] at hkl_0
      exact le_add_of_nonneg_of_le hkl_0 (le_add_of_nonneg_right hbias_0)
    have hrle : ((R - m₁ : ℕ) : ℝ) ≤ R := Nat.cast_le.mpr (Nat.sub_le R m₁)
    have h₁ := Real.exp_le_exp.mpr (mul_le_mul hle hrle (Nat.cast_nonneg _) hM0)
    have h₂ : Real.exp ((m₁:ℝ) + D0.coeff3 hd 1 * ((R - m₁ : ℕ) : ℝ)) ≤
        Real.exp (M * R) := by
      have hcM : D0.coeff3 hd 1 ≤ M :=
        (le_add_of_nonneg_left hb).trans (le_max_left _ _)
      rw [Real.exp_le_exp, Nat.cast_sub hm]
      linarith only [mul_le_mul_of_nonneg_right hm1 (Nat.cast_nonneg (α := ℝ) m₁),
        mul_le_mul_of_nonneg_right hcM (sub_nonneg.mpr (Nat.cast_le.mpr hm))]
    apply (hN18 νB hνB0 hνB1 hνBac m₁ o₁ (R - m₁)).trans
    have he : M = D0.perLevel hd + D0.coeff3 hd 1 := max_eq_left (add_nonneg hb hc)
    conv_rhs => lhs; lhs; rw [he]
    conv_rhs => rw [add_mul (D0.perLevel hd) (D0.coeff3 hd 1),add_mul (D0.perLevel hd * _)]
    exact add_le_add
      (mul_le_mul (mul_le_mul_of_nonneg_left h₁ hb) hZK_le hZK_0 (by positivity))
      (mul_le_mul (mul_le_mul_of_nonneg_left h₂ hc) hz (hZ5_0.trans hZ5_le) (by positivity))
  have hpt : ∀ σ : Finset x.V,
      (RD14L.evCnt (evRows rp (bv σ)) R : ℝ) ≤
        ∑ m₁ ∈ range (R + 1), ∑ o₁ ∈ range (m₁ + (co + 1)), cnt m₁ o₁ (R - m₁) (bv σ) := by
    intro σ
    have hnat := evCnt_evRows_le rp (bv σ) R
    have hcast : (RD14L.evCnt (evRows rp (bv σ)) R : ℝ) ≤
        ((∑ m₁ ∈ range (R + 1), ∑ o₁ ∈ range (m₁ + (co + 1)),
          ((rowsL rp).filter (fun i => i.len = m₁ ∧ i.off = o₁ ∧ rp.short i = false ∧
            ellC rp i (bv σ) ≤ R - m₁ ∧ R - m₁ < rp.F.R i)).card : ℕ) : ℝ) := by
      exact_mod_cast hnat
    simpa only [cnt, Nat.cast_sum] using hcast
  have hswap :
      ∑ σ : Finset x.V, ν σ *
          (∑ m₁ ∈ range (R + 1), ∑ o₁ ∈ range (m₁ + (co + 1)), cnt m₁ o₁ (R - m₁) (bv σ)) =
        ∑ m₁ ∈ range (R + 1), ∑ o₁ ∈ range (m₁ + (co + 1)),
          ∑ σ : Finset x.V, ν σ * cnt m₁ o₁ (R - m₁) (bv σ) := by
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun m₁ _ => ?_
    rw [sum_comm]
  have hpair_sum :
      ∑ m₁ ∈ range (R + 1), ((m₁ + (co + 1) : ℕ) : ℝ) ≤
        ((co : ℝ) + 1) * ((R : ℝ) + 1) ^ 2 := by
    calc ∑ m₁ ∈ range (R + 1), ((m₁ + (co + 1) : ℕ) : ℝ)
        ≤ ∑ _m₁ ∈ range (R + 1), (((co : ℝ) + 1) * ((R : ℝ) + 1)) := by
          refine sum_le_sum fun m₁ hm₁ => ?_
          have hm1 : (m₁ : ℝ) ≤ (R : ℝ) := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hm₁)
          push_cast
          have hco0 : (0 : ℝ) ≤ (co : ℝ) := Nat.cast_nonneg _
          have hR0 : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg _
          nlinarith
      _ = ((co : ℝ) + 1) * ((R : ℝ) + 1) ^ 2 := by
          rw [sum_const, card_range, nsmul_eq_mul]
          push_cast
          ring
  have hexp2 : ((R : ℝ) + 1) ^ 2 ≤ Real.exp (2 * (R : ℝ)) := by
    have h1 : (R : ℝ) + 1 ≤ Real.exp (R : ℝ) := Real.add_one_le_exp (R : ℝ)
    calc ((R : ℝ) + 1) ^ 2 ≤ (Real.exp (R : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ = Real.exp (2 * (R : ℝ)) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
  have hM_le : ((co : ℝ) + 1) * M ≤ C18 := by
    dsimp only [C18]
    have hco1 : (0 : ℝ) ≤ (co : ℝ) + 1 := by positivity
    nlinarith
  have hM2_le : M + 2 ≤ C18 := by
    dsimp only [C18]
    have hco0 : (0 : ℝ) ≤ (co : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hbase_nn : 0 ≤ M * Real.exp (M * (R : ℝ)) * RHS_ZK :=
    mul_nonneg (mul_nonneg hM0 (Real.exp_pos _).le) hRHS_0
  calc ∑ σ : Finset x.V, ν σ * (RD14L.evCnt (evRows rp (bv σ)) R : ℝ)
      ≤ ∑ σ : Finset x.V, ν σ *
          (∑ m₁ ∈ range (R + 1), ∑ o₁ ∈ range (m₁ + (co + 1)), cnt m₁ o₁ (R - m₁) (bv σ)) :=
        sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hpt σ) (hν.1 σ)
    _ = ∑ m₁ ∈ range (R + 1), ∑ o₁ ∈ range (m₁ + (co + 1)),
          ∑ σ : Finset x.V, ν σ * cnt m₁ o₁ (R - m₁) (bv σ) := hswap
    _ ≤ ∑ m₁ ∈ range (R + 1), ∑ _o₁ ∈ range (m₁ + (co + 1)),
          (M * Real.exp (M * (R : ℝ)) * RHS_ZK) :=
        sum_le_sum fun m₁ hm => sum_le_sum fun o₁ _ => hper m₁ o₁ (Nat.le_of_lt_succ (mem_range.mp hm))
    _ = (∑ m₁ ∈ range (R + 1), ((m₁ + (co + 1) : ℕ) : ℝ)) *
          (M * Real.exp (M * (R : ℝ)) * RHS_ZK) := by
        simp_rw [sum_const, card_range, nsmul_eq_mul]
        rw [← sum_mul]
    _ ≤ (((co : ℝ) + 1) * ((R : ℝ) + 1) ^ 2) *
          (M * Real.exp (M * (R : ℝ)) * RHS_ZK) :=
        mul_le_mul_of_nonneg_right hpair_sum hbase_nn
    _ ≤ (((co : ℝ) + 1) * Real.exp (2 * (R : ℝ))) *
          (M * Real.exp (M * (R : ℝ)) * RHS_ZK) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hexp2 (by positivity)) hbase_nn
    _ = (((co : ℝ) + 1) * M) * Real.exp ((M + 2) * (R : ℝ)) * RHS_ZK := by
        rw [show (M + 2) * (R : ℝ) = 2 * (R : ℝ) + M * (R : ℝ) by ring, Real.exp_add]
        ring
    _ ≤ C18 * Real.exp (C18 * (R : ℝ)) * RHS_ZK := by
        refine mul_le_mul_of_nonneg_right ?_ hRHS_0
        refine mul_le_mul hM_le (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le hC18_0
        exact mul_le_mul_of_nonneg_right hM2_le (Nat.cast_nonneg _)

private theorem rows (hd : 2 ≤ d) (ε : ℝ) (L : Plan d) (p : Par) (x : Instc d)
    (hc : ∀ w, (x.P.bareRun w).isSome → ∀ s, LevelPrice hd ε x w (D6.actual x w L s)) :
    RD14L.StatN18 x.P (Probe2A5.zWord x.P (D0.path hd ε))
      (((D0.rows hd ε).co + 1 : ℝ) * (max (D0.perLevel hd + D0.coeff3 hd 1) 0 + 2))
      (D10.prob L p x) (D10.rowTokens L p x) := by
  intro w hw τ ν hν r
  let s := D6.readStatus x L p τ
  exact aggregated hd ε x w hw (D6.actual x w L s)
    (D6.ell_on_S x w L (D6.physical x w) s) (hc w hw s) ν hν r

end CritFPTAS.CA1V2J.P19
end

noncomputable section
namespace CritFPTAS.CA1V2J
open Finset MeasureTheory AH ReadoutAsm CA2 SC.Phi RD14L

set_option maxHeartbeats 420000
set_option maxRecDepth 4096

variable {d m : ℕ}
namespace P19
section
variable (L : Plan d) (p : Par) (x : Instc d)

/-- Both draws and the shared promotion table are finite coordinates. -/
private theorem observed_meas {β : Type} [MeasurableSpace β] (f : D6.Draw x → β) :
    Measurable (fun η : Ω L p x => f (D6.observed x L p η.1)) := by
  let X := D6.hidden x L p
  let read (q : Finset x.V × Finset x.V × (X.toV2.St → Bool)) :=
    f ⟨q.1,q.2.1,D6.statusOf x X q.2.2⟩
  have ht : Measurable (fun η : D6.Sample L p x => (η.1,η.2.1,η.2.2.1)) :=
    measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_snd)))
  exact (measurable_of_finite read).comp (ht.comp measurable_fst)

private theorem success (w : Word d x.t) (ρ : Fin x.t → Fin m)
    (j : Fin x.t) (b : D10.Trial) (s : D10.Code d) :
    MeasurableSet {η | succ L p x w ρ η j b s} := by
  classical
  let f (a : D6.Draw x) := ∃ i ∈ (univ : Finset (Idx p x)).toList.filterMap
      (D10.issue L p x w a),
    (if i.trial.val < 4 then trace x w (Fin.rev j).val = some i.site
     else j.val = 0 ∧ trace x w x.t = some i.site) ∧ i.trial = b ∧ i.code = s
  have hh := observed_meas L p x (fun a => decide (f a))
  have hs := (measurableSet_singleton true).preimage hh
  change MeasurableSet {η | f (D10.observe L p x η)}
  simpa only [D10.observe,Set.preimage,Set.mem_singleton_iff,decide_eq_true_eq] using hs

end
end P19

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => plan hd Q ε h
local notation "D₀" => make hd Q ε h p x
local notation "A₀" => aux hd Q ε h p x

namespace P19

private theorem path_one (w : Word d x.t) : 1 ≤ (A₀).count.Z w :=
  ((z_proof hd Q ε h).choose_spec.choose_spec.2 x.V x.P.GS x.P.GS_degree_le).1 _

end P19

namespace funding

theorem path_proof (_hx : OK (L₀).K ε p x) :
    (A₀).count.Z = Probe2A5.zWord x.P (Z hd Q ε h) := rfl

theorem ends_proof (_hx : OK (L₀).K ε p x) :
    ∀ w σ τ, (1,1) ∈ (A₀).count.stat w σ τ ∧ (2*x.t+1,1) ∈ (A₀).count.stat w σ τ := by
  intro w σ τ
  change (1,1) ∈ D10.stat L₀ p x w σ τ ∧ (2*x.t+1,1) ∈ D10.stat L₀ p x w σ τ
  unfold D10.stat SlotD7Diag.plusD D10.supplement
  exact ⟨mem_union_right _ (mem_image.mpr ⟨(0,1),mem_union_left _ (by simp [SlotD7Diag.ends]),rfl⟩),
    mem_union_right _ (mem_image.mpr ⟨(x.t,1),mem_union_left _ (by simp [SlotD7Diag.ends]),rfl⟩)⟩

theorem hlaw_proof (hx : OK (L₀).K ε p x) :
    (∀ a, 0 ≤ (sys (D₀)).hLaw a) ∧ ∑ a, (sys (D₀)).hLaw a ≤ 1 := by
  have ha := hx.2.2.2.2.1
  let M := (D₀).kit.model.base
  have hw := RD4L.w_law (Nout (Name L₀ p x))
  refine ⟨AH.N.RD8S.hLaw_nonneg M ha.1.le ha.2.1.le hw.1 (fun _ => zero_le_one), ?_⟩
  exact (AH.N.RD8S.hLaw_sum M p.ξ hw.2.1 (Nat.succ_ne_zero 1)
    (by change (∑ _ : Unit, (1:ℝ)) = 1; simp)).le

theorem succMeas_proof (_hx : OK (L₀).K ε p x) : SuccMeas (sys (D₀)) := by
  intro w ρ _ j i s
  exact P19.success L₀ p x w ρ j i s

theorem geo_proof (_hx : OK (L₀).K ε p x) :
    GeoCount x.P (A₀).count.Z (Cg hd Q ε h) (A₀).count.geo := by
  intro w hw r
  have hle : (D0.n5 hd).choose ≤ Cg hd Q ε h :=
    le_add_of_nonneg_right (D0.supplement_pos hd ε).le
  exact (P19.geo_count hd ε x (L₀).stepRadius (cutL p.CQ x.n x.s) w hw r).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul hle
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg r)))
      (Real.exp_pos _).le (CA1V2J.geo_proof hd Q ε h))
      (zero_le_one.trans (P19.path_one hd Q ε h p x w)))

theorem spin_proof (_hx : OK (L₀).K ε p x) : SpinLawProb (A₀).count.prob :=
  ((rd14_spinDisint_d6 hd (SCB26.N.muPhi2_disint hd)).1
    x.V _ (P15.grid_ok hd Q ε h p x) x.P (D6.hidden x L₀ p).toV2 (fun _ => le_max_left 1 _)).1

theorem disint_proof (_hx : OK (L₀).K ε p x) :
    SpinDisint (sys (D₀)).μΦ (A₀).count.spin (A₀).count.env (A₀).count.prob :=
  P15.redraw L₀ p x hd (P15.grid_ok hd Q ε h p x)

theorem statMeas_proof (_hx : OK (L₀).K ε p x) : StatMeas (A₀).count.spin (A₀).count.env (A₀).count.stat := by
  change StatMeas (D10.spin L₀ p x) (D10.environment L₀ p x) (D10.stat L₀ p x)
  apply SlotD7Diag.stat_meas
  intro w r
  exact P19.observed_meas L₀ p x (fun a => (evCnt (D6.events x w L₀ a ∪
    D10.shiftedDrawTokens L₀ p x w ⟨∅,a.redraw,a.status⟩) r : ℝ))

/-- Revision 5. Add the shifted (N18) count to any unshifted row count:
the token sets are unioned, the constants add. -/
theorem union_shifted (hx : OK (L₀).K ε p x)
    (h_shiftedN18 : RD14L.StatN18 x.P (Probe2A5.zWord x.P (D0.path hd ε)) (D0.statShift hd ε)
      (D10.prob (plan hd Q ε h) p x) (D10.shiftedTokens (plan hd Q ε h) p x))
    {C : ℝ} (hC : 0 ≤ C)
    (hrow : StatN18 x.P (Probe2A5.zWord x.P (D0.path hd ε)) C (D10.prob L₀ p x)
      (D10.rowTokens L₀ p x)) :
    StatN18 x.P (Probe2A5.zWord x.P (D0.path hd ε)) (C + D0.statShift hd ε)
      (D10.prob L₀ p x)
      (fun w σ τ => D10.rowTokens L₀ p x w σ τ ∪ D10.shiftedTokens L₀ p x w σ τ) := by
  have hS : 0 ≤ D0.statShift hd ε := D0.statShift_nonneg hd ε
  have hμ : SpinLawProb (D10.prob L₀ p x) := spin_proof hd Q ε h p x hx
  intro w hw τ ν hν r
  have h1 := hrow w hw τ ν hν r
  have h2 := h_shiftedN18 w hw τ ν hν r
  have hkl := SCProb.kl_nonneg_of_le ν (D10.prob L₀ p x τ) hν.1 (hμ.1 τ) hν.2.2
    (by rw [hμ.2 τ, hν.2.1])
  have hA : 0 ≤ SCProb.kl ν (D10.prob L₀ p x τ) +
      (Probe2A5.zWord x.P (D0.path hd ε) w + Probe2A5.biasBare x.P w) :=
    add_nonneg hkl (add_nonneg (zero_le_one.trans (P19.path_one hd Q ε h p x w))
      (Probe2A5.biasBare_nonneg x.P w))
  have hcnt : ∀ σ, (evCnt (D10.rowTokens L₀ p x w σ τ ∪ D10.shiftedTokens L₀ p x w σ τ) r : ℝ) ≤
      (evCnt (D10.rowTokens L₀ p x w σ τ) r : ℝ) + (evCnt (D10.shiftedTokens L₀ p x w σ τ) r : ℝ) := by
    intro σ
    unfold evCnt
    rw [filter_union]
    exact_mod_cast card_union_le _ _
  have hr : (0:ℝ) ≤ r := Nat.cast_nonneg r
  have e1 : Real.exp (C * r) ≤ Real.exp ((C + D0.statShift hd ε) * r) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hr)
  have e2 : Real.exp (D0.statShift hd ε * r) ≤ Real.exp ((C + D0.statShift hd ε) * r) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hr)
  calc
    _ ≤ ∑ σ, (ν σ * (evCnt (D10.rowTokens L₀ p x w σ τ) r : ℝ) +
          ν σ * (evCnt (D10.shiftedTokens L₀ p x w σ τ) r : ℝ)) :=
      sum_le_sum fun σ _ => by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (hcnt σ) (hν.1 σ)
    _ = _ := sum_add_distrib
    _ ≤ _ := add_le_add h1 h2
    _ ≤ _ := by
      rw [add_mul (C) (D0.statShift hd ε), add_mul (C * _) (D0.statShift hd ε * _)]
      exact add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e1 hC) hA)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e2 hS) hA)

/-- Revision 5. The statistical tokens are the unshifted row tokens, the
shifted level tokens (`D10.shiftedTokens`, (N18) at the prescribed shift
length, packets.md:100) and the deterministic supplement. The unshifted
rows are counted by `P19.rows`; the shifted count is
`P19S.shiftedN18_proof` (Revision 5(b)), at the constant `D0.statShift`. -/
private theorem combine_levels (hx : OK (L₀).K ε p x)
    (hlevel : ∀ w, (x.P.bareRun w).isSome → ∀ s,
      P19.LevelPrice hd ε x w (D6.actual x w L₀ s)) :
    StatN18 x.P (A₀).count.Z (C18 hd Q ε h) (A₀).count.prob (A₀).count.stat := by
  have ht : 1 ≤ x.t := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,ht⟩ := hx
    exact ht
  let C := ((D0.rows hd ε).co + 1 : ℝ) * (max (D0.perLevel hd + D0.coeff3 hd 1) 0 + 2)
  let J := D0.supplement hd ε - 2 * D0.coeff3 hd 1
  have hC : 0 ≤ C := mul_nonneg (by positivity) (add_nonneg (le_max_right _ _) (by norm_num))
  have hS : 0 ≤ D0.statShift hd ε := D0.statShift_nonneg hd ε
  have hJ : 0 ≤ J := (show 0 ≤ 1 + 2*(D0.n5 hd).choose by
    have := (D0.n5 hd).choose_spec.1
    positivity).trans (P19.bounds hd Q ε h).2.1
  have he : C18 hd Q ε h = (C + D0.statShift hd ε) + J := by
    have hc : (D0.rows hd ε).co = 1 := rfl
    unfold C18 D0.stat C J
    rw [max_eq_left (D0.perLevel_pos hd).le,
      max_eq_left (add_nonneg (D0.perLevel_pos hd).le (D0.coeff3_nonneg hd 1)),hc]
    push_cast
    ring
  have hμ : SpinLawProb (D10.prob L₀ p x) := spin_proof hd Q ε h p x hx
  -- Revision 5(b): the shifted (N18) count is proved (`CA1V2_P19_Shifted`), at the explicit
  -- constant `D0.statShift hd ε = D0.shift hd` (fixed before the inputs).
  have hU := union_shifted hd Q ε h p x hx (P19S.shiftedN18_proof hd Q ε h p x hx) hC
    (P19.rows hd ε L₀ p x hlevel)
  rw [he]
  exact SlotD7Diag.stat_count (P := x.P)
    (fun w σ τ => D10.rowTokens L₀ p x w σ τ ∪ D10.shiftedTokens L₀ p x w σ τ)
    (D10.supplement L₀ p x)
    (Probe2A5.zWord x.P (D0.path hd ε)) (D10.prob L₀ p x) (add_nonneg hC hS) hJ
    (fun w => zero_le_one.trans (P19.path_one hd Q ε h p x w))
    hμ hU (P19.supplement hd Q ε h p x ht)

/-- Only booked weights below exp(-C₃(1) r)/(d+1) can require the
stochastic estimate. At smaller path lengths even those are paid outright. -/
theorem n18_of_deep (hx : OK (L₀).K ε p x)
    (hb : ∀ w, (x.P.bareRun w).isSome → ¬ P19.affordable hd ε x w → ∀ s,
      P19.DeepBound hd x w (D6.actual x w L₀ s)) :
    StatN18 x.P (A₀).count.Z (C18 hd Q ε h) (A₀).count.prob (A₀).count.stat := by
  apply combine_levels hd Q ε h p x hx
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,ht⟩ := hx
  exact fun w hw s => P19.deep_price hd ε x w ht hw L₀ s fun hn => hb w hw hn s

/-- Only the length-zero rows at offset zero require a tilted
estimate. This test uses the original forward cuts before any window
stopping, balancing or truncation. -/
theorem n18_of_directional (hx : OK (L₀).K ε p x)
    (hb : ∀ w, (x.P.bareRun w).isSome → ¬ P19.affordable hd ε x w → ∀ s,
      P19.DirectionalBound hd x w (D6.actual x w L₀ s)) :
    StatN18 x.P (A₀).count.Z (C18 hd Q ε h) (A₀).count.prob (A₀).count.stat := by
  apply n18_of_deep hd Q ε h p x hx
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,ht⟩ := hx
  exact fun w hw hp s => P19.deep_of_directional hd x w L₀ s ht hw (hb w hw hp s)

/-- No cut or level hypothesis is needed in this range of path lengths. -/
theorem n18_of_length (hx : OK (L₀).K ε p x)
    (ht : (((x.t+1) * (D0.roles d + d) : ℕ) : ℝ) ≤
      D0.coeff3 hd 1 * Real.exp (D0.coeff3 hd 1 * D0.firstTest hd)) :
    StatN18 x.P (A₀).count.Z (C18 hd Q ε h) (A₀).count.prob (A₀).count.stat := by
  apply n18_of_deep hd Q ε h p x hx
  intro w _ hn
  exact (hn (ht.trans (le_mul_of_one_le_right ((Nat.cast_nonneg _).trans ht)
    (P19.path_one hd Q ε h p x w)))).elim

/-- An arbitrary length is allowed if the placed rows all clear the
weight threshold at the first test on the remaining paths. -/
theorem n18_of_weights (hx : OK (L₀).K ε p x)
    (ht : ∀ w, (x.P.bareRun w).isSome → ¬ P19.affordable hd ε x w →
      ∀ i ∈ ConcreteD.rowsV d x.t 1 (D0.roles d), ¬ P19.deep hd x w (D0.firstTest hd) i) :
    StatN18 x.P (A₀).count.Z (C18 hd Q ε h) (A₀).count.prob (A₀).count.stat := by
  classical
  apply n18_of_deep hd Q ε h p x hx
  intro w hw hp s ν hn hv ha n o r hN
  have he (σ : x.V → Bool) :
      (P19.active (x := x) (D6.actual x w L₀ s) n o r σ).filter (P19.deep hd x w r) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨hi,hdeep⟩ := mem_filter.mp hi
    apply ht w hw hp i (mem_filter.mp (mem_filter.mp hi).1).1
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hN) (D0.coeff3_nonneg hd 1)))
      (mul_nonneg (by positivity) (P15.weight_nn hd x w i _))) hdeep
  simp only [he,card_empty,Nat.cast_zero,mul_zero,sum_const_zero]
  have hK := SCProb.kl_nonneg_of_le ν _ hn (SCLevels.muC_nonneg x.P.GS hd) ha
    (by rw [SCLevels.muC_sum x.P.GS hd,hv])
  exact mul_nonneg (mul_nonneg (D0.perLevel_pos hd).le (Real.exp_pos _).le)
    (add_nonneg (zero_le_one.trans (SCLevels.zN5_ge_one x.P.GS hd x.P.GS_degree_le _)) hK)

/-- A row may be charged by a unit comparison or with its actual cut.
The physical event set is unchanged in either case. -/
theorem n18_of_comparison (hx : OK (L₀).K ε p x)
    (h_rep : ∀ w, (x.P.bareRun w).isSome → ∀ s, ∃ u : D6.Index d x.t → Bool,
      (∀ i, (D6.auxiliary x w L₀ s).stat i = true → u i = true) ∧
      ConcreteD.RepOK (P := x.P) (D0.rawRows hd D0.initialCap) w
        { D6.auxiliary x w L₀ s with stat := u }) :
    StatN18 x.P (A₀).count.Z (C18 hd Q ε h) (A₀).count.prob (A₀).count.stat := by
  apply combine_levels hd Q ε h p x hx
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,ht⟩ := hx
  intro w hw s
  obtain ⟨u,hu,hrep⟩ := h_rep w hw s
  have hr := P19.restrict_record hd x w _ u hu (P15.record hd x ht w hw L₀ s)
  exact P19.level_price hd ε x L₀ w hw s u
    ((D0.joint hd).choose_spec.choose_spec.2.2 x.P w hw _ hrep hr).2
    (hrep.2.2.2.2.1 1 zero_lt_one)

section Labels
open ConcreteD ConcreteD4 SCLevelsN1518

/-- A separate label bound can use the very same booked rows. Only the
unit count is taken from the cut certificate, at discount one. -/
theorem n18_of_labels (hx : OK (L₀).K ε p x)
    (hcount : ∀ w, (x.P.bareRun w).isSome → ∀ rp : D6.Rep x,
      RowRecAt x.P.GS d x.t (bbOf x.P w) (D0.rawRows hd D0.initialCap)
        (D0.geometry hd) (D0.walkLen hd) (D0.labMult d) (D0.firstTest hd) (D0.markLoss hd) rp →
      PerLevelN18 x.P (D0.perLevel hd) w rp) :
    StatN18 x.P (A₀).count.Z (C18 hd Q ε h) (A₀).count.prob (A₀).count.stat := by
  apply combine_levels hd Q ε h p x hx
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,ht⟩ := hx
  intro w hw s
  have hc := P15.certified_rows hd x ht w hw L₀ s D0.initialCap
  exact P19.level_price hd ε x L₀ w hw s (D6.auxiliary x w L₀ s).stat
    (hcount w hw _ (P15.record hd x ht w hw L₀ s)) (hc.2.2.2.2.1 1 zero_lt_one)

set_option linter.defProp false in
def labelBounds (hd : 2 ≤ d) :=
  perLevelN18_gen hd (openNodes_proof hd) (D0.rawRows hd D0.initialCap)
    (D0.geometry hd) (D0.walkLen hd) (D0.labMult d) (Nat.succ_pos _)
    (D0.geometry_ok hd) (D0.geometry_tree hd)

set_option linter.defProp false in
def labelRates (hd : 2 ≤ d) (hδ : D0.markLoss hd ≤ (labelBounds hd).choose) :=
  (labelBounds hd).choose_spec.2 _ (D0.markLoss_pos hd) hδ

/-- SCLevelsN1518.lean:783–798 needs only the three numerical comparisons,
independently of the constants for completing a promoted tree. -/
theorem n18_of_thresholds (hx : OK (L₀).K ε p x)
    (hδ : D0.markLoss hd ≤ (labelBounds hd).choose)
    (hN : (labelRates hd hδ).choose ≤ D0.firstTest hd)
    (hC : (labelRates hd hδ).choose_spec.choose ≤ D0.perLevel hd) :
    StatN18 x.P (A₀).count.Z (C18 hd Q ε h) (A₀).count.prob (A₀).count.stat := by
  apply n18_of_labels hd Q ε h p x hx
  intro w hw rp hr
  obtain ⟨_,hc,hlev⟩ := (labelRates hd hδ).choose_spec.choose_spec
  exact perLevelN18_mono_C hd hc.le hC (hlev _ hN x.P w hw rp hr)

end Labels

section Comparison
open ConcreteD SCLevels

/-- The weight and multiplicity estimates survive deleting any collection
of booked rows. Only the unit count and the individual cut tests depend
on the collection. -/
private theorem restrict_ok (w : Word d x.t) (rp : D6.Rep x)
    (hc : RepOK (P := x.P) (P15.Certs.certRows hd D0.initialCap) w rp)
    (u : D6.Index d x.t → Bool) (hu : ∀ i, rp.stat i = true → u i = true)
    (hf : ∀ i ∈ rowsL { rp with stat := u }, P15.Fits hd x w rp D0.initialCap i)
    (hprice : ∀ η : ℝ, 0 < η → ∀ n o : ℕ,
      (((rowsV d x.t 1 (D0.roles d)).filter
        (fun i => u i = true ∧ i.len = n ∧ i.off = o)).card : ℝ) ≤
        D0.coeff3 hd η * Real.exp (η * n) *
          D0.rowPath hd x.V x.P.GS (bbList (bbOf x.P w) x.t)) :
    RepOK (P := x.P) (D0.rawRows hd D0.initialCap) w { rp with stat := u } := by
  have hsub : rowsL { rp with stat := u } ⊆ rowsL rp := by
    intro i hi
    obtain ⟨hv,h⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hv,Bool.eq_false_iff.mpr fun h' => Bool.eq_false_iff.mp h (hu i h')⟩
  dsimp only [RepOK,P15.Certs.certRows,D0.rawRows] at hc ⊢
  obtain ⟨hrow,hy,hm,hw,_,_⟩ := hc
  refine ⟨fun i hi => (hf i hi).1,fun i hi => hy i (hsub hi),
    ?_,?_,hprice,fun i hi => (hf i hi).2⟩
  · intro n o j
    apply le_trans _ (hm n o j)
    refine sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hsub) ?_
    intro i _ _
    unfold Probe3LEVELS.ind
    split <;> norm_num
  · intro η hη n o
    apply le_trans _ (hw η hη n o)
    refine sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hsub) ?_
    intro i hi _
    exact (V0c_nonneg x.P.GS hd x.P.GS_degree_le _).trans (hrow i (mem_filter.mp hi).1).wlo

/-- The very same unit budget as in P15 suffices for all tilted counts. -/
theorem n18_of_units (hx : OK (L₀).K ε p x)
    (hu : ∀ w, (x.P.bareRun w).isSome → ∀ s,
      P15.UnitsFit hd ε x w (D6.auxiliary x w L₀ s)) :
    StatN18 x.P (A₀).count.Z (C18 hd Q ε h) (A₀).count.prob (A₀).count.stat := by
  apply n18_of_comparison hd Q ε h p x hx
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,ht⟩ := hx
  intro w hw s
  let rp := D6.auxiliary x w L₀ s
  let u := (P15.select hd ε x w rp).stat
  have hm : ∀ i, rp.stat i = true → u i = true := by
    intro i hi
    simp [u,P15.select,hi]
  refine ⟨u,hm,restrict_ok hd x w rp (P15.certified_rows hd x ht w hw L₀ s _) u hm ?_ (hu w hw s)⟩
  intro i hi
  have he : u i = false := (mem_filter.mp hi).2
  simp only [u,P15.select,Bool.or_eq_false_iff,Bool.not_eq_false',decide_eq_true_eq] at he
  exact he.2.1

private theorem paid_is_affordable (w : Word d x.t) (hw : (x.P.bareRun w).isSome)
    (hp : P15.Paid hd x w) : P19.affordable hd ε x w := by
  unfold P15.Paid at hp
  rw [(ConcreteD.N.bb_backbone_proof x.P w hw).2] at hp
  apply hp.trans
  have hc := D0.coeff3_nonneg hd 1
  have he : 1 ≤ Real.exp (D0.coeff3 hd 1 * D0.firstTest hd) :=
    Real.one_le_exp (mul_nonneg hc (Nat.cast_nonneg _))
  refine mul_le_mul ?_ ((D0.path_bounds hd ε).2.2 x.V x.P.GS x.P.GS_degree_le _)
    (zero_le_one.trans (P15.row_path_one hd x _)) (mul_nonneg hc (Real.exp_pos _).le)
  apply le_trans _ (le_mul_of_one_le_right hc he)
  unfold D0.coeff3
  dsimp only
  apply le_trans _ (le_mul_of_one_le_right (by positivity) (le_max_left _ _))
  exact le_trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg _))
    ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one))

/-- Directional cut certificates at the initial cap suffice on every
light slot. This needs no mass estimate for marked window cuts. -/
theorem n18_of_light (hx : OK (L₀).K ε p x)
    (hl : ∀ w, (x.P.bareRun w).isSome → ¬ P15.Paid hd x w → ∀ s,
      let rp := D6.auxiliary x w L₀ s
      ∀ i ∈ rowsL rp, i.len = 0 → ((d : ℝ) + 1) * rp.F.W i < 1 →
        x.P.GS.degree (rp.F.x i) = d + 1 → P15.Fits hd x w rp D0.initialCap i) :
    StatN18 x.P (A₀).count.Z (C18 hd Q ε h) (A₀).count.prob (A₀).count.stat := by
  apply n18_of_directional hd Q ε h p x hx
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,ht⟩ := hx
  intro w hw hp s
  let rp := D6.auxiliary x w L₀ s
  have hc := P15.certified_rows hd x ht w hw L₀ s D0.initialCap
  apply P19.Slots.directional_of_fits hd x w L₀ s ht hw
  intro i hi hn hlt
  apply hl w hw (fun ha => hp (paid_is_affordable hd ε x w hw ha)) s i hi hn hlt
  have hle := x.P.GS_degree_le (rp.F.x i)
  by_contra hne
  exact hlt.not_ge ((P15.charge_deficient hd x (rp.F.x i) (Nat.le_of_lt_succ (lt_of_le_of_ne hle hne))).trans
    (mul_le_mul_of_nonneg_left (hc.1 i hi).wlo (by positivity)))

/-- The initial cap suffices, with a single deterministic test on the
directional trees for all choices of the status table. -/
theorem n18_of_trees (hx : OK (L₀).K ε p x)
    (hb : ∀ w, (x.P.bareRun w).isSome → ¬ P15.Paid hd x w →
      let rp := D6.auxiliary x w L₀ (fun _ _ _ _ _ => false)
      ∀ i ∈ rowsL rp, i.len = 0 → ((d : ℝ) + 1) * rp.F.W i < 1 →
        x.P.GS.degree (rp.F.x i) = d + 1 → P15.TreeBounds hd x w rp D0.initialCap i) :
    StatN18 x.P (A₀).count.Z (C18 hd Q ε h) (A₀).count.prob (A₀).count.stat := by
  apply n18_of_light hd Q ε h p x hx
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,ht⟩ := hx
  intro w hw hn s rp i hi hi0 hW hdg
  exact P15.fits_of_forward hd x w ht hw L₀ s _ i hi
    (P15.forward_of_tree hd x w ht hw L₀ s _ i hi hW (hb w hw hn i hi hi0 hW hdg))

end Comparison

/-- The same initial-cap certificate used for the integrated estimates
suffices, omitting all paths already paid in full. -/
theorem n18_of_rep (hx : OK (L₀).K ε p x)
    (h_rep : ∀ w, (x.P.bareRun w).isSome → ¬ P15.Paid hd x w → ∀ s,
      ConcreteD.RepOK (P := x.P) (D0.rawRows hd D0.initialCap) w (D6.auxiliary x w L₀ s)) :
    StatN18 x.P (A₀).count.Z (C18 hd Q ε h) (A₀).count.prob (A₀).count.stat := by
  apply n18_of_light hd Q ε h p x hx
  intro w hw hn s rp i hi _ _ _
  have hq := h_rep w hw hn s
  exact ⟨hq.1 i hi,hq.2.2.2.2.2 i hi⟩

/-- Only the two costs of the completed cut are needed. The earlier
P1 price suffices for the directional slots before promotion. -/
theorem n18_of_prices (hx : OK (L₀).K ε p x)
    (hc : P15.Certs.finishC hd (P15.Certs.promC hd) ≤ (D0.rawRows hd D0.initialCap).C₂)
    (hk : P15.Certs.finishK hd (P15.Certs.promC hd) ≤ (D0.rawRows hd D0.initialCap).K₂) :
    StatN18 x.P (A₀).count.Z (C18 hd Q ε h) (A₀).count.prob (A₀).count.stat := by
  apply n18_of_light hd Q ε h p x hx
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,ht⟩ := hx
  intro w hw _ s rp i hi hl _ _
  exact P19.Slots.fits_of_prices hd x w L₀ s ht hw hc hk i hi hl

/-- Both completion bounds are exactly the constants installed by D0. -/
theorem n18_proof (hx : OK (L₀).K ε p x) :
    StatN18 x.P (A₀).count.Z (C18 hd Q ε h) (A₀).count.prob (A₀).count.stat :=
  n18_of_prices hd Q ε h p x hx le_rfl le_rfl

/-- In particular, all layers of a path with sufficiently many deficient
pivots can be counted without using any completion theorem. -/
theorem n18_of_paid (hx : OK (L₀).K ε p x)
    (hp : ∀ w, (x.P.bareRun w).isSome → P15.Paid hd x w) :
    StatN18 x.P (A₀).count.Z (C18 hd Q ε h) (A₀).count.prob (A₀).count.stat :=
  n18_of_rep hd Q ε h p x hx fun w hw hn => (hn (hp w hw)).elim

/-- Check the joint interface, including P18's function on raw requests. -/
theorem all_of_rep (hx : OK (L₀).K ε p x)
    (h_issue : Issuance (D₀)) (h_wall : CoveredWall (D₀))
    (h_rep : ∀ w, (x.P.bareRun w).isSome → ¬ P15.Paid hd x w → ∀ s,
      ConcreteD.RepOK (P := x.P) (D0.rawRows hd D0.initialCap) w (D6.auxiliary x w L₀ s)) :
    Funding (D₀) (Z hd Q ε h) (Cg hd Q ε h) (C18 hd Q ε h) (A₀).count :=
  ⟨path_proof hd Q ε h p x hx, ends_proof hd Q ε h p x hx,
    routed_proof hd Q ε h p x hx h_issue h_wall, hlaw_proof hd Q ε h p x hx,
    succMeas_proof hd Q ε h p x hx, geo_proof hd Q ε h p x hx,
    n18_of_rep hd Q ε h p x hx h_rep, spin_proof hd Q ε h p x hx,
    disint_proof hd Q ε h p x hx, statMeas_proof hd Q ε h p x hx⟩

end funding

end CritFPTAS.CA1V2J
end
