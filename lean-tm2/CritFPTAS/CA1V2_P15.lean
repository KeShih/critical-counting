import CritFPTAS.CA1V2_P15_Base
import CritFPTAS.CA1V2_P15_Retain
import CritFPTAS.CA1V2_P15_Sound
import CritFPTAS.CA1V2_P15_Stable

/-!
# CA-1 v2, P15. Integrated forecast bounds (J:166–167)

The positive-span charge, both cut operations, the label record, full
N17 and the RD13 comparison use the same booked rows and the same
physical forecasts. The two bounds use the D0 readout rates throughout.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P15
open Finset ConcreteD SCLevels SCLevelsN1518 ReadoutAsm CA2 AH SC.Phi
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)

/-- At every cap the actual rows satisfy N3 and completion at the
explicit costs of marking, promotion and reattaching the predecessor. -/
theorem certified_rows (ht : 1 ≤ x.t) (w : Word d x.t) (hw : (x.P.bareRun w).isSome)
    (L : Plan d) (s : D6.Status x) (cp : ℕ) :
    RepOK (P := x.P) (Certs.certRows hd cp) w (D6.auxiliary x w L s) :=
  Certs.rep_ok hd x ht w hw L s cp (layer_price hd x ht w hw)

private theorem relax_cut {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {K K' C C' n : ℕ}
    {u : V} {a : Option V} {v : ℝ} {T : SCCutsPre.Cut V d}
    (ht : SCCutsPre.IsAdmCut G d G K C u a n v T)
    (hv : 0 ≤ v) (hk : K ≤ K') (hc : C ≤ C') :
    SCCutsPre.IsAdmCut G d G K' C' u a n v T :=
  ⟨ht.cut, ht.geod, SCCutsPre.isBal_mono ht.bal hk,
    SCCutsPre.depthLe_mono ht.depth (Nat.add_le_add_left hc _),
    ht.mass.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hv)⟩

/-- Only the three cut bounds in the price tuple are used here. They are
independent of the cap, the instance and the promotion table. -/
theorem rows_at_prices {A B K : ℕ}
    (ha : Certs.markC hd ≤ A)
    (hc : Certs.finishC hd (Certs.promC hd) ≤ B)
    (hk : Certs.finishK hd (Certs.promC hd) ≤ K)
    (ht : 1 ≤ x.t) (w : Word d x.t) (hw : (x.P.bareRun w).isSome)
    (L : Plan d) (s : D6.Status x) (cp : ℕ) :
    RepOK (P := x.P) { D0.rawRows hd cp with Cadm := A, C₂ := B, K₂ := K }
      w (D6.auxiliary x w L s) := by
  have hrep := certified_rows hd x ht w hw L s cp
  obtain ⟨hrow,hy,hm,hprice,hu,hend⟩ := hrep
  have hnn (i : D6.Index d x.t) (hi : i ∈ rowsL (D6.auxiliary x w L s)) :
      0 ≤ (D6.auxiliary x w L s).F.W i :=
    (V0c_nonneg x.P.GS hd x.P.GS_degree_le _).trans (hrow i hi).wlo
  refine ⟨?_,hy,hm,hprice,hu,?_⟩
  · intro i hi
    have hr := hrow i hi
    exact ⟨hr.pos_le,hr.adj,hr.fwd,hr.wlo,hr.whi,
      relax_cut hr.adm (hnn i hi) le_rfl ha,hr.ymem,hr.ylen⟩
  · intro i hi hroot
    obtain ⟨T,hT,he⟩ := hend i hi hroot
    exact ⟨T,relax_cut hT (le_max_of_le_left (hnn i hi)) hk hc,he⟩

/-- The graph test agrees with the path record at every active level. -/
theorem labels (ht : 1 ≤ x.t) (w : Word d x.t) (hw : (x.P.bareRun w).isSome)
    (L : Plan d) (s : D6.Status x) :
    LabelsAt hd x w L s :=
  Labels.labels_at hd x w L s ht hw (Labels.sound hd x w L s ht hw)
    (Labels.stable hd x w L s ht hw)

theorem record (ht : 1 ≤ x.t) (w : Word d x.t) (hw : (x.P.bareRun w).isSome)
    (L : Plan d) (s : D6.Status x) :
    RowRecAt x.P.GS d x.t (bbOf x.P w) (D0.rawRows hd D0.initialCap)
      (D0.geometry hd) (D0.walkLen hd) (D0.labMult d) (D0.firstTest hd) (D0.markLoss hd)
      (D6.auxiliary x w L s) :=
  record_of_labels hd x w L s (labels hd x ht w hw L s)

/-- The remaining use of the D0 cut constants in both integrated estimates.
The initial cap feeds N15/N18, and the final cap feeds N17. -/
theorem moments_of_rep (hok : OK (L₀).K ε p x)
    (hr : ∀ w, (x.P.bareRun w).isSome → ¬ Paid hd x w → ∀ s cp,
      cp = D0.initialCap ∨ cp = D0.cap hd ε →
      RepOK (P := x.P) (D0.rawRows hd cp) w (D6.auxiliary x w L₀ s)) :
    R19Int x.P Q x.n x.T x.t (μ L₀ p x) (env L₀ p x) (L₀).K.c19 (L₀).K.C19 ∧
    B26Int x.P Q x.n x.T x.t (μ L₀ p x) (bs L₀ p x) (L₀).K.c26 (L₀).K.C26 := by
  have ht : 1 ≤ x.t := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,ht⟩ := hok
    exact ht
  apply moments_of_geometry hd Q ε h p x hok
  intro w hw hpay s
  exact ⟨hr w hw hpay s _ (.inr rfl),hr w hw hpay s _ (.inl rfl),record hd x ht w hw L₀ s⟩

theorem moments_of_cut_bounds (hok : OK (L₀).K ε p x)
    (hm : ∀ w, (x.P.bareRun w).isSome → ¬ Paid hd x w → MarkedMass hd x w)
    (hc : ∀ w, (x.P.bareRun w).isSome → ¬ Paid hd x w → ∀ s cp,
      cp = D0.initialCap ∨ cp = D0.cap hd ε →
      Completed hd x cp w (D6.auxiliary x w L₀ s)) :
    R19Int x.P Q x.n x.T x.t (μ L₀ p x) (env L₀ p x) (L₀).K.c19 (L₀).K.C19 ∧
    B26Int x.P Q x.n x.T x.t (μ L₀ p x) (bs L₀ p x) (L₀).K.c26 (L₀).K.C26 := by
  have ht : 1 ≤ x.t := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,ht⟩ := hok
    exact ht
  apply moments_of_rep hd Q ε h p x hok
  intro w hw hpay s cp hcp
  exact rep_ok hd x ht w hw L₀ s cp (hm w hw hpay) (layer_price hd x ht w hw)
    (hc w hw hpay s cp hcp)

/-! ## A unit comparison on individual rows

The two uses of RepOK have different caps. Test the same booked row at
both, so the label map for the surviving rows is a restriction of the
one used before either test. The comparison does not change the physical
forecasts or the stopping rule.
-/

section Select

variable (w : Word d x.t) (rp : D6.Rep x)

/-- The only two parts of RepOK sensitive to the cut constants. -/
def Fits (cp : ℕ) (i : D6.Index d x.t) : Prop :=
  let rc := D0.rawRows hd cp
  let v := bbOf x.P w
  let T := treeP (rp.F.T i) (rp.F.y i) (rp.F.pm i)
    (Geo3.rhoN4 x.P.GS v (rp.F.R i) rc.Cm cp x.t (rp.F.pos i))
  let W := vAct x.P.GS v x.t rc.Cm cp rp.F i
  RowOK x.P.GS d v x.t rc.K rc.Cadm rc.CB 1 rp.F i ∧
    ([] ∈ T.S → ∃ Tc : SCCutsPre.Cut x.V d,
      SCCutsPre.IsAdmCut x.P.GS d x.P.GS rc.K₂ rc.C₂ (rp.F.x i) none
        (SCTransport.rIdx d W) W Tc ∧
      SCCutsPre.CutEq d (SCCutsPre.fwdPart d Tc (v (rp.F.pos i))) T)

/-- Tests on the two forward trees only. Directional slots need no
initial mass test. The test after promotion is empty for a pinned root. -/
def ForwardBounds (cp : ℕ) (i : D6.Index d x.t) : Prop :=
  let C := (SCCutsPre.p1 hd).choose
  let v := bbOf x.P w
  let a := some (v (rp.F.pos i))
  let r := rhoR x.P ConcreteCA1.L.CmT cp w rp i
  let U := treeP (rp.F.T i) [] (rp.F.pm i) r
  (0 < i.len → SCCutsPre.leafMass d a (rp.F.T i) ≤ (C : ℝ) * rp.F.W i) ∧
    ([] ∈ U.S → SCCutsPre.IsBal d a 4 U ∧
      SCCutsPre.leafMass d a U ≤ (C : ℝ) * vAct x.P.GS v x.t ConcreteCA1.L.CmT cp rp.F i)

/-- A deterministic test on a booked tree. At full depth the single
mass inequality also pays for the unpromoted window. -/
def TreeBounds (cp : ℕ) (i : D6.Index d x.t) : Prop :=
  let C := (SCCutsPre.p1 hd).choose
  let v := bbOf x.P w
  let a := some (v (rp.F.pos i))
  let r := rhoR x.P ConcreteCA1.L.CmT cp w rp i
  let U := Certs.allParents (rp.F.x i) (rp.F.T i) r
  (0 < i.len → r < rp.F.R i →
    SCCutsPre.leafMass d a (rp.F.T i) ≤ (C : ℝ) * rp.F.W i) ∧
    (0 < r → Certs.EarlyPins a (rp.F.T i) r ∧
      SCCutsPre.leafMass d a U ≤ (C : ℝ) * vAct x.P.GS v x.t ConcreteCA1.L.CmT cp rp.F i)

theorem forward_of_tree (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome) (L : Plan d)
    (s : D6.Status x) (cp : ℕ) (i : D6.Index d x.t)
    (hi : i ∈ rowsL (D6.auxiliary x w L s))
    (hW : ((d : ℝ) + 1) * (D6.auxiliary x w L s).F.W i < 1)
    (hb : TreeBounds hd x w (D6.auxiliary x w L s) cp i) :
    ForwardBounds hd x w (D6.auxiliary x w L s) cp i := by
  let R := D6.auxiliary x w L s
  let v := bbOf x.P w
  let r := rhoR x.P ConcreteCA1.L.CmT cp w R i
  have hrow := (Certs.initial hd x ht w hw L s i hi).1
  obtain ⟨hm,hp⟩ := hb
  refine ⟨?_,Certs.uniform_forward hd x.P.GS_degree_le hrow.adj.symm hrow.adm.cut
    hrow.adm.bal hp (R.F.pm i)⟩
  intro hl
  rcases lt_or_eq_of_le (show r ≤ R.F.R i from Probe3LEVELS.rhoCap_le _ _ _) with hr|hr
  · exact hm hl hr
  have hpos : 0 < R.F.W i :=
    (SCCutsPre.V0c_pos hd x.V x.P.GS x.P.GS_degree_le _).trans_le hrow.wlo
  have hpow : ((d : ℝ)⁻¹) ^ r ≤ R.F.W i := by
    rw [hr]
    exact SCCutsPre.inv_pow_rIdx_le hd hpos
  have hr0 : 0 < r := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he,pow_zero] at hpow
    exact hW.not_ge (one_le_mul_of_one_le_of_one_le (by simp) hpow)
  have he : vAct x.P.GS v x.t ConcreteCA1.L.CmT cp R.F i = R.F.W i := max_eq_left hpow
  have hc := (hp hr0).2
  rw [he] at hc
  exact (Certs.initial_le_parents hd x.P.GS_degree_le hrow.adj.symm hrow.adm.cut hr0).trans hc

theorem fits_of_forward (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (L : Plan d) (s : D6.Status x) (cp : ℕ) (i : D6.Index d x.t)
    (hi : i ∈ rowsL (D6.auxiliary x w L s))
    (hf : ForwardBounds hd x w (D6.auxiliary x w L s) cp i) :
    Fits hd x w (D6.auxiliary x w L s) cp i := by
  let R := D6.auxiliary x w L s
  let v := bbOf x.P w
  let r := rhoR x.P ConcreteCA1.L.CmT cp w R i
  have hm := hf.1
  rw [book_pos x w s L i hi,← D6.vertex_eq x w hw] at hm
  obtain ⟨hrow,hshort⟩ := row_of_mass hd x ht w hw L s i hi hm
  have hcomplete := Certs.original_complete hd x (R.F.x i) (v (R.F.pos i)) hrow.adj
    (R.F.W i) hrow.wlo hrow.whi (R.F.T i) hrow.adm hshort r (Probe3LEVELS.rhoCap_le _ _ _)
    (R.F.pm i)
  have hfit : (D0.rawRows hd cp).Cadm = (SCCutsPre.p1 hd).choose ∧
      (D0.rawRows hd cp).K₂ = (SCCutsPre.cut_complete hd (SCCutsPre.p1 hd).choose).choose ∧
      (D0.rawRows hd cp).C₂ =
        (SCCutsPre.cut_complete hd (SCCutsPre.p1 hd).choose).choose_spec.choose ∨
      D0.rawRows hd cp = Certs.certRows hd cp := by
    solve_by_elim (maxDepth := 10) only [Or.inl,Or.inr,And.intro,Eq.refl]
  rcases hfit with ⟨ha,hk,hc⟩|he
  · unfold Fits
    dsimp only
    rw [ha,hk,hc]
    refine ⟨hrow,fun hr => hcomplete hr (hf.2 hr).1 (hf.2 hr).2⟩
  · have hc := certified_rows hd x ht w hw L s cp
    have h₁ := congrArg RowCst.Cadm he
    have h₂ := congrArg RowCst.K₂ he
    have h₃ := congrArg RowCst.C₂ he
    unfold Fits
    dsimp only
    rw [h₁,h₂,h₃]
    exact ⟨hc.1 i hi,hc.2.2.2.2.2 i hi⟩

open Classical in
def select : D6.Rep x :=
  { rp with stat := fun i => rp.stat i ||
      !decide (Fits hd x w rp D0.initialCap i ∧ Fits hd x w rp (D0.cap hd ε) i) }

local notation "rq" => (select hd ε x w rp)

private theorem selected {i : D6.Index d x.t} (hi : i ∈ rowsL rq) :
    i ∈ rowsL rp ∧ Fits hd x w rp D0.initialCap i ∧ Fits hd x w rp (D0.cap hd ε) i := by
  obtain ⟨hv,hi⟩ := mem_filter.mp hi
  simp only [select, Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq] at hi
  exact ⟨mem_filter.mpr ⟨hv,hi.1⟩,hi.2⟩

/-- The available allowance is shared by the original unit rows and
the rows whose cuts fail either test. -/
def UnitsFit : Prop :=
  ∀ η : ℝ, 0 < η → ∀ n o : ℕ,
    (((rowsV d x.t 1 (D0.roles d)).filter
      (fun i => (rq).stat i = true ∧ i.len = n ∧ i.off = o)).card : ℝ) ≤
      D0.coeff3 hd η * Real.exp (η * n) *
        D0.rowPath hd x.V x.P.GS (bbList (bbOf x.P w) x.t)

private theorem select_record
    (hr : RowRecAt x.P.GS d x.t (bbOf x.P w) (D0.rawRows hd D0.initialCap)
      (D0.geometry hd) (D0.walkLen hd) (D0.labMult d) (D0.firstTest hd) (D0.markLoss hd) rp) :
    RowRecAt x.P.GS d x.t (bbOf x.P w) (D0.rawRows hd D0.initialCap)
      (D0.geometry hd) (D0.walkLen hd) (D0.labMult d) (D0.firstTest hd) (D0.markLoss hd) rq := by
  dsimp only [RowRecAt,D0.rawRows] at hr ⊢
  intro n o
  let J := winLongRows rq n o
  let J₀ := winLongRows rp n o
  have hJ : J ⊆ J₀ := by
    intro i hi
    obtain ⟨ha,hb⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨(selected hd ε x w rp ha).1,hb⟩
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

private theorem select_ok (cp : ℕ) (hcp : cp = D0.initialCap ∨ cp = D0.cap hd ε)
    (hok : RepOK (P := x.P) (Certs.certRows hd cp) w rp)
    (hu : UnitsFit hd ε x w rp) :
    RepOK (P := x.P) (D0.rawRows hd cp) w rq := by
  have hf (i : D6.Index d x.t) (hi : i ∈ rowsL rq) : Fits hd x w rp cp i := by
    obtain ⟨_,h₁,h₂⟩ := selected hd ε x w rp hi
    rcases hcp with rfl|rfl
    · exact h₁
    · exact h₂
  dsimp only [RepOK,Certs.certRows,D0.rawRows] at hok ⊢
  obtain ⟨hrow,hy,hm,hprice,_,_⟩ := hok
  refine ⟨fun i hi => (hf i hi).1,fun i hi => hy i (selected hd ε x w rp hi).1,
    ?_,?_,hu,fun i hi => (hf i hi).2⟩
  · intro n o j
    apply le_trans _ (hm n o j)
    apply sum_le_sum_of_subset_of_nonneg
    · intro i hi
      rw [mem_filter] at hi ⊢
      exact ⟨(selected hd ε x w rp hi.1).1,hi.2⟩
    · intro i _ _
      unfold Probe3LEVELS.ind
      split <;> norm_num
  · intro η hη n o
    apply le_trans _ (hprice η hη n o)
    apply sum_le_sum_of_subset_of_nonneg
    · intro i hi
      rw [mem_filter] at hi ⊢
      exact ⟨(selected hd ε x w rp hi.1).1,hi.2⟩
    · intro i hi _
      rw [mem_filter] at hi
      exact (V0c_nonneg x.P.GS hd x.P.GS_degree_le _).trans (hrow i hi.1).wlo

private theorem select_dom (L : Plan d) (σ : Finset x.V) (i : D6.Index d x.t) :
    |bvR x.P L.Cm L.Cp w rp σ i| ≤ |bvR x.P L.Cm L.Cp w rq σ i| := by
  by_cases hq : (rq).stat i = true
  · have he : bvR x.P L.Cm L.Cp w rq σ i = 1 := by
      simp only [bvR,RowRep.flat,hq,Bool.true_or,if_true,fvR]
    rw [he,abs_one]
    have hp : SCStops.pD d ≤ 1 := by
      unfold SCStops.pD
      exact div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ d)) (by positivity)
    have hp' : 0 ≤ SCStops.pD d := by unfold SCStops.pD; positivity
    have hr (r : ℕ) : |SCStops.pD d - rowT x.P.GS (bbOf x.P w) rp.F i r (bv σ)| ≤ 1 := by
      have hrow : 0 ≤ rowT x.P.GS (bbOf x.P w) rp.F i r (bv σ) ∧
          rowT x.P.GS (bbOf x.P w) rp.F i r (bv σ) ≤ 1 := fcCut_mem x.P.GS hd _ _ _
      exact abs_sub_le_iff.mpr
        ⟨(sub_le_self _ hrow.1).trans hp,(sub_le_self _ hp').trans hrow.2⟩
    unfold bvR fvR
    split_ifs
    · exact abs_one.le
    · exact hr _
    · exact hr _
  · have hs : (rq).stat i = rp.stat i := by
      cases he : rp.stat i
      · exact Bool.eq_false_iff.mpr hq
      · exact (hq (by simp [select,he])).elim
    simp only [bvR,RowRep.flat,fvR,hs]
    exact le_rfl

end Select

/-- The original allowance can pay for any selection of rows of weight
at least 1/(d+1). In particular a deficient slot root never needs the
promoted-cut certificate. -/
theorem units_of_light (ht : 1 ≤ x.t) (w : Word d x.t) (hw : (x.P.bareRun w).isSome)
    (L : Plan d) (s : D6.Status x)
    (hl : let rp := D6.auxiliary x w L s
          ∀ i ∈ rowsL rp, ((d : ℝ) + 1) * rp.F.W i < 1 →
            x.P.GS.degree (rp.F.x i) = d + 1 →
            Fits hd x w rp D0.initialCap i ∧ Fits hd x w rp (D0.cap hd ε) i) :
    UnitsFit hd ε x w (D6.auxiliary x w L s) := by
  classical
  let rp := D6.auxiliary x w L s
  let q := select hd ε x w rp
  intro η hη n o
  let S := (rowsV d x.t 1 (D0.roles d)).filter
    (fun i => q.stat i = true ∧ i.len = n ∧ i.off = o)
  have hsub : S ⊆ layer d x.t n o := by
    intro i hi
    obtain ⟨hv,_,hh⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hv,hh⟩
  apply le_trans _ (scaled_layer_price hd x ht w hw η hη n o)
  rw [mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hsub
    (fun i _ _ => mul_nonneg (by positivity) (weight_nn hd x w i _)))
  change (S.card : ℝ) ≤ _
  rw [← mul_one (S.card : ℝ),← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i hi
  obtain ⟨hv,hs,_⟩ := mem_filter.mp hi
  rw [← D6.book_weight]
  change 1 ≤ ((d : ℝ) + 1) * rp.F.W i
  by_cases hstat : rp.stat i = true
  · have he : rp.F.W i = 1 := of_decide_eq_true hstat
    simp [he]
  have hi' : i ∈ rowsL rp := mem_filter.mpr ⟨hv,Bool.eq_false_iff.mpr hstat⟩
  refine le_of_not_gt fun hlt => ?_
  have hdeg : x.P.GS.degree (rp.F.x i) = d + 1 := by
    have hle := x.P.GS_degree_le (rp.F.x i)
    by_contra hne
    have hf := (Certs.initial hd x ht w hw L s i hi').1
    exact hlt.not_ge ((charge_deficient hd x _ (by omega : x.P.GS.degree (rp.F.x i) ≤ d)).trans
      (mul_le_mul_of_nonneg_left hf.wlo (by positivity)))
  have hf := hl i hi' hlt hdeg
  change (rp.stat i || !decide (Fits hd x w rp D0.initialCap i ∧
    Fits hd x w rp (D0.cap hd ε) i)) = true at hs
  simp only [Bool.or_eq_true,Bool.not_eq_true',decide_eq_false_iff_not] at hs
  exact (hs.resolve_left hstat) hf

theorem units_of_paid (w : Word d x.t) (rp : D6.Rep x) (hp : Paid hd x w) :
    UnitsFit hd ε x w rp := by
  intro η hη n o
  apply le_trans (Nat.cast_le.mpr (count_layer (n := n) (o := o) _
    (fun _ hi => (mem_filter.mp hi).2.2)))
  apply hp.trans
  apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans (row_path_one hd x _))
  apply le_trans _ (le_mul_of_one_le_right (D0.coeff3_nonneg hd η)
    (Real.one_le_exp (by positivity)))
  unfold D0.coeff3
  dsimp only
  apply le_trans _ (le_mul_of_one_le_right (by positivity) (le_max_left _ _))
  exact le_trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg _))
    ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one))

/-- At both caps a per-layer count of unit comparisons suffices. Only
the rows for which a certificate is unavailable need to be added to
the original count. -/
theorem moments_of_units (hok : OK (L₀).K ε p x)
    (hu : ∀ w, (x.P.bareRun w).isSome → ∀ s,
      UnitsFit hd ε x w (D6.auxiliary x w L₀ s)) :
    R19Int x.P Q x.n x.T x.t (μ L₀ p x) (env L₀ p x) (L₀).K.c19 (L₀).K.C19 ∧
    B26Int x.P Q x.n x.T x.t (μ L₀ p x) (bs L₀ p x) (L₀).K.c26 (L₀).K.C26 := by
  have ht : 1 ≤ x.t := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,ht⟩ := hok
    exact ht
  let R := fun w s => D6.auxiliary x w L₀ s
  apply read hd Q ε h p x hok
  refine moment_of_rows hd Q ε h p x (fun w s => select hd ε x w (R w s)) ?_ ?_ ?_ ?_
  · intro w hw s
    exact select_ok hd ε x w (R w s) _ (.inr rfl)
      (certified_rows hd x ht w hw L₀ s _) (hu w hw s)
  · intro w hw s
    have hr := select_record hd ε x w (R w s) (record hd x ht w hw L₀ s)
    have hs := select_ok hd ε x w (R w s) _ (.inl rfl)
      (certified_rows hd x ht w hw L₀ s _) (hu w hw s)
    exact (level_bounds hd ε x w hw _ hs hr).1
  · intro w _ s i hi
    exact D6.ell_on_S x w L₀ _ s i (selected hd ε x w (R w s) hi).1
  · exact fun w _ s σ i _ => select_dom hd ε x w (R w s) L₀ σ i

/-- Only light rows at full-degree slot roots on unpaid paths require a
cut estimate. All other rows may use the direct comparison. -/
theorem moments_of_light (hok : OK (L₀).K ε p x)
    (hl : ∀ w, (x.P.bareRun w).isSome → ¬ Paid hd x w → ∀ s,
      let rp := D6.auxiliary x w L₀ s
      ∀ i ∈ rowsL rp, ((d : ℝ) + 1) * rp.F.W i < 1 →
        x.P.GS.degree (rp.F.x i) = d + 1 →
        Fits hd x w rp D0.initialCap i ∧ Fits hd x w rp (D0.cap hd ε) i) :
    R19Int x.P Q x.n x.T x.t (μ L₀ p x) (env L₀ p x) (L₀).K.c19 (L₀).K.C19 ∧
    B26Int x.P Q x.n x.T x.t (μ L₀ p x) (bs L₀ p x) (L₀).K.c26 (L₀).K.C26 := by
  apply moments_of_units hd Q ε h p x hok
  intro w hw s
  by_cases hp : Paid hd x w
  · exact units_of_paid hd ε x w _ hp
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,ht⟩ := hok
  exact units_of_light hd ε x ht w hw L₀ s (hl w hw hp s)

/-- The original completion constants suffice if the light forward
trees pass the two mass tests and the balance test at each actual cap. -/
theorem moments_of_forward (hok : OK (L₀).K ε p x)
    (hf : ∀ w, (x.P.bareRun w).isSome → ¬ Paid hd x w → ∀ s,
      let rp := D6.auxiliary x w L₀ s
      ∀ i ∈ rowsL rp, ((d : ℝ) + 1) * rp.F.W i < 1 →
        x.P.GS.degree (rp.F.x i) = d + 1 → ∀ cp,
        cp = D0.initialCap ∨ cp = D0.cap hd ε → ForwardBounds hd x w rp cp i) :
    R19Int x.P Q x.n x.T x.t (μ L₀ p x) (env L₀ p x) (L₀).K.c19 (L₀).K.C19 ∧
    B26Int x.P Q x.n x.T x.t (μ L₀ p x) (bs L₀ p x) (L₀).K.c26 (L₀).K.C26 := by
  apply moments_of_light hd Q ε h p x hok
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,ht⟩ := hok
  intro w hw hn s rp i hi hW hdeg
  have hrow := hf w hw hn s i hi hW hdeg
  exact ⟨fits_of_forward hd x w ht hw L₀ s _ i hi (hrow _ (.inl rfl)),
    fits_of_forward hd x w ht hw L₀ s _ i hi (hrow _ (.inr rfl))⟩

/-- The cuts, positions, weights and static indices in this test do
not use the status argument. Check one table before integrating. -/
theorem moments_of_trees (hok : OK (L₀).K ε p x)
    (hb : ∀ w, (x.P.bareRun w).isSome → ¬ Paid hd x w →
      let rp := D6.auxiliary x w L₀ (fun _ _ _ _ _ => false)
      ∀ i ∈ rowsL rp, ((d : ℝ) + 1) * rp.F.W i < 1 →
        x.P.GS.degree (rp.F.x i) = d + 1 → ∀ cp,
        cp = D0.initialCap ∨ cp = D0.cap hd ε → TreeBounds hd x w rp cp i) :
    R19Int x.P Q x.n x.T x.t (μ L₀ p x) (env L₀ p x) (L₀).K.c19 (L₀).K.C19 ∧
    B26Int x.P Q x.n x.T x.t (μ L₀ p x) (bs L₀ p x) (L₀).K.c26 (L₀).K.C26 := by
  apply moments_of_forward hd Q ε h p x hok
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,ht⟩ := hok
  intro w hw hn s rp i hi hW hdeg cp hcp
  exact forward_of_tree hd x w ht hw L₀ s cp i hi hW (hb w hw hn i hi hW hdeg cp hcp)

/-- Both caps use the same marking and completion prices (levels.md §4). -/
theorem moments (hok : OK (L₀).K ε p x) :
    R19Int x.P Q x.n x.T x.t (μ L₀ p x) (env L₀ p x) (L₀).K.c19 (L₀).K.C19 ∧
    B26Int x.P Q x.n x.T x.t (μ L₀ p x) (bs L₀ p x) (L₀).K.c26 (L₀).K.C26 := by
  have ht : 1 ≤ x.t := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,ht⟩ := hok
    exact ht
  exact moments_of_rep hd Q ε h p x hok fun w hw _ s cp _ =>
    certified_rows hd x ht w hw L₀ s cp

end CritFPTAS.CA1V2J.P15

namespace CritFPTAS.CA1V2J
open ReadoutAsm CA2 AH
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)

theorem out.r19_proof (hx : OK (L₀).K ε p x) :
    R19Int x.P Q x.n x.T x.t (μ L₀ p x) (env L₀ p x) (L₀).K.c19 (L₀).K.C19 :=
  (P15.moments hd Q ε h p x hx).1

theorem out.b26_proof (hx : OK (L₀).K ε p x) :
    B26Int x.P Q x.n x.T x.t (μ L₀ p x) (bs L₀ p x) (L₀).K.c26 (L₀).K.C26 :=
  (P15.moments hd Q ε h p x hx).2

end CritFPTAS.CA1V2J
end
