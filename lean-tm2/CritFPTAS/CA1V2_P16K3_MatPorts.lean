import CritFPTAS.CA1V2_P16K3_MatPaid
import CritFPTAS.CA1V2_P16K3_MatCount

/-!
# Port-conditioned layers for the determinant rows

The physical port selects one of the two arms, with a possible final
repeated vertex omitted. A layer sums the actual row terms at a fixed
pair of legs before applying the extension bound and the G1 estimate.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.MatJoint

open Finset AH SCB25 ReadoutAsm CA2 SC.Phi ConcreteC SC.Words P16
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1400

variable {d : ℕ} (hd : 2 ≤ d) {x : Instc d} {w : Word d x.t} {L : Plan d}
    {alt : Option (ℕ × Bool)} {R T a : ℕ}

open P16K2Skeptic.DartCX
open ConcreteCA1.L (CmT gammaT)

section Price

/-- The maximum cost paid to expose one physical port. The displacement
of one step allows a repeated pin to be removed from the test arm. -/
def portPrice (d : ℕ) : ℝ := 2 * (4 * sheetPrice d) *
  (2 * SCGeom.CG1 d 2 (((d : ℝ)+1)/d) * Real.exp (gammaT * Real.log d))

theorem portPrice_nonneg (d : ℕ) : 0 ≤ portPrice d := by
  have h := sheetPrice_nonneg d
  unfold portPrice SCGeom.CG1
  positivity

variable (ε : ℝ)
local notation "β₀" => (Real.log d / 1048576)
local notation "s₀" => D0.small hd ε

include hd in
theorem beta_column : 128 * β₀ ≤ gammaT * Real.log d := by
  have hl := (Real.log_pos (show (1:ℝ) < d by exact_mod_cast (by omega : 1 < d))).le
  unfold gammaT ConcreteCA1.L.CmT
  norm_num
  linarith only [hl]

include hd in
private lemma price_step {m n : ℕ} (hn : n ≤ m+1) :
    inPrice d m ≤ (2 * SCGeom.CG1 d 2 (((d : ℝ)+1)/d) * Real.exp (gammaT * Real.log d)) *
      Real.exp (-(128 * β₀ * n)) := by
  rw [inPrice,← mul_assoc, mul_assoc _ (Real.exp _) _,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by unfold SCGeom.CG1; positivity)
  rw [SCGeom.dneg]
  apply Real.exp_le_exp.mpr
  have hb := mul_le_mul_of_nonneg_right (beta_column hd) (Nat.cast_nonneg (α:=ℝ) n)
  have hp : (n:ℝ) ≤ (m:ℝ)+1 := by exact_mod_cast hn
  have ht := mul_le_mul_of_nonneg_left hp
    (mul_nonneg ConcreteCA1.L.gammaT_pos.le (Real.log_pos (show (1:ℝ) < d by exact_mod_cast (by omega : 1 < d))).le)
  change -(gammaT * (m:ℝ) * Real.log d) ≤ _
  linarith only [hb,ht]

variable {ι : Type} {Y : Finset (ι × D4.Inc d)} {J W : ι → ℕ}
    {N : ι → Option (TieName d)}

def Port (x : Instc d) (w : Word d x.t) (i : ℕ) (b : Bool) (n : ℕ)
    (e : D8.Dart x) (q : D4.Inc d) : Prop :=
  ∃ m ∈ ({n,n-1} : Finset ℕ), ∃ A : List x.V, (⟨i,A⟩ : Key x) ∈ inKeys x w m e ∧
    A <+: arm x b q

include hd in
theorem port_mass [Fintype ι] (hw : x.P.live w) (hj : ∀ i, J i ≤ x.t)
    (hJ : ∀ j, (univ.filter fun i => J i = j).card ≤ 4)
    (hs : Issued x w L W J N alt R T a Y)
    (b : Bool) (e : D8.Dart x) (n : ℕ)
    (hg : ∀ z ∈ Y, Port x w (J z.1) b n e z.2) :
    ∑ _z ∈ Y, nominal d (R+T-a) ≤ portPrice d * Real.exp (-(128 * β₀ * n)) := by
  let D : Finset ℕ := {n,n-1}
  let F (m : ℕ) := Y.filter fun z => ∃ k ∈ inKeys x w m e, J z.1 = k.1 ∧ k.2 <+: arm x b z.2
  let P := 2 * SCGeom.CG1 d 2 (((d : ℝ)+1)/d) * Real.exp (gammaT * Real.log d)
  have hsub : Y ⊆ D.biUnion F := by
    intro z hz
    obtain ⟨m,hm,A,hA,he⟩ := hg z hz
    exact mem_biUnion.mpr ⟨m,hm,mem_filter.mpr ⟨hz,⟨⟨_,A⟩,hA,rfl,he⟩⟩⟩
  calc
    _ ≤ ∑ _z ∈ D.biUnion F, nominal d (R+T-a) :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => nominal_nn ..
    _ ≤ ∑ m ∈ D, ∑ _z ∈ F m, nominal d (R+T-a) :=
      SCArms.N.geo_cnt_sum_biUnion_le _ F _ (fun _ => nominal_nn ..)
    _ ≤ ∑ _m ∈ D, 4 * sheetPrice d * (P * Real.exp (-(128 * β₀ * n))) := by
      refine sum_le_sum fun m hm => ?_
      have hs' : Issued x w L W J N alt R T a (F m) := fun z hz => hs z (mem_filter.mp hz).1
      have hn : n ≤ m+1 := by
        simp only [D,mem_insert,mem_singleton] at hm
        omega
      exact (keyed_mass hd hw hj hJ hs' b e m (fun _ hz => (mem_filter.mp hz).2)).trans
        (mul_le_mul_of_nonneg_left (price_step hd hn) (mul_nonneg (by norm_num) (sheetPrice_nonneg _)))
    _ ≤ _ := by
      have hc : D.card ≤ 2 := (card_insert_le _ _).trans (by simp)
      have h0 := sheetPrice_nonneg d
      rw [sum_const,nsmul_eq_mul]
      have hp : 0 ≤ P := by unfold P SCGeom.CG1; positivity
      have hc' : (D.card:ℝ) ≤ 2 := by exact_mod_cast hc
      exact (mul_le_mul_of_nonneg_right hc' (by positivity)).trans
        (le_of_eq (by unfold portPrice P; ring))

/-- Removing the matched-output flag returns the original unlanded row. -/
def origin (q : D4.Inc d) : D4.Inc d := (q.1,{q.2 with out := .none})

def collapse (z : ι × D4.Inc d) : ι × D4.Inc d := (z.1,representative z.2)

/-- A fixed shape before term and level summation. Grouping by the canonical
static representative keeps both port labels. -/
def Offered (x : Instc d) (w : Word d x.t) (L : Plan d)
    (W J : ι → ℕ) (N : ι → Option (TieName d)) (alt : Option (ℕ × Bool)) (R T a : ℕ)
    (Y : Finset (ι × D4.Inc d)) : Prop :=
  ∀ z ∈ Y, ∃ s, Layer x w L (W z.1) (J z.1) (N z.1) s alt z.2.1.term z.2.1.rho
    R T a (origin z.2)

theorem offered_image (hs : Offered x w L W J N alt R T a Y) :
    Issued x w L W J N alt R T a (Y.image collapse) := by
  intro z hz
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
  obtain ⟨s,ht⟩ := hs u hu
  exact ⟨s,representative_slot (q := origin u.2) ht.slot,ht.mat,ht.valt,rfl,rfl,ht.main,ht.test,ht.pos,
    ht.left,ht.right,ht.share⟩

variable {v : ι × D4.Inc d → ℝ} {K : ℝ}

def tariff (β ζ K : ℝ) (R T : ℕ) (alt : Option (ℕ × Bool)) :=
  K * Real.exp (24 * β * ((R:ℝ) + T) - ζ * ((alt.map Prod.fst).getD 0 : ℕ))

/-- The local estimate is taken on one actual row shape. Its output
contains a single copy of the joint-route mass, even when several terms
or levels contribute. -/
def LocalSum (d : ℕ) (β ζ K : ℝ) (R T a : ℕ) (alt : Option (ℕ × Bool))
    (Y : Finset (ι × D4.Inc d)) (v : ι × D4.Inc d → ℝ) : Prop :=
  ∀ z ∈ Y.image collapse, (∑ u ∈ Y.filter (fun u => collapse u = z), v u) ≤
    tariff β ζ K R T alt * nominal d (R+T-a)

theorem collapse_sum (hsum : LocalSum d β₀ s₀ K R T a alt Y v) :
    ∑ u ∈ Y, v u ≤ tariff β₀ s₀ K R T alt *
      ∑ _z ∈ Y.image collapse, nominal d (R+T-a) := by
  have hm : ∀ u ∈ Y, collapse u ∈ Y.image collapse := fun u hu => mem_image_of_mem _ hu
  rw [← sum_fiberwise_of_maps_to (g := collapse) hm,mul_sum]
  exact sum_le_sum hsum

theorem port_layer [Fintype ι] (hw : x.P.live w) (hj : ∀ i, J i ≤ x.t)
    (hJ : ∀ j, (univ.filter fun i => J i = j).card ≤ 4)
    (hs : Offered x w L W J N alt R T a Y)
    (b : Bool) (e : D8.Dart x) (n : ℕ)
    (hg : ∀ z ∈ Y, Port x w (J z.1) b n e z.2)
    (hK : 0 ≤ K) (hsum : LocalSum d β₀ s₀ K R T a alt Y v) :
    ∑ z ∈ Y, v z ≤ K * portPrice d * Real.exp
      (24 * β₀ * ((R:ℝ) + T) - s₀ * ((alt.map Prod.fst).getD 0 : ℕ) - 128 * β₀ * n) := by
  have hg' : ∀ z ∈ Y.image collapse, Port x w (J z.1) b n e z.2 := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    exact hg u hu
  have hm := port_mass hd hw hj hJ (offered_image hs) b e n hg'
  have h0 : 0 ≤ tariff β₀ s₀ K R T alt := mul_nonneg hK (Real.exp_pos _).le
  refine (collapse_sum hd ε hsum).trans ((mul_le_mul_of_nonneg_left hm h0).trans ?_)
  unfold tariff
  rw [sub_eq_add_neg _ (128 * _ * _),Real.exp_add _ (-(128 * _ * _))]
  exact le_of_eq (by ring)

theorem sheet_layer (hw : (x.P.bareRun w).isSome) (hj : ∀ i, J i ≤ x.t)
    (hs : Offered x w L W J N alt R T a Y)
    (i : ι) (hi : ∀ z ∈ Y, z.1 = i)
    (hK : 0 ≤ K) (hsum : LocalSum d β₀ s₀ K R T a alt Y v) :
    ∑ z ∈ Y, v z ≤ K * sheetPrice d * Real.exp
      (24 * β₀ * ((R:ℝ) + T) - s₀ * ((alt.map Prod.fst).getD 0 : ℕ)) := by
  have hi' : ∀ z ∈ Y.image collapse, z.1 = i := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    exact hi u hu
  have hm := sheet_mass hd hw hj (offered_image hs) i hi'
  have h0 : 0 ≤ tariff β₀ s₀ K R T alt := mul_nonneg hK (Real.exp_pos _).le
  refine (collapse_sum hd ε hsum).trans ((mul_le_mul_of_nonneg_left hm h0).trans ?_)
  unfold tariff
  exact le_of_eq (by ring)


/-- Restore the offered determinant flag from an unlanded row. -/
def restore (q : D4.Inc d) : D4.Inc d := (q.1,{q.2 with out := .mat})

theorem term_inj {wd j : ℕ} {s : Fin d} {name : Option (TieName d)}
    {U : Finset (D4.Inc d)} (hs : ∀ q ∈ U, q ∈ D4.atSlot L x w wd j name s)
    (hm : ∀ q ∈ U, q.1.ch = .mat) {q₀ : D4.Inc d} (he : ∀ q ∈ U, representative q = q₀) :
    Set.InjOn (fun q : D4.Inc d => (q.1.term,q.1.rho)) (U : Set (D4.Inc d)) := by
  intro q hq u hu hp
  have ht : q.1.term = u.1.term := congrArg Prod.fst hp
  have hr : q.1.rho = u.1.rho := congrArg Prod.snd hp
  have h := (he q hq).trans (he u hu).symm
  have hA : D4.mainLeg q.1 = D4.mainLeg u.1 := by
    have hv := congrArg (fun v : D4.Inc d => D4.mainLeg v.1) h
    exact hv
  have hB : D4.testLeg q.1 = D4.testLeg u.1 := by
    have hv := congrArg (fun v : D4.Inc d => D4.testLeg v.1) h
    exact hv
  have hio : q.1.matIO = u.1.matIO := by
    have hv := congrArg (fun v : D4.Inc d => v.1.matIO) h
    exact hv
  have ha : q.1.alt = u.1.alt := by
    have hv := congrArg (fun v : D4.Inc d => v.1.alt) h
    exact hv
  obtain ⟨io,_,h₁,hq'⟩ := slot_code x (hs q hq) (hm q hq)
  obtain ⟨io',_,h₂,hu'⟩ := slot_code x (hs u hu) (hm u hu)
  have hi : io = io' := Option.some.inj (h₁.symm.trans (hio.trans h₂))
  rw [hA,hB,hi,ha,ht,hr] at hq'
  exact hq'.trans hu'.symm

theorem local_of_row (hs : Offered x w L W J N alt R T a Y)
    (hout : ∀ z ∈ Y, z.2.2.out = .mat)
    (hr : ∀ (i : ι) (s : Fin d) (A B : List ℕ) (io : ℕ × ℕ)
      (U : Finset (D4.Inc d)) (q₀ : D4.Inc d),
      (∀ q ∈ U, representative q = q₀) →
      Set.InjOn (fun q : D4.Inc d => (q.1.term,q.1.rho)) (U : Set (D4.Inc d)) →
      (∀ q ∈ U, (i,restore q) ∈ Y ∧
        Layer x w L (W i) (J i) (N i) s alt q.1.term q.1.rho R T a q ∧
        D4.mainLeg q.1 = A ∧ D4.testLeg q.1 = B ∧ q.1.matIO = some io) →
      ∑ q ∈ U, v (i,restore q) ≤ tariff β₀ s₀ K R T alt * nominal d (R+T-a)) :
    LocalSum d β₀ s₀ K R T a alt Y v := by
  intro z hz
  let D := Y.filter fun u => collapse u = z
  let f := fun u : ι × D4.Inc d => origin u.2
  have hback (u) (hu : u ∈ D) : (z.1,restore (f u)) = u := by
    obtain ⟨hy,he⟩ := mem_filter.mp hu
    have he' := congrArg Prod.fst he.symm
    refine Prod.ext he' ?_
    change (u.2.1,{u.2.2 with out := .mat}) = u.2
    rw [← hout u hy]
  have hinj : Set.InjOn f (D : Set (ι × D4.Inc d)) := by
    intro u hu t ht he
    have hb := hback u hu
    rw [he] at hb
    exact hb.symm.trans (hback t ht)
  obtain ⟨s,hz'⟩ := offered_image hs z hz
  obtain ⟨io,_,hio,_⟩ := slot_code x hz'.slot hz'.mat
  have hc (q) (hq : q ∈ D.image f) :
      (z.1,restore q) ∈ Y ∧
      Layer x w L (W z.1) (J z.1) (N z.1) s alt q.1.term q.1.rho R T a q ∧
      D4.mainLeg q.1 = D4.mainLeg z.2.1 ∧ D4.testLeg q.1 = D4.testLeg z.2.1 ∧
      q.1.matIO = some io := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hq
    obtain ⟨hy,he⟩ := mem_filter.mp hu
    have hfst := congrArg Prod.fst he
    have he' : u.1 = z.1 := hfst
    have hb : representative u.2 = z.2 := congrArg Prod.snd he
    obtain ⟨s',ht⟩ := hs u hy
    have hslot := congrArg (fun q : D4.Inc d => q.1.slot) hb
    have hs' : s' = s := Fin.ext (Option.some.inj
      ((P7K.S1.atSlot_row ht.slot).1.symm.trans (hslot.trans (P7K.S1.atSlot_row hz'.slot).1)))
    have hma := congrArg (fun q : D4.Inc d => D4.mainLeg q.1) hb
    have hte := congrArg (fun q : D4.Inc d => D4.testLeg q.1) hb
    have hio' := congrArg (fun q : D4.Inc d => q.1.matIO) hb
    refine ⟨(hback u hu).symm ▸ hy,?_,hma,hte,hio'.trans hio⟩
    rw [← he',← hs']
    exact ht
  have hfix : ∀ q ∈ D.image f, representative q = z.2 := by
    intro q hq
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hq
    exact congrArg Prod.snd (mem_filter.mp hu).2
  have hi := term_inj (fun q hq => (hc q hq).2.1.slot) (fun q hq => (hc q hq).2.1.mat) hfix
  have h := hr _ _ _ _ _ _ _ hfix hi hc
  rw [sum_image hinj] at h
  exact le_trans (sum_le_sum fun u hu => le_of_eq (congrArg v (hback u hu).symm)) h


open P7K.S1

private lemma layer_overlap {q : D4.Inc d} {wd j : ℕ} {name : Option (TieName d)} {s : Fin d}
    (hq : q ∈ D4.atSlot L x w wd j name s) (hm : q.1.ch = .mat) :
    1 ≤ common q.1 ∧ common q.1 ≤ (D4.mainLeg q.1).length-1 ∧
    common q.1 ≤ (D4.testLeg q.1).length-1 ∧
    (D4.mainLeg q.1).take (common q.1+1) = (D4.testLeg q.1).take (common q.1+1) := by
  have hne : q.1.legs ≠ [] := by
    obtain ⟨io,_,_,he⟩ := slot_code x hq hm
    have he' := congrArg (fun q : D4.Inc d => q.1.legs) he
    dsimp only [D4.annotate,specify,prototypes] at he'
    rw [he']
    split <;> simp
  have h := (Geo.atSlot_shape x w hq).1.legs
  have ha : D4.mainLeg q.1 ∈ q.1.legs ∧ D4.testLeg q.1 ∈ q.1.legs := by
    unfold D4.testLeg D4.mainLeg
    cases e : q.1.legs with
    | nil => contradiction
    | cons A l =>
      cases l with
      | nil => exact ⟨List.mem_cons_self,List.mem_cons_self⟩
      | cons B l => exact ⟨List.mem_cons_self,List.mem_cons_of_mem _ List.mem_cons_self⟩
  obtain ⟨_,A,hA,hA'⟩ := h _ ha.1
  obtain ⟨_,B,hB,hB'⟩ := h _ ha.2
  obtain ⟨y,hy,rest,hrest⟩ := Geo.arms_shape x w hA
  obtain ⟨z,hz,tail,htail⟩ := Geo.arms_shape x w hB
  cases Option.some.inj (hy.symm.trans hz)
  have h1 : 1 ≤ min ((D4.mainLeg q.1).length-1) ((D4.testLeg q.1).length-1) := by
    simp only [hA',hB',hrest,htail,List.length_map,List.length_cons]
    omega
  have h2 : (D4.mainLeg q.1).take (1+1) = (D4.testLeg q.1).take (1+1) := by
    rw [hA',hB',hrest,htail]
    rfl
  have hc : common q.1 ≤ min ((D4.mainLeg q.1).length-1) ((D4.testLeg q.1).length-1) :=
    Nat.findGreatest_le _
  exact ⟨Nat.le_findGreatest h1 h2,(le_min_iff.mp hc).1,(le_min_iff.mp hc).2,
    Nat.findGreatest_spec (P := fun b =>
      (D4.mainLeg q.1).take (b+1) = (D4.testLeg q.1).take (b+1)) h1 h2⟩

theorem offered_mk (hs : ∀ z ∈ Y, ∃ s, origin z.2 ∈ D4.atSlot L x w (W z.1) (J z.1) (N z.1) s)
    (hm : ∀ z ∈ Y, z.2.1.ch = .mat)
    (hshape : ∀ z ∈ Y, (D4.mainLeg z.2.1).length-1 = R ∧ (D4.testLeg z.2.1).length-1 = T ∧
      common z.2.1 = a ∧ z.2.1.alt = alt) :
    Offered x w L W J N alt R T a Y := by
  intro z hz
  obtain ⟨s,hq⟩ := hs z hz
  obtain ⟨hR,hT,ha,hL⟩ := hshape z hz
  obtain ⟨hp,hl,hr,he⟩ := layer_overlap hq (hm z hz)
  change 1 ≤ common z.2.1 at hp
  change common z.2.1 ≤ (D4.mainLeg z.2.1).length-1 at hl
  change common z.2.1 ≤ (D4.testLeg z.2.1).length-1 at hr
  refine ⟨s,hq,hm z hz,hL,rfl,rfl,?_,?_,by omega,by omega,by omega,?_⟩
  · change (D4.mainLeg z.2.1).length = _
    omega
  · change (D4.testLeg z.2.1).length = _
    omega
  · rw [←ha]
    exact he

end Price

end CritFPTAS.CA1V2J.P16.P16K3.MatJoint
end
