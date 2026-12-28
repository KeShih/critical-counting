import CritFPTAS.CA1V2_P16K2_P3dartS_cx_Modes

/-!
# A necessary promotion at the maximal output dart

Both off-diagonal identities below extract the derivative calculation
in CA1V2_P16_alt_agy_RowBounds.lean:294–389 before the norm estimate.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K2Skeptic.DartCX
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words Predict P16 P16K P16K2 P16K2S
open Classical P2cx P7K P7K.S1 P22.K.A2.CX altAgy altAgy.W2
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

section Kernel
variable {α : Type} [DecidableEq α] [LinearOrder α]

lemma upper_entry (Qz : Finset α) (c : ℂ) (W f : α → ℝ → ℝ)
    (q e : α) (u : α → ℝ) (hq : q ∈ Qz) (he : e ∈ Qz) (hgt : q < e)
    (hLdiff : DifferentiableAt ℝ (W e) (u e)) :
    SCCube.pderiv (SCCube.k8Field Qz (fun _ => c) W f q) e u =
      (c * (((∏ a ∈ Qz.filter (· < q), SCCube.Lq W f a (u a)) *
        SCCube.Gq W f q (u q) * ∏ a ∈ (Qz.filter (q < ·)).erase e, W a (u a) : ℝ) : ℂ)) *
        ((deriv (W e) (u e) : ℝ) : ℂ) := by
  have heS : e ∈ Qz.filter (q < ·) := mem_filter.mpr ⟨he, hgt⟩
  have hfn : (fun t : ℝ => SCCube.k8Field Qz (fun _ => c) W f q (Function.update u e t)) =
      fun t : ℝ => (c * (((∏ a ∈ Qz.filter (· < q), SCCube.Lq W f a (u a)) *
        SCCube.Gq W f q (u q) * ∏ a ∈ (Qz.filter (q < ·)).erase e, W a (u a) : ℝ) : ℂ)) *
        ((W e t : ℝ) : ℂ) := by
    funext t
    unfold SCCube.k8Field
    rw [if_pos hq, ← Finset.mul_prod_erase _ _ heS, Function.update_self,
      Function.update_of_ne hgt.ne]
    have h1 : ∏ a ∈ Qz.filter (· < q), SCCube.Lq W f a (Function.update u e t a) =
        ∏ a ∈ Qz.filter (· < q), SCCube.Lq W f a (u a) :=
      prod_congr rfl fun a ha => by
        rw [Function.update_of_ne (lt_trans (mem_filter.mp ha).2 hgt).ne]
    have h2 : ∏ a ∈ (Qz.filter (q < ·)).erase e, W a (Function.update u e t a) =
        ∏ a ∈ (Qz.filter (q < ·)).erase e, W a (u a) :=
      prod_congr rfl fun a ha => by rw [Function.update_of_ne (ne_of_mem_erase ha)]
    rw [h1, h2]
    push_cast
    ring
  unfold SCCube.pderiv
  rw [hfn]
  exact ((hLdiff.hasDerivAt.ofReal_comp).const_mul _).deriv

lemma lower_entry (Qz : Finset α) (c : ℂ) (W f : α → ℝ → ℝ)
    (q e : α) (u : α → ℝ) (hq : q ∈ Qz) (he : e ∈ Qz) (hlt : e < q)
    (hLdiff : DifferentiableAt ℝ (SCCube.Lq W f e) (u e)) :
    SCCube.pderiv (SCCube.k8Field Qz (fun _ => c) W f q) e u =
      (c * (((∏ a ∈ (Qz.filter (· < q)).erase e, SCCube.Lq W f a (u a)) *
        SCCube.Gq W f q (u q) * ∏ a ∈ Qz.filter (q < ·), W a (u a) : ℝ) : ℂ)) *
        ((deriv (SCCube.Lq W f e) (u e) : ℝ) : ℂ) := by
  have heS : e ∈ Qz.filter (· < q) := mem_filter.mpr ⟨he, hlt⟩
  have hfn : (fun t : ℝ => SCCube.k8Field Qz (fun _ => c) W f q (Function.update u e t)) =
      fun t : ℝ => (c * (((∏ a ∈ (Qz.filter (· < q)).erase e, SCCube.Lq W f a (u a)) *
        SCCube.Gq W f q (u q) * ∏ a ∈ Qz.filter (q < ·), W a (u a) : ℝ) : ℂ)) *
        ((SCCube.Lq W f e t : ℝ) : ℂ) := by
    funext t
    unfold SCCube.k8Field
    rw [if_pos hq, ← Finset.mul_prod_erase _ _ heS, Function.update_self,
      Function.update_of_ne hlt.ne']
    have h1 : ∏ a ∈ (Qz.filter (· < q)).erase e, SCCube.Lq W f a (Function.update u e t a) =
        ∏ a ∈ (Qz.filter (· < q)).erase e, SCCube.Lq W f a (u a) :=
      prod_congr rfl fun a ha => by rw [Function.update_of_ne (ne_of_mem_erase ha)]
    have h2 : ∏ a ∈ Qz.filter (q < ·), W a (Function.update u e t a) =
        ∏ a ∈ Qz.filter (q < ·), W a (u a) :=
      prod_congr rfl fun a ha => by
        rw [Function.update_of_ne (lt_trans hlt (mem_filter.mp ha).2).ne']
    rw [h1, h2]
    push_cast
    ring
  unfold SCCube.pderiv
  rw [hfn]
  exact ((hLdiff.hasDerivAt.ofReal_comp).const_mul _).deriv

end Kernel

variable {d m : ℕ}
section Matrix
variable {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
  {I : Part d x.t} {c : List (Part d x.t)} {q : D4.Inc d}

lemma outputs_distinct {i : ℕ} {s : Fin d} {r : RowD} (hr : r ∈ D4.outputs x w i s)
    {a b : ℕ} (hio : r.matIO = some (a,b)) :
    D4.undart x a ≠ D4.undart x b := by
  obtain ⟨A,_,ha⟩ := List.mem_flatMap.mp hr
  rcases List.mem_cons.mp ha with rfl|ha
  · cases hio
  obtain ⟨o,_,hu⟩ := List.mem_flatMap.mp ha
  rcases List.mem_cons.mp hu with rfl|hu
  · cases hio
  obtain ⟨⟨e,test⟩,_,he⟩ := List.mem_filterMap.mp hu
  dsimp only at he
  split at he
  · cases he
  rename_i hne
  cases he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hio.symm)
  rw [D1.undart_dart,D1.undart_dart]
  exact hne

lemma distinct_ports (hc : c ∈ D8.placements L p x w) (hI : I ∈ c) (hq : q ∈ D4.rows I.recd)
    {a b : ℕ} (hio : q.1.matIO = some (a,b)) :
    D4.undart x a ≠ D4.undart x b := by
  obtain ⟨_,F,hF,q₀,hq₀,ha,hfs,_⟩ := frame_of hc hI hq
  rw [(S3w.arrows_same ha).matIO] at hio
  obtain ⟨_,h⟩ := hfs F hF
  rcases Geo.frame_row_shape x w h hq₀ with ⟨_,_,hm,_⟩|⟨wd,name,s,h₀,_⟩
  · rw [hm] at hio
    contradiction
  obtain ⟨ℓ,hℓ,t,ht,hq₀'⟩ := mem_atSlot h₀
  obtain ⟨v,hv,hu⟩ := List.mem_flatMap.mp ht
  obtain ⟨i,rfl,_⟩ := mem_alternatives hv
  obtain ⟨_,_,_,_,_,hmio,_⟩ := er_fields (er_of_mem_terms hu)
  rw [hq₀'] at hio
  simp only [D4.annotate,hmio] at hio
  rcases List.mem_cons.mp hℓ with rfl|hℓ
  · cases hio
  exact outputs_distinct hℓ hio

def switches (L : Plan d) (p : Par) (x : Instc d) (η : D6.Sample L p x) (e : D8.Dart x) : Prop :=
  deriv (D6.Grid L p x).hProm (D8.cube L p x (P7.Matrix.env L p x η (P7.Matrix.initial L p x)) e) ≠ 0

def varies (L : Plan d) (p : Par) (x : Instc d) (η : D6.Sample L p x) (e : D8.Dart x) : Prop :=
  let t := D8.cube L p x (P7.Matrix.env L p x η (P7.Matrix.initial L p x)) e
  switches L p x η e ∨ deriv (N2.thBump.normed MeasureTheory.volume) t ≠ 0 ∨
    deriv (D8.minusBump.normed MeasureTheory.volume) t ≠ 0

lemma output_zero (hK : Differentiable ℝ (D6.Grid L p x).hProm)
    (η : D6.Sample L p x) (r : RowD) (hm : r.ch = .mat)
    (D : D8.SlotD x.V d) (pins : D8.Mask d) (z : SC.Proj.Pos (d-1))
    (pm : D8.Dart x → Bool) (R : (D8.Dart x → Bool) → ℂ)
    {a b : ℕ} (hio : r.matIO = some (a,b))
    (hne : D4.undart x a ≠ D4.undart x b)
    (hlo : D4.dart (D4.undart x b) < D4.dart (D4.undart x a) →
      ¬ varies L p x η (D4.undart x b))
    (hflat : ¬ switches L p x η (D4.undart x b)) :
    unitOutput L p x η r D pins z pm R = 0 := by
  let _ : LinearOrder (D8.Dart x) := D8.ordVV
  let y := D8.zVD D z
  let K := D6.Grid L p x
  let T := (pins.filter fun γ => γ ≠ [] ∧ γ.dropLast = z).image (D8.zVD D)
  let W := D8.WqT K y T
  let u := D8.cube L p x (P7.Matrix.env L p x η (P7.Matrix.initial L p x))
  let q := D4.undart x a
  let e := D4.undart x b
  let S := SC.Cover.incTags x.P.GS y
  have he : deriv K.hProm (u e) = 0 := not_ne_iff.mp hflat
  have hW : HasDerivAt (W e) 0 (u e) := by
    unfold W D8.WqT
    split
    · simpa only [show deriv (D6.Grid L p x).hProm (u e) = 0 from he,neg_zero] using ((hK (u e)).hasDerivAt.const_sub (1 : ℝ))
    · exact hasDerivAt_const _ _
  simp only [unitOutput, hm, hio, Option.getD_some]
  apply mul_eq_zero_of_right
  split
  · rename_i hin
    change -SCCube.pderiv (SCCube.k8Field S (fun _ => R pm) W (D8.fqT y) q) e u = 0
    by_cases hq : q ∈ S
    · rcases lt_or_gt_of_ne (show q ≠ e from hne) with hlt | hlt
      · rw [upper_entry S _ _ _ q e u hq hin hlt hW.differentiableAt,hW.deriv]
        simp
      · have hf : HasDerivAt (D8.fqT y e) 0 (u e) := by
          unfold D8.fqT
          split
          · have hs : ContDiff ℝ 2 (N2.thBump.normed MeasureTheory.volume) :=
              N2.thBump.contDiff_normed
            have hz : deriv (N2.thBump.normed MeasureTheory.volume) (u e) = 0 :=
              not_ne_iff.mp fun hd => hlo hlt (Or.inr (Or.inl hd))
            rw [← hz]
            exact (hs.differentiable (by norm_num) _).hasDerivAt
          · have hs : ContDiff ℝ 2 (D8.minusBump.normed MeasureTheory.volume) :=
              D8.minusBump.contDiff_normed
            have hz : deriv (D8.minusBump.normed MeasureTheory.volume) (u e) = 0 :=
              not_ne_iff.mp fun hd => hlo hlt (Or.inr (Or.inr hd))
            rw [← hz]
            exact (hs.differentiable (by norm_num) _).hasDerivAt
        have hL : HasDerivAt (SCCube.Lq W (D8.fqT y) e) 0 (u e) := by
          unfold SCCube.Lq
          simpa only [mul_zero] using hf.const_mul (∫ t in (0:ℝ)..1, W e t)
        rw [lower_entry S _ _ _ q e u hq hin hlt hL.differentiableAt,hL.deriv]
        simp
    · simp [SCCube.pderiv,SCCube.k8Field,hq]
  · split
    · change (-((deriv K.hProm (u e) : ℝ) : ℂ)) * _ = 0
      simp [he]
    · rfl


lemma fixed_zero (hd : 2 ≤ d) (hK : Differentiable ℝ (D6.Grid L p x).hProm)
    (η : D6.Sample L p x) (hm : q.1.ch = .mat)
    (hz : q.1.term ≠ .z4) {a b : ℕ} (hio : q.1.matIO = some (a,b))
    (hne : D4.undart x a ≠ D4.undart x b)
    (hlo : D4.dart (D4.undart x b) < D4.dart (D4.undart x a) →
      ¬ varies L p x η (D4.undart x b))
    (hflat : ¬ switches L p x η (D4.undart x b)) :
    unitFixedRow L p x w hd η (I.recd, q) = 0 := by
  have hat (i : D6.Index d x.t) (n : ℕ) : unitAtDepth L p x w η I.recd q.1 i n none = 0 := by
    simp only [unitAtDepth,hm]
    refine sum_eq_zero fun z _ => ?_
    split
    · have hout := output_zero hK η q.1 hm
      cases h : q.1.alt with
      | none => simp [D8.endpoint,h,fun D pins z pm R => hout D pins z pm R hio hne hlo hflat]
      | some v =>
        obtain ⟨l,b⟩ := v
        simp [D8.endpoint,h,fun D pins z pm R => hout D pins z pm R hio hne hlo hflat]
    · rfl
  cases hi : D6.index x I.recd q with
  | none => simp [unitFixedRow,hi]
  | some i =>
    have hb : unitBefore L p x w η I.recd q.1 i = 0 := by
      simp only [unitBefore,hm]
      split
      · simp [hat]
      · cases ht : q.1.term <;> simp [SC.KID.RowSplitKind.termVal,hat]
    simp [unitFixedRow,hi,hz,hb]

end Matrix
section Placement
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t)
    (η : D6.Sample (plan hd Q ε h) p x)
local notation "L₀" => (plan hd Q ε h)
local notation "Γ" => (OptComp hd Q ε h p x w)
local notation "Q₀" => (optQ hd Q ε h p x w)

theorem necessary_at (γ : Γ) (hn : unitFixedProduct L₀ p x w γ.1.1.2 hd η ≠ 0)
    {e : D8.Dart x} (he : e ∈ Q₀ γ) :
    ∃ q ∈ Q₀ γ, q ≠ e ∧ varies L₀ p x η e ∧
      (D4.dart q ≤ D4.dart e → switches L₀ p x η e) := by
  obtain ⟨i,r,hr,hch,hout⟩ := row_of_dart he
  have hi := List.get_mem γ.1.1.2 i
  obtain ⟨J,hJ,f,hf,hmat,hrc⟩ := predecessor (placed_valid hd Q ε h p x w γ).1 hi hr hch
  have hpl : γ.1.1.2 ∈ D8.placements L₀ p x w := by
    rw [← P21.Occurrence.placed_map]
    exact List.mem_map_of_mem γ.1.2
  obtain ⟨a,b,g,ha,hg⟩ := matrix_ports hpl hJ hf hmat hi hr hrc
  have hne := distinct_ports hpl hJ hf ha
  rw [hg] at hout
  change D4.undart x g = e at hout
  subst e
  refine ⟨D4.undart x a,?_,hne,?_⟩
  · rw [optQ, matDarts, matrixRows_eq_flatMap, List.mem_toFinset]
    exact List.mem_filterMap.mpr ⟨f.1, List.mem_flatMap.mpr
      ⟨J,hJ,List.mem_map.mpr ⟨f,hf,rfl⟩⟩,by simp [hmat,ha]⟩
  have hK : Differentiable ℝ (D6.Grid L₀ p x).hProm :=
    (show ContDiff ℝ 2 N2.hStep from N2.K0_ok.2.2.2.2.2.2.1 2).differentiable (by norm_num)
  have hv := fixed_nonzero hd η hJ hf hn
  have heq := (γ.2.1 J hJ).2.2.2 f hf
  constructor
  · by_contra hc
    exact hv (fixed_zero hd hK η hmat heq ha hne (fun _ => hc) (fun hs => hc (Or.inl hs)))
  · intro hle hfalse
    exact hv (fixed_zero hd hK η hmat heq ha hne (fun hlt => (hlt.not_ge hle).elim) (not_ne_iff.mpr hfalse))

theorem necessary_pair (γ : Γ) (hn : unitFixedProduct L₀ p x w γ.1.1.2 hd η ≠ 0)
    (hne : (Q₀ γ).Nonempty) :
    ∃ q ∈ Q₀ γ, ∃ e ∈ Q₀ γ, q ≠ e ∧
      varies L₀ p x η q ∧ switches L₀ p x η e ∧
      (∀ r ∈ Q₀ γ, varies L₀ p x η r ∧ D4.dart r ≤ D4.dart e) := by
  obtain ⟨e,he,hm⟩ := exists_max_image (Q₀ γ) D4.dart hne
  have ha := @necessary_at d m hd Q ε h p x w η γ hn
  obtain ⟨q,hq,hne,_,hs⟩ := ha he
  have hv (r) (hr : r ∈ Q₀ γ) : varies L₀ p x η r := by
    obtain ⟨_,_,_,h,_⟩ := ha hr
    exact h
  exact ⟨q,hq,e,he,hne,hv q hq,hs (hm q hq),fun r hr => ⟨hv r hr,hm r hr⟩⟩


/-- A necessary condition on the derivative locations alone. -/
def HasPair (L : Plan d) (p : Par) (x : Instc d) (η : D6.Sample L p x) : Prop :=
  ∃ q e : D8.Dart x, q ≠ e ∧ D4.dart q ≤ D4.dart e ∧
    varies L p x η q ∧ switches L p x η e

variable (a : D7.Cover (plan hd Q ε h) p x) (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m)
local notation "Z₀" => (optionalS hd Q ε h p x w η a u z v θ)

theorem support_pair (hx : OK (L₀).K ε p x) (hw : x.P.live w) (C : Connected.Piece (Site' x))
    (hne : Connected.coeff Z₀ C.val ≠ 0) {b : D8.Dart x} (hb : Sum.inr b ∈ C.val) :
    ∃ q e : D8.Dart x, q ≠ e ∧ Sum.inr q ∈ C.val ∧ Sum.inr e ∈ C.val ∧
      switches L₀ p x η e ∧
      (∀ r, Sum.inr r ∈ C.val → varies L₀ p x η r ∧ D4.dart r ≤ D4.dart e) := by
  rw [TimeCX.coeff_eq hd Q ε h p x w η a u z v θ hx hw C] at hne
  obtain ⟨γ,hγ,hn⟩ := exists_ne_zero_of_sum_ne_zero hne
  let c := (optCompEquivCut hd Q ε h p x w).symm γ
  have hm (r : D8.Dart x) : Sum.inr r ∈ C.val ↔ r ∈ Q₀ c := by
    rw [← (mem_filter.mp hγ).2,footprint'_eq_union]
    simp [optQ,c,optCompEquivCut]
  have hp : unitFixedProduct L₀ p x w γ.1.1.2 hd η ≠ 0 := by
    intro he
    exact hn (by simp [cutOptW,rawExact,unitStoppedRows,he])
  obtain ⟨q,hq,e,he,hne,_,hs,hv⟩ :=
    necessary_pair hd Q ε h p x w η c hp ⟨b,(hm b).mp hb⟩
  exact ⟨q,e,hne,(hm q).mpr hq,(hm e).mpr he,hs,fun r hr => hv r ((hm r).mp hr)⟩

theorem pair_of_load (hx : OK (L₀).K ε p x) (hw : x.P.live w) {b : D8.Dart x}
    (hn : 0 < load hd Q ε h p x w η a u z v θ b) :
    HasPair L₀ p x η ∧ varies L₀ p x η b := by
  obtain ⟨C,hC,ht⟩ := exists_ne_zero_of_sum_ne_zero hn.ne'
  have hb : Sum.inr b ∈ C.val := (mem_filter.mp hC).2
  have hc : Connected.coeff Z₀ C.val ≠ 0 := by
    intro hz
    apply ht
    change Real.exp _ * ‖Connected.coeff Z₀ C.val‖ = 0
    rw [hz,norm_zero,mul_zero]
  obtain ⟨q,e,hne,hq,_,hs,hv⟩ := support_pair hd Q ε h p x w η a u z v θ hx hw C hc hb
  exact ⟨⟨q,e,hne,(hv _ hq).2,(hv _ hq).1,hs⟩,(hv _ hb).1⟩

theorem dart_zero_of_no_pair (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (hn : ¬ HasPair L₀ p x η) :
    dartQS hd Q ε h p x w η a u z v θ (δK hd ε h) = 0 := by
  refine sum_eq_zero fun q _ => ?_
  have hz : load hd Q ε h p x w η a u z v θ q = 0 := by
    refine le_antisymm (le_of_not_gt fun hl => hn ?_) (load_nn hd Q ε h p x w η a u z v θ q)
    exact (pair_of_load hd Q ε h p x w η a u z v θ hx hw hl).1
  exact congrArg (· ^ 2) hz |>.trans (by norm_num)

end Placement
end CritFPTAS.CA1V2J.P16.P16K2Skeptic.DartCX
end
