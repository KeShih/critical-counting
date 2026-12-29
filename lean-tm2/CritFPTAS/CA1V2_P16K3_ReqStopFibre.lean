import CritFPTAS.CA1V2_P16K3_ReqStopMenu

/-! Sum the stop tags at fixed gaps and issuing times. The realizing records
may vary between components and between links. In the presence of a numerical
correction the whole sum can retain one bound on the issuing markers. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqStop
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16 P16K P16K2 P16K2S
open Classical altAgy altAgy.W2 P16K.P3acx SC.Words
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

variable {ι X : Type} [Fintype ι]

private theorem sum_codes (s : Finset X) (code : X → ι → CTerm)
    (N : ι → Finset CTerm) (W : ι → CTerm → ℝ) (R : ι → ℝ)
    (hn : ∀ i c, 0 ≤ W i c) (he : ∀ i, CTerm.static ∉ N i)
    (hi : Set.InjOn code (s : Set X))
    (hm : ∀ y ∈ s, ∀ i, code y i ∈ insert CTerm.static (N i))
    {A : ℝ} (hA : 0 < A)
    (hx : ∀ i, ∑ t ∈ N i, W i t ≤ min 1 A * R i)
    (hb : 1 ≤ A ∨ ∀ y ∈ s, ∃ i, code y i ≠ .static) :
    (∑ y ∈ s, ∏ i, W i (code y i)) ≤ A * ∏ i, (W i .static + R i) := by
  rcases hb with hb | hb
  · let T := fun i => insert CTerm.static (N i)
    have hs (i : ι) : ∑ t ∈ T i, W i t ≤ W i .static + R i := by
      unfold T
      rw [sum_insert (he i)]
      exact add_le_add le_rfl (by simpa only [min_eq_left hb, one_mul] using hx i)
    have hn' (i : ι) : 0 ≤ ∑ t ∈ T i, W i t := sum_nonneg fun t _ => hn i t
    refine le_trans ?_ ((prod_le_prod₀ (fun i _ => hn' i) (fun i _ => hs i)).trans
      (le_mul_of_one_le_left (prod_nonneg fun i _ => (hn' i).trans (hs i)) hb))
    rw [prod_univ_sum T W]
    let out := fun q : ι → CTerm => ∏ i, W i (q i)
    change ∑ y ∈ s, out (code y) ≤ _
    rw [← sum_image hi]
    apply sum_le_sum_of_subset_of_nonneg
    · intro q hq
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hq
      exact Fintype.mem_piFinset.mpr (hm y hy)
    · exact fun q _ _ => prod_nonneg fun i _ => hn i _
  · exact LinkSum.marked_product s code .static N W R hA hn he hx hi hm hb

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (α : ℝ)
local notation "L₀" => (plan hd Q ε h)
local notation "θ₀" => (Stop.price hd ε)
local notation "A₀" => (rate hd ε h α)
local notation "H₀" => (charge hd Q ε h p x w η α)
local notation "M₀" => (mark hd Q ε h p x w η α)
local notation "T₀" => (tag hd Q ε h p x w η H₀)

def menuRate := ((d : ℝ) - 1) * |D0.proj5 hd ε| + A₀

theorem menuRate_nn (hα : 0 < α) : 0 ≤ menuRate hd ε h α := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  exact add_nonneg (mul_nonneg (by linarith) (abs_nonneg _)) (rate_nn hd ε h α hα)

theorem fibre (hα : 0 < α) (hw : (x.P.bareRun w).isSome) (hs : SampleGood hd Q ε h p x η)
    (s : Finset X) (code : X → ι → CTerm) (J : X → ι → IRec2 d)
    (j : ι → Fin x.t) (g : ι → ℕ) (S : ι → Finset ℕ)
    (hi : Set.InjOn code (s : Set X))
    (hm : ∀ y ∈ s, ∀ i, code y i ∈ menu (g i) (S i))
    (hgap : ∀ y ∈ s, ∀ i, D5.stopGap (J y i).base (j i).val = g i)
    (hg : ∀ i, 1 ≤ g i ∧ g i ≤ x.t + 1)
    {A : ℝ} (hA : 0 < A)
    (ha : 1 ≤ A ∨ ((∀ i, M₀ (j i).castSucc ≤ A) ∧ ∀ y ∈ s, ∃ i, code y i ≠ .static)) :
    (∑ y ∈ s, ∏ i, T₀ (J y i) (j i) (code y i)) ≤
      A * ∏ i, menuRate hd ε h α * θ₀ ^ g i := by
  rcases s.eq_empty_or_nonempty with he | ⟨z,hz⟩
  · rw [he, sum_empty]
    exact mul_nonneg hA.le (prod_nonneg fun i _ =>
      mul_nonneg (menuRate_nn hd ε h α hα) (pow_nonneg (Stop.price_pos hd ε).le _))
  let W := fun i => T₀ (J z i) (j i)
  let N := fun i => (S i).image (CTerm.u4E (g i))
  let R := fun i => A₀ * θ₀ ^ g i
  have hn (i : ι) (c : CTerm) : 0 ≤ W i c := tag_nn ..
  have hr (i : ι) : 0 ≤ R i :=
    mul_nonneg (rate_nn hd ε h α hα) (pow_nonneg (Stop.price_pos hd ε).le _)
  have he (i : ι) : CTerm.static ∉ N i := by simp [N]
  have hx (i : ι) : ∑ t ∈ N i, W i t ≤ min 1 A * R i := by
    refine (tag_extra hd Q ε h p x w η α (J z i) (j i) (g i)
      hα hw hs (hgap z hz i) (hg i).1 (hg i).2 (S i)).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (hr i)
    rcases ha with h1 | ⟨h2,_⟩
    · rw [min_eq_left h1]
      exact min_le_left _ _
    · exact min_le_min le_rfl (h2 i)
  refine le_trans (le_of_eq ?_) ((sum_codes s code N W R hn he hi hm hA hx
    (ha.imp_right And.right)).trans ?_)
  · refine sum_congr rfl fun y hy => prod_congr rfl fun i _ => ?_
    exact tag_congr hd Q ε h p x w η H₀ (J y i) (j i) (J z i) (code y i)
      (menu_ne_z4 (g i) (hm y hy i)) ((hgap y hy i).trans (hgap z hz i).symm)
  · refine mul_le_mul_of_nonneg_left (prod_le_prod₀
      (fun i _ => add_nonneg (hn i _) (hr i)) (fun i _ => ?_)) hA.le
    rw [menuRate, add_mul]
    exact add_le_add (tag_static hd Q ε h p x w η H₀ (J z i) (j i) (g i) (hgap z hz i)) le_rfl

end CritFPTAS.CA1V2J.P16.P16K3.ReqStop
end

/-! Distribute the row contribution to the z-grade over all actual rows.
The remaining grade has only the five interval charges, independent of
the numerical levels assigned to the stopped rows. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqStop
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16 P16K P16K2 P16K2S
open Classical altAgy altAgy.W2 P16K.P3acx SC.Words P7K
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
  (v : ℂ) (H : Fin (x.t+1) → ℝ)
local notation "L₀" => (plan hd Q ε h)
local notation "C₀" => (D8.placements L₀ p x w)
local notation "G₀" => (Comp hd Q ε h p x w)
local notation "r₀" => (D0.tube hd ε h)

def basePart (L : Plan d) {t : ℕ} (I : Part d t) : ℕ :=
  let b := I.recd.base
  (b.udeg.1 + b.udeg.2.1 + b.udeg.2.2) + b.lCont +
    (if b.tkind = .wall then b.tmark + ell0 - b.first else (b.pad L.block.toV1).card) +
    b.dec + b.rows.length

def baseGrade (L : Plan d) {t : ℕ} (c : List (Part d t)) := (c.map (basePart L)).sum

private theorem part_cost (L : Plan d) {c : List (Part d x.t)}
    (hc : c ∈ D8.placements L p x w) {I : Part d x.t} (hi : I ∈ c) :
    I.cost = basePart L I + ((D4.rows I.recd).map fun q => q.1.kappa).sum := by
  rw [← P21.Occurrence.placed_map] at hc
  obtain ⟨⟨idx,c'⟩,hpl,rfl⟩ := List.mem_map.mp hc
  obtain ⟨_,hco⟩ := (P21.Occurrence.placed_mem L p x w).mp hpl
  have hdec := (hco.resolve_left (List.ne_nil_of_mem hi)).1
  obtain ⟨fs,wired,_,hw,_,heq⟩ := S1.mem_decorate.mp hdec
  rw [heq] at hi
  obtain ⟨W,hW,rfl⟩ := List.mem_map.mp hi
  obtain ⟨F,_,hwF⟩ := S3w.forall₂_mem hw hW
  unfold D4.wire at hwF
  obtain ⟨qs,_,rfl⟩ := List.mem_map.mp hwF
  have he : ((qs.map Prod.fst).map RowD.kappa).sum =
      (qs.map fun q => q.1.kappa).sum := by simp only [List.map_map, Function.comp_def]
  rw [S4c.rows_emit_project, ← he]
  rfl

private theorem grade_split (L : Plan d) (c : List (Part d x.t))
    (hc : ∀ I ∈ c, I.cost = basePart L I + ((D4.rows I.recd).map fun q => q.1.kappa).sum) :
    D8.zGrade c = baseGrade L c +
      ((P7.ordered x c).map fun e => e.2.1.kappa).sum := by
  unfold D8.zGrade baseGrade P7.ordered
  induction c with
  | nil => simp
  | cons I c ih =>
    have h1 := hc I List.mem_cons_self
    have h2 := ih (fun J hJ => hc J (List.mem_cons_of_mem _ hJ))
    rw [List.map_cons, List.sum_cons, h1, h2, List.flatMap_cons, List.map_append,
      List.sum_append, List.map_map, List.map_cons, List.sum_cons]
    simp only [Function.comp_def]
    omega

theorem zGrade (L : Plan d) {c : List (Part d x.t)} (hc : c ∈ D8.placements L p x w) :
    D8.zGrade c = baseGrade L c +
      ∑ o : P7.Occ x c, ((P7.ordered x c).get o).2.1.kappa := by
  rw [grade_split x L c (fun _ hi => part_cost p x w L hc hi), ← List.ofFn_getElem_eq_map,
    Fin.sum_ofFn]
  rfl

def raised (e : P7.Entry d) : ℝ :=
  Real.exp (r₀ * (e.2.1.kappa : ℝ)) * row hd Q ε h p x w η H e

local notation "W₀" => (raised hd Q ε h p x w η H)

theorem raised_nn (e : P7.Entry d) : 0 ≤ W₀ e :=
  mul_nonneg (Real.exp_pos _).le (row_nn ..)

theorem raised_tag (I : IRec2 d) (j : Fin x.t) {g : ℕ} {S : Finset ℕ} {t : CTerm}
    (ht : t ∈ menu g S) :
    W₀ (I, LinkForm.stopRow x w j t) = tag hd Q ε h p x w η H I j t := by
  have he : (LinkForm.stopRow x w j t).1.kappa = LinkForm.linkKappa t := by
    rcases mem_insert.mp ht with rfl | h'
    · simp [LinkForm.linkKappa, LinkForm.stopRow, D4.annotate, D4.vacant, RowD.kappa]
    obtain ⟨r,_,rfl⟩ := mem_image.mp h'
    simp [LinkForm.linkKappa, LinkForm.stopRow, D4.annotate, D4.vacant, RowD.kappa]
  change Real.exp (r₀ * ((LinkForm.stopRow x w j t).1.kappa : ℝ)) * _ = _
  rw [he]
  rfl

theorem raised_prod {c : List (Part d x.t)} (hc : c ∈ C₀) :
    Real.exp r₀ ^ D8.zGrade c * rows hd Q ε h p x w η H c =
      Real.exp r₀ ^ baseGrade L₀ c * ∏ o : P7.Occ x c, W₀ ((P7.ordered x c).get o) := by
  rw [zGrade p x w L₀ hc, pow_add, mul_assoc, ← prod_pow_eq_pow_sum, rows, ← prod_mul_distrib]
  refine congrArg (Real.exp r₀ ^ baseGrade L₀ c * ·) (prod_congr rfl fun i _ => ?_)
  rw [raised, mul_comm r₀, Real.exp_nat_mul]

def outside (γ : G₀) : ℝ :=
  let c := (C₀).get γ.1
  Real.exp r₀ ^ baseGrade L₀ c * ‖Readers.outer L₀ p x w c η a‖ *
    ‖(if (P7.Matrix.darts x (P7.matrixRows x c)).Nodup then (1 : ℂ) else 0)‖ *
    Real.exp (δK hd ε h * ((fp hd Q ε h p x w γ.1).card : ℝ)) *
    2 ^ (dts hd Q ε h p x w γ.1).card

theorem outside_nn (γ : G₀) : 0 ≤ outside hd Q ε h p x w η a γ := by
  unfold outside
  dsimp only
  positivity

private theorem reassociate (b c a d e f u v : ℝ) (h : b * u = c * v) :
    b * a * d * e * f * u = c * a * d * e * f * v := by
  calc
    _ = b * u * a * d * e * f := by ac_rfl
    _ = _ := by rw [h]; ac_rfl

theorem cost_eq (γ : G₀) :
    cost hd Q ε h p x w η a v H γ =
      let c := (C₀).get γ.1
      r₀ ^ P4cx.degree hd Q ε h p x w γ *
        (outside hd Q ε h p x w η a γ *
          ((∏ o : P7.Occ x c, W₀ ((P7.ordered x c).get o)) *
            NormCX.Stop.readerCost hd Q ε h p x w η v c)) *
        altCore.cperm hd ε h ^ (sigC hd Q ε h p x w γ).card := by
  have he := raised_prod hd Q ε h p x w η H (List.get_mem C₀ γ.1)
  let c := (C₀).get γ.1
  have hrow : P4cx.outside hd Q ε h p x w η a γ * rows hd Q ε h p x w η H c =
      outside hd Q ε h p x w η a γ * ∏ o : P7.Occ x c, W₀ ((P7.ordered x c).get o) :=
    reassociate _ _ _ _ _ _ _ _ he
  unfold cost
  dsimp only
  rw [← mul_assoc (P4cx.outside ..), ← mul_assoc (outside ..), hrow]

end CritFPTAS.CA1V2J.P16.P16K3.ReqStop
