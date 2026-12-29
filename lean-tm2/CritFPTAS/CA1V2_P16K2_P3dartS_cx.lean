import CritFPTAS.CA1V2_P16K2_P3dartS_cx_Triangle
import CritFPTAS.CA1V2_P16K2_P3dartS_cx_Replay
import CritFPTAS.CA1V2_P16K2_P3dartS_cx_Clusters
import CritFPTAS.CA1V2_P16K2_P3dartS_cx_Reciprocal
import CritFPTAS.CA1V2_P16K2_P3dartS_cx_Spectrum
import CritFPTAS.CA1V2_P16K2_P3dartS_cx_Normalized

/-!
# Fixed-dart completion estimate for P3dartS

The geometry module proves the hub and near-cycle estimates, including the
payment by graphZ. This file reduces RawPairs to the remaining sum of
products at one fixed dart and two matched paths (LocalProducts). A second
reduction (LocalCounts) factors this sum over unordered canonical records.
The block estimate sums all components which meet only in time sites.
The signed alternative first sums on each exact support and then uses a
two-arm bound at a fixed dart. ActiveGrades also discards samples lacking a derivative pair.
The target assemblies are conditional. For the separately normalized
K3 assembly, Normalized.predictable_dart_zero needs no price hypothesis.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K2Skeptic
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words Predict P16 P16K P16K2 P16K2S
open Classical

set_option maxHeartbeats 750000
set_option maxRecDepth 4096
set_option autoImplicit false

namespace DartCX
open P2cx P7K P7K.S1 altAgy altAgy.W2 ConcreteC
variable {d m : ℕ}

section Local
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t)
    (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
local notation "L₀" => (plan hd Q ε h)
local notation "Γ" => (OptComp hd Q ε h p x w)
local notation "δ₀" => (δK hd ε h)
local notation "K₀" => (D6.Grid L₀ p x)
local notation "μ₀" => (coeff hd Q ε h p x w η a)
local notation "τ₀" => (D0.tube hd ε h)

def tagged (n : ℕ) (t : Root x) (b : Key x) :=
  (candidates hd Q ε h p x w n t).filter (fun γ => incoming x t b γ.1.1.2)

def fiber (n : ℕ) (t : Root x) (b : Key x) :=
  ∑ γ ∈ tagged hd Q ε h p x w n t b, μ₀ γ

local notation "F₀" => (fiber hd Q ε h p x w η a)

def gap (D : ℕ) (i j : ℕ) := i + D + 2 ≤ j ∨ j + D + 2 ≤ i

def usable (r s : ℕ) (t : Root x) (b : Key x) :=
  1 ≤ r ∧ gap (L₀).block.Dc t.2.2.1 b.1 ∧
  t.1 ∈ SC.Cover.incTags x.P.GS (t.2.2.2.getLast?.getD x.P.root) ∧
  b ∈ inKeys x w s t.1

private lemma usable_of_weight {r s : ℕ} {t : Root x} {b : Key x} {γ : Γ}
    (ht : t ∈ roots x w r) (hb : b ∈ keys x w s) (hin : incoming x t b γ.1.1.2)
    (hμ : weight hd Q ε h p x w η a γ ≠ 0) :
    usable hd Q ε h x w r s t b := by
  have hkey := input_eligible hd Q ε h p x w η a hb hin hμ
  obtain ⟨I,hI,e,he,hec,hq,hi,hmain,J,hJ,f,hf,hfc,hr,hj,_⟩ := hin
  have hpl : γ.1.1.2 ∈ D8.placements L₀ p x w := by
    rw [← P21.Occurrence.placed_map]
    exact List.mem_map_of_mem γ.1.2
  obtain ⟨_,_,A,hA,hA',ha⟩ :=
    matrix_label (placed_valid hd Q ε h p x w γ).1 hI he hec
  have heq : A = t.2.2.2 := by
    have hh := congrArg (List.map (vDec x.P)) (hA'.symm.trans hmain)
    simpa [List.map_map, Function.comp_def, vDec_vEnc] using hh
  subst A
  rw [hq] at ha
  refine ⟨?_,?_,ha,hkey⟩
  · obtain ⟨_,_,_,hform,_⟩ := C1c.arms_spec x w hA
    have hl := (key_spec (root_key ht)).2.2
    rw [hform,List.length_cons,List.length_cons] at hl
    omega
  · have hmatch := (matched hpl hI he hJ hf hfc hr).1
    rw [hi,hj] at hmatch
    unfold gap
    rcases hmatch with ⟨_,_,h⟩ | ⟨_,_,h⟩ <;> omega

lemma usable_of_ne {n r s : ℕ} {t : Root x} {b : Key x}
    (ht : t ∈ roots x w r) (hb : b ∈ keys x w s) (hne : F₀ n t b ≠ 0) :
    usable hd Q ε h x w r s t b := by
  obtain ⟨γ,hγ,hc⟩ := exists_ne_zero_of_sum_ne_zero hne
  have hin := (mem_filter.mp hγ).2
  have hμ : weight hd Q ε h p x w η a γ ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (D0.tube_pos hd ε h).ne') hc
  exact usable_of_weight hd Q ε h p x w η a (γ := γ) ht hb hin hμ

lemma root_last {t : Root x} {r : ℕ} (ht : t ∈ roots x w r) :
    t.2.2.2.getLast? = some t.2.1 :=
  ((SCGeom.mem_armsTo _).mp (mem_sigma.mp (mem_sigma.mp (mem_sigma.mp ht).2).2).2).2.2

/-- With one path fixed, two roots at the same dart must coincide. -/
lemma root_inj {r : ℕ} {i : Key x} {S : Finset (Root x)}
    (hS : S ⊆ (roots x w r).filter (fun t => t.2.2 = i)) :
    Set.InjOn (fun t : Root x => t.1) (S : Set (Root x)) := by
  rintro ⟨q,y,a⟩ ht ⟨q',y',a'⟩ ht' rfl'
  obtain ⟨ht,ha⟩ := mem_filter.mp (hS ht)
  obtain ⟨ht',ha'⟩ := mem_filter.mp (hS ht')
  change q = q' at rfl'
  change a = i at ha
  change a' = i at ha'
  subst q' a a'
  have hy : y = y' := Option.some.inj ((root_last x w ht).symm.trans (root_last x w ht'))
  rw [hy]

def liveRoots (r n : ℕ) (i b : Key x) :=
  ((roots x w r).filter (fun t => t.2.2 = i)).filter (fun t => F₀ n t b ≠ 0)

lemma live_card {r n s : ℕ} {i b : Key x} (hb : b ∈ keys x w s) :
    (liveRoots hd Q ε h p x w η a r n i b).card ≤ 2 * (d + 1) := by
  refine le_trans ?_ (incTags_card_le x (i.2.getLast?.getD x.P.root))
  refine card_le_card_of_injOn (fun t => t.1) ?_
    (root_inj x w (r := r) (i := i) (filter_subset _ _))
  intro t ht
  obtain ⟨ht,hn⟩ := mem_filter.mp ht
  obtain ⟨ht,hi⟩ := mem_filter.mp ht
  rw [← hi]
  exact (usable_of_ne hd Q ε h p x w η a ht hb hn).2.2.1

def ceiling (D r n s : ℕ) :=
  unitPrice hd ε h D ^ n * ((d : ℝ)⁻¹ / decay d) ^ (r+s) / (2 * ((d : ℝ)+1))

lemma ceiling_nn (D r n s : ℕ) : 0 ≤ ceiling hd ε h D r n s := by
  have hunit := unitPrice_nn hd ε h D
  have hdec := decay_pos d
  unfold ceiling
  positivity

def Single (r n s : ℕ) :=
  ∀ t ∈ roots x w r, ∀ b ∈ keys x w s, usable hd Q ε h x w r s t b →
    meeting x w ((L₀).block.Dc+1) t.2.2 b →
    F₀ n t b ≤ ceiling hd ε h ((L₀).block.Dc+1) r n s

lemma raw_of_single {r n s : ℕ} (hs : Single hd Q ε h p x w η a r n s) :
    RawEstimate hd Q ε h p x w η a r n s := by
  intro i _ b hb hm
  let S := liveRoots hd Q ε h p x w η a r n i b
  let C := ceiling hd ε h ((L₀).block.Dc+1) r n s
  have hn : 0 ≤ C := ceiling_nn hd ε h _ _ _ _
  have hc : (S.card : ℝ) ≤ 2 * ((d : ℝ)+1) := by
    exact_mod_cast live_card hd Q ε h p x w η a (r := r) (n := n) (i := i) hb
  calc
    _ = ∑ t ∈ S, F₀ n t b := by
      unfold rawBundle
      symm
      refine sum_subset (filter_subset _ _) fun t ht ht' => ?_
      by_contra he
      exact ht' (mem_filter.mpr ⟨ht,he⟩)
    _ ≤ ∑ _t ∈ S, C := by
      refine sum_le_sum fun t ht => ?_
      obtain ⟨ht,hne⟩ := mem_filter.mp ht
      obtain ⟨ht,hi⟩ := mem_filter.mp ht
      exact hs t ht b hb (usable_of_ne hd Q ε h p x w η a ht hb hne) (hi.symm ▸ hm)
    _ ≤ 2 * ((d : ℝ)+1) * C := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc hn
    _ = _ := mul_div_cancel₀ _ (by positivity)

/-! ### Separating the outer factor from the row product -/

def oneOuter (I : Part d x.t) :=
  replayCost I * (SCAn.A20.a20C (K₀).ε0 ^ Outer.demands L₀ x w I *
    Real.exp ((K₀).ε0 * Outer.volume L₀ x w I))

lemma oneOuter_nn (I : Part d x.t) : 0 ≤ oneOuter hd Q ε h p x w I := by
  have := replayUnit_pos d
  have := thetaW_pos hd
  have := SCAn.A20.a20C_pos (Outer.eps_pos hd Q ε h p x)
  unfold oneOuter replayCost
  positivity

def outerBound (c : List (Part d x.t)) :=
  (c.map (oneOuter hd Q ε h p x w)).prod

lemma outer_dom (hr : 1 ≤ p.R) {c : List (Part d x.t)}
    (hc : c ∈ D8.placements L₀ p x w) (σ : Finset x.V)
    (ys : List (Part d x.t)) (hys : ∀ I ∈ ys, I ∈ c) :
    (ys.map (Outer.price L₀ p x w σ)).prod ≤ outerBound hd Q ε h p x w ys := by
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  have ha := (SCAn.A20.a20C_pos (Outer.eps_pos hd Q ε h p x)).le
  unfold outerBound
  induction ys with
  | nil => exact le_rfl
  | cons I ys ih =>
    simp only [List.map_cons,List.prod_cons]
    refine mul_le_mul ?_ (ih fun J hJ => hys J (List.mem_cons_of_mem _ hJ))
      (List.prod_nonneg ?_) (oneOuter_nn hd Q ε h p x w I)
    · exact mul_le_mul_of_nonneg_right
        (weight_cont hd Q L₀ p x w hr hg hc (hys I List.mem_cons_self) σ _)
        (mul_nonneg (pow_nonneg ha _) (Real.exp_pos _).le)
    · intro z hz
      obtain ⟨J,_,rfl⟩ := List.mem_map.mp hz
      exact mul_nonneg (Outer.nonneg ..) (mul_nonneg (pow_nonneg ha _) (Real.exp_pos _).le)

def rowCost (c : List (Part d x.t)) :=
  ∏ j : P7.Occ x c, ‖unitFixedRow L₀ p x w hd η ((P7.ordered x c).get j)‖

def productCost (γ : Γ) :=
  let c := γ.1.1.2
  Real.exp (L₀).K.ν ^ D8.zGrade c *
    (outerBound hd Q ε h p x w c * rowCost hd Q ε h p x w η c) *
      Real.exp (δ₀ * ((footprint' L₀ x c).card : ℝ))

lemma coeff_le_product (hx : OK (L₀).K ε p x) (γ : Γ) :
    μ₀ γ ≤ productCost hd Q ε h p x w η γ := by
  let c := γ.1.1.2
  have hpl : c ∈ D8.placements L₀ p x w := by
    rw [← P21.Occurrence.placed_map]
    exact List.mem_map_of_mem γ.1.2
  have hout : ‖Readers.outer L₀ p x w c η a‖ ≤ outerBound hd Q ε h p x w c :=
    (Outer.bound L₀ p x w (Outer.eps_pos hd Q ε h p x)
      (Readers.atTail L₀ p x η a (P8.basePoint L₀ p x).2.2.2) c).trans
        (outer_dom hd Q ε h p x w hx.1 hpl η.1 c (fun _ hI => hI))
  have hind : ‖(if (P7.Matrix.darts x (P7.matrixRows x c)).Nodup then
      (1 : ℂ) else 0)‖ ≤ 1 := by split <;> simp
  have hrow : ‖unitStoppedRows L₀ p x w c hd η 0‖ = rowCost hd Q ε h p x w η c := by
    unfold rowCost c
    rw [opt_product hd Q ε h p x w η γ,unitFixedProduct,norm_prod]
  have hsc := Copies.scalar_bound Q L₀ p x.P w hd (P3acx.firstOrder Q x.t) c
  have hc : ‖optW hd Q ε h p x w η a 1 1 0 (P3acx.firstOrder Q x.t) γ‖ ≤
      outerBound hd Q ε h p x w c * rowCost hd Q ε h p x w η c := by
    unfold optW rawExact
    simp only [mon, Pi.one_apply, one_pow, one_mul, norm_mul]
    refine (mul_le_of_le_one_right (by positivity) hsc).trans ?_
    exact mul_le_mul hout ((mul_le_of_le_one_left (norm_nonneg _) hind).trans_eq hrow)
      (by positivity) ((norm_nonneg _).trans hout)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc
    (pow_nonneg (Real.exp_pos _).le _)) (Real.exp_pos _).le

/-- A purely positive product bound, after all length and degree payments.
Only nonzero terms at fixed compatible input and output ports are needed. -/
def Products (r n s : ℕ) :=
  ∀ t ∈ roots x w r, ∀ b ∈ keys x w s, usable hd Q ε h x w r s t b →
    meeting x w ((L₀).block.Dc+1) t.2.2 b →
    (∑ γ ∈ (tagged hd Q ε h p x w n t b).filter
      (fun γ => rowCost hd Q ε h p x w η γ.1.1.2 ≠ 0 ∧
        (P7.Matrix.darts x (P7.matrixRows x γ.1.1.2)).Nodup),
        productCost hd Q ε h p x w η γ) ≤ ceiling hd ε h ((L₀).block.Dc+1) r n s

lemma single_of_products (hx : OK (L₀).K ε p x) {r n s : ℕ}
    (hP : Products hd Q ε h p x w η r n s) :
    Single hd Q ε h p x w η a r n s := by
  intro t ht b hb hf hm
  refine le_trans ?_ (hP t ht b hb hf hm)
  rw [sum_filter]
  refine sum_le_sum fun γ _ => ?_
  split
  · exact coeff_le_product hd Q ε h p x w η a hx γ
  · rename_i hbad
    by_cases hzero : rowCost hd Q ε h p x w η γ.1.1.2 = 0
    · exact (coeff_le_product hd Q ε h p x w η a hx γ).trans_eq (by simp [productCost,hzero])
    · have hdup : ¬ (P7.Matrix.darts x (P7.matrixRows x γ.1.1.2)).Nodup := fun hc => hbad ⟨hzero,hc⟩
      simp [coeff, optW, rawExact, hdup]

/-! ### Factoring the completion sum over unordered local records

Each optional part ends in a word. Its declarations therefore depend on
the work list, never on the frozen spans of the full replay. CanonPart
already contains everything needed for the positive weight of this part.
-/

def localPart (x : Instc d) (u : CanonPart d x.t) : Part d x.t :=
  {u.core with hist := {dummyHist d x.t with work := u.work}}

def records (γ : Γ) : Finset (CanonPart d x.t) :=
  (γ.1.1.2.map (canonPart L₀ p)).toFinset

local notation "R₀" => (records hd Q ε h p x w)

lemma records_injective (hx : OK (L₀).K ε p x) : Function.Injective R₀ := by
  intro γ γ' he
  exact Subtype.ext (placed_canon_toFinset_injective hd Q ε h p x w hx he)

lemma records_nodup (hx : OK (L₀).K ε p x) (γ : Γ) :
    (γ.1.1.2.map (canonPart L₀ p)).Nodup := by
  have hp := placed_canon_pairwise_lt hd Q ε h p x w hx γ.1
  exact hp.imp fun {_ _} hlt he => (Nat.ne_of_lt hlt) (congrArg (fun u : CanonPart d x.t => u.core.recd.base.first) he)

lemma word_end (γ : Γ) {I : Part d x.t} (hI : I ∈ γ.1.1.2) :
    ∃ u, D4.terminal I.hist = .wd u := by
  have hk : I.recd.base.tkind = D4.kind (D4.terminal I.hist) := by
    obtain ⟨fs,wired,hf,hw,_,hc⟩ := S1.mem_decorate.mp (placed_valid hd Q ε h p x w γ).1
    rw [hc] at hI
    obtain ⟨G,hG,rfl⟩ := List.mem_map.mp hI
    obtain ⟨F,hF,hg⟩ := S3w.forall₂_mem hw hG
    obtain ⟨_,_,hfr⟩ := S3w.forall₂_mem hf hF
    obtain ⟨qs,_,rfl⟩ := S3w.wire_rows hg
    exact (S3w.frame_gen hfr).kind
  cases ht : D4.terminal I.hist with
  | wd u => exact ⟨u,rfl⟩
  | ob i j l =>
    rw [ht] at hk
    exact (nonwall γ.2.1 hI hk).elim

lemma local_tags (γ : Γ) {I : Part d x.t} (hI : I ∈ γ.1.1.2) :
    tags L₀ x w (localPart x (canonPart L₀ p I)) = tags L₀ x w I := by
  obtain ⟨u,hu⟩ := word_end hd Q ε h p x w γ hI
  have he : D4.terminal (localPart x (canonPart L₀ p I)).hist = .wd u := hu
  unfold tags D4.tagSets D4.declarations
  rw [he,hu]
  rfl

lemma rowCost_list (c : List (Part d x.t)) :
    rowCost hd Q ε h p x w η c = ((P7.ordered x c).map fun e =>
      ‖unitFixedRow L₀ p x w hd η e‖).prod := by
  rw [← List.ofFn_getElem_eq_map,Fin.prod_ofFn]
  rfl

lemma rowCost_cons (I : Part d x.t) (c : List (Part d x.t)) :
    rowCost hd Q ε h p x w η (I :: c) =
      rowCost hd Q ε h p x w η [I] * rowCost hd Q ε h p x w η c := by
  simp only [rowCost_list,P7.ordered,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,List.map_append,List.prod_append]

def partBase (c : List (Part d x.t)) :=
  Real.exp (L₀).K.ν ^ D8.zGrade c *
    (outerBound hd Q ε h p x w c * rowCost hd Q ε h p x w η c)

local notation "B₀" => (partBase hd Q ε h p x w η)

lemma partBase_nonneg (c : List (Part d x.t)) : 0 ≤ B₀ c := by
  have ho : 0 ≤ outerBound hd Q ε h p x w c := by
    refine List.prod_nonneg fun z hz => ?_
    obtain ⟨J,_,rfl⟩ := List.mem_map.mp hz
    exact oneOuter_nn hd Q ε h p x w J
  have hr : 0 ≤ rowCost hd Q ε h p x w η c := prod_nonneg fun _ _ => norm_nonneg _
  unfold partBase
  positivity

lemma partBase_cons (I : Part d x.t) (c : List (Part d x.t)) :
    B₀ (I :: c) = B₀ [I] * B₀ c := by
  unfold partBase
  rw [rowCost_cons]
  simp only [outerBound,D8.zGrade,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    List.sum_cons,List.sum_nil,add_zero,pow_add]
  ring

def partPrice (u : CanonPart d x.t) :=
  let I := localPart x u
  B₀ [I] * Real.exp (δ₀ * ((sites' L₀ x I).card : ℝ))

local notation "P₀" => (partPrice hd Q ε h p x w η)

lemma partPrice_eq (γ : Γ) {I : Part d x.t} (hI : I ∈ γ.1.1.2) :
    P₀ (canonPart L₀ p I) =
      B₀ [I] * Real.exp (δ₀ * ((sites' L₀ x I).card : ℝ)) := by
  have he := local_tags hd Q ε h p x w γ hI
  simp only [partPrice,partBase,outerBound,List.map_singleton,oneOuter,Outer.demands,Outer.volume,he]
  rfl

lemma factor_le (γ : Γ) (c : List (Part d x.t)) (hc : ∀ I ∈ c, I ∈ γ.1.1.2) :
    B₀ c * Real.exp (δ₀ * ((footprint' L₀ x c).card : ℝ)) ≤
      ((c.map (canonPart L₀ p)).map P₀).prod := by
  induction c with
  | nil =>
    simp [partBase,outerBound,D8.zGrade,rowCost_list,P7.ordered,footprint']
  | cons I c ih =>
    have hp := partBase_nonneg hd Q ε h p x w η [I]
    have hq := partBase_nonneg hd Q ε h p x w η c
    have he : Real.exp (δ₀ * ((footprint' L₀ x (I :: c)).card : ℝ)) ≤
        Real.exp (δ₀ * ((sites' L₀ x I).card : ℝ)) *
          Real.exp (δ₀ * ((footprint' L₀ x c).card : ℝ)) := by
      rw [← Real.exp_add,← mul_add,Real.exp_le_exp,footprint'_cons]
      refine mul_le_mul_of_nonneg_left ?_ (δK_pos hd ε h).le
      exact_mod_cast card_union_le _ _
    rw [partBase_cons,List.map_cons,List.map_cons,List.prod_cons,
      partPrice_eq hd Q ε h p x w η γ (hc I List.mem_cons_self)]
    refine (mul_le_mul_of_nonneg_left he (mul_nonneg hp hq)).trans ?_
    rw [mul_mul_mul_comm]
    exact mul_le_mul_of_nonneg_left (ih fun J hJ => hc J (List.mem_cons_of_mem _ hJ))
      (mul_nonneg hp (Real.exp_pos _).le)

lemma product_le_records (hx : OK (L₀).K ε p x) (γ : Γ) :
    productCost hd Q ε h p x w η γ ≤ ∏ u ∈ R₀ γ, P₀ u := by
  rw [records,List.prod_toFinset _ (records_nodup hd Q ε h p x w hx γ)]
  exact factor_le hd Q ε h p x w η γ _ fun _ hI => hI


def supported (n : ℕ) (t : Root x) (b : Key x) :=
  (tagged hd Q ε h p x w n t b).filter (fun γ =>
    rowCost hd Q ε h p x w η γ.1.1.2 ≠ 0 ∧
    (P7.Matrix.darts x (P7.matrixRows x γ.1.1.2)).Nodup)

def families (n : ℕ) (t : Root x) (b : Key x) :=
  (supported hd Q ε h p x w η n t b).image R₀

local notation "G₀" => (families hd Q ε h p x w η)

/-- Each marked configuration has at least two parts and the number
of parts is bounded by the total degree, independently of the graph. -/
lemma family_card (hx : OK (L₀).K ε p x) (hw : x.P.live w) {n : ℕ} {t : Root x} {b : Key x}
    {S : Finset (CanonPart d x.t)} (hS : S ∈ G₀ n t b) : 2 ≤ S.card ∧ S.card ≤ n := by
  obtain ⟨γ,hγ,rfl⟩ := mem_image.mp hS
  obtain ⟨hc,hin⟩ := mem_filter.mp (mem_filter.mp hγ).1
  have hdeg := (mem_filter.mp hc).2
  rw [records,List.toFinset_card_of_nodup (records_nodup hd Q ε h p x w hx γ), List.length_map]
  refine ⟨?_, (parts_le_degree hd Q ε h p x w hx hw γ).trans_eq hdeg⟩
  obtain ⟨I,hI,e,he,hm,_⟩ := hin
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hI
  obtain ⟨j,hne,_⟩ := receiver (placed_valid hd Q ε h p x w γ).2 (i := i) he hm
  by_contra! hl
  exact hne (Fin.ext (by omega))

lemma family_degree (hx : OK (L₀).K ε p x) {n : ℕ} {t : Root x} {b : Key x}
    {S : Finset (CanonPart d x.t)} (hS : S ∈ G₀ n t b) :
    ∑ u ∈ S, degTotal u.core.intrinsic = n := by
  obtain ⟨γ,hγ,rfl⟩ := mem_image.mp hS
  have hdeg := (mem_filter.mp (mem_filter.mp (mem_filter.mp hγ).1).1).2
  rw [records,List.sum_toFinset _ (records_nodup hd Q ε h p x w hx γ), List.map_map]
  rw [degree,degTotal_uGrade_eq_sum] at hdeg
  exact hdeg

lemma products_le_families (hx : OK (L₀).K ε p x) (n : ℕ) (t : Root x) (b : Key x) :
    ∑ γ ∈ supported hd Q ε h p x w η n t b, productCost hd Q ε h p x w η γ ≤
      ∑ S ∈ G₀ n t b, ∏ u ∈ S, P₀ u := by
  rw [families,sum_image (records_injective hd Q ε h p x w hx).injOn]
  exact sum_le_sum fun γ _ => product_le_records hd Q ε h p x w η hx γ

/-- Fix the number of records before counting. A single configuration
does not carry any ordering or placement multiplicity. -/
def Count (r n s : ℕ) :=
  ∀ t ∈ roots x w r, ∀ b ∈ keys x w s, usable hd Q ε h x w r s t b →
    meeting x w ((L₀).block.Dc+1) t.2.2 b →
    ∀ k, 2 ≤ k → k ≤ n →
      (∑ S ∈ (G₀ n t b).filter (fun S => S.card = k), ∏ u ∈ S, P₀ u) ≤
        ceiling hd ε h ((L₀).block.Dc+1) r n s * (1/2 : ℝ) ^ k

lemma sum_by_size {α : Type*} (G : Finset (Finset α)) (f : Finset α → ℝ)
    {n : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hs : ∀ S ∈ G, 2 ≤ S.card ∧ S.card ≤ n)
    (hc : ∀ k, 2 ≤ k → k ≤ n →
      ∑ S ∈ G.filter (fun S => S.card = k), f S ≤ C * (1/2 : ℝ) ^ k) :
    ∑ S ∈ G, f S ≤ C := by
  refine sum_degree G Finset.card f hC (fun S hS =>
    lt_of_lt_of_le (by decide : 0 < 2) (hs S hS).1) ?_
  intro k _
  by_cases hsize : 2 ≤ k ∧ k ≤ n
  · exact hc k hsize.1 hsize.2
  have hempty : G.filter (fun S => S.card = k) = ∅ := by
    refine eq_empty_of_forall_notMem fun S hmem => ?_
    obtain ⟨hS,he⟩ := mem_filter.mp hmem
    rw [← he] at hsize
    exact hsize (hs S hS)
  rw [hempty,sum_empty]
  exact mul_nonneg hC (by positivity)

theorem products_of_count (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    {r n s : ℕ} (hc : Count hd Q ε h p x w η r n s) :
    Products hd Q ε h p x w η r n s := by
  intro t ht b hb hu hm
  refine (products_le_families hd Q ε h p x w η hx n t b).trans ?_
  exact sum_by_size (G₀ n t b) (fun S => ∏ u ∈ S, P₀ u)
    (ceiling_nn hd ε h ((L₀).block.Dc+1) r n s)
    (fun S hS => family_card hd Q ε h p x w η hx hw hS) (hc t ht b hb hu hm)


/-! ### Closing an entire component under incidences before summing -/

open Cluster

def times (u : CanonPart d x.t) := Fibre.sites L₀ u.core

local notation "Y₀" => (times hd Q ε h x)
local notation "Ω" => (Finset (CanonPart d x.t))

lemma joined_records (γ : Γ) : Joined Y₀ (R₀ γ) := by
  intro T ht hn hc
  let c := γ.1.1.2
  let g : Part d x.t → CanonPart d x.t := canonPart L₀ p
  let test : Part d x.t → Bool := fun I => decide (g I ∈ T)
  have hmem (I : Part d x.t) (hI : I ∈ c) : g I ∈ R₀ γ :=
    List.mem_toFinset.mpr (List.mem_map_of_mem hI)
  have hf : c.filter test ≠ [] := by
    obtain ⟨u,hu⟩ := hn
    obtain ⟨I,hI,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (ht hu))
    have hm : I ∈ c.filter test := List.mem_filter.mpr ⟨hI,decide_eq_true hu⟩
    intro he
    rw [he] at hm
    exact List.not_mem_nil hm
  have hb : c.filter (fun I => !test I) ≠ [] := by
    obtain ⟨u,hu⟩ := hc
    obtain ⟨hs,hnt⟩ := mem_sdiff.mp hu
    obtain ⟨I,hI,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
    have hm : I ∈ c.filter (fun I => !test I) :=
      List.mem_filter.mpr ⟨hI,by simp [test,g,hnt]⟩
    intro he
    rw [he] at hm
    exact List.not_mem_nil hm
  have hnsep : ¬ Disjoint (Fibre.footprint L₀ (c.filter test))
      (Fibre.footprint L₀ (c.filter fun I => !test I)) :=
    fun hdis => (γ.2.2.2 test hdis).elim hf hb
  obtain ⟨i,ha,hb'⟩ := not_disjoint_iff.mp hnsep
  obtain ⟨I,hI,hi⟩ := (W2.mem_footprint_iff _ _ _).mp ha
  obtain ⟨J,hJ,hj⟩ := (W2.mem_footprint_iff _ _ _).mp hb'
  obtain ⟨hjc,hjT⟩ := List.mem_filter.mp hJ
  have hT : g I ∈ T := of_decide_eq_true (List.mem_filter.mp hI).2
  have hNT : g J ∉ T := by simpa [test] using hjT
  exact ⟨i,mem_biUnion.mpr ⟨g I,hT,hi⟩,
    mem_biUnion.mpr ⟨g J,mem_sdiff.mpr ⟨hmem J hjc,hNT⟩,hj⟩⟩

def arrow {t : ℕ} (u v : CanonPart d t) : Prop :=
  v.core.recd.base.tmark ∈ u.core.recd.base.tgts ∨
  ∃ e ∈ D4.rows u.core.recd, ∃ f ∈ D4.rows v.core.recd, e.2.rcv = some f.2.rid

def link {t : ℕ} (u v : CanonPart d t) : Prop := arrow u v ∨ arrow v u

lemma link_symm {t : ℕ} (u v : CanonPart d t) : link u v → link v u := Or.symm

def markRows (t : Root x) (b : Key x) (I J : IRec2 d) : Prop :=
  ∃ e ∈ D4.rows I, e.1.ch = .mat ∧
    D4.undart x (e.1.matIO.getD (0,0)).1 = t.1 ∧ e.1.pos = t.2.2.1 ∧
    D4.mainLeg e.1 = t.2.2.2.map vEnc ∧
    ∃ f ∈ D4.rows J, f.1.ch = .mat ∧ f.2.rcv = some e.2.rid ∧
      f.1.pos = b.1 ∧ b.2.map vEnc <+: D4.testLeg f.1 ∧
      P22.K.A2.CX.lastSite x (D4.testLeg f.1) = b.2.getLast?.getD x.P.root

def marked (t : Root x) (b : Key x) (B : Ω) : Prop :=
  ∃ u ∈ B, ∃ v ∈ B, markRows x t b u.core.recd v.core.recd

lemma marked_of_incoming {t : Root x} {b : Key x} {S : Ω} {c : List (Part d x.t)}
    (g : Part d x.t → CanonPart d x.t)
    (hg : ∀ I, (g I).core.recd = I.recd)
    (hS : ∀ I ∈ c, g I ∈ S) (hin : incoming x t b c) :
    marked x t b S := by
  obtain ⟨I,hI,e,he,hec,hq,hi,hmain,J,hJ,hrest⟩ := hin
  refine ⟨g I,hS I hI,g J,hS J hJ,?_⟩
  rw [hg,hg]
  exact ⟨e,he,hec,hq,hi,hmain,hrest⟩

lemma marked_link {t : Root x} {b : Key x} {u v : CanonPart d x.t}
    (hm : markRows x t b u.core.recd v.core.recd) : link u v := by
  obtain ⟨e,he,_,_,_,_,f,hf,_,hrec,_⟩ := hm
  exact .inr (.inr ⟨f,hf,e,he,hrec⟩)

lemma pick_marked {t : Root x} {b : Key x} {S : Ω} {G : Finset Ω}
    (hS : S ∈ G) (hm : marked x t b S) :
    ∃ B ∈ (blocks link G).filter (marked x t b), Cluster.Closed link S B ∧ B.Nonempty := by
  obtain ⟨u,hu,v,hv,hrow⟩ := hm
  have hr : Remnant link G S := ⟨S,hS,Cluster.Closed.refl _⟩
  obtain ⟨B,hB,hc,huB⟩ := hr.pick link_symm hu
  have hvB : v ∈ B := hc.2 u huB v hv (marked_link x hrow)
  exact ⟨B,mem_filter.mpr ⟨hB,u,huB,v,hvB,hrow⟩,hc,⟨u,huB⟩⟩

lemma marked_block {n : ℕ} {t : Root x} {b : Key x} {S : Ω}
    (hS : S ∈ G₀ n t b) :
    ∃ B ∈ (blocks link (G₀ n t b)).filter (marked x t b), Cluster.Closed link S B ∧ B.Nonempty := by
  apply pick_marked x hS
  obtain ⟨γ,hγ,rfl⟩ := mem_image.mp hS
  have hin : incoming x t b γ.1.1.2 := (mem_filter.mp (mem_filter.mp hγ).1).2
  exact marked_of_incoming x (canonPart L₀ p) (fun _ => rfl)
    (fun _ hi => List.mem_toFinset.mpr (List.mem_map_of_mem hi)) hin

lemma unitPrice_pos (D : ℕ) : 0 < unitPrice hd ε h D := by
  have ht := D0.tube_pos hd ε h
  have hs := scale_pos hd ε h
  have hl := sub_pos.mpr (decay_lt hd)
  have hc : 0 < credit d D := by
    have := pairCost_pos hd D
    have := basePrice_pos hd
    have := sub_pos.mpr (slack_lt hd)
    unfold credit
    positivity
  unfold unitPrice
  exact div_pos (lt_min zero_lt_one (Real.sqrt_pos.mpr (by positivity))) (by positivity)

def chargeRadius (L : Plan d) := L.block.Dc + 1

local notation "U₀" => (unitPrice hd ε h (chargeRadius L₀))

def normalized (u : CanonPart d x.t) := P₀ u / U₀ ^ degTotal u.core.intrinsic

local notation "N₀" => (normalized hd Q ε h p x w η)

lemma normalized_nn (u : CanonPart d x.t) : 0 ≤ N₀ u :=
  div_nonneg (mul_nonneg (partBase_nonneg hd Q ε h p x w η _) (Real.exp_pos _).le)
    (pow_nonneg (unitPrice_nn hd ε h _) _)

lemma sum_normalized (hx : OK (L₀).K ε p x) (n : ℕ) (t : Root x) (b : Key x) :
    ∑ S ∈ G₀ n t b, Cluster.wt N₀ S = (∑ S ∈ G₀ n t b, ∏ u ∈ S, P₀ u) / U₀ ^ n := by
  rw [Finset.sum_div]
  refine sum_congr rfl fun S hS => ?_
  unfold Cluster.wt normalized
  rw [prod_div_distrib,prod_pow_eq_pow_sum,family_degree hd Q ε h p x w η hx hS]

def timeSum (n : ℕ) (t : Root x) (b : Key x) (q : ℝ) :=
  AtSites N₀ Y₀ link (G₀ n t b) q

def pairSum (n : ℕ) (t : Root x) (b : Key x) (q : ℝ) :=
  ∑ B ∈ (blocks link (G₀ n t b)).filter (marked x t b), raised N₀ Y₀ q B

/-- The remaining two bounds are on connected arrow diagrams. An isolated
record contributes only to the first bound. All other components joined by
time overlaps have already been summed. -/
def BlockBounds (r n s : ℕ) :=
  ∀ t ∈ roots x w r, ∀ b ∈ keys x w s, usable hd Q ε h x w r s t b →
    meeting x w ((L₀).block.Dc+1) t.2.2 b →
    ∃ q : ℝ, 1 ≤ q ∧ timeSum hd Q ε h p x w η n t b q ∧
      pairSum hd Q ε h p x w η n t b q ≤
        ((d : ℝ)⁻¹ / decay d) ^ (r+s) / (2 * ((d : ℝ)+1))

theorem products_of_blocks (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    {r n s : ℕ} (hc : BlockBounds hd Q ε h p x w η r n s) :
    Products hd Q ε h p x w η r n s := by
  intro t ht b hb hu hm
  obtain ⟨q,hq,htime,hpair⟩ := hc t ht b hb hu hm
  have hjoined : ∀ S ∈ G₀ n t b, Remnant link (G₀ n t b) S ∧ S.card ≤ n ∧ Joined Y₀ S := by
    intro S hS
    refine ⟨⟨S,hS,Cluster.Closed.refl _⟩,(family_card hd Q ε h p x w η hx hw hS).2,?_⟩
    obtain ⟨γ,_,rfl⟩ := mem_image.mp hS
    exact joined_records hd Q ε h p x w γ
  have hh := (marked_sum N₀ Y₀ link (G₀ n t b) q link_symm
    (normalized_nn hd Q ε h p x w η) hq htime n _ _ hjoined
    (fun _ hS => marked_block hd Q ε h p x w η hS)).trans hpair
  rw [sum_normalized hd Q ε h p x w η hx] at hh
  refine (products_le_families hd Q ε h p x w η hx n t b).trans ?_
  exact ((div_le_iff₀ (pow_pos (unitPrice_pos hd ε h _) n)).mp hh).trans_eq
    (by unfold ceiling chargeRadius; rw [mul_comm (_ / _),← mul_div_assoc])

end Local

/-- Remaining fixed-dart product summation. The sample still specifies the
exact cube and phase coordinates. The estimate is uniform in these data. -/
def LocalProducts : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
  T2 hd ε h → T3 hd ε h →
  OK (plan hd Q ε h).K ε p x → (plan hd Q ε h).block.g < x.t → x.t < x.P.S.card →
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  ¬ x.P.GS.IsAcyclic →
  2 * ((plan hd Q ε h).block.g + 1) ≤ (P3acx.space x w (plan hd Q ε h).block.g).card →
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ r ∈ range (Fintype.card x.V), ∀ n ∈ degrees hd Q ε h p x w,
    ∀ s ∈ range (Fintype.card x.V), Products hd Q ε h p x w η r n s

theorem raw_of_products (hc : LocalProducts) : RawPairs := by
  intro d m hd Q ε h p x h2 h3 hx hg hn w hw hm hs η hη a r hr n hdeg s hlen
  by_cases hac : x.P.GS.IsAcyclic
  · intro i _ b _ hmeet
    exact (no_meeting hw hac hmeet).elim
  exact raw_of_single hd Q ε h p x w η a (single_of_products hd Q ε h p x w η a hx
    (hc hd Q ε h p x h2 h3 hx hg hn w hw hm hac hs η hη r hr n hdeg s hlen))

/-- A sufficient local count at fixed size. This estimate only uses
canonical records and their individual weights. -/
def LocalCounts : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
  T2 hd ε h → T3 hd ε h →
  OK (plan hd Q ε h).K ε p x → (plan hd Q ε h).block.g < x.t → x.t < x.P.S.card →
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  ¬ x.P.GS.IsAcyclic →
  2 * ((plan hd Q ε h).block.g + 1) ≤ (P3acx.space x w (plan hd Q ε h).block.g).card →
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ r ∈ range (Fintype.card x.V), ∀ n ∈ degrees hd Q ε h p x w,
    ∀ s ∈ range (Fintype.card x.V), Count hd Q ε h p x w η r n s

theorem localProducts_of_counts (hc : LocalCounts) : LocalProducts := by
  intro d m hd Q ε h p x h2 h3 hx hg hn w hw hm hac hs η hη r hr n hdeg s hlen
  exact products_of_count hd Q ε h p x w η hx hw
    (hc hd Q ε h p x h2 h3 hx hg hn w hw hm hac hs η hη r hr n hdeg s hlen)

def LocalBlocks : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
  T2 hd ε h → T3 hd ε h →
  OK (plan hd Q ε h).K ε p x → (plan hd Q ε h).block.g < x.t → x.t < x.P.S.card →
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  ¬ x.P.GS.IsAcyclic →
  2 * ((plan hd Q ε h).block.g + 1) ≤ (P3acx.space x w (plan hd Q ε h).block.g).card →
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ r ∈ range (Fintype.card x.V), ∀ n ∈ degrees hd Q ε h p x w,
    ∀ s ∈ range (Fintype.card x.V), BlockBounds hd Q ε h p x w η r n s

theorem localProducts_of_blocks (hc : LocalBlocks) : LocalProducts := by
  intro d m hd Q ε h p x h2 h3 hx hg hn w hw hm hac hs η hη r hr n hdeg s hlen
  exact products_of_blocks hd Q ε h p x w η hx hw
    (hc hd Q ε h p x h2 h3 hx hg hn w hw hm hac hs η hη r hr n hdeg s hlen)


/-! ### A geometric upper bound allowing arbitrary cancellations

For each fixed dart first sum the signed coefficients on each support.
Only then compare with the sum of the allowed two-arm charges. This
does not require a termwise upper bound for individual stopped links.
-/

section Envelope
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t)
    (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
    (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m)
local notation "L₀" => (plan hd Q ε h)
local notation "D₀" => (chargeRadius L₀)
local notation "δ₀" => (δK hd ε h)
local notation "I₀" => (range (Fintype.card x.V))
local notation "F₀" => (rate hd ε h D₀)
local notation "C₀" => (2 * ((d : ℝ)+1))

def possible (r s : ℕ) (t : Root x) (b : Key x) : Prop :=
  usable hd Q ε h x w r s t b ∧ meeting x w D₀ t.2.2 b

def fee (r s : ℕ) (t : Root x) (b : Key x) :=
  if possible hd Q ε h x w r s t b then
    F₀ r 2 s * (nominal d r * nominal d s) / C₀ else 0

local notation "J₀" => (fee hd Q ε h x w)

lemma fee_nn (r s : ℕ) (t : Root x) (b : Key x) : 0 ≤ J₀ r s t b :=
  ite_nonneg (div_nonneg (mul_nonneg (rate_nn hd ε h _ _ _ _)
    (mul_nonneg (nominal_nn _ _) (nominal_nn _ _))) (by positivity)) le_rfl

lemma fee_bundle (r s : ℕ) (i b : Key x) :
    ∑ t ∈ (roots x w r).filter (fun t => t.2.2 = i), J₀ r s t b ≤
      F₀ r 2 s * (if meeting x w D₀ i b then nominal d r * nominal d s else 0) := by
  let T := (roots x w r).filter (fun t => t.2.2 = i)
  let V := T.filter (fun t => possible hd Q ε h x w r s t b)
  have hcard : (V.card : ℝ) ≤ C₀ := by
    have hc : V.card ≤ 2 * (d+1) := by
      refine le_trans ?_ (incTags_card_le x (i.2.getLast?.getD x.P.root))
      refine card_le_card_of_injOn (fun t => t.1) ?_
        (root_inj x w (r := r) (i := i) (filter_subset _ _))
      intro t ht
      obtain ⟨ht,hp⟩ := mem_filter.mp ht
      rw [← (mem_filter.mp ht).2]
      exact hp.1.2.2.1
    exact_mod_cast hc
  by_cases hm : meeting x w D₀ i b
  · rw [if_pos hm]
    unfold fee
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    have hf := rate_nn hd ε h D₀ r 2 s
    have hp := nominal_nn d r
    have hq := nominal_nn d s
    exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  · rw [if_neg hm,mul_zero]
    refine (sum_eq_zero fun t ht => ?_).le
    unfold fee
    refine if_neg fun hh => hm ?_
    rw [← (mem_filter.mp ht).2]
    exact hh.2

def endFee (r s : ℕ) (t : Root x) := ∑ b ∈ keys x w s, J₀ r s t b
local notation "E₀" => (endFee hd Q ε h x w)

lemma endFee_nn (r s : ℕ) (t : Root x) : 0 ≤ E₀ r s t :=
  sum_nonneg fun b _ => fee_nn hd Q ε h x w r s t b

lemma endFee_point (hw : x.P.live w) {r : ℕ} (s : ℕ) {t : Root x} (ht : t ∈ roots x w r) :
    E₀ r s t ≤ F₀ r 2 s * nominal d r * inPrice d s := by
  have hF := rate_nn hd ε h D₀ r 2 s
  have hsub : ∀ b ∈ keys x w s, J₀ r s t b ≤
      if b ∈ inKeys x w s t.1 then F₀ r 2 s * nominal d r * nominal d s else 0 := by
    intro b _
    by_cases hpos : possible hd Q ε h x w r s t b
    · rw [if_pos hpos.1.2.2.2,mul_assoc]
      have ht' : t ∈ (roots x w r).filter (fun t' => t'.2.2 = t.2.2) :=
        mem_filter.mpr ⟨ht,rfl⟩
      refine (single_le_sum (f := fun t => J₀ r s t b)
        (fun _ _ => fee_nn hd Q ε h x w _ _ _ _) ht').trans ?_
      simpa only [if_pos hpos.2] using fee_bundle hd Q ε h x w r s t.2.2 b
    · rw [fee,if_neg hpos]
      exact ite_nonneg (mul_nonneg (mul_nonneg hF (nominal_nn _ _)) (nominal_nn _ _)) le_rfl
  refine (sum_le_sum hsub).trans ?_
  rw [← sum_filter,← mul_sum]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (in_column hd x w hw s t.1))
    (mul_nonneg hF (nominal_nn _ _))
  exact sum_le_sum_of_subset_of_nonneg (fun b hb => (mem_filter.mp hb).2)
    fun _ _ _ => nominal_nn _ _

lemma endFee_total (hw : x.P.live w) (r s : ℕ) :
    ∑ t ∈ roots x w r, E₀ r s t ≤ F₀ r 2 s * countPrice d D₀ r s * graphZ x w := by
  have hkeys : ∀ t ∈ roots x w r, t.2.2 ∈ keys x w r := fun _ ht => root_key ht
  rw [← sum_fiberwise_of_maps_to (g := fun t : Root x => t.2.2) hkeys, mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pair_count hd x w hw D₀ r s)
    (rate_nn hd ε h _ _ _ _))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  unfold endFee
  rw [sum_comm,mul_sum]
  exact sum_le_sum fun b _ => fee_bundle hd Q ε h x w r s i b

lemma endFee_sq (hw : x.P.live w) (r s : ℕ) :
    ∑ t ∈ roots x w r, E₀ r s t ^ 2 ≤
      allocation d 2 s ^ 2 * (budget hd ε h r * graphZ x w) := by
  rw [← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (rate_fits hd ε h D₀ r 2 s le_rfl)
    (graphZ_nn hd x w))
  rw [mul_assoc _ (F₀ r 2 s * countPrice _ _ _ _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (endFee_total hd Q ε h x w hw r s)
    (mul_nonneg (mul_nonneg (rate_nn hd ε h _ _ _ _) (nominal_nn _ _)) (inPrice_nn _ _)))
  rw [mul_sum]
  refine sum_le_sum fun t ht => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_right (endFee_point hd Q ε h x w hw s ht)
    (endFee_nn hd Q ε h x w _ _ _)

def allowanceAt (q : D8.Dart x) :=
  ∑ b ∈ atDart x w q, ∑ s ∈ I₀, E₀ b.1 s ⟨q,b.2⟩

/-- A radius bound at one dart, after summation over all supports and
all cost degrees. -/
def Pointwise : Prop :=
  ∀ q, load hd Q ε h p x w η a u z v θ q ≤ allowanceAt hd Q ε h x w q

/-- The two arms must actually be available at this dart. In particular a
cycle elsewhere in the induced graph does not suffice. -/
def Witnessed (q : D8.Dart x) : Prop :=
  ∃ i ∈ atDart x w q, ∃ s ∈ I₀, ∃ b ∈ keys x w s,
    possible hd Q ε h x w i.1 s ⟨q,i.2⟩ b

attribute [local irreducible] D0.tube D0.variation D0.envelope D0.tolerance plan in
private lemma possible_of_mass (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    {r : ℕ} {t : Root x} (ht : t ∈ roots x w r)
    (hpos : mass hd Q ε h p x w η a t ≠ 0) :
    ∃ s ∈ I₀, ∃ b ∈ keys x w s, possible hd Q ε h x w r s t b := by
  unfold mass at hpos
  obtain ⟨γ,hγ,hwt⟩ := exists_ne_zero_of_sum_ne_zero hpos
  obtain ⟨s,hs,b,hb,hin,hm⟩ := trace hd Q ε h p x w hx hw ht hγ
  refine ⟨s,hs,b,hb,?_⟩
  unfold possible chargeRadius
  exact ⟨usable_of_weight hd Q ε h p x w η a (γ := γ) ht hb hin hwt,hm⟩

attribute [local irreducible] D0.tube D0.variation D0.envelope D0.tolerance plan in
private lemma witnessed_of_mass (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    {q : D8.Dart x}
    (hq' : 0 < ∑ b ∈ atDart x w q, mass hd Q ε h p x w η a ⟨q,b.2⟩) :
    Witnessed hd Q ε h x w q := by
  obtain ⟨i,hi,hpos⟩ := exists_ne_zero_of_sum_ne_zero hq'.ne'
  let t : Root x := ⟨q,i.2⟩
  have ht : t ∈ roots x w i.1 := mem_sigma.mpr ⟨mem_univ _,(mem_sigma.mp hi).2⟩
  exact ⟨i,hi,possible_of_mass hd Q ε h p x w η a hx hw ht hpos⟩

attribute [local irreducible] D0.tube D0.variation D0.envelope D0.tolerance in
lemma witnessed_of_pos (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (hu : ∀ j, ‖u j‖ ≤ (L₀).K.ρu) (hz : ‖z‖ ≤ Real.exp (L₀).K.ν)
    {q : D8.Dart x} (hq : 0 < load hd Q ε h p x w η a u z v θ q) :
    Witnessed hd Q ε h x w q := by
  have hq' := hq.trans_le ((load_le_components hd Q ε h p x w η a u z v θ hx hw q).trans
    ((sum_le_sum fun γ _ => price_le_weight hd Q ε h p x w η a u z v θ hu hz γ).trans
      (cover hd Q ε h p x w η a hx hw q)))
  exact witnessed_of_mass hd Q ε h p x w η a hx hw (q := q) hq'

/-- Group inside each exact support by the full input monomial, using
the very same signed coefficients as for the time-site square. -/
def gradeLoad (q : D8.Dart x) :=
  ∑ C ∈ (univ : Finset (Connected.Piece (Site' x))).filter (fun C => Sum.inr q ∈ C.val),
    Real.exp (δ₀ * C.val.card) *
      TimeCX.joined hd Q ε h p x w η a (TimeCX.onSupport hd Q ε h p x w C)

lemma load_le_gradeLoad (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (hu : ∀ j, ‖u j‖ ≤ (L₀).K.ρu) (hz : ‖z‖ ≤ Real.exp (L₀).K.ν) (q : D8.Dart x) :
    load hd Q ε h p x w η a u z v θ q ≤ gradeLoad hd Q ε h p x w η a q := by
  unfold gradeLoad
  refine sum_le_sum fun C _ => mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  change ‖Connected.coeff (optionalS hd Q ε h p x w η a u z v θ) C.val‖ ≤ _
  rw [TimeCX.coeff_eq hd Q ε h p x w η a u z v θ hx hw C]
  exact TimeCX.joined_bound hd Q ε h p x w η a u hu z hz v θ _

lemma pointwise_of_grades (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (hu : ∀ j, ‖u j‖ ≤ (L₀).K.ρu) (hz : ‖z‖ ≤ Real.exp (L₀).K.ν)
    (hc : ∀ q, Witnessed hd Q ε h x w q →
      gradeLoad hd Q ε h p x w η a q ≤ allowanceAt hd Q ε h x w q) :
    Pointwise hd Q ε h p x w η a u z v θ := by
  intro q
  rcases le_or_gt (load hd Q ε h p x w η a u z v θ q) 0 with hq | hq
  · exact hq.trans (sum_nonneg fun _ _ => sum_nonneg fun _ _ => endFee_nn hd Q ε h x w _ _ _)
  exact (load_le_gradeLoad hd Q ε h p x w η a u z v θ hx hw hu hz q).trans
    (hc q (witnessed_of_pos hd Q ε h p x w η a u z v θ hx hw hu hz hq))

lemma allowance_bound (hw : x.P.live w) (r : ℕ) :
    ∑ t ∈ roots x w r, (∑ s ∈ I₀, E₀ r s t)^2 ≤ budget hd ε h r * graphZ x w := by
  have hB := mul_nonneg (budget_nn hd ε h r) (graphZ_nn hd x w)
  refine (combine _ _ (E₀ r) (allocation d 2) hB
    (fun _ _ => allocation_nn hd 2 _) (fun s _ => endFee_sq hd Q ε h x w hw r s)).trans ?_
  refine mul_le_of_le_one_left hB (pow_le_one₀ (sum_nonneg fun _ _ => allocation_nn hd _ _)
    ((allocation_sum d 2 _).trans ?_))
  norm_num

theorem scaled_pointwise (hw : x.P.live w) (hp : Pointwise hd Q ε h p x w η a u z v θ) :
    dartQS hd Q ε h p x w η a u z v θ δ₀ ≤ scale hd ε h ^ 2 * graphZ x w := by
  have hB := mul_nonneg (basePrice_pos hd).le
    (mul_nonneg (sq_nonneg (scale hd ε h)) (graphZ_nn hd x w))
  apply le_of_mul_le_mul_left _ (basePrice_pos hd)
  refine le_trans ?_ (sum_lengths hd (Fintype.card x.V) _ hB
    (fun r => ∑ t ∈ roots x w r, (∑ s ∈ I₀, E₀ r s t)^2) (fun r _ =>
      (allowance_bound hd Q ε h x w hw r).trans_eq (by unfold budget; ring)))
  unfold dartQS
  rw [mul_sum]
  simp only [roots,sum_sigma,mul_sum]
  rw [sum_comm (s := I₀)]
  refine sum_le_sum fun q _ => ?_
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (load_nn hd Q ε h p x w η a u z v θ q) (hp q) 2)
    (basePrice_pos hd).le).trans ?_
  have hh := hub hd x w hw q (fun b => ∑ s ∈ I₀, E₀ (b.2.2.length - 1) s ⟨q,b⟩)
  have he (r : ℕ) (b : Mark x) (hb : b ∈ marks x w q r) : b.2.2.length - 1 = r := by
    have hk := ((SCGeom.mem_armsTo _).mp (mem_sigma.mp (mem_sigma.mp hb).2).2).2.1
    rw [hk,Nat.add_sub_cancel]
  have hleft : allowanceAt hd Q ε h x w q =
      ∑ b ∈ atDart x w q, ∑ s ∈ I₀, E₀ (b.2.2.2.length - 1) s ⟨q,b.2⟩ :=
    sum_congr rfl fun b hb => by rw [he b.1 b.2 (mem_sigma.mp hb).2]
  rw [hleft]
  refine hh.trans_eq ?_
  simp only [mul_sum]
  exact sum_congr rfl fun r _ => sum_congr rfl fun b hb => by rw [he r b hb]

end Envelope

/-- The pointwise test is only needed when two pads fit and the
induced graph contains a cycle. -/
def SignedEnvelopes : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
  T2 hd ε h → T3 hd ε h →
  OK (plan hd Q ε h).K ε p x → (plan hd Q ε h).block.g < x.t → x.t < x.P.S.card →
  ∀ u : U3, u ≠ 0 → (∀ j, ‖u j‖ ≤ (plan hd Q ε h).K.ρu) →
  ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (plan hd Q ε h).K.ν →
  ∀ v ∈ InterpLog.tube (plan hd Q ε h).K.rv,
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  ¬ x.P.GS.IsAcyclic →
  2 * ((plan hd Q ε h).block.g + 1) ≤ (P3acx.space x w (plan hd Q ε h).block.g).card →
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ (a : D7.Cover (plan hd Q ε h) p x) (θ : Fin x.t → Fin m),
    Pointwise hd Q ε h p x w η a u z v θ

theorem of_signed (hc : SignedEnvelopes) : P3dartS := by
  intro d m hd Q ε h p x h2 h3 hx hg hn u hu' hu z hz' hz v hv w hw hm η hη a θ
  refine pay hd Q ε h p x w η a u z v θ h3 hw ?_
  have h0 := mul_nonneg (sq_nonneg (scale hd ε h)) (graphZ_nn hd x w)
  by_cases hac : x.P.GS.IsAcyclic
  · rw [dart_zero_forest hd Q ε h p x w η a hx hw hac u z v θ hu hz]
    exact h0
  by_cases hs : (P3acx.space x w (plan hd Q ε h).block.g).card <
      2 * ((plan hd Q ε h).block.g + 1)
  · rw [dart_zero_of_space hd Q ε h p x w η a u z v θ hx hw hs]
    exact h0
  exact scaled_pointwise hd Q ε h p x w η a u z v θ hw
    (hc hd Q ε h p x h2 h3 hx hg hn u hu' hu z hz' hz v hv w hw hm hac (le_of_not_gt hs) η hη a θ)

/-- The local hypothesis has no free analytic inputs or quadrature order.
Only darts at an eligible pair of arms have to be tested. -/
def LocalGrades : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
  T2 hd ε h → T3 hd ε h →
  OK (plan hd Q ε h).K ε p x → (plan hd Q ε h).block.g < x.t → x.t < x.P.S.card →
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  ¬ x.P.GS.IsAcyclic →
  2 * ((plan hd Q ε h).block.g + 1) ≤ (P3acx.space x w (plan hd Q ε h).block.g).card →
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ (a : D7.Cover (plan hd Q ε h) p x) (q : D8.Dart x), Witnessed hd Q ε h x w q →
    gradeLoad hd Q ε h p x w η a q ≤ allowanceAt hd Q ε h x w q

theorem signed_of_grades (hc : LocalGrades) : SignedEnvelopes := by
  intro d m hd Q ε h p x h2 h3 hx hg hn u _ hu z _ hz v _ w hw hm hac hs η hη a θ
  exact pointwise_of_grades hd Q ε h p x w η a u z v θ hx hw hu hz
    (hc hd Q ε h p x h2 h3 hx hg hn w hw hm hac hs η hη a)

/-- Only samples with an ordered derivative pair and darts with nonconstant
input factors can have positive load. -/
def ActiveGrades : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
  T2 hd ε h → T3 hd ε h →
  OK (plan hd Q ε h).K ε p x → (plan hd Q ε h).block.g < x.t → x.t < x.P.S.card →
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  ¬ x.P.GS.IsAcyclic →
  2 * ((plan hd Q ε h).block.g + 1) ≤ (P3acx.space x w (plan hd Q ε h).block.g).card →
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ (a : D7.Cover (plan hd Q ε h) p x) (q : D8.Dart x), Witnessed hd Q ε h x w q →
    HasPair (plan hd Q ε h) p x η → varies (plan hd Q ε h) p x η q →
    gradeLoad hd Q ε h p x w η a q ≤ allowanceAt hd Q ε h x w q

theorem signed_of_active (hc : ActiveGrades) : SignedEnvelopes := by
  intro d m hd Q ε h p x h2 h3 hx hg hn u _ hu z _ hz v _ w hw hm hac hs η hη a θ q
  rcases le_or_gt (load hd Q ε h p x w η a u z v θ q) 0 with hq|hq
  · exact hq.trans (sum_nonneg fun _ _ => sum_nonneg fun _ _ => endFee_nn hd Q ε h x w _ _ _)
  obtain ⟨hp,hv⟩ := pair_of_load hd Q ε h p x w η a u z v θ hx hw hq
  exact (load_le_gradeLoad hd Q ε h p x w η a u z v θ hx hw hu hz q).trans
    (hc hd Q ε h p x h2 h3 hx hg hn w hw hm hac hs η hη a q
      (witnessed_of_pos hd Q ε h p x w η a u z v θ hx hw hu hz hq) hp hv)

/-- At the reciprocal cube sample the entire dart square is twice a
single squared load. This holds *after* summing the signed coefficients. -/
theorem reciprocal_square {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ)
    (h : 0 < ε) (p : Par) (x : Instc d) (w : Word d x.t) (X Y : x.V) (hxy : X ≠ Y)
    (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
    (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m)
    {t s : ℝ} (hs : Reciprocal.Slopes t s) (hx : OK (plan hd Q ε h).K ε p x)
    (hw : x.P.live w) :
    let y := Reciprocal.sample x X Y t s (plan hd Q ε h) p η
    dartQS hd Q ε h p x w y a u z v θ (δK hd ε h) =
      2 * load hd Q ε h p x w y a u z v θ (X,Y) ^ 2 := by
  intro y
  let H := load hd Q ε h p x w y a u z v θ
  let Z := optionalS hd Q ε h p x w y a u z v θ
  let W (C : Connected.Piece (Site' x)) :=
    Real.exp (δK hd ε h * C.val.card) * ‖Connected.coeff Z C.val‖
  have he (r : D8.Dart x) : H r = ∑ C, if Sum.inr r ∈ C.val then W C else 0 := by
    rw [← sum_filter]
    rfl
  have ho (C : Connected.Piece (Site' x)) (hc : Connected.coeff Z C.val ≠ 0)
      {b : D8.Dart x} (hb : Sum.inr b ∈ C.val) :=
    Reciprocal.only_pair hd Q ε h p x w X Y η a u z v θ hs hx hw C hc hb
  have hswap : H (Y,X) = H (X,Y) := by
    rw [he,he]
    refine sum_congr rfl fun C _ => ?_
    by_cases hc : Connected.coeff Z C.val = 0
    · simp [W,hc]
    have hiff : Sum.inr (Y,X) ∈ C.val ↔ Sum.inr (X,Y) ∈ C.val :=
      ⟨fun h => (ho C hc h _).mpr (Or.inl rfl),fun h => (ho C hc h _).mpr (Or.inr rfl)⟩
    simp only [hiff]
  have hzero (r : D8.Dart x) (hr : r ∉ ({(X,Y),(Y,X)} : Finset (D8.Dart x))) : H r = 0 := by
    rw [he]
    refine sum_eq_zero fun C _ => ?_
    split
    · rename_i hmem
      have hc : Connected.coeff Z C.val = 0 := by
        by_contra hn
        exact hr (by simpa using (ho C hn hmem r).mp hmem)
      simp [W,hc]
    · rfl
  change (∑ r, H r ^ 2) = 2 * H (X,Y) ^ 2
  rw [← sum_subset (subset_univ ({(X,Y),(Y,X)} : Finset (D8.Dart x))) (fun r _ hr => by
    rw [hzero r hr]; norm_num),sum_insert (by simp [hxy]),sum_singleton,hswap,two_mul]


namespace Reciprocal
open SC.Proj Probe2Layout Probe2Layout.PTree

/-- A one-level tree has just one summand in K3. At vacant spins it
equals the critical forward probability, independently of the block
length and of the statuses below the queried site. -/
lemma root_heat (x : Instc d) (hd : 2 ≤ d) (K : PhiConst2)
    (hL : 1 ≤ K.Lblk) (hb : 2 ≤ K.bblk)
    (D : D8.SlotD x.V d) (hD : D8.T0D D = node fun _ => leaf)
    (pins : D8.Mask d) (pm : D8.Dart x → Bool) :
    D8.heat x K D none pins ∅ none [] pm = (betaC (d-1) : ℂ) := by
  let tr : PTree (d-1) := node fun _ => leaf
  let st := D8.marks x D (pins ∪ D8.terminals x K D none)
    (fun e => if e.2 = D8.zVD D [] then false else pm e)
  have hs (i : Fin (d-1+1)) : st [i] = false := by
    simp [st,D8.marks,D8.occEdgeD]
  have ht : actT K.bblk tr (fun _ => false) st = tr := by
    rw [actT,CompT11.shortAt_false_t11]
    simp [tr,promAt,hs]
  have hn : nodes tr = {[]} := by ext; simp [tr,nodes]
  have hv : tv tr (fun _ => false) [] = betaC (d-1) := by
    simp [tr,tv,Bridge.occ,Bridge.val,SCAng.fwdV,betaC,sp,bv]
  have hk := SC.Proj.k3 (n := d-1) (by omega) hL hb tr (fun _ => false)
    (by simp [StopOK]) st false (fun _ => false) (by simp [TFeas])
  rw [ht,hv,hn,sum_singleton] at hk
  have hs0 : D8.sigTD D ∅ = fun _ => false := by
    funext r
    unfold D8.sigTD pullS
    split <;> simp
  have hp : promAt tr st = tr := by
    simpa only [actT,CompT11.shortAt_false_t11] using ht
  unfold D8.heat
  simp only [hs0,notMem_empty,decide_false,SCShort.z4KOrig]
  change (k3C K.Lblk (promAt (D8.T0D D) st) _ _ _ _ _ : ℂ) * _ = _
  rw [show D8.T0D D = tr from hD,hp,← Complex.ofReal_mul]
  congr 1
  have hy : yUX false (fun _ : Pos (d-1) => false) = pN (d-1) := by
    simp [yUX,yInc,pN,sp,bv]
  rw [hy,show bv false = 0 by rfl,sub_zero,mul_one] at hk
  linarith only [hk]

lemma binary_heat (x : Instc 2) (K : PhiConst2) (hL : 1 ≤ K.Lblk) (hb : 2 ≤ K.bblk)
    (D : D8.SlotD x.V 2) (hD : D8.T0D D = node fun _ => leaf)
    (pins : D8.Mask 2) (pm : D8.Dart x → Bool) :
    D8.heat x K D none pins ∅ none [] pm = 4 / 5 := by
  rw [root_heat x le_rfl K hL hb D hD]
  norm_num [betaC,lamc]


section Binary
variable {m : ℕ} (Q : Quadrature 2 m) (ε : ℝ) (h : 0 < ε) (p : Par)
    (x : Instc 2) (w : Word 2 x.t) (η : D6.Sample (plan le_rfl Q ε h) p x)
local notation "L₂" => (plan (le_refl 2) Q ε h)
local notation "K₂" => (D6.Grid L₂ p x)
local notation "D₂" => (fun i => D8.slot x w i 1)

lemma at_one (i : D6.Index 2 x.t)
    (hr : [] ∈ (D6.cut x w i (D6.physical x w i)).S) :
    D8.T0D (D₂ i) = node fun _ => leaf := by
  let c := D6.cut x w i (D6.physical x w i)
  have hS : (SCLevels.truncCut c 1).S = {[]} := by
    ext l
    simp only [SCLevels.truncCut,mem_filter,mem_singleton,Nat.lt_one_iff,List.length_eq_zero_iff]
    exact ⟨And.right,fun hl => ⟨by rw [hl]; exact hr,hl⟩⟩
  change CompT11.layT (n := 1) (SCLevels.truncCut c 1) = _
  rw [CompT11.layT,hS,sup_singleton,List.length_nil,CompT11.treeOf,if_pos (by rw [hS]; simp)]
  congr 1
  funext i
  split <;> rfl

/-- Geometric and record tests on a static, unshifted port.
The one-level cap and root membership determine its layout. -/
structure Port (e : P7.Entry 2) (i : D6.Index 2 x.t) (Z : x.V)
    (q b : D8.Dart x) : Prop where
  index : D6.index x e.1 e.2 = some i
  mat : e.2.1.ch = .mat
  io : e.2.1.matIO = some (D4.dart q,D4.dart b)
  static : e.2.1.term = .static
  alt : e.2.1.alt = none
  radius : (D6.actual x w L₂ (D6.observed x L₂ p η).status).F.R i = 1
  cap : D6.cap x w L₂ (D6.actual x w L₂ (D6.observed x L₂ p η).status) i = 1
  root : [] ∈ (D6.cut x w i (D6.physical x w i)).S
  arm : D8.arm x (D₂ i) [] = some (D4.mainLeg e.2.1)
  center : D8.zVD (D₂ i) [] = Z

lemma capH_one {C : ℕ} (hC : 1 ≤ C) (a : ℕ∞) : 1 ≤ Probe3LEVELS.capH C a :=
  one_le_mul_of_one_le_of_one_le (by exact_mod_cast hC) le_self_add

lemma one_row {e : P7.Entry 2} {i : D6.Index 2 x.t} {Z : x.V} {q b : D8.Dart x}
    (H : Port Q ε h p x w η e i Z q b) (hv : (D6.observed x L₂ p η).spin = ∅)
    (X Y : x.V) {t s : ℝ} (hs : Slopes t s) (hb : b ∈ SC.Cover.incTags x.P.GS Z) :
    let y := sample x X Y t s L₂ p η
    let T := children x (D₂ i) (D8.terminals x K₂ (D₂ i) none) []
    ‖unitFixedRow L₂ p x w (le_refl 2) y e‖ =
      2 * ‖entry x K₂ Z T (4/5) q b (point X Y t s)‖ := by
  intro y T
  have hview : D6.observed x L₂ p y = D6.observed x L₂ p η := rfl
  have hm : ‖D8.multiplier x w e.2‖ = 1 := by
    unfold D8.multiplier
    split
    · rw [show (1:ℂ) - ((2:ℕ) : ℂ) = -1 by norm_num,norm_neg,norm_one]
    · exact norm_one
  have he : unitFixedRow L₂ p x w (le_refl 2) y e =
      D8.multiplier x w e.2 * unitAtDepth L₂ p x w y e.1 e.2.1 i 1 none := by
    have hC : 1 ≤ (L₂).Cm := by change 1 ≤ ConcreteCA1.L.CmT; decide
    have hc : (min ((1 : ℕ) : ℕ∞)
        (Geo3.capHi x.P.GS (D6.vertex x w) (L₂).Cm e.2.1.pos)).toNat = 1 := by
      rw [Geo3.capHi,Nat.cast_one,min_eq_left (capH_one hC _)]
      simp
    have hN : 1 < D4.lowRange L₂ e.2.1 := by
      unfold D4.lowRange SCStops.Ng D4.firstLevel
      dsimp only
      omega
    simp only [unitFixedRow,H.index,H.static,reduceCtorEq,↓reduceIte,unitBefore,H.mat,hview,
      H.radius,H.cap,SC.KID.RowSplitKind.termVal,hc,hN,ite_self]
  have ht := at_one x w i H.root
  have hn : nodes (D8.T0D (D₂ i)) = {[]} := by rw [ht]; ext; simp [nodes]
  have hL : 1 ≤ (K₂).Lblk := le_trans (by decide : 1 ≤ 8) (le_max_left 8 _)
  have hB : 2 ≤ (K₂).bblk := (ConcreteCA1.L.blocks_pos 2 (D0.small (le_refl 2) ε)).2
  have hb' : b ∈ SC.Cover.incTags x.P.GS (D8.zVD (D₂ i) []) := by rw [H.center]; exact hb
  rw [he,norm_mul,hm,one_mul]
  simp only [unitAtDepth,H.mat,D8.layout,hn,sum_singleton,H.arm,↓reduceIte,D8.endpoint,
    H.alt,hview,hv]
  rw [local_output x X Y t s L₂ p η hs _ _ _ _ _ _ H.mat H.io hb',
    binary_heat x K₂ hL hB _ ht,H.center]


lemma radius_one {v : ℝ} (hv : 1/2 ≤ v) (hv' : v < 1) :
    SCTransport.rIdx 2 v = 1 := by
  have hp : 0 < v := by linarith
  have ht : 1 < (2:ℝ) := by norm_num
  unfold SCTransport.rIdx
  rw [Nat.cast_ofNat]
  apply le_antisymm
  · apply Nat.ceil_le.mpr
    rw [Nat.cast_one]
    exact (Real.logb_le_logb_of_le ht (by positivity : 0 < 1 / v)
      ((div_le_iff₀ hp).mpr (by linarith : 1 ≤ 2 * v))).trans_eq (Real.logb_self_eq_one ht)
  · exact Nat.ceil_pos.mpr (Real.logb_pos ht ((one_lt_div hp).mpr hv'))

lemma capped_one (i : D6.Index 2 x.t)
    (hw : SCTransport.rIdx 2 (D6.weight x w i (D6.physical x w i)) = 1) :
    D6.cap x w L₂ (D6.actual x w L₂ (D6.observed x L₂ p η).status) i = 1 := by
  let F := (D6.actual x w L₂ (D6.observed x L₂ p η).status).F
  have hR : F.R i = 1 := hw
  have hC : 1 ≤ (L₂).Cm := by change 1 ≤ ConcreteCA1.L.CmT; decide
  have hP : 1 ≤ (L₂).Cp := le_trans (by decide : 1 ≤ 97) (D0.cap_ge (le_refl 2) ε)
  unfold D6.cap Geo3.rhoN4 Probe3LEVELS.rhoCap Geo3.capHi Geo3.capFi
  rw [hR,Nat.cast_one,min_eq_left (le_min (capH_one hC _) (capH_one hP _))]
  simp

/-- A depth-one matrix slot cannot pay a nonstatic U2 correction.
Z4 is a separate reader and is deliberately excluded here. -/
lemma one_no_correction {i : D6.Index 2 x.t} {e : P7.Entry 2}
    (hi : D6.index x e.1 e.2 = some i) (hm : e.2.1.ch = .mat)
    (hs : e.2.1.term ≠ .static) (hz : e.2.1.term ≠ .z4)
    (hw : SCTransport.rIdx 2 (D6.weight x w i (D6.physical x w i)) = 1) :
    unitFixedRow L₂ p x w (le_refl 2) η e = 0 := by
  have hR : (D6.actual x w L₂ (D6.observed x L₂ p η).status).F.R i = 1 := hw
  have hC : 1 ≤ (L₂).Cm := by change 1 ≤ ConcreteCA1.L.CmT; decide
  have hc : (min ((1 : ℕ) : ℕ∞)
      (Geo3.capHi x.P.GS (D6.vertex x w) (L₂).Cm e.2.1.pos)).toNat = 1 := by
    rw [Geo3.capHi,Nat.cast_one,min_eq_left (capH_one hC _)]
    simp
  have hN : 1 < D4.lowRange L₂ e.2.1 := by
    unfold D4.lowRange SCStops.Ng D4.firstLevel
    dsimp only
    omega
  have hcap := capped_one Q ε h p x w η i hw
  simp only [unitFixedRow,hi,if_neg hz,unitBefore,hm,hcap,hR,hc,if_neg hs]
  cases ht : e.2.1.term <;> first
    | exact (hs ht).elim
    | exact (hz ht).elim
    | simp [SC.KID.RowSplitKind.termVal,hN]

/-- A slot with original and marked weights in the half-open
interval [1/2,1) uses precisely the single interior vertex. Every
neighbor other than the issuing pivot gives a pin in the local field. -/
theorem port_of_side (e : P7.Entry 2) (i : D6.Index 2 x.t) (Z : x.V)
    (q b : D8.Dart x) (j : ℕ) (s : Fin 2)
    (hi : D6.index x e.1 e.2 = some i)
    (hc : e.2.1.ch = .mat) (hio : e.2.1.matIO = some (D4.dart q,D4.dart b))
    (hst : e.2.1.term = .static) (hal : e.2.1.alt = none)
    (hleg : D4.mainLeg e.2.1 = [vEnc (D6.vertex x w j),vEnc Z])
    (hphys : D6.physical x w i = some (j,s)) (hr : D4.slotRoot x w j s = some Z)
    (ha : x.P.GS.Adj (D6.vertex x w j) Z)
    (hlo : 1/2 ≤ D6.originalWeight x Z) (hhi : D6.weight x w i (some (j,s)) < 1) :
    Port Q ε h p x w η e i Z q b ∧
      ∀ Y : x.V, x.P.GS.Adj Z Y → Y ≠ D6.vertex x w j →
        Y ∈ children x (D₂ i) (D8.terminals x K₂ (D₂ i) none) [] := by
  have hlo' : 1/2 ≤ D6.weight x w i (some (j,s)) := by
    cases i with
    | inr v => simpa only [D6.weight,hr] using hlo
    | inl a =>
      simp only [D6.weight,hr]
      exact le_min (by norm_num) (hlo.trans (le_add_of_nonneg_right
        (D6.markSum_nonneg x w (.inl a) (j,s))))
  have hw : SCTransport.rIdx 2 (D6.weight x w i (D6.physical x w i)) = 1 := by
    rw [hphys]
    exact radius_one hlo' hhi
  have hcut := (P7.altAgy.d6_cut_isCut_isBal x w (le_refl 2) i hr ha hhi.ne).1
  have hroot : [] ∈ (D6.cut x w i (D6.physical x w i)).S := by
    rw [hphys]
    exact hcut.root_mem
  let D := D₂ i
  obtain ⟨hu,hc0,_,_,hreal⟩ :=
    P7.altAgy.slot_geom x w (le_refl 2) i hphys hr ha hhi.ne (le_refl 1)
  have hlab : CompT11.layLab D.c [] = some Z := by
    simp [CompT11.layLab,CompT11.wordOf,show D.c.lab [] = Z from hc0.root_lab]
  have hnode : D8.T0D D = node fun _ => leaf := at_one x w _ hroot
  constructor
  · refine ⟨hi,hc,hio,hst,hal,hw,capped_one Q ε h p x w η _ hw,hroot,?_,?_⟩
    · change D8.arm x D [] = _
      rw [hleg,← show D.u = _ from hu]
      simp [D8.arm,SCShort.armOf,hlab,List.range_succ]
    · change D8.zVD D [] = Z
      simp [D8.zVD,hlab]
  · intro Y hadj hne
    have hn : [] ∈ nodes (D8.T0D D) := by rw [hnode]; simp [nodes]
    obtain hprev|hpar|⟨l,hl⟩ := hreal.2.2.2 [] hn Z Y hlab hadj
    · exact (hne (hprev.trans hu)).elim
    · exact (hpar.1 rfl).elim
    have hy : CompT11.layLab D.c [l] = some Y := hl
    change Y ∈ children x D (D8.terminals x K₂ D none) []
    apply mem_image.mpr
    refine ⟨[l],mem_filter.mpr ⟨?_,by simp⟩,by simp [D8.zVD,hy]⟩
    simp [D8.terminals,D8.layout,hnode,SC.Proj.leaves,hy]


/-- Size-independent payment from the two actual matrix entries.
All spins outside these slots, the phases and the status table can
be chosen first. The bound holds when the observed spin set is empty. -/
def pairGain (t s : ℝ) : ℝ :=
  (2 * (4/5 * gainX 2 t s)) * (2 * (4/5 * gainY 2 t s))

theorem pairGain_pos {t s : ℝ} (hs : Slopes t s) : 0 < pairGain t s := by
  obtain ⟨hx,hy⟩ := gains_pos t s 2 hs
  unfold pairGain
  positivity

theorem fixed_pair {X Y : x.V} {t s : ℝ} (hs : Slopes t s)
    (ha : x.P.GS.Adj X Y) (ho : D4.dart (X,Y) < D4.dart (Y,X))
    (hv : (D6.observed x L₂ p η).spin = ∅)
    {e f : P7.Entry 2} {i j : D6.Index 2 x.t}
    (A : Port Q ε h p x w η e i X (X,Y) (Y,X))
    (B : Port Q ε h p x w η f j Y (Y,X) (X,Y))
    (hp : Y ∈ children x (D₂ i) (D8.terminals x K₂ (D₂ i) none) []) :
    let y := sample x X Y t s L₂ p η
    pairGain t s ≤ ‖unitFixedRow L₂ p x w (le_refl 2) y e‖ *
      ‖unitFixedRow L₂ p x w (le_refl 2) y f‖ := by
  intro y
  obtain ⟨_,he,hq,_⟩ := mem_pair x X Y ha
  have hc : ‖(4/5 : ℂ)‖ = (4/5 : ℝ) := by norm_num
  have hg := gains_pos t s 2 hs
  unfold pairGain
  refine mul_le_mul ?_ ?_ (by have := hg.2; positivity) (norm_nonneg _)
  · rw [one_row Q ε h p x w η A hv X Y hs he,← hc]
    exact mul_le_mul_of_nonneg_left (upper_bound x X Y t s (K := K₂) rfl ha ho hs _ hp _) (by norm_num)
  · rw [one_row Q ε h p x w η B hv X Y hs hq,← hc]
    exact mul_le_mul_of_nonneg_left (lower_bound x X Y t s (K := K₂) rfl ha ho hs _ _) (by norm_num)

/-- The actual directional menu contains this reciprocal row, with
no prediction, no shortening and no endpoint correction. -/
def nearRow (j : ℕ) (s : Fin 2) (Z : x.V) (q b : D8.Dart x) : RowD :=
  { D4.vacant j s .mat with
    site := some (vEnc Z), phase := some (D4.dart q),
    legs := [[vEnc (D6.vertex x w j), vEnc Z]], matIO := some (D4.dart q, D4.dart b)}

lemma near_output {j : ℕ} {s : Fin 2} {Z : x.V} {q b : D8.Dart x}
    (hr : D4.slotRoot x w j s = some Z)
    (hq : q ∈ SC.Cover.incTags x.P.GS Z) (hb : b ∈ SC.Cover.incTags x.P.GS Z)
    (hne : q ≠ b) :
    nearRow x w j s Z q b ∈ D4.outputs x w j s := by
  let leg := [D6.vertex x w j,Z]
  have hm : leg ∈ D4.arms x w j s false := by
    rw [D4.arms,hr]
    change leg ∈ D4.routes x false (Fintype.card x.V) [D6.vertex x w j] Z
    cases Fintype.card x.V <;> exact List.mem_cons_self
  have hinput : (b,[]) ∈ D4.inputs x w j s Z :=
    List.mem_append_left _ (List.mem_map.mpr ⟨b,mem_toList.mpr hb,rfl⟩)
  unfold D4.outputs
  refine List.mem_flatMap.mpr ⟨leg,hm, List.mem_cons_of_mem _ ?_⟩
  dsimp only [leg,List.getLast?,Option.getD]
  refine List.mem_flatMap.mpr ⟨q,mem_toList.mpr hq,List.mem_cons_of_mem _ ?_⟩
  refine List.mem_filterMap.mpr ⟨(b,[]),hinput,?_⟩
  simp only [if_neg hne]
  rfl

def incidence (j : ℕ) (s : Fin 2) (Z : x.V) (q b : D8.Dart x) :=
  D4.annotate (d := 2) j none (er (nearRow x w j s Z q b))

theorem incidence_mem {j : ℕ} {s : Fin 2} {Z : x.V} {q b : D8.Dart x}
    (hr : D4.slotRoot x w j s = some Z)
    (hq : q ∈ SC.Cover.incTags x.P.GS Z) (hb : b ∈ SC.Cover.incTags x.P.GS Z)
    (hne : q ≠ b) :
    incidence x w j s Z q b ∈ D4.atSlot L₂ x w j j none s := by
  have h := near_output x w hr hq hb hne
  unfold D4.atSlot
  refine List.mem_map.mpr ⟨er (nearRow x w j s Z q b),
    List.mem_flatMap.mpr ⟨_,List.mem_flatMap.mpr ⟨_,List.mem_cons_of_mem _ h,
      List.mem_cons_self⟩,List.mem_cons_self⟩,rfl⟩

def wired (a b : D4.Inc 2) : D4.Inc 2 :=
  ({a.1 with tgt := some b.2.wd}, {a.2 with out := .mat, rcv := some b.2.rid})

lemma wire_mem {j k : ℕ} (hjk : j ≠ k) (r l : Fin 2) (X Y : x.V)
    (q b : D8.Dart x) (ds : List (D4.Declaration x.V)) (rs : List (D4.Inc 2))
    (hm : incidence x w k l Y b q ∈ rs) :
    let A := incidence x w j r X q b
    let B := incidence x w k l Y b q
    wired A B ∈ D4.arrows x w ds rs A := by
  intro A B
  rw [D4.arrows,if_pos (show A.1.ch = .mat from rfl)]
  exact List.mem_filterMap.mpr ⟨B,hm,matchInput_some.mpr
    ⟨D4.dart q,D4.dart b,D4.dart b,D4.dart q,rfl,rfl,hjk,rfl,rfl⟩⟩

/-- Both tours return with distinct output darts. -/
lemma two_cycle {A B : D4.Inc 2} {q b : ℕ} (h : A.2.rid ≠ B.2.rid)
    (ha : A.1.matIO = some (q,b)) (hb : B.1.matIO = some (b,q))
    (ho : q < b) :
    let a := wired A B
    let c := wired B A
    D4.cyclesOK [a,c] := by
  intro a c
  have ht : D4.tour [a,c] a.2.rid [a,c].length a.2.rid = some [a,c] := by
    simp [D4.tour,a,c,wired,h,Ne.symm h]
  have hu : D4.tour [a,c] c.2.rid [a,c].length c.2.rid = some [c,a] := by
    simp [D4.tour,a,c,wired,h]
  refine ⟨by simp [a,c,wired,h],by simp [a,c,wired,Ne.symm h],?_⟩
  · intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl
    · exact ⟨_,ht,le_rfl,by simp [a,c,wired,ha,hb,ho.ne]⟩
    · exact ⟨_,hu,le_rfl,by simp [a,c,wired,ha,hb,ho.ne']⟩

/-- The contact test depends on the two legs only. Rows in the
preceding stopped stretch have no target and therefore do not enter it. -/
lemma linked_test {L : Plan 2} {I J : IRec2 2} {A B : D4.Inc 2}
    (hA : ∀ e ∈ D4.rows I, e = wired A B ∨ e.1.tgt = none)
    (hB : wired B A ∈ D4.rows J)
    (hc : A.1.ch = .mat)
    (hu : D4.unshifted L.block x w A.1.pos B.1.pos (D4.testLeg A.1) (D4.mainLeg B.1)) :
    D4.filterPair L x w I J := by
  intro e he ht
  rcases hA e he with rfl|hg
  · rw [if_pos (show (wired A B).1.ch = .mat from hc)]
    exact ⟨_,hB,rfl,hu⟩
  · rw [hg] at ht
    contradiction

theorem both_filters {L : Plan 2} {j k : ℕ} {r l : Fin 2} {X Y : x.V}
    (_hr : D4.slotRoot x w j r = some X) (hl : D4.slotRoot x w k l = some Y)
    (hg : j + L.block.Dc + 3 ≤ k) (q b : D8.Dart x) (I J : IRec2 2) :
    let A := incidence x w j r X q b
    let B := incidence x w k l Y b q
    wired A B ∈ D4.rows I → wired B A ∈ D4.rows J →
    (∀ e ∈ D4.rows I, e = wired A B ∨ e.1.tgt = none) →
    (∀ e ∈ D4.rows J, e = wired B A ∨ e.1.tgt = none) →
    D4.filterPair L x w I J ∧ D4.filterPair L x w J I := by
  intro A B hA hB hi hj
  have hn : vEnc Y ≠ vEnc (D6.vertex x w (k-1)) :=
    fun h => D1.slotRoot_ne_pred x w hl (by omega) (Geo.vEnc_inj x h)
  have he : D4.earlier L.block x w j k [vEnc (D6.vertex x w j),vEnc X]
      [vEnc (D6.vertex x w k),vEnc Y] := by
    refine ⟨Or.inr (fun h => hn (Option.some.inj h)),?_⟩
    simp only [D4.natural,List.map_cons,List.map_nil,vDec_vEnc,SC.Phi.Filter.natRun]
    split <;> omega
  exact ⟨linked_test x w hi hB rfl (Or.inl ⟨by change j < k; omega,he⟩),
    linked_test x w hj hA rfl (Or.inr ⟨by change j < k; omega,he⟩)⟩

/-- In a directional CD row the D6 index is a directional slot,
so N2 charges no window marks. The cycle bounds suffice. -/
theorem triangle_port (hc : ∀ U, cycleSum x.P.GS 2 U ≤ 127/1000)
    (hn : 100 ≤ Fintype.card x.V) {X Y Z : x.V} (hx : x.P.GS.degree X = 3)
    (hxy : x.P.GS.Adj X Y) (hyz : x.P.GS.Adj Y Z) (hxz : x.P.GS.Adj X Z)
    {j : Fin (x.t+1)} {s : Fin 2} (hr : D4.slotRoot x w j s = some X)
    (ha : x.P.GS.Adj (D6.vertex x w j) X) (q b : D8.Dart x) (I : IRec2 2) (y : D4.Inc 2) :
    Port Q ε h p x w η (I,wired (incidence x w j s X q b) y) (.inr (j,s)) X q b ∧
      ∀ U : x.V, x.P.GS.Adj X U → U ≠ D6.vertex x w j →
        U ∈ children x (D₂ (.inr (j,s))) (D8.terminals x K₂ (D₂ (.inr (j,s))) none) [] := by
  refine port_of_side Q ε h p x w η _ _ X q b j s ?_ rfl rfl rfl rfl rfl rfl hr ha
    (triangle_lower x hxy hyz hxz) ?_
  · simp [D6.index,wired,incidence,D4.annotate,er,nearRow,D4.vacant,D6.atFin,
      Nat.le_of_lt_succ j.isLt,show s.val ≤ 1 from Nat.le_of_lt_succ s.isLt]
  · simp only [D6.weight,hr]
    exact (triangle_upper x hc hn X hx).trans_lt (by norm_num)

/-- An explicit pair of rows from the two CD menus. Both survive
with a uniform lower bound, whatever the other statuses are. -/
theorem triangle_pair (hc : ∀ U, cycleSum x.P.GS 2 U ≤ 127/1000)
    (hn : 100 ≤ Fintype.card x.V) {X Y Z : x.V} (hx : x.P.GS.degree X = 3)
    (hy : x.P.GS.degree Y = 3)
    (hxy : x.P.GS.Adj X Y) (hyz : x.P.GS.Adj Y Z) (hxz : x.P.GS.Adj X Z)
    {j k : Fin (x.t+1)} {r l : Fin 2} (hjk : j ≠ k)
    (hr : D4.slotRoot x w j r = some X) (hl : D4.slotRoot x w k l = some Y)
    (ha : x.P.GS.Adj (D6.vertex x w j) X) (hb : x.P.GS.Adj (D6.vertex x w k) Y)
    (hne : Y ≠ D6.vertex x w j) (ho : D4.dart (X,Y) < D4.dart (Y,X))
    (hv : (D6.observed x L₂ p η).spin = ∅)
    {t s : ℝ} (hs : Slopes t s) (I J : IRec2 2) :
    let A := incidence x w j r X (X,Y) (Y,X)
    let B := incidence x w k l Y (Y,X) (X,Y)
    let y := sample x X Y t s L₂ p η
    A ∈ D4.atSlot L₂ x w j j none r ∧ B ∈ D4.atSlot L₂ x w k k none l ∧
    D4.cyclesOK [wired A B,wired B A] ∧
      pairGain t s ≤ ‖unitFixedRow L₂ p x w (le_refl 2) y (I,wired A B)‖ *
        ‖unitFixedRow L₂ p x w (le_refl 2) y (J,wired B A)‖ := by
  intro A B y
  obtain ⟨ha₁,ha₂,hb₁,hb₂⟩ := mem_pair x X Y hxy
  have hnq : (X,Y) ≠ (Y,X) := fun hq => hxy.ne (congrArg Prod.fst hq)
  refine ⟨incidence_mem Q ε h x w hr ha₁ ha₂ hnq,
    incidence_mem Q ε h x w hl hb₂ hb₁ hnq.symm,?_⟩
  have hne' : A.2.rid ≠ B.2.rid := by
    change j.val * 7 + 0 ≠ k.val * 7 + 0
    have := Fin.val_ne_of_ne hjk
    omega
  refine ⟨two_cycle hne' rfl rfl ho,?_⟩
  obtain ⟨hp,hpin⟩ := triangle_port Q ε h p x w η hc hn hx hxy hyz hxz hr ha (X,Y) (Y,X) I B
  obtain ⟨hp',_⟩ := triangle_port Q ε h p x w η hc hn hy hxy.symm hxz hyz hl hb (Y,X) (X,Y) J A
  exact fixed_pair Q ε h p x w η hs hxy ho hv hp hp' (hpin Y hxy hne)

end Binary

end Reciprocal

end DartCX

theorem p3dartS_of_active_cx (hc : DartCX.ActiveGrades) : P3dartS :=
  DartCX.of_signed (DartCX.signed_of_active hc)

/-- Conditional assembly for the frozen target. -/
theorem p3dartS_proof_cx (hc : DartCX.LocalProducts) : P3dartS :=
  p3dartS_of_raw_cx (DartCX.raw_of_products hc)

theorem p3dartS_of_counts_cx (hc : DartCX.LocalCounts) : P3dartS :=
  p3dartS_proof_cx (DartCX.localProducts_of_counts hc)

theorem p3dartS_of_blocks_cx (hc : DartCX.LocalBlocks) : P3dartS :=
  p3dartS_proof_cx (DartCX.localProducts_of_blocks hc)

theorem p3dartS_of_grades_cx (hc : DartCX.LocalGrades) : P3dartS :=
  DartCX.of_signed (DartCX.signed_of_grades hc)

theorem p3aDS_of_products_cx (ht : P3aDSt) (hc : DartCX.LocalProducts) : P16K2S.P3aDS :=
  p3aDS_of_parts ht (p3dartS_proof_cx hc)

end CritFPTAS.CA1V2J.P16.P16K2Skeptic
end
