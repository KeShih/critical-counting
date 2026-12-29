import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P22K_A2_1_cx_Frames
import CritFPTAS.SCHrelFinal
import CritFPTAS.CA1V2_P16K2_Skeptic
import CritFPTAS.CA1V2_P16K_P2_cx_Sites
import CritFPTAS.CA1V2_P16K_P3a_cx
import CritFPTAS.CA1V2_P16_alt_agy_OptShort

/-!
# Dart loads on the extended site space

The reduction proceeds from hub_load through pair_count and rate_fits to
p3dartS_of_raw_cx. The fixed-pair estimate is a hypothesis throughout.

Sources: P16K2-skeptic.md §3.2, geometry.md (G1), (G3)–(G6), combination.md §2.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K2Skeptic
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words Predict P16 P16K P16K2 P16K2S
open Classical

set_option maxHeartbeats 750000
set_option maxRecDepth 4096
set_option autoImplicit false

namespace DartCX
open altAgy altAgy.W2
variable {d m : ℕ}

section Components

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t)
    (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
    (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m)
local notation "L₀" => (plan hd Q ε h)
local notation "Γ" => (OptComp hd Q ε h p x w)
local notation "δ₀" => (δK hd ε h)
local notation "Z₀" => (optionalS hd Q ε h p x w η a u z v θ)
local notation "Q₀" => (optQ hd Q ε h p x w)
local notation "W₀" => (optW hd Q ε h p x w η a u z v θ)

def load (q : D8.Dart x) : ℝ :=
  (Connected.system (Site' x)).load δ₀ (fun C => ‖Connected.coeff Z₀ C.val‖) univ (Sum.inr q)

lemma load_nn (q : D8.Dart x) : 0 ≤ load hd Q ε h p x w η a u z v θ q :=
  sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)

/-- The site gas of W2 has no additional dart exclusion price. -/
theorem load_le_components (hx : OK (L₀).K ε p x) (hw : x.P.live w) (q : D8.Dart x) :
    load hd Q ε h p x w η a u z v θ q ≤
      ∑ γ ∈ univ.filter (fun γ => q ∈ Q₀ γ), optSitePrice hd Q ε h p x w η a u z v θ γ := by
  have hload := DartHardCore.mkDartGas_load_le (optCompFinset hd Q ε h p x w) (fun γ => footprint' L₀ x γ.1.1.2)
    (fun γ _ => optF_nonempty_site' x hd Q ε h p w γ) (fun _ => (∅ : Finset PEmpty)) W₀
    (δ := δ₀) (α := 0) le_rfl (fun e => PEmpty.elim e) (Sum.inr q)
  simp only [card_empty, pow_zero, mul_one] at hload
  rw [load, P2cx.Sites.optional_eq hd Q ε h p x w η a u z v θ hx hw]
  refine hload.trans_eq (sum_congr ?_ fun _ _ => rfl)
  ext γ
  rw [mem_filter, mem_filter]
  simp [mem_optCompFinset, footprint'_eq_union, optQ]

theorem dart_le_components (hx : OK (L₀).K ε p x) (hw : x.P.live w) :
    dartQS hd Q ε h p x w η a u z v θ δ₀ ≤ optDartSq hd Q ε h p x w η a u z v θ :=
  sum_le_sum fun q _ => pow_le_pow_left₀ (load_nn hd Q ε h p x w η a u z v θ q)
    (load_le_components hd Q ε h p x w η a u z v θ hx hw q) 2

/-- There must be space for the issuer's and receiver's disjoint pads. -/
theorem dart_zero_of_space (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (hs : (P3acx.space x w (L₀).block.g).card < 2 * ((L₀).block.g + 1)) :
    dartQS hd Q ε h p x w η a u z v θ δ₀ = 0 := by
  refine le_antisymm ((dart_le_components hd Q ε h p x w η a u z v θ hx hw).trans_eq ?_)
    (sum_nonneg fun _ _ => sq_nonneg _)
  refine sum_eq_zero fun q _ => ?_
  have he : univ.filter (fun γ => q ∈ Q₀ γ) = ∅ := by
    refine eq_empty_of_forall_notMem fun γ hγ => ?_
    have hh := P3acx.dart_size hd Q ε h p x w (optCompEquivCut hd Q ε h p x w γ)
      (q := q) (mem_filter.mp hγ).2
    exact hs.not_ge (hh.trans (card_le_card inter_subset_left))
  rw [he, sum_empty, zero_pow (by decide : 2 ≠ 0)]

theorem dart_zero_short (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (ht : x.t < 3 * ((L₀).block.g + 1)) :
    dartQS hd Q ε h p x w η a u z v θ δ₀ = 0 :=
  dart_zero_of_space hd Q ε h p x w η a u z v θ hx hw
    (P3acx.space_small hd Q ε h x w 2 (by decide) ht)

/-- Real weight before the input monomial. Keep the matrix input and every numerical cutoff. -/
def coeff (γ : Γ) : ℝ :=
  Real.exp (L₀).K.ν ^ D8.zGrade γ.1.1.2 *
    ‖optW hd Q ε h p x w η a 1 1 0 (P3acx.firstOrder Q x.t) γ‖ *
    Real.exp (δ₀ * ((footprint' L₀ x γ.1.1.2).card : ℝ))

def degree (γ : Γ) : ℕ := degTotal (D8.uGrade γ.1.1.2)

def weight (γ : Γ) : ℝ := D0.tube hd ε h ^ degree hd Q ε h p x w γ * coeff hd Q ε h p x w η a γ

lemma coeff_nn (γ : Γ) : 0 ≤ coeff hd Q ε h p x w η a γ := by unfold coeff; positivity

lemma weight_nn (γ : Γ) : 0 ≤ weight hd Q ε h p x w η a γ :=
  mul_nonneg (pow_nonneg (D0.tube_pos hd ε h).le _) (coeff_nn hd Q ε h p x w η a γ)

lemma price_le_weight (hu : ∀ j, ‖u j‖ ≤ (L₀).K.ρu) (hz : ‖z‖ ≤ Real.exp (L₀).K.ν) (γ : Γ) :
    optSitePrice hd Q ε h p x w η a u z v θ γ ≤ weight hd Q ε h p x w η a γ := by
  have hp := P3acx.atRadius_le hd Q ε h p x w η a u hu z hz v θ
    (optCompEquivCut hd Q ε h p x w γ)
  unfold weight coeff degree optSitePrice
  rw [← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le

end Components


/-! ## Capped arms and the hub estimate -/

open P2cx

abbrev Mark (x : Instc d) := Σ _ : x.V, Σ _ : ℕ, List x.V

def marks (x : Instc d) (w : Word d x.t) (q : D8.Dart x) (r : ℕ) : Finset (Mark x) :=
  ({q.1, q.2} : Finset x.V).sigma fun y =>
    (pivots x w r true).sigma fun i => SCGeom.armsTo (backbone x w) i r y

def atDart (x : Instc d) (w : Word d x.t) (q : D8.Dart x) :=
  (range (Fintype.card x.V)).sigma (marks x w q)

def roots (x : Instc d) (w : Word d x.t) (r : ℕ) :=
  (univ : Finset (D8.Dart x)).sigma fun q => marks x w q r

abbrev Root (x : Instc d) := Σ _ : D8.Dart x, Mark x

lemma prices (hd : 2 ≤ d) (x : Instc d) (w : Word d x.t) (hw : x.P.live w) (q : D8.Dart x) :
    ∑ b ∈ atDart x w q, allowance d b.1 true ≤ 1 := by
  simp only [atDart, marks, sum_sigma]
  calc
    _ ≤ ∑ r ∈ range (Fintype.card x.V), (1 - ratio d) * ratio d ^ r := by
      refine sum_le_sum fun r _ => ?_
      have hc : ({q.1,q.2} : Finset x.V).card ≤ 2 := (card_insert_le _ _).trans (by simp)
      have hc' : ((({q.1,q.2} : Finset x.V).card : ℕ) : ℝ) ≤ 4 := by
        exact_mod_cast (show ({q.1,q.2} : Finset x.V).card ≤ 4 by omega)
      refine (sum_le_sum fun y _ => sum_allowance x w hd hw r y true).trans ?_
      rw [sum_const, nsmul_eq_mul]
      have hn := mul_nonneg (sub_nonneg.mpr (ratio_lt hd).le) (pow_nonneg (ratio_pos d).le r)
      linarith only [mul_le_mul_of_nonneg_right hc' hn]
    _ ≤ _ := by
      rw [← mul_sum, mul_comm, geom_sum_mul_neg]
      exact sub_le_self _ (pow_nonneg (ratio_pos d).le _)

/-- Weighted Cauchy at a dart. The inverse price is proportional to
`d^r * ratio^r`, leaving exponential decay for summing the distinguished length. -/
theorem hub (hd : 2 ≤ d) (x : Instc d) (w : Word d x.t) (hw : x.P.live w)
    (q : D8.Dart x) (f : Mark x → ℝ) :
    basePrice d * (∑ b ∈ atDart x w q, f b.2) ^ 2 ≤
      ∑ r ∈ range (Fintype.card x.V),
        (ratio d * d) ^ r * ∑ b ∈ marks x w q r, (f b) ^ 2 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hp := ratio_pos d
  have hb := basePrice_pos hd
  let S := atDart x w q
  let g : (Σ _ : ℕ, Mark x) → ℝ := fun b =>
    (ratio d * d) ^ b.1 * (f b.2) ^ 2 / basePrice d
  have hg (b) (_ : b ∈ S) : 0 ≤ g b := by unfold g; positivity
  have hc : (∑ b ∈ S, f b.2) ^ 2 ≤ ∑ b ∈ S, g b := by
    refine (sum_sq_le_sum_mul_sum_of_sq_le_mul S (r := fun b => f b.2)
      (f := fun b => allowance d b.1 true) (g := g) ?_ hg ?_).trans
        (mul_le_of_le_one_left (sum_nonneg hg) (prices hd x w hw q))
    · intro b _
      rw [allowance_eq hd]
      positivity
    · intro b _
      unfold g
      rw [allowance_eq hd, div_pow, inv_pow, mul_pow]
      exact le_of_eq (by field_simp)
  refine (mul_le_mul_of_nonneg_left hc hb.le).trans_eq ?_
  simp only [S, atDart, g, sum_sigma, mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_div_cancel₀ _ hb.ne'

section Incidences
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t)
    (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
    (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m)
local notation "L₀" => (plan hd Q ε h)
local notation "Γ" => (OptComp hd Q ε h p x w)
local notation "δ₀" => (δK hd ε h)
local notation "Q₀" => (optQ hd Q ε h p x w)
local notation "μ₀" => (weight hd Q ε h p x w η a)

def passing (t : Root x) : Finset Γ := through hd Q ε h p x w t.1 t.2.2.1 t.2.2.2

def mass (t : Root x) := ∑ γ ∈ passing hd Q ε h p x w t, μ₀ γ

lemma cover (hx : OK (L₀).K ε p x) (hw : x.P.live w) (q : D8.Dart x) :
    ∑ γ ∈ univ.filter (fun γ => q ∈ Q₀ γ), μ₀ γ ≤
      ∑ b ∈ atDart x w q, mass hd Q ε h p x w η a ⟨q,b.2⟩ := by
  let S := univ.filter (fun γ => q ∈ Q₀ γ)
  let T : (Σ _ : ℕ, Mark x) → Finset Γ := fun b => passing hd Q ε h p x w ⟨q,b.2⟩
  have hsub : S.filter (fun γ => μ₀ γ ≠ 0) ⊆ (atDart x w q).biUnion T := by
    intro γ hγ
    obtain ⟨hγ, hn⟩ := mem_filter.mp hγ
    obtain ⟨-,y,hy,r,hr,i,hi,A,hA,hc⟩ := dart_arm hd Q ε h p x w hx hw γ (mem_filter.mp hγ).2
    have ho : optW hd Q ε h p x w η a 1 1 0 (P3acx.firstOrder Q x.t) γ ≠ 0 := by
      intro he
      exact hn (by simp [weight, coeff, he])
    have hb := cap_of_nonzero hd Q ε h p x w η a 1 1 0 (P3acx.firstOrder Q x.t) γ hi hA hc ho
    refine mem_biUnion.mpr ⟨⟨r,y,i,A⟩,?_,mem_filter.mpr ⟨mem_univ _,hc⟩⟩
    exact mem_sigma.mpr ⟨hr,mem_sigma.mpr ⟨hy,mem_sigma.mpr ⟨hb,hA⟩⟩⟩
  calc
    _ = ∑ γ ∈ S.filter (fun γ => μ₀ γ ≠ 0), μ₀ γ :=
      (sum_subset (filter_subset _ _) (fun γ hγ hn => by
        by_contra he; exact hn (mem_filter.mpr ⟨hγ, he⟩))).symm
    _ ≤ ∑ γ ∈ (atDart x w q).biUnion T, μ₀ γ :=
      sum_le_sum_of_subset_of_nonneg hsub fun γ _ _ => weight_nn hd Q ε h p x w η a γ
    _ ≤ _ := SCArms.N.geo_cnt_sum_biUnion_le _ T μ₀ (weight_nn hd Q ε h p x w η a)

/-- Uniform in the walk horizon and number of issuers. Only capped, simple
arms occur. The residual square is taken at a single arm, before summing arms. -/
theorem hub_load (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (hu : ∀ j, ‖u j‖ ≤ (L₀).K.ρu) (hz : ‖z‖ ≤ Real.exp (L₀).K.ν) :
    basePrice d * dartQS hd Q ε h p x w η a u z v θ δ₀ ≤
      ∑ r ∈ range (Fintype.card x.V), (ratio d * d) ^ r *
        ∑ t ∈ roots x w r, mass hd Q ε h p x w η a t ^ 2 := by
  unfold dartQS
  rw [mul_sum]
  simp only [roots, sum_sigma, mul_sum]
  rw [sum_comm (s := range (Fintype.card x.V))]
  refine sum_le_sum fun q _ => ?_
  have hq := (load_le_components hd Q ε h p x w η a u z v θ hx hw q).trans
    ((sum_le_sum fun γ _ => price_le_weight hd Q ε h p x w η a u z v θ hu hz γ).trans
      (cover hd Q ε h p x w η a hx hw q))
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (load_nn hd Q ε h p x w η a u z v θ q) hq 2)
    (basePrice_pos hd).le).trans ?_
  simpa only [mul_sum] using hub hd x w hw q (fun b => mass hd Q ε h p x w η a ⟨q,b⟩)

end Incidences


/-! ## Summation of the marked estimates -/

/-- Finite Minkowski on an explicit index set, with a common squared scale. -/
theorem combine {I J : Type*} (s : Finset I) (t : Finset J) (f : I → J → ℝ)
    (c : I → ℝ) {B : ℝ} (hB : 0 ≤ B) (hc : ∀ i ∈ s, 0 ≤ c i)
    (hf : ∀ i ∈ s, ∑ j ∈ t, f i j ^ 2 ≤ c i ^ 2 * B) :
    ∑ j ∈ t, (∑ i ∈ s, f i j) ^ 2 ≤ (∑ i ∈ s, c i) ^ 2 * B := by
  have hm := SCGen.minkowski_sum s (fun i (j : t) => f i j.1)
    (fun i => c i * Real.sqrt B)
    (fun i hi => mul_nonneg (hc i hi) (Real.sqrt_nonneg _)) (fun i hi => by
      rw [mul_pow, Real.sq_sqrt hB]
      exact (sum_attach t (fun j => f i j ^ 2)).le.trans (hf i hi))
  rw [← sum_mul, mul_pow, Real.sq_sqrt hB] at hm
  exact (sum_attach t (fun j => (∑ i ∈ s, f i j) ^ 2)).symm.le.trans hm

lemma slack_sq (d : ℕ) : slack d * slack d = ratio d := by
  unfold slack ratio
  rw [← Real.exp_add]
  congr 1
  ring

lemma slack_lt (hd : 2 ≤ d) : slack d < 1 := by
  nlinarith only [slack_sq d, ratio_lt hd, sq_nonneg (slack d - 1)]

/-- The geometric tail in the arm length is spent only after squaring. -/
lemma sum_lengths (hd : 2 ≤ d) (N : ℕ) (B : ℝ) (hB : 0 ≤ B) (f : ℕ → ℝ)
    (hf : ∀ r ∈ range N, f r ≤ (1 - slack d) * B / (slack d * d) ^ r) :
    ∑ r ∈ range N, (ratio d * d) ^ r * f r ≤ B := by
  have hs : 0 < slack d := Real.exp_pos _
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  calc
    _ ≤ ∑ r ∈ range N, slack d ^ r * ((1 - slack d) * B) := by
      refine sum_le_sum fun r hr => ?_
      have hrp := ratio_pos d
      refine (mul_le_mul_of_nonneg_left (hf r hr) (by positivity : 0 ≤ (ratio d * d) ^ r)).trans_eq ?_
      rw [← slack_sq, mul_assoc (slack d), mul_pow, mul_assoc, mul_div_cancel₀ _ (by positivity)]
    _ ≤ B := by
      rw [← sum_mul, ← mul_assoc, geom_sum_mul_neg]
      exact mul_le_of_le_one_left hB (sub_le_self _ (pow_nonneg hs.le _))

def graphZ (x : Instc d) (w : Word d x.t) : ℝ :=
  GeomG2.zG x.P.GS d (SCB25.bareVtx x.P w) x.t

lemma graphZ_nn (hd : 2 ≤ d) (x : Instc d) (w : Word d x.t) : 0 ≤ graphZ x w :=
  GeomG2.zG_nonneg x.P.GS hd x.P.GS_degree_le (SCB25.bareVtx x.P w) x.t

def scale (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε) :=
  D0.tube hd ε h / (D0.activity hd ε h).choose

def budget (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε) (r : ℕ) :=
  (1 - slack d) * (basePrice d * scale hd ε h ^ 2) / (slack d * d) ^ r

lemma budget_nn (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε) (r : ℕ) : 0 ≤ budget hd ε h r := by
  have h₁ := sub_pos.mpr (slack_lt hd)
  have h₂ := basePrice_pos hd
  have h₃ : 0 < slack d := Real.exp_pos _
  unfold budget
  positivity

section Degrees
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t)
    (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
    (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m)
local notation "L₀" => (plan hd Q ε h)
local notation "Γ" => (OptComp hd Q ε h p x w)
local notation "δ₀" => (δK hd ε h)
local notation "μ₀" => (weight hd Q ε h p x w η a)
local notation "k₀" => (degree hd Q ε h p x w)
local notation "T₀" => (passing hd Q ε h p x w)
local notation "M₀" => (mass hd Q ε h p x w η a)

def slice (n : ℕ) (t : Root x) := ∑ γ ∈ (T₀ t).filter (fun γ => k₀ γ = n), μ₀ γ

def degrees : Finset ℕ := (univ.image k₀).filter (2 ≤ ·)

lemma mass_eq (hx : OK (L₀).K ε p x) (hw : x.P.live w) (t : Root x) :
    M₀ t = ∑ n ∈ degrees hd Q ε h p x w, slice hd Q ε h p x w η a n t := by
  have hh : ∀ γ ∈ T₀ t, k₀ γ ∈ degrees hd Q ε h p x w := by
    intro γ hγ
    exact mem_filter.mpr ⟨mem_image_of_mem k₀ (mem_univ γ),
      degree_through hd Q ε h p x w hx hw hγ⟩
  exact (sum_fiberwise_of_maps_to hh μ₀).symm

lemma sum_half (S : Finset ℕ) (hS : ∀ i ∈ S, 2 ≤ i) :
    ∑ n ∈ S, (1 / 2 : ℝ) ^ n ≤ 1 := by
  refine sum_degree S id _ zero_le_one (fun i hi => lt_of_lt_of_le (by decide : 0 < 2) (hS i hi)) ?_
  intro n _
  simp only [id_eq, one_mul]
  rw [sum_filter]
  by_cases hn : n ∈ S <;> simp [hn]

/-- Fixed length and fixed degree, with the entire input coefficient.
The mark includes the output dart, pivot and arm. -/
def ArmSquare (r n : ℕ) : Prop :=
  ∑ t ∈ roots x w r, slice hd Q ε h p x w η a n t ^ 2 ≤
    ((1 / 2 : ℝ) ^ n) ^ 2 * (budget hd ε h r * graphZ x w)

lemma length_bound (hx : OK (L₀).K ε p x) (hw : x.P.live w) (r : ℕ)
    (hc : ∀ n ∈ degrees hd Q ε h p x w, ArmSquare hd Q ε h p x w η a r n) :
    ∑ t ∈ roots x w r, M₀ t ^ 2 ≤ budget hd ε h r * graphZ x w := by
  have hB := mul_nonneg (budget_nn hd ε h r) (graphZ_nn hd x w)
  simp_rw [mass_eq hd Q ε h p x w η a hx hw]
  refine (combine _ _ (slice hd Q ε h p x w η a) (fun n => (1 / 2 : ℝ) ^ n)
    hB (fun _ _ => by positivity) hc).trans (mul_le_of_le_one_left hB ?_)
  exact pow_le_one₀ (sum_nonneg fun _ _ => by positivity)
    (sum_half _ (fun _ hn => (mem_filter.mp hn).2))

theorem scaled (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (hu : ∀ j, ‖u j‖ ≤ (L₀).K.ρu) (hz : ‖z‖ ≤ Real.exp (L₀).K.ν)
    (hc : ∀ r ∈ range (Fintype.card x.V), ∀ n ∈ degrees hd Q ε h p x w,
      ArmSquare hd Q ε h p x w η a r n) :
    dartQS hd Q ε h p x w η a u z v θ δ₀ ≤ scale hd ε h ^ 2 * graphZ x w := by
  have hB := mul_nonneg (basePrice_pos hd).le
    (mul_nonneg (sq_nonneg (scale hd ε h)) (graphZ_nn hd x w))
  apply le_of_mul_le_mul_left _ (basePrice_pos hd)
  refine (hub_load hd Q ε h p x w η a u z v θ hx hw hu hz).trans (sum_lengths hd _ _ hB _ ?_)
  intro r hr
  refine (length_bound hd Q ε h p x w η a hx hw r (hc r hr)).trans_eq ?_
  unfold budget
  ring

/-- Only here is the tube calibration used. -/
theorem pay (hT3 : T3 hd ε h) (hw : x.P.live w)
    (hq : dartQS hd Q ε h p x w η a u z v θ δ₀ ≤ scale hd ε h ^ 2 * graphZ x w) :
    SCCube.b20C δ₀ * dartQS hd Q ε h p x w η a u z v θ δ₀ ≤
      (D0.tolerance hd ε h).χ * scoreE hd Q ε h p x w η a / 8 := by
  have hE : graphZ x w ≤ scoreE hd Q ε h p x w η a :=
    altAgyR2.zN5_le_scoreB26 hd Q ε h p x w ((SC.KID.bare_path_simple x.P w).1 hw) η a
  have hb := b20C_pos δ₀ (δK_pos hd ε h)
  have hχ := (D0.tolerance_pos hd ε h).1
  have hξ := (D0.tolerance_pos hd ε h).2.2.2.2.2.2.2.1
  have hc : scale hd ε h ^ 2 * SCCube.b20C δ₀ ≤ (D0.tolerance hd ε h).χ / 8 :=
    (le_mul_of_one_le_right (mul_nonneg (sq_nonneg _) hb.le)
      (le_add_of_nonneg_right hξ.le)).trans (load_le hd ε h hT3)
  calc
    _ ≤ SCCube.b20C δ₀ * (scale hd ε h ^ 2 * graphZ x w) := mul_le_mul_of_nonneg_left hq hb.le
    _ = scale hd ε h ^ 2 * SCCube.b20C δ₀ * graphZ x w := by ring
    _ ≤ _ := (mul_le_mul hc hE (graphZ_nn hd x w) (by positivity)).trans_eq (by ring)

end Degrees

/-- The remaining marked estimate is needed only if the pads fit and the
degree actually occurs. There are no complex arguments or order variables. -/
def MarkedEstimates : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
  T2 hd ε h → T3 hd ε h →
  OK (plan hd Q ε h).K ε p x → (plan hd Q ε h).block.g < x.t → x.t < x.P.S.card →
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  2 * ((plan hd Q ε h).block.g + 1) ≤ (P3acx.space x w (plan hd Q ε h).block.g).card →
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ (a : D7.Cover (plan hd Q ε h) p x) (r : ℕ), r ∈ range (Fintype.card x.V) →
  ∀ n ∈ degrees hd Q ε h p x w, ArmSquare hd Q ε h p x w η a r n

end DartCX

theorem p3dartS_of_marked_cx (hc : DartCX.MarkedEstimates) : P3dartS := by
  intro d m hd Q ε h p x hT2 hT3 hx hg hn u _ hu z _ hz v _ w hw hm η hη a θ
  refine DartCX.pay hd Q ε h p x w η a u z v θ hT3 hw ?_
  by_cases hs : (P3acx.space x w (plan hd Q ε h).block.g).card <
      2 * ((plan hd Q ε h).block.g + 1)
  · rw [DartCX.dart_zero_of_space hd Q ε h p x w η a u z v θ hx hw hs]
    exact mul_nonneg (sq_nonneg _) (DartCX.graphZ_nn hd x w)
  exact DartCX.scaled hd Q ε h p x w η a u z v θ hx hw hu hz
    (hc hd Q ε h p x hT2 hT3 hx hg hn w hw hm (le_of_not_gt hs) η hη a)


namespace DartCX

/-! ## The predecessor of the marked matrix output

Use the incoming edge. The main arm is then the receiving prefix of the
pair test, so it is already fixed by the mark in the hub estimate.
-/

open P2cx P7K P7K.S1 P22.K.A2.CX SC.Hrel ConcreteC
open altAgy altAgy.W2

variable {d m : ℕ}

lemma return_edge (rs : List (D4.Inc d)) (k : ℕ) {fuel j : ℕ} {cs : List (D4.Inc d)}
    (h : D4.tour rs k fuel j = some cs) : ∃ a ∈ rs, a.2.rcv = some k := by
  induction fuel generalizing j cs with
  | zero => simp [D4.tour] at h
  | succ n ih =>
    rw [tour_succ] at h
    obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨i,hi,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · subst i
      exact ⟨a,List.mem_of_find?_eq_some ha,hi⟩
    · obtain ⟨_,hh,_⟩ := Option.bind_eq_some_iff.mp h
      exact ih hh

section Wiring
variable {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    {c : List (Part d x.t)} {I J : Part d x.t} {e f : D4.Inc d}

lemma predecessor (hc : c ∈ D4.decorate L p x w (c.map Part.hist))
    (hI : I ∈ c) (he : e ∈ D4.rows I.recd) (hch : e.1.ch = .mat) :
    ∃ J ∈ c, ∃ f ∈ D4.rows J.recd, f.1.ch = .mat ∧ f.2.rcv = some e.2.rid := by
  obtain ⟨_,fs,_,_,hok,heq⟩ := mem_decorate.mp hc
  rw [heq] at hI ⊢
  obtain ⟨F,hF,rfl⟩ := List.mem_map.mp hI
  have hem : e ∈ D4.matrix fs := List.mem_filter.mpr
    ⟨List.mem_flatMap.mpr ⟨F,hF,he⟩, by simp [hch]⟩
  obtain ⟨_,ht,_⟩ := hok.2.2 _ hem
  obtain ⟨f,hf,hr⟩ := return_edge _ _ ht
  obtain ⟨hf,hmat⟩ := List.mem_filter.mp hf
  obtain ⟨G,hG,hf⟩ := List.mem_flatMap.mp hf
  exact ⟨_,List.mem_map_of_mem hG,f,hf,eq_of_beq hmat,hr⟩

/-- The match checks the actual test leg against the designated main leg,
including the filter's direction-dependent nonnatural condition. -/
lemma matched (hc : c ∈ D8.placements L p x w) (hI : I ∈ c) (he : e ∈ D4.rows I.recd)
    (hJ : J ∈ c) (hf : f ∈ D4.rows J.recd) (hmat : f.1.ch = .mat)
    (hr : f.2.rcv = some e.2.rid) :
    D4.unshifted L.block x w f.1.pos e.1.pos (D4.testLeg f.1) (D4.mainLeg e.1) ∧
    x.P.GS.edist (lastSite x (D4.testLeg f.1)) (lastSite x (D4.mainLeg e.1)) ≤
      ((L.block.Dc + 1 : ℕ) : ℕ∞) := by
  obtain ⟨K,hK,_,_,hu⟩ := P22.K.A2.CX.target hc hJ hf (by simp [D4.short,hmat])
  rw [if_pos hmat] at hu
  obtain ⟨y,hy,hry,hun⟩ := hu
  have hye := rid_unique hc hK hy hI he (Option.some.inj (hry.symm.trans hr))
  subst y
  obtain ⟨a,b,g,ha,hb⟩ := matrix_ports hc hJ hf hmat hI he hr
  have htag := (row_ports hc hI he g b hb).2.1
  have hm : D4.undart x g ∈ SC.Cover.incTags x.P.GS (lastSite x (D4.testLeg f.1)) :=
    mem_filter.mpr ⟨mem_univ _,(mem_filter.mp htag).2.1,(row_ports hc hJ hf a g ha).2.2⟩
  exact ⟨hun,(G9.incTags_edist hm htag).trans (by simp)⟩

/-- Recover a simple path from the predecessor's test. A repeated pinned
endpoint is shortened to its first visit, preserving the match. -/
lemma test_path (hc : c ∈ D8.placements L p x w) (hw : x.P.live w)
    (hJ : J ∈ c) (hf : f ∈ D4.rows J.recd) (hmat : f.1.ch = .mat)
    (hj : f.1.pos ≤ x.t) :
    ∃ B ∈ Walks.pfrom x.P.GS (D6.vertex x w f.1.pos),
      B.map vEnc <+: D4.testLeg f.1 ∧ lastSite x (D4.testLeg f.1) = B.getLast?.getD x.P.root := by
  have hs : D4.short f.1 = true := by simp [D4.short,hmat]
  have hm : D4.testLeg f.1 ∈ f.1.legs := by
    rcases P1b.testLeg_cases f.1 with ⟨_,_,h,m⟩ | ⟨_,h⟩
    · exact h.symm ▸ m
    rw [h]
    exact main_mem hc hJ hf hs
  obtain ⟨B,hB,he,_,hl⟩ := (paid_leg hc hJ hf hs hm le_rfl).decode hw hj
  obtain ⟨k,hk,hnd,hke⟩ := hB.simple_take
  refine ⟨B.take k, Walks.mem_pfrom.mpr ⟨?_,hnd,hB.chain.take k⟩,?_,by rw [hke,hl]⟩
  · rw [List.head?_take, if_neg (by omega), hB.head]
  · rw [he]
    exact (List.take_prefix k B).map _

/-- Truncating a leg preserves the earlier-leg run bound and the
later-leg first-step exclusion in the unshifted test. -/
lemma earlier_prefix {i j : ℕ} {A B C D : List ℕ} (hA : A <+: C) (hB : B <+: D)
    (hu : D4.earlier L.block x w i j C D) : D4.earlier L.block x w i j A B := by
  obtain ⟨hfirst,hrun⟩ := hu
  constructor
  · by_cases hl : B.length ≤ 1
    · exact Or.inl hl
    refine Or.inr ?_
    have hh := hfirst.resolve_left (by have := hB.length_le; omega)
    obtain ⟨t,rfl⟩ := hB
    rwa [List.getElem?_append_left (by omega : 1 < B.length)] at hh
  · have hle : D4.natural x w i A ≤ D4.natural x w i C := by
      unfold D4.natural
      have hp := hA.map (vDec x.P)
      obtain ⟨t,ht⟩ := hp
      rw [← ht]
      simpa using D1.natRun_take_le (SCB25.bareVtx x.P w) x.t i (A.map (vDec x.P)).length
        (A.map (vDec x.P) ++ t)
    omega

lemma genuine_bare {i j : ℕ} {A B : List x.V} (hw : (x.P.bareRun w).isSome)
    (hij : i < j) (hj : j ≤ x.t)
    (ha : A ∈ Walks.pfrom x.P.GS (D6.vertex x w i))
    (hb : B ∈ Walks.pfrom x.P.GS (D6.vertex x w j))
    (h : D4.earlier L.block x w i j (A.map vEnc) (B.map vEnc))
    (he : x.P.GS.edist (A.getLast?.getD x.P.root) (B.getLast?.getD x.P.root) ≤
      ((L.block.Dc + 1 : ℕ) : ℕ∞)) :
    G3Un (P2cx.backbone x w) (L.block.Dc+1) i j A B := by
  have hbb : SCLevels.IsBackbone x.P.GS (D6.vertex x w) x.t := by
    rw [D6.vertex_eq x w hw]
    exact (ConcreteD.N.bb_backbone_proof x.P w hw).1
  obtain ⟨ha0,hma,hca⟩ := Walks.mem_pfrom.mp ha
  obtain ⟨hb0,hnb,hcb⟩ := Walks.mem_pfrom.mp hb
  have hna := Walks.ne_nil_of_head ha0
  have hnb' := Walks.ne_nil_of_head hb0
  obtain ⟨hB,hA⟩ := h
  rw [Cut.natural_map_vEnc] at hA
  have hnrun : Filter.natRun (D6.vertex x w) x.t i A + (L.block.Dc+1) + 1 ≤ j-i := by omega
  have hfirst : B.length ≤ 1 ∨ B[1]? ≠ some (D6.vertex x w (j-1)) := by
    simp only [List.length_map,List.getElem?_map] at hB
    exact hB.imp_right fun h he => h (by rw [he]; rfl)
  let a := A.getLast?.getD x.P.root
  let b := B.getLast?.getD x.P.root
  have hra := x.P.GS.reachable_of_edist_ne_top
    (ne_top_of_le_ne_top (ENat.natCast_ne_top _) he)
  obtain ⟨hkw,hk₁,hk₂,hkd,_⟩ := P7.altAgy.geodesic_isGeoMap x a b hra
  have hk : (D8.geodesic x a b).length ≤ L.block.Dc+1+1 := by
    have := ENat.natCast_le_natCast.mp (hkd.le.trans he)
    omega
  rw [show some a = A.getLast? by unfold a; rw [List.getLast?_eq_some_getLast hna]; rfl] at hk₁
  rw [show some b = B.getLast? by unfold b; rw [List.getLast?_eq_some_getLast hnb']; rfl] at hk₂
  obtain ⟨u,v,μ,hu,hv,hμ,h₃,h₄,h₅,h₆⟩ := SC.Hrel.N.un_route hma ⟨hna,hca⟩ hnb ⟨hnb',hcb⟩ hkw hk₁ hk₂ hk
  exact ⟨hij,hj,ha0,hb0,⟨_,hkw,hk₁,hk₂,hk⟩,u,v,μ,hu,hv,hμ,h₃,h₄,h₅,h₆,
    Filter.N.filter_splice _ _ _ _ _ _ _ _ _ _ hij hj hbb.2 ha0 hb0
      hfirst hnrun hu hv h₃ h₄ hμ.1 h₅⟩

lemma genuine {i j : ℕ} {A B : List x.V} (hw : x.P.live w)
    (hij : i < j) (hj : j ≤ x.t)
    (ha : A ∈ Walks.pfrom x.P.GS (D6.vertex x w i))
    (hb : B ∈ Walks.pfrom x.P.GS (D6.vertex x w j))
    (h : D4.earlier L.block x w i j (A.map vEnc) (B.map vEnc))
    (he : x.P.GS.edist (A.getLast?.getD x.P.root) (B.getLast?.getD x.P.root) ≤
      ((L.block.Dc + 1 : ℕ) : ℕ∞)) :
    G3Un (P2cx.backbone x w) (L.block.Dc+1) i j A B := by
  exact genuine_bare (L := L) ((SC.KID.bare_path_simple x.P w).1 hw) hij hj ha hb h he

end Wiring


abbrev Key (x : Instc d) := Σ _ : ℕ, List x.V

def keys (x : Instc d) (w : Word d x.t) (r : ℕ) : Finset (Key x) :=
  (range (x.t + 1)).sigma fun i =>
    (Walks.pfrom x.P.GS (D6.vertex x w i)).filter (fun A => A.length = r + 1)

lemma key_spec {x : Instc d} {w : Word d x.t} {r : ℕ} {k : Key x}
    (h : k ∈ keys x w r) :
    k.1 ≤ x.t ∧ k.2 ∈ Walks.pfrom x.P.GS (D6.vertex x w k.1) ∧ k.2.length = r + 1 :=
  ⟨Nat.le_of_lt_succ (mem_range.mp (mem_sigma.mp h).1),mem_filter.mp (mem_sigma.mp h).2⟩

lemma root_key {x : Instc d} {w : Word d x.t} {r : ℕ} {t : Root x}
    (ht : t ∈ roots x w r) : t.2.2 ∈ keys x w r := by
  obtain ⟨hi,hA⟩ := mem_sigma.mp (mem_sigma.mp (mem_sigma.mp ht).2).2
  obtain ⟨ha,hl,_⟩ := (SCGeom.mem_armsTo _).mp hA
  exact mem_sigma.mpr ⟨(mem_filter.mp hi).1,
    mem_filter.mpr ⟨Walks.mem_pfrom.mpr ⟨ha.1,ha.2.1,ha.2.2.1⟩,hl⟩⟩

def meeting (x : Instc d) (w : Word d x.t) (D : ℕ) (a b : Key x) :=
  RelUn (P2cx.backbone x w) D a.1 a.2 b.1 b.2

/-- Keep the actual two incidences, not only a spatial proximity test. -/
def incoming (x : Instc d) (t : Root x) (b : Key x) (c : List (Part d x.t)) : Prop :=
  ∃ I ∈ c, ∃ e ∈ D4.rows I.recd, e.1.ch = .mat ∧
    D4.undart x (e.1.matIO.getD (0,0)).1 = t.1 ∧ e.1.pos = t.2.2.1 ∧
    D4.mainLeg e.1 = t.2.2.2.map vEnc ∧
    ∃ J ∈ c, ∃ f ∈ D4.rows J.recd, f.1.ch = .mat ∧ f.2.rcv = some e.2.rid ∧
      f.1.pos = b.1 ∧ b.2.map vEnc <+: D4.testLeg f.1 ∧
      lastSite x (D4.testLeg f.1) = b.2.getLast?.getD x.P.root

section Trace
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t)
local notation "L₀" => (plan hd Q ε h)
local notation "Γ" => (OptComp hd Q ε h p x w)

theorem trace (hx : OK (L₀).K ε p x) (hw : x.P.live w) {r : ℕ} {t : Root x}
    (ht : t ∈ roots x w r) {γ : Γ} (hγ : γ ∈ passing hd Q ε h p x w t) :
    ∃ s ∈ range (Fintype.card x.V), ∃ b ∈ keys x w s,
      incoming x t b γ.1.1.2 ∧ meeting x w ((L₀).block.Dc+1) t.2.2 b := by
  obtain ⟨I,hI,e,he,hch,hout,hi,hm⟩ := (mem_filter.mp hγ).2
  obtain ⟨hc,hv⟩ := placed_valid hd Q ε h p x w γ
  obtain ⟨J,hJ,f,hf,hmat,hr⟩ := predecessor hc hI he hch
  have hpl : γ.1.1.2 ∈ D8.placements L₀ p x w := by
    rw [← P21.Occurrence.placed_map]
    exact List.mem_map_of_mem γ.1.2
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  have hpad := (inPad_of_placed hx.1 hg (idx := γ.1.1.1) (c := γ.1.1.2)
    (w := w) γ.1.2 hJ).pos_sub _ (List.of_mem_zip hf).1
  have hj : f.1.pos ∈ range (x.t+1) :=
    (suppOK4_iff_of_ne_wall (nonwall γ.2.1 hJ)).mp (hv.1 _ hJ).1.2.2.2.2.2.2.2.1
      (mem_union_left _ (mem_union_left _ hpad))
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  obtain ⟨B,hB,hpref,hl⟩ := test_path hpl hw hJ hf hmat hj'
  have hlen := List.length_pos_iff.mpr (Walks.ne_nil_of_head (Walks.mem_pfrom.mp hB).1)
  have hmax := List.Nodup.length_le_card (Walks.mem_pfrom.mp hB).2.1
  refine ⟨B.length - 1,mem_range.mpr (by omega),⟨f.1.pos,B⟩,
    mem_sigma.mpr ⟨hj,mem_filter.mpr ⟨hB,show B.length = B.length - 1 + 1 by omega⟩⟩,
    ⟨I,hI,e,he,hch,hout,hi,hm,J,hJ,f,hf,hmat,hr,rfl,hpref,hl⟩,?_⟩
  obtain ⟨hu,hdis⟩ := matched hpl hI he hJ hf hmat hr
  have heq : lastSite x (D4.mainLeg e.1) = t.2.2.2.getLast?.getD x.P.root := by
    rw [hm,lastSite,List.getLast?_map]
    cases t.2.2.2.getLast? <;> simp [vDec_vEnc]
  rw [heq,hl] at hdis
  rw [hi,hm] at hu
  obtain ⟨hi',hA,_⟩ := key_spec (root_key ht)
  rcases hu with ⟨hlt,h⟩|⟨hlt,h⟩
  · exact Or.inr (genuine hw hlt hi' hB hA (earlier_prefix hpref (List.prefix_refl _) h) hdis)
  · rw [SimpleGraph.edist_comm] at hdis
    exact Or.inl (genuine hw hlt hj' hA hB (earlier_prefix (List.prefix_refl _) hpref h) hdis)

end Trace


/-! ## Counting pairs of marked paths -/

open private GeomG2.N.card_pfrom_ext_le from CritFPTAS.GeomG2N_first_simple
open SCCutsPre.N.p5_aux (head?_of_prefix isChain_of_prefix)

section Pairs
variable (hd : 2 ≤ d) (x : Instc d) (w : Word d x.t)
include hd

def nominal (d r : ℕ) := ((d : ℝ)⁻¹) ^ r

omit hd in
lemma nominal_nn (d r : ℕ) : 0 ≤ nominal d r := by unfold nominal; positivity

/-- All simple paths suffice for the first pair count. Injectivity of
the backbone recovers the pivot from any nonempty prefix. -/
theorem extensions (hw : x.P.live w) (r : ℕ) :
    HExt d 2 (fun k : keys x w r => k.1.2) (fun _ => nominal d r) := by
  intro P j hP
  let S := (univ : Finset (keys x w r)).filter fun k => P <+: k.1.2
  have hpn : P ≠ [] := by intro he; simp [he] at hP
  change ∑ _ ∈ S, nominal d r ≤ _
  by_cases hs : S.Nonempty
  · obtain ⟨a,ha⟩ := hs
    have hpa : P <+: a.1.2 := (mem_filter.mp ha).2
    obtain ⟨hi,hA,hl⟩ := key_spec a.2
    have hj : j ≤ r := by have := hpa.length_le; omega
    have hh := Walks.mem_pfrom.mp hA
    have hp : P ∈ Walks.pfrom x.P.GS (D6.vertex x w a.1.1) :=
      Walks.mem_pfrom.mpr ⟨(head?_of_prefix hpa hpn).trans hh.1,hh.2.1.sublist hpa.sublist,
        isChain_of_prefix hpa hh.2.2⟩
    have hpos (b) (hb : b ∈ S) : b.1.1 = a.1.1 := by
      obtain ⟨hi',hB,_⟩ := key_spec b.2
      have hpb : P <+: b.1.2 := (mem_filter.mp hb).2
      apply (P22.K.A2.CX.backbone hw).2 _ _ hi' hi
      exact Option.some.inj ((Walks.mem_pfrom.mp hB).1.symm.trans
        ((head?_of_prefix hpb hpn).symm.trans (Walks.mem_pfrom.mp hp).1))
    have hcard : S.card ≤ ((Walks.pfrom x.P.GS (D6.vertex x w a.1.1)).filter
        fun A => P <+: A ∧ A.length = r+1).card := by
      refine card_le_card_of_injOn (fun b => b.1.2) ?_ ?_
      · intro b hb
        obtain ⟨_,hB,hlen⟩ := key_spec b.2
        rw [hpos b hb] at hB
        exact mem_filter.mpr ⟨hB,(mem_filter.mp hb).2,hlen⟩
      · intro b hb c hc he
        exact Subtype.ext (Sigma.ext ((hpos b hb).trans (hpos c hc).symm) (heq_of_eq he))
    have hc : (S.card : ℝ) ≤ 2 * (d : ℝ) ^ (r-j) := by
      by_cases hr : 1 ≤ r
      · exact (Nat.cast_le.mpr hcard).trans (GeomG2.N.card_pfrom_ext_le x.P.GS
          (show 1 ≤ d by omega) x.P.GS_degree_le _ hr (by omega) hp (by omega))
      have hsub : ((Walks.pfrom x.P.GS (D6.vertex x w a.1.1)).filter
          fun A => P <+: A ∧ A.length = r+1) ⊆ {P} := by
        intro A hA
        obtain ⟨_,hp',hl'⟩ := mem_filter.mp hA
        exact mem_singleton.mpr (hp'.eq_of_length (by omega)).symm
      have ht := hcard.trans (card_le_card hsub)
      rw [card_singleton] at ht
      rw [show r - j = 0 by omega,pow_zero,mul_one]
      exact_mod_cast (show S.card ≤ 2 by omega)
    rw [sum_const,nsmul_eq_mul]
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    refine (mul_le_mul_of_nonneg_right hc (nominal_nn d r)).trans_eq ?_
    unfold nominal
    rw [show ((d : ℝ)⁻¹) ^ r = ((d : ℝ)⁻¹) ^ (r - j + j) by rw [Nat.sub_add_cancel hj],
      pow_add,inv_pow]
    field_simp
  · rw [not_nonempty_iff_eq_empty.mp hs,sum_empty]
    positivity

def countPrice (d D r s : ℕ) :=
  2 * g3C d D 2 2 * (1 + (r : ℝ) + s) ^ 4

omit hd in
lemma countPrice_nn (d D r s : ℕ) : 0 ≤ countPrice d D r s := by
  unfold countPrice g3C
  positivity

def oriented (x : Instc d) (w : Word d x.t) (D r s : ℕ) (a b : Key x) :=
  nominal d r * nominal d s * g3UnInd (P2cx.backbone x w) D a.1 a.2 b.1 b.2

theorem oriented_count (hw : x.P.live w) (D r s : ℕ) :
    ∑ a ∈ keys x w r, ∑ b ∈ keys x w s, oriented x w D r s a b ≤
      g3C d D 2 2 * (1 + (r : ℝ) + s) ^ 4 * graphZ x w := by
  let _ : DecidableRel (P2cx.backbone x w).G.Adj := x.P.instDecidableRelAdjGS
  have hh := g3un_count hd D (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 2)
    (P2cx.backbone x w) r s (fun a : keys x w r => a.1.1) (fun a => a.1.2) (fun _ => nominal d r)
    (fun b : keys x w s => b.1.1) (fun b => b.1.2) (fun _ => nominal d s)
    (fun _ => nominal_nn _ _) (fun _ => nominal_nn _ _) (fun a => (key_spec a.2).2.2)
    (fun b => (key_spec b.2).2.2) (extensions hd x w hw r) (extensions hd x w hw s)
  have hz : SCPathCount.pcN1a d x.V (P2cx.backbone x w).G (bb (P2cx.backbone x w)) ≤
      graphZ x w := GeomG37.pcN1a_le_zG hd (P2cx.backbone x w) x.P.GS_degree_le
  refine le_trans ?_ (hh.trans (mul_le_mul_of_nonneg_left hz ?_))
  · rw [← sum_attach (keys x w r)]
    refine sum_le_sum fun a _ => ?_
    exact (sum_attach (keys x w s) (oriented x w D r s a.1)).symm.le
  · unfold g3C
    positivity

/-- Total nominal mass of the two possible time orientations of a
matrix match. The factor for the pair depends only on the lengths. -/
theorem pair_count (hw : x.P.live w) (D r s : ℕ) :
    (∑ a ∈ keys x w r, ∑ b ∈ keys x w s,
      if meeting x w D a b then nominal d r * nominal d s else 0) ≤
      countPrice d D r s * graphZ x w := by
  have h₁ := oriented_count hd x w hw D r s
  have h₂ := oriented_count hd x w hw D s r
  rw [sum_comm,show 1 + (s : ℝ) + r = 1 + (r : ℝ) + s by ring] at h₂
  refine le_trans ?_ ((add_le_add h₁ h₂).trans_eq (by unfold countPrice; ring))
  rw [← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun b _ => ?_
  unfold oriented
  rw [mul_comm (nominal d s),← mul_add]
  have hrel := relUnInd_le_add (P2cx.backbone x w) D a.1 a.2 b.1 b.2
  have hab := mul_nonneg (nominal_nn d r) (nominal_nn d s)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hrel hab)
  by_cases hh : RelUn (P2cx.backbone x w) D a.1 a.2 b.1 b.2 <;> simp [relUnInd,meeting,hh]

end Pairs


/-! ## The second leg is also capped

A pin is a leaf, so it can be one step further than the node tested
by the main arm. The displacement for the incoming column is two.
-/

open private SCShort.length_le_mx_of_mem_leaves from CritFPTAS.SCShortN_z6_switch_diff
section InputCap
variable {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    {c : List (Part d x.t)} {J : Part d x.t} {f : D4.Inc d}

lemma test_zero (η : D6.Sample L p x) (I : IRec2 d) (r : RowD) (hmat : r.ch = .mat)
    {s : Fin d} (hsh : Geo.LegShape x w r.pos s r) (e : RowX d)
    (idx : D6.Index d x.t) (n : ℕ) (hn : n < (D4.testLeg r).length - 3) :
    unitAtDepth L p x w η I r idx n none = 0 := by
  rcases P1b.testLeg_cases r with ⟨T,hT,ht,_⟩ | ⟨_,ht⟩
  · rw [ht] at hn
    have htall : (D8.T0D (D8.slot x w idx n)).mx ≤ 1 + n :=
      P7.tree_height x ⟨w, I, ({r with rho := n}, e), idx⟩
    simp only [unitAtDepth,hmat]
    refine sum_eq_zero fun z _ => ?_
    split
    · rename_i hA
      have hremote := hsh.remote T hT _ (Cut.arm_last x hA)
      have hno : ¬ ∃ γ ∈ D8.terminals x (D6.Grid L p x) (D8.slot x w idx n) none,
          D8.occEdgeD (D8.slot x w idx n) γ = D4.undart x (r.matIO.getD (0,0)).2 ∧
          D8.arm x (D8.slot x w idx n) γ = r.legs[1]? := by
        rintro ⟨γ,hγ,_,hg⟩
        rw [hT] at hg
        have hlen := altAgyR2.arm_length_eq x _ hg
        have hb : γ.length ≤ (D8.T0D (D8.slot x w idx n)).mx :=
          SCShort.length_le_mx_of_mem_leaves (mem_filter.mp hγ).1
        omega
      cases h : r.alt with
      | none => simp [D8.endpoint,h,unitOutput,hmat,hremote,hno]
      | some v => rcases v with ⟨l,b⟩; simp [D8.endpoint,h,unitOutput,hmat,hremote,hno]
    · rfl
  · rw [ht] at hn
    exact depth_zero η I r hmat e idx n (by omega)

lemma test_cap (hd : 2 ≤ d) (η : D6.Sample L p x) (hc : c ∈ D8.placements L p x w)
    (hM : 1 ≤ L.M) (ho : isOpt L p x c) (hJ : J ∈ c)
    (hf : f ∈ D4.rows J.recd) (hmat : f.1.ch = .mat)
    (hne : unitFixedRow L p x w hd η (J.recd, f) ≠ 0) :
    (((D4.testLeg f.1).length - 3 : ℕ) : ℕ∞) ≤
      Geo3.capHi x.P.GS (D6.vertex x w) L.Cm f.1.pos := by
  have hs : D4.short f.1 = true := by simp [D4.short,hmat]
  obtain ⟨_,s,hsh⟩ := label_data hc hJ hf hs
  have hleg : D4.testLeg f.1 ∈ f.1.legs := by
    rcases P1b.testLeg_cases f.1 with ⟨_,_,h,m⟩ | ⟨_,h⟩
    · exact h.symm ▸ m
    rw [h]
    exact main_mem hc hJ hf hs
  have ht : (D4.testLeg f.1).length - 3 ≤ D4.lowRange L f.1 := by
    obtain ⟨pin,A,hA,he⟩ := hsh.legs _ hleg
    rw [he] at hleg ⊢
    have hlen := leg_bound hc hJ hf hA hleg
    rw [List.length_map]
    unfold D4.lowRange SCStops.Ng
    let N := 1 + SCStops.gOf 3 (f.1.traj + (f.1.alt.map Prod.fst).getD 0)
    have hn : A.length - 3 ≤ N := by unfold N SCStops.gOf; omega
    exact hn.trans ((Nat.le_mul_of_pos_left N hM).trans (Nat.le_add_right _ _))
  have hdec := ((of_decide_eq_true (List.mem_filter.mp hc).2).resolve_left (List.ne_nil_of_mem hJ)).1
  obtain ⟨s',hslot,_⟩ := matrix_label hdec hJ hf hmat
  have hz := (ho J hJ).2.2.2 f hf
  cases hi : D6.index x J.recd f with
  | none => simp [unitFixedRow,hi] at hne
  | some idx =>
    have hf' := (S1.physical_index (x := x) (w := w) (unnamed ho hJ hf) hslot hi).1
    let rp := D6.actual x w L (D6.observed x L p η).status
    have hp : rp.F.pos idx = f.1.pos := by
      change ((D6.physical x w idx).map Prod.fst).getD idx.st = _
      rw [hf']
      rfl
    have hbefore : unitBefore L p x w η J.recd f.1 idx ≠ 0 := by
      intro he
      exact hne (by simp [unitFixedRow,hi,hz,he])
    by_contra! hlt
    let H := Geo3.capHi x.P.GS (D6.vertex x w) L.Cm f.1.pos
    let S := (min (rp.F.R idx : ℕ∞) H).toNat
    let ρ := D6.cap x w L rp idx
    have hρ : (ρ : ℕ∞) ≤ H := by
      unfold ρ D6.cap Geo3.rhoN4 Probe3LEVELS.rhoCap
      rw [hp]
      exact (ENat.natCast_toNat_le_self _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hS : (S : ℕ∞) ≤ H := (ENat.natCast_toNat_le_self _).trans (min_le_right _ _)
    have h₁ : ρ < (D4.testLeg f.1).length - 3 := by exact_mod_cast hρ.trans_lt hlt
    have h₂ : S < (D4.testLeg f.1).length - 3 := by exact_mod_cast hS.trans_lt hlt
    have h1 := test_zero η J.recd f.1 hmat hsh f.2 idx ρ h₁
    have h2 := test_zero η J.recd f.1 hmat hsh f.2 idx S h₂
    apply hbefore
    simp only [unitBefore,hmat]
    split
    · split
      · exact h1
      · rfl
    · let g := SCStops.gOf 3 (f.1.traj + (f.1.alt.map Prod.fst).getD 0)
      let y := P7.Matrix.env L p x η (P7.Matrix.initial L p x)
      let ℓ := D8.first L p x w y idx g (rp.F.R idx) (g + L.block.Dc)
      exact u2_zero (fun n => unitAtDepth L p x w η J.recd f.1 idx n none)
        ρ S ℓ (D4.lowRange L f.1) (rp.F.R idx) (h₁.trans_le ht) (h₂.trans_le ht) h1 h2 f.1.term

end InputCap


open ConcreteCA1.L (CmT)

def toEnd (x : Instc d) (w : Word d x.t) (s : ℕ) (z : x.V) : Finset (Key x) :=
  (SCGeom.Jcap (P2cx.backbone x w) CmT 2 s).sigma fun j =>
    SCGeom.armsTo (P2cx.backbone x w) j s z

def inKeys (x : Instc d) (w : Word d x.t) (s : ℕ) (q : D8.Dart x) : Finset (Key x) :=
  ({q.1,q.2} : Finset x.V).biUnion (toEnd x w s)

def inPrice (d s : ℕ) := 2 * (SCGeom.CG1 d 2 (((d : ℝ)+1)/d) *
  SCGeom.dneg (Real.log d) (SCGeom.gammaG1 CmT * s))

lemma inPrice_nn (d s : ℕ) : 0 ≤ inPrice d s := by
  unfold inPrice SCGeom.CG1 SCGeom.dneg
  positivity

lemma in_column (hd : 2 ≤ d) (x : Instc d) (w : Word d x.t) (hw : x.P.live w)
    (s : ℕ) (q : D8.Dart x) :
    ∑ _ ∈ inKeys x w s q, nominal d s ≤ inPrice d s := by
  have hz (z : x.V) : ∑ _ ∈ toEnd x w s z, nominal d s ≤
      SCGeom.CG1 d 2 (((d : ℝ)+1)/d) * SCGeom.dneg (Real.log d) (SCGeom.gammaG1 CmT * s) := by
    rw [toEnd,sum_sigma]
    refine le_trans ?_ (SCGeom.g1_col hd (by decide : 1 ≤ CmT) 2
      (by positivity : 0 ≤ ((d:ℝ)+1)/d) (P2cx.backbone x w) (n6 x w hd hw) s z)
    refine sum_le_sum fun j _ => ?_
    rw [sum_const,nsmul_eq_mul,mul_comm]
    exact le_rfl
  refine (SCArms.N.geo_cnt_sum_biUnion_le ({q.1,q.2} : Finset x.V) (toEnd x w s)
    (fun _ => nominal d s) (fun _ => nominal_nn _ _)).trans ((sum_le_sum fun z _ => hz z).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  have hc : ({q.1,q.2} : Finset x.V).card ≤ 2 := (card_insert_le _ _).trans (by simp)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc)
    (by unfold SCGeom.CG1 SCGeom.dneg; positivity)

section Marked
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t)
    (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
local notation "L₀" => (plan hd Q ε h)
local notation "Γ" => (OptComp hd Q ε h p x w)
local notation "μ₀" => (weight hd Q ε h p x w η a)
local notation "k₀" => (degree hd Q ε h p x w)

/-- A positive coefficient and its incoming mark force membership in
the capped column of one of the two endpoints of the marked dart. -/
lemma input_eligible {t : Root x} {b : Key x} {s : ℕ} {γ : Γ} (hb : b ∈ keys x w s)
    (hin : incoming x t b γ.1.1.2) (hn : μ₀ γ ≠ 0) : b ∈ inKeys x w s t.1 := by
  have hpl : γ.1.1.2 ∈ D8.placements L₀ p x w := by
    rw [← P21.Occurrence.placed_map]
    exact List.mem_map_of_mem γ.1.2
  obtain ⟨I,hI,e,he,_,hq,_,_,J,hJ,f,hf,hmat,hr,hpos,hpref,hend⟩ := hin
  obtain ⟨hj,hB,hl⟩ := key_spec hb
  obtain ⟨hhead,hnd,hch⟩ := Walks.mem_pfrom.mp hB
  obtain ⟨u,v,g,ha,he'⟩ := matrix_ports hpl hJ hf hmat hI he hr
  have hp := (row_ports hpl hJ hf u g ha).2.2
  rw [hend] at hp
  rw [he'] at hq
  change D4.undart x g = t.1 at hq
  rw [hq] at hp
  refine mem_biUnion.mpr ⟨b.2.getLast?.getD x.P.root, ?_, mem_sigma.mpr ⟨?_,?_⟩⟩
  · simp only [mem_insert,mem_singleton]
    exact hp.imp Eq.symm Eq.symm
  · have hprod : unitFixedProduct L₀ p x w γ.1.1.2 hd η ≠ 0 := by
      intro heq
      exact hn (by simp [weight,coeff,optW,rawExact,unitStoppedRows,heq])
    have hsub := test_cap hd η hpl (le_trans (by decide : 1 ≤ 4) (D0.stopSlope_ge hd))
      γ.2.1 hJ hf hmat (fixed_nonzero hd η hJ hf hprod)
    rw [hpos] at hsub
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hj), ?_⟩
    have hh := hpref.length_le
    rw [List.length_map,hl] at hh
    exact (ENat.natCast_le_natCast.mpr (by omega : s - 2 ≤ (D4.testLeg f.1).length - 3)).trans hsub
  · refine (SCGeom.mem_armsTo _).mpr ⟨⟨hhead,hnd,hch,?_⟩,hl,?_⟩
    · intro _ heq
      obtain ⟨_,_,hsh⟩ := label_data hpl hJ hf (by simp [D4.short,hmat])
      have hfirst := P1b.earlier_first hsh (Or.inr (rfl : D4.testLeg f.1 = _))
      have hlen : 1 < b.2.length := by
        by_contra! hn'
        rw [List.getElem?_eq_none hn'] at heq
        contradiction
      have hlen' : 1 < (b.2.map vEnc).length := by simpa
      have hno := hfirst.resolve_left (not_le.mpr (hlen'.trans_le hpref.length_le))
      apply hno
      obtain ⟨l,h⟩ := hpref
      rw [← h, List.getElem?_append_left hlen', List.getElem?_map, heq, hpos]
      rfl
    · rw [List.getLast?_eq_some_getLast (Walks.ne_nil_of_head hhead)]
      rfl


/-! ## Local completion counts

The two path keys include their pivots. Sum over all completions of
one marked match, including the local choices of dart at the endpoint.
-/

def candidates (n : ℕ) (t : Root x) :=
  (passing hd Q ε h p x w t).filter fun γ => k₀ γ = n

def packet (n : ℕ) (t : Root x) (b : Key x) :=
  ∑ γ ∈ candidates hd Q ε h p x w n t,
    if incoming x t b γ.1.1.2 ∧ meeting x w ((L₀).block.Dc + 1) t.2.2 b then μ₀ γ else 0

local notation "P₀" => (packet hd Q ε h p x w η a)

def share (n s : ℕ) (t : Root x) := ∑ b ∈ keys x w s, P₀ n t b

def bundle (r n : ℕ) (i b : Key x) :=
  ∑ t ∈ (roots x w r).filter (fun t => t.2.2 = i), P₀ n t b

local notation "U₀" => (share hd Q ε h p x w η a)
local notation "B₀" => (bundle hd Q ε h p x w η a)

lemma packet_nn (n : ℕ) (t : Root x) (b : Key x) : 0 ≤ P₀ n t b :=
  sum_nonneg fun γ _ => ite_nonneg (weight_nn hd Q ε h p x w η a γ) le_rfl

lemma share_nn (n s : ℕ) (t : Root x) : 0 ≤ U₀ n s t :=
  sum_nonneg fun b _ => packet_nn hd Q ε h p x w η a n t b

lemma packet_zero {s : ℕ} {t : Root x} {b : Key x} (hb : b ∈ keys x w s)
    (hbad : b ∉ inKeys x w s t.1) (n : ℕ) : P₀ n t b = 0 := by
  refine sum_eq_zero fun γ _ => ?_
  split
  · rename_i hi
    by_contra hn
    exact hbad (input_eligible hd Q ε h p x w η a hb hi.1 hn)
  · rfl

lemma bundle_zero {i b : Key x} (hm : ¬meeting x w ((L₀).block.Dc + 1) i b) (r n : ℕ) : B₀ r n i b = 0 := by
  refine sum_eq_zero fun t ht => sum_eq_zero fun _ _ => if_neg ?_
  rw [(mem_filter.mp ht).2]
  exact fun hh => hm hh.2

theorem slice_le (hx : OK (L₀).K ε p x) (hw : x.P.live w) {r : ℕ} {t : Root x}
    (ht : t ∈ roots x w r) (n : ℕ) :
    slice hd Q ε h p x w η a n t ≤ ∑ s ∈ range (Fintype.card x.V), U₀ n s t := by
  let T := candidates hd Q ε h p x w n t
  let f (b : Key x) (γ : Γ) := if incoming x t b γ.1.1.2 ∧ meeting x w ((L₀).block.Dc + 1) t.2.2 b then μ₀ γ else 0
  have hf (b : Key x) (γ : Γ) : 0 ≤ f b γ :=
    ite_nonneg (weight_nn hd Q ε h p x w η a γ) le_rfl
  change (∑ γ ∈ T, μ₀ γ) ≤
    ∑ s ∈ range (Fintype.card x.V), ∑ b ∈ keys x w s, ∑ γ ∈ T, f b γ
  simp_rw [sum_comm (s := keys x w _) (t := T)]
  rw [sum_comm]
  refine sum_le_sum fun γ hγ => ?_
  obtain ⟨s,hs,b,hb,hin,hm⟩ := trace hd Q ε h p x w hx hw ht (mem_filter.mp hγ).1
  refine le_trans ?_ (single_le_sum (f := fun s => ∑ b ∈ keys x w s, f b γ)
    (fun _ _ => sum_nonneg fun b _ => hf b γ) hs)
  refine le_trans ?_ (single_le_sum (f := fun b => f b γ) (fun b _ => hf b γ) hb)
  exact (if_pos ⟨hin,hm⟩).symm.le

/-- Pointwise over two fixed paths. This condition has no sum over
pivots, arm lengths or paths, and no score on the right. -/
def Completions (r n s : ℕ) (F : ℝ) : Prop :=
  ∀ i ∈ keys x w r, ∀ b ∈ keys x w s, meeting x w ((L₀).block.Dc + 1) i b →
    B₀ r n i b ≤ F * (nominal d r * nominal d s)

local notation "H₀" => (Completions hd Q ε h p x w η a)

/-- G1 at an incident endpoint bounds the mass at a single marked root. -/
theorem sup_share (hw : x.P.live w) {r n s : ℕ} {F : ℝ} (hF : 0 ≤ F) (hc : H₀ r n s F)
    {t : Root x} (ht : t ∈ roots x w r) :
    U₀ n s t ≤ F * nominal d r * inPrice d s := by
  have hsub : ∀ b ∈ keys x w s, P₀ n t b ≤
      if b ∈ inKeys x w s t.1 then F * nominal d r * nominal d s else 0 := by
    intro b hb
    split
    · have hh : P₀ n t b ≤ B₀ r n t.2.2 b := single_le_sum
        (f := fun t => P₀ n t b) (fun t _ => packet_nn hd Q ε h p x w η a n t b)
        (mem_filter.mpr ⟨ht,rfl⟩)
      by_cases hm : meeting x w ((L₀).block.Dc + 1) t.2.2 b
      · rw [mul_assoc]
        exact hh.trans (hc _ (root_key ht) _ hb hm)
      rw [bundle_zero hd Q ε h p x w η a hm] at hh
      exact hh.trans (mul_nonneg (mul_nonneg hF (nominal_nn _ _)) (nominal_nn _ _))
    · rename_i hbad
      exact (packet_zero hd Q ε h p x w η a hb hbad n).le
  refine (sum_le_sum hsub).trans ?_
  rw [← sum_filter,← mul_sum]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (in_column hd x w hw s t.1))
    (mul_nonneg hF (nominal_nn _ _))
  exact sum_le_sum_of_subset_of_nonneg (fun b hb => (mem_filter.mp hb).2)
    fun _ _ _ => nominal_nn _ _

/-- G3 charges the first moment of all the matches to the bare walk. -/
theorem total_share (hw : x.P.live w) {r n s : ℕ} {F : ℝ} (hF : 0 ≤ F) (hc : H₀ r n s F) :
    ∑ t ∈ roots x w r, U₀ n s t ≤ F * countPrice d ((L₀).block.Dc + 1) r s * graphZ x w := by
  have hkeys : ∀ t ∈ roots x w r, t.2.2 ∈ keys x w r := fun _ ht => root_key ht
  rw [← sum_fiberwise_of_maps_to (g := fun t : Root x => t.2.2) hkeys, mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pair_count hd x w hw ((L₀).block.Dc + 1) r s) hF)
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  unfold share
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun b hb => ?_
  split
  · exact hc i hi b hb (by assumption)
  · rename_i hbad
    rw [mul_zero]
    exact (bundle_zero hd Q ε h p x w η a hbad r n).le

theorem square_share (hw : x.P.live w) {r n s : ℕ} {F : ℝ} (hF : 0 ≤ F) (hc : H₀ r n s F) :
    ∑ t ∈ roots x w r, U₀ n s t ^ 2 ≤
      (F * nominal d r * inPrice d s) * (F * countPrice d ((L₀).block.Dc + 1) r s) * graphZ x w := by
  rw [mul_assoc _ (F * countPrice _ _ _ _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (total_share hd Q ε h p x w η a hw hF hc)
    (mul_nonneg (mul_nonneg hF (nominal_nn _ _)) (inPrice_nn _ _)))
  rw [mul_sum]
  refine sum_le_sum fun t ht => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_right (sup_share hd Q ε h p x w η a hw hF hc ht) (share_nn hd Q ε h p x w η a n s t)


def allocation (d n s : ℕ) := (1 / 2 : ℝ) ^ n * (slack d ^ s * (1 - slack d))

lemma allocation_nn (hd : 2 ≤ d) (n s : ℕ) : 0 ≤ allocation d n s :=
  mul_nonneg (by positivity) (mul_nonneg (pow_nonneg (Real.exp_pos _).le _)
    (sub_nonneg.mpr (slack_lt hd).le))

lemma allocation_sum (d n N : ℕ) :
    ∑ s ∈ range N, allocation d n s ≤ (1 / 2 : ℝ) ^ n := by
  unfold allocation
  rw [← mul_sum,← sum_mul,geom_sum_mul_neg]
  exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (pow_nonneg (Real.exp_pos _).le _))

def Fits (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε) (D r n s : ℕ) (F : ℝ) : Prop :=
  (F * nominal d r * inPrice d s) * (F * countPrice d D r s) ≤
    allocation d n s ^ 2 * budget hd ε h r

theorem arm_of_completions (hx : OK (L₀).K ε p x) (hw : x.P.live w) {r n : ℕ}
    (hc : ∀ s ∈ range (Fintype.card x.V),
      ∃ F : ℝ, 0 ≤ F ∧ H₀ r n s F ∧ Fits hd ε h ((L₀).block.Dc + 1) r n s F) :
    ArmSquare hd Q ε h p x w η a r n := by
  have hz := graphZ_nn hd x w
  have hB := mul_nonneg (budget_nn hd ε h r) hz
  have hs (s) (hs : s ∈ range (Fintype.card x.V)) :
      ∑ t ∈ roots x w r, U₀ n s t ^ 2 ≤ allocation d n s ^ 2 * (budget hd ε h r * graphZ x w) := by
    obtain ⟨F,hF,hc',hfit⟩ := hc s hs
    rw [← mul_assoc]
    exact (square_share hd Q ε h p x w η a hw hF hc').trans (mul_le_mul_of_nonneg_right hfit hz)
  refine le_trans ?_ ((combine _ _ (U₀ n) (allocation d n) hB (fun _ _ => allocation_nn hd n _) hs).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (sum_nonneg fun s _ => allocation_nn hd n s) (allocation_sum d n _) 2) hB))
  exact sum_le_sum fun t ht => pow_le_pow_left₀
    (sum_nonneg fun γ _ => weight_nn hd Q ε h p x w η a γ)
    (slice_le hd Q ε h p x w η a hx hw ht n) 2

end Marked

/-- No global graph cost in the outstanding count. Each test fixes a
pair of lengths, two paths and a degree before summing any completions. -/
def PairCompletions : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
  T2 hd ε h → T3 hd ε h →
  OK (plan hd Q ε h).K ε p x → (plan hd Q ε h).block.g < x.t → x.t < x.P.S.card →
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  2 * ((plan hd Q ε h).block.g + 1) ≤ (P3acx.space x w (plan hd Q ε h).block.g).card →
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ (a : D7.Cover (plan hd Q ε h) p x) (r : ℕ), r ∈ range (Fintype.card x.V) →
  ∀ n ∈ degrees hd Q ε h p x w, ∀ s ∈ range (Fintype.card x.V),
    ∃ F : ℝ, 0 ≤ F ∧ Completions hd Q ε h p x w η a r n s F ∧
      Fits hd ε h ((plan hd Q ε h).block.Dc+1) r n s F

theorem marked_of_pairs (hc : PairCompletions) : MarkedEstimates := by
  intro d m hd Q ε h p x h2 h3 hx hg hn w hw hm hs η hη a r hr n hdeg
  exact arm_of_completions hd Q ε h p x w η a hx hw
    (hc hd Q ε h p x h2 h3 hx hg hn w hw hm hs η hη a r hr n hdeg)

/-! ## A uniform sufficient price per degree

Absorb the polynomial in the G3 count before estimating completions.
This leaves an exponential allowance in *both* specified path lengths,
even if one leg is much longer than the other.
-/

def decay (d : ℕ) := Real.exp (-(SCGeom.gammaG1 CmT * Real.log d / 24))

lemma decay_pos (d : ℕ) : 0 < decay d := Real.exp_pos _

lemma decay_pow (d : ℕ) : decay d ^ 6 = slack d := by
  unfold decay slack
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma decay_lt (hd : 2 ≤ d) : decay d < 1 := by
  by_contra! hle
  have := one_le_pow₀ hle (n := 6)
  rw [decay_pow] at this
  exact (slack_lt hd).not_ge this

lemma poly_decay (hd : 2 ≤ d) (r s : ℕ) :
    (1 - decay d) * ((1 + (r : ℝ) + s) * decay d ^ (r+s)) ≤ 1 := by
  have hp := decay_pos d
  have hl := decay_lt hd
  have hn : 0 ≤ 1 - decay d := sub_nonneg.mpr hl.le
  calc
    _ = (∑ _ ∈ range (r+s+1), decay d ^ (r+s)) * (1 - decay d) := by
      rw [sum_const,nsmul_eq_mul,card_range]
      push_cast
      ring
    _ ≤ (∑ j ∈ range (r+s+1), decay d ^ j) * (1 - decay d) := by
      refine mul_le_mul_of_nonneg_right (sum_le_sum fun j hj => ?_) hn
      exact pow_le_pow_of_le_one hp.le hl.le (Nat.le_of_lt_succ (mem_range.mp hj))
    _ ≤ 1 := by rw [geom_sum_mul_neg]; exact sub_le_self _ (pow_nonneg hp.le _)

def pairCost (d D : ℕ) :=
  2 * SCGeom.CG1 d 2 (((d : ℝ)+1)/d) * (2 * g3C d D 2 2)

lemma pairCost_pos (hd : 2 ≤ d) (D : ℕ) : 0 < pairCost d D := by
  have : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  unfold pairCost SCGeom.CG1 g3C
  positivity

def credit (d D : ℕ) := Real.sqrt ((1 - slack d) ^ 3 * basePrice d / pairCost d D)

lemma credit_sq (hd : 2 ≤ d) (D : ℕ) :
    credit d D ^ 2 * pairCost d D = (1 - slack d) ^ 3 * basePrice d := by
  have hp := pairCost_pos hd D
  have hb := basePrice_pos hd
  have hh := sub_pos.mpr (slack_lt hd)
  unfold credit
  rw [Real.sq_sqrt (by positivity),div_mul_cancel₀ _ hp.ne']

lemma inPrice_eq (d s : ℕ) :
    inPrice d s = (2 * SCGeom.CG1 d 2 (((d : ℝ)+1)/d)) * (slack d ^ s) ^ 4 := by
  unfold inPrice
  rw [mul_assoc]
  congr 2
  unfold SCGeom.dneg slack
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

section Uniform
variable (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)

lemma scale_pos : 0 < scale hd ε h :=
  div_pos (D0.tube_pos hd ε h) (D0.activity hd ε h).choose_spec.1

def unitPrice (D : ℕ) :=
  min 1 (Real.sqrt (scale hd ε h * credit d D * (1 - decay d) ^ 2)) /
    (2 * D0.tube hd ε h)

lemma unitPrice_nn (D : ℕ) : 0 ≤ unitPrice hd ε h D := by
  have ht := D0.tube_pos hd ε h
  unfold unitPrice
  exact div_nonneg (le_min zero_le_one (Real.sqrt_nonneg _)) (by positivity)

def rate (D r n s : ℕ) :=
  (D0.tube hd ε h * unitPrice hd ε h D) ^ n * (decay d)⁻¹ ^ (r+s)

lemma rate_nn (D r n s : ℕ) : 0 ≤ rate hd ε h D r n s :=
  mul_nonneg (pow_nonneg (mul_nonneg (D0.tube_pos hd ε h).le
    (unitPrice_nn hd ε h D)) _) (pow_nonneg (inv_nonneg.mpr (decay_pos d).le) _)

lemma rate_poly (D r n s : ℕ) (hn : 2 ≤ n) :
    rate hd ε h D r n s * (1 + (r : ℝ) + s) ^ 2 * (decay d ^ (r+s)) ^ 3 ≤
      (1/2 : ℝ) ^ n * (scale hd ε h * credit d D) := by
  let A := scale hd ε h * credit d D
  let B := A * (1 - decay d) ^ 2
  let U := min 1 (Real.sqrt B)
  have hu : 0 ≤ U := le_min zero_le_one (Real.sqrt_nonneg _)
  have ha : 0 ≤ A := mul_nonneg (scale_pos hd ε h).le (Real.sqrt_nonneg _)
  have hb : 0 ≤ B := mul_nonneg ha (sq_nonneg _)
  have hpow : U ^ n ≤ B :=
    (pow_le_pow_of_le_one hu (min_le_left _ _) hn).trans
      ((pow_le_pow_left₀ hu (min_le_right _ _) 2).trans_eq (Real.sq_sqrt hb))
  have ht := D0.tube_pos hd ε h
  have hu' : D0.tube hd ε h * unitPrice hd ε h D = (1/2 : ℝ) * U := by
    change D0.tube hd ε h * (U / (2 * D0.tube hd ε h)) = _
    field_simp
  have hp := decay_pos d
  have hh := sub_nonneg.mpr (decay_lt hd).le
  calc
    _ = (1/2 : ℝ) ^ n * U ^ n * ((1 + (r : ℝ) + s) * decay d ^ (r+s)) ^ 2 := by
      unfold rate
      rw [hu', mul_pow, inv_pow]
      field_simp
    _ ≤ (1/2 : ℝ) ^ n * B * ((1 + (r : ℝ) + s) * decay d ^ (r+s)) ^ 2 := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity)) (sq_nonneg _)
    _ = ((1/2 : ℝ) ^ n * A) *
        ((1 - decay d) * ((1 + (r : ℝ) + s) * decay d ^ (r+s))) ^ 2 := by unfold B; ring
    _ ≤ _ := mul_le_of_le_one_right (mul_nonneg (by positivity) ha)
      (pow_le_one₀ (by positivity) (poly_decay hd r s))

theorem rate_fits (D r n s : ℕ) (hn : 2 ≤ n) :
    Fits hd ε h D r n s (rate hd ε h D r n s) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hsl : 0 < slack d := Real.exp_pos _
  have hp := decay_pos d
  have hf := rate_nn hd ε h D r n s
  have hlt := slack_lt hd
  have hc := pairCost_pos hd D
  have hm := pow_le_pow_left₀ (by positivity) (rate_poly hd ε h D r n s hn) 2
  have he : ((decay d ^ (r+s)) ^ 3) ^ 2 = slack d ^ r * slack d ^ s := by
    rw [← pow_mul]
    change (decay d ^ (r+s)) ^ 6 = _
    rw [← pow_mul, Nat.mul_comm (r+s), pow_mul, decay_pow, pow_add]
  simp only [mul_pow,he] at hm
  have hh := mul_le_mul_of_nonneg_right hm
    (mul_nonneg hc.le (pow_nonneg hsl.le s))
  unfold Fits budget
  rw [← mul_div_assoc, le_div_iff₀ (by positivity),inPrice_eq]
  calc
    _ = (rate hd ε h D r n s ^ 2 * ((1 + (r : ℝ) + s) ^ 2) ^ 2 *
          (slack d ^ r * slack d ^ s)) * (pairCost d D * slack d ^ s) * slack d ^ s * slack d ^ s := by
      unfold countPrice pairCost nominal
      rw [mul_pow (slack d),inv_pow]
      field_simp
    _ ≤ _ := by
      refine (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hsl.le hlt.le)).trans ?_
      refine (mul_le_mul_of_nonneg_right hh (pow_nonneg hsl.le s)).trans_eq ?_
      unfold allocation
      have hcr := credit_sq hd D
      linear_combination ((1 / 2 : ℝ) ^ n) ^ 2 * scale hd ε h ^ 2 * (slack d ^ s) ^ 2 * hcr

end Uniform

section Unscaled
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t)
    (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
local notation "L₀" => (plan hd Q ε h)
local notation "τ₀" => (D0.tube hd ε h)

/-- The normalized sum for a single pair. No input monomial or
relaxed geometric test appears in the summand. -/
def rawBundle (r n : ℕ) (i b : Key x) :=
  ∑ t ∈ (roots x w r).filter (fun t => t.2.2 = i),
    ∑ γ ∈ (candidates hd Q ε h p x w n t).filter (fun γ => incoming x t b γ.1.1.2),
      coeff hd Q ε h p x w η a γ

lemma bundle_eq (r n : ℕ) {i b : Key x}
    (hm : meeting x w ((L₀).block.Dc+1) i b) :
    bundle hd Q ε h p x w η a r n i b = τ₀ ^ n * rawBundle hd Q ε h p x w η a r n i b := by
  unfold bundle rawBundle
  rw [mul_sum]
  refine sum_congr rfl fun t ht => ?_
  rw [sum_filter,mul_sum]
  refine sum_congr rfl fun γ hγ => ?_
  simp only [(mem_filter.mp ht).2, hm, and_true, weight, (mem_filter.mp hγ).2, mul_ite, mul_zero]

def RawEstimate (r n s : ℕ) : Prop :=
  ∀ i ∈ keys x w r, ∀ b ∈ keys x w s, meeting x w ((L₀).block.Dc+1) i b →
    rawBundle hd Q ε h p x w η a r n i b ≤
      unitPrice hd ε h ((L₀).block.Dc+1) ^ n * ((d : ℝ)⁻¹ / decay d) ^ (r+s)

theorem completions_of_raw {r n s : ℕ} (hc : RawEstimate hd Q ε h p x w η a r n s) :
    Completions hd Q ε h p x w η a r n s (rate hd ε h ((L₀).block.Dc+1) r n s) := by
  intro i hi b hb hm
  rw [bundle_eq hd Q ε h p x w η a r n hm]
  refine (mul_le_mul_of_nonneg_left (hc i hi b hb hm) (pow_nonneg (D0.tube_pos hd ε h).le _)).trans_eq ?_
  unfold rate nominal
  rw [div_eq_mul_inv,mul_pow, mul_pow τ₀, pow_add ((d : ℝ)⁻¹)]
  ring

end Unscaled

/-- All remaining estimates are at fixed paths with a constant independent of
lengths and the graph. Only degrees at least two occur. -/
def RawPairs : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
  T2 hd ε h → T3 hd ε h →
  OK (plan hd Q ε h).K ε p x → (plan hd Q ε h).block.g < x.t → x.t < x.P.S.card →
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  2 * ((plan hd Q ε h).block.g + 1) ≤ (P3acx.space x w (plan hd Q ε h).block.g).card →
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ (a : D7.Cover (plan hd Q ε h) p x) (r : ℕ), r ∈ range (Fintype.card x.V) →
  ∀ n ∈ degrees hd Q ε h p x w, ∀ s ∈ range (Fintype.card x.V),
    RawEstimate hd Q ε h p x w η a r n s

theorem pairs_of_raw (hc : RawPairs) : PairCompletions := by
  intro d m hd Q ε h p x h2 h3 hx hg hn w hw hm hs η hη a r hr n hdeg s hlen
  exact ⟨_,rate_nn hd ε h _ r n s,completions_of_raw hd Q ε h p x w η a
    (hc hd Q ε h p x h2 h3 hx hg hn w hw hm hs η hη a r hr n hdeg s hlen),
    rate_fits hd ε h _ r n s (mem_filter.mp hdeg).2⟩

/-! ## Acyclic graphs and empty fibers -/

open private GeomG2.N.natRoute_bbList_eq_bbSeg from CritFPTAS.GeomG2N_first_simple
open private SCShort.bbSeg_spec from CritFPTAS.SCShortN_witness_cap

section Forest

variable {x : Instc d} {w : Word d x.t}

lemma no_route (hw : x.P.live w) (hac : x.P.GS.IsAcyclic) {D i j : ℕ}
    {A B : List x.V} (h : G3Un (P2cx.backbone x w) D i j A B) : False := by
  let _ : DecidableRel (P2cx.backbone x w).G.Adj := x.P.instDecidableRelAdjGS
  have hj : j ≤ x.t := h.2.1
  have hi := h.1.le.trans hj
  obtain ⟨_,_,_,π,_,_,_,hπ,_⟩ := SC.Hrel.N.g3Un_counted (P2cx.backbone x w) h
  obtain ⟨_,_,u,v,hu,hv,hm⟩ := hπ
  have he : D6.vertex x w i = u :=
    Option.some.inj ((bb_getElem? (P2cx.backbone x w) hi).symm.trans hu)
  have he' : D6.vertex x w j = v :=
    Option.some.inj ((bb_getElem? (P2cx.backbone x w) hj).symm.trans hv)
  subst u v
  obtain ⟨hp,_,hne⟩ := mem_filter.mp hm
  change π ≠ SCPathCount.natRoute (SCLevels.bbList (D6.vertex x w) x.t) (i,none) (j,none) at hne
  rw [GeomG2.N.natRoute_bbList_eq_bbSeg _ _ _ _ hi hj] at hne
  obtain ⟨ha,hb,hnd,hch⟩ := Walks.mem_pl.mp hp
  obtain ⟨hwk,hnd',ha',hb',_⟩ := SCShort.bbSeg_spec x.P.GS (P22.K.A2.CX.backbone hw) hi hj
  exact hne (GeomG2.list_eq_of_acyclic_induce (hac.induce Set.univ) hnd hch ha hb hnd'
    hwk.2 ha' hb' (fun _ _ => Set.mem_univ _) (fun _ _ => Set.mem_univ _))

lemma no_meeting (hw : x.P.live w) (hac : x.P.GS.IsAcyclic) {D : ℕ} {i b : Key x}
    (h : meeting x w D i b) : False :=
  h.elim (no_route hw hac) (no_route hw hac)

end Forest

section Local
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t)
    (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
local notation "L₀" => (plan hd Q ε h)
local notation "Γ" => (OptComp hd Q ε h p x w)
local notation "δ₀" => (δK hd ε h)

theorem dart_zero_forest (hx : OK (L₀).K ε p x) (hw : x.P.live w) (hac : x.P.GS.IsAcyclic)
    (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m)
    (hu : ∀ j, ‖u j‖ ≤ (L₀).K.ρu) (hz : ‖z‖ ≤ Real.exp (L₀).K.ν) :
    dartQS hd Q ε h p x w η a u z v θ δ₀ = 0 := by
  refine le_antisymm ?_ (sum_nonneg fun _ _ => sq_nonneg _)
  apply le_of_mul_le_mul_left _ (basePrice_pos hd)
  rw [mul_zero]
  refine (hub_load hd Q ε h p x w η a u z v θ hx hw hu hz).trans_eq ?_
  refine sum_eq_zero fun r _ => mul_eq_zero_of_right _ (sum_eq_zero fun t ht => ?_)
  have he : passing hd Q ε h p x w t = ∅ := by
    refine eq_empty_of_forall_notMem fun γ hγ => ?_
    obtain ⟨_,_,_,_,_,hm⟩ := trace hd Q ε h p x w hx hw ht hγ
    exact no_meeting hw hac hm
  simp [mass,he]

end Local

end DartCX

theorem p3dartS_of_pairs_cx (hc : DartCX.PairCompletions) : P3dartS :=
  p3dartS_of_marked_cx (DartCX.marked_of_pairs hc)

theorem p3dartS_of_raw_cx (hc : DartCX.RawPairs) : P3dartS :=
  p3dartS_of_pairs_cx (DartCX.pairs_of_raw hc)

theorem p3aDS_of_pairs_cx (ht : P3aDSt) (hc : DartCX.PairCompletions) : P16K2S.P3aDS :=
  p3aDS_of_parts ht (p3dartS_of_pairs_cx hc)

end CritFPTAS.CA1V2J.P16.P16K2Skeptic
end
