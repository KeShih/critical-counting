import CritFPTAS.CA1V2_P16K_P2_Local

/-!
# Combining signed weights before applying the dart bound

The peeling equation uses the component only via its footprint, its darts,
and its complex weight. Components with the same footprint and darts can
therefore be summed first. An extra key keeps distinct monomials separate.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K.P2cx.Group
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words Predict P16
open altAgy.DartHardCore Classical

variable {ι D Ω K : Type} [DecidableEq ι] [DecidableEq D] [DecidableEq K]

set_option maxHeartbeats 500000

abbrev Index (ι D K : Type) := Finset ι × Finset D × K

def index (F : Ω → Finset ι) (Q : Ω → Finset D) (k : Ω → K) (γ : Ω) : Index ι D K :=
  (F γ, Q γ, k γ)

lemma fibers {α : Type} [DecidableEq α] {M : Type} [AddCommMonoid M]
    (P : Finset Ω) (I : Ω → α) (r : α → Prop) [DecidablePred r] (f : Ω → M) :
    ∑ j ∈ (P.image I).filter r, ∑ γ ∈ P.filter (fun γ => I γ = j), f γ =
      ∑ γ ∈ P.filter (fun γ => r (I γ)), f γ := by
  have hm : ∀ γ ∈ P.filter (fun γ => r (I γ)), I γ ∈ (P.image I).filter r := by
    intro γ hγ
    obtain ⟨hP, hr⟩ := mem_filter.mp hγ
    exact mem_filter.mpr ⟨mem_image_of_mem I hP, hr⟩
  rw [← sum_fiberwise_of_maps_to hm f]
  refine sum_congr rfl fun j hj => ?_
  have hr := (mem_filter.mp hj).2
  congr 1
  ext γ
  simp only [mem_filter]
  constructor
  · rintro ⟨hγ, h⟩
    exact ⟨⟨hγ, h.symm ▸ hr⟩, h⟩
  · exact fun h => ⟨h.1.1, h.2⟩

def collect (G : DartGas ι D Ω) (k : Ω → K) : DartGas ι D (Index ι D K) where
  Z := G.Z
  hZ := G.hZ
  Zavoid := G.Zavoid
  hZavoid_empty := G.hZavoid_empty
  P := G.P.image (index G.F G.Q k)
  F := Prod.fst
  hF := by
    intro j hj
    obtain ⟨γ, hγ, rfl⟩ := mem_image.mp hj
    exact G.hF γ hγ
  Q := fun j => j.2.1
  w := fun j => ∑ γ ∈ G.P.filter (fun γ => index G.F G.Q k γ = j), G.w γ
  peel := by
    intro B q hq U
    rw [G.peel B q hq U]
    congr 1
    let I := index G.F G.Q k
    let r (j : Index ι D K) := q ∈ j.2.1 ∧ Disjoint j.2.1 (B.erase q) ∧ j.1 ⊆ U
    let f (γ : Ω) := G.w γ * G.Zavoid (B.erase q ∪ G.Q γ) (U \ G.F γ)
    refine (fibers G.P I r f).symm.trans ?_
    refine sum_congr rfl fun j _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun γ hγ => ?_
    have hj : index G.F G.Q k γ = j := (mem_filter.mp hγ).2
    subst j
    rfl

def price (P : Finset Ω) (F : Ω → Finset ι) (Q : Ω → Finset D) (k : Ω → K)
    (b : Ω → ℂ) (R : K → ℝ) (δ : ℝ) (q : D) : ℝ :=
  ∑ j ∈ (P.image (index F Q k)).filter (fun j => q ∈ j.2.1),
    ‖∑ γ ∈ P.filter (fun γ => index F Q k γ = j), b γ‖ * R j.2.2 *
      Real.exp (δ * j.1.card) * 2 ^ j.2.1.card

theorem price_le (P : Finset Ω) (F : Ω → Finset ι) (Q : Ω → Finset D) (k : Ω → K)
    (b : Ω → ℂ) (R : K → ℝ) (hR : ∀ j, 0 ≤ R j) (δ : ℝ) (q : D) :
    price P F Q k b R δ q ≤
      ∑ γ ∈ P.filter (fun γ => q ∈ Q γ),
        ‖b γ‖ * R (k γ) * Real.exp (δ * (F γ).card) * 2 ^ (Q γ).card := by
  let f (γ : Ω) := ‖b γ‖ * R (k γ) * Real.exp (δ * (F γ).card) * 2 ^ (Q γ).card
  refine le_trans ?_ (fibers P (index F Q k) (fun j => q ∈ j.2.1) f).le
  unfold price
  refine sum_le_sum fun j _ => ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (hR j.2.2)) (Real.exp_pos _).le)
    (by positivity)).trans_eq ?_
  rw [sum_mul, sum_mul, sum_mul]
  refine sum_congr rfl fun γ hγ => ?_
  have hj : index F Q k γ = j := (mem_filter.mp hγ).2
  subst j
  rfl

theorem cost_le [Fintype ι] (G : DartGas ι D Ω) (k : Ω → K) (b : Ω → ℂ)
    (c : K → ℂ) (R : K → ℝ) (hc : ∀ j, ‖c j‖ ≤ R j) (hw : ∀ γ, G.w γ = b γ * c (k γ))
    (δ : ℝ) (hp : ∀ q, price G.P G.F G.Q k b R δ q ≤ 1) (B : Finset D) :
    Connected.cost G.Z (G.Zavoid B) δ ≤ 2 ^ B.card := by
  have ht : (1 : ℝ) + 1 = 2 := by norm_num
  rw [← ht]
  refine cost_Zavoid_le (collect G k) zero_le_one ?_ B
  intro q
  rw [ht]
  refine le_trans ?_ (hp q)
  unfold price
  refine sum_le_sum fun j _ => ?_
  have he : (collect G k).w j =
      (∑ γ ∈ G.P.filter (fun γ => index G.F G.Q k γ = j), b γ) * c j.2.2 := by
    rw [sum_mul]
    refine sum_congr rfl fun γ hγ => ?_
    have hj : index G.F G.Q k γ = j := (mem_filter.mp hγ).2
    subst j
    exact hw γ
  rw [he, norm_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hc _) (norm_nonneg _)) (Real.exp_pos _).le) (by positivity)

end CritFPTAS.CA1V2J.P16.P16K.P2cx.Group
