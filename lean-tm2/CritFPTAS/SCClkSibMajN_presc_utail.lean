import CritFPTAS.SCClkSibMajDefs
import CritFPTAS.scclkrowsN_intW_sq_le
import CritFPTAS.scclkrowsN_covpoint
import CritFPTAS.Walks

/-!
# SIB-MAJ node `presc_utail` (PRESC-U-TAIL)

Proves `PrescUTailStmt d` (`SCClkSibMajDefs.lean:1743`, frozen in `SCClkSibMajNodes.lean:42`):
clocks.md §6.1 (C20)–(C21), prescribed.tex (uvtails) and Lemma `treesigndrift` (tree tails).
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCClkSib
namespace SM
namespace N

open Finset SimpleGraph SCClkRows SCClkRows.NP

/-! ## §1. Restriction, activities, and `BallTree` path uniqueness -/

section graph

variable {V : Type} [Fintype V] [DecidableEq V]

private def utailB (T : Finset V) (b : V → ℝ) : V → ℝ := fun v => if v ∈ T then b v else 0

private lemma utail_restr_degree_le (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V)
    (v : V) : (restr G T).degree v ≤ G.degree v := by
  classical
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine card_le_card fun u hu => ?_
  rw [mem_neighborFinset] at hu ⊢
  exact hu.1

private lemma utail_indepSets_restr (G : SimpleGraph V) [DecidableRel G.Adj] {T K : Finset V}
    (hKT : K ⊆ T) : indepSets (restr G T) K = indepSets G K := by
  ext J
  rw [SCGen.op_mem_indepSets, SCGen.op_mem_indepSets]
  constructor
  · rintro ⟨hJK, hI⟩
    exact ⟨hJK, fun u hu v hv huv => hI u hu v hv ⟨huv, hKT (hJK hu), hKT (hJK hv)⟩⟩
  · rintro ⟨hJK, hI⟩
    exact ⟨hJK, fun u hu v hv h => hI u hu v hv h.1⟩

private lemma utail_Zf_congr (G : SimpleGraph V) [DecidableRel G.Adj] {a₁ a₂ : V → ℝ}
    {T K : Finset V} (hKT : K ⊆ T) (ha : ∀ v ∈ T, a₁ v = a₂ v) :
    SCGen.Zf G a₁ K = SCGen.Zf G a₂ K := by
  unfold SCGen.Zf
  refine Finset.sum_congr rfl fun J hJ => Finset.prod_congr rfl fun v hv => ?_
  exact ha v (hKT ((SCGen.op_mem_indepSets.1 hJ).1 hv))

private lemma utail_occf_congr (G : SimpleGraph V) [DecidableRel G.Adj] {a₁ a₂ : V → ℝ}
    {T K : Finset V} (hKT : K ⊆ T) (ha : ∀ v ∈ T, a₁ v = a₂ v) (x : V) :
    SCGen.occf G a₁ K x = SCGen.occf G a₂ K x := by
  unfold SCGen.occf
  rw [utail_Zf_congr G hKT ha]
  congr 1
  refine Finset.sum_congr rfl fun J hJ => Finset.prod_congr rfl fun v hv => ?_
  exact ha v (hKT ((SCGen.op_mem_indepSets.1 (mem_filter.1 hJ).1).1 hv))

private lemma utail_occ2f_congr (G : SimpleGraph V) [DecidableRel G.Adj] {a₁ a₂ : V → ℝ}
    {T K : Finset V} (hKT : K ⊆ T) (ha : ∀ v ∈ T, a₁ v = a₂ v) (x z : V) :
    SCGen.occ2f G a₁ K x z = SCGen.occ2f G a₂ K x z := by
  unfold SCGen.occ2f
  rw [utail_Zf_congr G hKT ha]
  congr 1
  refine Finset.sum_congr rfl fun J hJ => Finset.prod_congr rfl fun v hv => ?_
  exact ha v (hKT ((SCGen.op_mem_indepSets.1 (mem_filter.1 hJ).1).1 hv))

private lemma utail_covf_congr (G : SimpleGraph V) [DecidableRel G.Adj] {a₁ a₂ : V → ℝ}
    {T K : Finset V} (hKT : K ⊆ T) (ha : ∀ v ∈ T, a₁ v = a₂ v) (x z : V) :
    SCGen.covf G a₁ K x z = SCGen.covf G a₂ K x z := by
  unfold SCGen.covf
  rw [utail_occ2f_congr G hKT ha, utail_occf_congr G hKT ha, utail_occf_congr G hKT ha]

private lemma utail_Zf_restr (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → ℝ) {T K : Finset V}
    (hKT : K ⊆ T) : SCGen.Zf (restr G T) a K = SCGen.Zf G a K := by
  simp only [SCGen.Zf, utail_indepSets_restr G hKT]

private lemma utail_occf_restr (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → ℝ)
    {T K : Finset V} (hKT : K ⊆ T) (v : V) :
    SCGen.occf (restr G T) a K v = SCGen.occf G a K v := by
  simp only [SCGen.occf, utail_indepSets_restr G hKT, utail_Zf_restr G a hKT]

private lemma utail_occ2f_restr (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → ℝ)
    {T K : Finset V} (hKT : K ⊆ T) (x z : V) :
    SCGen.occ2f (restr G T) a K x z = SCGen.occ2f G a K x z := by
  simp only [SCGen.occ2f, utail_indepSets_restr G hKT, utail_Zf_restr G a hKT]

private lemma utail_covf_restr (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → ℝ)
    {T K : Finset V} (hKT : K ⊆ T) (x z : V) :
    SCGen.covf (restr G T) a K x z = SCGen.covf G a K x z := by
  simp only [SCGen.covf, utail_occ2f_restr G a hKT, utail_occf_restr G a hKT]

private lemma utail_presK_subset (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V)
    (b : V → ℝ) (ε : ℝ) (L : PresList V) (n : ℕ) (A : Finset V) :
    presK (presM G T b ε) L n A ⊆ T := by
  have hav : (presM G T b ε).avail A ⊆ T := fun u hu => (SCClock.ClockData.mem_avail.1 hu).1
  unfold presK
  cases L.u n with
  | none => exact hav
  | some y => exact (erase_subset y _).trans hav

private lemma utail_actK_eq_on_T (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V)
    (b : V → ℝ) {ε : ℝ} (hε1 : ε < 1) (k : ℕ) :
    ∀ v ∈ T, (presM G T b ε).actK k v = bDisc (utailB T b) (SCClock.gridT ε k) v := by
  intro v hv
  rw [SCClock.ClockData.actK_eq_exp hε1]
  simp only [presM, bDisc, rdA, utailB, if_pos hv]

private lemma utail_gridT_nonneg {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (k : ℕ) :
    0 ≤ SCClock.gridT ε k :=
  (mul_nonneg (Nat.cast_nonneg k) hε0.le).trans (SCClock.gridT_bounds hε1 k).1

private lemma utail_b_bounds {d : ℕ} (hd : 2 ≤ d) (T : Finset V) (b : V → ℝ)
    (hb : ∀ x ∈ T, 0 < b x ∧ b x ≤ lamc d) (v : V) :
    0 ≤ utailB T b v ∧ utailB T b v ≤ lamc d := by
  unfold utailB
  split_ifs with hv
  · exact ⟨(hb v hv).1.le, (hb v hv).2⟩
  · exact ⟨le_rfl, (lamc_pos hd).le⟩

private lemma utail_edist_le_of_mem_support {H : SimpleGraph V} {x z u : V} (p : H.Walk x z)
    (hu : u ∈ p.support) : H.edist x u ≤ (p.length : ℕ∞) := by
  classical
  calc H.edist x u ≤ ((p.takeUntil u hu).length : ℕ∞) := H.edist_le (p.takeUntil u hu)
    _ ≤ (p.length : ℕ∞) := by exact_mod_cast p.length_takeUntil_le_length hu

private lemma utail_path_unique_of_ballTree {H : SimpleGraph V} {x z : V} {ρ : ℕ}
    (hBT : BallTree H x ρ) {p q : H.Path x z} (hp : p.1.length ≤ ρ) (hq : q.1.length ≤ ρ) :
    p = q := by
  by_contra hne
  have hne' : p.1 ≠ q.1 := fun h => hne (Subtype.ext h)
  obtain ⟨w, -, -, c, hc, hsub⟩ := p.2.exists_isCycle_sublist_of_ne q.2 hne'
  obtain ⟨u, hu, hgt⟩ := hBT w c hc
  have hmem := hsub.subset hu
  rw [List.mem_append] at hmem
  rcases hmem with hup | huq
  · have hle : H.edist x u ≤ (ρ : ℕ∞) :=
      (utail_edist_le_of_mem_support p.1 hup).trans (by exact_mod_cast hp)
    exact not_lt_of_ge hle hgt
  · have huq' : u ∈ q.1.support := List.mem_reverse.1 (List.mem_of_mem_tail huq)
    have hle : H.edist x u ≤ (ρ : ℕ∞) :=
      (utail_edist_le_of_mem_support q.1 huq').trans (by exact_mod_cast hq)
    exact not_lt_of_ge hle hgt

private lemma utail_ballTree_mono {H : SimpleGraph V} {x : V} {ρ₁ ρ₂ : ℕ} (h : ρ₁ ≤ ρ₂)
    (hBT : BallTree H x ρ₂) : BallTree H x ρ₁ := by
  intro y c hc
  obtain ⟨w, hw, hgt⟩ := hBT y c hc
  exact ⟨w, hw, lt_of_le_of_lt (by exact_mod_cast h) hgt⟩

private lemma utail_ballTree_of_acyclic {H : SimpleGraph V}
    (hacyc : ∀ (y : V) (c : H.Walk y y), ¬ c.IsCycle) (x : V) (ρ : ℕ) : BallTree H x ρ :=
  fun y c hc => absurd hc (hacyc y c)

private lemma utail_greenLen_le_of_ballTree (H : SimpleGraph V) [DecidableRel H.Adj] (d : ℕ)
    {x : V} {ρ l : ℕ} (hBT : BallTree H x ρ) (hl : l ≤ ρ) (z : V) :
    Walks.greenLen H d l x z ≤ ((d : ℝ)⁻¹) ^ l := by
  unfold Walks.greenLen
  have hcard : ((univ : Finset (H.Path x z)).filter (fun p => p.1.length = l)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro p hp q hq
    simp only [mem_filter, mem_univ, true_and] at hp hq
    exact utail_path_unique_of_ballTree hBT (hp.le.trans hl) (hq.le.trans hl)
  have hval : ∑ p ∈ (univ : Finset (H.Path x z)).filter (fun p => p.1.length = l),
      ((d : ℝ)⁻¹) ^ p.1.length =
      (((univ : Finset (H.Path x z)).filter (fun p => p.1.length = l)).card : ℝ) *
        ((d : ℝ)⁻¹) ^ l := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [mem_filter, mem_univ, true_and] at hp
    rw [hp]
  rw [hval]
  calc (((univ : Finset (H.Path x z)).filter (fun p => p.1.length = l)).card : ℝ) *
        ((d : ℝ)⁻¹) ^ l
      ≤ (1 : ℝ) * ((d : ℝ)⁻¹) ^ l :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = ((d : ℝ)⁻¹) ^ l := one_mul _

private lemma utail_opaths_card_le_one {H : SimpleGraph V} [DecidableRel H.Adj] {d : ℕ}
    (hd : 2 ≤ d) {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord)
    {x : V} {ρ l : ℕ} (hBT : BallTree H x ρ) (hl : l ≤ ρ) (R : Finset V) (z : V) :
    ((SCGen.opaths ord R x z).filter (fun Γ => Γ.length = l)).length ≤ 1 := by
  have hcnt := intW_sq_le_count (G := H) (d := d) hord (R.card + 1) R x z l
  have hgl := utail_greenLen_le_of_ballTree H d hBT hl z
  have hpos : (0 : ℝ) < ((d : ℝ)⁻¹) ^ l := by
    have : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    positivity
  have hle : (((SCGen.opaths ord R x z).filter (fun Γ => Γ.length = l)).length : ℝ) ≤ 1 := by
    have hmul : ((d : ℝ)⁻¹) ^ l *
        (((SCGen.opaths ord R x z).filter (fun Γ => Γ.length = l)).length : ℝ) ≤
        ((d : ℝ)⁻¹) ^ l * 1 := by
      rw [mul_one]; exact hcnt.trans hgl
    exact le_of_mul_le_mul_left hmul hpos
  exact_mod_cast hle

private lemma utail_edist_le_of_chain {H : SimpleGraph V} :
    ∀ (l : List V) (x z : V), l.head? = some x → l.getLast? = some z → l.IsChain H.Adj →
      H.edist x z ≤ ((l.length - 1 : ℕ) : ℕ∞)
  | [], _, _, hx, _, _ => by simp at hx
  | [a], x, z, hx, hz, _ => by
    simp only [List.head?_cons, Option.some.injEq] at hx
    simp only [List.getLast?_singleton, Option.some.injEq] at hz
    subst hx; subst hz; simp
  | a :: b :: t, x, z, hx, hz, hch => by
    simp only [List.head?_cons, Option.some.injEq] at hx; subst hx
    rw [List.isChain_cons_cons] at hch
    have hz' : (b :: t).getLast? = some z := by simpa [List.getLast?_cons_cons] using hz
    have ih := utail_edist_le_of_chain (b :: t) b z rfl hz' hch.2
    have h1 : H.edist a b ≤ 1 := by
      have := H.edist_le hch.1.toWalk; simpa using this
    calc H.edist a z ≤ H.edist a b + H.edist b z := H.edist_triangle
      _ ≤ (1 : ℕ∞) + (((b :: t).length - 1 : ℕ) : ℕ∞) := add_le_add h1 ih
      _ = (((a :: b :: t).length - 1 : ℕ) : ℕ∞) := by
        norm_cast; simp; omega

private lemma utail_opath_props {H : SimpleGraph V} [DecidableRel H.Adj]
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord)
    {R : Finset V} {x z : V} {Γ : List (Finset V × V)} (hΓ : Γ ∈ SCGen.opaths ord R x z) :
    H.edist x z ≤ (Γ.length : ℕ∞) ∧ Γ.length < Fintype.card V := by
  obtain ⟨-, hnd, hch, hlast⟩ := intW_sq_le_path_props hord z (R.card + 1) R x Γ hΓ
  have hed := utail_edist_le_of_chain (x :: Γ.map Prod.snd) x z rfl hlast hch
  simp only [List.length_cons, List.length_map, Nat.add_sub_cancel] at hed
  have hlen : (x :: Γ.map Prod.snd).length ≤ Fintype.card V := hnd.length_le_card
  simp only [List.length_cons, List.length_map] at hlen
  exact ⟨hed, by omega⟩

/-- Split simple paths of length `≥ r` at step `r`: `G_{[r,∞)}(x,z) ≤ Σ_y G_r(x,y) G(y,z)`. -/
private lemma utail_greenTail_le_sum_mul (H : SimpleGraph V) [DecidableRel H.Adj] (d r : ℕ)
    (x z : V) :
    Walks.greenTail H d r x z ≤ ∑ y, Walks.greenLen H d r x y * Walks.greenFn H d y z := by
  set w : ℕ → ℝ := fun n => ((d : ℝ)⁻¹) ^ n with hw
  have hw0 : ∀ n, 0 ≤ w n := fun n => pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _
  set s : Finset (H.Path x z) := (univ : Finset (H.Path x z)).filter (fun p => r ≤ p.1.length)
  set φ : H.Path x z → Σ y : V, H.Path x y × H.Path y z :=
    fun p => ⟨p.1.getVert r, ⟨p.1.take r, p.2.take r⟩, ⟨p.1.drop r, p.2.drop r⟩⟩
  set join : (Σ y : V, H.Path x y × H.Path y z) → H.Walk x z :=
    fun q => q.2.1.1.append q.2.2.1
  set t : Finset (Σ y : V, H.Path x y × H.Path y z) :=
    (univ : Finset (Σ y : V, H.Path x y × H.Path y z)).filter (fun q => q.2.1.1.length = r)
  set W : (Σ y : V, H.Path x y × H.Path y z) → ℝ :=
    fun q => w q.2.1.1.length * w q.2.2.1.length
  have hinj : Set.InjOn φ s := by
    intro p₁ _ p₂ _ h
    have hjoin : join (φ p₁) = join (φ p₂) := by rw [h]
    simp only [join, φ, Walk.append_take_drop_eq] at hjoin
    exact Subtype.ext hjoin
  have hmaps : s.image φ ⊆ t := by
    intro q hq
    rw [mem_image] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    simp only [s, mem_filter, mem_univ, true_and] at hp
    simp only [t, φ, mem_filter, mem_univ, true_and, Walk.take_length]
    exact Nat.min_eq_left hp
  have hval : ∀ p ∈ s, W (φ p) = w p.1.length := by
    intro p hp
    simp only [s, mem_filter, mem_univ, true_and] at hp
    simp only [W, φ, Walk.take_length, Walk.drop_length, hw]
    rw [← pow_add]
    congr 1
    omega
  have hRHS : ∑ q ∈ t, W q = ∑ y, Walks.greenLen H d r x y * Walks.greenFn H d y z := by
    rw [Finset.sum_filter, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Fintype.sum_prod_type]
    unfold Walks.greenLen Walks.greenFn
    rw [Finset.sum_filter, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p₂ _ => ?_
    split_ifs <;> simp [W, hw]
  calc Walks.greenTail H d r x z = ∑ p ∈ s, w p.1.length := rfl
    _ = ∑ p ∈ s, W (φ p) := Finset.sum_congr rfl fun p hp => (hval p hp).symm
    _ = ∑ q ∈ s.image φ, W q := (Finset.sum_image hinj).symm
    _ ≤ ∑ q ∈ t, W q :=
      Finset.sum_le_sum_of_subset_of_nonneg hmaps fun q _ _ => mul_nonneg (hw0 _) (hw0 _)
    _ = ∑ y, Walks.greenLen H d r x y * Walks.greenFn H d y z := hRHS

/-- In a tree ball of radius `ρ ≥ 2m`, `G_l(x,z) ≤ √(2B) d^{-m}` for all `l ≥ 2m`. -/
private lemma utail_greenLen_long_le (H : SimpleGraph V) [DecidableRel H.Adj] {d : ℕ} (hd : 2 ≤ d)
    (hdeg : ∀ v, H.degree v ≤ d + 1) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ u, ∑ y, Walks.greenFn H d u y ^ 2 ≤ B) {x : V} {ρ m l : ℕ}
    (hBT : BallTree H x ρ) (hm : 2 * m ≤ ρ) (hl : 2 * m ≤ l) (z : V) :
    Walks.greenLen H d l x z ≤ Real.sqrt (2 * B) * ((d : ℝ)⁻¹) ^ m := by
  have hgl_le : Walks.greenLen H d l x z ≤ Walks.greenTail H d (2 * m) x z := by
    unfold Walks.greenLen Walks.greenTail
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun _ _ _ => by positivity
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    omega
  have hsplit := utail_greenTail_le_sum_mul H d (2 * m) x z
  have hsym : ∑ y, Walks.greenLen H d (2 * m) x y * Walks.greenFn H d y z =
      ∑ y, Walks.greenLen H d (2 * m) x y * Walks.greenFn H d z y :=
    Finset.sum_congr rfl fun y _ => by rw [Walks.greenFn_symm]
  have hrow_sq : ∑ y, Walks.greenLen H d (2 * m) x y ^ 2 ≤ 2 * ((d : ℝ)⁻¹) ^ (2 * m) := by
    calc ∑ y, Walks.greenLen H d (2 * m) x y ^ 2
        ≤ ∑ y, ((d : ℝ)⁻¹) ^ (2 * m) * Walks.greenLen H d (2 * m) x y := by
          refine Finset.sum_le_sum fun y _ => ?_
          rw [sq]
          exact mul_le_mul_of_nonneg_right
            (utail_greenLen_le_of_ballTree H d hBT hm y) (rdn_term_greenLen_nonneg H d (2 * m) x y)
      _ = ((d : ℝ)⁻¹) ^ (2 * m) * ∑ y, Walks.greenLen H d (2 * m) x y := by rw [← Finset.mul_sum]
      _ ≤ ((d : ℝ)⁻¹) ^ (2 * m) * 2 :=
          mul_le_mul_of_nonneg_left (rdn_term_rowsum_greenLen H d (by omega) hdeg (2 * m) x)
            (by positivity)
      _ = 2 * ((d : ℝ)⁻¹) ^ (2 * m) := mul_comm _ _
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset V)
    (Walks.greenLen H d (2 * m) x) (Walks.greenFn H d z)
  have htail_sq : Walks.greenTail H d (2 * m) x z ^ 2 ≤
      (Real.sqrt (2 * B) * ((d : ℝ)⁻¹) ^ m) ^ 2 := by
    have hnn : 0 ≤ Walks.greenTail H d (2 * m) x z := Walks.greenTail_nonneg H d (2 * m) x z
    have h1 : Walks.greenTail H d (2 * m) x z ^ 2 ≤
        (∑ y, Walks.greenLen H d (2 * m) x y * Walks.greenFn H d z y) ^ 2 := by
      rw [← hsym]; exact pow_le_pow_left₀ hnn hsplit 2
    refine h1.trans (hCS.trans ?_)
    calc (∑ y, Walks.greenLen H d (2 * m) x y ^ 2) * (∑ y, Walks.greenFn H d z y ^ 2)
        ≤ (2 * ((d : ℝ)⁻¹) ^ (2 * m)) * B :=
          mul_le_mul hrow_sq (hB z) (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = (2 * B) * (((d : ℝ)⁻¹) ^ m) ^ 2 := by rw [← pow_mul, mul_comm m 2]; ring
      _ = (Real.sqrt (2 * B) * ((d : ℝ)⁻¹) ^ m) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
  have htail_le : Walks.greenTail H d (2 * m) x z ≤ Real.sqrt (2 * B) * ((d : ℝ)⁻¹) ^ m :=
    (sq_le_sq₀ (Walks.greenTail_nonneg H d (2 * m) x z) (by positivity)).1 htail_sq
  exact hgl_le.trans htail_le

end graph

/-! ## §2. Pointwise bounds on `presU` via `intRow` -/

section presU_bounds

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma utail_abs_prod_neg {α : Type*} (L : List α) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    |(L.map (fun a => -f a)).prod| = (L.map f).prod := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.prod_cons, abs_mul, abs_neg, abs_of_nonneg (hf a), ih]

private lemma utail_prod_mul_const {α : Type*} (L : List α) (c : ℝ) (f : α → ℝ) :
    (L.map (fun a => c * f a)).prod = c ^ L.length * (L.map f).prod := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ', ih]
    ring

private lemma utail_sum_Ico_filter {α : Type*} (a b : ℕ) (len : α → ℕ) (f : α → ℝ) (L : List α)
    (hL : ∀ x ∈ L, a ≤ len x ∧ len x < b) :
    ∑ l ∈ Ico a b, ((L.filter (fun x => decide (len x = l))).map f).sum = (L.map f).sum := by
  simp only [covpoint_list_filter_sum]
  rw [covpoint_finset_list_comm]
  congr 1
  apply List.map_congr_left
  intro x hx
  rw [Finset.sum_ite_eq, if_pos (mem_Ico.2 (hL x hx))]

private lemma utail_covf_self (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → ℝ) (K : Finset V)
    (x : V) : SCGen.covf G a K x x = SCGen.occf G a K x * (1 - SCGen.occf G a K x) := by
  have h2 : SCGen.occ2f G a K x x = SCGen.occf G a K x := by
    unfold SCGen.occ2f SCGen.occf
    congr 2
    ext J; simp
  unfold SCGen.covf
  rw [h2]; ring

/-- Diagonal bound: `|U_n(x_n)| ≤ ((1 + λ_c)^{d+1} + λ_c) e / λ_c`. -/
private lemma utail_presU_self {d : ℕ} (hd : 2 ≤ d) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d + 1) (T : Finset V) (b : V → ℝ)
    (hb : ∀ x ∈ T, 0 < b x ∧ b x ≤ lamc d) (S : ℕ) (L : PresList V) (ε : ℝ) (kt : ℕ → ℕ)
    (A : Finset V) (k : ℕ) (hst : PrescState d G T b S L ε kt A k)
    {n : ℕ} (hn : n ∈ presAct L kt k) :
    |presU (presM G T b ε) L n A k (L.x n)| ≤
      ((1 + lamc d) ^ (d + 1) + lamc d) * Real.exp 1 / lamc d := by
  obtain ⟨hgeom, hblam, hε0, hε1, htk, -, hKmem⟩ := hst
  set M := presM G T b ε
  set K := presK M L n A
  set τ := SCClock.gridT ε k
  set a := bDisc (utailB T b) τ
  have hτ0 : 0 ≤ τ := utail_gridT_nonneg hε0 hε1 k
  have hKT : K ⊆ T := utail_presK_subset G T b ε L n A
  have ha_onT : ∀ v ∈ T, M.actK k v = a v := utail_actK_eq_on_T G T b hε1 k
  have hbd : ∀ v, 0 ≤ a v ∧ a v ≤ lamc d :=
    intW_sq_le_bDisc (utail_b_bounds hd T b hb) hτ0
  have hnN : n < L.N := mem_range.1 (mem_filter.1 hn).1
  have hxT : L.x n ∈ T := hgeom.2.2.1 n hnN
  have hxK : L.x n ∈ K := hKmem n hn
  have hlc : 0 < lamc d := lamc_pos hd
  have hax : lamc d * Real.exp (-1) ≤ a (L.x n) := by
    simp only [a, bDisc, utailB, if_pos hxT, hblam n hnN]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hlc.le
  have hpx_lo : lamc d * Real.exp (-1) / ((1 + lamc d) ^ (d + 1) + lamc d) ≤
      SCGen.occf G a K (L.x n) := by
    rw [covpoint_occf_eq]
    refine le_trans ?_ (rd_occ_lower G hdeg (fun v => (hbd v).1) (fun v => (hbd v).2) hxK)
    exact div_le_div_of_nonneg_right hax (by positivity)
  have hpx_pos : 0 < SCGen.occf G a K (L.x n) := lt_of_lt_of_le (by positivity) hpx_lo
  have hpx_le1 : SCGen.occf G a K (L.x n) ≤ 1 :=
    (covpoint_occf_mem G (fun v => (hbd v).1) K (L.x n)).2
  have hU : presU M L n A k (L.x n) = (1 - SCGen.occf G a K (L.x n)) / SCGen.occf G a K (L.x n) := by
    unfold presU presOcc presPv
    rw [if_pos hxK]
    change SCGen.covf G (M.actK k) K (L.x n) (L.x n) /
      (SCGen.occf G (M.actK k) K (L.x n) * SCGen.occf G (M.actK k) K (L.x n)) = _
    rw [utail_covf_congr G hKT ha_onT, utail_occf_congr G hKT ha_onT, utail_covf_self]
    field_simp [hpx_pos.ne']
  rw [hU, abs_of_nonneg (div_nonneg (by linarith) hpx_pos.le)]
  calc (1 - SCGen.occf G a K (L.x n)) / SCGen.occf G a K (L.x n)
      ≤ 1 / SCGen.occf G a K (L.x n) :=
        div_le_div_of_nonneg_right (by linarith) hpx_pos.le
    _ ≤ 1 / (lamc d * Real.exp (-1) / ((1 + lamc d) ^ (d + 1) + lamc d)) :=
        one_div_le_one_div_of_le (by positivity) hpx_lo
    _ = ((1 + lamc d) ^ (d + 1) + lamc d) * Real.exp 1 / lamc d := by
        rw [Real.exp_neg]; field_simp

/-- Off-diagonal tail bound by fixed-length interior rows in `H = restr G T`. -/
private lemma utail_presU_gt_edist_le {d : ℕ} (hd : 2 ≤ d) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d + 1) (T : Finset V) (b : V → ℝ)
    (hb : ∀ x ∈ T, 0 < b x ∧ b x ≤ lamc d) (S : ℕ) (L : PresList V) (ε : ℝ) (kt : ℕ → ℕ)
    (A : Finset V) (k : ℕ) (hst : PrescState d G T b S L ε kt A k)
    {n : ℕ} (hn : n ∈ presAct L kt k) {ord : Finset V → V → List V}
    (hord : SCGen.IsSlotOrder (restr G T) ord) (R : ℕ) {z : V}
    (hed : (R : ℕ∞) < (restr G T).edist (L.x n) z) :
    |presU (presM G T b ε) L n A k z| ≤
      ((d : ℝ) * ((1 + lamc d) ^ (d + 1) + lamc d)) *
        ∑ l ∈ Ico (R + 1) (Fintype.card V),
          intRow (restr G T) d
            ⟨presK (presM G T b ε) L n A, utailB T b, SCClock.gridT ε k, ord⟩ (L.x n) l z := by
  obtain ⟨-, -, hε0, hε1, -, -, hKmem⟩ := hst
  set M := presM G T b ε
  set H := restr G T
  set K := presK M L n A
  set τ := SCClock.gridT ε k
  set a := bDisc (utailB T b) τ
  have hτ0 : 0 ≤ τ := utail_gridT_nonneg hε0 hε1 k
  have hKT : K ⊆ T := utail_presK_subset G T b ε L n A
  have ha_onT : ∀ v ∈ T, M.actK k v = a v := utail_actK_eq_on_T G T b hε1 k
  have hbd : ∀ v, 0 ≤ a v ∧ a v ≤ lamc d :=
    intW_sq_le_bDisc (utail_b_bounds hd T b hb) hτ0
  have hxK : L.x n ∈ K := hKmem n hn
  have hdegH : ∀ v, H.degree v ≤ d + 1 := fun v => (utail_restr_degree_le G T v).trans (hdeg v)
  have hlc : 0 < lamc d := lamc_pos hd
  have hC0_nn : 0 ≤ (d : ℝ) * ((1 + lamc d) ^ (d + 1) + lamc d) := by positivity
  by_cases hzK : z ∈ K
  swap
  · unfold presU
    rw [if_neg hzK, abs_zero]
    refine mul_nonneg hC0_nn (Finset.sum_nonneg fun l _ => ?_)
    exact rd_intRow_nonneg (G := H) (fun v => (utail_b_bounds hd T b hb v).1) _ rfl (L.x n) l z
  have hxz : L.x n ≠ z := by
    intro heq; rw [heq, SimpleGraph.edist_self] at hed; exact not_lt_zero hed
  have hzT : z ∈ T := hKT hzK
  have hxT : L.x n ∈ T := hKT hxK
  have haz_pos : 0 < a z := by
    simp only [a, bDisc, utailB, if_pos hzT]; exact mul_pos (hb z hzT).1 (Real.exp_pos _)
  have hax_pos : 0 < a (L.x n) := by
    simp only [a, bDisc, utailB, if_pos hxT]; exact mul_pos (hb (L.x n) hxT).1 (Real.exp_pos _)
  have hpx_lo := rd_occ_lower H hdegH (fun v => (hbd v).1) (fun v => (hbd v).2) hxK
  have hpz_lo := rd_occ_lower H hdegH (fun v => (hbd v).1) (fun v => (hbd v).2) hzK
  rw [← covpoint_occf_eq] at hpx_lo hpz_lo
  have hpx_pos : 0 < SCGen.occf H a K (L.x n) := lt_of_lt_of_le (by positivity) hpx_lo
  have hpz_pos : 0 < SCGen.occf H a K z := lt_of_lt_of_le (by positivity) hpz_lo
  have hpx_mem := covpoint_occf_mem H (fun v => (hbd v).1) K (L.x n)
  have hZ : ∀ S' ⊆ K, SCGen.Zf H a S' ≠ 0 := fun S' _ =>
    (lt_of_lt_of_le one_pos (SCGen.one_le_Zf (fun v => (hbd v).1) S')).ne'
  have hop := SCGen.op_cov (G := H) a hord hxK z hZ
  have hU_eq : presU M L n A k z =
      ((1 - SCGen.occf H a K (L.x n)) / SCGen.occf H a K z) *
        ((SCGen.opaths ord K (L.x n) z).map (SCGen.opathW H a)).sum := by
    unfold presU presOcc presPv
    rw [if_pos hzK]
    change SCGen.covf G (M.actK k) K (L.x n) z /
      (SCGen.occf G (M.actK k) K (L.x n) * SCGen.occf G (M.actK k) K z) = _
    rw [utail_covf_congr G hKT ha_onT, utail_occf_congr G hKT ha_onT,
      utail_occf_congr G hKT ha_onT, ← utail_covf_restr G a hKT, ← utail_occf_restr G a hKT,
      ← utail_occf_restr G a hKT]
    change SCGen.covf H a K (L.x n) z /
      (SCGen.occf H a K (L.x n) * SCGen.occf H a K z) = _
    rw [hop, SCGen.varf]
    field_simp [hpx_pos.ne', hpz_pos.ne']
  have hpath_le : ∀ Γ ∈ SCGen.opaths ord K (L.x n) z,
      |SCGen.opathW H a Γ| ≤ (a z * (d : ℝ)) * intW H d a Γ := by
    intro Γ hΓ
    have hprops := rd_path_props H hord z (K.card + 1) K (L.x n) Γ hΓ
    have hne : Γ ≠ [] := fun h0 => hxz (hprops.2.1 h0)
    have hlast_z : (Γ.getLast hne).2 = z := hprops.2.2 hne
    have habs : |SCGen.opathW H a Γ| = (Γ.map (fun q => SCGen.occf H a q.1 q.2)).prod :=
      utail_abs_prod_neg Γ (fun q => SCGen.occf H a q.1 q.2)
        (fun q => (covpoint_occf_mem H (fun v => (hbd v).1) q.1 q.2).1)
    have hsplit : (Γ.map (fun q => SCGen.occf H a q.1 q.2)).prod =
        (Γ.dropLast.map (fun q => SCGen.occf H a q.1 q.2)).prod *
          SCGen.occf H a (Γ.getLast hne).1 z := by
      conv_lhs => rw [← List.dropLast_append_getLast hne]
      simp [List.map_append, List.prod_append, hlast_z]
    have hlast_le : SCGen.occf H a (Γ.getLast hne).1 z ≤ a z :=
      covpoint_occf_le H (fun v => (hbd v).1) (Γ.getLast hne).1 z
    have hdrop_nn : 0 ≤ (Γ.dropLast.map (fun q => SCGen.occf H a q.1 q.2)).prod :=
      List.prod_nonneg fun y hy => by
        obtain ⟨q, -, rfl⟩ := List.mem_map.1 hy
        exact (covpoint_occf_mem H (fun v => (hbd v).1) q.1 q.2).1
    have hlen_pos : 1 ≤ Γ.length := List.length_pos_iff.2 hne
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have hint : (d : ℝ) * intW H d a Γ =
        (Γ.dropLast.map (fun q => SCGen.occf H a q.1 q.2)).prod := by
      unfold intW
      rw [utail_prod_mul_const]
      have hl : Γ.length = Γ.dropLast.length + 1 := by rw [List.length_dropLast]; omega
      rw [hl, pow_succ, inv_pow]
      field_simp [hd_pos.ne']
    rw [habs, hsplit, ← hint]
    calc (d : ℝ) * intW H d a Γ * SCGen.occf H a (Γ.getLast hne).1 z
        ≤ (d : ℝ) * intW H d a Γ * a z :=
          mul_le_mul_of_nonneg_left hlast_le (by rw [hint]; exact hdrop_nn)
      _ = (a z * (d : ℝ)) * intW H d a Γ := by ring
  have hsum_abs : |((SCGen.opaths ord K (L.x n) z).map (SCGen.opathW H a)).sum| ≤
      (a z * (d : ℝ)) * ((SCGen.opaths ord K (L.x n) z).map (intW H d a)).sum := by
    refine (covpoint_abs_list_sum _ _).trans ?_
    rw [← List.sum_map_mul_left]
    exact List.sum_le_sum fun Γ hΓ => hpath_le Γ hΓ
  have hsum_nn : 0 ≤ ((SCGen.opaths ord K (L.x n) z).map (intW H d a)).sum :=
    covpoint_list_sum_nonneg _ _ fun Γ _ => by
      unfold intW
      refine mul_nonneg (by positivity) (List.prod_nonneg fun y hy => ?_)
      obtain ⟨q, -, rfl⟩ := List.mem_map.1 hy
      exact mul_nonneg (Nat.cast_nonneg d) (covpoint_occf_mem H (fun v => (hbd v).1) q.1 q.2).1
  have hcoef : ((1 - SCGen.occf H a K (L.x n)) / SCGen.occf H a K z) * (a z * (d : ℝ)) ≤
      (d : ℝ) * ((1 + lamc d) ^ (d + 1) + lamc d) := by
    have h1 : (1 - SCGen.occf H a K (L.x n)) / SCGen.occf H a K z ≤ 1 / SCGen.occf H a K z :=
      div_le_div_of_nonneg_right (by linarith [hpx_mem.1]) hpz_pos.le
    have h2 : a z / SCGen.occf H a K z ≤ (1 + lamc d) ^ (d + 1) + lamc d := by
      rw [div_le_iff₀ hpz_pos]
      have hK_pos : 0 < (1 + lamc d) ^ (d + 1) + lamc d := by positivity
      have := (div_le_iff₀ hK_pos).1 hpz_lo
      linarith
    calc ((1 - SCGen.occf H a K (L.x n)) / SCGen.occf H a K z) * (a z * (d : ℝ))
        ≤ (1 / SCGen.occf H a K z) * (a z * (d : ℝ)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (d : ℝ) * (a z / SCGen.occf H a K z) := by ring
      _ ≤ (d : ℝ) * ((1 + lamc d) ^ (d + 1) + lamc d) :=
          mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg d)
  have hIco : ((SCGen.opaths ord K (L.x n) z).map (intW H d a)).sum =
      ∑ l ∈ Ico (R + 1) (Fintype.card V),
        intRow H d ⟨K, utailB T b, τ, ord⟩ (L.x n) l z := by
    symm
    refine utail_sum_Ico_filter (R + 1) (Fintype.card V) List.length (intW H d a) _ ?_
    intro Γ hΓ
    obtain ⟨hedΓ, hltV⟩ := utail_opath_props hord hΓ
    have hRlt : (R : ℕ∞) < (Γ.length : ℕ∞) := lt_of_lt_of_le hed hedΓ
    have hRlt' : R < Γ.length := by exact_mod_cast hRlt
    exact ⟨by omega, hltV⟩
  rw [hU_eq, abs_mul, abs_of_nonneg (div_nonneg (by linarith [hpx_mem.2]) hpz_pos.le), ← hIco]
  calc ((1 - SCGen.occf H a K (L.x n)) / SCGen.occf H a K z) *
        |((SCGen.opaths ord K (L.x n) z).map (SCGen.opathW H a)).sum|
      ≤ ((1 - SCGen.occf H a K (L.x n)) / SCGen.occf H a K z) *
          ((a z * (d : ℝ)) * ((SCGen.opaths ord K (L.x n) z).map (intW H d a)).sum) :=
        mul_le_mul_of_nonneg_left hsum_abs (div_nonneg (by linarith [hpx_mem.2]) hpz_pos.le)
    _ = (((1 - SCGen.occf H a K (L.x n)) / SCGen.occf H a K z) * (a z * (d : ℝ))) *
          ((SCGen.opaths ord K (L.x n) z).map (intW H d a)).sum := by ring
    _ ≤ ((d : ℝ) * ((1 + lamc d) ^ (d + 1) + lamc d)) *
          ((SCGen.opaths ord K (L.x n) z).map (intW H d a)).sum :=
        mul_le_mul_of_nonneg_right hcoef hsum_nn

end presU_bounds

/-! ## §3. Short-length and long-length `L²` sums -/

section l2_bounds

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma utail_two_mul_add_one_le (h : ℕ) :
    (2 * (h : ℝ) + 1) ≤ 4 * (3 / 2 : ℝ) ^ h := by
  induction h with
  | zero => norm_num
  | succ h ih =>
    have hpow : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ h := one_le_pow₀ (by norm_num)
    push_cast
    rw [pow_succ]
    linarith

private lemma utail_short_decay {d : ℕ} (hd : 2 ≤ d) (h : ℕ) :
    Real.sqrt ((2 * (h : ℝ) + 1) * ((d : ℝ)⁻¹) ^ h) ≤ 2 * (7 / 8 : ℝ) ^ h := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hinv : (d : ℝ)⁻¹ ≤ (1 / 2 : ℝ) := by
    rw [one_div]; exact inv_anti₀ (by norm_num) hd2
  have hsq : (2 * (h : ℝ) + 1) * ((d : ℝ)⁻¹) ^ h ≤ (2 * (7 / 8 : ℝ) ^ h) ^ 2 := by
    calc (2 * (h : ℝ) + 1) * ((d : ℝ)⁻¹) ^ h
        ≤ (4 * (3 / 2 : ℝ) ^ h) * (1 / 2 : ℝ) ^ h :=
          mul_le_mul (utail_two_mul_add_one_le h)
            (pow_le_pow_left₀ (by positivity) hinv h) (by positivity) (by positivity)
      _ = 4 * (3 / 4 : ℝ) ^ h := by rw [mul_assoc, ← mul_pow]; norm_num
      _ ≤ 4 * (49 / 64 : ℝ) ^ h :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) h) (by norm_num)
      _ = (2 * (7 / 8 : ℝ) ^ h) ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm h 2, pow_mul]; norm_num
  calc Real.sqrt ((2 * (h : ℝ) + 1) * ((d : ℝ)⁻¹) ^ h)
      ≤ Real.sqrt ((2 * (7 / 8 : ℝ) ^ h) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = 2 * (7 / 8 : ℝ) ^ h := Real.sqrt_sq (by positivity)

private lemma utail_sum_Ico_geom {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (a b : ℕ) :
    ∑ h ∈ Ico a b, r ^ h ≤ r ^ a / (1 - r) := by
  by_cases hab : a ≤ b
  · have hshift : ∑ h ∈ Ico a b, r ^ h = r ^ a * ∑ j ∈ range (b - a), r ^ j := by
      rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by rw [pow_add]
    rw [hshift, geom_sum_eq hr1.ne]
    have hden : 0 < 1 - r := by linarith
    have hnum : (r ^ (b - a) - 1) / (r - 1) ≤ 1 / (1 - r) := by
      have : (r ^ (b - a) - 1) / (r - 1) = (1 - r ^ (b - a)) / (1 - r) := by
        rw [← neg_div_neg_eq]; ring_nf
      rw [this]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 (b - a)]) hden.le
    calc r ^ a * ((r ^ (b - a) - 1) / (r - 1)) ≤ r ^ a * (1 / (1 - r)) :=
          mul_le_mul_of_nonneg_left hnum (pow_nonneg hr0 a)
      _ = r ^ a / (1 - r) := by ring
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    exact div_nonneg (pow_nonneg hr0 a) (by linarith)

/-- Fixed short length `h`: `‖Σ_{n ∈ I} intRow(n, h, ·)‖₂² ≤ C_root |I| (2h+1) d^{-h}`. -/
private lemma utail_short_layer_sq {d : ℕ} (hd : 2 ≤ d) (H : SimpleGraph V) [DecidableRel H.Adj]
    (hdeg : ∀ v, H.degree v ≤ d + 1) {b0 : V → ℝ} (hb : ∀ v, 0 ≤ b0 v ∧ b0 v ≤ lamc d)
    {τ : ℝ} (hτ : 0 ≤ τ) {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord)
    (I : Finset ℕ) (K : ℕ → Finset V) (x : ℕ → V) (h : ℕ)
    (hBT : ∀ n ∈ I, BallTree H (x n) h)
    (hsep : ∀ n₁ ∈ I, ∀ n₂ ∈ I, H.edist (x n₁) (x n₂) ≤ ((2 * h : ℕ) : ℕ∞) →
      n₁ - n₂ + (n₂ - n₁) ≤ 2 * h) :
    ∑ z, (∑ n ∈ I, intRow H d ⟨K n, b0, τ, ord⟩ (x n) h z) ^ 2 ≤
      ((d : ℝ) * (d + 1) * Real.exp (4 * SCAng.scH d)) * (I.card : ℝ) *
        ((2 * (h : ℝ) + 1) * ((d : ℝ)⁻¹) ^ h) := by
  classical
  have hCS_z : ∀ z : V, (∑ n ∈ I, intRow H d ⟨K n, b0, τ, ord⟩ (x n) h z) ^ 2 ≤
      (2 * (h : ℝ) + 1) * ∑ n ∈ I, intRow H d ⟨K n, b0, τ, ord⟩ (x n) h z ^ 2 := by
    intro z
    set Iz := I.filter (fun n => H.edist (x n) z ≤ (h : ℕ∞)) with hIz_def
    have hsum_eq : ∑ n ∈ I, intRow H d ⟨K n, b0, τ, ord⟩ (x n) h z =
        ∑ n ∈ Iz, intRow H d ⟨K n, b0, τ, ord⟩ (x n) h z := by
      symm
      refine Finset.sum_subset (filter_subset _ _) fun n hnI hnIz => ?_
      have hgt : ¬ H.edist (x n) z ≤ (h : ℕ∞) := fun hle => hnIz (mem_filter.2 ⟨hnI, hle⟩)
      unfold intRow
      have hempty : (SCGen.opaths ord (K n) (x n) z).filter (fun Γ => Γ.length = h) = [] := by
        rw [List.filter_eq_nil_iff]
        intro Γ hΓ
        simp only [decide_eq_true_eq]
        intro hlen
        apply hgt
        have := (utail_opath_props hord hΓ).1
        rwa [hlen] at this
      rw [hempty]; simp
    have hcard_Iz : Iz.card ≤ 2 * h + 1 := by
      by_cases hne : Iz.Nonempty
      · set n₀ := Iz.min' hne
        have hn₀_mem : n₀ ∈ Iz := Finset.min'_mem Iz hne
        have hn₀I : n₀ ∈ I := (mem_filter.1 hn₀_mem).1
        have hn₀d : H.edist (x n₀) z ≤ (h : ℕ∞) := (mem_filter.1 hn₀_mem).2
        have hsub : Iz ⊆ Ico n₀ (n₀ + (2 * h + 1)) := by
          intro n hn
          have hnI : n ∈ I := (mem_filter.1 hn).1
          have hnd : H.edist (x n) z ≤ (h : ℕ∞) := (mem_filter.1 hn).2
          have hle0 : n₀ ≤ n := Finset.min'_le Iz n hn
          have hed : H.edist (x n₀) (x n) ≤ ((2 * h : ℕ) : ℕ∞) := by
            calc H.edist (x n₀) (x n) ≤ H.edist (x n₀) z + H.edist z (x n) := H.edist_triangle
              _ = H.edist (x n₀) z + H.edist (x n) z := by rw [H.edist_comm (u := z) (v := x n)]
              _ ≤ (h : ℕ∞) + (h : ℕ∞) := add_le_add hn₀d hnd
              _ = ((2 * h : ℕ) : ℕ∞) := by norm_cast; omega
          have hdiff := hsep n₀ hn₀I n hnI hed
          rw [mem_Ico]; omega
        calc Iz.card ≤ (Ico n₀ (n₀ + (2 * h + 1))).card := Finset.card_le_card hsub
          _ = 2 * h + 1 := by simp
      · rw [Finset.not_nonempty_iff_eq_empty.1 hne]; simp
    rw [hsum_eq]
    calc (∑ n ∈ Iz, intRow H d ⟨K n, b0, τ, ord⟩ (x n) h z) ^ 2
        ≤ (Iz.card : ℝ) * ∑ n ∈ Iz, intRow H d ⟨K n, b0, τ, ord⟩ (x n) h z ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ ≤ (2 * (h : ℝ) + 1) * ∑ n ∈ Iz, intRow H d ⟨K n, b0, τ, ord⟩ (x n) h z ^ 2 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_Iz)
            (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ ≤ (2 * (h : ℝ) + 1) * ∑ n ∈ I, intRow H d ⟨K n, b0, τ, ord⟩ (x n) h z ^ 2 :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _)
            (by positivity)
  have hsingle : ∀ n ∈ I, ∑ z, intRow H d ⟨K n, b0, τ, ord⟩ (x n) h z ^ 2 ≤
      ((d : ℝ) * (d + 1) * Real.exp (4 * SCAng.scH d)) * ((d : ℝ)⁻¹) ^ h := by
    intro n hn
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have hsq_eq : ∀ z, intRow H d ⟨K n, b0, τ, ord⟩ (x n) h z ^ 2 =
        ((d : ℝ)⁻¹) ^ h * ((SCGen.opathsN ord ((K n).card + 1) (K n) (x n) z).map
          (fun Γ => if Γ.length = h then (d : ℝ) ^ h * intW H d (bDisc b0 τ) Γ ^ 2 else 0)).sum := by
      intro z
      have hlen1 := utail_opaths_card_le_one hd hord (hBT n hn) le_rfl (K n) z
      unfold intRow
      set Lz := (SCGen.opaths ord (K n) (x n) z).filter (fun Γ => Γ.length = h) with hLz
      have hsq_list : (Lz.map (intW H d (bDisc b0 τ))).sum ^ 2 =
          (Lz.map (fun Γ => intW H d (bDisc b0 τ) Γ ^ 2)).sum := by
        cases hLz_eq : Lz with
        | nil => simp
        | cons Γ t =>
          have ht : t = [] := by
            rw [hLz_eq] at hlen1
            cases t with
            | nil => rfl
            | cons _ _ => simp at hlen1
          subst ht; simp
      rw [hsq_list, hLz]
      unfold SCGen.opaths
      rw [intW_sq_le_sum_filter, ← List.sum_map_mul_left]
      congr 1
      refine List.map_congr_left fun Γ _ => ?_
      split_ifs
      · rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hd_pos.ne', one_pow, one_mul]
      · simp
    simp_rw [hsq_eq]
    rw [← Finset.mul_sum]
    have hroot := intW_sq_le_root (G := H) hd hdeg hb hτ hord (K n).card (K n) (x n) h
    have hρ1 : Real.exp (-(2 * SCAng.scH d * min τ 1)) ^ h ≤ 1 := by
      refine pow_le_one₀ (Real.exp_pos _).le ?_
      rw [Real.exp_le_one_iff]
      have hh := (SCAng.scH_pos hd).le
      have hm : 0 ≤ min τ 1 := le_min hτ zero_le_one
      nlinarith
    calc ((d : ℝ)⁻¹) ^ h * _
        ≤ ((d : ℝ)⁻¹) ^ h * ((d : ℝ) * (d + 1) * Real.exp (4 * SCAng.scH d) *
            Real.exp (-(2 * SCAng.scH d * min τ 1)) ^ h) :=
          mul_le_mul_of_nonneg_left hroot (by positivity)
      _ ≤ ((d : ℝ)⁻¹) ^ h * ((d : ℝ) * (d + 1) * Real.exp (4 * SCAng.scH d) * 1) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hρ1 (by positivity)) (by positivity)
      _ = ((d : ℝ) * (d + 1) * Real.exp (4 * SCAng.scH d)) * ((d : ℝ)⁻¹) ^ h := by ring
  calc ∑ z, (∑ n ∈ I, intRow H d ⟨K n, b0, τ, ord⟩ (x n) h z) ^ 2
      ≤ ∑ z, (2 * (h : ℝ) + 1) * ∑ n ∈ I, intRow H d ⟨K n, b0, τ, ord⟩ (x n) h z ^ 2 :=
        Finset.sum_le_sum fun z _ => hCS_z z
    _ = (2 * (h : ℝ) + 1) * ∑ n ∈ I, ∑ z, intRow H d ⟨K n, b0, τ, ord⟩ (x n) h z ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (2 * (h : ℝ) + 1) * ∑ _n ∈ I,
          ((d : ℝ) * (d + 1) * Real.exp (4 * SCAng.scH d)) * ((d : ℝ)⁻¹) ^ h :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hsingle) (by positivity)
    _ = ((d : ℝ) * (d + 1) * Real.exp (4 * SCAng.scH d)) * (I.card : ℝ) *
          ((2 * (h : ℝ) + 1) * ((d : ℝ)⁻¹) ^ h) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- Sum of short layers `h ∈ Ico a b` via Minkowski (`rd_minkowski`). -/
private lemma utail_short_sum_sq {d : ℕ} (hd : 2 ≤ d) (H : SimpleGraph V) [DecidableRel H.Adj]
    (hdeg : ∀ v, H.degree v ≤ d + 1) {b0 : V → ℝ} (hb : ∀ v, 0 ≤ b0 v ∧ b0 v ≤ lamc d)
    {τ : ℝ} (hτ : 0 ≤ τ) {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord)
    (I : Finset ℕ) (K : ℕ → Finset V) (x : ℕ → V) (a b : ℕ)
    (hBT : ∀ h ∈ Ico a b, ∀ n ∈ I, BallTree H (x n) h)
    (hsep : ∀ h ∈ Ico a b, ∀ n₁ ∈ I, ∀ n₂ ∈ I, H.edist (x n₁) (x n₂) ≤ ((2 * h : ℕ) : ℕ∞) →
      n₁ - n₂ + (n₂ - n₁) ≤ 2 * h) :
    ∑ z, (∑ n ∈ I, ∑ h ∈ Ico a b, intRow H d ⟨K n, b0, τ, ord⟩ (x n) h z) ^ 2 ≤
      256 * ((d : ℝ) * (d + 1) * Real.exp (4 * SCAng.scH d)) * (I.card : ℝ) *
        ((7 / 8 : ℝ) ^ a) ^ 2 := by
  set Croot := (d : ℝ) * (d + 1) * Real.exp (4 * SCAng.scH d) with hCroot
  have hCroot0 : 0 ≤ Croot := by positivity
  have hswap : ∀ z, ∑ n ∈ I, ∑ h ∈ Ico a b, intRow H d ⟨K n, b0, τ, ord⟩ (x n) h z =
      ∑ h ∈ Ico a b, ∑ n ∈ I, intRow H d ⟨K n, b0, τ, ord⟩ (x n) h z :=
    fun z => Finset.sum_comm
  simp_rw [hswap]
  refine (rd_minkowski (Ico a b)
    (fun h z => ∑ n ∈ I, intRow H d ⟨K n, b0, τ, ord⟩ (x n) h z)).trans ?_
  have hsum_le : ∑ h ∈ Ico a b,
        Real.sqrt (∑ z, (∑ n ∈ I, intRow H d ⟨K n, b0, τ, ord⟩ (x n) h z) ^ 2) ≤
      16 * Real.sqrt (Croot * (I.card : ℝ)) * (7 / 8 : ℝ) ^ a := by
    calc ∑ h ∈ Ico a b,
          Real.sqrt (∑ z, (∑ n ∈ I, intRow H d ⟨K n, b0, τ, ord⟩ (x n) h z) ^ 2)
        ≤ ∑ h ∈ Ico a b, Real.sqrt (Croot * (I.card : ℝ)) * (2 * (7 / 8 : ℝ) ^ h) := by
          refine Finset.sum_le_sum fun h hh => ?_
          have hlay := utail_short_layer_sq hd H hdeg hb hτ hord I K x h (hBT h hh) (hsep h hh)
          calc Real.sqrt (∑ z, (∑ n ∈ I, intRow H d ⟨K n, b0, τ, ord⟩ (x n) h z) ^ 2)
              ≤ Real.sqrt (Croot * (I.card : ℝ) * ((2 * (h : ℝ) + 1) * ((d : ℝ)⁻¹) ^ h)) :=
                Real.sqrt_le_sqrt hlay
            _ = Real.sqrt (Croot * (I.card : ℝ)) *
                  Real.sqrt ((2 * (h : ℝ) + 1) * ((d : ℝ)⁻¹) ^ h) :=
                Real.sqrt_mul (by positivity) _
            _ ≤ Real.sqrt (Croot * (I.card : ℝ)) * (2 * (7 / 8 : ℝ) ^ h) :=
                mul_le_mul_of_nonneg_left (utail_short_decay hd h) (Real.sqrt_nonneg _)
      _ = (2 * Real.sqrt (Croot * (I.card : ℝ))) * ∑ h ∈ Ico a b, (7 / 8 : ℝ) ^ h := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun h _ => by ring
      _ ≤ (2 * Real.sqrt (Croot * (I.card : ℝ))) * ((7 / 8 : ℝ) ^ a / (1 - 7 / 8 : ℝ)) :=
          mul_le_mul_of_nonneg_left (utail_sum_Ico_geom (by norm_num) (by norm_num) a b)
            (by positivity)
      _ = 16 * Real.sqrt (Croot * (I.card : ℝ)) * (7 / 8 : ℝ) ^ a := by ring
  calc (∑ h ∈ Ico a b, Real.sqrt (∑ z, (∑ n ∈ I, intRow H d ⟨K n, b0, τ, ord⟩ (x n) h z) ^ 2)) ^ 2
      ≤ (16 * Real.sqrt (Croot * (I.card : ℝ)) * (7 / 8 : ℝ) ^ a) ^ 2 :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _) hsum_le 2
    _ = 256 * Croot * (I.card : ℝ) * ((7 / 8 : ℝ) ^ a) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring

/-- Single pivot, fixed long length `l ≥ R₀`: `‖intRow(x, l, ·)‖₂² ≤ √(2B) C_root d^{-2q} e^{-2 h_d τ l}`. -/
private lemma utail_long_single_layer_sq {d : ℕ} (hd : 2 ≤ d) (H : SimpleGraph V)
    [DecidableRel H.Adj] (hdeg : ∀ v, H.degree v ≤ d + 1) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ u, ∑ y, Walks.greenFn H d u y ^ 2 ≤ B) {b0 : V → ℝ}
    (hb : ∀ v, 0 ≤ b0 v ∧ b0 v ≤ lamc d) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord)
    (S : ℕ) (K : Finset V) (x : V) (hBT : BallTree H x (8 * presR0 d S))
    {l : ℕ} (hl : presR0 d S ≤ l) :
    ∑ z, intRow H d ⟨K, b0, τ, ord⟩ x l z ^ 2 ≤
      (Real.sqrt (2 * B) * ((d : ℝ) * (d + 1) * Real.exp (4 * SCAng.scH d))) *
        (((d : ℝ)⁻¹) ^ (50 * (Nat.log d (2 * S) + 1))) ^ 2 *
        (Real.exp (-(SCAng.scH d * τ)) ^ l) ^ 2 := by
  set q := 50 * (Nat.log d (2 * S) + 1) with hq
  have hR0 : presR0 d S = 2 * (2 * q) := by unfold presR0; omega
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hz_le : ∀ z : V, intRow H d ⟨K, b0, τ, ord⟩ x l z ^ 2 ≤
      (Real.sqrt (2 * B) * ((d : ℝ)⁻¹) ^ (2 * q)) *
        ((SCGen.opathsN ord (K.card + 1) K x z).map
          (fun Γ => if Γ.length = l then (d : ℝ) ^ l * intW H d (bDisc b0 τ) Γ ^ 2 else 0)).sum := by
    intro z
    have hnd : ((SCGen.opaths ord K x z).filter (fun Γ => Γ.length = l)).Nodup :=
      (intW_sq_le_paths_nodup hord z (K.card + 1) K x).filter _
    set Lz := (SCGen.opaths ord K x z).filter (fun Γ => Γ.length = l) with hLz
    have hcs : intRow H d ⟨K, b0, τ, ord⟩ x l z ^ 2 ≤
        (Lz.length : ℝ) * (Lz.map (fun Γ => intW H d (bDisc b0 τ) Γ ^ 2)).sum := by
      unfold intRow
      rw [← hLz, ← List.sum_toFinset _ hnd, ← List.sum_toFinset _ hnd,
        ← List.toFinset_card_of_nodup hnd]
      exact sq_sum_le_card_mul_sum_sq
    have hrewrite : (Lz.length : ℝ) * (Lz.map (fun Γ => intW H d (bDisc b0 τ) Γ ^ 2)).sum =
        (((d : ℝ)⁻¹) ^ l * (Lz.length : ℝ)) *
          ((SCGen.opathsN ord (K.card + 1) K x z).map
            (fun Γ => if Γ.length = l then (d : ℝ) ^ l * intW H d (bDisc b0 τ) Γ ^ 2 else 0)).sum := by
      have hsum_eq : (Lz.map (fun Γ => intW H d (bDisc b0 τ) Γ ^ 2)).sum =
          ((d : ℝ)⁻¹) ^ l * ((SCGen.opathsN ord (K.card + 1) K x z).map
            (fun Γ => if Γ.length = l then (d : ℝ) ^ l * intW H d (bDisc b0 τ) Γ ^ 2 else 0)).sum := by
        rw [hLz]
        unfold SCGen.opaths
        rw [intW_sq_le_sum_filter, ← List.sum_map_mul_left]
        congr 1
        refine List.map_congr_left fun Γ _ => ?_
        split_ifs
        · rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hd_pos.ne', one_pow, one_mul]
        · simp
      rw [hsum_eq]; ring
    have hcnt := intW_sq_le_count (G := H) (d := d) hord (K.card + 1) K x z l
    have hgl := utail_greenLen_long_le H hd hdeg hB0 hB hBT (m := 2 * q) (l := l)
      (by rw [hR0]; omega) (by rw [← hR0]; exact hl) z
    have hsum_nn : 0 ≤ ((SCGen.opathsN ord (K.card + 1) K x z).map
        (fun Γ => if Γ.length = l then (d : ℝ) ^ l * intW H d (bDisc b0 τ) Γ ^ 2 else 0)).sum :=
      covpoint_list_sum_nonneg _ _ fun Γ _ => by split_ifs <;> positivity
    rw [hrewrite] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_right (hcnt.trans hgl) hsum_nn)
  have hroot := intW_sq_le_root (G := H) hd hdeg hb hτ0 hord K.card K x l
  rw [min_eq_left hτ1] at hroot
  have hexp_sq : Real.exp (-(2 * SCAng.scH d * τ)) ^ l = (Real.exp (-(SCAng.scH d * τ)) ^ l) ^ 2 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  have hpow_sq : ((d : ℝ)⁻¹) ^ (2 * q) = (((d : ℝ)⁻¹) ^ q) ^ 2 := by
    rw [← pow_mul, mul_comm q 2]
  calc ∑ z, intRow H d ⟨K, b0, τ, ord⟩ x l z ^ 2
      ≤ ∑ z, (Real.sqrt (2 * B) * ((d : ℝ)⁻¹) ^ (2 * q)) *
          ((SCGen.opathsN ord (K.card + 1) K x z).map
            (fun Γ => if Γ.length = l then (d : ℝ) ^ l * intW H d (bDisc b0 τ) Γ ^ 2 else 0)).sum :=
        Finset.sum_le_sum fun z _ => hz_le z
    _ = (Real.sqrt (2 * B) * ((d : ℝ)⁻¹) ^ (2 * q)) *
          ∑ z, ((SCGen.opathsN ord (K.card + 1) K x z).map
            (fun Γ => if Γ.length = l then (d : ℝ) ^ l * intW H d (bDisc b0 τ) Γ ^ 2 else 0)).sum := by
        rw [← Finset.mul_sum]
    _ ≤ (Real.sqrt (2 * B) * ((d : ℝ)⁻¹) ^ (2 * q)) *
          ((d : ℝ) * (d + 1) * Real.exp (4 * SCAng.scH d) *
            Real.exp (-(2 * SCAng.scH d * τ)) ^ l) :=
        mul_le_mul_of_nonneg_left hroot (by positivity)
    _ = (Real.sqrt (2 * B) * ((d : ℝ) * (d + 1) * Real.exp (4 * SCAng.scH d))) *
          (((d : ℝ)⁻¹) ^ q) ^ 2 * (Real.exp (-(SCAng.scH d * τ)) ^ l) ^ 2 := by
        rw [hpow_sq, hexp_sq]; ring

/-- Elementary exponential bound: `1 / (1 - e^{-u}) ≤ e / u` for `0 < u ≤ 1`. -/
private lemma utail_one_div_one_sub_exp_neg {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    1 / (1 - Real.exp (-u)) ≤ Real.exp 1 / u := by
  have h1 : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have h2 : u * Real.exp (-u) ≤ 1 - Real.exp (-u) := by
    have hpos := Real.exp_pos (-u)
    have hmul : (1 + u) * Real.exp (-u) ≤ Real.exp u * Real.exp (-u) :=
      mul_le_mul_of_nonneg_right h1 hpos.le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
    linarith
  have h3 : u * Real.exp (-1) ≤ 1 - Real.exp (-u) :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hu0.le).trans h2
  have hden : 0 < 1 - Real.exp (-u) := lt_of_lt_of_le (by positivity) h3
  rw [div_le_div_iff₀ hden hu0]
  calc 1 * u = u * Real.exp (-1) * Real.exp 1 := by
        rw [one_mul, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ (1 - Real.exp (-u)) * Real.exp 1 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos 1).le
    _ = Real.exp 1 * (1 - Real.exp (-u)) := mul_comm _ _

/-- Long-length sum over `I` (`|I| ≤ S`, `τ ≥ S^{-6}`): `‖Σ_{n ∈ I} Σ_{l ≥ R₀} intRow‖₂² ≤ C_long² |I| S^{-20}`. -/
private lemma utail_long_sum_sq {d : ℕ} (hd : 2 ≤ d) (H : SimpleGraph V) [DecidableRel H.Adj]
    (hdeg : ∀ v, H.degree v ≤ d + 1) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ u, ∑ y, Walks.greenFn H d u y ^ 2 ≤ B) {b0 : V → ℝ}
    (hb : ∀ v, 0 ≤ b0 v ∧ b0 v ≤ lamc d) {τ : ℝ} (hτ1 : τ ≤ 1)
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord)
    {S : ℕ} (hS : 2 ≤ S) (hτS : ((S : ℝ) ^ 6)⁻¹ ≤ τ)
    (I : Finset ℕ) (hIS : I.card ≤ S) (K : ℕ → Finset V) (x : ℕ → V)
    (hBT : ∀ n ∈ I, BallTree H (x n) (8 * presR0 d S)) :
    ∑ z, (∑ n ∈ I, ∑ l ∈ Ico (presR0 d S) (Fintype.card V),
        intRow H d ⟨K n, b0, τ, ord⟩ (x n) l z) ^ 2 ≤
      (Real.sqrt (Real.sqrt (2 * B) * ((d : ℝ) * (d + 1) * Real.exp (4 * SCAng.scH d))) *
        (Real.exp 1 / SCAng.scH d)) ^ 2 * (I.card : ℝ) * (((S : ℝ) ^ 10)⁻¹) ^ 2 := by
  set C0 := Real.sqrt (Real.sqrt (2 * B) * ((d : ℝ) * (d + 1) * Real.exp (4 * SCAng.scH d))) with hC0
  set q := 50 * (Nat.log d (2 * S) + 1) with hq
  have hSpos : (0 : ℝ) < S := by exact_mod_cast (by omega : 0 < S)
  have hS1 : (1 : ℝ) ≤ S := by exact_mod_cast (by omega : 1 ≤ S)
  have hτ0 : 0 < τ := lt_of_lt_of_le (by positivity) hτS
  have hh_pos : 0 < SCAng.scH d := SCAng.scH_pos hd
  have hh_le1 : SCAng.scH d ≤ 1 := by
    unfold SCAng.scH
    rw [div_le_one (by linarith [lamc_pos hd])]
    linarith [lamc_pos hd]
  have hu0 : 0 < SCAng.scH d * τ := mul_pos hh_pos hτ0
  have hu1 : SCAng.scH d * τ ≤ 1 := by nlinarith
  have hr_lt1 : Real.exp (-(SCAng.scH d * τ)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hgeom_bound : ∑ l ∈ Ico (presR0 d S) (Fintype.card V), Real.exp (-(SCAng.scH d * τ)) ^ l ≤
      (Real.exp 1 / SCAng.scH d) * (S : ℝ) ^ 6 := by
    have h1 := utail_sum_Ico_geom (Real.exp_pos _).le hr_lt1 (presR0 d S) (Fintype.card V)
    have hpow1 : Real.exp (-(SCAng.scH d * τ)) ^ presR0 d S ≤ 1 := pow_le_one₀ (Real.exp_pos _).le hr_lt1.le
    have hden : 0 < 1 - Real.exp (-(SCAng.scH d * τ)) := by linarith
    have h2 : Real.exp (-(SCAng.scH d * τ)) ^ presR0 d S / (1 - Real.exp (-(SCAng.scH d * τ))) ≤
        1 / (1 - Real.exp (-(SCAng.scH d * τ))) := div_le_div_of_nonneg_right hpow1 hden.le
    have h3 := utail_one_div_one_sub_exp_neg hu0 hu1
    have hτinv : τ⁻¹ ≤ (S : ℝ) ^ 6 := by
      rw [inv_le_comm₀ hτ0 (by positivity)]
      exact hτS
    calc ∑ l ∈ Ico (presR0 d S) (Fintype.card V), Real.exp (-(SCAng.scH d * τ)) ^ l
        ≤ 1 / (1 - Real.exp (-(SCAng.scH d * τ))) := h1.trans h2
      _ ≤ Real.exp 1 / (SCAng.scH d * τ) := h3
      _ = (Real.exp 1 / SCAng.scH d) * τ⁻¹ := by rw [div_mul_eq_div_div, div_eq_mul_inv]
      _ ≤ (Real.exp 1 / SCAng.scH d) * (S : ℝ) ^ 6 :=
          mul_le_mul_of_nonneg_left hτinv (by positivity)
  have hq_bound : ((d : ℝ)⁻¹) ^ q ≤ ((S : ℝ) ^ 17)⁻¹ := by
    have hlog : 2 * S < d ^ (Nat.log d (2 * S) + 1) :=
      Nat.lt_pow_succ_log_self (by omega : 1 < d) (2 * S)
    have hSd : (S : ℝ) ≤ (d : ℝ) ^ (Nat.log d (2 * S) + 1) := by
      have : S ≤ d ^ (Nat.log d (2 * S) + 1) := by omega
      exact_mod_cast this
    have h50 : (S : ℝ) ^ 50 ≤ (d : ℝ) ^ q := by
      calc (S : ℝ) ^ 50 ≤ ((d : ℝ) ^ (Nat.log d (2 * S) + 1)) ^ 50 :=
            pow_le_pow_left₀ hSpos.le hSd 50
        _ = (d : ℝ) ^ q := by rw [← pow_mul, hq, mul_comm]
    have h17 : (S : ℝ) ^ 17 ≤ (d : ℝ) ^ q :=
      (pow_le_pow_right₀ hS1 (by norm_num : 17 ≤ 50)).trans h50
    rw [inv_pow]
    exact inv_anti₀ (by positivity) h17
  have hsingle : ∀ n ∈ I, Real.sqrt (∑ z, (∑ l ∈ Ico (presR0 d S) (Fintype.card V),
        intRow H d ⟨K n, b0, τ, ord⟩ (x n) l z) ^ 2) ≤
      (C0 * (Real.exp 1 / SCAng.scH d)) * ((S : ℝ) ^ 11)⁻¹ := by
    intro n hn
    have hm := rd_minkowski (Ico (presR0 d S) (Fintype.card V))
      (fun l z => intRow H d ⟨K n, b0, τ, ord⟩ (x n) l z)
    have hsq := Real.sqrt_le_sqrt hm
    rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)] at hsq
    refine hsq.trans ?_
    have hterm : ∀ l ∈ Ico (presR0 d S) (Fintype.card V),
        Real.sqrt (∑ z, intRow H d ⟨K n, b0, τ, ord⟩ (x n) l z ^ 2) ≤
          (C0 * ((d : ℝ)⁻¹) ^ q) * Real.exp (-(SCAng.scH d * τ)) ^ l := by
      intro l hl
      have hlay := utail_long_single_layer_sq hd H hdeg hB0 hB hb hτ0.le hτ1 hord S (K n) (x n)
        (hBT n hn) (mem_Ico.1 hl).1
      have hnn1 : 0 ≤ Real.sqrt (2 * B) * ((d : ℝ) * (d + 1) * Real.exp (4 * SCAng.scH d)) :=
        mul_nonneg (Real.sqrt_nonneg _) (by positivity)
      have hnn2 : 0 ≤ (((d : ℝ)⁻¹) ^ q) ^ 2 := sq_nonneg _
      calc Real.sqrt (∑ z, intRow H d ⟨K n, b0, τ, ord⟩ (x n) l z ^ 2)
          ≤ Real.sqrt ((Real.sqrt (2 * B) * ((d : ℝ) * (d + 1) * Real.exp (4 * SCAng.scH d))) *
              (((d : ℝ)⁻¹) ^ q) ^ 2 * (Real.exp (-(SCAng.scH d * τ)) ^ l) ^ 2) :=
            Real.sqrt_le_sqrt hlay
        _ = (C0 * ((d : ℝ)⁻¹) ^ q) * Real.exp (-(SCAng.scH d * τ)) ^ l := by
            rw [Real.sqrt_mul (mul_nonneg hnn1 hnn2), Real.sqrt_mul hnn1,
              Real.sqrt_sq (pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg d)) q),
              Real.sqrt_sq (pow_nonneg (Real.exp_pos _).le l)]
    calc ∑ l ∈ Ico (presR0 d S) (Fintype.card V),
          Real.sqrt (∑ z, intRow H d ⟨K n, b0, τ, ord⟩ (x n) l z ^ 2)
        ≤ ∑ l ∈ Ico (presR0 d S) (Fintype.card V),
            (C0 * ((d : ℝ)⁻¹) ^ q) * Real.exp (-(SCAng.scH d * τ)) ^ l :=
          Finset.sum_le_sum hterm
      _ = (C0 * ((d : ℝ)⁻¹) ^ q) *
            ∑ l ∈ Ico (presR0 d S) (Fintype.card V), Real.exp (-(SCAng.scH d * τ)) ^ l := by
          rw [← Finset.mul_sum]
      _ ≤ (C0 * ((S : ℝ) ^ 17)⁻¹) * ((Real.exp 1 / SCAng.scH d) * (S : ℝ) ^ 6) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hq_bound (Real.sqrt_nonneg _))
            hgeom_bound (Finset.sum_nonneg fun _ _ => pow_nonneg (Real.exp_pos _).le _)
            (mul_nonneg (Real.sqrt_nonneg _) (inv_nonneg.2 (pow_nonneg hSpos.le 17)))
      _ = (C0 * (Real.exp 1 / SCAng.scH d)) * ((S : ℝ) ^ 11)⁻¹ := by
          have hS0 : (S : ℝ) ≠ 0 := hSpos.ne'
          field_simp [hS0]
  refine (rd_minkowski I (fun n z => ∑ l ∈ Ico (presR0 d S) (Fintype.card V),
    intRow H d ⟨K n, b0, τ, ord⟩ (x n) l z)).trans ?_
  have hI_le : (I.card : ℝ) ≤ Real.sqrt (I.card : ℝ) * (S : ℝ) := by
    have hsqrt_le : Real.sqrt (I.card : ℝ) ≤ (S : ℝ) := by
      calc Real.sqrt (I.card : ℝ) ≤ Real.sqrt ((S : ℝ) ^ 2) := by
            refine Real.sqrt_le_sqrt ?_
            have h1 : (I.card : ℝ) ≤ (S : ℝ) := by exact_mod_cast hIS
            exact h1.trans (le_self_pow₀ hS1 (by decide))
        _ = (S : ℝ) := Real.sqrt_sq hSpos.le
    calc (I.card : ℝ) = Real.sqrt (I.card : ℝ) * Real.sqrt (I.card : ℝ) :=
          (Real.mul_self_sqrt (Nat.cast_nonneg _)).symm
      _ ≤ Real.sqrt (I.card : ℝ) * (S : ℝ) :=
          mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg _)
  have htot : ∑ n ∈ I, Real.sqrt (∑ z, (∑ l ∈ Ico (presR0 d S) (Fintype.card V),
        intRow H d ⟨K n, b0, τ, ord⟩ (x n) l z) ^ 2) ≤
      (C0 * (Real.exp 1 / SCAng.scH d)) * Real.sqrt (I.card : ℝ) * ((S : ℝ) ^ 10)⁻¹ := by
    calc ∑ n ∈ I, Real.sqrt (∑ z, (∑ l ∈ Ico (presR0 d S) (Fintype.card V),
          intRow H d ⟨K n, b0, τ, ord⟩ (x n) l z) ^ 2)
        ≤ ∑ _n ∈ I, (C0 * (Real.exp 1 / SCAng.scH d)) * ((S : ℝ) ^ 11)⁻¹ :=
          Finset.sum_le_sum hsingle
      _ = (I.card : ℝ) * ((C0 * (Real.exp 1 / SCAng.scH d)) * ((S : ℝ) ^ 11)⁻¹) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Real.sqrt (I.card : ℝ) * (S : ℝ)) *
            ((C0 * (Real.exp 1 / SCAng.scH d)) * ((S : ℝ) ^ 11)⁻¹) :=
          mul_le_mul_of_nonneg_right hI_le (by positivity)
      _ = (C0 * (Real.exp 1 / SCAng.scH d)) * Real.sqrt (I.card : ℝ) * ((S : ℝ) ^ 10)⁻¹ := by
          have hS0 : (S : ℝ) ≠ 0 := hSpos.ne'
          field_simp [hS0]
  calc (∑ n ∈ I, Real.sqrt (∑ z, (∑ l ∈ Ico (presR0 d S) (Fintype.card V),
        intRow H d ⟨K n, b0, τ, ord⟩ (x n) l z) ^ 2)) ^ 2
      ≤ ((C0 * (Real.exp 1 / SCAng.scH d)) * Real.sqrt (I.card : ℝ) * ((S : ℝ) ^ 10)⁻¹) ^ 2 :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _) htot 2
    _ = (C0 * (Real.exp 1 / SCAng.scH d)) ^ 2 * (I.card : ℝ) * (((S : ℝ) ^ 10)⁻¹) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

end l2_bounds

/-! ## §4. Assembly helpers and the node theorem `presc_utail_proof` -/

section assembly

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma utail_sum_Ico_split (f : ℕ → ℝ) {a m b : ℕ} (ham : a ≤ m) :
    ∑ l ∈ Ico a (min m b), f l + ∑ l ∈ Ico m b, f l = ∑ l ∈ Ico a b, f l := by
  by_cases hmb : m ≤ b
  · rw [min_eq_left hmb, Finset.sum_Ico_consecutive _ ham hmb]
  · rw [min_eq_right (by omega), show Ico m b = ∅ from Finset.Ico_eq_empty (by omega),
      Finset.sum_empty, add_zero]

private lemma utail_exp_log87 (R : ℕ) :
    Real.exp (-(Real.log (8 / 7) * (R : ℝ))) = (7 / 8 : ℝ) ^ R := by
  rw [show -(Real.log (8 / 7) * (R : ℝ)) = (R : ℝ) * (-Real.log (8 / 7)) by ring,
    Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 8 / 7)]
  norm_num

private lemma utail_goal2_subset {d : ℕ} (hd : 2 ≤ d) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d + 1) (T : Finset V) (b : V → ℝ)
    (hb : ∀ x ∈ T, 0 < b x ∧ b x ≤ lamc d) (S : ℕ) (L : PresList V) (ε : ℝ) (kt : ℕ → ℕ)
    (A : Finset V) (k : ℕ) (hst : PrescState d G T b S L ε kt A k)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ u, ∑ y, Walks.greenFn (restr G T) d u y ^ 2 ≤ B)
    (hτS : ((S : ℝ) ^ 6)⁻¹ ≤ SCClock.gridT ε k) {R : ℕ} (hRR0 : R < presR0 d S)
    {I : Finset ℕ} (hI : I ⊆ presAct L kt k) :
    let C0 := (d : ℝ) * ((1 + lamc d) ^ (d + 1) + lamc d)
    let Croot := (d : ℝ) * (d + 1) * Real.exp (4 * SCAng.scH d)
    let Cshort := C0 ^ 2 * (256 * Croot)
    let Clong := C0 ^ 2 * (Real.sqrt (Real.sqrt (2 * B) * Croot) * (Real.exp 1 / SCAng.scH d)) ^ 2
    ∑ z, (∑ n ∈ I,
        if (R : ℕ∞) < (restr G T).edist (L.x n) z then |presU (presM G T b ε) L n A k z| else 0) ^ 2 ≤
      2 * (Cshort + Clong) * (I.card : ℝ) *
        (Real.exp (-(Real.log (8 / 7) * R)) + ((S : ℝ) ^ 10)⁻¹) ^ 2 := by
  intro C0 Croot Cshort Clong
  obtain ⟨⟨hS2, hNS, -, -, hBT_all, hsep_all⟩, -, hε0, hε1, htk, -, -⟩ := id hst
  set M := presM G T b ε
  set H := restr G T
  set τ := SCClock.gridT ε k
  set act := presAct L kt k
  set ord : Finset V → V → List V := fun R' v => ((R'.erase v).filter (H.Adj v)).toList
  have hord : SCGen.IsSlotOrder H ord := SCGen.isSlotOrder_canon (G := H)
  have hdegH : ∀ v, H.degree v ≤ d + 1 := fun v => (utail_restr_degree_le G T v).trans (hdeg v)
  have hb0 : ∀ v, 0 ≤ utailB T b v ∧ utailB T b v ≤ lamc d := utail_b_bounds hd T b hb
  have hτ0 : 0 ≤ τ := utail_gridT_nonneg hε0 hε1 k
  have hact_lt : ∀ n ∈ act, n < L.N := fun n hn => mem_range.1 (mem_filter.1 hn).1
  have hIS : I.card ≤ S :=
    (Finset.card_le_card hI).trans ((Finset.card_le_card (filter_subset _ _)).trans (by simp [hNS]))
  have hlc : 0 < lamc d := lamc_pos hd
  have hC0_nn : 0 ≤ C0 := by positivity
  have hCroot_nn : 0 ≤ Croot := by positivity
  set F₁ : V → ℝ := fun z => C0 * ∑ n ∈ I, ∑ l ∈ Ico (R + 1) (min (presR0 d S) (Fintype.card V)),
    intRow H d ⟨presK M L n A, utailB T b, τ, ord⟩ (L.x n) l z
  set F₂ : V → ℝ := fun z => C0 * ∑ n ∈ I, ∑ l ∈ Ico (presR0 d S) (Fintype.card V),
    intRow H d ⟨presK M L n A, utailB T b, τ, ord⟩ (L.x n) l z
  have hpt : ∀ z, ∑ n ∈ I,
      (if (R : ℕ∞) < H.edist (L.x n) z then |presU M L n A k z| else 0) ≤ F₁ z + F₂ z := by
    intro z
    have hsplit : F₁ z + F₂ z = C0 * ∑ n ∈ I, ∑ l ∈ Ico (R + 1) (Fintype.card V),
        intRow H d ⟨presK M L n A, utailB T b, τ, ord⟩ (L.x n) l z := by
      simp only [F₁, F₂, ← mul_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun n _ => utail_sum_Ico_split _ (by omega)
    rw [hsplit, Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    split_ifs with hed
    · exact utail_presU_gt_edist_le hd G hdeg T b hb S L ε kt A k hst (hI hn) hord R hed
    · exact mul_nonneg hC0_nn (Finset.sum_nonneg fun l _ =>
        rd_intRow_nonneg (G := H) (fun v => (hb0 v).1) _ rfl (L.x n) l z)
  have hshort : ∑ z, (∑ n ∈ I, ∑ l ∈ Ico (R + 1) (min (presR0 d S) (Fintype.card V)),
        intRow H d ⟨presK M L n A, utailB T b, τ, ord⟩ (L.x n) l z) ^ 2 ≤
      256 * Croot * (I.card : ℝ) * ((7 / 8 : ℝ) ^ (R + 1)) ^ 2 := by
    refine utail_short_sum_sq hd H hdegH hb0 hτ0 hord I (fun n => presK M L n A) L.x
      (R + 1) (min (presR0 d S) (Fintype.card V)) ?_ ?_
    · intro h hh n hn
      have hlt : h < presR0 d S := lt_of_lt_of_le (mem_Ico.1 hh).2 (min_le_left _ _)
      exact utail_ballTree_mono (by omega) (hBT_all n (hact_lt n (hI hn)))
    · intro h hh n₁ hn₁ n₂ hn₂ hed
      have hlt : h < presR0 d S := lt_of_lt_of_le (mem_Ico.1 hh).2 (min_le_left _ _)
      have hsep := hsep_all n₁ (hact_lt n₁ (hI hn₁)) n₂ (hact_lt n₂ (hI hn₂))
      have hmin_le : min (n₁ - n₂ + (n₂ - n₁)) (8 * presR0 d S) ≤ 2 * h := by
        exact_mod_cast hsep.trans hed
      omega
  have hlong := utail_long_sum_sq hd H hdegH hB0 hB hb0 htk hord hS2 hτS I hIS
    (fun n => presK M L n A) L.x (fun n hn => hBT_all n (hact_lt n (hI hn)))
  have h78 : ((7 / 8 : ℝ) ^ (R + 1)) ^ 2 ≤ Real.exp (-(Real.log (8 / 7) * R)) ^ 2 := by
    rw [utail_exp_log87 R]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 8) R]
  have hF₁ : ∑ z, F₁ z ^ 2 ≤ Cshort * (I.card : ℝ) * Real.exp (-(Real.log (8 / 7) * R)) ^ 2 := by
    calc ∑ z, F₁ z ^ 2 = C0 ^ 2 * ∑ z, (∑ n ∈ I,
            ∑ l ∈ Ico (R + 1) (min (presR0 d S) (Fintype.card V)),
              intRow H d ⟨presK M L n A, utailB T b, τ, ord⟩ (L.x n) l z) ^ 2 := by
          simp only [F₁, mul_pow, ← Finset.mul_sum]
      _ ≤ C0 ^ 2 * (256 * Croot * (I.card : ℝ) * ((7 / 8 : ℝ) ^ (R + 1)) ^ 2) :=
          mul_le_mul_of_nonneg_left hshort (sq_nonneg _)
      _ ≤ C0 ^ 2 * (256 * Croot * (I.card : ℝ) * Real.exp (-(Real.log (8 / 7) * R)) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h78 (by positivity)) (sq_nonneg _)
      _ = Cshort * (I.card : ℝ) * Real.exp (-(Real.log (8 / 7) * R)) ^ 2 := by ring
  have hF₂ : ∑ z, F₂ z ^ 2 ≤ Clong * (I.card : ℝ) * (((S : ℝ) ^ 10)⁻¹) ^ 2 := by
    calc ∑ z, F₂ z ^ 2 = C0 ^ 2 * ∑ z, (∑ n ∈ I, ∑ l ∈ Ico (presR0 d S) (Fintype.card V),
            intRow H d ⟨presK M L n A, utailB T b, τ, ord⟩ (L.x n) l z) ^ 2 := by
          simp only [F₂, mul_pow, ← Finset.mul_sum]
      _ ≤ C0 ^ 2 * ((Real.sqrt (Real.sqrt (2 * B) * Croot) * (Real.exp 1 / SCAng.scH d)) ^ 2 *
            (I.card : ℝ) * (((S : ℝ) ^ 10)⁻¹) ^ 2) :=
          mul_le_mul_of_nonneg_left hlong (sq_nonneg _)
      _ = Clong * (I.card : ℝ) * (((S : ℝ) ^ 10)⁻¹) ^ 2 := by ring
  have hsq_le : Real.exp (-(Real.log (8 / 7) * R)) ^ 2 + (((S : ℝ) ^ 10)⁻¹) ^ 2 ≤
      (Real.exp (-(Real.log (8 / 7) * R)) + ((S : ℝ) ^ 10)⁻¹) ^ 2 := by
    have h1 : 0 ≤ Real.exp (-(Real.log (8 / 7) * R)) := (Real.exp_pos _).le
    have h2 : 0 ≤ ((S : ℝ) ^ 10)⁻¹ := by positivity
    nlinarith
  have hCshort0 : 0 ≤ Cshort := by positivity
  have hClong0 : 0 ≤ Clong := by positivity
  calc ∑ z, (∑ n ∈ I, if (R : ℕ∞) < H.edist (L.x n) z then |presU M L n A k z| else 0) ^ 2
      ≤ ∑ z, (F₁ z + F₂ z) ^ 2 :=
        Finset.sum_le_sum fun z _ =>
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity) (hpt z) 2
    _ ≤ ∑ z, (2 * F₁ z ^ 2 + 2 * F₂ z ^ 2) :=
        Finset.sum_le_sum fun z _ => rd_sq_add_le (F₁ z) (F₂ z)
    _ = 2 * ∑ z, F₁ z ^ 2 + 2 * ∑ z, F₂ z ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 2 * (Cshort * (I.card : ℝ) * Real.exp (-(Real.log (8 / 7) * R)) ^ 2) +
          2 * (Clong * (I.card : ℝ) * (((S : ℝ) ^ 10)⁻¹) ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hF₁ zero_le_two)
          (mul_le_mul_of_nonneg_left hF₂ zero_le_two)
    _ ≤ 2 * (Cshort + Clong) * (I.card : ℝ) *
          (Real.exp (-(Real.log (8 / 7) * R)) ^ 2 + (((S : ℝ) ^ 10)⁻¹) ^ 2) := by
        have hcross1 : 0 ≤ 2 * Cshort * (I.card : ℝ) * (((S : ℝ) ^ 10)⁻¹) ^ 2 := by positivity
        have hcross2 : 0 ≤ 2 * Clong * (I.card : ℝ) * Real.exp (-(Real.log (8 / 7) * R)) ^ 2 := by
          positivity
        linarith
    _ ≤ 2 * (Cshort + Clong) * (I.card : ℝ) *
          (Real.exp (-(Real.log (8 / 7) * R)) + ((S : ℝ) ^ 10)⁻¹) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq_le (by positivity)

private lemma utail_goal3_subset {d : ℕ} (hd : 2 ≤ d) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d + 1) (T : Finset V) (b : V → ℝ)
    (hb : ∀ x ∈ T, 0 < b x ∧ b x ≤ lamc d) (S : ℕ) (L : PresList V) (ε : ℝ) (kt : ℕ → ℕ)
    (A : Finset V) (k : ℕ) (hst : PrescState d G T b S L ε kt A k)
    (htree : PrescTreeCase G T L) (R : ℕ) {I : Finset ℕ} (hI : I ⊆ presAct L kt k) :
    let C0 := (d : ℝ) * ((1 + lamc d) ^ (d + 1) + lamc d)
    let Croot := (d : ℝ) * (d + 1) * Real.exp (4 * SCAng.scH d)
    let Cshort := C0 ^ 2 * (256 * Croot)
    ∑ z, (∑ n ∈ I,
        if (R : ℕ∞) < (restr G T).edist (L.x n) z then |presU (presM G T b ε) L n A k z| else 0) ^ 2 ≤
      Cshort * (I.card : ℝ) * Real.exp (-(Real.log (8 / 7) * R)) ^ 2 := by
  intro C0 Croot Cshort
  obtain ⟨-, -, hε0, hε1, -, -, -⟩ := id hst
  set M := presM G T b ε
  set H := restr G T
  set τ := SCClock.gridT ε k
  set act := presAct L kt k
  set ord : Finset V → V → List V := fun R' v => ((R'.erase v).filter (H.Adj v)).toList
  have hord : SCGen.IsSlotOrder H ord := SCGen.isSlotOrder_canon (G := H)
  have hdegH : ∀ v, H.degree v ≤ d + 1 := fun v => (utail_restr_degree_le G T v).trans (hdeg v)
  have hb0 : ∀ v, 0 ≤ utailB T b v ∧ utailB T b v ≤ lamc d := utail_b_bounds hd T b hb
  have hτ0 : 0 ≤ τ := utail_gridT_nonneg hε0 hε1 k
  have hact_lt : ∀ n ∈ act, n < L.N := fun n hn => mem_range.1 (mem_filter.1 hn).1
  have hlc : 0 < lamc d := lamc_pos hd
  have hC0_nn : 0 ≤ C0 := by positivity
  have hCroot_nn : 0 ≤ Croot := by positivity
  set F : V → ℝ := fun z => C0 * ∑ n ∈ I, ∑ l ∈ Ico (R + 1) (Fintype.card V),
    intRow H d ⟨presK M L n A, utailB T b, τ, ord⟩ (L.x n) l z
  have hpt : ∀ z, ∑ n ∈ I,
      (if (R : ℕ∞) < H.edist (L.x n) z then |presU M L n A k z| else 0) ≤ F z := by
    intro z
    rw [show F z = ∑ n ∈ I, C0 * ∑ l ∈ Ico (R + 1) (Fintype.card V),
      intRow H d ⟨presK M L n A, utailB T b, τ, ord⟩ (L.x n) l z by simp [F, Finset.mul_sum]]
    refine Finset.sum_le_sum fun n hn => ?_
    split_ifs with hed
    · exact utail_presU_gt_edist_le hd G hdeg T b hb S L ε kt A k hst (hI hn) hord R hed
    · exact mul_nonneg hC0_nn (Finset.sum_nonneg fun l _ =>
        rd_intRow_nonneg (G := H) (fun v => (hb0 v).1) _ rfl (L.x n) l z)
  have hsum_tree := utail_short_sum_sq hd H hdegH hb0 hτ0 hord I (fun n => presK M L n A) L.x
    (R + 1) (Fintype.card V)
    (fun h _ n _ => utail_ballTree_of_acyclic htree.1 (L.x n) h)
    (fun h _ n₁ hn₁ n₂ hn₂ hed => by
      have hsep := htree.2 n₁ (hact_lt n₁ (hI hn₁)) n₂ (hact_lt n₂ (hI hn₂))
      exact_mod_cast hsep.trans hed)
  have h78 : ((7 / 8 : ℝ) ^ (R + 1)) ^ 2 ≤ Real.exp (-(Real.log (8 / 7) * R)) ^ 2 := by
    rw [utail_exp_log87 R]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 8) R]
  calc ∑ z, (∑ n ∈ I, if (R : ℕ∞) < H.edist (L.x n) z then |presU M L n A k z| else 0) ^ 2
      ≤ ∑ z, F z ^ 2 :=
        Finset.sum_le_sum fun z _ =>
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity) (hpt z) 2
    _ = C0 ^ 2 * ∑ z, (∑ n ∈ I, ∑ l ∈ Ico (R + 1) (Fintype.card V),
          intRow H d ⟨presK M L n A, utailB T b, τ, ord⟩ (L.x n) l z) ^ 2 := by
        simp only [F, mul_pow, ← Finset.mul_sum]
    _ ≤ C0 ^ 2 * (256 * Croot * (I.card : ℝ) * ((7 / 8 : ℝ) ^ (R + 1)) ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_tree (sq_nonneg _)
    _ = Cshort * (I.card : ℝ) * ((7 / 8 : ℝ) ^ (R + 1)) ^ 2 := by ring
    _ ≤ Cshort * (I.card : ℝ) * Real.exp (-(Real.log (8 / 7) * R)) ^ 2 :=
        mul_le_mul_of_nonneg_left h78 (by positivity)

private lemma utail_goal1 {d : ℕ} (hd : 2 ≤ d) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d + 1) (T : Finset V) (b : V → ℝ)
    (hb : ∀ x ∈ T, 0 < b x ∧ b x ≤ lamc d) (S : ℕ) (L : PresList V) (ε : ℝ) (kt : ℕ → ℕ)
    (A : Finset V) (k : ℕ) (hst : PrescState d G T b S L ε kt A k)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ u, ∑ y, Walks.greenFn (restr G T) d u y ^ 2 ≤ B)
    (hτS : ((S : ℝ) ^ 6)⁻¹ ≤ SCClock.gridT ε k) :
    let Cself := ((1 + lamc d) ^ (d + 1) + lamc d) * Real.exp 1 / lamc d
    let C0 := (d : ℝ) * ((1 + lamc d) ^ (d + 1) + lamc d)
    let Croot := (d : ℝ) * (d + 1) * Real.exp (4 * SCAng.scH d)
    let Cshort := C0 ^ 2 * (256 * Croot)
    let Clong := C0 ^ 2 * (Real.sqrt (Real.sqrt (2 * B) * Croot) * (Real.exp 1 / SCAng.scH d)) ^ 2
    ∑ z, (∑ n ∈ presAct L kt k, |presU (presM G T b ε) L n A k z|) ^ 2 ≤
      3 * (Cself ^ 2 + Cshort + Clong) * ((presAct L kt k).card : ℝ) := by
  intro Cself C0 Croot Cshort Clong
  obtain ⟨⟨hS2, hNS, -, hxinj, hBT_all, hsep_all⟩, -, hε0, hε1, htk, -, -⟩ := id hst
  set M := presM G T b ε
  set H := restr G T
  set τ := SCClock.gridT ε k
  set act := presAct L kt k
  set ord : Finset V → V → List V := fun R' v => ((R'.erase v).filter (H.Adj v)).toList
  have hord : SCGen.IsSlotOrder H ord := SCGen.isSlotOrder_canon (G := H)
  have hdegH : ∀ v, H.degree v ≤ d + 1 := fun v => (utail_restr_degree_le G T v).trans (hdeg v)
  have hb0 : ∀ v, 0 ≤ utailB T b v ∧ utailB T b v ≤ lamc d := utail_b_bounds hd T b hb
  have hτ0 : 0 ≤ τ := utail_gridT_nonneg hε0 hε1 k
  have hact_lt : ∀ n ∈ act, n < L.N := fun n hn => mem_range.1 (mem_filter.1 hn).1
  have hact_le_S : act.card ≤ S :=
    (Finset.card_le_card (filter_subset _ _)).trans (by simp [hNS])
  have hR0_pos : 1 ≤ presR0 d S := by unfold presR0; omega
  have hlc : 0 < lamc d := lamc_pos hd
  have hC0_nn : 0 ≤ C0 := by positivity
  have hCroot_nn : 0 ≤ Croot := by positivity
  set F₀ : V → ℝ := fun z => ∑ n ∈ act, if L.x n = z then |presU M L n A k z| else 0
  set F₁ : V → ℝ := fun z => C0 * ∑ n ∈ act, ∑ l ∈ Ico 1 (min (presR0 d S) (Fintype.card V)),
    intRow H d ⟨presK M L n A, utailB T b, τ, ord⟩ (L.x n) l z
  set F₂ : V → ℝ := fun z => C0 * ∑ n ∈ act, ∑ l ∈ Ico (presR0 d S) (Fintype.card V),
    intRow H d ⟨presK M L n A, utailB T b, τ, ord⟩ (L.x n) l z
  have hpt : ∀ z, ∑ n ∈ act, |presU M L n A k z| ≤ F₀ z + F₁ z + F₂ z := by
    intro z
    have h12 : F₁ z + F₂ z = C0 * ∑ n ∈ act, ∑ l ∈ Ico 1 (Fintype.card V),
        intRow H d ⟨presK M L n A, utailB T b, τ, ord⟩ (L.x n) l z := by
      simp only [F₁, F₂, ← mul_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun n _ => utail_sum_Ico_split _ hR0_pos
    rw [add_assoc, h12, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun n hn => ?_
    by_cases hxz : L.x n = z
    · rw [if_pos hxz]
      have hnn : 0 ≤ C0 * ∑ l ∈ Ico 1 (Fintype.card V),
          intRow H d ⟨presK M L n A, utailB T b, τ, ord⟩ (L.x n) l z :=
        mul_nonneg hC0_nn (Finset.sum_nonneg fun l _ =>
          rd_intRow_nonneg (G := H) (fun v => (hb0 v).1) _ rfl (L.x n) l z)
      linarith
    · rw [if_neg hxz, zero_add]
      have hed0 : (0 : ℕ∞) < H.edist (L.x n) z :=
        pos_iff_ne_zero.2 (H.edist_eq_zero_iff.ne.2 hxz)
      exact utail_presU_gt_edist_le hd G hdeg T b hb S L ε kt A k hst hn hord 0 hed0
  have hF₀ : ∑ z, F₀ z ^ 2 ≤ Cself ^ 2 * (act.card : ℝ) := by
    have hcard1 : ∀ z, (act.filter (fun n => L.x n = z)).card ≤ 1 := by
      intro z
      rw [Finset.card_le_one]
      intro n₁ h₁ n₂ h₂
      simp only [mem_filter] at h₁ h₂
      exact hxinj n₁ (hact_lt n₁ h₁.1) n₂ (hact_lt n₂ h₂.1) (h₁.2.trans h₂.2.symm)
    have hz_le : ∀ z, F₀ z ^ 2 ≤ ∑ n ∈ act, if L.x n = z then presU M L n A k z ^ 2 else 0 := by
      intro z
      have heq : F₀ z = ∑ n ∈ act.filter (fun n => L.x n = z), |presU M L n A k z| := by
        simp [F₀, Finset.sum_filter]
      rw [heq]
      calc (∑ n ∈ act.filter (fun n => L.x n = z), |presU M L n A k z|) ^ 2
          ≤ ((act.filter (fun n => L.x n = z)).card : ℝ) *
              ∑ n ∈ act.filter (fun n => L.x n = z), |presU M L n A k z| ^ 2 :=
            sq_sum_le_card_mul_sum_sq
        _ ≤ (1 : ℝ) * ∑ n ∈ act.filter (fun n => L.x n = z), presU M L n A k z ^ 2 := by
            simp only [sq_abs]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard1 z)
              (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        _ = ∑ n ∈ act, if L.x n = z then presU M L n A k z ^ 2 else 0 := by
            rw [one_mul, Finset.sum_filter]
    calc ∑ z, F₀ z ^ 2
        ≤ ∑ z, ∑ n ∈ act, if L.x n = z then presU M L n A k z ^ 2 else 0 :=
          Finset.sum_le_sum fun z _ => hz_le z
      _ = ∑ n ∈ act, ∑ z, if L.x n = z then presU M L n A k z ^ 2 else 0 := Finset.sum_comm
      _ = ∑ n ∈ act, presU M L n A k (L.x n) ^ 2 :=
          Finset.sum_congr rfl fun n _ => by simp
      _ ≤ ∑ _n ∈ act, Cself ^ 2 := by
          refine Finset.sum_le_sum fun n hn => ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _)
            (utail_presU_self hd G hdeg T b hb S L ε kt A k hst hn) 2
      _ = Cself ^ 2 * (act.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hshort : ∑ z, (∑ n ∈ act, ∑ l ∈ Ico 1 (min (presR0 d S) (Fintype.card V)),
        intRow H d ⟨presK M L n A, utailB T b, τ, ord⟩ (L.x n) l z) ^ 2 ≤
      256 * Croot * (act.card : ℝ) * ((7 / 8 : ℝ) ^ 1) ^ 2 := by
    refine utail_short_sum_sq hd H hdegH hb0 hτ0 hord act (fun n => presK M L n A) L.x
      1 (min (presR0 d S) (Fintype.card V)) ?_ ?_
    · intro h hh n hn
      have hlt : h < presR0 d S := lt_of_lt_of_le (mem_Ico.1 hh).2 (min_le_left _ _)
      exact utail_ballTree_mono (by omega) (hBT_all n (hact_lt n hn))
    · intro h hh n₁ hn₁ n₂ hn₂ hed
      have hlt : h < presR0 d S := lt_of_lt_of_le (mem_Ico.1 hh).2 (min_le_left _ _)
      have hsep := hsep_all n₁ (hact_lt n₁ hn₁) n₂ (hact_lt n₂ hn₂)
      have hmin_le : min (n₁ - n₂ + (n₂ - n₁)) (8 * presR0 d S) ≤ 2 * h := by
        exact_mod_cast hsep.trans hed
      omega
  have hF₁ : ∑ z, F₁ z ^ 2 ≤ Cshort * (act.card : ℝ) := by
    have h78 : ((7 / 8 : ℝ) ^ 1) ^ 2 ≤ 1 := by norm_num
    calc ∑ z, F₁ z ^ 2 = C0 ^ 2 * ∑ z, (∑ n ∈ act,
            ∑ l ∈ Ico 1 (min (presR0 d S) (Fintype.card V)),
              intRow H d ⟨presK M L n A, utailB T b, τ, ord⟩ (L.x n) l z) ^ 2 := by
          simp only [F₁, mul_pow, ← Finset.mul_sum]
      _ ≤ C0 ^ 2 * (256 * Croot * (act.card : ℝ) * ((7 / 8 : ℝ) ^ 1) ^ 2) :=
          mul_le_mul_of_nonneg_left hshort (sq_nonneg _)
      _ ≤ C0 ^ 2 * (256 * Croot * (act.card : ℝ) * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h78 (by positivity)) (sq_nonneg _)
      _ = Cshort * (act.card : ℝ) := by ring
  have hlong := utail_long_sum_sq hd H hdegH hB0 hB hb0 htk hord hS2 hτS act hact_le_S
    (fun n => presK M L n A) L.x (fun n hn => hBT_all n (hact_lt n hn))
  have hF₂ : ∑ z, F₂ z ^ 2 ≤ Clong * (act.card : ℝ) := by
    have hS10 : (((S : ℝ) ^ 10)⁻¹) ^ 2 ≤ 1 := by
      have hS1 : (1 : ℝ) ≤ (S : ℝ) ^ 10 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ S))
      exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hS1)
    calc ∑ z, F₂ z ^ 2 = C0 ^ 2 * ∑ z, (∑ n ∈ act, ∑ l ∈ Ico (presR0 d S) (Fintype.card V),
            intRow H d ⟨presK M L n A, utailB T b, τ, ord⟩ (L.x n) l z) ^ 2 := by
          simp only [F₂, mul_pow, ← Finset.mul_sum]
      _ ≤ C0 ^ 2 * ((Real.sqrt (Real.sqrt (2 * B) * Croot) * (Real.exp 1 / SCAng.scH d)) ^ 2 *
            (act.card : ℝ) * (((S : ℝ) ^ 10)⁻¹) ^ 2) :=
          mul_le_mul_of_nonneg_left hlong (sq_nonneg _)
      _ ≤ C0 ^ 2 * ((Real.sqrt (Real.sqrt (2 * B) * Croot) * (Real.exp 1 / SCAng.scH d)) ^ 2 *
            (act.card : ℝ) * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS10 (by positivity)) (sq_nonneg _)
      _ = Clong * (act.card : ℝ) := by ring
  have h3sq : ∀ a b c' : ℝ, (a + b + c') ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c' ^ 2 := by
    intro a b c'; nlinarith [sq_nonneg (a - b), sq_nonneg (b - c'), sq_nonneg (c' - a)]
  calc ∑ z, (∑ n ∈ act, |presU M L n A k z|) ^ 2
      ≤ ∑ z, (F₀ z + F₁ z + F₂ z) ^ 2 :=
        Finset.sum_le_sum fun z _ =>
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) (hpt z) 2
    _ ≤ ∑ z, (3 * F₀ z ^ 2 + 3 * F₁ z ^ 2 + 3 * F₂ z ^ 2) :=
        Finset.sum_le_sum fun z _ => h3sq (F₀ z) (F₁ z) (F₂ z)
    _ = 3 * ∑ z, F₀ z ^ 2 + 3 * ∑ z, F₁ z ^ 2 + 3 * ∑ z, F₂ z ^ 2 := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ 3 * (Cself ^ 2 * (act.card : ℝ)) + 3 * (Cshort * (act.card : ℝ)) +
          3 * (Clong * (act.card : ℝ)) := by linarith
    _ = 3 * (Cself ^ 2 + Cshort + Clong) * (act.card : ℝ) := by ring

end assembly

/-- [PRESC-U-TAIL] clocks.md §6.1 (C20)–(C21); prescribed.tex (uvtails), Lemma `treesigndrift`. -/
theorem presc_utail_proof {d : ℕ} (hd : 2 ≤ d) : PrescUTailStmt d := by
  obtain ⟨B_raw, hB_raw⟩ := Walks.green_square_sum.{0} d hd
  set B := max B_raw 0
  have hB0 : 0 ≤ B := le_max_right _ _
  have hB : ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj],
      (∀ v, H.degree v ≤ d + 1) → ∀ u, ∑ y, Walks.greenFn H d u y ^ 2 ≤ B :=
    fun V _ _ H _ hdeg u => (hB_raw V H hdeg u).trans (le_max_left _ _)
  set Cself := ((1 + lamc d) ^ (d + 1) + lamc d) * Real.exp 1 / lamc d
  set C0 := (d : ℝ) * ((1 + lamc d) ^ (d + 1) + lamc d)
  set Croot := (d : ℝ) * (d + 1) * Real.exp (4 * SCAng.scH d)
  set Cshort := C0 ^ 2 * (256 * Croot)
  set Clong := C0 ^ 2 * (Real.sqrt (Real.sqrt (2 * B) * Croot) * (Real.exp 1 / SCAng.scH d)) ^ 2
  set C := 3 * (Cself ^ 2 + Cshort + Clong)
  have hlc : 0 < lamc d := lamc_pos hd
  have hCshort0 : 0 ≤ Cshort := by positivity
  have hClong0 : 0 ≤ Clong := by positivity
  have hC0' : 0 ≤ C := by positivity
  refine ⟨C, Real.log (8 / 7), hC0', Real.log_pos (by norm_num), ?_⟩
  intro V _ _ G _ hdeg T b hb S L ε kt A k hst
  have hdegH : ∀ v, (restr G T).degree v ≤ d + 1 :=
    fun v => (utail_restr_degree_le G T v).trans (hdeg v)
  have hBH := hB V (restr G T) hdegH
  have h2leC : 2 * (Cshort + Clong) ≤ C := by dsimp [C]; nlinarith [sq_nonneg Cself]
  have hSleC : Cshort ≤ C := by dsimp [C]; nlinarith [sq_nonneg Cself]
  refine ⟨fun hτS => utail_goal1 hd G hdeg T b hb S L ε kt A k hst hB0 hBH hτS, ?_, ?_⟩
  · intro hτS R _ hRR0
    constructor
    · refine (utail_goal2_subset hd G hdeg T b hb S L ε kt A k hst hB0 hBH hτS hRR0 Subset.rfl).trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h2leC (Nat.cast_nonneg _)) (sq_nonneg _)
    · intro n hn
      have h1 := (utail_goal2_subset hd G hdeg T b hb S L ε kt A k hst hB0 hBH hτS hRR0
        (Finset.singleton_subset_iff.2 hn)).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h2leC (Nat.cast_nonneg _)) (sq_nonneg _))
      simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, mul_one] at h1
      refine (le_of_eq (Finset.sum_congr rfl fun z _ => ?_)).trans h1
      split_ifs <;> simp [sq_abs]
  · intro htree _ _ R _
    constructor
    · refine (utail_goal3_subset hd G hdeg T b hb S L ε kt A k hst htree R Subset.rfl).trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hSleC (Nat.cast_nonneg _)) (sq_nonneg _)
    · intro n hn
      have h1 := (utail_goal3_subset hd G hdeg T b hb S L ε kt A k hst htree R
        (Finset.singleton_subset_iff.2 hn)).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hSleC (Nat.cast_nonneg _)) (sq_nonneg _))
      simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, mul_one] at h1
      refine (le_of_eq (Finset.sum_congr rfl fun z _ => ?_)).trans h1
      split_ifs <;> simp [sq_abs]

end N
end SM
end SCClkSib
end CritFPTAS
