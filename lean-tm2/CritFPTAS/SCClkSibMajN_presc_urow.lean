import CritFPTAS.SCClkSibMajDefs
import CritFPTAS.scclkrowsFinal
import CritFPTAS.Walks
import CritFPTAS.SCPos0Mono
import CritFPTAS.SCTransportN_sop_l1
import CritFPTAS.SCTransportN_v_bundle_node

/-!
# SIB-MAJ node `presc_urow` (PRESC-U-ROW): proof

Frozen statement: `SCClkSibMajNodes.lean:39` (`N.presc_urow`, type `PrescURowStmt d`).
Sources: `proof/clocks.md:253-279` (C19)–(C20); `paper/parts/prescribed.tex:60-92` (Lemma `truncdrift`,
(uvrow), `sup_z A_z ≤ C`).
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCClkSib
namespace SM
namespace N

open Finset SimpleGraph SCClkRows SCClkRows.NP

/-! ## Elementary real inequalities -/

section real_helpers

/-- Subadditivity of `x ↦ x ^ β` for `0 < β ≤ 1`. -/
private theorem rpow_add_le_add_rpow {a b β : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) : (a + b) ^ β ≤ a ^ β + b ^ β := by
  by_cases hab : a + b = 0
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    simp [ha0, hb0, Real.zero_rpow hβ0.ne']
  · have habp : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hab)
    have hunit : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t ≤ t ^ β := by
      intro t ht0 ht1
      by_cases ht : t = 0
      · simp [ht, Real.zero_rpow hβ0.ne']
      · have htp : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
        calc t = t ^ (1 : ℝ) := (Real.rpow_one t).symm
          _ ≤ t ^ β := Real.rpow_le_rpow_of_exponent_ge htp ht1 hβ1
    have h1 := hunit (a / (a + b)) (div_nonneg ha habp.le) ((div_le_one habp).2 (by linarith))
    have h2 := hunit (b / (a + b)) (div_nonneg hb habp.le) ((div_le_one habp).2 (by linarith))
    rw [Real.div_rpow ha habp.le] at h1
    rw [Real.div_rpow hb habp.le] at h2
    have hsum : (1 : ℝ) ≤ (a ^ β + b ^ β) / (a + b) ^ β := by
      have e : a / (a + b) + b / (a + b) = 1 := by field_simp
      rw [← e, add_div]
      linarith
    have hpowp : 0 < (a + b) ^ β := Real.rpow_pos_of_pos habp β
    rwa [one_le_div hpowp] at hsum

/-- `(a ^ k) ^ β = (a ^ β) ^ k` for `0 ≤ a`. -/
private theorem pow_rpow_comm {a β : ℝ} (ha : 0 ≤ a) (k : ℕ) :
    (a ^ k) ^ β = (a ^ β) ^ k := by
  rw [← Real.rpow_natCast a k, ← Real.rpow_mul ha, mul_comm, Real.rpow_mul ha, Real.rpow_natCast]

/-- Finite geometric sum upper bound for `0 ≤ r < 1`. -/
private theorem sum_geom_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ h ∈ range N, r ^ h ≤ (1 - r)⁻¹ := by
  have h1r : 0 < 1 - r := by linarith
  have hid : (1 - r) * ∑ h ∈ range N, r ^ h = 1 - r ^ N := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  have hrN : 0 ≤ r ^ N := pow_nonneg hr0 N
  rw [inv_eq_one_div, le_div_iff₀ h1r]
  linarith

/-- Finite linear-geometric sum `Σ_{h<N} (2h+1) r^h ≤ (1+r)/(1-r)^2` for `0 ≤ r < 1`. -/
private theorem sum_linear_geom_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ h ∈ range N, ((2 * h + 1 : ℕ) : ℝ) * r ^ h ≤ (1 + r) / (1 - r) ^ 2 := by
  have h1r : 0 < 1 - r := by linarith
  have hid : (1 - r) * ∑ h ∈ range N, (h : ℝ) * r ^ h + (N : ℝ) * r ^ N =
      r * ∑ h ∈ range N, r ^ h := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, mul_add]
      push_cast
      rw [pow_succ]
      linarith
  have hG : ∑ h ∈ range N, r ^ h ≤ (1 - r)⁻¹ := sum_geom_le hr0 hr1 N
  have hU : ∑ h ∈ range N, (h : ℝ) * r ^ h ≤ r / (1 - r) ^ 2 := by
    have hNr : 0 ≤ (N : ℝ) * r ^ N := mul_nonneg (Nat.cast_nonneg N) (pow_nonneg hr0 N)
    have hmul : (1 - r) * ∑ h ∈ range N, (h : ℝ) * r ^ h ≤ r * (1 - r)⁻¹ := by
      calc (1 - r) * ∑ h ∈ range N, (h : ℝ) * r ^ h
          ≤ r * ∑ h ∈ range N, r ^ h := by linarith
        _ ≤ r * (1 - r)⁻¹ := mul_le_mul_of_nonneg_left hG hr0
    rw [le_div_iff₀ (pow_pos h1r 2)]
    have h1 : (1 - r) * ((1 - r) * ∑ h ∈ range N, (h : ℝ) * r ^ h) ≤
        (1 - r) * (r * (1 - r)⁻¹) := mul_le_mul_of_nonneg_left hmul h1r.le
    have h2 : (1 - r) * (r * (1 - r)⁻¹) = r := by field_simp
    nlinarith
  have hsplit : ∑ h ∈ range N, ((2 * h + 1 : ℕ) : ℝ) * r ^ h =
      2 * ∑ h ∈ range N, (h : ℝ) * r ^ h + ∑ h ∈ range N, r ^ h := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun h _ => ?_
    push_cast
    ring
  rw [hsplit]
  have heq : 2 * (r / (1 - r) ^ 2) + (1 - r)⁻¹ = (1 + r) / (1 - r) ^ 2 := by
    field_simp
    ring
  linarith

/-- Decay of `d^{-β R_0 / 2}` beats `S` (prescribed.tex: `R_0 = 200(⌊log_d(2S)⌋ + 1)`). -/
private theorem presR0_tail_decay {d S : ℕ} (hd : 2 ≤ d) (hS : 2 ≤ S) {β : ℝ}
    (hβ : 1 / 2 < β) :
    (S : ℝ) * (Real.sqrt (((d : ℝ)⁻¹) ^ presR0 d S)) ^ β ≤ 1 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hdi0 : 0 < (d : ℝ)⁻¹ := inv_pos.2 hd0
  have hdi1 : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hd1
  obtain ⟨k₀, hk₀⟩ : ∃ k : ℕ, k = Nat.log d (2 * S) + 1 := ⟨_, rfl⟩
  have hR0 : presR0 d S = 2 * (100 * k₀) := by simp only [presR0, hk₀]; ring
  have hsq : Real.sqrt (((d : ℝ)⁻¹) ^ presR0 d S) = ((d : ℝ)⁻¹) ^ (100 * k₀) := by
    rw [hR0, mul_comm 2, pow_mul, Real.sqrt_sq (pow_nonneg hdi0.le _)]
  rw [hsq]
  have hpos : 0 < ((d : ℝ)⁻¹) ^ (100 * k₀) := pow_pos hdi0 (100 * k₀)
  have hle1 : ((d : ℝ)⁻¹) ^ (100 * k₀) ≤ 1 := pow_le_one₀ hdi0.le hdi1
  have hhalf : (((d : ℝ)⁻¹) ^ (100 * k₀)) ^ β ≤ ((d : ℝ)⁻¹) ^ (50 * k₀) := by
    calc (((d : ℝ)⁻¹) ^ (100 * k₀)) ^ β
        ≤ (((d : ℝ)⁻¹) ^ (100 * k₀)) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hpos hle1 hβ.le
      _ = ((((d : ℝ)⁻¹) ^ (50 * k₀)) ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := by
          rw [← pow_mul]; congr 2; omega
      _ = ((d : ℝ)⁻¹) ^ (50 * k₀) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (pow_nonneg hdi0.le _)]
          norm_num
  have hpow : ((d : ℝ)⁻¹) ^ (50 * k₀) ≤ ((d : ℝ)⁻¹) ^ k₀ :=
    pow_le_pow_of_le_one hdi0.le hdi1 (by omega)
  have hlog : 2 * S < d ^ k₀ := by rw [hk₀]; exact Nat.lt_pow_succ_log_self (by omega) (2 * S)
  have hlogR : (S : ℝ) ≤ (d : ℝ) ^ k₀ := by
    have h1 : S ≤ d ^ k₀ := by omega
    exact_mod_cast h1
  have hinv : ((d : ℝ)⁻¹) ^ k₀ ≤ (S : ℝ)⁻¹ := by
    rw [inv_pow]
    exact inv_anti₀ (by exact_mod_cast (show 0 < S by omega)) hlogR
  have hS0 : (0 : ℝ) < S := by exact_mod_cast (show 0 < S by omega)
  calc (S : ℝ) * (((d : ℝ)⁻¹) ^ (100 * k₀)) ^ β
      ≤ (S : ℝ) * ((d : ℝ)⁻¹) ^ (50 * k₀) := mul_le_mul_of_nonneg_left hhalf hS0.le
    _ ≤ (S : ℝ) * ((d : ℝ)⁻¹) ^ k₀ := mul_le_mul_of_nonneg_left hpow hS0.le
    _ ≤ (S : ℝ) * (S : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hinv hS0.le
    _ = 1 := mul_inv_cancel₀ hS0.ne'

end real_helpers

/-! ## Graph, `BallTree` and `Walks.greenFn` helpers -/

section graph_helpers

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem restr_degree_le (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (v : V) :
    (restr G T).degree v ≤ G.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_le_card fun u hu => ?_
  rw [SimpleGraph.mem_neighborFinset] at hu ⊢
  exact (restr_le G T) hu

private theorem restr_mono (G : SimpleGraph V) {K T : Finset V} (hKT : K ⊆ T) :
    restr G K ≤ restr G T :=
  fun _ _ ⟨h1, h2, h3⟩ => ⟨h1, hKT h2, hKT h3⟩

private theorem greenFn_mono_graph {H₁ H₂ : SimpleGraph V} [DecidableRel H₁.Adj]
    [DecidableRel H₂.Adj] (h : H₁ ≤ H₂) (d : ℕ) (x y : V) :
    Walks.greenFn H₁ d x y ≤ Walks.greenFn H₂ d x y :=
  SCPos0.path_sum_mono_graph h x y (fun k => ((d : ℝ)⁻¹) ^ k) fun _ => by positivity

private theorem edist_le_length_of_mem_support (H : SimpleGraph V) {v w x : V}
    (p : H.Walk v w) (hx : x ∈ p.support) : H.edist v x ≤ (p.length : ℕ∞) :=
  (H.edist_le (p.takeUntil x hx)).trans (by exact_mod_cast p.length_takeUntil_le_length hx)

/-- In a `BallTree` of radius `ρ` about `v`, any two simple paths from `v` to `w` of length `≤ ρ`
coincide. -/
private theorem ballTree_path_unique {H : SimpleGraph V} {v w : V} {ρ : ℕ}
    (hbt : BallTree H v ρ) {p q : H.Path v w} (hp : p.1.length ≤ ρ) (hq : q.1.length ≤ ρ) :
    p = q := by
  by_contra hne
  obtain ⟨u, _, _, c, hc, hsub⟩ :=
    p.2.exists_isCycle_sublist_of_ne q.2 (Subtype.coe_ne_coe.2 hne)
  obtain ⟨x, hx, hdist⟩ := hbt u c hc
  have hmem := hsub.subset hx
  rw [List.mem_append] at hmem
  rcases hmem with hxp | hxq
  · have h1 := edist_le_length_of_mem_support H p.1 hxp
    have h2 : (p.1.length : ℕ∞) ≤ (ρ : ℕ∞) := by exact_mod_cast hp
    exact not_lt_of_ge (h1.trans h2) hdist
  · have hxq' : x ∈ q.1.support := List.mem_reverse.1 (List.mem_of_mem_tail hxq)
    have h1 := edist_le_length_of_mem_support H q.1 hxq'
    have h2 : (q.1.length : ℕ∞) ≤ (ρ : ℕ∞) := by exact_mod_cast hq
    exact not_lt_of_ge (h1.trans h2) hdist

/-- In a `BallTree` of radius `ρ`, `G_l(v, w) ≤ d^{-l}` for `l ≤ ρ`. -/
private theorem greenLen_le_inv_pow_of_ballTree {H : SimpleGraph V} [DecidableRel H.Adj]
    {d ρ l : ℕ} {v w : V} (hbt : BallTree H v ρ) (hl : l ≤ ρ) :
    Walks.greenLen H d l v w ≤ ((d : ℝ)⁻¹) ^ l := by
  unfold Walks.greenLen
  set F := (univ : Finset (H.Path v w)).filter (fun p => p.1.length = l)
  have hcard : F.card ≤ 1 := Finset.card_le_one.2 fun p hp q hq => by
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    exact ballTree_path_unique hbt (hp ▸ hl) (hq ▸ hl)
  have heq : ∑ p ∈ F, ((d : ℝ)⁻¹) ^ p.1.length = (F.card : ℝ) * ((d : ℝ)⁻¹) ^ l := by
    calc ∑ p ∈ F, ((d : ℝ)⁻¹) ^ p.1.length
        = ∑ _p ∈ F, ((d : ℝ)⁻¹) ^ l := Finset.sum_congr rfl fun p hp => by
            simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hp
            rw [hp]
      _ = (F.card : ℝ) * ((d : ℝ)⁻¹) ^ l := by simp
  rw [heq]
  have h1 : (F.card : ℝ) ≤ 1 := by exact_mod_cast hcard
  calc (F.card : ℝ) * ((d : ℝ)⁻¹) ^ l ≤ 1 * ((d : ℝ)⁻¹) ^ l :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = ((d : ℝ)⁻¹) ^ l := one_mul _

/-- Short simple paths (`< R`) in a `BallTree` of radius `ρ ≥ R`: at most one path, of length
`≥ edist v w`. -/
private theorem greenLt_le_of_ballTree {H : SimpleGraph V} [DecidableRel H.Adj]
    {d ρ R : ℕ} (hd : 1 ≤ d) {v w : V} (hbt : BallTree H v ρ) (hR : R ≤ ρ) :
    ∑ p ∈ (univ : Finset (H.Path v w)).filter (fun p => p.1.length < R),
        ((d : ℝ)⁻¹) ^ p.1.length ≤
      if H.edist v w < (R : ℕ∞) then ((d : ℝ)⁻¹) ^ (H.edist v w).toNat else 0 := by
  set F := (univ : Finset (H.Path v w)).filter (fun p => p.1.length < R)
  by_cases hne : F.Nonempty
  · obtain ⟨p, hp⟩ := hne
    have hcard : F.card ≤ 1 := Finset.card_le_one.2 fun a ha b hb => by
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact ballTree_path_unique hbt (le_of_lt ha |>.trans hR) (le_of_lt hb |>.trans hR)
    have hF : F = {p} := by
      ext q
      simp only [Finset.mem_singleton]
      exact ⟨fun hq => Finset.card_le_one.1 hcard q hq p hp, fun hq => hq ▸ hp⟩
    rw [hF, Finset.sum_singleton]
    have hplt : p.1.length < R := (Finset.mem_filter.1 hp).2
    have hed : H.edist v w ≤ (p.1.length : ℕ∞) := H.edist_le p.1
    have hlt : H.edist v w < (R : ℕ∞) := lt_of_le_of_lt hed (by exact_mod_cast hplt)
    rw [if_pos hlt]
    have htoNat : (H.edist v w).toNat ≤ p.1.length := by
      have hneTop : H.edist v w ≠ ⊤ := ne_top_of_lt hlt
      have heq : ((H.edist v w).toNat : ℕ∞) = H.edist v w := ENat.natCast_toNat hneTop
      rw [← heq] at hed
      exact_mod_cast hed
    have hd0 : (0 : ℝ) ≤ (d : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg d)
    have hd1 : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hd)
    exact pow_le_pow_of_le_one hd0 hd1 htoNat
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.sum_empty]
    split_ifs <;> positivity

/-- Decomposition of `greenFn` into paths of length `< R` and `greenTail` (`≥ R`). -/
private theorem greenFn_eq_lt_add_tail (H : SimpleGraph V) [DecidableRel H.Adj]
    (d R : ℕ) (v z : V) :
    Walks.greenFn H d v z =
      (∑ p ∈ (univ : Finset (H.Path v z)).filter (fun p => p.1.length < R),
        ((d : ℝ)⁻¹) ^ p.1.length) + Walks.greenTail H d R v z := by
  unfold Walks.greenFn Walks.greenTail
  rw [← Finset.sum_filter_add_sum_filter_not (univ : Finset (H.Path v z)) (fun p => p.1.length < R)]
  congr 2
  ext p
  simp [not_lt]

/-- Splitting a simple path of length `≥ r` at step `r`:
`G_{[r,∞)}(v, z) ≤ Σ_w G_r(v, w) G(w, z)` (pattern of `WalksTail.tail_mul_le_sum_green`). -/
private theorem greenTail_le_sum_greenLen_mul_greenFn (H : SimpleGraph V) [DecidableRel H.Adj]
    (d r : ℕ) (v z : V) :
    Walks.greenTail H d r v z ≤ ∑ w, Walks.greenLen H d r v w * Walks.greenFn H d w z := by
  set wgt : ℕ → ℝ := fun n => ((d : ℝ)⁻¹) ^ n
  have hw0 : ∀ n, 0 ≤ wgt n := fun n => pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _
  set s : Finset (H.Path v z) := (univ : Finset (H.Path v z)).filter (fun p => r ≤ p.1.length)
  set φ : H.Path v z → Σ w : V, H.Path v w × H.Path w z :=
    fun p => ⟨p.1.getVert r, ⟨p.1.take r, p.2.take r⟩, ⟨p.1.drop r, p.2.drop r⟩⟩
  set W : (Σ w : V, H.Path v w × H.Path w z) → ℝ :=
    fun q => (if q.2.1.1.length = r then wgt q.2.1.1.length else 0) * wgt q.2.2.1.length
  have hinj : Set.InjOn φ s := by
    intro a ha b hb hab
    have h1 : (φ a).2.1.1.append (φ a).2.2.1 = a.1 := SimpleGraph.Walk.append_take_drop_eq a.1 r
    have h2 : (φ b).2.1.1.append (φ b).2.2.1 = b.1 := SimpleGraph.Walk.append_take_drop_eq b.1 r
    have hjoin : (φ a).2.1.1.append (φ a).2.2.1 = (φ b).2.1.1.append (φ b).2.2.1 := by
      have h' := congrArg (fun q : Σ w : V, H.Path v w × H.Path w z =>
        q.2.1.1.append q.2.2.1) hab
      exact h'
    exact Subtype.ext (h1.symm.trans (hjoin.trans h2))
  have hval : ∀ p ∈ s, W (φ p) = wgt p.1.length := by
    intro p hp
    have hr : r ≤ p.1.length := (Finset.mem_filter.1 hp).2
    have htl : (p.1.take r).length = r := by simp [SimpleGraph.Walk.take_length, hr]
    have hdl : (p.1.drop r).length = p.1.length - r := by simp [SimpleGraph.Walk.drop_length]
    simp only [W, φ, htl, hdl, if_true, wgt]
    rw [← pow_add]
    congr 1
    omega
  have hRHS : ∑ q : (Σ w : V, H.Path v w × H.Path w z), W q =
      ∑ w, Walks.greenLen H d r v w * Walks.greenFn H d w z := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Fintype.sum_prod_type, Walks.greenLen, Walks.greenFn, Finset.sum_filter, Finset.sum_mul_sum]
  rw [Walks.greenTail, ← hRHS, ← Finset.sum_congr rfl hval, ← Finset.sum_image hinj]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun q _ _ => by
    simp only [W]
    split_ifs <;> positivity

/-- Tail bound inside a `BallTree` using the bubble bound `B` (`clocks.md:266`). -/
private theorem greenTail_le_of_ballTree {H : SimpleGraph V} [DecidableRel H.Adj]
    {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ u, H.degree u ≤ d + 1)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ u, ∑ w, Walks.greenFn H d u w ^ 2 ≤ B)
    {v : V} {ρ r : ℕ} (hbt : BallTree H v ρ) (hr : r ≤ ρ) (z : V) :
    Walks.greenTail H d r v z ≤ Real.sqrt (2 * B) * Real.sqrt (((d : ℝ)⁻¹) ^ r) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hrow1 : ∑ w, Walks.greenLen H d r v w ≤ 2 := by
    have hsym : ∑ w, Walks.greenLen H d r v w = ∑ w, Walks.greenLen H d r w v :=
      Finset.sum_congr rfl fun w _ => SCTransport.vb_greenLen_symm H d r v w
    rw [hsym]
    refine (SCTransport.sl1_colSum H (by omega) hdeg r v).trans ?_
    rw [div_le_iff₀ hd0]
    linarith
  have hrow2 : ∑ w, Walks.greenLen H d r v w ^ 2 ≤ 2 * ((d : ℝ)⁻¹) ^ r := by
    calc ∑ w, Walks.greenLen H d r v w ^ 2
        ≤ ∑ w, ((d : ℝ)⁻¹) ^ r * Walks.greenLen H d r v w := Finset.sum_le_sum fun w _ => by
          rw [sq]
          exact mul_le_mul_of_nonneg_right (greenLen_le_inv_pow_of_ballTree hbt hr)
            (SCPos0.greenLen_nonneg H d r v w)
      _ = ((d : ℝ)⁻¹) ^ r * ∑ w, Walks.greenLen H d r v w := (Finset.mul_sum _ _ _).symm
      _ ≤ ((d : ℝ)⁻¹) ^ r * 2 := mul_le_mul_of_nonneg_left hrow1 (by positivity)
      _ = 2 * ((d : ℝ)⁻¹) ^ r := mul_comm _ _
  have hsplit := greenTail_le_sum_greenLen_mul_greenFn H d r v z
  have hsym : ∑ w, Walks.greenLen H d r v w * Walks.greenFn H d w z =
      ∑ w, Walks.greenLen H d r v w * Walks.greenFn H d z w :=
    Finset.sum_congr rfl fun w _ => by rw [Walks.greenFn_symm H d w z]
  rw [hsym] at hsplit
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset V)
    (fun w => Walks.greenLen H d r v w) (fun w => Walks.greenFn H d z w)
  have hsq : Walks.greenTail H d r v z ^ 2 ≤
      (Real.sqrt (2 * B) * Real.sqrt (((d : ℝ)⁻¹) ^ r)) ^ 2 := by
    have h1 : Walks.greenTail H d r v z ^ 2 ≤
        (∑ w, Walks.greenLen H d r v w * Walks.greenFn H d z w) ^ 2 :=
      pow_le_pow_left₀ (Walks.greenTail_nonneg H d r v z) hsplit 2
    have h2 : (∑ w, Walks.greenLen H d r v w ^ 2) * (∑ w, Walks.greenFn H d z w ^ 2) ≤
        (2 * ((d : ℝ)⁻¹) ^ r) * B :=
      mul_le_mul hrow2 (hB z) (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    have h3 : (Real.sqrt (2 * B) * Real.sqrt (((d : ℝ)⁻¹) ^ r)) ^ 2 =
        (2 * ((d : ℝ)⁻¹) ^ r) * B := by
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      ring
    linarith
  exact (sq_le_sq₀ (Walks.greenTail_nonneg H d r v z) (by positivity)).1 hsq

/-- Separation bound: at most `2h + 1` listed pivots lie at `H`-distance `h < R₀` from `z`
(`clocks.md:270`, `prescribed.tex:82`). -/
private theorem card_pivots_edist_eq_le {d S : ℕ} {G : SimpleGraph V} {T : Finset V}
    {L : PresList V} (hgeom : PrescGeom d G T S L) (z : V) {h : ℕ} (hh : h < presR0 d S) :
    ((range L.N).filter (fun n => (restr G T).edist (L.x n) z = (h : ℕ∞))).card ≤
      2 * h + 1 := by
  classical
  set H := restr G T
  set F := (range L.N).filter (fun n => H.edist (L.x n) z = (h : ℕ∞))
  by_cases hne : F.Nonempty
  · set m := F.min' hne
    have hmF : m ∈ F := Finset.min'_mem F hne
    have hmN : m < L.N := Finset.mem_range.1 (Finset.mem_filter.1 hmF).1
    have hmd : H.edist (L.x m) z = (h : ℕ∞) := (Finset.mem_filter.1 hmF).2
    have hsub : F ⊆ Finset.Icc m (m + 2 * h) := by
      intro n hn
      have hmn : m ≤ n := Finset.min'_le F n hn
      have hnN : n < L.N := Finset.mem_range.1 (Finset.mem_filter.1 hn).1
      have hnd : H.edist (L.x n) z = (h : ℕ∞) := (Finset.mem_filter.1 hn).2
      have htri : H.edist (L.x m) (L.x n) ≤ ((2 * h : ℕ) : ℕ∞) := by
        calc H.edist (L.x m) (L.x n)
            ≤ H.edist (L.x m) z + H.edist z (L.x n) := H.edist_triangle
          _ = H.edist (L.x m) z + H.edist (L.x n) z := by rw [SimpleGraph.edist_comm (u := z)]
          _ = (h : ℕ∞) + (h : ℕ∞) := by rw [hmd, hnd]
          _ = ((2 * h : ℕ) : ℕ∞) := by norm_cast; omega
      have hsep := hgeom.2.2.2.2.2 m hmN n hnN
      have hle : ((min (m - n + (n - m)) (8 * presR0 d S) : ℕ) : ℕ∞) ≤ ((2 * h : ℕ) : ℕ∞) :=
        hsep.trans htri
      have hleNat : min (m - n + (n - m)) (8 * presR0 d S) ≤ 2 * h := by exact_mod_cast hle
      have hnm : n ≤ m + 2 * h := by omega
      exact Finset.mem_Icc.2 ⟨hmn, hnm⟩
    calc F.card ≤ (Finset.Icc m (m + 2 * h)).card := Finset.card_le_card hsub
      _ = 2 * h + 1 := by simp [Nat.card_Icc]; omega
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.card_empty]
    omega

end graph_helpers

/-! ## Hard-core reductions of `presU` and `presP - presPv` to `ncov` -/

section hc_helpers

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem covf_congr (G : SimpleGraph V) [DecidableRel G.Adj] {c₁ c₂ : V → ℝ}
    {S : Finset V} (h : ∀ v ∈ S, c₁ v = c₂ v) (i j : V) :
    SCGen.covf G c₁ S i j = SCGen.covf G c₂ S i j := by
  unfold SCGen.covf
  rw [rd_occf_congr G h i, rd_occf_congr G h j]
  congr 1
  unfold SCGen.occ2f
  have hZ : SCGen.Zf G c₁ S = SCGen.Zf G c₂ S := SCClock.Zw_congr (G := G) h
  rw [hZ]
  congr 1
  refine Finset.sum_congr rfl fun J hJ => Finset.prod_congr rfl fun v hv => h v ?_
  exact (SCClock.mem_indepSets.mp (Finset.mem_filter.mp hJ).1).1 hv

private theorem one_sub_occf_ge {G : SimpleGraph V} [DecidableRel G.Adj] {c : V → ℝ}
    (hc0 : ∀ v, 0 ≤ c v) {lam : ℝ} (hcl : ∀ v, c v ≤ lam) {R : Finset V} {y : V} (hy : y ∈ R) :
    (1 + lam)⁻¹ ≤ 1 - SCGen.occf G c R y := by
  have hlam : 0 ≤ lam := (hc0 y).trans (hcl y)
  have hZR : 0 < SCGen.Zf G c R := SCClock.Zw_pos (G := G) hc0 R
  have hZe : 0 < SCGen.Zf G c (R.erase y) := SCClock.Zw_pos (G := G) hc0 (R.erase y)
  have hdel : SCGen.Zf G c R = SCGen.Zf G c (R.erase y) + c y * SCGen.Zf G c (delN G R y) :=
    SCClock.Zw_delete (G := G) c hy
  have hmono : SCGen.Zf G c (delN G R y) ≤ SCGen.Zf G c (R.erase y) :=
    covpoint_Zf_mono G hc0 (fun u hu => (Finset.mem_filter.1 hu).1)
  have hsub : 1 - SCGen.occf G c R y = SCGen.Zf G c (R.erase y) / SCGen.Zf G c R := by
    rw [SCGen.occf_self c hy]
    field_simp
    linarith
  have hle : SCGen.Zf G c R ≤ (1 + lam) * SCGen.Zf G c (R.erase y) := by
    rw [hdel]
    have h1 : c y * SCGen.Zf G c (delN G R y) ≤ lam * SCGen.Zf G c (R.erase y) :=
      mul_le_mul (hcl y) hmono (SCClock.Zw_pos (G := G) hc0 _).le hlam
    linarith
  rw [hsub, inv_eq_one_div, div_le_div_iff₀ (by linarith : 0 < 1 + lam) hZR]
  linarith

private theorem avail_subset_T (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V)
    (b : V → ℝ) (ε : ℝ) (A : Finset V) :
    (presM G T b ε).avail A ⊆ T := fun _ hu => (SCClock.ClockData.mem_avail.1 hu).1

private theorem presK_subset_avail (M : SCClock.ClockData V) (L : PresList V) (n : ℕ)
    (A : Finset V) : presK M L n A ⊆ M.avail A := by
  unfold presK
  cases L.u n with
  | none => exact Subset.rfl
  | some y => exact Finset.erase_subset y _

/-- Normalized activities `c'` equal to `actK k` on `T` and `0` outside `T`. -/
private def normAct (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (b : V → ℝ)
    (ε : ℝ) (k : ℕ) : V → ℝ :=
  fun v => if v ∈ T then (presM G T b ε).actK k v else 0

private theorem normAct_eq_on_T (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V)
    (b : V → ℝ) (ε : ℝ) (k : ℕ) {v : V} (hv : v ∈ T) :
    normAct G T b ε k v = (presM G T b ε).actK k v := if_pos hv

private theorem normAct_eq_exp_on_T (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V)
    (b : V → ℝ) {ε : ℝ} (hε1 : ε < 1) (k : ℕ) {v : V} (hv : v ∈ T) :
    normAct G T b ε k v = b v * Real.exp (-(SCClock.gridT ε k)) := by
  rw [normAct_eq_on_T G T b ε k hv, SCClock.ClockData.actK_eq_exp (M := presM G T b ε) hε1]
  simp [presM, rdA, hv]

private theorem normAct_bounds {d : ℕ} (hd : 2 ≤ d) (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Finset V) (b : V → ℝ) (hb : ∀ x ∈ T, 0 < b x ∧ b x ≤ lamc d)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (k : ℕ) (v : V) :
    0 ≤ normAct G T b ε k v ∧ normAct G T b ε k v ≤ lamc d := by
  by_cases hv : v ∈ T
  · rw [normAct_eq_on_T G T b ε k hv]
    simp only [SCClock.ClockData.actK, presM, rdA, hv, if_true]
    have h1 : 0 < 1 - ε := by linarith
    have h2 : 1 - ε ≤ 1 := by linarith
    have hpow0 : 0 ≤ (1 - ε) ^ k := pow_nonneg h1.le k
    have hpow1 : (1 - ε) ^ k ≤ 1 := pow_le_one₀ h1.le h2
    exact ⟨mul_nonneg (hb v hv).1.le hpow0,
      (mul_le_of_le_one_right (hb v hv).1.le hpow1).trans (hb v hv).2⟩
  · simp [normAct, hv, (lamc_pos hd).le]

private theorem normAct_pos_on_T (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V)
    (b : V → ℝ) (hb : ∀ x ∈ T, 0 < b x ∧ b x ≤ lamc d) {ε : ℝ} (hε1 : ε < 1) (k : ℕ)
    {v : V} (hv : v ∈ T) : 0 < normAct G T b ε k v := by
  rw [normAct_eq_exp_on_T G T b hε1 k hv]
  exact mul_pos (hb v hv).1 (Real.exp_pos _)

/-- Diagonal bound on `presU` at `z = L.x n` using `b (L.x n) = lamc d` and `gridT ε k ≤ 1`. -/
private theorem presU_diag_bound {d : ℕ} (hd : 2 ≤ d) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d + 1) (T : Finset V) (b : V → ℝ)
    (hb : ∀ x ∈ T, 0 < b x ∧ b x ≤ lamc d) {S : ℕ} {L : PresList V} {ε : ℝ}
    {kt : ℕ → ℕ} {A : Finset V} {k : ℕ} (hs : PrescState d G T b S L ε kt A k)
    {n : ℕ} (hn : n ∈ presAct L kt k) :
    |presU (presM G T b ε) L n A k (L.x n)| ≤
      ((1 + lamc d) ^ (d + 1) + lamc d) * Real.exp 1 / lamc d := by
  set M := presM G T b ε
  set K := presK M L n A
  set c' := normAct G T b ε k
  have hlam : 0 < lamc d := lamc_pos hd
  have hKsub : K ⊆ T := (presK_subset_avail M L n A).trans (avail_subset_T G T b ε A)
  have hxnK : L.x n ∈ K := hs.2.2.2.2.2.2 n hn
  have hxnT : L.x n ∈ T := hKsub hxnK
  have hnN : n < L.N := Finset.mem_range.1 (Finset.mem_filter.1 hn).1
  have hc' : ∀ v, 0 ≤ c' v ∧ c' v ≤ lamc d :=
    normAct_bounds hd G T b hb hs.2.2.1 hs.2.2.2.1 k
  have hcong : ∀ v ∈ K, M.actK k v = c' v := fun v hv => (normAct_eq_on_T G T b ε k (hKsub hv)).symm
  set p := SCGen.occf G c' K (L.x n)
  have hp_eq : presOcc M L n A k = p := rd_occf_congr G hcong (L.x n)
  have hpv_eq : presPv M L n A k (L.x n) = p := rd_occf_congr G hcong (L.x n)
  have hcov_eq : SCGen.covf G (M.actK k) K (L.x n) (L.x n) = p * (1 - p) := by
    rw [covf_congr G hcong]
    unfold SCGen.covf SCGen.occ2f SCGen.occf
    have : (indepSets G K).filter (fun J => L.x n ∈ J ∧ L.x n ∈ J) =
        (indepSets G K).filter (fun J => L.x n ∈ J) := by
      ext J; simp
    rw [this]
    change p - p * p = p * (1 - p)
    ring
  set Kocc : ℝ := (1 + lamc d) ^ (d + 1) + lamc d
  have hKocc : 0 < Kocc := by positivity
  have hc'x : lamc d * Real.exp (-1) ≤ c' (L.x n) := by
    dsimp only [c']
    rw [normAct_eq_exp_on_T G T b hs.2.2.2.1 k hxnT, hs.2.1 n hnN]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [hs.2.2.2.2.1])) hlam.le
  have hplo : lamc d * Real.exp (-1) / Kocc ≤ p := by
    have h1 := rd_occ_lower G hdeg (fun v => (hc' v).1) (fun v => (hc' v).2) hxnK
    rw [← SCGen.occf_eq_hcOcc] at h1
    exact (div_le_div_of_nonneg_right hc'x hKocc.le).trans h1
  have hppos : 0 < p := lt_of_lt_of_le (by positivity) hplo
  have hple1 : p ≤ 1 := (covpoint_occf_mem G (fun v => (hc' v).1) K (L.x n)).2
  have hUeq : presU M L n A k (L.x n) = (1 - p) / p := by
    unfold presU
    rw [if_pos hxnK]
    change SCGen.covf G (M.actK k) K (L.x n) (L.x n) /
      (presOcc M L n A k * presPv M L n A k (L.x n)) = (1 - p) / p
    rw [hcov_eq, hp_eq, hpv_eq]
    field_simp
  rw [hUeq, abs_of_nonneg (div_nonneg (by linarith) hppos.le)]
  calc (1 - p) / p ≤ 1 / p := div_le_div_of_nonneg_right (by linarith) hppos.le
    _ ≤ 1 / (lamc d * Real.exp (-1) / Kocc) := one_div_le_one_div_of_le (by positivity) hplo
    _ = Kocc * Real.exp 1 / lamc d := by
        rw [Real.exp_neg]
        field_simp

/-- Off-diagonal reduction of `presU` to `ncov`:
`|U_n(z)| ≤ K_occ^2 |ncov_{K_n}(x_n, z)|` for `z ≠ L.x n`. -/
private theorem presU_offdiag_le_ncov {d : ℕ} (hd : 2 ≤ d) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d + 1) (T : Finset V) (b : V → ℝ)
    (hb : ∀ x ∈ T, 0 < b x ∧ b x ≤ lamc d) {S : ℕ} {L : PresList V} {ε : ℝ}
    {kt : ℕ → ℕ} {A : Finset V} {k : ℕ} (hs : PrescState d G T b S L ε kt A k)
    {n : ℕ} (hn : n ∈ presAct L kt k) {z : V} (hz : z ≠ L.x n) :
    |presU (presM G T b ε) L n A k z| ≤
      ((1 + lamc d) ^ (d + 1) + lamc d) ^ 2 *
        |ncov G (normAct G T b ε k) (presK (presM G T b ε) L n A) (L.x n) z| := by
  set M := presM G T b ε
  set K := presK M L n A
  set c' := normAct G T b ε k
  set Kocc : ℝ := (1 + lamc d) ^ (d + 1) + lamc d
  have hlam : 0 < lamc d := lamc_pos hd
  have hKocc : 0 < Kocc := by positivity
  by_cases hzK : z ∈ K
  · have hKsub : K ⊆ T := (presK_subset_avail M L n A).trans (avail_subset_T G T b ε A)
    have hxnK : L.x n ∈ K := hs.2.2.2.2.2.2 n hn
    have hc' : ∀ v, 0 ≤ c' v ∧ c' v ≤ lamc d :=
      normAct_bounds hd G T b hb hs.2.2.1 hs.2.2.2.1 k
    have hcong : ∀ v ∈ K, M.actK k v = c' v :=
      fun v hv => (normAct_eq_on_T G T b ε k (hKsub hv)).symm
    have hcx : 0 < c' (L.x n) := normAct_pos_on_T G T b hb hs.2.2.2.1 k (hKsub hxnK)
    have hcz : 0 < c' z := normAct_pos_on_T G T b hb hs.2.2.2.1 k (hKsub hzK)
    set px := SCGen.occf G c' K (L.x n)
    set pz := SCGen.occf G c' K z
    have hpx_lo : c' (L.x n) / Kocc ≤ px := by
      have h1 := rd_occ_lower G hdeg (fun v => (hc' v).1) (fun v => (hc' v).2) hxnK
      rwa [← SCGen.occf_eq_hcOcc] at h1
    have hpz_lo : c' z / Kocc ≤ pz := by
      have h1 := rd_occ_lower G hdeg (fun v => (hc' v).1) (fun v => (hc' v).2) hzK
      rwa [← SCGen.occf_eq_hcOcc] at h1
    have hpx_pos : 0 < px := lt_of_lt_of_le (div_pos hcx hKocc) hpx_lo
    have hpz_pos : 0 < pz := lt_of_lt_of_le (div_pos hcz hKocc) hpz_lo
    have hrx : c' (L.x n) / px ≤ Kocc := by
      rw [div_le_iff₀ hpx_pos]
      have := (div_le_iff₀ hKocc).1 hpx_lo
      linarith
    have hrz : c' z / pz ≤ Kocc := by
      rw [div_le_iff₀ hpz_pos]
      have := (div_le_iff₀ hKocc).1 hpz_lo
      linarith
    have hbr := covpoint_bridge G (fun v => (hc' v).1) hxnK hzK hz.symm
    have hUeq : presU M L n A k z = (c' (L.x n) / px) * (c' z / pz) * ncov G c' K (L.x n) z := by
      unfold presU
      rw [if_pos hzK]
      change SCGen.covf G (M.actK k) K (L.x n) z /
        (presOcc M L n A k * presPv M L n A k z) = _
      rw [covf_congr G hcong, show presOcc M L n A k = px from rd_occf_congr G hcong (L.x n),
        show presPv M L n A k z = pz from rd_occf_congr G hcong z, ← hbr]
      field_simp
    rw [hUeq, abs_mul, abs_mul, abs_of_pos (div_pos hcx hpx_pos), abs_of_pos (div_pos hcz hpz_pos)]
    have hprod : (c' (L.x n) / px) * (c' z / pz) ≤ Kocc ^ 2 := by
      rw [sq]
      exact mul_le_mul hrx hrz (div_nonneg hcz.le hpz_pos.le) hKocc.le
    exact mul_le_mul_of_nonneg_right hprod (abs_nonneg _)
  · unfold presU
    rw [if_neg hzK, abs_zero]
    positivity

/-- Squared row bound for `p - p^v` (clocks.md (C19), second term). -/
private theorem presP_sub_presPv_sq_sum_le {d : ℕ} (hd : 2 ≤ d) (G : SimpleGraph V)
    [DecidableRel G.Adj] (T : Finset V) (b : V → ℝ) (hb : ∀ x ∈ T, 0 < b x ∧ b x ≤ lamc d)
    {S : ℕ} {L : PresList V} {ε : ℝ} {kt : ℕ → ℕ} {A : Finset V} {k : ℕ}
    (hs : PrescState d G T b S L ε kt A k) (n : ℕ) {Ccov : ℝ} (hCcov : 0 ≤ Ccov)
    (hrow : ∀ (c : V → ℝ), (∀ v, 0 ≤ c v ∧ c v ≤ lamc d) → ∀ (R : Finset V) (x : V),
      ∑ y ∈ univ.erase x, ncov G c R x y ^ 2 ≤ Ccov) :
    ∑ z, (presP (presM G T b ε) A k z - presPv (presM G T b ε) L n A k z) ^ 2 ≤
      1 + ((1 + lamc d) * lamc d ^ 2) ^ 2 * Ccov := by
  set M := presM G T b ε
  set R := M.avail A
  set c' := normAct G T b ε k
  have hlam : 0 < lamc d := lamc_pos hd
  have hRsub : R ⊆ T := avail_subset_T G T b ε A
  have hc' : ∀ v, 0 ≤ c' v ∧ c' v ≤ lamc d :=
    normAct_bounds hd G T b hb hs.2.2.1 hs.2.2.2.1 k
  have hc'0 : ∀ v, 0 ≤ c' v := fun v => (hc' v).1
  have hcongR : ∀ v ∈ R, M.actK k v = c' v :=
    fun v hv => (normAct_eq_on_T G T b ε k (hRsub hv)).symm
  cases hu : L.u n with
  | none =>
    have hzero : ∀ z, presP M A k z - presPv M L n A k z = 0 := fun z => by
      simp [presP, presPv, presK, hu]
    simp only [hzero, zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero]
    positivity
  | some y =>
    by_cases hyR : y ∈ R
    · have hKeq : presK M L n A = R.erase y := by simp [presK, hu, R]
      have hcongK : ∀ v ∈ R.erase y, M.actK k v = c' v :=
        fun v hv => hcongR v (Finset.erase_subset y R hv)
      have hZ : ∀ U ⊆ R, SCGen.Zf G c' U ≠ 0 :=
        fun U _ => (lt_of_lt_of_le one_pos (SCGen.one_le_Zf (G := G) hc'0 U)).ne'
      have h1py := one_sub_occf_ge (G := G) hc'0 (fun v => (hc' v).2) hyR
      have h1py_pos : 0 < 1 - SCGen.occf G c' R y :=
        lt_of_lt_of_le (inv_pos.2 (by linarith)) h1py
      have hdiff_eq : ∀ z : V, presP M A k z - presPv M L n A k z =
          SCGen.occf G c' R z - SCGen.occf G c' (R.erase y) z := fun z => by
        unfold presP presPv
        rw [hKeq]
        change SCGen.occf G (M.actK k) R z - SCGen.occf G (M.actK k) (R.erase y) z = _
        rw [rd_occf_congr G hcongR z, rd_occf_congr G hcongK z]
      have hdiag : (presP M A k y - presPv M L n A k y) ^ 2 ≤ 1 := by
        rw [hdiff_eq y, SCGen.occf_of_notMem c' (Finset.notMem_erase y R), sub_zero]
        obtain ⟨h0, h1⟩ := covpoint_occf_mem G hc'0 R y
        nlinarith
      have hoff : ∀ z ∈ univ.erase y,
          (presP M A k z - presPv M L n A k z) ^ 2 ≤
            ((1 + lamc d) * lamc d ^ 2) ^ 2 * ncov G c' R y z ^ 2 := by
        intro z hz
        have hzy : z ≠ y := (Finset.mem_erase.1 hz).1
        rw [hdiff_eq z]
        by_cases hzR : z ∈ R
        · have hsub := SCGen.occf_sub_erase c' hyR z hZ
          have hcov1 := SCGen.covf_eq_one_step c' hyR z hZ
          have hbr := covpoint_bridge G hc'0 hyR hzR hzy.symm
          have heq : SCGen.occf G c' R z - SCGen.occf G c' (R.erase y) z =
              c' y * c' z * ncov G c' R y z / (1 - SCGen.occf G c' R y) := by
            rw [hsub, hbr, hcov1]
            unfold SCGen.varf
            field_simp
          rw [heq, div_pow, mul_pow, mul_pow]
          have hinv : (1 - SCGen.occf G c' R y)⁻¹ ≤ 1 + lamc d := by
            rw [inv_le_comm₀ h1py_pos (by linarith)]
            exact h1py
          have hinv2 : ((1 - SCGen.occf G c' R y) ^ 2)⁻¹ ≤ (1 + lamc d) ^ 2 := by
            rw [← inv_pow]
            exact pow_le_pow_left₀ (inv_nonneg.2 h1py_pos.le) hinv 2
          have hcy2 : c' y ^ 2 ≤ lamc d ^ 2 := pow_le_pow_left₀ (hc'0 y) (hc' y).2 2
          have hcz2 : c' z ^ 2 ≤ lamc d ^ 2 := pow_le_pow_left₀ (hc'0 z) (hc' z).2 2
          have hprod : c' y ^ 2 * c' z ^ 2 ≤ (lamc d ^ 2) ^ 2 := by
            rw [sq (lamc d ^ 2)]
            exact mul_le_mul hcy2 hcz2 (sq_nonneg _) (sq_nonneg _)
          rw [div_eq_mul_inv]
          calc c' y ^ 2 * c' z ^ 2 * ncov G c' R y z ^ 2 * ((1 - SCGen.occf G c' R y) ^ 2)⁻¹
              = (c' y ^ 2 * c' z ^ 2 * ((1 - SCGen.occf G c' R y) ^ 2)⁻¹) * ncov G c' R y z ^ 2 := by
                ring
            _ ≤ ((lamc d ^ 2) ^ 2 * (1 + lamc d) ^ 2) * ncov G c' R y z ^ 2 :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul hprod hinv2 (by positivity) (by positivity)) (sq_nonneg _)
            _ = ((1 + lamc d) * lamc d ^ 2) ^ 2 * ncov G c' R y z ^ 2 := by ring
        · have hzK : z ∉ R.erase y := fun h => hzR (Finset.erase_subset y R h)
          rw [SCGen.occf_of_notMem c' hzR, SCGen.occf_of_notMem c' hzK, sub_self,
            zero_pow (by norm_num : 2 ≠ 0)]
          positivity
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y)]
      calc (presP M A k y - presPv M L n A k y) ^ 2 +
            ∑ z ∈ univ.erase y, (presP M A k z - presPv M L n A k z) ^ 2
          ≤ 1 + ∑ z ∈ univ.erase y,
              ((1 + lamc d) * lamc d ^ 2) ^ 2 * ncov G c' R y z ^ 2 :=
            add_le_add hdiag (Finset.sum_le_sum hoff)
        _ = 1 + ((1 + lamc d) * lamc d ^ 2) ^ 2 *
              ∑ z ∈ univ.erase y, ncov G c' R y z ^ 2 := by rw [← Finset.mul_sum]
        _ ≤ 1 + ((1 + lamc d) * lamc d ^ 2) ^ 2 * Ccov :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left (hrow c' hc' R y) (sq_nonneg _))
    · have hKeq : presK M L n A = R := by
        simp [presK, hu, R, Finset.erase_eq_of_notMem hyR]
      have hzero : ∀ z, presP M A k z - presPv M L n A k z = 0 := fun z => by
        simp [presP, presPv, hKeq, R]
      simp only [hzero, zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero]
      positivity

end hc_helpers

/-! ## Main theorem -/

/-- [PRESC-U-ROW] clocks.md §6.1 (C19); prescribed.tex Lemma `truncdrift`, (uvrow), `sup_z A_z`. -/
theorem presc_urow_proof {d : ℕ} (hd : 2 ≤ d) : PrescURowStmt d := by
  classical
  obtain ⟨β, Ccov, hβ_half, hβ_le1, hCcov0, hcov⟩ := SCClkRows.covpoint hd
  obtain ⟨Bbub, hBbub⟩ := Walks.green_square_sum.{0} d hd
  have hβ0 : 0 < β := by linarith
  have hlam : 0 < lamc d := lamc_pos hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set B : ℝ := max Bbub 0
  have hB0 : 0 ≤ B := le_max_right _ _
  set Kocc : ℝ := (1 + lamc d) ^ (d + 1) + lamc d
  have hKocc0 : 0 ≤ Kocc := by positivity
  set Cdiag : ℝ := Kocc * Real.exp 1 / lamc d
  have hCdiag0 : 0 ≤ Cdiag := by positivity
  set r : ℝ := ((d : ℝ)⁻¹) ^ β
  have hr0 : 0 ≤ r := Real.rpow_nonneg (inv_nonneg.2 hd0.le) β
  have hr1 : r < 1 := by
    have hdi_lt : (d : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    exact Real.rpow_lt_one (inv_nonneg.2 hd0.le) hdi_lt hβ0
  set C1 : ℝ := Cdiag ^ 2 + Kocc ^ 4 * Ccov
  set C2 : ℝ := 1 + ((1 + lamc d) * lamc d ^ 2) ^ 2 * Ccov
  set C3 : ℝ := Cdiag + Kocc ^ 2 * Ccov * ((1 + r) / (1 - r) ^ 2 + (Real.sqrt (2 * B)) ^ β)
  set C : ℝ := max (max C1 C2) C3
  have hC1 : C1 ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have hC2 : C2 ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  have hC3 : C3 ≤ C := le_max_right _ _
  have hC0 : 0 ≤ C := le_trans (by positivity : (0 : ℝ) ≤ C1) hC1
  refine ⟨C, hC0, ?_⟩
  intro V _ _ G _ hdeg T b hb S L ε kt A k hs
  set M := presM G T b ε
  set act := presAct L kt k
  set H := restr G T
  set c' := normAct G T b ε k
  have hc' : ∀ v, 0 ≤ c' v ∧ c' v ≤ lamc d :=
    normAct_bounds hd G T b hb hs.2.2.1 hs.2.2.2.1 k
  have hHdeg : ∀ v, H.degree v ≤ d + 1 := fun v => (restr_degree_le G T v).trans (hdeg v)
  have hHB : ∀ u, ∑ w, Walks.greenFn H d u w ^ 2 ≤ B :=
    fun u => (hBbub V H hHdeg u).trans (le_max_left _ _)
  have hcovG := hcov V G hdeg
  -- Part 1: `∑ z, presU^2 ≤ C` and `∑ z, (presP - presPv)^2 ≤ C`
  have hpart1 : ∀ n ∈ act,
      ∑ z, presU M L n A k z ^ 2 ≤ C ∧
      ∑ z, (presP M A k z - presPv M L n A k z) ^ 2 ≤ C := by
    intro n hn
    constructor
    · set K := presK M L n A
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (L.x n))]
      have hdiag : presU M L n A k (L.x n) ^ 2 ≤ Cdiag ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (presU_diag_bound hd G hdeg T b hb hs hn) 2
      have hoff : ∑ z ∈ univ.erase (L.x n), presU M L n A k z ^ 2 ≤ Kocc ^ 4 * Ccov := by
        calc ∑ z ∈ univ.erase (L.x n), presU M L n A k z ^ 2
            ≤ ∑ z ∈ univ.erase (L.x n), Kocc ^ 4 * ncov G c' K (L.x n) z ^ 2 := by
              refine Finset.sum_le_sum fun z hz => ?_
              have hne : z ≠ L.x n := (Finset.mem_erase.1 hz).1
              have h1 := presU_offdiag_le_ncov hd G hdeg T b hb hs hn hne
              have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
              rw [sq_abs, mul_pow, ← pow_mul, sq_abs] at h2
              exact h2
          _ = Kocc ^ 4 * ∑ z ∈ univ.erase (L.x n), ncov G c' K (L.x n) z ^ 2 :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ Kocc ^ 4 * Ccov :=
              mul_le_mul_of_nonneg_left ((hcovG c' hc' K).2 (L.x n)) (by positivity)
      linarith
    · exact (presP_sub_presPv_sq_sum_le hd G T b hb hs n hCcov0
        (fun c hc R x => (hcovG c hc R).2 x)).trans hC2
  -- Part 2: `sup_z A_z ≤ C`
  have hpart2 : ∀ z, ∑ n ∈ act, |presU M L n A k z| ≤ C := by
    intro z
    set R0 := presR0 d S
    have hR0_le : R0 ≤ 8 * R0 := by omega
    rw [← Finset.sum_filter_add_sum_filter_not act (fun n => L.x n = z)]
    -- Diagonal hit (`L.x n = z`): at most one pivot by injectivity
    have hdiag_sum : ∑ n ∈ act.filter (fun n => L.x n = z), |presU M L n A k z| ≤ Cdiag := by
      set Feq := act.filter (fun n => L.x n = z)
      have hcard : Feq.card ≤ 1 := Finset.card_le_one.2 fun n₁ hn₁ n₂ hn₂ => by
        have h1 := Finset.mem_filter.1 hn₁
        have h2 := Finset.mem_filter.1 hn₂
        have hn₁N : n₁ < L.N := Finset.mem_range.1 (Finset.mem_filter.1 h1.1).1
        have hn₂N : n₂ < L.N := Finset.mem_range.1 (Finset.mem_filter.1 h2.1).1
        exact hs.1.2.2.2.1 n₁ hn₁N n₂ hn₂N (h1.2.trans h2.2.symm)
      calc ∑ n ∈ Feq, |presU M L n A k z|
          ≤ ∑ _n ∈ Feq, Cdiag := Finset.sum_le_sum fun n hn => by
            have h1 := Finset.mem_filter.1 hn
            rw [← h1.2]
            exact presU_diag_bound hd G hdeg T b hb hs h1.1
        _ = (Feq.card : ℝ) * Cdiag := by simp
        _ ≤ 1 * Cdiag := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hCdiag0
        _ = Cdiag := one_mul _
    -- Off-diagonal pivots (`L.x n ≠ z`): split into short (`< R0`) and long (`≥ R0`) paths
    have hoff_each : ∀ n ∈ act.filter (fun n => ¬ L.x n = z),
        |presU M L n A k z| ≤ Kocc ^ 2 * Ccov *
          ((if H.edist (L.x n) z < (R0 : ℕ∞) then r ^ (H.edist (L.x n) z).toNat else 0) +
            (Real.sqrt (2 * B)) ^ β * (Real.sqrt (((d : ℝ)⁻¹) ^ R0)) ^ β) := by
      intro n hn
      have hnf := Finset.mem_filter.1 hn
      have hnact : n ∈ act := hnf.1
      have hne : z ≠ L.x n := Ne.symm hnf.2
      have hnN : n < L.N := Finset.mem_range.1 (Finset.mem_filter.1 hnact).1
      set K := presK M L n A
      have hKsub : K ⊆ T := (presK_subset_avail M L n A).trans (avail_subset_T G T b ε A)
      have hbt : BallTree H (L.x n) (8 * R0) := hs.1.2.2.2.2.1 n hnN
      have h1 := presU_offdiag_le_ncov hd G hdeg T b hb hs hnact hne
      have h2 : |ncov G c' K (L.x n) z| ≤ Ccov * Walks.greenFn (restr G K) d (L.x n) z ^ β :=
        ((hcovG c' hc' K).1 (L.x n) z).trans
          (mul_le_mul_of_nonneg_left (min_le_right _ _) hCcov0)
      have h3 : Walks.greenFn (restr G K) d (L.x n) z ^ β ≤ Walks.greenFn H d (L.x n) z ^ β :=
        Real.rpow_le_rpow (Walks.greenFn_nonneg _ _ _ _)
          (greenFn_mono_graph (restr_mono G hKsub) d (L.x n) z) hβ0.le
      have hlt_le := greenLt_le_of_ballTree (by omega : 1 ≤ d) hbt hR0_le (w := z)
      have htail_le := greenTail_le_of_ballTree hd hHdeg hB0 hHB hbt hR0_le z
      have hG_le : Walks.greenFn H d (L.x n) z ≤
          (if H.edist (L.x n) z < (R0 : ℕ∞) then ((d : ℝ)⁻¹) ^ (H.edist (L.x n) z).toNat else 0) +
            Real.sqrt (2 * B) * Real.sqrt (((d : ℝ)⁻¹) ^ R0) := by
        rw [greenFn_eq_lt_add_tail H d R0 (L.x n) z]
        exact add_le_add hlt_le htail_le
      have hshort_nn : 0 ≤ if H.edist (L.x n) z < (R0 : ℕ∞) then
          ((d : ℝ)⁻¹) ^ (H.edist (L.x n) z).toNat else 0 := by split_ifs <;> positivity
      have hpow_le : Walks.greenFn H d (L.x n) z ^ β ≤
          (if H.edist (L.x n) z < (R0 : ℕ∞) then r ^ (H.edist (L.x n) z).toNat else 0) +
            (Real.sqrt (2 * B)) ^ β * (Real.sqrt (((d : ℝ)⁻¹) ^ R0)) ^ β := by
        calc Walks.greenFn H d (L.x n) z ^ β
            ≤ ((if H.edist (L.x n) z < (R0 : ℕ∞) then
                  ((d : ℝ)⁻¹) ^ (H.edist (L.x n) z).toNat else 0) +
                Real.sqrt (2 * B) * Real.sqrt (((d : ℝ)⁻¹) ^ R0)) ^ β :=
              Real.rpow_le_rpow (Walks.greenFn_nonneg _ _ _ _) hG_le hβ0.le
          _ ≤ (if H.edist (L.x n) z < (R0 : ℕ∞) then
                  ((d : ℝ)⁻¹) ^ (H.edist (L.x n) z).toNat else 0) ^ β +
                (Real.sqrt (2 * B) * Real.sqrt (((d : ℝ)⁻¹) ^ R0)) ^ β :=
              rpow_add_le_add_rpow hshort_nn (by positivity) hβ0 hβ_le1
          _ = (if H.edist (L.x n) z < (R0 : ℕ∞) then r ^ (H.edist (L.x n) z).toNat else 0) +
                (Real.sqrt (2 * B)) ^ β * (Real.sqrt (((d : ℝ)⁻¹) ^ R0)) ^ β := by
              congr 1
              · split_ifs
                · exact pow_rpow_comm (inv_nonneg.2 hd0.le) _
                · exact Real.zero_rpow hβ0.ne'
              · exact Real.mul_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      calc |presU M L n A k z|
          ≤ Kocc ^ 2 * |ncov G c' K (L.x n) z| := h1
        _ ≤ Kocc ^ 2 * (Ccov * Walks.greenFn (restr G K) d (L.x n) z ^ β) :=
            mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
        _ ≤ Kocc ^ 2 * (Ccov * Walks.greenFn H d (L.x n) z ^ β) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hCcov0) (sq_nonneg _)
        _ ≤ Kocc ^ 2 * (Ccov * ((if H.edist (L.x n) z < (R0 : ℕ∞) then
              r ^ (H.edist (L.x n) z).toNat else 0) +
              (Real.sqrt (2 * B)) ^ β * (Real.sqrt (((d : ℝ)⁻¹) ^ R0)) ^ β)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le hCcov0) (sq_nonneg _)
        _ = _ := by ring
    -- Short sum grouped by `h = edist(L.x n, z) < R0`
    have hshort_sum : ∑ n ∈ range L.N,
        (if H.edist (L.x n) z < (R0 : ℕ∞) then r ^ (H.edist (L.x n) z).toNat else 0) ≤
        (1 + r) / (1 - r) ^ 2 := by
      have hgroup : ∑ n ∈ range L.N,
          (if H.edist (L.x n) z < (R0 : ℕ∞) then r ^ (H.edist (L.x n) z).toNat else 0) =
          ∑ h ∈ range R0,
            (((range L.N).filter (fun n => H.edist (L.x n) z = (h : ℕ∞))).card : ℝ) * r ^ h := by
        have hrhs : ∑ h ∈ range R0,
            (((range L.N).filter (fun n => H.edist (L.x n) z = (h : ℕ∞))).card : ℝ) * r ^ h =
            ∑ h ∈ range R0, ∑ n ∈ range L.N,
              if H.edist (L.x n) z = (h : ℕ∞) then r ^ h else 0 := by
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        rw [hrhs, Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ => ?_
        by_cases hlt : H.edist (L.x n) z < (R0 : ℕ∞)
        · rw [if_pos hlt]
          have hneTop : H.edist (L.x n) z ≠ ⊤ := ne_top_of_lt hlt
          set h0 := (H.edist (L.x n) z).toNat
          have heq0 : H.edist (L.x n) z = (h0 : ℕ∞) := (ENat.natCast_toNat hneTop).symm
          have hh0 : h0 ∈ range R0 := Finset.mem_range.2 (by rw [heq0] at hlt; exact_mod_cast hlt)
          rw [Finset.sum_eq_single h0]
          · simp [heq0]
          · intro h _ hhne
            have hne' : H.edist (L.x n) z ≠ (h : ℕ∞) := by
              rw [heq0]; intro e; exact hhne (by exact_mod_cast e.symm)
            rw [if_neg hne']
          · intro h0not; exact absurd hh0 h0not
        · rw [if_neg hlt]
          symm
          refine Finset.sum_eq_zero fun h hh => ?_
          have hne' : H.edist (L.x n) z ≠ (h : ℕ∞) := by
            intro e
            apply hlt
            rw [e]
            exact_mod_cast Finset.mem_range.1 hh
          rw [if_neg hne']
      rw [hgroup]
      calc ∑ h ∈ range R0,
              (((range L.N).filter (fun n => H.edist (L.x n) z = (h : ℕ∞))).card : ℝ) * r ^ h
          ≤ ∑ h ∈ range R0, ((2 * h + 1 : ℕ) : ℝ) * r ^ h := Finset.sum_le_sum fun h hh =>
            mul_le_mul_of_nonneg_right
              (by exact_mod_cast card_pivots_edist_eq_le hs.1 z (Finset.mem_range.1 hh))
              (pow_nonneg hr0 h)
        _ ≤ (1 + r) / (1 - r) ^ 2 := sum_linear_geom_le hr0 hr1 R0
    -- Tail sum over `≤ S` pivots
    have htail_sum : ∑ _n ∈ act.filter (fun n => ¬ L.x n = z),
        (Real.sqrt (2 * B)) ^ β * (Real.sqrt (((d : ℝ)⁻¹) ^ R0)) ^ β ≤
        (Real.sqrt (2 * B)) ^ β := by
      have hcardS : (act.filter (fun n => ¬ L.x n = z)).card ≤ S := by
        calc (act.filter (fun n => ¬ L.x n = z)).card
            ≤ act.card := Finset.card_filter_le _ _
          _ ≤ (range L.N).card := Finset.card_filter_le _ _
          _ = L.N := Finset.card_range _
          _ ≤ S := hs.1.2.1
      rw [Finset.sum_const, nsmul_eq_mul]
      calc ((act.filter (fun n => ¬ L.x n = z)).card : ℝ) *
              ((Real.sqrt (2 * B)) ^ β * (Real.sqrt (((d : ℝ)⁻¹) ^ R0)) ^ β)
          ≤ (S : ℝ) * ((Real.sqrt (2 * B)) ^ β * (Real.sqrt (((d : ℝ)⁻¹) ^ R0)) ^ β) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcardS) (by positivity)
        _ = (Real.sqrt (2 * B)) ^ β * ((S : ℝ) * (Real.sqrt (((d : ℝ)⁻¹) ^ R0)) ^ β) := by ring
        _ ≤ (Real.sqrt (2 * B)) ^ β * 1 :=
            mul_le_mul_of_nonneg_left (presR0_tail_decay hd hs.1.1 hβ_half) (by positivity)
        _ = (Real.sqrt (2 * B)) ^ β := mul_one _
    -- Combine diagonal + off-diagonal
    have hoff_sum : ∑ n ∈ act.filter (fun n => ¬ L.x n = z), |presU M L n A k z| ≤
        Kocc ^ 2 * Ccov * ((1 + r) / (1 - r) ^ 2 + (Real.sqrt (2 * B)) ^ β) := by
      have hsub : act.filter (fun n => ¬ L.x n = z) ⊆ range L.N :=
        (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
      calc ∑ n ∈ act.filter (fun n => ¬ L.x n = z), |presU M L n A k z|
          ≤ ∑ n ∈ act.filter (fun n => ¬ L.x n = z), Kocc ^ 2 * Ccov *
              ((if H.edist (L.x n) z < (R0 : ℕ∞) then r ^ (H.edist (L.x n) z).toNat else 0) +
                (Real.sqrt (2 * B)) ^ β * (Real.sqrt (((d : ℝ)⁻¹) ^ R0)) ^ β) :=
            Finset.sum_le_sum hoff_each
        _ = Kocc ^ 2 * Ccov *
              ((∑ n ∈ act.filter (fun n => ¬ L.x n = z),
                  if H.edist (L.x n) z < (R0 : ℕ∞) then r ^ (H.edist (L.x n) z).toNat else 0) +
                ∑ _n ∈ act.filter (fun n => ¬ L.x n = z),
                  (Real.sqrt (2 * B)) ^ β * (Real.sqrt (((d : ℝ)⁻¹) ^ R0)) ^ β) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
        _ ≤ Kocc ^ 2 * Ccov * ((1 + r) / (1 - r) ^ 2 + (Real.sqrt (2 * B)) ^ β) := by
            refine mul_le_mul_of_nonneg_left (add_le_add ?_ htail_sum) (by positivity)
            exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by
              split_ifs <;> positivity).trans hshort_sum
    linarith
  -- Part 3: `∑ z, A_z^2 ≤ C * m^2` from Part 1 by Cauchy–Schwarz
  have hpart3 : ∑ z, (∑ n ∈ act, |presU M L n A k z|) ^ 2 ≤ C * (act.card : ℝ) ^ 2 := by
    calc ∑ z, (∑ n ∈ act, |presU M L n A k z|) ^ 2
        ≤ ∑ z, (act.card : ℝ) * ∑ n ∈ act, |presU M L n A k z| ^ 2 :=
          Finset.sum_le_sum fun z _ => sq_sum_le_card_mul_sum_sq
      _ = (act.card : ℝ) * ∑ z, ∑ n ∈ act, presU M L n A k z ^ 2 := by
          rw [← Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun n _ => sq_abs _
      _ = (act.card : ℝ) * ∑ n ∈ act, ∑ z, presU M L n A k z ^ 2 := by rw [Finset.sum_comm]
      _ ≤ (act.card : ℝ) * ∑ _n ∈ act, C :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun n hn => (hpart1 n hn).1) (Nat.cast_nonneg _)
      _ = C * (act.card : ℝ) ^ 2 := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          ring
  exact ⟨hpart1, hpart2, hpart3⟩

end N
end SM
end SCClkSib
end CritFPTAS
