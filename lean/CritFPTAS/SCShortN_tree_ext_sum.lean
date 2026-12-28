import CritFPTAS.SCShortDefs

/-!
# Proof of `tree_ext_sum` (`SCShortN_tree_ext_sum`, sorry-free)

Source: `proof/shortening.md:108–110`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCShort

open Finset
open CritFPTAS.Probe2Layout
open CritFPTAS.SC.Proj

/-- Number of edges in the route to `z` equals `z.length` (`proof/shortening.md:108`). -/
private lemma card_routeE {n : ℕ} (z : Pos n) : (routeE z).card = z.length := by
  unfold routeE
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb h
  rw [Finset.mem_coe, Finset.mem_range] at ha hb
  have hlen := congrArg List.length h
  simp only [List.length_take] at hlen
  omega

/-- Deepest prefix length of `q` lying in `insert [] E` (`proof/shortening.md:108`). -/
private def depLen {n : ℕ} (E : Finset (Pos n)) (q : Pos n) : ℕ :=
  ((Finset.range (q.length + 1)).filter (fun k => q.take k ∈ insert ([] : Pos n) E)).max'
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _), by simp⟩⟩

private lemma depLen_le {n : ℕ} (E : Finset (Pos n)) (q : Pos n) :
    depLen E q ≤ q.length := by
  have hmem := Finset.max'_mem
    ((Finset.range (q.length + 1)).filter (fun k => q.take k ∈ insert ([] : Pos n) E))
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _), by simp⟩⟩
  have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hmem).1
  unfold depLen
  exact Nat.lt_succ_iff.mp hlt

private lemma take_depLen_mem {n : ℕ} (E : Finset (Pos n)) (q : Pos n) :
    q.take (depLen E q) ∈ insert ([] : Pos n) E := by
  have hmem := Finset.max'_mem
    ((Finset.range (q.length + 1)).filter (fun k => q.take k ∈ insert ([] : Pos n) E))
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _), by simp⟩⟩
  exact (Finset.mem_filter.mp hmem).2

private lemma take_not_mem_of_gt_depLen {n : ℕ} (E : Finset (Pos n)) (q : Pos n) {k : ℕ}
    (hgt : depLen E q < k) (hle : k ≤ q.length) : q.take k ∉ E := by
  intro hkE
  have hk_mem : k ∈ (Finset.range (q.length + 1)).filter
      (fun j => q.take j ∈ insert ([] : Pos n) E) :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle), Finset.mem_insert_of_mem hkE⟩
  have hle' : k ≤ depLen E q := Finset.le_max' _ k hk_mem
  omega

/-- Extending `E` by `routeE q` adds at least `q.length - depLen E q` new edges (`proof/shortening.md:108`). -/
private lemma card_union_routeE_ge {n : ℕ} (E : Finset (Pos n)) (q : Pos n) :
    E.card + (q.length - depLen E q) ≤ (E ∪ routeE q).card := by
  let k := depLen E q
  let newE : Finset (Pos n) := (Finset.Ico k q.length).image (fun j => q.take (j + 1))
  have hsub : newE ⊆ routeE q := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨j, hj, rfl⟩
    rw [Finset.mem_Ico] at hj
    exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj.2, rfl⟩
  have hdisj : Disjoint E newE := by
    refine Finset.disjoint_right.mpr ?_
    intro e he
    rcases Finset.mem_image.mp he with ⟨j, hj, rfl⟩
    rw [Finset.mem_Ico] at hj
    exact take_not_mem_of_gt_depLen E q (by omega) (by omega)
  have hcard_new : newE.card = q.length - k := by
    dsimp [newE]
    rw [Finset.card_image_of_injOn, Nat.card_Ico]
    intro a ha b hb h
    rw [Finset.mem_coe, Finset.mem_Ico] at ha hb
    have hlen := congrArg List.length h
    simp only [List.length_take] at hlen
    omega
  calc E.card + (q.length - k)
      = E.card + newE.card := by rw [hcard_new]
    _ = (E ∪ newE).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ (E ∪ routeE q).card := Finset.card_le_card (Finset.union_subset_union_right hsub)

/-- At most `(n + 1)^l` words share departure prefix `p` and extra length `l` (`proof/shortening.md:108`). -/
private lemma card_fiber_le {n : ℕ} (E S : Finset (Pos n)) (p : Pos n) (l : ℕ) :
    (S.filter (fun q => (q.take (depLen E q), q.length - depLen E q) = (p, l))).card ≤
      (n + 1) ^ l := by
  let F := S.filter (fun q => (q.take (depLen E q), q.length - depLen E q) = (p, l))
  let f : Pos n → (Fin l → Fin (n + 1)) :=
    fun q i => q.getD (p.length + i.1) ⟨0, Nat.succ_pos n⟩
  have hinj : (F : Set (Pos n)).InjOn f := by
    intro q₁ hq₁ q₂ hq₂ hfeq
    rw [Finset.mem_coe] at hq₁ hq₂
    have h1 := Prod.mk.inj (Finset.mem_filter.mp hq₁).2
    have h2 := Prod.mk.inj (Finset.mem_filter.mp hq₂).2
    have hk₁ : depLen E q₁ ≤ q₁.length := depLen_le E q₁
    have hk₂ : depLen E q₂ ≤ q₂.length := depLen_le E q₂
    have hp₁ : p.length = depLen E q₁ := by
      rw [← h1.1, List.length_take, Nat.min_eq_left hk₁]
    have hp₂ : p.length = depLen E q₂ := by
      rw [← h2.1, List.length_take, Nat.min_eq_left hk₂]
    have hlen₁ : q₁.length = p.length + l := by omega
    have hlen₂ : q₂.length = p.length + l := by omega
    refine List.ext_getElem (by omega) fun j hj₁ hj₂ => ?_
    by_cases hj : j < p.length
    · have hj_t1 : j < (q₁.take (depLen E q₁)).length := by rw [h1.1]; exact hj
      have hj_t2 : j < (q₂.take (depLen E q₂)).length := by rw [h2.1]; exact hj
      have ht1 : (q₁.take (depLen E q₁))[j]'hj_t1 = q₁[j]'hj₁ := List.getElem_take
      have ht2 : (q₂.take (depLen E q₂))[j]'hj_t2 = q₂[j]'hj₂ := List.getElem_take
      have hp_eq : (q₁.take (depLen E q₁))[j]'hj_t1 = (q₂.take (depLen E q₂))[j]'hj_t2 := by
        simp only [h1.1, h2.1]
      rw [← ht1, ← ht2, hp_eq]
    · let i : Fin l := ⟨j - p.length, by omega⟩
      have hi := congrFun hfeq i
      dsimp [f] at hi
      have hidx : p.length + i.1 = j := by dsimp [i]; omega
      simp only [hidx] at hi
      rw [List.getD_eq_getElem _ _ hj₁, List.getD_eq_getElem _ _ hj₂] at hi
      exact hi
  calc F.card
      ≤ (Finset.univ : Finset (Fin l → Fin (n + 1))).card :=
        Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
    _ = (n + 1) ^ l := by simp

/-- Single-route extension sum over an arbitrary edge set `E` (`proof/shortening.md:108`). -/
private lemma sum_dpow_union_routeE {n : ℕ} (hn : 2 ≤ n + 1) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (E S : Finset (Pos n)) (R : ℕ) (hSR : ∀ q ∈ S, q.length ≤ R) :
    ∑ q ∈ S, dpow n ((1 - ε) * ((E ∪ routeE q).card : ℝ)) ≤
      ((insert ([] : Pos n) E).card : ℝ) * ((R + 1 : ℕ) : ℝ) *
        ((n + 1 : ℕ) : ℝ) ^ (ε * (R : ℝ)) * dpow n ((1 - ε) * (E.card : ℝ)) := by
  set d : ℝ := ((n + 1 : ℕ) : ℝ)
  have hd_ge : (1 : ℝ) ≤ d := by
    dsimp [d]
    exact_mod_cast (by omega : 1 ≤ n + 1)
  have hd_pos : (0 : ℝ) < d := lt_of_lt_of_le zero_lt_one hd_ge
  let idx : Pos n → Pos n × ℕ := fun q => (q.take (depLen E q), q.length - depLen E q)
  have hmaps : ∀ q ∈ S, idx q ∈ (insert ([] : Pos n) E) ×ˢ Finset.range (R + 1) := by
    intro q hq
    rw [Finset.mem_product, Finset.mem_range]
    dsimp only [idx]
    exact ⟨take_depLen_mem E q, by have := hSR q hq; omega⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib_le : ∀ pl ∈ (insert ([] : Pos n) E) ×ˢ Finset.range (R + 1),
      ∑ q ∈ S.filter (fun q => idx q = pl),
        dpow n ((1 - ε) * ((E ∪ routeE q).card : ℝ)) ≤
        d ^ (ε * (R : ℝ)) * dpow n ((1 - ε) * (E.card : ℝ)) := by
    rintro ⟨p, l⟩ hpl
    rw [Finset.mem_product, Finset.mem_range] at hpl
    have hlR : l ≤ R := by omega
    have hterm : ∀ q ∈ S.filter (fun q => idx q = (p, l)),
        dpow n ((1 - ε) * ((E ∪ routeE q).card : ℝ)) ≤
          dpow n ((1 - ε) * (E.card : ℝ)) * d ^ (-(1 - ε) * (l : ℝ)) := by
      intro q hq
      have hql : q.length - depLen E q = l := (Prod.mk.inj (Finset.mem_filter.mp hq).2).2
      have hcard : E.card + l ≤ (E ∪ routeE q).card := by
        rw [← hql]; exact card_union_routeE_ge E q
      have hcardR : (E.card : ℝ) + (l : ℝ) ≤ ((E ∪ routeE q).card : ℝ) := by
        exact_mod_cast hcard
      have hexp : -(1 - ε) * ((E ∪ routeE q).card : ℝ) ≤
          -(1 - ε) * (E.card : ℝ) + -(1 - ε) * (l : ℝ) := by
        nlinarith
      unfold dpow
      calc d ^ (-((1 - ε) * ((E ∪ routeE q).card : ℝ)))
          = d ^ (-(1 - ε) * ((E ∪ routeE q).card : ℝ)) := by ring_nf
        _ ≤ d ^ (-(1 - ε) * (E.card : ℝ) + -(1 - ε) * (l : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hd_ge hexp
        _ = d ^ (-(1 - ε) * (E.card : ℝ)) * d ^ (-(1 - ε) * (l : ℝ)) :=
            Real.rpow_add hd_pos _ _
        _ = d ^ (-((1 - ε) * (E.card : ℝ))) * d ^ (-(1 - ε) * (l : ℝ)) := by ring_nf
    have hcnt : ((S.filter (fun q => idx q = (p, l))).card : ℝ) ≤ d ^ l := by
      have hnat := card_fiber_le E S p l
      have hcast : ((S.filter (fun q => idx q = (p, l))).card : ℝ) ≤ (((n + 1) ^ l : ℕ) : ℝ) := by
        exact_mod_cast hnat
      simpa [d] using hcast
    have hpow_comb : d ^ l * d ^ (-(1 - ε) * (l : ℝ)) = d ^ (ε * (l : ℝ)) := by
      rw [← Real.rpow_natCast d l, ← Real.rpow_add hd_pos]
      congr 1; ring
    have hpow_le : d ^ (ε * (l : ℝ)) ≤ d ^ (ε * (R : ℝ)) := by
      refine Real.rpow_le_rpow_of_exponent_le hd_ge ?_
      have hlR' : (l : ℝ) ≤ (R : ℝ) := by exact_mod_cast hlR
      nlinarith
    have hdpow_nn : 0 ≤ dpow n ((1 - ε) * (E.card : ℝ)) := by unfold dpow; positivity
    have hfac_nn : 0 ≤ dpow n ((1 - ε) * (E.card : ℝ)) * d ^ (-(1 - ε) * (l : ℝ)) := by positivity
    calc ∑ q ∈ S.filter (fun q => idx q = (p, l)),
            dpow n ((1 - ε) * ((E ∪ routeE q).card : ℝ))
        ≤ ∑ _q ∈ S.filter (fun q => idx q = (p, l)),
            (dpow n ((1 - ε) * (E.card : ℝ)) * d ^ (-(1 - ε) * (l : ℝ))) :=
          Finset.sum_le_sum hterm
      _ = ((S.filter (fun q => idx q = (p, l))).card : ℝ) *
            (dpow n ((1 - ε) * (E.card : ℝ)) * d ^ (-(1 - ε) * (l : ℝ))) := by
          simp
      _ ≤ d ^ l * (dpow n ((1 - ε) * (E.card : ℝ)) * d ^ (-(1 - ε) * (l : ℝ))) :=
          mul_le_mul_of_nonneg_right hcnt hfac_nn
      _ = (d ^ l * d ^ (-(1 - ε) * (l : ℝ))) * dpow n ((1 - ε) * (E.card : ℝ)) := by ring
      _ = d ^ (ε * (l : ℝ)) * dpow n ((1 - ε) * (E.card : ℝ)) := by rw [hpow_comb]
      _ ≤ d ^ (ε * (R : ℝ)) * dpow n ((1 - ε) * (E.card : ℝ)) :=
          mul_le_mul_of_nonneg_right hpow_le hdpow_nn
  calc ∑ pl ∈ (insert ([] : Pos n) E) ×ˢ Finset.range (R + 1),
          ∑ q ∈ S.filter (fun q => idx q = pl),
            dpow n ((1 - ε) * ((E ∪ routeE q).card : ℝ))
      ≤ ∑ _pl ∈ (insert ([] : Pos n) E) ×ˢ Finset.range (R + 1),
          (d ^ (ε * (R : ℝ)) * dpow n ((1 - ε) * (E.card : ℝ))) :=
        Finset.sum_le_sum hfib_le
    _ = (((insert ([] : Pos n) E) ×ˢ Finset.range (R + 1)).card : ℝ) *
          (d ^ (ε * (R : ℝ)) * dpow n ((1 - ε) * (E.card : ℝ))) := by simp
    _ = ((insert ([] : Pos n) E).card : ℝ) * ((R + 1 : ℕ) : ℝ) *
          d ^ (ε * (R : ℝ)) * dpow n ((1 - ε) * (E.card : ℝ)) := by
        rw [Finset.card_product, Finset.card_range, Nat.cast_mul]; ring

/-- Proof of node `tree_ext_sum` (`proof/shortening.md:108–110`). -/
theorem tree_ext_sum_proof (n : ℕ) : TreeExtSumStmt n := by
  intro hn ε hε0 hε1 T0 R hR y hy
  set d : ℝ := ((n + 1 : ℕ) : ℝ)
  have hd_pos : (0 : ℝ) < d := by dsimp [d]; positivity
  have hunion2 : ∀ z : Pos n, unionLen [y, z] = (routeE y ∪ routeE z).card := by
    intro z; simp [unionLen]
  have hunion3 : ∀ z q : Pos n, unionLen [y, z, q] = ((routeE y ∪ routeE z) ∪ routeE q).card := by
    intro z q; simp [unionLen, Finset.union_assoc]
  have hpart1 :
      ∑ z ∈ allPos T0, dpow n ((1 - ε) * (unionLen [y, z] : ℝ)) ≤
        ((R + 1 : ℕ) : ℝ) ^ 2 * d ^ (ε * (R : ℝ)) *
          dpow n ((1 - ε) * (y.length : ℝ)) := by
    have hmain := sum_dpow_union_routeE hn hε0 hε1 (routeE y) (allPos T0) R hR
    have hcard_y : (routeE y).card = y.length := card_routeE y
    have hcard_ins : ((insert ([] : Pos n) (routeE y)).card : ℝ) ≤ ((R + 1 : ℕ) : ℝ) := by
      have h1 : (insert ([] : Pos n) (routeE y)).card ≤ R + 1 :=
        calc (insert ([] : Pos n) (routeE y)).card
            ≤ (routeE y).card + 1 := Finset.card_insert_le _ _
          _ = y.length + 1 := by rw [hcard_y]
          _ ≤ R + 1 := by omega
      exact_mod_cast h1
    have htail_nn : 0 ≤ ((R + 1 : ℕ) : ℝ) * d ^ (ε * (R : ℝ)) *
        dpow n ((1 - ε) * (y.length : ℝ)) := by
      unfold dpow; positivity
    calc ∑ z ∈ allPos T0, dpow n ((1 - ε) * (unionLen [y, z] : ℝ))
        = ∑ z ∈ allPos T0, dpow n ((1 - ε) * ((routeE y ∪ routeE z).card : ℝ)) := by
            simp_rw [hunion2]
      _ ≤ ((insert ([] : Pos n) (routeE y)).card : ℝ) * ((R + 1 : ℕ) : ℝ) *
            d ^ (ε * (R : ℝ)) * dpow n ((1 - ε) * ((routeE y).card : ℝ)) := hmain
      _ = ((insert ([] : Pos n) (routeE y)).card : ℝ) *
            (((R + 1 : ℕ) : ℝ) * d ^ (ε * (R : ℝ)) *
              dpow n ((1 - ε) * (y.length : ℝ))) := by rw [hcard_y]; ring
      _ ≤ ((R + 1 : ℕ) : ℝ) *
            (((R + 1 : ℕ) : ℝ) * d ^ (ε * (R : ℝ)) *
              dpow n ((1 - ε) * (y.length : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard_ins htail_nn
      _ = ((R + 1 : ℕ) : ℝ) ^ 2 * d ^ (ε * (R : ℝ)) *
            dpow n ((1 - ε) * (y.length : ℝ)) := by ring
  refine ⟨hpart1, ?_⟩
  have hinner : ∀ z ∈ allPos T0,
      ∑ q ∈ allPos T0, dpow n ((1 - ε) * (unionLen [y, z, q] : ℝ)) ≤
        (2 * ((R + 1 : ℕ) : ℝ) ^ 2 * d ^ (ε * (R : ℝ))) *
          dpow n ((1 - ε) * (unionLen [y, z] : ℝ)) := by
    intro z hz
    have hmain := sum_dpow_union_routeE hn hε0 hε1 (routeE y ∪ routeE z) (allPos T0) R hR
    have hcard_ins :
        ((insert ([] : Pos n) (routeE y ∪ routeE z)).card : ℝ) ≤ 2 * ((R + 1 : ℕ) : ℝ) := by
      have hzR : z.length ≤ R := hR z hz
      have h1 : (insert ([] : Pos n) (routeE y ∪ routeE z)).card ≤ 2 * (R + 1) :=
        calc (insert ([] : Pos n) (routeE y ∪ routeE z)).card
            ≤ (routeE y ∪ routeE z).card + 1 := Finset.card_insert_le _ _
          _ ≤ (routeE y).card + (routeE z).card + 1 :=
              Nat.add_le_add_right (Finset.card_union_le _ _) 1
          _ = y.length + z.length + 1 := by rw [card_routeE, card_routeE]
          _ ≤ 2 * (R + 1) := by omega
      have hcast : ((insert ([] : Pos n) (routeE y ∪ routeE z)).card : ℝ) ≤
          ((2 * (R + 1) : ℕ) : ℝ) := by exact_mod_cast h1
      simpa [Nat.cast_mul] using hcast
    have htail_nn : 0 ≤ ((R + 1 : ℕ) : ℝ) * d ^ (ε * (R : ℝ)) *
        dpow n ((1 - ε) * ((routeE y ∪ routeE z).card : ℝ)) := by
      unfold dpow; positivity
    calc ∑ q ∈ allPos T0, dpow n ((1 - ε) * (unionLen [y, z, q] : ℝ))
        = ∑ q ∈ allPos T0,
            dpow n ((1 - ε) * (((routeE y ∪ routeE z) ∪ routeE q).card : ℝ)) := by
            simp_rw [hunion3]
      _ ≤ ((insert ([] : Pos n) (routeE y ∪ routeE z)).card : ℝ) * ((R + 1 : ℕ) : ℝ) *
            d ^ (ε * (R : ℝ)) *
            dpow n ((1 - ε) * ((routeE y ∪ routeE z).card : ℝ)) := hmain
      _ = ((insert ([] : Pos n) (routeE y ∪ routeE z)).card : ℝ) *
            (((R + 1 : ℕ) : ℝ) * d ^ (ε * (R : ℝ)) *
              dpow n ((1 - ε) * ((routeE y ∪ routeE z).card : ℝ))) := by ring
      _ ≤ (2 * ((R + 1 : ℕ) : ℝ)) *
            (((R + 1 : ℕ) : ℝ) * d ^ (ε * (R : ℝ)) *
              dpow n ((1 - ε) * ((routeE y ∪ routeE z).card : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard_ins htail_nn
      _ = (2 * ((R + 1 : ℕ) : ℝ) ^ 2 * d ^ (ε * (R : ℝ))) *
            dpow n ((1 - ε) * (unionLen [y, z] : ℝ)) := by rw [hunion2]; ring
  have hfac_nn : 0 ≤ 2 * ((R + 1 : ℕ) : ℝ) ^ 2 * d ^ (ε * (R : ℝ)) := by positivity
  have hpow2 : d ^ (ε * (R : ℝ)) * d ^ (ε * (R : ℝ)) = d ^ (2 * ε * (R : ℝ)) := by
    rw [← Real.rpow_add hd_pos]
    congr 1; ring
  calc ∑ z ∈ allPos T0, ∑ q ∈ allPos T0, dpow n ((1 - ε) * (unionLen [y, z, q] : ℝ))
      ≤ ∑ z ∈ allPos T0,
          (2 * ((R + 1 : ℕ) : ℝ) ^ 2 * d ^ (ε * (R : ℝ))) *
            dpow n ((1 - ε) * (unionLen [y, z] : ℝ)) :=
        Finset.sum_le_sum hinner
    _ = (2 * ((R + 1 : ℕ) : ℝ) ^ 2 * d ^ (ε * (R : ℝ))) *
          ∑ z ∈ allPos T0, dpow n ((1 - ε) * (unionLen [y, z] : ℝ)) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (2 * ((R + 1 : ℕ) : ℝ) ^ 2 * d ^ (ε * (R : ℝ))) *
          (((R + 1 : ℕ) : ℝ) ^ 2 * d ^ (ε * (R : ℝ)) *
            dpow n ((1 - ε) * (y.length : ℝ))) :=
        mul_le_mul_of_nonneg_left hpart1 hfac_nn
    _ = 2 * ((R + 1 : ℕ) : ℝ) ^ 4 * (d ^ (ε * (R : ℝ)) * d ^ (ε * (R : ℝ))) *
          dpow n ((1 - ε) * (y.length : ℝ)) := by ring
    _ = 2 * ((R + 1 : ℕ) : ℝ) ^ 4 * d ^ (2 * ε * (R : ℝ)) *
          dpow n ((1 - ε) * (y.length : ℝ)) := by rw [hpow2]

end CritFPTAS.SCShort
