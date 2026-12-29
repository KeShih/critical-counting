import CritFPTAS.CA1V2_P16_alt_agyR2_Z4Mat_Blk

/-!
# CA-1 v2, P16 (`altAgyR2`). Chain and route-level `nablaQ` bounds for `z4C`, `k3C`, `z4DO_K`, `z4DO_Delta`

Lifts `nablaQ_z4bA_le_of_rate` and `nablaQ_z4bC_le_of_rate` (`Z4Mat_Blk.lean`) to full regular
chains, full routes `z4C`/`k3C`, branch-`.d` override differences `k3C none - k3C ov`, and all
4 `k4case2` branches of `z4DO_K` and `z4DO_Delta` on ALL of `dom L₀`:

1. **3-set `unionLen` arithmetic**: `unionLen_triple_add_inter_eq`, `unionLen_triple_le_offdiag`,
   `unionLen_triple_eq_pair_of_prefix`, `unionLen_triple_le_add_of_dropLast`,
   `unionLen_step_ge_add_tail`, `sum_geom_dpow_prefix_le`, `sum_geom_dpow_shift_le`.
2. **Regular-chain product `nablaQ` (`nablaQ_z4Q_prod_le_of_rate`)**: exact diagonal +
   off-diagonal telescoping of `∏_{k<r} z4bA` vs `∏_{k<r} bA`.
3. **Full route `nablaQ` (`nablaQ_z4C_le_of_rate`, `nablaQ_k3C_le_of_rate`)**: first leaf-flip
   and mixed second difference for `z4C` and `k3C` (with `k3C` first leaf-flip for arbitrary
   `γ ∈ leaves T0` obtained as the `W = 0` corollary!).
4. **Branch-`.d` override mixed difference (`nablaQ_k3C_none_sub_ov_le_of_rate`)**: bounds
   `‖(k3C none st₁ z - k3C none st₀ z) - (k3C ov st₁ z - k3C ov st₀ z)‖` when `¬ (a <+: γ)`.
5. **All-case `z4DO_K` & `z4DO_Delta` `nablaQ` bounds**: `nablaQ_z4DO_K_le_of_rate`,
   `nablaQ_z4DO_Delta_le_of_rate`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.altAgyR2

open Finset AH ReadoutAsm CA2 SC.Phi SC.Phi.K4 SC.Proj SCShort
open Probe2Layout Probe2Layout.PTree

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

/-! ## 1. Three-set `unionLen` identities and geometric block-prefix sums -/

section UnionLenTriple

variable {n : ℕ}

lemma routeE_subset_of_prefix {a b : Pos n} (h : a <+: b) : routeE a ⊆ routeE b := by
  intro p hp
  obtain ⟨h1, hpa⟩ := (mem_routeE_iff a p).mp hp
  exact (mem_routeE_iff b p).mpr ⟨h1, hpa.trans h⟩

lemma unionLen_triple_eq_card (z γ y : Pos n) :
    unionLen [z, γ, y] = (routeE z ∪ (routeE γ ∪ routeE y)).card := by
  simp [unionLen]

lemma unionLen_triple_add_inter_eq {v z γ y : Pos n}
    (hvz : v <+: z) (hvγ : v <+: γ) (hvy : v <+: y) :
    v.length ≤ (routeE z ∩ (routeE γ ∪ routeE y)).card ∧
    unionLen [z, γ, y] + ((routeE z ∩ (routeE γ ∪ routeE y)).card - v.length) =
      z.length + unionLenFrom v [γ, y] := by
  have hv_sub : routeE v ⊆ routeE z ∩ (routeE γ ∪ routeE y) :=
    Finset.subset_inter (routeE_subset_of_prefix hvz)
      ((routeE_subset_of_prefix hvγ).trans Finset.subset_union_left)
  have hle : v.length ≤ (routeE z ∩ (routeE γ ∪ routeE y)).card := by
    simpa only [routeE_card] using Finset.card_le_card hv_sub
  refine ⟨hle, ?_⟩
  have h1 : unionLen [z, γ, y] + (routeE z ∩ (routeE γ ∪ routeE y)).card =
      z.length + unionLen [γ, y] := by
    rw [unionLen_triple_eq_card, Finset.card_union_add_card_inter, routeE_card]
    simp [unionLen]
  have h2 := length_add_unionLenFrom_eq hvγ hvy
  omega

lemma unionLen_triple_le_offdiag (z γ y : Pos n) :
    unionLen [z, γ, y] ≤
      z.length + (γ.length - (routeE z ∩ routeE γ).card) +
        (y.length - (routeE z ∩ routeE y).card) := by
  rw [unionLen_triple_eq_card]
  have hsub : routeE z ∪ (routeE γ ∪ routeE y) ⊆
      routeE z ∪ (routeE γ \ routeE z) ∪ (routeE y \ routeE z) := by
    intro p hp
    rcases Finset.mem_union.mp hp with hpz | hgy
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hpz)
    · by_cases hmem : p ∈ routeE z
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hmem)
      · rcases Finset.mem_union.mp hgy with hpγ | hpy
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hpγ, hmem⟩))
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hpy, hmem⟩)
  have hc1 : (routeE γ \ routeE z).card = γ.length - (routeE z ∩ routeE γ).card := by
    have h := Finset.card_sdiff_add_card_inter (routeE γ) (routeE z)
    rw [routeE_card, Finset.inter_comm] at h; omega
  have hc2 : (routeE y \ routeE z).card = y.length - (routeE z ∩ routeE y).card := by
    have h := Finset.card_sdiff_add_card_inter (routeE y) (routeE z)
    rw [routeE_card, Finset.inter_comm] at h; omega
  calc (routeE z ∪ (routeE γ ∪ routeE y)).card
      ≤ (routeE z ∪ (routeE γ \ routeE z) ∪ (routeE y \ routeE z)).card := Finset.card_le_card hsub
    _ ≤ (routeE z ∪ (routeE γ \ routeE z)).card + (routeE y \ routeE z).card := Finset.card_union_le _ _
    _ ≤ (routeE z).card + (routeE γ \ routeE z).card + (routeE y \ routeE z).card :=
        Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ = z.length + (γ.length - (routeE z ∩ routeE γ).card) +
          (y.length - (routeE z ∩ routeE y).card) := by rw [routeE_card, hc1, hc2]

lemma unionLen_triple_eq_pair_of_prefix {z γ y : Pos n} (h : y <+: z ∨ y <+: γ) :
    unionLen [z, γ, y] = unionLen [z, γ] := by
  have hsub : routeE y ⊆ routeE z ∪ routeE γ := by
    rcases h with hz | hγ
    · exact (routeE_subset_of_prefix hz).trans Finset.subset_union_left
    · exact (routeE_subset_of_prefix hγ).trans Finset.subset_union_right
  have heq : routeE z ∪ (routeE γ ∪ routeE y) = routeE z ∪ routeE γ := by
    rw [← Finset.union_assoc, Finset.union_eq_left.mpr hsub]
  simp only [unionLen, List.foldr_cons, List.foldr_nil, Finset.union_empty, heq]

lemma unionLen_triple_le_add_of_dropLast_prefix {z γ γ' y : Pos n}
    (hne : γ' ≠ []) (hdrop : γ'.dropLast <+: z) (hy : y <+: γ') :
    unionLen [z, y] ≤ z.length + 1 ∧ unionLen [z, γ, y] ≤ unionLen [z, γ] + 1 := by
  have hsub' : routeE γ' ⊆ insert γ' (routeE z) := by
    intro p hp
    obtain ⟨hp1, hp_pre⟩ := (mem_routeE_iff γ' p).mp hp
    by_cases hpeq : p = γ'
    · exact hpeq ▸ Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem ((mem_routeE_iff z p).mpr ⟨hp1, ?_⟩)
      have hlt : p.length < γ'.length := by
        have hle := hp_pre.length_le
        by_contra hge
        have heq_len : p.length = γ'.length := by omega
        have e := List.prefix_iff_eq_take.mp hp_pre
        rw [heq_len, List.take_length] at e
        exact hpeq e
      have h1 : p = γ'.take p.length := List.prefix_iff_eq_take.mp hp_pre
      have hp_dl : p <+: γ'.dropLast := by
        rw [h1, List.dropLast_eq_take,
          show γ'.take p.length = (γ'.take (γ'.length - 1)).take p.length by
            rw [List.take_take, min_eq_left (by omega)]]
        exact List.take_prefix _ _
      exact hp_dl.trans hdrop
  have hy_sub : routeE y ⊆ insert γ' (routeE z) := (routeE_subset_of_prefix hy).trans hsub'
  constructor
  · have h1 : routeE z ∪ routeE y ⊆ insert γ' (routeE z) :=
      Finset.union_subset (Finset.subset_insert _ _) hy_sub
    calc unionLen [z, y] = (routeE z ∪ routeE y).card := by simp [unionLen]
      _ ≤ (insert γ' (routeE z)).card := Finset.card_le_card h1
      _ ≤ (routeE z).card + 1 := Finset.card_insert_le _ _
      _ = z.length + 1 := by rw [routeE_card]
  · have h1 : routeE z ∪ (routeE γ ∪ routeE y) ⊆ insert γ' (routeE z ∪ routeE γ) := by
      intro p hp
      rcases Finset.mem_union.mp hp with hpz | hgy
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hpz)
      · rcases Finset.mem_union.mp hgy with hpγ | hpy
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hpγ)
        · rcases Finset.mem_insert.mp (hy_sub hpy) with rfl | hpz
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hpz)
    calc unionLen [z, γ, y] = (routeE z ∪ (routeE γ ∪ routeE y)).card := unionLen_triple_eq_card z γ y
      _ ≤ (insert γ' (routeE z ∪ routeE γ)).card := Finset.card_le_card h1
      _ ≤ (routeE z ∪ routeE γ).card + 1 := Finset.card_insert_le _ _
      _ = unionLen [z, γ] + 1 := by simp [unionLen]

lemma unionLen_triple_le_add_of_dropLast {z γ γ' y : Pos n}
    (hne : γ' ≠ []) (hdrop : γ'.dropLast = z) (hy : y <+: γ') :
    unionLen [z, y] ≤ z.length + 1 ∧ unionLen [z, γ, y] ≤ unionLen [z, γ] + 1 :=
  unionLen_triple_le_add_of_dropLast_prefix hne (hdrop ▸ List.prefix_refl z) hy

lemma unionLen_triple_le_pair_add_len (z γ y : Pos n) :
    unionLen [z, γ, y] ≤ unionLen [z, y] + γ.length := by
  rw [unionLen_triple_eq_card]
  have h1 : routeE z ∪ (routeE γ ∪ routeE y) = (routeE z ∪ routeE y) ∪ routeE γ := by
    ext x; simp only [Finset.mem_union]; tauto
  rw [h1]
  calc ((routeE z ∪ routeE y) ∪ routeE γ).card
      ≤ (routeE z ∪ routeE y).card + (routeE γ).card := Finset.card_union_le _ _
    _ = unionLen [z, y] + γ.length := by simp [unionLen, routeE_card]

lemma unionLen_triple_le_pair_add_sub {v z γ y : Pos n} (hvz : v <+: z) (hvγ : v <+: γ) :
    unionLen [z, γ, y] ≤ unionLen [z, y] + (γ.length - v.length) := by
  rw [unionLen_triple_eq_card]
  have h1 : routeE z ∪ (routeE γ ∪ routeE y) ⊆ (routeE z ∪ routeE y) ∪ (routeE γ \ routeE v) := by
    intro p hp
    rcases Finset.mem_union.mp hp with hpz | hgy
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hpz)
    · rcases Finset.mem_union.mp hgy with hpγ | hpy
      · by_cases hpv : p ∈ routeE v
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (routeE_subset_of_prefix hvz hpv))
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hpγ, hpv⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hpy)
  have hcard_sdiff : (routeE γ \ routeE v).card = γ.length - v.length := by
    have h := Finset.card_sdiff_add_card_inter (routeE γ) (routeE v)
    rw [Finset.inter_eq_right.mpr (routeE_subset_of_prefix hvγ), routeE_card, routeE_card] at h
    omega
  calc (routeE z ∪ (routeE γ ∪ routeE y)).card
      ≤ ((routeE z ∪ routeE y) ∪ (routeE γ \ routeE v)).card := Finset.card_le_card h1
    _ ≤ (routeE z ∪ routeE y).card + (routeE γ \ routeE v).card := Finset.card_union_le _ _
    _ = unionLen [z, y] + (γ.length - v.length) := by simp [unionLen, hcard_sdiff]

lemma unionLen_pair_le_take_add_sub {v z γ : Pos n} (hvz : v <+: z) :
    unionLen [z, γ] ≤ unionLen [v, γ] + (z.length - v.length) := by
  have h1 : routeE z ∪ routeE γ ⊆ (routeE v ∪ routeE γ) ∪ (routeE z \ routeE v) := by
    intro p hp
    rcases Finset.mem_union.mp hp with hpz | hpγ
    · by_cases hpv : p ∈ routeE v
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hpv)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hpz, hpv⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hpγ)
  have hcard_sdiff : (routeE z \ routeE v).card = z.length - v.length := by
    have h := Finset.card_sdiff_add_card_inter (routeE z) (routeE v)
    rw [Finset.inter_eq_right.mpr (routeE_subset_of_prefix hvz), routeE_card, routeE_card] at h
    omega
  calc unionLen [z, γ] = (routeE z ∪ routeE γ).card := by simp [unionLen]
    _ ≤ ((routeE v ∪ routeE γ) ∪ (routeE z \ routeE v)).card := Finset.card_le_card h1
    _ ≤ (routeE v ∪ routeE γ).card + (routeE z \ routeE v).card := Finset.card_union_le _ _
    _ = unionLen [v, γ] + (z.length - v.length) := by simp [unionLen, hcard_sdiff]

lemma unionLen_triple_le_take_add_sub {v z γ y : Pos n} (hvz : v <+: z) :
    unionLen [z, γ, y] ≤ unionLen [v, γ, y] + (z.length - v.length) := by
  have h1 : routeE z ∪ (routeE γ ∪ routeE y) ⊆
      (routeE v ∪ (routeE γ ∪ routeE y)) ∪ (routeE z \ routeE v) := by
    intro p hp
    rcases Finset.mem_union.mp hp with hpz | hgy
    · by_cases hpv : p ∈ routeE v
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hpv)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hpz, hpv⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hgy)
  have hcard_sdiff : (routeE z \ routeE v).card = z.length - v.length := by
    have h := Finset.card_sdiff_add_card_inter (routeE z) (routeE v)
    rw [Finset.inter_eq_right.mpr (routeE_subset_of_prefix hvz), routeE_card, routeE_card] at h
    omega
  calc unionLen [z, γ, y] = (routeE z ∪ (routeE γ ∪ routeE y)).card := unionLen_triple_eq_card z γ y
    _ ≤ ((routeE v ∪ (routeE γ ∪ routeE y)) ∪ (routeE z \ routeE v)).card := Finset.card_le_card h1
    _ ≤ (routeE v ∪ (routeE γ ∪ routeE y)).card + (routeE z \ routeE v).card := Finset.card_union_le _ _
    _ = unionLen [v, γ, y] + (z.length - v.length) := by rw [unionLen_triple_eq_card, hcard_sdiff]

lemma unionLen_step_ge_add_tail {L r j : ℕ} {z y : Pos n}
    (hjr : j < r) (hrL : r * L ≤ z.length) (hvy : z.take (j * L) <+: y) :
    let vr := z.take (r * L)
    let vj := z.take (j * L)
    let vj1 := z.take ((j + 1) * L)
    L + (y.length - (routeE vr ∩ routeE y).card) +
      ((routeE vr ∩ routeE y).card - (j + 1) * L) ≤ unionLenFrom vj [vj1, y] := by
  dsimp only
  set vr := z.take (r * L)
  set vj := z.take (j * L)
  set vj1 := z.take ((j + 1) * L)
  have hvj_len : vj.length = j * L := by
    rw [List.length_take, min_eq_left (by nlinarith)]
  have hvj1_len : vj1.length = (j + 1) * L := by
    rw [List.length_take, min_eq_left (by nlinarith)]
  have hvj_pre : vj <+: vj1 := by
    rw [show vj = vj1.take (j * L) by
      dsimp only [vj, vj1]; rw [List.take_take, min_eq_left (Nat.mul_le_mul_right L (Nat.le_succ j))]]
    exact List.take_prefix _ _
  have hvj1_pre : vj1 <+: vr := by
    rw [show vj1 = vr.take ((j + 1) * L) by
      dsimp only [vj1, vr]; rw [List.take_take, min_eq_left (Nat.mul_le_mul_right L hjr)]]
    exact List.take_prefix _ _
  have h1 := length_add_unionLenFrom_eq hvj_pre hvy
  have h2 := unionLen_pair_eq vj1 y
  have h3 : (routeE vj1 ∩ routeE y).card ≤ (routeE vr ∩ routeE y).card :=
    Finset.card_le_card (Finset.inter_subset_inter_right (routeE_subset_of_prefix hvj1_pre))
  have h4 : (routeE vj1 ∩ routeE y).card ≤ vj1.length := inter_card_le_left _ _
  have h5 : (routeE vr ∩ routeE y).card ≤ y.length := inter_card_le_right _ _
  rw [hvj_len] at h1
  rw [hvj1_len] at h2 h4
  have hL_eq : (j + 1) * L = j * L + L := by ring
  omega

lemma sum_geom_dpow_prefix_le {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    {lam : ℝ} (hlam : lam ≤ D8.decay (plan hd Q ε h)) {L : ℕ} (hL : 1 ≤ L) (r c : ℕ) :
    ∑ k ∈ (range r).filter (fun k => k * L ≤ c),
      dpow (d - 1) ((1 - lam) * ((c - k * L : ℕ) : ℝ)) ≤ 3 := by
  let f : ℕ → ℕ := fun k => c - k * L
  have hinj : Set.InjOn f (((range r).filter (fun k => k * L ≤ c) : Finset ℕ) : Set ℕ) := by
    intro a ha b hb heq
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    dsimp only [f] at heq
    have hmul : a * L = b * L := by omega
    exact Nat.eq_of_mul_eq_mul_right (by omega) hmul
  have hsub : ((range r).filter (fun k => k * L ≤ c)).image f ⊆ range (c + 1) := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_range.mpr (by dsimp only [f]; omega)
  calc ∑ k ∈ (range r).filter (fun k => k * L ≤ c),
          dpow (d - 1) ((1 - lam) * ((c - k * L : ℕ) : ℝ))
      = ∑ x ∈ ((range r).filter (fun k => k * L ≤ c)).image f,
          dpow (d - 1) ((1 - lam) * (x : ℝ)) :=
          (Finset.sum_image (f := fun x : ℕ => dpow (d - 1) ((1 - lam) * (x : ℝ))) hinj).symm
    _ ≤ ∑ x ∈ range (c + 1), dpow (d - 1) ((1 - lam) * (x : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => SC.Proj.dpow_nonneg _ _)
    _ ≤ 3 := geom_dpow_one_sub_rate_le hd Q ε h hlam (c + 1)

lemma sum_geom_dpow_shift_le {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    {lam : ℝ} (hlam : lam ≤ D8.decay (plan hd Q ε h)) {L : ℕ} (hL : 1 ≤ L) (r c : ℕ) :
    ∑ j ∈ (range r).filter (fun j => j * L ≤ c),
      dpow (d - 1) ((1 - lam) * ((c - (j + 1) * L : ℕ) : ℝ)) ≤ 4 := by
  classical
  set S := (range r).filter (fun j => j * L ≤ c)
  rw [← Finset.sum_filter_add_sum_filter_not S (fun j => (j + 1) * L ≤ c)]
  have h1 : ∑ j ∈ S.filter (fun j => (j + 1) * L ≤ c),
      dpow (d - 1) ((1 - lam) * ((c - (j + 1) * L : ℕ) : ℝ)) ≤ 3 := by
    let f : ℕ → ℕ := fun j => c - (j + 1) * L
    have hinj : Set.InjOn f ((S.filter (fun j => (j + 1) * L ≤ c) : Finset ℕ) : Set ℕ) := by
      intro a ha b hb heq
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      dsimp only [f] at heq
      have hmul : (a + 1) * L = (b + 1) * L := by omega
      have := Nat.eq_of_mul_eq_mul_right (by omega) hmul
      omega
    have hsub : (S.filter (fun j => (j + 1) * L ≤ c)).image f ⊆ range (c + 1) := by
      intro x hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_range.mpr (by dsimp only [f]; omega)
    calc _ = ∑ x ∈ (S.filter (fun j => (j + 1) * L ≤ c)).image f,
              dpow (d - 1) ((1 - lam) * (x : ℝ)) :=
              (Finset.sum_image (f := fun x : ℕ => dpow (d - 1) ((1 - lam) * (x : ℝ))) hinj).symm
      _ ≤ ∑ x ∈ range (c + 1), dpow (d - 1) ((1 - lam) * (x : ℝ)) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => SC.Proj.dpow_nonneg _ _)
      _ ≤ 3 := geom_dpow_one_sub_rate_le hd Q ε h hlam (c + 1)
  have h2 : ∑ j ∈ S.filter (fun j => ¬ (j + 1) * L ≤ c),
      dpow (d - 1) ((1 - lam) * ((c - (j + 1) * L : ℕ) : ℝ)) ≤ 1 := by
    have hcard : (S.filter (fun j => ¬ (j + 1) * L ≤ c)).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun a ha b hb => ?_
      have ha1 := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
      have ha2 : c < (a + 1) * L := Nat.lt_of_not_ge (Finset.mem_filter.mp ha).2
      have hb1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
      have hb2 : c < (b + 1) * L := Nat.lt_of_not_ge (Finset.mem_filter.mp hb).2
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have : (a + 1) * L ≤ b * L := Nat.mul_le_mul_right L hlt
        omega
      · have : (b + 1) * L ≤ a * L := Nat.mul_le_mul_right L hgt
        omega
    calc ∑ j ∈ S.filter (fun j => ¬ (j + 1) * L ≤ c),
            dpow (d - 1) ((1 - lam) * ((c - (j + 1) * L : ℕ) : ℝ))
        = ∑ _j ∈ S.filter (fun j => ¬ (j + 1) * L ≤ c), (1 : ℝ) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hgt : c < (j + 1) * L := Nat.lt_of_not_ge (Finset.mem_filter.mp hj).2
          rw [Nat.sub_eq_zero_of_le hgt.le]; unfold dpow; simp
      _ = ((S.filter (fun j => ¬ (j + 1) * L ≤ c)).card : ℝ) := by simp
      _ ≤ 1 := by exact_mod_cast hcard
  linarith

end UnionLenTriple

/-! ## 2. Exact product telescoping and regular-chain `nablaQ` (`z4Q` vs `k3Q`) -/

section ChainNablaQ

lemma prod_range_sub_eq_sum {f g : ℕ → ℂ} : ∀ r : ℕ,
    (∏ k ∈ range r, f k) - (∏ k ∈ range r, g k) =
      ∑ k ∈ range r, (∏ i ∈ range k, f i) * (f k - g k) * (∏ i ∈ Ico (k + 1) r, g i)
  | 0 => by simp
  | r + 1 => by
      rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.sum_range_succ]
      have htail : ∀ k ∈ range r,
          (∏ i ∈ Ico (k + 1) (r + 1), g i) = (∏ i ∈ Ico (k + 1) r, g i) * g r := fun k hk => by
        have hkr := Finset.mem_range.mp hk
        have hins : insert r (Ico (k + 1) r) = Ico (k + 1) (r + 1) := by
          ext x; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
        rw [← hins, Finset.prod_insert (by simp), mul_comm]
      have hsum : ∑ k ∈ range r, (∏ i ∈ range k, f i) * (f k - g k) * (∏ i ∈ Ico (k + 1) (r + 1), g i) =
          (∑ k ∈ range r, (∏ i ∈ range k, f i) * (f k - g k) * (∏ i ∈ Ico (k + 1) r, g i)) * g r := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [htail k hk]; ring
      rw [hsum, ← prod_range_sub_eq_sum r, Finset.Ico_self, Finset.prod_empty, mul_one]
      ring

lemma prod_Ico_sub_eq_sum {f g : ℕ → ℂ} (a : ℕ) : ∀ b : ℕ, a ≤ b →
    (∏ k ∈ Ico a b, f k) - (∏ k ∈ Ico a b, g k) =
      ∑ k ∈ Ico a b, (∏ i ∈ Ico a k, f i) * (f k - g k) * (∏ i ∈ Ico (k + 1) b, g i)
  | b, hab => by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hab
      induction m with
      | zero => simp
      | succ m ih =>
        have h1 : ∀ c, a ≤ c → insert c (Ico a c) = Ico a (c + 1) := fun c hc => by
          ext x; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
        have hnot : ∀ c, c ∉ Ico a c := fun c => by simp
        rw [show a + (m + 1) = (a + m) + 1 by ring]
        rw [← h1 (a + m) (by omega), Finset.prod_insert (hnot _), Finset.prod_insert (hnot _),
          Finset.sum_insert (hnot _)]
        have htail : ∀ k ∈ Ico a (a + m),
            (∏ i ∈ Ico (k + 1) (a + m + 1), g i) = (∏ i ∈ Ico (k + 1) (a + m), g i) * g (a + m) := by
          intro k hk
          have hkm := (Finset.mem_Ico.mp hk).2
          have hins : insert (a + m) (Ico (k + 1) (a + m)) = Ico (k + 1) (a + m + 1) := by
            ext x; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
          rw [← hins, Finset.prod_insert (by simp), mul_comm]
        have hsum : ∑ k ∈ Ico a (a + m),
            (∏ i ∈ Ico a k, f i) * (f k - g k) * (∏ i ∈ Ico (k + 1) (a + m + 1), g i) =
            (∑ k ∈ Ico a (a + m),
              (∏ i ∈ Ico a k, f i) * (f k - g k) * (∏ i ∈ Ico (k + 1) (a + m), g i)) * g (a + m) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [htail k hk]; ring
        rw [hsum, ← ih (by omega), Finset.Ico_self, Finset.prod_empty, mul_one]
        ring

lemma prod_range_mixed_eq_sum (f₁ f₀ g₁ g₀ : ℕ → ℂ) (r : ℕ) :
    ((∏ k ∈ range r, f₁ k) - (∏ k ∈ range r, f₀ k)) -
      ((∏ k ∈ range r, g₁ k) - (∏ k ∈ range r, g₀ k)) =
      (∑ k ∈ range r, (∏ i ∈ range k, f₁ i) * ((f₁ k - f₀ k) - (g₁ k - g₀ k)) *
        (∏ i ∈ Ico (k + 1) r, f₀ i)) +
      (∑ k ∈ range r,
        (((∏ i ∈ range k, f₁ i) - (∏ i ∈ range k, g₁ i)) * (∏ i ∈ Ico (k + 1) r, f₀ i) +
          (∏ i ∈ range k, g₁ i) * ((∏ i ∈ Ico (k + 1) r, f₀ i) - (∏ i ∈ Ico (k + 1) r, g₀ i))) *
        (g₁ k - g₀ k)) := by
  rw [prod_range_sub_eq_sum (f := f₁) (g := f₀) r, prod_range_sub_eq_sum (f := g₁) (g := g₀) r,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => by ring

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
local notation "L₀" => (plan hd Q ε h)
local notation "s₀" => (D0.small hd ε)
local notation "Lblk" => (D0.len d (D0.small hd ε))
local notation "bblk" => (ConcreteCA1.L.bblkT d (D0.small hd ε))
local notation "Bbuf" => (D0.buffer d (D0.small hd ε))
local notation "Blast" => (D0.last d (D0.small hd ε))
local notation "dec" => (D8.decay L₀)

/-- Explicit `(d, ε)` constant for mixed second difference of a regular chain `z4Q - k3Q`. -/
def CmixQ : ℝ := 3 * CmixA hd ε + 12 * (1728 * s₀) * CflipA hd ε

include h in
lemma CmixQ_nonneg : 0 ≤ CmixQ hd ε := by
  unfold CmixQ
  have := CmixA_nonneg hd ε h; have := CflipA_nonneg hd ε h; have := D0.small_pos hd h; positivity

/-- **Regular-chain `nablaQ` bounds for `∏_{k<r} z4bA` and `∏_{k<r} bA`** on ALL of `dom L₀`:
1. First leaf-flip of BOTH `∏ z4bA` and `∏ bA` is bounded by `3 * CflipA * dpow ((1 - lam/2) * unionLen [vr, γ])`.
2. Under `∀ y ∈ S, ¬ y <+: γ`, the mixed second difference is bounded by
   `CmixQ * ∑_{y ∈ S} dpow ((1 - lam) * unionLen [vr, γ, y])`. -/
theorem nablaQ_z4Q_prod_le_of_rate {lam : ℝ} (hlam0 : 0 < lam) (hlam_le : lam ≤ dec)
    (h150 : 150 * s₀ ≤ lam * Real.log d)
    (T0 : PTree (d - 1)) (hbal : Balanced 4 T0)
    (W θ : Pos (d - 1) → ℝ) (st : Pos (d - 1) → Bool)
    (ov : Option (Pos (d - 1) × ℝ)) (σu : Bool) (σ : Pos (d - 1) → Bool)
    (hs : ∀ v, isRegOf Lblk bblk T0 (stoppedFn Lblk bblk T0 W θ) v = true →
      P8.energy dec (stopSet Lblk bblk T0 W θ) v ≤ 2)
    (hov : OvOK Lblk bblk T0 (stoppedFn Lblk bblk T0 W θ) ov)
    {w : ℂ} (hw : w ∈ dom L₀)
    {γ : Pos (d - 1)} (hγ : γ ∈ leaves (shortAt bblk T0 (stoppedFn Lblk bblk T0 W θ)))
    (z : Pos (d - 1)) (r : ℕ) (hrL : r * Lblk ≤ z.length)
    (hreg : ∀ k < r, isRegOf Lblk bblk T0 (stoppedFn Lblk bblk T0 W θ) (z.take (k * Lblk)) = true)
    (hact : ∀ k < r, P8.Active ov (z.take (k * Lblk))) :
    let f := stoppedFn Lblk bblk T0 W θ
    let S := stopSet Lblk bblk T0 W θ
    let st₁ := Function.update st γ true
    let st₀ := Function.update st γ false
    let vr := z.take (r * Lblk)
    let f₁ : ℕ → ℂ := fun k => z4bA Lblk bblk T0 f st₁ ov σu σ w (z.take (k * Lblk))
        ((z.take ((k + 1) * Lblk)).drop (k * Lblk))
    let f₀ : ℕ → ℂ := fun k => z4bA Lblk bblk T0 f st₀ ov σu σ w (z.take (k * Lblk))
        ((z.take ((k + 1) * Lblk)).drop (k * Lblk))
    let g₁ : ℕ → ℂ := fun k => (bA Lblk (promAt T0 st₁) ov σu σ (z.take (k * Lblk))
        ((z.take ((k + 1) * Lblk)).drop (k * Lblk)) : ℂ)
    let g₀ : ℕ → ℂ := fun k => (bA Lblk (promAt T0 st₀) ov σu σ (z.take (k * Lblk))
        ((z.take ((k + 1) * Lblk)).drop (k * Lblk)) : ℂ)
    ‖(∏ k ∈ range r, f₁ k) - (∏ k ∈ range r, f₀ k)‖ ≤
      3 * CflipA hd ε * dpow (d - 1) ((1 - lam / 2) * (unionLen [vr, γ] : ℝ)) ∧
    ‖(∏ k ∈ range r, g₁ k) - (∏ k ∈ range r, g₀ k)‖ ≤
      3 * CflipA hd ε * dpow (d - 1) ((1 - lam / 2) * (unionLen [vr, γ] : ℝ)) ∧
    ((∀ y ∈ S, ¬ y <+: γ) →
      ‖((∏ k ∈ range r, f₁ k) - (∏ k ∈ range r, f₀ k)) -
        ((∏ k ∈ range r, g₁ k) - (∏ k ∈ range r, g₀ k))‖ ≤
      CmixQ hd ε * ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [vr, γ, y] : ℝ))) := by
  classical
  dsimp only
  set f := stoppedFn Lblk bblk T0 W θ
  set S := stopSet Lblk bblk T0 W θ
  set st₁ := Function.update st γ true
  set st₀ := Function.update st γ false
  set vr := z.take (r * Lblk)
  set f₁ : ℕ → ℂ := fun k => z4bA Lblk bblk T0 f st₁ ov σu σ w (z.take (k * Lblk))
      ((z.take ((k + 1) * Lblk)).drop (k * Lblk))
  set f₀ : ℕ → ℂ := fun k => z4bA Lblk bblk T0 f st₀ ov σu σ w (z.take (k * Lblk))
      ((z.take ((k + 1) * Lblk)).drop (k * Lblk))
  set g₁ : ℕ → ℂ := fun k => (bA Lblk (promAt T0 st₁) ov σu σ (z.take (k * Lblk))
      ((z.take ((k + 1) * Lblk)).drop (k * Lblk)) : ℂ)
  set g₀ : ℕ → ℂ := fun k => (bA Lblk (promAt T0 st₀) ov σu σ (z.take (k * Lblk))
      ((z.take ((k + 1) * Lblk)).drop (k * Lblk)) : ℂ)
  have hd' : 2 ≤ d - 1 + 1 := by omega
  have hL1 : 1 ≤ Lblk := le_trans (by decide : 1 ≤ 8) (le_max_left 8 _)
  have hlam_half : lam / 2 ≤ dec := by linarith
  have hlam1 : lam ≤ 1 := hlam_le.trans (by
    have hb := beta_le_tiny_log hd ε h
    have hlog := ConcreteCA1.L.log_pos_of_two_le hd
    unfold D8.decay; change D0.beta hd ε / (4 * Real.log d) ≤ 1
    rw [div_le_one (by positivity)]; linarith)
  have hvr_len : vr.length = r * Lblk := by rw [List.length_take, min_eq_left hrL]
  have hs_len : ∀ k < r, ((z.take ((k + 1) * Lblk)).drop (k * Lblk)).length = Lblk := fun k hk => by
    rw [List.length_drop, List.length_take, min_eq_left (by nlinarith),
      show (k + 1) * Lblk = k * Lblk + Lblk by ring, Nat.add_sub_cancel_left]
  have hvk_len : ∀ k ≤ r, (z.take (k * Lblk)).length = k * Lblk := fun k hk => by
    rw [List.length_take, min_eq_left (by nlinarith)]
  have hvk_take : ∀ k ≤ r, vr.take (k * Lblk) = z.take (k * Lblk) := fun k hk => by
    dsimp only [vr]; rw [List.take_take, min_eq_left (Nat.mul_le_mul_right Lblk hk)]
  have hvk_app : ∀ k < r, z.take (k * Lblk) ++ (z.take ((k + 1) * Lblk)).drop (k * Lblk) =
      z.take ((k + 1) * Lblk) := fun k hk => by
    have h1 : z.take (k * Lblk) = (z.take ((k + 1) * Lblk)).take (k * Lblk) := by
      rw [List.take_take, min_eq_left (Nat.mul_le_mul_right Lblk (Nat.le_succ k))]
    rw [h1, List.take_append_drop]
  -- Factor norm bounds for all `k < r`:
  have hnorm : ∀ k < r,
      ‖f₁ k‖ ≤ dpow (d - 1) ((1 - lam / 2) * (Lblk : ℝ)) ∧
      ‖f₀ k‖ ≤ dpow (d - 1) ((1 - lam / 2) * (Lblk : ℝ)) ∧
      ‖g₁ k‖ ≤ dpow (d - 1) ((1 - lam / 2) * (Lblk : ℝ)) ∧
      ‖g₀ k‖ ≤ dpow (d - 1) ((1 - lam / 2) * (Lblk : ℝ)) := fun k hk => by
    have h1 := z4bA_norm_and_diff_le_of_rate hd Q ε h hlam0 hlam_le h150
      T0 W θ st₁ ov σu σ hs hov hw (z.take (k * Lblk)) _ (hreg k hk) (hact k hk) (hs_len k hk)
    have h0 := z4bA_norm_and_diff_le_of_rate hd Q ε h hlam0 hlam_le h150
      T0 W θ st₀ ov σu σ hs hov hw (z.take (k * Lblk)) _ (hreg k hk) (hact k hk) (hs_len k hk)
    exact ⟨h1.1, h0.1, h1.2.1, h0.2.1⟩
  have hprod_le : ∀ (A : Finset ℕ) (a : ℕ → ℂ), (∀ i ∈ A, i < r ∧ ‖a i‖ ≤ dpow (d - 1) ((1 - lam / 2) * (Lblk : ℝ))) →
      ‖∏ i ∈ A, a i‖ ≤ dpow (d - 1) ((1 - lam / 2) * ((A.card * Lblk : ℕ) : ℝ)) := fun A a ha => by
    calc ‖∏ i ∈ A, a i‖
        ≤ ∏ i ∈ A, ‖a i‖ := Finset.norm_prod_le _ _
      _ ≤ ∏ _i ∈ A, dpow (d - 1) ((1 - lam / 2) * (Lblk : ℝ)) :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i hi => (ha i hi).2
      _ = dpow (d - 1) ((1 - lam / 2) * (Lblk : ℝ)) ^ A.card := by simp
      _ = dpow (d - 1) ((1 - lam / 2) * ((A.card * Lblk : ℕ) : ℝ)) := by
          rw [← dpow_nat_mul_eq]; congr 1; push_cast; ring
  have hflip_k : ∀ k < r,
      (¬ (z.take (k * Lblk) <+: γ) → f₁ k = f₀ k ∧ g₁ k = g₀ k) ∧
      (z.take (k * Lblk) <+: γ →
        ‖f₁ k - f₀ k‖ ≤ CflipA hd ε * dpow (d - 1) ((1 - lam / 2) * ((Lblk + (γ.length - k * Lblk) : ℕ) : ℝ)) ∧
        ‖g₁ k - g₀ k‖ ≤ CflipA hd ε * dpow (d - 1) ((1 - lam / 2) * ((Lblk + (γ.length - k * Lblk) : ℕ) : ℝ)) ∧
        ((∀ y ∈ S, ¬ y <+: γ) →
          ‖(f₁ k - f₀ k) - (g₁ k - g₀ k)‖ ≤ CmixA hd ε *
            ∑ y ∈ S.filter (z.take (k * Lblk) <+: ·),
              dpow (d - 1) ((1 - lam) * ((Lblk + unionLenFrom (z.take (k * Lblk)) [γ, y] : ℕ) : ℝ)))) := by
    intro k hk
    have hnb := nablaQ_z4bA_le_of_rate hd Q ε h hlam0 hlam_le h150
      T0 hbal W θ st ov σu σ hs hov hw hγ (z.take (k * Lblk)) _ (hreg k hk) (hact k hk) (hs_len k hk)
    dsimp only at hnb
    rw [hvk_len k hk.le] at hnb
    exact ⟨fun hnp => ⟨(hnb.1 hnp).1, congrArg Complex.ofReal (hnb.1 hnp).2⟩, hnb.2⟩
  -- Helper for first leaf-flip of BOTH `f` and `g`:
  have hfirst_flip : ∀ (a₁ a₀ : ℕ → ℂ),
      (∀ k < r, ‖a₁ k‖ ≤ dpow (d - 1) ((1 - lam / 2) * (Lblk : ℝ)) ∧
        ‖a₀ k‖ ≤ dpow (d - 1) ((1 - lam / 2) * (Lblk : ℝ)) ∧
        (¬ (z.take (k * Lblk) <+: γ) → a₁ k = a₀ k) ∧
        (z.take (k * Lblk) <+: γ →
          ‖a₁ k - a₀ k‖ ≤ CflipA hd ε * dpow (d - 1) ((1 - lam / 2) * ((Lblk + (γ.length - k * Lblk) : ℕ) : ℝ)))) →
      ‖(∏ k ∈ range r, a₁ k) - (∏ k ∈ range r, a₀ k)‖ ≤
        3 * CflipA hd ε * dpow (d - 1) ((1 - lam / 2) * (unionLen [vr, γ] : ℝ)) := by
    intro a₁ a₀ ha
    rw [prod_range_sub_eq_sum r]
    set cγ := (routeE vr ∩ routeE γ).card
    have hcγ_le : cγ ≤ vr.length := inter_card_le_left _ _
    have hcγ_leγ : cγ ≤ γ.length := inter_card_le_right _ _
    have hfilt_eq : ∑ k ∈ range r, (∏ i ∈ range k, a₁ i) * (a₁ k - a₀ k) * (∏ i ∈ Ico (k + 1) r, a₀ i) =
        ∑ k ∈ (range r).filter (fun k => k * Lblk ≤ cγ),
          (∏ i ∈ range k, a₁ i) * (a₁ k - a₀ k) * (∏ i ∈ Ico (k + 1) r, a₀ i) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkr := Finset.mem_range.mp hk
      by_cases hkc : k * Lblk ≤ cγ
      · rw [if_pos hkc]
      · rw [if_neg hkc]
        have hnp : ¬ (z.take (k * Lblk) <+: γ) := by
          rw [← hvk_take k hkr.le, take_prefix_iff_le_inter vr γ (by rw [hvr_len]; exact Nat.mul_le_mul_right Lblk hkr.le)]
          exact hkc
        rw [(ha k hkr).2.2.1 hnp, sub_self, mul_zero, zero_mul]
    rw [hfilt_eq]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ k ∈ (range r).filter (fun k => k * Lblk ≤ cγ),
        ‖(∏ i ∈ range k, a₁ i) * (a₁ k - a₀ k) * (∏ i ∈ Ico (k + 1) r, a₀ i)‖ ≤
          CflipA hd ε * dpow (d - 1) ((1 - lam / 2) * (unionLen [vr, γ] : ℝ)) *
            dpow (d - 1) ((1 - lam / 2) * ((cγ - k * Lblk : ℕ) : ℝ)) := by
      intro k hk
      obtain ⟨hkr', hkc⟩ := Finset.mem_filter.mp hk
      have hkr := Finset.mem_range.mp hkr'
      have hpre : z.take (k * Lblk) <+: γ := by
        rw [← hvk_take k hkr.le, take_prefix_iff_le_inter vr γ (by rw [hvr_len]; exact Nat.mul_le_mul_right Lblk hkr.le)]
        exact hkc
      have hL_le := hprod_le (range k) a₁ fun i hi => ⟨(Finset.mem_range.mp hi).trans hkr, (ha i ((Finset.mem_range.mp hi).trans hkr)).1⟩
      have hR_le := hprod_le (Ico (k + 1) r) a₀ fun i hi => ⟨(Finset.mem_Ico.mp hi).2, (ha i (Finset.mem_Ico.mp hi).2).2.1⟩
      have hM_le := (ha k hkr).2.2.2 hpre
      rw [Finset.card_range] at hL_le
      rw [Nat.card_Ico] at hR_le
      rw [norm_mul, norm_mul]
      have hsum_exp : k * Lblk + (Lblk + (γ.length - k * Lblk)) + (r - (k + 1)) * Lblk =
          unionLen [vr, γ] + (cγ - k * Lblk) := by
        have hu := unionLen_pair_eq vr γ
        rw [hvr_len] at hu
        have hkr_mul : k * Lblk + Lblk + (r - (k + 1)) * Lblk = r * Lblk := by
          have : k + 1 + (r - (k + 1)) = r := by omega
          calc k * Lblk + Lblk + (r - (k + 1)) * Lblk = (k + 1 + (r - (k + 1))) * Lblk := by ring
            _ = r * Lblk := by rw [this]
        omega
      calc ‖∏ i ∈ range k, a₁ i‖ * ‖a₁ k - a₀ k‖ * ‖∏ i ∈ Ico (k + 1) r, a₀ i‖
          ≤ dpow (d - 1) ((1 - lam / 2) * ((k * Lblk : ℕ) : ℝ)) *
              (CflipA hd ε * dpow (d - 1) ((1 - lam / 2) * ((Lblk + (γ.length - k * Lblk) : ℕ) : ℝ))) *
              dpow (d - 1) ((1 - lam / 2) * (((r - (k + 1)) * Lblk : ℕ) : ℝ)) :=
            mul_le_mul (mul_le_mul hL_le hM_le (norm_nonneg _) (SC.Proj.dpow_nonneg _ _)) hR_le
              (norm_nonneg _) (mul_nonneg (SC.Proj.dpow_nonneg _ _) (mul_nonneg (CflipA_nonneg hd ε h) (SC.Proj.dpow_nonneg _ _)))
        _ = CflipA hd ε * dpow (d - 1) ((1 - lam / 2) * ((k * Lblk + (Lblk + (γ.length - k * Lblk)) + (r - (k + 1)) * Lblk : ℕ) : ℝ)) := by
            rw [← mul_assoc, mul_comm (dpow _ _) (CflipA hd ε), mul_assoc, mul_assoc,
              ← dpow_add_eq, ← dpow_add_eq]
            congr 2; push_cast; ring
        _ = CflipA hd ε * dpow (d - 1) ((1 - lam / 2) * (unionLen [vr, γ] : ℝ)) *
              dpow (d - 1) ((1 - lam / 2) * ((cγ - k * Lblk : ℕ) : ℝ)) := by
            rw [hsum_exp, mul_assoc, ← dpow_add_eq]; congr 2; push_cast; ring
    calc _ ≤ ∑ k ∈ (range r).filter (fun k => k * Lblk ≤ cγ),
            (CflipA hd ε * dpow (d - 1) ((1 - lam / 2) * (unionLen [vr, γ] : ℝ)) *
              dpow (d - 1) ((1 - lam / 2) * ((cγ - k * Lblk : ℕ) : ℝ))) := Finset.sum_le_sum hterm
      _ = CflipA hd ε * dpow (d - 1) ((1 - lam / 2) * (unionLen [vr, γ] : ℝ)) *
            ∑ k ∈ (range r).filter (fun k => k * Lblk ≤ cγ),
              dpow (d - 1) ((1 - lam / 2) * ((cγ - k * Lblk : ℕ) : ℝ)) := by rw [← Finset.mul_sum]
      _ ≤ CflipA hd ε * dpow (d - 1) ((1 - lam / 2) * (unionLen [vr, γ] : ℝ)) * 3 :=
          mul_le_mul_of_nonneg_left (sum_geom_dpow_prefix_le hd Q ε h hlam_half hL1 r cγ)
            (mul_nonneg (CflipA_nonneg hd ε h) (SC.Proj.dpow_nonneg _ _))
      _ = 3 * CflipA hd ε * dpow (d - 1) ((1 - lam / 2) * (unionLen [vr, γ] : ℝ)) := by ring
  refine ⟨hfirst_flip f₁ f₀ fun k hk => ⟨(hnorm k hk).1, (hnorm k hk).2.1, (hflip_k k hk).1 |> fun h' hnp => (h' hnp).1, fun hp => ((hflip_k k hk).2 hp).1⟩,
    hfirst_flip g₁ g₀ fun k hk => ⟨(hnorm k hk).2.2.1, (hnorm k hk).2.2.2, (hflip_k k hk).1 |> fun h' hnp => (h' hnp).2, fun hp => ((hflip_k k hk).2 hp).2.1⟩, ?_⟩
  -- Mixed second difference: exact diagonal + off-diagonal telescoping
  intro hno_γ
  rw [prod_range_mixed_eq_sum f₁ f₀ g₁ g₀ r]
  refine (norm_add_le _ _).trans ?_
  set cγ := (routeE vr ∩ routeE γ).card
  -- Part A: Diagonal sum
  have hDiag : ‖∑ k ∈ range r, (∏ i ∈ range k, f₁ i) * ((f₁ k - f₀ k) - (g₁ k - g₀ k)) *
        (∏ i ∈ Ico (k + 1) r, f₀ i)‖ ≤
      3 * CmixA hd ε * ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [vr, γ, y] : ℝ)) := by
    have hfilt : ∑ k ∈ range r, (∏ i ∈ range k, f₁ i) * ((f₁ k - f₀ k) - (g₁ k - g₀ k)) *
          (∏ i ∈ Ico (k + 1) r, f₀ i) =
        ∑ k ∈ (range r).filter (fun k => z.take (k * Lblk) <+: γ),
          (∏ i ∈ range k, f₁ i) * ((f₁ k - f₀ k) - (g₁ k - g₀ k)) * (∏ i ∈ Ico (k + 1) r, f₀ i) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k hk => ?_
      by_cases hpre : z.take (k * Lblk) <+: γ
      · rw [if_pos hpre]
      · rw [if_neg hpre]
        have h1 := (hflip_k k (Finset.mem_range.mp hk)).1 hpre
        rw [h1.1, h1.2, sub_self, sub_self, sub_self, mul_zero, zero_mul]
    rw [hfilt]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ k ∈ (range r).filter (fun k => z.take (k * Lblk) <+: γ),
        ‖(∏ i ∈ range k, f₁ i) * ((f₁ k - f₀ k) - (g₁ k - g₀ k)) * (∏ i ∈ Ico (k + 1) r, f₀ i)‖ ≤
          CmixA hd ε * ∑ y ∈ S.filter (z.take (k * Lblk) <+: ·),
            dpow (d - 1) ((1 - lam) * (unionLen [vr, γ, y] : ℝ)) *
              dpow (d - 1) ((1 - lam) * (((routeE vr ∩ (routeE γ ∪ routeE y)).card - k * Lblk : ℕ) : ℝ)) := by
      intro k hk
      obtain ⟨hkr', hpre⟩ := Finset.mem_filter.mp hk
      have hkr := Finset.mem_range.mp hkr'
      have hL_le := (hprod_le (range k) f₁ fun i hi => ⟨(Finset.mem_range.mp hi).trans hkr, (hnorm i ((Finset.mem_range.mp hi).trans hkr)).1⟩).trans
        (dpow_mono_le (x := (1 - lam) * (((range k).card * Lblk : ℕ) : ℝ)) hd'
          (by nlinarith only [hlam0, Nat.cast_nonneg (α := ℝ) ((range k).card * Lblk)]))
      have hR_le := (hprod_le (Ico (k + 1) r) f₀ fun i hi => ⟨(Finset.mem_Ico.mp hi).2, (hnorm i (Finset.mem_Ico.mp hi).2).2.1⟩).trans
        (dpow_mono_le (x := (1 - lam) * (((Ico (k + 1) r).card * Lblk : ℕ) : ℝ)) hd'
          (by nlinarith only [hlam0, Nat.cast_nonneg (α := ℝ) ((Ico (k + 1) r).card * Lblk)]))
      have hM_le := ((hflip_k k hkr).2 hpre).2.2 hno_γ
      rw [Finset.card_range] at hL_le
      rw [Nat.card_Ico] at hR_le
      rw [norm_mul, norm_mul]
      calc ‖∏ i ∈ range k, f₁ i‖ * ‖(f₁ k - f₀ k) - (g₁ k - g₀ k)‖ * ‖∏ i ∈ Ico (k + 1) r, f₀ i‖
          ≤ dpow (d - 1) ((1 - lam) * ((k * Lblk : ℕ) : ℝ)) *
              (CmixA hd ε * ∑ y ∈ S.filter (z.take (k * Lblk) <+: ·),
                dpow (d - 1) ((1 - lam) * ((Lblk + unionLenFrom (z.take (k * Lblk)) [γ, y] : ℕ) : ℝ))) *
              dpow (d - 1) ((1 - lam) * (((r - (k + 1)) * Lblk : ℕ) : ℝ)) :=
            mul_le_mul (mul_le_mul hL_le hM_le (norm_nonneg _) (SC.Proj.dpow_nonneg _ _)) hR_le
              (norm_nonneg _) (mul_nonneg (SC.Proj.dpow_nonneg _ _) (mul_nonneg (CmixA_nonneg hd ε h)
                (sum_nonneg fun _ _ => SC.Proj.dpow_nonneg _ _)))
        _ = CmixA hd ε * ∑ y ∈ S.filter (z.take (k * Lblk) <+: ·),
              dpow (d - 1) ((1 - lam) * ((k * Lblk + (Lblk + unionLenFrom (z.take (k * Lblk)) [γ, y]) + (r - (k + 1)) * Lblk : ℕ) : ℝ)) := by
            rw [← mul_assoc, mul_comm (dpow _ _) (CmixA hd ε), mul_assoc, mul_assoc,
              Finset.sum_mul, Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl fun y _ => ?_
            rw [← mul_assoc, ← dpow_add_eq, ← dpow_add_eq]; congr 1; push_cast; ring
        _ = CmixA hd ε * ∑ y ∈ S.filter (z.take (k * Lblk) <+: ·),
              dpow (d - 1) ((1 - lam) * (unionLen [vr, γ, y] : ℝ)) *
                dpow (d - 1) ((1 - lam) * (((routeE vr ∩ (routeE γ ∪ routeE y)).card - k * Lblk : ℕ) : ℝ)) := by
            congr 1; refine Finset.sum_congr rfl fun y hy => ?_
            have hvy := (Finset.mem_filter.mp hy).2
            have hvz : z.take (k * Lblk) <+: vr := by
              rw [← hvk_take k hkr.le]; exact List.take_prefix _ _
            have htr := (unionLen_triple_add_inter_eq hvz hpre hvy).2
            rw [hvr_len, hvk_len k hkr.le] at htr
            have hkr_mul : k * Lblk + Lblk + (r - (k + 1)) * Lblk = r * Lblk := by
              have : k + 1 + (r - (k + 1)) = r := by omega
              calc k * Lblk + Lblk + (r - (k + 1)) * Lblk = (k + 1 + (r - (k + 1))) * Lblk := by ring
                _ = r * Lblk := by rw [this]
            have hexp_eq : k * Lblk + (Lblk + unionLenFrom (z.take (k * Lblk)) [γ, y]) + (r - (k + 1)) * Lblk =
                unionLen [vr, γ, y] + ((routeE vr ∩ (routeE γ ∪ routeE y)).card - k * Lblk) := by omega
            rw [hexp_eq, ← dpow_add_eq]; congr 1; push_cast; ring
    calc _ ≤ ∑ k ∈ (range r).filter (fun k => z.take (k * Lblk) <+: γ),
            (CmixA hd ε * ∑ y ∈ S.filter (z.take (k * Lblk) <+: ·),
              dpow (d - 1) ((1 - lam) * (unionLen [vr, γ, y] : ℝ)) *
                dpow (d - 1) ((1 - lam) * (((routeE vr ∩ (routeE γ ∪ routeE y)).card - k * Lblk : ℕ) : ℝ))) :=
            Finset.sum_le_sum hterm
      _ = CmixA hd ε * ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [vr, γ, y] : ℝ)) *
            ∑ k ∈ (range r).filter (fun k => z.take (k * Lblk) <+: γ ∧ z.take (k * Lblk) <+: y),
              dpow (d - 1) ((1 - lam) * (((routeE vr ∩ (routeE γ ∪ routeE y)).card - k * Lblk : ℕ) : ℝ)) := by
          rw [← Finset.mul_sum]; congr 1
          simp_rw [Finset.sum_filter]
          have hcoll : ∀ k ∈ range r,
              (if z.take (k * Lblk) <+: γ then
                ∑ y ∈ S, if z.take (k * Lblk) <+: y then
                  dpow (d - 1) ((1 - lam) * (unionLen [vr, γ, y] : ℝ)) *
                    dpow (d - 1) ((1 - lam) * (((routeE vr ∩ (routeE γ ∪ routeE y)).card - k * Lblk : ℕ) : ℝ))
                else 0
              else 0) =
              ∑ y ∈ S, if z.take (k * Lblk) <+: γ ∧ z.take (k * Lblk) <+: y then
                dpow (d - 1) ((1 - lam) * (unionLen [vr, γ, y] : ℝ)) *
                  dpow (d - 1) ((1 - lam) * (((routeE vr ∩ (routeE γ ∪ routeE y)).card - k * Lblk : ℕ) : ℝ))
              else 0 := fun k _ => by
            by_cases h1 : z.take (k * Lblk) <+: γ <;> simp [h1]
          rw [Finset.sum_congr rfl hcoll, Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          split_ifs <;> simp
      _ ≤ CmixA hd ε * ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [vr, γ, y] : ℝ)) * 3 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ =>
            mul_le_mul_of_nonneg_left ?_ (SC.Proj.dpow_nonneg _ _)) (CmixA_nonneg hd ε h)
          have hsub : (range r).filter (fun k => z.take (k * Lblk) <+: γ ∧ z.take (k * Lblk) <+: y) ⊆
              (range r).filter (fun k => k * Lblk ≤ (routeE vr ∩ (routeE γ ∪ routeE y)).card) := by
            intro k hk
            obtain ⟨hkr', h1, h2⟩ := Finset.mem_filter.mp hk
            have hkr := Finset.mem_range.mp hkr'
            have hvz : z.take (k * Lblk) <+: vr := by rw [← hvk_take k hkr.le]; exact List.take_prefix _ _
            have hle := (unionLen_triple_add_inter_eq hvz h1 h2).1
            rw [hvk_len k hkr.le] at hle
            exact Finset.mem_filter.mpr ⟨hkr', hle⟩
          exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => SC.Proj.dpow_nonneg _ _).trans
            (sum_geom_dpow_prefix_le hd Q ε h hlam_le hL1 r _)
      _ = 3 * CmixA hd ε * ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [vr, γ, y] : ℝ)) := by
          rw [← Finset.sum_mul]; ring
  -- Part B: Off-diagonal sum
  have hOff : ‖∑ k ∈ range r,
        (((∏ i ∈ range k, f₁ i) - (∏ i ∈ range k, g₁ i)) * (∏ i ∈ Ico (k + 1) r, f₀ i) +
          (∏ i ∈ range k, g₁ i) * ((∏ i ∈ Ico (k + 1) r, f₀ i) - (∏ i ∈ Ico (k + 1) r, g₀ i))) *
        (g₁ k - g₀ k)‖ ≤
      12 * (1728 * s₀) * CflipA hd ε * ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [vr, γ, y] : ℝ)) := by
    have hdiff_j : ∀ j < r,
        ‖f₁ j - g₁ j‖ ≤ 1728 * s₀ * ∑ y ∈ S.filter (z.take (j * Lblk) <+: ·),
          dpow (d - 1) ((1 - lam) * (unionLenFrom (z.take (j * Lblk)) [z.take ((j + 1) * Lblk), y] : ℝ)) ∧
        ‖f₀ j - g₀ j‖ ≤ 1728 * s₀ * ∑ y ∈ S.filter (z.take (j * Lblk) <+: ·),
          dpow (d - 1) ((1 - lam) * (unionLenFrom (z.take (j * Lblk)) [z.take ((j + 1) * Lblk), y] : ℝ)) := fun j hj => by
      have h1 := (z4bA_norm_and_diff_le_of_rate hd Q ε h hlam0 hlam_le h150
        T0 W θ st₁ ov σu σ hs hov hw (z.take (j * Lblk)) _ (hreg j hj) (hact j hj) (hs_len j hj)).2.2
      have h0 := (z4bA_norm_and_diff_le_of_rate hd Q ε h hlam0 hlam_le h150
        T0 W θ st₀ ov σu σ hs hov hw (z.take (j * Lblk)) _ (hreg j hj) (hact j hj) (hs_len j hj)).2.2
      rw [hvk_app j hj] at h1 h0; exact ⟨h1, h0⟩
    -- Bound the off-diagonal bracket at each `k < r` by a sum over `j ∈ (range r).erase k`:
    have hbrack : ∀ k < r,
        ‖((∏ i ∈ range k, f₁ i) - (∏ i ∈ range k, g₁ i)) * (∏ i ∈ Ico (k + 1) r, f₀ i) +
          (∏ i ∈ range k, g₁ i) * ((∏ i ∈ Ico (k + 1) r, f₀ i) - (∏ i ∈ Ico (k + 1) r, g₀ i))‖ ≤
        1728 * s₀ * ∑ j ∈ (range r).erase k,
          dpow (d - 1) ((1 - lam) * (((r - 2) * Lblk : ℕ) : ℝ)) *
          ∑ y ∈ S.filter (z.take (j * Lblk) <+: ·),
            dpow (d - 1) ((1 - lam) * (unionLenFrom (z.take (j * Lblk)) [z.take ((j + 1) * Lblk), y] : ℝ)) := by
      intro k hk
      rw [prod_range_sub_eq_sum (f := f₁) (g := g₁) k,
        prod_Ico_sub_eq_sum (f := f₀) (g := g₀) (k + 1) r hk]
      have hL : ‖(∑ j ∈ range k, (∏ i ∈ range j, f₁ i) * (f₁ j - g₁ j) * (∏ i ∈ Ico (j + 1) k, g₁ i)) *
            (∏ i ∈ Ico (k + 1) r, f₀ i)‖ ≤
          1728 * s₀ * ∑ j ∈ range k,
            dpow (d - 1) ((1 - lam) * (((r - 2) * Lblk : ℕ) : ℝ)) *
            ∑ y ∈ S.filter (z.take (j * Lblk) <+: ·),
              dpow (d - 1) ((1 - lam) * (unionLenFrom (z.take (j * Lblk)) [z.take ((j + 1) * Lblk), y] : ℝ)) := by
        rw [norm_mul, Finset.mul_sum]
        have hR0 := (hprod_le (Ico (k + 1) r) f₀ fun i hi => ⟨(Finset.mem_Ico.mp hi).2, (hnorm i (Finset.mem_Ico.mp hi).2).2.1⟩).trans
          (dpow_mono_le (x := (1 - lam) * (((Ico (k + 1) r).card * Lblk : ℕ) : ℝ)) hd'
            (by nlinarith only [hlam0, Nat.cast_nonneg (α := ℝ) ((Ico (k + 1) r).card * Lblk)]))
        rw [Nat.card_Ico] at hR0
        refine (mul_le_mul (norm_sum_le _ _) hR0 (norm_nonneg _) (sum_nonneg fun _ _ => norm_nonneg _)).trans ?_
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun j hj => ?_
        have hjk := Finset.mem_range.mp hj
        have hjr := hjk.trans hk
        have hA := (hprod_le (range j) f₁ fun i hi => ⟨(Finset.mem_range.mp hi).trans hjr, (hnorm i ((Finset.mem_range.mp hi).trans hjr)).1⟩).trans
          (dpow_mono_le (x := (1 - lam) * (((range j).card * Lblk : ℕ) : ℝ)) hd'
            (by nlinarith only [hlam0, Nat.cast_nonneg (α := ℝ) ((range j).card * Lblk)]))
        have hB := (hprod_le (Ico (j + 1) k) g₁ fun i hi => ⟨(Finset.mem_Ico.mp hi).2.trans hk, (hnorm i ((Finset.mem_Ico.mp hi).2.trans hk)).2.2.1⟩).trans
          (dpow_mono_le (x := (1 - lam) * (((Ico (j + 1) k).card * Lblk : ℕ) : ℝ)) hd'
            (by nlinarith only [hlam0, Nat.cast_nonneg (α := ℝ) ((Ico (j + 1) k).card * Lblk)]))
        rw [Finset.card_range] at hA; rw [Nat.card_Ico] at hB
        rw [norm_mul, norm_mul]
        have hcnt : j * Lblk + (k - (j + 1)) * Lblk + (r - (k + 1)) * Lblk = (r - 2) * Lblk := by
          have : j + (k - (j + 1)) + (r - (k + 1)) = r - 2 := by omega
          calc j * Lblk + (k - (j + 1)) * Lblk + (r - (k + 1)) * Lblk = (j + (k - (j + 1)) + (r - (k + 1))) * Lblk := by ring
            _ = (r - 2) * Lblk := by rw [this]
        have hd1 := (hdiff_j j hjr).1
        calc ‖∏ i ∈ range j, f₁ i‖ * ‖f₁ j - g₁ j‖ * ‖∏ i ∈ Ico (j + 1) k, g₁ i‖ *
              dpow (d - 1) ((1 - lam) * (((r - (k + 1)) * Lblk : ℕ) : ℝ))
            ≤ dpow (d - 1) ((1 - lam) * ((j * Lblk : ℕ) : ℝ)) *
                (1728 * s₀ * ∑ y ∈ S.filter (z.take (j * Lblk) <+: ·),
                  dpow (d - 1) ((1 - lam) * (unionLenFrom (z.take (j * Lblk)) [z.take ((j + 1) * Lblk), y] : ℝ))) *
                dpow (d - 1) ((1 - lam) * (((k - (j + 1)) * Lblk : ℕ) : ℝ)) *
                dpow (d - 1) ((1 - lam) * (((r - (k + 1)) * Lblk : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul hA hd1 (norm_nonneg _) (SC.Proj.dpow_nonneg _ _)) hB
                (norm_nonneg _) (mul_nonneg (SC.Proj.dpow_nonneg _ _) (mul_nonneg (by have := D0.small_pos hd h; positivity) (sum_nonneg fun _ _ => SC.Proj.dpow_nonneg _ _))))
                (SC.Proj.dpow_nonneg _ _)
          _ = 1728 * s₀ * (dpow (d - 1) ((1 - lam) * (((r - 2) * Lblk : ℕ) : ℝ)) *
                ∑ y ∈ S.filter (z.take (j * Lblk) <+: ·),
                  dpow (d - 1) ((1 - lam) * (unionLenFrom (z.take (j * Lblk)) [z.take ((j + 1) * Lblk), y] : ℝ))) := by
              have hprod_dp : dpow (d - 1) ((1 - lam) * ((j * Lblk : ℕ) : ℝ)) *
                  dpow (d - 1) ((1 - lam) * (((k - (j + 1)) * Lblk : ℕ) : ℝ)) *
                  dpow (d - 1) ((1 - lam) * (((r - (k + 1)) * Lblk : ℕ) : ℝ)) =
                  dpow (d - 1) ((1 - lam) * (((r - 2) * Lblk : ℕ) : ℝ)) := by
                rw [← dpow_add_eq, ← dpow_add_eq, ← hcnt]; congr 1; push_cast; ring
              rw [← hprod_dp]; ring
      have hR : ‖(∏ i ∈ range k, g₁ i) *
            (∑ j ∈ Ico (k + 1) r, (∏ i ∈ Ico (k + 1) j, f₀ i) * (f₀ j - g₀ j) * (∏ i ∈ Ico (j + 1) r, g₀ i))‖ ≤
          1728 * s₀ * ∑ j ∈ Ico (k + 1) r,
            dpow (d - 1) ((1 - lam) * (((r - 2) * Lblk : ℕ) : ℝ)) *
            ∑ y ∈ S.filter (z.take (j * Lblk) <+: ·),
              dpow (d - 1) ((1 - lam) * (unionLenFrom (z.take (j * Lblk)) [z.take ((j + 1) * Lblk), y] : ℝ)) := by
        rw [norm_mul, Finset.mul_sum]
        have hL0 := (hprod_le (range k) g₁ fun i hi => ⟨(Finset.mem_range.mp hi).trans hk, (hnorm i ((Finset.mem_range.mp hi).trans hk)).2.2.1⟩).trans
          (dpow_mono_le (x := (1 - lam) * (((range k).card * Lblk : ℕ) : ℝ)) hd'
            (by nlinarith only [hlam0, Nat.cast_nonneg (α := ℝ) ((range k).card * Lblk)]))
        rw [Finset.card_range] at hL0
        refine (mul_le_mul hL0 (norm_sum_le _ _) (norm_nonneg _) (SC.Proj.dpow_nonneg _ _)).trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j hj => ?_
        obtain ⟨hkj, hjr⟩ := Finset.mem_Ico.mp hj
        have hA := (hprod_le (Ico (k + 1) j) f₀ fun i hi => ⟨(Finset.mem_Ico.mp hi).2.trans hjr, (hnorm i ((Finset.mem_Ico.mp hi).2.trans hjr)).2.1⟩).trans
          (dpow_mono_le (x := (1 - lam) * (((Ico (k + 1) j).card * Lblk : ℕ) : ℝ)) hd'
            (by nlinarith only [hlam0, Nat.cast_nonneg (α := ℝ) ((Ico (k + 1) j).card * Lblk)]))
        have hB := (hprod_le (Ico (j + 1) r) g₀ fun i hi => ⟨(Finset.mem_Ico.mp hi).2, (hnorm i (Finset.mem_Ico.mp hi).2).2.2.2⟩).trans
          (dpow_mono_le (x := (1 - lam) * (((Ico (j + 1) r).card * Lblk : ℕ) : ℝ)) hd'
            (by nlinarith only [hlam0, Nat.cast_nonneg (α := ℝ) ((Ico (j + 1) r).card * Lblk)]))
        rw [Nat.card_Ico] at hA hB
        rw [norm_mul, norm_mul]
        have hcnt : k * Lblk + (j - (k + 1)) * Lblk + (r - (j + 1)) * Lblk = (r - 2) * Lblk := by
          have : k + (j - (k + 1)) + (r - (j + 1)) = r - 2 := by omega
          calc k * Lblk + (j - (k + 1)) * Lblk + (r - (j + 1)) * Lblk = (k + (j - (k + 1)) + (r - (j + 1))) * Lblk := by ring
            _ = (r - 2) * Lblk := by rw [this]
        have hd0 := (hdiff_j j hjr).2
        calc dpow (d - 1) ((1 - lam) * ((k * Lblk : ℕ) : ℝ)) *
              (‖∏ i ∈ Ico (k + 1) j, f₀ i‖ * ‖f₀ j - g₀ j‖ * ‖∏ i ∈ Ico (j + 1) r, g₀ i‖)
            ≤ dpow (d - 1) ((1 - lam) * ((k * Lblk : ℕ) : ℝ)) *
                (dpow (d - 1) ((1 - lam) * (((j - (k + 1)) * Lblk : ℕ) : ℝ)) *
                  (1728 * s₀ * ∑ y ∈ S.filter (z.take (j * Lblk) <+: ·),
                    dpow (d - 1) ((1 - lam) * (unionLenFrom (z.take (j * Lblk)) [z.take ((j + 1) * Lblk), y] : ℝ))) *
                  dpow (d - 1) ((1 - lam) * (((r - (j + 1)) * Lblk : ℕ) : ℝ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul hA hd0 (norm_nonneg _) (SC.Proj.dpow_nonneg _ _)) hB
                (norm_nonneg _) (mul_nonneg (SC.Proj.dpow_nonneg _ _) (mul_nonneg (by have := D0.small_pos hd h; positivity) (sum_nonneg fun _ _ => SC.Proj.dpow_nonneg _ _))))
                (SC.Proj.dpow_nonneg _ _)
          _ = 1728 * s₀ * (dpow (d - 1) ((1 - lam) * (((r - 2) * Lblk : ℕ) : ℝ)) *
                ∑ y ∈ S.filter (z.take (j * Lblk) <+: ·),
                  dpow (d - 1) ((1 - lam) * (unionLenFrom (z.take (j * Lblk)) [z.take ((j + 1) * Lblk), y] : ℝ))) := by
              have hprod_dp : dpow (d - 1) ((1 - lam) * ((k * Lblk : ℕ) : ℝ)) *
                  dpow (d - 1) ((1 - lam) * (((j - (k + 1)) * Lblk : ℕ) : ℝ)) *
                  dpow (d - 1) ((1 - lam) * (((r - (j + 1)) * Lblk : ℕ) : ℝ)) =
                  dpow (d - 1) ((1 - lam) * (((r - 2) * Lblk : ℕ) : ℝ)) := by
                rw [← dpow_add_eq, ← dpow_add_eq, ← hcnt]; congr 1; push_cast; ring
              rw [← hprod_dp]; ring
      have hunion : range k ∪ Ico (k + 1) r = (range r).erase k := by
        ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico, Finset.mem_erase]; omega
      have hdisj : Disjoint (range k) (Ico (k + 1) r) := by
        rw [Finset.disjoint_left]; intro j hj1 hj2
        have := Finset.mem_range.mp hj1; have := (Finset.mem_Ico.mp hj2).1; omega
      refine (norm_add_le _ _).trans ((add_le_add hL hR).trans ?_)
      rw [← mul_add, ← Finset.sum_union hdisj, hunion]
    -- Now combine `hbrack k` with `g₁ k - g₀ k` over `k < r` (`v_k <+: γ`), `j ∈ (range r).erase k` (`v_j <+: y`)
    have hfilt : ∑ k ∈ range r,
          (((∏ i ∈ range k, f₁ i) - (∏ i ∈ range k, g₁ i)) * (∏ i ∈ Ico (k + 1) r, f₀ i) +
            (∏ i ∈ range k, g₁ i) * ((∏ i ∈ Ico (k + 1) r, f₀ i) - (∏ i ∈ Ico (k + 1) r, g₀ i))) *
          (g₁ k - g₀ k) =
        ∑ k ∈ (range r).filter (fun k => k * Lblk ≤ cγ),
          (((∏ i ∈ range k, f₁ i) - (∏ i ∈ range k, g₁ i)) * (∏ i ∈ Ico (k + 1) r, f₀ i) +
            (∏ i ∈ range k, g₁ i) * ((∏ i ∈ Ico (k + 1) r, f₀ i) - (∏ i ∈ Ico (k + 1) r, g₀ i))) *
          (g₁ k - g₀ k) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkr := Finset.mem_range.mp hk
      by_cases hkc : k * Lblk ≤ cγ
      · rw [if_pos hkc]
      · rw [if_neg hkc]
        have hnp : ¬ (z.take (k * Lblk) <+: γ) := by
          rw [← hvk_take k hkr.le, take_prefix_iff_le_inter vr γ (by rw [hvr_len]; exact Nat.mul_le_mul_right Lblk hkr.le)]
          exact hkc
        rw [((hflip_k k hkr).1 hnp).2, sub_self, mul_zero]
    rw [hfilt]
    refine (norm_sum_le _ _).trans ?_
    have hterm_k : ∀ k ∈ (range r).filter (fun k => k * Lblk ≤ cγ),
        ‖(((∏ i ∈ range k, f₁ i) - (∏ i ∈ range k, g₁ i)) * (∏ i ∈ Ico (k + 1) r, f₀ i) +
            (∏ i ∈ range k, g₁ i) * ((∏ i ∈ Ico (k + 1) r, f₀ i) - (∏ i ∈ Ico (k + 1) r, g₀ i))) *
          (g₁ k - g₀ k)‖ ≤
          (1728 * s₀) * CflipA hd ε *
            dpow (d - 1) ((1 - lam) * ((cγ - k * Lblk : ℕ) : ℝ)) *
            ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [vr, γ, y] : ℝ)) *
              ∑ j ∈ (range r).filter (fun j => j * Lblk ≤ (routeE vr ∩ routeE y).card),
                dpow (d - 1) ((1 - lam) * (((routeE vr ∩ routeE y).card - (j + 1) * Lblk : ℕ) : ℝ)) := by
      intro k hk
      obtain ⟨hkr', hkc⟩ := Finset.mem_filter.mp hk
      have hkr := Finset.mem_range.mp hkr'
      have hpre : z.take (k * Lblk) <+: γ := by
        rw [← hvk_take k hkr.le, take_prefix_iff_le_inter vr γ (by rw [hvr_len]; exact Nat.mul_le_mul_right Lblk hkr.le)]
        exact hkc
      have hg_le : ‖g₁ k - g₀ k‖ ≤ CflipA hd ε *
          dpow (d - 1) ((1 - lam) * ((Lblk + (γ.length - k * Lblk) : ℕ) : ℝ)) :=
        ((hflip_k k hkr).2 hpre).2.1.trans (mul_le_mul_of_nonneg_left
          (dpow_mono_le hd' (by nlinarith only [hlam0, Nat.cast_nonneg (α := ℝ) (Lblk + (γ.length - k * Lblk))]))
          (CflipA_nonneg hd ε h))
      rw [norm_mul]
      have hprod := mul_le_mul (hbrack k hkr) hg_le (norm_nonneg _)
        (mul_nonneg (by have := D0.small_pos hd h; positivity) (sum_nonneg fun _ _ => mul_nonneg (SC.Proj.dpow_nonneg _ _) (sum_nonneg fun _ _ => SC.Proj.dpow_nonneg _ _)))
      refine hprod.trans ?_
      -- Notice if `r ≤ 1`, `(range r).erase k = ∅`, so LHS is 0!
      by_cases hr2 : r < 2
      · have hem : (range r).erase k = ∅ := by
          ext j; simp only [Finset.mem_erase, Finset.mem_range, Finset.notMem_empty, iff_false]; omega
        rw [hem, Finset.sum_empty, mul_zero, zero_mul]
        have := D0.small_pos hd h; have := CflipA_nonneg hd ε h
        exact mul_nonneg (mul_nonneg (by positivity) (SC.Proj.dpow_nonneg _ _))
          (sum_nonneg fun _ _ => mul_nonneg (SC.Proj.dpow_nonneg _ _) (sum_nonneg fun _ _ => SC.Proj.dpow_nonneg _ _))
      · push Not at hr2
        have hstep_sum : (1728 * s₀ * ∑ j ∈ (range r).erase k,
              dpow (d - 1) ((1 - lam) * (((r - 2) * Lblk : ℕ) : ℝ)) *
              ∑ y ∈ S.filter (z.take (j * Lblk) <+: ·),
                dpow (d - 1) ((1 - lam) * (unionLenFrom (z.take (j * Lblk)) [z.take ((j + 1) * Lblk), y] : ℝ))) *
            (CflipA hd ε * dpow (d - 1) ((1 - lam) * ((Lblk + (γ.length - k * Lblk) : ℕ) : ℝ))) =
            (1728 * s₀) * CflipA hd ε * ∑ j ∈ (range r).erase k,
              ∑ y ∈ S.filter (z.take (j * Lblk) <+: ·),
                dpow (d - 1) ((1 - lam) * (((r - 2) * Lblk + (Lblk + (γ.length - k * Lblk)) +
                  unionLenFrom (z.take (j * Lblk)) [z.take ((j + 1) * Lblk), y] : ℕ) : ℝ)) := by
          have hrearr : ∀ (A B C D : ℝ), (A * B) * (C * D) = A * C * (B * D) := fun _ _ _ _ => by ring
          rw [hrearr]
          congr 1; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [mul_right_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [← dpow_add_eq, ← dpow_add_eq]; congr 1; push_cast; ring
        rw [hstep_sum]
        have hle_y : ∑ j ∈ (range r).erase k,
              ∑ y ∈ S.filter (z.take (j * Lblk) <+: ·),
                dpow (d - 1) ((1 - lam) * (((r - 2) * Lblk + (Lblk + (γ.length - k * Lblk)) +
                  unionLenFrom (z.take (j * Lblk)) [z.take ((j + 1) * Lblk), y] : ℕ) : ℝ)) ≤
            dpow (d - 1) ((1 - lam) * ((cγ - k * Lblk : ℕ) : ℝ)) *
              ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [vr, γ, y] : ℝ)) *
                ∑ j ∈ (range r).filter (fun j => j * Lblk ≤ (routeE vr ∩ routeE y).card),
                  dpow (d - 1) ((1 - lam) * (((routeE vr ∩ routeE y).card - (j + 1) * Lblk : ℕ) : ℝ)) := by
          have h1 : ∑ j ∈ (range r).erase k,
                ∑ y ∈ S.filter (z.take (j * Lblk) <+: ·),
                  dpow (d - 1) ((1 - lam) * (((r - 2) * Lblk + (Lblk + (γ.length - k * Lblk)) +
                    unionLenFrom (z.take (j * Lblk)) [z.take ((j + 1) * Lblk), y] : ℕ) : ℝ)) ≤
              ∑ j ∈ (range r).erase k,
                ∑ y ∈ S.filter (z.take (j * Lblk) <+: ·),
                  dpow (d - 1) ((1 - lam) * ((cγ - k * Lblk : ℕ) : ℝ)) *
                    (dpow (d - 1) ((1 - lam) * (unionLen [vr, γ, y] : ℝ)) *
                      dpow (d - 1) ((1 - lam) * (((routeE vr ∩ routeE y).card - (j + 1) * Lblk : ℕ) : ℝ))) := by
            refine Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun y hy => ?_
            have hjr := Finset.mem_range.mp (Finset.mem_of_mem_erase hj)
            have hvy := (Finset.mem_filter.mp hy).2
            have hst := unionLen_step_ge_add_tail hjr hrL hvy
            have hoff := unionLen_triple_le_offdiag vr γ y
            have hcγ_leγ : cγ ≤ γ.length := inter_card_le_right _ _
            rw [hvr_len] at hoff
            change unionLen [vr, γ, y] ≤ r * Lblk + (γ.length - cγ) + (y.length - (routeE vr ∩ routeE y).card) at hoff
            change Lblk + (y.length - (routeE vr ∩ routeE y).card) +
              ((routeE vr ∩ routeE y).card - (j + 1) * Lblk) ≤
              unionLenFrom (z.take (j * Lblk)) [z.take ((j + 1) * Lblk), y] at hst
            have hrm2 : (r - 2) * Lblk + Lblk + Lblk = r * Lblk := by
              have : r - 2 + 2 = r := by omega
              calc (r - 2) * Lblk + Lblk + Lblk = (r - 2 + 2) * Lblk := by ring
                _ = r * Lblk := by rw [this]
            have hexp : unionLen [vr, γ, y] + (cγ - k * Lblk) + ((routeE vr ∩ routeE y).card - (j + 1) * Lblk) ≤
                (r - 2) * Lblk + (Lblk + (γ.length - k * Lblk)) +
                  unionLenFrom (z.take (j * Lblk)) [z.take ((j + 1) * Lblk), y] := by
              omega
            calc _ ≤ dpow (d - 1) ((1 - lam) * ((unionLen [vr, γ, y] + (cγ - k * Lblk) +
                    ((routeE vr ∩ routeE y).card - (j + 1) * Lblk) : ℕ) : ℝ)) :=
                  dpow_mono_le hd' (mul_le_mul_of_nonneg_left (by exact_mod_cast hexp) (by linarith))
              _ = _ := by rw [← dpow_add_eq, ← dpow_add_eq]; congr 1; push_cast; ring
          refine h1.trans ?_
          rw [Finset.mul_sum]
          have hswap : ∑ j ∈ (range r).erase k,
                ∑ y ∈ S.filter (z.take (j * Lblk) <+: ·),
                  dpow (d - 1) ((1 - lam) * ((cγ - k * Lblk : ℕ) : ℝ)) *
                    (dpow (d - 1) ((1 - lam) * (unionLen [vr, γ, y] : ℝ)) *
                      dpow (d - 1) ((1 - lam) * (((routeE vr ∩ routeE y).card - (j + 1) * Lblk : ℕ) : ℝ))) =
              ∑ y ∈ S, dpow (d - 1) ((1 - lam) * ((cγ - k * Lblk : ℕ) : ℝ)) *
                (dpow (d - 1) ((1 - lam) * (unionLen [vr, γ, y] : ℝ)) *
                  ∑ j ∈ ((range r).erase k).filter (fun j => z.take (j * Lblk) <+: y),
                    dpow (d - 1) ((1 - lam) * (((routeE vr ∩ routeE y).card - (j + 1) * Lblk : ℕ) : ℝ))) := by
            simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            split_ifs <;> simp
          rw [hswap]
          refine Finset.sum_le_sum fun y _ => ?_
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (SC.Proj.dpow_nonneg _ _)) (SC.Proj.dpow_nonneg _ _)
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => SC.Proj.dpow_nonneg _ _
          intro j hj
          obtain ⟨hje, hvy⟩ := Finset.mem_filter.mp hj
          have hjr := Finset.mem_range.mp (Finset.mem_of_mem_erase hje)
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjr, ?_⟩
          rw [← hvk_take j hjr.le, take_prefix_iff_le_inter vr y (by rw [hvr_len]; exact Nat.mul_le_mul_right Lblk hjr.le)] at hvy
          exact hvy
        have hnn : 0 ≤ (1728 * s₀) * CflipA hd ε := by have := D0.small_pos hd h; have := CflipA_nonneg hd ε h; positivity
        calc _ ≤ (1728 * s₀) * CflipA hd ε * (dpow (d - 1) ((1 - lam) * ((cγ - k * Lblk : ℕ) : ℝ)) * _) :=
              mul_le_mul_of_nonneg_left hle_y hnn
          _ = _ := by ring
    calc _ ≤ ∑ k ∈ (range r).filter (fun k => k * Lblk ≤ cγ),
            ((1728 * s₀) * CflipA hd ε * dpow (d - 1) ((1 - lam) * ((cγ - k * Lblk : ℕ) : ℝ)) *
              ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [vr, γ, y] : ℝ)) *
                ∑ j ∈ (range r).filter (fun j => j * Lblk ≤ (routeE vr ∩ routeE y).card),
                  dpow (d - 1) ((1 - lam) * (((routeE vr ∩ routeE y).card - (j + 1) * Lblk : ℕ) : ℝ))) :=
            Finset.sum_le_sum hterm_k
      _ = (1728 * s₀) * CflipA hd ε *
            (∑ k ∈ (range r).filter (fun k => k * Lblk ≤ cγ),
              dpow (d - 1) ((1 - lam) * ((cγ - k * Lblk : ℕ) : ℝ))) *
            (∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [vr, γ, y] : ℝ)) *
              ∑ j ∈ (range r).filter (fun j => j * Lblk ≤ (routeE vr ∩ routeE y).card),
                dpow (d - 1) ((1 - lam) * (((routeE vr ∩ routeE y).card - (j + 1) * Lblk : ℕ) : ℝ))) := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ (1728 * s₀) * CflipA hd ε * 3 *
            (∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [vr, γ, y] : ℝ)) * 4) := by
            have hnn : 0 ≤ (1728 * s₀) * CflipA hd ε := by have := D0.small_pos hd h; have := CflipA_nonneg hd ε h; positivity
            have hS1 := sum_geom_dpow_prefix_le hd Q ε h hlam_le hL1 r cγ
            have hS2 : ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [vr, γ, y] : ℝ)) *
                ∑ j ∈ (range r).filter (fun j => j * Lblk ≤ (routeE vr ∩ routeE y).card),
                  dpow (d - 1) ((1 - lam) * (((routeE vr ∩ routeE y).card - (j + 1) * Lblk : ℕ) : ℝ)) ≤
                ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [vr, γ, y] : ℝ)) * 4 :=
              Finset.sum_le_sum fun y _ =>
                mul_le_mul_of_nonneg_left (sum_geom_dpow_shift_le hd Q ε h hlam_le hL1 r _) (SC.Proj.dpow_nonneg _ _)
            exact mul_le_mul (mul_le_mul_of_nonneg_left hS1 hnn) hS2
              (sum_nonneg fun _ _ => mul_nonneg (SC.Proj.dpow_nonneg _ _) (sum_nonneg fun _ _ => SC.Proj.dpow_nonneg _ _))
              (by positivity)
      _ = 12 * (1728 * s₀) * CflipA hd ε * ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [vr, γ, y] : ℝ)) := by
            rw [← Finset.sum_mul]; ring
  calc _ ≤ 3 * CmixA hd ε * ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [vr, γ, y] : ℝ)) +
        12 * (1728 * s₀) * CflipA hd ε * ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [vr, γ, y] : ℝ)) :=
        add_le_add hDiag hOff
    _ = CmixQ hd ε * ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [vr, γ, y] : ℝ)) := by
        unfold CmixQ; ring

end ChainNablaQ

/-! ## 3. Route-level `nablaQ` for `z4C`, `k3C`, and branch-`.d` override differences -/

section RouteNablaQ

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
local notation "L₀" => (plan hd Q ε h)
local notation "s₀" => (D0.small hd ε)
local notation "Lblk" => (D0.len d (D0.small hd ε))
local notation "bblk" => (ConcreteCA1.L.bblkT d (D0.small hd ε))
local notation "Bbuf" => (D0.buffer d (D0.small hd ε))
local notation "Blast" => (D0.last d (D0.small hd ε))
local notation "dec" => (D8.decay L₀)

/-- Explicit `(d, ε)` constant for route-level first leaf-flip of `z4C` and `k3C`. -/
def CflipC : ℝ :=
  (3 * CflipA hd ε * max (CbC hd ε) (lastMax hd ε) + CflipBC hd ε + 2 * Cz4K hd ε h) *
    (d : ℝ) ^ (3 * Blast)

/-- Explicit `(d, ε)` constant for route-level mixed second difference of `z4C - k3C`. -/
def CmixC : ℝ :=
  (CmixQ hd ε * max (CbC hd ε) (lastMax hd ε) + CmixBC hd ε +
    3 * CflipA hd ε * CbCDiff hd ε + (6912 * s₀) * CflipBC hd ε +
    2 * CflipC hd ε h + 2 * Cz4K hd ε h) * (d : ℝ) ^ (3 * Blast)

include h in
lemma CflipC_nonneg : 0 ≤ CflipC hd ε h := by
  unfold CflipC
  have h1 := CflipA_nonneg hd ε h
  have h2 := CbC_nonneg hd ε
  have h3 := CflipBC_nonneg hd ε h
  have h4 := Cz4K_nonneg hd ε h
  have hmax : 0 ≤ max (CbC hd ε) (lastMax hd ε) := le_trans h2 (le_max_left _ _)
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  exact mul_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) h1) hmax) h3)
    (mul_nonneg (by norm_num) h4)) (pow_nonneg hd_nn _)

include h in
lemma CmixC_nonneg : 0 ≤ CmixC hd ε h := by
  unfold CmixC
  have h1 := CmixQ_nonneg hd ε h
  have h2 := CbC_nonneg hd ε
  have h3 := CmixBC_nonneg hd ε h
  have h4 := CflipA_nonneg hd ε h
  have h5 := CbCDiff_nonneg hd ε h
  have h6 := (D0.small_pos hd h).le
  have h7 := CflipBC_nonneg hd ε h
  have h8 := CflipC_nonneg hd ε h
  have h9 := Cz4K_nonneg hd ε h
  have hmax : 0 ≤ max (CbC hd ε) (lastMax hd ε) := le_trans h2 (le_max_left _ _)
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  refine mul_nonneg ?_ (pow_nonneg hd_nn _)
  refine add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg ?_ h3) ?_) ?_) ?_) ?_
  · exact mul_nonneg h1 hmax
  · exact mul_nonneg (mul_nonneg (by norm_num) h4) h5
  · exact mul_nonneg (mul_nonneg (by norm_num) h6) h7
  · exact mul_nonneg (by norm_num) h8
  · exact mul_nonneg (by norm_num) h9

private lemma lC_abs_le_lastMax (T : PTree (d - 1)) (r γ : Pos (d - 1))
    (hmx : ((T.sub r).getD PTree.leaf).mx ≤ Blast) (σu : Bool) (σ : Pos (d - 1) → Bool) :
    |lC T σu σ r γ| ≤ lastMax hd ε := by
  unfold lC
  split_ifs
  · simp [lastMax_nonneg hd ε]
  · cases hsub : T.sub r with
    | none => simp [lastMax_nonneg hd ε]
    | some s =>
      rw [hsub, Option.getD_some] at hmx
      exact lastC_abs_le_lastMax hd ε s hmx _ γ

private lemma sub_mem_nodes_of_mem_nodes_append {n : ℕ} :
    ∀ (t : PTree n) (u p : Pos n), u ++ p ∈ nodes t → ∃ s, t.sub u = some s ∧ p ∈ nodes s
  | .leaf, _, _, hp => by simp [nodes] at hp
  | .node c, [], p, hp => ⟨.node c, rfl, hp⟩
  | .node c, i :: u', p, hp => by
      simp only [List.cons_append, nodes, Finset.mem_insert, reduceCtorEq, false_or,
        Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, List.cons.injEq] at hp
      obtain ⟨j, q, hq, rfl, rfl⟩ := hp
      exact sub_mem_nodes_of_mem_nodes_append (c j) u' p hq

private lemma mem_nodes_promAt_iff_of_not_dropLast {n : ℕ} :
    ∀ (t : PTree n) (st : Pos n → Bool) (γ z : Pos n),
      ¬ (γ ≠ [] ∧ γ.dropLast <+: z) →
      (z ∈ nodes (promAt t (Function.update st γ true)) ↔
       z ∈ nodes (promAt t (Function.update st γ false)))
  | .leaf, _, _, _, _ => by simp [promAt, nodes]
  | .node c, st, γ, z, hnd => by
      have hcond_iff :
          (∃ i, isLeaf (c i) = true ∧ Function.update st γ true [i] = true) ↔
          (∃ i, isLeaf (c i) = true ∧ Function.update st γ false [i] = true) := by
        refine exists_congr fun i => and_congr_right fun _ => ?_
        have hne : ([i] : Pos n) ≠ γ := by
          rintro rfl
          exact hnd ⟨List.cons_ne_nil _ _, by simp⟩
        rw [Function.update_of_ne hne, Function.update_of_ne hne]
      unfold promAt
      by_cases hp : ∃ i, isLeaf (c i) = true ∧ Function.update st γ false [i] = true
      · rw [if_pos (hcond_iff.mpr hp), if_pos hp]
      · rw [if_neg (mt hcond_iff.mp hp), if_neg hp]
        cases z with
        | nil => simp [nodes]
        | cons j z' =>
          simp only [nodes, Finset.mem_insert, reduceCtorEq, false_or, Finset.mem_biUnion,
            Finset.mem_univ, true_and, Finset.mem_image, List.cons.injEq]
          have hmem : ∀ (f' : Fin (n + 1) → PTree n),
              (∃ i, ∃ q ∈ nodes (f' i), i = j ∧ q = z') ↔ z' ∈ nodes (f' j) := fun f' => by
            constructor
            · rintro ⟨i, q, hq, rfl, rfl⟩; exact hq
            · intro hq; exact ⟨j, z', hq, rfl, rfl⟩
          rw [hmem, hmem]
          cases γ with
          | nil =>
            have hfun : ∀ b, (fun δ => Function.update st [] b (j :: δ)) = fun δ => st (j :: δ) :=
              fun b => funext fun δ => Function.update_of_ne (List.cons_ne_nil j δ) _ _
            rw [hfun true, hfun false]
          | cons k γ' =>
            by_cases hjk : j = k
            · subst hjk
              have hfun : ∀ b, (fun δ => Function.update st (j :: γ') b (j :: δ)) =
                  Function.update (fun δ => st (j :: δ)) γ' b :=
                fun b => funext fun δ => by
                  by_cases hδ : δ = γ'
                  · subst hδ; simp
                  · rw [Function.update_of_ne (by simp [hδ]), Function.update_of_ne hδ]
              rw [hfun true, hfun false]
              refine mem_nodes_promAt_iff_of_not_dropLast (c j) (fun δ => st (j :: δ)) γ' z' ?_
              rintro ⟨hγ'ne, hpre⟩
              apply hnd
              refine ⟨List.cons_ne_nil _ _, ?_⟩
              rw [List.dropLast_cons_of_ne_nil hγ'ne]
              exact List.cons_prefix_cons.mpr ⟨rfl, hpre⟩
            · have hfun : ∀ b, (fun δ => Function.update st (k :: γ') b (j :: δ)) =
                  fun δ => st (j :: δ) :=
                fun b => funext fun δ => Function.update_of_ne (by simp [hjk]) _ _
              rw [hfun true, hfun false]

lemma isRegOf_false_iff_mem_regRootsT0 {n L b : ℕ} (T0 : PTree n) (v : Pos n) :
    isRegOf L b T0 (fun _ => false) v = true ↔ v ∈ regRootsT0 L b T0 := by
  unfold isRegOf SC.Phi.Layout2.inheritLayout regRootsT0
  simp only [decide_eq_true_eq, List.mem_map, List.mem_filter, Bool.not_eq_true',
    List.any_eq_false, Bool.and_eq_true, Bool.false_eq_true, false_and, not_false_eq_true,
    implies_true, and_true, ↓reduceIte, List.mem_toFinset, beq_iff_eq]
  constructor
  · rintro ⟨q, hq, heq⟩; subst heq; exact ⟨(v, .regular), ⟨hq, rfl⟩, rfl⟩
  · rintro ⟨⟨p, k⟩, ⟨hp, rfl⟩, rfl⟩; exact ⟨(p, .regular), hp, rfl⟩

private lemma sub_nil_eq {n : ℕ} (t : PTree n) : t.sub [] = some t := by
  cases t <;> rfl

private lemma sub_exists_of_prefix {n : ℕ} : ∀ (t : PTree n) (u v : Pos n) (sv : PTree n),
    u <+: v → t.sub v = some sv → ∃ su, t.sub u = some su
  | .leaf, u, v, sv, hpre, hv => by
      cases v with
      | nil =>
        have hu : u = [] := List.prefix_nil.mp hpre
        subst hu; exact ⟨sv, hv⟩
      | cons _ _ => simp [PTree.sub] at hv
  | .node c, [], _, _, _, _ => ⟨.node c, rfl⟩
  | .node c, i :: u', [], _, hpre, _ => by rcases hpre with ⟨w, hw⟩; cases hw
  | .node c, i :: u', j :: v', sv, hpre, hv => by
      have hij : i = j := by rcases hpre with ⟨w, hw⟩; exact (List.cons.inj hw).1
      subst hij
      exact sub_exists_of_prefix (c i) u' v' sv
        (by rcases hpre with ⟨w, hw⟩; exact ⟨w, (List.cons.inj hw).2⟩) hv

private lemma sub_append_eq {n : ℕ} : ∀ (t : PTree n) (a b : Pos n) (sa : PTree n),
    t.sub a = some sa → t.sub (a ++ b) = sa.sub b
  | .leaf, [], _, sa, ha => by cases ha; rfl
  | .leaf, _ :: _, _, _, ha => by simp [PTree.sub] at ha
  | .node _, [], _, sa, ha => by cases ha; rfl
  | .node c, i :: a', b, sa, ha => sub_append_eq (c i) a' b sa ha

private lemma cap_sub_le_mx {n : ℕ} : ∀ (k : ℕ) (t : PTree n) (p : Pos n) (sp : PTree n),
    (PTree.cap k t).sub p = some sp → ∃ s0, t.sub p = some s0 ∧ sp.mx ≤ s0.mx
  | 0, t, [], sp, hp => by
      simp only [PTree.cap, PTree.sub, Option.some.injEq] at hp; subst hp
      exact ⟨t, sub_nil_eq t, Nat.zero_le _⟩
  | 0, _, _ :: _, _, hp => by simp [PTree.cap, PTree.sub] at hp
  | _ + 1, .leaf, [], sp, hp => by
      simp only [PTree.cap, PTree.sub, Option.some.injEq] at hp; subst hp
      exact ⟨.leaf, rfl, le_rfl⟩
  | _ + 1, .leaf, _ :: _, _, hp => by simp [PTree.cap, PTree.sub] at hp
  | k + 1, .node c, [], sp, hp => by
      simp only [PTree.cap, PTree.sub, Option.some.injEq] at hp; subst hp
      refine ⟨.node c, rfl, ?_⟩; simp only [PTree.mx]
      have hch : ∀ i : Fin (n + 1), (PTree.cap k (c i)).mx ≤ (c i).mx := fun i => by
        obtain ⟨s0, hs0, hmx⟩ := cap_sub_le_mx k (c i) [] (PTree.cap k (c i)) (sub_nil_eq _)
        rw [sub_nil_eq] at hs0; cases hs0; exact hmx
      have := Finset.sup_le fun i (_ : i ∈ Finset.univ) =>
        (hch i).trans (Finset.le_sup (f := fun j => (c j).mx) (Finset.mem_univ i))
      omega
  | k + 1, .node c, i :: p', sp, hp => cap_sub_le_mx k (c i) p' sp hp

private lemma shortAt_sub_le_mx {n : ℕ} (b : ℕ) : ∀ (t : PTree n) (u : Pos n) (su : PTree n) (g : Pos n → Bool),
    (shortAt b t g).sub u = some su → ∃ s0, t.sub u = some s0 ∧ su.mx ≤ s0.mx
  | .leaf, [], su, g, hu => by
      simp only [shortAt, PTree.sub, Option.some.injEq] at hu; subst hu
      exact ⟨.leaf, rfl, le_rfl⟩
  | .leaf, _ :: _, _, _, hu => by simp [shortAt, PTree.sub] at hu
  | .node c, u, su, g, hu => by
      unfold shortAt at hu
      by_cases hg0 : g [] = true
      · rw [if_pos hg0] at hu; exact cap_sub_le_mx (b + 1) (.node c) u su hu
      · rw [if_neg hg0] at hu
        cases u with
        | nil =>
          simp only [PTree.sub, Option.some.injEq] at hu; subst hu
          refine ⟨.node c, rfl, ?_⟩; simp only [PTree.mx]
          have hch : ∀ i : Fin (n + 1), (shortAt b (c i) (fun δ => g (i :: δ))).mx ≤ (c i).mx := fun i => by
            obtain ⟨s0, hs0, hmx⟩ := shortAt_sub_le_mx b (c i) [] (shortAt b (c i) (fun δ => g (i :: δ))) _ (sub_nil_eq _)
            rw [sub_nil_eq] at hs0; cases hs0; exact hmx
          have := Finset.sup_le fun i (_ : i ∈ Finset.univ) =>
            (hch i).trans (Finset.le_sup (f := fun j => (c j).mx) (Finset.mem_univ i))
          omega
        | cons i u' => exact shortAt_sub_le_mx b (c i) u' su _ hu

private lemma promAt_sub_none_of_none {n : ℕ} : ∀ (t : PTree n) (st : Pos n → Bool) (u : Pos n),
    t.sub u = none → (promAt t st).sub u = none
  | .leaf, _, [], hu => by simp [PTree.sub] at hu
  | .leaf, _, _ :: _, _ => rfl
  | .node c, st, u, hu => by
      unfold promAt; split_ifs
      · cases u with | nil => simp [PTree.sub] at hu | cons _ _ => rfl
      · cases u with | nil => simp [PTree.sub] at hu | cons i u' => exact promAt_sub_none_of_none (c i) _ u' hu

private lemma promAt_sub_le_mx {n : ℕ} : ∀ (t : PTree n) (st : Pos n → Bool) (u : Pos n) (sa : PTree n),
    (promAt t st).sub u = some sa → ∃ sb, t.sub u = some sb ∧ sa.mx ≤ sb.mx
  | .leaf, _, [], sa, hsa => by
      simp only [promAt, PTree.sub, Option.some.injEq] at hsa; subst hsa
      exact ⟨.leaf, rfl, le_rfl⟩
  | .leaf, _, _ :: _, _, hsa => by simp [promAt, PTree.sub] at hsa
  | .node c, st, u, sa, hsa => by
      unfold promAt at hsa; split_ifs at hsa
      · cases u with
        | nil => simp only [PTree.sub, Option.some.injEq] at hsa; subst hsa; exact ⟨.node c, rfl, Nat.zero_le _⟩
        | cons _ _ => simp [PTree.sub] at hsa
      · cases u with
        | nil =>
          simp only [PTree.sub, Option.some.injEq] at hsa; subst hsa
          refine ⟨.node c, rfl, ?_⟩; simp only [PTree.mx]
          have hch : ∀ i : Fin (n + 1), (promAt (c i) (fun δ => st (i :: δ))).mx ≤ (c i).mx := fun i => by
            obtain ⟨sb, hsb, hle⟩ := promAt_sub_le_mx (c i) _ [] (promAt (c i) (fun δ => st (i :: δ))) (sub_nil_eq _)
            rw [sub_nil_eq] at hsb; cases hsb; exact hle
          have := Finset.sup_le fun i (_ : i ∈ Finset.univ) =>
            (hch i).trans (Finset.le_sup (f := fun j => (c j).mx) (Finset.mem_univ i))
          omega
        | cons i u' => exact promAt_sub_le_mx (c i) _ u' sa hsa

/-- Bound on `mx` of `(shortAt bblk T0 f).sub vm` when `isRegOf f vm = false` and all earlier
block roots along `vm` are regular. -/
private lemma shortAt_sub_mx_le_Blast {T0 : PTree (d - 1)} (hbal : Balanced 4 T0)
    (W θ : Pos (d - 1) → ℝ) {z : Pos (d - 1)} {m : ℕ} (hmL : m * Lblk ≤ z.length)
    (hreg_lt : ∀ k < m, isRegOf Lblk bblk T0 (stoppedFn Lblk bblk T0 W θ) (z.take (k * Lblk)) = true)
    (hnr : isRegOf Lblk bblk T0 (stoppedFn Lblk bblk T0 W θ) (z.take (m * Lblk)) = false)
    {s' : PTree (d - 1)} (hs' : (shortAt bblk T0 (stoppedFn Lblk bblk T0 W θ)).sub (z.take (m * Lblk)) = some s') :
    s'.mx ≤ Blast := by
  classical
  set f := stoppedFn Lblk bblk T0 W θ
  set S := stopSet Lblk bblk T0 W θ
  set vm := z.take (m * Lblk)
  have hBlast_eq : Blast = 4 * (Lblk + bblk + 1) := rfl
  have hL1 : 1 ≤ Lblk := le_trans (by decide : 1 ≤ 8) (le_max_left 8 _)
  have hvm_len : vm.length = m * Lblk := by rw [List.length_take, min_eq_left hmL]
  by_cases hstop_pre : ∃ y ∈ S, y <+: vm
  · obtain ⟨y, hyS, hypre⟩ := hstop_pre
    have hyf : f y = true := by simpa [f, stoppedFn, S] using hyS
    obtain ⟨sy, hsy⟩ := sub_exists_of_prefix (shortAt bblk T0 f) y vm s' hypre hs'
    have hsy_mx := shortAt_sub_mx_le_of_stopped T0 f y sy hyf hsy
    have happ : y ++ vm.drop y.length = vm := by
      have htk := List.prefix_iff_eq_take.mp hypre
      calc y ++ vm.drop y.length = vm.take y.length ++ vm.drop y.length := by rw [← htk]
        _ = vm := List.take_append_drop _ _
    have hs'_sub : sy.sub (vm.drop y.length) = some s' := by
      rw [← happ, sub_append_eq _ y _ sy hsy] at hs'; exact hs'
    have := mx_sub_add_le sy (vm.drop y.length) s' hs'_sub
    omega
  · have hno_vm : ∀ u, u <+: vm → f u = false := fun u hu => by
      by_contra hfu; exact hstop_pre ⟨u, by simpa [f, stoppedFn, S] using Bool.eq_true_of_not_eq_false hfu, hu⟩
    obtain ⟨s0, hs0, hmx_le⟩ := shortAt_sub_le_mx bblk T0 vm s' f hs'
    have hbal_s0 : s0.mx ≤ 4 * s0.mn := (hbal.sub vm hs0).mx_le
    have hmn_lt : s0.mn < Lblk + bblk + 2 := by
      by_contra hge; push Not at hge
      have hvm_regR : vm ∈ regRootsT0 Lblk bblk T0 := by
        rw [mem_regRootsT0_iff hL1 T0 vm]
        refine ⟨⟨m, by rw [hvm_len]; ring⟩, fun k hk => ?_⟩
        rw [hvm_len, Nat.mul_div_cancel _ (by omega)] at hk
        by_cases hkm : k = m
        · subst hkm
          rw [← hvm_len, List.take_length]
          exact ⟨s0, hs0, hge⟩
        · have hlt : k < m := by omega
          have htake : vm.take (k * Lblk) = z.take (k * Lblk) := by
            dsimp only [vm]; rw [List.take_take, min_eq_left (Nat.mul_le_mul_right Lblk hlt.le)]
          rw [htake]
          exact (regRootsT0_sub hL1 (isRegOf_mem_regRootsT0 (hreg_lt k hlt))).2
      have hreg_t : isRegOf Lblk bblk T0 (fun _ => false) vm = true :=
        (isRegOf_false_iff_mem_regRootsT0 T0 vm).mpr hvm_regR
      rw [← isRegOf_eq_of_no_stopped T0 f hno_vm, hnr] at hreg_t
      exact Bool.noConfusion hreg_t
    omega

/-- **Route-level first leaf-flip bound for `z4C`** on ALL of `dom L₀`, for ANY
`γ ∈ leaves (shortAt bblk T0 f)`. -/
theorem nablaQ_z4C_flip_le_of_rate {lam : ℝ} (hlam0 : 0 < lam) (hlam_le : lam ≤ dec)
    (h150 : 150 * s₀ ≤ lam * Real.log d)
    (T0 : PTree (d - 1)) (hbal : Balanced 4 T0)
    (W θ : Pos (d - 1) → ℝ) (st : Pos (d - 1) → Bool)
    (ov : Option (Pos (d - 1) × ℝ)) (σu : Bool) (σ : Pos (d - 1) → Bool)
    (hs : ∀ v, isRegOf Lblk bblk T0 (stoppedFn Lblk bblk T0 W θ) v = true →
      P8.energy dec (stopSet Lblk bblk T0 W θ) v ≤ 2)
    (hov : OvOK Lblk bblk T0 (stoppedFn Lblk bblk T0 W θ) ov)
    {w : ℂ} (hw : w ∈ dom L₀)
    {γ : Pos (d - 1)} (hγ : γ ∈ leaves (shortAt bblk T0 (stoppedFn Lblk bblk T0 W θ)))
    (z : Pos (d - 1)) :
    let f := stoppedFn Lblk bblk T0 W θ
    let st₁ := Function.update st γ true
    let st₀ := Function.update st γ false
    ‖z4C Lblk bblk T0 f st₁ ov σu σ w z - z4C Lblk bblk T0 f st₀ ov σu σ w z‖ ≤
      CflipC hd ε h * dpow (d - 1) ((1 - lam / 2) * (unionLen [z, γ] : ℝ)) := by
  classical
  dsimp only
  set f := stoppedFn Lblk bblk T0 W θ
  set S := stopSet Lblk bblk T0 W θ
  set st₁ := Function.update st γ true
  set st₀ := Function.update st γ false
  have hd' : 2 ≤ d - 1 + 1 := by omega
  have hcast : d - 1 + 1 = d := by omega
  have hcastR : ((d - 1 + 1 : ℕ) : ℝ) = (d : ℝ) := by exact_mod_cast hcast
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hL8 : 8 ≤ Lblk := le_max_left 8 _
  have hL1 : 1 ≤ Lblk := by omega
  have hb2 : 2 ≤ bblk := (ConcreteCA1.L.blocks_pos d s₀).2
  have hBlast_eq : Blast = 4 * (Lblk + bblk + 1) := rfl
  have hlam1 : lam ≤ 1 := hlam_le.trans (by
    have hb := beta_le_tiny_log hd ε h
    have hlog := ConcreteCA1.L.log_pos_of_two_le hd
    unfold D8.decay; change D0.beta hd ε / (4 * Real.log d) ≤ 1
    rw [div_le_one (by positivity)]; linarith)
  have hCf_nn : 0 ≤ CflipC hd ε h := CflipC_nonneg hd ε h
  have hdp_shift : ∀ {a b k : ℕ}, a ≤ b + k →
      dpow (d - 1) ((1 - lam / 2) * (b : ℝ)) ≤ (d : ℝ) ^ k * dpow (d - 1) ((1 - lam / 2) * (a : ℝ)) := by
    intro a b k hab
    unfold dpow; rw [hcastR, ← Real.rpow_natCast (d : ℝ) k, ← Real.rpow_add hd0]
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    have h1 : (a : ℝ) ≤ (b : ℝ) + (k : ℝ) := by exact_mod_cast hab
    nlinarith only [h1, hlam0, hlam1]
  have hpow_mono : ∀ {a b : ℕ}, a ≤ b → (d : ℝ) ^ a ≤ (d : ℝ) ^ b := fun hab =>
    pow_le_pow_right₀ (by linarith) hab
  set mMax := z.length / Lblk
  set m := if hex : ∃ k ≤ mMax, isRegOf Lblk bblk T0 f (z.take (k * Lblk)) = false
           then Nat.find hex else mMax
  have hm_le : m ≤ mMax := by dsimp only [m]; split_ifs with hex; exact (Nat.find_spec hex).1; exact le_rfl
  have hmL_le : m * Lblk ≤ z.length := (Nat.le_div_iff_mul_le (by omega : 0 < Lblk)).mp hm_le
  have hm_le_mL : m ≤ m * Lblk := Nat.le_mul_of_pos_right m (by omega)
  have hreg_lt : ∀ k < m, isRegOf Lblk bblk T0 f (z.take (k * Lblk)) = true := by
    intro k hk; dsimp only [m] at hk
    by_cases hex : ∃ k' ≤ mMax, isRegOf Lblk bblk T0 f (z.take (k' * Lblk)) = false
    · rw [dif_pos hex] at hk
      have hne := Nat.find_min hex hk; push Not at hne
      exact Bool.eq_true_of_not_eq_false (hne (hk.le.trans (Nat.find_spec hex).1))
    · rw [dif_neg hex] at hk; push Not at hex
      exact Bool.eq_true_of_not_eq_false (hex k hk.le)
  have hreg_end : isRegOf Lblk bblk T0 f (z.take (m * Lblk)) = false ∨
      (isRegOf Lblk bblk T0 f (z.take (m * Lblk)) = true ∧ z.length < m * Lblk + Lblk) := by
    dsimp only [m]
    by_cases hex : ∃ k ≤ mMax, isRegOf Lblk bblk T0 f (z.take (k * Lblk)) = false
    · rw [dif_pos hex]; exact Or.inl (Nat.find_spec hex).2
    · rw [dif_neg hex]; push Not at hex
      refine Or.inr ⟨Bool.eq_true_of_not_eq_false (hex mMax le_rfl), ?_⟩
      have := Nat.lt_div_mul_add (a := z.length) (b := Lblk) (by omega)
      dsimp only [mMax]; omega
  set vm : Pos (d - 1) := z.take (m * Lblk)
  have hvm_len : vm.length = m * Lblk := by rw [List.length_take, min_eq_left hmL_le]
  have hvm_pre_z : vm <+: z := List.take_prefix _ _
  have hvm_reg_prev : ∀ k < vm.length / Lblk, isRegOf Lblk bblk T0 f (vm.take (k * Lblk)) = true := by
    intro k hk
    rw [hvm_len, Nat.mul_div_cancel _ (by omega)] at hk
    have htk : vm.take (k * Lblk) = z.take (k * Lblk) := by
      dsimp only [vm]; rw [List.take_take, min_eq_left (Nat.mul_le_mul_right Lblk hk.le)]
    rw [htk]; exact hreg_lt k hk
  by_cases hov_hit : ∃ k < m, ov.map Prod.fst = some (z.take ((k + 1) * Lblk))
  · set k0 := Nat.find hov_hit
    have hk0_lt : k0 < m := (Nat.find_spec hov_hit).1
    have hk0_ov : ov.map Prod.fst = some (z.take ((k0 + 1) * Lblk)) := (Nat.find_spec hov_hit).2
    have hnoov_k0 : ∀ k < k0, ov.map Prod.fst ≠ some (z.take ((k + 1) * Lblk)) := fun k hk h' =>
      Nat.find_min hov_hit hk ⟨hk.trans hk0_lt, h'⟩
    have hk01_le : (k0 + 1) * Lblk ≤ z.length := (Nat.mul_le_mul_right Lblk hk0_lt).trans hmL_le
    have hk0_le_z : k0 * Lblk ≤ z.length := (Nat.mul_le_mul_right Lblk hk0_lt.le).trans hmL_le
    have hk0_le_k0L : k0 ≤ k0 * Lblk := Nat.le_mul_of_pos_right k0 (by omega)
    have hz4_zero : ∀ st', z4C Lblk bblk T0 f st' ov σu σ w z = 0 := fun st' => by
      unfold z4C; split_ifs with hzn
      · have hsp := z4expC_split_regular hd ε T0 f st' ov σu σ w z k0 (z.length + 1) 0
          (Nat.zero_le _) hk0_le_z (by omega) (fun k _ hk => hreg_lt k (hk.trans hk0_lt))
          (fun k _ hk => hnoov_k0 k hk)
        simp only [zero_mul, List.take_zero, Nat.sub_zero] at hsp; rw [hsp]
        have hlen_k0 : (z.take (k0 * Lblk)).length = k0 * Lblk := by rw [List.length_take, min_eq_left hk0_le_z]
        obtain ⟨f', hf'⟩ : ∃ f', z.length + 1 - k0 = f' + 1 := ⟨z.length + 1 - k0 - 1, by omega⟩
        rw [hf', z4expC, if_pos (List.take_prefix _ _), if_pos (hreg_lt k0 hk0_lt),
          if_neg (by rw [hlen_k0, show k0 * Lblk + Lblk = (k0 + 1) * Lblk by ring]; omega),
          hlen_k0, show k0 * Lblk + Lblk = (k0 + 1) * Lblk by ring, if_pos hk0_ov, mul_zero]
      · rfl
    rw [hz4_zero st₁, hz4_zero st₀, sub_self, norm_zero]
    exact mul_nonneg hCf_nn (SC.Proj.dpow_nonneg _ _)
  · push Not at hov_hit
    have hact_le : ∀ k ≤ m, P8.Active ov (z.take (k * Lblk)) := by
      intro k hk a' pa' heq hpre
      obtain ⟨_, ⟨m', hm'1, ha'len, _⟩⟩ := hov a' pa' heq
      have hkl : (z.take (k * Lblk)).length = k * Lblk := by rw [List.length_take, min_eq_left (by nlinarith)]
      have hle := hpre.length_le; rw [ha'len, hkl] at hle
      have hm'_le : m' ≤ k := Nat.le_of_mul_le_mul_right (by omega : m' * Lblk ≤ k * Lblk) (by omega)
      apply hov_hit (m' - 1) (by omega)
      rw [heq, Option.map_some, show m' - 1 + 1 = m' by omega]; congr 1
      have hpre_z : a' <+: z := hpre.trans (List.take_prefix _ _)
      have e := List.prefix_iff_eq_take.mp hpre_z; rw [ha'len] at e; exact e
    set Q_z1 : ℂ := ∏ k ∈ range m, z4bA Lblk bblk T0 f st₁ ov σu σ w (z.take (k * Lblk)) ((z.take ((k + 1) * Lblk)).drop (k * Lblk))
    set Q_z0 : ℂ := ∏ k ∈ range m, z4bA Lblk bblk T0 f st₀ ov σu σ w (z.take (k * Lblk)) ((z.take ((k + 1) * Lblk)).drop (k * Lblk))
    have hQ_flip := (nablaQ_z4Q_prod_le_of_rate hd Q ε h hlam0 hlam_le h150
      T0 hbal W θ st ov σu σ hs hov hw hγ z m hmL_le hreg_lt (fun k hk => hact_le k hk.le)).1
    dsimp only at hQ_flip
    have hQ_norm : ∀ st', ‖∏ k ∈ range m, z4bA Lblk bblk T0 f st' ov σu σ w (z.take (k * Lblk))
        ((z.take ((k + 1) * Lblk)).drop (k * Lblk))‖ ≤ dpow (d - 1) ((1 - lam / 2) * (vm.length : ℝ)) := fun st' => by
      calc _ ≤ ∏ k ∈ range m, ‖z4bA Lblk bblk T0 f st' ov σu σ w (z.take (k * Lblk))
                ((z.take ((k + 1) * Lblk)).drop (k * Lblk))‖ := Finset.norm_prod_le _ _
        _ ≤ ∏ _k ∈ range m, dpow (d - 1) ((1 - lam / 2) * (Lblk : ℝ)) :=
            Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k hk => by
              have hkm := Finset.mem_range.mp hk
              have hsl : ((z.take ((k + 1) * Lblk)).drop (k * Lblk)).length = Lblk := by
                rw [List.length_drop, List.length_take, min_eq_left (by nlinarith),
                  show (k + 1) * Lblk = k * Lblk + Lblk by ring, Nat.add_sub_cancel_left]
              exact (z4bA_norm_and_diff_le_of_rate hd Q ε h hlam0 hlam_le h150
                T0 W θ st' ov σu σ hs hov hw (z.take (k * Lblk)) _ (hreg_lt k hkm) (hact_le k hkm.le) hsl).1
        _ = dpow (d - 1) ((1 - lam / 2) * (vm.length : ℝ)) := by
            rw [Finset.prod_const, Finset.card_range, ← dpow_nat_mul_eq, hvm_len]; congr 1; push_cast; ring
    obtain ⟨fm, hfm⟩ : ∃ fm, z.length + 1 - m = fm + 1 := ⟨z.length + 1 - m - 1, by omega⟩
    have hsp_z4 : ∀ st', z4expC Lblk bblk T0 f st' ov σu σ w (z.length + 1) [] z =
        (∏ k ∈ range m, z4bA Lblk bblk T0 f st' ov σu σ w (z.take (k * Lblk)) ((z.take ((k + 1) * Lblk)).drop (k * Lblk))) *
        z4expC Lblk bblk T0 f st' ov σu σ w (fm + 1) vm z := fun st' => by
      have h1 := z4expC_split_regular hd ε T0 f st' ov σu σ w z m (z.length + 1) 0
        (Nat.zero_le _) hmL_le (by omega) (fun k _ hk => hreg_lt k hk) (fun k _ hk => hov_hit k hk)
      simpa [Nat.Ico_zero_eq_range, vm, hfm] using h1
    -- Direct norm bound on `z4C st' z` (for any `st'`, no `hk3C_le` needed):
    have hz4C_norm : ∀ st', ‖z4C Lblk bblk T0 f st' ov σu σ w z‖ ≤
        Cz4K hd ε h * dpow (d - 1) ((1 - lam / 2) * (z.length : ℝ)) := by
      intro st'
      have hmax_le : max (CbC hd ε) (lastMax hd ε) * (d : ℝ) ^ Blast ≤ Cz4K hd ε h := by
        unfold Cz4K
        exact le_trans (le_add_of_nonneg_right (D0.reserve_pos hd h).le) (le_max_left _ _)
      by_cases hzn : z ∈ nodes (actT bblk T0 f st')
      · unfold z4C; rw [if_pos hzn, hsp_z4 st']
        rcases hreg_end with hnr | ⟨hreg_vm, hlt_vm⟩
        · have hact_mx : ((actT bblk T0 f st').sub vm |>.getD PTree.leaf).mx ≤ Blast := by
            cases hs' : (shortAt bblk T0 f).sub vm with
            | none =>
              unfold actT; rw [promAt_sub_none_of_none _ _ _ hs']; simp
            | some s' =>
              have hmx' := shortAt_sub_mx_le_Blast hd ε hbal W θ hmL_le hreg_lt hnr hs'
              cases ha : (actT bblk T0 f st').sub vm with
              | none => simp
              | some sa =>
                unfold actT at ha
                obtain ⟨sb, hsb, hle⟩ := promAt_sub_le_mx _ _ _ sa ha
                rw [hs'] at hsb; cases hsb; simp only [Option.getD_some]; omega
          have hz_le : z.length ≤ vm.length + Blast := by
            have happ : vm ++ z.drop (m * Lblk) = z := List.take_append_drop _ _
            obtain ⟨sa, hsa, hmem_sa⟩ := sub_mem_nodes_of_mem_nodes_append (actT bblk T0 f st') vm (z.drop (m * Lblk)) (happ.symm ▸ hzn)
            have hlt_sa := length_lt_mx_of_mem_nodes hmem_sa
            rw [hsa, Option.getD_some] at hact_mx
            rw [List.length_drop] at hlt_sa; omega
          have hL_le : ‖(lC (actT bblk T0 f st') σu σ vm (z.drop (m * Lblk)) : ℂ)‖ ≤ max (CbC hd ε) (lastMax hd ε) := by
            rw [Complex.norm_real, Real.norm_eq_abs]
            exact (lC_abs_le_lastMax hd ε _ vm _ hact_mx σu σ).trans (le_max_right _ _)
          rw [z4expC, if_pos hvm_pre_z, if_neg (by rw [hnr]; simp), hvm_len, norm_mul]
          calc _ ≤ dpow (d - 1) ((1 - lam / 2) * (vm.length : ℝ)) * max (CbC hd ε) (lastMax hd ε) :=
                mul_le_mul (hQ_norm st') hL_le (norm_nonneg _) (SC.Proj.dpow_nonneg _ _)
            _ ≤ max (CbC hd ε) (lastMax hd ε) * ((d : ℝ) ^ Blast * dpow (d - 1) ((1 - lam / 2) * (z.length : ℝ))) := by
                rw [mul_comm]
                exact mul_le_mul_of_nonneg_left (hdp_shift hz_le) (le_trans (CbC_nonneg hd ε) (le_max_left _ _))
            _ = (max (CbC hd ε) (lastMax hd ε) * (d : ℝ) ^ Blast) * dpow (d - 1) ((1 - lam / 2) * (z.length : ℝ)) := by ring
            _ ≤ Cz4K hd ε h * dpow (d - 1) ((1 - lam / 2) * (z.length : ℝ)) :=
                mul_le_mul_of_nonneg_right hmax_le (SC.Proj.dpow_nonneg _ _)
        · have hC_n := (z4bC_norm_and_diff_le_of_rate hd Q ε h hlam0 hlam_le h150
            T0 W θ st' ov σu σ hs hov hw vm (z.drop (m * Lblk)) hreg_vm (hact_le m le_rfl)
            (by rw [List.length_drop]; omega)).1
          rw [z4expC, if_pos hvm_pre_z, if_pos hreg_vm, if_pos (by rw [hvm_len]; exact hlt_vm), hvm_len, norm_mul]
          calc _ ≤ dpow (d - 1) ((1 - lam / 2) * (vm.length : ℝ)) * max (CbC hd ε) (lastMax hd ε) :=
                mul_le_mul (hQ_norm st') (hC_n.trans (le_max_left _ _)) (norm_nonneg _) (SC.Proj.dpow_nonneg _ _)
            _ ≤ max (CbC hd ε) (lastMax hd ε) * ((d : ℝ) ^ Blast * dpow (d - 1) ((1 - lam / 2) * (z.length : ℝ))) := by
                rw [mul_comm]
                exact mul_le_mul_of_nonneg_left (hdp_shift (by omega : z.length ≤ vm.length + Blast))
                  (le_trans (CbC_nonneg hd ε) (le_max_left _ _))
            _ = (max (CbC hd ε) (lastMax hd ε) * (d : ℝ) ^ Blast) * dpow (d - 1) ((1 - lam / 2) * (z.length : ℝ)) := by ring
            _ ≤ Cz4K hd ε h * dpow (d - 1) ((1 - lam / 2) * (z.length : ℝ)) :=
                mul_le_mul_of_nonneg_right hmax_le (SC.Proj.dpow_nonneg _ _)
      · unfold z4C; rw [if_neg hzn, norm_zero]
        exact mul_nonneg (Cz4K_nonneg hd ε h) (SC.Proj.dpow_nonneg _ _)
    -- Split on whether flipping `γ` can change `z ∈ nodes (actT bblk T0 f st')`:
    by_cases hdrop : γ ≠ [] ∧ γ.dropLast <+: z
    · -- When `γ ≠ [] ∧ γ.dropLast <+: z`, `unionLen [z, γ] ≤ z.length + 1`, so triangle inequality closes directly!
      have hun1 : unionLen [z, γ] ≤ z.length + 1 :=
        (unionLen_triple_le_add_of_dropLast_prefix (γ := γ) hdrop.1 hdrop.2 (List.prefix_refl γ)).1
      have hc_le : 2 * Cz4K hd ε h * (d : ℝ) ^ 1 ≤ CflipC hd ε h := by
        unfold CflipC
        have h1 : (d : ℝ) ^ 1 ≤ (d : ℝ) ^ (3 * Blast) := hpow_mono (by omega)
        have hnn : 0 ≤ 3 * CflipA hd ε * max (CbC hd ε) (lastMax hd ε) + CflipBC hd ε :=
          add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (CflipA_nonneg hd ε h))
            (le_trans (CbC_nonneg hd ε) (le_max_left _ _))) (CflipBC_nonneg hd ε h)
        calc 2 * Cz4K hd ε h * (d : ℝ) ^ 1
            ≤ 2 * Cz4K hd ε h * (d : ℝ) ^ (3 * Blast) :=
              mul_le_mul_of_nonneg_left h1 (mul_nonneg (by norm_num) (Cz4K_nonneg hd ε h))
          _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hd0.le _)
      calc _ ≤ 2 * Cz4K hd ε h * dpow (d - 1) ((1 - lam / 2) * (z.length : ℝ)) := by
            linarith [(norm_sub_le _ _).trans (add_le_add (hz4C_norm st₁) (hz4C_norm st₀))]
        _ ≤ 2 * Cz4K hd ε h * ((d : ℝ) ^ 1 * dpow (d - 1) ((1 - lam / 2) * (unionLen [z, γ] : ℝ))) :=
            mul_le_mul_of_nonneg_left (hdp_shift hun1) (mul_nonneg (by norm_num) (Cz4K_nonneg hd ε h))
        _ = (2 * Cz4K hd ε h * (d : ℝ) ^ 1) * dpow (d - 1) ((1 - lam / 2) * (unionLen [z, γ] : ℝ)) := by ring
        _ ≤ CflipC hd ε h * dpow (d - 1) ((1 - lam / 2) * (unionLen [z, γ] : ℝ)) :=
            mul_le_mul_of_nonneg_right hc_le (SC.Proj.dpow_nonneg _ _)
    · -- Otherwise `z ∈ nodes (actT bblk T0 f st₁) ↔ z ∈ nodes (actT bblk T0 f st₀)`!
      have hzn_iff : z ∈ nodes (actT bblk T0 f st₁) ↔ z ∈ nodes (actT bblk T0 f st₀) :=
        mem_nodes_promAt_iff_of_not_dropLast (shortAt bblk T0 f) st γ z hdrop
      by_cases hzn : z ∈ nodes (actT bblk T0 f st₁)
      · have hzn0 : z ∈ nodes (actT bblk T0 f st₀) := hzn_iff.mp hzn
        rcases hreg_end with hnr | ⟨hreg_vm, hlt_vm⟩
        · -- Branch A: `isRegOf f vm = false` (last piece)
          have hact_mx : ∀ st', ((actT bblk T0 f st').sub vm |>.getD PTree.leaf).mx ≤ Blast := fun st' => by
            cases hs' : (shortAt bblk T0 f).sub vm with
            | none => unfold actT; rw [promAt_sub_none_of_none _ _ _ hs']; simp
            | some s' =>
              have hmx' := shortAt_sub_mx_le_Blast hd ε hbal W θ hmL_le hreg_lt hnr hs'
              cases ha : (actT bblk T0 f st').sub vm with
              | none => simp
              | some sa =>
                unfold actT at ha
                obtain ⟨sb, hsb, hle⟩ := promAt_sub_le_mx _ _ _ sa ha
                rw [hs'] at hsb; cases hsb; simp only [Option.getD_some]; omega
          have hz_le : z.length ≤ vm.length + Blast := by
            have happ : vm ++ z.drop (m * Lblk) = z := List.take_append_drop _ _
            obtain ⟨sa, hsa, hmem_sa⟩ := sub_mem_nodes_of_mem_nodes_append (actT bblk T0 f st₁) vm (z.drop (m * Lblk)) (happ.symm ▸ hzn)
            have hlt_sa := length_lt_mx_of_mem_nodes hmem_sa
            have hmx1 := hact_mx st₁
            rw [hsa, Option.getD_some] at hmx1
            rw [List.length_drop] at hlt_sa; omega
          have htail1 : z4C Lblk bblk T0 f st₁ ov σu σ w z =
              Q_z1 * (lC (actT bblk T0 f st₁) σu σ vm (z.drop (m * Lblk)) : ℂ) := by
            unfold z4C; rw [if_pos hzn, hsp_z4 st₁, z4expC, if_pos hvm_pre_z, if_neg (by rw [hnr]; simp), hvm_len]
          have htail0 : z4C Lblk bblk T0 f st₀ ov σu σ w z =
              Q_z0 * (lC (actT bblk T0 f st₀) σu σ vm (z.drop (m * Lblk)) : ℂ) := by
            unfold z4C; rw [if_pos hzn0, hsp_z4 st₀, z4expC, if_pos hvm_pre_z, if_neg (by rw [hnr]; simp), hvm_len]
          have hL_le : ∀ st', ‖(lC (actT bblk T0 f st') σu σ vm (z.drop (m * Lblk)) : ℂ)‖ ≤ lastMax hd ε := fun st' => by
            rw [Complex.norm_real, Real.norm_eq_abs]
            exact lC_abs_le_lastMax hd ε _ vm _ (hact_mx st') σu σ
          by_cases hvmγ : vm <+: γ
          · have hγ_le := leaf_shortAt_length_le_add_Blast hd ε hbal W θ hγ hvmγ ⟨m, by rw [hvm_len]; ring⟩ hvm_reg_prev hnr
            have hun_vm : unionLen [z, γ] ≤ vm.length + 3 * Blast := by
              have h1' := unionLen_pair_le_take_add_sub (γ := γ) hvm_pre_z
              have h2' : unionLen [vm, γ] = γ.length := by
                have hu := unionLen_pair_eq vm γ
                have hi : (routeE vm ∩ routeE γ).card = vm.length :=
                  le_antisymm (inter_card_le_left _ _) ((take_prefix_iff_le_inter vm γ le_rfl).mp (by simpa using hvmγ))
                omega
              omega
            have h1 : ‖z4C Lblk bblk T0 f st₁ ov σu σ w z‖ ≤ lastMax hd ε * dpow (d - 1) ((1 - lam / 2) * (vm.length : ℝ)) := by
              rw [htail1, norm_mul, mul_comm]; exact mul_le_mul (hL_le st₁) (hQ_norm st₁) (norm_nonneg _) (lastMax_nonneg hd ε)
            have h0 : ‖z4C Lblk bblk T0 f st₀ ov σu σ w z‖ ≤ lastMax hd ε * dpow (d - 1) ((1 - lam / 2) * (vm.length : ℝ)) := by
              rw [htail0, norm_mul, mul_comm]; exact mul_le_mul (hL_le st₀) (hQ_norm st₀) (norm_nonneg _) (lastMax_nonneg hd ε)
            have hlm_le : lastMax hd ε ≤ Cz4K hd ε h := by
              have h1' : lastMax hd ε ≤ max (CbC hd ε) (lastMax hd ε) := le_max_right _ _
              have h2' : 1 ≤ (d : ℝ) ^ Blast := one_le_pow₀ (by linarith)
              have h3' : 0 ≤ D0.reserve hd ε h := (D0.reserve_pos hd h).le
              have h4' : max (CbC hd ε) (lastMax hd ε) ≤ max (CbC hd ε) (lastMax hd ε) * (d : ℝ) ^ Blast :=
                le_mul_of_one_le_right (le_trans (CbC_nonneg hd ε) (le_max_left _ _)) h2'
              exact (h1'.trans h4').trans ((le_add_of_nonneg_right h3').trans (le_max_left _ _))
            have hc_le : 2 * lastMax hd ε * (d : ℝ) ^ (3 * Blast) ≤ CflipC hd ε h := by
              unfold CflipC
              have hnn : 0 ≤ 3 * CflipA hd ε * max (CbC hd ε) (lastMax hd ε) + CflipBC hd ε :=
                add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (CflipA_nonneg hd ε h))
                  (le_trans (CbC_nonneg hd ε) (le_max_left _ _))) (CflipBC_nonneg hd ε h)
              nlinarith [hlm_le, pow_nonneg hd0.le (3 * Blast)]
            calc ‖z4C Lblk bblk T0 f st₁ ov σu σ w z - z4C Lblk bblk T0 f st₀ ov σu σ w z‖
                ≤ 2 * lastMax hd ε * dpow (d - 1) ((1 - lam / 2) * (vm.length : ℝ)) := by
                  linarith [norm_sub_le (z4C Lblk bblk T0 f st₁ ov σu σ w z) (z4C Lblk bblk T0 f st₀ ov σu σ w z)]
              _ ≤ 2 * lastMax hd ε * ((d : ℝ) ^ (3 * Blast) * dpow (d - 1) ((1 - lam / 2) * (unionLen [z, γ] : ℝ))) :=
                  mul_le_mul_of_nonneg_left (hdp_shift hun_vm) (by linarith [lastMax_nonneg hd ε])
              _ = (2 * lastMax hd ε * (d : ℝ) ^ (3 * Blast)) * dpow (d - 1) ((1 - lam / 2) * (unionLen [z, γ] : ℝ)) := by ring
              _ ≤ CflipC hd ε h * dpow (d - 1) ((1 - lam / 2) * (unionLen [z, γ] : ℝ)) :=
                  mul_le_mul_of_nonneg_right hc_le (SC.Proj.dpow_nonneg _ _)
          · have hmn_vm : ∀ k < vm.length, ∀ s', (shortAt bblk T0 f).sub (vm.take k) = some s' → 2 ≤ s'.mn := by
              by_cases hm0 : m = 0
              · intro k hk; rw [hvm_len, hm0, zero_mul] at hk; omega
              · have hsplit_vm : vm = z.take ((m - 1) * Lblk) ++ (z.take (m * Lblk)).drop ((m - 1) * Lblk) := by
                  have h1 : z.take ((m - 1) * Lblk) = (z.take (m * Lblk)).take ((m - 1) * Lblk) := by
                    rw [List.take_take, min_eq_left (Nat.mul_le_mul_right Lblk (Nat.sub_le m 1))]
                  rw [h1, List.take_append_drop]
                have hdrop_len : ((z.take (m * Lblk)).drop ((m - 1) * Lblk)).length ≤ Lblk := by
                  rw [List.length_drop, List.length_take, min_eq_left hmL_le]
                  have : (m - 1) * Lblk + Lblk = m * Lblk := by
                    calc (m - 1) * Lblk + Lblk = (m - 1 + 1) * Lblk := by ring
                      _ = m * Lblk := by rw [Nat.sub_add_cancel (by omega)]
                  omega
                have hf_in : ∀ p, f p = true → p ∈ regRootsT0 Lblk bblk T0 := fun p hp =>
                  (Finset.mem_filter.mp (by simpa [f, stoppedFn, S] using hp : p ∈ S)).1
                rw [hsplit_vm]
                exact shortAt_mn_ge_two_strict_prefixes hL1 hb2 (hreg_lt (m - 1) (by omega)) _ hdrop_len hf_in
            have hsub_eq : (actT bblk T0 f st₁).sub vm = (actT bblk T0 f st₀).sub vm :=
              promAt_sub_eq_of_agree_below vm (shortAt bblk T0 f) st₁ st₀ hmn_vm fun δ => by
                dsimp only [st₁, st₀]
                have hne : vm ++ δ ≠ γ := fun he => hvmγ ⟨δ, he⟩
                rw [Function.update_of_ne hne, Function.update_of_ne hne]
            have hlC_eq : lC (actT bblk T0 f st₁) σu σ vm (z.drop (m * Lblk)) =
                lC (actT bblk T0 f st₀) σu σ vm (z.drop (m * Lblk)) := by
              unfold lC; rw [hsub_eq]
            rw [htail1, htail0, hlC_eq, ← sub_mul, norm_mul]
            have hun_le : unionLen [z, γ] ≤ unionLen [vm, γ] + Blast := by
              have := unionLen_pair_le_take_add_sub (γ := γ) hvm_pre_z; omega
            have hc_le : 3 * CflipA hd ε * lastMax hd ε * (d : ℝ) ^ Blast ≤ CflipC hd ε h := by
              unfold CflipC
              have h1 : lastMax hd ε ≤ max (CbC hd ε) (lastMax hd ε) := le_max_right _ _
              have h2 : (d : ℝ) ^ Blast ≤ (d : ℝ) ^ (3 * Blast) := hpow_mono (by omega)
              have h3 : 0 ≤ CflipBC hd ε + 2 * Cz4K hd ε h := by have := CflipBC_nonneg hd ε h; have := Cz4K_nonneg hd ε h; linarith
              calc 3 * CflipA hd ε * lastMax hd ε * (d : ℝ) ^ Blast
                  ≤ 3 * CflipA hd ε * max (CbC hd ε) (lastMax hd ε) * (d : ℝ) ^ (3 * Blast) :=
                    mul_le_mul (mul_le_mul_of_nonneg_left h1 (by linarith [CflipA_nonneg hd ε h])) h2
                      (pow_nonneg hd0.le _) (mul_nonneg (by linarith [CflipA_nonneg hd ε h]) (le_trans (CbC_nonneg hd ε) (le_max_left _ _)))
                _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hd0.le _)
            calc ‖Q_z1 - Q_z0‖ * ‖(lC (actT bblk T0 f st₀) σu σ vm (z.drop (m * Lblk)) : ℂ)‖
                ≤ (3 * CflipA hd ε * dpow (d - 1) ((1 - lam / 2) * (unionLen [vm, γ] : ℝ))) * lastMax hd ε :=
                  mul_le_mul hQ_flip (hL_le st₀) (norm_nonneg _) (mul_nonneg (by linarith [CflipA_nonneg hd ε h]) (SC.Proj.dpow_nonneg _ _))
              _ ≤ 3 * CflipA hd ε * lastMax hd ε * ((d : ℝ) ^ Blast * dpow (d - 1) ((1 - lam / 2) * (unionLen [z, γ] : ℝ))) := by
                  rw [mul_right_comm]; exact mul_le_mul_of_nonneg_left (hdp_shift hun_le) (mul_nonneg (by linarith [CflipA_nonneg hd ε h]) (lastMax_nonneg hd ε))
              _ = (3 * CflipA hd ε * lastMax hd ε * (d : ℝ) ^ Blast) * dpow (d - 1) ((1 - lam / 2) * (unionLen [z, γ] : ℝ)) := by ring
              _ ≤ CflipC hd ε h * dpow (d - 1) ((1 - lam / 2) * (unionLen [z, γ] : ℝ)) :=
                  mul_le_mul_of_nonneg_right hc_le (SC.Proj.dpow_nonneg _ _)
        · -- Branch B: `isRegOf f vm = true` and `z.length < m * Lblk + Lblk`
          have hsplit1 : z4C Lblk bblk T0 f st₁ ov σu σ w z =
              Q_z1 * z4bC Lblk bblk T0 f st₁ ov σu σ w vm (z.drop (m * Lblk)) := by
            unfold z4C
            rw [if_pos hzn, hsp_z4 st₁, z4expC, if_pos hvm_pre_z, if_pos hreg_vm,
              if_pos (by rw [hvm_len]; exact hlt_vm), hvm_len]
          have hsplit0 : z4C Lblk bblk T0 f st₀ ov σu σ w z =
              Q_z0 * z4bC Lblk bblk T0 f st₀ ov σu σ w vm (z.drop (m * Lblk)) := by
            unfold z4C
            rw [if_pos hzn0, hsp_z4 st₀, z4expC, if_pos hvm_pre_z, if_pos hreg_vm,
              if_pos (by rw [hvm_len]; exact hlt_vm), hvm_len]
          have hC_n1 := (z4bC_norm_and_diff_le_of_rate hd Q ε h hlam0 hlam_le h150
            T0 W θ st₁ ov σu σ hs hov hw vm (z.drop (m * Lblk)) hreg_vm (hact_le m le_rfl)
            (by rw [List.length_drop]; omega)).1
          have hC_nb := nablaQ_z4bC_le_of_rate hd Q ε h hlam0 hlam_le h150
            T0 hbal W θ st ov σu σ hs hov hw hγ vm (z.drop (m * Lblk)) hreg_vm (hact_le m le_rfl)
          dsimp only at hC_nb
          have hun_le : unionLen [z, γ] ≤ unionLen [vm, γ] + Lblk := by
            have := unionLen_pair_le_take_add_sub (γ := γ) hvm_pre_z; omega
          rw [hsplit1, hsplit0,
            show Q_z1 * z4bC Lblk bblk T0 f st₁ ov σu σ w vm (z.drop (m * Lblk)) -
              Q_z0 * z4bC Lblk bblk T0 f st₀ ov σu σ w vm (z.drop (m * Lblk)) =
              (Q_z1 - Q_z0) * z4bC Lblk bblk T0 f st₁ ov σu σ w vm (z.drop (m * Lblk)) +
              Q_z0 * (z4bC Lblk bblk T0 f st₁ ov σu σ w vm (z.drop (m * Lblk)) -
                z4bC Lblk bblk T0 f st₀ ov σu σ w vm (z.drop (m * Lblk))) by ring]
          refine (norm_add_le _ _).trans ?_
          have hT1 : ‖(Q_z1 - Q_z0) * z4bC Lblk bblk T0 f st₁ ov σu σ w vm (z.drop (m * Lblk))‖ ≤
              3 * CflipA hd ε * CbC hd ε * (d : ℝ) ^ Lblk * dpow (d - 1) ((1 - lam / 2) * (unionLen [z, γ] : ℝ)) := by
            rw [norm_mul]
            calc _ ≤ (3 * CflipA hd ε * dpow (d - 1) ((1 - lam / 2) * (unionLen [vm, γ] : ℝ))) * CbC hd ε :=
                  mul_le_mul hQ_flip hC_n1 (norm_nonneg _) (mul_nonneg (by linarith [CflipA_nonneg hd ε h]) (SC.Proj.dpow_nonneg _ _))
              _ ≤ 3 * CflipA hd ε * CbC hd ε * ((d : ℝ) ^ Lblk * dpow (d - 1) ((1 - lam / 2) * (unionLen [z, γ] : ℝ))) := by
                  rw [mul_right_comm]; exact mul_le_mul_of_nonneg_left (hdp_shift hun_le) (mul_nonneg (by linarith [CflipA_nonneg hd ε h]) (CbC_nonneg hd ε))
              _ = _ := by ring
          have hT2 : ‖Q_z0 * (z4bC Lblk bblk T0 f st₁ ov σu σ w vm (z.drop (m * Lblk)) -
                z4bC Lblk bblk T0 f st₀ ov σu σ w vm (z.drop (m * Lblk)))‖ ≤
              CflipBC hd ε * (d : ℝ) ^ Lblk * dpow (d - 1) ((1 - lam / 2) * (unionLen [z, γ] : ℝ)) := by
            by_cases hvmγ : vm <+: γ
            · rw [norm_mul]
              have hadd : vm.length + (γ.length - vm.length) = unionLen [vm, γ] := by
                have hu := unionLen_pair_eq vm γ
                have hi : (routeE vm ∩ routeE γ).card = vm.length :=
                  le_antisymm (inter_card_le_left _ _) ((take_prefix_iff_le_inter vm γ le_rfl).mp (by simpa using hvmγ))
                have hle := hvmγ.length_le; omega
              calc _ ≤ dpow (d - 1) ((1 - lam / 2) * (vm.length : ℝ)) *
                    (CflipBC hd ε * dpow (d - 1) ((1 - lam / 2) * ((γ.length - vm.length : ℕ) : ℝ))) :=
                    mul_le_mul (hQ_norm st₀) (hC_nb.2 hvmγ).1 (norm_nonneg _) (SC.Proj.dpow_nonneg _ _)
                _ = CflipBC hd ε * dpow (d - 1) ((1 - lam / 2) * (unionLen [vm, γ] : ℝ)) := by
                    rw [← mul_assoc, mul_comm (dpow _ _) (CflipBC hd ε), mul_assoc, ← dpow_add_eq, ← hadd]
                    congr 2; push_cast; ring
                _ ≤ CflipBC hd ε * ((d : ℝ) ^ Lblk * dpow (d - 1) ((1 - lam / 2) * (unionLen [z, γ] : ℝ))) :=
                    mul_le_mul_of_nonneg_left (hdp_shift hun_le) (CflipBC_nonneg hd ε h)
                _ = _ := by ring
            · rw [(hC_nb.1 hvmγ).1, sub_self, mul_zero, norm_zero]
              exact mul_nonneg (mul_nonneg (CflipBC_nonneg hd ε h) (pow_nonneg hd0.le _)) (SC.Proj.dpow_nonneg _ _)
          have hpow_le : (d : ℝ) ^ Lblk ≤ (d : ℝ) ^ (3 * Blast) := hpow_mono (by omega)
          have hcb_le : CbC hd ε ≤ max (CbC hd ε) (lastMax hd ε) := le_max_left _ _
          have hc_le : (3 * CflipA hd ε * CbC hd ε + CflipBC hd ε) * (d : ℝ) ^ Lblk ≤ CflipC hd ε h := by
            unfold CflipC
            have h1 : 3 * CflipA hd ε * CbC hd ε + CflipBC hd ε ≤
                3 * CflipA hd ε * max (CbC hd ε) (lastMax hd ε) + CflipBC hd ε + 2 * Cz4K hd ε h := by
              have := CflipA_nonneg hd ε h; have := Cz4K_nonneg hd ε h; nlinarith [hcb_le]
            have hnn : 0 ≤ 3 * CflipA hd ε * CbC hd ε + CflipBC hd ε :=
              add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (CflipA_nonneg hd ε h)) (CbC_nonneg hd ε))
                (CflipBC_nonneg hd ε h)
            exact mul_le_mul h1 hpow_le (pow_nonneg hd0.le _) (by linarith)
          calc _ ≤ (3 * CflipA hd ε * CbC hd ε + CflipBC hd ε) * (d : ℝ) ^ Lblk *
                dpow (d - 1) ((1 - lam / 2) * (unionLen [z, γ] : ℝ)) := by linarith [add_le_add hT1 hT2]
            _ ≤ CflipC hd ε h * dpow (d - 1) ((1 - lam / 2) * (unionLen [z, γ] : ℝ)) :=
                mul_le_mul_of_nonneg_right hc_le (SC.Proj.dpow_nonneg _ _)
      · have hzn0 : z ∉ nodes (actT bblk T0 f st₀) := fun h0 => hzn (hzn_iff.mpr h0)
        unfold z4C; rw [if_neg hzn, if_neg hzn0, sub_self, norm_zero]
        exact mul_nonneg hCf_nn (SC.Proj.dpow_nonneg _ _)

/-- **Route-level first leaf-flip bound for `k3C`** for ANY `γ ∈ leaves T0` (obtained as the
`W = 0, θ = 1` corollary of `nablaQ_z4C_flip_le_of_rate`, with zero duplicate code!). -/
theorem nablaQ_k3C_flip_le_of_rate {lam : ℝ} (hlam0 : 0 < lam) (hlam_le : lam ≤ dec)
    (h150 : 150 * s₀ ≤ lam * Real.log d)
    (T0 : PTree (d - 1)) (hbal : Balanced 4 T0)
    (st : Pos (d - 1) → Bool) (ov : Option (Pos (d - 1) × ℝ)) (σu : Bool) (σ : Pos (d - 1) → Bool)
    (hov : OvOK Lblk bblk T0 (fun _ => false) ov)
    (hk3C_le : ∀ st' z', |k3C Lblk (promAt T0 st') (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ z'| ≤
      D0.reserve hd ε h * dpow (d - 1) (ConcreteCA1.L.alphaK5T d s₀ * (z'.length : ℝ)))
    {γ : Pos (d - 1)} (hγ : γ ∈ leaves T0) (z : Pos (d - 1)) :
    let st₁ := Function.update st γ true
    let st₀ := Function.update st γ false
    ‖(k3C Lblk (promAt T0 st₁) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ z : ℂ) -
      (k3C Lblk (promAt T0 st₀) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ z : ℂ)‖ ≤
      CflipC hd ε h * dpow (d - 1) ((1 - lam / 2) * (unionLen [z, γ] : ℝ)) := by
  dsimp only
  let W0 : Pos (d - 1) → ℝ := fun _ => 0
  let θ0 : Pos (d - 1) → ℝ := fun _ => 1
  have hS0 : stopSet Lblk bblk T0 W0 θ0 = ∅ := by
    ext u; simp [stopSet, W0, θ0]
  have hf0 : stoppedFn Lblk bblk T0 W0 θ0 = fun _ => false := by
    funext u; simp [stoppedFn, hS0]
  have hshort0 : shortAt bblk T0 (stoppedFn Lblk bblk T0 W0 θ0) = T0 := by
    rw [hf0]; exact shortAt_eq_self_of_all_false T0 _ (fun _ => rfl)
  have hs0 : ∀ v, isRegOf Lblk bblk T0 (stoppedFn Lblk bblk T0 W0 θ0) v = true →
      P8.energy dec (stopSet Lblk bblk T0 W0 θ0) v ≤ 2 := fun v _ => by
    rw [hS0]; simp [P8.energy]
  have hov0 : OvOK Lblk bblk T0 (stoppedFn Lblk bblk T0 W0 θ0) ov := hf0.symm ▸ hov
  have hw1 : (1 : ℂ) ∈ dom L₀ := by
    refine (P8.dom_tube hd Q ε h).2 ⟨1, zero_le_one, le_rfl, ?_⟩
    simp only [Complex.ofReal_one, sub_self, norm_zero]
    exact (D0.tube_pos hd ε h).le
  have hEq : ∀ st', z4C Lblk bblk T0 (stoppedFn Lblk bblk T0 W0 θ0) st' ov σu σ (1 : ℂ) z =
      (k3C Lblk (promAt T0 st') (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ z : ℂ) := fun st' => by
    have hdiff := (z4C_norm_and_diff_le_of_rate hd Q ε h hlam0 hlam_le h150
      T0 hbal W0 θ0 st' ov σu σ hs0 hov0 (hk3C_le st') hw1 z).2
    rw [hS0, Finset.sum_empty, mul_zero] at hdiff
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hdiff)
  rw [← hEq (Function.update st γ true), ← hEq (Function.update st γ false)]
  exact nablaQ_z4C_flip_le_of_rate hd Q ε h hlam0 hlam_le h150
    T0 hbal W0 θ0 st ov σu σ hs0 hov0 hw1 (hshort0.symm ▸ hγ) z

set_option maxHeartbeats 3100000 in
/-- **Route-level mixed second difference for `z4C - k3C`** on ALL of `dom L₀`, for ANY
`γ ∈ leaves (shortAt bblk T0 f)` with `∀ y ∈ S, ¬ y <+: γ` (in particular any
`γ ∈ leaves (shortAt bblk T0 f) ∩ leaves T0`). -/
theorem nablaQ_z4C_mixed_le_of_rate {lam : ℝ} (hlam0 : 0 < lam) (hlam_le : lam ≤ dec)
    (h150 : 150 * s₀ ≤ lam * Real.log d)
    (T0 : PTree (d - 1)) (hbal : Balanced 4 T0)
    (W θ : Pos (d - 1) → ℝ) (st : Pos (d - 1) → Bool)
    (ov : Option (Pos (d - 1) × ℝ)) (σu : Bool) (σ : Pos (d - 1) → Bool)
    (hs : ∀ v, isRegOf Lblk bblk T0 (stoppedFn Lblk bblk T0 W θ) v = true →
      P8.energy dec (stopSet Lblk bblk T0 W θ) v ≤ 2)
    (hov : OvOK Lblk bblk T0 (stoppedFn Lblk bblk T0 W θ) ov)
    (hk3C_le : ∀ st' z', |k3C Lblk (promAt T0 st') (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ z'| ≤
      D0.reserve hd ε h * dpow (d - 1) (ConcreteCA1.L.alphaK5T d s₀ * (z'.length : ℝ)))
    {w : ℂ} (hw : w ∈ dom L₀)
    {γ : Pos (d - 1)} (hγ : γ ∈ leaves (shortAt bblk T0 (stoppedFn Lblk bblk T0 W θ)))
    (hγT0 : γ ∈ leaves T0)
    (hno_γ : ∀ y ∈ stopSet Lblk bblk T0 W θ, ¬ y <+: γ)
    (z : Pos (d - 1)) :
    let f := stoppedFn Lblk bblk T0 W θ
    let S := stopSet Lblk bblk T0 W θ
    let st₁ := Function.update st γ true
    let st₀ := Function.update st γ false
    ‖(z4C Lblk bblk T0 f st₁ ov σu σ w z - z4C Lblk bblk T0 f st₀ ov σu σ w z) -
      ((k3C Lblk (promAt T0 st₁) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ z : ℂ) -
        (k3C Lblk (promAt T0 st₀) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ z : ℂ))‖ ≤
      CmixC hd ε h * ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [z, γ, y] : ℝ)) := by
  classical
  dsimp only
  set f := stoppedFn Lblk bblk T0 W θ
  set S := stopSet Lblk bblk T0 W θ
  set st₁ := Function.update st γ true
  set st₀ := Function.update st γ false
  have hd' : 2 ≤ d - 1 + 1 := by omega
  have hcast : d - 1 + 1 = d := by omega
  have hcastR : ((d - 1 + 1 : ℕ) : ℝ) = (d : ℝ) := by exact_mod_cast hcast
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hL8 : 8 ≤ Lblk := le_max_left 8 _
  have hL1 : 1 ≤ Lblk := by omega
  have hb2 : 2 ≤ bblk := (ConcreteCA1.L.blocks_pos d s₀).2
  have hBlast_eq : Blast = 4 * (Lblk + bblk + 1) := rfl
  have hlam1 : lam ≤ 1 := hlam_le.trans (by
    have hb := beta_le_tiny_log hd ε h
    have hlog := ConcreteCA1.L.log_pos_of_two_le hd
    unfold D8.decay; change D0.beta hd ε / (4 * Real.log d) ≤ 1
    rw [div_le_one (by positivity)]; linarith)
  have hCm_nn : 0 ≤ CmixC hd ε h := CmixC_nonneg hd ε h
  have hSum_nn : 0 ≤ ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [z, γ, y] : ℝ)) :=
    sum_nonneg fun _ _ => SC.Proj.dpow_nonneg _ _
  have hdp_shift : ∀ {a b k : ℕ}, a ≤ b + k →
      dpow (d - 1) ((1 - lam) * (b : ℝ)) ≤ (d : ℝ) ^ k * dpow (d - 1) ((1 - lam) * (a : ℝ)) := by
    intro a b k hab
    unfold dpow; rw [hcastR, ← Real.rpow_natCast (d : ℝ) k, ← Real.rpow_add hd0]
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    have h1 : (a : ℝ) ≤ (b : ℝ) + (k : ℝ) := by exact_mod_cast hab
    nlinarith only [h1, hlam0, hlam1]
  have hpow_mono : ∀ {a b : ℕ}, a ≤ b → (d : ℝ) ^ a ≤ (d : ℝ) ^ b := fun hab =>
    pow_le_pow_right₀ (by linarith) hab
  -- `hov` transfers from `f` to `fun _ => false` since `isRegOf f v = true → isRegOf (fun _ => false) v = true`:
  have hov0 : OvOK Lblk bblk T0 (fun _ => false) ov := fun a' pa' heq => by
    obtain ⟨hpa, m', hm', hlen, hreg'⟩ := hov a' pa' heq
    refine ⟨hpa, m', hm', hlen, fun k hk => ?_⟩
    have h1 := hreg' k hk
    have hno_u : ∀ u, u <+: a'.take (k * Lblk) → f u = false := fun u hu => by
      by_contra hfu
      have hfu_t : f u = true := Bool.eq_true_of_not_eq_false hfu
      have h0 := isRegOf_no_prefix_stopped h1 u (Finset.mem_filter.mp (by simpa [f, stoppedFn, S] using hfu_t : u ∈ S)).1 hu
      rw [hfu_t] at h0; exact Bool.noConfusion h0
    rw [← isRegOf_eq_of_no_stopped T0 f hno_u]; exact h1
  -- **Shortcut 1**: if `∃ y0 ∈ S, y0 <+: z`, then `unionLen [z, γ, y0] = unionLen [z, γ]`, so
  -- triangle inequality on `nablaQ_z4C_flip_le_of_rate` + `nablaQ_k3C_flip_le_of_rate` closes immediately!
  by_cases hstop_z : ∃ y ∈ S, y <+: z
  · obtain ⟨y0, hy0_S, hy0_pre⟩ := hstop_z
    have hun_eq : unionLen [z, γ, y0] = unionLen [z, γ] :=
      unionLen_triple_eq_pair_of_prefix (Or.inl hy0_pre)
    have hfl1 := nablaQ_z4C_flip_le_of_rate hd Q ε h hlam0 hlam_le h150 T0 hbal W θ st ov σu σ hs hov hw hγ z
    have hfl2 := nablaQ_k3C_flip_le_of_rate hd Q ε h hlam0 hlam_le h150 T0 hbal st ov σu σ hov0 hk3C_le hγT0 z
    have hdp_le : dpow (d - 1) ((1 - lam / 2) * (unionLen [z, γ] : ℝ)) ≤
        dpow (d - 1) ((1 - lam) * (unionLen [z, γ, y0] : ℝ)) := by
      rw [hun_eq]; exact dpow_mono_le hd' (by nlinarith only [hlam0, Nat.cast_nonneg (α := ℝ) (unionLen [z, γ])])
    have h2cf_le : 2 * CflipC hd ε h ≤ CmixC hd ε h := by
      unfold CmixC
      have h1 : 1 ≤ (d : ℝ) ^ (3 * Blast) := one_le_pow₀ (by linarith)
      have hmax_nn : 0 ≤ max (CbC hd ε) (lastMax hd ε) := le_trans (CbC_nonneg hd ε) (le_max_left _ _)
      have hnn : 0 ≤ CmixQ hd ε * max (CbC hd ε) (lastMax hd ε) + CmixBC hd ε +
          3 * CflipA hd ε * CbCDiff hd ε + (6912 * s₀) * CflipBC hd ε + 2 * Cz4K hd ε h :=
        add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (CmixQ_nonneg hd ε h) hmax_nn)
          (CmixBC_nonneg hd ε h)) (mul_nonneg (mul_nonneg (by norm_num) (CflipA_nonneg hd ε h)) (CbCDiff_nonneg hd ε h)))
          (mul_nonneg (mul_nonneg (by norm_num) (D0.small_pos hd h).le) (CflipBC_nonneg hd ε h)))
          (mul_nonneg (by norm_num) (Cz4K_nonneg hd ε h))
      nlinarith [CflipC_nonneg hd ε h, h1, hnn]
    calc _ ≤ CflipC hd ε h * dpow (d - 1) ((1 - lam / 2) * (unionLen [z, γ] : ℝ)) +
          CflipC hd ε h * dpow (d - 1) ((1 - lam / 2) * (unionLen [z, γ] : ℝ)) :=
          (norm_sub_le _ _).trans (add_le_add hfl1 hfl2)
      _ = 2 * CflipC hd ε h * dpow (d - 1) ((1 - lam / 2) * (unionLen [z, γ] : ℝ)) := by ring
      _ ≤ CmixC hd ε h * dpow (d - 1) ((1 - lam) * (unionLen [z, γ, y0] : ℝ)) :=
          mul_le_mul h2cf_le hdp_le (SC.Proj.dpow_nonneg _ _) hCm_nn
      _ ≤ CmixC hd ε h * ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [z, γ, y] : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (f := fun y => dpow (d - 1) ((1 - lam) * (unionLen [z, γ, y] : ℝ)))
              (fun _ _ => SC.Proj.dpow_nonneg _ _) hy0_S) hCm_nn
  · -- **Shortcut 2**: if `γ ≠ [] ∧ γ.dropLast <+: z`, then `unionLen [z, γ, y] ≤ unionLen [z, y] + 1`,
    -- so triangle inequality on `z4C_norm_and_diff_le_of_rate` at `st₁` and `st₀` closes directly!
    by_cases hdrop : γ ≠ [] ∧ γ.dropLast <+: z
    · have hz1 := (z4C_norm_and_diff_le_of_rate hd Q ε h hlam0 hlam_le h150
        T0 hbal W θ st₁ ov σu σ hs hov (hk3C_le st₁) hw z).2
      have hz0 := (z4C_norm_and_diff_le_of_rate hd Q ε h hlam0 hlam_le h150
        T0 hbal W θ st₀ ov σu σ hs hov (hk3C_le st₀) hw z).2
      rw [show (z4C Lblk bblk T0 f st₁ ov σu σ w z - z4C Lblk bblk T0 f st₀ ov σu σ w z) -
          ((k3C Lblk (promAt T0 st₁) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ z : ℂ) -
            (k3C Lblk (promAt T0 st₀) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ z : ℂ)) =
          (z4C Lblk bblk T0 f st₁ ov σu σ w z - (k3C Lblk (promAt T0 st₁) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ z : ℂ)) -
          (z4C Lblk bblk T0 f st₀ ov σu σ w z - (k3C Lblk (promAt T0 st₀) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ z : ℂ)) by ring]
      have hsum_sh : ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [z, y] : ℝ)) ≤
          (d : ℝ) ^ 1 * ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [z, γ, y] : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun y _ => hdp_shift ?_
        have h1 := (unionLen_triple_le_add_of_dropLast_prefix (γ := y) hdrop.1 hdrop.2 (List.prefix_refl γ)).2
        have heq : unionLen [z, γ, y] = unionLen [z, y, γ] := by
          simp only [unionLen, List.foldr_cons, List.foldr_nil, Finset.union_empty]
          congr 1; rw [Finset.union_comm (routeE γ) (routeE y)]
        rw [heq]; exact h1
      have hc_le : 2 * Cz4K hd ε h * (d : ℝ) ^ 1 ≤ CmixC hd ε h := by
        unfold CmixC
        have h1 : (d : ℝ) ^ 1 ≤ (d : ℝ) ^ (3 * Blast) := hpow_mono (by omega)
        have hmax_nn : 0 ≤ max (CbC hd ε) (lastMax hd ε) := le_trans (CbC_nonneg hd ε) (le_max_left _ _)
        have hnn : 0 ≤ CmixQ hd ε * max (CbC hd ε) (lastMax hd ε) + CmixBC hd ε +
            3 * CflipA hd ε * CbCDiff hd ε + (6912 * s₀) * CflipBC hd ε + 2 * CflipC hd ε h :=
          add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (CmixQ_nonneg hd ε h) hmax_nn)
            (CmixBC_nonneg hd ε h)) (mul_nonneg (mul_nonneg (by norm_num) (CflipA_nonneg hd ε h)) (CbCDiff_nonneg hd ε h)))
            (mul_nonneg (mul_nonneg (by norm_num) (D0.small_pos hd h).le) (CflipBC_nonneg hd ε h)))
            (mul_nonneg (by norm_num) (CflipC_nonneg hd ε h))
        calc 2 * Cz4K hd ε h * (d : ℝ) ^ 1
            ≤ 2 * Cz4K hd ε h * (d : ℝ) ^ (3 * Blast) :=
              mul_le_mul_of_nonneg_left h1 (mul_nonneg (by norm_num) (Cz4K_nonneg hd ε h))
          _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hd0.le _)
      calc _ ≤ 2 * Cz4K hd ε h * ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [z, y] : ℝ)) := by
            linarith [(norm_sub_le _ _).trans (add_le_add hz1 hz0)]
        _ ≤ 2 * Cz4K hd ε h * ((d : ℝ) ^ 1 * ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [z, γ, y] : ℝ))) :=
            mul_le_mul_of_nonneg_left hsum_sh (mul_nonneg (by norm_num) (Cz4K_nonneg hd ε h))
        _ = (2 * Cz4K hd ε h * (d : ℝ) ^ 1) * ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [z, γ, y] : ℝ)) := by ring
        _ ≤ CmixC hd ε h * ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [z, γ, y] : ℝ)) :=
            mul_le_mul_of_nonneg_right hc_le hSum_nn
    · -- **Main case**: `∀ y ∈ S, ¬ y <+: z` AND `¬ (γ ≠ [] ∧ γ.dropLast <+: z)`!
      -- All FOUR outer `nodes` guards are synchronized!
      push Not at hstop_z
      have hno_z : ∀ u, u <+: z → f u = false := fun u hu => by
        by_contra hfu; exact hstop_z u (by simpa [f, stoppedFn, S] using Bool.eq_true_of_not_eq_false hfu) hu
      have hzn_10 : z ∈ nodes (actT bblk T0 f st₁) ↔ z ∈ nodes (actT bblk T0 f st₀) :=
        mem_nodes_promAt_iff_of_not_dropLast (shortAt bblk T0 f) st γ z hdrop
      have hzn_a1 : z ∈ nodes (actT bblk T0 f st₁) ↔ z ∈ nodes (promAt T0 st₁) :=
        mem_nodes_actT_iff_of_no_stopped (by omega : 1 ≤ bblk) T0 f st₁ z hno_z
      have hzn_a0 : z ∈ nodes (actT bblk T0 f st₀) ↔ z ∈ nodes (promAt T0 st₀) :=
        mem_nodes_actT_iff_of_no_stopped (by omega : 1 ≤ bblk) T0 f st₀ z hno_z
      by_cases hzn : z ∈ nodes (actT bblk T0 f st₁)
      · have hzn0 : z ∈ nodes (actT bblk T0 f st₀) := hzn_10.mp hzn
        have hzn_p1 : z ∈ nodes (promAt T0 st₁) := hzn_a1.mp hzn
        have hzn_p0 : z ∈ nodes (promAt T0 st₀) := hzn_a0.mp hzn0
        set mMax := z.length / Lblk
        set m := if hex : ∃ k ≤ mMax, isRegOf Lblk bblk T0 f (z.take (k * Lblk)) = false
                 then Nat.find hex else mMax
        have hm_le : m ≤ mMax := by dsimp only [m]; split_ifs with hex; exact (Nat.find_spec hex).1; exact le_rfl
        have hmL_le : m * Lblk ≤ z.length := (Nat.le_div_iff_mul_le (by omega : 0 < Lblk)).mp hm_le
        have hm_le_mL : m ≤ m * Lblk := Nat.le_mul_of_pos_right m (by omega)
        have hreg_lt : ∀ k < m, isRegOf Lblk bblk T0 f (z.take (k * Lblk)) = true := by
          intro k hk; dsimp only [m] at hk
          by_cases hex : ∃ k' ≤ mMax, isRegOf Lblk bblk T0 f (z.take (k' * Lblk)) = false
          · rw [dif_pos hex] at hk
            have hne := Nat.find_min hex hk; push Not at hne
            exact Bool.eq_true_of_not_eq_false (hne (hk.le.trans (Nat.find_spec hex).1))
          · rw [dif_neg hex] at hk; push Not at hex
            exact Bool.eq_true_of_not_eq_false (hex k hk.le)
        have hreg_eq_0 : ∀ k ≤ m, isRegOf Lblk bblk T0 (fun _ => false) (z.take (k * Lblk)) =
            isRegOf Lblk bblk T0 f (z.take (k * Lblk)) := fun k _ =>
          (isRegOf_eq_of_no_stopped T0 f (fun u hu => hno_z u (hu.trans (List.take_prefix _ _)))).symm
        have hreg_end : isRegOf Lblk bblk T0 f (z.take (m * Lblk)) = false ∨
            (isRegOf Lblk bblk T0 f (z.take (m * Lblk)) = true ∧ z.length < m * Lblk + Lblk) := by
          dsimp only [m]
          by_cases hex : ∃ k ≤ mMax, isRegOf Lblk bblk T0 f (z.take (k * Lblk)) = false
          · rw [dif_pos hex]; exact Or.inl (Nat.find_spec hex).2
          · rw [dif_neg hex]; push Not at hex
            refine Or.inr ⟨Bool.eq_true_of_not_eq_false (hex mMax le_rfl), ?_⟩
            have := Nat.lt_div_mul_add (a := z.length) (b := Lblk) (by omega)
            dsimp only [mMax]; omega
        set vm : Pos (d - 1) := z.take (m * Lblk)
        have hvm_len : vm.length = m * Lblk := by rw [List.length_take, min_eq_left hmL_le]
        have hvm_pre_z : vm <+: z := List.take_prefix _ _
        have hvm_reg_prev : ∀ k < vm.length / Lblk, isRegOf Lblk bblk T0 f (vm.take (k * Lblk)) = true := by
          intro k hk
          rw [hvm_len, Nat.mul_div_cancel _ (by omega)] at hk
          have htk : vm.take (k * Lblk) = z.take (k * Lblk) := by
            dsimp only [vm]; rw [List.take_take, min_eq_left (Nat.mul_le_mul_right Lblk hk.le)]
          rw [htk]; exact hreg_lt k hk
        by_cases hov_hit : ∃ k < m, ov.map Prod.fst = some (z.take ((k + 1) * Lblk))
        · set k0 := Nat.find hov_hit
          have hk0_lt : k0 < m := (Nat.find_spec hov_hit).1
          have hk0_ov : ov.map Prod.fst = some (z.take ((k0 + 1) * Lblk)) := (Nat.find_spec hov_hit).2
          have hnoov_k0 : ∀ k < k0, ov.map Prod.fst ≠ some (z.take ((k + 1) * Lblk)) := fun k hk h' =>
            Nat.find_min hov_hit hk ⟨hk.trans hk0_lt, h'⟩
          have hk01_le : (k0 + 1) * Lblk ≤ z.length := (Nat.mul_le_mul_right Lblk hk0_lt).trans hmL_le
          have hk0_le_z : k0 * Lblk ≤ z.length := (Nat.mul_le_mul_right Lblk hk0_lt.le).trans hmL_le
          have hk0_le_k0L : k0 ≤ k0 * Lblk := Nat.le_mul_of_pos_right k0 (by omega)
          have hlen_k0 : (z.take (k0 * Lblk)).length = k0 * Lblk := by rw [List.length_take, min_eq_left hk0_le_z]
          obtain ⟨f', hf'⟩ : ∃ f', z.length + 1 - k0 = f' + 1 := ⟨z.length + 1 - k0 - 1, by omega⟩
          have hz_zero : ∀ st', z4expC Lblk bblk T0 f st' ov σu σ w (z.length + 1) [] z = 0 := fun st' => by
            have hsp := z4expC_split_regular hd ε T0 f st' ov σu σ w z k0 (z.length + 1) 0
              (Nat.zero_le _) hk0_le_z (by omega) (fun k _ hk => hreg_lt k (hk.trans hk0_lt))
              (fun k _ hk => hnoov_k0 k hk)
            simp only [zero_mul, List.take_zero, Nat.sub_zero] at hsp; rw [hsp, hf', z4expC,
              if_pos (List.take_prefix _ _), if_pos (hreg_lt k0 hk0_lt),
              if_neg (by rw [hlen_k0, show k0 * Lblk + Lblk = (k0 + 1) * Lblk by ring]; omega),
              hlen_k0, show k0 * Lblk + Lblk = (k0 + 1) * Lblk by ring, if_pos hk0_ov, mul_zero]
          have hk_zero : ∀ st', expC Lblk (promAt T0 st') (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ (z.length + 1) [] z = 0 := fun st' => by
            have hsp := expC_split_regular hd ε (promAt T0 st') (isRegOf Lblk bblk T0 (fun _ => false))
              ov σu σ z k0 (z.length + 1) 0 (Nat.zero_le _) hk0_le_z (by omega)
              (fun k _ hk => by rw [hreg_eq_0 k (hk.trans hk0_lt).le]; exact hreg_lt k (hk.trans hk0_lt))
              (fun k _ hk => hnoov_k0 k hk)
            simp only [zero_mul, List.take_zero, Nat.sub_zero] at hsp; rw [hsp, hf', expC,
              if_pos (List.take_prefix _ _), if_pos (by rw [hreg_eq_0 k0 hk0_lt.le]; exact hreg_lt k0 hk0_lt),
              if_neg (by rw [hlen_k0, show k0 * Lblk + Lblk = (k0 + 1) * Lblk by ring]; omega),
              hlen_k0, show k0 * Lblk + Lblk = (k0 + 1) * Lblk by ring, if_pos hk0_ov, mul_zero]
          unfold z4C k3C
          rw [if_pos hzn, if_pos hzn0, if_pos hzn_p1, if_pos hzn_p0,
            hz_zero st₁, hz_zero st₀, hk_zero st₁, hk_zero st₀]
          simp only [Complex.ofReal_zero, sub_self, norm_zero]
          exact mul_nonneg hCm_nn hSum_nn
        · push Not at hov_hit
          have hact_le : ∀ k ≤ m, P8.Active ov (z.take (k * Lblk)) := by
            intro k hk a' pa' heq hpre
            obtain ⟨_, ⟨m', hm'1, ha'len, _⟩⟩ := hov a' pa' heq
            have hkl : (z.take (k * Lblk)).length = k * Lblk := by rw [List.length_take, min_eq_left (by nlinarith)]
            have hle := hpre.length_le; rw [ha'len, hkl] at hle
            have hm'_le : m' ≤ k := Nat.le_of_mul_le_mul_right (by omega : m' * Lblk ≤ k * Lblk) (by omega)
            apply hov_hit (m' - 1) (by omega)
            rw [heq, Option.map_some, show m' - 1 + 1 = m' by omega]; congr 1
            have hpre_z : a' <+: z := hpre.trans (List.take_prefix _ _)
            have e := List.prefix_iff_eq_take.mp hpre_z; rw [ha'len] at e; exact e
          set Q_z1 : ℂ := ∏ k ∈ range m, z4bA Lblk bblk T0 f st₁ ov σu σ w (z.take (k * Lblk)) ((z.take ((k + 1) * Lblk)).drop (k * Lblk))
          set Q_z0 : ℂ := ∏ k ∈ range m, z4bA Lblk bblk T0 f st₀ ov σu σ w (z.take (k * Lblk)) ((z.take ((k + 1) * Lblk)).drop (k * Lblk))
          set Q_k1 : ℂ := ∏ k ∈ range m, (bA Lblk (promAt T0 st₁) ov σu σ (z.take (k * Lblk)) ((z.take ((k + 1) * Lblk)).drop (k * Lblk)) : ℂ)
          set Q_k0 : ℂ := ∏ k ∈ range m, (bA Lblk (promAt T0 st₀) ov σu σ (z.take (k * Lblk)) ((z.take ((k + 1) * Lblk)).drop (k * Lblk)) : ℂ)
          have hQ_chain := nablaQ_z4Q_prod_le_of_rate hd Q ε h hlam0 hlam_le h150
            T0 hbal W θ st ov σu σ hs hov hw hγ z m hmL_le hreg_lt (fun k hk => hact_le k hk.le)
          dsimp only at hQ_chain
          obtain ⟨fm, hfm⟩ : ∃ fm, z.length + 1 - m = fm + 1 := ⟨z.length + 1 - m - 1, by omega⟩
          have hsp_z4_1 : z4C Lblk bblk T0 f st₁ ov σu σ w z =
              Q_z1 * z4expC Lblk bblk T0 f st₁ ov σu σ w (fm + 1) vm z := by
            unfold z4C; rw [if_pos hzn]
            have h1 := z4expC_split_regular hd ε T0 f st₁ ov σu σ w z m (z.length + 1) 0
              (Nat.zero_le _) hmL_le (by omega) (fun k _ hk => hreg_lt k hk) (fun k _ hk => hov_hit k hk)
            simpa [Nat.Ico_zero_eq_range, vm, hfm, Q_z1] using h1
          have hsp_z4_0 : z4C Lblk bblk T0 f st₀ ov σu σ w z =
              Q_z0 * z4expC Lblk bblk T0 f st₀ ov σu σ w (fm + 1) vm z := by
            unfold z4C; rw [if_pos hzn0]
            have h1 := z4expC_split_regular hd ε T0 f st₀ ov σu σ w z m (z.length + 1) 0
              (Nat.zero_le _) hmL_le (by omega) (fun k _ hk => hreg_lt k hk) (fun k _ hk => hov_hit k hk)
            simpa [Nat.Ico_zero_eq_range, vm, hfm, Q_z0] using h1
          have hsp_k3_1 : (k3C Lblk (promAt T0 st₁) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ z : ℂ) =
              Q_k1 * (expC Lblk (promAt T0 st₁) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ (fm + 1) vm z : ℂ) := by
            unfold k3C; rw [if_pos hzn_p1]
            have h1 := expC_split_regular hd ε (promAt T0 st₁) (isRegOf Lblk bblk T0 (fun _ => false))
              ov σu σ z m (z.length + 1) 0 (Nat.zero_le _) hmL_le (by omega)
              (fun k _ hk => by rw [hreg_eq_0 k hk.le]; exact hreg_lt k hk) (fun k _ hk => hov_hit k hk)
            simp only [zero_mul, List.take_zero, Nat.sub_zero, Nat.Ico_zero_eq_range, hfm] at h1
            rw [h1, Complex.ofReal_mul, Complex.ofReal_prod]
          have hsp_k3_0 : (k3C Lblk (promAt T0 st₀) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ z : ℂ) =
              Q_k0 * (expC Lblk (promAt T0 st₀) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ (fm + 1) vm z : ℂ) := by
            unfold k3C; rw [if_pos hzn_p0]
            have h1 := expC_split_regular hd ε (promAt T0 st₀) (isRegOf Lblk bblk T0 (fun _ => false))
              ov σu σ z m (z.length + 1) 0 (Nat.zero_le _) hmL_le (by omega)
              (fun k _ hk => by rw [hreg_eq_0 k hk.le]; exact hreg_lt k hk) (fun k _ hk => hov_hit k hk)
            simp only [zero_mul, List.take_zero, Nat.sub_zero, Nat.Ico_zero_eq_range, hfm] at h1
            rw [h1, Complex.ofReal_mul, Complex.ofReal_prod]
          rcases hreg_end with hnr | ⟨hreg_vm, hlt_vm⟩
          · -- **Branch A (`isRegOf f vm = false`, `∀ y ∈ S, ¬ y <+: z`)**
            have hnr0 : isRegOf Lblk bblk T0 (fun _ => false) vm = false := by
              rw [hreg_eq_0 m le_rfl]; exact hnr
            by_cases hvmγ : vm <+: γ
            · have hγ_le := leaf_shortAt_length_le_add_Blast hd ε hbal W θ hγ hvmγ ⟨m, by rw [hvm_len]; ring⟩ hvm_reg_prev hnr
              have hz1 := (z4C_norm_and_diff_le_of_rate hd Q ε h hlam0 hlam_le h150
                T0 hbal W θ st₁ ov σu σ hs hov (hk3C_le st₁) hw z).2
              have hz0 := (z4C_norm_and_diff_le_of_rate hd Q ε h hlam0 hlam_le h150
                T0 hbal W θ st₀ ov σu σ hs hov (hk3C_le st₀) hw z).2
              rw [show (z4C Lblk bblk T0 f st₁ ov σu σ w z - z4C Lblk bblk T0 f st₀ ov σu σ w z) -
                  ((k3C Lblk (promAt T0 st₁) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ z : ℂ) -
                    (k3C Lblk (promAt T0 st₀) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ z : ℂ)) =
                  (z4C Lblk bblk T0 f st₁ ov σu σ w z - (k3C Lblk (promAt T0 st₁) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ z : ℂ)) -
                  (z4C Lblk bblk T0 f st₀ ov σu σ w z - (k3C Lblk (promAt T0 st₀) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ z : ℂ)) by ring]
              have hsum_sh : ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [z, y] : ℝ)) ≤
                  (d : ℝ) ^ (2 * Blast) * ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [z, γ, y] : ℝ)) := by
                rw [Finset.mul_sum]
                refine Finset.sum_le_sum fun y _ => hdp_shift ?_
                have h1 := unionLen_triple_le_pair_add_sub (y := y) hvm_pre_z hvmγ
                omega
              have hc_le : 2 * Cz4K hd ε h * (d : ℝ) ^ (2 * Blast) ≤ CmixC hd ε h := by
                unfold CmixC
                have h1 : (d : ℝ) ^ (2 * Blast) ≤ (d : ℝ) ^ (3 * Blast) := hpow_mono (by omega)
                have hmax_nn : 0 ≤ max (CbC hd ε) (lastMax hd ε) := le_trans (CbC_nonneg hd ε) (le_max_left _ _)
                have hnn : 0 ≤ CmixQ hd ε * max (CbC hd ε) (lastMax hd ε) + CmixBC hd ε +
                    3 * CflipA hd ε * CbCDiff hd ε + (6912 * s₀) * CflipBC hd ε + 2 * CflipC hd ε h :=
                  add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (CmixQ_nonneg hd ε h) hmax_nn)
                    (CmixBC_nonneg hd ε h)) (mul_nonneg (mul_nonneg (by norm_num) (CflipA_nonneg hd ε h)) (CbCDiff_nonneg hd ε h)))
                    (mul_nonneg (mul_nonneg (by norm_num) (D0.small_pos hd h).le) (CflipBC_nonneg hd ε h)))
                    (mul_nonneg (by norm_num) (CflipC_nonneg hd ε h))
                calc 2 * Cz4K hd ε h * (d : ℝ) ^ (2 * Blast)
                    ≤ 2 * Cz4K hd ε h * (d : ℝ) ^ (3 * Blast) :=
                      mul_le_mul_of_nonneg_left h1 (mul_nonneg (by norm_num) (Cz4K_nonneg hd ε h))
                  _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hd0.le _)
              calc _ ≤ 2 * Cz4K hd ε h * ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [z, y] : ℝ)) := by
                    linarith [(norm_sub_le _ _).trans (add_le_add hz1 hz0)]
                _ ≤ 2 * Cz4K hd ε h * ((d : ℝ) ^ (2 * Blast) * ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [z, γ, y] : ℝ))) :=
                    mul_le_mul_of_nonneg_left hsum_sh (mul_nonneg (by norm_num) (Cz4K_nonneg hd ε h))
                _ = (2 * Cz4K hd ε h * (d : ℝ) ^ (2 * Blast)) * ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [z, γ, y] : ℝ)) := by ring
                _ ≤ CmixC hd ε h * ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [z, γ, y] : ℝ)) :=
                    mul_le_mul_of_nonneg_right hc_le hSum_nn
            · -- `¬ (vm <+: γ)`: ALL FOUR last-piece factors are IDENTICAL!
              have hno_below_vm : ∀ δ : Pos (d - 1), f (vm ++ δ) = false := by
                intro δ; by_contra hfd
                have hmemS : vm ++ δ ∈ S := by simpa [f, stoppedFn, S] using Bool.eq_true_of_not_eq_false hfd
                have hmemR : vm ++ δ ∈ regRootsT0 Lblk bblk T0 := (Finset.mem_filter.mp hmemS).1
                have hvm_regR : vm ∈ regRootsT0 Lblk bblk T0 :=
                  regRootsT0_prefix_closed hL1 ⟨m, by rw [hvm_len]; ring⟩ hmemR
                have hvm_reg0 : isRegOf Lblk bblk T0 (fun _ => false) vm = true :=
                  (isRegOf_false_iff_mem_regRootsT0 T0 vm).mpr hvm_regR
                rw [hnr0] at hvm_reg0; exact Bool.noConfusion hvm_reg0
              have hact_eq_prom : ∀ st', (actT bblk T0 f st').sub vm = (promAt T0 st').sub vm := fun st' =>
                actT_sub_eq_promAt_sub_of_no_stopped_below (by omega : 1 ≤ bblk) T0 f st' vm
                  (fun u hu => hno_z u (hu.trans hvm_pre_z)) hno_below_vm
              have hmn_T0 : ∀ k < vm.length, ∀ s', T0.sub (vm.take k) = some s' → 2 ≤ s'.mn := by
                by_cases hm0 : m = 0
                · intro k hk; rw [hvm_len, hm0, zero_mul] at hk; omega
                · have hsplit_vm : vm = z.take ((m - 1) * Lblk) ++ (z.take (m * Lblk)).drop ((m - 1) * Lblk) := by
                    have h1 : z.take ((m - 1) * Lblk) = (z.take (m * Lblk)).take ((m - 1) * Lblk) := by
                      rw [List.take_take, min_eq_left (Nat.mul_le_mul_right Lblk (Nat.sub_le m 1))]
                    rw [h1, List.take_append_drop]
                  have hdrop_len : ((z.take (m * Lblk)).drop ((m - 1) * Lblk)).length ≤ Lblk := by
                    rw [List.length_drop, List.length_take, min_eq_left hmL_le]
                    have : (m - 1) * Lblk + Lblk = m * Lblk := by
                      calc (m - 1) * Lblk + Lblk = (m - 1 + 1) * Lblk := by ring
                        _ = m * Lblk := by rw [Nat.sub_add_cancel (by omega)]
                    omega
                  rw [hsplit_vm]
                  exact mn_ge_two_strict_prefixes hL1 hb2 (isRegOf_mem_regRootsT0 (hreg_lt (m - 1) (by omega))) _ hdrop_len
              have hprom_eq : (promAt T0 st₁).sub vm = (promAt T0 st₀).sub vm :=
                promAt_sub_eq_of_agree_below vm T0 st₁ st₀ hmn_T0 fun δ => by
                  dsimp only [st₁, st₀]
                  have hne : vm ++ δ ≠ γ := fun he => hvmγ ⟨δ, he⟩
                  rw [Function.update_of_ne hne, Function.update_of_ne hne]
              set Lval : ℂ := (lC (promAt T0 st₀) σu σ vm (z.drop (m * Lblk)) : ℂ)
              have hsub_mx : ((promAt T0 st₀).sub vm |>.getD PTree.leaf).mx ≤ Blast := by
                rw [← hact_eq_prom st₀]
                cases hs' : (shortAt bblk T0 f).sub vm with
                | none => unfold actT; rw [promAt_sub_none_of_none _ _ _ hs']; simp
                | some s' =>
                  have hmx' := shortAt_sub_mx_le_Blast hd ε hbal W θ hmL_le hreg_lt hnr hs'
                  cases ha : (actT bblk T0 f st₀).sub vm with
                  | none => simp
                  | some sa =>
                    unfold actT at ha
                    obtain ⟨sb, hsb, hle⟩ := promAt_sub_le_mx _ _ _ sa ha
                    rw [hs'] at hsb; cases hsb; simp only [Option.getD_some]; omega
              have hz_le : z.length ≤ vm.length + Blast := by
                have happ : vm ++ z.drop (m * Lblk) = z := List.take_append_drop _ _
                obtain ⟨sa, hsa, hmem_sa⟩ := sub_mem_nodes_of_mem_nodes_append (promAt T0 st₀) vm (z.drop (m * Lblk)) (happ.symm ▸ hzn_p0)
                have hlt_sa := length_lt_mx_of_mem_nodes hmem_sa
                rw [hsa, Option.getD_some] at hsub_mx
                rw [List.length_drop] at hlt_sa; omega
              have hL_norm : ‖Lval‖ ≤ lastMax hd ε := by
                rw [Complex.norm_real, Real.norm_eq_abs]; exact lC_abs_le_lastMax hd ε _ vm _ hsub_mx σu σ
              have h1 : z4C Lblk bblk T0 f st₁ ov σu σ w z = Q_z1 * Lval := by
                rw [hsp_z4_1, z4expC, if_pos hvm_pre_z, if_neg (by rw [hnr]; simp), hvm_len]
                congr 1; unfold Lval lC; rw [hact_eq_prom st₁, hprom_eq]
              have h0 : z4C Lblk bblk T0 f st₀ ov σu σ w z = Q_z0 * Lval := by
                rw [hsp_z4_0, z4expC, if_pos hvm_pre_z, if_neg (by rw [hnr]; simp), hvm_len]
                congr 1; unfold Lval lC; rw [hact_eq_prom st₀]
              have hk1 : (k3C Lblk (promAt T0 st₁) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ z : ℂ) = Q_k1 * Lval := by
                rw [hsp_k3_1, expC, if_pos hvm_pre_z, if_neg (by rw [hnr0]; simp), hvm_len]
                congr 1; unfold Lval lC; rw [hprom_eq]
              have hk0 : (k3C Lblk (promAt T0 st₀) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ z : ℂ) = Q_k0 * Lval := by
                rw [hsp_k3_0, expC, if_pos hvm_pre_z, if_neg (by rw [hnr0]; simp), hvm_len]
              rw [h1, h0, hk1, hk0,
                show (Q_z1 * Lval - Q_z0 * Lval) - (Q_k1 * Lval - Q_k0 * Lval) =
                  ((Q_z1 - Q_z0) - (Q_k1 - Q_k0)) * Lval by ring, norm_mul]
              have hsum_sh : ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [vm, γ, y] : ℝ)) ≤
                  (d : ℝ) ^ Blast * ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [z, γ, y] : ℝ)) := by
                rw [Finset.mul_sum]
                refine Finset.sum_le_sum fun y _ => hdp_shift ?_
                have := unionLen_triple_le_take_add_sub (γ := γ) (y := y) hvm_pre_z; omega
              have hc_le : CmixQ hd ε * lastMax hd ε * (d : ℝ) ^ Blast ≤ CmixC hd ε h := by
                unfold CmixC
                have h1' : lastMax hd ε ≤ max (CbC hd ε) (lastMax hd ε) := le_max_right _ _
                have h2' : (d : ℝ) ^ Blast ≤ (d : ℝ) ^ (3 * Blast) := hpow_mono (by omega)
                have hnn : 0 ≤ CmixBC hd ε + 3 * CflipA hd ε * CbCDiff hd ε + (6912 * s₀) * CflipBC hd ε +
                    2 * CflipC hd ε h + 2 * Cz4K hd ε h :=
                  add_nonneg (add_nonneg (add_nonneg (add_nonneg (CmixBC_nonneg hd ε h)
                    (mul_nonneg (mul_nonneg (by norm_num) (CflipA_nonneg hd ε h)) (CbCDiff_nonneg hd ε h)))
                    (mul_nonneg (mul_nonneg (by norm_num) (D0.small_pos hd h).le) (CflipBC_nonneg hd ε h)))
                    (mul_nonneg (by norm_num) (CflipC_nonneg hd ε h)))
                    (mul_nonneg (by norm_num) (Cz4K_nonneg hd ε h))
                calc CmixQ hd ε * lastMax hd ε * (d : ℝ) ^ Blast
                    ≤ CmixQ hd ε * max (CbC hd ε) (lastMax hd ε) * (d : ℝ) ^ (3 * Blast) :=
                      mul_le_mul (mul_le_mul_of_nonneg_left h1' (CmixQ_nonneg hd ε h)) h2'
                        (pow_nonneg hd0.le _) (mul_nonneg (CmixQ_nonneg hd ε h) (le_trans (CbC_nonneg hd ε) (le_max_left _ _)))
                  _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hd0.le _)
              calc _ ≤ (CmixQ hd ε * ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [vm, γ, y] : ℝ))) * lastMax hd ε :=
                    mul_le_mul (hQ_chain.2.2 hno_γ) hL_norm (norm_nonneg _) (mul_nonneg (CmixQ_nonneg hd ε h) (sum_nonneg fun _ _ => SC.Proj.dpow_nonneg _ _))
                _ ≤ CmixQ hd ε * lastMax hd ε * ((d : ℝ) ^ Blast * ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [z, γ, y] : ℝ))) := by
                    rw [mul_right_comm]; exact mul_le_mul_of_nonneg_left hsum_sh (mul_nonneg (CmixQ_nonneg hd ε h) (lastMax_nonneg hd ε))
                _ = (CmixQ hd ε * lastMax hd ε * (d : ℝ) ^ Blast) * ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [z, γ, y] : ℝ)) := by ring
                _ ≤ CmixC hd ε h * ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [z, γ, y] : ℝ)) :=
                    mul_le_mul_of_nonneg_right hc_le hSum_nn
          · -- **Branch B (`isRegOf f vm = true`, `z.length < m * Lblk + Lblk`, `∀ y ∈ S, ¬ y <+: z`)**
            have hreg0_vm : isRegOf Lblk bblk T0 (fun _ => false) vm = true := by
              rw [hreg_eq_0 m le_rfl]; exact hreg_vm
            set c_z1 : ℂ := z4bC Lblk bblk T0 f st₁ ov σu σ w vm (z.drop (m * Lblk))
            set c_z0 : ℂ := z4bC Lblk bblk T0 f st₀ ov σu σ w vm (z.drop (m * Lblk))
            set c_k1 : ℂ := (bC Lblk (promAt T0 st₁) ov σu σ vm (z.drop (m * Lblk)) : ℂ)
            set c_k0 : ℂ := (bC Lblk (promAt T0 st₀) ov σu σ vm (z.drop (m * Lblk)) : ℂ)
            have hsplit_z1 : z4C Lblk bblk T0 f st₁ ov σu σ w z = Q_z1 * c_z1 := by
              rw [hsp_z4_1, z4expC, if_pos hvm_pre_z, if_pos hreg_vm, if_pos (by rw [hvm_len]; exact hlt_vm), hvm_len]
            have hsplit_z0 : z4C Lblk bblk T0 f st₀ ov σu σ w z = Q_z0 * c_z0 := by
              rw [hsp_z4_0, z4expC, if_pos hvm_pre_z, if_pos hreg_vm, if_pos (by rw [hvm_len]; exact hlt_vm), hvm_len]
            have hsplit_k1 : (k3C Lblk (promAt T0 st₁) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ z : ℂ) = Q_k1 * c_k1 := by
              rw [hsp_k3_1, expC, if_pos hvm_pre_z, if_pos hreg0_vm, if_pos (by rw [hvm_len]; exact hlt_vm), hvm_len]
            have hsplit_k0 : (k3C Lblk (promAt T0 st₀) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ z : ℂ) = Q_k0 * c_k0 := by
              rw [hsp_k3_0, expC, if_pos hvm_pre_z, if_pos hreg0_vm, if_pos (by rw [hvm_len]; exact hlt_vm), hvm_len]
            rw [hsplit_z1, hsplit_z0, hsplit_k1, hsplit_k0]
            have hC1 := z4bC_norm_and_diff_le_of_rate hd Q ε h hlam0 hlam_le h150
              T0 W θ st₁ ov σu σ hs hov hw vm (z.drop (m * Lblk)) hreg_vm (hact_le m le_rfl)
              (by rw [List.length_drop]; omega)
            have hC_nb := nablaQ_z4bC_le_of_rate hd Q ε h hlam0 hlam_le h150
              T0 hbal W θ st ov σu σ hs hov hw hγ vm (z.drop (m * Lblk)) hreg_vm (hact_le m le_rfl)
            dsimp only at hC1 hC_nb
            have hvr_take : ∀ k ≤ m, vm.take (k * Lblk) = z.take (k * Lblk) := fun k hk => by
              dsimp only [vm]; rw [List.take_take, min_eq_left (Nat.mul_le_mul_right Lblk hk)]
            have hQ0_n : ‖Q_z0‖ ≤ dpow (d - 1) ((1 - lam) * (vm.length : ℝ)) := by
              have h1 : ‖Q_z0‖ ≤ dpow (d - 1) ((1 - lam / 2) * (vm.length : ℝ)) := by
                calc _ ≤ ∏ k ∈ range m, ‖z4bA Lblk bblk T0 f st₀ ov σu σ w (z.take (k * Lblk))
                          ((z.take ((k + 1) * Lblk)).drop (k * Lblk))‖ := Finset.norm_prod_le _ _
                  _ ≤ ∏ _k ∈ range m, dpow (d - 1) ((1 - lam / 2) * (Lblk : ℝ)) :=
                      Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k hk => by
                        have hkm := Finset.mem_range.mp hk
                        have hsl : ((z.take ((k + 1) * Lblk)).drop (k * Lblk)).length = Lblk := by
                          rw [List.length_drop, List.length_take, min_eq_left (by nlinarith),
                            show (k + 1) * Lblk = k * Lblk + Lblk by ring, Nat.add_sub_cancel_left]
                        exact (z4bA_norm_and_diff_le_of_rate hd Q ε h hlam0 hlam_le h150
                          T0 W θ st₀ ov σu σ hs hov hw (z.take (k * Lblk)) _ (hreg_lt k hkm) (hact_le k hkm.le) hsl).1
                  _ = dpow (d - 1) ((1 - lam / 2) * (vm.length : ℝ)) := by
                      rw [Finset.prod_const, Finset.card_range, ← dpow_nat_mul_eq, hvm_len]; congr 1; push_cast; ring
              exact h1.trans (dpow_mono_le hd' (by nlinarith only [hlam0, Nat.cast_nonneg (α := ℝ) vm.length]))
            have hQ0_diff : ‖Q_z0 - Q_k0‖ ≤ 6912 * s₀ * ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [vm, y] : ℝ)) := by
              have hq := (z4Q_norm_and_diff_le_of_rate hd Q ε h hlam0 hlam_le h150
                T0 W θ st₀ ov σu σ hs hov hw vm m hvm_len
                (fun k hk => by rw [hvr_take k hk.le]; exact hreg_lt k hk)
                (fun k hk => by rw [hvr_take k hk.le, hreg_eq_0 k hk.le]; exact hreg_lt k hk)
                (fun k hk => by rw [hvr_take k hk.le]; exact hact_le k hk.le)).2
              have hzQ_eq : z4Q Lblk bblk T0 f st₀ ov σu σ w vm = Q_z0 := by
                have hexp : ∀ (fuel t0 : ℕ), t0 ≤ m → m - t0 < fuel →
                    z4expQ Lblk bblk T0 f st₀ ov σu σ w fuel (vm.take (t0 * Lblk)) vm =
                      ∏ k ∈ Ico t0 m, z4bA Lblk bblk T0 f st₀ ov σu σ w (vm.take (k * Lblk))
                        ((vm.take ((k + 1) * Lblk)).drop (k * Lblk)) := by
                  intro fuel; induction fuel with
                  | zero => intro t0 _ hlt; omega
                  | succ fuel ih =>
                    intro t0 ht0 hlt
                    by_cases he : t0 = m
                    · subst he; rw [← hvm_len, List.take_length, z4expQ, if_pos rfl, Finset.Ico_self, Finset.prod_empty]
                    · have ht0_lt : t0 < m := by omega
                      have hlen_t0 : (vm.take (t0 * Lblk)).length = t0 * Lblk := by
                        rw [List.length_take, hvm_len, min_eq_left (Nat.mul_le_mul_right Lblk ht0)]
                      have hne : vm.take (t0 * Lblk) ≠ vm := fun h0 => by
                        have := congrArg List.length h0; rw [hlen_t0, hvm_len] at this
                        have := Nat.mul_lt_mul_of_pos_right ht0_lt (show 0 < Lblk by omega); omega
                      have hcond : vm.take (t0 * Lblk) <+: vm ∧ isRegOf Lblk bblk T0 f (vm.take (t0 * Lblk)) = true ∧
                          (vm.take (t0 * Lblk)).length + Lblk ≤ vm.length := by
                        refine ⟨List.take_prefix _ _, by rw [hvr_take t0 ht0]; exact hreg_lt t0 ht0_lt, ?_⟩
                        rw [hlen_t0, hvm_len, show t0 * Lblk + Lblk = (t0 + 1) * Lblk by ring]
                        exact Nat.mul_le_mul_right Lblk ht0_lt
                      rw [z4expQ, if_neg hne, if_pos hcond, hlen_t0, show t0 * Lblk + Lblk = (t0 + 1) * Lblk by ring,
                        ih (t0 + 1) ht0_lt (by omega)]
                      have hins : insert t0 (Ico (t0 + 1) m) = Ico t0 m := by
                        ext x; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
                      rw [← hins, Finset.prod_insert (by simp)]
                unfold z4Q
                have h1 := hexp (vm.length + 1) 0 (Nat.zero_le _) (by rw [hvm_len]; omega)
                simp only [zero_mul, List.take_zero, Nat.Ico_zero_eq_range] at h1
                rw [h1]; refine Finset.prod_congr rfl fun k hk => ?_
                have hkm := Finset.mem_range.mp hk
                rw [hvr_take k hkm.le, hvr_take (k + 1) hkm]
              have hkQ_eq : (k3Q Lblk (promAt T0 st₀) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ vm : ℂ) = Q_k0 := by
                rw [k3Q_prod Lblk hL1 (promAt T0 st₀) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ vm m hvm_len
                  (fun k hk => by rw [hvr_take k hk.le, hreg_eq_0 k hk.le]; exact hreg_lt k hk), Complex.ofReal_prod]
                refine Finset.prod_congr rfl fun k hk => ?_
                have hkm := Finset.mem_range.mp hk
                rw [hvr_take k hkm.le, hvr_take (k + 1) hkm]
              rwa [hzQ_eq, hkQ_eq] at hq
            rw [show (Q_z1 * c_z1 - Q_z0 * c_z0) - (Q_k1 * c_k1 - Q_k0 * c_k0) =
                ((Q_z1 - Q_z0) - (Q_k1 - Q_k0)) * c_z1 +
                Q_z0 * ((c_z1 - c_z0) - (c_k1 - c_k0)) +
                (Q_k1 - Q_k0) * (c_z1 - c_k1) +
                (Q_z0 - Q_k0) * (c_k1 - c_k0) by ring]
            set SumV : ℝ := ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [vm, γ, y] : ℝ))
            have hSumV_nn : 0 ≤ SumV := sum_nonneg fun _ _ => SC.Proj.dpow_nonneg _ _
            have hSumV_le : SumV ≤ (d : ℝ) ^ Lblk * ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [z, γ, y] : ℝ)) := by
              unfold SumV; rw [Finset.mul_sum]
              refine Finset.sum_le_sum fun y _ => hdp_shift ?_
              have := unionLen_triple_le_take_add_sub (γ := γ) (y := y) hvm_pre_z; omega
            have hT1 : ‖((Q_z1 - Q_z0) - (Q_k1 - Q_k0)) * c_z1‖ ≤ CmixQ hd ε * CbC hd ε * SumV := by
              rw [norm_mul]
              have h1 := mul_le_mul (hQ_chain.2.2 hno_γ) hC1.1 (norm_nonneg _)
                (mul_nonneg (CmixQ_nonneg hd ε h) hSumV_nn)
              linarith
            have hT2 : ‖Q_z0 * ((c_z1 - c_z0) - (c_k1 - c_k0))‖ ≤ CmixBC hd ε * SumV := by
              by_cases hvmγ : vm <+: γ
              · rw [norm_mul]
                calc _ ≤ dpow (d - 1) ((1 - lam) * (vm.length : ℝ)) *
                      (CmixBC hd ε * ∑ y ∈ S.filter (vm <+: ·), dpow (d - 1) ((1 - lam) * (unionLenFrom vm [γ, y] : ℝ))) :=
                      mul_le_mul hQ0_n ((hC_nb.2 hvmγ).2.2 hno_γ) (norm_nonneg _) (SC.Proj.dpow_nonneg _ _)
                  _ = CmixBC hd ε * ∑ y ∈ S.filter (vm <+: ·),
                        dpow (d - 1) ((1 - lam) * ((vm.length + unionLenFrom vm [γ, y] : ℕ) : ℝ)) := by
                      rw [← mul_assoc, mul_comm (dpow _ _) (CmixBC hd ε), mul_assoc, Finset.mul_sum]
                      refine congrArg₂ (fun a b : ℝ => a * b) rfl ?_
                      refine Finset.sum_congr rfl fun y _ => ?_
                      rw [← dpow_add_eq]; congr 1; push_cast; ring
                  _ = CmixBC hd ε * ∑ y ∈ S.filter (vm <+: ·),
                        dpow (d - 1) ((1 - lam) * (unionLen [vm, γ, y] : ℝ)) := by
                      refine congrArg₂ (fun a b : ℝ => a * b) rfl ?_
                      refine Finset.sum_congr rfl fun y hy => ?_
                      have hvy := (Finset.mem_filter.mp hy).2
                      have htr := (unionLen_triple_add_inter_eq (List.prefix_refl vm) hvmγ hvy).2
                      have hcard : (routeE vm ∩ (routeE γ ∪ routeE y)).card = vm.length :=
                        le_antisymm ((Finset.card_le_card Finset.inter_subset_left).trans_eq (routeE_card vm))
                          (unionLen_triple_add_inter_eq (List.prefix_refl vm) hvmγ hvy).1
                      rw [hcard, Nat.sub_self, add_zero] at htr; rw [htr]
                  _ ≤ CmixBC hd ε * SumV :=
                      mul_le_mul_of_nonneg_left
                        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => SC.Proj.dpow_nonneg _ _)
                        (CmixBC_nonneg hd ε h)
              · have h0 := hC_nb.1 hvmγ
                dsimp only [c_z1, c_z0, c_k1, c_k0]
                rw [h0.1, h0.2, sub_self, sub_self, sub_self, mul_zero, norm_zero]
                exact mul_nonneg (CmixBC_nonneg hd ε h) hSumV_nn
            have hT3 : ‖(Q_k1 - Q_k0) * (c_z1 - c_k1)‖ ≤ 3 * CflipA hd ε * CbCDiff hd ε * SumV := by
              rw [norm_mul]
              have hQk_lam : ‖Q_k1 - Q_k0‖ ≤ 3 * CflipA hd ε * dpow (d - 1) ((1 - lam) * (unionLen [vm, γ] : ℝ)) :=
                hQ_chain.2.1.trans (mul_le_mul_of_nonneg_left
                  (dpow_mono_le hd' (by nlinarith only [hlam0, Nat.cast_nonneg (α := ℝ) (unionLen [vm, γ])]))
                  (by linarith [CflipA_nonneg hd ε h]))
              have hvmz : vm ++ z.drop (m * Lblk) = z := List.take_append_drop _ _
              have hC1_diff : ‖c_z1 - c_k1‖ ≤ CbCDiff hd ε * ∑ y ∈ S.filter (vm <+: ·),
                  dpow (d - 1) ((1 - lam) * ((y.length - vm.length : ℕ) : ℝ)) := by
                refine hC1.2.2.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y hy => ?_) (CbCDiff_nonneg hd ε h))
                rw [hvmz]
                have hvy := (Finset.mem_filter.mp hy).2
                have hadd := length_add_unionLenFrom_eq hvm_pre_z hvy
                have hyle : y.length ≤ unionLen [z, y] := by
                  have : routeE y ⊆ routeE z ∪ routeE y := Finset.subset_union_right
                  simpa [unionLen, routeE_card] using Finset.card_le_card this
                refine dpow_mono_le hd' ?_
                have hnat : y.length - vm.length ≤ unionLenFrom vm [z, y] := by omega
                exact mul_le_mul_of_nonneg_left (by exact_mod_cast hnat) (by linarith)
              have hprod_sum : dpow (d - 1) ((1 - lam) * (unionLen [vm, γ] : ℝ)) *
                  ∑ y ∈ S.filter (vm <+: ·), dpow (d - 1) ((1 - lam) * ((y.length - vm.length : ℕ) : ℝ)) ≤ SumV := by
                rw [Finset.mul_sum]
                refine (Finset.sum_le_sum fun y hy => ?_).trans
                  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => SC.Proj.dpow_nonneg _ _)
                have hvy := (Finset.mem_filter.mp hy).2
                rw [← dpow_add_eq]
                refine dpow_mono_le hd' ?_
                have hlen : unionLen [vm, γ, y] ≤ unionLen [vm, γ] + (y.length - vm.length) := by
                  rw [unionLen_triple_eq_card]
                  have hsub : routeE vm ∪ (routeE γ ∪ routeE y) ⊆ (routeE vm ∪ routeE γ) ∪ (routeE y \ routeE vm) := by
                    intro p hp
                    rcases Finset.mem_union.mp hp with hpv | hgy
                    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hpv)
                    · rcases Finset.mem_union.mp hgy with hpγ | hpy
                      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hpγ)
                      · by_cases hpv : p ∈ routeE vm
                        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hpv)
                        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hpy, hpv⟩)
                  have hsd : (routeE y \ routeE vm).card = y.length - vm.length := by
                    have h := Finset.card_sdiff_add_card_inter (routeE y) (routeE vm)
                    rw [Finset.inter_eq_right.mpr (routeE_subset_of_prefix hvy), routeE_card, routeE_card] at h
                    omega
                  calc _ ≤ ((routeE vm ∪ routeE γ) ∪ (routeE y \ routeE vm)).card := Finset.card_le_card hsub
                    _ ≤ (routeE vm ∪ routeE γ).card + (routeE y \ routeE vm).card := Finset.card_union_le _ _
                    _ = unionLen [vm, γ] + (y.length - vm.length) := by simp [unionLen, hsd]
                have hlenR : (unionLen [vm, γ, y] : ℝ) ≤ (unionLen [vm, γ] : ℝ) + ((y.length - vm.length : ℕ) : ℝ) := by
                  exact_mod_cast hlen
                nlinarith only [hlenR, hlam0, hlam1]
              calc _ ≤ (3 * CflipA hd ε * dpow (d - 1) ((1 - lam) * (unionLen [vm, γ] : ℝ))) *
                    (CbCDiff hd ε * ∑ y ∈ S.filter (vm <+: ·), dpow (d - 1) ((1 - lam) * ((y.length - vm.length : ℕ) : ℝ))) :=
                    mul_le_mul hQk_lam hC1_diff (norm_nonneg _) (mul_nonneg (by linarith [CflipA_nonneg hd ε h]) (SC.Proj.dpow_nonneg _ _))
                _ = (3 * CflipA hd ε * CbCDiff hd ε) *
                    (dpow (d - 1) ((1 - lam) * (unionLen [vm, γ] : ℝ)) *
                      ∑ y ∈ S.filter (vm <+: ·), dpow (d - 1) ((1 - lam) * ((y.length - vm.length : ℕ) : ℝ))) := by ring
                _ ≤ 3 * CflipA hd ε * CbCDiff hd ε * SumV :=
                    mul_le_mul_of_nonneg_left hprod_sum (mul_nonneg (by linarith [CflipA_nonneg hd ε h]) (CbCDiff_nonneg hd ε h))
            have hT4 : ‖(Q_z0 - Q_k0) * (c_k1 - c_k0)‖ ≤ (6912 * s₀) * CflipBC hd ε * SumV := by
              by_cases hvmγ : vm <+: γ
              · rw [norm_mul]
                have hck_lam : ‖c_k1 - c_k0‖ ≤ CflipBC hd ε * dpow (d - 1) ((1 - lam) * ((γ.length - vm.length : ℕ) : ℝ)) :=
                  (hC_nb.2 hvmγ).2.1.trans (mul_le_mul_of_nonneg_left
                    (dpow_mono_le hd' (by nlinarith only [hlam0, Nat.cast_nonneg (α := ℝ) (γ.length - vm.length)]))
                    (CflipBC_nonneg hd ε h))
                have hprod_sum : (∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [vm, y] : ℝ))) *
                    dpow (d - 1) ((1 - lam) * ((γ.length - vm.length : ℕ) : ℝ)) ≤ SumV := by
                  rw [Finset.sum_mul]; refine Finset.sum_le_sum fun y _ => ?_
                  rw [← dpow_add_eq]; refine dpow_mono_le hd' ?_
                  have hlen := unionLen_triple_le_pair_add_sub (z := vm) (y := y) (List.prefix_refl vm) hvmγ
                  have hlenR : (unionLen [vm, γ, y] : ℝ) ≤ (unionLen [vm, y] : ℝ) + ((γ.length - vm.length : ℕ) : ℝ) := by
                    exact_mod_cast hlen
                  nlinarith only [hlenR, hlam0, hlam1]
                calc _ ≤ (6912 * s₀ * ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [vm, y] : ℝ))) *
                      (CflipBC hd ε * dpow (d - 1) ((1 - lam) * ((γ.length - vm.length : ℕ) : ℝ))) :=
                      mul_le_mul hQ0_diff hck_lam (norm_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) (D0.small_pos hd h).le) (sum_nonneg fun _ _ => SC.Proj.dpow_nonneg _ _))
                  _ = (6912 * s₀) * CflipBC hd ε * ((∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [vm, y] : ℝ))) *
                        dpow (d - 1) ((1 - lam) * ((γ.length - vm.length : ℕ) : ℝ))) := by ring
                  _ ≤ (6912 * s₀) * CflipBC hd ε * SumV :=
                      mul_le_mul_of_nonneg_left hprod_sum (mul_nonneg (mul_nonneg (by norm_num) (D0.small_pos hd h).le) (CflipBC_nonneg hd ε h))
              · dsimp only [c_k1, c_k0]
                rw [(hC_nb.1 hvmγ).2, sub_self, mul_zero, norm_zero]
                exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (D0.small_pos hd h).le) (CflipBC_nonneg hd ε h)) hSumV_nn
            have htot : ‖((Q_z1 - Q_z0) - (Q_k1 - Q_k0)) * c_z1 + Q_z0 * ((c_z1 - c_z0) - (c_k1 - c_k0)) +
                  (Q_k1 - Q_k0) * (c_z1 - c_k1) + (Q_z0 - Q_k0) * (c_k1 - c_k0)‖ ≤
                (CmixQ hd ε * CbC hd ε + CmixBC hd ε + 3 * CflipA hd ε * CbCDiff hd ε +
                  (6912 * s₀) * CflipBC hd ε) * SumV := by
              have h12 := (norm_add_le _ _).trans (add_le_add hT1 hT2)
              have h123 := (norm_add_le _ _).trans (add_le_add h12 hT3)
              have h1234 := (norm_add_le _ _).trans (add_le_add h123 hT4)
              linarith
            have hcoef_nn : 0 ≤ CmixQ hd ε * CbC hd ε + CmixBC hd ε + 3 * CflipA hd ε * CbCDiff hd ε +
                (6912 * s₀) * CflipBC hd ε :=
              add_nonneg (add_nonneg (add_nonneg (mul_nonneg (CmixQ_nonneg hd ε h) (CbC_nonneg hd ε))
                (CmixBC_nonneg hd ε h)) (mul_nonneg (mul_nonneg (by norm_num) (CflipA_nonneg hd ε h)) (CbCDiff_nonneg hd ε h)))
                (mul_nonneg (mul_nonneg (by norm_num) (D0.small_pos hd h).le) (CflipBC_nonneg hd ε h))
            have hc_le : (CmixQ hd ε * CbC hd ε + CmixBC hd ε + 3 * CflipA hd ε * CbCDiff hd ε +
                  (6912 * s₀) * CflipBC hd ε) * (d : ℝ) ^ Lblk ≤ CmixC hd ε h := by
              unfold CmixC
              have hcb : CbC hd ε ≤ max (CbC hd ε) (lastMax hd ε) := le_max_left _ _
              have hpow : (d : ℝ) ^ Lblk ≤ (d : ℝ) ^ (3 * Blast) := hpow_mono (by omega)
              have h1 : CmixQ hd ε * CbC hd ε + CmixBC hd ε + 3 * CflipA hd ε * CbCDiff hd ε +
                  (6912 * s₀) * CflipBC hd ε ≤
                  CmixQ hd ε * max (CbC hd ε) (lastMax hd ε) + CmixBC hd ε +
                  3 * CflipA hd ε * CbCDiff hd ε + (6912 * s₀) * CflipBC hd ε +
                  2 * CflipC hd ε h + 2 * Cz4K hd ε h := by
                have := CmixQ_nonneg hd ε h; have := CflipC_nonneg hd ε h; have := Cz4K_nonneg hd ε h
                linarith only [mul_le_mul_of_nonneg_left hcb (CmixQ_nonneg hd ε h),
                  CflipC_nonneg hd ε h, Cz4K_nonneg hd ε h]
              exact mul_le_mul h1 hpow (pow_nonneg hd0.le _) (hcoef_nn.trans h1)
            calc _ ≤ (CmixQ hd ε * CbC hd ε + CmixBC hd ε + 3 * CflipA hd ε * CbCDiff hd ε +
                    (6912 * s₀) * CflipBC hd ε) * ((d : ℝ) ^ Lblk * ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [z, γ, y] : ℝ))) :=
                  htot.trans (mul_le_mul_of_nonneg_left hSumV_le hcoef_nn)
              _ = ((CmixQ hd ε * CbC hd ε + CmixBC hd ε + 3 * CflipA hd ε * CbCDiff hd ε +
                    (6912 * s₀) * CflipBC hd ε) * (d : ℝ) ^ Lblk) * ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [z, γ, y] : ℝ)) := by ring
              _ ≤ CmixC hd ε h * ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [z, γ, y] : ℝ)) :=
                  mul_le_mul_of_nonneg_right hc_le hSum_nn
      · have hzn0 : z ∉ nodes (actT bblk T0 f st₀) := fun h0 => hzn (hzn_10.mpr h0)
        have hzn_p1 : z ∉ nodes (promAt T0 st₁) := fun h0 => hzn (hzn_a1.mpr h0)
        have hzn_p0 : z ∉ nodes (promAt T0 st₀) := fun h0 => hzn0 (hzn_a0.mpr h0)
        unfold z4C k3C
        rw [if_neg hzn, if_neg hzn0, if_neg hzn_p1, if_neg hzn_p0]
        simp only [Complex.ofReal_zero, sub_self, norm_zero]
        exact mul_nonneg hCm_nn hSum_nn

end RouteNablaQ

end CritFPTAS.CA1V2J.P16.altAgyR2
end