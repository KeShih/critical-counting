import CritFPTAS.SCShortDefs

/-!
# Proof of `z6_u_forecast` (`SCShortN_z6_u_forecast`, sorry-free)

Source: `proof/shortening.md:70–73, 98–101`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCShort

open Finset
open CritFPTAS.Probe2Layout CritFPTAS.Probe2Layout.PTree
open CritFPTAS.SC.Proj

/-! ## Section 1: Analytic, `dpow`, and weighted product telescoping helpers -/

private lemma dpow_nonneg (n : ℕ) (x : ℝ) : 0 ≤ dpow n x := by
  unfold dpow
  positivity

private lemma dpow_zero (n : ℕ) : dpow n 0 = 1 := by
  simp [dpow]

private lemma dpow_mono {n : ℕ} (hd : 2 ≤ n + 1) {x y : ℝ} (hxy : x ≤ y) :
    dpow n y ≤ dpow n x := by
  unfold dpow
  have hd1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
  exact Real.rpow_le_rpow_of_exponent_le hd1 (by linarith)

private lemma dpow_le_one {n : ℕ} (hd : 2 ≤ n + 1) {x : ℝ} (hx : 0 ≤ x) : dpow n x ≤ 1 := by
  simpa [dpow_zero] using dpow_mono hd hx

private lemma dpow_add (n : ℕ) (x y : ℝ) : dpow n (x + y) = dpow n x * dpow n y := by
  unfold dpow
  have hdpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [← Real.rpow_add hdpos]
  congr 1; ring

private lemma dpow_pow (n : ℕ) (x : ℝ) (k : ℕ) : (dpow n x) ^ k = dpow n ((k : ℝ) * x) := by
  unfold dpow
  have hd0 : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul hd0]
  congr 1; ring

private lemma mul_dpow_le {n : ℕ} (hd : 2 ≤ n + 1) {α : ℝ} (hα : 0 < α) {x : ℝ} (hx : 0 ≤ x) :
    x * dpow n (α * x) ≤ 1 / (α * Real.log ((n + 1 : ℕ) : ℝ)) := by
  have hd1 : (1 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < n + 1)
  have hdpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by linarith
  have hlog : 0 < Real.log ((n + 1 : ℕ) : ℝ) := Real.log_pos hd1
  set c := α * Real.log ((n + 1 : ℕ) : ℝ)
  have hc : 0 < c := mul_pos hα hlog
  have hdp : dpow n (α * x) = Real.exp (-(c * x)) := by
    unfold dpow
    rw [Real.rpow_def_of_pos hdpos]
    congr 1; simp [c]; ring
  rw [hdp, le_div_iff₀ hc]
  have hexp : c * x ≤ Real.exp (c * x) := by linarith [Real.add_one_le_exp (c * x)]
  have hmul := mul_le_mul_of_nonneg_right hexp (Real.exp_pos (-(c * x))).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
  linarith

private lemma abs_one_sub_bv (b : Bool) : |1 - bv b| ≤ 1 := by
  cases b <;> simp [bv]

private lemma abs_yT_le {n : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (σu : Bool) (σ : Pos n → Bool) (γ : Pos n) : |yT t σu σ γ| ≤ 1 := by
  unfold yT sp bv
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

private lemma pN_bounds {n : ℕ} (hd : 2 ≤ n + 1) : 0 ≤ pN n ∧ pN n ≤ 1 := by
  unfold pN
  have hd1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
  exact ⟨by positivity, div_le_one_of_le₀ hd1 (by positivity)⟩

private lemma norm_prod_sub_prod_weighted (m : ℕ) (A B : ℕ → ℂ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hA : ∀ k < m, ‖A k‖ ≤ ρ) (hB : ∀ k < m, ‖B k‖ ≤ 1) :
    ‖∏ k ∈ range m, A k - ∏ k ∈ range m, B k‖ ≤ ∑ j ∈ range m, ρ ^ j * ‖A j - B j‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.sum_range_succ]
      have hdecomp : (∏ k ∈ range m, A k) * A m - (∏ k ∈ range m, B k) * B m =
          (∏ k ∈ range m, A k - ∏ k ∈ range m, B k) * B m +
          (∏ k ∈ range m, A k) * (A m - B m) := by ring
      rw [hdecomp]
      have hih := ih (fun k hk => hA k (by omega)) (fun k hk => hB k (by omega))
      have hprodA : ‖∏ k ∈ range m, A k‖ ≤ ρ ^ m := by
        rw [norm_prod]
        calc ∏ k ∈ range m, ‖A k‖ ≤ ∏ _k ∈ range m, ρ :=
              Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun k hk => hA k (by
                have := Finset.mem_range.mp hk; omega))
          _ = ρ ^ m := by simp
      have hBm : ‖B m‖ ≤ 1 := hB m (Nat.lt_succ_self m)
      have h1 : ‖(∏ k ∈ range m, A k - ∏ k ∈ range m, B k) * B m‖ ≤
          ∑ j ∈ range m, ρ ^ j * ‖A j - B j‖ := by
        rw [norm_mul]
        calc ‖∏ k ∈ range m, A k - ∏ k ∈ range m, B k‖ * ‖B m‖
            ≤ (∑ j ∈ range m, ρ ^ j * ‖A j - B j‖) * 1 :=
              mul_le_mul hih hBm (norm_nonneg _) (Finset.sum_nonneg fun _ _ => by positivity)
          _ = ∑ j ∈ range m, ρ ^ j * ‖A j - B j‖ := mul_one _
      have h2 : ‖(∏ k ∈ range m, A k) * (A m - B m)‖ ≤ ρ ^ m * ‖A m - B m‖ := by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right hprodA (norm_nonneg _)
      exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-! ## Section 2: Layout, tree positions, `shortAt`, `promAt`, `cutAt`, and `sandI` -/

private lemma mem_pathsLen_iff {n : ℕ} :
    ∀ (k : ℕ) (p : Pos n), p ∈ SC.Phi.Layout2.pathsLen k ↔ p.length = k
  | 0, p => by
      cases p <;> simp [SC.Phi.Layout2.pathsLen]
  | k + 1, p => by
      cases p with
      | nil => simp [SC.Phi.Layout2.pathsLen]
      | cons i q =>
          simp only [SC.Phi.Layout2.pathsLen, List.mem_flatMap, List.mem_map, List.mem_finRange,
            true_and, List.cons.injEq, List.length_cons, Nat.add_right_cancel_iff]
          constructor
          · rintro ⟨j, q', hq', rfl, rfl⟩
            exact (mem_pathsLen_iff k q').mp hq'
          · intro hq
            exact ⟨i, q, (mem_pathsLen_iff k q).mpr hq, rfl, rfl⟩

private lemma mem_layoutAux_regular_iff {n : ℕ} {L b : ℕ} (hL : 1 ≤ L) :
    ∀ (f : ℕ) (t : PTree n), t.mx ≤ f → ∀ (r : Pos n),
      (r, PieceKind.regular) ∈ SC.Phi.Layout2.layoutAux L b f t ↔
        L ∣ r.length ∧ ∀ k ≤ r.length / L, ∃ sr, t.sub (r.take (k * L)) = some sr ∧ L + b + 2 ≤ sr.mn
  | 0, t, hmx, r => by
      have hmn0 : t.mn = 0 := by have := mn_le_mx t; omega
      simp only [SC.Phi.Layout2.layoutAux, List.mem_singleton, Prod.mk.injEq,
        SC.Phi.Layout2.blockKind]
      have hlt : ¬ (L + b + 2 ≤ t.mn) := by omega
      simp only [hlt, ↓reduceIte, reduceCtorEq, and_false, false_iff, not_and, not_forall]
      intro _
      refine ⟨0, Nat.zero_le _, ?_⟩
      simp [hmn0]
  | f + 1, t, hmx, r => by
      unfold SC.Phi.Layout2.layoutAux
      by_cases hreg : L + b + 2 ≤ t.mn
      · have hcond : 1 ≤ L ∧ L + b + 2 ≤ t.mn := ⟨hL, hreg⟩
        rw [if_pos hcond]
        simp only [List.mem_cons, Prod.mk.injEq, and_true, List.mem_flatMap]
        constructor
        · rintro (rfl | ⟨p, hp, hsub⟩)
          · refine ⟨dvd_zero L, fun k hk => ?_⟩
            have hk0 : k = 0 := by simpa using hk
            subst hk0; exact ⟨t, by simp, hreg⟩
          · have hplen : p.length = L := (mem_pathsLen_iff L p).mp hp
            cases ht : t.sub p with
            | none => simp [ht] at hsub
            | some s =>
                simp only [ht, List.mem_map, Prod.mk.injEq] at hsub
                rcases hsub with ⟨⟨q, kq⟩, hq, rfl, rfl⟩
                have hsmx : s.mx ≤ f := by
                  have := length_add_mx_sub_le p ht; omega
                obtain ⟨hdvdq, hallq⟩ := (mem_layoutAux_regular_iff hL f s hsmx q).mp hq
                refine ⟨by rw [List.length_append, hplen]; exact dvd_add dvd_rfl hdvdq, fun k hk => ?_⟩
                cases k with
                | zero => exact ⟨t, by simp, hreg⟩
                | succ j =>
                    have hqdiv : j ≤ q.length / L := by
                      have hlen' : (p ++ q).length = q.length + L := by
                        rw [List.length_append, hplen, add_comm]
                      rw [hlen', Nat.add_div_right _ (by omega)] at hk
                      omega
                    obtain ⟨sr, hsr, hmn⟩ := hallq j hqdiv
                    refine ⟨sr, ?_, hmn⟩
                    have htake : (p ++ q).take ((j + 1) * L) = p ++ q.take (j * L) := by
                      rw [List.take_append]
                      have h1 : p.take ((j + 1) * L) = p :=
                        List.take_of_length_le (by rw [hplen]; nlinarith)
                      have h2 : (j + 1) * L - p.length = j * L := by
                        rw [hplen, Nat.add_mul, one_mul, Nat.add_sub_cancel]
                      rw [h1, h2]
                    rw [htake, sub_append _ _ ht, hsr]
        · rintro ⟨hdvd, hall⟩
          by_cases hr0 : r = []
          · left; exact hr0
          · right
            have hrpos : 0 < r.length := List.length_pos_of_ne_nil hr0
            have hLr : L ≤ r.length := Nat.le_of_dvd hrpos hdvd
            let p := r.take L
            let q := r.drop L
            have hplen : p.length = L := by simp [p, min_eq_left hLr]
            have hrpq : p ++ q = r := List.take_append_drop L r
            have h1div : 1 ≤ r.length / L := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using hLr)
            obtain ⟨s, hs, hsmn⟩ := hall 1 h1div
            have hsp : t.sub p = some s := by simpa [p] using hs
            have hsmx : s.mx ≤ f := by have := length_add_mx_sub_le p hsp; omega
            refine ⟨p, (mem_pathsLen_iff L p).mpr hplen, ?_⟩
            simp only [hsp, List.mem_map, Prod.mk.injEq]
            refine ⟨(q, PieceKind.regular), ?_, hrpq, rfl⟩
            rw [mem_layoutAux_regular_iff hL f s hsmx q]
            refine ⟨?_, fun j hj => ?_⟩
            · have hqlen : q.length = r.length - L := List.length_drop
              rw [hqlen]
              exact Nat.dvd_sub hdvd dvd_rfl
            · have hj1 : j + 1 ≤ r.length / L := by
                rw [Nat.le_div_iff_mul_le (by omega)] at hj ⊢
                rw [List.length_drop] at hj
                rw [Nat.add_mul, one_mul]
                omega
              obtain ⟨sr, hsr, hmn⟩ := hall (j + 1) hj1
              refine ⟨sr, ?_, hmn⟩
              have htake : r.take ((j + 1) * L) = p ++ q.take (j * L) := by
                conv_lhs => rw [← hrpq]
                rw [List.take_append]
                have h1 : p.take ((j + 1) * L) = p :=
                  List.take_of_length_le (by rw [hplen]; nlinarith)
                have h2 : (j + 1) * L - p.length = j * L := by
                  rw [hplen, Nat.add_mul, one_mul, Nat.add_sub_cancel]
                rw [h1, h2]
              rw [htake, sub_append _ _ hsp] at hsr
              exact hsr
      · have hcond : ¬ (1 ≤ L ∧ L + b + 2 ≤ t.mn) := fun h => hreg h.2
        rw [if_neg hcond]
        simp only [List.mem_singleton, Prod.mk.injEq, reduceCtorEq, and_false, false_iff,
          not_and, not_forall]
        intro _
        refine ⟨0, Nat.zero_le _, ?_⟩
        simp [hreg]

private lemma mem_regRootsT0_iff {n : ℕ} {L b : ℕ} (hL : 1 ≤ L) (T0 : PTree n) (r : Pos n) :
    r ∈ regRootsT0 L b T0 ↔
      L ∣ r.length ∧ ∀ k ≤ r.length / L, ∃ sr, T0.sub (r.take (k * L)) = some sr ∧ L + b + 2 ≤ sr.mn := by
  have hmem : r ∈ regRootsT0 L b T0 ↔ (r, PieceKind.regular) ∈ SC.Phi.Layout2.layoutT0 L b T0 := by
    unfold regRootsT0
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq]
    constructor
    · rintro ⟨⟨x, k⟩, ⟨hx, rfl⟩, rfl⟩; exact hx
    · intro hx; exact ⟨(r, PieceKind.regular), ⟨hx, rfl⟩, rfl⟩
  rw [hmem, SC.Phi.Layout2.layoutT0]
  exact mem_layoutAux_regular_iff hL T0.mx T0 le_rfl r

private lemma regRootsT0_sub {n : ℕ} {L b : ℕ} (hL : 1 ≤ L) {T0 : PTree n} {r : Pos n}
    (hr : r ∈ regRootsT0 L b T0) :
    L ∣ r.length ∧ ∃ sr, T0.sub r = some sr ∧ L + b + 2 ≤ sr.mn := by
  obtain ⟨hdvd, hall⟩ := (mem_regRootsT0_iff hL T0 r).mp hr
  obtain ⟨sr, hsr, hmn⟩ := hall (r.length / L) le_rfl
  rw [Nat.div_mul_cancel hdvd, List.take_length] at hsr
  exact ⟨hdvd, sr, hsr, hmn⟩

private lemma regRootsT0_prefix_closed {n : ℕ} {L b : ℕ} (hL : 1 ≤ L) {T0 : PTree n}
    {u δ : Pos n} (hu : L ∣ u.length) (hmem : u ++ δ ∈ regRootsT0 L b T0) :
    u ∈ regRootsT0 L b T0 := by
  obtain ⟨_, hall⟩ := (mem_regRootsT0_iff hL T0 (u ++ δ)).mp hmem
  rw [mem_regRootsT0_iff hL T0 u]
  refine ⟨hu, fun k hk => ?_⟩
  have hkle : k * L ≤ u.length := (Nat.le_div_iff_mul_le (by omega)).mp hk
  have hk' : k ≤ (u ++ δ).length / L :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [List.length_append]; omega)
  obtain ⟨sr, hsr, hmn⟩ := hall k hk'
  rw [List.take_append_of_le_length hkle] at hsr
  exact ⟨sr, hsr, hmn⟩

private lemma regRootsT0_prefix_mn {n : ℕ} {L b : ℕ} (hL : 1 ≤ L) {T0 : PTree n}
    {v s p : Pos n} (hv : v ∈ regRootsT0 L b T0) (hs : s.length ≤ L) (hp : p <+: v ++ s) :
    ∃ sp, T0.sub p = some sp ∧ b + 2 ≤ sp.mn := by
  obtain ⟨hdvd, hall⟩ := (mem_regRootsT0_iff hL T0 v).mp hv
  by_cases hpv : p.length ≤ v.length
  · have hp_pre : p <+: v := by
      have h1 := List.prefix_iff_eq_take.mp hp
      rw [List.take_append_of_le_length hpv] at h1
      rw [h1]; exact List.take_prefix _ _
    set k := p.length / L
    have hk : k ≤ v.length / L := Nat.div_le_div_right hpv
    obtain ⟨sr, hsr, hmn⟩ := hall k hk
    have htake : v.take (k * L) = p.take (k * L) := by
      have h1 := List.prefix_iff_eq_take.mp hp_pre
      conv_rhs => rw [h1]
      rw [List.take_take, min_eq_left (Nat.div_mul_le_self p.length L)]
    rw [htake] at hsr
    have hdroplen : (p.drop (k * L)).length ≤ L := by
      rw [List.length_drop]
      have hmod := Nat.mod_lt p.length (by omega : 0 < L)
      have hdm : k * L + p.length % L = p.length := by
        simpa [k, mul_comm] using Nat.div_add_mod p.length L
      omega
    obtain ⟨sp, hsp, hmn'⟩ := sub_of_le_mn (t := sr) (p.drop (k * L)) (by omega)
    refine ⟨sp, ?_, by omega⟩
    rw [← List.take_append_drop (k * L) p, sub_append _ _ hsr, hsp]
  · obtain ⟨sv, hsv, hmnv⟩ := (regRootsT0_sub hL hv).2
    have hv_pre : v <+: p := by
      have h1 := List.prefix_iff_eq_take.mp hp
      have h2 : p.take v.length = v := by
        rw [h1, List.take_take, min_eq_left (by omega : v.length ≤ p.length),
          List.take_append_of_le_length le_rfl, List.take_length]
      rw [← h2]; exact List.take_prefix _ _
    rcases hv_pre with ⟨d, rfl⟩
    have hdlen : d.length ≤ L := by
      have hle := hp.length_le
      simp only [List.length_append] at hle
      omega
    obtain ⟨sp, hsp, hmn'⟩ := sub_of_le_mn (t := sv) d (by omega)
    refine ⟨sp, ?_, by omega⟩
    rw [sub_append _ _ hsv, hsp]

private lemma isRegOf_mem_regRootsT0 {n : ℕ} {L b : ℕ} {T0 : PTree n} {stopped : Pos n → Bool}
    {r : Pos n} (h : isRegOf L b T0 stopped r = true) : r ∈ regRootsT0 L b T0 := by
  unfold isRegOf SC.Phi.Layout2.inheritLayout at h
  simp only [decide_eq_true_eq, List.mem_map, List.mem_filter] at h
  rcases h with ⟨q, ⟨hq, _⟩, hmap⟩
  split_ifs at hmap with hsq
  · simp at hmap
  · subst hmap
    unfold regRootsT0
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq]
    exact ⟨(r, PieceKind.regular), ⟨hq, rfl⟩, rfl⟩

private lemma isRegOf_no_prefix_stopped {n : ℕ} {L b : ℕ} {T0 : PTree n} {stopped : Pos n → Bool}
    {v : Pos n} (h : isRegOf L b T0 stopped v = true) :
    ∀ u ∈ regRootsT0 L b T0, u <+: v → stopped u = false := by
  unfold isRegOf SC.Phi.Layout2.inheritLayout at h
  simp only [decide_eq_true_eq, List.mem_map, List.mem_filter] at h
  rcases h with ⟨⟨q1, q2⟩, ⟨hq, hfilt⟩, hmap⟩
  split_ifs at hmap with hsq
  · simp at hmap
  · simp only [Prod.mk.injEq] at hmap
    rcases hmap with ⟨rfl, rfl⟩
    intro u hu hpre
    by_cases huv : u = q1
    · subst huv; exact Bool.eq_false_iff.mpr hsq
    · simp only [Bool.not_eq_true', List.any_eq_false] at hfilt
      have hu_mem : (u, PieceKind.regular) ∈ SC.Phi.Layout2.layoutT0 L b T0 := by
        unfold regRootsT0 at hu
        simp only [List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq] at hu
        rcases hu with ⟨⟨x, k⟩, ⟨hx, rfl⟩, rfl⟩; exact hx
      cases hsu : stopped u with
      | false => rfl
      | true =>
          exfalso
          have hbad := hfilt (u, PieceKind.regular) hu_mem
          simp [hsu, hpre, huv] at hbad

private lemma stoppedFn_eq_true_iff {n L b : ℕ} {T0 : PTree n} {W θ : Pos n → ℝ} {v : Pos n} :
    stoppedFn L b T0 W θ v = true ↔ v ∈ stopSet L b T0 W θ := by
  unfold stoppedFn; simp

private lemma stoppedFn_eq_false_iff {n L b : ℕ} {T0 : PTree n} {W θ : Pos n → ℝ} {v : Pos n} :
    stoppedFn L b T0 W θ v = false ↔ v ∉ stopSet L b T0 W θ := by
  unfold stoppedFn; simp

private lemma mem_stopSet_iff {n L b : ℕ} {T0 : PTree n} {W θ : Pos n → ℝ} {v : Pos n} :
    v ∈ stopSet L b T0 W θ ↔ v ∈ regRootsT0 L b T0 ∧ isReached L b T0 W θ v ∧ θ v ≤ W v := by
  unfold stopSet; simp

private lemma isRegOf_reached_lt {n : ℕ} {L b : ℕ} {T0 : PTree n} {W θ : Pos n → ℝ}
    {v : Pos n} (h : isRegOf L b T0 (stoppedFn L b T0 W θ) v = true) :
    v ∈ regRootsT0 L b T0 ∧ isReached L b T0 W θ v ∧ W v < θ v := by
  have hv_mem : v ∈ regRootsT0 L b T0 := isRegOf_mem_regRootsT0 h
  have hnostop := isRegOf_no_prefix_stopped h
  have hlt_all : ∀ k : ℕ, ∀ u ∈ regRootsT0 L b T0, u.length ≤ k → u <+: v → W u < θ u := by
    intro k
    induction k with
    | zero =>
        intro u hu hlen hpre
        by_contra hge
        push Not at hge
        have hreach : isReached L b T0 W θ u := by
          refine ⟨hu, fun u' _ hpre' hne' => ?_⟩
          have hu0 : u = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hu0
          exact absurd (List.prefix_nil.mp hpre') hne'
        have huS : u ∈ stopSet L b T0 W θ := by
          unfold stopSet; simp only [Finset.mem_filter]; exact ⟨hu, hreach, hge⟩
        have hst : stoppedFn L b T0 W θ u = true := stoppedFn_eq_true_iff.mpr huS
        rw [hnostop u hu hpre] at hst; exact Bool.false_ne_true hst
    | succ k ih =>
        intro u hu hlen hpre
        by_contra hge
        push Not at hge
        have hreach : isReached L b T0 W θ u := by
          refine ⟨hu, fun u' hu' hpre' hne' => ?_⟩
          have hlt' : u'.length < u.length := by
            have hle := hpre'.length_le
            rcases lt_or_eq_of_le hle with hlt | heq
            · exact hlt
            · exfalso; apply hne'
              have := List.prefix_iff_eq_take.mp hpre'
              rw [heq, List.take_length] at this
              exact this
          exact ih u' hu' (by omega) (hpre'.trans hpre)
        have huS : u ∈ stopSet L b T0 W θ := by
          unfold stopSet; simp only [Finset.mem_filter]; exact ⟨hu, hreach, hge⟩
        have hst : stoppedFn L b T0 W θ u = true := stoppedFn_eq_true_iff.mpr huS
        rw [hnostop u hu hpre] at hst; exact Bool.false_ne_true hst
  refine ⟨hv_mem, ⟨hv_mem, fun u hu hpre _ => hlt_all u.length u hu le_rfl hpre⟩,
    hlt_all v.length v hv_mem le_rfl (List.prefix_refl v)⟩

private lemma isReached_shell {n : ℕ} {L b : ℕ} (hL : 1 ≤ L) {T0 : PTree n} {W θ : Pos n → ℝ}
    {v s : Pos n} (hv : isRegOf L b T0 (stoppedFn L b T0 W θ) v = true) (hs : s.length = L)
    (hu : v ++ s ∈ regRootsT0 L b T0) : isReached L b T0 W θ (v ++ s) := by
  obtain ⟨hv_mem, hreachv, hltv⟩ := isRegOf_reached_lt hv
  obtain ⟨k, hvlen⟩ := (regRootsT0_sub hL hv_mem).1
  refine ⟨hu, fun u' hu' hpre' hne' => ?_⟩
  obtain ⟨j, hu'len⟩ := (regRootsT0_sub hL hu').1
  have hlt : u'.length < v.length + L := by
    have hle := hpre'.length_le
    rw [List.length_append, hs] at hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exfalso; apply hne'
      have heq' : u'.length = (v ++ s).length := by rw [List.length_append, hs]; exact heq
      have := List.prefix_iff_eq_take.mp hpre'
      rw [heq', List.take_length] at this
      exact this
  have hjk : j ≤ k := by
    have : L * j < L * (k + 1) := by linarith
    have : j < k + 1 := (Nat.mul_lt_mul_left (by omega : 0 < L)).mp this
    omega
  have hle_v : u'.length ≤ v.length := by rw [hu'len, hvlen]; exact Nat.mul_le_mul_left L hjk
  have hu'v : u' <+: v := by
    have h1 := List.prefix_iff_eq_take.mp hpre'
    rw [List.take_append_of_le_length hle_v] at h1
    rw [h1]; exact List.take_prefix _ _
  by_cases heq : u' = v
  · subst heq; exact hltv
  · exact hreachv.2 u' hu' hu'v heq

private lemma notBelowOv_append_shell {n : ℕ} {L b : ℕ} (hL : 1 ≤ L) {T0 : PTree n}
    {stopped : Pos n → Bool} {ov : Option (Pos n × ℝ)} (hov : OvOK L b T0 stopped ov)
    {v : Pos n} (hreg : isRegOf L b T0 stopped v = true) (hnb : NotBelowOv ov v)
    (hne : ∀ a pa, ov = some (a, pa) → v ≠ a) {s : Pos n} (hs : s.length = L) :
    NotBelowOv ov (v ++ s) := by
  intro a pa hova ⟨hapre, hane⟩
  obtain ⟨_, ⟨m, _, halen, _⟩⟩ := hov a pa hova
  obtain ⟨k, hvlen⟩ := (regRootsT0_sub hL (isRegOf_mem_regRootsT0 hreg)).1
  have halt : a.length < v.length + L := by
    have hle := hapre.length_le
    rw [List.length_append, hs] at hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exfalso; apply hane
      have heq' : a.length = (v ++ s).length := by rw [List.length_append, hs]; exact heq
      have := List.prefix_iff_eq_take.mp hapre
      rw [heq', List.take_length] at this
      exact this
  by_cases hle : a.length ≤ v.length
  · have haprev : a <+: v := by
      have h1 := List.prefix_iff_eq_take.mp hapre
      rw [List.take_append_of_le_length hle] at h1
      rw [h1]; exact List.take_prefix _ _
    exact hnb a pa hova ⟨haprev, Ne.symm (hne a pa hova)⟩
  · have hlt1 : k < m := by nlinarith
    have hlt2 : m < k + 1 := by nlinarith
    omega

private lemma prom_promAt {n : ℕ} : ∀ (T : PTree n) (st : Pos n → Bool), Prom T (promAt T st)
  | .leaf, _ => Prom.refl .leaf
  | .node c, st => by
      unfold promAt
      split_ifs with h
      · obtain ⟨i, hleaf, _⟩ := h
        have hci : c i = .leaf := by
          cases hc : c i with
          | leaf => rfl
          | node _ => simp [isLeaf, hc] at hleaf
        exact Prom.cut c i hci
      · exact Prom.node c _ (fun i => prom_promAt (c i) (fun δ => st (i :: δ)))

private lemma short_shortAt {n : ℕ} (b : ℕ) :
    ∀ (T : PTree n) (stopped : Pos n → Bool),
      (∀ p s, stopped p = true → T.sub p = some s → b + 1 ≤ s.mn) →
      Short b 0 T (shortAt b T stopped)
  | .leaf, _, _ => Short.refl 0 .leaf
  | .node c, stopped, h => by
      unfold shortAt
      split_ifs with hst
      · exact Short.stop (.node c) (h [] (.node c) hst (sub_nil _))
      · refine Short.node0 c _ (fun i => short_shortAt b (c i) (fun δ => stopped (i :: δ)) ?_)
        intro p s hp hsub
        exact h (i :: p) s hp (by simpa [sub_cons] using hsub)

private lemma shortAt_false {n : ℕ} (b : ℕ) :
    ∀ (T : PTree n) (stopped : Pos n → Bool), (∀ p, stopped p = false) → shortAt b T stopped = T
  | .leaf, _, _ => rfl
  | .node c, stopped, hf => by
      simp only [shortAt, hf [], Bool.false_eq_true, ↓reduceIte]
      congr 1; funext i
      exact shortAt_false b (c i) (fun δ => stopped (i :: δ)) (fun δ => hf (i :: δ))

private lemma shortAt_sub_of_not_stopped {n : ℕ} (b : ℕ) :
    ∀ (u : Pos n) (T : PTree n) (stopped : Pos n → Bool),
      (∀ p, p <+: u → p ≠ u → stopped p = false) →
      (shortAt b T stopped).sub u = (T.sub u).map (fun su => shortAt b su (fun δ => stopped (u ++ δ)))
  | [], T, stopped, _ => by simp
  | i :: u', .leaf, _, _ => by simp [shortAt, PTree.sub]
  | i :: u', .node c, stopped, hns => by
      have h0 : stopped [] = false := hns [] List.nil_prefix (by simp)
      conv_lhs => unfold shortAt
      simp only [h0, Bool.false_eq_true, ↓reduceIte, sub_cons]
      exact shortAt_sub_of_not_stopped b u' (c i) (fun δ => stopped (i :: δ)) fun p hp hne =>
        hns (i :: p) (List.cons_prefix_cons.mpr ⟨rfl, hp⟩) (by simp [hne])

private lemma promAt_sub {n : ℕ} :
    ∀ (u : Pos n) (T : PTree n) (st : Pos n → Bool),
      (∀ k < u.length, ∀ s', T.sub (u.take k) = some s' → 2 ≤ s'.mn) →
      (promAt T st).sub u = (T.sub u).map (fun su => promAt su (fun δ => st (u ++ δ)))
  | [], T, st, _ => by simp
  | i :: u', T, st, hmn => by
      have h0 : 2 ≤ T.mn := hmn 0 (by simp) T (by simp)
      obtain ⟨c, rfl⟩ := mn_pos_iff.mp (by omega : 1 ≤ T.mn)
      have hnocut : ¬ (∃ j, isLeaf (c j) = true ∧ st [j] = true) := by
        rintro ⟨j, hleaf, _⟩
        have hcj : c j = .leaf := by
          cases hc : c j with
          | leaf => rfl
          | node _ => simp [isLeaf, hc] at hleaf
        have := mn_node_le c j
        rw [hcj, mn_leaf] at this
        omega
      conv_lhs => unfold promAt
      rw [if_neg hnocut, sub_cons, sub_cons]
      refine promAt_sub u' (c i) (fun δ => st (i :: δ)) fun k hk s' hs' => ?_
      exact hmn (k + 1) (by simp; omega) s' (by simpa [List.take_succ_cons, sub_cons] using hs')

private lemma mn_le_length_of_mem_leaves {n : ℕ} :
    ∀ (T : PTree n) (γ : Pos n), γ ∈ leaves T → T.mn ≤ γ.length
  | .leaf, γ, hγ => by simp [leaves] at hγ; subst hγ; simp
  | .node c, γ, hγ => by
      simp only [leaves, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at hγ
      rcases hγ with ⟨i, δ, hδ, rfl⟩
      have h1 := mn_le_length_of_mem_leaves (c i) δ hδ
      have h2 := mn_node_le c i
      simp only [List.length_cons]
      omega

private lemma mem_leaves_cutAt {n : ℕ} :
    ∀ (d : Pos n) (T : PTree n) (γ : Pos n), γ ∈ leaves (cutAt T d) → γ = d ∨ γ ∈ leaves T
  | [], _, γ, hγ => by simp [cutAt, leaves] at hγ; left; exact hγ
  | _ :: _, .leaf, γ, hγ => by right; simpa [cutAt] using hγ
  | i :: d', .node c, γ, hγ => by
      simp only [cutAt, leaves, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_image] at hγ
      rcases hγ with ⟨j, δ, hδ, rfl⟩
      by_cases hij : j = i
      · subst hij
        rw [if_pos rfl] at hδ
        rcases mem_leaves_cutAt d' (c j) δ hδ with rfl | hmem
        · left; rfl
        · right
          simp only [leaves, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
          exact ⟨j, δ, hmem, rfl⟩
      · rw [if_neg hij] at hδ
        right
        simp only [leaves, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨j, δ, hδ, rfl⟩

private lemma le_mn_cutAt {n : ℕ} :
    ∀ (t : PTree n) (d : Pos n), min t.mn d.length ≤ (cutAt t d).mn
  | _, [] => by simp [cutAt]
  | .leaf, _ :: _ => by simp [cutAt]
  | .node c, i :: p => by
      simp only [cutAt, List.length_cons]
      have h1 : 1 ≤ (node c).mn := one_le_mn_node c
      have hch : ∀ j : Fin (n + 1),
          min (node c).mn (p.length + 1) - 1 ≤ (if j = i then cutAt (c j) p else c j).mn := by
        intro j
        have hle := mn_node_le c j
        split_ifs with hj
        · subst hj; have := le_mn_cutAt (c j) p; omega
        · omega
      have := le_mn_node hch
      omega

private lemma sub_cutAt_self {n : ℕ} :
    ∀ (t : PTree n) (a : Pos n) (s : PTree n), t.sub a = some s → (cutAt t a).sub a = some leaf
  | _, [], _, _ => by simp [cutAt]
  | .leaf, _ :: _, _, h => by simp [PTree.sub] at h
  | .node c, i :: p, s, h => by
      simp only [PTree.sub] at h
      simp only [cutAt, PTree.sub, ↓reduceIte]
      exact sub_cutAt_self (c i) p s h

private lemma sub_cutAt_prefix {n : ℕ} :
    ∀ (t : PTree n) (v d : Pos n) (s : PTree n),
      t.sub v = some s → (cutAt t (v ++ d)).sub v = some (cutAt s d)
  | t, [], d, s, h => by simp only [PTree.sub, Option.some.injEq] at h; subst h; simp
  | .leaf, _ :: _, _, _, h => by simp [PTree.sub] at h
  | .node c, i :: v', d, s, h => by
      simp only [PTree.sub] at h
      simp only [List.cons_append, cutAt, PTree.sub, ↓reduceIte]
      exact sub_cutAt_prefix (c i) v' d s h

private lemma sub_cutAt_incomp {n : ℕ} :
    ∀ (v : Pos n) (t : PTree n) (a : Pos n),
      ¬ (a <+: v) → ¬ (v <+: a) → (cutAt t a).sub v = t.sub v
  | [], _, _, _, hva => absurd List.nil_prefix hva
  | _ :: _, _, [], hav, _ => absurd List.nil_prefix hav
  | _ :: _, .leaf, _ :: _, _, _ => by simp [cutAt, PTree.sub]
  | i :: v', .node c, j :: a', hav, hva => by
      simp only [cutAt, PTree.sub]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        exact sub_cutAt_incomp v' (c i) a'
          (fun h => hav (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
          (fun h => hva (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
      · simp [hij]

private lemma tf_ov_eq_none_of_incomp {n : ℕ} (T : PTree n) (σ : Pos n → Bool)
    (a : Pos n) (pa : ℝ) (v : Pos n) (hav : ¬ (a <+: v)) (hva : ¬ (v <+: a)) :
    tf T σ (some (a, pa)) v = tf T σ none v := by
  simp only [tf, tvO, tv, Bridge.occ, sub_cutAt_incomp v T a hav hva]
  cases T.sub v with
  | none => rfl
  | some sv =>
      dsimp only
      congr 1; funext δ
      have hne : v ++ δ ≠ a := fun h => hva ⟨δ, h⟩
      simp [hne]

private lemma val_mem_sandI_of_leaves {n : ℕ} (hd : 2 ≤ n + 1) :
    ∀ (h : ℕ), 1 ≤ h → ∀ (T : PTree n) (σ : Pos n → ℝ),
      (∀ γ, 0 ≤ σ γ ∧ σ γ ≤ 1) →
      (∀ γ ∈ leaves T, γ.length < h → σ γ ∈ SCAng.sandI (n + 1) h) →
      Bridge.val T σ ∈ SCAng.sandI (n + 1) h
  | 0, hh, _, _, _, _ => by omega
  | 1, _, .leaf, σ, _, hleaf => hleaf [] (by simp [leaves]) (by simp)
  | 1, _, .node c, σ, hσ, _ => by
      simp only [Bridge.val]
      have h := SCAng.fwdV_mem_uIcc hd ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
        (q := fun i => Bridge.val (c i) (fun δ => σ (i :: δ))) fun i => by
          rw [Set.uIcc_of_le zero_le_one]
          exact Bridge.val_mem hd (c i) _ (fun _ => hσ _)
      rw [SCAng.fwd_one hd] at h
      rw [SCAng.sandI_one]
      exact h
  | h + 2, _, .leaf, σ, _, hleaf => hleaf [] (by simp [leaves]) (by simp)
  | h + 2, _, .node c, σ, hσ, hleaf => by
      simp only [Bridge.val]
      have hsub := SCAng.fwdV_mem_uIcc hd (SCAng.iter_mem hd (h + 1)) (SCAng.iter_mem hd h)
        (q := fun i => Bridge.val (c i) (fun δ => σ (i :: δ))) fun i => by
          rw [← SCAng.sandI_succ]
          refine val_mem_sandI_of_leaves hd (h + 1) (by omega) (c i) (fun δ => σ (i :: δ))
            (fun _ => hσ _) fun γ hγ hlen => ?_
          have hmem : i :: γ ∈ leaves (.node c) := by
            simp only [leaves, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
            exact ⟨i, γ, hγ, rfl⟩
          exact SCAng.sand_nested hd (by omega) (hleaf (i :: γ) hmem (by simp; omega))
      rw [SCAng.iter_succ' (d := n + 1) (h + 1), SCAng.iter_succ' (d := n + 1) h] at hsub
      rw [SCAng.sandI_succ]
      exact hsub

private lemma tf_mem_sandI {n : ℕ} (hd : 2 ≤ n + 1) {h : ℕ} (hh : 1 ≤ h)
    {T : PTree n} {σ : Pos n → Bool} {ov : Option (Pos n × ℝ)} {u : Pos n} {su : PTree n}
    (hsub : T.sub u = some su) (hmn : h ≤ su.mn) (hnb : NotBelowOv ov u)
    (hpa : ∀ a pa, ov = some (a, pa) → pa = pN n) :
    tf T σ ov u ∈ SCAng.sandI (n + 1) h := by
  have hsp : ∀ γ, 0 ≤ sp σ γ ∧ sp σ γ ≤ 1 := fun γ => by unfold sp bv; split_ifs <;> norm_num
  cases ov with
  | none =>
      simp only [tf, tv, Bridge.occ, hsub]
      refine val_mem_sandI_of_leaves hd h hh su _ (fun _ => hsp _) fun γ hγ hlen => ?_
      have := mn_le_length_of_mem_leaves su γ hγ
      omega
  | some p =>
      rcases p with ⟨a, pa⟩
      have hpa' : pa = pN n := hpa a pa rfl
      subst hpa'
      by_cases hua : u <+: a
      · rcases hua with ⟨d, rfl⟩
        simp only [tf, tvO, Bridge.occ, sub_cutAt_prefix T u d su hsub]
        refine val_mem_sandI_of_leaves hd h hh (cutAt su d) _ (fun δ => ?_) (fun γ hγ hlen => ?_)
        · split_ifs
          · exact pN_bounds hd
          · exact hsp _
        · rcases mem_leaves_cutAt d su γ hγ with rfl | hmem
          · simp only [↓reduceIte]
            exact SCAng.sand_fixed hd hh
          · have := mn_le_length_of_mem_leaves su γ hmem
            omega
      · have hau : ¬ (a <+: u) := fun hpre => by
          by_cases heq : a = u
          · exact hua (heq ▸ List.prefix_refl u)
          · exact hnb a (pN n) rfl ⟨hpre, heq⟩
        rw [tf_ov_eq_none_of_incomp T σ a (pN n) u hau hua]
        simp only [tf, tv, Bridge.occ, hsub]
        refine val_mem_sandI_of_leaves hd h hh su _ (fun _ => hsp _) fun γ hγ hlen => ?_
        have := mn_le_length_of_mem_leaves su γ hγ
        omega

private lemma shell_sub_prom_and_act {n : ℕ} {L b : ℕ} (hL : 1 ≤ L) (hb : 2 ≤ b)
    {T0 : PTree n} {W θ : Pos n → ℝ} {v s : Pos n}
    (hv : isRegOf L b T0 (stoppedFn L b T0 W θ) v = true) (hs : s.length ≤ L)
    (st : Pos n → Bool) :
    ∃ su, T0.sub (v ++ s) = some su ∧ b + 2 ≤ su.mn ∧
      (promAt T0 st).sub (v ++ s) = some (promAt su (fun δ => st ((v ++ s) ++ δ))) ∧
      let su_s := shortAt b su (fun δ => stoppedFn L b T0 W θ ((v ++ s) ++ δ))
      (shortAt b T0 (stoppedFn L b T0 W θ)).sub (v ++ s) = some su_s ∧
        Short b 0 su su_s ∧ b + 1 ≤ su_s.mn ∧
        (actT b T0 (stoppedFn L b T0 W θ) st).sub (v ++ s) =
          some (promAt su_s (fun δ => st ((v ++ s) ++ δ))) := by
  set stopped := stoppedFn L b T0 W θ
  have hv_mem : v ∈ regRootsT0 L b T0 := isRegOf_mem_regRootsT0 hv
  have hnostop := isRegOf_no_prefix_stopped hv
  obtain ⟨k, hvlen⟩ := (regRootsT0_sub hL hv_mem).1
  have hpre_ns : ∀ p, p <+: v ++ s → p ≠ v ++ s → stopped p = false := by
    intro p hp hne
    by_cases hp_reg : p ∈ regRootsT0 L b T0
    · obtain ⟨j, hplen⟩ := (regRootsT0_sub hL hp_reg).1
      have hplt : p.length < v.length + L := by
        have hle := hp.length_le
        rw [List.length_append] at hle
        rcases lt_or_eq_of_le hle with hlt | heq
        · omega
        · exfalso; apply hne
          have heq' : p.length = (v ++ s).length := by rw [List.length_append]; exact heq
          have := List.prefix_iff_eq_take.mp hp
          rw [heq', List.take_length] at this
          exact this
      have hjk : j ≤ k := by
        have : L * j < L * (k + 1) := by linarith
        have : j < k + 1 := (Nat.mul_lt_mul_left (by omega : 0 < L)).mp this
        omega
      have hpv_len : p.length ≤ v.length := by rw [hplen, hvlen]; exact Nat.mul_le_mul_left L hjk
      have hpv : p <+: v := by
        have h1 := List.prefix_iff_eq_take.mp hp
        rw [List.take_append_of_le_length hpv_len] at h1
        rw [h1]; exact List.take_prefix _ _
      exact hnostop p hp_reg hpv
    · rw [stoppedFn_eq_false_iff, mem_stopSet_iff]
      exact fun h => hp_reg h.1
  have hmn_stop : ∀ p sq, stopped p = true → T0.sub p = some sq → b + 1 ≤ sq.mn := by
    intro p sq hp hsub
    have hreg : p ∈ regRootsT0 L b T0 := (mem_stopSet_iff.mp (stoppedFn_eq_true_iff.mp hp)).1
    obtain ⟨sq', hsq', hmn'⟩ := (regRootsT0_sub hL hreg).2
    rw [hsub] at hsq'; cases hsq'; omega
  obtain ⟨su, hsu, hmnu⟩ := regRootsT0_prefix_mn hL hv_mem hs (List.prefix_refl (v ++ s))
  have hprom0 : (promAt T0 st).sub (v ++ s) = some (promAt su (fun δ => st ((v ++ s) ++ δ))) := by
    rw [promAt_sub (v ++ s) T0 st, hsu]; rfl
    intro j hj s' hs'
    obtain ⟨sp, hsp, hmn⟩ := regRootsT0_prefix_mn hL hv_mem hs (List.take_prefix j (v ++ s))
    rw [hs'] at hsp; cases hsp; omega
  set su_s := shortAt b su (fun δ => stopped ((v ++ s) ++ δ))
  have hsub_s : (shortAt b T0 stopped).sub (v ++ s) = some su_s := by
    rw [shortAt_sub_of_not_stopped b (v ++ s) T0 stopped hpre_ns, hsu]; rfl
  have hsh_u : Short b 0 su su_s := short_shortAt b su _ fun δ sq hst hsq =>
    hmn_stop ((v ++ s) ++ δ) sq hst (by rw [sub_append _ _ hsu, hsq])
  have hmn_s : b + 1 ≤ su_s.mn := by
    have := mn_short hsh_u; omega
  have hprom_act : (actT b T0 stopped st).sub (v ++ s) =
      some (promAt su_s (fun δ => st ((v ++ s) ++ δ))) := by
    unfold actT
    rw [promAt_sub (v ++ s) (shortAt b T0 stopped) st, hsub_s]; rfl
    intro j hj s' hs'
    have hpre_j : (v ++ s).take j <+: v ++ s := List.take_prefix j (v ++ s)
    have hne_j : (v ++ s).take j ≠ v ++ s := by
      intro heq; have := congrArg List.length heq
      rw [List.length_take, min_eq_left hj.le] at this; omega
    obtain ⟨sp, hsp, hmn⟩ := regRootsT0_prefix_mn hL hv_mem hs hpre_j
    have hsub_j := shortAt_sub_of_not_stopped b ((v ++ s).take j) T0 stopped fun p hp hpne =>
      hpre_ns p (hp.trans hpre_j) (fun heq => hne_j (by
        have hlen := hp.length_le; rw [heq] at hlen
        have := List.prefix_iff_eq_take.mp hpre_j
        have hlen2 : ((v ++ s).take j).length = (v ++ s).length :=
          le_antisymm hpre_j.length_le hlen
        rw [List.length_take, min_eq_left hj.le] at hlen2; omega))
    rw [hsp] at hsub_j
    simp only [Option.map_some] at hsub_j
    rw [hs'] at hsub_j; cases hsub_j
    have hsh_j : Short b 0 sp (shortAt b sp (fun δ => stopped ((v ++ s).take j ++ δ))) :=
      short_shortAt b sp _ fun δ sq hst hsq =>
        hmn_stop ((v ++ s).take j ++ δ) sq hst (by rw [sub_append _ _ hsp, hsq])
    have := mn_short hsh_j; omega
  exact ⟨su, hsu, hmnu, hprom0, hsub_s, hsh_u, hmn_s, hprom_act⟩

/-! ## Section 3: `(Z3)` subtree bound, `(Z4)` unfolding, `z4Q` product, and MVT -/

private lemma stopSet_antichain {n : ℕ} {L b : ℕ} {T0 : PTree n} {W θ : Pos n → ℝ}
    {y₁ y₂ : Pos n} (h₁ : y₁ ∈ stopSet L b T0 W θ) (h₂ : y₂ ∈ stopSet L b T0 W θ)
    (hne : y₁ ≠ y₂) : ¬ (y₁ <+: y₂) := by
  intro hpre
  simp only [stopSet, Finset.mem_filter] at h₁ h₂
  have hlt := h₂.2.1.2 y₁ h₁.1 hpre hne
  linarith [h₁.2.2]

private lemma z3_sub_le_two {n : ℕ} (hd : 2 ≤ n + 1) {Blast L b : ℕ} {lam σ : ℝ}
    (hσ4 : σ / 4 ≤ lam) {T0 : PTree n} {Ostar : Finset ℕ} {mult : ℕ → ℕ}
    {isWit : Pos n → ℕ → Prop} {θ : Pos n → ℝ} (hTh : ThOK θ)
    {u : Pos n} (hu : u ∈ regRootsT0 L b T0)
    (hreach : isReached L b T0 (z1W (n + 1) Blast lam T0 Ostar mult isWit) θ u) :
    ∑ y ∈ (stopSet L b T0 (z1W (n + 1) Blast lam T0 Ostar mult isWit) θ).filter (fun y => u <+: y),
      dpow n ((1 - σ / 4) * ((y.length - u.length : ℕ) : ℝ)) ≤ 2 := by
  classical
  set W := z1W (n + 1) Blast lam T0 Ostar mult isWit
  set S := stopSet L b T0 W θ
  have hmono : ∑ y ∈ S.filter (fun y => u <+: y),
      dpow n ((1 - σ / 4) * ((y.length - u.length : ℕ) : ℝ)) ≤
      ∑ y ∈ S.filter (fun y => u <+: y),
        dpow n ((1 - lam) * ((y.length - u.length : ℕ) : ℝ)) := by
    refine Finset.sum_le_sum fun y _ => dpow_mono hd ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  refine hmono.trans ?_
  by_cases huS : u ∈ S
  · have hfilt : S.filter (fun y => u <+: y) = {u} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hyS, huy⟩
        by_contra hne
        exact stopSet_antichain huS hyS (Ne.symm hne) huy
      · rintro rfl; exact ⟨huS, List.prefix_refl _⟩
    rw [hfilt, Finset.sum_singleton, Nat.sub_self, Nat.cast_zero, mul_zero, dpow_zero]
    norm_num
  · have hWlt : W u < θ u := by
      by_contra hge; push Not at hge
      exact huS (by simp only [S, stopSet, Finset.mem_filter]; exact ⟨hu, hreach, hge⟩)
    have hW1 : W u ≤ 1 := hWlt.le.trans (hTh u).2
    have hhalf : ∀ y ∈ S.filter (fun y => u <+: y), (1 / 2 : ℝ) ≤ W y := fun y hy => by
      have hyS : y ∈ S := (Finset.mem_filter.mp hy).1
      simp only [S, stopSet, Finset.mem_filter] at hyS
      exact (hTh y).1.trans hyS.2.2
    have hD0 : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ (3 * Blast + 3) := by positivity
    let f : Pos n → ℝ := fun w =>
      ∑ o ∈ Ostar, if isWit w o then
        (mult o : ℝ) * dpow n ((1 - lam) * ((w.length - u.length : ℕ) : ℝ)) else 0
    have hf0 : ∀ w, 0 ≤ f w := fun w => Finset.sum_nonneg fun o _ => by
      by_cases hwo : isWit w o <;> simp only [hwo, ↓reduceIte]
      · exact mul_nonneg (Nat.cast_nonneg _) (dpow_nonneg _ _)
      · exact le_rfl
    have hmulW : ∀ y ∈ S.filter (fun y => u <+: y),
        dpow n ((1 - lam) * ((y.length - u.length : ℕ) : ℝ)) * W y =
          ((n + 1 : ℕ) : ℝ) ^ (3 * Blast + 3) * ∑ w ∈ subPos T0 y, f w := by
      intro y hy
      have huy : u <+: y := (Finset.mem_filter.mp hy).2
      have hulen : u.length ≤ y.length := huy.length_le
      unfold W z1W
      rw [mul_left_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun w hw => ?_
      have hyw : y <+: w := (Finset.mem_filter.mp hw).2
      have hylen : y.length ≤ w.length := hyw.length_le
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun o _ => ?_
      by_cases hwo : isWit w o <;> simp only [hwo, ↓reduceIte]
      · have hexp : ((y.length - u.length : ℕ) : ℝ) + ((w.length - y.length : ℕ) : ℝ) =
            ((w.length - u.length : ℕ) : ℝ) := by
          have : (y.length - u.length) + (w.length - y.length) = w.length - u.length := by omega
          exact_mod_cast this
        calc dpow n ((1 - lam) * ((y.length - u.length : ℕ) : ℝ)) *
              ((mult o : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-(1 - lam) * ((w.length - y.length : ℕ) : ℝ)))
            = (mult o : ℝ) * (dpow n ((1 - lam) * ((y.length - u.length : ℕ) : ℝ)) *
                dpow n ((1 - lam) * ((w.length - y.length : ℕ) : ℝ))) := by
              simp only [dpow, neg_mul]; ring
          _ = (mult o : ℝ) * dpow n ((1 - lam) * ((w.length - u.length : ℕ) : ℝ)) := by
              rw [← dpow_add, ← mul_add, hexp]
      · simp
    have hdisj : Set.PairwiseDisjoint (S.filter (fun y => u <+: y) : Set (Pos n)) (subPos T0) := by
      intro y₁ hy₁ y₂ hy₂ hne
      change Disjoint (subPos T0 y₁) (subPos T0 y₂)
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      have h1 : y₁ <+: w := (Finset.mem_filter.mp hw₁).2
      have h2 : y₂ <+: w := (Finset.mem_filter.mp hw₂).2
      have hy₁S : y₁ ∈ S := (Finset.mem_filter.mp hy₁).1
      have hy₂S : y₂ ∈ S := (Finset.mem_filter.mp hy₂).1
      rcases le_total y₁.length y₂.length with hle | hle
      · have h12 : y₁ <+: y₂ := by
          have e1 := List.prefix_iff_eq_take.mp h1
          have e2 := List.prefix_iff_eq_take.mp h2
          have h3 : y₁ = y₂.take y₁.length := by
            conv_lhs => rw [e1]
            conv_rhs => rw [e2]
            rw [List.take_take, min_eq_left hle]
          rw [h3]; exact List.take_prefix _ _
        exact stopSet_antichain hy₁S hy₂S hne h12
      · have h21 : y₂ <+: y₁ := by
          have e1 := List.prefix_iff_eq_take.mp h1
          have e2 := List.prefix_iff_eq_take.mp h2
          have h3 : y₂ = y₁.take y₂.length := by
            conv_lhs => rw [e2]
            conv_rhs => rw [e1]
            rw [List.take_take, min_eq_left hle]
          rw [h3]; exact List.take_prefix _ _
        exact stopSet_antichain hy₂S hy₁S (Ne.symm hne) h21
    have hsub : (S.filter (fun y => u <+: y)).biUnion (subPos T0) ⊆ subPos T0 u := by
      intro w hw
      simp only [Finset.mem_biUnion, Finset.mem_filter, subPos] at hw ⊢
      rcases hw with ⟨y, ⟨_, huy⟩, hw_all, hyw⟩
      exact ⟨hw_all, huy.trans hyw⟩
    have hsum_le : (1 / 2 : ℝ) * ∑ y ∈ S.filter (fun y => u <+: y),
        dpow n ((1 - lam) * ((y.length - u.length : ℕ) : ℝ)) ≤ W u := by
      rw [Finset.mul_sum]
      calc ∑ y ∈ S.filter (fun y => u <+: y),
              (1 / 2 : ℝ) * dpow n ((1 - lam) * ((y.length - u.length : ℕ) : ℝ))
          ≤ ∑ y ∈ S.filter (fun y => u <+: y),
              dpow n ((1 - lam) * ((y.length - u.length : ℕ) : ℝ)) * W y := by
            refine Finset.sum_le_sum fun y hy => ?_
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_left (hhalf y hy) (dpow_nonneg _ _)
        _ = ((n + 1 : ℕ) : ℝ) ^ (3 * Blast + 3) *
              ∑ y ∈ S.filter (fun y => u <+: y), ∑ w ∈ subPos T0 y, f w := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl hmulW
        _ = ((n + 1 : ℕ) : ℝ) ^ (3 * Blast + 3) *
              ∑ w ∈ (S.filter (fun y => u <+: y)).biUnion (subPos T0), f w := by
            rw [Finset.sum_biUnion hdisj]
        _ ≤ ((n + 1 : ℕ) : ℝ) ^ (3 * Blast + 3) * ∑ w ∈ subPos T0 u, f w := by
            exact mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg hsub fun w _ _ => hf0 w) hD0
        _ = W u := by
            unfold W z1W
            congr 1
            refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun o _ => ?_
            by_cases hwo : isWit w o <;> simp only [hwo, ↓reduceIte, dpow, neg_mul]
    linarith

private lemma fullV_congr {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] :
    ∀ (h : ℕ) (x y : Pos n → 𝕜),
      (∀ s : Pos n, s.length = h → x s = y s) → fullV h x = fullV h y
  | 0, x, y, hxy => hxy [] rfl
  | h + 1, x, y, hxy => by
      simp only [fullV]
      congr 1; funext i
      exact fullV_congr h _ _ fun s hs => hxy (i :: s) (by simp [hs])

private lemma blkA_congr {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] :
    ∀ (h : ℕ) (x y : Pos n → 𝕜) (τ : Pos n → Bool) (s : Pos n),
      (∀ γ : Pos n, γ.length = h → x γ = y γ) → blkA h x τ s = blkA h y τ s
  | 0, _, _, _, _, _ => rfl
  | _ + 1, _, _, _, [], _ => rfl
  | h + 1, x, y, τ, j :: s', hxy => by
      simp only [blkA]
      have hfull := fullV_congr (h + 1) x y hxy
      have hsub : ∀ k : Fin (n + 1),
          fullV h (fun δ => x (k :: δ)) = fullV h (fun δ => y (k :: δ)) := fun k =>
        fullV_congr h _ _ fun δ hδ => hxy (k :: δ) (by simp [hδ])
      have hhK : ∀ (τ' : Pos n → Bool) (k : Fin (n + 1)), hK h x τ' k = hK h y τ' k := fun τ' k => by
        simp only [hK, hsub k]
      have hk2 : k2F h x τ j (j :: s') = k2F h y τ j (j :: s') := by
        simp only [k2F, hfull, hsub j]
        rw [Finset.prod_congr rfl fun k _ => hhK τ k, Finset.prod_congr rfl fun k _ => hhK _ k]
      rw [hk2, blkA_congr h _ _ _ s' fun δ hδ => hxy (j :: δ) (by simp [hδ])]

private lemma z4fAux_fuel_indep {n : ℕ} {L b : ℕ} (hL : 1 ≤ L) (T0 : PTree n)
    (stopped st : Pos n → Bool) (ov : Option (Pos n × ℝ)) (σ : Pos n → Bool) (w : ℂ) :
    ∀ (d : ℕ) (v : Pos n), T0.mx - v.length ≤ d →
      ∀ (f₁ f₂ : ℕ), 1 ≤ f₁ → 1 ≤ f₂ → T0.mx < v.length + f₁ → T0.mx < v.length + f₂ →
      z4fAux L b T0 stopped st ov σ w f₁ v = z4fAux L b T0 stopped st ov σ w f₂ v := by
  intro d
  induction d with
  | zero =>
      intro v hv f₁ f₂ hf₁ hf₂ _ _
      obtain ⟨f₁', rfl⟩ : ∃ f₁', f₁ = f₁' + 1 := ⟨f₁ - 1, by omega⟩
      obtain ⟨f₂', rfl⟩ : ∃ f₂', f₂ = f₂' + 1 := ⟨f₂ - 1, by omega⟩
      have hnotreg : isRegOf L b T0 stopped v = false := by
        cases hr : isRegOf L b T0 stopped v with
        | false => rfl
        | true =>
            exfalso
            obtain ⟨sv, hsv, hmn⟩ := (regRootsT0_sub hL (isRegOf_mem_regRootsT0 hr)).2
            have h1 := length_add_mx_sub_le v hsv
            have h2 := mn_le_mx sv
            omega
      cases ov with
      | none => simp [z4fAux, hnotreg]
      | some p =>
          rcases p with ⟨a, pa⟩
          simp only [z4fAux, hnotreg, Bool.false_eq_true, ↓reduceIte]
  | succ d ih =>
      intro v hv f₁ f₂ hf₁ hf₂ h1 h2
      obtain ⟨f₁', rfl⟩ : ∃ f₁', f₁ = f₁' + 1 := ⟨f₁ - 1, by omega⟩
      obtain ⟨f₂', rfl⟩ : ∃ f₂', f₂ = f₂' + 1 := ⟨f₂ - 1, by omega⟩
      have hstep : isRegOf L b T0 stopped v = true →
          ∀ s : Pos n, s.length = L →
            z4fAux L b T0 stopped st ov σ w f₁' (v ++ s) =
              z4fAux L b T0 stopped st ov σ w f₂' (v ++ s) := by
        intro hreg s hs
        obtain ⟨sv, hsv, hmn⟩ := (regRootsT0_sub hL (isRegOf_mem_regRootsT0 hreg)).2
        have hlen1 := length_add_mx_sub_le v hsv
        have hlen2 := mn_le_mx sv
        have hvL : v.length + L ≤ T0.mx := by omega
        refine ih (v ++ s) (by rw [List.length_append, hs]; omega) f₁' f₂'
          (by omega) (by omega)
          (by rw [List.length_append, hs]; omega)
          (by rw [List.length_append, hs]; omega)
      cases ov with
      | none =>
          simp only [z4fAux]
          split_ifs with hreg
          · rw [fullV_congr L _ _ (hstep hreg)]
          · rfl
      | some p =>
          rcases p with ⟨a, pa⟩
          simp only [z4fAux]
          split_ifs with hva hreg
          · rfl
          · rw [fullV_congr L _ _ (hstep hreg)]
          · rfl

private lemma z4f_unfold_reg {n : ℕ} {L b : ℕ} (hL : 1 ≤ L) (T0 : PTree n)
    (stopped st : Pos n → Bool) (ov : Option (Pos n × ℝ)) (σ : Pos n → Bool) (w : ℂ)
    {v : Pos n} (hreg : isRegOf L b T0 stopped v = true)
    (hne : ∀ a pa, ov = some (a, pa) → v ≠ a) :
    z4f L b T0 stopped st ov σ w v =
      (tf (promAt T0 st) σ ov v : ℂ) +
        w * (fullV (𝕜 := ℂ) L (fun s => z4f L b T0 stopped st ov σ w (v ++ s)) -
          (tf (promAt T0 st) σ ov v : ℂ)) := by
  obtain ⟨sv, hsv, hmn⟩ := (regRootsT0_sub hL (isRegOf_mem_regRootsT0 hreg)).2
  have hmx1 : 1 ≤ T0.mx := by
    have := length_add_mx_sub_le v hsv
    have := mn_le_mx sv
    omega
  have heq : ∀ s : Pos n, s.length = L →
      z4fAux L b T0 stopped st ov σ w T0.mx (v ++ s) = z4f L b T0 stopped st ov σ w (v ++ s) := by
    intro s hs
    exact z4fAux_fuel_indep hL T0 stopped st ov σ w (T0.mx - (v ++ s).length) (v ++ s) le_rfl
      T0.mx (T0.mx + 1) hmx1 (by omega)
      (by rw [List.length_append, hs]; omega)
      (by rw [List.length_append, hs]; omega)
  conv_lhs => unfold z4f
  cases ov with
  | none =>
      simp only [z4fAux, hreg, ↓reduceIte]
      rw [fullV_congr L _ _ heq]
  | some p =>
      rcases p with ⟨a, pa⟩
      simp only [z4fAux, hne a pa rfl, ↓reduceIte, hreg]
      rw [fullV_congr L _ _ heq]

private lemma z4f_at_ov {n : ℕ} (L b : ℕ) (T0 : PTree n) (stopped st : Pos n → Bool)
    (a : Pos n) (pa : ℝ) (σ : Pos n → Bool) (w : ℂ) :
    z4f L b T0 stopped st (some (a, pa)) σ w a = (pa : ℂ) := by
  simp [z4f, z4fAux]

private lemma z4f_not_reg {n : ℕ} (L b : ℕ) (T0 : PTree n) (stopped st : Pos n → Bool)
    (ov : Option (Pos n × ℝ)) (σ : Pos n → Bool) (w : ℂ) {v : Pos n}
    (hnotreg : isRegOf L b T0 stopped v = false) (hne : ∀ a pa, ov = some (a, pa) → v ≠ a) :
    z4f L b T0 stopped st ov σ w v = (tf (actT b T0 stopped st) σ ov v : ℂ) := by
  unfold z4f
  cases ov with
  | none => simp [z4fAux, hnotreg]
  | some p => rcases p with ⟨a, pa⟩; simp [z4fAux, hne a pa rfl, hnotreg]

private lemma z4fAux_ov_eq_none_of_incomp {n : ℕ} (L b : ℕ) (T0 : PTree n)
    (stopped st : Pos n → Bool) (a : Pos n) (pa : ℝ) (σ : Pos n → Bool) (w : ℂ) :
    ∀ (fuel : ℕ) (v : Pos n), ¬ (a <+: v) → ¬ (v <+: a) →
      z4fAux L b T0 stopped st (some (a, pa)) σ w fuel v =
        z4fAux L b T0 stopped st none σ w fuel v
  | 0, v, hav, hva => by
      simp only [z4fAux, tf_ov_eq_none_of_incomp _ σ a pa v hav hva]
  | fuel + 1, v, hav, hva => by
      have hne : v ≠ a := fun h => hva (h ▸ List.prefix_refl a)
      simp only [z4fAux, hne, ↓reduceIte]
      split_ifs with hreg
      · rw [tf_ov_eq_none_of_incomp _ σ a pa v hav hva]
        have hch : ∀ s : Pos n, s.length = L →
            z4fAux L b T0 stopped st (some (a, pa)) σ w fuel (v ++ s) =
              z4fAux L b T0 stopped st none σ w fuel (v ++ s) := by
          intro s _
          refine z4fAux_ov_eq_none_of_incomp L b T0 stopped st a pa σ w fuel (v ++ s) ?_ ?_
          · intro hpre
            rcases le_total a.length v.length with hle | hle
            · apply hav
              have e := List.prefix_iff_eq_take.mp hpre
              rw [List.take_append_of_le_length hle] at e
              rw [e]; exact List.take_prefix _ _
            · apply hva
              have e := List.prefix_iff_eq_take.mp hpre
              have e2 : a.take v.length = v := by
                rw [e, List.take_take, min_eq_left hle, List.take_append_of_le_length le_rfl,
                  List.take_length]
              rw [← e2]; exact List.take_prefix _ _
          · intro hpre
            exact hva ((List.prefix_append v s).trans hpre)
        rw [fullV_congr L _ _ hch]
      · rw [tf_ov_eq_none_of_incomp _ σ a pa v hav hva]

private lemma z4Q_prod {n : ℕ} (L b : ℕ) (hL : 1 ≤ L) (T0 : PTree n) (stopped st : Pos n → Bool)
    (ov : Option (Pos n × ℝ)) (σu : Bool) (σ : Pos n → Bool) (w : ℂ) (a : Pos n) (m : ℕ)
    (hm : a.length = m * L) (hreg : ∀ k < m, isRegOf L b T0 stopped (a.take (k * L)) = true) :
    z4Q L b T0 stopped st ov σu σ w a =
      ∏ k ∈ range m, z4bA L b T0 stopped st ov σu σ w (a.take (k * L))
        ((a.take ((k + 1) * L)).drop (k * L)) := by
  have key : ∀ d j f : ℕ, j + d = m → d + 1 ≤ f →
      z4expQ L b T0 stopped st ov σu σ w f (a.take (j * L)) a =
        ∏ k ∈ Finset.Ico j m, z4bA L b T0 stopped st ov σu σ w (a.take (k * L))
          ((a.take ((k + 1) * L)).drop (k * L)) := by
    intro d
    induction d with
    | zero =>
        intro j f hj hf
        obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
        have ha : a.take (j * L) = a := List.take_of_length_le (by rw [hm, ← hj]; simp)
        rw [ha]; simp [z4expQ, ← hj]
    | succ d ih =>
        intro j f hj hf
        obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
        have hjm : j < m := by omega
        have hlen : (a.take (j * L)).length = j * L := by
          rw [List.length_take, hm]; exact min_eq_left (Nat.mul_le_mul_right L hjm.le)
        have hne : a.take (j * L) ≠ a := by
          intro he; have := congrArg List.length he
          rw [hlen, hm] at this
          have : j * L < m * L := Nat.mul_lt_mul_of_pos_right hjm (by omega)
          omega
        have hcond : a.take (j * L) <+: a ∧ isRegOf L b T0 stopped (a.take (j * L)) = true ∧
            (a.take (j * L)).length + L ≤ a.length := by
          refine ⟨List.take_prefix _ _, hreg j hjm, ?_⟩
          rw [hlen, hm]
          have : (j + 1) * L ≤ m * L := Nat.mul_le_mul_right L hjm
          nlinarith
        have hnext : a.take ((a.take (j * L)).length + L) = a.take ((j + 1) * L) := by
          rw [hlen]; congr 1; ring
        rw [z4expQ, if_neg hne, if_pos hcond, hnext, hlen, ih (j + 1) f' (by omega) (by omega),
          Finset.prod_eq_prod_Ico_succ_bot hjm]
  unfold z4Q
  have h0 := key m 0 (a.length + 1) (by omega) (by rw [hm]; nlinarith)
  simp only [zero_mul, List.take_zero] at h0
  rw [h0, Finset.range_eq_Ico]

private lemma k3Q_prod_local {n : ℕ} (L : ℕ) (hL : 1 ≤ L) (T : PTree n) (isReg : Pos n → Bool)
    (ov : Option (Pos n × ℝ)) (σu : Bool) (σ : Pos n → Bool) (a : Pos n) (m : ℕ)
    (hm : a.length = m * L) (hreg : ∀ k < m, isReg (a.take (k * L)) = true) :
    k3Q L T isReg ov σu σ a =
      ∏ k ∈ range m, bA L T ov σu σ (a.take (k * L)) ((a.take ((k + 1) * L)).drop (k * L)) := by
  have key : ∀ d j f : ℕ, j + d = m → d + 1 ≤ f →
      expQ L T isReg ov σu σ f (a.take (j * L)) a =
        ∏ k ∈ Finset.Ico j m, bA L T ov σu σ (a.take (k * L))
          ((a.take ((k + 1) * L)).drop (k * L)) := by
    intro d
    induction d with
    | zero =>
        intro j f hj hf
        obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
        have ha : a.take (j * L) = a := List.take_of_length_le (by rw [hm, ← hj]; simp)
        rw [ha]; simp [expQ, ← hj]
    | succ d ih =>
        intro j f hj hf
        obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
        have hjm : j < m := by omega
        have hlen : (a.take (j * L)).length = j * L := by
          rw [List.length_take, hm]; exact min_eq_left (Nat.mul_le_mul_right L hjm.le)
        have hne : a.take (j * L) ≠ a := by
          intro he; have := congrArg List.length he
          rw [hlen, hm] at this
          have : j * L < m * L := Nat.mul_lt_mul_of_pos_right hjm (by omega)
          omega
        have hcond : a.take (j * L) <+: a ∧ isReg (a.take (j * L)) = true ∧
            (a.take (j * L)).length + L ≤ a.length := by
          refine ⟨List.take_prefix _ _, hreg j hjm, ?_⟩
          rw [hlen, hm]
          have : (j + 1) * L ≤ m * L := Nat.mul_le_mul_right L hjm
          nlinarith
        have hnext : a.take ((a.take (j * L)).length + L) = a.take ((j + 1) * L) := by
          rw [hlen]; congr 1; ring
        rw [expQ, if_neg hne, if_pos hcond, hnext, hlen, ih (j + 1) f' (by omega) (by omega),
          Finset.prod_eq_prod_Ico_succ_bot hjm]
  unfold k3Q
  have h0 := key m 0 (a.length + 1) (by omega) (by rw [hm]; nlinarith)
  simp only [zero_mul, List.take_zero] at h0
  rw [h0, Finset.range_eq_Ico]

private lemma ball_lip_of_holo {n L : ℕ} {r M : ℝ}
    {f : (ShellIx n L → ℂ) → ℂ}
    (hdiff : DifferentiableOn ℂ f (Metric.ball (neut n L) r))
    (hbd : ∀ x ∈ Metric.ball (neut n L) r, ‖iteratedFDeriv ℂ 1 f x‖ ≤ M)
    {x y : ShellIx n L → ℂ} (hx : x ∈ Metric.ball (neut n L) r)
    (hy : y ∈ Metric.ball (neut n L) r) :
    ‖f y - f x‖ ≤ M * ∑ s : ShellIx n L, ‖y s - x s‖ := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hbd x hx)
  have hmvt : ‖f y - f x‖ ≤ M * ‖y - x‖ := by
    refine (convex_ball (neut n L) r).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hdiff z hz).differentiableAt (Metric.isOpen_ball.mem_nhds hz))
      (fun z hz => ?_) hx hy
    rw [← norm_iteratedFDeriv_one]
    exact hbd z hz
  refine hmvt.trans (mul_le_mul_of_nonneg_left ?_ hM0)
  rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
  intro s
  exact Finset.single_le_sum (f := fun s : ShellIx n L => ‖y s - x s‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ s)

private lemma mem_ball_of_coord_lt {n L : ℕ} {r : ℝ} (hr : 0 < r) {x : ShellIx n L → ℂ}
    (hx : ∀ s : ShellIx n L, ‖x s - ((pN n : ℝ) : ℂ)‖ < r) :
    x ∈ Metric.ball (neut n L) r := by
  rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hr]
  intro s
  simpa [neut] using hx s

/-! ## Section 4: `k4case2` helpers, shell ball stay, and main `(Z6)` `U`/`D_O U` bounds -/

private lemma k4case2_orig_of_eq {n L b Bbuf : ℕ} {ω : ℝ} {g : ℕ} {T0 : PTree n}
    {J : ℕ → Fin (n + 1)} {stopped : Pos n → Bool} :
    (SC.Phi.K4.k4case2 L b Bbuf ω g T0 J (fun p => stopped p = true) = .a →
      SC.Phi.K4.k4case2 L b Bbuf ω g T0 J (fun _ => False) = .a ∧
        switchRoute L Bbuf ω g J = []) ∧
    (SC.Phi.K4.k4case2 L b Bbuf ω g T0 J (fun p => stopped p = true) = .b →
      SC.Phi.K4.k4case2 L b Bbuf ω g T0 J (fun _ => False) = .b) ∧
    (SC.Phi.K4.k4case2 L b Bbuf ω g T0 J (fun p => stopped p = true) = .d →
      SC.Phi.K4.k4case2 L b Bbuf ω g T0 J (fun _ => False) = .c ∧
        ∃ k ≤ la L (lamK ω g Bbuf) / L, stopped (SC.Phi.K4.chainPath J (k * L)) = true) ∧
    (SC.Phi.K4.k4case2 L b Bbuf ω g T0 J (fun p => stopped p = true) = .c →
      SC.Phi.K4.k4case2 L b Bbuf ω g T0 J (fun _ => False) = .c) := by
  unfold SC.Phi.K4.k4case2
  dsimp only
  by_cases h1 : la L (lamK ω g Bbuf) = 0
  · simp [h1, switchRoute, k4a, SC.Phi.K4.chainPath]
  · by_cases h2 : (∃ k ≤ la L (lamK ω g Bbuf) / L, SC.Phi.K4.notRegAt L b T0 J k) ∨
        (∃ j ≤ la L (lamK ω g Bbuf), SC.Phi.K4.exitsAt T0 J j)
    · simp [h1, h2]
    · by_cases h3 : ∃ k ≤ la L (lamK ω g Bbuf) / L, stopped (SC.Phi.K4.chainPath J (k * L)) = true
      · simp [h1, h2, h3]
      · simp [h1, h2, h3]

private lemma node_add_shift {n : ℕ} (J : ℕ → Fin (n + 1)) (a r : ℕ) :
    SC.Proj.K5.node J (a + r) = SC.Proj.K5.node J a ++ SC.Proj.K5.node (fun t => J (a + t)) r := by
  induction r with
  | zero => simp [SC.Proj.K5.node]
  | succ r ih =>
      rw [← Nat.add_assoc, SC.Proj.K5.node_succ, SC.Proj.K5.node_succ, ih, List.append_assoc]

private lemma chainPath_eq_node {n : ℕ} (J : ℕ → Fin (n + 1)) (k : ℕ) :
    SC.Phi.K4.chainPath J k = SC.Proj.K5.node J k := rfl

private lemma z4U_eq_orig_of_false {n : ℕ} (hd : 2 ≤ n + 1) (hK1r : IfK1OfReal n)
    (hPieces : IfLayoutPiecesOK n) (hK4c : IfK4cReach n) (hZ4 : Z4AtOneStmt n)
    {L b : ℕ} (hL : 1 ≤ L) (hb : 2 ≤ b) (Bbuf : ℕ) (ω : ℝ) (g : ℕ) (T0 : PTree n)
    (st : Pos n → Bool) (J : ℕ → Fin (n + 1)) (σu : Bool) (σs : Pos n → Bool) :
    z4U L b Bbuf ω g T0 J (fun _ => false) st σu σs 1 =
      z4UOrig L b Bbuf ω g T0 J st σu σs := by
  have hStop : StopRootsOK L b T0 (fun _ => false) := fun _ h => (Bool.false_ne_true h).elim
  have h4 := (hZ4 hd hK1r hPieces hK4c L b Bbuf ω g T0 (fun _ => false) st J σu σs hL hb hStop).2.2
  rw [h4]
  unfold z4UOrig actT
  have hsh : shortAt b T0 (fun _ => false) = T0 := shortAt_false b T0 _ (fun _ => rfl)
  have hpf : (fun p : Pos n => (false : Bool) = true) = (fun _ : Pos n => False) := by
    funext p; simp
  rw [hsh, hpf]

private lemma chain_f0_diff_le {n : ℕ} (hd : 2 ≤ n + 1) {L b : ℕ} (hL : 1 ≤ L) (hb : 2 ≤ b)
    {α : ℝ} (hk5 : ∀ (L' m' : ℕ), 1 ≤ L' → 0 < m' → ∀ (t t₁ : PTree n) (J' : ℕ → Fin (n + 1)),
      (∀ j < m', ∃ s, t.sub (SC.Proj.K5.node J' (j * L')) = some s ∧ PTree.IsRegular L' b s) →
      Prom t t₁ → ∀ (σ : Pos n → ℝ), (∀ γ, 0 ≤ σ γ ∧ σ γ ≤ 1) →
      ∀ q' : Pos n → ℝ,
      (∀ r, r < m' * L' →
        q' (SC.Proj.K5.node J' r) = SCAng.fwdV (lamc (n + 1)) (fun i => q' (SC.Proj.K5.node J' r ++ [i]))) →
      (∀ r, r < m' * L' → ∀ i, i ≠ J' r →
        Bridge.occ t₁ σ (SC.Proj.K5.node J' r ++ [i]) = q' (SC.Proj.K5.node J' r ++ [i])) →
      q' (SC.Proj.K5.node J' (m' * L')) ∈ SCAng.sandI (n + 1) b →
      |Bridge.occ t₁ σ [] - q' []| ≤ ((n + 1 : ℕ) : ℝ) ^ (-(α * (m' * L' : ℕ))) *
        |Bridge.occ t₁ σ (SC.Proj.K5.node J' (m' * L')) - q' (SC.Proj.K5.node J' (m' * L'))|)
    {T0 : PTree n} {J : ℕ → Fin (n + 1)} {m k : ℕ} (hkm : k < m)
    (hreg : ∀ i < m, SC.Proj.K5.node J (i * L) ∈ regRootsT0 L b T0)
    (st σs : Pos n → Bool) :
    let a := SC.Proj.K5.node J (m * L)
    let vk := SC.Proj.K5.node J (k * L)
    |tf (promAt T0 st) σs none vk - tf (promAt T0 st) σs (some (a, pN n)) vk| ≤
      dpow n (α * (((m - k) * L : ℕ) : ℝ)) := by
  intro a vk
  set J' : ℕ → Fin (n + 1) := fun t => J (k * L + t)
  set m' := m - k
  have hm' : 0 < m' := by omega
  have hvk_reg : vk ∈ regRootsT0 L b T0 := hreg k hkm
  obtain ⟨svk, hsvk, _⟩ := (regRootsT0_sub hL hvk_reg).2
  have hprom_vk : (promAt T0 st).sub vk = some (promAt svk (fun δ => st (vk ++ δ))) := by
    rw [promAt_sub vk T0 st, hsvk]; rfl
    intro j hj s' hs'
    obtain ⟨sp, hsp, hmn⟩ := regRootsT0_prefix_mn hL hvk_reg (s := []) (by simp)
      (by simpa using List.take_prefix j vk)
    rw [hs'] at hsp; cases hsp; omega
  set sv1 := promAt svk (fun δ => st (vk ++ δ))
  have hreg' : ∀ j < m', ∃ s, svk.sub (SC.Proj.K5.node J' (j * L)) = some s ∧ PTree.IsRegular L b s := by
    intro j hj
    have hkj : k + j < m := by omega
    obtain ⟨s, hs, hmn⟩ := (regRootsT0_sub hL (hreg (k + j) hkj)).2
    have hpath : vk ++ SC.Proj.K5.node J' (j * L) = SC.Proj.K5.node J ((k + j) * L) := by
      rw [← node_add_shift J (k * L) (j * L), ← Nat.add_mul]
    rw [← hpath, sub_append _ _ hsvk] at hs
    exact ⟨s, hs, hmn⟩
  have hlast_reg : SC.Proj.K5.node J ((m - 1) * L) ∈ regRootsT0 L b T0 := hreg (m - 1) (by omega)
  have ha_eq : a = SC.Proj.K5.node J ((m - 1) * L) ++ SC.Proj.K5.node (fun t => J ((m - 1) * L + t)) L := by
    have : m * L = (m - 1) * L + L := by
      obtain ⟨m0, rfl⟩ : ∃ m0, m = m0 + 1 := ⟨m - 1, by omega⟩
      simp [Nat.add_mul]
    rw [show a = SC.Proj.K5.node J (m * L) from rfl, this, node_add_shift]
  have ha_prom : ∃ sa1, (promAt T0 st).sub a = some sa1 ∧ b + 1 ≤ sa1.mn := by
    obtain ⟨sa, hsa, hmna⟩ := regRootsT0_prefix_mn hL hlast_reg
      (s := SC.Proj.K5.node (fun t => J ((m - 1) * L + t)) L) (p := a) (by simp [SC.Proj.K5.node])
      (by rw [← ha_eq])
    have hpa : (promAt T0 st).sub a = some (promAt sa (fun δ => st (a ++ δ))) := by
      rw [promAt_sub a T0 st, hsa]; rfl
      intro j hj s' hs'
      obtain ⟨stp, hstp, hmn⟩ := regRootsT0_prefix_mn hL hlast_reg
        (s := SC.Proj.K5.node (fun t => J ((m - 1) * L + t)) L) (p := a.take j)
        (by simp [SC.Proj.K5.node]) (by rw [← ha_eq]; exact List.take_prefix j a)
      rw [hs'] at hstp; cases hstp; omega
    exact ⟨promAt sa (fun δ => st (a ++ δ)), hpa,
      by have := mn_le_prom (prom_promAt sa (fun δ => st (a ++ δ))); omega⟩
  have hsp01 : ∀ γ, 0 ≤ sp σs (vk ++ γ) ∧ sp σs (vk ++ γ) ≤ 1 := fun γ => by
    unfold sp bv; split_ifs <;> norm_num
  set q' : Pos n → ℝ := fun δ => tf (promAt T0 st) σs (some (a, pN n)) (vk ++ δ)
  have hq'_rec : ∀ r, r < m' * L →
      q' (SC.Proj.K5.node J' r) = SCAng.fwdV (lamc (n + 1)) (fun i => q' (SC.Proj.K5.node J' r ++ [i])) := by
    intro r hr
    set p := vk ++ SC.Proj.K5.node J' r
    have hp_eq : p = SC.Proj.K5.node J (k * L + r) := (node_add_shift J (k * L) r).symm
    have hkr_lt : k * L + r < m * L := by
      have : k * L + m' * L = m * L := by rw [← Nat.add_mul, Nat.add_sub_of_le hkm.le]
      omega
    have hpa_pre : p <+: a := by
      rw [hp_eq]
      have := Bridge.node_take J hkr_lt.le
      rw [← this]; exact List.take_prefix _ _
    obtain ⟨d, hd_eq⟩ := hpa_pre
    have hd_pos : 1 ≤ d.length := by
      have := congrArg List.length hd_eq
      rw [List.length_append, hp_eq, Bridge.node_length, Bridge.node_length] at this
      omega
    obtain ⟨stp, hstp, hmn⟩ := regRootsT0_prefix_mn hL hlast_reg
      (s := SC.Proj.K5.node (fun t => J ((m - 1) * L + t)) L) (p := p)
      (by simp [SC.Proj.K5.node]) (by rw [← ha_eq]; exact ⟨d, hd_eq⟩)
    have hprom_p : (promAt T0 st).sub p = some (promAt stp (fun δ => st (p ++ δ))) := by
      rw [promAt_sub p T0 st, hstp]; rfl
      intro j hj s' hs'
      obtain ⟨stp', hstp', hmn'⟩ := regRootsT0_prefix_mn hL hlast_reg
        (s := SC.Proj.K5.node (fun t => J ((m - 1) * L + t)) L) (p := p.take j)
        (by simp [SC.Proj.K5.node]) (by rw [← ha_eq]; exact (List.take_prefix j p).trans ⟨d, hd_eq⟩)
      rw [hs'] at hstp'; cases hstp'; omega
    have hcut_p : (cutAt (promAt T0 st) a).sub p =
        some (cutAt (promAt stp (fun δ => st (p ++ δ))) d) := by
      rw [← hd_eq]
      exact sub_cutAt_prefix (promAt T0 st) p d _ hprom_p
    have hmn_cut : 1 ≤ (cutAt (promAt stp (fun δ => st (p ++ δ))) d).mn := by
      have h1 := le_mn_cutAt (promAt stp (fun δ => st (p ++ δ))) d
      have h2 := mn_le_prom (prom_promAt stp (fun δ => st (p ++ δ)))
      omega
    obtain ⟨c, hc⟩ := mn_pos_iff.mp hmn_cut
    rw [hc] at hcut_p
    have hocc := Bridge.occ_node (σ := fun δ => if δ = a then pN n else sp σs δ) hcut_p
    simpa only [q', tf, tvO, p, List.append_assoc] using hocc
  have hq'_agree : ∀ r, r < m' * L → ∀ i, i ≠ J' r →
      Bridge.occ sv1 (fun δ => sp σs (vk ++ δ)) (SC.Proj.K5.node J' r ++ [i]) =
        q' (SC.Proj.K5.node J' r ++ [i]) := by
    intro r hr i hi
    have hshift := congrFun (Bridge.occ_shift (σ := sp σs) hprom_vk) (SC.Proj.K5.node J' r ++ [i])
    rw [← hshift]
    set p' := vk ++ (SC.Proj.K5.node J' r ++ [i])
    have hp'_eq : p' = SC.Proj.K5.node J (k * L + r) ++ [i] := by
      simp only [p', ← List.append_assoc]
      rw [← node_add_shift]
    have hkr_lt : k * L + r < m * L := by
      have : k * L + m' * L = m * L := by rw [← Nat.add_mul, Nat.add_sub_of_le hkm.le]
      omega
    have hget_p : p'[k * L + r]? = some i := by
      rw [hp'_eq, List.getElem?_append_right (by rw [Bridge.node_length])]
      simp [Bridge.node_length]
    have hget_a : a[k * L + r]? = some (J' r) := by
      simp only [a, SC.Proj.K5.node, List.getElem?_map, List.getElem?_range hkr_lt, Option.map_some, J']
    have hnot1 : ¬ (p' <+: a) := by
      rintro ⟨d, hd_eq⟩
      have := congrArg (fun l => l[k * L + r]?) hd_eq
      rw [List.getElem?_append_left (by rw [hp'_eq, List.length_append, Bridge.node_length]; simp),
        hget_p, hget_a, Option.some.injEq] at this
      exact hi this
    have hnot2 : ¬ (a <+: p') := by
      rintro ⟨d, hd_eq⟩
      have := congrArg (fun l => l[k * L + r]?) hd_eq
      rw [List.getElem?_append_left (by rw [Bridge.node_length]; exact hkr_lt),
        hget_a, hget_p, Option.some.injEq] at this
      exact hi this.symm
    exact (tf_ov_eq_none_of_incomp (promAt T0 st) σs a (pN n) p' hnot2 hnot1).symm
  have hvk_end : vk ++ SC.Proj.K5.node J' (m' * L) = a := by
    rw [← node_add_shift J (k * L) (m' * L), ← Nat.add_mul, Nat.add_sub_of_le hkm.le]
  have hq'_bot : q' (SC.Proj.K5.node J' (m' * L)) = pN n := by
    simp only [q', hvk_end, tf, tvO, Bridge.occ]
    obtain ⟨sa1, hsa1, _⟩ := ha_prom
    rw [sub_cutAt_self (promAt T0 st) a sa1 hsa1]
    simp [Bridge.val]
  have hmain := hk5 L m' hL hm' svk sv1 J' hreg' (prom_promAt svk _)
    (fun δ => sp σs (vk ++ δ)) hsp01 q' hq'_rec hq'_agree
    (by rw [hq'_bot]; exact SCAng.sand_fixed hd (by omega))
  have h0 : Bridge.occ sv1 (fun δ => sp σs (vk ++ δ)) [] = tf (promAt T0 st) σs none vk := by
    have := congrFun (Bridge.occ_shift (σ := sp σs) hprom_vk) []
    simpa [tf, tv] using this.symm
  have hq0 : q' [] = tf (promAt T0 st) σs (some (a, pN n)) vk := by simp [q']
  rw [h0, hq0] at hmain
  have hbot01 := Bridge.occ_mem hd sv1 hsp01 (SC.Proj.K5.node J' (m' * L))
  have hpN := pN_bounds hd
  have hdiff1 : |Bridge.occ sv1 (fun δ => sp σs (vk ++ δ)) (SC.Proj.K5.node J' (m' * L)) -
      q' (SC.Proj.K5.node J' (m' * L))| ≤ 1 := by
    rw [hq'_bot, abs_le]; constructor <;> linarith [hbot01.1, hbot01.2, hpN.1, hpN.2]
  have hdp : ((n + 1 : ℕ) : ℝ) ^ (-(α * ((m' * L : ℕ) : ℝ))) = dpow n (α * ((m' * L : ℕ) : ℝ)) := rfl
  rw [hdp] at hmain
  calc |tf (promAt T0 st) σs none vk - tf (promAt T0 st) σs (some (a, pN n)) vk|
      ≤ dpow n (α * ((m' * L : ℕ) : ℝ)) * 1 :=
        hmain.trans (mul_le_mul_of_nonneg_left hdiff1 (dpow_nonneg _ _))
    _ = dpow n (α * ((m' * L : ℕ) : ℝ)) := mul_one _

private lemma shell_in_ball {n L b : ℕ} (hd : 2 ≤ n + 1) (hL1 : 1 ≤ L) (hb2 : 2 ≤ b)
    {lam σ r₁ Cs Cw : ℝ} (hr₁ : 0 < r₁) (hσ4_lam : σ / 4 ≤ lam) (hCw0 : 0 ≤ Cw)
    (hsand_w : |(SCAng.fwd (n + 1))^[b] 0 - (SCAng.fwd (n + 1))^[b - 1] 0| ≤ Cw / Real.sqrt b)
    (hsand_near : ∀ x ∈ SCAng.sandI (n + 1) b, |x - pN n| ≤ Cs / Real.sqrt b)
    (hball_lt : (Cs + 2 * Cw) / Real.sqrt b < r₁)
    (T0 : PTree n) (Ostar : Finset ℕ) (mult : ℕ → ℕ) (isWit : Pos n → ℕ → Prop)
    (θ : Pos n → ℝ) (hTh : ThOK θ) (st σs : Pos n → Bool) (ov : Option (Pos n × ℝ)) (w : ℂ) :
    let W := z1W (n + 1) (Blast L b) lam T0 Ostar mult isWit
    let stopped := stoppedFn L b T0 W θ
    let S := stopSet L b T0 W θ
    OvOK L b T0 stopped ov →
    (∀ u ∈ regRootsT0 L b T0, isReached L b T0 W θ u → NotBelowOv ov u →
      ‖z4f L b T0 stopped st ov σs w u - (tf (promAt T0 st) σs ov u : ℂ)‖ ≤
        |(SCAng.fwd (n + 1))^[b] 0 - (SCAng.fwd (n + 1))^[b - 1] 0| *
          ∑ y ∈ S.filter (fun y => u <+: y),
            dpow n ((1 - σ / 4) * ((y.length - u.length : ℕ) : ℝ))) →
    ∀ (v : Pos n), isRegOf L b T0 stopped v = true → NotBelowOv ov v →
      (∀ a pa, ov = some (a, pa) → v ≠ a) →
      (fun s : ShellIx n L => z4f L b T0 stopped st ov σs w (v ++ s.1)) ∈
        Metric.ball (neut n L) r₁ := by
  intro W stopped S hov hZ5_at v hv hnb hne
  have hb1 : 1 ≤ b := by omega
  refine mem_ball_of_coord_lt hr₁ fun s => ?_
  set u := v ++ s.1
  have hsL : s.1.length = L := s.2
  have hnb_u : NotBelowOv ov u := notBelowOv_append_shell hL1 hov hv hnb hne hsL
  have hpa : ∀ a pa, ov = some (a, pa) → pa = pN n := fun a pa h => (hov a pa h).1
  obtain ⟨su, _, hmnsu, hprom_u, _, _, hmnsu_s, hact_u⟩ :=
    shell_sub_prom_and_act hL1 hb2 hv (le_of_eq hsL) st
  by_cases hova : ∃ a pa, ov = some (a, pa) ∧ u = a
  · rcases hova with ⟨a, pa, rfl, hua⟩
    have hpa_eq : pa = pN n := (hov a pa rfl).1
    subst hpa_eq
    rw [hua, z4f_at_ov, sub_self, norm_zero]
    exact hr₁
  · have hne_u : ∀ a pa, ov = some (a, pa) → u ≠ a := fun a pa h hEq => hova ⟨a, pa, h, hEq⟩
    by_cases hu_reg : u ∈ regRootsT0 L b T0
    · have hreach_u : isReached L b T0 W θ u := isReached_shell hL1 hv hsL hu_reg
      have hZ5u := hZ5_at u hu_reg hreach_u hnb_u
      have hZ3u := z3_sub_le_two hd hσ4_lam hTh hu_reg hreach_u
      have hdiff_u : ‖z4f L b T0 stopped st ov σs w u - (tf (promAt T0 st) σs ov u : ℂ)‖ ≤
          2 * Cw / Real.sqrt b := by
        calc ‖z4f L b T0 stopped st ov σs w u - (tf (promAt T0 st) σs ov u : ℂ)‖
            ≤ |(SCAng.fwd (n + 1))^[b] 0 - (SCAng.fwd (n + 1))^[b - 1] 0| *
                ∑ y ∈ S.filter (fun y => u <+: y),
                  dpow n ((1 - σ / 4) * ((y.length - u.length : ℕ) : ℝ)) := hZ5u
          _ ≤ (Cw / Real.sqrt b) * 2 :=
              mul_le_mul hsand_w hZ3u
                (Finset.sum_nonneg fun _ _ => dpow_nonneg _ _) (by positivity)
          _ = 2 * Cw / Real.sqrt b := by ring
      have hmn1 : b ≤ (promAt su (fun δ => st (u ++ δ))).mn := by
        have := mn_le_prom (prom_promAt su (fun δ => st (u ++ δ))); omega
      have hsand_u : tf (promAt T0 st) σs ov u ∈ SCAng.sandI (n + 1) b :=
        tf_mem_sandI hd hb1 hprom_u hmn1 hnb_u hpa
      have hf0_u : ‖(tf (promAt T0 st) σs ov u : ℂ) - ((pN n : ℝ) : ℂ)‖ ≤ Cs / Real.sqrt b := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        exact hsand_near _ hsand_u
      calc ‖z4f L b T0 stopped st ov σs w u - ((pN n : ℝ) : ℂ)‖
          ≤ ‖z4f L b T0 stopped st ov σs w u - (tf (promAt T0 st) σs ov u : ℂ)‖ +
              ‖(tf (promAt T0 st) σs ov u : ℂ) - ((pN n : ℝ) : ℂ)‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ 2 * Cw / Real.sqrt b + Cs / Real.sqrt b := add_le_add hdiff_u hf0_u
        _ = (Cs + 2 * Cw) / Real.sqrt b := by ring
        _ < r₁ := hball_lt
    · have hnotreg_u : isRegOf L b T0 stopped u = false := by
        cases hr : isRegOf L b T0 stopped u with
        | false => rfl
        | true => exact absurd (isRegOf_mem_regRootsT0 hr) hu_reg
      rw [z4f_not_reg L b T0 stopped st ov σs w hnotreg_u hne_u, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
      have hmns : b + 1 ≤ (shortAt b su (fun δ => stopped (u ++ δ))).mn := hmnsu_s
      have hmn2 : b ≤ (promAt (shortAt b su (fun δ => stopped (u ++ δ)))
          (fun δ => st (u ++ δ))).mn := by
        have := mn_le_prom (prom_promAt (shortAt b su (fun δ => stopped (u ++ δ)))
          (fun δ => st (u ++ δ))); omega
      have hsand_u : tf (actT b T0 stopped st) σs ov u ∈ SCAng.sandI (n + 1) b :=
        tf_mem_sandI hd hb1 hact_u hmn2 hnb_u hpa
      calc |tf (actT b T0 stopped st) σs ov u - pN n|
          ≤ Cs / Real.sqrt b := hsand_near _ hsand_u
        _ ≤ (Cs + 2 * Cw) / Real.sqrt b := by
            have h0 : 0 ≤ 2 * Cw / Real.sqrt b := by positivity
            have : (Cs + 2 * Cw) / Real.sqrt b = Cs / Real.sqrt b + 2 * Cw / Real.sqrt b := by ring
            linarith
        _ < r₁ := hball_lt

private lemma z4U_case_c_bound {n L b : ℕ} (hd : 2 ≤ n + 1) (hL1 : 1 ≤ L) (hb2 : 2 ≤ b)
    (hK4c : IfK4cReach n) {lam ε σ r_k1 r₁ τ : ℝ} (hε0 : 0 < ε) (hσε : σ / 4 ≤ ε / 2)
    (hr₁ : 0 < r₁) (hr₁_k1 : r₁ ≤ r_k1) (hr₁_one : r₁ ≤ 1) (hτ0 : 0 < τ)
    (hτ_contr : (1 + τ) * dpow n ((1 - σ / 8) * (L : ℝ)) ≤ dpow n ((1 - σ / 4) * (L : ℝ)))
    (hblkA_bd : ∀ (τ' : Pos n → Bool) (s : Pos n) (x : ShellIx n L → ℂ),
      x ∈ Metric.ball (neut n L) r_k1 →
      ‖blkA (𝕜 := ℂ) L (extV x) τ' s‖ ≤ dpow n ((1 - σ / 4) * (L : ℝ)))
    (hpsi_lip : ∀ x ∈ Metric.ball (neut n L) r₁, ∀ y ∈ Metric.ball (neut n L) r₁,
      ‖fullV (𝕜 := ℂ) L (extV x) - fullV (𝕜 := ℂ) L (extV y)‖ ≤
        dpow n ((1 - σ / 8) * (L : ℝ)) * ∑ s : ShellIx n L, ‖x s - y s‖)
    (hk5 : ∀ (L' m' : ℕ), 1 ≤ L' → 0 < m' → ∀ (t t₁ : PTree n) (J' : ℕ → Fin (n + 1)),
      (∀ j < m', ∃ s, t.sub (SC.Proj.K5.node J' (j * L')) = some s ∧ PTree.IsRegular L' b s) →
      Prom t t₁ → ∀ (σ' : Pos n → ℝ), (∀ γ, 0 ≤ σ' γ ∧ σ' γ ≤ 1) →
      ∀ q' : Pos n → ℝ,
      (∀ r, r < m' * L' →
        q' (SC.Proj.K5.node J' r) = SCAng.fwdV (lamc (n + 1)) (fun i => q' (SC.Proj.K5.node J' r ++ [i]))) →
      (∀ r, r < m' * L' → ∀ i, i ≠ J' r →
        Bridge.occ t₁ σ' (SC.Proj.K5.node J' r ++ [i]) = q' (SC.Proj.K5.node J' r ++ [i])) →
      q' (SC.Proj.K5.node J' (m' * L')) ∈ SCAng.sandI (n + 1) b →
      |Bridge.occ t₁ σ' [] - q' []| ≤ ((n + 1 : ℕ) : ℝ) ^ (-((1 - σ / 4) * (m' * L' : ℕ))) *
        |Bridge.occ t₁ σ' (SC.Proj.K5.node J' (m' * L')) - q' (SC.Proj.K5.node J' (m' * L'))|)
    (Bbuf : ℕ) (ω : ℝ) (T0 : PTree n)
    (Ostar : Finset ℕ) (mult : ℕ → ℕ) (isWit : Pos n → ℕ → Prop) (θ : Pos n → ℝ)
    (J : ℕ → Fin (n + 1)) (st : Pos n → Bool) (σu : Bool) (σs : Pos n → Bool)
    (w : ℂ) (g : ℕ) :
    let W := z1W (n + 1) (Blast L b) lam T0 Ostar mult isWit
    let stopped := stoppedFn L b T0 W θ
    let a := k4a L Bbuf ω g J
    ‖w‖ ≤ 1 + τ →
    SC.Phi.K4.k4case2 L b Bbuf ω g T0 J (fun p => stopped p = true) = .c →
    (∀ (ov : Option (Pos n × ℝ)), OvOK L b T0 stopped ov →
      ∀ (v : Pos n), isRegOf L b T0 stopped v = true → NotBelowOv ov v →
        (∀ a' pa', ov = some (a', pa') → v ≠ a') →
        (fun s : ShellIx n L => z4f L b T0 stopped st ov σs w (v ++ s.1)) ∈
          Metric.ball (neut n L) r₁) →
    ‖z4U L b Bbuf ω g T0 J stopped st σu σs w‖ ≤
      (2 + (2 + τ) / ((ε / 2) * Real.log ((n + 1 : ℕ) : ℝ))) *
        dpow n ((1 - ε) * ((switchRoute L Bbuf ω g J).length : ℝ)) := by
  intro W stopped a hw hcase hshell
  set ov : Option (Pos n × ℝ) := some (a, pN n)
  have hReach : Reach L (isRegOf L b T0 stopped) a := hK4c hL1 hcase
  obtain ⟨m, hm1, halen, hmreg⟩ := hReach
  have hov : OvOK L b T0 stopped ov := fun a' pa' h => by
    simp only [ov, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, ⟨m, hm1, halen, hmreg⟩⟩
  have ha_node : a = SC.Proj.K5.node J (m * L) := by
    have hl : la L (lamK ω g Bbuf) = m * L := by
      simpa [a, k4a, SC.Phi.K4.chainPath] using halen
    simp [a, k4a, SC.Phi.K4.chainPath, SC.Proj.K5.node, hl]
  have hvk_node : ∀ k ≤ m, a.take (k * L) = SC.Proj.K5.node J (k * L) := fun k hk => by
    rw [ha_node, Bridge.node_take J (Nat.mul_le_mul_right L hk)]
  have hvk_ne : ∀ k < m, ∀ a' pa', ov = some (a', pa') → a.take (k * L) ≠ a' := by
    intro k hkm a' pa' h heq
    simp only [ov, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    have hv_len : (a.take (k * L)).length = k * L := by
      rw [List.length_take, halen]; exact min_eq_left (Nat.mul_le_mul_right L hkm.le)
    have := congrArg List.length heq; rw [hv_len, halen] at this
    have : k * L < m * L := Nat.mul_lt_mul_of_pos_right hkm (by omega)
    omega
  have hvk_nb : ∀ k < m, NotBelowOv ov (a.take (k * L)) := by
    intro k hkm a' pa' h ⟨hpre, _⟩
    simp only [ov, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    have hv_len : (a.take (k * L)).length = k * L := by
      rw [List.length_take, halen]; exact min_eq_left (Nat.mul_le_mul_right L hkm.le)
    have hle := hpre.length_le; rw [hv_len, halen] at hle
    have : k * L < m * L := Nat.mul_lt_mul_of_pos_right hkm (by omega)
    omega
  -- Term A2: `z4Q` product bound
  have hQ : ‖z4Q L b T0 stopped st ov σu σs w a‖ ≤ dpow n ((1 - σ / 4) * (a.length : ℝ)) := by
    rw [z4Q_prod L b hL1 T0 stopped st ov σu σs w a m halen hmreg, norm_prod]
    calc ∏ k ∈ range m, ‖z4bA L b T0 stopped st ov σu σs w (a.take (k * L))
            ((a.take ((k + 1) * L)).drop (k * L))‖
        ≤ ∏ _k ∈ range m, dpow n ((1 - σ / 4) * (L : ℝ)) := by
          refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k hk => ?_
          have hkm : k < m := Finset.mem_range.mp hk
          unfold z4bA
          split_ifs
          · rw [norm_zero]; exact dpow_nonneg _ _
          · set xk : ShellIx n L → ℂ := fun s => z4f L b T0 stopped st ov σs w (a.take (k * L) ++ s.1)
            have hxk_ball : xk ∈ Metric.ball (neut n L) r_k1 :=
              Metric.ball_subset_ball hr₁_k1
                (hshell ov hov (a.take (k * L)) (hmreg k hkm) (hvk_nb k hkm) (hvk_ne k hkm))
            have hcongr : blkA (𝕜 := ℂ) L
                (fun γ => z4f L b T0 stopped st ov σs w (a.take (k * L) ++ γ))
                (fun γ => σs (a.take (k * L) ++ γ)) ((a.take ((k + 1) * L)).drop (k * L)) =
                blkA (𝕜 := ℂ) L (extV xk) (fun γ => σs (a.take (k * L) ++ γ))
                  ((a.take ((k + 1) * L)).drop (k * L)) :=
              blkA_congr L _ _ _ _ fun γ hγ => by simp [extV, xk, hγ]
            rw [hcongr]
            exact hblkA_bd _ _ xk hxk_ball
      _ = dpow n ((1 - σ / 4) * (a.length : ℝ)) := by
          rw [Finset.prod_const, Finset.card_range, dpow_pow, halen]
          congr 1; push_cast; ring
  -- Term A1: single-site propagation of `F_none - F_ov` along `v_0, ..., v_m = a`
  set ρ : ℝ := dpow n ((1 - σ / 4) * (L : ℝ))
  have hρ0 : 0 ≤ ρ := dpow_nonneg _ _
  have hchain_diff : ∀ j ≤ m,
      ‖z4f L b T0 stopped st none σs w (a.take ((m - j) * L)) -
        z4f L b T0 stopped st ov σs w (a.take ((m - j) * L))‖ ≤
      (1 + (2 + τ) * (j : ℝ)) * ρ ^ j := by
    intro j
    induction j with
    | zero =>
        intro _
        have ha_take : a.take ((m - 0) * L) = a := by rw [Nat.sub_zero, ← halen, List.take_length]
        rw [ha_take, z4f_at_ov]
        simp only [Nat.cast_zero, mul_zero, add_zero, pow_zero, mul_one]
        have hball_last := hshell none (fun _ _ h => nomatch h) (a.take ((m - 1) * L))
          (hmreg (m - 1) (by omega)) (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)
        have hmlen : (m - 1) * L + L = m * L := by
          obtain ⟨m0, rfl⟩ : ∃ m0, m = m0 + 1 := ⟨m - 1, by omega⟩
          simp [Nat.add_mul]
        set slast : Pos n := a.drop ((m - 1) * L)
        have hslast_len : slast.length = L := by rw [List.length_drop, halen]; omega
        have ha_split : a.take ((m - 1) * L) ++ slast = a := List.take_append_drop _ a
        have hdist : ‖z4f L b T0 stopped st none σs w a - ((pN n : ℝ) : ℂ)‖ < r₁ := by
          rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hr₁] at hball_last
          have h := hball_last ⟨slast, hslast_len⟩
          change ‖z4f L b T0 stopped st none σs w (a.take ((m - 1) * L) ++ slast) -
            ((pN n : ℝ) : ℂ)‖ < r₁ at h
          rw [ha_split] at h
          exact h
        exact le_trans hdist.le hr₁_one
    | succ j ih =>
        intro hjm
        set k := m - (j + 1)
        have hkm : k < m := by omega
        have hk1 : k + 1 = m - j := by omega
        set vk := a.take (k * L)
        set vk1 := a.take ((k + 1) * L)
        set sk := vk1.drop (k * L)
        have hvk_len : vk.length = k * L := by
          rw [List.length_take, halen]; exact min_eq_left (Nat.mul_le_mul_right L hkm.le)
        have hvk1_len : vk1.length = (k + 1) * L := by
          rw [List.length_take, halen]; exact min_eq_left (Nat.mul_le_mul_right L (by omega))
        have hsk_len : sk.length = L := by
          rw [List.length_drop, hvk1_len, Nat.add_mul, one_mul, Nat.add_sub_cancel_left]
        have hvk_sk : vk ++ sk = vk1 := by
          have h1 := List.take_append_drop (k * L) vk1
          have h2 : vk1.take (k * L) = vk := by
            simp only [vk, vk1, List.take_take]
            congr 1; exact min_eq_left (Nat.mul_le_mul_right L (Nat.le_succ k))
          rw [h2] at h1; exact h1
        have hvk_reg : isRegOf L b T0 stopped vk = true := hmreg k hkm
        have hunf_none := z4f_unfold_reg hL1 T0 stopped st none σs w hvk_reg (fun _ _ h => nomatch h)
        have hunf_ov := z4f_unfold_reg hL1 T0 stopped st ov σs w hvk_reg (hvk_ne k hkm)
        set xN : ShellIx n L → ℂ := fun s => z4f L b T0 stopped st none σs w (vk ++ s.1)
        set xO : ShellIx n L → ℂ := fun s => z4f L b T0 stopped st ov σs w (vk ++ s.1)
        have hxN_ball : xN ∈ Metric.ball (neut n L) r₁ :=
          hshell none (fun _ _ h => nomatch h) vk hvk_reg (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)
        have hxO_ball : xO ∈ Metric.ball (neut n L) r₁ :=
          hshell ov hov vk hvk_reg (hvk_nb k hkm) (hvk_ne k hkm)
        have hfull_eqN : fullV (𝕜 := ℂ) L (fun s => z4f L b T0 stopped st none σs w (vk ++ s)) =
            fullV (𝕜 := ℂ) L (extV xN) :=
          fullV_congr L _ _ fun s hs => by simp [extV, xN, hs]
        have hfull_eqO : fullV (𝕜 := ℂ) L (fun s => z4f L b T0 stopped st ov σs w (vk ++ s)) =
            fullV (𝕜 := ℂ) L (extV xO) :=
          fullV_congr L _ _ fun s hs => by simp [extV, xO, hs]
        have hsplit : z4f L b T0 stopped st none σs w vk - z4f L b T0 stopped st ov σs w vk =
            (1 - w) * ((tf (promAt T0 st) σs none vk : ℂ) - (tf (promAt T0 st) σs ov vk : ℂ)) +
            w * (fullV (𝕜 := ℂ) L (extV xN) - fullV (𝕜 := ℂ) L (extV xO)) := by
          rw [hunf_none, hunf_ov, hfull_eqN, hfull_eqO]; ring
        have hf0_diff : ‖(tf (promAt T0 st) σs none vk : ℂ) - (tf (promAt T0 st) σs ov vk : ℂ)‖ ≤
            ρ ^ (j + 1) := by
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          have hreg_nodes : ∀ i < m, SC.Proj.K5.node J (i * L) ∈ regRootsT0 L b T0 := fun i hi => by
            rw [← hvk_node i hi.le]
            exact isRegOf_mem_regRootsT0 (hmreg i hi)
          have h1 := chain_f0_diff_le hd hL1 hb2 hk5 hkm hreg_nodes st σs
          have hm_sub : m - k = j + 1 := by omega
          rw [← ha_node, ← hvk_node k hkm.le, hm_sub] at h1
          refine h1.trans_eq ?_
          rw [dpow_pow]; congr 1; push_cast; ring
        have h1w : ‖(1 : ℂ) - w‖ ≤ 2 + τ :=
          (norm_sub_le (1 : ℂ) w).trans (by rw [norm_one]; linarith)
        have hterm1 : ‖(1 - w) * ((tf (promAt T0 st) σs none vk : ℂ) -
            (tf (promAt T0 st) σs ov vk : ℂ))‖ ≤ (2 + τ) * ρ ^ (j + 1) := by
          rw [norm_mul]
          exact mul_le_mul h1w hf0_diff (norm_nonneg _) (by linarith)
        have hsum_shell : ∑ s : ShellIx n L, ‖xN s - xO s‖ =
            ‖z4f L b T0 stopped st none σs w vk1 - z4f L b T0 stopped st ov σs w vk1‖ := by
          let skIx : ShellIx n L := ⟨sk, hsk_len⟩
          refine (Finset.sum_eq_single_of_mem skIx (Finset.mem_univ skIx) ?_).trans ?_
          · intro s _ hne_s
            have hs_ne : s.1 ≠ sk := fun h => hne_s (Subtype.ext h)
            have hnot1 : ¬ (vk ++ s.1 <+: a) := by
              intro hpre
              have e := List.prefix_iff_eq_take.mp hpre
              rw [List.length_append, hvk_len, s.2] at e
              have : vk ++ s.1 = vk1 := by
                simpa [vk1, Nat.add_mul, one_mul] using e
              rw [← hvk_sk, List.append_cancel_left_eq] at this
              exact hs_ne this
            have hnot2 : ¬ (a <+: vk ++ s.1) := by
              intro hpre
              have hle := hpre.length_le
              rw [List.length_append, hvk_len, s.2, halen] at hle
              have heq_len : a.length = (vk ++ s.1).length := by
                rw [List.length_append, hvk_len, s.2, halen]
                have hle2 : (k + 1) * L ≤ m * L := Nat.mul_le_mul_right L (by omega)
                rw [Nat.add_mul, one_mul] at hle2
                omega
              have heq : a = vk ++ s.1 := by
                have e := List.prefix_iff_eq_take.mp hpre
                rw [heq_len, List.take_length] at e
                exact e
              exact hnot1 (heq ▸ List.prefix_refl a)
            have heq := z4fAux_ov_eq_none_of_incomp L b T0 stopped st a (pN n) σs w (T0.mx + 1)
              (vk ++ s.1) hnot2 hnot1
            simp [xN, xO, z4f, ov, heq]
          · simp [skIx, xN, xO, hvk_sk]
        have hterm2 : ‖w * (fullV (𝕜 := ℂ) L (extV xN) - fullV (𝕜 := ℂ) L (extV xO))‖ ≤
            ρ * ((1 + (2 + τ) * (j : ℝ)) * ρ ^ j) := by
          rw [norm_mul]
          have hlip := hpsi_lip xN hxN_ball xO hxO_ball
          rw [hsum_shell] at hlip
          have hih := ih (by omega)
          rw [← hk1] at hih
          calc ‖w‖ * ‖fullV (𝕜 := ℂ) L (extV xN) - fullV (𝕜 := ℂ) L (extV xO)‖
              ≤ (1 + τ) * (dpow n ((1 - σ / 8) * (L : ℝ)) *
                  ‖z4f L b T0 stopped st none σs w vk1 - z4f L b T0 stopped st ov σs w vk1‖) :=
                mul_le_mul hw hlip (norm_nonneg _) (by linarith)
            _ = ((1 + τ) * dpow n ((1 - σ / 8) * (L : ℝ))) *
                  ‖z4f L b T0 stopped st none σs w vk1 - z4f L b T0 stopped st ov σs w vk1‖ := by
                ring
            _ ≤ ρ * ((1 + (2 + τ) * (j : ℝ)) * ρ ^ j) :=
                mul_le_mul hτ_contr hih (norm_nonneg _) hρ0
        rw [hsplit]
        calc ‖(1 - w) * ((tf (promAt T0 st) σs none vk : ℂ) - (tf (promAt T0 st) σs ov vk : ℂ)) +
                w * (fullV (𝕜 := ℂ) L (extV xN) - fullV (𝕜 := ℂ) L (extV xO))‖
            ≤ (2 + τ) * ρ ^ (j + 1) + ρ * ((1 + (2 + τ) * (j : ℝ)) * ρ ^ j) :=
              (norm_add_le _ _).trans (add_le_add hterm1 hterm2)
          _ = (1 + (2 + τ) * ((j + 1 : ℕ) : ℝ)) * ρ ^ (j + 1) := by
              push_cast; rw [pow_succ]; ring
  have hf_nil : ‖z4f L b T0 stopped st none σs w [] - z4f L b T0 stopped st ov σs w []‖ ≤
      (1 + (2 + τ) / ((ε / 2) * Real.log ((n + 1 : ℕ) : ℝ))) *
        dpow n ((1 - ε) * (a.length : ℝ)) := by
    have h0 := hchain_diff m le_rfl
    simp only [Nat.sub_self, zero_mul, List.take_zero] at h0
    have hρm : ρ ^ m = dpow n ((1 - σ / 4) * (a.length : ℝ)) := by
      rw [dpow_pow, halen]; congr 1; push_cast; ring
    rw [hρm] at h0
    have hm_le : (m : ℝ) ≤ (a.length : ℝ) := by
      rw [halen]; exact_mod_cast Nat.le_mul_of_pos_right m hL1
    have hdp_split : dpow n ((1 - σ / 4) * (a.length : ℝ)) ≤
        dpow n ((ε / 2) * (a.length : ℝ)) * dpow n ((1 - ε) * (a.length : ℝ)) := by
      rw [← dpow_add, ← add_mul]
      exact dpow_mono hd (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
    have hmul_b := mul_dpow_le hd (α := ε / 2) (by linarith) (Nat.cast_nonneg a.length)
    have hdp1 : dpow n ((ε / 2) * (a.length : ℝ)) ≤ 1 :=
      dpow_le_one hd (mul_nonneg (by linarith) (Nat.cast_nonneg _))
    calc ‖z4f L b T0 stopped st none σs w [] - z4f L b T0 stopped st ov σs w []‖
        ≤ (1 + (2 + τ) * (m : ℝ)) *
            (dpow n ((ε / 2) * (a.length : ℝ)) * dpow n ((1 - ε) * (a.length : ℝ))) :=
          h0.trans (mul_le_mul_of_nonneg_left hdp_split (by positivity))
      _ = (dpow n ((ε / 2) * (a.length : ℝ)) +
            (2 + τ) * ((m : ℝ) * dpow n ((ε / 2) * (a.length : ℝ)))) *
            dpow n ((1 - ε) * (a.length : ℝ)) := by ring
      _ ≤ (1 + (2 + τ) * (1 / ((ε / 2) * Real.log ((n + 1 : ℕ) : ℝ)))) *
            dpow n ((1 - ε) * (a.length : ℝ)) := by
          refine mul_le_mul_of_nonneg_right (add_le_add hdp1 ?_) (dpow_nonneg _ _)
          refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          exact (mul_le_mul_of_nonneg_right hm_le (dpow_nonneg _ _)).trans hmul_b
      _ = (1 + (2 + τ) / ((ε / 2) * Real.log ((n + 1 : ℕ) : ℝ))) *
            dpow n ((1 - ε) * (a.length : ℝ)) := by ring
  have hQ_eps : ‖z4Q L b T0 stopped st ov σu σs w a‖ ≤ dpow n ((1 - ε) * (a.length : ℝ)) :=
    hQ.trans (dpow_mono hd (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)))
  have hvu : ‖((1 - bv σu : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_one_sub_bv σu
  have hyT : ‖(yT (pN n) σu σs a : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_yT_le (pN_bounds hd).1 (pN_bounds hd).2 σu σs a
  unfold z4U
  rw [hcase]
  dsimp only
  calc ‖(z4f L b T0 stopped st none σs w [] - z4f L b T0 stopped st ov σs w []) *
            ((1 - bv σu : ℝ) : ℂ) +
          z4Q L b T0 stopped st ov σu σs w a * (yT (pN n) σu σs a : ℂ)‖
      ≤ ‖z4f L b T0 stopped st none σs w [] - z4f L b T0 stopped st ov σs w []‖ * 1 +
          ‖z4Q L b T0 stopped st ov σu σs w a‖ * 1 := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul]; exact mul_le_mul_of_nonneg_left hvu (norm_nonneg _)
        · rw [norm_mul]; exact mul_le_mul_of_nonneg_left hyT (norm_nonneg _)
    _ ≤ (1 + (2 + τ) / ((ε / 2) * Real.log ((n + 1 : ℕ) : ℝ))) *
          dpow n ((1 - ε) * (a.length : ℝ)) + dpow n ((1 - ε) * (a.length : ℝ)) := by
        rw [mul_one, mul_one]; exact add_le_add hf_nil hQ_eps
    _ = (2 + (2 + τ) / ((ε / 2) * Real.log ((n + 1 : ℕ) : ℝ))) *
          dpow n ((1 - ε) * ((switchRoute L Bbuf ω g J).length : ℝ)) := by
        simp only [switchRoute, a]; ring

private lemma z4DO_U_case_c_bound {n L b : ℕ} (hd : 2 ≤ n + 1) (hL1 : 1 ≤ L) (hb2 : 2 ≤ b)
    (hK1r : IfK1OfReal n) (hK4c : IfK4cReach n)
    {lam ε σ r_k1 r₁ M_k1 Cs Cw : ℝ} (hε0 : 0 < ε) (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hσε : σ / 4 ≤ ε / 2) (hr₁ : 0 < r₁) (hr₁_k1 : r₁ ≤ r_k1) (hM_k1 : 0 ≤ M_k1) (hCw0 : 0 ≤ Cw)
    (hball_lt : (Cs + 2 * Cw) / Real.sqrt b < r₁)
    (hIb_le_one : |(SCAng.fwd (n + 1))^[b] 0 - (SCAng.fwd (n + 1))^[b - 1] 0| ≤ 1)
    (hsand_near : ∀ x ∈ SCAng.sandI (n + 1) b, |x - pN n| ≤ Cs / Real.sqrt b)
    (hblkA : ∀ (τ' : Pos n → Bool) (s : Pos n),
      DifferentiableOn ℂ (fun x : ShellIx n L → ℂ => blkA (𝕜 := ℂ) L (extV x) τ' s)
        (Metric.ball (neut n L) r_k1) ∧
      (∀ x ∈ Metric.ball (neut n L) r_k1,
        ‖blkA (𝕜 := ℂ) L (extV x) τ' s‖ ≤ dpow n ((1 - σ / 4) * (L : ℝ))) ∧
      ∀ k : ℕ, k ≤ 2 → ∀ x ∈ Metric.ball (neut n L) r_k1,
        ‖iteratedFDeriv ℂ k (fun x : ShellIx n L → ℂ => blkA (𝕜 := ℂ) L (extV x) τ' s) x‖ ≤ M_k1)
    (Bbuf : ℕ) (ω : ℝ) (T0 : PTree n)
    (Ostar : Finset ℕ) (mult : ℕ → ℕ) (isWit : Pos n → ℕ → Prop) (θ : Pos n → ℝ)
    (J : ℕ → Fin (n + 1)) (st : Pos n → Bool) (σu : Bool) (σs : Pos n → Bool)
    (w : ℂ) (g : ℕ) :
    let W := z1W (n + 1) (Blast L b) lam T0 Ostar mult isWit
    let stopped := stoppedFn L b T0 W θ
    let S := stopSet L b T0 W θ
    let a := k4a L Bbuf ω g J
    let ov : Option (Pos n × ℝ) := some (a, pN n)
    SC.Phi.K4.k4case2 L b Bbuf ω g T0 J (fun p => stopped p = true) = .c →
    (∀ (ov' : Option (Pos n × ℝ)), OvOK L b T0 stopped ov' →
      ∀ u ∈ regRootsT0 L b T0, isReached L b T0 W θ u → NotBelowOv ov' u →
        ‖z4f L b T0 stopped st ov' σs w u - (tf (promAt T0 st) σs ov' u : ℂ)‖ ≤
          |(SCAng.fwd (n + 1))^[b] 0 - (SCAng.fwd (n + 1))^[b - 1] 0| *
            ∑ y ∈ S.filter (fun y => u <+: y),
              dpow n ((1 - σ / 4) * ((y.length - u.length : ℕ) : ℝ))) →
    (∀ (v : Pos n), isRegOf L b T0 stopped v = true → NotBelowOv ov v → v ≠ a →
      (fun s : ShellIx n L => z4f L b T0 stopped st ov σs w (v ++ s.1)) ∈
        Metric.ball (neut n L) r₁) →
    ‖z4DO_U L b Bbuf ω g T0 J stopped st σu σs w‖ ≤
      (2 + M_k1 * ((n + 1 : ℕ) : ℝ) ^ L / ((ε / 2) * Real.log ((n + 1 : ℕ) : ℝ))) *
        ∑ y ∈ S, dpow n ((1 - ε) * (y.length : ℝ)) := by
  intro W stopped S a ov hcase hZ5_at hshell_ov
  have hb1 : 1 ≤ b := by omega
  have hcorig := k4case2_orig_of_eq.2.2.2 hcase
  have hReach : Reach L (isRegOf L b T0 stopped) a := hK4c hL1 hcase
  obtain ⟨m, hm1, halen, hmreg⟩ := hReach
  have hov : OvOK L b T0 stopped ov := fun a' pa' h => by
    simp only [ov, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, ⟨m, hm1, halen, hmreg⟩⟩
  have hReach0 : Reach L (isRegOf L b T0 (fun _ => false)) a := by
    have hpf : (fun p : Pos n => (false : Bool) = true) = (fun _ : Pos n => False) := by
      funext p; simp
    exact hK4c hL1 (by rw [hpf]; exact hcorig)
  obtain ⟨m0, _, halen0, hmreg0⟩ := hReach0
  have hm_eq : m0 = m := Nat.eq_of_mul_eq_mul_right (by omega : 0 < L) (halen0.symm.trans halen)
  rw [hm_eq] at hmreg0
  have hU_eq : z4U L b Bbuf ω g T0 J stopped st σu σs w =
      (z4f L b T0 stopped st none σs w [] - z4f L b T0 stopped st ov σs w []) *
        ((1 - bv σu : ℝ) : ℂ) +
      z4Q L b T0 stopped st ov σu σs w a * (yT (pN n) σu σs a : ℂ) := by
    simp [z4U, hcase, a, ov]
  have hUO_eq : z4UOrig L b Bbuf ω g T0 J st σu σs =
      ((tf (promAt T0 st) σs none [] : ℂ) - (tf (promAt T0 st) σs ov [] : ℂ)) *
        ((1 - bv σu : ℝ) : ℂ) +
      (k3Q L (promAt T0 st) (isRegOf L b T0 (fun _ => false)) ov σu σs a : ℂ) *
        (yT (pN n) σu σs a : ℂ) := by
    simp only [z4UOrig, k4U, hcorig, tf, a, ov]
    push_cast; rfl
  have hDO_eq : z4DO_U L b Bbuf ω g T0 J stopped st σu σs w =
      ((z4f L b T0 stopped st none σs w [] - (tf (promAt T0 st) σs none [] : ℂ)) -
        (z4f L b T0 stopped st ov σs w [] - (tf (promAt T0 st) σs ov [] : ℂ))) *
        ((1 - bv σu : ℝ) : ℂ) +
      (z4Q L b T0 stopped st ov σu σs w a -
        (k3Q L (promAt T0 st) (isRegOf L b T0 (fun _ => false)) ov σu σs a : ℂ)) *
        (yT (pN n) σu σs a : ℂ) := by
    rw [z4DO_U, hU_eq, hUO_eq]; ring
  -- Piece B1: root differences via `(Z5)` at `[]`
  have hnil_reg : ([] : Pos n) ∈ regRootsT0 L b T0 := by
    have := hmreg 0 (by omega); simp only [zero_mul, List.take_zero] at this
    exact isRegOf_mem_regRootsT0 this
  have hreach0 : isReached L b T0 W θ [] :=
    ⟨hnil_reg, fun u _ hpre hne => absurd (List.prefix_nil.mp hpre) hne⟩
  have hnb0_ov : NotBelowOv ov [] := fun a' pa' h ⟨hpre, _⟩ => by
    simp only [ov, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    have h1 := hpre.length_le; rw [halen] at h1
    have h2 : 1 ≤ m * L := Nat.mul_pos hm1 hL1
    simp only [List.length_nil] at h1; omega
  have hZ5_nil : ∀ (ov' : Option (Pos n × ℝ)), OvOK L b T0 stopped ov' → NotBelowOv ov' [] →
      ‖z4f L b T0 stopped st ov' σs w [] - (tf (promAt T0 st) σs ov' [] : ℂ)‖ ≤
        ∑ y ∈ S, dpow n ((1 - ε) * (y.length : ℝ)) := by
    intro ov' hov' hnb'
    have h := hZ5_at ov' hov' [] hnil_reg hreach0 hnb'
    have hfilt : S.filter (fun y => ([] : Pos n) <+: y) = S := by ext y; simp
    rw [hfilt] at h
    calc ‖z4f L b T0 stopped st ov' σs w [] - (tf (promAt T0 st) σs ov' [] : ℂ)‖
        ≤ 1 * ∑ y ∈ S, dpow n ((1 - σ / 4) * ((y.length - 0 : ℕ) : ℝ)) :=
          h.trans (mul_le_mul_of_nonneg_right hIb_le_one
            (Finset.sum_nonneg fun _ _ => dpow_nonneg _ _))
      _ ≤ ∑ y ∈ S, dpow n ((1 - ε) * (y.length : ℝ)) := by
          rw [one_mul]
          exact Finset.sum_le_sum fun y _ =>
            dpow_mono hd (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  have hS_nonneg : 0 ≤ ∑ y ∈ S, dpow n ((1 - ε) * (y.length : ℝ)) :=
    Finset.sum_nonneg fun _ _ => dpow_nonneg _ _
  have hB1 : ‖((z4f L b T0 stopped st none σs w [] - (tf (promAt T0 st) σs none [] : ℂ)) -
        (z4f L b T0 stopped st ov σs w [] - (tf (promAt T0 st) σs ov [] : ℂ))) *
        ((1 - bv σu : ℝ) : ℂ)‖ ≤ 2 * ∑ y ∈ S, dpow n ((1 - ε) * (y.length : ℝ)) := by
    have hvu : ‖((1 - bv σu : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_one_sub_bv σu
    rw [norm_mul]
    calc ‖(z4f L b T0 stopped st none σs w [] - (tf (promAt T0 st) σs none [] : ℂ)) -
            (z4f L b T0 stopped st ov σs w [] - (tf (promAt T0 st) σs ov [] : ℂ))‖ *
            ‖((1 - bv σu : ℝ) : ℂ)‖
        ≤ (∑ y ∈ S, dpow n ((1 - ε) * (y.length : ℝ)) +
            ∑ y ∈ S, dpow n ((1 - ε) * (y.length : ℝ))) * 1 :=
          mul_le_mul ((norm_sub_le _ _).trans (add_le_add
            (hZ5_nil none (fun _ _ h => nomatch h) (fun _ _ h => nomatch h))
            (hZ5_nil ov hov hnb0_ov))) hvu (norm_nonneg _) (by linarith)
      _ = 2 * ∑ y ∈ S, dpow n ((1 - ε) * (y.length : ℝ)) := by ring
  -- Piece B2: telescope `z4Q - k3QOrig` along `v_0, ..., v_{m-1}`
  have hvk_ne : ∀ k < m, a.take (k * L) ≠ a := fun k hkm heq => by
    have hv_len : (a.take (k * L)).length = k * L := by
      rw [List.length_take, halen]; exact min_eq_left (Nat.mul_le_mul_right L hkm.le)
    have := congrArg List.length heq; rw [hv_len, halen] at this
    have : k * L < m * L := Nat.mul_lt_mul_of_pos_right hkm (by omega)
    omega
  have hvk_nb : ∀ k < m, NotBelowOv ov (a.take (k * L)) := fun k hkm a' pa' h ⟨hpre, _⟩ => by
    simp only [ov, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    have hv_len : (a.take (k * L)).length = k * L := by
      rw [List.length_take, halen]; exact min_eq_left (Nat.mul_le_mul_right L hkm.le)
    have hle := hpre.length_le; rw [hv_len, halen] at hle
    have : k * L < m * L := Nat.mul_lt_mul_of_pos_right hkm (by omega)
    omega
  set A : ℕ → ℂ := fun k => z4bA L b T0 stopped st ov σu σs w (a.take (k * L))
    ((a.take ((k + 1) * L)).drop (k * L))
  set B : ℕ → ℂ := fun k => (bA L (promAt T0 st) ov σu σs (a.take (k * L))
    ((a.take ((k + 1) * L)).drop (k * L)) : ℂ)
  set ρ : ℝ := dpow n ((1 - σ / 4) * (L : ℝ))
  have hρ0 : 0 ≤ ρ := dpow_nonneg _ _
  have hρ1 : ρ ≤ 1 := dpow_le_one hd (mul_nonneg (by linarith) (Nat.cast_nonneg _))
  have hA_bd : ∀ k < m, ‖A k‖ ≤ ρ := fun k hkm => by
    dsimp only [A, z4bA]
    split_ifs
    · rw [norm_zero]; exact hρ0
    · set xk : ShellIx n L → ℂ := fun s => z4f L b T0 stopped st ov σs w (a.take (k * L) ++ s.1)
      have hxk_ball : xk ∈ Metric.ball (neut n L) r_k1 :=
        Metric.ball_subset_ball hr₁_k1 (hshell_ov (a.take (k * L)) (hmreg k hkm) (hvk_nb k hkm) (hvk_ne k hkm))
      have hcongr : blkA (𝕜 := ℂ) L
          (fun γ => z4f L b T0 stopped st ov σs w (a.take (k * L) ++ γ))
          (fun γ => σs (a.take (k * L) ++ γ)) ((a.take ((k + 1) * L)).drop (k * L)) =
          blkA (𝕜 := ℂ) L (extV xk) (fun γ => σs (a.take (k * L) ++ γ))
            ((a.take ((k + 1) * L)).drop (k * L)) :=
        blkA_congr L _ _ _ _ fun γ hγ => by simp [extV, xk, hγ]
      rw [hcongr]
      exact (hblkA _ _).2.1 xk hxk_ball
  have hx0_ball : ∀ k < m,
      (fun s : ShellIx n L => (tf (promAt T0 st) σs ov (a.take (k * L) ++ s.1) : ℂ)) ∈
        Metric.ball (neut n L) r_k1 := fun k hkm => by
    refine Metric.ball_subset_ball hr₁_k1 (mem_ball_of_coord_lt hr₁ fun s => ?_)
    have hv_reg : isRegOf L b T0 stopped (a.take (k * L)) = true := hmreg k hkm
    have hv_len : (a.take (k * L)).length = k * L := by
      rw [List.length_take, halen]; exact min_eq_left (Nat.mul_le_mul_right L hkm.le)
    have hnb_u : NotBelowOv ov (a.take (k * L) ++ s.1) := by
      intro a' pa' h ⟨hpre, hne⟩
      simp only [ov, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have hle := hpre.length_le
      rw [List.length_append, hv_len, s.2, halen] at hle
      have hle2 : (k + 1) * L ≤ m * L := Nat.mul_le_mul_right L (by omega)
      rw [Nat.add_mul, one_mul] at hle2
      have heq_len : a.length = (a.take (k * L) ++ s.1).length := by
        rw [List.length_append, hv_len, s.2, halen]; omega
      have heq : a = a.take (k * L) ++ s.1 := by
        have e := List.prefix_iff_eq_take.mp hpre
        rw [heq_len, List.take_length] at e; exact e
      exact hne heq
    obtain ⟨su, _, hmnsu, hprom_u, _, _, _, _⟩ :=
      shell_sub_prom_and_act hL1 hb2 hv_reg (le_of_eq s.2) st
    have hmn1 : b ≤ (promAt su (fun δ => st ((a.take (k * L) ++ s.1) ++ δ))).mn := by
      have := mn_le_prom (prom_promAt su (fun δ => st ((a.take (k * L) ++ s.1) ++ δ))); omega
    have hsand_u := tf_mem_sandI (σ := σs) hd hb1 hprom_u hmn1 hnb_u fun a' pa' h => by
      simp only [ov, Option.some.injEq, Prod.mk.injEq] at h; exact h.2.symm
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    calc |tf (promAt T0 st) σs ov (a.take (k * L) ++ s.1) - pN n|
        ≤ Cs / Real.sqrt b := hsand_near _ hsand_u
      _ ≤ (Cs + 2 * Cw) / Real.sqrt b := by
          have : 0 ≤ 2 * Cw / Real.sqrt b := by positivity
          have : (Cs + 2 * Cw) / Real.sqrt b = Cs / Real.sqrt b + 2 * Cw / Real.sqrt b := by ring
          linarith
      _ < r₁ := hball_lt
  have hB_bd : ∀ k < m, ‖B k‖ ≤ 1 := fun k hkm => by
    dsimp only [B, bA]
    cases hpar : parS σu σs (a.take (k * L)) with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← (hK1r L _).2.1]
      set x0k : ShellIx n L → ℂ := fun s =>
        (tf (promAt T0 st) σs ov (a.take (k * L) ++ s.1) : ℂ)
      have hcongr : blkA (𝕜 := ℂ) L
          (fun γ => (tf (promAt T0 st) σs ov (a.take (k * L) ++ γ) : ℂ))
          (fun γ => σs (a.take (k * L) ++ γ)) ((a.take ((k + 1) * L)).drop (k * L)) =
          blkA (𝕜 := ℂ) L (extV x0k) (fun γ => σs (a.take (k * L) ++ γ))
            ((a.take ((k + 1) * L)).drop (k * L)) :=
        blkA_congr L _ _ _ _ fun γ hγ => by simp [extV, x0k, hγ]
      rw [hcongr]
      exact ((hblkA _ _).2.1 x0k (hx0_ball k hkm)).trans hρ1
  have hAB_diff : ∀ j < m,
      ρ ^ j * ‖A j - B j‖ ≤
        M_k1 * ((n + 1 : ℕ) : ℝ) ^ L *
          ∑ y ∈ S.filter (fun y => (j + 1) * L ≤ y.length),
            dpow n ((1 - σ / 4) * (y.length : ℝ)) := by
    intro j hjm
    set vj := a.take (j * L)
    have hvj_reg : isRegOf L b T0 stopped vj = true := hmreg j hjm
    have hvj_len : vj.length = j * L := by
      rw [List.length_take, halen]; exact min_eq_left (Nat.mul_le_mul_right L hjm.le)
    have hvj_ne_ov : ∀ a' pa', ov = some (a', pa') → vj ≠ a' := fun a' pa' h => by
      simp only [ov, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; exact hvk_ne j hjm
    dsimp only [A, B, z4bA, bA]
    cases hpar : parS σu σs (a.take (j * L)) with
    | true =>
      simp only [↓reduceIte, Complex.ofReal_zero, sub_self, norm_zero, mul_zero]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => dpow_nonneg _ _)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← (hK1r L _).2.1]
      set xj : ShellIx n L → ℂ := fun s => z4f L b T0 stopped st ov σs w (vj ++ s.1)
      set x0j : ShellIx n L → ℂ := fun s => (tf (promAt T0 st) σs ov (vj ++ s.1) : ℂ)
      have hxj_ball : xj ∈ Metric.ball (neut n L) r_k1 :=
        Metric.ball_subset_ball hr₁_k1 (hshell_ov vj hvj_reg (hvk_nb j hjm) (hvk_ne j hjm))
      have hx0j_ball : x0j ∈ Metric.ball (neut n L) r_k1 := hx0_ball j hjm
      have hcongr1 : blkA (𝕜 := ℂ) L (fun γ => z4f L b T0 stopped st ov σs w (vj ++ γ))
          (fun γ => σs (vj ++ γ)) ((a.take ((j + 1) * L)).drop (j * L)) =
          blkA (𝕜 := ℂ) L (extV xj) (fun γ => σs (vj ++ γ)) ((a.take ((j + 1) * L)).drop (j * L)) :=
        blkA_congr L _ _ _ _ fun γ hγ => by simp [extV, xj, hγ]
      have hcongr2 : blkA (𝕜 := ℂ) L (fun γ => (tf (promAt T0 st) σs ov (vj ++ γ) : ℂ))
          (fun γ => σs (vj ++ γ)) ((a.take ((j + 1) * L)).drop (j * L)) =
          blkA (𝕜 := ℂ) L (extV x0j) (fun γ => σs (vj ++ γ)) ((a.take ((j + 1) * L)).drop (j * L)) :=
        blkA_congr L _ _ _ _ fun γ hγ => by simp [extV, x0j, hγ]
      rw [hcongr1, hcongr2]
      have hlip := ball_lip_of_holo
        (hblkA (fun γ => σs (vj ++ γ)) ((a.take ((j + 1) * L)).drop (j * L))).1
        (fun x hx => (hblkA (fun γ => σs (vj ++ γ))
          ((a.take ((j + 1) * L)).drop (j * L))).2.2 1 (by omega) x hx)
        hx0j_ball hxj_ball
      have hcoord : ∀ s : ShellIx n L,
          ρ ^ j * ‖xj s - x0j s‖ ≤ ((n + 1 : ℕ) : ℝ) ^ L *
            ∑ y ∈ S.filter (fun y => vj ++ s.1 <+: y), dpow n ((1 - σ / 4) * (y.length : ℝ)) := by
        intro s
        set u := vj ++ s.1
        have hu_len : u.length = (j + 1) * L := by
          rw [List.length_append, hvj_len, s.2]; ring
        have hnb_u : NotBelowOv ov u :=
          notBelowOv_append_shell hL1 hov hvj_reg (hvk_nb j hjm) hvj_ne_ov s.2
        obtain ⟨su, _, _, hprom_u, _, _, _, hact_u⟩ :=
          shell_sub_prom_and_act hL1 hb2 hvj_reg (le_of_eq s.2) st
        by_cases hua : u = a
        · have hf0_a : tf (promAt T0 st) σs ov u = pN n := by
            have hprom_a : (promAt T0 st).sub a = some (promAt su fun δ => st (vj ++ s.1 ++ δ)) := by
              rw [← hua]; exact hprom_u
            rw [hua]
            simp only [tf, tvO, ov, Bridge.occ]
            rw [sub_cutAt_self (promAt T0 st) a _ hprom_a]
            simp [Bridge.val]
          have hxj_a : xj s = (pN n : ℂ) := by
            simp only [xj, show vj ++ s.1 = a from hua, ov, z4f_at_ov]
          have hx0j_a : x0j s = (pN n : ℂ) := by
            simp only [x0j, show vj ++ s.1 = u from rfl, hf0_a]
          rw [hxj_a, hx0j_a, sub_self, norm_zero, mul_zero]
          exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => dpow_nonneg _ _)
        · by_cases hu_reg : u ∈ regRootsT0 L b T0
          · have hreach_u : isReached L b T0 W θ u := isReached_shell hL1 hvj_reg s.2 hu_reg
            have hZ5u := hZ5_at ov hov u hu_reg hreach_u hnb_u
            have h1 : ‖xj s - x0j s‖ ≤
                ∑ y ∈ S.filter (fun y => u <+: y),
                  dpow n ((1 - σ / 4) * ((y.length - u.length : ℕ) : ℝ)) := by
              calc ‖xj s - x0j s‖
                  ≤ 1 * ∑ y ∈ S.filter (fun y => u <+: y),
                      dpow n ((1 - σ / 4) * ((y.length - u.length : ℕ) : ℝ)) :=
                    hZ5u.trans (mul_le_mul_of_nonneg_right hIb_le_one
                      (Finset.sum_nonneg fun _ _ => dpow_nonneg _ _))
                _ = _ := one_mul _
            calc ρ ^ j * ‖xj s - x0j s‖
                ≤ ρ ^ j * ∑ y ∈ S.filter (fun y => u <+: y),
                    dpow n ((1 - σ / 4) * ((y.length - u.length : ℕ) : ℝ)) :=
                  mul_le_mul_of_nonneg_left h1 (pow_nonneg hρ0 j)
              _ = ∑ y ∈ S.filter (fun y => u <+: y),
                    ρ ^ j * dpow n ((1 - σ / 4) * ((y.length - u.length : ℕ) : ℝ)) :=
                  Finset.mul_sum _ _ _
              _ ≤ ∑ y ∈ S.filter (fun y => u <+: y),
                    ((n + 1 : ℕ) : ℝ) ^ L * dpow n ((1 - σ / 4) * (y.length : ℝ)) := by
                  refine Finset.sum_le_sum fun y hy => ?_
                  have huy : u <+: y := (Finset.mem_filter.mp hy).2
                  have hylen : (j + 1) * L ≤ y.length := by rw [← hu_len]; exact huy.length_le
                  have hjl : (j + 1) * L = j * L + L := by ring
                  have hsum_nat : j * L + (y.length - (j + 1) * L) + L = y.length := by omega
                  have hprod : ρ ^ j * dpow n ((1 - σ / 4) * ((y.length - u.length : ℕ) : ℝ)) =
                      ((n + 1 : ℕ) : ℝ) ^ ((1 - σ / 4) * (L : ℝ)) *
                        dpow n ((1 - σ / 4) * (y.length : ℝ)) := by
                    rw [dpow_pow, hu_len, ← dpow_add]
                    unfold dpow
                    have hdpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
                    rw [← Real.rpow_add hdpos]
                    congr 1
                    have hsum_r : ((j * L : ℕ) : ℝ) + ((y.length - (j + 1) * L : ℕ) : ℝ) +
                        (L : ℝ) = (y.length : ℝ) := by exact_mod_cast hsum_nat
                    push_cast at hsum_r ⊢
                    nlinarith
                  rw [hprod]
                  refine mul_le_mul_of_nonneg_right ?_ (dpow_nonneg _ _)
                  have hd1' : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
                  rw [← Real.rpow_natCast]
                  exact Real.rpow_le_rpow_of_exponent_le hd1' (by nlinarith)
              _ = ((n + 1 : ℕ) : ℝ) ^ L * ∑ y ∈ S.filter (fun y => u <+: y),
                    dpow n ((1 - σ / 4) * (y.length : ℝ)) := (Finset.mul_sum _ _ _).symm
          · have hnotreg_u : isRegOf L b T0 stopped u = false := by
              cases hr : isRegOf L b T0 stopped u with
              | false => rfl
              | true => exact absurd (isRegOf_mem_regRootsT0 hr) hu_reg
            have hall_false_u : ∀ δ : Pos n, stopped (u ++ δ) = false := fun δ => by
              rw [stoppedFn_eq_false_iff, mem_stopSet_iff]
              intro hp
              exact hu_reg (regRootsT0_prefix_closed hL1 ⟨j + 1, by rw [hu_len, mul_comm]⟩ hp.1)
            have hact_eq_prom : (actT b T0 stopped st).sub u = (promAt T0 st).sub u := by
              rw [hact_u, shortAt_false b su _ hall_false_u, hprom_u]
            have hnot1 : ¬ (u <+: a) := by
              intro hpre
              have e := List.prefix_iff_eq_take.mp hpre
              rw [hu_len] at e
              by_cases hj1m : j + 1 = m
              · apply hua
                rw [e, hj1m, ← halen, List.take_length]
              · have hj1lt : j + 1 < m := by omega
                have hreg1 := isRegOf_mem_regRootsT0 (hmreg (j + 1) hj1lt)
                rw [← e] at hreg1
                exact hu_reg hreg1
            have hnot2 : ¬ (a <+: u) := by
              intro hpre
              have hle := hpre.length_le
              rw [halen, hu_len] at hle
              have hle2 : (j + 1) * L ≤ m * L := Nat.mul_le_mul_right L (by omega)
              have heq_len : a.length = u.length := by rw [halen, hu_len]; omega
              have e := List.prefix_iff_eq_take.mp hpre
              rw [heq_len, List.take_length] at e
              exact hua e.symm
            have htf_eq : tf (actT b T0 stopped st) σs ov u = tf (promAt T0 st) σs ov u := by
              rw [tf_ov_eq_none_of_incomp _ σs a (pN n) u hnot2 hnot1,
                tf_ov_eq_none_of_incomp _ σs a (pN n) u hnot2 hnot1]
              simp only [tf, tv, Bridge.occ, hact_eq_prom]
            have hxj_eq : xj s = x0j s := by
              simp only [xj, x0j]
              rw [z4f_not_reg L b T0 stopped st ov σs w hnotreg_u (fun a' pa' h => by
                simp only [ov, Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩; exact hua), htf_eq]
            rw [hxj_eq, sub_self, norm_zero, mul_zero]
            exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => dpow_nonneg _ _)
      have hdisj_s : Set.PairwiseDisjoint (↑(Finset.univ : Finset (ShellIx n L)) : Set (ShellIx n L))
          (fun s : ShellIx n L => S.filter (fun y => vj ++ s.1 <+: y)) := by
        intro s₁ _ s₂ _ hne_s
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro y hy₁ hy₂
        have h1 : vj ++ s₁.1 <+: y := (Finset.mem_filter.mp hy₁).2
        have h2 : vj ++ s₂.1 <+: y := (Finset.mem_filter.mp hy₂).2
        have e1 := List.prefix_iff_eq_take.mp h1
        have e2 := List.prefix_iff_eq_take.mp h2
        rw [List.length_append, s₁.2] at e1
        rw [List.length_append, s₂.2] at e2
        have heq : vj ++ s₁.1 = vj ++ s₂.1 := e1.trans e2.symm
        rw [List.append_cancel_left_eq] at heq
        exact hne_s (Subtype.ext heq)
      have hsub_s : Finset.univ.biUnion (fun s : ShellIx n L => S.filter (fun y => vj ++ s.1 <+: y)) ⊆
          S.filter (fun y => (j + 1) * L ≤ y.length) := by
        intro y hy
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter] at hy ⊢
        rcases hy with ⟨s, hyS, hpre⟩
        refine ⟨hyS, ?_⟩
        have := hpre.length_le
        rw [List.length_append, hvj_len, s.2] at this
        have hjl : (j + 1) * L = j * L + L := by ring
        omega
      calc ρ ^ j * ‖blkA (𝕜 := ℂ) L (extV xj) (fun γ => σs (vj ++ γ))
                ((a.take ((j + 1) * L)).drop (j * L)) -
              blkA (𝕜 := ℂ) L (extV x0j) (fun γ => σs (vj ++ γ))
                ((a.take ((j + 1) * L)).drop (j * L))‖
          ≤ ρ ^ j * (M_k1 * ∑ s : ShellIx n L, ‖xj s - x0j s‖) :=
            mul_le_mul_of_nonneg_left hlip (pow_nonneg hρ0 j)
        _ = M_k1 * ∑ s : ShellIx n L, ρ ^ j * ‖xj s - x0j s‖ := by
            rw [mul_left_comm, Finset.mul_sum]
        _ ≤ M_k1 * ∑ s : ShellIx n L, ((n + 1 : ℕ) : ℝ) ^ L *
              ∑ y ∈ S.filter (fun y => vj ++ s.1 <+: y),
                dpow n ((1 - σ / 4) * (y.length : ℝ)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => hcoord s) hM_k1
        _ = M_k1 * ((n + 1 : ℕ) : ℝ) ^ L *
              ∑ y ∈ Finset.univ.biUnion (fun s : ShellIx n L => S.filter (fun y => vj ++ s.1 <+: y)),
                dpow n ((1 - σ / 4) * (y.length : ℝ)) := by
            rw [← Finset.mul_sum, Finset.sum_biUnion hdisj_s, mul_assoc]
        _ ≤ M_k1 * ((n + 1 : ℕ) : ℝ) ^ L *
              ∑ y ∈ S.filter (fun y => (j + 1) * L ≤ y.length),
                dpow n ((1 - σ / 4) * (y.length : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg hsub_s fun _ _ _ => dpow_nonneg _ _)
              (by positivity)
  have hQ_diff : ‖z4Q L b T0 stopped st ov σu σs w a -
      (k3Q L (promAt T0 st) (isRegOf L b T0 (fun _ => false)) ov σu σs a : ℂ)‖ ≤
      M_k1 * ((n + 1 : ℕ) : ℝ) ^ L / ((ε / 2) * Real.log ((n + 1 : ℕ) : ℝ)) *
        ∑ y ∈ S, dpow n ((1 - ε) * (y.length : ℝ)) := by
    rw [z4Q_prod L b hL1 T0 stopped st ov σu σs w a m halen hmreg,
      k3Q_prod_local L hL1 (promAt T0 st) (isRegOf L b T0 (fun _ => false)) ov σu σs a m halen hmreg0,
      Complex.ofReal_prod]
    calc ‖∏ k ∈ range m, A k - ∏ k ∈ range m, B k‖
        ≤ ∑ j ∈ range m, ρ ^ j * ‖A j - B j‖ :=
          norm_prod_sub_prod_weighted m A B hρ0 hA_bd hB_bd
      _ ≤ ∑ j ∈ range m, M_k1 * ((n + 1 : ℕ) : ℝ) ^ L *
            ∑ y ∈ S.filter (fun y => (j + 1) * L ≤ y.length),
              dpow n ((1 - σ / 4) * (y.length : ℝ)) :=
          Finset.sum_le_sum fun j hj => hAB_diff j (Finset.mem_range.mp hj)
      _ = M_k1 * ((n + 1 : ℕ) : ℝ) ^ L *
            ∑ j ∈ range m, ∑ y ∈ S,
              if (j + 1) * L ≤ y.length then dpow n ((1 - σ / 4) * (y.length : ℝ)) else 0 := by
          rw [← Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_filter]
      _ = M_k1 * ((n + 1 : ℕ) : ℝ) ^ L *
            ∑ y ∈ S, (((range m).filter (fun j => (j + 1) * L ≤ y.length)).card : ℝ) *
              dpow n ((1 - σ / 4) * (y.length : ℝ)) := by
          rw [Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ M_k1 * ((n + 1 : ℕ) : ℝ) ^ L *
            ∑ y ∈ S, (1 / ((ε / 2) * Real.log ((n + 1 : ℕ) : ℝ))) *
              dpow n ((1 - ε) * (y.length : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) (by positivity)
          have hcard : ((range m).filter (fun j => (j + 1) * L ≤ y.length)).card ≤ y.length := by
            have hsub : (range m).filter (fun j => (j + 1) * L ≤ y.length) ⊆ range y.length := by
              intro j hj
              have hj_le : (j + 1) * L ≤ y.length := (Finset.mem_filter.mp hj).2
              have : j + 1 ≤ (j + 1) * L := Nat.le_mul_of_pos_right (j + 1) hL1
              exact Finset.mem_range.mpr (by omega)
            exact (Finset.card_le_card hsub).trans (by simp)
          have hdp_split : dpow n ((1 - σ / 4) * (y.length : ℝ)) ≤
              dpow n ((ε / 2) * (y.length : ℝ)) * dpow n ((1 - ε) * (y.length : ℝ)) := by
            rw [← dpow_add, ← add_mul]
            exact dpow_mono hd (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
          have hmul_b := mul_dpow_le hd (α := ε / 2) (by linarith) (Nat.cast_nonneg y.length)
          calc (((range m).filter (fun j => (j + 1) * L ≤ y.length)).card : ℝ) *
                  dpow n ((1 - σ / 4) * (y.length : ℝ))
              ≤ (y.length : ℝ) *
                  (dpow n ((ε / 2) * (y.length : ℝ)) * dpow n ((1 - ε) * (y.length : ℝ))) :=
                mul_le_mul (Nat.cast_le.mpr hcard) hdp_split (dpow_nonneg _ _) (Nat.cast_nonneg _)
            _ = ((y.length : ℝ) * dpow n ((ε / 2) * (y.length : ℝ))) *
                  dpow n ((1 - ε) * (y.length : ℝ)) := by ring
            _ ≤ (1 / ((ε / 2) * Real.log ((n + 1 : ℕ) : ℝ))) *
                  dpow n ((1 - ε) * (y.length : ℝ)) :=
                mul_le_mul_of_nonneg_right hmul_b (dpow_nonneg _ _)
      _ = M_k1 * ((n + 1 : ℕ) : ℝ) ^ L / ((ε / 2) * Real.log ((n + 1 : ℕ) : ℝ)) *
            ∑ y ∈ S, dpow n ((1 - ε) * (y.length : ℝ)) := by
          rw [← Finset.mul_sum]; ring
  have hyT : ‖(yT (pN n) σu σs a : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_yT_le (pN_bounds hd).1 (pN_bounds hd).2 σu σs a
  rw [hDO_eq]
  calc ‖((z4f L b T0 stopped st none σs w [] - (tf (promAt T0 st) σs none [] : ℂ)) -
            (z4f L b T0 stopped st ov σs w [] - (tf (promAt T0 st) σs ov [] : ℂ))) *
            ((1 - bv σu : ℝ) : ℂ) +
          (z4Q L b T0 stopped st ov σu σs w a -
            (k3Q L (promAt T0 st) (isRegOf L b T0 (fun _ => false)) ov σu σs a : ℂ)) *
            (yT (pN n) σu σs a : ℂ)‖
      ≤ 2 * ∑ y ∈ S, dpow n ((1 - ε) * (y.length : ℝ)) +
          (M_k1 * ((n + 1 : ℕ) : ℝ) ^ L / ((ε / 2) * Real.log ((n + 1 : ℕ) : ℝ)) *
            ∑ y ∈ S, dpow n ((1 - ε) * (y.length : ℝ))) * 1 := by
        refine (norm_add_le _ _).trans (add_le_add hB1 ?_)
        rw [norm_mul]
        exact mul_le_mul hQ_diff hyT (norm_nonneg _) (by positivity)
    _ = (2 + M_k1 * ((n + 1 : ℕ) : ℝ) ^ L / ((ε / 2) * Real.log ((n + 1 : ℕ) : ℝ))) *
          ∑ y ∈ S, dpow n ((1 - ε) * (y.length : ℝ)) := by ring

/-- Proof of node `z6_u_forecast` (`proof/shortening.md:70–73, 98–101`). -/
theorem z6_u_forecast_proof (n : ℕ) :
    Z4AtOneStmt n → Z5DiskStmt n → PsiDerivNeutStmt n → Z6UForecastStmt n := by
  intro hZ4 hZ5 hPsi hd hK1h hK1r hPieces hK4c lam ε hε0 hε1 hlam0 hlam1
  set σ : ℝ := min (2 * ε) (min (4 * lam) (1 / 2))
  have hσ0 : 0 < σ := lt_min (by linarith) (lt_min (by linarith) (by norm_num))
  have hσ1 : σ < 1 := lt_of_le_of_lt (min_le_right _ _)
    (lt_of_le_of_lt (min_le_right _ _) (by norm_num))
  have hσlam : σ ≤ 4 * lam := le_trans (min_le_right _ _) (min_le_left _ _)
  have hσε : σ / 4 ≤ ε / 2 := by have : σ ≤ 2 * ε := min_le_left _ _; linarith
  have hσ4_lam : σ / 4 ≤ lam := by linarith
  have hα_lt1 : 1 - σ / 4 < 1 := by linarith
  obtain ⟨L₀_k1, hL₀_k1, hk1⟩ := hK1h (1 - σ / 4) hα_lt1
  obtain ⟨L₀_psi, hL₀_psi, hpsi⟩ := hPsi hd hK1h σ hσ0
  obtain ⟨L₀_z5, hL₀_z5, hz5⟩ := hZ5 hd hK1h hK1r hPieces lam σ hσ0 hσ1 hσlam hlam1
  obtain ⟨b₀_k5, hb₀_k5, hk5⟩ := SC.Proj.Bridge.layout_k5_chain hd hα_lt1
  obtain ⟨Cw, hCw0, hsand_w⟩ := SCAng.sand_width hd
  obtain ⟨Cs, hCs0, hsand_near⟩ := SC.Proj.K5.sandI_near hd
  refine ⟨max L₀_k1 (max L₀_psi L₀_z5), le_trans hL₀_k1 (le_max_left _ _), fun L hL => ?_⟩
  have hL_k1 : L₀_k1 ≤ L := le_trans (le_max_left _ _) hL
  have hL_psi : L₀_psi ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hL_z5 : L₀_z5 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  have hL1 : 1 ≤ L := le_trans hL₀_k1 hL_k1
  obtain ⟨r_k1, M_k1, hr_k1, hM_k1, hblkA, _, hfullV, _, _, _⟩ := hk1 L hL_k1
  obtain ⟨r₁, hr₁, hr₁_le, _, hpsi_lip⟩ := hpsi L hL_psi (min r_k1 1) (lt_min hr_k1 one_pos)
  have hr₁_k1 : r₁ ≤ r_k1 := le_trans hr₁_le (min_le_left _ _)
  have hr₁_one : r₁ ≤ 1 := le_trans hr₁_le (min_le_right _ _)
  obtain ⟨_, _, b₀_z5, hb₀_z5, hz5b⟩ := hz5 L hL_z5
  obtain ⟨b₀_ball, hb₀_ball, hball_rate⟩ :=
    SC.Proj.K5.exists_b0 (C := Cs + 2 * Cw) (r := r₁ / 2) (by linarith) (by linarith)
  refine ⟨max b₀_z5 (max b₀_k5 (max b₀_ball 2)),
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)),
    fun b hb => ?_⟩
  have hb_z5 : b₀_z5 ≤ b := le_trans (le_max_left _ _) hb
  have hb_k5 : b₀_k5 ≤ b := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hb
  have hb_ball : b₀_ball ≤ b :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hb
  have hb2 : 2 ≤ b :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hb
  have hb1 : 1 ≤ b := by omega
  obtain ⟨τ_z5, hτ_z5, hz5_main⟩ := hz5b b hb_z5
  have hd1 : (1 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < n + 1)
  have hlog_pos : 0 < Real.log ((n + 1 : ℕ) : ℝ) := Real.log_pos hd1
  have hτ_contr_pos : 0 < ((n + 1 : ℕ) : ℝ) ^ ((σ / 8) * (L : ℝ)) - 1 := by
    have : (1 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ ((σ / 8) * (L : ℝ)) :=
      Real.one_lt_rpow hd1 (mul_pos (by linarith) (by exact_mod_cast (by omega : 0 < L)))
    linarith
  set τ : ℝ := min τ_z5 (((n + 1 : ℕ) : ℝ) ^ ((σ / 8) * (L : ℝ)) - 1)
  have hτ0 : 0 < τ := lt_min hτ_z5 hτ_contr_pos
  have hτ_z5_le : τ ≤ τ_z5 := min_le_left _ _
  have hτ_contr : (1 + τ) * dpow n ((1 - σ / 8) * (L : ℝ)) ≤ dpow n ((1 - σ / 4) * (L : ℝ)) := by
    have h1 : 1 + τ ≤ ((n + 1 : ℕ) : ℝ) ^ ((σ / 8) * (L : ℝ)) := by
      have := min_le_right τ_z5 (((n + 1 : ℕ) : ℝ) ^ ((σ / 8) * (L : ℝ)) - 1); linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (dpow_nonneg n ((1 - σ / 8) * (L : ℝ)))
    refine h2.trans_eq ?_
    unfold dpow
    have hdpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by linarith
    rw [← Real.rpow_add hdpos]
    congr 1; ring
  have hball_lt : (Cs + 2 * Cw) / Real.sqrt b < r₁ :=
    lt_of_le_of_lt (hball_rate b hb_ball) (by linarith)
  have hIb_le_one : |(SCAng.fwd (n + 1))^[b] 0 - (SCAng.fwd (n + 1))^[b - 1] 0| ≤ 1 := by
    have h1 := SCAng.iter_mem hd b
    have h2 := SCAng.iter_mem hd (b - 1)
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  set C4A : ℝ := 2 + (2 + τ) / ((ε / 2) * Real.log ((n + 1 : ℕ) : ℝ))
  set C4B : ℝ := 2 + M_k1 * ((n + 1 : ℕ) : ℝ) ^ L / ((ε / 2) * Real.log ((n + 1 : ℕ) : ℝ))
  set C1A : ℝ := 2 + (1 + τ) * (M_k1 + 1)
  set C : ℝ := max C1A (max C4A C4B)
  have hC4A_nonneg : 0 ≤ C4A := by positivity
  have hC1A_nonneg : 0 ≤ C1A := by positivity
  have hC_nonneg : 0 ≤ C := le_trans hC1A_nonneg (le_max_left _ _)
  refine ⟨τ, C, hτ0, hC_nonneg, fun Bbuf ω _ _ T0 hbal Ostar mult isWit θ hTh hMult => ?_⟩
  intro W stopped S J st σu σs _ w hw g
  have hS_nonneg : 0 ≤ ∑ y ∈ S, dpow n ((1 - ε) * (y.length : ℝ)) :=
    Finset.sum_nonneg fun _ _ => dpow_nonneg _ _
  have hZ5_w : ∀ (ov' : Option (Pos n × ℝ)), OvOK L b T0 stopped ov' →
      ∀ u ∈ regRootsT0 L b T0, isReached L b T0 W θ u → NotBelowOv ov' u →
        ‖z4f L b T0 stopped st ov' σs w u - (tf (promAt T0 st) σs ov' u : ℂ)‖ ≤
          |(SCAng.fwd (n + 1))^[b] 0 - (SCAng.fwd (n + 1))^[b - 1] 0| *
            ∑ y ∈ S.filter (fun y => u <+: y),
              dpow n ((1 - σ / 4) * ((y.length - u.length : ℕ) : ℝ)) :=
    fun ov' hov' => ((hz5_main T0 hbal Ostar mult isWit θ hTh hMult st σs ov' hov').2
      w (hw.trans (by linarith))).1
  have hshell_w : ∀ (ov' : Option (Pos n × ℝ)), OvOK L b T0 stopped ov' →
      ∀ (v : Pos n), isRegOf L b T0 stopped v = true → NotBelowOv ov' v →
        (∀ a' pa', ov' = some (a', pa') → v ≠ a') →
        (fun s : ShellIx n L => z4f L b T0 stopped st ov' σs w (v ++ s.1)) ∈
          Metric.ball (neut n L) r₁ :=
    fun ov' hov' => shell_in_ball hd hL1 hb2 hr₁ hσ4_lam hCw0 (hsand_w b hb1) (hsand_near b hb1)
      hball_lt T0 Ostar mult isWit θ hTh st σs ov' w hov' (hZ5_w ov' hov')
  cases hcase : SC.Phi.K4.k4case2 L b Bbuf ω g T0 J (fun p => stopped p = true) with
  | b =>
      have hcorig := k4case2_orig_of_eq.2.1 hcase
      have hU0 : z4U L b Bbuf ω g T0 J stopped st σu σs w = 0 := by simp [z4U, hcase]
      have hUO0 : z4UOrig L b Bbuf ω g T0 J st σu σs = 0 := by simp [z4UOrig, k4U, hcorig]
      simp only [z4DO_U, hU0, hUO0, sub_self, norm_zero]
      exact ⟨mul_nonneg hC_nonneg (dpow_nonneg _ _), mul_nonneg hC_nonneg hS_nonneg⟩
  | d =>
      obtain ⟨hcorig, k, hk_le, hk_stop⟩ := k4case2_orig_of_eq.2.2.1 hcase
      have hU0 : z4U L b Bbuf ω g T0 J stopped st σu σs w = 0 := by simp [z4U, hcase]
      set y := SC.Phi.K4.chainPath J (k * L)
      have hyS : y ∈ S := stoppedFn_eq_true_iff.mp hk_stop
      have hy_len : y.length ≤ (switchRoute L Bbuf ω g J).length := by
        simp only [y, switchRoute, k4a, SC.Phi.K4.chainPath, List.length_map, List.length_range]
        exact (Nat.mul_le_mul_right L hk_le).trans (Nat.div_mul_le_self _ L)
      have hdp_y : dpow n ((1 - ε) * ((switchRoute L Bbuf ω g J).length : ℝ)) ≤
          ∑ y' ∈ S, dpow n ((1 - ε) * (y'.length : ℝ)) := by
        have h1 : dpow n ((1 - ε) * ((switchRoute L Bbuf ω g J).length : ℝ)) ≤
            dpow n ((1 - ε) * (y.length : ℝ)) :=
          dpow_mono hd (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hy_len) (by linarith))
        exact h1.trans (Finset.single_le_sum (f := fun y' : Pos n => dpow n ((1 - ε) * (y'.length : ℝ)))
          (fun _ _ => dpow_nonneg _ _) hyS)
      have hTh1 : ThOK (fun _ : Pos n => (1 : ℝ)) := fun _ => ⟨by norm_num, le_rfl⟩
      have hMult0 : MultOK (∅ : Finset ℕ) (fun _ => 1) := by simp [MultOK]
      have hst_empty : stoppedFn L b T0
          (z1W (n + 1) (Blast L b) lam T0 ∅ (fun _ => 1) (fun _ _ => False)) (fun _ => 1) =
          fun _ => false := by
        funext p
        rw [stoppedFn_eq_false_iff, mem_stopSet_iff]
        simp [z1W]
      have hcase0 : SC.Phi.K4.k4case2 L b Bbuf ω g T0 J
          (fun p => stoppedFn L b T0
            (z1W (n + 1) (Blast L b) lam T0 ∅ (fun _ => 1) (fun _ _ => False)) (fun _ => 1) p = true) =
          .c := by
        rw [hst_empty]
        have hpf : (fun p : Pos n => (false : Bool) = true) = (fun _ : Pos n => False) := by
          funext p; simp
        rw [hpf]; exact hcorig
      have hZ5_empty : ∀ (ov' : Option (Pos n × ℝ)),
          OvOK L b T0 (stoppedFn L b T0
            (z1W (n + 1) (Blast L b) lam T0 ∅ (fun _ => 1) (fun _ _ => False)) (fun _ => 1)) ov' →
          ∀ u ∈ regRootsT0 L b T0,
            isReached L b T0 (z1W (n + 1) (Blast L b) lam T0 ∅ (fun _ => 1) (fun _ _ => False)) (fun _ => 1) u →
            NotBelowOv ov' u →
            ‖z4f L b T0 (stoppedFn L b T0
                (z1W (n + 1) (Blast L b) lam T0 ∅ (fun _ => 1) (fun _ _ => False)) (fun _ => 1))
                st ov' σs 1 u - (tf (promAt T0 st) σs ov' u : ℂ)‖ ≤
              |(SCAng.fwd (n + 1))^[b] 0 - (SCAng.fwd (n + 1))^[b - 1] 0| *
                ∑ y' ∈ (stopSet L b T0
                    (z1W (n + 1) (Blast L b) lam T0 ∅ (fun _ => 1) (fun _ _ => False)) (fun _ => 1)).filter
                    (fun y' => u <+: y'),
                  dpow n ((1 - σ / 4) * ((y'.length - u.length : ℕ) : ℝ)) :=
        fun ov' hov' => ((hz5_main T0 hbal ∅ (fun _ => 1) (fun _ _ => False) (fun _ => 1)
          hTh1 hMult0 st σs ov' hov').2 1 (by rw [norm_one]; linarith)).1
      have hUO_eq : z4UOrig L b Bbuf ω g T0 J st σu σs =
          z4U L b Bbuf ω g T0 J (fun _ => false) st σu σs 1 :=
        (z4U_eq_orig_of_false hd hK1r hPieces hK4c hZ4 hL1 hb2 Bbuf ω g T0 st J σu σs).symm
      have hUO_bd : ‖z4UOrig L b Bbuf ω g T0 J st σu σs‖ ≤
          C4A * dpow n ((1 - ε) * ((switchRoute L Bbuf ω g J).length : ℝ)) := by
        rw [hUO_eq, ← hst_empty]
        exact z4U_case_c_bound hd hL1 hb2 hK4c hε0 hσε hr₁ hr₁_k1 hr₁_one hτ0 hτ_contr
          (fun τ' s x hx => (hblkA τ' s).2.1 x hx) hpsi_lip (hk5 b hb_k5) Bbuf ω T0
          ∅ (fun _ => 1) (fun _ _ => False) (fun _ => 1) J st σu σs 1 g
          (by rw [norm_one]; linarith) hcase0 fun ov' hov' =>
            shell_in_ball hd hL1 hb2 hr₁ hσ4_lam hCw0 (hsand_w b hb1) (hsand_near b hb1)
              hball_lt T0 ∅ (fun _ => 1) (fun _ _ => False) (fun _ => 1) hTh1 st σs ov' 1
              hov' (hZ5_empty ov' hov')
      refine ⟨by rw [hU0, norm_zero]; exact mul_nonneg hC_nonneg (dpow_nonneg _ _), ?_⟩
      rw [z4DO_U, hU0, zero_sub, norm_neg]
      calc ‖z4UOrig L b Bbuf ω g T0 J st σu σs‖
          ≤ C4A * ∑ y' ∈ S, dpow n ((1 - ε) * (y'.length : ℝ)) :=
            hUO_bd.trans (mul_le_mul_of_nonneg_left hdp_y hC4A_nonneg)
        _ ≤ C * ∑ y' ∈ S, dpow n ((1 - ε) * (y'.length : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (le_trans (le_max_left _ _) (le_max_right _ _)) hS_nonneg
  | a =>
      obtain ⟨hcorig, hsw0⟩ := k4case2_orig_of_eq.1 hcase
      have hdp0 : dpow n ((1 - ε) * ((switchRoute L Bbuf ω g J).length : ℝ)) = 1 := by
        simp [hsw0, dpow_zero]
      have hU_eq : z4U L b Bbuf ω g T0 J stopped st σu σs w =
          z4f L b T0 stopped st none σs w [] * ((1 - bv σu : ℝ) : ℂ) - (sp σs [] : ℂ) := by
        simp [z4U, hcase]
      have hUO_eq : z4UOrig L b Bbuf ω g T0 J st σu σs =
          (tf (promAt T0 st) σs none [] : ℂ) * ((1 - bv σu : ℝ) : ℂ) - (sp σs [] : ℂ) := by
        simp only [z4UOrig, k4U, hcorig, yT, parS, ↓reduceIte, tf]
        push_cast; rfl
      have hDO_eq : z4DO_U L b Bbuf ω g T0 J stopped st σu σs w =
          (z4f L b T0 stopped st none σs w [] - (tf (promAt T0 st) σs none [] : ℂ)) *
            ((1 - bv σu : ℝ) : ℂ) := by
        rw [z4DO_U, hU_eq, hUO_eq]; ring
      have hvu : ‖((1 - bv σu : ℝ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_one_sub_bv σu
      have hsp0 : ‖(sp σs [] : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs]; unfold sp bv; split_ifs <;> norm_num
      have hf0_bd : ‖(tf (promAt T0 st) σs none [] : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        have hm : 0 ≤ tf (promAt T0 st) σs none [] ∧ tf (promAt T0 st) σs none [] ≤ 1 :=
          Bridge.occ_mem hd (promAt T0 st) (σ := sp σs)
            (fun _ => by unfold sp bv; split_ifs <;> norm_num) []
        rw [abs_le]; constructor <;> linarith [hm.1, hm.2]
      by_cases hnil_reg : ([] : Pos n) ∈ regRootsT0 L b T0
      · have hreach0 : isReached L b T0 W θ [] :=
          ⟨hnil_reg, fun u _ hpre hne => absurd (List.prefix_nil.mp hpre) hne⟩
        have hZ50 := hZ5_w none (fun _ _ h => nomatch h) [] hnil_reg hreach0 (fun _ _ h => nomatch h)
        have hDO_f : ‖z4f L b T0 stopped st none σs w [] - (tf (promAt T0 st) σs none [] : ℂ)‖ ≤
            ∑ y ∈ S, dpow n ((1 - ε) * (y.length : ℝ)) := by
          have hfilt : S.filter (fun y => ([] : Pos n) <+: y) = S := by ext y; simp
          rw [hfilt] at hZ50
          calc ‖z4f L b T0 stopped st none σs w [] - (tf (promAt T0 st) σs none [] : ℂ)‖
              ≤ 1 * ∑ y ∈ S, dpow n ((1 - σ / 4) * ((y.length - 0 : ℕ) : ℝ)) :=
                hZ50.trans (mul_le_mul_of_nonneg_right hIb_le_one
                  (Finset.sum_nonneg fun _ _ => dpow_nonneg _ _))
            _ ≤ ∑ y ∈ S, dpow n ((1 - ε) * (y.length : ℝ)) := by
                rw [one_mul]
                refine Finset.sum_le_sum fun y _ =>
                  dpow_mono hd (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
        have hf_bd : ‖z4f L b T0 stopped st none σs w []‖ ≤ 1 + (1 + τ) * (M_k1 + 1) := by
          cases hreg0 : isRegOf L b T0 stopped [] with
          | false =>
              rw [z4f_not_reg L b T0 stopped st none σs w hreg0 (fun _ _ h => nomatch h),
                Complex.norm_real, Real.norm_eq_abs]
              have hm : 0 ≤ tf (actT b T0 stopped st) σs none [] ∧
                  tf (actT b T0 stopped st) σs none [] ≤ 1 :=
                Bridge.occ_mem hd (actT b T0 stopped st) (σ := sp σs)
                  (fun _ => by unfold sp bv; split_ifs <;> norm_num) []
              have h1 : |tf (actT b T0 stopped st) σs none []| ≤ 1 := by
                rw [abs_le]; constructor <;> linarith [hm.1, hm.2]
              have : 0 ≤ (1 + τ) * (M_k1 + 1) := by positivity
              linarith
          | true =>
              rw [z4f_unfold_reg hL1 T0 stopped st none σs w hreg0 (fun _ _ h => nomatch h)]
              set x0 : ShellIx n L → ℂ := fun s => z4f L b T0 stopped st none σs w ([] ++ s.1)
              have hx0_ball : x0 ∈ Metric.ball (neut n L) r_k1 :=
                Metric.ball_subset_ball hr₁_k1
                  (hshell_w none (fun _ _ h => nomatch h) [] hreg0 (fun _ _ h => nomatch h)
                    (fun _ _ h => nomatch h))
              have hfull0 : fullV (𝕜 := ℂ) L (fun s => z4f L b T0 stopped st none σs w ([] ++ s)) =
                  fullV (𝕜 := ℂ) L (extV x0) :=
                fullV_congr L _ _ fun s hs => by simp [extV, x0, hs]
              rw [hfull0]
              have hM0 : ‖fullV (𝕜 := ℂ) L (extV x0)‖ ≤ M_k1 := by
                have := hfullV.2 0 (by omega) x0 hx0_ball
                rwa [norm_iteratedFDeriv_zero] at this
              calc ‖(tf (promAt T0 st) σs none [] : ℂ) +
                      w * (fullV (𝕜 := ℂ) L (extV x0) - (tf (promAt T0 st) σs none [] : ℂ))‖
                  ≤ ‖(tf (promAt T0 st) σs none [] : ℂ)‖ +
                      ‖w‖ * (‖fullV (𝕜 := ℂ) L (extV x0)‖ + ‖(tf (promAt T0 st) σs none [] : ℂ)‖) := by
                    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
                    rw [norm_mul]
                    exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
                _ ≤ 1 + (1 + τ) * (M_k1 + 1) := by
                    refine add_le_add hf0_bd (mul_le_mul hw (add_le_add hM0 hf0_bd)
                      (by positivity) (by linarith))
        refine ⟨?_, ?_⟩
        · rw [hdp0, mul_one, hU_eq]
          calc ‖z4f L b T0 stopped st none σs w [] * ((1 - bv σu : ℝ) : ℂ) - (sp σs [] : ℂ)‖
              ≤ ‖z4f L b T0 stopped st none σs w []‖ * 1 + 1 := by
                refine (norm_sub_le _ _).trans (add_le_add ?_ hsp0)
                rw [norm_mul]; exact mul_le_mul_of_nonneg_left hvu (norm_nonneg _)
            _ ≤ C1A := by rw [mul_one]; simp only [C1A]; linarith
            _ ≤ C := le_max_left _ _
        · rw [hDO_eq, norm_mul]
          calc ‖z4f L b T0 stopped st none σs w [] - (tf (promAt T0 st) σs none [] : ℂ)‖ *
                  ‖((1 - bv σu : ℝ) : ℂ)‖
              ≤ (∑ y ∈ S, dpow n ((1 - ε) * (y.length : ℝ))) * 1 :=
                mul_le_mul hDO_f hvu (norm_nonneg _) hS_nonneg
            _ ≤ C * ∑ y ∈ S, dpow n ((1 - ε) * (y.length : ℝ)) := by
                rw [mul_one]
                have hC1 : (1 : ℝ) ≤ C := by
                  have : (1 : ℝ) ≤ C1A := by
                    have h0 : 0 ≤ (1 + τ) * (M_k1 + 1) := by positivity
                    simp only [C1A]; linarith
                  exact this.trans (le_max_left _ _)
                nlinarith
      · have hall_false : ∀ p, stopped p = false := fun p => by
          rw [stoppedFn_eq_false_iff, mem_stopSet_iff]
          intro hp
          exact hnil_reg (regRootsT0_prefix_closed hL1 (u := []) (δ := p) (dvd_zero L) (by simpa using hp.1))
        have hnotreg0 : isRegOf L b T0 stopped [] = false := by
          cases hr : isRegOf L b T0 stopped [] with
          | false => rfl
          | true => exact absurd (isRegOf_mem_regRootsT0 hr) hnil_reg
        have hact_eq : actT b T0 stopped st = promAt T0 st := by
          unfold actT; rw [shortAt_false b T0 stopped hall_false]
        have hf_eq : z4f L b T0 stopped st none σs w [] = (tf (promAt T0 st) σs none [] : ℂ) := by
          rw [z4f_not_reg L b T0 stopped st none σs w hnotreg0 (fun _ _ h => nomatch h), hact_eq]
        refine ⟨?_, ?_⟩
        · rw [hdp0, mul_one, hU_eq, hf_eq]
          calc ‖(tf (promAt T0 st) σs none [] : ℂ) * ((1 - bv σu : ℝ) : ℂ) - (sp σs [] : ℂ)‖
              ≤ 1 * 1 + 1 := by
                refine (norm_sub_le _ _).trans (add_le_add ?_ hsp0)
                rw [norm_mul]; exact mul_le_mul hf0_bd hvu (norm_nonneg _) zero_le_one
            _ ≤ C1A := by
                have h0 : 0 ≤ (1 + τ) * (M_k1 + 1) := by positivity
                simp only [C1A]; linarith
            _ ≤ C := le_max_left _ _
        · rw [hDO_eq, hf_eq, sub_self, zero_mul, norm_zero]
          exact mul_nonneg hC_nonneg hS_nonneg
  | c =>
      have hU_bd := z4U_case_c_bound hd hL1 hb2 hK4c hε0 hσε hr₁ hr₁_k1 hr₁_one hτ0 hτ_contr
        (fun τ' s x hx => (hblkA τ' s).2.1 x hx) hpsi_lip (hk5 b hb_k5) Bbuf ω T0
        Ostar mult isWit θ J st σu σs w g hw hcase hshell_w
      have hReach : Reach L (isRegOf L b T0 stopped) (k4a L Bbuf ω g J) := hK4c hL1 hcase
      have hov : OvOK L b T0 stopped (some (k4a L Bbuf ω g J, pN n)) := fun a' pa' h => by
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨rfl, hReach⟩
      have hDO_bd := z4DO_U_case_c_bound hd hL1 hb2 hK1r hK4c hε0 hσ0 hσ1 hσε hr₁ hr₁_k1 hM_k1
        hCw0 hball_lt hIb_le_one (hsand_near b hb1) hblkA Bbuf ω T0 Ostar mult isWit θ J st σu σs
        w g hcase hZ5_w fun v hv hnb hne =>
          hshell_w (some (k4a L Bbuf ω g J, pN n)) hov v hv hnb fun a' pa' h => by
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩; exact hne
      refine ⟨hU_bd.trans (mul_le_mul_of_nonneg_right
          (le_trans (le_max_left _ _) (le_max_right _ _)) (dpow_nonneg _ _)),
        hDO_bd.trans (mul_le_mul_of_nonneg_right
          (le_trans (le_max_right _ _) (le_max_right _ _)) hS_nonneg)⟩

end CritFPTAS.SCShort
