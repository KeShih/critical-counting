import CritFPTAS.SCTiesDefs
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List

/-!
# SC-TIES node proof: `m4_block_weight_sum` (`ties.md:67–69`; Claude line cl-design-scties)
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCTies.N

open Finset

/-- Two-variable geometric box sum, `k ≥ 1` (`ties.md:67`). -/
private theorem geo_box (Cη X Y : ℝ) (hC : 0 ≤ Cη) (hX0 : 0 ≤ X) (hX : X ≤ 1 / 2) (hY0 : 0 ≤ Y)
    (hY : Y < 1) (K L : ℕ) :
    ∑ p ∈ Ico 1 (K + 1) ×ˢ Ico 0 (L + 1), Cη * X ^ p.1 * Y ^ p.2 ≤ Cη * (2 * X) * (1 - Y)⁻¹ := by
  rw [Finset.sum_product]
  have h1 : ∑ k ∈ Ico 1 (K + 1), ∑ l ∈ Ico 0 (L + 1), Cη * X ^ k * Y ^ l =
      (∑ k ∈ Ico 1 (K + 1), Cη * X ^ k) * (∑ l ∈ Ico 0 (L + 1), Y ^ l) := by
    rw [Finset.sum_mul_sum]
  rw [h1]
  have hA : ∑ k ∈ Ico 1 (K + 1), Cη * X ^ k ≤ Cη * (2 * X) := by
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hC
    have hg := geom_sum_Ico_le_of_lt_one (m := 1) (n := K + 1) hX0 (by linarith)
    refine hg.trans ?_
    rw [pow_one, div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg hX0 (by linarith : (0 : ℝ) ≤ 1 - 2 * X)]
  have hB : ∑ l ∈ Ico 0 (L + 1), Y ^ l ≤ (1 - Y)⁻¹ := by
    have hg := geom_sum_Ico_le_of_lt_one (m := 0) (n := L + 1) hY0 hY
    rwa [pow_zero, one_div] at hg
  exact mul_le_mul hA hB (sum_nonneg fun l _ => pow_nonneg hY0 l)
    (mul_nonneg hC (by linarith))

/-- Fiberwise geometric bound over `(deg, len)` fibers (`ties.md:67`). -/
private theorem fiber_sum_le {α : Type} [DecidableEq α] (F : Finset α) (deg len : α → ℕ)
    (f : α → ℝ) (Cη X Y : ℝ) (hC : 0 ≤ Cη) (hX0 : 0 ≤ X) (hX : X ≤ 1 / 2) (hY0 : 0 ≤ Y)
    (hY : Y < 1) (hdeg : ∀ D ∈ F, 1 ≤ deg D)
    (hfib : ∀ k l : ℕ, ∑ D ∈ F.filter (fun D => deg D = k ∧ len D = l), f D ≤
      Cη * X ^ k * Y ^ l) :
    ∑ D ∈ F, f D ≤ Cη * (2 * X) * (1 - Y)⁻¹ := by
  have hmaps : ∀ D ∈ F, (deg D, len D) ∈ Ico 1 (F.sup deg + 1) ×ˢ Ico 0 (F.sup len + 1) := by
    intro D hD
    rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico]
    exact ⟨⟨hdeg D hD, Nat.lt_succ_of_le (Finset.le_sup (f := deg) hD)⟩,
      ⟨Nat.zero_le _, Nat.lt_succ_of_le (Finset.le_sup (f := len) hD)⟩⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine le_trans (Finset.sum_le_sum fun p _ => ?_)
    (geo_box Cη X Y hC hX0 hX hY0 hY (F.sup deg) (F.sup len))
  have hfeq : F.filter (fun D => (deg D, len D) = p) =
      F.filter (fun D => deg D = p.1 ∧ len D = p.2) :=
    Finset.filter_congr fun D _ => Prod.ext_iff
  rw [hfeq]
  exact hfib p.1 p.2

/-- Membership in a `foldr` union of blocks (`ties.md:67`). -/
private theorem mem_foldr_union_iff' {Tm : Type} [LinearOrder Tm] (r : List (Finset Tm)) (x : Tm) :
    x ∈ r.foldr (· ∪ ·) ∅ ↔ ∃ c ∈ r, x ∈ c := by
  induction r with
  | nil => simp
  | cons c r ih => simp [List.foldr_cons, Finset.mem_union, ih]

/-- Splitting a consecutive partition at its head block, membership form (`ties.md:67`). -/
private theorem consec_cons' {Tm : Type} [LinearOrder Tm] {T : Finset Tm} {b : Finset Tm}
    {r : List (Finset Tm)} (h : IsConsecPart T (b :: r)) :
    b.Nonempty ∧ IsConsecPart (r.foldr (· ∪ ·) ∅) r ∧
      (∀ x ∈ b, ∀ y ∈ r.foldr (· ∪ ·) ∅, x < y) ∧ (∀ x ∈ b, x ∈ T) ∧
      (∀ y ∈ r.foldr (· ∪ ·) ∅, y ∈ T) ∧ (∀ x ∈ T, x ∈ b ∨ x ∈ r.foldr (· ∪ ·) ∅) := by
  obtain ⟨hne, hpw, hU⟩ := h
  rw [List.pairwise_cons] at hpw
  refine ⟨hne b (List.mem_cons_self ..), ⟨fun c hc => hne c (List.mem_cons_of_mem _ hc), hpw.2, rfl⟩,
    ?_, ?_, ?_, ?_⟩
  · intro x hx y hy
    obtain ⟨c, hc, hyc⟩ := (mem_foldr_union_iff' r y).1 hy
    exact hpw.1 c hc x hx y hyc
  · intro x hx
    rw [← hU, List.foldr_cons]
    exact Finset.mem_union_left _ hx
  · intro y hy
    rw [← hU, List.foldr_cons]
    exact Finset.mem_union_right _ hy
  · intro x hx
    rw [← hU, List.foldr_cons, Finset.mem_union] at hx
    exact hx

/-- Two downward-closed subsets of `T` with equal size coincide (`ties.md:67`). -/
private theorem init_seg_eq {Tm : Type} [LinearOrder Tm] {T b₁ b₂ : Finset Tm}
    (h1 : b₁ ⊆ T) (h2 : b₂ ⊆ T) (d1 : ∀ x ∈ T, ∀ z ∈ b₁, x ≤ z → x ∈ b₁)
    (d2 : ∀ x ∈ T, ∀ z ∈ b₂, x ≤ z → x ∈ b₂) (hc : b₁.card = b₂.card) : b₁ = b₂ := by
  have hcomp : b₁ ⊆ b₂ ∨ b₂ ⊆ b₁ := by
    by_contra hnot
    rw [not_or] at hnot
    obtain ⟨h12, h21⟩ := hnot
    obtain ⟨x, hx1, hx2⟩ := Finset.not_subset.1 h12
    obtain ⟨y, hy2, hy1⟩ := Finset.not_subset.1 h21
    rcases le_total x y with hxy | hyx
    · exact hx2 (d2 x (h1 hx1) y hy2 hxy)
    · exact hy1 (d1 y (h2 hy2) x hx1 hyx)
  rcases hcomp with h | h
  · exact Finset.eq_of_subset_of_card_le h hc.ge
  · exact (Finset.eq_of_subset_of_card_le h hc.le).symm

section M4

variable {Tm Lst WordInst Desc : Type} [LinearOrder Tm]

/-- Inverse weight of one marked word (`ties.md:67`). -/
private def iwt (M : MarkedListSys Tm Lst WordInst Desc) (Dε ε : ℝ) (w : WordInst) : ℝ :=
  (m4Weight Dε ε (M.dDeg (M.wDesc w)) (M.dLen (M.wDesc w)))⁻¹

/-- Inverse weight of a list of marked words (`ties.md:67`). -/
private def Fwt (M : MarkedListSys Tm Lst WordInst Desc) (Dε ε : ℝ) (ws : List WordInst) : ℝ :=
  (ws.map (iwt M Dε ε)).prod

private theorem Fwt_nil (M : MarkedListSys Tm Lst WordInst Desc) (Dε ε : ℝ) :
    Fwt M Dε ε [] = 1 := by simp [Fwt]

private theorem Fwt_cons (M : MarkedListSys Tm Lst WordInst Desc) (Dε ε : ℝ) (w : WordInst)
    (r : List WordInst) : Fwt M Dε ε (w :: r) = iwt M Dε ε w * Fwt M Dε ε r := by
  simp [Fwt]

private theorem iwt_nonneg (M : MarkedListSys Tm Lst WordInst Desc) {Dε : ℝ} (hD : 0 < Dε)
    (ε : ℝ) (w : WordInst) : 0 ≤ iwt M Dε ε w :=
  inv_nonneg.2 (m4Weight_pos hD ε _ _).le

private theorem Fwt_nonneg (M : MarkedListSys Tm Lst WordInst Desc) {Dε : ℝ} (hD : 0 < Dε)
    (ε : ℝ) (ws : List WordInst) : 0 ≤ Fwt M Dε ε ws := by
  unfold Fwt
  refine List.prod_nonneg fun a ha => ?_
  obtain ⟨w, -, rfl⟩ := List.mem_map.1 ha
  exact iwt_nonneg M hD ε w

/-- The list weight factors over the words (`ties.md:67,73`). -/
private theorem inv_list_weight (M : MarkedListSys Tm Lst WordInst Desc) (Dε ε : ℝ) :
    ∀ ws : List WordInst,
      (m4Weight Dε ε ((ws.map (fun w => M.dDeg (M.wDesc w))).sum)
        ((ws.map (fun w => M.dLen (M.wDesc w))).sum))⁻¹ = Fwt M Dε ε ws := by
  intro ws
  induction ws with
  | nil => simp [Fwt, m4Weight]
  | cons w r ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, m4Weight_sum, mul_inv, ih,
      Fwt_cons]
    rfl

/-- `M4-COUNT` slot bound: the inverse weights of the descriptions admissible on a block of `m` marks sum to `≤ 2^{-m}` (`ties.md:67`). -/
private theorem slot_bound [DecidableEq Desc] (M : MarkedListSys Tm Lst WordInst Desc)
    (ε Cε : ℝ) (Cm : ℕ) (hε : 0 < ε) (hCε : 1 ≤ Cε)
    (hcount : ∀ (k l : ℕ) (F : Finset Desc),
      (∀ D ∈ F, (∃ L : Lst, ∃ w ∈ M.items L, M.wDesc w = D) ∧ M.dDeg D = k ∧ M.dLen D = l) →
        (F.card : ℝ) ≤ Cε ^ (1 + k) * Real.exp (ε * (l : ℝ)))
    (m : ℕ) (S' : Finset Desc)
    (hS' : ∀ D ∈ S', (∃ L : Lst, ∃ w ∈ M.items L, M.wDesc w = D) ∧ 1 ≤ M.dDeg D ∧
      m ≤ Cm * M.dDeg D) :
    ∑ D ∈ S', (m4Weight (m4WeightBase ε Cε Cm) ε (M.dDeg D) (M.dLen D))⁻¹ ≤ (1 / 2 : ℝ) ^ m := by
  set Dε := m4WeightBase ε Cε Cm with hDεdef
  set Y := Real.exp (-ε) with hYdef
  have hY0 : 0 ≤ Y := (Real.exp_pos _).le
  have hY1 : Y < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h1Y : 0 < 1 - Y := sub_pos.2 hY1
  have hCε0 : 0 ≤ Cε := by linarith
  have hA0 : 0 ≤ Cε / (1 - Y) := div_nonneg hCε0 h1Y.le
  have h2C : (0 : ℝ) < 2 ^ Cm := pow_pos (by norm_num) Cm
  have hDge : 2 * Cε * 2 ^ Cm * (1 + Cε / (1 - Y)) ≤ Dε := le_max_right _ _
  have hDpos : 0 < Dε := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hD2 : 2 * Cε * 2 ^ Cm ≤ Dε := by
    have : 2 * Cε * 2 ^ Cm ≤ 2 * Cε * 2 ^ Cm * (1 + Cε / (1 - Y)) := by
      have h0 : 0 ≤ 2 * Cε * 2 ^ Cm := by positivity
      nlinarith
    linarith
  set X := Cε * 2 ^ Cm / Dε with hXdef
  have hX0 : 0 ≤ X := div_nonneg (mul_nonneg hCε0 h2C.le) hDpos.le
  have hXle : X ≤ 1 / 2 := by
    rw [hXdef, div_le_iff₀ hDpos]
    linarith
  -- the final constant is at most one
  have hfin : Cε * (2 * X) * (1 - Y)⁻¹ ≤ 1 := by
    have key : (1 - Y) * (2 * Cε * 2 ^ Cm * (1 + Cε / (1 - Y))) =
        2 * Cε * 2 ^ Cm * ((1 - Y) + Cε) := by
      field_simp
    have hmain : Cε * 2 * (Cε * 2 ^ Cm) ≤ (1 - Y) * Dε := by
      have := mul_le_mul_of_nonneg_left hDge h1Y.le
      rw [key] at this
      have h3 : 0 ≤ 2 * Cε * 2 ^ Cm * (1 - Y) := by positivity
      nlinarith
    rw [hXdef, mul_inv_le_iff₀ h1Y, one_mul]
    rw [show Cε * (2 * (Cε * 2 ^ Cm / Dε)) = Cε * 2 * (Cε * 2 ^ Cm) / Dε by ring,
      div_le_iff₀ hDpos]
    linarith
  -- per-description comparison with the geometric envelope
  set f : Desc → ℝ := fun D => ((2 : ℝ) ^ Cm / Dε) ^ (M.dDeg D) * Real.exp (-(2 * ε * M.dLen D))
    with hfdef
  have hcmp : ∀ D ∈ S', (2 : ℝ) ^ m * (m4Weight Dε ε (M.dDeg D) (M.dLen D))⁻¹ ≤ f D := by
    intro D hD
    obtain ⟨-, -, hm⟩ := hS' D hD
    have hpow : (2 : ℝ) ^ m ≤ ((2 : ℝ) ^ Cm) ^ (M.dDeg D) := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) hm
    have hinv : (m4Weight Dε ε (M.dDeg D) (M.dLen D))⁻¹ =
        (Dε ^ (M.dDeg D))⁻¹ * Real.exp (-(2 * ε * M.dLen D)) := by
      unfold m4Weight
      rw [mul_inv, Real.exp_neg]
    rw [hinv, hfdef]
    simp only
    rw [div_pow, div_eq_mul_inv, mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right hpow
      (mul_nonneg (inv_nonneg.2 (pow_nonneg hDpos.le _)) (Real.exp_pos _).le)
  have hfib : ∀ k l : ℕ, ∑ D ∈ S'.filter (fun D => M.dDeg D = k ∧ M.dLen D = l), f D ≤
      Cε * X ^ k * Y ^ l := by
    intro k l
    have hconst : ∑ D ∈ S'.filter (fun D => M.dDeg D = k ∧ M.dLen D = l), f D =
        ((S'.filter (fun D => M.dDeg D = k ∧ M.dLen D = l)).card : ℝ) *
          (((2 : ℝ) ^ Cm / Dε) ^ k * Real.exp (-(2 * ε * l))) := by
      rw [Finset.sum_congr rfl (g := fun _ => ((2 : ℝ) ^ Cm / Dε) ^ k * Real.exp (-(2 * ε * l)))]
      · rw [Finset.sum_const, nsmul_eq_mul]
      · intro D hD
        obtain ⟨-, hk, hl⟩ := Finset.mem_filter.1 hD
        simp only [hfdef, hk, hl]
    rw [hconst]
    have hc := hcount k l (S'.filter (fun D => M.dDeg D = k ∧ M.dLen D = l)) (fun D hD => by
      obtain ⟨hDS, hk, hl⟩ := Finset.mem_filter.1 hD
      exact ⟨(hS' D hDS).1, hk, hl⟩)
    have hnn : 0 ≤ ((2 : ℝ) ^ Cm / Dε) ^ k * Real.exp (-(2 * ε * l)) :=
      mul_nonneg (pow_nonneg (div_nonneg h2C.le hDpos.le) k) (Real.exp_pos _).le
    refine (mul_le_mul_of_nonneg_right hc hnn).trans_eq ?_
    have hexp : Real.exp (ε * (l : ℝ)) * Real.exp (-(2 * ε * l)) = Y ^ l := by
      rw [← Real.exp_add, hYdef, ← Real.exp_nat_mul]
      congr 1
      ring
    calc Cε ^ (1 + k) * Real.exp (ε * (l : ℝ)) * (((2 : ℝ) ^ Cm / Dε) ^ k * Real.exp (-(2 * ε * l)))
        = Cε ^ (1 + k) * ((2 : ℝ) ^ Cm / Dε) ^ k *
            (Real.exp (ε * (l : ℝ)) * Real.exp (-(2 * ε * l))) := by ring
      _ = Cε * X ^ k * Y ^ l := by
          rw [hexp, hXdef]
          ring
  have hsumf := fiber_sum_le S' M.dDeg M.dLen f Cε X Y hCε0 hX0 hXle hY0 hY1
    (fun D hD => (hS' D hD).2.1) hfib
  have htot : (2 : ℝ) ^ m * ∑ D ∈ S', (m4Weight Dε ε (M.dDeg D) (M.dLen D))⁻¹ ≤ 1 := by
    rw [Finset.mul_sum]
    exact ((Finset.sum_le_sum hcmp).trans hsumf).trans hfin
  have h2m : (0 : ℝ) < 2 ^ m := pow_pos (by norm_num) m
  rw [one_div_pow, le_div_iff₀ h2m, mul_comm]
  exact htot

end M4

/-- `M4-COUNT`: per-block inverse-weight sum over marked-word lists with fixed marked set `T₀` is `≤ 2` (`ties.md:67–69`). -/
theorem m4_block_weight_sum_proof : ConsecPartCardStmt → M4CountStmt := by
  intro _hcp ε Cε Cm hε hCε hCm Tm Lst WordInst Desc _ _ _ _ _ M hitem hcount T₀
  classical
  set Dε := m4WeightBase ε Cε Cm with hDεdef
  have hDpos : 0 < Dε := lt_of_lt_of_le zero_lt_one (m4WeightBase_ge_one ε Cε Cm)
  -- the generalized claim, by strong induction on the size of the marked set
  have claim : ∀ n, ∀ T : Finset Tm, T.card = n → ∀ 𝓦 : Finset (List WordInst),
      (∀ ws ∈ 𝓦, IsConsecPart T (ws.map M.wMarks) ∧ ∀ w ∈ ws, ∃ L, w ∈ M.items L) →
      ∑ ws ∈ 𝓦, Fwt M Dε ε ws ≤ 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro T hTn 𝓦 h𝓦
    by_cases hT : T = ∅
    · -- empty marked set: only the empty list
      have hnil : ∀ ws ∈ 𝓦, ws = [] := by
        intro ws hws
        cases ws with
        | nil => rfl
        | cons w rest =>
          exfalso
          have hc := (h𝓦 _ hws).1
          rw [List.map_cons] at hc
          obtain ⟨hne, -, -, hbT, -, -⟩ := consec_cons' hc
          obtain ⟨x, hx⟩ := hne
          have hxT : x ∈ T := hbT x hx
          rw [hT] at hxT
          exact Finset.notMem_empty _ hxT
      have hsub : 𝓦 ⊆ {[]} := fun ws hws => Finset.mem_singleton.2 (hnil ws hws)
      calc ∑ ws ∈ 𝓦, Fwt M Dε ε ws ≤ ∑ ws ∈ ({[]} : Finset (List WordInst)), Fwt M Dε ε ws :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ws _ _ => Fwt_nonneg M hDpos ε ws)
        _ = 1 := by rw [Finset.sum_singleton, Fwt_nil]
    · -- nonempty marked set: peel the first word
      have hcons : ∀ ws ∈ 𝓦, ∃ w₀ r, ws = w₀ :: r := by
        intro ws hws
        cases ws with
        | nil =>
          exfalso
          apply hT
          have hc := (h𝓦 _ hws).1
          rw [← hc.2.2]
          rfl
        | cons w r => exact ⟨w, r, rfl⟩
      -- facts about a head word
      have hhead : ∀ ws ∈ 𝓦, ∀ w₀ r, ws = w₀ :: r →
          (M.wMarks w₀).Nonempty ∧ M.wMarks w₀ ⊆ T ∧
          (∀ x ∈ T, ∀ z ∈ M.wMarks w₀, x ≤ z → x ∈ M.wMarks w₀) ∧
          IsConsecPart (T.filter (fun x => x ∉ M.wMarks w₀)) (r.map M.wMarks) := by
        intro ws hws w₀ r hwr
        have hc := (h𝓦 _ hws).1
        rw [hwr, List.map_cons] at hc
        obtain ⟨hne, hr, hlt, hbT, hUT, hsp⟩ := consec_cons' hc
        refine ⟨hne, fun x hx => hbT x hx, ?_, ?_⟩
        · intro x hxT z hz hxz
          by_contra hxb
          have hxU := (hsp x hxT).resolve_left hxb
          exact absurd (hlt z hz x hxU) (not_lt.2 hxz)
        · refine ⟨hr.1, hr.2.1, ?_⟩
          ext x
          rw [Finset.mem_filter]
          constructor
          · intro hxU
            exact ⟨hUT x hxU, fun hxb => lt_irrefl x (hlt x hxb x hxU)⟩
          · rintro ⟨hxT, hxb⟩
            exact (hsp x hxT).resolve_left hxb
      set Heads : Finset WordInst := 𝓦.biUnion (fun ws => ws.head?.toFinset) with hHeads
      have hmemH : ∀ w₀, w₀ ∈ Heads ↔ ∃ ws ∈ 𝓦, ws.head? = some w₀ := by
        intro w₀
        rw [hHeads, Finset.mem_biUnion]
        simp [Option.mem_toFinset]
      have hmaps : ∀ ws ∈ 𝓦, ws.head? ∈ Heads.image some := by
        intro ws hws
        obtain ⟨w₀, r, rfl⟩ := hcons ws hws
        exact Finset.mem_image.2 ⟨w₀, (hmemH w₀).2 ⟨_, hws, rfl⟩, rfl⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps,
        Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
      -- each fiber is a head times a smaller instance
      have hfib : ∀ w₀ ∈ Heads,
          ∑ ws ∈ 𝓦.filter (fun ws => ws.head? = some w₀), Fwt M Dε ε ws ≤ iwt M Dε ε w₀ := by
        intro w₀ hw₀
        obtain ⟨ws₀, hws₀, hh₀⟩ := (hmemH w₀).1 hw₀
        have hform : ∀ ws ∈ 𝓦.filter (fun ws => ws.head? = some w₀), ws = w₀ :: ws.tail := by
          intro ws hws
          obtain ⟨-, hh⟩ := Finset.mem_filter.1 hws
          cases ws with
          | nil => simp at hh
          | cons a r =>
            simp only [List.head?_cons, Option.some.injEq] at hh
            rw [hh]
            rfl
        have hsplit : ∀ ws ∈ 𝓦.filter (fun ws => ws.head? = some w₀),
            Fwt M Dε ε ws = iwt M Dε ε w₀ * Fwt M Dε ε ws.tail := by
          intro ws hws
          conv_lhs => rw [hform ws hws]
          rw [Fwt_cons]
        rw [Finset.sum_congr rfl hsplit, ← Finset.mul_sum,
          ← Finset.sum_image (f := Fwt M Dε ε) (g := List.tail) (fun x hx y hy hxy => by
            rw [hform x hx, hform y hy, hxy])]
        refine mul_le_of_le_one_right (iwt_nonneg M hDpos ε w₀) ?_
        -- the tails partition `T` minus the head block
        obtain ⟨r₀, hr₀⟩ : ∃ r₀, ws₀ = w₀ :: r₀ := by
          obtain ⟨a, r, rfl⟩ := hcons ws₀ hws₀
          simp only [List.head?_cons, Option.some.injEq] at hh₀
          exact ⟨r, by rw [hh₀]⟩
        obtain ⟨hne₀, hsub₀, -, -⟩ := hhead ws₀ hws₀ w₀ r₀ hr₀
        have hlt : (T.filter (fun x => x ∉ M.wMarks w₀)).card < n := by
          rw [← hTn]
          refine Finset.card_lt_card (Finset.filter_ssubset.2 ?_)
          obtain ⟨x, hx⟩ := hne₀
          exact ⟨x, hsub₀ hx, by simpa using hx⟩
        refine ih _ hlt _ rfl _ ?_
        intro r hr
        obtain ⟨ws, hws, rfl⟩ := Finset.mem_image.1 hr
        have hwsF := (Finset.mem_filter.1 hws).1
        have hwsf := hform ws hws
        refine ⟨(hhead ws hwsF w₀ ws.tail hwsf).2.2.2, fun w hw => ?_⟩
        exact (h𝓦 ws hwsF).2 w (List.mem_of_mem_tail hw)
      refine (Finset.sum_le_sum hfib).trans ?_
      -- facts about all heads
      have hHfacts : ∀ w₀ ∈ Heads, (∃ L, w₀ ∈ M.items L) ∧ (M.wMarks w₀).Nonempty ∧
          M.wMarks w₀ ⊆ T ∧ (∀ x ∈ T, ∀ z ∈ M.wMarks w₀, x ≤ z → x ∈ M.wMarks w₀) := by
        intro w₀ hw₀
        obtain ⟨ws, hws, hh⟩ := (hmemH w₀).1 hw₀
        obtain ⟨a, r, rfl⟩ := hcons ws hws
        simp only [List.head?_cons, Option.some.injEq] at hh
        subst hh
        obtain ⟨h1, h2, h3, -⟩ := hhead _ hws a r rfl
        exact ⟨(h𝓦 _ hws).2 a (List.mem_cons_self ..), h1, h2, h3⟩
      -- group heads by their marks
      rw [← Finset.sum_fiberwise_of_maps_to (g := M.wMarks) (t := Heads.image M.wMarks)
        (fun w hw => Finset.mem_image_of_mem _ hw)]
      have hblock : ∀ b ∈ Heads.image M.wMarks,
          ∑ w ∈ Heads.filter (fun w => M.wMarks w = b), iwt M Dε ε w ≤ (1 / 2 : ℝ) ^ b.card := by
        intro b hb
        have hinj : Set.InjOn M.wDesc (Heads.filter (fun w => M.wMarks w = b) : Set WordInst) := by
          intro w₁ hw₁ w₂ hw₂ hd
          have h1 := (Finset.mem_filter.1 hw₁).2
          have h2 := (Finset.mem_filter.1 hw₂).2
          exact M.htrans w₁ w₂ hd (h1.trans h2.symm)
        have hre : ∑ w ∈ Heads.filter (fun w => M.wMarks w = b), iwt M Dε ε w =
            ∑ D ∈ (Heads.filter (fun w => M.wMarks w = b)).image M.wDesc,
              (m4Weight Dε ε (M.dDeg D) (M.dLen D))⁻¹ := by
          rw [Finset.sum_image hinj]
          rfl
        rw [hre]
        refine slot_bound M ε Cε Cm hε hCε hcount b.card _ ?_
        intro D hD
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hD
        obtain ⟨hwH, hwb⟩ := Finset.mem_filter.1 hw
        obtain ⟨⟨L, hL⟩, -, -, -⟩ := hHfacts w hwH
        obtain ⟨hd1, hdm⟩ := hitem L w hL
        exact ⟨⟨L, w, hL, rfl⟩, hd1, hwb ▸ hdm⟩
      refine (Finset.sum_le_sum hblock).trans ?_
      -- distinct head blocks have distinct sizes
      have hcinj : Set.InjOn Finset.card (Heads.image M.wMarks : Set (Finset Tm)) := by
        intro b₁ hb₁ b₂ hb₂ hc
        obtain ⟨w₁, hw₁, rfl⟩ := Finset.mem_image.1 hb₁
        obtain ⟨w₂, hw₂, rfl⟩ := Finset.mem_image.1 hb₂
        obtain ⟨-, -, s1, d1⟩ := hHfacts w₁ hw₁
        obtain ⟨-, -, s2, d2⟩ := hHfacts w₂ hw₂
        exact init_seg_eq s1 s2 d1 d2 hc
      rw [← Finset.sum_image (f := fun m => (1 / 2 : ℝ) ^ m) hcinj]
      have hsubI : (Heads.image M.wMarks).image Finset.card ⊆ Ico 1 (T.card + 1) := by
        intro m hm
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hm
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hb
        obtain ⟨-, hne, hsub, -⟩ := hHfacts w hw
        rw [Finset.mem_Ico]
        exact ⟨Finset.card_pos.2 hne, Nat.lt_succ_of_le (Finset.card_le_card hsub)⟩
      calc ∑ m ∈ (Heads.image M.wMarks).image Finset.card, (1 / 2 : ℝ) ^ m
          ≤ ∑ m ∈ Ico 1 (T.card + 1), (1 / 2 : ℝ) ^ m :=
            Finset.sum_le_sum_of_subset_of_nonneg hsubI (fun m _ _ => by positivity)
        _ ≤ (1 / 2 : ℝ) ^ 1 / (1 - 1 / 2) := geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)
        _ = 1 := by norm_num
  -- apply the claim to the lists of `T₀`
  have hFL : ∀ L, (m4Weight Dε ε (M.totDeg L) (M.totLen L))⁻¹ = Fwt M Dε ε (M.items L) :=
    fun L => inv_list_weight M Dε ε (M.items L)
  rw [Finset.sum_congr rfl (fun L _ => hFL L),
    ← Finset.sum_image (f := Fwt M Dε ε) (g := M.items) (fun x _ y _ h => M.huniq h)]
  refine (claim _ T₀ rfl _ ?_).trans (by norm_num)
  intro ws hws
  obtain ⟨L, hL, rfl⟩ := Finset.mem_image.1 hws
  have hTL : M.T L = T₀ := (Finset.mem_filter.1 hL).2
  refine ⟨hTL ▸ M.hpart L, fun w hw => ⟨L, hw⟩⟩

end CritFPTAS.SCTies.N
