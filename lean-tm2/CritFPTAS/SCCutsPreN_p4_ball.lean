import CritFPTAS.SCCutsPreStmts
import CritFPTAS.WalksPaths

/-!
# CUTS-PRE node [P4-BALL] `p4_ball`: proof of `P4BallStmt` (`cuts.md:39`, `SCCutsPreNodes.lean:117`)
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CritFPTAS.SCCutsPre.N

open CritFPTAS.SCCutsPre

namespace p4_ball_aux

/-! ## Elementary growth bound -/

/-- `(m + 1)^7 ≤ 2^m` for `m ≥ 40` (`cuts.md:39`). -/
private lemma pow7_le_two_pow : ∀ m : ℕ, 40 ≤ m → (m + 1) ^ 7 ≤ 2 ^ m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hmul : 41 * (m + 2) ≤ 42 * (m + 1) := by omega
    have hpow : 41 ^ 7 * (m + 2) ^ 7 ≤ 42 ^ 7 * (m + 1) ^ 7 := by
      simpa only [mul_pow] using Nat.pow_le_pow_left hmul 7
    have h42 : 42 ^ 7 ≤ 2 * 41 ^ 7 := by norm_num
    have hstep : 41 ^ 7 * (m + 2) ^ 7 ≤ 41 ^ 7 * (2 * (m + 1) ^ 7) := by
      calc 41 ^ 7 * (m + 2) ^ 7 ≤ 42 ^ 7 * (m + 1) ^ 7 := hpow
        _ ≤ (2 * 41 ^ 7) * (m + 1) ^ 7 := Nat.mul_le_mul_right _ h42
        _ = 41 ^ 7 * (2 * (m + 1) ^ 7) := by ring
    have hle : (m + 2) ^ 7 ≤ 2 * (m + 1) ^ 7 :=
      Nat.le_of_mul_le_mul_left hstep (by norm_num)
    calc (m + 1 + 1) ^ 7 = (m + 2) ^ 7 := rfl
      _ ≤ 2 * (m + 1) ^ 7 := hle
      _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (m + 1) := by rw [pow_succ']

/-- For `h` large enough, `C (1 + 2⌊h/5⌋)^6 d^{-h} < (d+1)^{-1} d^{-2⌊h/5⌋}` (`cuts.md:39`). -/
private lemma exists_h0_bound {d : ℕ} (hd : 2 ≤ d) {C : ℝ} (hC : 0 ≤ C) :
    ∃ h₀ : ℕ, ∀ h : ℕ, h₀ ≤ h →
      C * (1 + ((2 * (h / 5) : ℕ) : ℝ)) ^ 6 * ((d : ℝ)⁻¹) ^ h <
        ((d : ℝ) + 1)⁻¹ * ((d : ℝ)⁻¹) ^ (2 * (h / 5)) := by
  set M : ℝ := 64 * ((d : ℝ) + 1) * C with hM_def
  refine ⟨2 * max 40 (⌈M⌉₊ + 1), fun h hh => ?_⟩
  set l := h / 5 with hl_def
  set k := h / 2 with hk_def
  have hk40 : 40 ≤ k := by omega
  have hkM : ⌈M⌉₊ + 1 ≤ k := by omega
  have h2lk : 2 * l + k ≤ h := by omega
  have h2lh : 2 * l ≤ h := by omega
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdp1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hlin : (1 : ℝ) + ((2 * l : ℕ) : ℝ) ≤ 2 * (((k + 1 : ℕ) : ℝ)) := by
    have : 1 + 2 * l ≤ 2 * (k + 1) := by omega
    exact_mod_cast this
  have hpow6 : (1 + ((2 * l : ℕ) : ℝ)) ^ 6 ≤ 64 * (((k + 1 : ℕ) : ℝ)) ^ 6 := by
    calc (1 + ((2 * l : ℕ) : ℝ)) ^ 6 ≤ (2 * (((k + 1 : ℕ) : ℝ))) ^ 6 :=
          pow_le_pow_left₀ (by positivity) hlin 6
      _ = 64 * (((k + 1 : ℕ) : ℝ)) ^ 6 := by ring
  have hMlt : M < ((k + 1 : ℕ) : ℝ) := by
    have h1 : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
    have h2 : (⌈M⌉₊ : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : ⌈M⌉₊ < k + 1)
    linarith
  have hkpow7 : (((k + 1 : ℕ) : ℝ)) ^ 7 ≤ (2 : ℝ) ^ k := by
    exact_mod_cast pow7_le_two_pow k hk40
  have hmain : ((d : ℝ) + 1) * C * (1 + ((2 * l : ℕ) : ℝ)) ^ 6 < (d : ℝ) ^ (h - 2 * l) := by
    have hkpos : (0 : ℝ) < (((k + 1 : ℕ) : ℝ)) ^ 6 := by positivity
    calc ((d : ℝ) + 1) * C * (1 + ((2 * l : ℕ) : ℝ)) ^ 6
        ≤ ((d : ℝ) + 1) * C * (64 * (((k + 1 : ℕ) : ℝ)) ^ 6) :=
          mul_le_mul_of_nonneg_left hpow6 (by positivity)
      _ = M * (((k + 1 : ℕ) : ℝ)) ^ 6 := by rw [hM_def]; ring
      _ < ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ)) ^ 6 :=
          mul_lt_mul_of_pos_right hMlt hkpos
      _ = (((k + 1 : ℕ) : ℝ)) ^ 7 := by ring
      _ ≤ (2 : ℝ) ^ k := hkpow7
      _ ≤ (d : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) hd2 k
      _ ≤ (d : ℝ) ^ (h - 2 * l) := pow_le_pow_right₀ hd1 (by omega)
  have hfac : (0 : ℝ) < ((d : ℝ) + 1) * (d : ℝ) ^ h := by positivity
  refine lt_of_mul_lt_mul_right ?_ hfac.le
  have hlhs : C * (1 + ((2 * l : ℕ) : ℝ)) ^ 6 * ((d : ℝ)⁻¹) ^ h *
      (((d : ℝ) + 1) * (d : ℝ) ^ h) =
      ((d : ℝ) + 1) * C * (1 + ((2 * l : ℕ) : ℝ)) ^ 6 := by
    have hinv : ((d : ℝ)⁻¹) ^ h * (d : ℝ) ^ h = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hd0.ne', one_pow]
    calc _ = ((d : ℝ) + 1) * C * (1 + ((2 * l : ℕ) : ℝ)) ^ 6 * (((d : ℝ)⁻¹) ^ h * (d : ℝ) ^ h) := by
          ring
      _ = _ := by rw [hinv, mul_one]
  have hrhs : ((d : ℝ) + 1)⁻¹ * ((d : ℝ)⁻¹) ^ (2 * l) * (((d : ℝ) + 1) * (d : ℝ) ^ h) =
      (d : ℝ) ^ (h - 2 * l) := by
    have hsplit : (d : ℝ) ^ h = (d : ℝ) ^ (2 * l) * (d : ℝ) ^ (h - 2 * l) := by
      rw [← pow_add, Nat.add_sub_of_le h2lh]
    have hinv1 : ((d : ℝ) + 1)⁻¹ * ((d : ℝ) + 1) = 1 := inv_mul_cancel₀ hdp1.ne'
    have hinv2 : ((d : ℝ)⁻¹) ^ (2 * l) * (d : ℝ) ^ (2 * l) = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hd0.ne', one_pow]
    rw [hsplit]
    calc _ = (((d : ℝ) + 1)⁻¹ * ((d : ℝ) + 1)) * (((d : ℝ)⁻¹) ^ (2 * l) * (d : ℝ) ^ (2 * l)) *
          (d : ℝ) ^ (h - 2 * l) := by ring
      _ = _ := by rw [hinv1, hinv2, one_mul, one_mul]
  rw [hlhs, hrhs]
  exact hmain

/-! ## Lower bounds on `failProb` from a single failing prefix -/

section graph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Any live prefix `p` of length `≤ N` contributes at most `failProb G d N x` (`WalksPaths.lean:201`). -/
private lemma disp_le_failProb {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {x : V}
    {p : List V} (hp : Walks.IsLive G x p) {N : ℕ} (hlen : p.length ≤ N) :
    Walks.disp G d p ≤ Walks.failProb G d N x := by
  rw [← Walks.sum_disp_len]
  exact Finset.single_le_sum
    (fun l hl => Walks.disp_nonneg x hd hdeg (Finset.mem_filter.1 hl).1)
    (Finset.mem_filter.2 ⟨(Walks.mem_liveSet G).2 hp, hlen⟩)

/-- A degree-deficient head gives a missing-slot lower bound on `disp` (`cuts.md:39`). -/
private lemma disp_ge_of_deg_le {d : ℕ} (hd : 1 ≤ d) {x : V} {p : List V}
    (hp : Walks.IsLive G x p) (hdegv : G.degree (p.headD x) ≤ d) :
    ((d : ℝ) + 1)⁻¹ * ((d : ℝ)⁻¹) ^ (p.length - 1) ≤ Walks.disp G d p := by
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hdp1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  match p, hp, hdegv with
  | [], hp, _ => exact absurd hp.1 (by simp)
  | [v], _, hdegv =>
    simp only [List.headD_cons] at hdegv
    have hcard : ((Walks.freshNbrs G [v]).card : ℝ) ≤ d := by
      have h1 : (Walks.freshNbrs G [v]).card ≤ G.degree v := by
        simp only [Walks.freshNbrs]
        exact (Finset.card_filter_le _ _).trans (SimpleGraph.card_neighborFinset_eq_degree G v).le
      exact_mod_cast h1.trans hdegv
    have hdisp : Walks.disp G d [v] =
        1 - ((Walks.freshNbrs G [v]).card : ℝ) * ((d : ℝ) + 1)⁻¹ := by
      unfold Walks.disp
      simp [Walks.liveWt]
    rw [hdisp]
    simp only [List.length_singleton, Nat.sub_self, pow_zero, mul_one]
    have h1 : ((Walks.freshNbrs G [v]).card : ℝ) * ((d : ℝ) + 1)⁻¹ ≤
        (d : ℝ) * ((d : ℝ) + 1)⁻¹ :=
      mul_le_mul_of_nonneg_right hcard (inv_nonneg.2 hdp1.le)
    have h2 : ((d : ℝ) + 1)⁻¹ + (d : ℝ) * ((d : ℝ) + 1)⁻¹ = 1 := by
      field_simp; ring
    linarith
  | v :: w :: rest, hp, hdegv =>
    change G.degree v ≤ d at hdegv
    have hvw : G.Adj v w := (List.isChain_cons_cons.1 hp.2.2).1
    have hcard : ((Walks.freshNbrs G (v :: w :: rest)).card : ℝ) + 1 ≤ d := by
      have hsub : Walks.freshNbrs G (v :: w :: rest) ⊆ (G.neighborFinset v).erase w := by
        intro u hu
        simp only [Walks.freshNbrs, Finset.mem_filter, List.mem_cons, not_or] at hu
        exact Finset.mem_erase.2 ⟨hu.2.2.1, hu.1⟩
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).2 hvw),
        SimpleGraph.card_neighborFinset_eq_degree] at h1
      have hdeg1 : 1 ≤ G.degree v := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.2 ⟨w, (SimpleGraph.mem_neighborFinset _ _ _).2 hvw⟩
      exact_mod_cast (by omega : (Walks.freshNbrs G (v :: w :: rest)).card + 1 ≤ d)
    have hdisp : Walks.disp G d (v :: w :: rest) =
        Walks.liveWt d (v :: w :: rest) -
          ((Walks.freshNbrs G (v :: w :: rest)).card : ℝ) *
            (Walks.liveWt d (v :: w :: rest) / d) := by
      unfold Walks.disp
      have hw : ∀ u, Walks.liveWt d (u :: v :: w :: rest) =
          Walks.liveWt d (v :: w :: rest) / d :=
        fun u => Walks.liveWt_cons_cons_cons d u v w rest
      simp only [hw, Finset.sum_const, nsmul_eq_mul]
    have hlw_pos : 0 ≤ Walks.liveWt d (v :: w :: rest) := Walks.liveWt_nonneg d _
    have hge : Walks.liveWt d (v :: w :: rest) / d ≤ Walks.disp G d (v :: w :: rest) := by
      rw [hdisp, div_le_iff₀ hd0]
      have hmul : Walks.liveWt d (v :: w :: rest) *
          (((Walks.freshNbrs G (v :: w :: rest)).card : ℝ) + 1) ≤
          Walks.liveWt d (v :: w :: rest) * d :=
        mul_le_mul_of_nonneg_left hcard hlw_pos
      have heq : (Walks.liveWt d (v :: w :: rest) -
          ((Walks.freshNbrs G (v :: w :: rest)).card : ℝ) *
            (Walks.liveWt d (v :: w :: rest) / d)) * d =
          Walks.liveWt d (v :: w :: rest) * d -
            ((Walks.freshNbrs G (v :: w :: rest)).card : ℝ) * Walks.liveWt d (v :: w :: rest) := by
        field_simp
      rw [heq]; linarith
    refine le_trans (le_of_eq ?_) hge
    simp only [Walks.liveWt, List.length_cons]
    rw [if_neg (by omega), div_eq_mul_inv, mul_assoc,
      show rest.length + 1 + 1 - 2 = rest.length by omega,
      show rest.length + 1 + 1 - 1 = rest.length + 1 by omega, pow_succ]

/-! ## List decomposition for two distinct paths with the same endpoint -/

/-- Split a list at its first element satisfying `P`. -/
private lemma exists_first_mem {α : Type*} (P : α → Prop) [DecidablePred P] :
    ∀ L : List α, (∃ a ∈ L, P a) →
      ∃ L₁ z L₂, L = L₁ ++ z :: L₂ ∧ P z ∧ ∀ a ∈ L₁, ¬ P a
  | [], ⟨_, ha, _⟩ => by simp at ha
  | a :: t, h => by
    by_cases ha : P a
    · exact ⟨[], a, t, rfl, ha, by simp⟩
    · have ht : ∃ b ∈ t, P b := by
        obtain ⟨b, hb, hPb⟩ := h
        rcases List.mem_cons.1 hb with rfl | hb'
        · exact absurd hPb ha
        · exact ⟨b, hb', hPb⟩
      obtain ⟨L₁, z, L₂, rfl, hPz, hnone⟩ := exists_first_mem P t ht
      refine ⟨a :: L₁, z, L₂, rfl, hPz, fun b hb => ?_⟩
      rcases List.mem_cons.1 hb with rfl | hb'
      · exact ha
      · exact hnone b hb'

/-- Two incomparable lists share a longest common prefix followed by distinct elements. -/
private lemma exists_diverge {α : Type*} [DecidableEq α] :
    ∀ (γ γ' : List α), ¬ (γ <+: γ') → ¬ (γ' <+: γ) →
      ∃ u v w α₁ β₁, v ≠ w ∧ γ = u ++ v :: α₁ ∧ γ' = u ++ w :: β₁
  | [], γ', h1, _ => absurd (List.nil_prefix) h1
  | _ :: _, [], _, h2 => absurd (List.nil_prefix) h2
  | a :: t, b :: s, h1, h2 => by
    by_cases hab : a = b
    · subst hab
      have h1' : ¬ (t <+: s) := fun h => h1 (List.cons_prefix_cons.2 ⟨rfl, h⟩)
      have h2' : ¬ (s <+: t) := fun h => h2 (List.cons_prefix_cons.2 ⟨rfl, h⟩)
      obtain ⟨u, v, w, α₁, β₁, hvw, rfl, rfl⟩ := exists_diverge t s h1' h2'
      exact ⟨a :: u, v, w, α₁, β₁, hvw, rfl, rfl⟩
    · exact ⟨[], a, b, t, s, hab, rfl, rfl⟩

/-- Two distinct simple paths with the same endpoint are prefix-incomparable. -/
private lemma not_prefix_of_pfrom_eq_last {x : V} {γ γ' : List V}
    (hγ : γ ∈ Walks.pfrom G x) (hγ' : γ' ∈ Walks.pfrom G x)
    (hlast : γ.getLastD x = γ'.getLastD x) (hne : γ ≠ γ') : ¬ (γ <+: γ') := by
  rintro ⟨t, rfl⟩
  obtain ⟨hγ1, -, -⟩ := Walks.mem_pfrom.1 hγ
  obtain ⟨-, hγ'nd, -⟩ := Walks.mem_pfrom.1 hγ'
  have hγne : γ ≠ [] := Walks.ne_nil_of_head hγ1
  have htne : t ≠ [] := by intro ht; subst ht; simp at hne
  have hy1 : γ.getLastD x ∈ γ :=
    List.mem_of_getLast? ((Walks.getLastD_eq_iff hγne).1 rfl)
  have hylast : (γ ++ t).getLast? = some (γ.getLastD x) :=
    (Walks.getLastD_eq_iff (by simp [hγne])).1 hlast.symm
  rw [List.getLast?_append_of_ne_nil _ htne] at hylast
  have hy2 : γ.getLastD x ∈ t := List.mem_of_getLast? hylast
  exact (List.nodup_append.1 hγ'nd).2.2 _ hy1 _ hy2 rfl

/-- Two distinct simple paths from `x` of length `≤ l + 1` with the same endpoint yield a live
prefix of length `∈ [3, 2l]` with a nonempty `backs` set (`cuts.md:39`). -/
private lemma exists_live_with_back {x : V} {l : ℕ} {γ γ' : List V}
    (hγ : γ ∈ Walks.pfrom G x) (hγ' : γ' ∈ Walks.pfrom G x)
    (hγl : γ.length ≤ l + 1) (hγ'l : γ'.length ≤ l + 1)
    (hlast : γ.getLastD x = γ'.getLastD x) (hne : γ ≠ γ') :
    ∃ p : List V, Walks.IsLive G x p ∧ 3 ≤ p.length ∧ p.length ≤ 2 * l ∧
      (Walks.backs G p).Nonempty := by
  obtain ⟨hγ1, hγnd, hγch⟩ := Walks.mem_pfrom.1 hγ
  obtain ⟨hγ'1, hγ'nd, hγ'ch⟩ := Walks.mem_pfrom.1 hγ'
  have hnp1 := not_prefix_of_pfrom_eq_last hγ hγ' hlast hne
  have hnp2 := not_prefix_of_pfrom_eq_last hγ' hγ hlast.symm hne.symm
  obtain ⟨u, v, w, α, β, hvw, rfl, rfl⟩ := exists_diverge γ γ' hnp1 hnp2
  have hune : u ≠ [] := by
    rintro rfl
    simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hγ1 hγ'1
    exact hvw (hγ1.trans hγ'1.symm)
  have huhead : u.head? = some x := by
    have h := hγ1
    rw [List.head?_append_of_ne_nil _ hune] at h
    exact h
  -- the common endpoint lies in both `v :: α` and `w :: β`
  have hmeet : ∃ a ∈ w :: β, a ∈ v :: α := by
    set y := (u ++ v :: α).getLastD x with hy_def
    have hy1 : (u ++ v :: α).getLast? = some y :=
      (Walks.getLastD_eq_iff (by simp)).1 hy_def.symm
    rw [List.getLast?_append_of_ne_nil _ (by simp)] at hy1
    have hy2 : (u ++ w :: β).getLast? = some y :=
      (Walks.getLastD_eq_iff (by simp)).1 (hy_def.trans hlast).symm
    rw [List.getLast?_append_of_ne_nil _ (by simp)] at hy2
    exact ⟨y, List.mem_of_getLast? hy2, List.mem_of_getLast? hy1⟩
  obtain ⟨β₁, z, β₂, hβ, hz_mem, hβ₁_disj⟩ := exists_first_mem (· ∈ v :: α) (w :: β) hmeet
  obtain ⟨α₁, α₂, hα⟩ := List.append_of_mem hz_mem
  -- build the failing live prefix `p = β₁ ++ z :: (α₁.reverse ++ u.reverse)`
  let p : List V := β₁ ++ z :: (α₁.reverse ++ u.reverse)
  have hγ_split : u ++ v :: α = (u ++ α₁ ++ [z]) ++ α₂ := by rw [hα]; simp [List.append_assoc]
  have hγ'_split : u ++ w :: β = u ++ β₁ ++ z :: β₂ := by rw [hβ]; simp [List.append_assoc]
  have hp_rev : z :: (α₁.reverse ++ u.reverse) = (u ++ α₁ ++ [z]).reverse := by simp
  -- `p` is live from `x`
  have hp_last : p.getLast? = some x := by
    have heq : p = (β₁ ++ z :: α₁.reverse) ++ u.reverse := by simp [p, List.append_assoc]
    rw [heq, List.getLast?_append_of_ne_nil _ (by simpa), List.getLast?_reverse]
    exact huhead
  have hp_nd : p.Nodup := by
    have hpref_nd : (u ++ α₁ ++ [z]).Nodup := by
      rw [hγ_split] at hγnd; exact (List.nodup_append.1 hγnd).1
    have htail_nd : (z :: (α₁.reverse ++ u.reverse)).Nodup := by
      rw [hp_rev]; exact List.nodup_reverse.2 hpref_nd
    have hγ'_nd' : (u ++ (β₁ ++ z :: β₂)).Nodup := by simpa [hβ] using hγ'nd
    have hβ₁_nd : β₁.Nodup := (List.nodup_append.1 (List.nodup_append.1 hγ'_nd').2.1).1
    refine List.nodup_append.2 ⟨hβ₁_nd, htail_nd, fun a ha b hb => ?_⟩
    intro hab; subst hab
    simp only [List.mem_cons, List.mem_append, List.mem_reverse] at hb
    rcases hb with rfl | ha1 | hau
    · exact hβ₁_disj a ha hz_mem
    · exact hβ₁_disj a ha (by rw [hα]; exact List.mem_append_left _ ha1)
    · exact (List.nodup_append.1 hγ'_nd').2.2 a hau a (List.mem_append_left _ ha) rfl
  have hp_ch : p.IsChain G.Adj := by
    have hpref_ch : (u ++ α₁ ++ [z]).IsChain G.Adj := by
      rw [hγ_split] at hγch; exact (List.isChain_append.1 hγch).1
    have htail_ch : (z :: (α₁.reverse ++ u.reverse)).IsChain G.Adj := by
      rw [hp_rev]; exact List.isChain_reverse.2 (hpref_ch.imp fun _ _ h => h.symm)
    have hβz_ch : (β₁ ++ [z]).IsChain G.Adj := by
      have h1 : (u ++ (β₁ ++ [z]) ++ β₂).IsChain G.Adj := by
        have : u ++ w :: β = u ++ (β₁ ++ [z]) ++ β₂ := by rw [hβ]; simp [List.append_assoc]
        rwa [← this]
      exact (List.isChain_append.1 (List.isChain_append.1 h1).1).2.1
    cases hβ₁ : β₁ with
    | nil => simpa [p, hβ₁] using htail_ch
    | cons b bs =>
      rw [hβ₁] at hβz_ch
      have hβ_split := List.isChain_append.1 hβz_ch
      dsimp only [p]
      rw [hβ₁]
      refine List.isChain_append.2 ⟨hβ_split.1, htail_ch, fun a ha b' hb' => ?_⟩
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb'
      subst hb'
      exact hβ_split.2.2 a ha z (by simp)
  -- `c = u.getLast` is adjacent to `w` and lies in `backs G p`
  set c := u.getLast hune with hc_def
  have hcw : G.Adj c w := by
    have h1 := (List.isChain_append.1 hγ'ch).2.2
    exact h1 c (by rw [List.getLast?_eq_some_getLast hune]; rfl) w (by simp)
  have hc_mem_u : c ∈ u.reverse := List.mem_reverse.2 (List.getLast_mem hune)
  have hulen : 1 ≤ u.length := List.length_pos_iff.2 hune
  have hbacks_and_len : 3 ≤ p.length ∧ (Walks.backs G p).Nonempty := by
    match hβ₁ : β₁ with
    | [] =>
      simp only [List.nil_append, List.cons.injEq] at hβ
      obtain ⟨rfl, -⟩ := hβ
      have hα₁ne : α₁ ≠ [] := by
        intro h; subst h; simp only [List.nil_append, List.cons.injEq] at hα
        exact hvw hα.1
      obtain ⟨b₂, rest₁, hrev⟩ := List.exists_cons_of_ne_nil (show α₁.reverse ≠ [] by simpa)
      have hp_eq : p = w :: b₂ :: (rest₁ ++ u.reverse) := by
        simp [p, hβ₁, hrev]
      rw [hp_eq]
      refine ⟨by simp; omega, ⟨c, ?_⟩⟩
      simp only [Walks.backs, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
      exact ⟨hcw.symm, List.mem_append_right _ hc_mem_u⟩
    | [b] =>
      simp only [List.singleton_append, List.cons.injEq] at hβ
      obtain ⟨rfl, -⟩ := hβ
      have hp_eq : p = w :: z :: (α₁.reverse ++ u.reverse) := by simp [p, hβ₁]
      rw [hp_eq]
      refine ⟨by simp; omega, ⟨c, ?_⟩⟩
      simp only [Walks.backs, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
      exact ⟨hcw.symm, List.mem_append_right _ hc_mem_u⟩
    | b :: b₂ :: bs =>
      simp only [List.cons_append, List.cons.injEq] at hβ
      obtain ⟨rfl, -⟩ := hβ
      have hp_eq : p = w :: b₂ :: (bs ++ z :: (α₁.reverse ++ u.reverse)) := by simp [p, hβ₁]
      rw [hp_eq]
      refine ⟨by simp; omega, ⟨c, ?_⟩⟩
      simp only [Walks.backs, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
      exact ⟨hcw.symm, List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ hc_mem_u))⟩
  -- length bound `p.length ≤ 2 * l`
  have hp_len : p.length ≤ 2 * l := by
    have h1 : u.length + α₁.length + 1 ≤ l + 1 := by
      have h := hγl; rw [hγ_split] at h
      simp only [List.length_append, List.length_singleton] at h; omega
    have h2 : u.length + β₁.length + 1 ≤ l + 1 := by
      have h := hγ'l; rw [hγ'_split] at h
      simp only [List.length_append, List.length_cons] at h; omega
    have h3 : p.length = β₁.length + 1 + α₁.length + u.length := by
      simp only [p, List.length_append, List.length_cons, List.length_reverse]
      omega
    omega
  exact ⟨p, ⟨hp_last, hp_nd, hp_ch⟩, hbacks_and_len.1, hp_len, hbacks_and_len.2⟩

end graph

end p4_ball_aux

/-- **[P4-BALL]** (`cuts.md:39`, `SCCutsPreNodes.lean:117`). -/
theorem p4_ball_proof {d : ℕ} (hd : 2 ≤ d) : P4BallStmt d := by
  intro C hC
  obtain ⟨h₀, hh₀⟩ := p4_ball_aux.exists_h0_bound hd hC
  refine ⟨h₀, fun V _ _ G _ hdeg x h hh hfail => ?_⟩
  set l := h / 5 with hl_def
  have hd1 : 1 ≤ d := by omega
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hdi0 : (0 : ℝ) ≤ (d : ℝ)⁻¹ := inv_nonneg.2 hd0.le
  have hdi1 : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hd1)
  have hdp1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hlt : Walks.failProb G d (2 * l) x < ((d : ℝ) + 1)⁻¹ * ((d : ℝ)⁻¹) ^ (2 * l) :=
    (hfail (2 * l)).trans_lt (hh₀ h hh)
  refine ⟨fun γ hγ hlen => ?_, fun γ hγ γ' hγ' hlen hlen' hlast => ?_⟩
  · -- Part 1: every vertex at depth `< l` has full degree `d + 1`
    by_contra hne
    have hdegv : G.degree (γ.getLastD x) ≤ d := by
      have := hdeg (γ.getLastD x); omega
    obtain ⟨h1, h2, h3⟩ := Walks.mem_pfrom.1 hγ
    have hγne : γ ≠ [] := Walks.ne_nil_of_head h1
    let p := γ.reverse
    have hp : Walks.IsLive G x p :=
      ⟨by rw [List.getLast?_reverse]; exact h1, List.nodup_reverse.2 h2,
        List.isChain_reverse.2 (h3.imp fun _ _ h => h.symm)⟩
    have hhead : p.headD x = γ.getLastD x :=
      (Walks.headD_eq_iff (by simpa [p])).2
        (by rw [List.head?_reverse]; exact (Walks.getLastD_eq_iff hγne).1 rfl)
    have hplen : p.length ≤ 2 * l := by simp [p]; omega
    have hpow : ((d : ℝ)⁻¹) ^ (2 * l) ≤ ((d : ℝ)⁻¹) ^ (p.length - 1) :=
      pow_le_pow_of_le_one hdi0 hdi1 (by omega)
    have hlow : ((d : ℝ) + 1)⁻¹ * ((d : ℝ)⁻¹) ^ (2 * l) ≤ Walks.failProb G d (2 * l) x :=
      calc ((d : ℝ) + 1)⁻¹ * ((d : ℝ)⁻¹) ^ (2 * l)
          ≤ ((d : ℝ) + 1)⁻¹ * ((d : ℝ)⁻¹) ^ (p.length - 1) :=
            mul_le_mul_of_nonneg_left hpow (inv_nonneg.2 hdp1.le)
        _ ≤ Walks.disp G d p := p4_ball_aux.disp_ge_of_deg_le hd1 hp (hhead ▸ hdegv)
        _ ≤ Walks.failProb G d (2 * l) x := p4_ball_aux.disp_le_failProb hd1 hdeg hp hplen
    linarith
  · -- Part 2: simple paths of length `≤ l + 1` are determined by their endpoints
    by_contra hne
    obtain ⟨p, hp, hp3, hplen, hb⟩ :=
      p4_ball_aux.exists_live_with_back hγ hγ' hlen hlen' hlast hne
    have hcard : (1 : ℝ) ≤ ((Walks.backs G p).card : ℝ) := by
      exact_mod_cast Finset.one_le_card.2 hb
    have hdisp1 : Walks.liveWt d p / d ≤ Walks.disp G d p := by
      have h1 := Walks.disp_ge_backs hd1 hdeg hp
      have h2 : Walks.liveWt d p / d ≤ Walks.liveWt d p * ((Walks.backs G p).card : ℝ) / d := by
        refine div_le_div_of_nonneg_right ?_ hd0.le
        simpa using mul_le_mul_of_nonneg_left hcard (Walks.liveWt_nonneg d p)
      exact h2.trans h1
    have hlw : Walks.liveWt d p / d = ((d : ℝ) + 1)⁻¹ * ((d : ℝ)⁻¹) ^ (p.length - 1) := by
      unfold Walks.liveWt
      rw [if_neg (by omega), div_eq_mul_inv, mul_assoc,
        show p.length - 1 = (p.length - 2) + 1 by omega, pow_succ]
    have hpow : ((d : ℝ)⁻¹) ^ (2 * l) ≤ ((d : ℝ)⁻¹) ^ (p.length - 1) :=
      pow_le_pow_of_le_one hdi0 hdi1 (by omega)
    have hlow : ((d : ℝ) + 1)⁻¹ * ((d : ℝ)⁻¹) ^ (2 * l) ≤ Walks.failProb G d (2 * l) x :=
      calc ((d : ℝ) + 1)⁻¹ * ((d : ℝ)⁻¹) ^ (2 * l)
          ≤ ((d : ℝ) + 1)⁻¹ * ((d : ℝ)⁻¹) ^ (p.length - 1) :=
            mul_le_mul_of_nonneg_left hpow (inv_nonneg.2 hdp1.le)
        _ = Walks.liveWt d p / d := hlw.symm
        _ ≤ Walks.disp G d p := hdisp1
        _ ≤ Walks.failProb G d (2 * l) x := p4_ball_aux.disp_le_failProb hd1 hdeg hp hplen
    linarith

end CritFPTAS.SCCutsPre.N

#print axioms CritFPTAS.SCCutsPre.N.p4_ball_proof
