import CritFPTAS.SCClkSibMajDefs
import CritFPTAS.scclkrowsN_intW_sq_le

/-!
# SIB-MAJ node [ARM-CLOSED] `arm_closed`: proof of `ArmClosedStmt d`

Source: `paper/parts/pathpairs.tex:143-167` (§`armcancel`, cuts, replacement, closed portions);
`proof/clocks.md:382-405` ((C29)). Frozen statement: `SCClkSibMajNodes.lean:71`
(`SCClkSibMajDefs.lean:1886`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace CritFPTAS
namespace SCClkSib
namespace SM
namespace N

open Finset SimpleGraph SCClkRows SCClkRows.NP

/-! ## §1. Exponential-decay row sum and `SCGen.opaths` splitting -/

section opaths_split

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Fixed-length row sum with exponential decay, from `intW_sq_le` and `rdn_term_rowsum_greenLen`. -/
private lemma arm_closed_rowsum_exp {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {cI CI : ℝ} (hcI : 0 < cI) (hCI : 0 ≤ CI)
    (hI : ∀ (κ : DescCfg V) (x : V), κ.Valid G d x → ∀ (l : ℕ) (f : V → ℝ),
      (∑ z, intRow G d κ x l z * f z) ^ 2 ≤
        CI * Real.exp (-(cI * min κ.τ 1 * l)) * ∑ z, Walks.greenLen G d l x z * f z ^ 2)
    {κ : DescCfg V} {x : V} (hκ : κ.Valid G d x) (l : ℕ) :
    ∑ z, intRow G d κ x l z ≤
      Real.sqrt (2 * CI) * Real.exp (-(cI / 2 * min κ.τ 1 * l)) := by
  have h0 : 0 ≤ ∑ z, intRow G d κ x l z :=
    sum_nonneg fun z _ => rd_intRow_nonneg (fun v => (hκ.2.1 v).1) κ rfl x l z
  have h1 := hI κ x hκ l (fun _ => 1)
  simp only [mul_one, one_pow] at h1
  have hg := rdn_term_rowsum_greenLen G d (by omega) hdeg l x
  have hsq : (∑ z, intRow G d κ x l z) ^ 2 ≤
      (Real.sqrt (2 * CI) * Real.exp (-(cI / 2 * min κ.τ 1 * l))) ^ 2 := by
    have hexp : Real.exp (-(cI * min κ.τ 1 * l)) =
        Real.exp (-(cI / 2 * min κ.τ 1 * l)) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hrhs : (Real.sqrt (2 * CI) * Real.exp (-(cI / 2 * min κ.τ 1 * l))) ^ 2 =
        CI * Real.exp (-(cI * min κ.τ 1 * l)) * 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), ← hexp]; ring
    rw [hrhs]
    calc (∑ z, intRow G d κ x l z) ^ 2
        ≤ CI * Real.exp (-(cI * min κ.τ 1 * l)) * ∑ z, Walks.greenLen G d l x z := h1
      _ ≤ CI * Real.exp (-(cI * min κ.τ 1 * l)) * 2 :=
          mul_le_mul_of_nonneg_left hg (by positivity)
  calc ∑ z, intRow G d κ x l z = Real.sqrt ((∑ z, intRow G d κ x l z) ^ 2) := (Real.sqrt_sq h0).symm
    _ ≤ Real.sqrt ((Real.sqrt (2 * CI) * Real.exp (-(cI / 2 * min κ.τ 1 * l))) ^ 2) :=
        Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (2 * CI) * Real.exp (-(cI / 2 * min κ.τ 1 * l)) :=
        Real.sqrt_sq (by positivity)

/-- Every path in `SCGen.opathsN ord n R u w` has length `< n`. -/
private lemma opathsN_length_lt_fuel {ord : Finset V → V → List V} :
    ∀ (n : ℕ) (R : Finset V) (u w : V) (Γ : List (Finset V × V)),
      Γ ∈ SCGen.opathsN ord n R u w → Γ.length < n
  | 0, _, _, _, _, h => by simp [SCGen.opathsN] at h
  | n + 1, R, u, w, Γ, h => by
    rw [intW_sq_le_opathsN_succ] at h
    by_cases huw : u = w
    · rw [if_pos huw, List.mem_singleton] at h; subst h; simp
    · rw [if_neg huw, List.mem_flatMap] at h
      obtain ⟨q, -, hq⟩ := h
      rw [List.mem_map] at hq
      obtain ⟨γ, hγ, rfl⟩ := hq
      have := opathsN_length_lt_fuel n q.1 q.2 w γ hγ
      simp; omega

/-- `SCGen.opathsN` membership depends only on the fuel exceeding the path length. -/
private lemma opathsN_fuel {ord : Finset V → V → List V} :
    ∀ (Γ : List (Finset V × V)) (n₁ n₂ : ℕ) (R : Finset V) (u w : V),
      Γ.length < n₁ → Γ.length < n₂ →
      (Γ ∈ SCGen.opathsN ord n₁ R u w ↔ Γ ∈ SCGen.opathsN ord n₂ R u w)
  | [], n₁, n₂, R, u, w, h₁, h₂ => by
    obtain ⟨m₁, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n₁ ≠ 0)
    obtain ⟨m₂, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n₂ ≠ 0)
    simp only [intW_sq_le_opathsN_succ]
    by_cases huw : u = w <;> simp [huw]
  | p :: γ, n₁, n₂, R, u, w, h₁, h₂ => by
    obtain ⟨m₁, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n₁ ≠ 0)
    obtain ⟨m₂, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n₂ ≠ 0)
    simp only [intW_sq_le_opathsN_succ]
    by_cases huw : u = w
    · simp [huw]
    · simp only [if_neg huw, List.mem_flatMap, List.mem_map]
      constructor
      · rintro ⟨q, hq, γ', hγ', hcons⟩
        rcases List.cons.inj hcons with ⟨rfl, rfl⟩
        exact ⟨q, hq, γ', (opathsN_fuel γ' m₁ m₂ q.1 q.2 w (by simpa using h₁) (by simpa using h₂)).1 hγ', rfl⟩
      · rintro ⟨q, hq, γ', hγ', hcons⟩
        rcases List.cons.inj hcons with ⟨rfl, rfl⟩
        exact ⟨q, hq, γ', (opathsN_fuel γ' m₁ m₂ q.1 q.2 w (by simpa using h₁) (by simpa using h₂)).2 hγ', rfl⟩

/-- A descent path from `u ∈ R` has length `< R.card`. -/
private lemma opathsN_length_lt_card {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder G ord)
    {n : ℕ} {R : Finset V} {u w : V} (hu : u ∈ R) {Γ : List (Finset V × V)}
    (hΓ : Γ ∈ SCGen.opathsN ord n R u w) : Γ.length < R.card := by
  obtain ⟨hmem, hnd, -, -⟩ := intW_sq_le_path_props (G := G) hord w n R u Γ hΓ
  have hsub : (u :: Γ.map Prod.snd).toFinset ⊆ R := by
    intro v hv
    rw [List.mem_toFinset, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact hu
    · exact (hmem v hv).1
  have hcard : (u :: Γ.map Prod.snd).length ≤ R.card := by
    rw [← List.toFinset_card_of_nodup hnd]
    exact Finset.card_le_card hsub
  simpa using hcard

/-- The end vertex of a descent path in `SCGen.opathsN` is its target. -/
private lemma pieceEnd_of_opathsN {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder G ord)
    {n : ℕ} {R : Finset V} {u w : V} {Γ : List (Finset V × V)}
    (hΓ : Γ ∈ SCGen.opathsN ord n R u w) : pieceEnd u Γ = w := by
  obtain ⟨-, -, -, hlast⟩ := intW_sq_le_path_props (G := G) hord w n R u Γ hΓ
  unfold pieceEnd
  cases h : Γ.map Prod.snd with
  | nil =>
    rw [h] at hlast
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    simpa using hlast
  | cons a t =>
    rw [h] at hlast
    rw [List.getLast?_cons_cons] at hlast
    rw [List.getLastD_eq_getLast?, hlast]
    rfl

private lemma getLast_cons_take_map {α β : Type*} (y : β) (f : α → β) :
    ∀ (k : ℕ) (L : List α) (hk : k ≤ L.length),
      (y :: (L.take k).map f).getLast (by simp) = (y :: L.map f)[k]'(by simp; omega)
  | 0, _, _ => by simp
  | k + 1, [], hk => by simp at hk
  | k + 1, a :: L, hk => by
    have hne : f a :: (L.take k).map f ≠ [] := List.cons_ne_nil _ _
    simp only [List.take_succ_cons, List.map_cons, List.getLast_cons hne]
    exact getLast_cons_take_map (f a) f k L (by simpa using hk)

/-- State `(R', u')` reached after following `Γ` from `(R, u)`. -/
private def endState (R : Finset V) (u : V) (Γ : List (Finset V × V)) : Finset V × V :=
  Γ.getLastD (R, u)

private lemma endState_nil (R : Finset V) (u : V) : endState R u [] = (R, u) := rfl

private lemma endState_cons (R : Finset V) (u : V) (p : Finset V × V) (γ : List (Finset V × V)) :
    endState R u (p :: γ) = endState p.1 p.2 γ := by
  cases γ with
  | nil => rfl
  | cons a t =>
    unfold endState
    rw [List.getLastD_eq_getLast?, List.getLastD_eq_getLast?, List.getLast?_cons_cons,
      List.getLast?_eq_some_getLast (List.cons_ne_nil a t)]
    rfl

private lemma endState_snd (R : Finset V) (u : V) (Γ : List (Finset V × V)) :
    (endState R u Γ).2 = (u :: Γ.map Prod.snd).getLast (by simp) := by
  induction Γ generalizing R u with
  | nil => rfl
  | cons p γ ih =>
    rw [endState_cons, ih p.1 p.2]
    simp

/-- Splitting a descent path `Γ₁ ++ Γ₂` at an intermediate node. -/
private lemma opaths_split {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder G ord) :
    ∀ (Γ₁ Γ₂ : List (Finset V × V)) (n : ℕ) (R : Finset V) (u w : V),
      u ∈ R → Γ₁ ++ Γ₂ ∈ SCGen.opathsN ord n R u w →
      (endState R u Γ₁).2 ∈ (endState R u Γ₁).1 ∧
      (endState R u Γ₁).1 ⊆ R ∧
      Γ₁ ∈ SCGen.opaths ord R u (endState R u Γ₁).2 ∧
      Γ₂ ∈ SCGen.opaths ord (endState R u Γ₁).1 (endState R u Γ₁).2 w
  | [], Γ₂, n, R, u, w, hu, h => by
    simp only [List.nil_append, endState_nil] at h ⊢
    have hlt := opathsN_length_lt_card (G := G) hord hu h
    have hltf := opathsN_length_lt_fuel n R u w Γ₂ h
    refine ⟨hu, Subset.rfl, ?_, ?_⟩
    · unfold SCGen.opaths
      rw [opathsN_fuel (ord := ord) [] (R.card + 1) 1 R u u (by simp) (by simp)]
      simp [SCGen.opathsN]
    · unfold SCGen.opaths
      exact (opathsN_fuel (ord := ord) Γ₂ n (R.card + 1) R u w hltf (by omega)).1 h
  | p :: γ₁, Γ₂, n, R, u, w, hu, h => by
    cases n with
    | zero => simp [SCGen.opathsN] at h
    | succ n' =>
      simp only [List.cons_append, intW_sq_le_opathsN_succ] at h
      by_cases huw : u = w
      · simp [huw] at h
      · rw [if_neg huw, List.mem_flatMap] at h
        obtain ⟨q, hq, hmem⟩ := h
        rw [List.mem_map] at hmem
        obtain ⟨γ', hγ', hcons⟩ := hmem
        rcases List.cons.inj hcons with ⟨rfl, rfl⟩
        have hpk := SCGen.mem_kids hq
        have hpR : q.1 ⊆ R.erase u := hpk.1
        have hp_mem : q.2 ∈ q.1 := SCGen.kids_root_mem
          (fun y hy => by
            have := ((hord R u).2 y).1 hy
            exact mem_erase.2 ⟨this.2.1, this.1⟩) (hord R u).1 hq
        obtain ⟨h1, h2, h3, h4⟩ := opaths_split hord γ₁ Γ₂ n' q.1 q.2 w hp_mem hγ'
        rw [endState_cons]
        refine ⟨h1, h2.trans (hpR.trans (erase_subset u R)), ?_, h4⟩
        set u' := (endState q.1 q.2 γ₁).2
        have hu_ne : u ≠ u' := by
          intro e; subst e
          exact (mem_erase.1 (hpR (h2 h1))).1 rfl
        have hlen1 : γ₁.length < q.1.card := opathsN_length_lt_card (G := G) hord hp_mem h3
        have hlen2 : (q :: γ₁).length < R.card + 1 := by
          have hcard : q.1.card < R.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
            ⟨hpR.trans (erase_subset u R), fun e => by
              have : u ∈ q.1 := e ▸ hu
              exact (mem_erase.1 (hpR this)).1 rfl⟩)
          simp; omega
        unfold SCGen.opaths at h3 ⊢
        rw [opathsN_fuel (ord := ord) (q :: γ₁) (R.card + 1) ((q :: γ₁).length + 1) R u u'
          hlen2 (by simp)]
        rw [intW_sq_le_opathsN_succ, if_neg hu_ne, List.mem_flatMap]
        refine ⟨q, hq, List.mem_map.2 ⟨γ₁, ?_, rfl⟩⟩
        exact (opathsN_fuel (ord := ord) γ₁ (q.1.card + 1) (γ₁.length + 1) q.1 q.2 u'
          (by omega) (by simp)).1 h3

/-- Deterministically follow a specified vertex sequence `M` through the slot order from `(R, u)`. -/
private def followPath (ord : Finset V → V → List V) :
    Finset V → V → List V → Option (List (Finset V × V) × Finset V × V)
  | R, u, [] => some ([], R, u)
  | R, u, v :: vs =>
    match (SCGen.kids (R.erase u) (ord R u)).find? (fun p => decide (p.2 = v)) with
    | none => none
    | some p =>
      match followPath ord p.1 p.2 vs with
      | none => none
      | some (Γ, R', u') => some (p :: Γ, R', u')

private lemma list_find?_snd_eq_of_nodup {α β : Type*} [DecidableEq β] :
    ∀ (L : List (α × β)) (p : α × β), (L.map Prod.snd).Nodup → p ∈ L →
      L.find? (fun q => decide (q.2 = p.2)) = some p
  | [], _, _, h => by simp at h
  | q :: L, p, hnd, hp => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.1 hp with rfl | hp'
    · simp [List.find?]
    · have hne : q.2 ≠ p.2 := fun e => hnd.1 (e ▸ List.mem_map_of_mem hp')
      simp [List.find?, hne, list_find?_snd_eq_of_nodup L p hnd.2 hp']

/-- Any prefix `Γ₂` of a descent path is uniquely reconstructed by `followPath` from its vertices. -/
private lemma followPath_of_opaths {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder G ord) :
    ∀ (Γ₂ Γ₃ : List (Finset V × V)) (R : Finset V) (u w : V),
      u ∈ R → Γ₂ ++ Γ₃ ∈ SCGen.opaths ord R u w →
      followPath ord R u (Γ₂.map Prod.snd) = some (Γ₂, (endState R u Γ₂).1, (endState R u Γ₂).2)
  | [], _, R, u, _, _, _ => rfl
  | p :: γ₂, Γ₃, R, u, w, hu, h => by
    unfold SCGen.opaths at h
    simp only [List.cons_append, intW_sq_le_opathsN_succ] at h
    by_cases huw : u = w
    · simp [huw] at h
    · rw [if_neg huw, List.mem_flatMap] at h
      obtain ⟨q, hq, hmem⟩ := h
      rw [List.mem_map] at hmem
      obtain ⟨γ', hγ', hcons⟩ := hmem
      rcases List.cons.inj hcons with ⟨rfl, rfl⟩
      have hnd : ((SCGen.kids (R.erase u) (ord R u)).map Prod.snd).Nodup := by
        rw [intW_sq_le_kids_snd]; exact (hord R u).1
      have hfind := list_find?_snd_eq_of_nodup (SCGen.kids (R.erase u) (ord R u)) q hnd hq
      have hq_mem : q.2 ∈ q.1 := SCGen.kids_root_mem
        (fun y hy => by
          have := ((hord R u).2 y).1 hy
          exact mem_erase.2 ⟨this.2.1, this.1⟩) (hord R u).1 hq
      have hsub : γ₂ ++ Γ₃ ∈ SCGen.opaths ord q.1 q.2 w := by
        have hlt := opathsN_length_lt_card (G := G) hord hq_mem hγ'
        have hlt2 := opathsN_length_lt_fuel R.card q.1 q.2 w (γ₂ ++ Γ₃) hγ'
        exact (opathsN_fuel (ord := ord) (γ₂ ++ Γ₃) R.card (q.1.card + 1) q.1 q.2 w hlt2
          (by omega)).1 hγ'
      have ih := followPath_of_opaths hord γ₂ Γ₃ q.1 q.2 w hq_mem hsub
      simp only [List.map_cons, followPath, hfind, ih, endState_cons]

/-- `followPath` preserves validity (`v₂ ∈ R₂ ⊆ R`). -/
private lemma followPath_valid {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder G ord) :
    ∀ (M : List V) (R : Finset V) (u : V) (Γ₂ : List (Finset V × V)) (R₂ : Finset V) (v₂ : V),
      u ∈ R → followPath ord R u M = some (Γ₂, R₂, v₂) → v₂ ∈ R₂ ∧ R₂ ⊆ R
  | [], R, u, Γ₂, R₂, v₂, hu, h => by
    simp only [followPath, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨-, rfl, rfl⟩
    exact ⟨hu, Subset.rfl⟩
  | v :: vs, R, u, Γ₂, R₂, v₂, hu, h => by
    simp only [followPath] at h
    cases hf : (SCGen.kids (R.erase u) (ord R u)).find? (fun p => decide (p.2 = v)) with
    | none => simp [hf] at h
    | some p =>
      simp only [hf] at h
      cases hfp : followPath ord p.1 p.2 vs with
      | none => simp [hfp] at h
      | some res =>
        obtain ⟨γ', R', v'⟩ := res
        simp only [hfp, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨-, rfl, rfl⟩
        have hp := List.mem_of_find?_eq_some hf
        have hp_mem : p.2 ∈ p.1 := SCGen.kids_root_mem
          (fun y hy => by
            have := ((hord R u).2 y).1 hy
            exact mem_erase.2 ⟨this.2.1, this.1⟩) (hord R u).1 hp
        have hpR : p.1 ⊆ R := (SCGen.mem_kids hp).1.trans (erase_subset u R)
        obtain ⟨h1, h2⟩ := followPath_valid hord vs p.1 p.2 γ' R' v' hp_mem hfp
        exact ⟨h1, h2.trans hpR⟩

/-- **Single-piece erased-subpiece sum bound**: summing `intW(Γ₁) * intW(Γ₃) * F(end)` over all
descent paths `Γ = Γ₁ ++ Γ₂ ++ Γ₃` with fixed `|Γ₁| = c`, middle vertices `M`, `|Γ₃| = d_len`. -/
private lemma piece_split_sum_le {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {cI CI : ℝ} (hcI : 0 < cI) (hCI : 0 ≤ CI)
    (hI : ∀ (κ : DescCfg V) (x : V), κ.Valid G d x → ∀ (l : ℕ) (f : V → ℝ),
      (∑ z, intRow G d κ x l z * f z) ^ 2 ≤
        CI * Real.exp (-(cI * min κ.τ 1 * l)) * ∑ z, Walks.greenLen G d l x z * f z ^ 2)
    {κ : DescCfg V} {y : V} (hκ : κ.Valid G d y)
    (c a d_len : ℕ) (u : V) (M : List V) (hM : M.length = a)
    {F : V → ℝ} {R_next : ℝ} (hRn : 0 ≤ R_next) (hF : ∀ y', 0 ≤ F y' ∧ F y' ≤ R_next) :
    ∑ y' : V, (((SCGen.opaths κ.ord κ.T y y').filter (fun Γ =>
        decide (Γ.length = c + a + d_len ∧
          (y :: Γ.map Prod.snd)[c]? = some u ∧
          ((Γ.drop c).take a).map Prod.snd = M))).map
      (fun Γ => intW G d (bDisc κ.b κ.τ) (Γ.take c) *
        intW G d (bDisc κ.b κ.τ) (Γ.drop (c + a)) * F y')).sum ≤
      (max 1 (Real.sqrt (2 * CI)) * Real.exp (-(cI / 2 * min κ.τ 1 * c))) *
      (max 1 (Real.sqrt (2 * CI)) * Real.exp (-(cI / 2 * min κ.τ 1 * d_len))) * R_next := by
  classical
  set K := max 1 (Real.sqrt (2 * CI))
  have hK0 : 0 ≤ K := le_trans zero_le_one (le_max_left _ _)
  have hKge : Real.sqrt (2 * CI) ≤ K := le_max_right _ _
  have hb0 : ∀ v, 0 ≤ bDisc κ.b κ.τ v := fun v =>
    mul_nonneg (hκ.2.1 v).1 (Real.exp_pos _).le
  set L1 : Finset (List (Finset V × V)) :=
    ((SCGen.opaths κ.ord κ.T y u).filter (fun Γ₁ => decide (Γ₁.length = c))).toFinset
  let L3 : List (Finset V × V) → V → Finset (List (Finset V × V)) := fun Γ₁ y' =>
    match followPath κ.ord (endState κ.T y Γ₁).1 u M with
    | none => ∅
    | some (_, R₂, v₂) =>
        ((SCGen.opaths κ.ord R₂ v₂ y').filter (fun Γ₃ => decide (Γ₃.length = d_len))).toFinset
  have hterm : ∀ y' : V,
      (((SCGen.opaths κ.ord κ.T y y').filter (fun Γ =>
          decide (Γ.length = c + a + d_len ∧
            (y :: Γ.map Prod.snd)[c]? = some u ∧
            ((Γ.drop c).take a).map Prod.snd = M))).map
        (fun Γ => intW G d (bDisc κ.b κ.τ) (Γ.take c) *
          intW G d (bDisc κ.b κ.τ) (Γ.drop (c + a)) * F y')).sum ≤
      ∑ Γ₁ ∈ L1, ∑ Γ₃ ∈ L3 Γ₁ y',
        intW G d (bDisc κ.b κ.τ) Γ₁ * intW G d (bDisc κ.b κ.τ) Γ₃ * R_next := by
    intro y'
    set flt := (SCGen.opaths κ.ord κ.T y y').filter (fun Γ =>
      decide (Γ.length = c + a + d_len ∧
        (y :: Γ.map Prod.snd)[c]? = some u ∧
        ((Γ.drop c).take a).map Prod.snd = M))
    have hnd : flt.Nodup := (intW_sq_le_paths_nodup (G := G) hκ.2.2.2 y' _ κ.T y).filter _
    rw [← List.sum_toFinset _ hnd]
    let Φ : List (Finset V × V) → (Σ _ : List (Finset V × V), List (Finset V × V)) :=
      fun Γ => ⟨Γ.take c, Γ.drop (c + a)⟩
    have hmemΦ : ∀ Γ ∈ flt.toFinset, Φ Γ ∈ L1.sigma (fun Γ₁ => L3 Γ₁ y') := by
      intro Γ hΓ
      rw [List.mem_toFinset, List.mem_filter] at hΓ
      obtain ⟨hΓop, hcond⟩ := hΓ
      simp only [decide_eq_true_eq] at hcond
      obtain ⟨hlen, huc, hmid⟩ := hcond
      have hsplit1 : Γ.take c ++ Γ.drop c = Γ := List.take_append_drop c Γ
      have hsplit2 : (Γ.drop c).take a ++ Γ.drop (c + a) = Γ.drop c := by
        rw [← List.drop_drop, List.take_append_drop]
      obtain ⟨hu1_mem, -, hΓ1_op, hΓ23_op⟩ := opaths_split (G := G) hκ.2.2.2 (Γ.take c) (Γ.drop c)
        (κ.T.card + 1) κ.T y y' hκ.1 (hsplit1.symm ▸ hΓop)
      have hu1_eq : (endState κ.T y (Γ.take c)).2 = u := by
        rw [endState_snd, getLast_cons_take_map y Prod.snd c Γ (by omega)]
        exact Option.some.inj ((List.getElem?_eq_getElem (by simp; omega)).symm.trans huc)
      rw [hu1_eq] at hu1_mem hΓ1_op hΓ23_op
      have hΓ1_L1 : Γ.take c ∈ L1 := by
        simp only [L1, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
        exact ⟨hΓ1_op, by simp; omega⟩
      have hfp := followPath_of_opaths (G := G) hκ.2.2.2 ((Γ.drop c).take a) (Γ.drop (c + a))
        (endState κ.T y (Γ.take c)).1 u y' hu1_mem (hsplit2.symm ▸ hΓ23_op)
      rw [hmid] at hfp
      obtain ⟨-, -, -, hΓ3_op⟩ := opaths_split (G := G) hκ.2.2.2 ((Γ.drop c).take a)
        (Γ.drop (c + a)) _ (endState κ.T y (Γ.take c)).1 u y' hu1_mem (hsplit2.symm ▸ hΓ23_op)
      rw [Finset.mem_sigma]
      refine ⟨hΓ1_L1, ?_⟩
      dsimp only [Φ, L3]
      rw [hfp]
      simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      exact ⟨hΓ3_op, by simp; omega⟩
    have hinjΦ : Set.InjOn Φ ↑flt.toFinset := by
      intro Γ₁ h₁ Γ₂ h₂ heq
      have h1' := List.mem_filter.1 (List.mem_toFinset.1 h₁)
      have h2' := List.mem_filter.1 (List.mem_toFinset.1 h₂)
      simp only [decide_eq_true_eq] at h1' h2'
      have htake : Γ₁.take c = Γ₂.take c := congrArg Sigma.fst heq
      have hdrop : Γ₁.drop (c + a) = Γ₂.drop (c + a) := by
        simpa [Φ, htake] using eq_of_heq (Sigma.ext_iff.1 heq).2
      have get_mid : ∀ Γ ∈ flt.toFinset,
          followPath κ.ord (endState κ.T y (Γ.take c)).1 u M =
            some ((Γ.drop c).take a,
              (endState (endState κ.T y (Γ.take c)).1 u ((Γ.drop c).take a)).1,
              (endState (endState κ.T y (Γ.take c)).1 u ((Γ.drop c).take a)).2) := by
        intro Γ hΓ
        have hΓ' := List.mem_filter.1 (List.mem_toFinset.1 hΓ)
        simp only [decide_eq_true_eq] at hΓ'
        have hs1 : Γ.take c ++ Γ.drop c = Γ := List.take_append_drop c Γ
        have hs2 : (Γ.drop c).take a ++ Γ.drop (c + a) = Γ.drop c := by
          rw [← List.drop_drop, List.take_append_drop]
        obtain ⟨hu1_mem, -, -, hΓ23_op⟩ := opaths_split (G := G) hκ.2.2.2 (Γ.take c) (Γ.drop c)
          (κ.T.card + 1) κ.T y y' hκ.1 (hs1.symm ▸ hΓ'.1)
        have hu1_eq : (endState κ.T y (Γ.take c)).2 = u := by
          rw [endState_snd, getLast_cons_take_map y Prod.snd c Γ (by omega)]
          exact Option.some.inj ((List.getElem?_eq_getElem (by simp; omega)).symm.trans hΓ'.2.2.1)
        rw [hu1_eq] at hu1_mem hΓ23_op
        have hfp := followPath_of_opaths (G := G) hκ.2.2.2 ((Γ.drop c).take a) (Γ.drop (c + a))
          (endState κ.T y (Γ.take c)).1 u y' hu1_mem (hs2.symm ▸ hΓ23_op)
        rwa [hΓ'.2.2.2] at hfp
      have hf1 := get_mid Γ₁ h₁
      have hf2 := get_mid Γ₂ h₂
      rw [htake] at hf1
      rw [hf1] at hf2
      have hmid_eq : (Γ₁.drop c).take a = (Γ₂.drop c).take a :=
        (Prod.mk.inj (Option.some.inj hf2)).1
      calc Γ₁ = Γ₁.take c ++ ((Γ₁.drop c).take a ++ Γ₁.drop (c + a)) := by
              rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]
        _ = Γ₂.take c ++ ((Γ₂.drop c).take a ++ Γ₂.drop (c + a)) := by
              rw [htake, hmid_eq, hdrop]
        _ = Γ₂ := by rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]
    calc ∑ Γ ∈ flt.toFinset,
            intW G d (bDisc κ.b κ.τ) (Γ.take c) *
              intW G d (bDisc κ.b κ.τ) (Γ.drop (c + a)) * F y'
        ≤ ∑ Γ ∈ flt.toFinset,
            intW G d (bDisc κ.b κ.τ) (Γ.take c) *
              intW G d (bDisc κ.b κ.τ) (Γ.drop (c + a)) * R_next :=
          sum_le_sum fun Γ _ => mul_le_mul_of_nonneg_left (hF y').2
            (mul_nonneg (rd_intW_nonneg d hb0 _) (rd_intW_nonneg d hb0 _))
      _ = ∑ p ∈ flt.toFinset.image Φ,
            intW G d (bDisc κ.b κ.τ) p.1 * intW G d (bDisc κ.b κ.τ) p.2 * R_next := by
          rw [Finset.sum_image hinjΦ]
      _ ≤ ∑ p ∈ L1.sigma (fun Γ₁ => L3 Γ₁ y'),
            intW G d (bDisc κ.b κ.τ) p.1 * intW G d (bDisc κ.b κ.τ) p.2 * R_next := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ =>
            mul_nonneg (mul_nonneg (rd_intW_nonneg d hb0 _) (rd_intW_nonneg d hb0 _)) hRn)
          intro p hp
          rcases Finset.mem_image.1 hp with ⟨Γ, hΓ, rfl⟩
          exact hmemΦ Γ hΓ
      _ = ∑ Γ₁ ∈ L1, ∑ Γ₃ ∈ L3 Γ₁ y',
            intW G d (bDisc κ.b κ.τ) Γ₁ * intW G d (bDisc κ.b κ.τ) Γ₃ * R_next :=
          Finset.sum_sigma _ _ _
  have hinner : ∀ Γ₁ ∈ L1, ∑ y' : V, ∑ Γ₃ ∈ L3 Γ₁ y', intW G d (bDisc κ.b κ.τ) Γ₃ ≤
      K * Real.exp (-(cI / 2 * min κ.τ 1 * d_len)) := by
    intro Γ₁ hΓ₁
    simp only [L1, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hΓ₁
    have hΓ₁_opN : Γ₁ ∈ SCGen.opathsN κ.ord (κ.T.card + 1) κ.T y u := hΓ₁.1
    have hu1 : u ∈ (endState κ.T y Γ₁).1 := by
      have hs := opaths_split (G := G) hκ.2.2.2 Γ₁ [] (κ.T.card + 1) κ.T y u hκ.1
        (by simpa using hΓ₁_opN)
      have heq : (endState κ.T y Γ₁).2 = u := by
        rw [endState_snd]
        have hlast := (intW_sq_le_path_props (G := G) hκ.2.2.2 u _ κ.T y Γ₁ hΓ₁_opN).2.2.2
        exact Option.some.inj ((List.getLast?_eq_some_getLast (by simp)).symm.trans hlast)
      rw [← heq]
      exact hs.1
    simp only [L3]
    cases hfp : followPath κ.ord (endState κ.T y Γ₁).1 u M with
    | none =>
      simp only [sum_empty, sum_const_zero]
      exact mul_nonneg hK0 (Real.exp_pos _).le
    | some res =>
      obtain ⟨Γ₂, R₂, v₂⟩ := res
      obtain ⟨hv₂, -⟩ := followPath_valid (G := G) hκ.2.2.2 M _ u Γ₂ R₂ v₂ hu1 hfp
      have hκ2 : (⟨R₂, κ.b, κ.τ, κ.ord⟩ : DescCfg V).Valid G d v₂ := ⟨hv₂, hκ.2.1, hκ.2.2⟩
      have heq : ∀ y' : V,
          ∑ Γ₃ ∈ ((SCGen.opaths κ.ord R₂ v₂ y').filter (fun Γ₃ => decide (Γ₃.length = d_len))).toFinset,
            intW G d (bDisc κ.b κ.τ) Γ₃ = intRow G d ⟨R₂, κ.b, κ.τ, κ.ord⟩ v₂ d_len y' := by
        intro y'
        have hnd3 : ((SCGen.opaths κ.ord R₂ v₂ y').filter (fun Γ₃ => decide (Γ₃.length = d_len))).Nodup :=
          (intW_sq_le_paths_nodup (G := G) hκ.2.2.2 y' (R₂.card + 1) R₂ v₂).filter _
        rw [List.sum_toFinset _ hnd3]
        rfl
      simp_rw [heq]
      exact (arm_closed_rowsum_exp hd hdeg hcI hCI hI hκ2 d_len).trans
        (mul_le_mul_of_nonneg_right hKge (Real.exp_pos _).le)
  have houter : ∑ Γ₁ ∈ L1, intW G d (bDisc κ.b κ.τ) Γ₁ ≤
      K * Real.exp (-(cI / 2 * min κ.τ 1 * c)) := by
    have hnd1 : ((SCGen.opaths κ.ord κ.T y u).filter (fun Γ₁ => decide (Γ₁.length = c))).Nodup :=
      (intW_sq_le_paths_nodup (G := G) hκ.2.2.2 u (κ.T.card + 1) κ.T y).filter _
    have heq1 : ∑ Γ₁ ∈ L1, intW G d (bDisc κ.b κ.τ) Γ₁ = intRow G d κ y c u := by
      rw [List.sum_toFinset _ hnd1]; rfl
    rw [heq1]
    have hle : intRow G d κ y c u ≤ ∑ w, intRow G d κ y c w :=
      single_le_sum (fun w _ => rd_intRow_nonneg (fun v => (hκ.2.1 v).1) κ rfl y c w) (mem_univ u)
    exact hle.trans ((arm_closed_rowsum_exp hd hdeg hcI hCI hI hκ c).trans
      (mul_le_mul_of_nonneg_right hKge (Real.exp_pos _).le))
  calc ∑ y' : V, _
      ≤ ∑ y' : V, ∑ Γ₁ ∈ L1, ∑ Γ₃ ∈ L3 Γ₁ y',
          intW G d (bDisc κ.b κ.τ) Γ₁ * intW G d (bDisc κ.b κ.τ) Γ₃ * R_next :=
        sum_le_sum fun y' _ => hterm y'
    _ = ∑ Γ₁ ∈ L1, intW G d (bDisc κ.b κ.τ) Γ₁ *
          (∑ y' : V, ∑ Γ₃ ∈ L3 Γ₁ y', intW G d (bDisc κ.b κ.τ) Γ₃) * R_next := by
        rw [Finset.sum_comm]
        refine sum_congr rfl fun Γ₁ _ => ?_
        rw [mul_sum, sum_mul]
        refine sum_congr rfl fun y' _ => ?_
        rw [mul_sum, sum_mul]
    _ ≤ ∑ Γ₁ ∈ L1, intW G d (bDisc κ.b κ.τ) Γ₁ *
          (K * Real.exp (-(cI / 2 * min κ.τ 1 * d_len))) * R_next := by
        refine sum_le_sum fun Γ₁ hΓ₁ => ?_
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hinner Γ₁ hΓ₁) (rd_intW_nonneg d hb0 _)) hRn
    _ = (∑ Γ₁ ∈ L1, intW G d (bDisc κ.b κ.τ) Γ₁) *
          (K * Real.exp (-(cI / 2 * min κ.τ 1 * d_len))) * R_next := by
        rw [← sum_mul, ← sum_mul]
    _ ≤ (K * Real.exp (-(cI / 2 * min κ.τ 1 * c))) *
          (K * Real.exp (-(cI / 2 * min κ.τ 1 * d_len))) * R_next := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right houter (by positivity)) hRn

end opaths_split

/-! ## §2. Tagged reduced path combinatorics (`armRedT`, stack evolution, tag blocks) -/

section stack

variable {V : Type} [DecidableEq V]

private lemma foldl_redStepT_push :
    ∀ (q : List (V × ℕ)) (a b : V × ℕ) (s : List (V × ℕ)),
      (b.1 :: a.1 :: q.map Prod.fst).Nodup →
      q.foldl redStepT (a :: b :: s) = q.reverse ++ (a :: b :: s)
  | [], _, _, _, _ => by simp
  | y :: q, a, b, s, h => by
    have hyb : y.1 ≠ b.1 := by intro e; simp [e] at h
    rw [List.foldl_cons]
    have hs : redStepT (a :: b :: s) y = y :: a :: b :: s := by simp [redStepT, hyb]
    rw [hs, foldl_redStepT_push q y a (b :: s) (List.Nodup.sublist (by simp) h)]
    simp

/-- Tagged version of `redFold_simple`: folding a simple piece pops an initial run of length `c`
and pushes the rest. -/
private lemma redFoldT_simple :
    ∀ (q w : List (V × ℕ)) (x : V), w.head?.map Prod.fst = some x →
      (x :: q.map Prod.fst).Nodup →
      ∃ c, c ≤ q.length ∧ c < w.length ∧
        (q.take c).map Prod.fst = (w.tail.take c).map Prod.fst ∧
        q.foldl redStepT w = (q.drop c).reverse ++ w.drop c
  | [], w, x, hw, _ => ⟨0, le_rfl, by cases w <;> simp_all, by simp, by simp⟩
  | y :: q, w, x, hw, hq => by
    match w, hw with
    | [x'], hw =>
      simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hw
      subst hw
      refine ⟨0, by simp, by simp, by simp, ?_⟩
      rw [List.foldl_cons]
      have hs : redStepT [x'] y = [y, x'] := rfl
      rw [hs, foldl_redStepT_push q y x' [] (by
        simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hq ⊢; tauto)]
      simp
    | x' :: u :: rest, hw =>
      simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hw
      subst hw
      by_cases hyu : y.1 = u.1
      · have hs : redStepT (x' :: u :: rest) y = u :: rest := by simp [redStepT, hyu]
        obtain ⟨c, hc1, hc2, hc3, hc4⟩ :=
          redFoldT_simple q (u :: rest) y.1 (by simp [hyu]) (List.Nodup.sublist (by simp) hq)
        refine ⟨c + 1, by simp; omega, by simp at hc2 ⊢; omega, ?_, ?_⟩
        · simp only [List.take_succ_cons, List.map_cons, List.tail_cons, hyu]
          congr 1
        · rw [List.foldl_cons, hs, hc4]
          simp
      · have hs : redStepT (x' :: u :: rest) y = y :: x' :: u :: rest := by simp [redStepT, hyu]
        refine ⟨0, by simp, by simp, by simp, ?_⟩
        rw [List.foldl_cons, hs, foldl_redStepT_push q y x' (u :: rest) (by simpa using hq)]
        simp

/-- Vertex at the split index `c` equals the head vertex of `w.drop c`. -/
private lemma redFoldT_split_vtx {q w : List (V × ℕ)} {x : V} {c : ℕ}
    (hw : w.head?.map Prod.fst = some x) (hc1 : c ≤ q.length) (hc2 : c < w.length)
    (hc3 : (q.take c).map Prod.fst = (w.tail.take c).map Prod.fst) :
    (x :: q.map Prod.fst)[c]? = (w.drop c).head?.map Prod.fst := by
  cases c with
  | zero => simp [hw]
  | succ c' =>
    have hq_lt : c' < q.length := by omega
    have hw_lt : c' + 1 < w.length := hc2
    have he1 : (x :: q.map Prod.fst)[c' + 1]? = some (q[c']'hq_lt).1 := by
      simp [List.getElem?_eq_getElem hq_lt]
    have he2 : (w.drop (c' + 1)).head?.map Prod.fst = some (w[c' + 1]'hw_lt).1 := by
      rw [List.head?_drop, List.getElem?_eq_getElem hw_lt]; rfl
    have he3 : ((q.take (c' + 1)).map Prod.fst)[c']? = ((w.tail.take (c' + 1)).map Prod.fst)[c']? := by
      rw [hc3]
    have hl : ((q.take (c' + 1)).map Prod.fst)[c']? = some (q[c']'hq_lt).1 := by
      simp [List.getElem?_eq_getElem hq_lt]
    have hr : ((w.tail.take (c' + 1)).map Prod.fst)[c']? = some (w[c' + 1]'hw_lt).1 := by
      cases w with
      | nil => simp at hw_lt
      | cons a ws =>
        have hws : c' < ws.length := by simp at hw_lt; omega
        simp [List.getElem?_eq_getElem hws]
    rw [he1, he2, ← hl, he3, hr]

private def armRedTFrom (q₀ : ℕ) (w : List (V × ℕ)) (ps : List (List (Finset V × V))) :
    List (V × ℕ) :=
  (armTagSeq q₀ ps).foldl redStepT w

private lemma armRedT_eq_from (x : V) (ps : List (List (Finset V × V))) :
    armRedT x ps = armRedTFrom 0 [(x, 0)] ps := rfl

private lemma armRedTFrom_cons (q₀ : ℕ) (w : List (V × ℕ)) (Γ : List (Finset V × V))
    (ps : List (List (Finset V × V))) :
    armRedTFrom q₀ w (Γ :: ps) =
      armRedTFrom (q₀ + 1) ((Γ.map (fun e => (e.2, q₀ + 1))).foldl redStepT w) ps := by
  simp [armRedTFrom, armTagSeq, List.foldl_append]

private lemma filter_append_tags_le (hi lo : List (V × ℕ)) (t : ℕ)
    (hhi : ∀ e ∈ hi, t < e.2) (hlo : ∀ e ∈ lo, e.2 ≤ t) (d : ℕ) :
    ((hi ++ lo).drop d).filter (fun e => decide (e.2 ≤ t)) = lo.drop (d - hi.length) := by
  by_cases hd : d ≤ hi.length
  · have h1 : (hi ++ lo).drop d = hi.drop d ++ lo := List.drop_append_of_le_length hd
    have h2 : d - hi.length = 0 := Nat.sub_eq_zero_of_le hd
    rw [h1, h2, List.drop_zero, List.filter_append]
    have hhi0 : (hi.drop d).filter (fun e => decide (e.2 ≤ t)) = [] :=
      List.filter_eq_nil_iff.2 fun e he => by
        have := hhi e (List.mem_of_mem_drop he); simp; omega
    have hlo0 : lo.filter (fun e => decide (e.2 ≤ t)) = lo :=
      List.filter_eq_self.2 fun e he => by simp [hlo e he]
    rw [hhi0, hlo0, List.nil_append]
  · have hd' : hi.length ≤ d := Nat.le_of_not_ge hd
    rw [List.drop_append, List.drop_eq_nil_of_le hd', List.nil_append]
    exact List.filter_eq_self.2 fun e he => by simp [hlo e (List.mem_of_mem_drop he)]

private lemma filter_append_tags_eq (hi lo : List (V × ℕ)) (t : ℕ)
    (hhi : ∀ e ∈ hi, e.2 = t) (hlo : ∀ e ∈ lo, e.2 < t) (d : ℕ) :
    ((hi ++ lo).drop d).filter (fun e => decide (e.2 = t)) = hi.drop d := by
  by_cases hd : d ≤ hi.length
  · rw [List.drop_append_of_le_length hd, List.filter_append]
    have hhi0 : (hi.drop d).filter (fun e => decide (e.2 = t)) = hi.drop d :=
      List.filter_eq_self.2 fun e he => by simp [hhi e (List.mem_of_mem_drop he)]
    have hlo0 : lo.filter (fun e => decide (e.2 = t)) = [] :=
      List.filter_eq_nil_iff.2 fun e he => by have := hlo e he; simp; omega
    rw [hhi0, hlo0, List.append_nil]
  · have hd' : hi.length ≤ d := Nat.le_of_not_ge hd
    rw [List.drop_append, List.drop_eq_nil_of_le hd', List.nil_append]
    exact List.filter_eq_nil_iff.2 fun e he => by
      have := hlo e (List.mem_of_mem_drop he); simp; omega

private lemma filter_filter_le (L : List (V × ℕ)) {a b : ℕ} (hab : a ≤ b) :
    (L.filter (fun e => decide (e.2 ≤ b))).filter (fun e => decide (e.2 ≤ a)) =
      L.filter (fun e => decide (e.2 ≤ a)) := by
  rw [List.filter_filter]
  exact List.filter_congr fun e _ => by
    by_cases h : e.2 ≤ a
    · simp [h, le_trans h hab]
    · simp [h]

private lemma filter_filter_eq_of_le (L : List (V × ℕ)) {a b : ℕ} (hab : a ≤ b) :
    (L.filter (fun e => decide (e.2 ≤ b))).filter (fun e => decide (e.2 = a)) =
      L.filter (fun e => decide (e.2 = a)) := by
  rw [List.filter_filter]
  exact List.filter_congr fun e _ => by
    by_cases h : e.2 = a
    · simp [h, hab]
    · simp [h]

private lemma reverse_drop_reverse {α : Type*} (L : List α) (d : ℕ) :
    (L.reverse.drop d).reverse = L.take (L.length - d) := by
  rw [List.drop_reverse, List.reverse_reverse]

/-- **Stack evolution invariant** for `armRedTFrom`: tracks tag monotonicity, suffix preservation,
and the exact retained interval of every piece (with no trailing cancellation for the last piece). -/
private lemma armRedTFrom_spec :
    ∀ (ps : List (List (Finset V × V))) (q₀ : ℕ) (x₀ y : V) (w : List (V × ℕ)),
      w.getLast? = some (x₀, 0) →
      w.head?.map Prod.fst = some y →
      (w.map Prod.snd).Pairwise (· ≥ ·) →
      (∀ e ∈ w, e.2 ≤ q₀) →
      (∀ e ∈ w.dropLast, 1 ≤ e.2) →
      (∀ p ∈ armPieces y ps, p.Nodup) →
      let ρT := armRedTFrom q₀ w ps
      ρT.getLast? = some (x₀, 0) ∧
      (ρT.map Prod.snd).Pairwise (· ≥ ·) ∧
      (∀ e ∈ ρT, e.2 ≤ q₀ + ps.length) ∧
      (∀ e ∈ ρT.dropLast, 1 ≤ e.2) ∧
      (∃ d, d < w.length ∧ ρT.filter (fun e => decide (e.2 ≤ q₀)) = w.drop d) ∧
      ∀ (t : ℕ) (ht : t < ps.length),
        let Γ := ps[t]
        let y_t := armEnd y (ps.take t)
        let a_t := (ρT.filter (fun e => decide (e.2 = q₀ + t + 1))).length
        ∃ c, c + a_t ≤ Γ.length ∧
          (t + 1 = ps.length → c + a_t = Γ.length) ∧
          (0 < a_t →
            (y_t :: Γ.map Prod.snd)[c]? =
              (ρT.filter (fun e => decide (e.2 ≤ q₀ + t))).head?.map Prod.fst ∧
            ((Γ.drop c).take a_t).map Prod.snd =
              ((ρT.filter (fun e => decide (e.2 = q₀ + t + 1))).reverse).map Prod.fst)
  | [], q₀, x₀, y, w, hlast, _, hpw, hle, hdl, _ => by
    have hne : w ≠ [] := by intro e; simp [e] at hlast
    simp only [armRedTFrom, armTagSeq, List.foldl_nil, List.length_nil, Nat.add_zero]
    refine ⟨hlast, hpw, hle, hdl, ⟨0, List.length_pos_iff.2 hne, ?_⟩, fun t ht => by omega⟩
    rw [List.drop_zero]
    exact List.filter_eq_self.2 fun e he => by simp [hle e he]
  | Γ :: ps', q₀, x₀, y, w, hlast, hhead, hpw, hle, hdl, hnd => by
    have hnd_hd : (y :: Γ.map Prod.snd).Nodup := hnd _ List.mem_cons_self
    have hnd_tl : ∀ p ∈ armPieces (pieceEnd y Γ) ps', p.Nodup :=
      fun p hp => hnd p (List.mem_cons_of_mem _ hp)
    set qΓ := Γ.map (fun e => (e.2, q₀ + 1)) with hqΓ_def
    have hqΓ_fst : qΓ.map Prod.fst = Γ.map Prod.snd := by
      simp [hqΓ_def, List.map_map]
    obtain ⟨c, hc1, hc2, hc3, hw1_eq⟩ := redFoldT_simple qΓ w y hhead (by rw [hqΓ_fst]; exact hnd_hd)
    have hc1' : c ≤ Γ.length := by simpa [hqΓ_def] using hc1
    set w₁ := qΓ.foldl redStepT w
    set pushed := (qΓ.drop c).reverse
    have hsplit_vtx : (y :: Γ.map Prod.snd)[c]? = (w.drop c).head?.map Prod.fst := by
      rw [← hqΓ_fst]; exact redFoldT_split_vtx hhead hc1 hc2 hc3
    have hw_drop_ne : w.drop c ≠ [] := by simp; omega
    have hw1_last : w₁.getLast? = some (x₀, 0) := by
      rw [hw1_eq, List.getLast?_append_of_ne_nil _ hw_drop_ne, List.getLast?_drop,
        if_neg (by omega)]
      exact hlast
    have hw1_head : w₁.head?.map Prod.fst = some (pieceEnd y Γ) := by
      rw [hw1_eq]
      by_cases hlt : c < qΓ.length
      · have hp_ne : pushed ≠ [] := by simp [pushed]; omega
        rw [List.head?_append_of_ne_nil _ hp_ne]
        simp only [pushed, List.head?_reverse, List.getLast?_drop, if_neg (by omega : ¬ qΓ.length ≤ c)]
        have hΓne : Γ ≠ [] := by intro e; simp [hqΓ_def, e] at hlt
        rw [List.getLast?_eq_some_getLast (by simp [hqΓ_def, hΓne])]
        simp only [Option.map_some, Option.some.injEq]
        unfold pieceEnd
        rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast (by simp [hΓne])]
        simp [hqΓ_def]
      · have hceq : c = Γ.length := by simp [hqΓ_def] at hc1 hlt; omega
        have hp_nil : pushed = [] := by simp [pushed, hqΓ_def, hceq]
        rw [hp_nil, List.nil_append, ← hsplit_vtx, hceq]
        have hlen : (y :: Γ.map Prod.snd).length = Γ.length + 1 := by simp
        rw [List.getElem?_eq_getElem (by omega)]
        simp only [Option.some.injEq]
        have heq := List.getLast_eq_getElem (l := y :: Γ.map Prod.snd) (by simp)
        have hsub : (y :: Γ.map Prod.snd).length - 1 = Γ.length := by omega
        simp only [hsub] at heq
        rw [← heq]
        unfold pieceEnd
        cases h : Γ.map Prod.snd with
        | nil => simp
        | cons a t => simp [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast]
    have hpush_tag : ∀ e ∈ pushed, e.2 = q₀ + 1 := by
      intro e he
      rw [List.mem_reverse] at he
      have := List.mem_of_mem_drop he
      rw [hqΓ_def, List.mem_map] at this
      obtain ⟨_, -, rfl⟩ := this; rfl
    have hw1_pw : (w₁.map Prod.snd).Pairwise (· ≥ ·) := by
      rw [hw1_eq, List.map_append, List.pairwise_append]
      refine ⟨?_, ?_, ?_⟩
      · have : ∀ l : List (V × ℕ), (∀ e ∈ l, e.2 = q₀ + 1) → (l.map Prod.snd).Pairwise (· ≥ ·) := by
          intro l hl
          induction l with
          | nil => simp
          | cons a t ih =>
            simp only [List.map_cons, List.pairwise_cons, List.mem_map]
            refine ⟨?_, ih fun e he => hl e (List.mem_cons_of_mem _ he)⟩
            rintro b ⟨e, he, rfl⟩
            rw [hl a List.mem_cons_self, hl e (List.mem_cons_of_mem _ he)]
        exact this pushed hpush_tag
      · rw [List.map_drop]
        exact hpw.drop
      · intro a ha b hb
        rw [List.mem_map] at ha hb
        obtain ⟨e₁, he₁, rfl⟩ := ha
        obtain ⟨e₂, he₂, rfl⟩ := hb
        rw [hpush_tag e₁ he₁]
        have := hle e₂ (List.mem_of_mem_drop he₂)
        omega
    have hw1_le : ∀ e ∈ w₁, e.2 ≤ q₀ + 1 := by
      intro e he
      rw [hw1_eq, List.mem_append] at he
      rcases he with he | he
      · rw [hpush_tag e he]
      · exact Nat.le_succ_of_le (hle e (List.mem_of_mem_drop he))
    have hw1_dl : ∀ e ∈ w₁.dropLast, 1 ≤ e.2 := by
      intro e he
      rw [hw1_eq, List.dropLast_append_of_ne_nil hw_drop_ne, List.mem_append] at he
      rcases he with he | he
      · rw [hpush_tag e he]; omega
      · have hwdl : w.dropLast = w.take c ++ (w.drop c).dropLast := by
          conv_lhs => rw [← List.take_append_drop c w]
          exact List.dropLast_append_of_ne_nil hw_drop_ne
        exact hdl e (hwdl ▸ List.mem_append_right _ he)
    have ih := armRedTFrom_spec ps' (q₀ + 1) x₀ (pieceEnd y Γ) w₁ hw1_last hw1_head hw1_pw hw1_le
      hw1_dl hnd_tl
    rw [armRedTFrom_cons]
    set ρT := armRedTFrom (q₀ + 1) w₁ ps'
    obtain ⟨h1, h2, h3, h4, ⟨d₁, hd₁_lt, hd₁_eq⟩, h5⟩ := ih
    have hρ_le_q0 : ρT.filter (fun e => decide (e.2 ≤ q₀)) = w.drop (c + (d₁ - pushed.length)) := by
      rw [← filter_filter_le ρT (Nat.le_succ q₀), hd₁_eq, hw1_eq]
      rw [filter_append_tags_le pushed (w.drop c) q₀
        (fun e he => by rw [hpush_tag e he]; omega)
        (fun e he => hle e (List.mem_of_mem_drop he)) d₁, List.drop_drop]
    have hρ_le_q0_ne : ρT.filter (fun e => decide (e.2 ≤ q₀)) ≠ [] := by
      intro he
      have hmem : (x₀, 0) ∈ ρT := List.mem_of_getLast? h1
      have : (x₀, 0) ∈ ρT.filter (fun e => decide (e.2 ≤ q₀)) :=
        List.mem_filter.2 ⟨hmem, by simp⟩
      rw [he] at this; simp at this
    have hd_lt : c + (d₁ - pushed.length) < w.length := by
      by_contra hge; push Not at hge
      rw [List.drop_eq_nil_of_le hge] at hρ_le_q0
      exact hρ_le_q0_ne hρ_le_q0
    have hρ_eq_q1 : ρT.filter (fun e => decide (e.2 = q₀ + 1)) = pushed.drop d₁ := by
      rw [← filter_filter_eq_of_le ρT (le_refl (q₀ + 1)), hd₁_eq, hw1_eq]
      exact filter_append_tags_eq pushed (w.drop c) (q₀ + 1) hpush_tag
        (fun e he => by have := hle e (List.mem_of_mem_drop he); omega) d₁
    refine ⟨h1, h2, fun e he => by have := h3 e he; simp; omega, h4,
      ⟨c + (d₁ - pushed.length), hd_lt, hρ_le_q0⟩, ?_⟩
    intro t ht
    cases t with
    | zero =>
      simp only [List.getElem_cons_zero, List.take_zero, armEnd, Nat.add_zero]
      set a₀ := (ρT.filter (fun e => decide (e.2 = q₀ + 1))).length
      have ha₀_eq : a₀ = pushed.length - d₁ := by
        dsimp only [a₀]; rw [hρ_eq_q1, List.length_drop]
      have hpush_len : pushed.length = Γ.length - c := by simp [pushed, hqΓ_def]
      refine ⟨c, by omega, ?_, ?_⟩
      · intro hlast_idx
        have hps'_nil : ps' = [] := by simpa using hlast_idx
        subst hps'_nil
        have hd1_0 : d₁ = 0 := by
          have hlen_f : (w₁.filter (fun e => decide (e.2 ≤ q₀ + 1))).length = (w₁.drop d₁).length :=
            congrArg List.length hd₁_eq
          have hall : w₁.filter (fun e => decide (e.2 ≤ q₀ + 1)) = w₁ :=
            List.filter_eq_self.2 fun e he => by simp [hw1_le e he]
          rw [hall, List.length_drop] at hlen_f
          omega
        omega
      · intro ha0_pos
        have hd1_lt_p : d₁ < pushed.length := by omega
        have hsub0 : d₁ - pushed.length = 0 := Nat.sub_eq_zero_of_le hd1_lt_p.le
        rw [hρ_le_q0, hsub0, Nat.add_zero]
        refine ⟨hsplit_vtx, ?_⟩
        rw [hρ_eq_q1]
        have hrev : (pushed.drop d₁).reverse = (qΓ.drop c).take a₀ := by
          simp only [pushed, reverse_drop_reverse, List.length_drop]
          rw [ha₀_eq, hpush_len, List.length_map]
        rw [hrev]
        simp [hqΓ_def, List.map_take, List.map_drop, List.map_map]
        rfl
    | succ t' =>
      have ht' : t' < ps'.length := by simp at ht; omega
      have ih_t := h5 t' ht'
      simp only [List.getElem_cons_succ, List.take_succ_cons, armEnd]
      have heq1 : q₀ + (t' + 1) + 1 = q₀ + 1 + t' + 1 := by omega
      have heq2 : q₀ + (t' + 1) = q₀ + 1 + t' := by omega
      rw [heq1, heq2]
      obtain ⟨c', hc'1, hc'2, hc'3⟩ := ih_t
      exact ⟨c', hc'1, fun h => hc'2 (by simp at h; omega), hc'3⟩

/-- The block of vertices of `ρT` (in forward order) with tag `q + 1`. -/
private def tagBlk (ρT : List (V × ℕ)) (q : ℕ) : List (V × ℕ) :=
  (ρT.filter (fun e => decide (e.2 = q + 1))).reverse

/-- Starting position of tag block `q` in `ρT.reverse`. -/
private def tagStart (ρT : List (V × ℕ)) (q : ℕ) : ℕ :=
  (ρT.filter (fun e => decide (e.2 ≤ q))).length

/-- Forward decomposition of `ρT.filter (·.2 ≤ m)` into `[(x, 0)]` followed by tag blocks `0..m-1`. -/
private lemma filter_le_reverse_eq (ρT : List (V × ℕ)) (x : V)
    (hlast : ρT.getLast? = some (x, 0))
    (hpw : (ρT.map Prod.snd).Pairwise (· ≥ ·))
    (hdl : ∀ e ∈ ρT.dropLast, 1 ≤ e.2) :
    ∀ m : ℕ, (ρT.filter (fun e => decide (e.2 ≤ m))).reverse =
      (x, 0) :: (List.range m).flatMap (tagBlk ρT)
  | 0 => by
    have hne : ρT ≠ [] := by intro e; simp [e] at hlast
    have hsplit : ρT = ρT.dropLast ++ [(x, 0)] := by
      have h1 := List.dropLast_append_getLast hne
      rw [List.getLast?_eq_some_getLast hne, Option.some.injEq] at hlast
      rw [hlast] at h1
      exact h1.symm
    have hdl0 : ρT.dropLast.filter (fun e => decide (e.2 ≤ 0)) = [] :=
      List.filter_eq_nil_iff.2 fun e he => by have := hdl e he; simp; omega
    conv_lhs => rw [hsplit]
    rw [List.filter_append, hdl0]
    simp
  | m + 1 => by
    have hsplit_f : ρT.filter (fun e => decide (e.2 ≤ m + 1)) =
        ρT.filter (fun e => decide (e.2 = m + 1)) ++ ρT.filter (fun e => decide (e.2 ≤ m)) := by
      clear hlast hdl
      induction ρT with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons, List.pairwise_cons] at hpw
        have iht := ih hpw.2
        by_cases hgt : m + 1 < a.2
        · simp [show ¬ a.2 ≤ m + 1 by omega, show ¬ a.2 = m + 1 by omega,
            show ¬ a.2 ≤ m by omega, iht]
        · by_cases heq : a.2 = m + 1
          · simp [heq, show ¬ m + 1 ≤ m by omega, iht]
          · have hle : a.2 ≤ m := by omega
            have hnone : t.filter (fun e => decide (e.2 = m + 1)) = [] :=
              List.filter_eq_nil_iff.2 fun e he => by
                have := hpw.1 e.2 (List.mem_map_of_mem he); simp; omega
            simp [hle, show a.2 ≤ m + 1 by omega, heq, hnone, iht]
    rw [hsplit_f, List.reverse_append, filter_le_reverse_eq ρT x hlast hpw hdl m,
      List.range_succ, List.flatMap_append, List.flatMap_singleton, List.cons_append]
    rfl

/-- Partition of `ρT.reverse` into `[(x, 0)]` and tag blocks `0..n`. -/
private lemma reverse_eq_tagBlks (ρT : List (V × ℕ)) (x : V) (n : ℕ)
    (hlast : ρT.getLast? = some (x, 0))
    (hpw : (ρT.map Prod.snd).Pairwise (· ≥ ·))
    (hle : ∀ e ∈ ρT, e.2 ≤ n + 1)
    (hdl : ∀ e ∈ ρT.dropLast, 1 ≤ e.2) :
    ρT.reverse = (x, 0) :: (List.range (n + 1)).flatMap (tagBlk ρT) := by
  have hall : ρT.filter (fun e => decide (e.2 ≤ n + 1)) = ρT :=
    List.filter_eq_self.2 fun e he => by simp [hle e he]
  conv_lhs => rw [← hall]
  exact filter_le_reverse_eq ρT x hlast hpw hdl (n + 1)

private lemma list_range_sum_nat (f : ℕ → ℕ) : ∀ n : ℕ,
    ((List.range n).map f).sum = ∑ i ∈ range n, f i
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, list_range_sum_nat f n,
      Finset.sum_range_succ]
    simp

/-- Sum of tag block lengths equals `ρT.length - 1`. -/
private lemma sum_tagBlk_length (ρT : List (V × ℕ)) (x : V) (n : ℕ)
    (hlast : ρT.getLast? = some (x, 0))
    (hpw : (ρT.map Prod.snd).Pairwise (· ≥ ·))
    (hle : ∀ e ∈ ρT, e.2 ≤ n + 1)
    (hdl : ∀ e ∈ ρT.dropLast, 1 ≤ e.2) :
    ∑ q ∈ range (n + 1), (tagBlk ρT q).length = ρT.length - 1 := by
  have hrev := congrArg List.length (reverse_eq_tagBlks ρT x n hlast hpw hle hdl)
  rw [List.length_reverse, List.length_cons, List.length_flatMap, list_range_sum_nat] at hrev
  omega

/-- Indexing into `ρT.reverse` inside tag block `q`. -/
private lemma reverse_getElem?_tagBlk (ρT : List (V × ℕ)) (x : V) (n : ℕ)
    (hlast : ρT.getLast? = some (x, 0))
    (hpw : (ρT.map Prod.snd).Pairwise (· ≥ ·))
    (hle : ∀ e ∈ ρT, e.2 ≤ n + 1)
    (hdl : ∀ e ∈ ρT.dropLast, 1 ≤ e.2)
    {q t : ℕ} (hq : q ≤ n) (ht : t < (tagBlk ρT q).length) :
    ρT.reverse[tagStart ρT q + t]? = (tagBlk ρT q)[t]? := by
  have h1 := filter_le_reverse_eq ρT x hlast hpw hdl q
  have h2 := reverse_eq_tagBlks ρT x n hlast hpw hle hdl
  have hr : List.range (n + 1) = List.range q ++ [q] ++ (List.range (n - q)).map (fun j => q + 1 + j) := by
    have : n + 1 = (q + 1) + (n - q) := by omega
    rw [this, List.range_add, List.range_succ]
  rw [hr, List.flatMap_append, List.flatMap_append, List.flatMap_singleton, List.append_assoc,
    ← List.cons_append, ← h1] at h2
  rw [h2]
  have hlen : (ρT.filter (fun e => decide (e.2 ≤ q))).reverse.length = tagStart ρT q := by
    simp [tagStart]
  rw [List.getElem?_append_right (by omega), hlen, Nat.add_sub_cancel_left,
    List.getElem?_append_left ht]

/-- Position `tagStart ρT q - 1` in `ρT.reverse` is the head of `ρT.filter (·.2 ≤ q)`. -/
private lemma reverse_getElem?_tagStart_pred (ρT : List (V × ℕ)) (x : V) (n : ℕ)
    (hlast : ρT.getLast? = some (x, 0))
    (hpw : (ρT.map Prod.snd).Pairwise (· ≥ ·))
    (hle : ∀ e ∈ ρT, e.2 ≤ n + 1)
    (hdl : ∀ e ∈ ρT.dropLast, 1 ≤ e.2)
    {q : ℕ} (hq : q ≤ n) :
    1 ≤ tagStart ρT q ∧
    ρT.reverse[tagStart ρT q - 1]? = (ρT.filter (fun e => decide (e.2 ≤ q))).head? := by
  have h1 := filter_le_reverse_eq ρT x hlast hpw hdl q
  have h2 := reverse_eq_tagBlks ρT x n hlast hpw hle hdl
  have hlen : (ρT.filter (fun e => decide (e.2 ≤ q))).reverse.length = tagStart ρT q := by
    simp [tagStart]
  have hpos : 1 ≤ tagStart ρT q := by
    have := congrArg List.length h1
    rw [hlen, List.length_cons] at this
    omega
  refine ⟨hpos, ?_⟩
  have hr : List.range (n + 1) = List.range q ++ (List.range (n + 1 - q)).map (fun j => q + j) := by
    have : n + 1 = q + (n + 1 - q) := by omega
    conv_lhs => rw [this]
    exact List.range_add
  rw [hr, List.flatMap_append, ← List.cons_append, ← h1] at h2
  rw [h2, List.getElem?_append_left (by omega)]
  have hne : (ρT.filter (fun e => decide (e.2 ≤ q))).reverse ≠ [] := by
    intro e; rw [e] at hlen; simp at hlen; omega
  have hsub : tagStart ρT q - 1 = (ρT.filter (fun e => decide (e.2 ≤ q))).reverse.length - 1 := by
    omega
  rw [hsub, List.getElem?_eq_getElem (by omega), ← List.getLast_eq_getElem hne,
    ← List.getLast?_eq_some_getLast hne, List.getLast?_reverse]

private lemma tagStart_succ (ρT : List (V × ℕ)) (x : V)
    (hlast : ρT.getLast? = some (x, 0))
    (hpw : (ρT.map Prod.snd).Pairwise (· ≥ ·))
    (hdl : ∀ e ∈ ρT.dropLast, 1 ≤ e.2) (q : ℕ) :
    tagStart ρT (q + 1) = tagStart ρT q + (tagBlk ρT q).length := by
  have h1 := congrArg List.length (filter_le_reverse_eq ρT x hlast hpw hdl q)
  have h2 := congrArg List.length (filter_le_reverse_eq ρT x hlast hpw hdl (q + 1))
  rw [List.length_reverse] at h1 h2
  rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_cons,
    List.length_append] at h2
  rw [List.length_cons] at h1
  unfold tagStart
  omega

private lemma tagStart_zero (ρT : List (V × ℕ)) (x : V)
    (hlast : ρT.getLast? = some (x, 0))
    (hpw : (ρT.map Prod.snd).Pairwise (· ≥ ·))
    (hdl : ∀ e ∈ ρT.dropLast, 1 ≤ e.2) : tagStart ρT 0 = 1 := by
  have h1 := congrArg List.length (filter_le_reverse_eq ρT x hlast hpw hdl 0)
  simpa [tagStart] using h1

private lemma tagStart_top (ρT : List (V × ℕ)) (x : V) (n : ℕ)
    (hlast : ρT.getLast? = some (x, 0))
    (hpw : (ρT.map Prod.snd).Pairwise (· ≥ ·))
    (hle : ∀ e ∈ ρT, e.2 ≤ n + 1)
    (hdl : ∀ e ∈ ρT.dropLast, 1 ≤ e.2) : tagStart ρT (n + 1) = ρT.length := by
  unfold tagStart
  rw [List.filter_eq_self.2 fun e he => by simp [hle e he]]

private lemma tagStart_mono (ρT : List (V × ℕ)) (x : V)
    (hlast : ρT.getLast? = some (x, 0))
    (hpw : (ρT.map Prod.snd).Pairwise (· ≥ ·))
    (hdl : ∀ e ∈ ρT.dropLast, 1 ≤ e.2) {a b : ℕ} (hab : a ≤ b) :
    tagStart ρT a ≤ tagStart ρT b := by
  induction hab with
  | refl => exact le_rfl
  | step _ ih => rw [tagStart_succ ρT x hlast hpw hdl]; omega

private lemma tagBlk_snd (ρT : List (V × ℕ)) (q : ℕ) {e : V × ℕ} (he : e ∈ tagBlk ρT q) :
    e.2 = q + 1 := by
  rw [tagBlk, List.mem_reverse, List.mem_filter] at he
  simpa using he.2

/-- Partition of `(retPos i ρT).toFinset` into the disjoint interior slices of each tag block. -/
private lemma retPos_toFinset_eq_biUnion (ρT : List (V × ℕ)) (x i : V) (n : ℕ)
    (hlast : ρT.getLast? = some (x, 0))
    (hpw : (ρT.map Prod.snd).Pairwise (· ≥ ·))
    (hle : ∀ e ∈ ρT, e.2 ≤ n + 1)
    (hdl : ∀ e ∈ ρT.dropLast, 1 ≤ e.2) :
    (retPos i ρT).toFinset =
      (range (n + 1)).biUnion (fun q =>
        ((range ((tagBlk ρT q).length - 1)).filter
          (fun t => ((tagBlk ρT q).getD t (i, 0)).1 ≠ i)).image (fun t => tagStart ρT q + t)) := by
  have hts_succ := tagStart_succ ρT x hlast hpw hdl
  have hts_zero := tagStart_zero ρT x hlast hpw hdl
  have hts_top := tagStart_top ρT x n hlast hpw hle hdl
  have hts_mono := fun {a b : ℕ} (hab : a ≤ b) => tagStart_mono ρT x hlast hpw hdl hab
  have hblk_loc : ∀ p, 1 ≤ p → p < ρT.length →
      ∃ q ≤ n, tagStart ρT q ≤ p ∧ p < tagStart ρT (q + 1) := by
    intro p hp1 hp2
    have haux : ∀ m, p < tagStart ρT m → 1 ≤ p →
        ∃ q < m, tagStart ρT q ≤ p ∧ p < tagStart ρT (q + 1) := by
      intro m
      induction m with
      | zero => intro h; rw [hts_zero] at h; omega
      | succ m ih =>
        intro h _
        by_cases hlt : p < tagStart ρT m
        · obtain ⟨q, hqm, h1, h2⟩ := ih hlt hp1
          exact ⟨q, Nat.lt_succ_of_lt hqm, h1, h2⟩
        · exact ⟨m, Nat.lt_succ_self m, by omega, h⟩
    obtain ⟨q, hq, h1, h2⟩ := haux (n + 1) (by rw [hts_top]; exact hp2) hp1
    exact ⟨q, by omega, h1, h2⟩
  ext p
  simp only [retPos, List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq,
    Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨hp_lt, hp1_lt, htag_eq, hne_i⟩
    have hp_pos : 1 ≤ p := by
      by_contra h0
      have hp0 : p = 0 := by omega
      subst hp0
      have h0_eq : ρT.reverse.getD 0 (i, 0) = (x, 0) := by
        rw [List.getD_eq_getElem?_getD, reverse_eq_tagBlks ρT x n hlast hpw hle hdl]
        simp
      have h1_mem : ρT.reverse.getD 1 (i, 0) ∈ ρT.dropLast := by
        have hlt1 : 1 < ρT.reverse.length := by simpa using hp1_lt
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt1, Option.getD_some]
        have hne : ρT ≠ [] := by intro e; simp [e] at hlast
        have hsplit := List.dropLast_append_getLast hne
        have hrev : ρT.reverse = ρT.getLast hne :: ρT.dropLast.reverse := by
          conv_lhs => rw [← hsplit]
          simp
        have : ρT.reverse[1]'hlt1 = (ρT.dropLast.reverse)[0]'(by
          have := congrArg List.length hrev; simp at this hlt1 ⊢; omega) := by
          simp [hrev]
        rw [this, ← List.mem_reverse]
        exact List.getElem_mem _
      have hge1 : 1 ≤ (ρT.reverse.getD 1 (i, 0)).2 := hdl _ h1_mem
      have h0eq : (ρT.reverse.getD 1 (i, 0)).2 = 0 := by
        rw [← htag_eq, h0_eq]
      omega
    obtain ⟨q, hqn, hge, hlt⟩ := hblk_loc p hp_pos hp_lt
    set t := p - tagStart ρT q
    have hp_eq : p = tagStart ρT q + t := by omega
    have ht_lt : t < (tagBlk ρT q).length := by rw [hts_succ] at hlt; omega
    have he_p : ρT.reverse.getD p (i, 0) = (tagBlk ρT q).getD t (i, 0) := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hp_eq,
        reverse_getElem?_tagBlk ρT x n hlast hpw hle hdl hqn ht_lt]
    have htag_p : (ρT.reverse.getD p (i, 0)).2 = q + 1 := by
      rw [he_p, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht_lt, Option.getD_some]
      exact tagBlk_snd ρT q (List.getElem_mem ht_lt)
    have ht_lt1 : t < (tagBlk ρT q).length - 1 := by
      by_contra hge1
      have ht_last : t + 1 = (tagBlk ρT q).length := by omega
      have hp1_ge : tagStart ρT (q + 1) ≤ p + 1 := by rw [hts_succ]; omega
      obtain ⟨q', hq'n, hq'1, hq'2⟩ := hblk_loc (p + 1) (by omega) hp1_lt
      have hqq' : q < q' := by
        by_contra hle'
        have : tagStart ρT (q' + 1) ≤ tagStart ρT (q + 1) := hts_mono (by omega)
        omega
      set t' := (p + 1) - tagStart ρT q'
      have ht'_lt : t' < (tagBlk ρT q').length := by rw [hts_succ] at hq'2; omega
      have htag_p1 : (ρT.reverse.getD (p + 1) (i, 0)).2 = q' + 1 := by
        have hp1_eq : p + 1 = tagStart ρT q' + t' := by omega
        rw [List.getD_eq_getElem?_getD, hp1_eq,
          reverse_getElem?_tagBlk ρT x n hlast hpw hle hdl hq'n ht'_lt,
          List.getElem?_eq_getElem ht'_lt, Option.getD_some]
        exact tagBlk_snd ρT q' (List.getElem_mem ht'_lt)
      omega
    refine ⟨q, by omega, t, ⟨ht_lt1, by rwa [← he_p]⟩, hp_eq.symm⟩
  · rintro ⟨q, hq_lt, t, ⟨ht_lt1, hne_i⟩, rfl⟩
    have hqn : q ≤ n := by omega
    have ht_lt : t < (tagBlk ρT q).length := by omega
    have ht1_lt : t + 1 < (tagBlk ρT q).length := by omega
    have hp1_lt : tagStart ρT q + t + 1 < ρT.length := by
      have hle_top : tagStart ρT (q + 1) ≤ tagStart ρT (n + 1) := hts_mono (by omega)
      rw [hts_succ, hts_top] at hle_top
      omega
    have he_p : ρT.reverse.getD (tagStart ρT q + t) (i, 0) = (tagBlk ρT q).getD t (i, 0) := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        reverse_getElem?_tagBlk ρT x n hlast hpw hle hdl hqn ht_lt]
    have he_p1 : ρT.reverse.getD (tagStart ρT q + t + 1) (i, 0) =
        (tagBlk ρT q).getD (t + 1) (i, 0) := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, Nat.add_assoc,
        reverse_getElem?_tagBlk ρT x n hlast hpw hle hdl hqn ht1_lt]
    have htag0 : ((tagBlk ρT q).getD t (i, 0)).2 = q + 1 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht_lt, Option.getD_some]
      exact tagBlk_snd ρT q (List.getElem_mem ht_lt)
    have htag1 : ((tagBlk ρT q).getD (t + 1) (i, 0)).2 = q + 1 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht1_lt, Option.getD_some]
      exact tagBlk_snd ρT q (List.getElem_mem ht1_lt)
    exact ⟨by omega, hp1_lt, by rw [he_p, he_p1, htag0, htag1], by rwa [he_p]⟩

/-- The tag-block interior slices are pairwise disjoint. -/
private lemma retPos_slices_disjoint (ρT : List (V × ℕ)) (x i : V) (n : ℕ)
    (hlast : ρT.getLast? = some (x, 0))
    (hpw : (ρT.map Prod.snd).Pairwise (· ≥ ·))
    (hdl : ∀ e ∈ ρT.dropLast, 1 ≤ e.2) :
    Set.PairwiseDisjoint (↑(range (n + 1)) : Set ℕ) (fun q =>
      ((range ((tagBlk ρT q).length - 1)).filter
        (fun t => ((tagBlk ρT q).getD t (i, 0)).1 ≠ i)).image (fun t => tagStart ρT q + t)) := by
  intro q₁ _ q₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hp1 hp2
  obtain ⟨t₁, ⟨ht₁, -⟩, rfl⟩ := hp1
  obtain ⟨t₂, ⟨ht₂, -⟩, heq⟩ := hp2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := tagStart_mono ρT x hlast hpw hdl (Nat.succ_le_of_lt hlt)
    rw [tagStart_succ ρT x hlast hpw hdl] at h1
    omega
  · have h1 := tagStart_mono ρT x hlast hpw hdl (Nat.succ_le_of_lt hgt)
    rw [tagStart_succ ρT x hlast hpw hdl] at h1
    omega

end stack

/-! ## §3. Cutting `intW` on a piece and applying `ArmRemoveStmt` -/

section cut_piece

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma dropLast_append_triple {α : Type*} (a b c : List α) (hb : b ≠ []) :
    (a ++ b ++ c).dropLast =
      if c = [] then a ++ b.dropLast else a ++ b ++ c.dropLast := by
  split_ifs with hc
  · subst hc
    rw [List.append_nil, List.dropLast_append_of_ne_nil hb]
  · exact List.dropLast_append_of_ne_nil hc

private lemma d_mul_occ_le_d {d : ℕ} (hd : 2 ≤ d) {b : V → ℝ}
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (R : Finset V) (v : V) :
    0 ≤ (d : ℝ) * SCGen.occf G b R v ∧ (d : ℝ) * SCGen.occf G b R v ≤ d := by
  obtain ⟨h0, h1⟩ := intW_sq_le_occ_bd (G := G) hd hb R v
  have hlc := lamc_pos hd
  have hle1 : lamc d / (1 + lamc d) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  exact ⟨mul_nonneg (Nat.cast_nonneg d) h0,
    (mul_le_mul_of_nonneg_left (h1.trans hle1) (Nat.cast_nonneg d)).trans (by rw [mul_one])⟩

/-- Upper bound on a list product when `L` is split off as `L.dropLast ++ [last]`. -/
private lemma prod_map_le_d_mul_dropLast {d : ℕ} (hd : 2 ≤ d) {b : V → ℝ}
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (L : List (Finset V × V)) :
    (L.map (fun e => (d : ℝ) * SCGen.occf G b e.1 e.2)).prod ≤
      (d : ℝ) * (L.dropLast.map (fun e => (d : ℝ) * SCGen.occf G b e.1 e.2)).prod := by
  by_cases hL : L = []
  · subst hL; simp; omega
  · have hsp := List.dropLast_append_getLast hL
    conv_lhs => rw [← hsp]
    rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, mul_comm]
    refine mul_le_mul_of_nonneg_right (d_mul_occ_le_d (G := G) hd hb _ _).2 ?_
    exact List.prod_nonneg fun y hy => by
      rw [List.mem_map] at hy
      obtain ⟨e, -, rfl⟩ := hy
      exact (d_mul_occ_le_d (G := G) hd hb e.1 e.2).1

/-- Cutting `intW G d (bDisc b κ.τ) Γ` into `Γ₁ ++ Γ₂ ++ Γ₃` and replacing every interior
non-`i` occupancy of `Γ₂` using `H_rem`. -/
private lemma cut_piece_intW_le {d C₁ D D' S : ℕ} {T : Finset V} {b : V → ℝ} {i : V} (hd : 2 ≤ d)
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) {C₂ : ℝ}
    (hrem : ∀ (κ : DescCfg V), κ.T ⊆ T → κ.b = b → 0 ≤ κ.τ → κ.τ ≤ 1 → SCGen.IsSlotOrder G κ.ord →
      ∀ (x₀ z : V) (Γ₁ : List (Finset V × V)) (q : Finset V × V) (Γ₂ : List (Finset V × V)),
        Γ₁ ++ q :: Γ₂ ∈ SCGen.opaths κ.ord κ.T x₀ z → Γ₁.length + 2 ≤ S →
        ArmRegular G (armPass G T d i S D D') (armR C₁ S) (x₀ :: (Γ₁ ++ [q]).map Prod.snd) →
        SCGen.occf G (bDisc b κ.τ) q.1 q.2 ≤
          Real.exp (C₂ / S) *
            SCGen.occf G (bDisc b κ.τ) (κ.T.erase ((x₀ :: Γ₁.map Prod.snd).getLast (by simp))) q.2)
    {κ : DescCfg V} (hκT : κ.T ⊆ T) (hκb : κ.b = b) (hκτ0 : 0 ≤ κ.τ) (hκτ1 : κ.τ ≤ 1)
    (hκord : SCGen.IsSlotOrder G κ.ord)
    {y y' u : V} {Γ : List (Finset V × V)} {c a : ℕ} {M : List V}
    (hΓop : Γ ∈ SCGen.opaths κ.ord κ.T y y')
    (hreg : ArmRegular G (armPass G T d i S D D') (armR C₁ S) (y :: Γ.map Prod.snd))
    (ha_pos : 0 < a) (hca : c + a ≤ Γ.length) (hΓS : Γ.length + 1 ≤ S)
    (huc : (y :: Γ.map Prod.snd)[c]? = some u)
    (hM_len : M.length = a)
    (hmid : ((Γ.drop c).take a).map Prod.snd = M) :
    intW G d (bDisc b κ.τ) Γ ≤
      (d : ℝ) ^ 3 *
      Real.exp (C₂ / S) ^ (((range (a - 1)).filter (fun t => M.getD t i ≠ i)).card) *
      ((d : ℝ)⁻¹) ^ a *
      (∏ t ∈ (range (a - 1)).filter (fun t => M.getD t i ≠ i),
        (d : ℝ) * SCGen.occf G (bDisc b κ.τ)
          (κ.T.erase ((u :: M).getD t i)) (M.getD t i)) *
      intW G d (bDisc b κ.τ) (Γ.take c) *
      intW G d (bDisc b κ.τ) (Γ.drop (c + a)) := by
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hbd : ∀ v, 0 ≤ bDisc b κ.τ v ∧ bDisc b κ.τ v ≤ lamc d := intW_sq_le_bDisc hb hκτ0
  have hocc0 : ∀ R v, 0 ≤ SCGen.occf G (bDisc b κ.τ) R v := fun R v =>
    (intW_sq_le_occ_bd (G := G) hd hbd R v).1
  set f : Finset V × V → ℝ := fun e => (d : ℝ) * SCGen.occf G (bDisc b κ.τ) e.1 e.2
  have hf_bd : ∀ e, 0 ≤ f e ∧ f e ≤ d := fun e => d_mul_occ_le_d (G := G) hd hbd e.1 e.2
  have hf_prod0 : ∀ L : List (Finset V × V), 0 ≤ (L.map f).prod := fun L =>
    List.prod_nonneg fun x hx => by
      obtain ⟨e, -, rfl⟩ := List.mem_map.1 hx; exact (hf_bd e).1
  set Γ₁ := Γ.take c
  set Γ₂ := (Γ.drop c).take a
  set Γ₃ := Γ.drop (c + a)
  have hΓ_eq : Γ = Γ₁ ++ Γ₂ ++ Γ₃ := by
    simp only [Γ₁, Γ₂, Γ₃, List.append_assoc, ← List.drop_drop, List.take_append_drop]
  have hlen1 : Γ₁.length = c := by simp [Γ₁]; omega
  have hlen2 : Γ₂.length = a := by simp [Γ₂]; omega
  have hlen3 : Γ₃.length = Γ.length - (c + a) := by simp [Γ₃]
  have hΓ2_ne : Γ₂ ≠ [] := by intro e; rw [e] at hlen2; simp at hlen2; omega
  have hpow : ((d : ℝ)⁻¹) ^ Γ.length =
      ((d : ℝ)⁻¹) ^ Γ₁.length * ((d : ℝ)⁻¹) ^ a * ((d : ℝ)⁻¹) ^ Γ₃.length := by
    rw [← pow_add, ← pow_add, hlen1, hlen3]; congr 1; omega
  have hdl_le : (Γ.dropLast.map f).prod ≤
      (d : ℝ) ^ 2 * (Γ₁.dropLast.map f).prod * (Γ₂.dropLast.map f).prod *
        (Γ₃.dropLast.map f).prod := by
    conv_lhs => rw [hΓ_eq]
    rw [dropLast_append_triple Γ₁ Γ₂ Γ₃ hΓ2_ne]
    split_ifs with h3
    · rw [h3, List.dropLast_nil, List.map_nil, List.prod_nil, mul_one,
        List.map_append, List.prod_append]
      have h1 := prod_map_le_d_mul_dropLast (G := G) hd hbd Γ₁
      have h2 : (d : ℝ) * (Γ₁.dropLast.map f).prod * (Γ₂.dropLast.map f).prod ≤
          (d : ℝ) ^ 2 * (Γ₁.dropLast.map f).prod * (Γ₂.dropLast.map f).prod := by
        have h01 := mul_nonneg (hf_prod0 Γ₁.dropLast) (hf_prod0 Γ₂.dropLast)
        have hdd : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
        calc (d : ℝ) * (Γ₁.dropLast.map f).prod * (Γ₂.dropLast.map f).prod
            = (d : ℝ) * ((Γ₁.dropLast.map f).prod * (Γ₂.dropLast.map f).prod) := by ring
          _ ≤ (d : ℝ) ^ 2 * ((Γ₁.dropLast.map f).prod * (Γ₂.dropLast.map f).prod) :=
              mul_le_mul_of_nonneg_right hdd h01
          _ = (d : ℝ) ^ 2 * (Γ₁.dropLast.map f).prod * (Γ₂.dropLast.map f).prod := by ring
      exact (mul_le_mul_of_nonneg_right h1 (hf_prod0 _)).trans h2
    · rw [List.map_append, List.prod_append, List.map_append, List.prod_append]
      have h1 := prod_map_le_d_mul_dropLast (G := G) hd hbd Γ₁
      have h2 := prod_map_le_d_mul_dropLast (G := G) hd hbd Γ₂
      calc (Γ₁.map f).prod * (Γ₂.map f).prod * (Γ₃.dropLast.map f).prod
          ≤ ((d : ℝ) * (Γ₁.dropLast.map f).prod) * ((d : ℝ) * (Γ₂.dropLast.map f).prod) *
              (Γ₃.dropLast.map f).prod :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul h1 h2 (hf_prod0 _) (mul_nonneg hd0 (hf_prod0 _))) (hf_prod0 _)
        _ = (d : ℝ) ^ 2 * (Γ₁.dropLast.map f).prod * (Γ₂.dropLast.map f).prod *
              (Γ₃.dropLast.map f).prod := by ring
  have hΓ2_dl_len : Γ₂.dropLast.length = a - 1 := by simp [hlen2]
  have hprod_idx : (Γ₂.dropLast.map f).prod =
      ∏ t ∈ range (a - 1), f (Γ₂.getD t (κ.T, i)) := by
    have hmap : ∀ (L : List (Finset V × V)),
        (L.map f).prod = ∏ t ∈ range L.length, f (L.getD t (κ.T, i)) := by
      intro L
      induction L with
      | nil => simp
      | cons e t ih =>
        rw [List.map_cons, List.prod_cons, ih, List.length_cons, Finset.prod_range_succ']
        simp [mul_comm]
    rw [hmap Γ₂.dropLast, hΓ2_dl_len]
    refine Finset.prod_congr rfl fun t ht => ?_
    have ht' : t < a - 1 := mem_range.1 ht
    have ht2 : t < Γ₂.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : t < Γ₂.dropLast.length),
      List.getElem_dropLast (by omega), List.getElem?_eq_getElem ht2]
  have hsplit_t : ∏ t ∈ range (a - 1), f (Γ₂.getD t (κ.T, i)) =
      (∏ t ∈ (range (a - 1)).filter (fun t => M.getD t i ≠ i), f (Γ₂.getD t (κ.T, i))) *
      (∏ t ∈ (range (a - 1)).filter (fun t => ¬ M.getD t i ≠ i), f (Γ₂.getD t (κ.T, i))) :=
    (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
  have hM_nd : M.Nodup := by
    rw [← hmid]
    have hnd_all := hreg.1
    rw [List.nodup_cons] at hnd_all
    rw [List.map_take, List.map_drop]
    exact hnd_all.2.drop.take
  have hbad_card : ((range (a - 1)).filter (fun t => ¬ M.getD t i ≠ i)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro t₁ ht₁ t₂ ht₂
    simp only [Finset.mem_filter, Finset.mem_range, not_not] at ht₁ ht₂
    have hlt1 : t₁ < M.length := by omega
    have hlt2 : t₂ < M.length := by omega
    have he1 : M[t₁]'hlt1 = i := by
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt1] using ht₁.2
    have he2 : M[t₂]'hlt2 = i := by
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt2] using ht₂.2
    exact (List.Nodup.getElem_inj_iff hM_nd).1 (he1.trans he2.symm)
  have hbad_le : ∏ t ∈ (range (a - 1)).filter (fun t => ¬ M.getD t i ≠ i),
      f (Γ₂.getD t (κ.T, i)) ≤ d := by
    calc _ ≤ ∏ _t ∈ (range (a - 1)).filter (fun t => ¬ M.getD t i ≠ i), (d : ℝ) :=
          Finset.prod_le_prod₀ (fun t _ => (hf_bd _).1) (fun t _ => (hf_bd _).2)
      _ = (d : ℝ) ^ ((range (a - 1)).filter (fun t => ¬ M.getD t i ≠ i)).card := by simp
      _ ≤ (d : ℝ) ^ 1 := pow_le_pow_right₀ hd1 hbad_card
      _ = d := pow_one _
  have hgood_t : ∀ t ∈ (range (a - 1)).filter (fun t => M.getD t i ≠ i),
      f (Γ₂.getD t (κ.T, i)) ≤
        Real.exp (C₂ / S) * ((d : ℝ) * SCGen.occf G (bDisc b κ.τ)
          (κ.T.erase ((u :: M).getD t i)) (M.getD t i)) := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_range] at ht
    have ht_lt : t < a := by omega
    have hct_lt : c + t < Γ.length := by omega
    set q := Γ[c + t]'hct_lt
    have hΓ2_t : Γ₂.getD t (κ.T, i) = q := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : t < Γ₂.length),
        Option.getD_some]
      simp [Γ₂, List.getElem_take, List.getElem_drop, q]
    have hq_snd : q.2 = M.getD t i := by
      rw [List.getD_eq_getElem?_getD, ← hmid, List.getElem?_map,
        List.getElem?_eq_getElem (by omega : t < Γ₂.length)]
      simp [Γ₂, List.getElem_take, List.getElem_drop, q]
    have hsplit_q : Γ.take (c + t) ++ q :: Γ.drop (c + t + 1) = Γ := by
      have h1 : q :: Γ.drop (c + t + 1) = Γ.drop (c + t) := List.cons_getElem_drop_succ (h := hct_lt)
      rw [h1, List.take_append_drop]
    have hreg_pre : ArmRegular G (armPass G T d i S D D') (armR C₁ S)
        (y :: (Γ.take (c + t) ++ [q]).map Prod.snd) := by
      have heq : y :: (Γ.take (c + t) ++ [q]).map Prod.snd =
          (y :: Γ.map Prod.snd).take (c + t + 2) := by
        have htake : Γ.take (c + t + 1) = Γ.take (c + t) ++ [q] :=
          List.take_succ_eq_append_getElem hct_lt
        rw [← htake]
        simp [List.take_succ_cons, List.map_take]
      rw [heq]
      exact armRegular_take hreg (c + t + 2)
    have hlen_pre : (Γ.take (c + t)).length + 2 ≤ S := by simp; omega
    have hpred_eq : (y :: (Γ.take (c + t)).map Prod.snd).getLast (by simp) = (u :: M).getD t i := by
      rw [getLast_cons_take_map y Prod.snd (c + t) Γ (by omega)]
      cases t with
      | zero =>
        simp only [Nat.add_zero, List.getD_cons_zero]
        exact Option.some.inj ((List.getElem?_eq_getElem (by simp; omega)).symm.trans huc)
      | succ t' =>
        have ht'_lt : t' < M.length := by omega
        change (y :: Γ.map Prod.snd)[c + (t' + 1)]'(by simp; omega) = M.getD t' i
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht'_lt, Option.getD_some]
        have hM_t' : M[t']'ht'_lt = (Γ[c + t']'(by omega)).2 := by
          have : M[t']? = some (Γ[c + t']'(by omega)).2 := by
            rw [← hmid, List.getElem?_map, List.getElem?_eq_getElem (by omega : t' < Γ₂.length)]
            simp [Γ₂, List.getElem_take, List.getElem_drop]
          exact Option.some.inj ((List.getElem?_eq_getElem ht'_lt).symm.trans this)
        rw [hM_t']
        have hidx : c + (t' + 1) = (c + t') + 1 := by omega
        simp [hidx]
    have hrm := hrem κ hκT hκb hκτ0 hκτ1 hκord y y' (Γ.take (c + t)) q (Γ.drop (c + t + 1))
      (hsplit_q.symm ▸ hΓop) hlen_pre hreg_pre
    rw [hpred_eq, hq_snd] at hrm
    rw [hΓ2_t]
    change (d : ℝ) * SCGen.occf G (bDisc b κ.τ) q.1 q.2 ≤ _
    rw [hq_snd]
    calc (d : ℝ) * SCGen.occf G (bDisc b κ.τ) q.1 (M.getD t i)
        ≤ (d : ℝ) * (Real.exp (C₂ / S) *
            SCGen.occf G (bDisc b κ.τ) (κ.T.erase ((u :: M).getD t i)) (M.getD t i)) :=
          mul_le_mul_of_nonneg_left hrm hd0
      _ = _ := by ring
  have hgood_prod : ∏ t ∈ (range (a - 1)).filter (fun t => M.getD t i ≠ i),
      f (Γ₂.getD t (κ.T, i)) ≤
      Real.exp (C₂ / S) ^ ((range (a - 1)).filter (fun t => M.getD t i ≠ i)).card *
      ∏ t ∈ (range (a - 1)).filter (fun t => M.getD t i ≠ i),
        (d : ℝ) * SCGen.occf G (bDisc b κ.τ)
          (κ.T.erase ((u :: M).getD t i)) (M.getD t i) := by
    calc _ ≤ ∏ t ∈ (range (a - 1)).filter (fun t => M.getD t i ≠ i),
            (Real.exp (C₂ / S) * ((d : ℝ) * SCGen.occf G (bDisc b κ.τ)
              (κ.T.erase ((u :: M).getD t i)) (M.getD t i))) :=
          Finset.prod_le_prod₀ (fun t _ => (hf_bd _).1) hgood_t
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const]
  have hgood_rhs0 : 0 ≤ Real.exp (C₂ / S) ^ ((range (a - 1)).filter (fun t => M.getD t i ≠ i)).card *
      ∏ t ∈ (range (a - 1)).filter (fun t => M.getD t i ≠ i),
        (d : ℝ) * SCGen.occf G (bDisc b κ.τ) (κ.T.erase ((u :: M).getD t i)) (M.getD t i) :=
    mul_nonneg (pow_nonneg (Real.exp_pos _).le _)
      (Finset.prod_nonneg fun t _ => mul_nonneg hd0 (hocc0 _ _))
  have hΓ2_dl_le : (Γ₂.dropLast.map f).prod ≤
      (d : ℝ) * Real.exp (C₂ / S) ^ ((range (a - 1)).filter (fun t => M.getD t i ≠ i)).card *
      ∏ t ∈ (range (a - 1)).filter (fun t => M.getD t i ≠ i),
        (d : ℝ) * SCGen.occf G (bDisc b κ.τ)
          (κ.T.erase ((u :: M).getD t i)) (M.getD t i) := by
    rw [hprod_idx, hsplit_t]
    have h02 : 0 ≤ ∏ t ∈ (range (a - 1)).filter (fun t => ¬ M.getD t i ≠ i),
        f (Γ₂.getD t (κ.T, i)) := Finset.prod_nonneg fun t _ => (hf_bd _).1
    calc _ ≤ (Real.exp (C₂ / S) ^ ((range (a - 1)).filter (fun t => M.getD t i ≠ i)).card *
            ∏ t ∈ (range (a - 1)).filter (fun t => M.getD t i ≠ i),
              (d : ℝ) * SCGen.occf G (bDisc b κ.τ)
                (κ.T.erase ((u :: M).getD t i)) (M.getD t i)) * (d : ℝ) :=
          mul_le_mul hgood_prod hbad_le h02 hgood_rhs0
      _ = _ := by ring
  have hfin_nonneg : 0 ≤ ((d : ℝ)⁻¹) ^ Γ₁.length * ((d : ℝ)⁻¹) ^ a * ((d : ℝ)⁻¹) ^ Γ₃.length := by
    positivity
  unfold intW
  rw [hpow]
  have hmul : (Γ.dropLast.map f).prod ≤
      (d : ℝ) ^ 3 *
        Real.exp (C₂ / S) ^ ((range (a - 1)).filter (fun t => M.getD t i ≠ i)).card *
        (∏ t ∈ (range (a - 1)).filter (fun t => M.getD t i ≠ i),
          (d : ℝ) * SCGen.occf G (bDisc b κ.τ)
            (κ.T.erase ((u :: M).getD t i)) (M.getD t i)) *
        (Γ₁.dropLast.map f).prod * (Γ₃.dropLast.map f).prod := by
    calc (Γ.dropLast.map f).prod
        ≤ (d : ℝ) ^ 2 * (Γ₁.dropLast.map f).prod * (Γ₂.dropLast.map f).prod *
            (Γ₃.dropLast.map f).prod := hdl_le
      _ ≤ (d : ℝ) ^ 2 * (Γ₁.dropLast.map f).prod *
            ((d : ℝ) * Real.exp (C₂ / S) ^ ((range (a - 1)).filter (fun t => M.getD t i ≠ i)).card *
              ∏ t ∈ (range (a - 1)).filter (fun t => M.getD t i ≠ i),
                (d : ℝ) * SCGen.occf G (bDisc b κ.τ)
                  (κ.T.erase ((u :: M).getD t i)) (M.getD t i)) *
            (Γ₃.dropLast.map f).prod :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hΓ2_dl_le (mul_nonneg (sq_nonneg _) (hf_prod0 _)))
            (hf_prod0 _)
      _ = _ := by ring
  calc ((d : ℝ)⁻¹) ^ Γ₁.length * ((d : ℝ)⁻¹) ^ a * ((d : ℝ)⁻¹) ^ Γ₃.length *
        (Γ.dropLast.map f).prod
      ≤ ((d : ℝ)⁻¹) ^ Γ₁.length * ((d : ℝ)⁻¹) ^ a * ((d : ℝ)⁻¹) ^ Γ₃.length *
        ((d : ℝ) ^ 3 *
          Real.exp (C₂ / S) ^ ((range (a - 1)).filter (fun t => M.getD t i ≠ i)).card *
          (∏ t ∈ (range (a - 1)).filter (fun t => M.getD t i ≠ i),
            (d : ℝ) * SCGen.occf G (bDisc b κ.τ)
              (κ.T.erase ((u :: M).getD t i)) (M.getD t i)) *
          (Γ₁.dropLast.map f).prod * (Γ₃.dropLast.map f).prod) :=
        mul_le_mul_of_nonneg_left hmul hfin_nonneg
    _ = _ := by ring

end cut_piece

/-! ## §4. List-filter sum helpers, `armPaths` metadata, and `armSumK` step expansion -/

section list_helpers

private lemma list_filter_map_sum_le_of_imp {α : Type*} (L : List α) (P Q : α → Prop)
    [DecidablePred P] [DecidablePred Q] (f : α → ℝ) (hf : ∀ a ∈ L, 0 ≤ f a)
    (himp : ∀ a ∈ L, P a → Q a) :
    ((L.filter (fun a => decide (P a))).map f).sum ≤
      ((L.filter (fun a => decide (Q a))).map f).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ih' := ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))
      (fun x hx => himp x (List.mem_cons_of_mem _ hx))
    simp only [List.filter_cons]
    by_cases hP : P a
    · have hQ : Q a := himp a List.mem_cons_self hP
      simp only [hP, hQ, decide_true, ↓reduceIte, List.map_cons, List.sum_cons]
      linarith
    · by_cases hQ : Q a
      · simp only [hP, hQ, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
          List.map_cons, List.sum_cons]
        linarith [hf a List.mem_cons_self]
      · simp only [hP, hQ, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact ih'

private lemma list_filter_map_sum_le_of_le {α : Type*} (L : List α) (P : α → Prop)
    [DecidablePred P] (f g : α → ℝ) (hle : ∀ a ∈ L, P a → f a ≤ g a) :
    ((L.filter (fun a => decide (P a))).map f).sum ≤
      ((L.filter (fun a => decide (P a))).map g).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ih' := ih (fun x hx => hle x (List.mem_cons_of_mem _ hx))
    simp only [List.filter_cons]
    by_cases hP : P a
    · simp only [hP, decide_true, ↓reduceIte, List.map_cons, List.sum_cons]
      exact add_le_add (hle a List.mem_cons_self hP) ih'
    · simp only [hP, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ih'

private lemma list_filter_exists_range_sum_le {α : Type*} (L : List α) (N : ℕ)
    (Q : ℕ → α → Prop) [∀ c, DecidablePred (Q c)] (f : α → ℝ) (hf : ∀ a ∈ L, 0 ≤ f a) :
    ((L.filter (fun a => decide (∃ c < N, Q c a))).map f).sum ≤
      ∑ c ∈ range N, ((L.filter (fun a => decide (Q c a))).map f).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ih' := ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))
    have hsplit : ∀ c, (((a :: L).filter (fun x => decide (Q c x))).map f).sum =
        (if Q c a then f a else 0) + ((L.filter (fun x => decide (Q c x))).map f).sum := by
      intro c; by_cases h : Q c a <;> simp [h]
    simp_rw [hsplit, Finset.sum_add_distrib]
    by_cases hE : ∃ c < N, Q c a
    · simp only [List.filter_cons, hE, decide_true, ↓reduceIte, List.map_cons, List.sum_cons]
      obtain ⟨c₀, hc₀, hQ₀⟩ := hE
      have hfa : f a ≤ ∑ c ∈ range N, if Q c a then f a else 0 := by
        have h1 := single_le_sum (f := fun c => if Q c a then f a else 0)
          (fun c _ => by split_ifs; exact hf a List.mem_cons_self; exact le_rfl)
          (mem_range.2 hc₀)
        simpa [hQ₀] using h1
      linarith
    · simp only [List.filter_cons, hE, decide_false, Bool.false_eq_true, ↓reduceIte]
      have h0 : 0 ≤ ∑ c ∈ range N, if Q c a then f a else 0 :=
        sum_nonneg fun c _ => by split_ifs; exact hf a List.mem_cons_self; exact le_rfl
      linarith

private lemma armPaths_length {V : Type} [Fintype V] [DecidableEq V] :
    ∀ (L : List (DescCfg V × ℕ)) (y z : V) (ps : List (List (Finset V × V))),
      ps ∈ armPaths L y z → ps.length = L.length
  | [], y, z, ps, hps => by
    simp only [armPaths] at hps
    split_ifs at hps with h
    · simp only [List.mem_singleton] at hps; subst hps; rfl
    · simp at hps
  | q :: L, y, z, ps, hps => by
    simp only [armPaths] at hps
    split_ifs at hps with hy
    · rw [List.mem_flatMap] at hps; obtain ⟨y', -, hps⟩ := hps
      rw [List.mem_flatMap] at hps; obtain ⟨Γ, -, hps⟩ := hps
      rw [List.mem_map] at hps; obtain ⟨ps', hps', rfl⟩ := hps
      simp [armPaths_length L y' z ps' hps']
    · simp at hps

private lemma armPaths_getElem_length {V : Type} [Fintype V] [DecidableEq V]
    (defq : DescCfg V × ℕ) :
    ∀ (L : List (DescCfg V × ℕ)) (y z : V) (ps : List (List (Finset V × V))),
      ps ∈ armPaths L y z → ∀ (t : ℕ) (ht : t < ps.length),
        (ps[t]'ht).length = (L.getD t defq).2
  | [], y, z, ps, hps, t, ht => by
    have h0 := armPaths_length [] y z ps hps
    simp at h0; subst h0; simp at ht
  | q :: L, y, z, ps, hps, t, ht => by
    simp only [armPaths] at hps
    split_ifs at hps with hy
    · rw [List.mem_flatMap] at hps; obtain ⟨y', -, hps⟩ := hps
      rw [List.mem_flatMap] at hps; obtain ⟨Γ, hΓ, hps⟩ := hps
      rw [List.mem_map] at hps; obtain ⟨ps', hps', rfl⟩ := hps
      cases t with
      | zero => simpa using (List.mem_filter.1 hΓ).2
      | succ t' => exact armPaths_getElem_length defq L y' z ps' hps' t' (by simpa using ht)
    · simp at hps

private lemma armPieces_getElem_mem {V : Type} :
    ∀ (ps : List (List (Finset V × V))) (y : V) (q : ℕ) (hq : q < ps.length),
      (armEnd y (ps.take q) :: (ps[q]'hq).map Prod.snd) ∈ armPieces y ps
  | [], _, _, hq => by simp at hq
  | Γ :: ps', y, 0, _ => List.mem_cons_self
  | Γ :: ps', y, q + 1, hq =>
    List.mem_cons_of_mem _ (armPieces_getElem_mem ps' (pieceEnd y Γ) q (by simpa using hq))

open Classical in
private lemma armSumK_mono {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (P Q : List (List (Finset V × V)) → Prop)
    (L : List (DescCfg V × ℕ)) (x z : V)
    (h0 : ∀ ps ∈ armPaths L x z, 0 ≤ armWt G d L ps)
    (himp : ∀ ps ∈ armPaths L x z, P ps → Q ps) :
    armSumK G d P L x z ≤ armSumK G d Q L x z := by
  unfold armSumK
  exact list_filter_map_sum_le_of_imp _ P Q (armWt G d L) h0 himp

open Classical in
/-- One-step expansion of `armSumK` for a local-per-piece predicate `P₀ Γ ∧ P' (pieceEnd y Γ) ps'`. -/
private lemma armSumK_cons_local {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (q : DescCfg V × ℕ) (L : List (DescCfg V × ℕ))
    (hord : SCGen.IsSlotOrder G q.1.ord)
    (P₀ : List (Finset V × V) → Prop) (P' : V → List (List (Finset V × V)) → Prop)
    (y z : V) :
    armSumK G d (fun ps => match ps with | [] => False | Γ :: ps' => P₀ Γ ∧ P' (pieceEnd y Γ) ps')
      (q :: L) y z =
    if y ∈ q.1.T then
      ∑ y' : V, (((SCGen.opaths q.1.ord q.1.T y y').filter (fun Γ =>
        decide (Γ.length = q.2 ∧ P₀ Γ))).map (fun Γ =>
          intW G d (bDisc q.1.b q.1.τ) Γ * armSumK G d (P' y') L y' z)).sum
    else 0 := by
  conv_lhs => unfold armSumK armPaths
  by_cases hy : y ∈ q.1.T
  · rw [if_pos hy, if_pos hy]
    rw [List.filter_flatMap, rdn_term_sum_flatMap, Finset.sum_map_toList]
    refine sum_congr rfl fun y' _ => ?_
    rw [List.filter_flatMap, rdn_term_sum_flatMap]
    have hstep : ∀ Γ ∈ (SCGen.opaths q.1.ord q.1.T y y').filter (fun Γ => decide (Γ.length = q.2)),
        ((((armPaths L y' z).map (fun ps => Γ :: ps)).filter
          (fun ps => decide (match ps with | [] => False | Γ' :: ps' => P₀ Γ' ∧ P' (pieceEnd y Γ') ps'))).map
            (armWt G d (q :: L))).sum =
        if P₀ Γ then intW G d (bDisc q.1.b q.1.τ) Γ * armSumK G d (P' y') L y' z else 0 := by
      intro Γ hΓ
      have hΓop : Γ ∈ SCGen.opaths q.1.ord q.1.T y y' := (List.mem_filter.1 hΓ).1
      have hend : pieceEnd y Γ = y' := pieceEnd_of_opathsN (G := G) hord hΓop
      rw [List.filter_map, List.map_map]
      simp only [Function.comp_def, armWt]
      by_cases hP0 : P₀ Γ
      · rw [if_pos hP0, List.sum_map_mul_left]
        unfold armSumK
        congr 1; congr 1; congr 1
        exact List.filter_congr fun ps _ => by simp [hP0, hend]
      · rw [if_neg hP0]
        rw [List.filter_eq_nil_iff.2 (fun ps _ => by simp [hP0]), List.map_nil, List.sum_nil]
    rw [List.map_congr_left hstep]
    clear hstep
    set g : List (Finset V × V) → ℝ :=
      fun Γ => intW G d (bDisc q.1.b q.1.τ) Γ * armSumK G d (P' y') L y' z
    change (((SCGen.opaths q.1.ord q.1.T y y').filter (fun Γ => decide (Γ.length = q.2))).map
        (fun Γ => if P₀ Γ then g Γ else 0)).sum =
      (((SCGen.opaths q.1.ord q.1.T y y').filter (fun Γ => decide (Γ.length = q.2 ∧ P₀ Γ))).map g).sum
    generalize SCGen.opaths q.1.ord q.1.T y y' = ops
    induction ops with
    | nil => simp
    | cons Γ ops ih =>
      simp only [List.filter_cons]
      by_cases hl : Γ.length = q.2 <;> by_cases hP : P₀ Γ <;>
        simp only [hl, hP, and_self, and_false, false_and, decide_true, decide_false,
          Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, zero_add, ih]
  · rw [if_neg hy, if_neg hy]; simp

end list_helpers

/-! ## §5. Matching `presY` with per-block one-predecessor occupancies and assembling `arm_closed` -/

/-- `presY d (rdM G T b δ j) (retList 1 i ρT) (retKt σ k i ρT) r ≥ 0`. -/
private lemma presY_retList_nonneg {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (T : Finset V) (b : V → ℝ) (hb : ∀ v, 0 ≤ b v) {δ : ℝ} (hδ : 0 ≤ δ)
    (d j k : ℕ) (σ : List (ℕ × ℕ)) (i : V) (ρT : List (V × ℕ)) (r : List (Finset V)) :
    0 ≤ presY d (rdM G T b δ j) (retList 1 i ρT) (retKt σ k i ρT) r := by
  have hM := rdM_valid (G := G) (T := T) hb hδ j
  unfold presY
  refine Finset.prod_nonneg fun n _ => ?_
  rw [show (retList 1 i ρT).ex n = 1 from rfl, pow_one]
  refine mul_nonneg (Nat.cast_nonneg d) ?_
  unfold presOcc SCGen.occf
  have hact := SCClock.ClockData.actK_nonneg hM (min r.length (retKt σ k i ρT n))
  exact div_nonneg (sum_nonneg fun J _ => prod_nonneg fun v _ => hact v)
    (zero_le_one.trans (SCGen.one_le_Zf hact _))

/-- Matching `presY` of `retList 1 i ρT` with the product of per-block one-predecessor occupancies
in `armChain`. -/
private lemma presY_retList_eq_prod_blocks {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (b : V → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (d j k : ℕ) (σ : List (ℕ × ℕ)) (hσ : ShapeOK k σ)
    (r : List (Finset V)) (hr : r.length = k) (x i : V) (ρT : List (V × ℕ))
    (hlast : ρT.getLast? = some (x, 0))
    (hpw : (ρT.map Prod.snd).Pairwise (· ≥ ·))
    (hle : ∀ e ∈ ρT, e.2 ≤ σ.length + 1)
    (hdl : ∀ e ∈ ρT.dropLast, 1 ≤ e.2) :
    let L := armChain G T b δ j σ r 0
    presY d (rdM G T b δ j) (retList 1 i ρT) (retKt σ k i ρT) r =
      ∏ q ∈ range (σ.length + 1),
        let κ := (L.getD q (rdKappa G T b δ j (rdOrd G) r, 0)).1
        let M := (tagBlk ρT q).map Prod.fst
        let u := ((ρT.filter (fun e => decide (e.2 ≤ q))).head?.map Prod.fst).getD i
        ∏ t ∈ (range ((tagBlk ρT q).length - 1)).filter (fun t => M.getD t i ≠ i),
          (d : ℝ) * SCGen.occf G (bDisc b κ.τ) (κ.T.erase ((u :: M).getD t i)) (M.getD t i) := by
  let Mclk := rdM G T b δ j
  let L := armChain G T b δ j σ r 0
  let g : ℕ → ℝ := fun p =>
    let tag := (ρT.reverse.getD p (i, 0)).2
    let step := if 1 ≤ tag ∧ tag ≤ σ.length then (σ.getD (tag - 1) (0, 0)).1 else k
    let xp := (ρT.reverse.getD p (i, 0)).1
    let up := (ρT.reverse.getD (p - 1) (i, 0)).1
    (d : ℝ) * SCGen.occf G (Mclk.actK (min r.length step))
      ((Mclk.avail (SCClock.annSet (recPre r (min r.length step)))).erase up) xp
  have hY_eq : presY d Mclk (retList 1 i ρT) (retKt σ k i ρT) r =
      ∏ p ∈ (retPos i ρT).toFinset, g p := by
    have hnd : (retPos i ρT).Nodup := (List.nodup_range).filter _
    have hprod_list : ∀ (P : List ℕ), (∏ idx ∈ range P.length, g (P.getD idx 0)) = (P.map g).prod := by
      intro P
      induction P with
      | nil => simp
      | cons a P ih =>
        rw [List.length_cons, Finset.prod_range_succ', List.map_cons, List.prod_cons]
        change (∏ idx ∈ range P.length, g (P.getD idx 0)) * g a = g a * (P.map g).prod
        rw [ih, mul_comm]
    have h1 : presY d Mclk (retList 1 i ρT) (retKt σ k i ρT) r =
        ∏ idx ∈ range (retPos i ρT).length, g ((retPos i ρT).getD idx 0) := by
      unfold presY
      refine Finset.prod_congr rfl fun idx _ => ?_
      simp only [retList, retKt, presOcc, presK, g, Mclk, rdM, pow_one]
    rw [h1, hprod_list, List.prod_toFinset _ hnd]
  change presY d Mclk (retList 1 i ρT) (retKt σ k i ρT) r = _
  rw [hY_eq, retPos_toFinset_eq_biUnion ρT x i σ.length hlast hpw hle hdl,
    Finset.prod_biUnion (retPos_slices_disjoint ρT x i σ.length hlast hpw hdl)]
  refine Finset.prod_congr rfl fun q hq => ?_
  have hqn : q ≤ σ.length := Nat.lt_succ_iff.1 (mem_range.1 hq)
  have hflt_eq : (range ((tagBlk ρT q).length - 1)).filter
      (fun t => ((tagBlk ρT q).getD t (i, 0)).1 ≠ i) =
      (range ((tagBlk ρT q).length - 1)).filter
        (fun t => (((tagBlk ρT q).map Prod.fst).getD t i) ≠ i) := by
    refine Finset.filter_congr fun t ht => ?_
    have ht_lt : t < (tagBlk ρT q).length := by have := mem_range.1 ht; omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht_lt]
  rw [hflt_eq, Finset.prod_image (fun a _ b _ h => by omega)]
  refine Finset.prod_congr rfl fun t ht => ?_
  simp only [Finset.mem_filter, Finset.mem_range] at ht
  have ht_lt : t < (tagBlk ρT q).length := by omega
  set p := tagStart ρT q + t
  have hep : ρT.reverse.getD p (i, 0) = (tagBlk ρT q).getD t (i, 0) := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      reverse_getElem?_tagBlk ρT x σ.length hlast hpw hle hdl hqn ht_lt]
  have htag : (ρT.reverse.getD p (i, 0)).2 = q + 1 := by
    rw [hep, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht_lt, Option.getD_some]
    exact tagBlk_snd ρT q (List.getElem_mem ht_lt)
  have hxp : (ρT.reverse.getD p (i, 0)).1 = ((tagBlk ρT q).map Prod.fst).getD t i := by
    rw [hep, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem ht_lt]
    rfl
  have hup : (ρT.reverse.getD (p - 1) (i, 0)).1 =
      ((((ρT.filter (fun e => decide (e.2 ≤ q))).head?.map Prod.fst).getD i) ::
        (tagBlk ρT q).map Prod.fst).getD t i := by
    cases t with
    | zero =>
      simp only [p, Nat.add_zero, List.getD_cons_zero]
      obtain ⟨_, hhead⟩ := reverse_getElem?_tagStart_pred ρT x σ.length hlast hpw hle hdl hqn
      rw [List.getD_eq_getElem?_getD, hhead]
      cases (ρT.filter (fun e => decide (e.2 ≤ q))).head? <;> rfl
    | succ t' =>
      have ht'_lt : t' < (tagBlk ρT q).length := by omega
      have hp1 : tagStart ρT q + (t' + 1) - 1 = tagStart ρT q + t' := by omega
      change (ρT.reverse.getD (tagStart ρT q + (t' + 1) - 1) (i, 0)).1 =
        ((tagBlk ρT q).map Prod.fst).getD t' i
      rw [hp1, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        reverse_getElem?_tagBlk ρT x σ.length hlast hpw hle hdl hqn ht'_lt,
        List.getElem?_map, List.getElem?_eq_getElem ht'_lt]
      rfl
  let κ := (L.getD q (rdKappa G T b δ j (rdOrd G) r, 0)).1
  let step := if 1 ≤ q + 1 ∧ q + 1 ≤ σ.length then (σ.getD q (0, 0)).1 else k
  have hκ_eq :
      κ.T = Mclk.avail (SCClock.annSet (recPre r (min r.length step))) ∧
      κ.τ = SCClock.gridT Mclk.ε (min r.length step) := by
    by_cases hql : q < σ.length
    · have hcond : 1 ≤ q + 1 ∧ q + 1 ≤ σ.length := ⟨by omega, by omega⟩
      have hsq : (σ.getD q (0, 0)).1 = (σ[q]'hql).1 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hql]; rfl
      have hsq_lt : (σ[q]'hql).1 < k := hσ.1 _ (List.getElem_mem hql)
      have hmin : min r.length step = (σ[q]'hql).1 := by
        simp only [step, if_pos hcond, hsq]; omega
      have hLq : L.getD q (rdKappa G T b δ j (rdOrd G) r, 0) =
          (rdnLKap G T b δ j r (σ[q]'hql).1, (σ[q]'hql).2) := by
        rw [List.getD_eq_getElem?_getD]
        change (rdnLCh G T b δ j r σ ++ [(rdKappa G T b δ j (rdOrd G) r, 0)])[q]?.getD _ = _
        rw [List.getElem?_append_left (by simp [rdnLCh]; omega)]
        simp [rdnLCh, hql]
      have hlen_rec : (recPre r (σ[q]'hql).1).length = (σ[q]'hql).1 := by
        unfold recPre; rw [List.length_drop]; omega
      rw [hmin]
      change (L.getD q (rdKappa G T b δ j (rdOrd G) r, 0)).1.T = _ ∧
        (L.getD q (rdKappa G T b δ j (rdOrd G) r, 0)).1.τ = _
      rw [hLq]
      simp only [rdnLKap, rdKappa, recPre, Mclk]
      exact ⟨trivial, congrArg (SCClock.gridT (rdM G T b δ j).ε) hlen_rec⟩
    · have hqe : q = σ.length := by omega
      subst hqe
      have hcond : ¬ (1 ≤ σ.length + 1 ∧ σ.length + 1 ≤ σ.length) := by omega
      have hmin : min r.length step = k := by simp only [step, if_neg hcond]; omega
      have hLq : L.getD σ.length (rdKappa G T b δ j (rdOrd G) r, 0) =
          (rdKappa G T b δ j (rdOrd G) r, 0) := by
        rw [List.getD_eq_getElem?_getD]
        change (rdnLCh G T b δ j r σ ++ [(rdKappa G T b δ j (rdOrd G) r, 0)])[σ.length]?.getD _ = _
        have hlen_pre : (rdnLCh G T b δ j r σ).length = σ.length := by simp [rdnLCh]
        rw [List.getElem?_append_right (le_of_eq hlen_pre), hlen_pre, Nat.sub_self]
        rfl
      rw [hmin]
      change (L.getD σ.length (rdKappa G T b δ j (rdOrd G) r, 0)).1.T = _ ∧
        (L.getD σ.length (rdKappa G T b δ j (rdOrd G) r, 0)).1.τ = _
      rw [hLq]
      simp only [rdKappa, recPre, Mclk, hr, Nat.sub_self, List.drop_zero]
      exact ⟨trivial, trivial⟩
  simp only [g, htag, Nat.add_sub_cancel, hxp, hup]
  change (d : ℝ) * SCGen.occf G (Mclk.actK (min r.length step))
      ((Mclk.avail (SCClock.annSet (recPre r (min r.length step)))).erase _) _ =
    (d : ℝ) * SCGen.occf G (bDisc b κ.τ) (κ.T.erase _) _
  rw [← hκ_eq.1]
  congr 1
  refine rd_occf_congr G (fun v hv => ?_) _
  have hvT : v ∈ T := by
    have hv1 : v ∈ κ.T := mem_of_mem_erase hv
    rw [hκ_eq.1] at hv1
    exact (SCClock.ClockData.mem_avail.1 hv1).1
  rw [hκ_eq.2]
  exact rd_actK_eq (G := G) (T := T) (b := b) hδ j _ hvT

/-- The `q`-th piece configuration of `armChain G T b δ j σ r m` is independent of `m`. -/
private lemma armChain_fst_eq {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (T : Finset V) (b : V → ℝ) (δ : ℝ) (j : ℕ)
    (σ : List (ℕ × ℕ)) (r : List (Finset V)) (m : ℕ) (q : ℕ) :
    ((armChain G T b δ j σ r m).getD q (rdKappa G T b δ j (rdOrd G) r, 0)).1 =
    ((armChain G T b δ j σ r 0).getD q (rdKappa G T b δ j (rdOrd G) r, 0)).1 := by
  have hlen : (rdnLCh G T b δ j r σ).length = σ.length := by simp [rdnLCh]
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  unfold armChain
  by_cases hq : q < σ.length
  · rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
  · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
    cases h : q - (rdnLCh G T b δ j r σ).length with
    | zero => simp
    | succ k => simp

/-- Core instance-level bound of `[ARM-CLOSED]` once a witness `ps₀` realizes `ρT`. -/
private lemma arm_closed_instance {d C₁ D D' : ℕ} (hd : 2 ≤ d)
    {cI CI C₂ : ℝ} (hcI : 0 < cI) (hCI : 0 ≤ CI) (hC₂ : 0 ≤ C₂)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d + 1)
    {T : Finset V} {b : V → ℝ} (hadm : SibAdm d T (rootsOf G T) b)
    (hI : ∀ (κ : DescCfg V) (x : V), κ.Valid G d x → ∀ (l : ℕ) (f : V → ℝ),
      (∑ z, intRow G d κ x l z * f z) ^ 2 ≤
        CI * Real.exp (-(cI * min κ.τ 1 * l)) * ∑ z, Walks.greenLen G d l x z * f z ^ 2)
    {i : V} {j k : ℕ} (hkj : k ≤ j + 1) {σ : List (ℕ × ℕ)} (hσ : ShapeOK k σ)
    {m S : ℕ} (hSm : armLen σ m ≤ S)
    (hrem : ∀ (κ : DescCfg V), κ.T ⊆ T → κ.b = b → 0 ≤ κ.τ → κ.τ ≤ 1 → SCGen.IsSlotOrder G κ.ord →
      ∀ (x₀ z : V) (Γ₁ : List (Finset V × V)) (q : Finset V × V) (Γ₂ : List (Finset V × V)),
        Γ₁ ++ q :: Γ₂ ∈ SCGen.opaths κ.ord κ.T x₀ z → Γ₁.length + 2 ≤ S →
        ArmRegular G (armPass G T d i S D D') (armR C₁ S) (x₀ :: (Γ₁ ++ [q]).map Prod.snd) →
        SCGen.occf G (bDisc b κ.τ) q.1 q.2 ≤
          Real.exp (C₂ / S) *
            SCGen.occf G (bDisc b κ.τ) (κ.T.erase ((x₀ :: Γ₁.map Prod.snd).getLast (by simp))) q.2)
    {r : List (Finset V)} (hr : r ∈ (rdM G T b δ j).recs k)
    {x z : V} {ρT : List (V × ℕ)}
    {ps₀ : List (List (Finset V × V))}
    (hps₀_mem : ps₀ ∈ armPaths (armChain G T b δ j σ r m) x z)
    (hps₀_good : ArmGood G (armPass G T d i S D D') (armR C₁ S) x ps₀)
    (hps₀_red : armRedT x ps₀ = ρT) :
    armSumK G d (fun ps => ArmGood G (armPass G T d i S D D') (armR C₁ S) x ps ∧
        armRedT x ps = ρT) (armChain G T b δ j σ r m) x z ≤
      armFac (Real.exp C₂ * (d : ℝ) ^ 3 * (max 1 (Real.sqrt (2 * CI))) ^ 2) 1 σ *
        Real.exp (-(cI / 2 * SCClock.gridT (epsJ δ (j + 1)) k * ((m : ℝ) - (retMain σ ρT : ℝ)))) *
        ((d : ℝ)⁻¹) ^ (ρT.length - 1) *
        presY d (rdM G T b δ j) (retList 1 i ρT) (retKt σ k i ρT) r := by
  classical
  set K : ℝ := max 1 (Real.sqrt (2 * CI))
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  have hKge : Real.sqrt (2 * CI) ≤ K := le_max_right _ _
  set C : ℝ := Real.exp C₂ * (d : ℝ) ^ 3 * K ^ 2
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  set Mclk := rdM G T b δ j
  set L := armChain G T b δ j σ r m
  set pass := armPass G T d i S D D'
  set R := armR C₁ S
  have hrl : r.length = k := SCClock.ClockData.length_of_mem_recs hr
  have hL_len : L.length = σ.length + 1 := by simp [L, armChain, rdnLCh]
  have hps₀_len : ps₀.length = σ.length + 1 := (armPaths_length L x z ps₀ hps₀_mem).trans hL_len
  have hspec₀ := armRedTFrom_spec ps₀ 0 x x [(x, 0)] rfl rfl (by simp) (by simp) (by simp)
    (fun p hp => (hps₀_good.1 p hp).1)
  rw [← armRedT_eq_from, hps₀_red, Nat.zero_add] at hspec₀
  obtain ⟨hρ_last, hρ_pw, hρ_le', hρ_dl, -, hρ_pieces₀⟩ := hspec₀
  have hρ_le : ∀ e ∈ ρT, e.2 ≤ σ.length + 1 := fun e he => hps₀_len ▸ hρ_le' e he
  let defq : DescCfg V × ℕ := (rdKappa G T b δ j (rdOrd G) r, 0)
  let κOf : ℕ → DescCfg V := fun q => (L.getD q defq).1
  let lOf : ℕ → ℕ := fun q => (L.getD q defq).2
  let aOf : ℕ → ℕ := fun q => (tagBlk ρT q).length
  let MOf : ℕ → List V := fun q => (tagBlk ρT q).map Prod.fst
  let uOf : ℕ → V := fun q => ((ρT.filter (fun e => decide (e.2 ≤ q))).head?.map Prod.fst).getD i
  let cntOf : ℕ → ℕ := fun q => ((range (aOf q - 1)).filter (fun t => (MOf q).getD t i ≠ i)).card
  let Pret : ℕ → ℝ := fun q =>
    ((d : ℝ)⁻¹) ^ (aOf q) *
      ∏ t ∈ (range (aOf q - 1)).filter (fun t => (MOf q).getD t i ≠ i),
        (d : ℝ) * SCGen.occf G (bDisc b (κOf q).τ)
          ((κOf q).T.erase ((uOf q :: MOf q).getD t i)) ((MOf q).getD t i)
  have hPret0 : ∀ q, 0 ≤ Pret q := fun q => by
    have hbd : ∀ v, 0 ≤ bDisc b (κOf q).τ v := fun v =>
      mul_nonneg (hadm.1 v).1 (Real.exp_pos _).le
    refine mul_nonneg (by positivity) (Finset.prod_nonneg fun t _ => mul_nonneg (Nat.cast_nonneg d) ?_)
    unfold SCGen.occf
    exact div_nonneg (sum_nonneg fun J _ => prod_nonneg fun v _ => hbd v)
      (zero_le_one.trans (SCGen.one_le_Zf hbd _))
  have ha_le_l : ∀ t < σ.length + 1, aOf t ≤ lOf t := by
    intro t ht
    obtain ⟨c_t, hct1, -, -⟩ := hρ_pieces₀ t (by omega)
    simp only [Nat.zero_add] at hct1
    have hl_t : (ps₀[t]'(by omega)).length = lOf t :=
      armPaths_getElem_length defq L x z ps₀ hps₀_mem t (by omega)
    have ha_t : aOf t = (ρT.filter (fun e => decide (e.2 = t + 1))).length := by simp [aOf, tagBlk]
    rw [ha_t]; omega
  have hκ_props : ∀ q ≤ σ.length,
      (κOf q).T ⊆ T ∧ (κOf q).b = b ∧ 0 ≤ (κOf q).τ ∧ (κOf q).τ ≤ 1 ∧
      SCGen.IsSlotOrder G (κOf q).ord ∧ lOf q + 1 ≤ S := by
    intro q hq
    have hlen_pre : (rdnLCh G T b δ j r σ).length = σ.length := by simp [rdnLCh]
    by_cases hlt : q < σ.length
    · have hLq : L.getD q defq = (rdnLKap G T b δ j r (σ[q]'hlt).1, (σ[q]'hlt).2) := by
        rw [List.getD_eq_getElem?_getD]
        change (rdnLCh G T b δ j r σ ++ [(rdKappa G T b δ j (rdOrd G) r, m)])[q]?.getD defq = _
        rw [List.getElem?_append_left (by omega)]
        simp [rdnLCh, hlt]
      have hsq_lt : (σ[q]'hlt).1 < k := hσ.1 _ (List.getElem_mem hlt)
      have hlen_drop : (r.drop (r.length - (σ[q]'hlt).1)).length = (σ[q]'hlt).1 := by
        rw [List.length_drop]; omega
      have hle_sum : (σ[q]'hlt).2 ≤ (σ.map Prod.snd).sum :=
        List.le_sum_of_mem (List.mem_map_of_mem (List.getElem_mem hlt))
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro v hv
        dsimp only [κOf] at hv; rw [hLq] at hv
        exact (SCClock.ClockData.mem_avail.1 hv).1
      · dsimp only [κOf]; rw [hLq]; rfl
      · dsimp only [κOf]; rw [hLq]
        exact rd_gridT_nonneg hδ0.le j _
      · dsimp only [κOf]; rw [hLq]
        simp only [rdnLKap, rdKappa, hlen_drop]
        exact (rd_gridT_le hδ0.le j _ (by omega)).trans hδ1
      · dsimp only [κOf]; rw [hLq]; exact rdOrd_isSlotOrder G
      · dsimp only [lOf]; rw [hLq]; unfold armLen at hSm; omega
    · have hqe : q = σ.length := by omega
      subst hqe
      have hLq : L.getD σ.length defq = (rdKappa G T b δ j (rdOrd G) r, m) := by
        rw [List.getD_eq_getElem?_getD]
        change (rdnLCh G T b δ j r σ ++ [(rdKappa G T b δ j (rdOrd G) r, m)])[σ.length]?.getD defq = _
        rw [List.getElem?_append_right (le_of_eq hlen_pre), hlen_pre, Nat.sub_self]
        rfl
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro v hv
        dsimp only [κOf] at hv; rw [hLq] at hv
        exact (SCClock.ClockData.mem_avail.1 hv).1
      · dsimp only [κOf]; rw [hLq]; rfl
      · dsimp only [κOf]; rw [hLq]
        exact rd_gridT_nonneg hδ0.le j _
      · dsimp only [κOf]; rw [hLq]
        simp only [rdKappa, hrl]
        exact (rd_gridT_le hδ0.le j k hkj).trans hδ1
      · dsimp only [κOf]; rw [hLq]; exact rdOrd_isSlotOrder G
      · dsimp only [lOf]; rw [hLq]; unfold armLen at hSm; omega
  have hκ_main_τ : (κOf σ.length).τ = SCClock.gridT (epsJ δ (j + 1)) k := by
    have hlen_pre : (rdnLCh G T b δ j r σ).length = σ.length := by simp [rdnLCh]
    have hLq : L.getD σ.length defq = (rdKappa G T b δ j (rdOrd G) r, m) := by
      rw [List.getD_eq_getElem?_getD]
      change (rdnLCh G T b δ j r σ ++ [(rdKappa G T b δ j (rdOrd G) r, m)])[σ.length]?.getD defq = _
      rw [List.getElem?_append_right (le_of_eq hlen_pre), hlen_pre, Nat.sub_self]
      rfl
    dsimp only [κOf]; rw [hLq]; simp [rdKappa, hrl, rdM]
  have hl_main : lOf σ.length = m := by
    have hlen_pre : (rdnLCh G T b δ j r σ).length = σ.length := by simp [rdnLCh]
    change (L.getD σ.length defq).2 = m
    rw [List.getD_eq_getElem?_getD]
    change ((rdnLCh G T b δ j r σ ++ [(rdKappa G T b δ j (rdOrd G) r, m)])[σ.length]?.getD defq).2 = m
    rw [List.getElem?_append_right (le_of_eq hlen_pre), hlen_pre, Nat.sub_self]
    rfl
  have hl_pre : ∀ q (hq : q < σ.length), lOf q = (σ[q]'hq).2 := by
    intro q hq
    have hlen_pre : (rdnLCh G T b δ j r σ).length = σ.length := by simp [rdnLCh]
    change (L.getD q defq).2 = (σ[q]'hq).2
    rw [List.getD_eq_getElem?_getD]
    change ((rdnLCh G T b δ j r σ ++ [(rdKappa G T b δ j (rdOrd G) r, m)])[q]?.getD defq).2 = _
    rw [List.getElem?_append_left (by omega)]
    simp [rdnLCh, hq]
  -- Local per-piece predicate
  let GoodPiece : ℕ → V → List (Finset V × V) → Prop := fun q y Γ =>
    ArmRegular G pass R (y :: Γ.map Prod.snd) ∧
    (0 < aOf q →
      if q < σ.length then
        ∃ c < lOf q + 1, c + aOf q ≤ lOf q ∧
          (y :: Γ.map Prod.snd)[c]? = some (uOf q) ∧
          ((Γ.drop c).take (aOf q)).map Prod.snd = MOf q
      else
        aOf q ≤ lOf q ∧
          (y :: Γ.map Prod.snd)[lOf q - aOf q]? = some (uOf q) ∧
          ((Γ.drop (lOf q - aOf q)).take (aOf q)).map Prod.snd = MOf q)
  let GoodChain : ℕ → V → List (List (Finset V × V)) → Prop := fun q y ps =>
    ∀ (t : ℕ) (ht : t < ps.length), GoodPiece (q + t) (armEnd y (ps.take t)) (ps[t]'ht)
  -- Step A: every good arm with `armRedT x ps = ρT` satisfies `GoodChain 0 x ps`
  have hgood_imp : ∀ ps ∈ armPaths L x z,
      ArmGood G pass R x ps ∧ armRedT x ps = ρT → GoodChain 0 x ps := by
    intro ps hps ⟨hG, hred⟩
    have hlen_ps : ps.length = σ.length + 1 := (armPaths_length L x z ps hps).trans hL_len
    have hspec := armRedTFrom_spec ps 0 x x [(x, 0)] rfl rfl (by simp) (by simp) (by simp)
      (fun p hp => (hG.1 p hp).1)
    rw [← armRedT_eq_from, hred, Nat.zero_add] at hspec
    intro t ht
    rw [Nat.zero_add]
    refine ⟨hG.1 _ (armPieces_getElem_mem ps x t ht), fun ha_pos => ?_⟩
    obtain ⟨c, hc1, hc_last, hc_info⟩ := hspec.2.2.2.2.2 t ht
    simp only [Nat.zero_add] at hc1 hc_last hc_info
    have ht_len : (ps[t]'ht).length = lOf t := armPaths_getElem_length defq L x z ps hps t ht
    have ha_eq : (ρT.filter (fun e => decide (e.2 = t + 1))).length = aOf t := by
      simp [aOf, tagBlk]
    rw [ha_eq] at hc1 hc_last hc_info
    rw [ht_len] at hc1 hc_last
    obtain ⟨huc_opt, hmid_eq⟩ := hc_info ha_pos
    have hhead_some : (ρT.filter (fun e => decide (e.2 ≤ t))).head?.map Prod.fst = some (uOf t) := by
      obtain ⟨hpos, hhd⟩ := reverse_getElem?_tagStart_pred ρT x σ.length hρ_last hρ_pw hρ_le hρ_dl
        (by omega : t ≤ σ.length)
      have hne_f : ρT.filter (fun e => decide (e.2 ≤ t)) ≠ [] := by
        intro e; simp [tagStart, e] at hpos
      cases hf : (ρT.filter (fun e => decide (e.2 ≤ t))).head? with
      | none => exact absurd (List.head?_eq_none_iff.1 hf) hne_f
      | some e => dsimp only [uOf]; rw [hf]; rfl
    rw [hhead_some] at huc_opt
    split_ifs with hlt
    · exact ⟨c, by omega, hc1, huc_opt, hmid_eq⟩
    · have hteq : t + 1 = ps.length := by omega
      have hceq : c = lOf t - aOf t := by have := hc_last hteq; omega
      subst hceq
      exact ⟨by omega, huc_opt, hmid_eq⟩
  -- Step B: single-piece sum bound
  have hpiece_step : ∀ (q : ℕ) (hq : q ≤ σ.length) (y : V) (F : V → ℝ) (R_next : ℝ),
      0 ≤ R_next → (∀ y', 0 ≤ F y' ∧ F y' ≤ R_next) →
      (if y ∈ (κOf q).T then
        ∑ y' : V, (((SCGen.opaths (κOf q).ord (κOf q).T y y').filter (fun Γ =>
          decide (Γ.length = lOf q ∧ GoodPiece q y Γ))).map (fun Γ =>
            intW G d (bDisc (κOf q).b (κOf q).τ) Γ * F y')).sum
      else 0) ≤
        (if q < σ.length then ((lOf q : ℝ) + 1) else
          Real.exp (-(cI / 2 * (κOf q).τ * ((lOf q : ℝ) - (aOf q : ℝ))))) *
        ((d : ℝ) ^ 3 * K ^ 2) *
        Real.exp (C₂ / S) ^ (cntOf q) *
        Pret q * R_next := by
    intro q hq y F R_next hRn hF
    obtain ⟨hκT, hκb, hκτ0, hκτ1, hκord, hlS⟩ := hκ_props q hq
    have hminτ : min (κOf q).τ 1 = (κOf q).τ := min_eq_left hκτ1
    have hpre_nonneg : 0 ≤ (if q < σ.length then ((lOf q : ℝ) + 1) else
        Real.exp (-(cI / 2 * (κOf q).τ * ((lOf q : ℝ) - (aOf q : ℝ))))) := by
      split_ifs <;> positivity
    by_cases hy : y ∈ (κOf q).T
    swap
    · rw [if_neg hy]
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hpre_nonneg (by positivity))
        (by positivity)) (hPret0 q)) hRn
    rw [if_pos hy]
    have hκv : (κOf q).Valid G d y := ⟨hy, hκb ▸ hadm.1, hκτ0, hκord⟩
    have hb0 : ∀ v, 0 ≤ bDisc (κOf q).b (κOf q).τ v := fun v =>
      mul_nonneg (hκb ▸ (hadm.1 v).1) (Real.exp_pos _).le
    by_cases ha0 : aOf q = 0
    · have hPret1 : Pret q = 1 := by simp [Pret, ha0]
      have hcnt0 : cntOf q = 0 := by simp [cntOf, ha0]
      rw [hPret1, hcnt0, pow_zero, mul_one, mul_one]
      have hsum_le : ∑ y' : V, (((SCGen.opaths (κOf q).ord (κOf q).T y y').filter (fun Γ =>
          decide (Γ.length = lOf q ∧ GoodPiece q y Γ))).map (fun Γ =>
            intW G d (bDisc (κOf q).b (κOf q).τ) Γ * F y')).sum ≤
          K * Real.exp (-(cI / 2 * (κOf q).τ * (lOf q : ℝ))) * R_next := by
        calc ∑ y' : V, _
            ≤ ∑ y' : V, (((SCGen.opaths (κOf q).ord (κOf q).T y y').filter (fun Γ =>
                decide (Γ.length = lOf q))).map (fun Γ =>
                  intW G d (bDisc (κOf q).b (κOf q).τ) Γ * R_next)).sum := by
              refine sum_le_sum fun y' _ => ?_
              refine (list_filter_map_sum_le_of_le _ _ _ _ fun Γ _ _ =>
                mul_le_mul_of_nonneg_left (hF y').2 (rd_intW_nonneg d hb0 _)).trans ?_
              exact list_filter_map_sum_le_of_imp _ _ _ _
                (fun Γ _ => mul_nonneg (rd_intW_nonneg d hb0 _) hRn) (fun Γ _ h => h.1)
          _ = (∑ y' : V, intRow G d (κOf q) y (lOf q) y') * R_next := by
              rw [Finset.sum_mul]
              refine sum_congr rfl fun y' _ => ?_
              rw [List.sum_map_mul_right]; rfl
          _ ≤ (K * Real.exp (-(cI / 2 * (κOf q).τ * (lOf q : ℝ)))) * R_next := by
              refine mul_le_mul_of_nonneg_right ?_ hRn
              have hr' := arm_closed_rowsum_exp hd hdeg hcI hCI hI hκv (lOf q)
              rw [hminτ] at hr'
              exact hr'.trans (mul_le_mul_of_nonneg_right hKge (Real.exp_pos _).le)
      refine hsum_le.trans ?_
      have hK_le : K ≤ (d : ℝ) ^ 3 * K ^ 2 := by
        have hd3 : (1 : ℝ) ≤ (d : ℝ) ^ 3 := one_le_pow₀ hd1
        have hKsq : K ≤ K ^ 2 := by nlinarith
        nlinarith
      split_ifs with hlt
      · have hexp1 : Real.exp (-(cI / 2 * (κOf q).τ * (lOf q : ℝ))) ≤ 1 := by
          rw [Real.exp_le_one_iff, neg_nonpos]; positivity
        have hl1 : (1 : ℝ) ≤ (lOf q : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (lOf q)]
        calc K * Real.exp (-(cI / 2 * (κOf q).τ * (lOf q : ℝ))) * R_next
            ≤ K * 1 * R_next := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp1 hK0) hRn
          _ ≤ ((lOf q : ℝ) + 1) * ((d : ℝ) ^ 3 * K ^ 2) * R_next := by
              rw [mul_one]
              exact mul_le_mul_of_nonneg_right
                (hK_le.trans (le_mul_of_one_le_left (by positivity) hl1)) hRn
      · simp only [ha0, Nat.cast_zero, sub_zero]
        exact mul_le_mul_of_nonneg_right
          (by rw [mul_comm (Real.exp _)]; exact mul_le_mul_of_nonneg_right hK_le (Real.exp_pos _).le) hRn
    · have ha_pos : 0 < aOf q := Nat.pos_of_ne_zero ha0
      have hM_len : (MOf q).length = aOf q := by simp [MOf, aOf]
      have hcut_one : ∀ (c : ℕ), c + aOf q ≤ lOf q →
          ∑ y' : V, (((SCGen.opaths (κOf q).ord (κOf q).T y y').filter (fun Γ =>
              decide (Γ.length = lOf q ∧ ArmRegular G pass R (y :: Γ.map Prod.snd) ∧
                (y :: Γ.map Prod.snd)[c]? = some (uOf q) ∧
                ((Γ.drop c).take (aOf q)).map Prod.snd = MOf q))).map (fun Γ =>
              intW G d (bDisc (κOf q).b (κOf q).τ) Γ * F y')).sum ≤
            Real.exp (-(cI / 2 * (κOf q).τ * ((lOf q : ℝ) - (aOf q : ℝ)))) *
              ((d : ℝ) ^ 3 * K ^ 2) * Real.exp (C₂ / S) ^ (cntOf q) * Pret q * R_next := by
        intro c hca
        set d_len := lOf q - c - aOf q
        have hl_eq : lOf q = c + aOf q + d_len := by omega
        set pref := (d : ℝ) ^ 3 * Real.exp (C₂ / S) ^ (cntOf q) * Pret q
        have hpref0 : 0 ≤ pref := mul_nonneg (mul_nonneg (by positivity) (by positivity)) (hPret0 q)
        have hstep1 : ∀ y' : V,
            (((SCGen.opaths (κOf q).ord (κOf q).T y y').filter (fun Γ =>
              decide (Γ.length = lOf q ∧ ArmRegular G pass R (y :: Γ.map Prod.snd) ∧
                (y :: Γ.map Prod.snd)[c]? = some (uOf q) ∧
                ((Γ.drop c).take (aOf q)).map Prod.snd = MOf q))).map (fun Γ =>
              intW G d (bDisc (κOf q).b (κOf q).τ) Γ * F y')).sum ≤
            pref * (((SCGen.opaths (κOf q).ord (κOf q).T y y').filter (fun Γ =>
              decide (Γ.length = c + aOf q + d_len ∧
                (y :: Γ.map Prod.snd)[c]? = some (uOf q) ∧
                ((Γ.drop c).take (aOf q)).map Prod.snd = MOf q))).map (fun Γ =>
              intW G d (bDisc (κOf q).b (κOf q).τ) (Γ.take c) *
                intW G d (bDisc (κOf q).b (κOf q).τ) (Γ.drop (c + aOf q)) * F y')).sum := by
          intro y'
          rw [← List.sum_map_mul_left]
          refine (list_filter_map_sum_le_of_le _ _ _
            (fun Γ => pref * (intW G d (bDisc (κOf q).b (κOf q).τ) (Γ.take c) *
              intW G d (bDisc (κOf q).b (κOf q).τ) (Γ.drop (c + aOf q)) * F y')) ?_).trans ?_
          · intro Γ hΓop ⟨hlen, hreg, huc, hmid⟩
            rw [hκb]
            have hcut := cut_piece_intW_le (G := G) hd hadm.1 hrem hκT hκb hκτ0 hκτ1 hκord
              hΓop hreg ha_pos (by omega) (by omega) huc hM_len hmid
            have hle' := mul_le_mul_of_nonneg_right hcut (hF y').1
            refine hle'.trans (le_of_eq ?_)
            simp only [pref, Pret, cntOf]; ring
          · refine list_filter_map_sum_le_of_imp _ _ _ _
              (fun Γ _ => mul_nonneg hpref0 (mul_nonneg
                (mul_nonneg (rd_intW_nonneg d hb0 _) (rd_intW_nonneg d hb0 _)) (hF y').1))
              (fun Γ _ h => ⟨hl_eq ▸ h.1, h.2.2.1, h.2.2.2⟩)
        have hps := piece_split_sum_le hd hdeg hcI hCI hI hκv c (aOf q) d_len (uOf q) (MOf q)
          hM_len hRn hF
        rw [hminτ] at hps
        have hexp_comb : Real.exp (-(cI / 2 * (κOf q).τ * c)) *
            Real.exp (-(cI / 2 * (κOf q).τ * d_len)) =
            Real.exp (-(cI / 2 * (κOf q).τ * ((lOf q : ℝ) - (aOf q : ℝ)))) := by
          rw [← Real.exp_add]
          congr 1
          have hcd : (c : ℝ) + (d_len : ℝ) = (lOf q : ℝ) - (aOf q : ℝ) := by
            have : c + d_len + aOf q = lOf q := by omega
            have hR : (c : ℝ) + (d_len : ℝ) + (aOf q : ℝ) = (lOf q : ℝ) := by exact_mod_cast this
            linarith
          rw [← hcd]; ring
        calc ∑ y' : V, _
            ≤ pref * ∑ y' : V, _ := by rw [Finset.mul_sum]; exact sum_le_sum fun y' _ => hstep1 y'
          _ ≤ pref * ((K * Real.exp (-(cI / 2 * (κOf q).τ * c))) *
                (K * Real.exp (-(cI / 2 * (κOf q).τ * d_len))) * R_next) :=
              mul_le_mul_of_nonneg_left hps hpref0
          _ = Real.exp (-(cI / 2 * (κOf q).τ * ((lOf q : ℝ) - (aOf q : ℝ)))) *
                ((d : ℝ) ^ 3 * K ^ 2) * Real.exp (C₂ / S) ^ (cntOf q) * Pret q * R_next := by
              rw [← hexp_comb]; simp only [pref]; ring
      split_ifs with hlt
      · have hunion : ∀ y' : V,
            (((SCGen.opaths (κOf q).ord (κOf q).T y y').filter (fun Γ =>
              decide (Γ.length = lOf q ∧ GoodPiece q y Γ))).map (fun Γ =>
              intW G d (bDisc (κOf q).b (κOf q).τ) Γ * F y')).sum ≤
            ∑ c ∈ range (lOf q + 1),
              (((SCGen.opaths (κOf q).ord (κOf q).T y y').filter (fun Γ =>
                decide (c + aOf q ≤ lOf q ∧ Γ.length = lOf q ∧
                  ArmRegular G pass R (y :: Γ.map Prod.snd) ∧
                  (y :: Γ.map Prod.snd)[c]? = some (uOf q) ∧
                  ((Γ.drop c).take (aOf q)).map Prod.snd = MOf q))).map (fun Γ =>
                intW G d (bDisc (κOf q).b (κOf q).τ) Γ * F y')).sum := by
          intro y'
          refine (list_filter_map_sum_le_of_imp _ _ _ _
            (fun Γ _ => mul_nonneg (rd_intW_nonneg d hb0 _) (hF y').1)
            (fun Γ _ ⟨hlen, hreg, hgp⟩ => ?_)).trans
            (list_filter_exists_range_sum_le _ (lOf q + 1) _ _
              (fun Γ _ => mul_nonneg (rd_intW_nonneg d hb0 _) (hF y').1))
          have hgp' := hgp ha_pos
          rw [if_pos hlt] at hgp'
          obtain ⟨c, hc_lt, hca, huc, hmid⟩ := hgp'
          exact ⟨c, hc_lt, hca, hlen, hreg, huc, hmid⟩
        calc ∑ y' : V, _
            ≤ ∑ c ∈ range (lOf q + 1), ∑ y' : V,
                (((SCGen.opaths (κOf q).ord (κOf q).T y y').filter (fun Γ =>
                  decide (c + aOf q ≤ lOf q ∧ Γ.length = lOf q ∧
                    ArmRegular G pass R (y :: Γ.map Prod.snd) ∧
                    (y :: Γ.map Prod.snd)[c]? = some (uOf q) ∧
                    ((Γ.drop c).take (aOf q)).map Prod.snd = MOf q))).map (fun Γ =>
                  intW G d (bDisc (κOf q).b (κOf q).τ) Γ * F y')).sum := by
              rw [Finset.sum_comm]; exact sum_le_sum fun y' _ => hunion y'
          _ ≤ ∑ _c ∈ range (lOf q + 1),
                ((d : ℝ) ^ 3 * K ^ 2) * Real.exp (C₂ / S) ^ (cntOf q) * Pret q * R_next := by
              refine sum_le_sum fun c _ => ?_
              by_cases hca : c + aOf q ≤ lOf q
              · have heq_f : ∀ y' : V,
                    (SCGen.opaths (κOf q).ord (κOf q).T y y').filter (fun Γ =>
                      decide (c + aOf q ≤ lOf q ∧ Γ.length = lOf q ∧
                        ArmRegular G pass R (y :: Γ.map Prod.snd) ∧
                        (y :: Γ.map Prod.snd)[c]? = some (uOf q) ∧
                        ((Γ.drop c).take (aOf q)).map Prod.snd = MOf q)) =
                    (SCGen.opaths (κOf q).ord (κOf q).T y y').filter (fun Γ =>
                      decide (Γ.length = lOf q ∧
                        ArmRegular G pass R (y :: Γ.map Prod.snd) ∧
                        (y :: Γ.map Prod.snd)[c]? = some (uOf q) ∧
                        ((Γ.drop c).take (aOf q)).map Prod.snd = MOf q)) := fun y' =>
                  List.filter_congr fun Γ _ => by simp [hca]
                simp_rw [heq_f]
                have hexp1 : Real.exp (-(cI / 2 * (κOf q).τ * ((lOf q : ℝ) - (aOf q : ℝ)))) ≤ 1 := by
                  rw [Real.exp_le_one_iff, neg_nonpos]
                  have : (aOf q : ℝ) ≤ (lOf q : ℝ) := by exact_mod_cast (by omega : aOf q ≤ lOf q)
                  exact mul_nonneg (mul_nonneg (by positivity) hκτ0) (by linarith)
                exact (hcut_one c hca).trans (by
                  calc _ ≤ 1 * ((d : ℝ) ^ 3 * K ^ 2) * Real.exp (C₂ / S) ^ (cntOf q) * Pret q * R_next :=
                        mul_le_mul_of_nonneg_right
                          (mul_le_mul_of_nonneg_right
                            (mul_le_mul_of_nonneg_right
                              (mul_le_mul_of_nonneg_right hexp1 (by positivity))
                              (by positivity)) (hPret0 q)) hRn
                    _ = _ := by rw [one_mul])
              · have h0 : ∀ y' : V,
                    (SCGen.opaths (κOf q).ord (κOf q).T y y').filter (fun Γ =>
                      decide (c + aOf q ≤ lOf q ∧ Γ.length = lOf q ∧
                        ArmRegular G pass R (y :: Γ.map Prod.snd) ∧
                        (y :: Γ.map Prod.snd)[c]? = some (uOf q) ∧
                        ((Γ.drop c).take (aOf q)).map Prod.snd = MOf q)) = [] := fun y' =>
                  List.filter_eq_nil_iff.2 fun Γ _ => by simp [hca]
                simp only [h0, List.map_nil, List.sum_nil, sum_const_zero]
                exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity))
                  (hPret0 q)) hRn
          _ = ((lOf q : ℝ) + 1) * ((d : ℝ) ^ 3 * K ^ 2) * Real.exp (C₂ / S) ^ (cntOf q) *
                Pret q * R_next := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      · have hqe : q = σ.length := by omega
        have hale : aOf q ≤ lOf q := ha_le_l q (by omega)
        have hca : (lOf q - aOf q) + aOf q ≤ lOf q := by omega
        refine (sum_le_sum fun y' _ => list_filter_map_sum_le_of_imp _ _ _ _
          (fun Γ _ => mul_nonneg (rd_intW_nonneg d hb0 _) (hF y').1)
          (fun Γ _ ⟨hlen, hreg, hgp⟩ => ?_)).trans (hcut_one (lOf q - aOf q) hca)
        have hgp' := hgp ha_pos
        rw [if_neg hlt] at hgp'
        exact ⟨hlen, hreg, hgp'.2.1, hgp'.2.2⟩
  -- Step C: backward induction over `L.drop q`
  have hind : ∀ (rem : ℕ) (q : ℕ), q + rem = σ.length + 1 → ∀ y : V,
      armSumK G d (GoodChain q y) (L.drop q) y z ≤
        (∏ t ∈ Ico q σ.length, ((lOf t : ℝ) + 1)) *
        ((d : ℝ) ^ 3 * K ^ 2) ^ rem *
        (if q ≤ σ.length then
          Real.exp (-(cI / 2 * (κOf σ.length).τ * ((lOf σ.length : ℝ) - (aOf σ.length : ℝ))))
        else 1) *
        (∏ t ∈ Ico q (σ.length + 1), Real.exp (C₂ / S) ^ (cntOf t) * Pret t) := by
    intro rem
    induction rem with
    | zero =>
      intro q hq y
      have hqe : q = σ.length + 1 := by omega
      subst hqe
      have hdrop : L.drop (σ.length + 1) = [] := List.drop_eq_nil_of_le (by omega)
      rw [hdrop]
      simp only [Finset.Ico_eq_empty (by omega : ¬ σ.length + 1 < σ.length),
        Finset.Ico_self, Finset.prod_empty, pow_zero, mul_one,
        show ¬ σ.length + 1 ≤ σ.length by omega, ↓reduceIte]
      unfold armSumK armPaths
      split_ifs
      · by_cases hgc : GoodChain (σ.length + 1) y [] <;> simp [armWt, hgc]
      · simp
    | succ rem ih =>
      intro q hq y
      have hq_le : q ≤ σ.length := by omega
      have hq_lt : q < L.length := by omega
      have hcons : L.drop q = (κOf q, lOf q) :: L.drop (q + 1) := by
        have h1 := List.cons_getElem_drop_succ (l := L) (n := q) (h := hq_lt)
        have h2 : L[q]'hq_lt = (κOf q, lOf q) := by
          simp only [κOf, lOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq_lt,
            Option.getD_some, Prod.mk.eta]
        rw [h2] at h1
        exact h1.symm
      rw [hcons]
      have hGC_equiv : ∀ ps : List (List (Finset V × V)),
          GoodChain q y ps ↔
            match ps with
            | [] => True
            | Γ :: ps' => GoodPiece q y Γ ∧ GoodChain (q + 1) (pieceEnd y Γ) ps' := by
        intro ps
        cases ps with
        | nil => simp [GoodChain]
        | cons Γ ps' =>
          constructor
          · intro h
            refine ⟨h 0 (by simp), fun t ht => ?_⟩
            have hadd : q + (t + 1) = q + 1 + t := by omega
            have := h (t + 1) (by simpa using ht)
            simpa [hadd, armEnd] using this
          · rintro ⟨h0, htl⟩ t ht
            cases t with
            | zero => simpa [armEnd] using h0
            | succ t' =>
              have hadd : q + (t' + 1) = q + 1 + t' := by omega
              have := htl t' (by simpa using ht)
              simpa [hadd, armEnd] using this
      have hsum_eq : armSumK G d (GoodChain q y) ((κOf q, lOf q) :: L.drop (q + 1)) y z =
          armSumK G d (fun ps => match ps with
              | [] => False | Γ :: ps' => GoodPiece q y Γ ∧ GoodChain (q + 1) (pieceEnd y Γ) ps')
            ((κOf q, lOf q) :: L.drop (q + 1)) y z := by
        unfold armSumK
        congr 2
        refine List.filter_congr fun ps hps => ?_
        have hne : ps ≠ [] := by
          have := armPaths_length ((κOf q, lOf q) :: L.drop (q + 1)) y z ps hps
          intro e; rw [e] at this; simp at this
        cases ps with
        | nil => exact absurd rfl hne
        | cons Γ ps' => simp [hGC_equiv]
      rw [hsum_eq, armSumK_cons_local G d (κOf q, lOf q) (L.drop (q + 1))
        (hκ_props q hq_le).2.2.2.2.1]
      set R_next :=
        (∏ t ∈ Ico (q + 1) σ.length, ((lOf t : ℝ) + 1)) *
        ((d : ℝ) ^ 3 * K ^ 2) ^ rem *
        (if q + 1 ≤ σ.length then
          Real.exp (-(cI / 2 * (κOf σ.length).τ * ((lOf σ.length : ℝ) - (aOf σ.length : ℝ))))
        else 1) *
        (∏ t ∈ Ico (q + 1) (σ.length + 1), Real.exp (C₂ / S) ^ (cntOf t) * Pret t)
      have hRn0 : 0 ≤ R_next := by
        refine mul_nonneg (mul_nonneg (mul_nonneg ?_ (by positivity)) ?_) ?_
        · exact Finset.prod_nonneg fun t _ => by positivity
        · split_ifs <;> positivity
        · exact Finset.prod_nonneg fun t _ => mul_nonneg (by positivity) (hPret0 t)
      have hF : ∀ y', 0 ≤ armSumK G d (GoodChain (q + 1) y') (L.drop (q + 1)) y' z ∧
          armSumK G d (GoodChain (q + 1) y') (L.drop (q + 1)) y' z ≤ R_next := by
        intro y'
        refine ⟨?_, ih (q + 1) (by omega) y'⟩
        unfold armSumK
        refine List.sum_nonneg fun a ha => ?_
        rw [List.mem_map] at ha
        obtain ⟨ps', -, rfl⟩ := ha
        refine armWt_nonneg G d (L.drop (q + 1)) (fun e he v => ?_) ps'
        have heL : e ∈ L := List.mem_of_mem_drop he
        have : e.1.b = b := by
          simp only [L, armChain, List.mem_append, List.mem_singleton, rdnLCh, List.mem_map] at heL
          rcases heL with ⟨p, -, rfl⟩ | rfl <;> rfl
        rw [this]; exact (hadm.1 v).1
      have hst := hpiece_step q hq_le y
        (fun y' => armSumK G d (GoodChain (q + 1) y') (L.drop (q + 1)) y' z) R_next hRn0 hF
      refine (le_of_eq ?_).trans (hst.trans (le_of_eq ?_))
      · by_cases hy : y ∈ (κOf q).T
        · simp only [hy, ↓reduceIte]
          refine sum_congr rfl fun y' _ => ?_
          congr 1; congr 1
          exact List.filter_congr fun Γ _ => by simp
        · simp only [hy, ↓reduceIte]
      have hIco_r : ∏ t ∈ Ico q (σ.length + 1), Real.exp (C₂ / S) ^ (cntOf t) * Pret t =
          (Real.exp (C₂ / S) ^ (cntOf q) * Pret q) *
          ∏ t ∈ Ico (q + 1) (σ.length + 1), Real.exp (C₂ / S) ^ (cntOf t) * Pret t := by
        rw [← Finset.mul_prod_erase (Ico q (σ.length + 1)) _ (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)]
        congr 1
        refine Finset.prod_congr ?_ (fun _ _ => rfl)
        ext t; simp only [Finset.mem_erase, Finset.mem_Ico]; omega
      by_cases hq_lt' : q < σ.length
      · have hIco_l : ∏ t ∈ Ico q σ.length, ((lOf t : ℝ) + 1) =
            ((lOf q : ℝ) + 1) * ∏ t ∈ Ico (q + 1) σ.length, ((lOf t : ℝ) + 1) := by
          rw [← Finset.mul_prod_erase (Ico q σ.length) _ (Finset.mem_Ico.2 ⟨le_rfl, hq_lt'⟩)]
          congr 1
          refine Finset.prod_congr ?_ (fun _ _ => rfl)
          ext t; simp only [Finset.mem_erase, Finset.mem_Ico]; omega
        simp only [if_pos hq_lt', if_pos hq_le, if_pos (by omega : q + 1 ≤ σ.length), R_next]
        rw [hIco_l, hIco_r, pow_succ]
        ring
      · have hqe : q = σ.length := by omega
        subst hqe
        have hrem0 : rem = 0 := by omega
        subst hrem0
        simp only [lt_irrefl, ↓reduceIte, le_refl, show ¬ σ.length + 1 ≤ σ.length by omega,
          Finset.Ico_self, Finset.Ico_eq_empty (by omega : ¬ σ.length + 1 < σ.length),
          Finset.prod_empty, pow_zero, mul_one, one_mul, R_next, hIco_r]
        ring
  -- Step D: assemble at `q = 0, y = x`
  have h0_bound := hind (σ.length + 1) 0 (by omega) x
  rw [List.drop_zero] at h0_bound
  have hfilter_le : armSumK G d (fun ps => ArmGood G pass R x ps ∧ armRedT x ps = ρT) L x z ≤
      armSumK G d (GoodChain 0 x) L x z := by
    refine armSumK_mono G d _ _ L x z (fun ps _ => armWt_nonneg G d L ?_ ps) hgood_imp
    intro e he v
    simp only [L, armChain, List.mem_append, List.mem_singleton, rdnLCh, List.mem_map] at he
    rcases he with ⟨p, -, rfl⟩ | rfl
    · exact (hadm.1 v).1
    · exact (hadm.1 v).1
  have hprod_l : ∏ t ∈ Ico 0 σ.length, ((lOf t : ℝ) + 1) =
      (σ.map (fun q => ((q.2 : ℝ) + 1) ^ 1)).prod := by
    rw [Nat.Ico_zero_eq_range]
    have h1 : ∀ (σ' : List (ℕ × ℕ)),
        ∏ t ∈ range σ'.length, (((σ'.getD t (0, 0)).2 : ℝ) + 1) =
        (σ'.map (fun q => ((q.2 : ℝ) + 1) ^ 1)).prod := by
      intro σ'
      induction σ' with
      | nil => simp
      | cons a σ' ih =>
        rw [List.length_cons, Finset.prod_range_succ', List.map_cons, List.prod_cons, ← ih]
        simp [mul_comm]
    rw [← h1 σ]
    refine Finset.prod_congr rfl fun t ht => ?_
    have hlt : t < σ.length := mem_range.1 ht
    rw [hl_pre t hlt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    rfl
  have hprod_ret : ∏ t ∈ Ico 0 (σ.length + 1), Real.exp (C₂ / S) ^ (cntOf t) * Pret t =
      Real.exp (C₂ / S) ^ (∑ t ∈ range (σ.length + 1), cntOf t) *
      ((d : ℝ)⁻¹) ^ (ρT.length - 1) *
      presY d Mclk (retList 1 i ρT) (retKt σ k i ρT) r := by
    rw [Nat.Ico_zero_eq_range, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    have hPret_prod : ∏ t ∈ range (σ.length + 1), Pret t =
        ((d : ℝ)⁻¹) ^ (ρT.length - 1) * presY d Mclk (retList 1 i ρT) (retKt σ k i ρT) r := by
      simp only [Pret]
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
        sum_tagBlk_length ρT x σ.length hρ_last hρ_pw hρ_le hρ_dl]
      congr 1
      rw [presY_retList_eq_prod_blocks G T b hδ0.le d j k σ hσ r hrl x i ρT
        hρ_last hρ_pw hρ_le hρ_dl]
      refine Finset.prod_congr rfl fun q _ => ?_
      have hκ_eq := armChain_fst_eq G T b δ j σ r m q
      change ∏ t ∈ (range ((tagBlk ρT q).length - 1)).filter _, _ = _
      refine Finset.prod_congr rfl fun t _ => ?_
      simp only [κOf, defq, L, hκ_eq]
      rfl
    rw [hPret_prod, mul_assoc]
  have hsum_cnt_le : ∑ t ∈ range (σ.length + 1), cntOf t ≤ S := by
    have h1 : ∀ t ∈ range (σ.length + 1), cntOf t ≤ aOf t := fun t _ =>
      (Finset.card_filter_le _ _).trans (by rw [Finset.card_range]; omega)
    have h4 : ∑ t ∈ range (σ.length + 1), lOf t = (σ.map Prod.snd).sum + m := by
      rw [Finset.sum_range_succ, hl_main]
      congr 1
      have hsum_pre : ∀ (σ' : List (ℕ × ℕ)),
          ∑ t ∈ range σ'.length, (σ'.getD t (0, 0)).2 = (σ'.map Prod.snd).sum := by
        intro σ'
        induction σ' with
        | nil => simp
        | cons a σ' ih =>
          rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, ← ih]
          simp [add_comm]
      rw [← hsum_pre σ]
      refine Finset.sum_congr rfl fun t ht => ?_
      have hlt : t < σ.length := mem_range.1 ht
      rw [hl_pre t hlt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
      rfl
    calc ∑ t ∈ range (σ.length + 1), cntOf t
        ≤ ∑ t ∈ range (σ.length + 1), aOf t := Finset.sum_le_sum h1
      _ ≤ ∑ t ∈ range (σ.length + 1), lOf t := Finset.sum_le_sum fun t ht => ha_le_l t (mem_range.1 ht)
      _ = (σ.map Prod.snd).sum + m := h4
      _ ≤ S := by unfold armLen at hSm; omega
  have hexp_C2 : Real.exp (C₂ / S) ^ (∑ t ∈ range (σ.length + 1), cntOf t) ≤ Real.exp C₂ := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    have hSpos : (0 : ℝ) < S := by unfold armLen at hSm; exact_mod_cast (by omega : 0 < S)
    have hleR : ((∑ t ∈ range (σ.length + 1), cntOf t : ℕ) : ℝ) ≤ (S : ℝ) := by
      exact_mod_cast hsum_cnt_le
    calc ((∑ t ∈ range (σ.length + 1), cntOf t : ℕ) : ℝ) * (C₂ / S)
        ≤ (S : ℝ) * (C₂ / S) := mul_le_mul_of_nonneg_right hleR (div_nonneg hC₂ hSpos.le)
      _ = C₂ := mul_div_cancel₀ C₂ hSpos.ne'
  have hC_pow : Real.exp C₂ * ((d : ℝ) ^ 3 * K ^ 2) ^ (σ.length + 1) ≤ C ^ (σ.length + 1) := by
    have he1 : 1 ≤ Real.exp C₂ := Real.one_le_exp hC₂
    have he_pow : Real.exp C₂ ≤ Real.exp C₂ ^ (σ.length + 1) := by
      simpa using pow_le_pow_right₀ he1 (Nat.succ_le_succ (Nat.zero_le σ.length))
    calc Real.exp C₂ * ((d : ℝ) ^ 3 * K ^ 2) ^ (σ.length + 1)
        ≤ Real.exp C₂ ^ (σ.length + 1) * ((d : ℝ) ^ 3 * K ^ 2) ^ (σ.length + 1) :=
          mul_le_mul_of_nonneg_right he_pow (by positivity)
      _ = (Real.exp C₂ * ((d : ℝ) ^ 3 * K ^ 2)) ^ (σ.length + 1) := (mul_pow _ _ _).symm
      _ = C ^ (σ.length + 1) := by simp only [C, mul_assoc]
  have ha_main_eq : aOf σ.length = retMain σ ρT := by simp [aOf, tagBlk, retMain]
  have hY0 := presY_retList_nonneg G T b (fun v => (hadm.1 v).1) hδ0.le d j k σ i ρT r
  have hprod_l0 : 0 ≤ (σ.map (fun q => ((q.2 : ℝ) + 1) ^ 1)).prod :=
    List.prod_nonneg fun a ha => by rw [List.mem_map] at ha; obtain ⟨q, -, rfl⟩ := ha; positivity
  calc armSumK G d (fun ps => ArmGood G pass R x ps ∧ armRedT x ps = ρT) L x z
      ≤ armSumK G d (GoodChain 0 x) L x z := hfilter_le
    _ ≤ (∏ t ∈ Ico 0 σ.length, ((lOf t : ℝ) + 1)) *
          ((d : ℝ) ^ 3 * K ^ 2) ^ (σ.length + 1) *
          (if 0 ≤ σ.length then
            Real.exp (-(cI / 2 * (κOf σ.length).τ * ((lOf σ.length : ℝ) - (aOf σ.length : ℝ))))
          else 1) *
          (∏ t ∈ Ico 0 (σ.length + 1), Real.exp (C₂ / S) ^ (cntOf t) * Pret t) := h0_bound
    _ = (σ.map (fun q => ((q.2 : ℝ) + 1) ^ 1)).prod *
          (Real.exp (C₂ / S) ^ (∑ t ∈ range (σ.length + 1), cntOf t) *
            ((d : ℝ) ^ 3 * K ^ 2) ^ (σ.length + 1)) *
          Real.exp (-(cI / 2 * SCClock.gridT (epsJ δ (j + 1)) k * ((m : ℝ) - (retMain σ ρT : ℝ)))) *
          ((d : ℝ)⁻¹) ^ (ρT.length - 1) *
          presY d Mclk (retList 1 i ρT) (retKt σ k i ρT) r := by
        rw [if_pos (Nat.zero_le _), hprod_l, hprod_ret, hκ_main_τ, hl_main, ha_main_eq]; ring
    _ ≤ (σ.map (fun q => ((q.2 : ℝ) + 1) ^ 1)).prod *
          (Real.exp C₂ * ((d : ℝ) ^ 3 * K ^ 2) ^ (σ.length + 1)) *
          Real.exp (-(cI / 2 * SCClock.gridT (epsJ δ (j + 1)) k * ((m : ℝ) - (retMain σ ρT : ℝ)))) *
          ((d : ℝ)⁻¹) ^ (ρT.length - 1) *
          presY d Mclk (retList 1 i ρT) (retKt σ k i ρT) r := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hexp_C2 (by positivity)) hprod_l0)
              (Real.exp_pos _).le)
            (by positivity)) hY0
    _ ≤ (σ.map (fun q => ((q.2 : ℝ) + 1) ^ 1)).prod *
          C ^ (σ.length + 1) *
          Real.exp (-(cI / 2 * SCClock.gridT (epsJ δ (j + 1)) k * ((m : ℝ) - (retMain σ ρT : ℝ)))) *
          ((d : ℝ)⁻¹) ^ (ρT.length - 1) *
          presY d Mclk (retList 1 i ρT) (retKt σ k i ρT) r := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hC_pow hprod_l0)
              (Real.exp_pos _).le)
            (by positivity)) hY0
    _ = armFac C 1 σ *
          Real.exp (-(cI / 2 * SCClock.gridT (epsJ δ (j + 1)) k * ((m : ℝ) - (retMain σ ρT : ℝ)))) *
          ((d : ℝ)⁻¹) ^ (ρT.length - 1) *
          presY d Mclk (retList 1 i ρT) (retKt σ k i ρT) r := by
        unfold armFac; ring

/-- **[ARM-CLOSED]** `arm_closed_proof` (frozen statement `SCClkSibMajNodes.lean:71`). -/
theorem arm_closed_proof {d : ℕ} (hd : 2 ≤ d) (H_rem : ArmRemoveStmt d) : ArmClosedStmt d := by
  obtain ⟨cI, CI, hcI, hCI, hI_all⟩ := intW_sq_le_proof hd
  obtain ⟨C₂, hC₂, C₁₀, hrem_all⟩ := H_rem
  set K : ℝ := max 1 (Real.sqrt (2 * CI))
  refine ⟨cI / 2, 1, by positivity, C₁₀, fun C₁ hC₁ => ?_⟩
  obtain ⟨D₀, hrem_all⟩ := hrem_all C₁ hC₁
  refine ⟨D₀, fun D hD => ?_⟩
  obtain ⟨D'₀, hrem_all⟩ := hrem_all D hD
  refine ⟨D'₀, fun D' hD' => ?_⟩
  set C : ℝ := Real.exp C₂ * (d : ℝ) ^ 3 * K ^ 2
  have hC0 : 0 ≤ C := by positivity
  refine ⟨C, hC0, fun δ hδ0 hδ1 V _ _ G _ hdeg T b hadm hbpos i => ?_⟩
  refine ⟨0, fun j _ k hkj σ hσ m S hSm r hr x z ρT => ?_⟩
  classical
  by_cases hex : ∃ ps ∈ armPaths (armChain G T b δ j σ r m) x z,
      ArmGood G (armPass G T d i S D D') (armR C₁ S) x ps ∧ armRedT x ps = ρT
  · obtain ⟨ps₀, hps₀_mem, hps₀_good, hps₀_red⟩ := hex
    have hS2 : 2 ≤ S := by unfold armLen at hSm; omega
    exact arm_closed_instance hd hcI hCI hC₂ hδ0 hδ1 hdeg hadm (hI_all V G hdeg) hkj hσ hSm
      (hrem_all D' hD' V G hdeg T b hadm hbpos i S hS2) hr hps₀_mem hps₀_good hps₀_red
  · push Not at hex
    unfold armSumK
    rw [List.filter_eq_nil_iff.2 (fun ps hps => by
      simp only [decide_eq_true_eq, not_and]
      exact hex ps hps), List.map_nil, List.sum_nil]
    have hY0 := presY_retList_nonneg G T b (fun v => (hadm.1 v).1) hδ0.le d j k σ i ρT r
    have hfac0 : 0 ≤ armFac C 1 σ := by
      unfold armFac
      exact mul_nonneg (pow_nonneg hC0 _) (List.prod_nonneg fun a ha => by
        rw [List.mem_map] at ha; obtain ⟨q, -, rfl⟩ := ha; positivity)
    exact mul_nonneg (mul_nonneg (mul_nonneg hfac0 (Real.exp_pos _).le) (by positivity)) hY0

end N
end SM
end SCClkSib
end CritFPTAS
