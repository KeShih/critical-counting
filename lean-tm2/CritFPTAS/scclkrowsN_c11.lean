import CritFPTAS.SCClkRowsDefsStmt
import CritFPTAS.SCGreenSplice
import CritFPTAS.SCGenDart
import CritFPTAS.Walks

/-!
# scclkrows node `c11` ([C11], clocks.md (C11); observing.tex Lemma `blockrows`): proof

Frozen statement: `SCClkRowsNodes.lean` v1, line 378 (`N.c11`, sha256 of the file `9cf16fa6…`);
signature copied verbatim from `frozen/scclkrows/plan/PlanSigs.lean` (node-file convention, design
report `formalization/reports/SCCLKROWS-design.md` §11.2). `may_assume` (explicit hypotheses,
verbatim the frozen `Stmt` propositions of `SCClkRowsDefsStmt.lean`): `H_c6 : C6Stmt d`,
`H_intW_sq_le : IntWSqStmt d`, `H_qs_bddAbove : QsBddStmt d`. Names: `NP.c11` (plan name),
`NP.c11_proof` (name requested by the prover task), `NP.c11_asStmt : C11Stmt d` (the `may_assume`
form consumed by `row_disc`). Helpers are prefixed `c11_` (one helper definition, `c11_hw`, in no
statement).

Source: clocks.md (C11) "(C6) applies at the first interior vertex to at most three neighboring
scales"; exterior.tex Lemma `blockrows`: "Call the row large precisely when this sum at its scale
is positive"; (covpath) "omit the first and last factors".

## Constants (P16 rule 1: `c` before `J`; `A, M, C, C_J` after `J`, before the graph)

`c = h = scH d` (the C5T inflation rate); `A = 2J + 1`; `M`, `C_V` from `H_c6 A`;
`C = 2(d+1)³d⁻²(1 + (d+1)(2^A+1))`;
`C_J = 2(d+1)(d+√B) C_V + 2(d+1)³d⁻²(d+1)M(2^A+1) + 4 C_I √B e^{2c} 2^{2J}`, where `B` is the
uniform bubble bound of `Walks.green_square_sum` and `C_I` the constant of `H_intW_sq_le`.

## Proof

1. **First and last steps** (`c11_decomp`, from the snoc lemma `c11_snoc` and the fuel lemmas
   `c11_fuel_len`, `c11_fuel_mono`). A descent path `Γ` of length `m ≥ 2` from `(T, x)` to `z` is
   `q :: Γ'' ++ [r]`: `q` a child of the root, `r.2 = z`, `Γ''` a descent path from `(q.1, q.2)` to
   a `G`-neighbour `w` of `z`, of length `m - 2`.
2. **Weights** (`c11_intW_le`, `c11_sqrt_prod_le`). With occupancies in `[0,1]`,
   `intW(q :: Γ'' ++ [r]) = d⁻¹ p_q ∏_{Γ''} p ≤ d⁻¹ √p_q ∏_{Γ''} p ≤ d⁻¹ d^{-|Γ''|} ∏ d√(pp')`,
   and `d^{-l} ∏ d√(pp') = e^{-h min(τ,1) l}·(summand of M_l)` — the decay is read off the
   inflation built into `Mrow`.
3. **The row at a target `z`** (`c11_row_z`, k ≥ 2). By the injection `Γ ↦ Γ.dropLast`
   (`c11_list_sum_le_of_inj`, `c11_path_inj`), the block sum at `z` is at most
   `d⁻¹ e^{-h min(τ,1)(2^k-2)} Σ_{q} Σ_{w∼z} Σ_{l ∈ [2^{k-1}, 2^{k+1})} M_l^{(q)}(q.2, w)`.
4. **Squares** (`c11_large`). Cauchy–Schwarz over `(q, w)` (`≤ (d+1)²` terms), the last step
   (`SCGen.sum_nbr_swap`, `≤ d+1`), the split of `[2^{k-1}, 2^{k+1})` into the scales `2^{k-1}`,
   `2^k`, and `blockSq ≤ s·q_s` (`le_csSup` with `H_qs_bddAbove`) at the configuration rooted at
   the first interior vertex `q.2 ∼ x`: `blockInt ≤ 2(d+1)³d⁻² e^{-h min(τ,1)2^k} 2^k
   Σ_{u∼x}(q_{2^{k-1}}(u) + q_{2^k}(u))` (`e^{-2a(2^k-2)} ≤ e^{-a 2^k}` for `2^k ≥ 4`).
5. **Classification** (`c11_classify`). `q_s ≤ V_s + M s^{-A}`; a large row has some
   `V_s(u) ≥ M s^{-A}` (`s ∈ {2^{k-1}, 2^k}`), hence `V'_r(x) ≥ M 2^{-kA}` absorbs the remainders;
   a small row has `V'_r = 0` and `2^k·2^{-kA} = 2^{-2Jk}`.
6. **Initial scales** `k ∈ {0,1}` (`c11_init`, small): `H_intW_sq_le` with `f` the fixed-length
   row itself gives `‖IW_l(x,·)‖² ≤ C_I √B` (`G_l ≤ G ≤ √B`), at most two lengths.
7. **`V'`** (`c11_V'fun_le`, `c11_potLe`, `c11_approx`): `V' ≤ 2 Σ_{u∼·} V(u)` (the scale
   `2^{|V|+1}` carries no path, `c11_Vs_top`); the neighbour comparison
   `SCGreen.nbr_green_le` gives `‖V'‖_G ≤ 2(d+1)(d+√B)‖V‖_G`, and approximability by cycles passes
   with balls of radius `R+1` (`c11_ball_sub`) and error `2 Σ_{u∼·} e(u)`.

Reused (exact names): `SCGen.opathsN`, `SCGen.opaths`, `SCGen.kids`, `SCGen.mem_kids`,
`SCGen.kids_root_mem`, `SCGen.length_kids`, `SCGen.IsSlotOrder`, `SCGen.sum_map_flatMap`,
`SCGen.one_le_Zf`, `SCGen.occf` (SCGenOrdPath, root); `SCGen.sum_nbr_swap` (SCGenDart);
`SCGreen.nbr_green_le` (SCGreenSplice); `Walks.green_square_sum`, `Walks.greenFn_symm`,
`Walks.greenFn_nonneg`, `Walks.greenTail_nonneg` (root); `SCAng.scH`, `SCAng.scH_pos` (root);
copied with the prefix `c11_` (node files may not import each other): `intW_sq_le_sum_filter`,
`intW_sq_le_kids_snd`, `intW_sq_le_opathsN_succ`, `intW_sq_le_path_props`, `intW_sq_le_path_inj`,
`intW_sq_le_paths_nodup` (`scclkrowsN_intW_sq_le.lean`), `mrow_sq_le_sum_comm`
(`scclkrowsN_mrow_sq_le.lean`), `qs_bddAbove_occf_mem` (`scclkrowsN_qs_bddAbove.lean`),
`potLe_ball_nbrSum_le` (`scclkrowsN_potLe_ball.lean`). Mathlib: `sq_sum_le_card_mul_sum_sq`,
`Finset.sum_product'`, `Finset.sum_image`, `Finset.exists_lt_of_sum_lt`, `Finset.sum_map_toList`,
`List.sum_toFinset`, `List.Nodup.map_on`, `List.dropLast_append_getLast`, `List.dropLast_concat`,
`List.getLastD_cons`, `List.getLastD_mem_cons`, `List.inj_on_of_nodup_map`, `Real.sSup_nonneg`,
`Real.sSup_nonpos`, `le_csSup`, `Real.rpow_add`, `Real.mul_rpow`, `Real.rpow_le_rpow_of_nonpos`,
`Real.abs_le_sqrt`, `Real.sqrt_mul`, `Nat.lt_two_pow_self`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCClkRows
namespace NP

open Finset SimpleGraph

/-! ### List helpers -/

theorem c11_sum_filter {α : Type*} (L : List α) (P : α → Prop) [DecidablePred P] (g : α → ℝ) :
    ((L.filter (fun a => decide (P a))).map g).sum = (L.map (fun a => if P a then g a else 0)).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    by_cases h : P a
    · simp [h, ih]
    · simp [h, ih]

theorem c11_sum_comm {α ι : Type*} (L : List α) (s : Finset ι) (g : α → ι → ℝ) :
    ∑ i ∈ s, (L.map (fun a => g a i)).sum = (L.map (fun a => ∑ i ∈ s, g a i)).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [List.sum_cons, Finset.sum_add_distrib, ih]

/-- A sum over the lists whose length lies in `[a, b)` splits by the length. -/
theorem c11_sum_filter_Ico {α : Type*} (L : List (List α)) (g : List α → ℝ) (a b : ℕ) :
    ((L.filter (fun Γ => a ≤ Γ.length ∧ Γ.length < b)).map g).sum =
      ∑ l ∈ Ico a b, ((L.filter (fun Γ => Γ.length = l)).map g).sum := by
  rw [c11_sum_filter L (fun Γ => a ≤ Γ.length ∧ Γ.length < b)]
  simp_rw [c11_sum_filter L (fun Γ => Γ.length = _)]
  rw [c11_sum_comm]
  congr 1
  refine List.map_congr_left fun Γ _ => ?_
  rw [Finset.sum_ite_eq (Ico a b) Γ.length (fun _ => g Γ)]
  simp only [Finset.mem_Ico]

/-- A sum over a list's `toFinset` is at most the list sum (nonnegative terms). -/
theorem c11_toFinset_sum_le {β : Type*} [DecidableEq β] (H : β → ℝ) :
    ∀ L : List β, (∀ y ∈ L, 0 ≤ H y) → ∑ y ∈ L.toFinset, H y ≤ (L.map H).sum := by
  intro L
  induction L with
  | nil => intro _; simp
  | cons a L ih =>
    intro hH
    rw [List.toFinset_cons, List.map_cons, List.sum_cons]
    have ih' := ih fun y hy => hH y (List.mem_cons_of_mem a hy)
    by_cases ha : a ∈ L.toFinset
    · rw [Finset.insert_eq_of_mem ha]
      linarith [hH a List.mem_cons_self]
    · rw [Finset.sum_insert ha]
      linarith

/-- Comparison of list sums through an injection. -/
theorem c11_list_sum_le_of_inj {α β : Type*} [DecidableEq α] [DecidableEq β] (L : List α)
    (L' : List β) (F : α → ℝ) (H : β → ℝ) (φ : α → β) (hL : L.Nodup)
    (hinj : ∀ a ∈ L, ∀ a' ∈ L, φ a = φ a' → a = a') (hmem : ∀ a ∈ L, φ a ∈ L')
    (hle : ∀ a ∈ L, F a ≤ H (φ a)) (hH : ∀ y ∈ L', 0 ≤ H y) :
    (L.map F).sum ≤ (L'.map H).sum := by
  have hnd : (L.map φ).Nodup := hL.map_on hinj
  calc (L.map F).sum ≤ (L.map (fun a => H (φ a))).sum := List.sum_le_sum hle
    _ = ((L.map φ).map H).sum := by rw [List.map_map]; rfl
    _ = ∑ y ∈ (L.map φ).toFinset, H y := (List.sum_toFinset H hnd).symm
    _ ≤ ∑ y ∈ L'.toFinset, H y := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun y hy _ => hH y (List.mem_toFinset.1 hy)
        intro y hy
        rw [List.mem_toFinset, List.mem_map] at hy
        obtain ⟨a, ha, rfl⟩ := hy
        exact List.mem_toFinset.2 (hmem a ha)
    _ ≤ (L'.map H).sum := c11_toFinset_sum_le H L' hH

section paths

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Descent paths: combinatorics (the first five copied from `intW_sq_le`'s file) -/

theorem c11_kids_snd (R : Finset V) (l : List V) :
    (SCGen.kids R l).map Prod.snd = l := by
  induction l generalizing R with
  | nil => rfl
  | cons u l ih => simp [SCGen.kids, ih]

theorem c11_opathsN_succ (ord : Finset V → V → List V) (n : ℕ) (R : Finset V) (v z : V) :
    SCGen.opathsN ord (n + 1) R v z = if v = z then [[]] else
      (SCGen.kids (R.erase v) (ord R v)).flatMap
        (fun p => (SCGen.opathsN ord n p.1 p.2 z).map (fun γ => p :: γ)) := rfl

/-- Vertex sequences of descent paths are simple `G`-paths ending at the target. -/
theorem c11_path_props {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder G ord)
    (z : V) : ∀ (n : ℕ) (R : Finset V) (v : V) (Γ : List (Finset V × V)),
      Γ ∈ SCGen.opathsN ord n R v z →
      (∀ u ∈ Γ.map Prod.snd, u ∈ R ∧ u ≠ v) ∧ (v :: Γ.map Prod.snd).Nodup ∧
        (v :: Γ.map Prod.snd).IsChain G.Adj ∧ (v :: Γ.map Prod.snd).getLast? = some z := by
  intro n
  induction n with
  | zero => intro R v Γ h; simp [SCGen.opathsN] at h
  | succ n ih =>
    intro R v Γ h
    rw [c11_opathsN_succ] at h
    by_cases hvz : v = z
    · rw [if_pos hvz] at h
      simp only [List.mem_singleton] at h
      subst h; subst hvz
      simp
    · rw [if_neg hvz, List.mem_flatMap] at h
      obtain ⟨q, hq, hΓ⟩ := h
      rw [List.mem_map] at hΓ
      obtain ⟨Γ', hΓ', rfl⟩ := hΓ
      obtain ⟨h1, h2, h3, h4⟩ := ih q.1 q.2 Γ' hΓ'
      obtain ⟨hq1, hq2⟩ := SCGen.mem_kids hq
      have hqv := ((hord R v).2 q.2).1 hq2
      have hall : ∀ u ∈ (q :: Γ').map Prod.snd, u ∈ R ∧ u ≠ v := by
        intro u hu
        simp only [List.map_cons, List.mem_cons] at hu
        rcases hu with rfl | hu
        · exact ⟨hqv.1, hqv.2.1⟩
        · have h5 := mem_erase.1 (hq1 (h1 u hu).1)
          exact ⟨h5.2, h5.1⟩
      refine ⟨hall, ?_, ?_, ?_⟩
      · rw [List.nodup_cons]
        exact ⟨fun hv => (hall v hv).2 rfl, by simpa using h2⟩
      · simp only [List.map_cons]
        exact List.IsChain.cons_cons hqv.2.2 (by simpa using h3)
      · simp only [List.map_cons]
        rw [List.getLast?_cons_cons]
        simpa using h4

/-- Descent paths to a fixed target are determined by their vertex sequences. -/
theorem c11_path_inj {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder G ord)
    (z : V) : ∀ (n : ℕ) (R : Finset V) (v : V) (Γ₁ Γ₂ : List (Finset V × V)),
      Γ₁ ∈ SCGen.opathsN ord n R v z → Γ₂ ∈ SCGen.opathsN ord n R v z →
        Γ₁.map Prod.snd = Γ₂.map Prod.snd → Γ₁ = Γ₂ := by
  intro n
  induction n with
  | zero => intro R v Γ₁ Γ₂ h; simp [SCGen.opathsN] at h
  | succ n ih =>
    intro R v Γ₁ Γ₂ h₁ h₂ he
    rw [c11_opathsN_succ] at h₁ h₂
    by_cases hvz : v = z
    · rw [if_pos hvz, List.mem_singleton] at h₁ h₂
      rw [h₁, h₂]
    · rw [if_neg hvz, List.mem_flatMap] at h₁ h₂
      obtain ⟨q₁, hq₁, hΓ₁⟩ := h₁
      obtain ⟨q₂, hq₂, hΓ₂⟩ := h₂
      rw [List.mem_map] at hΓ₁ hΓ₂
      obtain ⟨Γ₁', hΓ₁', rfl⟩ := hΓ₁
      obtain ⟨Γ₂', hΓ₂', rfl⟩ := hΓ₂
      simp only [List.map_cons, List.cons.injEq] at he
      have hnd : ((SCGen.kids (R.erase v) (ord R v)).map Prod.snd).Nodup := by
        rw [c11_kids_snd]; exact (hord R v).1
      have hq : q₁ = q₂ := List.inj_on_of_nodup_map hnd hq₁ hq₂ he.1
      subst hq
      rw [ih q₁.1 q₁.2 Γ₁' Γ₂' hΓ₁' hΓ₂' he.2]

/-- The lists of descent paths are duplicate-free. -/
theorem c11_paths_nodup {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder G ord)
    (z : V) : ∀ (n : ℕ) (R : Finset V) (v : V), (SCGen.opathsN ord n R v z).Nodup := by
  intro n
  induction n with
  | zero => intro R v; simp [SCGen.opathsN]
  | succ n ih =>
    intro R v
    rw [c11_opathsN_succ]
    split_ifs
    · simp
    · rw [List.nodup_flatMap]
      refine ⟨fun q _ => (ih q.1 q.2).map List.cons_injective, ?_⟩
      have hnd : ((SCGen.kids (R.erase v) (ord R v)).map Prod.snd).Nodup := by
        rw [c11_kids_snd]; exact (hord R v).1
      have hp : List.Pairwise (fun a b : Finset V × V => a.2 ≠ b.2)
          (SCGen.kids (R.erase v) (ord R v)) := List.pairwise_map.1 hnd
      refine hp.imp fun {a b} hab => ?_
      intro γ ha hb
      rw [List.mem_map] at ha hb
      obtain ⟨γ₁, -, rfl⟩ := ha
      obtain ⟨γ₂, -, h⟩ := hb
      exact hab (by rw [(List.cons.inj h).1])

/-- The empty path reaches only the start. -/
theorem c11_nil_mem {ord : Finset V → V → List V} {n : ℕ} {R : Finset V} {v z : V}
    (h : [] ∈ SCGen.opathsN ord n R v z) : v = z := by
  cases n with
  | zero => simp [SCGen.opathsN] at h
  | succ n =>
    rw [c11_opathsN_succ] at h
    by_contra hvz
    rw [if_neg hvz, List.mem_flatMap] at h
    obtain ⟨q, -, hq⟩ := h
    rw [List.mem_map] at hq
    obtain ⟨γ, -, hγ⟩ := hq
    exact List.cons_ne_nil q γ hγ

/-- Paths with fuel `n` have length `< n`. -/
theorem c11_len_lt (ord : Finset V → V → List V) (z : V) : ∀ (n : ℕ) (R : Finset V) (v : V)
    (Γ : List (Finset V × V)), Γ ∈ SCGen.opathsN ord n R v z → Γ.length < n := by
  intro n
  induction n with
  | zero => intro R v Γ h; simp [SCGen.opathsN] at h
  | succ n ih =>
    intro R v Γ h
    rw [c11_opathsN_succ] at h
    by_cases hvz : v = z
    · rw [if_pos hvz, List.mem_singleton] at h
      subst h; simp
    · rw [if_neg hvz, List.mem_flatMap] at h
      obtain ⟨q, -, hq⟩ := h
      rw [List.mem_map] at hq
      obtain ⟨γ, hγ, rfl⟩ := hq
      have := ih q.1 q.2 γ hγ
      simp only [List.length_cons]
      omega

/-- More fuel keeps every path. -/
theorem c11_fuel_mono (ord : Finset V → V → List V) (z : V) : ∀ (n : ℕ) (R : Finset V) (v : V)
    (Γ : List (Finset V × V)), Γ ∈ SCGen.opathsN ord n R v z →
      ∀ n', n ≤ n' → Γ ∈ SCGen.opathsN ord n' R v z := by
  intro n
  induction n with
  | zero => intro R v Γ h; simp [SCGen.opathsN] at h
  | succ n ih =>
    intro R v Γ h n' hn'
    obtain ⟨m, rfl⟩ : ∃ m, n' = m + 1 := ⟨n' - 1, by omega⟩
    rw [c11_opathsN_succ] at h ⊢
    by_cases hvz : v = z
    · rw [if_pos hvz] at h ⊢; exact h
    · rw [if_neg hvz, List.mem_flatMap] at h ⊢
      obtain ⟨q, hq, hq'⟩ := h
      rw [List.mem_map] at hq'
      obtain ⟨γ, hγ, rfl⟩ := hq'
      exact ⟨q, hq, List.mem_map.2 ⟨γ, ih q.1 q.2 γ hγ m (by omega), rfl⟩⟩

/-- Fuel `length + 1` suffices. -/
theorem c11_fuel_len (ord : Finset V → V → List V) (z : V) : ∀ (n : ℕ) (R : Finset V) (v : V)
    (Γ : List (Finset V × V)), Γ ∈ SCGen.opathsN ord n R v z →
      Γ ∈ SCGen.opathsN ord (Γ.length + 1) R v z := by
  intro n
  induction n with
  | zero => intro R v Γ h; simp [SCGen.opathsN] at h
  | succ n ih =>
    intro R v Γ h
    rw [c11_opathsN_succ] at h
    by_cases hvz : v = z
    · rw [if_pos hvz, List.mem_singleton] at h
      subst h
      rw [c11_opathsN_succ, if_pos hvz]
      exact List.mem_singleton_self _
    · rw [if_neg hvz, List.mem_flatMap] at h
      obtain ⟨q, hq, hq'⟩ := h
      rw [List.mem_map] at hq'
      obtain ⟨γ, hγ, rfl⟩ := hq'
      rw [List.length_cons, c11_opathsN_succ, if_neg hvz, List.mem_flatMap]
      exact ⟨q, hq, List.mem_map.2 ⟨γ, ih q.1 q.2 γ hγ, rfl⟩⟩

/-- **Omitting the last step.** A path `Γ₀ ++ [r]` to `z` gives the path `Γ₀` to its penultimate
vertex `w`, which is a `G`-neighbour of `z = r.2`. -/
theorem c11_snoc {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder G ord) (z : V) :
    ∀ (n : ℕ) (R : Finset V) (v : V) (Γ₀ : List (Finset V × V)) (r : Finset V × V),
      Γ₀ ++ [r] ∈ SCGen.opathsN ord n R v z →
        Γ₀ ∈ SCGen.opathsN ord n R v ((Γ₀.map Prod.snd).getLastD v) ∧
          G.Adj ((Γ₀.map Prod.snd).getLastD v) z ∧ r.2 = z := by
  intro n
  induction n with
  | zero => intro R v Γ₀ r h; simp [SCGen.opathsN] at h
  | succ n ih =>
    intro R v Γ₀ r h
    rw [c11_opathsN_succ] at h
    by_cases hvz : v = z
    · rw [if_pos hvz, List.mem_singleton] at h
      simp at h
    · rw [if_neg hvz, List.mem_flatMap] at h
      obtain ⟨q, hq, hq'⟩ := h
      rw [List.mem_map] at hq'
      obtain ⟨γ, hγ, he⟩ := hq'
      obtain ⟨hq1, hq2⟩ := SCGen.mem_kids hq
      have hqv := ((hord R v).2 q.2).1 hq2
      cases Γ₀ with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        have hz := c11_nil_mem hγ
        simp only [List.map_nil, List.getLastD_nil]
        refine ⟨?_, hz ▸ hqv.2.2, hz⟩
        rw [c11_opathsN_succ, if_pos rfl]
        exact List.mem_singleton_self _
      | cons q' Γ₁ =>
        simp only [List.cons_append, List.cons.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        obtain ⟨h1, h2, h3⟩ := ih q.1 q.2 Γ₁ r hγ
        simp only [List.map_cons, List.getLastD_cons]
        refine ⟨?_, h2, h3⟩
        have hwv : v ≠ (Γ₁.map Prod.snd).getLastD q.2 := by
          intro hw
          have hmem := List.getLastD_mem_cons (l := Γ₁.map Prod.snd) (a := q.2)
          rw [← hw, List.mem_cons] at hmem
          rcases hmem with hm | hm
          · exact hqv.2.1 hm.symm
          · have := (c11_path_props hord _ n q.1 q.2 Γ₁ h1).1 v hm
            exact (mem_erase.1 (hq1 this.1)).1 rfl
        rw [c11_opathsN_succ, if_neg hwv, List.mem_flatMap]
        exact ⟨q, hq, List.mem_map.2 ⟨Γ₁, h1, rfl⟩⟩

/-- The children of a node: alive, adjacent, in the parent set. -/
theorem c11_kid_props {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder G ord)
    {T : Finset V} {x : V} {q : Finset V × V} (hq : q ∈ SCGen.kids (T.erase x) (ord T x)) :
    q.2 ∈ q.1 ∧ G.Adj x q.2 ∧ q.1 ⊆ T.erase x := by
  obtain ⟨hq1, hq2⟩ := SCGen.mem_kids hq
  have hqv := ((hord T x).2 q.2).1 hq2
  refine ⟨SCGen.kids_root_mem (fun u hu => ?_) (hord T x).1 hq, hqv.2.2, hq1⟩
  have := ((hord T x).2 u).1 hu
  exact mem_erase.2 ⟨this.2.1, this.1⟩

theorem c11_kids_nodup {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder G ord)
    (T : Finset V) (x : V) : (SCGen.kids (T.erase x) (ord T x)).Nodup := by
  have hnd : ((SCGen.kids (T.erase x) (ord T x)).map Prod.snd).Nodup := by
    rw [c11_kids_snd]; exact (hord T x).1
  exact hnd.of_map _

end paths

section weights

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Occupancies at nonnegative activities lie in `[0, 1]` (copied from `qs_bddAbove`'s file). -/
theorem c11_occf_mem {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (T : Finset V) (j : V) :
    0 ≤ SCGen.occf G b T j ∧ SCGen.occf G b T j ≤ 1 := by
  have hZ : 1 ≤ SCGen.Zf G b T := SCGen.one_le_Zf (G := G) hb T
  have hnum0 : 0 ≤ ∑ J ∈ (indepSets G T).filter (fun J => j ∈ J), ∏ v ∈ J, b v :=
    sum_nonneg fun J _ => prod_nonneg fun v _ => hb v
  have hnum1 : ∑ J ∈ (indepSets G T).filter (fun J => j ∈ J), ∏ v ∈ J, b v ≤ SCGen.Zf G b T :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun J _ _ => prod_nonneg fun v _ => hb v
  unfold SCGen.occf
  exact ⟨div_nonneg hnum0 (by linarith), (div_le_one (by linarith)).2 hnum1⟩

theorem c11_angProd_nonneg (d : ℕ) {b : V → ℝ} :
    ∀ (Γ : List (Finset V × V)) (p0 : ℝ), 0 ≤ angProd G d b p0 Γ := by
  intro Γ
  induction Γ with
  | nil => intro p0; simp [angProd]
  | cons q Γ ih =>
    intro p0
    simp only [angProd]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg d) (Real.sqrt_nonneg _)) (ih _)

/-- `√p₀ ∏_{h} p_h ≤ d^{-|Γ|} ∏_h d √(p_{h-1} p_h)` (occupancies in `[0,1]`). -/
theorem c11_sqrt_prod_le (d : ℕ) (hd : (0 : ℝ) < d) {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) :
    ∀ (Γ : List (Finset V × V)) (p0 : ℝ), 0 ≤ p0 → p0 ≤ 1 →
      Real.sqrt p0 * (Γ.map (fun q => SCGen.occf G b q.1 q.2)).prod ≤
        ((d : ℝ)⁻¹) ^ Γ.length * angProd G d b p0 Γ := by
  intro Γ
  induction Γ with
  | nil =>
    intro p0 h0 h1
    simp only [List.map_nil, List.prod_nil, mul_one, List.length_nil, pow_zero, angProd]
    exact Real.sqrt_le_one.2 h1
  | cons q Γ ih =>
    intro p0 h0 h1
    obtain ⟨hp0, hp1⟩ := c11_occf_mem G hb q.1 q.2
    set p := SCGen.occf G b q.1 q.2 with hp
    have hih := ih p hp0 hp1
    have hsq : Real.sqrt (p0 * p) = Real.sqrt p0 * Real.sqrt p := Real.sqrt_mul h0 p
    have hpp : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp0
    have hdd : ((d : ℝ)⁻¹) ^ (Γ.length + 1) * (d : ℝ) = ((d : ℝ)⁻¹) ^ Γ.length := by
      rw [pow_succ, mul_assoc, inv_mul_cancel₀ hd.ne', mul_one]
    simp only [List.map_cons, List.prod_cons, List.length_cons, angProd]
    rw [← hp]
    calc Real.sqrt p0 * (p * (Γ.map (fun q => SCGen.occf G b q.1 q.2)).prod)
        = Real.sqrt p0 * Real.sqrt p *
            (Real.sqrt p * (Γ.map (fun q => SCGen.occf G b q.1 q.2)).prod) := by
          linear_combination (-(Real.sqrt p0 * (Γ.map (fun q => SCGen.occf G b q.1 q.2)).prod)) * hpp
      _ ≤ Real.sqrt p0 * Real.sqrt p * (((d : ℝ)⁻¹) ^ Γ.length * angProd G d b p Γ) :=
          mul_le_mul_of_nonneg_left hih (by positivity)
      _ = ((d : ℝ)⁻¹) ^ (Γ.length + 1) * ((d : ℝ) * Real.sqrt (p0 * p) * angProd G d b p Γ) := by
          rw [hsq, ← hdd]; ring

theorem c11_intW_nonneg (d : ℕ) {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (Γ : List (Finset V × V)) :
    0 ≤ intW G d b Γ := by
  unfold intW
  refine mul_nonneg (by positivity) (List.prod_nonneg fun y hy => ?_)
  obtain ⟨q, -, rfl⟩ := List.mem_map.1 hy
  exact mul_nonneg (Nat.cast_nonneg d) (c11_occf_mem G hb q.1 q.2).1

/-- **Interior weight with the first and last steps omitted** (exterior.tex (covpath)):
`intW(q :: Γ'' ++ [r]) ≤ d^{-1} · d^{-|Γ''|} ∏ d√(p p')` along `Γ''` from `p_q`. -/
theorem c11_intW_le (d : ℕ) (hd : (0 : ℝ) < d) {b : V → ℝ} (hb : ∀ v, 0 ≤ b v)
    (q : Finset V × V) (Γ : List (Finset V × V)) (r : Finset V × V) :
    intW G d b ((q :: Γ) ++ [r]) ≤
      (d : ℝ)⁻¹ * (((d : ℝ)⁻¹) ^ Γ.length * angProd G d b (SCGen.occf G b q.1 q.2) Γ) := by
  obtain ⟨hp0, hp1⟩ := c11_occf_mem G hb q.1 q.2
  set p := SCGen.occf G b q.1 q.2 with hp
  set P := (Γ.map (fun q => SCGen.occf G b q.1 q.2)).prod with hP
  have hP0 : 0 ≤ P := List.prod_nonneg fun y hy => by
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hy
    exact (c11_occf_mem G hb g.1 g.2).1
  have hmap : (Γ.map (fun q => (d : ℝ) * SCGen.occf G b q.1 q.2)).prod = (d : ℝ) ^ Γ.length * P := by
    rw [List.prod_map_mul, List.map_const', List.prod_replicate]
  have heq : intW G d b ((q :: Γ) ++ [r]) = (d : ℝ)⁻¹ * (p * P) := by
    unfold intW
    have hl : ((q :: Γ) ++ [r]).length = Γ.length + 1 + 1 := by simp
    rw [List.dropLast_concat, hl, List.map_cons, List.prod_cons, hmap, ← hp]
    have hd0 : (d : ℝ) ≠ 0 := hd.ne'
    calc ((d : ℝ)⁻¹) ^ (Γ.length + 1 + 1) * ((d : ℝ) * p * ((d : ℝ) ^ Γ.length * P))
        = (d : ℝ)⁻¹ * (((d : ℝ)⁻¹ * d) ^ Γ.length * ((d : ℝ)⁻¹ * d)) * (p * P) := by
          rw [mul_pow]; ring
      _ = (d : ℝ)⁻¹ * (p * P) := by rw [inv_mul_cancel₀ hd0, one_pow]; ring
  have hsp : p ≤ Real.sqrt p := by
    have h1 : Real.sqrt p ≤ 1 := Real.sqrt_le_one.2 hp1
    have h2 : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp0
    nlinarith [Real.sqrt_nonneg p]
  rw [heq]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc p * P ≤ Real.sqrt p * P := mul_le_mul_of_nonneg_right hsp hP0
    _ ≤ _ := c11_sqrt_prod_le G d hd hb Γ p hp0 hp1

end weights

section decomp

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **The first and last steps of a descent path** (clocks.md (C11) "(C6) applies at the first
interior vertex"; exterior.tex "omit the first and last factors"): a descent path `Γ` of length
`≥ 2` from `(T, x)` to `z` is `q :: Γ'' ++ [r]` with `q` a child of the root, `r.2 = z`, and
`Γ''` a descent path from `q` to a `G`-neighbour `w` of `z`. -/
theorem c11_decomp {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder G ord) {T : Finset V}
    {x z : V} {Γ : List (Finset V × V)} (hΓ : Γ ∈ SCGen.opaths ord T x z) (hlen : 2 ≤ Γ.length) :
    ∃ (q : Finset V × V) (Γ'' : List (Finset V × V)) (r : Finset V × V) (w : V),
      Γ = (q :: Γ'') ++ [r] ∧ r.2 = z ∧ q ∈ SCGen.kids (T.erase x) (ord T x) ∧ G.Adj w z ∧
        Γ'' ∈ SCGen.opaths ord q.1 q.2 w := by
  have hne : Γ ≠ [] := by rintro rfl; simp at hlen
  have he := List.dropLast_append_getLast hne
  unfold SCGen.opaths at hΓ
  rw [← he] at hΓ
  obtain ⟨h1, h2, h3⟩ := c11_snoc hord z _ T x Γ.dropLast (Γ.getLast hne) hΓ
  have hl0 : Γ.dropLast.length = Γ.length - 1 := List.length_dropLast
  cases hΓ0 : Γ.dropLast with
  | nil => rw [hΓ0] at hl0; simp at hl0; omega
  | cons q Γ'' =>
    rw [hΓ0] at h1 h2 he
    set w := ((q :: Γ'').map Prod.snd).getLastD x with hw
    rw [c11_opathsN_succ] at h1
    by_cases hxw : x = w
    · rw [if_pos hxw, List.mem_singleton] at h1
      exact absurd h1 (List.cons_ne_nil _ _)
    rw [if_neg hxw, List.mem_flatMap] at h1
    obtain ⟨q', hq', hmem⟩ := h1
    rw [List.mem_map] at hmem
    obtain ⟨γ, hγ, hγe⟩ := hmem
    simp only [List.cons.injEq] at hγe
    obtain ⟨rfl, rfl⟩ := hγe
    refine ⟨q', γ, Γ.getLast hne, w, he.symm, h3, hq', h2, ?_⟩
    -- fuel: `|γ| ≤ |q'.1|`
    obtain ⟨hp1, hp2, -, -⟩ := c11_path_props hord w _ q'.1 q'.2 γ hγ
    have hnd : (γ.map Prod.snd).Nodup := (List.nodup_cons.1 hp2).2
    have hlenγ : γ.length ≤ q'.1.card := by
      rw [← List.length_map (f := Prod.snd), ← List.toFinset_card_of_nodup hnd]
      exact Finset.card_le_card fun u hu => (hp1 u (List.mem_toFinset.1 hu)).1
    exact c11_fuel_mono ord w _ q'.1 q'.2 γ (c11_fuel_len ord w _ q'.1 q'.2 γ hγ) _ (by omega)

end decomp

section rowz

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The inflated angular weight of a path `q :: Γ`, read from its first node `q` (the summand of
`Mrow` at the configuration rooted at `q`). -/
def c11_hw (d : ℕ) (b : V → ℝ) (a : ℝ) : List (Finset V × V) → ℝ
  | [] => 0
  | q :: Γ => ((d : ℝ)⁻¹) ^ Γ.length * Real.exp (a * Γ.length) *
      angProd G d b (SCGen.occf G b q.1 q.2) Γ

theorem c11_hw_nonneg (d : ℕ) (b : V → ℝ) (a : ℝ) (Γ : List (Finset V × V)) :
    0 ≤ c11_hw G d b a Γ := by
  cases Γ with
  | nil => exact le_rfl
  | cons q Γ =>
    simp only [c11_hw]
    exact mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)
      (c11_angProd_nonneg G d _ _)

theorem c11_mrow_nonneg (d : ℕ) (b : V → ℝ) (τ : ℝ) (ord : Finset V → V → List V)
    (T : Finset V) (x : V) (l : ℕ) (z : V) : 0 ≤ Mrow G d b τ ord T x l z := by
  unfold Mrow
  refine List.sum_nonneg fun y hy => ?_
  obtain ⟨Γ, -, rfl⟩ := List.mem_map.1 hy
  exact mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le) (c11_angProd_nonneg G d _ _)

theorem c11_bDisc_nonneg {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (τ : ℝ) : ∀ v, 0 ≤ bDisc b τ v :=
  fun v => mul_nonneg (hb v) (Real.exp_pos _).le

/-- **The row of the main block at a fixed target `z`** (k ≥ 2): omitting the first and last
steps, the interior weights are bounded by the inflated angular weights of the descent from the
first interior vertex, on the scales `[2^{k-1}, 2^{k+1})`, with the decay `e^{-h min(τ,1)(2^k-2)}`
read off the inflation. -/
theorem c11_row_z {d : ℕ} (hd : 2 ≤ d) {κ : DescCfg V} {x : V} (hκ : κ.Valid G d x) {k : ℕ}
    (hk : 2 ≤ k) (z : V) :
    (((SCGen.opaths κ.ord κ.T x z).filter
        (fun Γ => 2 ^ k ≤ Γ.length ∧ Γ.length < 2 ^ (k + 1))).map
        (intW G d (bDisc κ.b κ.τ))).sum ≤
      (d : ℝ)⁻¹ * Real.exp (-(SCAng.scH d * min κ.τ 1 * ((2 : ℝ) ^ k - 2))) *
        ∑ q ∈ (SCGen.kids (κ.T.erase x) (κ.ord κ.T x)).toFinset, ∑ w ∈ G.neighborFinset z,
          ∑ l ∈ Ico (2 ^ (k - 1)) (2 ^ (k + 1)), Mrow G d κ.b κ.τ κ.ord q.1 q.2 l w := by
  obtain ⟨-, hb, hτ, hord⟩ := hκ
  have hd0 : (0 : ℝ) < d := by have : (2 : ℝ) ≤ d := by exact_mod_cast hd
                               linarith
  have hb' := c11_bDisc_nonneg (fun v => (hb v).1) κ.τ
  set b' := bDisc κ.b κ.τ with hb'def
  set a := SCAng.scH d * min κ.τ 1 with ha
  have ha0 : 0 ≤ a := mul_nonneg (SCAng.scH_pos hd).le (le_min hτ zero_le_one)
  set E := (d : ℝ)⁻¹ * Real.exp (-(a * ((2 : ℝ) ^ k - 2))) with hE
  have hE0 : 0 ≤ E := mul_nonneg (by positivity) (Real.exp_pos _).le
  set kL := SCGen.kids (κ.T.erase x) (κ.ord κ.T x) with hkL
  set Lq : Finset V × V → V → List (List (Finset V × V)) := fun q w =>
    (SCGen.opaths κ.ord q.1 q.2 w).filter
      (fun Γ => 2 ^ (k - 1) ≤ Γ.length ∧ Γ.length < 2 ^ (k + 1)) with hLq
  set L' := kL.flatMap (fun q => (G.neighborFinset z).toList.flatMap
    (fun w => (Lq q w).map (fun Γ => q :: Γ))) with hL'
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hpow2 : 2 ≤ 2 ^ (k - 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpow4 : 4 ≤ 2 ^ k := by omega
  -- step 1: injection `Γ ↦ Γ.dropLast` into `L'`
  have step1 : (((SCGen.opaths κ.ord κ.T x z).filter
        (fun Γ => 2 ^ k ≤ Γ.length ∧ Γ.length < 2 ^ (k + 1))).map (intW G d b')).sum ≤
      (L'.map (fun Γ₀ => E * c11_hw G d b' a Γ₀)).sum := by
    refine c11_list_sum_le_of_inj _ _ _ _ List.dropLast
      ((c11_paths_nodup hord z _ κ.T x).filter _) ?_ ?_ ?_
      (fun y _ => mul_nonneg hE0 (c11_hw_nonneg G d b' a y))
    · intro Γ₁ h₁ Γ₂ h₂ he
      rw [List.mem_filter] at h₁ h₂
      have hl₁ : 2 ≤ Γ₁.length := by have := h₁.2; simp at this; omega
      have hl₂ : 2 ≤ Γ₂.length := by have := h₂.2; simp at this; omega
      obtain ⟨q₁, Γ₁'', r₁, w₁, rfl, hr₁, -, -, -⟩ := c11_decomp hord h₁.1 hl₁
      obtain ⟨q₂, Γ₂'', r₂, w₂, rfl, hr₂, -, -, -⟩ := c11_decomp hord h₂.1 hl₂
      rw [List.dropLast_concat, List.dropLast_concat] at he
      refine c11_path_inj hord z _ κ.T x _ _ h₁.1 h₂.1 ?_
      rw [he, List.map_append, List.map_append]
      simp [hr₁, hr₂]
    · intro Γ hΓ
      rw [List.mem_filter] at hΓ
      have hlen := hΓ.2
      simp only [decide_eq_true_eq] at hlen
      obtain ⟨q, Γ'', r, w, rfl, -, hq, hwz, hΓ''⟩ := c11_decomp hord hΓ.1 (by omega)
      rw [List.dropLast_concat]
      have hl : ((q :: Γ'') ++ [r]).length = Γ''.length + 2 := by simp
      rw [hl] at hlen
      rw [hL', List.mem_flatMap]
      refine ⟨q, hq, ?_⟩
      rw [List.mem_flatMap]
      refine ⟨w, Finset.mem_toList.2 ((mem_neighborFinset G z w).2 hwz.symm), ?_⟩
      rw [List.mem_map]
      refine ⟨Γ'', ?_, rfl⟩
      rw [hLq, List.mem_filter]
      refine ⟨hΓ'', ?_⟩
      simp only [decide_eq_true_eq]
      constructor <;> omega
    · intro Γ hΓ
      rw [List.mem_filter] at hΓ
      have hlen := hΓ.2
      simp only [decide_eq_true_eq] at hlen
      obtain ⟨q, Γ'', r, w, rfl, -, -, -, -⟩ := c11_decomp hord hΓ.1 (by omega)
      rw [List.dropLast_concat]
      have hl : ((q :: Γ'') ++ [r]).length = Γ''.length + 2 := by simp
      rw [hl] at hlen
      have hI := c11_intW_le G d hd0 hb' q Γ'' r
      have hlenR : (2 : ℝ) ^ k - 2 ≤ Γ''.length := by
        have : 2 ^ k ≤ Γ''.length + 2 := hlen.1
        have h' : ((2 ^ k : ℕ) : ℝ) ≤ ((Γ''.length + 2 : ℕ) : ℝ) := by exact_mod_cast this
        push_cast at h'
        linarith
      have hexp : Real.exp (-(a * Γ''.length)) ≤ Real.exp (-(a * ((2 : ℝ) ^ k - 2))) :=
        Real.exp_le_exp.2 (by nlinarith)
      have hw0 := c11_hw_nonneg G d b' a (q :: Γ'')
      have hsplit : ((d : ℝ)⁻¹) ^ Γ''.length * angProd G d b' (SCGen.occf G b' q.1 q.2) Γ'' =
          Real.exp (-(a * Γ''.length)) * c11_hw G d b' a (q :: Γ'') := by
        simp only [c11_hw]
        have : Real.exp (-(a * Γ''.length)) * Real.exp (a * Γ''.length) = 1 := by
          rw [← Real.exp_add]; simp
        calc ((d : ℝ)⁻¹) ^ Γ''.length * angProd G d b' (SCGen.occf G b' q.1 q.2) Γ''
            = (Real.exp (-(a * Γ''.length)) * Real.exp (a * Γ''.length)) *
                (((d : ℝ)⁻¹) ^ Γ''.length * angProd G d b' (SCGen.occf G b' q.1 q.2) Γ'') := by
              rw [this, one_mul]
          _ = _ := by ring
      calc intW G d b' ((q :: Γ'') ++ [r])
          ≤ (d : ℝ)⁻¹ * (Real.exp (-(a * Γ''.length)) * c11_hw G d b' a (q :: Γ'')) := by
            rw [← hsplit]; exact hI
        _ ≤ (d : ℝ)⁻¹ * (Real.exp (-(a * ((2 : ℝ) ^ k - 2))) * c11_hw G d b' a (q :: Γ'')) := by
            gcongr
        _ = E * c11_hw G d b' a (q :: Γ'') := by rw [hE]; ring
  -- step 2: evaluate the sum over `L'`
  have step2 : (L'.map (fun Γ₀ => E * c11_hw G d b' a Γ₀)).sum =
      E * ∑ q ∈ kL.toFinset, ∑ w ∈ G.neighborFinset z,
        ∑ l ∈ Ico (2 ^ (k - 1)) (2 ^ (k + 1)), Mrow G d κ.b κ.τ κ.ord q.1 q.2 l w := by
    have hinner : ∀ q w, (((Lq q w).map (fun Γ => q :: Γ)).map
        (fun Γ₀ => E * c11_hw G d b' a Γ₀)).sum =
        E * ∑ l ∈ Ico (2 ^ (k - 1)) (2 ^ (k + 1)), Mrow G d κ.b κ.τ κ.ord q.1 q.2 l w := by
      intro q w
      rw [List.map_map, hLq]
      simp only [Function.comp_def]
      rw [List.sum_map_mul_left, c11_sum_filter_Ico]
      refine congrArg (fun t : ℝ => E * t) ?_
      refine Finset.sum_congr rfl fun l _ => ?_
      unfold Mrow
      refine congrArg List.sum ?_
      refine List.map_congr_left fun Γ hΓ => ?_
      have hl : Γ.length = l := by simpa using (List.mem_filter.1 hΓ).2
      simp only [c11_hw]
      rw [hl]
    rw [hL', SCGen.sum_map_flatMap, ← List.sum_toFinset _ (c11_kids_nodup hord κ.T x),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [SCGen.sum_map_flatMap]
    simp_rw [hinner]
    rw [Finset.sum_map_toList, Finset.mul_sum]
  calc _ ≤ _ := step1
    _ = _ := step2
    _ = _ := by rw [hE, ha]

end rowz

section large

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem c11_qs_nonneg (d s : ℕ) (x : V) : 0 ≤ qs G d s x := by
  unfold qs
  refine mul_nonneg (by positivity) (Real.sSup_nonneg ?_)
  rintro _ ⟨κ, -, rfl⟩
  exact Finset.sum_nonneg fun z _ => sq_nonneg _

theorem c11_blockSq_le (d : ℕ) {κ : DescCfg V} {u : V} (hκ : κ.Valid G d u) {s : ℕ} (hs : 0 < s)
    (hbdd : BddAbove ((fun κ : DescCfg V => blockSq G d κ u s) '' {κ | κ.Valid G d u})) :
    blockSq G d κ u s ≤ s * qs G d s u := by
  unfold qs
  have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  rw [← mul_assoc, mul_one_div_cancel hs', one_mul]
  exact le_csSup hbdd ⟨κ, hκ, rfl⟩

/-- **(C11) on a dyadic block `k ≥ 2`, before the classification**: the squared row norm of the
interior weights on `2^k ≤ m < 2^{k+1}` is at most
`2(d+1)³d^{-2} e^{-h min(τ,1) 2^k} 2^k Σ_{u∼x} (q_{2^{k-1}}(u) + q_{2^k}(u))`. -/
theorem c11_large {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (hqs : ∀ (u : V) (s : ℕ),
      BddAbove ((fun κ : DescCfg V => blockSq G d κ u s) '' {κ | κ.Valid G d u}))
    {κ : DescCfg V} {x : V} (hκ : κ.Valid G d x) {k : ℕ} (hk : 2 ≤ k) :
    blockInt G d κ x k ≤ 2 * ((d : ℝ) + 1) ^ 3 * ((d : ℝ)⁻¹) ^ 2 *
      Real.exp (-(SCAng.scH d * min κ.τ 1 * 2 ^ k)) * 2 ^ k *
        ∑ u ∈ G.neighborFinset x, (qs G d (2 ^ (k - 1)) u + qs G d (2 ^ k) u) := by
  have hκ' := hκ
  obtain ⟨hxT, hb, hτ, hord⟩ := hκ
  have hd0 : (0 : ℝ) < d := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hrow := c11_row_z G hd hκ' hk
  set a := SCAng.scH d * min κ.τ 1 with ha
  have ha0 : 0 ≤ a := mul_nonneg (SCAng.scH_pos hd).le (le_min hτ zero_le_one)
  set E := (d : ℝ)⁻¹ * Real.exp (-(a * ((2 : ℝ) ^ k - 2))) with hE
  have hE0 : 0 ≤ E := mul_nonneg (by positivity) (Real.exp_pos _).le
  set K := (SCGen.kids (κ.T.erase x) (κ.ord κ.T x)).toFinset with hK
  set Y : Finset V × V → V → ℝ := fun q w =>
    ∑ l ∈ Ico (2 ^ (k - 1)) (2 ^ (k + 1)), Mrow G d κ.b κ.τ κ.ord q.1 q.2 l w with hY
  have hY0 : ∀ q w, 0 ≤ Y q w := fun q w =>
    Finset.sum_nonneg fun l _ => c11_mrow_nonneg G d _ _ _ _ _ _ _
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ']; congr 1; omega
  -- the number of children
  have hKcard : (K.card : ℝ) ≤ d + 1 := by
    have h1 : K.card ≤ (SCGen.kids (κ.T.erase x) (κ.ord κ.T x)).length := List.toFinset_card_le _
    rw [SCGen.length_kids] at h1
    have h2 : (κ.ord κ.T x).length ≤ (G.neighborFinset x).card := by
      rw [← List.toFinset_card_of_nodup (hord κ.T x).1]
      refine Finset.card_le_card fun u hu => ?_
      rw [List.mem_toFinset] at hu
      exact (mem_neighborFinset G x u).2 (((hord κ.T x).2 u).1 hu).2.2
    rw [card_neighborFinset_eq_degree] at h2
    have h3 := hdeg x
    have : K.card ≤ d + 1 := by omega
    exact_mod_cast this
  have hNcard : ∀ v, ((G.neighborFinset v).card : ℝ) ≤ d + 1 := fun v => by
    rw [card_neighborFinset_eq_degree]; exact_mod_cast hdeg v
  -- A: Cauchy–Schwarz at every target
  have hA : blockInt G d κ x k ≤
      E ^ 2 * ((d : ℝ) + 1) ^ 2 * ∑ q ∈ K, ∑ z, ∑ w ∈ G.neighborFinset z, Y q w ^ 2 := by
    unfold blockInt
    have hswap : E ^ 2 * ((d : ℝ) + 1) ^ 2 * ∑ q ∈ K, ∑ z, ∑ w ∈ G.neighborFinset z, Y q w ^ 2 =
        ∑ z, E ^ 2 * ((d : ℝ) + 1) ^ 2 * ∑ q ∈ K, ∑ w ∈ G.neighborFinset z, Y q w ^ 2 := by
      rw [Finset.sum_comm (s := K) (t := univ), Finset.mul_sum]
    rw [hswap]
    refine Finset.sum_le_sum fun z _ => ?_
    have h0 : 0 ≤ (((SCGen.opaths κ.ord κ.T x z).filter
        (fun Γ => 2 ^ k ≤ Γ.length ∧ Γ.length < 2 ^ (k + 1))).map
        (intW G d (bDisc κ.b κ.τ))).sum :=
      List.sum_nonneg fun y hy => by
        obtain ⟨Γ, -, rfl⟩ := List.mem_map.1 hy
        exact c11_intW_nonneg G d (c11_bDisc_nonneg (fun v => (hb v).1) κ.τ) Γ
    have h1 := hrow z
    have hS0 : 0 ≤ ∑ q ∈ K, ∑ w ∈ G.neighborFinset z, Y q w :=
      Finset.sum_nonneg fun q _ => Finset.sum_nonneg fun w _ => hY0 q w
    have h2 : (∑ q ∈ K, ∑ w ∈ G.neighborFinset z, Y q w) ^ 2 ≤
        ((K.card : ℝ) * (G.neighborFinset z).card) *
          ∑ q ∈ K, ∑ w ∈ G.neighborFinset z, Y q w ^ 2 := by
      rw [← Finset.sum_product' (f := fun q w => Y q w),
        ← Finset.sum_product' (f := fun q w => Y q w ^ 2)]
      have := sq_sum_le_card_mul_sum_sq (s := K ×ˢ G.neighborFinset z)
        (f := fun p => Y p.1 p.2)
      rwa [Finset.card_product, Nat.cast_mul] at this
    have h3 : ((K.card : ℝ) * (G.neighborFinset z).card) ≤ ((d : ℝ) + 1) ^ 2 := by
      rw [sq]
      exact mul_le_mul hKcard (hNcard z) (Nat.cast_nonneg _) (by positivity)
    have hT0 : 0 ≤ ∑ q ∈ K, ∑ w ∈ G.neighborFinset z, Y q w ^ 2 :=
      Finset.sum_nonneg fun q _ => Finset.sum_nonneg fun w _ => sq_nonneg _
    calc _ ≤ (E * ∑ q ∈ K, ∑ w ∈ G.neighborFinset z, Y q w) ^ 2 :=
          pow_le_pow_left₀ h0 h1 2
      _ = E ^ 2 * (∑ q ∈ K, ∑ w ∈ G.neighborFinset z, Y q w) ^ 2 := by ring
      _ ≤ E ^ 2 * (((K.card : ℝ) * (G.neighborFinset z).card) *
            ∑ q ∈ K, ∑ w ∈ G.neighborFinset z, Y q w ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ ≤ E ^ 2 * (((d : ℝ) + 1) ^ 2 * ∑ q ∈ K, ∑ w ∈ G.neighborFinset z, Y q w ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 hT0) (sq_nonneg _)
      _ = _ := by ring
  -- B: the last step (each `w` has at most `d+1` neighbours `z`)
  have hB : ∀ q, ∑ z, ∑ w ∈ G.neighborFinset z, Y q w ^ 2 ≤ ((d : ℝ) + 1) * ∑ w, Y q w ^ 2 := by
    intro q
    rw [SCGen.sum_nbr_swap G (fun _ w => Y q w ^ 2), Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hNcard w) (sq_nonneg _)
  -- C: the two scales at the first interior vertex
  have hC : ∀ q ∈ K, ∑ w, Y q w ^ 2 ≤
      2 * 2 ^ k * (qs G d (2 ^ (k - 1)) q.2 + qs G d (2 ^ k) q.2) := by
    intro q hq
    rw [List.mem_toFinset] at hq
    have hv : (⟨q.1, κ.b, κ.τ, κ.ord⟩ : DescCfg V).Valid G d q.2 :=
      ⟨(c11_kid_props hord hq).1, hb, hτ, hord⟩
    have hb1 := c11_blockSq_le G d hv (s := 2 ^ (k - 1)) (by positivity) (hqs q.2 _)
    have hb2 := c11_blockSq_le G d hv (s := 2 ^ k) (by positivity) (hqs q.2 _)
    have e1 : blockSq G d ⟨q.1, κ.b, κ.τ, κ.ord⟩ q.2 (2 ^ (k - 1)) =
        ∑ w, (∑ l ∈ Ico (2 ^ (k - 1)) (2 ^ k), Mrow G d κ.b κ.τ κ.ord q.1 q.2 l w) ^ 2 := by
      unfold blockSq; rw [← hpow]
    have e2 : blockSq G d ⟨q.1, κ.b, κ.τ, κ.ord⟩ q.2 (2 ^ k) =
        ∑ w, (∑ l ∈ Ico (2 ^ k) (2 ^ (k + 1)), Mrow G d κ.b κ.τ κ.ord q.1 q.2 l w) ^ 2 := by
      unfold blockSq; rw [← pow_succ']
    have hsplit : ∀ w, Y q w = ∑ l ∈ Ico (2 ^ (k - 1)) (2 ^ k), Mrow G d κ.b κ.τ κ.ord q.1 q.2 l w +
        ∑ l ∈ Ico (2 ^ k) (2 ^ (k + 1)), Mrow G d κ.b κ.τ κ.ord q.1 q.2 l w := by
      intro w
      rw [hY]
      exact (Finset.sum_Ico_consecutive _ (Nat.pow_le_pow_right (by norm_num) (by omega))
        (Nat.pow_le_pow_right (by norm_num) (by omega))).symm
    have hsq : ∀ w, Y q w ^ 2 ≤
        2 * ((∑ l ∈ Ico (2 ^ (k - 1)) (2 ^ k), Mrow G d κ.b κ.τ κ.ord q.1 q.2 l w) ^ 2 +
          (∑ l ∈ Ico (2 ^ k) (2 ^ (k + 1)), Mrow G d κ.b κ.τ κ.ord q.1 q.2 l w) ^ 2) := by
      intro w
      rw [hsplit w]
      nlinarith [sq_nonneg ((∑ l ∈ Ico (2 ^ (k - 1)) (2 ^ k), Mrow G d κ.b κ.τ κ.ord q.1 q.2 l w) -
        (∑ l ∈ Ico (2 ^ k) (2 ^ (k + 1)), Mrow G d κ.b κ.τ κ.ord q.1 q.2 l w))]
    have hq1 := c11_qs_nonneg G d (2 ^ (k - 1)) q.2
    have hq2 := c11_qs_nonneg G d (2 ^ k) q.2
    have hpk : ((2 ^ (k - 1) : ℕ) : ℝ) ≤ 2 ^ k := by
      push_cast
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    calc ∑ w, Y q w ^ 2 ≤ ∑ w, 2 * ((∑ l ∈ Ico (2 ^ (k - 1)) (2 ^ k),
            Mrow G d κ.b κ.τ κ.ord q.1 q.2 l w) ^ 2 +
          (∑ l ∈ Ico (2 ^ k) (2 ^ (k + 1)), Mrow G d κ.b κ.τ κ.ord q.1 q.2 l w) ^ 2) :=
          Finset.sum_le_sum fun w _ => hsq w
      _ = 2 * (blockSq G d ⟨q.1, κ.b, κ.τ, κ.ord⟩ q.2 (2 ^ (k - 1)) +
            blockSq G d ⟨q.1, κ.b, κ.τ, κ.ord⟩ q.2 (2 ^ k)) := by
          rw [e1, e2, ← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ 2 * (((2 ^ (k - 1) : ℕ) : ℝ) * qs G d (2 ^ (k - 1)) q.2 +
            ((2 ^ k : ℕ) : ℝ) * qs G d (2 ^ k) q.2) := by linarith
      _ ≤ 2 * ((2 : ℝ) ^ k * qs G d (2 ^ (k - 1)) q.2 + (2 : ℝ) ^ k * qs G d (2 ^ k) q.2) := by
          have : (((2 ^ k : ℕ) : ℝ)) = (2 : ℝ) ^ k := by push_cast; ring
          rw [this]
          nlinarith
      _ = 2 * 2 ^ k * (qs G d (2 ^ (k - 1)) q.2 + qs G d (2 ^ k) q.2) := by ring
  -- D: children are distinct neighbours of `x`
  have hD : ∑ q ∈ K, (qs G d (2 ^ (k - 1)) q.2 + qs G d (2 ^ k) q.2) ≤
      ∑ u ∈ G.neighborFinset x, (qs G d (2 ^ (k - 1)) u + qs G d (2 ^ k) u) := by
    have hinj : Set.InjOn Prod.snd (K : Set (Finset V × V)) := by
      intro q₁ h₁ q₂ h₂ he
      have hnd : ((SCGen.kids (κ.T.erase x) (κ.ord κ.T x)).map Prod.snd).Nodup := by
        rw [c11_kids_snd]; exact (hord κ.T x).1
      exact List.inj_on_of_nodup_map hnd (List.mem_toFinset.1 h₁) (List.mem_toFinset.1 h₂) he
    rw [← Finset.sum_image (f := fun u => qs G d (2 ^ (k - 1)) u + qs G d (2 ^ k) u) hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun u _ _ =>
      add_nonneg (c11_qs_nonneg G d _ u) (c11_qs_nonneg G d _ u)
    intro u hu
    rw [Finset.mem_image] at hu
    obtain ⟨q, hq, rfl⟩ := hu
    exact (mem_neighborFinset G x q.2).2 (c11_kid_props hord (List.mem_toFinset.1 hq)).2.1
  -- E: the decay
  have hE2 : E ^ 2 ≤ ((d : ℝ)⁻¹) ^ 2 * Real.exp (-(a * 2 ^ k)) := by
    rw [hE, mul_pow, ← Real.exp_nat_mul]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have h4 : (4 : ℝ) ≤ 2 ^ k := by
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
    push_cast
    nlinarith
  have hQ0 : 0 ≤ ∑ u ∈ G.neighborFinset x, (qs G d (2 ^ (k - 1)) u + qs G d (2 ^ k) u) :=
    Finset.sum_nonneg fun u _ => add_nonneg (c11_qs_nonneg G d _ u) (c11_qs_nonneg G d _ u)
  have hK0 : 0 ≤ ∑ q ∈ K, (qs G d (2 ^ (k - 1)) q.2 + qs G d (2 ^ k) q.2) :=
    Finset.sum_nonneg fun q _ => add_nonneg (c11_qs_nonneg G d _ _) (c11_qs_nonneg G d _ _)
  calc blockInt G d κ x k
      ≤ E ^ 2 * ((d : ℝ) + 1) ^ 2 * ∑ q ∈ K, ∑ z, ∑ w ∈ G.neighborFinset z, Y q w ^ 2 := hA
    _ ≤ E ^ 2 * ((d : ℝ) + 1) ^ 2 *
          ∑ q ∈ K, ((d : ℝ) + 1) * (2 * 2 ^ k * (qs G d (2 ^ (k - 1)) q.2 + qs G d (2 ^ k) q.2)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q hq => ?_) (by positivity)
        exact (hB q).trans (mul_le_mul_of_nonneg_left (hC q hq) (by positivity))
    _ = E ^ 2 * (2 * ((d : ℝ) + 1) ^ 3 * 2 ^ k) *
          ∑ q ∈ K, (qs G d (2 ^ (k - 1)) q.2 + qs G d (2 ^ k) q.2) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
    _ ≤ (((d : ℝ)⁻¹) ^ 2 * Real.exp (-(a * 2 ^ k))) * (2 * ((d : ℝ) + 1) ^ 3 * 2 ^ k) *
          ∑ u ∈ G.neighborFinset x, (qs G d (2 ^ (k - 1)) u + qs G d (2 ^ k) u) := by
        gcongr
    _ = _ := by ring

end large

section pot

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem c11_Vs_nonneg (d : ℕ) (A M : ℝ) (s : ℕ) (u : V) : 0 ≤ Vs G d A M s u := by
  unfold Vs
  split_ifs
  · exact c11_qs_nonneg G d s u
  · exact le_rfl

theorem c11_V'r_nonneg (d : ℕ) (A M : ℝ) (k : ℕ) (x : V) : 0 ≤ V'r G d A M k x := by
  unfold V'r
  split_ifs
  · exact Finset.sum_nonneg fun u _ => add_nonneg (c11_Vs_nonneg G d A M _ u)
      (c11_Vs_nonneg G d A M _ u)
  · exact le_rfl

theorem c11_V'fun_nonneg (d : ℕ) (A M : ℝ) (x : V) : 0 ≤ V'fun G d A M x :=
  Finset.sum_nonneg fun k _ => c11_V'r_nonneg G d A M k x

theorem c11_Vfun_nonneg (d : ℕ) (A M : ℝ) (x : V) : 0 ≤ Vfun G d A M x :=
  Finset.sum_nonneg fun _ _ => c11_Vs_nonneg G d A M _ x

/-- Scales beyond `|V|` carry no descent path, so `q_s = 0` there. -/
theorem c11_qs_top (d : ℕ) (u : V) {s : ℕ} (hs : Fintype.card V < s) : qs G d s u = 0 := by
  refine le_antisymm ?_ (c11_qs_nonneg G d s u)
  unfold qs
  refine mul_nonpos_of_nonneg_of_nonpos (by positivity) (Real.sSup_nonpos ?_)
  rintro _ ⟨κ, -, rfl⟩
  unfold blockSq
  refine le_of_eq (Finset.sum_eq_zero fun z _ => ?_)
  have h0 : ∀ l ∈ Ico s (2 * s), Mrow G d κ.b κ.τ κ.ord κ.T u l z = 0 := by
    intro l hl
    rw [Finset.mem_Ico] at hl
    unfold Mrow
    have hnil : (SCGen.opaths κ.ord κ.T u z).filter (fun Γ => Γ.length = l) = [] := by
      rw [List.filter_eq_nil_iff]
      intro Γ hΓ
      have h1 := c11_len_lt κ.ord z _ κ.T u Γ hΓ
      have h2 := Finset.card_le_univ κ.T
      simp only [decide_eq_true_eq]
      omega
    rw [hnil]
    rfl
  rw [Finset.sum_congr rfl h0]
  simp

theorem c11_Vs_top (d : ℕ) (A M : ℝ) (u : V) :
    Vs G d A M (2 ^ (Fintype.card V + 1)) u = 0 := by
  have hlt : Fintype.card V < 2 ^ (Fintype.card V + 1) := by
    have := (Nat.lt_two_pow_self (n := Fintype.card V + 1))
    omega
  unfold Vs
  rw [c11_qs_top G d u hlt]
  simp

/-- `V' ≤ 2 Σ_{u∼x} V(u)`: each dyadic scale of `V` enters `V'` at most twice. -/
theorem c11_V'fun_le (d : ℕ) (A M : ℝ) (x : V) :
    V'fun G d A M x ≤ 2 * ∑ u ∈ G.neighborFinset x, Vfun G d A M u := by
  unfold V'fun
  set N := Fintype.card V with hN
  rw [show N + 2 = N + 1 + 1 from rfl, Finset.sum_range_succ', Finset.sum_range_succ']
  have hr0 : V'r G d A M 0 x = 0 := by unfold V'r; simp
  have hr1 : V'r G d A M (0 + 1) x = 0 := by unfold V'r; simp
  rw [hr0, hr1, add_zero, add_zero]
  have hr : ∀ k, V'r G d A M (k + 1 + 1) x =
      ∑ u ∈ G.neighborFinset x, (Vs G d A M (2 ^ (k + 1)) u + Vs G d A M (2 ^ (k + 2)) u) := by
    intro k
    unfold V'r
    rw [if_pos (by omega), show k + 1 + 1 - 1 = k + 1 from rfl, show k + 1 + 1 = k + 2 from rfl]
  simp_rw [hr]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ => ?_
  set f : ℕ → ℝ := fun j => Vs G d A M (2 ^ j) u with hf
  have hf0 : ∀ j, 0 ≤ f j := fun j => c11_Vs_nonneg G d A M _ u
  have hfN : f (N + 1) = 0 := c11_Vs_top G d A M u
  have hV : Vfun G d A M u = ∑ j ∈ range (N + 1), f j := rfl
  have e1 : ∑ j ∈ range (N + 1), f j = ∑ j ∈ range N, f (j + 1) + f 0 :=
    Finset.sum_range_succ' _ _
  have e2 : ∑ j ∈ range (N + 1), f (j + 1) = ∑ j ∈ range N, f (j + 1 + 1) + f (0 + 1) :=
    Finset.sum_range_succ' (fun j => f (j + 1)) _
  have e3 : ∑ j ∈ range (N + 1 + 1), f j = ∑ j ∈ range (N + 1), f (j + 1) + f 0 :=
    Finset.sum_range_succ' _ _
  have e4 : ∑ j ∈ range (N + 1 + 1), f j = ∑ j ∈ range (N + 1), f j + f (N + 1) :=
    Finset.sum_range_succ _ _
  rw [Finset.sum_add_distrib]
  have e5 : ∑ k ∈ range N, Vs G d A M (2 ^ (k + 1)) u = ∑ j ∈ range N, f (j + 1) := rfl
  have e6 : ∑ k ∈ range N, Vs G d A M (2 ^ (k + 2)) u = ∑ j ∈ range N, f (j + 1 + 1) := rfl
  rw [e5, e6, hV]
  have := hf0 0
  have := hf0 (0 + 1)
  linarith

/-- **Neighbour sums keep a bounded Green potential** (copied from `potLe_ball`'s file,
`potLe_ball_nbrSum_le`, itself adapted from `SCTransport.green_nbrSum_le`). -/
theorem c11_nbrSum_le {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {B : ℝ}
    (hB : ∀ x, ∑ y, Walks.greenFn G d x y ^ 2 ≤ B) (g : V → ℝ) (hg : ∀ v, 0 ≤ g v) (x : V) :
    ∑ v, Walks.greenFn G d x v * ∑ y ∈ G.neighborFinset v, g y ≤
      ((d : ℝ) + 1) * ((d : ℝ) + Real.sqrt B) * ∑ y, Walks.greenFn G d x y * g y := by
  have hswap : ∑ v, Walks.greenFn G d x v * ∑ y ∈ G.neighborFinset v, g y =
      ∑ y, g y * ∑ v ∈ G.neighborFinset y, Walks.greenFn G d x v := by
    simp_rw [Finset.mul_sum]
    rw [SCGen.sum_nbr_swap G (fun v y => Walks.greenFn G d x v * g y)]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun v _ => ?_
    ring
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  have hcmp : ∀ v ∈ G.neighborFinset y,
      Walks.greenFn G d x v ≤ ((d : ℝ) + Real.sqrt B) * Walks.greenFn G d x y := by
    intro v hv
    rw [SimpleGraph.mem_neighborFinset] at hv
    rw [Walks.greenFn_symm G d x v, Walks.greenFn_symm G d x y]
    exact SCGreen.nbr_green_le hd hB hv.symm x
  have hsum : ∑ v ∈ G.neighborFinset y, Walks.greenFn G d x v ≤
      (G.neighborFinset y).card * (((d : ℝ) + Real.sqrt B) * Walks.greenFn G d x y) := by
    have := Finset.sum_le_sum hcmp
    simpa [Finset.sum_const, nsmul_eq_mul] using this
  have hcard : ((G.neighborFinset y).card : ℝ) ≤ (d : ℝ) + 1 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; exact_mod_cast hdeg y
  have hG0 : 0 ≤ Walks.greenFn G d x y := Walks.greenFn_nonneg G d x y
  calc g y * ∑ v ∈ G.neighborFinset y, Walks.greenFn G d x v
      ≤ g y * ((G.neighborFinset y).card * (((d : ℝ) + Real.sqrt B) * Walks.greenFn G d x y)) :=
        mul_le_mul_of_nonneg_left hsum (hg y)
    _ ≤ g y * (((d : ℝ) + 1) * (((d : ℝ) + Real.sqrt B) * Walks.greenFn G d x y)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard (by positivity)) (hg y)
    _ = ((d : ℝ) + 1) * ((d : ℝ) + Real.sqrt B) * (Walks.greenFn G d x y * g y) := by ring

/-- `‖V'‖_G ≤ 2(d+1)(d+√B)‖V‖_G`. -/
theorem c11_potLe {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {B : ℝ}
    (hB : ∀ x, ∑ y, Walks.greenFn G d x y ^ 2 ≤ B) (A M : ℝ) {K : ℝ}
    (hK : PotLe G d (Vfun G d A M) K) :
    PotLe G d (V'fun G d A M) (2 * (((d : ℝ) + 1) * ((d : ℝ) + Real.sqrt B)) * K) := by
  intro a
  calc ∑ y, Walks.greenFn G d a y * V'fun G d A M y
      ≤ ∑ y, Walks.greenFn G d a y * (2 * ∑ u ∈ G.neighborFinset y, Vfun G d A M u) :=
        Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (c11_V'fun_le G d A M y) (Walks.greenFn_nonneg G d a y)
    _ = 2 * ∑ y, Walks.greenFn G d a y * ∑ u ∈ G.neighborFinset y, Vfun G d A M u := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
    _ ≤ 2 * (((d : ℝ) + 1) * ((d : ℝ) + Real.sqrt B) *
          ∑ y, Walks.greenFn G d a y * Vfun G d A M y) :=
        mul_le_mul_of_nonneg_left
          (c11_nbrSum_le G hd hdeg hB _ (fun u => c11_Vfun_nonneg G d A M u) a) (by norm_num)
    _ ≤ 2 * (((d : ℝ) + 1) * ((d : ℝ) + Real.sqrt B) * K) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hK a) (by positivity))
          (by norm_num)
    _ = _ := by ring

theorem c11_cycleSum_nonneg (d : ℕ) (y : V) : 0 ≤ cycleSum G d y := by
  unfold cycleSum
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ =>
    mul_nonneg (by positivity) (Walks.greenTail_nonneg G d 2 u y))

theorem c11_ball_sub {x u : V} (hxu : G.Adj x u) (R : ℕ) : ballG G u R ⊆ ballG G x (R + 1) := by
  intro y hy
  simp only [ballG, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
  obtain ⟨p, hp⟩ := hy
  exact ⟨SimpleGraph.Walk.cons hxu p, by simp [hp]⟩

end pot

section approx

/-- `V'` is approximable by cycles when `V` is (`V' ≤ 2 Σ_{u∼·} V(u)`; the balls grow by one). -/
theorem c11_approx {d : ℕ} (hd : 2 ≤ d) {B : ℝ}
    (hB : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ x : V, ∑ y, Walks.greenFn G d x y ^ 2 ≤ B)
    (A M : ℝ) (hV : ApproxCyc d (fun _V _ _ G _ (_ : Unit) => Vfun G d A M)) :
    ApproxCyc d (fun _V _ _ G _ (_ : Unit) => V'fun G d A M) := by
  intro ε hε
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set K₁ := 2 * (((d : ℝ) + 1) * ((d : ℝ) + Real.sqrt B)) with hK₁
  have hK : 0 < K₁ := by positivity
  obtain ⟨Cε, R, h⟩ := hV (ε / K₁) (div_pos hε hK)
  refine ⟨2 * ((d : ℝ) + 1) * max Cε 0, R + 1, fun V _ _ G _ hdeg i => ?_⟩
  obtain ⟨e, he0, hepot, hle⟩ := h V G hdeg i
  refine ⟨fun x => 2 * ∑ u ∈ G.neighborFinset x, e u,
    fun x => mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ => he0 u), ?_, ?_⟩
  · intro a
    calc ∑ y, Walks.greenFn G d a y * (2 * ∑ u ∈ G.neighborFinset y, e u)
        = 2 * ∑ y, Walks.greenFn G d a y * ∑ u ∈ G.neighborFinset y, e u := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
      _ ≤ 2 * (((d : ℝ) + 1) * ((d : ℝ) + Real.sqrt B) * ∑ y, Walks.greenFn G d a y * e y) :=
          mul_le_mul_of_nonneg_left
            (c11_nbrSum_le G (by omega) hdeg (hB V G hdeg) e he0 a) (by norm_num)
      _ ≤ 2 * (((d : ℝ) + 1) * ((d : ℝ) + Real.sqrt B) * (ε / K₁)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hepot a) (by positivity))
            (by norm_num)
      _ = ε := by rw [hK₁]; field_simp
  · intro x
    have hD0 : ∀ y, 0 ≤ cycleSum G d y := c11_cycleSum_nonneg G d
    set S := ∑ y ∈ ballG G x (R + 1), cycleSum G d y with hS
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun y _ => hD0 y
    have hu : ∀ u ∈ G.neighborFinset x, Vfun G d A M u ≤ max Cε 0 * S + e u := by
      intro u hu
      have h1 : Vfun G d A M u ≤ Cε * ∑ y ∈ ballG G u R, cycleSum G d y + e u := hle u
      have h2 : ∑ y ∈ ballG G u R, cycleSum G d y ≤ S :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (c11_ball_sub G ((mem_neighborFinset G x u).1 hu) R) fun y _ _ => hD0 y
      have h3 : 0 ≤ ∑ y ∈ ballG G u R, cycleSum G d y := Finset.sum_nonneg fun y _ => hD0 y
      have h4 : Cε * ∑ y ∈ ballG G u R, cycleSum G d y ≤
          max Cε 0 * ∑ y ∈ ballG G u R, cycleSum G d y :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) h3
      have h5 : max Cε 0 * ∑ y ∈ ballG G u R, cycleSum G d y ≤ max Cε 0 * S :=
        mul_le_mul_of_nonneg_left h2 (le_max_right _ _)
      linarith
    have hcard : ((G.neighborFinset x).card : ℝ) ≤ d + 1 := by
      rw [card_neighborFinset_eq_degree]; exact_mod_cast hdeg x
    have hmS : 0 ≤ max Cε 0 * S := mul_nonneg (le_max_right _ _) hS0
    calc V'fun G d A M x ≤ 2 * ∑ u ∈ G.neighborFinset x, Vfun G d A M u := c11_V'fun_le G d A M x
      _ ≤ 2 * ∑ u ∈ G.neighborFinset x, (max Cε 0 * S + e u) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hu) (by norm_num)
      _ = 2 * (((G.neighborFinset x).card : ℝ) * (max Cε 0 * S)) +
            2 * ∑ u ∈ G.neighborFinset x, e u := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 2 * (((d : ℝ) + 1) * (max Cε 0 * S)) + 2 * ∑ u ∈ G.neighborFinset x, e u := by
          gcongr
      _ = 2 * ((d : ℝ) + 1) * max Cε 0 * S + 2 * ∑ u ∈ G.neighborFinset x, e u := by ring

end approx

section block

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem c11_Vs_pos_ge {d : ℕ} {A M : ℝ} {s : ℕ} {u : V} (h : 0 < Vs G d A M s u) :
    M * (s : ℝ) ^ (-A) ≤ Vs G d A M s u := by
  unfold Vs at h ⊢
  split_ifs at h ⊢ with hc
  · exact hc
  · exact absurd h (lt_irrefl 0)

theorem c11_qs_le_Vs {d : ℕ} {A M : ℝ} (hM : 0 ≤ M) (s : ℕ) (u : V) :
    qs G d s u ≤ Vs G d A M s u + M * (s : ℝ) ^ (-A) := by
  have h0 : 0 ≤ M * (s : ℝ) ^ (-A) := mul_nonneg hM (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  unfold Vs
  split_ifs with hc
  · linarith
  · have := not_le.1 hc; linarith

/-- **The initial scales** `k ∈ {0, 1}` (counted as small): by the fixed-length bound
(`H_intW_sq_le`) with `f` the row itself, each length costs `≤ C_I √B`. -/
theorem c11_init {d : ℕ} {cI CI B : ℝ} (hcI : 0 < cI) (hCI : 0 ≤ CI)
    (hI : ∀ (κ : DescCfg V) (x : V), κ.Valid G d x → ∀ (l : ℕ) (f : V → ℝ),
      (∑ z, intRow G d κ x l z * f z) ^ 2 ≤
        CI * Real.exp (-(cI * min κ.τ 1 * l)) * ∑ z, Walks.greenLen G d l x z * f z ^ 2)
    (hB : ∀ x, ∑ y, Walks.greenFn G d x y ^ 2 ≤ B)
    {κ : DescCfg V} {x : V} (hκ : κ.Valid G d x) {k : ℕ} (hk : k < 2) :
    blockInt G d κ x k ≤ 4 * (CI * Real.sqrt B) := by
  have hτ := hκ.2.2.1
  have hrow : ∀ l, ∑ z, intRow G d κ x l z ^ 2 ≤ CI * Real.sqrt B := by
    intro l
    set S := ∑ z, intRow G d κ x l z ^ 2 with hS
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun z _ => sq_nonneg _
    have h := hI κ x hκ l (intRow G d κ x l)
    have hlhs : ∑ z, intRow G d κ x l z * intRow G d κ x l z = S :=
      Finset.sum_congr rfl fun z _ => (sq _).symm
    rw [hlhs] at h
    have hG : ∀ z, Walks.greenLen G d l x z ≤ Real.sqrt B := by
      intro z
      have h1 : Walks.greenLen G d l x z ≤ Walks.greenFn G d x z :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _
      have h2 : Walks.greenFn G d x z ^ 2 ≤ B :=
        (Finset.single_le_sum (fun y _ => sq_nonneg (Walks.greenFn G d x y))
          (Finset.mem_univ z)).trans (hB x)
      exact h1.trans ((le_abs_self _).trans (Real.abs_le_sqrt h2))
    have hsum : ∑ z, Walks.greenLen G d l x z * intRow G d κ x l z ^ 2 ≤ Real.sqrt B * S := by
      rw [hS, Finset.mul_sum]
      exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (hG z) (sq_nonneg _)
    have hexp : Real.exp (-(cI * min κ.τ 1 * l)) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_nonpos]
      exact mul_nonneg (mul_nonneg hcI.le (le_min hτ zero_le_one)) (Nat.cast_nonneg _)
    have hsum0 : 0 ≤ ∑ z, Walks.greenLen G d l x z * intRow G d κ x l z ^ 2 :=
      Finset.sum_nonneg fun z _ => mul_nonneg
        (Finset.sum_nonneg fun _ _ => pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _)
        (sq_nonneg _)
    have hS2 : S ^ 2 ≤ CI * Real.sqrt B * S := by
      calc S ^ 2 ≤ CI * Real.exp (-(cI * min κ.τ 1 * l)) *
            ∑ z, Walks.greenLen G d l x z * intRow G d κ x l z ^ 2 := h
        _ ≤ CI * 1 * (Real.sqrt B * S) := by
            gcongr
        _ = CI * Real.sqrt B * S := by ring
    by_cases hS' : S = 0
    · rw [hS']; positivity
    · have hSpos : 0 < S := lt_of_le_of_ne hS0 (Ne.symm hS')
      exact le_of_mul_le_mul_right (by nlinarith : S * S ≤ (CI * Real.sqrt B) * S) hSpos
  unfold blockInt
  have hsplit : ∀ z, (((SCGen.opaths κ.ord κ.T x z).filter
      (fun Γ => 2 ^ k ≤ Γ.length ∧ Γ.length < 2 ^ (k + 1))).map
        (intW G d (bDisc κ.b κ.τ))).sum = ∑ l ∈ Ico (2 ^ k) (2 ^ (k + 1)), intRow G d κ x l z :=
    fun z => c11_sum_filter_Ico _ _ _ _
  rw [Finset.sum_congr rfl fun z _ => by rw [hsplit z]]
  have hcard : ((Ico (2 ^ k) (2 ^ (k + 1))).card : ℝ) ≤ 2 := by
    interval_cases k <;> simp
  have hc0 : (0 : ℝ) ≤ (Ico (2 ^ k) (2 ^ (k + 1))).card := Nat.cast_nonneg _
  have hP : 0 ≤ CI * Real.sqrt B := mul_nonneg hCI (Real.sqrt_nonneg _)
  calc ∑ z, (∑ l ∈ Ico (2 ^ k) (2 ^ (k + 1)), intRow G d κ x l z) ^ 2
      ≤ ∑ z, ((Ico (2 ^ k) (2 ^ (k + 1))).card : ℝ) *
          ∑ l ∈ Ico (2 ^ k) (2 ^ (k + 1)), intRow G d κ x l z ^ 2 :=
        Finset.sum_le_sum fun z _ => sq_sum_le_card_mul_sum_sq
    _ = ((Ico (2 ^ k) (2 ^ (k + 1))).card : ℝ) *
          ∑ l ∈ Ico (2 ^ k) (2 ^ (k + 1)), ∑ z, intRow G d κ x l z ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ ((Ico (2 ^ k) (2 ^ (k + 1))).card : ℝ) *
          ∑ l ∈ Ico (2 ^ k) (2 ^ (k + 1)), CI * Real.sqrt B :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => hrow l) hc0
    _ = ((Ico (2 ^ k) (2 ^ (k + 1))).card : ℝ) * ((Ico (2 ^ k) (2 ^ (k + 1))).card : ℝ) *
          (CI * Real.sqrt B) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ 2 * 2 * (CI * Real.sqrt B) := by gcongr
    _ = 4 * (CI * Real.sqrt B) := by ring

/-- **The classification on `k ≥ 2`** (exterior.tex Lemma `blockrows`: "Call the row large
precisely when this sum at its scale is positive"), with `A = 2J+1`. -/
theorem c11_classify {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (hqs : ∀ (u : V) (s : ℕ),
      BddAbove ((fun κ : DescCfg V => blockSq G d κ u s) '' {κ | κ.Valid G d u}))
    {J M : ℝ} (hJ : 0 < J) (hM : 0 < M) {κ : DescCfg V} {x : V} (hκ : κ.Valid G d x) {k : ℕ}
    (hk : 2 ≤ k) :
    blockInt G d κ x k ≤
      if IsLargeRow G d (2 * J + 1) M k x then
        (2 * ((d : ℝ) + 1) ^ 3 * ((d : ℝ)⁻¹) ^ 2 * (1 + ((d : ℝ) + 1) * ((2 : ℝ) ^ (2 * J + 1) + 1))) *
          Real.exp (-(SCAng.scH d * min κ.τ 1 * 2 ^ k)) * 2 ^ k * V'r G d (2 * J + 1) M k x
      else (2 * ((d : ℝ) + 1) ^ 3 * ((d : ℝ)⁻¹) ^ 2 * (((d : ℝ) + 1) * M * ((2 : ℝ) ^ (2 * J + 1) + 1))) *
          Real.exp (-(SCAng.scH d * min κ.τ 1 * 2 ^ k)) * ((2 : ℝ) ^ k) ^ (-(2 * J)) := by
  have hL := c11_large G hd hdeg hqs hκ hk
  set A := 2 * J + 1 with hAdef
  have hA : 0 < A := by linarith
  set C₀ := 2 * ((d : ℝ) + 1) ^ 3 * ((d : ℝ)⁻¹) ^ 2 with hC₀
  have hC₀0 : 0 ≤ C₀ := by positivity
  set ee := Real.exp (-(SCAng.scH d * min κ.τ 1 * 2 ^ k)) with hee
  have hee0 : 0 ≤ ee := (Real.exp_pos _).le
  set sR := (2 : ℝ) ^ k with hsR
  have hs0 : 0 < sR := by positivity
  set σ := (2 : ℝ) ^ (k - 1) with hσ
  have hσ0 : 0 < σ := by positivity
  have hsσ : sR = 2 * σ := by
    rw [hsR, hσ, ← pow_succ']; congr 1; omega
  set t2 := sR ^ (-A) with ht2
  set t1 := σ ^ (-A) with ht1
  have ht20 : 0 ≤ t2 := Real.rpow_nonneg hs0.le _
  have h2A : (1 : ℝ) ≤ (2 : ℝ) ^ A := Real.one_le_rpow (by norm_num) hA.le
  have ht : t1 = (2 : ℝ) ^ A * t2 := by
    rw [ht1, ht2, hsσ, Real.mul_rpow (by norm_num) hσ0.le, ← mul_assoc,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero, one_mul]
  have hcast1 : ((2 ^ (k - 1) : ℕ) : ℝ) = σ := by rw [hσ]; push_cast; rfl
  have hcast2 : ((2 ^ k : ℕ) : ℝ) = sR := by rw [hsR]; push_cast; rfl
  have hq1 : ∀ u, qs G d (2 ^ (k - 1)) u ≤ Vs G d A M (2 ^ (k - 1)) u + M * t1 := by
    intro u; have := c11_qs_le_Vs G (d := d) (A := A) hM.le (2 ^ (k - 1)) u; rwa [hcast1] at this
  have hq2 : ∀ u, qs G d (2 ^ k) u ≤ Vs G d A M (2 ^ k) u + M * t2 := by
    intro u; have := c11_qs_le_Vs G (d := d) (A := A) hM.le (2 ^ k) u; rwa [hcast2] at this
  have hV'r : V'r G d A M k x =
      ∑ u ∈ G.neighborFinset x, (Vs G d A M (2 ^ (k - 1)) u + Vs G d A M (2 ^ k) u) := by
    unfold V'r; rw [if_pos hk]
  have hcard : ((G.neighborFinset x).card : ℝ) ≤ d + 1 := by
    rw [card_neighborFinset_eq_degree]; exact_mod_cast hdeg x
  set Q := ∑ u ∈ G.neighborFinset x, (qs G d (2 ^ (k - 1)) u + qs G d (2 ^ k) u) with hQ
  have hQle : Q ≤ V'r G d A M k x + ((d : ℝ) + 1) * (M * ((2 : ℝ) ^ A + 1) * t2) := by
    have hMt : 0 ≤ M * ((2 : ℝ) ^ A + 1) * t2 := by positivity
    calc Q ≤ ∑ u ∈ G.neighborFinset x, ((Vs G d A M (2 ^ (k - 1)) u + Vs G d A M (2 ^ k) u) +
          M * ((2 : ℝ) ^ A + 1) * t2) := by
          refine Finset.sum_le_sum fun u _ => ?_
          have := hq1 u; have := hq2 u
          rw [ht] at *
          linarith
      _ = V'r G d A M k x + ((G.neighborFinset x).card : ℝ) * (M * ((2 : ℝ) ^ A + 1) * t2) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hV'r]
      _ ≤ _ := by gcongr
  have hpre : 0 ≤ C₀ * ee * sR := by positivity
  have hL' : blockInt G d κ x k ≤ C₀ * ee * sR * Q := by
    calc blockInt G d κ x k ≤ _ := hL
      _ = C₀ * ee * sR * Q := by rw [hC₀]
  split_ifs with hlarge
  · -- large rows: `V'_r(x) ≥ M r^{-A}`
    unfold IsLargeRow at hlarge
    have hpos : ∑ u ∈ G.neighborFinset x, (0 : ℝ) <
        ∑ u ∈ G.neighborFinset x, (Vs G d A M (2 ^ (k - 1)) u + Vs G d A M (2 ^ k) u) := by
      rw [Finset.sum_const_zero, ← hV'r]; exact hlarge
    obtain ⟨u, hu, hu'⟩ := Finset.exists_lt_of_sum_lt hpos
    have hv1 := c11_Vs_nonneg G d A M (2 ^ (k - 1)) u
    have hv2 := c11_Vs_nonneg G d A M (2 ^ k) u
    have hge : M * t2 ≤ Vs G d A M (2 ^ (k - 1)) u + Vs G d A M (2 ^ k) u := by
      rcases lt_or_ge 0 (Vs G d A M (2 ^ (k - 1)) u) with h1 | h1
      · have h3 := c11_Vs_pos_ge G h1
        rw [hcast1] at h3
        have : M * t2 ≤ M * t1 := by
          rw [ht]; exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left ht20 h2A) hM.le
        linarith
      · have h2 : 0 < Vs G d A M (2 ^ k) u := by linarith
        have h3 := c11_Vs_pos_ge G h2
        rw [hcast2] at h3
        linarith
    have hle : Vs G d A M (2 ^ (k - 1)) u + Vs G d A M (2 ^ k) u ≤ V'r G d A M k x := by
      rw [hV'r]
      exact Finset.single_le_sum (f := fun u => Vs G d A M (2 ^ (k - 1)) u + Vs G d A M (2 ^ k) u)
        (fun u _ => add_nonneg (c11_Vs_nonneg G d A M _ u) (c11_Vs_nonneg G d A M _ u)) hu
    have hVM : M * t2 ≤ V'r G d A M k x := hge.trans hle
    have hQ2 : Q ≤ (1 + ((d : ℝ) + 1) * ((2 : ℝ) ^ A + 1)) * V'r G d A M k x := by
      have h5 : ((d : ℝ) + 1) * (M * ((2 : ℝ) ^ A + 1) * t2) ≤
          ((d : ℝ) + 1) * ((2 : ℝ) ^ A + 1) * V'r G d A M k x := by
        have h6 : 0 ≤ ((d : ℝ) + 1) * ((2 : ℝ) ^ A + 1) := by positivity
        nlinarith
      nlinarith
    calc blockInt G d κ x k ≤ C₀ * ee * sR * Q := hL'
      _ ≤ C₀ * ee * sR * ((1 + ((d : ℝ) + 1) * ((2 : ℝ) ^ A + 1)) * V'r G d A M k x) :=
          mul_le_mul_of_nonneg_left hQ2 hpre
      _ = _ := by ring
  · -- small rows: `V'_r(x) = 0`
    unfold IsLargeRow at hlarge
    have hV0 : V'r G d A M k x = 0 :=
      le_antisymm (not_lt.1 hlarge) (c11_V'r_nonneg G d A M k x)
    rw [hV0, zero_add] at hQle
    have hst : sR * t2 = sR ^ (-(2 * J)) := by
      have h1 : sR ^ ((1 : ℝ) + -A) = sR ^ (1 : ℝ) * sR ^ (-A) := Real.rpow_add hs0 _ _
      rw [Real.rpow_one] at h1
      rw [ht2, ← h1]
      congr 1; rw [hAdef]; ring
    calc blockInt G d κ x k ≤ C₀ * ee * sR * Q := hL'
      _ ≤ C₀ * ee * sR * (((d : ℝ) + 1) * (M * ((2 : ℝ) ^ A + 1) * t2)) :=
          mul_le_mul_of_nonneg_left hQle hpre
      _ = C₀ * (((d : ℝ) + 1) * M * ((2 : ℝ) ^ A + 1)) * ee * (sR * t2) := by ring
      _ = _ := by rw [hst]

end block

/-! ### The node -/

/-- **[C11]** (clocks.md (C11): "For a dyadic main block `s ≤ m < 2s` the Euclidean row norm at `x`
is at most `C e^{-cts}√(s V'_s(x))` on large rows, `C_J e^{-cts} s^{-J}` otherwise. Here `J` is
arbitrary, `V' = Σ_s V'_s` is approximable by cycles and `‖V'‖_G ≤ C_J`"; observing.tex Lemma
`blockrows`), squared form, from the frozen `may_assume` inputs `c6`, `intW_sq_le`, `qs_bddAbove`.
Constants: `c = h = scH d` (the C5T inflation rate, before `J`), then `A = 2J+1`, `M` from (C6) at
`A`, `C = 2(d+1)³d^{-2}(1+(d+1)(2^A+1))`, `C_J = 2(d+1)(d+√B)C_V + 2(d+1)³d^{-2}(d+1)M(2^A+1)
+ 4C_I√B e^{2c}2^{2J}` (`B` the bubble bound of `Walks.green_square_sum`, `C_V` the (C6) potential
bound, `C_I` the `intW_sq_le` constant). -/
theorem c11 {d : ℕ} (hd : 2 ≤ d)
    (H_c6 : C6Stmt d)
    (H_intW_sq_le : IntWSqStmt d)
    (H_qs_bddAbove : QsBddStmt d) : ∃ c : ℝ, 0 < c ∧ ∀ J : ℝ, 0 < J →
    ∃ A M C CJ : ℝ, 0 < A ∧ 0 < M ∧ 0 ≤ C ∧ 0 ≤ CJ ∧
      (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → (∀ x, 0 ≤ V'fun G d A M x) ∧ PotLe G d (V'fun G d A M) CJ) ∧
      ApproxCyc d (fun _V _ _ G _ (_ : Unit) => V'fun G d A M) ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ (κ : DescCfg V) (x : V), κ.Valid G d x → ∀ k : ℕ,
          blockInt G d κ x k ≤
            if IsLargeRow G d A M k x then
              C * Real.exp (-(c * min κ.τ 1 * 2 ^ k)) * 2 ^ k * V'r G d A M k x
            else CJ * Real.exp (-(c * min κ.τ 1 * 2 ^ k)) * ((2 : ℝ) ^ k) ^ (-(2 * J)) := by
  obtain ⟨cI, CI, hcI, hCI, hI⟩ := H_intW_sq_le
  obtain ⟨B, hB⟩ := Walks.green_square_sum.{0} d hd
  have hc := SCAng.scH_pos hd
  refine ⟨SCAng.scH d, hc, fun J hJ => ?_⟩
  obtain ⟨M, C6, hM, hC6, hV, hVapp⟩ := H_c6 (2 * J + 1) (by linarith)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hA1 : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * J + 1) := Real.rpow_nonneg (by norm_num) _
  have hpot0 : 0 ≤ 2 * (((d : ℝ) + 1) * ((d : ℝ) + Real.sqrt B)) * C6 := by positivity
  have hsm0 : 0 ≤ 2 * ((d : ℝ) + 1) ^ 3 * ((d : ℝ)⁻¹) ^ 2 *
      (((d : ℝ) + 1) * M * ((2 : ℝ) ^ (2 * J + 1) + 1)) := by positivity
  have hin0 : 0 ≤ 4 * (CI * Real.sqrt B) * Real.exp (2 * SCAng.scH d) * (2 : ℝ) ^ (2 * J) := by
    have : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * J) := Real.rpow_nonneg (by norm_num) _
    positivity
  refine ⟨2 * J + 1, M,
    2 * ((d : ℝ) + 1) ^ 3 * ((d : ℝ)⁻¹) ^ 2 * (1 + ((d : ℝ) + 1) * ((2 : ℝ) ^ (2 * J + 1) + 1)),
    2 * (((d : ℝ) + 1) * ((d : ℝ) + Real.sqrt B)) * C6 +
      2 * ((d : ℝ) + 1) ^ 3 * ((d : ℝ)⁻¹) ^ 2 * (((d : ℝ) + 1) * M * ((2 : ℝ) ^ (2 * J + 1) + 1)) +
      4 * (CI * Real.sqrt B) * Real.exp (2 * SCAng.scH d) * (2 : ℝ) ^ (2 * J),
    by linarith, hM, by positivity, by linarith, ?_, c11_approx hd hB (2 * J + 1) M hVapp, ?_⟩
  · intro V _ _ G _ hdeg
    obtain ⟨-, hVpot⟩ := hV V G hdeg
    refine ⟨c11_V'fun_nonneg G d _ M, fun a => ?_⟩
    have h := c11_potLe G (by omega) hdeg (hB V G hdeg) (2 * J + 1) M hVpot a
    linarith
  · intro V _ _ G _ hdeg κ x hκ k
    have hX0 : 0 ≤ Real.exp (-(SCAng.scH d * min κ.τ 1 * 2 ^ k)) * ((2 : ℝ) ^ k) ^ (-(2 * J)) :=
      mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (by positivity) _)
    by_cases hk : 2 ≤ k
    · have h := c11_classify G hd hdeg (fun u s => H_qs_bddAbove G (by omega) u s) hJ hM hκ hk
      split_ifs at h ⊢ with hl
      · exact h
      · refine h.trans ?_
        rw [mul_assoc _ (Real.exp _), mul_assoc _ (Real.exp _)]
        exact mul_le_mul_of_nonneg_right (by linarith) hX0
    · have hk' : k < 2 := by omega
      have hnl : ¬ IsLargeRow G d (2 * J + 1) M k x := by
        unfold IsLargeRow V'r; rw [if_neg hk]; exact lt_irrefl 0
      rw [if_neg hnl]
      have h := c11_init G hcI hCI (hI V G hdeg) (hB V G hdeg) hκ hk'
      have hm0 : 0 ≤ min κ.τ 1 := le_min hκ.2.2.1 zero_le_one
      have hm1 : min κ.τ 1 ≤ 1 := min_le_right _ _
      have hpk0 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hpk : (2 : ℝ) ^ k ≤ 2 := by interval_cases k <;> norm_num
      have he1 : 1 ≤ Real.exp (2 * SCAng.scH d) * Real.exp (-(SCAng.scH d * min κ.τ 1 * 2 ^ k)) := by
        rw [← Real.exp_add]
        refine Real.one_le_exp ?_
        have : min κ.τ 1 * (2 : ℝ) ^ k ≤ 2 := by nlinarith
        nlinarith
      have hr1 : 1 ≤ (2 : ℝ) ^ (2 * J) * ((2 : ℝ) ^ k) ^ (-(2 * J)) := by
        have h1 : (2 : ℝ) ^ (-(2 * J)) ≤ ((2 : ℝ) ^ k) ^ (-(2 * J)) :=
          Real.rpow_le_rpow_of_nonpos hpk0 hpk (by linarith)
        have h2 : (2 : ℝ) ^ (2 * J) * (2 : ℝ) ^ (-(2 * J)) = 1 := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero]
        have h3 : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * J) := Real.rpow_nonneg (by norm_num) _
        nlinarith
      have hP : 0 ≤ 4 * (CI * Real.sqrt B) := by positivity
      have hstep : 4 * (CI * Real.sqrt B) ≤
          4 * (CI * Real.sqrt B) * Real.exp (2 * SCAng.scH d) * (2 : ℝ) ^ (2 * J) *
            (Real.exp (-(SCAng.scH d * min κ.τ 1 * 2 ^ k)) * ((2 : ℝ) ^ k) ^ (-(2 * J))) := by
        calc 4 * (CI * Real.sqrt B) = 4 * (CI * Real.sqrt B) * 1 * 1 := by ring
          _ ≤ 4 * (CI * Real.sqrt B) *
                (Real.exp (2 * SCAng.scH d) * Real.exp (-(SCAng.scH d * min κ.τ 1 * 2 ^ k))) *
                ((2 : ℝ) ^ (2 * J) * ((2 : ℝ) ^ k) ^ (-(2 * J))) :=
              mul_le_mul (mul_le_mul_of_nonneg_left he1 hP) hr1 zero_le_one
                (mul_nonneg hP (by positivity))
          _ = _ := by ring
      calc blockInt G d κ x k ≤ 4 * (CI * Real.sqrt B) := h
        _ ≤ _ := hstep
        _ ≤ (2 * (((d : ℝ) + 1) * ((d : ℝ) + Real.sqrt B)) * C6 +
              2 * ((d : ℝ) + 1) ^ 3 * ((d : ℝ)⁻¹) ^ 2 *
                (((d : ℝ) + 1) * M * ((2 : ℝ) ^ (2 * J + 1) + 1)) +
              4 * (CI * Real.sqrt B) * Real.exp (2 * SCAng.scH d) * (2 : ℝ) ^ (2 * J)) *
            (Real.exp (-(SCAng.scH d * min κ.τ 1 * 2 ^ k)) * ((2 : ℝ) ^ k) ^ (-(2 * J))) :=
            mul_le_mul_of_nonneg_right (by linarith) hX0
        _ = _ := by ring

/-- The same theorem under the name requested by the prover task. -/
theorem c11_proof {d : ℕ} (hd : 2 ≤ d)
    (H_c6 : C6Stmt d)
    (H_intW_sq_le : IntWSqStmt d)
    (H_qs_bddAbove : QsBddStmt d) : ∃ c : ℝ, 0 < c ∧ ∀ J : ℝ, 0 < J →
    ∃ A M C CJ : ℝ, 0 < A ∧ 0 < M ∧ 0 ≤ C ∧ 0 ≤ CJ ∧
      (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → (∀ x, 0 ≤ V'fun G d A M x) ∧ PotLe G d (V'fun G d A M) CJ) ∧
      ApproxCyc d (fun _V _ _ G _ (_ : Unit) => V'fun G d A M) ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ (κ : DescCfg V) (x : V), κ.Valid G d x → ∀ k : ℕ,
          blockInt G d κ x k ≤
            if IsLargeRow G d A M k x then
              C * Real.exp (-(c * min κ.τ 1 * 2 ^ k)) * 2 ^ k * V'r G d A M k x
            else CJ * Real.exp (-(c * min κ.τ 1 * 2 ^ k)) * ((2 : ℝ) ^ k) ^ (-(2 * J)) :=
  c11 hd H_c6 H_intW_sq_le H_qs_bddAbove

/-- The `may_assume` form consumed by `row_disc`. -/
theorem c11_asStmt {d : ℕ} (hd : 2 ≤ d) (H_c6 : C6Stmt d) (H_intW_sq_le : IntWSqStmt d)
    (H_qs_bddAbove : QsBddStmt d) : C11Stmt d :=
  c11 hd H_c6 H_intW_sq_le H_qs_bddAbove

end NP
end SCClkRows
end CritFPTAS
