import CritFPTAS.SCClkRowsDefsStmt
import CritFPTAS.WalksCycleA

/-!
# scclkrows node `intW_sq_le` ([INTERIOR-ROW], v1, review P1)

Frozen statement: `SCClkRowsNodes.lean:261` (`CritFPTAS.SCClkRows.N.intW_sq_le`); signature copied
from `frozen/scclkrows/plan/PlanSigs.lean`; design report `formalization/reports/SCCLKROWS-design.md`
§10.3, §11. `may_assume`: none. Node-file convention (report §11.2): namespace
`CritFPTAS.SCClkRows.NP`, main theorem `NP.intW_sq_le`; `NP.intW_sq_le_proof` is the same theorem
under the name requested by the prover task; `NP.intW_sq_le_asStmt : IntWSqStmt d` is the
`may_assume` form consumed by `c11` and `row_disc`; helpers prefixed `intW_sq_le_`.

Source (clocks.md §4): "For each fixed length the rows with weights `W` have the squared action
bound and the two operator estimates of §2, with the additional decay `C e^{-ctm}` in the operator
estimates. Omit the first and last steps and telescope, allowing a bounded constant for rows of
length at most two"; (C10) "`W` is `d^{-m}` times the product of `d p_j` over interior cavity sites
only".

## Constants

`c = 2·scH d = 1/(1+λ_c)` and `C = d(d+1)·e^{4 scH d}`, both depending on `d` only (chosen before
the graph, P16 rule 1).

## Proof

Write `p(q)` for the occupancy of a descent node `q = (T_h, v_h)` at the discounted activities
`b e^{-τ}`, `J(Γ) = ∏_{q ∈ Γ.dropLast} d p(q)` (so `intW Γ = d^{-|Γ|} J(Γ)`), `m = min(τ,1)` and
`ρ = e^{-2 scH m}`.

1. **Row inequality** (`intW_sq_le_row`). At a node `(R, v)` with at most `d` slots,
   `Σ_{children q} d·p(R,v)·p(q) ≤ ρ`. The parent occupancy is `parentOcc (b_v e^{-τ}) p⃗` of the
   padded child occupancies (`intW_sq_le_parentOcc`, from `SCGen.occf_self`, `SCGen.Zf_delete`,
   `SCGen.vacf_kids_prod`, `SCGen.sdiff_ord_eq_delN`); `SCAng.c5t_inflated` at `p̄ = λ_c/(1+λ_c)`
   and the power mean `SCAng.rowMean_le_one_of_le` (exponent `2 < p_*`) give
   `d⁻¹ Σ_i (e^{scH m} d √(P p_i))² ≤ 1`.
2. **Interior telescoping** (`intW_sq_le_mid`, induction on the fuel). Below the root (every node
   that is a child of some node has at most `d` slots: its parent is deleted,
   `intW_sq_le_len_kid`), for every `j`,
   `Σ_z Σ_{Γ from (R,v) to z, |Γ| = j+1} p(R,v)·d^{-(j+1)}·J(Γ)² ≤ ρ^j`: for `j = 0` the sum is at
   most `d·d⁻¹`; for `j = i+1`, `J(q::Γ') = d p(q) J(Γ')` splits off the row factor `d p(R,v) p(q)`.
   The endpoint factors `p(R,v)`, `p(last)` are bounded by one: this is the "omit the first and
   last steps" of the source.
3. **Root** (`intW_sq_le_root`). At the root (`≤ d+1` slots), `Σ_z Σ_{|Γ| = l} d^l intW(Γ)² ≤
   C ρ^l` (cases `l = 0, 1, ≥ 2`; `e^{4 scH} ρ² ≥ 1`).
4. **Paths** (`intW_sq_le_count`). A descent path `Γ` from `(T, x)` to `z` gives the simple
   `G`-path `x :: Γ.map snd` (`intW_sq_le_path_props`), injectively (`intW_sq_le_path_inj`: the
   vertex sequence determines the nodes, since slot lists are duplicate-free), and the path lists
   are duplicate-free (`intW_sq_le_paths_nodup`), so `d^{-l}·#{Γ : x → z, |Γ| = l} ≤ G_l(x,z)`
   (`Walks.sum_path_eq_sum_live`, `Walks.mem_pl`).
5. **Cauchy–Schwarz** over the pairs `(z, Γ)` (`Finset.sum_mul_sq_le_sq_mul_sq` on a `sigma`
   finset): `(Σ_z IW_l(x,z) f(z))² ≤ (Σ intW²)(Σ_z #{Γ} f(z)²) ≤ C ρ^l · Σ_z G_l(x,z) f(z)²`, and
   `ρ^l = e^{-c m l}`.

Reuse (exact names): `SCGen.opathsN`, `SCGen.opaths`, `SCGen.kids`, `SCGen.mem_kids`,
`SCGen.kids_root_mem`, `SCGen.length_kids`, `SCGen.IsSlotOrder`, `SCGen.sum_map_flatMap`,
`SCGen.prod_fin_pad`, `SCGen.occf_self`, `SCGen.occf_of_notMem`, `SCGen.Zf_delete`,
`SCGen.vacf_kids_prod`, `SCGen.sdiff_ord_eq_delN`, `SCGen.vacf_bounds`, `SCGen.one_le_Zf`
(SCGenOrdPath, frozen `sngen` v1); `SCAng.c5t_inflated`, `SCAng.rowMean_le_one_of_le`,
`SCAng.rowMean`, `SCAng.angW`, `SCAng.scH`, `SCAng.scH_pos`, `CritFPTAS.parentOcc`,
`CritFPTAS.lamc_pos` (root); `Walks.greenLen`, `Walks.pl`, `Walks.mem_pl`,
`Walks.sum_path_eq_sum_live` (root); the counting pattern of `SCGen.opState_len_le` (copied for the
list-node form in `intW_sq_le_len_kid`); Mathlib `Finset.sum_mul_sq_le_sq_mul_sq`,
`Finset.sum_sigma`, `List.sum_toFinset`, `List.nodup_flatMap`, `List.inj_on_of_nodup_map`,
`Finset.card_image_of_injOn`, `Real.exp_nat_mul`, `Real.sq_sqrt`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCClkRows

open Finset SimpleGraph

namespace NP

/-! ### List helpers -/

theorem intW_sq_le_sum_filter {α : Type*} (L : List α) (P : α → Prop) [DecidablePred P]
    (g : α → ℝ) :
    ((L.filter (fun a => decide (P a))).map g).sum = (L.map (fun a => if P a then g a else 0)).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    by_cases h : P a
    · simp [h, ih]
    · simp [h, ih]

theorem intW_sq_le_sum_comm {α ι : Type*} [Fintype ι] (L : List α) (g : α → ι → ℝ) :
    ∑ z, (L.map (fun q => g q z)).sum = (L.map (fun q => ∑ z, g q z)).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [List.sum_cons, Finset.sum_add_distrib, ih]

theorem intW_sq_le_sum_fin_pad {α : Type*} (g : α → ℝ) (L : List α) {k : ℕ} (hk : L.length ≤ k) :
    ∑ i : Fin k, ((L[(i : ℕ)]?).map g).getD 0 = (L.map g).sum := by
  induction L generalizing k with
  | nil => simp
  | cons a L ih =>
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getElem?_cons_zero, Fin.val_succ, List.getElem?_cons_succ,
      List.map_cons, List.sum_cons]
    rw [ih (by simp at hk; omega)]
    rfl

theorem intW_sq_le_prod_inv {α : Type*} (g : α → ℝ) (L : List α) :
    (L.map (fun a => (g a)⁻¹)).prod = ((L.map g).prod)⁻¹ := by
  induction L with
  | nil => simp
  | cons a L ih => rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ih, mul_inv]

theorem intW_sq_le_sum_const {α : Type*} (L : List α) (c : ℝ) :
    (L.map (fun _ => c)).sum = L.length * c := by
  rw [List.map_const', List.sum_replicate, nsmul_eq_mul]

section paths

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Descent paths: combinatorics -/

theorem intW_sq_le_kids_snd (R : Finset V) (l : List V) :
    (SCGen.kids R l).map Prod.snd = l := by
  induction l generalizing R with
  | nil => rfl
  | cons u l ih => simp [SCGen.kids, ih]

theorem intW_sq_le_opathsN_succ (ord : Finset V → V → List V) (n : ℕ) (R : Finset V) (v z : V) :
    SCGen.opathsN ord (n + 1) R v z = if v = z then [[]] else
      (SCGen.kids (R.erase v) (ord R v)).flatMap
        (fun p => (SCGen.opathsN ord n p.1 p.2 z).map (fun γ => p :: γ)) := rfl

/-- Vertex sequences of descent paths are simple `G`-paths ending at the target. -/
theorem intW_sq_le_path_props {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder G ord)
    (z : V) : ∀ (n : ℕ) (R : Finset V) (v : V) (Γ : List (Finset V × V)),
      Γ ∈ SCGen.opathsN ord n R v z →
      (∀ u ∈ Γ.map Prod.snd, u ∈ R ∧ u ≠ v) ∧ (v :: Γ.map Prod.snd).Nodup ∧
        (v :: Γ.map Prod.snd).IsChain G.Adj ∧ (v :: Γ.map Prod.snd).getLast? = some z := by
  intro n
  induction n with
  | zero => intro R v Γ h; simp [SCGen.opathsN] at h
  | succ n ih =>
    intro R v Γ h
    rw [intW_sq_le_opathsN_succ] at h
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
theorem intW_sq_le_path_inj {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder G ord)
    (z : V) : ∀ (n : ℕ) (R : Finset V) (v : V) (Γ₁ Γ₂ : List (Finset V × V)),
      Γ₁ ∈ SCGen.opathsN ord n R v z → Γ₂ ∈ SCGen.opathsN ord n R v z →
        Γ₁.map Prod.snd = Γ₂.map Prod.snd → Γ₁ = Γ₂ := by
  intro n
  induction n with
  | zero => intro R v Γ₁ Γ₂ h; simp [SCGen.opathsN] at h
  | succ n ih =>
    intro R v Γ₁ Γ₂ h₁ h₂ he
    rw [intW_sq_le_opathsN_succ] at h₁ h₂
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
        rw [intW_sq_le_kids_snd]; exact (hord R v).1
      have hq : q₁ = q₂ := List.inj_on_of_nodup_map hnd hq₁ hq₂ he.1
      subst hq
      rw [ih q₁.1 q₁.2 Γ₁' Γ₂' hΓ₁' hΓ₂' he.2]

/-- The lists of descent paths are duplicate-free. -/
theorem intW_sq_le_paths_nodup {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder G ord)
    (z : V) : ∀ (n : ℕ) (R : Finset V) (v : V), (SCGen.opathsN ord n R v z).Nodup := by
  intro n
  induction n with
  | zero => intro R v; simp [SCGen.opathsN]
  | succ n ih =>
    intro R v
    rw [intW_sq_le_opathsN_succ]
    split_ifs
    · simp
    · rw [List.nodup_flatMap]
      refine ⟨fun q _ => (ih q.1 q.2).map List.cons_injective, ?_⟩
      have hnd : ((SCGen.kids (R.erase v) (ord R v)).map Prod.snd).Nodup := by
        rw [intW_sq_le_kids_snd]; exact (hord R v).1
      have hp : List.Pairwise (fun a b : Finset V × V => a.2 ≠ b.2)
          (SCGen.kids (R.erase v) (ord R v)) := List.pairwise_map.1 hnd
      refine hp.imp fun {a b} hab => ?_
      intro γ ha hb
      rw [List.mem_map] at ha hb
      obtain ⟨γ₁, -, rfl⟩ := ha
      obtain ⟨γ₂, -, h⟩ := hb
      exact hab (by rw [(List.cons.inj h).1])

/-- One step of the path recursion, off the target. -/
theorem intW_sq_le_step_eq (ord : Finset V → V → List V) (W : List (Finset V × V) → ℝ) (n : ℕ)
    (R : Finset V) (v z : V) (hvz : v ≠ z) :
    ((SCGen.opathsN ord (n + 1) R v z).map W).sum =
      ((SCGen.kids (R.erase v) (ord R v)).map
        (fun q => ((SCGen.opathsN ord n q.1 q.2 z).map (fun Γ' => W (q :: Γ'))).sum)).sum := by
  rw [intW_sq_le_opathsN_succ, if_neg hvz, SCGen.sum_map_flatMap]
  congr 1
  refine List.map_congr_left fun q _ => ?_
  rw [List.map_map]
  rfl

/-- One step of the path recursion, for a nonnegative weight vanishing on the empty path. -/
theorem intW_sq_le_step_le (ord : Finset V → V → List V) (W : List (Finset V × V) → ℝ)
    (hW0 : W [] = 0) (hW : ∀ Γ, 0 ≤ W Γ) (n : ℕ) (R : Finset V) (v z : V) :
    ((SCGen.opathsN ord (n + 1) R v z).map W).sum ≤
      ((SCGen.kids (R.erase v) (ord R v)).map
        (fun q => ((SCGen.opathsN ord n q.1 q.2 z).map (fun Γ' => W (q :: Γ'))).sum)).sum := by
  by_cases hvz : v = z
  · rw [intW_sq_le_opathsN_succ, if_pos hvz]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hW0, add_zero]
    refine List.sum_nonneg fun x hx => ?_
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
    refine List.sum_nonneg fun y hy => ?_
    obtain ⟨Γ', -, rfl⟩ := List.mem_map.1 hy
    exact hW _
  · exact (intW_sq_le_step_eq ord W n R v z hvz).le

variable [Fintype V]

/-- Paths of length zero: only the trivial path at the start. -/
theorem intW_sq_le_len0 (ord : Finset V → V → List V) {c : ℝ} (hc : 0 ≤ c) (n : ℕ)
    (R : Finset V) (v : V) :
    ∑ z, ((SCGen.opathsN ord n R v z).map (fun Γ => if Γ.length = 0 then c else 0)).sum ≤ c := by
  cases n with
  | zero => simpa [SCGen.opathsN] using hc
  | succ n =>
    have e : ∀ z, ((SCGen.opathsN ord (n + 1) R v z).map
        (fun Γ => if Γ.length = 0 then c else 0)).sum = if v = z then c else 0 := by
      intro z
      by_cases hvz : v = z
      · rw [intW_sq_le_opathsN_succ, if_pos hvz, if_pos hvz]; simp
      · rw [intW_sq_le_step_eq ord _ n R v z hvz, if_neg hvz]
        refine List.sum_eq_zero fun x hx => ?_
        obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
        refine List.sum_eq_zero fun y hy => ?_
        obtain ⟨Γ', -, rfl⟩ := List.mem_map.1 hy
        simp
    rw [Finset.sum_congr rfl (fun z _ => e z), Finset.sum_ite_eq]
    simp

/-- **Paths to `G`-paths.** `d^{-l}·#{descent paths x → z of length l} ≤ G_l(x,z)`. -/
theorem intW_sq_le_count {d : ℕ} {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder G ord)
    (n : ℕ) (R : Finset V) (x z : V) (l : ℕ) :
    ((d : ℝ)⁻¹) ^ l * (((SCGen.opathsN ord n R x z).filter (fun Γ => Γ.length = l)).length : ℝ) ≤
      Walks.greenLen G d l x z := by
  have hnd : ((SCGen.opathsN ord n R x z).filter (fun Γ => Γ.length = l)).Nodup :=
    (intW_sq_le_paths_nodup hord z n R x).filter _
  have hsub : ((SCGen.opathsN ord n R x z).filter (fun Γ => Γ.length = l)).toFinset.image
      (fun Γ : List (Finset V × V) => x :: Γ.map Prod.snd) ⊆
        (Walks.pl G x z).filter (fun L => L.length - 1 = l) := by
    intro L hL
    rw [Finset.mem_image] at hL
    obtain ⟨Γ, hΓ, rfl⟩ := hL
    rw [List.mem_toFinset, List.mem_filter] at hΓ
    obtain ⟨hΓ, hlen⟩ := hΓ
    obtain ⟨-, h2, h3, h4⟩ := intW_sq_le_path_props hord z n R x Γ hΓ
    rw [Finset.mem_filter, Walks.mem_pl]
    refine ⟨⟨rfl, h4, h2, h3⟩, ?_⟩
    simp only [List.length_cons, List.length_map, Nat.add_sub_cancel]
    simpa using hlen
  have hinj : Set.InjOn (fun Γ : List (Finset V × V) => x :: Γ.map Prod.snd)
      ↑((SCGen.opathsN ord n R x z).filter (fun Γ => Γ.length = l)).toFinset := by
    intro Γ₁ h₁ Γ₂ h₂ he
    simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter] at h₁ h₂
    exact intW_sq_le_path_inj hord z n R x Γ₁ Γ₂ h₁.1 h₂.1 (List.cons.inj he).2
  have hcard : (((SCGen.opathsN ord n R x z).filter (fun Γ => Γ.length = l)).length : ℝ) ≤
      ((Walks.pl G x z).filter (fun L => L.length - 1 = l)).card := by
    rw [← List.toFinset_card_of_nodup hnd, ← Finset.card_image_of_injOn hinj]
    exact_mod_cast Finset.card_le_card hsub
  have hgreen : Walks.greenLen G d l x z =
      ((Walks.pl G x z).filter (fun L => L.length - 1 = l)).card * ((d : ℝ)⁻¹) ^ l := by
    unfold Walks.greenLen Walks.pl
    rw [Finset.sum_filter]
    have h := Walks.sum_path_eq_sum_live G (fun m => if m = l then ((d : ℝ)⁻¹) ^ m else 0) x z
    rw [h, ← Finset.sum_filter]
    rw [Finset.sum_congr rfl (g := fun _ => ((d : ℝ)⁻¹) ^ l)
      (fun L hL => by rw [(Finset.mem_filter.1 hL).2])]
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [hgreen, mul_comm (((d : ℝ)⁻¹) ^ l)]
  exact mul_le_mul_of_nonneg_right hcard (by positivity)

end paths

/-! ### Occupancies and the row inequality -/

section rows

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem intW_sq_le_occ_add_vac {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) {R : Finset V} {v : V}
    (hv : v ∈ R) : SCGen.occf G b R v + SCGen.vacf G b R v = 1 := by
  have hZ : SCGen.Zf G b R ≠ 0 := (lt_of_lt_of_le one_pos (SCGen.one_le_Zf hb R)).ne'
  have hdel := SCGen.Zf_delete (G := G) b hv
  rw [SCGen.occf_self b hv]
  unfold SCGen.vacf
  rw [← add_div, div_eq_one_iff_eq hZ]
  linarith

theorem intW_sq_le_occ_bd {d : ℕ} (hd : 2 ≤ d) {b : V → ℝ} (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d)
    (R : Finset V) (v : V) :
    0 ≤ SCGen.occf G b R v ∧ SCGen.occf G b R v ≤ lamc d / (1 + lamc d) := by
  have hl := lamc_pos hd
  by_cases hv : v ∈ R
  · have h1 := intW_sq_le_occ_add_vac (G := G) (fun u => (hb u).1) hv
    have h2 := SCGen.vacf_bounds (G := G) (fun u => (hb u).1) (fun u => (hb u).2) R v
    have hne : (1 + lamc d) ≠ 0 := by linarith
    have e : lamc d / (1 + lamc d) = 1 - 1 / (1 + lamc d) := by field_simp; ring
    refine ⟨by linarith [h2.2], ?_⟩
    rw [e]; linarith [h2.1]
  · rw [SCGen.occf_of_notMem b hv]
    exact ⟨le_rfl, by positivity⟩

theorem intW_sq_le_bDisc {d : ℕ} {b : V → ℝ} (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) {τ : ℝ}
    (hτ : 0 ≤ τ) : ∀ u, 0 ≤ bDisc b τ u ∧ bDisc b τ u ≤ lamc d := fun u => by
  have he : Real.exp (-τ) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have he0 := Real.exp_pos (-τ)
  refine ⟨mul_nonneg (hb u).1 he0.le, ?_⟩
  calc b u * Real.exp (-τ) ≤ b u * 1 := mul_le_mul_of_nonneg_left he (hb u).1
    _ = b u := mul_one _
    _ ≤ lamc d := (hb u).2

/-- The parent occupancy of a descent node is `parentOcc` of its padded child occupancies. -/
theorem intW_sq_le_parentOcc {d : ℕ} (hd : 2 ≤ d) {b : V → ℝ}
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) {ord : Finset V → V → List V}
    (hord : SCGen.IsSlotOrder G ord) {R : Finset V} {v : V} (hv : v ∈ R)
    (hlen : (ord R v).length ≤ d) :
    parentOcc (b v) (fun i : Fin d => (((SCGen.kids (R.erase v) (ord R v))[(i : ℕ)]?).map
      (fun q => SCGen.occf G b q.1 q.2)).getD 0) = SCGen.occf G b R v := by
  have hb0 : ∀ u, 0 ≤ b u := fun u => (hb u).1
  have hlc := lamc_pos hd
  have hLlen : (SCGen.kids (R.erase v) (ord R v)).length ≤ d := by
    rw [SCGen.length_kids]; exact hlen
  have hmemL : ∀ q ∈ SCGen.kids (R.erase v) (ord R v), q.2 ∈ q.1 := fun q hq =>
    SCGen.kids_root_mem (fun x hx => by
      have := ((hord R v).2 x).1 hx
      exact mem_erase.2 ⟨this.2.1, this.1⟩) (hord R v).1 hq
  have hvacpos : ∀ q : Finset V × V, 0 < SCGen.vacf G b q.1 q.2 := fun q =>
    lt_of_lt_of_le (by positivity) (SCGen.vacf_bounds (G := G) hb0 (fun u => (hb u).2) q.1 q.2).1
  have hprod : ∏ i : Fin d, (1 - (((SCGen.kids (R.erase v) (ord R v))[(i : ℕ)]?).map
      (fun q => SCGen.occf G b q.1 q.2)).getD 0)⁻¹ =
      (((SCGen.kids (R.erase v) (ord R v)).map (fun q => SCGen.vacf G b q.1 q.2)).prod)⁻¹ := by
    have e1 : ∀ i : Fin d, (1 - (((SCGen.kids (R.erase v) (ord R v))[(i : ℕ)]?).map
        (fun q => SCGen.occf G b q.1 q.2)).getD 0)⁻¹ =
        (((SCGen.kids (R.erase v) (ord R v))[(i : ℕ)]?).map
          (fun q => (SCGen.vacf G b q.1 q.2)⁻¹)).getD 1 := by
      intro i
      cases h : (SCGen.kids (R.erase v) (ord R v))[(i : ℕ)]? with
      | none => simp
      | some q =>
        simp only [Option.map_some, Option.getD_some]
        have hq := List.mem_of_getElem? h
        have := intW_sq_le_occ_add_vac (G := G) hb0 (hmemL q hq)
        congr 1; linarith
    rw [Finset.prod_congr rfl (fun i _ => e1 i), SCGen.prod_fin_pad _ _ hLlen, intW_sq_le_prod_inv]
  have hZ : ∀ S ⊆ R, SCGen.Zf G b S ≠ 0 := fun S _ =>
    (lt_of_lt_of_le one_pos (SCGen.one_le_Zf hb0 S)).ne'
  have hkp := SCGen.vacf_kids_prod b (ord R v) (SCGen.sdiff_ord_eq_delN hord R v) hZ
  have hdel := SCGen.Zf_delete (G := G) b hv
  have hZ1 : 0 < SCGen.Zf G b (R.erase v) := lt_of_lt_of_le one_pos (SCGen.one_le_Zf hb0 _)
  have hPr : 0 < ((SCGen.kids (R.erase v) (ord R v)).map (fun q => SCGen.vacf G b q.1 q.2)).prod :=
    List.prod_pos (fun a ha => by
      obtain ⟨q, _, rfl⟩ := List.mem_map.1 ha
      exact hvacpos q)
  unfold parentOcc
  rw [hprod, SCGen.occf_self b hv, hdel, hkp]
  generalize ((SCGen.kids (R.erase v) (ord R v)).map (fun q => SCGen.vacf G b q.1 q.2)).prod = Pr
    at hPr ⊢
  generalize SCGen.Zf G b (R.erase v) = Z1 at hZ1 ⊢
  have hbv := hb0 v
  field_simp
  try ring

/-- **The (C5) row inequality, squared form, at a descent node with at most `d` slots:**
`Σ_{children q} d · p(R,v) · p(q) ≤ e^{-2 scH min(τ,1)}` at the discounted activities. -/
theorem intW_sq_le_row {d : ℕ} (hd : 2 ≤ d) {b : V → ℝ} (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d)
    {τ : ℝ} (hτ : 0 ≤ τ) {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder G ord)
    (R : Finset V) (v : V) (hlen : (ord R v).length ≤ d) :
    ((SCGen.kids (R.erase v) (ord R v)).map (fun q => (d : ℝ) * SCGen.occf G (bDisc b τ) R v *
        SCGen.occf G (bDisc b τ) q.1 q.2)).sum ≤ Real.exp (-(2 * SCAng.scH d * min τ 1)) := by
  have hb' := intW_sq_le_bDisc hb hτ
  by_cases hv : v ∈ R
  swap
  · rw [SCGen.occf_of_notMem (bDisc b τ) hv]
    simp only [mul_zero, zero_mul, List.map_const', List.sum_replicate, smul_zero]
    positivity
  have hlc := lamc_pos hd
  have hpbar0 : 0 ≤ lamc d / (1 + lamc d) := by positivity
  have hpbar1 : lamc d / (1 + lamc d) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hLlen : (SCGen.kids (R.erase v) (ord R v)).length ≤ d := by
    rw [SCGen.length_kids]; exact hlen
  obtain ⟨pstar, hps, hc5⟩ := SCAng.c5t_inflated hd hpbar0 hpbar1
  set p : Fin d → ℝ := fun i => (((SCGen.kids (R.erase v) (ord R v))[(i : ℕ)]?).map
      (fun q => SCGen.occf G (bDisc b τ) q.1 q.2)).getD 0 with hp
  have hp0 : ∀ i, 0 ≤ p i := by
    intro i
    simp only [hp]
    cases (SCGen.kids (R.erase v) (ord R v))[(i : ℕ)]? with
    | none => simp
    | some q => simpa using (intW_sq_le_occ_bd hd hb' q.1 q.2).1
  have hp1 : ∀ i, p i ≤ lamc d / (1 + lamc d) := by
    intro i
    simp only [hp]
    cases (SCGen.kids (R.erase v) (ord R v))[(i : ℕ)]? with
    | none => simpa using hpbar0
    | some q => simpa using (intW_sq_le_occ_bd hd hb' q.1 q.2).2
  have h1 := hc5 (b v) τ (hb v).1 (hb v).2 hτ p hp0 hp1
  have hx : ∀ i, 0 ≤ Real.exp (SCAng.scH d * min τ 1) *
      SCAng.angW d (b v * Real.exp (-τ)) p i := fun i => by
    unfold SCAng.angW; positivity
  have h2 := SCAng.rowMean_le_one_of_le (d := d) (by omega) hx two_pos hps.le h1
  have hP : parentOcc (b v * Real.exp (-τ)) p = SCGen.occf G (bDisc b τ) R v :=
    intW_sq_le_parentOcc hd hb' hord hv hlen
  set P0 := SCGen.occf G (bDisc b τ) R v with hP0def
  have hP0 : 0 ≤ P0 := (intW_sq_le_occ_bd hd hb' R v).1
  set E := Real.exp (SCAng.scH d * min τ 1) with hE
  unfold SCAng.rowMean SCAng.angW at h2
  rw [hP] at h2
  have hterm : ∀ i, (E * ((d : ℝ) * Real.sqrt (P0 * p i))) ^ (2 : ℝ) =
      (E ^ 2 * d) * ((d : ℝ) * P0 * p i) := by
    intro i
    rw [Real.rpow_two, mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hP0 (hp0 i))]
    ring
  simp_rw [hterm] at h2
  rw [← Finset.mul_sum] at h2
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hS : E ^ 2 * ∑ i, (d : ℝ) * P0 * p i ≤ 1 := by
    have : (d : ℝ)⁻¹ * (E ^ 2 * d * ∑ i, (d : ℝ) * P0 * p i) = E ^ 2 * ∑ i, (d : ℝ) * P0 * p i := by
      field_simp
    linarith
  have hE2 : E ^ 2 * Real.exp (-(2 * SCAng.scH d * min τ 1)) = 1 := by
    rw [hE, ← Real.exp_nat_mul, ← Real.exp_add]
    push_cast
    ring_nf
    exact Real.exp_zero
  have hsum : ∑ i, (d : ℝ) * P0 * p i ≤ Real.exp (-(2 * SCAng.scH d * min τ 1)) := by
    have hpos := Real.exp_pos (-(2 * SCAng.scH d * min τ 1))
    calc ∑ i, (d : ℝ) * P0 * p i
        = Real.exp (-(2 * SCAng.scH d * min τ 1)) * (E ^ 2 * ∑ i, (d : ℝ) * P0 * p i) := by
          rw [← mul_assoc, mul_comm (Real.exp _) (E ^ 2), hE2, one_mul]
      _ ≤ Real.exp (-(2 * SCAng.scH d * min τ 1)) * 1 :=
          mul_le_mul_of_nonneg_left hS hpos.le
      _ = _ := mul_one _
  have hpad : ∑ i, (d : ℝ) * P0 * p i =
      ((SCGen.kids (R.erase v) (ord R v)).map (fun q => (d : ℝ) * P0 *
        SCGen.occf G (bDisc b τ) q.1 q.2)).sum := by
    rw [← intW_sq_le_sum_fin_pad _ _ hLlen]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hp]
    cases (SCGen.kids (R.erase v) (ord R v))[(i : ℕ)]? with
    | none => simp
    | some q => simp
  rw [← hpad]
  exact hsum

end rows

/-! ### The interior telescoping and the root sum -/

section tele

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- `J(Γ) = ∏_{q ∈ Γ.dropLast} d p(q)`, so that `intW Γ = d^{-|Γ|} J(Γ)`. -/
def intW_sq_le_J (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (b : V → ℝ)
    (Γ : List (Finset V × V)) : ℝ :=
  (Γ.dropLast.map (fun q => (d : ℝ) * SCGen.occf G b q.1 q.2)).prod

theorem intW_sq_le_J_single (d : ℕ) (b : V → ℝ) (q : Finset V × V) :
    intW_sq_le_J G d b [q] = 1 := by
  simp [intW_sq_le_J]

theorem intW_sq_le_J_cons (d : ℕ) (b : V → ℝ) (q : Finset V × V) {Γ : List (Finset V × V)}
    (hΓ : Γ ≠ []) :
    intW_sq_le_J G d b (q :: Γ) = (d : ℝ) * SCGen.occf G b q.1 q.2 * intW_sq_le_J G d b Γ := by
  obtain ⟨q', Γ', rfl⟩ := List.exists_cons_of_ne_nil hΓ
  simp [intW_sq_le_J, List.dropLast_cons_cons, List.prod_cons]

theorem intW_sq_le_intW_eq (d : ℕ) (b : V → ℝ) (Γ : List (Finset V × V)) :
    intW G d b Γ = ((d : ℝ)⁻¹) ^ Γ.length * intW_sq_le_J G d b Γ := rfl

theorem intW_sq_le_len_le_deg {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder G ord)
    (R : Finset V) (v : V) : (ord R v).length ≤ G.degree v := by
  rw [← List.toFinset_card_of_nodup (hord R v).1, ← G.card_neighborFinset_eq_degree]
  refine Finset.card_le_card fun u hu => ?_
  rw [List.mem_toFinset, (hord R v).2 u] at hu
  exact (G.mem_neighborFinset _ _).2 hu.2.2

/-- Below the root every node has at most `d` slots (its parent is deleted); pattern of
`SCGen.opState_len_le`. -/
theorem intW_sq_le_len_kid {d : ℕ} {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder G ord)
    (hdeg : ∀ v, G.degree v ≤ d + 1) {R : Finset V} {v : V}
    (h : ∃ r : Finset V × V, (R, v) ∈ SCGen.kids (r.1.erase r.2) (ord r.1 r.2)) :
    (ord R v).length ≤ d := by
  obtain ⟨r, hmem⟩ := h
  obtain ⟨hsub, hpr⟩ := SCGen.mem_kids hmem
  have hadj : G.Adj r.2 v := (((hord r.1 r.2).2 v).1 hpr).2.2
  have hrp : r.2 ∉ R := fun h => (mem_erase.1 (hsub h)).1 rfl
  rw [← List.toFinset_card_of_nodup (hord R v).1]
  have hs : (ord R v).toFinset ⊆ (G.neighborFinset v).erase r.2 := by
    intro y hy
    rw [List.mem_toFinset, (hord R v).2 y] at hy
    exact mem_erase.2 ⟨fun h => hrp (h ▸ hy.1), (G.mem_neighborFinset _ _).2 hy.2.2⟩
  have hc := card_le_card hs
  rw [card_erase_of_mem ((G.mem_neighborFinset _ _).2 hadj.symm),
    G.card_neighborFinset_eq_degree] at hc
  have := hdeg v
  omega

/-- **Interior telescoping** (below the root): for every `j`,
`Σ_z Σ_{|Γ| = j+1} p(R,v) d^{-(j+1)} J(Γ)² ≤ ρ^j`. -/
theorem intW_sq_le_mid {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {b : V → ℝ}
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) {τ : ℝ} (hτ : 0 ≤ τ) {ord : Finset V → V → List V}
    (hord : SCGen.IsSlotOrder G ord) :
    ∀ (n : ℕ) (R : Finset V) (v : V),
      (∃ r : Finset V × V, (R, v) ∈ SCGen.kids (r.1.erase r.2) (ord r.1 r.2)) → ∀ j : ℕ,
      ∑ z, ((SCGen.opathsN ord n R v z).map (fun Γ => if Γ.length = j + 1 then
          SCGen.occf G (bDisc b τ) R v * ((d : ℝ)⁻¹) ^ (j + 1) *
            intW_sq_le_J G d (bDisc b τ) Γ ^ 2 else 0)).sum ≤
        Real.exp (-(2 * SCAng.scH d * min τ 1)) ^ j := by
  have hb' := intW_sq_le_bDisc hb hτ
  have hd0 : (d : ℝ) ≠ 0 := by have : (2 : ℝ) ≤ d := by exact_mod_cast hd
                               linarith
  have hdpos : (0 : ℝ) < d := by have : (2 : ℝ) ≤ d := by exact_mod_cast hd
                                 linarith
  have hρ0 : 0 ≤ Real.exp (-(2 * SCAng.scH d * min τ 1)) := (Real.exp_pos _).le
  intro n
  induction n with
  | zero =>
    intro R v _ j
    simp only [SCGen.opathsN, List.map_nil, List.sum_nil, Finset.sum_const_zero]
    exact pow_nonneg hρ0 j
  | succ n ih =>
    intro R v hkid j
    have hlen : (ord R v).length ≤ d := intW_sq_le_len_kid hord hdeg hkid
    have hP0 := intW_sq_le_occ_bd (G := G) hd hb' R v
    have hW0 : (fun Γ : List (Finset V × V) => if Γ.length = j + 1 then
        SCGen.occf G (bDisc b τ) R v * ((d : ℝ)⁻¹) ^ (j + 1) *
          intW_sq_le_J G d (bDisc b τ) Γ ^ 2 else 0) [] = 0 := by simp
    have hWnn : ∀ Γ : List (Finset V × V), 0 ≤ (fun Γ : List (Finset V × V) =>
        if Γ.length = j + 1 then SCGen.occf G (bDisc b τ) R v * ((d : ℝ)⁻¹) ^ (j + 1) *
          intW_sq_le_J G d (bDisc b τ) Γ ^ 2 else 0) Γ := fun Γ => by
      simp only
      split_ifs
      · exact mul_nonneg (mul_nonneg hP0.1 (by positivity)) (sq_nonneg _)
      · exact le_rfl
    refine le_trans (Finset.sum_le_sum fun z _ =>
      intW_sq_le_step_le ord _ hW0 hWnn n R v z) ?_
    rw [intW_sq_le_sum_comm]
    cases j with
    | zero =>
      have hq : ∀ q : Finset V × V, (∑ z, ((SCGen.opathsN ord n q.1 q.2 z).map
          (fun Γ' => if (q :: Γ').length = 0 + 1 then SCGen.occf G (bDisc b τ) R v *
            ((d : ℝ)⁻¹) ^ (0 + 1) * intW_sq_le_J G d (bDisc b τ) (q :: Γ') ^ 2 else 0)).sum) ≤
            SCGen.occf G (bDisc b τ) R v * (d : ℝ)⁻¹ := by
        intro q
        have e : (fun Γ' : List (Finset V × V) => if (q :: Γ').length = 0 + 1 then
            SCGen.occf G (bDisc b τ) R v * ((d : ℝ)⁻¹) ^ (0 + 1) *
              intW_sq_le_J G d (bDisc b τ) (q :: Γ') ^ 2 else 0) =
            (fun Γ' => if Γ'.length = 0 then SCGen.occf G (bDisc b τ) R v * (d : ℝ)⁻¹ else 0) := by
          funext Γ'
          by_cases h : Γ'.length = 0
          · rw [List.length_eq_zero_iff.1 h, intW_sq_le_J_single]; simp
          · rw [if_neg (by simpa using h), if_neg h]
        rw [e]
        exact intW_sq_le_len0 ord (mul_nonneg hP0.1 (by positivity)) n q.1 q.2
      calc ((SCGen.kids (R.erase v) (ord R v)).map _).sum
          ≤ ((SCGen.kids (R.erase v) (ord R v)).map
              (fun _ => SCGen.occf G (bDisc b τ) R v * (d : ℝ)⁻¹)).sum :=
            List.sum_le_sum fun q _ => hq q
        _ = (SCGen.kids (R.erase v) (ord R v)).length *
              (SCGen.occf G (bDisc b τ) R v * (d : ℝ)⁻¹) := intW_sq_le_sum_const _ _
        _ ≤ (d : ℝ) * (1 * (d : ℝ)⁻¹) := by
            rw [SCGen.length_kids]
            have hP1 : SCGen.occf G (bDisc b τ) R v ≤ 1 :=
              hP0.2.trans (by rw [div_le_one (by linarith [lamc_pos hd])]; linarith)
            refine mul_le_mul (by exact_mod_cast hlen) ?_ (mul_nonneg hP0.1 (by positivity))
              (by positivity)
            exact mul_le_mul_of_nonneg_right hP1 (by positivity)
        _ = Real.exp (-(2 * SCAng.scH d * min τ 1)) ^ 0 := by rw [pow_zero]; field_simp
    | succ i =>
      have hq : ∀ q ∈ SCGen.kids (R.erase v) (ord R v),
          (∑ z, ((SCGen.opathsN ord n q.1 q.2 z).map
            (fun Γ' => if (q :: Γ').length = i + 1 + 1 then SCGen.occf G (bDisc b τ) R v *
              ((d : ℝ)⁻¹) ^ (i + 1 + 1) * intW_sq_le_J G d (bDisc b τ) (q :: Γ') ^ 2
                else 0)).sum) ≤
            ((d : ℝ) * SCGen.occf G (bDisc b τ) R v * SCGen.occf G (bDisc b τ) q.1 q.2) *
              Real.exp (-(2 * SCAng.scH d * min τ 1)) ^ i := by
        intro q hqk
        have e : (fun Γ' : List (Finset V × V) => if (q :: Γ').length = i + 1 + 1 then
            SCGen.occf G (bDisc b τ) R v * ((d : ℝ)⁻¹) ^ (i + 1 + 1) *
              intW_sq_le_J G d (bDisc b τ) (q :: Γ') ^ 2 else 0) =
            (fun Γ' => ((d : ℝ) * SCGen.occf G (bDisc b τ) R v *
              SCGen.occf G (bDisc b τ) q.1 q.2) * (if Γ'.length = i + 1 then
                SCGen.occf G (bDisc b τ) q.1 q.2 * ((d : ℝ)⁻¹) ^ (i + 1) *
                  intW_sq_le_J G d (bDisc b τ) Γ' ^ 2 else 0)) := by
          funext Γ'
          by_cases h : Γ'.length = i + 1
          · have hne : Γ' ≠ [] := by
              intro h'; rw [h'] at h; simp at h
            rw [if_pos (by simp [h]), if_pos h, intW_sq_le_J_cons d _ q hne]
            have hde : (d : ℝ) * (d : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hd0
            rw [pow_succ ((d : ℝ)⁻¹) (i + 1)]
            linear_combination (SCGen.occf G (bDisc b τ) R v * ((d : ℝ)⁻¹) ^ (i + 1) *
              SCGen.occf G (bDisc b τ) q.1 q.2 ^ 2 * intW_sq_le_J G d (bDisc b τ) Γ' ^ 2 * d) * hde
          · rw [if_neg (by simpa using h), if_neg h, mul_zero]
        rw [e]
        simp_rw [List.sum_map_mul_left]
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left (ih q.1 q.2 ⟨(R, v), by simpa using hqk⟩ i) ?_
        exact mul_nonneg (mul_nonneg hdpos.le hP0.1) (intW_sq_le_occ_bd (G := G) hd hb' q.1 q.2).1
      calc ((SCGen.kids (R.erase v) (ord R v)).map _).sum
          ≤ ((SCGen.kids (R.erase v) (ord R v)).map
              (fun q => ((d : ℝ) * SCGen.occf G (bDisc b τ) R v *
                SCGen.occf G (bDisc b τ) q.1 q.2) *
                  Real.exp (-(2 * SCAng.scH d * min τ 1)) ^ i)).sum := List.sum_le_sum hq
        _ = ((SCGen.kids (R.erase v) (ord R v)).map
              (fun q => (d : ℝ) * SCGen.occf G (bDisc b τ) R v *
                SCGen.occf G (bDisc b τ) q.1 q.2)).sum *
                  Real.exp (-(2 * SCAng.scH d * min τ 1)) ^ i := List.sum_map_mul_right _ _ _
        _ ≤ Real.exp (-(2 * SCAng.scH d * min τ 1)) *
              Real.exp (-(2 * SCAng.scH d * min τ 1)) ^ i :=
            mul_le_mul_of_nonneg_right (intW_sq_le_row hd hb hτ hord R v hlen)
              (pow_nonneg hρ0 i)
        _ = Real.exp (-(2 * SCAng.scH d * min τ 1)) ^ (i + 1) := by ring

/-- **Root sum**: `Σ_z Σ_{|Γ| = l} d^l intW(Γ)² ≤ d(d+1) e^{4 scH} ρ^l`. -/
theorem intW_sq_le_root {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {b : V → ℝ}
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) {τ : ℝ} (hτ : 0 ≤ τ) {ord : Finset V → V → List V}
    (hord : SCGen.IsSlotOrder G ord) (n : ℕ) (T : Finset V) (x : V) (l : ℕ) :
    ∑ z, ((SCGen.opathsN ord (n + 1) T x z).map (fun Γ => if Γ.length = l then
        (d : ℝ) ^ l * intW G d (bDisc b τ) Γ ^ 2 else 0)).sum ≤
      (d : ℝ) * (d + 1) * Real.exp (4 * SCAng.scH d) *
        Real.exp (-(2 * SCAng.scH d * min τ 1)) ^ l := by
  have hb' := intW_sq_le_bDisc hb hτ
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  have hdpos : (0 : ℝ) < d := by linarith
  have hh := SCAng.scH_pos hd
  set ρ := Real.exp (-(2 * SCAng.scH d * min τ 1)) with hρ
  have hρ0 : 0 ≤ ρ := (Real.exp_pos _).le
  have hρ1 : ρ ≤ 1 := by
    rw [hρ, Real.exp_le_one_iff]
    have : 0 ≤ min τ 1 := le_min hτ zero_le_one
    have := mul_nonneg (mul_nonneg zero_le_two hh.le) this
    linarith
  have hEρ : 1 ≤ Real.exp (4 * SCAng.scH d) * ρ ^ 2 := by
    rw [hρ, ← Real.exp_nat_mul, ← Real.exp_add, Real.one_le_exp_iff]
    have hm : min τ 1 ≤ 1 := min_le_right _ _
    push_cast
    nlinarith
  have hE1 : 1 ≤ Real.exp (4 * SCAng.scH d) := Real.one_le_exp_iff.2 (by linarith)
  have hroot : (ord T x).length ≤ d + 1 := (intW_sq_le_len_le_deg hord T x).trans (hdeg x)
  cases l with
  | zero =>
    have e : (fun Γ : List (Finset V × V) => if Γ.length = 0 then
        (d : ℝ) ^ 0 * intW G d (bDisc b τ) Γ ^ 2 else 0) =
        (fun Γ => if Γ.length = 0 then (1 : ℝ) else 0) := by
      funext Γ
      by_cases h : Γ.length = 0
      · rw [List.length_eq_zero_iff.1 h]; simp [intW]
      · simp [h]
    rw [e]
    refine (intW_sq_le_len0 ord zero_le_one (n + 1) T x).trans ?_
    rw [pow_zero, mul_one]
    have : (1 : ℝ) ≤ d * (d + 1) := by nlinarith
    nlinarith
  | succ j =>
    have hW0 : (fun Γ : List (Finset V × V) => if Γ.length = j + 1 then
        (d : ℝ) ^ (j + 1) * intW G d (bDisc b τ) Γ ^ 2 else 0) [] = 0 := by simp
    have hWnn : ∀ Γ : List (Finset V × V), 0 ≤ (fun Γ : List (Finset V × V) =>
        if Γ.length = j + 1 then (d : ℝ) ^ (j + 1) * intW G d (bDisc b τ) Γ ^ 2 else 0) Γ :=
      fun Γ => by
        simp only
        split_ifs
        · positivity
        · exact le_rfl
    refine le_trans (Finset.sum_le_sum fun z _ =>
      intW_sq_le_step_le ord _ hW0 hWnn n T x z) ?_
    rw [intW_sq_le_sum_comm]
    cases j with
    | zero =>
      have hq : ∀ q : Finset V × V, (∑ z, ((SCGen.opathsN ord n q.1 q.2 z).map
          (fun Γ' => if (q :: Γ').length = 0 + 1 then
            (d : ℝ) ^ (0 + 1) * intW G d (bDisc b τ) (q :: Γ') ^ 2 else 0)).sum) ≤
            (d : ℝ)⁻¹ := by
        intro q
        have e : (fun Γ' : List (Finset V × V) => if (q :: Γ').length = 0 + 1 then
            (d : ℝ) ^ (0 + 1) * intW G d (bDisc b τ) (q :: Γ') ^ 2 else 0) =
            (fun Γ' => if Γ'.length = 0 then (d : ℝ)⁻¹ else 0) := by
          funext Γ'
          by_cases h : Γ'.length = 0
          · rw [List.length_eq_zero_iff.1 h, intW_sq_le_intW_eq, intW_sq_le_J_single]
            simp only [List.length_cons, List.length_nil, zero_add, if_true, pow_one, mul_one]
            field_simp
          · rw [if_neg (by simpa using h), if_neg h]
        rw [e]
        exact intW_sq_le_len0 ord (by positivity) n q.1 q.2
      calc ((SCGen.kids (T.erase x) (ord T x)).map _).sum
          ≤ ((SCGen.kids (T.erase x) (ord T x)).map (fun _ => (d : ℝ)⁻¹)).sum :=
            List.sum_le_sum fun q _ => hq q
        _ = (SCGen.kids (T.erase x) (ord T x)).length * (d : ℝ)⁻¹ := intW_sq_le_sum_const _ _
        _ ≤ ((d : ℝ) + 1) * 1 := by
            rw [SCGen.length_kids]
            refine mul_le_mul (by exact_mod_cast hroot) ?_ (by positivity) (by positivity)
            rw [inv_le_one₀ hdpos]; linarith
        _ ≤ (d : ℝ) * (d + 1) * Real.exp (4 * SCAng.scH d) * ρ ^ (0 + 1) := by
            have h1 : 1 ≤ Real.exp (4 * SCAng.scH d) * ρ := by
              have : ρ ^ 2 ≤ ρ := by nlinarith
              nlinarith
            have h2 : ((d : ℝ) + 1) * 1 ≤ (d * (d + 1)) * 1 := by nlinarith
            calc ((d : ℝ) + 1) * 1 ≤ (d * (d + 1)) * 1 := h2
              _ ≤ (d * (d + 1)) * (Real.exp (4 * SCAng.scH d) * ρ) :=
                  mul_le_mul_of_nonneg_left h1 (by positivity)
              _ = _ := by ring
    | succ i =>
      have hq : ∀ q ∈ SCGen.kids (T.erase x) (ord T x),
          (∑ z, ((SCGen.opathsN ord n q.1 q.2 z).map
            (fun Γ' => if (q :: Γ').length = i + 1 + 1 then
              (d : ℝ) ^ (i + 1 + 1) * intW G d (bDisc b τ) (q :: Γ') ^ 2 else 0)).sum) ≤
            (d : ℝ) * ρ ^ i := by
        intro q hqk
        have hoq := intW_sq_le_occ_bd (G := G) hd hb' q.1 q.2
        have e : (fun Γ' : List (Finset V × V) => if (q :: Γ').length = i + 1 + 1 then
            (d : ℝ) ^ (i + 1 + 1) * intW G d (bDisc b τ) (q :: Γ') ^ 2 else 0) =
            (fun Γ' => ((d : ℝ) * SCGen.occf G (bDisc b τ) q.1 q.2) * (if Γ'.length = i + 1 then
                SCGen.occf G (bDisc b τ) q.1 q.2 * ((d : ℝ)⁻¹) ^ (i + 1) *
                  intW_sq_le_J G d (bDisc b τ) Γ' ^ 2 else 0)) := by
          funext Γ'
          by_cases h : Γ'.length = i + 1
          · have hne : Γ' ≠ [] := by
              intro h'; rw [h'] at h; simp at h
            rw [if_pos (by simp [h]), if_pos h, intW_sq_le_intW_eq,
              intW_sq_le_J_cons d _ q hne]
            simp only [List.length_cons, h]
            simp only [inv_pow]
            field_simp
            ring
          · rw [if_neg (by simpa using h), if_neg h, mul_zero]
        rw [e]
        simp_rw [List.sum_map_mul_left]
        rw [← Finset.mul_sum]
        have hmid := intW_sq_le_mid hd hdeg hb hτ hord n q.1 q.2 ⟨(T, x), by simpa using hqk⟩ i
        have hoq1 : SCGen.occf G (bDisc b τ) q.1 q.2 ≤ 1 :=
          hoq.2.trans (by rw [div_le_one (by linarith [lamc_pos hd])]; linarith)
        calc (d : ℝ) * SCGen.occf G (bDisc b τ) q.1 q.2 * _
            ≤ (d : ℝ) * SCGen.occf G (bDisc b τ) q.1 q.2 * ρ ^ i :=
              mul_le_mul_of_nonneg_left hmid (mul_nonneg hdpos.le hoq.1)
          _ ≤ (d : ℝ) * 1 * ρ ^ i := by
              refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hρ0 i)
              exact mul_le_mul_of_nonneg_left hoq1 hdpos.le
          _ = (d : ℝ) * ρ ^ i := by ring
      calc ((SCGen.kids (T.erase x) (ord T x)).map _).sum
          ≤ ((SCGen.kids (T.erase x) (ord T x)).map (fun _ => (d : ℝ) * ρ ^ i)).sum :=
            List.sum_le_sum hq
        _ = (SCGen.kids (T.erase x) (ord T x)).length * ((d : ℝ) * ρ ^ i) :=
            intW_sq_le_sum_const _ _
        _ ≤ ((d : ℝ) + 1) * ((d : ℝ) * ρ ^ i) := by
            rw [SCGen.length_kids]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hroot) (by positivity)
        _ ≤ ((d : ℝ) + 1) * ((d : ℝ) * ρ ^ i) * (Real.exp (4 * SCAng.scH d) * ρ ^ 2) :=
            le_mul_of_one_le_right (by positivity) hEρ
        _ = (d : ℝ) * (d + 1) * Real.exp (4 * SCAng.scH d) * ρ ^ (i + 1 + 1) := by ring

end tele

/-! ### The node -/

/-- **[INTERIOR-ROW]** (v1, review P1; clocks.md §4: "For each fixed length the rows with weights
`W` have the squared action bound and the two operator estimates of §2, with the additional decay
`C e^{-ctm}` in the operator estimates. Omit the first and last steps and telescope, allowing a
bounded constant for rows of length at most two"; exterior.tex "Omitting the endpoints"). The
squared action bound for the rows of interior weights `intRow` (activity factors at the endpoints
removed) at discount `τ`, with the decay `e^{-c min(τ,1) l}`; with `f` an indicator it gives the
`∞→∞` bound, and with the column sums of `G_l` the `2→2` bound. Consumed by `c11`, `row_disc` and
CLOCKS-SIB ((C29)–(C30): "the fixed-length operator bounds on its pieces, retaining
`e^{-ct(m−m_ret)}`"). -/
theorem intW_sq_le_proof {d : ℕ} (hd : 2 ≤ d) : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (κ : DescCfg V) (x : V), κ.Valid G d x →
        ∀ (l : ℕ) (f : V → ℝ),
          (∑ z, intRow G d κ x l z * f z) ^ 2 ≤
            C * Real.exp (-(c * min κ.τ 1 * l)) * ∑ z, Walks.greenLen G d l x z * f z ^ 2 := by
  have hh := SCAng.scH_pos hd
  refine ⟨2 * SCAng.scH d, (d : ℝ) * (d + 1) * Real.exp (4 * SCAng.scH d), by positivity,
    by positivity, ?_⟩
  intro V _ _ G _ hdeg κ x hκ l f
  obtain ⟨-, hb, hτ, hord⟩ := hκ
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hexp : Real.exp (-(2 * SCAng.scH d * min κ.τ 1 * l)) =
      Real.exp (-(2 * SCAng.scH d * min κ.τ 1)) ^ l := by
    rw [← Real.exp_nat_mul]; ring_nf
  rw [hexp]
  set ρ := Real.exp (-(2 * SCAng.scH d * min κ.τ 1)) with hρ
  have hρ0 : 0 ≤ ρ := (Real.exp_pos _).le
  -- the path lists `P z`
  have hnd : ∀ z, ((SCGen.opaths κ.ord κ.T x z).filter (fun Γ => Γ.length = l)).Nodup :=
    fun z => (intW_sq_le_paths_nodup hord z _ _ _).filter _
  set s : V → Finset (List (Finset V × V)) := fun z =>
    ((SCGen.opaths κ.ord κ.T x z).filter (fun Γ => Γ.length = l)).toFinset with hs
  -- rewrite the row as a sum over the pairs `(z, Γ)`
  have hrow : ∑ z, intRow G d κ x l z * f z =
      ∑ p ∈ (univ : Finset V).sigma s, intW G d (bDisc κ.b κ.τ) p.2 * f p.1 := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun z _ => ?_
    unfold intRow
    rw [← List.sum_toFinset _ (hnd z), Finset.sum_mul]
  have hA : ∑ p ∈ (univ : Finset V).sigma s, intW G d (bDisc κ.b κ.τ) p.2 ^ 2 =
      ((d : ℝ)⁻¹) ^ l * ∑ z, ((SCGen.opathsN κ.ord (κ.T.card + 1) κ.T x z).map
        (fun Γ => if Γ.length = l then (d : ℝ) ^ l * intW G d (bDisc κ.b κ.τ) Γ ^ 2
          else 0)).sum := by
    rw [Finset.sum_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [hs]
    rw [List.sum_toFinset _ (hnd z)]
    unfold SCGen.opaths
    rw [intW_sq_le_sum_filter, ← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun Γ _ => ?_
    split_ifs
    · rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hdpos.ne', one_pow, one_mul]
    · rw [mul_zero]
  have hB : ∑ p ∈ (univ : Finset V).sigma s, f p.1 ^ 2 =
      ∑ z, (((SCGen.opaths κ.ord κ.T x z).filter (fun Γ => Γ.length = l)).length : ℝ) *
        f z ^ 2 := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [hs]
    rw [Finset.sum_const, nsmul_eq_mul, List.toFinset_card_of_nodup (hnd z)]
  have hroot := intW_sq_le_root hd hdeg hb hτ hord κ.T.card κ.T x l
  have hR0 : 0 ≤ ∑ z, ((SCGen.opathsN κ.ord (κ.T.card + 1) κ.T x z).map
      (fun Γ => if Γ.length = l then (d : ℝ) ^ l * intW G d (bDisc κ.b κ.τ) Γ ^ 2
        else 0)).sum := by
    refine Finset.sum_nonneg fun z _ => List.sum_nonneg fun y hy => ?_
    obtain ⟨Γ, -, rfl⟩ := List.mem_map.1 hy
    split_ifs
    · positivity
    · exact le_rfl
  have hcnt : ∑ z, ((d : ℝ)⁻¹) ^ l *
      (((SCGen.opaths κ.ord κ.T x z).filter (fun Γ => Γ.length = l)).length : ℝ) * f z ^ 2 ≤
      ∑ z, Walks.greenLen G d l x z * f z ^ 2 :=
    Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right
      (intW_sq_le_count hord (κ.T.card + 1) κ.T x z l) (sq_nonneg _)
  have hcnt0 : 0 ≤ ∑ z, ((d : ℝ)⁻¹) ^ l *
      (((SCGen.opaths κ.ord κ.T x z).filter (fun Γ => Γ.length = l)).length : ℝ) * f z ^ 2 :=
    Finset.sum_nonneg fun z _ => by positivity
  rw [hrow]
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  rw [hA, hB]
  set A := ∑ z, ((SCGen.opathsN κ.ord (κ.T.card + 1) κ.T x z).map
      (fun Γ => if Γ.length = l then (d : ℝ) ^ l * intW G d (bDisc κ.b κ.τ) Γ ^ 2
        else 0)).sum with hAdef
  clear_value A
  have e : ((d : ℝ)⁻¹) ^ l * A * ∑ z,
      (((SCGen.opaths κ.ord κ.T x z).filter (fun Γ => Γ.length = l)).length : ℝ) * f z ^ 2 =
      A * ∑ z, ((d : ℝ)⁻¹) ^ l *
        (((SCGen.opaths κ.ord κ.T x z).filter (fun Γ => Γ.length = l)).length : ℝ) * f z ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => by ring
  rw [e]
  calc A * ∑ z, ((d : ℝ)⁻¹) ^ l *
        (((SCGen.opaths κ.ord κ.T x z).filter (fun Γ => Γ.length = l)).length : ℝ) * f z ^ 2
      ≤ ((d : ℝ) * (d + 1) * Real.exp (4 * SCAng.scH d) * ρ ^ l) * ∑ z, ((d : ℝ)⁻¹) ^ l *
        (((SCGen.opaths κ.ord κ.T x z).filter (fun Γ => Γ.length = l)).length : ℝ) * f z ^ 2 :=
        mul_le_mul_of_nonneg_right hroot hcnt0
    _ ≤ ((d : ℝ) * (d + 1) * Real.exp (4 * SCAng.scH d) * ρ ^ l) *
          ∑ z, Walks.greenLen G d l x z * f z ^ 2 :=
        mul_le_mul_of_nonneg_left hcnt (by positivity)

/-- The node under its plan name (convention §11.2). -/
theorem intW_sq_le {d : ℕ} (hd : 2 ≤ d) : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (κ : DescCfg V) (x : V), κ.Valid G d x →
        ∀ (l : ℕ) (f : V → ℝ),
          (∑ z, intRow G d κ x l z * f z) ^ 2 ≤
            C * Real.exp (-(c * min κ.τ 1 * l)) * ∑ z, Walks.greenLen G d l x z * f z ^ 2 :=
  intW_sq_le_proof hd

/-- The `may_assume` form consumed by `c11` and `row_disc`. -/
theorem intW_sq_le_asStmt {d : ℕ} (hd : 2 ≤ d) : IntWSqStmt d := intW_sq_le_proof hd

end NP

end SCClkRows
end CritFPTAS
