import CritFPTAS.SCClkRowsRd
import CritFPTAS.sngreenFinal

/-!
# scclkrows plan-v2 helper node `rdn_chain` ([CHAIN-HOLDER]): proof

Frozen statement: `SCClkRowsRdNodes.lean:40` (`CritFPTAS.SCClkRows.N.rdn_chain`, template sha256
`9ced1a9c…`), proposition `RdChainStmt` of `SCClkRowsRd.lean:3087` (module sha256 `6f864e4a…`);
prover signature copied verbatim from `frozen/scclkrows/plan2/PlanSigs2.lean:26`. `may_assume`:
`rdn_intwpow`, taken as the explicit hypothesis `(H_rdn_intwpow : RdIntWPowStmt d)` (verbatim the
frozen proposition `RdIntWPowStmt` of `SCClkRowsRd.lean:3073`). Names: `NP.rdn_chain` (plan name),
`NP.rdn_chain_proof` (name requested by the prover task, same statement). Helpers are prefixed
`rdn_chain_` / `rdnChain`.

Source (clocks.md §5): "The nominal mass of the matched paths is at most
`C^{k+2}(1+r)²∏_{prefix pieces}(1+l_j) G^H_{≤10r}(v,x)`. Indeed reverse the second arm and splice
the simple pieces successively, paying `C(1+l_j)` to append a length `l_j`. Use Hölder with
`p_*, p'`".

## Constants (P16 rule 1: chosen from `d` only, before the graph)

`p_*, c, C_I` from `H_rdn_intwpow`; `C_s` from `SCGreen.splice_bound` (root). The exponent of the
statement is the conjugate `p' = p_*/(p_* − 1) ∈ (1,2)`, and the constant is
`C = max(C_I,1)·max(C_s,1)`.

## Proof

Write `a = 1/p_*`, `b = 1/p'` (`a + b = 1`). For a piece `q = (κ, l)` put
`A_q(x,z) = [x∈κ.T] Σ_{Γ: x→z, |Γ|=l} d^{-l}(d^l intW Γ)^{p_*}` (the `p_*`-moment of
`H_rdn_intwpow`) and `N_q(x,z) = [x∈κ.T] Σ_Γ d^{-l}` (the nominal mass).

1. **Hölder per piece** (`rdn_chain_dom_piece`, `Real.inner_le_weight_mul_Lp_of_nonneg` with
   weights `d^{-l}` and values `ρ(Γ) = d^l intW Γ`): `IW_q ≤ A_q^a N_q^b` entrywise.
2. **Hölder along products** (`rdn_chain_dom_mul`, `Real.inner_le_Lp_mul_Lq_of_nonneg` with
   exponents `p_*, p'`): the relation `K ≤ A^a N^b` passes to matrix products, so every chain
   satisfies `K_L ≤ A_L^a N_L^b`, and the matched entry
   `Σ_z K₁(v,z)K₂(x,z) ≤ (Σ_z A₁(v,z)A₂(x,z))^a (Σ_z N₁(v,z)N₂(x,z))^b` (`rdn_chain_sum_dom`).
   This is the Hölder over the tuples of descent paths of the source, carried out one factor at a
   time.
3. **First factor** (`rdn_chain_A_row`): the row sums of `A_q` are at most `C_I` because each
   piece starts in `κ.T` (the kernels carry the indicator), where `κ.Valid` holds
   (`RdPieceOK`); dropping the common endpoint, `Σ_z A₁(v,z)A₂(x,z) ≤ C_I'^{n}` ("Drop the common
   endpoint requirement, sum in the forward direction on each arm").
4. **Second factor** (`rdn_chain_N_chain`, `rdn_chain_N_match`): descent paths of a piece are
   simple paths of `G[κ.T] ≤ G[T]` (`rdn_chain_count`, adapted from `intW_sq_le_count`), so
   `N_q ≤ G^{G[T]}_{≤ l}`; splicing in `G[T]` (degree `≤ d+1`) costs `C_s(1 + l_j)` per appended
   piece and `C_s(1 + min(L₁, L₂))` for the two arms (`SCGreen.greenLe_symm`: "reverse the second
   arm"); `1 + min(L₁,L₂) ≤ ∏(1+l_i)`. The base case is the identity `≤ G_{≤0}`.
5. Raising to `p'`: `S^{p'} ≤ X^{a p'} Y` with `a p' = 1/(p_*−1) ≤ 1`, so
   `X^{a p'} ≤ C_I'^n` (`C_I' ≥ 1`).

Reuse (exact names): `SCGen.opathsN`, `SCGen.opaths`, `SCGen.kids`, `SCGen.mem_kids`,
`SCGen.IsSlotOrder`, `SCGen.sum_map_flatMap` (SCGenOrdPath); `NP.rd_intW_nonneg`
(SCClkRowsRd); `SCGreen.splice_bound`, `SCGreen.greenLe`, `SCGreen.greenLe_nonneg`,
`SCGreen.greenLe_symm` (sngreen, root); `Walks.greenLen`, `Walks.pl`, `Walks.mem_pl`,
`Walks.sum_path_eq_sum_live` (root); `restr`, `restr_le`, `rdIntRowT`, `rdChainK`, `RdPieceOK`,
`intRow`, `intW`, `bDisc` (SCClkRows defs); the path lemmas `intW_sq_le_kids_snd`,
`intW_sq_le_opathsN_succ`, `intW_sq_le_path_props`, `intW_sq_le_path_inj`,
`intW_sq_le_paths_nodup`, `intW_sq_le_count` of the node file `scclkrowsN_intW_sq_le.lean` are
copied (that file is not in the plan farm and node files do not import each other) and the count
is adapted to the restricted graph `restr G T`; Mathlib `Real.inner_le_weight_mul_Lp_of_nonneg`,
`Real.inner_le_Lp_mul_Lq_of_nonneg`, `Real.HolderConjugate.conjExponent`,
`Real.HolderTriple.one_sub_inv`, `Real.rpow_inv_rpow`, `Real.mul_rpow`, `Real.rpow_mul`,
`Real.rpow_le_rpow`, `Real.rpow_le_rpow_of_exponent_le`, `List.sum_toFinset`,
`List.IsChain.imp_of_mem_imp`, `SimpleGraph.degree_le_of_le`, `Matrix.mul_apply`,
`Matrix.one_apply`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace CritFPTAS
namespace SCClkRows
namespace NP

open Finset SimpleGraph

/-! ### Descent paths: combinatorics (copied from `scclkrowsN_intW_sq_le.lean`) -/

section paths

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem rdn_chain_kids_snd (R : Finset V) (l : List V) :
    (SCGen.kids R l).map Prod.snd = l := by
  induction l generalizing R with
  | nil => rfl
  | cons u l ih => simp [SCGen.kids, ih]

theorem rdn_chain_opathsN_succ (ord : Finset V → V → List V) (n : ℕ) (R : Finset V) (v z : V) :
    SCGen.opathsN ord (n + 1) R v z = if v = z then [[]] else
      (SCGen.kids (R.erase v) (ord R v)).flatMap
        (fun p => (SCGen.opathsN ord n p.1 p.2 z).map (fun γ => p :: γ)) := rfl

/-- Vertex sequences of descent paths are simple `G`-paths ending at the target. -/
theorem rdn_chain_path_props {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder G ord)
    (z : V) : ∀ (n : ℕ) (R : Finset V) (v : V) (Γ : List (Finset V × V)),
      Γ ∈ SCGen.opathsN ord n R v z →
      (∀ u ∈ Γ.map Prod.snd, u ∈ R ∧ u ≠ v) ∧ (v :: Γ.map Prod.snd).Nodup ∧
        (v :: Γ.map Prod.snd).IsChain G.Adj ∧ (v :: Γ.map Prod.snd).getLast? = some z := by
  intro n
  induction n with
  | zero => intro R v Γ h; simp [SCGen.opathsN] at h
  | succ n ih =>
    intro R v Γ h
    rw [rdn_chain_opathsN_succ] at h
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
theorem rdn_chain_path_inj {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder G ord)
    (z : V) : ∀ (n : ℕ) (R : Finset V) (v : V) (Γ₁ Γ₂ : List (Finset V × V)),
      Γ₁ ∈ SCGen.opathsN ord n R v z → Γ₂ ∈ SCGen.opathsN ord n R v z →
        Γ₁.map Prod.snd = Γ₂.map Prod.snd → Γ₁ = Γ₂ := by
  intro n
  induction n with
  | zero => intro R v Γ₁ Γ₂ h; simp [SCGen.opathsN] at h
  | succ n ih =>
    intro R v Γ₁ Γ₂ h₁ h₂ he
    rw [rdn_chain_opathsN_succ] at h₁ h₂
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
        rw [rdn_chain_kids_snd]; exact (hord R v).1
      have hq : q₁ = q₂ := List.inj_on_of_nodup_map hnd hq₁ hq₂ he.1
      subst hq
      rw [ih q₁.1 q₁.2 Γ₁' Γ₂' hΓ₁' hΓ₂' he.2]

/-- The lists of descent paths are duplicate-free. -/
theorem rdn_chain_paths_nodup {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder G ord)
    (z : V) : ∀ (n : ℕ) (R : Finset V) (v : V), (SCGen.opathsN ord n R v z).Nodup := by
  intro n
  induction n with
  | zero => intro R v; simp [SCGen.opathsN]
  | succ n ih =>
    intro R v
    rw [rdn_chain_opathsN_succ]
    split_ifs
    · simp
    · rw [List.nodup_flatMap]
      refine ⟨fun q _ => (ih q.1 q.2).map List.cons_injective, ?_⟩
      have hnd : ((SCGen.kids (R.erase v) (ord R v)).map Prod.snd).Nodup := by
        rw [rdn_chain_kids_snd]; exact (hord R v).1
      have hp : List.Pairwise (fun a b : Finset V × V => a.2 ≠ b.2)
          (SCGen.kids (R.erase v) (ord R v)) := List.pairwise_map.1 hnd
      refine hp.imp fun {a b} hab => ?_
      intro γ ha hb
      rw [List.mem_map] at ha hb
      obtain ⟨γ₁, -, rfl⟩ := ha
      obtain ⟨γ₂, -, h⟩ := hb
      exact hab (by rw [(List.cons.inj h).1])

variable [Fintype V]

/-- **Paths to simple paths of `G[T]`** (adapted from `intW_sq_le_count`): for a start `x ∈ R ⊆ T`,
`d^{-l}·#{descent paths x → z of length l} ≤ G^{G[T]}_l(x,z)`. -/
theorem rdn_chain_count {d : ℕ} {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder G ord)
    (n : ℕ) {R T : Finset V} {x : V} (hx : x ∈ R) (hRT : R ⊆ T) (z : V) (l : ℕ) :
    ((d : ℝ)⁻¹) ^ l * (((SCGen.opathsN ord n R x z).filter (fun Γ => Γ.length = l)).length : ℝ) ≤
      Walks.greenLen (restr G T) d l x z := by
  have hnd : ((SCGen.opathsN ord n R x z).filter (fun Γ => Γ.length = l)).Nodup :=
    (rdn_chain_paths_nodup hord z n R x).filter _
  have hsub : ((SCGen.opathsN ord n R x z).filter (fun Γ => Γ.length = l)).toFinset.image
      (fun Γ : List (Finset V × V) => x :: Γ.map Prod.snd) ⊆
        (Walks.pl (restr G T) x z).filter (fun L => L.length - 1 = l) := by
    intro L hL
    rw [Finset.mem_image] at hL
    obtain ⟨Γ, hΓ, rfl⟩ := hL
    rw [List.mem_toFinset, List.mem_filter] at hΓ
    obtain ⟨hΓ, hlen⟩ := hΓ
    obtain ⟨h1, h2, h3, h4⟩ := rdn_chain_path_props hord z n R x Γ hΓ
    have hmem : ∀ u ∈ x :: Γ.map Prod.snd, u ∈ T := by
      intro u hu
      rcases List.mem_cons.1 hu with rfl | hu
      · exact hRT hx
      · exact hRT (h1 u hu).1
    have hch : (x :: Γ.map Prod.snd).IsChain (restr G T).Adj :=
      h3.imp_of_mem_imp fun a b ha hb hab =>
        (show G.Adj a b ∧ a ∈ T ∧ b ∈ T from ⟨hab, hmem a ha, hmem b hb⟩)
    rw [Finset.mem_filter, Walks.mem_pl]
    refine ⟨⟨rfl, h4, h2, hch⟩, ?_⟩
    simp only [List.length_cons, List.length_map, Nat.add_sub_cancel]
    simpa using hlen
  have hinj : Set.InjOn (fun Γ : List (Finset V × V) => x :: Γ.map Prod.snd)
      ↑((SCGen.opathsN ord n R x z).filter (fun Γ => Γ.length = l)).toFinset := by
    intro Γ₁ h₁ Γ₂ h₂ he
    simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter] at h₁ h₂
    exact rdn_chain_path_inj hord z n R x Γ₁ Γ₂ h₁.1 h₂.1 (List.cons.inj he).2
  have hcard : (((SCGen.opathsN ord n R x z).filter (fun Γ => Γ.length = l)).length : ℝ) ≤
      ((Walks.pl (restr G T) x z).filter (fun L => L.length - 1 = l)).card := by
    rw [← List.toFinset_card_of_nodup hnd, ← Finset.card_image_of_injOn hinj]
    exact_mod_cast Finset.card_le_card hsub
  have hgreen : Walks.greenLen (restr G T) d l x z =
      ((Walks.pl (restr G T) x z).filter (fun L => L.length - 1 = l)).card * ((d : ℝ)⁻¹) ^ l := by
    unfold Walks.greenLen Walks.pl
    rw [Finset.sum_filter]
    have h := Walks.sum_path_eq_sum_live (restr G T)
      (fun m => if m = l then ((d : ℝ)⁻¹) ^ m else 0) x z
    rw [h, ← Finset.sum_filter]
    rw [Finset.sum_congr rfl (g := fun _ => ((d : ℝ)⁻¹) ^ l)
      (fun L hL => by rw [(Finset.mem_filter.1 hL).2])]
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [hgreen, mul_comm (((d : ℝ)⁻¹) ^ l)]
  exact mul_le_mul_of_nonneg_right hcard (by positivity)

end paths

/-! ### Green-function facts -/

section green

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem rdn_chain_greenLen_le (H : SimpleGraph V) [DecidableRel H.Adj] (d l : ℕ) (x z : V) :
    Walks.greenLen H d l x z ≤ SCGreen.greenLe H d l x z := by
  unfold Walks.greenLen SCGreen.greenLe
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_)
    fun _ _ _ => pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _
  rw [Finset.mem_filter] at hp ⊢
  exact ⟨hp.1, hp.2.le⟩

/-- The identity is dominated by `G_{≤0}` (the trivial path). -/
theorem rdn_chain_one_le_greenLe0 (H : SimpleGraph V) [DecidableRel H.Adj] (d : ℕ) (x z : V) :
    (1 : Matrix V V ℝ) x z ≤ SCGreen.greenLe H d 0 x z := by
  rw [Matrix.one_apply]
  split_ifs with h
  · subst h
    unfold SCGreen.greenLe
    have hmem : (SimpleGraph.Path.nil : H.Path x x) ∈
        (univ : Finset (H.Path x x)).filter (fun p => p.1.length ≤ 0) := by
      simp
    have := Finset.single_le_sum (f := fun p : H.Path x x => ((d : ℝ)⁻¹) ^ p.1.length)
      (fun p _ => pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _) hmem
    simpa using this
  · exact SCGreen.greenLe_nonneg H d 0 x z

end green

/-! ### Hölder -/

theorem rdn_chain_holder2 {ι : Type*} (s : Finset ι) {p q : ℝ} (hpq : p.HolderConjugate q)
    (P Q : ι → ℝ) (hP : ∀ i ∈ s, 0 ≤ P i) (hQ : ∀ i ∈ s, 0 ≤ Q i) :
    ∑ i ∈ s, P i ^ p⁻¹ * Q i ^ q⁻¹ ≤ (∑ i ∈ s, P i) ^ p⁻¹ * (∑ i ∈ s, Q i) ^ q⁻¹ := by
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg s (f := fun i => P i ^ p⁻¹)
    (g := fun i => Q i ^ q⁻¹) hpq (fun i hi => Real.rpow_nonneg (hP i hi) _)
    (fun i hi => Real.rpow_nonneg (hQ i hi) _)
  have e1 : ∑ i ∈ s, (P i ^ p⁻¹) ^ p = ∑ i ∈ s, P i :=
    sum_congr rfl fun i hi => Real.rpow_inv_rpow (hP i hi) hpq.left_pos.ne'
  have e2 : ∑ i ∈ s, (Q i ^ q⁻¹) ^ q = ∑ i ∈ s, Q i :=
    sum_congr rfl fun i hi => Real.rpow_inv_rpow (hQ i hi) hpq.right_pos.ne'
  rw [e1, e2, one_div, one_div] at h
  exact h

/-- Hölder for a sum of products of two dominated families. -/
theorem rdn_chain_sum_dom {ι : Type*} (s : Finset ι) {p q : ℝ} (hpq : p.HolderConjugate q)
    (k₁ a₁ n₁ k₂ a₂ n₂ : ι → ℝ)
    (h₁ : ∀ i ∈ s, 0 ≤ k₁ i ∧ 0 ≤ a₁ i ∧ 0 ≤ n₁ i ∧ k₁ i ≤ a₁ i ^ p⁻¹ * n₁ i ^ q⁻¹)
    (h₂ : ∀ i ∈ s, 0 ≤ k₂ i ∧ 0 ≤ a₂ i ∧ 0 ≤ n₂ i ∧ k₂ i ≤ a₂ i ^ p⁻¹ * n₂ i ^ q⁻¹) :
    ∑ i ∈ s, k₁ i * k₂ i ≤ (∑ i ∈ s, a₁ i * a₂ i) ^ p⁻¹ * (∑ i ∈ s, n₁ i * n₂ i) ^ q⁻¹ := by
  calc ∑ i ∈ s, k₁ i * k₂ i ≤ ∑ i ∈ s, (a₁ i * a₂ i) ^ p⁻¹ * (n₁ i * n₂ i) ^ q⁻¹ := by
        refine sum_le_sum fun i hi => ?_
        obtain ⟨k1, a1, n1, e1⟩ := h₁ i hi
        obtain ⟨k2, a2, n2, e2⟩ := h₂ i hi
        rw [Real.mul_rpow a1 a2, Real.mul_rpow n1 n2]
        calc k₁ i * k₂ i ≤ (a₁ i ^ p⁻¹ * n₁ i ^ q⁻¹) * (a₂ i ^ p⁻¹ * n₂ i ^ q⁻¹) :=
              mul_le_mul e1 e2 k2 (mul_nonneg (Real.rpow_nonneg a1 _) (Real.rpow_nonneg n1 _))
          _ = _ := by ring
    _ ≤ _ := rdn_chain_holder2 s hpq _ _ (fun i hi => mul_nonneg (h₁ i hi).2.1 (h₂ i hi).2.1)
        (fun i hi => mul_nonneg (h₁ i hi).2.2.1 (h₂ i hi).2.2.1)

/-! ### Domination of kernels -/

section dom

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `K ≤ A^a N^b` entrywise, all three nonnegative. -/
def rdnChainDom (a b : ℝ) (K A N : Matrix V V ℝ) : Prop :=
  ∀ x z, 0 ≤ K x z ∧ 0 ≤ A x z ∧ 0 ≤ N x z ∧ K x z ≤ A x z ^ a * N x z ^ b

theorem rdn_chain_dom_one {a b : ℝ} : rdnChainDom a b (1 : Matrix V V ℝ) 1 1 := by
  intro x z
  rw [Matrix.one_apply]
  split_ifs
  · simp
  · exact ⟨le_rfl, le_rfl, le_rfl,
      mul_nonneg (Real.rpow_nonneg le_rfl _) (Real.rpow_nonneg le_rfl _)⟩

theorem rdn_chain_dom_mul {p q : ℝ} (hpq : p.HolderConjugate q) {K₁ A₁ N₁ K₂ A₂ N₂ : Matrix V V ℝ}
    (h₁ : rdnChainDom p⁻¹ q⁻¹ K₁ A₁ N₁) (h₂ : rdnChainDom p⁻¹ q⁻¹ K₂ A₂ N₂) :
    rdnChainDom p⁻¹ q⁻¹ (K₁ * K₂) (A₁ * A₂) (N₁ * N₂) := by
  intro x z
  simp only [Matrix.mul_apply]
  refine ⟨sum_nonneg fun y _ => mul_nonneg (h₁ x y).1 (h₂ y z).1,
    sum_nonneg fun y _ => mul_nonneg (h₁ x y).2.1 (h₂ y z).2.1,
    sum_nonneg fun y _ => mul_nonneg (h₁ x y).2.2.1 (h₂ y z).2.2.1, ?_⟩
  exact rdn_chain_sum_dom univ hpq (fun y => K₁ x y) (fun y => A₁ x y) (fun y => N₁ x y)
    (fun y => K₂ y z) (fun y => A₂ y z) (fun y => N₂ y z) (fun y _ => h₁ x y) (fun y _ => h₂ y z)

theorem rdn_chain_prod_nonneg :
    ∀ L : List (Matrix V V ℝ), (∀ M ∈ L, ∀ x z, 0 ≤ M x z) → ∀ x z, 0 ≤ L.prod x z
  | [], _, x, z => by
    rw [List.prod_nil, Matrix.one_apply]; split_ifs <;> norm_num
  | M :: L, h, x, z => by
    rw [List.prod_cons, Matrix.mul_apply]
    exact sum_nonneg fun y _ => mul_nonneg (h M List.mem_cons_self x y)
      (rdn_chain_prod_nonneg L (fun M' hM' => h M' (List.mem_cons_of_mem _ hM')) y z)

variable (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

/-- The `p`-moment kernel of a piece (the summand of `RdIntWPowStmt`), restricted to sources in
the configuration's set. -/
def rdnChainA (p : ℝ) (q : DescCfg V × ℕ) : Matrix V V ℝ := fun x z =>
  if x ∈ q.1.T then
    (((SCGen.opaths q.1.ord q.1.T x z).filter (fun Γ => Γ.length = q.2)).map (fun Γ =>
      ((d : ℝ)⁻¹) ^ q.2 * ((d : ℝ) ^ q.2 * intW G d (bDisc q.1.b q.1.τ) Γ) ^ p)).sum
  else 0

/-- The nominal-mass kernel of a piece: `d^{-l}` times the number of descent paths. -/
def rdnChainN (q : DescCfg V × ℕ) : Matrix V V ℝ := fun x z =>
  if x ∈ q.1.T then
    (((SCGen.opaths q.1.ord q.1.T x z).filter (fun Γ => Γ.length = q.2)).map (fun _ =>
      ((d : ℝ)⁻¹) ^ q.2)).sum
  else 0

/-- The chain of moment kernels. -/
def rdnChainAK (p : ℝ) (L : List (DescCfg V × ℕ)) : Matrix V V ℝ :=
  (L.map (rdnChainA G d p)).prod

/-- The chain of nominal-mass kernels. -/
def rdnChainNK (L : List (DescCfg V × ℕ)) : Matrix V V ℝ :=
  (L.map (rdnChainN d)).prod

theorem rdn_chain_K_nil : rdChainK G d ([] : List (DescCfg V × ℕ)) = 1 := by
  simp [rdChainK]

theorem rdn_chain_K_cons (q : DescCfg V × ℕ) (L : List (DescCfg V × ℕ)) :
    rdChainK G d (q :: L) = rdIntRowT G d q.1 q.2 * rdChainK G d L := by
  simp [rdChainK]

theorem rdn_chain_AK_nil (p : ℝ) : rdnChainAK G d p ([] : List (DescCfg V × ℕ)) = 1 := by
  simp [rdnChainAK]

theorem rdn_chain_AK_cons (p : ℝ) (q : DescCfg V × ℕ) (L : List (DescCfg V × ℕ)) :
    rdnChainAK G d p (q :: L) = rdnChainA G d p q * rdnChainAK G d p L := by
  simp [rdnChainAK]

theorem rdn_chain_NK_nil : rdnChainNK d ([] : List (DescCfg V × ℕ)) = 1 := by
  simp [rdnChainNK]

theorem rdn_chain_NK_cons (q : DescCfg V × ℕ) (L : List (DescCfg V × ℕ)) :
    rdnChainNK d (q :: L) = rdnChainN d q * rdnChainNK d L := by
  simp [rdnChainNK]

theorem rdn_chain_N_nonneg (q : DescCfg V × ℕ) (x z : V) : 0 ≤ rdnChainN d q x z := by
  unfold rdnChainN
  split_ifs
  · refine List.sum_nonneg fun y hy => ?_
    obtain ⟨Γ, -, rfl⟩ := List.mem_map.1 hy
    positivity
  · exact le_rfl

theorem rdn_chain_NK_nonneg (L : List (DescCfg V × ℕ)) (x z : V) : 0 ≤ rdnChainNK d L x z := by
  refine rdn_chain_prod_nonneg _ (fun M hM => ?_) x z
  obtain ⟨q, -, rfl⟩ := List.mem_map.1 hM
  exact rdn_chain_N_nonneg d q

theorem rdn_chain_A_nonneg (p : ℝ) (q : DescCfg V × ℕ) (hb : ∀ v, 0 ≤ q.1.b v) (x z : V) :
    0 ≤ rdnChainA G d p q x z := by
  unfold rdnChainA
  split_ifs
  · refine List.sum_nonneg fun y hy => ?_
    obtain ⟨Γ, -, rfl⟩ := List.mem_map.1 hy
    refine mul_nonneg (by positivity) (Real.rpow_nonneg (mul_nonneg (by positivity) ?_) _)
    exact rd_intW_nonneg d (fun v => mul_nonneg (hb v) (Real.exp_pos _).le) Γ
  · exact le_rfl

/-- **Hölder per piece**: `IW_q ≤ A_q^{1/p} N_q^{1/q}`. -/
theorem rdn_chain_dom_piece {p q' : ℝ} (hpq : p.HolderConjugate q') (hd : 0 < d) (κ : DescCfg V)
    (l : ℕ) (hb : ∀ v, 0 ≤ κ.b v) (hord : SCGen.IsSlotOrder G κ.ord) :
    rdnChainDom p⁻¹ q'⁻¹ (rdIntRowT G d κ l) (rdnChainA G d p (κ, l)) (rdnChainN d (κ, l)) := by
  intro x z
  have hA := rdn_chain_A_nonneg G d p (κ, l) hb x z
  have hN := rdn_chain_N_nonneg d (κ, l) x z
  unfold rdIntRowT
  unfold rdnChainA at hA ⊢
  unfold rdnChainN at hN ⊢
  simp only at hA hN ⊢
  split_ifs with hx
  · rw [if_pos hx] at hA hN
    have hc : ∀ v, 0 ≤ bDisc κ.b κ.τ v := fun v => mul_nonneg (hb v) (Real.exp_pos _).le
    have hW : ∀ Γ, 0 ≤ intW G d (bDisc κ.b κ.τ) Γ := fun Γ => rd_intW_nonneg d hc Γ
    have hK : 0 ≤ intRow G d κ x l z := by
      unfold intRow
      refine List.sum_nonneg fun y hy => ?_
      obtain ⟨Γ, -, rfl⟩ := List.mem_map.1 hy
      exact hW Γ
    refine ⟨hK, hA, hN, ?_⟩
    have hnd : ((SCGen.opaths κ.ord κ.T x z).filter (fun Γ => Γ.length = l)).Nodup :=
      (rdn_chain_paths_nodup hord z _ κ.T x).filter _
    have hdl : ((d : ℝ)⁻¹) ^ l * (d : ℝ) ^ l = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ (by exact_mod_cast hd.ne'), one_pow]
    have e : ∀ Γ, ((d : ℝ)⁻¹) ^ l * ((d : ℝ) ^ l * intW G d (bDisc κ.b κ.τ) Γ) =
        intW G d (bDisc κ.b κ.τ) Γ := by
      intro Γ; rw [← mul_assoc, hdl, one_mul]
    have key := Real.inner_le_weight_mul_Lp_of_nonneg
      ((SCGen.opaths κ.ord κ.T x z).filter (fun Γ => Γ.length = l)).toFinset hpq.lt.le
      (fun _ => ((d : ℝ)⁻¹) ^ l) (fun Γ => (d : ℝ) ^ l * intW G d (bDisc κ.b κ.τ) Γ)
      (fun _ => by positivity) (fun Γ => mul_nonneg (by positivity) (hW Γ))
    simp only [e] at key
    rw [hpq.one_sub_inv, List.sum_toFinset _ hnd, List.sum_toFinset _ hnd,
      List.sum_toFinset _ hnd] at key
    unfold intRow
    rw [mul_comm]
    exact key
  · rw [if_neg hx] at hA hN
    exact ⟨le_rfl, le_rfl, le_rfl,
      mul_nonneg (Real.rpow_nonneg le_rfl _) (Real.rpow_nonneg le_rfl _)⟩

/-- **Hölder along a chain**: `K_L ≤ A_L^{1/p} N_L^{1/q}`. -/
theorem rdn_chain_dom_chain {p q' : ℝ} (hpq : p.HolderConjugate q') (hd : 0 < d) (T : Finset V) :
    ∀ L : List (DescCfg V × ℕ), (∀ q ∈ L, RdPieceOK G d T q) →
      rdnChainDom p⁻¹ q'⁻¹ (rdChainK G d L) (rdnChainAK G d p L) (rdnChainNK d L)
  | [], _ => by
    rw [rdn_chain_K_nil, rdn_chain_AK_nil, rdn_chain_NK_nil]; exact rdn_chain_dom_one
  | q :: L, h => by
    rw [rdn_chain_K_cons, rdn_chain_AK_cons, rdn_chain_NK_cons]
    have hq := h q List.mem_cons_self
    exact rdn_chain_dom_mul hpq
      (rdn_chain_dom_piece G d hpq hd q.1 q.2 (fun v => (hq.2.1 v).1) hq.2.2.2)
      (rdn_chain_dom_chain hpq hd T L (fun q' hq' => h q' (List.mem_cons_of_mem _ hq')))

/-- **First factor**: row sums of the chain of moment kernels. -/
theorem rdn_chain_A_row {p CA : ℝ} (hCA : 0 ≤ CA) (T : Finset V)
    (hrow : ∀ q : DescCfg V × ℕ, RdPieceOK G d T q → ∀ x, ∑ z, rdnChainA G d p q x z ≤ CA) :
    ∀ L : List (DescCfg V × ℕ), (∀ q ∈ L, RdPieceOK G d T q) →
      ∀ x, ∑ z, rdnChainAK G d p L x z ≤ CA ^ L.length
  | [], _, x => by
    rw [rdn_chain_AK_nil]
    simp [Matrix.one_apply]
  | q :: L, h, x => by
    have hq := h q List.mem_cons_self
    have IH := rdn_chain_A_row hCA T hrow L (fun q' hq' => h q' (List.mem_cons_of_mem _ hq'))
    rw [rdn_chain_AK_cons]
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    calc ∑ y, ∑ z, rdnChainA G d p q x y * rdnChainAK G d p L y z
        = ∑ y, rdnChainA G d p q x y * ∑ z, rdnChainAK G d p L y z := by simp [mul_sum]
      _ ≤ ∑ y, rdnChainA G d p q x y * CA ^ L.length :=
          sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (IH y)
            (rdn_chain_A_nonneg G d p q (fun v => (hq.2.1 v).1) x y)
      _ = (∑ y, rdnChainA G d p q x y) * CA ^ L.length := by rw [sum_mul]
      _ ≤ CA * CA ^ L.length := mul_le_mul_of_nonneg_right (hrow q hq x) (pow_nonneg hCA _)
      _ = CA ^ (q :: L).length := by rw [List.length_cons, pow_succ, mul_comm]

/-- A piece's nominal mass is dominated by `G^{G[T]}_{≤ l}`. -/
theorem rdn_chain_N_le (T : Finset V) (q : DescCfg V × ℕ) (hq : RdPieceOK G d T q) (x z : V) :
    rdnChainN d q x z ≤ SCGreen.greenLe (restr G T) d q.2 x z := by
  unfold rdnChainN
  split_ifs with hx
  · rw [List.map_const', List.sum_replicate, nsmul_eq_mul, mul_comm]
    refine le_trans ?_ (rdn_chain_greenLen_le (restr G T) d q.2 x z)
    exact rdn_chain_count (G := G) hq.2.2.2 _ hx hq.1 z q.2
  · exact SCGreen.greenLe_nonneg _ d _ x z

theorem rdn_chain_prod_one_le (L : List (DescCfg V × ℕ)) :
    1 ≤ (L.map (fun q => (q.2 : ℝ) + 1)).prod := by
  induction L with
  | nil => simp
  | cons q L ih =>
    rw [List.map_cons, List.prod_cons]
    have : (1 : ℝ) ≤ (q.2 : ℝ) + 1 := by linarith [(Nat.cast_nonneg q.2 : (0 : ℝ) ≤ q.2)]
    nlinarith

theorem rdn_chain_sum_le_prod (L : List (DescCfg V × ℕ)) :
    (((L.map Prod.snd).sum : ℕ) : ℝ) + 1 ≤ (L.map (fun q => (q.2 : ℝ) + 1)).prod := by
  induction L with
  | nil => simp
  | cons q L ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.prod_cons, Nat.cast_add]
    have h1 := rdn_chain_prod_one_le L
    have h0 : (0 : ℝ) ≤ q.2 := Nat.cast_nonneg _
    nlinarith

theorem rdn_chain_prod_sq (L : List (DescCfg V × ℕ)) :
    (L.map (fun q => ((q.2 : ℝ) + 1) ^ 2)).prod = ((L.map (fun q => (q.2 : ℝ) + 1)).prod) ^ 2 := by
  induction L with
  | nil => simp
  | cons q L ih => rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, mul_pow]

/-- **Second factor, one arm**: splicing the pieces of a chain in `G[T]`. -/
theorem rdn_chain_N_chain {Cs : ℝ} (hCs : 0 ≤ Cs) (T : Finset V)
    (hspl : ∀ (w h : ℕ) (x y : V),
      ∑ v, SCGreen.greenLe (restr G T) d w x v * SCGreen.greenLe (restr G T) d h v y ≤
        Cs * (((min w h : ℕ) : ℝ) + 1) * SCGreen.greenLe (restr G T) d (w + h) x y) :
    ∀ L : List (DescCfg V × ℕ), (∀ q ∈ L, RdPieceOK G d T q) → ∀ x z,
      rdnChainNK d L x z ≤ Cs ^ L.length * (L.map (fun q => (q.2 : ℝ) + 1)).prod *
        SCGreen.greenLe (restr G T) d (L.map Prod.snd).sum x z
  | [], _, x, z => by
    rw [rdn_chain_NK_nil]
    simpa using rdn_chain_one_le_greenLe0 (restr G T) d x z
  | q :: L, h, x, z => by
    have hq := h q List.mem_cons_self
    have IH := rdn_chain_N_chain hCs T hspl L (fun q' hq' => h q' (List.mem_cons_of_mem _ hq'))
    set B := Cs ^ L.length * (L.map (fun q => (q.2 : ℝ) + 1)).prod with hB
    have hB0 : 0 ≤ B := mul_nonneg (pow_nonneg hCs _)
      (le_trans zero_le_one (rdn_chain_prod_one_le L))
    rw [rdn_chain_NK_cons, Matrix.mul_apply]
    have hmin : (((min q.2 (L.map Prod.snd).sum : ℕ) : ℝ) + 1) ≤ (q.2 : ℝ) + 1 := by
      have : ((min q.2 (L.map Prod.snd).sum : ℕ) : ℝ) ≤ q.2 := by exact_mod_cast min_le_left _ _
      linarith
    calc ∑ y, rdnChainN d q x y * rdnChainNK d L y z
        ≤ ∑ y, SCGreen.greenLe (restr G T) d q.2 x y *
            (B * SCGreen.greenLe (restr G T) d (L.map Prod.snd).sum y z) :=
          sum_le_sum fun y _ => mul_le_mul (rdn_chain_N_le G d T q hq x y) (IH y z)
            (rdn_chain_NK_nonneg d L y z) (SCGreen.greenLe_nonneg _ d _ x y)
      _ = B * ∑ y, SCGreen.greenLe (restr G T) d q.2 x y *
            SCGreen.greenLe (restr G T) d (L.map Prod.snd).sum y z := by
          rw [mul_sum]; refine sum_congr rfl fun y _ => by ring
      _ ≤ B * (Cs * (((min q.2 (L.map Prod.snd).sum : ℕ) : ℝ) + 1) *
            SCGreen.greenLe (restr G T) d (q.2 + (L.map Prod.snd).sum) x z) :=
          mul_le_mul_of_nonneg_left (hspl _ _ x z) hB0
      _ ≤ B * (Cs * ((q.2 : ℝ) + 1) *
            SCGreen.greenLe (restr G T) d (q.2 + (L.map Prod.snd).sum) x z) := by
          refine mul_le_mul_of_nonneg_left ?_ hB0
          refine mul_le_mul_of_nonneg_right ?_ (SCGreen.greenLe_nonneg _ d _ x z)
          exact mul_le_mul_of_nonneg_left hmin hCs
      _ = Cs ^ (q :: L).length * ((q :: L).map (fun q => (q.2 : ℝ) + 1)).prod *
            SCGreen.greenLe (restr G T) d ((q :: L).map Prod.snd).sum x z := by
          rw [hB, List.length_cons, List.map_cons, List.prod_cons, List.map_cons, List.sum_cons,
            pow_succ]
          ring

end dom

/-! ### The main theorem -/

/-- **Helper `rdn_chain` [CHAIN-HOLDER]** (clocks.md §5: "The nominal mass of the matched paths is
at most `C^{k+2}(1+r)²∏_{prefix pieces}(1+l_j) G^H_{≤10r}(v,x)`. Indeed reverse the second arm and
splice the simple pieces successively, paying `C(1+l_j)` to append a length `l_j`. Use Hölder with
`p_*, p'`"), from `rdn_intwpow` (`may_assume`). -/
theorem rdn_chain {d : ℕ} (hd : 2 ≤ d)
    (H_rdn_intwpow : RdIntWPowStmt d) : RdChainStmt d := by
  obtain ⟨p, c, CI, hp2, hc, hCI, Hint⟩ := H_rdn_intwpow
  obtain ⟨Cs0, hCs0, hspl⟩ := SCGreen.splice_bound.{0} hd
  have hp1 : 1 < p := by linarith
  have hpq : p.HolderConjugate (Real.conjExponent p) := Real.HolderConjugate.conjExponent hp1
  set q := Real.conjExponent p with hqdef
  have hq1 : 1 < q := hpq.symm.lt
  have hq2 : q < 2 := by
    rw [hqdef, Real.conjExponent, div_lt_iff₀ (by linarith)]; linarith
  have hd0 : 0 < d := by omega
  set CA := max CI 1 with hCA
  set Cs := max Cs0 1 with hCs
  have hCA1 : 1 ≤ CA := le_max_right _ _
  have hCs1 : 1 ≤ Cs := le_max_right _ _
  refine ⟨q, CA * Cs, hq1, hq2, by positivity, ?_⟩
  intro V _ _ G _ hdeg T L₁ L₂ hL v x
  -- the splice bound in `G[T]`
  have hdegT : ∀ w, (restr G T).degree w ≤ d + 1 := fun w =>
    le_trans (SimpleGraph.degree_le_of_le (restr_le G T)) (hdeg w)
  have hsplT : ∀ (w h : ℕ) (x y : V),
      ∑ u, SCGreen.greenLe (restr G T) d w x u * SCGreen.greenLe (restr G T) d h u y ≤
        Cs * (((min w h : ℕ) : ℝ) + 1) * SCGreen.greenLe (restr G T) d (w + h) x y := by
    intro w h x y
    refine le_trans (hspl V (restr G T) hdegT w h x y) ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) ?_)
      (SCGreen.greenLe_nonneg _ d _ x y)
    positivity
  have hL₁ : ∀ q' ∈ L₁, RdPieceOK G d T q' := fun q' h => hL q' (List.mem_append_left _ h)
  have hL₂ : ∀ q' ∈ L₂, RdPieceOK G d T q' := fun q' h => hL q' (List.mem_append_right _ h)
  -- the first-factor row bound per piece
  have hrow : ∀ q' : DescCfg V × ℕ, RdPieceOK G d T q' → ∀ y,
      ∑ z, rdnChainA G d p q' y z ≤ CA := by
    intro q' hq' y
    unfold rdnChainA
    by_cases hy : y ∈ q'.1.T
    · simp only [if_pos hy]
      have hval : q'.1.Valid G d y := ⟨hy, hq'.2.1, hq'.2.2.1, hq'.2.2.2⟩
      refine le_trans (Hint V G hdeg q'.1 y hval q'.2) ?_
      have hexp : Real.exp (-(c * min q'.1.τ 1 * q'.2)) ≤ 1 := by
        rw [Real.exp_le_one_iff, neg_nonpos]
        exact mul_nonneg (mul_nonneg hc.le (le_min hq'.2.2.1 zero_le_one)) (Nat.cast_nonneg _)
      calc CI * Real.exp (-(c * min q'.1.τ 1 * q'.2)) ≤ CI * 1 :=
            mul_le_mul_of_nonneg_left hexp hCI
        _ ≤ CA := by rw [mul_one]; exact le_max_left _ _
    · simp only [if_neg hy, sum_const_zero]
      linarith
  -- Hölder
  have hD₁ := rdn_chain_dom_chain G d hpq hd0 T L₁ hL₁
  have hD₂ := rdn_chain_dom_chain G d hpq hd0 T L₂ hL₂
  set S := ∑ z, rdChainK G d L₁ v z * rdChainK G d L₂ x z with hSdef
  set X := ∑ z, rdnChainAK G d p L₁ v z * rdnChainAK G d p L₂ x z with hXdef
  set Y := ∑ z, rdnChainNK d L₁ v z * rdnChainNK d L₂ x z with hYdef
  have hS0 : 0 ≤ S := sum_nonneg fun z _ => mul_nonneg (hD₁ v z).1 (hD₂ x z).1
  have hX0 : 0 ≤ X := sum_nonneg fun z _ => mul_nonneg (hD₁ v z).2.1 (hD₂ x z).2.1
  have hY0 : 0 ≤ Y := sum_nonneg fun z _ => mul_nonneg (hD₁ v z).2.2.1 (hD₂ x z).2.2.1
  have hSXY : S ≤ X ^ p⁻¹ * Y ^ q⁻¹ :=
    rdn_chain_sum_dom univ hpq (fun z => rdChainK G d L₁ v z) (fun z => rdnChainAK G d p L₁ v z)
      (fun z => rdnChainNK d L₁ v z) (fun z => rdChainK G d L₂ x z)
      (fun z => rdnChainAK G d p L₂ x z) (fun z => rdnChainNK d L₂ x z)
      (fun z _ => hD₁ v z) (fun z _ => hD₂ x z)
  -- the first factor
  have hX : X ≤ CA ^ (L₁.length + L₂.length) := by
    have r₁ := rdn_chain_A_row G d (le_trans zero_le_one hCA1) T hrow L₁ hL₁ v
    have r₂ := rdn_chain_A_row G d (le_trans zero_le_one hCA1) T hrow L₂ hL₂ x
    have hA2 : ∀ z, rdnChainAK G d p L₂ x z ≤ ∑ z', rdnChainAK G d p L₂ x z' := fun z =>
      single_le_sum (f := fun z' => rdnChainAK G d p L₂ x z') (fun z' _ => (hD₂ x z').2.1)
        (mem_univ z)
    calc X ≤ ∑ z, rdnChainAK G d p L₁ v z * ∑ z', rdnChainAK G d p L₂ x z' :=
          sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hA2 z) (hD₁ v z).2.1
      _ = (∑ z, rdnChainAK G d p L₁ v z) * ∑ z', rdnChainAK G d p L₂ x z' := by rw [sum_mul]
      _ ≤ CA ^ L₁.length * CA ^ L₂.length :=
          mul_le_mul r₁ r₂ (sum_nonneg fun z _ => (hD₂ x z).2.1) (pow_nonneg (by linarith) _)
      _ = CA ^ (L₁.length + L₂.length) := by rw [pow_add]
  -- the second factor
  set P₁ := (L₁.map (fun q' => (q'.2 : ℝ) + 1)).prod with hP₁
  set P₂ := (L₂.map (fun q' => (q'.2 : ℝ) + 1)).prod with hP₂
  set s₁ := (L₁.map Prod.snd).sum with hs₁
  set s₂ := (L₂.map Prod.snd).sum with hs₂
  have hP₁1 : 1 ≤ P₁ := rdn_chain_prod_one_le L₁
  have hP₂1 : 1 ≤ P₂ := rdn_chain_prod_one_le L₂
  have hCs0' : 0 ≤ Cs := by linarith
  have hY : Y ≤ Cs ^ (L₁.length + L₂.length + 1) * (P₁ * P₂) ^ 2 *
      SCGreen.greenLe (restr G T) d (s₁ + s₂) v x := by
    have n₁ := rdn_chain_N_chain G d hCs0' T hsplT L₁ hL₁ v
    have n₂ := rdn_chain_N_chain G d hCs0' T hsplT L₂ hL₂ x
    have hB₁ : 0 ≤ Cs ^ L₁.length * P₁ := mul_nonneg (pow_nonneg hCs0' _) (by linarith)
    have hB₂ : 0 ≤ Cs ^ L₂.length * P₂ := mul_nonneg (pow_nonneg hCs0' _) (by linarith)
    have hmin : (((min s₁ s₂ : ℕ) : ℝ) + 1) ≤ P₁ * P₂ := by
      have h1 : ((min s₁ s₂ : ℕ) : ℝ) ≤ s₁ := by exact_mod_cast min_le_left _ _
      have h2 := rdn_chain_sum_le_prod L₁
      rw [← hs₁, ← hP₁] at h2
      nlinarith
    have hg0 := SCGreen.greenLe_nonneg (restr G T) d (s₁ + s₂) v x
    calc Y ≤ ∑ z, (Cs ^ L₁.length * P₁ * SCGreen.greenLe (restr G T) d s₁ v z) *
          (Cs ^ L₂.length * P₂ * SCGreen.greenLe (restr G T) d s₂ x z) :=
          sum_le_sum fun z _ => mul_le_mul (n₁ z) (n₂ z) (rdn_chain_NK_nonneg d L₂ x z)
            (mul_nonneg hB₁ (SCGreen.greenLe_nonneg _ d _ v z))
      _ = (Cs ^ L₁.length * P₁) * (Cs ^ L₂.length * P₂) *
          ∑ z, SCGreen.greenLe (restr G T) d s₁ v z * SCGreen.greenLe (restr G T) d s₂ z x := by
          rw [mul_sum]
          refine sum_congr rfl fun z _ => ?_
          rw [SCGreen.greenLe_symm (restr G T) d s₂ z x]
          ring
      _ ≤ (Cs ^ L₁.length * P₁) * (Cs ^ L₂.length * P₂) *
          (Cs * (((min s₁ s₂ : ℕ) : ℝ) + 1) * SCGreen.greenLe (restr G T) d (s₁ + s₂) v x) :=
          mul_le_mul_of_nonneg_left (hsplT s₁ s₂ v x) (mul_nonneg hB₁ hB₂)
      _ = Cs ^ (L₁.length + L₂.length + 1) * (P₁ * P₂) *
          ((((min s₁ s₂ : ℕ) : ℝ) + 1) * SCGreen.greenLe (restr G T) d (s₁ + s₂) v x) := by
          rw [pow_succ, pow_add]; ring
      _ ≤ Cs ^ (L₁.length + L₂.length + 1) * (P₁ * P₂) *
          ((P₁ * P₂) * SCGreen.greenLe (restr G T) d (s₁ + s₂) v x) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (pow_nonneg hCs0' _) (by nlinarith))
          exact mul_le_mul_of_nonneg_right hmin hg0
      _ = Cs ^ (L₁.length + L₂.length + 1) * (P₁ * P₂) ^ 2 *
          SCGreen.greenLe (restr G T) d (s₁ + s₂) v x := by ring
  -- raising to `q`
  have hpinvq : p⁻¹ * q ≤ 1 := by
    rw [hqdef, Real.conjExponent]
    rw [show p⁻¹ * (p / (p - 1)) = 1 / (p - 1) by field_simp]
    rw [div_le_one (by linarith)]; linarith
  have hpinvq0 : 0 ≤ p⁻¹ * q := by positivity
  have hq0 : 0 ≤ q := by linarith
  have hSq : S ^ q ≤ CA ^ (L₁.length + L₂.length) * Y := by
    have h1 : S ^ q ≤ (X ^ p⁻¹ * Y ^ q⁻¹) ^ q := Real.rpow_le_rpow hS0 hSXY hq0
    rw [Real.mul_rpow (Real.rpow_nonneg hX0 _) (Real.rpow_nonneg hY0 _),
      Real.rpow_inv_rpow hY0 (by linarith), ← Real.rpow_mul hX0] at h1
    have hCn : 1 ≤ CA ^ (L₁.length + L₂.length) := one_le_pow₀ hCA1
    have h2 : X ^ (p⁻¹ * q) ≤ CA ^ (L₁.length + L₂.length) :=
      calc X ^ (p⁻¹ * q) ≤ (CA ^ (L₁.length + L₂.length)) ^ (p⁻¹ * q) :=
            Real.rpow_le_rpow hX0 hX hpinvq0
        _ ≤ (CA ^ (L₁.length + L₂.length)) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hCn hpinvq
        _ = CA ^ (L₁.length + L₂.length) := Real.rpow_one _
    exact le_trans h1 (mul_le_mul_of_nonneg_right h2 hY0)
  -- assembling
  have hlen : (L₁ ++ L₂).length = L₁.length + L₂.length := List.length_append
  have hprod : ((L₁ ++ L₂).map (fun q' => ((q'.2 : ℝ) + 1) ^ 2)).prod = (P₁ * P₂) ^ 2 := by
    rw [rdn_chain_prod_sq, List.map_append, List.prod_append]
  have hsum : ((L₁ ++ L₂).map Prod.snd).sum = s₁ + s₂ := by
    rw [List.map_append, List.sum_append]
  rw [hlen, hprod, hsum]
  have hg0 := SCGreen.greenLe_nonneg (restr G T) d (s₁ + s₂) v x
  have hPP : 0 ≤ (P₁ * P₂) ^ 2 := sq_nonneg _
  calc S ^ q ≤ CA ^ (L₁.length + L₂.length) * Y := hSq
    _ ≤ CA ^ (L₁.length + L₂.length) * (Cs ^ (L₁.length + L₂.length + 1) * (P₁ * P₂) ^ 2 *
          SCGreen.greenLe (restr G T) d (s₁ + s₂) v x) :=
        mul_le_mul_of_nonneg_left hY (pow_nonneg (by linarith) _)
    _ ≤ CA ^ (L₁.length + L₂.length + 1) * (Cs ^ (L₁.length + L₂.length + 1) * (P₁ * P₂) ^ 2 *
          SCGreen.greenLe (restr G T) d (s₁ + s₂) v x) := by
        refine mul_le_mul_of_nonneg_right ?_
          (mul_nonneg (mul_nonneg (pow_nonneg hCs0' _) hPP) hg0)
        exact pow_le_pow_right₀ hCA1 (Nat.le_succ _)
    _ = (CA * Cs) ^ (L₁.length + L₂.length + 1) * (P₁ * P₂) ^ 2 *
          SCGreen.greenLe (restr G T) d (s₁ + s₂) v x := by rw [mul_pow]; ring

/-- The same theorem under the name requested by the prover task. -/
theorem rdn_chain_proof {d : ℕ} (hd : 2 ≤ d)
    (H_rdn_intwpow : RdIntWPowStmt d) : RdChainStmt d :=
  rdn_chain hd H_rdn_intwpow

end NP
end SCClkRows
end CritFPTAS
