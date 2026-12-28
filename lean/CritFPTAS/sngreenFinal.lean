/-
ASSEMBLY for obligation `sngreen` (round 1). Generated from the frozen template
`frozen-snapshots/sngreen/PlanCheck.lean` (sha256 b36690f9…) as described in
`reports/SCGREEN-design.md` §11.4: every frozen node and target statement of `SCGreenNodes.lean` and
`SCGreen.lean` (v2) is restated verbatim and proved from the node files `sngreenN_<node>.lean`.
* Leaf nodes: the node files declare `X_proof` (same type as the frozen `X`); the frozen `X` is
  proved here by `exact X_proof …`. `inter_desc_count` is declared under its frozen name by its
  node file and is only re-checked here.
* Nodes with assumptions: the node files declare `X_of` with the frozen PlanCheck signature; the
  frozen `X` is proved here, as in the template, by instantiating `X_of` with the assumed nodes
  (in topological order of the assumption DAG, report §11.3).
No `sorry` remains.
-/
import CritFPTAS.SCGreenSplice
import CritFPTAS.SCGreenInter
import CritFPTAS.SCGreenFore
import CritFPTAS.SCGreenRev
import CritFPTAS.sngreenN_splice_le
import CritFPTAS.sngreenN_ordered_prefix_le
import CritFPTAS.sngreenN_sublist_le_suffix_sum
import CritFPTAS.sngreenN_all_mem_le_sum_perm
import CritFPTAS.sngreenN_disp_prefixDom
import CritFPTAS.sngreenN_prefixDom_mono
import CritFPTAS.sngreenN_inter_desc_count
import CritFPTAS.sngreenN_ordered_visit_gen
import CritFPTAS.sngreenN_interGen_desc_le
import CritFPTAS.sngreenN_condE_wpre_mul
import CritFPTAS.sngreenN_sum_mass_wpre
import CritFPTAS.sngreenN_class_supermart
import CritFPTAS.sngreenN_residue_comp_ineq
import CritFPTAS.sngreenN_residue_class_ineq
import CritFPTAS.sngreenN_residue_class_lower
import CritFPTAS.sngreenN_barePath_wpre
import CritFPTAS.sngreenN_bare_path_mass
import CritFPTAS.sngreenN_rev_list_le
import CritFPTAS.sngreenN_bareDisp_prefixDom

/-!
# SC-GREEN (obligation `sngreen`): the open nodes and their assemblies (frozen v2)

Design report: `formalization/reports/SCGREEN-design.md` (§10: statement review and changes;
§11: the parallel proving plan). Node ids are in brackets.

This is the final assembly `sngreenFinal.lean` (report §11.4). It restates every theorem of the
frozen `SCGreenNodes.lean` (and `greenAux_bundle` of `SCGreen.lean`) verbatim and proves it from the
node files `sngreenN_<node>.lean`; a node with assumptions ("may assume" in the report) is proved
there as `X_of`, which takes the frozen statements of those nodes as explicit hypotheses and is
instantiated here. The modules `SCGreenDefs`, `SCGreenSplice`, `SCGreenInter`, `SCGreenFore`,
`SCGreenRev` and all node files are sorry-free, and so is this file.

## Nodes (each proved in `sngreenN_<node>.lean`)

GREEN-AUX: [GA-SPLICE] `splice_le`.
Intersections: [IM-ORD-PRE] `ordered_prefix_le`, [IM-SUFFIX] `sublist_le_suffix_sum`,
[IM-PERM] `all_mem_le_sum_perm`, [IM-DISP] `disp_prefixDom`, [IM-MONO] `prefixDom_mono`,
[IM-ORD-GEN] `ordered_visit_gen`, [IM-COUNT] `inter_desc_count`, [IM-REP-GEN] `interGen_desc_le`.
FORECAST: [FC-TOWER] `condE_wpre_mul`, [FC-MARG] `sum_mass_wpre`, [FC-CLASS] `class_supermart`,
[FC-COMP] `residue_comp_ineq`, [FC-RES] `residue_class_ineq`, [FC-RES-LOW] `residue_class_lower`.
REVERSAL: [REV-MASS] `bare_path_mass`, [REV-LIST] `rev_list_le`, [REV-PRE] `barePath_wpre`,
[IM-BARE] `bareDisp_prefixDom`.

## Assembled here (proved from the nodes)

`splice_green_le`, `splice_bound`; `all_visit_gen`, `inter_factorial_gen`, `ordered_visit_le`,
`all_visit_le`, `interE_desc_le`, `inter_factorial_le`, `inter_pow_le`, `inter_moment_bound`;
`rev_mass_le`; `inter_factorial_bare`.
-/

set_option linter.unusedSectionVars false

universe u

namespace CritFPTAS
namespace SCGreen

open Finset Walks SimpleGraph DeletionTree

/-! ## GREEN-AUX: the splice -/

section greenaux

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

/-- **[GA-SPLICE] Splice with length cutoffs.**
clocks.md line 14: "In a product of two simple path kernels splice at the first common vertex along
the first path. The discarded portions to the middle vertex cost at most the bubble in (C1), summed
over the middle vertex. Thus `GG_{≤h} ≤ C(h+1)G` entrywise, since the splice has at most `h+1`
possible positions from the end."
transport.md line 55: "The splice of `G_jG_l` keeps the initial part of the first path and final
part of the second after their first meeting along the first path. The discarded paths with their
common endpoints cost at most the absolute bubble `sup_x Σ_y G(x,y)²`, summed over all discarded
lengths. A retained path of length `k` has at most `j+1` choices of the splice along it."
The retained path has length `≤ w + h`, and the splice point lies among its first `w+1` and among
its last `h+1` vertices. (transport (Q4) `𝒮h = Σ_l (1+l)^{-4} G_l h` follows by grouping `l` in
dyadic blocks, one splice per block; report §10, change C-9.) -/
theorem splice_le {B : ℝ} (hB : ∀ x, ∑ y, greenFn G d x y ^ 2 ≤ B) (w h : ℕ) (x y : V) :
    ∑ v, greenLe G d w x v * greenLe G d h v y ≤
      (((min w h : ℕ) : ℝ) + 1) * B * greenLe G d (w + h) x y := by
  exact splice_le_proof hB w h x y

/-- `GG_{≤h} ≤ (h+1) B G` entrywise (clocks.md line 14), from [GA-SPLICE] with `w = |V|`. -/
theorem splice_green_le {B : ℝ} (hB : ∀ x, ∑ y, greenFn G d x y ^ 2 ≤ B) (h : ℕ) (x y : V) :
    ∑ v, greenFn G d x v * greenLe G d h v y ≤ ((h : ℝ) + 1) * B * greenFn G d x y := by
  have hB0 : 0 ≤ B := le_trans (Finset.sum_nonneg fun y _ => sq_nonneg _) (hB x)
  have hs := splice_le hB (Fintype.card V) h x y
  simp_rw [greenLe_of_card_le G d (le_refl (Fintype.card V))] at hs
  rw [greenLe_of_card_le G d (Nat.le_add_right _ _)] at hs
  refine le_trans hs (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hB0)
    (greenFn_nonneg G d x y))
  have : ((min (Fintype.card V) h : ℕ) : ℝ) ≤ h := by exact_mod_cast min_le_right _ _
  linarith

end greenaux

/-- **[T-SPLICE]** `∃ C_d`, for every graph of maximum degree `≤ d+1`:
`Σ_v G_{≤w}(x,v) G_{≤h}(v,y) ≤ C (min(w,h)+1) G_{≤w+h}(x,y)`. (v2: universe polymorphic.) -/
theorem splice_bound {d : ℕ} (hd : 2 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (w h : ℕ) (x y : V),
        ∑ v, greenLe G d w x v * greenLe G d h v y ≤
          C * (((min w h : ℕ) : ℝ) + 1) * greenLe G d (w + h) x y := by
  obtain ⟨B, hB⟩ := green_square_sum.{u} d hd
  refine ⟨max B 0, le_max_right _ _, fun V _ _ G _ hdeg w h x y => ?_⟩
  have hB' : ∀ x, ∑ y, greenFn G d x y ^ 2 ≤ max B 0 :=
    fun x => le_trans (hB V G hdeg x) (le_max_left _ _)
  have := splice_le hB' w h x y
  linarith

/-! ## Intersection moments for any start law with dominated prefix masses -/

section inter

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

open Classical in
/-- **[IM-ORD-PRE] Visit-order bound, prefix form** (v2). The live prefixes `τ` from `a` that end
at `y_k` and pass through `y_0, …, y_k` in this chronological order have total weight
`Σ d^{-(|τ|-1)} ≤ G(a, y₀) G(y₀, y₁) ⋯ G(y_{k-1}, y_k)` (clocks.md line 12: "For each of the two
visit orders, the path weight is bounded by a constant times a product of `k` successive Green
entries from the given starting point"; the constant is `1`). Cutting `τ` at the visits gives
simple paths `a → y₀ → ⋯ → y_k`. -/
theorem ordered_prefix_le (hd : 1 ≤ d) (a : V) {k : ℕ} (ys : Fin (k + 1) → V) :
    ∑ τ ∈ (liveSet G a).filter
        (fun τ => τ.head? = some (ys (Fin.last k)) ∧ (List.ofFn ys).Sublist τ.reverse),
      ((d : ℝ)⁻¹) ^ (τ.length - 1) ≤ chainW G d a (k + 1) ys := by
  exact ordered_prefix_le_proof hd a ys

open Classical in
/-- **[IM-SUFFIX] From displays to prefixes** (v2). A display `l` (live from `a`) that visits
`z_0, …, z_k` in this order has a unique suffix `τ <:+ l` with head `z_k`, and `τ` already visits
them in order; so the mass of such displays is at most the sum over those prefixes of the mass of
the displays extending them (the step "the path weight is bounded by … " of clocks.md line 12, for
an arbitrary display law). -/
theorem sublist_le_suffix_sum {a : V} {L : Finset (List V)} (hL : L ⊆ liveSet G a)
    (μ : List V → ℝ) (hμ : ∀ l ∈ L, 0 ≤ μ l) {k : ℕ} (zs : Fin (k + 1) → V) :
    ∑ l ∈ L, μ l * (if (List.ofFn zs).Sublist l.reverse then 1 else 0) ≤
      ∑ τ ∈ (liveSet G a).filter
          (fun τ => τ.head? = some (zs (Fin.last k)) ∧ (List.ofFn zs).Sublist τ.reverse),
        ∑ l ∈ L.filter (fun l => τ <:+ l), μ l := by
  exact sublist_le_suffix_sum_proof hL μ hμ zs

open Classical in
/-- **[IM-PERM]** A nodup display containing all of the distinct `ys i` visits them in exactly one
chronological order, so the indicator of `{all ys i ∈ l}` is at most the sum over orders
(clocks.md line 12: "sum over ordered `k`-tuples of distinct visited vertices. For each of the two
visit orders …"). -/
theorem all_mem_le_sum_perm {k : ℕ} (ys : Fin k → V) (hys : Function.Injective ys) (l : List V)
    (hl : l.Nodup) :
    (if ∀ i, ys i ∈ l then (1 : ℝ) else 0) ≤
      ∑ σ : Equiv.Perm (Fin k), (if (List.ofFn (ys ∘ σ)).Sublist l.reverse then 1 else 0) := by
  exact all_mem_le_sum_perm_proof ys hys l hl

/-- **[IM-DISP] Vertex starts are prefix dominated** (v2). The display law `disp` of the stopped
walk from a vertex start has prefix-extension masses `π(τ) ≤ d^{-(|τ|-1)}` (walks.md line 3: "a
uniform first slot among `d+1`"; `sum_disp_ext`), i.e. `PrefixDom` with `c = 1`. -/
theorem disp_prefixDom (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (a : V) :
    PrefixDom G d a (liveSet G a) (disp G d) 1 := by
  exact disp_prefixDom_proof hd hdeg a

/-- **[IM-MONO] Prefix domination passes to supergraphs** (v2; clocks.md §1 "splice in the
exterior": the walks of a subgraph are compared with the Green function of the whole graph). A
display that is live in `H ≤ G` has only `H`-live suffixes, so prefixes that are `G`-live but not
`H`-live carry no mass. -/
theorem prefixDom_mono {H : SimpleGraph V} [DecidableRel H.Adj] (hHG : H ≤ G) {a : V}
    {L : Finset (List V)} {μ : List V → ℝ} {c : ℝ} (h : PrefixDom H d a L μ c) :
    PrefixDom G d a L μ c := by
  exact prefixDom_mono_proof hHG h

open Classical in
/-- **[IM-ORD-GEN] Visit-order bound for a prefix-dominated display law** (v2; clocks.md line 12,
"For each of the two visit orders, the path weight is bounded by a constant times a product of `k`
successive Green entries from the given starting point"): with `PrefixDom … c`, the probability of
visiting `y_0, …, y_{k-1}` in this chronological order is at most `c·G(a,y₀)⋯G(y_{k-2},y_{k-1})`.
(For `k = 0` this is the total mass `≤ c`.) -/
theorem ordered_visit_gen (hd : 1 ≤ d) {a : V} {L : Finset (List V)} {μ : List V → ℝ} {c : ℝ}
    (hL : PrefixDom G d a L μ c) {k : ℕ} (ys : Fin k → V) :
    ∑ l ∈ L, μ l * (if (List.ofFn ys).Sublist l.reverse then 1 else 0) ≤
      c * chainW G d a k ys := by
  exact ordered_visit_gen_of (fun a _ ys => ordered_prefix_le hd a ys)
    (fun _ _ hL μ hμ _ zs => sublist_le_suffix_sum hL μ hμ zs) hd hL ys

open Classical in
/-- **[IM-ALL-GEN]** `Pr(all ys i are visited) ≤ c Σ_σ G(a, y_{σ0}) ∏ G(y_{σi}, y_{σ(i+1)})` for a
prefix-dominated display law (assembled from [IM-PERM] and [IM-ORD-GEN]). -/
theorem all_visit_gen (hd : 1 ≤ d) {a : V} {L : Finset (List V)} {μ : List V → ℝ} {c : ℝ}
    (hL : PrefixDom G d a L μ c) {k : ℕ} (ys : Fin k → V) (hys : Function.Injective ys) :
    ∑ l ∈ L, μ l * (if ∀ i, ys i ∈ l then (1 : ℝ) else 0) ≤
      c * ∑ σ : Equiv.Perm (Fin k), chainW G d a k (ys ∘ σ) := by
  calc ∑ l ∈ L, μ l * (if ∀ i, ys i ∈ l then (1 : ℝ) else 0)
      ≤ ∑ l ∈ L, μ l * ∑ σ : Equiv.Perm (Fin k),
          (if (List.ofFn (ys ∘ σ)).Sublist l.reverse then (1 : ℝ) else 0) := by
        refine Finset.sum_le_sum fun l hl => mul_le_mul_of_nonneg_left ?_ (hL.2.2.1 l hl)
        exact all_mem_le_sum_perm ys hys l ((mem_liveSet G).1 (hL.2.1 hl)).2.1
    _ = ∑ σ : Equiv.Perm (Fin k), ∑ l ∈ L, μ l *
          (if (List.ofFn (ys ∘ σ)).Sublist l.reverse then (1 : ℝ) else 0) := by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm
    _ ≤ ∑ σ : Equiv.Perm (Fin k), c * chainW G d a k (ys ∘ σ) :=
        Finset.sum_le_sum fun σ _ => ordered_visit_gen hd hL (ys ∘ σ)
    _ = c * ∑ σ : Equiv.Perm (Fin k), chainW G d a k (ys ∘ σ) := by rw [Finset.mul_sum]

-- [IM-COUNT] `inter_desc_count`: the frozen statement (PlanCheck.lean, stub block
-- `inter_desc_count`) is declared verbatim, under its frozen name, by the node file
-- `sngreenN_inter_desc_count.lean`, so it is not redeclared here (report §11.4 template). The
-- `example` below re-elaborates the frozen statement text and checks it against that theorem.
open Classical in
example (l₁ l₂ : List V) (k : ℕ) :
    ((interCard l₁ l₂).descFactorial k : ℝ) ≤
      ∑ ys : Fin k → V,
        (if Function.Injective ys ∧ ∀ i, ys i ∈ l₁ ∧ ys i ∈ l₂ then (1 : ℝ) else 0) :=
  inter_desc_count l₁ l₂ k

/-- **[IM-REP-GEN] Factorial moments over ordered tuples, with independence** (v2; clocks.md
line 12): for two independent prefix-dominated display laws,
`E (|I|)_k ≤ c₁ c₂ Σ_{ys} (Σ_σ G-chain from a)(Σ_τ G-chain from b)` ([IM-COUNT], Fubini, and
[IM-ALL-GEN] for each walk; injectivity is dropped at the end since all terms are `≥ 0`). -/
theorem interGen_desc_le (hd : 1 ≤ d) {a b : V} {L₁ L₂ : Finset (List V)} {μ₁ μ₂ : List V → ℝ}
    {c₁ c₂ : ℝ} (h₁ : PrefixDom G d a L₁ μ₁ c₁) (h₂ : PrefixDom G d b L₂ μ₂ c₂) (k : ℕ) :
    interGen L₁ L₂ μ₁ μ₂ (fun m => (m.descFactorial k : ℝ)) ≤
      c₁ * c₂ * ∑ ys : Fin k → V, (∑ σ : Equiv.Perm (Fin k), chainW G d a k (ys ∘ σ)) *
        (∑ τ : Equiv.Perm (Fin k), chainW G d b k (ys ∘ τ)) := by
  exact interGen_desc_le_of (fun _ _ _ _ hL _ ys hys => all_visit_gen hd hL ys hys)
    (fun l₁ l₂ k => inter_desc_count l₁ l₂ k) hd h₁ h₂ k

/-- **[T-IM-FACT-GEN] Factorial moments for any prefix-dominated start laws** (v2):
`E (|I|)_k ≤ c₁ c₂ (k!)² B^k` (clocks.md line 12, "so Cauchy–Schwarz and at most `(k!)²` order pairs
suffice"). Covers vertex starts (`interE`, `c = 1`) and bare starts (`inter_factorial_bare`). -/
theorem inter_factorial_gen (hd : 1 ≤ d) {B : ℝ} (hB : ∀ x, ∑ y, greenFn G d x y ^ 2 ≤ B)
    {a b : V} {L₁ L₂ : Finset (List V)} {μ₁ μ₂ : List V → ℝ} {c₁ c₂ : ℝ}
    (h₁ : PrefixDom G d a L₁ μ₁ c₁) (h₂ : PrefixDom G d b L₂ μ₂ c₂) (k : ℕ) :
    interGen L₁ L₂ μ₁ μ₂ (fun m => (m.descFactorial k : ℝ)) ≤
      c₁ * c₂ * (((k.factorial : ℝ)) ^ 2 * B ^ k) :=
  (interGen_desc_le hd h₁ h₂ k).trans
    (mul_le_mul_of_nonneg_left (cs_perm_le hB a b k) (mul_nonneg h₁.1 h₂.1))

/-! ### Vertex starts (the v1 statements, now assembled) -/

/-- **[IM-ORD] Visit-order bound, vertex starts.** The probability that the stopped walk from `a`
visits `ys 0, …, ys (k-1)` in this chronological order is at most
`G(a, y₀) G(y₀, y₁) ⋯ G(y_{k-2}, y_{k-1})` (clocks.md line 12). (v2: the unused injectivity
hypothesis of v1 is dropped.) -/
theorem ordered_visit_le (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (a : V) {k : ℕ}
    (ys : Fin k → V) :
    orderedVisit G d a ys ≤ chainW G d a k ys := by
  have h := ordered_visit_gen hd (disp_prefixDom hd hdeg a) ys
  rw [one_mul] at h
  exact h

open Classical in
/-- **[IM-ALL]** `Pr(all ys i are visited) ≤ Σ_σ G(a, y_{σ0}) ∏ G(y_{σi}, y_{σ(i+1)})`. -/
theorem all_visit_le (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (a : V) {k : ℕ}
    (ys : Fin k → V) (hys : Function.Injective ys) :
    ∑ l ∈ liveSet G a, disp G d l * (if ∀ i, ys i ∈ l then (1 : ℝ) else 0) ≤
      ∑ σ : Equiv.Perm (Fin k), chainW G d a k (ys ∘ σ) := by
  have h := all_visit_gen hd (disp_prefixDom hd hdeg a) ys hys
  rw [one_mul] at h
  exact h

/-- **[IM-REP] Factorial moments over ordered tuples, vertex starts.**
`E (|I|)_k ≤ Σ_{ys} (Σ_σ G-chain from a)(Σ_τ G-chain from b)` ("For the `k`-th factorial moment
sum over ordered `k`-tuples of distinct visited vertices"). -/
theorem interE_desc_le (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (a b : V) (k : ℕ) :
    interE G d a b (fun m => (m.descFactorial k : ℝ)) ≤
      ∑ ys : Fin k → V, (∑ σ : Equiv.Perm (Fin k), chainW G d a k (ys ∘ σ)) *
        (∑ τ : Equiv.Perm (Fin k), chainW G d b k (ys ∘ τ)) := by
  have h := interGen_desc_le hd (disp_prefixDom hd hdeg a) (disp_prefixDom hd hdeg b) k
  simp only [one_mul] at h
  exact h

/-- **[T-IM-FACT] Factorial moments** `E (|I|)_k ≤ (k!)² B^k` for two independent stopped walks
from any vertex starts (clocks.md line 12). -/
theorem inter_factorial_le (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {B : ℝ}
    (hB : ∀ x, ∑ y, greenFn G d x y ^ 2 ≤ B) (a b : V) (k : ℕ) :
    interE G d a b (fun m => (m.descFactorial k : ℝ)) ≤ ((k.factorial : ℝ)) ^ 2 * B ^ k :=
  (interE_desc_le hd hdeg a b k).trans (cs_perm_le hB a b k)

/-- **[T-IM-POW] Power moments** `E |I|^q ≤ 2^q (q!)² B^q + (2q)^q`. -/
theorem inter_pow_le (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {B : ℝ}
    (hB : ∀ x, ∑ y, greenFn G d x y ^ 2 ≤ B) (a b : V) (q : ℕ) :
    interE G d a b (fun m => (m : ℝ) ^ q) ≤
      2 ^ q * (((q.factorial : ℝ)) ^ 2 * B ^ q) + (2 * (q : ℝ)) ^ q := by
  have h1 := interE_mono hd hdeg a b (pow_le_descFactorial q)
  rw [interE_add_smul a b (2 ^ q) (fun m => (m.descFactorial q : ℝ)) (fun _ => (2 * (q : ℝ)) ^ q),
    interE_const] at h1
  have h2 := inter_factorial_le hd hdeg hB a b q
  have h3 : (0 : ℝ) ≤ 2 ^ q := by positivity
  nlinarith

end inter

/-- **[T-IM] All fixed moments of the intersection size are bounded** (clocks.md line 12): for
`d ≥ 2` and every `q` there is `C` (chosen before the graph) such that on every finite simple graph
of maximum degree `≤ d+1`, for two independent stopped walks from any vertex starts `a`, `b`,
`E |I|^q ≤ C`. (v2: universe polymorphic.) -/
theorem inter_moment_bound {d : ℕ} (hd : 2 ≤ d) (q : ℕ) : ∃ C : ℝ,
    ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ a b : V, interE G d a b (fun m => (m : ℝ) ^ q) ≤ C := by
  obtain ⟨B, hB⟩ := green_square_sum.{u} d hd
  exact ⟨2 ^ q * (((q.factorial : ℝ)) ^ 2 * B ^ q) + (2 * (q : ℝ)) ^ q,
    fun V _ _ G _ hdeg a b => inter_pow_le (by omega) hdeg (hB V G hdeg) a b q⟩

/-! ## FORECAST: the residue-class inequality -/

section forecast

variable {d : ℕ}

/-- **[FC-TOWER] Prefix-measurable factors leave the conditional expectation** (v2; the
"tower/prefix layer" of risk R-1). A factor read on the prefix of length `t` of the final word is
known at every time `t' ≥ t` (forest.md §1, "Forecasts on a prefix use the fresh continuation law
from its stated history"). -/
theorem condE_wpre_mul (k : ℕ) {t : ℕ} (f : Word d t → ℝ) (F : Fn d) :
    ∀ (t' : ℕ) (u : Word d t') (ht : t ≤ t'),
      condE (fun m w => (if h : t ≤ m then f (wpre w t h) else 0) * F m w) k t' u =
        f (wpre u t ht) * condE F k t' u := by
  exact condE_wpre_mul_proof k f F

/-- **[FC-MARG] Marginalization** (v2): the nominal law of the prefix of length `j` of a word of
length `N ≥ j` is the nominal law at length `j` (independent uniform letters). -/
theorem sum_mass_wpre (hd : 2 ≤ d) {N j : ℕ} (hj : j ≤ N) (f : Word d j → ℝ) :
    ∑ w : Word d N, mass d N * f (wpre w j hj) = ∑ u : Word d j, mass d j * f u := by
  exact sum_mass_wpre_of (fun k _ f F t' u ht => condE_wpre_mul k f F t' u ht) hd hj f

/-- **[FC-CLASS] One residue class** (v2; forest.md line 82: "Split starting times into `ℓ+1`
residue classes, … iterate along each class"; levels.md line 22: "On each residue class modulo `s`
the next such start reveals the current variable. Exponentiating … and subtracting … at each start
gives a supermartingale"). If `E[e^{X_{s+ℓ}} | 𝓕_s] ≤ e^{A_s}` at every start, then the product
along one class of starts has nominal expectation `≤ 1` at every terminal horizon. -/
theorem class_supermart (hd : 2 ≤ d) (ℓ c : ℕ) (X A : Fn d)
    (hXA : ∀ s (w : Word d s), condE (fun m w' => Real.exp (X m w')) ℓ s w ≤ Real.exp (A s w))
    (N : ℕ) :
    nomE (fun t w => Real.exp (classSum ℓ c X A t w)) N ≤ 1 := by
  exact class_supermart_of (fun k _ f F t' u ht => condE_wpre_mul k f F t' u ht)
    (fun _ _ hj f => sum_mass_wpre hd hj f) hd ℓ c X A hXA N

/-- **[FC-COMP] The residue-class inequality, compensator form** (v2; forest.md lines 76–82:
"Split starting times into `ℓ+1` residue classes, … iterate along each class and apply Hölder across
classes. A fixed terminal horizon may be imposed, with rewards cut to zero when they extend past
it"). If the reward started at `s` is `X_{s+ℓ}` (read on the prefix of length `s+ℓ`) and
`E[e^{X_{s+ℓ}} | 𝓕_s] ≤ e^{A_s}`, then `E exp(Σ_{s+ℓ ≤ N}(X_{s+ℓ} - A_s)/(ℓ+1)) ≤ 1`. The (F5)
form [FC-RES] uses `e^x ≤ 1+(e-1)x`, the (Y1) form [FC-RES-LOW] uses `e^{-x} ≤ 1-(1-e^{-1})x`, and
levels (N1) is the case `A = C ε D`. -/
theorem residue_comp_ineq (hd : 2 ≤ d) (ℓ : ℕ) (X A : Fn d)
    (hXA : ∀ s (w : Word d s), condE (fun m w' => Real.exp (X m w')) ℓ s w ≤ Real.exp (A s w))
    (N : ℕ) :
    nomE (fun t w => Real.exp (compSum ℓ X A t w / ((ℓ : ℝ) + 1))) N ≤ 1 := by
  exact residue_comp_ineq_of (fun ℓ c X A h N => class_supermart hd ℓ c X A h N) hd ℓ X A hXA N

/-- **[FC-RES] The residue-class inequality** (forest.md lines 76–82): "if such rewards `Y_t` of
range `≤ ℓ` are bounded by `M` with conditional means at most `p_t` at their starts, then
`E exp(Σ_{t<n}(Y_t-(e-1)p_t)/((ℓ+1)M)) ≤ 1`. Split starting times into `ℓ+1` residue classes, use
`e^x ≤ 1+(e-1)x` on `[0,1]`, iterate along each class and apply Hölder across classes. A fixed
terminal horizon may be imposed, with rewards cut to zero when they extend past it."
Here the reward started at `s` is `R_{s+ℓ}`, read on the history of length `s + ℓ` (range `ℓ`),
`0 ≤ R ≤ M`, and `E[R_{s+ℓ} | 𝓕_s] = condE R ℓ s ≤ q_s`; the expectation is under the nominal law
at the terminal horizon `N`. (Statement unchanged since v1.) -/
theorem residue_class_ineq (hd : 2 ≤ d) (ℓ : ℕ) {M : ℝ} (hM : 0 < M) (R q : Fn d)
    (hR0 : ∀ m (w : Word d m), 0 ≤ R m w) (hRM : ∀ m (w : Word d m), R m w ≤ M)
    (hq : ∀ s (w : Word d s), condE R ℓ s w ≤ q s w) (N : ℕ) :
    nomE (fun t w => Real.exp (residueSum ℓ R q t w / (((ℓ : ℝ) + 1) * M))) N ≤ 1 := by
  exact residue_class_ineq_of (fun ℓ X A h N => residue_comp_ineq hd ℓ X A h N) hd ℓ hM R q
    hR0 hRM hq N

/-- **[FC-RES-LOW] The residue-class inequality, opposite direction** (v2; static.md (Y1): "For
each fixed `j>0` sum by residue classes modulo `j`, using `E[exp(cE[X|𝓕]-X)|𝓕] ≤ 1` for `0≤X≤1`,
`c≤1-e^{-1}`, with the last `j` departures paid separately"). Rewards `0 ≤ R ≤ M` of range `ℓ`
with conditional means at least `q_s ≥ 0` at their starts satisfy
`E exp(Σ_{s+ℓ ≤ N}(c q_s - R_{s+ℓ})/((ℓ+1)M)) ≤ 1` for `c ≤ 1 - e^{-1}`. -/
theorem residue_class_lower (hd : 2 ≤ d) (ℓ : ℕ) {M : ℝ} (hM : 0 < M) (R q : Fn d)
    (hR0 : ∀ m (w : Word d m), 0 ≤ R m w) (hRM : ∀ m (w : Word d m), R m w ≤ M)
    (hq0 : ∀ s (w : Word d s), 0 ≤ q s w) (hq : ∀ s (w : Word d s), q s w ≤ condE R ℓ s w)
    {c : ℝ} (hc : c ≤ 1 - Real.exp (-1)) (N : ℕ) :
    nomE (fun t w => Real.exp (compSum ℓ (fun m w' => -R m w') (fun s w' => -(c * q s w')) t w /
      (((ℓ : ℝ) + 1) * M))) N ≤ 1 := by
  exact residue_class_lower_of (fun ℓ X A h N => residue_comp_ineq hd ℓ X A h N) hd ℓ hM R q
    hR0 hRM hq0 hq hc N

end forecast

/-! ## REVERSAL: bare prefixes as vertex lists, and reversed prefixes -/

section revpre

variable {V : Type*} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-- **[REV-PRE] Bare paths of prefixes** (v2; forest.md §1: "Forecasts on a prefix use the fresh
continuation law from its stated history"): on a bare-live word, the bare path of its prefix of
length `m` is the bare path with the `t - m` newest vertices dropped. Every consumer that writes a
functional of the reversed walk's prefix through `barePath` needs it. -/
theorem barePath_wpre {t : ℕ} (w : Word d t) (hw : (P.bareRun w).isSome = true) (m : ℕ)
    (hm : m ≤ t) :
    barePath P (wpre w m hm) = (barePath P w).drop (t - m) := by
  exact barePath_wpre_proof P w hw m hm

end revpre

section rev

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-- **[REV-MASS] Path-mass identity.** The nominal mass of the bare-live words of length `t`,
weighted by a functional of their bare prefix, is the sum over live vertex lists of length `t+1`
from the root of `G[S]` of `d^{-t}` times the functional (forest.md §1: "The probability mass of a
prescribed live prefix of length `t` is at most `C d^{-t}`"; here it is exactly `d^{-t}`).
(Statement unchanged since v1.) -/
theorem bare_path_mass (hd : 2 ≤ d) (Φ : List V → ℝ) (t : ℕ) :
    ∑ w : Word d t, (if (P.bareRun w).isSome then mass d t * Φ (barePath P w) else 0) =
      ∑ l ∈ (liveSet P.GS P.root).filter (fun l => l.length = t + 1),
        ((d : ℝ)⁻¹) ^ t * Φ l := by
  exact bare_path_mass_proof P hd Φ t

/-- **[REV-LIST] List-level reversal.** A live list `l = [v, u, …, root]` of length `t+2` reversed
is `σ ++ [v]` with `σ = [root, …, u]` a live list of length `t+1` of `revProblem P h` from `u`;
the map is injective, so the reversed sum is at most `1/d` times the sum over the first reversed
step `v → u` (forest.md §1: "Sum the exponential estimates over lengths `t ≤ n` and the `O_d(n)`
reversed starts") and `σ`. (v2: the reversed starts are the `G[S]`-edges `h : P.GS.Adj v u`, at most
`(d+1)|S|` by `GS_degree_le`.) -/
theorem rev_list_le (Φ : List V → ℝ) (hΦ : ∀ l, 0 ≤ Φ l) (t : ℕ) :
    ∑ l ∈ (liveSet P.GS P.root).filter (fun l => l.length = t + 2),
        ((d : ℝ)⁻¹) ^ (t + 1) * Φ l.reverse ≤
      (d : ℝ)⁻¹ * ∑ v, ∑ u, (if h : P.GS.Adj v u then
        ∑ σ ∈ (liveSet (revProblem P ⟨h.1, h.2.2⟩).GS u).filter (fun σ => σ.length = t + 1),
          ((d : ℝ)⁻¹) ^ t * Φ (σ ++ [v]) else 0) := by
  exact rev_list_le_proof P Φ hΦ t

/-- **[T-REV] Reversal of bare prefixes** (forest.md §1: "All estimates can be applied in reverse to
every simple prefix. … In reverse it has this mass up to a constant using an initial forbidden slot
chosen among boundedly many possibilities. … The distribution of the subsequent walk after this
prefix does not enter the change of direction."). For every nonnegative functional `Φ` of vertex
lists, the mass of `Φ` on the reversed bare prefix at time `t+1` is at most `1/d` times the sum over
the first reversed step `v → u` (a `G[S]` edge) of the mass of `Φ(prefix ++ [v])` on the bare walk
of `revProblem P ⟨h.1, h.2.2⟩` at time `t`. -/
theorem rev_mass_le (hd : 2 ≤ d) (Φ : List V → ℝ) (hΦ : ∀ l, 0 ≤ Φ l) (t : ℕ) :
    ∑ w : Word d (t + 1),
        (if (P.bareRun w).isSome then mass d (t + 1) * Φ (barePath P w).reverse else 0) ≤
      (d : ℝ)⁻¹ * ∑ v, ∑ u, (if h : P.GS.Adj v u then
        ∑ w : Word d t, (if ((revProblem P ⟨h.1, h.2.2⟩).bareRun w).isSome then
          mass d t * Φ (barePath (revProblem P ⟨h.1, h.2.2⟩) w ++ [v]) else 0) else 0) := by
  rw [bare_path_mass P hd (fun l => Φ l.reverse) (t + 1)]
  refine le_trans (rev_list_le P Φ hΦ t) (le_of_eq ?_)
  congr 1
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
  by_cases h : P.GS.Adj v u
  · rw [dif_pos h, dif_pos h,
      bare_path_mass (revProblem P ⟨h.1, h.2.2⟩) hd (fun σ => Φ (σ ++ [v])) t]
    rfl
  · rw [dif_neg h, dif_neg h]

/-- **[IM-BARE] The stopped bare walk is prefix dominated** (v2; G1-clocks.md §10 item 1, "two
independent stopped bare walks"; forest.md §1, "The probability mass of a prescribed live prefix of
length `t` is at most `C d^{-t}`"): its display law at any horizon has prefix-extension masses at
most `d^{-(|τ|-1)}` (exactly that for `|τ| - 1 ≤ n`, by [REV-MASS]). -/
theorem bareDisp_prefixDom (hd : 2 ≤ d) (n : ℕ) :
    PrefixDom P.GS d P.root (liveSet P.GS P.root) (bareDisp P n) 1 := by
  exact bareDisp_prefixDom_of P (fun Φ t => bare_path_mass P hd Φ t)
    (fun _ w hw m hm => barePath_wpre P w hw m hm) (fun _ _ hj f => sum_mass_wpre hd hj f) hd n

end rev

section bareinter

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

/-- **[T-IM-BARE] Factorial moments for two independent stopped bare walks** (v2; G1-clocks.md §10
item 1: "`E(|I|)_k ≤ (k!)² C^k` for two independent stopped bare walks"; clocks.md line 12). The two
walks run in directed problems `P₁`, `P₂` whose graphs `G[S]` lie in `G`, up to any horizons. -/
theorem inter_factorial_bare (hd : 2 ≤ d) (P₁ P₂ : DirectedProblem V d) (h₁ : P₁.GS ≤ G)
    (h₂ : P₂.GS ≤ G) {B : ℝ} (hB : ∀ x, ∑ y, greenFn G d x y ^ 2 ≤ B) (n₁ n₂ k : ℕ) :
    interGen (liveSet P₁.GS P₁.root) (liveSet P₂.GS P₂.root) (bareDisp P₁ n₁) (bareDisp P₂ n₂)
        (fun m => (m.descFactorial k : ℝ)) ≤ ((k.factorial : ℝ)) ^ 2 * B ^ k := by
  have h := inter_factorial_gen (by omega) hB (prefixDom_mono h₁ (bareDisp_prefixDom P₁ hd n₁))
    (prefixDom_mono h₂ (bareDisp_prefixDom P₂ hd n₂)) k
  simpa only [one_mul] using h

end bareinter

/-- **[T-GA] GREEN-AUX with one constant** (SPINCORE-SIMPLIFIED §3.3, row GREEN-AUX: "Bubble, splice
`GG_{≤h} ≤ C(h+1)G`, neighbour comparison, …, `Gm ≤ C`"; clocks.md lines 7–14 and 49). For `d ≥ 2`
there is `C` (chosen before the graph) such that on every finite simple graph of maximum degree
`≤ d+1`: (1) `Σ_y G(x,y)² ≤ C`; (2) `Σ_v G(x,v) D(v) ≤ C`; (3) `l·G_{≥l}(x,y) ≤ C`;
(4) `Σ_v G_{≤w}(x,v) G_{≤h}(v,y) ≤ C (min(w,h)+1) G_{≤w+h}(x,y)`; (5) `G_{≤h}(x,y) ≤ C G_{≤h+1}(x',y)`
for adjacent `x, x'`; (6) `Σ_y G(x,y) m(y) ≤ C`; (7) `h_x(v) = d/(d+1)·G(x,v)` for `v ≠ x`. -/
theorem greenAux_bundle {d : ℕ} (hd : 2 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) →
        (∀ x, ∑ y, greenFn G d x y ^ 2 ≤ C) ∧
        (∀ x, ∑ v, greenFn G d x v * cycleSum G d v ≤ C) ∧
        (∀ (l : ℕ) (x y : V), (l : ℝ) * greenTail G d l x y ≤ C) ∧
        (∀ (w h : ℕ) (x y : V), ∑ v, greenLe G d w x v * greenLe G d h v y ≤
          C * (((min w h : ℕ) : ℝ) + 1) * greenLe G d (w + h) x y) ∧
        (∀ x x' : V, G.Adj x x' → ∀ (h : ℕ) (y : V),
          greenLe G d h x y ≤ C * greenLe G d (h + 1) x' y) ∧
        (∀ x, ∑ y, greenFn G d x y * missFrac G d y ≤ C) ∧
        (∀ x v : V, v ≠ x → visit G d x v = (d : ℝ) / (d + 1) * greenFn G d x v) := by
  obtain ⟨C1, hC1⟩ := green_square_sum.{0} d hd
  obtain ⟨C2, hC2⟩ := green_cycle_bound hd
  obtain ⟨C3, hC3⟩ := green_tail_bound.{0} d hd
  obtain ⟨C4, hC4, hS⟩ := splice_bound.{0} hd
  obtain ⟨C5, hC5, hN⟩ := nbr_bound.{0} hd
  refine ⟨max (max (max C1 C2) (max C3 C4)) (max C5 2), by positivity, ?_⟩
  intro V _ _ G _ hdeg
  set C := max (max (max C1 C2) (max C3 C4)) (max C5 2)
  have h1 : C1 ≤ C := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
  have h2 : C2 ≤ C := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
  have h3 : C3 ≤ C := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
  have h4 : C4 ≤ C := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)
  have h5 : C5 ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have h6 : (2 : ℝ) ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨fun x => (hC1 V G hdeg x).trans h1, fun x => (hC2 V G hdeg x).trans h2,
    fun l x y => (hC3 V G hdeg l x y).trans h3, fun w h x y => ?_, fun x x' hxx' h y => ?_,
    fun x => (green_miss_le (by omega) hdeg x).trans h6,
    fun x v hvx => visit_eq_green G d (by omega) hvx⟩
  · refine (hS V G hdeg w h x y).trans (mul_le_mul_of_nonneg_right ?_ (greenLe_nonneg G d _ x y))
    exact mul_le_mul_of_nonneg_right h4 (by positivity)
  · exact (hN V G hdeg x x' hxx' h y).trans
      (mul_le_mul_of_nonneg_right h5 (greenLe_nonneg G d _ x' y))

end SCGreen
end CritFPTAS

#print axioms CritFPTAS.SCGreen.greenAux_bundle
#print axioms CritFPTAS.SCGreen.inter_moment_bound
#print axioms CritFPTAS.SCGreen.inter_factorial_bare
#print axioms CritFPTAS.SCGreen.residue_class_ineq
#print axioms CritFPTAS.SCGreen.residue_class_lower
#print axioms CritFPTAS.SCGreen.rev_mass_le
