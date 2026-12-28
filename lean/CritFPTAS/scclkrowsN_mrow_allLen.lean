import CritFPTAS.SCClkRowsDefsStmt
import CritFPTAS.sngreenFinal
import CritFPTAS.Walks

/-!
# scclkrows node `mrow_allLen` ([ALL-LENGTH ROW])

Frozen statement: `SCClkRowsNodes.lean:275` (`CritFPTAS.SCClkRows.N.mrow_allLen`); signature
copied from `frozen/scclkrows/plan/PlanSigs.lean`; design report
`formalization/reports/SCCLKROWS-design.md` §11.3. `may_assume`: none. Node-file convention
(report §11.2): namespace `CritFPTAS.SCClkRows.NP`, main theorem `NP.mrow_allLen`;
`NP.mrow_allLen_proof` is the same theorem under the name requested by the prover task; all
helpers are `private`.

Source (clocks.md §2): "Over all lengths together the uninflated row has bounded Euclidean norm.
Indeed its squared norm is at most a constant times the expectation on two independent stopped
walks of the product of their maximal weights times the number of common vertices. Use Hölder
with the intersection moments and an exponent strictly above two for the maximal weights";
exterior.tex Lemma `descend`.

## Proof (all helpers `private`, prefix `mal_`)

1. **Root step.** `Σ_{l<|V|} M_l(x,z) ≤ Row_x(z)`, the row of all descent paths (`mal_Mrow_eq`,
   `mal_sum_len_le`); `Row_x(z) ≤ 1{z=x} + e^{h min(τ,1)} Σ_c Row_c(z)` over the `≤ d+1` children
   `c` of the root (`mal_row_succ`, `mal_root`: `√(p p') ≤ 1`), and
   `(a + E Σ_c a_c)² ≤ 2a² + 2E²(d+1) Σ_c a_c²` (`sq_sum_le_card_mul_sum_sq`). Below the root every
   node has at most `d` slots (`mal_kid_len`).
2. **Slot words (d-ary subtrees).** For a live node `p` with `≤ d` slots the descent tree is
   addressed by slot words `γ : List (Fin d)` (`SCGen.opState`); `Row_p(z) = Σ_k Σ_{|γ|=k} d^{-k}
   Ŵ(γ) 1{end γ = z}` (`mal_row_eq`, induction on the fuel of `SCGen.opathsN`), with
   `Ŵ = SCAng.pathW (SCAng.hcW d (fun _ => θ) occA)`, `θ = min(τ,1)`, the inflated angular product
   of a hard-core descent frame (`mal_isHCDescent`: `occA` = occupancies of the ordered-deletion
   tree at the discounted activities `b' = b e^{-τ}`, frame activity `b' e^θ ≤ λ_c` so that the
   discounted parent activity is `b'`; the recursion is `SCGen.opZ_recur`; `p̄ = λ_c/(1+λ_c)`).
3. **Two independent walks.** On uniform words `f : Fin n → Fin d` (prefixes by `List.take`,
   `mal_sum_take_w`), `Σ_k Ŵ(f|k) 1{end(f|k) = z} ≤ maxW(f) 1{z ∈ disp f}` (`mal_S_le`: the
   vertices along a descent are distinct), so `Σ_z Row_p(z)² ≤ E_{f,g}[maxW(f) maxW(g) |disp f ∩
   disp g|]` (`mal_sum_lind`).
4. **Young/Hölder.** `ABI ≤ A^q/q + B^q/q + I^r/r`, `2/q + 1/r = 1`, `r = ⌈1/s⌉₊ + 2 ∈ ℕ`,
   `q = 2r/(r-1) ∈ (0, 2+2s)` (`mal_young` from `Real.geom_mean_le_arith_mean3_weighted`);
   `E maxW^q ≤ maxMomentC 1 (2+2s) q` (`SCAng.angPower_hc_max_desc`); `E I^r ≤ 2^r (r!)² B^r +
   (2r)^r` (`SCGreen.pow_le_descFactorial`, and `SCGreen.inter_factorial_gen` for the display law
   `law`/`lawμ` of the descent walk, which is `SCGreen.PrefixDom` with `c = 1`, `mal_prefixDom`:
   the vertices of a prefix determine its slots, `mal_prefix_mass`; `B = max(B₀, 0)` with `B₀`
   from `Walks.green_square_sum`). `mal_dary` assembles 2–4.

Constant: `C = 2 + 2 e^{2h} (d+1)² C₁`, `h = SCAng.scH d`,
`C₁ = (2/q) maxMomentC 1 (2+2s) q + (1/r)(2^r (r!)² B^r + (2r)^r)`, chosen before the graph.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCClkRows

open Finset SimpleGraph

namespace NP

/-! ### Generic sums -/

/-- Padding a short list by zeros (additive form of `SCGen.prod_fin_pad`). -/
private theorem mal_sum_fin_pad {α : Type*} (g : α → ℝ) (L : List α) {k : ℕ}
    (hk : L.length ≤ k) : ∑ i : Fin k, ((L[(i : ℕ)]?).map g).getD 0 = (L.map g).sum := by
  induction L generalizing k with
  | nil => simp
  | cons a L ih =>
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getElem?_cons_zero, Fin.val_succ, List.getElem?_cons_succ,
      List.map_cons, List.sum_cons]
    rw [ih (by simp at hk; omega)]
    rfl

/-- Sums over words of length `N` of a function of the prefix of length `k ≤ N`. -/
private theorem mal_sum_take {α : Type*} [Fintype α] :
    ∀ (k N : ℕ) (F : List α → ℝ), k ≤ N → ∑ f : Fin N → α, F ((List.ofFn f).take k) =
      (Fintype.card α : ℝ) ^ (N - k) * ∑ g : Fin k → α, F (List.ofFn g) := by
  intro k
  induction k with
  | zero =>
    intro N F _
    simp [Finset.sum_const, Finset.card_univ]
  | succ k ih =>
    intro N F hk
    obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    rw [SCAng.sum_ofFn_succ N (fun l => F (l.take (k + 1))), SCAng.sum_ofFn_succ k F]
    simp only [List.take_succ_cons]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ih N (fun l => F (i :: l)) (by omega)]
    congr 2
    omega

/-- The weighted form: `d^{-k} Σ_{|g| = k} Φ(g) = d^{-n} Σ_{|f| = n} Φ(f|k)`. -/
private theorem mal_sum_take_w {d : ℕ} (hd : 1 ≤ d) {k n : ℕ} (hk : k ≤ n)
    (Φ : List (Fin d) → ℝ) :
    ((d : ℝ)⁻¹) ^ k * ∑ g : Fin k → Fin d, Φ (List.ofFn g) =
      ((d : ℝ)⁻¹) ^ n * ∑ f : Fin n → Fin d, Φ ((List.ofFn f).take k) := by
  rw [mal_sum_take k n Φ hk, Fintype.card_fin]
  have hd0 : (d : ℝ) ≠ 0 := by have : (1 : ℝ) ≤ d := by exact_mod_cast hd
                               linarith
  have e : ((d : ℝ)⁻¹) ^ n = ((d : ℝ)⁻¹) ^ k * ((d : ℝ)⁻¹) ^ (n - k) := by
    rw [← pow_add]; congr 1; omega
  rw [e, mul_assoc, ← mul_assoc (((d : ℝ)⁻¹) ^ (n - k)), ← mul_pow, inv_mul_cancel₀ hd0, one_pow,
    one_mul]

/-- Total mass of the uniform words. -/
private theorem mal_mass_one {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    ∑ _f : Fin n → Fin d, ((d : ℝ)⁻¹) ^ n = 1 := by
  have hd0 : (d : ℝ) ≠ 0 := by have : (1 : ℝ) ≤ d := by exact_mod_cast hd
                               linarith
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hd0)]

/-! ### The ordered-deletion tree -/

section desc

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ord : Finset V → V → List V}

/-- The children of a node. -/
private abbrev kidsOf (ord : Finset V → V → List V) (p : Finset V × V) : List (Finset V × V) :=
  SCGen.kids (p.1.erase p.2) (ord p.1 p.2)

private theorem mal_kids_snd (R : Finset V) (l : List V) :
    (SCGen.kids R l).map Prod.snd = l := by
  induction l generalizing R with
  | nil => rfl
  | cons u l ih => simp [SCGen.kids, ih]

private theorem mal_opState_some {d : ℕ} {p c : Finset V × V} {i : Fin d}
    (h : (kidsOf ord p)[(i : ℕ)]? = some c) (γ : List (Fin d)) :
    SCGen.opState ord p (i :: γ) = SCGen.opState ord c γ := by
  simp only [SCGen.opState, kidsOf] at h ⊢
  rw [h]

private theorem mal_opState_none {d : ℕ} {p : Finset V × V} {i : Fin d}
    (h : (kidsOf ord p)[(i : ℕ)]? = none) (γ : List (Fin d)) :
    SCGen.opState ord p (i :: γ) = none := by
  simp only [SCGen.opState, kidsOf] at h ⊢
  rw [h]

/-- A child: alive, inside the parent set minus the parent, adjacent to the parent. -/
private theorem mal_kid_mem (hord : SCGen.IsSlotOrder G ord) {p c : Finset V × V}
    (hc : c ∈ kidsOf ord p) : c.2 ∈ c.1 ∧ c.1 ⊆ p.1.erase p.2 ∧ G.Adj p.2 c.2 := by
  obtain ⟨hsub, hmem⟩ := SCGen.mem_kids hc
  have h3 := ((hord p.1 p.2).2 c.2).1 hmem
  refine ⟨SCGen.kids_root_mem (fun x hx => ?_) (hord p.1 p.2).1 hc, hsub, h3.2.2⟩
  have := ((hord p.1 p.2).2 x).1 hx
  exact mem_erase.2 ⟨this.2.1, this.1⟩

/-- Below the root every node has at most `d` slots (the parent is deleted). -/
private theorem mal_kid_len [Fintype V] (hord : SCGen.IsSlotOrder G ord) {d : ℕ}
    (hdeg : ∀ v, G.degree v ≤ d + 1) {p c : Finset V × V} (hc : c ∈ kidsOf ord p) :
    (ord c.1 c.2).length ≤ d := by
  obtain ⟨-, hsub, hadj⟩ := mal_kid_mem hord hc
  have hrp : p.2 ∉ c.1 := fun h => (mem_erase.1 (hsub h)).1 rfl
  rw [← List.toFinset_card_of_nodup (hord c.1 c.2).1]
  have hs : (ord c.1 c.2).toFinset ⊆ (G.neighborFinset c.2).erase p.2 := by
    intro x hx
    rw [List.mem_toFinset, (hord c.1 c.2).2 x] at hx
    refine mem_erase.2 ⟨fun h => hrp (h ▸ hx.1), (G.mem_neighborFinset _ _).2 hx.2.2⟩
  have hcard := card_le_card hs
  rw [card_erase_of_mem ((G.mem_neighborFinset _ _).2 hadj.symm),
    G.card_neighborFinset_eq_degree] at hcard
  have := hdeg c.2
  omega

/-- Strict descendants lie in the parent set minus the parent. -/
private theorem mal_desc (hord : SCGen.IsSlotOrder G ord) {d : ℕ} {p q : Finset V × V}
    {i : Fin d} {γ : List (Fin d)} (h : SCGen.opState ord p (i :: γ) = some q) :
    q.2 ∈ q.1 ∧ q.1 ⊆ p.1.erase p.2 := by
  cases hk : (kidsOf ord p)[(i : ℕ)]? with
  | none => rw [mal_opState_none hk] at h; simp at h
  | some c =>
    rw [mal_opState_some hk] at h
    have hc : c ∈ kidsOf ord p := List.mem_of_getElem? hk
    obtain ⟨hc1, hc2, -⟩ := mal_kid_mem hord hc
    obtain ⟨h1, h2⟩ := SCGen.opState_inv hord γ c q hc1 h
    exact ⟨h1, h2.trans hc2⟩

/-- At most one slot holds a given vertex. -/
private theorem mal_slot_unique (hord : SCGen.IsSlotOrder G ord) {d : ℕ} (p : Finset V × V)
    (u : V) :
    ∑ i : Fin d, (if ((kidsOf ord p)[(i : ℕ)]?).map Prod.snd = some u then (1 : ℝ) else 0) ≤ 1 := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hnd : ((kidsOf ord p).map Prod.snd).Nodup := by
    rw [mal_kids_snd]; exact (hord p.1 p.2).1
  have : (Finset.univ.filter (fun i : Fin d =>
      ((kidsOf ord p)[(i : ℕ)]?).map Prod.snd = some u)).card ≤ 1 := by
    refine Finset.card_le_one.2 fun i hi j hj => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    rw [← List.getElem?_map] at hi hj
    have hlt : (i : ℕ) < ((kidsOf ord p).map Prod.snd).length := by
      by_contra hc
      rw [List.getElem?_eq_none (by omega)] at hi
      simp at hi
    exact Fin.ext ((List.getElem?_inj hlt hnd).1 (hi.trans hj.symm))
  exact_mod_cast this

end desc

/-! ### Occupancies -/

section occ

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem mal_occ_eq {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (R : Finset V) (v : V) :
    SCGen.occf G b R v = 1 - SCGen.vacf G b R v := by
  have hpos : ∀ S, 0 < SCGen.Zf G b S := fun S => lt_of_lt_of_le one_pos (SCGen.one_le_Zf hb S)
  by_cases hv : v ∈ R
  · rw [SCGen.occf_self b hv]
    unfold SCGen.vacf
    have hdel := SCGen.Zf_delete (G := G) b hv
    have hR := (hpos R).ne'
    rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hR]
    linarith
  · rw [SCGen.occf_of_notMem b hv]
    unfold SCGen.vacf
    rw [erase_eq_of_notMem hv, div_self (hpos R).ne']
    ring

private theorem mal_occ_bounds {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) {lam : ℝ} (hbl : ∀ v, b v ≤ lam)
    (R : Finset V) (v : V) :
    0 ≤ SCGen.occf G b R v ∧ SCGen.occf G b R v ≤ 1 - 1 / (1 + lam) := by
  rw [mal_occ_eq hb]
  have := SCGen.vacf_bounds (G := G) hb hbl R v
  constructor <;> linarith [this.1, this.2]

end occ

/-! ### Indicators -/

/-- `1{o = some z}`. -/
private def oind {V : Type*} [DecidableEq V] (o : Option V) (z : V) : ℝ :=
  if o = some z then 1 else 0

/-- `1{z ∈ l}`. -/
private def lind {V : Type*} [DecidableEq V] (z : V) (l : List V) : ℝ :=
  if z ∈ l then 1 else 0

private theorem oind_none {V : Type*} [DecidableEq V] (z : V) : oind (none : Option V) z = 0 := by
  simp [oind]

private theorem oind_nonneg {V : Type*} [DecidableEq V] (o : Option V) (z : V) : 0 ≤ oind o z := by
  unfold oind; split_ifs <;> norm_num

private theorem lind_nonneg {V : Type*} [DecidableEq V] (z : V) (l : List V) : 0 ≤ lind z l := by
  unfold lind; split_ifs <;> norm_num

/-! ### The hard-core descent frame on slot words -/

section frame

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (ord : Finset V → V → List V) (d : ℕ) (b' : V → ℝ) (θ : ℝ)

/-- Occupancy at the node of a slot word (`0` at missing slots). -/
private def occA (p : Finset V × V) (γ : List (Fin d)) : ℝ :=
  match SCGen.opState ord p γ with
  | some q => SCGen.occf G b' q.1 q.2
  | none => 0

/-- Frame activity at the node of a slot word: `b' e^θ` (the discounted parent activity
`lam · e^{-θ}` is then `b'`), `0` at missing slots. -/
private def actA (p : Finset V × V) (γ : List (Fin d)) : ℝ :=
  match SCGen.opState ord p γ with
  | some q => b' q.2 * Real.exp θ
  | none => 0

/-- Vertex at the node of a slot word. -/
private def endA (p : Finset V × V) (γ : List (Fin d)) : Option V :=
  (SCGen.opState ord p γ).map Prod.snd

/-- Inflated angular edge weights of the frame. -/
private def wA (p : Finset V × V) : List (Fin d) → Fin d → ℝ :=
  SCAng.hcW d (fun _ => θ) (occA G ord d b' p)

/-- Root-first display (vertex sequence) of the walk along a slot word. -/
private def dispR : Finset V × V → List (Fin d) → List V
  | p, [] => [p.2]
  | p, i :: γ =>
    match (kidsOf ord p)[(i : ℕ)]? with
    | some c => p.2 :: dispR c γ
    | none => [p.2]

/-- Weight of a descent path in `Mrow` (nominal mass, inflation, angular product). -/
private def Fw (p : Finset V × V) (Γ : List (Finset V × V)) : ℝ :=
  ((d : ℝ)⁻¹) ^ Γ.length * Real.exp (SCAng.scH d * θ * (Γ.length : ℝ)) *
    angProd G d b' (SCGen.occf G b' p.1 p.2) Γ

/-- The row of all descent paths with fuel `n`. -/
private def RowA (n : ℕ) (p : Finset V × V) (z : V) : ℝ :=
  ((SCGen.opathsN ord n p.1 p.2 z).map (Fw G d b' θ p)).sum

/-- The same row over slot words. -/
private def WordRow (n : ℕ) (p : Finset V × V) (z : V) : ℝ :=
  ∑ k ∈ range n, ∑ g : Fin k → Fin d, ((d : ℝ)⁻¹) ^ k * SCAng.pathW (wA G ord d b' θ p)
    (List.ofFn g) * oind (endA ord d p (List.ofFn g)) z

variable {G ord d b' θ}

private theorem occA_nil (p : Finset V × V) :
    occA G ord d b' p [] = SCGen.occf G b' p.1 p.2 := rfl

private theorem occA_some {p c : Finset V × V} {i : Fin d}
    (h : (kidsOf ord p)[(i : ℕ)]? = some c) (γ : List (Fin d)) :
    occA G ord d b' p (i :: γ) = occA G ord d b' c γ := by
  unfold occA; rw [mal_opState_some h]

private theorem occA_none {p : Finset V × V} {i : Fin d}
    (h : (kidsOf ord p)[(i : ℕ)]? = none) (γ : List (Fin d)) :
    occA G ord d b' p (i :: γ) = 0 := by
  unfold occA; rw [mal_opState_none h]

private theorem endA_nil (p : Finset V × V) : endA ord d p [] = some p.2 := rfl

private theorem endA_some {p c : Finset V × V} {i : Fin d}
    (h : (kidsOf ord p)[(i : ℕ)]? = some c) (γ : List (Fin d)) :
    endA ord d p (i :: γ) = endA ord d c γ := by
  unfold endA; rw [mal_opState_some h]

private theorem endA_none {p : Finset V × V} {i : Fin d}
    (h : (kidsOf ord p)[(i : ℕ)]? = none) (γ : List (Fin d)) :
    endA ord d p (i :: γ) = none := by
  unfold endA; rw [mal_opState_none h]; rfl

private theorem wA_shift {p c : Finset V × V} {i : Fin d}
    (h : (kidsOf ord p)[(i : ℕ)]? = some c) :
    SCAng.shift (wA G ord d b' θ p) i = wA G ord d b' θ c := by
  funext δ j
  simp only [SCAng.shift_apply, wA, SCAng.hcW, List.cons_append, occA_some h]

private theorem wA_root {p c : Finset V × V} {i : Fin d}
    (h : (kidsOf ord p)[(i : ℕ)]? = some c) :
    wA G ord d b' θ p [] i = Real.exp (SCAng.scH d * θ) *
      ((d : ℝ) * Real.sqrt (SCGen.occf G b' p.1 p.2 * SCGen.occf G b' c.1 c.2)) := by
  simp only [wA, SCAng.hcW, List.nil_append, occA_nil]
  rw [show ([i] : List (Fin d)) = i :: [] from rfl, occA_some h, occA_nil]

private theorem wA_nonneg (p : Finset V × V) (γ : List (Fin d)) (i : Fin d) :
    0 ≤ wA G ord d b' θ p γ i := SCAng.hcW_nonneg _ _ _ _ _

private theorem dispR_some {p c : Finset V × V} {i : Fin d}
    (h : (kidsOf ord p)[(i : ℕ)]? = some c) (γ : List (Fin d)) :
    dispR ord d p (i :: γ) = p.2 :: dispR ord d c γ := by
  simp only [dispR, h]

private theorem dispR_none {p : Finset V × V} {i : Fin d}
    (h : (kidsOf ord p)[(i : ℕ)]? = none) (γ : List (Fin d)) :
    dispR ord d p (i :: γ) = [p.2] := by
  simp only [dispR, h]

private theorem dispR_head (p : Finset V × V) :
    ∀ γ : List (Fin d), ∃ t, dispR ord d p γ = p.2 :: t
  | [] => ⟨[], rfl⟩
  | i :: γ => by
    cases h : (kidsOf ord p)[(i : ℕ)]? with
    | none => exact ⟨[], dispR_none h γ⟩
    | some c => exact ⟨_, dispR_some h γ⟩

/-- **The frame is a hard-core descent tree** (`SCAng.IsHCDescent`) with `p̄ = λ_c/(1+λ_c)`, for a
live root with at most `d` slots. -/
private theorem mal_isHCDescent [Fintype V] (hd : 2 ≤ d) (hord : SCGen.IsSlotOrder G ord)
    (hdeg : ∀ v, G.degree v ≤ d + 1) (hb0 : ∀ v, 0 ≤ b' v)
    (hbθ : ∀ v, b' v * Real.exp θ ≤ lamc d) (hθ : 0 ≤ θ) {p : Finset V × V} (hp : p.2 ∈ p.1)
    (hroot : (ord p.1 p.2).length ≤ d) :
    SCAng.IsHCDescent d (lamc d / (1 + lamc d)) (actA ord d b' θ p) (fun _ => θ)
      (occA G ord d b' p) := by
  have hlc := lamc_pos hd
  have hbl : ∀ v, b' v ≤ lamc d := fun v =>
    le_trans (le_mul_of_one_le_right (hb0 v) (Real.one_le_exp hθ)) (hbθ v)
  have hpbar : 1 - 1 / (1 + lamc d) = lamc d / (1 + lamc d) := by field_simp; ring
  have hocc_nn : ∀ γ : List (Fin d), 0 ≤ occA G ord d b' p γ := by
    intro γ; unfold occA; split
    · exact (mal_occ_bounds (G := G) hb0 hbl _ _).1
    · exact le_rfl
  have hocc_le : ∀ γ : List (Fin d), occA G ord d b' p γ ≤ lamc d / (1 + lamc d) := by
    intro γ; unfold occA; split
    · rw [← hpbar]; exact (mal_occ_bounds (G := G) hb0 hbl _ _).2
    · positivity
  refine ⟨fun γ => ?_, fun γ => ?_, fun _ => hθ, fun γ i => hocc_nn _, fun γ i => hocc_le _,
    fun γ => ?_⟩
  · unfold actA; split
    · exact mul_nonneg (hb0 _) (Real.exp_pos _).le
    · exact le_rfl
  · unfold actA; split
    · exact hbθ _
    · exact hlc.le
  · -- the hard-core recursion, from `SCGen.opZ_recur`
    obtain ⟨T, x⟩ := p
    have hz := SCGen.opZ_recur (G := G) b' hb0 hord T hp γ
      (SCGen.opState_len_le hord hdeg T x hroot γ)
    have hZpos : ∀ γ' : List (Fin d), 0 < SCGen.opZ G b' ord T x γ' := by
      intro γ'
      cases h : SCGen.opState ord (T, x) γ' with
      | none => simp only [SCGen.opZ, h]; exact one_pos
      | some q =>
        simp only [SCGen.opZ, h]
        exact lt_of_lt_of_le (by positivity) (SCGen.vacf_bounds (G := G) hb0 hbl _ _).1
    have hoccZ : ∀ γ' : List (Fin d), occA G ord d b' (T, x) γ' = 1 - SCGen.opZ G b' ord T x γ' := by
      intro γ'
      cases h : SCGen.opState ord (T, x) γ' with
      | none => simp only [occA, SCGen.opZ, h]; ring
      | some q => simp only [occA, SCGen.opZ, h]; exact mal_occ_eq (G := G) hb0 _ _
    have hact : actA ord d b' θ (T, x) γ * Real.exp (-θ) = SCGen.opAct b' ord T x γ := by
      cases h : SCGen.opState ord (T, x) γ with
      | none => simp only [actA, SCGen.opAct, h]; ring
      | some q =>
        simp only [actA, SCGen.opAct, h]
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    have ha0 : 0 ≤ SCGen.opAct b' ord T x γ := by
      cases h : SCGen.opState ord (T, x) γ with
      | none => simp only [SCGen.opAct, h]; exact le_rfl
      | some q => simp only [SCGen.opAct, h]; exact hb0 _
    rw [hact, hoccZ γ]
    unfold parentOcc
    simp only [hoccZ, sub_sub_cancel]
    dsimp only at hz
    rw [Finset.prod_inv_distrib]
    set P := ∏ k : Fin d, SCGen.opZ G b' ord T x (γ ++ [k]) with hP
    have hP0 : 0 < P := Finset.prod_pos fun k _ => hZpos _
    have hZ := hZpos γ
    set a := SCGen.opAct b' ord T x γ
    set Z := SCGen.opZ G b' ord T x γ
    have hZe : Z = 1 / (1 + a * P) := by
      rw [eq_div_iff (by positivity), ← hz]; field_simp
    rw [hZe]
    field_simp
    ring

end frame

/-! ### The rows: descent paths versus slot words -/

section rows

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ord : Finset V → V → List V} {d : ℕ} {b' : V → ℝ} {θ : ℝ}

private theorem mal_Fw_cons (hd : 1 ≤ d) (p c : Finset V × V) (Γ : List (Finset V × V)) :
    Fw G d b' θ p (c :: Γ) = Real.exp (SCAng.scH d * θ) *
      Real.sqrt (SCGen.occf G b' p.1 p.2 * SCGen.occf G b' c.1 c.2) * Fw G d b' θ c Γ := by
  have hd0 : (d : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  simp only [Fw, List.length_cons, angProd]
  push_cast
  rw [mul_add, mul_one, Real.exp_add, pow_succ]
  field_simp

/-- One step of the ordered-path recursion for the row. -/
private theorem mal_row_succ (hd : 1 ≤ d) (n : ℕ) (p : Finset V × V) (z : V) :
    RowA G ord d b' θ (n + 1) p z = if p.2 = z then 1 else
      ((kidsOf ord p).map (fun c => Real.exp (SCAng.scH d * θ) *
        Real.sqrt (SCGen.occf G b' p.1 p.2 * SCGen.occf G b' c.1 c.2) *
          RowA G ord d b' θ n c z)).sum := by
  unfold RowA
  simp only [SCGen.opathsN]
  split_ifs with h
  · simp [Fw, angProd]
  · rw [SCGen.sum_map_flatMap]
    congr 1
    refine List.map_congr_left fun c _ => ?_
    rw [List.map_map, ← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun Γ _ => ?_
    simp only [Function.comp_apply]
    exact mal_Fw_cons hd p c Γ

/-- Vertices reached from a live node stay in its set. -/
private theorem mal_endA_mem (hord : SCGen.IsSlotOrder G ord) {q : Finset V × V}
    (hq : q.2 ∈ q.1) (γ : List (Fin d)) {v : V} (h : endA ord d q γ = some v) : v ∈ q.1 := by
  unfold endA at h
  cases hs : SCGen.opState ord q γ with
  | none => rw [hs] at h; simp at h
  | some r =>
    rw [hs] at h
    simp only [Option.map_some, Option.some.injEq] at h
    obtain ⟨h1, h2⟩ := SCGen.opState_inv hord γ q r hq hs
    exact h ▸ h2 h1

/-- Below a child no vertex equals the parent. -/
private theorem mal_endA_ne (hord : SCGen.IsSlotOrder G ord) {p c : Finset V × V}
    (hc : c ∈ kidsOf ord p) (γ : List (Fin d)) : endA ord d c γ ≠ some p.2 := by
  intro h
  obtain ⟨hc1, hc2, -⟩ := mal_kid_mem hord hc
  have := hc2 (mal_endA_mem hord hc1 γ h)
  exact (mem_erase.1 this).1 rfl

/-- **Rows over descent paths are rows over slot words** (nodes with at most `d` slots). -/
private theorem mal_row_eq [Fintype V] (hd : 1 ≤ d) (hord : SCGen.IsSlotOrder G ord)
    (hdeg : ∀ v, G.degree v ≤ d + 1) :
    ∀ (n : ℕ) (p : Finset V × V), (ord p.1 p.2).length ≤ d → ∀ z,
      RowA G ord d b' θ n p z = WordRow G ord d b' θ n p z := by
  have hd0 : (d : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have e : (d : ℝ)⁻¹ * d = 1 := inv_mul_cancel₀ hd0
  intro n
  induction n with
  | zero => intro p _ z; simp [RowA, WordRow, SCGen.opathsN]
  | succ n ih =>
    intro p hp z
    rw [mal_row_succ hd]
    unfold WordRow
    rw [Finset.sum_range_succ']
    have h0 : ∑ g : Fin 0 → Fin d, ((d : ℝ)⁻¹) ^ 0 *
        SCAng.pathW (wA G ord d b' θ p) (List.ofFn g) * oind (endA ord d p (List.ofFn g)) z =
        if p.2 = z then 1 else 0 := by
      simp [endA_nil, oind]
    have hk : ∀ k, ∑ g : Fin (k + 1) → Fin d, ((d : ℝ)⁻¹) ^ (k + 1) *
        SCAng.pathW (wA G ord d b' θ p) (List.ofFn g) * oind (endA ord d p (List.ofFn g)) z =
        ∑ i : Fin d, (((kidsOf ord p)[(i : ℕ)]?).map (fun c => Real.exp (SCAng.scH d * θ) *
          Real.sqrt (SCGen.occf G b' p.1 p.2 * SCGen.occf G b' c.1 c.2) *
            ∑ g : Fin k → Fin d, ((d : ℝ)⁻¹) ^ k * SCAng.pathW (wA G ord d b' θ c) (List.ofFn g) *
              oind (endA ord d c (List.ofFn g)) z)).getD 0 := by
      intro k
      rw [SCAng.sum_ofFn_succ k (fun l => ((d : ℝ)⁻¹) ^ (k + 1) *
        SCAng.pathW (wA G ord d b' θ p) l * oind (endA ord d p l) z)]
      refine Finset.sum_congr rfl fun i _ => ?_
      cases h : (kidsOf ord p)[(i : ℕ)]? with
      | none => simp [endA_none h, oind_none]
      | some c =>
        simp only [Option.map_some, Option.getD_some, SCAng.pathW_cons, wA_shift h,
          endA_some h, wA_root h]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        linear_combination (Real.exp (SCAng.scH d * θ) *
          Real.sqrt (SCGen.occf G b' p.1 p.2 * SCGen.occf G b' c.1 c.2) *
          SCAng.pathW (wA G ord d b' θ c) (List.ofFn g) * oind (endA ord d c (List.ofFn g)) z *
          ((d : ℝ)⁻¹) ^ k) * e
    simp only [hk, h0]
    rw [Finset.sum_comm]
    have hswap : ∀ i : Fin d, ∑ k ∈ range n, (((kidsOf ord p)[(i : ℕ)]?).map (fun c =>
        Real.exp (SCAng.scH d * θ) *
          Real.sqrt (SCGen.occf G b' p.1 p.2 * SCGen.occf G b' c.1 c.2) *
            ∑ g : Fin k → Fin d, ((d : ℝ)⁻¹) ^ k * SCAng.pathW (wA G ord d b' θ c) (List.ofFn g) *
              oind (endA ord d c (List.ofFn g)) z)).getD 0 =
        (((kidsOf ord p)[(i : ℕ)]?).map (fun c => Real.exp (SCAng.scH d * θ) *
          Real.sqrt (SCGen.occf G b' p.1 p.2 * SCGen.occf G b' c.1 c.2) *
            WordRow G ord d b' θ n c z)).getD 0 := by
      intro i
      cases (kidsOf ord p)[(i : ℕ)]? with
      | none => simp
      | some c => simp only [Option.map_some, Option.getD_some, WordRow, Finset.mul_sum]
    simp only [hswap]
    have hlen : (kidsOf ord p).length ≤ d := by
      rw [SCGen.length_kids]; exact hp
    rw [mal_sum_fin_pad _ _ hlen]
    split_ifs with hz
    · subst hz
      have : ∀ c ∈ kidsOf ord p, WordRow G ord d b' θ n c p.2 = 0 := by
        intro c hc
        unfold WordRow
        refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun g _ => ?_
        rw [oind, if_neg (mal_endA_ne hord hc _), mul_zero]
      rw [List.map_congr_left (fun c hc => by rw [this c hc, mul_zero]), List.map_const',
        List.sum_replicate, smul_zero, zero_add]
    · rw [add_zero]
      congr 1
      refine List.map_congr_left fun c hc => ?_
      rw [ih c (mal_kid_len hord hdeg hc) z]

/-- Vertices of a display from a live node lie in its set. -/
private theorem mal_disp_mem (hord : SCGen.IsSlotOrder G ord) :
    ∀ (γ : List (Fin d)) (q : Finset V × V), q.2 ∈ q.1 → ∀ v ∈ dispR ord d q γ, v ∈ q.1
  | [], q, hq, v, hv => by
    simp only [dispR, List.mem_singleton] at hv; exact hv ▸ hq
  | i :: γ, q, hq, v, hv => by
    cases h : (kidsOf ord q)[(i : ℕ)]? with
    | none =>
      rw [dispR_none h] at hv
      simp only [List.mem_singleton] at hv; exact hv ▸ hq
    | some c =>
      rw [dispR_some h] at hv
      have hc := mal_kid_mem hord (List.mem_of_getElem? h)
      rcases List.mem_cons.1 hv with rfl | hv
      · exact hq
      · exact (mem_erase.1 (hc.2.1 (mal_disp_mem hord γ c hc.1 v hv))).2

/-- **Pointwise bound along one walk**: the weighted number of visits to `z` is at most the
running maximum of the weights times the indicator that `z` is displayed (vertices along a
descent are distinct). -/
private theorem mal_S_le (hord : SCGen.IsSlotOrder G ord) :
    ∀ (w : List (Fin d)) (p : Finset V × V) (z : V),
      ∑ k ∈ range (w.length + 1), SCAng.pathW (wA G ord d b' θ p) (w.take k) *
        oind (endA ord d p (w.take k)) z ≤
      SCAng.maxW (wA G ord d b' θ p) w * lind z (dispR ord d p w)
  | [], p, z => by
    by_cases hz : p.2 = z
    · subst hz; simp [endA_nil, dispR, oind, lind]
    · have : z ≠ p.2 := fun h => hz h.symm
      simp [endA_nil, dispR, hz, this, oind, lind]
  | i :: w, p, z => by
    rw [List.length_cons, Finset.sum_range_succ']
    have hcons : ∀ k, (i :: w).take (k + 1) = i :: w.take k := fun k => rfl
    simp only [hcons, List.take_zero, SCAng.pathW_nil, endA_nil, one_mul]
    cases h : (kidsOf ord p)[(i : ℕ)]? with
    | none =>
      have h1 : ∀ k ∈ range (w.length + 1), SCAng.pathW (wA G ord d b' θ p) (i :: w.take k) *
          oind (endA ord d p (i :: w.take k)) z = 0 := by
        intro k _; rw [endA_none h, oind_none, mul_zero]
      rw [Finset.sum_eq_zero h1, zero_add, dispR_none h]
      have hm := SCAng.one_le_maxW (wA G ord d b' θ p) (i :: w)
      by_cases hz : p.2 = z
      · subst hz; simp only [oind, lind, List.mem_singleton]; simp
      · have : z ≠ p.2 := fun h => hz h.symm
        simp [oind, lind, hz, this]
    | some c =>
      have hc := mal_kid_mem hord (List.mem_of_getElem? h)
      have h1 : ∀ k ∈ range (w.length + 1), SCAng.pathW (wA G ord d b' θ p) (i :: w.take k) *
          oind (endA ord d p (i :: w.take k)) z =
          wA G ord d b' θ p [] i * (SCAng.pathW (wA G ord d b' θ c) (w.take k) *
            oind (endA ord d c (w.take k)) z) := by
        intro k _
        rw [SCAng.pathW_cons, wA_shift h, endA_some h]; ring
      rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, dispR_some h, SCAng.maxW_cons, wA_shift h]
      have hS := mal_S_le hord w c z
      have hw0 := wA_nonneg (G := G) (b' := b') (θ := θ) (ord := ord) p [] i
      have hS' := mul_le_mul_of_nonneg_left hS hw0
      by_cases hz : p.2 = z
      · subst hz
        have hn : p.2 ∉ dispR ord d c w := fun hm =>
          (mem_erase.1 (hc.2.1 (mal_disp_mem hord w c hc.1 _ hm))).1 rfl
        simp only [lind, hn, if_false, mul_zero] at hS'
        have e1 : oind (some p.2) p.2 = 1 := by simp [oind]
        have e2 : lind p.2 (p.2 :: dispR ord d c w) = 1 := by simp [lind]
        rw [e1, e2, mul_one]
        linarith [le_max_left 1 (wA G ord d b' θ p [] i * SCAng.maxW (wA G ord d b' θ c) w)]
      · have hz' : z ≠ p.2 := fun h => hz h.symm
        have hl : lind z (p.2 :: dispR ord d c w) = lind z (dispR ord d c w) := by
          simp [lind, hz']
        rw [hl, oind, if_neg (fun h => hz (Option.some.inj h)), add_zero]
        refine hS'.trans ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (lind_nonneg _ _)

end rows

/-! ### The display law of the descent walk -/

section law

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ord : Finset V → V → List V} {d : ℕ}

/-- `1{σ <+: l}`. -/
private def pind (σ l : List V) : ℝ := if σ <+: l then 1 else 0

private theorem pind_nonneg (σ l : List V) : 0 ≤ pind σ l := by
  unfold pind; split_ifs <;> norm_num

/-- Displays from a live node are nodup chains of `G` starting at the node. -/
private theorem mal_disp_live (hord : SCGen.IsSlotOrder G ord) :
    ∀ (γ : List (Fin d)) (q : Finset V × V), q.2 ∈ q.1 →
      (dispR ord d q γ).Nodup ∧ (dispR ord d q γ).head? = some q.2 ∧
        (dispR ord d q γ).IsChain G.Adj
  | [], q, _ => by simp [dispR]
  | i :: γ, q, hq => by
    cases h : (kidsOf ord q)[(i : ℕ)]? with
    | none => rw [dispR_none h]; simp
    | some c =>
      rw [dispR_some h]
      have hc := mal_kid_mem hord (List.mem_of_getElem? h)
      obtain ⟨h1, h2, h3⟩ := mal_disp_live hord γ c hc.1
      refine ⟨List.nodup_cons.2 ⟨fun hm =>
        (mem_erase.1 (hc.2.1 (mal_disp_mem hord γ c hc.1 _ hm))).1 rfl, h1⟩, rfl, ?_⟩
      refine List.IsChain.cons h3 (fun y hy => ?_)
      rw [h2, Option.mem_some_iff] at hy
      exact hy ▸ hc.2.2

private theorem mal_disp_isLive (hord : SCGen.IsSlotOrder G ord) (γ : List (Fin d))
    {q : Finset V × V} (hq : q.2 ∈ q.1) :
    (dispR ord d q γ).reverse ∈ Walks.liveSet G q.2 := by
  obtain ⟨h1, h2, h3⟩ := mal_disp_live hord γ q hq
  rw [Walks.mem_liveSet]
  refine ⟨by rw [List.getLast?_reverse]; exact h2, List.nodup_reverse.2 h1,
    List.isChain_reverse.2 (h3.imp fun a b hab => hab.symm)⟩

/-- **Prefix masses** (the vertices of a prefix determine its slots): the uniform words whose
display starts with `σ` have mass at most `d^{-(|σ|-1)}`. -/
private theorem mal_prefix_mass (hd : 1 ≤ d) (hord : SCGen.IsSlotOrder G ord) :
    ∀ (n : ℕ) (p : Finset V × V) (σ : List V),
      ∑ f : Fin n → Fin d, ((d : ℝ)⁻¹) ^ n * pind σ (dispR ord d p (List.ofFn f)) ≤
        ((d : ℝ)⁻¹) ^ (σ.length - 1) := by
  have hd0 : (d : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hdi : (0 : ℝ) ≤ (d : ℝ)⁻¹ := by positivity
  have hmass : ∀ (n : ℕ) (p : Finset V × V) (σ : List V),
      ∑ f : Fin n → Fin d, ((d : ℝ)⁻¹) ^ n * pind σ (dispR ord d p (List.ofFn f)) ≤ 1 := by
    intro n p σ
    calc ∑ f : Fin n → Fin d, ((d : ℝ)⁻¹) ^ n * pind σ (dispR ord d p (List.ofFn f))
        ≤ ∑ _f : Fin n → Fin d, ((d : ℝ)⁻¹) ^ n * 1 := by
          refine Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_left ?_ (pow_nonneg hdi n)
          unfold pind; split_ifs <;> norm_num
      _ = 1 := by simp only [mul_one]; exact mal_mass_one hd n
  intro n
  induction n with
  | zero =>
    intro p σ
    rcases Nat.lt_or_ge σ.length 2 with hl | hl
    · rw [show σ.length - 1 = 0 by omega, pow_zero]; exact hmass 0 p σ
    · have h0 : ∀ f : Fin 0 → Fin d, pind σ (dispR ord d p (List.ofFn f)) = 0 := by
        intro f
        rw [List.ofFn_zero, pind, if_neg]
        intro hpre
        have := hpre.length_le
        simp [dispR] at this
        omega
      simp only [h0, mul_zero, Finset.sum_const_zero]
      positivity
  | succ n ih =>
    intro p σ
    match σ with
    | [] => simpa using hmass (n + 1) p []
    | [y] => simpa using hmass (n + 1) p [y]
    | y :: y' :: σ'' =>
      rw [SCAng.sum_ofFn_succ n (fun l => ((d : ℝ)⁻¹) ^ (n + 1) * pind (y :: y' :: σ'') (dispR ord d p l))]
      set K : ℝ := (d : ℝ)⁻¹ * ((d : ℝ)⁻¹) ^ σ''.length with hK
      have hK0 : 0 ≤ K := by positivity
      have hterm : ∀ i : Fin d, ∑ g : Fin n → Fin d, ((d : ℝ)⁻¹) ^ (n + 1) *
          pind (y :: y' :: σ'') (dispR ord d p (i :: List.ofFn g)) ≤
          oind (((kidsOf ord p)[(i : ℕ)]?).map Prod.snd) y' * K := by
        intro i
        cases h : (kidsOf ord p)[(i : ℕ)]? with
        | none =>
          have : ∀ g : Fin n → Fin d, pind (y :: y' :: σ'') (dispR ord d p (i :: List.ofFn g)) = 0 := by
            intro g
            rw [dispR_none h, pind, if_neg]
            intro hpre
            have := hpre.length_le
            simp at this
          simp only [this, mul_zero, Finset.sum_const_zero]
          exact mul_nonneg (oind_nonneg _ _) hK0
        | some c =>
          by_cases hcy : c.2 = y'
          · have e1 : oind (some c.2) y' = 1 := by simp [oind, hcy]
            rw [Option.map_some, e1, one_mul]
            calc ∑ g : Fin n → Fin d, ((d : ℝ)⁻¹) ^ (n + 1) *
                  pind (y :: y' :: σ'') (dispR ord d p (i :: List.ofFn g))
                ≤ ∑ g : Fin n → Fin d, (d : ℝ)⁻¹ * (((d : ℝ)⁻¹) ^ n *
                    pind (y' :: σ'') (dispR ord d c (List.ofFn g))) := by
                  refine Finset.sum_le_sum fun g _ => ?_
                  rw [dispR_some h, pow_succ]
                  have : pind (y :: y' :: σ'') (p.2 :: dispR ord d c (List.ofFn g)) ≤
                      pind (y' :: σ'') (dispR ord d c (List.ofFn g)) := by
                    unfold pind
                    split_ifs with h1 h2
                    · exact le_rfl
                    · exact absurd (List.cons_prefix_cons.1 h1).2 h2
                    · norm_num
                    · exact le_rfl
                  calc ((d : ℝ)⁻¹) ^ n * (d : ℝ)⁻¹ *
                        pind (y :: y' :: σ'') (p.2 :: dispR ord d c (List.ofFn g))
                      ≤ ((d : ℝ)⁻¹) ^ n * (d : ℝ)⁻¹ *
                        pind (y' :: σ'') (dispR ord d c (List.ofFn g)) :=
                        mul_le_mul_of_nonneg_left this (by positivity)
                    _ = _ := by ring
              _ = (d : ℝ)⁻¹ * ∑ g : Fin n → Fin d, ((d : ℝ)⁻¹) ^ n *
                    pind (y' :: σ'') (dispR ord d c (List.ofFn g)) := by rw [Finset.mul_sum]
              _ ≤ K := by
                  rw [hK]
                  refine mul_le_mul_of_nonneg_left ?_ hdi
                  simpa using ih c (y' :: σ'')
          · have : ∀ g : Fin n → Fin d,
                pind (y :: y' :: σ'') (dispR ord d p (i :: List.ofFn g)) = 0 := by
              intro g
              rw [dispR_some h, pind, if_neg]
              intro hpre
              obtain ⟨t, ht⟩ := dispR_head (ord := ord) c (List.ofFn g)
              have h2 := (List.cons_prefix_cons.1 hpre).2
              rw [ht] at h2
              exact hcy (List.cons_prefix_cons.1 h2).1.symm
            simp only [this, mul_zero, Finset.sum_const_zero]
            exact mul_nonneg (oind_nonneg _ _) hK0
      calc ∑ i : Fin d, ∑ g : Fin n → Fin d, ((d : ℝ)⁻¹) ^ (n + 1) *
            pind (y :: y' :: σ'') (dispR ord d p (i :: List.ofFn g))
          ≤ ∑ i : Fin d, oind (((kidsOf ord p)[(i : ℕ)]?).map Prod.snd) y' * K :=
            Finset.sum_le_sum fun i _ => hterm i
        _ = (∑ i : Fin d, oind (((kidsOf ord p)[(i : ℕ)]?).map Prod.snd) y') * K := by
            rw [Finset.sum_mul]
        _ ≤ 1 * K := mul_le_mul_of_nonneg_right (mal_slot_unique hord p y') hK0
        _ = ((d : ℝ)⁻¹) ^ ((y :: y' :: σ'').length - 1) := by
            rw [one_mul, hK]
            simp only [List.length_cons]
            rw [show σ''.length + 1 + 1 - 1 = σ''.length + 1 by omega, pow_succ, mul_comm]

end law

/-! ### Two independent walks -/

section two

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ord : Finset V → V → List V} {d : ℕ}

/-- Fibre sums of a pushed-forward weighted counting law. -/
private theorem mal_fiber {β : Type*} [Fintype β] (D : β → List V) (c : ℝ) (H : List V → ℝ) :
    ∑ l ∈ univ.image D, (∑ f, c * (if D f = l then 1 else 0)) * H l = ∑ f, c * H (D f) := by
  calc ∑ l ∈ univ.image D, (∑ f, c * (if D f = l then 1 else 0)) * H l
      = ∑ l ∈ univ.image D, ∑ f, (if D f = l then c * H l else 0) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun f _ => ?_
        split_ifs <;> ring
    _ = ∑ f, ∑ l ∈ univ.image D, (if D f = l then c * H l else 0) := Finset.sum_comm
    _ = ∑ f, c * H (D f) := by
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [Finset.sum_ite_eq, if_pos (Finset.mem_image_of_mem D (Finset.mem_univ f))]

/-- The display law of the descent walk with `n` uniform letters (displays newest first). -/
private def law (ord : Finset V → V → List V) (d n : ℕ) (p : Finset V × V) : Finset (List V) :=
  univ.image (fun f : Fin n → Fin d => (dispR ord d p (List.ofFn f)).reverse)

private def lawμ (ord : Finset V → V → List V) (d n : ℕ) (p : Finset V × V) : List V → ℝ :=
  fun l => ∑ f : Fin n → Fin d,
    ((d : ℝ)⁻¹) ^ n * (if (dispR ord d p (List.ofFn f)).reverse = l then 1 else 0)

/-- **The display law is prefix-dominated** with `c = 1` (`SCGreen.PrefixDom`). -/
private theorem mal_prefixDom (hd : 1 ≤ d) (hord : SCGen.IsSlotOrder G ord) (n : ℕ)
    {p : Finset V × V} (hp : p.2 ∈ p.1) :
    SCGreen.PrefixDom G d p.2 (law ord d n p) (lawμ ord d n p) 1 := by
  refine ⟨zero_le_one, ?_, ?_, ?_⟩
  · intro l hl
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.1 hl
    exact mal_disp_isLive hord _ hp
  · intro l _
    exact Finset.sum_nonneg fun f _ => mul_nonneg (by positivity) (by split_ifs <;> norm_num)
  · intro τ _
    rw [Finset.sum_filter]
    have e : ∀ l ∈ law ord d n p, (if τ <:+ l then lawμ ord d n p l else 0) =
        lawμ ord d n p l * (if τ <:+ l then 1 else 0) := by
      intro l _; split_ifs <;> ring
    rw [Finset.sum_congr rfl e]
    unfold law lawμ
    rw [mal_fiber (fun f : Fin n → Fin d => (dispR ord d p (List.ofFn f)).reverse)
      (((d : ℝ)⁻¹) ^ n) (fun l => if τ <:+ l then 1 else 0)]
    have e2 : ∀ f : Fin n → Fin d, ((d : ℝ)⁻¹) ^ n *
        (if τ <:+ (dispR ord d p (List.ofFn f)).reverse then (1 : ℝ) else 0) =
        ((d : ℝ)⁻¹) ^ n * pind τ.reverse (dispR ord d p (List.ofFn f)) := by
      intro f
      have hiff : τ <:+ (dispR ord d p (List.ofFn f)).reverse ↔
          τ.reverse <+: dispR ord d p (List.ofFn f) := by
        rw [← List.reverse_prefix, List.reverse_reverse]
      simp only [pind, hiff]
    rw [Finset.sum_congr rfl fun f _ => e2 f, one_mul]
    have := mal_prefix_mass hd hord n p τ.reverse
    rwa [List.length_reverse] at this

/-- `interGen` of the display law as a double sum over pairs of words. -/
private theorem mal_interGen (n : ℕ) (p : Finset V × V) (F : ℕ → ℝ) :
    SCGreen.interGen (law ord d n p) (law ord d n p) (lawμ ord d n p) (lawμ ord d n p) F =
      ∑ f : Fin n → Fin d, ∑ g : Fin n → Fin d, ((d : ℝ)⁻¹) ^ n * ((d : ℝ)⁻¹) ^ n *
        F (SCGreen.interCard (dispR ord d p (List.ofFn f)).reverse
          (dispR ord d p (List.ofFn g)).reverse) := by
  unfold SCGreen.interGen
  have inner : ∀ l₁ : List V, ∑ l₂ ∈ law ord d n p, lawμ ord d n p l₁ * lawμ ord d n p l₂ *
      F (SCGreen.interCard l₁ l₂) = lawμ ord d n p l₁ * ∑ g : Fin n → Fin d, ((d : ℝ)⁻¹) ^ n *
        F (SCGreen.interCard l₁ (dispR ord d p (List.ofFn g)).reverse) := by
    intro l₁
    rw [← mal_fiber (fun f : Fin n → Fin d => (dispR ord d p (List.ofFn f)).reverse)
      (((d : ℝ)⁻¹) ^ n) (fun l₂ => F (SCGreen.interCard l₁ l₂)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun l₂ _ => ?_
    unfold lawμ; ring
  simp only [inner]
  unfold law lawμ
  rw [mal_fiber (fun f : Fin n → Fin d => (dispR ord d p (List.ofFn f)).reverse)
    (((d : ℝ)⁻¹) ^ n) (fun l₁ => ∑ g : Fin n → Fin d, ((d : ℝ)⁻¹) ^ n *
      F (SCGreen.interCard l₁ (dispR ord d p (List.ofFn g)).reverse))]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  ring

/-- `Σ_z 1{z ∈ l₁} 1{z ∈ l₂} = |l₁ ∩ l₂|`. -/
private theorem mal_sum_lind (l₁ l₂ : List V) :
    ∑ z, lind z l₁ * lind z l₂ = (SCGreen.interCard l₁.reverse l₂.reverse : ℝ) := by
  unfold lind SCGreen.interCard
  rw [List.toFinset_reverse, List.toFinset_reverse]
  have e : ∀ z, (if z ∈ l₁ then (1 : ℝ) else 0) * (if z ∈ l₂ then 1 else 0) =
      if z ∈ l₁.toFinset ∩ l₂.toFinset then 1 else 0 := by
    intro z
    simp only [Finset.mem_inter, List.mem_toFinset]
    split_ifs <;> simp_all
  rw [Finset.sum_congr rfl fun z _ => e z, Finset.sum_boole]
  congr 2
  ext z; simp

/-- Young's inequality for three factors, `2/q + 1/r = 1`. -/
private theorem mal_young {q : ℝ} {r : ℕ} (hq : 0 < q) (hr : 0 < r) (hqr : 2 / q + 1 / (r : ℝ) = 1)
    {A B I : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hI : 0 ≤ I) :
    A * B * I ≤ 1 / q * A ^ q + 1 / q * B ^ q + 1 / (r : ℝ) * I ^ r := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have h := Real.geom_mean_le_arith_mean3_weighted (w₁ := 1 / q) (w₂ := 1 / q)
    (w₃ := 1 / (r : ℝ)) (p₁ := A ^ q) (p₂ := B ^ q) (p₃ := I ^ r) (by positivity) (by positivity)
    (by positivity) (Real.rpow_nonneg hA q) (Real.rpow_nonneg hB q) (pow_nonneg hI r)
    (by have : 2 / q = 1 / q + 1 / q := by ring
        linarith)
  have e1 : (A ^ q) ^ (1 / q) = A := by rw [one_div]; exact Real.rpow_rpow_inv hA hq.ne'
  have e2 : (B ^ q) ^ (1 / q) = B := by rw [one_div]; exact Real.rpow_rpow_inv hB hq.ne'
  have e3 : (I ^ r) ^ (1 / (r : ℝ)) = I := by
    rw [one_div]; exact Real.pow_rpow_inv_natCast hI (by omega)
  rw [e1, e2, e3] at h
  exact h

end two

/-! ### The `d`-ary bound -/

section dary

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ord : Finset V → V → List V} {d : ℕ} {b' : V → ℝ} {θ : ℝ}

private theorem mal_angProd_nonneg (b : V → ℝ) :
    ∀ (Γ : List (Finset V × V)) (p0 : ℝ), 0 ≤ angProd G d b p0 Γ
  | [], _ => by simp [angProd]
  | q :: Γ, p0 => by
    simp only [angProd]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
      (mal_angProd_nonneg b Γ _)

private theorem mal_Fw_nonneg (p : Finset V × V) (Γ : List (Finset V × V)) :
    0 ≤ Fw G d b' θ p Γ := by
  unfold Fw
  exact mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le) (mal_angProd_nonneg _ _ _)

private theorem mal_RowA_nonneg (n : ℕ) (p : Finset V × V) (z : V) :
    0 ≤ RowA G ord d b' θ n p z := by
  unfold RowA
  exact List.sum_nonneg fun x hx => by
    obtain ⟨Γ, _, rfl⟩ := List.mem_map.1 hx
    exact mal_Fw_nonneg p Γ

/-- **The all-length row below the root is bounded** (two independent walks, Young/Hölder with
the maximal moments and the intersection moments). -/
private theorem mal_dary (hd : 2 ≤ d) (hord : SCGen.IsSlotOrder G ord)
    (hdeg : ∀ v, G.degree v ≤ d + 1) (hb0 : ∀ v, 0 ≤ b' v)
    (hbθ : ∀ v, b' v * Real.exp θ ≤ lamc d) (hθ : 0 ≤ θ) {s B : ℝ}
    (hmax : ∀ (q : ℝ), 0 < q → q < 2 + 2 * s → ∀ lam t occ : List (Fin d) → ℝ,
      SCAng.IsHCDescent d (lamc d / (1 + lamc d)) lam t occ → ∀ T : ℕ,
        ∑ f : Fin T → Fin d, ((d : ℝ)⁻¹) ^ T * SCAng.maxW (SCAng.hcW d t occ) (List.ofFn f) ^ q ≤
          SCAng.maxMomentC 1 (2 + 2 * s) q)
    (hB : ∀ x, ∑ y, Walks.greenFn G d x y ^ 2 ≤ B) {q : ℝ} {r : ℕ} (hq0 : 0 < q)
    (hqb : q < 2 + 2 * s) (hr : 0 < r) (hqr : 2 / q + 1 / (r : ℝ) = 1) (n : ℕ)
    {p : Finset V × V} (hp : p.2 ∈ p.1) (hroot : (ord p.1 p.2).length ≤ d) :
    ∑ z, RowA G ord d b' θ n p z ^ 2 ≤
      2 / q * SCAng.maxMomentC 1 (2 + 2 * s) q +
        1 / (r : ℝ) * (2 ^ r * (((r.factorial : ℝ)) ^ 2 * B ^ r) + (2 * (r : ℝ)) ^ r) := by
  have hd1 : 1 ≤ d := by omega
  set c : ℝ := ((d : ℝ)⁻¹) ^ n with hc
  have hc0 : 0 ≤ c := by positivity
  have hmass : ∑ _g : Fin n → Fin d, c = 1 := mal_mass_one hd1 n
  set M : (Fin n → Fin d) → ℝ := fun f => SCAng.maxW (wA G ord d b' θ p) (List.ofFn f) with hM
  set D : (Fin n → Fin d) → List V := fun f => dispR ord d p (List.ofFn f) with hD
  have hM0 : ∀ f, 0 ≤ M f := fun f => SCAng.maxW_nonneg _ _
  -- (1) the row is dominated by the two-walk form
  have hA : ∀ z, RowA G ord d b' θ n p z ≤ ∑ f, c * (M f * lind z (D f)) := by
    intro z
    rw [mal_row_eq hd1 hord hdeg n p hroot z]
    unfold WordRow
    set Φ : List (Fin d) → ℝ := fun γ =>
      SCAng.pathW (wA G ord d b' θ p) γ * oind (endA ord d p γ) z with hΦ
    have hΦ0 : ∀ γ, 0 ≤ Φ γ := fun γ =>
      mul_nonneg (SCAng.pathW_nonneg (fun γ i => wA_nonneg p γ i) γ) (oind_nonneg _ _)
    calc ∑ k ∈ range n, ∑ g : Fin k → Fin d, ((d : ℝ)⁻¹) ^ k *
          SCAng.pathW (wA G ord d b' θ p) (List.ofFn g) * oind (endA ord d p (List.ofFn g)) z
        = ∑ k ∈ range n, c * ∑ f : Fin n → Fin d, Φ ((List.ofFn f).take k) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [hc, ← mal_sum_take_w hd1 (Finset.mem_range.1 hk).le Φ, Finset.mul_sum]
          refine Finset.sum_congr rfl fun g _ => ?_
          simp only [hΦ]; ring
      _ = ∑ f : Fin n → Fin d, c * ∑ k ∈ range n, Φ ((List.ofFn f).take k) := by
          simp only [Finset.mul_sum]; exact Finset.sum_comm
      _ ≤ ∑ f : Fin n → Fin d, c * (M f * lind z (D f)) := by
          refine Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_left ?_ hc0
          have h1 := mal_S_le (G := G) (b' := b') (θ := θ) hord (List.ofFn f) p z
          rw [List.length_ofFn] at h1
          exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_subset_range.2 (Nat.le_succ n)) (fun k _ _ => hΦ0 _)) h1
  -- (2) square and sum over the endpoint
  set I : (Fin n → Fin d) → (Fin n → Fin d) → ℝ := fun f g =>
    (SCGreen.interCard (D f).reverse (D g).reverse : ℝ) with hI
  have hsq : ∑ z, RowA G ord d b' θ n p z ^ 2 ≤ ∑ f, ∑ g, c * c * (M f * M g * I f g) := by
    calc ∑ z, RowA G ord d b' θ n p z ^ 2 ≤ ∑ z, (∑ f, c * (M f * lind z (D f))) ^ 2 :=
          Finset.sum_le_sum fun z _ => pow_le_pow_left₀ (mal_RowA_nonneg n p z) (hA z) 2
      _ = ∑ z, ∑ f, ∑ g, c * c * (M f * M g * (lind z (D f) * lind z (D g))) := by
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [sq, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
          ring
      _ = ∑ f, ∑ g, c * c * (M f * M g * ∑ z, lind z (D f) * lind z (D g)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
      _ = ∑ f, ∑ g, c * c * (M f * M g * I f g) := by simp only [hI, mal_sum_lind]
  -- (3) Young
  have hI0 : ∀ f g, 0 ≤ I f g := fun f g => Nat.cast_nonneg _
  have hyoung : ∑ f, ∑ g, c * c * (M f * M g * I f g) ≤
      ∑ f, ∑ g, c * c * (1 / q * M f ^ q + 1 / q * M g ^ q + 1 / (r : ℝ) * I f g ^ r) :=
    Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun g _ =>
      mul_le_mul_of_nonneg_left (mal_young hq0 hr hqr (hM0 f) (hM0 g) (hI0 f g))
        (mul_nonneg hc0 hc0)
  have t1 : ∑ f, ∑ g : Fin n → Fin d, c * c * (1 / q * M f ^ q) = 1 / q * ∑ f, c * M f ^ q := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [show ∑ g : Fin n → Fin d, c * c * (1 / q * M f ^ q) =
        (∑ g : Fin n → Fin d, c) * (c * (1 / q * M f ^ q)) by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun g _ => by ring, hmass]
    ring
  have t2 : ∑ f : Fin n → Fin d, ∑ g, c * c * (1 / q * M g ^ q) = 1 / q * ∑ f, c * M f ^ q := by
    rw [Finset.sum_comm]; exact t1
  have t3 : ∑ f, ∑ g, c * c * (1 / (r : ℝ) * I f g ^ r) =
      1 / (r : ℝ) * ∑ f, ∑ g, c * c * I f g ^ r := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun g _ => by ring
  have hsplit : ∑ f, ∑ g, c * c * (1 / q * M f ^ q + 1 / q * M g ^ q + 1 / (r : ℝ) * I f g ^ r) =
      2 / q * ∑ f, c * M f ^ q + 1 / (r : ℝ) * ∑ f, ∑ g, c * c * I f g ^ r := by
    simp only [mul_add, Finset.sum_add_distrib]
    rw [t1, t2, t3]; ring
  -- (4) maximal moments
  have hmom : ∑ f, c * M f ^ q ≤ SCAng.maxMomentC 1 (2 + 2 * s) q :=
    hmax q hq0 hqb (actA ord d b' θ p) (fun _ => θ) (occA G ord d b' p)
      (mal_isHCDescent hd hord hdeg hb0 hbθ hθ hp hroot) n
  -- (5) intersection moments
  have hcc : ∑ f : Fin n → Fin d, ∑ g : Fin n → Fin d, c * c = 1 := by
    calc ∑ f : Fin n → Fin d, ∑ g : Fin n → Fin d, c * c
        = ∑ f : Fin n → Fin d, c * ∑ g : Fin n → Fin d, c := by simp only [Finset.mul_sum]
      _ = 1 := by rw [hmass]; simp only [mul_one]; exact hmass
  have hdesc : ∑ f, ∑ g, c * c * ((SCGreen.interCard (D f).reverse (D g).reverse).descFactorial r : ℝ)
      ≤ 1 * 1 * (((r.factorial : ℝ)) ^ 2 * B ^ r) := by
    have h := SCGreen.inter_factorial_gen hd1 hB (mal_prefixDom (G := G) hd1 hord n hp)
      (mal_prefixDom (G := G) hd1 hord n hp) r
    rw [mal_interGen] at h
    exact h
  have hint : ∑ f, ∑ g, c * c * I f g ^ r ≤
      2 ^ r * (((r.factorial : ℝ)) ^ 2 * B ^ r) + (2 * (r : ℝ)) ^ r := by
    calc ∑ f, ∑ g, c * c * I f g ^ r
        ≤ ∑ f, ∑ g, c * c * (2 ^ r *
            ((SCGreen.interCard (D f).reverse (D g).reverse).descFactorial r : ℝ) +
              (2 * (r : ℝ)) ^ r) :=
          Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun g _ =>
            mul_le_mul_of_nonneg_left (SCGreen.pow_le_descFactorial r _) (mul_nonneg hc0 hc0)
      _ = 2 ^ r * ∑ f, ∑ g, c * c *
            ((SCGreen.interCard (D f).reverse (D g).reverse).descFactorial r : ℝ) +
          (2 * (r : ℝ)) ^ r * ∑ f : Fin n → Fin d, ∑ g : Fin n → Fin d, c * c := by
          simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1
          · exact Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => by ring
          · exact Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => by ring
      _ ≤ 2 ^ r * (1 * 1 * (((r.factorial : ℝ)) ^ 2 * B ^ r)) + (2 * (r : ℝ)) ^ r * 1 := by
          rw [hcc]
          have := mul_le_mul_of_nonneg_left hdesc (show (0 : ℝ) ≤ 2 ^ r by positivity)
          linarith
      _ = _ := by ring
  calc ∑ z, RowA G ord d b' θ n p z ^ 2
      ≤ ∑ f, ∑ g, c * c * (1 / q * M f ^ q + 1 / q * M g ^ q + 1 / (r : ℝ) * I f g ^ r) :=
        hsq.trans hyoung
    _ = 2 / q * ∑ f, c * M f ^ q + 1 / (r : ℝ) * ∑ f, ∑ g, c * c * I f g ^ r := hsplit
    _ ≤ _ := by
        have hq' : 0 ≤ 2 / q := by positivity
        have hr' : 0 ≤ 1 / (r : ℝ) := by positivity
        exact add_le_add (mul_le_mul_of_nonneg_left hmom hq') (mul_le_mul_of_nonneg_left hint hr')

end dary

/-! ### The root step and the theorem -/

section main

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ord : Finset V → V → List V} {d : ℕ}

/-- Summing a filtered list over the lengths below `m` drops only nonnegative terms. -/
private theorem mal_sum_len_le {β : Type*} (F : List β → ℝ) (hF : ∀ a, 0 ≤ F a) (m : ℕ) :
    ∀ L : List (List β),
      ∑ l ∈ range m, ((L.filter (fun a => a.length = l)).map F).sum ≤ (L.map F).sum
  | [] => by simp
  | a :: L => by
    have e : ∀ l, (((a :: L).filter (fun a => a.length = l)).map F).sum =
        (if a.length = l then F a else 0) + ((L.filter (fun a => a.length = l)).map F).sum := by
      intro l; by_cases h : a.length = l <;> simp [h]
    rw [Finset.sum_congr rfl (fun l _ => e l), Finset.sum_add_distrib, List.map_cons,
      List.sum_cons]
    refine add_le_add ?_ (mal_sum_len_le F hF m L)
    rw [Finset.sum_ite_eq]
    split_ifs
    · exact le_rfl
    · exact hF a

/-- `Mrow` is the length-`l` part of the row of all descent paths. -/
private theorem mal_Mrow_eq (b : V → ℝ) (τ : ℝ) (ord : Finset V → V → List V) (T : Finset V)
    (x : V) (l : ℕ) (z : V) :
    Mrow G d b τ ord T x l z = (((SCGen.opaths ord T x z).filter (fun Γ => Γ.length = l)).map
      (Fw G d (bDisc b τ) (min τ 1) (T, x))).sum := by
  unfold Mrow
  congr 1
  refine List.map_congr_left fun Γ hΓ => ?_
  have hl : Γ.length = l := by simpa using (List.mem_filter.1 hΓ).2
  subst hl
  rfl

/-- **Root step**: the root has at most `d+1` children; `√(p p') ≤ 1`. -/
private theorem mal_root (hd : 1 ≤ d) {b' : V → ℝ} {θ : ℝ} (hb0 : ∀ v, 0 ≤ b' v)
    (hbl : ∀ v, b' v ≤ lamc d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (hord : SCGen.IsSlotOrder G ord) (n : ℕ) (p : Finset V × V) (z : V) :
    RowA G ord d b' θ (n + 1) p z ≤ oind (some p.2) z + Real.exp (SCAng.scH d * θ) *
      ∑ i : Fin (d + 1), (((kidsOf ord p)[(i : ℕ)]?).map
        (fun c => RowA G ord d b' θ n c z)).getD 0 := by
  have hE0 : 0 ≤ Real.exp (SCAng.scH d * θ) := (Real.exp_pos _).le
  have hS0 : 0 ≤ ∑ i : Fin (d + 1), (((kidsOf ord p)[(i : ℕ)]?).map
      (fun c => RowA G ord d b' θ n c z)).getD 0 := by
    refine Finset.sum_nonneg fun i _ => ?_
    cases (kidsOf ord p)[(i : ℕ)]? with
    | none => exact le_rfl
    | some c => exact mal_RowA_nonneg n c z
  have hlen : (kidsOf ord p).length ≤ d + 1 := by
    rw [SCGen.length_kids, ← List.toFinset_card_of_nodup (hord p.1 p.2).1]
    have hs : (ord p.1 p.2).toFinset ⊆ G.neighborFinset p.2 := by
      intro u hu
      rw [List.mem_toFinset, (hord p.1 p.2).2 u] at hu
      exact (G.mem_neighborFinset _ _).2 hu.2.2
    exact (card_le_card hs).trans ((G.card_neighborFinset_eq_degree p.2).le.trans (hdeg p.2))
  rw [mal_row_succ hd]
  split_ifs with hz
  · subst hz
    have : oind (some p.2) p.2 = 1 := by simp [oind]
    rw [this]
    nlinarith
  · have hu : oind (some p.2) z = 0 := by simp [oind, hz]
    rw [hu, zero_add, ← mal_sum_fin_pad _ _ hlen, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    cases h : (kidsOf ord p)[(i : ℕ)]? with
    | none => simp
    | some c =>
      simp only [Option.map_some, Option.getD_some]
      have hocc1 : ∀ (R : Finset V) (v : V), SCGen.occf G b' R v ≤ 1 := by
        intro R v
        rw [mal_occ_eq hb0]
        have : 0 ≤ SCGen.vacf G b' R v := by
          unfold SCGen.vacf
          exact div_nonneg (zero_le_one.trans (SCGen.one_le_Zf hb0 _))
            (zero_le_one.trans (SCGen.one_le_Zf hb0 _))
        linarith
      have hc1 : SCGen.occf G b' p.1 p.2 * SCGen.occf G b' c.1 c.2 ≤ 1 :=
        mul_le_one₀ (hocc1 _ _) (mal_occ_bounds (G := G) hb0 hbl c.1 c.2).1 (hocc1 _ _)
      have hsq : Real.sqrt (SCGen.occf G b' p.1 p.2 * SCGen.occf G b' c.1 c.2) ≤ 1 := by
        rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
        exact Real.sqrt_le_sqrt hc1
      have hR := mal_RowA_nonneg (G := G) (ord := ord) (d := d) (b' := b') (θ := θ) n c z
      calc Real.exp (SCAng.scH d * θ) *
            Real.sqrt (SCGen.occf G b' p.1 p.2 * SCGen.occf G b' c.1 c.2) * RowA G ord d b' θ n c z
          ≤ Real.exp (SCAng.scH d * θ) * 1 * RowA G ord d b' θ n c z := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hE0) hR
        _ = _ := by ring

end main

/-! ### The node theorem -/

/-- **[ALL-LENGTH ROW]** (clocks.md §2: "Over all lengths together the uninflated row has bounded
Euclidean norm. Indeed its squared norm is at most a constant times the expectation on two
independent stopped walks of the product of their maximal weights times the number of common
vertices. Use Hölder with the intersection moments and an exponent strictly above two for the
maximal weights"; exterior.tex Lemma `descend`: "Each row of `Σ_{l≥0} M_l` has bounded Euclidean
norm when the lengths use one common descent"). Lengths `< |V|` are all lengths. -/
theorem mrow_allLen {d : ℕ} (hd : 2 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (κ : DescCfg V) (x : V), κ.Valid G d x →
        ∑ z, (∑ l ∈ range (Fintype.card V), Mrow G d κ.b κ.τ κ.ord κ.T x l z) ^ 2 ≤ C := by
  have hd1 : 1 ≤ d := by omega
  have hlc := lamc_pos hd
  have hp0 : (0 : ℝ) ≤ lamc d / (1 + lamc d) := by positivity
  have hp1 : lamc d / (1 + lamc d) < 1 := by rw [div_lt_one (by linarith)]; linarith
  obtain ⟨s, hs, hmax0⟩ := SCAng.angPower_hc_max_desc hd hp0 hp1
  obtain ⟨B0, hB0⟩ := Walks.green_square_sum.{0} d hd
  set B : ℝ := max B0 0 with hBdef
  have hB0' : 0 ≤ B := le_max_right _ _
  -- the exponents: `r ∈ ℕ`, `q = 2r/(r-1) ∈ (2, 2+2s)`, `2/q + 1/r = 1`
  set r : ℕ := ⌈1 / s⌉₊ + 2 with hrdef
  have hr : 0 < r := by omega
  have hr2 : (2 : ℝ) ≤ r := by rw [hrdef]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈1 / s⌉₊]
  have hr1 : (0 : ℝ) < (r : ℝ) - 1 := by linarith
  set q : ℝ := 2 * r / ((r : ℝ) - 1) with hqdef
  have hq0 : 0 < q := by positivity
  have hceil : 1 / s ≤ (⌈1 / s⌉₊ : ℝ) := Nat.le_ceil _
  have hqb : q < 2 + 2 * s := by
    rw [hqdef, div_lt_iff₀ hr1]
    have hrm : (r : ℝ) - 1 = (⌈1 / s⌉₊ : ℝ) + 1 := by rw [hrdef]; push_cast; ring
    have h1 : 1 < s * ((r : ℝ) - 1) := by
      rw [hrm]
      have : s * (1 / s) = 1 := by field_simp
      nlinarith
    nlinarith
  have hqr : 2 / q + 1 / (r : ℝ) = 1 := by
    rw [hqdef]
    have hr0 : (r : ℝ) ≠ 0 := by linarith
    field_simp
    ring
  set C₁ : ℝ := 2 / q * SCAng.maxMomentC 1 (2 + 2 * s) q +
    1 / (r : ℝ) * (2 ^ r * (((r.factorial : ℝ)) ^ 2 * B ^ r) + (2 * (r : ℝ)) ^ r) with hC₁
  have hC₁0 : 0 ≤ C₁ := by
    have hm : 0 ≤ SCAng.maxMomentC 1 (2 + 2 * s) q := by
      unfold SCAng.maxMomentC
      have : (2 : ℝ) ^ (q - (2 + 2 * s)) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
      exact div_nonneg (by positivity) (by linarith)
    positivity
  refine ⟨2 + 2 * Real.exp (SCAng.scH d) ^ 2 * ((d : ℝ) + 1) ^ 2 * C₁, by positivity, ?_⟩
  intro V _ _ G _ hdeg κ x hv
  obtain ⟨hxT, hb, hτ, hord⟩ := hv
  set b' : V → ℝ := bDisc κ.b κ.τ with hb'
  set θ : ℝ := min κ.τ 1 with hθdef
  have hθ : 0 ≤ θ := le_min hτ zero_le_one
  have hθ1 : θ ≤ 1 := min_le_right _ _
  have hb0 : ∀ v, 0 ≤ b' v := fun v => mul_nonneg (hb v).1 (Real.exp_pos _).le
  have hbθ : ∀ v, b' v * Real.exp θ ≤ lamc d := by
    intro v
    have : Real.exp (-κ.τ) * Real.exp θ ≤ 1 := by
      rw [← Real.exp_add, Real.exp_le_one_iff]; linarith [min_le_left κ.τ 1]
    calc b' v * Real.exp θ = κ.b v * (Real.exp (-κ.τ) * Real.exp θ) := by
          simp only [hb', bDisc]; ring
      _ ≤ κ.b v * 1 := mul_le_mul_of_nonneg_left this (hb v).1
      _ ≤ lamc d := by rw [mul_one]; exact (hb v).2
  have hbl : ∀ v, b' v ≤ lamc d := fun v =>
    le_trans (le_mul_of_one_le_right (hb0 v) (Real.one_le_exp hθ)) (hbθ v)
  have hmax : ∀ (q : ℝ), 0 < q → q < 2 + 2 * s → ∀ lam t occ : List (Fin d) → ℝ,
      SCAng.IsHCDescent d (lamc d / (1 + lamc d)) lam t occ → ∀ T : ℕ,
        ∑ f : Fin T → Fin d, ((d : ℝ)⁻¹) ^ T * SCAng.maxW (SCAng.hcW d t occ) (List.ofFn f) ^ q ≤
          SCAng.maxMomentC 1 (2 + 2 * s) q :=
    fun q hq hqb' => hmax0 (2 + 2 * s) (by linarith) le_rfl q hq hqb'
  have hB : ∀ y, ∑ y', Walks.greenFn G d y y' ^ 2 ≤ B := fun y =>
    (hB0 V G hdeg y).trans (le_max_left _ _)
  set E : ℝ := Real.exp (SCAng.scH d * θ) with hE
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hEle : E ≤ Real.exp (SCAng.scH d) := by
    rw [hE, Real.exp_le_exp]
    exact mul_le_of_le_one_right (SCAng.scH_pos hd).le hθ1
  set p : Finset V × V := (κ.T, x) with hpdef
  set n : ℕ := κ.T.card with hn
  set a : Fin (d + 1) → V → ℝ := fun i z =>
    (((kidsOf κ.ord p)[(i : ℕ)]?).map (fun c => RowA G κ.ord d b' θ n c z)).getD 0 with ha
  have ha0 : ∀ i z, 0 ≤ a i z := by
    intro i z
    simp only [ha]
    cases (kidsOf κ.ord p)[(i : ℕ)]? with
    | none => exact le_rfl
    | some c => exact mal_RowA_nonneg n c z
  have hai : ∀ i, ∑ z, a i z ^ 2 ≤ C₁ := by
    intro i
    simp only [ha]
    cases h : (kidsOf κ.ord p)[(i : ℕ)]? with
    | none => simpa using hC₁0
    | some c =>
      simp only [Option.map_some, Option.getD_some]
      have hc : c ∈ kidsOf κ.ord p := List.mem_of_getElem? h
      exact mal_dary hd hord hdeg hb0 hbθ hθ hmax hB hq0 hqb hr hqr n
        (mal_kid_mem hord hc).1 (mal_kid_len hord hdeg hc)
  -- the row of all lengths at the root
  have hrow : ∀ z, ∑ l ∈ range (Fintype.card V), Mrow G d κ.b κ.τ κ.ord κ.T x l z ≤
      oind (some x) z + E * ∑ i, a i z := by
    intro z
    simp only [mal_Mrow_eq]
    refine le_trans (mal_sum_len_le _ (fun Γ => mal_Fw_nonneg (G := G) (d := d) (b' := b')
      (θ := θ) p Γ) _ _) ?_
    exact mal_root hd1 hb0 hbl hdeg hord n p z
  have hrow0 : ∀ z, 0 ≤ ∑ l ∈ range (Fintype.card V), Mrow G d κ.b κ.τ κ.ord κ.T x l z := by
    intro z
    refine Finset.sum_nonneg fun l _ => ?_
    rw [mal_Mrow_eq]
    exact List.sum_nonneg fun y hy => by
      obtain ⟨Γ, _, rfl⟩ := List.mem_map.1 hy
      exact mal_Fw_nonneg p Γ
  have hu : ∑ z : V, oind (some x) z ^ 2 = 1 := by
    have e : ∀ z : V, oind (some x) z ^ 2 = if x = z then 1 else 0 := by
      intro z; by_cases h : x = z <;> simp [oind, h]
    rw [Finset.sum_congr rfl fun z _ => e z, Finset.sum_ite_eq, if_pos (Finset.mem_univ x)]
  have hcs : ∀ z, (∑ i, a i z) ^ 2 ≤ ((d : ℝ) + 1) * ∑ i, a i z ^ 2 := by
    intro z
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (d + 1)))) (f := fun i => a i z)
    simpa [Finset.card_univ, Fintype.card_fin] using this
  have hsum : ∑ i : Fin (d + 1), ∑ z, a i z ^ 2 ≤ ((d : ℝ) + 1) * C₁ := by
    calc ∑ i : Fin (d + 1), ∑ z, a i z ^ 2 ≤ ∑ _i : Fin (d + 1), C₁ :=
          Finset.sum_le_sum fun i _ => hai i
      _ = ((d : ℝ) + 1) * C₁ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have hX0 : 0 ≤ ∑ i : Fin (d + 1), ∑ z, a i z ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun z _ => sq_nonneg _
  calc ∑ z, (∑ l ∈ range (Fintype.card V), Mrow G d κ.b κ.τ κ.ord κ.T x l z) ^ 2
      ≤ ∑ z, (oind (some x) z + E * ∑ i, a i z) ^ 2 :=
        Finset.sum_le_sum fun z _ => pow_le_pow_left₀ (hrow0 z) (hrow z) 2
    _ ≤ ∑ z, (2 * oind (some x) z ^ 2 + 2 * E ^ 2 * (((d : ℝ) + 1) * ∑ i, a i z ^ 2)) := by
        refine Finset.sum_le_sum fun z _ => ?_
        have h1 := hcs z
        have h2 : 0 ≤ (oind (some x) z - E * ∑ i, a i z) ^ 2 := sq_nonneg _
        have h3 : 0 ≤ 2 * E ^ 2 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left h1 h3]
    _ = 2 * ∑ z : V, oind (some x) z ^ 2 +
          2 * E ^ 2 * ((d : ℝ) + 1) * ∑ i : Fin (d + 1), ∑ z, a i z ^ 2 := by
        have e1 : ∑ z : V, 2 * E ^ 2 * (((d : ℝ) + 1) * ∑ i, a i z ^ 2) =
            2 * E ^ 2 * ((d : ℝ) + 1) * ∑ z : V, ∑ i, a i z ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by ring
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, e1, Finset.sum_comm]
    _ ≤ 2 * 1 + 2 * Real.exp (SCAng.scH d) ^ 2 * ((d : ℝ) + 1) * (((d : ℝ) + 1) * C₁) := by
        rw [hu]
        have hE2 : E ^ 2 ≤ Real.exp (SCAng.scH d) ^ 2 := pow_le_pow_left₀ hE0 hEle 2
        have hd0 : (0 : ℝ) ≤ (d : ℝ) + 1 := by positivity
        have k1 : 2 * E ^ 2 * ((d : ℝ) + 1) * ∑ i : Fin (d + 1), ∑ z, a i z ^ 2 ≤
            2 * Real.exp (SCAng.scH d) ^ 2 * ((d : ℝ) + 1) * ∑ i : Fin (d + 1), ∑ z, a i z ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ hX0
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE2 (by norm_num)) hd0
        have k2 : 2 * Real.exp (SCAng.scH d) ^ 2 * ((d : ℝ) + 1) *
            ∑ i : Fin (d + 1), ∑ z, a i z ^ 2 ≤
            2 * Real.exp (SCAng.scH d) ^ 2 * ((d : ℝ) + 1) * (((d : ℝ) + 1) * C₁) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
        linarith
    _ = 2 + 2 * Real.exp (SCAng.scH d) ^ 2 * ((d : ℝ) + 1) ^ 2 * C₁ := by ring

/-- `NP.mrow_allLen` under the name requested by the prover task (same type, verbatim). -/
theorem mrow_allLen_proof {d : ℕ} (hd : 2 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (κ : DescCfg V) (x : V), κ.Valid G d x →
        ∑ z, (∑ l ∈ range (Fintype.card V), Mrow G d κ.b κ.τ κ.ord κ.T x l z) ^ 2 ≤ C :=
  mrow_allLen hd

/-- The node in its `Stmt` form (bridge check for the assembly). -/
theorem mrow_allLen_asStmt {d : ℕ} (hd : 2 ≤ d) : MrowAllLenStmt d := mrow_allLen hd

end NP

end SCClkRows
end CritFPTAS
