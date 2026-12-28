import CritFPTAS.SCArmsDefsPlan
import CritFPTAS.WalksPaths
import CritFPTAS.WalksCycleA

/-!
# SC-ARMS sub-node [A4G-ROOT] `a4g_root`: proof (`N.a4g_root_proof`, the frozen type `A4GRootStmt d`)

arms.md:64 "We have `G^H 1_X ≤ C` by counting a first attempt to return to the pivot set immediately
after each root visit". Frozen statement: `A4GRootStmt` (`SCArmsDefsPlan.lean:257`, sha256
`805de1f548c528563601b50dfcefbfb7fa00340f3f1ee38b9d4ba15f554049f8`); template theorem `a4g_root`
(`SCArmsSubNodes.lean:38`, sha256 `7465764b6183af37d13515022f0125483609196f3df26e1276347995f8f2c1e8`).
No `may_assume`: the theorem has no hypothesis besides `2 ≤ d`. The constant is `C = d + 1`.

**Proof.** Write `H = exH P l` (`G[S]` minus the path), `X = exX P l` (exterior vertices adjacent in
`G[S]` to the path) and `L = l.toFinset`.
1. By symmetry of `G` (`Walks.greenFn_symm`) and the path/list bridge (`Walks.sum_path_eq_sum_live`),
   `Σ_{i∈X} G^H(x,i) = Σ_{i∈X} Σ_{m live in H from x, head i} d^{-(|m|-1)}` (a live prefix is stored
   newest first, so `m = [i, …, x]` is the support of a simple path from `i` back to `x`).
2. For `i ∈ X` fix a pivot `piv i ∈ L` adjacent to `i` in `G[S]`. Every vertex of an `H`-chain whose
   head is off `L` is off `L` (`a4g_root_chain_off`), so `piv i :: m` is a live prefix from `x` in
   `G[S]` (the "first attempt to return to the pivot set immediately after the root visit"). It ends
   (newest vertex) at its first vertex of `L`; such prefixes form an antichain under extension.
3. The map `(i, m) ↦ piv i :: m` is injective (the tail gives `m`, its head gives `i`), and the
   stopped-walk weight of the image is `π(piv i :: m) = (d+1)⁻¹ d^{-(|m|-1)}`.
4. The Kraft bound for antichains of live prefixes in a graph of maximum degree `d + 1`
   (`Walks.sum_ext_le_of_antichain` at `τ = [x]`, with `G[S]` of maximum degree `≤ d+1` by
   `DirectedProblem.GS_degree_le`) gives total `π`-weight `≤ π([x]) = 1`, whence the sum is
   `≤ d + 1`.
The cases `x ∈ l` and `x ∉ S` need no separate treatment (then `x` is isolated in `H` and the only
live prefix from `x` in `H` is `[x]`, with `x ∉ X`).

Reuse (exact names): `Walks.greenFn_symm` (WalksDefs), `Walks.sum_path_eq_sum_live`,
`Walks.mem_liveSet`, `Walks.liveWt`, `Walks.liveWt_nonneg`, `Walks.IsLive` (WalksModel),
`Walks.singleton_live` (WalksPorts), `Walks.suffix_start` (WalksT4), `Walks.sum_ext_le_of_antichain`,
`Walks.liveWt_singleton` (WalksPaths), `Walks.sum_le_of_inj` (WalksCycleA),
`DirectedProblem.GS_degree_le` (ScaleLocal); Mathlib `Finset.sum_sigma'`, `List.isChain_cons_cons`,
`List.IsChain.cons_cons`, `List.IsChain.imp`, `List.getLast?_cons_cons`, `List.head?_eq_some_iff`.
All imports are root modules or the sorry-free plan module `SCArmsDefsPlan`. Helpers are prefixed
`a4g_root_`.
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace CritFPTAS
namespace SCArms
namespace N

open Finset SimpleGraph SCForest Walks

section a4g_root_helpers

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

/-- Every vertex of an `exH`-chain whose head is off the path is off the path (an `exH` edge has
both ends off the path). -/
lemma a4g_root_chain_off (P : DirectedProblem V d) (L : List V) :
    ∀ (t : List V) (a : V), (a :: t).IsChain (exH P L).Adj → a ∉ L.toFinset →
      ∀ y ∈ a :: t, y ∉ L.toFinset
  | [], a, _, ha, y, hy => by
      rw [List.mem_singleton] at hy
      rw [hy]; exact ha
  | b :: t, a, hc, ha, y, hy => by
      rw [List.isChain_cons_cons] at hc
      have hab : P.GS.Adj a b ∧ a ∉ L.toFinset ∧ b ∉ L.toFinset := hc.1
      rcases List.mem_cons.1 hy with rfl | hy
      · exact ha
      · exact a4g_root_chain_off P L t b hc.2 hab.2.2 y hy

/-- Weight bookkeeping: `d^{-(|m|-1)} = (d+1) π(p :: m)` for a nonempty `m`. -/
lemma a4g_root_wt (hd : 1 ≤ d) (p i : V) (t : List V) :
    ((d : ℝ)⁻¹) ^ ((i :: t).length - 1) = ((d : ℝ) + 1) * liveWt d (p :: i :: t) := by
  have hd0 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  unfold liveWt
  simp only [List.length_cons]
  rw [if_neg (by omega), show t.length + 1 + 1 - 2 = t.length + 1 - 1 by omega, ← mul_assoc,
    mul_inv_cancel₀ hd0.ne', one_mul]

end a4g_root_helpers

/-- **[A4G-ROOT]** (arms.md:64 "We have `G^H 1_X ≤ C` by counting a first attempt to return to the
pivot set immediately after each root visit"): `Σ_{i∈X} G^H(x,i) ≤ C` at every path `l`, with
`C = d + 1`. -/
theorem a4g_root_proof {d : ℕ} (hd : 2 ≤ d) : A4GRootStmt d := by
  refine ⟨(d : ℝ) + 1, by positivity, ?_⟩
  intro V _ _ P L x
  classical
  have hd1 : 1 ≤ d := by omega
  -- the roots: off the path and adjacent to it in `G[S]`
  have hX : ∀ i ∈ exX P L, i ∉ L.toFinset ∧ ∃ v ∈ L.toFinset, P.GS.Adj v i := fun i hi =>
    (Finset.mem_filter.1 hi).2
  -- a chosen pivot of each root
  let piv : V → V := fun i => if h : ∃ v ∈ L.toFinset, P.GS.Adj v i then h.choose else i
  have hpiv : ∀ i ∈ exX P L, piv i ∈ L.toFinset ∧ P.GS.Adj (piv i) i := by
    intro i hi
    have h := (hX i hi).2
    simp only [piv, dif_pos h]
    exact h.choose_spec
  -- step 1: Green sums as sums over live prefixes of `H`
  have h1 : ∀ i, greenFn (exH P L) d x i =
      ∑ m ∈ (liveSet (exH P L) x).filter (fun m => m.head? = some i),
        ((d : ℝ)⁻¹) ^ (m.length - 1) := by
    intro i
    rw [greenFn_symm]
    exact sum_path_eq_sum_live (exH P L) (fun n => ((d : ℝ)⁻¹) ^ n) i x
  -- the antichain: live prefixes of `G[S]` whose newest vertex is their only vertex on the path
  let Pf : List V → Prop := fun m =>
    (∃ v, m.head? = some v ∧ v ∈ L.toFinset) ∧ ∀ y ∈ m.tail, y ∉ L.toFinset
  have hP : ∀ m m' : List V, IsLive P.GS x m' → m <:+ m' → Pf m → Pf m' → m = m' := by
    rintro m m' - ⟨e, rfl⟩ ⟨⟨v, hv, hvL⟩, -⟩ ⟨-, ht⟩
    cases e with
    | nil => rfl
    | cons c e' =>
      exfalso
      have hvm : v ∈ m := List.mem_of_mem_head? hv
      exact ht v (by simp [hvm]) hvL
  have hK := sum_ext_le_of_antichain (G := P.GS) hd1 P.GS_degree_le x Pf hP [x]
    ((mem_liveSet P.GS).1 (singleton_live x))
  rw [liveWt_singleton] at hK
  -- step 2–3: the injection `(i, m) ↦ piv i :: m`
  have key : ∑ i ∈ exX P L, ∑ m ∈ (liveSet (exH P L) x).filter (fun m => m.head? = some i),
      ((d : ℝ)⁻¹) ^ (m.length - 1) ≤
      ∑ m' ∈ (liveSet P.GS x).filter (fun m => [x] <:+ m ∧ Pf m),
        ((d : ℝ) + 1) * liveWt d m' := by
    rw [Finset.sum_sigma']
    refine sum_le_of_inj (fun q => piv q.1 :: q.2) ?_ ?_ ?_ ?_
    · intro y _
      exact mul_nonneg (by positivity) (liveWt_nonneg d y)
    · rintro ⟨i, m⟩ hq
      rw [Finset.mem_sigma, Finset.mem_filter, mem_liveSet] at hq
      dsimp only at hq ⊢
      obtain ⟨hi, ⟨hlast, hnd, hch⟩, hh⟩ := hq
      obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 hh
      obtain ⟨hpL, hpadj⟩ := hpiv i hi
      have hoff := a4g_root_chain_off P L t i hch (hX i hi).1
      have hlive : IsLive P.GS x (piv i :: i :: t) := by
        refine ⟨?_, List.nodup_cons.2 ⟨fun hm => hoff _ hm hpL, hnd⟩, ?_⟩
        · rw [List.getLast?_cons_cons]; exact hlast
        · exact List.IsChain.cons_cons hpadj (hch.imp fun a b h => h.1)
      refine Finset.mem_filter.2 ⟨(mem_liveSet P.GS).2 hlive, suffix_start hlive, ?_, ?_⟩
      · exact ⟨piv i, rfl, hpL⟩
      · intro y hy
        exact hoff y hy
    · rintro ⟨i, m⟩ hq ⟨i', m'⟩ hq' he
      rw [Finset.mem_sigma, Finset.mem_filter] at hq hq'
      have hm : m = m' := (List.cons.inj he).2
      subst hm
      have hii : i = i' := Option.some.inj (hq.2.2.symm.trans hq'.2.2)
      subst hii
      rfl
    · rintro ⟨i, m⟩ hq
      rw [Finset.mem_sigma, Finset.mem_filter] at hq
      dsimp only at hq ⊢
      obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 hq.2.2
      exact le_of_eq (a4g_root_wt hd1 (piv i) i t)
  calc ∑ i ∈ exX P L, greenFn (exH P L) d x i
      = ∑ i ∈ exX P L, ∑ m ∈ (liveSet (exH P L) x).filter (fun m => m.head? = some i),
          ((d : ℝ)⁻¹) ^ (m.length - 1) := Finset.sum_congr rfl fun i _ => h1 i
    _ ≤ ∑ m' ∈ (liveSet P.GS x).filter (fun m => [x] <:+ m ∧ Pf m),
          ((d : ℝ) + 1) * liveWt d m' := key
    _ = ((d : ℝ) + 1) * ∑ m' ∈ (liveSet P.GS x).filter (fun m => [x] <:+ m ∧ Pf m),
          liveWt d m' := (Finset.mul_sum _ _ _).symm
    _ ≤ ((d : ℝ) + 1) * 1 := mul_le_mul_of_nonneg_left hK (by positivity)
    _ = (d : ℝ) + 1 := mul_one _

/-- **[A4G-ROOT]** under the plan signature (`scratch/scarms/plan/PlanSigs.lean`, no `may_assume`):
the same theorem as `a4g_root_proof`. -/
theorem a4g_root {d : ℕ} (hd : 2 ≤ d) : A4GRootStmt d := a4g_root_proof hd

end N
end SCArms
end CritFPTAS
