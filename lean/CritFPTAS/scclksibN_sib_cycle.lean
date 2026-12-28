import CritFPTAS.SCClkSibBasic

/-!
# scclksib node `sib_cycle` ([ROOT-CYCLE]): proof (sorry-free)

Frozen statement: `SCClkSibNodes.lean` (`N.sib_cycle`, v1, sha256 of the file `4d4ff376…c424d0`),
conclusion `SibCycleStmt d` (`SCClkSibDefs.lean` §6, sha256 `a5f540fc…c794d`). No `may_assume`
hypotheses. Main theorem: `NP.sib_cycle_proof` (alias `NP.sib_cycle`, the report convention).

Source (exterior.tex (rootcycle)): "For a single pivot `v`, adjoining the two edges gives
`G^{G−v}(i,i') ≤ d² c_G(v)` for distinct neighbors"; pathpairs.tex, last paragraph of the proof of
Lemma `pairmajor`: "All remaining nonzero products require a walk of bounded length in `H` from `i`
to `i'`. Removing loops and adjoining the two edges to `v` gives a bounded-length simple cycle
through `v`".

Proof. Write `H = restr G (univ.erase v)` (`G − v`).
* (`sibcyc_ext`) A path `p : H.Path i i'` gives the `G`-path `p ++ (i' v)` from `i` to `v`: every
  vertex of `p` lies in `univ.erase v` (`sibcyc_support_mem`, since `i ≠ v`), so `v ∉ p.support`.
  Its length is `|p| + 1`, which is `≥ 2` when `i ≠ i'`. The map is injective (`concat_inj`,
  `map_injective_of_injective`).
* (1) `G^H(i,i') = Σ_p d^{-|p|} = d Σ_p d^{-(|p|+1)} ≤ d·G_{[2,∞)}(i,v)` (injective image inside
  the length-`≥ 2` paths), and the `u = i` term of `cycleSum G d v = ½ Σ_{u ∼ v} d^{-1} G_{[2,∞)}(u,v)`
  gives `G_{[2,∞)}(i,v) ≤ 2d·c_G(v)`. Hence `C = 2d²` (the source's `d²`, up to the factor `2` of
  the unoriented normalization of `cycleSum`).
* (2) A walk of length `≤ L` from `i` to `i'` in `H` contains a path (`Walk.toPath`, `bypass`) of
  length `≤ L`; its extension is one term of `G_{[2,∞)}(i,v)` of weight `≥ d^{-(L+1)}`, so
  `c_G(v) ≥ d^{-(L+2)}/2 =: c > 0`.
No degree bound is used.

Reused (Mathlib): `SimpleGraph.Walk.mapLe`, `Walk.isPath_mapLe`, `Walk.support_mapLe_eq_support`,
`Walk.length_mapLe`, `Walk.IsPath.concat`, `Walk.length_concat`, `Walk.concat_inj`,
`Walk.map_injective_of_injective`, `Walk.toPath`, `Walk.length_bypass_le_length`,
`Walk.eq_of_length_eq_zero`, `Finset.sum_image`, `Finset.sum_le_sum_of_subset_of_nonneg`,
`Finset.single_le_sum`, `pow_le_pow_of_le_one`. (Root): `SCClkRows.restr`, `SCClkRows.restr_le`,
`Walks.greenFn`, `Walks.greenTail`, `Walks.greenTail_nonneg`, `CritFPTAS.cycleSum`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCClkSib
namespace NP

open Finset SimpleGraph SCClkRows

section sibcyc

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Every vertex of a walk of `G[T]` that starts in `T` lies in `T`. -/
theorem sibcyc_support_mem {T : Finset V} :
    ∀ {a b : V} (p : (restr G T).Walk a b), a ∈ T → ∀ z ∈ p.support, z ∈ T
  | _, _, .nil, ha, z, hz => by
      rw [Walk.support_nil, List.mem_singleton] at hz
      exact hz ▸ ha
  | _, _, .cons h p, ha, z, hz => by
      rw [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact ha
      · exact sibcyc_support_mem p h.2.2 z hz

/-- A path `i → i'` of `G − v` followed by the edge `i' v`: a path `i → v` of `G`
("adjoining the two edges to `v`"). -/
def sibcyc_ext {v i i' : V} (hi : G.Adj v i) (hi' : G.Adj v i')
    (p : (restr G (univ.erase v)).Path i i') : G.Path i v :=
  ⟨(p.1.mapLe (restr_le G _)).concat hi'.symm, by
    refine ((Walk.isPath_mapLe _).2 p.2).concat ?_ hi'.symm
    rw [Walk.support_mapLe_eq_support]
    intro hv
    have h := sibcyc_support_mem G p.1 (Finset.mem_erase.2 ⟨hi.ne.symm, Finset.mem_univ _⟩) v hv
    simp at h⟩

theorem sibcyc_ext_length {v i i' : V} (hi : G.Adj v i) (hi' : G.Adj v i')
    (p : (restr G (univ.erase v)).Path i i') :
    (sibcyc_ext G hi hi' p).1.length = p.1.length + 1 := by
  simp [sibcyc_ext, Walk.length_concat]

theorem sibcyc_ext_injective {v i i' : V} (hi : G.Adj v i) (hi' : G.Adj v i') :
    Function.Injective (sibcyc_ext G hi hi') := by
  intro p q hpq
  have h1 : (p.1.mapLe (restr_le G _)).concat hi'.symm =
      (q.1.mapLe (restr_le G _)).concat hi'.symm := congrArg Subtype.val hpq
  obtain ⟨_, h2⟩ := Walk.concat_inj h1
  rw [Walk.copy_rfl_rfl] at h2
  exact Subtype.ext (Walk.map_injective_of_injective Function.injective_id _ _ h2)

/-- A path between distinct vertices has positive length. -/
theorem sibcyc_length_pos {H : SimpleGraph V} {i i' : V} (hii : i ≠ i') (p : H.Walk i i') :
    1 ≤ p.length := by
  rcases Nat.eq_zero_or_pos p.length with h | h
  · exact absurd (Walk.eq_of_length_eq_zero h) hii
  · exact h

/-- The `u = i` term of `cycleSum`: `½ d^{-1} G_{[2,∞)}(i,v) ≤ c_G(v)` for `i ∼ v`. -/
theorem sibcyc_term_le (d : ℕ) {v i : V} (hi : G.Adj v i) :
    (1 / 2 : ℝ) * ((d : ℝ)⁻¹ * Walks.greenTail G d 2 i v) ≤ cycleSum G d v := by
  unfold cycleSum
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  exact Finset.single_le_sum (f := fun u => (d : ℝ)⁻¹ * Walks.greenTail G d 2 u v)
    (fun u _ => mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Walks.greenTail_nonneg G d 2 u v))
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)

/-- (1) `G^{G−v}(i,i') ≤ d·G_{[2,∞)}(i,v)` for distinct neighbours `i, i'` of `v`. -/
theorem sibcyc_green_le_tail {d : ℕ} (hd : 1 ≤ d) {v i i' : V} (hii : i ≠ i')
    (hi : G.Adj v i) (hi' : G.Adj v i') :
    Walks.greenFn (restr G (univ.erase v)) d i i' ≤ (d : ℝ) * Walks.greenTail G d 2 i v := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  set f := sibcyc_ext G hi hi'
  have hinj : Function.Injective f := sibcyc_ext_injective G hi hi'
  unfold Walks.greenFn Walks.greenTail
  have hterm : ∀ p : (restr G (univ.erase v)).Path i i',
      ((d : ℝ)⁻¹) ^ p.1.length = (d : ℝ) * ((d : ℝ)⁻¹) ^ (f p).1.length := by
    intro p
    rw [sibcyc_ext_length, pow_succ]
    field_simp
  rw [Finset.sum_congr rfl (fun p _ => hterm p), ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  calc ∑ p : (restr G (univ.erase v)).Path i i', ((d : ℝ)⁻¹) ^ (f p).1.length
      = ∑ q ∈ (univ : Finset ((restr G (univ.erase v)).Path i i')).image f,
          ((d : ℝ)⁻¹) ^ q.1.length := by
        rw [Finset.sum_image (fun p _ q _ hpq => hinj hpq)]
    _ ≤ ∑ q ∈ (univ : Finset (G.Path i v)).filter (fun q => 2 ≤ q.1.length),
          ((d : ℝ)⁻¹) ^ q.1.length := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_
          (fun q _ _ => pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _)
        intro q hq
        obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hq
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        rw [sibcyc_ext_length]
        have := sibcyc_length_pos hii p.1
        omega

/-- (2) A walk of length `≤ L` between distinct neighbours `i, i'` of `v` in `G − v` gives
`d^{-(L+1)} ≤ G_{[2,∞)}(i,v)`. -/
theorem sibcyc_tail_ge {d : ℕ} (hd : 1 ≤ d) {v i i' : V} (hii : i ≠ i')
    (hi : G.Adj v i) (hi' : G.Adj v i') (L : ℕ) (p : (restr G (univ.erase v)).Walk i i')
    (hp : p.length ≤ L) :
    ((d : ℝ)⁻¹) ^ (L + 1) ≤ Walks.greenTail G d 2 i v := by
  set q := sibcyc_ext G hi hi' p.toPath
  have hql : q.1.length = p.toPath.1.length + 1 := sibcyc_ext_length G hi hi' _
  have hle : p.toPath.1.length ≤ p.length := Walk.length_bypass_le_length p
  have hpos := sibcyc_length_pos hii p.toPath.1
  unfold Walks.greenTail
  have hmem : q ∈ (univ : Finset (G.Path i v)).filter (fun q => 2 ≤ q.1.length) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩
  have h1 : ((d : ℝ)⁻¹) ^ q.1.length ≤
      ∑ q ∈ (univ : Finset (G.Path i v)).filter (fun q => 2 ≤ q.1.length),
        ((d : ℝ)⁻¹) ^ q.1.length :=
    Finset.single_le_sum (f := fun q : G.Path i v => ((d : ℝ)⁻¹) ^ q.1.length)
      (fun _ _ => pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _) hmem
  refine le_trans ?_ h1
  have hd1 : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hd)
  exact pow_le_pow_of_le_one (inv_nonneg.2 (Nat.cast_nonneg _)) hd1 (by omega)

end sibcyc

/-- **[ROOT-CYCLE]** (exterior.tex (rootcycle): "For a single pivot `v`, adjoining the two edges
gives `Gr^{G−v}(i,i') ≤ d²c_G(v)` for distinct neighbors"; pathpairs.tex: "All remaining nonzero
products require a walk of bounded length in `H` from `i` to `i'`. Removing loops and adjoining the
two edges to `v` gives a bounded-length simple cycle through `v`"). Signature verbatim from the
frozen `N.sib_cycle` (`SCClkSibNodes.lean`). Constants: `C = 2d²`, `c_L = d^{-(L+2)}/2`. -/
theorem sib_cycle_proof {d : ℕ} (hd : 2 ≤ d) : SibCycleStmt d := by
  have hd1 : 1 ≤ d := by omega
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  refine ⟨⟨2 * (d : ℝ) ^ 2, by positivity, ?_⟩, ?_⟩
  · intro V _ _ G _ v i i' hii hi hi'
    have h1 := sibcyc_green_le_tail G hd1 hii hi hi'
    have h2 := sibcyc_term_le G d hi
    have h3 : Walks.greenTail G d 2 i v ≤ 2 * (d : ℝ) * cycleSum G d v := by
      have : (1 / 2 : ℝ) * ((d : ℝ)⁻¹ * Walks.greenTail G d 2 i v) * (2 * (d : ℝ)) =
          Walks.greenTail G d 2 i v := by
        field_simp
      rw [← this]
      have := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 2 * (d : ℝ))
      linarith
    calc Walks.greenFn (restr G (univ.erase v)) d i i'
        ≤ (d : ℝ) * Walks.greenTail G d 2 i v := h1
      _ ≤ (d : ℝ) * (2 * (d : ℝ) * cycleSum G d v) :=
          mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
      _ = 2 * (d : ℝ) ^ 2 * cycleSum G d v := by ring
  · intro L
    refine ⟨((d : ℝ)⁻¹) ^ (L + 2) / 2, by positivity, ?_⟩
    intro V _ _ G _ v i i' hii hi hi' p hp
    have h1 := sibcyc_tail_ge G hd1 hii hi hi' L p hp
    have h2 := sibcyc_term_le G d hi
    have hinv : (0 : ℝ) ≤ (d : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
    calc ((d : ℝ)⁻¹) ^ (L + 2) / 2 = (1 / 2 : ℝ) * ((d : ℝ)⁻¹ * ((d : ℝ)⁻¹) ^ (L + 1)) := by
          ring
      _ ≤ (1 / 2 : ℝ) * ((d : ℝ)⁻¹ * Walks.greenTail G d 2 i v) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact mul_le_mul_of_nonneg_left h1 hinv
      _ ≤ cycleSum G d v := h2

/-- The node under its plan name (report §12.1 convention `NP.<node>`). -/
theorem sib_cycle {d : ℕ} (hd : 2 ≤ d) : SibCycleStmt d := sib_cycle_proof hd

end NP
end SCClkSib
end CritFPTAS
