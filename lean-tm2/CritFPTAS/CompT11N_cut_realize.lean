import CritFPTAS.CompT11Defs

/-!
# COMP-T11 node proofs: `kids_le`, `cut_realize` (`CompT11Nodes.lean:42, 51`)

Proofs of the frozen node statements `CompT11.N.kids_le` and `CompT11.N.cut_realize`, verbatim, as
`CompT11.N.kids_le_proof` and `CompT11.N.cut_realize_proof` (sources `cuts.md:3`, `projection.md:12`).
Imports `CompT11Defs` only (never `CompT11Nodes`).

* `kids_le_proof`: the used slots inject (`IsCut.kids_inj`) into the neighbours of the interior label
  other than its parent (or the predecessor `u` at the root: `IsCut.no_back`), so there are at most
  `deg − 1 ≤ d` of them.
* `cut_realize_proof`: the four `Realize` fields from `IsCut.{root_lab, adj, complete}`; the
  enumeration of used slots is complete by `kids_le_proof`.

Reused: `CompT11.{nodes_layT_t11, wordOf_cons_t11, slotOf_mem_t11, mem_usedL_t11, nodup_usedL_t11}`,
`SimpleGraph.{card_neighborFinset_eq_degree, mem_neighborFinset}`, `Finset.card_le_card_of_injOn`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.CompT11.N

open Finset CritFPTAS.Probe2Layout CritFPTAS.Probe2Layout.PTree CritFPTAS.SC.Proj
open CritFPTAS.SCCutsPre (Cut)
open CritFPTAS.CompT11

variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}

/-- `wordOf` along an appended slot. -/
theorem wordOf_append_t11 (T : Cut V (n + 1)) :
    ∀ (γ0 : List (Fin (n + 1 + 1))) (p : Pos n) (j : Fin (n + 1)),
      wordOf T γ0 (p ++ [j]) = (wordOf T γ0 p).bind fun γ => (slotOf T γ j).map fun k => γ ++ [k]
  | γ0, [], j => by
      show (slotOf T γ0 j).bind (fun i => wordOf T (γ0 ++ [i]) []) =
        (slotOf T γ0 j).map fun k => γ0 ++ [k]
      cases slotOf T γ0 j <;> rfl
  | γ0, i :: p, j => by
      rw [List.cons_append, wordOf_cons_t11, wordOf_cons_t11, Option.bind_assoc]
      congr 1
      funext k
      exact wordOf_append_t11 T (γ0 ++ [k]) p j

/-- **Node KIDS-LE**, frozen statement `CompT11Nodes.lean:42`. -/
theorem kids_le_proof (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ n + 1 + 1)
    {u x : V} {T : Cut V (n + 1)} (hux : G.Adj u x)
    (hcut : SCCutsPre.IsCut G (n + 1) x (some u) T) {γ : List (Fin (n + 1 + 1))} (hγ : γ ∈ T.S) :
    (usedL T γ).length ≤ n + 1 := by
  set U := univ.filter (fun i : Fin (n + 1 + 1) => γ ++ [i] ∈ T.S ∪ T.P) with hU
  have hlen : (usedL T γ).length = U.card := by
    rw [← List.toFinset_card_of_nodup (nodup_usedL_t11 T γ)]
    congr 1
    ext i
    rw [List.mem_toFinset, mem_usedL_t11, hU, Finset.mem_filter]
    simp
  obtain ⟨e, he, hne⟩ : ∃ e, G.Adj (T.lab γ) e ∧ ∀ i ∈ U, T.lab (γ ++ [i]) ≠ e := by
    by_cases h0 : γ = []
    · subst h0
      refine ⟨u, ?_, fun i hi => ?_⟩
      · rw [hcut.root_lab]; exact hux.symm
      · have hi' := (Finset.mem_filter.1 hi).2
        have hb := (hcut.no_back [] i hi').2 rfl
        intro h
        apply hb
        simp only [List.nil_append] at h
        rw [h]
    · refine ⟨T.lab γ.dropLast, ?_, fun i hi => ?_⟩
      · exact (hcut.adj γ (Finset.mem_union_left _ hγ) h0).symm
      · exact (hcut.no_back γ i (Finset.mem_filter.1 hi).2).1 h0
  have hmaps : Set.MapsTo (fun i => T.lab (γ ++ [i])) ↑U
      ↑((G.neighborFinset (T.lab γ)).erase e) := by
    intro i hi
    have hi' := (Finset.mem_filter.1 hi).2
    rw [Finset.mem_coe, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
    refine ⟨hne i hi, ?_⟩
    have h := hcut.adj (γ ++ [i]) hi' (by simp)
    rwa [List.dropLast_concat] at h
  have hinj : Set.InjOn (fun i => T.lab (γ ++ [i])) ↑U := by
    intro i hi j hj hij
    exact hcut.kids_inj γ i j (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 hj).2 hij
  have hcard := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).2 he),
    SimpleGraph.card_neighborFinset_eq_degree] at hcard
  have := hdeg (T.lab γ)
  omega

/-- **Node CUT-REALIZE**, frozen statement `CompT11Nodes.lean:51`. -/
theorem cut_realize_proof (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ n + 1 + 1) {u x : V} {T : Cut V (n + 1)} (hux : G.Adj u x)
    (hcut : SCCutsPre.IsCut G (n + 1) x (some u) T) :
    IsRealize G u (layT T) (layLab T) := by
  have hlab : ∀ {p : Pos n} {γ : List (Fin (n + 1 + 1))}, wordOf T [] p = some γ →
      layLab T p = some (T.lab γ) := by
    intro p γ h; unfold layLab; rw [h]; rfl
  refine ⟨fun p hp => ?_, fun x' hx' => ?_, fun p hp i v w hv hw => ?_,
    fun p hp v w hv hvw => ?_⟩
  · obtain ⟨γ, -, hw, -⟩ := nodes_layT_t11 T hp
    rw [hlab hw]; rfl
  · have h0 : layLab T [] = some x := by
      rw [hlab (rfl : wordOf T [] [] = some []), hcut.root_lab]
    rw [h0] at hx'
    obtain rfl := Option.some.inj hx'
    exact hux
  · obtain ⟨γ, hγS, hwp, -⟩ := nodes_layT_t11 T hp
    rw [hlab hwp] at hv
    have hv' : T.lab γ = v := Option.some.inj hv
    unfold layLab at hw
    rw [wordOf_append_t11, hwp, Option.bind_some] at hw
    cases hs : slotOf T γ i with
    | none => rw [hs] at hw; exact absurd hw (by simp)
    | some k =>
      rw [hs] at hw
      simp only [Option.map_some] at hw
      have hw' : T.lab (γ ++ [k]) = w := Option.some.inj hw
      have h := hcut.adj (γ ++ [k]) (slotOf_mem_t11 T hs) (by simp)
      rw [List.dropLast_concat, hv', hw'] at h
      exact h
  · obtain ⟨γ, hγS, hwp, hlen⟩ := nodes_layT_t11 T hp
    rw [hlab hwp] at hv
    have hv' : T.lab γ = v := Option.some.inj hv
    rw [← hv'] at hvw
    rcases hcut.complete γ hγS w hvw with ⟨hne, hwe⟩ | ⟨-, hu⟩ | ⟨k, hk, hkw⟩
    · right; left
      have hp0 : p ≠ [] := by
        rintro rfl
        exact hne (by simpa using hlen)
      refine ⟨hp0, ?_⟩
      have hsplit := List.dropLast_append_getLast hp0
      rw [← hsplit, wordOf_append_t11] at hwp
      obtain ⟨γ1, h1, h2⟩ := Option.bind_eq_some_iff.1 hwp
      obtain ⟨k, -, hk⟩ := Option.map_eq_some_iff.1 h2
      rw [hlab h1, hwe, ← hk, List.dropLast_concat]
    · left; exact (Option.some.inj hu).symm
    · right; right
      have hkU : k ∈ usedL T γ := (mem_usedL_t11 T).2 hk
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.1 hkU
      have hle := kids_le_proof G hdeg hux hcut hγS
      refine ⟨⟨idx, by omega⟩, ?_⟩
      have hs : slotOf T γ ⟨idx, by omega⟩ = some k := by
        unfold slotOf
        rw [List.getElem?_eq_getElem hidx, hget]
      unfold layLab
      rw [wordOf_append_t11, hwp, Option.bind_some, hs]
      simp [hkw]

end CritFPTAS.CompT11.N
