import CritFPTAS.SCCutsPreStmts

/-!
# CUTS-PRE node `cut_markov`: proof (`cut_markov_proof`, the frozen type `CutMarkovStmt`)

Frozen statement: `CritFPTAS.SCCutsPre.CutMarkovStmt` (`SCCutsPreStmts.lean:208`, sha256
`f6a23d61…`); template `N.cut_markov` (`SCCutsPreNodes.lean:100`); `may_assume`: none.

Source (cuts.md:3 with heat.md §4, "the boundary incidences are terminal leaves"): the spatial
Markov property of the hard-core law on a cut. Conditionally on the boundary spins `σ_B`, the
interior spins are the tree hard-core law on the free sites `SCHeat.pinS T.S T.P T.lab σ` (interior
words whose boundary children are all vacant), with activities `λ ∘ lab`.

## Proof

* **Coordinates** (`sum_split`). With `VS = lab(S)` (the interior labels, `lab` injective on `S`),
  every configuration `τ` is uniquely `ov J ρ` with `J ⊆ S` (the occupied interior words) and `ρ`
  vacant on `VS` (`Finset.sum_nbij'` on `S.powerset ×ˢ R`).
* **Induced tree** (`adj_iff_tree`). For interior words `γ, γ'`, `G.Adj (lab γ) (lab γ')` iff they
  are tree neighbours (`IsCut.adj`, `complete`, `inj`, `bdry_out`, `pre_out`, `par_mem`).
* **Cross edges** (`cross_iff`). If `pre` is not occupied, an occupied interior word `γ` has an
  occupied exterior neighbour iff some boundary child of `γ` is occupied, i.e. iff `γ ∉ pinS σ`
  (`complete`; boundary labels agree with `σ` on the fibre).
* **Weight factorization** (`weight_split`): on the fibre,
  `hcWeight G λ (ov J ρ) = f(J) · hcWeight G λ ρ` with `f(J) = 1{J ∈ indepSets (treeG) (pinS σ)}
  ∏_{γ∈J} λ(lab γ)`; if `pre = some b` is occupied both sides vanish (`λ_b = 0`).
* **Observable** (`rowObs_ov`): `rowObs T c₀ a₀ w (ov J ρ) = c₀ + linObs a₀ w J` (`[] ∈ S`, and
  `w_k ≠ 0 → [k] ∈ S`).
* **Ratio.** Numerator and denominator of `condE` factor as `(Σ_J f(J)h(J)) · (Σ_{ρ∈R, fibre}
  hcWeight ρ) / Z`; the positivity hypothesis makes the common factors nonzero, and
  `Σ_J f(J)h(J) = Σ_{I : Cfg (pinS σ)} wt I · h(I)` (`Finset.sum_coe_sort`, `Finset.sum_ite_mem`).

The hypotheses `∀ γ ∈ T.S, 0 < lam (T.lab γ)`, `0 ≤ lam` and `2 ≤ d` are not needed (the identity
holds for all real activities); `kids_inj`, `no_back` of `IsCut` are not used.

Reused (exact names): `CritFPTAS.SCProb.hcWeight`, `hcMu`, `occSet` (`SCProbDefs`);
`CritFPTAS.SCHeat.pinS`, `predObs`, `hcE`, `hcZ`, `wt`, `linObs`, `ind`, `treeG`, `Cfg`
(`SCHeatDefs`); `CritFPTAS.SCAn.Poisson.mem_indepSets_iff`, `hcWt` (`SCAnPoisson`);
`CritFPTAS.IsIndep`, `indepSets` (`PartitionFunction`); the pattern of
`CritFPTAS.SCProb.N.hc_transfer` (`snprobN_hc_transfer.lean`) and `SCHeat.N.cfg_split`
(`SCHeatN_cfg_split.lean`: `Finset.sum_nbij'`, `Finset.sum_coe_sort`); Mathlib
`Finset.sum_product'`, `Finset.sum_nbij'`, `Finset.prod_union`, `Finset.prod_image`,
`Finset.sum_ite_mem`, `Finset.sum_coe_sort`, `Finset.prod_eq_zero`, `Finset.sum_mul_sum`,
`List.dropLast_append_getLast`, `List.dropLast_concat`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CritFPTAS.SCCutsPre.N.cut_markov_aux

open CritFPTAS CritFPTAS.SCHeat CritFPTAS.SCAn.Poisson

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-- The interior labels `lab(S)`. -/
def VS (T : Cut V d) : Finset V := T.S.image T.lab

/-- The configuration with occupied interior words `J` and exterior part `ρ`. -/
def ov (T : Cut V d) (J : Finset (List (Fin (d + 1)))) (ρ : V → Bool) : V → Bool :=
  fun z => if z ∈ VS T then decide (z ∈ J.image T.lab) else ρ z

/-- The occupied interior words of `τ`. -/
def jOf (T : Cut V d) (τ : V → Bool) : Finset (List (Fin (d + 1))) :=
  T.S.filter (fun γ => τ (T.lab γ) = true)

/-- `τ` with the interior labels made vacant. -/
def reset (T : Cut V d) (τ : V → Bool) : V → Bool := fun z => if z ∈ VS T then false else τ z

/-- The exterior configurations: vacant on the interior labels. -/
def R (T : Cut V d) : Finset (V → Bool) := univ.filter (fun ρ => ∀ z ∈ VS T, ρ z = false)

lemma mem_VS {T : Cut V d} {γ : List (Fin (d + 1))} (h : γ ∈ T.S) : T.lab γ ∈ VS T :=
  mem_image_of_mem _ h

/-- `ov J ρ` at an interior label. -/
lemma ov_lab {T : Cut V d} (hinj : Set.InjOn T.lab (T.S : Set (List (Fin (d + 1)))))
    {J : Finset (List (Fin (d + 1)))} (hJ : J ⊆ T.S) (ρ : V → Bool) {γ : List (Fin (d + 1))}
    (hγ : γ ∈ T.S) : ov T J ρ (T.lab γ) = decide (γ ∈ J) := by
  unfold ov
  rw [if_pos (mem_VS hγ)]
  congr 1
  apply propext
  constructor
  · intro h
    obtain ⟨γ', hγ', he⟩ := mem_image.1 h
    have : γ' = γ := hinj (hJ hγ') hγ he
    exact this ▸ hγ'
  · intro h
    exact mem_image_of_mem _ h

/-- `ov J ρ` off the interior labels. -/
lemma ov_out {T : Cut V d} (J : Finset (List (Fin (d + 1)))) (ρ : V → Bool) {z : V}
    (hz : z ∉ VS T) : ov T J ρ z = ρ z := by
  unfold ov; rw [if_neg hz]

/-- **Coordinates**: every configuration is `ov J ρ` for a unique `J ⊆ S` and `ρ ∈ R`. -/
lemma sum_split (T : Cut V d) (hinj : Set.InjOn T.lab (T.S : Set (List (Fin (d + 1)))))
    (F : (V → Bool) → ℝ) :
    ∑ τ, F τ = ∑ J ∈ T.S.powerset, ∑ ρ ∈ R T, F (ov T J ρ) := by
  rw [← Finset.sum_product' T.S.powerset (R T) (fun J ρ => F (ov T J ρ))]
  symm
  refine Finset.sum_nbij' (fun p => ov T p.1 p.2) (fun τ => (jOf T τ, reset T τ)) ?_ ?_ ?_ ?_ ?_
  · intro p _; exact mem_univ _
  · intro τ _
    refine mem_product.2 ⟨mem_powerset.2 (filter_subset _ _), ?_⟩
    refine mem_filter.2 ⟨mem_univ _, fun z hz => ?_⟩
    simp [reset, hz]
  · rintro ⟨J, ρ⟩ hp
    obtain ⟨hJ, hρ⟩ := mem_product.1 hp
    have hJ' : J ⊆ T.S := mem_powerset.1 hJ
    have hρ' : ∀ z ∈ VS T, ρ z = false := (mem_filter.1 hρ).2
    simp only
    refine Prod.ext ?_ ?_
    · ext γ
      simp only [jOf, mem_filter]
      constructor
      · rintro ⟨hγ, h⟩
        rw [ov_lab hinj hJ' ρ hγ] at h
        simpa using h
      · intro h
        refine ⟨hJ' h, ?_⟩
        rw [ov_lab hinj hJ' ρ (hJ' h)]
        simpa using h
    · funext z
      simp only [reset]
      by_cases hz : z ∈ VS T
      · rw [if_pos hz, hρ' z hz]
      · rw [if_neg hz, ov_out J ρ hz]
  · intro τ _
    funext z
    simp only
    by_cases hz : z ∈ VS T
    · obtain ⟨γ, hγ, rfl⟩ := mem_image.1 hz
      have hJ : jOf T τ ⊆ T.S := filter_subset _ _
      rw [ov_lab hinj hJ _ hγ]
      simp [jOf, hγ]
    · rw [ov_out _ _ hz]
      simp [reset, hz]
  · intro p _; rfl

/-! ### The induced graph on the interior is the tree; cross edges -/

section graph

variable {G : SimpleGraph V} [DecidableRel G.Adj] {x : V} {pre : Option V} {T : Cut V d}

lemma nil_mem_S (hc : IsCut G d x pre T) : ([] : List (Fin (d + 1))) ∈ T.S := hc.root_mem

lemma nil_not_mem_P (hc : IsCut G d x pre T) : ([] : List (Fin (d + 1))) ∉ T.P :=
  fun h => Finset.disjoint_left.1 hc.disj hc.root_mem h

/-- Parent edges of interior/leaf words. -/
lemma adj_concat (hc : IsCut G d x pre T) {γ : List (Fin (d + 1))} {i : Fin (d + 1)}
    (h : γ ++ [i] ∈ T.S ∪ T.P) : G.Adj (T.lab γ) (T.lab (γ ++ [i])) := by
  have := hc.adj (γ ++ [i]) h (by simp)
  rwa [List.dropLast_concat] at this

/-- **Induced tree**: interior labels are adjacent iff the words are tree neighbours. -/
lemma adj_iff_tree (hc : IsCut G d x pre T) {γ γ' : List (Fin (d + 1))} (hγ : γ ∈ T.S)
    (hγ' : γ' ∈ T.S) : G.Adj (T.lab γ) (T.lab γ') ↔ (treeG (Fin (d + 1))).Adj γ γ' := by
  constructor
  · intro hadj
    rcases hc.complete γ hγ (T.lab γ') hadj with ⟨hne, he⟩ | ⟨hnil, hpre⟩ | ⟨i, hi, he⟩
    · have hpar : γ.dropLast ∈ T.S := hc.par_mem γ (mem_union_left _ hγ) hne
      have : γ' = γ.dropLast := hc.inj hγ' hpar he
      right
      refine ⟨γ.getLast hne, ?_⟩
      rw [this, List.dropLast_append_getLast]
    · exact absurd rfl (hc.pre_out _ hpre γ' hγ')
    · rcases mem_union.1 hi with hS | hP
      · left
        exact ⟨i, (hc.inj hS hγ' he).symm⟩
      · exact absurd he (hc.bdry_out _ hP γ' hγ')
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact adj_concat hc (mem_union_left _ hγ')
    · exact (adj_concat hc (mem_union_left _ hγ)).symm

/-- Independence of a union. -/
lemma isIndep_union_iff (A B : Finset V) :
    IsIndep G (A ∪ B) ↔ IsIndep G A ∧ IsIndep G B ∧ ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b := by
  constructor
  · intro h
    refine ⟨fun a ha b hb => h a (mem_union_left _ ha) b (mem_union_left _ hb),
      fun a ha b hb => h a (mem_union_right _ ha) b (mem_union_right _ hb),
      fun a ha b hb => h a (mem_union_left _ ha) b (mem_union_right _ hb)⟩
  · rintro ⟨hA, hB, hAB⟩ a ha b hb
    rcases mem_union.1 ha with ha | ha <;> rcases mem_union.1 hb with hb | hb
    · exact hA a ha b hb
    · exact hAB a ha b hb
    · exact fun h' => hAB b hb a ha h'.symm
    · exact hB a ha b hb

/-- Independence of interior labels = tree independence of the words. -/
lemma isIndep_image_iff (hc : IsCut G d x pre T) {J : Finset (List (Fin (d + 1)))}
    (hJ : J ⊆ T.S) : IsIndep G (J.image T.lab) ↔ IsIndep (treeG (Fin (d + 1))) J := by
  constructor
  · intro h γ hγ γ' hγ' hadj
    exact h _ (mem_image_of_mem _ hγ) _ (mem_image_of_mem _ hγ')
      ((adj_iff_tree hc (hJ hγ) (hJ hγ')).2 hadj)
  · intro h a ha b hb hadj
    obtain ⟨γ, hγ, rfl⟩ := mem_image.1 ha
    obtain ⟨γ', hγ', rfl⟩ := mem_image.1 hb
    exact h γ hγ γ' hγ' ((adj_iff_tree hc (hJ hγ) (hJ hγ')).1 hadj)

/-- **Cross edges**: if the excluded predecessor is not occupied, an occupied interior word has no
occupied exterior neighbour iff it is a free site under `σ`. -/
lemma cross_iff (hc : IsCut G d x pre T) (σ : V → Bool) {J : Finset (List (Fin (d + 1)))}
    (hJ : J ⊆ T.S) {ρ : V → Bool} (hρ : ∀ z ∈ VS T, ρ z = false)
    (hρB : ∀ z ∈ bdry d T, ρ z = σ z) (hpre : ∀ b, pre = some b → ρ b = false) :
    (∀ a ∈ J.image T.lab, ∀ b ∈ SCProb.occSet ρ, ¬ G.Adj a b) ↔
      J ⊆ pinS T.S T.P T.lab σ := by
  constructor
  · intro h γ hγJ
    refine mem_filter.2 ⟨hJ hγJ, fun γ' hγ' hpar => ?_⟩
    by_contra hσ
    have hσ' : σ (T.lab γ') = true := by simpa using hσ
    have hne : γ' ≠ [] := fun he => nil_not_mem_P hc (he ▸ hγ')
    have hadj := hc.adj γ' (mem_union_right _ hγ') hne
    rw [hpar] at hadj
    have hB : T.lab γ' ∈ bdry d T := mem_image_of_mem _ hγ'
    have hocc : T.lab γ' ∈ SCProb.occSet ρ := by
      simp [SCProb.occSet, hρB _ hB, hσ']
    exact h _ (mem_image_of_mem _ hγJ) _ hocc hadj
  · intro h a ha b hb hadj
    obtain ⟨γ, hγJ, rfl⟩ := mem_image.1 ha
    have hγ : γ ∈ T.S := hJ hγJ
    have hρb : ρ b = true := by simpa [SCProb.occSet] using hb
    rcases hc.complete γ hγ b hadj with ⟨hne, he⟩ | ⟨_, hpre'⟩ | ⟨i, hi, he⟩
    · have hpar : γ.dropLast ∈ T.S := hc.par_mem γ (mem_union_left _ hγ) hne
      have := hρ b (he ▸ mem_VS hpar)
      rw [this] at hρb; exact Bool.false_ne_true hρb
    · rw [hpre b hpre'] at hρb; exact Bool.false_ne_true hρb
    · rcases mem_union.1 hi with hS | hP
      · have := hρ b (he ▸ mem_VS hS)
        rw [this] at hρb; exact Bool.false_ne_true hρb
      · have hfree := (mem_filter.1 (h hγJ)).2 (γ ++ [i]) hP List.dropLast_concat
        have hB : T.lab (γ ++ [i]) ∈ bdry d T := mem_image_of_mem _ hP
        rw [← hρB _ hB, he, hρb] at hfree
        exact absurd hfree (by decide)

end graph

/-! ### Factorization of the weight on the fibre -/

section factor

variable {G : SimpleGraph V} [DecidableRel G.Adj] {x : V} {pre : Option V} {T : Cut V d}

/-- `f(J)`: the tree hard-core weight of `J` on the free sites `pinS σ`, activities `λ ∘ lab`. -/
def fW (T : Cut V d) (lam : V → ℝ) (σ : V → Bool) (J : Finset (List (Fin (d + 1)))) : ℝ :=
  if J ∈ indepSets (treeG (Fin (d + 1))) (pinS T.S T.P T.lab σ) then ∏ γ ∈ J, lam (T.lab γ)
  else 0

lemma occSet_ov {J : Finset (List (Fin (d + 1)))} (hJ : J ⊆ T.S) {ρ : V → Bool}
    (hρ : ∀ z ∈ VS T, ρ z = false) :
    SCProb.occSet (ov T J ρ) = J.image T.lab ∪ SCProb.occSet ρ := by
  ext z
  simp only [SCProb.occSet, mem_filter, mem_univ, true_and, mem_union]
  by_cases hz : z ∈ VS T
  · rw [hρ z hz]
    simp [ov, hz]
  · rw [ov_out J ρ hz]
    have : z ∉ J.image T.lab := fun h => hz (image_subset_image hJ h)
    simp [this]

lemma disj_ov {J : Finset (List (Fin (d + 1)))} (hJ : J ⊆ T.S) {ρ : V → Bool}
    (hρ : ∀ z ∈ VS T, ρ z = false) : Disjoint (J.image T.lab) (SCProb.occSet ρ) := by
  rw [disjoint_left]
  intro z hz hz'
  have : z ∈ VS T := image_subset_image hJ hz
  simp [SCProb.occSet, hρ z this] at hz'

lemma hcWeight_zero (lam : V → ℝ) {σ : V → Bool} {z : V} (hz : σ z = true) (hl : lam z = 0) :
    SCProb.hcWeight G lam σ = 0 := by
  unfold SCProb.hcWeight
  split_ifs
  · exact prod_eq_zero (by simp [SCProb.occSet, hz]) hl
  · rfl

/-- **Weight factorization** on the fibre: `hcWeight (ov J ρ) = f(J) · hcWeight ρ`. -/
lemma weight_split (hc : IsCut G d x pre T) (lam : V → ℝ) (hpre : ∀ b, pre = some b → lam b = 0)
    (σ : V → Bool) {J : Finset (List (Fin (d + 1)))} (hJ : J ⊆ T.S) {ρ : V → Bool}
    (hρ : ∀ z ∈ VS T, ρ z = false) (hρB : ∀ z ∈ bdry d T, ρ z = σ z) :
    SCProb.hcWeight G lam (ov T J ρ) = fW T lam σ J * SCProb.hcWeight G lam ρ := by
  by_cases hconf : ∃ b, pre = some b ∧ ρ b = true
  · obtain ⟨b, hb, hρb⟩ := hconf
    have hbV : b ∉ VS T := by
      intro h
      obtain ⟨γ, hγ, he⟩ := mem_image.1 h
      exact hc.pre_out b hb γ hγ he
    rw [hcWeight_zero lam hρb (hpre b hb), mul_zero]
    exact hcWeight_zero lam (by rw [ov_out J ρ hbV]; exact hρb) (hpre b hb)
  · have hpre' : ∀ b, pre = some b → ρ b = false := by
      intro b hb
      by_contra h
      exact hconf ⟨b, hb, by simpa using h⟩
    have hinjJ : Set.InjOn T.lab (J : Set (List (Fin (d + 1)))) :=
      hc.inj.mono (by exact_mod_cast hJ)
    have hiff : IsIndep G (J.image T.lab ∪ SCProb.occSet ρ) ↔
        J ∈ indepSets (treeG (Fin (d + 1))) (pinS T.S T.P T.lab σ) ∧
          IsIndep G (SCProb.occSet ρ) := by
      rw [isIndep_union_iff, isIndep_image_iff hc hJ, cross_iff hc σ hJ hρ hρB hpre',
        mem_indepSets_iff]
      tauto
    unfold SCProb.hcWeight fW
    rw [occSet_ov hJ hρ, prod_union (disj_ov hJ hρ), prod_image hinjJ]
    by_cases h1 : J ∈ indepSets (treeG (Fin (d + 1))) (pinS T.S T.P T.lab σ) <;>
      by_cases h2 : IsIndep G (SCProb.occSet ρ)
    · rw [if_pos (hiff.2 ⟨h1, h2⟩), if_pos h1, if_pos h2]
    · rw [if_neg (fun h => h2 (hiff.1 h).2), if_pos h1, if_neg h2, mul_zero]
    · rw [if_neg (fun h => h1 (hiff.1 h).1), if_neg h1, zero_mul]
    · rw [if_neg (fun h => h1 (hiff.1 h).1), if_neg h1, zero_mul]

/-- **The observable** read through `lab`: `rowObs T c₀ a₀ w (ov J ρ) = c₀ + linObs a₀ w J`. -/
lemma rowObs_ov (hc : IsCut G d x pre T) (c0 a0 : ℝ) (w : Fin (d + 1) → ℝ)
    (hw : ∀ k, w k ≠ 0 → [k] ∈ T.S) {J : Finset (List (Fin (d + 1)))} (hJ : J ⊆ T.S)
    (ρ : V → Bool) : rowObs T c0 a0 w (ov T J ρ) = c0 + linObs a0 w J := by
  unfold rowObs linObs occB ind
  rw [ov_lab hc.inj hJ ρ hc.root_mem, add_assoc]
  congr 1
  congr 1
  · by_cases h : ([] : List (Fin (d + 1))) ∈ J <;> simp [h]
  · refine sum_congr rfl fun k _ => ?_
    by_cases hk : w k = 0
    · simp [hk]
    · rw [ov_lab hc.inj hJ ρ (hw k hk)]
      by_cases h : [k] ∈ J <;> simp [h]

/-- The fibre condition only sees the exterior part. -/
lemma fib_ov (hc : IsCut G d x pre T) (J : Finset (List (Fin (d + 1)))) (ρ σ : V → Bool) :
    (∀ z ∈ bdry d T, ov T J ρ z = σ z) ↔ (∀ z ∈ bdry d T, ρ z = σ z) := by
  have e : ∀ z ∈ bdry d T, ov T J ρ z = ρ z := by
    intro z hz
    apply ov_out
    intro h
    obtain ⟨γ, hγ, rfl⟩ := mem_image.1 hz
    obtain ⟨γ', hγ', he⟩ := mem_image.1 h
    exact hc.bdry_out γ hγ γ' hγ' he.symm
  constructor
  · intro h z hz
    rw [← e z hz]
    exact h z hz
  · intro h z hz
    rw [e z hz]
    exact h z hz

/-- **The fibre sum factors**: `Σ_{τ ∈ fibre} hcWeight τ · Y τ = (Σ_J f(J) h(J)) · (Σ_{ρ ∈ R,
fibre} hcWeight ρ)` whenever `Y (ov J ρ) = h J`. -/
lemma fib_sum (hc : IsCut G d x pre T) (lam : V → ℝ) (hpre : ∀ b, pre = some b → lam b = 0)
    (σ : V → Bool) (Y : (V → Bool) → ℝ) (h : Finset (List (Fin (d + 1))) → ℝ)
    (hY : ∀ J ⊆ T.S, ∀ ρ : V → Bool, Y (ov T J ρ) = h J) :
    ∑ τ, (if (∀ z ∈ bdry d T, τ z = σ z) then SCProb.hcWeight G lam τ * Y τ else 0) =
      (∑ J ∈ T.S.powerset, fW T lam σ J * h J) *
        ∑ ρ ∈ R T, (if (∀ z ∈ bdry d T, ρ z = σ z) then SCProb.hcWeight G lam ρ else 0) := by
  rw [sum_split T hc.inj, sum_mul]
  refine sum_congr rfl fun J hJ => ?_
  have hJ' : J ⊆ T.S := mem_powerset.1 hJ
  rw [mul_sum]
  refine sum_congr rfl fun ρ hρ => ?_
  have hρ' : ∀ z ∈ VS T, ρ z = false := (mem_filter.1 hρ).2
  by_cases hf : ∀ z ∈ bdry d T, ρ z = σ z
  · rw [if_pos ((fib_ov hc J ρ σ).2 hf), if_pos hf, weight_split hc lam hpre σ hJ' hρ' hf,
      hY J hJ' ρ]
    ring
  · rw [if_neg (fun h' => hf ((fib_ov hc J ρ σ).1 h')), if_neg hf, mul_zero]

/-- The `J`-sum is the tree Gibbs sum on the free sites `pinS σ`. -/
lemma sum_fW (lam : V → ℝ) (σ : V → Bool) (h : Finset (List (Fin (d + 1))) → ℝ) :
    ∑ J ∈ T.S.powerset, fW T lam σ J * h J =
      ∑ I : Cfg (pinS T.S T.P T.lab σ),
        wt (pinS T.S T.P T.lab σ) (fun γ => lam (T.lab γ)) I * h I.1 := by
  have hR : ∑ I : Cfg (pinS T.S T.P T.lab σ),
      wt (pinS T.S T.P T.lab σ) (fun γ => lam (T.lab γ)) I * h I.1 =
      ∑ I ∈ indepSets (treeG (Fin (d + 1))) (pinS T.S T.P T.lab σ),
        (∏ γ ∈ I, lam (T.lab γ)) * h I :=
    Finset.sum_coe_sort (indepSets (treeG (Fin (d + 1))) (pinS T.S T.P T.lab σ))
      (fun I => (∏ γ ∈ I, lam (T.lab γ)) * h I)
  rw [hR]
  have hsub : indepSets (treeG (Fin (d + 1))) (pinS T.S T.P T.lab σ) ⊆ T.S.powerset := by
    intro I hI
    exact mem_powerset.2 (((mem_indepSets_iff _).1 hI).1.trans (filter_subset _ _))
  have e : ∀ J ∈ T.S.powerset, fW T lam σ J * h J =
      if J ∈ indepSets (treeG (Fin (d + 1))) (pinS T.S T.P T.lab σ) then
        (∏ γ ∈ J, lam (T.lab γ)) * h J else 0 := by
    intro J _
    unfold fW
    split_ifs <;> simp
  rw [sum_congr rfl e, sum_ite_mem, inter_eq_right.2 hsub]

end factor

/-- **[CUT-MARKOV] proved, for every `d`** (no use of `2 ≤ d`). -/
theorem cut_markov_all (d : ℕ) : CutMarkovStmt d := by
  intro V _ _ G _ lam _ x pre T hc _ hpre c0 a0 w hw σ hpos
  -- the weights and the normalization
  set W : (V → Bool) → ℝ := SCProb.hcWeight G lam with hW
  set Zg : ℝ := ∑ τ, W τ with hZg
  have hmu : ∀ τ, SCProb.hcMu G lam τ = W τ / Zg := fun τ => rfl
  set gs : ℝ := ∑ ρ ∈ R T, (if (∀ z ∈ bdry d T, ρ z = σ z) then W ρ else 0) with hgs
  set Fs : ℝ := ∑ J ∈ T.S.powerset, fW T lam σ J * 1 with hFs
  set Ns : ℝ := ∑ J ∈ T.S.powerset, fW T lam σ J * (c0 + linObs a0 w J) with hNs
  -- the two fibre sums
  have hD : ∑ τ, (if (∀ z ∈ bdry d T, τ z = σ z) then W τ * 1 else 0) = Fs * gs :=
    fib_sum hc lam hpre σ (fun _ => 1) (fun _ => 1) (fun _ _ _ => rfl)
  have hN : ∑ τ, (if (∀ z ∈ bdry d T, τ z = σ z) then W τ * rowObs T c0 a0 w τ else 0) =
      Ns * gs :=
    fib_sum hc lam hpre σ (rowObs T c0 a0 w) (fun J => c0 + linObs a0 w J)
      (fun J hJ ρ => rowObs_ov hc c0 a0 w hw hJ ρ)
  -- the denominator of `condE` with `hcMu`
  have hden : ∑ τ, (if (∀ z ∈ bdry d T, τ z = σ z) then SCProb.hcMu G lam τ else 0) =
      Fs * gs / Zg := by
    rw [← hD, sum_div]
    refine sum_congr rfl fun τ _ => ?_
    rw [hmu]
    split_ifs <;> simp
  have hnum : ∑ τ, (if (∀ z ∈ bdry d T, τ z = σ z) then
      SCProb.hcMu G lam τ * rowObs T c0 a0 w τ else 0) = Ns * gs / Zg := by
    rw [← hN, sum_div]
    refine sum_congr rfl fun τ _ => ?_
    rw [hmu]
    split_ifs <;> ring
  rw [hden] at hpos
  have hZ : Zg ≠ 0 := by
    intro h; rw [h, div_zero] at hpos; exact lt_irrefl _ hpos
  have hFg : Fs * gs ≠ 0 := by
    intro h; rw [h, zero_div] at hpos; exact lt_irrefl _ hpos
  have hF : Fs ≠ 0 := left_ne_zero_of_mul hFg
  have hg : gs ≠ 0 := right_ne_zero_of_mul hFg
  -- the tree side
  have hZt : hcZ (pinS T.S T.P T.lab σ) (fun γ => lam (T.lab γ)) = Fs := by
    rw [hFs, sum_fW lam σ (fun _ => 1)]
    unfold hcZ
    simp only [mul_one]
  have hEt : (∑ I : Cfg (pinS T.S T.P T.lab σ),
      wt (pinS T.S T.P T.lab σ) (fun γ => lam (T.lab γ)) I * linObs a0 w I.1) =
      ∑ J ∈ T.S.powerset, fW T lam σ J * linObs a0 w J :=
    (sum_fW lam σ (linObs a0 w)).symm
  have hNs : Ns = c0 * Fs + ∑ J ∈ T.S.powerset, fW T lam σ J * linObs a0 w J := by
    rw [hNs, hFs, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun J _ => by ring
  unfold Mcut condE predObs hcE
  rw [hnum, hden, hZt, hEt, div_div_div_cancel_right₀ hZ, mul_div_mul_right _ _ hg, hNs,
    add_div, mul_div_assoc, div_self hF, mul_one]

end CritFPTAS.SCCutsPre.N.cut_markov_aux

namespace CritFPTAS.SCCutsPre.N

set_option linter.unusedVariables false in
/-- **NODE cut_markov proved** (the template `N.cut_markov`, `SCCutsPreNodes.lean:100`, verbatim
hypotheses and conclusion). -/
theorem cut_markov_proof {d : ℕ} (hd : 2 ≤ d) : CutMarkovStmt d :=
  cut_markov_aux.cut_markov_all d

end CritFPTAS.SCCutsPre.N
