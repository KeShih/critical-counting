import CriticalCounting.Ising.Tail.Decode
import CriticalCounting.Ising.Proposal.Words
import CriticalCounting.Ising.RatioBounds

/-!
# The coefficient tail (2)

Section 1.2 of *Critical Ising and Hard-Core Counting: compact self-contained proof* states:

> ... Its older incoming predecessor is a different available nonbacktracking proposal, with
> probability at least `1/d`; it is rejected. The first outer-root return terminates. Therefore
> successive nonroot closures cost at most `(1 − 1/d)^{k−1}` in raw probability. Successful word
> cylinders are disjoint since they stop at the first outer-root return. The bounded endpoint
> `h`-factor gives
> $$ |[z^k] B_H(x)| \le 3d(1 − 1/d)^{k−1}. \qquad (2) $$
> One uses the uniform positive envelope also for signed parameters.

This file assembles the proof of (2) on the port expansion.

## Main results

* `Proposal.sum_trees_le` (**the weight comparison**): with the envelope weights `w` (internal
  edges `1`, external edges `1/d`), for every residual `U`, root `x` and `k`, the total envelope
  weight of the ordered trees of `k + 1` cycles rooted at `x` (orientations `orientT`, `rootT`) is
  at most `3d (1 − 1/d)^k`.  Proof: the weight of a tree is the weight of its spliced word, which is
  at most `3d` times the loose-root probability of the word (`rootWordProb_eq`, `h ≥ 1/d`); the
  words are distinct (`rword_inj`), form a prefix-free set (each stops at its only return to `x`),
  and each has exactly `k` forced letters, each costing at most `1 − 1/d` (the row bound and the
  alternative step of probability `≥ 1/d`); `Tail.sum_kProb_le` concludes.
* `Proposal.coeffTail_expand`: for the equality-port expansion of any weighted multigraph with
  injective port maps and `|t_e| ≤ 1/d` on the external edges, `CoeffTail (3d) (1 − 1/d)`.
* `portExpansion_coeffTail` (**the paper's (2)**): for a simple graph `G`, a port assignment into
  `Δ ≥ 2` ports and `|t_e| ≤ 1/(Δ − 1)`:
  `(portExpansion t P).CoeffTail (3 (Δ − 1)) (1 − 1/(Δ − 1))`.
* `portExpansion_algorithm_eps_of_oracle`: the end-to-end Ising algorithm theorem
  `portExpansion_algorithm_eps_of_coeffTail` with the hypothesis `CoeffTail` discharged; the only
  remaining hypothesis is the accuracy of the coefficient oracle.

## Deviations from the paper

* The bound is proved for `Δ ≥ 2` (`d ≥ 1`), and for the expansion of an arbitrary weighted
  multigraph with injective port maps; the paper states it for `Δ ≥ 3` and simple graphs.
* The trees are those of the context-dependent orientation (`CriticalCounting.Ising.Tail.Stack`);
  the coefficient does not depend on the orientation (`coeff_succ_Bser_eq_sum_treesD`).
* "Raw probability" is the product of proposal probabilities along a word from the loose root; the
  probabilistic step is the finite inequality `Tail.sum_kProb_le`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Ising

namespace Proposal

open WeightedMultigraph Tail

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {Δ : ℕ}
  (H : WeightedMultigraph V E) (pf ps : E → Fin Δ)

lemma isWalkW_iff (U : Finset (V × Fin Δ)) :
    ∀ (e : XDart V E Δ) fs, (H.expand Δ pf ps).IsWalkW U e fs ↔ IsWord H pf ps U e fs
  | _, [] => Iff.rfl
  | e, f :: fs => by
    rw [IsWalkW, IsWord, isWalkW_iff U f fs]
    rfl

lemma wordProb_eq_kProb (U : Finset (V × Fin Δ)) :
    ∀ (e : XDart V E Δ) fs,
      wordProb H pf ps U e fs = kProb (proposal H pf ps U) (proposal H pf ps U e) fs
  | _, [] => rfl
  | e, f :: fs => by rw [wordProb, kProb_cons, wordProb_eq_kProb U f fs]

lemma rootWordProb_eq_kProb (U : Finset (V × Fin Δ)) (x : V × Fin Δ) :
    ∀ fs, rootWordProb H pf ps U x fs = kProb (proposal H pf ps U) (rootLaw H pf ps U x) fs
  | [] => rfl
  | f :: fs => by rw [rootWordProb, kProb_cons, wordProb_eq_kProb]

/-- The envelope weights on the edges of the expansion: `1` on internal edges, `1/d` on external
edges. -/
def wEnv : (V × Fin (Δ - 1)) ⊕ E → ℝ := Sum.elim (fun _ => 1) (fun _ => 1 / dR Δ)

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
lemma w_eq_wEnv (f : XDart V E Δ) : w f = wEnv f.1 := by
  obtain ⟨p | e, b⟩ := f <;> rfl

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- Injective port maps make the expansion loopless. -/
lemma expand_isLoopless_of_inj (hinj : Function.Injective (H.endPort pf ps)) :
    (H.expand Δ pf ps).IsLoopless := by
  rintro (p | e) h
  · exact portLo_ne_portHi p h
  · have : H.endPort pf ps (Sum.inl e) = H.endPort pf ps (Sum.inr e) := h
    exact Sum.inl_ne_inr (hinj this)

/-- **A forced letter costs at most `1 − 1/d`.** If a different present forward nonbacktracking
step from `g` exists, then `P(g, f) ≤ 1 − 1/d` (row bound and `P ≥ 1/d` on present steps). -/
lemma proposal_le_of_alt (hΔ : 2 ≤ Δ) (hinj : Function.Injective (H.endPort pf ps))
    {U : Finset (V × Fin Δ)} {g f : XDart V E Δ} (h : (H.expand Δ pf ps).Alt U g f) :
    proposal H pf ps U g f ≤ 1 - 1 / dR Δ := by
  obtain ⟨b, hb, hbf⟩ := h
  have h1 := inv_le_proposal H pf ps hΔ U g b hb
  have h2 := row_sum_le H pf ps hΔ hinj U g
  have h3 : proposal H pf ps U g f + proposal H pf ps U g b ≤ ∑ f', proposal H pf ps U g f' := by
    rw [← sum_pair (Ne.symm hbf)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun i _ _ => proposal_nonneg H pf ps hΔ U g i)
  linarith

lemma forcedOK_of_forcedW (hΔ : 2 ≤ Δ) (hinj : Function.Injective (H.endPort pf ps))
    (x : V × Fin Δ) (U : Finset (V × Fin Δ)) :
    ∀ s g w, (H.expand Δ pf ps).ForcedW x U s g w →
      ((H.expand Δ pf ps).decoder x).ForcedOK (proposal H pf ps U) (1 - 1 / dR Δ) s
        (proposal H pf ps U g) w
  | _, _, [], _ => trivial
  | _, _, _ :: w, ⟨h1, h2⟩ =>
    ⟨fun f₀ hf₀ => ⟨(h1 f₀ hf₀).1, proposal_le_of_alt H pf ps hΔ hinj (h1 f₀ hf₀).2⟩,
      forcedOK_of_forcedW hΔ hinj x U _ _ w h2⟩

/-- **The weight comparison.** The total envelope weight of the ordered trees of `k + 1` cycles
rooted at `x` in the residual `U` is at most `3d (1 − 1/d)^k`. -/
theorem sum_trees_le (hΔ : 2 ≤ Δ) (hinj : Function.Injective (H.endPort pf ps))
    (U : Finset (V × Fin Δ)) (x : V × Fin Δ) (k : ℕ) :
    ∑ T ∈ (H.expand Δ pf ps).treesD (H.expand Δ pf ps).orientT (H.expand Δ pf ps).rootT U x k,
        (∏ e ∈ T.1, wEnv e) * T.2.weight wEnv ≤ 3 * dR Δ * (1 - 1 / dR Δ) ^ k := by
  set X := H.expand Δ pf ps with hX
  have hdeg : ∀ v, X.degree v ≤ 3 := H.degree_expand_le pf ps hinj
  have hloop : X.IsLoopless := expand_isLoopless_of_inj H pf ps hinj
  have hd := dR_pos (Δ := Δ) hΔ
  have hd1 := one_le_dR (Δ := Δ) hΔ
  set q : ℝ := 1 - 1 / dR Δ with hq
  have hq0 : 0 ≤ q := by
    rw [hq, sub_nonneg, div_le_one hd]; exact hd1
  have hq1 : q ≤ 1 := by
    rw [hq]; linarith [div_nonneg zero_le_one hd.le]
  set Tr := X.treesD X.orientT X.rootT U x k with hTr
  have hmem : ∀ T ∈ Tr, T.1 ∈ X.polymersThrough x U ∧
      X.IsStackD X.orientT (U.erase x) (X.rootT x T.1).tail T.2 ∧ T.2.size = k :=
    fun T hT => (X.mem_treesD X.orientT X.rootT).1 hT
  -- weight ≤ 3d · probability, tree by tree
  have hcmp : ∀ T ∈ Tr, (∏ e ∈ T.1, wEnv e) * T.2.weight wEnv ≤
      3 * dR Δ * rootWordProb H pf ps U x (X.rword x T) := by
    intro T hT
    obtain ⟨hC, hK, -⟩ := hmem T hT
    obtain ⟨d₀, rest, hw, ht, hh, hwalk, -, hwt⟩ := rword_props hdeg hloop wEnv hC hK
    have hxU : x ∈ U := subset_inside_iff.1 (mem_polymersThrough.1 hC).1
      (mem_polymersThrough.1 hC).2.2.1
    have hroot : IsRootWord H pf ps U x (d₀ :: rest) :=
      ⟨⟨ht, ht ▸ hxU, hh⟩, (isWalkW_iff H pf ps U d₀ rest).1 hwalk⟩
    have hww : wordWeight (X.rword x T) = (∏ e ∈ T.1, wEnv e) * T.2.weight wEnv := by
      rw [← hwt, wordWeight]
      congr 1
      exact List.map_congr_left fun f _ => w_eq_wEnv f
    rw [← hww, hw, rootWordProb_eq H pf ps hΔ U x d₀ rest hroot]
    set L := (d₀ :: rest).getLast (List.cons_ne_nil d₀ rest)
    have hL := inv_le_h (E := E) hΔ L
    have hW := wordWeight_nonneg (V := V) (E := E) hΔ (d₀ :: rest)
    calc wordWeight (d₀ :: rest) = 3 * dR Δ * (wordWeight (d₀ :: rest) * (1 / dR Δ / 3)) := by
          field_simp
      _ ≤ 3 * dR Δ * (wordWeight (d₀ :: rest) * (h L / 3)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hW) (by positivity)
          exact div_le_div_of_nonneg_right hL (by norm_num)
  -- the words are distinct
  have hinjW : Set.InjOn (X.rword x) Tr := by
    intro T₁ h₁ T₂ h₂ h
    obtain ⟨hC₁, hK₁, -⟩ := hmem T₁ h₁
    obtain ⟨hC₂, hK₂, -⟩ := hmem T₂ h₂
    exact rword_inj hdeg hloop hC₁ hK₁ hC₂ hK₂ h
  set S := Tr.image (X.rword x) with hS
  -- the cylinders are disjoint (prefix-free words)
  have hpf : ∀ w ∈ S, ∀ w' ∈ S, w <+: w' → w = w' := by
    intro w hw w' hw' hpre
    obtain ⟨T₁, h₁, rfl⟩ := mem_image.1 hw
    obtain ⟨T₂, h₂, rfl⟩ := mem_image.1 hw'
    obtain ⟨hC₁, hK₁, -⟩ := hmem T₁ h₁
    obtain ⟨hC₂, hK₂, -⟩ := hmem T₂ h₂
    obtain ⟨-, -, -, -, -, -, ⟨s₁, f₁, hs₁, hf₁, -⟩, -⟩ := rword_props hdeg hloop wEnv hC₁ hK₁
    obtain ⟨-, -, -, -, -, -, ⟨s₂, f₂, hs₂, -, hs₂R⟩, -⟩ := rword_props hdeg hloop wEnv hC₂ hK₂
    obtain ⟨t, ht⟩ := hpre
    rcases List.eq_nil_or_concat t with rfl | ⟨t', l, rfl⟩
    · simpa using ht
    · exfalso
      rw [hs₁, hs₂, List.concat_eq_append, ← List.append_assoc] at ht
      have hu := List.append_inj_left' ht rfl
      have : f₁ ∈ s₂ := by rw [← hu]; simp
      exact (mem_erase.1 (hs₂R f₁ this)).1 hf₁
  -- the probabilistic bound
  have hprob : ∑ w ∈ S, kProb (proposal H pf ps U) (rootLaw H pf ps U x) w ≤ q ^ k := by
    refine sum_kProb_le (proposal H pf ps U) (proposal_nonneg H pf ps hΔ U)
      (row_sum_le H pf ps hΔ hinj U) (X.decoder x) hq0 hq1 (S.sup List.length) S (some ([], none))
      (rootLaw H pf ps U x) k (rootLaw_nonneg H pf ps hΔ U x) (rootLaw_sum_le H pf ps hΔ hinj U x)
      (fun w hw => le_sup (f := List.length) hw) hpf ?_ ?_
    · intro w hw
      obtain ⟨T, hT, rfl⟩ := mem_image.1 hw
      obtain ⟨hC, hK, -⟩ := hmem T hT
      obtain ⟨d₀, rest, hrw, -⟩ := rword_props hdeg hloop wEnv hC hK
      have hF := (rword_decode hdeg hloop hC hK d₀).1
      rw [hrw] at hF ⊢
      exact ⟨fun _ h => by simp at h, forcedOK_of_forcedW H pf ps hΔ hinj x U _ _ _ hF.2⟩
    · intro w hw
      obtain ⟨T, hT, rfl⟩ := mem_image.1 hw
      obtain ⟨hC, hK, hk⟩ := hmem T hT
      obtain ⟨d₀, -⟩ := rword_props hdeg hloop wEnv hC hK
      rw [(rword_decode hdeg hloop hC hK d₀).2, hk]
  calc ∑ T ∈ Tr, (∏ e ∈ T.1, wEnv e) * T.2.weight wEnv
      ≤ ∑ T ∈ Tr, 3 * dR Δ * rootWordProb H pf ps U x (X.rword x T) := sum_le_sum hcmp
    _ = 3 * dR Δ * ∑ w ∈ S, rootWordProb H pf ps U x w := by
        rw [← mul_sum, sum_image hinjW]
    _ = 3 * dR Δ * ∑ w ∈ S, kProb (proposal H pf ps U) (rootLaw H pf ps U x) w := by
        simp only [rootWordProb_eq_kProb]
    _ ≤ 3 * dR Δ * q ^ k := mul_le_mul_of_nonneg_left hprob (by positivity)

/-- **The coefficient tail (2) on the equality-port expansion.** For any weighted multigraph `H`
with injective port maps into `Δ ≥ 2` ports and external parameters `|t_e| ≤ 1/d`, `d = Δ − 1`,
the expansion satisfies `|[z^k] B_{G̃[U]}(x)| ≤ 3d (1 − 1/d)^{k−1}` for every residual `U`, every
`x ∈ U` and every `k ≥ 1`. -/
theorem coeffTail_expand (hΔ : 2 ≤ Δ) (hinj : Function.Injective (H.endPort pf ps))
    (ht : ∀ e, |H.t e| ≤ 1 / dR Δ) :
    (H.expand Δ pf ps).CoeffTail (3 * dR Δ) (1 - 1 / dR Δ) := by
  intro U x _ k hk
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  set X := H.expand Δ pf ps
  have hdeg : ∀ v, X.degree v ≤ 3 := H.degree_expand_le pf ps hinj
  have hloop : X.IsLoopless := expand_isLoopless_of_inj H pf ps hinj
  have hw : ∀ e, |X.t e| ≤ wEnv e := by
    rintro (p | e)
    · simp [X, expand, wEnv]
    · exact ht e
  exact (X.abs_coeff_succ_Bser_le_treesD X.orientT X.rootT (isDOrient_orientT hdeg hloop)
    (isRootOrient_rootT hdeg hloop) wEnv hw U x k).trans (sum_trees_le H pf ps hΔ hinj U x k)

end Proposal

section PortExpansion

open WeightedMultigraph Proposal

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma dR_eq {Δ : ℕ} (hΔ : 1 ≤ Δ) : dR Δ = (Δ : ℝ) - 1 := by
  rw [dR, Nat.cast_sub hΔ, Nat.cast_one]

/-- **The paper's coefficient tail (2).** For a simple graph `G`, a port assignment `P` into
`Δ ≥ 2` ports and parameters `|t_e| ≤ 1/d` on the edges, `d = Δ − 1`, every residual `U` of the
port expansion `G̃`, every `x ∈ U` and every `k ≥ 1` satisfy
`|[z^k] B_{G̃[U]}(x)| ≤ 3d (1 − 1/d)^{k−1}`. -/
theorem portExpansion_coeffTail (t : Sym2 V → ℝ) {Δ : ℕ} (P : PortAssignment G Δ) (hΔ : 2 ≤ Δ)
    (ht : ∀ e ∈ G.edgeSet, |t e| ≤ 1 / ((Δ : ℝ) - 1)) :
    (portExpansion t P).CoeffTail (3 * ((Δ : ℝ) - 1)) (1 - 1 / ((Δ : ℝ) - 1)) := by
  have h := coeffTail_expand (ofSimpleGraph G t) (portFst P) (portSnd P) hΔ
    (endPort_injective t P) (fun e => by rw [dR_eq (by omega)]; exact ht e.1 e.2)
  rwa [dR_eq (by omega)] at h

variable (t : Sym2 V → ℝ) {Δ : ℕ} (P : PortAssignment G Δ) in
/-- **The Ising algorithm with the coefficient tail proved.** The end-to-end statement
`portExpansion_algorithm_eps_of_coeffTail` with its hypothesis `CoeffTail` discharged by
`portExpansion_coeffTail`: the only remaining hypothesis is the accuracy of the coefficient
oracle at the queried pairs. -/
theorem portExpansion_algorithm_eps_of_oracle [Nonempty V] (hΔ : 3 ≤ Δ)
    (ht : ∀ e ∈ G.edgeSet, |t e| ≤ 1 / ((Δ : ℝ) - 1))
    (orc : Finset (V × Fin Δ) → V × Fin Δ → ℕ → ℝ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (order : List (V × Fin Δ)) (hnd : order.Nodup) (hall : ∀ p, p ∈ order)
    (hacc : ∀ p ∈ queries univ order,
      OracleAccurate (portExpansion t P) orc
        (truncOrder ((Δ : ℝ) - 1) (Fintype.card V * Δ : ℕ) ε (ratioConst Δ))
        (oracleTol (truncOrder ((Δ : ℝ) - 1) (Fintype.card V * Δ : ℕ) ε (ratioConst Δ))
          (Fintype.card V * Δ : ℕ) ε (ratioConst Δ)) p.1 p.2) :
    0 < algorithm orc (truncOrder ((Δ : ℝ) - 1) (Fintype.card V * Δ : ℕ) ε (ratioConst Δ))
        order ∧
      |Real.log (algorithm orc
          (truncOrder ((Δ : ℝ) - 1) (Fintype.card V * Δ : ℕ) ε (ratioConst Δ)) order) -
        Real.log (ZSimple G t)| ≤ ε :=
  portExpansion_algorithm_eps_of_coeffTail t P hΔ ht
    (portExpansion_coeffTail t P (by omega) ht) orc hε hε1 order hnd hall hacc

end PortExpansion

end CriticalCounting.Ising
