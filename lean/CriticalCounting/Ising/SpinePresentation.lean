import CriticalCounting.Ising.Tail.Main

/-!
# A label and orientation invariant residual identity

The mathematical statement for a simple graph uses an arbitrary edge
representative. The algorithm accepts indexed edges in either direction;
the orientation below occurs in proofs alone. The identity is needed at
every residual, not just at the full vertex set.

Integration notes (review). Scope (review 2026-12-13). `residual`: relabeling/orientation invariance of ZPoly 1 U (spin-average proof). `Presents H pf ps t P` (weight-preserving bijection E ≃ G.edgeSet matching unordered port pairs) gives, for every residual, (H.expand).ZPoly 1 U = (portExpansion t P).ZPoly 1 U. It also gives RatioLB (H.expand) (ratioConst Δ) for Δ ≥ 3, (H.expand).Z = ZSimple G t, and |H.t| ≤ 1/dR Δ. Only z = 1 is transported: Bser coefficients and OracleAccurate (portExpansion t P) are NOT transported. Use the outer theorem on H.expand (algorithm_error_le_eps with Proposal.coeffTail_expand, Presents.bound/ratio/value) instead of portExpansion_algorithm_eps_of_oracle. That composition is unstated, and it also needs injectivity of H.endPort pf ps, which is not derived from Presents. The construction of a Presents witness from input arrays is open. `residual` is a generic multigraph lemma placed in Spine.Plan. No cost model. Review finding (major): Only ZPoly 1 values are transported, not the power series Bser. stored_query bounds coefficients of (G.expand Δ pf ps).Bser for the indexed graph, while OracleAccurate in portExpansion_algorithm_eps_of_oracle concerns (portExpansion t P).Bser. Presents gives no bridge between them. The workable route applies the outer theorem directly to H.expand, using Proposal.coeffTail_expand (needs injective H.endPort pf ps and Presents.bound), Presents.ratio and Presents.value. That theorem is not stated, and injectivity of H.endPort is not derived from Presents.


Update (integration 2026-12-13): the composition on H.expand is SpineCount.count_correct, and injectivity of H.endPort and the Presents witness are constructed from arrays in SpineArrays (`injective`, `assignment`). The open items above are closed.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-spine-presentation (sha256 3abb26a2...); rechecked here.
-/

open Finset
set_option linter.unusedSectionVars false
namespace CriticalCounting.Ising.Spine.Plan
open WeightedMultigraph

variable {V E F : Type} [Fintype V] [DecidableEq V] [Fintype E] [Fintype F]

def SameEdges (A : WeightedMultigraph V E) (B : WeightedMultigraph V F)
    (e : E ≃ F) : Prop :=
  ∀ i, A.t i = B.t (e i) ∧ s(A.fst i,A.snd i) = s(B.fst (e i),B.snd (e i))

theorem residual {A : WeightedMultigraph V E} {B : WeightedMultigraph V F}
    {e : E ≃ F} (h : SameEdges A B e) (U : Finset V) :
    A.ZPoly 1 U = B.ZPoly 1 U := by
  rw [ZPoly_one_eq_avg,ZPoly_one_eq_avg]
  refine congrArg (fun y => ((2:ℝ)^Fintype.card V)⁻¹ * y) (sum_congr rfl fun σ _ => ?_)
  refine prod_equiv e ?_ ?_
  · intro i
    rw [mem_inside,mem_inside]
    rcases Sym2.eq_iff.mp (h i).2 with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · rw [ha,hb]
    · rw [ha,hb,and_comm]
  · intro i _
    have hg := congrArg (pairSpin σ) (h i).2
    rw [pairSpin_mk,pairSpin_mk] at hg
    rw [edgeFactor,edgeFactor,(h i).1,mul_assoc,mul_assoc,hg]

variable {Δ : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : WeightedMultigraph V E} {pf ps : E → Fin Δ}
    {t : Sym2 V → ℝ} {P : PortAssignment G Δ}

def Presents (H : WeightedMultigraph V E) (pf ps : E → Fin Δ)
    (t : Sym2 V → ℝ) (P : PortAssignment G Δ) : Prop :=
  ∃ e : E ≃ G.edgeSet, ∀ i, H.t i = t (e i).val ∧
    s((H.fst i,pf i),(H.snd i,ps i)) =
      s(((e i).val.out.1,portFst P (e i)),((e i).val.out.2,portSnd P (e i)))

theorem Presents.residual_eq (h : Presents H pf ps t P) (U : Finset (V × Fin Δ)) :
    (H.expand Δ pf ps).ZPoly 1 U = (portExpansion t P).ZPoly 1 U := by
  obtain ⟨e,h⟩ := h
  refine residual (e := Equiv.sumCongr (Equiv.refl _) e) ?_ U
  rintro (i|i)
  · exact ⟨rfl,rfl⟩
  · exact h i

theorem Presents.ratio (h : Presents H pf ps t P) (hΔ : 3 ≤ Δ)
    (ht : ∀ f ∈ G.edgeSet, |t f| ≤ 1 / ((Δ:ℝ)-1))
    (U : Finset (V × Fin Δ)) (x : V × Fin Δ) :
    RatioLB (H.expand Δ pf ps) (ratioConst Δ) U x := by
  rw [RatioLB,h.residual_eq U,h.residual_eq (U.erase x)]
  exact portExpansion_ratioLB (P := P) hΔ ht U x

theorem Presents.value (h : Presents H pf ps t P) :
    (H.expand Δ pf ps).Z = ZSimple G t := by
  rw [Z_eq_ZEven_univ, ← ZPoly_one, h.residual_eq univ, ZPoly_one,
    ← Z_eq_ZEven_univ, Z_portExpansion]

theorem Presents.bound (h : Presents H pf ps t P)
    (ht : ∀ f ∈ G.edgeSet, |t f| ≤ 1 / ((Δ:ℝ)-1)) (hΔ : 1 ≤ Δ) :
    ∀ i, |H.t i| ≤ 1 / Proposal.dR Δ := by
  obtain ⟨e,h⟩ := h
  intro i
  rw [(h i).1,Proposal.dR,Nat.cast_sub hΔ,Nat.cast_one]
  exact ht _ (e i).property

end CriticalCounting.Ising.Spine.Plan
