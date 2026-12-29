import FPTASBoth.Ising.Spec

/-! Exact agreement on every weighted graph with the equal-spin convention. -/

open CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Final

namespace FPTASBoth.Ising

theorem alg_congr {n l l' : ℕ}
    (A : QMultigraph (Fin n) (Fin l)) (B : QMultigraph (Fin n) (Fin l'))
    (Δ : ℕ) (ε : ℚ) (h : l = l')
    (hrow : ∀ i : Fin l, ∀ j : Fin l', i.val = j.val →
      A.fst i = B.fst j ∧ A.snd i = B.snd j ∧ A.t i = B.t j) :
    isingAlg A Δ ε = isingAlg B Δ ε := by
  subst l'
  have h₁ : A.fst = B.fst := funext fun k => (hrow k k rfl).1
  have h₂ : A.snd = B.snd := funext fun k => (hrow k k rfl).2.1
  have h₃ : A.t = B.t := funext fun k => (hrow k k rfl).2.2
  have hab : A = B := by
    cases A
    cases B
    rw [QMultigraph.mk.injEq]
    exact ⟨h₁, h₂, h₃⟩
  rw [hab]

variable {n Δ : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
  (β : Sym2 (Fin n) → ℚ) (m : ℕ)

theorem degree_ofGraph (v : Fin n) :
    degreeAt (ofGraph G β m).2.1 v.val = G.degree v := by
  change degreeAt ((simpleEdges G).map (row β)) v.val = _
  rw [degreeAt, List.map_map, ← Fin.sum_univ_fun_getElem,
    ← degree_simpleGraphQ G (fun _ => 0),
    CriticalCounting.Ising.WeightedMultigraph.degree_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply, ends, row, QMultigraph.toReal_fst,
    QMultigraph.toReal_snd, simpleGraphQ, Fin.getElem_fin, Fin.ext_iff]
  exact congrArg₂ Nat.add (ite_cond_congr rfl) (ite_cond_congr rfl)

theorem accepts_ofGraph (hd : G.maxDegree ≤ Δ)
    (hb : ∀ e ∈ G.edgeSet, ((Δ : ℚ) - 2) / Δ ≤ β e ∧ β e ≤ (Δ : ℚ) / (Δ - 2)) :
    accepts Δ (ofGraph G β m) = true := by
  apply (accepts_iff _ _).mpr
  constructor
  · intro r hr
    obtain ⟨i, j, _, ha, rfl⟩ := (mem_ofGraph G β m r).mp hr
    exact ⟨i.isLt, j.isLt, hb s(i,j) ha⟩
  · intro i hi
    exact (degree_ofGraph G β m ⟨i,hi⟩).le.trans
      ((G.degree_le_maxDegree ⟨i,hi⟩).trans hd)

theorem factor_ofGraph : factor (ofGraph G β m) = Paper.prefactor G β := by
  change 2 ^ n * (((simpleEdges G).map (row β)).map fun r => (r.2.2 + 1) / 2).prod = _
  rw [List.map_map, ← Fin.prod_univ_fun_getElem, Paper.prefactor]
  exact congrArg (fun q : ℚ => 2 ^ n * q) (prod_simpleEdges G
    ((fun r : Row => (r.2.2 + 1) / 2) ∘ row β)
    (fun e => (β e + 1) / 2) (fun _ _ _ => rfl))

theorem normalized_ofGraph (h : accepts Δ (ofGraph G β m) = true) :
    normalized Δ ⟨ofGraph G β m, h⟩ =
      isingSimple G (Paper.coupling ∘ β) Δ (eps m) := by
  unfold normalized isingSimple
  refine alg_congr _ _ _ _ (List.length_map (row β)) ?_
  rintro ⟨i,hi⟩ ⟨j,hj⟩ hij
  change i = j at hij
  subst j
  refine ⟨Fin.ext ?_, Fin.ext ?_, ?_⟩ <;>
    simp only [graph, ofGraph, List.getElem_map, row, simpleGraphQ, Fin.getElem_fin, Function.comp_apply]

theorem algorithm_ofGraph (hd : G.maxDegree ≤ Δ)
    (hb : ∀ e ∈ G.edgeSet, ((Δ : ℚ) - 2) / Δ ≤ β e ∧ β e ≤ (Δ : ℚ) / (Δ - 2)) :
    algorithm Δ (ofGraph G β m) = Paper.estimate G β Δ (eps m) := by
  have h := accepts_ofGraph G β m hd hb
  rw [algorithm, ite_eq_left h, factor_ofGraph, sanitize, dite_eq_left h,
    normalized_ofGraph G β m h, Paper.estimate]

theorem algorithm_correct (hΔ : 3 ≤ Δ) (hd : G.maxDegree ≤ Δ)
    (hb : ∀ e ∈ G.edgeSet, ((Δ : ℚ) - 2) / Δ ≤ β e ∧ β e ≤ (Δ : ℚ) / (Δ - 2))
    (hm : 1 ≤ m) :
    0 < Paper.partition G β ∧
      |(algorithm Δ (ofGraph G β m) : ℝ) / Paper.partition G β - 1| ≤ 1 / (m : ℝ) := by
  rw [algorithm_ofGraph G β m hd hb]
  obtain ⟨hp, he⟩ := Paper.estimate_correct G β hΔ hd hb (eps_pos m) (eps_lt_one hm)
  exact ⟨hp, he.trans (eps_le hm)⟩

#print axioms algorithm_ofGraph
#print axioms algorithm_correct
end FPTASBoth.Ising

