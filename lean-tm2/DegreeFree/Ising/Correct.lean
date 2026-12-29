import DegreeFree.Ising.Input

/-!
The same function on all encoded inputs gives relative accuracy at
every admissible maximum degree, including both critical endpoints.
The complexity theorem for this function is a separate obligation.
-/
open Finset CriticalCounting.Threshold.Spin CriticalCounting.Ising
open CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Final

namespace FPTASBoth.Ising.Uniform

variable {n Δ : ℕ}

theorem sign_eq (b : Bool) : CriticalCounting.Threshold.Spin.sign b = - spin b := by
  cases b <;> simp [CriticalCounting.Threshold.Spin.sign, spin]

theorem normalized_eq_graph (x : Checked Δ) :
    Z univ (endpoints x) (coupling (interaction x.val)) /
      Z ∅ (endpoints x) (coupling (interaction x.val)) = (graph x).toReal.Z := by
  have he : Z ∅ (endpoints x) (coupling (interaction x.val)) =
      (2:ℝ)^Fintype.card (Fin x.val.1) := by
    simp [Z,weight,Config]
  rw [he,div_eq_inv_mul,WeightedMultigraph.Z,Z]
  congr 1
  refine sum_congr rfl fun σ _ => prod_congr rfl fun i _ => ?_
  simp only [WeightedMultigraph.edgeFactor,QMultigraph.toReal_t,QMultigraph.toReal_fst,
    QMultigraph.toReal_snd,pair,endpoints,sign_eq,neg_mul_neg,mul_assoc]
  rfl

theorem Z_congr {l l' : ℕ} (A : QMultigraph (Fin n) (Fin l))
    (B : QMultigraph (Fin n) (Fin l')) (h : l = l')
    (hrow : ∀ i : Fin l, ∀ j : Fin l', i.val = j.val →
      A.fst i = B.fst j ∧ A.snd i = B.snd j ∧ A.t i = B.t j) :
    A.toReal.Z = B.toReal.Z := by
  subst l'
  have h₁ : A.fst = B.fst := funext fun k => (hrow k k rfl).1
  have h₂ : A.snd = B.snd := funext fun k => (hrow k k rfl).2.1
  have h₃ : A.t = B.t := funext fun k => (hrow k k rfl).2.2
  have hab : A = B := by
    cases A
    cases B
    rw [QMultigraph.mk.injEq]
    exact ⟨h₁,h₂,h₃⟩
  rw [hab]

variable (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (β : Sym2 (Fin n) → ℚ) (q : ℕ)

theorem graph_eq (h : accepts Δ (ofGraph G β q) = true) :
    (graph ⟨ofGraph G β q,h⟩).toReal.Z =
      ZSimple G (fun e => (Paper.coupling (β e) : ℝ)) := by
  rw [← Z_simpleGraphQ G (fun e => Paper.coupling (β e))]
  refine Z_congr _ _ (List.length_map (row β)) ?_
  rintro ⟨i,hi⟩ ⟨j,hj⟩ hij
  change i = j at hij
  subst j
  refine ⟨Fin.ext ?_,Fin.ext ?_,?_⟩ <;>
    simp only [graph,ofGraph,List.getElem_map,row,simpleGraphQ,Fin.getElem_fin]

theorem no_loops (h : accepts Δ (ofGraph G β q) = true)
    (i : Ix (ofGraph G β q)) :
    (graph ⟨ofGraph G β q,h⟩).fst i ≠ (graph ⟨ofGraph G β q,h⟩).snd i := by
  have hr : (ofGraph G β q).2.1[i.val].1 < (ofGraph G β q).2.1[i.val].2.1 := by
    obtain ⟨u,v,hu,_,he⟩ := (mem_ofGraph G β q _).mp (List.getElem_mem i.isLt)
    rw [← he]
    exact hu
  exact fun he => hr.ne (congrArg Fin.val he)

theorem run_correct (hΔ : 3 ≤ Δ) (hd : G.maxDegree ≤ Δ)
    (hb : ∀ e ∈ G.edgeSet, ((Δ:ℚ)-2) / Δ ≤ β e ∧ β e ≤ (Δ:ℚ) / (Δ-2))
    (hq : 1 ≤ q) :
    0 < Paper.partition G β ∧
    |(run (ofGraph G β q):ℝ) / Paper.partition G β - 1| ≤ 1 / q := by
  have h := accepts_ofGraph G β q hd hb
  let x : Checked Δ := ⟨ofGraph G β q,h⟩
  have hs := no_loops G β q h
  have ha := normalized_accuracy (block_ge x.val) (valid_layout x hs) (feasible x hs)
    (admissible hΔ x) hq
  rw [normalized_eq_graph x,graph_eq G β q h] at ha
  have hp : ∀ e ∈ G.edgeSet, 0 < β e := fun e he => (Paper.coupling_bound hΔ (hb e he)).1
  have hf : 0 < Paper.prefactor G β := by
    apply mul_pos (by positivity)
    exact prod_pos fun e he => div_pos
      (add_pos (hp e (SimpleGraph.mem_edgeFinset.mp he)) zero_lt_one) (by norm_num)
  have hf' : (0:ℝ) < Paper.prefactor G β := by exact_mod_cast hf
  rw [Paper.partition_eq G β hp,run,factor_ofGraph,Rat.cast_mul,mul_div_mul_left _ _ hf'.ne']
  exact ⟨mul_pos hf' ha.1,ha.2⟩

#print axioms run_correct
end FPTASBoth.Ising.Uniform
