import DegreeFree.Order
import DegreeFree.Mass
import DegreeFree.Threshold.Scan

/-! Instantiating the one-position balance and pair bounds on actual graphs. -/

namespace CriticalCounting.Threshold.Spin.Order
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    {A : Finset E} {edge : E → V × V} {v : V} {d : ℕ}

def pairWeight (A : Finset E) (edge : E → V × V) (d : ℕ) (v : V) (e f : E) : ℝ :=
  Cplus (base A edge v) edge d (other v (edge e)) (other v (edge f)) / (d : ℝ)^2

theorem weight_sym (A : Finset E) (edge : E → V × V) (d : ℕ) (v : V) (e f : E) :
    pairWeight A edge d v e f = pairWeight A edge d v f e := by
  unfold pairWeight
  rw [Cplus_sym]

theorem weight_nonneg (hd : 2 ≤ d) (A : Finset E) (edge : E → V × V) (v : V) (e f : E) :
    0 ≤ pairWeight A edge d v e f := div_nonneg (Cplus_nonneg hd _ _ _ _) (sq_nonneg _)

variable (p : Order (star A edge v) d)

def cost (i : Fin d) (j : ℕ) : ℝ :=
  match p.read i j with
  | none => 0
  | some e => ∑ f ∈ p.remaining i (j+1), pairWeight A edge d v e f

def coeff (i : Fin d) (j : ℕ) : ℝ :=
  match p.read i j with
  | none => 0
  | some e => Cplus (p.graph i (j+1)) edge d v (other v (edge e)) / (d : ℝ)

def exitMass (i : Fin d) (j : ℕ) : ℝ :=
  match p.read i j with
  | none => 1
  | some e => B (p.graph i (j+1)) edge d (other v (edge e)) 0

def signed (t : E → ℝ) (i : Fin d) (j : ℕ) : ℝ :=
  match p.read i j with
  | none => 0
  | some e => t e * corr (p.graph i (j+1)) edge t (v,other v (edge e))

theorem dominated (hd : 2 ≤ d) {t : E → ℝ} (ht : ∀ e ∈ A, |t e| ≤ crit d e)
    (i : Fin d) (j : ℕ) : |p.signed t i j| ≤ p.coeff i j := by
  unfold signed coeff
  cases h : p.read i j with
  | none => simp
  | some e =>
    dsimp only
    have he := (mem_filter.mp ((p.find _ _ _).mp h).1).1
    have h1 := comparison (p.graph i (j+1)) edge (crit d) t (fun a _ => crit_lt hd a)
      (fun a ha => ht a (p.graph_subset _ _ ha)) (v, other v (edge e))
    rw [abs_mul]
    refine (mul_le_mul (ht _ he) h1 (abs_nonneg _) (crit_pos hd _).le).trans_eq ?_
    unfold Cplus crit
    ring

theorem pair_estimate (hd : 2 ≤ d) (hf : Feasible A edge d) (i : Fin d) (j : ℕ) :
    0 ≤ p.cost i j ∧ 5/8 * p.cost i j ≤ p.coeff i j ∧ p.coeff i j ≤ p.cost i j ∧
      ((d : ℝ)+1) * p.cost i j ≤ 1 := by
  unfold cost coeff
  cases h : p.read i j with
  | none => simp
  | some e =>
    have he := (mem_filter.mp ((p.find _ _ _).mp h).1).1
    have hy := (p.graph_ends h).ne (hf.simple e he)
    have hb (f : E) (hh : f ∈ p.remaining i (j+1)) :
        Ends (edge f) v (other v (edge f)) :=
      ends_other (mem_filter.mp (p.mem.mp hh).1).2
    have hs : Spokes (p.remaining i (j+1)) edge v (fun f => other v (edge f)) :=
      fun f hh => (hb f hh).pair_eq
    have hn : ∀ f ∈ p.remaining i (j+1), other v (edge f) ≠ v :=
      fun f hh => ((hb f hh).ne (hf.simple f (mem_filter.mp (p.mem.mp hh).1).1)).symm
    have hc := p.size i (j+1)
    exact star_pair (erase_star A edge v) hy hs hn (p.disjoint _ _) hd (by omega)

theorem restart (hd : 2 ≤ d) (hf : Feasible A edge d) (i : Fin d) (j : ℕ) :
    0 ≤ p.exitMass i j ∧ p.exitMass i j ≤ 1 := by
  unfold exitMass
  cases h : p.read i j with
  | none => simp
  | some e =>
    exact B_bound hd (hf.mono (p.graph_subset _ _)) (by rw [Nat.add_zero]; exact p.graph_next hf h)

theorem balance (hd : 2 ≤ d) (hf : Feasible A edge d) (i : Fin d) (j : ℕ) (hj : j < d) :
    ((d : ℝ)-j-1) * B (p.graph i (j+1)) edge d v (j+1) + p.exitMass i j =
      ((d : ℝ)-j) * (1 + p.coeff i j) * B (p.graph i j) edge d v j +
      ((d : ℝ)+1+(j+1:ℝ)) * p.coeff i j := by
  unfold exitMass coeff
  have ha := p.graph_degree i hj.le
  have h0 := hf.mono (p.graph_subset i j)
  cases h : p.read i j with
  | none =>
    rw [p.graph_fixed h]
    simpa using B_frozen hd (hf.mono (p.graph_subset i (j+1))) (p.graph_degree i hj)
  | some e =>
    obtain ⟨hn,he⟩ := p.graph_removed h
    rw [he] at h0 ha ⊢
    exact B_active hd hn h0 (p.graph_ends h) ha

def row (hd : 2 ≤ d) (hf : Feasible A edge d) (i : Fin d) : Row d where
  a := p.coeff i
  w := p.cost i
  b := fun j => B (p.graph i j) edge d v j
  r := p.exitMass i
  b_bound := fun _ hj => B_bound hd (hf.mono (p.graph_subset _ _)) (p.graph_degree i hj)
  r_bound := fun j _ => p.restart hd hf i j
  pair := fun j _ => p.pair_estimate hd hf i j
  mass := p.balance hd hf i

#print axioms balance
#print axioms dominated
end
end CriticalCounting.Threshold.Spin.Order
