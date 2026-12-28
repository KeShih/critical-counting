import CritFPTAS.SCProjDefs

/-!
Proof of the SC-PROJECTION realization bridge (`proof/projection.md:7,12`).
-/

noncomputable section
namespace CritFPTAS.SC.Proj.N

open Finset CritFPTAS.Probe2Layout CritFPTAS.Probe2Layout.PTree CritFPTAS.SCAn.Poisson
open CritFPTAS.SC.Proj

variable {n : ℕ}

/-- Parent positions of interior nodes are interior (`SCProjN_exp_ident.lean:42`). -/
private lemma parent_mem_nodes_rb {T : PTree n} {z : Pos n} (hz : z ∈ nodes T) (hz0 : z ≠ []) :
    z.dropLast ∈ nodes T := by
  have mem_nodes_cons : ∀ {c : Fin (n + 1) → PTree n} (i : Fin (n + 1)) (γ : Pos n),
      i :: γ ∈ nodes (node c) ↔ γ ∈ nodes (c i) := by
    intro c i γ
    simp only [nodes, Finset.mem_insert, List.cons_ne_nil, false_or, Finset.mem_biUnion,
      Finset.mem_univ, true_and, Finset.mem_image, List.cons.injEq]
    constructor
    · rintro ⟨j, δ, hδ, rfl, rfl⟩
      exact hδ
    · intro h
      exact ⟨i, γ, h, rfl, rfl⟩
  induction T generalizing z with
  | leaf => simp [nodes] at hz
  | node c ih =>
      cases z with
      | nil => exact absurd rfl hz0
      | cons i γ =>
          rw [mem_nodes_cons] at hz
          cases γ with
          | nil => simpa [nodes] using (show ([] : Pos n) ∈ nodes (node c) by simp [nodes])
          | cons j δ =>
              rw [List.dropLast_cons₂]
              exact (mem_nodes_cons i _).2 (ih i hz (by simp))

/-- Frozen node REALIZE-BRIDGE (`SCProjNodes.lean:306`). -/
theorem realize_bridge_proof {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) (T : PTree n) (R : Realize G u T) (ω : Finset V)
    (hω : ω ∈ CritFPTAS.indepSets G univ) :
    TFeas T (decide (u ∈ ω)) (pullS R.lab ω) ∧
      ∀ z ∈ nodes T, ∀ v, R.lab z = some v → u ∉ ω →
        trD (decide (u ∈ ω)) (pullS R.lab ω) z = hcD G (fun _ => lamc (n + 1)) v ω := by
  have hind : ∀ x ∈ ω, ∀ y ∈ ω, ¬ G.Adj x y :=
    ((mem_indepSets_iff G).1 hω).2
  constructor
  · constructor
    · intro hu
      have huω : u ∈ ω := of_decide_eq_true hu
      cases hx : R.lab [] with
      | none => simp [pullS, hx]
      | some x =>
          have hxω : x ∉ ω := fun hxω => hind u huω x hxω (R.root_adj x hx)
          simp [pullS, hx, hxω]
    · intro γ hγ i hocc
      cases hx : R.lab γ with
      | none => simp [pullS, hx] at hocc
      | some v =>
          have hvω : v ∈ ω := by simpa [pullS, hx] using hocc
          cases hy : R.lab (γ ++ [i]) with
          | none => simp [pullS, hy]
          | some w =>
              have hwω : w ∉ ω := fun hwω => hind v hvω w hwω (R.adj γ hγ i v w hx hy)
              simp [pullS, hy, hwω]
  · intro z hz v hv hu
    have hspin : sp (pullS R.lab ω) z = if v ∈ ω then (1 : ℝ) else 0 := by
      simp [sp, bv, pullS, hv]
    unfold trD hcD
    simp only [hspin, betaC]
    by_cases hG : ∀ w ∈ ω, ¬ G.Adj v w
    · have hparent : 1 - bv (parS (decide (u ∈ ω)) (pullS R.lab ω) z) = 1 := by
        by_cases hz0 : z = []
        · subst z
          simp [parS, hu, bv]
        · cases hp : R.lab z.dropLast with
          | none => simp [parS, hz0, pullS, hp, bv]
          | some p =>
              have hpω : p ∉ ω := by
                intro hpω
                apply hG p hpω
                have hadj : G.Adj p v := R.adj z.dropLast (parent_mem_nodes_rb hz hz0)
                  (z.getLast hz0) p v hp (by rwa [List.dropLast_append_getLast hz0])
                exact hadj.symm
              simp [parS, hz0, pullS, hp, hpω, bv]
      have hchildren : ∏ i : Fin (n + 1), (1 - sp (pullS R.lab ω) (z ++ [i])) = 1 := by
        apply Finset.prod_eq_one
        intro i _
        cases hc : R.lab (z ++ [i]) with
        | none => simp [pullS, hc, sp, bv]
        | some w =>
            have hwω : w ∉ ω := fun hwω => hG w hwω (R.adj z hz i v w hv hc)
            simp [pullS, hc, sp, bv, hwω]
      rw [if_pos hG, hparent, hchildren]
      ring
    · rw [if_neg hG]
      have hG' := hG
      push_neg at hG'
      obtain ⟨w, hwω, hadj⟩ := hG'
      rcases R.complete z hz v w hv hadj with rfl | ⟨hz0, hp⟩ | ⟨i, hi⟩
      · exact absurd hwω hu
      · have hparent : 1 - bv (parS (decide (u ∈ ω)) (pullS R.lab ω) z) = 0 := by
          simp [parS, hz0, pullS, hp, hwω, bv]
        rw [hparent]
        ring
      · have hprod : ∏ j : Fin (n + 1), (1 - sp (pullS R.lab ω) (z ++ [j])) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (by simp [pullS, hi, sp, bv, hwω])
        rw [hprod]
        ring

end CritFPTAS.SC.Proj.N
