import CritFPTAS.CA1V2_D10
import CritFPTAS.CA1V2_P15_Geo
import CritFPTAS.CA1V2_P15_Local

/-!
# CA-1 v2, P19. The shifted (N18) count (rev5, levels.md:227, :259–263; stops.md:42)

The shifted level certificates of `D10.shifted` (Revision 4(b)) are counted by (N13) for the
shifted graph labels of `D8.shiftedLabels`, one prescription list at a time, and by the
deterministic slab count on short slabs. The `e^{Cg}` factor of the lists (levels.md §4.3,
"at most `e^{C(1+g)}` lists") is absorbed by the radius `r + len + g` of the shifted event.

Sections:
* generic: restriction of one list to a region, retention transfer, record count;
* lists: the finite set of list numbers at shift bound `g`;
* region: the per-list regional systems and their `LabLevelOK` at `D0.geometry`;
* count: pathwise and tilted counts at one level.
-/

/-! ## The product lift of a tilted spin law (a copy of the private helpers of CA1V2_P19,
which imports this module) -/

noncomputable section
namespace CritFPTAS.CA1V2J.P19S
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
open ReadoutAsm CA2

open Finset Real
open CritFPTAS.AH CritFPTAS.SC.Phi CritFPTAS.ConcreteD CritFPTAS.ConcreteD4 CritFPTAS.ConcreteD4.D7

section Helpers

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

omit [Fintype V] in
private lemma isIndep_GS_split (P : DirectedProblem V d) (I : Finset V) :
    IsIndep P.GS I ↔ IsIndep P.G (I ∩ P.S) := by
  unfold IsIndep DirectedProblem.GS
  constructor
  · intro h u hu v hv hadj
    exact h u (mem_inter.1 hu).1 v (mem_inter.1 hv).1 ⟨hadj, (mem_inter.1 hu).2, (mem_inter.1 hv).2⟩
  · intro h u hu v hv hadj
    exact h u (mem_inter.2 ⟨hu, hadj.2.1⟩) v (mem_inter.2 ⟨hv, hadj.2.2⟩) hadj.1

private def occBvEquiv (V : Type) [Fintype V] [DecidableEq V] : (V → Bool) ≃ Finset V where
  toFun := SCProb.occSet
  invFun := bv
  left_inv σ := by funext z; simp [SCProb.occSet, bv]
  right_inv I := by ext z; simp [SCProb.occSet, bv]

private lemma sum_occSet (g : Finset V → ℝ) :
    ∑ σ : V → Bool, g (SCProb.occSet σ) = ∑ I : Finset V, g I :=
  Fintype.sum_equiv (occBvEquiv V) _ _ fun _ => rfl

private lemma restrictS4_occSet_inter (S : Finset V) (σ : V → Bool) :
    restrictS4 S σ = bv (SCProb.occSet σ ∩ S) := by
  funext u
  unfold restrictS4 bv SCProb.occSet
  by_cases hu : u ∈ S <;> simp [hu]

private lemma sum_finset_split (S : Finset V) (g : Finset V → Finset V → ℝ) :
    ∑ I : Finset V, g (I ∩ S) (I \ S) =
      ∑ J ∈ S.powerset, ∑ K ∈ Sᶜ.powerset, g J K := by
  rw [← sum_product']
  refine Finset.sum_bij' (fun I _ => (I ∩ S, I \ S)) (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
  · intro I _
    rw [mem_product, mem_powerset, mem_powerset]
    exact ⟨inter_subset_right, fun x hx => mem_compl.2 (mem_sdiff.1 hx).2⟩
  · intro _ _; exact mem_univ _
  · intro I _
    ext x; simp only [mem_union, mem_inter, mem_sdiff]
    by_cases hx : x ∈ S <;> simp [hx]
  · intro p hp
    rw [mem_product, mem_powerset, mem_powerset] at hp
    ext x
    · simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨hx1 | hx2, hxS⟩
        · exact hx1
        · exact absurd hxS (mem_compl.1 (hp.2 hx2))
      · intro hx1; exact ⟨Or.inl hx1, hp.1 hx1⟩
    · simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨hx1 | hx2, hxS⟩
        · exact absurd (hp.1 hx1) hxS
        · exact hx2
      · intro hx2; exact ⟨Or.inr hx2, mem_compl.1 (hp.2 hx2)⟩
  · intro _ _; rfl

/-- Factorization of `SCCutsPre.muC P.GS d` across `P.S` and `P.Sᶜ` (`ConcreteD4N_n17_rows4.lean:160`). -/
private lemma muC_GS_factor (hd : 2 ≤ d) (P : DirectedProblem V d) (σ : V → Bool) :
    SCCutsPre.muC P.GS d σ =
      Hid2.spinLaw P (SCProb.occSet σ ∩ P.S) *
        (lamc d ^ (SCProb.occSet σ \ P.S).card / ∑ K ∈ P.Sᶜ.powerset, lamc d ^ K.card) := by
  have hlam : 0 < lamc d := lamc_pos hd
  set Cout := ∑ K ∈ P.Sᶜ.powerset, lamc d ^ K.card
  have hCout : 0 < Cout := by
    have h0 : (∅ : Finset V) ∈ P.Sᶜ.powerset := empty_mem_powerset _
    have hle := single_le_sum (f := fun K : Finset V => lamc d ^ K.card)
      (fun K _ => pow_nonneg hlam.le _) h0
    simp only [card_empty, pow_zero] at hle
    linarith
  have hZpos : 0 < CritFPTAS.Z P.G (lamc d) P.S := Z_pos hlam.le P.S
  have hwt : ∀ τ : V → Bool, SCProb.hcWeight P.GS (fun _ => lamc d) τ =
      (if SCProb.occSet τ ∩ P.S ∈ indepSets P.G P.S then lamc d ^ (SCProb.occSet τ ∩ P.S).card else 0) *
        lamc d ^ (SCProb.occSet τ \ P.S).card := by
    intro τ
    set I := SCProb.occSet τ
    have hcard : I.card = (I ∩ P.S).card + (I \ P.S).card := by
      have hdisj : Disjoint (I ∩ P.S) (I \ P.S) :=
        disjoint_left.2 fun x h1 h2 => (mem_sdiff.1 h2).2 (mem_inter.1 h1).2
      have hunion : (I ∩ P.S) ∪ (I \ P.S) = I := by
        ext x; simp only [mem_union, mem_inter, mem_sdiff]
        by_cases hx : x ∈ P.S <;> simp [hx]
      rw [← card_union_of_disjoint hdisj, hunion]
    have hind : IsIndep P.GS I ↔ I ∩ P.S ∈ indepSets P.G P.S := by
      rw [isIndep_GS_split P I]
      simp [indepSets, inter_subset_right]
    unfold SCProb.hcWeight
    simp only [Finset.prod_const]
    by_cases h1 : IsIndep P.GS I
    · rw [if_pos h1, if_pos (hind.1 h1), hcard, pow_add]
    · rw [if_neg h1, if_neg (mt hind.2 h1), zero_mul]
  have hden : ∑ τ : V → Bool, SCProb.hcWeight P.GS (fun _ => lamc d) τ =
      CritFPTAS.Z P.G (lamc d) P.S * Cout := by
    simp_rw [hwt]
    rw [sum_occSet (fun I : Finset V =>
      (if I ∩ P.S ∈ indepSets P.G P.S then lamc d ^ (I ∩ P.S).card else 0) *
        lamc d ^ (I \ P.S).card)]
    rw [sum_finset_split P.S (fun J K =>
      (if J ∈ indepSets P.G P.S then lamc d ^ J.card else 0) * lamc d ^ K.card)]
    simp_rw [← mul_sum]
    rw [← sum_mul]
    congr 1
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext J; simp [indepSets]
  unfold SCCutsPre.muC SCProb.hcMu Hid2.spinLaw AH.gibbsW
  rw [hwt σ, hden]
  split_ifs
  · field_simp [hZpos.ne', hCout.ne']
  · simp

/-- Product lift of `ν ≪ Hid2.spinLaw P` to `νB ≪ SCCutsPre.muC P.GS d`, preserving KL and `P.S`-local means. -/
private lemma lift_spinLaw_to_muC (hd : 2 ≤ d) (P : DirectedProblem V d) (ν : Finset V → ℝ)
    (hν : Probe2A5.ProbAC ν (Hid2.spinLaw P)) :
    ∃ νB : (V → Bool) → ℝ,
      (∀ σ, 0 ≤ νB σ) ∧
      ∑ σ, νB σ = 1 ∧
      (∀ σ, SCCutsPre.muC P.GS d σ = 0 → νB σ = 0) ∧
      SCProb.kl νB (SCCutsPre.muC P.GS d) = SCProb.kl ν (Hid2.spinLaw P) ∧
      ∀ f : (V → Bool) → ℝ, (∀ σ, f σ = f (restrictS4 P.S σ)) →
        ∑ σ : V → Bool, νB σ * f σ = ∑ J : Finset V, ν J * f (bv J) := by
  have hlam : 0 < lamc d := lamc_pos hd
  set Cout := ∑ K ∈ P.Sᶜ.powerset, lamc d ^ K.card
  have hCout : 0 < Cout := by
    have h0 : (∅ : Finset V) ∈ P.Sᶜ.powerset := empty_mem_powerset _
    have hle := single_le_sum (f := fun K : Finset V => lamc d ^ K.card)
      (fun K _ => pow_nonneg hlam.le _) h0
    simp only [card_empty, pow_zero] at hle
    linarith
  have hCout_sum : ∑ K ∈ P.Sᶜ.powerset, lamc d ^ K.card / Cout = 1 := by
    rw [← sum_div, div_self hCout.ne']
  have hν_out : ∀ J : Finset V, ¬ J ⊆ P.S → ν J = 0 := by
    intro J hsub
    apply hν.2.2 J
    have hnot : J ∉ indepSets P.G P.S := fun hmem => hsub (mem_powerset.1 (mem_filter.1 hmem).1)
    unfold Hid2.spinLaw
    rw [if_neg hnot]
  have hsum_P_pow : ∀ g : Finset V → ℝ, (∀ J, ¬ J ⊆ P.S → g J = 0) →
      ∑ J ∈ P.S.powerset, g J = ∑ J : Finset V, g J := fun g hg =>
    sum_subset (subset_univ _) fun J _ hJ => hg J (fun hsub => hJ (mem_powerset.2 hsub))
  let νB : (V → Bool) → ℝ := fun σ =>
    ν (SCProb.occSet σ ∩ P.S) * (lamc d ^ (SCProb.occSet σ \ P.S).card / Cout)
  have hνB0 : ∀ σ, 0 ≤ νB σ := fun σ =>
    mul_nonneg (hν.1 _) (div_nonneg (pow_nonneg hlam.le _) hCout.le)
  have hνBac : ∀ σ, SCCutsPre.muC P.GS d σ = 0 → νB σ = 0 := by
    intro σ h0
    rw [muC_GS_factor hd P σ] at h0
    have hpos : 0 < lamc d ^ (SCProb.occSet σ \ P.S).card / Cout :=
      div_pos (pow_pos hlam _) hCout
    rcases mul_eq_zero.1 h0 with hsp | hq
    · simp [νB, hν.2.2 _ hsp]
    · exact absurd hq hpos.ne'
  have hνB1 : ∑ σ : V → Bool, νB σ = 1 := by
    rw [sum_occSet (fun I : Finset V => ν (I ∩ P.S) * (lamc d ^ (I \ P.S).card / Cout))]
    rw [sum_finset_split P.S (fun J K => ν J * (lamc d ^ K.card / Cout))]
    simp_rw [← mul_sum, hCout_sum, mul_one]
    rw [hsum_P_pow ν hν_out, hν.2.1]
  have hkl : SCProb.kl νB (SCCutsPre.muC P.GS d) = SCProb.kl ν (Hid2.spinLaw P) := by
    unfold SCProb.kl
    have hterm : ∀ σ : V → Bool,
        νB σ * Real.log (νB σ / SCCutsPre.muC P.GS d σ) =
          (ν (SCProb.occSet σ ∩ P.S) * Real.log (ν (SCProb.occSet σ ∩ P.S) /
            Hid2.spinLaw P (SCProb.occSet σ ∩ P.S))) *
          (lamc d ^ (SCProb.occSet σ \ P.S).card / Cout) := by
      intro σ
      rw [muC_GS_factor hd P σ]
      dsimp [νB]
      have hpos : 0 < lamc d ^ (SCProb.occSet σ \ P.S).card / Cout :=
        div_pos (pow_pos hlam _) hCout
      rw [mul_div_mul_right _ _ hpos.ne']
      ring
    simp_rw [hterm]
    rw [sum_occSet (fun I : Finset V =>
      (ν (I ∩ P.S) * Real.log (ν (I ∩ P.S) / Hid2.spinLaw P (I ∩ P.S))) *
        (lamc d ^ (I \ P.S).card / Cout))]
    rw [sum_finset_split P.S (fun J K =>
      (ν J * Real.log (ν J / Hid2.spinLaw P J)) * (lamc d ^ K.card / Cout))]
    simp_rw [← mul_sum, hCout_sum, mul_one]
    exact hsum_P_pow (fun J => ν J * Real.log (ν J / Hid2.spinLaw P J))
      (fun J hsub => by rw [hν_out J hsub, zero_mul])
  refine ⟨νB, hνB0, hνB1, hνBac, hkl, fun f hf => ?_⟩
  have hfloc : ∀ σ : V → Bool, f σ = f (bv (SCProb.occSet σ ∩ P.S)) := fun σ => by
    rw [hf σ, restrictS4_occSet_inter]
  have heq : ∀ σ : V → Bool, νB σ * f σ =
      (ν (SCProb.occSet σ ∩ P.S) * f (bv (SCProb.occSet σ ∩ P.S))) *
        (lamc d ^ (SCProb.occSet σ \ P.S).card / Cout) := fun σ => by
    rw [hfloc σ]; dsimp [νB]; ring
  simp_rw [heq]
  rw [sum_occSet (fun I : Finset V =>
    (ν (I ∩ P.S) * f (bv (I ∩ P.S))) * (lamc d ^ (I \ P.S).card / Cout))]
  rw [sum_finset_split P.S (fun J K => (ν J * f (bv J)) * (lamc d ^ K.card / Cout))]
  simp_rw [← mul_sum, hCout_sum, mul_one]
  exact hsum_P_pow (fun J => ν J * f (bv J)) (fun J hsub => by rw [hν_out J hsub, zero_mul])


end Helpers
end CritFPTAS.CA1V2J.P19S
end

noncomputable section
namespace CritFPTAS.CA1V2J.P19S
open Finset SCLevels SCLevelsN1518 AH ReadoutAsm CA2 SC.Phi ConcreteD
open scoped Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option linter.unusedSectionVars false

/-! ## Generic facts on one list of a label system -/

section Generic
variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ]

/-- One list of a candidate-label system, restricted to a finite region; the list is renamed `0`. -/
def restr (M : LabLevel V d Λ) (s : Finset Λ) : LabLevel V d ↥s where
  lst _ := 0
  slab a := M.slab a.1
  sh a := M.sh a.1
  ctr a := M.ctr a.1
  aPre a := M.aPre a.1
  T₁ a := M.T₁ a.1
  T₂ a := M.T₂ a.1
  sgn a := M.sgn a.1

omit [Fintype Λ] [DecidableEq Λ] in
theorem restr_S (G : SimpleGraph V) [DecidableRel G.Adj] (M : LabLevel V d Λ) (s : Finset Λ)
    (a : ↥s) (σ : V → Bool) : (restr M s).S G a σ = M.S G a.1 σ := rfl

-- The three generic facts below are copies of the private lemmas of CA1V2_P15_Local.
omit [Fintype Λ] in
theorem conn_props (G : SimpleGraph V) {Λ' : Type} [DecidableEq Λ'] (L : LabLevel V d Λ')
    (K0 l : ℕ) {I : Finset Λ'} (hconn : isConn (L.prox G K0 l) I)
    {α₀ α : Λ'} (hα₀ : α₀ ∈ I) (hα : α ∈ I) :
    L.lst α = L.lst α₀ ∧ L.slab α = L.slab α₀ ∧ L.sh α = L.sh α₀ ∧
      G.edist (L.ctr α₀) (L.ctr α) ≤ (((I.card - 1) * (K0 * l) : ℕ) : ℕ∞) := by
  obtain ⟨w0⟩ := hconn.2 α₀ hα₀ α hα
  let p := w0.toPath
  have hwalk : ∀ {x y : (I : Set Λ')} (q : ((L.prox G K0 l).induce (I : Set Λ')).Walk x y),
      L.lst y.1 = L.lst x.1 ∧ L.slab y.1 = L.slab x.1 ∧ L.sh y.1 = L.sh x.1 ∧
        G.edist (L.ctr x.1) (L.ctr y.1) ≤ ((q.length * (K0 * l) : ℕ) : ℕ∞) := by
    intro x y q
    induction q with
    | nil => exact ⟨rfl, rfl, rfl, by simp⟩
    | @cons x y z hxy q' ih =>
      obtain ⟨h1, h2, h3, h4⟩ := ih
      refine ⟨h1.trans hxy.2.1.symm, h2.trans hxy.2.2.1.symm, h3.trans hxy.2.2.2.1.symm, ?_⟩
      calc G.edist (L.ctr x.1) (L.ctr z.1)
          ≤ G.edist (L.ctr x.1) (L.ctr y.1) + G.edist (L.ctr y.1) (L.ctr z.1) :=
            SimpleGraph.edist_triangle
        _ ≤ ((K0 * l : ℕ) : ℕ∞) + ((q'.length * (K0 * l) : ℕ) : ℕ∞) :=
            add_le_add hxy.2.2.2.2 h4
        _ = (((q'.length + 1) * (K0 * l) : ℕ) : ℕ∞) := by
            rw [← Nat.cast_add]; congr 1; ring
  obtain ⟨h1, h2, h3, h4⟩ := hwalk p.1
  have hlen : p.1.length ≤ I.card - 1 := by
    have hnd : (p.1.support.map Subtype.val).Nodup := p.2.support_nodup.map Subtype.val_injective
    have hsub : (p.1.support.map Subtype.val).toFinset ⊆ I := by
      intro x hx
      obtain ⟨y, _, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hx)
      exact y.2
    have hcard : (p.1.support.map Subtype.val).length ≤ I.card := by
      rw [← List.toFinset_card_of_nodup hnd]; exact card_le_card hsub
    rw [List.length_map, SimpleGraph.Walk.length_support] at hcard
    omega
  refine ⟨h1, h2, h3, h4.trans ?_⟩
  exact_mod_cast Nat.mul_le_mul_right (K0 * l) hlen

theorem comp_closed {H : SimpleGraph Λ} {S : Finset Λ} {a : Λ} (ha : a ∈ S)
    {U : Finset Λ} (h : a ∈ U) (hadj : ∀ x ∈ U, ∀ y ∈ S, H.Adj x y → y ∈ U) :
    compOf H S a ⊆ U := by
  intro b hb
  obtain ⟨hb,⟨q⟩⟩ := (mem_compOf_iff ha).mp hb
  suffices hq : ∀ {x y : (S : Set Λ)}, (H.induce (S : Set Λ)).Walk x y →
      x.val ∈ U → y.val ∈ U from hq q h
  intro x y p
  induction p with
  | nil => exact id
  | @cons x y z hxy _ ih => exact fun hx => ih (hadj _ hx y.1 y.2 hxy)

theorem comp_neighbour {H : SimpleGraph Λ} {S : Finset Λ} {a x y : Λ} (ha : a ∈ S)
    (hx : x ∈ compOf H S a) (hy : y ∈ S) (h : H.Adj x y) : y ∈ compOf H S a := by
  obtain ⟨hx,hx'⟩ := (mem_compOf_iff ha).mp hx
  have e : (H.induce (S : Set Λ)).Adj ⟨x,hx⟩ ⟨y,hy⟩ := h
  exact (mem_compOf_iff ha).mpr ⟨hy,hx'.trans e.reachable⟩

omit [DecidableEq V] [DecidableEq Λ] in
theorem mark_iff {S : Λ → (V → Bool) → ℝ} {a : ℝ} {x : Λ} {σ : V → Bool} :
    x ∈ markedSet a S σ ↔ a < |S x σ| := by
  rw [markedSet,mem_filter, and_iff_right (mem_univ _)]
  rfl

/-- **Retention passes to a list restricted to a region** containing every same-list, same-slab
candidate within the proximity radius of the threshold (the `←` half of `P15.Local.regular`). -/
theorem retained_restr (G : SimpleGraph V) [DecidableRel G.Adj] (K0 l : ℕ) (c0 a : ℝ)
    (M : LabLevel V d Λ) (s : Finset Λ) [Fintype ↥s] [DecidableEq ↥s] (x : ↥s)
    (hlst : ∀ y ∈ s, M.lst y = M.lst x.1)
    (hcl : ∀ y, M.lst y = M.lst x.1 → M.slab y = M.slab x.1 → M.sh y = M.sh x.1 →
      G.edist (M.ctr x.1) (M.ctr y) ≤ (((M.mR c0 l x.1 - 1) * (K0 * l) : ℕ) : ℕ∞) → y ∈ s)
    (σ : V → Bool)
    (h : isRetained (M.prox G K0 l) (M.mR c0 l) a (M.S G) x.1 σ) :
    isRetained ((restr M s).prox G K0 l) ((restr M s).mR c0 l) a ((restr M s).S G) x σ := by
  let N := restr M s
  let H := N.prox G K0 l
  let H' := M.prox G K0 l
  let S := markedSet a (N.S G) σ
  let S' := markedSet a (M.S G) σ
  let T := compOf H S x
  let T' := compOf H' S' x.1
  let m := M.mR c0 l x.1
  have hmem (u : ↥s) : u ∈ S ↔ u.1 ∈ S' := by
    unfold S S'
    rw [mark_iff, mark_iff]
    rfl
  have hstep (u v : ↥s) : H.Adj u v ↔ H'.Adj u.1 v.1 := by
    change (u ≠ v ∧ (0:ℕ) = 0 ∧ M.slab u.1 = M.slab v.1 ∧ M.sh u.1 = M.sh v.1 ∧
        G.edist (M.ctr u.1) (M.ctr v.1) ≤ ((K0 * l : ℕ) : ℕ∞)) ↔
      (u.1 ≠ v.1 ∧ M.lst u.1 = M.lst v.1 ∧ M.slab u.1 = M.slab v.1 ∧ M.sh u.1 = M.sh v.1 ∧
        G.edist (M.ctr u.1) (M.ctr v.1) ≤ ((K0 * l : ℕ) : ℕ∞))
    rw [hlst u.1 u.2, hlst v.1 v.2, Ne, Ne, Subtype.ext_iff]
    simp
  refine ⟨h.1, ?_⟩
  change m ≤ T.card
  have hx : x ∈ S := (hmem x).mpr (mark_iff.mpr h.1)
  have hx' : x.1 ∈ S' := mark_iff.mpr h.1
  have hxx : x ∈ T := mem_compOf_self hx
  by_contra! hsmall
  let I := (univ : Finset ↥s).filter (fun u => u ∈ T)
  have hsub : T' ⊆ I.image Subtype.val := by
    apply comp_closed hx' (mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hxx⟩,rfl⟩)
    intro u hu v hv huv
    obtain ⟨u,hum,rfl⟩ := mem_image.mp hu
    have hu' : u ∈ T := (mem_filter.mp hum).2
    obtain ⟨_,hR,hsh,he⟩ := conn_props G N K0 l (isConn_compOf hx) hxx hu'
    have hvs : v ∈ s := by
      apply hcl v (huv.2.1.symm.trans (hlst u.1 u.2)) (huv.2.2.1.symm.trans hR)
        (huv.2.2.2.1.symm.trans hsh)
      have hc : 1 ≤ T.card := card_pos.mpr ⟨_,hxx⟩
      apply SimpleGraph.edist_triangle.trans
      apply (add_le_add he huv.2.2.2.2).trans
      rw [← Nat.cast_add]
      change (((T.card - 1) * (K0*l) + K0*l : ℕ) : ℕ∞) ≤ _
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hc]
      exact_mod_cast Nat.mul_le_mul_right (K0*l) (show T.card ≤ m - 1 by omega)
    let z : ↥s := ⟨v,hvs⟩
    have hz := comp_neighbour hx hu' ((hmem z).mpr hv) ((hstep _ _).mpr huv)
    exact mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,hz⟩,rfl⟩
  have h2 : m ≤ T'.card := h.2
  have h3 : T'.card ≤ T.card := by
    apply (card_le_card hsub).trans
    apply card_image_le.trans
    exact card_le_card_of_injOn (fun u => u) (fun _ h => (mem_filter.mp h).2)
      (fun _ _ _ _ e => e)
  omega

end Generic

/-! ## The record contains every retained mark of the last level -/

section Record
variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-- At a level `r ≥ N₁`, the number of retained marks is at most the size of the record through `r`
(levels.md:203–205; the component of a retained mark is a recordable item). -/
theorem retained_le_recSz (G : SimpleGraph V) [DecidableRel G.Adj] (P : LabGeom) (N1 r : ℕ)
    (hN : N1 ≤ r) (δ : ℝ) (Λ : ℕ → Type) [∀ l, Fintype (Λ l)] [∀ l, DecidableEq (Λ l)]
    (Ls : ∀ l, LabLevel V d (Λ l)) (σ : V → Bool) :
    ((((univ : Finset (Λ r)).filter fun α =>
        isRetained ((Ls r).prox G P.K0 r) ((Ls r).mR P.c0 r) (Real.exp (-δ * r))
          ((Ls r).S G) α σ).card : ℕ) : ℝ) ≤
      recSz (recSet G P N1 r δ Λ Ls σ) := by
  let H := (Ls r).prox G P.K0 r
  let S := markedSet (Real.exp (-δ * r)) ((Ls r).S G) σ
  let A := (univ : Finset (Λ r)).filter fun α =>
    isRetained H ((Ls r).mR P.c0 r) (Real.exp (-δ * r)) ((Ls r).S G) α σ
  have hmk (α : Λ r) (hα : α ∈ A) : α ∈ S := mark_iff.mpr (mem_filter.mp hα).2.1
  let item (α : Λ r) (hα : α ∈ A) : RecItem G d P N1 r Λ Ls :=
    ⟨⟨⟨r, Nat.lt_succ_self r⟩, compOf H S α⟩, hN, isConn_compOf (hmk α hα), fun β hβ => by
      have hret := (mem_filter.mp hα).2
      obtain ⟨_,hs,hsh,_⟩ := conn_props G (Ls r) P.K0 r (isConn_compOf (hmk α hα))
        (mem_compOf_self (hmk α hα)) hβ
      have he : (Ls r).mR P.c0 r β = (Ls r).mR P.c0 r α := by
        unfold LabLevel.mR; rw [hs, hsh]
      change (Ls r).mR P.c0 r β ≤ (compOf H S α).card
      rw [he]
      exact hret.2⟩
  have hin (α : Λ r) (hα : α ∈ A) : item α hα ∈ recSet G P N1 r δ Λ Ls σ := by
    unfold recSet
    rw [mem_filter]
    exact ⟨mem_univ _, α, mem_compOf_self (hmk α hα), rfl⟩
  have hcard : A.card ≤ ((recSet G P N1 r δ Λ Ls σ).sigma fun q => q.1.2).card := by
    rw [← card_attach]
    refine card_le_card_of_injOn (fun a : {α // α ∈ A} =>
      (⟨item a.1 a.2, a.1⟩ : Σ q : RecItem G d P N1 r Λ Ls, Λ q.1.1.val)) ?_ ?_
    · intro a _
      exact mem_sigma.mpr ⟨hin a.1 a.2, mem_compOf_self (hmk a.1 a.2)⟩
    · intro a _ b _ he
      exact Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.mp he).2)
  have hs : (((recSet G P N1 r δ Λ Ls σ).sigma fun q => q.1.2).card : ℝ) =
      recSz (recSet G P N1 r δ Λ Ls σ) := by
    rw [card_sigma, Nat.cast_sum]
    rfl
  exact (Nat.cast_le.mpr hcard).trans hs.le

end Record

/-! ## The prescription lists at shift bound `g`

`D8.listNo` names a list by the change index, the route length and the port string of the route
traced back from the prescribed vertex (levels.md §4.3). At shift bound `g` there are at most
`3 (g+3) (d+2)^(g+2)` of them. Within one list the route, hence the issuing vertex, is determined
by the prescribed vertex. -/

section Lists
variable {d : ℕ} (x : Instc d)

def listSet (d g : ℕ) : Finset ℕ :=
  ((univ : Finset (Fin 3)) ×ˢ (range (g + 3) ×ˢ range ((d + 2) ^ (g + 2)))).image
    fun z => Nat.pair z.1.val (Nat.pair z.2.1 z.2.2)

theorem listSet_card (g : ℕ) : (listSet d g).card ≤ 3 * ((g + 3) * (d + 2) ^ (g + 2)) := by
  unfold listSet
  apply card_image_le.trans
  simp [card_product]

theorem port_lt (u v : x.V) : D5.port x u v < d + 2 := by
  unfold D5.port
  have h1 := List.idxOf_le_length (l := (x.P.GS.neighborFinset u).toList) (a := v)
  have h2 : (x.P.GS.neighborFinset u).toList.length ≤ d + 1 := by
    rw [length_toList, SimpleGraph.card_neighborFinset_eq_degree]
    exact x.P.GS_degree_le u
  omega

theorem port_inj {u v v' : x.V} (hv : x.P.GS.Adj u v) (_hv' : x.P.GS.Adj u v')
    (h : D5.port x u v = D5.port x u v') : v = v' := by
  unfold D5.port at h
  exact (List.idxOf_inj (mem_toList.mpr ((SimpleGraph.mem_neighborFinset _ _ _).mpr hv))).mp h

theorem ports_lt : ∀ l₁ l₂ : List x.V, ∀ n ∈ l₁.zipWith (D5.port x) l₂, n < d + 2
  | [], _, n, h => by simp at h
  | _ :: _, [], n, h => by simp at h
  | a :: l₁, b :: l₂, n, h => by
    rw [List.zipWith_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact port_lt x a b
    · exact ports_lt l₁ l₂ n h

/-- Two chains with the same head and port string coincide. -/
theorem eq_of_ports : ∀ l₁ l₂ : List x.V, l₁.IsChain x.P.GS.Adj → l₂.IsChain x.P.GS.Adj →
    l₁.head? = l₂.head? →
    l₁.zipWith (D5.port x) l₁.tail = l₂.zipWith (D5.port x) l₂.tail → l₁ = l₂
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, h, _ => by simp at h
  | [a], [a'], _, _, h, _ => by simpa using h
  | [a], a' :: b' :: l₂, _, _, _, hp => by simp at hp
  | a :: b :: l₁, [a'], _, _, _, hp => by simp at hp
  | a :: b :: l₁, a' :: b' :: l₂, h₁, h₂, hh, hp => by
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    simp only [List.tail_cons, List.zipWith_cons_cons, List.cons.injEq] at hp
    rw [List.isChain_cons_cons] at h₁ h₂
    have hb := port_inj x h₁.1 h₂.1 hp.1
    subst hb
    have := eq_of_ports (b :: l₁) (b :: l₂) h₁.2 h₂.2 rfl
      (by simpa only [List.tail_cons] using hp.2)
    rw [this]

/-- The reversed route of a shifted label, from the prescribed vertex to the issuing vertex. -/
def route (a : D8.Shift x) : List x.V :=
  (a.1.1 :: SCCutsPre.route d (D6.forward x a.1.1 (D6.center x a.1)) a.2.1).reverse

theorem listNo_eq (a : D8.Shift x) : D8.listNo x a =
    Nat.pair a.2.2.val (Nat.pair (route x a).length
      (Nat.ofDigits (d+2) ((route x a).zipWith (D5.port x) (route x a).tail))) := rfl

theorem route_length (a : D8.Shift x) : (route x a).length = a.2.1.length + 2 := by
  simp [route, SCCutsPre.route]

theorem pot_iff {G : LabGeom} {g l : ℕ} {a : D8.Shift x} : a ∈ D8.potential x G g l ↔
    (a.1, a.2.2) ∈ D6.potential x G l ∧
      a.2.1 ∈ D8.descendants x (D6.forward x a.1.1 (D6.center x a.1)) g := by
  unfold D8.potential
  constructor
  · intro h
    obtain ⟨c, hc, h⟩ := mem_biUnion.mp h
    obtain ⟨y, hy, rfl⟩ := mem_image.mp h
    exact ⟨hc, hy⟩
  · rintro ⟨hc, hy⟩
    exact mem_biUnion.mpr ⟨_, hc, mem_image.mpr ⟨_, hy, rfl⟩⟩

theorem desc_len {T : SCCutsPre.Cut x.V d} {g : ℕ} {y : Wd d} (hy : y ∈ D8.descendants x T g) :
    y.length ≤ g := (mem_filter.mp hy).2

theorem listNo_mem {G : LabGeom} {g l : ℕ} {a : D8.Shift x} (ha : a ∈ D8.potential x G g l) :
    D8.listNo x a ∈ listSet d g := by
  have hy := desc_len x ((pot_iff x).mp ha).2
  rw [listNo_eq]
  unfold listSet
  refine mem_image.mpr ⟨(a.2.2, ((route x a).length,
    Nat.ofDigits (d+2) ((route x a).zipWith (D5.port x) (route x a).tail))), ?_, rfl⟩
  have hlen := route_length x a
  have hz : ((route x a).zipWith (D5.port x) (route x a).tail).length ≤ g + 2 := by
    rw [List.length_zipWith, List.length_tail]
    omega
  have hd := Nat.ofDigits_lt_base_pow_length' (b := d)
    (l := (route x a).zipWith (D5.port x) (route x a).tail) (ports_lt x _ _)
  refine mem_product.mpr ⟨mem_univ _, mem_product.mpr ⟨mem_range.mpr ?_, ?_⟩⟩
  · show (route x a).length < g + 3
    omega
  · exact mem_range.mpr (hd.trans_le (Nat.pow_le_pow_right (by omega) hz))

end Lists

/-! ## The per-list regional systems

For a list `ℓ`, level `l` and the guard `4(1+g) + N ≤ l`, take the shifted graph labels of
`D8.shiftedLabels` whose centre lies within the slab radius (enlarged by the shift) of a path
neighbour of the same scale. At other levels the system is empty. -/

section Region
variable {d : ℕ} (hd : 2 ≤ d) (x : Instc d) (w : Word d x.t) (s : D6.Status x)
local notation "P₀" => D0.geometry hd

/-- The prescribed vertex of a shifted label, the centre of its list entry. -/
def pctr (a : D8.Shift x) : x.V := (D6.forward x a.1.1 (D6.center x a.1)).lab a.2.1

def Near (g : ℕ) (a : D8.Shift x) : Prop :=
  ∃ j ≤ x.t, ∃ u, x.P.GS.Adj (bbOf x.P w j) u ∧
    SCCutsPre.dyScale (D6.originalDepth x u) = D6.slab x a.1 ∧
    x.P.GS.edist u (pctr x a) ≤ ((D6.slab x a.1 + g : ℕ) : ℕ∞)

def region (N g ℓ l : ℕ) : Finset ↥(D8.potential x P₀ g l) :=
  univ.filter fun a => 4 * (1 + g) + N ≤ l ∧ D8.listNo x a.1 = ℓ ∧ Near x w g a.1

def sys (N g ℓ l : ℕ) : LabLevel x.V d ↥(region hd x w N g ℓ l) :=
  restr (D8.shiftedLabels x s P₀ g l) (region hd x w N g ℓ l)

include hd in
theorem pot_facts {G : LabGeom} {g l : ℕ} {a : D8.Shift x} (ha : a ∈ D8.potential x G g l) :
    D6.incoming x a.1 ∧ x.P.GS.Adj a.1.1 (D6.center x a.1) ∧ a.1.2.1 ≠ some (D6.center x a.1) ∧
      l < D6.originalDepth x (D6.center x a.1) ∧ G.Cstar * l ≤ D6.slab x a.1 ∧
      a.2.1 ∈ (D6.forward x a.1.1 (D6.center x a.1)).S ∧ a.2.1.length ≤ g := by
  obtain ⟨h1, h2⟩ := (pot_iff x).mp ha
  have h1' := (mem_filter.mp h1).2
  obtain ⟨hy, hg⟩ := mem_filter.mp h2
  refine ⟨h1'.1, h1'.2.1, h1'.2.2.1, h1'.2.2.2.1, h1'.2.2.2.2, ?_, hg⟩
  rcases mem_insert.mp hy with h | h
  · rw [h]; exact (P15.forward hd x _ _ h1'.2.1).cut.root_mem
  · exact h

theorem region_facts {N g ℓ l : ℕ} (a : ↥(region hd x w N g ℓ l)) :
    4 * (1 + g) + N ≤ l ∧ D8.listNo x a.1.1 = ℓ ∧ Near x w g a.1.1 :=
  (mem_filter.mp a.2).2

theorem win_row {ι : Type} (v : ℕ → x.V) (N : ℕ) (hv : IsBackbone x.P.GS v N)
    (F : LvRows x.V d ι) (i : ι) (g' l : ℕ)
    (hi : RowOK x.P.GS d v N 4 (SCCutsPre.p1 hd).choose 3 g' F i)
    (hl : 4 * (1 + g') ≤ l) (hR : l < F.R i) (k : Fin 3) :
    TreePairOK x.P.GS d (P₀).K (P₀).ct (P₀).C0 (P₀).C1 l (F.apre v i)
      (rowPair F l (i,k)).1 (rowPair F l (i,k)).2 := by
  have hp := ((D0.win hd).choose_spec.2 x.V x.P.GS x.P.GS_degree_le v N hv F g' l i hi
    hl hR k).2.1
  obtain ⟨a,b,c,e,_⟩ := (D0.labBase hd).choose_spec
  simp only [D0.geometry,a,b,c,e]
  norm_num at hp ⊢
  exact hp

theorem graph_row (b : D6.Site x) (hadj : x.P.GS.Adj b.1 (D6.center x b)) (y : Wd d)
    (hy : y ∈ (D6.forward x b.1 (D6.center x b)).S) :
    RowOK x.P.GS d (fun _ => b.1) 0 4 (SCCutsPre.p1 hd).choose 3 (y.length - 3)
      { D6.graphFrame x s with y := fun _ => y } b := by
  have hf := P15.forward hd x _ _ hadj
  have hx : ({ D6.graphFrame x s with y := fun _ => y } : LvRows x.V d (D6.Site x)).x b =
      D6.center x b := hf.cut.root_lab
  refine ⟨le_rfl, ?_, fun h => (Nat.not_succ_le_zero _ h).elim, ?_, min_le_left _ _, ?_, hy,
    show y.length ≤ y.length - 3 + 3 by omega⟩
  · rw [hx]; exact hadj
  · rw [hx]; exact le_rfl
  · rw [hx]; exact hf

theorem sys_pair {N g ℓ l : ℕ} (α : ↥(region hd x w N g ℓ l)) :
    TreePairOK x.P.GS d (P₀).K (P₀).ct (P₀).C0 (P₀).C1 l ((sys hd x w s N g ℓ l).aPre α)
      ((sys hd x w s N g ℓ l).T₁ α) ((sys hd x w s N g ℓ l).T₂ α) := by
  obtain ⟨hguard, -, -⟩ := region_facts hd x w α
  obtain ⟨-, hadj, -, hR, -, hyS, hg⟩ := pot_facts hd x α.1.2
  have hv : IsBackbone x.P.GS (fun _ => α.1.1.1.1) 0 :=
    ⟨fun k hk => (Nat.not_lt_zero _ hk).elim, fun i j hi hj _ => by omega⟩
  exact win_row hd x _ 0 hv _ α.1.1.1 (α.1.1.2.1.length - 3) l
    (graph_row hd x s _ hadj _ hyS) (by omega) hR α.1.1.2.2

theorem cstar_eq : (P₀).cstar = 1/20 := (D0.labBase hd).choose_spec.2.2.2.2.1

theorem Cstar_ge : 40 ≤ (P₀).Cstar := by
  have h := (D0.geometry_ok hd).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rw [cstar_eq] at h
  have : (40 : ℝ) ≤ (P₀).Cstar := by linarith
  exact_mod_cast this

theorem firstTest_ge : (SCCutsPre.p4 hd).choose_spec.choose + 20 ≤ D0.firstTest hd := by
  unfold D0.firstTest; omega

/-- A ball of a fixed fraction of the slab around a shifted centre is a tree: (P4) gives a full tree
ball of radius `(R-1)/5` at the slab centre (cuts.md:39). -/
theorem ball_acyclic (c u : x.V) (R m : ℕ) (hh : (SCCutsPre.p4 hd).choose_spec.choose + 1 ≤ R)
    (hR : R ≤ P15.Geo.radius x.P c) (hcu : x.P.GS.edist c u ≤ (m : ℕ∞))
    (hA : 5 * (⌊(1/20 : ℝ) * R⌋₊ + m) + 6 ≤ R) :
    (x.P.GS.induce (SC.Phi.Geo3.ballLv x.P.GS u ⌊(1/20 : ℝ) * R⌋₊)).IsAcyclic := by
  have h4 := (SCCutsPre.p4 hd).choose_spec.choose_spec.2
  have hv := SCCutsPre.V0c_pos hd x.V x.P.GS x.P.GS_degree_le
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hpow : SCCutsPre.V0c x.P.GS d c ≤ ((d : ℝ)⁻¹) ^ (R - 1) := by
    have hs := SCCutsPre.N.rIdx_upper hd (hv c) (min_le_left _ _)
    change R ≤ SCTransport.rIdx d (SCCutsPre.V0c x.P.GS d c) at hR
    refine hs.trans ?_
    calc
      _ ≤ (d : ℝ) * ((d : ℝ)⁻¹) ^ R := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hd1.le) hR) (by positivity)
      _ = _ := by
        conv_lhs => rhs; rw [show R = R - 1 + 1 by omega, pow_succ']
        rw [← mul_assoc, mul_inv_cancel₀ (by linarith), one_mul]
  have hfull := (h4 x.V x.P.GS x.P.GS_degree_le).2.2 c (R - 1) (by omega) hpow
  have hac := SCLevels.N.fullBall_acyclic c (A := ⌊(1/20 : ℝ) * R⌋₊ + m) (L := (R-1)/5)
    (by omega) hfull.2
  have hsub : SC.Phi.Geo3.ballLv x.P.GS u ⌊(1/20 : ℝ) * R⌋₊ ≤
      SC.Phi.Geo3.ballLv x.P.GS c (⌊(1/20 : ℝ) * R⌋₊ + m) := by
    intro z hz
    change x.P.GS.edist u z ≤ _ at hz
    change x.P.GS.edist c z ≤ _
    calc x.P.GS.edist c z ≤ x.P.GS.edist c u + x.P.GS.edist u z := SimpleGraph.edist_triangle
      _ ≤ (m : ℕ∞) + (⌊(1/20 : ℝ) * R⌋₊ : ℕ∞) := add_le_add hcu hz
      _ = _ := by push_cast; ring
  exact SimpleGraph.IsAcyclic.embedding (x.P.GS.induceHomOfLE hsub) hac

include hd in
/-- The prescribed vertex is at distance `|y|` from the slab centre (the cuts are geodesic). -/
theorem pctr_dist {G : LabGeom} {g l : ℕ} {a : D8.Shift x} (ha : a ∈ D8.potential x G g l) :
    x.P.GS.edist (D6.center x a.1) (pctr x a) ≤ (a.2.1.length : ℕ∞) := by
  obtain ⟨-, hadj, -, -, -, hyS, -⟩ := pot_facts hd x ha
  have hf := P15.forward hd x _ _ hadj
  have hg := hf.geod a.2.1 (mem_union_left _ hyS)
  change x.P.GS.dist (D6.center x a.1) (pctr x a) = a.2.1.length at hg
  by_cases h0 : a.2.1.length = 0
  · have hy : a.2.1 = [] := List.length_eq_zero_iff.mp h0
    have hu : pctr x a = D6.center x a.1 := by
      unfold pctr; rw [hy]; exact hf.cut.root_lab
    rw [hu, SimpleGraph.edist_self]
    exact bot_le
  · have hr : x.P.GS.Reachable (D6.center x a.1) (pctr x a) := by
      by_contra hn
      exact h0 (hg ▸ (SimpleGraph.dist_eq_zero_of_not_reachable hn))
    rw [← hr.coe_dist_eq_edist, hg]

theorem sys_acyclic (hN : D0.firstTest hd ≤ N) {g ℓ l : ℕ} (α : ↥(region hd x w N g ℓ l)) :
    (x.P.GS.induce (SC.Phi.Geo3.ballLv x.P.GS ((sys hd x w s N g ℓ l).ctr α)
      ⌊(P₀).cstar * ((sys hd x w s N g ℓ l).slab α : ℝ)⌋₊)).IsAcyclic := by
  obtain ⟨hguard, -, -⟩ := region_facts hd x w α
  obtain ⟨-, -, -, -, hbig, -, hg⟩ := pot_facts hd x α.1.2
  have hdist := pctr_dist hd x α.1.2
  have hC := Cstar_ge hd
  have hp4 := firstTest_ge hd
  rw [cstar_eq]
  change (x.P.GS.induce (SC.Phi.Geo3.ballLv x.P.GS (pctr x α.1.1)
      ⌊(1/20 : ℝ) * (D6.slab x α.1.1.1 : ℝ)⌋₊)).IsAcyclic
  have hrad : D6.slab x α.1.1.1 ≤ P15.Geo.radius x.P (D6.center x α.1.1.1) := by
    change SCCutsPre.dyScale (D6.originalDepth x (D6.center x α.1.1.1)) ≤
      D6.originalDepth x (D6.center x α.1.1.1)
    apply SCCutsPre.N.p15_large_aux.dyScale_le_self
    by_contra! h0
    have h1 : D6.originalDepth x (D6.center x α.1.1.1) = 0 := by omega
    have h2 : D6.slab x α.1.1.1 = 1 := by
      change SCCutsPre.dyScale (D6.originalDepth x (D6.center x α.1.1.1)) = 1
      rw [h1]; simp [SCCutsPre.dyScale]
    have : 40 * l ≤ 1 := (Nat.mul_le_mul_right l hC).trans (hbig.trans h2.le)
    omega
  generalize D6.slab x α.1.1.1 = R at hbig hrad ⊢
  have h40 : 40 * l ≤ R := (Nat.mul_le_mul_right l hC).trans hbig
  have hfl : 20 * ⌊(1/20 : ℝ) * R⌋₊ ≤ R := by
    have hf := Nat.floor_le (show 0 ≤ (1 / 20 : ℝ) * R by positivity)
    exact_mod_cast (show (20 : ℝ) * ⌊(1 / 20 : ℝ) * R⌋₊ ≤ R by linarith)
  exact ball_acyclic hd x _ _ R α.1.1.2.1.length (by omega) hrad hdist (by omega)

include hd in
theorem route_chain {G : LabGeom} {g l : ℕ} {a : D8.Shift x} (ha : a ∈ D8.potential x G g l) :
    (route x a).IsChain x.P.GS.Adj := by
  obtain ⟨-, hadj, -, -, -, hyS, -⟩ := pot_facts hd x ha
  have hT := (P15.forward hd x _ _ hadj).cut
  obtain ⟨hh, -, hc⟩ := Walks.mem_pfrom.mp (SCCutsPre.route_mem_pfrom hT a.2.1 (mem_union_left _ hyS))
  unfold route
  apply List.isChain_reverse.2
  have hc' : (a.1.1 :: SCCutsPre.route d (D6.forward x a.1.1 (D6.center x a.1)) a.2.1).IsChain
      x.P.GS.Adj := by
    revert hh hc
    cases SCCutsPre.route d (D6.forward x a.1.1 (D6.center x a.1)) a.2.1 with
    | nil => intro _ _; simp
    | cons c t =>
      intro hh hc
      simp only [List.head?_cons, Option.some.injEq] at hh
      rw [List.isChain_cons_cons]
      exact ⟨by rw [hh]; exact hadj, hc⟩
  exact hc'.imp fun _ _ h => h.symm

theorem route_head (a : D8.Shift x) : (route x a).head? = some (pctr x a) := by
  unfold route pctr
  rw [List.head?_reverse]
  have h := SCCutsPre.route_getLast? (D6.forward x a.1.1 (D6.center x a.1)) a.2.1
  have hne : SCCutsPre.route d (D6.forward x a.1.1 (D6.center x a.1)) a.2.1 ≠ [] := by
    intro he; rw [he] at h; simp at h
  rw [List.getLast?_cons, h]
  rfl

theorem route_last (a : D8.Shift x) : (route x a).getLast? = some a.1.1 := by
  unfold route
  rw [List.getLast?_reverse]
  rfl

/-- Within one list, a prescribed vertex is the centre of at most `(d+2) d` labels: the route is
determined, hence the issuing vertex, and then the label by its predecessor and slot. -/
theorem ctr_card {N g ℓ l : ℕ} (u : x.V) :
    ((univ : Finset ↥(region hd x w N g ℓ l)).filter fun α => pctr x α.1.1 = u).card ≤
      (d + 2) * d := by
  let T := (univ : Finset ↥(region hd x w N g ℓ l)).filter fun α => pctr x α.1.1 = u
  change T.card ≤ _
  rcases T.eq_empty_or_nonempty with he | ⟨α₀, hα₀⟩
  · rw [he]; simp
  have hlst (α : ↥(region hd x w N g ℓ l)) : D8.listNo x α.1.1 = ℓ := (region_facts hd x w α).2.1
  have hroute : ∀ α ∈ T, route x α.1.1 = route x α₀.1.1 := by
    intro α hα
    have hu : pctr x α.1.1 = u := (mem_filter.mp hα).2
    have hu₀ : pctr x α₀.1.1 = u := (mem_filter.mp hα₀).2
    have hl : D8.listNo x α.1.1 = D8.listNo x α₀.1.1 := (hlst α).trans (hlst α₀).symm
    rw [listNo_eq, listNo_eq] at hl
    obtain ⟨-, hl⟩ := Nat.pair_eq_pair.mp hl
    obtain ⟨hlen, hdig⟩ := Nat.pair_eq_pair.mp hl
    apply eq_of_ports x _ _ (route_chain hd x α.1.2) (route_chain hd x α₀.1.2)
      (by rw [route_head, route_head, hu, hu₀])
    apply Nat.ofDigits_inj_of_len_eq (b := d+2) (by omega) _ (ports_lt x _ _) (ports_lt x _ _) hdig
    simp only [List.length_zipWith, List.length_tail]
    omega
  have hv : ∀ α ∈ T, α.1.1.1.1 = α₀.1.1.1.1 := by
    intro α hα
    have h := congrArg List.getLast? (hroute α hα)
    rw [route_last, route_last] at h
    exact Option.some.inj h
  let φ : ↥(region hd x w N g ℓ l) → Option x.V × Fin d := fun α => (α.1.1.1.2.1, α.1.1.1.2.2)
  have hmaps : ∀ α ∈ T, φ α ∈ (insert none ((x.P.GS.neighborFinset α₀.1.1.1.1).image some)) ×ˢ
      (univ : Finset (Fin d)) := by
    intro α hα
    refine mem_product.mpr ⟨?_, mem_univ _⟩
    have hinc := (pot_facts hd x α.1.2).1
    change α.1.1.1.2.1 ∈ _
    unfold D6.incoming at hinc
    revert hinc
    cases α.1.1.1.2.1 with
    | none => intro _; exact mem_insert_self _ _
    | some z =>
      intro hinc
      refine mem_insert_of_mem (mem_image.mpr ⟨z, ?_, rfl⟩)
      rw [SimpleGraph.mem_neighborFinset, ← hv α hα]
      exact hinc.symm
  have hinj : Set.InjOn φ T := by
    intro α hα β hβ he
    have hα' := mem_coe.mp hα
    have hβ' := mem_coe.mp hβ
    have hb : α.1.1.1 = β.1.1.1 :=
      Prod.ext ((hv α hα').trans (hv β hβ').symm)
        (Prod.ext (congrArg Prod.fst he) (congrArg Prod.snd he))
    have hk : α.1.1.2.2 = β.1.1.2.2 := by
      have hl : D8.listNo x α.1.1 = D8.listNo x β.1.1 := (hlst α).trans (hlst β).symm
      rw [listNo_eq, listNo_eq] at hl
      exact Fin.ext (Nat.pair_eq_pair.mp hl).1
    obtain ⟨-, hadj, -, -, -, hyα, -⟩ := pot_facts hd x α.1.2
    obtain ⟨-, -, -, -, -, hyβ, -⟩ := pot_facts hd x β.1.2
    have hpα : pctr x α.1.1 = u := (mem_filter.mp hα').2
    have hpβ : pctr x β.1.1 = u := (mem_filter.mp hβ').2
    unfold pctr at hpα hpβ
    rw [← hb] at hyβ hpβ
    have hy : α.1.1.2.1 = β.1.1.2.1 :=
      (P15.forward hd x _ _ hadj).cut.inj hyα hyβ (hpα.trans hpβ.symm)
    exact Subtype.ext (Subtype.ext (Prod.ext hb (Prod.ext hy hk)))
  apply (card_le_card_of_injOn φ hmaps hinj).trans
  rw [card_product, card_univ, Fintype.card_fin]
  apply Nat.mul_le_mul_right
  apply (card_insert_le _ _).trans
  have : ((x.P.GS.neighborFinset α₀.1.1.1.1).image some).card ≤ d + 1 :=
    card_image_le.trans ((SimpleGraph.card_neighborFinset_eq_degree _ _).le.trans
      (x.P.GS_degree_le _))
  omega

theorem change_along {C : ℝ} {L' N' : ℕ} (hr : P15.Geo.RadOK x.P C L' N') (a b : x.V)
    (p : x.P.GS.Walk a b) : P15.Geo.radius x.P a ≤ P15.Geo.radius x.P b + L' * p.length := by
  induction p with
  | nil => simp
  | @cons a b c hab p ih =>
    rw [SimpleGraph.Walk.length_cons, Nat.mul_add, Nat.mul_one]
    have := hr.step a b hab
    omega

theorem close_radii {C : ℝ} {L' N' : ℕ} (hr : P15.Geo.RadOK x.P C L' N') (a b : x.V) (n : ℕ)
    (hab : x.P.GS.edist a b ≤ (n : ℕ∞)) :
    P15.Geo.radius x.P a ≤ P15.Geo.radius x.P b + L' * n ∧
      P15.Geo.radius x.P b ≤ P15.Geo.radius x.P a + L' * n := by
  obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (by simp) hab)
  have hlen : p.length ≤ n := by
    exact_mod_cast (show (p.length : ℕ∞) ≤ (n : ℕ∞) by rw [hp]; exact hab)
  exact ⟨(change_along x hr a b p).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hlen) _),
    (change_along x hr b a p.reverse).trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (by simpa using hlen)) _)⟩

theorem overlap_arith (L k Cs l R m g N rc rz : ℕ) (hB : 2 * (L * k) + 2 ≤ Cs) (hk : 2 ≤ k)
    (hbig : Cs * l ≤ R) (hg : 4 * (1 + g) + N ≤ l) (hm : m ≤ g)
    (hlo : R ≤ rc) (hhi : rc < 2 * R)
    (h1 : rc ≤ rz + L * (m + k * l)) (h2 : rz ≤ rc + L * (m + k * l)) :
    7 * R < 16 * rz ∧ 16 * rz < 41 * R := by
  have F1 : 2 * (L * k * l) + 2 * l ≤ R := by
    calc 2 * (L * k * l) + 2 * l = (2 * (L * k) + 2) * l := by ring
      _ ≤ Cs * l := Nat.mul_le_mul_right l hB
      _ ≤ R := hbig
  have F2 : 4 * (L * m) + 4 * L ≤ L * l := by
    calc 4 * (L * m) + 4 * L = L * (4 * m + 4) := by ring
      _ ≤ L * l := Nat.mul_le_mul_left L (by omega)
  have F3 : 2 * (L * l) ≤ L * k * l := by
    calc 2 * (L * l) = L * l * 2 := by ring
      _ ≤ L * l * k := Nat.mul_le_mul_left (L * l) hk
      _ = L * k * l := by ring
  have hLn : L * (m + k * l) = L * m + L * k * l := by ring
  rw [hLn] at h1 h2
  have hl1 : 1 ≤ l := by omega
  constructor <;> omega

theorem C1_eq : (P₀).C1 = 2 := (D0.labBase hd).choose_spec.2.2.2.1

theorem Cstar_nbr : 2 * (D0.neighbourGap hd * (2 + D0.walkLen hd)) + 2 ≤ (P₀).Cstar :=
  le_max_right _ _

/-- Enlarged balls of shifted centres still meet at most seven dyadic slabs. -/
theorem sys_overlap {N g ℓ l : ℕ} (j : ℕ) (z : x.V) :
    ((univ.image (sys hd x w s N g ℓ l).slab).filter (fun R => ∃ α,
      (sys hd x w s N g ℓ l).lst α = j ∧ (sys hd x w s N g ℓ l).slab α = R ∧
      (sys hd x w s N g ℓ l).sh α = false ∧
      z ∈ SC.Phi.Geo3.ballLv x.P.GS ((sys hd x w s N g ℓ l).ctr α)
        ⌈((P₀).C1 + (D0.walkLen hd : ℝ)) * (l : ℝ)⌉₊)).card ≤ (P₀).Mslab := by
  let Tset := (univ.image (sys hd x w s N g ℓ l).slab).filter (fun R => ∃ α,
      (sys hd x w s N g ℓ l).lst α = j ∧ (sys hd x w s N g ℓ l).slab α = R ∧
      (sys hd x w s N g ℓ l).sh α = false ∧
      z ∈ SC.Phi.Geo3.ballLv x.P.GS ((sys hd x w s N g ℓ l).ctr α)
        ⌈((P₀).C1 + (D0.walkLen hd : ℝ)) * (l : ℝ)⌉₊)
  change Tset.card ≤ _
  have hpow : ∀ R ∈ Tset, 2 ^ Nat.log 2 R = R := by
    intro R hR
    obtain ⟨α, -, hs, -⟩ := (mem_filter.mp hR).2
    rw [← hs]
    change 2 ^ Nat.log 2 (SCCutsPre.dyScale (D6.originalDepth x (D6.center x α.1.1.1))) =
      SCCutsPre.dyScale (D6.originalDepth x (D6.center x α.1.1.1))
    simp [SCCutsPre.dyScale, Nat.log_pow]
  have he : (Tset.image (Nat.log 2)).card = Tset.card := card_image_of_injOn (by
    intro a ha b hb hab
    change Nat.log 2 a = Nat.log 2 b at hab
    exact (hpow a ha).symm.trans ((congrArg (fun n : ℕ => (2 : ℕ) ^ n) hab).trans (hpow b hb)))
  rw [← he]
  have hM : (P₀).Mslab = 7 := rfl
  rw [hM]
  have hceil : ⌈(41/16 : ℝ) / (7/16)⌉₊ ≤ 6 := Nat.ceil_le.mpr (by norm_num)
  refine le_trans (SCCutsPre.N.p15_large_aux.scale_overlap_card (cLo := 7/16) (cHi := 41/16)
    (rbar := (P15.Geo.radius x.P z : ℝ)) (by norm_num) _ ?_) (by omega)
  intro m hm
  obtain ⟨R, hR, rfl⟩ := mem_image.mp hm
  obtain ⟨α, -, hslab, -, hz⟩ := (mem_filter.mp hR).2
  obtain ⟨hguard, -, -⟩ := region_facts hd x w α
  obtain ⟨-, -, -, -, hbig, -, hg⟩ := pot_facts hd x α.1.2
  have hdist := pctr_dist hd x α.1.2
  have hC := Cstar_ge hd
  change z ∈ SC.Phi.Geo3.ballLv x.P.GS (pctr x α.1.1)
    ⌈((P₀).C1 + (D0.walkLen hd : ℝ)) * (l : ℝ)⌉₊ at hz
  rw [C1_eq, ← Nat.cast_ofNat (n := 2), ← Nat.cast_add, ← Nat.cast_mul, Nat.ceil_natCast] at hz
  change x.P.GS.edist (pctr x α.1.1) z ≤ (((2 + D0.walkLen hd) * l : ℕ) : ℕ∞) at hz
  have hcz : x.P.GS.edist (D6.center x α.1.1.1) z ≤
      ((α.1.1.2.1.length + (2 + D0.walkLen hd) * l : ℕ) : ℕ∞) := by
    calc x.P.GS.edist (D6.center x α.1.1.1) z
        ≤ x.P.GS.edist (D6.center x α.1.1.1) (pctr x α.1.1) + x.P.GS.edist (pctr x α.1.1) z :=
          SimpleGraph.edist_triangle
      _ ≤ (α.1.1.2.1.length : ℕ∞) + (((2 + D0.walkLen hd) * l : ℕ) : ℕ∞) := add_le_add hdist hz
      _ = _ := by push_cast; ring
  obtain ⟨h1, h2⟩ := close_radii x (P15.Geo.radii hd x.P) _ _ _ hcz
  have hslab' : R = SCCutsPre.dyScale (P15.Geo.radius x.P (D6.center x α.1.1.1)) := hslab.symm
  have hrad1 : 1 ≤ P15.Geo.radius x.P (D6.center x α.1.1.1) := by
    by_contra! h0
    have h1' : P15.Geo.radius x.P (D6.center x α.1.1.1) = 0 := by omega
    have : D6.slab x α.1.1.1 = 1 := by
      change SCCutsPre.dyScale (P15.Geo.radius x.P (D6.center x α.1.1.1)) = 1
      rw [h1']; simp [SCCutsPre.dyScale]
    have hh : 40 * l ≤ 1 := (Nat.mul_le_mul_right l hC).trans (hbig.trans this.le)
    omega
  have hlo : R ≤ P15.Geo.radius x.P (D6.center x α.1.1.1) := by
    rw [hslab']; exact SCCutsPre.N.p15_large_aux.dyScale_le_self hrad1
  have hhi : P15.Geo.radius x.P (D6.center x α.1.1.1) < 2 * R := by
    rw [hslab']; exact SCCutsPre.N.p15_large_aux.lt_two_mul_dyScale _
  have hbig' : (P₀).Cstar * l ≤ R := by rw [← hslab]; exact hbig
  obtain ⟨a1, a2⟩ := overlap_arith (D0.neighbourGap hd) (2 + D0.walkLen hd) (P₀).Cstar l R
    α.1.1.2.1.length g N _ _ (Cstar_nbr hd) (by omega) hbig' hguard hg hlo hhi h1 h2
  have hp : (2 : ℝ) ^ Nat.log 2 R = R := by exact_mod_cast hpow R hR
  rw [hp]
  constructor
  · have : (7 : ℝ) * R ≤ 16 * P15.Geo.radius x.P z := by exact_mod_cast a1.le
    linarith
  · have : (16 : ℝ) * P15.Geo.radius x.P z ≤ 41 * R := by exact_mod_cast a2.le
    linarith

include hd in
theorem cost' (R g : ℕ) (hR : 1 ≤ R) (hg : g ≤ R) :
    ((d : ℝ) ^ (2*R)) * (((d+1)*(3*d^(R+g)) * ((d+2)*d) : ℕ) : ℝ) ≤
      Real.exp ((P₀).bcnt * R) * (D0.labMult d : ℝ) := by
  have hb : 40 ≤ D0.slabBound hd := Cstar_ge hd
  have hd0 : (0:ℝ) < d := by positivity
  have hpow : Real.exp ((P₀).bcnt * R) = (d : ℝ) ^ (2 * D0.slabBound hd * R) := by
    change Real.exp (2 * (D0.slabBound hd : ℝ) * Real.log d * R) = _
    rw [← Real.rpow_natCast,Real.rpow_def_of_pos hd0]
    push_cast
    congr 1
    ring
  have ha : d+1 ≤ d^2 := by nlinarith
  have ha' : d+2 ≤ d^2 := by nlinarith
  have hc : 3 ≤ d^2 := by nlinarith
  have hm : 1 ≤ D0.labMult d := Nat.succ_pos _
  have hh : d^(2*R) * ((d+1)*(3*d^(R+g)) * ((d+2)*d)) ≤
      d^(2 * D0.slabBound hd * R) * D0.labMult d := by
    calc d^(2*R) * ((d+1)*(3*d^(R+g)) * ((d+2)*d))
        ≤ d^(2*R) * ((d^2)*(d^2*d^(R+g)) * ((d^2)*d)) := by
          apply Nat.mul_le_mul_left
          exact Nat.mul_le_mul (Nat.mul_le_mul ha (Nat.mul_le_mul_right _ hc))
            (Nat.mul_le_mul_right _ ha')
      _ = d^(3*R + g + 7) := by ring
      _ ≤ d^(2 * D0.slabBound hd * R) := Nat.pow_le_pow_right (by omega) (by nlinarith)
      _ ≤ d^(2 * D0.slabBound hd * R) * D0.labMult d := Nat.le_mul_of_pos_right _ hm
  rw [hpow]
  exact_mod_cast hh

theorem sys_count {N g ℓ l : ℕ} (j R : ℕ) (b : Bool) :
    (((univ : Finset ↥(region hd x w N g ℓ l)).filter (fun α => (sys hd x w s N g ℓ l).lst α = j ∧
      (sys hd x w s N g ℓ l).slab α = R ∧ (sys hd x w s N g ℓ l).sh α = b)).card : ℝ) ≤
      (P₀).Ccnt * Real.exp ((P₀).bcnt * R) * zN5 x.P.GS d (bbList (bbOf x.P w) x.t) := by
  let C := (D0.comparison hd).choose
  let M := D0.labMult d
  let Z₀ := zN5 x.P.GS d (bbList (bbOf x.P w) x.t)
  let E := Real.exp ((P₀).bcnt * R)
  have hc : 0 ≤ C := zero_le_one.trans (D0.comparison hd).choose_spec.1
  have hz : 0 ≤ Z₀ := zero_le_one.trans (zN5_ge_one x.P.GS hd x.P.GS_degree_le _)
  have hp : 0 ≤ E := (Real.exp_pos _).le
  have hc' : C * M ≤ (P₀).Ccnt :=
    mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one))
      (Nat.cast_nonneg _)
  let T := (univ : Finset ↥(region hd x w N g ℓ l)).filter (fun α => (sys hd x w s N g ℓ l).lst α = j ∧
      (sys hd x w s N g ℓ l).slab α = R ∧ (sys hd x w s N g ℓ l).sh α = b)
  change (T.card : ℝ) ≤ (P₀).Ccnt * E * Z₀
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc' hp) hz)
  rcases T.eq_empty_or_nonempty with he | ⟨a, ha⟩
  · rw [he, card_empty, Nat.cast_zero]; positivity
  have hRa : D6.slab x a.1.1.1 = R := (mem_filter.mp ha).2.2.1
  obtain ⟨hguard, -, -⟩ := region_facts hd x w a
  obtain ⟨-, -, -, -, hbig, -, -⟩ := pot_facts hd x a.1.2
  have hC := Cstar_ge hd
  have h40 : 40 * l ≤ R := (Nat.mul_le_mul_right l hC).trans (hRa ▸ hbig)
  have hR1 : 1 ≤ R := by omega
  have hgR : g ≤ R := by omega
  let reach := (P15.Geo.origin x w R).biUnion fun v =>
    (x.P.GS.neighborFinset v).biUnion fun u => SCArms.N.geo_cnt_ball x.P.GS u (R + g)
  have hreach : reach.card ≤ (P15.Geo.origin x w R).card * ((d+1) * (3 * d^(R+g))) := by
    apply card_biUnion_le.trans
    rw [← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro v _
    apply card_biUnion_le.trans
    apply le_trans _ (Nat.mul_le_mul_right _ (x.P.GS_degree_le v))
    rw [← SimpleGraph.card_neighborFinset_eq_degree,← smul_eq_mul,← sum_const]
    exact sum_le_sum fun u _ => SCArms.N.geo_cnt_ball_card hd x.P.GS_degree_le u (R + g)
  let B := (d+1)*(3*d^(R+g)) * ((d+2)*d)
  have hcard : T.card ≤ (P15.Geo.origin x w R).card * B := by
    unfold B
    rw [← Nat.mul_assoc]
    apply le_trans _ (Nat.mul_le_mul_right _ hreach)
    apply P15.Geo.by_fibers T _ (fun α => pctr x α.1.1)
    · intro α hα
      have hRα : D6.slab x α.1.1.1 = R := (mem_filter.mp hα).2.2.1
      obtain ⟨-, -, i, hi, u, hu, hv, he⟩ := region_facts hd x w α
      rw [hRα] at hv he
      exact mem_biUnion.mpr ⟨bbOf x.P w i, mem_filter.mpr ⟨List.mem_toFinset.mpr
        (List.mem_map.mpr ⟨i,List.mem_range.mpr (Nat.lt_succ_of_le hi),rfl⟩),u,hu,hv⟩,
        mem_biUnion.mpr ⟨u,(SimpleGraph.mem_neighborFinset ..).mpr hu,
          SCArms.N.geo_cnt_mem_ball.mpr he⟩⟩
    · intro u _
      exact (card_le_card (fun α hα => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp
        (mem_filter.mp hα).1).2 |> fun _ => (mem_filter.mp hα).2⟩)).trans (ctr_card hd x w u)
  apply (Nat.cast_le.mpr hcard).trans
  rw [Nat.cast_mul]
  apply (mul_le_mul_of_nonneg_right (P15.Geo.origin_card hd x w R) (Nat.cast_nonneg B)).trans
  have hcost : (d : ℝ) ^ (2*R) * B ≤ E * M := cost' hd R g hR1 hgR
  calc
    _ = C * Z₀ * ((d : ℝ) ^ (2*R) * B) := by unfold C Z₀; ring
    _ ≤ C * Z₀ * (E * M) := mul_le_mul_of_nonneg_left hcost (mul_nonneg hc hz)
    _ = _ := by ring

/-- **The regional systems are admissible** at `D0.geometry` at every level. -/
theorem sys_ok (hN : D0.firstTest hd ≤ N) (g ℓ l : ℕ) :
    LabLevelOK x.P.GS d P₀ (D0.walkLen hd) l (zN5 x.P.GS d (bbList (bbOf x.P w) x.t))
      (sys hd x w s N g ℓ l) := by
  refine ⟨?_, ?_, ?_, sys_pair hd x w s, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro α
    change rowSign α.1.1.2.2 = 1 ∨ rowSign α.1.1.2.2 = -1
    unfold rowSign; split <;> simp
  · intro α
    exact Nat.succ_pos _
  · intro α
    change pctr x α.1.1 = (rowPair { D6.graphFrame x s with y := fun _ => α.1.1.2.1 } l
      (α.1.1.1, α.1.1.2.2)).2.lab []
    unfold pctr
    generalize α.1.1.2.2 = k
    fin_cases k <;> simp [rowPair, treeU, subCut, truncCut, D6.graphFrame]
  · intro α h
    exact (Bool.false_ne_true h).elim
  · intro α _
    exact (pot_facts hd x α.1.2).2.2.2.2.1
  · intro α _
    exact sys_acyclic hd x w s hN α
  · intro j R b u
    refine (card_le_card ?_).trans ((ctr_card hd x w u).trans ?_)
    · intro α hα
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hα).2.2.2.2⟩
    · change (d + 2) * d ≤ (d + 1) * D0.labMult d + 1
      unfold D0.labMult D0.copies D0.roles
      have h1 : (d + 2) * d ≤ (d + 1) * (d + 1) := by nlinarith
      have h2 : d + 1 ≤ 3 * ((d + 1) * (4 * (d + 2) + 1)) + 1 := by
        have : d + 1 ≤ (d + 1) * (4 * (d + 2) + 1) := Nat.le_mul_of_pos_right _ (by omega)
        omega
      have h3 := Nat.mul_le_mul_left (d + 1) h2
      omega
  · intro j z
    exact sys_overlap hd x w s j z
  · intro j R b
    exact sys_count hd x w s j R b

end Region

/-! ## Counting the shifted hits at one level -/

section Count
variable {d : ℕ} (hd : 2 ≤ d) (L : Plan d) (x : Instc d) (w : Word d x.t)
local notation "P₀" => D0.geometry hd

theorem rIdx_one : SCTransport.rIdx d 1 = 0 := by simp [SCTransport.rIdx]

/-- A shifted row has a real slot: otherwise its weight is one and `R_i = 0`. -/
theorem slot_of_R (st : D6.Status x) (i : D6.Index d x.t) (r : ℕ)
    (hr : r < (D6.actual x w L st).F.R i) :
    ∃ a u, D6.physical x w i = some a ∧ D4.slotRoot x w a.1 a.2 = some u := by
  change r < SCTransport.rIdx d (D6.weight x w i (D6.physical x w i)) at hr
  revert hr
  cases D6.physical x w i with
  | none => intro hr; simp [D6.weight, rIdx_one] at hr
  | some a =>
    intro hr
    revert hr
    cases hs : D4.slotRoot x w a.1 a.2 with
    | none => intro hr; simp [D6.weight, hs, rIdx_one] at hr
    | some u => intro _; exact ⟨a, u, rfl, hs⟩

theorem center_site {a : D6.Label d} {u : x.V} (hu : D4.slotRoot x w a.1 a.2 = some u) :
    D6.center x (D6.site x w a) = u := by
  unfold D4.slotRoot at hu
  obtain ⟨y, hy, he⟩ := Option.bind_eq_some_iff.mp hu
  have hu' : y = u := by
    split at he
    · exact Option.some.inj he
    · contradiction
  subst hu'
  change (x.P.slots (D6.vertex x w a.1) (D6.previous x w a.1) a.2).getD (D6.vertex x w a.1) = y
  have hprev : D6.previous x w a.1 =
      (if a.1 = 0 then none else some (SCB25.bareVtx x.P w (a.1-1))) := rfl
  rw [hprev]
  change (x.P.slots (SCB25.bareVtx x.P w a.1) _ a.2).getD _ = y
  rw [hy]
  rfl

theorem request_spec {q : D6.Window d x.t} {a : D6.Label d} (h : D6.request x w q = some a) :
    a.1 = q.1.val + q.2.2.1.val ∧ a.1 < x.t ∧ q.2.2.1.val < q.2.1.val ∧
      0 < q.2.2.2.val / (d+2) ∧ a.2.val = q.2.2.2.val % (d+2) := by
  unfold D6.request at h
  dsimp only at h
  split_ifs at h with hc
  obtain ⟨k, hk, he⟩ := Option.bind_eq_some_iff.mp h
  split at he
  · cases he
    unfold D6.atFin at hk
    split_ifs at hk with hlt
    cases hk
    exact ⟨rfl, hc.1, hc.2.1, hc.2.2, rfl⟩
  · contradiction

theorem phys_le {i : D6.Index d x.t} {a : D6.Label d} (h : D6.physical x w i = some a) :
    a.1 ≤ x.t := by
  cases i with
  | inl q => exact (request_spec x w h).2.1.le
  | inr q =>
    have he : (q.1.val, q.2) = a := Option.some.inj h
    rw [← he]
    exact Nat.le_of_lt_succ q.1.isLt

/-- At most `3n+1` rows of length `n` share a physical slot. -/
theorem rows_per_label (n : ℕ) (a : D6.Label d) :
    ((univ : Finset (D6.Index d x.t)).filter fun i =>
      i.len = n ∧ D6.physical x w i = some a).card ≤ 3 * n + 1 := by
  let φ : D6.Index d x.t → ℕ × ℕ := fun i => match i with
    | .inl q => (q.2.2.1.val, q.2.2.2.val / (d+2))
    | .inr _ => (0, 0)
  let U : Finset (ℕ × ℕ) := (range n ×ˢ Ico 1 4) ∪ {(0,0)}
  have hU : U.card ≤ 3 * n + 1 := by
    apply (card_union_le _ _).trans
    simp [card_product]
    omega
  refine (card_le_card_of_injOn φ ?_ ?_).trans hU
  · intro i hi
    obtain ⟨hn, hp⟩ := (mem_filter.mp hi).2
    cases i with
    | inl q =>
      obtain ⟨-, -, hoff, hrole, -⟩ := request_spec x w hp
      have hlen : q.2.1.val = n := hn
      have hr4 : q.2.2.2.val / (d+2) < 4 := by
        apply Nat.div_lt_of_lt_mul
        have := q.2.2.2.isLt
        change q.2.2.2.val < 4 * (d + 2) at this
        linarith
      refine mem_union_left _ (mem_product.mpr ⟨mem_range.mpr ?_, mem_Ico.mpr ⟨hrole, hr4⟩⟩)
      show q.2.2.1.val < n
      omega
    | inr q => exact mem_union_right _ (mem_singleton_self _)
  · intro i hi j hj he
    obtain ⟨hni, hpi⟩ := (mem_filter.mp (mem_coe.mp hi)).2
    obtain ⟨hnj, hpj⟩ := (mem_filter.mp (mem_coe.mp hj)).2
    cases i with
    | inl q =>
      cases j with
      | inl q' =>
        obtain ⟨h1, -, -, -, h5⟩ := request_spec x w hpi
        obtain ⟨h1', -, -, -, h5'⟩ := request_spec x w hpj
        have hoff : q.2.2.1.val = q'.2.2.1.val := congrArg Prod.fst he
        have hdiv : q.2.2.2.val / (d+2) = q'.2.2.2.val / (d+2) := congrArg Prod.snd he
        have hlen : q.2.1.val = q'.2.1.val := (show q.2.1.val = n from hni).trans
          (show q'.2.1.val = n from hnj).symm
        have hst : q.1.val = q'.1.val := by omega
        have hrole : q.2.2.2.val = q'.2.2.2.val := by
          rw [← Nat.div_add_mod q.2.2.2.val (d+2), ← Nat.div_add_mod q'.2.2.2.val (d+2), hdiv,
            ← h5, ← h5']
        exact congrArg Sum.inl (Prod.ext (Fin.ext hst) (Prod.ext (Fin.ext hlen)
          (Prod.ext (Fin.ext hoff) (Fin.ext hrole))))
      | inr q' =>
        have hrole := (request_spec x w hpi).2.2.2.1
        have : q.2.2.2.val / (d+2) = 0 := congrArg Prod.snd he
        omega
    | inr q =>
      cases j with
      | inl q' =>
        have hrole := (request_spec x w hpj).2.2.2.1
        have : 0 = q'.2.2.2.val / (d+2) := congrArg Prod.snd he
        omega
      | inr q' =>
        have h1 : (q.1.val, q.2) = a := Option.some.inj hpi
        have h2 : (q'.1.val, q'.2) = a := Option.some.inj hpj
        have h3 := h1.trans h2.symm
        exact congrArg Sum.inr (Prod.ext (Fin.ext (Prod.mk.inj h3).1) (Prod.mk.inj h3).2)

include hd in
/-- Short slabs are paid deterministically: a slot centre of small radius costs `d^{-2C_* r}`. -/
theorem small_count (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome) (r : ℕ) :
    ((((range (x.t+1)) ×ˢ (univ : Finset (Fin d))).filter fun a : D6.Label d =>
        ∃ u, D4.slotRoot x w a.1 a.2 = some u ∧
          D6.slab x (D6.site x w a) < (P₀).Cstar * r).card : ℝ) ≤
      d * ((D0.comparison hd).choose * (d : ℝ) ^ (2 * (P₀).Cstar * r) *
        zN5 x.P.GS d (bbList (bbOf x.P w) x.t)) := by
  let C := (D0.comparison hd).choose
  let E : ℝ := (d : ℝ) ^ (2 * (P₀).Cstar * r)
  let bb := bbOf x.P w
  have hc : 1 ≤ C := (D0.comparison hd).choose_spec.1
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hE : 0 ≤ E := by positivity
  have hv := SCCutsPre.V0c_pos hd x.V x.P.GS x.P.GS_degree_le
  let A := ((range (x.t+1)) ×ˢ (univ : Finset (Fin d))).filter fun a : D6.Label d =>
    ∃ u, D4.slotRoot x w a.1 a.2 = some u ∧ D6.slab x (D6.site x w a) < (P₀).Cstar * r
  have hone : ∀ a ∈ A, (1 : ℝ) ≤ E * C * SCCutsPre.V0c x.P.GS d (bb a.1) := by
    intro a ha
    obtain ⟨hmem, u, hu, hs⟩ := mem_filter.mp ha
    have hj : a.1 ≤ x.t := Nat.le_of_lt_succ (mem_range.mp (mem_product.mp hmem).1)
    have hadj := (P15.chosen_adj x ht w hw a u hu hj).1
    rw [D6.vertex_eq x w hw] at hadj
    have hcs : D6.center x (D6.site x w a) = u := center_site x w hu
    have hrad : P15.Geo.radius x.P u < 2 * (P₀).Cstar * r := by
      have h2 := SCCutsPre.N.p15_large_aux.lt_two_mul_dyScale (P15.Geo.radius x.P u)
      have : SCCutsPre.dyScale (P15.Geo.radius x.P u) < (P₀).Cstar * r := by
        rw [← hcs]; exact hs
      rw [Nat.mul_assoc]; omega
    have hlow : ((d : ℝ)⁻¹) ^ P15.Geo.radius x.P u ≤ SCCutsPre.V0c x.P.GS d u :=
      SCCutsPre.inv_pow_rIdx_le hd (hv u)
    have hE' : (d : ℝ) ^ P15.Geo.radius x.P u ≤ E := pow_le_pow_right₀ hd1 hrad.le
    have h1 : 1 ≤ E * SCCutsPre.V0c x.P.GS d u := by
      rw [inv_pow] at hlow
      rw [mul_comm, ← inv_le_iff_one_le_mul₀ (by positivity : 0 < E)]
      exact (inv_anti₀ (by positivity) hE').trans hlow
    apply h1.trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((P15.Geo.radii hd x.P).nbr u (bb a.1) hadj.symm) hE
  have hsum : ∑ j ∈ range (x.t+1), SCCutsPre.V0c x.P.GS d (bb j) ≤
      zN5 x.P.GS d (bbList bb x.t) := by
    have he : (bbList bb x.t).toFinset = (range (x.t+1)).image bb := by
      ext u; simp [bbList]
    have hinj : Set.InjOn bb ↑(range (x.t+1)) := fun i hi j hj =>
      (bbOf_isBackbone x.P w hw).2 i j (Nat.le_of_lt_succ (mem_range.mp hi))
        (Nat.le_of_lt_succ (mem_range.mp hj))
    change _ ≤ SCPathCount.pcN1a d x.V x.P.GS (bbList bb x.t) +
      ∑ v ∈ (bbList bb x.t).toFinset, SCCutsPre.V0c x.P.GS d v
    rw [he, sum_image hinj]
    exact le_add_of_nonneg_left (zero_le_one.trans (SCCutsPre.N.p5_aux.pcN1a_ge_one _ d _))
  change (A.card : ℝ) ≤ d * (C * E * zN5 x.P.GS d (bbList bb x.t))
  calc (A.card : ℝ) = ∑ _a ∈ A, (1 : ℝ) := by simp
    _ ≤ ∑ a ∈ A, E * C * SCCutsPre.V0c x.P.GS d (bb a.1) := sum_le_sum hone
    _ ≤ ∑ a ∈ (range (x.t+1)) ×ˢ (univ : Finset (Fin d)),
          E * C * SCCutsPre.V0c x.P.GS d (bb a.1) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun a _ _ =>
          mul_nonneg (mul_nonneg hE (zero_le_one.trans hc)) (hv _).le)
    _ = d * (E * C * ∑ j ∈ range (x.t+1), SCCutsPre.V0c x.P.GS d (bb j)) := by
        rw [sum_product]
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← mul_sum, ← mul_sum]
    _ ≤ d * (E * C * zN5 x.P.GS d (bbList bb x.t)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum
          (mul_nonneg hE (zero_le_one.trans hc))) (Nat.cast_nonneg _)
    _ = _ := by ring

/-- The shifted test of `D10`, unfolded: a short slab, or a retained regular label. -/
theorem hit_cases (st : D6.Status x) (σ : Finset x.V) (i : D6.Index d x.t) (g r : ℕ)
    (h : D10.shiftedHit L x w ⟨∅, σ, st⟩ i g r) :
    ∃ a, D6.physical x w i = some a ∧
      (D6.slab x (D6.site x w a) < (P₀).Cstar * r ∨
        ∃ (y : Wd d) (k : Fin 3) (hm : (D6.site x w a, y, k) ∈ D8.potential x P₀ g r),
          isRetained ((D8.shiftedLabels x st P₀ g r).prox x.P.GS (P₀).K0 r)
            ((D8.shiftedLabels x st P₀ g r).mR (P₀).c0 r) (Real.exp (-(D0.markLoss hd) * r))
            ((D8.shiftedLabels x st P₀ g r).S x.P.GS) ⟨(D6.site x w a, y, k), hm⟩
            (ConcreteD4.restrictS4 x.P.S (ConcreteD.bv σ))) := by
  unfold D10.shiftedHit at h
  rw [dif_pos hd] at h
  obtain ⟨-, h⟩ := h
  revert h
  cases D6.physical x w i with
  | none => intro h; exact h.elim
  | some a =>
    intro h
    refine ⟨a, rfl, ?_⟩
    by_cases hs : D6.slab x (D6.site x w a) < (P₀).Cstar * r
    · exact Or.inl hs
    · right
      simp only [hs, if_false] at h
      exact h

/-- A retained regular label of a path site lies in its regional list and stays retained there. -/
theorem reg_retained (hw : (x.P.bareRun w).isSome) (st : D6.Status x) (N g r : ℕ)
    (hg : 4 * (1 + g) + N ≤ r) (a : D6.Label d) (ha : a.1 ≤ x.t) (y : Wd d) (k : Fin 3)
    (hm : (D6.site x w a, y, k) ∈ D8.potential x P₀ g r) (τ : x.V → Bool)
    (hret : isRetained ((D8.shiftedLabels x st P₀ g r).prox x.P.GS (P₀).K0 r)
      ((D8.shiftedLabels x st P₀ g r).mR (P₀).c0 r) (Real.exp (-(D0.markLoss hd) * r))
      ((D8.shiftedLabels x st P₀ g r).S x.P.GS) ⟨(D6.site x w a, y, k), hm⟩ τ) :
    ∃ hα : (⟨(D6.site x w a, y, k), hm⟩ : ↥(D8.potential x P₀ g r)) ∈
        region hd x w N g (D8.listNo x (D6.site x w a, y, k)) r,
      isRetained ((sys hd x w st N g (D8.listNo x (D6.site x w a, y, k)) r).prox x.P.GS (P₀).K0 r)
        ((sys hd x w st N g (D8.listNo x (D6.site x w a, y, k)) r).mR (P₀).c0 r)
        (Real.exp (-(D0.markLoss hd) * r))
        ((sys hd x w st N g (D8.listNo x (D6.site x w a, y, k)) r).S x.P.GS) ⟨_, hα⟩ τ := by
  obtain ⟨-, hadj, -, -, -, -, hyg⟩ := pot_facts hd x hm
  have hadj' : x.P.GS.Adj (bbOf x.P w a.1) (D6.center x (D6.site x w a)) := by
    have : (D6.site x w a).1 = bbOf x.P w a.1 := by
      change D6.vertex x w a.1 = _; rw [D6.vertex_eq x w hw]
    rw [← this]; exact hadj
  have hd0 : x.P.GS.edist (D6.center x (D6.site x w a)) (pctr x (D6.site x w a, y, k)) ≤
      (g : ℕ∞) := (pctr_dist hd x hm).trans (by exact_mod_cast hyg)
  have hnear : ∀ β : ↥(D8.potential x P₀ g r), D6.slab x β.1.1 = D6.slab x (D6.site x w a) →
      x.P.GS.edist (pctr x (D6.site x w a, y, k)) (pctr x β.1) ≤
        (D6.slab x (D6.site x w a) : ℕ∞) → Near x w g β.1 := by
    intro β hs he
    refine ⟨a.1, ha, D6.center x (D6.site x w a), hadj', hs.symm, ?_⟩
    have h1 : x.P.GS.edist (D6.center x (D6.site x w a)) (pctr x β.1) ≤
        (g : ℕ∞) + (D6.slab x (D6.site x w a) : ℕ∞) :=
      SimpleGraph.edist_triangle.trans (add_le_add hd0 he)
    have h2 : ((D6.slab x β.1.1 + g : ℕ) : ℕ∞) =
        (g : ℕ∞) + (D6.slab x (D6.site x w a) : ℕ∞) := by
      rw [Nat.cast_add, hs, add_comm]
    exact h1.trans h2.symm.le
  have hα : (⟨(D6.site x w a, y, k), hm⟩ : ↥(D8.potential x P₀ g r)) ∈
      region hd x w N g (D8.listNo x (D6.site x w a, y, k)) r :=
    mem_filter.mpr ⟨mem_univ _, hg, rfl, hnear ⟨(D6.site x w a, y, k), hm⟩ rfl (by simp)⟩
  have hrad : (threshM (P₀).c0 r (D6.slab x (D6.site x w a)) false - 1) * ((P₀).K0 * r) ≤
      D6.slab x (D6.site x w a) :=
    P15.Local.radius P₀ r (D0.geometry_ok hd) (by rw [cstar_eq]; norm_num) (by omega) _
  have hlst : ∀ β ∈ region hd x w N g (D8.listNo x (D6.site x w a, y, k)) r,
      (D8.shiftedLabels x st P₀ g r).lst β =
        (D8.shiftedLabels x st P₀ g r).lst ⟨(D6.site x w a, y, k), hm⟩ := by
    intro β hβ
    change D8.listNo x β.1 = D8.listNo x (D6.site x w a, y, k)
    exact (region_facts hd x w ⟨β, hβ⟩).2.1
  have hcl : ∀ β, (D8.shiftedLabels x st P₀ g r).lst β =
        (D8.shiftedLabels x st P₀ g r).lst ⟨(D6.site x w a, y, k), hm⟩ →
      (D8.shiftedLabels x st P₀ g r).slab β =
        (D8.shiftedLabels x st P₀ g r).slab ⟨(D6.site x w a, y, k), hm⟩ →
      (D8.shiftedLabels x st P₀ g r).sh β =
        (D8.shiftedLabels x st P₀ g r).sh ⟨(D6.site x w a, y, k), hm⟩ →
      x.P.GS.edist ((D8.shiftedLabels x st P₀ g r).ctr ⟨(D6.site x w a, y, k), hm⟩)
          ((D8.shiftedLabels x st P₀ g r).ctr β) ≤
        ((((D8.shiftedLabels x st P₀ g r).mR (P₀).c0 r ⟨(D6.site x w a, y, k), hm⟩ - 1) *
          ((P₀).K0 * r) : ℕ) : ℕ∞) →
      β ∈ region hd x w N g (D8.listNo x (D6.site x w a, y, k)) r := by
    intro β hl hs _ he
    change D8.listNo x β.1 = D8.listNo x (D6.site x w a, y, k) at hl
    change D6.slab x β.1.1 = D6.slab x (D6.site x w a) at hs
    change x.P.GS.edist (pctr x (D6.site x w a, y, k)) (pctr x β.1) ≤
      (((threshM (P₀).c0 r (D6.slab x (D6.site x w a)) false - 1) * ((P₀).K0 * r) : ℕ) : ℕ∞) at he
    exact mem_filter.mpr ⟨mem_univ _, hg, hl, hnear β hs (he.trans (Nat.mono_cast hrad))⟩
  exact ⟨hα, retained_restr x.P.GS (P₀).K0 r (P₀).c0 (Real.exp (-(D0.markLoss hd) * r))
    (D8.shiftedLabels x st P₀ g r) (region hd x w N g (D8.listNo x (D6.site x w a, y, k)) r)
    ⟨⟨(D6.site x w a, y, k), hm⟩, hα⟩ hlst hcl τ hret⟩

/-- **Pathwise count at one level.** -/
theorem count_path (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome) (st : D6.Status x)
    (σ : Finset x.V) (n g r : ℕ) (hg : 4 * (1 + g) + D0.firstTest hd ≤ r) :
    (((univ : Finset (D6.Index d x.t)).filter fun i => i.len = n ∧
        r < (D6.actual x w L st).F.R i ∧ D10.shiftedHit L x w ⟨∅, σ, st⟩ i g r).card : ℝ) ≤
      (3 * n + 1 : ℝ) * (d * ((D0.comparison hd).choose * (d : ℝ) ^ (2 * (P₀).Cstar * r) *
          zN5 x.P.GS d (bbList (bbOf x.P w) x.t)) +
        ∑ ℓ ∈ listSet d g, (((univ : Finset ↥(region hd x w (D0.firstTest hd) g ℓ r)).filter
          fun α => isRetained ((sys hd x w st (D0.firstTest hd) g ℓ r).prox x.P.GS (P₀).K0 r)
            ((sys hd x w st (D0.firstTest hd) g ℓ r).mR (P₀).c0 r)
            (Real.exp (-(D0.markLoss hd) * r))
            ((sys hd x w st (D0.firstTest hd) g ℓ r).S x.P.GS) α
            (ConcreteD4.restrictS4 x.P.S (ConcreteD.bv σ))).card : ℝ)) := by
  let N := D0.firstTest hd
  let τ := ConcreteD4.restrictS4 x.P.S (ConcreteD.bv σ)
  let I := (univ : Finset (D6.Index d x.t)).filter fun i => i.len = n ∧
    r < (D6.actual x w L st).F.R i ∧ D10.shiftedHit L x w ⟨∅, σ, st⟩ i g r
  let PL := (range (x.t+1)) ×ˢ (univ : Finset (Fin d))
  let small := PL.filter fun a : D6.Label d =>
    ∃ u, D4.slotRoot x w a.1 a.2 = some u ∧ D6.slab x (D6.site x w a) < (P₀).Cstar * r
  let reg := PL.filter fun a : D6.Label d =>
    ∃ (y : Wd d) (k : Fin 3) (hm : (D6.site x w a, y, k) ∈ D8.potential x P₀ g r),
      isRetained ((D8.shiftedLabels x st P₀ g r).prox x.P.GS (P₀).K0 r)
        ((D8.shiftedLabels x st P₀ g r).mR (P₀).c0 r) (Real.exp (-(D0.markLoss hd) * r))
        ((D8.shiftedLabels x st P₀ g r).S x.P.GS) ⟨(D6.site x w a, y, k), hm⟩ τ
  let ret (ℓ : ℕ) := (univ : Finset ↥(region hd x w N g ℓ r)).filter
    fun α => isRetained ((sys hd x w st N g ℓ r).prox x.P.GS (P₀).K0 r)
      ((sys hd x w st N g ℓ r).mR (P₀).c0 r) (Real.exp (-(D0.markLoss hd) * r))
      ((sys hd x w st N g ℓ r).S x.P.GS) α τ
  -- each counted row maps to its physical slot, in the small or the regular part
  have hphys : ∀ i ∈ I, ∃ a ∈ small ∪ reg, D6.physical x w i = some a := by
    intro i hi
    obtain ⟨hn, hR, hh⟩ := (mem_filter.mp hi).2
    obtain ⟨a, u, hp, hu⟩ := slot_of_R L x w st i r hR
    obtain ⟨a', hp', hc⟩ := hit_cases hd L x w st σ i g r hh
    rw [hp] at hp'
    cases Option.some.inj hp'
    have hPL : a ∈ PL := mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (phys_le x w hp)),
      mem_univ _⟩
    refine ⟨a, ?_, hp⟩
    rcases hc with hs | hr
    · exact mem_union_left _ (mem_filter.mpr ⟨hPL, u, hu, hs⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hPL, hr⟩)
  have hI : I.card ≤ (small ∪ reg).card * (3 * n + 1) := by
    classical
    let f : D6.Index d x.t → D6.Label d := fun i => (D6.physical x w i).getD (0, ⟨0, by omega⟩)
    apply P15.Geo.by_fibers I (small ∪ reg) f
    · intro i hi
      obtain ⟨a, ha, hp⟩ := hphys i hi
      simp only [f, hp, Option.getD_some]
      exact ha
    · intro a _
      refine (card_le_card ?_).trans (rows_per_label x w n a)
      intro i hi'
      obtain ⟨hI, hfa⟩ := mem_filter.mp hi'
      obtain ⟨b, _, hp⟩ := hphys i hI
      have hba : b = a := by simpa [f, hp] using hfa
      rw [hba] at hp
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hI).2.1, hp⟩
  -- regular slots inject into the retained labels of their lists
  have hsite : Set.InjOn (D6.site x w) ↑PL := by
    intro a ha b hb he
    have ha' := Nat.le_of_lt_succ (mem_range.mp (mem_product.mp (mem_coe.mp ha)).1)
    have hb' := Nat.le_of_lt_succ (mem_range.mp (mem_product.mp (mem_coe.mp hb)).1)
    have h1 : D6.vertex x w a.1 = D6.vertex x w b.1 := congrArg Prod.fst he
    rw [D6.vertex_eq x w hw] at h1
    have h2 : a.2 = b.2 := congrArg (fun z => z.2.2) he
    exact Prod.ext ((bbOf_isBackbone x.P w hw).2 _ _ ha' hb' h1) h2
  let flat := (listSet d g).biUnion fun ℓ => (ret ℓ).image fun α => α.1.1
  have hflat : flat.card ≤ ∑ ℓ ∈ listSet d g, (ret ℓ).card :=
    card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)
  have hreg : reg.card ≤ flat.card := by
    classical
    let f : D6.Label d → D8.Shift x := fun a =>
      if h : ∃ (y : Wd d) (k : Fin 3) (hm : (D6.site x w a, y, k) ∈ D8.potential x P₀ g r),
          isRetained ((D8.shiftedLabels x st P₀ g r).prox x.P.GS (P₀).K0 r)
            ((D8.shiftedLabels x st P₀ g r).mR (P₀).c0 r) (Real.exp (-(D0.markLoss hd) * r))
            ((D8.shiftedLabels x st P₀ g r).S x.P.GS) ⟨(D6.site x w a, y, k), hm⟩ τ
      then (D6.site x w a, h.choose, h.choose_spec.choose) else (D6.site x w a, [], 0)
    refine card_le_card_of_injOn f ?_ ?_
    · intro a ha
      have hex := (mem_filter.mp ha).2
      have hPL := (mem_filter.mp ha).1
      have hj := Nat.le_of_lt_succ (mem_range.mp (mem_product.mp hPL).1)
      obtain ⟨hm, hret⟩ := hex.choose_spec.choose_spec
      obtain ⟨hα, hret'⟩ := reg_retained hd x w hw st N g r hg a hj _ _ hm τ hret
      have hfa : f a = (D6.site x w a, hex.choose, hex.choose_spec.choose) := dif_pos hex
      rw [hfa]
      exact mem_biUnion.mpr ⟨_, listNo_mem x hm, mem_image.mpr ⟨⟨_, hα⟩,
        mem_filter.mpr ⟨mem_univ _, hret'⟩, rfl⟩⟩
    · intro a ha b hb he
      have h1 : (f a).1 = D6.site x w a := by unfold f; split <;> rfl
      have h2 : (f b).1 = D6.site x w b := by unfold f; split <;> rfl
      exact hsite (filter_subset _ _ (mem_coe.mp ha)) (filter_subset _ _ (mem_coe.mp hb))
        (h1.symm.trans ((congrArg Prod.fst he).trans h2))
  have hsmall := small_count hd x w ht hw r
  have hn : (0 : ℝ) ≤ 3 * n + 1 := by positivity
  calc (I.card : ℝ) ≤ ((small ∪ reg).card * (3 * n + 1) : ℕ) := Nat.cast_le.mpr hI
    _ ≤ (3 * n + 1 : ℝ) * ((small.card : ℝ) + (reg.card : ℝ)) := by
        push_cast
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_union_le _ _) hn
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hn
        apply add_le_add hsmall
        exact_mod_cast hreg.trans hflat

end Count

/-! ## The tilted mean at one level -/

section Mean
variable {d : ℕ} (hd : 2 ≤ d) (L : Plan d) (x : Instc d) (w : Word d x.t)
local notation "P₀" => D0.geometry hd

open Classical in
/-- The (N13) record bound of `LVN13Stmt` at `D0.geometry`, threshold `D0.markLoss` and first test
level `N1`, with record constant `C13` (levels.md:203–207). -/
def RecBound (N1 : ℕ) (C13 : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v ≤ d + 1) → ∀ (Zc : ℝ), 1 ≤ Zc →
    ∀ (Λ : ℕ → Type) [∀ l, Fintype (Λ l)] [∀ l, DecidableEq (Λ l)]
      (Ls : ∀ l, LabLevel V d (Λ l)),
      (∀ l, N1 ≤ l → LabLevelOK G d (D0.geometry hd) (D0.walkLen hd) l Zc (Ls l)) →
      ∀ (r : ℕ), N1 ≤ r →
      ∀ ν : (V → Bool) → ℝ, (∀ σ, 0 ≤ ν σ) → ∑ σ, ν σ = 1 →
        (∀ σ, SCCutsPre.muC G d σ = 0 → ν σ = 0) →
        ∑ σ, ν σ * recSz (recSet G (D0.geometry hd) N1 r (D0.markLoss hd) Λ Ls σ) +
            SCProb.entR ν (recSet G (D0.geometry hd) N1 r (D0.markLoss hd) Λ Ls) ≤
          C13 * Real.exp ((b2N13 d : ℝ) * (D0.markLoss hd) * r) *
            (Zc + SCProb.kl ν (SCCutsPre.muC G d))

-- A copy of the two-cut spin locality argument of CA1V2_P15_Labels.
theorem cut_on_S {a u : x.V} {T : SCCutsPre.Cut x.V d}
    (hadj : x.P.GS.Adj a u) (h : IsCutOrPin x.P.GS d u a T) (σ : x.V → Bool) :
    fcCut x.P.GS d a T σ = fcCut x.P.GS d a T (ConcreteD4.restrictS4 x.P.S σ) := by
  apply SCLevels.N.tree_fcCut_congr
  intro z hz
  obtain ⟨γ,hγ,rfl⟩ := mem_image.mp hz
  have hm : T.lab γ ∈ x.P.S := by
    rcases h with h | ⟨_,hp,hroot⟩
    · by_cases hnil : γ = []
      · rw [hnil,h.root_lab]
        exact hadj.2.2
      · exact (h.adj _ (mem_union_right _ hγ) hnil).2.2
    · rw [hp,mem_singleton] at hγ
      rw [hγ,hroot]
      exact hadj.2.2
  simp [ConcreteD4.restrictS4,hm]

theorem sys_on_S (st : D6.Status x) (N g ℓ l : ℕ) (α : ↥(region hd x w N g ℓ l))
    (σ : x.V → Bool) :
    (sys hd x w st N g ℓ l).S x.P.GS α σ =
      (sys hd x w st N g ℓ l).S x.P.GS α (ConcreteD4.restrictS4 x.P.S σ) := by
  have ht := sys_pair hd x w st α
  unfold LabLevel.S nestS
  rw [cut_on_S x ht.1 ht.2.1 σ, cut_on_S x ht.1 (Or.inl ht.2.2.1) σ]

theorem sys_retained_on_S (st : D6.Status x) (N g ℓ l : ℕ) (a : ℝ)
    (α : ↥(region hd x w N g ℓ l)) (σ : x.V → Bool) :
    isRetained ((sys hd x w st N g ℓ l).prox x.P.GS (P₀).K0 l) ((sys hd x w st N g ℓ l).mR (P₀).c0 l)
        a ((sys hd x w st N g ℓ l).S x.P.GS) α σ ↔
      isRetained ((sys hd x w st N g ℓ l).prox x.P.GS (P₀).K0 l)
        ((sys hd x w st N g ℓ l).mR (P₀).c0 l) a ((sys hd x w st N g ℓ l).S x.P.GS) α
        (ConcreteD4.restrictS4 x.P.S σ) := by
  have he := sys_on_S hd x w st N g ℓ l
  have hm : markedSet a ((sys hd x w st N g ℓ l).S x.P.GS) σ =
      markedSet a ((sys hd x w st N g ℓ l).S x.P.GS) (ConcreteD4.restrictS4 x.P.S σ) := by
    ext β
    unfold markedSet
    rw [mem_filter,mem_filter,isMark,isMark,he β σ]
  unfold isRetained isMark
  rw [hm,he α σ]

theorem entR_nonneg' {Ω ρ : Type*} [Fintype Ω] [Fintype ρ] [DecidableEq ρ] (ν : Ω → ℝ)
    (hν : ∀ ω, 0 ≤ ν ω) (hν1 : ∑ ω, ν ω = 1) (Rec : Ω → ρ) : 0 ≤ SCProb.entR ν Rec := by
  unfold SCProb.entR
  rw [neg_nonneg]
  refine sum_nonpos fun q _ => ?_
  set pq := ∑ ω ∈ univ.filter (fun ω => Rec ω = q), ν ω
  have h0 : 0 ≤ pq := sum_nonneg fun ω _ => hν ω
  have h1 : pq ≤ 1 := by
    rw [← hν1]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun ω _ _ => hν ω
  have hl : Real.log pq ≤ 0 := Real.log_nonpos h0 h1
  nlinarith

/-- **The tilted mean of the retained shifted labels of one list** is paid by (N13). -/
theorem mean_list (st : D6.Status x) {C13 : ℝ} (hrec : RecBound hd (D0.firstTest hd) C13)
    (ν : Finset x.V → ℝ) (hν : Probe2A5.ProbAC ν (Hid2.spinLaw x.P)) (g ℓ r : ℕ)
    (hr : D0.firstTest hd ≤ r) :
    ∑ σ, ν σ * ((((univ : Finset ↥(region hd x w (D0.firstTest hd) g ℓ r)).filter
        fun α => isRetained ((sys hd x w st (D0.firstTest hd) g ℓ r).prox x.P.GS (P₀).K0 r)
          ((sys hd x w st (D0.firstTest hd) g ℓ r).mR (P₀).c0 r)
          (Real.exp (-(D0.markLoss hd) * r))
          ((sys hd x w st (D0.firstTest hd) g ℓ r).S x.P.GS) α
          (ConcreteD4.restrictS4 x.P.S (ConcreteD.bv σ))).card : ℕ) : ℝ) ≤
      C13 * Real.exp ((b2N13 d : ℝ) * D0.markLoss hd * r) *
        (zN5 x.P.GS d (bbList (bbOf x.P w) x.t) + SCProb.kl ν (Hid2.spinLaw x.P)) := by
  obtain ⟨νB, hνB0, hνB1, hνBac, hkl, hlift⟩ := lift_spinLaw_to_muC hd x.P ν hν
  let N := D0.firstTest hd
  let f : (x.V → Bool) → ℝ := fun τ =>
    ((((univ : Finset ↥(region hd x w N g ℓ r)).filter
        fun α => isRetained ((sys hd x w st N g ℓ r).prox x.P.GS (P₀).K0 r)
          ((sys hd x w st N g ℓ r).mR (P₀).c0 r) (Real.exp (-(D0.markLoss hd) * r))
          ((sys hd x w st N g ℓ r).S x.P.GS) α τ).card : ℕ) : ℝ)
  have hinv : ∀ τ, f τ = f (ConcreteD4.restrictS4 x.P.S τ) := by
    intro τ
    unfold f
    congr 2
    apply filter_congr
    intro α _
    exact sys_retained_on_S hd x w st N g ℓ r _ α τ
  have h1 : ∑ σ, ν σ * f (ConcreteD4.restrictS4 x.P.S (ConcreteD.bv σ)) =
      ∑ σ, ν σ * f (ConcreteD.bv σ) := by
    refine sum_congr rfl fun σ _ => ?_
    rw [← hinv]
  change ∑ σ, ν σ * f (ConcreteD4.restrictS4 x.P.S (ConcreteD.bv σ)) ≤ _
  rw [h1, ← hlift f hinv]
  have hZ : 1 ≤ zN5 x.P.GS d (bbList (bbOf x.P w) x.t) :=
    zN5_ge_one x.P.GS hd x.P.GS_degree_le _
  have hB := hrec x.V x.P.GS x.P.GS_degree_le _ hZ (fun l => ↥(region hd x w N g ℓ l))
    (fun l => sys hd x w st N g ℓ l) (fun l _ => sys_ok hd x w st le_rfl g ℓ l) r hr νB
    hνB0 hνB1 hνBac
  have hent := entR_nonneg' νB hνB0 hνB1
    (recSet x.P.GS (D0.geometry hd) N r (D0.markLoss hd) (fun l => ↥(region hd x w N g ℓ l))
      (fun l => sys hd x w st N g ℓ l))
  rw [← hkl]
  calc ∑ τ, νB τ * f τ
      ≤ ∑ τ, νB τ * recSz (recSet x.P.GS (D0.geometry hd) N r (D0.markLoss hd)
          (fun l => ↥(region hd x w N g ℓ l)) (fun l => sys hd x w st N g ℓ l) τ) :=
        sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left
          (retained_le_recSz x.P.GS (D0.geometry hd) N r hr (D0.markLoss hd)
            (fun l => ↥(region hd x w N g ℓ l)) (fun l => sys hd x w st N g ℓ l) τ) (hνB0 τ)
    _ ≤ _ := (le_add_of_nonneg_right hent).trans hB

/-- **Tilted count at one level and shift**, summed over the lists. -/
theorem count_mean (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome) (st : D6.Status x)
    {C13 : ℝ} (hrec : RecBound hd (D0.firstTest hd) C13)
    (ν : Finset x.V → ℝ) (hν : Probe2A5.ProbAC ν (Hid2.spinLaw x.P)) (n g r : ℕ)
    (hg : 4 * (1 + g) + D0.firstTest hd ≤ r) :
    ∑ σ, ν σ * ((((univ : Finset (D6.Index d x.t)).filter fun i => i.len = n ∧
        r < (D6.actual x w L st).F.R i ∧ D10.shiftedHit L x w ⟨∅, σ, st⟩ i g r).card : ℕ) : ℝ) ≤
      (3 * n + 1 : ℝ) * (d * ((D0.comparison hd).choose * (d : ℝ) ^ (2 * (P₀).Cstar * r) *
          zN5 x.P.GS d (bbList (bbOf x.P w) x.t)) +
        ((listSet d g).card : ℝ) * (C13 * Real.exp ((b2N13 d : ℝ) * D0.markLoss hd * r) *
          (zN5 x.P.GS d (bbList (bbOf x.P w) x.t) + SCProb.kl ν (Hid2.spinLaw x.P)))) := by
  let D : ℝ := d * ((D0.comparison hd).choose * (d : ℝ) ^ (2 * (P₀).Cstar * r) *
    zN5 x.P.GS d (bbList (bbOf x.P w) x.t))
  let ret (ℓ : ℕ) (σ : Finset x.V) : ℝ :=
    ((((univ : Finset ↥(region hd x w (D0.firstTest hd) g ℓ r)).filter
        fun α => isRetained ((sys hd x w st (D0.firstTest hd) g ℓ r).prox x.P.GS (P₀).K0 r)
          ((sys hd x w st (D0.firstTest hd) g ℓ r).mR (P₀).c0 r)
          (Real.exp (-(D0.markLoss hd) * r))
          ((sys hd x w st (D0.firstTest hd) g ℓ r).S x.P.GS) α
          (ConcreteD4.restrictS4 x.P.S (ConcreteD.bv σ))).card : ℕ) : ℝ)
  have hn : (0 : ℝ) ≤ 3 * n + 1 := by positivity
  have hr : D0.firstTest hd ≤ r := by omega
  calc _ ≤ ∑ σ, ν σ * ((3 * n + 1 : ℝ) * (D + ∑ ℓ ∈ listSet d g, ret ℓ σ)) :=
        sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left
          (count_path hd L x w ht hw st σ n g r hg) (hν.1 σ)
    _ = (3 * n + 1 : ℝ) * (D * ∑ σ, ν σ + ∑ ℓ ∈ listSet d g, ∑ σ, ν σ * ret ℓ σ) := by
        have hpt : ∀ σ, ν σ * ((3 * n + 1 : ℝ) * (D + ∑ ℓ ∈ listSet d g, ret ℓ σ)) =
            (3 * n + 1 : ℝ) * (D * ν σ + ∑ ℓ ∈ listSet d g, ν σ * ret ℓ σ) := by
          intro σ
          rw [← Finset.mul_sum]
          ring
        rw [sum_congr rfl (fun σ _ => hpt σ), ← mul_sum, sum_add_distrib, ← mul_sum, sum_comm]
    _ ≤ _ := by
        rw [hν.2.1, mul_one]
        apply mul_le_mul_of_nonneg_left _ hn
        apply add_le_add le_rfl
        rw [← nsmul_eq_mul, ← sum_const]
        exact sum_le_sum fun ℓ _ => mean_list hd x w st hrec ν hν g ℓ r hr

end Mean

/-! ## The shifted (N18) count -/

section Tokens
variable {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (L : Plan d) (p : Par) (x : Instc d)
local notation "P₀" => D0.geometry hd

/-- D0's record bound applies at its first test level (rev5: `D0.firstTest ≥ D0.recordDepth`). -/
theorem recBound : RecBound hd (D0.firstTest hd) (D0.recordConst hd) :=
  (D0.recordDepth hd).choose_spec.choose_spec.2.2 (D0.firstTest hd)
    (le_max_of_le_right (le_max_right _ _))

theorem hit_guard {w : Word d x.t} {a : D6.Draw x} {i : D6.Index d x.t} {g r : ℕ}
    (h : D10.shiftedHit L x w a i g r) : 4 * (1 + g) + D0.firstTest hd ≤ r := by
  unfold D10.shiftedHit at h
  rw [dif_pos hd] at h
  exact h.1

/-- Radius-`R` shifted tokens decompose over shift bounds `g ≤ R` and lengths `n ≤ R`; the level is
`R - n - g`. -/
theorem token_count (w : Word d x.t) (a : D6.Draw x) (R : ℕ) :
    RD14L.evCnt (D10.shiftedDrawTokens L p x w a) R ≤
      ∑ g ∈ range (R+1), ∑ n ∈ range (R+1),
        ((univ : Finset (D6.Index d x.t)).filter fun i => i.len = n ∧
          R - n - g < (D6.actual x w L a.status).F.R i ∧
            D10.shiftedHit L x w a i g (R - n - g)).card := by
  unfold RD14L.evCnt D10.shiftedDrawTokens
  rw [filter_image]
  apply card_image_le.trans
  let T := (range (R+1)).biUnion fun g => (range (R+1)).biUnion fun n =>
    ((univ : Finset (D6.Index d x.t)).filter fun i => i.len = n ∧
      R - n - g < (D6.actual x w L a.status).F.R i ∧ D10.shiftedHit L x w a i g (R - n - g)).image
        fun i => (i, g, R - n - g)
  have hsub : (D10.shifted L p x w a).filter (fun z =>
      (D10.shiftedEvent x z.1 z.2.1 z.2.2).radius = R) ⊆ T := by
    intro z hz
    obtain ⟨hz, hR⟩ := mem_filter.mp hz
    obtain ⟨-, -, hhit, hlt, -, -⟩ := mem_filter.mp hz
    change z.2.2 + (z.1.len + z.2.1) = R at hR
    have he : R - z.1.len - z.2.1 = z.2.2 := by omega
    refine mem_biUnion.mpr ⟨z.2.1, mem_range.mpr (by omega), mem_biUnion.mpr ⟨z.1.len,
      mem_range.mpr (by omega), mem_image.mpr ⟨z.1, mem_filter.mpr ⟨mem_univ _, rfl, ?_, ?_⟩, ?_⟩⟩⟩
    · rw [he]; exact hlt
    · rw [he]; exact hhit
    · rw [he]
  apply (card_le_card hsub).trans
  apply card_biUnion_le.trans
  exact sum_le_sum fun g _ => card_biUnion_le.trans (sum_le_sum fun n _ => card_image_le)

theorem exp_poly (r : ℝ) (hr : 0 ≤ r) : (r + 1) ^ 2 * (3 * r + 1) ≤ 3 * Real.exp (3 * r) := by
  have h1 : r + 1 ≤ Real.exp r := by linarith [Real.add_one_le_exp r]
  have h3 : (r + 1) ^ 3 ≤ Real.exp r ^ 3 := pow_le_pow_left₀ (by linarith) h1 3
  have h4 : Real.exp r ^ 3 = Real.exp (3 * r) := by
    rw [← Real.exp_nat_mul]; norm_num
  nlinarith

theorem pow_exp (a : ℝ) (ha : 0 < a) (n : ℕ) : a ^ n = Real.exp (Real.log a * n) := by
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos ha]

include hd in
/-- The polynomial and list factors are absorbed into `C_shift e^{C_shift R}`. -/
theorem final_bound (R : ℕ) (Z K X : ℝ) (hZ : 0 ≤ Z) (hK : 0 ≤ K) (hX : Z + K ≤ X) :
    ((R:ℝ) + 1) ^ 2 * ((3 * R + 1) * (d * ((D0.comparison hd).choose *
        (d:ℝ) ^ (2 * (P₀).Cstar * R) * Z) +
      ((3 * ((R + 3) * (d + 2) ^ (R + 2)) : ℕ) : ℝ) * (D0.recordConst hd *
        Real.exp ((b2N13 d : ℝ) * D0.markLoss hd * R) * (Z + K)))) ≤
    D0.shift hd * Real.exp (D0.shift hd * R) * X := by
  set C := (D0.comparison hd).choose with hCdef
  set C13 := D0.recordConst hd
  set Cs := (P₀).Cstar
  set b := (b2N13 d : ℝ) * D0.markLoss hd with hbdef
  set r : ℝ := (R : ℝ) with hrdef
  have hr : 0 ≤ r := Nat.cast_nonneg _
  have hC : 0 ≤ C := zero_le_one.trans (D0.comparison hd).choose_spec.1
  have hC13 : 0 ≤ C13 := D0.recordConst_nonneg hd
  have hb : 0 ≤ b := mul_nonneg (Nat.cast_nonneg _) (D0.markLoss_pos hd).le
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hd2 : (0 : ℝ) < d + 2 := by linarith
  have hld : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast (show 1 ≤ d by omega))
  have hld2 : 0 ≤ Real.log ((d : ℝ) + 2) := Real.log_nonneg (by linarith)
  have hX0 : 0 ≤ X := (add_nonneg hZ hK).trans hX
  have hZX : Z ≤ X := le_trans (le_add_of_nonneg_right hK) hX
  have hp1 : (d : ℝ) ^ (2 * Cs * R) = Real.exp ((2 * Cs * Real.log d) * r) := by
    rw [pow_exp _ hd0, hrdef]; push_cast; ring_nf
  have hp2 : ((d : ℝ) + 2) ^ (R + 2) = ((d : ℝ) + 2) ^ 2 * Real.exp (Real.log ((d : ℝ) + 2) * r) := by
    rw [pow_add, mul_comm, pow_exp _ hd2 R]
  have hcast : ((3 * ((R + 3) * (d + 2) ^ (R + 2)) : ℕ) : ℝ) =
      3 * ((r + 3) * ((d : ℝ) + 2) ^ (R + 2)) := by push_cast; ring
  rw [hcast, hp1, hp2]
  have hpoly := exp_poly r hr
  have h3 : 3 * (r + 3) ≤ 9 * Real.exp r := by linarith [Real.add_one_le_exp r]
  set E1 := Real.exp ((2 * Cs * Real.log d) * r)
  set E2 := Real.exp (Real.log ((d : ℝ) + 2) * r)
  set E3 := Real.exp (b * r)
  have hE1 : 0 ≤ E1 := (Real.exp_pos _).le
  have hE2 : 0 ≤ E2 := (Real.exp_pos _).le
  have hE3 : 0 ≤ E3 := (Real.exp_pos _).le
  have hb3 : Real.exp (b * r) = E3 := rfl
  -- the bracket is at most `(d C E1 + 9 (d+2)^2 C13 e^r E2 E3) X`
  have hbr : (3 * r + 1) * (d * (C * E1 * Z) + 3 * ((r + 3) * (((d : ℝ) + 2) ^ 2 * E2)) *
      (C13 * Real.exp ((b2N13 d : ℝ) * D0.markLoss hd * R) * (Z + K))) ≤
      (3 * r + 1) * ((d * C * E1 + 9 * ((d : ℝ) + 2) ^ 2 * C13 * Real.exp r * E2 * E3) * X) := by
    have he3 : Real.exp ((b2N13 d : ℝ) * D0.markLoss hd * R) = E3 := by
      simp only [E3, hbdef, hrdef]
    rw [he3]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hA : d * (C * E1 * Z) ≤ d * C * E1 * X := by
      have := mul_le_mul_of_nonneg_left hZX (by positivity : (0:ℝ) ≤ d * C * E1)
      linarith
    have hB : 3 * ((r + 3) * (((d : ℝ) + 2) ^ 2 * E2)) * (C13 * E3 * (Z + K)) ≤
        9 * ((d : ℝ) + 2) ^ 2 * C13 * Real.exp r * E2 * E3 * X := by
      have hq : 0 ≤ ((d : ℝ) + 2) ^ 2 * E2 * C13 * E3 := by positivity
      calc 3 * ((r + 3) * (((d : ℝ) + 2) ^ 2 * E2)) * (C13 * E3 * (Z + K))
          = (3 * (r + 3)) * (((d : ℝ) + 2) ^ 2 * E2 * C13 * E3) * (Z + K) := by ring
        _ ≤ (9 * Real.exp r) * (((d : ℝ) + 2) ^ 2 * E2 * C13 * E3) * X :=
            mul_le_mul (mul_le_mul_of_nonneg_right h3 hq) hX (add_nonneg hZ hK)
              (mul_nonneg (by positivity) hq)
        _ = _ := by ring
    linarith
  have hrate1 : Real.exp (3 * r) * E1 ≤ Real.exp (D0.shiftRate hd * r) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    unfold D0.shiftRate
    have : 0 ≤ (Real.log ((d : ℝ) + 2) + b + 1) * r := by positivity
    nlinarith
  have hrate2 : Real.exp (3 * r) * (Real.exp r * E2 * E3) ≤ Real.exp (D0.shiftRate hd * r) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    unfold D0.shiftRate
    have : 0 ≤ (2 * (Cs : ℝ) * Real.log d) * r := by positivity
    nlinarith
  have hfin : ((r + 1) ^ 2 * (3 * r + 1)) * (d * C * E1 + 9 * ((d : ℝ) + 2) ^ 2 * C13 *
      Real.exp r * E2 * E3) ≤ D0.shiftPrice hd * Real.exp (D0.shiftRate hd * r) := by
    have hE : 0 ≤ d * C * E1 + 9 * ((d : ℝ) + 2) ^ 2 * C13 * Real.exp r * E2 * E3 := by positivity
    calc ((r + 1) ^ 2 * (3 * r + 1)) * (d * C * E1 + 9 * ((d : ℝ) + 2) ^ 2 * C13 *
          Real.exp r * E2 * E3)
        ≤ (3 * Real.exp (3 * r)) * (d * C * E1 + 9 * ((d : ℝ) + 2) ^ 2 * C13 *
          Real.exp r * E2 * E3) := mul_le_mul_of_nonneg_right hpoly hE
      _ = 3 * (d * C * (Real.exp (3 * r) * E1) + 9 * ((d : ℝ) + 2) ^ 2 * C13 *
          (Real.exp (3 * r) * (Real.exp r * E2 * E3))) := by ring
      _ ≤ 3 * (d * C * Real.exp (D0.shiftRate hd * r) + 9 * ((d : ℝ) + 2) ^ 2 * C13 *
          Real.exp (D0.shiftRate hd * r)) := by
        gcongr
      _ = D0.shiftPrice hd * Real.exp (D0.shiftRate hd * r) := by
        unfold D0.shiftPrice; ring
  have hshift : D0.shiftPrice hd * Real.exp (D0.shiftRate hd * r) ≤
      D0.shift hd * Real.exp (D0.shift hd * r) := by
    have hp := D0.shiftPrice_nonneg hd
    have hq := D0.shiftRate_nonneg hd
    apply mul_le_mul (le_add_of_nonneg_left hq) (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hp) hr)) (Real.exp_pos _).le
      (D0.shift_nonneg hd)
  calc (r + 1) ^ 2 * ((3 * r + 1) * (d * (C * E1 * Z) + 3 * ((r + 3) * (((d : ℝ) + 2) ^ 2 * E2)) *
        (C13 * Real.exp ((b2N13 d : ℝ) * D0.markLoss hd * R) * (Z + K))))
      ≤ (r + 1) ^ 2 * ((3 * r + 1) * ((d * C * E1 + 9 * ((d : ℝ) + 2) ^ 2 * C13 * Real.exp r *
          E2 * E3) * X)) := mul_le_mul_of_nonneg_left hbr (by positivity)
    _ = (((r + 1) ^ 2 * (3 * r + 1)) * (d * C * E1 + 9 * ((d : ℝ) + 2) ^ 2 * C13 *
          Real.exp r * E2 * E3)) * X := by ring
    _ ≤ (D0.shiftPrice hd * Real.exp (D0.shiftRate hd * r)) * X :=
        mul_le_mul_of_nonneg_right hfin hX0
    _ ≤ (D0.shift hd * Real.exp (D0.shift hd * r)) * X := mul_le_mul_of_nonneg_right hshift hX0

/-- **The shifted (N18) count** (levels.md:227, :259–263; stops.md:42): the shifted level
certificates of `D10.shiftedTokens` satisfy `StatN18` with the explicit constant `D0.shift hd`,
fixed before every input. -/
theorem shifted_n18 (ht : 1 ≤ x.t) :
    RD14L.StatN18 x.P (Probe2A5.zWord x.P (D0.path hd ε)) (D0.shift hd) (D10.prob L p x)
      (D10.shiftedTokens L p x) := by
  intro w hw τ ν hν R
  let st := D6.readStatus x L p τ
  change ∑ σ, ν σ * (RD14L.evCnt (D10.shiftedDrawTokens L p x w ⟨∅, σ, st⟩) R : ℝ) ≤
    D0.shift hd * Real.exp (D0.shift hd * R) * (SCProb.kl ν (Hid2.spinLaw x.P) +
      (Probe2A5.zWord x.P (D0.path hd ε) w + Probe2A5.biasBare x.P w))
  let Z₀ := zN5 x.P.GS d (bbList (bbOf x.P w) x.t)
  let K := SCProb.kl ν (Hid2.spinLaw x.P)
  let c (g n : ℕ) (σ : Finset x.V) : ℝ := (((univ : Finset (D6.Index d x.t)).filter fun i =>
      i.len = n ∧ R - n - g < (D6.actual x w L st).F.R i ∧
        D10.shiftedHit L x w ⟨∅, σ, st⟩ i g (R - n - g)).card : ℝ)
  let B : ℝ := (3 * R + 1) * (d * ((D0.comparison hd).choose *
      (d:ℝ) ^ (2 * (P₀).Cstar * R) * Z₀) +
    ((3 * ((R + 3) * (d + 2) ^ (R + 2)) : ℕ) : ℝ) * (D0.recordConst hd *
      Real.exp ((b2N13 d : ℝ) * D0.markLoss hd * R) * (Z₀ + K)))
  have hZ₀ : 1 ≤ Z₀ := zN5_ge_one x.P.GS hd x.P.GS_degree_le _
  have hK : 0 ≤ K := by
    obtain ⟨νB, hνB0, hνB1, hνBac, hkl, -⟩ := lift_spinLaw_to_muC hd x.P ν hν
    have hprob := SCProb.hcMu_prob x.P.GS (fun _ => lamc d) (fun _ => (lamc_pos hd).le)
    have h0 := SCProb.kl_nonneg_of_le νB _ hνB0 hprob.1 hνBac
      (by change ∑ σ, SCProb.hcMu x.P.GS _ σ ≤ _; rw [hprob.2, hνB1])
    change 0 ≤ SCProb.kl ν (Hid2.spinLaw x.P)
    rw [← hkl]
    exact h0
  have hZ5_le : Z₀ ≤ Probe2A5.zWord x.P (D0.path hd ε) w := by
    change SCLevels.zN5 x.P.GS d (SCLevels.bbList (bbOf x.P w) x.t) ≤ _
    rw [(ConcreteD.N.bb_backbone_proof x.P w hw).2]
    exact D0.path_N5 hd ε x.V x.P.GS x.P.GS_degree_le (SCGreen.barePath x.P w).reverse
  have hC : 0 ≤ (D0.comparison hd).choose := zero_le_one.trans (D0.comparison hd).choose_spec.1
  have hB0 : 0 ≤ B := by
    have := D0.recordConst_nonneg hd
    positivity
  have hcell : ∀ g ∈ range (R+1), ∀ n ∈ range (R+1), ∑ σ, ν σ * c g n σ ≤ B := by
    intro g hg n hn
    have hgR : g ≤ R := Nat.le_of_lt_succ (mem_range.mp hg)
    have hnR : n ≤ R := Nat.le_of_lt_succ (mem_range.mp hn)
    by_cases hgd : 4 * (1 + g) + D0.firstTest hd ≤ R - n - g
    · apply (count_mean hd L x w ht hw st (recBound hd) ν hν n g (R - n - g) hgd).trans
      have hl : ((listSet d g).card : ℝ) ≤ ((3 * ((R + 3) * (d + 2) ^ (R + 2)) : ℕ) : ℝ) := by
        apply Nat.cast_le.mpr
        apply (listSet_card g).trans
        apply Nat.mul_le_mul_left
        exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
      have hb : 0 ≤ (b2N13 d : ℝ) * D0.markLoss hd :=
        mul_nonneg (Nat.cast_nonneg _) (D0.markLoss_pos hd).le
      have hC13 := D0.recordConst_nonneg hd
      have hKZ : 0 ≤ Z₀ + K := by linarith
      have hA : (d : ℝ) * ((D0.comparison hd).choose * (d : ℝ) ^ (2 * (P₀).Cstar * (R - n - g)) *
          Z₀) ≤ (d : ℝ) * ((D0.comparison hd).choose * (d : ℝ) ^ (2 * (P₀).Cstar * R) * Z₀) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        apply mul_le_mul_of_nonneg_left _ hC
        exact pow_le_pow_right₀ hd1 (Nat.mul_le_mul_left _ (by omega))
      have hE : D0.recordConst hd * Real.exp ((b2N13 d : ℝ) * D0.markLoss hd * ((R - n - g : ℕ) : ℝ)) *
          (Z₀ + K) ≤ D0.recordConst hd * Real.exp ((b2N13 d : ℝ) * D0.markLoss hd * R) * (Z₀ + K) := by
        apply mul_le_mul_of_nonneg_right _ hKZ
        apply mul_le_mul_of_nonneg_left _ hC13
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) hb)
      have hE0 : 0 ≤ D0.recordConst hd * Real.exp ((b2N13 d : ℝ) * D0.markLoss hd *
          ((R - n - g : ℕ) : ℝ)) * (Z₀ + K) := by positivity
      have hn' : (3 * n + 1 : ℝ) ≤ 3 * R + 1 := by
        have : (n : ℝ) ≤ R := by exact_mod_cast hnR
        linarith
      apply mul_le_mul hn' (add_le_add hA (mul_le_mul hl hE hE0 (Nat.cast_nonneg _)))
        (by positivity) (by positivity)
    · have h0 : ∀ σ, c g n σ = 0 := by
        intro σ
        simp only [c, Nat.cast_eq_zero, card_eq_zero]
        apply eq_empty_of_forall_notMem
        intro i hi
        exact hgd (hit_guard hd L x (mem_filter.mp hi).2.2.2)
      simp only [h0, mul_zero, sum_const_zero]
      exact hB0
  calc ∑ σ, ν σ * (RD14L.evCnt (D10.shiftedDrawTokens L p x w ⟨∅, σ, st⟩) R : ℝ)
      ≤ ∑ σ, ν σ * ∑ g ∈ range (R+1), ∑ n ∈ range (R+1), c g n σ := by
        refine sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left ?_ (hν.1 σ)
        have h := token_count L p x w ⟨∅, σ, st⟩ R
        simp only [c]
        exact_mod_cast h
    _ = ∑ g ∈ range (R+1), ∑ n ∈ range (R+1), ∑ σ, ν σ * c g n σ := by
        simp_rw [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun g _ => sum_comm
    _ ≤ ∑ g ∈ range (R+1), ∑ n ∈ range (R+1), B :=
        sum_le_sum fun g hg => sum_le_sum fun n hn => hcell g hg n hn
    _ = ((R:ℝ) + 1) ^ 2 * B := by
        simp only [sum_const, card_range, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ _ := final_bound hd R Z₀ K _ (zero_le_one.trans hZ₀) hK (by
        have hb := Probe2A5.biasBare_nonneg x.P w
        linarith)

/-- `StatN18` passes to unions of static event lists, adding the constants. -/
theorem statN18_union {V : Type} [Fintype V] [DecidableEq V] {t : ℕ} {P : DirectedProblem V d}
    {Zw : Word d t → ℝ} {Sp St : Type} [Fintype Sp] {μ : St → Sp → ℝ}
    {ES₁ ES₂ : Word d t → Sp → St → Finset (ℕ × ℕ)} {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hZ : ∀ w, 0 ≤ Zw w) (hμ : RD14L.SpinLawProb μ)
    (h₁ : RD14L.StatN18 P Zw C₁ μ ES₁) (h₂ : RD14L.StatN18 P Zw C₂ μ ES₂) :
    RD14L.StatN18 P Zw (C₁ + C₂) μ (fun w σ τ => ES₁ w σ τ ∪ ES₂ w σ τ) := by
  intro w hw τ ν hν r
  have hkl := SCProb.kl_nonneg_of_le ν (μ τ) hν.1 (hμ.1 τ) hν.2.2 (by rw [hμ.2 τ, hν.2.1])
  set A := SCProb.kl ν (μ τ) + (Zw w + Probe2A5.biasBare P w)
  have hA : 0 ≤ A := add_nonneg hkl (add_nonneg (hZ w) (Probe2A5.biasBare_nonneg P w))
  have hev : ∀ σ, (RD14L.evCnt (ES₁ w σ τ ∪ ES₂ w σ τ) r : ℝ) ≤
      RD14L.evCnt (ES₁ w σ τ) r + RD14L.evCnt (ES₂ w σ τ) r := by
    intro σ
    unfold RD14L.evCnt
    rw [filter_union]
    exact_mod_cast card_union_le _ _
  calc ∑ σ, ν σ * (RD14L.evCnt (ES₁ w σ τ ∪ ES₂ w σ τ) r : ℝ)
      ≤ ∑ σ, (ν σ * RD14L.evCnt (ES₁ w σ τ) r + ν σ * RD14L.evCnt (ES₂ w σ τ) r) :=
        sum_le_sum fun σ _ => by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hev σ) (hν.1 σ)
    _ = ∑ σ, ν σ * RD14L.evCnt (ES₁ w σ τ) r + ∑ σ, ν σ * RD14L.evCnt (ES₂ w σ τ) r :=
        sum_add_distrib
    _ ≤ C₁ * Real.exp (C₁ * r) * A + C₂ * Real.exp (C₂ * r) * A :=
        add_le_add (h₁ w hw τ ν hν r) (h₂ w hw τ ν hν r)
    _ ≤ C₁ * Real.exp ((C₁ + C₂) * r) * A + C₂ * Real.exp ((C₁ + C₂) * r) * A := by
        have e1 : Real.exp (C₁ * r) ≤ Real.exp ((C₁ + C₂) * r) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
        have e2 : Real.exp (C₂ * r) ≤ Real.exp ((C₁ + C₂) * r) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
        exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e1 hC₁) hA)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e2 hC₂) hA)
    _ = _ := by ring

end Tokens

/-! ## The shifted (N18) field of the assembly (`CA1V2_Asm.h_shiftedN18`) -/

section Interface
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)

/-- **Revision 5(b): the shifted (N18) count at every admissible instance**, at the constant
`D0.statShift hd ε = D0.shift hd`. This is the hypothesis `h_shiftedN18` of `CA1V2_Asm`. -/
theorem shiftedN18_proof (hx : OK (plan hd Q ε h).K ε p x) :
    RD14L.StatN18 x.P (Probe2A5.zWord x.P (D0.path hd ε)) (D0.statShift hd ε)
      (D10.prob (plan hd Q ε h) p x) (D10.shiftedTokens (plan hd Q ε h) p x) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,ht⟩ := hx
  exact shifted_n18 hd ε (plan hd Q ε h) p x ht

end Interface

end CritFPTAS.CA1V2J.P19S
end
