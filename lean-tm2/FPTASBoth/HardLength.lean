import CritFPTAS.MilestoneAProgram
import FPTASBoth.HardQuery
import FPTASBoth.ExternalLength

/-! The hard-core output has a polynomial length before a machine for the
inner estimation procedure is supplied. Use the size component of the
existing run theorem at precisely the directed queries reached by the
outer products. The exponent is fixed before the graph and precision. -/

open CritFPTAS CritFPTAS.MSA CritFPTAS.MSA.FPTASInputQ CritFPTAS.MilestoneAAsm
open CriticalCounting.Ising.Cost Turing.MultiTapeTM
namespace FPTASBoth.HardInput

variable {d : ℕ}

theorem address_parameters (a : Visit d) :
    a.x.n + a.x.m + 2 ≤ (encQuery (address a)).length := by
  simp only [address, data, encQuery, encData, length_encProd,
    Turing.MultiTapeTM.encUnary_apply, List.length_replicate]
  omega

theorem query_encoding_bound (K : MSAConsts d) (hk : BoundsK MSATab.tabQ K) :
    ∃ C : ℕ, ∀ a : Visit d,
      (execution K a).time ≤ (encQuery (address a)).length ^ C ∧
      (encRat (estimate K a)).length ≤ 2 * (encQuery (address a)).length ^ C + 2 := by
  obtain ⟨C,h⟩ := execution_bounds K hk
  refine ⟨C,fun a => ?_⟩
  have hp := Nat.pow_le_pow_left (address_parameters a) C
  have he := (h a).2.trans hp
  rw [execution_val] at he
  exact ⟨(h a).1.trans hp,BitLength.of_size he⟩

theorem query_encoding_poly (K : MSAConsts d) (hk : BoundsK MSATab.tabQ K) :
    PolyBounded (fun a : Visit d => (encQuery (address a)).length)
      (fun a => (encRat (estimate K a)).length) := by
  obtain ⟨C,h⟩ := query_encoding_bound K hk
  exact (((PolyBounded.const 2).mul (PolyBounded.self.pow C)).add (.const 2)).mono
    (fun a => (h a).2)

private theorem clipped_size {q : ℚ} {b : ℕ} (hq : sizeQ q ≤ b) :
    sizeQ (clip01Q q) ≤ b + 2 := by
  unfold clip01Q
  rcases le_total 0 (min 1 q) with h | h
  · rw [max_eq_right h]
    rcases le_total 1 q with h' | h'
    · rw [min_eq_left h', sizeQ_one]
      omega
    · rw [min_eq_right h']
      omega
  · rw [max_eq_left h, sizeQ_zero]
    omega

/-- Size of a complete outer factor at one vertex. -/
def factorSize (d b : ℕ) : ℕ :=
  2 * (2 + (sizeQ (lamcQ d) + ((d+1)*(b+2) + 2))) + 1

theorem ordered_product_size (x : FPTASInput) (hx : DegOK d x)
    (z : Finset (Fin x.n) → Fin x.n → ℚ) {b : ℕ}
    (hz : ∀ u v : Fin x.n, x.graph.Adj u v → u < v → sizeQ (z (alive x u v) v) ≤ b) :
    sizeQ (zEstQ (lamcQ d) (nbs x) z Finset.univ (List.finRange x.n)) ≤
      x.n * factorSize d b + 2 := by
  rw [Ordered.z_eq _ _ _ _ _ (List.pairwise_lt_finRange _), Ordered.terms]
  refine (BitLength.map_prod (List.finRange x.n)
    (fun u => Ordered.factor z (lamcQ d) (nbs x) (current x u) u)
    (b := factorSize d b) ?_).trans (by rw [List.length_finRange])
  intro u _
  change sizeQ (Ordered.factor z (lamcQ d) (nbs x) (current x u) u) ≤ _
  have hsort : (nbs x u).Pairwise (· < ·) :=
    List.Pairwise.filter _ (List.pairwise_lt_finRange _)
  have hinner : sizeQ (seqEstQ z ((current x u).erase u) (nbs x u)) ≤
      (d+1)*(b+2) + 2 := by
    rw [Ordered.seq_eq _ _ _ hsort, Ordered.terms]
    have hn : (nbs x u).length ≤ d+1 := hx u
    refine (BitLength.map_prod (nbs x u) (fun v => Ordered.col z (alive x u v) v)
      (b := b+2) ?_).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ hn) 2)
    intro v hv
    change sizeQ (Ordered.col z (alive x u v) v) ≤ _
    rw [Ordered.col]
    split
    · rename_i h
      exact clipped_size (hz u v ((nbs_mem x u v).mp hv) ((alive_self x u v).mp h))
    · rw [sizeQ_one]
      omega
  rw [Ordered.factor, if_pos ((current_mem x u u).mpr le_rfl)]
  apply (sizeQ_add_le _ _).trans
  rw [sizeQ_one, factorSize]
  have hmul := sizeQ_mul_le (lamcQ d) (seqEstQ z ((current x u).erase u) (nbs x u))
  omega

theorem core_size (K : MSAConsts d) (hk : BoundsK MSATab.tabQ K) :
    ∃ C : ℕ, ∀ x : FPTASInput, sizeQ (coreOf MSATab.tabQ K x) ≤
      (inputEnc x).length * factorSize d (((inputEnc x).length+2)^C) + 2 := by
  obtain ⟨C,h⟩ := execution_bounds K hk
  refine ⟨C,fun x => ?_⟩
  have hlen := inputEnc_length_ge x
  have hn : x.n ≤ (inputEnc x).length := by omega
  rw [coreOf]
  split
  · rename_i hv
    delta fptasEstE
    let z := zhatFamE MSATab.tabQ K x.graph (nblOf x) (nblOf_mem x) (nblOf_nodup x)
      hv.1 (epsRound (1 / (x.m : ℚ)))
    refine (ordered_product_size x hv.1 z (b := ((inputEnc x).length+2)^C) ?_).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ hn) 2)
    intro u v ha hu
    let a : Visit d := ⟨x,hv.1,hv.2,u,v,ha,hu⟩
    have he : (execution K a).val = z (alive x u v) v :=
      (execution_val K a).trans (estimate_eq K a)
    rw [← he]
    exact (h a).2.trans (Nat.pow_le_pow_left (Nat.add_le_add_right hlen 2) C)
  · rw [sizeQ_zero]
    omega

theorem fixed_size_poly (Δ : ℕ) (K : κA Δ) (hk : BoundsK MSATab.tabQ K) :
    PolyBounded (fun x : FPTASInput => (inputEnc x).length)
      (fun x => sizeQ (pureFixed Δ K x)) := by
  obtain ⟨C,h⟩ := core_size K hk
  let L := fun x : FPTASInput => (inputEnc x).length
  have hl : PolyBounded L L := .self
  have hq := (hl.add (.const 2)).pow C
  have hr := ((PolyBounded.const (Δ-1+1)).mul (hq.add (.const 2))).add (.const 2)
  have hp := (PolyBounded.const (sizeQ (lamcQ (Δ-1)))).add hr
  have hf := ((PolyBounded.const 2).mul ((PolyBounded.const 2).add hp)).add (.const 1)
  exact ((hl.mul hf).add (.const 2)).mono h

theorem fixed_output_length (Δ : ℕ) (K : κA Δ) (hk : BoundsK MSATab.tabQ K) :
    PolyBounded (fun x : FPTASInput => (inputEnc x).length)
      (fun x => (outputEnc (pureFixed Δ K x)).length) ∧
    PolyBounded (fun x : FPTASInput => (inputEnc x).length)
      (fun x => (pack (outputEnc (pureFixed Δ K x))).length) :=
  BitLength.external_poly (q := pureFixed Δ K) (fixed_size_poly Δ K hk)

#print axioms query_encoding_bound
#print axioms fixed_output_length
end FPTASBoth.HardInput

