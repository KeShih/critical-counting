import CritFPTAS.SCN10Defs

/-!
# SCN10 node proof: `annLaw_mix`

Proves the frozen node `SCN10Nodes.annLaw_mix` (`adversary.md` §31.3).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCN10

open Finset CritFPTAS.SCClock

section Average

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- `adversary.md` §31.3: the start law is the mixture of the residual laws over the announced set. -/
theorem annLaw_mix_proof {lam τ : ℝ} (hl : 0 ≤ lam) (hτ : 0 ≤ τ) (S : Finset V) (h : Finset V → ℝ) :
    ∑ A ∈ indepSets G S, annLaw G lam τ S A *
        hcE G (fun _ => lam * Real.exp (-τ)) (availS G S A) (fun J => h (A ∪ J)) =
      hcE G (fun _ => lam) S h := by
  have _ := hτ
  have hl' : 0 ≤ lam * Real.exp (-τ) := mul_nonneg hl (Real.exp_pos _).le
  have hterm : ∀ A ∈ indepSets G S,
      annLaw G lam τ S A *
          hcE G (fun _ => lam * Real.exp (-τ)) (availS G S A) (fun J => h (A ∪ J)) =
        (∑ J ∈ indepSets G (availS G S A),
          (lam * (1 - Real.exp (-τ))) ^ A.card * (lam * Real.exp (-τ)) ^ J.card * h (A ∪ J)) /
          Z G lam S := by
    intro A hA
    unfold annLaw hcE
    rw [if_pos hA, Zw_const]
    have hZA : Z G (lam * Real.exp (-τ)) (availS G S A) ≠ 0 := (Z_pos hl' _).ne'
    rw [div_mul_div_comm, mul_right_comm, mul_div_mul_right _ _ hZA, mul_sum]
    congr 1
    refine sum_congr rfl fun J _ => ?_
    rw [prod_const, ← mul_assoc]
  rw [sum_congr rfl hterm, ← sum_div]
  unfold hcE
  rw [Zw_const]
  congr 1
  have hbinom : ∀ I ∈ indepSets G S,
      (∏ _v ∈ I, lam) * h I =
        ∑ A ∈ I.powerset,
          (lam * (1 - Real.exp (-τ))) ^ A.card * (lam * Real.exp (-τ)) ^ (I \ A).card * h I := by
    intro I _
    have h1 := Finset.sum_pow_mul_eq_add_pow (1 - Real.exp (-τ)) (Real.exp (-τ)) I
    rw [sub_add_cancel, one_pow] at h1
    rw [prod_const]
    calc lam ^ I.card * h I
        = (∑ A ∈ I.powerset, (1 - Real.exp (-τ)) ^ A.card * Real.exp (-τ) ^ (I.card - A.card)) *
            (lam ^ I.card * h I) := by rw [h1, one_mul]
      _ = ∑ A ∈ I.powerset,
            (lam * (1 - Real.exp (-τ))) ^ A.card * (lam * Real.exp (-τ)) ^ (I \ A).card * h I := by
          rw [sum_mul]
          refine sum_congr rfl fun A hA => ?_
          have hAI : A ⊆ I := mem_powerset.mp hA
          have hpow : lam ^ I.card = lam ^ A.card * lam ^ (I \ A).card := by
            rw [← pow_add, card_sdiff_of_subset hAI, Nat.add_sub_of_le (card_le_card hAI)]
          rw [← card_sdiff_of_subset hAI, hpow, mul_pow, mul_pow]
          ring
  rw [sum_congr rfl hbinom]
  have hdisj : ∀ {A J : Finset V}, J ∈ indepSets G (availS G S A) → (A ∪ J) \ A = J := by
    intro A J hJ
    rw [union_sdiff_left]
    refine sdiff_eq_self_of_disjoint (disjoint_left.mpr fun u huJ huA => ?_)
    exact (mem_filter.mp ((mem_indepSets.mp hJ).1 huJ)).2.1 huA
  rw [sum_sigma', sum_sigma']
  refine sum_bij'
    (fun p _ => (⟨p.1 ∪ p.2, p.1⟩ : Σ _ : Finset V, Finset V))
    (fun q _ => (⟨q.2, q.1 \ q.2⟩ : Σ _ : Finset V, Finset V))
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨A, J⟩ hp
    rw [mem_sigma] at hp ⊢
    obtain ⟨hA, hJ⟩ := hp
    refine ⟨?_, mem_powerset.mpr subset_union_left⟩
    rw [mem_indepSets] at hA hJ ⊢
    have hJS : ∀ u ∈ J, u ∈ S ∧ u ∉ A ∧ ∀ v ∈ A, ¬ G.Adj v u := fun u hu => by
      have := mem_filter.mp (hJ.1 hu)
      exact ⟨this.1, this.2⟩
    refine ⟨union_subset hA.1 fun u hu => (hJS u hu).1, ?_⟩
    intro x hx y hy
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · exact hA.2 x hx y hy
    · exact (hJS y hy).2.2 x hx
    · exact fun hadj => (hJS x hx).2.2 y hy hadj.symm
    · exact hJ.2 x hx y hy
  · rintro ⟨I, A⟩ hq
    rw [mem_sigma, mem_powerset] at hq
    obtain ⟨hI, hAI⟩ := hq
    rw [mem_sigma]
    rw [mem_indepSets] at hI
    refine ⟨mem_indepSets.mpr ⟨hAI.trans hI.1, fun x hx y hy => hI.2 x (hAI hx) y (hAI hy)⟩,
      mem_indepSets.mpr ⟨?_, fun x hx y hy => hI.2 x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1⟩⟩
    intro u hu
    obtain ⟨huI, huA⟩ := mem_sdiff.mp hu
    exact mem_filter.mpr ⟨hI.1 huI, huA, fun v hv => hI.2 v (hAI hv) u huI⟩
  · rintro ⟨A, J⟩ hp
    rw [mem_sigma] at hp
    simp [hdisj hp.2]
  · rintro ⟨I, A⟩ hq
    rw [mem_sigma, mem_powerset] at hq
    simp [union_sdiff_of_subset hq.2]
  · rintro ⟨A, J⟩ hp
    rw [mem_sigma] at hp
    simp [hdisj hp.2]

end Average

end CritFPTAS.SCN10
