import CritFPTAS.SCTiesDefs

/-!
# SC-TIES node proof: `mat_perm_cycles` (`cover.md:13,28,50`, `geometry.md:60`)
-/

noncomputable section

namespace CritFPTAS.SCTies.N

open CritFPTAS.Probe2A2

private lemma iter_reaches_trans {Row Word SetId : Type}
    (A : ArrowData Row Word SetId) {M : Type} (val : M → Row) (f : M → M)
    (hstep : ∀ x : M, A.edge (val x) (val (f x))) :
    ∀ (k : ℕ) (x : M), 1 ≤ k → Relation.TransGen A.edge (val x) (val (f^[k] x))
  | 0, _, hk => by omega
  | 1, x, _ => Relation.TransGen.single (hstep x)
  | k + 2, x, _ => by
      have ih := iter_reaches_trans A val f hstep (k + 1) x (by omega)
      rw [Function.iterate_succ_apply']
      exact Relation.TransGen.tail ih (hstep (f^[k + 1] x))

/-- Matrix-row permutation consequences: matrix rows are periodic, cycles all-matrix, off-cycle non-sinks scalar (`cover.md:13,28,50`, `geometry.md:60`). -/
theorem mat_perm_cycles_proof : MatCyclesStmt := by
  intro Row Word SetId _ _ A hmp
  classical
  let M := {r : Row // ∃ r', A.out r = .matrix r'}
  let f : M → M := fun x =>
    ⟨x.2.choose, hmp.1 x.1 x.2.choose x.2.choose_spec⟩
  have hstep : ∀ x : M, A.edge x.1 (f x).1 := fun x => Or.inr x.2.choose_spec
  have hfinj : Function.Injective f := by
    intro x y hxy
    have hval : x.2.choose = y.2.choose := congr_arg Subtype.val hxy
    apply Subtype.ext
    exact hmp.2 x.1 y.1 x.2.choose x.2.choose_spec (hval.symm ▸ y.2.choose_spec)
  have hper : ∀ r r', A.out r = .matrix r' → IsPeriodic A r := by
    intro r r' hmat
    let x₀ : M := ⟨r, r', hmat⟩
    have hcard : Fintype.card M < Fintype.card (Fin (Fintype.card M + 1)) := by
      simp
    obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (Fintype.card M + 1) => f^[k.1] x₀) hcard
    have hlt_or : (i : ℕ) < j ∨ (j : ℕ) < i := lt_or_gt_of_ne (fun h => hij (Fin.ext h))
    have hex : ∃ a b : ℕ, a < b ∧ f^[a] x₀ = f^[b] x₀ := by
      rcases hlt_or with h | h
      · exact ⟨i, j, h, heq⟩
      · exact ⟨j, i, h, heq.symm⟩
    obtain ⟨a, b, hab, hfab⟩ := hex
    have hsub : f^[b - a] x₀ = x₀ := by
      have hcomp : f^[a] (f^[b - a] x₀) = f^[a] x₀ := by
        rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_lt hab)]
        exact hfab.symm
      exact hfinj.iterate a hcomp
    have htr := iter_reaches_trans A Subtype.val f hstep (b - a) x₀ (by omega)
    unfold IsPeriodic
    simpa [hsub, x₀] using htr
  refine ⟨hper, ?_, ?_, ?_⟩
  · intro r r' hmat x hreach
    induction hreach with
    | refl => exact ⟨r', hmat⟩
    | tail _ he ih =>
        obtain ⟨y, hy⟩ := ih
        have heq : _ = y := edge_unique A he (Or.inr hy)
        subst heq
        exact hmp.1 _ _ hy
  · intro r hnp hsucc
    cases hout : A.out r with
    | none => simp [arrowSucc, hout] at hsucc
    | wall => simp [arrowSucc, hout] at hsucc
    | matrix r' => exact absurd (hper r r' hout) hnp
    | demand t r' => exact ⟨t, r', rfl⟩
  · intro hc4 r hmat
    exact hc4 r r hmat rfl

end CritFPTAS.SCTies.N
