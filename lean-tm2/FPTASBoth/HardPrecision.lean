import FPTASBoth.Precision
import CritFPTAS.Spec

/-! A fixed function and its actual TM2, including its time polynomial,
are retained when passing to a canonical graph and arbitrary real tolerance. -/
open Turing CritFPTAS
namespace FPTASBoth.HardInput

theorem graph_guarantee {Δ : ℕ} (hΔ : 3 ≤ Δ)
    {f : FPTASInput → ℚ} (M : TM2ComputableInPolyTime inputEnc outputEnc f)
    (ha : ∀ x : FPTASInput, x.Admissible Δ → 1 ≤ x.m →
      |(f x : ℝ) / Z x.graph (lamc (Δ - 1)) Finset.univ - 1| ≤ 1 / (x.m : ℝ))
    {n : ℕ} (G : SimpleGraph (Fin n)) [dG : DecidableRel G.Adj]
    (hd : ∀ v, (Finset.univ.filter (G.Adj v)).card ≤ Δ)
    (ε : ℝ) (hε : 0 < ε) :
    0 < Z G (lamc (Δ - 1)) Finset.univ ∧
    |(f (FPTASInput.ofGraph n G ⌈1 / ε⌉₊) : ℝ) / Z G (lamc (Δ - 1)) Finset.univ - 1| ≤ ε ∧
    (M.outputsFun (FPTASInput.ofGraph n G ⌈1 / ε⌉₊)).steps ≤
      M.time.eval (n + ⌈1 / ε⌉₊ + 2 + n ^ 2 * (2 * n + 3)) := by
  obtain ⟨hm,he,_⟩ := precision_bounds hε
  obtain ⟨hc,hg,hx⟩ := FPTASInput.ofGraph_spec n G ⌈1 / ε⌉₊
  refine ⟨Z_pos (lamc_pos (show 2 ≤ Δ - 1 by omega)).le _,?_,time_le_of_canonical M _ hc⟩
  have transport : ∀ (H : SimpleGraph (Fin n)) (i : DecidableRel H.Adj), H = G →
      @Z (Fin n) H i (lamc (Δ - 1)) Finset.univ = Z G (lamc (Δ - 1)) Finset.univ ∧
      ∀ v, (@Finset.filter _ (H.Adj v) (i v) Finset.univ).card ≤ Δ := by
    intro H i h
    subst H
    constructor
    · congr
    · intro v
      have hcard : (@Finset.filter _ (G.Adj v) (i v) Finset.univ).card =
          (@Finset.filter _ (G.Adj v) (dG v) Finset.univ).card := by congr
      exact hcard.le.trans (hd v)
  obtain ⟨hz,hdeg⟩ := transport _
    (FPTASInput.graphDecidable (FPTASInput.ofGraph n G ⌈1 / ε⌉₊)) hg
  have ha' := ha (FPTASInput.ofGraph n G ⌈1 / ε⌉₊) hdeg (by rw [hx]; exact hm)
  rw [hx] at ha'
  rw [← hz]
  exact ha'.trans he

#print axioms graph_guarantee
end FPTASBoth.HardInput
