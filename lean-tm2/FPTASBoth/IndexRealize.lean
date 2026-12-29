import FPTASBoth.Index
import FPTASBoth.Realize

/-! Lift the unary index machines to dependent source environments.
Dimensions may vary at runtime. Only the width of the right factor,
respectively the ordered width list, is supplied for decoding. -/

open Turing.MultiTapeTM

namespace FPTASBoth.Realize
open FPTASBoth.Index

variable {E A : Type} {e : A ↪ List Bool} {ρ : E → A}
  {m n : E → ℕ} {w : (x : E) → Fin (m x) → ℕ}

theorem coord_fst {f : E → Coord} (h : Realize e ρ encCoord f) :
    Realize e ρ encUnary (fun x => (f x).1) :=
  h.post (ComputableInPolyTime.fst encUnary encUnary)

theorem coord_snd {f : E → Coord} (h : Realize e ρ encCoord f) :
    Realize e ρ encUnary (fun x => (f x).2) :=
  h.post (ComputableInPolyTime.snd encUnary encUnary)

/-- Coordinates of the Kronecker unit vector in the compression routine. -/
theorem prodRank (hn : Realize e ρ encUnary n)
    (i : ∀ x, Fin (m x)) (j : ∀ x, Fin (n x))
    (hi : Realize e ρ encUnary (fun x => (i x).val))
    (hj : Realize e ρ encUnary (fun x => (j x).val)) :
    Realize e ρ encUnary (fun x => (finProdFinEquiv (i x,j x)).val) := by
  obtain ⟨f,hf,hfe⟩ := hn
  obtain ⟨g,hg,hge⟩ := hi.pair hj
  refine ⟨_,Index.prodRank_poly hf hg,fun x => ?_⟩
  exact (congrArg₂ Index.prodRank (hfe x) (hge x)).trans (Index.prodRank_eq (i x,j x))

/-- The row and column projections used in the contact Kronecker product. -/
theorem prodUnrank (hn : Realize e ρ encUnary n)
    (k : ∀ x, Fin (m x * n x)) (hk : Realize e ρ encUnary (fun x => (k x).val)) :
    Realize e ρ encCoord
      (fun x => ((finProdFinEquiv.symm (k x)).1.val,(finProdFinEquiv.symm (k x)).2.val)) := by
  obtain ⟨f,hf,hfe⟩ := hn
  obtain ⟨g,hg,hge⟩ := hk
  refine ⟨_,Index.prodUnrank_poly hf hg,fun x => ?_⟩
  exact (congrArg₂ Index.prodUnrank (hfe x) (hge x)).trans (Index.prodUnrank_eq (k x))

theorem widthTotal (hw : Realize e ρ encWidths (fun x => List.ofFn (w x))) :
    Realize e ρ encUnary (fun x => ∑ i, w x i) := by
  obtain ⟨f,hf,he⟩ := hw
  refine ⟨_,Index.total_poly hf,fun x => ?_⟩
  exact (congrArg (fun l : List ℕ => l.sum) (he x)).trans (Fin.sum_ofFn (w x))

theorem sigmaRank (hw : Realize e ρ encWidths (fun x => List.ofFn (w x)))
    (i : ∀ x, Fin (m x)) (j : ∀ x, Fin (w x (i x)))
    (hi : Realize e ρ encUnary (fun x => (i x).val))
    (hj : Realize e ρ encUnary (fun x => (j x).val)) :
    Realize e ρ encUnary
      (fun x => (finSigmaFinEquiv (n := w x) ⟨i x,j x⟩).val) := by
  obtain ⟨f,hf,hfe⟩ := hw
  obtain ⟨g,hg,hge⟩ := hi.pair hj
  refine ⟨_,Index.sigmaRank_poly hf hg,fun x => ?_⟩
  exact (congrArg₂ Index.sigmaRank (hfe x) (hge x)).trans
    (Index.sigmaRank_eq (w := w x) ⟨i x,j x⟩)

/-- Both projections are recovered from the actual address, also with
empty blocks and with widths depending on the input. -/
theorem sigmaUnrank (hw : Realize e ρ encWidths (fun x => List.ofFn (w x)))
    (k : ∀ x, Fin (∑ i, w x i)) (hk : Realize e ρ encUnary (fun x => (k x).val)) :
    Realize e ρ encCoord (fun x =>
      (((finSigmaFinEquiv (n := w x)).symm (k x)).1.val,
        ((finSigmaFinEquiv (n := w x)).symm (k x)).2.val)) := by
  obtain ⟨f,hf,hfe⟩ := hw
  obtain ⟨g,hg,hge⟩ := hk
  refine ⟨_,Index.sigmaUnrank_poly hf hg,fun x => ?_⟩
  exact (congrArg₂ Index.sigmaUnrank (hfe x) (hge x)).trans
    (Index.sigmaUnrank_eq (w := w x) (k x))

#print axioms FPTASBoth.Realize.prodRank
#print axioms FPTASBoth.Realize.prodUnrank
#print axioms FPTASBoth.Realize.sigmaRank
#print axioms FPTASBoth.Realize.sigmaUnrank
end FPTASBoth.Realize

