import CritFPTAS.SCGreenDefs

/-!
# SC-GREEN node [REV-PRE] `barePath_wpre` (obligation `sngreen`)

Node proof of the frozen statement `CritFPTAS.SCGreen.barePath_wpre` (`SCGreenNodes.lean`
line 373, section `revpre` without `[Fintype V]`, frozen v2; design report
`reports/SCGREEN-design.md` §11). Leaf node: `may_assume` is empty and no hypothesis is added.
`barePath_wpre_proof` has, verbatim, the type of the frozen statement (same section variables
`{V : Type*} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)`, same binders); the assembler binds
`barePath_wpre := barePath_wpre_proof P` (the bare name is not declared here, so this file can be
imported next to `SCGreenNodes` for a type comparison).

Source (docstring of the frozen statement, forest.md §1): "Forecasts on a prefix use the fresh
continuation law from its stated history"; on a bare-live word the bare path of its prefix of
length `m` is the bare path with the `t - m` newest vertices dropped.

Proof. Induction on `t`, generalizing `w`, `m`, `hm`. At `t = 0`, `m = 0` and both sides are
`[P.root]`. At `t + 1`: if `m = t + 1` the prefix is the word itself (`barePath_wpre_self`) and
nothing is dropped. If `m ≤ t`, the prefix of length `m` of `w` is the prefix of length `m` of
`Fin.tail w` (`barePath_wpre_tail`: index `i + (t + 1 - m) = (i + (t - m)).succ`); the tail is
bare-live because `bareRun w` is the `Option.bind` of `bareRun (Fin.tail w)`
(`barePath_wpre_tail_live`); `barePath P w = bs.cur :: barePath P (Fin.tail w)` with
`bareRun w = some bs`; and `t + 1 - m = (t - m) + 1` with `List.drop_succ_cons` closes by the
induction hypothesis.

Reuse: `DirectedProblem.bareRun` (ScaleLocal, its defining equation at `t + 1`), `Word`
(Histories), `SCGreen.wpre`, `SCGreen.barePath` (SCGreenDefs); Mathlib `Fin.tail`, `Fin.ext`,
`Fin.val_succ`, `List.drop_succ_cons`, `List.drop_zero`, `Option.isSome_iff_exists`. Nothing new
is defined.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCGreen

open Finset Walks SimpleGraph DeletionTree

section revpre

variable {V : Type*} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-- The prefix of full length is the word itself. -/
lemma barePath_wpre_self {t : ℕ} (w : Word d t) (h : t ≤ t) : wpre w t h = w := by
  funext i
  simp only [wpre]
  congr 1
  apply Fin.ext
  simp

/-- For `m ≤ t`, the prefix of length `m` of a word of length `t + 1` is the prefix of length `m`
of its tail (the most recent letter, at index `0`, is dropped first). -/
lemma barePath_wpre_tail {t : ℕ} (w : Word d (t + 1)) (m : ℕ) (hm : m ≤ t + 1) (hm' : m ≤ t) :
    wpre w m hm = wpre (Fin.tail w) m hm' := by
  funext i
  simp only [wpre, Fin.tail]
  congr 1
  apply Fin.ext
  simp only [Fin.val_succ]
  omega

/-- The tail of a bare-live word is bare-live (`bareRun` at `t + 1` binds the run of the tail). -/
lemma barePath_wpre_tail_live {t : ℕ} (w : Word d (t + 1))
    (hw : (P.bareRun w).isSome = true) : (P.bareRun (Fin.tail w)).isSome = true := by
  cases h : P.bareRun (Fin.tail w) with
  | none =>
    have e : P.bareRun w = (P.bareRun (Fin.tail w)).bind (fun bs => P.bareStep bs (w 0)) := rfl
    rw [e, h] at hw
    simp at hw
  | some _ => rfl

/-- **[REV-PRE] Bare paths of prefixes** (frozen statement `barePath_wpre`, `SCGreenNodes.lean`
line 373, verbatim type). Source (forest.md §1): "Forecasts on a prefix use the fresh continuation
law from its stated history": on a bare-live word, the bare path of its prefix of length `m` is the
bare path with the `t - m` newest vertices dropped. -/
theorem barePath_wpre_proof {t : ℕ} (w : Word d t) (hw : (P.bareRun w).isSome = true) (m : ℕ)
    (hm : m ≤ t) :
    barePath P (wpre w m hm) = (barePath P w).drop (t - m) := by
  induction t generalizing m with
  | zero =>
    obtain rfl : m = 0 := by omega
    rw [barePath_wpre_self w hm]
    rfl
  | succ t ih =>
    rcases Nat.lt_or_ge m (t + 1) with hlt | hge
    · have hm' : m ≤ t := by omega
      have htail := barePath_wpre_tail_live P w hw
      obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp hw
      rw [barePath_wpre_tail w m hm hm', ih (Fin.tail w) htail m hm']
      have hsub : t + 1 - m = (t - m) + 1 := by omega
      have hbp : barePath P w = bs.cur :: barePath P (Fin.tail w) := by
        simp only [barePath, hbs]
      rw [hsub, hbp, List.drop_succ_cons]
    · obtain rfl : m = t + 1 := by omega
      rw [barePath_wpre_self w hm, Nat.sub_self, List.drop_zero]

end revpre

end SCGreen
end CritFPTAS
