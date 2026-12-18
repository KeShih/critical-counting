import CriticalCounting.Walks.Prop31.Glue.TrialJ
import CriticalCounting.Walks.Prop31.Sec8.Chord

/-!
# Glue/Cmp: L8's comparison data (Setting C) from L6's instance, and its hypotheses `CmpHyp`

Lane L12 (glue). Paper (§6, tex 499–501, and B3 (1.1)):

> The prior `D` and the vacancies `U` of the assignment enter every row without pruning the tree.
> Deleted sites have angle zero.
>
> (1.1) `Y^{D'}_w(U) = (1 − J_w) F((1[wi ∈ 𝒯] Y^{D'}_{wi}(U))_{i ≤ d})`, `J_w = 1[v_w ∈ U]`,
> for `w ∈ 𝒯_y` with `v_w ∉ D'`.

L8's §8 is stated for abstract comparison data `Sec8.CmpData d ι` (two angle families `Y1`, `Y2`, a
common mask `J`, a stopping rule) under `Sec8.CmpHyp` (the Gibbs recursion (1.1) at nonstopped rows
for both families with the same mask, `J ∈ {0,1}`, angles in `[0,2]`). Here the data come from
L6's concrete instance: `Y1 = Yfam … D₁`, `Y2 = Yfam … D₂`, `J = Jfam … ∅` (the mask `1[v_p ∈ U]`),
on `ι = 𝒜_s`.

## Main statements
* `cmpOf P Dw st₀ D₁ D₂ keep stop s : CmpData d (AsgS Ω s)`.
* `Yfam_gibbs`: at a kept live row whose vertex is not in the prior and whose children are kept,
  `Y_p = (1 − J_p) F(Y_{p1}, …, Y_{pd})` pointwise (from `PortNumbering.gibbs` on the masked state).
* **`cmpHyp_of`**: if every nonstopped row is kept, has kept children, is live, and its vertex
  avoids both priors ("at a common fixed failure one may simply stop"), then
  `CmpHyp (cmpOf …)`.

## Deviations
None. The requirement that rows with `v_p ∈ D₁ ∪ D₂` be stopped is the paper's convention (1.1)
holds only for `v_w ∉ D'`; dead rows must be stopped as well (their angle is `0`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Glue

open Transport Sec8 FC Lift Asg
open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Scale

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d)
  {κ : Type*} [Fintype κ] [DecidableEq κ] {Ω : κ → Type*} [∀ j, DecidableEq (Ω j)]
  [∀ j, Fintype (Ω j)]

/-- **L8's comparison data from L6's instance**: two priors, common mask `1[v_p ∈ U]`. -/
def cmpOf (Dw : ∀ j, Ω j → Finset V) (st₀ : HState V d) (D₁ D₂ : Finset V)
    (keep stop : List (Fin d) → Bool) (s : ℕ) : CmpData d (AsgS Ω s) where
  Y1 := Yfam P Dw st₀ D₁ keep s
  Y2 := Yfam P Dw st₀ D₂ keep s
  J := Jfam P Dw st₀ ∅ keep s
  stop := stop

/-- The angle of a child, through the masked state. -/
lemma stAngle_child_mask {sp : HState V d} (E : Finset V) (k : Fin d) :
    PortNumbering.stAngle G (lamC d) (P.child ⟨sp.S \ E, sp.x, sp.inc⟩ k) =
      match P.child sp k with
      | none => 0
      | some c => hcAngle G (lamC d) (c.S \ E) c.x := by
  rw [child_eq P sp k, child_eq P ⟨sp.S \ E, sp.x, sp.inc⟩ k]
  simp only
  rcases P.nbr sp.x (sp.inc.succAbove k) with _ | c
  · rfl
  · simp only [Option.bind_some]
    by_cases h1 : c ∈ sp.S \ er P (sp.x, sp.inc) k
    · rw [if_pos h1]
      simp only
      have hset : (sp.S \ E) \ er P (sp.x, sp.inc) k = (sp.S \ er P (sp.x, sp.inc) k) \ E := by
        rw [sdiff_sdiff_comm]
      by_cases h2 : c ∈ (sp.S \ E) \ er P (sp.x, sp.inc) k
      · rw [if_pos h2]
        simp only [PortNumbering.stAngle, hset]
      · rw [if_neg h2]
        simp only [PortNumbering.stAngle]
        rw [hset] at h2
        simp only [hcAngle, h2, if_false]
    · rw [if_neg h1]
      have h2 : c ∉ (sp.S \ E) \ er P (sp.x, sp.inc) k := by
        intro h; apply h1
        simp only [mem_sdiff] at h ⊢; exact ⟨h.1.1, h.2⟩
      rw [if_neg h2]
      rfl

/-- **(1.1) for `Yfam`** at a kept live row with kept children and vertex outside the prior. -/
theorem Yfam_gibbs (hd : 2 ≤ d) (Dw : ∀ j, Ω j → Finset V) {st₀ : HState V d}
    (h₀ : P.Good st₀) (D : Finset V) (keep : List (Fin d) → Bool) (s : ℕ) {p : List (Fin d)}
    {sp : HState V d} (hp : runL P st₀ p = some sp) (hkp : keep p = true)
    (hkc : ∀ i, keep (p ++ [i]) = true) (hD : sp.x ∉ D) (a : AsgS Ω s) :
    Yfam P Dw st₀ D keep s p a =
      (1 - Jfam P Dw st₀ ∅ keep s p a) *
        angF (lamC d) (fun i => Yfam P Dw st₀ D keep s (p ++ [i]) a) := by
  have hgp := runL_good P h₀ hp
  have hJ : Jfam P Dw st₀ ∅ keep s p a = maskS Dw ∅ sp.x s a := by
    simp only [Jfam, hkp, if_true, hp]
  have hY : Yfam P Dw st₀ D keep s p a = hcAngle G (lamC d) (sp.S \ (D ∪ U Dw a.1)) sp.x := by
    simp only [Yfam, hkp, if_true, angL, hp]
  have hch : ∀ i, Yfam P Dw st₀ D keep s (p ++ [i]) a =
      match P.child sp i with
      | none => 0
      | some c => hcAngle G (lamC d) (c.S \ (D ∪ U Dw a.1)) c.x := by
    intro i
    have hr : runL P st₀ (p ++ [i]) = P.child sp i := by
      rw [runL_append, hp, Option.bind_some, runL_cons]
      cases P.child sp i <;> rfl
    simp only [Yfam, hkc i, if_true, angL, hr]
    rcases P.child sp i with _ | c <;> rfl
  rw [hJ, hY]
  simp only [hch]
  by_cases hU : sp.x ∈ U Dw a.1
  · have h1 : maskS Dw ∅ sp.x s a = 1 := by simp [maskS, hU]
    have h2 : sp.x ∉ sp.S \ (D ∪ U Dw a.1) := by simp [hU]
    rw [h1, sub_self, zero_mul]
    simp only [hcAngle, h2, if_false]
  · have h1 : maskS Dw ∅ sp.x s a = 0 := by simp [maskS, hU]
    rw [h1, sub_zero, one_mul]
    have hgm : P.Good ⟨sp.S \ (D ∪ U Dw a.1), sp.x, sp.inc⟩ :=
      ⟨by simp only [mem_sdiff, mem_union, not_or]; exact ⟨hgp.1, hD, hU⟩,
        fun u hu => fun h => hgp.2 u hu (mem_sdiff.mp h).1⟩
    rw [P.gibbs (lamC_pos hd).le hgm]
    congr 1
    funext k
    exact stAngle_child_mask P (D ∪ U Dw a.1) k

lemma Yfam_mem (hd : 2 ≤ d) (Dw : ∀ j, Ω j → Finset V) (st₀ : HState V d) (D : Finset V)
    (keep : List (Fin d) → Bool) (s : ℕ) (p : List (Fin d)) (a : AsgS Ω s) :
    Yfam P Dw st₀ D keep s p a ∈ Set.Icc (0 : ℝ) 2 := by
  have h2 := A0_lt_two hd
  unfold Yfam angL
  split_ifs
  · rcases runL P st₀ p with _ | s'
    · exact ⟨le_rfl, by norm_num⟩
    · have h := hcAngle_mem (G := G) hd (s'.S \ (D ∪ U Dw a.1)) s'.x
      exact ⟨h.1, h.2.trans h2.le⟩
  · exact ⟨le_rfl, by norm_num⟩

lemma Jfam_01 (Dw : ∀ j, Ω j → Finset V) (st₀ : HState V d) (D : Finset V)
    (keep : List (Fin d) → Bool) (s : ℕ) (p : List (Fin d)) (a : AsgS Ω s) :
    Jfam P Dw st₀ D keep s p a = 0 ∨ Jfam P Dw st₀ D keep s p a = 1 := by
  unfold Jfam
  split_ifs
  · rcases runL P st₀ p with _ | s'
    · exact Or.inl rfl
    · simp only [maskS]; split_ifs <;> simp
  · exact Or.inl rfl

/-- **`CmpHyp` for L6's instance**: L8's Setting-C hypotheses hold for `cmpOf`, provided the
stopping rule stops every row that is cut, has a cut child, is dead, or whose vertex lies in a prior. -/
theorem cmpHyp_of (hd : 2 ≤ d) (Dw : ∀ j, Ω j → Finset V) {st₀ : HState V d} (h₀ : P.Good st₀)
    (D₁ D₂ : Finset V) (keep stop : List (Fin d) → Bool) (s : ℕ)
    (hstop : ∀ p, stop p = false → keep p = true ∧ (∀ i, keep (p ++ [i]) = true) ∧
      ∃ sp, runL P st₀ p = some sp ∧ sp.x ∉ D₁ ∧ sp.x ∉ D₂) :
    CmpHyp (cmpOf P Dw st₀ D₁ D₂ keep stop s) where
  rec1 p hp a := by
    obtain ⟨hk, hkc, sp, hsp, h1, -⟩ := hstop p hp
    exact Yfam_gibbs P hd Dw h₀ D₁ keep s hsp hk hkc h1 a
  rec2 p hp a := by
    obtain ⟨hk, hkc, sp, hsp, -, h2⟩ := hstop p hp
    exact Yfam_gibbs P hd Dw h₀ D₂ keep s hsp hk hkc h2 a
  J01 p a := Jfam_01 P Dw st₀ ∅ keep s p a
  box1 p a := Yfam_mem P hd Dw st₀ D₁ keep s p a
  box2 p a := Yfam_mem P hd Dw st₀ D₂ keep s p a

end CriticalCounting.Walks.Prop31.Glue
