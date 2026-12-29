import CritFPTAS.CA1V2_P16K3_TimeEncode
import CritFPTAS.CA1V2_P16K3_ArrowTimePrice

/-! Group pivot menus by the actual mode vectors. Zero products receive a
valid dummy mode. Inside each fibre they are removed before the projection. -/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.TimeMode
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 P16K altAgy altAgy.W2
open Arrow ArrowForest P16K2Skeptic.DartCX P7K
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 4096

variable {d t m n : ℕ}
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)
local notation "L₀" => (plan hd Q ε h)
set_option quotPrecheck false
local notation "Λ₀" => (↥(labelMenu L₀ x w))
local notation "D₀" => ((L₀).block.Dc+1)

theorem group_modes (hr : 1 ≤ p.R) (hw : (x.P.bareRun w).isSome)
    (G : Finset (Finset (CanonPart d x.t)))
    (hG : ∀ B ∈ G, ∃ c, Arrow.Context L₀ p x w c ∧ isOpt L₀ p x c ∧
      Cluster.Closed adj (records L₀ p c) B ∧ Cluster.Linked adj B ∧
      ∀ I ∈ c, EmptySource L₀ p x I)
    (W : CanonPart d x.t → ℝ) (ω : ℝ) (C : Mode → ℝ)
    (E : ℝ) (hE : 0 ≤ E)
    (hact : ∀ u, W u ≠ 0 → ∀ q, Terminal u.core.recd q →
      unitFixedRow L₀ p x w hd η (u.core.recd,q) ≠ 0)
    (hcell : ∀ (k : ℕ) (r : Fin (k+1)) (b : Fin (k+1) → Mode)
      (S : Fin x.t → Finset (Fin (k+1) → CanonPart d x.t))
      (lab : (Fin (k+1) → CanonPart d x.t) → Fin (k+1) → Λ₀),
      (univ.biUnion S).Nonempty →
      (∀ j, ∀ u ∈ S j, pivotAt j (u 0) ∧ Spine G k r u) →
      (∀ u ∈ univ.biUnion S, Covers x w D₀ r b u (fun i => (lab u i).val)) →
      (∀ u ∈ univ.biUnion S, ∀ i q, Terminal (u i).core.recd q →
        unitFixedRow L₀ p x w hd η ((u i).core.recd,q) ≠ 0) →
      ∑ j : Fin x.t, (∑ u ∈ S j,
        Real.exp (ω * (timeRadius hd ε (u 0) : ℝ)) * ∏ i, W (u i)) ^ 2 ≤
          (∏ i, C (b i))^2 * E) :
    ∃ (mode : ∀ k : ℕ, Fin (k+1) → (Fin (k+1) → CanonPart d x.t) → Fin (k+1) → Mode)
      (M : ∀ k : ℕ, Fin (k+1) → Fin (k+1) → Finset Mode),
      (∀ k ∈ range (G.biUnion id).card, ∀ r j,
        ∀ u ∈ menu (G.biUnion id) (pivotAt j) (Spine G) k r,
          ∀ i, mode k r u i ∈ M k r i) ∧
      (∀ k ∈ range (G.biUnion id).card, ∀ r i, ∀ b ∈ M k r i, b.Valid) ∧
      (∀ k ∈ range (G.biUnion id).card, ∀ r, ∀ b ∈ Fintype.piFinset (M k r),
        ∑ j : Fin x.t, (∑ u ∈
          (menu (G.biUnion id) (pivotAt j) (Spine G) k r).filter (fun u => mode k r u = b),
            Real.exp (ω * (timeRadius hd ε (u 0) : ℝ)) * ∏ i, W (u i)) ^ 2 ≤
              (∏ i, C (b i))^2 * E) := by
  have hg : 2 ≤ (L₀).block.g := (show 2 ≤ 6 by decide).trans (le_max_left _ _)
  have pick (k : ℕ) (r : Fin (k+1)) (u : Fin (k+1) → CanonPart d x.t) :
      ∃ b : Fin (k+1) → Mode, (∀ i, (b i).Valid) ∧
        (Spine G k r u ∧ (∀ i, W (u i) ≠ 0) →
          ∃ l : Fin (k+1) → Λ₀, Covers x w D₀ r b u (fun i => (l i).val)) := by
    by_cases he : Spine G k r u ∧ ∀ i, W (u i) ≠ 0
    · obtain ⟨B,hB,hm⟩ := he.1.block
      obtain ⟨c,hc,ho,hcl,_,hs⟩ := hG B hB
      have hh (i : Fin (k+1)) : ∃ l : Λ₀, Labels (u i) l.val := by
        obtain ⟨l,hl,hh⟩ := hc.label hd hr hg ho hs (hcl.1 (hm i))
        exact ⟨⟨l,hl⟩,hh⟩
      choose l hl using hh
      obtain ⟨b,hb⟩ := covers_exists hd Q ε h η hr hw hG he.1
        (fun i => (l i).val) hl (fun i => hact _ (he.2 i))
      exact ⟨b,hb.valid,fun _ => ⟨l,hb⟩⟩
    · exact ⟨fun _ => ⟨1,0,0,0,0,0,.fore,none,.static,.none,.none⟩,
        fun _ => ⟨le_rfl,(by change RowCh.fore ≠ .stop; decide),le_rfl,le_rfl,.inl rfl,trivial,trivial⟩,
        fun hh => (he hh).elim⟩
  choose mode hv hc using pick
  let T (k : ℕ) (r : Fin (k+1)) (j : Fin x.t) :=
    menu (G.biUnion id) (pivotAt j) (Spine G) k r
  let M (k : ℕ) (r : Fin (k+1)) (i : Fin (k+1)) :=
    (univ.biUnion (T k r)).image fun u => mode k r u i
  refine ⟨mode,M,?_,?_,?_⟩
  · exact fun k _ r j u hu i => mem_image.mpr ⟨u,mem_biUnion.mpr ⟨j,mem_univ _,hu⟩,rfl⟩
  · intro k _ r i b hb
    obtain ⟨u,_,rfl⟩ := mem_image.mp hb
    exact hv k r u i
  intro k _ r b _
  let A (j : Fin x.t) := (T k r j).filter (fun u => mode k r u = b)
  let S (j : Fin x.t) := (A j).filter (fun u => ∀ i, W (u i) ≠ 0)
  let V (u : Fin (k+1) → CanonPart d x.t) :=
    Real.exp (ω * (timeRadius hd ε (u 0) : ℝ)) * ∏ i, W (u i)
  have hsum (j : Fin x.t) : ∑ u ∈ A j, V u = ∑ u ∈ S j, V u := by
    symm
    refine sum_subset (filter_subset _ _) fun u hu he => ?_
    have hz : ¬ ∀ i, W (u i) ≠ 0 := fun h => he (mem_filter.mpr ⟨hu,h⟩)
    push Not at hz
    obtain ⟨i,hi⟩ := hz
    exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ i) hi)
  change ∑ j, (∑ u ∈ A j, V u)^2 ≤ _
  simp_rw [hsum]
  by_cases hS : (univ.biUnion S).Nonempty
  · have hs (j : Fin x.t) (u) (hu : u ∈ S j) :
        pivotAt j (u 0) ∧ Spine G k r u :=
      (mem_filter.mp (mem_filter.mp (mem_filter.mp hu).1).1).2.2
    have hlabel (u : Fin (k+1) → CanonPart d x.t) (hu : u ∈ univ.biUnion S) :
        ∃ l : Fin (k+1) → Λ₀, Covers x w D₀ r b u (fun i => (l i).val) := by
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp hu
      rw [← (mem_filter.mp (mem_filter.mp hj).1).2]
      exact hc k r u ⟨(hs j u hj).2,(mem_filter.mp hj).2⟩
    obtain ⟨u₀,hu₀⟩ := hS
    obtain ⟨l₀,_⟩ := hlabel u₀ hu₀
    let lab (u : Fin (k+1) → CanonPart d x.t) :=
      if h : u ∈ univ.biUnion S then (hlabel u h).choose else l₀
    refine hcell k r b S lab ⟨_,hu₀⟩ hs ?_ ?_
    · intro u hu
      simp only [lab,dif_pos hu]
      exact (hlabel u hu).choose_spec
    · intro u hu i
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp hu
      exact hact _ ((mem_filter.mp hj).2 i)
  · have hzero (j : Fin x.t) : S j = ∅ := by
      exact eq_empty_iff_forall_notMem.mpr fun u hu => hS ⟨u,mem_biUnion.mpr ⟨j,mem_univ _,hu⟩⟩
    simpa only [hzero,sum_empty,zero_pow (by decide : (2:ℕ) ≠ 0),sum_const_zero] using
      mul_nonneg (sq_nonneg (∏ i, C (b i))) hE

end CritFPTAS.CA1V2J.P16.P16K3.TimeMode
end
