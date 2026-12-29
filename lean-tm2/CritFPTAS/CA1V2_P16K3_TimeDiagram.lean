import CritFPTAS.CA1V2_P16K3_TimeForm
import CritFPTAS.CA1V2_P16K3_TimeSlot

/-! Build a geometric diagram from a nonempty collection of labelled
orbits. Only adjacent labels occurring together receive a positive test.
On a forecast return the test is the pivot total. -/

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
local notation "N₀" => (Fin (n+1))
local notation "Y₀" => (N₀ → CanonPart d x.t)

theorem diagram_exists
    (G : Finset (Finset (CanonPart d x.t)))
    (hG : ∀ B ∈ G, ∃ c, Arrow.Context L₀ p x w c ∧ isOpt L₀ p x c ∧
      Cluster.Closed adj (records L₀ p c) B ∧ Cluster.Linked adj B ∧
      ∀ I ∈ c, EmptySource L₀ p x I)
    (r : N₀) (b : N₀ → Mode) (U : Finset Y₀) (hne : U.Nonempty)
    (lab : Y₀ → N₀ → Λ₀)
    (hsp : ∀ u ∈ U, Spine G n r u)
    (hc : ∀ u ∈ U, Covers x w D₀ r b u (fun i => (lab u i).val))
    (hn : ∀ u ∈ U, ∀ i q, Terminal (u i).core.recd q →
      unitFixedRow L₀ p x w hd η ((u i).core.recd,q) ≠ 0)
    (f : Λ₀ → ℝ) (V : Fin x.t → ℝ) (W : Finset Λ₀ → Λ₀ → ℝ)
    (hV : ∀ j, 0 ≤ V j) (hW : ∀ S l, 0 ≤ W S l)
    (hzero : ∀ S l, l ∉ S → W S l = 0)
    (hprod : ∀ S l, l ∈ S → W S l * V l.val.1 = f l)
    (hpiv : ∀ S j, ∑ l ∈ univ.filter (fun l : Λ₀ => l.val.1 = j), W S l ≤ 1)
    {Z : ℝ} (hmom : ∀ S, ∑ l, W S l * (V l.val.1)^2 ≤ Z)
    (hf : ∀ u ∈ U, ∀ i, (b i).ch = .fore → 0 < f (lab u i)) :
    ∃ J : SCGen.Diagram N₀ Λ₀, J.Pos ∧ J.π = ArrowForest.step r ∧
      (∀ i, TimeGeo.Slot hd Q ε h p x w η (b i) (J.μ i)) ∧
      ((b (Fin.last n)).ch = .fore →
        ∑ l, J.μ (Fin.last n) l * (J.A (Fin.last n) l l)^2 ≤ Z) ∧
      (∀ i, (b i).ch ≠ .fore → ∀ l k, 0 < J.A i l k →
        0 < J.μ i l ∧ 0 < J.μ (J.π i) k ∧ J.A i l k ≤ 1 ∧
        (target b r i).Contact x w D₀ l.val.1.val (sendArm x l.val) k.val) ∧
      (∀ u ∈ U, ∀ i, J.μ i (lab u i) * J.A i (lab u i) (lab u (J.π i)) =
        if (b i).ch = .fore then f (lab u i) else nominal d (b i).m) := by
  let F := ArrowForest.step r
  let S (i : N₀) := U.image fun u => lab u i
  let P (i : N₀) (l k : Λ₀) := ∃ u ∈ U, lab u i = l ∧ lab u (F i) = k
  let μ (i : N₀) (l : Λ₀) :=
    if (b i).ch = .fore then W (S i) l
    else if l ∈ S i then nominal d (b i).m else 0
  let A (i : N₀) (l k : Λ₀) : ℝ :=
    if (b i).ch = .fore then V l.val.1 else if P i l k then 1 else 0
  have hnom (j : ℕ) : 0 < nominal d j := by
    have hd' : 0 < d := by omega
    unfold nominal
    positivity
  have hμ (i : N₀) (l : Λ₀) : 0 ≤ μ i l := by
    dsimp only [μ]
    split
    · exact hW _ _
    split
    · exact (hnom _).le
    · exact le_rfl
  have hA (i : N₀) (l k : Λ₀) : 0 ≤ A i l k := by
    dsimp only [A]
    split
    · exact hV _
    split <;> norm_num
  have hmem (u : Y₀) (hu : u ∈ U) (i : N₀) : lab u i ∈ S i := mem_image_of_mem _ hu
  have hpos (u : Y₀) (hu : u ∈ U) (i : N₀) : 0 < μ i (lab u i) := by
    by_cases he : (b i).ch = .fore
    · refine lt_of_le_of_ne (hμ _ _) ?_
      intro heq
      have hp := hprod _ _ (hmem _ hu i)
      simp only [μ,if_pos he] at heq
      rw [← heq,zero_mul] at hp
      exact (hf _ hu _ he).ne hp
    · simpa only [μ, if_neg he, if_pos (hmem _ hu i)] using hnom (b i).m
  obtain ⟨u₀,hu₀⟩ := hne
  refine ⟨⟨F,μ,A⟩,⟨hμ,hA⟩,rfl,?_,?_,?_,?_⟩
  · intro i
    refine ⟨(hc _ hu₀).valid i,hμ i,?_,?_,?_⟩
    · intro l hl
      have hl' : l ∈ S i := by
        by_contra hn'
        have he : μ i l = 0 := by simp [μ,hn',hzero _ _ hn']
        exact hl.ne' he
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hl'
      obtain ⟨B,hB,hb⟩ := (hsp u hu).block
      obtain ⟨c,hc',ho,hcl,_,_⟩ := hG B hB
      obtain ⟨I,hI,he⟩ := List.mem_map.mp (List.mem_toFinset.mp (hcl.1 (hb i)))
      have hm := (hc u hu).matchesAt i
      have hh := hn u hu i
      rw [← he] at hm hh
      obtain ⟨q,hq⟩ := (hc'.unique_terminal ho hI).exists
      exact ⟨c,I,hI,hc',ho,hm,q,hq,hh _ hq⟩
    · intro he l _
      change μ i l ≤ _
      simp only [μ, if_neg he]
      split
      · exact le_rfl
      · exact (hnom _).le
    · intro he j
      simpa only [μ, if_pos he] using hpiv (S i) j
  · intro he
    simpa only [μ, A, if_pos he] using hmom (S (Fin.last n))
  · intro i he l k ha
    change 0 < A i l k at ha
    have hp : P i l k := by
      by_contra hn'
      simp [A,he,hn'] at ha
    have ha' : A i l k ≤ 1 := by simp [A,he,hp]
    obtain ⟨u,hu,rfl,rfl⟩ := hp
    exact ⟨hpos _ hu i,hpos _ hu (F i),ha',(hc _ hu).touches i he⟩
  · intro u hu i
    have hp : P i (lab u i) (lab u (F i)) := ⟨u,hu,rfl,rfl⟩
    by_cases he : (b i).ch = .fore
    · simpa only [μ,A,if_pos he] using hprod _ _ (hmem _ hu i)
    · simp only [μ,A,if_neg he,if_pos hp,if_pos (hmem _ hu i),mul_one]

end CritFPTAS.CA1V2J.P16.P16K3.TimeMode
end
