import CritFPTAS.CA1V2_P16K3_ArrowPay
import CritFPTAS.CA1V2_P16K3_ArrowFront
import CritFPTAS.CA1V2_P16K3_MatOpt
import CritFPTAS.CA1V2_P16K3_MatValues

/-! # Prices on the terminal row of an optional record

The common divisor pays the stopped links with a quarter of the
issuer scale. We first price an arbitrary finite family of sources
at fixed terminal incidence. Passing to canonical records uses one
source per record and preserves the entire terminal incidence.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Arrow
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2
open P16K P16K.P3acx P16K2Skeptic.DartCX ArrowForest P7K P21 MatJoint
open CritFPTAS.SCGen
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t)
    (η : D6.Sample (plan hd Q ε h) p x)
local notation "L₀" => (plan hd Q ε h)
local notation "s₀" => (D0.small hd ε)
local notation "ν₀" => (D0.tube hd ε h)
local notation "X₀" => (Path.Index d x.t × Part d x.t)
local notation "α₀" => (Multi.scale hd ε h / 4)
local notation "M₀" => (Multi.Signal.divisor hd Q ε h p x w η)
local notation "J₀" => (Stop.marker hd Q ε h p x (shifted_mark hd) (shifted_slope hd) w η)
local notation "V₀" => (dartWeight hd Q ε h p x w η M₀)
local notation "U₀" => (optCoef hd ε h)

def frontMass : ℝ := frontBound hd ε h α₀
local notation "K₀" => (frontMass hd ε h)
local notation "B₀" => (profilePrice hd ε h K₀ * ν₀)

theorem frontMass_pos : 0 < K₀ :=
  lt_of_lt_of_le zero_lt_one (le_max_left _ _)

theorem frontPrice_nonneg : 0 ≤ B₀ :=
  mul_nonneg (profilePrice_nn hd ε h (frontMass_pos hd ε h).le) (D0.tube_pos hd ε h).le

theorem marker_divisor (i : Fin (x.t+1)) : J₀ α₀ i ≤ M₀ i := by
  have hmark : J₀ α₀ i = J₀ (Multi.scale hd ε h) i / 4 := by
    unfold Stop.marker Stop.lowMarker Stop.timeMarker Stop.siteBound
    ring
  have he : J₀ (Multi.scale hd ε h) i ≤ Multi.issued hd Q ε h p x w η i :=
    le_add_of_nonneg_right
      (mul_nonneg (Multi.scale_pos hd ε h).le (ShortForm.screenAt_nn hd Q ε h p x w η i))
  rw [hmark]
  linarith only [he,Multi.Signal.issued_le hd Q ε h p x w η i]

theorem terminal_sources_bare (hr : 1 ≤ p.R) (ht : (L₀).block.g + 1 < x.t) (hw : (x.P.bareRun w).isSome)
    (hs : SampleGood hd Q ε h p x η) (hTube : ν₀ * profileDegree hd ε h K₀ ≤ 1/2)
    (q₀ : ℝ) (a : CanonPart d x.t → ℝ) (hq₀ : 1 ≤ q₀) (hq₁ : q₀ ≤ Real.exp (s₀ / 128))
    {F : ℝ} (hF : 0 ≤ F) (e : D4.Inc d) (S : Finset X₀)
    (hS : ∀ y ∈ S, Source L₀ p x w y ∧ Terminal y.2.recd e)
    (ha : ∀ y ∈ S, a (canonPart L₀ p y.2) ≤ s₀ / 128 *
      (((sites L₀ (canonPart L₀ p y.2)).card : ℝ) + (P16K3.Terminal.size e.1 : ℝ) + 1))
    (hf : ∀ y ∈ S, Real.exp (MatJoint.charge hd ε h e.1) *
      rowMajor hd Q ε h p x w η M₀ (y.2.recd,e) ≤ F) :
    ∑ y ∈ S, V₀ q₀ a (canonPart L₀ p y.2) ≤ B₀ * F := by
  exact sources_price_bare hd Q ε h p x w η M₀ α₀ (div_pos (Multi.scale_pos hd ε h) (by norm_num))
    hr ht hw hs (Multi.Signal.divisor_pos hd Q ε h p x w η)
    (marker_divisor hd Q ε h p x w η) q₀ a hq₀ hq₁ hF hTube e S hS ha hf

theorem terminal_sources (hr : 1 ≤ p.R) (ht : (L₀).block.g + 1 < x.t) (hw : x.P.live w)
    (hs : SampleGood hd Q ε h p x η) (hTube : ν₀ * profileDegree hd ε h K₀ ≤ 1/2)
    (q₀ : ℝ) (a : CanonPart d x.t → ℝ) (hq₀ : 1 ≤ q₀) (hq₁ : q₀ ≤ Real.exp (s₀ / 128))
    {F : ℝ} (hF : 0 ≤ F) (e : D4.Inc d) (S : Finset X₀)
    (hS : ∀ y ∈ S, Source L₀ p x w y ∧ Terminal y.2.recd e)
    (ha : ∀ y ∈ S, a (canonPart L₀ p y.2) ≤ s₀ / 128 *
      (((sites L₀ (canonPart L₀ p y.2)).card : ℝ) + (P16K3.Terminal.size e.1 : ℝ) + 1))
    (hf : ∀ y ∈ S, Real.exp (MatJoint.charge hd ε h e.1) *
      rowMajor hd Q ε h p x w η M₀ (y.2.recd,e) ≤ F) :
    ∑ y ∈ S, V₀ q₀ a (canonPart L₀ p y.2) ≤ B₀ * F :=
  terminal_sources_bare hd Q ε h p x w η hr ht (x.P.sdl_bareLive_of_live w hw)
    hs hTube q₀ a hq₀ hq₁ hF e S hS ha hf

theorem matrix_sources_bare (hr : 1 ≤ p.R) (ht : (L₀).block.g + 1 < x.t) (hw : (x.P.bareRun w).isSome)
    (hs : SampleGood hd Q ε h p x η) (hTube : ν₀ * profileDegree hd ε h K₀ ≤ 1/2)
    (q₀ : ℝ) (a : CanonPart d x.t → ℝ) (hq₀ : 1 ≤ q₀) (hq₁ : q₀ ≤ Real.exp (s₀ / 128))
    (e : D4.Inc d) (S : Finset X₀)
    (hS : ∀ y ∈ S, Source L₀ p x w y ∧ Terminal y.2.recd e)
    (ha : ∀ y ∈ S, a (canonPart L₀ p y.2) ≤ s₀ / 128 *
      (((sites L₀ (canonPart L₀ p y.2)).card : ℝ) + (P16K3.Terminal.size e.1 : ℝ) + 1))
    (he : e.1.ch = .mat) :
    ∑ y ∈ S, V₀ q₀ a (canonPart L₀ p y.2) ≤ B₀ * rowValue hd ε U₀ 0 e.1 := by
  refine terminal_sources_bare hd Q ε h p x w η hr ht hw hs hTube q₀ a hq₀ hq₁
    (rowValue_nn hd ε U₀ 0 (optCoef_nn hd ε h) le_rfl e.1) e S hS ha ?_
  intro y hy
  obtain ⟨⟨_,_,c,hc,ho,hI,_⟩,hq⟩ := hS y hy
  have hne := (ho _ hI).2.2.2 e hq.1
  rw [rowValue,if_neg hne]
  exact opt_major hd Q ε h p x w η (by omega) hw hs hc ho hI hq.1 he

theorem matrix_sources (hr : 1 ≤ p.R) (ht : (L₀).block.g + 1 < x.t) (hw : x.P.live w)
    (hs : SampleGood hd Q ε h p x η) (hTube : ν₀ * profileDegree hd ε h K₀ ≤ 1/2)
    (q₀ : ℝ) (a : CanonPart d x.t → ℝ) (hq₀ : 1 ≤ q₀) (hq₁ : q₀ ≤ Real.exp (s₀ / 128))
    (e : D4.Inc d) (S : Finset X₀)
    (hS : ∀ y ∈ S, Source L₀ p x w y ∧ Terminal y.2.recd e)
    (ha : ∀ y ∈ S, a (canonPart L₀ p y.2) ≤ s₀ / 128 *
      (((sites L₀ (canonPart L₀ p y.2)).card : ℝ) + (P16K3.Terminal.size e.1 : ℝ) + 1))
    (he : e.1.ch = .mat) :
    ∑ y ∈ S, V₀ q₀ a (canonPart L₀ p y.2) ≤ B₀ * rowValue hd ε U₀ 0 e.1 :=
  matrix_sources_bare hd Q ε h p x w η hr ht (x.P.sdl_bareLive_of_live w hw)
    hs hTube q₀ a hq₀ hq₁ e S hS ha he

theorem terminal_rows_bare (hr : 1 ≤ p.R) (ht : (L₀).block.g + 1 < x.t) (hw : (x.P.bareRun w).isSome)
    (hs : SampleGood hd Q ε h p x η) (hTube : ν₀ * profileDegree hd ε h K₀ ≤ 1/2)
    (q₀ : ℝ) (a : CanonPart d x.t → ℝ) (hq₀ : 1 ≤ q₀) (hq₁ : q₀ ≤ Real.exp (s₀ / 128))
    (G : Finset (Finset (CanonPart d x.t)))
    (hG : ∀ B ∈ G, ∃ c, Context L₀ p x w c ∧ isOpt L₀ p x c ∧
      Cluster.Closed adj (records L₀ p c) B ∧ Cluster.Linked adj B ∧
      ∀ I ∈ c, EmptySource L₀ p x I)
    (ha : ∀ u ∈ G.biUnion id, ∀ e, Terminal u.core.recd e → a u ≤ s₀ / 128 *
      (((sites L₀ u).card : ℝ) + (P16K3.Terminal.size e.1 : ℝ) + 1))
    (e : D4.Inc d) {F : ℝ} (hF : 0 ≤ F)
    (hf : ∀ {c : List (Part d x.t)}, Context L₀ p x w c → isOpt L₀ p x c →
      ∀ {I : Part d x.t}, I ∈ c → Terminal I.recd e →
      Real.exp (MatJoint.charge hd ε h e.1) * rowMajor hd Q ε h p x w η M₀ (I.recd,e) ≤ F) :
    (∑ u ∈ (G.biUnion id).filter (fun u => Terminal u.core.recd e), V₀ q₀ a u) ≤ B₀ * F := by
  let T := (G.biUnion id).filter (fun u => Terminal u.core.recd e)
  obtain ⟨S,hS,hsum⟩ := to_sources G hG T (filter_subset _ _)
  rw [hsum]
  apply terminal_sources_bare hd Q ε h p x w η hr ht hw hs hTube q₀ a hq₀ hq₁ hF e S
  · intro y hy
    exact ⟨(hS y hy).1,(mem_filter.mp (hS y hy).2).2⟩
  · intro y hy
    obtain ⟨hmem,he⟩ := mem_filter.mp (hS y hy).2
    exact ha _ hmem e he
  · intro y hy
    obtain ⟨⟨_,_,c,hc,ho,hI,_⟩,htm⟩ := hS y hy
    exact hf hc ho hI (mem_filter.mp htm).2

theorem terminal_rows (hr : 1 ≤ p.R) (ht : (L₀).block.g + 1 < x.t) (hw : x.P.live w)
    (hs : SampleGood hd Q ε h p x η) (hTube : ν₀ * profileDegree hd ε h K₀ ≤ 1/2)
    (q₀ : ℝ) (a : CanonPart d x.t → ℝ) (hq₀ : 1 ≤ q₀) (hq₁ : q₀ ≤ Real.exp (s₀ / 128))
    (G : Finset (Finset (CanonPart d x.t)))
    (hG : ∀ B ∈ G, ∃ c, Context L₀ p x w c ∧ isOpt L₀ p x c ∧
      Cluster.Closed adj (records L₀ p c) B ∧ Cluster.Linked adj B ∧
      ∀ I ∈ c, EmptySource L₀ p x I)
    (ha : ∀ u ∈ G.biUnion id, ∀ e, Terminal u.core.recd e → a u ≤ s₀ / 128 *
      (((sites L₀ u).card : ℝ) + (P16K3.Terminal.size e.1 : ℝ) + 1))
    (e : D4.Inc d) {F : ℝ} (hF : 0 ≤ F)
    (hf : ∀ {c : List (Part d x.t)}, Context L₀ p x w c → isOpt L₀ p x c →
      ∀ {I : Part d x.t}, I ∈ c → Terminal I.recd e →
      Real.exp (MatJoint.charge hd ε h e.1) * rowMajor hd Q ε h p x w η M₀ (I.recd,e) ≤ F) :
    (∑ u ∈ (G.biUnion id).filter (fun u => Terminal u.core.recd e), V₀ q₀ a u) ≤ B₀ * F :=
  terminal_rows_bare hd Q ε h p x w η hr ht (x.P.sdl_bareLive_of_live w hw)
    hs hTube q₀ a hq₀ hq₁ G hG ha e hF hf

theorem matrix_rows_bare (hr : 1 ≤ p.R) (ht : (L₀).block.g + 1 < x.t) (hw : (x.P.bareRun w).isSome)
    (hs : SampleGood hd Q ε h p x η) (hTube : ν₀ * profileDegree hd ε h K₀ ≤ 1/2)
    (q₀ : ℝ) (a : CanonPart d x.t → ℝ) (hq₀ : 1 ≤ q₀) (hq₁ : q₀ ≤ Real.exp (s₀ / 128))
    (G : Finset (Finset (CanonPart d x.t)))
    (hG : ∀ B ∈ G, ∃ c, Context L₀ p x w c ∧ isOpt L₀ p x c ∧
      Cluster.Closed adj (records L₀ p c) B ∧ Cluster.Linked adj B ∧
      ∀ I ∈ c, EmptySource L₀ p x I)
    (ha : ∀ u ∈ G.biUnion id, ∀ e, Terminal u.core.recd e → a u ≤ s₀ / 128 *
      (((sites L₀ u).card : ℝ) + (P16K3.Terminal.size e.1 : ℝ) + 1))
    (e : D4.Inc d) (he : e.1.ch = .mat) (_ho : e.2.out = .mat) :
    (∑ u ∈ (G.biUnion id).filter (fun u => Terminal u.core.recd e), V₀ q₀ a u) ≤
      B₀ * rowValue hd ε U₀ 0 e.1 := by
  refine terminal_rows_bare hd Q ε h p x w η hr ht hw hs hTube q₀ a hq₀ hq₁ G hG ha e
    (rowValue_nn hd ε U₀ 0 (optCoef_nn hd ε h) le_rfl e.1) ?_
  intro c hc ho I hI hq
  have hne := (ho I hI).2.2.2 e hq.1
  rw [rowValue,if_neg hne]
  exact opt_major hd Q ε h p x w η (by omega) hw hs hc ho hI hq.1 he

theorem matrix_rows (hr : 1 ≤ p.R) (ht : (L₀).block.g + 1 < x.t) (hw : x.P.live w)
    (hs : SampleGood hd Q ε h p x η) (hTube : ν₀ * profileDegree hd ε h K₀ ≤ 1/2)
    (q₀ : ℝ) (a : CanonPart d x.t → ℝ) (hq₀ : 1 ≤ q₀) (hq₁ : q₀ ≤ Real.exp (s₀ / 128))
    (G : Finset (Finset (CanonPart d x.t)))
    (hG : ∀ B ∈ G, ∃ c, Context L₀ p x w c ∧ isOpt L₀ p x c ∧
      Cluster.Closed adj (records L₀ p c) B ∧ Cluster.Linked adj B ∧
      ∀ I ∈ c, EmptySource L₀ p x I)
    (ha : ∀ u ∈ G.biUnion id, ∀ e, Terminal u.core.recd e → a u ≤ s₀ / 128 *
      (((sites L₀ u).card : ℝ) + (P16K3.Terminal.size e.1 : ℝ) + 1))
    (e : D4.Inc d) (he : e.1.ch = .mat) (_ho : e.2.out = .mat) :
    (∑ u ∈ (G.biUnion id).filter (fun u => Terminal u.core.recd e), V₀ q₀ a u) ≤
      B₀ * rowValue hd ε U₀ 0 e.1 :=
  matrix_rows_bare hd Q ε h p x w η hr ht (x.P.sdl_bareLive_of_live w hw)
    hs hTube q₀ a hq₀ hq₁ G hG ha e he _ho

end CritFPTAS.CA1V2J.P16.P16K3.Arrow
end
