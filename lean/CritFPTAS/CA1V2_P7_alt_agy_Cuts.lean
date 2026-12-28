import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_D8
import CritFPTAS.CA1V2_P7
import CritFPTAS.SCProjFinal
import CritFPTAS.SCShortFinal
import CritFPTAS.CompT11N_fcCut_eq_tv
import CritFPTAS.CompT11N_cut_realize
import CritFPTAS.CompT11N_cut_balanced
import CritFPTAS.SCCutsPreN_cut_bal
import CritFPTAS.SCCutsPreN_cut_ext
import CritFPTAS.SCCutsPivotN_cut_piv

/-!
# CA-1 v2, P7 (altAgy). Cuts, layouts, threshold lifts, and Z4 at v = 1

Establishes cut/realization/injectivity invariants for `D6.cut` and `D8.slot`,
equivalence of `SCLevels.promCut` and `SC.Proj.promAt`, threshold realization
from `D8.stoppedProb ≠ 0`, leaf-inactivity under `Hid2.statusLaw` and
`Hid2.redrawK`, and pointwise evaluation of `D8.atDepth` at `v = 1`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7.altAgy

open Finset MeasureTheory AH ReadoutAsm CA2 SC.Phi SC.Words D8
open CritFPTAS.Probe2Layout CritFPTAS.Probe2Layout.PTree
open CritFPTAS.SCCutsPre (Cut IsCut IsBal relDepths missing slotCount kidCount)

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## Section 1: Cut preservation (`truncCut`, `promCut`, `D6.cut`, `D8.slot`) -/

section CutPreservation

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem truncCut_SP_sub (T : Cut V d) (r : ℕ) :
    (SCLevels.truncCut T r).S ∪ (SCLevels.truncCut T r).P ⊆ T.S ∪ T.P := by
  intro γ hγ
  simp only [SCLevels.truncCut, mem_union, mem_filter] at hγ ⊢
  rcases hγ with ⟨hS, _⟩ | (⟨hP, _⟩ | ⟨hS, _⟩)
  · exact Or.inl hS
  · exact Or.inr hP
  · exact Or.inl hS

theorem truncCut_isCut {x : V} {pre : Option V} {T : Cut V d}
    (hT : IsCut G d x pre T) {r : ℕ} (hr : 1 ≤ r) :
    IsCut G d x pre (SCLevels.truncCut T r) where
  root_mem := mem_filter.mpr ⟨hT.root_mem, by simpa using Nat.pos_of_ne_zero (by omega)⟩
  root_lab := hT.root_lab
  disj := by
    rw [disjoint_left]
    intro γ hS hP
    simp only [SCLevels.truncCut, mem_filter, mem_union] at hS hP
    rcases hP with ⟨hP, _⟩ | ⟨_, hlen⟩
    · exact disjoint_left.mp hT.disj hS.1 hP
    · omega
  par_mem := by
    intro γ hγ hne
    simp only [SCLevels.truncCut, mem_union, mem_filter] at hγ ⊢
    have hγT : γ ∈ T.S ∪ T.P := truncCut_SP_sub T r (by simpa [SCLevels.truncCut] using hγ)
    have hlen : γ.length ≤ r := by
      rcases hγ with ⟨_, h⟩ | (⟨_, h⟩ | ⟨_, h⟩) <;> omega
    refine ⟨hT.par_mem γ hγT hne, ?_⟩
    rw [List.length_dropLast]
    have hpos : 0 < γ.length := List.length_pos_of_ne_nil hne
    omega
  adj := fun γ hγ hne => hT.adj γ (truncCut_SP_sub T r hγ) hne
  inj := hT.inj.mono (by intro γ hγ; exact (mem_filter.mp hγ).1)
  bdry_out := by
    intro γ hP γ' hS
    simp only [SCLevels.truncCut, mem_union, mem_filter] at hP hS
    rcases hP with ⟨hP, _⟩ | ⟨hS1, hlen⟩
    · exact hT.bdry_out γ hP γ' hS.1
    · intro heq
      have := hT.inj hS1 hS.1 heq
      subst this
      omega
  kids_inj := fun γ i j hi hj heq =>
    hT.kids_inj γ i j (truncCut_SP_sub T r hi) (truncCut_SP_sub T r hj) heq
  complete := by
    intro γ hS z hz
    obtain ⟨hST, hlen⟩ := mem_filter.mp hS
    rcases hT.complete γ hST z hz with h | h | ⟨i, hi, hlab⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr ⟨i, ?_, hlab⟩)
      have hlen' : (γ ++ [i]).length ≤ r := by simp; omega
      simp only [SCLevels.truncCut, mem_union, mem_filter]
      rcases mem_union.mp hi with hSi | hPi
      · by_cases hlt : (γ ++ [i]).length < r
        · exact Or.inl ⟨hSi, hlt⟩
        · exact Or.inr (Or.inr ⟨hSi, by omega⟩)
      · exact Or.inr (Or.inl ⟨hPi, hlen'⟩)
  no_back := fun γ i hi => hT.no_back γ i (truncCut_SP_sub T r hi)
  pre_out := fun a ha γ hS => hT.pre_out a ha γ (mem_filter.mp hS).1

theorem truncCut_missing {x : V} {pre : Option V} {T : Cut V d}
    (hT : IsCut G d x pre T) {r : ℕ} {γ : List (Fin (d + 1))}
    (hγ : γ ∈ (SCLevels.truncCut T r).S) :
    missing d pre (SCLevels.truncCut T r) γ = missing d pre T γ := by
  obtain ⟨hST, hlen⟩ := mem_filter.mp hγ
  unfold missing kidCount
  congr 1
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · exact fun h => truncCut_SP_sub T r h
  · intro hi
    have hlen' : (γ ++ [i]).length ≤ r := by simp; omega
    simp only [SCLevels.truncCut, mem_union, mem_filter]
    rcases mem_union.mp hi with hSi | hPi
    · by_cases hlt : (γ ++ [i]).length < r
      · exact Or.inl ⟨hSi, hlt⟩
      · exact Or.inr (Or.inr ⟨hSi, by omega⟩)
    · exact Or.inr (Or.inl ⟨hPi, hlen'⟩)

theorem truncCut_isBal (hd : 1 ≤ d) {x : V} {pre : Option V} {T : Cut V d}
    (hT : IsCut G d x pre T) {K : ℕ} (hK : 1 ≤ K) (hbal : IsBal d pre K T)
    {r : ℕ} (hr : 1 ≤ r) :
    IsBal d pre K (SCLevels.truncCut T r) := by
  intro v hv a ha b hb
  obtain ⟨hvT, hvlen⟩ := mem_filter.mp hv
  have mem_iff : ∀ c, c ∈ relDepths d pre (SCLevels.truncCut T r) v →
      c ≤ r - v.length ∧
      (c ∈ relDepths d pre T v ∨
        (c = r - v.length ∧ ∃ a' ∈ relDepths d pre T v, c ≤ a')) := by
    intro c hc
    unfold relDepths at hc
    rcases mem_union.mp hc with hcP | hcS
    · obtain ⟨γ, hγ, rfl⟩ := mem_image.mp hcP
      obtain ⟨hγP, hpre⟩ := mem_filter.mp hγ
      simp only [SCLevels.truncCut, mem_union, mem_filter] at hγP
      rcases hγP with ⟨hP, hlen⟩ | ⟨hS, hlen⟩
      · refine ⟨by omega, Or.inl ?_⟩
        exact mem_union_left _ (mem_image.mpr ⟨γ, mem_filter.mpr ⟨hP, hpre⟩, rfl⟩)
      · refine ⟨by omega, Or.inr ⟨by omega, ?_⟩⟩
        obtain ⟨d0, hd0⟩ := SCCutsPre.N.cut_bal_aux.relDepths_nonempty hd pre T hS
        rw [SCCutsPre.N.cut_bal_aux.mem_relDepths] at hd0
        rcases hd0 with ⟨γ', ⟨hγ'P, hpre'⟩, hlen'⟩ | ⟨γ', ⟨hγ'S, hpre', hmiss⟩, hlen'⟩
        · refine ⟨γ'.length - v.length,
            mem_union_left _ (mem_image.mpr ⟨γ', mem_filter.mpr ⟨hγ'P, hpre.trans hpre'⟩, rfl⟩), ?_⟩
          have := hpre'.length_le; omega
        · refine ⟨γ'.length + 1 - v.length,
            mem_union_right _ (mem_image.mpr ⟨γ', mem_filter.mpr ⟨hγ'S, hpre.trans hpre', hmiss⟩, rfl⟩), ?_⟩
          have := hpre'.length_le; omega
    · obtain ⟨γ, hγ, rfl⟩ := mem_image.mp hcS
      obtain ⟨hγS, hpre, hmiss⟩ := mem_filter.mp hγ
      have hmissT : 0 < missing d pre T γ := by
        rwa [← truncCut_missing hT hγS]
      obtain ⟨hγST, hγlen⟩ := mem_filter.mp hγS
      refine ⟨by omega, Or.inl ?_⟩
      exact mem_union_right _ (mem_image.mpr ⟨γ, mem_filter.mpr ⟨hγST, hpre, hmissT⟩, rfl⟩)
  obtain ⟨ha_le, ha_or⟩ := mem_iff a ha
  obtain ⟨hb_le, hb_or⟩ := mem_iff b hb
  rcases ha_or with haT | ⟨ha_eq, a', ha'T, ha_le'⟩
  · rcases hb_or with hbT | ⟨hb_eq, _⟩
    · exact hbal v hvT a haT b hbT
    · calc a ≤ r - v.length := ha_le
        _ = b := hb_eq.symm
        _ = 1 * b := (one_mul b).symm
        _ ≤ K * b := Nat.mul_le_mul_right b hK
  · rcases hb_or with hbT | ⟨hb_eq, _⟩
    · exact ha_le'.trans (hbal v hvT a' ha'T b hbT)
    · calc a = b := ha_eq.trans hb_eq.symm
        _ = 1 * b := (one_mul b).symm
        _ ≤ K * b := Nat.mul_le_mul_right b hK

theorem promCut_SP_sub (T : Cut V d) (pm : V → V → Bool) {x : V} {pre : Option V}
    (hT : IsCut G d x pre T) :
    (SCLevels.promCut T pm).S ∪ (SCLevels.promCut T pm).P ⊆ T.S ∪ T.P := by
  intro γ hγ
  simp only [SCLevels.promCut, mem_union, mem_filter] at hγ ⊢
  rcases hγ with ⟨hS, _⟩ | (⟨hP, _⟩ | ⟨hq, _⟩)
  · exact Or.inl hS
  · exact Or.inr hP
  · obtain ⟨δ, hδ, rfl⟩ := mem_image.mp hq
    obtain ⟨hδP, hne, _⟩ := mem_filter.mp hδ
    exact Or.inl (hT.par_mem δ (mem_union_right _ hδP) hne)

theorem promCut_isCut {x : V} {pre : Option V} {T : Cut V d}
    (hT : IsCut G d x pre T) (pm : V → V → Bool)
    (hnil : ([] : List (Fin (d + 1))) ∉ SCLevels.promPar T pm) :
    IsCut G d x pre (SCLevels.promCut T pm) where
  root_mem := by
    refine mem_filter.mpr ⟨hT.root_mem, fun q hq hpre => ?_⟩
    have : q = [] := List.prefix_nil.mp hpre
    subst this
    exact hnil hq
  root_lab := hT.root_lab
  disj := by
    rw [disjoint_left]
    intro γ hS hP
    simp only [SCLevels.promCut, mem_filter, mem_union] at hS hP
    rcases hP with ⟨hP, _⟩ | ⟨hq, _⟩
    · exact disjoint_left.mp hT.disj hS.1 hP
    · exact hS.2 γ hq (List.prefix_refl γ)
  par_mem := by
    intro γ hγ hne
    have hγT := promCut_SP_sub T pm hT hγ
    have hparT : γ.dropLast ∈ T.S := hT.par_mem γ hγT hne
    refine mem_filter.mpr ⟨hparT, fun q hq hpre => ?_⟩
    have hq_pre_γ : q <+: γ := hpre.trans (SCCutsPre.N.cut_bal_aux.dropLast_prefix γ)
    have hq_ne_γ : q ≠ γ := by
      intro heq
      subst heq
      have h1 := hpre.length_le
      rw [List.length_dropLast] at h1
      have hpos : 0 < q.length := List.length_pos_of_ne_nil hne
      omega
    simp only [SCLevels.promCut, mem_union, mem_filter] at hγ
    rcases hγ with ⟨_, hno⟩ | (⟨_, hno⟩ | ⟨_, hmin⟩)
    · exact hno q hq hq_pre_γ
    · exact hno q hq hq_pre_γ
    · exact hq_ne_γ (hmin q hq hq_pre_γ)
  adj := fun γ hγ hne => hT.adj γ (promCut_SP_sub T pm hT hγ) hne
  inj := hT.inj.mono (by intro γ hγ; exact (mem_filter.mp hγ).1)
  bdry_out := by
    intro γ hP γ' hS
    simp only [SCLevels.promCut, mem_union, mem_filter] at hP hS
    rcases hP with ⟨hPT, _⟩ | ⟨hq, _⟩
    · exact hT.bdry_out γ hPT γ' hS.1
    · obtain ⟨δ, hδ, rfl⟩ := mem_image.mp hq
      obtain ⟨hδP, hne, _⟩ := mem_filter.mp hδ
      have hS1 : δ.dropLast ∈ T.S := hT.par_mem δ (mem_union_right _ hδP) hne
      intro heq
      have := hT.inj hS1 hS.1 heq
      exact hS.2 δ.dropLast hq (by rw [this])
  kids_inj := fun γ i j hi hj heq =>
    hT.kids_inj γ i j (promCut_SP_sub T pm hT hi) (promCut_SP_sub T pm hT hj) heq
  complete := by
    intro γ hS z hz
    obtain ⟨hST, hno⟩ := mem_filter.mp hS
    rcases hT.complete γ hST z hz with h | h | ⟨i, hi, hlab⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr ⟨i, ?_, hlab⟩)
      have hno_strict : ∀ q ∈ SCLevels.promPar T pm, q <+: γ ++ [i] → q = γ ++ [i] := by
        intro q hq hpre
        by_contra hne
        have hdrop := SCCutsPre.N.cut_bal_aux.prefix_dropLast_of_ne hpre hne
        rw [List.dropLast_concat] at hdrop
        exact hno q hq hdrop
      simp only [SCLevels.promCut, mem_union, mem_filter]
      by_cases hq : γ ++ [i] ∈ SCLevels.promPar T pm
      · exact Or.inr (Or.inr ⟨hq, hno_strict⟩)
      · rcases mem_union.mp hi with hSi | hPi
        · exact Or.inl ⟨hSi, fun q hq' hpre => hq (hno_strict q hq' hpre ▸ hq')⟩
        · exact Or.inr (Or.inl ⟨hPi, fun q hq' hpre => hq (hno_strict q hq' hpre ▸ hq')⟩)
  no_back := fun γ i hi => hT.no_back γ i (promCut_SP_sub T pm hT hi)
  pre_out := fun a ha γ hS => hT.pre_out a ha γ (mem_filter.mp hS).1

/-- When `[] ∈ promPar T pm`, `promCut T pm` collapses to the single root pin `{[]}`. -/
theorem promCut_nil_of_mem {T : Cut V d} {pm : V → V → Bool}
    (hnil : ([] : List (Fin (d + 1))) ∈ SCLevels.promPar T pm) :
    (SCLevels.promCut T pm).S = ∅ ∧ (SCLevels.promCut T pm).P = {[]} := by
  constructor
  · ext γ
    simp only [SCLevels.promCut, mem_filter, notMem_empty, iff_false, not_and, not_forall,
      not_not]
    intro _
    exact ⟨[], hnil, List.nil_prefix⟩
  · ext γ
    simp only [SCLevels.promCut, mem_union, mem_filter, mem_singleton]
    constructor
    · rintro (⟨_, hno⟩ | ⟨_, hmin⟩)
      · exact absurd List.nil_prefix (hno [] hnil)
      · exact (hmin [] hnil List.nil_prefix).symm
    · rintro rfl
      exact Or.inr ⟨hnil, fun q _ hpre => List.prefix_nil.mp hpre⟩

end CutPreservation

/-! ## Section 2: `D6.cut` and `D8.slot` geometry -/

section SlotGeometry

variable {d : ℕ} (x : Instc d) (w : Word d x.t)

/-- `D6.forward x v u` is an admissible 4-balanced forward cut whenever `GS.Adj v u` and `2 ≤ d`. -/
theorem forward_isCut (hd : 2 ≤ d) {v u : x.V} (hvu : x.P.GS.Adj v u) :
    IsCut x.P.GS d u (some v) (D6.forward x v u) :=
  SCCutsPivot.N.cut_piv_aux.isCut_fwdPart hvu (D6.original_spec x hd u).1.cut

theorem forward_isBal (hd : 2 ≤ d) {v u : x.V} (hvu : x.P.GS.Adj v u) :
    IsBal d (some v) 4 (D6.forward x v u) := by
  have hspec := (D6.original_spec x hd u).1
  have hcutF := forward_isCut x hd hvu
  intro w0 hw0 a ha b hb
  have hw0_orig : w0 ∈ (D6.original x u).S := (mem_filter.mp hw0).1
  have hsub : relDepths d (some v) (D6.forward x v u) w0 ⊆ relDepths d none (D6.original x u) w0 := by
    intro r hr
    unfold relDepths at hr ⊢
    rcases mem_union.mp hr with hrP | hrS
    · obtain ⟨γ, hγ, rfl⟩ := mem_image.mp hrP
      obtain ⟨hγP, hpre⟩ := mem_filter.mp hγ
      exact mem_union_left _ (mem_image.mpr ⟨γ, mem_filter.mpr ⟨(mem_filter.mp hγP).1, hpre⟩, rfl⟩)
    · obtain ⟨γ, hγ, rfl⟩ := mem_image.mp hrS
      obtain ⟨hγS, hpre, hmiss⟩ := mem_filter.mp hγ
      have hγ_orig : γ ∈ (D6.original x u).S := (mem_filter.mp hγS).1
      have hle := SCCutsPivot.N.cut_piv_aux.missing_fwdPart_le hspec.cut hγS (x := u) (a := v)
      have hmiss_orig : 0 < missing d none (D6.original x u) γ := lt_of_lt_of_le hmiss hle
      exact mem_union_right _ (mem_image.mpr ⟨γ, mem_filter.mpr ⟨hγ_orig, hpre, hmiss_orig⟩, rfl⟩)
  exact hspec.bal w0 hw0_orig a (hsub ha) b (hsub hb)

/-- Whenever `D6.physical x w i = some (j, s)`, `D4.slotRoot x w j s = some u`, `GS.Adj (v j) u`,
and `D6.weight ≠ 1`, `D6.cut x w i (some (j, s))` is a 4-balanced forward cut at `u` from `v j`. -/
theorem d6_cut_isCut_isBal (hd : 2 ≤ d) (i : D6.Index d x.t) {j : ℕ} {s : Fin d} {u : x.V}
    (hroot : D4.slotRoot x w j s = some u) (hadj : x.P.GS.Adj (D6.vertex x w j) u)
    (hw : D6.weight x w i (some (j, s)) ≠ 1) :
    IsCut x.P.GS d u (some (D6.vertex x w j)) (D6.cut x w i (some (j, s))) ∧
    IsBal d (some (D6.vertex x w j)) 4 (D6.cut x w i (some (j, s))) := by
  have htree : D6.tree x w (j, s) = D6.forward x (D6.vertex x w j) u := by
    simp [D6.tree, hroot]
  have hFcut := forward_isCut x hd hadj
  have hFbal := forward_isBal x hd hadj
  unfold D6.cut
  simp only [hw, ↓reduceIte, htree]
  cases i with
  | inr q => exact ⟨hFcut, hFbal⟩
  | inl p =>
    have hstop : IsCut x.P.GS d u (some (D6.vertex x w j))
        (SCCutsPre.N.cut_ext_aux.stopAt (D6.forward x (D6.vertex x w j) u)
          (D6.marked x w (.inl p) (j, s))) :=
      SCCutsPre.N.cut_ext_aux.stopAt_isCut hFcut
    have hWlt : D6.weight x w (.inl p) (some (j, s)) < 1 := by
      have hle : D6.weight x w (.inl p) (some (j, s)) ≤ 1 := by
        simp [D6.weight, hroot]
      exact lt_of_le_of_ne hle hw
    have hWpos : 0 < D6.weight x w (.inl p) (some (j, s)) := by
      simp only [D6.weight, hroot]
      have h0 := SCCutsPre.V0c_pos hd x.V x.P.GS x.P.GS_degree_le u
      have hm := D6.markSum_nonneg x w (.inl p) (j, s)
      exact lt_min zero_lt_one (add_pos_of_pos_of_nonneg h0 hm)
    have hr1 : 1 ≤ SCTransport.rIdx d (D6.weight x w (.inl p) (some (j, s))) := by
      unfold SCTransport.rIdx
      have h1d : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
      have h1w : 1 < 1 / D6.weight x w (.inl p) (some (j, s)) := (one_lt_div hWpos).mpr hWlt
      have hlog : 0 < Real.logb (d : ℝ) (1 / D6.weight x w (.inl p) (some (j, s))) :=
        Real.logb_pos h1d h1w
      exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hlog).ne'
    have htrunc := truncCut_isCut hstop hr1
    exact ⟨SCCutsPre.N.cut_bal_aux.balCut_isCut (by omega) htrunc,
      SCCutsPre.N.cut_bal_aux.balCut_isBal (by omega) htrunc⟩

private theorem cutC_transport {m₁ m₂ : ℕ} (h : m₁ = m₂) (T : Cut x.V m₁)
    (P : ∀ n, Cut x.V n → Prop) (hT : P m₁ T) :
    P m₂ (cast (congrArg (Cut x.V) h) T) := by
  subst h; exact hT

/-- Transport `IsCut` through `D8.cutC` (cast along `d = d - 1 + 1`). -/
theorem cutC_isCut (hd : 2 ≤ d) {u a : x.V} {T : Cut x.V d}
    (hT : IsCut x.P.GS d u (some a) T) :
    IsCut x.P.GS (d - 1 + 1) u (some a) (D8.cutC x.P T) := by
  have heq : d = d - 1 + 1 := by omega
  unfold D8.cutC
  rw [dif_pos heq]
  exact cutC_transport x heq T (fun n C => IsCut x.P.GS n u (some a) C) hT

theorem cutC_isBal (hd : 2 ≤ d) {a : x.V} {T : Cut x.V d}
    (hB : IsBal d (some a) 4 T) :
    IsBal (d - 1 + 1) (some a) 4 (D8.cutC x.P T) := by
  have heq : d = d - 1 + 1 := by omega
  unfold D8.cutC
  rw [dif_pos heq]
  exact cutC_transport x heq T (fun n C => IsBal n (some a) 4 C) hB

theorem cutC_lab_nil (hd : 2 ≤ d) (T : Cut x.V d) :
    (D8.cutC x.P T).lab [] = T.lab [] := by
  have heq : d = d - 1 + 1 := by omega
  unfold D8.cutC
  rw [dif_pos heq]
  exact cutC_transport x heq T (fun _ C => C.lab [] = T.lab []) rfl

theorem cutC_S_empty (hd : 2 ≤ d) {T : Cut x.V d} (h : T.S = ∅) :
    (D8.cutC x.P T).S = ∅ := by
  have heq : d = d - 1 + 1 := by omega
  unfold D8.cutC
  rw [dif_pos heq]
  exact cutC_transport x heq T (fun _ C => C.S = ∅) h

/-- `D8.slot x w i n` for a live slot with `weight ≠ 1` and `1 ≤ n` gives a 4-balanced cut,
balanced `PTree`, and realization. -/
theorem slot_geom (hd : 2 ≤ d) (i : D6.Index d x.t) {j : ℕ} {s : Fin d} {u : x.V}
    (hphys : D6.physical x w i = some (j, s))
    (hroot : D4.slotRoot x w j s = some u) (hadj : x.P.GS.Adj (D6.vertex x w j) u)
    (hw : D6.weight x w i (some (j, s)) ≠ 1) {n : ℕ} (hn : 1 ≤ n) :
    let D := D8.slot x w i n
    D.u = D6.vertex x w j ∧
    IsCut x.P.GS (d - 1 + 1) u (some D.u) D.c ∧
    IsBal (d - 1 + 1) (some D.u) 4 D.c ∧
    PTree.Balanced 4 (T0D D) ∧
    CompT11.IsRealize x.P.GS D.u (T0D D) (CompT11.layLab D.c) := by
  have hdeg : ∀ v : x.V, x.P.GS.degree v ≤ d - 1 + 1 + 1 := by
    intro v
    have := x.P.GS_degree_le v
    omega
  obtain ⟨hcut0, hbal0⟩ := d6_cut_isCut_isBal x w hd i hroot hadj hw
  have hcut1 := truncCut_isCut hcut0 hn
  have hbal1 := truncCut_isBal (by omega) hcut0 (by decide : 1 ≤ 4) hbal0 hn
  have hDu : (D8.slot x w i n).u = D6.vertex x w j := by
    simp [D8.slot, hphys]
  have hDc : (D8.slot x w i n).c =
      D8.cutC x.P (SCLevels.truncCut (D6.cut x w i (some (j, s))) n) := by
    simp [D8.slot, hphys]
  have hcutC : IsCut x.P.GS (d - 1 + 1) u (some (D8.slot x w i n).u) (D8.slot x w i n).c := by
    rw [hDu, hDc]
    exact cutC_isCut x hd hcut1
  have hbalC : IsBal (d - 1 + 1) (some (D8.slot x w i n).u) 4 (D8.slot x w i n).c := by
    rw [hDu, hDc]
    exact cutC_isBal x hd hbal1
  have hadj' : x.P.GS.Adj (D8.slot x w i n).u u := hDu ▸ hadj
  refine ⟨hDu, hcutC, hbalC,
    CompT11.N.cut_balanced_proof x.P.GS hdeg hadj' hcutC hbalC,
    CompT11.N.cut_realize_proof x.P.GS hdeg hadj' hcutC⟩

end SlotGeometry

/-! ## Section 3: Injectivity of `zVD`, `occEdgeD`, `arm`, and `layT (promCut)` -/

section TreeInjectivity

variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- On `nodes (layT T)`, `layLab T` is injective and never hits the predecessor `u`. -/
theorem layLab_inj_nodes {u a : V} {T : Cut V (n + 1)} (hcut : IsCut G (n + 1) a (some u) T) :
    Set.InjOn (CompT11.layLab T) (SC.Proj.nodes (CompT11.layT T) : Set (SC.Proj.Pos n)) ∧
    ∀ p ∈ SC.Proj.nodes (CompT11.layT T), CompT11.layLab T p ≠ some u := by
  constructor
  · intro p hp q hq heq
    obtain ⟨γp, hγp, hwp, _⟩ := CompT11.nodes_layT_t11 T hp
    obtain ⟨γq, hγq, hwq, _⟩ := CompT11.nodes_layT_t11 T hq
    simp only [CompT11.layLab, hwp, hwq, Option.map_some, Option.some.injEq] at heq
    have hγ := hcut.inj hγp hγq heq
    subst hγ
    exact CompT11.wordOf_inj_t11 T [] p q γp hwp hwq
  · intro p hp heq
    obtain ⟨γp, hγp, hwp, _⟩ := CompT11.nodes_layT_t11 T hp
    simp only [CompT11.layLab, hwp, Option.map_some, Option.some.injEq] at heq
    exact hcut.pre_out u rfl γp hγp heq

/-- If `p ∈ allPos (layT T)` and `layLab T p = some v`, then `wordOf T [] p = some γ` with `γ ∈ T.S ∪ T.P`,
and `p ∈ nodes (layT T) ↔ γ ∈ T.S`, `p ∈ leaves (layT T) ↔ γ ∈ T.P`. -/
theorem wordOf_parent_mem_nodes {T : Cut V (n + 1)} {p : SC.Proj.Pos n}
    (hp : p ∈ SC.Proj.nodes (CompT11.layT T) ∪ SC.Proj.leaves (CompT11.layT T))
    (hne : p ≠ []) :
    p.dropLast ∈ SC.Proj.nodes (CompT11.layT T) := by
  have aux : ∀ (t : PTree n) (q : SC.Proj.Pos n),
      q ∈ SC.Proj.nodes t ∪ SC.Proj.leaves t → q ≠ [] → q.dropLast ∈ SC.Proj.nodes t := by
    intro t
    induction t with
    | leaf =>
      intro q hq hne
      simp only [SC.Proj.nodes, SC.Proj.leaves, empty_union, mem_singleton] at hq
      exact absurd hq hne
    | node c ih =>
      intro q hq hne
      cases q with
      | nil => exact absurd rfl hne
      | cons j q' =>
        cases q' with
        | nil => simp [SC.Proj.nodes]
        | cons k q'' =>
          rw [List.dropLast_cons_cons, CompT11.mem_nodes_cons_t11]
          apply ih j (k :: q'') _ (by simp)
          rcases mem_union.mp hq with hN | hL
          · exact mem_union_left _ (CompT11.mem_nodes_cons_t11 j (k :: q'') |>.mp hN)
          · obtain ⟨j', r, hr, hL'⟩ := CompT11.N.mem_leaves_node_t11.mp hL
            obtain ⟨rfl, rfl⟩ := List.cons.inj hr
            exact mem_union_right _ hL'
  exact aux (CompT11.layT T) p hp hne

theorem wordOf_dropLast {T : Cut V (n + 1)} {p : SC.Proj.Pos n} {γ : List (Fin (n + 1 + 1))}
    (hne : p ≠ []) (hw : CompT11.wordOf T [] p = some γ) :
    ∃ (γ' : List (Fin (n + 1 + 1))) (i : Fin (n + 1 + 1)),
      CompT11.wordOf T [] p.dropLast = some γ' ∧ γ = γ' ++ [i] := by
  have hp : p = p.dropLast ++ [p.getLast hne] := (List.dropLast_append_getLast hne).symm
  rw [hp, CompT11.N.wordOf_append_t11] at hw
  obtain ⟨γ', hw', hbind⟩ := Option.bind_eq_some_iff.mp hw
  obtain ⟨i, _, rfl⟩ := Option.map_eq_some_iff.mp hbind
  exact ⟨γ', i, hw', rfl⟩

theorem allPos_shortAt_sub (b : ℕ) (sp : SC.Proj.Pos n → Bool) :
    ∀ t : PTree n,
      SC.Proj.nodes (SC.Proj.shortAt b t sp) ⊆ SC.Proj.nodes t ∧
      SC.Proj.leaves (SC.Proj.shortAt b t sp) ⊆ SC.Proj.nodes t ∪ SC.Proj.leaves t := by
  have cap_sub : ∀ (k : ℕ) (t : PTree n),
      SC.Proj.nodes (PTree.cap k t) ⊆ SC.Proj.nodes t ∧
      SC.Proj.leaves (PTree.cap k t) ⊆ SC.Proj.nodes t ∪ SC.Proj.leaves t := by
    intro k
    induction k with
    | zero =>
      intro t
      cases t <;> simp [PTree.cap, SC.Proj.nodes, SC.Proj.leaves]
    | succ k ih =>
      intro t
      cases t with
      | leaf => simp [PTree.cap, SC.Proj.nodes, SC.Proj.leaves]
      | node c =>
        simp only [PTree.cap]
        constructor
        · intro p hp
          cases p with
          | nil => simp [SC.Proj.nodes]
          | cons j p =>
            rw [CompT11.mem_nodes_cons_t11] at hp ⊢
            exact (ih (c j)).1 hp
        · intro p hp
          obtain ⟨j, p', rfl, hp'⟩ := CompT11.N.mem_leaves_node_t11.mp hp
          rcases mem_union.mp ((ih (c j)).2 hp') with hN | hL
          · exact mem_union_left _ ((CompT11.mem_nodes_cons_t11 j p').mpr hN)
          · exact mem_union_right _ (CompT11.N.mem_leaves_node_t11.mpr ⟨j, p', rfl, hL⟩)
  intro t
  induction t generalizing sp with
  | leaf => simp [SC.Proj.shortAt, SC.Proj.nodes, SC.Proj.leaves]
  | node c ih =>
    simp only [SC.Proj.shortAt]
    split_ifs
    · exact cap_sub (b + 1) (node c)
    · constructor
      · intro p hp
        cases p with
        | nil => simp [SC.Proj.nodes]
        | cons j p =>
          rw [CompT11.mem_nodes_cons_t11] at hp ⊢
          exact (ih j (fun δ => sp (j :: δ))).1 hp
      · intro p hp
        obtain ⟨j, p', rfl, hp'⟩ := CompT11.N.mem_leaves_node_t11.mp hp
        rcases mem_union.mp ((ih j (fun δ => sp (j :: δ))).2 hp') with hN | hL
        · exact mem_union_left _ ((CompT11.mem_nodes_cons_t11 j p').mpr hN)
        · exact mem_union_right _ (CompT11.N.mem_leaves_node_t11.mpr ⟨j, p', rfl, hL⟩)

theorem nodes_leaves_disjoint : ∀ t : PTree n, Disjoint (SC.Proj.nodes t) (SC.Proj.leaves t)
  | leaf => by simp [SC.Proj.nodes, SC.Proj.leaves]
  | node c => by
    rw [disjoint_left]
    intro p hN hL
    obtain ⟨j, p', rfl, hL'⟩ := CompT11.N.mem_leaves_node_t11.mp hL
    exact disjoint_left.mp (nodes_leaves_disjoint (c j))
      ((CompT11.mem_nodes_cons_t11 j p').mp hN) hL'

theorem leaves_shortAt_child {b : ℕ} {t : PTree n} {sp : SC.Proj.Pos n → Bool}
    {z : SC.Proj.Pos n} (hz : z ∈ SC.Proj.nodes (SC.Proj.shortAt b t sp))
    {γ : SC.Proj.Pos n} (hγ : γ ∈ SC.Proj.leaves t) (hne : γ ≠ []) (hpar : γ.dropLast = z) :
    γ ∈ SC.Proj.leaves (SC.Proj.shortAt b t sp) := by
  have cap_child : ∀ (k : ℕ) (t : PTree n) (z : SC.Proj.Pos n),
      z ∈ SC.Proj.nodes (PTree.cap k t) →
      ∀ γ ∈ SC.Proj.leaves t, γ ≠ [] → γ.dropLast = z → γ ∈ SC.Proj.leaves (PTree.cap k t) := by
    intro k
    induction k with
    | zero =>
      intro t z hz
      simp [PTree.cap, SC.Proj.nodes] at hz
    | succ k ih =>
      intro t
      cases t with
      | leaf => intro z hz; simp [PTree.cap, SC.Proj.nodes] at hz
      | node c =>
        intro z hz γ hγ hne hpar
        obtain ⟨j, γ', rfl, hγ'⟩ := CompT11.N.mem_leaves_node_t11.mp hγ
        simp only [PTree.cap] at hz ⊢
        refine CompT11.N.mem_leaves_node_t11.mpr ⟨j, γ', rfl, ?_⟩
        cases γ' with
        | nil =>
          have hc : c j = leaf := by
            cases hcj : c j with
            | leaf => rfl
            | node c' =>
              rw [hcj] at hγ'
              obtain ⟨_, _, hcontra, _⟩ := CompT11.N.mem_leaves_node_t11.mp hγ'
              cases hcontra
          rw [hc]
          cases k <;> simp [PTree.cap, SC.Proj.leaves]
        | cons k' γ'' =>
          rw [List.dropLast_cons_cons] at hpar
          subst hpar
          exact ih (c j) (k' :: γ'').dropLast
            ((CompT11.mem_nodes_cons_t11 j _).mp hz) (k' :: γ'') hγ' (by simp) rfl
  induction t generalizing sp z γ with
  | leaf => simp [SC.Proj.shortAt, SC.Proj.nodes] at hz
  | node c ih =>
    simp only [SC.Proj.shortAt] at hz ⊢
    split_ifs at hz ⊢
    · exact cap_child (b + 1) (node c) z hz γ hγ hne hpar
    · obtain ⟨j, γ', rfl, hγ'⟩ := CompT11.N.mem_leaves_node_t11.mp hγ
      refine CompT11.N.mem_leaves_node_t11.mpr ⟨j, γ', rfl, ?_⟩
      cases γ' with
      | nil =>
        have hc : c j = leaf := by
          cases hcj : c j with
          | leaf => rfl
          | node c' =>
            rw [hcj] at hγ'
            obtain ⟨_, _, hcontra, _⟩ := CompT11.N.mem_leaves_node_t11.mp hγ'
            cases hcontra
        rw [hc]
        simp [SC.Proj.shortAt, SC.Proj.leaves]
      | cons k' γ'' =>
        rw [List.dropLast_cons_cons] at hpar
        subst hpar
        exact ih j ((CompT11.mem_nodes_cons_t11 j _).mp hz) hγ' (by simp) rfl

/-- On any `D : SlotD x.V d` whose `D.c` is a cut `IsCut x.P.GS (d-1+1) u (some D.u) D.c`,
`occEdgeD D` is injective on all labelled positions of `T0D D`, and for every interior node
`z ∈ nodes (layout K D s)`:
1. `(occEdgeD D γ).2 = zVD D z ↔ γ ≠ [] ∧ γ.dropLast = z`,
2. `(occEdgeD D γ).1 ≠ zVD D z` for all `γ ∈ pins ∪ terminals none`. -/
theorem occEdgeD_props {d : ℕ} {x : Instc d} {K : PhiConst2} {D : D8.SlotD x.V d} {u : x.V}
    (hcut : IsCut x.P.GS (d - 1 + 1) u (some D.u) D.c)
    (s : D8.Deform d) :
    let pins := D8.terminals x K D s
    let orig := D8.terminals x K D none
    (Set.InjOn (D8.occEdgeD D) ((pins ∪ orig : Finset (SC.Proj.Pos (d - 1))) : Set _)) ∧
    ∀ z ∈ SC.Proj.nodes (D8.layout x K D s),
      (∀ γ ∈ pins ∪ orig, (D8.occEdgeD D γ).2 = D8.zVD D z ↔ γ ≠ [] ∧ γ.dropLast = z) ∧
      (∀ γ ∈ pins ∪ orig, (D8.occEdgeD D γ).1 ≠ D8.zVD D z) ∧
      (∀ γ ∈ orig, γ ≠ [] → γ.dropLast = z → γ ∈ pins) := by
  have hsub_all : ∀ γ ∈ D8.terminals x K D s ∪ D8.terminals x K D none,
      γ ∈ SC.Proj.nodes (T0D D) ∪ SC.Proj.leaves (T0D D) ∧ (CompT11.layLab D.c γ).isSome := by
    intro γ hγ
    rcases mem_union.mp hγ with h1 | h2
    · obtain ⟨hL, hS⟩ := mem_filter.mp h1
      refine ⟨?_, hS⟩
      cases s with
      | none => exact mem_union_right _ hL
      | some sv => exact (allPos_shortAt_sub K.bblk sv.1 (T0D D)).2 hL
    · obtain ⟨hL, hS⟩ := mem_filter.mp h2
      exact ⟨mem_union_right _ hL, hS⟩
  have hnodes_sub : SC.Proj.nodes (D8.layout x K D s) ⊆ SC.Proj.nodes (T0D D) := by
    cases s with
    | none => exact Subset.rfl
    | some sv => exact (allPos_shortAt_sub K.bblk sv.1 (T0D D)).1
  have hlab_inj := layLab_inj_nodes hcut
  have hzVD_eq : ∀ {p : SC.Proj.Pos (d - 1)} {v : x.V},
      CompT11.layLab D.c p = some v → D8.zVD D p = v := by
    intro p v h; simp [D8.zVD, h]
  have hnode_some : ∀ p ∈ SC.Proj.nodes (T0D D), ∃ v, CompT11.layLab D.c p = some v := by
    intro p hp
    obtain ⟨γ, _, hw, _⟩ := CompT11.nodes_layT_t11 D.c hp
    exact ⟨D.c.lab γ, by simp [CompT11.layLab, hw]⟩
  refine ⟨?_, ?_⟩
  · -- Injectivity of `occEdgeD D` on `pins ∪ orig`
    intro γ₁ hγ₁ γ₂ hγ₂ heq
    have h1 := hsub_all γ₁ hγ₁
    have h2 := hsub_all γ₂ hγ₂
    obtain ⟨v₁, hv₁⟩ := Option.isSome_iff_exists.mp h1.2
    obtain ⟨v₂, hv₂⟩ := Option.isSome_iff_exists.mp h2.2
    have hfst : v₁ = v₂ := by
      have := congrArg Prod.fst heq
      simpa [D8.occEdgeD, hv₁, hv₂, D8.zVD] using this
    have hsnd := congrArg Prod.snd heq
    by_cases hne1 : γ₁ = []
    · by_cases hne2 : γ₂ = []
      · exact hne1.trans hne2.symm
      · exfalso
        have hp2 := wordOf_parent_mem_nodes h2.1 hne2
        obtain ⟨w₂, hw₂⟩ := hnode_some _ hp2
        simp only [D8.occEdgeD, hne1, if_true, hne2, if_false, hzVD_eq hw₂] at hsnd
        exact hlab_inj.2 _ hp2 (by rw [hw₂, hsnd])
    · by_cases hne2 : γ₂ = []
      · exfalso
        have hp1 := wordOf_parent_mem_nodes h1.1 hne1
        obtain ⟨w₁, hw₁⟩ := hnode_some _ hp1
        simp only [D8.occEdgeD, hne1, if_false, hne2, if_true, hzVD_eq hw₁] at hsnd
        exact hlab_inj.2 _ hp1 (by rw [hw₁, hsnd])
      · have hp1 := wordOf_parent_mem_nodes h1.1 hne1
        have hp2 := wordOf_parent_mem_nodes h2.1 hne2
        obtain ⟨w₁, hw₁⟩ := hnode_some _ hp1
        obtain ⟨w₂, hw₂⟩ := hnode_some _ hp2
        simp only [D8.occEdgeD, hne1, hne2, if_false, hzVD_eq hw₁, hzVD_eq hw₂] at hsnd
        have hpar_eq : γ₁.dropLast = γ₂.dropLast :=
          hlab_inj.1 hp1 hp2 (by rw [hw₁, hw₂, hsnd])
        obtain ⟨δ₁, hδ₁, hwδ₁, hlab₁⟩ := CompT11.layLab_word_t11 D.c hcut.root_mem hv₁
        obtain ⟨δ₂, hδ₂, hwδ₂, hlab₂⟩ := CompT11.layLab_word_t11 D.c hcut.root_mem hv₂
        obtain ⟨α₁, i₁, hwa₁, rfl⟩ := wordOf_dropLast hne1 hwδ₁
        obtain ⟨α₂, i₂, hwa₂, rfl⟩ := wordOf_dropLast hne2 hwδ₂
        rw [hpar_eq] at hwa₁
        have hα : α₁ = α₂ := Option.some.inj (hwa₁.symm.trans hwa₂)
        subst hα
        have hi : i₁ = i₂ := hcut.kids_inj α₁ i₁ i₂ hδ₁ hδ₂ (hlab₁.trans (hfst.trans hlab₂.symm))
        subst hi
        exact CompT11.wordOf_inj_t11 D.c [] γ₁ γ₂ (α₁ ++ [i₁]) hwδ₁ hwδ₂
  · -- Properties relative to `z ∈ nodes (layout K D s)`
    intro z hz
    have hz0 : z ∈ SC.Proj.nodes (T0D D) := hnodes_sub hz
    obtain ⟨vz, hvz⟩ := hnode_some z hz0
    refine ⟨?_, ?_, ?_⟩
    · intro γ hγ
      have h1 := hsub_all γ hγ
      constructor
      · intro hsnd
        by_cases hne : γ = []
        · exfalso
          simp only [D8.occEdgeD, hne, if_true, hzVD_eq hvz] at hsnd
          exact hlab_inj.2 z hz0 (by rw [hvz, hsnd])
        · refine ⟨hne, ?_⟩
          have hp := wordOf_parent_mem_nodes h1.1 hne
          obtain ⟨wp, hwp⟩ := hnode_some _ hp
          simp only [D8.occEdgeD, hne, if_false, hzVD_eq hwp, hzVD_eq hvz] at hsnd
          exact hlab_inj.1 hp hz0 (by rw [hwp, hvz, hsnd])
      · rintro ⟨hne, rfl⟩
        simp [D8.occEdgeD, hne]
    · intro γ hγ hfst
      have h1 := hsub_all γ hγ
      obtain ⟨vγ, hvγ⟩ := Option.isSome_iff_exists.mp h1.2
      simp only [D8.occEdgeD, hzVD_eq hvγ, hzVD_eq hvz] at hfst
      subst hfst
      obtain ⟨δγ, hδγ, hwγ, hlabγ⟩ := CompT11.layLab_word_t11 D.c hcut.root_mem hvγ
      obtain ⟨δz, hδz, hwz, hlabz⟩ := CompT11.nodes_layT_t11 D.c hz0
      have hlabz' : D.c.lab δz = vγ := by
        simpa [CompT11.layLab, hwz] using hvz
      rcases mem_union.mp hδγ with hSγ | hPγ
      · have hδeq : δγ = δz := hcut.inj hSγ hδz (hlabγ.trans hlabz'.symm)
        subst hδeq
        have hγz : γ = z := CompT11.wordOf_inj_t11 D.c [] γ z δγ hwγ hwz
        subst hγz
        rcases mem_union.mp hγ with hpin | horig
        · exact disjoint_left.mp (nodes_leaves_disjoint (D8.layout x K D s)) hz (mem_filter.mp hpin).1
        · exact disjoint_left.mp (nodes_leaves_disjoint (T0D D)) hz0 (mem_filter.mp horig).1
      · exact hcut.bdry_out δγ hPγ δz hδz (hlabγ.trans hlabz'.symm)
    · intro γ hγ hne hpar
      obtain ⟨hL, hS⟩ := mem_filter.mp hγ
      refine mem_filter.mpr ⟨?_, hS⟩
      cases s with
      | none => exact hL
      | some sv => exact leaves_shortAt_child hz hL hne hpar

/-- `layT (promCut T pm) = promAt (layT T) st` and identical labels on leaves of `promAt`. -/
theorem layT_promCut_eq {u a : V} {T : Cut V (n + 1)}
    (hdeg : ∀ v, G.degree v ≤ n + 1 + 1) (hux : G.Adj u a)
    (hcut : IsCut G (n + 1) a (some u) T) (pm : V → V → Bool) :
    let st : SC.Proj.Pos n → Bool := fun γ =>
      decide (γ ∈ SC.Proj.leaves (CompT11.layT T) ∧ (CompT11.layLab T γ).isSome) &&
        pm ((CompT11.layLab T γ).getD u)
          (if γ = [] then u else (CompT11.layLab T γ.dropLast).getD u)
    CompT11.layT (SCLevels.promCut T pm) = SC.Proj.promAt (CompT11.layT T) st ∧
    ∀ p ∈ SC.Proj.leaves (SC.Proj.promAt (CompT11.layT T) st),
      CompT11.layLab (SCLevels.promCut T pm) p = CompT11.layLab T p := by
  intro st
  set T' := SCLevels.promCut T pm
  have hS_sub : T'.S ⊆ T.S := filter_subset _ _
  have hsup_le : T'.S.sup List.length ≤ T.S.sup List.length := Finset.sup_mono hS_sub
  -- Any two sufficiently large fuels give the same `treeOf`.
  have treeOf_fuel : ∀ (T0 : Cut V (n + 1)) (f₁ f₂ : ℕ) (γ : List (Fin (n + 1 + 1))),
      (∀ δ ∈ T0.S, γ <+: δ → δ.length < γ.length + f₁) →
      (∀ δ ∈ T0.S, γ <+: δ → δ.length < γ.length + f₂) →
      CompT11.treeOf T0 f₁ γ = CompT11.treeOf T0 f₂ γ := by
    intro T0 f₁
    induction f₁ with
    | zero =>
      intro f₂ γ h1 _
      have hnot : γ ∉ T0.S := fun h => by have := h1 γ h (List.prefix_refl _); omega
      rw [CompT11.treeOf_not_mem_t11 T0 hnot, CompT11.treeOf_not_mem_t11 T0 hnot]
    | succ f₁ ih =>
      intro f₂ γ h1 h2
      by_cases hγ : γ ∈ T0.S
      · cases f₂ with
        | zero => have := h2 γ hγ (List.prefix_refl _); omega
        | succ f₂ =>
          simp only [CompT11.treeOf, hγ, ↓reduceIte]
          congr 1
          funext j
          cases hs : CompT11.slotOf T0 γ j with
          | none => rfl
          | some i =>
            exact ih f₂ (γ ++ [i])
              (fun δ hδ hpre => by
                have := h1 δ hδ ((List.prefix_append γ [i]).trans hpre)
                simp only [List.length_append, List.length_singleton] at *; omega)
              (fun δ hδ hpre => by
                have := h2 δ hδ ((List.prefix_append γ [i]).trans hpre)
                simp only [List.length_append, List.length_singleton] at *; omega)
      · rw [CompT11.treeOf_not_mem_t11 T0 hγ, CompT11.treeOf_not_mem_t11 T0 hγ]
  -- At any `γ ∈ T'.S`, `usedL T' γ = usedL T γ`.
  have usedL_eq : ∀ γ ∈ T'.S, CompT11.usedL T' γ = CompT11.usedL T γ := by
    intro γ hγ
    obtain ⟨hγT, hno⟩ := mem_filter.mp hγ
    unfold CompT11.usedL
    refine List.filter_congr fun i _ => ?_
    simp only [decide_eq_decide]
    constructor
    · exact fun h => promCut_SP_sub T pm hcut h
    · intro hi
      have hno_strict : ∀ q ∈ SCLevels.promPar T pm, q <+: γ ++ [i] → q = γ ++ [i] := by
        intro q hq hpre
        by_contra hne
        have hdrop := SCCutsPre.N.cut_bal_aux.prefix_dropLast_of_ne hpre hne
        rw [List.dropLast_concat] at hdrop
        exact hno q hq hdrop
      simp only [T', SCLevels.promCut, mem_union, mem_filter]
      by_cases hq : γ ++ [i] ∈ SCLevels.promPar T pm
      · exact Or.inr (Or.inr ⟨hq, hno_strict⟩)
      · rcases mem_union.mp hi with hSi | hPi
        · exact Or.inl ⟨hSi, fun q hq' hpre => hq (hno_strict q hq' hpre ▸ hq')⟩
        · exact Or.inr (Or.inl ⟨hPi, fun q hq' hpre => hq (hno_strict q hq' hpre ▸ hq')⟩)
  -- Key recursion on fuel `f`: at any prefix `p` with `wordOf T [] p = some γ`, `wordOf T' [] p = some γ`,
  -- and no strict ancestor of `γ` in `promPar T pm`.
  set F := T.S.sup List.length + 1
  have hmain : ∀ (f : ℕ) (p : SC.Proj.Pos n) (γ : List (Fin (n + 1 + 1))),
      f + γ.length = F →
      CompT11.wordOf T [] p = some γ →
      CompT11.wordOf T' [] p = some γ →
      (∀ q ∈ SCLevels.promPar T pm, q <+: γ → q = γ) →
      CompT11.treeOf T' f γ = SC.Proj.promAt (CompT11.treeOf T f γ) (fun δ => st (p ++ δ)) ∧
      ∀ q ∈ SC.Proj.leaves (SC.Proj.promAt (CompT11.treeOf T f γ) (fun δ => st (p ++ δ))),
        CompT11.wordOf T' γ q = CompT11.wordOf T γ q := by
    intro f
    induction f with
    | zero =>
      intro p γ hf _ _ _
      have hnotT : γ ∉ T.S := fun h => by
        have := Finset.le_sup (f := List.length) h; omega
      have hnotT' : γ ∉ T'.S := fun h => hnotT (hS_sub h)
      simp [CompT11.treeOf, SC.Proj.promAt, SC.Proj.leaves, CompT11.wordOf]
    | succ f ih =>
      intro p γ hf hwp hwp' hno_anc
      by_cases hγT : γ ∈ T.S
      · -- Check `γ ∈ promPar T pm` iff `∃ j, isLeaf (c j) = true ∧ st (p ++ [j]) = true`.
        have hchild_iff : (γ ∈ SCLevels.promPar T pm) ↔
            ∃ j : Fin (n + 1),
              SC.Proj.isLeaf (match CompT11.slotOf T γ j with
                | some i => CompT11.treeOf T f (γ ++ [i])
                | none => leaf) = true ∧
              st (p ++ [j]) = true := by
          have htree_sub : (CompT11.layT T).sub p = some (CompT11.treeOf T (f + 1) γ) := by
            have aux_sub : ∀ (g : ℕ) (γ₀ : List (Fin (n + 1 + 1))) (q : SC.Proj.Pos n)
                (γ₁ : List (Fin (n + 1 + 1))),
                g + γ₀.length = F →
                CompT11.wordOf T γ₀ q = some γ₁ →
                (∀ δ, γ₀ <+: δ → δ <+: γ₁ → δ ≠ γ₁ → δ ∈ T.S) →
                (CompT11.treeOf T g γ₀).sub q = some (CompT11.treeOf T (g - q.length) γ₁) := by
              intro g γ₀ q
              induction q generalizing g γ₀ with
              | nil =>
                intro γ₁ _ hw _
                cases Option.some.inj hw
                simp [PTree.sub]
              | cons j q ihq =>
                intro γ₁ hg hw hmid
                rw [CompT11.wordOf_cons_t11] at hw
                obtain ⟨i, hslot, hw'⟩ := Option.bind_eq_some_iff.mp hw
                have hγ₀S : γ₀ ∈ T.S := hmid γ₀ (List.prefix_refl _)
                  ((List.prefix_append γ₀ [i]).trans (CompT11.wordOf_spec_t11 T _ q γ₁ hw').2.1)
                  (by
                    intro heq
                    have hlen := (CompT11.wordOf_spec_t11 T (γ₀ ++ [i]) q γ₁ hw').1
                    rw [← heq] at hlen; simp at hlen; omega)
                cases g with
                | zero =>
                  have := Finset.le_sup (f := List.length) hγ₀S; omega
                | succ g =>
                  simp only [CompT11.treeOf, hγ₀S, ↓reduceIte, PTree.sub, hslot]
                  have hsub := ihq g (γ₀ ++ [i]) γ₁ (by simp; omega) hw' (fun δ h1 h2 hne =>
                    hmid δ ((List.prefix_append γ₀ [i]).trans h1) h2 hne)
                  simpa [Nat.succ_sub_succ] using hsub
            have hmid : ∀ δ, ([] : List (Fin (n + 1 + 1))) <+: δ → δ <+: γ → δ ≠ γ → δ ∈ T.S :=
              fun δ _ hpre _ => SCCutsPre.N.cut_bal_aux.prefix_mem_S hcut γ hγT δ hpre
            have hsub := aux_sub F [] p γ (by simp) hwp hmid
            have hplen : p.length = γ.length := by
              simpa using (CompT11.wordOf_spec_t11 T [] p γ hwp).1.symm
            rw [hplen, show F - γ.length = f + 1 by omega] at hsub
            exact hsub
          have hleaf_iff : ∀ j : Fin (n + 1),
              p ++ [j] ∈ SC.Proj.leaves (CompT11.layT T) ↔
                SC.Proj.isLeaf (match CompT11.slotOf T γ j with
                  | some i => CompT11.treeOf T f (γ ++ [i])
                  | none => leaf) = true := by
            intro j
            have hsub_j : (CompT11.layT T).sub (p ++ [j]) =
                some (match CompT11.slotOf T γ j with
                  | some i => CompT11.treeOf T f (γ ++ [i])
                  | none => leaf) := by
              have hsub_append : ∀ (t : PTree n) (a b : SC.Proj.Pos n),
                  t.sub (a ++ b) = (t.sub a).bind fun s => s.sub b := by
                intro t a
                induction a generalizing t with
                | nil => intro b; simp [PTree.sub]
                | cons k a iha =>
                  intro b
                  cases t with
                  | leaf => simp [PTree.sub]
                  | node c => exact iha (c k) b
              rw [hsub_append, htree_sub, Option.bind_some]
              simp only [CompT11.treeOf, hγT, ↓reduceIte, PTree.sub]
              rfl
            have sub_leaf : ∀ (t : PTree n) (q : SC.Proj.Pos n),
                q ∈ SC.Proj.leaves t ↔ t.sub q = some leaf := by
              intro t
              induction t with
              | leaf =>
                intro q
                cases q <;> simp [SC.Proj.leaves, PTree.sub]
              | node c ih =>
                intro q
                cases q with
                | nil => simp [SC.Proj.leaves, PTree.sub]
                | cons k q =>
                  rw [CompT11.N.mem_leaves_node_t11]
                  simp only [PTree.sub, List.cons.injEq]
                  constructor
                  · rintro ⟨a, q', ⟨rfl, rfl⟩, hq'⟩; exact (ih k q).mp hq'
                  · intro h; exact ⟨k, q, ⟨rfl, rfl⟩, (ih k q).mpr h⟩
            rw [sub_leaf, hsub_j]
            cases hmatch : (match CompT11.slotOf T γ j with
              | some i => CompT11.treeOf T f (γ ++ [i])
              | none => leaf) <;> simp [SC.Proj.isLeaf]
          have hst_j : ∀ j : Fin (n + 1),
              (SC.Proj.isLeaf (match CompT11.slotOf T γ j with
                | some i => CompT11.treeOf T f (γ ++ [i])
                | none => leaf) = true ∧ st (p ++ [j]) = true) ↔
              ∃ i, CompT11.slotOf T γ j = some i ∧ γ ++ [i] ∈ T.P ∧
                pm (T.lab (γ ++ [i])) (T.lab γ) = true := by
            intro j
            have hwj : CompT11.wordOf T [] (p ++ [j]) =
                (CompT11.slotOf T γ j).map fun i => γ ++ [i] := by
              rw [CompT11.N.wordOf_append_t11, hwp, Option.bind_some]
            have hdrop_j : (p ++ [j]).dropLast = p := List.dropLast_concat
            constructor
            · rintro ⟨hlf, hst⟩
              simp only [st, Bool.and_eq_true, decide_eq_true_eq, List.append_eq_nil_iff,
                List.cons_ne_nil, and_false, not_false_eq_true, ↓reduceIte, hdrop_j] at hst
              cases hs : CompT11.slotOf T γ j with
              | none => simp [CompT11.layLab, hwj, hs] at hst
              | some i =>
                have hnotS : γ ++ [i] ∉ T.S := by
                  intro hSi
                  rw [hs] at hlf
                  have hlt : (γ ++ [i]).length < F := Nat.lt_succ_of_le (Finset.le_sup (f := List.length) hSi)
                  cases f with
                  | zero => simp at hlt; omega
                  | succ f' => simp [CompT11.treeOf, hSi, SC.Proj.isLeaf] at hlf
                have hPi : γ ++ [i] ∈ T.P :=
                  (mem_union.mp (CompT11.slotOf_mem_t11 T hs)).resolve_left hnotS
                refine ⟨i, rfl, hPi, ?_⟩
                simpa [CompT11.layLab, hwj, hs, hwp] using hst.2
            · rintro ⟨i, hs, hPi, hpm⟩
              have hnotS : γ ++ [i] ∉ T.S := disjoint_right.mp hcut.disj hPi
              have hlf : SC.Proj.isLeaf (match CompT11.slotOf T γ j with
                | some i => CompT11.treeOf T f (γ ++ [i])
                | none => leaf) = true := by
                rw [hs]; dsimp only; rw [CompT11.treeOf_not_mem_t11 T hnotS]; rfl
              refine ⟨hlf, ?_⟩
              simp only [st, Bool.and_eq_true, decide_eq_true_eq, List.append_eq_nil_iff,
                List.cons_ne_nil, and_false, not_false_eq_true, ↓reduceIte, hdrop_j]
              refine ⟨⟨(hleaf_iff j).mpr hlf, by simp [CompT11.layLab, hwj, hs]⟩, ?_⟩
              simpa [CompT11.layLab, hwj, hs, hwp] using hpm
          constructor
          · intro hγP
            obtain ⟨δ, hδ, hdrop⟩ := mem_image.mp hγP
            obtain ⟨hδP, hne, hpm⟩ := mem_filter.mp hδ
            have hδeq : δ = γ ++ [δ.getLast hne] := by
              rw [← hdrop]; exact (List.dropLast_append_getLast hne).symm
            set i := δ.getLast hne
            have hi_mem : i ∈ CompT11.usedL T γ :=
              (CompT11.mem_usedL_t11 T).mpr (mem_union_right _ (hδeq ▸ hδP))
            obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hi_mem
            have hlen_le := CompT11.N.kids_le_proof G hdeg hux hcut hγT
            refine ⟨⟨idx, lt_of_lt_of_le hidx_lt hlen_le⟩, (hst_j _).mpr ⟨i, ?_, hδeq ▸ hδP, ?_⟩⟩
            · unfold CompT11.slotOf
              rw [List.getElem?_eq_getElem hidx_lt, hidx_eq]
            · rw [← hδeq, ← hdrop]; exact hpm
          · rintro ⟨j, hj⟩
            obtain ⟨i, _, hPi, hpm⟩ := (hst_j j).mp hj
            refine mem_image.mpr ⟨γ ++ [i], mem_filter.mpr ⟨hPi, by simp, ?_⟩, List.dropLast_concat⟩
            simpa [List.dropLast_concat] using hpm
        by_cases hγP : γ ∈ SCLevels.promPar T pm
        · have hnotT' : γ ∉ T'.S := fun h => (mem_filter.mp h).2 γ hγP (List.prefix_refl _)
          have hTree : CompT11.treeOf T' (f + 1) γ = leaf := CompT11.treeOf_not_mem_t11 T' hnotT' _
          have hProm : SC.Proj.promAt (CompT11.treeOf T (f + 1) γ) (fun δ => st (p ++ δ)) = leaf := by
            simp only [CompT11.treeOf, hγT, ↓reduceIte, SC.Proj.promAt]
            exact if_pos (hchild_iff.mp hγP)
          rw [hTree, hProm]
          refine ⟨rfl, fun q hq => ?_⟩
          obtain rfl := CompT11.N.mem_leaves_leaf_t11.mp hq
          rfl
        · have hγT' : γ ∈ T'.S := mem_filter.mpr ⟨hγT, fun q hq hpre => hγP (hno_anc q hq hpre ▸ hq)⟩
          have hslot_eq : ∀ j, CompT11.slotOf T' γ j = CompT11.slotOf T γ j := fun j => by
            simp [CompT11.slotOf, usedL_eq γ hγT']
          have hProm : SC.Proj.promAt (CompT11.treeOf T (f + 1) γ) (fun δ => st (p ++ δ)) =
              node (fun j => SC.Proj.promAt
                (match CompT11.slotOf T γ j with
                  | some i => CompT11.treeOf T f (γ ++ [i])
                  | none => leaf)
                (fun δ => st (p ++ (j :: δ)))) := by
            simp only [CompT11.treeOf, hγT, ↓reduceIte, SC.Proj.promAt]
            exact if_neg (mt hchild_iff.mpr hγP)
          rw [hProm]
          simp only [CompT11.treeOf, hγT', ↓reduceIte, hslot_eq]
          have hstep : ∀ j : Fin (n + 1),
              (match CompT11.slotOf T γ j with
                | some i => CompT11.treeOf T' f (γ ++ [i])
                | none => leaf) =
              SC.Proj.promAt
                (match CompT11.slotOf T γ j with
                  | some i => CompT11.treeOf T f (γ ++ [i])
                  | none => leaf)
                (fun δ => st (p ++ (j :: δ))) ∧
              ∀ q' ∈ SC.Proj.leaves (SC.Proj.promAt
                (match CompT11.slotOf T γ j with
                  | some i => CompT11.treeOf T f (γ ++ [i])
                  | none => leaf)
                (fun δ => st (p ++ (j :: δ)))),
                CompT11.wordOf T' γ (j :: q') = CompT11.wordOf T γ (j :: q') := by
            intro j
            cases hs : CompT11.slotOf T γ j with
            | none =>
              refine ⟨rfl, fun q' _ => ?_⟩
              simp [CompT11.wordOf_cons_t11, hslot_eq, hs]
            | some i =>
              have hwpj : CompT11.wordOf T [] (p ++ [j]) = some (γ ++ [i]) := by
                rw [CompT11.N.wordOf_append_t11, hwp, Option.bind_some, hs]; rfl
              have hwpj' : CompT11.wordOf T' [] (p ++ [j]) = some (γ ++ [i]) := by
                rw [CompT11.N.wordOf_append_t11, hwp', Option.bind_some, hslot_eq, hs]; rfl
              have hno_i : ∀ q ∈ SCLevels.promPar T pm, q <+: γ ++ [i] → q = γ ++ [i] := by
                intro q hq hpre
                by_contra hne
                have hdrop := SCCutsPre.N.cut_bal_aux.prefix_dropLast_of_ne hpre hne
                rw [List.dropLast_concat] at hdrop
                exact hγP (hno_anc q hq hdrop ▸ hq)
              have hi := ih (p ++ [j]) (γ ++ [i]) (by simp; omega) hwpj hwpj' hno_i
              have hfun : (fun δ => st (p ++ j :: δ)) = (fun δ => st ((p ++ [j]) ++ δ)) := by
                funext δ; simp
              rw [hfun]
              refine ⟨hi.1, fun q' hq' => ?_⟩
              rw [CompT11.wordOf_cons_t11, CompT11.wordOf_cons_t11, hslot_eq, hs]
              exact hi.2 q' hq'
          refine ⟨by congr 1; funext j; exact (hstep j).1, fun q hq => ?_⟩
          obtain ⟨j, q', rfl, hq'⟩ := CompT11.N.mem_leaves_node_t11.mp hq
          exact (hstep j).2 q' hq'
      · have hnotT' : γ ∉ T'.S := fun h => hγT (hS_sub h)
        rw [CompT11.treeOf_not_mem_t11 T' hnotT', CompT11.treeOf_not_mem_t11 T hγT]
        refine ⟨rfl, fun q hq => ?_⟩
        obtain rfl := CompT11.N.mem_leaves_leaf_t11.mp hq
        rfl
  obtain ⟨h1, h2⟩ := hmain F [] [] (by simp) rfl rfl (fun q _ hpre => List.prefix_nil.mp hpre)
  have hfuel : CompT11.layT T' = CompT11.treeOf T' F [] := by
    unfold CompT11.layT
    exact treeOf_fuel T' (T'.S.sup List.length + 1) F []
      (fun δ hδ _ => by simp only [List.length_nil, zero_add]; exact Nat.lt_succ_of_le (Finset.le_sup (f := List.length) hδ))
      (fun δ hδ _ => by simp only [List.length_nil, zero_add]; exact Nat.lt_succ_of_le (Finset.le_sup (f := List.length) (hS_sub hδ)))
  refine ⟨by rw [hfuel]; exact h1, fun p hp => ?_⟩
  unfold CompT11.layLab
  rw [h2 p hp]
  rfl

/-- `arm x D` is injective on all labelled positions of `T0D D` (in particular on `nodes` and `pins`),
and every node / pin arm appears in `D4.arms`. -/
theorem arm_inj_and_mem {d : ℕ} (x : Instc d) (w : Word d x.t) {j : ℕ} {s : Fin d} {u : x.V}
    {D : D8.SlotD x.V d} (hDu : D.u = D6.vertex x w j)
    (hroot : D4.slotRoot x w j s = some u) (hadj : x.P.GS.Adj D.u u)
    (hcut : IsCut x.P.GS (d - 1 + 1) u (some D.u) D.c) :
    (∀ p ∈ SC.Proj.nodes (T0D D) ∪ SC.Proj.leaves (T0D D), (CompT11.layLab D.c p).isSome →
      ∃ A : List x.V, SCShort.armOf D.u (CompT11.layLab D.c) p = some A ∧
        A.head? = some D.u ∧ A.getLast? = CompT11.layLab D.c p ∧
        A.length = p.length + 2 ∧ A.IsChain x.P.GS.Adj ∧
        (p ∈ SC.Proj.nodes (T0D D) → A.Nodup ∧ A ∈ D4.arms x w j s false) ∧
        A ∈ D4.arms x w j s true) ∧
    Set.InjOn (D8.arm x D)
      ({p | p ∈ SC.Proj.nodes (T0D D) ∪ SC.Proj.leaves (T0D D) ∧ (CompT11.layLab D.c p).isSome}) := by
  have take_word : ∀ (γ₀ : List (Fin (d - 1 + 1 + 1))) (q : SC.Proj.Pos (d - 1))
      (γ₁ : List (Fin (d - 1 + 1 + 1))), CompT11.wordOf D.c γ₀ q = some γ₁ →
      ∀ m ≤ q.length, CompT11.wordOf D.c γ₀ (q.take m) = some (γ₁.take (γ₀.length + m)) := by
    intro γ₀ q
    induction q generalizing γ₀ with
    | nil =>
      intro γ₁ hw m hm
      have hm0 : m = 0 := by simpa using hm
      subst hm0
      cases Option.some.inj hw
      simp [CompT11.wordOf]
    | cons k q ihq =>
      intro γ₁ hw m hm
      cases m with
      | zero =>
        have hpre := (CompT11.wordOf_spec_t11 D.c γ₀ (k :: q) γ₁ hw).2.1
        simp only [List.take_zero, CompT11.wordOf, add_zero]
        exact congrArg some (List.prefix_iff_eq_take.mp hpre)
      | succ m =>
        rw [CompT11.wordOf_cons_t11] at hw
        obtain ⟨i, hs, hw'⟩ := Option.bind_eq_some_iff.mp hw
        rw [List.take_succ_cons, CompT11.wordOf_cons_t11, hs, Option.bind_some]
        have := ihq (γ₀ ++ [i]) γ₁ hw' m (by simpa using hm)
        simpa [Nat.add_assoc, Nat.add_comm 1 m] using this
  have routes_mem : ∀ (pin : Bool) (n : ℕ) (pre : List x.V) (z : x.V) (rest : List x.V),
      rest.length ≤ n → (pre ++ z :: rest).IsChain x.P.GS.Adj →
      (pre ++ [z]).Nodup →
      (pin = false → (pre ++ z :: rest).Nodup) →
      (pin = true → (pre ++ z :: rest.dropLast).Nodup) →
      pre ++ z :: rest ∈ D4.routes x pin n pre z := by
    intro pin n
    induction n with
    | zero =>
      intro pre z rest hlen _ _ _ _
      cases rest with
      | nil => simp [D4.routes]
      | cons _ _ => simp at hlen
    | succ n ih =>
      intro pre z rest hlen hch hnd0 hndF hndT
      cases rest with
      | nil => simp [D4.routes]
      | cons y rest' =>
        simp only [D4.routes, List.mem_cons, List.mem_flatMap, mem_toList,
          SimpleGraph.mem_neighborFinset]
        right
        have hadjzy : x.P.GS.Adj z y := by
          have hsub : (z :: y :: rest').IsChain x.P.GS.Adj :=
            (List.isChain_append.mp hch).2.1
          exact (List.isChain_cons_cons.mp hsub).1
        refine ⟨y, hadjzy, ?_⟩
        by_cases hy : y ∈ pre ++ [z]
        · rw [if_pos hy]
          cases pin with
          | false =>
            exfalso
            have hnd := hndF rfl
            have hsub : ((pre ++ [z]) ++ y :: rest').Nodup := by simpa using hnd
            exact ((List.nodup_append.mp hsub).2.2 y hy y List.mem_cons_self) rfl
          | true =>
            cases rest' with
            | nil => simp
            | cons w' rest'' =>
              exfalso
              have hnd := hndT rfl
              have hdrop : (y :: w' :: rest'').dropLast = y :: (w' :: rest'').dropLast := rfl
              rw [hdrop] at hnd
              have hsub : ((pre ++ [z]) ++ y :: (w' :: rest'').dropLast).Nodup := by simpa using hnd
              exact ((List.nodup_append.mp hsub).2.2 y hy y List.mem_cons_self) rfl
        · rw [if_neg hy]
          have hnd1 : ((pre ++ [z]) ++ [y]).Nodup := by
            rw [List.nodup_append]
            exact ⟨hnd0, List.nodup_singleton y, fun a ha b hb => by
              rw [List.mem_singleton.mp hb]; exact fun heq => hy (heq ▸ ha)⟩
          have hch1 : ((pre ++ [z]) ++ y :: rest').IsChain x.P.GS.Adj := by simpa using hch
          have hrec := ih (pre ++ [z]) y rest' (by simpa using hlen) hch1 hnd1
            (fun hf => by simpa using hndF hf)
            (fun ht => by
              cases rest' with
              | nil => simpa using hnd1
              | cons w' rest'' =>
                have hnd := hndT ht
                have hdrop : (y :: w' :: rest'').dropLast = y :: (w' :: rest'').dropLast := rfl
                rw [hdrop] at hnd
                simpa using hnd)
          simpa using hrec
  have arm_eq : ∀ p ∈ SC.Proj.nodes (T0D D) ∪ SC.Proj.leaves (T0D D),
      ∀ {v : x.V}, CompT11.layLab D.c p = some v →
      ∃ γ ∈ D.c.S ∪ D.c.P, CompT11.wordOf D.c [] p = some γ ∧ γ.length = p.length ∧
        SCShort.armOf D.u (CompT11.layLab D.c) p =
          some (D.u :: (List.range (p.length + 1)).map fun k => D.c.lab (γ.take k)) := by
    intro p _ v hv
    obtain ⟨γ, hγ, hwγ, _⟩ := CompT11.layLab_word_t11 D.c hcut.root_mem hv
    have hplen : γ.length = p.length := by
      simpa using (CompT11.wordOf_spec_t11 D.c [] p γ hwγ).1
    let vs := (List.range (p.length + 1)).map fun k => D.c.lab (γ.take k)
    have hcongr : ((List.range (p.length + 1)).map fun k => CompT11.layLab D.c (p.take k)) =
        vs.map some := by
      unfold vs
      rw [List.map_map]
      refine List.map_congr_left fun k hk => ?_
      have hk' : k ≤ p.length := Nat.le_of_lt_succ (List.mem_range.mp hk)
      have hwt := take_word [] p γ hwγ k hk'
      simp only [List.length_nil, zero_add] at hwt
      simp [CompT11.layLab, hwt]
    have hmapM : ((List.range (p.length + 1)).map fun k => CompT11.layLab D.c (p.take k)).mapM id =
        some vs := by
      rw [hcongr]
      clear hcongr
      induction vs with
      | nil => rfl
      | cons a l ih => simp [List.mapM_cons, ih]
    exact ⟨γ, hγ, hwγ, hplen, by simp [SCShort.armOf, hmapM, vs]⟩
  refine ⟨?_, ?_⟩
  · intro p hp hsome
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨γ, hγ, hwγ, hplen, harm_eq⟩ := arm_eq p hp hv
    let vs := (List.range (p.length + 1)).map fun k => D.c.lab (γ.take k)
    have htake_S : ∀ k, k < p.length → γ.take k ∈ D.c.S := by
      intro k hk
      have hne : γ.take k ≠ γ := by
        intro h; have := congrArg List.length h
        simp [Nat.min_eq_left (by omega : k ≤ γ.length)] at this; omega
      have hdrop := SCCutsPre.N.cut_bal_aux.prefix_dropLast_of_ne (List.take_prefix k γ) hne
      have hparS : γ.dropLast ∈ D.c.S := hcut.par_mem γ hγ (by
        intro h0; subst h0; simp at hplen; omega)
      exact SCCutsPre.N.cut_bal_aux.prefix_mem_S hcut γ.dropLast hparS (γ.take k) hdrop
    have htake_SP : ∀ k, k ≤ p.length → γ.take k ∈ D.c.S ∪ D.c.P := by
      intro k hk
      by_cases hlt : k < p.length
      · exact mem_union_left _ (htake_S k hlt)
      · have : k = γ.length := by omega
        rw [this, List.take_length]; exact hγ
    have hchain : (D.u :: vs).IsChain x.P.GS.Adj := by
      rw [List.isChain_iff_getElem]
      intro idx hidx
      have hidx' : idx < p.length + 1 := by simp [vs] at hidx; omega
      cases idx with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, vs, List.getElem_map,
          List.getElem_range, List.take_zero, hcut.root_lab]
        exact hadj
      | succ k =>
        have hk : k < p.length := by omega
        simp only [List.getElem_cons_succ, vs, List.getElem_map, List.getElem_range]
        have hmem := htake_SP (k + 1) (by omega)
        have hne : γ.take (k + 1) ≠ [] := by
          intro h0; have := congrArg List.length h0
          simp [Nat.min_eq_left (by omega : k + 1 ≤ γ.length)] at this
        have hdrop : (γ.take (k + 1)).dropLast = γ.take k := by
          rw [List.dropLast_eq_take, List.length_take, Nat.min_eq_left (by omega : k + 1 ≤ γ.length),
            Nat.add_sub_cancel, List.take_take, Nat.min_eq_left (Nat.le_succ k)]
        have ha := hcut.adj (γ.take (k + 1)) hmem hne
        rwa [hdrop] at ha
    have hnd_range : ∀ m ≤ p.length + 1, (∀ k < m, γ.take k ∈ D.c.S) →
        (D.u :: (List.range m).map fun k => D.c.lab (γ.take k)).Nodup := by
      intro m hm hS
      rw [List.nodup_cons]
      constructor
      · intro hmem
        obtain ⟨k, hk, hlab⟩ := List.mem_map.mp hmem
        exact hcut.pre_out D.u rfl _ (hS k (List.mem_range.mp hk)) hlab
      · refine List.Nodup.map_on ?_ List.nodup_range
        intro k₁ hk₁ k₂ hk₂ heq
        have h1 := List.mem_range.mp hk₁
        have h2 := List.mem_range.mp hk₂
        have htake_eq := hcut.inj (hS k₁ h1) (hS k₂ h2) heq
        have hl := congrArg List.length htake_eq
        simp [Nat.min_eq_left (by omega : k₁ ≤ γ.length),
          Nat.min_eq_left (by omega : k₂ ≤ γ.length)] at hl
        exact hl
    have hnd_pre : (D.u :: (List.range p.length).map fun k => D.c.lab (γ.take k)).Nodup :=
      hnd_range p.length (Nat.le_succ _) htake_S
    have hplen_le : p.length ≤ Fintype.card x.V := by
      have hcard := List.Nodup.length_le_card hnd_pre
      simp only [List.length_cons, List.length_map, List.length_range] at hcard
      omega
    have hsplit_vs : vs = u :: (List.range' 1 p.length).map (fun k => D.c.lab (γ.take k)) := by
      simp only [vs, List.range_eq_range', List.range'_succ, List.map_cons, List.take_zero,
        hcut.root_lab]
    have hnd0 : ([D.u] ++ [u]).Nodup := by
      have h1 := hnd_range 1 (by omega) (fun k hk => by
        have hk0 : k = 0 := by omega
        subst hk0; exact hcut.root_mem)
      simpa [List.range_succ, hcut.root_lab] using h1
    have hndT_proof : ([D.u] ++ u :: ((List.range' 1 p.length).map
        (fun k => D.c.lab (γ.take k))).dropLast).Nodup := by
      cases hp0 : p.length with
      | zero => simpa using hnd0
      | succ k =>
        have hdrop_eq : ([D.u] ++ u :: ((List.range' 1 (k + 1)).map
            (fun k => D.c.lab (γ.take k))).dropLast) =
            D.u :: (List.range (k + 1)).map (fun k => D.c.lab (γ.take k)) := by
          rw [List.singleton_append, ← List.map_dropLast]
          have hdl : (List.range' 1 (k + 1)).dropLast = List.range' 1 k := by
            refine List.ext_getElem (by simp) fun j hj _ => by simp
          rw [hdl, List.range_eq_range', List.range'_succ, List.map_cons, List.take_zero,
            hcut.root_lab]
        rw [hdrop_eq]
        exact hp0 ▸ hnd_pre
    refine ⟨D.u :: vs, harm_eq, rfl, ?_, by simp [vs], hchain, ?_, ?_⟩
    · have hne : vs ≠ [] := by simp [vs]
      rw [List.getLast?_cons_of_ne_nil hne]
      have hlast : vs.getLast? = some (D.c.lab (γ.take p.length)) := by
        simp [vs, List.range_succ]
      rw [hlast, ← hplen, List.take_length]
      simp [CompT11.layLab, hwγ] at hv ⊢
    · intro hpN
      obtain ⟨γ', hγ'S, hwγ', _⟩ := CompT11.nodes_layT_t11 D.c hpN
      have hγeq : γ = γ' := Option.some.inj (hwγ.symm.trans hwγ')
      subst hγeq
      have hnd_full : (D.u :: vs).Nodup := hnd_range (p.length + 1) le_rfl fun k hk => by
        by_cases hlt : k < p.length
        · exact htake_S k hlt
        · have : k = γ.length := by omega
          rw [this, List.take_length]; exact hγ'S
      refine ⟨hnd_full, ?_⟩
      simp only [D4.arms, hroot, ← hDu]
      rw [hsplit_vs]
      exact routes_mem false (Fintype.card x.V) [D.u] u _ (by simpa using hplen_le)
        (by simpa [hsplit_vs] using hchain) hnd0
        (fun _ => by simpa [hsplit_vs] using hnd_full) (fun h => by cases h)
    · simp only [D4.arms, hroot, ← hDu]
      rw [hsplit_vs]
      exact routes_mem true (Fintype.card x.V) [D.u] u _ (by simpa using hplen_le)
        (by simpa [hsplit_vs] using hchain) hnd0
        (fun h => by cases h) (fun _ => hndT_proof)
  · -- Injectivity of `D8.arm x D`
    intro p₁ hp₁ p₂ hp₂ heq
    obtain ⟨v₁, hv₁⟩ := Option.isSome_iff_exists.mp hp₁.2
    obtain ⟨v₂, hv₂⟩ := Option.isSome_iff_exists.mp hp₂.2
    obtain ⟨γ₁, hγ₁, hw₁, hl₁, ha₁⟩ := arm_eq p₁ hp₁.1 hv₁
    obtain ⟨γ₂, hγ₂, hw₂, hl₂, ha₂⟩ := arm_eq p₂ hp₂.1 hv₂
    simp only [D8.arm, ha₁, ha₂, Option.map_some, Option.some.injEq] at heq
    have hlist : D.u :: (List.range (p₁.length + 1)).map (fun k => D.c.lab (γ₁.take k)) =
        D.u :: (List.range (p₂.length + 1)).map (fun k => D.c.lab (γ₂.take k)) := by
      have hinj : Function.Injective (ConcreteC.vEnc (V := x.V)) := fun a b h => by
        have := congrArg (ConcreteC.vDec x.P) h
        simpa [ConcreteC.vDec_vEnc] using this
      exact List.map_injective_iff.mpr hinj heq
    have hvs := (List.cons.inj hlist).2
    have hlen_p : p₁.length = p₂.length := by
      have := congrArg List.length hvs; simp at this; exact this
    have hlab_k : ∀ k ≤ p₁.length, D.c.lab (γ₁.take k) = D.c.lab (γ₂.take k) := by
      intro k hk
      have hget := congrArg (fun l : List x.V => l[k]?) hvs
      simp only [List.getElem?_map, List.getElem?_range (by omega : k < p₁.length + 1),
        List.getElem?_range (by omega : k < p₂.length + 1), Option.map_some, Option.some.injEq] at hget
      exact hget
    have htake_eq : ∀ k ≤ p₁.length, γ₁.take k = γ₂.take k := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have hprev := ih (by omega)
        have h1 : k < γ₁.length := by omega
        have h2 : k < γ₂.length := by omega
        rw [List.take_succ_eq_append_getElem h1, List.take_succ_eq_append_getElem h2, hprev]
        have hmem1 : γ₁.take (k + 1) ∈ D.c.S ∪ D.c.P := by
          by_cases hlt : k + 1 < p₁.length
          · have hne : γ₁.take (k + 1) ≠ γ₁ := by
              intro h; have := congrArg List.length h
              simp [Nat.min_eq_left (by omega : k + 1 ≤ γ₁.length)] at this; omega
            have hdrop := SCCutsPre.N.cut_bal_aux.prefix_dropLast_of_ne (List.take_prefix (k + 1) γ₁) hne
            have hparS := hcut.par_mem γ₁ hγ₁ (by intro h0; subst h0; simp at hl₁; omega)
            exact mem_union_left _ (SCCutsPre.N.cut_bal_aux.prefix_mem_S hcut γ₁.dropLast hparS (γ₁.take (k + 1)) hdrop)
          · have : k + 1 = γ₁.length := by omega
            rw [this, List.take_length]; exact hγ₁
        have hmem2 : γ₂.take (k + 1) ∈ D.c.S ∪ D.c.P := by
          by_cases hlt : k + 1 < p₂.length
          · have hne : γ₂.take (k + 1) ≠ γ₂ := by
              intro h; have := congrArg List.length h
              simp [Nat.min_eq_left (by omega : k + 1 ≤ γ₂.length)] at this; omega
            have hdrop := SCCutsPre.N.cut_bal_aux.prefix_dropLast_of_ne (List.take_prefix (k + 1) γ₂) hne
            have hparS := hcut.par_mem γ₂ hγ₂ (by intro h0; subst h0; simp at hl₂; omega)
            exact mem_union_left _ (SCCutsPre.N.cut_bal_aux.prefix_mem_S hcut γ₂.dropLast hparS (γ₂.take (k + 1)) hdrop)
          · have : k + 1 = γ₂.length := by omega
            rw [this, List.take_length]; exact hγ₂
        rw [List.take_succ_eq_append_getElem h1, hprev] at hmem1
        rw [List.take_succ_eq_append_getElem h2] at hmem2
        have hl := hlab_k (k + 1) hk
        rw [List.take_succ_eq_append_getElem h1, hprev, List.take_succ_eq_append_getElem h2] at hl
        have hi := hcut.kids_inj (γ₂.take k) (γ₁[k]'h1) (γ₂[k]'h2) hmem1 hmem2 hl
        rw [hi]
    have hγeq : γ₁ = γ₂ := by
      have h := htake_eq p₁.length le_rfl
      have h1 : γ₁.take p₁.length = γ₁ := by rw [← hl₁, List.take_length]
      have h2 : γ₂.take p₁.length = γ₂ := by rw [hlen_p, ← hl₂, List.take_length]
      rw [h1, h2] at h
      exact h
    subst hγeq
    exact CompT11.wordOf_inj_t11 D.c [] p₁ p₂ γ₁ hw₁ hw₂

end TreeInjectivity

end CritFPTAS.CA1V2J.P7.altAgy
