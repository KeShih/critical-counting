import CritFPTAS.KIDDefs

/-!
# Node proof `proj_k10_layer` (`KIDN_proj_k10_layer`)

Proves `KIDNodes.proj_k10_layer` verbatim (`projection.md` §§1–3, no `W_q`).
-/

noncomputable section

namespace CritFPTAS.SC.KID

open Finset MeasureTheory
open CritFPTAS.SC.Phi

/-- Route 1→2: continuous (K10) lifts the (W2) Gibbs expectation to `layer2` (`projection.md:163–167`). -/
theorem proj_k10_layer_proof (hK10 : K10ContStmt) {V : Type} [Fintype V] [DecidableEq V] {d t : ℕ}
    (K : PhiConst2) (P : DirectedProblem V d) (w : Word d t) (X : Hid3.HidIdx3 V d)
    (Gn : UnivGen d) (L : LayerData K P w X) (hproj : L.ProjExpandIface Gn) (u : Fin 3 → ℂ) :
    L.layer1 Gn u = L.layer2 u := by
  obtain ⟨hfac, hV, hface, hl2⟩ := hproj
  rw [hl2]
  unfold LayerData.layer1
  have hinner : ∀ σ ∈ indepSets P.G P.S, ∀ src ∈ Gn.orig,
      ∀ f ∈ (finals K.g src).filterMap id,
        L.baseFac u σ f *
          (∫ uc : V × V → ℝ, ∫ φ : V × V → ℝ,
            SCCube.k10Sum (L.rowIdx f) (L.rowY σ f)
              (fun i q e => SCCube.Bmat (L.rowV σ f) i q e uc) (fun q => Hid2.phaseVal (φ q))
            ∂Hid2.phaseLaw ∂Hid2.cubeLaw) = L.cfgVal u σ f := by
    intro σ hσ src hsrc f hf
    have hsf : some f ∈ finals K.g src := by
      simpa using (List.mem_filterMap.mp hf)
    have hk := hK10 (L.rowIdx f) (L.rowY σ f) (L.rowV σ f) (hV σ f) (hface σ f)
    unfold Hid2.phaseLaw Hid2.cubeLaw
    rw [← hk, hfac u σ src f hsrc hsf hσ]
  have hlist_sum : ∀ {α : Type} (l : List α) (g : α → Finset V → ℂ),
      (l.map fun a => ∑ σ ∈ indepSets P.G P.S, g a σ).sum =
        ∑ σ ∈ indepSets P.G P.S, (l.map fun a => g a σ).sum := by
    intro α l g
    induction l with
    | nil => simp
    | cons a l ih => simp [ih, Finset.sum_add_distrib]
  have hmul_list : ∀ {α : Type} (c : ℂ) (l : List α) (g : α → ℂ),
      c * (l.map g).sum = (l.map fun a => c * g a).sum := by
    intro α c l g
    induction l with
    | nil => simp
    | cons a l ih => simp [ih, mul_add]
  have h1 : ∑ src ∈ Gn.orig, (((finals K.g src).filterMap id).map fun f =>
        ∑ σ ∈ indepSets P.G P.S, (AH.gibbsW P σ : ℂ) * L.cfgVal u σ f).sum =
      ∑ σ ∈ indepSets P.G P.S, (AH.gibbsW P σ : ℂ) *
        ∑ src ∈ Gn.orig, (((finals K.g src).filterMap id).map fun f => L.cfgVal u σ f).sum := by
    simp_rw [hlist_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun src _ => ?_
    exact (hmul_list _ _ _).symm
  rw [h1]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  congr 1
  refine Finset.sum_congr rfl fun src hsrc => ?_
  congr 1
  exact List.map_congr_left fun f hf => (hinner σ hσ src hsrc f hf).symm

end CritFPTAS.SC.KID
