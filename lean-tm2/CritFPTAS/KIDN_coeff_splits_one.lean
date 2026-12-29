import CritFPTAS.KIDDefs

/-!
# Node proof `coeff_splits_one` (`KIDN_coeff_splits_one`)

Proves `KIDNodes.coeff_splits_one` verbatim (`levels.md:244`, `stops.md:24–51`, `shortening.md:27`).
-/

noncomputable section

namespace CritFPTAS.SC.KID

open Finset MeasureTheory
open CritFPTAS.SC.Phi

private lemma sum_n16 (t : ℕ → ℂ) (p dZ4 : ℂ) {ℓ R H F : ℕ} (hℓ : ℓ ≤ R) :
    ∑ c ∈ (RowSplitKind.n16 t p ℓ R H F).terms, (RowSplitKind.n16 t p ℓ R H F).termVal dZ4 c =
      (p - t (min R (min H F))) + dZ4 := by
  unfold RowSplitKind.terms
  have hz4 : CTerm.z4 ∉ insert CTerm.static
      ((range R).image CTerm.n16A ∪ (range R).image CTerm.n16E) := by simp
  have hst : CTerm.static ∉ (range R).image CTerm.n16A ∪ (range R).image CTerm.n16E := by simp
  have hdisj : Disjoint ((range R).image CTerm.n16A) ((range R).image CTerm.n16E) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    rcases Finset.mem_image.mp hx with ⟨r₁, -, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨r₂, -, h⟩
    cases h
  rw [Finset.sum_insert hz4, Finset.sum_insert hst, Finset.sum_union hdisj]
  rw [Finset.sum_image (fun _ _ _ _ h => CTerm.n16A.inj h),
    Finset.sum_image (fun _ _ _ _ h => CTerm.n16E.inj h)]
  have hgate := SCProb.telescope_gate t p (H := H) (F := F) hℓ
  simp only [RowSplitKind.termVal]
  have hcomb :
      (∑ r ∈ range R,
        ((if ℓ ≤ r then t r - t (r + 1) else 0) - (if H ≤ r then t r - t (r + 1) else 0))) +
      (∑ r ∈ range R, -(if F ≤ r ∧ r < H then t r - t (r + 1) else 0)) =
      ∑ r ∈ range R,
        (((if ℓ ≤ r then t r - t (r + 1) else 0) - (if H ≤ r then t r - t (r + 1) else 0)) -
          (if F ≤ r ∧ r < H then t r - t (r + 1) else 0)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [hgate, ← hcomb]
  ring

private lemma sum_u2 (A : ℕ → ℂ) (dZ4 : ℂ) {ρ S ℓ N R : ℕ}
    (hρS : ρ ≤ S) (hρR : ρ ≤ R) (hℓN : min N R ≤ ℓ) (hℓR : ℓ ≤ R) :
    ∑ c ∈ (RowSplitKind.u2 A ρ S ℓ N R).terms, (RowSplitKind.u2 A ρ S ℓ N R).termVal dZ4 c =
      A ρ + dZ4 := by
  unfold RowSplitKind.terms
  have hz4 : CTerm.z4 ∉ insert CTerm.static (insert CTerm.u2lo ((Ico N R).image CTerm.u2hi)) := by
    simp
  have hst : CTerm.static ∉ insert CTerm.u2lo ((Ico N R).image CTerm.u2hi) := by simp
  have hlo : CTerm.u2lo ∉ (Ico N R).image CTerm.u2hi := by simp
  rw [Finset.sum_insert hz4, Finset.sum_insert hst, Finset.sum_insert hlo,
    Finset.sum_image (fun _ _ _ _ h => CTerm.u2hi.inj h)]
  have hsp := SCProb.telescope_split A hρS hρR hℓN hℓR
  simp only [RowSplitKind.termVal]
  conv_rhs => rw [hsp]
  ring

private lemma sum_u4 (U : ℕ → ℂ) (dZ4 : ℂ) {ρ ℓ R : ℕ} (hρ : ρ ≤ R) (hℓ : ℓ ≤ R) :
    ∑ c ∈ (RowSplitKind.u4 U ρ ℓ R).terms, (RowSplitKind.u4 U ρ ℓ R).termVal dZ4 c =
      U ρ + dZ4 := by
  unfold RowSplitKind.terms
  have hz4 : CTerm.z4 ∉ insert CTerm.static ((range R).image (CTerm.u4E 0)) := by simp
  have hst : CTerm.static ∉ (range R).image (CTerm.u4E 0) := by simp
  rw [Finset.sum_insert hz4, Finset.sum_insert hst,
    Finset.sum_image (fun _ _ _ _ h => (CTerm.u4E.inj h).2)]
  have htel := SCProb.telescope U hρ hℓ
  simp only [RowSplitKind.termVal]
  rw [htel]
  ring

private lemma rowSplit_sum_eq (k : RowSplitKind) (hk : k.Ok) (dZ4 : ℂ) :
    ∑ c ∈ k.terms, k.termVal dZ4 c = k.val + dZ4 := by
  cases k with
  | n16 t p ℓ R H F => exact sum_n16 t p dZ4 hk
  | u2 A ρ S ℓ N R => exact sum_u2 A dZ4 hk.1 hk.2.1 hk.2.2.1 hk.2.2.2
  | u4 U ρ ℓ R => exact sum_u4 U dZ4 hk.1 hk.2

/-- Route 2→3: (N16), (U2), (U4) and (Z4) at `v = 1` split every row value (`levels.md:244`, `stops.md:24–51`, `shortening.md:40`). -/
theorem coeff_splits_one_proof {V : Type} [Fintype V] [DecidableEq V] {d t : ℕ}
    (K : PhiConst2) (P : DirectedProblem V d) (w : Word d t) (X : Hid3.HidIdx3 V d)
    (L : LayerData K P w X) (hz4 : L.Z4AtOneIface) (u : Fin 3 → ℂ) :
    L.layer2 u = L.layer3 u := by
  unfold LayerData.layer2 LayerData.layer3
  refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
  unfold LayerData.layer2Integrand LayerData.layer3Integrand
  refine Finset.sum_congr rfl fun γ hγ => ?_
  congr 1
  refine Finset.prod_congr rfl fun r hr => ?_
  obtain ⟨hok, hact⟩ := hz4 u η γ hγ r hr
  rw [hact, rowSplit_sum_eq _ hok]

end CritFPTAS.SC.KID
