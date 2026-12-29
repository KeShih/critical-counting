import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P16K2_P3bDS_cx_Wall
import CritFPTAS.CA1V2_P16K2_P4cS_cx

/-!
# Route S. Unmarked components and the cost of compatible collections

The permanent degree-one term satisfies the intended estimate. The general
statement fails already on an uncentered binary ray, as shown separately
in scratch/ca1v2-P16S_P3bDS by StopTest.Plain.incompatible.

P3bPackingS keeps the exact zero-mark cost with disjoint time footprints,
before the exponential bound of Polymer.cost_empty_le. It has the same right
side as P3bDS after exponentiation. The proof below specializes the P1
decomposition and FineSys estimates, and reuses the logarithmic square
from P4cS_cx. The analytic estimates P3aDS, P3bPackingS and P4logS
remain hypotheses, as do the tube caps T2 and T3. For the packing
estimate it suffices to bound P3bSiteS, which charges mutually exclusive
components at a chosen time by the logarithm of one plus their total
weight after discounts. P3bPaidRestS is a stronger sufficient condition
using the time-site discount from combination.md §1 and omitting the
degree-one signatures.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K2S
open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words SCProb Predict P16 P16K P16K2
open Classical
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 4096

namespace Unmarked
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t)
    (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
    (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m)

local notation "L₀" => (plan hd Q ε h)
local notation "C₀" => (D8.placements L₀ p x w)
local notation "Ω₀" => (Comp hd Q ε h p x w)
local notation "n₀" => (P4cx.degree hd Q ε h p x w)
local notation "σ₀" => (sigC hd Q ε h p x w)
local notation "c₀" => (altCore.cperm hd ε h)
local notation "r₀" => (D0.tube hd ε h)
local notation "E₀" => (scoreE hd Q ε h p x w η a)
local notation "A₀" => (P4cx.cost hd Q ε h p x w η a v)

def mass (γ : Ω₀) : ℝ :=
  WCS hd Q ε h p x w η a u z v θ γ * c₀ ^ (σ₀ γ).card

local notation "M₀" => (mass hd Q ε h p x w η a u z v θ)

lemma mass_nonneg (γ : Ω₀) : 0 ≤ M₀ γ :=
  mul_nonneg (WCS_nonneg ..) (pow_nonneg (altCore.cperm_pos hd ε h).le _)

lemma wcs_le (γ : Ω₀) :
    WCS hd Q ε h p x w η a u z v θ γ ≤ WC hd Q ε h p x w η a u z v θ γ := by
  unfold WCS fpS WC fp dts
  rw [card_footprint', Nat.cast_add, mul_add, Real.exp_add, ← mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_comm, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le (P2cx.Sites.exp_delta hd ε h) _

lemma strip (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (hu : ∀ j, ‖u j‖ ≤ (L₀).K.ρu) (hz : ‖z‖ ≤ Real.exp (L₀).K.ν) (γ : Ω₀) :
    M₀ γ ≤ r₀ ^ n₀ γ * A₀ γ * c₀ ^ (σ₀ γ).card :=
  mul_le_mul_of_nonneg_right ((wcs_le hd Q ε h p x w η a u z v θ γ).trans
    (P4cx.WC_le hd Q ε h p x w η a v hx hw u hu z hz θ γ))
    (pow_nonneg (altCore.cperm_pos hd ε h).le _)

/-- The coefficient cost of *all* placements at this permanent time
fits into one sigPrice, including any repeated copies of the same part. -/
lemma signed_price (hx : OK (L₀).K ε p x) (hw : x.P.live w) (j : Fin x.t) :
    ∑ γ ∈ univ.filter (fun γ : Ω₀ => n₀ γ = 1 ∧ j.val ∈ σ₀ γ), A₀ γ ≤ sigPrice hd ε h := by
  let B := altNamed.stageUnit d * 2 ^ wallBits (D0.layout hd ε).g
  have hB : 0 ≤ B := by have := altNamed.stageUnit_pos d; unfold B; positivity
  refine (sum_le_card_nsmul _ _ B ?_).trans ?_
  · intro γ hγ
    obtain ⟨hg,hj⟩ := (mem_filter.mp hγ).2
    exact wall_cost hd Q ε h p x w η a v hx γ hg
      (labelled hd Q ε h p x w hx hw γ hg hj).2.1
  rw [nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (count_at hd Q ε h p x w hx hw j))
    hB).trans (row_price hd ε h)

lemma signed_at (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (hu : ∀ j, ‖u j‖ ≤ (L₀).K.ρu) (hz : ‖z‖ ≤ Real.exp (L₀).K.ν) (i : ℕ) :
    ∑ γ ∈ univ.filter (fun γ : Ω₀ => n₀ γ = 1 ∧ i ∈ σ₀ γ), M₀ γ ≤
      r₀ * sigPrice hd ε h * c₀ := by
  have hr := D0.tube_pos hd ε h
  have hc := altCore.cperm_pos hd ε h
  by_cases hi : i < x.t
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (signed_price hd Q ε h p x w η a v hx hw ⟨i,hi⟩) hr.le) hc.le)
    rw [Finset.mul_sum, Finset.sum_mul]
    refine sum_le_sum fun γ hγ => ?_
    obtain ⟨hg,hj⟩ := (mem_filter.mp hγ).2
    have hk := P4cx.degree_le hd Q ε h p x w hx hw γ
    have hp := card_pos.mpr (show (σ₀ γ).Nonempty from ⟨i,hj⟩)
    have hs : (σ₀ γ).card = 1 := by omega
    simpa only [hg,hs,pow_one] using strip hd Q ε h p x w η a u z v θ hx hw hu hz γ
  · have he : (univ.filter (fun γ : Ω₀ => n₀ γ = 1 ∧ i ∈ σ₀ γ)) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro γ hγ
      have hm := (mem_filter.mp (mem_filter.mp hγ).2.2).2
      rw [dif_neg hi] at hm
      exact hm
    have := sigPrice_pos hd ε h
    rw [he,sum_empty]
    positivity

/-- The proposed signature cap suffices for the true first-degree price. -/
theorem permanent_first (hT : T3 hd ε h) (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (hu : ∀ j, ‖u j‖ ≤ (L₀).K.ρu) (hz : ‖z‖ ≤ Real.exp (L₀).K.ν) :
    ∑ γ ∈ univ.filter (fun γ : Ω₀ => n₀ γ = 1 ∧ (σ₀ γ).Nonempty), M₀ γ ≤
      (D0.tolerance hd ε h).χ * E₀ / 8 := by
  have hE := scoreB26_ge (D6.Grid L₀ p x) x.P (D6.hidden x L₀ p)
    (pay hd Q ε h p x (altAgy.euStatic hd Q ε h p x))
    (fun w _ _ a => altAgy.euStatic_nonneg hd Q ε h p x w a _) (P16.obstacle_ge hd ε) w η a
  have hN : ((permBare x.P w).card : ℝ) ≤ cPiB25 d * E₀ :=
    (target_pi_count_rObs (by omega) x.P w (x.P.sdl_bareLive_of_live w hw)).2.2 _ hE
  let f := fun i => ∑ γ ∈ univ.filter (fun γ : Ω₀ => n₀ γ = 1 ∧ i ∈ σ₀ γ), M₀ γ
  have hb : ∑ i ∈ permBare x.P w, f i ≤ (D0.tolerance hd ε h).χ * E₀ / 8 := by
    refine le_trans (sum_le_sum fun i _ => signed_at hd Q ε h p x w η a u z v θ hx hw hu hz i) ?_
    rw [sum_const,nsmul_eq_mul]
    exact P16K2Skeptic.sigSites_le hd ε h hT hN
  refine le_trans ?_ hb
  dsimp only [f]
  simp_rw [sum_filter]
  rw [sum_comm (s := permBare x.P w)]
  refine sum_le_sum fun γ _ => ?_
  have hnn (i : ℕ) (_ : i ∈ permBare x.P w) :
      0 ≤ if n₀ γ = 1 ∧ i ∈ σ₀ γ then M₀ γ else 0 :=
    ite_nonneg (mass_nonneg ..) le_rfl
  split
  · next hem =>
      obtain ⟨hg,i,hi⟩ := hem
      have hh := single_le_sum hnn (mem_filter.mp hi).1
      rwa [if_pos (And.intro hg hi)] at hh
  · exact sum_nonneg hnn

end Unmarked


namespace Packing
section
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
local notation "Γ₀" => (Comp hd Q ε h p x w)

/-- The component decomposition from P1 separates the time footprints. -/
def separated (D : Witness.Sig (permBare x.P w)) (k : Copies.Key d x.t) :=
  (clsC hd Q ε h p x w D k).filter fun ρ =>
    ∀ γ ∈ ρ, ∀ β ∈ ρ, γ ≠ β → Disjoint (fp hd Q ε h p x w γ.1) (fp hd Q ε h p x w β.1)

lemma sep_of_mem (D : Witness.Sig (permBare x.P w)) (k : Copies.Key d x.t)
    (ρ : Finset Γ₀) (hρ : ρ ∈ separated hd Q ε h p x w D k) :
    ∀ γ ∈ ρ, ∀ β ∈ ρ, γ ≠ β → Disjoint (fp hd Q ε h p x w γ.1) (fp hd Q ε h p x w β.1) :=
  (mem_filter.mp hρ).2

def zeroCost (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
    (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m) (c : ℝ) : ℝ :=
  altNamed.Polymer.cost (fun q : Γ₀ × Finset (Fin x.t) => q.2)
    (fun q => if singlesC hd Q ε h p x w q.1 ⊆ q.2 ∧ q.2 ⊆ marksC hd Q ε h p x w q.1 then
      WCS hd Q ε h p x w η a u z v θ q.1 * c ^ (sigC hd Q ε h p x w q.1).card else 0)
    (fun q q' => decide (Disjoint (fp hd Q ε h p x w q.1.1) (fp hd Q ε h p x w q'.1.1))) ∅
end

def Splits : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
  OK (plan hd Q ε h).K ε p x → (plan hd Q ε h).block.g < x.t → x.t < x.P.S.card →
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ (a : D7.Cover (plan hd Q ε h) p x) (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m)
    (D : Witness.Sig (permBare x.P w)) (k : Copies.Key d x.t),
  ∃ dec : Fin (D8.placements (plan hd Q ε h) p x w).length → Finset (Comp hd Q ε h p x w),
    Set.InjOn dec ↑(reqIdx hd Q ε h p x w D k) ∧
    ∀ i ∈ reqIdx hd Q ε h p x w D k, dec i ∈ separated hd Q ε h p x w D k ∧
      ‖Fibre.raw hd Q ε h p x w η a u z v θ i‖ ≤
        ∏ γ ∈ dec i, ‖Fibre.raw hd Q ε h p x w η a u z v θ γ.1‖ ∧
      (fp hd Q ε h p x w i).card ≤ ∑ γ ∈ dec i, (fp hd Q ε h p x w γ.1).card ∧
      (dts hd Q ε h p x w i).card ≤ ∑ γ ∈ dec i, (dts hd Q ε h p x w γ.1).card

open P1 P22.K.A22 in
theorem splits : Splits := by
  have hWS : P1.WallSplit := SplitCX.wallSplit_of_delete (CX.deleteWall_of_wallOnly
    (CX.wallOnly_of_path (CX.wallPath_of_script CX.wallMoves CX.wallGroup)))
  intro d m hd Q ε h p x hx ht hn w hw hm η hη a u z v θ D k
  choose F hF using hWS hd Q ε h p x hx ht hn w hw hm
  refine ⟨dec hd Q ε h p x w hx hw θ F, ?_, fun i hi => ?_⟩
  · intro i hi i' hi' he
    have hp := (mem_filter.mp (Finset.mem_coe.mp hi)).2.2.2
    have hp' := (mem_filter.mp (Finset.mem_coe.mp hi')).2.2.2
    exact dec_inj hd Q ε h p x w hx hw θ hF hp hp' he
  · obtain ⟨_, hk, hs, hpure⟩ := mem_filter.mp hi
    obtain ⟨hc1, hc2⟩ := dec_cards hd Q ε h p x w hx hw θ hF i hpure
    refine ⟨mem_filter.mpr ⟨dec_mem_clsC hd Q ε h p x w hx hw θ hF i hpure D k hk hs,?_⟩,
      dec_weight hd Q ε h p x w hx hw θ hF i hpure η a u z v, hc1, hc2⟩
    intro γ hγ β hβ hne
    exact comps_disjoint (dec_comp hd Q ε h p x w hx hw θ hF i hpure γ hγ)
      (dec_comp hd Q ε h p x w hx hw θ hF i hpure β hβ)
      (dec_fpne hd Q ε h p x w hx hw θ hF i hpure γ hγ β hβ hne)

section Assembly
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
  (x : Instc d)

theorem dom (hx : OK (plan hd Q ε h).K ε p x)
    (ht : (plan hd Q ε h).block.g < x.t) (hn : x.t < x.P.S.card)
    {w : Word d x.t} (hw : x.P.live w) (hm : maskBare x.P x.n x.T w ≠ 0)
    {η : D6.Sample (plan hd Q ε h) p x} (hη : η.1 ∈ indepSets x.P.G x.P.S)
    (a : D7.Cover (plan hd Q ε h) p x) (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m)
    (D : Witness.Sig (permBare x.P w)) (k : Copies.Key d x.t) :
    Connected.cost (optionalS hd Q ε h p x w η a u z v θ)
        (restrictS hd Q ε h p x w η a u z v θ D k) (δK hd ε h) ≤
      ∑ ρ ∈ separated hd Q ε h p x w D k, ∏ γ ∈ ρ, WCS hd Q ε h p x w η a u z v θ γ := by
  have hZ := optionalS_empty hd Q ε h p x w η a u z v θ hx hw
  have hA : altCore.CondForm (reqIdx hd Q ε h p x w D k) (fpS hd Q ε h p x w)
      (Fibre.raw hd Q ε h p x w η a u z v θ)
      (fun _ => optionalS hd Q ε h p x w η a u z v θ)
      (restrictS hd Q ε h p x w η a u z v θ D k) := fun S =>
    p1aS_proof_cx hd Q ε h p x hx ht hn w hw hm η hη a u z v θ D k S
  obtain ⟨dec, hinj, hdec⟩ := splits hd Q ε h p x hx ht hn w hw hm η hη a u z v θ D k
  refine (cost_le_condCost hZ hA (δK hd ε h)).trans ((sum_le_sum fun i hi => ?_).trans
    (sum_le_of_injOn hinj (fun i hi => (hdec i hi).1)
      (fun ρ _ => prod_nonneg fun γ _ => WCS_nonneg hd Q ε h p x w η a u z v θ γ)))
  obtain ⟨-, hr, hf, hdt⟩ := hdec i hi
  rw [altOpusPI.Decomp.cost_self _ hZ, mul_one]
  have hcard : (fpS hd Q ε h p x w i).card ≤
      ∑ γ ∈ dec i, (fpS hd Q ε h p x w γ.1).card := by
    unfold fpS
    simp only [card_footprint']
    rw [sum_add_distrib]
    exact Nat.add_le_add hf hdt
  unfold WCS
  rw [prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum]
  have hP1 : 0 ≤ ∏ γ ∈ dec i, ‖Fibre.raw hd Q ε h p x w η a u z v θ γ.1‖ :=
    prod_nonneg fun γ _ => norm_nonneg _
  refine mul_le_mul hr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (δK_pos hd ε h).le))
    (Real.exp_pos _).le hP1
  exact_mod_cast hcard

/-- **The concrete component system on `Site'`**, given its `dom`. -/
def system {w : Word d x.t} {η : D6.Sample (plan hd Q ε h) p x}
    {a : D7.Cover (plan hd Q ε h) p x} {u : U3} {z v : ℂ} {θ : Fin x.t → Fin m}
    (hdom : ∀ D k, Connected.cost (optionalS hd Q ε h p x w η a u z v θ)
        (restrictS hd Q ε h p x w η a u z v θ D k) (δK hd ε h) ≤
      ∑ ρ ∈ separated hd Q ε h p x w D k, ∏ γ ∈ ρ, WCS hd Q ε h p x w η a u z v θ γ) :
    FineS hd Q ε h p x w η a u z v θ (δK hd ε h) where
  Γ := Comp hd Q ε h p x w
  marks := marksC hd Q ε h p x w
  singles := singlesC hd Q ε h p x w
  sig := sigC hd Q ε h p x w
  W := WCS hd Q ε h p x w η a u z v θ
  W_nonneg := WCS_nonneg hd Q ε h p x w η a u z v θ
  singles_sub := by
    intro γ j hj
    simp only [singlesC, marksC, mem_filter, mem_univ, true_and] at hj ⊢
    intro he
    rw [he] at hj
    simp at hj
  cls := separated hd Q ε h p x w
  cls_sep := fun _ _ _ hρ γ hγ γ' hγ' hne => (mem_filter.mp (mem_filter.mp hρ).1).2.1 γ hγ γ' hγ' hne
  cls_sig := fun _ _ _ hρ => (mem_filter.mp (mem_filter.mp hρ).1).2.2.1
  cls_allows := fun _ _ _ hρ => (mem_filter.mp (mem_filter.mp hρ).1).2.2.2.2
  cls_key := fun _ _ _ _ hρ hρ' =>
    (mem_filter.mp (mem_filter.mp hρ).1).2.2.2.1.trans (mem_filter.mp (mem_filter.mp hρ').1).2.2.2.1.symm
  dom := hdom


end Assembly
end Packing

/-- Proposed replacement. Use the sum over mutually compatible collections
at the empty marked set, including the empty collection. -/
def P3bPackingS : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
  T2 hd ε h → T3 hd ε h →
  OK (plan hd Q ε h).K ε p x → (plan hd Q ε h).block.g < x.t → x.t < x.P.S.card →
  ∀ u : U3, u ≠ 0 → (∀ j, ‖u j‖ ≤ (plan hd Q ε h).K.ρu) →
  ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (plan hd Q ε h).K.ν →
  ∀ v ∈ InterpLog.tube (plan hd Q ε h).K.rv,
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ (a : D7.Cover (plan hd Q ε h) p x) (θ : Fin x.t → Fin m),
    Packing.zeroCost hd Q ε h p x w η a u z v θ (altCore.cperm hd ε h) ≤
      Real.exp ((D0.tolerance hd ε h).χ * scoreE hd Q ε h p x w η a / 4 + Real.log (D0.base0 hd ε h))

namespace Packing

section System
variable {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ}
  {P : DirectedProblem V d} {w : Word d t}
  {ι : Type} [Fintype ι] [DecidableEq ι] {Z : Finset ι → ℂ}
  {R : Witness.Sig (permBare P w) → Copies.Key d t → Finset ι → ℂ} {δ : ℝ}
  (S : altCore.FineSys P w Z R δ)

  (F : S.Γ → Finset (Fin (t+1)))
  (hsep : ∀ D k, ∀ ρ ∈ S.cls D k, ∀ γ ∈ ρ, ∀ β ∈ ρ, γ ≠ β → Disjoint (F γ) (F β))

def ok (q q' : S.Poly) : Bool := decide (Disjoint (F q.1) (F q'.1))

include hsep

/- As in FineSys.sigma_le_cost and FineSys.classes_le_cost, using the
extra footprint condition for the image of each actual decomposition. -/
theorem sigma_le_cost {c : ℝ} (hc : 0 ≤ c) (J : Finset (Fin t))
    (D : Witness.Sig (permBare P w)) (X : Finset (Σ _ : Copies.Key d t, Finset S.Γ))
    (hX : ∀ y ∈ X, y.2 ∈ S.cls D y.1 ∧ Copies.Allows P w y.1 J) :
    ∑ y ∈ X, ∏ γ ∈ y.2, S.pwt c (γ, J ∩ S.marks γ) ≤
      altNamed.Polymer.cost S.pmk (S.pwt c) (ok S F) J := by
  rw [sum_congr rfl fun y _ => (S.prod_img c J y.2).symm]
  have hinj : Set.InjOn (fun y : (Σ _ : Copies.Key d t, Finset S.Γ) => S.img J y.2) X := by
    rintro ⟨k, ρ⟩ hy ⟨k', ρ'⟩ hy' he
    have hρ : ρ = ρ' := by
      have h1 := congrArg (fun C => C.image Prod.fst) he
      simp only [altCore.FineSys.img_fst] at h1
      exact h1
    subst hρ
    have hk := S.cls_key D k k' ρ (hX _ hy).1 (hX _ hy').1
    subst hk
    rfl
  rw [← sum_image (f := fun C => ∏ q ∈ C, S.pwt c q) hinj]
  unfold altNamed.Polymer.cost
  refine sum_le_sum_of_subset_of_nonneg ?_
    (fun C _ _ => prod_nonneg fun q _ => S.pwt_nonneg hc q)
  intro C hC
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hC
  have hm := (mem_filter.mp (S.img_mem_configs (hX y hy).1 (hX y hy).2)).2
  refine mem_filter.mpr ⟨mem_univ _,?_,hm.2⟩
  intro q hq r hr hne
  refine ⟨?_,(hm.1 q hq r hr hne).2⟩
  obtain ⟨γ,hγ,rfl⟩ := mem_image.mp hq
  obtain ⟨β,hβ,rfl⟩ := mem_image.mp hr
  exact decide_eq_true (hsep _ _ _ (hX y hy).1 γ hγ β hβ (fun he => hne (by rw [he])))

set_option linter.constructorNameAsVariable false in
open Classical in
/-- **The class sums of one signature are dominated by the derived polymer cost**, for any
finite set of keys. -/
theorem classes_le_cost {B r : ℝ} (hB : 0 < B) (hr : 0 < r) (K : Finset (Copies.Key d t))
    (J : Finset (Fin t)) (D : Witness.Sig (permBare P w)) :
    B * ∑ k ∈ K, (if Copies.Allows P w k J then
        Connected.cost Z (R D k) δ / Witness.wt (permBare P w) B r D else 0) ≤
      altNamed.Polymer.cost S.pmk (S.pwt (B * r)⁻¹) (ok S F) J := by
  have hc : 0 ≤ (B * r)⁻¹ := (inv_pos.mpr (mul_pos hB hr)).le
  have hW := Witness.price (permBare P w) hB hr D
  have step : B * ∑ k ∈ K, (if Copies.Allows P w k J then
        Connected.cost Z (R D k) δ / Witness.wt (permBare P w) B r D else 0) ≤
      ∑ k ∈ K, if Copies.Allows P w k J then
        ∑ ρ ∈ S.cls D k, ∏ γ ∈ ρ, S.pwt (B * r)⁻¹ (γ, J ∩ S.marks γ) else 0 := by
    rw [Finset.mul_sum]
    refine sum_le_sum fun k _ => ?_
    by_cases hA : Copies.Allows P w k J
    · rw [if_pos hA, if_pos hA]
      calc B * (Connected.cost Z (R D k) δ / Witness.wt (permBare P w) B r D)
          ≤ B * ((∑ ρ ∈ S.cls D k, ∏ γ ∈ ρ, S.W γ) / Witness.wt (permBare P w) B r D) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (S.dom D k) hW.le) hB.le
        _ = ∑ ρ ∈ S.cls D k, ∏ γ ∈ ρ, S.pwt (B * r)⁻¹ (γ, J ∩ S.marks γ) := by
            rw [Finset.sum_div, Finset.mul_sum]
            exact sum_congr rfl fun ρ hρ => S.term_eq hB hr hρ hA
    · rw [if_neg hA, if_neg hA, mul_zero]
  refine step.trans ?_
  rw [← sum_filter, sum_sigma']
  exact sigma_le_cost S F hsep hc J D _ fun y hy =>
    ⟨(mem_sigma.mp hy).2, (mem_filter.mp (mem_sigma.mp hy).1).2⟩


theorem mass_le {B r : ℝ} (hB : 0 < B) (hr : 0 < r) (K : Finset (Copies.Key d t))
    (D : Witness.Sig (permBare P w)) (b : Copies.Key d t → ℂ) {E : ℝ}
    (hsb : ∀ k ∈ K, ‖b k‖ ≤ Real.exp E *
      (Connected.cost Z (R D k) δ / Witness.wt (permBare P w) B r D))
    (J : Finset (Fin t)) :
    Copies.mass P w K b J ≤ Real.exp E / B *
      altNamed.Polymer.cost S.pmk (S.pwt (B * r)⁻¹) (ok S F) J := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (classes_le_cost S F hsep hB hr K J D) (by positivity : 0 ≤ Real.exp E / B))
  rw [← mul_assoc, div_mul_cancel₀ _ hB.ne', Finset.mul_sum]
  refine sum_le_sum fun k hk => ?_
  unfold Copies.contribution
  split_ifs
  · exact hsb k hk
  · rw [mul_zero]

theorem paired_le (hd : 2 ≤ d) (Q : Quadrature d m)
    {B r : ℝ} (hB : 0 < B) (hr : 0 < r) (K : Finset (Copies.Key d t))
    (D : Witness.Sig (permBare P w)) (b : Copies.Key d t → ℂ) {E l loss : ℝ}
    (hsb : ∀ k ∈ K, ‖b k‖ ≤ Real.exp E *
      (Connected.cost Z (R D k) δ / Witness.wt (permBare P w) B r D))
    (hR5 : Real.exp E / B * altNamed.Polymer.cost S.pmk (S.pwt (B * r)⁻¹) (ok S F) ∅ ≤
        Real.exp (l + loss / 2))
    (hsq : ∑ j, Real.log (1 + S.markedAt (B * r)⁻¹ j ^ 2) ≤ loss) :
    Copies.paired P Q w K b ≤ Real.exp (2 * l + 2 * loss) := by
  let c := (B * r)⁻¹
  let f := altNamed.Polymer.cost S.pmk (S.pwt c) (ok S F)
  let q := altNamed.Polymer.charge S.pmk (S.pwt c)
  have hw := S.pwt_nonneg (show 0 ≤ c by unfold c; positivity)
  have hf : ∀ J, 0 ≤ f J := altNamed.Polymer.cost_nonneg hw
  have hq : ∀ j A, 0 ≤ q j A := altNamed.Polymer.charge_nonneg hw
  have hp : Copies.Peel f q := altNamed.Polymer.cost_peel hw
  have hs : Copies.totalSq f univ ≤ f ∅ ^ 2 * Real.exp loss := by
    refine (LogPeel.total f q hf hq hp _).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sq_nonneg _))
    simp_rw [q, altNamed.Polymer.charge_weight, S.markedAt_eq]
    exact hsq
  have hv : Real.exp E / B * f ∅ ≤ Real.exp (l + loss / 2) := hR5
  calc
    _ ≤ ∑ J ∈ (univ : Finset (Fin t)).powerset, Copies.mass P w K b J ^ 2 :=
      Copies.square_mass P w K b Q hd
    _ ≤ (Real.exp E / B) ^ 2 * Copies.totalSq f univ := by
      rw [Copies.totalSq, Finset.mul_sum]
      refine sum_le_sum fun J _ => ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (sum_nonneg fun k _ => Copies.c_nonneg P w b J k)
        (mass_le S F hsep hB hr K D b hsb J) 2
    _ ≤ (Real.exp E / B) ^ 2 * (f ∅ ^ 2 * Real.exp loss) :=
      mul_le_mul_of_nonneg_left hs (sq_nonneg _)
    _ ≤ Real.exp (l + loss / 2) ^ 2 * Real.exp loss := by
      rw [← mul_assoc, ← mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (mul_nonneg (by positivity) (hf _)) hv 2) (Real.exp_pos _).le
    _ = _ := by rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring


end System
end Packing


namespace Packing
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
  (x : Instc d)

theorem exponent_le (h3 : P3aDS) (hT2 : T2 hd ε h) (hT3 : T3 hd ε h)
    (hx : OK (plan hd Q ε h).K ε p x) (ht : (plan hd Q ε h).block.g < x.t)
    (hn : x.t < x.P.S.card) (hex : ∃ w : Word d x.t, x.P.live w ∧ maskBare x.P x.n x.T w ≠ 0)
    {u : U3} (hu : u ≠ 0) (hu' : ∀ j, ‖u j‖ ≤ (plan hd Q ε h).K.ρu)
    {z : ℂ} (hz : z ≠ 0) (hz' : ‖z‖ ≤ Real.exp (plan hd Q ε h).K.ν)
    {v : ℂ} (hv : v ∈ InterpLog.tube (plan hd Q ε h).K.rv) :
    ∃ r : Input hd Q ε h p x,
    ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
    ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
    ∀ (a : D7.Cover (plan hd Q ε h) p x) (θ : Fin x.t → Fin m),
      Connected.exponent (optionalS hd Q ε h p x w η a u z v θ) (δK hd ε h) ≤
        linear (play hd Q ε h p x (altAgy.euStatic hd Q ε h p x) r
            (Score.view hd Q ε h p x η) a u z v) w +
          (D0.tolerance hd ε h).χ * scoreE hd Q ε h p x w η a / 4 := by
  obtain ⟨G, hb, hl⟩ := h3 hd Q ε h p x hT2 hT3 hx ht hn hex u hu hu' z hz hz' v hv
  let r : Input hd Q ε h p x := fun q a _ _ _ => hedge (P16K.P3.condPot x.t (G q a))
  refine ⟨r, fun w hw hm η hη a θ => ?_⟩
  have hg : Good x w := ⟨x.P.sdl_bareLive_of_live w hw, hm⟩
  have hb' : ∀ b, Good x b →
      variation (r (Score.view hd Q ε h p x η) a u z v) b ≤
        allowance hd Q ε h p x (altAgy.euStatic hd Q ε h p x) (Score.view hd Q ε h p x η) a b :=
    fun b hgb => (changes_bound _ hd b).trans (hb η hη a b hgb)
  have hlin := P16K.P3.linear_play_eq hd Q ε h p x (altAgy.euStatic hd Q ε h p x) r
    (Score.view hd Q ε h p x η) a u z v hb' w hg
  have he : G (Score.view hd Q ε h p x η) a ((wordToList w).map rawSlot) =
      linear (r (Score.view hd Q ε h p x η) a u z v) w +
        P16K.P3.ext (G (Score.view hd Q ε h p x η) a) x.t [] :=
    P16K.P3.linear_hedge_condPot hd (G (Score.view hd Q ε h p x η) a) w
  have h1 := hl w hw hm η hη a θ
  rw [hlin]
  linarith only [h1,he]

end Packing

private lemma pack_budget {B E l M L : ℝ} (hB : 0 < B) (he : E ≤ l + L / 4)
    (hm : M ≤ Real.exp (L / 4 + Real.log B)) :
    Real.exp E / B * M ≤ Real.exp (l + L / 2) := by
  refine (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ Real.exp E / B)).trans ?_
  rw [div_mul_eq_mul_div, ← Real.exp_add, div_le_iff₀ hB]
  have step (y : ℝ) : Real.exp y * B = Real.exp (y + Real.log B) := by
    rw [Real.exp_add, Real.exp_log hB]
  rw [step, Real.exp_le_exp]
  linarith only [he]

section
attribute [local irreducible] D0.tube D0.variation D0.envelope D0.base0 D0.tolerance altNamed.Polymer.cost
set_option maxHeartbeats 1600000 in
/-- Route S with the zero-mark packing estimate and the logarithmic priority estimate. -/
theorem kbdGoal_of_packing_cx
    (hT2 : ∀ {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε), T2 hd ε h)
    (hT3 : ∀ {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε), T3 hd ε h)
    (h3a : P3aDS) (h3b : P3bPackingS) (h4 : P4logS) : P16.KbdGoal := by
  intro d m hd Q ε h p x hx
  change KBDBody hd x.P Q (make hd Q ε h p x).kit.model.base.phiAt
    (plan hd Q ε h).K.ρu (plan hd Q ε h).K.ν (plan hd Q ε h).K.rv (plan hd Q ε h).K.CB x.n x.T
  by_cases ht : x.t ≤ (plan hd Q ε h).block.g
  · exact Short.kbd_short hd Q ε h p x hx ht
  by_cases hn : x.P.S.card ≤ x.t
  · exact kbd_long hd Q ε h p x hx hn
  by_cases hm : ∃ w : Word d x.t, x.P.live w ∧ maskBare x.P x.n x.T w ≠ 0
  · intro u hu z hz v hv
    by_cases hz' : z = 0
    · subst z
      exact zero_cost_bound hd Q ε h p x hx u hv
    by_cases hu' : u = 0
    · subst u
      exact zero_input_bound hd Q ε h p x hx z hv
    have h2 := hT2 hd ε h
    have h3 := hT3 hd ε h
    obtain ⟨r, hr⟩ := Packing.exponent_le hd Q ε h p x h3a h2 h3 hx
      (lt_of_not_ge ht) (lt_of_not_ge hn) hm hu' hu hz' hz hv
    let f := altAgy.euStatic hd Q ε h p x
    have hf := altAgy.euStatic_nonneg hd Q ε h p x
    have hp := altAgy.euStatic_paid hd Q ε h p x (by omega)
    apply altAgyR2.square_of_live_charge_indep hd Q ε h p x hx
      (data hd Q ε h p x f r hf hp) hu hz hv
    intro w η a hw hmask
    refine ⟨variation_paid hd Q ε h p x f r hf hp u z v w ⟨hw, hmask⟩ η a, fun hl hη θ D => ?_⟩
    have hdom := Packing.dom hd Q ε h p x hx
      (lt_of_not_ge ht) (lt_of_not_ge hn) hl hmask hη a u z v θ
    let S := Packing.system hd Q ε h p x hdom
    have hB := zero_lt_one.trans_le (D0.base0_ge hd ε h)
    have hρ := (D0.tolerance_pos hd ε h).2.2.2.2.1
    rw [mul_assoc 2 (D0.tolerance hd ε h).χ]
    refine le_trans ?_ (le_mul_of_one_le_left (Real.exp_pos _).le (by norm_num))
    refine Packing.paired_le S (fun γ => fp hd Q ε h p x w γ.1)
      (Packing.sep_of_mem hd Q ε h p x w) hd Q hB hρ (Copies.names hd Q ε h p x w) D
      (Copies.normalized hd Q ε h p x w η a u z v θ D)
      (l := linear (play hd Q ε h p x f r (Score.view hd Q ε h p x η) a u z v) w)
      (loss := (D0.tolerance hd ε h).χ * scoreE hd Q ε h p x w η a)
      (E := Connected.exponent (optionalS hd Q ε h p x w η a u z v θ) (δK hd ε h))
      (fun k _ => signedS_bound hd Q ε h p x w η a u z v θ hx hl (δK_pos hd ε h) D k)
      ?_ ?_
    · have hop := hr w hl hmask η hη a θ
      have hem := h3b hd Q ε h p x h2 h3 hx (lt_of_not_ge ht) (lt_of_not_ge hn)
        u hu' hu z hz' hz v hv w hl hmask η hη a θ
      have hbnd := pack_budget (B := D0.base0 hd ε h)
        (E := Connected.exponent (optionalS hd Q ε h p x w η a u z v θ) (δK hd ε h))
        (l := linear (play hd Q ε h p x f r (Score.view hd Q ε h p x η) a u z v) w)
        (L := (D0.tolerance hd ε h).χ * scoreE hd Q ε h p x w η a)
        (M := Packing.zeroCost hd Q ε h p x w η a u z v θ (altCore.cperm hd ε h))
        hB hop hem
      exact hbnd
    have hsq := h4 hd Q ε h p x h2 h3 hx (lt_of_not_ge ht) (lt_of_not_ge hn)
      u hu' hu z hz' hz v hv w hl hmask η hη a θ
    refine hsq.trans (mul_le_mul_of_nonneg_right ?_ (P4R.scoreE_nonneg hd Q ε h p x w η a))
    exact altAgyR2.constR2_of_tube hd ε h Q (altAgyR2.G_R2 hd ε) h2
      (C := altOpusPI.C_PI hd ε h)
  · exact kbd_zero_mask hd Q ε h p x hx fun w hw => by_contra fun he => hm ⟨w, hw, he⟩


/-- The new hypothesis is a consequence of the frozen bound. Passing through
cost_empty_le discards the mutual exclusions and linearizes large weights. -/
theorem p3bPackingS_of_p3bDS (h3b : P3bDS) : P3bPackingS := by
  intro d m hd Q ε h p x h2 h3 hx ht hn u hu hu' z hz hz' v hv w hw hm η hη a θ
  have hbnd := h3b hd Q ε h p x h2 h3 hx ht hn u hu hu' z hz hz' v hv w hw hm η hη a θ
  refine le_trans ?_ (Real.exp_le_exp.mpr hbnd)
  unfold Packing.zeroCost
  refine (altNamed.Polymer.cost_empty_le (mk := fun q : Comp hd Q ε h p x w × Finset (Fin x.t) => q.2)
    (wt := fun q => if singlesC hd Q ε h p x w q.1 ⊆ q.2 ∧ q.2 ⊆ marksC hd Q ε h p x w q.1 then
      WCS hd Q ε h p x w η a u z v θ q.1 * altCore.cperm hd ε h ^ (sigC hd Q ε h p x w q.1).card
      else 0)
    (fun q => ite_nonneg (Unmarked.mass_nonneg hd Q ε h p x w η a u z v θ q.1) le_rfl)).trans_eq
      (congrArg Real.exp ?_)
  rw [sum_filter, Fintype.sum_prod_type, unmarkedCS]
  refine sum_congr rfl fun γ _ => ?_
  rw [sum_eq_single (∅ : Finset (Fin x.t))]
  · simp
  · intro A _ hA
    simp [hA]
  · simp

end

/-- With the remaining frozen pieces, only P3bDS needs replacing in this implication. -/
theorem kbdGoal_of_p3bPackingS_cx
    (hT2 : ∀ {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε), T2 hd ε h)
    (hT3 : ∀ {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε), T3 hd ε h)
    (h3a : P3aDS) (h3b : P3bPackingS) (h4 : P4cS) : P16.KbdGoal :=
  kbdGoal_of_packing_cx hT2 hT3 h3a h3b (p4logS_of_p4cS h4)



namespace Packing
open altNamed.Polymer

section Anchors
variable {α ι J : Type} [DecidableEq ι] [Fintype ι] [DecidableEq J]
    [Fintype α] [DecidableEq α]

omit [Fintype ι] in
/-- If each polymer carries a single site, the charge at j comes only
from A = ∅ in the peeling step. -/
private theorem singleton_le (b : α → ι) (wt : α → ℝ) (hw : ∀ q, 0 ≤ wt q)
    (compat : α → α → Bool) (T : Finset ι) :
    cost (fun q => {b q}) wt compat T ≤
      ∏ j ∈ T, ∑ q ∈ univ.filter (fun q => b q = j), wt q := by
  let names := fun q => ({b q} : Finset ι)
  induction T using Finset.induction_on with
  | empty =>
    simpa [names] using cost_empty_le (mk := names) (compat := compat) hw
  | @insert j T hj ih =>
    refine (cost_peel (mk := names) (compat := compat) hw j T hj).trans ?_
    rw [sum_eq_single (∅ : Finset ι), prod_insert hj]
    · have hc : altNamed.Polymer.charge names wt j ∅ =
          ∑ q ∈ univ.filter (fun q => b q = j), wt q := by
        simp [altNamed.Polymer.charge,names]
      rw [sdiff_empty, hc]
      exact mul_le_mul_of_nonneg_left ih (sum_nonneg fun q _ => hw q)
    · intro A _ hn
      have he : univ.filter (fun q => names q = insert j A ∧ j ∉ A) = ∅ := by
        refine eq_empty_of_forall_notMem fun q hq => ?_
        obtain ⟨heq,hjA⟩ := (mem_filter.mp hq).2
        have hb : b q = j := by
          have : j ∈ names q := by rw [heq]; exact mem_insert_self j A
          exact (mem_singleton.mp this).symm
        apply hn
        have h := congrArg (fun S : Finset ι => S.erase j) heq
        simpa [names,hb,erase_insert hjA,eq_comm] using h
      rw [altNamed.Polymer.charge,he,sum_empty,zero_mul]
    · simp

/-- Give each polymer one site of its time footprint. A packing visits
each chosen site at most once. Grouping by the set of visited sites
keeps the sum over alternatives at a site inside a single factor. -/
theorem cost_by_site (mk : α → Finset J) (wt : α → ℝ) (hw : ∀ q, 0 ≤ wt q)
    (F : α → Finset ι) (b : α → ι) (hb : ∀ q, b q ∈ F q) :
    cost mk wt (fun q r => decide (Disjoint (F q) (F r))) ∅ ≤
      ∏ j, (1 + ∑ q ∈ univ.filter (fun q => b q = j), if mk q = ∅ then wt q else 0) := by
  let compat := fun q r => decide (Disjoint (F q) (F r))
  let names := fun q => ({b q} : Finset ι)
  let w := fun q => if mk q = ∅ then wt q else 0
  have hw' (q : α) : 0 ≤ w q := ite_nonneg (hw q) le_rfl
  have hmap : ∀ S ∈ configs mk compat ∅, S.biUnion names ∈ (univ : Finset ι).powerset :=
    fun _ _ => mem_powerset.mpr (subset_univ _)
  rw [cost, ← sum_fiberwise_of_maps_to (g := fun S => S.biUnion names) hmap, prod_one_add]
  refine sum_le_sum fun T _ => le_trans ?_ (singleton_le b w hw' compat T)
  have he (S : Finset α) (hS : S ∈ configs mk compat ∅) (q : α) (hq : q ∈ S) :
      wt q = w q := by
    have hm := subset_biUnion_of_mem mk hq
    rw [(mem_filter.mp hS).2.2] at hm
    exact (if_pos (subset_empty.mp hm)).symm
  refine le_trans (b := ∑ S ∈ (configs mk compat ∅).filter
    (fun S => S.biUnion names = T), ∏ q ∈ S, w q) ?_ ?_
  · exact le_of_eq (sum_congr rfl fun S hS => prod_congr rfl (he S (mem_filter.mp hS).1))
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => prod_nonneg fun q _ => hw' q)
  intro S hS
  obtain ⟨hs,ht⟩ := mem_filter.mp hS
  refine mem_filter.mpr ⟨mem_univ _,?_,ht⟩
  intro q hq r hr hne
  have hd := ((mem_filter.mp hs).2.1 q hq r hr hne).1
  exact ⟨hd, Disjoint.mono (singleton_subset_iff.mpr (hb q)) (singleton_subset_iff.mpr (hb r))
    (of_decide_eq_true hd)⟩

end Anchors

/-- Pull out one total payment, before dropping any compatibility
conditions on the remaining weights. -/
theorem cost_discount {α ι J : Type} [DecidableEq ι] [Fintype ι] [DecidableEq J]
    [Fintype α] [DecidableEq α] (mk : α → Finset J) (wt : α → ℝ) (hw : ∀ i, 0 ≤ wt i)
    (F : α → Finset ι) (H : ι → ℝ) (hH : ∀ j, 0 ≤ H j)
    (wt' : α → ℝ) (he : ∀ i, wt' i = Real.exp (-(∑ j ∈ F i, H j)) * wt i) :
    cost mk wt (fun q r => decide (Disjoint (F q) (F r))) ∅ ≤
      Real.exp (∑ j, H j) * cost mk wt' (fun q r => decide (Disjoint (F q) (F r))) ∅ := by
  rw [← inv_mul_le_iff₀ (Real.exp_pos _), ← Real.exp_neg]
  unfold cost
  rw [Finset.mul_sum]
  refine sum_le_sum fun C hC => ?_
  have hdj : (C : Set α).PairwiseDisjoint F := by
    intro q hq r hr hne
    exact of_decide_eq_true ((mem_filter.mp hC).2.1 q hq r hr hne).1
  exact (SitePayment.pay_once C F wt hw H hH hdj).trans_eq
    (prod_congr rfl fun i _ => (he i).symm)

/-- Sum the site payment over compatible configurations before using
the exponential estimate for the empty marked set (combination.md §1). -/
theorem cost_paid {α ι J : Type} [DecidableEq ι] [Fintype ι] [DecidableEq J]
    [Fintype α] [DecidableEq α] (mk : α → Finset J) (wt : α → ℝ) (hw : ∀ i, 0 ≤ wt i)
    (F : α → Finset ι) (H : ι → ℝ) (hH : ∀ j, 0 ≤ H j)
    (wt' : α → ℝ) (he : ∀ i, wt' i = Real.exp (-(∑ j ∈ F i, H j)) * wt i) :
    cost mk wt (fun q r => decide (Disjoint (F q) (F r))) ∅ ≤
      Real.exp ((∑ j, H j) + ∑ q ∈ univ.filter (fun q => mk q = ∅), wt' q) := by
  have hw' (i : α) : 0 ≤ wt' i := by rw [he]; exact mul_nonneg (Real.exp_pos _).le (hw i)
  rw [Real.exp_add]
  exact (cost_discount mk wt hw F H hH wt' he).trans
    (mul_le_mul_of_nonneg_left (cost_empty_le hw') (Real.exp_pos _).le)

section
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t)
    (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
    (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m) (H : Fin (x.t + 1) → ℝ)

local notation "Γ₀" => (Comp hd Q ε h p x w)
local notation "F₀" => (fp hd Q ε h p x w)
local notation "c₀" => (altCore.cperm hd ε h)
local notation "σ₀" => (sigC hd Q ε h p x w)
local notation "n₀" => (P4cx.degree hd Q ε h p x w)
local notation "E₀" => (scoreE hd Q ε h p x w η a)
local notation "A₀" => (SitePayment.emptyLoad hd Q ε h p x w η a u z v θ H)


/-- A weight discounted on its whole footprint appears once under the
logarithm at the selected time. A large number of alternatives at one
time therefore consumes just a single logarithmic term. -/
def loadAt (b : Γ₀ → Fin (x.t+1)) (j : Fin (x.t+1)) : ℝ :=
  ∑ γ ∈ univ.filter (fun γ : Γ₀ => b γ = j),
    if singlesC hd Q ε h p x w γ = ∅ then
      SitePayment.weight hd Q ε h p x w η a u z v θ H γ * c₀ ^ (σ₀ γ).card else 0

local notation "Y₀" => (loadAt hd Q ε h p x w η a u z v θ H)

theorem loadAt_nonneg (b : Γ₀ → Fin (x.t+1)) (j : Fin (x.t+1)) : 0 ≤ Y₀ b j :=
  sum_nonneg fun _ _ => ite_nonneg
    (mul_nonneg (SitePayment.weight_nonneg ..) (pow_nonneg (altCore.cperm_pos hd ε h).le _))
    le_rfl

attribute [local irreducible] loadAt in
theorem sum_log_le_emptyLoad (b : Γ₀ → Fin (x.t+1)) :
    ∑ j, Real.log (1 + Y₀ b j) ≤ A₀ := by
  refine le_trans (b := ∑ j, Y₀ b j) (sum_le_sum fun j _ => ?_) ?_
  · have hn := loadAt_nonneg hd Q ε h p x w η a u z v θ H b j
    exact Real.log_one_add_le_self (x := Y₀ b j) ((neg_lt_zero.mpr one_pos).trans_le hn)
  · unfold loadAt SitePayment.emptyLoad
    exact le_of_eq (Finset.sum_fiberwise univ b _)

set_option maxHeartbeats 1400000 in
/-- Two distinct components in an admissible packing cannot have the
same selected time. This bounds the zero-mark partition function without
linearizing the alternatives sharing a time. -/
theorem zeroCost_by_site (hH : ∀ j, 0 ≤ H j) (b : Γ₀ → Fin (x.t+1))
    (hb : ∀ γ, b γ ∈ F₀ γ.1) :
    zeroCost hd Q ε h p x w η a u z v θ c₀ ≤
      Real.exp ((∑ j, H j) + ∑ j, Real.log (1 + Y₀ b j)) := by
  let mk := fun q : Γ₀ × Finset (Fin x.t) => q.2
  let wt := fun q : Γ₀ × Finset (Fin x.t) =>
    if singlesC hd Q ε h p x w q.1 ⊆ q.2 ∧ q.2 ⊆ marksC hd Q ε h p x w q.1 then
      Unmarked.mass hd Q ε h p x w η a u z v θ q.1 else 0
  let F := fun q : Γ₀ × Finset (Fin x.t) => F₀ q.1.1
  let wt' := fun q => Real.exp (-(∑ i ∈ F q, H i)) * wt q
  have hw (q) : 0 ≤ wt q := ite_nonneg (Unmarked.mass_nonneg ..) le_rfl
  have hw' (q) : 0 ≤ wt' q := mul_nonneg (Real.exp_pos _).le (hw q)
  rw [Real.exp_add]
  refine (cost_discount mk wt hw F H hH wt' (fun _ => rfl)).trans
    (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  rw [Real.exp_sum]
  refine (cost_by_site mk wt' hw' F (fun q => b q.1) (fun q => hb q.1)).trans_eq ?_
  refine prod_congr rfl fun j _ => ?_
  have hn := loadAt_nonneg hd Q ε h p x w η a u z v θ H b j
  rw [Real.exp_log (add_pos_of_pos_of_nonneg one_pos hn)]
  apply congrArg (1 + ·)
  rw [loadAt, sum_filter, sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun γ _ => ?_
  rw [sum_eq_single (∅ : Finset (Fin x.t))]
  · simp [wt',wt,mk,F,Unmarked.mass,SitePayment.weight,mul_ite,mul_assoc]
  · intro A _ hA
    simp [mk,hA]
  · simp

/-- Each nonempty component admits such an assignment. -/
def lastSite (γ : Γ₀) : Fin (x.t+1) :=
  (F₀ γ.1).max' ((altAgy.W2.footprint_nonempty_iff _ _).mpr γ.2.1)

theorem lastSite_mem (γ : Γ₀) : lastSite hd Q ε h p x w γ ∈ F₀ γ.1 :=
  max'_mem _ _

set_option maxHeartbeats 1200000 in
/-- Each time site is paid once in the partition sum. -/
theorem zeroCost_paid (hH : ∀ j, 0 ≤ H j) :
    zeroCost hd Q ε h p x w η a u z v θ c₀ ≤ Real.exp ((∑ j, H j) + A₀) := by
  let b := lastSite hd Q ε h p x w
  refine (zeroCost_by_site hd Q ε h p x w η a u z v θ H hH b
    (lastSite_mem hd Q ε h p x w)).trans (Real.exp_le_exp.mpr ?_)
  exact add_le_add le_rfl (sum_log_le_emptyLoad hd Q ε h p x w η a u z v θ H b)

/-- Only components outside the first-degree permanent class remain.
The site discounts still apply to them, including unmarked stopped walls. -/
def rest : ℝ :=
  ∑ γ ∈ univ.filter (fun γ : Γ₀ => ¬ (n₀ γ = 1 ∧ (σ₀ γ).Nonempty)),
    if singlesC hd Q ε h p x w γ = ∅ then
      SitePayment.weight hd Q ε h p x w η a u z v θ H γ * c₀ ^ (σ₀ γ).card else 0

theorem emptyLoad_le_rest (hH : ∀ j, 0 ≤ H j)
    (h3 : T3 hd ε h) (hx : OK (plan hd Q ε h).K ε p x) (hw : x.P.live w)
    (hu : ∀ j, ‖u j‖ ≤ (plan hd Q ε h).K.ρu) (hz : ‖z‖ ≤ Real.exp (plan hd Q ε h).K.ν) :
    A₀ ≤ (D0.tolerance hd ε h).χ * E₀ / 8 + rest hd Q ε h p x w η a u z v θ H := by
  unfold SitePayment.emptyLoad
  rw [← sum_filter_add_sum_filter_not univ (fun γ : Γ₀ => n₀ γ = 1 ∧ (σ₀ γ).Nonempty)]
  refine add_le_add (le_trans ?_ (Unmarked.permanent_first hd Q ε h p x w η a u z v θ
    h3 hx hw hu hz)) le_rfl
  refine sum_le_sum fun γ _ => ?_
  split
  · rw [SitePayment.weight, mul_assoc]
    have hF : 0 ≤ ∑ j ∈ F₀ γ.1, H j := sum_nonneg fun j _ => hH j
    exact mul_le_of_le_one_left (Unmarked.mass_nonneg hd Q ε h p x w η a u z v θ γ)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hF))
  · exact Unmarked.mass_nonneg ..

theorem zeroCost_le_of_rest (hH : ∀ j, 0 ≤ H j)
    (h3 : T3 hd ε h) (hx : OK (plan hd Q ε h).K ε p x) (hw : x.P.live w)
    (hu : ∀ j, ‖u j‖ ≤ (plan hd Q ε h).K.ρu) (hz : ‖z‖ ≤ Real.exp (plan hd Q ε h).K.ν)
    (hr : (∑ j, H j) + rest hd Q ε h p x w η a u z v θ H ≤
      (D0.tolerance hd ε h).χ * E₀ / 8 + Real.log (D0.base0 hd ε h)) :
    zeroCost hd Q ε h p x w η a u z v θ c₀ ≤
      Real.exp ((D0.tolerance hd ε h).χ * E₀ / 4 + Real.log (D0.base0 hd ε h)) := by
  refine (zeroCost_paid hd Q ε h p x w η a u z v θ H hH).trans (Real.exp_le_exp.mpr ?_)
  have he := emptyLoad_le_rest hd Q ε h p x w η a u z v θ H hH h3 hx hw hu hz
  linarith only [hr,he]

end
end Packing

/-- Analytic remainder after the first-degree signature payment. -/
def P3bPaidRestS : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
  T2 hd ε h → T3 hd ε h →
  OK (plan hd Q ε h).K ε p x → (plan hd Q ε h).block.g < x.t → x.t < x.P.S.card →
  ∀ u : U3, u ≠ 0 → (∀ j, ‖u j‖ ≤ (plan hd Q ε h).K.ρu) →
  ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (plan hd Q ε h).K.ν →
  ∀ v ∈ InterpLog.tube (plan hd Q ε h).K.rv,
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ (a : D7.Cover (plan hd Q ε h) p x) (θ : Fin x.t → Fin m),
  ∃ H : Fin (x.t + 1) → ℝ, (∀ j, 0 ≤ H j) ∧
    (∑ j, H j) + Packing.rest hd Q ε h p x w η a u z v θ H ≤
      (D0.tolerance hd ε h).χ * scoreE hd Q ε h p x w η a / 8 + Real.log (D0.base0 hd ε h)

/-- Sufficient local form of P3bPackingS. Each alternative is charged
under the logarithm of exactly one time site within its footprint. -/
def P3bSiteS : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
  T2 hd ε h → T3 hd ε h →
  OK (plan hd Q ε h).K ε p x → (plan hd Q ε h).block.g < x.t → x.t < x.P.S.card →
  ∀ u : U3, u ≠ 0 → (∀ j, ‖u j‖ ≤ (plan hd Q ε h).K.ρu) →
  ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (plan hd Q ε h).K.ν →
  ∀ v ∈ InterpLog.tube (plan hd Q ε h).K.rv,
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ (a : D7.Cover (plan hd Q ε h) p x) (θ : Fin x.t → Fin m),
  ∃ (H : Fin (x.t+1) → ℝ) (b : Comp hd Q ε h p x w → Fin (x.t+1)),
    (∀ j, 0 ≤ H j) ∧ (∀ γ, b γ ∈ fp hd Q ε h p x w γ.1) ∧
    (∑ j, H j) + ∑ j, Real.log (1 + Packing.loadAt hd Q ε h p x w η a u z v θ H b j) ≤
      (D0.tolerance hd ε h).χ * scoreE hd Q ε h p x w η a / 4 + Real.log (D0.base0 hd ε h)

theorem p3bPackingS_of_site (hs : P3bSiteS) : P3bPackingS := by
  intro d m hd Q ε h p x h2 h3 hx ht hn u hu hu' z hz hz' v hv w hw hm η hη a θ
  obtain ⟨H,b,hH,hb,he⟩ := hs hd Q ε h p x h2 h3 hx ht hn u hu hu' z hz hz' v hv w hw hm η hη a θ
  exact (Packing.zeroCost_by_site hd Q ε h p x w η a u z v θ H hH b hb).trans
    (Real.exp_le_exp.mpr he)

theorem p3bSiteS_of_paidRest (hr : P3bPaidRestS) : P3bSiteS := by
  intro d m hd Q ε h p x h2 h3 hx ht hn u hu hu' z hz hz' v hv w hw hm η hη a θ
  obtain ⟨H,hH,he⟩ := hr hd Q ε h p x h2 h3 hx ht hn u hu hu' z hz hz' v hv w hw hm η hη a θ
  let b := Packing.lastSite hd Q ε h p x w
  refine ⟨H,b,hH,Packing.lastSite_mem hd Q ε h p x w,?_⟩
  have hh := Packing.sum_log_le_emptyLoad hd Q ε h p x w η a u z v θ H b
  have ha := Packing.emptyLoad_le_rest hd Q ε h p x w η a u z v θ H hH h3 hx hw hu' hz'
  linarith only [he,hh,ha]

theorem p3bPackingS_of_paidRest (hr : P3bPaidRestS) : P3bPackingS :=
  p3bPackingS_of_site (p3bSiteS_of_paidRest hr)

/-- The unmarked estimate in the joint kernel proposal is sufficient
even without using its marked estimate (P4cS_cx.lean, P34kernelS). -/
theorem p3bPackingS_of_kernel (hk : P34kernelS) : P3bPackingS := by
  intro d m hd Q ε h p x h2 h3 hx ht hn u hu hu' z hz hz' v hv w hw hm η hη a θ
  obtain ⟨H,hH,he,-⟩ := hk hd Q ε h p x h2 h3 hx ht hn u hu hu' z hz hz' v hv w hw hm η hη a θ
  exact (Packing.zeroCost_paid hd Q ε h p x w η a u z v θ H hH).trans (Real.exp_le_exp.mpr he)

end CritFPTAS.CA1V2J.P16.P16K2S
end
