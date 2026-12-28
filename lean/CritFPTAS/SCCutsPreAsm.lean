import CritFPTAS.SCCutsPreLemmas
import CritFPTAS.SCTransportFinal
import CritFPTAS.SCHeatFinal

/-!
# CUTS-PRE (obligation `sccutspre`): the assembly logic, as functions of the node propositions
(sorry-free, PROVED)

Every non-trivial target of CUTS-PRE is proved here **from the frozen node propositions taken as
hypotheses** (`<Node>Stmt d`) and proved root theorems (`SCTransport.v0_bundle`, `v_bundle`,
`SCHeat.heat_H12`). The template `SCCutsPre.lean` applies these to the `sorry` nodes of
`SCCutsPreNodes.lean`; the final assembly `sccutspreFinal.lean` applies them to the node proofs
`N.<node>_proof`. So the assembly is checked now, independently of the open nodes. Design log
`reports/SCCUTSPRE-design.md` §13.

| theorem | from |
|---|---|
| `heatH12` | root `SCHeat.heat_H12` (SC-HEAT is in the root) |
| `V0c_pos_of`, `Vc_pos_of` | `P4ChargeStmt`, `v0_bundle`, `v_bundle` |
| `cut_orig_of` | `CutRawStmt`, `CutBalStmt`, `isGeod_of_shortening`, `uniqGeod_of_isGeod` |
| `p1_of` | `CutOrigStmt` at `n = max 1 n_i`, `P4ChargeStmt`, `inv_pow_rIdx_le` |
| `p4_of` | `P4ChargeStmt`, `P4BallStmt`, `v0_bundle`, `v_bundle` |
| `p6_of` | `P4ChargeStmt`, `P6CmpStmt`, `P6OrigStmt`, `P6ExtStmt`, `P4Stmt` |
| `p14_of` | `P14GroupsStmt`, `P14TiltStmt` |
| `p15_of` | `P4ChargeStmt`, `P15SmallStmt`, `P15LargeStmt` |
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CritFPTAS.SCCutsPre.Asm

open CritFPTAS.SCCutsPre

/-- The SC-HEAT interface (H12), discharged by the root theorem `SCHeat.heat_H12`. -/
theorem heatH12 {d : ℕ} (hd : 2 ≤ d) : HeatH12Stmt.{0} d :=
  fun {_} hlo => SCHeat.heat_H12 hd hlo

/-- `V₀ > 0` (from [P4-CHARGE] and `SCTransport.v0_bundle`: `V₀ ≥ 1/n`). -/
lemma V0c_pos_of {d : ℕ} (hd : 2 ≤ d) (h4c : P4ChargeStmt d) : ∀ (V : Type) [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], (∀ v, G.degree v ≤ d + 1) →
      ∀ x : V, 0 < V0c G d x := by
  intro V _ _ G _ hdeg x
  obtain ⟨Ch, -, HC⟩ := h4c
  obtain ⟨C₁, -, H0⟩ := SCTransport.v0_bundle hd Ch
  obtain ⟨hh, hG, -⟩ := HC V G hdeg
  have hcard : (0 : ℝ) < (Fintype.card V : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨x⟩
  exact lt_of_lt_of_le (inv_pos.mpr hcard) ((H0 V G hdeg _ hh hG).1 x).1

/-- `V > 0` for every `W ≥ 0` (from [P4-CHARGE] and `SCTransport.v_bundle`). -/
lemma Vc_pos_of {d : ℕ} (hd : 2 ≤ d) (h4c : P4ChargeStmt d) : ∀ (V : Type) [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], (∀ v, G.degree v ≤ d + 1) →
      ∀ W : V → ℝ, (∀ z, 0 ≤ W z) → ∀ x : V, 0 < Vc G d W x := by
  intro V _ _ G _ hdeg W hW x
  obtain ⟨Ch, -, HC⟩ := h4c
  obtain ⟨C₂, -, HV⟩ := SCTransport.v_bundle hd Ch
  obtain ⟨hh, hG, -⟩ := HC V G hdeg
  exact ((HV V G hdeg _ hh hG W hW).1 x).1

/-- **[CUT-ORIG] from the split**: balance the raw tree ([CUT-BAL]); geodesics pass to the
shortening, and IND follows from `IsCut` + `IsGeod`. -/
theorem cut_orig_of {d : ℕ} (hraw : CutRawStmt d) (hbal : CutBalStmt d) : CutOrigStmt d := by
  obtain ⟨Cr, HR⟩ := hraw
  obtain ⟨Cb, HB⟩ := hbal
  refine ⟨Cb * Cr, fun V _ _ G _ hdeg x pre hpre n hn => ?_⟩
  obtain ⟨T, hcut, hgeo, hdep, hmass⟩ := HR V G hdeg x pre hpre n hn
  obtain ⟨T', hcut', hsh, hbal', hdep', hmass'⟩ := HB V G hdeg x pre T hcut
  have hgeo' : IsGeod d G x T' := isGeod_of_shortening hsh hgeo
  refine ⟨T', hcut', hgeo', uniqGeod_of_isGeod le_rfl hcut' hgeo', hbal', hdep' n hdep, ?_⟩
  calc leafMass d pre T' ≤ (Cb : ℝ) * leafMass d pre T := hmass'
    _ ≤ (Cb : ℝ) * ((Cr : ℝ) * (V0c G d x + ((d : ℝ)⁻¹) ^ n)) :=
        mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg _)
    _ = ((Cb * Cr : ℕ) : ℝ) * (V0c G d x + ((d : ℝ)⁻¹) ^ n) := by push_cast; ring

/-- **[P1]** from [CUT-ORIG] at the cap `n = max 1 n_i` (v1; the cap `n_i = 0` occurs at `V_i = 1`):
depth `≤ n_i + 1`, `V₀ ≤ V_i`, `d^{-max 1 n_i} ≤ d^{-n_i} ≤ V_i`; constant `2C + 1`. -/
theorem p1_of {d : ℕ} (hd : 2 ≤ d) (hco : CutOrigStmt d) (h4c : P4ChargeStmt d) : P1Stmt d := by
  obtain ⟨C, HC⟩ := hco
  refine ⟨2 * C + 1, fun V _ _ G _ hdeg x pre hpre Vi hVi hVi1 => ?_⟩
  have hV0pos := V0c_pos_of hd h4c V G hdeg x
  have hVipos : 0 < Vi := lt_of_lt_of_le hV0pos hVi
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hinv0 : (0 : ℝ) ≤ (d : ℝ)⁻¹ := by positivity
  have hinv1 : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hd1
  set r := SCTransport.rIdx d Vi with hr
  have hdn : ((d : ℝ)⁻¹) ^ (max 1 r) ≤ Vi :=
    (pow_le_pow_of_le_one hinv0 hinv1 (le_max_right 1 r)).trans (inv_pow_rIdx_le hd hVipos)
  obtain ⟨T, hcut, hgeo, huniq, hbal, hdep, hmass⟩ :=
    HC V G hdeg x pre hpre (max 1 r) (le_max_left _ _)
  refine ⟨T, ⟨hcut, hgeo, hbal, depthLe_mono hdep ?_, ?_⟩, huniq⟩
  · have : max 1 r ≤ r + 1 := max_le (by omega) (by omega)
    omega
  · have hC0 : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg C
    calc leafMass d pre T ≤ (C : ℝ) * (V0c G d x + ((d : ℝ)⁻¹) ^ (max 1 r)) := hmass
      _ ≤ (C : ℝ) * (Vi + Vi) := mul_le_mul_of_nonneg_left (add_le_add hVi hdn) hC0
      _ ≤ ((2 * C + 1 : ℕ) : ℝ) * Vi := by push_cast; nlinarith

/-- **[P4]** from [P4-CHARGE], [P4-BALL] and transport's `v0_bundle`, `v_bundle`. -/
theorem p4_of {d : ℕ} (hd : 2 ≤ d) (h4c : P4ChargeStmt d) (h4b : P4BallStmt d) : P4Stmt d := by
  obtain ⟨Ch, -, HC⟩ := h4c
  obtain ⟨C₁, hC₁, H0⟩ := SCTransport.v0_bundle hd Ch
  obtain ⟨C₂, hC₂, HV⟩ := SCTransport.v_bundle hd Ch
  obtain ⟨h₀, HB⟩ := h4b C₁ (by linarith)
  refine ⟨max C₁ C₂, h₀, le_trans (by linarith) (le_max_left _ _),
    fun V _ _ G _ hdeg => ?_⟩
  obtain ⟨hh, hG, hfail⟩ := HC V G hdeg
  obtain ⟨h0a, h0b, -, -, -⟩ := H0 V G hdeg (cutCharge G d) hh hG
  have hcard : (0 : ℝ) < (Fintype.card V : ℝ) → ∀ x, 0 ≤ V0c G d x := fun hc x =>
    le_trans (inv_pos.mpr hc).le (h0a x).1
  have hV0 : ∀ x, 0 ≤ V0c G d x := fun x =>
    hcard (by exact_mod_cast Fintype.card_pos_iff.mpr ⟨x⟩) x
  have hfi : ∀ (j : ℕ) (x : V), Walks.failProb G d j x ≤ C₁ * (1 + (j : ℝ)) ^ 6 * V0c G d x := by
    intro j x
    have h2 : cutCharge G d x ≤ C₁ * V0c G d x := (h0b x).2
    calc Walks.failProb G d j x ≤ (1 + (j : ℝ)) ^ 6 * cutCharge G d x := hfail j x
      _ ≤ (1 + (j : ℝ)) ^ 6 * (C₁ * V0c G d x) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = C₁ * (1 + (j : ℝ)) ^ 6 * V0c G d x := by ring
  refine ⟨fun j x => (hfi j x).trans ?_, fun W hW j x => ?_, fun x h hh₀ hV => ?_⟩
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (hV0 x)
  · obtain ⟨hpos, hGV, -, -⟩ := HV V G hdeg (cutCharge G d) hh hG W hW
    refine (hGV j x).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (hpos x).1.le
  · refine HB V G hdeg x h hh₀ (fun j => (hfi j x).trans ?_)
    exact mul_le_mul_of_nonneg_left hV (mul_nonneg (by linarith) (by positivity))

/-- **[P6]** from [P6-CMP], [P6-ORIG] with (P4), and [P6-EXT]. -/
theorem p6_of {d : ℕ} (hd : 2 ≤ d) (h4c : P4ChargeStmt d) (h6c : P6CmpStmt d)
    (h6o : P6OrigStmt d) (h6e : P6ExtStmt d) (h4 : P4Stmt d) : P6Stmt d := by
  obtain ⟨Co, hCo, HO⟩ := h6o
  obtain ⟨Ce, hCe, HE⟩ := h6e
  obtain ⟨C4, h₀, hC4, H4⟩ := h4
  refine ⟨max (Co * C4 * 64) Ce, le_trans hCe (le_max_right _ _),
    fun V _ _ G _ hdeg => ⟨h6c V G hdeg, fun a x J hax => ?_,
      fun P par L W hW hWW x hx J => ?_⟩⟩
  · have hV0 : 0 ≤ V0c G d x := (V0c_pos_of hd h4c V G hdeg x).le
    have h1 := HO V G hdeg a x J hax
    have h2 := (H4 V G hdeg).1 (J + 1) x
    have h3 : (1 + ((J + 1 : ℕ) : ℝ)) ^ 6 ≤ 64 * (1 + (J : ℝ)) ^ 6 := by
      have hJ : (0 : ℝ) ≤ J := Nat.cast_nonneg J
      have e : (1 + ((J + 1 : ℕ) : ℝ)) = 2 + (J : ℝ) := by push_cast; ring
      rw [e]
      have hle : 2 + (J : ℝ) ≤ 2 * (1 + (J : ℝ)) := by linarith
      calc (2 + (J : ℝ)) ^ 6 ≤ (2 * (1 + (J : ℝ))) ^ 6 :=
            pow_le_pow_left₀ (by linarith) hle 6
        _ = 64 * (1 + (J : ℝ)) ^ 6 := by ring
    calc bPlus G d ∅ a x J ≤ Co * Walks.failProb G d (J + 1) x := h1
      _ ≤ Co * (C4 * (1 + ((J + 1 : ℕ) : ℝ)) ^ 6 * V0c G d x) :=
          mul_le_mul_of_nonneg_left h2 hCo
      _ ≤ Co * (C4 * (64 * (1 + (J : ℝ)) ^ 6) * V0c G d x) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h3 hC4) hV0) hCo
      _ = (Co * C4 * 64) * (1 + (J : ℝ)) ^ 6 * V0c G d x := by ring
      _ ≤ max (Co * C4 * 64) Ce * (1 + (J : ℝ)) ^ 6 * V0c G d x :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hV0
  · have hVc : 0 ≤ Vc G d W x := (Vc_pos_of hd h4c V G hdeg W hW x).le
    refine (HE V G hdeg P par L W hW hWW x hx J).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) hVc

/-- **[P14]** from [P14-GROUPS] (the dyadic convolution) and [P14-TILT]. -/
theorem p14_of (h14g : P14GroupsStmt) (h14t : P14TiltStmt) : P14Stmt := by
  intro cr C₉ C' hcr hC₉ hC'
  obtain ⟨K, hK, HG⟩ := h14g C₉ C' hC₉ hC'
  obtain ⟨C, hC, HT⟩ := h14t cr K hcr hK
  refine ⟨C, hC, fun Z _ _ μ hμ hμ1 hfr ι _ _ M k rbar hr hsupp hnorm t ht => ?_⟩
  refine HT Z μ hμ hμ1 hfr ι M rbar hr (fun σ x hx => ?_) t ht
  exact HG Z ι (fun i z => |flipDiff μ (M i) z σ|) k rbar (fun _ _ => abs_nonneg _) hr
    (fun i z h => hsupp σ i z (abs_ne_zero.mp h)) (hnorm σ) x hx

/-- **[P15]** from [P15-SMALL] and [P15-LARGE]: split each row at `r_z < εr_x`, use
`(a+b)^2 ≤ 2a^2+2b^2`, `f ≤ 1`, and bounded multiplicity. -/
theorem p15_of {d : ℕ} (hd : 2 ≤ d) (h4c : P4ChargeStmt d) (h15s : P15SmallStmt d)
    (h15l : P15LargeStmt d) : P15Stmt d := by
  intro b Cc δ K Cl mult hb hCc hδ hK
  obtain ⟨ε, hε, HS⟩ := h15s b hb
  obtain ⟨Cs, hCs, HS'⟩ := HS Cc Cl hCc
  obtain ⟨Cg, hCg, HL⟩ := h15l b Cc δ K ε Cl mult hb.le hCc hδ hK hε
  refine ⟨2 * Cs * mult + 2 * Cg, by positivity, ?_⟩
  intro V _ _ G _ hdeg P W hW ι _ _ x n c hA hmult hP12 hcomp hrn hret f hf
  set A := SCTransport.setA G P
  set sm : ι → ℝ := fun i => ∑ γ ∈ (Walks.pfrom G (x i)).filter
    (fun γ => (rx G d W (γ.getLastD (x i)) : ℝ) < ε * (rx G d W (x i) : ℝ)), |c i γ| with hsm
  set lg : ι → ℝ := fun i => ∑ γ ∈ (Walks.pfrom G (x i)).filter
    (fun γ => ε * (rx G d W (x i) : ℝ) ≤ (rx G d W (γ.getLastD (x i)) : ℝ)),
      |c i γ| * f (γ.getLastD (x i)) with hlg
  have hrow : ∀ i, (∑ γ ∈ Walks.pfrom G (x i), |c i γ| * f (γ.getLastD (x i))) ^ 2 ≤
      2 * sm i ^ 2 + 2 * lg i ^ 2 := by
    intro i
    have hsplit := Finset.sum_filter_add_sum_filter_not (Walks.pfrom G (x i))
      (fun γ => (rx G d W (γ.getLastD (x i)) : ℝ) < ε * (rx G d W (x i) : ℝ))
      (fun γ => |c i γ| * f (γ.getLastD (x i)))
    have hnot : (Walks.pfrom G (x i)).filter
        (fun γ => ¬ ((rx G d W (γ.getLastD (x i)) : ℝ) < ε * (rx G d W (x i) : ℝ))) =
        (Walks.pfrom G (x i)).filter
          (fun γ => ε * (rx G d W (x i) : ℝ) ≤ (rx G d W (γ.getLastD (x i)) : ℝ)) :=
      Finset.filter_congr (fun γ _ => not_lt)
    rw [hnot] at hsplit
    have ha0 : 0 ≤ ∑ γ ∈ (Walks.pfrom G (x i)).filter
        (fun γ => (rx G d W (γ.getLastD (x i)) : ℝ) < ε * (rx G d W (x i) : ℝ)),
          |c i γ| * f (γ.getLastD (x i)) :=
      Finset.sum_nonneg fun γ _ => mul_nonneg (abs_nonneg _) (hf _).1
    have hale : ∑ γ ∈ (Walks.pfrom G (x i)).filter
        (fun γ => (rx G d W (γ.getLastD (x i)) : ℝ) < ε * (rx G d W (x i) : ℝ)),
          |c i γ| * f (γ.getLastD (x i)) ≤ sm i := by
      refine Finset.sum_le_sum fun γ _ => ?_
      have := (hf (γ.getLastD (x i))).2
      nlinarith [abs_nonneg (c i γ)]
    rw [← hsplit]
    set a := ∑ γ ∈ (Walks.pfrom G (x i)).filter
        (fun γ => (rx G d W (γ.getLastD (x i)) : ℝ) < ε * (rx G d W (x i) : ℝ)),
          |c i γ| * f (γ.getLastD (x i))
    have hb2 : a ^ 2 ≤ sm i ^ 2 := pow_le_pow_left₀ ha0 hale 2
    nlinarith [sq_nonneg (a - lg i)]
  have hsmall : ∀ i, sm i ^ 2 ≤ Cs * Vc G d W (x i) := fun i =>
    HS' V G hdeg W hW (x i) (c i) (fun _ => hP12 i)
  have hVc0 : ∀ y, 0 ≤ Vc G d W y := fun y => (Vc_pos_of hd h4c V G hdeg W hW y).le
  have hfib : ∑ i, Vc G d W (x i) ≤ (mult : ℝ) * ∑ y ∈ A, Vc G d W y := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := A) (g := x)
      (fun i _ => hA i) (fun i => Vc G d W (x i)), Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    have e : ∑ i ∈ univ.filter (fun i => x i = y), Vc G d W (x i) =
        ∑ i ∈ univ.filter (fun i => x i = y), Vc G d W y :=
      Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]
    rw [e, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hmult y) (hVc0 y)
  have hlarge : ∑ i, lg i ^ 2 ≤ Cg * ∑ y, (1 + (rx G d W y : ℝ)) * f y ^ 2 :=
    HL V G hdeg P W hW ι x n c hA hmult hP12 hcomp hrn hret f hf
  have hS0 : 0 ≤ ∑ y ∈ A, Vc G d W y := Finset.sum_nonneg fun y _ => hVc0 y
  have hL0 : 0 ≤ ∑ y, (1 + (rx G d W y : ℝ)) * f y ^ 2 :=
    Finset.sum_nonneg fun y _ => mul_nonneg (by positivity) (sq_nonneg _)
  calc ∑ i, (∑ γ ∈ Walks.pfrom G (x i), |c i γ| * f (γ.getLastD (x i))) ^ 2
      ≤ ∑ i, (2 * sm i ^ 2 + 2 * lg i ^ 2) := Finset.sum_le_sum fun i _ => hrow i
    _ = 2 * ∑ i, sm i ^ 2 + 2 * ∑ i, lg i ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 2 * ∑ i, Cs * Vc G d W (x i) + 2 * (Cg * ∑ y, (1 + (rx G d W y : ℝ)) * f y ^ 2) := by
        gcongr with i
        exact hsmall i
    _ = 2 * Cs * ∑ i, Vc G d W (x i) + 2 * Cg * ∑ y, (1 + (rx G d W y : ℝ)) * f y ^ 2 := by
        rw [← Finset.mul_sum]; ring
    _ ≤ 2 * Cs * ((mult : ℝ) * ∑ y ∈ A, Vc G d W y) +
          2 * Cg * ∑ y, (1 + (rx G d W y : ℝ)) * f y ^ 2 := by
        gcongr
    _ ≤ (2 * Cs * mult + 2 * Cg) *
          ((∑ y ∈ A, Vc G d W y) + ∑ y, (1 + (rx G d W y : ℝ)) * f y ^ 2) := by
        have hm0 : (0 : ℝ) ≤ mult := Nat.cast_nonneg mult
        nlinarith [mul_nonneg (mul_nonneg hCs hm0) hL0, mul_nonneg hCg hS0]

end CritFPTAS.SCCutsPre.Asm
