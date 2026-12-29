import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_D13
import CritFPTAS.GeomG37Defs
import CritFPTAS.SCShortFinal

/-!
# CA-1 v2, P25. Pointwise bounds for the hidden factors

The counting graph is the restricted graph GS. In particular, this
calculation applies also to unused addresses and unsupported trial draws.
The code and phase arguments follow CA1V2_P12_Reads.lean:38–118. Here
we need both sides of Z12 and the A20 product with demands present.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P25
open Finset AH ReadoutAsm CA2 SC.Phi ConcreteC ConcreteCA1.L SC.Proj SCShort
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

variable {d m : ℕ} (L : Plan d) (p : Par) (x : Instc d)

/-- Adapted from ConcreteCA1L_HID.lean:158–194 for GS and the actual D6 addresses. -/
theorem code_ok :
    RD4L.ReadCodeOK (D6.hidden x L p) x.P.GS (codeAT d) (codeR0T d) (codeRho0T d) := by
  classical
  refine ⟨fun _ _ => le_max_left _ _, ?_, ?_, ?_⟩
  · intro a _ j hj
    change j ∈ D6.emitters x a at hj
    obtain ⟨⟨z,c⟩,hz,rfl⟩ := mem_image.mp hj
    simp only [D6.hidden,D6.issuer,Nat.unpair_pair,vDec_vEnc]
    exact (mem_filter.mp (mem_product.mp hz).1).2
  · intro a _ z
    have hs : ((D6.emitters x a).filter fun j => D6.issuer x j = z) ⊆
        (range (codeRho0T d)).image (Nat.pair (vEnc z)) := by
      intro j hj
      obtain ⟨hj,he⟩ := mem_filter.mp hj
      obtain ⟨⟨u,c⟩,hu,rfl⟩ := mem_image.mp hj
      simp only [D6.issuer,Nat.unpair_pair,vDec_vEnc] at he
      subst u
      exact mem_image.mpr ⟨c,(mem_product.mp hu).2,rfl⟩
    exact (card_le_card hs).trans (card_image_le.trans (card_range _).le)
  · intro z l
    have hs : ((D6.addresses x (horizon L p x)).filter fun a =>
        D6.issuer x a = z ∧ D6.charge a = l) ⊆
        (range (codeAT d ^ l)).image (fun b => Nat.pair (vEnc z) (Nat.pair l b)) := by
      intro a ha
      obtain ⟨ha,hz,hl⟩ := mem_filter.mp ha
      obtain ⟨u,_,hu⟩ := mem_biUnion.mp ha
      obtain ⟨r,hr,hb⟩ := mem_biUnion.mp hu
      obtain ⟨b,hbr,rfl⟩ := mem_image.mp hb
      simp only [D6.issuer,D6.charge,Nat.unpair_pair,vDec_vEnc,
        max_eq_right (mem_Icc.mp hr).1] at hz hl
      subst z l
      exact mem_image.mpr ⟨b,hbr,rfl⟩
    exact (card_le_card hs).trans (card_image_le.trans (card_range _).le)

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
local notation "L₀" => (plan hd Q ε h)

theorem counts :
    Vals2.HJ2 (D6.Grid L₀ p x) (D6.hidden x L₀ p).toV2 ∧
    Vals2.HCount2 (D6.Grid L₀ p x) (D6.hidden x L₀ p).toV2 := by
  have hdeg : ∀ u, x.P.GS.degree u ≤ d + 2 :=
    fun u => (x.P.GS_degree_le u).trans (Nat.le_succ _)
  exact ⟨RD4L.z12_hj d _ _ _ (graph_ball_card d) x.P.GS hdeg _ _
      (code_ok L₀ p x) le_rfl,
    RD4L.z12_hcount d _ _ _ (graph_ball_card d) x.P.GS hdeg _ _
      (code_ok L₀ p x) le_rfl⟩

private theorem entry_norm (η : Ω L p x) (a : D8.Request x) (e : ℕ × (ℕ → ℂ))
    (he : e ∈ D8.entries L p x η a) (j : ℕ) : ‖e.2 j‖ ≤ 1 := by
  rcases List.mem_append.mp he with hlo|hhi
  · obtain ⟨b,_,hb⟩ := List.mem_flatMap.mp hlo
    obtain ⟨A,_,ha⟩ := List.mem_flatMap.mp hb
    obtain ⟨neg,_,rfl⟩ := List.mem_map.mp ha
    simp [D8.lowPhase,norm_prod,Complex.norm_exp,Complex.mul_re,Complex.mul_im]
  · obtain ⟨A,_,rfl⟩ := List.mem_map.mp hhi
    simp only [D8.highPhase]
    split <;> simp

theorem phase_norm (η : Ω L p x) (a : D7.ReadAddr L p x) (j : ℕ) :
    ‖D8.phaseAt L p x η a j‖ ≤ 1 := by
  unfold D8.phaseAt
  cases he : (D8.dictionary L p x η).find? (fun e => e.1 == a.val) with
  | none => simp
  | some e =>
    have hm := List.mem_of_find?_eq_some he
    unfold D8.dictionary at hm
    obtain ⟨w,_,hw⟩ := List.mem_flatMap.mp hm
    obtain ⟨I,_,hi⟩ := List.mem_flatMap.mp hw
    obtain ⟨q,_,hq⟩ := List.mem_flatMap.mp hi
    split at hq
    · obtain ⟨i,_,he'⟩ := List.mem_flatMap.mp hq
      exact entry_norm L p x η _ e he' j
    · contradiction

/-- Bound all trials, including those absent from the actual read list. -/
theorem emit_norm (w : Word d x.t) (η : Ω L₀ p x) (I : Part d x.t) :
    ‖D8.emit L₀ p x w η I‖ ≤ Real.exp (D0.small hd ε *
      ((emissions x I).map (D5.emEnc x w)).toFinset.card) :=
  SC.Z12.emitProd_norm_le (D0.small_pos hd h)
    (Ccode_nonneg d (codeAT d) (codeR0T d) (codeRho0T d))
    _ _ (fun a => (counts p x hd Q ε h).1 a |>.1) (counts p x hd Q ε h).2
    _ (phase_norm L₀ p x η) _ _


local notation "K₀" => (D6.Grid L₀ p x)

/-- Use the actual read charge, even for a trial that is never issued. -/
theorem read_norm (η : Ω L₀ p x) (n : ℕ) :
    ‖D8.read L₀ p x η n‖ ≤ Real.exp
      (SC.Z12.z12Ceps (D0.small hd ε) (K₀).CZ12 * D6.charge n) := by
  simp only [D8.read]
  split
  · rename_i hn
    have hj := (counts p x hd Q ε h).1
    have hq := SC.Z12.readProd_norm_le (D0.small_pos hd h)
      (Ccode_nonneg d (codeAT d) (codeR0T d) (codeRho0T d))
      (Hid2.JA (D6.hidden x L₀ p).toV2) (Hid2.ℓA (D6.hidden x L₀ p).toV2)
      (fun a => (hj a).1) (fun a => (hj a).2)
      {⟨n,hn⟩} (Hid2.trials K₀ (D6.hidden x L₀ p).toV2 η.1)
    rw [sum_singleton] at hq
    exact hq
  · rw [norm_zero]; exact (Real.exp_pos _).le

theorem emit_le_cost (w : Word d x.t) (η : Ω L₀ p x) (I : Part d x.t)
    (hc : I.cost = I.recd.base.cost (L₀).block.toV1) :
    ‖D8.emit L₀ p x w η I‖ ≤ Real.exp (D0.small hd ε * I.cost) := by
  refine (emit_norm p x hd Q ε h w η I).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ?_) (D0.small_pos hd h).le))
  refine (List.toFinset_card_le _).trans ?_
  rw [List.length_map, emissions, hc]
  refine (List.length_filterMap_le _ _).trans ?_
  rw [D4.rows,List.length_zip]
  exact (min_le_left _ _).trans (by unfold IRec.cost; omega)

/-- The positive and complementary A20 factors have different prices.
Count both with multiplicity over declarations. -/
def coverPrice (w : Word d x.t) (I : Part d x.t) : ℝ :=
  let δ := (D6.Grid L p x).ε0
  let t := tags L x w I
  SCAn.A20.a20C δ ^ (t.map fun e => e.1.card).sum *
    Real.exp (δ * (t.map fun e => e.2.card).sum)

theorem cover_norm (w : Word d x.t) (η : Ω L p x) (I : Part d x.t)
    (he : 0 < (D6.Grid L p x).ε0) :
    ‖D8.coverFactor L p x w η I‖ ≤ coverPrice L p x w I := by
  have hp := SCAn.A20.a20C_pos he
  simp only [D8.coverFactor, coverPrice]
  generalize tags L x w I = es
  induction es with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons,List.prod_cons,List.sum_cons,norm_mul,Nat.cast_add,mul_add,
      Real.exp_add,pow_add]
    conv_rhs => rw [mul_mul_mul_comm]
    refine mul_le_mul ?_ ih (norm_nonneg _) (by positivity)
    rw [norm_prod,norm_prod,mul_comm (D6.Grid L p x).ε0 (e.2.card : ℝ),
      Real.exp_nat_mul,← prod_const,← prod_const]
    refine mul_le_mul (prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_)
      (prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_) (by positivity) (by positivity)
    · intro a _
      simp only [D8.tagValue]
      split
      · exact (SCAn.A20.a20X_mem hp.le _ _).le
      · rw [norm_zero]; exact hp.le
    · intro a _
      simp only [D8.tagValue]
      split
      · exact (SCAn.A20.a20Y_mem _ _ _).le
      · rw [norm_zero]; exact (Real.exp_pos _).le

theorem eps0_pos : 0 < (K₀).ε0 := by
  exact div_pos (D0.small_pos hd h) (mul_pos (by norm_num) (D0.tagPrice_pos hd _))

/-! ## Fourier coordinates of the individual tests

As in CA1V2_P7_Regularity.lean:525, the inverse Cauchy transform costs
two Schwartz seminorms. Use a single supremum for all the frequencies.
-/
open scoped ContDiff

open private thTail_contDiff thTail_eq_zero_of_one_le from CritFPTAS.SCShortN_s4_fourier_tail

private theorem density_bdd (hρ : ThDensOK L.block.thDens) :
    BddAbove (Set.range fun ξ => ‖D8.density L ξ‖) := by
  let ρ := L.block.thDens
  let χ : ℝ → ℝ := fun x => Real.smoothTransition (x + 1)
  let gR : ℝ → ℝ := fun x => χ x * thTail ρ x
  let g : ℝ → ℂ := fun x => (gR x : ℂ)
  have hχ_smooth : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)
  have hgR_smooth : ContDiff ℝ ∞ gR := hχ_smooth.mul (thTail_contDiff hρ)
  have hg_smooth : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp hgR_smooth
  have hg_supp : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) ?_
    intro t ht
    have hgR_ne : gR t ≠ 0 := by
      intro h0
      exact ht (by simp [g, h0])
    constructor
    · exact le_of_not_gt fun hlt => hgR_ne (by
        have hχ0 : χ t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
        simp [gR, hχ0])
    · exact le_of_not_gt fun hgt => hgR_ne (by
        have ht0 : thTail ρ t = 0 := thTail_eq_zero_of_one_le hρ hgt.le
        simp [gR, ht0])

  let G := FourierTransform.fourier (hg_supp.toSchwartzMap hg_smooth)
  have eq : D8.density L = fun ξ => ((Real.pi * (1 + ξ^2) : ℝ) : ℂ) * G ξ := by
    unfold G
    rw [SchwartzMap.fourier_coe]
    rfl
  rw [eq]
  refine ⟨Real.pi * (SchwartzMap.seminorm ℝ 0 0 G + SchwartzMap.seminorm ℝ 2 0 G), ?_⟩
  rintro _ ⟨ξ,rfl⟩
  dsimp only
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ Real.pi * (1 + ξ^2)),
    mul_assoc, add_mul, one_mul]
  apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
  apply add_le_add (SchwartzMap.norm_le_seminorm ℝ G ξ)
  simpa only [Real.norm_eq_abs,sq_abs] using SchwartzMap.norm_pow_mul_le_seminorm ℝ G 2 ξ

def fourierBound : ℝ := ⨆ ξ : ℝ, ‖D8.density L ξ‖

theorem density_le (ξ : ℝ) : ‖D8.density L₀ ξ‖ ≤ fourierBound L₀ := by
  obtain ⟨_,_,_,_,_,_,_,_,h1,h2,h3,h4,_⟩ := N2.K0_ok
  exact le_ciSup (density_bdd L₀ ⟨h1,h2,h3,h4⟩) ξ

theorem fourier_nonneg : 0 ≤ fourierBound L₀ :=
  (norm_nonneg _).trans (density_le hd Q ε h 0)

private theorem trie_length {n : ℕ} (A B : Finset (Pos n)) (k : ℕ) (v : Pos n) :
    (D5.trie ∅ A B k v).length = (D5.trie ∅ A ∅ k v).length := by
  induction k generalizing v with
  | zero => simp [D5.trie]
  | succ k ih =>
    rw [D5.trie,D5.trie]
    split
    · simp only [List.length_append,List.length_cons,List.length_nil,List.length_flatMap,ih]
    · rfl

def testLength (a : D8.Request x) (A : D8.Mask d) (b : ℕ) : ℕ :=
  D6.charge (D8.address L x a (D8.lowBits x a b A ∅))

private theorem charge_eq (a : D8.Request x) (A B : D8.Mask d) (b : ℕ) :
    D6.charge (D8.address L x a (D8.lowBits x a b A B)) = testLength L x a A b := by
  simp only [testLength,D8.address,D5.rdEnc,D5.address,D6.charge,Nat.unpair_pair,
    List.length_map,List.length_append,D8.lowBits,List.length_cons,trie_length]

def testPrice (a : D8.Request x) (A : D8.Mask d) (b : ℕ) : ℝ :=
  Real.exp (SC.Z12.z12Ceps L.block.epsZ12 L.block.CZ12 * testLength L x a A b) *
    (1 + fourierBound L) ^ A.card

theorem test_norm (η : Ω L₀ p x) (a : D8.Request x) (A : D8.Mask d) (b : ℕ) :
    ‖D8.testProduct L₀ p x η a A b‖ ≤ testPrice L₀ x a A b := by
  have hn := fourier_nonneg hd Q ε h
  let C := fourierBound L₀
  have he : (1+C)^A.card = ∑ B ∈ A.powerset, ∏ _ ∈ B, C := by
    simpa only [prod_const] using prod_one_add (f := fun _ => C) A
  rw [testPrice,he,mul_sum,D8.testProduct]
  refine (norm_sum_le _ _).trans (sum_le_sum fun B _ => ?_)
  simp only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,norm_prod]
  have hr := read_norm p x hd Q ε h η (D8.address L₀ x a (D8.lowBits x a b A B))
  rw [charge_eq] at hr
  exact mul_le_mul hr (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => density_le hd Q ε h _))
    (prod_nonneg fun _ _ => norm_nonneg _) (Real.exp_pos _).le

end CritFPTAS.CA1V2J.P25
end
