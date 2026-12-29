import CritFPTAS.CA1V2_P25_Supply
import CritFPTAS.CA1V2_P25_Masks
import CritFPTAS.CA1V2_P25_Rank

/-!
# CA-1 v2, P25. Prices per unit of cost

The R12 count only needs a nonempty accepted wiring as a witness.
The other wirings are counted with their full multiplicity, including
those which fail a later test. For the scalar, separate the replay
from the row factors after charging all hidden trials.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P25
attribute [local irreducible] D0.disc D0.variation D0.tube
open AH ReadoutAsm CA2 Finset SC.Phi
set_option maxHeartbeats 700000
set_option maxRecDepth 4096
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
local notation "L₀" => (plan hd Q ε h)

/-! ## Simultaneous arrow choices -/

def arrowBase {d : ℕ} (L : Plan d) : ℝ :=
  Real.exp (2 + ((4 * L.site + 4 : ℕ) : ℝ) * Volume.cap d L.block.Dc) * (4 * (d+2 : ℝ))

theorem incidence_price (hr : 1 ≤ p.R) (hw : x.P.live w) (U : Finset x.V) (q : ℕ)
    (fs : List (D4.Frame d x.t)) (hf : fs ∈ activeFrames L₀ p x w U q) :
    IncidencePrice L₀ x w fs (arrowBase L₀ ^ q) := by
  have hg : 2 ≤ (L₀).block.g := by
    change 2 ≤ D0.gap d (D0.small hd ε)
    unfold D0.gap
    omega
  obtain ⟨hrw,hs⟩ := Volume.active_size p x w hd Q ε h hr U q fs hf
  obtain ⟨b,hb,hb'⟩ := Rank.budget p x w L₀ hw hr hg U q fs hf
  exact Volume.incidence L₀ x w hd (Nat.succ_pos _) fs _ (by
    linarith [Nat.cast_nonneg (α := ℝ) d]) b hb' q _ hrw hs hb

theorem count_before_arrows (hr : 1 ≤ p.R) (hw : x.P.live w)
    (U : Finset x.V) (q : ℕ) (B : ℝ)
    (hcount : ((activeFrames L₀ p x w U q).length : ℝ) ≤ B ^ q) :
    (((localLists L₀ p x w U q).filter fun c => !c.isEmpty).length : ℝ) ≤
      (B * arrowBase L₀)^q :=
  count_of_frames L₀ p x w U q B _ (by unfold arrowBase; positivity) hcount
    (incidence_price hd Q ε h p x w hr hw U q)

/-! ## Row charges and multiplying over one part -/

private theorem prod_cost {f : D4.Inc d → ℝ} {C : ℝ} (hC : 1 ≤ C)
    (qs : List (D4.Inc d)) (hf : ∀ q ∈ qs, 0 ≤ f q ∧ f q ≤ C^(q.1.kappa+1)) :
    (qs.map f).prod ≤ C ^ ((qs.map fun q => q.1.kappa).sum + qs.length) := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    have ht := fun r hr => hf r (List.mem_cons_of_mem _ hr)
    simp only [List.map_cons,List.prod_cons,List.length_cons,List.sum_cons]
    rw [show q.1.kappa + (qs.map fun q => q.1.kappa).sum + (qs.length + 1) =
      q.1.kappa+1 + ((qs.map fun q => q.1.kappa).sum + qs.length) by omega,pow_add]
    refine mul_le_mul (hf _ List.mem_cons_self).2 (ih ht) ?_ (pow_nonneg (zero_le_one.trans hC) _)
    apply List.prod_nonneg
    intro r hr
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hr
    exact (ht _ hv).1

private theorem rows_cost (I : IRec2 d) :
    ((D4.rows I).map fun q => q.1.kappa).sum + (D4.rows I).length ≤
      I.base.cost (L₀).block.toV1 := by
  have hs : ((D4.rows I).map fun q => q.1.kappa).sum ≤ (I.base.rows.map RowD.kappa).sum := by
    unfold D4.rows
    generalize I.base.rows = rs
    generalize I.rx = xs
    induction rs generalizing xs with
    | nil => simp
    | cons r rs ih =>
      cases xs with
      | nil => simp
      | cons a xs =>
        simp only [List.zip_cons_cons,List.map_cons,List.sum_cons]
        exact Nat.add_le_add_left (ih xs) _
  have hh : (D4.rows I).length ≤ I.base.rows.length := by
    rw [D4.rows,List.length_zip]
    exact min_le_left _ _
  unfold IRec.cost
  omega

def partBase (R C : ℝ) :=
  R * Volume.coverBase p x hd Q ε h * Real.exp (D0.small hd ε) * C

theorem part_le (hr : 1 ≤ p.R) (η : Ω L₀ p x) (ρ : Fin x.t → Fin m) (I : Part d x.t)
    (hi : I ∈ parts L₀ p x) (hcost : I.cost = I.recd.base.cost (L₀).block.toV1)
    (R C : ℝ)
    (hl : ‖D8.replayFactor L₀ p x w η Q ρ I‖ ≤ R^I.cost)
    (hrow : ((D4.rows I.recd).map (rowPrice hd Q ε h p x w η I.recd)).prod ≤ C^I.cost) :
    partPrice hd Q ε h p x w η ρ I ≤ partBase hd Q ε h p x R C ^ I.cost := by
  have hpos := (D0.disc_pos hd ε h p.B).le
  have hc := Volume.cover_pow p x w hd Q ε h hr hi hcost
  have hn := (norm_nonneg _).trans (cover_norm L₀ p x w η I (eps0_pos p x hd Q ε h))
  have hcn := hn.trans hc
  have hrn := (norm_nonneg _).trans hl
  rw [partPrice,partBase,mul_pow,mul_pow,mul_pow,← Real.exp_nat_mul,mul_comm (I.cost:ℝ)]
  refine mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul hl hc hn hrn) (Real.exp_pos _).le)
    hrow ?_ (mul_nonneg (mul_nonneg hrn hcn) (Real.exp_pos _).le)
  apply List.prod_nonneg
  intro r hr
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hr
  exact (Series.nonneg _ _ hpos _).trans (row_le hd Q ε h p x w η I.recd v)

/-! ## The joint side permutation and the transition at a single row -/

section Permutation
open D3
def UnitSpins (σ : Spins d) : Prop :=
  (∀ i, 0 ≤ σ.a i ∧ σ.a i ≤ 1) ∧ (∀ i j, 0 ≤ σ.z i j ∧ σ.z i j ≤ 1)

private theorem unit_physical (x : Instc d) (w : Word d x.t) (s : Source d x.t)
    (β : Beta d x.t) (I : Finset x.V) : UnitSpins (physical x w s β I) := by
  have ho (v : Option x.V) : 0 ≤ spinO I v ∧ spinO I v ≤ 1 := by
    cases v <;> simp [spinO,spinV]
    split <;> simp
  constructor
  · intro i
    simp only [physical,spinV]
    split_ifs <;> simp
  · intro i j
    simp only [physical]
    split
    · exact ho _
    · simp


/-- Apply the permutation estimate of P12_Spins to the D4 layer,
including its priority factors and its actual fixed spans. -/
theorem replay_le (η : Ω L₀ p x) (ρ : Fin x.t → Fin m) (I : Part d x.t) {b : ℝ} (hb : 0 ≤ b)
    (hl : ∀ l, D4.localLayer Q (L₀).block.g p.R (draw w ρ) I.hist = some l →
      ∀ σ, UnitSpins σ → |D9.evaluate I.hist l σ| ≤ b) :
    ‖D8.replayFactor L₀ p x w η Q ρ I‖ ≤ b := by
  have hsg : ‖PhiIn.sgnC I.recd.base.sgn‖ = 1 := by unfold PhiIn.sgnC; split <;> simp
  unfold D8.replayFactor
  cases he : D4.localLayer Q (L₀).block.g p.R (draw w ρ) I.hist with
  | none => rwa [norm_zero]
  | some l =>
    dsimp only
    rw [norm_mul,hsg,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_div,
      abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card (Beta d x.t))),
      div_le_iff₀ (by positivity),mul_comm b]
    refine (abs_sum_le_sum_abs ..).trans ?_
    rw [← nsmul_eq_mul,← card_univ,← sum_const]
    refine sum_le_sum fun β _ => ?_
    split
    · exact hl l he _ (unit_physical ..)
    · rwa [abs_zero]

end Permutation

theorem multiplier_le (q : D4.Inc d) : ‖D8.multiplier x w q‖ ≤ d+1 := by
  unfold D8.multiplier
  split
  · refine (norm_sub_le ..).trans ?_
    simp [add_comm]
  · simp

/-- A certificate for an actually tested row. An omitted index and
a rejected cap impose no conditions. For a change the numerical
bound is on individual stopped layouts, before the mixed difference. -/
def RowEstimate (η : Ω L₀ p x) (I : IRec2 d) (q : D4.Inc d) (C : ℝ) : Prop :=
  ∀ i, D6.index x I q = some i →
    (q.1.term ≠ .z4 → ‖D8.before L₀ p x w η I q.1 i‖ ≤ C) ∧
    (q.1.term = .z4 →
    let a : D8.Request x := ⟨w,I,q,i⟩
    let rp := D6.actual x w L₀ (D6.observed x L₀ p η.1).status
    q.1.rho = D6.cap x w L₀ rp i ∧ D8.possible L₀ x a →
    ∃ (n j : ℕ) (D T : ℝ), 0 ≤ D ∧ 0 ≤ T ∧
      Masks.bitPrice L₀ ^ j * T * D0.disc hd ε h p.B ≤ 1/2 ∧
      (∀ b ≤ H p x, Masks.Inspects L₀ p x η a b (n+j*b)) ∧
      (∀ b ≤ H p x, ∀ B ∈ (D8.roots L₀ x a).powerset,
        ‖taylorCoef b (D8.change L₀ p x η a B)‖ ≤ D * T^b) ∧
      Masks.bitPrice L₀ ^ n * D * 2 ≤ C)

theorem price_row (η : Ω L₀ p x) (I : IRec2 d) (q : D4.Inc d) (C : ℝ) (hc : 0 ≤ C)
    (hb : RowEstimate hd Q ε h p x w η I q C) :
    rowPrice hd Q ε h p x w η I q ≤ ((d:ℝ)+1) * C := by
  unfold rowPrice
  cases hi : D6.index x I q with
  | none => exact mul_nonneg (by positivity) hc
  | some i =>
    dsimp only
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (multiplier_le x w q) hc)
    split
    · rename_i hz
      split
      · rename_i hcond
        obtain ⟨n,j,D,T,hD,hT,hR,hI,hW,hb⟩ := (hb i hi).2 hz hcond
        exact (Masks.changePrice_of_inspects p x hd Q ε h η _ n j D T hD hT hR hI hW).trans hb
      · exact hc
    · exact (hb i hi).1 (by assumption)

/-- A stop uses the distance to its next pivot. A terminal uses its own
extent. Their combined cost may be shared across rows of one part. -/
def RowBudget (η : Ω L₀ p x) (I : Part d x.t) (C : ℝ) : Prop :=
  ∃ f : D4.Inc d → ℝ, ((D4.rows I.recd).map f).prod ≤ C^I.cost ∧
    ∀ q ∈ D4.rows I.recd, 0 ≤ f q ∧ RowEstimate hd Q ε h p x w η I.recd q (f q)

theorem rowBudget_of_kappa (η : Ω L₀ p x) (I : Part d x.t) (C : ℝ) (hC : 1 ≤ C)
    (hcost : I.cost = I.recd.base.cost (L₀).block.toV1)
    (hf : ∀ q ∈ D4.rows I.recd, RowEstimate hd Q ε h p x w η I.recd q (C^(q.1.kappa+1))) :
    RowBudget hd Q ε h p x w η I C := by
  have hh := fun q : D4.Inc d => pow_nonneg (zero_le_one.trans hC) (q.1.kappa+1)
  refine ⟨fun q => C^(q.1.kappa+1),?_,fun q hq => ⟨hh q,hf q hq⟩⟩
  exact (prod_cost hC _ (fun q _ => ⟨hh q,le_rfl⟩)).trans
    (pow_le_pow_right₀ hC ((rows_cost hd Q ε h I.recd).trans hcost.symm.le))

private theorem prod_price (qs : List (D4.Inc d)) (f g : D4.Inc d → ℝ)
    (hf : ∀ q ∈ qs, 0 ≤ f q ∧ 0 ≤ g q ∧ f q ≤ (d+1:ℝ) * g q) :
    (qs.map f).prod ≤ (d+1:ℝ)^qs.length * (qs.map g).prod := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    have ht := fun r hr => hf r (List.mem_cons_of_mem _ hr)
    obtain ⟨_,hg,h⟩ := hf _ List.mem_cons_self
    rw [List.map_cons,List.prod_cons,List.map_cons,List.prod_cons,
      List.length_cons,pow_succ',mul_mul_mul_comm]
    refine mul_le_mul h (ih ht) ?_ (by positivity)
    apply List.prod_nonneg
    intro r hr
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hr
    exact (ht _ hv).1

theorem rows_price (η : Ω L₀ p x) (I : Part d x.t) (C : ℝ)
    (hcost : I.cost = I.recd.base.cost (L₀).block.toV1)
    (hf : RowBudget hd Q ε h p x w η I C) :
    ((D4.rows I.recd).map (rowPrice hd Q ε h p x w η I.recd)).prod ≤
      (((d:ℝ)+1)*C)^I.cost := by
  obtain ⟨g,hg,hg'⟩ := hf
  have h₀ := (D0.disc_pos hd ε h p.B).le
  have hl : (D4.rows I.recd).length ≤ I.cost := by
    rw [D4.rows,List.length_zip,hcost,IRec.cost]
    exact (min_le_left ..).trans (by omega)
  rw [mul_pow]
  refine (prod_price _ _ g ?_).trans (mul_le_mul
    (pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg d)) hl) hg ?_ (by positivity))
  · intro q hq
    obtain ⟨hn,he⟩ := hg' q hq
    exact ⟨(Series.nonneg _ _ h₀ _).trans (row_le hd Q ε h p x w η I.recd q),
      hn,price_row hd Q ε h p x w η I.recd q _ hn he⟩
  · apply List.prod_nonneg
    intro r hr
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hr
    exact (hg' _ hv).1

/-- The remaining local estimates all precede the operator construction.
The first counts occurrences, including histories with identical final
work. The replay bound is on real functions, before taking any averages.
No individual row has to pay for a second incidence or register. -/
structure LocalBounds (B R C : ℝ) : Prop where
  budget : B * arrowBase L₀ ≤ D0.variation hd ε h / 18
  allowance : partBase hd Q ε h p x R (((d:ℝ) + 1) * C) ≤ D0.variation hd ε h
  nonneg : 0 ≤ B ∧ 0 ≤ R ∧ 1 ≤ C
  histories : ∀ w : Word d x.t, x.P.live w → ∀ U q, 1 ≤ q → U.card ≤ q+1 →
    ((activeFrames L₀ p x w U q).length : ℝ) ≤ B ^ q
  tables : ∀ w : Word d x.t, x.P.live w → ∀ c ∈ recorded L₀ p x w, ∀ I ∈ c, ∀ ρ l,
    D4.localLayer Q (L₀).block.g p.R (D3.draw w ρ) I.hist = some l →
      ∀ σ, UnitSpins σ → |D9.evaluate I.hist l σ| ≤ R^I.cost
  rows : ∀ w : Word d x.t, x.P.live w → ∀ c ∈ recorded L₀ p x w, ∀ I ∈ c, ∀ η,
    RowBudget hd Q ε h p x w η I C

variable {B R C : ℝ}

theorem count_of_local (hx : OK (L₀).K ε p x) (hb : LocalBounds hd Q ε h p x B R C)
    (hw : x.P.live w) (U : Finset x.V) (q : ℕ) (hq : 1 ≤ q) (hu : U.card ≤ q+1) :
    (((localLists L₀ p x w U q).filter fun c => !c.isEmpty).length : ℝ) ≤
      (D0.variation hd ε h / 18)^q := by
  have hb₀ := hb.nonneg.1
  exact (count_before_arrows hd Q ε h p x w hx.1 hw U q B (hb.histories w hw U q hq hu)).trans
    (pow_le_pow_left₀ (by unfold arrowBase; positivity) hb.budget q)

theorem part_of_local (hx : OK (L₀).K ε p x) (hb : LocalBounds hd Q ε h p x B R C)
    (hw : x.P.live w) (ρ : Fin x.t → Fin m) (η : Ω L₀ p x)
    (c : D11.Parts x) (hc : c ∈ recorded L₀ p x w) (I : Part d x.t) (hi : I ∈ c) :
    partPrice hd Q ε h p x w η ρ I ≤ D0.variation hd ε h ^ I.cost := by
  have h₀ := missing_proof hd Q ε h p x hx
  have hg := graded_proof hd Q ε h p x hx h₀ (origin_proof hd Q ε h p x hx)
    (walls_proof hd Q ε h p x hx)
  have hp := (h₀ w (x.P.sdl_bareLive_of_live w hw)).2 c (List.mem_filter.mp hc).1 I hi
  have hr := hb.nonneg.2.1
  have hl := replay_le hd Q ε h p x w η ρ I (pow_nonneg hr _) (hb.tables w hw c hc I hi ρ)
  have he := SCAn.A20.a20C_pos (eps0_pos p x hd Q ε h)
  refine (part_le hd Q ε h p x w hx.1 η ρ I hp (hg I hp).1 R _ hl ?_).trans
    (pow_le_pow_left₀ ?_ hb.allowance I.cost)
  · exact rows_price hd Q ε h p x w η I C (hg I hp).1 (hb.rows w hw c hc I hi η)
  · have hC := zero_le_one.trans hb.nonneg.2.2
    unfold partBase Volume.coverBase
    dsimp only
    positivity

end CritFPTAS.CA1V2J.P25
end
