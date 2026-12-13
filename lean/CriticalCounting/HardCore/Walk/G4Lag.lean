import CriticalCounting.HardCore.Walk.TabooLag
import CriticalCounting.HardCore.Geometry.Statements

/-!
# Raw simultaneous G4 inequality, with the profile exception charged separately

The profiles and distant-pair functionals are literally Geometry.profile
and Geometry.pairSum on the chronological word.  The probability space here
is the nominal unpruned d-slot word.  It is not asserted to be the law
Geometry.runProb of stopping from an arbitrary old simple history.

Integration notes (review). This module closes the open `hstrip` premise of `PreSlot.orderedLag_tail` (the deterministic half of (G4)) for the intended instance. The instance is X = `nominalX G P q₀`, κ = `slotKernel d`, Good = `profileOK` (Geometry.profile of the live prefix word ≤ M at every y), base = lagLoss·M and gain = lagLoss·(d/(d−1))·M, with lagLoss = (d+2)²(d+(d+1)/d)². The bound is proved in `lowerLag_of_profile`, using `TabooLag.pivotLag_bound`, `closedMass_le_G3` and `live_length_le_card`. Hypotheses: d ≥ 2, maximum degree ≤ d+1, any PortNumbering (PortInj is not needed), M ≥ 0 and d^{-b}·n ≤ 1. That last condition is weaker than the paper's n·d^{-⌊b0/2⌋} ≤ 1. `pairSum_liveWord` identifies `orderedLag` with `Geometry.pairSum` on the chronological live word. `nominal_lag_tail` is a bound on the nominal-tape mass of the intersection {profile good} ∩ {pairSum excess at some live prefix and some r ∈ S} by |S|e^{-u}. It is not a conditional probability and not a statement about `Geometry.runProb`. `nominal_joint_tail` assumes a raw-tape profile tail that is proved nowhere. It is not used downstream: the route to `Geometry.G4Claim` goes through `StoppedRaw.runProb_le_witness` and a stopped-law profile tail (`StoppedG4`). The PreSlot notes that call hstrip 'NOT proved' and say PortInj is needed are superseded by this module. No cost model is involved.

Contributed through the Dot helper handoff resumed-forecast-20261213/hc-g4lag (sha256 e12a7523...); rechecked here.
-/

noncomputable section
open Finset Real
open scoped Classical
set_option linter.unusedSectionVars false

namespace CriticalCounting.HardCore.Walk.PreSlot
open CriticalCounting.HardCore.Walk.Entropy

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {d m : ℕ}

/-- Chronological arrivals, including both the start and arrival m. -/
def liveWord (z : ℕ → V) (m : ℕ) : List V :=
  List.ofFn fun i : Fin (m+1) => z i

private lemma nb_live (G : SimpleGraph V) [DecidableRel G.Adj] (z : ℕ → V)
    {i : ℕ} (hi : i < m+1) :
    Geometry.nbAt G (liveWord z m) i = insert (z i) (G.neighborFinset (z i)) := by
  have h : i < (liveWord z m).length := by simpa only [liveWord, List.length_ofFn] using hi
  rw [Geometry.nbAt, List.getElem?_eq_getElem h]
  simp only [liveWord, List.getElem_ofFn, Option.elim_some, Geometry.nbhd]

/-- Both orders of the lag, the strict inequality, and the closed
neighborhood multiplicities are retained in this identity. -/
theorem pairSum_liveWord (G : SimpleGraph V) [DecidableRel G.Adj] (d b r m : ℕ) (z : ℕ → V) :
    Geometry.pairSum G d b (4*r) (liveWord z m) = orderedLag G d b r m z := by
  unfold Geometry.pairSum orderedLag
  have hl : (liveWord z m).length = m+1 := List.length_ofFn
  rw [hl]
  refine sum_congr rfl ?_
  intro i hi
  refine sum_congr rfl ?_
  intro j hj
  have heq : (b < i-j ∨ b < j-i) ↔ (j+b < i ∨ i+b < j) := by omega
  refine if_congr heq ?_ rfl
  simp only [nb_live G z (mem_range.1 hi), nb_live G z (mem_range.1 hj),
    closedMass, Geometry.greenLe, Geometry.greenS, greenCap]

private lemma pivot_profile {z : ℕ → V} {M : ℝ}
    (hp : ∀ y, Geometry.profile G d (liveWord z m) y ≤ M) (u : V) :
    ∑ j ∈ range (m+1), green G d u (z j) ≤ M := by
  refine le_trans ?_ (hp u)
  have hl : (liveWord z m).length = m+1 := List.length_ofFn
  rw [Geometry.profile, hl]
  refine sum_le_sum ?_
  intro j hj
  rw [nb_live G z (mem_range.1 hj), Geometry.greenN]
  exact single_le_sum (f := green G d u) (fun y _ => green_nonneg (G := G) (d := d) u y)
    (mem_insert_self (z j) (G.neighborFinset (z j)))

/-- Two closed neighborhood sizes and the existing two-endpoint G3 estimate. -/
def lagLoss (d : ℕ) : ℝ :=
  ((d : ℝ)+2)^2 * ((d : ℝ) + ((d : ℝ)+1)/d)^2

private lemma lagLoss_nonneg (d : ℕ) : 0 ≤ lagLoss d :=
  mul_nonneg (sq_nonneg _) (sq_nonneg _)

theorem closedMass_le_G3 (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d+1)
    (R : ℕ) (x y : V) :
    closedMass G d R x y ≤ lagLoss d * greenCap G d (R+2) x y := by
  let C := ((d : ℝ) + ((d : ℝ)+1)/d)^2
  let F := greenCap G d (R+2) x y
  let N := fun v => insert v (G.neighborFinset v)
  have hN : ∀ v, ((N v).card : ℝ) ≤ (d : ℝ)+2 := by
    intro v
    have hc : (N v).card ≤ d+2 := by
      refine (card_insert_le _ _).trans ?_
      rw [G.card_neighborFinset_eq_degree]
      exact Nat.succ_le_succ (hdeg v)
    exact_mod_cast hc
  have hCF : 0 ≤ C * F := mul_nonneg (sq_nonneg _)
    (sum_nonneg fun _ _ => greenJ_nonneg _ _ _)
  calc
    _ ≤ ∑ _p ∈ N x, ∑ _q ∈ N y, C * F := by
      refine sum_le_sum ?_
      intro p hp
      refine sum_le_sum ?_
      intro q hq
      simp only [mem_insert, SimpleGraph.mem_neighborFinset] at hp hq
      exact Geometry.G3_nbhd hd hdeg hp hq R
    _ = ((N x).card : ℝ) * (N y).card * (C * F) := by
      simp only [sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ ((d : ℝ)+2) * ((d : ℝ)+2) * (C * F) :=
      mul_le_mul_of_nonneg_right (mul_le_mul (hN x) (hN y) (by positivity) (by positivity)) hCF
    _ = _ := by unfold lagLoss; change _ = ((d : ℝ)+2)^2 * C * F; ring

theorem lowerLag_le_pivotLag (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d+1)
    (b r m : ℕ) (z : ℕ → V) :
    lowerLag G d b r m z ≤ lagLoss d * pivotLag G d (4*r+2) b m z := by
  rw [lowerLag, pivotLag, mul_sum]
  refine sum_le_sum ?_
  intro i hi
  have hi' := mem_range.1 hi
  have he : (range (m+1)).filter (fun j => j+b < i) = range (i-b) := by
    ext j
    simp only [mem_filter, mem_range]
    omega
  rw [← sum_filter, he, pivotRow, mul_sum]
  exact sum_le_sum fun _ _ => closedMass_le_G3 hd hdeg _ _ _

variable {X : List (Fin d) → Option V} {x₀ : V} {ω : List (Fin d)} {M : ℝ}

/-- The live prefix certifies the horizon bound; no deterministic T ≤ n is required. -/
theorem live_length_le_card (x₀ : V) (hm : m ≤ ω.length) (hl : bareLive X (ω.take m)) :
    m+1 ≤ Fintype.card V := by
  let p := ω.take m
  have hp : p.length = m := by rw [show p = ω.take m by rfl, List.length_take, min_eq_left hm]
  let z := fun i : Fin (m+1) => (X (p.take i)).getD x₀
  have hi : ∀ i : Fin (m+1), i.val ≤ p.length := by
    intro i
    rw [hp]
    exact Nat.le_of_lt_succ i.isLt
  have hs : ∀ i : Fin (m+1), X (p.take i) = some (z i) := by
    intro i
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (hl.1 _ (hi i))
    change X (p.take i) = some ((X (p.take i)).getD x₀)
    rw [hv, Option.getD_some]
  have hinj : Function.Injective z := by
    intro i j hij
    have he := (hs i).trans ((congrArg some hij).trans (hs j).symm)
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact (hl.2 _ _ h (hi j) he).elim
    · exact Fin.ext h
    · exact (hl.2 _ _ h (hi i) he.symm).elim
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective z hinj

def lagGain (d : ℕ) (M : ℝ) : ℝ := lagLoss d * ((d : ℝ)/(d-1)) * M

private lemma lagGain_nonneg (hd : 2 ≤ d) (hM : 0 ≤ M) : 0 ≤ lagGain d M := by
  have hd' : 1 < (d : ℝ) := by exact_mod_cast (show 1 < d from hd)
  exact mul_nonneg (mul_nonneg (lagLoss_nonneg d)
    (div_nonneg (by positivity) (sub_nonneg.2 hd'.le))) hM

/-- The full deterministic premise required by orderedLag_tail. The cap
of the slot prediction is exactly 4r+2, not 4r and not 4r+3. -/
theorem lowerLag_of_profile (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d+1)
    (hX : SlotCover G X) (hm : m ≤ ω.length) (hl : bareLive X (ω.take m))
    (hM : 0 ≤ M)
    (hrow : ∀ u, Geometry.profile G d (liveWord (pivots X x₀ ω) m) u ≤ M)
    {b : ℕ} (hb : ((d : ℝ)⁻¹)^b * Fintype.card V ≤ 1) (r : ℕ) :
    lowerLag G d b r m (pivots X x₀ ω) ≤
      lagLoss d * M + lagGain d M *
        loadBefore (slotKernel d) (4*r+2) (rawFailure (bareLive X)) (m+1) ω := by
  have hcard : ((m+1 : ℕ) : ℝ) ≤ Fintype.card V := by
    exact_mod_cast live_length_le_card x₀ hm hl
  have hbase : ((d : ℝ)⁻¹)^b * ((m+1 : ℕ) : ℝ) * M ≤ M := by
    have h := (mul_le_mul_of_nonneg_left hcard (by positivity : 0 ≤ ((d : ℝ)⁻¹)^b)).trans hb
    exact (mul_le_mul_of_nonneg_right h hM).trans_eq (one_mul M)
  refine (lowerLag_le_pivotLag (by omega : 1 ≤ d) hdeg b r m _).trans ?_
  have hlag := pivotLag_bound hd hX hm hl hM (pivot_profile hrow) (4*r+1) b
  have hs := hlag.trans (add_le_add hbase le_rfl)
  refine (mul_le_mul_of_nonneg_left hs (lagLoss_nonneg d)).trans ?_
  rw [mul_add]
  unfold lagGain
  apply le_of_eq
  simp only [mul_assoc]


/-- The profile is the actual closed-neighborhood sum with multiplicity. -/
def profileOK (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (X : List (Fin d) → Option V) (x₀ : V) (M : ℝ) (m : ℕ) (ω : List (Fin d)) : Prop :=
  ∀ u, Geometry.profile G d (liveWord (pivots X x₀ ω) m) u ≤ M

/-- The threshold is two lag orders times the one-sided charge. -/
def lagThreshold (d r : ℕ) (M u : ℝ) : ℝ :=
  2 * (lagLoss d * M + lagGain d M * (((4*r+2 : ℕ) : ℝ) * (u+1)))

/-- A witnessed excess on a profile-good live prefix. -/
def lagExcess (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (X : List (Fin d) → Option V) (x₀ : V) (b T : ℕ) (S : Finset ℕ)
    (M u : ℝ) (ω : List (Fin d)) : Prop :=
  ∃ r ∈ S, ∃ m ≤ T, bareLive X (ω.take m) ∧ profileOK G d X x₀ M m ω ∧
    lagThreshold d r M u < Geometry.pairSum G d b (4*r) (liveWord (pivots X x₀ ω) m)

/-- No cutoff premise remains. This is a bound on the intersection with
a good profile, not on probability conditioned on the profile. -/
theorem nominal_lag_tail (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d+1)
    (P : PortNumbering G d) (q₀ : NState V d) (x₀ : V)
    {b : ℕ} (hb : ((d : ℝ)⁻¹)^b * Fintype.card V ≤ 1)
    (T : ℕ) (S : Finset ℕ) (hM : 0 ≤ M) (u : ℝ) :
    ex (slotKernel d) T [] (fun ω =>
      if lagExcess G d (nominalX G P q₀) x₀ b T S M u ω then 1 else 0) ≤
      S.card * exp (-u) := by
  let X := nominalX G P q₀
  have hκ := slotKernel_valid (show 1 ≤ d by omega)
  have hs := orderedLag_tail G d hκ b T S X x₀ (profileOK G d X x₀ M)
    (lagLoss d * M) (lagGain d M) u (lagGain_nonneg hd hM)
    (fun _ hω r _ _ hm hl hp => lowerLag_of_profile hd hdeg (nominalX_cover P q₀)
      (hm.trans_eq hω.symm) hl hM hp hb r)
  refine le_trans ?_ hs
  refine ex_mono hκ _ _ ?_
  intro w _
  simp only [List.nil_append]
  by_cases he : lagExcess G d X x₀ b T S M u w
  · rw [if_pos he]
    refine le_of_eq (Eq.symm (if_pos ?_))
    obtain ⟨r, hr, m, hm, hl, hp, ht⟩ := he
    rw [pairSum_liveWord] at ht
    exact ⟨r, hr, m, hm, hl, hp, ht⟩
  · rw [if_neg he]
    split_ifs <;> norm_num

def profileExcess (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (X : List (Fin d) → Option V) (x₀ : V) (T : ℕ) (M : ℝ) (ω : List (Fin d)) : Prop :=
  ∃ m ≤ T, bareLive X (ω.take m) ∧ ¬profileOK G d X x₀ M m ω

/-- Reserve half of exp(−γ) for the profile. The +1 handles an empty family. -/
def lagBudget (S : Finset ℕ) (γ : ℝ) : ℝ :=
  γ + log (2 * ((S.card : ℝ) + 1))

/-- Any live prefix whose profile fails, or whose ordered pair sum is
too large at a tested scale. -/
def jointExcess (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (X : List (Fin d) → Option V) (x₀ : V) (b T : ℕ) (S : Finset ℕ)
    (M u : ℝ) (ω : List (Fin d)) : Prop :=
  ∃ m ≤ T, bareLive X (ω.take m) ∧
    (¬profileOK G d X x₀ M m ω ∨
      ∃ r ∈ S, lagThreshold d r M u <
        Geometry.pairSum G d b (4*r) (liveWord (pivots X x₀ ω) m))

private lemma lagBudget_cost (S : Finset ℕ) (γ : ℝ) :
    S.card * exp (-(lagBudget S γ)) ≤ exp (-γ) / 2 := by
  have h : 0 < ((S.card : ℝ) + 1) := by positivity
  calc
    _ ≤ ((S.card : ℝ)+1) * exp (-(lagBudget S γ)) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (exp_pos _).le
    _ = _ := by
      rw [lagBudget, neg_add, exp_add, exp_neg (log _), exp_log (by positivity)]
      field_simp

/-- Simultaneous nominal-tape (G4) under a stated raw profile failure
bound. There is no law conversion, endpoint tilt or loose root claim. -/
theorem nominal_joint_tail (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d+1)
    (P : PortNumbering G d) (q₀ : NState V d) (x₀ : V)
    {b : ℕ} (hb : ((d : ℝ)⁻¹)^b * Fintype.card V ≤ 1)
    (T : ℕ) (S : Finset ℕ) (hM : 0 ≤ M) (γ : ℝ)
    (hp : ex (slotKernel d) T [] (fun ω =>
      if profileExcess G d (nominalX G P q₀) x₀ T M ω then 1 else 0) ≤ exp (-γ)/2) :
    ex (slotKernel d) T [] (fun ω =>
      if jointExcess G d (nominalX G P q₀) x₀ b T S M (lagBudget S γ) ω then 1 else 0) ≤
      exp (-γ) := by
  let X := nominalX G P q₀
  let u := lagBudget S γ
  have hs := (nominal_lag_tail hd hdeg P q₀ x₀ hb T S hM u).trans (lagBudget_cost S γ)
  refine le_trans ?_ ((add_le_add hs hp).trans_eq (add_halves (exp (-γ))))
  apply sub_le_iff_le_add.mp
  rw [← ex_sub]
  refine ex_mono (slotKernel_valid (by omega : 1 ≤ d)) _ _ ?_
  intro w _
  simp only [List.nil_append]
  have hcov : jointExcess G d X x₀ b T S M u w →
      profileExcess G d X x₀ T M w ∨ lagExcess G d X x₀ b T S M u w := by
    rintro ⟨m, hm, hl, ha⟩
    by_cases hg : profileOK G d X x₀ M m w
    · obtain ⟨r, hr, ht⟩ := ha.resolve_left (not_not.2 hg)
      exact Or.inr ⟨r, hr, m, hm, hl, hg, ht⟩
    · exact Or.inl ⟨m, hm, hl, hg⟩
  by_cases ha : jointExcess G d X x₀ b T S M u w
  · rw [if_pos ha]
    rcases hcov ha with hg | ht
    · rw [if_pos hg]
      split_ifs <;> norm_num
    · rw [if_pos ht]
      split_ifs <;> norm_num
  · rw [if_neg ha]
    split_ifs <;> norm_num

end CriticalCounting.HardCore.Walk.PreSlot
