import CritFPTAS.CA1V2_P16_Joint
import CritFPTAS.CA1V2_P16_Priority

/-!
# P16. The signed sum and its two copies

For a fixed bare path and fixed permanent priorities, regroup the actual
D8 list by the full list of centered owners at each free departure.
Uncentered factors stay in the coefficient, so they can vary across
terms of the same sum. Ownership is read from the restricted replay.
Repeated owners, zero factors, and distinct occurrences with equal
records are all allowed. The two-copy calculation uses SCCube.prodAvg_prod
and the expansion in SCCube.m4 (ties.md §3, combination.md §3).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.Copies
open Finset AH AH.N.RD8S SCB25 ReadoutAsm CA2 ReplayScale
open scoped ComplexConjugate
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

variable {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ}

abbrev Key (d t : ℕ) := Fin t → List (D2.Row d)

section Local
variable (Q : Quadrature d m)

def keep (ls : List (Label d)) : List (D2.Row d) :=
  ls.filterMap fun a => if a.1 then some a.2 else none

def fixed (ls : List (Label d)) : ℂ :=
  (ls.map fun a => if a.1 then (1 : ℂ) else (D9.meanFactor Q a.2 : ℂ)).prod

def marked (rs : List (D2.Row d)) (e : Pair d m) : ℂ :=
  (rs.map fun v => (D9.residual Q v e : ℂ)).prod

lemma split_labels (ls : List (Label d)) (e : Pair d m) :
    (((ls.map (evalLabel Q e)).prod : ℝ) : ℂ) = fixed Q ls * marked Q (keep ls) e := by
  induction ls with
  | nil => simp [fixed,marked,keep]
  | cons a ls ih =>
    rcases a with ⟨_|_,v⟩ <;>
      simp [fixed,keep,marked,evalLabel] at ih ⊢ <;> rw [ih] <;> ring

lemma residual_bound (hd : 2 ≤ d) (v : D2.Row d) (e : Pair d m) :
    ‖(D9.residual Q v e : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real,Real.norm_eq_abs]
  rcases (D2.axisLabels v true).eq_empty_or_nonempty with h | h
  · exact Priority.pure Q hd v h e
  rw [D9.residual,Priority.mean_zero Q hd _ _ h,sub_zero]
  exact priority_abs Q hd v e

lemma mean_bound (hd : 2 ≤ d) (v : D2.Row d) : ‖(D9.meanFactor Q v : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real,Real.norm_eq_abs]
  unfold D9.meanFactor
  split
  · rw [dif_pos (show 0 < d by omega)]
    exact mean_abs Q hd v _
  · exact abs_one.le

lemma fixed_bound (hd : 2 ≤ d) (ls : List (Label d)) : ‖fixed Q ls‖ ≤ 1 := by
  induction ls with
  | nil => simp [fixed]
  | cons a ls ih =>
    change ‖(if a.1 then (1 : ℂ) else ↑(D9.meanFactor Q a.2)) * fixed Q ls‖ ≤ 1
    rw [norm_mul]
    apply mul_le_one₀ _ (norm_nonneg _) ih
    split
    · exact norm_one.le
    · exact mean_bound Q hd _

lemma pin_bound (hd : 2 ≤ d) (e : Pair d m) (ls : List (Label d)) :
    ‖(((ls.map (evalLabel Q e)).prod : ℝ) : ℂ)‖ ≤ 1 := by
  induction ls with
  | nil => simp
  | cons a ls ih =>
    rw [List.map_cons,List.prod_cons,Complex.ofReal_mul,norm_mul]
    apply mul_le_one₀ _ (norm_nonneg _) ih
    rw [evalLabel]
    split
    · exact residual_bound Q hd _ _
    · exact mean_bound Q hd _

lemma marked_bound (hd : 2 ≤ d) (rs : List (D2.Row d)) (e : Pair d m) :
    ‖marked Q rs e‖ ≤ 1 := by
  induction rs with
  | nil => simp [marked]
  | cons v rs ih =>
    change ‖(D9.residual Q v e : ℂ) * marked Q rs e‖ ≤ _
    rw [norm_mul]
    exact mul_le_one₀ (residual_bound Q hd v e) (norm_nonneg _) ih

variable (L : Plan d) (p : Par) (P : DirectedProblem V d) (w : Word d t)

/-- The complete list of free residuals, with raw time indices. -/
def key (c : List (Part d t)) : Key d t := fun j =>
  if (Fin.rev j).val ∈ permBare P w then []
  else keep (owners L p c (Fin.rev j))

/-- The permanent factors are evaluated at the prescribed orders and
priorities. The free residuals are kept at their original scale. -/
def scalar (θ : Fin t → Fin m) (c : List (Part d t)) : ℂ :=
  ∏ j, if (Fin.rev j).val ∈ permBare P w then
    ((((owners L p c (Fin.rev j)).map (evalLabel Q (w j,θ j))).prod : ℝ) : ℂ)
    else fixed Q (owners L p c (Fin.rev j))

lemma scalar_bound (hd : 2 ≤ d) (θ : Fin t → Fin m) (c : List (Part d t)) :
    ‖scalar Q L p P w θ c‖ ≤ 1 := by
  rw [scalar,norm_prod]
  refine prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
  split
  · exact pin_bound Q hd _ _
  · exact fixed_bound Q hd _

def basis (k : Key d t) (e : Draw d m t) : ℂ :=
  ∏ j, marked Q (k j) (e j)

lemma factors (θ : Fin t → Fin m) (c : List (Part d t)) {e : Draw d m t}
    (he : prob P Q w e ≠ 0) :
    (weights Q L p c (D3.draw (drawWord (pin P w θ e)) (drawNodes (pin P w θ e))) : ℂ) =
      scalar Q L p P w θ c * basis Q (key L p P w c) e := by
  rw [at_owners,Complex.ofReal_prod,scalar,basis,← prod_mul_distrib]
  refine Fintype.prod_equiv Fin.revPerm _ _ fun k => ?_
  change ((((owners L p c k).map (evalLabel Q (pin P w θ e (Fin.rev k)))).prod : ℝ) : ℂ) = _
  simp only [key,Fin.revPerm_apply,Fin.rev_rev]
  by_cases hj : k.val ∈ permBare P w
  · rw [pin_pair P Q w θ he _ (by simpa using hj)]
    simp [hj,marked]
  · rw [show pin P w θ e (Fin.rev k) = e (Fin.rev k) from by simp [pin,hj]]
    simp only [if_neg hj]
    exact split_labels Q _ _

end Local

section Gram
variable (P : DirectedProblem V d) (Q : Quadrature d m) (w : Word d t)

/-- The interaction between two copies factors over departures, even
when a restricted replay uses multiple owners at a single time. -/
def pairAt (j : Fin t) (l r : List (D2.Row d)) : ℂ :=
  ∑ e, (law P Q w j e : ℂ) * (marked Q l e * conj (marked Q r e))

def gram (k k' : Key d t) := ∏ j, pairAt P Q w j (k j) (k' j)

lemma gram_eq (k k' : Key d t) :
    gram P Q w k k' = ∑ e, (prob P Q w e : ℂ) * (basis Q k e * conj (basis Q k' e)) := by
  unfold gram pairAt
  rw [← SCCube.prodAvg_prod (law P Q w)
    (fun j e => marked Q (k j) e * conj (marked Q (k' j) e))]
  simp only [SCCube.prodAvg,prod_mul_distrib,← map_prod,basis,prob,Complex.ofReal_prod]

lemma gram_bound (hd : 2 ≤ d) (k k' : Key d t) : ‖gram P Q w k k'‖ ≤ 1 := by
  rw [gram_eq]
  simp only [prob,Complex.ofReal_prod]
  apply SCCube.norm_prodAvg_le (law P Q w) (law_nonneg P Q w) (law_sum P Q w hd)
  intro e
  have hb (a : Key d t) : ‖basis Q a e‖ ≤ 1 := by
    rw [basis,norm_prod]
    exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => marked_bound Q hd _ _)
  rw [norm_mul,Complex.norm_conj]
  exact mul_le_one₀ (hb k) (norm_nonneg _) (hb k')

lemma gram_flip (k k' : Key d t) : conj (gram P Q w k k') = gram P Q w k' k := by
  simp only [gram,pairAt,map_prod,map_sum,map_mul,Complex.conj_ofReal,starRingEnd_self_apply]
  apply prod_congr rfl
  intro j _
  exact sum_congr rfl fun _ _ => congrArg (_ * ·) (mul_comm _ _)

lemma gram_zero (k k' : Key d t) (j : Fin t) (hj : (Fin.rev j).val ∉ permBare P w)
    (v : D2.Row d) (hv : k j = [v]) (hn : k' j = []) : gram P Q w k k' = 0 := by
  apply prod_eq_zero (mem_univ j)
  rw [pairAt,law_free P Q w j hj]
  simp [hv,hn,marked,← Complex.ofReal_mul,← Complex.ofReal_sum,D9.residual_mean]

def support (k : Key d t) := univ.filter fun j => k j ≠ []

def Simple (k : Key d t) : Prop :=
  ∀ j ∈ support k, (Fin.rev j).val ∉ permBare P w ∧ ∃ v, k j = [v]

lemma gram_orth {k k' : Key d t} (hk : Simple P w k) (hk' : Simple P w k')
    (hne : support k ≠ support k') : gram P Q w k k' = 0 := by
  obtain ⟨j,hj⟩ : ∃ j, ¬ (j ∈ support k ↔ j ∈ support k') := by
    by_contra! h
    exact hne (Finset.ext h)
  by_cases h : j ∈ support k
  · obtain ⟨hf,v,hv⟩ := hk j h
    exact gram_zero P Q w k k' j hf v hv (by
      by_contra hn
      exact hj ⟨fun _ => mem_filter.mpr ⟨mem_univ _,hn⟩,fun _ => h⟩)
  · have h' : j ∈ support k' := by tauto
    obtain ⟨hf,v,hv⟩ := hk' j h'
    rw [← gram_flip P Q w k' k,gram_zero P Q w k' k j hf v hv (by simpa [support] using h),
      map_zero]

variable (K : Finset (Key d t)) (b : Key d t → ℂ)

def energy : ℝ := (∑ k ∈ K, ∑ k' ∈ K, b k * conj (b k') * gram P Q w k k').re

theorem square (F : Draw d m t → ℂ)
    (hF : ∀ e, prob P Q w e ≠ 0 → F e = ∑ k ∈ K, b k * basis Q k e) :
    rms (prob P Q w) F ^ 2 = energy P Q w K b := by
  rw [rms_sq (prob_nonneg P Q w)]
  suffices h : ((∑ e, prob P Q w e * ‖F e‖ ^ 2 : ℝ) : ℂ) =
      ∑ k ∈ K, ∑ k' ∈ K, b k * conj (b k') * gram P Q w k k' from
    congrArg Complex.re h
  simp_rw [gram_eq,Finset.mul_sum]
  rw [Complex.ofReal_sum]
  have swap {ι α : Type} (S : Finset ι) (U : Finset α) (g : ι → ι → α → ℂ) :
      (∑ k ∈ S, ∑ k' ∈ S, ∑ e ∈ U, g k k' e) =
        ∑ e ∈ U, ∑ k ∈ S, ∑ k' ∈ S, g k k' e := by
    rw [sum_comm (s := U)]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [swap K univ]
  refine sum_congr rfl fun e _ => ?_
  by_cases he : prob P Q w e = 0
  · simp [he]
  rw [Complex.ofReal_mul,hF e he,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,map_sum,
    Finset.sum_mul,Finset.mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum,Finset.mul_sum]
  refine sum_congr rfl fun k' _ => ?_
  rw [map_mul]
  ring

end Gram

section Assembly
set_option maxHeartbeats 320000
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "H₀" => (D6.Sample L₀ p x)
local notation "A₀" => (D7.Cover L₀ p x)
variable (w : Word d x.t)

local notation "C₀" => (D8.placements L₀ p x w)

def label (i : Fin (C₀).length) := key L₀ p x.P w ((C₀).get i)

def names := univ.image (label hd Q ε h p x w)

/-- This is a *signed* sum over indices in the list, not over its
image in the set of projected records. -/
def coef (η : H₀) (a : A₀) (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m) (k : Key d x.t) :=
  ∑ i ∈ univ.filter (fun i => label hd Q ε h p x w i = k),
    core hd Q ε h p x η a u z v w i * scalar Q L₀ p x.P w θ ((C₀).get i)

local notation "K₀" => (names hd Q ε h p x w)
local notation "b₀" => (coef hd Q ε h p x w)
local notation "J₀" => (jointValue hd Q ε h p x)

/-- Pull the weights outside the private integral before changing
the labels of its summands. -/
lemma joint_expand (η : H₀) (a : A₀) (u : U3) (z v : ℂ) (e : Draw d m x.t) :
    J₀ η a u z v e = ∑ i : Fin (D8.placements L₀ p x (drawWord e)).length,
      core hd Q ε h p x η a u z v (drawWord e) i *
        (weights Q L₀ p ((D8.placements L₀ p x (drawWord e)).get i)
          (D3.draw (drawWord e) (drawNodes e)) : ℂ) := by
  rw [jointValue_eq_sum]
  refine sum_congr rfl fun i _ => ?_
  let c := (occ hd Q ε h p x e).get i
  let b := (weights Q L₀ p c (D3.draw (drawWord e) (drawNodes e)) : ℂ)
  let F := fun y => (c.map fun I => stripped L₀ p x (drawWord e) y I u z v).prod
  have ht (y : Ω L₀ p x) : term hd Q ε h p x u z v e c y = b * F y :=
    list_factor Q L₀ p x (drawWord e) y (drawNodes e) c u z v
  change direct L₀ p x (term hd Q ε h p x u z v e c) η a = direct L₀ p x F η a * b
  rw [funext ht,direct_const,mul_comm]

lemma regroup (η : H₀) (a : A₀) (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m) (e : Draw d m x.t) :
    (∑ i : Fin (C₀).length, core hd Q ε h p x η a u z v w i *
      (scalar Q L₀ p x.P w θ ((C₀).get i) * basis Q (label hd Q ε h p x w i) e)) =
      ∑ k ∈ K₀, b₀ η a u z v θ k * basis Q k e := by
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := K₀) (g := label hd Q ε h p x w)
    (fun i hi => mem_image_of_mem _ hi)]
  refine sum_congr rfl fun k _ => ?_
  rw [coef,Finset.sum_mul]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2,mul_assoc]

theorem joint_grouped (η : H₀) (a : A₀) (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m) {e : Draw d m x.t} (he : prob x.P Q w e ≠ 0) :
    J₀ η a u z v (pin x.P w θ e) = ∑ k ∈ K₀, b₀ η a u z v θ k * basis Q k e := by
  have hs : ∀ i, slotL (drawWord (pin x.P w θ e) i) = slotL (w i) := by
    intro i
    have hb : drawWord (pin x.P w θ e) i = drawWord e i := by
      simp only [drawWord,pin]
      split <;> rfl
    rw [hb]
    exact ((supported x.P Q w he).1 i).symm
  rw [joint_expand,← regroup hd Q ε h p x w η a u z v θ]
  unfold core
  simp_rw [Slots.stripped L₀ p x hs]
  rw [Slots.placements L₀ p x hs]
  refine sum_congr rfl fun i _ => ?_
  rw [factors Q L₀ p x.P w θ _ he]
  rfl

def twoCopies (η : H₀) (a : A₀) (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m) :=
  energy x.P Q w K₀ (b₀ η a u z v θ)

/-- No owner, centering or signed grouping premise. In particular,
all off-diagonal Gram entries retain their signs. -/
theorem twoCopies_eq (η : H₀) (a : A₀) (u : U3) (z v : ℂ) (θ : Fin x.t → Fin m) :
    rms (prob x.P Q w) (J₀ η a u z v ∘ pin x.P w θ) ^ 2 =
      twoCopies hd Q ε h p x w η a u z v θ :=
  square x.P Q w K₀ (b₀ η a u z v θ) _ fun _ he => joint_grouped hd Q ε h p x w η a u z v θ he

/-- Jensen in the hidden variables can use this bound at each fixed
sample. Permanent priorities remain outside the two-copy product. -/
theorem projected_le (η : H₀) (a : A₀) (u : U3) (z v : ℂ) :
    ‖projected hd Q ε h p x w η a u z v‖ ^ 2 ≤
      ∑ θ, postW Q w θ * twoCopies hd Q ε h p x w η a u z v θ := by
  simp_rw [← twoCopies_eq]
  rw [avg_pin_sq x.P Q w hd]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (norm_project_le (prob_nonneg x.P Q w) (readPair (avg hd Q ε h p x u z v)) (J₀ η a u z v)) _

end Assembly

end CritFPTAS.CA1V2J.P16.Copies
end
