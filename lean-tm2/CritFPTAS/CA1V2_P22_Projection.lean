import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_D13
import CritFPTAS.CA1V2_P22_Moments
import CritFPTAS.CA1V2_P22_Signs

/-!
# CA-1 v2, P22. Integrating register histories

The matrix entries use W at the matrix read names. Keep all those
coordinates fixed while resampling the other W variables. This permits
a coefficient of a history to contain arbitrary matrix products.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22
open Finset MeasureTheory AH ReadoutAsm CA2 SC.Phi D7
set_option maxHeartbeats 480000
set_option maxRecDepth 4096

variable {d : ℕ} (L : Plan d) (p : Par) (x : Instc d)

section Resample

variable {ι α : Type} [Fintype ι] [Fintype α] [MeasurableSpace α]
  [MeasurableSingletonClass α] (P : ι → Prop) [DecidablePred P]
  (ν : Measure α) [IsProbabilityMeasure ν]

private theorem mixed_law :
    MeasurePreserving (fun z : (ι → α) × (ι → α) => fun i => if P i then z.1 i else z.2 i)
      ((Measure.pi fun _ => ν).prod (Measure.pi fun _ => ν)) (Measure.pi fun _ => ν) := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => α) P
  have hm := measurePreserving_piEquivPiSubtypeProd (fun _ : ι => ν) P
  have ht := (MeasurePreserving.symm e hm).comp
    ((measurePreserving_fst.comp hm).prod (measurePreserving_snd.comp hm))
  convert ht using 1
  funext z i
  change (if P i then z.1 i else z.2 i) =
    (Equiv.piEquivPiSubtypeProd P (fun _ => α)).symm
      (fun j => z.1 j.val, fun j => z.2 j.val) i
  by_cases hi : P i <;> simp [Equiv.piEquivPiSubtypeProd_symm_apply,hi]

private theorem mixed_mean (f : (ι → α) → ℂ) :
    (∫ y, ∫ z, f (fun i => if P i then y i else z i) ∂Measure.pi (fun _ => ν)
      ∂Measure.pi (fun _ => ν)) = ∫ y, f y ∂Measure.pi (fun _ => ν) := by
  have ht := mixed_law P ν
  have hf : Measurable f := measurable_of_finite _
  have hi := integral_map
    (μ := (Measure.pi fun _ : ι => ν).prod (Measure.pi fun _ : ι => ν))
    ht.measurable.aemeasurable hf.aestronglyMeasurable
  rw [ht.map_eq,integral_prod _ Integrable.of_finite] at hi
  exact hi.symm

end Resample

/-- The last nested digit 2 is reserved for the matrix entries. -/
def matrix : Identifier L p x → Bool
  | .inr (.inr (.inl i)) => i.val.unpair.2.unpair.2 == 2
  | _ => false

def mix (c r : Collisions L p x) : Collisions L p x :=
  fun i => if matrix L p x i then c i else r i

theorem matrix_mix (u : D6.Sample L p x) (v : Cover L p x) (z : Fourier L p x)
    (s s' : Signs L p x) (q q' : Phases L p x) (c r : Collisions L p x) :
    D8.matrixW L p x (u,v,z,s,q,mix L p x c r) = D8.matrixW L p x (u,v,z,s',q',c) := by
  funext a
  simp only [D8.matrixW,W,collisions,mix,matrix,Nat.unpair_pair,beq_self_eq_true,if_true]

private lemma binary_digit (s : List Bool) :
    Nat.ofDigits (ConcreteCA1.L.codeAT d) (s.map Bool.toNat) ≠ 2 := by
  cases s with
  | nil => simp
  | cons b s =>
    have h : 3 ≤ ConcreteCA1.L.codeAT d := by
      unfold ConcreteCA1.L.codeAT
      exact le_trans (by decide : 3 ≤ 2^2) (Nat.pow_le_pow_left (by omega) _)
    rw [List.map_cons,Nat.ofDigits_cons]
    cases he : Nat.ofDigits (ConcreteCA1.L.codeAT d) (s.map Bool.toNat) with
    | zero => cases b <;> simp
    | succ k => rw [Nat.mul_succ]; omega

theorem read_nonmatrix (w : Word d x.t) (c : D11.Parts x)
    {t : ℕ × Tape} (ht : t ∈ D11.baseReads L x w c) {i : ReadAddr L p x}
    (hi : D11.readAddr L p x w t = some i) :
    matrix L p x (.inr (.inr (.inl i))) = false := by
  obtain ⟨I,_,hI⟩ := List.mem_flatMap.mp ht
  obtain ⟨q,_,hq⟩ := List.mem_filterMap.mp hI
  split at hq
  · cases hq
    simp only [D11.readAddr] at hi
    split at hi
    · cases hi
      simp only [matrix,D5.rdEnc,D5.address,Nat.unpair_pair,beq_eq_false_iff_ne]
      exact binary_digit _
    · cases hi
  · cases hq

abbrev Slots := Signs L p x × Phases L p x × Collisions L p x

def slotLaw : Measure (Slots L p x) :=
  (signLaw L p x).prod ((phaseLaw L p x).prod (collisionLaw L p x))

theorem collision_prob : IsProbabilityMeasure (collisionLaw L p x) := by
  have hw := RD4L.w_law (occurrences L p x)
  have := discrete_prob _ hw.1 hw.2.1
  unfold collisionLaw
  infer_instance

theorem slot_prob : IsProbabilityMeasure (slotLaw L p x) := by
  have := collision_prob L p x
  have := uniform_prob (by decide : 0 < 2)
  have := uniform_prob (show 0 < order L p x from Nat.succ_pos _)
  unfold slotLaw signLaw phaseLaw
  infer_instance

def resample (c : Collisions L p x) (r : Slots L p x) : Slots L p x :=
  (r.1,r.2.1,mix L p x c r.2.2)

/-- Inner projection with matrix reads fixed, then average those reads. -/
theorem resample_mean (f : Slots L p x → ℂ) :
    (∫ c, (∫ r, f (resample L p x c r) ∂slotLaw L p x) ∂collisionLaw L p x) =
      ∫ r, f r ∂slotLaw L p x := by
  have := collision_prob L p x
  have := uniform_prob (by decide : 0 < 2)
  have := uniform_prob (show 0 < order L p x from Nat.succ_pos _)
  have hp : IsProbabilityMeasure (phaseLaw L p x) := by unfold phaseLaw; infer_instance
  have hs : IsProbabilityMeasure (signLaw L p x) := by unfold signLaw; infer_instance
  have hw := RD4L.w_law (occurrences L p x)
  have := discrete_prob _ hw.1 hw.2.1
  unfold slotLaw
  simp only [integral_prod _ Integrable.of_finite]
  rw [integral_integral_swap Integrable.of_finite]
  apply integral_congr_ae
  filter_upwards with s
  rw [integral_integral_swap Integrable.of_finite]
  apply integral_congr_ae
  filter_upwards with q
  exact mixed_mean (fun i => matrix L p x i = true) _ (fun c => f (s,q,c))

section History


/-- One summand before applying W, the late-register phases, and the
exclusion signs. The scalar includes the retained coefficient with
the fixed matrix reads. Lists keep every repeated identifier. -/
structure History where
  ids : List (Identifier L p x)
  opens : List (Descriptor L p x)
  full : List (Descriptor L p x)
  neg : List (SignAddr L p x)
  pos : D11.Signs L p x
  val : ℂ

variable {L p x}

open Classical in
def History.Bounded (t : History L p x) : Prop :=
  (∀ i, @List.count (Identifier L p x) instBEqOfDecidableEq i t.ids ≤ occurrences L p x) ∧
  (∀ i, t.opens.count i ≤ occurrences L p x) ∧
  (t.ids.Nodup → t.full.Nodup ∧ t.neg.Nodup)

def History.accept (t : History L p x) : Prop :=
  t.ids.Nodup ∧ t.opens.Nodup ∧ t.opens.toFinset ⊆ t.full.toFinset ∧
    t.neg.toFinset ⊆ t.pos

open Classical in
def History.result (t : History L p x) : ℂ :=
  if t.accept then (-1 : ℂ) ^ t.neg.length * t.val else 0

def History.eval (t : History L p x) (r : Slots L p x) : ℂ :=
  let pz := fun i => unitRoot (order L p x) (r.2.1 i)
  let ph := (t.opens.map pz).prod * (t.full.map fun i => 1 + (starRingEnd ℂ) (pz i)).prod
  let sg := positive L p x t.pos r.1 *
    (t.neg.map fun i => -(starRingEnd ℂ) (unitRoot 2 (r.1 i))).prod
  let wt := (t.ids.map fun i => wV (occurrences L p x) (r.2.2 i)).prod
  sg * (ph * (wt * t.val))

theorem History.project (t : History L p x) (h : t.Bounded) :
    (∫ r, t.eval r ∂slotLaw L p x) = t.result := by
  classical
  have := collision_prob L p x
  have := uniform_prob (by decide : 0 < 2)
  have := uniform_prob (show 0 < order L p x from Nat.succ_pos _)
  have hp : IsProbabilityMeasure (phaseLaw L p x) := by unfold phaseLaw; infer_instance
  have hs : IsProbabilityMeasure (signLaw L p x) := by unfold signLaw; infer_instance
  unfold slotLaw
  rw [integral_prod _ Integrable.of_finite]
  simp only [integral_prod _ Integrable.of_finite,History.eval,integral_const_mul,
    integral_mul_const]
  rw [collision_list L p x t.ids h.1]
  by_cases hi : t.ids.Nodup
  · obtain ⟨hf,hn⟩ := h.2.2 hi
    simp only [if_pos hi, one_mul,← List.prod_toFinset _ hf,← List.prod_toFinset _ hn,
      integral_mul_const,positive,sign_moment,
      List.toFinset_card_of_nodup hn,History.result,History.accept,hi,true_and]
    rw [phase_list L p x t.full.toFinset t.opens h.2.1]
    by_cases hc : t.opens.Nodup ∧ t.opens.toFinset ⊆ t.full.toFinset
    · rw [if_pos hc]
      simp only [hc.1,hc.2,true_and,one_mul]
      split <;> simp
    · rw [if_neg hc]
      have he : ¬ (t.opens.Nodup ∧ t.opens.toFinset ⊆ t.full.toFinset ∧
          t.neg.toFinset ⊆ t.pos) := fun he => hc ⟨he.1,he.2.1⟩
      simp only [if_neg he, zero_mul, mul_zero]
  · simp only [History.result,History.accept,hi,false_and,if_false,
      zero_mul,mul_zero]

theorem project_list (ts : List (History L p x)) (h : ∀ t ∈ ts, History.Bounded t) :
    (∫ r, (ts.map fun t => t.eval r).sum ∂slotLaw L p x) =
      (ts.map History.result).sum := by
  have := slot_prob L p x
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [integral_add Integrable.of_finite Integrable.of_finite,
      History.project t (h t List.mem_cons_self),
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

end History
end CritFPTAS.CA1V2J.P22
end
