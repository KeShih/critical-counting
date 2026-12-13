import CriticalCounting.HardCore.Forecast.PositiveSlots
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Ordered one-row log pulses and the empty-spike Hilbert vector

At each row the number of direct terms equals one plus the number of
earlier populated ports, with the prior advanced in their exact order.
Missing ports contribute zero, so this is a sum over all smaller indices.
Applying the linear empty-spike lift does not replace its squared norm
by the sum of individual squares.

Integration notes (review). Status: sound, exact identities, no estimate, no cost model.
(i) jet_norm: for μ ≥ 0, jet μ β q : Vertex Ω →ₗ EuclideanSpace((cuts m q) × Vec Ω) is linear with ‖jet g‖² = RawPulse.cost μ β q g. This is the weighted-L² isometry with coordinates √pmass·plus(weight β) g (spike Ω). It makes Minkowski and inner-product arguments available in place of cost_sum's factor d; none is stated.
(ii) changeAt is the summand of LiftedPulse.pulses. pulses_append splits ordered pulses over l ++ r with residual S \ l. earlier_pulses and departure_pulses: for one nominal departure (pivot x, then the populated port slots of ⟨∅,x,a⟩ before k, in port order, without deduplication), pulses v S = changeAt v S x + Σ_{i<k} candidate_i, where candidate_i is evaluated at (S−x) \ (earlier siblings of i) and is 0 at a missing port. This is the scalar one-row form of (U16) with the (U15) convention 'after deleting the pivot and that child's preceding siblings'.
The slots are nominal: P.slotNbr ignores S. Erased, repeated or absent siblings contribute 0 only through ell_angle at λ ≥ 0, which is not stated. Sections (i) and (ii) are not connected: no theorem places a departure field (unionField/scan of PositiveSlots.scoreList) in the Hilbert space, so the module docstring's last sentence describes a composition that is not formalised.
Closes: the scalar per-row (U16) decomposition, the first per-term consumer of the order that PositiveSlots.departWord keeps.
Not written:
- the word-level identity scan over departWord = Σ_t [changeAt pivot_t + Σ_{i<J_t} candidate_ti], via pulses_append and wordList_depart;
- the identity candidate_{t,J_t} = changeAt v S_{t+1} x_{t+1} (the next pivot term), which is the scalar form of SlotCenter.calendar_split's 'he'.
Open: the lifted, calibrated, tested δ̃ (SlotCenter's D and Z), (U17), runs separated by stops and exceptional departures, drift, (U18)–(U23), hlog and (U14). No claim about hlog. Review finding (major, scope): The packet scope ('exact actual ordered earlier siblings and pivot in empty-spike Hilbert space') and the docstring's last sentence suggest a composed statement. No theorem connects the Hilbert section (jet, jet_norm) to the scalar pulse decomposition (earlier_pulses, departure_pulses). No departure field (PositiveSlots.scoreList's unionField/scan) is placed in TestSpace, and no Minkowski or inner-product bound is derived. The content is two independent unfoldings: the weighted-L² isometry and the recursive pulses definition.

Contributed through the Dot helper handoff resumed-forecast-20261213/hc-row-pulse (sha256 e40226fc...); rechecked here.
-/

noncomputable section

namespace CriticalCounting.ForecastLayers.Dyadic.RawWord

open Finset Seeds ForecastSwap ForecastSwap.LiftedPulse ForecastSwap.RawSpike Triangular

section Hilbert

variable {m : ℕ} {Ω : Fin m → Type*} [∀ i, Fintype (Ω i)]

abbrev TestSpace (Ω : Fin m → Type*) (q : ℕ) :=
  EuclideanSpace ℝ (↥(PositiveStack.cuts m q) × Vec Ω)

/-- The linear map is evaluated at the fixed empty spike; repetitions
of the fresh type in latent activation sets have not been removed. -/
def jet (μ : ∀ i, Ω i → ℝ) (β : ℝ) (q : ℕ) : Vertex Ω →ₗ[ℝ] TestSpace Ω q where
  toFun g := WithLp.toLp 2 fun i =>
    Real.sqrt (pmass μ i.2) * plus (weight β) g (spike Ω) i.1.val i.2
  map_add' := by
    intro g h
    apply PiLp.ext
    intro i
    simp only [PiLp.add_apply, plus_spike, diff, Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' := by
    intro a g
    apply PiLp.ext
    intro i
    simp only [PiLp.smul_apply, RingHom.id_apply, plus_spike, diff, Pi.smul_apply,
      smul_eq_mul]
    rw [mul_left_comm a, mul_left_comm a]
    congr 2
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem jet_norm {μ : ∀ i, Ω i → ℝ} (hμ : ∀ i a, 0 ≤ μ i a) (β : ℝ) (q : ℕ)
    (g : Vertex Ω) : ‖jet μ β q g‖^2 = cost μ β q g := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  unfold cost Triangular.energy Triangular.total
  rw [Finset.sum_subtype (p := (· ∈ PositiveStack.cuts m q)) (F := inferInstance) (PositiveStack.cuts m q) (fun _ => Iff.rfl)]
  refine sum_congr rfl fun T _ => ?_
  unfold Seeds.pexp
  refine sum_congr rfl fun x _ => ?_
  change ‖Real.sqrt (pmass μ x) * plus (weight β) g (spike Ω) T.val x‖ ^ 2 = _
  rw [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (pmass_nonneg hμ x)]

end Hilbert

section Slots

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {d : ℕ} (P : PortNumbering G d) {lam : ℝ}

def changeAt (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ)
    (v : V) (S : Finset V) (x : V) :=
  ell (hcAngle G lam (S.erase v) x) - ell (hcAngle G lam S x)

theorem pulses_append (hl : 0 ≤ lam) (v : V) (S : Finset V) (l r : List V) :
    pulses G lam v S (l ++ r) =
      pulses G lam v S l + pulses G lam v (S \ l.toFinset) r := by
  have he : S \ (l ++ r).toFinset = (S \ l.toFinset) \ r.toFinset := by
    ext x
    simp only [mem_sdiff, List.mem_toFinset, List.mem_append]
    tauto
  rw [pulses_eq hl, pulses_eq hl, pulses_eq hl, he]
  ring

def earlier (b : HState V d) (n : ℕ) := ((P.slots b).take n).filterMap id

def candidate (lam : ℝ) (v : V) (S : Finset V) (b : HState V d) (i : Fin d) : ℝ :=
  let B := (S.erase b.x) \ (earlier P b i.val).toFinset
  match P.slotNbr b i with
  | none => 0
  | some u => changeAt G lam v B u

omit [Fintype V] [DecidableRel G.Adj] [DecidableEq V] in
theorem earlier_succ (b : HState V d) (i : Fin d) :
    earlier P b (i.val+1) = earlier P b i.val ++ ([P.slotNbr b i].filterMap id) := by
  have h : i.val < (P.slots b).length := by simp [PortNumbering.slots]
  unfold earlier
  rw [List.take_succ_eq_append_getElem h, List.filterMap_append]
  simp [PortNumbering.slots]

theorem earlier_pulses (hl : 0 ≤ lam) (v : V) (S : Finset V) (b : HState V d)
    (n : ℕ) (hn : n ≤ d) :
    pulses G lam v (S.erase b.x) (earlier P b n) =
      ∑ i : Fin d, if i.val < n then candidate P lam v S b i else 0 := by
  induction n with
  | zero => simp [earlier, pulses]
  | succ n ih =>
    let k : Fin d := ⟨n,hn⟩
    let f := candidate P lam v S b
    have he (i : Fin d) :
        (if i.val < n+1 then f i else 0) =
          (if i.val < n then f i else 0) + (if i = k then f k else 0) := by
      by_cases hi : i = k
      · subst i; simp [k]
      have hne : i.val ≠ n := fun h => hi (Fin.ext h)
      by_cases h : i.val < n
      · rw [if_pos (by omega : i.val<n+1), if_pos h, if_neg hi, add_zero]
      · rw [if_neg (by omega : ¬ i.val<n+1), if_neg h, if_neg hi, add_zero]
    change _ = ∑ i, if i.val < n+1 then f i else 0
    simp_rw [he]
    rw [sum_add_distrib, earlier_succ P b k, pulses_append hl, ih (by omega)]
    have hk : (∑ i : Fin d, if i = k then f k else 0) = f k := by simp
    rw [hk]
    change _ + _ = _ + candidate P lam v S b k
    cases hx : P.slotNbr b k with
    | none => simp [candidate, hx, pulses, f]
    | some x => simp [candidate, hx, pulses, changeAt, f]

theorem departure_pulses (hl : 0 ≤ lam) (v : V) (S : Finset V)
    (x : V) (a : Fin (d+1)) (k : Fin d) :
    pulses G lam v S (departure P (some (x,a)) k) =
      changeAt G lam v S x +
      ∑ i ∈ Iio k, candidate P lam v S ⟨∅,x,a⟩ i := by
  let b : HState V d := ⟨∅,x,a⟩
  change pulses G lam v S (x :: earlier P b k.val) = _
  rw [pulses, earlier_pulses P hl v S b k.val k.isLt.le]
  have he : Iio k = univ.filter (fun i : Fin d => i.val < k.val) := by
    ext i
    rw [mem_Iio, mem_filter]
    exact ⟨fun h => ⟨mem_univ _,h⟩, fun h => h.2⟩
  simp only [he, sum_filter, b, changeAt]

end Slots

end CriticalCounting.ForecastLayers.Dyadic.RawWord
