import CriticalCounting.HardCore.Forecast.PulseColumns
import CriticalCounting.HardCore.Forecast.ScopedMultiplier

/-!
# The physical tuple for a fresh smooth response

There is one gate and two sets of d child angles, before and after
a fresh emission. Both copies use the original nominal child, including
the children of an erased pivot. A score-admissible row costs at most
one extra closed neighbourhood in passing to a child, and at most one
unit for the fresh word. The activation reserve is separate.

Integration notes (review). Status: correct and faithful. This is a conditional discharge of PulseColumns.columns_of_transport's hypothesis hmult. factor_readout shows that RawPulse.factor is exactly readout(tupleCube, secantRead d). The tuple is the availability gate followed by the 2d nominal child values at priors H and H∪wordsAt j a. secantRead d (g,y,y′) = g·sec(λc, Σℓ(y_i), Σℓ(y′_i)) is one fixed scalar that does not depend on the graph. frozen_at_row and frozen_child give pointwise Frozen bounds (W = β²K) for every child coordinate at the enlarged priors. Each child is used as its own Allowed root at band(q+1)+(γ+1), and Grades q is read at raw depth 1. The extra charge is one closed neighbourhood (A.terminal) plus one fresh word (A.word), paid by hδ : δ + A.terminal ≤ γ. This closes ScopedMultiplier open item (b). The gate is Frozen by gate_frozen. factor_mult then gives Mult with C = 4·Contour.magnitude(N,2d+1,M)². C depends only on (N,d,M) and is independent of m, R, β and the graph. columns_of_log feeds this into columns_of_transport, so hmult is no longer a hypothesis of the ColumnStep route. It is replaced by the following. (i) hsec : Contour.family N (2d+1) M true · (secantRead d), a statement about scalars only, independent of the graph. Level 0 suffices because family ignores the level. hsec is not proved. It amounts to a bounded holomorphic extension of g·sec(Σℓ, Σℓ′) to a neighbourhood of [0,2]^{2d+1}, which would be supplied to Contour.common_family. It is believed true, because sec's diagonal value tanh(outer a)/2 equals outer′(a), but no complex secant exists in the repository (only angFc). N and M are obtained by compactness and are not explicit. (ii) hpert : (2d+1)²(R+1)R(8N)²β²K ≤ 1/4. This is the R² loss of ScopedMultiplier (c), times (8N)². It makes hsmall redundant: ColumnStep is vacuous at R = 0, and for R ≥ 1 hpert implies hsmall. (iii) hint (intensity ≤ K pointwise). It is derivable from hX via SlotCapacity.green_site and habs whenever W ≥ 0. (iv) hδ is strengthened from δ ≤ γ+1 to δ + A.terminal ≤ γ, which widens every band further. Unchanged: hlog, which carries the whole D.3 transport (U16)–(U23) and now enters habs with the loss 4·magnitude²·d², exponential in d. Also unchanged: hX, hclock, htax, and the compatibility of K ≥ 5X + 4·magnitude²·d²·W + 1 with hpert. No progress on (U14). No cost model. Duplication: rescale_frozen overlaps the constant-scaling use of grade_top in PhysicalRoots.frozen_of_roots. README needs an E row for this module, and the README hmult entry (rows for PulseColumns and ScopedMultiplier) should be updated to 'reduced to hsec'.

Contributed through the Dot helper handoff resumed-forecast-20261213/hc-secant-tuple (sha256 374a63d0...); rechecked here.
-/

noncomputable section

namespace CriticalCounting.ForecastLayers.Dyadic.Branch.Physical.Scored.AllStart

open Finset Seeds Integration Fourier Chronology ForecastSwap ForecastSwap.LiftedPulse
  RawRowTrial Triangular

section Coordinate

variable {m q : ℕ} {Ω : Fin m → Type*}
  [∀ i, Fintype (Ω i)] {μ : ∀ i, Ω i → ℝ} {β W W' : ℝ}

theorem rescale_frozen {f : Vertex Ω} (a : ℝ) (hf : PositiveStack.Frozen μ q β W f)
    (hw : W ≤ W') :
    PositiveStack.Frozen μ q β (a^2 * W') (fun T x => a * f T x) := by
  intro T hT z hz k hk
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((hf T hT z hz k hk).trans hw) (sq_nonneg a))
  unfold gradeCost
  rw [mul_sum]
  refine le_of_eq (sum_congr rfl fun I _ => ?_)
  unfold fresh
  rw [← pexp_const_mul]
  refine congrArg (pexp μ) (funext fun y => ?_)
  have he : diff (fun S x => a * f S x) (I \ T) T (Triangular.keep T z y) =
      a * diff f (I \ T) T (Triangular.keep T z y) := by
    unfold diff
    rw [mul_sum]
    exact sum_congr rfl fun U _ => mul_left_comm _ _ _
  dsimp only
  rw [he, mul_left_comm (weight β k) a, mul_pow]

end Coordinate

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {d : ℕ} {P : PortNumbering G d}
  {s : HState V d} {t : ℕ} {r : Fin (PortNumbering.padExp t)}
  {c : Coarse P s t r} {E : Extra P s t r} {v : ℝ}
  (A : Certificate P s t r c E v) (R : ℕ) (γ β K : ℝ)

/-- A single admitted or dead child fits every lower grade on the same
total-degree truncation. H lies only in the observable. -/
theorem frozen_at_row (hK : 0 ≤ K) {q : ℕ} (hg : Grades A R γ β K q)
    (H : Finset V) (u : Slot P)
    (ha : ∀ a, u.val = some a →
      Allowed A (band A R γ (q+1) + (γ+1)) a (H ∪ (univ \ a.S))) :
    PositiveStack.Frozen (passing P s t r E c) q β (β^2*K)
      (RawSpike.unionField (wordsAt P s t r c) (atRow P H u)) := by
  intro T _ z hz k hk
  have hW := mul_nonneg (sq_nonneg β) hK
  rcases le_or_gt (k + T.card) q with hq | hq
  · cases hu : u.val with
    | none =>
      have he : RawSpike.unionField (wordsAt P s t r c) (atRow P H u) = 0 := by
        funext D x
        simp [RawSpike.unionField, atRow, hu, value]
      rw [he]
      simpa [gradeCost, fresh, pexp, diff] using hW
    | some a =>
      rw [← prior_field u hu H]
      have h := hg a (u.property a hu) _ (ha a hu) T z hz k (mem_Icc.mp hk).1 hq 1
      have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast (mem_Icc.mp hk).1
      simpa only [raw, AngularLoss.slotAvg, sum_const_zero, zero_div, add_zero] using
        h.trans (div_le_self hW (one_le_pow₀ hk'))
  · rw [no_grade hq]
    exact hW

/-- U is empty or one fresh supported word. Its charge is bounded
without conditioning on any common feasibility event. -/
theorem frozen_child (hK : 0 ≤ K) {q : ℕ} (hg : Grades A R γ β K q)
    {δ : ℝ} (hδ : δ + A.terminal ≤ γ)
    (b : HState V d) (hb : P.Good b)
    (H : Finset V) (hbase : baseline P s t r c ⊆ H)
    (hH : Scored.charge A.w (H ∪ (univ \ b.S)) ≤ band A R γ (q+1) + δ)
    (U : Finset V) (hU : Scored.charge A.w U ≤ 1) (i : Fin d) :
    PositiveStack.Frozen (passing P s t r E c) q β (β^2*K)
      (RawSpike.unionField (wordsAt P s t r c)
        (atRow P (H ∪ U) (step P (start P b hb) i))) := by
  refine frozen_at_row A R γ β K hK hg _ _ ?_
  intro a ha
  change P.child b i = some a at ha
  obtain ⟨hin,_,hs⟩ := child_prior P ha
  refine ⟨⟨b.x,hin⟩, Subset.trans hbase (Subset.trans subset_union_left subset_union_left),
    subset_union_right, ?_⟩
  let S := H ∪ (univ \ b.S)
  let Z := insert b.x (G.neighborFinset b.x)
  have he : (H ∪ U) ∪ (univ \ a.S) ⊆ (S ∪ Z) ∪ U := by
    intro x hx
    have hh : x ∈ univ \ a.S → x ∈ univ \ b.S ∨ x ∈ insert b.x (G.neighborFinset b.x) :=
      fun h => mem_union.mp (hs h)
    simp only [S, Z, mem_union] at hx ⊢
    tauto
  refine (charge_mono A.nonneg he).trans ((charge_union A.nonneg _ _).trans ?_)
  have hZ : Scored.charge A.w (S ∪ Z) ≤ (band A R γ (q+1)+δ) + A.terminal :=
    (charge_union A.nonneg _ _).trans (add_le_add hH (A.last b.x))
  linarith only [hZ, hδ, hU]

section Tuple

/-- Index zero is the availability gate, then come all BEFORE and
all AFTER child angles. -/
def joinFields {ι : Type*} (a : ι) (y z : Fin d → ι) : Fin (d+d+1) → ι :=
  Fin.cons a (Fin.append y z)

theorem join_all {ι : Type*} {Q : ι → Prop} {a : ι} {y z : Fin d → ι}
    (ha : Q a) (hy : ∀ i, Q (y i)) (hz : ∀ i, Q (z i)) (i : Fin (d+d+1)) :
    Q (joinFields a y z i) := by
  unfold joinFields
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [Fin.cons_zero] using ha
  · rw [Fin.cons_succ]
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · simpa only [Fin.append_left] using hy k
    · simpa only [Fin.append_right] using hz k

/-- One fixed, graph-independent scalar on a compact real box. -/
def secantRead (d : ℕ) (a : Contour.Cube (d+d+1)) : ℝ :=
  a.val 0 * sec (lamC d)
    (∑ i : Fin d, ell (a.val (Fin.castAdd d i).succ))
    (∑ i : Fin d, ell (a.val (Fin.natAdd d i).succ))

variable (P s t r c) (b : HState V d) (hb : P.Good b) (H U : Finset V)

def tuple : Fin (d+d+1) → Vertex (NomBlocks P s t r) :=
  joinFields (gate (wordsAt P s t r c) b.x H)
    (fun i => RawSpike.unionField (wordsAt P s t r c) (atRow P H (step P (start P b hb) i)))
    (fun i => RawSpike.unionField (wordsAt P s t r c)
      (atRow P (H ∪ U) (step P (start P b hb) i)))

theorem tuple_mem (hd : 2 ≤ d) (T : Finset (Fin (cells r))) (x : Words P s t r) :
    ∀ i, tuple P s t r c b hb H U i T x ∈ Set.Icc (0 : ℝ) 2 := by
  let D := T.biUnion fun j => wordsAt P s t r c j (x j)
  refine join_all (Q := fun f : Vertex (NomBlocks P s t r) => f T x ∈ Set.Icc (0 : ℝ) 2) ?_ ?_ ?_
  · change alive b.x (H ∪ D) ∈ Set.Icc (0 : ℝ) 2
    unfold alive
    split <;> constructor <;> norm_num
  · exact fun i => row_mem P H hd (step P (start P b hb) i) D
  · exact fun i => row_mem P (H ∪ U) hd (step P (start P b hb) i) D

def tupleCube (hd : 2 ≤ d) (T : Finset (Fin (cells r))) (x : Words P s t r) :
    Contour.Cube (d+d+1) :=
  ⟨fun i => tuple P s t r c b hb H U i T x, tuple_mem P s t r c b hb H U hd T x⟩

theorem tuple_scoped (i : Fin (d+d+1)) : Scoped (tuple P s t r c b hb H U i) := by
  intro T x y he
  have h : T.biUnion (fun j => wordsAt P s t r c j (x j)) =
      T.biUnion (fun j => wordsAt P s t r c j (y j)) :=
    biUnion_congr rfl (fun j hj => congrArg (wordsAt P s t r c j) (he j hj))
  unfold tuple joinFields
  refine Fin.cases ?_ (fun a => ?_) i
  · simp only [Fin.cons_zero, LiftedPulse.gate, RawSpike.unionField, h]
  · simp only [Fin.cons_succ]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) a
    · simp only [Fin.append_left, RawSpike.unionField, h]
    · simp only [Fin.append_right, RawSpike.unionField, h]

theorem factor_readout (hd : 2 ≤ d) (j : Fin (cells r)) (a : NomBlocks P s t r j) :
    factor P H (wordsAt P s t r c) (ordered P s t r c) b j a =
    readout (tupleCube P s t r c b hb H (wordsAt P s t r c j a) hd) (secantRead d) := by
  funext T x
  have he (D : Finset V) :
      wordsAt P s t r c j a ∪ (H ∪ D) = (H ∪ wordsAt P s t r c j a) ∪ D := by
    rw [union_left_comm, union_assoc]
  simp only [factor, RawSpike.unionField, multiplier, ordered_set, input, readout,
    tupleCube, secantRead, tuple, joinFields, Fin.cons_zero, Fin.cons_succ,
    Fin.append_left, Fin.append_right, LiftedPulse.gate, atRow, step, start, Option.bind_some,
    he]

end Tuple

/-- The sole smooth scalar input is the membership of secantRead
in the fixed box family. All D-coordinate estimates are supplied
by lower-order Grades and the exact Boolean gate calculation. -/
theorem factor_mult (hd : 2 ≤ d) (hβ : 0 < β) (hK : 0 ≤ K)
    {q : ℕ} (hg : Grades A R γ β K q)
    {δ : ℝ} (hδ : δ + A.terminal ≤ γ)
    {N : ℕ} {M : ℝ} (hN : 2 ≤ N) (hM : 0 ≤ M)
    (hsec : Contour.family N (d+d+1) M true q (secantRead d))
    (hμ : ∀ j a, 0 ≤ passing P s t r E c j a)
    (h1 : ∀ j, ∑ a, passing P s t r E c j a = 1)
    (hint : ∀ y, intensity (wordsAt P s t r c) (passing P s t r E c) y ≤ K)
    (hgate : β^2*K ≤ 1)
    (hsmall : ((d+d+1 : ℕ) : ℝ)^2 * (((q : ℝ)+1) *
        (q * (Contour.size N ^ 2 * (β^2*K)))) ≤ 1 / 4)
    (b : HState V d) (hb : P.Good b) (H : Finset V)
    (hbase : baseline P s t r c ⊆ H)
    (hH : Scored.charge A.w (H ∪ (univ \ b.S)) ≤ band A R γ (q+1) + δ)
    (j : Fin (cells r)) (a : NomBlocks P s t r j) (ha : 0 < passing P s t r E c j a) :
    Mult (passing P s t r E c) β q (Contour.magnitude N (d+d+1) M ^ 2 * 4)
      (factor P H (wordsAt P s t r c) (ordered P s t r c) b j a) := by
  let U := wordsAt P s t r c j a
  let Y := tupleCube P s t r c b hb H U hd
  let Z := tuple P s t r c b hb H U
  have hcoord (i : Fin (d+d+1)) :
      readout Y (Contour.coord N i) = (fun T x => Contour.size N * Z i T x) := rfl
  have hz (i : Fin (d+d+1)) : Scoped (readout Y (Contour.coord N i)) := by
    rw [hcoord]
    intro T x y he
    exact congrArg (Contour.size N * ·) (tuple_scoped P s t r c b hb H U i T he)
  have hI : ∀ i, PositiveStack.Frozen (passing P s t r E c) q β (β^2*K) (Z i) := by
    refine join_all (Q := PositiveStack.Frozen (passing P s t r E c) q β (β^2*K)) ?_ ?_ ?_
    · exact gate_frozen (wordsAt P s t r c) b.x hμ h1 H β q (hint b.x) hK hgate
    · intro i
      have he : Scored.charge A.w ∅ ≤ 1 := by simp [Scored.charge]
      simpa only [union_empty] using frozen_child A R γ β K hK hg hδ b hb H hbase hH ∅ he i
    · exact frozen_child A R γ β K hK hg hδ b hb H hbase hH U (A.word j a ha)
  rw [factor_readout P s t r c b hb H hd j a]
  refine stable_mult hβ hμ h1 (Contour.stable hN hM true) hsec Y hz
    (mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) hK)) hsmall ?_
  intro i
  rw [hcoord]
  exact rescale_frozen (Contour.size N) (hI i) le_rfl

open HardCore.Walk (green)

/-- The smooth multiplier is no longer an assumption. The ordered
log transport hlog, the scalar secant membership hsec, and quantitative
geometry and absorption conditions still are. One amplitude beta
works simultaneously for every grade of the induction. -/
theorem columns_of_log (hd : 2 ≤ d) (hinj : P.PortInj)
    (hγ : 0 ≤ γ) (hβ : 0 < β) (hK : 0 ≤ K)
    {τ δ X W M : ℝ} {N : ℕ} (hτ : 0 ≤ τ) (hδ : δ + A.terminal ≤ γ)
    (hN : 2 ≤ N) (hM : 0 ≤ M)
    (hsec : Contour.family N (d+d+1) M true 0 (secantRead d))
    (hclock : ∀ x, 4 * τ *
      (∑ y, green G d x y * Scored.charge A.w (insert y (G.neighborFinset y))) ≤ 1)
    (hX : ∀ x, (∑ y, green G d x y *
      intensity (wordsAt P s t r c) (passing P s t r E c) y) ≤ X)
    (hint : ∀ y, intensity (wordsAt P s t r c) (passing P s t r E c) y ≤ K)
    (hsmall : ((R : ℝ)+1) * (β^2*K) ≤ 1)
    (hpert : ((d+d+1 : ℕ) : ℝ)^2 * (((R : ℝ)+1) *
        (R * (Contour.size N ^ 2 * (β^2*K)))) ≤ 1 / 4)
    (htax : ∀ q, q < R → ((cells r : ℝ) * crude (cells r) q β) *
      (2 * (Fintype.card V : ℝ) * Real.exp (-(τ * δ))) ≤ 1)
    (habs : 5*X + (Contour.magnitude N (d+d+1) M ^ 2 * 4)*(d : ℝ)^2*W + 1 ≤ K)
    (hlog : ∀ q, q < R →
      (∀ k, 1 ≤ k → k ≤ q → Integrated A R γ β K k) → Grades A R γ β K q →
      ∀ (st : HState V d) (hs : P.Good st) (H : Finset V),
        Allowed A (band A R γ (q+1)) st H →
      raw (step P) (logCost P H (wordsAt P s t r c) (ordered P s t r c)
        (passing P s t r E c) β q) (st.S.card+1) (start P st hs) ≤ W) :
    ColumnStep A R γ β K := by
  classical
  have hμ : ∀ j a, 0 ≤ passing P s t r E c j a :=
    screenLaw_nonneg (passTest P s t r E c)
      (blockLaw_nonneg (positions r) (μ := P.nomSeedLaw (rootDart s) t)
        (fun i z => (seedLaw_pos _ _ i z).le))
  have h1 : ∀ j, ∑ a, passing P s t r E c j a = 1 :=
    screenLaw_sum (passTest P s t r E c)
      (sum_blockLaw (positions r) (μ := P.nomSeedLaw (rootDart s) t)
        (fun i => sum_seedLaw _ _ i))
  have hT : 0 ≤ A.terminal :=
    (charge_nonneg A.nonneg _).trans (A.last s.x)
  have h' : δ ≤ γ + 1 := by linarith only [hδ, hT]
  have hw := mul_nonneg (sq_nonneg β) hK
  have hR : (R : ℝ)*(β^2*K) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hw).trans hsmall
  have hgate : β^2*K ≤ 1 :=
    (le_mul_of_one_le_left hw (le_add_of_nonneg_left (Nat.cast_nonneg R))).trans hsmall
  refine columns_of_transport A R γ β K hd hinj hγ hβ hK hτ h'
    (mul_nonneg (sq_nonneg _) (by norm_num)) hclock hX hR htax habs ?_ hlog
  intro q hq hg b hb _ H hbase hH j a ha _
  refine factor_mult A R γ β K hd hβ hK hg hδ hN hM hsec hμ h1 hint hgate ?_
    b hb H hbase hH j a ha
  have hq' : (q : ℝ) ≤ R := Nat.cast_le.mpr hq.le
  exact le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (add_le_add hq' le_rfl) (mul_le_mul_of_nonneg_right hq'
      (mul_nonneg (sq_nonneg _) hw)) (by positivity) (by positivity))
    (sq_nonneg _)) hpert

end CriticalCounting.ForecastLayers.Dyadic.Branch.Physical.Scored.AllStart
