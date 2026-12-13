import CriticalCounting.HardCore.Forecast.PositiveStack
import CriticalCounting.HardCore.Forecast.ContourFamily

/-!
# From restarted physical roots to the forecast theorem

At a fixed unary-passing product, activate new words by deleting their
emissions, without resampling the original words. A deterministic prior
at a restarted child includes the base, the opposite words already
frozen, the terminal pivot, and the appropriate earlier siblings. The
remaining mixed difference is taken at the empty set of a *fresh*
product of the original laws. Restricting that sum to sets disjoint from
the frozen words costs nothing.

The only derivative estimate requested below concerns the unscaled
hard-core angle at one surviving directed root, not a contour readout
or an ANOVA sector. The uniform physical estimate, screen selection,
exceptional mass and numerical allocation are inputs, not proved here.

Integration notes (review). Status: a conditional reduction that ends in the actual ForecastTheorem. forecast_of_root_programs : RootPrograms → ForecastTheorem (standard axioms). Proved glue: cube and scoped_coord instantiate PositiveStack.mixed_of_frozen at μ = passing P s t r E c, Y x = values c x in Contour.Cube d (field_mem), z = Contour.coord N, ℱ = Contour.family N d (common B) b and M* = Contour.magnitude N d (common B). This closes the 'instantiation / glue to BranchMixed.Mixed' items recorded in PositiveStack and ContourFamily. frozen_of_roots derives PositiveStack.Frozen, with constant (8N)²W, from RootCap. Through kept_diff, the frozen-T column of the virtual field is 8N times the unscaled empty-input difference of PortNumbering.stAngle at the restarted child st = child_i(virtualState(anchors ∪ D(x) ∪ D_T(z))), with the fresh erasures added; erasing st's pivot gives the dead state (angle 0), and missing children cost 0. LevelInput ⇒ Mixed and Program ⇒ Allocation hold for both components and for every member g of the common family. The inputs do not depend on the readout. Weight-bearing hypothesis: RootPrograms. For all d ≥ 2, B, K0 and N ≥ 2 (the proof uses only the N of Contour.common_family, so this is a harmless strengthening), there is one exponent C such that, for every graph, Good root with at most K0+1 vacancies, L ≥ 2 + log(2n+3) and t < |S|, each level r has a screen E_r and an Order D_r meeting the degree and cost budgets of BranchMixed.Allocation at h = ⌈L^C⌉, plus LevelInput. LevelInput consists of: W ≥ 0 with d²R(R+1)(8N)²W ≤ 1/2; τ with 2M*² + penalty(cells r, R, α, M*)·τ ≤ D.C; and, for each positive tag, a set bad of passing-law mass ≤ τ off which RootCap x W holds. RootCap is the paper's (I) at the empty prefix of one restarted directed root. It is required pointwise at every positive-mass frozen assignment z, with fresh words drawn from the passing law, including sets Q that meet T, for 1 ≤ k ≤ R−|T|, and with one W for all grades. The 1/k² of (I) is discarded, which costs R² instead of (log R)²; this is absorbed by α. Non-vacuity: LevelInput is trivially satisfiable with bad = ∅ and α² ≲ 1/(m d² R² N²), since top_k ≤ 4(4mα²)^k/(k!)², but then k_r ≳ mR² and h is polynomial in n. The content of RootPrograms therefore lies entirely in taking α ≥ L^{-O(1)} independent of m = cells r. Still open: RootCap. By RawSpike.root_union, with J = erasures, μ = passing, q = k−1 and F(U) = stAngle(kill U st), RootCap follows with W = α²K from a δ_∅ plus-column bound K at grade k−1. That bound must hold at every surviving restarted root, every non-bad base and every positive-mass frozen assignment, with K = L^{O(1)} independent of m. This glue lemma is not yet written in Lean. The column bound itself is (U14) at u = δ_∅ at all such starts, a column estimate at the first global launch alone is insufficient, and its proof needs the order induction (I) at lower orders together with (H1)–(H2) and (U15)–(U19). Note that K must absorb the O(1) jumps when a fresh word erases st's pivot, so a pivot-multiplicity score bound is needed at every restart. Also open: a concrete bad set (score > U) with τ ≤ e^{-Ω((R+1)L)}; screens E_r and discard bounds ((G1)–(G5), step 13); and the uniform parameter choice. Neither ForecastTheorem nor ForecastAt is proved. There is no cost model and no runtime statement.

Contributed through the Dot helper handoff resumed-forecast-20261213/hc-physical-roots (sha256 2d88d7b5...); rechecked here.
-/

noncomputable section

namespace CriticalCounting.ForecastLayers.Dyadic.Branch.Physical

open Finset Seeds Integration Fourier Chronology ForecastSwap.PositiveStack
open scoped Classical

section Grades

variable {m : ℕ} {Ω : Fin m → Type*} [∀ j, Fintype (Ω j)]
  {μ : ∀ j, Ω j → ℝ} {R k : ℕ}

/-- A positive grade of a frozen column is a subsum of the empty-column
energy at the restarted root. No conditioning on unexposed coordinates. -/
theorem grade_top (hμ : ∀ j a, 0 ≤ μ j a) (α a : ℝ) (R k : ℕ)
    (f g : Triangular.Vertex Ω) (T : Finset (Fin m)) (z : Triangular.Draw Ω)
    (he : ∀ A y, Triangular.diff f (A \ T) T (Triangular.keep T z y) =
      a * Triangular.diff g (A \ T) ∅ y) :
    Triangular.gradeCost μ (cuts m R) α f T z k ≤
      a^2 * top μ α k g := by
  let S := (Triangular.upper (cuts m R) T).filter (fun A => A.card - T.card = k)
  let F := fun Q => pexp μ (fun y =>
    (Triangular.weight α k * Triangular.diff g Q ∅ y)^2)
  have hs (A) (hA : A ∈ S) : T ⊆ A :=
    Triangular.lower_subset (mem_filter.mp (mem_filter.mp hA).1).2
  have hi : Set.InjOn (fun A => A \ T) (↑S : Set (Finset (Fin m))) := by
    intro A hA B hB h
    exact (sdiff_union_of_subset (hs A hA)).symm.trans
      ((congrArg (fun Q => Q ∪ T) h).trans (sdiff_union_of_subset (hs B hB)))
  have hu : S.image (fun A => A \ T) ⊆ (univ : Finset (Fin m)).powersetCard k := by
    intro Q hQ
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hQ
    exact mem_powersetCard.mpr ⟨subset_univ _, (card_sdiff_of_subset (hs A hA)).trans
      (mem_filter.mp hA).2⟩
  calc
    _ = a^2 * ∑ A ∈ S, F (A \ T) := by
      rw [mul_sum]
      refine sum_congr rfl fun A _ => ?_
      unfold F Triangular.fresh
      rw [← Triangular.pexp_const_mul]
      refine congrArg (pexp μ) (funext fun y => ?_)
      change (Triangular.weight α k * Triangular.diff f (A \ T) T (Triangular.keep T z y))^2 = _
      rw [he A y]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      rw [← sum_image (f := F) hi]
      exact sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ =>
        sum_nonneg fun y _ => mul_nonneg (pmass_nonneg hμ y) (sq_nonneg _))

theorem no_grade {T : Finset (Fin m)} (h : R < k + T.card)
    (μ : ∀ j, Ω j → ℝ) (α : ℝ) (f : Triangular.Vertex Ω) (z : Triangular.Draw Ω) :
    Triangular.gradeCost μ (cuts m R) α f T z k = 0 := by
  refine sum_eq_zero fun A hA => ?_
  obtain ⟨hu,hk⟩ := mem_filter.mp hA
  obtain ⟨ha,ht⟩ := mem_filter.mp hu
  have h₁ := (mem_filter.mp ha).2
  have h₂ := card_le_card (Triangular.lower_subset ht)
  omega

end Grades

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {d : ℕ} (P : PortNumbering G d)

def shrink (st : HState V d) (U : Finset V) : HState V d :=
  { st with S := st.S \ U }

/-- At a directed root, erasing its pivot gives the dead state. -/
def kill (U : Finset V) (st : HState V d) : Option (HState V d) :=
  if st.x ∈ U then none else some (shrink st U)

omit [Fintype V] [DecidableRel G.Adj] in
/-- No goodness premise on the parent. Its pivot is erased by the child step
anyway, and only the candidate slot is tested for availability. -/
theorem child_shrink (st : HState V d) (U : Finset V) (i : Fin d) :
    P.child (shrink st U) i = (P.child st i).bind (kill U) := by
  have hset : P.childSet (shrink st U) i = P.childSet st i \ U := by
    have hs : P.slots (shrink st U) = P.slots st := rfl
    unfold PortNumbering.childSet
    rw [hs]
    ext v
    simp only [shrink, mem_sdiff, mem_erase]
    tauto
  have hn : P.slotNbr (shrink st U) i = P.slotNbr st i := rfl
  unfold PortNumbering.child
  rw [hn, hset]
  cases P.slotNbr st i with
  | none => rfl
  | some v =>
    by_cases h : v ∈ P.childSet st i
    · by_cases h' : v ∈ U <;> simp [h, h', kill, shrink]
    · simp [h]

variable (G) in
/-- The unscaled physical test at a directed root. Its erasures have the
original independent word laws, not laws conditioned on avoiding st. -/
def probe {m : ℕ} {Ω : Fin m → Type*}
    (J : ∀ j, Ω j → Finset V) (o : Option (HState V d)) : Triangular.Vertex Ω :=
  fun I y => PortNumbering.stAngle G (lamC d)
    (o.bind (kill (I.biUnion fun j => J j (y j))))

theorem dead_top {m : ℕ} {Ω : Fin m → Type*} [∀ j, Fintype (Ω j)]
    (μ : ∀ j, Ω j → ℝ) (α : ℝ) (k : ℕ) (J : ∀ j, Ω j → Finset V) :
    top μ α k (probe G J (none : Option (HState V d))) = 0 := by
  simp [top, pexp, Triangular.diff, probe, PortNumbering.stAngle]

variable (s : HState V d) (t : ℕ)

def atChild (σ : P.Sd s t) (D : Finset V) (i : Fin d) :=
  (virtualState P s t σ D).bind fun st => P.child st i

theorem child_is_good (σ : P.Sd s t) (D : Finset V) (i : Fin d) {st : HState V d}
    (h : atChild P s t σ D i = some st) : P.Good st := by
  unfold atChild at h
  cases hq : virtualState P s t σ D with
  | none => rw [hq] at h; cases h
  | some u => rw [hq] at h; exact P.child_good h

theorem field_shrink (σ : P.Sd s t) (D U : Finset V) (i : Fin d) :
    field P s t σ (D ∪ U) i =
      PortNumbering.stAngle G (lamC d) ((atChild P s t σ D i).bind (kill U)) := by
  unfold field atChild virtualState
  cases P.Xs s t σ t with
  | none => rfl
  | some q =>
    have he : s.S \ (D ∪ U) = (s.S \ D) \ U := by
      ext v
      simp only [mem_sdiff, mem_union, not_or, and_assoc]
    change PortNumbering.stAngle G (lamC d) (P.child ⟨s.S \ (D ∪ U), q.1, q.2⟩ i) = _
    rw [he]
    exact congrArg (PortNumbering.stAngle G (lamC d))
      (child_shrink P ⟨s.S \ D, q.1, q.2⟩ U i)

variable (r : Fin (PortNumbering.padExp t)) (c : Coarse P s t r)

def fixed (x : Words P s t r) (T : Finset (Fin (cells r))) (z : Words P s t r) :
    Finset V :=
  let σ := rep P s t r c
  anchors P s t r σ ∪ ForecastSwap.erased (erasures P s t r σ) x T z

def restart (x : Words P s t r) (T : Finset (Fin (cells r))) (z : Words P s t r)
    (i : Fin d) : Option (HState V d) :=
  atChild P s t (rep P s t r c) (fixed P s t r c x T z) i

def cube (hd : 2 ≤ d) (x : Words P s t r) (T : Finset (Fin (cells r)))
    (y : Words P s t r) : Contour.Cube d :=
  ⟨values P s t r c x T y, field_mem P s t (rep P s t r c) hd _⟩

theorem scoped_coord (hd : 2 ≤ d) (N : ℕ) (x : Words P s t r) (i : Fin d) :
    Triangular.Scoped
      (Triangular.readout (cube P s t r c hd x) (Contour.coord N i)) := by
  intro T y z h
  let J := erasures P s t r (rep P s t r c)
  have hs : T.biUnion (fun j => J j (y j)) = T.biUnion (fun j => J j (z j)) :=
    biUnion_congr rfl (fun j hj => congrArg (J j) (h j hj))
  have he : ForecastSwap.erased J x T y = ForecastSwap.erased J x T z :=
    congrArg (fun U => (univ.biUnion fun j => J j (x j)) ∪ U) hs
  exact congrArg (fun U => Contour.size N *
    field P s t (rep P s t r c) (anchors P s t r (rep P s t r c) ∪ U) i) he

theorem kept_value (x z y : Words P s t r) (T A I : Finset (Fin (cells r)))
    (hi : I ⊆ A \ T) (i : Fin d) :
    values P s t r c x (T ∪ I) (Triangular.keep T z y) i =
      probe G (erasures P s t r (rep P s t r c)) (restart P s t r c x T z i) I y := by
  let σ := rep P s t r c
  let J := erasures P s t r σ
  have ht : T.biUnion (fun j => J j (Triangular.keep T z y j)) =
      T.biUnion (fun j => J j (z j)) :=
    biUnion_congr rfl (fun j hj => congrArg (J j) (if_pos hj))
  have hu : I.biUnion (fun j => J j (Triangular.keep T z y j)) =
      I.biUnion (fun j => J j (y j)) :=
    biUnion_congr rfl (fun j hj => congrArg (J j) (if_neg (mem_sdiff.mp (hi hj)).2))
  have he : anchors P s t r σ ∪ ForecastSwap.erased J x (T ∪ I) (Triangular.keep T z y) =
      fixed P s t r c x T z ∪ I.biUnion (fun j => J j (y j)) := by
    change anchors P s t r σ ∪ ForecastSwap.erased J x (T ∪ I) (Triangular.keep T z y) =
      (anchors P s t r σ ∪ ForecastSwap.erased J x T z) ∪ _
    unfold ForecastSwap.erased
    rw [union_biUnion, ht, hu, union_assoc, union_assoc]
  change field P s t σ
    (anchors P s t r σ ∪ ForecastSwap.erased J x (T ∪ I) (Triangular.keep T z y)) i = _
  rw [he]
  exact field_shrink P s t σ _ _ i

theorem kept_diff (hd : 2 ≤ d) (N : ℕ) (x z : Words P s t r)
    (T : Finset (Fin (cells r))) (i : Fin d) (A : Finset (Fin (cells r)))
    (y : Words P s t r) :
    Triangular.diff (Triangular.readout (cube P s t r c hd x) (Contour.coord N i))
      (A \ T) T (Triangular.keep T z y) =
      Contour.size N * Triangular.diff
        (probe G (erasures P s t r (rep P s t r c)) (restart P s t r c x T z i))
          (A \ T) ∅ y := by
  unfold Triangular.diff
  rw [mul_sum]
  refine sum_congr rfl fun I hI => ?_
  rw [empty_union]
  change _ * (Contour.size N * values P s t r c x (T ∪ I) (Triangular.keep T z y) i) = _
  rw [kept_value P s t r c x z y T A I (mem_powerset.mp hI) i, mul_left_comm]

variable (E : Extra P s t r) (D : Order)

/-- This is the only restarted-root estimate. The prior is fixed before
sampling the fresh words. It may collide with them, and k + |T| = R is
allowed. No root estimate is imposed on a missing child. -/
def RootCap (x : Words P s t r) (W : ℝ) : Prop :=
  ∀ (T : Finset (Fin (cells r))) (z : Words P s t r),
    0 < pmass (passing P s t r E c) z →
    ∀ k, 1 ≤ k → k + T.card ≤ D.R →
    ∀ (i : Fin d) (st : HState V d), restart P s t r c x T z i = some st →
    P.Good st → top (passing P s t r E c) D.α k
      (probe G (erasures P s t r (rep P s t r c)) (some st)) ≤ W

theorem frozen_of_roots (hd : 2 ≤ d) (N : ℕ)
    (hμ : ∀ j a, 0 ≤ passing P s t r E c j a)
    {W : ℝ} (hW : 0 ≤ W) (x : Words P s t r) (h : RootCap P s t r c E D x W)
    (i : Fin d) :
    Frozen (passing P s t r E c) D.R D.α ((Contour.size N)^2 * W)
      (Triangular.readout (cube P s t r c hd x) (Contour.coord N i)) := by
  intro T _ z hz k hk
  rcases le_or_gt (k + T.card) D.R with hR | hR
  · refine (grade_top hμ D.α (Contour.size N) D.R k _ _ T z
      (kept_diff P s t r c hd N x z T i)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    cases he : restart P s t r c x T z i with
    | none => rw [dead_top]; exact hW
    | some st =>
      exact h T z hz k (mem_Icc.mp hk).1 hR i st he
        (child_is_good P s t (rep P s t r c) (fixed P s t r c x T z) i he)
  · rw [no_grade hR]
    exact mul_nonneg (sq_nonneg _) hW

/-- A common unscaled grade cap on surviving physical roots. The bad
mass is evaluated under the same unary-passing product as every grade,
before the chronological selector. -/
def LevelInput (N : ℕ) (B : ℝ) : Prop :=
  ∃ W τ : ℝ, 0 ≤ W ∧
    (d : ℝ)^2 * (((D.R : ℝ) + 1) * (D.R * ((Contour.size N)^2 * W))) ≤ 1 / 2 ∧
    (Contour.magnitude N d (Contour.common B))^2 * 2 +
      penalty (cells r) D.R D.α (Contour.magnitude N d (Contour.common B)) * τ ≤ D.C ∧
    ∀ c : Coarse P s t r, positive P s t r E c →
      ∃ bad : Words P s t r → Prop,
        pexp (passing P s t r E c) (fun x => if bad x then 1 else 0) ≤ τ ∧
        ∀ x, 0 < pmass (passing P s t r E c) x → ¬ bad x → RootCap P s t r c E D x W

theorem mixed_of_roots (hd : 2 ≤ d) {N : ℕ} {B : ℝ} {g : Read d} {b : Bool}
    (hs : Triangular.StableFamily univ (Contour.coord N)
      (Contour.family N d (Contour.common B) b) (Contour.magnitude N d (Contour.common B)))
    (hg : Contour.family N d (Contour.common B) b D.R (fun u => part b (g u.val)))
    (ha : LevelInput P s t r E D N B) : Mixed P s t r E g b D := by
  obtain ⟨W,τ,hW,hsmall,hpay,hcap⟩ := ha
  intro c hc
  obtain ⟨bad,hbad,hI⟩ := hcap c hc
  have hμ : ∀ j a, 0 ≤ passing P s t r E c j a :=
    screenLaw_nonneg (passTest P s t r E c)
      (blockLaw_nonneg (positions r) (μ := P.nomSeedLaw (rootDart s) t)
        (fun i z => (seedLaw_pos _ _ i z).le))
  have h1 : ∀ j, ∑ a, passing P s t r E c j a = 1 :=
    screenLaw_sum (passTest P s t r E c)
      (sum_blockLaw (positions r) (μ := P.nomSeedLaw (rootDart s) t)
        (fun i => sum_seedLaw _ _ i))
  exact (mixed_of_frozen D.hα hμ h1 hs hg (cube P s t r c hd)
    (scoped_coord P s t r c hd N) (mul_nonneg (sq_nonneg _) hW) hsmall bad hbad
    (fun x hx hb => frozen_of_roots P s t r c E D hd N hμ hW x (hI x hx hb))).trans hpay

/-- Graph-side obligations at a single nontrivial time. The rejection cost
is charged on the original nominal seeds. Neither g nor its real projection
appears in the input. -/
def Program (N : ℕ) (B L : ℝ) (h : ℕ) : Prop :=
  ∃ (E : ∀ r, Extra P s t r) (D : Fin (PortNumbering.padExp t) → Order),
    (∀ r, LevelInput P s t r (E r) (D r) N B) ∧
    1 + ∑ r, ((D r).j + (D r).k) ≤ h ∧
    ∑ r, 2 * componentCost P s t r (E r) (D r) (max 2 B) ≤ Real.exp (-L)^2

theorem allocate (hd : 2 ≤ d) {N h : ℕ} {B L : ℝ} {g : Read d}
    (ha : Program P s t N B L h)
    (hs : ∀ b, Triangular.StableFamily univ (Contour.coord N)
      (Contour.family N d (Contour.common B) b) (Contour.magnitude N d (Contour.common B)))
    (hg : ∀ b R, Contour.family N d (Contour.common B) b R (fun u => part b (g u.val))) :
    Allocation P s t g (max 2 B) L h := by
  obtain ⟨E,D,hle,hk,hpay⟩ := ha
  exact ⟨E,D,fun r b => mixed_of_roots P s t r (E r) (D r) hd (hs b) (hg b _) (hle r),
    hk,hpay⟩

/-- Sufficient physical input, uniform over graphs and times. Its exponent
may depend on the fixed rectangle but never on the particular readout. -/
def RootPrograms : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (B : ℝ) (K0 N : ℕ), 2 ≤ N →
    ∃ C : ℝ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (P : PortNumbering G d) (s : HState V d), P.PortInj → P.Good s →
      (univ \ s.S).card ≤ K0 + 1 →
      ∀ L : ℝ, 2 + Real.log (2 * (Fintype.card V : ℝ) + 3) ≤ L →
        ∀ t < s.S.card, Program P s t N B L ⌈L ^ C⌉₊

/-- Conditional physical reduction to the actual paper forecast statement.
No cost model or construction of the physical inputs is asserted. -/
theorem forecast_of_root_programs (ha : RootPrograms) : ForecastTheorem := by
  intro d hd U B K0 ho hu
  obtain ⟨N,hN,hF⟩ := Contour.common_family hd ho hu B
  obtain ⟨C,hC⟩ := ha d hd B K0 N hN
  refine ⟨C, ?_⟩
  intro V _ _ G _ P s hinj hs hv L hL
  have hlog : 0 ≤ Real.log (2 * (Fintype.card V : ℝ) + 3) := by
    apply Real.log_nonneg
    linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V)]
  have hh : 1 ≤ ⌈L ^ C⌉₊ := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by linarith) _)
  have hp := hC V G P s hinj hs hv L hL
  refine forecast_of_mixed P s hinj hd hs L _ U B (max 2 B) hh
    (le_max_left _ _) (le_max_right _ _) hu ?_ ?_
  · intro t ht
    exact allocate P s t hd (hp t ht) (fun b => (hF b).1) (fun b => (hF b).2.1)
  · intro t ht Gf hGf
    exact allocate P s t hd (hp t ht) (fun b => (hF b).1)
      (fun b => (hF b).2.2 Gf hGf)

end CriticalCounting.ForecastLayers.Dyadic.Branch.Physical
