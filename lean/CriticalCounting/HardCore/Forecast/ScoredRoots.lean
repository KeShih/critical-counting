import CriticalCounting.HardCore.Forecast.PhysicalRoots
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Two exponential chords on a product law

An event of mass at least exp(−b) on which the sum of independent
unit-bounded scores is at most a certifies a mean bound and an
upper-tail bound on the *original* product.  The event need not be
rectangular and no law is conditioned on it.  Null coordinate atoms
are allowed and need not satisfy a score bound.

Integration notes (review). Status: exact and sound. ProductChord proves the two opposite exponential-chord bounds of Appendix E on the unconditioned unary product. The hypotheses are: a positive event A with mass ≥ e^{−b} on which ΣX ≤ a, and X ∈ [0,1] on positive atoms only. The conclusions are (e−1)ΣE X_j ≤ e(a+b) (`profile_bound`) and ν(ΣX > e(a+b)+v) ≤ e^{−v} for every real v (`tail`). Scored.level_of_scored turns one score Certificate per positive coarse tag into PhysicalRoots.LevelInput with τ = e^{−v}. A Certificate consists of one nonnegative site weight w, per-word charge ≤ 1 on passing atoms, budgets for the baseline (initial omissions ∪ anchors) and for every closed neighbourhood, and the witness exp(−b) ≤ ν(total ≤ a). The other input is AllRoots. This supplies PositiveStack.mixed_of_frozen's bad-base mass τ by the chord argument. The content of Frozen is moved into AllRoots: a uniform bound on top_k of the unscaled hcAngle under the passing law, at every good directed state that contains the baseline erasures and whose total charge is ≤ initial + terminal + e(a+b) + v + (R−k). AllRoots is strictly stronger than RootCap and is the open analytic input (the all-start (U14) induction via RawSpike plus a physical comparison). It is not proved. Degenerate choices do not trivialize the hypotheses. By roots_of_score, every actual restarted root outside bad meets the cap. With w = 0 the cap is empty and AllRoots becomes the fully uniform root bound. With v ≤ 0, τ ≥ 1 and hpay forces D.C above the trivial penalty. Scope limits: (i) only one weight is certified. The paper bounds Σ_j b(A_j) and Σ_j G(x,A_j) for every x, and (U14) assumes polynomial G-profiles (sup_x G(x,D)) of each retained prior. Neither is expressible as a single additive charge cap, so a family version is needed: certificates w_κ sharing one witness event (ProductChord accepts any A), bad = ∃κ bad_κ, τ = Σ_κ e^{−v_κ}, and AllRoots with all caps. (ii) The witness is stated for the numerical event {total ≤ a}. A physical witness H ⊆ {total ≤ a} needs the monotonicity step. (iii) Tags failing the witness must be removed by E ≡ false (false_tag), and their live mass charged in discard. That bound is not proved. (iv) The parameter v of Certificate is unused in its fields. Closes: the Appendix E profile/exponential-chord step for one site-additive score, and the τ input of LevelInput. Still open: AllRoots, the witness and screen construction, discards, family-of-weights union bound, parameters, ForecastTheorem. No cost model.

Contributed through the Dot helper handoff resumed-forecast-20261213/hc-scored-roots (sha256 660ffcd1...); rechecked here.
-/

noncomputable section

namespace CriticalCounting.Seeds.ProductChord

open Finset Real

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
  [∀ i, Fintype (Ω i)] {μ X : ∀ i, Ω i → ℝ}

def total (X : ∀ i, Ω i → ℝ) (x : ∀ i, Ω i) : ℝ := ∑ i, X i (x i)

def profile (μ X : ∀ i, Ω i → ℝ) : ℝ := ∑ i, ∑ a, μ i a * X i a

theorem chord {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) (s : ℝ) :
    exp (s * y) ≤ 1 + (exp s - 1) * y := by
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ s)
    (sub_nonneg.mpr hy.2) hy.1 (sub_add_cancel 1 y)
  simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one] at h
  rw [mul_comm s y]
  exact h.trans_eq (by ring)

/-- Both signs use the same product and the same coordinate bounds. -/
theorem mgf (hμ : ∀ i a, 0 ≤ μ i a) (h1 : ∀ i, ∑ a, μ i a = 1)
    (hX : ∀ i a, 0 < μ i a → X i a ∈ Set.Icc (0 : ℝ) 1) (s : ℝ) :
    pexp μ (fun x => exp (s * total X x)) ≤ exp ((exp s - 1) * profile μ X) := by
  have he : (fun x => exp (s * total X x)) = fun x => ∏ i, exp (s * X i (x i)) := by
    funext x
    rw [total, mul_sum, exp_sum]
  rw [he, pexp_prod μ (fun i a => exp (s * X i a)), profile, mul_sum, exp_sum]
  refine prod_le_prod (fun i _ => sum_nonneg fun a _ =>
    mul_nonneg (hμ i a) (exp_pos _).le) (fun i _ => ?_)
  calc
    _ ≤ ∑ a, μ i a * (1 + (exp s - 1) * X i a) := by
      refine sum_le_sum fun a _ => ?_
      rcases (hμ i a).eq_or_lt with hz | hp
      · rw [← hz, zero_mul, zero_mul]
      exact mul_le_mul_of_nonneg_left (chord (hX i a hp) s) hp.le
    _ = (exp s - 1) * (∑ a, μ i a * X i a) + 1 := by
      simp only [mul_add, mul_one, sum_add_distrib, h1, mul_sum]
      rw [add_comm]
      exact congrArg (fun u : ℝ => u + 1) (sum_congr rfl fun a _ => by ring)
    _ ≤ _ := add_one_le_exp _

variable {A : (∀ i, Ω i) → Prop} [DecidablePred A] {a b : ℝ}

/-- The profile estimate holds before any reference to an upper-tail event.
For a collection of Green rows, apply it per row with the same constants. -/
theorem profile_bound (hμ : ∀ i u, 0 ≤ μ i u) (h1 : ∀ i, ∑ u, μ i u = 1)
    (hX : ∀ i u, 0 < μ i u → X i u ∈ Set.Icc (0 : ℝ) 1)
    (hA : exp (-b) ≤ pexp μ (fun x => if A x then 1 else 0))
    (ha : ∀ x, 0 < pmass μ x → A x → total X x ≤ a) :
    (exp 1 - 1) * profile μ X ≤ exp 1 * (a + b) := by
  have hneg : exp (-b + -a) ≤ exp ((exp (-1) - 1) * profile μ X) := by
    rw [exp_add]
    refine (mul_le_mul_of_nonneg_right hA (exp_pos _).le).trans (le_trans ?_ (mgf hμ h1 hX (-1)))
    unfold pexp
    rw [sum_mul]
    refine sum_le_sum fun x _ => ?_
    rcases (pmass_nonneg hμ x).eq_or_lt with hz | hp
    · rw [← hz, zero_mul, zero_mul, zero_mul]
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hp.le
    change (if A x then (1 : ℝ) else 0) * exp (-a) ≤ exp (-1 * total X x)
    by_cases h : A x
    · rw [if_pos h, one_mul, neg_one_mul]
      exact exp_le_exp.mpr (neg_le_neg (ha x hp h))
    · rw [if_neg h, zero_mul]
      exact (exp_pos _).le
  have h := mul_le_mul_of_nonneg_left (exp_le_exp.mp hneg) (exp_pos 1).le
  rw [← mul_assoc, mul_sub, ← exp_add, add_neg_cancel, exp_zero, mul_one] at h
  linarith only [h]

/-- A positive event at scale a certifies an exponential tail past
e(a+b), without dividing by the probability of any passing tag. -/
theorem tail (hμ : ∀ i u, 0 ≤ μ i u) (h1 : ∀ i, ∑ u, μ i u = 1)
    (hX : ∀ i u, 0 < μ i u → X i u ∈ Set.Icc (0 : ℝ) 1)
    (hA : exp (-b) ≤ pexp μ (fun x => if A x then 1 else 0))
    (ha : ∀ x, 0 < pmass μ x → A x → total X x ≤ a) (v : ℝ) :
    pexp μ (fun x => if exp 1 * (a+b) + v < total X x then 1 else 0) ≤ exp (-v) := by
  let t := exp 1 * (a+b) + v
  apply (mul_le_mul_iff_left₀ (exp_pos t)).mp
  rw [← exp_add, show -v + t = exp 1 * (a+b) by unfold t; ring]
  refine le_trans ?_ ((mgf hμ h1 hX 1).trans (exp_le_exp.mpr (profile_bound hμ h1 hX hA ha)))
  unfold pexp
  rw [sum_mul]
  refine sum_le_sum fun x _ => ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (pmass_nonneg hμ x)
  change (if t < total X x then (1 : ℝ) else 0) * exp t ≤ exp (1 * total X x)
  rw [one_mul]
  split
  · rename_i h
    rw [one_mul]
    exact exp_le_exp.mpr h.le
  · rw [zero_mul]
    exact (exp_pos _).le

end CriticalCounting.Seeds.ProductChord

namespace CriticalCounting.ForecastLayers.Dyadic.Branch.Physical.Scored

open Finset Seeds ProductChord Integration Fourier Chronology ForecastSwap.PositiveStack
open scoped Classical

section Charge

variable {V : Type*} [DecidableEq V] {w : V → ℝ}

/-- Site scores are normalized once so that a passing word costs at most one. -/
def charge (w : V → ℝ) (D : Finset V) : ℝ := ∑ x ∈ D, w x

omit [DecidableEq V] in
theorem charge_nonneg (hw : ∀ x, 0 ≤ w x) (D : Finset V) : 0 ≤ charge w D :=
  sum_nonneg fun x _ => hw x

omit [DecidableEq V] in
theorem charge_mono (hw : ∀ x, 0 ≤ w x) {D U : Finset V} (h : D ⊆ U) :
    charge w D ≤ charge w U :=
  sum_le_sum_of_subset_of_nonneg h (fun x _ _ => hw x)

theorem charge_union (hw : ∀ x, 0 ≤ w x) (D U : Finset V) :
    charge w (D ∪ U) ≤ charge w D + charge w U := by
  unfold charge
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (charge_nonneg hw _)

theorem charge_biUnion (hw : ∀ x, 0 ≤ w x) {ι : Type*} (T : Finset ι) (J : ι → Finset V) :
    charge w (T.biUnion J) ≤ ∑ i ∈ T, charge w (J i) := by
  induction T using Finset.induction_on with
  | empty => simp [charge]
  | @insert i T hi ih =>
    rw [biUnion_insert, sum_insert hi]
    exact (charge_union hw _ _).trans (add_le_add le_rfl ih)

end Charge

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {d : ℕ} (P : PortNumbering G d)

/-- An erased pivot has angle zero by the underlying hard-core recursion. -/
theorem probe_eq_hc {m : ℕ} {Ω : Fin m → Type*} (J : ∀ j, Ω j → Finset V)
    (st : HState V d) :
    probe G J (some st) = fun I y =>
      hcAngle G (lamC d) (st.S \ I.biUnion (fun j => J j (y j))) st.x := by
  funext I y
  let U := I.biUnion (fun j => J j (y j))
  change PortNumbering.stAngle G (lamC d) (kill U st) = hcAngle G (lamC d) (st.S \ U) st.x
  by_cases h : st.x ∈ U
  · simp [kill, h, PortNumbering.stAngle, hcAngle]
  · rw [kill, if_neg h]; rfl

/-- A real child inherits all old erasures and loses at most one entire
closed neighbourhood. Its incoming port genuinely points to the pivot. -/
theorem child_prior {s st : HState V d} {i : Fin d} (he : P.child s i = some st) :
    P.nbr st.x st.inc = some s.x ∧ (univ \ s.S) ⊆ (univ \ st.S) ∧
    (univ \ st.S) ⊆ (univ \ s.S) ∪ insert s.x (G.neighborFinset s.x) := by
  have hh : P.nbr st.x st.inc = some s.x ∧ st.S = P.childSet s i := by
    unfold PortNumbering.child at he
    cases hu : P.slotNbr s i with
    | none => rw [hu] at he; cases he
    | some u =>
      rw [hu] at he
      simp only [Option.bind_some] at he
      split at he
      · cases he
        have hadj : G.Adj s.x u := (P.adj_iff _ _).mpr ⟨s.inc.succAbove i, hu⟩
        exact ⟨P.nbr_backPort ((P.adj_iff _ _).mp hadj.symm), rfl⟩
      · cases he
  refine ⟨hh.1, ?_⟩
  rw [hh.2]
  constructor
  · intro v hv
    exact mem_sdiff.mpr ⟨mem_univ _, fun h =>
      (mem_sdiff.mp hv).2 (mem_erase.mp (mem_sdiff.mp h).1).2⟩
  · intro v hv
    by_cases h : v ∈ s.S
    · refine mem_union_right _ (mem_insert.mpr ?_)
      by_cases hx : v = s.x
      · exact Or.inl hx
      right
      have hmem : v ∈ (((P.slots s).take i).filterMap id).toFinset := by
        by_contra hn
        exact (mem_sdiff.mp hv).2 (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hx,h⟩, hn⟩)
      obtain ⟨a,ha,heq⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp hmem)
      have hm : v ∈ ((P.slots s).filterMap id).toFinset :=
        List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨a,List.mem_of_mem_take ha,heq⟩)
      obtain ⟨k,hk⟩ := (P.mem_slots_somes s v).mp hm
      rw [SimpleGraph.mem_neighborFinset]
      exact (P.adj_iff _ _).mpr ⟨s.inc.succAbove k, hk⟩
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _, h⟩)

variable (s : HState V d) (t : ℕ) (r : Fin (PortNumbering.padExp t))
  (c : Coarse P s t r)

def baseline : Finset V := (univ \ s.S) ∪ anchors P s t r (rep P s t r c)

abbrev wordsAt := erasures P s t r (rep P s t r c)

/-- The prior at a surviving restarted child, including the last slot
erasures and the deterministic omissions at the original root. -/
theorem restart_prior (x z : Words P s t r) (T : Finset (Fin (cells r)))
    {i : Fin d} {st : HState V d} (he : restart P s t r c x T z i = some st) :
    ∃ v, P.nbr st.x st.inc = some v ∧ baseline P s t r c ⊆ (univ \ st.S) ∧
      (univ \ st.S) ⊆
        (baseline P s t r c ∪ ForecastSwap.erased (wordsAt P s t r c) x T z) ∪
          insert v (G.neighborFinset v) := by
  let σ := rep P s t r c
  let D := fixed P s t r c x T z
  change (virtualState P s t σ D).bind (fun u => P.child u i) = some st at he
  unfold virtualState at he
  cases hq : P.Xs s t σ t with
  | none => rw [hq] at he; cases he
  | some q =>
    rw [hq] at he
    change P.child ⟨s.S \ D, q.1, q.2⟩ i = some st at he
    obtain ⟨hin,hmin,hmax⟩ := child_prior P he
    have hD : univ \ (s.S \ D) =
        baseline P s t r c ∪ ForecastSwap.erased (wordsAt P s t r c) x T z := by
      change univ \ (s.S \ D) =
        ((univ \ s.S) ∪ anchors P s t r σ) ∪ ForecastSwap.erased (wordsAt P s t r c) x T z
      rw [union_assoc]
      change univ \ (s.S \ D) = (univ \ s.S) ∪ D
      ext v
      simp only [mem_sdiff, mem_univ, mem_union]
      tauto
    change univ \ (s.S \ D) ⊆ _ at hmin
    change _ ⊆ univ \ (s.S \ D) ∪ insert q.1 (G.neighborFinset q.1) at hmax
    rw [hD] at hmin hmax
    exact ⟨q.1, hin, Subset.trans subset_union_left hmin, hmax⟩

def cellScore (w : V → ℝ) (j : Fin (cells r)) (u : NomBlocks P s t r j) : ℝ :=
  charge w (wordsAt P s t r c j u)

variable (E : Extra P s t r) (D : Order)

/-- One normalized score function, two deterministic budgets and a
certificate of a light base event. Only unary-supported atoms must be
individually bounded. -/
structure Certificate (v : ℝ) where
  w : V → ℝ
  a : ℝ
  b : ℝ
  initial : ℝ
  terminal : ℝ
  nonneg : ∀ y, 0 ≤ w y
  fixed : charge w (baseline P s t r c) ≤ initial
  last : ∀ y, charge w (insert y (G.neighborFinset y)) ≤ terminal
  word : ∀ j u, 0 < passing P s t r E c j u → cellScore P s t r c w j u ≤ 1
  witness : Real.exp (-b) ≤ pexp (passing P s t r E c)
    (fun x => if total (cellScore P s t r c w) x ≤ a then 1 else 0)

variable {P s t r c E} {v : ℝ}

/-- The first two budgets include the slot erasures even when k=R. -/
def reserve (A : Certificate P s t r c E v) (R k : ℕ) : ℝ :=
  A.initial + A.terminal + Real.exp 1 * (A.a + A.b) + v + ((R - k : ℕ) : ℝ)

abbrev bad (A : Certificate P s t r c E v) (x : Words P s t r) : Prop :=
  Real.exp 1 * (A.a + A.b) + v < total (cellScore P s t r c A.w) x

/-- A certificate does not include a tail estimate. It follows from two
opposite exponential chords using the same passing law. -/
theorem bad_mass (A : Certificate P s t r c E v)
    (hμ : ∀ j u, 0 ≤ passing P s t r E c j u)
    (h1 : ∀ j, ∑ u, passing P s t r E c j u = 1) :
    pexp (passing P s t r E c) (fun x => if bad A x then 1 else 0) ≤ Real.exp (-v) := by
  have hs := ProductChord.tail (X := cellScore P s t r c A.w) (a := A.a)
    (A := fun x => total (cellScore P s t r c A.w) x ≤ A.a)
    hμ h1 (fun j u hu => ⟨charge_nonneg A.nonneg _, A.word j u hu⟩)
    A.witness (fun _ _ h => h) v
  simpa only [bad] using hs

theorem active_cost (A : Certificate P s t r c E v)
    (hμ : ∀ j u, 0 ≤ passing P s t r E c j u)
    {z : Words P s t r} (hz : 0 < pmass (passing P s t r E c) z)
    (T : Finset (Fin (cells r))) :
    charge A.w (T.biUnion fun j => wordsAt P s t r c j (z j)) ≤ T.card := by
  refine (charge_biUnion A.nonneg T _).trans ?_
  calc
    _ ≤ ∑ _j ∈ T, (1 : ℝ) := by
      refine sum_le_sum fun j _ => A.word j _ ?_
      have hn : passing P s t r E c j (z j) ≠ 0 :=
        (Finset.prod_ne_zero_iff.mp hz.ne') j (mem_univ _)
      exact lt_of_le_of_ne (hμ j _) hn.symm
    _ = _ := by simp

/-- Simultaneous over deterministic prior sets and genuine directed roots;
no estimates of descendant columns or contour readouts are hidden here. -/
def AllRoots (A : Certificate P s t r c E v) (W : ℝ) : Prop :=
  ∀ k, 1 ≤ k → k ≤ D.R → ∀ st : HState V d,
    P.Good st → (∃ y, P.nbr st.x st.inc = some y) →
    baseline P s t r c ⊆ (univ \ st.S) →
    charge A.w (univ \ st.S) ≤ reserve A D.R k →
    top (passing P s t r E c) D.α k (fun I y =>
      hcAngle G (lamC d) (st.S \ I.biUnion (fun j => wordsAt P s t r c j (y j))) st.x) ≤ W

theorem roots_of_score (A : Certificate P s t r c E v)
    (hμ : ∀ j u, 0 ≤ passing P s t r E c j u)
    {W : ℝ} (hroot : AllRoots D A W) (x : Words P s t r) (hx : ¬ bad A x) :
    RootCap P s t r c E D x W := by
  intro T z hz k hk hkT i st he hg
  obtain ⟨y,hy,hmin,hmax⟩ := restart_prior P s t r c x z T he
  rw [probe_eq_hc]
  refine hroot k hk (by omega) st hg ⟨y,hy⟩ hmin ?_
  have hb : charge A.w (univ.biUnion fun j => wordsAt P s t r c j (x j)) ≤
      Real.exp 1 * (A.a+A.b) + v :=
    (charge_biUnion A.nonneg _ _).trans (le_of_not_gt hx)
  have ha : charge A.w (T.biUnion fun j => wordsAt P s t r c j (z j)) ≤
      ((D.R - k : ℕ) : ℝ) :=
    (active_cost A hμ hz T).trans (Nat.cast_le.mpr (by omega))
  have her : charge A.w (ForecastSwap.erased (wordsAt P s t r c) x T z) ≤
      Real.exp 1 * (A.a+A.b) + v + ((D.R - k : ℕ) : ℝ) :=
    (charge_union A.nonneg _ _).trans (add_le_add hb ha)
  refine (charge_mono A.nonneg hmax).trans ((charge_union A.nonneg _ _).trans ?_)
  refine (add_le_add ((charge_union A.nonneg _ _).trans (add_le_add A.fixed her))
    (A.last y)).trans_eq ?_
  unfold reserve
  ring

variable (P s t r E)

/-- Replace LevelInput's exceptional-probability and exact frozen-state
requirements by a positive event, per-word score bounds, and a uniform
physical estimate on deterministic priors of bounded score. -/
theorem level_of_scored {N : ℕ} {B W v : ℝ} (hW : 0 ≤ W)
    (hsmall : (d : ℝ)^2 * (((D.R : ℝ) + 1) * (D.R * ((Contour.size N)^2 * W))) ≤ 1 / 2)
    (hpay : (Contour.magnitude N d (Contour.common B))^2 * 2 +
      penalty (cells r) D.R D.α (Contour.magnitude N d (Contour.common B)) *
        Real.exp (-v) ≤ D.C)
    (h : ∀ c : Coarse P s t r, positive P s t r E c →
      ∃ A : Certificate P s t r c E v, AllRoots D A W) :
    LevelInput P s t r E D N B := by
  refine ⟨W, Real.exp (-v), hW, hsmall, hpay, ?_⟩
  intro c hc
  obtain ⟨A,hroot⟩ := h c hc
  have hμ : ∀ j a, 0 ≤ passing P s t r E c j a :=
    screenLaw_nonneg (passTest P s t r E c)
      (blockLaw_nonneg (positions r) (μ := P.nomSeedLaw (rootDart s) t)
        (fun i z => (seedLaw_pos _ _ i z).le))
  have h1 : ∀ j, ∑ a, passing P s t r E c j a = 1 :=
    screenLaw_sum (passTest P s t r E c)
      (sum_blockLaw (positions r) (μ := P.nomSeedLaw (rootDart s) t)
        (fun i => sum_seedLaw _ _ i))
  exact ⟨bad A, bad_mass A hμ h1, fun x _ hx => roots_of_score D A hμ hroot x hx⟩

end CriticalCounting.ForecastLayers.Dyadic.Branch.Physical.Scored
