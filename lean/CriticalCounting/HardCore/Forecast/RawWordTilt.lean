import CriticalCounting.HardCore.Forecast.ScreenedCells

/-!
# The screened cell as a tilt of the original slot filtration

The actual raw experiment has L = min(width, t-origin) independent choices
in Fin d, and holds its last state thereafter. Missing slots and arbitrarily
many words spelling the same trajectory are retained. The tilted marginal
depends only on the trajectory; a unary seed screen need not. Its density
is bounded by 1/ξ² if the endpoint kernel and pass mass are both at least ξ.

The equality below is for arbitrary tests of the observed cell trajectory,
not for a test inspecting the unobserved seed inside a fibre. In particular
one may use the ordered log-pulse cost, forming the pulse *sum* before
the square. The raw experiment keeps its original iid slot law for centering.

Integration notes (review). Status: sound; exact bookkeeping plus one new law identity. No physical estimate, no cost model. Fix a level r, the coarse tag of σ, one cell j = [a, a+W] (W = 2^(r+1)) and an arbitrary per-block unary predicate good. (i) holds_law / rawView_mass: the padded nominal cell law 1[p a = u]·pathW(padQ t) a W p equals the image of L = min(W, t−a) iid uniform letters in Fin d, with the path held after step L. Padding, zero length and the cemetery are included. This is the only new mathematical input. (ii) domination: ξ²·P_ν(window = p) ≤ P_raw(nominal walk from the anchor = p), under 0 < ξ ≤ cellKernel and ξ ≤ screenMass_j. This is ScreenedCells.nominal_screened_cell restated as two image measures, with the end indicator dropped. (iii) transport: the fibrewise tilt `tilted` is a probability on raw slot words, ≤ ξ⁻²·slotMass pointwise, and reproduces E_ν F(window) for every real test F of cell j's window. It does not reproduce tests that inspect the seed inside a trajectory fibre. Relation to open items: this is the per-group sentence of Appendix E step 13, 'condition groups separately on the passes; density at most e^{2a'L} against their bare word laws' (ξ = e^{-a'L}), for one cell, on the nominal (erasure-ignoring) word law. Not closed: (1) the identification of these nominal raw words with the objects carrying the bare-law events (Walk runProb/stopW, SlotPath step P, PhysicalCrossing's E), and the passage to physical words with prior erasures. So the bare-to-erasure transfer recorded in D.2/D.3 (StageCount, PhysicalCrossing) is closed only on the density side. (2) PulseColumns' hlog and StageCost's hfixed: nothing is discharged. (3) Joint independence or density across cells. (4) hK (EndpointGuard glue unwritten). hpass is now dischargeable at retained tags by PassGuard.narrow_positive/ample. (5) Identification of good with internal legality and the geometric tests. (6) The corollary E_ν F ≤ ξ⁻² E_raw F for F ≥ 0 is not stated. The remark on the ordered log-pulse cost is informal: it applies only to costs that are functions of cell j's window once the prior and other cells are fixed. Contributed through the Dot handoff resumed-forecast-20261213/hc-raw-word-tilt (11 declarations, standard axioms). README needs an E row.

Contributed through the Dot helper handoff resumed-forecast-20261213/hc-raw-word-tilt (sha256 c16221d1...); rechecked here.
-/

noncomputable section

namespace CriticalCounting.ForecastLayers.Dyadic.RawWord

open Finset Seeds

section Fibre

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] [DecidableEq C]

def imageMass (μ : A → ℝ) (f : A → C) (p : C) :=
  ∑ a ∈ univ.filter (fun i => f i = p), μ a

omit [Fintype C] in
theorem imageMass_nonneg {μ : A → ℝ} (h : ∀ a, 0 ≤ μ a) (f : A → C) (p : C) :
    0 ≤ imageMass μ f p :=
  sum_nonneg fun a _ => h a

omit [Fintype C] in
theorem imageMass_eq (μ : A → ℝ) (f : A → C) (p : C) :
    imageMass μ f p = ∑ a, μ a * (if f a = p then 1 else 0) := by
  unfold imageMass
  rw [sum_filter]
  exact sum_congr rfl fun i _ => by rw [mul_ite, mul_one, mul_zero]

theorem imageMass_test (μ : A → ℝ) (f : A → C) (F : C → ℝ) :
    (∑ a, μ a * F (f a)) = ∑ p, imageMass μ f p * F p := by
  rw [← sum_fiberwise (univ : Finset A) f]
  refine sum_congr rfl fun p _ => ?_
  unfold imageMass
  rw [sum_mul]
  exact sum_congr rfl fun a ha => by rw [(mem_filter.mp ha).2]

def tilt (μ : A → ℝ) (f : A → C) (ρ : B → ℝ) (g : B → C) (b : B) :=
  ρ b * (imageMass μ f (g b) / imageMass ρ g (g b))

variable {μ : A → ℝ} {ρ : B → ℝ} {f : A → C} {g : B → C} {ξ : ℝ}

omit [Fintype C] in
theorem tilt_bounds (hμ : ∀ a, 0 ≤ μ a) (hρ : ∀ b, 0 ≤ ρ b)
    (hξ : 0 < ξ) (hdom : ∀ p, ξ^2 * imageMass μ f p ≤ imageMass ρ g p) (b : B) :
    0 ≤ tilt μ f ρ g b ∧ tilt μ f ρ g b ≤ (ξ^2)⁻¹ * ρ b := by
  have hx := imageMass_nonneg hμ f (g b)
  have hy := imageMass_nonneg hρ g (g b)
  refine ⟨mul_nonneg (hρ b) (div_nonneg hx hy), ?_⟩
  unfold tilt
  rw [mul_comm _ (ρ b)]
  refine mul_le_mul_of_nonneg_left ?_ (hρ b)
  rcases hy.eq_or_lt with hy0|hy'
  · rw [← hy0, div_zero]; exact inv_nonneg.mpr (sq_nonneg _)
  rw [div_le_iff₀ hy', ← div_eq_inv_mul, le_div_iff₀' (sq_pos_of_pos hξ)]
  exact hdom _

theorem tilt_test (hμ : ∀ a, 0 ≤ μ a) (hρ : ∀ b, 0 ≤ ρ b) (hξ : 0 < ξ)
    (hdom : ∀ p, ξ^2 * imageMass μ f p ≤ imageMass ρ g p) (F : C → ℝ) :
    (∑ a, μ a * F (f a)) = ∑ b, tilt μ f ρ g b * F (g b) := by
  rw [imageMass_test μ f F]
  unfold tilt
  simp_rw [mul_assoc]
  rw [imageMass_test ρ g (fun p => imageMass μ f p / imageMass ρ g p * F p)]
  refine sum_congr rfl fun p _ => ?_
  have h := hdom p
  rcases (imageMass_nonneg hρ g p).eq_or_lt with hp|hp
  · have hz : imageMass μ f p ≤ 0 :=
      nonpos_of_mul_nonpos_right (h.trans_eq hp.symm) (sq_pos_of_pos hξ)
    rw [le_antisymm hz (imageMass_nonneg hμ f p), ← hp, zero_mul, zero_mul]
  rw [← mul_assoc, mul_div_cancel₀ _ hp.ne']

end Fibre

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {d : ℕ} (P : PortNumbering G d)

/-- The cell draws slots only while it is a genuine transition of the trajectory. -/
def live (t a w : ℕ) := min w (t-a)

abbrev Slots (d t a w : ℕ) := Fin (live t a w) → Fin d

def slotMass {d t a w : ℕ} (_ : Slots d t a w) : ℝ :=
  ((d : ℝ)⁻¹) ^ live t a w

def follows {t a w : ℕ} (u : NState V d) (v : Slots d t a w)
    (p : ℕ → NState V d) (n : ℕ) : Prop :=
  ∀ i ≤ n, P.nomPathRec u v (min i (live t a w)) = p (a+i)

open scoped Classical in
theorem holds_law (hd : 1 ≤ d) (u : NState V d) (t a w : ℕ) (p : ℕ → NState V d) :
    (∑ v : Slots d t a w, slotMass v *
      (if follows P (t := t) (a := a) (w := w) u v p w then 1 else 0)) =
      (if p a = u then 1 else 0) * pathW (P.padQ t) a w p := by
  let L := live t a w
  let q := fun i => p (a+i)
  have hL : L ≤ w := min_le_left _ _
  have ht : L ≤ t - a := min_le_right _ _
  have hb : pathW P.nomQ 0 L q = pathW (P.padQ t) a L p := by
    unfold pathW
    refine prod_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    rw [PortNumbering.padQ, if_pos (show a+i < t by omega), zero_add]
    simp only [q, PortNumbering.nomQ, Nat.add_assoc]
  have hstep (n : ℕ) (hn : L ≤ n) (v : Slots d t a w) :
      follows P (t := t) (a := a) (w := w) u v p (n+1) ↔
      follows P (t := t) (a := a) (w := w) u v p n ∧ p (a+n) = p (a+n+1) := by
    constructor
    · intro h
      refine ⟨fun i hi => h i (by omega), ?_⟩
      have ha := h n (by omega)
      have h' := h (n+1) le_rfl
      rw [min_eq_right hn] at ha
      rw [min_eq_right (show live t a w ≤ n+1 by exact hn.trans (Nat.le_succ n)),
        ← Nat.add_assoc] at h'
      exact ha.symm.trans h'
    · rintro ⟨h,he⟩ i hi
      rcases (Nat.le_succ_iff.mp hi) with hi'|hi'
      · exact h i hi'
      subst i
      have ha := h n le_rfl
      rw [min_eq_right hn] at ha
      rw [min_eq_right (show live t a w ≤ n+1 by exact hn.trans (Nat.le_succ n))]
      exact ha.trans he
  have all (k : ℕ) (hk : L+k ≤ w) :
      (∑ v : Slots d t a w, slotMass v *
        (if follows P (t := t) (a := a) (w := w) u v p (L+k) then 1 else 0)) =
        (if p a = u then 1 else 0) * pathW (P.padQ t) a (L+k) p := by
    induction k with
    | zero =>
      have he (v : Slots d t a w) :
          follows P (t := t) (a := a) (w := w) u v p L ↔
          ∀ i ≤ L, P.nomPathRec u v i = q i := by
        constructor
        · intro h i hi
          have hi' := h i hi
          rw [min_eq_left hi] at hi'
          exact hi'
        · intro h i hi
          rw [min_eq_left hi]
          exact h i hi
      rw [Nat.add_zero, ← hb]
      simp_rw [he]
      have h := P.word_nomPath_law hd u L q L le_rfl
      unfold PortNumbering.nomLaw at h
      rw [show q 0 = p a by rfl] at h
      exact h
    | succ k ih =>
      have he := hstep (L+k) (by omega)
      have htail : ¬ a+(L+k)<t := by
        dsimp [L, live] at hk ⊢
        omega
      rw [Nat.add_succ, pathW_succ, PortNumbering.padQ, if_neg htail]
      by_cases hx : p (a+(L+k)) = p (a+(L+k)+1)
      · rw [if_pos hx, mul_one]
        simpa only [he, hx, eq_self_iff_true, and_true] using ih (by omega)
      rw [if_neg hx, mul_zero, mul_zero]
      simp only [he, hx, and_false, if_false, mul_zero, sum_const_zero]
  simpa only [Nat.add_sub_of_le hL] using all (w-L) (by omega)

section Instance

variable (s : HState V d) (t : ℕ) (r : Fin (PortNumbering.padExp t))
  (σ : P.Sd s t) (j : Fin (cells r))

abbrev Window (V : Type*) (d : ℕ) {b : ℕ} (r : Fin b) :=
  Fin (2^(r.val+1)+1) → NState V d

abbrev Draw (d t : ℕ) (r : Fin (PortNumbering.padExp t)) (j : Fin (cells r)) :=
  Slots d t (origin r j) (2^(r.val+1))

def observed (z : NomBlocks P s t r j) : Window V d r :=
  fun i => P.nomDecode (rootDart s) t (replaceBlock (positions r) σ j z) (origin r j+i.val)

def rawView (u : NState V d) (v : Draw d t r j) : Window V d r :=
  fun i => P.nomPathRec u v (min i.val (live t (origin r j) (2^(r.val+1))))

def anchor := P.nomDecode (rootDart s) t σ (origin r j)

def unfoldAt {b : ℕ} (r : Fin b) (j : Fin (cells r)) (p : Window V d r) (i : ℕ) :=
  p ⟨min (i-origin r j) (2^(r.val+1)), Nat.lt_succ_of_le (min_le_right _ _)⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem unfoldAt_eq {b : ℕ} (r : Fin b) (j : Fin (cells r)) (p : Window V d r)
    (i : ℕ) (hi : i ≤ 2^(r.val+1)) :
    unfoldAt r j p (origin r j+i) = p ⟨i,Nat.lt_succ_of_le hi⟩ := by
  unfold unfoldAt
  congr 1
  exact Fin.ext ((congrArg (fun n => min n (2^(r.val+1))) (Nat.add_sub_cancel_left _ _)).trans
    (min_eq_left hi))

theorem rawView_mass (hd : 1 ≤ d) (u : NState V d) (p : Window V d r) :
    imageMass slotMass (rawView P t r j u) p =
      (if unfoldAt r j p (origin r j) = u then 1 else 0) *
        pathW (P.padQ t) (origin r j) (2^(r.val+1)) (unfoldAt r j p) := by
  classical
  rw [imageMass_eq, ← holds_law P hd]
  refine sum_congr rfl fun v _ => congrArg (slotMass v * ·) ?_
  have he : rawView P t r j u v = p ↔
      follows P (t := t) (a := origin r j) (w := 2^(r.val+1))
        u v (unfoldAt r j p) (2^(r.val+1)) := by
    constructor
    · intro h i hi
      rw [unfoldAt_eq r j p i hi]
      exact congrFun h ⟨i,Nat.lt_succ_of_le hi⟩
    · intro h
      funext i
      have hx := h i.val (Nat.le_of_lt_succ i.isLt)
      rw [unfoldAt_eq r j p i.val (Nat.le_of_lt_succ i.isLt)] at hx
      exact hx
  exact if_congr he rfl rfl

omit [DecidableRel G.Adj] in
theorem observed_mass (μ : NomBlocks P s t r j → ℝ) (p : Window V d r) :
    imageMass μ (observed P s t r σ j) p =
      ∑ z, μ z * cellTest r σ (unfoldAt r j p) j z := by
  rw [imageMass_eq]
  refine sum_congr rfl fun z _ => congrArg (μ z * ·) ?_
  unfold cellTest
  refine if_congr ?_ rfl rfl
  constructor
  · intro h i hi
    rw [unfoldAt_eq r j p i hi]
    exact congrFun h ⟨i,Nat.lt_succ_of_le hi⟩
  · intro h
    funext i
    have hx := h i.val (Nat.le_of_lt_succ i.isLt)
    rw [unfoldAt_eq r j p i.val (Nat.le_of_lt_succ i.isLt)] at hx
    exact hx

variable (good : ∀ i, NomBlocks P s t r i → Prop) [∀ i, DecidablePred (good i)]

/-- The factor for the start is retained even on impossible paths. -/
theorem domination (hd : 1 ≤ d) {ξ : ℝ} (hξ : 0 < ξ)
    (hK : ξ ≤ cellKernel P s t r σ j)
    (hpass : ξ ≤ screenMass (rawBlocks P s t r) good j) (p : Window V d r) :
    ξ^2 * imageMass (screenLaw (rawBlocks P s t r) good j) (observed P s t r σ j) p ≤
      imageMass slotMass (rawView P t r j (anchor P s t r σ j)) p := by
  have hμ : ∀ i z, 0 ≤ rawBlocks P s t r i z :=
    blockLaw_nonneg (positions r) (μ := P.nomSeedLaw (rootDart s) t)
      (fun i z => (seedLaw_pos _ _ i z).le)
  rw [rawView_mass P t r j hd, observed_mass]
  let q := unfoldAt r j p
  refine (screen_kernel_dom good hμ j (cellTest r σ q j) (cellTest_nonneg r σ q j)
    hξ.le hK hpass).trans ?_
  refine (le_of_eq (nominal_block_law P hd s t r j σ q).2).trans ?_
  apply mul_le_mul_of_nonneg_right _ (pathW_nonneg (P.padQ_nonneg t) _ _ _)
  unfold anchor
  dsimp [q]
  split_ifs with h h' h''
  · exact le_rfl
  · exact False.elim (h' h.1)
  · exact zero_le_one
  · exact le_rfl

def tilted : Draw d t r j → ℝ :=
  tilt (screenLaw (rawBlocks P s t r) good j) (observed P s t r σ j)
    slotMass (rawView P t r j (anchor P s t r σ j))

/-- The fresh cell can be sampled under this density on unconditioned
slot words, with its full law recovered on every trajectory test. -/
theorem transport (hd : 1 ≤ d) {ξ : ℝ} (hξ : 0 < ξ)
    (hK : ξ ≤ cellKernel P s t r σ j)
    (hpass : ξ ≤ screenMass (rawBlocks P s t r) good j) :
    (∀ v, 0 ≤ tilted P s t r σ j good v ∧
      tilted P s t r σ j good v ≤ (ξ^2)⁻¹ * slotMass v) ∧
    (∀ F : Window V d r → ℝ,
      (∑ z, screenLaw (rawBlocks P s t r) good j z * F (observed P s t r σ j z)) =
        ∑ v, tilted P s t r σ j good v * F (rawView P t r j (anchor P s t r σ j) v)) ∧
    (∑ v, tilted P s t r σ j good v) = 1 := by
  have hμ := screenLaw_nonneg (μ := rawBlocks P s t r) good
    (blockLaw_nonneg (positions r) (μ := P.nomSeedLaw (rootDart s) t)
      (fun i z => (seedLaw_pos _ _ i z).le)) j
  have hρ : ∀ v : Draw d t r j, 0 ≤ slotMass v := fun v =>
    pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg d)) _
  have hdom := domination P s t r σ j good hd hξ hK hpass
  have hf := tilt_test hμ hρ hξ hdom
  refine ⟨tilt_bounds hμ hρ hξ hdom, hf, ?_⟩
  have h := hf (fun _ => 1)
  simp only [mul_one] at h
  exact h.symm.trans (screenLaw_sum good
    (sum_blockLaw (positions r) (μ := P.nomSeedLaw (rootDart s) t)
      (fun i => sum_seedLaw _ _ i)) j)

end Instance

end CriticalCounting.ForecastLayers.Dyadic.RawWord
