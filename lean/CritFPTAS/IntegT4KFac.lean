import CritFPTAS.IntegT4KLoc
import CritFPTAS.IntegT4Tensor

/-!
# Satisfiability of `ContactIntSpecT`, KD part 2: joint tables and their factorization (round 2)

Design: `formalization/reports/I4-design.md` (§3 KD-3, KD-4; R2).

* `substTab 𝔗 s ℓs` — **letter substitution**: the trials at time `s` are drawn as at the letter
  `ℓs` ("Any other child occurrence has the same old prefix and its own specified letter").
* `mkJ 𝔗U 𝔗R …` — a joint term on `𝔗U.append 𝔗R` whose known matrices read the reports of `𝔗R`
  (`KMats`: time, dart, letter, list of known reports).
* **Factorization** (`tableAgg_joint`, `readFn_joint`): the joint aggregate is the tensor
  `tmix (known aggregate) (unknown aggregate)`, so the joint reading is the product of the unknown
  reading (with the identity above `hU`) and the known reading.  The unknown trials and the known
  trials are independent; the law of the joint trials factors (`prod_law_append`).
* **Ball decoding** (`decKey_eq`): the ball read of radius `rt + 2` at a live history determines
  the local key (view of radius `rt` and live letters), hence the local data `locOf`.
* `sched` — the known schedule (known product below the special layer `s₀`; at `s₀` the local
  coefficient decoded from the ball report, times the known matrix at the letter `ℓs` or the
  identity; identity above), and `specTerm` — the joint term built from it.
* Value lemmas: `val_specTerm_A0` (no special layer), `val_specTerm_A` (`hU = s₀`, one extra
  layer), `val_specTerm_B` (`hU = s₀ + 1`).
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS

namespace I4

open Finset
open scoped RealInnerProductSpace

variable {d : ℕ}

/-! ## Letter substitution -/

section Subst

variable {V : Type*}

/-- **Letter substitution at time `s`**: the trials at time `s` are drawn as at the letter `ℓs`,
whatever the actual letter (all other times unchanged). -/
def substTab (𝔗 : PublicTable V d) (s : ℕ) (ℓs : Letter d) : PublicTable V d where
  k := 𝔗.k
  supp := fun i j p c ℓ => 𝔗.supp i j p c (if j = s then ℓs else ℓ)
  law := fun i j p c ℓ => 𝔗.law i j p c (if j = s then ℓs else ℓ)
  law_nonneg := fun i j p c _ T => 𝔗.law_nonneg i j p c _ T
  law_supp := fun i j p c _ T h => 𝔗.law_supp i j p c _ T h
  law_sum := fun i j p c _ => 𝔗.law_sum i j p c _

variable [DecidableEq V]

/-- A table step reads the matrices only at the time of the history. -/
theorem tableStep_congr_time (P : DirectedProblem V d) (𝔗 : PublicTable V d) {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {N N' : TableMats V d 𝔗.k E} {t : ℕ}
    (h : ∀ p c ℓ o, N t p c ℓ o = N' t p c ℓ o) (w : Word d t) (ℓ : Letter d) :
    tableStep P 𝔗 N w ℓ = tableStep P 𝔗 N' w ℓ := by
  unfold tableStep
  cases P.run w with
  | none => rfl
  | some st => simp only [h]

theorem tableStep_substTab_ne (P : DirectedProblem V d) (𝔗 : PublicTable V d) {s : ℕ}
    {ℓs : Letter d} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (N : TableMats V d 𝔗.k E) {t : ℕ} (w : Word d t) (ℓ : Letter d) (ht : t ≠ s) :
    tableStep P (substTab 𝔗 s ℓs) N w ℓ = tableStep P 𝔗 N w ℓ := by
  unfold tableStep
  cases P.run w with
  | none => rfl
  | some st =>
    simp only [substTab, ht, if_false]
    rfl

end Subst

/-! ## Lists of reports -/

theorem ofFn_take_castAdd {α : Type*} {m n : ℕ} (o : Fin (m + n) → α) :
    (List.ofFn o).take m = List.ofFn (fun i => o (Fin.castAdd n i)) := by
  conv_lhs => rw [← Fin.append_castAdd_natAdd (f := o)]
  rw [List.ofFn_fin_append, List.take_left' (List.length_ofFn)]

theorem ofFn_drop_natAdd {α : Type*} {m n : ℕ} (o : Fin (m + n) → α) :
    (List.ofFn o).drop m = List.ofFn (fun j => o (Fin.natAdd m j)) := by
  conv_lhs => rw [← Fin.append_castAdd_natAdd (f := o)]
  rw [List.ofFn_fin_append, List.drop_left' (List.length_ofFn)]

theorem report_append {V : Type*} [DecidableEq V] (P : DirectedProblem V d) {m n t : ℕ}
    (w : Word d t) (A : Fin m → List V) (B : Fin n → List V) :
    P.report w (Fin.append A B) = Fin.append (P.report w A) (P.report w B) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · simp [DirectedProblem.report]
  · simp [DirectedProblem.report]

/-! ## The tensor of a known vector and an unknown vector -/

section Tmix

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `y ⊗ z ∈ ℓ²(Fin r; E)` for a real vector `y` and `z ∈ E`. -/
noncomputable def tmix {r : ℕ} (y : EuclideanSpace ℝ (Fin r)) (z : E) : TSp E r :=
  WithLp.toLp 2 (fun p => y p • z)

theorem tvec_eq_tmix {r : ℕ} (u : E) (x : Fin r → ℚ) : tvec u x = tmix (ratVec x) u := rfl

theorem ratOp_apply' {r : ℕ} (A : Matrix (Fin r) (Fin r) ℚ) (y : EuclideanSpace ℝ (Fin r))
    (p : Fin r) : ratOp A y p = ∑ q, ((A p q : ℚ) : ℝ) * y q := by
  simp [ratOp, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]

theorem tensorOp_tmix {r : ℕ} (T : E →L[ℝ] E) (A : Matrix (Fin r) (Fin r) ℚ)
    (y : EuclideanSpace ℝ (Fin r)) (z : E) :
    tensorOp T A (tmix y z) = tmix (ratOp A y) (T z) := by
  refine PiLp.ext fun p => ?_
  show tensorOp T A (tmix y z) p = (ratOp A y) p • T z
  rw [I4.tensorOp_apply, ratOp_apply', Finset.sum_smul]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [tmix, PiLp.toLp_apply, map_smul, smul_smul]

theorem tmix_sum {r : ℕ} {α β : Type*} (s : Finset α) (s' : Finset β) (f : α → ℝ)
    (Y : α → EuclideanSpace ℝ (Fin r)) (g : β → ℝ) (Z : β → E) :
    tmix (∑ b ∈ s, f b • Y b) (∑ a ∈ s', g a • Z a) =
      ∑ a ∈ s', ∑ b ∈ s, (g a * f b) • tmix (Y b) (Z a) := by
  refine PiLp.ext fun p => ?_
  simp only [tmix, PiLp.toLp_apply]
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
    PiLp.toLp_apply, smul_eq_mul]
  rw [Finset.sum_smul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [smul_smul, smul_smul]
  congr 1
  ring

theorem inner_tvec_tmix {r : ℕ} (v : E) (x : Fin r → ℚ) (y : EuclideanSpace ℝ (Fin r)) (z : E) :
    ⟪tvec v x, tmix y z⟫ = ⟪v, z⟫ * ⟪ratVec x, y⟫ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [tvec, tmix, ratVec, PiLp.toLp_apply, real_inner_smul_left, real_inner_smul_right]
  simp
  ring

end Tmix

/-! ## Joint terms on `𝔗U.append 𝔗R` and their factorization -/

/-- Known matrices: a rational matrix for every time, dart, letter and list of known reports. -/
abbrev KMats (V : Type) (d r : ℕ) :=
  ℕ → Option V → V → Letter d → List (TrialReport V d) → Matrix (Fin r) (Fin r) ℚ

section Joint

variable {V : Type} [DecidableEq V]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **A joint term on `𝔗U.append 𝔗R`** whose known matrices read the reports of `𝔗R`. -/
def mkJ (𝔗U 𝔗R : PublicTable V d) (hU h r : ℕ) (AR : KMats V d r) (abits : ℕ)
    (uK vK : Fin r → ℚ) (σ : ℚ) : JTerm V d :=
  ⟨𝔗U.append 𝔗R, 𝔗U.k, hU, h, r, fun κ => AR κ.1 κ.2.1 κ.2.2.1 κ.2.2.2.1 (κ.2.2.2.2.drop 𝔗U.k),
    abits, uK, vK, σ⟩

/-- The joint operators of `mkJ`, written with the plain width `r`. -/
noncomputable def jops (kU hU : ℕ) {r : ℕ} (AR : KMats V d r) (M : TKey V d → E →L[ℝ] E)
    (κ : TKey V d) : TSp E r →L[ℝ] TSp E r :=
  tensorOp (if κ.1 < hU then M (κ.1, κ.2.1, κ.2.2.1, κ.2.2.2.1, κ.2.2.2.2.take kU)
      else ContinuousLinearMap.id ℝ E)
    (AR κ.1 κ.2.1 κ.2.2.1 κ.2.2.2.1 (κ.2.2.2.2.drop kU))

theorem val_mkJ (P : DirectedProblem V d) (𝔗U 𝔗R : PublicTable V d) (hU h r : ℕ)
    (AR : KMats V d r) (abits : ℕ) (uK vK : Fin r → ℚ) (σ : ℚ) (M : TKey V d → E →L[ℝ] E)
    (u v : E) :
    (mkJ 𝔗U 𝔗R hU h r AR abits uK vK σ).val P M u v =
      (σ : ℝ) * liveInt P (𝔗U.append 𝔗R) h (tvec u uK) (tvec v vK) (jops 𝔗U.k hU AR M) := rfl

/-- The known matrices as table matrices on `EuclideanSpace ℝ (Fin r)`. -/
noncomputable def kMatsE {r k : ℕ} (AR : KMats V d r) :
    TableMats V d k (EuclideanSpace ℝ (Fin r)) :=
  fun j p c ℓ o => ratOp (AR j p c ℓ (List.ofFn o))

/-- The unknown's operators, with the identity from layer `hU` on. -/
noncomputable def MU (M : TKey V d → E →L[ℝ] E) (hU : ℕ) : TKey V d → E →L[ℝ] E :=
  fun κ => if κ.1 < hU then M κ else ContinuousLinearMap.id ℝ E

theorem take_report_append (P : DirectedProblem V d) (𝔗U 𝔗R : PublicTable V d) {t : ℕ}
    (w : Word d t) (A : Fin 𝔗U.k → List V) (B : Fin 𝔗R.k → List V) :
    List.take 𝔗U.k (List.ofFn (P.report w (Fin.append A B) :
      Fin (𝔗U.append 𝔗R).k → TrialReport V d)) = List.ofFn (P.report w A) := by
  have h := ofFn_take_castAdd (m := 𝔗U.k) (n := 𝔗R.k) (P.report w (Fin.append A B))
  refine h.trans ?_
  congr 1
  funext i
  simp [DirectedProblem.report]

theorem drop_report_append (P : DirectedProblem V d) (𝔗U 𝔗R : PublicTable V d) {t : ℕ}
    (w : Word d t) (A : Fin 𝔗U.k → List V) (B : Fin 𝔗R.k → List V) :
    List.drop 𝔗U.k (List.ofFn (P.report w (Fin.append A B) :
      Fin (𝔗U.append 𝔗R).k → TrialReport V d)) = List.ofFn (P.report w B) := by
  have h := ofFn_drop_natAdd (m := 𝔗U.k) (n := 𝔗R.k) (P.report w (Fin.append A B))
  refine h.trans ?_
  congr 1
  funext i
  simp [DirectedProblem.report]

/-- **One joint step factors.** -/
theorem tableStep_joint (P : DirectedProblem V d) (𝔗U 𝔗R : PublicTable V d) (hU : ℕ) {r : ℕ}
    (AR : KMats V d r) (M : TKey V d → E →L[ℝ] E)
    {t : ℕ} (w : Word d t) (ℓ : Letter d) (y : EuclideanSpace ℝ (Fin r)) (z : E) :
    tableStep P (𝔗U.append 𝔗R) (toTM (jops 𝔗U.k hU AR M) (𝔗U.append 𝔗R).k) w ℓ (tmix y z) =
      tmix (tableStep P 𝔗R (kMatsE AR) w ℓ y) (tableStep P 𝔗U (toTM (MU M hU) 𝔗U.k) w ℓ z) := by
  unfold tableStep
  rcases hr : P.run w with _ | st
  · rfl
  · simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply]
    rw [PublicTable.append_supp_eval]
    refine (sum_piFinset_append (m := 𝔗U.k) (n := 𝔗R.k) _ _ (fun T =>
      (∏ i : Fin (𝔗U.append 𝔗R).k, ((𝔗U.append 𝔗R).law i t st.pred st.cur ℓ (T i) : ℝ)) •
        (toTM (jops 𝔗U.k hU AR M) (𝔗U.append 𝔗R).k t st.pred st.cur ℓ
          (P.report w T)) (tmix y z))).trans ?_
    simp only [PublicTable.prod_law_append]
    rw [tmix_sum]
    refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
    congr 1
    simp only [toTM, jops]
    rw [take_report_append, drop_report_append, tensorOp_tmix]
    rfl

/-- **The joint aggregate is the tensor of the known and the unknown aggregates.** -/
theorem tableAgg_joint (P : DirectedProblem V d) (𝔗U 𝔗R : PublicTable V d) (hU : ℕ) {r : ℕ}
    (AR : KMats V d r) (uK : Fin r → ℚ) (M : TKey V d → E →L[ℝ] E) (u : E) :
    ∀ (j : ℕ) (w : Word d j),
    tableAgg P (𝔗U.append 𝔗R) (tvec u uK) (toTM (jops 𝔗U.k hU AR M) (𝔗U.append 𝔗R).k) j w =
      tmix (tableAgg P 𝔗R (ratVec uK) (kMatsE AR) j w)
        (tableAgg P 𝔗U u (toTM (MU M hU) 𝔗U.k) j w)
  | 0, _ => rfl
  | j + 1, w => by
    have ih := tableAgg_joint P 𝔗U 𝔗R hU AR uK M u j (Fin.tail w)
    simp only [tableAgg]
    rw [ih, tableStep_joint]

/-- **The joint reading is the product of the unknown and the known readings.** -/
theorem readFn_joint (P : DirectedProblem V d) (𝔗U 𝔗R : PublicTable V d) (hU : ℕ) {r : ℕ}
    (AR : KMats V d r) (uK vK : Fin r → ℚ) (M : TKey V d → E →L[ℝ] E)
    (u v : E) (j : ℕ) (w : Word d j) :
    readFn P (𝔗U.append 𝔗R) (tvec u uK) (tvec v vK) (jops 𝔗U.k hU AR M) j w =
      ⟪v, tableAgg P 𝔗U u (toTM (MU M hU) 𝔗U.k) j w⟫ *
        ⟪ratVec vK, tableAgg P 𝔗R (ratVec uK) (kMatsE AR) j w⟫ := by
  unfold readFn
  rw [tableAgg_joint, inner_tvec_tmix]

/-- Below `hU` the unknown runs its own matrices. -/
theorem tableAgg_MU_le (P : DirectedProblem V d) (𝔗U : PublicTable V d)
    (M : TKey V d → E →L[ℝ] E) (hU : ℕ) (u : E) :
    ∀ (j : ℕ), j ≤ hU → ∀ w : Word d j,
      tableAgg P 𝔗U u (toTM (MU M hU) 𝔗U.k) j w = tableAgg P 𝔗U u (toTM M 𝔗U.k) j w
  | 0, _, _ => rfl
  | j + 1, hj, w => by
    rw [tableAgg, tableAgg, tableAgg_MU_le P 𝔗U M hU u j (by omega)]
    congr 1
    refine tableStep_congr_time P 𝔗U (fun p c ℓ o => ?_) _ _
    simp only [toTM, MU, show j < hU by omega, if_true]

/-- The layer `hU` of the unknown is the identity. -/
theorem tableAgg_MU_succ (P : DirectedProblem V d) (𝔗U : PublicTable V d)
    (M : TKey V d → E →L[ℝ] E) (hU : ℕ) (u : E) (w : Word d (hU + 1)) :
    tableAgg P 𝔗U u (toTM (MU M hU) 𝔗U.k) (hU + 1) w =
      tableAgg P 𝔗U u (toTM (MU M hU) 𝔗U.k) hU (Fin.tail w) := by
  rw [tableAgg]
  rw [tableStep_congr_time P 𝔗U (N' := fun _ _ _ _ _ => ContinuousLinearMap.id ℝ E)
    (fun p c ℓ o => by simp [toTM, MU]), tableStep_const_id]
  rfl

end Joint

/-! ## Decoding the local key from the ball read -/

section Decode

variable {V : Type} [DecidableEq V]

/-- The local key decoded from a ball report (current vertex `cur`, arrival `p`). -/
def decKey (P : DirectedProblem V d) (rt : ℕ) (p : Option V) (cur : V) (o : TrialReport V d) :
    BallView d rt × (Letter d → Bool) :=
  locKey P rt ⟨P.decodeR o, cur, p⟩

variable [Fintype V]

/-- **The ball read of radius `rt + 2` determines the local key** at every live history. -/
theorem decKey_eq (P : DirectedProblem V d) {rt Rb : ℕ} (hRb : rt + 2 ≤ Rb) {t : ℕ}
    (w : Word d t) {st : WalkState V} (hst : P.run w = some st) :
    decKey P rt st.pred st.cur ((P.gsBall Rb st.cur).toList.map fun a => (a, P.pastType w a)) =
      locKey P rt st := by
  have I := P.run_inv w st hst
  unfold decKey locKey
  refine Prod.ext ?_ (funext fun ℓ => ?_)
  · exact P.decodeView_eq w hst (by omega)
  · simp only []
    unfold DirectedProblem.step
    rcases hs : P.slots st.cur st.pred (ℓ.1 ℓ.2) with _ | u
    · rfl
    · simp only []
      have hiff : u ∈ P.decodeR ((P.gsBall Rb st.cur).toList.map fun a => (a, P.pastType w a)) ↔
          u ∈ st.R := by
        by_cases huS : u ∈ P.S
        · have hadj : P.GS.Adj st.cur u :=
            ⟨(P.slot_adj _ _ _ _ hs).1, I.sub I.cur_mem, huS⟩
          have hu : u ∈ P.gsBall (0 + 1) st.cur :=
            P.mem_gsBall_succ_of_adj (P.mem_gsBall_self 0 st.cur) hadj
          exact P.mem_decodeR_iff w hst (r := 1) (by omega) hu
        · exact ⟨fun h => absurd (P.decodeR_subset _ h) huS, fun h => absurd (I.sub h) huS⟩
      by_cases hu : u ∈ st.R
      · simp [hu, hiff.2 hu]
      · simp [hu, mt hiff.1 hu]

end Decode

/-! ## The known schedule and its joint term -/

section Sched

variable {V : Type} [DecidableEq V]

/-- **The known schedule**: below the special layer `s₀` the known product's matrices (on the first
`kK` reports); at `s₀` the rational coefficient `spec` of the local key decoded from the ball
report (the report after the first `kK`) and the actual letter, times the known matrix at the
substituted letter `ℓs` (`useStep`) or the identity; above `s₀` the identity. -/
def sched (P : DirectedProblem V d) (rt kK : ℕ) (c : CPRepT V d) (s₀ : ℕ) (ℓs : Letter d)
    (useStep : Bool) (spec : BallView d rt × (Letter d → Bool) → Letter d → ℚ) :
    KMats V d c.r :=
  fun j p cur ℓ rest =>
    if j < s₀ then c.mat (j, p, cur, ℓ, rest.take kK)
    else if j = s₀ then
      spec (decKey P rt p cur ((rest.drop kK).headD [])) ℓ •
        (bif useStep then c.mat (j, p, cur, ℓs, rest.take kK) else 1)
    else 1

variable [Fintype V]

/-- The known table: the known product's table with the letter substituted at `s₀`, followed by
the ball read. -/
noncomputable abbrev kTab (P : DirectedProblem V d) (Rb : ℕ) (𝔗K : PublicTable V d) (s₀ : ℕ)
    (ℓs : Letter d) : PublicTable V d :=
  (substTab 𝔗K s₀ ℓs).append (PublicTable.ballRead P Rb)

/-- **The joint term with the known schedule.** -/
noncomputable def specTerm (P : DirectedProblem V d) (rt Rb : ℕ) (𝔗U 𝔗K : PublicTable V d)
    (hU h : ℕ) (c : CPRepT V d) (s₀ : ℕ) (ℓs : Letter d) (useStep : Bool)
    (spec : BallView d rt × (Letter d → Bool) → Letter d → ℚ) (abits : ℕ) (σ : ℚ) :
    JTerm V d :=
  mkJ 𝔗U ((substTab 𝔗K s₀ ℓs).append (PublicTable.ballRead P Rb)) hU h c.r
    (sched P rt (substTab 𝔗K s₀ ℓs).k c s₀ ℓs useStep spec) abits c.u c.v σ

theorem ratOp_smul {r : ℕ} (q : ℚ) (A : Matrix (Fin r) (Fin r) ℚ) :
    ratOp (q • A) = (q : ℝ) • ratOp A := by
  ext x p
  simp only [FunLike.coe_smul, Pi.smul_apply, PiLp.smul_apply, ratOp_apply', smul_eq_mul,
    Matrix.smul_apply, Rat.cast_mul, Finset.mul_sum, mul_assoc]

/-- Below the special layer the known side runs the known product. -/
theorem kStep_lt (P : DirectedProblem V d) (rt Rb : ℕ) (𝔗K : PublicTable V d) (c : CPRepT V d)
    (s₀ : ℕ) (ℓs : Letter d) (useStep : Bool)
    (spec : BallView d rt × (Letter d → Bool) → Letter d → ℚ) {j : ℕ} (hj : j < s₀)
    (w : Word d j) (ℓ : Letter d) :
    tableStep P ((substTab 𝔗K s₀ ℓs).append (PublicTable.ballRead P Rb))
        (kMatsE (sched P rt (substTab 𝔗K s₀ ℓs).k c s₀ ℓs useStep spec)) w ℓ =
      tableStep P 𝔗K (toTM c.ops 𝔗K.k) w ℓ := by
  have h1 := tableStep_congr_time P ((substTab 𝔗K s₀ ℓs).append (PublicTable.ballRead P Rb))
    (N := kMatsE (sched P rt (substTab 𝔗K s₀ ℓs).k c s₀ ℓs useStep spec))
    (N' := TableMats.liftLeft (substTab 𝔗K s₀ ℓs) (PublicTable.ballRead P Rb)
      (toTM c.ops (substTab 𝔗K s₀ ℓs).k))
    (fun p cur ℓ' o => ?_) w ℓ
  · exact h1.trans ((tableStep_liftLeft P _ _ _ w ℓ).trans
      (tableStep_substTab_ne P 𝔗K _ w ℓ (by omega)))
  · show ratOp (sched P rt (substTab 𝔗K s₀ ℓs).k c s₀ ℓs useStep spec j p cur ℓ' (List.ofFn o)) =
      ratOp (c.mat (j, p, cur, ℓ', List.ofFn (fun i => o (Fin.castAdd (PublicTable.ballRead P Rb).k i))))
    simp only [sched, hj, if_true]
    exact congrArg (fun L => ratOp (c.mat (j, p, cur, ℓ', L)))
      (ofFn_take_castAdd (m := (substTab 𝔗K s₀ ℓs).k) (n := (PublicTable.ballRead P Rb).k) o)

/-- **The special layer**: the decoded local coefficient times the known step at `ℓs` (or the
identity). -/
theorem kStep_eq (P : DirectedProblem V d) {rt Rb : ℕ} (hRb : rt + 2 ≤ Rb)
    (𝔗K : PublicTable V d) (c : CPRepT V d) (s₀ : ℕ) (ℓs : Letter d) (useStep : Bool)
    (spec : BallView d rt × (Letter d → Bool) → Letter d → ℚ) (w : Word d s₀)
    {st : WalkState V} (hst : P.run w = some st) (ℓ : Letter d) :
    tableStep P ((substTab 𝔗K s₀ ℓs).append (PublicTable.ballRead P Rb))
        (kMatsE (sched P rt (substTab 𝔗K s₀ ℓs).k c s₀ ℓs useStep spec)) w ℓ =
      ((spec (locKey P rt st) ℓ : ℚ) : ℝ) •
        (bif useStep then tableStep P 𝔗K (toTM c.ops 𝔗K.k) w ℓs
          else ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin c.r))) := by
  have hkey0 : ∀ A : Fin (substTab 𝔗K s₀ ℓs).k → List V,
      sched P rt (substTab 𝔗K s₀ ℓs).k c s₀ ℓs useStep spec s₀ st.pred st.cur ℓ
        (List.ofFn (P.report w (Fin.append A
          (fun _ : Fin (PublicTable.ballRead P Rb).k => (P.gsBall Rb st.cur).toList)) :
          Fin ((substTab 𝔗K s₀ ℓs).append (PublicTable.ballRead P Rb)).k → TrialReport V d)) =
      spec (locKey P rt st) ℓ •
        (bif useStep then c.mat (s₀, st.pred, st.cur, ℓs, List.ofFn (P.report w A)) else 1) := by
    intro A
    have hb : (List.ofFn (P.report w
        (fun _ : Fin (PublicTable.ballRead P Rb).k => (P.gsBall Rb st.cur).toList))).headD [] =
        (P.gsBall Rb st.cur).toList.map fun a => (a, P.pastType w a) := by
      show (List.ofFn (P.report (k := 1) w (fun _ => (P.gsBall Rb st.cur).toList))).headD [] = _
      simp [List.ofFn_succ, DirectedProblem.report]
    simp only [sched, lt_irrefl, if_false, if_true]
    rw [take_report_append, drop_report_append, hb, decKey_eq P hRb w hst]
  have hkey : ∀ A : Fin (substTab 𝔗K s₀ ℓs).k → List V,
      sched P rt (substTab 𝔗K s₀ ℓs).k c s₀ ℓs useStep spec s₀ st.pred st.cur ℓ
        (List.ofFn (P.report w (Fin.append A
          (fun _ : Fin (PublicTable.ballRead P Rb).k => (P.gsBall Rb st.cur).toList)) :
          Fin ((substTab 𝔗K s₀ ℓs).k + (PublicTable.ballRead P Rb).k) → TrialReport V d)) =
      spec (locKey P rt st) ℓ •
        (bif useStep then c.mat (s₀, st.pred, st.cur, ℓs, List.ofFn (P.report w A)) else 1) :=
    hkey0
  unfold tableStep
  rw [hst]
  simp only []
  rw [PublicTable.append_supp_eval]
  refine (sum_piFinset_append (m := (substTab 𝔗K s₀ ℓs).k) (n := (PublicTable.ballRead P Rb).k)
    _ _ (fun T =>
      (∏ i : Fin ((substTab 𝔗K s₀ ℓs).append (PublicTable.ballRead P Rb)).k,
        (((substTab 𝔗K s₀ ℓs).append (PublicTable.ballRead P Rb)).law i s₀ st.pred st.cur ℓ
          (T i) : ℝ)) •
        kMatsE (sched P rt (substTab 𝔗K s₀ ℓs).k c s₀ ℓs useStep spec) s₀ st.pred st.cur ℓ
          (P.report w T))).trans ?_
  have hball : (fun j => (PublicTable.ballRead P Rb).supp j s₀ st.pred st.cur ℓ) =
      fun _ => ({(P.gsBall Rb st.cur).toList} : Finset (List V)) := rfl
  rw [hball, Fintype.piFinset_singleton]
  simp only [Finset.sum_singleton, PublicTable.prod_law_append]
  have hlaw2 : ∏ j : Fin (PublicTable.ballRead P Rb).k,
      (((PublicTable.ballRead P Rb).law j s₀ st.pred st.cur ℓ (P.gsBall Rb st.cur).toList : ℚ) :
        ℝ) = 1 := by
    refine Finset.prod_eq_one fun j _ => ?_
    simp [PublicTable.ballRead]
  have hlaw1 : ∀ A : Fin (substTab 𝔗K s₀ ℓs).k → List V,
      ∏ i : Fin (substTab 𝔗K s₀ ℓs).k,
          (((substTab 𝔗K s₀ ℓs).law i s₀ st.pred st.cur ℓ (A i) : ℚ) : ℝ) =
        ∏ i : Fin 𝔗K.k, ((𝔗K.law i s₀ st.pred st.cur ℓs (A i) : ℚ) : ℝ) := by
    intro A; simp only [substTab, if_true]; rfl
  have hsupp1 : (fun i => (substTab 𝔗K s₀ ℓs).supp i s₀ st.pred st.cur ℓ) =
      fun i : Fin 𝔗K.k => 𝔗K.supp i s₀ st.pred st.cur ℓs := by
    funext i; simp [substTab]
  simp only [hlaw2, mul_one]
  simp only [kMatsE]
  rw [hsupp1]
  simp only [hkey, hlaw1, ratOp_smul]
  cases useStep
  · simp only [cond_false, ratOp_one, smul_smul]
    rw [← Finset.sum_smul, ← Finset.sum_mul]
    congr 1
    convert one_mul ((spec (locKey P rt st) ℓ : ℚ) : ℝ) using 2
    exact 𝔗K.sum_prod_law s₀ st.pred st.cur ℓs
  · simp only [cond_true, smul_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [mul_comm]
    rfl

end Sched

/-! ## Values of the scheduled joint terms -/

section Values

variable {V : Type} [Fintype V] [DecidableEq V]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem sum_word_ext {X : Type*} [AddCommMonoid X] (t : ℕ) (g : Word d (t + 1) → X) :
    ∑ u : Word d (t + 1), g u = ∑ ℓ : Letter d, ∑ w : Word d t, g (ext w ℓ) := by
  rw [← (Fin.consEquiv (fun _ : Fin (t + 1) => Letter d)).sum_comp, Fintype.sum_prod_type]
  rfl

/-- The decoded coefficient at a history (`0` on dead histories). -/
noncomputable def specW (P : DirectedProblem V d) {rt : ℕ}
    (spec : BallView d rt × (Letter d → Bool) → Letter d → ℚ) {t : ℕ} (w : Word d t)
    (ℓ : Letter d) : ℝ :=
  match P.run w with
  | some st => ((spec (locKey P rt st) ℓ : ℚ) : ℝ)
  | none => 0

theorem specW_of_run (P : DirectedProblem V d) {rt : ℕ}
    (spec : BallView d rt × (Letter d → Bool) → Letter d → ℚ) {t : ℕ} {w : Word d t}
    {st : WalkState V} (h : P.run w = some st) (ℓ : Letter d) :
    specW P spec w ℓ = ((spec (locKey P rt st) ℓ : ℚ) : ℝ) := by
  simp [specW, h]

/-- Up to the special layer the known aggregate is the known product's aggregate. -/
theorem kAgg_le (P : DirectedProblem V d) (rt Rb : ℕ) (𝔗K : PublicTable V d) (c : CPRepT V d)
    (s₀ : ℕ) (ℓs : Letter d) (useStep : Bool)
    (spec : BallView d rt × (Letter d → Bool) → Letter d → ℚ) :
    ∀ (j : ℕ), j ≤ s₀ → ∀ w : Word d j,
      tableAgg P ((substTab 𝔗K s₀ ℓs).append (PublicTable.ballRead P Rb)) (ratVec c.u)
          (kMatsE (sched P rt (substTab 𝔗K s₀ ℓs).k c s₀ ℓs useStep spec)) j w =
        tableAgg P 𝔗K (ratVec c.u) (toTM c.ops 𝔗K.k) j w
  | 0, _, _ => rfl
  | j + 1, hj, w => by
    rw [tableAgg, tableAgg, kAgg_le P rt Rb 𝔗K c s₀ ℓs useStep spec j (by omega),
      kStep_lt P rt Rb 𝔗K c s₀ ℓs useStep spec (by omega)]

theorem live_of_live_ext (P : DirectedProblem V d) {t : ℕ} {w : Word d t} {ℓ : Letter d}
    (h : P.live (ext w ℓ)) : ∃ st, P.run w = some st := by
  unfold DirectedProblem.live at h
  rw [DirectedProblem.run_ext] at h
  rcases hr : P.run w with _ | st
  · rw [hr] at h; simp at h
  · exact ⟨st, rfl⟩

open Classical in
/-- **Value of a scheduled term without special layer** (`h = hU = s₀ = t`). -/
theorem val_specTerm_A0 (P : DirectedProblem V d) (rt Rb : ℕ) (𝔗U 𝔗K : PublicTable V d)
    (c : CPRepT V d) (t : ℕ) (ℓs : Letter d) (useStep : Bool)
    (spec : BallView d rt × (Letter d → Bool) → Letter d → ℚ) (abits : ℕ) (σ : ℚ)
    (M : TKey V d → E →L[ℝ] E) (u v : E) :
    (specTerm P rt Rb 𝔗U 𝔗K t t c t ℓs useStep spec abits σ).val P M u v =
      (σ : ℝ) * ∑ w : Word d t, (if P.live w then mass d t else 0) *
        (readFn P 𝔗U u v M t w * c.eval P 𝔗K t w) := by
  rw [specTerm, val_mkJ]
  unfold liveInt
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  congr 1
  rw [readFn_joint, tableAgg_MU_le P 𝔗U M t u t le_rfl,
    kAgg_le P rt Rb 𝔗K c t ℓs useStep spec t le_rfl]
  rfl

open Classical in
/-- **Value of a scheduled term with one special layer** (`h = s₀ + 1`), before the unknown's
schedule is specialized. -/
theorem val_specTerm_succ (P : DirectedProblem V d) {rt Rb : ℕ} (hRb : rt + 2 ≤ Rb)
    (𝔗U 𝔗K : PublicTable V d) (hU : ℕ) (c : CPRepT V d) (s₀ : ℕ) (ℓs : Letter d)
    (useStep : Bool) (spec : BallView d rt × (Letter d → Bool) → Letter d → ℚ) (abits : ℕ)
    (σ : ℚ) (M : TKey V d → E →L[ℝ] E) (u v : E) :
    (specTerm P rt Rb 𝔗U 𝔗K hU (s₀ + 1) c s₀ ℓs useStep spec abits σ).val P M u v =
      (σ : ℝ) * ∑ ℓ, ∑ w : Word d s₀, (if P.live (ext w ℓ) then mass d (s₀ + 1) else 0) *
        (⟪v, tableAgg P 𝔗U u (toTM (MU M hU) 𝔗U.k) (s₀ + 1) (ext w ℓ)⟫ *
          (specW P spec w ℓ *
            (bif useStep then c.eval P 𝔗K (s₀ + 1) (ext w ℓs) else c.eval P 𝔗K s₀ w))) := by
  rw [specTerm, val_mkJ]
  unfold liveInt
  congr 1
  rw [sum_word_ext]
  refine Finset.sum_congr rfl fun ℓ _ => Finset.sum_congr rfl fun w _ => ?_
  by_cases hl : P.live (ext w ℓ)
  · obtain ⟨st, hst⟩ := live_of_live_ext P hl
    rw [if_pos hl, readFn_joint, specW_of_run P spec hst]
    congr 2
    have hk : tableAgg P ((substTab 𝔗K s₀ ℓs).append (PublicTable.ballRead P Rb)) (ratVec c.u)
        (kMatsE (sched P rt (substTab 𝔗K s₀ ℓs).k c s₀ ℓs useStep spec)) (s₀ + 1) (ext w ℓ) =
        tableStep P ((substTab 𝔗K s₀ ℓs).append (PublicTable.ballRead P Rb))
          (kMatsE (sched P rt (substTab 𝔗K s₀ ℓs).k c s₀ ℓs useStep spec)) w ℓ
          (tableAgg P 𝔗K (ratVec c.u) (toTM c.ops 𝔗K.k) s₀ w) := by
      rw [tableAgg, kAgg_le P rt Rb 𝔗K c s₀ ℓs useStep spec s₀ le_rfl]
      simp [ext, Fin.tail_cons, Fin.cons_zero]
    rw [hk, kStep_eq P hRb 𝔗K c s₀ ℓs useStep spec w hst ℓ]
    cases useStep
    · simp only [cond_false, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
        real_inner_smul_right]
      rfl
    · simp only [cond_true, FunLike.coe_smul, Pi.smul_apply, real_inner_smul_right]
      congr 1
  · rw [if_neg hl, zero_mul, zero_mul]

open Classical in
/-- **Value of an `A` term**: the unknown at the history `w` (level `s₀`), the identity at layer
`s₀`. -/
theorem val_specTerm_A (P : DirectedProblem V d) {rt Rb : ℕ} (hRb : rt + 2 ≤ Rb)
    (𝔗U 𝔗K : PublicTable V d) (c : CPRepT V d) (s₀ : ℕ) (ℓs : Letter d)
    (useStep : Bool) (spec : BallView d rt × (Letter d → Bool) → Letter d → ℚ) (abits : ℕ)
    (σ : ℚ) (M : TKey V d → E →L[ℝ] E) (u v : E) :
    (specTerm P rt Rb 𝔗U 𝔗K s₀ (s₀ + 1) c s₀ ℓs useStep spec abits σ).val P M u v =
      (σ : ℝ) * ∑ ℓ, ∑ w : Word d s₀, (if P.live (ext w ℓ) then mass d (s₀ + 1) else 0) *
        (readFn P 𝔗U u v M s₀ w * (specW P spec w ℓ *
            (bif useStep then c.eval P 𝔗K (s₀ + 1) (ext w ℓs) else c.eval P 𝔗K s₀ w))) := by
  rw [val_specTerm_succ P hRb]
  congr 1
  refine Finset.sum_congr rfl fun ℓ _ => Finset.sum_congr rfl fun w _ => ?_
  rw [tableAgg_MU_succ, tableAgg_MU_le P 𝔗U M s₀ u s₀ le_rfl]
  simp [ext, Fin.tail_cons, readFn]

open Classical in
/-- **Value of a `B` term**: the unknown at the child `ext w ℓ` (level `s₀ + 1`). -/
theorem val_specTerm_B (P : DirectedProblem V d) {rt Rb : ℕ} (hRb : rt + 2 ≤ Rb)
    (𝔗U 𝔗K : PublicTable V d) (c : CPRepT V d) (s₀ : ℕ) (ℓs : Letter d)
    (useStep : Bool) (spec : BallView d rt × (Letter d → Bool) → Letter d → ℚ) (abits : ℕ)
    (σ : ℚ) (M : TKey V d → E →L[ℝ] E) (u v : E) :
    (specTerm P rt Rb 𝔗U 𝔗K (s₀ + 1) (s₀ + 1) c s₀ ℓs useStep spec abits σ).val P M u v =
      (σ : ℝ) * ∑ ℓ, ∑ w : Word d s₀, (if P.live (ext w ℓ) then mass d (s₀ + 1) else 0) *
        (readFn P 𝔗U u v M (s₀ + 1) (ext w ℓ) * (specW P spec w ℓ *
            (bif useStep then c.eval P 𝔗K (s₀ + 1) (ext w ℓs) else c.eval P 𝔗K s₀ w))) := by
  rw [val_specTerm_succ P hRb]
  congr 1
  refine Finset.sum_congr rfl fun ℓ _ => Finset.sum_congr rfl fun w _ => ?_
  rw [tableAgg_MU_le P 𝔗U M (s₀ + 1) u (s₀ + 1) le_rfl]
  rfl

end Values

end I4

end CritFPTAS
