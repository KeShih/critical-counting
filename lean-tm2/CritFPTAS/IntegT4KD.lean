import CritFPTAS.IntegT4KFac

/-!
# Satisfiability of `ContactIntSpecT`, KD part 3: the joint terms of the (A5) slice functional
(round 2)

Design: `formalization/reports/I4-design.md` (§3 KD-5, KD-6; R2).

The (A5) slice functional at a known state `x` splits (`IntegT4KLoc.lossInner_yOf`) into an `A`
part (unknown at a history `w` of level `t`) and a `B` part (unknown at a child of a history of
level `t - 1`), each a sum of `Qq`-weighted products of the unknown reading with known local
values.  The known values are mixtures (`KMix`, the pinned root value at level `0` is the root
product).  One joint term per mixture component and local position:

| term | horizon | known side at the special layer `s₀` |
|---|---|---|
| `A0` (`e = none`, dead-end part) | `t` | none (constant `Q₀ = Qq(Ldead)`) |
| `A1` (`e = none`, rest) | `t + 1` | `(Qq − Q₀)/#live` averaged over the live children |
| `A2 ℓ` (`e = some ℓ`) | `t + 1` | letter `ℓ` selected, known step at `ℓ` |
| `B0` (`e = none`) | `t` | `Qq(·, some ℓ')` at the actual letter, identity |
| `B1 ℓ` (`e = some ℓ`) | `t` | `Qq(·, some ℓ')`, known step at the substituted letter `ℓ` |

The local coefficients are read from the ball read of radius `rt + 2` (`IntegT4KFac.decKey_eq`),
normalized by the constant `Kmax` (a bound over the finitely many local keys), so that every known
matrix is a contraction.  The radius enters only through the mixture coefficients (`σ`).
-/

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 256

namespace CritFPTAS

namespace I4

open Finset
open scoped RealInnerProductSpace
open CriticalCounting.Ising.Cost (sizeQ sizeQ_pos sizeQ_mul_le)

variable {d : ℕ}

/-! ## Constants of the local coefficients -/

section Consts

variable {rt : ℕ} (tab : LocalTable d rt)

/-- The number of letters `d!·d`, as a rational. -/
def LDq (d : ℕ) : ℚ := ((d.factorial * d : ℕ) : ℚ)

/-- The index type of the local coefficients. -/
abbrev QIdx (d rt : ℕ) :=
  (BallView d rt × (Letter d → Bool)) × Option (Letter d) × Bool × Option (Letter d) × Bool

/-- A bound for all local coefficients `Qq` (a constant of `(d, tab)`). -/
def QB : ℚ :=
  ∑ x : QIdx d rt, |Qq (mkL tab x.1) x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2|

/-- The normalization of the special layers. -/
def Kmax : ℚ := 2 * LDq d * (QB tab + 1)

/-- The number of live letters of a local key. -/
def nliveQ (key : BallView d rt × (Letter d → Bool)) : ℚ :=
  ((Finset.univ.filter fun ℓ => key.2 ℓ = true).card : ℚ)

/-- `A1`: the non-dead-end part of the coefficient at the history, averaged over the live
children. -/
def specA1 (cmp c : Bool) (key : BallView d rt × (Letter d → Bool)) (_ℓ' : Letter d) : ℚ :=
  LDq d * (Qq (mkL tab key) none c none cmp - Qq (Ldead d) none c none cmp) /
    (nliveQ key * Kmax tab)

/-- `A2 ℓ`: the coefficient of the child `ℓ`, with the letter `ℓ` selected. -/
def specA2 (cmp : Bool) (ℓ : Letter d) (c : Bool) (key : BallView d rt × (Letter d → Bool))
    (ℓ' : Letter d) : ℚ :=
  if ℓ' = ℓ then LDq d * Qq (mkL tab key) (some ℓ) c none cmp / Kmax tab else 0

/-- `B0`: the coefficient of the parent value, the unknown at the actual child `ℓ'`. -/
def specB0 (cmp c : Bool) (key : BallView d rt × (Letter d → Bool)) (ℓ' : Letter d) : ℚ :=
  LDq d * Qq (mkL tab key) none c (some ℓ') cmp / Kmax tab

/-- `B1 ℓ`: the coefficient of the sibling `ℓ`, the unknown at the actual child `ℓ'`. -/
def specB1 (cmp : Bool) (ℓ : Letter d) (c : Bool) (key : BallView d rt × (Letter d → Bool))
    (ℓ' : Letter d) : ℚ :=
  LDq d * Qq (mkL tab key) (some ℓ) c (some ℓ') cmp / Kmax tab

/-- The index type of all special coefficients (for a uniform bit bound). -/
abbrev SIdx (d rt : ℕ) :=
  Bool × Bool × Letter d × (BallView d rt × (Letter d → Bool)) × Letter d

/-- A bit bound for all special coefficients (a constant of `(d, tab)`). -/
def SB : ℕ :=
  ∑ x : SIdx d rt, (sizeQ (specA1 tab x.1 x.2.1 x.2.2.2.1 x.2.2.2.2) +
    sizeQ (specA2 tab x.1 x.2.2.1 x.2.1 x.2.2.2.1 x.2.2.2.2) +
    sizeQ (specB0 tab x.1 x.2.1 x.2.2.2.1 x.2.2.2.2) +
    sizeQ (specB1 tab x.1 x.2.2.1 x.2.1 x.2.2.2.1 x.2.2.2.2))

theorem LDq_pos (hd : 1 ≤ d) : 0 < LDq d := by
  unfold LDq
  exact_mod_cast Nat.mul_pos (Nat.factorial_pos d) (by omega)

theorem QB_nonneg : 0 ≤ QB tab := Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem Kmax_pos (hd : 1 ≤ d) : 0 < Kmax tab := by
  unfold Kmax
  have := LDq_pos hd
  have := QB_nonneg tab
  positivity

theorem abs_Qq_le (key : BallView d rt × (Letter d → Bool)) (e : Option (Letter d)) (c : Bool)
    (e' : Option (Letter d)) (c' : Bool) : |Qq (mkL tab key) e c e' c'| ≤ QB tab := by
  unfold QB
  have h := Finset.single_le_sum (f := fun x : QIdx d rt =>
    |Qq (mkL tab x.1) x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ (key, e, c, e', c'))
  dsimp only at h
  exact h

theorem Ldead_eq_mkL : Ldead d = mkL tab ((fun _ => SlotSeen.blocked, fun _ _ => false),
    fun _ => false) := by
  funext ℓ
  simp [mkL, Ldead]

theorem abs_Qq_dead_le (e : Option (Letter d)) (c : Bool) (e' : Option (Letter d)) (c' : Bool) :
    |Qq (Ldead d) e c e' c'| ≤ QB tab := by
  rw [Ldead_eq_mkL tab]
  exact abs_Qq_le tab _ e c e' c'

theorem abs_div_Kmax_le (hd : 1 ≤ d) {q : ℚ} (hq : |q| ≤ 2 * QB tab) :
    |LDq d * q / Kmax tab| ≤ 1 := by
  have hL := LDq_pos hd
  have hK := Kmax_pos tab hd
  rw [abs_div, abs_mul, abs_of_pos hL, abs_of_pos hK, div_le_one hK]
  unfold Kmax
  have := QB_nonneg tab
  nlinarith

theorem abs_specA1_le (hd : 1 ≤ d) (cmp c : Bool) (key : BallView d rt × (Letter d → Bool))
    (ℓ' : Letter d) : |specA1 tab cmp c key ℓ'| ≤ 1 := by
  unfold specA1
  have hn : 0 ≤ nliveQ key := by unfold nliveQ; positivity
  rcases hn.lt_or_eq with hn | hn
  · have hK := Kmax_pos tab hd
    have h1 : |LDq d * (Qq (mkL tab key) none c none cmp - Qq (Ldead d) none c none cmp) /
        Kmax tab| ≤ 1 := by
      refine abs_div_Kmax_le tab hd ?_
      have := abs_Qq_le tab key none c none cmp
      have := abs_Qq_dead_le tab none c none cmp
      calc |Qq (mkL tab key) none c none cmp - Qq (Ldead d) none c none cmp|
          ≤ |Qq (mkL tab key) none c none cmp| + |Qq (Ldead d) none c none cmp| := abs_sub _ _
        _ ≤ 2 * QB tab := by linarith
    have hn1 : 1 ≤ nliveQ key := by
      unfold nliveQ at hn ⊢
      have : (0 : ℚ) < ((Finset.univ.filter fun ℓ => key.2 ℓ = true).card : ℚ) := hn
      have : 0 < (Finset.univ.filter fun ℓ => key.2 ℓ = true).card := by exact_mod_cast this
      exact_mod_cast this
    rw [mul_comm (nliveQ key), ← div_div, abs_div, abs_of_pos hn]
    exact (div_le_of_le_mul₀ hn.le zero_le_one (by nlinarith [abs_nonneg (LDq d *
      (Qq (mkL tab key) none c none cmp - Qq (Ldead d) none c none cmp) / Kmax tab)])).trans
      le_rfl
  · rw [← hn, zero_mul, div_zero, abs_zero]
    exact zero_le_one

theorem abs_specA2_le (hd : 1 ≤ d) (cmp : Bool) (ℓ : Letter d) (c : Bool)
    (key : BallView d rt × (Letter d → Bool)) (ℓ' : Letter d) :
    |specA2 tab cmp ℓ c key ℓ'| ≤ 1 := by
  unfold specA2
  split_ifs
  · refine abs_div_Kmax_le tab hd ?_
    have := abs_Qq_le tab key (some ℓ) c none cmp
    have := QB_nonneg tab
    linarith
  · simp

theorem abs_specB0_le (hd : 1 ≤ d) (cmp c : Bool) (key : BallView d rt × (Letter d → Bool))
    (ℓ' : Letter d) : |specB0 tab cmp c key ℓ'| ≤ 1 := by
  refine abs_div_Kmax_le tab hd ?_
  have := abs_Qq_le tab key none c (some ℓ') cmp
  have := QB_nonneg tab
  linarith

theorem abs_specB1_le (hd : 1 ≤ d) (cmp : Bool) (ℓ : Letter d) (c : Bool)
    (key : BallView d rt × (Letter d → Bool)) (ℓ' : Letter d) :
    |specB1 tab cmp ℓ c key ℓ'| ≤ 1 := by
  refine abs_div_Kmax_le tab hd ?_
  have := abs_Qq_le tab key (some ℓ) c (some ℓ') cmp
  have := QB_nonneg tab
  linarith

theorem sizeQ_le_SB (x : SIdx d rt) :
    sizeQ (specA1 tab x.1 x.2.1 x.2.2.2.1 x.2.2.2.2) +
      sizeQ (specA2 tab x.1 x.2.2.1 x.2.1 x.2.2.2.1 x.2.2.2.2) +
      sizeQ (specB0 tab x.1 x.2.1 x.2.2.2.1 x.2.2.2.2) +
      sizeQ (specB1 tab x.1 x.2.2.1 x.2.1 x.2.2.2.1 x.2.2.2.2) ≤ SB tab := by
  unfold SB
  have h := Finset.single_le_sum (f := fun x : SIdx d rt =>
    sizeQ (specA1 tab x.1 x.2.1 x.2.2.2.1 x.2.2.2.2) +
      sizeQ (specA2 tab x.1 x.2.2.1 x.2.1 x.2.2.2.1 x.2.2.2.2) +
      sizeQ (specB0 tab x.1 x.2.1 x.2.2.2.1 x.2.2.2.2) +
      sizeQ (specB1 tab x.1 x.2.2.1 x.2.1 x.2.2.2.1 x.2.2.2.2)) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ x)
  exact h

end Consts

/-! ## The known local values as mixtures -/

section KMix

variable {V : Type} [DecidableEq V]

/-- **The known mixture of component `c` at level `s`**: the pinned root value `1` (the root
product) for the first component at level `0`, the level mixture below `Lv`, `0` above. -/
def KMix {Lv : ℕ} (x : LPair V d Lv) (c : Bool) (s : ℕ) : MixRepT V d :=
  if c = true ∧ s = 0 then MixRepT.single 1 CPRepT.rootRep
  else if h : s < Lv then (if c then x.1 else x.2) ⟨s, h⟩ else MixRepT.zero

theorem pc_pinRoot (P : DirectedProblem V d) (tabs : ℕ → PublicTable V d) {Lv : ℕ}
    (x : LPair V d Lv) (c : Bool) (s : ℕ) (w : Word d s) :
    pc (pinRoot (evalPairL P tabs x)) c s w = (KMix x c s).eval P (tabs s) s w := by
  cases c
  · simp only [pc, Bool.false_eq_true, if_false, pinRoot, evalPairL, KMix, false_and]
    unfold LRep.eval
    split_ifs with h
    · rfl
    · simp
  · cases s with
    | zero =>
      simp only [KMix, and_self, if_true, MixRepT.eval_single, CPRepT.eval_rootRep]
      rw [word_zero_eq w]
      simp [pc, pinRoot_root, rootInd]
    | succ s =>
      simp only [pc, if_true, pinRoot_fst_succ, evalPairL, KMix, Nat.add_one_ne_zero, and_false,
        if_false]
      unfold LRep.eval
      split_ifs with h
      · rfl
      · simp

theorem famOf_none (P : DirectedProblem V d) (tabs : ℕ → PublicTable V d) {Lv : ℕ}
    (x : LPair V d Lv) {t : ℕ} (w : Word d t) (c : Bool) :
    famOf (pinRoot (evalPairL P tabs x)) w none c =
      ∑ j, ((KMix x c t).coef j : ℝ) * ((KMix x c t).comp j).eval P (tabs t) t w :=
  pc_pinRoot P tabs x c t w

theorem famOf_some (P : DirectedProblem V d) (tabs : ℕ → PublicTable V d) {Lv : ℕ}
    (x : LPair V d Lv) {t : ℕ} (w : Word d t) (ℓ : Letter d) (c : Bool) :
    famOf (pinRoot (evalPairL P tabs x)) w (some ℓ) c =
      ∑ j, ((KMix x c (t + 1)).coef j : ℝ) *
        ((KMix x c (t + 1)).comp j).eval P (tabs (t + 1)) (t + 1) (ext w ℓ) :=
  pc_pinRoot P tabs x c (t + 1) (ext w ℓ)

end KMix

/-! ## The joint terms -/

section Terms

variable {V : Type} [Fintype V] [DecidableEq V]
variable {rt : ℕ} (tab : LocalTable d rt)

/-- A scheduled joint term of a known product `cp` on the unknown table `tabs t` (ball radius
`rt + 2`, bit bound `size cp + SB + 3`). -/
noncomputable def kTerm (P : DirectedProblem V d) (tabs : ℕ → PublicTable V d) (t : ℕ)
    (𝔗K : PublicTable V d) (h : ℕ) (cp : CPRepT V d) (s₀ : ℕ) (ℓs : Letter d) (useStep : Bool)
    (spec : BallView d rt × (Letter d → Bool) → Letter d → ℚ) (σ : ℚ) : JTerm V d :=
  specTerm P rt (rt + 2) (tabs t) 𝔗K t h cp s₀ ℓs useStep spec (cp.size + SB tab + 3) σ

/-- The scale of the level-`t` part: `-2/d!` if the level contributes, else `0`. -/
def gamA (P : DirectedProblem V d) (cmp : Bool) (t : ℕ) : ℚ :=
  if t < P.S.card ∧ (cmp = false ∨ t ≠ 0) then -2 / (d.factorial : ℚ) else 0

/-- The scale of the level-`(t-1)` part. -/
def gamB (P : DirectedProblem V d) (t : ℕ) : ℚ :=
  if 1 ≤ t ∧ t - 1 < P.S.card then -2 / (d.factorial : ℚ) else 0

/-- The dead-end coefficient. -/
def Q0 (d : ℕ) (cmp c : Bool) : ℚ := Qq (Ldead d) none c none cmp

/-- The index type of the joint terms. -/
abbrev TIdx {Lv : ℕ} (x : LPair V d Lv) (t : ℕ) :=
  (Σ c : Bool, Fin (KMix x c t).len) ⊕ (Σ c : Bool, Fin (KMix x c t).len) ⊕
    (Letter d × Σ c : Bool, Fin (KMix x c (t + 1)).len) ⊕
    (Σ c : Bool, Fin (KMix x c (t - 1)).len) ⊕
    (Letter d × Σ c : Bool, Fin (KMix x c (t - 1 + 1)).len)

/-- **The joint terms of the (A5) slice functional** (component `cmp`, level `t`). -/
noncomputable def termOf (P : DirectedProblem V d) (tabs : ℕ → PublicTable V d) {Lv : ℕ}
    (x : LPair V d Lv) (t : ℕ) (cmp : Bool) (ℓ₀ : Letter d) : TIdx x t → JTerm V d
  | .inl ⟨c, j⟩ => kTerm tab P tabs t (tabs t) t ((KMix x c t).comp j) t ℓ₀ false
      (fun _ _ => 0) (gamA P cmp t * Q0 d cmp c * (KMix x c t).coef j)
  | .inr (.inl ⟨c, j⟩) => kTerm tab P tabs t (tabs t) (t + 1) ((KMix x c t).comp j) t ℓ₀ false
      (specA1 tab cmp c) (gamA P cmp t * Kmax tab * (KMix x c t).coef j)
  | .inr (.inr (.inl (ℓ, ⟨c, j⟩))) => kTerm tab P tabs t (tabs (t + 1)) (t + 1)
      ((KMix x c (t + 1)).comp j) t ℓ true (specA2 tab cmp ℓ c)
      (gamA P cmp t * Kmax tab * (KMix x c (t + 1)).coef j)
  | .inr (.inr (.inr (.inl ⟨c, j⟩))) => kTerm tab P tabs t (tabs (t - 1)) t
      ((KMix x c (t - 1)).comp j) (t - 1) ℓ₀ false (specB0 tab cmp c)
      (gamB P t * Kmax tab * (KMix x c (t - 1)).coef j)
  | .inr (.inr (.inr (.inr (ℓ, ⟨c, j⟩)))) => kTerm tab P tabs t (tabs (t - 1 + 1)) t
      ((KMix x c (t - 1 + 1)).comp j) (t - 1) ℓ true (specB1 tab cmp ℓ c)
      (gamB P t * Kmax tab * (KMix x c (t - 1 + 1)).coef j)

end Terms

/-! ## Values of the joint terms -/

section Values

variable {V : Type} [Fintype V] [DecidableEq V]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {rt : ℕ} (tab : LocalTable d rt)

theorem mass_succ_mul (hd : 1 ≤ d) (s : ℕ) :
    mass d (s + 1) * ((LDq d : ℚ) : ℝ) = mass d s := by
  unfold mass LDq
  rw [pow_succ, mul_assoc, Rat.cast_natCast, inv_mul_cancel₀, mul_one]
  have : 0 < d.factorial * d := Nat.mul_pos (Nat.factorial_pos d) (by omega)
  exact_mod_cast this.ne'

/-- The pointwise identity behind the `A2`, `B0`, `B1` terms (one selected child). -/
theorem pt_one (hd : 1 ≤ d) {s : ℕ} (γ K q Qv : ℚ) (hK : K ≠ 0) (G Ev : ℝ) (L : Prop)
    [Decidable L] :
    ((γ * K * q : ℚ) : ℝ) * ((if L then mass d (s + 1) else 0) *
        (G * (((LDq d * Qv / K : ℚ) : ℝ) * Ev))) =
      (if L then mass d s else 0) * ((γ : ℝ) * (Qv : ℝ) * ((q : ℝ) * Ev) * G) := by
  split_ifs
  · rw [← mass_succ_mul hd s]
    have hK' : ((K : ℚ) : ℝ) ≠ 0 := by exact_mod_cast hK
    push_cast
    field_simp
  · simp

theorem live_ext_iff_key (P : DirectedProblem V d) (rt : ℕ) {t : ℕ} {w : Word d t}
    {st : WalkState V} (hst : P.run w = some st) (ℓ : Letter d) :
    P.live (ext w ℓ) ↔ (locKey P rt st).2 ℓ = true := by
  simp [DirectedProblem.live, DirectedProblem.run_ext, hst, locKey]

theorem not_live_ext (P : DirectedProblem V d) {t : ℕ} {w : Word d t} (hw : ¬ P.live w)
    (ℓ : Letter d) : ¬ P.live (ext w ℓ) := fun h => by
  obtain ⟨st, hst⟩ := live_of_live_ext P h
  exact hw (by simp [DirectedProblem.live, hst])

theorem locW_eq_mkL (P : DirectedProblem V d) {t : ℕ} {w : Word d t} {st : WalkState V}
    (hst : P.run w = some st) : locW P tab w = mkL tab (locKey P rt st) := by
  rw [locW_of_run P tab hst]; rfl

theorem mkL_live (key : BallView d rt × (Letter d → Bool)) (ℓ : Letter d) :
    (mkL tab key ℓ).2 = key.2 ℓ := rfl

open Classical in
/-- **`A0 + A1`**: the coefficient of the known value at the history itself. -/
theorem val_A01 (hd : 2 ≤ d) (P : DirectedProblem V d) (tabs : ℕ → PublicTable V d) {Lv : ℕ}
    (x : LPair V d Lv) (t : ℕ) (cmp : Bool) (ℓ₀ : Letter d) (c : Bool)
    (j : Fin (KMix x c t).len) (M : TKey V d → E →L[ℝ] E) (u v : E) :
    (termOf tab P tabs x t cmp ℓ₀ (.inl ⟨c, j⟩)).val P M u v +
        (termOf tab P tabs x t cmp ℓ₀ (.inr (.inl ⟨c, j⟩))).val P M u v =
      ∑ w : Word d t, (if P.live w then mass d t else 0) *
        ((gamA P cmp t : ℝ) * (Qq (locW P tab w) none c none cmp : ℝ) *
          (((KMix x c t).coef j : ℝ) * ((KMix x c t).comp j).eval P (tabs t) t w) *
          readFn P (tabs t) u v M t w) := by
  simp only [termOf, kTerm]
  rw [val_specTerm_A0, val_specTerm_A P (le_refl (rt + 2))]
  simp only [cond_false]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Letter d))), Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  set q : ℚ := (KMix x c t).coef j
  set Ev : ℝ := ((KMix x c t).comp j).eval P (tabs t) t w
  set G : ℝ := readFn P (tabs t) u v M t w
  by_cases hw : P.live w
  · obtain ⟨st, hst⟩ := Option.isSome_iff_exists.1 hw
    set key := locKey P rt st with hkey
    rw [if_pos hw, locW_eq_mkL tab P hst]
    have hl : ∀ ℓ, P.live (ext w ℓ) ↔ key.2 ℓ = true := live_ext_iff_key P rt hst
    have hsum : ∑ ℓ : Letter d, (if P.live (ext w ℓ) then mass d (t + 1) else 0) *
          (G * (specW P (specA1 tab cmp c) w ℓ * Ev)) =
        ((nliveQ key : ℚ) : ℝ) *
          (mass d (t + 1) * (G * ((specA1 tab cmp c key ℓ₀ : ℚ) : ℝ) * Ev)) := by
      have : ∀ ℓ, (if P.live (ext w ℓ) then mass d (t + 1) else 0) *
            (G * (specW P (specA1 tab cmp c) w ℓ * Ev)) =
          if key.2 ℓ = true then
            mass d (t + 1) * (G * ((specA1 tab cmp c key ℓ₀ : ℚ) : ℝ) * Ev) else 0 := by
        intro ℓ
        rw [specW_of_run P _ hst]
        by_cases h : key.2 ℓ = true
        · rw [if_pos ((hl ℓ).2 h), if_pos h]
          simp only [specA1]
          ring
        · rw [if_neg (fun h' => h ((hl ℓ).1 h')), if_neg h]
          ring
      rw [Finset.sum_congr rfl fun ℓ _ => this ℓ, ← Finset.sum_filter, Finset.sum_const,
        nsmul_eq_mul]
      unfold nliveQ
      push_cast
      ring
    rw [hsum]
    by_cases hn : nliveQ key = 0
    · have hdead : ∀ ℓ, (mkL tab key ℓ).2 = false := by
        intro ℓ
        rw [mkL_live]
        by_contra h
        have h' : key.2 ℓ = true := by simpa using h
        have : 0 < (Finset.univ.filter fun ℓ => key.2 ℓ = true).card :=
          Finset.card_pos.2 ⟨ℓ, by simp [h']⟩
        unfold nliveQ at hn
        have : ((Finset.univ.filter fun ℓ => key.2 ℓ = true).card : ℚ) ≠ 0 := by positivity
        exact this hn
      rw [hn, Qq_dead hdead]
      simp only [Q0, Rat.cast_zero, mul_zero, zero_mul, add_zero]
      push_cast
      ring
    · have hK := (Kmax_pos tab (by omega)).ne'
      have hL := (LDq_pos (d := d) (by omega)).ne'
      have hm := mass_succ_mul (d := d) (by omega) t
      simp only [specA1, Q0]
      rw [← hm]
      have hn' : ((nliveQ key : ℚ) : ℝ) ≠ 0 := by exact_mod_cast hn
      have hK' : ((Kmax tab : ℚ) : ℝ) ≠ 0 := by exact_mod_cast hK
      push_cast
      field_simp
      ring
  · rw [if_neg hw]
    have : ∀ ℓ, (if P.live (ext w ℓ) then mass d (t + 1) else 0) *
          (G * (specW P (specA1 tab cmp c) w ℓ * Ev)) = 0 := fun ℓ => by
      rw [if_neg (not_live_ext P hw ℓ)]; ring
    rw [Finset.sum_congr rfl fun ℓ _ => this ℓ]
    simp

theorem pt_one' (hd : 1 ≤ d) {s : ℕ} (γ K q Qv : ℚ) (hK : K ≠ 0) (G Ev : ℝ) :
    ((γ * K * q : ℚ) : ℝ) * (mass d (s + 1) * (G * (((LDq d * Qv / K : ℚ) : ℝ) * Ev))) =
      mass d s * ((γ : ℝ) * (Qv : ℝ) * ((q : ℝ) * Ev) * G) := by
  rw [← mass_succ_mul hd s]
  have hK' : ((K : ℚ) : ℝ) ≠ 0 := by exact_mod_cast hK
  push_cast
  field_simp

open Classical in
/-- **`A2 ℓ`**: the coefficient of the known value at the child `ℓ`. -/
theorem val_A2 (hd : 2 ≤ d) (P : DirectedProblem V d) (tabs : ℕ → PublicTable V d) {Lv : ℕ}
    (x : LPair V d Lv) (t : ℕ) (cmp : Bool) (ℓ₀ ℓ : Letter d) (c : Bool)
    (j : Fin (KMix x c (t + 1)).len) (M : TKey V d → E →L[ℝ] E) (u v : E) :
    (termOf tab P tabs x t cmp ℓ₀ (.inr (.inr (.inl (ℓ, ⟨c, j⟩))))).val P M u v =
      ∑ w : Word d t, (if P.live w then mass d t else 0) *
        ((gamA P cmp t : ℝ) * (Qq (locW P tab w) (some ℓ) c none cmp : ℝ) *
          (((KMix x c (t + 1)).coef j : ℝ) *
            ((KMix x c (t + 1)).comp j).eval P (tabs (t + 1)) (t + 1) (ext w ℓ)) *
          readFn P (tabs t) u v M t w) := by
  simp only [termOf, kTerm]
  rw [val_specTerm_A P (le_refl (rt + 2))]
  simp only [cond_true]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Letter d))), Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.mul_sum, Finset.sum_eq_single ℓ]
  · by_cases hw : P.live w
    · obtain ⟨st, hst⟩ := Option.isSome_iff_exists.1 hw
      rw [specW_of_run P _ hst, if_pos hw, locW_eq_mkL tab P hst]
      simp only [specA2, if_true]
      by_cases hlv : (locKey P rt st).2 ℓ = true
      · rw [if_pos ((live_ext_iff_key P rt hst ℓ).2 hlv)]
        exact pt_one' (by omega) _ _ _ _ (Kmax_pos tab (by omega)).ne' _ _
      · rw [if_neg (fun h => hlv ((live_ext_iff_key P rt hst ℓ).1 h)),
          Qq_some_left (by rw [mkL_live]; simpa using hlv)]
        simp
    · rw [if_neg (not_live_ext P hw ℓ), if_neg hw]
      simp
  · intro ℓ' _ hne
    have h0 : specW P (specA2 tab cmp ℓ c) w ℓ' = 0 := by
      unfold specW
      rcases P.run w with _ | st
      · rfl
      · simp [specA2, hne]
    rw [h0]
    ring
  · simp

theorem val_specTerm_B' (P : DirectedProblem V d) {rt Rb : ℕ} (hRb : rt + 2 ≤ Rb)
    (𝔗U 𝔗K : PublicTable V d) (hU h : ℕ) (c : CPRepT V d) (s₀ : ℕ) (ℓs : Letter d)
    (useStep : Bool) (spec : BallView d rt × (Letter d → Bool) → Letter d → ℚ) (abits : ℕ)
    (σ : ℚ) (M : TKey V d → E →L[ℝ] E) (u v : E) (hh : hU = s₀ + 1) (hh' : h = s₀ + 1) :
    open Classical in
    (specTerm P rt Rb 𝔗U 𝔗K hU h c s₀ ℓs useStep spec abits σ).val P M u v =
      (σ : ℝ) * ∑ ℓ, ∑ w : Word d s₀, (if P.live (ext w ℓ) then mass d (s₀ + 1) else 0) *
        (readFn P 𝔗U u v M (s₀ + 1) (ext w ℓ) * (specW P spec w ℓ *
            (bif useStep then c.eval P 𝔗K (s₀ + 1) (ext w ℓs) else c.eval P 𝔗K s₀ w))) := by
  subst hh
  subst hh'
  exact val_specTerm_B P hRb 𝔗U 𝔗K c s₀ ℓs useStep spec abits σ M u v

theorem one_le_of_gamB {P : DirectedProblem V d} {t : ℕ} (h : gamB P t ≠ 0) : 1 ≤ t := by
  unfold gamB at h
  split_ifs at h with h1
  · exact h1.1
  · exact absurd rfl h

open Classical in
/-- **`B0`**: the coefficient of the known value at the parent. -/
theorem val_B0 (hd : 2 ≤ d) (P : DirectedProblem V d) (tabs : ℕ → PublicTable V d) {Lv : ℕ}
    (x : LPair V d Lv) (t : ℕ) (cmp : Bool) (ℓ₀ : Letter d) (c : Bool)
    (j : Fin (KMix x c (t - 1)).len) (M : TKey V d → E →L[ℝ] E) (u v : E) :
    (termOf tab P tabs x t cmp ℓ₀ (.inr (.inr (.inr (.inl ⟨c, j⟩))))).val P M u v =
      ∑ w : Word d (t - 1), (if P.live w then mass d (t - 1) else 0) *
        ∑ ℓ', ((gamB P t : ℝ) * (Qq (locW P tab w) none c (some ℓ') cmp : ℝ) *
          (((KMix x c (t - 1)).coef j : ℝ) *
            ((KMix x c (t - 1)).comp j).eval P (tabs (t - 1)) (t - 1) w) *
          readFn P (tabs t) u v M (t - 1 + 1) (ext w ℓ')) := by
  by_cases hγ : gamB P t = 0
  · simp only [termOf, kTerm, specTerm, val_mkJ, hγ, zero_mul, Rat.cast_zero]
    simp
  · have ht := one_le_of_gamB hγ
    simp only [termOf, kTerm]
    rw [val_specTerm_B' P (le_refl (rt + 2)) _ _ t t _ (t - 1) _ _ _ _ _ M u v (by omega)
      (by omega)]
    simp only [cond_false]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Letter d))), Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ' _ => ?_
    by_cases hw : P.live w
    · obtain ⟨st, hst⟩ := Option.isSome_iff_exists.1 hw
      rw [specW_of_run P _ hst, if_pos hw, locW_eq_mkL tab P hst]
      simp only [specB0]
      by_cases hlv : (locKey P rt st).2 ℓ' = true
      · rw [if_pos ((live_ext_iff_key P rt hst ℓ').2 hlv)]
        rw [pt_one' (by omega) _ _ _ _ (Kmax_pos tab (by omega)).ne' _ _]
      · rw [if_neg (fun h => hlv ((live_ext_iff_key P rt hst ℓ').1 h)),
          Qq_some_right (by rw [mkL_live]; simpa using hlv)]
        simp
    · rw [if_neg (not_live_ext P hw ℓ'), if_neg hw]
      simp

open Classical in
/-- **`B1 ℓ`**: the coefficient of the known value at the sibling `ℓ`. -/
theorem val_B1 (hd : 2 ≤ d) (P : DirectedProblem V d) (tabs : ℕ → PublicTable V d) {Lv : ℕ}
    (x : LPair V d Lv) (t : ℕ) (cmp : Bool) (ℓ₀ ℓ : Letter d) (c : Bool)
    (j : Fin (KMix x c (t - 1 + 1)).len) (M : TKey V d → E →L[ℝ] E) (u v : E) :
    (termOf tab P tabs x t cmp ℓ₀ (.inr (.inr (.inr (.inr (ℓ, ⟨c, j⟩)))))).val P M u v =
      ∑ w : Word d (t - 1), (if P.live w then mass d (t - 1) else 0) *
        ∑ ℓ', ((gamB P t : ℝ) * (Qq (locW P tab w) (some ℓ) c (some ℓ') cmp : ℝ) *
          (((KMix x c (t - 1 + 1)).coef j : ℝ) *
            ((KMix x c (t - 1 + 1)).comp j).eval P (tabs (t - 1 + 1)) (t - 1 + 1) (ext w ℓ)) *
          readFn P (tabs t) u v M (t - 1 + 1) (ext w ℓ')) := by
  by_cases hγ : gamB P t = 0
  · simp only [termOf, kTerm, specTerm, val_mkJ, hγ, zero_mul, Rat.cast_zero]
    simp
  · have ht := one_le_of_gamB hγ
    simp only [termOf, kTerm]
    rw [val_specTerm_B' P (le_refl (rt + 2)) _ _ t t _ (t - 1) _ _ _ _ _ M u v (by omega)
      (by omega)]
    simp only [cond_true]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Letter d))), Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ' _ => ?_
    by_cases hw : P.live w
    · obtain ⟨st, hst⟩ := Option.isSome_iff_exists.1 hw
      rw [specW_of_run P _ hst, if_pos hw, locW_eq_mkL tab P hst]
      simp only [specB1]
      by_cases hlv : (locKey P rt st).2 ℓ' = true
      · rw [if_pos ((live_ext_iff_key P rt hst ℓ').2 hlv)]
        rw [pt_one' (by omega) _ _ _ _ (Kmax_pos tab (by omega)).ne' _ _]
      · rw [if_neg (fun h => hlv ((live_ext_iff_key P rt hst ℓ').1 h)),
          Qq_some_right (by rw [mkL_live]; simpa using hlv)]
        simp
    · rw [if_neg (not_live_ext P hw ℓ'), if_neg hw]
      simp

end Values

/-! ## The identity: the slice functional is the sum of the joint terms -/

section Identity

variable {V : Type} [Fintype V] [DecidableEq V]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {rt : ℕ} (tab : LocalTable d rt)

open Classical in
theorem sum_range_A (N t : ℕ) (cmp : Bool) (f : ℕ → ℝ) :
    ∑ t' ∈ Finset.range N, (if t' = t ∧ (cmp = false ∨ t' ≠ 0) then f t' else 0) =
      if t < N ∧ (cmp = false ∨ t ≠ 0) then f t else 0 := by
  by_cases ht : t < N
  · rw [Finset.sum_eq_single_of_mem t (Finset.mem_range.2 ht)]
    · by_cases hθ : cmp = false ∨ t ≠ 0
      · simp [ht, hθ]
      · simp [hθ]
    · intro t' _ hne
      simp [hne]
  · rw [if_neg (fun h => ht h.1)]
    refine Finset.sum_eq_zero fun t' ht' => ?_
    have : t' ≠ t := fun h => ht (h ▸ Finset.mem_range.1 ht')
    simp [this]

theorem sum_range_B (N t : ℕ) (f : ℕ → ℝ) :
    ∑ t' ∈ Finset.range N, (if t' + 1 = t then f t' else 0) =
      if 1 ≤ t ∧ t - 1 < N then f (t - 1) else 0 := by
  by_cases ht : 1 ≤ t ∧ t - 1 < N
  · rw [if_pos ht, Finset.sum_eq_single_of_mem (t - 1) (Finset.mem_range.2 ht.2)]
    · rw [if_pos (by omega)]
    · intro t' _ hne
      rw [if_neg (by omega)]
  · rw [if_neg ht]
    refine Finset.sum_eq_zero fun t' ht' => ?_
    rw [if_neg]
    have := Finset.mem_range.1 ht'
    omega

theorem sum_dep_mul {ι : Type*} [Fintype ι] {κ : ι → Type*} [∀ i, Fintype (κ i)] (a : ι → ℝ)
    (b : (i : ι) → κ i → ℝ) (G : ℝ) :
    ∑ i, a i * (∑ j, b i j) * G = ∑ i, ∑ j, a i * b i j * G := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]

theorem sum_swap_dep {ι : Type*} [Fintype ι] {κ : ι → Type*} [∀ i, Fintype (κ i)]
    {W : Type*} [Fintype W] (F : (i : ι) → κ i → W → ℝ) :
    ∑ i, ∑ j, ∑ w, F i j w = ∑ w, ∑ i, ∑ j, F i j w :=
  (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm

theorem sum_swap_dep3 {ι₀ : Type*} [Fintype ι₀] {ι : Type*} [Fintype ι] {κ : ι → Type*}
    [∀ i, Fintype (κ i)] {W : Type*} [Fintype W] (F : ι₀ → (i : ι) → κ i → W → ℝ) :
    ∑ ℓ, ∑ i, ∑ j, ∑ w, F ℓ i j w = ∑ w, ∑ ℓ, ∑ i, ∑ j, F ℓ i j w :=
  (Finset.sum_congr rfl fun ℓ _ => sum_swap_dep (F ℓ)).trans Finset.sum_comm

set_option maxHeartbeats 600000 in
open Classical in
/-- **The `A` part is the sum of the `A0`, `A1`, `A2` terms.** -/
theorem partA_eq (hd : 2 ≤ d) (P : DirectedProblem V d) (tabs : ℕ → PublicTable V d) {Lv : ℕ}
    (x : LPair V d Lv) (t : ℕ) (cmp : Bool) (ℓ₀ : Letter d) (M : TKey V d → E →L[ℝ] E)
    (u v : E) :
    -(2 * (if t < P.S.card ∧ (cmp = false ∨ t ≠ 0) then
        aPart P tab (pinRoot (evalPairL P tabs x)) cmp (readFn P (tabs t) u v M) t else 0)) =
      ∑ c : Bool, ∑ j : Fin (KMix x c t).len,
          ((termOf tab P tabs x t cmp ℓ₀ (.inl ⟨c, j⟩)).val P M u v +
            (termOf tab P tabs x t cmp ℓ₀ (.inr (.inl ⟨c, j⟩))).val P M u v) +
        ∑ ℓ : Letter d, ∑ c : Bool, ∑ j : Fin (KMix x c (t + 1)).len,
          (termOf tab P tabs x t cmp ℓ₀ (.inr (.inr (.inl (ℓ, ⟨c, j⟩))))).val P M u v := by
  simp only [val_A01 tab hd, val_A2 tab hd]
  rw [sum_swap_dep, sum_swap_dep3, ← Finset.sum_add_distrib]
  by_cases hc : t < P.S.card ∧ (cmp = false ∨ t ≠ 0)
  · rw [if_pos hc, aPart, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hw : P.live w
    · simp only [if_pos hw]
      rw [Fintype.sum_option]
      simp only [famOf_none, famOf_some]
      have hγ : ((gamA P cmp t : ℚ) : ℝ) = -2 / (d.factorial : ℝ) := by
        rw [gamA, if_pos hc]; push_cast; ring
      rw [hγ, sum_dep_mul]
      simp only [Finset.mul_sum, Finset.sum_mul, mul_add, neg_add, ← Finset.sum_neg_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ => ?_
        ring
      · refine Finset.sum_congr rfl fun ℓ _ => Finset.sum_congr rfl fun c _ =>
          Finset.sum_congr rfl fun j _ => ?_
        ring
    · simp [hw]
  · rw [if_neg hc]
    have hγ : gamA P cmp t = 0 := by rw [gamA, if_neg hc]
    simp [hγ]

open Classical in
/-- **The `B` part is the sum of the `B0`, `B1` terms.** -/
theorem partB_eq (hd : 2 ≤ d) (P : DirectedProblem V d) (tabs : ℕ → PublicTable V d) {Lv : ℕ}
    (x : LPair V d Lv) (t : ℕ) (cmp : Bool) (ℓ₀ : Letter d) (M : TKey V d → E →L[ℝ] E)
    (u v : E) :
    -(2 * (if 1 ≤ t ∧ t - 1 < P.S.card then
        bPart P tab (pinRoot (evalPairL P tabs x)) cmp (readFn P (tabs t) u v M) (t - 1)
        else 0)) =
      ∑ c : Bool, ∑ j : Fin (KMix x c (t - 1)).len,
          (termOf tab P tabs x t cmp ℓ₀ (.inr (.inr (.inr (.inl ⟨c, j⟩))))).val P M u v +
        ∑ ℓ : Letter d, ∑ c : Bool, ∑ j : Fin (KMix x c (t - 1 + 1)).len,
          (termOf tab P tabs x t cmp ℓ₀ (.inr (.inr (.inr (.inr (ℓ, ⟨c, j⟩)))))).val P M u v := by
  simp only [val_B0 tab hd, val_B1 tab hd]
  rw [sum_swap_dep, sum_swap_dep3, ← Finset.sum_add_distrib]
  by_cases hc : 1 ≤ t ∧ t - 1 < P.S.card
  · rw [if_pos hc, bPart, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hw : P.live w
    · simp only [if_pos hw]
      rw [Fintype.sum_option]
      simp only [famOf_none, famOf_some]
      have hγ : ((gamB P t : ℚ) : ℝ) = -2 / (d.factorial : ℝ) := by
        rw [gamB, if_pos hc]; push_cast; ring
      rw [hγ]
      simp only [Finset.mul_sum, Finset.sum_mul, mul_add, neg_add, ← Finset.sum_neg_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ℓ' _ => ?_
        ring
      · refine Finset.sum_congr rfl fun ℓ _ => Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ℓ' _ => ?_
        ring
    · simp [hw]
  · rw [if_neg hc]
    have hγ : gamB P t = 0 := by rw [gamB, if_neg hc]
    simp [hγ]

/-- **The identity of KD: the (A5) slice functional at the known state is exactly the sum of the
joint terms.** -/
theorem a5C_eq_terms (hd : 2 ≤ d) (P : DirectedProblem V d) (tabs : ℕ → PublicTable V d)
    {Lv : ℕ} (x : LPair V d Lv) (t : ℕ) (cmp : Bool) (ℓ₀ : Letter d) (u v : E)
    (M : TKey V d → E →L[ℝ] E) :
    a5C hd P (P.tableFactor tab) (evalPairL P tabs x) cmp (slice t (readFn P (tabs t) u v M)) =
      ∑ i : TIdx x t, (termOf tab P tabs x t cmp ℓ₀ i).val P M u v := by
  rw [a5C_eq, lossInner_yOf, sum_range_A, sum_range_B, mul_add, neg_add,
    partA_eq tab hd P tabs x t cmp ℓ₀ M u v, partB_eq tab hd P tabs x t cmp ℓ₀ M u v]
  simp only [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_prod_type,
    Finset.sum_add_distrib]
  ring

end Identity

end I4

end CritFPTAS
