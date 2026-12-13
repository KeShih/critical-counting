import CriticalCounting.Ising.Device.Candidates
import CriticalCounting.Ising.WalkNorm.RetainedBudget

/-!
# The coefficient device, steps (c)–(d): retained conditional laws and the mass deficit (§1.4)

Section 1.4 of *Critical Ising and Hard-Core Counting: compact self-contained proof*
(paper lines 188–192, 233–236):

> For positive approximations take slightly downward rounded unnormalized masses and use their
> retained conditional laws. They are dominated by the true unrestricted measures: at a parent
> this follows by the product of dominated child measures, truncation, and downward rounding.
> Thus the loss equals a nonnegative mass-deficit function. [...] Multiply the retained component
> masses, restore `ξ^{−k}`, and sum the at most `4^k` shapes at each order.

## Objects (all exact real arithmetic, for a fixed query residual `W`)

A *component* is a cycle `C` through its entry `c` together with its ordered children; it is
indexed by the plane shape `a` of its child forest. For a per-component factor
`φ a c C` (`a` = child shape, `c` = entry, `C` = cycle):

* `fwt φ l F`: the product of `φ` over the components of the forest `F` along the slots `l`;
* `cmass φ a c = ∑_{C ∋ c} ∑_{K} φ a c C · fwt φ (ord c C) K`: the component mass;
* `place cm s l`: the placement mass of a forest shape `s` along the slots `l` when every
  top-level component of shape `a` at site `c` weighs `cm a c` (launch here, or move to the
  next site; several children per site).

`sum_fwt`: `∑_{F unmasked of shape s along l} fwt φ l F = place (cmass φ) s l` (the product of
the children's measures integrates to the product of their masses).

* Exact unrestricted masses: `φ = env` (`∏_{e∈C} w_e`), `exactMass = cmass env`;
  `fwt env = weight w` on unmasked forests.
* Retained masses: arbitrary numbers `m a c` ("downward rounded"), with the computed mass
  `compHat m a c = ∑_C w(C) · place m a (ord c C)` (the mass of the component given the retained
  child masses) and `Dominated m : 0 ≤ m ≤ compHat m` (downward rounding, pruning to `0`, a cap
  that drops part of the mass, and numerical integration error absorbed by rounding further down
  are all of this form). The retained law of a component is its true conditional law with
  children masses `m`, rescaled by `ratio m a c = m a c / compHat m a c ∈ [0, 1]`:
  `φ_ret = ratio · env`.

## Main results

* `cmass_ret` (**retained laws are consistent**): under `Dominated m`, `cmass φ_ret = m`; so the
  retained measure of shape `s` at `x` has total mass exactly `m s x`, and
  `normalized_ret`: it is `m s x` times a probability law (`ν ≥ 0`, `∑ ν = 1`), the product of the
  locally normalized component laws (`comp_normalized`: each component's conditional law, given its
  entry, sums to one).
* `fwt_ret_le` (**domination**): `0 ≤ fwt φ_ret ≤ fwt env` pointwise on trees.
* `mass_le_exact`: `m ≤ exactMass`.
* `shape_bias` (**the loss is a mass deficit**): for any observation `|g| ≤ 1`,
  `|∑_T kept(T) g(T) − ∑_T env(T) g(T)| ≤ exactMass s x − m s x`.
* `deficit_eq`, `place_sub`: the deficit recursion (local rounding loss plus the children's
  deficits inserted one at a time) — the input of the loss propagation (4).
* `dominated_exact`, `compHat_exact`: the exact masses are dominated with zero loss.
* `fwt_launch` (**the obstruction to a single Markov forest**): launching children with weight
  `m` while leaving their tapes unnormalized produces the retained measure times
  `∏ compHat(child, entry)`; recovering the retained law needs a division by the local
  normalization at every child entry (the paper's Tape 2).

## Deviations

* The paper's discount `ξ` per component is not built in (exact identities are invariant under it;
  it only enters the analytic majorization by `T*`, in `Stability/`).
* The masses are indexed by (child shape, entry); the paper's rounding happens on these numbers.
  How they are computed (the positive tape of one component) is not formalized here.
-/

noncomputable section
open Finset
set_option linter.unusedSectionVars false

namespace CriticalCounting.Ising.Device

open WeightedMultigraph AncestorMask PlaneShape

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (H : WeightedMultigraph V E) (ord : V → Finset E → List V) (W : Finset V)

/-- Product of the per-component factors over the components of a forest along its slots. -/
def fwt (φ : PlaneShape → V → Finset E → ℝ) : List V → CycleForest E → ℝ
  | [], _ => 1
  | _ :: _, .nil => 1
  | _ :: cs, .skip F => fwt φ cs F
  | c :: cs, .cons C K F => φ (PlaneShape.erase K) c C * fwt φ (ord c C) K * fwt φ (c :: cs) F

/-- Placement mass of the forest shape `s` along the slots `l`, with component masses `cm`. -/
def place (cm : PlaneShape → V → ℝ) : PlaneShape → List V → ℝ
  | .nil, _ => 1
  | .branch _ _, [] => 0
  | .branch a b, c :: cs => place cm (.branch a b) cs + cm a c * place cm b (c :: cs)
termination_by s l => (s.nodes, l.length)
decreasing_by
  · exact Prod.Lex.right _ (by simp)
  · exact Prod.Lex.left _ _ (by simp only [PlaneShape.nodes]; omega)

lemma place_nil (cm : PlaneShape → V → ℝ) (l : List V) : place cm .nil l = 1 := by
  cases l <;> rw [place]

lemma place_branch_nil (cm : PlaneShape → V → ℝ) (a b : PlaneShape) :
    place cm (.branch a b) [] = 0 := by
  rw [place]

lemma place_branch_cons (cm : PlaneShape → V → ℝ) (a b : PlaneShape) (c : V) (cs : List V) :
    place cm (.branch a b) (c :: cs) = place cm (.branch a b) cs + cm a c * place cm b (c :: cs) := by
  rw [place]

/-- The component mass: all cycles through the entry, all unmasked child forests of shape `a`. -/
def cmass (φ : PlaneShape → V → Finset E → ℝ) (a : PlaneShape) (c : V) : ℝ :=
  ∑ C ∈ H.polymersThrough c W, ∑ K ∈ unmaskedSet H ord W a (ord c C), φ a c C * fwt ord φ (ord c C) K

/-- **Integrating the children.** -/
theorem sum_fwt (φ : PlaneShape → V → Finset E → ℝ) (s : PlaneShape) (l : List V) :
    ∑ F ∈ unmaskedSet H ord W s l, fwt ord φ l F = place (cmass H ord W φ) s l := by
  induction s generalizing l with
  | nil =>
    rw [place_nil]
    induction l with
    | nil => rw [unmaskedSet_nil_nil, sum_singleton, fwt]
    | cons c cs ih =>
      rw [unmaskedSet_nil_cons, sum_image (fun _ _ _ _ h => CycleForest.skip.inj h)]
      simpa only [fwt] using ih
  | branch a b iha ihb =>
    induction l with
    | nil => rw [unmaskedSet_branch_nil, place_branch_nil, sum_empty]
    | cons c cs ih =>
      have hdisj : Disjoint ((unmaskedSet H ord W (.branch a b) cs).image CycleForest.skip)
          ((H.polymersThrough c W).biUnion fun C =>
            (unmaskedSet H ord W a (ord c C) ×ˢ unmaskedSet H ord W b (c :: cs)).image
              fun q => CycleForest.cons C q.1 q.2) := by
        refine disjoint_left.2 fun F h1 h2 => ?_
        obtain ⟨F', _, rfl⟩ := mem_image.1 h1
        simp at h2
      rw [unmaskedSet_branch_cons, sum_union hdisj,
        sum_image (fun _ _ _ _ h => CycleForest.skip.inj h), place_branch_cons]
      simp only [fwt]
      rw [ih]
      congr 1
      rw [sum_biUnion]
      · rw [cmass, sum_mul]
        refine sum_congr rfl fun C _ => ?_
        rw [sum_image]
        · rw [sum_product, sum_mul, ← ihb (c :: cs)]
          refine sum_congr rfl fun K hK => ?_
          rw [mul_sum]
          refine sum_congr rfl fun F _ => ?_
          have hKa := ((mem_unmaskedSet H ord W a _ K).1 hK).2
          show φ (PlaneShape.erase K) c C * fwt ord φ (ord c C) K * fwt ord φ (c :: cs) F = _
          rw [hKa]
        · intro q₁ _ q₂ _ h
          obtain ⟨_, h2, h3⟩ := CycleForest.cons.inj h
          exact Prod.ext h2 h3
      · intro C₁ _ C₂ _ hne
        refine disjoint_left.2 fun F h1 h2 => hne ?_
        simp only [mem_image] at h1 h2
        obtain ⟨q₁, _, rfl⟩ := h1
        obtain ⟨q₂, _, h⟩ := h2
        exact (CycleForest.cons.inj h).1.symm

theorem cmass_eq (φ : PlaneShape → V → Finset E → ℝ) (a : PlaneShape) (c : V) :
    cmass H ord W φ a c =
      ∑ C ∈ H.polymersThrough c W, φ a c C * place (cmass H ord W φ) a (ord c C) := by
  rw [cmass]
  refine sum_congr rfl fun C _ => ?_
  rw [← sum_fwt H ord W φ a (ord c C), mul_sum]

/-- `place cm s l` only uses `cm` on shapes with fewer nodes than `s`. -/
theorem place_congr {cm cm' : PlaneShape → V → ℝ} (s : PlaneShape)
    (h : ∀ b : PlaneShape, b.nodes < s.nodes → ∀ c, cm b c = cm' b c) (l : List V) :
    place cm s l = place cm' s l := by
  induction s generalizing l with
  | nil => rw [place_nil, place_nil]
  | branch a b iha ihb =>
    induction l with
    | nil => rw [place_branch_nil, place_branch_nil]
    | cons c cs ih =>
      rw [place_branch_cons, place_branch_cons, ih,
        h a (by simp only [PlaneShape.nodes]; omega) c,
        ihb (fun b' hb' c' => h b' (by simp only [PlaneShape.nodes]; omega) c')]

theorem place_nonneg {cm : PlaneShape → V → ℝ} (hcm : ∀ a c, 0 ≤ cm a c) (s : PlaneShape)
    (l : List V) : 0 ≤ place cm s l := by
  induction s generalizing l with
  | nil => rw [place_nil]; norm_num
  | branch a b iha ihb =>
    induction l with
    | nil => rw [place_branch_nil]
    | cons c cs ih =>
      rw [place_branch_cons]
      exact add_nonneg ih (mul_nonneg (hcm a c) (ihb _))

theorem place_mono {cm cm' : PlaneShape → V → ℝ} (hcm : ∀ a c, 0 ≤ cm a c)
    (hle : ∀ a c, cm a c ≤ cm' a c) (s : PlaneShape) (l : List V) :
    place cm s l ≤ place cm' s l := by
  induction s generalizing l with
  | nil => rw [place_nil, place_nil]
  | branch a b iha ihb =>
    induction l with
    | nil => rw [place_branch_nil, place_branch_nil]
    | cons c cs ih =>
      rw [place_branch_cons, place_branch_cons]
      exact add_le_add ih (mul_le_mul (hle a c) (ihb _) (place_nonneg hcm _ _)
        ((hcm a c).trans (hle a c)))

/-- **Insertion of the children's deficits** (exact telescoping at one site): lowering the
component masses from `f` to `g` lowers the placement mass by the next sites' loss, plus the
loss of the child launched here times the remaining full placements, plus the deficit of the
later children. -/
theorem place_sub (f g : PlaneShape → V → ℝ) (a b : PlaneShape) (c : V) (cs : List V) :
    place f (.branch a b) (c :: cs) - place g (.branch a b) (c :: cs) =
      (place f (.branch a b) cs - place g (.branch a b) cs) +
        (f a c - g a c) * place f b (c :: cs) +
          g a c * (place f b (c :: cs) - place g b (c :: cs)) := by
  rw [place_branch_cons, place_branch_cons]
  ring

/-! ### Exact unrestricted masses -/

/-- The envelope factor of a component: `w(C) = ∏_{e ∈ C} w_e`. -/
def envφ (w : E → ℝ) : PlaneShape → V → Finset E → ℝ := fun _ _ C => ∏ e ∈ C, w e

/-- The exact unrestricted component masses (envelope weights, no masks). -/
def exactMass (w : E → ℝ) : PlaneShape → V → ℝ := cmass H ord W (envφ w)

theorem fwt_env (w : E → ℝ) (l : List V) (F : CycleForest E) (hF : Unmasked ord H W l F) :
    fwt ord (envφ w) l F = F.weight w := by
  induction F generalizing l with
  | nil => cases l <;> simp [fwt, CycleForest.weight]
  | skip F ih =>
    cases l with
    | nil => simp [Unmasked] at hF
    | cons c cs => rw [fwt, CycleForest.weight]; exact ih cs hF
  | cons C K F ihK ihF =>
    cases l with
    | nil => simp [Unmasked] at hF
    | cons c cs =>
      rw [Unmasked] at hF
      rw [fwt, CycleForest.weight, ihK _ hF.2.1, ihF _ hF.2.2]
      rfl

/-- The tree weight of a candidate for a per-component factor `φ`; the root component has
child shape `s`. -/
def treeWt (φ : PlaneShape → V → Finset E → ℝ) (s : PlaneShape) (x : V)
    (T : (_ : Finset E) × CycleForest E) : ℝ :=
  φ s x T.1 * fwt ord φ (ord x T.1) T.2

theorem sum_treeWt (φ : PlaneShape → V → Finset E → ℝ) (s : PlaneShape) (x : V) :
    ∑ T ∈ candidates H ord W x s, treeWt ord φ s x T = cmass H ord W φ s x := by
  rw [candidates, sum_sigma, cmass]
  rfl

theorem treeWt_env (w : E → ℝ) {s : PlaneShape} {x : V} {T : (_ : Finset E) × CycleForest E}
    (hT : T ∈ candidates H ord W x s) : treeWt ord (envφ w) s x T = envW w T := by
  have h := ((mem_candidates H ord).1 hT).1.2.1
  rw [treeWt, fwt_env H ord W w _ _ h, envW]
  rfl

/-! ### Retained masses -/

/-- The mass of a component computed from the retained masses `m` of its children. -/
def compHat (w : E → ℝ) (m : PlaneShape → V → ℝ) (a : PlaneShape) (c : V) : ℝ :=
  ∑ C ∈ H.polymersThrough c W, (∏ e ∈ C, w e) * place m a (ord c C)

/-- Downward rounding (pruning, caps and numerical errors absorbed): `0 ≤ m ≤ compHat m`. -/
def Dominated (w : E → ℝ) (m : PlaneShape → V → ℝ) : Prop :=
  ∀ a c, 0 ≤ m a c ∧ m a c ≤ compHat H ord W w m a c

/-- The rescaling of the true conditional law of a component to its retained mass. -/
def ratio (w : E → ℝ) (m : PlaneShape → V → ℝ) (a : PlaneShape) (c : V) : ℝ :=
  m a c / compHat H ord W w m a c

/-- The retained per-component factor. -/
def retφ (w : E → ℝ) (m : PlaneShape → V → ℝ) : PlaneShape → V → Finset E → ℝ :=
  fun a c C => ratio H ord W w m a c * ∏ e ∈ C, w e

variable {H ord W}

lemma ratio_mul_compHat {w : E → ℝ} {m : PlaneShape → V → ℝ} (hm : Dominated H ord W w m)
    (a : PlaneShape) (c : V) : ratio H ord W w m a c * compHat H ord W w m a c = m a c := by
  rcases (hm a c).1.trans (hm a c).2 |>.eq_or_lt with h | h
  · have : m a c = 0 := le_antisymm (h ▸ (hm a c).2) (hm a c).1
    rw [ratio, ← h, this, zero_div, zero_mul]
  · rw [ratio, div_mul_cancel₀ _ h.ne']

lemma ratio_mem {w : E → ℝ} {m : PlaneShape → V → ℝ} (hm : Dominated H ord W w m)
    (a : PlaneShape) (c : V) : 0 ≤ ratio H ord W w m a c ∧ ratio H ord W w m a c ≤ 1 := by
  refine ⟨div_nonneg (hm a c).1 ((hm a c).1.trans (hm a c).2), ?_⟩
  rcases (hm a c).1.trans (hm a c).2 |>.eq_or_lt with h | h
  · rw [ratio, ← h, div_zero]; norm_num
  · exact div_le_one_of_le₀ (hm a c).2 h.le

/-- **Local normalization of a component**: the retained conditional law of a component, given
its entry `c`, has total mass `m a c`; divided by `m a c` it is a probability law over (cycle,
placements). -/
theorem comp_normalized {w : E → ℝ} {m : PlaneShape → V → ℝ} (hm : Dominated H ord W w m)
    (a : PlaneShape) (c : V) :
    ∑ C ∈ H.polymersThrough c W, retφ H ord W w m a c C * place m a (ord c C) = m a c := by
  rw [← ratio_mul_compHat hm a c, compHat, mul_sum]
  refine sum_congr rfl fun C _ => ?_
  rw [retφ]
  ring

/-- **The retained laws are consistent:** their component masses are the retained masses. -/
theorem cmass_ret {w : E → ℝ} {m : PlaneShape → V → ℝ} (hm : Dominated H ord W w m) :
    ∀ a c, cmass H ord W (retφ H ord W w m) a c = m a c := by
  intro a
  induction h : a.nodes using Nat.strong_induction_on generalizing a with
  | _ n ih =>
    intro c
    rw [cmass_eq, ← comp_normalized hm a c]
    refine sum_congr rfl fun C _ => ?_
    congr 1
    exact place_congr a (fun b hb c' => ih b.nodes (h ▸ hb) b rfl c') _

theorem fwt_mono {φ ψ : PlaneShape → V → Finset E → ℝ}
    (h : ∀ a c C, 0 ≤ φ a c C ∧ φ a c C ≤ ψ a c C) (l : List V) (F : CycleForest E) :
    0 ≤ fwt ord φ l F ∧ fwt ord φ l F ≤ fwt ord ψ l F := by
  induction F generalizing l with
  | nil => cases l <;> simp [fwt]
  | skip F ih => cases l with
    | nil => simp [fwt]
    | cons c cs => simpa only [fwt] using ih cs
  | cons C K F ihK ihF => cases l with
    | nil => simp [fwt]
    | cons c cs =>
      simp only [fwt]
      obtain ⟨h1, h2⟩ := h (PlaneShape.erase K) c C
      obtain ⟨k1, k2⟩ := ihK (ord c C)
      obtain ⟨f1, f2⟩ := ihF (c :: cs)
      refine ⟨mul_nonneg (mul_nonneg h1 k1) f1, ?_⟩
      exact mul_le_mul (mul_le_mul h2 k2 k1 (h1.trans h2)) f2 f1
        (mul_nonneg (h1.trans h2) (k1.trans k2))

lemma retφ_le {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) {m : PlaneShape → V → ℝ}
    (hm : Dominated H ord W w m) (a : PlaneShape) (c : V) (C : Finset E) :
    0 ≤ retφ H ord W w m a c C ∧ retφ H ord W w m a c C ≤ envφ w a c C := by
  obtain ⟨r0, r1⟩ := ratio_mem hm a c
  have hp : 0 ≤ ∏ e ∈ C, w e := prod_nonneg fun e _ => hw e
  exact ⟨mul_nonneg r0 hp, mul_le_of_le_one_left hp r1⟩

/-- **Domination**: the retained tree measure is pointwise between `0` and the envelope weight. -/
theorem treeWt_ret_le {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) {m : PlaneShape → V → ℝ}
    (hm : Dominated H ord W w m) (s : PlaneShape) (x : V) (T : (_ : Finset E) × CycleForest E) :
    0 ≤ treeWt ord (retφ H ord W w m) s x T ∧
      treeWt ord (retφ H ord W w m) s x T ≤ treeWt ord (envφ w) s x T := by
  obtain ⟨a0, a1⟩ := retφ_le hw hm s x T.1
  obtain ⟨b0, b1⟩ := fwt_mono (ord := ord) (retφ_le hw hm) (ord x T.1) T.2
  exact ⟨mul_nonneg a0 b0, mul_le_mul a1 b1 b0 (a0.trans a1)⟩

/-- The retained masses never exceed the exact unrestricted masses. -/
theorem mass_le_exact {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) {m : PlaneShape → V → ℝ}
    (hm : Dominated H ord W w m) (a : PlaneShape) (c : V) : m a c ≤ exactMass H ord W w a c := by
  rw [← cmass_ret hm a c, exactMass, cmass, cmass]
  refine sum_le_sum fun C _ => sum_le_sum fun K _ => ?_
  obtain ⟨a0, a1⟩ := retφ_le hw hm a c C
  obtain ⟨b0, b1⟩ := fwt_mono (ord := ord) (retφ_le hw hm) (ord c C) K
  exact mul_le_mul a1 b1 b0 (a0.trans a1)

/-- **Normalized retained law (step (c)).** If `m s x > 0`, the retained measure of shape `s` at
`x` is `m s x` times a probability law `ν` on the candidates, the product of the locally normalized
component laws (`comp_normalized`); every observation sum is `m s x · E_ν[g]`. -/
theorem normalized_ret {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) {m : PlaneShape → V → ℝ}
    (hm : Dominated H ord W w m) (s : PlaneShape) (x : V) (hpos : 0 < m s x)
    (g : (_ : Finset E) × CycleForest E → ℝ) :
    let ν := fun T => treeWt ord (retφ H ord W w m) s x T / m s x
    (∀ T, 0 ≤ ν T) ∧ ∑ T ∈ candidates H ord W x s, ν T = 1 ∧
      ∑ T ∈ candidates H ord W x s, treeWt ord (retφ H ord W w m) s x T * g T =
        m s x * ∑ T ∈ candidates H ord W x s, ν T * g T := by
  intro ν
  refine ⟨fun T => div_nonneg (treeWt_ret_le hw hm s x T).1 hpos.le, ?_, ?_⟩
  · simp only [ν]
    rw [← sum_div, sum_treeWt, cmass_ret hm, div_self hpos.ne']
  · rw [mul_sum]
    refine sum_congr rfl fun T _ => ?_
    simp only [ν]
    field_simp

/-- **(d) The loss is a mass deficit.** For every observation of modulus at most one, replacing
the true unrestricted measure of shape `s` at `x` by the retained one changes the observation sum
by at most the root mass deficit `exactMass s x − m s x`. -/
theorem shape_bias {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) {m : PlaneShape → V → ℝ}
    (hm : Dominated H ord W w m) (s : PlaneShape) (x : V)
    (g : (_ : Finset E) × CycleForest E → ℝ)
    (hg : ∀ T ∈ candidates H ord W x s, |g T| ≤ 1) :
    |∑ T ∈ candidates H ord W x s, treeWt ord (retφ H ord W w m) s x T * g T -
        ∑ T ∈ candidates H ord W x s, envW w T * g T| ≤
      exactMass H ord W w s x - m s x := by
  have h := WalkNorm.RetainedBudget.signed_deficit (candidates H ord W x s)
    (fun T => envW w T) (fun T => treeWt ord (retφ H ord W w m) s x T) g
    (fun T hT => (treeWt_ret_le hw hm s x T).2.trans_eq (treeWt_env H ord W w hT)) hg
  have he : ∑ T ∈ candidates H ord W x s, envW w T = exactMass H ord W w s x := by
    rw [exactMass, ← sum_treeWt]
    exact sum_congr rfl fun T hT => (treeWt_env H ord W w hT).symm
  rw [he, sum_treeWt, cmass_ret hm] at h
  simpa only [mul_comm (g _)] using h

/-- The exact masses are a fixed point of the component-mass map. -/
theorem compHat_exact (w : E → ℝ) (a : PlaneShape) (c : V) :
    compHat H ord W w (exactMass H ord W w) a c = exactMass H ord W w a c := by
  rw [compHat, exactMass, cmass_eq]
  rfl

theorem exactMass_nonneg {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) (a : PlaneShape) (c : V) :
    0 ≤ exactMass H ord W w a c :=
  sum_nonneg fun _ _ => sum_nonneg fun K _ =>
    mul_nonneg (prod_nonneg fun e _ => hw e)
      (fwt_mono (ord := ord) (ψ := envφ w) (fun _ _ _ => ⟨prod_nonneg fun e _ => hw e, le_rfl⟩)
        _ K).1

/-- Exact masses are dominated, with zero local loss (non-vacuity of `Dominated`). -/
theorem dominated_exact {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) :
    Dominated H ord W w (exactMass H ord W w) :=
  fun a c => ⟨exactMass_nonneg hw a c, (compHat_exact w a c).ge⟩

/-- **Why a single Markov forest over-counts.** If each child component is launched with weight
equal to its retained mass `m` (as in the paper's mass-proportional batch offers) but its own tape
is *not* normalized, the resulting measure of a forest is the retained measure times the product of
the computed masses `compHat` of all launched components: removing them needs a division by the
local normalization at every child entry. -/
theorem fwt_launch {w : E → ℝ} {m : PlaneShape → V → ℝ} (hm : Dominated H ord W w m)
    (l : List V) (F : CycleForest E) :
    fwt ord (fun a c C => m a c * ∏ e ∈ C, w e) l F =
      fwt ord (retφ H ord W w m) l F * fwt ord (fun a c _ => compHat H ord W w m a c) l F := by
  induction F generalizing l with
  | nil => cases l <;> simp [fwt]
  | skip F ih => cases l with
    | nil => simp [fwt]
    | cons c cs => simpa only [fwt] using ih cs
  | cons C K F ihK ihF => cases l with
    | nil => simp [fwt]
    | cons c cs =>
      simp only [fwt, ihK, ihF, retφ]
      rw [← ratio_mul_compHat hm (PlaneShape.erase K) c]
      ring

/-- **Deficit recursion (step (d)).** The root deficit of a component is its local rounding loss
plus the cycle-weighted placement deficit of its children. -/
theorem deficit_eq (w : E → ℝ) (m : PlaneShape → V → ℝ) (a : PlaneShape) (c : V) :
    exactMass H ord W w a c - m a c =
      (compHat H ord W w m a c - m a c) +
        ∑ C ∈ H.polymersThrough c W, (∏ e ∈ C, w e) *
          (place (exactMass H ord W w) a (ord c C) - place m a (ord c C)) := by
  rw [exactMass, cmass_eq, compHat, ← exactMass]
  simp only [mul_sub, sum_sub_distrib, envφ]
  ring

end CriticalCounting.Ising.Device
