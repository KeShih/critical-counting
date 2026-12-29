import CritFPTAS.d6phiFinal
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Sym.Card

/-!
# SC-WORDS: the (W1) direction, the (W2) forms and the (W9) witness count (`SCWordsLocal`)

Obligation `scwords`. Design log: `reports/SCWORDS-design.md`. This module is **sorry-free**:
definitions and proved lemmas only.

## Sources

* (W1), `words.md:7–13`: "A direction refers to the function
  `M_i=Σ_{x side at v_i}Y_{v_i,x}-(d-1)F_i=Σ_{j=1}^d(d𝟙_{J_i=j}-1)(σ_{r_i(j)}-p_0)`, where `r_i(j)` are
  the forward neighbors in a fixed order, `J_i` the chosen index in this order and missing spins are
  zero. … A direction is centered over the bare choice conditional on every spin and the path up to
  arrival." With `Y_{u,x}=p(1-σ_u)-σ_x`, `F_i=p(1-a_i)-a_{i+1}`, `p=1/d` (`pivots.md:3`).
  SC-PROJECTION's form (`projection.md:134`): "the `d` forward slots of coefficients
  `a_{ix}=1-d𝟙_{J_i=x}` on a directional row. … The input is `Y_i=Σ_x a_{ix}Y_{v_i,x}`."
* (W2), `words.md:17–25`: "Free words now have one of the three forms `O`: `Y_{u,x}Y_{v,y}f`, `x,y`
  distinct side leaves …; `D`: `M_i`, `i` at a fixed offset …; `P`: `Y_{u,x}f`."
* (W9), `words.md:136–140`: "Each separated span uses one witness among the permanent positions
  within its `g`-enlargement, with ties fixed deterministically. … For a permanent set of size `N`,
  the additional count of possible witnesses is bounded by `C_η^{1+k}e^{ηN}` (W9) by ordered subset
  selection with bounded multiplicity and the binomial theorem."

## Contents

* (W1): `yInc`, `fPiv`, `dirM` (definitions); `dirM_eq`, `w1_eq` (the (W1) identity, for every
  `p₀`), `w1_proj` (SC-PROJECTION's coefficient form), `w1_centered` (centered over the bare choice)
  — all **proved**.
* (W2): `w2_forms` — every final free word of the root reduction is of type `O` (`CO x y`, `x ≠ y`),
  `P` (`CP x`) or `D` (`CD i`), with its incidences inside its span — **proved** from the root
  `finals_finished`, `final_facts`.
* (W9): `multichoose_le_exp` (`multichoose N r ≤ e^{ηN}(1−e^{−η})^{−r}`), `w9_forall` (the (W9) count
  of witness multisets, for every `η`) — **proved**; the deterministic witness rule `InEnl`, `witOf`,
  the witness lists `witnessLists`, and the sorted position lists `SortedIn` (definitions).

Reused (exact names): `CritFPTAS.SC.Phi.{finals_finished, final_facts, Inv, WWord.StPos, words,
unfinishedAny, Item.isUnf, WSt}` (root); Mathlib `Nat.multichoose`, `Nat.multichoose_succ_succ`,
`Sym.card_sym_eq_multichoose`, `Fintype.card_coe`, `Finset.sum_erase_eq_sub`.
-/

namespace CritFPTAS.SC.Words

open Real Finset

/-! ## 1. (W1) -/

/-- The incidence `Y_{u,x} = p(1 − σ_u) − σ_x`, `p = 1/d` (`pivots.md:3`). -/
noncomputable def yInc (d : ℕ) (σu σx : ℝ) : ℝ := 1 / (d : ℝ) * (1 - σu) - σx

/-- The transition factor `F_i = p(1 − a_i) − a_{i+1}` (`pivots.md:3`). -/
noncomputable def fPiv (d : ℕ) (a a' : ℝ) : ℝ := 1 / (d : ℝ) * (1 - a) - a'

/-- **The direction** `M_i = Σ_{x side at v_i} Y_{v_i,x} − (d−1)F_i` (`words.md:10`): `a` is the pivot
spin `a_i`, `σ j` the spin of the `j`-th forward neighbour `r_i(j)` (zero if missing), `J` the chosen
index, so that the next pivot spin is `a_{i+1} = σ J` and the sides are the other `d − 1`. -/
noncomputable def dirM (d : ℕ) (a : ℝ) (σ : Fin d → ℝ) (J : Fin d) : ℝ :=
  (∑ j ∈ univ.erase J, yInc d a (σ j)) - ((d : ℝ) - 1) * fPiv d a (σ J)

/-- The closed form `M_i = d·σ_{r_i(J_i)} − Σ_j σ_{r_i(j)}`. -/
theorem dirM_eq {d : ℕ} (a : ℝ) (σ : Fin d → ℝ) (J : Fin d) :
    dirM d a σ J = (d : ℝ) * σ J - ∑ j, σ j := by
  unfold dirM yInc fPiv
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ J), Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **(W1)** (`words.md:10–11`): `M_i = Σ_j (d𝟙_{J_i=j} − 1)(σ_{r_i(j)} − p₀)`, for every constant
`p₀` (the source uses `p₀ = 1/(d+1)`). -/
theorem w1_eq {d : ℕ} (a : ℝ) (σ : Fin d → ℝ) (J : Fin d) (p0 : ℝ) :
    dirM d a σ J = ∑ j, ((d : ℝ) * (if J = j then 1 else 0) - 1) * (σ j - p0) := by
  rw [dirM_eq]
  have e : ∀ j, ((d : ℝ) * (if J = j then 1 else 0) - 1) * (σ j - p0) =
      (if J = j then (d : ℝ) * (σ j - p0) else 0) - (σ j - p0) := by
    intro j; split_ifs <;> ring
  simp only [e, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **SC-PROJECTION's directional row** (`projection.md:134`): `M_i = Σ_x a_{ix} Y_{v_i,x}` with
`a_{ix} = 1 − d𝟙_{J_i=x}` over the `d` forward slots. -/
theorem w1_proj {d : ℕ} (a : ℝ) (σ : Fin d → ℝ) (J : Fin d) :
    dirM d a σ J = ∑ j, (1 - (d : ℝ) * (if J = j then 1 else 0)) * yInc d a (σ j) := by
  rw [dirM_eq]
  unfold yInc
  have e : ∀ j, (1 - (d : ℝ) * (if J = j then 1 else 0)) * (1 / (d : ℝ) * (1 - a) - σ j) =
      (1 / (d : ℝ) * (1 - a) - σ j) -
        (if J = j then (d : ℝ) * (1 / (d : ℝ) * (1 - a) - σ j) else 0) := by
    intro j; split_ifs <;> ring
  simp only [e, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **A direction is centered over the bare choice** (`words.md:13`): the uniform average over the
chosen index `J` of `M_i` vanishes, for every spin assignment. -/
theorem w1_centered {d : ℕ} (a : ℝ) (σ : Fin d → ℝ) : ∑ J, dirM d a σ J = 0 := by
  simp only [dirM_eq, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-! ## 2. (W2): the three forms of the final free words -/

section W2

open CritFPTAS.SC.Phi

variable {d : ℕ}

theorem mem_of_mem_words {c : List (Item d)} {w : WWord d} (h : w ∈ words c) : Item.wd w ∈ c := by
  unfold words at h
  obtain ⟨it, hit, he⟩ := List.mem_filterMap.mp h
  cases it with
  | ob a b att => simp at he
  | wd x => simp at he; rw [← he]; exact hit

/-- **(W2) forms** (`words.md:17–25`): every final free word of the root reduction is completed, of
type `O` (`CO x y` with distinct side leaves `x ≠ y`), `P` (`CP x`) or `D` (`CD i`), and its incidences
lie in its span ("`i` at a fixed offset"). **Proved** from the root `finals_finished` (Theorem T) and
`final_facts` (Lemma I, (I4)). -/
theorem w2_forms {g c₁ : ℕ} {c f : List (Item d)} (hc : InitOK g c₁ c) (hg : 2 ≤ g)
    (hf : some f ∈ finals g c) :
    ∀ w ∈ words f,
      (∃ x y, w.st = WSt.CO x y ∧ x ≠ y ∧ w.s ≤ x.piv ∧ x.piv ≤ w.e ∧ w.s ≤ y.piv ∧ y.piv ≤ w.e) ∨
      (∃ x, w.st = WSt.CP x ∧ w.s ≤ x.piv ∧ x.piv ≤ w.e) ∨
      (∃ i, w.st = WSt.CD i ∧ w.s ≤ i ∧ i ≤ w.e) := by
  intro w hw
  obtain ⟨f', hf', hun⟩ := finals_finished hc hg (some f) hf
  cases hf'
  have hpos := ((final_facts hc hg hf).pos w hw).2
  have hunf : w.st.unfinished = false := by
    have hmem := mem_of_mem_words hw
    unfold unfinishedAny at hun
    have := List.any_eq_false.mp hun (Item.wd w) hmem
    simpa [Item.isUnf] using this
  unfold WWord.StPos at hpos
  cases hst : w.st with
  | U1 x => rw [hst] at hunf; simp [WSt.unfinished] at hunf
  | U2 i L => rw [hst] at hunf; simp [WSt.unfinished] at hunf
  | U3 x i => rw [hst] at hunf; simp [WSt.unfinished] at hunf
  | CO x y => rw [hst] at hpos; exact Or.inl ⟨x, y, rfl, hpos⟩
  | CP x => rw [hst] at hpos; exact Or.inr (Or.inl ⟨x, rfl, hpos⟩)
  | CD i => rw [hst] at hpos; exact Or.inr (Or.inr ⟨i, rfl, hpos⟩)

end W2

/-! ## 3. (W9) -/

/-- **The multiset count with an exponential rate** (derivation B §2.5: "From
`Σ_N binom(N,r)x^N = x^r(1−x)^{−(r+1)}`, `binom(N,r) ≤ e^{ηN}(1−e^{−η})^{−(r+1)}`"; here for multisets):
`multichoose N r ≤ e^{ηN}·(1 − e^{−η})^{−r}` for every `η > 0`. -/
theorem multichoose_le_exp {η : ℝ} (hη : 0 < η) :
    ∀ N r : ℕ, (Nat.multichoose N r : ℝ) ≤ exp (η * N) * ((1 - exp (-η))⁻¹) ^ r := by
  set x := exp (-η) with hx
  have hx0 : 0 < x := Real.exp_pos _
  have hx1 : x < 1 := by rw [hx, Real.exp_lt_one_iff]; linarith
  have hb0 : 0 < (1 - x)⁻¹ := inv_pos.mpr (by linarith)
  have hex : exp η * x = 1 := by rw [hx, ← Real.exp_add]; simp
  have key : (1 - x)⁻¹ + exp η = exp η * (1 - x)⁻¹ := by
    have h1x : (1 - x) ≠ 0 := by linarith
    field_simp
    linarith
  intro N
  induction N with
  | zero =>
    intro r
    cases r with
    | zero => simp
    | succ r => simp; positivity
  | succ N ih =>
    intro r
    induction r with
    | zero => simp; positivity
    | succ r ihr =>
      rw [Nat.multichoose_succ_succ, Nat.cast_add]
      have h1 := ih (r + 1)
      have hsplit : exp (η * ((N + 1 : ℕ) : ℝ)) = exp (η * N) * exp η := by
        rw [← Real.exp_add]; push_cast; ring_nf
      rw [hsplit] at ihr ⊢
      have hE : 0 < exp (η * N) := Real.exp_pos _
      have hb : 0 ≤ ((1 - x)⁻¹) ^ r := pow_nonneg hb0.le r
      calc (Nat.multichoose N (r + 1) : ℝ) + (Nat.multichoose (N + 1) r : ℝ)
          ≤ exp (η * N) * ((1 - x)⁻¹) ^ (r + 1) + exp (η * N) * exp η * ((1 - x)⁻¹) ^ r :=
            add_le_add h1 ihr
        _ = exp (η * N) * ((1 - x)⁻¹) ^ r * ((1 - x)⁻¹ + exp η) := by ring
        _ = exp (η * N) * exp η * ((1 - x)⁻¹) ^ (r + 1) := by rw [key]; ring

/-- **(W9) for every `η`** (`words.md:136–140`; W3X-VERDICT §5.1 "SC-WORDS.W9∀: ∀ η: witness count
`≤ C_η^{1+k}e^{η|Π|}`"): for every `η > 0` and every multiplicity constant `c` there is `C ≥ 1`, chosen
before the permanent set `Π`, the degree `k` and the number `r ≤ c(1+k)` of participating positions,
such that the number of multisets of `r` positions of `Π` (weakly ordered selections with repetition,
which contain the selections "with bounded multiplicity") is at most `C^{1+k}e^{η|Π|}`. **Proved.** -/
theorem w9_forall {η : ℝ} (hη : 0 < η) (c : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (P : Finset ℕ) (k r : ℕ), r ≤ c * (1 + k) →
      (Fintype.card (Sym P r) : ℝ) ≤ C ^ (1 + k) * exp (η * P.card) := by
  set b := (1 - exp (-η))⁻¹ with hbdef
  have hx0 : 0 < exp (-η) := Real.exp_pos _
  have hx1 : exp (-η) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have hb1 : 1 ≤ b := by
    rw [hbdef]; apply one_le_inv_iff₀.mpr; constructor <;> linarith
  refine ⟨b ^ c, one_le_pow₀ hb1, ?_⟩
  intro P k r hr
  rw [Sym.card_sym_eq_multichoose, Fintype.card_coe]
  calc (Nat.multichoose P.card r : ℝ) ≤ exp (η * P.card) * b ^ r := multichoose_le_exp hη _ _
    _ ≤ exp (η * P.card) * b ^ (c * (1 + k)) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb1 hr) (Real.exp_pos _).le
    _ = (b ^ c) ^ (1 + k) * exp (η * P.card) := by rw [← pow_mul]; ring

/-- The `g`-enlargement test: the position `o` lies within `g` of the span `sp = [s, e]`. -/
def InEnl (g : ℕ) (sp : ℕ × ℕ) (o : ℕ) : Prop := sp.1 ≤ o + g ∧ o ≤ sp.2 + g

instance (g : ℕ) (sp : ℕ × ℕ) : DecidablePred (InEnl g sp) := fun o => by
  unfold InEnl; infer_instance

/-- **The deterministic witness of a separated span** (`words.md:136`: "one witness among the
permanent positions within its `g`-enlargement, with ties fixed deterministically"): the least
permanent position in the enlargement. -/
def witOf (g : ℕ) (P : Finset ℕ) (sp : ℕ × ℕ) : Option ℕ :=
  if h : (P.filter (InEnl g sp)).Nonempty then some ((P.filter (InEnl g sp)).min' h) else none

/-- **The possible witness lists** of `r` ordered separated spans (each with a witness). -/
def witnessLists (g : ℕ) (P : Finset ℕ) (r : ℕ) : Set (List ℕ) :=
  {L | ∃ sps : List (ℕ × ℕ), sps.length = r ∧ sps.Pairwise (fun a b => a.1 ≤ b.1 ∧ a.2 ≤ b.2) ∧
    (∀ sp ∈ sps, (P.filter (InEnl g sp)).Nonempty) ∧ L = sps.filterMap (witOf g P)}

/-- The weakly increasing lists of length `r` of positions of `P` ("ordered subset selection"). -/
def SortedIn (P : Finset ℕ) (r : ℕ) : Set (List ℕ) :=
  {L | L.length = r ∧ L.Pairwise (· ≤ ·) ∧ ∀ x ∈ L, x ∈ P}

end CritFPTAS.SC.Words
