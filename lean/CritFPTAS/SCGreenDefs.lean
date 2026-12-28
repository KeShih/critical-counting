import CritFPTAS.WalksCycleFull
import CritFPTAS.WalksLost
import CritFPTAS.WalksDisp
import CritFPTAS.ScaleEntry
import CritFPTAS.ScaleDampCycle

/-!
# SC-GREEN (obligation `sngreen`): definitions for GREEN-AUX and REVERSAL/FORECAST

Design report: `formalization/reports/SCGREEN-design.md`. Sources:
`proof/clocks.md` §1 lines 7–14 ((C1), intersection moments, Green tail, splice, neighbour
comparison), line 49 (`Gm ≤ C`), lines 33–36 (the cost norm); `proof/forest.md` §1 (forecasts and
reversal) and §2.2 lines 76–82 (the residue-class inequality); `proof/energy.md` line 3
(`m(x) = 1 - deg(x)/Δ`).

Every definition here is a fixed Lean definition (no `sorry`, no hidden content).

## Green functions (vertex-simple paths at weight `d^{-length}`, `WalksDefs.lean`)

* `greenLe G d h x y = G_{≤h}(x,y)`: the simple-path Green function restricted to paths of length
  `≤ h` (clocks.md line 14, `G_{≤h}`). With `h ≥ |V|` it is `greenFn` (`greenLe_of_card_le`).
* `missFrac G d x = m(x) = 1 - deg(x)/(d+1)`: the fraction of missing slots at `x`
  (energy.md line 3; clocks.md line 49 "the fraction of missing slots").

## Two independent stopped walks (vertex starts, `WalksModel.lean`, `WalksPhi.lean`)

* `interCard l₁ l₂ = |I|`: the number of common vertices of two displays.
* `interE G d a b f = E f(|I|)` for two **independent** stopped walks from vertex starts `a`, `b`
  (the law of a display is `disp`, a probability: `sum_disp`).
* `orderedVisit G d a ys`: the probability that the display from `a` visits `ys 0, …, ys (k-1)` in
  this chronological order (`List.ofFn ys` is a sublist of the chronological display).
* `chainW G d a ys = G(a, y₀) G(y₀, y₁) ⋯ G(y_{k-2}, y_{k-1})` ("a product of `k` successive Green
  entries from the given starting point", clocks.md line 12).

## Forecasts on the letter model (`Word d t`, `condE`, `remSum`, `UnifRem` of `ScaleDefs.lean`)

* `fcast n Y`: the forecast at departure `s < n` of the reward `Y s` read on the history at the
  final horizon `n`, i.e. `E[Y_s(P_n) | P_s]` under the nominal law (forest.md §1, "Forecasts on a
  prefix use the fresh continuation law from its stated history"); `0` for `s ≥ n`.
* `wpre w j`, `preVal F w j`: the prefix of length `j ≤ N` of a word of length `N` (the `N - j`
  most recent letters dropped) and the value of `F` there.
* `residueSum ℓ R q N w = Σ_{s + ℓ ≤ N} (Y_s - (e-1) p_s)` with `Y_s = R_{s+ℓ}` read at the end of
  its range and `p_s = q_s` read at its start (forest.md lines 76–82).

## The bare walk of a directed problem (`ScaleLocal.lean`)

* `barePath P w`: the vertex list of the bare prefix, newest first (`[]` on bare-dead words).
* `bareFail P w = some (T, I)`: the bare walk on `w` first fails at its move `T` (it is bare-live
  after `T - 1` moves and not after `T`), and `I = some i` iff that failure is a repeated arrival at
  the vertex visited at time `i` (forest.md §1, "recording also the earlier index `I < T` of the
  repeated vertex on a repeat. The event mentioning `I` is empty at a missing slot").
* `lagIInd P a j`: the indicator of `{I = j + a}` (read on the whole word).
* `bareWindow P r = 1 - S_r`, `bareLagT P a = S_a - S_{a+1}` with `S_j = bareSurv j`: on bare-live
  rows these are `Pr(T ≤ t + r | 𝓕_t)` and `Pr(T = t + a + 1 | 𝓕_t)`.
* `revProblem P h` (`h : G.Adj v u ∧ u ∈ S`): the directed problem rooted at `u` on `S ∖ {v}` whose
  first step uses the slots of `u` entered from `v`. Its bare walk is the reversed walk of
  forest.md §1 after its first step `v → u` ("using an initial forbidden slot"): `v` is removed,
  exactly as a visited vertex.

## Added in the statement review (v2, 2026-12-23; report §10)

* `interGen L₁ L₂ μ₁ μ₂ f`: `E f(|I|)` for two independent displays with arbitrary laws;
  `PrefixDom G d a L μ c`: the prefix-extension masses of the law `μ` are at most `c·d^{-(|τ|-1)}`.
* `compSum ℓ X A N w = Σ_{s+ℓ ≤ N} (X_{s+ℓ} - A_s)` (compensator form of the residue-class sum) and
  its residue-class parts `classSum ℓ c X A N w`.
* `bareLast P w` (display of the stopped bare walk) and `bareDisp P n` (its law at horizon `n`).
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCGreen

open Finset Walks SimpleGraph

/-! ## Green functions -/

section green

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

/-- `G_{≤h}(x,y)`: simple paths `x → y` of length at most `h`, weight `d^{-length}`
(clocks.md line 14). -/
noncomputable def greenLe (h : ℕ) (x y : V) : ℝ :=
  ∑ p ∈ (univ : Finset (G.Path x y)).filter (fun p => p.1.length ≤ h), ((d : ℝ)⁻¹) ^ p.1.length

/-- `m(x) = 1 - deg(x)/(d+1)`, the fraction of missing slots (energy.md line 3, `Δ = d+1`). -/
noncomputable def missFrac (x : V) : ℝ := 1 - (G.degree x : ℝ) / ((d : ℝ) + 1)

lemma greenLe_nonneg (h : ℕ) (x y : V) : 0 ≤ greenLe G d h x y :=
  Finset.sum_nonneg fun _ _ => pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _

lemma greenLe_le_greenFn (h : ℕ) (x y : V) : greenLe G d h x y ≤ greenFn G d x y :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun _ _ _ => pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _

lemma greenLe_mono {h h' : ℕ} (hh : h ≤ h') (x y : V) : greenLe G d h x y ≤ greenLe G d h' x y :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.monotone_filter_right _ fun _ _ hp => le_trans hp hh)
    fun _ _ _ => pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _

/-- With a cutoff `h ≥ |V|` nothing is cut: simple paths have length `< |V|`. -/
lemma greenLe_of_card_le {h : ℕ} (hh : Fintype.card V ≤ h) (x y : V) :
    greenLe G d h x y = greenFn G d x y := by
  unfold greenLe greenFn
  rw [Finset.filter_true_of_mem fun p _ => le_trans (p.2.length_lt).le hh]

/-- Reversal of paths: `G_{≤h}(x,y) = G_{≤h}(y,x)`. -/
lemma greenLe_symm (h : ℕ) (x y : V) : greenLe G d h x y = greenLe G d h y x := by
  unfold greenLe
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Fintype.sum_equiv
    ⟨Path.reverse, Path.reverse, fun p => by ext1; simp, fun p => by ext1; simp⟩ _ _ ?_
  intro p
  simp [Path.reverse]

lemma missFrac_nonneg (hdeg : ∀ v, G.degree v ≤ d + 1) (x : V) : 0 ≤ missFrac G d x := by
  unfold missFrac
  have h1 : (G.degree x : ℝ) ≤ d + 1 := by exact_mod_cast hdeg x
  have h2 : (0 : ℝ) < d + 1 := by positivity
  rw [sub_nonneg, div_le_one h2]
  exact h1

lemma missFrac_le_one (x : V) : missFrac G d x ≤ 1 := by
  unfold missFrac
  have : 0 ≤ (G.degree x : ℝ) / ((d : ℝ) + 1) := by positivity
  linarith

end green

/-! ## Two independent stopped walks -/

section inter

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

/-- `|I|`: the number of common vertices of two displays. -/
def interCard (l₁ l₂ : List V) : ℕ := (l₁.toFinset ∩ l₂.toFinset).card

/-- `E f(|I|)` for two independent stopped walks from vertex starts `a` and `b` (clocks.md
line 12, "two independent stopped paths"). -/
noncomputable def interE (a b : V) (f : ℕ → ℝ) : ℝ :=
  ∑ l₁ ∈ liveSet G a, ∑ l₂ ∈ liveSet G b, disp G d l₁ * disp G d l₂ * f (interCard l₁ l₂)

open Classical in
/-- The probability that the display from `a` visits `ys 0, …, ys (k-1)` in this chronological
order (displays are stored newest first, so the chronological display is `l.reverse`). -/
noncomputable def orderedVisit (a : V) {k : ℕ} (ys : Fin k → V) : ℝ :=
  ∑ l ∈ liveSet G a, disp G d l * (if (List.ofFn ys).Sublist l.reverse then 1 else 0)

/-- `G(a, y₀) G(y₀, y₁) ⋯ G(y_{k-2}, y_{k-1})`; the empty product is `1`. -/
noncomputable def chainW : V → (k : ℕ) → (Fin k → V) → ℝ
  | _, 0, _ => 1
  | a, k + 1, ys => greenFn G d a (ys 0) * chainW (ys 0) k (Fin.tail ys)

lemma chainW_nonneg : ∀ (a : V) (k : ℕ) (ys : Fin k → V), 0 ≤ chainW G d a k ys
  | _, 0, _ => zero_le_one
  | a, k + 1, ys => mul_nonneg (greenFn_nonneg G d a (ys 0)) (chainW_nonneg (ys 0) k (Fin.tail ys))

/-- `E f(|I|)` for two **independent** displays with laws `μ₁` on `L₁` and `μ₂` on `L₂` (any start
law; `interE` is the vertex-start case and `bareDisp` gives bare starts). Added in the statement
review (v2): G1-clocks.md §10 item 1 asks for "two independent stopped **bare** walks". -/
noncomputable def interGen (L₁ L₂ : Finset (List V)) (μ₁ μ₂ : List V → ℝ) (f : ℕ → ℝ) : ℝ :=
  ∑ l₁ ∈ L₁, ∑ l₂ ∈ L₂, μ₁ l₁ * μ₂ l₂ * f (interCard l₁ l₂)

/-- **Prefix domination of a display law** (v2). `μ` is a nonnegative law on a finite set `L` of
displays from `a` (live lists of `G`, newest first), and for every live prefix `τ` from `a` the
displays extending `τ` (`τ <:+ l`) have total mass at most `c·d^{-(|τ|-1)}`. This is the only
property of the start law used by the intersection moments (clocks.md line 12: "the path weight is
bounded by a constant times a product of `k` successive Green entries"); it holds with `c = 1` for
vertex starts (`disp`, whose prefix masses are `π(τ) ≤ d^{-(|τ|-1)}`) and for bare starts
(`bareDisp`, prefix masses exactly `d^{-(|τ|-1)}`). -/
def PrefixDom (a : V) (L : Finset (List V)) (μ : List V → ℝ) (c : ℝ) : Prop :=
  0 ≤ c ∧ L ⊆ liveSet G a ∧ (∀ l ∈ L, 0 ≤ μ l) ∧
    ∀ τ ∈ liveSet G a, ∑ l ∈ L.filter (fun l => τ <:+ l), μ l ≤ c * ((d : ℝ)⁻¹) ^ (τ.length - 1)

end inter

/-! ## Forecasts and the residue-class sum on the letter model -/

section forecast

variable {d : ℕ}

/-- The forecast at departure `s < n` of the reward `Y s` read at the final horizon `n`:
`E[Y_s(P_n) | P_s = w]` (nominal law, uniform independent letters); `0` for `s ≥ n`. -/
noncomputable def fcast (n : ℕ) (Y : ℕ → Fn d) : Fn d := fun s w =>
  if s < n then condE (Y s) (n - s) s w else 0

/-- The prefix of length `j ≤ N` of a word of length `N` (the `N - j` most recent letters
dropped; words store the most recent letter at index `0`). -/
def wpre {N : ℕ} (w : Word d N) (j : ℕ) (hj : j ≤ N) : Word d j :=
  fun i => w ⟨i.1 + (N - j), by have := i.2; omega⟩

/-- The value of `F` on the prefix of length `j` (`0` if `j > N`). -/
noncomputable def preVal (F : Fn d) {N : ℕ} (w : Word d N) (j : ℕ) : ℝ :=
  if h : j ≤ N then F j (wpre w j h) else 0

/-- `Σ_{s + ℓ ≤ N} (Y_s - (e-1) p_s)`, where the reward started at `s` is `Y_s = R_{s+ℓ}`, read on
the prefix of length `s + ℓ` (range `ℓ`), and `p_s = q_s` is read on the prefix of length `s`.
Rewards extending past the terminal horizon `N` are cut together with their predictions
(forest.md line 82). -/
noncomputable def residueSum (ℓ : ℕ) (R q : Fn d) (N : ℕ) (w : Word d N) : ℝ :=
  ∑ s ∈ range (N + 1),
    if s + ℓ ≤ N then preVal R w (s + ℓ) - (Real.exp 1 - 1) * preVal q w s else 0

/-- **Compensated sum** (v2). `Σ_{s + ℓ ≤ N} (X_s - A_s)`: the reward started at `s` is `X_{s+ℓ}`,
read on the prefix of length `s + ℓ` (range `ℓ`), and its compensator `A_s` is read on the prefix of
length `s` (forest.md lines 76–82; levels.md line 22 "Exponentiating a fixed small multiple and
subtracting `C` times this multiple of `D(v_a)` at each start gives a supermartingale"; static.md
(Y1) "`E[exp(cE[X|𝓕]-X)|𝓕] ≤ 1`"). Rewards extending past `N` are cut with their compensators. -/
noncomputable def compSum (ℓ : ℕ) (X A : Fn d) (N : ℕ) (w : Word d N) : ℝ :=
  ∑ s ∈ range (N + 1), if s + ℓ ≤ N then preVal X w (s + ℓ) - preVal A w s else 0

/-- The part of `compSum` over the starts `s ≡ c (mod ℓ + 1)` (one residue class; forest.md line 82
"Split starting times into `ℓ+1` residue classes … iterate along each class"). -/
noncomputable def classSum (ℓ c : ℕ) (X A : Fn d) (N : ℕ) (w : Word d N) : ℝ :=
  ∑ s ∈ range (N + 1),
    if s % (ℓ + 1) = c ∧ s + ℓ ≤ N then preVal X w (s + ℓ) - preVal A w s else 0

end forecast

/-! ## The bare walk: path, failure data, forecasts, reversed problems -/

section bare

variable {V : Type*} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-- The vertex list of the bare prefix, newest first (`[v_t, …, v_1, root]`); `[]` on bare-dead
words. -/
def barePath : ∀ {t : ℕ}, Word d t → List V
  | 0, _ => [P.root]
  | _ + 1, w =>
    match P.bareRun w with
    | some bs => bs.cur :: barePath (Fin.tail w)
    | none => []

/-- At a failed bare move from the state `bs` (prefix path `path`, newest first) with letter `ℓ`:
`some i` if the selected slot holds a visited vertex of `S`, visited at time `i`; `none` at a
missing slot (empty, or outside `S`). -/
def repIdx (bs : BareState V) (path : List V) (ℓ : Letter d) : Option ℕ :=
  match P.slots bs.cur bs.pred (ℓ.1 ℓ.2) with
  | some x => if x ∈ P.S ∧ x ∈ bs.visited then some (path.length - 1 - path.idxOf x) else none
  | none => none

/-- `bareFail P w = some (T, I)`: the first failed attempted move of the bare walk on `w` is its
move number `T`, and `I` is the time of the repeated vertex on a repeat (`none` at a missing
slot); `none` if the bare walk is still live after all moves of `w`. -/
def bareFail : ∀ {t : ℕ}, Word d t → Option (ℕ × Option ℕ)
  | 0, _ => none
  | t + 1, w =>
    match bareFail (Fin.tail w) with
    | some x => some x
    | none =>
      match P.bareRun (Fin.tail w) with
      | none => none
      | some bs =>
        match P.bareStep bs (w 0) with
        | some _ => none
        | none => some (t + 1, repIdx P bs (barePath P (Fin.tail w)) (w 0))

/-- The indicator of the event `{I = j + a}` (the first failure is a repeat of the vertex visited at
time `j + a`), read on the whole word (forest.md §1, first family of forecasts). -/
def lagIInd (a : ℕ) : ℕ → Fn d := fun j _ w =>
  match bareFail P w with
  | some (_, some i) => if i = j + a then 1 else 0
  | _ => 0

/-- `1 - S_r`: on bare-live rows, `Pr(T ≤ t + r | 𝓕_t)` (failure within the next `r` moves). -/
noncomputable def bareWindow (r : ℕ) : Fn d := fun t w => 1 - P.bareSurv r t w

/-- `S_a - S_{a+1}`: on bare-live rows, `Pr(T = t + a + 1 | 𝓕_t)` (first failure at lag `a+1`). -/
noncomputable def bareLagT (a : ℕ) : Fn d := fun t w => P.bareSurv a t w - P.bareSurv (a + 1) t w

/-- The display of the bare walk on `w` **stopped at its first failure** (v2): the bare path of the
longest bare-live prefix of `w`, newest first (`barePath` itself is `[]` on bare-dead words). -/
def bareLast : ∀ {t : ℕ}, Word d t → List V
  | 0, _ => [P.root]
  | _ + 1, w =>
    match P.bareRun w with
    | some _ => barePath P w
    | none => bareLast (Fin.tail w)

/-- The law at horizon `n` of the display of the stopped bare walk (v2): `Pr(bareLast = l)` under
the nominal law (G1-clocks.md §10 item 1, "two independent stopped bare walks"; the walk has `d`
slots at its root). For `n ≥ |S|` the walk has stopped before the horizon. -/
noncomputable def bareDisp (n : ℕ) (l : List V) : ℝ :=
  ∑ w : Word d n, if bareLast P w = l then mass d n else 0

/-- The directed problem rooted at `u` on `S ∖ {v}` whose first step uses the slots of `u` entered
from `v` (`h : G.Adj v u ∧ u ∈ S`). Its bare walk is the reversed walk after its first step
`v → u`: the removed vertex `v` fails the walk exactly as a visited vertex would.

Conventions recorded in the statement review (v2): (i) an arrival at the removed start `v` is a
**missing slot** of `revProblem` (`v ∉ S ∖ {v}`), not a repeat, so `bareFail` reports `I = none`
there and `I`-indexed forecasts of the reversed walk never see returns to the reversed start (the
consumer charges those through the "initial exceptional pivot" step); (ii) time is shifted by one:
move `j` of `revProblem` is move `j + 1` of the reversed walk started at `v`. -/
def revProblem {v u : V} (h : P.G.Adj v u ∧ u ∈ P.S) : DirectedProblem V d where
  G := P.G
  decAdj := P.decAdj
  S := P.S.erase v
  root := u
  root_mem := Finset.mem_erase.2 ⟨(P.G.ne_of_adj h.1).symm, h.2⟩
  slots := fun x p => if x = u ∧ p = none then P.slots u (some v) else P.slots x p
  slot_adj := by
    intro x p j y hy
    by_cases hc : x = u ∧ p = none
    · rw [if_pos hc] at hy
      obtain ⟨rfl, rfl⟩ := hc
      exact ⟨(P.slot_adj _ _ _ _ hy).1, by simp⟩
    · rw [if_neg hc] at hy
      exact P.slot_adj _ _ _ _ hy
  slot_inj := by
    intro x p j k y hj hk
    by_cases hc : x = u ∧ p = none
    · rw [if_pos hc] at hj hk
      exact P.slot_inj _ _ _ _ _ hj hk
    · rw [if_neg hc] at hj hk
      exact P.slot_inj _ _ _ _ _ hj hk
  slot_cover := by
    intro x p y hy hadj hpy hroot hpred
    obtain ⟨hyv, hyS⟩ := Finset.mem_erase.1 hy
    cases p with
    | none =>
      have hx : x = u := hroot rfl
      subst hx
      obtain ⟨j, hj⟩ := P.slot_cover x (some v) y hyS hadj (by simpa using hyv.symm)
        (fun h' => absurd h' (by simp)) (fun z hz => by cases hz; exact h.1.symm)
      exact ⟨j, by rw [if_pos ⟨rfl, rfl⟩]; exact hj⟩
    | some z =>
      obtain ⟨j, hj⟩ := P.slot_cover x (some z) y hyS hadj hpy (fun h' => absurd h' (by simp))
        hpred
      exact ⟨j, by rw [if_neg (fun hc => by simp at hc)]; exact hj⟩

end bare

end SCGreen
end CritFPTAS
