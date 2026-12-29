import CritFPTAS.Walks15Defs

/-!
# WALKS-15, part (15), on the walk model: the ordered moment argument on live prefixes

Source: `proof/walks.md` line 17 (opening paragraph: "if nonnegative costs known on arrival have
expected total remaining cost at most `M` from every live prefix including its current position,
then they have a summed exponential moment at most two at parameter `1/(2M)`"), §2 lines 123–132
(Theorem (14) and its consequence (15)) and line 203 ("The conditional expected remaining charge at
any current vertex, including that vertex, is bounded by (14) because the future visitation
probabilities are dominated by its Green row. Ordering the indices of every power as in the opening
paragraph gives (15)."). Design report: `reports/WALKS15-design.md`.

## Contents

* `sufCls G a τ`: the live displays from `a` extending the live prefix `τ` (its suffix class);
  `sufCls_split`: the class of `τ` is `τ` plus the classes of its fresh one-step extensions.
* `prefCharge f l = Σ_{σ nonempty suffix of l} f(σ)`: the charge summed along the display `l`,
  for a charge `f` known on arrival (a function of the live prefix). For a vertex charge
  `f σ = g(head σ)` it is `pathSum g l = Σ_{v ∈ l} g(v)` (`prefCharge_head`).
* **OM-LIST** `om_list`: the ordered moment (Khas'minskii) bound on the list model, from every
  live prefix. Its scalar step is the main-line `om_scalar` (`ScaleDefs.lean`); the induction is
  that of the main-line `om_bound`, transported to suffix classes.
* **REM-GREEN** `rem_green`: from every live prefix `τ` with current vertex `x`, the remaining
  expected charge `Σ_{l ⊒ τ} π(l) g(head l)` is at most `π(τ) Σ_v G(x,v) g(v)`.
* Start comparisons: `vertE_le_stopE` (fixed horizon `≤` stopped display, for charges monotone
  along prefixes), `dartDisp_eq` / `dartStopE_le` / `dartE_le` (a dart start costs at most the
  factor `(d+1)/d` against the vertex start at the same vertex, with the T2-review convention
  that the incoming tail is not initially visited).
* **WALKS-15 (15)** `walks15_walk`: the target, proved from `green_cycle_H_bound` ((14)).
-/

namespace CritFPTAS
namespace Walks

open Finset

/-! ### Prefix charges -/

section prefcharge

variable {W : Type*}

/-- `prefCharge f l = Σ_{σ nonempty suffix of l} f(σ)`: for a display `l = [X_t, …, X_0]` (newest
first) this is `Σ_{i ≤ t} f(P_i)` with `P_i = [X_i, …, X_0]` the live prefix through time `i`. -/
def prefCharge (f : List W → ℝ) : List W → ℝ
  | [] => 0
  | x :: l => f (x :: l) + prefCharge f l

@[simp] lemma prefCharge_nil (f : List W → ℝ) : prefCharge f [] = 0 := rfl

lemma prefCharge_cons (f : List W → ℝ) (x : W) (l : List W) :
    prefCharge f (x :: l) = f (x :: l) + prefCharge f l := rfl

lemma prefCharge_nonneg {f : List W → ℝ} (hf : ∀ l, 0 ≤ f l) : ∀ l, 0 ≤ prefCharge f l
  | [] => le_refl _
  | x :: l => add_nonneg (hf _) (prefCharge_nonneg hf l)

lemma prefCharge_append_le {f : List W → ℝ} (hf : ∀ l, 0 ≤ f l) (τ : List W) :
    ∀ e : List W, prefCharge f τ ≤ prefCharge f (e ++ τ)
  | [] => le_refl _
  | y :: e => by
    rw [List.cons_append, prefCharge_cons]
    linarith [hf (y :: (e ++ τ)), prefCharge_append_le hf τ e]

/-- Charges summed along a display only grow along its extensions. -/
lemma prefCharge_mono {f : List W → ℝ} (hf : ∀ l, 0 ≤ f l) {τ l : List W} (h : τ <:+ l) :
    prefCharge f τ ≤ prefCharge f l := by
  obtain ⟨e, rfl⟩ := h
  exact prefCharge_append_le hf τ e

/-- For a vertex charge, the prefix charge is the path sum `Σ_{v ∈ l} g(v)`. -/
lemma prefCharge_head (g : W → ℝ) (a : W) :
    ∀ l : List W, prefCharge (fun σ => g (σ.headD a)) l = pathSum g l
  | [] => by simp [pathSum]
  | x :: l => by
    rw [prefCharge_cons, prefCharge_head g a l]
    simp [pathSum]


lemma pathSum_mono {g : W → ℝ} (hg : ∀ v, 0 ≤ g v) {τ l : List W} (h : τ <:+ l) :
    pathSum g τ ≤ pathSum g l := by
  obtain ⟨e, rfl⟩ := h
  have : 0 ≤ pathSum g e := List.sum_nonneg (fun y hy => by
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 hy; exact hg v)
  simp only [pathSum, List.map_append, List.sum_append] at this ⊢
  linarith

end prefcharge

section OM

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {d : ℕ}

/-- The suffix class of `τ`: live displays from `a` that extend `τ`. -/
noncomputable def sufCls (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) (τ : List V) :
    Finset (List V) :=
  (liveSet G a).filter (fun l => τ <:+ l)

lemma mem_sufCls {a : V} {τ l : List V} : l ∈ sufCls G a τ ↔ l ∈ liveSet G a ∧ τ <:+ l := by
  unfold sufCls; rw [Finset.mem_filter]

lemma sufCls_start (a : V) : sufCls G a [a] = liveSet G a :=
  Finset.filter_true_of_mem fun _ hl => suffix_start ((mem_liveSet G).1 hl)

/-- **Splitting a suffix class**: the class of a live prefix `τ` is `τ` itself together with the
(disjoint) classes of its fresh one-step extensions. -/
theorem sufCls_split (a : V) {τ : List V} (hτ : IsLive G a τ) (Φ : List V → ℝ) :
    ∑ l ∈ sufCls G a τ, Φ l = Φ τ + ∑ u ∈ freshNbrs G τ, ∑ l ∈ sufCls G a (u :: τ), Φ l := by
  have hset : sufCls G a τ = insert τ ((freshNbrs G τ).biUnion (fun u => sufCls G a (u :: τ))) := by
    ext l
    simp only [sufCls, Finset.mem_filter, Finset.mem_insert, Finset.mem_biUnion, mem_liveSet]
    constructor
    · rintro ⟨hl, hs⟩
      by_cases he : l = τ
      · exact Or.inl he
      · obtain ⟨u, hu, hsu⟩ := exists_fresh_of_suffix hτ hl hs he
        exact Or.inr ⟨u, hu, hl, hsu⟩
    · rintro (rfl | ⟨u, _, hl, hsu⟩)
      · exact ⟨hτ, List.suffix_refl _⟩
      · exact ⟨hl, (List.suffix_cons u τ).trans hsu⟩
  have hnotin : τ ∉ (freshNbrs G τ).biUnion (fun u => sufCls G a (u :: τ)) := by
    simp only [sufCls, Finset.mem_biUnion, Finset.mem_filter, not_exists, not_and]
    intro u _ _ hs
    have := hs.length_le; simp at this
  have hdisj : Set.PairwiseDisjoint (freshNbrs G τ : Set V) (fun u => sufCls G a (u :: τ)) := by
    intro u _ u' _ huu'
    rw [Function.onFun, Finset.disjoint_left]
    intro l hl hl'
    exact huu' (suffix_cons_inj (Finset.mem_filter.1 hl).2 (Finset.mem_filter.1 hl').2)
  rw [hset, Finset.sum_insert hnotin, Finset.sum_biUnion hdisj]

/-- The scalar step of the ordered moment bound, in multiplicative form
(from the main-line `om_scalar`). -/
lemma om_scalar_mul {L f W θ c : ℝ} (hL : 0 < L) (hf : 0 ≤ f) (hθ : 0 ≤ θ) (hWf : L * f ≤ W)
    (hWc : θ * W ≤ c * L) (hc : c < 1) :
    Real.exp (θ * f) * (L + θ * (W - L * f) / (1 - c)) ≤ L + θ * W / (1 - c) := by
  have hc1 : 0 < 1 - c := by linarith
  have hy : 0 ≤ θ * ((W - L * f) / L) := mul_nonneg hθ (div_nonneg (by linarith) hL.le)
  have hxy : θ * f + θ * ((W - L * f) / L) ≤ c := by
    have e : θ * f + θ * ((W - L * f) / L) = θ * W / L := by field_simp; ring
    rw [e, div_le_iff₀ hL]; linarith
  have h := om_scalar (mul_nonneg hθ hf) hy hxy hc
  have e1 : Real.exp (θ * f) * (L + θ * (W - L * f) / (1 - c)) =
      L * (Real.exp (θ * f) * (1 + θ * ((W - L * f) / L) / (1 - c))) := by
    field_simp
  have e2 : L + θ * W / (1 - c) = L * (1 + (θ * f + θ * ((W - L * f) / L)) / (1 - c)) := by
    field_simp; ring
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_left h hL.le

/-- **OM-LIST** (walks.md line 17, the ordered moment argument, on live prefixes). Let `f ≥ 0` be
a charge known on arrival, and suppose that from every live prefix `τ` the expected remaining
charge, the current position included, is at most `M`:
`Σ_{l ⊒ τ} π(l) f(l) ≤ M π(τ)`. Then for `0 ≤ θ`, `θM < 1`, from every live prefix `τ`,
`Σ_{l ⊒ τ} Pr(P = l) e^{θ Σ f} ≤ e^{θ Σ_{σ ⊏ τ} f} (π(τ) + θ Σ_{l ⊒ τ} π(l) f(l) / (1 - θM))`. -/
theorem om_list (hd : 1 ≤ d) (a : V) (f : List V → ℝ) (hf : ∀ l, 0 ≤ f l) {M θ : ℝ}
    (hM : ∀ τ ∈ liveSet G a, ∑ l ∈ sufCls G a τ, liveWt d l * f l ≤ M * liveWt d τ)
    (hθ : 0 ≤ θ) (hθM : θ * M < 1) (τ : List V) (hτ : τ ∈ liveSet G a) :
    ∑ l ∈ sufCls G a τ, disp G d l * Real.exp (θ * prefCharge f l) ≤
      Real.exp (θ * prefCharge f τ.tail) *
        (liveWt d τ + θ * (∑ l ∈ sufCls G a τ, liveWt d l * f l) / (1 - θ * M)) := by
  suffices H : ∀ k, ∀ τ : List V, τ ∈ liveSet G a → Fintype.card V + 1 - τ.length = k →
      ∑ l ∈ sufCls G a τ, disp G d l * Real.exp (θ * prefCharge f l) ≤
        Real.exp (θ * prefCharge f τ.tail) *
          (liveWt d τ + θ * (∑ l ∈ sufCls G a τ, liveWt d l * f l) / (1 - θ * M)) from
    H _ τ hτ rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro τ hτ hk
    have hτl := (mem_liveSet G).1 hτ
    obtain ⟨x, τ', rfl⟩ := List.exists_cons_of_ne_nil (live_ne_nil hτl)
    have hc : 0 < 1 - θ * M := by linarith
    set L := liveWt d (x :: τ') with hLdef
    have hL : 0 < L := liveWt_pos hd _
    set N := freshNbrs G (x :: τ') with hN
    set Wu : V → ℝ := fun u => ∑ l ∈ sufCls G a (u :: x :: τ'), liveWt d l * f l with hWu
    set W := ∑ l ∈ sufCls G a (x :: τ'), liveWt d l * f l with hW
    have hWsplit : W = L * f (x :: τ') + ∑ u ∈ N, Wu u :=
      sufCls_split a hτl (fun l => liveWt d l * f l)
    have hWu0 : ∀ u, 0 ≤ Wu u := fun u =>
      Finset.sum_nonneg fun l _ => mul_nonneg (liveWt_nonneg d l) (hf l)
    have hE := sufCls_split a hτl (fun l => disp G d l * Real.exp (θ * prefCharge f l))
    have hchild : ∀ u ∈ N, ∑ l ∈ sufCls G a (u :: x :: τ'), disp G d l *
        Real.exp (θ * prefCharge f l) ≤
          Real.exp (θ * prefCharge f (x :: τ')) *
            (liveWt d (u :: x :: τ') + θ * Wu u / (1 - θ * M)) := by
      intro u hu
      have hu' := live_cons_fresh hτl hu
      have hlen : (u :: x :: τ').length ≤ Fintype.card V := hu'.2.1.length_le_card
      have := ih _ (by simp only [List.length_cons] at hlen hk ⊢; omega) (u :: x :: τ')
        ((mem_liveSet G).2 hu') rfl
      simpa using this
    have hdisp : disp G d (x :: τ') = L - ∑ u ∈ N, liveWt d (u :: x :: τ') := rfl
    have hS : prefCharge f (x :: τ') = f (x :: τ') + prefCharge f τ' := rfl
    have hfx := hf (x :: τ')
    have hWf : L * f (x :: τ') ≤ W := by
      rw [hWsplit]; linarith [Finset.sum_nonneg fun u (_ : u ∈ N) => hWu0 u]
    have hWc : θ * W ≤ θ * M * L := by
      have := hM _ hτ
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left this hθ
    have key := om_scalar_mul hL hfx hθ hWf hWc (by linarith)
    rw [hE]
    calc disp G d (x :: τ') * Real.exp (θ * prefCharge f (x :: τ')) +
          ∑ u ∈ N, ∑ l ∈ sufCls G a (u :: x :: τ'), disp G d l * Real.exp (θ * prefCharge f l)
        ≤ disp G d (x :: τ') * Real.exp (θ * prefCharge f (x :: τ')) +
          ∑ u ∈ N, Real.exp (θ * prefCharge f (x :: τ')) *
            (liveWt d (u :: x :: τ') + θ * Wu u / (1 - θ * M)) :=
          add_le_add le_rfl (Finset.sum_le_sum hchild)
      _ = Real.exp (θ * prefCharge f τ') * (Real.exp (θ * f (x :: τ')) *
            (L + θ * (W - L * f (x :: τ')) / (1 - θ * M))) := by
          rw [hdisp, ← Finset.mul_sum, Finset.sum_add_distrib, hS, mul_add θ, Real.exp_add,
            hWsplit, ← Finset.sum_div, ← Finset.mul_sum]
          ring
      _ ≤ Real.exp (θ * prefCharge f τ') * (L + θ * W / (1 - θ * M)) :=
          mul_le_mul_of_nonneg_left key (Real.exp_pos _).le
      _ = Real.exp (θ * prefCharge f (x :: τ').tail) *
            (liveWt d (x :: τ') + θ * (∑ l ∈ sufCls G a (x :: τ'), liveWt d l * f l) /
              (1 - θ * M)) := by
          simp only [List.tail_cons]; rfl

/-- **OM-LIST at a prefix**, in the form "at most `π(τ)/(1-θM)` times the charge already paid". -/
theorem om_list_prefix (hd : 1 ≤ d) (a : V) (f : List V → ℝ) (hf : ∀ l, 0 ≤ f l) {M θ : ℝ}
    (hM : ∀ τ ∈ liveSet G a, ∑ l ∈ sufCls G a τ, liveWt d l * f l ≤ M * liveWt d τ)
    (hθ : 0 ≤ θ) (hθM : θ * M < 1) (τ : List V) (hτ : τ ∈ liveSet G a) :
    ∑ l ∈ sufCls G a τ, disp G d l * Real.exp (θ * prefCharge f l) ≤
      liveWt d τ / (1 - θ * M) * Real.exp (θ * prefCharge f τ.tail) := by
  have hc : 0 < 1 - θ * M := by linarith
  refine (om_list hd a f hf hM hθ hθM τ hτ).trans ?_
  have hW := hM τ hτ
  have hL := liveWt_nonneg d τ
  have h1 : liveWt d τ + θ * (∑ l ∈ sufCls G a τ, liveWt d l * f l) / (1 - θ * M) ≤
      liveWt d τ / (1 - θ * M) := by
    have h2 : θ * (∑ l ∈ sufCls G a τ, liveWt d l * f l) ≤ θ * M * liveWt d τ := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hW hθ
    have e : liveWt d τ + θ * (∑ l ∈ sufCls G a τ, liveWt d l * f l) / (1 - θ * M) =
        (liveWt d τ * (1 - θ * M) + θ * (∑ l ∈ sufCls G a τ, liveWt d l * f l)) / (1 - θ * M) := by
      field_simp
    rw [e, div_le_div_iff_of_pos_right hc]
    nlinarith
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le

/-- **OM-LIST from the start**: `E e^{θ Σ f} ≤ 1/(1 - θM)` over the stopped display. -/
theorem om_list_root (hd : 1 ≤ d) (a : V) (f : List V → ℝ) (hf : ∀ l, 0 ≤ f l) {M θ : ℝ}
    (hM : ∀ τ ∈ liveSet G a, ∑ l ∈ sufCls G a τ, liveWt d l * f l ≤ M * liveWt d τ)
    (hθ : 0 ≤ θ) (hθM : θ * M < 1) :
    stopE G d a (fun l => Real.exp (θ * prefCharge f l)) ≤ 1 / (1 - θ * M) := by
  have h := om_list_prefix hd a f hf hM hθ hθM [a] (singleton_live a)
  rw [sufCls_start] at h
  simpa [stopE, liveWt] using h

/-! ### REM-GREEN: remaining vertex charges are dominated by the Green row -/

omit [Fintype V] [DecidableEq V] in
lemma liveWt_append_le' (hd : 1 ≤ d) {τ : List V} (hτ : τ ≠ []) :
    ∀ e : List V, liveWt d (e ++ τ) ≤ liveWt d τ * ((d : ℝ)⁻¹) ^ e.length
  | [] => by simp
  | y :: e => by
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
    have h1 := liveWt_cons_le hd (show e ++ τ ≠ [] by simp [hτ]) y
    have h2 := liveWt_append_le' hd hτ e
    rw [List.cons_append]
    calc liveWt d (y :: (e ++ τ)) ≤ liveWt d (e ++ τ) / d := h1
      _ ≤ liveWt d τ * ((d : ℝ)⁻¹) ^ e.length / d := div_le_div_of_nonneg_right h2 hd0.le
      _ = liveWt d τ * ((d : ℝ)⁻¹) ^ (y :: e).length := by
          simp only [List.length_cons, pow_succ]; field_simp

/-- `Σ_{l ∈ liveSet G x} d^{-(|l|-1)} g(head l) = Σ_v G(x,v) g(v)`. -/
lemma sum_live_wd_eq_green (x : V) (g : V → ℝ) :
    ∑ l ∈ liveSet G x, wd d l * g (l.headD x) = ∑ v, greenFn G d x v * g v := by
  rw [← sum_pl_to_live (G := G) (fun l => wd d l * g (l.headD x)) x]
  refine Finset.sum_congr rfl fun v _ => ?_
  have e : ∀ l ∈ pl G v x, wd d l * g (l.headD x) = wd d l * g v := by
    intro l hl
    have hh := ((mem_pl (G := G)).1 hl).1
    rw [(headD_eq_iff (ne_nil_of_head hh)).2 hh]
  rw [Finset.sum_congr rfl e, ← Finset.sum_mul, ← greenFn_eq_pl, greenFn_symm]

/-- **REM-GREEN** (walks.md line 203: "the conditional expected remaining charge at any current
vertex, including that vertex, is bounded by (14) because the future visitation probabilities are
dominated by its Green row"). -/
theorem rem_green (hd : 1 ≤ d) (a : V) (g : V → ℝ) (hg : ∀ v, 0 ≤ g v) {τ : List V}
    (hτ : τ ∈ liveSet G a) :
    ∑ l ∈ sufCls G a τ, liveWt d l * g (l.headD a) ≤
      liveWt d τ * ∑ v, greenFn G d (τ.headD a) v * g v := by
  have hτl := (mem_liveSet G).1 hτ
  obtain ⟨x, τ', rfl⟩ := List.exists_cons_of_ne_nil (live_ne_nil hτl)
  set φ : List V → List V := fun l => l.take (l.length - (x :: τ').length) ++ [x] with hφ
  have hdec : ∀ l ∈ sufCls G a (x :: τ'),
      l = l.take (l.length - (x :: τ').length) ++ (x :: τ') := by
    intro l hl
    have hs := (mem_sufCls.1 hl).2
    exact take_append_drop_suffix hs (by have := hs.length_le; omega)
  rw [← sum_live_wd_eq_green, Finset.mul_sum]
  refine sum_le_of_inj φ (fun l' _ => mul_nonneg (liveWt_nonneg d _)
    (mul_nonneg (wd_nonneg d l') (hg _))) ?_ ?_ ?_
  · intro l hl
    have hll := (mem_liveSet G).1 (mem_sufCls.1 hl).1
    have e := hdec l hl
    set μ := l.take (l.length - (x :: τ').length)
    have hpre : (μ ++ [x]) <+: l := ⟨τ', by rw [e]; simp⟩
    change (μ ++ [x]) ∈ liveSet G x
    rw [mem_liveSet]
    exact ⟨by simp, hll.2.1.sublist hpre.sublist, hll.2.2.infix hpre.isInfix⟩
  · intro l hl l' hl' h
    rw [hdec l hl, hdec l' hl']
    have : l.take (l.length - (x :: τ').length) = l'.take (l'.length - (x :: τ').length) :=
      List.append_cancel_right h
    rw [this]
  · intro l hl
    have e := hdec l hl
    set μ := l.take (l.length - (x :: τ').length) with hμ
    have hw := liveWt_append_le' hd (List.cons_ne_nil x τ') μ
    have hhead : l.headD a = (μ ++ [x]).headD x := by
      rw [e]; cases μ <;> simp
    have hwd : wd d (μ ++ [x]) = ((d : ℝ)⁻¹) ^ μ.length := by simp [wd]
    show liveWt d l * g (l.headD a) ≤ liveWt d (x :: τ') * (wd d (μ ++ [x]) * g ((μ ++ [x]).headD x))
    rw [hhead, hwd, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (hg _)
    calc liveWt d l = liveWt d (μ ++ x :: τ') := by rw [← e]
      _ ≤ _ := hw

/-! ### Start conventions -/

/-- At most one suffix of a display has a given length. -/
lemma sum_suffix_len_le {l : List V} (t : ℕ) (Φ : List V → ℝ) (hΦ : 0 ≤ Φ l)
    (hmono : ∀ τ, τ <:+ l → τ.length = t + 1 → Φ τ ≤ Φ l) (S : Finset (List V)) :
    ∑ τ ∈ S, (if τ <:+ l then (if τ.length = t + 1 then Φ τ else 0) else 0) ≤ Φ l := by
  have e : ∑ τ ∈ S, (if τ <:+ l then (if τ.length = t + 1 then Φ τ else 0) else 0) =
      ∑ τ ∈ S.filter (fun τ => τ <:+ l ∧ τ.length = t + 1), Φ τ := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun τ _ => ?_
    by_cases h1 : τ <:+ l <;> by_cases h2 : τ.length = t + 1 <;> simp [h1, h2]
  rw [e]
  have hcard : (S.filter (fun τ => τ <:+ l ∧ τ.length = t + 1)).card ≤ 1 := by
    refine Finset.card_le_one.2 fun τ1 h1 τ2 h2 => ?_
    obtain ⟨-, s1, l1⟩ := Finset.mem_filter.1 h1
    obtain ⟨-, s2, l2⟩ := Finset.mem_filter.1 h2
    exact (List.suffix_of_suffix_length_le s1 s2 (by omega)).eq_of_length (by omega)
  calc ∑ τ ∈ S.filter (fun τ => τ <:+ l ∧ τ.length = t + 1), Φ τ
      ≤ ∑ τ ∈ S.filter (fun τ => τ <:+ l ∧ τ.length = t + 1), Φ l :=
        Finset.sum_le_sum fun τ hτ => hmono τ (Finset.mem_filter.1 hτ).2.1
          (Finset.mem_filter.1 hτ).2.2
    _ = (S.filter (fun τ => τ <:+ l ∧ τ.length = t + 1)).card * Φ l := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 1 * Φ l := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hΦ
    _ = Φ l := one_mul _

/-- **Fixed horizon versus stopped display.** For a nonnegative functional which only grows along
prefixes, `E[1_{t<T} Φ(P_t)] ≤ E Φ(P)` (both with the original masses). -/
theorem vertE_le_stopE (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (a : V) (t : ℕ)
    (Φ : List V → ℝ) (hΦ0 : ∀ l, 0 ≤ Φ l) (hmono : ∀ τ l, τ <:+ l → Φ τ ≤ Φ l) :
    vertE G d a t Φ ≤ stopE G d a Φ := by
  have h := sum_prefix_eq_disp (G := G) (d := d) a
    (fun τ => if τ.length = t + 1 then Φ τ else 0)
  have e : vertE G d a t Φ = ∑ τ ∈ liveSet G a,
      liveWt d τ * (if τ.length = t + 1 then Φ τ else 0) := by
    unfold vertE; rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun τ _ => ?_
    split_ifs <;> simp
  rw [e, h]
  unfold stopE
  refine Finset.sum_le_sum fun l hl => ?_
  exact mul_le_mul_of_nonneg_left (sum_suffix_len_le t Φ (hΦ0 l)
    (fun τ hs _ => hmono τ l hs) _) (disp_nonneg a hd hdeg hl)

/-- The weight of a dart-start display is `(d+1)/d` times its vertex-start weight
(for `|l| ≥ 2`; for `l = [x]` both are one). -/
lemma dartWt_le (hd : 1 ≤ d) (l : List V) :
    dartWt d l ≤ ((d : ℝ) + 1) / d * liveWt d l := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  unfold dartWt liveWt
  split_ifs with h
  · rw [show l.length - 1 = 0 by omega, pow_zero, mul_one, le_div_iff₀ hd0]; linarith
  · rw [show l.length - 1 = (l.length - 2) + 1 by omega, pow_succ]
    apply le_of_eq; field_simp

/-- **Dart start, fixed horizon**: `dartE ≤ (d+1)/d · vertE` at the same vertex. -/
theorem dartE_le (hd : 1 ≤ d) (x p : V) (t : ℕ) (Φ : List V → ℝ) (hΦ0 : ∀ l, 0 ≤ Φ l) :
    dartE G d x p t Φ ≤ ((d : ℝ) + 1) / d * vertE G d x t Φ := by
  unfold dartE vertE
  rw [Finset.mul_sum]
  have hsub : (dartSet G x p).filter (fun l => l.length = t + 1) ⊆
      (liveSet G x).filter (fun l => l.length = t + 1) := by
    intro l hl
    rw [Finset.mem_filter] at hl ⊢
    exact ⟨(Finset.mem_filter.1 hl.1).1, hl.2⟩
  refine le_trans (Finset.sum_le_sum fun l _ => ?_) (Finset.sum_le_sum_of_subset_of_nonneg hsub
    fun l _ _ => mul_nonneg (by positivity) (mul_nonneg (liveWt_nonneg d l) (hΦ0 l)))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (dartWt_le hd l) (hΦ0 l)

lemma freshNbrs_single (x : V) :
    freshNbrs G [x] = G.neighborFinset x := by
  ext u
  simp only [freshNbrs, Finset.mem_filter, SimpleGraph.mem_neighborFinset, List.mem_singleton,
    and_iff_left_iff_imp]
  intro h hux; exact G.ne_of_adj h hux.symm

/-- **The stopped dart-start law** is `(d+1)/d` times the vertex-start law on every dart display,
when the incoming tail `p` is a neighbour of `x` (T2 review (c3): the tail is not visited). -/
theorem dartDisp_eq (hd : 1 ≤ d) {x p : V} (hxp : G.Adj x p) {l : List V}
    (hl : l ∈ dartSet G x p) :
    dartDisp G d p l = ((d : ℝ) + 1) / d * disp G d l := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hll := (mem_liveSet G).1 (Finset.mem_filter.1 hl).1
  match l, hll with
  | [], hll => exact absurd hll.1 (by simp)
  | [y], hll =>
    have hy : y = x := by simpa using hll.1
    subst hy
    have hc : ((G.neighborFinset y).erase p).card + 1 = G.degree y := by
      rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).2 hxp),
        SimpleGraph.card_neighborFinset_eq_degree]
      have : 0 < G.degree y := (SimpleGraph.degree_pos_iff_exists_adj G y).2 ⟨p, hxp⟩
      omega
    have hcR : (((G.neighborFinset y).erase p).card : ℝ) = (G.degree y : ℝ) - 1 := by
      have := congrArg (fun n : ℕ => (n : ℝ)) hc; push_cast at this; linarith
    have h1 : dartFresh G p [y] = (G.neighborFinset y).erase p := by
      simp [dartFresh, freshNbrs_single]
    have h2 : dartDisp G d p [y] = 1 - (((G.neighborFinset y).erase p).card : ℝ) * (d : ℝ)⁻¹ := by
      unfold dartDisp; rw [h1]; simp [dartWt]
    have h3 : disp G d [y] = 1 - (G.degree y : ℝ) * ((d : ℝ) + 1)⁻¹ := by
      unfold disp; rw [freshNbrs_single]
      simp [liveWt, SimpleGraph.card_neighborFinset_eq_degree]
    rw [h2, h3, hcR]
    field_simp
    ring
  | y :: z :: rest, hll =>
    unfold dartDisp disp dartFresh
    simp only [List.length_cons, show ¬ (rest.length + 1 + 1 = 1) by omega, if_false]
    simp only [dartWt, liveWt, List.length_cons, Finset.sum_const, nsmul_eq_mul]
    rw [if_neg (by omega), if_neg (by omega)]
    rw [show rest.length + 1 + 1 + 1 - 1 = (rest.length + 1 + 1 - 2) + 2 by omega,
      show rest.length + 1 + 1 - 1 = (rest.length + 1 + 1 - 2) + 1 by omega,
      show rest.length + 1 + 1 + 1 - 2 = (rest.length + 1 + 1 - 2) + 1 by omega, pow_succ,
      pow_succ, pow_succ]
    field_simp

/-- **Dart start, stopped display**: `dartStopE ≤ (d+1)/d · stopE` at the same vertex. -/
theorem dartStopE_le (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {x p : V} (hxp : G.Adj x p)
    (Φ : List V → ℝ) (hΦ0 : ∀ l, 0 ≤ Φ l) :
    dartStopE G d x p Φ ≤ ((d : ℝ) + 1) / d * stopE G d x Φ := by
  unfold dartStopE stopE
  rw [Finset.mul_sum]
  have hsub : dartSet G x p ⊆ liveSet G x := Finset.filter_subset _ _
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun l hl => ?_))
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun l hl _ =>
      mul_nonneg (by positivity) (mul_nonneg (disp_nonneg x hd hdeg hl) (hΦ0 l)))
  rw [dartDisp_eq hd hxp hl, mul_assoc]

end OM

/-! ### WALKS-15 (15) on the walk model -/

/-- **WALKS-15 (15)**, walk model (walks.md lines 127–132 and 203: "In particular, uniformly over
starts, the stopped path satisfies `E exp(c_d Σ_{v∈P}(D(v)+H(v))) ≤ C_d` … The charges are
nonnegative, so the same bound on expectations holds on restricting to live words with their
original masses.").

Constants `c, C` come first and depend only on `d`; then every graph of maximum degree `≤ d+1`:
1. vertex start, whole stopped display;
2. vertex start, fixed horizon `t`, original (unnormalized) masses `E[1_{t<T} …]`;
3. incoming-dart start (`p` a neighbour of `x`, not initially visited), stopped and fixed horizon;
4. from every live prefix `τ` (conditionally, with the original masses): the remaining stopped
   display satisfies `Σ_{l ⊒ τ} Pr(P = l) e^{c Σ_{v∈l}(D+H)} ≤ C π(τ) e^{c Σ_{v ∈ τ, v ≠ head}(D+H)}`.

`D = cycD`, `H = Hc` are the charges of `green_cycle_H_bound` ((14)). -/
theorem walks15_walk {d : ℕ} (hd : 2 ≤ d) : ∃ c C : ℝ, 0 < c ∧ ∀ (V : Type) [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], (∀ v, G.degree v ≤ d + 1) →
      (∀ a : V, stopE G d a (fun l => Real.exp (c * pathSum (chargeDH G d) l)) ≤ C) ∧
      (∀ (a : V) (t : ℕ), vertE G d a t (fun l => Real.exp (c * pathSum (chargeDH G d) l)) ≤ C) ∧
      (∀ x p : V, G.Adj x p →
        dartStopE G d x p (fun l => Real.exp (c * pathSum (chargeDH G d) l)) ≤ C ∧
        ∀ t : ℕ, dartE G d x p t (fun l => Real.exp (c * pathSum (chargeDH G d) l)) ≤ C) ∧
      (∀ a : V, ∀ τ ∈ liveSet G a, ∑ l ∈ sufCls G a τ,
        disp G d l * Real.exp (c * pathSum (chargeDH G d) l) ≤
          C * liveWt d τ * Real.exp (c * pathSum (chargeDH G d) τ.tail)) := by
  obtain ⟨C14, hC14⟩ := green_cycle_H_bound hd
  have hd1 : 1 ≤ d := by omega
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  set M : ℝ := max C14 1 with hMdef
  have hM0 : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  set θ : ℝ := 1 / (2 * M) with hθdef
  have hθ0 : 0 < θ := by positivity
  have hθM : θ * M = 1 / 2 := by rw [hθdef]; field_simp
  refine ⟨θ, 3, hθ0, fun V _ _ G _ hdeg => ?_⟩
  set g : V → ℝ := chargeDH G d with hg
  have hg0 : ∀ v, 0 ≤ g v := fun v => add_nonneg (cycD_nonneg d v) (Hc_nonneg d v)
  have hpath : ∀ (a : V) (l : List V),
      pathSum g l = prefCharge (fun σ => g (σ.headD a)) l :=
    fun a l => (prefCharge_head g a l).symm
  -- the hypothesis of OM-LIST, from (14) and REM-GREEN
  have hM : ∀ a : V, ∀ τ ∈ liveSet G a,
      ∑ l ∈ sufCls G a τ, liveWt d l * g (l.headD a) ≤ M * liveWt d τ := by
    intro a τ hτ
    refine (rem_green hd1 a g hg0 hτ).trans ?_
    have h14 : ∑ v, greenFn G d (τ.headD a) v * g v ≤ M :=
      le_trans (hC14 V G hdeg (τ.headD a)) (le_max_left _ _)
    rw [mul_comm M]
    exact mul_le_mul_of_nonneg_left h14 (liveWt_nonneg d τ)
  have hf0 : ∀ a : V, ∀ l : List V, 0 ≤ g (l.headD a) := fun a l => hg0 _
  have hroot : ∀ a : V, stopE G d a (fun l => Real.exp (θ * pathSum g l)) ≤ 2 := by
    intro a
    have h := om_list_root hd1 a _ (hf0 a) (hM a) hθ0.le (by rw [hθM]; norm_num)
    rw [hθM] at h
    simp only [hpath a]
    linarith [show (1 : ℝ) / (1 - 1 / 2) = 2 by norm_num]
  have hmono : ∀ τ l : List V, τ <:+ l →
      Real.exp (θ * pathSum g τ) ≤ Real.exp (θ * pathSum g l) := by
    intro τ l hs
    rw [Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left (pathSum_mono hg0 hs) hθ0.le
  have hfix : ∀ (a : V) (t : ℕ), vertE G d a t (fun l => Real.exp (θ * pathSum g l)) ≤ 2 :=
    fun a t => (vertE_le_stopE hd1 hdeg a t _ (fun _ => (Real.exp_pos _).le) hmono).trans
      (hroot a)
  have hfac : ((d : ℝ) + 1) / d ≤ 3 / 2 := by
    rw [div_le_iff₀ hd0]; have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  refine ⟨fun a => (hroot a).trans (by norm_num), fun a t => (hfix a t).trans (by norm_num),
    fun x p hxp => ⟨?_, fun t => ?_⟩, fun a τ hτ => ?_⟩
  · refine (dartStopE_le hd1 hdeg hxp _ (fun _ => (Real.exp_pos _).le)).trans ?_
    calc ((d : ℝ) + 1) / d * stopE G d x (fun l => Real.exp (θ * pathSum g l))
        ≤ 3 / 2 * 2 := mul_le_mul hfac (hroot x) (by
          unfold stopE
          exact Finset.sum_nonneg fun l hl =>
            mul_nonneg (disp_nonneg x hd1 hdeg hl) (Real.exp_pos _).le) (by norm_num)
      _ = 3 := by norm_num
  · refine (dartE_le hd1 x p t _ (fun _ => (Real.exp_pos _).le)).trans ?_
    calc ((d : ℝ) + 1) / d * vertE G d x t (fun l => Real.exp (θ * pathSum g l))
        ≤ 3 / 2 * 2 := mul_le_mul hfac (hfix x t) (by
          unfold vertE
          exact Finset.sum_nonneg fun l _ =>
            mul_nonneg (liveWt_nonneg d l) (Real.exp_pos _).le) (by norm_num)
      _ = 3 := by norm_num
  · have h := om_list_prefix hd1 a _ (hf0 a) (hM a) hθ0.le (by rw [hθM]; norm_num) τ hτ
    rw [hθM] at h
    simp only [← hpath a] at h
    refine h.trans ?_
    have hL := liveWt_nonneg d τ
    have he := (Real.exp_pos (θ * pathSum g τ.tail)).le
    have : liveWt d τ / (1 - 1 / 2) = 2 * liveWt d τ := by ring
    rw [this]
    nlinarith

end Walks
end CritFPTAS
