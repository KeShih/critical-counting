import CriticalCounting.Walks.Prop31.Away.ProbeGreen

/-!
# Away/TwoHaz: the second bound of (eq:twohazards) (B4.3.5)

Lane L14 (paper §9.3, blueprint B4.3.5, review R-B4b). Paper (§9.3, "The two return terms"):

> Thus `ξ = ω γ⃖` is simple. For `j = |ω|`,
>   `r_s(γ) = r_s(ξ⃖)`,   `q_p(y) ≤ C_d Σ_{h=0}^{min(j,R_0+1)} d^{-h} r_{j-h}(ξ)`.   (eq:twohazards)
> For the inequality strip the longest initial retreat of the probe along `ω`. It cannot reach
> `v`. The next edge does not reverse the incoming edge at the shortened prefix. The remaining
> probe must hit an earlier pivot on `p`, forcing a repeat. For each retreat length these remaining
> paths are prefix-free since they stop at the first such pivot.

## Setting (head-first lists, as L3)
`Om = Q ++ v :: Pl ∈ SP H` is the joined simple word `ω : x → y` read backwards: `y` is its head,
`v = ω_{|p|}` is the end of the outer prefix, `Pl` lists the strict-prefix pivots `ω_{|p|-1}, …, ω_0`
of `p` and `Q = [ω_j, …, ω_{|p|+1}]` is nonempty (`|p| < j`). The state of `ξ` (equivalently of
`ω`) through index `j - h` is `Om.drop h`. `q_p(y) = qp H d Pl.toFinset v W y`.

## Result
**`twohaz`**: `qp H d Pl.toFinset v W y ≤ Σ_{h < |Q|} d^{-h} · r(Om.drop h, W)` (constant `1`;
`h < |Q| = j - |p|` is the retreat length, which cannot reach `v`; `h ≤ W` automatically since the
terms with `h > W` vanish only in the sum on the left — the right side is an upper bound).
The first identity of (eq:twohazards) is definitional here: the hazard of the continuation state
`[y_s, …, y_0]` is used both for the probe (`probe_le`) and as a reversed-word hazard of `ξ`.

## Deviations
Constant `1` instead of `C_d` (as the review's numerics indicate, tight). The sum over `h` runs over
all retreat lengths `< |Q|` (`≤ min(j, W)` in the paper; the extra terms are nonnegative).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalCounting.Walks.Prop31.Away

open CriticalCounting CriticalCounting.HardCore.Walk CriticalCounting.HardCore.Geometry
  CriticalCounting.Walks.Prop31.Geom

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
  {d : ℕ}

/-- Nonreversing steps of a single walk beyond the state `b`. -/
def NR1 (H : SimpleGraph V) (b f : List V) : Prop :=
  ∀ (u : V) (m : List V), b <:+ m → (u :: m) <:+ f →
    ∃ a c r, m = a :: c :: r ∧ H.Adj a u ∧ u ≠ c

/-- Gluing a simple chain to a state without reversal at the junction gives a nonreversing walk. -/
lemma nr1_append {b0 b1 : V} {br : List V} : ∀ A : List V,
    (A ++ b0 :: b1 :: br).IsChain H.Adj → (A ++ [b0]).Nodup → A.getLast? ≠ some b1 →
    NR1 H (b0 :: b1 :: br) (A ++ b0 :: b1 :: br)
  | [], _, _, _ => by
    intro u m hm hs
    have h1 := hm.length_le; have h2 := hs.length_le; simp at h1 h2; omega
  | x :: A', hch, hnd, hlast => by
    intro u m hm hs
    rw [List.cons_append] at hs
    rcases List.suffix_cons_iff.1 hs with h | h
    · obtain ⟨rfl, rfl⟩ := List.cons.inj h
      rw [List.cons_append] at hch
      match A', hch, hnd, hlast with
      | [], hch, _, hlast =>
        refine ⟨b0, b1, br, rfl, (List.isChain_cons_cons.1 hch).1.symm, ?_⟩
        intro h'; exact hlast (by simp [h'])
      | [x1], hch, hnd, _ =>
        refine ⟨x1, b0, b1 :: br, rfl, (List.isChain_cons_cons.1 hch).1.symm, ?_⟩
        intro h'; subst h'; simp at hnd
      | x1 :: x2 :: A'', hch, hnd, _ =>
        refine ⟨x1, x2, A'' ++ b0 :: b1 :: br, rfl, (List.isChain_cons_cons.1 hch).1.symm, ?_⟩
        intro h'; subst h'; simp at hnd
    · refine nr1_append A' hch.tail (hnd.sublist (by simp)) ?_ u m hm h
      cases A' with
      | nil => simp
      | cons a A'' => rwa [List.getLast?_cons_cons] at hlast

lemma drop_mem_SP {l : List V} (hl : l ∈ SP H) {h : ℕ} (hh : h < l.length) : l.drop h ∈ SP H := by
  obtain ⟨-, hnd, hc⟩ := mem_SP.1 hl
  refine mem_SP.2 ⟨?_, hnd.sublist (List.drop_sublist _ _), hc.drop h⟩
  intro h0; have := congrArg List.length h0; simp at this; omega

/-- The retreat set: `(Om.take (h+1)).reverse` is a suffix of `l`. -/
def Ret (Om l : List V) (h : ℕ) : Prop := (Om.take (h + 1)).reverse <:+ l

/-- The maximal retreat length of `l` along `Om`. -/
def hret (Om l : List V) : ℕ := Nat.findGreatest (Ret Om l) (l.length - 1)

/-- **Data of the maximal retreat** of a `q_p` path along the joined word. -/
lemma ret_data {Q Pl : List V} {v y : V} (hOm : Q ++ v :: Pl ∈ SP H)
    (hy : (Q ++ v :: Pl).head? = some y) {j : ℕ} {l : List V} (hl : l ∈ spaths H j y)
    (hq : QPath Pl.toFinset v l) :
    hret (Q ++ v :: Pl) l < Q.length ∧ ∃ A F0 b0 b1 br,
      Q ++ v :: Pl = F0 ++ b0 :: b1 :: br ∧ F0.length = hret (Q ++ v :: Pl) l ∧
      l = A ++ b0 :: F0.reverse ∧ A ≠ [] ∧ A.getLast? ≠ some b1 := by
  set Om := Q ++ v :: Pl
  set h := hret Om l
  obtain ⟨hlen, hsuf, hnd, hch⟩ := mem_spaths.1 hl
  obtain ⟨hvl, ⟨z0, hz0, hhead⟩, htl⟩ := hq
  have hOmnd := (mem_SP.1 hOm).2.1
  -- `P 0`
  have hP0 : Ret Om l 0 := by
    have : Om.take 1 = [y] := by
      cases hO : Om with
      | nil => simp [Om] at hO
      | cons a r => rw [hO] at hy; simp at hy; simp [hy]
    unfold Ret; rw [this]; simpa using hsuf
  have hPh : Ret Om l h := Nat.findGreatest_spec (Nat.zero_le _) hP0
  -- `h < |Q|`: the retreat cannot reach `v`
  have hhQ : h < Q.length := by
    by_contra hc
    rw [not_lt] at hc
    apply hvl
    have h1 : v ∈ Om.take (h + 1) := by
      have : Q ++ [v] <+: Om.take (h + 1) := by
        have e : Om.take (Q.length + 1) = Q ++ [v] := by simp [Om, List.take_append]
        rw [← e]
        exact List.take_prefix_take_left (by omega)
      exact this.subset (by simp)
    exact hPh.subset (List.mem_reverse.2 h1)
  refine ⟨hhQ, ?_⟩
  -- decompose `Om` at `h`
  have hOmlen : h + 2 ≤ Om.length := by simp [Om]; omega
  obtain ⟨b0, b1, br, hdrop⟩ := exists_two (b := Om.drop h) (by simp; omega)
  set F0 := Om.take h
  have hF0 : F0.length = h := by simp [F0]; omega
  have hOm_eq : Om = F0 ++ b0 :: b1 :: br := by rw [← hdrop, List.take_append_drop]
  have htake1 : Om.take (h + 1) = F0 ++ [b0] := by
    rw [hOm_eq, List.take_append, hF0]; simp [F0]
  have htake2 : Om.take (h + 1 + 1) = F0 ++ [b0, b1] := by
    rw [hOm_eq, List.take_append, List.take_of_length_le (by rw [hF0]; omega), hF0,
      show h + 1 + 1 - h = 2 by omega]
    rfl
  obtain ⟨A, hA⟩ := hPh
  rw [htake1] at hA
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append] at hA
  have hl_eq : l = A ++ b0 :: F0.reverse := by rw [← hA]; simp
  refine ⟨A, F0, b0, b1, br, hOm_eq, hF0, hl_eq, ?_, ?_⟩
  · -- `A ≠ []`: otherwise the head of `l` lies in `Q`
    rintro rfl
    have hb0 : b0 ∈ Q := by
      have : b0 ∈ Om.take (h + 1) := by rw [htake1]; simp
      have e : Om.take (h + 1) = Q.take (h + 1) := by
        simp [Om, List.take_append]; omega
      rw [e] at this; exact List.mem_of_mem_take this
    rw [hl_eq] at hhead; simp at hhead; subst hhead
    rw [List.mem_toFinset] at hz0
    have := (List.nodup_append.1 hOmnd).2.2 b0 hb0 b0 (List.mem_cons_of_mem _ hz0)
    exact this rfl
  · -- maximality
    intro hlast
    have hA' : A = A.dropLast ++ [b1] := (List.dropLast_append_getLast? b1 hlast).symm
    have hP1 : Ret Om l (h + 1) := by
      unfold Ret; rw [htake2]
      refine ⟨A.dropLast, ?_⟩
      rw [hl_eq]; conv_rhs => rw [hA']
      simp
    have hle : h + 1 ≤ l.length - 1 := by
      rw [hl_eq]; simp [hF0]
      have : A.length ≠ 0 := by intro h0; rw [List.length_eq_zero_iff] at h0; subst h0; simp at hlast
      omega
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self h) hle hP1

/-- The remainder walk of a `q_p` path after its retreat of length `h`, glued to the state of the
joined word through index `j - h`. -/
def remW (Om l : List V) (h : ℕ) : List V := l.take (l.length - (h + 1)) ++ Om.drop h

/-- Data of the remainder walk. -/
lemma rem_data {Q Pl : List V} {v y : V} (hOm : Q ++ v :: Pl ∈ SP H)
    (hy : (Q ++ v :: Pl).head? = some y) {j : ℕ} {l : List V} (hl : l ∈ spaths H j y)
    (hq : QPath Pl.toFinset v l) :
    ∃ A b0 b1 br, (Q ++ v :: Pl).drop (hret (Q ++ v :: Pl) l) = b0 :: b1 :: br ∧
      remW (Q ++ v :: Pl) l (hret (Q ++ v :: Pl) l) = A ++ b0 :: b1 :: br ∧
      l = A ++ ((Q ++ v :: Pl).take (hret (Q ++ v :: Pl) l + 1)).reverse ∧
      A ≠ [] ∧ A.getLast? ≠ some b1 ∧ A.length ≤ j ∧ (A ++ [b0]).Nodup ∧
      (A ++ [b0]).IsChain H.Adj ∧ (∃ a ∈ Pl, A.head? = some a) ∧
      hret (Q ++ v :: Pl) l < Q.length := by
  obtain ⟨hhQ, A, F0, b0, b1, br, hOm_eq, hF0, hl_eq, hA, hlast⟩ := ret_data hOm hy hl hq
  set h := hret (Q ++ v :: Pl) l
  obtain ⟨hlen, -, hnd, hch⟩ := mem_spaths.1 hl
  have hdrop : (Q ++ v :: Pl).drop h = b0 :: b1 :: br := by
    rw [hOm_eq, List.drop_append_of_le_length (by rw [hF0]),
      List.drop_eq_nil_of_le (by rw [hF0]), List.nil_append]
  have htake : (Q ++ v :: Pl).take (h + 1) = F0 ++ [b0] := by
    rw [hOm_eq, List.take_append, List.take_of_length_le (by rw [hF0]; omega), hF0,
      show h + 1 - h = 1 by omega]
    rfl
  have hlA : l.length = A.length + (h + 1) := by rw [hl_eq]; simp [hF0]
  refine ⟨A, b0, b1, br, hdrop, ?_, ?_, hA, hlast, by omega, ?_, ?_, ?_, hhQ⟩
  · unfold remW; rw [hdrop, hlA, Nat.add_sub_cancel, hl_eq, List.take_left']; simp
  · rw [htake, hl_eq]; simp
  · rw [hl_eq] at hnd; exact hnd.sublist (by simp)
  · rw [hl_eq] at hch
    have : A ++ b0 :: F0.reverse = (A ++ [b0]) ++ F0.reverse := by simp
    rw [this] at hch
    exact (List.isChain_append.1 hch).1
  · obtain ⟨-, ⟨z0, hz0, hhead⟩, -⟩ := hq
    cases A with
    | nil => exact absurd rfl hA
    | cons a A' =>
      rw [hl_eq] at hhead; simp at hhead; subst hhead
      exact ⟨a, List.mem_toFinset.1 hz0, rfl⟩

/-- **(eq:twohazards), second bound**: `q_p(y) ≤ Σ_{h < |Q|} d^{-h} r(Om.drop h, W)`. -/
theorem twohaz (hd : 1 ≤ d) (hdeg : ∀ x, H.degree x ≤ d + 1) {Q Pl : List V} {v y : V}
    (hOm : Q ++ v :: Pl ∈ SP H) (hy : (Q ++ v :: Pl).head? = some y) (W : ℕ) :
    qp H d Pl.toFinset v W y ≤
      ∑ h ∈ range Q.length, ((d : ℝ) ^ h)⁻¹ * hz H d ((Q ++ v :: Pl).drop h) W := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  set Om := Q ++ v :: Pl with hOmdef
  set Pp := Pl.toFinset
  set Lq := (range (W + 1)).biUnion fun j => (spaths H j y).filter (QPath Pp v)
  have hqp : qp H d Pp v W y = ∑ l ∈ Lq, ((d : ℝ) ^ (l.length - 1))⁻¹ := by
    rw [sum_biUnion]
    · unfold qp qpJ
      refine sum_congr rfl fun j _ => ?_
      rw [sum_filter]
      refine sum_congr rfl fun l hl => ?_
      rw [(mem_spaths.1 hl).1]; simp
    · intro j _ j' _ hjj
      simp only [Function.onFun]
      rw [disjoint_left]
      intro l hl hl'
      have h1 := (mem_spaths.1 (mem_filter.1 hl).1).1
      have h2 := (mem_spaths.1 (mem_filter.1 hl').1).1
      exact hjj (by omega)
  rw [hqp]
  have hmem : ∀ l ∈ Lq, ∃ j, j ≤ W ∧ l ∈ spaths H j y ∧ QPath Pp v l := by
    intro l hl
    obtain ⟨j, hj, hl⟩ := mem_biUnion.1 hl
    exact ⟨j, by simp at hj; omega, (mem_filter.1 hl).1, (mem_filter.1 hl).2⟩
  rw [← sum_fiberwise_of_maps_to (g := hret Om) (t := range Q.length) (fun l hl => by
    obtain ⟨j, -, hl, hq⟩ := hmem l hl
    obtain ⟨A, b0, b1, br, -, -, -, -, -, -, -, -, -, hlt⟩ := rem_data hOm hy hl hq
    exact mem_range.2 hlt)]
  refine sum_le_sum fun h hh => ?_
  have hhQ : h < Q.length := mem_range.1 hh
  set Lh := Lq.filter (fun l => hret Om l = h)
  set b := Om.drop h
  have hbSP : b ∈ SP H := drop_mem_SP hOm (by simp [Om]; omega)
  have hb2 : 2 ≤ b.length := by simp [b, Om]; omega
  -- data at each `l ∈ Lh`
  have hdata : ∀ l ∈ Lh, ∃ A b0 b1 br, b = b0 :: b1 :: br ∧ remW Om l h = A ++ b ∧
      l = A ++ (Om.take (h + 1)).reverse ∧ A ≠ [] ∧ A.getLast? ≠ some b1 ∧ A.length ≤ W ∧
      (A ++ [b0]).Nodup ∧ (A ++ [b0]).IsChain H.Adj ∧ (∃ a ∈ Pl, A.head? = some a) ∧
      QPath Pp v l := by
    intro l hl
    obtain ⟨hlq, hlh⟩ := mem_filter.1 hl
    obtain ⟨j, hjW, hlj, hq⟩ := hmem l hlq
    obtain ⟨A, b0, b1, br, hdrop, hrem, hleq, hA, hlast, hAj, hnd, hch, hhead, -⟩ :=
      rem_data hOm hy hlj hq
    rw [hlh] at hdrop hrem hleq
    exact ⟨A, b0, b1, br, hdrop, by rw [hrem]; exact congrArg (A ++ ·) hdrop.symm, hleq, hA,
      hlast, by omega, hnd, hch,
      hhead, hq⟩
  -- injectivity and prefix-freeness through the common retreat
  have hsuf : ∀ l ∈ Lh, ∀ l' ∈ Lh, remW Om l h <:+ remW Om l' h → l = l' := by
    intro l hl l' hl' hs
    obtain ⟨A, -, -, -, -, hrem, hleq, hA, -, -, -, -, ⟨a, haP, hah⟩, -⟩ := hdata l hl
    obtain ⟨A', -, -, -, -, hrem', hleq', -, -, -, -, -, -, ⟨-, -, htl'⟩⟩ := hdata l' hl'
    rw [hrem, hrem'] at hs
    obtain ⟨c, hc⟩ := hs
    have hcA : c ++ A = A' := List.append_cancel_right (by rw [← hc]; simp)
    cases c with
    | nil => simp at hcA; rw [hleq, hleq', hcA]
    | cons c0 c' =>
      exfalso
      apply htl' a
      · rw [hleq', ← hcA]
        cases A with
        | nil => exact absurd rfl hA
        | cons a0 A0 =>
          simp at hah; subst hah
          simp
      · exact List.mem_toFinset.2 haP
  have hinj : Set.InjOn (fun l => remW Om l h) Lh := fun l hl l' hl' he =>
    hsuf l hl l' hl' (by simp only at he; rw [he])
  calc ∑ l ∈ Lh, ((d : ℝ) ^ (l.length - 1))⁻¹
      = ∑ l ∈ Lh, ((d : ℝ) ^ h)⁻¹ * ((d : ℝ) ^ ((remW Om l h).length - b.length))⁻¹ := by
        refine sum_congr rfl fun l hl => ?_
        obtain ⟨A, -, -, -, -, hrem, hleq, -⟩ := hdata l hl
        have hT : ((Om.take (h + 1)).reverse).length = h + 1 := by
          simp [Om]; omega
        rw [hrem, hleq, List.length_append, hT, List.length_append,
          show A.length + (h + 1) - 1 = h + A.length by omega,
          show A.length + b.length - b.length = A.length by omega, pow_add, mul_inv]
    _ = ((d : ℝ) ^ h)⁻¹ * ∑ f ∈ Lh.image (fun l => remW Om l h),
          ((d : ℝ) ^ (f.length - b.length))⁻¹ := by
        rw [mul_sum, sum_image hinj]
    _ ≤ ((d : ℝ) ^ h)⁻¹ * hz H d b W := by
        refine mul_le_mul_of_nonneg_left (pf_le_hz hd hdeg W b hbSP hb2 _ ?_ ?_ ?_)
          (by positivity)
        · intro f hf
          obtain ⟨l, hl, rfl⟩ := mem_image.1 hf
          obtain ⟨A, b0, b1, br, hbe, hrem, -, hA, -, hAW, -, -, ⟨a, haP, hah⟩, -⟩ := hdata l hl
          rw [hrem]
          refine ⟨List.suffix_append _ _, by simp; omega, ?_⟩
          intro hnd
          have haA : a ∈ A := List.mem_of_mem_head? hah
          have hab : a ∈ b := by
            have : b = Q.drop h ++ v :: Pl := by
              simp only [b, Om]; rw [List.drop_append_of_le_length (by omega)]
            rw [this]; simp [haP]
          exact (List.nodup_append.1 hnd).2.2 a haA a hab rfl
        · intro f hf f' hf' hs
          obtain ⟨l, hl, rfl⟩ := mem_image.1 hf
          obtain ⟨l', hl', rfl⟩ := mem_image.1 hf'
          rw [hsuf l hl l' hl' hs]
        · intro f hf
          obtain ⟨l, hl, rfl⟩ := mem_image.1 hf
          obtain ⟨A, b0, b1, br, hbe, hrem, -, -, hlast, -, hnd, hch, -⟩ := hdata l hl
          have hbch := (mem_SP.1 hbSP).2.2
          rw [hbe] at hbch
          obtain ⟨h01, h1r⟩ := List.isChain_cons_cons.1 hbch
          have hn := nr1_append A (List.isChain_append_cons_cons.2 ⟨hch, h01, h1r⟩) hnd hlast
          rw [hrem, hbe]
          exact hn

end CriticalCounting.Walks.Prop31.Away
