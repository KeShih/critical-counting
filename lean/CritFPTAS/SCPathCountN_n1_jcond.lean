import CritFPTAS.SCPathCountStmts
import CritFPTAS.SCPathCountBasic

/-!
# PATHCOUNT-N1, node [N1JC] `n1_jcond`: the alternative charge has bounded remaining expectation

Design report: `formalization/reports/SCTRANSPORT-design.md` §13.2, §14 (parallel round 1). Source:
`proof/levels.md` §1: "Each `J_{a,s}` is bounded by first arrival. Its expectation given the live
prefix at `a` is at most `C D(v_a)` by summing oriented simple cycles with a prescribed first `s`
steps along the backbone. … Since `Σ_a D(v_a)` is a cost …".

The frozen statement is `N1JCStmt d` (`SCPathCountStmts.lean`, sha256 `301f4dcf…`), equal by `rfl`
to `type_of% (@n1_jcond d hd)` of `SCPathCountNodes.lean:132` (sha256 `80ab0201…`). The node has no
`may_assume` hypotheses; `n1_jcond_proof` is unconditional.

## Proof

Fix `η > 0`, put `q = e^{-η} < 1`, let `B` be the squared-row Green bound (`green_square_sum`) and
`C = max C_D 0` with `C_D` the WALKS-14 constant (`green_cycle_bound`). For a live prefix `τ` and a
length `s ≥ 1`, write `J(l) = Jalt G d l.reverse (|l|−1−s) s` (the alternatives to the segment of
`l` of length `s` that ends at the newest vertex). Split `l ∈ sufCls τ`:
* **pending** (`|l| < |τ| + s`, the segment starts before the head of `τ`): `J(l) ≤ G(x,y) ≤ √B`
  (`Jalt_le_sqrt`: `greenFn_eq_pl`, `green_le_sqrt`), and the extensions of `τ` of each fixed
  length carry total weight `≤ π(τ)` (`sum_len_le`: `sufCls_split`, `sum_fresh_le`); there are `s`
  lengths, so this part is `≤ s √B π(τ)` (`sum_short_le`);
* **later** (`|l| ≥ |τ| + s`): group by `ρ = l.drop s ∈ sufCls τ` (the prefix at the segment
  start, head `x`). On the fibre `l = m ++ ρ` with `|m| = s`: `π(l) ≤ π(ρ) d^{-s}`
  (`liveWt_append_le'`), and `J(l)` is the alternative sum `JxR x y (x :: m.reverse)` of the
  segment `x :: m.reverse` (`Jalt_append`). The pair (segment `m`, alternative `π`) is sent to the
  simple path `π.dropLast ++ m` from `x` to the first segment step `u ∼ x`, of length `≥ 2` (the
  oriented cycle through `x`), injectively and with the same weight `d^{-s} d^{-|π|} =
  d^{-1} d^{-(|c|-1)}` (`cycle_bound`). Hence the fibre is `≤ π(ρ) · 2 D(x)` (`fiber_le`; `D =
  cycleSum` is half the oriented-cycle sum), and REM-GREEN (`rem_green`) with `green_cycle_bound`
  gives `≤ 2 C π(τ)` (`later_le`).
Summing `e^{-ηs}(s√B + 2C)` over `1 ≤ s ≤ n` against the geometric series gives
`M = √B q/(1−q)² + 2C/(1−q)`.

This module is sorry-free. AI work, not human-reviewed.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCPathCount

open Finset Walks SCTransport

namespace N1JCAux

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

/-- First arrival: `J_{a,s} ≤ G(x, y) ≤ √B`. -/
lemma Jalt_le_sqrt {B : ℝ} (hB : ∀ x, ∑ y, greenFn G d x y ^ 2 ≤ B) (P : List V) (a s : ℕ) :
    Jalt G d P a s ≤ Real.sqrt B := by
  unfold Jalt
  split
  · rename_i x y _ _
    refine le_trans ?_ (green_le_sqrt hB x y)
    rw [greenFn_eq_pl]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ => wd_nonneg d _
  · exact Real.sqrt_nonneg B

/-- Survival of fixed-length extensions: the live extensions of `τ` of length `|τ| + k` carry
total weight at most `π(τ)`. -/
lemma sum_len_le (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (a : V) :
    ∀ (k : ℕ) (τ : List V), IsLive G a τ →
      ∑ l ∈ (sufCls G a τ).filter (fun l => l.length = τ.length + k), liveWt d l ≤
        liveWt d τ := by
  intro k
  induction k with
  | zero =>
    intro τ hτ
    rw [Finset.sum_filter, sufCls_split a hτ]
    have h0 : ∑ u ∈ freshNbrs G τ, ∑ l ∈ sufCls G a (u :: τ),
        (if l.length = τ.length + 0 then liveWt d l else 0) = 0 := by
      refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun l hl => ?_
      have := (mem_sufCls.1 hl).2.length_le
      simp only [List.length_cons] at this
      rw [if_neg (by omega)]
    rw [h0, add_zero, if_pos (by simp)]
  | succ k ih =>
    intro τ hτ
    rw [Finset.sum_filter, sufCls_split a hτ, if_neg (by omega), zero_add]
    calc ∑ u ∈ freshNbrs G τ, ∑ l ∈ sufCls G a (u :: τ),
          (if l.length = τ.length + (k + 1) then liveWt d l else 0)
        = ∑ u ∈ freshNbrs G τ, ∑ l ∈ (sufCls G a (u :: τ)).filter
            (fun l => l.length = (u :: τ).length + k), liveWt d l := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun l _ => ?_
          simp only [List.length_cons, show τ.length + (k + 1) = τ.length + 1 + k by omega]
      _ ≤ ∑ u ∈ freshNbrs G τ, liveWt d (u :: τ) :=
          Finset.sum_le_sum fun u hu => ih _ (live_cons_fresh hτ hu)
      _ ≤ liveWt d τ := sum_fresh_le hd hdeg hτ

/-- The pending lengths: `Σ_{l ⊒ τ, |l| < |τ| + s} π(l) ≤ s π(τ)`. -/
lemma sum_short_le (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (a : V) {τ : List V}
    (hτ : IsLive G a τ) (s : ℕ) :
    ∑ l ∈ (sufCls G a τ).filter (fun l => l.length < τ.length + s), liveWt d l ≤
      s * liveWt d τ := by
  have hmaps : ∀ l ∈ (sufCls G a τ).filter (fun l => l.length < τ.length + s),
      l.length - τ.length ∈ range s := by
    intro l hl
    rw [Finset.mem_filter] at hl
    have := (mem_sufCls.1 hl.1).2.length_le
    rw [Finset.mem_range]; omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  calc ∑ k ∈ range s, ∑ l ∈ ((sufCls G a τ).filter (fun l => l.length < τ.length + s)).filter
          (fun l => l.length - τ.length = k), liveWt d l
      ≤ ∑ _k ∈ range s, liveWt d τ := by
        refine Finset.sum_le_sum fun k _ => le_trans ?_ (sum_len_le hd hdeg a k τ hτ)
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => liveWt_nonneg d _
        intro l hl
        simp only [Finset.mem_filter] at hl ⊢
        have := (mem_sufCls.1 hl.1.1).2.length_le
        exact ⟨hl.1.1, by omega⟩
    _ = s * liveWt d τ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- The alternatives to a segment `R = [x, …, y]` (chronological): simple paths from `x` to `y`
other than `R`, internally avoiding `R`. -/
noncomputable def JxR (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (x y : V) (R : List V) : ℝ :=
  ∑ π ∈ (pl G x y).filter (fun π => π ≠ R ∧ ∀ z ∈ π.tail.dropLast, z ∉ R), wd d π

lemma JxR_nonneg (x y : V) (R : List V) : 0 ≤ JxR G d x y R :=
  Finset.sum_nonneg fun π _ => wd_nonneg d π

/-- `Jalt` of a path `A ++ R` at the segment `R` (of length `s`, from `x` to `y`). -/
lemma Jalt_append (A R : List V) (s : ℕ) {x y : V} (hR : R.length = s + 1)
    (hx : R.head? = some x) (hy : R.getLast? = some y) :
    Jalt G d (A ++ R) A.length s = JxR G d x y R := by
  have h1 : (A ++ R)[A.length]? = some x := by
    rw [List.getElem?_append_right (le_refl _), Nat.sub_self, ← List.head?_eq_getElem?]; exact hx
  have h2 : (A ++ R)[A.length + s]? = some y := by
    rw [List.getElem?_append_right (by omega), show A.length + s - A.length = s by omega]
    rw [List.getLast?_eq_getElem?, hR] at hy
    simpa using hy
  have h3 : seg (A ++ R) A.length (A.length + s) = R := by
    unfold seg
    rw [if_pos (by omega), List.drop_left, show A.length + s + 1 - A.length = s + 1 by omega,
      ← hR, List.take_length]
  unfold Jalt
  rw [h1, h2]
  simp only [h3]
  rfl

/-- Segments of length `s` ending at `x`, newest first without `x`: `m` with `m ++ [x]` live from
`x` and `|m| = s`. -/
noncomputable def Mset (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) (s : ℕ) :
    Finset (List V) :=
  (shortLists V).filter (fun m => m.length = s ∧ IsLive G x (m ++ [x]))

lemma getLast?_eq_getLastD {L : List V} (h : L ≠ []) (x : V) :
    L.getLast? = some (L.getLastD x) := by
  rw [List.getLastD_eq_getLast?]
  cases hL : L.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.1 hL) h
  | some u => rfl

/-- The facts behind the cycle encoding `(m, π) ↦ π.dropLast ++ m`. -/
lemma cyc_facts {x : V} {s : ℕ} (hs : 1 ≤ s) {m π : List V} (hm : m ∈ Mset G x s)
    (hπ : π ∈ (pl G x (m.headD x)).filter
      (fun π => π ≠ x :: m.reverse ∧ ∀ z ∈ π.tail.dropLast, z ∉ x :: m.reverse)) :
    π.dropLast ++ [m.headD x] = π ∧ m.length = s ∧ G.Adj x (m.getLastD x) ∧
      π.dropLast ++ m ∈ (pl G x (m.getLastD x)).filter (fun c => 2 ≤ c.length - 1) ∧
      ((d : ℝ)⁻¹) ^ s * wd d π ≤ (d : ℝ)⁻¹ * wd d (π.dropLast ++ m) := by
  obtain ⟨hml, hmlive⟩ := (Finset.mem_filter.1 hm).2
  obtain ⟨hπpl, hne, hz⟩ := Finset.mem_filter.1 hπ
  obtain ⟨hπh, hπl, hπnd, hπch⟩ := (mem_pl (G := G)).1 hπpl
  obtain ⟨-, hmnd, hmch⟩ := hmlive
  obtain ⟨b, m', rfl⟩ := List.exists_cons_of_ne_nil
    (show m ≠ [] by rintro rfl; simp at hml; omega)
  simp only [List.headD_cons] at hπl hne hz ⊢
  -- `x ∉ b :: m'`
  have hxm : x ∉ b :: m' := by
    intro hx
    have := (List.nodup_append.1 hmnd).2.2 x hx x (List.mem_singleton_self x)
    exact this rfl
  -- decompose `π = x :: (w ++ [b])`
  obtain ⟨π', rfl⟩ : ∃ π', π = x :: π' := by
    cases π with
    | nil => simp at hπh
    | cons c π' => simp at hπh; exact ⟨π', by rw [hπh]⟩
  have hπ'ne : π' ≠ [] := by
    rintro rfl
    simp at hπl
    exact hxm (hπl ▸ List.mem_cons_self)
  obtain ⟨w, rfl⟩ : ∃ w, π' = w ++ [b] := by
    rcases List.eq_nil_or_concat π' with h | ⟨L, c, h⟩
    · exact absurd h hπ'ne
    · subst h
      simp only [List.concat_eq_append] at hπl ⊢
      have : c = b := by simpa [List.getLast?_cons] using hπl
      exact ⟨L, by rw [this]⟩
  have hdl : (x :: (w ++ [b])).dropLast = x :: w := by
    rw [List.dropLast_cons_of_ne_nil (by simp), List.dropLast_concat]
  have htl : (x :: (w ++ [b])).tail.dropLast = w := by simp
  rw [hdl]
  rw [htl] at hz
  simp only [List.mem_cons, List.mem_reverse, not_or] at hz
  -- nodup / chain pieces
  have hπnd' := List.nodup_cons.1 hπnd
  have hxw : x ∉ w := fun h => hπnd'.1 (List.mem_append_left _ h)
  have hwnd : w.Nodup := (List.nodup_append.1 hπnd'.2).1
  have hmnd' : (b :: m').Nodup := (List.nodup_append.1 hmnd).1
  have hπch' : ((x :: w) ++ [b]).IsChain G.Adj := by simpa using hπch
  obtain ⟨hxwch, -, hjun⟩ := List.isChain_append.1 hπch'
  obtain ⟨hmch', -, hmjun⟩ := List.isChain_append.1 hmch
  have hmne : (b :: m') ≠ [] := List.cons_ne_nil b m'
  have hu := getLast?_eq_getLastD hmne x
  refine ⟨by simp, hml, ?_, ?_, ?_⟩
  · -- the first segment step is a neighbour of `x`
    exact (hmjun _ hu x (by simp)).symm
  · rw [Finset.mem_filter, mem_pl]
    refine ⟨⟨by simp, ?_, ?_, ?_⟩, ?_⟩
    · rw [List.getLast?_append_of_ne_nil _ hmne]; exact hu
    · rw [List.cons_append, List.nodup_cons, List.nodup_append]
      refine ⟨?_, hwnd, hmnd', ?_⟩
      · rw [List.mem_append, not_or]; exact ⟨hxw, hxm⟩
      · intro z hzw z' hz' hzz
        rw [← hzz] at hz'
        rcases List.mem_cons.1 hz' with h | h
        · exact (hz z hzw).2.1 h
        · exact (hz z hzw).2.2 h
    · exact hxwch.append hmch' (fun a ha c hc => by
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hc
        subst hc
        exact hjun a ha b (by simp))
    · simp only [List.length_append, List.length_cons]
      simp only [List.length_cons] at hml
      by_contra hlt
      have hw0' : w.length = 0 := by omega
      have hm0' : m'.length = 0 := by omega
      have hw0 : w = [] := List.length_eq_zero_iff.1 hw0'
      have hm0 : m' = [] := List.length_eq_zero_iff.1 hm0'
      subst hw0; subst hm0
      exact hne rfl
  · simp only [wd, List.length_append, List.length_cons, List.length_nil]
    simp only [List.length_cons] at hml
    rw [← pow_succ', ← pow_add]
    apply le_of_eq
    congr 1
    omega

/-- **The oriented-cycle bound** (levels.md §1, "summing oriented simple cycles with a prescribed
first `s` steps along the backbone"): `Σ_{|m| = s} d^{-s} J(m) ≤ 2 D(x)`. -/
lemma cycle_bound (x : V) {s : ℕ} (hs : 1 ≤ s) :
    ∑ m ∈ Mset G x s, ((d : ℝ)⁻¹) ^ s * JxR G d x (m.headD x) (x :: m.reverse) ≤
      2 * cycleSum G d x := by
  have hR : 2 * cycleSum G d x = ∑ q ∈ (univ.filter (G.Adj x)).sigma
      (fun u => (pl G x u).filter (fun c => 2 ≤ c.length - 1)), (d : ℝ)⁻¹ * wd d q.2 := by
    rw [Finset.sum_sigma]
    unfold cycleSum
    rw [← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [greenTail_symm, greenTail_eq_gw, gw, Finset.mul_sum]
  have hL : ∑ m ∈ Mset G x s, ((d : ℝ)⁻¹) ^ s * JxR G d x (m.headD x) (x :: m.reverse) =
      ∑ p ∈ (Mset G x s).sigma (fun m => (pl G x (m.headD x)).filter
        (fun π => π ≠ x :: m.reverse ∧ ∀ z ∈ π.tail.dropLast, z ∉ x :: m.reverse)),
        ((d : ℝ)⁻¹) ^ s * wd d p.2 := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [JxR, Finset.mul_sum]
  rw [hR, hL]
  refine sum_le_of_inj
    (fun p => (⟨p.1.getLastD x, p.2.dropLast ++ p.1⟩ : (_ : V) × List V)) ?_ ?_ ?_ ?_
  · intro q _; exact mul_nonneg (by positivity) (wd_nonneg d _)
  · rintro ⟨m, π⟩ hp
    rw [Finset.mem_sigma] at hp
    obtain ⟨-, -, hadj, hmem, -⟩ := cyc_facts (G := G) (d := d) hs hp.1 hp.2
    rw [Finset.mem_sigma]
    exact ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hadj⟩, hmem⟩
  · rintro ⟨m1, π1⟩ hp1 ⟨m2, π2⟩ hp2 h
    rw [Finset.mem_sigma] at hp1 hp2
    obtain ⟨hr1, hl1, -⟩ := cyc_facts (G := G) (d := d) hs hp1.1 hp1.2
    obtain ⟨hr2, hl2, -⟩ := cyc_facts (G := G) (d := d) hs hp2.1 hp2.2
    dsimp only at hr1 hr2 hl1 hl2 h
    have h' : π1.dropLast ++ m1 = π2.dropLast ++ m2 := eq_of_heq (Sigma.mk.inj_iff.1 h).2
    obtain ⟨e1, e2⟩ := List.append_inj' h' (by rw [hl1, hl2])
    subst e2
    have : π1 = π2 := by rw [← hr1, ← hr2, e1]
    subst this
    rfl
  · rintro ⟨m, π⟩ hp
    rw [Finset.mem_sigma] at hp
    exact (cyc_facts (G := G) (d := d) hs hp.1 hp.2).2.2.2.2

/-- **One fibre** (`l = m ++ ρ`, `|m| = s`): `Σ π(l) J(l) ≤ π(ρ) · 2 D(head ρ)`. -/
lemma fiber_le (hd : 1 ≤ d) (a : V) {τ ρ : List V} (hρ : ρ ∈ sufCls G a τ) {s : ℕ} (hs : 1 ≤ s) :
    ∑ l ∈ ((sufCls G a τ).filter (fun l => ¬ l.length < τ.length + s)).filter
        (fun l => l.drop s = ρ),
      liveWt d l * Jalt G d l.reverse (l.length - 1 - s) s ≤
      liveWt d ρ * (2 * cycleSum G d (ρ.headD a)) := by
  have hρl : IsLive G a ρ := (mem_liveSet G).1 (mem_sufCls.1 hρ).1
  obtain ⟨x, ρ', rfl⟩ := List.exists_cons_of_ne_nil (live_ne_nil hρl)
  simp only [List.headD_cons]
  calc _ ≤ ∑ m ∈ Mset G x s, liveWt d (x :: ρ') *
          (((d : ℝ)⁻¹) ^ s * JxR G d x (m.headD x) (x :: m.reverse)) := by
        refine sum_le_of_inj (fun l => l.take s) ?_ ?_ ?_ ?_
        · intro m _
          exact mul_nonneg (liveWt_nonneg d _) (mul_nonneg (by positivity) (JxR_nonneg _ _ _))
        · intro l hl
          simp only [Finset.mem_filter] at hl
          obtain ⟨⟨hlc, hlen⟩, hdrop⟩ := hl
          have hll := (mem_liveSet G).1 (mem_sufCls.1 hlc).1
          have e : l = l.take s ++ x :: ρ' := by rw [← hdrop, List.take_append_drop]
          have hpre : (l.take s ++ [x]) <+: l := ⟨ρ', by rw [List.append_assoc]; exact e.symm⟩
          have hlive : IsLive G x (l.take s ++ [x]) :=
            ⟨by simp, hll.2.1.sublist hpre.sublist, hll.2.2.prefix hpre⟩
          refine Finset.mem_filter.2 ⟨mem_shortLists (by
            rw [List.length_take]; exact (min_le_right _ _).trans hll.2.1.length_le_card), ?_, hlive⟩
          rw [List.length_take]; omega
        · intro l1 hl1 l2 hl2 h
          simp only [Finset.mem_filter] at hl1 hl2
          rw [← List.take_append_drop s l1, ← List.take_append_drop s l2, h, hl1.2, hl2.2]
        · intro l hl
          simp only [Finset.mem_filter] at hl
          obtain ⟨⟨hlc, hlen⟩, hdrop⟩ := hl
          have e : l = l.take s ++ x :: ρ' := by rw [← hdrop, List.take_append_drop]
          have hms : (l.take s).length = s := by rw [List.length_take]; omega
          have hmne : l.take s ≠ [] := by rintro h; rw [h] at hms; simp at hms; omega
          have hrev : l.reverse = ρ'.reverse ++ (x :: (l.take s).reverse) := by
            conv_lhs => rw [e]
            simp
          have hidx : l.length - 1 - s = ρ'.reverse.length := by
            have := congrArg List.length e
            simp only [List.length_append, List.length_cons] at this
            rw [List.length_reverse]; omega
          have hJ : Jalt G d l.reverse (l.length - 1 - s) s =
              JxR G d x ((l.take s).headD x) (x :: (l.take s).reverse) := by
            rw [hidx, hrev]
            refine Jalt_append _ _ s (by simp [hms]) rfl ?_
            obtain ⟨b, m', hbm⟩ := List.exists_cons_of_ne_nil hmne
            rw [hbm]
            simp [List.getLast?_cons]
          have hw : liveWt d l ≤ liveWt d (x :: ρ') * ((d : ℝ)⁻¹) ^ s := by
            have := liveWt_append_le' hd (List.cons_ne_nil x ρ') (l.take s)
            rw [← e, hms] at this
            exact this
          rw [hJ, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right hw (JxR_nonneg _ _ _)
    _ = liveWt d (x :: ρ') * ∑ m ∈ Mset G x s,
          ((d : ℝ)⁻¹) ^ s * JxR G d x (m.headD x) (x :: m.reverse) := by rw [Finset.mul_sum]
    _ ≤ liveWt d (x :: ρ') * (2 * cycleSum G d x) :=
        mul_le_mul_of_nonneg_left (cycle_bound x hs) (liveWt_nonneg d _)

/-- **The later segments**: `Σ_{l ⊒ τ, |l| ≥ |τ| + s} π(l) J(l) ≤ 2 C π(τ)`. -/
lemma later_le (hd : 1 ≤ d) (a : V) {τ : List V} (hτ : τ ∈ liveSet G a) {s : ℕ} (hs : 1 ≤ s)
    {C : ℝ} (hC : ∑ v, greenFn G d (τ.headD a) v * cycleSum G d v ≤ C) :
    ∑ l ∈ (sufCls G a τ).filter (fun l => ¬ l.length < τ.length + s),
      liveWt d l * Jalt G d l.reverse (l.length - 1 - s) s ≤ 2 * C * liveWt d τ := by
  have hmaps : ∀ l ∈ (sufCls G a τ).filter (fun l => ¬ l.length < τ.length + s),
      l.drop s ∈ sufCls G a τ := by
    intro l hl
    simp only [Finset.mem_filter] at hl
    obtain ⟨hlc, hlen⟩ := hl
    obtain ⟨hll, hτl⟩ := mem_sufCls.1 hlc
    have hll' := (mem_liveSet G).1 hll
    have hτne : τ ≠ [] := live_ne_nil ((mem_liveSet G).1 hτ)
    have hτlen : 1 ≤ τ.length := List.length_pos_iff.2 hτne
    have hne : l.drop s ≠ [] := by
      intro h
      have := congrArg List.length h
      simp only [List.length_drop, List.length_nil] at this
      omega
    refine mem_sufCls.2 ⟨(mem_liveSet G).2 (live_of_suffix hll' (List.drop_suffix s l) hne), ?_⟩
    exact List.suffix_of_suffix_length_le hτl (List.drop_suffix s l)
      (by rw [List.length_drop]; omega)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hg : ∀ v, 0 ≤ cycleSum G d v := fun v => SCPos0.cycleSum_nonneg G d v
  calc _ ≤ ∑ ρ ∈ sufCls G a τ, liveWt d ρ * (2 * cycleSum G d (ρ.headD a)) :=
        Finset.sum_le_sum fun ρ hρ => fiber_le hd a hρ hs
    _ = 2 * ∑ ρ ∈ sufCls G a τ, liveWt d ρ * cycleSum G d (ρ.headD a) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ρ _ => by ring
    _ ≤ 2 * (liveWt d τ * ∑ v, greenFn G d (τ.headD a) v * cycleSum G d v) :=
        mul_le_mul_of_nonneg_left (rem_green hd a _ hg hτ) (by norm_num)
    _ ≤ 2 * (liveWt d τ * C) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hC (liveWt_nonneg d τ)) (by norm_num)
    _ = 2 * C * liveWt d τ := by ring

/-- The per-length bound: `Σ_{l ⊒ τ} π(l) J_s(l) ≤ (s√B + 2C) π(τ)`. -/
lemma per_len_le (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {B C : ℝ}
    (hB : ∀ x, ∑ y, greenFn G d x y ^ 2 ≤ B)
    (hC : ∀ x, ∑ v, greenFn G d x v * cycleSum G d v ≤ C)
    (a : V) {τ : List V} (hτ : τ ∈ liveSet G a) {s : ℕ} (hs : 1 ≤ s) :
    ∑ l ∈ sufCls G a τ, liveWt d l * Jalt G d l.reverse (l.length - 1 - s) s ≤
      (s * Real.sqrt B + 2 * C) * liveWt d τ := by
  rw [← Finset.sum_filter_add_sum_filter_not (sufCls G a τ)
    (fun l => l.length < τ.length + s)]
  have hA : ∑ l ∈ (sufCls G a τ).filter (fun l => l.length < τ.length + s),
      liveWt d l * Jalt G d l.reverse (l.length - 1 - s) s ≤ s * Real.sqrt B * liveWt d τ := by
    calc _ ≤ ∑ l ∈ (sufCls G a τ).filter (fun l => l.length < τ.length + s),
            liveWt d l * Real.sqrt B :=
          Finset.sum_le_sum fun l _ =>
            mul_le_mul_of_nonneg_left (Jalt_le_sqrt hB _ _ _) (liveWt_nonneg d l)
      _ = (∑ l ∈ (sufCls G a τ).filter (fun l => l.length < τ.length + s), liveWt d l) *
            Real.sqrt B := by rw [Finset.sum_mul]
      _ ≤ (s * liveWt d τ) * Real.sqrt B :=
          mul_le_mul_of_nonneg_right (sum_short_le hd hdeg a ((mem_liveSet G).1 hτ) s)
            (Real.sqrt_nonneg _)
      _ = s * Real.sqrt B * liveWt d τ := by ring
  have hL := later_le hd a hτ hs (hC (τ.headD a))
  linarith

end N1JCAux

open N1JCAux in
/-- **[N1JC] The alternative charge has bounded remaining expectation** (frozen statement
`N1JCStmt d`, `SCPathCountNodes.lean:132`; levels.md §1: "Each `J_{a,s}` is bounded by first
arrival. Its expectation given the live prefix at `a` is at most `C D(v_a)` by summing oriented
simple cycles with a prescribed first `s` steps along the backbone. … Since `Σ_a D(v_a)` is a
cost …"), in the ordered-moment form of OM-LIST. No `may_assume` hypotheses. -/
theorem n1_jcond_proof {d : ℕ} (hd : 2 ≤ d) : N1JCStmt d := by
  intro η hη
  obtain ⟨B, hB⟩ := green_square_sum d hd
  obtain ⟨CD, hCD⟩ := green_cycle_bound hd
  set C := max CD 0 with hCdef
  have hC0 : 0 ≤ C := le_max_right _ _
  set q := Real.exp (-η) with hqdef
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hq1' : 0 < 1 - q := by linarith
  have hqn : ‖q‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hq0]; exact hq1
  refine ⟨Real.sqrt B * (q / (1 - q) ^ 2) + 2 * C * (1 - q)⁻¹, ?_, ?_⟩
  · have : 0 ≤ q / (1 - q) ^ 2 := div_nonneg hq0 (sq_nonneg _)
    have : 0 ≤ (1 - q)⁻¹ := (inv_pos.2 hq1').le
    positivity
  intro V _ _ G _ hdeg a τ hτ
  have hd1 : 1 ≤ d := by omega
  have hexp : ∀ s : ℕ, Real.exp (-η * s) = q ^ s := by
    intro s
    rw [hqdef, ← Real.exp_nat_mul]; ring_nf
  set J : List V → ℕ → ℝ := fun l s => Jalt G d l.reverse (l.length - 1 - s) s with hJdef
  have hswap : ∑ l ∈ sufCls G a τ, liveWt d l * (∑ s ∈ Icc 1 (Fintype.card V),
        Real.exp (-η * s) * Jalt G d l.reverse (l.length - 1 - s) s) =
      ∑ s ∈ Icc 1 (Fintype.card V), q ^ s * ∑ l ∈ sufCls G a τ, liveWt d l * J l s := by
    simp_rw [Finset.mul_sum, hexp]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun l _ => by
      simp only [hJdef]; ring
  rw [hswap]
  have hper : ∀ s ∈ Icc 1 (Fintype.card V),
      q ^ s * ∑ l ∈ sufCls G a τ, liveWt d l * J l s ≤
        (Real.sqrt B * (s * q ^ s) + 2 * C * q ^ s) * liveWt d τ := by
    intro s hs
    have hs1 : 1 ≤ s := (Finset.mem_Icc.1 hs).1
    have h := per_len_le (C := C) hd1 hdeg (hB V G hdeg)
      (fun x => (hCD V G hdeg x).trans (le_max_left CD 0)) a hτ hs1
    calc q ^ s * ∑ l ∈ sufCls G a τ, liveWt d l * J l s
        ≤ q ^ s * ((s * Real.sqrt B + 2 * C) * liveWt d τ) :=
          mul_le_mul_of_nonneg_left h (pow_nonneg hq0 s)
      _ = (Real.sqrt B * (s * q ^ s) + 2 * C * q ^ s) * liveWt d τ := by ring
  refine (Finset.sum_le_sum hper).trans ?_
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (liveWt_nonneg d τ)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h1 : ∑ s ∈ Icc 1 (Fintype.card V), (s : ℝ) * q ^ s ≤ q / (1 - q) ^ 2 :=
    sum_le_hasSum _ (fun s _ => mul_nonneg (Nat.cast_nonneg s) (pow_nonneg hq0 s))
      (hasSum_coe_mul_geometric_of_norm_lt_one hqn)
  have h2 : ∑ s ∈ Icc 1 (Fintype.card V), q ^ s ≤ (1 - q)⁻¹ :=
    sum_le_hasSum _ (fun s _ => pow_nonneg hq0 s) (hasSum_geometric_of_lt_one hq0 hq1)
  have := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg B)
  have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * C by linarith)
  linarith

end SCPathCount
end CritFPTAS
