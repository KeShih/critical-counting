import CriticalCounting.Walks.Prop31.Concrete8.L81

/-!
# Concrete8/Masses: the exceptional masses of (eq:join) for the concrete good-word predicates

Lane L15. Blueprint B3 S8.29 (proof of (eq:join)):

> (i) Bad prefixes: `‖U_p‖ ≤ 2A_0 e^{CL²}` (I-Lift(d)), raw mass of bad prefixes
> `≤ (n+1)Ce^{-10L⁴}` (I-51(b)): contribution `≤ δ‖u‖²`. … (iii) … For a bad `ω`: inner sum
> `≤ (n+1)C_I‖u‖²`. Masses: `Σ_{ω∈SP(x,y)} d^{-|ω|} = G(x,y)`; bad `ω` (I-51(b), I-52, all first
> edges allowed): `≤ (n+1)Ce^{-L⁴}`.

L9's `Join.join_bound` / `join_bound_paper` consume these masses as the hypotheses `hbadP`
(prefixes of the tree of a start failing `GoodI`) and `hbadW` (joined simple words `x → y`
failing `GoodW`). Here they are proved for this lane's predicates `GoodIC` (`b_{S_*}(N_all) ≤ S`)
and `GoodWC` (L3's Lemma 5.2 partition and `b_{S_*}(N_all) ≤ S`), from L3's raw-mass bounds.

## Statements
* **`badP_le`**: `Σ_{p ∈ tree, ¬GoodIC} d^{-|p|} ≤ |V| e^{-c₀L⁴}` (L9 `sum_tree_filter_le_SA` +
  L3 `pathBound_words` on `S_*`).
* **`badW_le`**: `Σ_{ω ∈ SP(x,y), ¬GoodWC ω⃖} d^{-|ω|} ≤ (d+1)/d · |V| · 2e^{-c₀L⁴}` (L9
  `sum_pathsIn_filter_le_rawMass` + L3 `partition_raw`, `pathBound_raw`, with
  `G_{S_*} ≤ G`).

## Deviations
The paper's `(n+1)` is `|V|` (lengths `< |V|`); the bad-word bound carries the factor `(d+1)/d`
of the loose start and `2` for the two exceptional events. The partition is taken with L3's window
`b₀(L) = ⌈2L⌉` and L3's explicit piece count `K₀(ε₀) = 1 + partCoeff·Ppart·L⁴·ε₀⁻³`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalCounting.Walks.Prop31.Concrete8

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Scale
open CriticalCounting.HardCore.Walk CriticalCounting.HardCore.Geometry

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ}

lemma nbW_reverse (l : List V) (z : V) : Geom.nbW G l.reverse z = Geom.nbW G l z := by
  unfold Geom.nbW; rw [List.countP_reverse]

lemma nbW_dropLast_le (l : List V) (z : V) : Geom.nbW G l.dropLast z ≤ Geom.nbW G l z := by
  unfold Geom.nbW
  exact_mod_cast (List.dropLast_sublist l).countP_le

/-- `¬ b_S(A) ≤ c` gives a vertex of `S` with `(𝒢_S A)(y) > c`. -/
lemma exists_of_not_accLe {S : Finset V} {A : V → ℝ} {c : ℝ} (h : ¬ AccLe G d S A c) :
    ∃ y ∈ S, c < ∑ z, gr G d S y z * A z := by
  unfold AccLe at h
  push Not at h
  exact h

/-- **Bad prefixes** (B3 S8.29 (i), I-51(b)): the tree words of the directed start `⟨S₀, x, ι⟩`
(predecessor `q ∉ S₀`) whose list costs more than `S` have mass `≤ |V| e^{-c₀L⁴}`. -/
theorem badP_le (hd : 2 ≤ d) (P : PortNumbering G d) (hinj : PortInj P) {S₀ Sst : Finset V}
    {x q : V} {ι : Fin (d + 1)} (hq : P.nbr x ι = some q) (hqS : q ∉ S₀) (hS₀ : S₀ ⊆ Sst)
    (hx : x ∈ Sst) {Sp L c₀ : ℝ}
    (hthr : Geom.pathConst d * (c₀ + 2) * L ^ 5 + Geom.cmax d ≤ Sp)
    (hL : 2 + Real.log ((Fintype.card V : ℝ) + 2) ≤ L) (hc₀ : 0 ≤ c₀) :
    ∑ p ∈ (Join.tree P ⟨S₀, x, ι⟩).filter
        (fun p => ¬ GoodIC G d Sst Sp (Join.vlist P ⟨S₀, x, ι⟩ p.1 p.2).reverse),
        ((d : ℝ) ^ p.1)⁻¹ ≤ Fintype.card V * Real.exp (-(c₀ * L ^ 4)) := by
  have hdeg := degree_le_of_portNumbering P
  have h1 := Join.sum_tree_filter_le_SA (P := P) hq hqS
    (fun l : List V => ¬ GoodIC G d Sst Sp l.reverse)
  refine h1.trans ?_
  calc ∑ t ∈ range (Fintype.card V), ((d : ℝ) ^ t)⁻¹ *
        ((univ.filter fun w : Fin t → Fin d => Geom.SimpleAlive P x ι q S₀ t w ∧
          ¬ GoodIC G d Sst Sp (Geom.nomPath P x ι q t w).dropLast.reverse).card : ℝ)
      ≤ ∑ _t ∈ range (Fintype.card V), Real.exp (-(c₀ * L ^ 4)) := by
        refine sum_le_sum fun t _ => ?_
        refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
          (Geom.pathBound_words (P := P) hd hdeg hinj hq hx hL hc₀ t)
        refine Nat.cast_le.mpr (card_le_card fun w hw => ?_)
        obtain ⟨-, hSA, hbad⟩ := mem_filter.mp hw
        refine mem_filter.mpr ⟨mem_univ _, simpleAlive_mono P hS₀ hSA, ?_⟩
        obtain ⟨y, hy, hlt⟩ := exists_of_not_accLe hbad
        refine ⟨y, hy, lt_of_le_of_lt hthr (lt_of_lt_of_le hlt (sum_le_sum fun z _ => ?_))⟩
        refine mul_le_mul_of_nonneg_left ?_ (gr_nonneg G d Sst y z)
        rw [nbW_reverse]
        exact nbW_dropLast_le _ z
    _ = Fintype.card V * Real.exp (-(c₀ * L ^ 4)) := by
        rw [sum_const, card_range, nsmul_eq_mul]

/-- Two-event union bound for raw masses. -/
lemma rawMass_or_le (hd : 1 ≤ d) (q : List V) (t : ℕ) {A B C : List V → Prop}
    [DecidablePred A] [DecidablePred B] [DecidablePred C] (h : ∀ l, A l → B l ∨ C l) :
    Geom.rawMass G d q t A ≤ Geom.rawMass G d q t B + Geom.rawMass G d q t C := by
  unfold Geom.rawMass
  rw [← sum_add_distrib]
  refine sum_le_sum fun l _ => ?_
  have hw := runW_nonneg (V := V) hd q l
  by_cases ha : A l
  · rw [if_pos ha]
    rcases h l ha with hb | hc
    · rw [if_pos hb]; split_ifs <;> linarith
    · rw [if_pos hc]; split_ifs <;> linarith
  · rw [if_neg ha]; split_ifs <;> linarith

/-- **Bad joined words** (B3 S8.29 (iii), I-51(b), I-52, all first edges allowed): simple paths
`x → y` whose reversal fails the partition or has list cost `> S` have weighted mass
`≤ (d+1)/d · |V| · 2e^{-c₀L⁴}`. -/
theorem badW_le (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {Sst : Finset V} (x y : V)
    {Sp L c₀ ε0 : ℝ} (hε0 : 0 < ε0) (hε1 : ε0 ≤ 1)
    (hthr : Geom.pathConst d * (c₀ + 2) * L ^ 5 ≤ Sp)
    (hL : 2 + Real.log ((Fintype.card V : ℝ) + 2) ≤ L) (hc₀ : 0 ≤ c₀) :
    ∑ ω ∈ (Join.pathsIn G univ x y).filter (fun ω => ¬ GoodWC G d Sst Sp (Geom.b0 L)
        (1 + Geom.partCoeff d * Geom.Ppart d c₀ L * L ^ 4 * (ε0⁻¹) ^ 3) ε0 ω.reverse),
        HardCore.Geometry.wt d ω ≤
      ((d : ℝ) + 1) / d * (Fintype.card V * (2 * Real.exp (-(c₀ * L ^ 4)))) := by
  have hd1 : 1 ≤ d := by omega
  have hq : [x] ∈ SP G := mem_SP.mpr ⟨by simp, List.nodup_singleton x, List.isChain_singleton x⟩
  have h1 := Join.sum_pathsIn_filter_le_rawMass (G := G) hd1 x y
    (fun l : List V => ¬ GoodWC G d Sst Sp (Geom.b0 L)
      (1 + Geom.partCoeff d * Geom.Ppart d c₀ L * L ^ 4 * (ε0⁻¹) ^ 3) ε0 l)
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  calc ∑ t ∈ range (Fintype.card V), Geom.rawMass G d [x] t (fun l => ¬ GoodWC G d Sst Sp
          (Geom.b0 L) (1 + Geom.partCoeff d * Geom.Ppart d c₀ L * L ^ 4 * (ε0⁻¹) ^ 3) ε0
          (word [x] l))
      ≤ ∑ _t ∈ range (Fintype.card V), 2 * Real.exp (-(c₀ * L ^ 4)) := by
        refine sum_le_sum fun t _ => ?_
        refine (rawMass_or_le hd1 [x] t
          (B := fun l => ¬ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
            Geom.PartitionOK G d (Geom.b0 L)
              (1 + Geom.partCoeff d * Geom.Ppart d c₀ L * L ^ 4 * (ε⁻¹) ^ 3) ε (word [x] l))
          (C := fun l => ∃ y, Geom.pathConst d * (c₀ + 2) * L ^ 5 < profile G d (word [x] l) y)
          (fun l hl => ?_)).trans
          (by linarith [Geom.partition_raw hd hdeg hq hL hc₀ t,
            Geom.pathBound_raw hd hdeg hq hL hc₀ t])
        unfold GoodWC at hl
        rw [not_and_or] at hl
        rcases hl with hp | hc
        · exact Or.inl fun hall => hp (hall ε0 hε0 hε1)
        · right
          obtain ⟨y', -, hlt⟩ := exists_of_not_accLe hc
          refine ⟨y', lt_of_le_of_lt hthr (lt_of_lt_of_le hlt ?_)⟩
          rw [Geom.profile_eq_green_nbW]
          refine sum_le_sum fun z _ => mul_le_mul_of_nonneg_right
            (Geom.green_onSet_le Sst y' z) ?_
          unfold Geom.nbW; positivity
    _ = Fintype.card V * (2 * Real.exp (-(c₀ * L ^ 4))) := by
        rw [sum_const, card_range, nsmul_eq_mul]

end CriticalCounting.Walks.Prop31.Concrete8
