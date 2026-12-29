import CritFPTAS.SCLargeDefs
import CritFPTAS.SCTransportFinal

/-!
# SC-LARGE node [L4] `lg_l4` (large.md §2, `SCLargeDefs.lean:415`)

Proves `lg_l4_proof {d : ℕ} (hd : 2 ≤ d) : LgL4Stmt d` unconditionally from root modules
(`SCTransportFinal`, `sngreenFinal`, `Walks`) and `SCLargeDefs`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCLarge

open Finset Walks SCPositive

/-! ## Elementary path-cost and exponential bounds -/

private lemma l4_thetaDy_nonneg {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (K : ℝ) (A : Finset V) :
    0 ≤ SCTransport.thetaDy G d K A :=
  tsum_nonneg fun _ => by positivity

private lemma l4_V0_nonneg {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) {h : V → ℝ} (hh : ∀ x, 0 ≤ h x) (x : V) :
    0 ≤ SCTransport.V0 G d h x := by
  unfold SCTransport.V0 SCTransport.Sop
  refine le_min zero_le_one (Finset.sum_nonneg fun l _ => mul_nonneg (by positivity)
    (Finset.sum_nonneg fun y _ => mul_nonneg (SCPos0.greenLen_nonneg G d l x y) ?_))
  have h1 := SCPos0.posE_nonneg G d y
  have h2 : (0 : ℝ) ≤ (Fintype.card V : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  linarith [hh y]

private lemma l4_one_le_pcN1a {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (P : List V) :
    1 ≤ SCPathCount.pcN1a d V G P := by
  unfold SCPathCount.pcN1a
  have h0 : 0 ≤ SCPathCount.pairLen G d P 0 / ((1 : ℝ) + (0 : ℕ)) ^ 2 :=
    div_nonneg (SCPathCount.pairLen_nonneg P 0) (by positivity)
  have hle := Finset.le_sup' (fun l : ℕ => SCPathCount.pairLen G d P l / ((1 : ℝ) + l) ^ 2)
    (Finset.mem_range.2 (Nat.succ_pos (Fintype.card V)))
  linarith

private lemma l4_pcN1a_le_zL {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (K : ℝ) {h : V → ℝ} (hh : ∀ x, 0 ≤ h x) (P : List V) :
    SCPathCount.pcN1a d V G P ≤ zL G d K h P := by
  have h1 := l4_thetaDy_nonneg G d K (SCTransport.setA G P)
  have h2 : 0 ≤ ∑ v ∈ SCTransport.setA G P, SCTransport.V0 G d h v :=
    Finset.sum_nonneg fun v _ => l4_V0_nonneg G d hh v
  unfold zL
  linarith

private lemma l4_one_le_zL {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (K : ℝ) {h : V → ℝ} (hh : ∀ x, 0 ≤ h x) (P : List V) :
    1 ≤ zL G d K h P :=
  (l4_one_le_pcN1a G d P).trans (l4_pcN1a_le_zL G d K hh P)

private lemma l4_pow_div_fact_le_exp {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    x ^ n / (n.factorial : ℝ) ≤ Real.exp x := by
  have hsum := Real.sum_le_exp_of_nonneg hx (n + 1)
  have hsingle : x ^ n / (n.factorial : ℝ) ≤
      ∑ i ∈ range (n + 1), x ^ i / (i.factorial : ℝ) :=
    Finset.single_le_sum (f := fun i => x ^ i / (i.factorial : ℝ))
      (fun i _ => div_nonneg (pow_nonneg hx i) (Nat.cast_nonneg _))
      (Finset.mem_range.2 (Nat.lt_succ_self n))
  exact hsingle.trans hsum

private lemma l4_linear_le_exp {A α : ℝ} (hA : 0 ≤ A) (hα : 0 < α) :
    ∃ k₁ : ℕ, ∀ k : ℕ, k₁ ≤ k → A * (2 : ℝ) ^ k ≤ Real.exp (α * (2 : ℝ) ^ k) := by
  refine ⟨⌈2 * A / α ^ 2⌉₊, fun k hk => ?_⟩
  have hr0 : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
  have hpow : (k : ℝ) ≤ (2 : ℝ) ^ k := by
    exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
  have hk1 : 2 * A / α ^ 2 ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hk)
  have hr : 2 * A / α ^ 2 ≤ (2 : ℝ) ^ k := hk1.trans hpow
  have hquad := l4_pow_div_fact_le_exp (mul_nonneg hα.le hr0) 2
  have hfact : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num
  rw [hfact] at hquad
  have hmul : A ≤ α ^ 2 / 2 * (2 : ℝ) ^ k := by
    have hα2 : 0 < α ^ 2 := sq_pos_of_pos hα
    rw [div_le_iff₀ hα2] at hr
    linarith
  calc A * (2 : ℝ) ^ k ≤ (α ^ 2 / 2 * (2 : ℝ) ^ k) * (2 : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right hmul hr0
    _ = (α * (2 : ℝ) ^ k) ^ 2 / 2 := by ring
    _ ≤ Real.exp (α * (2 : ℝ) ^ k) := hquad

private lemma l4_pow4_mul_exp_le {δ ω r : ℝ} (hδ : 0 < δ) (hω : ω ≤ δ / 4) (hr : 0 ≤ r) :
    r ^ 4 * Real.exp (3 * ω * r) ≤ (24 * (4 / δ) ^ 4) * Real.exp (δ * r) := by
  have hx : 0 ≤ (δ / 4) * r := by positivity
  have h4 := l4_pow_div_fact_le_exp hx 4
  have hfact : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num
  rw [hfact] at h4
  have hr4 : r ^ 4 ≤ 24 * (4 / δ) ^ 4 * Real.exp ((δ / 4) * r) := by
    have hδ0 : δ ≠ 0 := hδ.ne'
    have hpos : (0 : ℝ) < 24 * (4 / δ) ^ 4 := by positivity
    have e : r ^ 4 = 24 * (4 / δ) ^ 4 * (((δ / 4) * r) ^ 4 / 24) := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left h4 hpos.le
  have hexp : Real.exp ((δ / 4) * r) * Real.exp (3 * ω * r) ≤ Real.exp (δ * r) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith
  calc r ^ 4 * Real.exp (3 * ω * r)
      ≤ (24 * (4 / δ) ^ 4 * Real.exp ((δ / 4) * r)) * Real.exp (3 * ω * r) :=
        mul_le_mul_of_nonneg_right hr4 (Real.exp_pos _).le
    _ = (24 * (4 / δ) ^ 4) * (Real.exp ((δ / 4) * r) * Real.exp (3 * ω * r)) := by ring
    _ ≤ (24 * (4 / δ) ^ 4) * Real.exp (δ * r) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)

/-! ## Green functions, `leafL`, and reversal -/

section greenLeaf

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma l4_greenLen_eq_pl (d l : ℕ) (x y : V) :
    greenLen G d l x y = ∑ π ∈ (pl G x y).filter (fun π => π.length = l + 1), wd d π := by
  have e1 : greenLen G d l x y =
      ∑ p : G.Path x y, (fun n : ℕ => if n = l then ((d : ℝ)⁻¹) ^ n else 0) p.1.length := by
    unfold greenLen
    rw [Finset.sum_filter]
  rw [e1, sum_path_eq_sum_live G (fun n => if n = l then ((d : ℝ)⁻¹) ^ n else 0) x y]
  change ∑ π ∈ pl G x y, (if π.length - 1 = l then ((d : ℝ)⁻¹) ^ (π.length - 1) else 0) = _
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun π hπ => ?_
  have hne : π ≠ [] := ne_nil_of_head (mem_pl.1 hπ).1
  have hpos : 1 ≤ π.length := List.length_pos_iff.2 hne
  by_cases h : π.length - 1 = l
  · have h2 : π.length = l + 1 := by omega
    rw [if_pos h, if_pos h2]
    rfl
  · have h2 : ¬ π.length = l + 1 := by omega
    rw [if_neg h, if_neg h2]

private lemma l4_rowsum_greenLen {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (l : ℕ) (x : V) : ∑ y, greenLen G d l x y ≤ ((d : ℝ) + 1) / d := by
  simp_rw [SCTransport.vb_greenLen_symm G d l x _]
  exact SCTransport.sl1_colSum G hd hdeg l x

private lemma l4_leafL_nonneg {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (R : LgRows ι V) (sD : ℕ → ℕ) (i : ι) (y : V) : 0 ≤ leafL G d R sD i y := by
  unfold leafL; split_ifs <;> positivity

private lemma l4_leafL_le_pow {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (R : LgRows ι V) (sD : ℕ → ℕ) {i : ι} {k : ℕ} (hk : R.sc i = k) (y : V) :
    leafL G d R sD i y ≤ ((d : ℝ)⁻¹) ^ (sD k) := by
  unfold leafL
  rw [hk]
  split_ifs
  · exact le_rfl
  · positivity

private lemma l4_leafL_le_greenLen {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (R : LgRows ι V) (sD : ℕ → ℕ) {i : ι} {k : ℕ} (hk : R.sc i = k) (y : V) :
    leafL G d R sD i y ≤ greenLen G d (sD k) (R.hd i) y := by
  unfold leafL
  rw [hk]
  split_ifs with hy
  · unfold fwdLeaves at hy
    obtain ⟨γ, hγ, hlast⟩ := Finset.mem_image.1 hy
    unfold fwdPaths at hγ
    obtain ⟨hpf, hlen, h1⟩ := Finset.mem_filter.1 hγ
    obtain ⟨hhd, hnd, hch⟩ := mem_pfrom.1 hpf
    have hne : γ ≠ [] := ne_nil_of_head hhd
    have hlast' : γ.getLast? = some y := (getLastD_eq_iff hne).1 hlast
    match γ, hhd, hnd, hch, hlen, h1, hlast' with
    | a :: z :: rest, hhd, hnd, hch, hlen, h1, hlast' =>
      simp only [List.head?_cons, Option.some.injEq] at hhd
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h1
      subst hhd
      subst h1
      have hmem : R.hd i :: rest ∈ (pl G (R.hd i) y).filter (fun π => π.length = sD k + 1) := by
        rw [Finset.mem_filter, mem_pl]
        refine ⟨⟨rfl, ?_, (List.nodup_cons.1 hnd).2, (List.isChain_cons_cons.1 hch).2⟩, ?_⟩
        · rwa [List.getLast?_cons_cons] at hlast'
        · simp only [List.length_cons] at hlen ⊢; omega
      rw [l4_greenLen_eq_pl]
      have hwd : wd d (R.hd i :: rest) = ((d : ℝ)⁻¹) ^ (sD k) := by
        unfold wd; simp only [List.length_cons] at hlen ⊢; congr 1; omega
      rw [← hwd]
      exact Finset.single_le_sum (fun π _ => wd_nonneg d π) hmem
    | [_], _, _, _, hlen, _, _ => simp at hlen
    | [], _, _, _, hlen, _, _ => simp at hlen
  · exact SCPos0.greenLen_nonneg G d (sD k) (R.hd i) y

/-- Unweighted column sum of `leafL` at scale `k` by reversal of forward paths. -/
private lemma l4_unweighted_col_le {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {ι : Type} [Fintype ι] [DecidableEq ι] (R : LgRows ι V) (sD : ℕ → ℕ)
    {m : ℕ} (hMult : LgMult m R) (k : ℕ) (y : V) :
    ∑ i ∈ univ.filter (fun i => R.sc i = k ∧ 0 < R.wt i), leafL G d R sD i y ≤
      (m : ℝ) * ((d : ℝ) + 1) := by
  set Ipos := univ.filter (fun i => R.sc i = k ∧ 0 < R.wt i) with hIpos
  set s := sD k with hs
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  -- Group rows by their dart `(R.tl i, R.hd i)`.
  have hgroup : ∑ i ∈ Ipos, leafL G d R sD i y =
      ∑ az : V × V, ∑ i ∈ Ipos.filter (fun i => (R.tl i, R.hd i) = az), leafL G d R sD i y := by
    rw [Finset.sum_fiberwise Ipos (fun i => (R.tl i, R.hd i))]
  have hdart : ∀ az : V × V,
      ∑ i ∈ Ipos.filter (fun i => (R.tl i, R.hd i) = az), leafL G d R sD i y ≤
        (m : ℝ) * (if y ∈ fwdLeaves G az.1 az.2 s then ((d : ℝ)⁻¹) ^ s else 0) := by
    intro ⟨a, z⟩
    have hconst : ∀ i ∈ Ipos.filter (fun i => (R.tl i, R.hd i) = (a, z)),
        leafL G d R sD i y = (if y ∈ fwdLeaves G a z s then ((d : ℝ)⁻¹) ^ s else 0) := by
      intro i hi
      obtain ⟨hi1, hi2⟩ := Finset.mem_filter.1 hi
      obtain ⟨hsk, _⟩ := (Finset.mem_filter.1 hi1).2
      obtain ⟨htl, hhd⟩ := Prod.mk.inj hi2
      unfold leafL
      rw [hsk, htl, hhd]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by split_ifs <;> positivity)
    have hsub : Ipos.filter (fun i => (R.tl i, R.hd i) = (a, z)) ⊆
        univ.filter (fun i => R.sc i = k ∧ R.tl i = a ∧ R.hd i = z ∧ 0 < R.wt i) := by
      intro i hi
      obtain ⟨hi1, hi2⟩ := Finset.mem_filter.1 hi
      obtain ⟨hsk, hwt⟩ := (Finset.mem_filter.1 hi1).2
      obtain ⟨htl, hhd⟩ := Prod.mk.inj hi2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hsk, htl, hhd, hwt⟩
    exact_mod_cast (Finset.card_le_card hsub).trans (hMult k a z)
  set Fdarts : Finset (V × V) := univ.filter (fun az : V × V => y ∈ fwdLeaves G az.1 az.2 s)
  have h1 : ∑ i ∈ Ipos, leafL G d R sD i y ≤ (m : ℝ) * ∑ _az ∈ Fdarts, ((d : ℝ)⁻¹) ^ s := by
    rw [hgroup]
    calc ∑ az : V × V, ∑ i ∈ Ipos.filter (fun i => (R.tl i, R.hd i) = az), leafL G d R sD i y
        ≤ ∑ az : V × V, (m : ℝ) * (if y ∈ fwdLeaves G az.1 az.2 s then ((d : ℝ)⁻¹) ^ s else 0) :=
          Finset.sum_le_sum fun az _ => hdart az
      _ = (m : ℝ) * ∑ az : V × V,
            (if y ∈ fwdLeaves G az.1 az.2 s then ((d : ℝ)⁻¹) ^ s else 0) := by
          rw [Finset.mul_sum]
      _ = (m : ℝ) * ∑ _az ∈ Fdarts, ((d : ℝ)⁻¹) ^ s := by
          rw [Finset.sum_filter]
  -- Inject `Fdarts` into reversed simple paths from `y` of length `s + 2`.
  have hex : ∀ az : V × V, y ∈ fwdLeaves G az.1 az.2 s →
      ∃ γ ∈ fwdPaths G az.1 az.2 s, γ.getLastD az.1 = y := fun az h => Finset.mem_image.1 h
  let revMap : V × V → List V := fun az =>
    if h : y ∈ fwdLeaves G az.1 az.2 s then (Classical.choose (hex az h)).reverse else []
  set Prev : Finset (List V) := (pfrom G y).filter (fun π => π.length = s + 2)
  have hmaps : ∀ az ∈ Fdarts, revMap az ∈ Prev := by
    intro az haz
    have hmem : y ∈ fwdLeaves G az.1 az.2 s := (Finset.mem_filter.1 haz).2
    have hspec := Classical.choose_spec (hex az hmem)
    set γ := Classical.choose (hex az hmem)
    obtain ⟨hpf, hlen, _⟩ := Finset.mem_filter.1 hspec.1
    obtain ⟨hhd, hnd, hch⟩ := mem_pfrom.1 hpf
    have hlast : γ.getLast? = some y := (getLastD_eq_iff (ne_nil_of_head hhd)).1 hspec.2
    simp only [revMap, dif_pos hmem, Prev, Finset.mem_filter, mem_pfrom]
    refine ⟨⟨?_, List.nodup_reverse.2 hnd,
      List.isChain_reverse.2 (hch.imp fun _ _ hab => hab.symm)⟩, ?_⟩
    · rw [List.head?_reverse]; exact hlast
    · rw [List.length_reverse]; exact hlen
  have hinj : Set.InjOn revMap (Fdarts : Set (V × V)) := by
    intro az₁ h₁ az₂ h₂ heq
    have hm₁ : y ∈ fwdLeaves G az₁.1 az₁.2 s := (Finset.mem_filter.1 h₁).2
    have hm₂ : y ∈ fwdLeaves G az₂.1 az₂.2 s := (Finset.mem_filter.1 h₂).2
    simp only [revMap, dif_pos hm₁, dif_pos hm₂] at heq
    have hγeq : Classical.choose (hex az₁ hm₁) = Classical.choose (hex az₂ hm₂) :=
      List.reverse_injective heq
    have hs₁ := (Finset.mem_filter.1 (Classical.choose_spec (hex az₁ hm₁)).1)
    have hs₂ := (Finset.mem_filter.1 (Classical.choose_spec (hex az₂ hm₂)).1)
    have hhd₁ := (mem_pfrom.1 hs₁.1).1
    have hhd₂ := (mem_pfrom.1 hs₂.1).1
    rw [hγeq] at hhd₁
    have ha : az₁.1 = az₂.1 := Option.some.inj (hhd₁.symm.trans hhd₂)
    have hz₁ := hs₁.2.2
    have hz₂ := hs₂.2.2
    rw [hγeq] at hz₁
    have hz : az₁.2 = az₂.2 := Option.some.inj (hz₁.symm.trans hz₂)
    exact Prod.ext ha hz
  have hcard : Fdarts.card ≤ Prev.card := Finset.card_le_card_of_injOn revMap hmaps hinj
  have h2 : ∑ _az ∈ Fdarts, ((d : ℝ)⁻¹) ^ s ≤ (d : ℝ) + 1 := by
    have hsum1 : ∑ _az ∈ Fdarts, ((d : ℝ)⁻¹) ^ s ≤ ∑ _π ∈ Prev, ((d : ℝ)⁻¹) ^ s := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    have hsum2 : ∑ _π ∈ Prev, ((d : ℝ)⁻¹) ^ s = (d : ℝ) * ∑ π ∈ Prev, wd d π := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun π hπ => ?_
      have hlen : π.length = s + 2 := (Finset.mem_filter.1 hπ).2
      unfold wd
      rw [hlen, show s + 2 - 1 = s + 1 by omega, pow_succ]
      field_simp [hd0.ne']
    have hsum3 : ∑ π ∈ Prev, wd d π = ∑ a, greenLen G d (s + 1) y a := by
      simp only [Prev, Finset.sum_filter]
      rw [sum_pfrom (G := G) y]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [l4_greenLen_eq_pl, Finset.sum_filter]
    have hsum4 : ∑ a, greenLen G d (s + 1) y a ≤ ((d : ℝ) + 1) / d :=
      l4_rowsum_greenLen G (by omega) hdeg (s + 1) y
    calc ∑ _az ∈ Fdarts, ((d : ℝ)⁻¹) ^ s ≤ (d : ℝ) * ∑ a, greenLen G d (s + 1) y a := by
          rw [← hsum3, ← hsum2]; exact hsum1
      _ ≤ (d : ℝ) * (((d : ℝ) + 1) / d) := mul_le_mul_of_nonneg_left hsum4 hd0.le
      _ = (d : ℝ) + 1 := by field_simp [hd0.ne']
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg m))

private lemma l4_card_Iset_le_Dset {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {ι : Type} [Fintype ι] [DecidableEq ι] (R : LgRows ι V) (sD : ℕ → ℕ)
    {m : ℕ} (hMult : LgMult m R) (ω : ℝ) (k : ℕ) :
    ((univ.filter (fun i => i ∈ Iset G d ω R sD ∧ R.sc i = k ∧ 0 < R.wt i)).card : ℝ) ≤
      (m : ℝ) * ((d : ℝ) + 1) * Real.exp (ω * (2 : ℝ) ^ k) *
        ((Dset G d ω R sD k).card : ℝ) := by
  set Isub := univ.filter (fun i => i ∈ Iset G d ω R sD ∧ R.sc i = k ∧ 0 < R.wt i)
  set Ipos := univ.filter (fun i => R.sc i = k ∧ 0 < R.wt i)
  set D := Dset G d ω R sD k
  have hexp_pos : 0 < Real.exp (-(ω * (2 : ℝ) ^ k)) := Real.exp_pos _
  have h1 : Real.exp (-(ω * (2 : ℝ) ^ k)) * (Isub.card : ℝ) ≤
      ∑ i ∈ Isub, ∑ y ∈ D, leafL G d R sD i y := by
    rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun i hi => ?_
    obtain ⟨hiI, hsk, _⟩ := (Finset.mem_filter.1 hi).2
    have hlt := (Finset.mem_filter.1 hiI).2
    rw [hsk] at hlt
    exact hlt.le
  have h2 : ∑ i ∈ Isub, ∑ y ∈ D, leafL G d R sD i y ≤
      ∑ y ∈ D, ∑ i ∈ Ipos, leafL G d R sD i y := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum_of_subset_of_nonneg ?_
      fun i _ _ => l4_leafL_nonneg G R sD i y
    intro i hi
    obtain ⟨_, hsk, hwt⟩ := (Finset.mem_filter.1 hi).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hsk, hwt⟩
  have h3 : ∑ y ∈ D, ∑ i ∈ Ipos, leafL G d R sD i y ≤
      (m : ℝ) * ((d : ℝ) + 1) * (D.card : ℝ) := by
    calc ∑ y ∈ D, ∑ i ∈ Ipos, leafL G d R sD i y
        ≤ ∑ _y ∈ D, ((m : ℝ) * ((d : ℝ) + 1)) :=
          Finset.sum_le_sum fun y _ => l4_unweighted_col_le G hd hdeg R sD hMult k y
      _ = (m : ℝ) * ((d : ℝ) + 1) * (D.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have htot : Real.exp (-(ω * (2 : ℝ) ^ k)) * (Isub.card : ℝ) ≤
      (m : ℝ) * ((d : ℝ) + 1) * (D.card : ℝ) := h1.trans (h2.trans h3)
  have hmul := mul_le_mul_of_nonneg_left htot (Real.exp_pos (ω * (2 : ℝ) ^ k)).le
  have hcancel : Real.exp (ω * (2 : ℝ) ^ k) * (Real.exp (-(ω * (2 : ℝ) ^ k)) * (Isub.card : ℝ)) =
      (Isub.card : ℝ) := by
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  rw [hcancel] at hmul
  calc (Isub.card : ℝ)
      ≤ Real.exp (ω * (2 : ℝ) ^ k) * ((m : ℝ) * ((d : ℝ) + 1) * (D.card : ℝ)) := hmul
    _ = (m : ℝ) * ((d : ℝ) + 1) * Real.exp (ω * (2 : ℝ) ^ k) * (D.card : ℝ) := by ring

end greenLeaf

/-! ## Backbone owners and far-pair reduction to (N1a) -/

section owners

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma l4_exists_label_of_mem_setA (P : List V) {x : V} (hx : x ∈ SCTransport.setA G P) :
    ∃ a ∈ SCPathCount.labels G P, SCPathCount.img P a = some x := by
  by_cases hxP : x ∈ P.toFinset
  · have hxmem : x ∈ P := List.mem_toFinset.1 hxP
    obtain ⟨t, ht, hPt⟩ := List.mem_iff_getElem.1 hxmem
    refine ⟨(t, none), Finset.mem_union_left _ ?_, ?_⟩
    · exact Finset.mem_image.2 ⟨t, Finset.mem_range.2 ht, rfl⟩
    · unfold SCPathCount.img; simp [List.getElem?_eq_getElem ht, hPt]
  · unfold SCTransport.setA at hx
    rcases Finset.mem_union.1 hx with hx1 | hx2
    · exact absurd hx1 hxP
    · obtain ⟨u, huP, hxu⟩ := Finset.mem_biUnion.1 hx2
      have hadj : G.Adj u x := (SimpleGraph.mem_neighborFinset G u x).1 hxu
      obtain ⟨t, ht, hPt⟩ := List.mem_iff_getElem.1 (List.mem_toFinset.1 huP)
      have hnot : ¬ Walks.IsPathNbr P t x := by
        rintro (⟨_, hprev⟩ | hnext)
        · exact hxP (List.mem_toFinset.2 (List.mem_of_getElem? hprev))
        · exact hxP (List.mem_toFinset.2 (List.mem_of_getElem? hnext))
      refine ⟨(t, some x), Finset.mem_union_right _ ?_, rfl⟩
      unfold SCPathCount.leafLabels
      refine Finset.mem_image.2 ⟨(t, x), Finset.mem_filter.2 ⟨Finset.mem_product.2
        ⟨Finset.mem_range.2 ht, Finset.mem_univ x⟩, ⟨u, ?_, hadj⟩, hnot⟩, rfl⟩
      rw [List.getElem?_eq_getElem ht, hPt]

private lemma l4_label_fst_lt (P : List V) {a : SCPathCount.Label V}
    (ha : a ∈ SCPathCount.labels G P) : a.1 < P.length := by
  unfold SCPathCount.labels at ha
  rcases Finset.mem_union.1 ha with hc | hl
  · unfold SCPathCount.coreLabels at hc
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hc
    exact Finset.mem_range.1 ht
  · unfold SCPathCount.leafLabels at hl
    obtain ⟨⟨t, y⟩, hty, rfl⟩ := Finset.mem_image.1 hl
    exact Finset.mem_range.1 (Finset.mem_product.1 (Finset.mem_filter.1 hty).1).1

private lemma l4_seg_length (P : List V) {i j : ℕ} (hi : i < P.length) (hj : j < P.length) :
    (SCPathCount.seg P i j).length = Int.natAbs ((i : ℤ) - j) + 1 := by
  unfold SCPathCount.seg
  split_ifs with h
  · rw [List.length_take, List.length_drop, min_eq_left (by omega)]
    omega
  · rw [List.length_reverse, List.length_take, List.length_drop, min_eq_left (by omega)]
    omega

private lemma l4_natRoute_length_ge (P : List V) {a b : SCPathCount.Label V}
    (ha : a ∈ SCPathCount.labels G P) (hb : b ∈ SCPathCount.labels G P) :
    Int.natAbs ((a.1 : ℤ) - b.1) + 1 ≤ (SCPathCount.natRoute P a b).length := by
  unfold SCPathCount.natRoute
  rw [List.length_append, List.length_append,
    l4_seg_length P (l4_label_fst_lt G P ha) (l4_label_fst_lt G P hb)]
  omega

private lemma l4_greenLen_eq_Tlen (d : ℕ) (P : List V) {a b : SCPathCount.Label V} {x₁ x₂ : V}
    (ha : a ∈ SCPathCount.labels G P) (hb : b ∈ SCPathCount.labels G P)
    (hx₁ : SCPathCount.img P a = some x₁) (hx₂ : SCPathCount.img P b = some x₂)
    {l : ℕ} (hl : l < Int.natAbs ((a.1 : ℤ) - b.1)) :
    greenLen G d l x₁ x₂ = SCPathCount.Tlen G d P a b l := by
  rw [l4_greenLen_eq_pl]
  unfold SCPathCount.Tlen
  rw [hx₁, hx₂]
  congr 1
  ext π
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hπ, hlen⟩
    refine ⟨hπ, hlen, ?_⟩
    intro heq
    have hge := l4_natRoute_length_ge G P ha hb
    rw [← heq, hlen] at hge
    omega
  · rintro ⟨hπ, hlen, _⟩
    exact ⟨hπ, hlen⟩

private lemma l4_owner_fiber_card_le {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d + 1) (P : List V)
    (owner : V → SCPathCount.Label V)
    (hown : ∀ x ∈ SCTransport.setA G P,
      owner x ∈ SCPathCount.labels G P ∧ SCPathCount.img P (owner x) = some x)
    (t : ℕ) :
    ((SCTransport.setA G P).filter (fun x => (owner x).1 = t)).card ≤ d + 2 := by
  by_cases ht : t < P.length
  · set u := P[t]
    have hsub : (SCTransport.setA G P).filter (fun x => (owner x).1 = t) ⊆
        insert u (G.neighborFinset u) := by
      intro x hx
      obtain ⟨hxA, hxt⟩ := Finset.mem_filter.1 hx
      obtain ⟨hmem, himg⟩ := hown x hxA
      rcases Finset.mem_union.1 hmem with hc | hl
      · unfold SCPathCount.coreLabels at hc
        obtain ⟨i, _, hi⟩ := Finset.mem_image.1 hc
        rw [← hi] at himg hxt
        simp only at hxt
        subst hxt
        unfold SCPathCount.img at himg
        simp only [List.getElem?_eq_getElem ht, Option.some.injEq] at himg
        exact Finset.mem_insert.2 (Or.inl himg.symm)
      · unfold SCPathCount.leafLabels at hl
        obtain ⟨⟨i, y⟩, hiy, hiy_eq⟩ := Finset.mem_image.1 hl
        rw [← hiy_eq] at himg hxt
        simp only at hxt
        subst hxt
        unfold SCPathCount.img at himg
        simp only [Option.some.injEq] at himg
        subst himg
        obtain ⟨u', hu', hadj⟩ := (Finset.mem_filter.1 hiy).2.1
        rw [List.getElem?_eq_getElem ht, Option.some.injEq] at hu'
        subst hu'
        exact Finset.mem_insert.2 (Or.inr ((SimpleGraph.mem_neighborFinset G u y).2 hadj))
    have h1 := Finset.card_le_card hsub
    have h2 : (insert u (G.neighborFinset u)).card ≤ (G.neighborFinset u).card + 1 :=
      Finset.card_insert_le _ _
    have h3 : (G.neighborFinset u).card = G.degree u := SimpleGraph.card_neighborFinset_eq_degree G u
    have h4 := hdeg u
    omega
  · have hemp : (SCTransport.setA G P).filter (fun x => (owner x).1 = t) = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
      obtain ⟨hxA, hxt⟩ := Finset.mem_filter.1 hx
      have hlt := l4_label_fst_lt G P (hown x hxA).1
      omega
    rw [hemp, Finset.card_empty]
    omega

private lemma l4_owner_near_card_le {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d + 1) (P : List V)
    (owner : V → SCPathCount.Label V)
    (hown : ∀ x ∈ SCTransport.setA G P,
      owner x ∈ SCPathCount.labels G P ∧ SCPathCount.img P (owner x) = some x)
    (x₁ : V) (L : ℕ) :
    ((SCTransport.setA G P).filter
      (fun x₂ => Int.natAbs (((owner x₁).1 : ℤ) - (owner x₂).1) ≤ L)).card ≤
      (2 * L + 1) * (d + 2) := by
  set t₁ := (owner x₁).1
  have hsub : (SCTransport.setA G P).filter
      (fun x₂ => Int.natAbs ((t₁ : ℤ) - (owner x₂).1) ≤ L) ⊆
      (Icc (t₁ - L) (t₁ + L)).biUnion
        (fun t => (SCTransport.setA G P).filter (fun x₂ => (owner x₂).1 = t)) := by
    intro x₂ hx₂
    obtain ⟨hx₂A, hdist⟩ := Finset.mem_filter.1 hx₂
    refine Finset.mem_biUnion.2 ⟨(owner x₂).1, Finset.mem_Icc.2 ⟨by omega, by omega⟩,
      Finset.mem_filter.2 ⟨hx₂A, rfl⟩⟩
  have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h2 : ∑ t ∈ Icc (t₁ - L) (t₁ + L),
      ((SCTransport.setA G P).filter (fun x₂ => (owner x₂).1 = t)).card ≤
      ∑ _t ∈ Icc (t₁ - L) (t₁ + L), (d + 2) :=
    Finset.sum_le_sum fun t _ => l4_owner_fiber_card_le G hdeg P owner hown t
  have h3 : (Icc (t₁ - L) (t₁ + L)).card ≤ 2 * L + 1 := by
    rw [Nat.card_Icc]; omega
  calc ((SCTransport.setA G P).filter
        (fun x₂ => Int.natAbs ((t₁ : ℤ) - (owner x₂).1) ≤ L)).card
      ≤ ∑ _t ∈ Icc (t₁ - L) (t₁ + L), (d + 2) := h1.trans h2
    _ = (Icc (t₁ - L) (t₁ + L)).card * (d + 2) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (2 * L + 1) * (d + 2) := Nat.mul_le_mul_right (d + 2) h3

/-- Sum of `greenLe L` over far pairs of `S ⊆ setA G P` is bounded by `(L+1)^3 * pcN1a`. -/
private lemma l4_far_greenLe_sum_le {d : ℕ} (hd : 2 ≤ d) (P : List V)
    (owner : V → SCPathCount.Label V)
    (hown : ∀ x ∈ SCTransport.setA G P,
      owner x ∈ SCPathCount.labels G P ∧ SCPathCount.img P (owner x) = some x)
    {S : Finset V} (hSA : S ⊆ SCTransport.setA G P) (L : ℕ) :
    ∑ p ∈ (S ×ˢ S).filter (fun p => L < Int.natAbs (((owner p.1).1 : ℤ) - (owner p.2).1)),
      SCGreen.greenLe G d L p.1 p.2 ≤ ((L : ℝ) + 1) ^ 3 * SCPathCount.pcN1a d V G P := by
  set Far := (S ×ˢ S).filter (fun p => L < Int.natAbs (((owner p.1).1 : ℤ) - (owner p.2).1))
  have hsplit : ∑ p ∈ Far, SCGreen.greenLe G d L p.1 p.2 =
      ∑ l ∈ range (L + 1), ∑ p ∈ Far, greenLen G d l p.1 p.2 := by
    simp_rw [SCTransport.SPLAux.greenLe_eq_sum_greenLen]
    rw [Finset.sum_comm]
  rw [hsplit]
  have hstep : ∀ l ∈ range (L + 1),
      ∑ p ∈ Far, greenLen G d l p.1 p.2 ≤ ((1 : ℝ) + l) ^ 2 * SCPathCount.pcN1a d V G P := by
    intro l hl
    have hlL : l ≤ L := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
    let f : V × V → SCPathCount.Label V × SCPathCount.Label V := fun p => (owner p.1, owner p.2)
    have hmaps : ∀ p ∈ Far, f p ∈ (SCPathCount.labels G P).offDiag := by
      intro p hp
      obtain ⟨hpSS, hdist⟩ := Finset.mem_filter.1 hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hpSS
      rw [Finset.mem_offDiag]
      refine ⟨(hown p.1 (hSA hp1)).1, (hown p.2 (hSA hp2)).1, ?_⟩
      intro heq
      have hfst : (owner p.1).1 = (owner p.2).1 := congrArg Prod.fst heq
      omega
    have hinj : Set.InjOn f (Far : Set (V × V)) := by
      intro p hp q hq hf
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 (Finset.mem_filter.1 hp).1
      obtain ⟨hq1, hq2⟩ := Finset.mem_product.1 (Finset.mem_filter.1 hq).1
      obtain ⟨hf1, hf2⟩ := Prod.mk.inj hf
      have e1 : some p.1 = some q.1 := by
        rw [← (hown p.1 (hSA hp1)).2, ← (hown q.1 (hSA hq1)).2, hf1]
      have e2 : some p.2 = some q.2 := by
        rw [← (hown p.2 (hSA hp2)).2, ← (hown q.2 (hSA hq2)).2, hf2]
      exact Prod.ext (Option.some.inj e1) (Option.some.inj e2)
    have hrew : ∑ p ∈ Far, greenLen G d l p.1 p.2 =
        ∑ p ∈ Far, SCPathCount.Tlen G d P (f p).1 (f p).2 l := by
      refine Finset.sum_congr rfl fun p hp => ?_
      obtain ⟨hpSS, hdist⟩ := Finset.mem_filter.1 hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hpSS
      exact l4_greenLen_eq_Tlen G d P (hown p.1 (hSA hp1)).1 (hown p.2 (hSA hp2)).1
        (hown p.1 (hSA hp1)).2 (hown p.2 (hSA hp2)).2 (by omega)
    have hpair : ∑ q ∈ (SCPathCount.labels G P).offDiag, SCPathCount.Tlen G d P q.1 q.2 l =
        SCPathCount.pairLen G d P l := by
      unfold SCPathCount.pairLen SCPathCount.pairLenOn
      have hoff : (SCPathCount.labels G P).offDiag =
          ((SCPathCount.labels G P) ×ˢ (SCPathCount.labels G P)).filter (fun q => q.1 ≠ q.2) := by
        ext q; simp [Finset.mem_offDiag, Finset.mem_product, and_assoc]
      rw [hoff, Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_filter]
      congr 1
      ext b
      simp [Finset.mem_erase, ne_comm, and_comm]
    have hle_pair : ∑ p ∈ Far, greenLen G d l p.1 p.2 ≤ SCPathCount.pairLen G d P l := by
      rw [hrew, ← hpair]
      rw [← Finset.sum_image (f := fun q : SCPathCount.Label V × SCPathCount.Label V =>
        SCPathCount.Tlen G d P q.1 q.2 l) (fun p hp q hq h => hinj hp hq h)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.2 hmaps)
        fun q _ _ => SCPathCount.Tlen_nonneg P q.1 q.2 l
    exact hle_pair.trans ((SCPathCount.n1a_path hd).2 V G P l)
  calc ∑ l ∈ range (L + 1), ∑ p ∈ Far, greenLen G d l p.1 p.2
      ≤ ∑ l ∈ range (L + 1), ((1 : ℝ) + l) ^ 2 * SCPathCount.pcN1a d V G P :=
        Finset.sum_le_sum hstep
    _ = (∑ l ∈ range (L + 1), ((1 : ℝ) + l) ^ 2) * SCPathCount.pcN1a d V G P := by
        rw [Finset.sum_mul]
    _ ≤ ((L : ℝ) + 1) ^ 3 * SCPathCount.pcN1a d V G P := by
        refine mul_le_mul_of_nonneg_right ?_ ((zero_le_one).trans (l4_one_le_pcN1a G d P))
        calc ∑ l ∈ range (L + 1), ((1 : ℝ) + l) ^ 2
            ≤ ∑ _l ∈ range (L + 1), ((L : ℝ) + 1) ^ 2 := by
              refine Finset.sum_le_sum fun l hl => ?_
              have hl' : (l : ℝ) ≤ L := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
              exact pow_le_pow_left₀ (by positivity) (by linarith) 2
          _ = ((L : ℝ) + 1) ^ 3 := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              push_cast
              ring

end owners

/-! ## Shifted leaf kernel and `|Dset|` bound -/

section dset

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private def shLeaf (d s : ℕ) (z y : V) : ℝ :=
  greenLen G d s z y + ∑ u ∈ G.neighborFinset z, greenLen G d s u y

private lemma l4_shLeaf_nonneg (d s : ℕ) (z y : V) : 0 ≤ shLeaf G d s z y :=
  add_nonneg (SCPos0.greenLen_nonneg G d s z y)
    (Finset.sum_nonneg fun u _ => SCPos0.greenLen_nonneg G d s u y)

private lemma l4_shLeaf_le {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {Bbub : ℝ} (hB : ∀ x, ∑ y, greenFn G d x y ^ 2 ≤ Bbub) (s : ℕ) (z y : V) :
    shLeaf G d s z y ≤
      (1 + ((d : ℝ) + 1) * ((d : ℝ) + Real.sqrt Bbub)) * SCGreen.greenLe G d (s + 1) z y := by
  unfold shLeaf
  have h1 : greenLen G d s z y ≤ SCGreen.greenLe G d (s + 1) z y :=
    (SCPos0.greenLen_le_greenLe G d s z y).trans (SCGreen.greenLe_mono G d (Nat.le_succ s) z y)
  have h2 : ∑ u ∈ G.neighborFinset z, greenLen G d s u y ≤
      ((d : ℝ) + 1) * ((d : ℝ) + Real.sqrt Bbub) * SCGreen.greenLe G d (s + 1) z y := by
    calc ∑ u ∈ G.neighborFinset z, greenLen G d s u y
        ≤ ∑ _u ∈ G.neighborFinset z,
            (((d : ℝ) + Real.sqrt Bbub) * SCGreen.greenLe G d (s + 1) z y) := by
          refine Finset.sum_le_sum fun u hu => ?_
          have hadj : G.Adj u z := ((SimpleGraph.mem_neighborFinset G z u).1 hu).symm
          exact (SCPos0.greenLen_le_greenLe G d s u y).trans (SCGreen.nbr_le hd hB hadj s y)
      _ = ((G.neighborFinset z).card : ℝ) *
            (((d : ℝ) + Real.sqrt Bbub) * SCGreen.greenLe G d (s + 1) z y) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((d : ℝ) + 1) * (((d : ℝ) + Real.sqrt Bbub) * SCGreen.greenLe G d (s + 1) z y) := by
          refine mul_le_mul_of_nonneg_right ?_
            (mul_nonneg (by positivity) (SCGreen.greenLe_nonneg G d (s + 1) z y))
          rw [SimpleGraph.card_neighborFinset_eq_degree]
          exact_mod_cast hdeg z
      _ = ((d : ℝ) + 1) * ((d : ℝ) + Real.sqrt Bbub) * SCGreen.greenLe G d (s + 1) z y := by ring
  linarith

/-- Core `|Dset|` bound at scale `k`, assuming the near-pair threshold holds. -/
private lemma l4_card_Dset_le {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {Bbub : ℝ} (hBbub1 : 1 ≤ Bbub) (hB : ∀ x, ∑ y, greenFn G d x y ^ 2 ≤ Bbub)
    {B : ℕ} {K C₂ c₀ ω : ℝ} (hC₂ : 0 ≤ C₂) (h W : V → ℝ) (P : List V)
    {ι : Type} [Fintype ι] [DecidableEq ι] (R : LgRows ι V) (sD : ℕ → ℕ)
    (hQ4 : LgQ4 G d K C₂ c₀ B h W (SCTransport.setA G P) R) (k : ℕ)
    (hnear :
      ((2 * (2 * (B * 2 ^ k + sD k + 1)) + 1) * (d + 2) : ℝ) *
          (2 * C₂ * ((B : ℝ) + 1)) * ((d : ℝ)⁻¹) ^ (sD k) ≤
        (1 / 2) * Real.exp (-(ω * (2 : ℝ) ^ k))) :
    ((Dset G d ω R sD k).card : ℝ) ≤
      2 * (C₂ * ((B : ℝ) + 1) * (1 + ((d : ℝ) + 1) * ((d : ℝ) + Real.sqrt Bbub)) * Bbub) ^ 2 *
        Bbub * (((B * 2 ^ k + sD k + 1 : ℕ) : ℝ) + 1) *
        (((2 * (B * 2 ^ k + sD k + 1) : ℕ) : ℝ) + 1) ^ 3 *
        Real.exp (2 * ω * (2 : ℝ) ^ k) * SCPathCount.pcN1a d V G P := by
  set A := SCTransport.setA G P
  set S := SCTransport.retSet G d K c₀ h W A k
  set r : ℕ := 2 ^ k
  set s : ℕ := sD k
  set L₁ : ℕ := B * r + s + 1
  set Lsep : ℕ := 2 * L₁
  set Mnear : ℝ := 2 * C₂ * ((B : ℝ) + 1)
  set Csh : ℝ := 1 + ((d : ℝ) + 1) * ((d : ℝ) + Real.sqrt Bbub)
  set Mker : ℝ := C₂ * ((B : ℝ) + 1) * Csh * Bbub
  have hSA : S ⊆ A := by
    intro x hx
    exact (Finset.mem_filter.1 (Finset.mem_sdiff.1 hx).1).1
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast Nat.two_pow_pos k
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.one_le_two_pow (n := k)
  have hMnear0 : 0 ≤ Mnear := by positivity
  have hCsh0 : 0 ≤ Csh := by positivity
  have hMker0 : 0 ≤ Mker := by positivity
  have hBbub0 : 0 ≤ Bbub := by linarith
  -- Choose an injective owner map `A → labels G P`.
  let owner : V → SCPathCount.Label V := fun x =>
    if hx : x ∈ A then Classical.choose (l4_exists_label_of_mem_setA G P hx) else (0, none)
  have hown : ∀ x ∈ A, owner x ∈ SCPathCount.labels G P ∧ SCPathCount.img P (owner x) = some x := by
    intro x hx
    simp only [owner, dif_pos hx]
    exact Classical.choose_spec (l4_exists_label_of_mem_setA G P hx)
  -- Per-origin weight and normalized leaf kernel.
  let Wz : V → ℝ := fun z =>
    ∑ i ∈ univ.filter (fun i => R.org i = z ∧ R.sc i = k), R.wt i
  let Lorg : V → V → ℝ := fun z y =>
    if Wz z = 0 then 0
    else (∑ i ∈ univ.filter (fun i => R.org i = z ∧ R.sc i = k),
      R.wt i * leafL G d R sD i y) / Wz z
  have hWz0 : ∀ z, 0 ≤ Wz z := fun z =>
    Finset.sum_nonneg fun i _ => (hQ4.1 i).1
  have hLorg0 : ∀ z y, 0 ≤ Lorg z y := by
    intro z y
    simp only [Lorg]
    split_ifs
    · exact le_rfl
    · exact div_nonneg (Finset.sum_nonneg fun i _ =>
        mul_nonneg (hQ4.1 i).1 (l4_leafL_nonneg G R sD i y)) (hWz0 z)
  have hWz_Lorg : ∀ z y, Wz z * Lorg z y =
      ∑ i ∈ univ.filter (fun i => R.org i = z ∧ R.sc i = k), R.wt i * leafL G d R sD i y := by
    intro z y
    simp only [Lorg]
    split_ifs with hz
    · rw [hz, zero_mul]
      symm
      have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => (hQ4.1 i).1)).1 hz
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [hall i hi, zero_mul]
    · exact mul_div_cancel₀ _ hz
  have hLorg_pow : ∀ z y, Lorg z y ≤ ((d : ℝ)⁻¹) ^ s := by
    intro z y
    simp only [Lorg]
    split_ifs with hz
    · positivity
    · have hpos : 0 < Wz z := lt_of_le_of_ne (hWz0 z) (Ne.symm hz)
      rw [div_le_iff₀ hpos]
      calc ∑ i ∈ univ.filter (fun i => R.org i = z ∧ R.sc i = k), R.wt i * leafL G d R sD i y
          ≤ ∑ i ∈ univ.filter (fun i => R.org i = z ∧ R.sc i = k), R.wt i * ((d : ℝ)⁻¹) ^ s := by
            refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hQ4.1 i).1
            exact l4_leafL_le_pow G R sD (Finset.mem_filter.1 hi).2.2 y
        _ = ((d : ℝ)⁻¹) ^ s * Wz z := by rw [← Finset.sum_mul, mul_comm]
  have hLorg_sh : ∀ z y, Lorg z y ≤ shLeaf G d s z y := by
    intro z y
    simp only [Lorg]
    split_ifs with hz
    · exact l4_shLeaf_nonneg G d s z y
    · have hpos : 0 < Wz z := lt_of_le_of_ne (hWz0 z) (Ne.symm hz)
      rw [div_le_iff₀ hpos]
      calc ∑ i ∈ univ.filter (fun i => R.org i = z ∧ R.sc i = k), R.wt i * leafL G d R sD i y
          ≤ ∑ i ∈ univ.filter (fun i => R.org i = z ∧ R.sc i = k), R.wt i * shLeaf G d s z y := by
            refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hQ4.1 i).1
            have horg : R.org i = z := (Finset.mem_filter.1 hi).2.1
            have hsk : R.sc i = k := (Finset.mem_filter.1 hi).2.2
            have hleaf := l4_leafL_le_greenLen (d := d) G R sD hsk y
            refine hleaf.trans ?_
            unfold shLeaf
            rcases (hQ4.1 i).2 with heq | hadj
            · rw [heq, horg]
              linarith [Finset.sum_nonneg (s := G.neighborFinset z)
                fun u _ => SCPos0.greenLen_nonneg G d s u y]
            · rw [horg] at hadj
              have hmem : R.hd i ∈ G.neighborFinset z :=
                (SimpleGraph.mem_neighborFinset G z (R.hd i)).2 hadj
              have hle := Finset.single_le_sum
                (f := fun u => greenLen G d s u y)
                (fun u _ => SCPos0.greenLen_nonneg G d s u y) hmem
              linarith [SCPos0.greenLen_nonneg G d s z y]
        _ = shLeaf G d s z y * Wz z := by rw [← Finset.sum_mul, mul_comm]
  -- Source-to-leaf kernel `Kreal`.
  let Kreal : V → V → ℝ := fun x y =>
    C₂ * (r : ℝ)⁻¹ * ∑ z, SCGreen.greenLe G d (B * r) x z * Lorg z y
  have hK0 : ∀ x y, 0 ≤ Kreal x y := fun x y =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun z _ =>
      mul_nonneg (SCGreen.greenLe_nonneg G d (B * r) x z) (hLorg0 z y))
  have hcol_le : ∀ y, colW G d R sD k y ≤ ∑ x ∈ S, Kreal x y := by
    intro y
    have hfib : colW G d R sD k y = ∑ z, Wz z * Lorg z y := by
      unfold colW
      rw [← Finset.sum_fiberwise (univ.filter (fun i => R.sc i = k)) R.org]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [hWz_Lorg]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    have hWz_ub : ∀ z, Wz z ≤ C₂ * (r : ℝ)⁻¹ * ∑ x ∈ S, SCGreen.greenLe G d (B * r) x z := by
      intro z
      have hq := hQ4.2 k z
      refine hq.trans ?_
      unfold SCTransport.q4Maj
      have hr_eq : ((2 : ℝ) ^ k) = (r : ℝ) := by simp [r]
      rw [hr_eq]
      have hind : (if SCTransport.Vfun G d h W z ≤ (d : ℝ) ^ (-(r : ℝ) / (10 * c₀)) then
          (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
      have hsum_eq : ∑ x ∈ S, ∑ j ∈ range (B * r + 1), greenLen G d j x z =
          ∑ x ∈ S, SCGreen.greenLe G d (B * r) x z := by
        refine Finset.sum_congr rfl fun x _ => (SCTransport.SPLAux.greenLe_eq_sum_greenLen G d (B * r) x z).symm
      rw [hsum_eq]
      have hs0 : 0 ≤ ∑ x ∈ S, SCGreen.greenLe G d (B * r) x z :=
        Finset.sum_nonneg fun x _ => SCGreen.greenLe_nonneg G d (B * r) x z
      calc C₂ * ((r : ℝ)⁻¹ * (if SCTransport.Vfun G d h W z ≤ (d : ℝ) ^ (-(r : ℝ) / (10 * c₀))
              then (1 : ℝ) else 0) * ∑ x ∈ S, SCGreen.greenLe G d (B * r) x z)
          ≤ C₂ * ((r : ℝ)⁻¹ * 1 * ∑ x ∈ S, SCGreen.greenLe G d (B * r) x z) := by
            gcongr
        _ = C₂ * (r : ℝ)⁻¹ * ∑ x ∈ S, SCGreen.greenLe G d (B * r) x z := by ring
    calc colW G d R sD k y = ∑ z, Wz z * Lorg z y := hfib
      _ ≤ ∑ z, (C₂ * (r : ℝ)⁻¹ * ∑ x ∈ S, SCGreen.greenLe G d (B * r) x z) * Lorg z y :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (hWz_ub z) (hLorg0 z y)
      _ = ∑ x ∈ S, Kreal x y := by
          simp only [Kreal]
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => by ring
  -- Single-source upper bound on `Kreal`.
  have hK_near : ∀ x y, Kreal x y ≤ Mnear * ((d : ℝ)⁻¹) ^ s := by
    intro x y
    have hd_ratio : ((d : ℝ) + 1) / d ≤ 2 := by
      have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
      rw [div_le_iff₀ hd0]
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    have hrow : ∑ z, SCGreen.greenLe G d (B * r) x z ≤ 2 * ((B : ℝ) * r + 1) := by
      simp_rw [SCTransport.SPLAux.greenLe_eq_sum_greenLen]
      rw [Finset.sum_comm]
      calc ∑ j ∈ range (B * r + 1), ∑ z, greenLen G d j x z
          ≤ ∑ _j ∈ range (B * r + 1), (2 : ℝ) := by
            refine Finset.sum_le_sum fun j _ =>
              (l4_rowsum_greenLen G (by omega) hdeg j x).trans hd_ratio
        _ = 2 * ((B : ℝ) * r + 1) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            push_cast; ring
    have hrB : (r : ℝ)⁻¹ * ((B : ℝ) * r + 1) ≤ (B : ℝ) + 1 := by
      have e : (r : ℝ)⁻¹ * ((B : ℝ) * r + 1) = (B : ℝ) + (r : ℝ)⁻¹ := by
        field_simp [hr_pos.ne']
      rw [e]
      linarith [inv_le_one_of_one_le₀ hr1]
    calc Kreal x y
        ≤ C₂ * (r : ℝ)⁻¹ * ∑ z, SCGreen.greenLe G d (B * r) x z * ((d : ℝ)⁻¹) ^ s := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ =>
            mul_le_mul_of_nonneg_left (hLorg_pow z y) (SCGreen.greenLe_nonneg G d (B * r) x z))
            (by positivity)
      _ = C₂ * (r : ℝ)⁻¹ * (∑ z, SCGreen.greenLe G d (B * r) x z) * ((d : ℝ)⁻¹) ^ s := by
          rw [← Finset.sum_mul]; ring
      _ ≤ C₂ * (r : ℝ)⁻¹ * (2 * ((B : ℝ) * r + 1)) * ((d : ℝ)⁻¹) ^ s := by gcongr
      _ = 2 * C₂ * ((r : ℝ)⁻¹ * ((B : ℝ) * r + 1)) * ((d : ℝ)⁻¹) ^ s := by ring
      _ ≤ 2 * C₂ * ((B : ℝ) + 1) * ((d : ℝ)⁻¹) ^ s := by gcongr
  -- Kernel upper bound on `Kreal` via `nbr_le` + `splice_le`.
  have hK_ker : ∀ x y, Kreal x y ≤ Mker * SCGreen.greenLe G d L₁ x y := by
    intro x y
    have hsp := SCGreen.splice_le hB (B * r) (s + 1) x y
    have hmin : ((min (B * r) (s + 1) : ℕ) : ℝ) + 1 ≤ (B : ℝ) * r + 1 := by
      have : (min (B * r) (s + 1) : ℕ) ≤ B * r := min_le_left _ _
      exact_mod_cast (by omega : min (B * r) (s + 1) + 1 ≤ B * r + 1)
    have hrB : (r : ℝ)⁻¹ * ((B : ℝ) * r + 1) ≤ (B : ℝ) + 1 := by
      have e : (r : ℝ)⁻¹ * ((B : ℝ) * r + 1) = (B : ℝ) + (r : ℝ)⁻¹ := by
        field_simp [hr_pos.ne']
      rw [e]
      linarith [inv_le_one_of_one_le₀ hr1]
    have hL₁_eq : B * r + (s + 1) = L₁ := by omega
    calc Kreal x y
        ≤ C₂ * (r : ℝ)⁻¹ * ∑ z, SCGreen.greenLe G d (B * r) x z * shLeaf G d s z y := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ =>
            mul_le_mul_of_nonneg_left (hLorg_sh z y) (SCGreen.greenLe_nonneg G d (B * r) x z))
            (by positivity)
      _ ≤ C₂ * (r : ℝ)⁻¹ * ∑ z, SCGreen.greenLe G d (B * r) x z *
            (Csh * SCGreen.greenLe G d (s + 1) z y) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ =>
            mul_le_mul_of_nonneg_left (l4_shLeaf_le G (by omega) hdeg hB s z y)
              (SCGreen.greenLe_nonneg G d (B * r) x z)) (by positivity)
      _ = C₂ * (r : ℝ)⁻¹ * Csh * ∑ z, SCGreen.greenLe G d (B * r) x z *
            SCGreen.greenLe G d (s + 1) z y := by
          have e : ∑ z, SCGreen.greenLe G d (B * r) x z *
                (Csh * SCGreen.greenLe G d (s + 1) z y) =
              Csh * ∑ z, SCGreen.greenLe G d (B * r) x z * SCGreen.greenLe G d (s + 1) z y := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun z _ => by ring
          rw [e]; ring
      _ ≤ C₂ * (r : ℝ)⁻¹ * Csh *
            ((((min (B * r) (s + 1) : ℕ) : ℝ) + 1) * Bbub * SCGreen.greenLe G d L₁ x y) := by
          rw [← hL₁_eq]
          exact mul_le_mul_of_nonneg_left hsp (by positivity)
      _ ≤ C₂ * (r : ℝ)⁻¹ * Csh * (((B : ℝ) * r + 1) * Bbub * SCGreen.greenLe G d L₁ x y) := by
          have := SCGreen.greenLe_nonneg G d L₁ x y
          gcongr
      _ = C₂ * ((r : ℝ)⁻¹ * ((B : ℝ) * r + 1)) * Csh * Bbub * SCGreen.greenLe G d L₁ x y := by
          ring
      _ ≤ Mker * SCGreen.greenLe G d L₁ x y := by
          have := SCGreen.greenLe_nonneg G d L₁ x y
          simp only [Mker]
          gcongr
  -- Near / far split of `(∑ x ∈ S, Kreal x y)^2` on `y ∈ Dset`.
  set Near := (S ×ˢ S).filter (fun p => Int.natAbs (((owner p.1).1 : ℤ) - (owner p.2).1) ≤ Lsep)
  set Far := (S ×ˢ S).filter (fun p => Lsep < Int.natAbs (((owner p.1).1 : ℤ) - (owner p.2).1))
  have hD_pt : ∀ y ∈ Dset G d ω R sD k,
      (1 / 2) * Real.exp (-(2 * ω * (r : ℝ))) ≤ ∑ p ∈ Far, Kreal p.1 y * Kreal p.2 y := by
    intro y hy
    have hlt : Real.exp (-(ω * (r : ℝ))) < colW G d R sD k y := by
      have h := (Finset.mem_filter.1 hy).2
      simpa [r] using h
    set Sy := ∑ x ∈ S, Kreal x y
    have hS : Real.exp (-(ω * (r : ℝ))) ≤ Sy := hlt.le.trans (hcol_le y)
    have hS0 : 0 ≤ Sy := (Real.exp_pos _).le.trans hS
    have hsq_split : Sy ^ 2 =
        (∑ p ∈ Near, Kreal p.1 y * Kreal p.2 y) + (∑ p ∈ Far, Kreal p.1 y * Kreal p.2 y) := by
      rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
      have hnot : Far = (S ×ˢ S).filter
          (fun p => ¬ Int.natAbs (((owner p.1).1 : ℤ) - (owner p.2).1) ≤ Lsep) := by
        ext p; simp only [Far, Finset.mem_filter, not_le]
      rw [hnot, Finset.sum_filter_add_sum_filter_not]
    have hnear_sum : ∑ p ∈ Near, Kreal p.1 y * Kreal p.2 y ≤ (1 / 2) * Sy ^ 2 := by
      have hrewrite : ∑ p ∈ Near, Kreal p.1 y * Kreal p.2 y =
          ∑ x₁ ∈ S, Kreal x₁ y *
            ∑ x₂ ∈ S.filter (fun x₂ => Int.natAbs (((owner x₁).1 : ℤ) - (owner x₂).1) ≤ Lsep),
              Kreal x₂ y := by
        simp only [Near, Finset.sum_filter]
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun x₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x₂ _ => by split_ifs <;> ring
      rw [hrewrite]
      have hinner : ∀ x₁ ∈ S,
          ∑ x₂ ∈ S.filter (fun x₂ => Int.natAbs (((owner x₁).1 : ℤ) - (owner x₂).1) ≤ Lsep),
            Kreal x₂ y ≤ (1 / 2) * Real.exp (-(ω * (r : ℝ))) := by
        intro x₁ _
        have hsub : S.filter (fun x₂ => Int.natAbs (((owner x₁).1 : ℤ) - (owner x₂).1) ≤ Lsep) ⊆
            A.filter (fun x₂ => Int.natAbs (((owner x₁).1 : ℤ) - (owner x₂).1) ≤ Lsep) :=
          Finset.filter_subset_filter _ hSA
        have hcard := (Finset.card_le_card hsub).trans
          (l4_owner_near_card_le G hdeg P owner hown x₁ Lsep)
        calc ∑ x₂ ∈ S.filter (fun x₂ => Int.natAbs (((owner x₁).1 : ℤ) - (owner x₂).1) ≤ Lsep),
              Kreal x₂ y
            ≤ ∑ _x₂ ∈ S.filter (fun x₂ => Int.natAbs (((owner x₁).1 : ℤ) - (owner x₂).1) ≤ Lsep),
                (Mnear * ((d : ℝ)⁻¹) ^ s) :=
              Finset.sum_le_sum fun x₂ _ => hK_near x₂ y
          _ = ((S.filter (fun x₂ => Int.natAbs (((owner x₁).1 : ℤ) - (owner x₂).1) ≤ Lsep)).card : ℝ) *
                (Mnear * ((d : ℝ)⁻¹) ^ s) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (((2 * Lsep + 1) * (d + 2) : ℕ) : ℝ) * (Mnear * ((d : ℝ)⁻¹) ^ s) := by
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
          _ = ((2 * Lsep + 1) * (d + 2) : ℝ) * Mnear * ((d : ℝ)⁻¹) ^ s := by push_cast; ring
          _ ≤ (1 / 2) * Real.exp (-(ω * (r : ℝ))) := by
              simpa [Lsep, L₁, r, s, Mnear] using hnear
      calc ∑ x₁ ∈ S, Kreal x₁ y *
              ∑ x₂ ∈ S.filter (fun x₂ => Int.natAbs (((owner x₁).1 : ℤ) - (owner x₂).1) ≤ Lsep),
                Kreal x₂ y
          ≤ ∑ x₁ ∈ S, Kreal x₁ y * ((1 / 2) * Real.exp (-(ω * (r : ℝ)))) :=
            Finset.sum_le_sum fun x₁ hx₁ => mul_le_mul_of_nonneg_left (hinner x₁ hx₁) (hK0 x₁ y)
        _ = (1 / 2) * Real.exp (-(ω * (r : ℝ))) * Sy := by rw [← Finset.sum_mul]; ring
        _ ≤ (1 / 2) * Sy * Sy := by nlinarith
        _ = (1 / 2) * Sy ^ 2 := by ring
    have hexp2 : Real.exp (-(2 * ω * (r : ℝ))) ≤ Sy ^ 2 := by
      have e : Real.exp (-(2 * ω * (r : ℝ))) = Real.exp (-(ω * (r : ℝ))) ^ 2 := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rw [e]
      exact pow_le_pow_left₀ (Real.exp_pos _).le hS 2
    linarith
  -- Sum over `y ∈ Dset`, extend to all `y : V`, splice, and apply (N1a).
  have hsumD : (1 / 2) * Real.exp (-(2 * ω * (r : ℝ))) * ((Dset G d ω R sD k).card : ℝ) ≤
      Mker ^ 2 * (((L₁ : ℝ) + 1) * Bbub) * (((Lsep : ℝ) + 1) ^ 3 * SCPathCount.pcN1a d V G P) := by
    calc (1 / 2) * Real.exp (-(2 * ω * (r : ℝ))) * ((Dset G d ω R sD k).card : ℝ)
        = ∑ _y ∈ Dset G d ω R sD k, ((1 / 2) * Real.exp (-(2 * ω * (r : ℝ)))) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ y ∈ Dset G d ω R sD k, ∑ p ∈ Far, Kreal p.1 y * Kreal p.2 y :=
          Finset.sum_le_sum hD_pt
      _ ≤ ∑ y : V, ∑ p ∈ Far, Kreal p.1 y * Kreal p.2 y :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ =>
            Finset.sum_nonneg fun p _ => mul_nonneg (hK0 p.1 y) (hK0 p.2 y)
      _ = ∑ p ∈ Far, ∑ y : V, Kreal p.1 y * Kreal p.2 y := Finset.sum_comm
      _ ≤ ∑ p ∈ Far, ∑ y : V,
            (Mker * SCGreen.greenLe G d L₁ p.1 y) * (Mker * SCGreen.greenLe G d L₁ p.2 y) := by
          refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun y _ => ?_
          exact mul_le_mul (hK_ker p.1 y) (hK_ker p.2 y) (hK0 p.2 y)
            (mul_nonneg hMker0 (SCGreen.greenLe_nonneg G d L₁ p.1 y))
      _ = Mker ^ 2 * ∑ p ∈ Far, ∑ y : V,
            SCGreen.greenLe G d L₁ p.1 y * SCGreen.greenLe G d L₁ y p.2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [SCGreen.greenLe_symm G d L₁ p.2 y]; ring
      _ ≤ Mker ^ 2 * ∑ p ∈ Far,
            ((((L₁ : ℝ) + 1) * Bbub) * SCGreen.greenLe G d Lsep p.1 p.2) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => ?_) (sq_nonneg _)
          have hsp := SCGreen.splice_le hB L₁ L₁ p.1 p.2
          rw [min_self, show L₁ + L₁ = Lsep by omega] at hsp
          exact hsp
      _ = Mker ^ 2 * (((L₁ : ℝ) + 1) * Bbub) * ∑ p ∈ Far, SCGreen.greenLe G d Lsep p.1 p.2 := by
          rw [← Finset.mul_sum]; ring
      _ ≤ Mker ^ 2 * (((L₁ : ℝ) + 1) * Bbub) *
            (((Lsep : ℝ) + 1) ^ 3 * SCPathCount.pcN1a d V G P) := by
          refine mul_le_mul_of_nonneg_left (l4_far_greenLe_sum_le G hd P owner hown hSA Lsep)
            (by positivity)
  have hmul := mul_le_mul_of_nonneg_left hsumD (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
    (Real.exp_pos (2 * ω * (r : ℝ))).le)
  have hcancel : 2 * Real.exp (2 * ω * (r : ℝ)) *
      ((1 / 2) * Real.exp (-(2 * ω * (r : ℝ))) * ((Dset G d ω R sD k).card : ℝ)) =
      ((Dset G d ω R sD k).card : ℝ) := by
    calc 2 * Real.exp (2 * ω * (r : ℝ)) *
          ((1 / 2) * Real.exp (-(2 * ω * (r : ℝ))) * ((Dset G d ω R sD k).card : ℝ))
        = (Real.exp (2 * ω * (r : ℝ)) * Real.exp (-(2 * ω * (r : ℝ)))) *
            ((Dset G d ω R sD k).card : ℝ) := by ring
      _ = ((Dset G d ω R sD k).card : ℝ) := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  rw [hcancel] at hmul
  calc ((Dset G d ω R sD k).card : ℝ)
      ≤ 2 * Real.exp (2 * ω * (r : ℝ)) *
          (Mker ^ 2 * (((L₁ : ℝ) + 1) * Bbub) *
            (((Lsep : ℝ) + 1) ^ 3 * SCPathCount.pcN1a d V G P)) := hmul
    _ = 2 * Mker ^ 2 * Bbub * ((L₁ : ℝ) + 1) * ((Lsep : ℝ) + 1) ^ 3 *
          Real.exp (2 * ω * (2 : ℝ) ^ k) * SCPathCount.pcN1a d V G P := by
        simp [r]; ring

end dset

/-! ## Main theorem: [L4] (`SCLargeDefs.lean:415`) -/

private lemma l4_near_bound {d Cs B k s : ℕ} {C₂ ω : ℝ}
    (hd : 2 ≤ d) (hC₂ : 0 ≤ C₂) (hω : ω ≤ Real.log (d : ℝ) / 2)
    (hsr_lo : 2 ^ k ≤ s + Cs) (hsr_hi : s ≤ 3 * 2 ^ k + Cs)
    (hk_lin : 2 * ((4 * (B : ℝ) + 4 * (Cs : ℝ) + 17) * ((d : ℝ) + 2) *
        (2 * C₂ * ((B : ℝ) + 1)) * (d : ℝ) ^ Cs) * (2 : ℝ) ^ k ≤
      Real.exp (Real.log (d : ℝ) / 2 * (2 : ℝ) ^ k)) :
    ((2 * (2 * (B * 2 ^ k + s + 1)) + 1) * (d + 2) : ℝ) *
        (2 * C₂ * ((B : ℝ) + 1)) * ((d : ℝ)⁻¹) ^ s ≤
      (1 / 2) * Real.exp (-(ω * (2 : ℝ) ^ k)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  set r : ℕ := 2 ^ k
  have hr1_nat : 1 ≤ r := Nat.one_le_two_pow
  have hCs_r : Cs ≤ Cs * r := Nat.le_mul_of_pos_right Cs (Nat.two_pow_pos k)
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := by positivity
  have hr_eq : ((2 : ℝ) ^ k) = (r : ℝ) := by simp [r]
  have hLsep_le : (2 * (2 * ((B : ℝ) * (2 : ℝ) ^ k + (s : ℝ) + 1)) + 1) ≤
      (4 * (B : ℝ) + 4 * (Cs : ℝ) + 17) * (r : ℝ) := by
    have hnat : 2 * (2 * (B * r + s + 1)) + 1 ≤ (4 * B + 4 * Cs + 17) * r := by
      rw [add_mul, add_mul, mul_assoc, mul_assoc]; omega
    have hcast : ((2 * (2 * (B * r + s + 1)) + 1 : ℕ) : ℝ) ≤
        ((4 * B + 4 * Cs + 17) * r : ℕ) := by exact_mod_cast hnat
    push_cast [r] at hcast ⊢
    exact hcast
  have hds_le : ((d : ℝ)⁻¹) ^ s ≤ (d : ℝ) ^ Cs * Real.exp (-(Real.log (d : ℝ) * (r : ℝ))) := by
    have hpow1 : ((d : ℝ)⁻¹) ^ (s + Cs) ≤ ((d : ℝ)⁻¹) ^ r :=
      pow_le_pow_of_le_one (by positivity)
        (inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ d))) hsr_lo
    have hpow2 : ((d : ℝ)⁻¹) ^ s = (d : ℝ) ^ Cs * ((d : ℝ)⁻¹) ^ (s + Cs) := by
      rw [pow_add, inv_pow, inv_pow]
      field_simp [hd_pos.ne']
    have hexp_d : ((d : ℝ)⁻¹) ^ r = Real.exp (-(Real.log (d : ℝ) * (r : ℝ))) := by
      rw [inv_pow, Real.exp_neg, Real.exp_mul, Real.exp_log hd_pos, Real.rpow_natCast]
    rw [hpow2, ← hexp_d]
    exact mul_le_mul_of_nonneg_left hpow1 (by positivity)
  set A : ℝ := (4 * (B : ℝ) + 4 * (Cs : ℝ) + 17) * ((d : ℝ) + 2) *
    (2 * C₂ * ((B : ℝ) + 1)) * (d : ℝ) ^ Cs
  have hlin : 2 * A * (r : ℝ) ≤ Real.exp ((Real.log (d : ℝ) - ω) * (r : ℝ)) := by
    rw [hr_eq] at hk_lin
    refine hk_lin.trans (Real.exp_le_exp.2 ?_)
    exact mul_le_mul_of_nonneg_right (by linarith) hr0
  have hstep1 :
      ((2 * (2 * ((B : ℝ) * (2 : ℝ) ^ k + (s : ℝ) + 1)) + 1) * ((d : ℝ) + 2)) *
          (2 * C₂ * ((B : ℝ) + 1)) * ((d : ℝ)⁻¹) ^ s ≤
        A * (r : ℝ) * Real.exp (-(Real.log (d : ℝ) * (r : ℝ))) := by
    calc ((2 * (2 * ((B : ℝ) * (2 : ℝ) ^ k + (s : ℝ) + 1)) + 1) * ((d : ℝ) + 2)) *
            (2 * C₂ * ((B : ℝ) + 1)) * ((d : ℝ)⁻¹) ^ s
        ≤ (((4 * (B : ℝ) + 4 * (Cs : ℝ) + 17) * (r : ℝ)) * ((d : ℝ) + 2)) *
            (2 * C₂ * ((B : ℝ) + 1)) *
            ((d : ℝ) ^ Cs * Real.exp (-(Real.log (d : ℝ) * (r : ℝ)))) := by
          gcongr
      _ = A * (r : ℝ) * Real.exp (-(Real.log (d : ℝ) * (r : ℝ))) := by
          simp only [A]; ring
  have hstep2 : A * (r : ℝ) * Real.exp (-(Real.log (d : ℝ) * (r : ℝ))) ≤
      (1 / 2) * Real.exp (-(ω * (r : ℝ))) := by
    have hmul := mul_le_mul_of_nonneg_right hlin
      (Real.exp_pos (-(Real.log (d : ℝ) * (r : ℝ)))).le
    have hcancel : Real.exp ((Real.log (d : ℝ) - ω) * (r : ℝ)) *
        Real.exp (-(Real.log (d : ℝ) * (r : ℝ))) = Real.exp (-(ω * (r : ℝ))) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hcancel] at hmul
    linarith
  rw [← hr_eq] at hstep1 hstep2
  exact hstep1.trans hstep2

private lemma l4_poly_bound {B Cs k s : ℕ} (hsr_hi : s ≤ 3 * 2 ^ k + Cs) :
    (((B * 2 ^ k + s + 1 : ℕ) : ℝ) + 1) *
      (((2 * (B * 2 ^ k + s + 1) : ℕ) : ℝ) + 1) ^ 3 ≤
    (2 * (B : ℝ) + 2 * (Cs : ℝ) + 9) ^ 4 * ((2 : ℝ) ^ k) ^ 4 := by
  set r : ℕ := 2 ^ k
  have hr1_nat : 1 ≤ r := Nat.one_le_two_pow
  have hCs_r : Cs ≤ Cs * r := Nat.le_mul_of_pos_right Cs (Nat.two_pow_pos k)
  have h1 : (((B * r + s + 1 : ℕ) : ℝ) + 1) ≤ (2 * (B : ℝ) + 2 * (Cs : ℝ) + 9) * (r : ℝ) := by
    have hnat : (B * r + s + 1) + 1 ≤ (2 * B + 2 * Cs + 9) * r := by
      rw [add_mul, add_mul, mul_assoc, mul_assoc]; omega
    exact_mod_cast hnat
  have h2 : (((2 * (B * r + s + 1) : ℕ) : ℝ) + 1) ≤ (2 * (B : ℝ) + 2 * (Cs : ℝ) + 9) * (r : ℝ) := by
    have hnat : 2 * (B * r + s + 1) + 1 ≤ (2 * B + 2 * Cs + 9) * r := by
      rw [add_mul, add_mul, mul_assoc, mul_assoc]; omega
    exact_mod_cast hnat
  have hcub : (((2 * (B * r + s + 1) : ℕ) : ℝ) + 1) ^ 3 ≤
      ((2 * (B : ℝ) + 2 * (Cs : ℝ) + 9) * (r : ℝ)) ^ 3 :=
    pow_le_pow_left₀ (by positivity) h2 3
  have hr_eq : ((2 : ℝ) ^ k) = (r : ℝ) := by simp [r]
  rw [hr_eq]
  calc (((B * r + s + 1 : ℕ) : ℝ) + 1) * (((2 * (B * r + s + 1) : ℕ) : ℝ) + 1) ^ 3
      ≤ ((2 * (B : ℝ) + 2 * (Cs : ℝ) + 9) * (r : ℝ)) *
          ((2 * (B : ℝ) + 2 * (Cs : ℝ) + 9) * (r : ℝ)) ^ 3 :=
        mul_le_mul h1 hcub (by positivity) (by positivity)
    _ = (2 * (B : ℝ) + 2 * (Cs : ℝ) + 9) ^ 4 * (r : ℝ) ^ 4 := by ring

private lemma l4_combine {md1 Mker Bbub L1 Lsep r Cpoly ω δ pc Z Icard Dcard : ℝ}
    (hmd1 : 0 ≤ md1) (hBbub : 0 ≤ Bbub) (hCpoly : 0 ≤ Cpoly)
    (hpc0 : 0 ≤ pc) (hZ0 : 0 ≤ Z) (hr0 : 0 ≤ r) (hδ : 0 < δ) (hω : ω ≤ δ / 4)
    (hI : Icard ≤ md1 * Real.exp (ω * r) * Dcard)
    (hD : Dcard ≤ 2 * Mker ^ 2 * Bbub * (L1 + 1) * (Lsep + 1) ^ 3 * Real.exp (2 * ω * r) * pc)
    (hpoly : (L1 + 1) * (Lsep + 1) ^ 3 ≤ Cpoly * r ^ 4)
    (hpc : pc ≤ Z) :
    Icard ≤ (md1 * (2 * Mker ^ 2 * Bbub) * Cpoly * (24 * (4 / δ) ^ 4)) * Real.exp (δ * r) * Z := by
  have hpre0 : 0 ≤ md1 * (2 * Mker ^ 2 * Bbub) := by positivity
  have hexp4 := l4_pow4_mul_exp_le hδ hω hr0
  calc Icard
      ≤ md1 * Real.exp (ω * r) * Dcard := hI
    _ ≤ md1 * Real.exp (ω * r) *
          (2 * Mker ^ 2 * Bbub * (L1 + 1) * (Lsep + 1) ^ 3 * Real.exp (2 * ω * r) * pc) :=
        mul_le_mul_of_nonneg_left hD (by positivity)
    _ = (md1 * (2 * Mker ^ 2 * Bbub)) * ((L1 + 1) * (Lsep + 1) ^ 3) *
          (Real.exp (ω * r) * Real.exp (2 * ω * r)) * pc := by ring
    _ = (md1 * (2 * Mker ^ 2 * Bbub)) * ((L1 + 1) * (Lsep + 1) ^ 3) *
          Real.exp (3 * ω * r) * pc := by
        rw [← Real.exp_add, show ω * r + 2 * ω * r = 3 * ω * r by ring]
    _ ≤ (md1 * (2 * Mker ^ 2 * Bbub)) * (Cpoly * r ^ 4) * Real.exp (3 * ω * r) * pc :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpoly hpre0) (Real.exp_pos _).le) hpc0
    _ ≤ (md1 * (2 * Mker ^ 2 * Bbub)) * (Cpoly * r ^ 4) * Real.exp (3 * ω * r) * Z :=
        mul_le_mul_of_nonneg_left hpc (by positivity)
    _ = (md1 * (2 * Mker ^ 2 * Bbub) * Cpoly) * (r ^ 4 * Real.exp (3 * ω * r)) * Z := by ring
    _ ≤ (md1 * (2 * Mker ^ 2 * Bbub) * Cpoly) *
          ((24 * (4 / δ) ^ 4) * Real.exp (δ * r)) * Z :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hexp4 (mul_nonneg hpre0 hCpoly)) hZ0
    _ = (md1 * (2 * Mker ^ 2 * Bbub) * Cpoly * (24 * (4 / δ) ^ 4)) * Real.exp (δ * r) * Z := by
        ring

/-- **[L4]** (large.md §2, `SCLargeDefs.lean:415`). -/
theorem lg_l4_proof {d : ℕ} (hd : 2 ≤ d) : LgL4Stmt d := by
  have hd_gt1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
  have hlogd : 0 < Real.log (d : ℝ) := Real.log_pos hd_gt1
  obtain ⟨B₀, hB₀⟩ := Walks.green_square_sum.{0} d hd
  let Bbub : ℝ := max B₀ 1
  have hBbub1 : 1 ≤ Bbub := le_max_right _ _
  have hBbub0 : 0 ≤ Bbub := by linarith
  intro δ hδ
  refine ⟨min (δ / 4) (Real.log (d : ℝ) / 2), lt_min (by positivity) (by positivity), ?_⟩
  intro ω hω hω₀ Cs B K C₂ Ch c₀ m hK hC₂ hCh hc₀
  have hω_δ : ω ≤ δ / 4 := hω₀.trans (min_le_left _ _)
  have hω_log : ω ≤ Real.log (d : ℝ) / 2 := hω₀.trans (min_le_right _ _)
  let Aconst : ℝ :=
    (4 * (B : ℝ) + 4 * (Cs : ℝ) + 17) * ((d : ℝ) + 2) * (2 * C₂ * ((B : ℝ) + 1)) * (d : ℝ) ^ Cs
  obtain ⟨k₁, hk₁⟩ := l4_linear_le_exp (A := 2 * Aconst) (α := Real.log (d : ℝ) / 2)
    (by positivity) (by positivity)
  let Mker : ℝ := C₂ * ((B : ℝ) + 1) * (1 + ((d : ℝ) + 1) * ((d : ℝ) + Real.sqrt Bbub)) * Bbub
  let Cpoly : ℝ := (2 * (B : ℝ) + 2 * (Cs : ℝ) + 9) ^ 4
  let Cfin : ℝ :=
    ((m : ℝ) * ((d : ℝ) + 1)) * (2 * Mker ^ 2 * Bbub) * Cpoly * (24 * (4 / δ) ^ 4)
  have hCfin0 : 0 ≤ Cfin := by positivity
  refine ⟨k₁, Cfin, hCfin0, ?_⟩
  intro V _ _ G _ hdeg h W hh hGh hW P ι _ _ R sD hQ4 hGeom hMult k hk
  have hh0 : ∀ x, 0 ≤ h x := fun x => (hh x).1
  have hzL0 : 0 ≤ zL G d K h P := zero_le_one.trans (l4_one_le_zL G d K hh0 P)
  by_cases hne : (univ.filter (fun i => R.sc i = k ∧ 0 < R.wt i)).Nonempty
  · obtain ⟨i₀, hi₀⟩ := hne
    obtain ⟨hsk₀, hwt₀⟩ := (Finset.mem_filter.1 hi₀).2
    obtain ⟨_, _, hsr_lo, hsr_hi, _⟩ := hGeom i₀ hwt₀
    rw [hsk₀] at hsr_lo hsr_hi
    have hB : ∀ x, ∑ y, greenFn G d x y ^ 2 ≤ Bbub :=
      fun x => (hB₀ V G hdeg x).trans (le_max_left _ _)
    have hnear := l4_near_bound hd hC₂ hω_log hsr_lo hsr_hi (hk₁ k hk)
    have hI := l4_card_Iset_le_Dset G hd hdeg R sD hMult ω k
    have hD := l4_card_Dset_le G hd hdeg hBbub1 hB hC₂ h W P R sD hQ4 k hnear
    have hpoly := l4_poly_bound (B := B) hsr_hi
    have hpc := l4_pcN1a_le_zL G d K hh0 P
    have hpc0 : 0 ≤ SCPathCount.pcN1a d V G P := zero_le_one.trans (l4_one_le_pcN1a G d P)
    exact l4_combine (by positivity) hBbub0 (by positivity) hpc0 hzL0 (by positivity) hδ hω_δ
      (by simpa [mul_assoc] using hI) hD hpoly hpc
  · have hemp : univ.filter (fun i => i ∈ Iset G d ω R sD ∧ R.sc i = k ∧ 0 < R.wt i) = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun i hi => hne ⟨i, ?_⟩
      obtain ⟨_, hsk, hwt⟩ := (Finset.mem_filter.1 hi).2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hsk, hwt⟩
    rw [hemp, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (mul_nonneg hCfin0 (Real.exp_pos _).le) hzL0

end CritFPTAS.SCLarge
