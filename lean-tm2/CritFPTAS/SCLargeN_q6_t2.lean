import CritFPTAS.SCTransportBDefs
import CritFPTAS.SCTransportFinal

/-!
# TRANSPORT-B node [Q6-T2]: trace sum, case 2 (proof/transport.md:107-115)
-/

noncomputable section

namespace CritFPTAS.SCTransportB

open Finset Walks SCPositive

private lemma sum_half_pow_le_two (n : ℕ) : ∑ k ∈ range n, ((1 / 2 : ℝ)) ^ k ≤ 2 := by
  have h : ∑ k ∈ range n, ((1 / 2 : ℝ)) ^ k = 2 - 2 * ((1 / 2 : ℝ)) ^ n := by
    induction n with
    | zero => norm_num
    | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [h]
  have : 0 ≤ 2 * ((1 / 2 : ℝ)) ^ n := by positivity
  linarith

private lemma sum_half_pow_finset_le_two (S : Finset ℕ) :
    ∑ k ∈ S, ((1 / 2 : ℝ)) ^ k ≤ 2 := by
  set n := S.sup id + 1
  have hsub : S ⊆ range n := fun k hk =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
    (sum_half_pow_le_two n)

private lemma rowsum_greenLen_le_two {d : ℕ} (hd : 2 ≤ d) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d + 1) (l : ℕ) (x : V) :
    ∑ y, greenLen G d l x y ≤ 2 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hsym : ∑ y, greenLen G d l x y = ∑ y, greenLen G d l y x :=
    Finset.sum_congr rfl fun y _ => SCTransport.vb_greenLen_symm G d l x y
  rw [hsym]
  refine (SCTransport.sl1_colSum G (by omega) hdeg l x).trans ?_
  rw [div_le_iff₀ hd0]
  linarith

private lemma sum_rpow_greenLen_eq_sum_path {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (x u : V) :
    ∑ l ∈ range (Fintype.card V), ((d : ℝ)⁻¹) ^ l * greenLen G d l x u =
      ∑ p : G.Path x u, ((d : ℝ)⁻¹) ^ (2 * p.1.length) := by
  unfold greenLen
  simp_rw [Finset.mul_sum, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hlt : p.1.length ∈ range (Fintype.card V) := Finset.mem_range.2 p.2.length_lt
  rw [Finset.sum_ite_eq (range (Fintype.card V)) p.1.length, if_pos hlt, ← pow_add, two_mul]

/-- Neighbour comparison for `posE`: `e(z') ≤ (d² + 4) e(z)` for `z ∼ z'`. -/
private lemma posE_adj_le {d : ℕ} (hd : 2 ≤ d) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d + 1)
    {z z' : V} (hadj : G.Adj z z') :
    SCPos0.posE G d z' ≤ ((d : ℝ) ^ 2 + 4) * SCPos0.posE G d z := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hd_ge2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdi_le : (d : ℝ)⁻¹ ≤ (1 / 2 : ℝ) := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hd_ge2
  have hzz : ∑ p₁ : G.Path z' z, ((d : ℝ)⁻¹) ^ (2 * p₁.1.length) ≤ 4 := by
    rw [← sum_rpow_greenLen_eq_sum_path G d z' z]
    calc ∑ l ∈ range (Fintype.card V), ((d : ℝ)⁻¹) ^ l * greenLen G d l z' z
        ≤ ∑ l ∈ range (Fintype.card V), ((1 / 2 : ℝ)) ^ l * 2 := by
          refine Finset.sum_le_sum fun l _ => mul_le_mul
            (pow_le_pow_left₀ (inv_nonneg.2 hd0.le) hdi_le l) ?_
            (SCPos0.greenLen_nonneg G d l z' z) (by positivity)
          have h1 : greenLen G d l z' z ≤ ∑ y, greenLen G d l z' y :=
            Finset.single_le_sum (fun y _ => SCPos0.greenLen_nonneg G d l z' y) (Finset.mem_univ z)
          exact h1.trans (rowsum_greenLen_le_two hd G hdeg l z')
      _ = 2 * ∑ l ∈ range (Fintype.card V), ((1 / 2 : ℝ)) ^ l := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
      _ ≤ 2 * 2 := mul_le_mul_of_nonneg_left (sum_half_pow_le_two _) (by norm_num)
      _ = 4 := by norm_num
  have hpath : ∀ u : V, ∑ p : G.Path z' u, ((d : ℝ)⁻¹) ^ (2 * p.1.length) ≤
      ((d : ℝ) ^ 2 + 4) * ∑ q : G.Path z u, ((d : ℝ)⁻¹) ^ (2 * q.1.length) := by
    intro u
    set w : ∀ {a b : V}, G.Path a b → ℝ := fun p => ((d : ℝ)⁻¹) ^ (2 * p.1.length)
    set S₂ : Finset (G.Path z' u) := univ.filter (fun p => z ∈ p.1.support)
    set S₁ : Finset (G.Path z' u) := univ.filter (fun p => z ∉ p.1.support)
    have hsplit : ∑ p : G.Path z' u, w p = ∑ p ∈ S₂, w p + ∑ p ∈ S₁, w p := by
      simpa [S₂, S₁] using
        (Finset.sum_filter_add_sum_filter_not (univ : Finset (G.Path z' u))
          (fun p => z ∈ p.1.support) w).symm
    have hS₁ : ∑ p ∈ S₁, w p ≤ (d : ℝ) ^ 2 * ∑ q : G.Path z u, w q := by
      let φ₁ : {p // p ∈ S₁} → G.Path z u :=
        fun p => ⟨p.1.1.cons hadj, p.1.2.cons (Finset.mem_filter.1 p.2).2⟩
      have hcons_inj : ∀ {p q : G.Walk z' u}, p.cons hadj = q.cons hadj → p = q := by
        intro p q h; cases h; rfl
      have hφ₁_inj : Function.Injective φ₁ := fun a b hab =>
        Subtype.ext (Subtype.ext (hcons_inj (congrArg Subtype.val hab)))
      have hterm : ∀ a : {p // p ∈ S₁}, w a.1 = (d : ℝ) ^ 2 * w (φ₁ a) := by
        intro a
        simp only [w, φ₁, SimpleGraph.Walk.length_cons]
        rw [show 2 * (a.1.1.length + 1) = 2 * a.1.1.length + 2 by ring, pow_add, inv_pow]
        have hd2 : (d : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hd0.ne'
        field_simp
      calc ∑ p ∈ S₁, w p = ∑ a ∈ S₁.attach, w a.1 := (Finset.sum_attach S₁ w).symm
        _ = ∑ a ∈ S₁.attach, (d : ℝ) ^ 2 * w (φ₁ a) :=
            Finset.sum_congr rfl fun a _ => hterm a
        _ = (d : ℝ) ^ 2 * ∑ a ∈ S₁.attach, w (φ₁ a) := (Finset.mul_sum _ _ _).symm
        _ = (d : ℝ) ^ 2 * ∑ q ∈ S₁.attach.image φ₁, w q := by
            rw [Finset.sum_image (fun a _ b _ h => hφ₁_inj h)]
        _ ≤ (d : ℝ) ^ 2 * ∑ q : G.Path z u, w q :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                fun q _ _ => by simp only [w]; positivity)
              (sq_nonneg _)
    have hS₂ : ∑ p ∈ S₂, w p ≤ 4 * ∑ q : G.Path z u, w q := by
      let φ₂ : {p // p ∈ S₂} → G.Path z' z × G.Path z u := fun p =>
        let hz : z ∈ p.1.1.support := (Finset.mem_filter.1 p.2).2
        (⟨p.1.1.takeUntil z hz, p.1.2.takeUntil hz⟩,
         ⟨p.1.1.dropUntil z hz, p.1.2.dropUntil hz⟩)
      have hφ₂_inj : Function.Injective φ₂ := by
        intro a b hab
        have h1 : (φ₂ a).1.1 = (φ₂ b).1.1 := congrArg (fun x => x.1.1) hab
        have h2 : (φ₂ a).2.1 = (φ₂ b).2.1 := congrArg (fun x => x.2.1) hab
        have ha : a.1.1 = (φ₂ a).1.1.append (φ₂ a).2.1 := (SimpleGraph.Walk.take_spec _ _).symm
        have hb : b.1.1 = (φ₂ b).1.1.append (φ₂ b).2.1 := (SimpleGraph.Walk.take_spec _ _).symm
        exact Subtype.ext (Subtype.ext (by rw [ha, hb, h1, h2]))
      have hterm : ∀ a : {p // p ∈ S₂}, w a.1 = w (φ₂ a).1 * w (φ₂ a).2 := by
        intro a
        have hlen : (φ₂ a).1.1.length + (φ₂ a).2.1.length = a.1.1.length := by
          rw [← SimpleGraph.Walk.length_append, SimpleGraph.Walk.take_spec]
        simp only [w, ← hlen, mul_add, pow_add]
      have hprod : ∑ b : G.Path z' z × G.Path z u, w b.1 * w b.2 =
          (∑ p₁ : G.Path z' z, w p₁) * ∑ q : G.Path z u, w q := by
        rw [Fintype.sum_prod_type, Finset.sum_mul]
        exact Finset.sum_congr rfl fun p₁ _ => by dsimp only; rw [← Finset.mul_sum]
      calc ∑ p ∈ S₂, w p = ∑ a ∈ S₂.attach, w a.1 := (Finset.sum_attach S₂ w).symm
        _ = ∑ a ∈ S₂.attach, w (φ₂ a).1 * w (φ₂ a).2 :=
            Finset.sum_congr rfl fun a _ => hterm a
        _ = ∑ b ∈ S₂.attach.image φ₂, w b.1 * w b.2 := by
            rw [Finset.sum_image (fun a _ b _ h => hφ₂_inj h)]
        _ ≤ ∑ b : G.Path z' z × G.Path z u, w b.1 * w b.2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun b _ _ => by simp only [w]; positivity
        _ = (∑ p₁ : G.Path z' z, w p₁) * ∑ q : G.Path z u, w q := hprod
        _ ≤ 4 * ∑ q : G.Path z u, w q :=
            mul_le_mul_of_nonneg_right hzz
              (Finset.sum_nonneg fun q _ => by simp only [w]; positivity)
    rw [hsplit]
    linarith
  have hposE_eq : ∀ x : V, SCPos0.posE G d x =
      2 * ∑ u, (∑ p : G.Path x u, ((d : ℝ)⁻¹) ^ (2 * p.1.length)) * cycleSum G d u := by
    intro x
    unfold SCPos0.posE
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_mul, sum_rpow_greenLen_eq_sum_path]
  rw [hposE_eq z', hposE_eq z]
  have hsum : ∑ u, (∑ p : G.Path z' u, ((d : ℝ)⁻¹) ^ (2 * p.1.length)) * cycleSum G d u ≤
      ((d : ℝ) ^ 2 + 4) *
        ∑ u, (∑ q : G.Path z u, ((d : ℝ)⁻¹) ^ (2 * q.1.length)) * cycleSum G d u := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    calc (∑ p : G.Path z' u, ((d : ℝ)⁻¹) ^ (2 * p.1.length)) * cycleSum G d u
        ≤ (((d : ℝ) ^ 2 + 4) * ∑ q : G.Path z u, ((d : ℝ)⁻¹) ^ (2 * q.1.length)) *
            cycleSum G d u :=
          mul_le_mul_of_nonneg_right (hpath u) (SCPos0.cycleSum_nonneg G d u)
      _ = ((d : ℝ) ^ 2 + 4) *
            ((∑ q : G.Path z u, ((d : ℝ)⁻¹) ^ (2 * q.1.length)) * cycleSum G d u) := by ring
  linarith

private lemma sum_rows_by_sc_org {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] (S : Finset ℕ) (R : PosRows ι V) (hS : ∀ i, R.sc i ∈ S)
    (f : ℕ → V → ℝ) :
    ∑ i : ι, R.wt i * f (R.sc i) (R.org i) =
      ∑ k ∈ S, ∑ z : V, orgScWt R k z * f k z := by
  symm
  unfold orgScWt
  simp_rw [Finset.sum_mul, Finset.sum_filter]
  have h1 : ∀ k ∈ S,
      (∑ z : V, ∑ i : ι, if R.org i = z ∧ R.sc i = k then R.wt i * f k z else 0) =
      ∑ i : ι, ∑ z : V, if R.org i = z ∧ R.sc i = k then R.wt i * f k z else 0 :=
    fun _ _ => Finset.sum_comm
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : ∀ k ∈ S, (∑ z : V, if R.org i = z ∧ R.sc i = k then R.wt i * f k z else 0) =
      if R.sc i = k then R.wt i * f k (R.org i) else 0 := by
    intro k _
    by_cases hk : R.sc i = k
    · simp only [hk, and_true, ↓reduceIte]
      rw [Finset.sum_ite_eq univ (R.org i), if_pos (Finset.mem_univ _)]
    · simp [hk]
  rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq S (R.sc i), if_pos (hS i)]

private lemma sum_retSet_le_setA {d : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (K c₀ : ℝ) (h W : V → ℝ) (A : Finset V)
    (S : Finset ℕ) (f : V → ℝ) (hf : ∀ x ∈ A, 0 ≤ f x) :
    ∑ k ∈ S, ∑ x ∈ SCTransport.retSet G d K c₀ h W A k, f x ≤ ∑ x ∈ A, f x := by
  have hstep : ∀ k ∈ S, ∑ x ∈ SCTransport.retSet G d K c₀ h W A k, f x ≤
      ∑ x ∈ SCTransport.srcSet G d c₀ h W A k, f x := by
    intro k _
    refine Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun x hx _ =>
      hf x (Finset.mem_filter.1 hx).1
  calc ∑ k ∈ S, ∑ x ∈ SCTransport.retSet G d K c₀ h W A k, f x
      ≤ ∑ k ∈ S, ∑ x ∈ SCTransport.srcSet G d c₀ h W A k, f x :=
        Finset.sum_le_sum hstep
    _ = ∑ k ∈ S, ∑ x ∈ A,
          if SCTransport.scIdx d c₀ (SCTransport.Vfun G d h W x) = k then f x else 0 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        unfold SCTransport.srcSet
        rw [Finset.sum_filter]
    _ = ∑ x ∈ A, ∑ k ∈ S,
          if SCTransport.scIdx d c₀ (SCTransport.Vfun G d h W x) = k then f x else 0 :=
        Finset.sum_comm
    _ ≤ ∑ x ∈ A, f x := by
        refine Finset.sum_le_sum fun x hx => ?_
        rw [Finset.sum_ite_eq S (SCTransport.scIdx d c₀ (SCTransport.Vfun G d h W x))]
        split_ifs
        · exact le_rfl
        · exact hf x hx

private lemma pow_inv_le_of_lenC2 {d : ℕ} (hd : 2 ≤ d) {c₀ : ℝ} {Cl k l : ℕ}
    (hl : 2 * (2 : ℝ) ^ k / c₀ ≤ (l : ℝ) + (Cl : ℝ)) :
    ((d : ℝ)⁻¹) ^ l ≤ (d : ℝ) ^ Cl * (d : ℝ) ^ (-(2 * (2 : ℝ) ^ k) / c₀) := by
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hd0 : (0 : ℝ) < d := by linarith
  have h1 : (d : ℝ) ^ (2 * (2 : ℝ) ^ k / c₀) ≤ (d : ℝ) ^ l * (d : ℝ) ^ Cl := by
    calc (d : ℝ) ^ (2 * (2 : ℝ) ^ k / c₀)
        ≤ (d : ℝ) ^ ((l : ℝ) + (Cl : ℝ)) := Real.rpow_le_rpow_of_exponent_le hd1.le hl
      _ = (d : ℝ) ^ (l : ℝ) * (d : ℝ) ^ (Cl : ℝ) := Real.rpow_add hd0 _ _
      _ = (d : ℝ) ^ l * (d : ℝ) ^ Cl := by rw [Real.rpow_natCast, Real.rpow_natCast]
  have hdl : 0 < (d : ℝ) ^ l := pow_pos hd0 l
  have hdp : 0 < (d : ℝ) ^ (2 * (2 : ℝ) ^ k / c₀) := Real.rpow_pos_of_pos hd0 _
  rw [inv_pow, neg_div, Real.rpow_neg hd0.le, inv_eq_one_div, inv_eq_one_div, mul_one_div,
    div_le_div_iff₀ hdl hdp]
  linarith

private lemma pow17_mul_rpow_le {d : ℕ} (hd : 2 ≤ d) {c₀ x : ℝ} (hc₀ : 0 < c₀) (hx : 0 ≤ x) :
    x ^ 17 * (d : ℝ) ^ (-x / (10 * c₀)) ≤ (170 * c₀ / Real.log d) ^ 17 := by
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hd0 : (0 : ℝ) < d := by linarith
  have hlog : 0 < Real.log d := Real.log_pos hd1
  set α : ℝ := Real.log d / (10 * c₀) with hαdef
  have hα : 0 < α := by positivity
  have hrpow : (d : ℝ) ^ (-x / (10 * c₀)) = Real.exp (-(α * x)) := by
    rw [Real.rpow_def_of_pos hd0]
    congr 1
    rw [hαdef]
    ring
  have hle : α * x / 17 ≤ Real.exp (α * x / 17) := by
    linarith [Real.add_one_le_exp (α * x / 17)]
  have hpow : (α * x / 17) ^ 17 ≤ Real.exp (α * x) := by
    calc (α * x / 17) ^ 17 ≤ (Real.exp (α * x / 17)) ^ 17 :=
          pow_le_pow_left₀ (by positivity) hle 17
      _ = Real.exp ((17 : ℕ) * (α * x / 17)) := (Real.exp_natCast_mul 17 _).symm
      _ = Real.exp (α * x) := by congr 1; push_cast; ring
  have hprod : (α / 17) ^ 17 * (x ^ 17 * Real.exp (-(α * x))) ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_right hpow (Real.exp_pos (-(α * x))).le
    have hexp : Real.exp (α * x) * Real.exp (-(α * x)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [hexp] at hmul
    have hlhs : (α / 17) ^ 17 * (x ^ 17 * Real.exp (-(α * x))) =
        (α * x / 17) ^ 17 * Real.exp (-(α * x)) := by
      rw [show α * x / 17 = (α / 17) * x by ring, mul_pow, mul_assoc]
    rw [hlhs]
    exact hmul
  have hα17 : 0 < (α / 17) ^ 17 := by positivity
  rw [hrpow]
  calc x ^ 17 * Real.exp (-(α * x))
      = ((α / 17) ^ 17)⁻¹ * ((α / 17) ^ 17 * (x ^ 17 * Real.exp (-(α * x)))) := by
        field_simp
    _ ≤ ((α / 17) ^ 17)⁻¹ * 1 := mul_le_mul_of_nonneg_left hprod (inv_nonneg.2 hα17.le)
    _ = (170 * c₀ / Real.log d) ^ 17 := by
        rw [mul_one, ← inv_pow, hαdef]
        congr 1
        field_simp
        ring

private lemma q4Maj_nonneg {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (c₀ : ℝ) (B : ℕ) (h W : V → ℝ) (T : Finset V) (k : ℕ) (z : V) :
    0 ≤ SCTransport.q4Maj G d c₀ B h W T k z := by
  unfold SCTransport.q4Maj
  refine mul_nonneg (mul_nonneg (by positivity) (by split_ifs <;> norm_num)) ?_
  exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun j _ => SCPos0.greenLen_nonneg G d j x z

private lemma q4Maj_mono_set {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (c₀ : ℝ) (B : ℕ) (h W : V → ℝ) {T₁ T₂ : Finset V}
    (hsub : T₁ ⊆ T₂) (k : ℕ) (z : V) :
    SCTransport.q4Maj G d c₀ B h W T₁ k z ≤ SCTransport.q4Maj G d c₀ B h W T₂ k z := by
  unfold SCTransport.q4Maj
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by positivity) (by split_ifs <;> norm_num))
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ =>
    Finset.sum_nonneg fun j _ => SCPos0.greenLen_nonneg G d j x z

/-- Scale comparison in the `V(z) ≤ 2 V₀(z)` regime: `R ≍ R₀(z)`. -/
private lemma scale_compare_caseB {d : ℕ} (hd : 2 ≤ d) {c₀ CF : ℝ} (hc₀ : 0 < c₀) (hCF : 0 ≤ CF)
    {v0 v : ℝ} (hv0 : 0 < v0) (hv01 : v0 ≤ 1) (hv0_le : v0 ≤ v) (hv_le : v ≤ 2 * v0)
    {k : ℕ} (hInd : v ≤ (d : ℝ) ^ (-((2 : ℝ) ^ k) / (10 * c₀)))
    (hFloor : (d : ℝ) ^ (-(CF * (2 : ℝ) ^ k)) ≤ v) :
    2 ^ k ≤ 16 * 2 ^ SCTransport.scIdx d c₀ v0 ∧
      (2 : ℝ) ^ SCTransport.scIdx d c₀ v0 ≤ (1 + 2 * c₀ * (1 + CF)) * (2 : ℝ) ^ k := by
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hd0 : (0 : ℝ) < d := by linarith
  set r0 := SCTransport.scIdx d c₀ v0 with hr0
  obtain ⟨hScLo, hScHi⟩ := SCTransport.scale_bounds hd hc₀ hv0 hv01
  rw [← hr0] at hScLo hScHi
  constructor
  · have hlt_rpow : (d : ℝ) ^ (-(2 * (2 : ℝ) ^ r0) / c₀) < (d : ℝ) ^ (-((2 : ℝ) ^ k) / (10 * c₀)) :=
      hScLo.trans_le (hv0_le.trans hInd)
    have hexp : -(2 * (2 : ℝ) ^ r0) / c₀ < -((2 : ℝ) ^ k) / (10 * c₀) :=
      (Real.rpow_lt_rpow_left_iff hd1).1 hlt_rpow
    have hmul : (-(2 * (2 : ℝ) ^ r0) / c₀) * (10 * c₀) < (-((2 : ℝ) ^ k) / (10 * c₀)) * (10 * c₀) :=
      mul_lt_mul_of_pos_right hexp (by positivity)
    have h2k_lt : (2 : ℝ) ^ k < 20 * (2 : ℝ) ^ r0 := by
      have hc0_ne : c₀ ≠ 0 := hc₀.ne'
      have e1 : -(2 * (2 : ℝ) ^ r0) / c₀ * (10 * c₀) = -20 * (2 : ℝ) ^ r0 := by field_simp; ring
      have e2 : -((2 : ℝ) ^ k) / (10 * c₀) * (10 * c₀) = -((2 : ℝ) ^ k) := by field_simp
      linarith
    have hnat : 2 ^ k < 2 ^ (r0 + 5) := by
      have hreal : ((2 ^ k : ℕ) : ℝ) < ((2 ^ (r0 + 5) : ℕ) : ℝ) := by
        push_cast
        rw [pow_add]
        have h2r0 : (0 : ℝ) < (2 : ℝ) ^ r0 := by positivity
        norm_num
        linarith
      exact_mod_cast hreal
    have hk_le : k ≤ r0 + 4 := by
      have : k < r0 + 5 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 hnat
      omega
    calc 2 ^ k ≤ 2 ^ (r0 + 4) := Nat.pow_le_pow_right (by norm_num) hk_le
      _ = 16 * 2 ^ r0 := by rw [pow_add]; ring
  · set M : ℝ := 1 + 2 * c₀ * (1 + CF)
    have h2k_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have hM1 : 1 ≤ M := by simp only [M]; nlinarith
    have hM2c : 2 * c₀ ≤ M := by simp only [M]; nlinarith
    have hM2cF : 2 * c₀ * CF ≤ M := by simp only [M]; nlinarith
    rcases Nat.eq_zero_or_pos r0 with hr0_zero | hr0_pos
    · rw [hr0_zero, pow_zero]
      nlinarith
    · by_cases hsmall : (2 : ℝ) ^ r0 ≤ 2 * c₀
      · calc (2 : ℝ) ^ r0 ≤ 2 * c₀ := hsmall
          _ ≤ M := hM2c
          _ ≤ M * (2 : ℝ) ^ k := le_mul_of_one_le_right (by linarith) h2k_ge1
      · rw [not_le] at hsmall
        have hupper := hScHi hr0_pos
        have hchain : (d : ℝ) ^ (-(CF * (2 : ℝ) ^ k)) ≤
            (d : ℝ) ^ (1 + -((2 : ℝ) ^ r0) / c₀) := by
          calc (d : ℝ) ^ (-(CF * (2 : ℝ) ^ k)) ≤ v := hFloor
            _ ≤ 2 * v0 := hv_le
            _ ≤ (d : ℝ) * (d : ℝ) ^ (-((2 : ℝ) ^ r0) / c₀) :=
                mul_le_mul (by exact_mod_cast hd) hupper hv0.le hd0.le
            _ = (d : ℝ) ^ (1 : ℝ) * (d : ℝ) ^ (-((2 : ℝ) ^ r0) / c₀) := by rw [Real.rpow_one]
            _ = (d : ℝ) ^ (1 + -((2 : ℝ) ^ r0) / c₀) := (Real.rpow_add hd0 _ _).symm
        have hexp : -(CF * (2 : ℝ) ^ k) ≤ 1 + -((2 : ℝ) ^ r0) / c₀ :=
          (Real.rpow_le_rpow_left_iff hd1).1 hchain
        have hhalf : 1 + -((2 : ℝ) ^ r0) / c₀ ≤ -((2 : ℝ) ^ r0) / (2 * c₀) := by
          have h1 : 2 < (2 : ℝ) ^ r0 / c₀ := (lt_div_iff₀ hc₀).2 hsmall
          have e : -((2 : ℝ) ^ r0) / (2 * c₀) - (1 + -((2 : ℝ) ^ r0) / c₀) =
              ((2 : ℝ) ^ r0 / c₀ - 2) / 2 := by field_simp; ring
          linarith
        have hcomb : (2 : ℝ) ^ r0 / (2 * c₀) ≤ CF * (2 : ℝ) ^ k := by
          have : -(CF * (2 : ℝ) ^ k) ≤ -((2 : ℝ) ^ r0) / (2 * c₀) := hexp.trans hhalf
          have e : -((2 : ℝ) ^ r0) / (2 * c₀) = -((2 : ℝ) ^ r0 / (2 * c₀)) := neg_div _ _
          linarith
        have hfin : (2 : ℝ) ^ r0 ≤ (2 * c₀ * CF) * (2 : ℝ) ^ k := by
          have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * c₀)).1 hcomb
          linarith
        exact hfin.trans (mul_le_mul_of_nonneg_right hM2cF (by positivity))

/-- Term 1 (`posE`) of [Q6-T2] (proof/transport.md:110-115). -/
private lemma q6_t2_term1 {d : ℕ} (hd : 2 ≤ d) {K C₂ c₀ Cv0 Cv Cq4b CF : ℝ} {B : ℕ}
    (hK : 0 < K) (hC₂ : 0 ≤ C₂) (hc₀ : 0 < c₀) (hCv0 : 1 ≤ Cv0)
    (hCq4b : 0 ≤ Cq4b) (hCF : 0 ≤ CF)
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d + 1) {h W : V → ℝ} (hW : ∀ x, 0 ≤ W x)
    (hV0_bnd : ∀ x, (Fintype.card V : ℝ)⁻¹ ≤ SCTransport.V0 G d h x ∧ SCTransport.V0 G d h x ≤ 1)
    (hE_le : ∀ x, SCPos0.posE G d x ≤ Cv0 * SCTransport.V0 G d h x)
    (hV_ge : ∀ x, SCTransport.V0 G d h x ≤ SCTransport.Vfun G d h W x)
    (hSop_l1 : ∑ x, SCTransport.Sop G d W x ≤ Cv * ∑ x, W x)
    (A : Finset V) (S : Finset ℕ)
    (hQ4b : ∀ k z, SCTransport.q4Maj G d c₀ B h W (SCTransport.retSet G d K c₀ h W A k) k z ≤
      Cq4b * K * ((1 / 2 : ℝ)) ^ k)
    (hQ4f : ∀ k z, 0 < SCTransport.q4Maj G d c₀ B h W (SCTransport.srcSet G d c₀ h W A k) k z →
      (d : ℝ) ^ (-(CF * (2 : ℝ) ^ k)) ≤ SCTransport.Vfun G d h W z)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (R : PosRows ι V)
    (hshift : RowsShift G R) (hS : ∀ i, R.sc i ∈ S)
    (hwq : ∀ k ∈ S, ∀ z, orgScWt R k z ≤
      C₂ * SCTransport.q4Maj G d c₀ B h W (SCTransport.retSet G d K c₀ h W A k) k z) :
    ∑ i, R.wt i * SCPos0.posE G d (R.sorg i) ≤
      ((d : ℝ) ^ 2 + 4) * (2 * C₂ * Cq4b * K * Cv0 * Cv * (∑ x, W x) +
        C₂ * (1 + 2 * c₀ * (1 + CF)) * ∑ x ∈ A, hFix G d c₀ (16 * B) h x) := by
  set Cj : ℕ := 16 * B with hCjdef
  set M : ℝ := 1 + 2 * c₀ * (1 + CF) with hMdef
  have hM0 : 0 ≤ M := by positivity
  have hshiftE : ∀ i, SCPos0.posE G d (R.sorg i) ≤
      ((d : ℝ) ^ 2 + 4) * SCPos0.posE G d (R.org i) := by
    intro i
    rcases (hshift i).2 with heq | hadj
    · rw [heq]
      exact le_mul_of_one_le_left (SCPos0.posE_nonneg G d _) (by nlinarith)
    · exact posE_adj_le hd G hdeg hadj
  have hgrp : ∑ i, R.wt i * SCPos0.posE G d (R.sorg i) ≤
      ((d : ℝ) ^ 2 + 4) * ∑ z : V, (∑ k ∈ S, orgScWt R k z) * SCPos0.posE G d z := by
    calc ∑ i, R.wt i * SCPos0.posE G d (R.sorg i)
        ≤ ∑ i, R.wt i * (((d : ℝ) ^ 2 + 4) * SCPos0.posE G d (R.org i)) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hshiftE i) (hshift i).1
      _ = ((d : ℝ) ^ 2 + 4) * ∑ i, R.wt i * SCPos0.posE G d (R.org i) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = ((d : ℝ) ^ 2 + 4) * ∑ k ∈ S, ∑ z : V, orgScWt R k z * SCPos0.posE G d z := by
          congr 1; exact sum_rows_by_sc_org S R hS (fun _ z => SCPos0.posE G d z)
      _ = ((d : ℝ) ^ 2 + 4) * ∑ z : V, (∑ k ∈ S, orgScWt R k z) * SCPos0.posE G d z := by
          congr 1; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun z _ => (Finset.sum_mul _ _ _).symm
  set Pz : V → Prop := fun z => SCTransport.Vfun G d h W z ≤ 2 * SCTransport.V0 G d h z
  have hsplitz : ∑ z : V, (∑ k ∈ S, orgScWt R k z) * SCPos0.posE G d z =
      (∑ z ∈ univ.filter (fun z => ¬ Pz z), (∑ k ∈ S, orgScWt R k z) * SCPos0.posE G d z) +
      (∑ z ∈ univ.filter Pz, (∑ k ∈ S, orgScWt R k z) * SCPos0.posE G d z) := by
    rw [add_comm]
    exact (Finset.sum_filter_add_sum_filter_not univ Pz _).symm
  have hCaseA : ∑ z ∈ univ.filter (fun z => ¬ Pz z),
      (∑ k ∈ S, orgScWt R k z) * SCPos0.posE G d z ≤
      2 * C₂ * Cq4b * K * Cv0 * Cv * ∑ x, W x := by
    have hwt_z : ∀ z : V, ∑ k ∈ S, orgScWt R k z ≤ 2 * C₂ * Cq4b * K := by
      intro z
      calc ∑ k ∈ S, orgScWt R k z
          ≤ ∑ k ∈ S, C₂ * SCTransport.q4Maj G d c₀ B h W
              (SCTransport.retSet G d K c₀ h W A k) k z :=
            Finset.sum_le_sum fun k hk => hwq k hk z
        _ ≤ ∑ k ∈ S, C₂ * (Cq4b * K * ((1 / 2 : ℝ)) ^ k) :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hQ4b k z) hC₂
        _ = C₂ * Cq4b * K * ∑ k ∈ S, ((1 / 2 : ℝ)) ^ k := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
        _ ≤ C₂ * Cq4b * K * 2 :=
            mul_le_mul_of_nonneg_left (sum_half_pow_finset_le_two S) (by positivity)
        _ = 2 * C₂ * Cq4b * K := by ring
    have he_le_Sop : ∀ z ∈ univ.filter (fun z => ¬ Pz z),
        SCPos0.posE G d z ≤ Cv0 * SCTransport.Sop G d W z := by
      intro z hz
      have hgt : 2 * SCTransport.V0 G d h z < SCTransport.Vfun G d h W z :=
        not_le.1 (Finset.mem_filter.1 hz).2
      have hV_le : SCTransport.Vfun G d h W z ≤ SCTransport.V0 G d h z + SCTransport.Sop G d W z :=
        min_le_right _ _
      exact (hE_le z).trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
    calc ∑ z ∈ univ.filter (fun z => ¬ Pz z), (∑ k ∈ S, orgScWt R k z) * SCPos0.posE G d z
        ≤ ∑ z ∈ univ.filter (fun z => ¬ Pz z),
            (2 * C₂ * Cq4b * K) * (Cv0 * SCTransport.Sop G d W z) :=
          Finset.sum_le_sum fun z hz => mul_le_mul (hwt_z z) (he_le_Sop z hz)
            (SCPos0.posE_nonneg G d z) (by positivity)
      _ = (2 * C₂ * Cq4b * K * Cv0) * ∑ z ∈ univ.filter (fun z => ¬ Pz z),
            SCTransport.Sop G d W z := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by ring
      _ ≤ (2 * C₂ * Cq4b * K * Cv0) * ∑ z : V, SCTransport.Sop G d W z :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_univ_sum_of_nonneg (SCTransport.vb_Sop_nonneg G d hW)) (by positivity)
      _ ≤ (2 * C₂ * Cq4b * K * Cv0) * (Cv * ∑ x, W x) :=
          mul_le_mul_of_nonneg_left hSop_l1 (by positivity)
      _ = 2 * C₂ * Cq4b * K * Cv0 * Cv * ∑ x, W x := by ring
  have hCaseB : ∑ z ∈ univ.filter Pz, (∑ k ∈ S, orgScWt R k z) * SCPos0.posE G d z ≤
      C₂ * M * ∑ x ∈ A, hFix G d c₀ Cj h x := by
    have hz_bound : ∀ z ∈ univ.filter Pz,
        (∑ k ∈ S, orgScWt R k z) * SCPos0.posE G d z ≤
          (C₂ * M) * (SCPos0.posE G d z / (2 : ℝ) ^ r0Idx G d c₀ h z *
            ∑ x ∈ A, ∑ j ∈ range (Cj * 2 ^ r0Idx G d c₀ h z + 1), greenLen G d j x z) := by
      intro z hz
      have hPz : SCTransport.Vfun G d h W z ≤ 2 * SCTransport.V0 G d h z :=
        (Finset.mem_filter.1 hz).2
      have hV0_pos : 0 < SCTransport.V0 G d h z := by
        have hcard : (0 : ℝ) < Fintype.card V := by exact_mod_cast (Fintype.card_pos_iff.2 ⟨z⟩)
        exact lt_of_lt_of_le (inv_pos.2 hcard) (hV0_bnd z).1
      have hk_bound : ∀ k ∈ S, orgScWt R k z ≤
          C₂ * M * ((2 : ℝ) ^ r0Idx G d c₀ h z)⁻¹ *
            ∑ x ∈ SCTransport.retSet G d K c₀ h W A k,
              ∑ j ∈ range (Cj * 2 ^ r0Idx G d c₀ h z + 1), greenLen G d j x z := by
        intro k hk
        have hq := hwq k hk z
        set Tk := SCTransport.retSet G d K c₀ h W A k
        by_cases hqpos : 0 < SCTransport.q4Maj G d c₀ B h W Tk k z
        · have hInd := SCTransport.Q4OAux.ind_of_q4Maj_pos hqpos
          have hqpos_src : 0 < SCTransport.q4Maj G d c₀ B h W
              (SCTransport.srcSet G d c₀ h W A k) k z :=
            hqpos.trans_le (q4Maj_mono_set G d c₀ B h W Finset.sdiff_subset k z)
          obtain ⟨h2k_le, hr0_le⟩ := scale_compare_caseB hd hc₀ hCF hV0_pos (hV0_bnd z).2
            (hV_ge z) hPz hInd (hQ4f k z hqpos_src)
          have hinv_le : ((2 : ℝ) ^ k)⁻¹ ≤ M * ((2 : ℝ) ^ r0Idx G d c₀ h z)⁻¹ := by
            rw [inv_eq_one_div, inv_eq_one_div, mul_one_div,
              div_le_div_iff₀ (by positivity) (by positivity)]
            simpa [r0Idx] using hr0_le
          have hrange_sub : range (B * 2 ^ k + 1) ⊆ range (Cj * 2 ^ r0Idx G d c₀ h z + 1) := by
            refine Finset.range_mono ?_
            have hmul : B * 2 ^ k ≤ Cj * 2 ^ r0Idx G d c₀ h z := by
              rw [hCjdef, mul_comm 16 B, mul_assoc]
              exact Nat.mul_le_mul_left B (by simpa [r0Idx] using h2k_le)
            omega
          have hsum_le : ∑ x ∈ Tk, ∑ j ∈ range (B * 2 ^ k + 1), greenLen G d j x z ≤
              ∑ x ∈ Tk, ∑ j ∈ range (Cj * 2 ^ r0Idx G d c₀ h z + 1), greenLen G d j x z :=
            Finset.sum_le_sum fun x _ => Finset.sum_le_sum_of_subset_of_nonneg hrange_sub
              fun j _ _ => SCPos0.greenLen_nonneg G d j x z
          have hq_le : SCTransport.q4Maj G d c₀ B h W Tk k z ≤
              M * ((2 : ℝ) ^ r0Idx G d c₀ h z)⁻¹ *
                ∑ x ∈ Tk, ∑ j ∈ range (Cj * 2 ^ r0Idx G d c₀ h z + 1), greenLen G d j x z := by
            unfold SCTransport.q4Maj
            have hi : (if SCTransport.Vfun G d h W z ≤
                (d : ℝ) ^ (-((2 : ℝ) ^ k) / (10 * c₀)) then (1 : ℝ) else 0) ≤ 1 := by
              rw [if_pos hInd]
            have hsum0 : 0 ≤ ∑ x ∈ Tk, ∑ j ∈ range (B * 2 ^ k + 1), greenLen G d j x z :=
              Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun j _ =>
                SCPos0.greenLen_nonneg G d j x z
            calc ((2 : ℝ) ^ k)⁻¹ * (if SCTransport.Vfun G d h W z ≤
                    (d : ℝ) ^ (-((2 : ℝ) ^ k) / (10 * c₀)) then (1 : ℝ) else 0) *
                  ∑ x ∈ Tk, ∑ j ∈ range (B * 2 ^ k + 1), greenLen G d j x z
                ≤ ((2 : ℝ) ^ k)⁻¹ * 1 *
                    ∑ x ∈ Tk, ∑ j ∈ range (B * 2 ^ k + 1), greenLen G d j x z :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi (by positivity)) hsum0
              _ = ((2 : ℝ) ^ k)⁻¹ *
                    ∑ x ∈ Tk, ∑ j ∈ range (B * 2 ^ k + 1), greenLen G d j x z := by ring
              _ ≤ (M * ((2 : ℝ) ^ r0Idx G d c₀ h z)⁻¹) *
                    ∑ x ∈ Tk, ∑ j ∈ range (Cj * 2 ^ r0Idx G d c₀ h z + 1), greenLen G d j x z :=
                  mul_le_mul hinv_le hsum_le hsum0 (by positivity)
          exact hq.trans ((mul_le_mul_of_nonneg_left hq_le hC₂).trans (le_of_eq (by ring)))
        · have hq0 : SCTransport.q4Maj G d c₀ B h W Tk k z = 0 :=
            le_antisymm (not_lt.1 hqpos) (q4Maj_nonneg G d c₀ B h W Tk k z)
          rw [hq0, mul_zero] at hq
          exact hq.trans (mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ =>
            Finset.sum_nonneg fun j _ => SCPos0.greenLen_nonneg G d j x z))
      have hsumk : ∑ k ∈ S, orgScWt R k z ≤
          C₂ * M * ((2 : ℝ) ^ r0Idx G d c₀ h z)⁻¹ *
            ∑ x ∈ A, ∑ j ∈ range (Cj * 2 ^ r0Idx G d c₀ h z + 1), greenLen G d j x z := by
        calc ∑ k ∈ S, orgScWt R k z
            ≤ ∑ k ∈ S, C₂ * M * ((2 : ℝ) ^ r0Idx G d c₀ h z)⁻¹ *
                ∑ x ∈ SCTransport.retSet G d K c₀ h W A k,
                  ∑ j ∈ range (Cj * 2 ^ r0Idx G d c₀ h z + 1), greenLen G d j x z :=
              Finset.sum_le_sum hk_bound
          _ = C₂ * M * ((2 : ℝ) ^ r0Idx G d c₀ h z)⁻¹ *
                ∑ k ∈ S, ∑ x ∈ SCTransport.retSet G d K c₀ h W A k,
                  ∑ j ∈ range (Cj * 2 ^ r0Idx G d c₀ h z + 1), greenLen G d j x z :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ C₂ * M * ((2 : ℝ) ^ r0Idx G d c₀ h z)⁻¹ *
                ∑ x ∈ A, ∑ j ∈ range (Cj * 2 ^ r0Idx G d c₀ h z + 1), greenLen G d j x z :=
              mul_le_mul_of_nonneg_left
                (sum_retSet_le_setA G K c₀ h W A S _ fun x _ =>
                  Finset.sum_nonneg fun j _ => SCPos0.greenLen_nonneg G d j x z)
                (by positivity)
      calc (∑ k ∈ S, orgScWt R k z) * SCPos0.posE G d z
          ≤ (C₂ * M * ((2 : ℝ) ^ r0Idx G d c₀ h z)⁻¹ *
              ∑ x ∈ A, ∑ j ∈ range (Cj * 2 ^ r0Idx G d c₀ h z + 1), greenLen G d j x z) *
              SCPos0.posE G d z :=
            mul_le_mul_of_nonneg_right hsumk (SCPos0.posE_nonneg G d z)
        _ = (C₂ * M) * (SCPos0.posE G d z / (2 : ℝ) ^ r0Idx G d c₀ h z *
              ∑ x ∈ A, ∑ j ∈ range (Cj * 2 ^ r0Idx G d c₀ h z + 1), greenLen G d j x z) := by
            rw [div_eq_mul_inv]; ring
    calc ∑ z ∈ univ.filter Pz, (∑ k ∈ S, orgScWt R k z) * SCPos0.posE G d z
        ≤ ∑ z ∈ univ.filter Pz,
            (C₂ * M) * (SCPos0.posE G d z / (2 : ℝ) ^ r0Idx G d c₀ h z *
              ∑ x ∈ A, ∑ j ∈ range (Cj * 2 ^ r0Idx G d c₀ h z + 1), greenLen G d j x z) :=
          Finset.sum_le_sum hz_bound
      _ = (C₂ * M) * ∑ z ∈ univ.filter Pz,
            SCPos0.posE G d z / (2 : ℝ) ^ r0Idx G d c₀ h z *
              ∑ x ∈ A, ∑ j ∈ range (Cj * 2 ^ r0Idx G d c₀ h z + 1), greenLen G d j x z :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (C₂ * M) * ∑ z : V,
            SCPos0.posE G d z / (2 : ℝ) ^ r0Idx G d c₀ h z *
              ∑ x ∈ A, ∑ j ∈ range (Cj * 2 ^ r0Idx G d c₀ h z + 1), greenLen G d j x z :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_univ_sum_of_nonneg fun z =>
              mul_nonneg (div_nonneg (SCPos0.posE_nonneg G d z) (by positivity))
                (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun j _ =>
                  SCPos0.greenLen_nonneg G d j x z))
            (by positivity)
      _ = C₂ * M * ∑ x ∈ A, hFix G d c₀ Cj h x := by
          congr 1
          trans ∑ z : V, ∑ x ∈ A, SCPos0.posE G d z / (2 : ℝ) ^ r0Idx G d c₀ h z *
              ∑ j ∈ range (Cj * 2 ^ r0Idx G d c₀ h z + 1), greenLen G d j x z
          · exact Finset.sum_congr rfl fun z _ => Finset.mul_sum _ _ _
          · rw [Finset.sum_comm]; rfl
  refine hgrp.trans ?_
  rw [hsplitz]
  exact mul_le_mul_of_nonneg_left (add_le_add hCaseA hCaseB) (by positivity)

/-- Term 2 (`d^{-l}`) of [Q6-T2] (proof/transport.md:107-109). -/
private lemma q6_t2_term2 {d : ℕ} (hd : 2 ≤ d) {K C₂ c₀ : ℝ} {B Cl CL : ℕ}
    (hC₂ : 0 ≤ C₂) (hc₀ : 0 < c₀)
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d + 1) {h W : V → ℝ}
    (hV_bnd : ∀ x, 0 < SCTransport.Vfun G d h W x ∧ SCTransport.Vfun G d h W x ≤ 1)
    (A : Finset V) (S : Finset ℕ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (R : PosRows ι V)
    (hshift : RowsShift G R) (hS : ∀ i, R.sc i ∈ S)
    (hwq : ∀ k ∈ S, ∀ z, orgScWt R k z ≤
      C₂ * SCTransport.q4Maj G d c₀ B h W (SCTransport.retSet G d K c₀ h W A k) k z)
    (hlen : LenC2 c₀ Cl CL R) :
    ∑ i, R.wt i * ((d : ℝ)⁻¹) ^ R.len i ≤
      (d : ℝ) ^ Cl * C₂ * (2 * ((B : ℝ) + 1)) * ∑ x ∈ A, SCTransport.Vfun G d h W x := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hpt2 : ∀ i, ((d : ℝ)⁻¹) ^ R.len i ≤
      (d : ℝ) ^ Cl * (d : ℝ) ^ (-(2 * (2 : ℝ) ^ R.sc i) / c₀) := fun i =>
    pow_inv_le_of_lenC2 hd (hlen i).1
  have hq4_sum : ∀ k ∈ S, ∑ z : V, SCTransport.q4Maj G d c₀ B h W
      (SCTransport.retSet G d K c₀ h W A k) k z ≤
      2 * ((B : ℝ) + 1) * ((SCTransport.retSet G d K c₀ h W A k).card : ℝ) := by
    intro k _
    set Tk := SCTransport.retSet G d K c₀ h W A k
    have hdrop : ∀ z, SCTransport.q4Maj G d c₀ B h W Tk k z ≤
        ((2 : ℝ) ^ k)⁻¹ * ∑ x ∈ Tk, ∑ j ∈ range (B * 2 ^ k + 1), greenLen G d j x z := by
      intro z
      unfold SCTransport.q4Maj
      have hi : (if SCTransport.Vfun G d h W z ≤
          (d : ℝ) ^ (-((2 : ℝ) ^ k) / (10 * c₀)) then (1 : ℝ) else 0) ≤ 1 := by
        split_ifs <;> norm_num
      have hsum0 : 0 ≤ ∑ x ∈ Tk, ∑ j ∈ range (B * 2 ^ k + 1), greenLen G d j x z :=
        Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun j _ =>
          SCPos0.greenLen_nonneg G d j x z
      calc ((2 : ℝ) ^ k)⁻¹ * (if SCTransport.Vfun G d h W z ≤
              (d : ℝ) ^ (-((2 : ℝ) ^ k) / (10 * c₀)) then (1 : ℝ) else 0) *
            ∑ x ∈ Tk, ∑ j ∈ range (B * 2 ^ k + 1), greenLen G d j x z
          ≤ ((2 : ℝ) ^ k)⁻¹ * 1 *
              ∑ x ∈ Tk, ∑ j ∈ range (B * 2 ^ k + 1), greenLen G d j x z :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi (by positivity)) hsum0
        _ = _ := by ring
    calc ∑ z : V, SCTransport.q4Maj G d c₀ B h W Tk k z
        ≤ ∑ z : V, ((2 : ℝ) ^ k)⁻¹ * ∑ x ∈ Tk, ∑ j ∈ range (B * 2 ^ k + 1), greenLen G d j x z :=
          Finset.sum_le_sum fun z _ => hdrop z
      _ = ((2 : ℝ) ^ k)⁻¹ * ∑ x ∈ Tk, ∑ j ∈ range (B * 2 ^ k + 1), ∑ z : V, greenLen G d j x z := by
          rw [← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ ≤ ((2 : ℝ) ^ k)⁻¹ * ∑ x ∈ Tk, ∑ j ∈ range (B * 2 ^ k + 1), (2 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ =>
            Finset.sum_le_sum fun j _ => rowsum_greenLen_le_two hd G hdeg j x) (by positivity)
      _ = ((2 : ℝ) ^ k)⁻¹ * ((Tk.card : ℝ) * (((B : ℝ) * (2 : ℝ) ^ k + 1) * 2)) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          ring
      _ ≤ 2 * ((B : ℝ) + 1) * (Tk.card : ℝ) := by
          have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
          have hinv1 : ((2 : ℝ) ^ k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
          have h2k_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
          have heq : ((2 : ℝ) ^ k)⁻¹ * ((Tk.card : ℝ) * (((B : ℝ) * (2 : ℝ) ^ k + 1) * 2)) =
              2 * (Tk.card : ℝ) * ((B : ℝ) + ((2 : ℝ) ^ k)⁻¹) := by field_simp
          rw [heq]
          have htc : (0 : ℝ) ≤ Tk.card := Nat.cast_nonneg _
          nlinarith
  have hcard_le : ∀ k ∈ S, (d : ℝ) ^ (-(2 * (2 : ℝ) ^ k) / c₀) *
      ((SCTransport.retSet G d K c₀ h W A k).card : ℝ) ≤
      ∑ x ∈ SCTransport.retSet G d K c₀ h W A k, SCTransport.Vfun G d h W x := by
    intro k _
    rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun x hx => ?_
    have hxsrc : x ∈ SCTransport.srcSet G d c₀ h W A k := (Finset.mem_sdiff.1 hx).1
    have hxk : SCTransport.scIdx d c₀ (SCTransport.Vfun G d h W x) = k :=
      (Finset.mem_filter.1 hxsrc).2
    have hsc := (SCTransport.scale_bounds hd hc₀ (hV_bnd x).1 (hV_bnd x).2).1
    rw [hxk] at hsc
    exact hsc.le
  calc ∑ i, R.wt i * ((d : ℝ)⁻¹) ^ R.len i
      ≤ ∑ i, R.wt i * ((d : ℝ) ^ Cl * (d : ℝ) ^ (-(2 * (2 : ℝ) ^ R.sc i) / c₀)) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hpt2 i) (hshift i).1
    _ = (d : ℝ) ^ Cl * ∑ i, R.wt i * (d : ℝ) ^ (-(2 * (2 : ℝ) ^ R.sc i) / c₀) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    _ = (d : ℝ) ^ Cl * ∑ k ∈ S, ∑ z : V, orgScWt R k z *
          (d : ℝ) ^ (-(2 * (2 : ℝ) ^ k) / c₀) := by
        congr 1
        exact sum_rows_by_sc_org S R hS (fun k _ => (d : ℝ) ^ (-(2 * (2 : ℝ) ^ k) / c₀))
    _ = (d : ℝ) ^ Cl * ∑ k ∈ S, (d : ℝ) ^ (-(2 * (2 : ℝ) ^ k) / c₀) *
          ∑ z : V, orgScWt R k z := by
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun z _ => mul_comm _ _
    _ ≤ (d : ℝ) ^ Cl * ∑ k ∈ S, (d : ℝ) ^ (-(2 * (2 : ℝ) ^ k) / c₀) *
          (C₂ * (2 * ((B : ℝ) + 1) * ((SCTransport.retSet G d K c₀ h W A k).card : ℝ))) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk =>
          mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos hd0 _).le) (pow_nonneg hd0.le Cl)
        calc ∑ z : V, orgScWt R k z
            ≤ ∑ z : V, C₂ * SCTransport.q4Maj G d c₀ B h W
                (SCTransport.retSet G d K c₀ h W A k) k z :=
              Finset.sum_le_sum fun z _ => hwq k hk z
          _ = C₂ * ∑ z : V, SCTransport.q4Maj G d c₀ B h W
                (SCTransport.retSet G d K c₀ h W A k) k z := (Finset.mul_sum _ _ _).symm
          _ ≤ C₂ * (2 * ((B : ℝ) + 1) * ((SCTransport.retSet G d K c₀ h W A k).card : ℝ)) :=
              mul_le_mul_of_nonneg_left (hq4_sum k hk) hC₂
    _ = (d : ℝ) ^ Cl * C₂ * (2 * ((B : ℝ) + 1)) *
          ∑ k ∈ S, (d : ℝ) ^ (-(2 * (2 : ℝ) ^ k) / c₀) *
            ((SCTransport.retSet G d K c₀ h W A k).card : ℝ) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ ≤ (d : ℝ) ^ Cl * C₂ * (2 * ((B : ℝ) + 1)) *
          ∑ k ∈ S, ∑ x ∈ SCTransport.retSet G d K c₀ h W A k, SCTransport.Vfun G d h W x :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcard_le) (by positivity)
    _ ≤ (d : ℝ) ^ Cl * C₂ * (2 * ((B : ℝ) + 1)) * ∑ x ∈ A, SCTransport.Vfun G d h W x :=
        mul_le_mul_of_nonneg_left
          (sum_retSet_le_setA G K c₀ h W A S _ fun x _ => (hV_bnd x).1.le) (by positivity)

/-- Term 3 (`(1 + l)^{12} V₀²`) of [Q6-T2] (proof/transport.md:108-110). -/
private lemma q6_t2_term3 {d : ℕ} (hd : 2 ≤ d) {K C₂ c₀ Cv : ℝ} {B Cl CL : ℕ}
    (hC₂ : 0 ≤ C₂) (hc₀ : 0 < c₀) (hCv : 1 ≤ Cv)
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {h W : V → ℝ}
    (hV0_nonneg : ∀ x, 0 ≤ SCTransport.V0 G d h x)
    (hV_bnd : ∀ x, 0 < SCTransport.Vfun G d h W x ∧ SCTransport.V0 G d h x ≤ SCTransport.Vfun G d h W x)
    (hV_G : ∀ j x, ∑ y, greenLen G d j x y * SCTransport.Vfun G d h W y ≤
      Cv * (1 + (j : ℝ)) ^ 5 * SCTransport.Vfun G d h W x)
    (hV_adj : ∀ x y, G.Adj x y → SCTransport.Vfun G d h W x ≤ Cv * SCTransport.Vfun G d h W y)
    (A : Finset V) (S : Finset ℕ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (R : PosRows ι V)
    (hshift : RowsShift G R) (hS : ∀ i, R.sc i ∈ S)
    (hwq : ∀ k ∈ S, ∀ z, orgScWt R k z ≤
      C₂ * SCTransport.q4Maj G d c₀ B h W (SCTransport.retSet G d K c₀ h W A k) k z)
    (hlen : LenC2 c₀ Cl CL R) :
    ∑ i, R.wt i * ((1 + (R.len i : ℝ)) ^ 12 * SCTransport.V0 G d h (R.sorg i) ^ 2) ≤
      (1 + (CL : ℝ)) ^ 12 * Cv ^ 2 * (C₂ * Cv * ((B : ℝ) + 1) ^ 6 *
        (170 * c₀ / Real.log d) ^ 17) * ∑ x ∈ A, SCTransport.Vfun G d h W x := by
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hd0 : (0 : ℝ) < d := by linarith
  have hlog : 0 < Real.log d := Real.log_pos hd1
  set M17 : ℝ := (170 * c₀ / Real.log d) ^ 17
  have hM17_0 : 0 ≤ M17 := by positivity
  have hpt3 : ∀ i, (1 + (R.len i : ℝ)) ^ 12 * SCTransport.V0 G d h (R.sorg i) ^ 2 ≤
      (1 + (CL : ℝ)) ^ 12 * Cv ^ 2 * ((2 : ℝ) ^ R.sc i) ^ 12 *
        SCTransport.Vfun G d h W (R.org i) ^ 2 := by
    intro i
    have h2k_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ R.sc i := one_le_pow₀ (by norm_num)
    have hl_ub : (R.len i : ℝ) ≤ (CL : ℝ) * (2 : ℝ) ^ R.sc i := by exact_mod_cast (hlen i).2
    have h1l : 1 + (R.len i : ℝ) ≤ (1 + (CL : ℝ)) * (2 : ℝ) ^ R.sc i := by nlinarith
    have h1l12 : (1 + (R.len i : ℝ)) ^ 12 ≤ (1 + (CL : ℝ)) ^ 12 * ((2 : ℝ) ^ R.sc i) ^ 12 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) h1l 12
    have hV_shift : SCTransport.Vfun G d h W (R.sorg i) ≤
        Cv * SCTransport.Vfun G d h W (R.org i) := by
      rcases (hshift i).2 with heq | hadj
      · rw [heq]; nlinarith [(hV_bnd (R.org i)).1]
      · exact hV_adj (R.sorg i) (R.org i) hadj.symm
    have hV0_le : SCTransport.V0 G d h (R.sorg i) ≤ Cv * SCTransport.Vfun G d h W (R.org i) :=
      (hV_bnd (R.sorg i)).2.trans hV_shift
    have hV0_sq : SCTransport.V0 G d h (R.sorg i) ^ 2 ≤
        Cv ^ 2 * SCTransport.Vfun G d h W (R.org i) ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (hV0_nonneg (R.sorg i)) hV0_le 2
    calc (1 + (R.len i : ℝ)) ^ 12 * SCTransport.V0 G d h (R.sorg i) ^ 2
        ≤ ((1 + (CL : ℝ)) ^ 12 * ((2 : ℝ) ^ R.sc i) ^ 12) *
            (Cv ^ 2 * SCTransport.Vfun G d h W (R.org i) ^ 2) :=
          mul_le_mul h1l12 hV0_sq (sq_nonneg _) (by positivity)
      _ = (1 + (CL : ℝ)) ^ 12 * Cv ^ 2 * ((2 : ℝ) ^ R.sc i) ^ 12 *
            SCTransport.Vfun G d h W (R.org i) ^ 2 := by ring
  have hscale3 : ∀ k ∈ S, ((2 : ℝ) ^ k) ^ 12 *
      ∑ z : V, orgScWt R k z * SCTransport.Vfun G d h W z ^ 2 ≤
      (C₂ * Cv * ((B : ℝ) + 1) ^ 6 * M17) *
        ∑ x ∈ SCTransport.retSet G d K c₀ h W A k, SCTransport.Vfun G d h W x := by
    intro k hk
    set Tk := SCTransport.retSet G d K c₀ h W A k
    have h2k_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hqV2 : ∀ z : V, SCTransport.q4Maj G d c₀ B h W Tk k z * SCTransport.Vfun G d h W z ^ 2 ≤
        ((2 : ℝ) ^ k)⁻¹ * (d : ℝ) ^ (-((2 : ℝ) ^ k) / (10 * c₀)) *
          ((∑ x ∈ Tk, ∑ j ∈ range (B * 2 ^ k + 1), greenLen G d j x z) *
            SCTransport.Vfun G d h W z) := by
      intro z
      unfold SCTransport.q4Maj
      by_cases hcond : SCTransport.Vfun G d h W z ≤ (d : ℝ) ^ (-((2 : ℝ) ^ k) / (10 * c₀))
      · rw [if_pos hcond, mul_one]
        have hV2 : SCTransport.Vfun G d h W z ^ 2 ≤
            (d : ℝ) ^ (-((2 : ℝ) ^ k) / (10 * c₀)) * SCTransport.Vfun G d h W z := by
          rw [sq]
          exact mul_le_mul_of_nonneg_right hcond (hV_bnd z).1.le
        have hsum0 : 0 ≤ ∑ x ∈ Tk, ∑ j ∈ range (B * 2 ^ k + 1), greenLen G d j x z :=
          Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun j _ =>
            SCPos0.greenLen_nonneg G d j x z
        calc ((2 : ℝ) ^ k)⁻¹ *
              (∑ x ∈ Tk, ∑ j ∈ range (B * 2 ^ k + 1), greenLen G d j x z) *
              SCTransport.Vfun G d h W z ^ 2
            ≤ ((2 : ℝ) ^ k)⁻¹ *
                (∑ x ∈ Tk, ∑ j ∈ range (B * 2 ^ k + 1), greenLen G d j x z) *
                ((d : ℝ) ^ (-((2 : ℝ) ^ k) / (10 * c₀)) * SCTransport.Vfun G d h W z) :=
              mul_le_mul_of_nonneg_left hV2 (mul_nonneg (by positivity) hsum0)
          _ = _ := by ring
      · rw [if_neg hcond, mul_zero, zero_mul, zero_mul]
        exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_pos_of_pos hd0 _).le)
          (mul_nonneg (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun j _ =>
            SCPos0.greenLen_nonneg G d j x z) (hV_bnd z).1.le)
    have hGV_sum : ∀ x ∈ Tk,
        ∑ j ∈ range (B * 2 ^ k + 1), ∑ z : V, greenLen G d j x z * SCTransport.Vfun G d h W z ≤
        Cv * ((B : ℝ) + 1) ^ 6 * ((2 : ℝ) ^ k) ^ 6 * SCTransport.Vfun G d h W x := by
      intro x _
      have hstep : ∀ j ∈ range (B * 2 ^ k + 1),
          ∑ z : V, greenLen G d j x z * SCTransport.Vfun G d h W z ≤
          Cv * ((B : ℝ) + 1) ^ 5 * ((2 : ℝ) ^ k) ^ 5 * SCTransport.Vfun G d h W x := by
        intro j hj
        have hjle : j ≤ B * 2 ^ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        have hjr : (j : ℝ) ≤ (B : ℝ) * (2 : ℝ) ^ k := by exact_mod_cast hjle
        have h1j : 1 + (j : ℝ) ≤ ((B : ℝ) + 1) * (2 : ℝ) ^ k := by nlinarith
        have h1j5 : (1 + (j : ℝ)) ^ 5 ≤ ((B : ℝ) + 1) ^ 5 * ((2 : ℝ) ^ k) ^ 5 := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (by positivity) h1j 5
        calc ∑ z : V, greenLen G d j x z * SCTransport.Vfun G d h W z
            ≤ Cv * (1 + (j : ℝ)) ^ 5 * SCTransport.Vfun G d h W x := hV_G j x
          _ ≤ Cv * (((B : ℝ) + 1) ^ 5 * ((2 : ℝ) ^ k) ^ 5) * SCTransport.Vfun G d h W x :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left h1j5 (by linarith)) (hV_bnd x).1.le
          _ = Cv * ((B : ℝ) + 1) ^ 5 * ((2 : ℝ) ^ k) ^ 5 * SCTransport.Vfun G d h W x := by ring
      calc ∑ j ∈ range (B * 2 ^ k + 1),
            ∑ z : V, greenLen G d j x z * SCTransport.Vfun G d h W z
          ≤ ∑ _j ∈ range (B * 2 ^ k + 1),
              Cv * ((B : ℝ) + 1) ^ 5 * ((2 : ℝ) ^ k) ^ 5 * SCTransport.Vfun G d h W x :=
            Finset.sum_le_sum hstep
        _ = ((B : ℝ) * (2 : ℝ) ^ k + 1) *
              (Cv * ((B : ℝ) + 1) ^ 5 * ((2 : ℝ) ^ k) ^ 5 * SCTransport.Vfun G d h W x) := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            push_cast
            ring
        _ ≤ (((B : ℝ) + 1) * (2 : ℝ) ^ k) *
              (Cv * ((B : ℝ) + 1) ^ 5 * ((2 : ℝ) ^ k) ^ 5 * SCTransport.Vfun G d h W x) :=
            mul_le_mul_of_nonneg_right (by nlinarith)
              (mul_nonneg (by positivity) (hV_bnd x).1.le)
        _ = Cv * ((B : ℝ) + 1) ^ 6 * ((2 : ℝ) ^ k) ^ 6 * SCTransport.Vfun G d h W x := by ring
    have hexch : ∑ z : V, (∑ x ∈ Tk, ∑ j ∈ range (B * 2 ^ k + 1), greenLen G d j x z) *
        SCTransport.Vfun G d h W z =
        ∑ x ∈ Tk, ∑ j ∈ range (B * 2 ^ k + 1),
          ∑ z : V, greenLen G d j x z * SCTransport.Vfun G d h W z := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
    have h17 : ((2 : ℝ) ^ k) ^ 17 * (d : ℝ) ^ (-((2 : ℝ) ^ k) / (10 * c₀)) ≤ M17 :=
      pow17_mul_rpow_le hd hc₀ h2k_pos.le
    calc ((2 : ℝ) ^ k) ^ 12 * ∑ z : V, orgScWt R k z * SCTransport.Vfun G d h W z ^ 2
        ≤ ((2 : ℝ) ^ k) ^ 12 * ∑ z : V,
            (C₂ * SCTransport.q4Maj G d c₀ B h W Tk k z) * SCTransport.Vfun G d h W z ^ 2 :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (hwq k hk z) (sq_nonneg _))
            (by positivity)
      _ = C₂ * ((2 : ℝ) ^ k) ^ 12 *
            ∑ z : V, SCTransport.q4Maj G d c₀ B h W Tk k z * SCTransport.Vfun G d h W z ^ 2 := by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun z _ => by ring
      _ ≤ C₂ * ((2 : ℝ) ^ k) ^ 12 *
            ∑ z : V, ((2 : ℝ) ^ k)⁻¹ * (d : ℝ) ^ (-((2 : ℝ) ^ k) / (10 * c₀)) *
              ((∑ x ∈ Tk, ∑ j ∈ range (B * 2 ^ k + 1), greenLen G d j x z) *
                SCTransport.Vfun G d h W z) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => hqV2 z) (by positivity)
      _ = C₂ * ((2 : ℝ) ^ k) ^ 12 * (((2 : ℝ) ^ k)⁻¹ * (d : ℝ) ^ (-((2 : ℝ) ^ k) / (10 * c₀))) *
            ∑ x ∈ Tk, ∑ j ∈ range (B * 2 ^ k + 1),
              ∑ z : V, greenLen G d j x z * SCTransport.Vfun G d h W z := by
          rw [← Finset.mul_sum, ← mul_assoc, hexch]
      _ ≤ C₂ * ((2 : ℝ) ^ k) ^ 12 * (((2 : ℝ) ^ k)⁻¹ * (d : ℝ) ^ (-((2 : ℝ) ^ k) / (10 * c₀))) *
            ∑ x ∈ Tk, Cv * ((B : ℝ) + 1) ^ 6 * ((2 : ℝ) ^ k) ^ 6 * SCTransport.Vfun G d h W x :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hGV_sum)
            (mul_nonneg (by positivity)
              (mul_nonneg (by positivity) (Real.rpow_pos_of_pos hd0 _).le))
      _ = (C₂ * Cv * ((B : ℝ) + 1) ^ 6) *
            (((2 : ℝ) ^ k) ^ 17 * (d : ℝ) ^ (-((2 : ℝ) ^ k) / (10 * c₀))) *
            ∑ x ∈ Tk, SCTransport.Vfun G d h W x := by
          rw [← Finset.mul_sum, ← mul_assoc]
          congr 1
          have h2k_ne : (2 : ℝ) ^ k ≠ 0 := h2k_pos.ne'
          field_simp
      _ ≤ (C₂ * Cv * ((B : ℝ) + 1) ^ 6) * M17 * ∑ x ∈ Tk, SCTransport.Vfun G d h W x :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h17 (by positivity))
            (Finset.sum_nonneg fun x _ => (hV_bnd x).1.le)
      _ = (C₂ * Cv * ((B : ℝ) + 1) ^ 6 * M17) * ∑ x ∈ Tk, SCTransport.Vfun G d h W x := by ring
  calc ∑ i, R.wt i * ((1 + (R.len i : ℝ)) ^ 12 * SCTransport.V0 G d h (R.sorg i) ^ 2)
      ≤ ∑ i, R.wt i * ((1 + (CL : ℝ)) ^ 12 * Cv ^ 2 * ((2 : ℝ) ^ R.sc i) ^ 12 *
          SCTransport.Vfun G d h W (R.org i) ^ 2) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hpt3 i) (hshift i).1
    _ = (1 + (CL : ℝ)) ^ 12 * Cv ^ 2 *
          ∑ i, R.wt i * (((2 : ℝ) ^ R.sc i) ^ 12 * SCTransport.Vfun G d h W (R.org i) ^ 2) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    _ = (1 + (CL : ℝ)) ^ 12 * Cv ^ 2 *
          ∑ k ∈ S, ∑ z : V, orgScWt R k z *
            (((2 : ℝ) ^ k) ^ 12 * SCTransport.Vfun G d h W z ^ 2) := by
        congr 1
        exact sum_rows_by_sc_org S R hS
          (fun k z => ((2 : ℝ) ^ k) ^ 12 * SCTransport.Vfun G d h W z ^ 2)
    _ = (1 + (CL : ℝ)) ^ 12 * Cv ^ 2 *
          ∑ k ∈ S, ((2 : ℝ) ^ k) ^ 12 *
            ∑ z : V, orgScWt R k z * SCTransport.Vfun G d h W z ^ 2 := by
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun z _ => by ring
    _ ≤ (1 + (CL : ℝ)) ^ 12 * Cv ^ 2 *
          ∑ k ∈ S, (C₂ * Cv * ((B : ℝ) + 1) ^ 6 * M17) *
            ∑ x ∈ SCTransport.retSet G d K c₀ h W A k, SCTransport.Vfun G d h W x :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hscale3) (by positivity)
    _ = (1 + (CL : ℝ)) ^ 12 * Cv ^ 2 * (C₂ * Cv * ((B : ℝ) + 1) ^ 6 * M17) *
          ∑ k ∈ S, ∑ x ∈ SCTransport.retSet G d K c₀ h W A k, SCTransport.Vfun G d h W x := by
        rw [← Finset.mul_sum]; ring
    _ ≤ (1 + (CL : ℝ)) ^ 12 * Cv ^ 2 * (C₂ * Cv * ((B : ℝ) + 1) ^ 6 * M17) *
          ∑ x ∈ A, SCTransport.Vfun G d h W x :=
        mul_le_mul_of_nonneg_left
          (sum_retSet_le_setA G K c₀ h W A S _ fun x _ => (hV_bnd x).1.le) (by positivity)

/-- **[Q6-T2]** Trace sum, case 2 (proof/transport.md:107-115). -/
theorem q6_t2_proof {d : ℕ} (hd : 2 ≤ d) : TrBT2Stmt d := by
  intro K C₂ Ch c₀ B Cl CL hK hC₂ hCh hc₀
  obtain ⟨Cv0, hCv0, Hv0⟩ := SCTransport.v0_bundle hd Ch
  obtain ⟨Cv, hCv, Hv⟩ := SCTransport.v_bundle hd Ch
  obtain ⟨Cq4b, hCq4b, Hq4b⟩ := SCTransport.q4_bounded hd B
  obtain ⟨CF, hCF, Hq4f⟩ := SCTransport.q4_floor hd Ch B hc₀
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hlog : 0 < Real.log d := Real.log_pos hd1
  set Cj : ℕ := 16 * B
  set M : ℝ := 1 + 2 * c₀ * (1 + CF)
  set M17 : ℝ := (170 * c₀ / Real.log d) ^ 17
  set CT1 : ℝ := ((d : ℝ) ^ 2 + 4) * (2 * C₂ * Cq4b * K * Cv0 * Cv + C₂ * M)
  set CT2 : ℝ := (d : ℝ) ^ Cl * C₂ * (2 * ((B : ℝ) + 1)) * Cv
  set CT3 : ℝ := (1 + (CL : ℝ)) ^ 12 * Cv ^ 2 * (C₂ * Cv * ((B : ℝ) + 1) ^ 6 * M17) * Cv
  refine ⟨Cj, CT1 + CT2 + CT3, by positivity, ?_⟩
  intro V _ _ G _ hdeg h W hh hGh hW P S ι _ _ R hshift hS hwq hlen
  obtain ⟨hV0_bnd, hE_le, -, -, -⟩ := Hv0 V G hdeg h hh hGh
  obtain ⟨hV_bnd, hV_G, hV_adj, hSop_l1⟩ := Hv V G hdeg h hh hGh W hW
  set A := SCTransport.setA G P with hAdef
  set Z := zTB2 G d K c₀ Cj h P + ∑ x, W x with hZdef
  have hW_sum0 : 0 ≤ ∑ x, W x := Finset.sum_nonneg fun x _ => hW x
  have hV0_nonneg : ∀ x, 0 ≤ SCTransport.V0 G d h x := fun x =>
    le_trans (inv_nonneg.2 (Nat.cast_nonneg _)) (hV0_bnd x).1
  have htheta0 : 0 ≤ SCTransport.thetaDy G d K A := tsum_nonneg fun k => by positivity
  have hhFix_sum0 : 0 ≤ ∑ x ∈ A, hFix G d c₀ Cj h x :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun z _ =>
      mul_nonneg (div_nonneg (SCPos0.posE_nonneg G d z) (by positivity))
        (Finset.sum_nonneg fun j _ => SCPos0.greenLen_nonneg G d j x z)
  have hV0_sum0 : 0 ≤ ∑ x ∈ A, SCTransport.V0 G d h x :=
    Finset.sum_nonneg fun x _ => hV0_nonneg x
  have hsum_hFix_le : ∑ x ∈ A, hFix G d c₀ Cj h x ≤ Z := by
    simp only [Z, zTB2, zTB1, ← hAdef]; linarith
  have hsum_W_le : ∑ x, W x ≤ Z := by
    simp only [Z, zTB2, zTB1, ← hAdef]; linarith
  have hsum_VA_le : ∑ x ∈ A, SCTransport.Vfun G d h W x ≤ Cv * Z := by
    have h1 : ∑ x ∈ A, SCTransport.Vfun G d h W x ≤
        (∑ x ∈ A, SCTransport.V0 G d h x) + ∑ x ∈ A, SCTransport.Sop G d W x := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun x _ => min_le_right _ _
    have h2 : ∑ x ∈ A, SCTransport.Sop G d W x ≤ Cv * ∑ x, W x :=
      (Finset.sum_le_univ_sum_of_nonneg (SCTransport.vb_Sop_nonneg G d hW)).trans hSop_l1
    have hV0_le_z2 : ∑ x ∈ A, SCTransport.V0 G d h x ≤ zTB2 G d K c₀ Cj h P := by
      simp only [zTB2, zTB1, ← hAdef]; linarith
    have hz2_0 : 0 ≤ zTB2 G d K c₀ Cj h P := by
      simp only [zTB2, zTB1, ← hAdef]; linarith
    rw [hZdef]
    nlinarith
  have hsplit_q7 : ∑ i, R.wt i * q7Bd G d h (R.sorg i) (R.len i) =
      (∑ i, R.wt i * SCPos0.posE G d (R.sorg i)) +
      (∑ i, R.wt i * ((d : ℝ)⁻¹) ^ R.len i) +
      (∑ i, R.wt i * ((1 + (R.len i : ℝ)) ^ 12 * SCTransport.V0 G d h (R.sorg i) ^ 2)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold q7Bd
    ring
  have hT1 : ∑ i, R.wt i * SCPos0.posE G d (R.sorg i) ≤ CT1 * Z := by
    have h1 := q6_t2_term1 hd hK hC₂ hc₀ hCv0 hCq4b hCF G hdeg hW hV0_bnd
      (fun x => (hE_le x).1) (fun x => (hV_bnd x).2.2) hSop_l1 A S
      (fun k z => Hq4b V G hdeg K c₀ h W A k z hK.le)
      (fun k z => Hq4f V G hdeg h hh hGh W hW A k z)
      R hshift hS hwq
    have h2 : 2 * C₂ * Cq4b * K * Cv0 * Cv * (∑ x, W x) +
        C₂ * M * ∑ x ∈ A, hFix G d c₀ Cj h x ≤
        (2 * C₂ * Cq4b * K * Cv0 * Cv + C₂ * M) * Z := by
      have ha : 2 * C₂ * Cq4b * K * Cv0 * Cv * (∑ x, W x) ≤
          2 * C₂ * Cq4b * K * Cv0 * Cv * Z :=
        mul_le_mul_of_nonneg_left hsum_W_le (by positivity)
      have hb : C₂ * M * ∑ x ∈ A, hFix G d c₀ Cj h x ≤ C₂ * M * Z :=
        mul_le_mul_of_nonneg_left hsum_hFix_le (by positivity)
      linarith
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq (by
      simp only [CT1]; ring)))
  have hT2 : ∑ i, R.wt i * ((d : ℝ)⁻¹) ^ R.len i ≤ CT2 * Z := by
    have h1 := q6_t2_term2 hd hC₂ hc₀ G hdeg (fun x => ⟨(hV_bnd x).1, (hV_bnd x).2.1⟩)
      A S R hshift hS hwq hlen
    exact h1.trans ((mul_le_mul_of_nonneg_left hsum_VA_le (by positivity)).trans
      (le_of_eq (by simp only [CT2]; ring)))
  have hT3 : ∑ i, R.wt i * ((1 + (R.len i : ℝ)) ^ 12 * SCTransport.V0 G d h (R.sorg i) ^ 2) ≤
      CT3 * Z := by
    have h1 := q6_t2_term3 hd hC₂ hc₀ hCv G hV0_nonneg
      (fun x => ⟨(hV_bnd x).1, (hV_bnd x).2.2⟩) hV_G hV_adj A S R hshift hS hwq hlen
    exact h1.trans ((mul_le_mul_of_nonneg_left hsum_VA_le (by positivity)).trans
      (le_of_eq (by simp only [CT3, M17]; ring)))
  rw [hsplit_q7]
  linarith

end CritFPTAS.SCTransportB
