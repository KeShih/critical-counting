import CritFPTAS.IntegT4Tensor
import CritFPTAS.IntegT4Sum
import CriticalCounting.Walks.Cost.HCLevelBase

/-!
# Satisfiability of `ContactIntSpecT`: node CONTRACT (proved, round 1)

Design: `formalization/reports/I4-design.md`.

**CONTRACT `contract_known`** (algorithm.md §4, "Contracting the known matrices into it, leaving
the letter of the variable and summing the other labels, produces an ordinary rational matrix
product objective on that variable's alphabet. … When a summand has extra steps that involve no
unknown matrix, contract those steps completely.")

* `ObjRepT.agg_congr_lt`, `valT_congr_lt` — operators agreeing on keys of time `< t` give the same
  value after `t` layers.
* `ObjRepT.foldLast` — a last layer whose operators are identities is folded into the final vector
  (`valT_foldLast`); size `≤ 16 (S+1)^4` (`size_foldLast_le`, via `sizeQ_list_sum_le`).
* `I4.kronObj τ o` — width `o.r · τ.r` (through `finProdFinEquiv`), entry `(κ, C)` becomes
  `(projU κ, C ⊗ A κ)`, endpoints `f ⊗ uK`, `e ⊗ vK`.  Exact identity
  `o.valT t (τ.ops M) (u ⊗ uK) (v ⊗ vK) = (kronObj τ o).valT t (opsU τ M) u v` for every `t`
  (`valT_kronObj`), where `opsU` is `M` below `hU` and the identity from `hU` on; size
  `≤ (size o + size τ + 2)^7` (`size_kronObj_le`).
-/

set_option linter.unusedSectionVars false

open Finset
open scoped RealInnerProductSpace
open CriticalCounting.Ising.Cost (sizeQ sizeQ_zero sizeQ_mul_le)

namespace CritFPTAS

namespace ObjRepT

variable {V : Type} [DecidableEq V] {d : ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Operators agreeing on all keys of time `< t` give the same aggregate up to layer `t`. -/
theorem agg_congr_lt (o : ObjRepT V d) (M N : TKey V d → E →L[ℝ] E) (u : E) (t : ℕ)
    (h : ∀ κ : TKey V d, κ.1 < t → M κ = N κ) :
    ∀ j, j ≤ t → agg o.cores o.fR (o.keyOps M) u j = agg o.cores o.fR (o.keyOps N) u j
  | 0, _ => rfl
  | j + 1, hj => by
    funext p
    rw [agg_succ_eq, agg_succ_eq, agg_congr_lt o M N u t h j (by omega)]
    congr 1
    refine List.map_congr_left fun e _ => Finset.sum_congr rfl fun q _ => ?_
    by_cases he : e.1.1 = j
    · rw [h e.1 (by omega)]
    · simp [coreAt, he]

theorem valT_congr_lt (o : ObjRepT V d) (M N : TKey V d → E →L[ℝ] E) (u v : E) (t : ℕ)
    (h : ∀ κ : TKey V d, κ.1 < t → M κ = N κ) : o.valT t M u v = o.valT t N u v := by
  unfold valT mpObjective
  rw [agg_congr_lt o M N u t h t le_rfl]

/-- The final vector after contracting layer `t` against identity operators. -/
def foldE (o : ObjRepT V d) (t : ℕ) (y : Fin o.r) : ℚ :=
  ∑ x, o.e x * (o.ent.map fun e => if e.1.1 = t then e.2 x y else 0).sum

/-- **Fold a last layer acting by identities into the final vector.** -/
def foldLast (o : ObjRepT V d) (t : ℕ) : ObjRepT V d := ⟨o.r, o.ent, o.f, o.foldE t⟩

theorem list_sum_map_finset_sum {α ι M : Type*} [AddCommMonoid M] [Fintype ι] (l : List α)
    (g : α → ι → M) : (l.map fun a => ∑ i, g a i).sum = ∑ i, (l.map fun a => g a i).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

theorem list_sum_smul {α : Type*} (l : List α) (g : α → ℝ) (x : E) :
    (l.map fun a => g a • x).sum = (l.map g).sum • x := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, add_smul]

theorem valT_foldLast (o : ObjRepT V d) (t : ℕ) (N : TKey V d → E →L[ℝ] E) (u v : E)
    (hN : ∀ e ∈ o.ent, e.1.1 = t → N e.1 = ContinuousLinearMap.id ℝ E) :
    o.valT (t + 1) N u v = (o.foldLast t).valT t N u v := by
  have hagg : ∀ x, agg o.cores o.fR (o.keyOps N) u (t + 1) x =
      ∑ y, (o.ent.map fun e => coreAt t e x y).sum • agg o.cores o.fR (o.keyOps N) u t y := by
    intro x
    rw [agg_succ_eq]
    have : (o.ent.map fun e => ∑ q, coreAt t e x q • N e.1 (agg o.cores o.fR (o.keyOps N) u t q)) =
        o.ent.map fun e => ∑ q, coreAt t e x q • agg o.cores o.fR (o.keyOps N) u t q := by
      refine List.map_congr_left fun e he => Finset.sum_congr rfl fun q _ => ?_
      by_cases h : e.1.1 = t
      · rw [hN e he h]; rfl
      · simp [coreAt, h]
    rw [this, list_sum_map_finset_sum]
    exact Finset.sum_congr rfl fun y _ => list_sum_smul _ _ _
  unfold valT mpObjective
  congr 1
  simp only [hagg, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  simp only [eR, foldLast, foldE, Rat.cast_sum, Rat.cast_mul, Rat.cast_list_sum, List.map_map]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 2
  refine List.map_congr_left fun e _ => ?_
  simp only [Function.comp_apply, coreAt_apply]
  split_ifs <;> simp

theorem size_le_self' (n : ℕ) : Nat.size n ≤ n := Nat.size_le.2 Nat.lt_two_pow_self

theorem sumSz_le (N S : ℕ) : CriticalCounting.Walks.Cost.sumSz N S ≤ 2 * (N * S) + S + N + 4 := by
  unfold CriticalCounting.Walks.Cost.sumSz
  have := size_le_self' N
  omega

theorem entry_le_size (o : ObjRepT V d) {e : TKey V d × Matrix (Fin o.r) (Fin o.r) ℚ}
    (he : e ∈ o.ent) : e.1.size + msz e.2 ≤ o.size := by
  have h1 : e.1.size + msz e.2 ≤ (o.ent.map fun e => e.1.size + msz e.2).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem he)
  rw [size_eq]
  omega

theorem sizeQ_entry_le (o : ObjRepT V d) {e : TKey V d × Matrix (Fin o.r) (Fin o.r) ℚ}
    (he : e ∈ o.ent) (x y : Fin o.r) : sizeQ (e.2 x y) ≤ o.size := by
  have h1 : sizeQ (e.2 x y) ≤ ∑ j, sizeQ (e.2 x j) :=
    Finset.single_le_sum (f := fun j => sizeQ (e.2 x j)) (fun _ _ => Nat.zero_le _) (mem_univ y)
  have h2 : ∑ j, sizeQ (e.2 x j) ≤ msz e.2 :=
    Finset.single_le_sum (f := fun i => ∑ j, sizeQ (e.2 i j)) (fun _ _ => Nat.zero_le _) (mem_univ x)
  have := o.entry_le_size he
  omega

theorem sizeQ_f_add_e_le (o : ObjRepT V d) (x : Fin o.r) : sizeQ (o.f x) + sizeQ (o.e x) ≤ o.size := by
  have h1 : sizeQ (o.f x) + sizeQ (o.e x) ≤ ∑ i, (sizeQ (o.f i) + sizeQ (o.e i)) :=
    Finset.single_le_sum (f := fun i => sizeQ (o.f i) + sizeQ (o.e i)) (fun _ _ => Nat.zero_le _)
      (mem_univ x)
  rw [size_eq]
  omega

theorem sizeQ_foldE_le (o : ObjRepT V d) (t : ℕ) (y : Fin o.r) :
    sizeQ (o.foldE t y) ≤ 15 * (o.size + 1) ^ 3 := by
  set S := o.size with hS
  have hlen := o.len_le_size
  have hr := o.r_le_size
  -- the inner list sums
  have hin : ∀ x : Fin o.r,
      sizeQ (o.ent.map fun e => if e.1.1 = t then e.2 x y else 0).sum ≤ 2 * (S * (S + 1)) + (S + 1) + S + 4 := by
    intro x
    refine (CriticalCounting.Walks.Cost.sizeQ_list_sum_le _ (S := S + 1) (Nb := S) ?_ ?_).trans
      (sumSz_le _ _)
    · intro z hz
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hz
      split_ifs
      · exact (o.sizeQ_entry_le he x y).trans (Nat.le_succ _)
      · rw [sizeQ_zero]; omega
    · rw [List.length_map]; exact hlen
  have hterm : ∀ x : Fin o.r, sizeQ (o.e x * (o.ent.map fun e => if e.1.1 = t then e.2 x y else 0).sum)
      ≤ 5 * (S + 1) ^ 2 := by
    intro x
    refine (sizeQ_mul_le _ _).trans ?_
    have h1 := o.sizeQ_f_add_e_le x
    have h2 := hin x
    nlinarith
  unfold foldE
  rw [Fin.sum_univ_def]
  refine (CriticalCounting.Walks.Cost.sizeQ_list_sum_le _ (S := 5 * (S + 1) ^ 2) (Nb := S) ?_ ?_).trans
    ((sumSz_le _ _).trans ?_)
  · intro z hz
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hz
    exact hterm x
  · rw [List.length_map, List.length_finRange]; exact hr
  · nlinarith

theorem size_foldLast_le (o : ObjRepT V d) (t : ℕ) :
    (o.foldLast t).size ≤ 16 * (o.size + 1) ^ 4 := by
  have h1 : (o.foldLast t).size + ∑ i, sizeQ (o.e i) = o.size + ∑ i, sizeQ (o.foldE t i) := by
    rw [size_eq, size_eq o]
    show o.r + o.ent.length + (o.ent.map fun e => e.1.size + msz e.2).sum +
        ∑ i, (sizeQ (o.f i) + sizeQ (o.foldE t i)) + _ = _
    simp only [Finset.sum_add_distrib]
    omega
  have h2 : ∑ i, sizeQ (o.foldE t i) ≤ o.r * (15 * (o.size + 1) ^ 3) := by
    calc ∑ i, sizeQ (o.foldE t i) ≤ ∑ _i : Fin o.r, 15 * (o.size + 1) ^ 3 :=
          Finset.sum_le_sum fun i _ => o.sizeQ_foldE_le t i
      _ = o.r * (15 * (o.size + 1) ^ 3) := by simp
  have hr := o.r_le_size
  have h3 : o.r * (15 * (o.size + 1) ^ 3) ≤ o.size * (15 * (o.size + 1) ^ 3) :=
    Nat.mul_le_mul_right _ hr
  have h4 : o.size * (o.size + 1) ^ 3 ≤ (o.size + 1) ^ 4 := by
    rw [pow_succ (o.size + 1) 3, mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.le_succ _)
  have h5 : o.size ≤ (o.size + 1) ^ 4 :=
    (Nat.le_succ _).trans (Nat.le_self_pow (by norm_num) _)
  have h6 : o.size * (15 * (o.size + 1) ^ 3) = 15 * (o.size * (o.size + 1) ^ 3) := by ring
  omega

end ObjRepT

namespace I4

variable {V : Type} [DecidableEq V] {d : ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Kronecker product of rational matrices, indexed through `finProdFinEquiv`. -/
def kronQ {R r : ℕ} (C : Matrix (Fin R) (Fin R) ℚ) (B : Matrix (Fin r) (Fin r) ℚ) :
    Matrix (Fin (R * r)) (Fin (R * r)) ℚ :=
  fun x y => C (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm y).1 *
    B (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm y).2

/-- **The contracted objective** (all layers): width `o.r · τ.r`, entry `(κ, C)` becomes
`(projU κ, C ⊗ A κ)`, endpoints `f ⊗ uK`, `e ⊗ vK`. -/
def kronObj (τ : JTerm V d) (o : ObjRepT V d) : ObjRepT V d :=
  ⟨o.r * τ.r, o.ent.map (fun e => (τ.projU e.1, kronQ e.2 (τ.A e.1))),
    fun x => o.f (finProdFinEquiv.symm x).1 * τ.uK (finProdFinEquiv.symm x).2,
    fun x => o.e (finProdFinEquiv.symm x).1 * τ.vK (finProdFinEquiv.symm x).2⟩

theorem kronObj_ent (τ : JTerm V d) (o : ObjRepT V d) :
    (kronObj τ o).ent = o.ent.map (fun e => (τ.projU e.1, kronQ e.2 (τ.A e.1))) := rfl

/-- The unknown's operators, with the identity from layer `hU` on. -/
noncomputable def opsU (τ : JTerm V d) (M : TKey V d → E →L[ℝ] E) : TKey V d → E →L[ℝ] E :=
  fun κ => if κ.1 < τ.hU then M κ else ContinuousLinearMap.id ℝ E

theorem ops_eq (τ : JTerm V d) (M : TKey V d → E →L[ℝ] E) (κ : TKey V d) :
    τ.ops M κ = tensorOp (opsU τ M (τ.projU κ)) (τ.A κ) := rfl

theorem tsp_list_sum_apply {α : Type*} {r : ℕ} (l : List α) (F : α → TSp E r) (q : Fin r) :
    (l.map F).sum q = (l.map fun a => F a q).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, PiLp.add_apply, ih]

theorem tsp_sum_apply {ι : Type*} [Fintype ι] {r : ℕ} (F : ι → TSp E r) (q : Fin r) :
    (∑ i, F i) q = ∑ i, F i q := by
  show WithLp.ofLp (∑ i, F i) q = _
  rw [WithLp.ofLp_sum, Finset.sum_apply]

theorem agg_kronObj (τ : JTerm V d) (o : ObjRepT V d) (M : TKey V d → E →L[ℝ] E) (u : E) :
    ∀ j p q, (agg o.cores o.fR (o.keyOps (τ.ops M)) (tvec u τ.uK) j p) q =
      agg (kronObj τ o).cores (kronObj τ o).fR ((kronObj τ o).keyOps (opsU τ M)) u j
        (finProdFinEquiv (p, q))
  | 0, p, q => by
    simp only [agg, ObjRepT.fR, kronObj, PiLp.smul_apply, tvec,
      Equiv.symm_apply_apply, Rat.cast_mul, smul_smul]
  | j + 1, p, q => by
    have ih := agg_kronObj τ o M u j
    rw [ObjRepT.agg_succ_eq, tsp_list_sum_apply]
    refine Eq.trans ?_ (ObjRepT.agg_succ_eq (kronObj τ o) (opsU τ M) u j _).symm
    generalize agg (kronObj τ o).cores (kronObj τ o).fR ((kronObj τ o).keyOps (opsU τ M)) u j = g
      at ih ⊢
    rw [kronObj_ent]
    erw [List.map_map]
    congr 1
    refine List.map_congr_left fun e _ => ?_
    rw [tsp_sum_apply]
    simp only [PiLp.smul_apply, ops_eq, tensorOp_apply, ih]
    show _ = ∑ y : Fin (o.r * τ.r), ObjRepT.coreAt j (τ.projU e.1, kronQ e.2 (τ.A e.1))
      (finProdFinEquiv (p, q)) y • (opsU τ M (τ.projU e.1)) (g y)
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun q' _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun q'' _ => ?_
    rw [smul_smul]
    congr 1
    simp only [ObjRepT.coreAt_apply, kronQ, Equiv.symm_apply_apply, JTerm.projU]
    split_ifs <;> simp

theorem valT_kronObj (τ : JTerm V d) (o : ObjRepT V d) (M : TKey V d → E →L[ℝ] E) (u v : E)
    (t : ℕ) : o.valT t (τ.ops M) (tvec u τ.uK) (tvec v τ.vK) = (kronObj τ o).valT t (opsU τ M) u v := by
  have htv : ∀ q, (tvec v τ.vK) q = ((τ.vK q : ℚ) : ℝ) • v := fun q => rfl
  unfold ObjRepT.valT mpObjective
  rw [PiLp.inner_apply, inner_sum]
  simp only [tsp_sum_apply, PiLp.smul_apply, htv, agg_kronObj, inner_smul_left, inner_sum,
    inner_smul_right]
  refine Eq.trans ?_ (finProdFinEquiv.sum_comp (fun x : Fin (o.r * τ.r) => (kronObj τ o).eR x *
    ⟪v, agg (kronObj τ o).cores (kronObj τ o).fR ((kronObj τ o).keyOps (opsU τ M)) u t x⟫))
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  simp only [ObjRepT.eR, kronObj, Equiv.symm_apply_apply, Rat.cast_mul, conj_trivial]
  ring

theorem list_sum_map_le {α : Type*} (l : List α) (f g : α → ℕ) (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a List.mem_cons_self) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem size_projU_le (τ : JTerm V d) (κ : TKey V d) : (τ.projU κ).size ≤ κ.size := by
  unfold TKey.size JTerm.projU
  have h := congrArg (fun l => (l.map List.length).sum) (List.take_append_drop τ.kU κ.2.2.2.2)
  simp only [List.map_append, List.sum_append] at h
  dsimp only
  omega

theorem msz_kronQ_le {R r : ℕ} (C : Matrix (Fin R) (Fin R) ℚ) (B : Matrix (Fin r) (Fin r) ℚ)
    {s₁ s₂ : ℕ} (hC : ∀ p p', sizeQ (C p p') ≤ s₁) (hB : ∀ q q', sizeQ (B q q') ≤ s₂) :
    ObjRepT.msz (kronQ C B) ≤ (R * r) * (R * r) * (s₁ + s₂) := by
  unfold ObjRepT.msz
  calc ∑ x, ∑ y, sizeQ (kronQ C B x y) ≤ ∑ _x : Fin (R * r), ∑ _y : Fin (R * r), (s₁ + s₂) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
          (sizeQ_mul_le _ _).trans (Nat.add_le_add (hC _ _) (hB _ _))
    _ = (R * r) * (R * r) * (s₁ + s₂) := by simp [Finset.sum_const, Finset.card_univ]; ring

theorem uK_vK_le_size (τ : JTerm V d) (q : Fin τ.r) : sizeQ (τ.uK q) + sizeQ (τ.vK q) ≤ τ.size := by
  have h1 : sizeQ (τ.uK q) + sizeQ (τ.vK q) ≤ ∑ i, (sizeQ (τ.uK i) + sizeQ (τ.vK i)) :=
    Finset.single_le_sum (f := fun i => sizeQ (τ.uK i) + sizeQ (τ.vK i)) (fun _ _ => Nat.zero_le _)
      (mem_univ q)
  unfold JTerm.size
  omega

theorem r_le_tsize (τ : JTerm V d) : τ.r ≤ τ.size := by unfold JTerm.size; omega

theorem abits_le_tsize (τ : JTerm V d) : τ.abits ≤ τ.size := by unfold JTerm.size; omega

/-- **Size of the contracted objective.** -/
theorem size_kronObj_le (τ : JTerm V d) (hτ : τ.Contr) (o : ObjRepT V d) :
    (kronObj τ o).size ≤ (o.size + τ.size + 2) ^ 7 := by
  set S := o.size with hS
  set T := τ.size with hT
  set X := S + T + 2 with hX
  have hR := o.r_le_size
  have hL := o.len_le_size
  have hr := r_le_tsize τ
  have hab := abits_le_tsize τ
  -- entries
  have hent : ((kronObj τ o).ent.map fun e => e.1.size + ObjRepT.msz e.2).sum ≤
      S + S * ((o.r * τ.r) * (o.r * τ.r) * (S + T)) := by
    rw [kronObj_ent]
    erw [List.map_map]
    calc _ ≤ (o.ent.map fun e => e.1.size + (o.r * τ.r) * (o.r * τ.r) * (S + T)).sum := by
          refine list_sum_map_le _ _ _ fun e he => ?_
          show (τ.projU e.1).size + ObjRepT.msz (kronQ e.2 (τ.A e.1)) ≤ _
          refine Nat.add_le_add (size_projU_le τ e.1) (msz_kronQ_le _ _ (fun p p' => o.sizeQ_entry_le he p p')
            (fun q q' => (hτ.2.1 e.1 q q').trans hab))
      _ = (o.ent.map fun e => e.1.size).sum + o.ent.length * ((o.r * τ.r) * (o.r * τ.r) * (S + T)) :=
          ObjRepT.list_sum_map_add_const _ _ _
      _ ≤ S + S * ((o.r * τ.r) * (o.r * τ.r) * (S + T)) := by
          refine Nat.add_le_add ?_ (Nat.mul_le_mul_right _ hL)
          have : (o.ent.map fun e => e.1.size).sum ≤ (o.ent.map fun e => e.1.size + ObjRepT.msz e.2).sum :=
            list_sum_map_le _ _ _ fun e _ => Nat.le_add_right _ _
          rw [hS, ObjRepT.size_eq]
          omega
  -- endpoints
  have hend : ∑ x : Fin (o.r * τ.r), (sizeQ ((kronObj τ o).f x) + sizeQ ((kronObj τ o).e x)) ≤
      (o.r * τ.r) * (S + T) := by
    calc _ ≤ ∑ _x : Fin (o.r * τ.r), (S + T) := Finset.sum_le_sum fun x _ => by
          show sizeQ (o.f _ * τ.uK _) + sizeQ (o.e _ * τ.vK _) ≤ S + T
          have e1 := sizeQ_mul_le (o.f (finProdFinEquiv.symm x).1) (τ.uK (finProdFinEquiv.symm x).2)
          have e2 := sizeQ_mul_le (o.e (finProdFinEquiv.symm x).1) (τ.vK (finProdFinEquiv.symm x).2)
          have e3 := o.sizeQ_f_add_e_le (finProdFinEquiv.symm x).1
          have e4 := uK_vK_le_size τ (finProdFinEquiv.symm x).2
          omega
      _ = (o.r * τ.r) * (S + T) := by simp
  have hsz : (kronObj τ o).size = o.r * τ.r + (kronObj τ o).ent.length +
      ((kronObj τ o).ent.map fun e => e.1.size + ObjRepT.msz e.2).sum +
      ∑ x : Fin (o.r * τ.r), (sizeQ ((kronObj τ o).f x) + sizeQ ((kronObj τ o).e x)) :=
    ObjRepT.size_eq _
  have hlen : (kronObj τ o).ent.length = o.ent.length := List.length_map _
  rw [hsz, hlen]
  -- polynomial arithmetic
  have hX2 : 2 ≤ X := by omega
  have hSX : S ≤ X := by omega
  have hTX : T ≤ X := by omega
  have hRr : o.r * τ.r ≤ X * X := Nat.mul_le_mul (hR.trans hSX) (hr.trans hTX)
  have hST : S + T ≤ X := by omega
  have k1 : S * ((o.r * τ.r) * (o.r * τ.r) * (S + T)) ≤ X * ((X * X) * (X * X) * X) :=
    Nat.mul_le_mul hSX (Nat.mul_le_mul (Nat.mul_le_mul hRr hRr) hST)
  have k2 : (o.r * τ.r) * (S + T) ≤ (X * X) * X := Nat.mul_le_mul hRr hST
  have k3 : X * ((X * X) * (X * X) * X) = X ^ 6 := by ring
  have k4 : X * X * X = X ^ 3 := by ring
  have k5 : X ^ 7 = X * X ^ 6 := by ring
  have k6 : X * X ≤ X ^ 3 := by nlinarith
  have k7 : X ^ 3 ≤ X ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  have k8 : 8 ≤ X ^ 3 := (Nat.pow_le_pow_left hX2 3).trans_eq' (by norm_num)
  have k9 : 2 * X ^ 6 ≤ X ^ 7 := by rw [k5]; exact Nat.mul_le_mul_right _ hX2
  have k10 : 2 * X ≤ X * X := Nat.mul_le_mul_right _ hX2
  have k11 : 8 * X ^ 3 ≤ X ^ 6 := by
    have : X ^ 6 = X ^ 3 * X ^ 3 := by ring
    rw [this]; exact Nat.mul_le_mul_right _ k8
  omega

theorem opsU_lt (τ : JTerm V d) (M : TKey V d → E →L[ℝ] E) (κ : TKey V d) (h : κ.1 < τ.hU) :
    opsU τ M κ = M κ := if_pos h

theorem opsU_eq (τ : JTerm V d) (M : TKey V d → E →L[ℝ] E) (κ : TKey V d) (h : κ.1 = τ.hU) :
    opsU τ M κ = ContinuousLinearMap.id ℝ E := if_neg (by omega)

/-- **Node CONTRACT (proved) — contracting the known matrices into a joint objective**
(algorithm.md §4).

Source: "Contracting the known matrices into it, leaving the letter of the variable and summing
the other labels, produces an ordinary rational matrix product objective on that variable's
alphabet. … When a summand has extra steps that involve no unknown matrix, contract those steps
completely."

Construction: `kronObj τ o` (cores `C ⊗ A(κ)` at the projected keys, endpoints `f ⊗ uK`,
`e ⊗ vK`); if `h = hU + 1` the last layer (identity on the unknown) is folded into the final
vector (`foldLast`).  Exponent `36`. -/
theorem contract_known {d : ℕ} : ∃ c : ℕ, ∀ {V : Type} [DecidableEq V] (τ : JTerm V d), τ.Contr →
    ∀ o : ObjRepT V d, ∃ o' : ObjRepT V d,
      (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u v : E)
          (M : TKey V d → E →L[ℝ] E),
        o'.valT τ.hU M u v = o.valT τ.h (τ.ops M) (tvec u τ.uK) (tvec v τ.vK)) ∧
      o'.size ≤ (o.size + τ.size + 2) ^ c := by
  refine ⟨36, fun {V} _ τ hτ o => ?_⟩
  have hk := size_kronObj_le τ hτ o
  set X := o.size + τ.size + 2 with hX
  have hX2 : 2 ≤ X := by omega
  clear_value X
  rcases Nat.eq_or_lt_of_le hτ.2.2.2.2.2 with hh | hh
  · -- `h = hU + 1`: fold the extra layer
    refine ⟨(kronObj τ o).foldLast τ.hU, fun E _ _ u v M => ?_, ?_⟩
    · rw [hh, valT_kronObj, ObjRepT.valT_foldLast _ _ _ _ _ fun e _ he => opsU_eq τ M e.1 he]
      exact ObjRepT.valT_congr_lt _ _ _ _ _ _ fun κ hκ => (opsU_lt τ M κ hκ).symm
    · refine (ObjRepT.size_foldLast_le _ _).trans ?_
      have h1 : (kronObj τ o).size + 1 ≤ X ^ 8 := by
        have e1 : X ^ 8 = X * X ^ 7 := by ring
        have h7 : 1 ≤ X ^ 7 := Nat.one_le_pow _ _ (by omega)
        have e2 : 2 * X ^ 7 ≤ X * X ^ 7 := Nat.mul_le_mul_right _ hX2
        omega
      have h2 : 16 ≤ X ^ 4 := (Nat.pow_le_pow_left hX2 4).trans_eq' (by norm_num)
      calc 16 * ((kronObj τ o).size + 1) ^ 4 ≤ X ^ 4 * (X ^ 8) ^ 4 :=
            Nat.mul_le_mul h2 (Nat.pow_le_pow_left h1 4)
        _ = X ^ 36 := by ring
  · -- `h = hU`
    have hh' : τ.h = τ.hU := by have := hτ.2.2.2.2.1; omega
    refine ⟨kronObj τ o, fun E _ _ u v M => ?_, ?_⟩
    · rw [hh', valT_kronObj]
      exact ObjRepT.valT_congr_lt _ _ _ _ _ _ fun κ hκ => (opsU_lt τ M κ hκ).symm
    · exact hk.trans (Nat.pow_le_pow_right (by omega) (by norm_num))

end I4

end CritFPTAS
