import CritFPTAS.IntegT4Base

/-!
# Satisfiability of `ContactIntSpecT`: node OBJSUM (proved, round 1)

Design: `formalization/reports/I4-design.md`.

**OBJSUM `objSum_exists`** (algorithm.md §4, "the remaining objectives can be added by block sums
on the same alphabet").

* `ObjRepT.bsum a b` — width `a.r + b.r`, the entries of `a` embedded in the first diagonal block
  and those of `b` in the second (`blk₁`, `blk₂`), endpoints `Fin.append`.
* `agg_bsum`, `valT_bsum` — the aggregate splits blockwise, so the value is the sum.
* `size_bsum` — exact size: the padding cells have `sizeQ 0 = 1`.
* `objSum_strong` — iterated: width and entry count add, size `≤ Σ size + (Σ len)(Σ r)²`.
-/

set_option linter.unusedSectionVars false

open Finset
open scoped RealInnerProductSpace
open CriticalCounting.Ising.Cost (sizeQ sizeQ_zero)

namespace CritFPTAS

namespace ObjRepT

variable {V : Type} [DecidableEq V] {d : ℕ}

/-- The real core of an entry at layer `j`. -/
noncomputable def coreAt {r : ℕ} (j : ℕ) (e : TKey V d × Matrix (Fin r) (Fin r) ℚ) :
    Matrix (Fin r) (Fin r) ℝ :=
  if e.1.1 = j then e.2.map (fun q : ℚ => (q : ℝ)) else 0

theorem coreAt_apply {r : ℕ} (j : ℕ) (e : TKey V d × Matrix (Fin r) (Fin r) ℚ) (p q : Fin r) :
    coreAt j e p q = if e.1.1 = j then ((e.2 p q : ℚ) : ℝ) else 0 := by
  unfold coreAt; split_ifs <;> simp

/-- **One layer of the aggregate as a sum over the entry list.** -/
theorem agg_succ_eq (o : ObjRepT V d) {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M : TKey V d → E →L[ℝ] E) (u : E) (j : ℕ) (p : Fin o.r) :
    agg o.cores o.fR (o.keyOps M) u (j + 1) p =
      (o.ent.map fun e => ∑ q, coreAt j e p q • M e.1 (agg o.cores o.fR (o.keyOps M) u j q)).sum := by
  rw [agg, ← Fin.sum_univ_fun_getElem]
  rfl

/-- Block embedding into the first diagonal block. -/
def blk₁ {ra rb : ℕ} (C : Matrix (Fin ra) (Fin ra) ℚ) : Matrix (Fin (ra + rb)) (Fin (ra + rb)) ℚ :=
  fun i j => Fin.addCases (fun i' => Fin.addCases (fun j' => C i' j') (fun _ => 0) j) (fun _ => 0) i

/-- Block embedding into the second diagonal block. -/
def blk₂ {ra rb : ℕ} (C : Matrix (Fin rb) (Fin rb) ℚ) : Matrix (Fin (ra + rb)) (Fin (ra + rb)) ℚ :=
  fun i j => Fin.addCases (fun _ => 0) (fun i' => Fin.addCases (fun _ => 0) (fun j' => C i' j') j) i

/-- **The block sum of two objectives.** -/
def bsum (a b : ObjRepT V d) : ObjRepT V d :=
  ⟨a.r + b.r, a.ent.map (fun e => (e.1, blk₁ e.2)) ++ b.ent.map (fun e => (e.1, blk₂ e.2)),
    Fin.append a.f b.f, Fin.append a.e b.e⟩

section BSum

variable (a b : ObjRepT V d) {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (M : TKey V d → E →L[ℝ] E) (u : E)

theorem bsum_ent : (bsum a b).ent =
    a.ent.map (fun e => (e.1, blk₁ e.2)) ++ b.ent.map (fun e => (e.1, blk₂ e.2)) := rfl

theorem agg_bsum : ∀ j,
    (∀ p, agg (bsum a b).cores (bsum a b).fR ((bsum a b).keyOps M) u j (Fin.castAdd b.r p) =
      agg a.cores a.fR (a.keyOps M) u j p) ∧
    (∀ q, agg (bsum a b).cores (bsum a b).fR ((bsum a b).keyOps M) u j (Fin.natAdd a.r q) =
      agg b.cores b.fR (b.keyOps M) u j q)
  | 0 => ⟨fun p => by simp [agg, fR, bsum], fun q => by simp [agg, fR, bsum]⟩
  | j + 1 => by
    obtain ⟨ih₁, ih₂⟩ := agg_bsum j
    constructor
    · intro p
      refine (agg_succ_eq (bsum a b) M u j (Fin.castAdd b.r p)).trans ?_
      rw [agg_succ_eq]
      generalize agg (bsum a b).cores (bsum a b).fR ((bsum a b).keyOps M) u j = g at ih₁ ih₂ ⊢
      rw [bsum_ent]; erw [List.map_append, List.sum_append, List.map_map, List.map_map]
      have h1 : ∀ e : TKey V d × Matrix (Fin a.r) (Fin a.r) ℚ,
          ∑ q : Fin (a.r + b.r), coreAt j (e.1, blk₁ (rb := b.r) e.2) (Fin.castAdd b.r p) q •
            M e.1 (g q) =
          ∑ q, coreAt j e p q • M e.1 (agg a.cores a.fR (a.keyOps M) u j q) := by
        intro e
        rw [Fin.sum_univ_add]
        simp only [coreAt_apply, blk₁, Fin.addCases_left, Fin.addCases_right, ih₁]
        simp
      have h2 : ∀ e : TKey V d × Matrix (Fin b.r) (Fin b.r) ℚ,
          ∑ q : Fin (a.r + b.r), coreAt j (e.1, blk₂ (ra := a.r) e.2) (Fin.castAdd b.r p) q •
            M e.1 (g q) = 0 := by
        intro e
        refine Finset.sum_eq_zero fun q _ => ?_
        simp [coreAt_apply, blk₂]
      calc _ = (List.map (fun e => ∑ q, coreAt j e p q • M e.1 (agg a.cores a.fR (a.keyOps M) u j q))
              a.ent).sum + (List.map (fun _ => (0 : E)) b.ent).sum := by
            congr 2
            · exact List.map_congr_left fun e _ => h1 e
            · exact List.map_congr_left fun e _ => h2 e
        _ = _ := by simp
    · intro p
      refine (agg_succ_eq (bsum a b) M u j (Fin.natAdd a.r p)).trans ?_
      rw [agg_succ_eq]
      generalize agg (bsum a b).cores (bsum a b).fR ((bsum a b).keyOps M) u j = g at ih₁ ih₂ ⊢
      rw [bsum_ent]; erw [List.map_append, List.sum_append, List.map_map, List.map_map]
      have h1 : ∀ e : TKey V d × Matrix (Fin a.r) (Fin a.r) ℚ,
          ∑ q : Fin (a.r + b.r), coreAt j (e.1, blk₁ (rb := b.r) e.2) (Fin.natAdd a.r p) q •
            M e.1 (g q) = 0 := by
        intro e
        refine Finset.sum_eq_zero fun q _ => ?_
        simp [coreAt_apply, blk₁]
      have h2 : ∀ e : TKey V d × Matrix (Fin b.r) (Fin b.r) ℚ,
          ∑ q : Fin (a.r + b.r), coreAt j (e.1, blk₂ (ra := a.r) e.2) (Fin.natAdd a.r p) q •
            M e.1 (g q) =
          ∑ q, coreAt j e p q • M e.1 (agg b.cores b.fR (b.keyOps M) u j q) := by
        intro e
        rw [Fin.sum_univ_add]
        simp only [coreAt_apply, blk₂, Fin.addCases_left, Fin.addCases_right, ih₂]
        simp
      calc _ = (List.map (fun _ => (0 : E)) a.ent).sum + (List.map (fun e => ∑ q, coreAt j e p q •
              M e.1 (agg b.cores b.fR (b.keyOps M) u j q)) b.ent).sum := by
            congr 2
            · exact List.map_congr_left fun e _ => h1 e
            · exact List.map_congr_left fun e _ => h2 e
        _ = _ := by simp

theorem valT_bsum (t : ℕ) (v : E) :
    (bsum a b).valT t M u v = a.valT t M u v + b.valT t M u v := by
  unfold valT mpObjective
  rw [← inner_add_right]
  congr 1
  refine (Fin.sum_univ_add (fun p : Fin (a.r + b.r) =>
    (bsum a b).eR p • agg (bsum a b).cores (bsum a b).fR ((bsum a b).keyOps M) u t p)).trans ?_
  simp only [(agg_bsum a b M u t).1, (agg_bsum a b M u t).2]
  simp [eR, bsum]

end BSum

/-- Bit size of a rational matrix. -/
def msz {r : ℕ} (C : Matrix (Fin r) (Fin r) ℚ) : ℕ := ∑ i, ∑ j, sizeQ (C i j)

theorem msz_blk₁ {ra rb : ℕ} (C : Matrix (Fin ra) (Fin ra) ℚ) :
    msz (blk₁ (rb := rb) C) = msz C + ra * rb + rb * (ra + rb) := by
  simp [msz, blk₁, Fin.sum_univ_add, Finset.sum_add_distrib]
  ring

theorem msz_blk₂ {ra rb : ℕ} (C : Matrix (Fin rb) (Fin rb) ℚ) :
    msz (blk₂ (ra := ra) C) = msz C + ra * (ra + rb) + rb * ra := by
  simp [msz, blk₂, Fin.sum_univ_add, Finset.sum_add_distrib]
  ring

theorem size_eq (o : ObjRepT V d) : o.size = o.r + o.ent.length +
    (o.ent.map fun e => e.1.size + msz e.2).sum + ∑ i, (sizeQ (o.f i) + sizeQ (o.e i)) := rfl

theorem list_sum_map_add_const {α : Type*} (l : List α) (g : α → ℕ) (c : ℕ) :
    (l.map fun e => g e + c).sum = (l.map g).sum + l.length * c := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; ring

theorem size_bsum (a b : ObjRepT V d) : (bsum a b).size = a.size + b.size +
    a.ent.length * (a.r * b.r + b.r * (a.r + b.r)) + b.ent.length * (a.r * (a.r + b.r) + b.r * a.r) := by
  rw [size_eq, size_eq a, size_eq b]
  have h1 : (bsum a b).ent.length = a.ent.length + b.ent.length := by simp [bsum]
  have h2 : ((bsum a b).ent.map fun e => e.1.size + msz e.2).sum =
      (a.ent.map fun e => e.1.size + msz e.2).sum + a.ent.length * (a.r * b.r + b.r * (a.r + b.r)) +
      ((b.ent.map fun e => e.1.size + msz e.2).sum + b.ent.length * (a.r * (a.r + b.r) + b.r * a.r)) := by
    rw [bsum_ent]
    erw [List.map_append, List.sum_append, List.map_map, List.map_map]
    rw [← list_sum_map_add_const, ← list_sum_map_add_const]
    congr 2
    · exact List.map_congr_left fun e _ => by
        show e.1.size + msz (blk₁ (rb := b.r) e.2) = e.1.size + msz e.2 + _
        rw [msz_blk₁]; ring
    · exact List.map_congr_left fun e _ => by
        show e.1.size + msz (blk₂ (ra := a.r) e.2) = e.1.size + msz e.2 + _
        rw [msz_blk₂]; ring
  have h3 : ∑ i : Fin (bsum a b).r, (sizeQ ((bsum a b).f i) + sizeQ ((bsum a b).e i)) =
      ∑ i, (sizeQ (a.f i) + sizeQ (a.e i)) + ∑ i, (sizeQ (b.f i) + sizeQ (b.e i)) := by
    exact (Fin.sum_univ_add (fun i : Fin (a.r + b.r) =>
      sizeQ (Fin.append a.f b.f i) + sizeQ (Fin.append a.e b.e i))).trans (by simp)
  rw [h1, h2, h3]
  show a.r + b.r + _ + _ + _ = _
  ring

theorem len_le_size (o : ObjRepT V d) : o.ent.length ≤ o.size := by unfold size; omega

/-- **Iterated block sums**, with exact width and entry count and the padding bound. -/
theorem objSum_strong : ∀ {m : ℕ} (o : Fin m → ObjRepT V d), ∃ s : ObjRepT V d,
    (∀ (t : ℕ) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u v : E)
        (M : TKey V d → E →L[ℝ] E), s.valT t M u v = ∑ i, (o i).valT t M u v) ∧
    s.r = ∑ i, (o i).r ∧ s.ent.length = ∑ i, (o i).ent.length ∧
    s.size ≤ ∑ i, (o i).size + (∑ i, (o i).ent.length) * (∑ i, (o i).r) ^ 2
  | 0, o => ⟨zero, fun t E _ _ u v M => by simp [valT_zero], by simp [zero], by simp [zero],
      by simp [zero, size]⟩
  | m + 1, o => by
    obtain ⟨s, hv, hr, hl, hs⟩ := objSum_strong (fun i => o (Fin.castSucc i))
    refine ⟨bsum s (o (Fin.last m)), fun t E _ _ u v M => ?_, ?_, ?_, ?_⟩
    · rw [valT_bsum, hv, Fin.sum_univ_castSucc (fun i => (o i).valT t M u v)]
    · rw [Fin.sum_univ_castSucc (fun i => (o i).r), ← hr]; rfl
    · rw [Fin.sum_univ_castSucc (fun i => (o i).ent.length), ← hl]; simp [bsum]
    · rw [size_bsum, Fin.sum_univ_castSucc (fun i => (o i).ent.length),
        Fin.sum_univ_castSucc (fun i => (o i).r), Fin.sum_univ_castSucc (fun i => (o i).size), hl, hr]
      generalize ∑ i, (o (Fin.castSucc i)).ent.length = L at hs ⊢
      generalize ∑ i, (o (Fin.castSucc i)).r = R at hs ⊢
      generalize ∑ i, (o (Fin.castSucc i)).size = S at hs ⊢
      nlinarith [hs, Nat.zero_le (L * R ^ 2), Nat.zero_le ((o (Fin.last m)).ent.length *
        (o (Fin.last m)).r ^ 2)]

end ObjRepT

namespace I4

/-- **Node OBJSUM (proved) — block sums of objectives** (algorithm.md §4).

Source: "the remaining objectives can be added by block sums on the same alphabet."

Iterated binary block sums (`ObjRepT.bsum`): the value is the sum of the values; the size is at
most `S + (Σ len)(Σ r)² ≤ (S + 1)³` with `S` the sum of the sizes (`sizeQ 0 = 1` for the padding
cells). -/
theorem objSum_exists {V : Type} [DecidableEq V] {d m : ℕ} (o : Fin m → ObjRepT V d) :
    ∃ s : ObjRepT V d,
      (∀ (t : ℕ) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u v : E)
          (M : TKey V d → E →L[ℝ] E), s.valT t M u v = ∑ i, (o i).valT t M u v) ∧
      s.size ≤ (∑ i, (o i).size + 1) ^ 3 := by
  obtain ⟨s, hv, -, -, hs⟩ := ObjRepT.objSum_strong o
  refine ⟨s, hv, hs.trans ?_⟩
  have hL : ∑ i, (o i).ent.length ≤ ∑ i, (o i).size :=
    Finset.sum_le_sum fun i _ => ObjRepT.len_le_size _
  have hR : ∑ i, (o i).r ≤ ∑ i, (o i).size := Finset.sum_le_sum fun i _ => ObjRepT.r_le_size _
  generalize ∑ i, (o i).ent.length = L at hL ⊢
  generalize ∑ i, (o i).r = R at hR ⊢
  generalize ∑ i, (o i).size = S at hL hR ⊢
  have h1 : L * R ^ 2 ≤ S * S ^ 2 := Nat.mul_le_mul hL (Nat.pow_le_pow_left hR 2)
  nlinarith [h1]

end I4

end CritFPTAS
