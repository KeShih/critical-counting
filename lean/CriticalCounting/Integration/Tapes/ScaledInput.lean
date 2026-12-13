import CriticalCounting.Integration.Tapes.GramBounds
import CriticalCounting.Integration.Tapes.FirstOrder

/-!
# Integer realization of the binary Gram message

Assign each pair position to the site selected by pend. If a pair is
untouched it still contributes a scale factor B, representing 1. Thus
across all sites each pair is paid for exactly twice. A boundary subtree
uses the index of its root only; dummy factors m restore the unused
positions, not an enumeration over their full index vectors.

Integration notes (review). Scope (review). Input.entry is executable Lean code on the supplied data: integer tables kern = κ·A and pair = φ·B (dummy kernel rows included), a complete key list dom, the representative array R, and one query (t, y, z, z') over full blocks. Input.entry_cast proves that it equals T.binOracle fs t R y z z' · tableScale N M K A B, i.e. exactly the oracle used by binaryOutput (= gramTrue), with the same scale as GramBounds.Table.hg; via gramTable = binOracle ∘ expand this gives the compact-table entries. This removes, for a single Gram entry, the GramBounds caveat that no integer message passing is formalised. The statement is informative only for A > 0 and B > 0: with A = 0 or B = 0 the identity is 0 = 0. message_bound bounds only the tabulated rows and boundary leaf values by tableScale. It bounds neither the partial sums and products inside updateRow, leafZ and the root product nor the bit size of R. No Table/IntegerGreedy book is constructed from an Input here, the representatives R are inputs rather than computed, and integer_error is still tied to the Classical labelling. No integer program end to end is therefore proved to output the bounded estimate. No query schedule, operation count or running-time statement is made. Words such as 'cached' and 'never M^N expansion' describe the shape of the definitions, not proved costs; each call reruns the DP over nodes 0..t. Only binary pair factors are covered (no arity induction, Tape 2/3, multicomponent observations or branching split). The repository file differs from the receipt's replayed file (sha f3bb3877) only by the unused-simp-argument fix at line 164.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-scaled-input (sha256 f3bb3877...; one unused simp argument removed on integration); rechecked here.

Integration notes (review). First-order journal patch (resumed-forecast-20261213/ising-first-order-journal). Input.entry now reads its root product from FirstOrder.totalList, an explicit row list, instead of CachedMessages.total. The two are equal by FirstOrder.totalList_eq, unconditionally. The statement of entry_cast is unchanged; its proof rewrites through totalList_eq. message_bound is unchanged and still concerns the specification `rows`. Its bound applies to the journal cells only through FirstOrder.read_build, which is not restated here. The replacement is a change of definition shape and says nothing about cost. Each entry call still rebuilds a journal for nodes 0..t and re-evaluates leafZ at every boundary read. Earlier remarks that the compiled rows are closures recomputed on each lookup described the CachedMessages form. That form is no longer called by entry, but no cost or compiled-code property of the new form is proved.

First-order patch from the Dot helper handoff resumed-forecast-20261213/ising-first-order-journal (patch Journal.diff; sha256 30d09ea9...); rechecked here.
-/

set_option linter.unusedSectionVars false
open Finset

namespace CriticalCounting.Integration.Tapes.Compact.DP

variable {N M K A B : ℕ} [NeZero M] {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    (T : MarkovForest N σ) (fs : Fin K → PairFactor N σ)

/-- Integer encoding of the original local tables (not the Gram oracle). -/
structure Input (a b : ℕ) where
  kern : Fin N → Option σ → σ → ℤ
  pair : Fin K → σ → σ → ℤ
  hk : ∀ v y s, (kern v y s : ℝ) = T.κ v y s * a
  hp : ∀ k x y, (pair k x y : ℝ) = (fs k).φ x y * b

theorem input_nonempty (ha : ∀ v y s, Clears A (T.κ v y s))
    (hb : ∀ k x y, Clears B ((fs k).φ x y)) : Nonempty (Input T fs A B) := by
  unfold Clears at ha hb
  choose a ha using ha
  choose b hb using hb
  exact ⟨⟨a,b,fun v y s => (ha v y s).symm, fun k x y => (hb k x y).symm⟩⟩

def owned (t w : Fin N) : Finset (Fin K) :=
  univ.filter fun k => T.pend t (fs k) = w

def part (t : Fin N) (b : ℕ) (w : Fin N) : ℕ := ∏ _ ∈ owned T fs t w, b

def site (t : Fin N) (b : ℕ) (w : Fin N) : ℕ := part T fs t b w * part T fs t b w

lemma site_pos (t : Fin N) (hb : 0 < B) (w : Fin N) : 0 < site T fs t B w := by
  have hp : 0 < part T fs t B w := prod_pos fun _ _ => hb
  exact Nat.mul_pos hp hp

/-- Each pair position belongs to exactly one endpoint, even for loops. -/
lemma prod_part (t : Fin N) (b : ℕ) : (∏ w, part T fs t b w) = b^K := by
  unfold part owned
  rw [Finset.prod_fiberwise univ (fun k => T.pend t (fs k)) (fun _ => b),
    prod_const, card_univ, Fintype.card_fin]

theorem scale_gram (t : Fin N) (a m b : ℕ) :
    allScale a m (site T fs t b) = tableScale N m K a b := by
  unfold allScale site tableScale
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, mul_pow,
    prod_mul_distrib, prod_part]
  ring

def parentFlag (t : Fin N) (y : Option σ) (w : Fin N) (s : σ) : ℤ :=
  match T.par t with
  | some v => if w = v then (if some s = y then 1 else 0) else 1
  | none => if w = t then (if (none : Option σ) = y then 1 else 0) else 1

theorem parentFlag_cast (t : Fin N) (y : Option σ) (w : Fin N) (s : σ) :
    (parentFlag T t y w s : ℝ) = T.indFn t y w s := by
  cases h : T.par t <;> simp only [parentFlag, MarkovForest.indFn, h] <;>
    split_ifs <;> simp

lemma ind_abs (t : Fin N) (y : Option σ) (w : Fin N) (s : σ) :
    |T.indFn t y w s| ≤ 1 := by
  cases h : T.par t <;> simp only [MarkovForest.indFn, h] <;> split_ifs <;> simp

lemma ublk_abs (t : Fin N) (R : Reps N σ M) (z : Blk N σ M) (w : Fin N) (s : σ) :
    |T.ublk fs t R z w s| ≤ 1 := by
  rw [MarkovForest.ublk, Finset.abs_prod]
  refine prod_le_one (fun _ _ => abs_nonneg _) fun k _ => ?_
  unfold MarkovForest.pψ
  split_ifs <;> exact (fs k).abs_le _ _

theorem gf_abs (t : Fin N) (R : Reps N σ M) (y : Option σ) (z z' : Blk N σ M)
    (w : Fin N) (s : σ) : |T.binGf fs t R y z z' w s| ≤ 1 := by
  rw [MarkovForest.binGf, abs_mul, abs_mul]
  exact mul_le_one₀ (mul_le_one₀ (ublk_abs T fs t R z w s) (abs_nonneg _)
    (ublk_abs T fs t R z' w s)) (abs_nonneg _) (ind_abs T t y w s)

namespace Input

variable {T : MarkovForest N σ} {fs : Fin K → PairFactor N σ} (I : Input T fs A B)

def readPair (t : Fin N) (R : Reps N σ M) (z : Blk N σ M) (k : Fin K) (s : σ) : ℤ :=
  if T.anc t (fs k).a = true then
    I.pair k (T.blk t R z (fs k).a)
      (if T.anc t (fs k).b = true then T.blk t R z (fs k).b else s)
  else I.pair k s (T.blk t R z (fs k).b)

lemma readPair_cast (t : Fin N) (R : Reps N σ M) (z : Blk N σ M) (k : Fin K) (s : σ) :
    (I.readPair t R z k s : ℝ) = T.pψ t R z (fs k) s * B := by
  unfold readPair MarkovForest.pψ
  split_ifs <;> exact I.hp k _ _

def localProd (t : Fin N) (R : Reps N σ M) (z : Blk N σ M) (w : Fin N) (s : σ) : ℤ :=
  ∏ k ∈ owned T fs t w, if T.ptouched t (fs k) = true then I.readPair t R z k s else (B : ℤ)

lemma localProd_cast (t : Fin N) (R : Reps N σ M) (z : Blk N σ M) (w : Fin N) (s : σ) :
    (I.localProd t R z w s : ℝ) = T.ublk fs t R z w s * part T fs t B w := by
  have he : (owned T fs t w).filter (fun k => T.ptouched t (fs k) = true) =
      univ.filter (fun k => T.ptouched t (fs k) = true ∧ T.pend t (fs k) = w) := by
    ext k
    simp [owned, and_comm]
  have hp (k : Fin K) :
      ((if T.ptouched t (fs k) = true then I.readPair t R z k s else (B : ℤ) : ℤ) : ℝ) =
        (if T.ptouched t (fs k) = true then T.pψ t R z (fs k) s else 1) * B := by
    split_ifs <;> simp [I.readPair_cast]
  rw [localProd, Int.cast_prod, prod_congr (show owned T fs t w = owned T fs t w from rfl) (fun k _ => hp k),
    prod_mul_distrib, ← prod_filter, he, part, Nat.cast_prod, MarkovForest.ublk]

def gf (t : Fin N) (R : Reps N σ M) (y : Option σ) (z z' : Blk N σ M)
    (w : Fin N) (s : σ) : ℤ :=
  I.localProd t R z w s * I.localProd t R z' w s * parentFlag T t y w s

theorem gf_cast (t : Fin N) (R : Reps N σ M) (y : Option σ) (z z' : Blk N σ M)
    (w : Fin N) (s : σ) :
    (I.gf t R y z z' w s : ℝ) = T.binGf fs t R y z z' w s * site T fs t B w := by
  rw [gf, Int.cast_mul, Int.cast_mul, I.localProd_cast, I.localProd_cast,
    parentFlag_cast, MarkovForest.binGf, site, Nat.cast_mul]
  ring

end Input


/-- One boundary datum per parent state. Each summand uses a *single*
representative for the entire boundary subtree. -/
def leafZ (a : ℕ) (R : Reps N σ M) (G : Fin N → σ → ℤ) (u : Fin N) (y : Option σ) : ℤ :=
  ∑ i : Fin M, ∏ w ∈ below T u,
    (a : ℤ) * (if u = w then 1 else (M : ℤ)) * G w (R u y i w)

lemma leaf_scale (a : ℕ) (m : ℕ) [NeZero m] (H : Fin N → ℕ) (u : Fin N) :
    (∏ w ∈ below T u, (a : ℝ) * (if u = w then 1 else (m : ℝ)) * H w) =
        (m : ℝ)⁻¹ * scale T a m H u := by
  have h := prod_ite_eq_of_mem (below T u) u (fun _ => (m : ℝ))
    ((mem_below T).mpr (T.anc_self u))
  let p := fun w => (a : ℝ) * (if u = w then 1 else (m : ℝ)) * H w
  have he : (m : ℝ) * (∏ w ∈ below T u, p w) = (scale T a m H u : ℝ) := by
    refine Eq.trans (congrArg (fun x => x * (∏ w ∈ below T u, p w)) h.symm) ?_
    rw [← prod_mul_distrib, scale, Nat.cast_prod]
    refine prod_congr rfl fun w _ => ?_
    simp only [p, Nat.cast_mul]
    split_ifs <;> ring
  rw [← he, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (NeZero.ne m))]

theorem leafZ_cast (a : ℕ) (R : Reps N σ M) (f : Fin N → σ → ℝ) (H : Fin N → ℕ)
    (G : Fin N → σ → ℤ) (hG : ∀ w s, (G w s : ℝ) = f w s * H w)
    (u : Fin N) (y : Option σ) :
    (leafZ T a R G u y : ℝ) = T.leafMsg R f u y * scale T a M H u := by
  rw [leafZ, Int.cast_sum, MarkovForest.leafMsg, mul_assoc, sum_mul, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Int.cast_prod]
  let p := fun w => (a : ℝ) * (if u = w then 1 else (M : ℝ)) * H w
  calc
    _ = ∏ w ∈ below T u, f w (R u y i w) * p w := by
          refine prod_congr rfl fun w _ => ?_
          simp only [Int.cast_mul, Int.cast_natCast, hG, p]
          split_ifs <;> simp <;> ring
    _ = _ := by
          rw [prod_mul_distrib, show (∏ w ∈ below T u, p w) = _ from leaf_scale T a M H u]
          unfold below
          ring

theorem leaf_abs (R : Reps N σ M) (f : Fin N → σ → ℝ) (hf : ∀ w s, |f w s| ≤ 1)
    (u : Fin N) (y : Option σ) : |T.leafMsg R f u y| ≤ 1 := by
  rw [MarkovForest.leafMsg, abs_mul, abs_of_nonneg (show 0 ≤ (M : ℝ)⁻¹ by positivity)]
  refine le_trans ?_ (inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne M) :
    (M : ℝ) ≠ 0)).le
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin M, (1 : ℝ) := by
          refine sum_le_sum fun i _ => ?_
          rw [Finset.abs_prod]
          exact prod_le_one (fun _ _ => abs_nonneg _) fun _ _ => hf _ _
    _ = _ := by simp

namespace Input

variable {T : MarkovForest N σ} {fs : Fin K → PairFactor N σ} (I : Input T fs A B)

def data (t : Fin N) (R : Reps N σ M) (y : Option σ) (z z' : Blk N σ M) :
    Data T (T.binGf fs t R y z z') (T.leafMsg R (T.binGf fs t R y z z'))
      A M (site T fs t B) where
  K := I.kern
  G := I.gf t R y z z'
  Z := leafZ T A R (I.gf t R y z z')
  hK := I.hk
  hG := I.gf_cast t R y z z'
  hZ := leafZ_cast T A R _ _ _ (I.gf_cast t R y z z')

/-- One ordered Gram pair, from the local input and the current representatives. -/
def entry (dom : List (Option σ)) (t : Fin N) (R : Reps N σ M) (y : Option σ)
    (z z' : Blk N σ M) : ℤ :=
  let D := I.data t R y z z'
  totalList T.children dom M (t.val+1) D.K D.G D.Z (T.front 0)

theorem entry_cast (dom : List (Option σ)) (hall : ∀ y, y ∈ dom)
    (t : Fin N) (R : Reps N σ M) (y : Option σ) (z z' : Blk N σ M) :
    (I.entry dom t R y z z' : ℝ) = T.binOracle fs t R y z z' * tableScale N M K A B := by
  have h := (I.data t R y z z').total_cast dom hall t.isLt
  rw [scale_gram] at h
  simp only [entry, totalList_eq]
  exact h

theorem message_bound (ha : 0 < A) (hb : 0 < B)
    (dom : List (Option σ)) (hall : ∀ y, y ∈ dom)
    (t : Fin N) (R : Reps N σ M) (y : Option σ) (z z' : Blk N σ M)
    (k : ℕ) (hk : k ≤ t.val+1) (u : Fin N) (hu : t.val+1-k ≤ u.val) (x : Option σ) :
    let D := I.data t R y z z'
    (rows T.children dom M (t.val+1) D.K D.G D.Z k u x).natAbs ≤ tableScale N M K A B := by
  have hf := gf_abs T fs t R y z z'
  have h := (I.data t R y z z').rows_bound ha (NeZero.pos M) (site_pos T fs t hb)
    hf (leaf_abs T R _ hf) dom hall t.isLt k hk u hu x
  rw [scale_gram] at h
  exact h

end Input
end CriticalCounting.Integration.Tapes.Compact.DP
