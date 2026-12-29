import CritFPTAS.engaN_herdPoolM_time_le
import CritFPTAS.CITNM_coreM_time_le
import CritFPTAS.MSARunN_mixUVM_val
import CritFPTAS.MSARunN_schedM_val
import CritFPTAS.CompCN_cutsQ_ok
import CritFPTAS.CompCN_compressWith_size
import CritFPTAS.IntegT4KDB
import CritFPTAS.citnN_citN_size
import CritFPTAS.KEnum2Final
import CritFPTAS.lopercN_sepQM_time_le
import CritFPTAS.lopercN_extract_bits
import CritFPTAS.lopercN_lmoPercM_time_le
import CritFPTAS.engaN_dampQM_time_of_engine

/-! RUN-M T7 (MSARunNodes.lean:313) uses CN-M1 and CN-M2. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 300000
set_option Elab.async false

namespace CritFPTAS.MSARun

open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Cost
open CriticalCounting.Walks.Solve (tabM readM readV isZeroQ schur tabM_val readM_val readV_val)
open CritFPTAS.KEnum



set_option quotPrecheck false in
local notation "U_citNM_val" =>
  (∀ {d : ℕ} (p : Prec) (ceK : ℕ) {V : Type} [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗)
    (lawM : Fin 𝔗.k → ℕ → Option V → V → Letter d → List V → TimeM ℚ)
    (hL : ∀ i j p c ℓ T, (lawM i j p c ℓ T).val = 𝔗.law i j p c ℓ T) (h : ℕ) (η : ℚ),
    (CITNM.citNM p (Fintype.card V) ceK P 𝔗 sE lawM h η).val = CITN.citN p V P 𝔗 sE h η)

set_option quotPrecheck false in
local notation "U_citNM_time" =>
  (∀ {d : ℕ}, ∀ kθ kp : ℕ, ∃ C : ℕ, ∀ (kc ceK cL N : ℕ) (V : Type) [Fintype V]
    [DecidableEq V] (P : DirectedProblem V d) (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗)
    (lawM : Fin 𝔗.k → ℕ → Option V → V → Letter d → List V → TimeM ℚ) (h : ℕ) (η : ℚ)
    (K Ns mm B : ℕ), 0 < η → CITNM.LawHonest 𝔗 lawM cL →
    (∀ i j p c ℓ, (sE.L i j p c ℓ).length ≤ N) → TabBound 𝔗 K Ns mm B →
      (CITNM.citNM ⟨kθ, kp, kc⟩ (Fintype.card V) ceK P 𝔗 sE lawM h η).time ≤
        (ceK + 1) *
          (Fintype.card V + tabW d K Ns mm B + (N + 1) ^ 𝔗.k + h + sizeQ η + ⌈η⁻¹⌉₊ + cL + 2) ^ C)

namespace CT
open Matrix CompC CompC.N
open LOPerc.N (exB_finsum lmoT_tabM_le)
variable {r n f σ N : ℕ}

-- Each future list of grid vectors gives a possible sequence of Schur pivots.
private def gram (Q : Matrix (Fin r) (Fin r) ℚ) (x : Fin n → Fin r → ℚ) :
    Matrix (Fin n) (Fin n) ℚ := fun i j => x i ⬝ᵥ Q *ᵥ x j

private def Levels (N f σ : ℕ) (Q : Matrix (Fin r) (Fin r) ℚ) : Prop :=
  ∀ n, n ≤ f + 2 → ∀ x : Fin n → Fin r → ℚ, (∀ i j, sizeQ (x i j) ≤ 2 * N + 2) →
    KLA.LDLLev σ n (gram Q x)

private theorem startLevels : ∃ D : ℕ, ∀ r N f : ℕ,
    Levels N f ((f + 2 + sumSz r (2 * N + 2 + (2 * N + 2)) + 2) ^ D)
      (1 : Matrix (Fin r) (Fin r) ℚ) := by
  obtain ⟨D, hD⟩ := KLA.ldlLev_bits
  refine ⟨D, fun r N f n hn x hx => KLA.LDLLev.mono
    (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add_right hn _) 2) D)
    (hD n _ _ ?_)⟩
  intro i j
  simp only [gram, one_mulVec]
  exact exB_finsum _ (fun k => (sizeQ_mul_le _ _).trans (Nat.add_le_add (hx i k) (hx j k))) le_rfl

private theorem Levels.bits {Q : Matrix (Fin r) (Fin r) ℚ} (h : Levels N f σ Q)
    (i : Fin r) (x : Fin r → ℚ) (hx : ∀ j, sizeQ (x j) ≤ 2 * N + 2) :
    sizeQ ((Q *ᵥ x) i) ≤ σ := by
  let y : Fin 2 → Fin r → ℚ := ![Pi.single i 1, x]
  have hy : ∀ k j, sizeQ (y k j) ≤ 2 * N + 2 := by
    intro k j
    fin_cases k
    · change sizeQ ((Pi.single i 1 : Fin r → ℚ) j) ≤ _
      rw [Pi.single_apply]
      split <;> simp
    · exact hx j
  have hl := h 2 (by omega) y hy
  rw [KLA.LDLLev] at hl
  have ht := hl.1 0 1
  change sizeQ (Pi.single i 1 ⬝ᵥ Q *ᵥ x) ≤ σ at ht
  rwa [single_one_dotProduct] at ht

private theorem Levels.entry {Q : Matrix (Fin r) (Fin r) ℚ} (h : Levels N f σ Q)
    (i j : Fin r) : sizeQ (Q i j) ≤ σ := by
  have ht := h.bits i (Pi.single j 1) (by
    intro k
    rw [Pi.single_apply]
    split <;> simp)
  rw [mulVec_single_one] at ht
  exact ht

private theorem Levels.step {Q : Matrix (Fin r) (Fin r) ℚ} (h : Levels N (f+1) σ Q)
    (hs : Qᵀ = Q) (hi : Q * Q = Q)
    (g : Fin r → ℚ) (hg : ∀ i, sizeQ (g i) ≤ 2 * N + 2)
    (hb : 0 < (Q *ᵥ g) ⬝ᵥ (Q *ᵥ g)) :
    Levels N f σ (KLA.projRankOne Q (Q *ᵥ g)) := by
  intro n hn x hx
  have hl := h (n+1) (by omega) (Fin.cons g x) (by
    intro i j
    cases i using Fin.cases
    · exact hg j
    · exact hx _ j)
  rw [KLA.LDLLev] at hl
  have hgQ (v : Fin r → ℚ) : g ⬝ᵥ Q *ᵥ v = (Q *ᵥ g) ⬝ᵥ v := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hs]
  have hβ : g ⬝ᵥ Q *ᵥ g = (Q *ᵥ g) ⬝ᵥ (Q *ᵥ g) := by
    rw [← hgQ (Q *ᵥ g), mulVec_mulVec, hi]
  have hq : KLA.projRankOne Q (Q *ᵥ g) = Q - rk1 (Q *ᵥ g) := by
    ext i j
    simp only [KLA.projRankOne, rk1, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul,
      dotProduct, div_eq_inv_mul]
  rw [hq, show gram (Q - rk1 (Q *ᵥ g)) x = schur (gram Q (Fin.cons g x)) from by
    ext i j
    simp only [gram, schur, Fin.cons_succ, Fin.cons_zero, sub_mulVec, rk1_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, hβ, hgQ]
    ring]
  exact hl.2.2 (show 0 < g ⬝ᵥ Q *ᵥ g by rw [hβ]; exact hb)


variable {Z a b c e : ℕ}

private theorem idx (i : Fin n) (h : n ≤ Z ^ a) : i.val ≤ Z ^ a :=
  i.isLt.le.trans h

private theorem bp {x : ℕ} (k : ℕ) (hx : x ≤ Z ^ a) : x ^ k ≤ Z ^ (a * k) :=
  (Nat.pow_le_pow_left hx k).trans_eq (pow_mul Z a k).symm

private theorem plain {x : ℕ} (hx : x ≤ Z ^ a) : x ≤ (e+1) * Z ^ a :=
  hx.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

private theorem wplus {x y : ℕ} (h : 2 ≤ Z) (hx : x ≤ (e+1) * Z ^ a)
    (hy : y ≤ (e+1) * Z ^ b) : x+y ≤ (e+1) * Z ^ (a+b+1) :=
  (Nat.add_le_add hx hy).trans (by
    rw [← mul_add]
    exact Nat.mul_le_mul_left _ (zpow_add_le' h le_rfl le_rfl))

private theorem wmul {x y : ℕ} (hx : x ≤ Z ^ a) (hy : y ≤ (e+1) * Z ^ b) :
    x*y ≤ (e+1) * Z ^ (a+b) :=
  (Nat.mul_le_mul hx hy).trans_eq (by rw [pow_add, mul_left_comm])

private theorem bsum (h : 2 ≤ Z) (hn : n ≤ Z ^ a) (hs : σ ≤ Z ^ b) :
    sumSz n σ ≤ Z ^ (2 + (a + b) + b + 1 + a + 1 + 4 + 1) := by
  unfold sumSz
  exact zpow_add_le' (i := 2 + (a + b) + b + 1 + a + 1) (j := 4) h (zpow_add_le' h (zpow_add_le' h
    (zpow_mul_le (zpow_const_le h 2) (zpow_mul_le hn hs)) hs)
    ((size_le_self _).trans hn)) (zpow_const_le h 4)

private theorem vsum {g : Fin n → TimeM ℚ} (h : 2 ≤ Z) (hn : n ≤ Z ^ a)
    (hs : ∀ i, sizeQ (g i).val ≤ Z ^ b) :
    sizeQ (sumF g).val ≤ Z ^ (2 + (a + b) + b + 1 + a + 1 + 4 + 1) :=
  (sizeQ_sumF_le g hs le_rfl).trans (bsum h hn le_rfl)

private theorem tsum {g : Fin n → TimeM ℚ} (h : 2 ≤ Z) (hn : n ≤ Z ^ a)
    (ht : ∀ i, (g i).time ≤ Z ^ c) (hs : ∀ i, sizeQ (g i).val ≤ Z ^ b) :
    (sumF g).time ≤ Z ^ (a + (c + ((2 + (2 + (a + b) + b + 1 + a + 1 + 4 + 1) + 1) * 2) + 1)) :=
  (sumF_time_sz g le_rfl ht hs).trans (zpow_mul_le hn
    (zpow_add_le' h le_rfl (bp 2 (zpow_succ_le h
      (zpow_mul_le (zpow_const_le h 2) (bsum h hn le_rfl))))))

private theorem ttab {α : Type} {g : Fin n → TimeM α} {x : α} (h : 2 ≤ Z)
    (hn : n ≤ Z ^ a) (ht : ∀ i, (g i).time ≤ Z ^ b) :
    (tabM n g x).time ≤ Z ^ (a+b+a+1+1) :=
  (lmoT_tabM_le g x hn ht).trans (zpow_succ_le h (zpow_add_le' h (zpow_mul_le le_rfl le_rfl) le_rfl))

private theorem ttabF {α : Type} {g : Fin n → TimeM α} (h : 2 ≤ Z)
    (hn : n ≤ Z ^ a) (ht : ∀ i, (g i).time ≤ Z ^ b) :
    (tabF g).time ≤ Z ^ (a+(b+1)+1) :=
  (tabF_time_le g ht).trans (zpow_succ_le h (zpow_mul_le hn (zpow_succ_le h le_rfl)))

private theorem bchoice {x y : ℕ} {p : Prop} [Decidable p] (h : 2 ≤ Z)
    (hx : x ≤ Z ^ a) (hy : y ≤ Z ^ b) :
    (if p then x else y) ≤ Z ^ (a+b+1) :=
  (show (if p then x else y) ≤ x+y by split <;> omega).trans (zpow_add_le' h hx hy)

private theorem bdchoice {p : Prop} [Decidable p] {x : p → ℕ} {y : ¬p → ℕ} (h : 2 ≤ Z)
    (hx : ∀ i, x i ≤ Z ^ a) (hy : ∀ i, y i ≤ Z ^ b) :
    (if i : p then x i else y i) ≤ Z ^ (a+b+1) := by
  apply le_trans _ (zpow_add_le' h (le_refl (Z^a)) (le_refl (Z^b)))
  split
  · next hi => exact (hx hi).trans (Nat.le_add_right _ _)
  · next hi => exact (hy hi).trans (Nat.le_add_left _ _)

private theorem wchoice {x y : ℕ} {p : Prop} [Decidable p] (h : 2 ≤ Z)
    (hx : x ≤ (e+1)*Z ^ a) (hy : y ≤ (e+1)*Z ^ b) :
    (if p then x else y) ≤ (e+1)*Z ^ (a+b+1) :=
  (show (if p then x else y) ≤ x+y by split <;> omega).trans (wplus h hx hy)

private theorem base {x : ℕ} (hx : x ≤ Z) : x ≤ Z ^ 1 := by rwa [pow_one]


private theorem powCost (x k : ℕ) :
    (powNM x k).val = x^k ∧
    (powNM x k).time ≤ k * (k * x + 1 + x + 1)^2 := by
  induction k with
  | zero => simp [powNM]
  | succ k ih =>
    simp only [powNM, time_bind, val_bind, mulN, val_charge, time_charge, sizeN, ih.1,
      pow_succ x k, Nat.succ_mul, true_and]
    have hb := (size_pow_le x k).trans (Nat.add_le_add_right (Nat.mul_le_mul_left k (size_le_self x)) 1)
    have hx := size_le_self x
    exact Nat.add_le_add (ih.2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)))
      (Nat.pow_le_pow_left (by omega) _)

local macro "bounds" h:ident tk:tactic : tactic => `(tactic|
  repeat' (first
    | intro _x
    | with_reducible assumption
    | with_reducible $tk:tactic
    | with_reducible exact le_rfl
    | with_reducible exact zpow_const_le $h _
    | with_reducible apply wplus $h
    | with_reducible apply plain
    | with_reducible apply zpow_add_le' $h
    | with_reducible apply zpow_mul_le
    | with_reducible apply bp
    | with_reducible apply bchoice $h
    | with_reducible apply ttab $h
    | with_reducible apply ttabF $h
    | with_reducible apply tsum $h
    | with_reducible apply vsum $h
    | with_reducible apply bsum $h
    | with_reducible apply idx
    | with_reducible apply le_trans (size_floor_le _)
    | with_reducible apply le_trans (size_le_self _)
    | with_reducible apply le_trans (sizeQ_add_le _ _)
    | with_reducible apply le_trans (sizeQ_mul_le _ _)
    | with_reducible apply le_trans (sizeQ_sub_le _ _)
    | with_reducible apply le_trans (sizeQ_div_le _ _)
    | with_reducible apply le_trans (sizeQ_pow_le _ _)
    | with_reducible apply le_trans (powQ_time _ _)
    | with_reducible apply le_trans (powCost _ _).2
    | with_reducible apply le_trans (CITNM.absQM_time_le _)
    | with_reducible apply le_trans (sizeQ_inv_le _)
    | with_reducible apply le_trans (KLA.sizeQ_sqrtLo_le _ _)
    | (with_reducible apply le_trans (KLA.sqrtLoM_time_le _ _); unfold tLowerSqrt)
    | with_reducible apply bdchoice $h
    | with_reducible apply le_trans (Nat.sub_le _ _)
    | simp only [val_bind, val_charge, time_bind, time_charge, val_pure, time_pure, tabM_val, tabF_val,
        apply_ite TimeM.time, apply_ite TimeM.val, apply_ite sizeQ, ite_self, sizeN,
        sizeQ_intCast, sizeQ_natCast, sizeQ_neg, absQM_val']
    ))

local macro "price" h:ident tk:tactic : tactic => `(tactic|
  ((try simp only [time_bind, time_bind', val_bind, val_bind', decide_eq_true_eq, time_pure, val_pure, readM, readV, readF, getL,
    lengthL, ltN, eqN, leN, mulN, addN, subN, ltQ, hc_leQ, isZeroQ, castQ, castZ,
    ceilQ, floorQ, addQ, mulQ, subQ, divQ, time_charge, val_charge, powQ_val,
    sizeN, sizeQ_natCast, sizeQ_intCast, sizeQ_neg, LOPerc.N.M2c1.time_ite,
    tabF_val, tabM_val, KLA.sqrtLoM_val, absQM_val', apply_ite TimeM.val, apply_ite sizeQ]) <;> bounds $h $tk))

private theorem matCost (a d e : ℕ) : ∃ t b : ℕ, ∀ {r Z : ℕ} (A B : Matrix (Fin r) (Fin r) ℚ),
    2 ≤ Z → r ≤ Z ^ a → (∀ i j, sizeQ (A i j) ≤ Z ^ d) →
    (∀ i j, sizeQ (B i j) ≤ Z ^ e) →
    (matMulM A B).time ≤ Z ^ t ∧ ∀ i j, sizeQ ((matMulM A B).val i j) ≤ Z ^ b := by
  apply Exists.intro
  apply Exists.intro
  intro r Z A B h hr hA hB
  unfold matMulM
  constructor
  · price h (first | apply hA | apply hB)
  · intro i j
    price h (first | apply hA | apply hB)

private theorem rayCost (a : ℕ) : ∃ t b : ℕ, ∀ {r Z : ℕ} (A : Matrix (Fin r) (Fin r) ℚ)
    (k : Fin r), 2 ≤ Z → r ≤ Z ^ a → (∀ i j, sizeQ (A i j) ≤ Z ^ a) →
    (rayQM A k).time ≤ Z ^ t ∧ sizeQ (rayQM A k).val ≤ Z ^ b := by
  apply Exists.intro
  apply Exists.intro
  intro r Z A k h hr hA
  unfold rayQM colSqM
  constructor <;> price h (apply hA)


private theorem tfold {α β : Type} {g : β → α → TimeM β} {x : β} {l : List α}
    (h : 2 ≤ Z) (hl : l.length ≤ Z ^ a) (ht : ∀ b i, (g b i).time ≤ Z ^ c) :
    (foldlL g x l).time ≤ Z ^ (a+(c+1)+1) :=
  (foldlL_time_le g ht x l).trans (zpow_succ_le h (zpow_mul_le hl (zpow_succ_le h le_rfl)))

private theorem tfoldInv {α β : Type} {g : β → α → TimeM β} {x : β} {l : List α}
    (h : 2 ≤ Z) (hl : l.length ≤ Z ^ a) (S : β → Prop) (hx : S x)
    (hi : ∀ b i, S b → S (g b i).val) (ht : ∀ b i, S b → (g b i).time ≤ Z ^ c) :
    (foldlL g x l).time ≤ Z ^ (a+(c+1)+1) :=
  (DampQ.N.foldlL_time_le_inv g S hi ht x l hx).trans
    (zpow_succ_le h (zpow_mul_le hl (zpow_succ_le h le_rfl)))

private theorem bestCost (a : ℕ) : ∃ t : ℕ, ∀ {r Z : ℕ} (A : Matrix (Fin r) (Fin r) ℚ),
    2 ≤ Z → r ≤ Z ^ a → (∀ i j, sizeQ (A i j) ≤ Z ^ a) →
    (bestColM A).time ≤ Z ^ t := by
  obtain ⟨u,v,hu⟩ := rayCost a
  apply Exists.intro
  intro r Z A h hr hA
  have rt (k) := (hu A k h hr hA).1
  have rb (k) := (hu A k h hr hA).2
  have step (acc : Option (Fin r)) (k : Fin r) :
      (do
        let s ← colSqM A k
        let z ← isZeroQ s
        if z then pure acc else
          match acc with
          | none => pure (some k)
          | some k' => do
            let a ← rayQM A k'
            let b ← rayQM A k
            let lt ← ltQ a b
            if lt then pure (some k) else pure (some k')).time ≤
        (colSqM A k).time + (sizeQ (colSqM A k).val + sizeQ 0 + 1)^2 +
          (Z^u + (Z^u + (Z^v + Z^v + 1)^2)) := by
    simp only [time_bind, KLA.isZeroQ_time, Nat.add_assoc]
    apply Nat.add_le_add_left
    apply Nat.add_le_add_left
    split
    · exact Nat.zero_le _
    cases acc with
    | none => exact Nat.zero_le _
    | some j =>
      simp only [time_bind, ltQ, time_charge, LOPerc.N.M2c1.time_ite, time_pure, ite_self, add_zero]
      exact Nat.add_le_add (rt j) (Nat.add_le_add (rt k)
        (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add (rb j) (rb k)) 1) _))
  unfold bestColM
  apply tfold h (by simpa using hr : (List.finRange r).length ≤ Z ^ a)
  · intro acc k
    apply le_trans (step acc k)
    unfold colSqM
    price h (apply hA)

private theorem absSize (x : ℚ) : sizeQ |x| = sizeQ x := by
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx, sizeQ_neg]

private theorem supCost (a : ℕ) : ∃ t : ℕ, ∀ {r Z : ℕ} (x : Fin r → ℚ),
    2 ≤ Z → r ≤ Z ^ a → (∀ i, sizeQ (x i) ≤ Z ^ a) →
    (supNormM x).time ≤ Z ^ t ∧ sizeQ (supNormM x).val ≤ Z ^ a := by
  apply Exists.intro
  intro r Z x h hr hx
  let step (m : ℚ) (i : Fin r) : TimeM ℚ := do
    let a ← readF x i
    let aa ← CITNM.absQM a
    LOPerc.maxQM m aa
  have inv (m i) (hm : sizeQ m ≤ Z ^ a) : sizeQ (step m i).val ≤ Z ^ a := by
    simp only [step, val_bind, readF, val_charge, absQM_val', LOPerc.maxQM_val, LOPerc.maxQ]
    split
    · rw [absSize]; exact hx i
    · exact hm
  have hz : sizeQ 0 ≤ Z ^ a := by rw [sizeQ_zero]; exact Nat.one_le_pow _ _ (by omega)
  refine ⟨?_, DampQ.N.foldlL_val_inv step (fun m => sizeQ m ≤ Z ^ a) inv _ _ hz⟩
  apply tfoldInv h (by simpa using hr : (List.finRange r).length ≤ Z ^ a)
    (fun m => sizeQ m ≤ Z ^ a) hz inv
  · intro m i hm
    simp only [step, time_bind, val_bind, absQM_val', LOPerc.maxQM, ltQ, time_charge, absSize,
      LOPerc.N.M2c1.time_ite, time_pure, readF, val_charge]
    price h (apply hx)


private theorem selTailCost (a : ℕ) : ∃ t : ℕ, ∀ {r Z N : ℕ} (Q : Matrix (Fin r) (Fin r) ℚ)
    (x : Fin r → ℚ), 2 ≤ Z → r ≤ Z ^ a → N ≤ Z ^ a →
    (∀ i j, sizeQ (Q i j) ≤ Z ^ a) → (∀ i, sizeQ (x i) ≤ Z ^ a) →
    (do
      let sn ← supNormM x
      let isn ← divQ 1 sn
      let sc ← tabF (fun i => do
        let v ← readF x i
        mulQ isn v)
      let g ← gridRoundM N sc
      let b ← KLA.mulVecM Q g
      let bb ← sumF (fun i => do
        let v ← readF b i
        mulQ v v)
      let z ← isZeroQ bb
      if z then pure none else pure (some b)).time ≤ Z ^ t := by
  obtain ⟨t,ht⟩ := supCost a
  apply Exists.intro
  intro r Z N Q x h hr hn hQ hx
  obtain ⟨hs,hb⟩ := ht x h hr hx
  unfold gridRoundM KLA.mulVecM
  price h (first | apply hQ | apply hx)

private theorem stepCost (a : ℕ) : ∃ t : ℕ, ∀ {r Z N : ℕ} (Q C : Matrix (Fin r) (Fin r) ℚ)
    (θ : ℚ), 2 ≤ Z → r ≤ Z ^ a → N ≤ Z ^ a → sizeQ θ ≤ Z ^ a →
    (∀ i j, sizeQ (Q i j) ≤ Z ^ a) → (∀ i j, sizeQ (C i j) ≤ Z ^ a) →
    (selStepM C θ N Q).time ≤ Z ^ t := by
  obtain ⟨t₁,b₁,h₁⟩ := matCost a a a
  obtain ⟨t₂,b₂,h₂⟩ := matCost a b₁ a
  obtain ⟨t₃,h₃⟩ := bestCost (a+b₂)
  obtain ⟨t₄,h₄⟩ := selTailCost (a+b₂)
  apply Exists.intro
  intro r Z N Q C θ h hr hn hθ hQ hC
  obtain ⟨hu,hv⟩ := h₁ Q C h hr hQ hC
  obtain ⟨hw,hx⟩ := h₂ _ Q h hr hv hQ
  let A := (matMulM (matMulM Q C).val Q).val
  have ha := zpow_mono (show 1 ≤ Z by omega) (Nat.le_add_right a b₂)
  have hb (i j) : sizeQ (A i j) ≤ Z ^ (a+b₂) :=
    (hx i j).trans (zpow_mono (by omega) (Nat.le_add_left _ _))
  have hbc := h₃ A h (hr.trans ha) hb
  simp only [selStepM, time_bind, LOPerc.N.M2c1.time_ite, time_pure]
  apply zpow_add_le' h hu
  apply zpow_add_le' h hw
  apply zpow_add_le' h
  · unfold trSqM
    price h (apply hx)
  apply zpow_add_le' h
  · unfold hc_leQ trSqM
    price h (apply hx)
  apply bchoice h (zpow_const_le h 0)
  apply zpow_add_le' h hbc
  apply le_trans (b := Z ^ (a+((a+1)+1)+1) + Z ^ t₄)
  · split
    · exact Nat.zero_le _
    next k _ =>
      rw [time_bind]
      exact Nat.add_le_add (ttabF (b := a+1) h hr (fun i => by
        rw [KLA.readM_time]
        exact (show i.val + k.val + 2 ≤ Z ^ a + Z ^ a by have := i.isLt; have := k.isLt; omega).trans
          ((zpow_add_le h (le_refl (Z ^ a)) le_rfl).trans_eq (by rw [max_self]))))
        (h₄ Q _ h (hr.trans ha) (hn.trans ha) (fun i j => (hQ i j).trans ha) (fun i => hb i k))
  · exact zpow_add_le' h le_rfl le_rfl

private theorem goodStep {Q C : Matrix (Fin r) (Fin r) ℚ} {θ : ℚ} {b : Fin r → ℚ}
    (h : (selStepM C θ N Q).val = some b) :
    ∃ g : Fin r → ℚ, (∀ i, sizeQ (g i) ≤ 2 * N + 2) ∧ b = Q *ᵥ g ∧ 0 < b ⬝ᵥ b := by
  simp only [selStepM, val_bind] at h
  split at h
  · cases h
  simp only [val_bind] at h
  split at h
  · cases h
  next k _ =>
    simp only [val_bind] at h
    generalize (tabF (fun i => readM (matMulM (matMulM Q C).val Q).val i k)).val = c at h
    have hs : (supNormM c).val = supNorm c := by
      unfold supNormM supNorm
      refine foldlL_val _ _ ?_ _ _
      intro m i
      simp only [val_bind, readF, val_charge, absQM_val', LOPerc.maxQM_val, LOPerc.maxQ, max_def_lt]
    simp only [hs, gridRoundM, val_bind, castQ, castZ, floorQ, tabF_val, readF, mulQ, divQ,
      val_charge, one_div, KLA.mulVecM_val, sumF_val,
      isZeroQ, decide_eq_true_eq] at h
    let g := gridRound N ((supNorm c)⁻¹ • c)
    change (if (Q *ᵥ g) ⬝ᵥ (Q *ᵥ g) = 0 then pure none else pure (some (Q *ᵥ g)) :
      TimeM (Option (Fin r → ℚ))).val = some b at h
    split at h
    · cases h
    next hn =>
      simp only [val_pure, Option.some.injEq] at h
      subst b
      refine ⟨g, ?_, rfl, lt_of_le_of_ne (CompC.N.dot_self_nonneg _) (Ne.symm hn)⟩
      intro i
      rcases Nat.eq_zero_or_pos N with hz|hp
      · simp [hz, g, gridRound]
      have hg := (onGrid_div hp _ (abs_gridRound_le N c i)).sizeQ_le hp
      refine hg.trans ?_
      simp only [gsz, one_mul]
      have := size_le_self N
      omega

-- A successful step grows the prefix by one and consumes one unit of fuel.
-- Hence bs.length + f bounds every prefix, with no rank assumption.
private theorem selIter {C : Matrix (Fin r) (Fin r) ℚ} {θ : ℚ} {T P : ℕ}
    (hs : ∀ Q : Matrix (Fin r) (Fin r) ℚ, (∀ i j, sizeQ (Q i j) ≤ σ) →
      (selStepM C θ N Q).time ≤ T)
    (hp : ∀ (Q : Matrix (Fin r) (Fin r) ℚ) (v : Fin r → ℚ),
      (∀ i j, sizeQ (Q i j) ≤ σ) → (∀ i, sizeQ (v i) ≤ σ) →
      (KLA.projRankOneM Q v).time ≤ P)
    (f : ℕ) (Q : Matrix (Fin r) (Fin r) ℚ) (bs : List (Fin r → ℚ))
    (hQ : Qᵀ = Q) (hi : Q * Q = Q) (hl : Levels N f σ Q)
    (hbs : ∀ v ∈ bs, ∀ i, sizeQ (v i) ≤ σ) :
    let u := selHSM C θ N f Q bs
    u.time ≤ f * (T + P + (bs.length + f + 6)) ∧ (∀ i j, sizeQ (u.val.1 i j) ≤ σ) ∧
    (∀ v ∈ u.val.2, ∀ i, sizeQ (v i) ≤ σ) ∧ u.val.2.length ≤ bs.length + f := by
  dsimp only
  induction f generalizing Q bs with
  | zero => exact ⟨Nat.zero_le _, hl.entry, hbs, le_rfl⟩
  | succ f ih =>
    have ht := hs Q hl.entry
    rw [selHSM, time_bind, val_bind]
    cases hb : (selStepM C θ N Q).val with
    | none =>
      refine ⟨?_, hl.entry, hbs, Nat.le_add_right _ _⟩
      rw [time_pure, Nat.succ_mul]
      omega
    | some b =>
      obtain ⟨g,hg,rfl,hpos⟩ := goodStep hb
      have hn : Q *ᵥ g ≠ 0 := by
        intro h
        rw [h, zero_dotProduct] at hpos
        exact lt_irrefl _ hpos
      have hsp := KLA.projRankOne_spec Q (Q *ᵥ g) hQ hi (by rw [mulVec_mulVec, hi]) hn
      have hv (i) := hl.bits i g hg
      have ht' := hp Q (Q *ᵥ g) hl.entry hv
      have hrec := ih _ (bs ++ [Q *ᵥ g]) hsp.1 hsp.2.1 (hl.step hQ hi g hg hpos)
        (by
          intro v hmem
          simp only [List.mem_append, List.mem_singleton] at hmem
          rcases hmem with hv'|rfl
          · exact hbs v hv'
          · exact hv)
      simp only [time_bind, val_bind, KLA.projRankOneM_val,
        EngA.N.herdPoolM_time_le_appendM_val, EngA.N.herdPoolM_time_le_appendM_time,
        List.length_singleton]
      refine ⟨?_, hrec.2.1, hrec.2.2.1, ?_⟩
      · rw [Nat.succ_mul]
        have htime := hrec.1
        rw [List.length_append, List.length_singleton,
          show bs.length + 1 + f = bs.length + (f + 1) by omega] at htime
        omega
      · have := hrec.2.2.2
        rw [List.length_append, List.length_singleton] at this
        omega

private def Sized (L : ℕ) (w : CutQ r) : Prop :=
  (∀ i j, sizeQ (w.Q i j) ≤ L) ∧ (∀ v ∈ w.bs, ∀ i, sizeQ (v i) ≤ L) ∧ w.bs.length ≤ L

private theorem selCost (a : ℕ) : ∃ b : ℕ, ∀ c : ℕ, ∃ t : ℕ, ∀ {r Z N f : ℕ} (C : Matrix (Fin r) (Fin r) ℚ)
    (θ : ℚ), 2 ≤ Z → r ≤ Z ^ a → N ≤ Z ^ a → f ≤ Z ^ a → sizeQ θ ≤ Z ^ a →
    (∀ i j, sizeQ (C i j) ≤ Z ^ c) →
    let res := selHSM C θ N f 1 []
    res.time ≤ Z ^ t ∧ Sized (Z ^ (b+1)) (⟨res.val.1,res.val.2⟩ : CutQ r) := by
  obtain ⟨D,hD⟩ := startLevels
  obtain ⟨b,hb⟩ : ∃ b : ℕ, ∀ {Z r N f : ℕ}, 2 ≤ Z → r ≤ Z ^ a → N ≤ Z ^ a → f ≤ Z ^ a →
      (f + 2 + sumSz r (2 * N + 2 + (2 * N + 2)) + 2) ^ D ≤ Z ^ b := by
    apply Exists.intro
    intro Z r N f h hr hn hf
    bounds h (fail)
  refine ⟨a+b, ?_⟩
  intro c
  obtain ⟨s,hs⟩ := stepCost (a+b+1+c)
  obtain ⟨p,hp⟩ := KLA.projRankOneM_time_le
  let proj := (a + (a+b+1) + 1 + 2 + 1) * p
  refine ⟨a + ((s + proj + 1) + (a + 6 + 1) + 1), ?_⟩
  intro r Z N f C θ h hr hn hf hθ hC
  have ha := zpow_mono (show 1 ≤ Z by omega) (show a ≤ a+b+1 by omega)
  have hsub := zpow_mono (show 1 ≤ Z by omega) (Nat.le_add_right (a+b+1) c)
  have hl : Levels N f (Z ^ (a+b+1)) (1 : Matrix (Fin r) (Fin r) ℚ) :=
    fun n hnf x hx => KLA.LDLLev.mono
      ((hb h hr hn hf).trans (zpow_mono (by omega) (by omega))) (hD r N f n hnf x hx)
  have hd := ha.trans hsub
  have hu := selIter (fun Q hQ => hs Q C θ h (hr.trans hd) (hn.trans hd) (hθ.trans hd)
    (fun i j => (hQ i j).trans hsub)
    (fun i j => (hC i j).trans (zpow_mono (by omega) (Nat.le_add_left _ _))))
    (hp r (Z ^ (a+b+1))) f 1 [] (by simp) (by simp) hl (by simp)
  refine ⟨hu.1.trans ?_,hu.2.1,hu.2.2.1,hu.2.2.2.trans (by simpa using hf.trans ha)⟩
  have hP := bp p (zpow_add_le' h (zpow_add_le' h hr (le_refl (Z^(a+b+1))))
    (zpow_const_le h 2))
  have htime := zpow_mul_le hf (zpow_add_le' h (zpow_add_le' h (le_refl (Z^s)) hP)
    (zpow_add_le' h hf (zpow_const_le h 6)))
  simpa only [List.length_nil, zero_add] using htime

private theorem widthCost {α : Type} (g : ℕ → α → TimeM ℕ) {L B T : ℕ}
    (hv : ∀ x i, (g x i).val ≤ x+B) (ht : ∀ x i, (g x i).time ≤ T + x)
    (l : List α) (x : ℕ) (hl : x + l.length * B ≤ L) :
    (foldlL g x l).time ≤ l.length * (T + L + 1) + 1 ∧ (foldlL g x l).val ≤ L := by
  induction l generalizing x with
  | nil => simpa [foldlL] using hl
  | cons i l ih =>
    rw [List.length_cons, Nat.succ_mul] at hl
    have hu := hv x i
    have hx := ht x i
    have hrec := ih (g x i).val (by omega)
    simp only [foldlL, time_bind, val_bind, time_charge, val_charge, List.length_cons, Nat.succ_mul]
    omega

private theorem widths (a b c : ℕ) : ∃ t : ℕ, ∀ {n Z : ℕ} (g : ℕ → Fin n → TimeM ℕ),
    2 ≤ Z → n ≤ Z ^ a → (∀ x i, (g x i).val ≤ x + Z ^ b) →
    (∀ x i, (g x i).time ≤ Z ^ c + x) →
    (foldlL g 0 (List.finRange n)).time ≤ Z ^ t ∧
    (foldlL g 0 (List.finRange n)).val ≤ Z ^ (a+b) := by
  apply Exists.intro
  intro n Z g h hn hv ht
  have hu := widthCost g hv ht (List.finRange n) 0
    (L := Z ^ (a+b)) (by rw [List.length_finRange, zero_add]; exact zpow_mul_le hn le_rfl)
  refine ⟨hu.1.trans ?_,hu.2⟩
  rw [List.length_finRange]
  bounds h (fail)

private theorem scanCost (a b : ℕ) : ∃ t : ℕ, ∀ {n Z : ℕ} (g : Fin n → ℕ),
    2 ≤ Z → n ≤ Z ^ a → (∀ i, g i ≤ Z ^ b) →
    (sigScanM g).time ≤ Z ^ t ∧ (∑ i, g i) ≤ Z ^ (a+b) := by
  obtain ⟨t,ht⟩ := widths a b (b+1)
  refine ⟨t, ?_⟩
  intro n Z g h hn hg
  have hu := ht (fun x i => addN x (g i)) h hn (fun x i => Nat.add_le_add_left (hg i) x)
    (fun x i => by
      have hgi := zpow_succ_le h ((size_le_self _).trans (hg i))
      have hx := size_le_self x
      simp only [addN, time_charge, sizeN]; omega)
  refine ⟨hu.1,?_⟩
  rw [Fin.sum_univ_def, List.sum_eq_foldl, List.foldl_map]
  exact (foldlL_val (fun x i => addN x (g i))
    (fun x i => x + g i) (fun _ _ => rfl) 0 (List.finRange n)).ge.trans hu.2

variable {d : ℕ}

private theorem mixWidth (a : ℕ) : ∃ t : ℕ, ∀ {Z : ℕ} {V : Type} [DecidableEq V] (m : MixRepT V d),
    2 ≤ Z → m.size ≤ Z ^ a → (mixWM m).time ≤ Z ^ t ∧ (mixWM m).val ≤ Z ^ (a+a) := by
  obtain ⟨t,ht⟩ := widths a a (a+a+1+1)
  refine ⟨t, ?_⟩
  intro Z V _ m h hm
  have hl := m.len_le_size.trans hm
  unfold mixWM
  apply ht _ h hl
  · exact fun x i => Nat.add_le_add_left ((m.width_le_size i).trans hm) _
  · intro x i
    have hx := size_le_self x
    have hv := zpow_succ_le h (zpow_add_le' h (show i.val + 1 ≤ Z ^ a from le_trans i.isLt hl)
      ((size_le_self _).trans ((m.width_le_size i).trans hm)))
    simp only [readF, time_bind, addN, val_charge, time_charge, sizeN]
    omega

private theorem doubleCost (Hcv : U_citNM_val) (Hct : U_citNM_time) (kθ kp kc a : ℕ) :
    ∃ t b : ℕ, ∀ {Z ce L N K Ns mm B : ℕ} {V : Type} [Fintype V] [DecidableEq V]
      (P : DirectedProblem V d) (A : PublicTable V d) (u : SuppEnum A)
      (law : ℕ → Option V → V → Letter d → List V → TimeM ℚ) (s : ℕ) (η : ℚ),
      2 ≤ Z → Fintype.card V ≤ Z ^ a → tabW d K Ns mm B ≤ Z ^ a →
      (N+2) ^ (2*K+2) ≤ Z ^ a → L ≤ Z ^ a → s ≤ Z ^ a → sizeQ η ≤ Z ^ a →
      ⌈η⁻¹⌉₊ ≤ Z ^ a → 0 < η →
      CITNM.LawHonest A (fun i _ => law i.val) L →
      (∀ i j p c ℓ, (u.L i j p c ℓ).length ≤ N) → TabBound A K Ns mm B →
      let o := CITNM.citNM ⟨kθ,kp,kc⟩ (Fintype.card V) ce P (A.append A) (suppAppend u u)
        (fun i _ => law2M law A.k i.val) s η
      o.time ≤ (ce+1) * Z ^ t ∧ o.val.size ≤ Z ^ b := by
  obtain ⟨t,ht⟩ := @Hct d kθ kp
  apply Exists.intro
  apply Exists.intro
  intro Z ce L N K Ns mm B V _ _ P A u law s η h hn hw hN hL hs hq hi hp hl hu hA
  have hk : A.k ≤ Z ^ a := hA.1.trans ((show K ≤ 2*K+2 by omega).trans
    ((zpow_const_le (show 2 ≤ N+2 by omega) _).trans hN))
  have h2 : TabBound (A.append A) (K+K) Ns mm B :=
    ⟨Nat.add_le_add hA.1 hA.1, by simpa using PublicTable.SuppCardLE_append _ _ hA.2.1 hA.2.1,
      by simpa using PublicTable.TupleLenLE_append _ _ hA.2.2.1 hA.2.2.1,
      by simpa using PublicTable.LawBitsLE_append _ _ hA.2.2.2 hA.2.2.2⟩
  have hw2 : tabW d (K+K) Ns mm B ≤ Z ^ (a+a+a+1) := by
    unfold tabW at *
    rw [add_mul, pow_add, pow_add, mul_mul_mul_comm]
    exact zpow_add_le' h (zpow_mul_le ((Nat.le_add_right _ _).trans hw)
      ((Nat.le_add_right _ _).trans hw)) ((Nat.le_add_left _ _).trans hw)
  have hlen : ∀ i j p c ℓ, ((suppAppend u u).L i j p c ℓ).length ≤ N := by
    intro i
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;> simpa only [suppAppend, Fin.append_left, Fin.append_right] using hu k
  have hl2 : CITNM.LawHonest (A.append A) (fun i _ => law2M law A.k i.val)
      (6*A.k+2+L) := by
    intro i j p c ℓ T
    have hsz : sizeN A.k ≤ A.k := size_le_self _
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · have hv : sizeN k.val ≤ k.val := size_le_self _
      have hkt : (law k.val p c ℓ T).time ≤ L := (hl k j p c ℓ T).2
      simp only [PublicTable.append_law_castAdd, law2M, time_bind, val_bind, ltN_val,
        ltN_time, Fin.val_castAdd, decide_eq_true_eq, k.isLt, ↓reduceIte]
      exact ⟨(hl k j p c ℓ T).1,by omega⟩
    · have hv : sizeN (A.k + k.val) ≤ A.k + k.val := size_le_self _
      have hkt : (law k.val p c ℓ T).time ≤ L := (hl k j p c ℓ T).2
      simp only [PublicTable.append_law_natAdd, law2M, time_bind, val_bind, ltN_val,
        ltN_time, Fin.val_natAdd, decide_eq_true_eq, Nat.not_lt_of_ge (Nat.le_add_right _ _),
        ↓reduceIte, subN, time_charge, val_charge, Nat.add_sub_cancel_left]
      exact ⟨(hl k j p c ℓ T).1,by omega⟩
  have hn2 : (N+1) ^ (A.append A).k ≤ Z ^ a :=
    (Nat.pow_le_pow_left (Nat.le_succ _) _).trans
      ((Nat.pow_le_pow_right (by omega) (show (A.append A).k ≤ 2*K+2 by have := h2.1; omega)).trans hN)
  dsimp only
  constructor
  · apply le_trans (ht kc ce _ N V P _ _ _ s η _ _ _ _ hp hl2 hlen h2)
    apply Nat.mul_le_mul_left
    bounds h (fail)
  · rw [Hcv ⟨kθ,kp,kc⟩ ce P (A.append A) (suppAppend u u) (fun i _ => law2M law A.k i.val) (fun i j q c ℓ T => (hl2 i j q c ℓ T).1)]
    have hm := CITN.N.citN_size_Mcen_le ⟨kθ,kp,kc⟩ (CITN.Xb (Fintype.card V) s η) s
      (Nat.one_le_iff_ne_zero.mpr (by unfold CITN.Xb; positivity))
    apply le_trans (CITN.N.citN_size_le_poly _ P _ _ s η h2 _ _ _ _ _
      (Nat.mul_le_mul_left _ hm) le_rfl le_rfl hw2 le_rfl)
    rw [CITN.N.citN_size_card_WSt]
    simp only [CITN.Xb]
    bounds h (fail)


private theorem wtab {α : Type} {g : Fin n → TimeM α} {x : α} (h : 2 ≤ Z)
    (hn : n ≤ Z ^ a) (ht : ∀ i, (g i).time ≤ (e+1)*Z ^ b) :
    (tabM n g x).time ≤ (e+1)* Z ^ (a+b+a+1+0+1) :=
  (lmoT_tabM_le g x hn ht).trans (wplus (a:=a+b+a+1) (b:=0) h
    (wplus (a:=a+b) (b:=a) h (wmul (a:=a) (b:=b) le_rfl le_rfl) (plain le_rfl))
    (plain (pow_zero Z).ge))

private theorem wtabF {α : Type} {g : Fin n → TimeM α} (h : 2 ≤ Z)
    (hn : n ≤ Z ^ a) (ht : ∀ i, (g i).time ≤ (e+1)*Z ^ b) :
    (tabF g).time ≤ (e+1)*Z ^ (a+(b+0+1)+0+1) :=
  (tabF_time_le g ht).trans (wplus (a:=a+(b+0+1)) (b:=0) h
    (wmul (b:=b+0+1) hn (wplus (a:=b) (b:=0) h le_rfl (plain (pow_zero Z).ge)))
    (plain (pow_zero Z).ge))

private theorem matLookup (a : ℕ) : ∃ t : ℕ, ∀ {Z ce : ℕ} {V : Type} [DecidableEq V]
    (c : CPRepT V d) (κ : TKey V d), 2 ≤ Z → c.size ≤ Z ^ a →
    (KLA.matM ce c κ).time ≤ (ce+1) * Z ^ t := by
  apply Exists.intro
  intro Z ce V _ c κ h hc
  have hr := c.r_le_size.trans hc
  have hl := c.len_ent_le_size.trans hc
  rw [KLA.matM,time_bind]
  apply wplus h
  · apply le_trans (findL_time_le _ (c := ce) (fun _ => (eqC_time _ _ _).le) _)
    rw [mul_comm]
    apply wplus h (Nat.mul_le_mul_left _ hl) (plain (zpow_const_le h 1))
  · apply plain
    apply le_trans (b := Z^a * (Z^a * 0 + Z^a + 1) + Z^a + 1)
    · split
      · exact Nat.zero_le _
      · exact lmoT_tabM_le _ _ hr (fun _ => lmoT_tabM_le _ _ hr fun _ => le_rfl)
    bounds h (fail)

private theorem fCost (a : ℕ) : ∃ t : ℕ, ∀ {Z ce : ℕ} {V : Type} [DecidableEq V]
    (m : MixRepT V d) (κ : TKey V d), 2 ≤ Z → m.size ≤ Z ^ a →
    (fAM ce m κ).time ≤ (ce+1) * Z ^ t ∧ ∀ i j, sizeQ ((fAM ce m κ).val i j) ≤ Z ^ (a+1) := by
  obtain ⟨s,hs⟩ := scanCost a a
  obtain ⟨t,ht⟩ := matLookup (d:=d) a
  apply Exists.intro
  intro Z ce V _ m κ h hm
  have hl := m.len_le_size.trans hm
  have hw (i) := (m.width_le_size i).trans hm
  have hc (i) := (I4.comp_size_le_mix m i).trans hm
  obtain ⟨hu,hr⟩ := hs _ h hl hw
  constructor
  · unfold fAM
    simp only [Costfix.checkedM_eq]
    apply wtab h hr
    intro X
    apply wtab h hr
    intro Y
    simp only [time_bind]
    apply wplus h (plain hu)
    apply wplus h (plain hu)
    apply wplus h
    · price h (fail)
    apply le_trans (b := (ce+1)*Z^t + (Z^a + Z^a + 2))
    · split
      · rw [time_bind, KLA.readM_time]
        exact Nat.add_le_add (ht _ κ h (hc _))
          (Nat.add_le_add_right (Nat.add_le_add (idx _ (hw _)) (idx _ (hw _))) _)
      · exact Nat.zero_le _
    exact wplus h le_rfl (plain (zpow_add_le' h (zpow_add_le' h le_rfl le_rfl) (zpow_const_le h 2)))
  · intro X Y
    simp only [fAM, Costfix.checkedM_eq, tabM_val, val_bind]
    split
    · simp only [val_bind, KLA.matM_val, readM_val]
      exact (I4.sizeQ_mat_le _ _ _ _).trans (zpow_succ_le h (hc _))
    · rw [val_pure, sizeQ_zero]
      exact Nat.one_le_pow _ _ (by omega)

private theorem slices {α : Type} (k : ℕ) (l : List α) :
    (dropM k l).time + (takeM k l).time ≤ 2 * (k * (k + 2)) := by
  induction k generalizing l with
  | zero => simp [takeM,dropM]
  | succ k ih =>
    cases l with
    | nil => simp [takeM,dropM]
    | cons a l =>
      have := ih l
      have hk := size_le_self (k+1)
      simp only [takeM, dropM, time_bind, time_pure, subN, time_charge, sizeN, size_one]
      nlinarith

private theorem getSized {cs : List (CutQ r)} {L : ℕ} (hL : 2 ≤ L)
    (h : ∀ w ∈ cs, Sized L w) (i : ℕ) : Sized L (cs.getD i (CutQ.none r)) := by
  by_cases hi : i < cs.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact h _ (List.getElem_mem _)
  · rw [List.getD_eq_default _ _ (by omega)]
    exact ⟨fun i j => (I4.sizeQ_one_apply i j).trans hL, by simp [CutQ.none], Nat.zero_le _⟩

private theorem idCost (a : ℕ) : ∃ t : ℕ, ∀ {Z r : ℕ}, 2 ≤ Z → r ≤ Z^a →
    (oneMatM r).time ≤ Z^t := by
  apply Exists.intro
  intro Z r h hr
  unfold oneMatM
  apply ttab h hr
  intro i
  apply ttab h hr
  intro j
  simp only [time_bind, eqN_time, apply_ite TimeM.time, time_pure, ite_self, add_zero, sizeN]
  bounds h (fail)

private theorem bump (h : 2 ≤ Z) (a : ℕ) : 2 ≤ Z ^ (a+1) :=
  h.trans ((pow_one _).ge.trans (zpow_mono (by omega) (by omega)))

private theorem projCost (a b : ℕ) : ∃ t v : ℕ, ∀ {Z ce : ℕ} {V : Type} [DecidableEq V]
    (m : MixRepT V d) (cs : List (CutQ (∑ i, (m.comp i).r))) (κ : TKey V d),
    2 ≤ Z → m.size ≤ Z ^ a → κ.1 ≤ Z ^ a → (∀ w ∈ cs, Sized (Z ^ (b+1)) w) →
    (projMatM ce m cs κ).time ≤ (ce+1) * Z ^ t ∧
    ∀ i j, sizeQ ((projMatM ce m cs κ).val i j) ≤ Z ^ v := by
  obtain ⟨t,ht⟩ := fCost (d:=d) a
  obtain ⟨s,hs⟩ := scanCost a a
  obtain ⟨u,hu⟩ := idCost (a+a)
  obtain ⟨p,v,hp⟩ : ∃ p v : ℕ, ∀ {r j Z : ℕ} (cs : List (CutQ r)), 2 ≤ Z →
      r ≤ Z^(a+a) → j ≤ Z^a → (∀ w ∈ cs, Sized (Z ^ (b+1)) w) →
      (projAtQM cs j).time ≤ Z^p ∧ ∀ i k, sizeQ ((projAtQM cs j).val i k) ≤ Z^v := by
    apply Exists.intro
    apply Exists.intro
    intro r j Z cs h hr hj hcs
    have hI := hu h hr
    have hi (i k : Fin r) := (I4.sizeQ_one_apply i k).trans (base h)
    have hb := (getSized (bump h b) hcs (j-1)).1
    unfold projAtQM
    constructor
    · simp only [time_bind, LOPerc.N.M2c1.time_ite, val_bind, oneMatM_val]
      apply zpow_add_le' h
      · price h (fail)
      apply bchoice h hI
      simp only [time_bind, val_bind, subN, getL, val_charge, oneMatM_val, subMatM]
      price h (first | apply hi | apply hb)
    · intro i k
      simp only [val_bind, LOPerc.N.M2c1.val_ite, apply_ite (fun M : Matrix (Fin r) (Fin r) ℚ => M i k),
        oneMatM_val, subN, getL, val_charge]
      split
      · exact (hi i k).trans (zpow_mono (by omega) (show 1 ≤ 2+(1+(b+1)+1)+1+1 by omega))
      · try simp only [subMatM, tabM_val, val_bind, readM_val, subQ, val_charge, oneMatM_val]
        exact (sizeQ_sub_le _ _).trans (zpow_add_le' h
          (zpow_mul_le (zpow_const_le h 2) (zpow_add_le' h (hi _ _) (hb _ _))) (zpow_const_le h 1))
  obtain ⟨u',v',hmul⟩ := matCost (a+a) (a+1) v
  apply Exists.intro
  refine ⟨v',?_⟩
  intro Z ce V _ m cs κ h hm hk hcs
  have hr := (hs _ h (m.len_le_size.trans hm) (fun i => (m.width_le_size i).trans hm)).2
  obtain ⟨hF,hA⟩ := ht (ce:=ce) m κ h hm
  obtain ⟨hP,hB⟩ := hp cs h hr hk hcs
  have ha := hmul _ _ h hr hA hB
  simp only [projMatM, time_bind, val_bind]
  exact ⟨wplus h hF (plain (zpow_add_le' h hP ha.1)),ha.2⟩

set_option maxHeartbeats 260000 in
private theorem dblCost (a b : ℕ) : ∃ t v : ℕ, ∀ {Z ce k s : ℕ} {V : Type} [DecidableEq V]
    (m : MixRepT V d) (cs : List (CutQ (∑ i, (m.comp i).r))) (κ : TKey V d),
    2 ≤ Z → m.size ≤ Z ^ a → κ.1 ≤ Z ^ a → k ≤ Z^a → s ≤ Z^a →
    (∀ w ∈ cs, Sized (Z ^ (b+1)) w) →
    (dblMatM ce m cs k s κ).time ≤ (ce+1) * Z ^ t ∧
    ∀ i j, sizeQ ((dblMatM ce m cs k s κ).val i j) ≤ Z ^ v := by
  obtain ⟨t,v,hp⟩ := projCost (d:=d) a b
  obtain ⟨u,hu⟩ := idCost (a+a)
  obtain ⟨s',hscan⟩ := scanCost a a
  obtain ⟨z,hz⟩ : ∃ z : ℕ, ∀ {Z r : ℕ} (A B : Matrix (Fin r) (Fin r) ℚ),
      2 ≤ Z → r ≤ Z^(a+a) → (∀ i j, sizeQ (A i j) ≤ Z^v) →
      (∀ i j, sizeQ (B i j) ≤ Z^(v+1)) → (kronQM A B).time ≤ Z^z := by
    apply Exists.intro
    intro Z r A B h hr hA hB
    unfold kronQM
    price h (first | apply hA | apply hB)
  apply Exists.intro
  refine ⟨v+(v+1)+1,?_⟩
  intro Z ce k s V _ m cs κ h hm hk hk' hs hcs
  have hr := (hscan _ h (m.len_le_size.trans hm) (fun i => (m.width_le_size i).trans hm)).2
  let key (l : List (TrialReport V d)) : TKey V d := (κ.1,κ.2.1,κ.2.2.1,κ.2.2.2.1,l)
  have hp' (l) := hp (ce:=ce) m cs (key l) h hm hk hcs
  let R := ∑ i, (m.comp i).r
  obtain ⟨hd,hd'⟩ := hp' (dropM k κ.2.2.2.2).val
  obtain ⟨ht,ht'⟩ := hp' (takeM k κ.2.2.2.2).val
  have htB (i j) := (ht' i j).trans (zpow_mono (show 1 ≤ Z by omega) (Nat.le_succ _))
  have hiB (i j : Fin R) : sizeQ ((oneMatM R).val i j) ≤ Z^(v+1) := by
    rw [oneMatM_val]
    exact (I4.sizeQ_one_apply _ _).trans (bump h v)
  have hsl := (slices k κ.2.2.2.2).trans
    (zpow_mul_le (zpow_const_le h 2) (zpow_mul_le hk' (zpow_add_le' h hk' (zpow_const_le h 2))))
  have hdT := (Nat.le_add_right _ _).trans hsl
  have htT := (Nat.le_add_left _ _).trans hsl
  have hK := hz _ _ h hr hd' htB
  have hU := hz _ _ h hr hd' hiB
  unfold dblMatM
  simp only [time_bind, val_bind]
  constructor
  · apply wplus h (plain hdT)
    apply wplus h hd
    apply wplus h
    · price h (fail)
    simp only [LOPerc.N.M2c1.time_ite, time_bind, val_bind]
    apply wchoice h
    · exact wplus h (plain htT) (wplus h ht (plain hK))
    · exact plain (zpow_add_le' h (hu h hr) hU)
  · have hkron (A B : Matrix (Fin R) (Fin R) ℚ)
        (hA : ∀ i j, sizeQ (A i j) ≤ Z^v) (hB : ∀ i j, sizeQ (B i j) ≤ Z^(v+1)) :
        ∀ i j, sizeQ ((kronQM A B).val i j) ≤ Z^(v+(v+1)+1) := by
      intro i j
      simp only [kronQM, tabM_val, val_bind, readM_val, mulQ, val_charge]
      exact (sizeQ_mul_le _ _).trans (zpow_add_le' h (hA _ _) (hB _ _))
    split
    · simp only [val_bind]
      exact hkron _ _ hd' htB
    · simp only [val_bind]
      exact hkron _ _ hd' hiB

private theorem evalCost (a : ℕ) : ∃ t b : ℕ, ∀ {Z w : ℕ} {V : Type} [DecidableEq V]
    (o : ObjRepT V d) (s : ℕ) (A : Fin o.ent.length → Matrix (Fin w) (Fin w) ℚ)
    (u v : Fin w → ℚ), 2 ≤ Z → o.size ≤ Z^a → s ≤ Z^a → w ≤ Z^a →
    (∀ i j k, sizeQ (A i j k) ≤ Z^a) → (∀ i, sizeQ (u i) ≤ Z^a) →
    (∀ i, sizeQ (v i) ≤ Z^a) → (KLA.valQM o s A u v).time ≤ Z^t ∧
    sizeQ (KLA.valQM o s A u v).val ≤ Z^b := by
  obtain ⟨t,ht⟩ := KLA.valQM_time_le (d:=d)
  obtain ⟨b,hb⟩ := KLA.valQ_grid (d:=d)
  apply Exists.intro
  apply Exists.intro
  intro Z w V _ o s A u v h ho hs hw hA hu hv
  constructor
  · apply le_trans (ht V o s w _ A u v hA hu hv)
    bounds h (fail)
  · rw [KLA.valQM_val]
    obtain ⟨D,hD,hd,hg⟩ := hb V o s w _ A u v hA hu hv
    apply le_trans ((hg.sizeQ_le hD).trans (gsz_mono hd le_rfl))
    unfold gsz
    apply zpow_add_le' h
    · apply le_trans (size_mul_le _ _)
      apply zpow_add_le' h
      · apply le_trans (size_pow_le _ _)
        bounds h (fail)
      · apply le_trans (size_pow_le _ _)
        bounds h (fail)
    · apply le_trans (size_pow_le _ _)
      bounds h (fail)

private theorem unitCost (a : ℕ) : ∃ t : ℕ, ∀ {Z r : ℕ} (i j : Fin r), 2 ≤ Z →
    r ≤ Z^a → (kronUnitM i j).time ≤ Z^t ∧ ∀ k, sizeQ ((kronUnitM i j).val k) ≤ Z^1 := by
  apply Exists.intro
  intro Z r i j h hr
  unfold kronUnitM
  constructor
  · apply ttab h (zpow_mul_le hr hr)
    intro k
    simp only [time_bind, eqN_time, apply_ite TimeM.time, time_pure, ite_self, add_zero, sizeN]
    bounds h (fail)
  · intro k
    simp only [tabM_val,val_bind,LOPerc.N.M2c1.val_ite,val_pure]
    split <;> simp <;> omega

private theorem enlarge {x : ℕ} (h : 2 ≤ Z) (ha : x ≤ Z ^ a) (hab : a ≤ b) :
    x ≤ Z ^ b := ha.trans (zpow_mono (by omega) hab)

private theorem covCost (Hcv : U_citNM_val) (Hct : U_citNM_time) (kθ kp kc a b : ℕ) :
    ∃ t v : ℕ, ∀ {Z ce L N K Ns mm B : ℕ} {V : Type} [Fintype V] [DecidableEq V]
      (P : DirectedProblem V d) (A : PublicTable V d) (u : SuppEnum A)
      (law : ℕ → Option V → V → Letter d → List V → TimeM ℚ) (m : MixRepT V d)
      (x : Fin (∑ i, (m.comp i).r) → ℚ) (cs : List (CutQ (∑ i, (m.comp i).r))) (s : ℕ) (η : ℚ),
      2 ≤ Z → Fintype.card V ≤ Z ^ a → tabW d K Ns mm B ≤ Z ^ a →
      (N+2) ^ (2*K+2) ≤ Z ^ a → L ≤ Z ^ a → s ≤ Z ^ a → sizeQ η ≤ Z ^ a →
      ⌈η⁻¹⌉₊ ≤ Z ^ a → 0 < η → m.size ≤ Z^a → (∀ i, sizeQ (x i) ≤ Z^a) →
      (∀ w ∈ cs, Sized (Z ^ (b+1)) w) → CITNM.LawHonest A (fun i _ => law i.val) L →
      (∀ i j p c ℓ, (u.L i j p c ℓ).length ≤ N) → TabBound A K Ns mm B →
      let o := covQM ⟨kθ,kp,kc⟩ (Fintype.card V) ce P A u law m x cs s η
      o.time ≤ (ce+1) * Z ^ t ∧ ∀ i j, sizeQ (o.val i j) ≤ Z ^ v := by
  obtain ⟨t₁,b₁,h₁⟩ := doubleCost (d:=d) Hcv Hct kθ kp kc a
  obtain ⟨t₂,b₂,h₂⟩ := dblCost (d:=d) (a+b₁) b
  obtain ⟨t₃,b₃,h₃⟩ := evalCost (d:=d) (4*a+b₁+b₂+2)
  obtain ⟨t₄,h₄⟩ := unitCost (a+a)
  obtain ⟨t₅,h₅⟩ := scanCost a a
  apply Exists.intro
  refine ⟨b₃, ?_⟩
  intro Z ce L N K Ns mm B V _ _ P A u law m x cs s η h hn hw hN hL hs hq hi hp hm hx hc hl hu hA
  have hk : A.k ≤ Z ^ a := hA.1.trans ((show K ≤ 2*K+2 by omega).trans
    ((zpow_const_le (show 2 ≤ N+2 by omega) _).trans hN))
  have hr := (h₅ _ h (m.len_le_size.trans hm) (fun i => (m.width_le_size i).trans hm)).2
  obtain ⟨hot,hob⟩ := h₁ (ce:=ce) P A u law s η h hn hw hN hL hs hq hi hp hl hu hA
  let obj := (CITNM.citNM ⟨kθ,kp,kc⟩ (Fintype.card V) ce P (A.append A) (suppAppend u u)
    (fun i _ => law2M law A.k i.val) s η).val
  have he := (LOPerc.N.lmoT_length_le_size obj).trans hob
  let F := fun i => do
    let y ← readF obj.ent.get i
    dblMatM ce m cs A.k s y.1
  have hF (i) := h₂ (ce:=ce) m cs (obj.ent.get i).1 h (enlarge h hm (Nat.le_add_right _ _))
    (enlarge h ((LOPerc.N.lmoT_keyTime_le obj i).trans hob) (by omega))
    (enlarge h hk (by omega)) (enlarge h hs (by omega)) hc
  have hvec (i) : sizeQ ((kronVM x x).val i) ≤ Z^(a+a+1) := by
    simp only [kronVM, tabM_val, val_bind, readV_val, mulQ, val_charge]
    exact (sizeQ_mul_le _ _).trans (zpow_add_le' h (hx _) (hx _))
  have hval (i j) := h₃ obj s (tabF F).val (kronVM x x).val (kronUnitM i j).val h
    (enlarge h hob (by omega)) (enlarge h hs (by omega))
    (enlarge h (zpow_mul_le hr hr) (by omega))
    (fun k l q => enlarge h ((hF k).2 l q) (by omega))
    (fun k => enlarge h (hvec k) (by omega))
    (fun k => enlarge h ((h₄ i j h hr).2 k) (by omega))
  simp only [covQM,time_bind,val_bind]
  constructor
  · apply wplus h hot
    apply wplus h
    · apply wtabF h he
      intro i
      rw [time_bind]
      exact wplus h (plain ((readF_time_le _ _).trans he)) (hF i).1
    apply wplus h
    · unfold kronVM
      price h (apply hx)
    apply plain
    apply ttab h hr
    intro i
    apply ttab h hr
    intro j
    rw [time_bind]
    exact zpow_add_le' h (h₄ i j h hr).1 (hval i j).1
  · intro i j
    simp only [tabM_val]
    exact (hval i j).2
private theorem covPrec (kc X r : ℕ) (hX : 0 < X) :
    0 < etaC kc X r ∧ ⌈(etaC kc X r)⁻¹⌉₊ ≤ nCov kc X r := by
  have h : 0 < etaC kc X r := by unfold etaC eta1 gam; positivity
  refine ⟨h, Nat.ceil_le.mpr ((inv_le_iff_one_le_mul₀ h).mpr ?_)⟩
  have hx : (0:ℚ) < X := by positivity
  calc
    (1 : ℚ) ≤ (r:ℚ) + 1 := by simp
    _ = _ := by
      unfold etaC eta1 gam nCov
      push_cast
      field_simp
      ring

set_option maxHeartbeats 540000 in
private theorem prep (a kc : ℕ) : ∃ v : ℕ, ∀ {Z X r : ℕ}, 2 ≤ Z → X ≤ Z^a → r ≤ Z^a →
    (eta1M kc X r).time + (divQ (eta1 kc X r) 2).time + (nCovM kc X r).time +
    (thetaM kc X).time + (nSelM kc X r).time + (fuelM kc X).time +
    sizeQ (etaC kc X r) + sizeQ (eta1 kc X r) + sizeQ (theta kc X) +
    nSel kc X r + nCov kc X r + fuel kc X ≤ Z^v := by
  apply Exists.intro
  intro Z X r h hX hr
  simp only [eta1M,thetaM,gamM,nSelM,nCovM,fuelM,etaC,eta1,gam,theta,nSel,nCov,fuel,
    time_bind, val_bind, mulN, addN, val_charge, time_charge, (powCost _ _).1]
  price h (fail)

set_option maxHeartbeats 650000 in
private theorem shiftCost (a b : ℕ) : ∃ t v : ℕ, ∀ {Z r N : ℕ} (η : ℚ) (C : Matrix (Fin r) (Fin r) ℚ),
    2 ≤ Z → r ≤ Z^a → N ≤ Z^a → sizeQ η ≤ Z^a → (∀ i j, sizeQ (C i j) ≤ Z^b) →
    (shiftQM N η C).time ≤ Z^t ∧ ∀ i j, sizeQ ((shiftQM N η C).val i j) ≤ Z^v := by
  apply Exists.intro
  apply Exists.intro
  intro Z r N η C h hr hn he hc
  unfold shiftQM
  constructor
  · rw [time_bind]
    apply zpow_add_le' h
    · price h (fail)
    apply ttab h hr
    intro i
    apply ttab h hr
    intro j
    simp only [time_bind, apply_ite TimeM.time]
    price h (apply hc)
  · intro i j
    simp only [val_bind, tabM_val, apply_ite TimeM.val, apply_ite sizeQ]
    price h (apply hc)

private theorem cutAdd {x e d n y m u v w s t A B C D E F : ℕ}
    (hx : x ≤ A) (h : e+d+n+y+m+u ≤ B)
    (hv : v ≤ C) (hw : w ≤ D) (hs : s ≤ E) (ht : t ≤ F) :
    x+(e+(d+(v+(n+(w+(y+(m+(u+(s+(t+0)))))))))) ≤ C+(A+B+D+E+F) := by omega

private theorem next_length {α : Type} (prev : TimeM (List α))
    (step : List α → ℕ → TimeM α) (j : ℕ) (ih : prev.val.length = j) :
    (do
      let cs ← prev
      let s ← addN j 1
      let c ← step cs s
      EngA.appendM cs [c]).val.length = j + 1 := by
  simp only [val_bind, EngA.N.herdPoolM_time_le_appendM_val, List.length_append,
    List.length_singleton, ih]

/-- MSARunCompressM.lean:436. The actual prefix has one cell per completed cut. -/
theorem cutsQM_length {V : Type} [Fintype V] [DecidableEq V] (p : Prec) (n ce : ℕ)
    (P : DirectedProblem V d) (A : PublicTable V d) (u : SuppEnum A)
    (law : ℕ → Option V → V → Letter d → List V → TimeM ℚ) (X : ℕ) (m : MixRepT V d)
    (x : Fin (∑ i, (m.comp i).r) → ℚ) (j : ℕ) :
    (cutsQM p n ce P A u law X m x j).val.length = j := by
  induction j with
  | zero => simp only [cutsQM, val_pure, List.length_nil]
  | succ j ih =>
    rewrite [cutsQM]
    exact next_length _ (cutStepM p n ce P A u law X m x) j ih

set_option maxHeartbeats 270000 in
private theorem cutsCost (Hcv : U_citNM_val) (Hct : U_citNM_time) (kθ kp kc a : ℕ) :
    ∃ t b : ℕ, ∀ {Z ce L N K Ns mm B X : ℕ} {V : Type} [Fintype V] [DecidableEq V]
      (P : DirectedProblem V d) (A : PublicTable V d) (u : SuppEnum A)
      (law : ℕ → Option V → V → Letter d → List V → TimeM ℚ) (m : MixRepT V d)
      (x : Fin (∑ i, (m.comp i).r) → ℚ) (j : ℕ),
      2 ≤ Z → Fintype.card V ≤ Z ^ a → tabW d K Ns mm B ≤ Z ^ a →
      (N+2) ^ (2*K+2) ≤ Z ^ a → L ≤ Z ^ a → j ≤ Z ^ a → X ≤ Z ^ a →
      0 < X → m.size ≤ Z^a → (∀ i, sizeQ (x i) ≤ Z^a) →
      CITNM.LawHonest A (fun i _ => law i.val) L →
      (∀ i j p c ℓ, (u.L i j p c ℓ).length ≤ N) → TabBound A K Ns mm B →
      let o := cutsQM ⟨kθ,kp,kc⟩ (Fintype.card V) ce P A u law X m x j
      o.time ≤ (ce+1) * Z ^ t ∧ ∀ w ∈ o.val, Sized (Z ^ (b+1)) w := by
  obtain ⟨s,hscan⟩ := scanCost a a
  obtain ⟨w,hwidth⟩ := mixWidth (d:=d) a
  obtain ⟨i,hid⟩ := idCost (a+a)
  obtain ⟨v,hv'⟩ := prep (a+a) kc
  let D := a+a+v
  obtain ⟨b,hsel⟩ := selCost D
  obtain ⟨t₁,b₁,hcov⟩ := covCost (d:=d) Hcv Hct kθ kp kc D b
  obtain ⟨t₂,b₂,hshift⟩ := shiftCost D b₁
  obtain ⟨t₃,hs⟩ := hsel b₂
  let T := w+v+t₁+t₂+i+t₃+12
  -- One addN, the step itself and the j+6 append before summing over the cuts.
  let U := (a+3) + (T + (a+6+1) + 1) + 1
  refine ⟨a+U,b,?_⟩
  intro Z ce L N K Ns mm B X V _ _ P A u law m x j h hn hw hN hL hj hX h0 hm hx hl hu hA
  let R := ∑ i, (m.comp i).r
  let W := (mixWM m).val
  have hr : R ≤ Z^(a+a) := (hscan _ h (m.len_le_size.trans hm) (fun k => (m.width_le_size k).trans hm)).2
  obtain ⟨hmt,hmv⟩ := hwidth m h hm
  have hpr := hv' h (enlarge h hX (Nat.le_add_right a a)) hmv
  have hD := zpow_mono (show 1 ≤ Z by omega) (show a ≤ D by unfold D; omega)
  have hrD := enlarge h hr (show a+a ≤ D by unfold D; omega)
  have hd := zpow_mono (show 1 ≤ Z by omega) (show v ≤ D by unfold D; omega)
  obtain ⟨he,hei⟩ := covPrec kc X W h0
  change _ ≤ nCov kc X (mixWM m).val at hei
  let p : Prec := ⟨kθ,kp,kc⟩
  have hpar := hpr.trans hd
  have hfu := (Nat.le_add_left _ _).trans hpar
  have hpa := (Nat.le_add_right _ _).trans hpar
  have hnc := (Nat.le_add_left _ _).trans hpa
  have hpb := (Nat.le_add_right _ _).trans hpa
  have hns := (Nat.le_add_left _ _).trans hpb
  have hpc := (Nat.le_add_right _ _).trans hpb
  have hθ := (Nat.le_add_left _ _).trans hpc
  have hpd := (Nat.le_add_right _ _).trans hpc
  have he1 := (Nat.le_add_left _ _).trans hpd
  have hec := (Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans hpd)
  have step (cs : List (CutQ R)) (hcs : ∀ c ∈ cs, Sized (Z^(b+1)) c) (j' : ℕ) (hj' : j' ≤ Z^a) :
      let o := cutStepM p (Fintype.card V) ce P A u law X m x cs j'
      o.time ≤ (ce+1)*Z^T ∧ Sized (Z^(b+1)) o.val := by
    have hc := hcov (ce:=ce) P A u law m x cs j' (etaC kc X W) h (hn.trans hD)
      (hw.trans hD) (hN.trans hD) (hL.trans hD) (hj'.trans hD) hec (hei.trans hnc) he (hm.trans hD)
      (fun k => (hx k).trans hD) hcs hl hu hA
    have hsh := hshift (N:=nCov kc X W) (eta1 kc X W) _ h hrD hnc he1 hc.2
    have hse := hs (N:=nSel kc X W) (f:=fuel kc X) _ (theta kc X) h hrD hns hfu hθ hsh.2
    have h1 (r) : (eta1M kc X r).val = eta1 kc X r := by
      simp only [eta1M, gamM, val_bind, powQ_val, mulN, addN, castQ, addQ, mulQ, divQ, val_charge, eta1, gam]
    have h2 : (thetaM kc X).val = theta kc X := by
      simp only [thetaM, gamM, val_bind, powQ_val, mulN, addN, castQ, mulQ, divQ, val_charge, theta, gam]
    have h3 : (fuelM kc X).val = fuel kc X := by
      simp only [fuelM, val_bind, mulN, addN, val_charge, (powCost _ _).1, fuel]
    have h4 (r) : (nCovM kc X r).val = nCov kc X r := by
      simp only [nCovM, val_bind, mulN, addN, val_charge, (powCost _ _).1, nCov]
    have h5 (r) : (nSelM kc X r).val = nSel kc X r := by
      simp only [nSelM, val_bind, mulN, addN, val_charge, (powCost _ _).1, nSel]
    have h6 (r) : (divQ (eta1 kc X r) 2).val = etaC kc X r := divQ_v _ _
    simp only [cutStepM,time_bind',val_bind',pure_v,time_pure,p,oneMatM_val,h1,h2,h3,h4,h5,h6]
    refine ⟨?_,?_⟩
    · have ht : (ce+1)*Z^t₁ + (Z^w + Z^v + Z^t₂ + Z^i + Z^t₃) ≤ (ce+1)*Z^T := by
        have hh := wplus (e:=ce) h (le_refl ((ce+1)*Z^t₁)) (plain
          (zpow_add_le' h (zpow_add_le' h (zpow_add_le' h (zpow_add_le' h
            (le_refl (Z^w)) (le_refl (Z^v))) (le_refl (Z^t₂))) (le_refl (Z^i))) (le_refl (Z^t₃))))
        exact hh.trans (Nat.mul_le_mul_left _ (zpow_mono (by omega) (by unfold T; omega)))
      refine le_trans ?_ ht
      have hcovT := hc.1
      have hshT := hsh.1
      have hsT := hse.1
      have hI := hid h hr
      change (oneMatM (∑ i, (m.comp i).r)).time ≤ _ at hI
      unfold W at hcovT hshT hsT
      have hpr' := (Nat.le_add_right _ _).trans hpr
      have hpr' := (Nat.le_add_right _ _).trans hpr'
      have hpr' := (Nat.le_add_right _ _).trans hpr'
      have hpr' := (Nat.le_add_right _ _).trans hpr'
      have hpr' := (Nat.le_add_right _ _).trans hpr'
      have hpr' := (Nat.le_add_right _ _).trans hpr'
      exact cutAdd hmt hpr' hcovT hshT hI hsT
    · exact hse.2
  dsimp only
  suffices ht : (cutsQM p (Fintype.card V) ce P A u law X m x j).time ≤
      j * ((ce+1) * Z^U) ∧ ∀ c ∈ (cutsQM p (Fintype.card V) ce P A u law X m x j).val,
        Sized (Z^(b+1)) c from ⟨ht.1.trans (wmul hj le_rfl), ht.2⟩
  induction j with
  | zero => simp [cutsQM]
  | succ j ih =>
    obtain ⟨ht,hc⟩ := ih ((Nat.le_succ _).trans hj)
    have hg := step _ hc (j+1) hj
    simp only [cutsQM, time_bind', val_bind', addN, val_charge, time_charge,
      EngA.N.herdPoolM_time_le_appendM_time, EngA.N.herdPoolM_time_le_appendM_val,
      List.length_singleton, cutsQM_length]
    constructor
    · rw [Nat.succ_mul]
      apply Nat.add_le_add ht
      have hsize : sizeN j + sizeN 1 + 1 ≤ Z^(a+1+1+1) :=
        zpow_succ_le h (zpow_add_le' h ((size_le_self j).trans ((Nat.le_succ j).trans hj))
          ((size_le_self _).trans (zpow_const_le h 1)))
      have hcopy : j + 6 ≤ Z^(a+6+1) :=
        zpow_add_le' h ((Nat.le_succ j).trans hj) (zpow_const_le h 6)
      have hk := wplus (e:=ce) h (plain hsize) (wplus h hg.1 (plain hcopy))
      exact hk
    · intro c hmem
      simp only [List.mem_append,List.mem_singleton] at hmem
      rcases hmem with hc'|rfl
      · exact hc _ hc'
      · exact hg.2
private theorem sqrtCost (a b : ℕ) : ∃ t : ℕ, ∀ {Z : ℕ} (q v : ℚ),
    2 ≤ Z → sizeQ q ≤ Z^a → sizeQ v ≤ Z^b → (KLA.sqrtLoM q v).time ≤ Z^t := by
  apply Exists.intro
  intro Z q v h hq hv
  apply le_trans (KLA.sqrtLoM_time_le _ _)
  unfold tLowerSqrt
  bounds h (fail)

private theorem mixCost (a : ℕ) : ∃ t b : ℕ, ∀ {Z : ℕ} {V : Type} [DecidableEq V]
    (m : MixRepT V d) (τ : ℚ), 2 ≤ Z → m.size ≤ Z^a → sizeQ τ ≤ Z^a →
    let res := mixUVM m τ
    res.time ≤ Z ^ t ∧ ∀ i, sizeQ (res.val.1 i) + sizeQ (res.val.2 i) ≤ Z ^ b := by
  obtain ⟨t₁,h₁⟩ := mixWidth (d:=d) a
  obtain ⟨t₂,h₂⟩ := scanCost a a
  obtain ⟨t₄,h₄⟩ := sqrtCost a a
  apply Exists.intro
  apply Exists.intro
  intro Z V _ m τ h hm hτ
  have hl := m.len_le_size.trans hm
  have hmw := (h₁ m h hm).1
  have hw (i) := (m.width_le_size i).trans hm
  obtain ⟨hscan,hr⟩ := h₂ _ h hl hw
  have hq (i) := (m.sizeQ_coef_le_size i).trans hm
  have hsq (i) := h₄ |m.coef i| τ h (by rw [absSize]; exact hq _) hτ
  have habs (i) : sizeQ |m.coef i| ≤ Z^a := by rw [absSize]; exact hq _
  have huv (i) (j : Fin (m.comp i).r) :
      sizeQ ((m.comp i).u j) + sizeQ ((m.comp i).v j) ≤ Z^a := by
    apply le_trans _ ((I4.comp_size_le_mix m i).trans hm)
    have hl := Finset.single_le_sum (f:=fun k => sizeQ ((m.comp i).u k) + sizeQ ((m.comp i).v k))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    unfold CPRepT.size
    omega
  have hu (i j) := (Nat.le_add_right _ _).trans (huv i j)
  have hv (i j) := (Nat.le_add_left _ _).trans (huv i j)
  unfold mixUVM
  generalize hsg : tabF (fun i => do
    let c ← readF m.coef i
    let b ← ltQ c 0
    if b then pure (-1 : ℚ) else pure 1) = signs
  have hsgn (i) : sizeQ (signs.val i) ≤ Z^1 := by
    rw [← hsg, tabF_val]
    simp only [val_bind]
    split <;> simpa [sizeQ_neg] using h
  simp only [time_bind,time_pure,val_bind,val_pure,tabF_val,readF,val_charge,absQM_val',
    KLA.sqrtLoM_val]
  constructor
  · apply zpow_add_le' h hmw
    apply zpow_add_le' h
    · apply ttabF h hl
      intro i
      simp only [time_bind, readF, val_charge, absQM_val']
      price h (first | apply hq | apply hsq | apply habs)
    apply zpow_add_le' h
    · rw [← hsg]
      apply ttabF h hl
      intro i
      simp only [time_bind, apply_ite TimeM.time, time_pure, ite_self]
      price h (apply hq)
    price h (first | apply hq | apply hsgn | apply hu | apply hv | apply habs | apply hw)
  · intro i
    price h (first | apply hq | apply hsgn | apply hu | apply hv | apply habs | apply hw)

private theorem c0Cost (a : ℕ) : ∃ t : ℕ, ∀ {Z : ℕ} (η : ℚ), 2 ≤ Z →
    sizeQ η ≤ Z^a → ⌈η⁻¹⌉₊ ≤ Z^a → (c0M η).time ≤ Z^t ∧
      0 < (c0M η).val ∧ (c0M η).val ≤ Z^(a+1) := by
  apply Exists.intro
  intro Z η h he hi
  have hc : (c0M η).val = c0 η := by
    by_cases hg : 1 ≤ ⌈η⁻¹⌉₊ <;> simp [c0M, divQ, ceilQ, leN, one_div, c0, max_def, hg]
  rw [hc]
  refine ⟨?_,c0_pos η,(c0_le η).trans (zpow_succ_le h hi)⟩
  unfold c0M
  simp only [time_bind, val_bind, divQ, ceilQ, leN, val_charge, time_charge, one_div, sizeN]
  apply zpow_add_le' h
  · bounds h (fail)
  apply zpow_add_le' h
  · bounds h (fail)
  apply zpow_add_le' h
  · bounds h (fail)
  apply LOPerc.N.M2c1.iteT (k := 0) _ <;> exact Nat.zero_le _

private theorem rootCost (a : ℕ) : ∃ t : ℕ, ∀ {Z r : ℕ} (η : ℚ) (x y : Fin r → ℚ),
    2 ≤ Z → sizeQ η ≤ Z^a → ⌈η⁻¹⌉₊ ≤ Z^a → r ≤ Z^a →
    (∀ i, sizeQ (x i) ≤ Z^a) → (∀ i, sizeQ (y i) ≤ Z^a) →
    (rootValCM x y η).time ≤ Z^t := by
  obtain ⟨t,ht⟩ := c0Cost a
  apply Exists.intro
  intro Z r η x y h he hi hr hx hy
  obtain ⟨hc,_,hc'⟩ := ht η h he hi
  unfold rootValCM kap0M nOutM LOPerc.maxQM LOPerc.minQM
  simp only [time_bind, val_bind, apply_ite TimeM.time, apply_ite TimeM.val, val_pure,
    time_pure, apply_ite sizeQ]
  price h (first | apply hx | apply hy)


private theorem blkCost (a b : ℕ) : ∃ t : ℕ, ∀ {Z r j : ℕ}
    (cs : List (CutQ r)) (s : Fin (j+1)), 2 ≤ Z → j ≤ Z^a →
    (∀ w ∈ cs, Sized (Z^(b+1)) w) →
    (blkDimM cs j s).time ≤ Z^t ∧ (blkDimM cs j s).val ≤ Z^(b+1) ∧
    blkDim cs j s ≤ Z^(b+1) := by
  apply Exists.intro
  intro Z r j cs s h hj hc
  have ht := zpow_succ_le h hj
  have hl := (getSized (bump h b) hc (s.val-1)).2.2
  have hb : blkDim cs j s ≤ Z^(b+1) := by
    unfold blkDim
    split
    · exact Nat.one_le_pow _ _ (by omega)
    · exact hl
  refine ⟨?_,?_,hb⟩
  · unfold blkDimM
    simp only [time_bind, apply_ite TimeM.time, time_pure]
    apply zpow_add_le' h
    · price h (fail)
    apply zpow_add_le' h
    · price h (fail)
    apply bchoice h (zpow_const_le h 0)
    price h (fail)
  · simpa only [val_bind, blkDimM, eqN, val_charge, Bool.or_eq_true, decide_eq_true_eq,
      apply_ite TimeM.val, val_pure, subN, getL, lengthL, blkDim] using hb

private theorem widthsD (a b : ℕ) : ∃ t u : ℕ, ∀ {Z r j : ℕ} (cs : List (CutQ r)),
    2 ≤ Z → j ≤ Z^a → (∀ w ∈ cs, Sized (Z^(b+1)) w) →
    (widthDM cs j).time ≤ Z^t ∧ (widthDM cs j).val ≤ Z^(a+1+(b+1)) ∧
    (sigScanM (fun s => blkDim cs j s)).time ≤ Z^u ∧ widthD cs j ≤ Z^(a+1+(b+1)) := by
  obtain ⟨p,hp⟩ := blkCost a b
  obtain ⟨t,ht⟩ := widths (a+1) (b+1) (p+(b+1)+1+1)
  obtain ⟨u,hu⟩ := scanCost (a+1) (b+1)
  refine ⟨t,u,?_⟩
  intro Z r j cs h hj hc
  have hdim (s) := hp cs s h hj hc
  have hj' := zpow_succ_le h hj
  have hscan := hu _ h hj' (fun s => (hdim s).2.2)
  have hw := ht (fun x s => do
      let v ← blkDimM cs j s
      addN x v) h hj' (fun x s => Nat.add_le_add_left (hdim s).2.1 x) (by
    intro x s
    have hx := size_le_self x
    have hh := zpow_succ_le h (zpow_add_le' h (hdim s).1 ((size_le_self _).trans (hdim s).2.1))
    simp only [time_bind, addN, time_charge, sizeN]
    omega)
  exact ⟨hw.1,hw.2,hscan⟩

set_option maxHeartbeats 700000 in
private theorem normCost (a b : ℕ) : ∃ t v : ℕ, ∀ {Z r j L : ℕ} (x : Fin r → ℚ)
    (i : Fin r) (η : ℚ), 2 ≤ Z → r ≤ Z^a → j ≤ Z^a → sizeQ η ≤ Z^a → ⌈η⁻¹⌉₊ ≤ Z^a →
    L ≤ Z^b → (∀ k, sizeQ (x k) ≤ Z^b) →
    let u := (do
      let bb ← sumF (fun k => do
        let y ← readF x k
        mulQ y y)
      let ib ← divQ 1 bb
      let tol ← tolBM j η L r
      let sq ← KLA.sqrtLoM ib tol
      let ba ← readF x i
      mulQ sq ba)
    u.time ≤ Z^t ∧ sizeQ u.val ≤ Z^v := by
  obtain ⟨c,ht⟩ := c0Cost a
  apply Exists.intro
  apply Exists.intro
  intro Z r j L x i η h hr hj he hi hl hx
  obtain ⟨hc,_,hc'⟩ := ht η h he hi
  simp only [tolBM,kap0M,time_bind,val_bind]
  constructor <;> price h (apply hx)

private theorem blkEntCost (a b : ℕ) : ∃ t v : ℕ, ∀ {Z r j : ℕ} (cs : List (CutQ r))
    (x y : Fin r → ℚ) (η : ℚ) (s : Fin (j+1)) (k : Fin r) (i : Fin (blkDim cs j s)),
    2 ≤ Z → r ≤ Z^a → j ≤ Z^a → sizeQ η ≤ Z^a → ⌈η⁻¹⌉₊ ≤ Z^a →
    (∀ i, sizeQ (x i) ≤ Z^a) → (∀ i, sizeQ (y i) ≤ Z^a) →
    (∀ w ∈ cs, Sized (Z^(b+1)) w) →
    (blkBEntM x y cs j η s k i).time ≤ Z^t ∧ sizeQ (blkBEntM x y cs j η s k i).val ≤ Z^v := by
  obtain ⟨t,v,ht⟩ := normCost a (b+1)
  obtain ⟨p,hp⟩ := blkCost a b
  apply Exists.intro
  refine ⟨a+v,?_⟩
  intro Z r j cs x y η s k i h hr hj he hi hx hy hc
  have hs := zpow_succ_le h hj
  let c := cs.getD (s.val-1) (CutQ.none r)
  have hh : Sized (Z^(b+1)) c := getSized (bump h b) hc _
  have hu : ∀ k, sizeQ (c.bs.getD i.val 0 k) ≤ Z^(b+1) := by
    by_cases hlen : i.val < c.bs.length
    · rw [List.getD_eq_getElem _ _ hlen]
      exact hh.2.1 _ (List.getElem_mem _)
    · rw [List.getD_eq_default _ _ (by omega)]
      intro k
      rw [Pi.zero_apply,sizeQ_zero]
      exact Nat.one_le_pow _ _ (by omega)
  have hd := (hp cs s h hj hc).2.2
  have hlen := hh.2.2
  have hn := ht _ k η h hr hj he hi hlen hu
  constructor
  · simp only [blkBEntM, time_bind, val_bind, apply_ite TimeM.time]
    apply zpow_add_le' h
    · price h (fail)
    apply bchoice h ((readF_time_le _ _).trans hr)
    apply zpow_add_le' h
    · price h (fail)
    apply bchoice h ((readF_time_le _ _).trans hr)
    apply zpow_add_le' h
    · price h (fail)
    apply zpow_add_le' h
    · price h (fail)
    apply zpow_add_le' h
    · price h (fail)
    apply le_trans (b := Z^t + (Z^(b+1)+1))
    · have ht' := hn.1
      simp only [time_bind,val_bind] at ht'
      simp only [lengthL, time_charge, val_charge, getL, subN]
      unfold c at *
      omega
    exact zpow_add_le' h le_rfl (zpow_succ_le h le_rfl)
  · simp only [blkBEntM, val_bind, apply_ite TimeM.val]
    split
    · exact enlarge h (hx _) (by omega)
    split
    · exact enlarge h (hy _) (by omega)
    · exact enlarge h hn.2 (by omega)

private theorem coreCost (a b : ℕ) : ∃ t v : ℕ, ∀ {Z ce j : ℕ} {V : Type} [DecidableEq V]
    (m : MixRepT V d) (x y : Fin (∑ i, (m.comp i).r) → ℚ)
    (cs : List (CutQ (∑ i, (m.comp i).r))) (η : ℚ) (κ : TKey V d),
    2 ≤ Z → m.size ≤ Z^a → j ≤ Z^a → κ.1 ≤ Z^a → sizeQ η ≤ Z^a → ⌈η⁻¹⌉₊ ≤ Z^a →
    (∀ i, sizeQ (x i) ≤ Z^a) → (∀ i, sizeQ (y i) ≤ Z^a) →
    (∀ w ∈ cs, Sized (Z^(b+1)) w) →
    let G := coreGM ce m x y cs j η κ
    G.time ≤ (ce+1)*Z^t ∧ ∀ i k, sizeQ (G.val i k) ≤ Z^v := by
  obtain ⟨t₁,h₁⟩ := fCost (d:=d) a
  obtain ⟨u,hu⟩ := scanCost a a
  obtain ⟨t₂,v₂,h₂⟩ := blkEntCost (a+a) b
  obtain ⟨t₃,v₃,h₃⟩ := widthsD a b
  apply Exists.intro
  apply Exists.intro
  intro Z ce j V _ m x y cs η κ h hm hj hk he hi hx hy hc
  obtain ⟨ha,hA⟩ := h₁ (ce:=ce) m κ h hm
  obtain ⟨_,_,hs,hd⟩ := h₃ cs h hj hc
  have hr := (hu _ h (m.len_le_size.trans hm) (fun i => (m.width_le_size i).trans hm)).2
  have hj' := zpow_succ_le h hj
  have hbase := zpow_mono (show 1 ≤ Z by omega) (Nat.le_add_right a a)
  have hw (s i k) := h₂ cs x y η s i k h hr (hj.trans hbase) (he.trans hbase)
    (hi.trans hbase) (fun i => (hx i).trans hbase) (fun i => (hy i).trans hbase) hc
  have hbt (s i k) := (hw s i k).1
  have hbv (s i k) := (hw s i k).2
  unfold coreGM
  constructor
  · rw [time_bind]
    apply wplus h ha
    apply plain
    rw [time_bind]
    apply zpow_add_le' h
    · price h (fail)
    apply ttab h hd
    intro i
    apply ttab h hd
    intro k
    simp only [time_bind, apply_ite TimeM.time, time_pure]
    apply zpow_add_le' h hs
    apply zpow_add_le' h hs
    apply zpow_add_le' h
    · price h (fail)
    apply zpow_add_le' h
    · price h (fail)
    apply bchoice h
    · price h (first | apply hbt | apply hbv | apply hA)
    exact zpow_const_le h 0
  · intro i k
    simp only [val_bind, tabM_val, apply_ite TimeM.val, apply_ite sizeQ]
    apply bchoice h <;> price h (first | apply hbt | apply hbv | apply hA)

private theorem certCost (a : ℕ) : ∃ t : ℕ, ∀ {Z r N : ℕ} (γ : ℚ)
    (G : Matrix (Fin r) (Fin r) ℚ), 2 ≤ Z → r ≤ Z^a → N ≤ Z^a →
    sizeQ γ ≤ Z^a → (∀ i j, sizeQ (G i j) ≤ Z^a) →
    (KLA.shrinkRoundM γ N G).time + (KLA.contrCertOfLDLM (KLA.shrinkRoundM γ N G).val).time ≤ Z^t := by
  obtain ⟨b,hb⟩ : ∃ b : ℕ, ∀ {Z r N : ℕ} (γ : ℚ) (G : Matrix (Fin r) (Fin r) ℚ),
      2 ≤ Z → N ≤ Z^a → sizeQ γ ≤ Z^a → (∀ i j, sizeQ (G i j) ≤ Z^a) →
      ∀ i j, sizeQ ((KLA.shrinkRoundM γ N G).val i j) ≤ Z^b := by
    apply Exists.intro
    intro Z r N γ G h hn hg hG i j
    unfold KLA.shrinkRoundM
    price h (apply hG)
  obtain ⟨s,hs⟩ := KLA.shrinkRoundM_time_le
  obtain ⟨u,hu⟩ := KLA.contrCertOfLDLM_time_le
  apply Exists.intro
  intro Z r N γ G h hr hn hg hG
  apply le_trans (Nat.add_le_add (hs r _ N γ G hG hg ((size_le_self N).trans hn))
    (hu r _ _ (hb γ G h hn hg hG)))
  bounds h (fail)

private theorem blkUnitCost (a b : ℕ) : ∃ t : ℕ, ∀ {Z r j s : ℕ} (cs : List (CutQ r)),
    2 ≤ Z → j ≤ Z^a → s ≤ Z^a → (∀ w ∈ cs, Sized (Z^(b+1)) w) →
    (blkUnitM cs j s).time ≤ Z^t := by
  obtain ⟨t,ht⟩ := blkCost a b
  obtain ⟨p,q,hq⟩ := widthsD a b
  apply Exists.intro
  intro Z r j s cs h hj hs hc
  obtain ⟨_,_,hsc,hd⟩ := hq cs h hj hc
  have hd' : ∑ i, blkDim cs j i ≤ Z^(a+1+(b+1)) := hd
  have hbt (i) := (ht cs i h hj hc).1
  have hbv (i) := (ht cs i h hj hc).2.1
  simp only [blkUnitM, Costfix.checkedM_eq, time_bind, apply_dite TimeM.time, val_bind]
  price h (first | apply hbt | apply hbv)
  all_goals apply LOPerc.N.M2c1.iteT _ <;> exact Nat.zero_le _

private theorem outCost (a b : ℕ) : ∃ t : ℕ, ∀ {Z ce j : ℕ} {V : Type} [DecidableEq V]
    (m : MixRepT V d) (x y : Fin (∑ i, (m.comp i).r) → ℚ)
    (cs : List (CutQ (∑ i, (m.comp i).r))) (η : ℚ) (κ : TKey V d),
    2 ≤ Z → m.size ≤ Z^a → j ≤ Z^a → κ.1 ≤ Z^a → sizeQ η ≤ Z^a → ⌈η⁻¹⌉₊ ≤ Z^a →
    (∀ i, sizeQ (x i) ≤ Z^a) → (∀ i, sizeQ (y i) ≤ Z^a) →
    (∀ w ∈ cs, Sized (Z^(b+1)) w) →
    (outEntM ce m x y cs j η κ).time ≤ (ce+1)*Z^t := by
  obtain ⟨t₁,v₁,h₁⟩ := coreCost (d:=d) a b
  obtain ⟨p,q,hq⟩ := widthsD a b
  obtain ⟨c,hc⟩ := c0Cost a
  obtain ⟨u,hu⟩ := idCost (a+1+(b+1))
  obtain ⟨t₂,h₂⟩ := certCost (v₁+8*a+2*b+250)
  apply Exists.intro
  intro Z ce j V _ m x y cs η κ h hm hj hk he hi hx hy hcs
  obtain ⟨hc₀,_,hc₀'⟩ := hc η h he hi
  obtain ⟨hd,hd',_,hr⟩ := hq cs h hj hcs
  obtain ⟨ha,hA⟩ := h₁ (ce:=ce) m x y cs η κ h hm hj hk he hi hx hy hcs
  have hI := hu h hr
  have hzero := lmoT_tabM_le (fun _ : Fin (widthD cs j) =>
    tabM (widthD cs j) (fun _ => pure (0 : ℚ)) 0) (fun _ => 0) hr
    (fun _ => lmoT_tabM_le _ _ hr (c:=0) (fun _ => le_rfl))
  let G := (coreGM ce m x y cs j η κ).val
  let k := (kap0M j η).val
  let N := (nOutM j η (widthDM cs j).val).val
  have hn : N ≤ Z^(v₁+8*a+2*b+250) := by
    simp only [N,nOutM,val_bind,addN,mulN,val_charge]
    exact enlarge h (zpow_mul_le (zpow_mul_le (zpow_mul_le (zpow_const_le h 128)
      (zpow_succ_le h hj)) hc₀') (zpow_succ_le h hd')) (by omega)
  have hg : sizeQ k ≤ Z^(v₁+8*a+2*b+250) := by
    simp only [k,kap0M,val_bind,divQ,castQ,addQ,mulQ,val_charge]
    have hcast (u i : ℕ) (hi' : u ≤ Z^i) : sizeQ (u : ℚ) ≤ Z^(i+1) := by
      rw [sizeQ_natCast]; exact zpow_succ_le h ((size_le_self _).trans hi')
    have h16 := (show sizeQ (16:ℚ) ≤ 6 by decide).trans (zpow_const_le h 6)
    have h1 := sizeQ_one.le.trans (base h)
    have h1' := zpow_add_le' h (hcast _ _ hj) h1
    have h3 := zpow_succ_le h (zpow_mul_le (base h) h1')
    exact (sizeQ_div_le _ _).trans (enlarge h (zpow_add_le' h h1 ((sizeQ_mul_le _ _).trans
      (zpow_add_le' h ((sizeQ_mul_le _ _).trans
        (zpow_add_le' h h16 ((sizeQ_add_le _ _).trans h3))) (hcast _ _ hc₀')))) (by omega))
  have hcert := h₂ k G h (enlarge h hr (by omega)) hn hg (fun i j => enlarge h (hA i j) (by omega))
  let F := KLA.shrinkRoundM k N G
  have hft : F.time ≤ Z^t₂ := (Nat.le_add_right _ _).trans hcert
  have hct : (KLA.contrCertOfLDLM F.val).time ≤ Z^t₂ := (Nat.le_add_left _ _).trans hcert
  have hfb : (do
      let D ← KLA.zeroMatM (widthD cs j)
      let I ← oneMatM (widthD cs j)
      let w ← tabF (fun _ : Fin (widthD cs j) => pure (1:ℚ))
      pure (D,I,w)).time ≤ Z^(a+1+(b+1)) * (Z^(a+1+(b+1)) * 0 + Z^(a+1+(b+1)) + 1) +
      Z^(a+1+(b+1)) + 1 + (Z^u + (Z^(a+1+(b+1)) * (0+1) + 1)) := by
    simp only [time_bind,time_pure,add_zero]
    exact Nat.add_le_add hzero (Nat.add_le_add hI ((tabF_time_le _ (c:=0) (fun _ => le_rfl)).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ hr) _)))
  let fallback : TimeM (Matrix (Fin (widthD cs j)) (Fin (widthD cs j)) ℚ ×
      Matrix (Fin (widthD cs j)) (Fin (widthD cs j)) ℚ × (Fin (widthD cs j) → ℚ)) := do
    let D ← KLA.zeroMatM (widthD cs j)
    let I ← oneMatM (widthD cs j)
    let w ← tabF (fun _ : Fin (widthD cs j) => pure (1:ℚ))
    pure (D,I,w)
  simp only [outEntM,time_bind,apply_ite TimeM.time]
  apply wplus h
  · price h (fail)
  apply wchoice h
  · apply wplus h ha
    apply plain
    apply zpow_add_le' h
    · unfold kap0M
      price h (fail)
    apply zpow_add_le' h hd
    apply zpow_add_le' h
    · unfold nOutM
      price h (fail)
    apply zpow_add_le' h hft
    apply zpow_add_le' h hct
    apply le_trans (b:=fallback.time)
    · split
      · exact Nat.zero_le _
      · exact le_rfl
    apply le_trans hfb
    bounds h (fail)
  · apply plain
    apply le_trans hfb
    bounds h (fail)

private theorem keysCost (a : ℕ) : ∃ t b : ℕ, ∀ {Z ce N K Ns mm B j : ℕ}
    {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    (A : PublicTable V d) (u : SuppEnum A), 2 ≤ Z → Fintype.card V ≤ Z^a →
    tabW d K Ns mm B ≤ Z ^ a → (N+2) ^ (2*K+2) ≤ Z ^ a → j ≤ Z^a →
    (∀ i j p c ℓ, (u.L i j p c ℓ).length ≤ N) → TabBound A K Ns mm B →
    (flatMapL (fun l => do
      let L ← KEnum2.effKeysAtListM P (Fintype.card V) u l
      dedupL ce L) (List.range j)).time ≤ (ce+1)*Z^t ∧ (outKeys P u j).length ≤ Z^b := by
  obtain ⟨t,ht⟩ := KEnum2.effKeysAtListM_time_le d
  obtain ⟨p,hp⟩ : ∃ p : ℕ, ∀ {Z n j k N m : ℕ}, 2 ≤ Z → n ≤ Z^a → j ≤ Z^a →
      k ≤ Z^a → m ≤ Z^a → N^k ≤ Z^a → qEff d ^ (k*m) ≤ Z^(a+1) →
      (n*N^k*qEff d^(k*m)+n+j+m+k+n+2)^t +
        ((n*(d+2)*(d.factorial*d)*(N^k*qEff d^(k*m))+1)^2 * 2) ≤ Z^p := by
    apply Exists.intro
    intro Z n j k N m h hn hj hk hm hN hq
    bounds h (fail)
  apply Exists.intro
  apply Exists.intro
  intro Z ce N K Ns mm B j V _ _ P A u h hn hw hN hj hu hA
  have hk : A.k ≤ Z ^ a := hA.1.trans ((show K ≤ 2*K+2 by omega).trans
    ((zpow_const_le (show 2 ≤ N+2 by omega) _).trans hN))
  have hN' : N ^ A.k ≤ Z^a := (Nat.pow_le_pow_left (Nat.le_add_right _ 2) _).trans
    ((Nat.pow_le_pow_right (by omega) (show A.k ≤ 2*K+2 by have := hA.1; omega)).trans hN)
  have hm : ∃ m : ℕ, A.TupleLenLE m ∧ m ≤ Z^a ∧ qEff d ^ (A.k*m) ≤ Z^(a+1) := by
    by_cases hh : 0 < A.k ∧ Nonempty (Letter d)
    · obtain ⟨hk',⟨ℓ⟩⟩ := hh
      have hpos := I4.one_le_of_SuppCardLE hA.2.1 hk' P.root ℓ
      have hq : 2 ≤ qEff d := by
        have hf := Fintype.card_pos_iff.2 (show Nonempty (Letter d) from ⟨ℓ⟩)
        unfold qEff; nlinarith
      have hb : qEff d ^ (A.k*mm) ≤ Z^a := calc
        _ ≤ qEff d ^ (K*mm) := Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ hA.1)
        _ ≤ Ns ^ K * qEff d ^ (K*mm) := Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ hpos)
        _ ≤ _ := (Nat.le_add_right _ B).trans hw
      exact ⟨mm,hA.2.2.1,(Nat.le_mul_of_pos_left _ hk').trans ((zpow_const_le hq _).trans hb),
        enlarge h hb (Nat.le_succ _)⟩
    · refine ⟨0,fun i _ _ _ ℓ => (hh ⟨Nat.zero_lt_of_lt i.isLt, ⟨ℓ⟩⟩).elim,Nat.zero_le _,?_⟩
      rw [mul_zero,pow_zero]; exact Nat.one_le_pow _ _ (by omega)
  obtain ⟨m,hm,hb,hq⟩ := hm
  have hS := (Finset.card_le_univ P.S).trans hn
  constructor
  · rw [flatMapL_time]
    have hsum := hc_sum_map_le_mul (List.range j) (fun l => (do
      let L ← KEnum2.effKeysAtListM P (Fintype.card V) u l
      dedupL ce L).time) (c := (ce+1)*Z^p) (by
        intro l hmem
        have hj' := (List.mem_range.mp hmem).le.trans hj
        have htime := ht V P (Fintype.card V) A u l N m (fun i => hu i l) (fun i => hm i l)
        have hlen := KEnum.length_effKeysAtList_le P (Fintype.card V) u l N m hu hm
        rw [time_bind, KEnum2.effKeysAtListM_val]
        apply le_trans _ (Nat.mul_le_mul_left _ (hp h hn hj' hk hb hN' hq))
        rw [mul_add (ce+1)]
        apply Nat.add_le_add (htime.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
        apply le_trans (dedupL_time_le ce _)
        rw [← mul_assoc (ce+1), mul_comm (ce+1), mul_assoc]
        have hh := Nat.mul_le_mul_right (N^A.k * qEff d^(A.k*m))
          (Nat.mul_le_mul_right (d.factorial*d) (Nat.mul_le_mul_right (d+2) (Finset.card_le_univ P.S)))
        exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.add_le_add_right (hlen.trans hh) _) _) (by omega))
    rw [List.length_range] at hsum ⊢
    exact wplus h (wplus h (hsum.trans (wmul hj le_rfl)) (plain hj)) (plain (zpow_const_le h 1))
  · apply le_trans ((outKeys_length_le P u j).trans
      (Nat.mul_le_mul_left _ (LOT.card_effKeys_le_tabW P A hA j)))
    bounds h (fail)

private theorem repCost (a b : ℕ) : ∃ t : ℕ, ∀ {Z ce N K Ns mm B j : ℕ}
    {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    (A : PublicTable V d) (u : SuppEnum A)
    (m : MixRepT V d) (x y : Fin (∑ i, (m.comp i).r) → ℚ)
    (cs : List (CutQ (∑ i, (m.comp i).r))) (η : ℚ),
    2 ≤ Z → Fintype.card V ≤ Z^a → tabW d K Ns mm B ≤ Z ^ a →
    (N+2) ^ (2*K+2) ≤ Z ^ a → j ≤ Z^a →
    (∀ i j p c ℓ, (u.L i j p c ℓ).length ≤ N) → TabBound A K Ns mm B →
    m.size ≤ Z^a → sizeQ η ≤ Z^a → ⌈η⁻¹⌉₊ ≤ Z^a →
    (∀ i, sizeQ (x i) ≤ Z^a) → (∀ i, sizeQ (y i) ≤ Z^a) →
    (∀ w ∈ cs, Sized (Z^(b+1)) w) →
    (outRepM (Fintype.card V) ce P u m x y cs j η).time ≤ (ce+1)*Z^t := by
  obtain ⟨t₁,b₁,h₁⟩ := keysCost (d:=d) a
  obtain ⟨t₂,h₂⟩ := outCost (d:=d) a b
  obtain ⟨t₃,h₃⟩ := blkUnitCost a b
  apply Exists.intro
  intro Z ce N K Ns mm B j V _ _ P A u m x y cs η h hn hw hN hj hu hA hm he hi hx hy hc
  obtain ⟨ht,hl⟩ := h₁ (ce:=ce) P A u h hn hw hN hj hu hA
  have hbu := h₃ cs h hj (Nat.zero_le _) hc
  have hbv := h₃ cs h hj hj hc
  simp only [outRepM, time_bind, time_pure, mapL_val, val_pure, List.map_id_fun', id_eq]
  apply wplus h
  · apply plain
    apply le_trans (mapL_time_le_mem _ (c:=0) (List.range j) (by intros; exact le_rfl))
    rw [List.length_range]
    bounds h (fail)
  apply wplus h ht
  apply wplus h
  · simp only [flatMapL_val, val_bind, KEnum2.effKeysAtListM_val, dedupL_val]
    refine le_trans (mapL_time_le_mem _ (c:=(ce+1)*Z^t₂) (outKeys P u j) ?_) ?_
    · intro κ hκ
      have hk := (LOT.mem_effKeys.mp (mem_outKeys_effKeys P u j hκ)).1.le.trans hj
      simpa only [time_bind, time_pure, add_zero] using h₂ (ce:=ce) m x y cs η κ h hm hj hk he hi hx hy hc
    exact wplus h (wmul hl (wplus h le_rfl (plain (zpow_const_le h 1)))) (plain (zpow_const_le h 1))
  bounds h (fail)

private theorem mainCost (Hcv : U_citNM_val) (Hct : U_citNM_time)
    (kθ kp kc : ℕ) : ∃ t : ℕ, ∀ {Z ce L N K Ns mm B : ℕ} {V : Type} [Fintype V] [DecidableEq V]
      (P : DirectedProblem V d) (A : PublicTable V d) (u : SuppEnum A)
      (law : ℕ → Option V → V → Letter d → List V → TimeM ℚ) (m : MixRepT V d)
      (j : ℕ) (η : ℚ), 2 ≤ Z → Fintype.card V ≤ Z^1 → tabW d K Ns mm B ≤ Z^1 →
      (N+2) ^ (2*K+2) ≤ Z^1 → L ≤ Z^1 → j ≤ Z^1 → sizeQ η ≤ Z^1 →
      ⌈η⁻¹⌉₊ ≤ Z^1 → m.size ≤ Z^1 → CITNM.LawHonest A (fun i _ => law i.val) L →
      (∀ i j p c ℓ, (u.L i j p c ℓ).length ≤ N) → TabBound A K Ns mm B →
      (compressQSM ⟨kθ,kp,kc⟩ (Fintype.card V) ce P A u law j m η).time ≤ (ce+1)*Z^t := by
  obtain ⟨c,hc⟩ := c0Cost 1
  obtain ⟨b,hb⟩ : ∃ b : ℕ, ∀ {Z n : ℕ} (η : ℚ), 2 ≤ Z → n ≤ Z^1 →
      (c0M η).val ≤ Z^2 → sizeQ (tauMixM η n).val ≤ Z^b := by
    apply Exists.intro
    intro Z n η h hn hi
    unfold tauMixM
    price h (fail)
  obtain ⟨m₁,m₂,hmix⟩ := mixCost (d:=d) (1+b)
  let a := m₂+20
  obtain ⟨r₁,hroot⟩ := rootCost a
  obtain ⟨w,hw⟩ := scanCost 1 1
  obtain ⟨t₁,b₁,h₁⟩ := cutsCost (d:=d) Hcv Hct kθ kp kc a
  obtain ⟨t₂,h₂⟩ := repCost (d:=d) a b₁
  apply Exists.intro
  intro Z ce L N K Ns mm B V _ _ P A u law m j η h hn htab hN hL hj he hi hm hl hu hA
  have hlen := m.len_le_size.trans hm
  obtain ⟨ht,hpos,hval⟩ := hc η h he hi
  have hτ := hb η h hlen hval
  obtain ⟨hmT,hmV⟩ := hmix m _ h (enlarge h hm (Nat.le_add_right _ _))
    (enlarge h hτ (Nat.le_add_left _ _))
  let uv := (mixUVM m (tauMixM η m.len).val).val
  have hx (i) : sizeQ (uv.1 i) ≤ Z^a := enlarge h ((Nat.le_add_right _ _).trans (hmV i)) (Nat.le_add_right _ _)
  have hy (i) : sizeQ (uv.2 i) ≤ Z^a := enlarge h ((Nat.le_add_left _ _).trans (hmV i)) (Nat.le_add_right _ _)
  have ha := zpow_mono (show 1 ≤ Z by omega) (show 1 ≤ a by unfold a; omega)
  have hcard := hn.trans ha
  have hr := (hw _ h hlen (fun i => (m.width_le_size i).trans hm)).2
  have hrv := hroot η uv.1 uv.2 h (he.trans ha) (hi.trans ha) (enlarge h hr (by unfold a; omega)) hx hy
  have hX : (bigXM (Fintype.card V) j η).val ≤ Z^a := by
    simp only [bigXM,val_bind,mulN,addN,val_charge]
    exact enlarge h (zpow_mul_le (zpow_mul_le (zpow_const_le h 4)
      (zpow_add_le' h (zpow_add_le' h hn hj) (zpow_const_le h 2))) hval) (by unfold a; omega)
  have hX0 : 0 < (bigXM (Fintype.card V) j η).val := by
    simp only [bigXM,val_bind,mulN,addN,val_charge]
    positivity
  obtain ⟨htc,hsz⟩ := h₁ (ce:=ce) P A u law m uv.1 (j-1) h hcard (htab.trans ha)
    (hN.trans ha) (hL.trans ha) ((Nat.sub_le _ _).trans (hj.trans ha)) hX hX0 (hm.trans ha) hx hl hu hA
  have htout := h₂ (ce:=ce) P A u m uv.1 uv.2 _ η h hcard (htab.trans ha) (hN.trans ha) (hj.trans ha)
    hu hA (hm.trans ha) (he.trans ha) (hi.trans ha) hx hy hsz
  simp only [compressQSM,time_bind',apply_ite TimeM.time,time_pure,add_zero]
  apply wplus h
  · unfold tauMixM
    price h (fail)
  apply wplus h (plain hmT)
  apply wplus h
  · price h (fail)
  apply wchoice h (plain hrv)
  apply wplus h
  · unfold bigXM
    price h (fail)
  apply wplus h
  · price h (fail)
  exact wplus h htc htout


end CT

variable {d : ℕ}

/-- RUN-M T7 (MSARunNodes.lean:313). -/
theorem compressQSM_time_proof (Hcv : U_citNM_val) (Hct : U_citNM_time) (kθ kp kc : ℕ) :
    ∃ C : ℕ, ∀ (ceK cL N K Ns mm B : ℕ) (V : Type) [Fintype V] [DecidableEq V]
      (P : DirectedProblem V d) (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗)
      (lawT : ℕ → Option V → V → Letter d → List V → TimeM ℚ) (t : ℕ) (m : MixRepT V d) (η : ℚ),
      0 < η →
      (∀ (i : Fin 𝔗.k) j q c ℓ T, (lawT i.val q c ℓ T).val = 𝔗.law i j q c ℓ T ∧
        (lawT i.val q c ℓ T).time ≤ cL) →
      (∀ i j q c ℓ, (sE.L i j q c ℓ).length ≤ N) → TabBound 𝔗 K Ns mm B →
      (compressQSM ⟨kθ, kp, kc⟩ (Fintype.card V) ceK P 𝔗 sE lawT t m η).time ≤
        (ceK + 1) * (Fintype.card V + tabW d K Ns mm B + (N + 2) ^ (2 * K + 2) + m.size + t +
          sizeQ η + ⌈η⁻¹⌉₊ + cL + 2) ^ C := by
  obtain ⟨t,ht⟩ := CT.mainCost (d:=d) Hcv Hct kθ kp kc
  refine ⟨t,?_⟩
  intro ce cL N K Ns mm B V _ _ P A u law j m η _ hl hu hA
  refine ht P A u law m j η ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hl hu hA <;> try simp only [pow_one]
  all_goals omega

end CritFPTAS.MSARun
