import CriticalCounting.Walks.Cost.HCClosed

/-!
# Walks/Cost/HCClosed2: the closed form of the trial, driver and fallback bounds

Continuation of `HCClosed.lean` (same index `BI`, `Z = Lst + size(n+2) + gridExp ε`):

* `qp_NsV`, `qp_SWV`, `qps_DgV`, **`qp_TLv`** (the level-step interface of `lvlSpec` at the trial
  of `x`), **`qp_tTrial`** (the bound `tTrial` of `trialM_time_le`);
* **`closed_TbSum`**: `∃ c, ∀ n ε Lst, TbSum n d ε Lst ≤ 2^{c (Z+1)²}`;
* **`closed_tDrv`**: the same for the driver bound `tDrv` with all trials charged `TbSum`;
* **`closed_tBrute`**: `∃ c, ∀ n, tBrute n d ≤ 2^{c (n+2)²}` (the fallback is only run when
  `n + 2 ≤ Lst`);
* `closed_tPre0`: the degree guard and the bookkeeping before the driver (without the rounding
  of the input `ε`, which costs `tAccQ (sizeQ ε)`).
-/

namespace CriticalCounting.Walks.Cost

open CriticalCounting CriticalCounting.Ising.Cost Finset
open CriticalCounting.Walks.HardCore CriticalCounting.Walks.HardCore.Arith
open CriticalCounting.Walks.HardCore.Alg (Par Pred)

section Trial

variable (d : ℕ)

theorem qp_NsV : QP ZB fun x : BI => NsV (Fin x.n) d (ppB d x) := by
  unfold NsV
  have := qp_M d
  have := qp_n
  qp

theorem qp_SWV : QP ZB fun x : BI => SWV d (ppB d x) := by
  unfold SWV
  have := qp_M d
  have := qp_H d
  qp

theorem qps_DgV : QPS ZB fun x : BI => DgV (Fin x.n) d (ppB d x) := by
  unfold DgV
  have := qp_NsV d
  have := qp_SWV d
  have := qp_St d
  have := qp_H d
  have := qp_h d
  qp

theorem qp_sample : QP ZB fun x : BI =>
    tSample (Fin x.n) d x.t (ppB d x).l (ppB d x).H (ppB d x).M := by
  have := qp_M d
  have := qp_H d
  have := qp_l d
  have := qp_t
  have := qp_n
  qp

theorem qp_TLv : QP ZB fun x : BI => TLv (Fin x.n) d (ppB d x) := by
  unfold TLv
  refine QP.add (QP.sum_range (qp_H d) ?_) ?_
  · obtain ⟨c, hc⟩ := qp_sample d
    exact ⟨c, fun x t ht => hc ⟨x.n, x.ε, x.Lst, x.l, x.h, t, x.hl, x.hh, ht⟩⟩
  · have := qp_NsV d
    have := qp_SWV d
    have := qps_DgV d
    have := qp_St d
    have := qp_Sth d
    have := qp_Sb0 d
    have := qp_H d
    have := qp_h d
    have := qp_l d
    have := qp_m d
    have := qp_n
    qp

theorem qp_tTrial : QP ZB fun x : BI =>
    tTrial (Fin x.n) d (gridExp x.ε + 2) (Alg.accQ x.ε) x.l x.h := by
  unfold tTrial
  simp only [accQ_accQ, gridExp_accQ, Fintype.card_fin]
  have := qp_TLv d
  have := qp_NsV d
  have := qps_DgV d
  have := qp_Sth d
  have := qp_H d
  have := qp_n
  have hg : QP ZB fun x : BI => gridExp x.ε := QP.of_EP1 ep1_g
  have hh : QP ZB fun x : BI => x.h := QP.of_EP1 ep1_h
  have hl : QP ZB fun x : BI => x.l := QP.of_EP1 ep1_l
  qp

end Trial

/-! ## Closing the sums over the trials -/

/-- The parameter of the final bound. -/
def Z0 (n : ℕ) (ε : ℚ) (Lst : ℕ) : ℕ := Lst + Nat.size (n + 2) + gridExp ε

theorem two_pow_mono_mul {a b z : ℕ} (h : a ≤ 2 ^ (b * (z + 1) ^ 2)) (c : ℕ) :
    a ≤ 2 ^ ((b + c) * (z + 1) ^ 2) :=
  h.trans (pow_le_pow_of_le (Nat.mul_le_mul_right _ (by omega)))

theorem le_two_pow_sq (z : ℕ) : z + 1 ≤ 2 ^ (1 * (z + 1) ^ 2) :=
  (Nat.lt_two_pow_self).le.trans (pow_le_pow_of_le (by nlinarith))

theorem closed_TbSum (d : ℕ) : ∃ c, ∀ n (ε : ℚ) Lst,
    TbSum n d ε Lst ≤ 2 ^ (c * (Z0 n ε Lst + 1) ^ 2) := by
  obtain ⟨c, hc⟩ := qp_tTrial d
  refine ⟨c + 2, fun n ε Lst => ?_⟩
  have hterm : ∀ l ∈ range (Lst + 1), ∀ h ∈ range (l + 1),
      tTrial (Fin n) d (gridExp ε + 2) (Alg.accQ ε) l h ≤ 2 ^ (c * (Z0 n ε Lst + 1) ^ 2) := by
    intro l hl h hh
    have hl' := mem_range.mp hl
    have hh' := mem_range.mp hh
    exact hc ⟨n, ε, Lst, l, h, 0, by omega, by omega, by omega⟩
  have hin : ∀ l ∈ range (Lst + 1), ∑ h ∈ range (l + 1),
      tTrial (Fin n) d (gridExp ε + 2) (Alg.accQ ε) l h ≤
        (Lst + 1) * 2 ^ (c * (Z0 n ε Lst + 1) ^ 2) := by
    intro l hl
    refine (sum_le_card_nsmul _ _ _ (hterm l hl)).trans ?_
    simp only [card_range, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (by have := mem_range.mp hl; omega)
  have hout := (sum_le_card_nsmul _ _ _ hin)
  simp only [card_range, smul_eq_mul] at hout
  unfold TbSum
  refine hout.trans ?_
  have hL : Lst + 1 ≤ 2 ^ (1 * (Z0 n ε Lst + 1) ^ 2) :=
    (show Lst + 1 ≤ Z0 n ε Lst + 1 by unfold Z0; omega).trans (le_two_pow_sq _)
  calc (Lst + 1) * ((Lst + 1) * 2 ^ (c * (Z0 n ε Lst + 1) ^ 2))
      ≤ 2 ^ (1 * (Z0 n ε Lst + 1) ^ 2) * (2 ^ (1 * (Z0 n ε Lst + 1) ^ 2) *
          2 ^ (c * (Z0 n ε Lst + 1) ^ 2)) := Nat.mul_le_mul hL (Nat.mul_le_mul_right _ hL)
    _ = 2 ^ ((c + 2) * (Z0 n ε Lst + 1) ^ 2) := by
        rw [← pow_add, ← pow_add]; ring_nf

/-- The index `(n, ε, Lst)` of the driver bound. -/
structure BI0 where
  n : ℕ
  ε : ℚ
  Lst : ℕ

/-- `Z` on `BI0`. -/
def ZB0 (y : BI0) : ℕ := Z0 y.n y.ε y.Lst

theorem qp0_n : QP ZB0 fun y : BI0 => y.n := by
  obtain ⟨c, hc⟩ := (qp_n : QP ZB fun x : BI => x.n)
  exact ⟨c, fun y => hc ⟨y.n, y.ε, y.Lst, 0, 0, 0, by omega, by omega, by omega⟩⟩

theorem qp0_g : QP ZB0 fun y : BI0 => gridExp y.ε := by
  obtain ⟨c, hc⟩ := QP.of_EP1 (ep1_g : EP1 ZB fun x : BI => gridExp x.ε)
  exact ⟨c, fun y => hc ⟨y.n, y.ε, y.Lst, 0, 0, 0, by omega, by omega, by omega⟩⟩

theorem qp0_TbSum (d : ℕ) : QP ZB0 fun y : BI0 => TbSum y.n d y.ε y.Lst := by
  obtain ⟨c, hc⟩ := closed_TbSum d
  exact ⟨c, fun y => hc y.n y.ε y.Lst⟩

theorem qp0_SthB (d : ℕ) : QP ZB0 fun y : BI0 => SthB d y.n (gridExp y.ε) := by
  obtain ⟨c, hc⟩ := qp_SthB d
  exact ⟨c, fun y => hc ⟨y.n, y.ε, y.Lst, 0, 0, 0, by omega, by omega, by omega⟩⟩

/-- A bound on the order cap. -/
def LcapB (d n : ℕ) (g : ℕ) : ℕ := n + 2 + (SthB d n g + 3)

theorem ordCap_le (d n : ℕ) (ε : ℚ) : Alg.ordCap d n ε ≤ LcapB d n (gridExp ε) := by
  unfold Alg.ordCap LcapB
  have h1 := gridExp_le_sizeQ (thetaParQ d n (Alg.accQ ε))
  have h2 := sizeQ_theta_le d n ε
  unfold SthB
  omega

/-- The driver bound with the trial list length replaced by `(L+1) L`. -/
def tDrvB (d n g L Tb : ℕ) : ℕ :=
  tOrdCap (g + 2) (Nat.size (16 * (d + 1) * (n + 2) ^ 2)) n +
    ((L + 1) * L * (Nat.size L + 1) + 1) + ((L + 1) * L * (Tb + 1) + 1)

theorem tDrv_le (d n : ℕ) (ε : ℚ) (Tb : ℕ) :
    tDrv d n (gridExp ε + 2) (Alg.ordCap d n ε) Tb ≤
      tDrvB d n (gridExp ε) (LcapB d n (gridExp ε)) Tb := by
  unfold tDrv tDrvB
  have hL1 : 1 ≤ Alg.ordCap d n ε := by have := Alg.le_ordCap d n ε; omega
  have hlen := length_trialList_le hL1
  have hlog : Nat.log 2 (Alg.ordCap d n ε) + 1 ≤ Alg.ordCap d n ε + 1 :=
    Nat.add_le_add_right (Nat.log_le_self 2 _) 1
  have hcap := ordCap_le d n ε
  have hlen' : (Alg.trialList (Alg.ordCap d n ε)).length ≤
      (LcapB d n (gridExp ε) + 1) * LcapB d n (gridExp ε) :=
    hlen.trans (Nat.mul_le_mul (by omega) hcap)
  have hs : Nat.size (Alg.ordCap d n ε) ≤ Nat.size (LcapB d n (gridExp ε)) := size_mono hcap
  have e1 := Nat.mul_le_mul hlen' (Nat.add_le_add_right hs 1)
  have e2 := Nat.mul_le_mul_right (Tb + 1) hlen'
  omega

theorem closed_tDrv (d : ℕ) : ∃ c, ∀ n (ε : ℚ) Lst,
    tDrv d n (gridExp ε + 2) (Alg.ordCap d n ε) (TbSum n d ε Lst) ≤
      2 ^ (c * (Z0 n ε Lst + 1) ^ 2) := by
  have h : QP ZB0 fun y : BI0 =>
      tDrvB d y.n (gridExp y.ε) (LcapB d y.n (gridExp y.ε)) (TbSum y.n d y.ε y.Lst) := by
    unfold tDrvB LcapB
    have := qp0_n
    have := qp0_g
    have := qp0_TbSum d
    have := qp0_SthB d
    qp
  obtain ⟨c, hc⟩ := h
  exact ⟨c, fun n ε Lst => (tDrv_le d n ε _).trans (hc ⟨n, ε, Lst⟩)⟩

/-! ## The fallback and the steps before the driver -/

theorem closed_tBrute (d : ℕ) : ∃ c, ∀ n, tBrute n d ≤ 2 ^ (c * (n + 2) ^ 2) := by
  have h : QP (fun n : ℕ => n + 1) fun n => tBrute n d := by
    unfold tBrute cZ SZ cG
    have hn : QP (fun n : ℕ => n + 1) fun n => n :=
      QP.of_EP1 ⟨1, fun n => by show n ≤ 1 * (n + 1 + 1); omega⟩
    have h2 : QP (fun n : ℕ => n + 1) fun n => 2 ^ (n + 1) :=
      QP.two_pow (EP.of_EP1 ⟨1, fun n => by show n + 1 ≤ 1 * (n + 1 + 1); omega⟩)
    qp
  obtain ⟨c, hc⟩ := h
  exact ⟨c, fun n => hc n⟩

/-- The bookkeeping before the driver, without the rounding of `ε`. -/
def tPre0 (n Δ : ℕ) : ℕ :=
  (Nat.size Δ + Nat.size 1 + 1) + (Nat.size 2 + Nat.size (Δ - 1) + 1) +
    (n * (n * (Nat.size n + 2) + n + 1 + (Nat.size n + Nat.size (Δ - 1 + 1) + 1) + 1) + 1)

theorem tPre_eq (n Δ Se : ℕ) : tPre n Δ Se = tPre0 n Δ + tAccQ Se := by
  unfold tPre tPre0; ring

theorem closed_tPre0 (Δ : ℕ) : ∃ c, ∀ n (ε : ℚ) Lst, tPre0 n Δ ≤ 2 ^ (c * (Z0 n ε Lst + 1) ^ 2) := by
  have h : QP ZB0 fun y : BI0 => tPre0 y.n Δ := by
    unfold tPre0
    have := qp0_n
    qp
  obtain ⟨c, hc⟩ := h
  exact ⟨c, fun n ε Lst => hc ⟨n, ε, Lst⟩⟩

end CriticalCounting.Walks.Cost
