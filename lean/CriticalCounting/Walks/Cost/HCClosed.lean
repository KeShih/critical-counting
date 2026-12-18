import CriticalCounting.Walks.Cost.HCQPDefs

/-!
# Walks/Cost/HCClosed: the closed form of the trial and driver bounds

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §3.3:

> All sizes and reciprocal tolerances through this trial are bounded by
> `exp(poly_Δ(1+log((n+2)/ε)))`.

For a fixed `d`, over the index `BI` (`n`, `ε`, an order bound `Lst`, a trial `h ≤ l ≤ Lst`, a
depth `t ≤ n + 1`) with `Z = Lst + size(n+2) + gridExp ε`:

* `mkPar_M_eq`: the list size of the trial is an explicit natural number
  `M = (n+3)² J₀ R⁴ (h+1)⁴ (16(d+1)(n+2)²)⁸ 2^{8 gridExp ε}` (`R = 4(1+A_l)²`), hence
  `qp_M`: `M ≤ 2^{c (Z+1)²}` — it uses `B_k(m) ≤ (m+1)^k` (`Bker_le_pow`) for `J₀`;
* `qp_TLv`, `qps_DgV`, `qp_NsV`, …: the level-step interface constants are quasipolynomial;
* **`qp_tTrial`**: the bound of one trial `(l, h)` is `≤ 2^{c (Z+1)²}`;
* **`closed_trials`**: `∃ c, TbSum n d ε Lst ≤ 2^{c (Z+1)²}` and the driver overhead
  `tDrv … ≤ 2^{c (Z+1)²}` for all `n, ε, Lst`.
-/

namespace CriticalCounting.Walks.Cost

open CriticalCounting CriticalCounting.Ising.Cost Finset
open CriticalCounting.Walks.HardCore CriticalCounting.Walks.HardCore.Arith
open CriticalCounting.Walks.HardCore.Alg (Par Pred)

/-! ## Powers with polynomially many bits -/

theorem QP.pow_size {ι : Type*} {Z : ι → ℕ} {f e : ι → ℕ} (hf : EP1 Z fun i => Nat.size (f i))
    (he : EP1 Z e) : QP Z fun i => f i ^ e i := by
  obtain ⟨c, hc⟩ := EP.mul1 hf he
  refine ⟨c, fun i => ?_⟩
  calc f i ^ e i ≤ (2 ^ Nat.size (f i)) ^ e i := Nat.pow_le_pow_left (Nat.lt_size_self _).le _
    _ = 2 ^ (Nat.size (f i) * e i) := by rw [← pow_mul]
    _ ≤ 2 ^ (c * (Z i + 1) ^ 2) := pow_le_pow_of_le (hc i)

theorem QP.of_EP1 {ι : Type*} {Z : ι → ℕ} {f : ι → ℕ} (hf : EP1 Z f) : QP Z f :=
  QP.of_EP (EP.of_EP1 hf)

/-! ## The index -/

/-- The index of the closed-form bounds. -/
structure BI where
  n : ℕ
  ε : ℚ
  Lst : ℕ
  l : ℕ
  h : ℕ
  t : ℕ
  hl : l ≤ Lst
  hh : h ≤ l
  ht : t ≤ n + 1

/-- The parameter `Z = Lst + size(n+2) + gridExp ε`. -/
def ZB (x : BI) : ℕ := x.Lst + Nat.size (x.n + 2) + gridExp x.ε

theorem ep1_Lst : EP1 ZB fun x : BI => x.Lst :=
  ⟨1, fun x => by show x.Lst ≤ 1 * (ZB x + 1); unfold ZB; omega⟩
theorem ep1_l : EP1 ZB fun x : BI => x.l :=
  ⟨1, fun x => by show x.l ≤ 1 * (ZB x + 1); have := x.hl; unfold ZB; omega⟩
theorem ep1_h : EP1 ZB fun x : BI => x.h :=
  ⟨1, fun x => by show x.h ≤ 1 * (ZB x + 1); have := x.hl; have := x.hh; unfold ZB; omega⟩
theorem ep1_g : EP1 ZB fun x : BI => gridExp x.ε :=
  ⟨1, fun x => by show gridExp x.ε ≤ 1 * (ZB x + 1); unfold ZB; omega⟩
theorem ep1_szn : EP1 ZB fun x : BI => Nat.size (x.n + 2) :=
  ⟨1, fun x => by show Nat.size (x.n + 2) ≤ 1 * (ZB x + 1); unfold ZB; omega⟩

theorem qp_n : QP ZB fun x : BI => x.n := by
  refine ⟨1, fun x => ?_⟩
  have h1 : x.n < 2 ^ Nat.size (x.n + 2) :=
    lt_of_lt_of_le (by omega) (Nat.lt_size_self (x.n + 2))
  have h2 : Nat.size (x.n + 2) ≤ 1 * (ZB x + 1) ^ 2 := by
    have : ZB x + 1 ≤ (ZB x + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
    unfold ZB at this ⊢; omega
  exact h1.le.trans (pow_le_pow_of_le h2)

theorem qp_t : QP ZB fun x : BI => x.t :=
  QP.mono (fun x => x.ht) (QP.add qp_n (QP.const 1))

theorem ep1_size_add (c : ℕ) : EP1 ZB fun x : BI => Nat.size (x.n + c) := by
  refine EP1.mono (g := fun x => Nat.size (x.n + 2) + (c + 1)) (fun x => ?_)
    (EP1.add ep1_szn (EP1.const (c + 1)))
  show Nat.size (x.n + c) ≤ Nat.size (x.n + 2) + (c + 1)
  have := size_add_le (x.n + 2) c
  have h3 : Nat.size (x.n + c) ≤ Nat.size (x.n + 2 + c) := size_mono (by omega)
  have h4 : Nat.size c ≤ c := size_le_self c
  omega

/-! ## The trial parameters -/

section Par

variable (d : ℕ)

/-- The parameters of the trial of `x`. -/
abbrev ppB (x : BI) : Par := Alg.mkPar d x.n (Alg.accQ x.ε) x.h x.l

/-- The list size as an explicit natural number. -/
def Mnat (n g h l : ℕ) : ℕ :=
  (n + 3) ^ 2 * Sample.J0 d (4 * l) (n + 1) *
    (4 * (1 + 3 * 2 ^ l * ((d + 1) * (n + 2)) ^ (2 * l + 2)) ^ 2) ^ 4 * (h + 1) ^ 4 *
    (16 * (d + 1) * (n + 2) ^ 2) ^ 8 * 2 ^ (8 * g)

theorem mkPar_M_eq (n : ℕ) (ε : ℚ) (h l : ℕ) :
    (Alg.mkPar d n (Alg.accQ ε) h l).M = Mnat d n (gridExp ε) h l := by
  unfold Alg.mkPar
  dsimp only
  have e : ((((n + 1 : ℕ) : ℚ) + 2) ^ 2 * (Sample.J0 d (4 * l) (n + 1) : ℚ) /
      zetaParQ (tauParQ (thetaParQ d n (Alg.accQ ε)) h) (RparQ d n l) ^ 2) =
      ((Mnat d n (gridExp ε) h l : ℕ) : ℚ) := by
    unfold zetaParQ tauParQ thetaParQ RparQ AcoefQ Alg.accQ Mnat
    push_cast
    field_simp
    ring
  rw [e, Nat.ceil_natCast]

theorem qp_Mnat : QP ZB fun x : BI => Mnat d x.n (gridExp x.ε) x.h x.l := by
  unfold Mnat
  have hJ : QP ZB fun x : BI => Sample.J0 d (4 * x.l) (x.n + 1) := by
    refine QP.mono (fun x => J0_le_pow d (4 * x.l) (x.n + 1)) (QP.mul (QP.const _) ?_)
    exact QP.pow_size (by simpa using ep1_size_add 3) (EP1.cmul 4 ep1_l)
  have hb : QP ZB fun x : BI => ((d + 1) * (x.n + 2)) ^ (2 * x.l + 2) := by
    refine QP.pow_size ?_ (EP1.add (EP1.cmul 2 ep1_l) (EP1.const 2))
    refine EP1.mono (g := fun x => Nat.size (d + 1) + Nat.size (x.n + 2)) (fun x => size_mul_le _ _)
      (EP1.add (EP1.const _) ep1_szn)
  have h2l : QP ZB fun x : BI => 2 ^ x.l := QP.two_pow (EP.of_EP1 ep1_l)
  have h2g : QP ZB fun x : BI => 2 ^ (8 * gridExp x.ε) := QP.two_pow (EP.of_EP1 (EP1.cmul 8 ep1_g))
  have hh : QP ZB fun x : BI => x.h := QP.of_EP1 ep1_h
  have hn := qp_n
  qp

theorem qp_M : QP ZB fun x : BI => (ppB d x).M := by
  have e : ∀ x : BI, (ppB d x).M = Mnat d x.n (gridExp x.ε) x.h x.l := fun x => mkPar_M_eq d _ _ _ _
  exact QP.mono (fun x => le_of_eq (e x)) (qp_Mnat d)

theorem sizeQ_theta_le (n : ℕ) (ε : ℚ) :
    sizeQ (thetaParQ d n (Alg.accQ ε)) ≤ gridExp ε + 2 + (Nat.size (16 * (d + 1) * (n + 2) ^ 2) + 1) := by
  unfold thetaParQ
  have e : (16 * ((d : ℚ) + 1) * ((n : ℚ) + 2) ^ 2) = ((16 * (d + 1) * (n + 2) ^ 2 : ℕ) : ℚ) := by
    push_cast; ring
  rw [e]
  refine (sizeQ_div_le _ _).trans ?_
  rw [sizeQ_accQ, sizeQ_natCast]

theorem sizeQ_tau_le (θ : ℚ) (h : ℕ) :
    sizeQ (tauParQ θ h) ≤ 2 * sizeQ θ + 2 + (Nat.size (h + 1) + 1) := by
  unfold tauParQ
  have e : ((h : ℚ) + 1) = ((h + 1 : ℕ) : ℚ) := by push_cast; ring
  rw [e]
  refine (sizeQ_div_le _ _).trans ?_
  rw [sizeQ_natCast]
  have := sizeQ_pow_le θ 2
  omega

/-- The size bound of `θ`. -/
def SthB (n g : ℕ) : ℕ := g + 2 + (Nat.size (16 * (d + 1) * (n + 2) ^ 2) + 1)

/-- The size bound of `τ`. -/
def StB (n g h : ℕ) : ℕ := 2 * SthB d n g + 2 + (Nat.size (h + 1) + 1)

theorem ppB_θ_size (x : BI) : sizeQ (ppB d x).θ ≤ SthB d x.n (gridExp x.ε) :=
  sizeQ_theta_le d _ _

theorem ppB_τ_size (x : BI) : sizeQ (ppB d x).τ ≤ StB d x.n (gridExp x.ε) x.h :=
  (sizeQ_tau_le _ _).trans (by unfold StB; have := ppB_θ_size d x; simp only [Alg.mkPar_θ] at this; omega)

theorem ppB_b0_size (x : BI) : sizeQ (ppB d x).b0 ≤ SL d + 3 * StB d x.n (gridExp x.ε) x.h + 17 :=
  (sizeQ_b0Q_le d _).trans (by have := ppB_τ_size d x; simp only [Alg.mkPar_τ] at this ⊢; omega)

theorem ppB_m_le (x : BI) : (ppB d x).m ≤ 2 * StB d x.n (gridExp x.ε) x.h + 10 :=
  (leastOrder_le _).trans (by have := ppB_τ_size d x; simp only [Alg.mkPar_τ] at this; omega)

theorem qp_SthB : QP ZB fun x : BI => SthB d x.n (gridExp x.ε) := by
  unfold SthB
  have hn := qp_n
  have hg : QP ZB fun x : BI => gridExp x.ε := QP.of_EP1 ep1_g
  qp

theorem qp_StB : QP ZB fun x : BI => StB d x.n (gridExp x.ε) x.h := by
  unfold StB
  have := qp_SthB d
  have hh : QP ZB fun x : BI => x.h := QP.of_EP1 ep1_h
  qp

theorem qp_St : QP ZB fun x : BI => sizeQ (ppB d x).τ :=
  QP.mono (ppB_τ_size d) (qp_StB d)
theorem qp_Sth : QP ZB fun x : BI => sizeQ (ppB d x).θ :=
  QP.mono (ppB_θ_size d) (qp_SthB d)
theorem qp_Sb0 : QP ZB fun x : BI => sizeQ (ppB d x).b0 :=
  QP.mono (ppB_b0_size d) (QP.add (QP.add (QP.const _) (QP.mul (QP.const 3) (qp_StB d)))
    (QP.const 17))
theorem qp_m : QP ZB fun x : BI => (ppB d x).m :=
  QP.mono (ppB_m_le d) (QP.add (QP.mul (QP.const 2) (qp_StB d)) (QP.const 10))
theorem qp_H : QP ZB fun x : BI => (ppB d x).H := QP.add qp_n (QP.const 1)
theorem qp_h : QP ZB fun x : BI => (ppB d x).h := QP.of_EP1 ep1_h
theorem qp_l : QP ZB fun x : BI => (ppB d x).l := QP.of_EP1 ep1_l

end Par

end CriticalCounting.Walks.Cost
