import CritFPTAS.CITNM_cx_bounds

/-! CN-M2, parameters of the actual calls at CITNMDefs.lean:504–551.
The size bounds on rational inputs and the value bounds on sample counts are separate. -/

set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false

namespace CritFPTAS.CITNM.cx

open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM CriticalCounting.Walks.Cost
open CriticalCounting.Walks.Solve (readM)
open CritFPTAS.EngA CritFPTAS.KLA CritFPTAS.KEnum CritFPTAS.CITN

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

variable {S a b x y : ℕ}

theorem Bd.left (h : Bd S (x + y) a) : Bd S x a := h.sub (Nat.le_add_right _ _)
theorem Bd.right (h : Bd S (x + y) a) : Bd S y a := h.sub (Nat.le_add_left _ _)

/-- A common scale for the fields of mkPar (CITNDefs.lean:409). -/
structure ParBd (S : ℕ) (q : Par) (e : ℕ) : Prop where
  th : Bd S (sizeQ q.θ) e
  j : Bd S q.J e
  bs : Bd S (sizeQ q.B) e
  bv : Bd S ⌈q.B⌉₊ e
  bp : 0 ≤ q.B
  dl : Bd S (sizeQ q.δ) e
  rh : Bd S (sizeQ q.ρ) e
  zg : Bd S (sizeQ q.ζG) e
  z : Bd S (sizeQ q.ζ) e
  mc : Bd S q.Mc e
  hh : Bd S (sizeQ q.hh) e

theorem Bc_ceil (p : Prec) (X : ℕ) (hX : 1 ≤ X) :
    ⌈Bc p X⌉₊ ≤ (2 * X) ^ ((p.kθ + 1) * (4 * p.kp + p.kθ + 9)) := by
  have hθ : thQ p ≤ 1 := by
    unfold thQ
    rw [div_le_one (by positivity)]
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  have h2 : (2 : ℕ) ^ Jc p X ≤ (2 * X) ^ ((p.kθ + 1) * (4 * p.kp + p.kθ + 9)) := by
    unfold Jc
    rw [mul_comm, pow_mul]
    apply Nat.pow_le_pow_left
    rw [pow_succ]
    have := Nat.pow_log_le_self 2 (by omega : X ≠ 0)
    omega
  refine Nat.ceil_le.2 (le_trans (b := (2 : ℚ) ^ Jc p X) ?_ (by exact_mod_cast h2))
  unfold Bc
  exact pow_le_pow_left₀ (by unfold thQ; positivity) (by linarith) _

theorem par_bound (kθ kp : ℕ) : ∃ e : ℕ, ∀ (kc n h : ℕ) (η : ℚ) {S : ℕ}, 2 ≤ S →
    n + h + sizeQ η + ⌈η⁻¹⌉₊ + 2 ≤ S → ParBd S (mkPar ⟨kθ,kp,kc⟩ n h η) e := by
  apply Exists.intro
  intro kc n h η S hS hbase
  let p : Prec := ⟨kθ,kp,kc⟩
  let X := Xb n h η
  have hX : 1 ≤ X := Nat.one_le_iff_ne_zero.mpr (Xb_ne_zero n h η)
  have lift {x e : ℕ} (hx : x ≤ (n + h + sizeQ η + ⌈η⁻¹⌉₊ + 2) ^ e) : Bd S x e :=
    ⟨hS, hx.trans (Nat.pow_le_pow_left hbase _)⟩
  have hx := lift (Xb_cap10 n h η)
  have hh := base hS (show h ≤ S by omega)
  have hj := lift (Jc_cap kθ kp kc n h η)
  have ht := lift (thQ_caps kθ kp kc n h η).1
  have hb := (lift (thQ_caps kθ kp kc n h η).2).qpow hj
  have hv := ((hx.times 2).pow ((kθ + 1) * (4 * kp + kθ + 9))).sub (Bc_ceil p X hX)
  have hd := (oneQ hS).qdiv (hx.cast.qpow (num hS (2 * kp + 4)))
  have hr0 := hx.cast.qpow (num hS (kθ + kp + 2))
  have hr := (oneQ hS).qdiv ((num hS (sizeQ 6)).qmul hr0)
  have hg := (hd.qpow (num hS 2)).qdiv ((num hS (sizeQ 24)).qmul hr0)
  have hz := (oneQ hS).qdiv hx.cast
  have hm := (((((hh.plus 1).times 8).mul ((hx.times 2).pow
    (((kθ + 1) * (4 * kp + kθ + 9)) * 5))).mul (hx.pow ((2 * kp + 4) * 2))).pow 2).plus 1
  have hmc := hm.sub (CITN.N.citN_size_Mcen_le p X h hX)
  have bundle := (((ht.add hj).add (hb.add hv)).add ((hd.add hr).add (hg.add hz))).add
    (hmc.add (hh.cast.qadd (oneQ hS)))
  exact ⟨bundle.left.left.left.left, bundle.left.left.left.right, bundle.left.left.right.left,
    bundle.left.left.right.right, by change 0 ≤ Bc p X; unfold Bc thQ; positivity,
    bundle.left.right.left.left, bundle.left.right.left.right, bundle.left.right.right.left,
    bundle.left.right.right.right, bundle.right.left, bundle.right.right⟩

theorem card_bound {V : Type} [Fintype V] [DecidableEq V] (hv : Bd S (Fintype.card V) a) :
    Bd S (Fintype.card (WSt V)) (a + 1 + 1 + a + 1 + 1) := by
  rw [CITN.N.citN_size_card_WSt]
  exact ((hv.plus 1).mul hv).plus 1

theorem norm_ceil {r : ℚ} {m X e : ℕ} (h : r ≤ (m : ℚ) ^ 2 + 2 * m * (X : ℚ) ^ e + 2) :
    ⌈r⌉₊ ≤ m ^ 2 + 2 * m * X ^ e + 2 := by
  apply Nat.ceil_le.mpr
  push_cast
  exact h

theorem norm_value (kp a : ℕ) : ∃ e : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (kθ kc h : ℕ) (η : ℚ) (j : ℕ) {S : ℕ},
    Bd S (Fintype.card V) 1 → Bd S (Xb (Fintype.card V) h η) 10 →
    ParBd S (mkPar ⟨kθ,kp,kc⟩ (Fintype.card V) h η) a →
    let q := mkPar ⟨kθ,kp,kc⟩ (Fintype.card V) h η
    let wa := (wNormM (cutAtM P (citCutsM P q h).val j).val).val
    0 ≤ wa ∧ Bd S ⌈wa⌉₊ e := by
  apply Exists.intro
  intro V _ _ d P kθ kc h η j S hv hx hq q wa
  constructor
  · unfold wa
    rw [NV.cutAtM_val, NV.wNormM_val]
    exact (CITN.N.cuts_core_wNorm_pos _).le
  · have hm := (card_bound hv).mul hq.mc
    have ht := ((hm.pow 2).add ((hm.times 2).mul (hx.pow (2 * (2 * kp + 4))))).plus 2
    exact ht.sub (norm_ceil (WB.wNormM_cutAtM_le P ⟨kθ,kp,kc⟩ (Fintype.card V) h η j))

theorem ma3_value (p : Prec) (n h : ℕ) (η : ℚ) (nK : ℕ) (wa wb : ℚ)
    (ha : 0 ≤ wa) (hb : 0 ≤ wb) (hp : 0 ≤ (mkPar p n h η).B) :
    let q := mkPar p n h η
    q.MA3 nK wa wb ≤ (4 * nK * ⌈wa⌉₊ * ⌈wb⌉₊ * ⌈q.B⌉₊ ^ 2 * (h + 1) * Xb n h η) ^ 2 + 1 := by
  intro q
  unfold Par.MA3
  refine Nat.add_le_add_right (Nat.ceil_le.2 ?_) _
  rw [show q.ζ = 1 / (Xb n h η : ℚ) from rfl, one_div, div_inv_eq_mul]
  rw [show q.hh = (h : ℚ) + 1 from rfl]
  push_cast
  have hq : 0 ≤ q.B := hp
  gcongr <;> exact Nat.le_ceil _


end CritFPTAS.CITNM.cx
