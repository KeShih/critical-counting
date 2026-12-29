import FPTASBoth.HardTermRows
import CritFPTAS.MSARunN_zhatRunM_time
import Batteries.Tactic.OpenPrivate

/-! A unary resource bound for a row of the charged contact procedure.
The key price remains explicit. The degree of the bounding polynomial
is independent of the graph, precision, iteration, height and price. -/

open CritFPTAS CritFPTAS.MilestoneAAsm
open CritFPTAS.MSA (MSAConsts BoundsK)
open CritFPTAS.MSARun (contactQEM contactQEM_time runE_bounds algParM_time algParM_val
  locC itR tabsR sEsR)
open CritFPTAS.LOPerc.N (exB_P1)
open CriticalCounting.Ising.Cost
namespace FPTASBoth.HardInput.Store.Terms
open private tableCosts from CritFPTAS.MSARunN_zhatRunM_time

variable {d : ℕ} (K : MSAConsts d)

def charged (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    (n N j t price : ℕ) : TimeM (ObjRepT V d × ObjRepT V d) :=
  let ε := epsN N
  contactQEM K.p n price (locC K.tab) K.hd P.S.card P
    (tabsR K V P n ε) (sEsR K V P n ε) (MSATab.tabLawM K.tp P n (K.c.s d n ε))
    (scalePairL (K.c.R d n ε) (itR K V P n ε j)) t (K.c.etaLT d n ε)

set_option maxHeartbeats 3200000 in
theorem charged_bound (hB : BoundsK MSATab.tabQ K) :
    ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
      (n N j t price : ℕ), n = Fintype.card V → 1 ≤ N → t < n →
      (charged K V P n N j t price).time ≤ (price + 1) * (n + N + 2) ^ C := by
  obtain ⟨A,hA⟩ := algParM_time (d := d) K.c
  obtain ⟨D,hD⟩ := runE_bounds K hB
  obtain ⟨J,hJ⟩ := contactQEM_time u_citNM_val u_citNM_time K.tab K.hd K.p.kθ K.p.kp
  obtain ⟨L,hL⟩ := @u_tabLawM_time d K.tp
  obtain ⟨B,hBlen⟩ := @u_tabEnum_length d K.tp
  obtain ⟨Kt,W,hW⟩ := tableCosts K hB
  obtain ⟨G,hG⟩ := (K.c.poly_R K.hd hB.2.1).le_pow
  obtain ⟨I,hI⟩ := (AlgConsts.poly_ceil (K.c.poly_etaLTInv K.hd hB.2.1)).le_pow
  let X (z : ℕ) := z + 2
  let rows (z : ℕ) := B * (X z ^ W) ^ B
  let table (z : ℕ) := (z + z + X z ^ A + 2) ^ L * (X z ^ W) ^ L
  let base (z : ℕ) :=
    z + X z ^ W + (rows z + 2) ^ (2 * Kt + 2) + X z ^ D * (1 + X z ^ A) +
      X z ^ G + z + z + X z ^ A + X z ^ I + table z + 2
  have hp : exB_P1 (fun z => base z ^ J) := by
    have pv := exB_P1.var
    have pX : exB_P1 X := pv.add (exB_P1.const 2)
    have pr : exB_P1 rows := (exB_P1.const B).mul ((pX.pow W).pow B)
    have pt : exB_P1 table :=
      ((((pv.add pv).add (pX.pow A)).add (exB_P1.const 2)).pow L).mul ((pX.pow W).pow L)
    unfold base
    repeat' (first
      | with_reducible assumption
      | with_reducible apply exB_P1.add
      | with_reducible apply exB_P1.mul
      | with_reducible apply exB_P1.pow
      | with_reducible apply exB_P1.const)
  obtain ⟨C,hC⟩ := hp
  refine ⟨C,?_⟩
  intro V _ _ P n N j t price hn hN ht
  subst n
  let n := Fintype.card V
  let z := n + N
  let ε := epsN N
  let q := K.c.s d n ε
  let R := K.c.R d n ε
  let η := K.c.etaLT d n ε
  let x := itR K V P n ε j
  let y := scalePairL R x
  have hnz : n ≤ z := Nat.le_add_right _ _
  have htz : t ≤ z := ht.le.trans hnz
  obtain ⟨_,hbits⟩ := hA n N hN
  rw [algParM_val] at hbits
  change sizeQ q + sizeQ R + sizeQ (K.c.gamma d n ε) + sizeQ η +
    sizeQ (K.c.etaCT d n ε) ≤ X z ^ A at hbits
  have hq : sizeQ q ≤ X z ^ A := by omega
  have hR : sizeQ R ≤ X z ^ A := by omega
  have hη : sizeQ η ≤ X z ^ A := by omega
  have hinv : ⌈η⁻¹⌉₊ ≤ X z ^ I := by
    change _ ≤ (n + N + 2) ^ I
    exact_mod_cast hI n N hN
  have habs : |R| ≤ ((X z ^ G : ℕ) : ℚ) := by
    rw [abs_of_nonneg (zero_le_one.trans (K.c.one_le_R n K.hd hB.2.1 (epsN_pos hN)))]
    change R ≤ (((n + N + 2) ^ G : ℕ) : ℚ)
    exact_mod_cast hG n N hN
  obtain ⟨hx,hg⟩ := (hD V P N hN).2 j
  have hsize : y.1.size + y.2.size ≤ X z ^ D * (1 + X z ^ A) := by
    refine (Nat.add_le_add (LRep.size_scale_le R x.1) (LRep.size_scale_le R x.2)).trans ?_
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul hx (Nat.add_le_add_left hR 1)
  have hρ : ∀ i, (y.1 i).gauge ≤ ((X z ^ G : ℕ) : ℚ) ∧
      (y.2 i).gauge ≤ ((X z ^ G : ℕ) : ℚ) := by
    intro i
    simp only [y,scalePairL,LRep.scale,MixRepT.gauge_scale]
    exact ⟨(mul_le_of_le_one_right (abs_nonneg R) (hg i).1).trans habs,
      (mul_le_of_le_one_right (abs_nonneg R) (hg i).2.1).trans habs⟩
  obtain ⟨hk,Ns,mm,hwidth,htab⟩ := hW V P N hN
  have hk' (e : ℕ) : (d + 2) ^ (e * MSATab.kOf K.tp n q) ≤ (X z ^ W) ^ e := by
    rw [mul_comm e,pow_mul]
    exact Nat.pow_le_pow_left hk e
  let tabs := tabsR K V P n ε
  let sEs := sEsR K V P n ε
  let law := MSATab.tabLawM K.tp P n q
  have hlaw : ∀ u (i : Fin (tabs u).k) j' p c ℓ T,
      (law i.val p c ℓ T).val = (tabs u).law i j' p c ℓ T ∧
      (law i.val p c ℓ T).time ≤ table z := by
    intro u i j' p c ℓ T
    refine ⟨u_tabLawM_val K.tp V P (fun _ => 0) n q j' i p c ℓ T,?_⟩
    refine (hL V P (fun _ => 0) n q u i p c ℓ T).trans
      (Nat.mul_le_mul (Nat.pow_le_pow_left ?_ L) (hk' L))
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hnz hnz) hq) le_rfl
  have hlen : ∀ u i j' p c ℓ, ((sEs u).L i j' p c ℓ).length ≤ rows z :=
    fun _ i j' p c ℓ =>
      (hBlen V P (fun _ => 0) n q j' i p c ℓ).trans (Nat.mul_le_mul_left B (hk' B))
  refine (hJ K.p.kc price (table z) (rows z) Kt Ns mm Ns V P tabs sEs law n y t η
    (X z ^ G) (K.c.etaLT_pos K.hd hB.2.1 hN) hlaw (fun _ _ => rfl)
    hlen htab hρ).trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left ?_ J).trans (hC z)))
  change tabW d Kt Ns mm Ns ≤ X z ^ W at hwidth
  unfold base
  omega

#print axioms charged_bound
end FPTASBoth.HardInput.Store.Terms
