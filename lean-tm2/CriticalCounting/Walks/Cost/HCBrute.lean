import CriticalCounting.Walks.Cost.HCPar

/-!
# Walks/Cost/HCBrute: the brute-force fallback in the cost model (`2^n · poly(n)`)

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §1:
`Z_HC(G) = ∑_{I independent} λ^{|I|}`.

The fallback `Alg.bruteHC G d = ∑_{I ⊆ V independent} λ_c(d)^{|I|}` of `Walks/HardCore/Brute.lean`
is not part of the paper's algorithm (see `AlgMain.lean`).  Its mirror evaluates the same number
by the hard-core recursion `Z(S) = Z(S − v) + λ Z(S − N[v])` (`HardCore/Recursion.lean`,
`hcZ_rec`) along a list of vertices:

* `delN G S v = S − N[v]` (computable), `zRec`, **`zRecM`** (`zRecM_val`), `zRec_cast`:
  `((zRec G λ vl S : ℚ) : ℝ) = hcZ G λ S` for `S ⊆ vl`; `zRec_eq_sum`;
* `zRec_size`: every value has size `≤ SZ n λ` (one grid `den(λ)^n` for all values);
* **`zRecM_time_le`**: `time ≤ 2^{|vl|+1} · cZ` with `cZ = 1 + 2 cG + 2 (2U+1)²`,
  `cG = (n+1)²` (a set operation or a neighbourhood scan), `U = SZ + sizeQ λ`;
* **`bruteHCM`** (`= Alg.bruteHC`, `bruteHCM_val`) with `bruteHCM_time_le`
  (`≤ tLam d + 2^{n+1} · cZ`), i.e. `2^n · poly(n)` for fixed `d`.

## Deviations (cost conventions)

* The membership test `v ∈ S`, the erasure `S − v` and `S − N[v]` (a scan of the `n` vertices
  with one adjacency query each) are each charged `cG = (n + 1)²`.
-/

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.Cost

open CriticalCounting CriticalCounting.Ising.Cost TimeM Finset
open CriticalCounting.Walks.HardCore CriticalCounting.Walks.HardCore.Arith

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `S − N[v]`, computably. -/
def delN (S : Finset V) (v : V) : Finset V := S.filter fun u => u ≠ v ∧ ¬ G.Adj v u

theorem delN_eq (S : Finset V) (v : V) : delN G S v = delNbhd G S v := by
  ext u
  simp [delN, delNbhd, SimpleGraph.mem_neighborFinset]

/-- The hard-core recursion along a list of vertices. -/
def zRec (lam : ℚ) : List V → Finset V → ℚ
  | [], _ => 1
  | v :: vl, S => if v ∈ S then zRec lam vl (S.erase v) + lam * zRec lam vl (delN G S v)
    else zRec lam vl S

theorem zRec_cast (lam : ℚ) :
    ∀ (vl : List V) (S : Finset V), S ⊆ vl.toFinset →
      ((zRec G lam vl S : ℚ) : ℝ) = hcZ G (lam : ℝ) S
  | [], S, hS => by
    have : S = ∅ := by simpa using hS
    subst this
    simp [zRec, hcZ_empty]
  | v :: vl, S, hS => by
    unfold zRec
    split_ifs with hv
    · rw [hcZ_rec (lam : ℝ) hv, ← delN_eq]
      push_cast
      rw [zRec_cast lam vl (S.erase v) ?_, zRec_cast lam vl (delN G S v) ?_]
      · intro u hu
        have hu' := mem_filter.mp hu
        have := hS hu'.1
        simp only [List.toFinset_cons, mem_insert] at this
        rcases this with h | h
        · exact absurd h hu'.2.1
        · exact h
      · intro u hu
        have hu' := mem_erase.mp hu
        have := hS hu'.2
        simp only [List.toFinset_cons, mem_insert] at this
        rcases this with h | h
        · exact absurd h hu'.1
        · exact h
    · refine zRec_cast lam vl S fun u hu => ?_
      have := hS hu
      simp only [List.toFinset_cons, mem_insert] at this
      rcases this with h | h
      · subst h; exact absurd hu hv
      · exact h

/-- `zRec` is the hard-core partition function of `G[S]` over `ℚ`. -/
theorem zRec_eq_sum (lam : ℚ) (vl : List V) (S : Finset V) (hS : S ⊆ vl.toFinset) :
    zRec G lam vl S = ∑ I ∈ S.powerset.filter (IsIndep G), lam ^ I.card := by
  have h := zRec_cast G lam vl S hS
  unfold hcZ at h
  exact_mod_cast h

/-- The cost of one graph-set operation. -/
def cG (n : ℕ) : ℕ := (n + 1) ^ 2

/-- **The recursion in the cost model.** -/
def zRecM (lam : ℚ) : List V → Finset V → TimeM ℚ
  | [], _ => pure 1
  | v :: vl, S => do
    let b ← charge (decide (v ∈ S)) (cG (Fintype.card V))
    if b then do
      let S1 ← charge (S.erase v) (cG (Fintype.card V))
      let S2 ← charge (delN G S v) (cG (Fintype.card V))
      let z1 ← zRecM lam vl S1
      let z2 ← zRecM lam vl S2
      let z3 ← mulQ lam z2
      addQ z1 z3
    else zRecM lam vl S

theorem zRecM_val (lam : ℚ) : ∀ (vl : List V) (S : Finset V), (zRecM G lam vl S).val = zRec G lam vl S
  | [], _ => rfl
  | v :: vl, S => by
    unfold zRecM zRec
    simp only [val_bind', val_charge]
    by_cases hv : v ∈ S
    · simp only [hv, decide_true, if_true, val_bind', val_charge, mulQ_v, addQ_v, zRecM_val]
    · simp only [hv, decide_false, Bool.false_eq_true, if_false, zRecM_val]

/-! ## Sizes -/

theorem onGrid_finset_sum {ι : Type} (s : Finset ι) (f : ι → ℚ) {D B : ℕ}
    (h : ∀ i ∈ s, OnGrid D B (f i)) : OnGrid D (s.card * B) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (OnGrid.zero : OnGrid D 0 0)
  | insert a s ha ih =>
    rw [sum_insert ha, card_insert_of_notMem ha]
    have h1 := (h a (mem_insert_self a s)).add (ih fun i hi => h i (mem_insert_of_mem hi))
    exact h1.mono (by rw [Nat.succ_mul]; omega)

/-- The size bound of the values of the recursion (`n = |V|`). -/
def SZ (n : ℕ) (lam : ℚ) : ℕ := gsz (lam.den ^ n) (2 ^ n * (lam.num.natAbs + 1) ^ n)

theorem zRec_size (lam : ℚ) (vl : List V) (S : Finset V) (hS : S ⊆ vl.toFinset) :
    sizeQ (zRec G lam vl S) ≤ SZ (Fintype.card V) lam := by
  rw [zRec_eq_sum G lam vl S hS]
  have hD : 0 < lam.den ^ Fintype.card V := by have := lam.den_pos; positivity
  refine (OnGrid.sizeQ_le hD ?_)
  have hcard : (S.powerset.filter (IsIndep G)).card ≤ 2 ^ Fintype.card V :=
    (card_filter_le _ _).trans (by
      rw [card_powerset]; exact Nat.pow_le_pow_right (by norm_num) (card_le_univ S))
  refine (onGrid_finset_sum _ _ (B := (lam.num.natAbs + 1) ^ Fintype.card V) fun I hI => ?_).mono
    (Nat.mul_le_mul_right _ hcard)
  have hI : I.card ≤ Fintype.card V := card_le_univ I
  have := pow_grid lam I.card
  refine (this.of_dvd (pow_dvd_pow _ hI)).mono (Nat.pow_le_pow_right (by omega) hI)

/-! ## Time -/

/-- The cost of one step of the recursion (besides the recursive calls). -/
def cZ (n : ℕ) (lam : ℚ) : ℕ := 3 * cG n + 2 * (2 * (SZ n lam + sizeQ lam) + 1) ^ 2

theorem cZ_pos (n : ℕ) (lam : ℚ) : 0 < cZ n lam := by unfold cZ cG; positivity

theorem zRecM_time_le' (lam : ℚ) :
    ∀ (vl : List V) (S : Finset V), S ⊆ vl.toFinset →
      (zRecM G lam vl S).time + cZ (Fintype.card V) lam ≤
        2 ^ (vl.length + 1) * cZ (Fintype.card V) lam
  | [], S, _ => by simp [zRecM]; omega
  | v :: vl, S, hS => by
    unfold zRecM
    rw [time_bind', time_charge, val_charge]
    have hsub1 : S.erase v ⊆ vl.toFinset := by
      intro u hu
      have hu' := mem_erase.mp hu
      have := hS hu'.2
      simp only [List.toFinset_cons, mem_insert] at this
      rcases this with h | h
      · exact absurd h hu'.1
      · exact h
    have hsub2 : delN G S v ⊆ vl.toFinset := fun u hu =>
      hsub1 (mem_erase.mpr ⟨(mem_filter.mp hu).2.1, (mem_filter.mp hu).1⟩)
    have hpow : 2 ^ ((v :: vl).length + 1) * cZ (Fintype.card V) lam =
        2 * (2 ^ (vl.length + 1) * cZ (Fintype.card V) lam) := by
      rw [List.length_cons, pow_succ 2 (vl.length + 1)]; ring
    rw [hpow]
    have hc := cZ_pos (Fintype.card V) lam
    have hcz : cZ (Fintype.card V) lam = 3 * cG (Fintype.card V) +
        2 * (2 * (SZ (Fintype.card V) lam + sizeQ lam) + 1) ^ 2 := rfl
    by_cases hv : v ∈ S
    · simp only [hv, decide_true, if_true, time_bind', time_charge, val_charge]
      have h1 := zRecM_time_le' lam vl (S.erase v) hsub1
      have h2 := zRecM_time_le' lam vl (delN G S v) hsub2
      rw [zRecM_val, zRecM_val]
      have s1 := zRec_size G lam vl (S.erase v) hsub1
      have s2 := zRec_size G lam vl (delN G S v) hsub2
      have m1 : (mulQ lam (zRec G lam vl (delN G S v))).time ≤
          (2 * (SZ (Fintype.card V) lam + sizeQ lam) + 1) ^ 2 :=
        mulQ_tle (by omega) (by omega)
      have m2 : (addQ (zRec G lam vl (S.erase v)) (lam * zRec G lam vl (delN G S v))).time ≤
          (2 * (SZ (Fintype.card V) lam + sizeQ lam) + 1) ^ 2 :=
        addQ_tle (by omega) ((sizeQ_mul_le _ _).trans (by omega))
      simp only [mulQ_v]
      omega
    · simp only [hv, decide_false, Bool.false_eq_true, if_false]
      have h1 := zRecM_time_le' lam vl S (fun u hu => by
        have := hS hu
        simp only [List.toFinset_cons, mem_insert] at this
        rcases this with h | h
        · subst h; exact absurd hu hv
        · exact h)
      have : cZ (Fintype.card V) lam ≤ 2 ^ (vl.length + 1) * cZ (Fintype.card V) lam :=
        Nat.le_mul_of_pos_left _ (by positivity)
      omega

theorem zRecM_time_le (lam : ℚ) (vl : List V) (S : Finset V) (hS : S ⊆ vl.toFinset) :
    (zRecM G lam vl S).time ≤ 2 ^ (vl.length + 1) * cZ (Fintype.card V) lam := by
  have := zRecM_time_le' G lam vl S hS; omega

/-! ## The fallback -/

/-- **The fallback `bruteHC` in the cost model** (the vertex list must cover `V`). -/
def bruteHCM (d : ℕ) (vl : List V) : TimeM ℚ := do
  let lam ← lamQM d
  zRecM G lam vl univ

theorem bruteHCM_val (d : ℕ) (vl : List V) (hvl : vl.toFinset = univ) :
    (bruteHCM G d vl).val = Alg.bruteHC G d := by
  unfold bruteHCM Alg.bruteHC Alg.bruteZ
  simp only [val_bind', lamQM_val, zRecM_val]
  exact zRec_eq_sum G _ vl univ (by rw [hvl])

theorem bruteHCM_time_le (d : ℕ) (vl : List V) (hvl : vl.toFinset = univ) :
    (bruteHCM G d vl).time ≤ tLam d + 2 ^ (vl.length + 1) * cZ (Fintype.card V) (lamQ d) := by
  unfold bruteHCM
  rw [time_bind', lamQM_val]
  exact Nat.add_le_add (lamQM_time_le d) (zRecM_time_le G _ vl univ (by rw [hvl]))

end CriticalCounting.Walks.Cost
