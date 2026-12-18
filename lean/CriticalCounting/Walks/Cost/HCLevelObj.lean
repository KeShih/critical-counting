import CriticalCounting.Walks.Cost.HCLevelCheck

/-!
# Walks/Cost/HCLevelObj: time and bit sizes of the objective (3.10) and of the tests

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §3.3:

> … using span coefficients `b` gives sample values `Kb` and squared norm `bᵀKb`. … Accept the
> trial if at every check `2(d+1)τ + 10(d+1)J²(σ + τ) ≤ θ`. (3.11) … In that case one may
> replace (3.11) by `‖Ŷ_t − r_t‖_{2,ν_t} + τ ≤ θ`.

For the auxiliaries `β` read from the solution `βf` of the normal equations (entries of size
`≤ Sβ`), the kernel `Kl` (entries of size `≤ SK`), weights of size `≤ SW`, inputs `x` of size
`≤ Sx`, `b₀` of size `≤ Sb0`, `J = 2m + 1`:

* `betaM`, `uQM`, `eqTailM`, `EQM`: values of size `≤ Sβ + 1`, `≤ Su`, `≤ Su`, `≤ SE`; times;
* `objQM_size` (`≤ Ssig`), `objQM_time_le` (`≤ tObj`);
* `acceptQM_time_le`, `lossM_size`, `lossM_time_le`, `exactAcceptQM_time_le`.
-/

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.Cost

open CriticalCounting CriticalCounting.Ising.Cost TimeM Finset
open CriticalCounting.Walks.HardCore CriticalCounting.Walks.HardCore.Arith
open CriticalCounting.Walks.HardCore.Alg (Par Pred)

variable {d N : ℕ}

theorem ite_val' {α : Type} (c : Prop) [Decidable c] (a b : TimeM α) :
    (if c then a else b).val = if c then a.val else b.val := by
  split_ifs <;> rfl

theorem ite_time' {α : Type} (c : Prop) [Decidable c] (a b : TimeM α) :
    (if c then a else b).time = if c then a.time else b.time := by
  split_ifs <;> rfl

theorem dite_val' {α : Type} (c : Prop) [Decidable c] (a : c → TimeM α) (b : ¬c → TimeM α) :
    (if h : c then a h else b h).val = if h : c then (a h).val else (b h).val := by
  split_ifs <;> rfl

theorem dite_time' {α : Type} (c : Prop) [Decidable c] (a : c → TimeM α) (b : ¬c → TimeM α) :
    (if h : c then a h else b h).time = if h : c then (a h).time else (b h).time := by
  split_ifs <;> rfl

/-! ## Reading `β` and `u_{i,j}` -/

theorem betaM_size (J : ℕ) {βf : Fin ((d + 1) * (J * N)) → ℚ} {Sβ : ℕ}
    (hβ : ∀ v, sizeQ (βf v) ≤ Sβ) (i : Fin (d + 1)) (j : ℕ) (k : Fin N) :
    sizeQ (betaM J βf i j k).val ≤ Sβ + 1 := by
  rw [betaM_val]
  unfold betaF
  split_ifs
  · exact (hβ _).trans (by omega)
  · rw [sizeQ_zero]; omega

theorem betaM_time_le (J : ℕ) {Ncb : ℕ} (hNc : (d + 1) * (J * N) ≤ Ncb)
    (βf : Fin ((d + 1) * (J * N)) → ℚ) (i : Fin (d + 1)) (j : ℕ) (k : Fin N) :
    (betaM J βf i j k).time ≤ ixC Ncb + Ncb := by
  unfold betaM
  have hix := ixC_mono hNc
  split_ifs
  · exact le_trans (tbT (by rw [ixM_time]; exact hix) fun v => readF_le hNc _ _) le_rfl
  · rw [ixM_time]; omega

/-- Size bound of a summand `β K` of `u_{i,j}`. -/
def Suk (Sβ SK : ℕ) : ℕ := Sβ + 1 + SK

/-- Size bound of `u_{i,j}`. -/
def Su (Ns Sb0 Sβ SK : ℕ) : ℕ := Sb0 + sumSz Ns (Suk Sβ SK) + 2

/-- Time bound of the sum in `u_{i,j}`. -/
def tUs (Ns Ncb Sβ SK : ℕ) : ℕ :=
  Ns * ((ixC Ncb + Ncb + (Ns * Ns + (2 * Suk Sβ SK + 1) ^ 2)) +
    (2 * sumSz Ns (Suk Sβ SK) + 1) ^ 2)

/-- Time bound of `u_{i,j}`. -/
def tU (Ns Ncb Sβ SK : ℕ) : ℕ := ixC Ncb + tUs Ns Ncb Sβ SK

theorem uSum_size (J : ℕ) {Ns : ℕ} (hN : N ≤ Ns) (Kl : Fin N → Fin N → ℚ)
    (βf : Fin ((d + 1) * (J * N)) → ℚ) {Sβ SK : ℕ} (hβ : ∀ v, sizeQ (βf v) ≤ Sβ)
    (hK : ∀ k k', sizeQ (Kl k k') ≤ SK) (k : Fin N) (i : Fin (d + 1)) (j : ℕ) :
    sizeQ (sumF fun k' : Fin N => do
      let bb ← betaM J βf i j k'
      let kk ← read2 Kl k k'
      mulQ bb kk).val ≤ sumSz Ns (Suk Sβ SK) := by
  refine sizeQ_sumF_le _ (fun k' => ?_) hN
  simp only [val_bind', read2_val, mulQ_v]
  exact (sizeQ_mul_le _ _).trans (by have := betaM_size J hβ i j k'; have := hK k k'; unfold Suk; omega)

theorem uSum_time (J : ℕ) {Ns Ncb : ℕ} (hN : N ≤ Ns) (hNc : (d + 1) * (J * N) ≤ Ncb)
    (Kl : Fin N → Fin N → ℚ) (βf : Fin ((d + 1) * (J * N)) → ℚ) {Sβ SK : ℕ}
    (hβ : ∀ v, sizeQ (βf v) ≤ Sβ) (hK : ∀ k k', sizeQ (Kl k k') ≤ SK) (k : Fin N)
    (i : Fin (d + 1)) (j : ℕ) :
    (sumF fun k' : Fin N => do
      let bb ← betaM J βf i j k'
      let kk ← read2 Kl k k'
      mulQ bb kk).time ≤ tUs Ns Ncb Sβ SK := by
  unfold tUs
  refine sumF_time_sz _ hN (fun k' => ?_) (fun k' => ?_)
  · refine tb (fun bb : ℚ => sizeQ bb ≤ Sβ + 1) (betaM_time_le J hNc βf i j k')
      (betaM_size J hβ i j k') fun bb hbb => ?_
    refine tb (fun kk : ℚ => sizeQ kk ≤ SK) (read2_le hN _ _ _) (hK _ _) fun kk hkk => ?_
    exact mulQ_tle (by unfold Suk; omega) (by unfold Suk; omega)
  · simp only [val_bind', read2_val, mulQ_v]
    exact (sizeQ_mul_le _ _).trans (by have := betaM_size J hβ i j k'; have := hK k k'; unfold Suk; omega)

theorem uQM_size (J : ℕ) {Ns : ℕ} (hN : N ≤ Ns) {b0 : ℚ} {Sb0 : ℕ} (hb0 : sizeQ b0 ≤ Sb0)
    (Kl : Fin N → Fin N → ℚ) (βf : Fin ((d + 1) * (J * N)) → ℚ) {Sβ SK : ℕ}
    (hβ : ∀ v, sizeQ (βf v) ≤ Sβ) (hK : ∀ k k', sizeQ (Kl k k') ≤ SK) (k : Fin N)
    (i : Fin (d + 1)) (j : ℕ) :
    sizeQ (uQM J b0 Kl βf k i j).val ≤ Su Ns Sb0 Sβ SK := by
  unfold uQM
  rw [val_bind']
  generalize (ixM ((d + 1) * (J * N)) (decide (j = 0), decide ((i : ℕ) = 0), decide (j = J),
    decide (i = Fin.last d))).val = c
  simp only [ite_val', pure_v]
  have h1 := uSum_size J hN Kl βf hβ hK k i 0
  have h2 := uSum_size J hN Kl βf hβ hK k i j
  unfold Su
  split_ifs
  all_goals first | omega | (simp only [sizeQ_zero, sizeQ_one]; omega)

theorem uQM_time_le (J : ℕ) {Ns Ncb : ℕ} (hN : N ≤ Ns) (hNc : (d + 1) * (J * N) ≤ Ncb)
    (b0 : ℚ) (Kl : Fin N → Fin N → ℚ) (βf : Fin ((d + 1) * (J * N)) → ℚ) {Sβ SK : ℕ}
    (hβ : ∀ v, sizeQ (βf v) ≤ Sβ) (hK : ∀ k k', sizeQ (Kl k k') ≤ SK) (k : Fin N)
    (i : Fin (d + 1)) (j : ℕ) :
    (uQM J b0 Kl βf k i j).time ≤ tU Ns Ncb Sβ SK := by
  unfold uQM tU
  refine tbT (by rw [ixM_time]; exact ixC_mono hNc) fun c => ?_
  have h1 := uSum_time J hN hNc Kl βf hβ hK k i 0
  have h2 := uSum_time J hN hNc Kl βf hβ hK k i j
  simp only [ite_time', time_pure]
  split_ifs
  · omega
  · exact h1
  · omega
  · exact h2

theorem eqTailM_size (J : ℕ) {Ns : ℕ} (hN : N ≤ Ns) {b0 : ℚ} {Sb0 : ℕ} (hb0 : sizeQ b0 ≤ Sb0)
    (Kl : Fin N → Fin N → ℚ) (βf : Fin ((d + 1) * (J * N)) → ℚ) {Sβ SK : ℕ}
    (hβ : ∀ v, sizeQ (βf v) ≤ Sβ) (hK : ∀ k k', sizeQ (Kl k k') ≤ SK) (k : Fin N)
    (i : Fin (d + 1)) (c : Bool × Bool) :
    sizeQ (eqTailM J b0 Kl βf k i c).val ≤ Su Ns Sb0 Sβ SK := by
  unfold eqTailM
  have h2 : 2 ≤ Su Ns Sb0 Sβ SK := by unfold Su; omega
  simp only [ite_val', dite_val', pure_v]
  split_ifs
  · exact uQM_size J hN hb0 Kl βf hβ hK k _ 0
  all_goals (simp only [sizeQ_zero, sizeQ_one]; omega)

theorem eqTailM_time_le (J : ℕ) {Ns Ncb : ℕ} (hN : N ≤ Ns) (hNc : (d + 1) * (J * N) ≤ Ncb)
    (b0 : ℚ) (Kl : Fin N → Fin N → ℚ) (βf : Fin ((d + 1) * (J * N)) → ℚ) {Sβ SK : ℕ}
    (hβ : ∀ v, sizeQ (βf v) ≤ Sβ) (hK : ∀ k k', sizeQ (Kl k k') ≤ SK) (k : Fin N)
    (i : Fin (d + 1)) (c : Bool × Bool) :
    (eqTailM J b0 Kl βf k i c).time ≤ tU Ns Ncb Sβ SK := by
  unfold eqTailM
  simp only [ite_time', dite_time', time_pure]
  split_ifs
  · exact uQM_time_le J hN hNc b0 Kl βf hβ hK k _ 0
  all_goals omega

/-- Size bound of `E_{i,j}`. -/
def SE (Ns Sb0 Sβ SK Sx J : ℕ) : ℕ :=
  2 * (2 * (Su Ns Sb0 Sβ SK + (Sfrac Sx J + Su Ns Sb0 Sβ SK)) + 1 + Su Ns Sb0 Sβ SK) + 1

/-- Time bound of `E_{i,j}`. -/
def tEQ (Ns Ncb Sb0 Sβ SK Sx J : ℕ) : ℕ :=
  3 * tU Ns Ncb Sβ SK + ixC Ncb + 5 * (2 * SE Ns Sb0 Sβ SK Sx J + 1) ^ 2

theorem EQM_size (J : ℕ) {Ns : ℕ} (hN : N ≤ Ns) {b0 : ℚ} {Sb0 : ℕ} (hb0 : sizeQ b0 ≤ Sb0)
    (Kl : Fin N → Fin N → ℚ) (βf : Fin ((d + 1) * (J * N)) → ℚ) {Sβ SK Sx : ℕ}
    (hβ : ∀ v, sizeQ (βf v) ≤ Sβ) (hK : ∀ k k', sizeQ (Kl k k') ≤ SK) {xi : ℚ}
    (hx : sizeQ xi ≤ Sx) (k : Fin N) (i : Fin (d + 1)) {j : ℕ} (hj : j + 1 ≤ J) :
    sizeQ (EQM J b0 Kl βf xi k i j).val ≤ SE Ns Sb0 Sβ SK Sx J := by
  unfold EQM
  simp only [val_bind', castQ_v, divQ_v, mulQ_v, subQ_v, ixM_val]
  have hu := uQM_size J hN hb0 Kl βf hβ hK k i
  have he := eqTailM_size J hN hb0 Kl βf hβ hK k i
  have key : ∀ u0 u1 e : ℚ, sizeQ u0 ≤ Su Ns Sb0 Sβ SK → sizeQ u1 ≤ Su Ns Sb0 Sβ SK →
      sizeQ e ≤ Su Ns Sb0 Sβ SK →
      sizeQ (u0 - xi / ((j + 1 : ℕ) : ℚ) * u1 - e) ≤ SE Ns Sb0 Sβ SK Sx J := by
    intro u0 u1 e h0 h1 h2
    have a1 := sizeQ_div_le xi ((j + 1 : ℕ) : ℚ)
    rw [sizeQ_natCast] at a1
    have a2 := sizeQ_mul_le (xi / ((j + 1 : ℕ) : ℚ)) u1
    have a3 := sizeQ_sub_le u0 (xi / ((j + 1 : ℕ) : ℚ) * u1)
    have a4 := sizeQ_sub_le (u0 - xi / ((j + 1 : ℕ) : ℚ) * u1) e
    have := size_succ_le hj
    unfold SE Sfrac; omega
  exact key _ _ _ (hu j) (hu (j + 1)) (he _)

theorem EQM_time_le (J : ℕ) {Ns Ncb : ℕ} (hN : N ≤ Ns) (hNc : (d + 1) * (J * N) ≤ Ncb)
    {b0 : ℚ} {Sb0 : ℕ} (hb0 : sizeQ b0 ≤ Sb0) (Kl : Fin N → Fin N → ℚ)
    (βf : Fin ((d + 1) * (J * N)) → ℚ) {Sβ SK Sx : ℕ} (hβ : ∀ v, sizeQ (βf v) ≤ Sβ)
    (hK : ∀ k k', sizeQ (Kl k k') ≤ SK) {xi : ℚ} (hx : sizeQ xi ≤ Sx) (k : Fin N)
    (i : Fin (d + 1)) {j : ℕ} (hj : j + 1 ≤ J) :
    (EQM J b0 Kl βf xi k i j).time ≤ tEQ Ns Ncb Sb0 Sβ SK Sx J := by
  unfold EQM
  set U := SE Ns Sb0 Sβ SK Sx J with hU
  set S := Su Ns Sb0 Sβ SK with hS
  have hSU : 2 * (S + (Sfrac Sx J + S)) + 1 + S ≤ U := by rw [hU, hS]; unfold SE; omega
  have hjs := size_succ_le hj
  have hu := uQM_size J hN hb0 Kl βf hβ hK k i
  have hut := uQM_time_le J hN hNc b0 Kl βf hβ hK k i
  refine le_trans (b := tU Ns Ncb Sβ SK + (tU Ns Ncb Sβ SK + ((2 * U + 1) ^ 2 + ((2 * U + 1) ^ 2 +
    ((2 * U + 1) ^ 2 + ((2 * U + 1) ^ 2 + (ixC Ncb + (tU Ns Ncb Sβ SK +
    (2 * U + 1) ^ 2)))))))) ?_ (by unfold tEQ; rw [← hU]; omega)
  refine tb (fun u : ℚ => sizeQ u ≤ S) (hut j) (hu j) fun u0 hu0 => ?_
  refine tb (fun u : ℚ => sizeQ u ≤ S) (hut (j + 1)) (hu (j + 1)) fun u1 hu1 => ?_
  refine tb (fun jq : ℚ => sizeQ jq ≤ Nat.size J + 1) (castQ_tle (U := U) (by unfold Sfrac at hSU; omega))
    (by show sizeQ ((j + 1 : ℕ) : ℚ) ≤ _; rw [sizeQ_natCast]; omega) fun jq hjq => ?_
  refine tb (fun a : ℚ => sizeQ a ≤ Sfrac Sx J) (divQ_tle (by unfold Sfrac at hSU; omega)
    (by unfold Sfrac at hSU; omega)) ((sizeQ_div_le _ _).trans (by unfold Sfrac; omega))
    fun a ha => ?_
  refine tb (fun b : ℚ => sizeQ b ≤ Sfrac Sx J + S) (mulQ_tle (by omega) (by omega))
    ((sizeQ_mul_le _ _).trans (by omega)) fun b hb => ?_
  refine tb (fun s : ℚ => sizeQ s ≤ 2 * (S + (Sfrac Sx J + S)) + 1) (subQ_tle (by omega)
    (by omega)) ((sizeQ_sub_le _ _).trans (by omega)) fun s hs => ?_
  refine tbT (by rw [ixM_time]; exact ixC_mono hNc) fun c => ?_
  refine tb (fun e : ℚ => sizeQ e ≤ S)
    (eqTailM_time_le J hN hNc b0 Kl βf hβ hK k i c) (eqTailM_size J hN hb0 Kl βf hβ hK k i c)
    fun e he => ?_
  exact subQ_tle (by omega) (by omega)

/-! ## The objective -/

/-- Size bound of the summand `W E²` of the objective. -/
def SAt (SW Ns Sb0 Sβ SK Sx J : ℕ) : ℕ := SW + 2 * SE Ns Sb0 Sβ SK Sx J

/-- Size bound of the first part of the objective. -/
def SA (d Ns J SW Sb0 Sβ SK Sx : ℕ) : ℕ :=
  sumSz (d + 1) (sumSz J (sumSz Ns (SAt SW Ns Sb0 Sβ SK Sx J)))

/-- Size bound of the summand `β β K` of the penalty. -/
def SBt (Sβ SK : ℕ) : ℕ := 2 * (Sβ + 1) + SK

/-- Size bound of the penalty sum. -/
def SB (d Ns J Sβ SK : ℕ) : ℕ := sumSz (d + 1) (sumSz J (sumSz Ns (sumSz Ns (SBt Sβ SK)) + 1))

/-- Size bound of the objective. -/
def Ssig (d Ns J SW Sb0 Sβ SK Sx Sc2 : ℕ) : ℕ :=
  2 * (SA d Ns J SW Sb0 Sβ SK Sx + (Sc2 + SB d Ns J Sβ SK)) + 1

/-- Time bound of one summand `W E²`. -/
def tAt (Ns Ncb d SW Sb0 Sβ SK Sx J : ℕ) : ℕ :=
  Ns + Ns * (d + 1) + tEQ Ns Ncb Sb0 Sβ SK Sx J + 2 * (2 * SAt SW Ns Sb0 Sβ SK Sx J + 1) ^ 2

/-- Time bound of the first part of the objective. -/
def tA (Ns Ncb d SW Sb0 Sβ SK Sx J : ℕ) : ℕ :=
  (d + 1) * (J * (Ns * (tAt Ns Ncb d SW Sb0 Sβ SK Sx J +
    (2 * sumSz Ns (SAt SW Ns Sb0 Sβ SK Sx J) + 1) ^ 2) +
    (2 * sumSz J (sumSz Ns (SAt SW Ns Sb0 Sβ SK Sx J)) + 1) ^ 2) +
    (2 * SA d Ns J SW Sb0 Sβ SK Sx + 1) ^ 2)

/-- Time bound of one summand `β β K`. -/
def tBt (Ns Ncb Sβ SK : ℕ) : ℕ := 2 * (ixC Ncb + Ncb) + Ns * Ns + 2 * (2 * SBt Sβ SK + 1) ^ 2

/-- Time bound of the penalty sum. -/
def tB (Ns Ncb d J Sβ SK : ℕ) : ℕ :=
  (d + 1) * (J * (ixC Ncb + Ns * (Ns * (tBt Ns Ncb Sβ SK + (2 * sumSz Ns (SBt Sβ SK) + 1) ^ 2) +
    (2 * sumSz Ns (sumSz Ns (SBt Sβ SK)) + 1) ^ 2) +
    (2 * sumSz J (sumSz Ns (sumSz Ns (SBt Sβ SK)) + 1) + 1) ^ 2) +
    (2 * SB d Ns J Sβ SK + 1) ^ 2)

/-- Time bound of the objective. -/
def tObj (Ns Ncb d SW Sb0 Sβ SK Sx J Sc2 : ℕ) : ℕ :=
  tA Ns Ncb d SW Sb0 Sβ SK Sx J + tB Ns Ncb d J Sβ SK +
    2 * (2 * Ssig d Ns J SW Sb0 Sβ SK Sx Sc2 + 1) ^ 2

theorem zeroIfM_val_size (c : Bool) {a : TimeM ℚ} {S : ℕ} (h : sizeQ a.val ≤ S) :
    sizeQ (zeroIfM c a).val ≤ S + 1 := by
  unfold zeroIfM
  cases c
  · simp only [Bool.false_eq_true, if_false]; omega
  · simp only [if_true, pure_v, sizeQ_zero]; omega

section Obj

variable (J : ℕ) {Ns Ncb : ℕ} (hN : N ≤ Ns) (hNc : (d + 1) * (J * N) ≤ Ncb) {b0 : ℚ}
  {Sb0 : ℕ} (hb0 : sizeQ b0 ≤ Sb0) (W : Fin N → ℚ) (Kl : Fin N → Fin N → ℚ)
  (x : Fin N → Fin (d + 1) → ℚ) (βf : Fin ((d + 1) * (J * N)) → ℚ) {SW Sβ SK Sx : ℕ}
  (hW : ∀ k, sizeQ (W k) ≤ SW) (hβ : ∀ v, sizeQ (βf v) ≤ Sβ)
  (hK : ∀ k k', sizeQ (Kl k k') ≤ SK) (hx : ∀ k i, sizeQ (x k i) ≤ Sx)
include hN hb0 hW hβ hK hx

/-- One summand `W_k E_{ij}(P_k)²`. -/
abbrev objTermM (i : Fin (d + 1)) (j : ℕ) (k : Fin N) : TimeM ℚ := do
  let w ← readF W k
  let xi ← readR x k i
  let e ← EQM J b0 Kl βf xi k i j
  let e2 ← mulQ e e
  mulQ w e2

theorem objTermM_size (i : Fin (d + 1)) {j : ℕ} (hj : j + 1 ≤ J) (k : Fin N) :
    sizeQ (objTermM J W Kl x βf (b0 := b0) i j k).val ≤ SAt SW Ns Sb0 Sβ SK Sx J := by
  simp only [val_bind', readF, readR_val, val_charge, mulQ_v]
  have key : ∀ w e : ℚ, sizeQ w ≤ SW → sizeQ e ≤ SE Ns Sb0 Sβ SK Sx J →
      sizeQ (w * (e * e)) ≤ SAt SW Ns Sb0 Sβ SK Sx J := by
    intro w e h1 h2
    have := sizeQ_mul_le w (e * e); have := sizeQ_mul_le e e
    unfold SAt; omega
  exact key _ _ (hW k) (EQM_size J hN hb0 Kl βf hβ hK (hx k i) k i hj)

include hNc in
theorem objTermM_time_le (i : Fin (d + 1)) {j : ℕ} (hj : j + 1 ≤ J) (k : Fin N) :
    (objTermM J W Kl x βf (b0 := b0) i j k).time ≤ tAt Ns Ncb d SW Sb0 Sβ SK Sx J := by
  have hU : SW + 2 * SE Ns Sb0 Sβ SK Sx J ≤ SAt SW Ns Sb0 Sβ SK Sx J := le_rfl
  refine le_trans (b := Ns + (Ns * (d + 1) + (tEQ Ns Ncb Sb0 Sβ SK Sx J +
    ((2 * SAt SW Ns Sb0 Sβ SK Sx J + 1) ^ 2 + (2 * SAt SW Ns Sb0 Sβ SK Sx J + 1) ^ 2)))) ?_
    (by unfold tAt; omega)
  refine tb (fun w : ℚ => sizeQ w ≤ SW) (readF_le hN _ _) (hW k) fun w hw => ?_
  refine tb (fun xi : ℚ => sizeQ xi ≤ Sx) (readR_le hN _ _ _) (hx k i) fun xi hxi => ?_
  refine tb (fun e : ℚ => sizeQ e ≤ SE Ns Sb0 Sβ SK Sx J)
    (EQM_time_le J hN hNc hb0 Kl βf hβ hK hxi k i hj)
    (EQM_size J hN hb0 Kl βf hβ hK hxi k i hj) fun e he => ?_
  refine tb (fun e2 : ℚ => sizeQ e2 ≤ 2 * SE Ns Sb0 Sβ SK Sx J) (mulQ_tle (by omega) (by omega))
    ((sizeQ_mul_le _ _).trans (by omega)) fun e2 he2 => ?_
  exact mulQ_tle (by omega) (by omega)

/-- One summand `β_{ijk} β_{ijk'} K_{kk'}` of the penalty. -/
abbrev penTermM (i : Fin (d + 1)) (j : ℕ) (k k' : Fin N) : TimeM ℚ := do
  let b1 ← betaM J βf i j k
  let b2 ← betaM J βf i j k'
  let kk ← read2 Kl k k'
  let bb ← mulQ b1 b2
  mulQ bb kk

theorem penTermM_size (i : Fin (d + 1)) (j : ℕ) (k k' : Fin N) :
    sizeQ (penTermM J Kl βf i j k k').val ≤ SBt Sβ SK := by
  simp only [val_bind', read2_val, mulQ_v]
  have key : ∀ b1 b2 kk : ℚ, sizeQ b1 ≤ Sβ + 1 → sizeQ b2 ≤ Sβ + 1 → sizeQ kk ≤ SK →
      sizeQ (b1 * b2 * kk) ≤ SBt Sβ SK := by
    intro b1 b2 kk h1 h2 h3
    have := sizeQ_mul_le (b1 * b2) kk; have := sizeQ_mul_le b1 b2
    unfold SBt; omega
  exact key _ _ _ (betaM_size J hβ i j k) (betaM_size J hβ i j k') (hK k k')

include hNc in
theorem penTermM_time_le (i : Fin (d + 1)) (j : ℕ) (k k' : Fin N) :
    (penTermM J Kl βf i j k k').time ≤ tBt Ns Ncb Sβ SK := by
  have hU : 2 * (Sβ + 1) + SK ≤ SBt Sβ SK := le_rfl
  refine le_trans (b := (ixC Ncb + Ncb) + ((ixC Ncb + Ncb) + (Ns * Ns +
    ((2 * SBt Sβ SK + 1) ^ 2 + (2 * SBt Sβ SK + 1) ^ 2)))) ?_ (by unfold tBt; omega)
  refine tb (fun b : ℚ => sizeQ b ≤ Sβ + 1) (betaM_time_le J hNc βf i j k)
    (betaM_size J hβ i j k) fun b1 hb1 => ?_
  refine tb (fun b : ℚ => sizeQ b ≤ Sβ + 1) (betaM_time_le J hNc βf i j k')
    (betaM_size J hβ i j k') fun b2 hb2 => ?_
  refine tb (fun kk : ℚ => sizeQ kk ≤ SK) (read2_le hN _ _ _) (hK _ _) fun kk hkk => ?_
  refine tb (fun bb : ℚ => sizeQ bb ≤ 2 * (Sβ + 1)) (mulQ_tle (by omega) (by omega))
    ((sizeQ_mul_le _ _).trans (by omega)) fun bb hbb => ?_
  exact mulQ_tle (by omega) (by omega)

theorem objA_size :
    sizeQ (sumF fun i : Fin (d + 1) => sumL (fun j => sumF fun k : Fin N =>
      objTermM J W Kl x βf (b0 := b0) i j k) (List.range J)).val ≤
      SA d Ns J SW Sb0 Sβ SK Sx := by
  unfold SA
  refine sizeQ_sumF_le _ (fun i => ?_) le_rfl
  refine sizeQ_sumL_le _ _ (fun j hj => ?_) (by simp)
  rw [List.mem_range] at hj
  exact sizeQ_sumF_le _ (fun k => objTermM_size J hN hb0 W Kl x βf hW hβ hK hx i hj k) hN

include hNc in
theorem objA_time_le :
    (sumF fun i : Fin (d + 1) => sumL (fun j => sumF fun k : Fin N =>
      objTermM J W Kl x βf (b0 := b0) i j k) (List.range J)).time ≤
      tA Ns Ncb d SW Sb0 Sβ SK Sx J := by
  unfold tA SA
  refine sumF_time_sz _ le_rfl (fun i => ?_) (fun i => ?_)
  · refine sumL_time_sz _ _ (by simp) (fun j hj => ?_) (fun j hj => ?_)
    · rw [List.mem_range] at hj
      exact sumF_time_sz _ hN (fun k => objTermM_time_le J hN hNc hb0 W Kl x βf hW hβ hK hx i hj k)
        (fun k => objTermM_size J hN hb0 W Kl x βf hW hβ hK hx i hj k)
    · rw [List.mem_range] at hj
      exact sizeQ_sumF_le _ (fun k => objTermM_size J hN hb0 W Kl x βf hW hβ hK hx i hj k) hN
  · refine sizeQ_sumL_le _ _ (fun j hj => ?_) (by simp)
    rw [List.mem_range] at hj
    exact sizeQ_sumF_le _ (fun k => objTermM_size J hN hb0 W Kl x βf hW hβ hK hx i hj k) hN

theorem objB_size :
    sizeQ (sumF fun i : Fin (d + 1) => sumL (fun j => do
      let c ← ixM ((d + 1) * (J * N)) (decide (j = 0 ∧ (i : ℕ) = 0))
      zeroIfM c <| sumF fun k : Fin N => sumF fun k' : Fin N =>
        penTermM J Kl βf i j k k') (List.range J)).val ≤ SB d Ns J Sβ SK := by
  unfold SB
  refine sizeQ_sumF_le _ (fun i => ?_) le_rfl
  refine sizeQ_sumL_le _ _ (fun j hj => ?_) (by simp)
  rw [val_bind']
  exact zeroIfM_val_size _ (sizeQ_sumF_le _ (fun k => sizeQ_sumF_le _
    (fun k' => penTermM_size J hN hb0 W Kl x βf hW hβ hK hx i j k k') hN) hN)

include hNc in
theorem objB_time_le :
    (sumF fun i : Fin (d + 1) => sumL (fun j => do
      let c ← ixM ((d + 1) * (J * N)) (decide (j = 0 ∧ (i : ℕ) = 0))
      zeroIfM c <| sumF fun k : Fin N => sumF fun k' : Fin N =>
        penTermM J Kl βf i j k k') (List.range J)).time ≤ tB Ns Ncb d J Sβ SK := by
  unfold tB SB
  have hp := fun i j k k' => penTermM_size J hN hb0 W Kl x βf hW hβ hK hx i j k k'
  have hpt := fun i j k k' => penTermM_time_le J hN hNc hb0 W Kl x βf hW hβ hK hx i j k k'
  refine sumF_time_sz _ le_rfl (fun i => ?_) (fun i => ?_)
  · refine sumL_time_sz _ _ (by simp) (fun j _ => ?_) (fun j _ => ?_)
    · refine tbT (by rw [ixM_time]; exact ixC_mono hNc) fun c => ?_
      refine (zeroIfM_time_le _ _).trans ?_
      exact sumF_time_sz _ hN (fun k => sumF_time_sz _ hN (fun k' => hpt i j k k')
        (fun k' => hp i j k k')) (fun k => sizeQ_sumF_le _ (fun k' => hp i j k k') hN)
    · rw [val_bind']
      exact zeroIfM_val_size _ (sizeQ_sumF_le _ (fun k => sizeQ_sumF_le _
        (fun k' => hp i j k k') hN) hN)
  · refine sizeQ_sumL_le _ _ (fun j _ => ?_) (by simp)
    rw [val_bind']
    exact zeroIfM_val_size _ (sizeQ_sumF_le _ (fun k => sizeQ_sumF_le _
      (fun k' => hp i j k k') hN) hN)

theorem objQM_size {c2l : ℚ} {Sc2 : ℕ} (hc2 : sizeQ c2l ≤ Sc2) :
    sizeQ (objQM J b0 W Kl x βf c2l).val ≤ Ssig d Ns J SW Sb0 Sβ SK Sx Sc2 := by
  unfold objQM
  simp only [val_bind', mulQ_v, addQ_v]
  have key : ∀ A B : ℚ, sizeQ A ≤ SA d Ns J SW Sb0 Sβ SK Sx → sizeQ B ≤ SB d Ns J Sβ SK →
      sizeQ (A + c2l * B) ≤ Ssig d Ns J SW Sb0 Sβ SK Sx Sc2 := by
    intro A B h1 h2
    have := sizeQ_add_le A (c2l * B); have := sizeQ_mul_le c2l B
    unfold Ssig; omega
  exact key _ _ (objA_size J hN hb0 W Kl x βf hW hβ hK hx)
    (objB_size J hN hb0 W Kl x βf hW hβ hK hx)

include hNc in
theorem objQM_time_le {c2l : ℚ} {Sc2 : ℕ} (hc2 : sizeQ c2l ≤ Sc2) :
    (objQM J b0 W Kl x βf c2l).time ≤ tObj Ns Ncb d SW Sb0 Sβ SK Sx J Sc2 := by
  unfold objQM
  have hU1 : SA d Ns J SW Sb0 Sβ SK Sx + (Sc2 + SB d Ns J Sβ SK) ≤
      Ssig d Ns J SW Sb0 Sβ SK Sx Sc2 := by unfold Ssig; omega
  refine le_trans (b := tA Ns Ncb d SW Sb0 Sβ SK Sx J + (tB Ns Ncb d J Sβ SK +
    ((2 * Ssig d Ns J SW Sb0 Sβ SK Sx Sc2 + 1) ^ 2 + (2 * Ssig d Ns J SW Sb0 Sβ SK Sx Sc2 + 1) ^ 2)))
    ?_ (by unfold tObj; omega)
  refine tb (fun A : ℚ => sizeQ A ≤ SA d Ns J SW Sb0 Sβ SK Sx)
    (objA_time_le J hN hNc hb0 W Kl x βf hW hβ hK hx)
    (objA_size J hN hb0 W Kl x βf hW hβ hK hx) fun A hA => ?_
  refine tb (fun B : ℚ => sizeQ B ≤ SB d Ns J Sβ SK)
    (objB_time_le J hN hNc hb0 W Kl x βf hW hβ hK hx)
    (objB_size J hN hb0 W Kl x βf hW hβ hK hx) fun B hB => ?_
  refine tb (fun pB : ℚ => sizeQ pB ≤ Sc2 + SB d Ns J Sβ SK) (mulQ_tle (by omega) (by omega))
    ((sizeQ_mul_le _ _).trans (by omega)) fun pB hpB => ?_
  exact addQ_tle (by omega) (by omega)

end Obj

/-! ## The tests -/

/-- Size bound of the limit `L = (θ − 2(d+1)τ)/(10(d+1)J²) − τ` of (3.11). -/
def SLim (d m St Sth : ℕ) : ℕ :=
  2 * ((2 * (Sth + (Nat.size (2 * (d + 1)) + 1 + St)) + 1) +
    (Nat.size (10 * (d + 1) * (2 * m + 1) ^ 2) + 1) + St) + 1

/-- Time bound of the test (3.11) (`σ²` of size `≤ Ssg`). -/
def tAcc (d m St Sth Ssg : ℕ) : ℕ :=
  (Nat.size (2 * (d + 1)) + 1) + 4 * (Nat.size (10 * (d + 1) * (2 * m + 1) ^ 2) + 1) ^ 2 +
    (Nat.size (10 * (d + 1) * (2 * m + 1) ^ 2) + 1) + 7 * (2 * (Ssg + 2 * SLim d m St Sth) + 1) ^ 2

theorem acceptQM_time_le (d m : ℕ) {τ θ σsq : ℚ} {St Sth Ssg : ℕ} (hτ : sizeQ τ ≤ St)
    (hθ : sizeQ θ ≤ Sth) (hσ : sizeQ σsq ≤ Ssg) :
    (acceptQM d m τ θ σsq).time ≤ tAcc d m St Sth Ssg := by
  unfold acceptQM
  set U := Ssg + 2 * SLim d m St Sth with hU
  set C := 10 * (d + 1) * (2 * m + 1) ^ 2 with hC
  set A := 2 * (d + 1) with hA
  have hL : 2 * ((2 * (Sth + (Nat.size A + 1 + St)) + 1) + (Nat.size C + 1) + St) + 1 ≤
      SLim d m St Sth := by rw [hA, hC]; unfold SLim; exact le_rfl
  refine le_trans (b := (Nat.size A + 1) + ((2 * U + 1) ^ 2 + ((2 * U + 1) ^ 2 +
    (4 * (Nat.size C + 1) ^ 2 + ((Nat.size C + 1) + ((2 * U + 1) ^ 2 + ((2 * U + 1) ^ 2 +
    ((2 * U + 1) ^ 2 + ((2 * U + 1) ^ 2 + ((2 * U + 1) ^ 2 + 0)))))))))) ?_
    (by unfold tAcc; rw [← hA, ← hC, ← hU]; omega)
  refine tb (fun a : ℚ => sizeQ a ≤ Nat.size A + 1) (le_of_eq rfl)
    (le_of_eq (sizeQ_natCast _)) fun a ha => ?_
  refine tb (fun a : ℚ => sizeQ a ≤ Nat.size A + 1 + St) (mulQ_tle (U := U) (by omega)
    (by omega)) ((sizeQ_mul_le _ _).trans (by omega)) fun aτ haτ => ?_
  refine tb (fun a : ℚ => sizeQ a ≤ 2 * (Sth + (Nat.size A + 1 + St)) + 1)
    (subQ_tle (U := U) (by omega) (by omega)) ((sizeQ_sub_le _ _).trans (by omega))
    fun num hnum => ?_
  refine tb (fun c : ℕ => c = C) le_rfl rfl fun c hc => ?_
  subst hc
  refine tb (fun a : ℚ => sizeQ a ≤ Nat.size C + 1) (le_of_eq rfl)
    (le_of_eq (sizeQ_natCast _)) fun cq hcq => ?_
  refine tb (fun a : ℚ => sizeQ a ≤ 2 * (Sth + (Nat.size A + 1 + St)) + 1 + (Nat.size C + 1))
    (divQ_tle (U := U) (by omega) (by omega)) ((sizeQ_div_le _ _).trans (by omega))
    fun quo hquo => ?_
  refine tb (fun a : ℚ => sizeQ a ≤ SLim d m St Sth) (subQ_tle (U := U) (by omega) (by omega))
    ((sizeQ_sub_le _ _).trans (by omega)) fun L hLs => ?_
  refine tbT (leQ_tle (U := U) (by rw [sizeQ_zero]; omega) (by omega)) fun c1 => ?_
  refine tb (fun a : ℚ => sizeQ a ≤ 2 * SLim d m St Sth) (mulQ_tle (U := U) (by omega)
    (by omega)) ((sizeQ_mul_le _ _).trans (by omega)) fun L2 hL2 => ?_
  refine tbT (leQ_tle (U := U) (by omega) (by omega)) fun c2 => ?_
  exact le_of_eq rfl

/-- Size bound of the squared loss. -/
def SLoss (Ns SW Sp Sr : ℕ) : ℕ := sumSz Ns (SW + 2 * (2 * (Sp + Sr) + 1))

/-- Time bound of the squared loss. -/
def tLoss (Ns SW Sp Sr : ℕ) : ℕ :=
  Ns * ((3 * Ns + 3 * (2 * (SW + 2 * (2 * (Sp + Sr) + 1)) + 1) ^ 2) +
    (2 * SLoss Ns SW Sp Sr + 1) ^ 2)

theorem lossM_size {Ns : ℕ} (hN : N ≤ Ns) (W p r : Fin N → ℚ) {SW Sp Sr : ℕ}
    (hW : ∀ k, sizeQ (W k) ≤ SW) (hp : ∀ k, sizeQ (p k) ≤ Sp) (hr : ∀ k, sizeQ (r k) ≤ Sr) :
    sizeQ (lossM W p r).val ≤ SLoss Ns SW Sp Sr := by
  unfold lossM SLoss
  refine sizeQ_sumF_le _ (fun k => ?_) hN
  simp only [val_bind', readF, val_charge, subQ_v, mulQ_v]
  have := sizeQ_sub_le (p k) (r k)
  have := sizeQ_mul_le (p k - r k) (p k - r k)
  have := sizeQ_mul_le (W k) ((p k - r k) * (p k - r k))
  have := hW k; have := hp k; have := hr k
  omega

theorem lossM_time_le {Ns : ℕ} (hN : N ≤ Ns) (W p r : Fin N → ℚ) {SW Sp Sr : ℕ}
    (hW : ∀ k, sizeQ (W k) ≤ SW) (hp : ∀ k, sizeQ (p k) ≤ Sp) (hr : ∀ k, sizeQ (r k) ≤ Sr) :
    (lossM W p r).time ≤ tLoss Ns SW Sp Sr := by
  unfold lossM tLoss SLoss
  set U := SW + 2 * (2 * (Sp + Sr) + 1) with hU
  refine sumF_time_sz _ hN (fun k => ?_) (fun k => ?_)
  · refine le_trans (b := Ns + (Ns + (Ns + ((2 * U + 1) ^ 2 + ((2 * U + 1) ^ 2 +
      (2 * U + 1) ^ 2))))) ?_ (by omega)
    refine tb (fun w : ℚ => sizeQ w ≤ SW) (readF_le hN _ _) (hW k) fun w hw => ?_
    refine tb (fun a : ℚ => sizeQ a ≤ Sp) (readF_le hN _ _) (hp k) fun a ha => ?_
    refine tb (fun c : ℚ => sizeQ c ≤ Sr) (readF_le hN _ _) (hr k) fun c hc => ?_
    refine tb (fun e : ℚ => sizeQ e ≤ 2 * (Sp + Sr) + 1) (subQ_tle (by omega) (by omega))
      ((sizeQ_sub_le _ _).trans (by omega)) fun e he => ?_
    refine tb (fun e2 : ℚ => sizeQ e2 ≤ 2 * (2 * (Sp + Sr) + 1)) (mulQ_tle (by omega) (by omega))
      ((sizeQ_mul_le _ _).trans (by omega)) fun e2 he2 => ?_
    exact mulQ_tle (by omega) (by omega)
  · simp only [val_bind', readF, val_charge, subQ_v, mulQ_v]
    have := sizeQ_sub_le (p k) (r k)
    have := sizeQ_mul_le (p k - r k) (p k - r k)
    have := sizeQ_mul_le (W k) ((p k - r k) * (p k - r k))
    have := hW k; have := hp k; have := hr k
    omega

/-- Time bound of the exact-sample test. -/
def tExAcc (St Sth Sl : ℕ) : ℕ := 4 * (2 * (Sl + 2 * (2 * (Sth + St) + 1)) + 1) ^ 2

theorem exactAcceptQM_time_le {τ θ loss : ℚ} {St Sth Sl : ℕ} (hτ : sizeQ τ ≤ St)
    (hθ : sizeQ θ ≤ Sth) (hl : sizeQ loss ≤ Sl) :
    (exactAcceptQM τ θ loss).time ≤ tExAcc St Sth Sl := by
  unfold exactAcceptQM tExAcc
  set U := Sl + 2 * (2 * (Sth + St) + 1) with hU
  refine le_trans (b := (2 * U + 1) ^ 2 + ((2 * U + 1) ^ 2 + ((2 * U + 1) ^ 2 +
    ((2 * U + 1) ^ 2 + 0)))) ?_ (by omega)
  refine tbT (leQ_tle (U := U) (by omega) (by omega)) fun c1 => ?_
  refine tb (fun s : ℚ => sizeQ s ≤ 2 * (Sth + St) + 1) (subQ_tle (U := U) (by omega) (by omega))
    ((sizeQ_sub_le _ _).trans (by omega)) fun s hs => ?_
  refine tb (fun s : ℚ => sizeQ s ≤ 2 * (2 * (Sth + St) + 1)) (mulQ_tle (U := U) (by omega)
    (by omega)) ((sizeQ_mul_le _ _).trans (by omega)) fun s2 hs2 => ?_
  refine tbT (leQ_tle (U := U) (by omega) (by omega)) fun c2 => ?_
  exact le_of_eq rfl

end CriticalCounting.Walks.Cost
