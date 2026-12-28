import CritFPTAS.CITNM_mkParM_time_1

/-!
# `mkParM` after the `X` segment: five continuation segments (time)

`mkParM` (`CITNMDefs.lean:556`) is `mkXT >>= sufM` up to bind associativity (`mkParM_eq`), with
`sufM` (below) the remaining 49 charged primitives cut into five segments `segA … segE`, each with
an abstract continuation, so every time lemma stays small. Reused: `tb` (`HCLevelCheck.lean:46`),
`powQ_time`, `sizeQ_mul_le`, `sizeQ_div_le`, `sizeQ_add_le`, `sizeQ_pow_le`, `size_ceil_le`,
`clog_le_size`, `size_add_le`, `size_le_self` (`TimeM.lean`), `mkXT` (`CITNM_mkParM_base.lean`).
Negative searches (`grep` in `CritFPTAS`, `CriticalCounting`): no continuation-style segment
lemmas for `mkParM`; `CITNM_mkParM_raw.lean`'s `rawJBD` recomputes `castQ X`, so it is not a
suffix of `mkParM`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.CITNM.MPC

open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM CriticalCounting.Walks.Cost
open CritFPTAS.CITN

/-! ## The segments (the body of `mkParM`, `CITNMDefs.lean:566`–`621`, verbatim) -/

/-- `Xq, θ, J` (`CITNMDefs.lean:566`–`583`). -/
def segA (p : Prec) (X : ℕ) (k : ℚ → ℚ → ℕ → TimeM Par) : TimeM Par := do
  let Xq ← castQ X
  let kq ← castQ p.kθ
  let kq1 ← addQ kq 1
  let θ ← divQ 1 kq1
  let X1 ← addN X 1
  let cl ← clog2 X1
  let lg ← subN cl 1
  let lg1 ← addN lg 1
  let kθ1 ← addN p.kθ 1
  let kp4 ← mulN 4 p.kp
  let e1 ← addN kp4 p.kθ
  let e2 ← addN e1 9
  let j1 ← mulN kθ1 e2
  let J ← mulN j1 lg1
  k Xq θ J

/-- `B, δ` (`CITNMDefs.lean:585`–`591`). -/
def segB (p : Prec) (Xq θ : ℚ) (J : ℕ) (k : ℚ → ℚ → TimeM Par) : TimeM Par := do
  let tb ← addQ 1 θ
  let B ← powQ tb J
  let kp2 ← mulN 2 p.kp
  let ed ← addN kp2 4
  let Xd ← powQ Xq ed
  let δ ← divQ 1 Xd
  k B δ

/-- `ρ, δ², ζ_G, ζ, h+1` (`CITNMDefs.lean:592`–`603`). -/
def segC (p : Prec) (h : ℕ) (Xq δ : ℚ) (k : ℚ → ℚ → ℚ → ℚ → ℚ → TimeM Par) : TimeM Par := do
  let er1 ← addN p.kθ p.kp
  let er ← addN er1 2
  let Xr ← powQ Xq er
  let r6 ← mulQ 6 Xr
  let ρ ← divQ 1 r6
  let δ2 ← mulQ δ δ
  let r24 ← mulQ 24 Xr
  let ζG ← divQ δ2 r24
  let ζ ← divQ 1 Xq
  let hq ← castQ h
  let hq1 ← addQ hq 1
  k ρ δ2 ζG ζ hq1

/-- `M_c` (`CITNMDefs.lean:604`–`613`). -/
def segD (J : ℕ) (B δ2 hq1 : ℚ) (k : ℚ → ℕ → TimeM Par) : TimeM Par := do
  let Jq ← castQ J
  let Jq1 ← addQ Jq 1
  let m1 ← mulQ 8 hq1
  let m2 ← mulQ m1 Jq1
  let B4 ← powQ B 4
  let m3 ← mulQ m2 B4
  let m4 ← divQ m3 δ2
  let m5 ← mulQ m4 m4
  let mc0 ← ceilQ m5
  let Mc ← addN mc0 1
  k m3 Mc

/-- `M_{A1}` (`CITNMDefs.lean:614`–`620`). -/
def segE (δ2 m3 hq1 : ℚ) (k : ℕ → TimeM Par) : TimeM Par := do
  let za1 ← divQ δ2 m3
  let za2 ← mulQ za1 za1
  let ζA ← divQ za2 48
  let a3 ← divQ hq1 ζA
  let a4 ← mulQ a3 a3
  let ma0 ← ceilQ a4
  let MA1 ← addN ma0 1
  k MA1

/-- The suffix of `mkParM` after `X` (`CITNMDefs.lean:566`–`621`). -/
def sufM (p : Prec) (h X : ℕ) : TimeM Par :=
  segA p X fun Xq θ J => segB p Xq θ J fun B δ => segC p h Xq δ fun ρ δ2 ζG ζ hq1 =>
    segD J B δ2 hq1 fun m3 Mc => segE δ2 m3 hq1 fun MA1 =>
      pure ⟨θ, J, B, δ, ρ, ζG, ζ, Mc, MA1, hq1⟩

/-- `mkParM` is `mkXT` followed by `sufM` (bind associativity only). -/
theorem mkParM_eq (p : Prec) (n h : ℕ) (η : ℚ) :
    mkParM p n h η = MPT.mkXT n h η >>= sufM p h := by
  unfold mkParM MPT.mkXT sufM segA segB segC segD segE
  simp only [bind_assoc]

/-! ## Step lemmas at a common scale `R ≥ 10`, every step charged at most `R ^ 60` -/

section Steps

variable {R : ℕ}

theorem pw (hR : 10 ≤ R) {i j : ℕ} (h : i ≤ j) : R ^ i ≤ R ^ j :=
  Nat.pow_le_pow_right (by omega) h

/-- Five copies of a lower power fit in the next one. -/
theorem five_le (hR : 10 ≤ R) {i k : ℕ} (h : i < k) : 5 * R ^ i ≤ R ^ k := by
  have h1 : 5 * R ^ i ≤ R ^ (i + 1) := by
    rw [pow_succ]; nlinarith [Nat.one_le_pow i R (by omega)]
  exact h1.trans (pw hR h)

theorem sum_le (hR : 10 ≤ R) {a b i j k : ℕ} (ha : a ≤ R ^ i) (hb : b ≤ R ^ j) (hi : i < k)
    (hj : j < k) : 2 * (a + b) + 1 ≤ R ^ k := by
  have h1 := pw hR (Nat.le_sub_one_of_lt hi)
  have h2 := pw hR (Nat.le_sub_one_of_lt hj)
  have h3 := five_le hR (show k - 1 < k by omega)
  have h4 := Nat.one_le_pow (k - 1) R (by omega)
  omega

theorem sq_le (hR : 10 ≤ R) {a k : ℕ} (ha : a ≤ R ^ k) (hk : 2 * k ≤ 60) : a ^ 2 ≤ R ^ 60 := by
  calc a ^ 2 ≤ (R ^ k) ^ 2 := Nat.pow_le_pow_left ha 2
    _ = R ^ (2 * k) := by ring
    _ ≤ R ^ 60 := pw hR hk

theorem lin_le (hR : 10 ≤ R) {a k : ℕ} (ha : a ≤ R ^ k) (hk : k ≤ 60) : a ≤ R ^ 60 :=
  ha.trans (pw hR hk)

theorem one_le0 : 1 ≤ R ^ 0 := by simp

theorem sz1_le (hR : 10 ≤ R) : sizeQ 1 ≤ R ^ 1 := by rw [sizeQ_one, pow_one]; omega

theorem szc_le (hR : 10 ≤ R) (c : ℕ) (hc : c ≤ 63) : sizeQ (c : ℚ) ≤ R ^ 1 := by
  rw [sizeQ_natCast, pow_one]
  have : Nat.size c ≤ 6 := by
    rw [Nat.size_le]; omega
  omega

theorem sz6 (hR : 10 ≤ R) : sizeQ (6 : ℚ) ≤ R ^ 1 := by
  have h := szc_le hR 6 (by norm_num); push_cast at h; exact h
theorem sz8 (hR : 10 ≤ R) : sizeQ (8 : ℚ) ≤ R ^ 1 := by
  have h := szc_le hR 8 (by norm_num); push_cast at h; exact h
theorem sz24 (hR : 10 ≤ R) : sizeQ (24 : ℚ) ≤ R ^ 1 := by
  have h := szc_le hR 24 (by norm_num); push_cast at h; exact h
theorem sz48 (hR : 10 ≤ R) : sizeQ (48 : ℚ) ≤ R ^ 1 := by
  have h := szc_le hR 48 (by norm_num); push_cast at h; exact h

theorem nc_le (hR : 10 ≤ R) {c : ℕ} (hc : c ≤ 10) : c ≤ R ^ 1 := by rw [pow_one]; omega

variable {β : Type} {c : ℕ}

theorem st_mulQ (hR : 10 ≤ R) {a b : ℚ} {i j : ℕ} (k : ℕ) (ha : sizeQ a ≤ R ^ i)
    (hb : sizeQ b ≤ R ^ j) (hi : i < k) (hj : j < k) (hk : 2 * k ≤ 60) {f : ℚ → TimeM β}
    (hf : ∀ x, sizeQ x ≤ R ^ k → (f x).time ≤ c) : (mulQ a b >>= f).time ≤ R ^ 60 + c := by
  have hs := sum_le hR ha hb hi hj
  refine tb (fun x : ℚ => sizeQ x ≤ R ^ k) (sq_le hR (by omega) hk) ?_ hf
  exact (sizeQ_mul_le a b).trans (by omega)

theorem st_divQ (hR : 10 ≤ R) {a b : ℚ} {i j : ℕ} (k : ℕ) (ha : sizeQ a ≤ R ^ i)
    (hb : sizeQ b ≤ R ^ j) (hi : i < k) (hj : j < k) (hk : 2 * k ≤ 60) {f : ℚ → TimeM β}
    (hf : ∀ x, sizeQ x ≤ R ^ k → (f x).time ≤ c) : (divQ a b >>= f).time ≤ R ^ 60 + c := by
  have hs := sum_le hR ha hb hi hj
  refine tb (fun x : ℚ => sizeQ x ≤ R ^ k) (sq_le hR (by omega) hk) ?_ hf
  exact (sizeQ_div_le a b).trans (by omega)

theorem st_addQ (hR : 10 ≤ R) {a b : ℚ} {i j : ℕ} (k : ℕ) (ha : sizeQ a ≤ R ^ i)
    (hb : sizeQ b ≤ R ^ j) (hi : i < k) (hj : j < k) (hk : 2 * k ≤ 60) {f : ℚ → TimeM β}
    (hf : ∀ x, sizeQ x ≤ R ^ k → (f x).time ≤ c) : (addQ a b >>= f).time ≤ R ^ 60 + c := by
  have hs := sum_le hR ha hb hi hj
  refine tb (fun x : ℚ => sizeQ x ≤ R ^ k) (sq_le hR (by omega) hk) ?_ hf
  exact (sizeQ_add_le a b).trans hs

theorem st_castQ (hR : 10 ≤ R) {n i : ℕ} (k : ℕ) (hn : n ≤ R ^ i) (hi : i < k) (hk : k ≤ 60)
    {f : ℚ → TimeM β} (hf : ∀ x, sizeQ x ≤ R ^ k → (f x).time ≤ c) :
    (castQ n >>= f).time ≤ R ^ 60 + c := by
  have hs := sum_le hR hn (Nat.zero_le (R ^ 0)) hi (by omega)
  have h1 := size_le_self n
  refine tb (fun x : ℚ => sizeQ x ≤ R ^ k) (lin_le hR (show sizeN n + 1 ≤ R ^ k by
    unfold sizeN; omega) hk) ?_ hf
  show sizeQ (n : ℚ) ≤ R ^ k
  rw [sizeQ_natCast]; omega

theorem st_addN (hR : 10 ≤ R) {a b i j : ℕ} (k : ℕ) (ha : a ≤ R ^ i) (hb : b ≤ R ^ j)
    (hi : i < k) (hj : j < k) (hk : k ≤ 60) {f : ℕ → TimeM β}
    (hf : ∀ x, x ≤ R ^ k → (f x).time ≤ c) : (addN a b >>= f).time ≤ R ^ 60 + c := by
  have hs := sum_le hR ha hb hi hj
  have h1 := size_le_self a; have h2 := size_le_self b
  refine tb (fun x : ℕ => x ≤ R ^ k) (lin_le hR (show sizeN a + sizeN b + 1 ≤ R ^ k by
    unfold sizeN; omega) hk) (show a + b ≤ R ^ k by omega) hf

theorem st_subN (hR : 10 ≤ R) {a b i j : ℕ} (k : ℕ) (ha : a ≤ R ^ i) (hb : b ≤ R ^ j)
    (hi : i < k) (hj : j < k) (hk : k ≤ 60) {f : ℕ → TimeM β}
    (hf : ∀ x, x ≤ R ^ k → (f x).time ≤ c) : (subN a b >>= f).time ≤ R ^ 60 + c := by
  have hs := sum_le hR ha hb hi hj
  have h1 := size_le_self a; have h2 := size_le_self b
  refine tb (fun x : ℕ => x ≤ R ^ k) (lin_le hR (show sizeN a + sizeN b + 1 ≤ R ^ k by
    unfold sizeN; omega) hk) (show a - b ≤ R ^ k by omega) hf

theorem st_mulN (hR : 10 ≤ R) {a b i j : ℕ} (k : ℕ) (ha : a ≤ R ^ i) (hb : b ≤ R ^ j)
    (hi : i < k) (hj : j < k) (hij : i + j ≤ k) (hk : 2 * k ≤ 60) {f : ℕ → TimeM β}
    (hf : ∀ x, x ≤ R ^ k → (f x).time ≤ c) : (mulN a b >>= f).time ≤ R ^ 60 + c := by
  have hs := sum_le hR ha hb hi hj
  have h1 := size_le_self a; have h2 := size_le_self b
  refine tb (fun x : ℕ => x ≤ R ^ k) (sq_le hR (show sizeN a + sizeN b + 1 ≤ R ^ k by
    unfold sizeN; omega) hk) ?_ hf
  show a * b ≤ R ^ k
  calc a * b ≤ R ^ i * R ^ j := Nat.mul_le_mul ha hb
    _ = R ^ (i + j) := (pow_add R i j).symm
    _ ≤ R ^ k := pw hR hij

theorem st_clog2 (hR : 10 ≤ R) {a i : ℕ} (k : ℕ) (ha : a ≤ R ^ i) (hi : i < k) (hk : 2 * k ≤ 60)
    {f : ℕ → TimeM β} (hf : ∀ x, x ≤ R ^ k → (f x).time ≤ c) :
    (clog2 a >>= f).time ≤ R ^ 60 + c := by
  have hs := sum_le hR ha (Nat.zero_le (R ^ 0)) hi (by omega)
  have h1 := size_le_self a
  refine tb (fun x : ℕ => x ≤ R ^ k) (sq_le hR (show sizeN a + 1 ≤ R ^ k by
    unfold sizeN; omega) hk) ?_ hf
  show Nat.clog 2 a ≤ R ^ k
  have := clog_le_size a
  omega

theorem st_ceilQ (hR : 10 ≤ R) {x : ℚ} {i : ℕ} (k : ℕ) (hx : sizeQ x ≤ R ^ i) (hi : i < k)
    (hk : 2 * k ≤ 60) {f : ℕ → TimeM β} (hf : ∀ y, sizeN y ≤ R ^ k → (f y).time ≤ c) :
    (ceilQ x >>= f).time ≤ R ^ 60 + c := by
  have hs := sum_le hR hx (Nat.zero_le (R ^ 0)) hi (by omega)
  refine tb (fun y : ℕ => sizeN y ≤ R ^ k) (sq_le hR (show sizeQ x + 1 ≤ R ^ k by omega) hk)
    ?_ hf
  exact (size_ceil_le x).trans (by omega)

theorem st_addN1 (hR : 10 ≤ R) {a i : ℕ} (k : ℕ) (ha : sizeN a ≤ R ^ i) (hi : i < k)
    (hk : k ≤ 60) {f : ℕ → TimeM β} (hf : ∀ y, sizeN y ≤ R ^ k → (f y).time ≤ c) :
    (addN a 1 >>= f).time ≤ R ^ 60 + c := by
  have h1 : sizeN 1 = 1 := by decide
  have hs := sum_le hR ha (show sizeN 1 ≤ R ^ 0 by rw [h1]; exact one_le0) hi (by omega)
  refine tb (fun y : ℕ => sizeN y ≤ R ^ k) (lin_le hR (show sizeN a + sizeN 1 + 1 ≤ R ^ k by
    omega) hk) ?_ hf
  have h2 := size_add_le a 1
  change Nat.size (a + 1) ≤ R ^ k
  unfold sizeN at hs h1
  omega

theorem st_powQ (hR : 10 ≤ R) {x : ℚ} {n a b : ℕ} (k : ℕ) (hn : n ≤ R ^ a)
    (hx : sizeQ x ≤ R ^ b) (hab : a + b < k) (hT : 3 * a + 2 * b + 2 ≤ 60) {f : ℚ → TimeM β}
    (hf : ∀ y, sizeQ y ≤ R ^ k → (f y).time ≤ c) : (powQ x n >>= f).time ≤ R ^ 60 + c := by
  have hR1 : 1 ≤ R := by omega
  have hnx : n * sizeQ x ≤ R ^ (a + b) := by
    rw [pow_add]; exact Nat.mul_le_mul hn hx
  have h5 := five_le hR (show a + b < a + b + 1 by omega)
  have hx1 := Nat.one_le_pow b R hR1
  have hab1 := Nat.one_le_pow (a + b) R hR1
  have hbab : R ^ b ≤ R ^ (a + b) := pw hR (by omega)
  have hin : (n + 1) * sizeQ x + 3 ≤ R ^ (a + b + 1) := by
    have : (n + 1) * sizeQ x = n * sizeQ x + sizeQ x := by ring
    omega
  refine tb (fun y : ℚ => sizeQ y ≤ R ^ k) ?_ ?_ hf
  · calc (powQ x n).time ≤ n * ((n + 1) * sizeQ x + 3) ^ 2 := powQ_time x n
      _ ≤ R ^ a * (R ^ (a + b + 1)) ^ 2 := Nat.mul_le_mul hn (Nat.pow_le_pow_left hin 2)
      _ = R ^ (3 * a + 2 * b + 2) := by ring
      _ ≤ R ^ 60 := pw hR hT
  · rw [powQ_val]
    refine (sizeQ_pow_le x n).trans ?_
    have := pw hR (show a + b + 1 ≤ k by omega)
    omega

end Steps

/-! ## Segment time bounds -/

section Segs

variable {R : ℕ}

/-- `n` copies of `x` followed by `c`. -/
def rep2 : ℕ → ℕ → ℕ → ℕ
  | 0, _, c => c
  | n + 1, x, c => x + rep2 n x c

theorem rep2_eq (n x c : ℕ) : rep2 n x c = n * x + c := by
  induction n with
  | zero => simp [rep2]
  | succ n ih => simp only [rep2, ih]; ring

theorem segA_time (hR : 10 ≤ R) (p : Prec) (X : ℕ) (hX : X ≤ R ^ 1) (hk : p.kθ ≤ R ^ 1)
    (hp : p.kp ≤ R ^ 1) {k : ℚ → ℚ → ℕ → TimeM Par} {c : ℕ}
    (hc : ∀ Xq θ J, sizeQ Xq ≤ R ^ 2 → sizeQ θ ≤ R ^ 5 → J ≤ R ^ 11 → (k Xq θ J).time ≤ c) :
    (segA p X k).time ≤ rep2 14 (R ^ 60) c := by
  unfold segA
  simp only [rep2]
  refine st_castQ hR 2 hX (by norm_num) (by norm_num) fun Xq hXq => ?_
  refine st_castQ hR 2 hk (by norm_num) (by norm_num) fun kq hkq => ?_
  refine st_addQ hR 4 hkq (sz1_le hR) (by norm_num) (by norm_num) (by norm_num)
    fun kq1 hkq1 => ?_
  refine st_divQ hR 5 (sz1_le hR) hkq1 (by norm_num) (by norm_num) (by norm_num)
    fun θ hθ => ?_
  refine st_addN hR 2 hX one_le0 (by norm_num) (by norm_num) (by norm_num) fun X1 hX1 => ?_
  refine st_clog2 hR 3 hX1 (by norm_num) (by norm_num) fun cl hcl => ?_
  refine st_subN hR 4 hcl one_le0 (by norm_num) (by norm_num) (by norm_num) fun lg hlg => ?_
  refine st_addN hR 5 hlg one_le0 (by norm_num) (by norm_num) (by norm_num) fun lg1 hlg1 => ?_
  refine st_addN hR 2 hk one_le0 (by norm_num) (by norm_num) (by norm_num) fun kθ1 hkθ1 => ?_
  refine st_mulN hR 2 (nc_le hR (by norm_num)) hp (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) fun kp4 hkp4 => ?_
  refine st_addN hR 3 hkp4 hk (by norm_num) (by norm_num) (by norm_num) fun e1 he1 => ?_
  refine st_addN hR 4 he1 (nc_le hR (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
    fun e2 he2 => ?_
  refine st_mulN hR 6 hkθ1 he2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    fun j1 hj1 => ?_
  refine st_mulN hR 11 hj1 hlg1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    fun J hJ => ?_
  exact hc Xq θ J hXq hθ hJ

theorem segB_time (hR : 10 ≤ R) (p : Prec) (Xq θ : ℚ) (J : ℕ) (hp : p.kp ≤ R ^ 1)
    (hXq : sizeQ Xq ≤ R ^ 2) (hθ : sizeQ θ ≤ R ^ 5) (hJ : J ≤ R ^ 11) {k : ℚ → ℚ → TimeM Par}
    {c : ℕ} (hc : ∀ B δ, sizeQ B ≤ R ^ 18 → sizeQ δ ≤ R ^ 7 → (k B δ).time ≤ c) :
    (segB p Xq θ J k).time ≤ rep2 6 (R ^ 60) c := by
  unfold segB
  simp only [rep2]
  refine st_addQ hR 6 (sz1_le hR) hθ (by norm_num) (by norm_num) (by norm_num) fun tb htb => ?_
  refine st_powQ hR 18 hJ htb (by norm_num) (by norm_num) fun B hB => ?_
  refine st_mulN hR 2 (nc_le hR (by norm_num)) hp (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) fun kp2 hkp2 => ?_
  refine st_addN hR 3 hkp2 (nc_le hR (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
    fun ed hed => ?_
  refine st_powQ hR 6 hed hXq (by norm_num) (by norm_num) fun Xd hXd => ?_
  refine st_divQ hR 7 (sz1_le hR) hXd (by norm_num) (by norm_num) (by norm_num) fun δ hδ => ?_
  exact hc B δ hB hδ

theorem segC_time (hR : 10 ≤ R) (p : Prec) (h : ℕ) (Xq δ : ℚ) (hk : p.kθ ≤ R ^ 1)
    (hp : p.kp ≤ R ^ 1) (hh : h ≤ R ^ 1) (hXq : sizeQ Xq ≤ R ^ 2) (hδ : sizeQ δ ≤ R ^ 7)
    {k : ℚ → ℚ → ℚ → ℚ → ℚ → TimeM Par} {c : ℕ}
    (hc : ∀ ρ δ2 ζG ζ hq1, sizeQ δ2 ≤ R ^ 8 → sizeQ hq1 ≤ R ^ 3 → (k ρ δ2 ζG ζ hq1).time ≤ c) :
    (segC p h Xq δ k).time ≤ rep2 11 (R ^ 60) c := by
  unfold segC
  simp only [rep2]
  refine st_addN hR 2 hk hp (by norm_num) (by norm_num) (by norm_num) fun er1 her1 => ?_
  refine st_addN hR 3 her1 (nc_le hR (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
    fun er her => ?_
  refine st_powQ hR 6 her hXq (by norm_num) (by norm_num) fun Xr hXr => ?_
  refine st_mulQ hR 7 (sz6 hR) hXr (by norm_num) (by norm_num) (by norm_num) fun r6 hr6 => ?_
  refine st_divQ hR 8 (sz1_le hR) hr6 (by norm_num) (by norm_num) (by norm_num) fun ρ _ => ?_
  refine st_mulQ hR 8 hδ hδ (by norm_num) (by norm_num) (by norm_num) fun δ2 hδ2 => ?_
  refine st_mulQ hR 7 (sz24 hR) hXr (by norm_num) (by norm_num) (by norm_num)
    fun r24 hr24 => ?_
  refine st_divQ hR 9 hδ2 hr24 (by norm_num) (by norm_num) (by norm_num) fun ζG _ => ?_
  refine st_divQ hR 3 (sz1_le hR) hXq (by norm_num) (by norm_num) (by norm_num) fun ζ _ => ?_
  refine st_castQ hR 2 hh (by norm_num) (by norm_num) fun hq hhq => ?_
  refine st_addQ hR 3 hhq (sz1_le hR) (by norm_num) (by norm_num) (by norm_num)
    fun hq1 hhq1 => ?_
  exact hc ρ δ2 ζG ζ hq1 hδ2 hhq1

theorem segD_time (hR : 10 ≤ R) (J : ℕ) (B δ2 hq1 : ℚ) (hJ : J ≤ R ^ 11)
    (hB : sizeQ B ≤ R ^ 18) (hδ2 : sizeQ δ2 ≤ R ^ 8) (hq : sizeQ hq1 ≤ R ^ 3)
    {k : ℚ → ℕ → TimeM Par} {c : ℕ} (hc : ∀ m3 Mc, sizeQ m3 ≤ R ^ 21 → (k m3 Mc).time ≤ c) :
    (segD J B δ2 hq1 k).time ≤ rep2 10 (R ^ 60) c := by
  unfold segD
  simp only [rep2]
  refine st_castQ hR 12 hJ (by norm_num) (by norm_num) fun Jq hJq => ?_
  refine st_addQ hR 13 hJq (sz1_le hR) (by norm_num) (by norm_num) (by norm_num)
    fun Jq1 hJq1 => ?_
  refine st_mulQ hR 4 (sz8 hR) hq (by norm_num) (by norm_num) (by norm_num) fun m1 hm1 => ?_
  refine st_mulQ hR 14 hm1 hJq1 (by norm_num) (by norm_num) (by norm_num) fun m2 hm2 => ?_
  refine st_powQ hR 20 (nc_le hR (by norm_num)) hB (by norm_num) (by norm_num)
    fun B4 hB4 => ?_
  refine st_mulQ hR 21 hm2 hB4 (by norm_num) (by norm_num) (by norm_num) fun m3 hm3 => ?_
  refine st_divQ hR 22 hm3 hδ2 (by norm_num) (by norm_num) (by norm_num) fun m4 hm4 => ?_
  refine st_mulQ hR 23 hm4 hm4 (by norm_num) (by norm_num) (by norm_num) fun m5 hm5 => ?_
  refine st_ceilQ hR 24 hm5 (by norm_num) (by norm_num) fun mc0 hmc0 => ?_
  refine st_addN1 hR 25 hmc0 (by norm_num) (by norm_num) fun Mc _ => ?_
  exact hc m3 Mc hm3

theorem segE_time (hR : 10 ≤ R) (δ2 m3 hq1 : ℚ) (hδ2 : sizeQ δ2 ≤ R ^ 8)
    (hm3 : sizeQ m3 ≤ R ^ 21) (hq : sizeQ hq1 ≤ R ^ 3) {k : ℕ → TimeM Par} {c : ℕ}
    (hc : ∀ MA1, (k MA1).time ≤ c) : (segE δ2 m3 hq1 k).time ≤ rep2 7 (R ^ 60) c := by
  unfold segE
  simp only [rep2]
  refine st_divQ hR 22 hδ2 hm3 (by norm_num) (by norm_num) (by norm_num) fun za1 hza1 => ?_
  refine st_mulQ hR 23 hza1 hza1 (by norm_num) (by norm_num) (by norm_num) fun za2 hza2 => ?_
  refine st_divQ hR 24 hza2 (sz48 hR) (by norm_num) (by norm_num) (by norm_num)
    fun ζA hζA => ?_
  refine st_divQ hR 25 hq hζA (by norm_num) (by norm_num) (by norm_num) fun a3 ha3 => ?_
  refine st_mulQ hR 26 ha3 ha3 (by norm_num) (by norm_num) (by norm_num) fun a4 ha4 => ?_
  refine st_ceilQ hR 27 ha4 (by norm_num) (by norm_num) fun ma0 hma0 => ?_
  refine st_addN1 hR 28 hma0 (by norm_num) (by norm_num) fun MA1 _ => ?_
  exact hc MA1

/-- **The suffix**: 48 charged primitives, each at most `R ^ 60`. -/
theorem sufM_time (hR : 10 ≤ R) (p : Prec) (h X : ℕ) (hX : X ≤ R ^ 1) (hk : p.kθ ≤ R ^ 1)
    (hp : p.kp ≤ R ^ 1) (hh : h ≤ R ^ 1) : (sufM p h X).time ≤ 48 * R ^ 60 := by
  unfold sufM
  refine (segA_time hR p X hX hk hp
    (c := rep2 6 (R ^ 60) (rep2 11 (R ^ 60) (rep2 10 (R ^ 60) (rep2 7 (R ^ 60) 0)))) ?_).trans ?_
  · intro Xq θ J hXq hθ hJ
    refine segB_time hR p Xq θ J hp hXq hθ hJ ?_
    intro B δ hB hδ
    refine segC_time hR p h Xq δ hk hp hh hXq hδ ?_
    intro ρ δ2 ζG ζ hq1 hδ2 hq
    refine segD_time hR J B δ2 hq1 hJ hB hδ2 hq ?_
    intro m3 Mc hm3
    refine segE_time hR δ2 m3 hq1 hδ2 hm3 hq ?_
    intro MA1
    exact Nat.le_refl 0
  · simp only [rep2_eq]
    omega

end Segs

end CritFPTAS.CITNM.MPC
