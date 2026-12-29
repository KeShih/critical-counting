import CritFPTAS.klakitDefsLA

/-!
# klakit node `valRepQM_time_le` (time of the mixture evaluator)

Frozen statement: `KLANodes.lean:267` (`CritFPTAS.KLA.valRepQM_time_le`, new in v1, statement review
P5, `section Eval`); design report `formalization/reports/KLA-design.md` §12.5–§12.6 (row 24).
`may_assume`: `valQM_time_le` (`KLANodes.lean:230`) and `valQ_grid` (`KLANodes.lean:254`), taken
verbatim (with the section variable `d`) as the explicit hypotheses `H_valQM_time_le`,
`H_valQ_grid`.

Source: "Mirrors for all of them", COMPUTABLE-SIMPLIFIED §3 Step 2; v0 gave `valRepQM` a value
theorem but no time bound (statement review P5).

## Proof

`valRepQM ce o t y` (`KLAMirror.lean`) is one `sumF` over `j : Fin y.len` whose summand is
`readF y.coef j`, `readF y.comp j`, `entMatsM ce o c`, `valQM o t A c.u c.v` and one `mulQ`.
Write `Z = o.size + t + y.size + 2` and `W = Z^{2(C₁+C₂+1)}` (`C₁` from `H_valQ_grid`, `C₂` from
`H_valQM_time_le`).
* **Sizes.** `c = y.comp j` has `c.size ≤ y.size` and `sizeQ (y.coef j) ≤ y.size`
  (`MixRepT.term_le_size`), `c.r, c.ent.length ≤ c.size` (`CPRepT.r_le_size`,
  `CPRepT.len_ent_le_size`), `sizeQ (c.u k), sizeQ (c.v k) ≤ c.size` (`Finset.single_le_sum`), and
  every entry of `entMats o c` has size `≤ c.size + 1` (an entry of some `e.A` with `e ∈ c.ent`,
  `CEntry.size ≤ c.size` by `CPRepT.entry_size_le_size`, or `0`, `sizeQ_zero`).  So both
  hypotheses apply at `w = c.r`, `s = c.size + 1`, where `o.size + t + w + s + 2 ≤ 2Z` and hence
  `(o.size + t + w + s + 2)^{C_i} ≤ W` (private `pow_le`).
* **Common grid.** `H_valQ_grid` gives, per `j` (`choose`), a grid `D_j ≤ 2^W` with bound `2^W`
  for `x_j = valQ o t (entMats o c) c.u c.v`; `y.coef j` lies on `(den, 2^W)` (`self_grid`,
  `natAbs_num_lt_two_pow`), so the summand `coef_j · x_j` lies on `(den_j D_j, 2^W·2^W)`
  (`OnGrid.mul`) and, by `OnGrid.of_dvd`, on the common grid `D = ∏_j den_j D_j ≤ 2^{2W·W}`
  (`Finset.dvd_prod_of_mem`, `Finset.prod_le_prod₀`).  `gsz D (y.len·2^W·2^W) ≤ 4W² + 3W + 3`
  (`size_mul_le`, `Nat.size_pow`, `size_le_self`, `Nat.size_le`).
* **Summand cost** (`≤ cB`): two `readF` (`≤ W` each); `entMatsM`: `tabM_time_le` over
  `o.ent.length ≤ W` cells, a cell is one `readF` (`≤ W`) and one `matM`, i.e. `findL` with key
  comparisons `eqC ce` (`findL_time_le`, `eqC_time`: `≤ c.ent.length (ce+1) + 1`) and then `pure`
  or `zeroMatM` (`tabM_time_le` twice, `≤ r(r+1) + r + 1`); `valQM ≤ W` (`H_valQM_time_le`);
  the final `mulQ` at `(sizeQ coef_j + sizeQ x_j + 1)² ≤ (4W + 3)²` (`OnGrid.sizeQ_le`).
* `sumF_time_grid` gives `y.len·(cB + (2·gsz + 1)²) ≤ (ce + 1)·1000·W⁵ ≤ (ce + 1)·W^{15}`
  (private `arith`), and `W^{15} = Z^{2(C₁+C₂+1)·15}`.

No undercharge found in `valRepQM` / `entMatsM` / `matM` / `zeroMatM`: every step is a priced
`readF`/`mulQ`, a costed routine (`sumF`, `tabM`, `findL`, `valQM`), or the declared key
comparison `eqC ce` (the C7 price `ce` recorded in `KLAMirror.lean`).

Reused (exact names): `CriticalCounting.Walks.Cost.{sumF, sumF_time_grid, OnGrid, gsz,
OnGrid.sizeQ_le, OnGrid.mono, OnGrid.mul, OnGrid.of_dvd, self_grid, natAbs_num_lt_two_pow,
size_den_le, findL_time_le, eqC_time}`, `CriticalCounting.Walks.Solve.tabM_time_le`,
`CriticalCounting.Ising.Cost.{sizeQ, sizeQ_zero, readF, mulQ, size_mul_le, size_le_self,
TimeM.time_bind, TimeM.val_bind, TimeM.time_charge, TimeM.val_charge, TimeM.time_pure}`,
`CritFPTAS.KLA.{valRepQM, entMatsM, matM, zeroMatM, entMatsM_val, valQM_val, entMats}`,
`CritFPTAS.{CPRepT.r_le_size, CPRepT.len_ent_le_size, CPRepT.entry_size_le_size,
MixRepT.term_le_size, MixRepT.len_le_size}`, Mathlib `Finset.single_le_sum`,
`Finset.prod_le_prod₀`, `Finset.prod_pos`, `Finset.dvd_prod_of_mem`, `List.mem_of_find?_eq_some`,
`Nat.size_le`, `Nat.size_pow`, `Nat.lt_size_self`.
-/

namespace CritFPTAS.KLA.N

open Matrix Finset
open CriticalCounting.Ising.Cost
open CriticalCounting.Walks.Solve (schur qf_cons qf_schur schur_posDef)
open CriticalCounting.Walks.Cost (OnGrid gsz sumF sumF_time_grid self_grid findL findL_time_le
  eqC eqC_time natAbs_num_lt_two_pow size_den_le)

section Eval

variable {V : Type} [DecidableEq V] {d : ℕ}

/-! ## Arithmetic helpers -/

/-- `X ≤ 2Z`, `Z ≥ 2`, `C ≤ K` give `X^C ≤ Z^{2K}`. -/
private theorem pow_le {X Z C K : ℕ} (hZ : 2 ≤ Z) (hX : X ≤ 2 * Z) (hC : C ≤ K) :
    X ^ C ≤ Z ^ (2 * K) := by
  have h1 : X ≤ Z * Z := hX.trans (Nat.mul_le_mul_right Z hZ)
  calc X ^ C ≤ (Z * Z) ^ C := Nat.pow_le_pow_left h1 C
    _ = Z ^ (2 * C) := by rw [← pow_two, ← pow_mul]
    _ ≤ Z ^ (2 * K) := Nat.pow_le_pow_right (by omega) (by omega)

/-- `n ≤ 2^m` gives `size n ≤ m + 1`. -/
private theorem size_le_of_le_pow {n m : ℕ} (h : n ≤ 2 ^ m) : Nat.size n ≤ m + 1 := by
  rw [Nat.size_le]
  have : 0 < 2 ^ m := Nat.two_pow_pos m
  rw [pow_succ]
  omega

/-- The final polynomial absorption. -/
private theorem arith (W a : ℕ) (hW : 2 ≤ W) :
    W * (W + W + (W * (W + (W * (a + 1) + 1 + (W * (W + 1) + W + 1))) + W + 1) + W +
      (4 * W + 3) ^ 2 + (2 * (4 * (W * W) + 3 * W + 3) + 1) ^ 2) ≤ (a + 1) * W ^ 15 := by
  have h1 : 1 ≤ W := by omega
  have e1 : W ≤ W ^ 4 := by
    calc W = W ^ 1 := (pow_one W).symm
      _ ≤ W ^ 4 := Nat.pow_le_pow_right h1 (by norm_num)
  have e2 : W ^ 2 ≤ W ^ 4 := Nat.pow_le_pow_right h1 (by norm_num)
  have e3 : W ^ 3 ≤ W ^ 4 := Nat.pow_le_pow_right h1 (by norm_num)
  have e0 : 1 ≤ W ^ 4 := Nat.one_le_pow _ _ (by omega)
  have ea : a * W ^ 2 ≤ a * W ^ 4 := Nat.mul_le_mul_left a e2
  have hin : W + W + (W * (W + (W * (a + 1) + 1 + (W * (W + 1) + W + 1))) + W + 1) + W +
      (4 * W + 3) ^ 2 + (2 * (4 * (W * W) + 3 * W + 3) + 1) ^ 2 ≤ (a + 1) * (1000 * W ^ 4) := by
    have q : W + W + (W * (W + (W * (a + 1) + 1 + (W * (W + 1) + W + 1))) + W + 1) + W +
        (4 * W + 3) ^ 2 + (2 * (4 * (W * W) + 3 * W + 3) + 1) ^ 2 =
        64 * W ^ 4 + 97 * W ^ 3 + 168 * W ^ 2 + a * W ^ 2 + 114 * W + 59 := by ring
    have q2 : (a + 1) * (1000 * W ^ 4) = 1000 * (a * W ^ 4) + 1000 * W ^ 4 := by ring
    rw [q, q2]
    omega
  have h9 : 1000 ≤ W ^ 10 :=
    calc 1000 ≤ 2 ^ 10 := by norm_num
      _ ≤ W ^ 10 := Nat.pow_le_pow_left hW 10
  calc W * (W + W + (W * (W + (W * (a + 1) + 1 + (W * (W + 1) + W + 1))) + W + 1) + W +
        (4 * W + 3) ^ 2 + (2 * (4 * (W * W) + 3 * W + 3) + 1) ^ 2)
      ≤ W * ((a + 1) * (1000 * W ^ 4)) := Nat.mul_le_mul_left W hin
    _ = (a + 1) * (1000 * W ^ 5) := by ring
    _ ≤ (a + 1) * (W ^ 10 * W ^ 5) := by gcongr
    _ = (a + 1) * W ^ 15 := by ring

/-! ## Piece bounds -/

/-- Time of the stored zero matrix. -/
private theorem zeroMatM_time_le (r : ℕ) : (zeroMatM r).time ≤ r * (r + 1) + r + 1 := by
  unfold zeroMatM
  refine CriticalCounting.Walks.Solve.tabM_time_le _ _ _ (r + 1) (fun _ => ?_)
  refine (CriticalCounting.Walks.Solve.tabM_time_le _ _ _ 0 (fun _ => ?_)).trans ?_
  · simp
  · omega

/-- Time of one key lookup `matM` (key comparisons priced `ce`). -/
private theorem matM_time_le (ce : ℕ) (c : CPRepT V d) (κ : TKey V d) :
    (matM ce c κ).time ≤ c.ent.length * (ce + 1) + 1 + (c.r * (c.r + 1) + c.r + 1) := by
  unfold matM
  simp only [TimeM.time_bind]
  refine Nat.add_le_add (findL_time_le _ (fun e => (eqC_time ce e.key κ).le) c.ent) ?_
  split
  · simp
  · exact zeroMatM_time_le c.r

/-- Time of `entMatsM`: one `readF` and one `matM` per objective entry. -/
private theorem entMatsM_time_le (ce : ℕ) (o : ObjRepT V d) (c : CPRepT V d) :
    (entMatsM ce o c).time ≤ o.ent.length * (o.ent.length +
      (c.ent.length * (ce + 1) + 1 + (c.r * (c.r + 1) + c.r + 1))) + o.ent.length + 1 := by
  unfold entMatsM
  refine CriticalCounting.Walks.Solve.tabM_time_le _ _ _ _ (fun i => ?_)
  simp only [TimeM.time_bind, readF, TimeM.time_charge, TimeM.val_charge]
  have := matM_time_le ce c (o.ent.get i).1
  have hi := i.isLt
  omega

/-! ## Size facts -/

omit [DecidableEq V] in
private theorem sizeQ_u_le (c : CPRepT V d) (k : Fin c.r) : sizeQ (c.u k) ≤ c.size := by
  have h : sizeQ (c.u k) + sizeQ (c.v k) ≤ ∑ i, (sizeQ (c.u i) + sizeQ (c.v i)) :=
    Finset.single_le_sum (f := fun i => sizeQ (c.u i) + sizeQ (c.v i))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  unfold CPRepT.size
  omega

omit [DecidableEq V] in
private theorem sizeQ_v_le (c : CPRepT V d) (k : Fin c.r) : sizeQ (c.v k) ≤ c.size := by
  have h : sizeQ (c.u k) + sizeQ (c.v k) ≤ ∑ i, (sizeQ (c.u i) + sizeQ (c.v i)) :=
    Finset.single_le_sum (f := fun i => sizeQ (c.u i) + sizeQ (c.v i))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  unfold CPRepT.size
  omega

omit [DecidableEq V] in
private theorem sizeQ_entryA_le {r : ℕ} (e : CEntry V d r) (p q : Fin r) :
    sizeQ (e.A p q) ≤ e.size := by
  have h1 : sizeQ (e.A p q) + sizeQ (e.L p q) ≤ ∑ j, (sizeQ (e.A p j) + sizeQ (e.L p j)) :=
    Finset.single_le_sum (f := fun j => sizeQ (e.A p j) + sizeQ (e.L p j))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)
  have h2 : ∑ j, (sizeQ (e.A p j) + sizeQ (e.L p j)) ≤
      ∑ i, ∑ j, (sizeQ (e.A i j) + sizeQ (e.L i j)) :=
    Finset.single_le_sum (f := fun i => ∑ j, (sizeQ (e.A i j) + sizeQ (e.L i j)))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)
  unfold CEntry.size
  omega

/-- Every entry of `entMats o c` has size `≤ c.size + 1`. -/
private theorem sizeQ_entMats_le (o : ObjRepT V d) (c : CPRepT V d) (i : Fin o.ent.length)
    (p q : Fin c.r) : sizeQ (entMats o c i p q) ≤ c.size + 1 := by
  unfold entMats CPRepT.mat
  cases he : List.find? (fun e => decide (e.key = (o.ent.get i).1)) c.ent with
  | none => simp
  | some e =>
    have h1 := sizeQ_entryA_le e p q
    have h2 := c.entry_size_le_size (List.mem_of_find?_eq_some he)
    simp only
    omega

omit [DecidableEq V] in
private theorem length_ent_le_size (o : ObjRepT V d) : o.ent.length ≤ o.size := by
  unfold ObjRepT.size
  omega

/-! ## The node -/

/-- **[PROVED] (v1, statement review P5) Time of the mixture evaluator** (frozen statement
`CritFPTAS.KLA.valRepQM_time_le`, `KLANodes.lean:267`, verbatim), from the frozen nodes
`valQM_time_le` (`KLANodes.lean:230`) and `valQ_grid` (`KLANodes.lean:254`), taken verbatim as
explicit hypotheses.  Source: "Mirrors for all of them", COMPUTABLE-SIMPLIFIED §3 Step 2. -/
theorem valRepQM_time_le
    (H_valQM_time_le : ∃ C : ℕ, ∀ (V : Type) [DecidableEq V] (o : ObjRepT V d) (t w s : ℕ)
      (A : Fin o.ent.length → Matrix (Fin w) (Fin w) ℚ) (u v : Fin w → ℚ),
      (∀ i p q, sizeQ (A i p q) ≤ s) → (∀ k, sizeQ (u k) ≤ s) → (∀ k, sizeQ (v k) ≤ s) →
      (valQM o t A u v).time ≤ (o.size + t + w + s + 2) ^ C)
    (H_valQ_grid : ∃ C : ℕ, ∀ (V : Type) [DecidableEq V] (o : ObjRepT V d) (t w s : ℕ)
      (A : Fin o.ent.length → Matrix (Fin w) (Fin w) ℚ) (u v : Fin w → ℚ),
      (∀ i p q, sizeQ (A i p q) ≤ s) → (∀ k, sizeQ (u k) ≤ s) → (∀ k, sizeQ (v k) ≤ s) →
      ∃ D : ℕ, 0 < D ∧ D ≤ 2 ^ ((o.size + t + w + s + 2) ^ C) ∧
        CriticalCounting.Walks.Cost.OnGrid D (2 ^ ((o.size + t + w + s + 2) ^ C))
          (valQ o t A u v)) :
    ∃ C : ℕ, ∀ (V : Type) [DecidableEq V] (o : ObjRepT V d) (t : ℕ) (y : MixRepT V d) (ce : ℕ),
      (valRepQM ce o t y).time ≤ (ce + 1) * (o.size + t + y.size + 2) ^ C := by
  obtain ⟨C2, hT⟩ := H_valQM_time_le
  obtain ⟨C1, hG⟩ := H_valQ_grid
  refine ⟨2 * (C1 + C2 + 1) * 15, ?_⟩
  intro V _ o t y ce
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = o.size + t + y.size + 2 := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = Z ^ (2 * (C1 + C2 + 1)) := ⟨_, rfl⟩
  have hZ2 : 2 ≤ Z := by omega
  have hZW : Z ≤ W := by
    rw [hW]
    calc Z = Z ^ 1 := (pow_one Z).symm
      _ ≤ Z ^ (2 * (C1 + C2 + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
  have hW2 : 2 ≤ W := hZ2.trans hZW
  have hlen : y.len ≤ y.size := y.len_le_size
  have hLW : y.len ≤ W := by omega
  have hoW : o.ent.length ≤ W := by have := length_ent_le_size o; omega
  -- per-component size facts
  have hterm : ∀ j : Fin y.len, sizeQ (y.coef j) + (y.comp j).size ≤ y.size :=
    fun j => y.term_le_size j
  have hX : ∀ j : Fin y.len,
      o.size + t + (y.comp j).r + ((y.comp j).size + 1) + 2 ≤ 2 * Z := by
    intro j
    have := hterm j
    have := (y.comp j).r_le_size
    omega
  have hA : ∀ j : Fin y.len, ∀ i p q, sizeQ (entMats o (y.comp j) i p q) ≤ (y.comp j).size + 1 :=
    fun j i p q => sizeQ_entMats_le o (y.comp j) i p q
  have hu : ∀ j : Fin y.len, ∀ k, sizeQ ((y.comp j).u k) ≤ (y.comp j).size + 1 :=
    fun j k => (sizeQ_u_le (y.comp j) k).trans (Nat.le_succ _)
  have hv : ∀ j : Fin y.len, ∀ k, sizeQ ((y.comp j).v k) ≤ (y.comp j).size + 1 :=
    fun j k => (sizeQ_v_le (y.comp j) k).trans (Nat.le_succ _)
  -- the grids of the component values, one per component
  have hgrid : ∀ j : Fin y.len, ∃ D : ℕ, 0 < D ∧ D ≤ 2 ^ W ∧
      OnGrid D (2 ^ W) (valQ o t (entMats o (y.comp j)) (y.comp j).u (y.comp j).v) := by
    intro j
    obtain ⟨D, hD0, hDle, hDg⟩ := hG V o t (y.comp j).r ((y.comp j).size + 1)
      (entMats o (y.comp j)) (y.comp j).u (y.comp j).v (hA j) (hu j) (hv j)
    have hE : (o.size + t + (y.comp j).r + ((y.comp j).size + 1) + 2) ^ C1 ≤ W := by
      rw [hW]; exact pow_le hZ2 (hX j) (by omega)
    have h2 : 2 ^ ((o.size + t + (y.comp j).r + ((y.comp j).size + 1) + 2) ^ C1) ≤ 2 ^ W :=
      Nat.pow_le_pow_right (by norm_num) hE
    exact ⟨D, hD0, hDle.trans h2, hDg.mono h2⟩
  choose Dj hDj0 hDjle hDjg using hgrid
  -- the coefficients
  have hcoefW : ∀ j : Fin y.len, sizeQ (y.coef j) ≤ W := fun j => by have := hterm j; omega
  have hden : ∀ j : Fin y.len, (y.coef j).den ≤ 2 ^ W := by
    intro j
    have h1 : (y.coef j).den < 2 ^ Nat.size (y.coef j).den := Nat.lt_size_self _
    exact h1.le.trans (Nat.pow_le_pow_right (by norm_num) (size_den_le (hcoefW j)))
  have hcg : ∀ j : Fin y.len, OnGrid (y.coef j).den (2 ^ W) (y.coef j) := fun j =>
    (self_grid (y.coef j)).mono (Nat.succ_le_of_lt (natAbs_num_lt_two_pow (hcoefW j)))
  -- the common grid
  obtain ⟨D, hDdef⟩ : ∃ D, D = ∏ j, ((y.coef j).den * Dj j) := ⟨_, rfl⟩
  have hD0 : 0 < D := by
    rw [hDdef]
    exact Finset.prod_pos (fun j _ => Nat.mul_pos (y.coef j).den_pos (hDj0 j))
  have hDle : D ≤ 2 ^ ((W + W) * W) := by
    rw [hDdef]
    have h1 := Finset.prod_le_prod₀ (s := Finset.univ)
      (fun j _ => Nat.zero_le ((y.coef j).den * Dj j))
      (fun j _ => Nat.mul_le_mul (hden j) (hDjle j))
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
    calc _ ≤ (2 ^ W * 2 ^ W) ^ y.len := h1
      _ ≤ (2 ^ W * 2 ^ W) ^ W := Nat.pow_le_pow_right (by positivity) hLW
      _ = 2 ^ ((W + W) * W) := by rw [← pow_add, ← pow_mul]
  have hgsz : gsz D (y.len * (2 ^ W * 2 ^ W)) ≤ 4 * (W * W) + 3 * W + 3 := by
    unfold gsz
    have s1 := size_mul_le (y.len * (2 ^ W * 2 ^ W)) D
    have s2 := size_mul_le y.len (2 ^ W * 2 ^ W)
    have s3 : Nat.size (2 ^ W * 2 ^ W) = W + W + 1 := by rw [← pow_add, Nat.size_pow]
    have s4 : Nat.size y.len ≤ W := (size_le_self _).trans hLW
    have s5 := size_le_of_le_pow hDle
    have e : (W + W) * W = 2 * (W * W) := by ring
    rw [e] at s5
    omega
  -- the sum
  unfold valRepQM
  refine (sumF_time_grid _ (D := D) (B := 2 ^ W * 2 ^ W)
    (c := W + W + (W * (W + (W * (ce + 1) + 1 + (W * (W + 1) + W + 1))) + W + 1) + W +
      (4 * W + 3) ^ 2) hD0 (fun j => ?_) (fun j => ?_)).trans ?_
  · -- the cost of one summand
    simp only [TimeM.time_bind, readF, TimeM.time_charge, TimeM.val_charge, mulQ]
    rw [entMatsM_val, valQM_val]
    have hj := j.isLt
    have hcs := hterm j
    have hr := (y.comp j).r_le_size
    have hm := (y.comp j).len_ent_le_size
    have hrW : (y.comp j).r ≤ W := by omega
    have hmW : (y.comp j).ent.length ≤ W := by omega
    have hent : (entMatsM ce o (y.comp j)).time ≤
        W * (W + (W * (ce + 1) + 1 + (W * (W + 1) + W + 1))) + W + 1 :=
      (entMatsM_time_le ce o (y.comp j)).trans (by gcongr)
    have hval : (valQM o t (entMats o (y.comp j)) (y.comp j).u (y.comp j).v).time ≤ W := by
      refine (hT V o t (y.comp j).r ((y.comp j).size + 1) (entMats o (y.comp j)) (y.comp j).u
        (y.comp j).v (hA j) (hu j) (hv j)).trans ?_
      rw [hW]; exact pow_le hZ2 (hX j) (by omega)
    have hx : sizeQ (valQ o t (entMats o (y.comp j)) (y.comp j).u (y.comp j).v) ≤ 3 * W + 2 := by
      refine ((hDjg j).sizeQ_le (hDj0 j)).trans ?_
      unfold gsz
      have g1 : 2 ^ W * Dj j ≤ 2 ^ (W + W) := by
        rw [pow_add]; exact Nat.mul_le_mul_left _ (hDjle j)
      have g2 := size_le_of_le_pow g1
      have g3 := size_le_of_le_pow (hDjle j)
      omega
    have hmul : (sizeQ (y.coef j) +
        sizeQ (valQ o t (entMats o (y.comp j)) (y.comp j).u (y.comp j).v) + 1) ^ 2 ≤
        (4 * W + 3) ^ 2 := Nat.pow_le_pow_left (by have := hcoefW j; omega) 2
    omega
  · -- the grid of one summand
    simp only [TimeM.val_bind, readF, TimeM.val_charge, mulQ, entMatsM_val, valQM_val]
    rw [hDdef]
    exact ((hcg j).mul (hDjg j)).of_dvd
      (Finset.dvd_prod_of_mem (fun j => (y.coef j).den * Dj j) (Finset.mem_univ j))
  · -- the polynomial absorption
    rw [pow_mul, ← hZ, ← hW]
    calc y.len * (W + W + (W * (W + (W * (ce + 1) + 1 + (W * (W + 1) + W + 1))) + W + 1) + W +
          (4 * W + 3) ^ 2 + (2 * gsz D (y.len * (2 ^ W * 2 ^ W)) + 1) ^ 2)
        ≤ W * (W + W + (W * (W + (W * (ce + 1) + 1 + (W * (W + 1) + W + 1))) + W + 1) + W +
          (4 * W + 3) ^ 2 + (2 * (4 * (W * W) + 3 * W + 3) + 1) ^ 2) := by gcongr
      _ ≤ (ce + 1) * W ^ 15 := arith W ce hW2

/-- The same theorem under the workflow's name `valRepQM_time_le_proof`. -/
theorem valRepQM_time_le_proof
    (H_valQM_time_le : ∃ C : ℕ, ∀ (V : Type) [DecidableEq V] (o : ObjRepT V d) (t w s : ℕ)
      (A : Fin o.ent.length → Matrix (Fin w) (Fin w) ℚ) (u v : Fin w → ℚ),
      (∀ i p q, sizeQ (A i p q) ≤ s) → (∀ k, sizeQ (u k) ≤ s) → (∀ k, sizeQ (v k) ≤ s) →
      (valQM o t A u v).time ≤ (o.size + t + w + s + 2) ^ C)
    (H_valQ_grid : ∃ C : ℕ, ∀ (V : Type) [DecidableEq V] (o : ObjRepT V d) (t w s : ℕ)
      (A : Fin o.ent.length → Matrix (Fin w) (Fin w) ℚ) (u v : Fin w → ℚ),
      (∀ i p q, sizeQ (A i p q) ≤ s) → (∀ k, sizeQ (u k) ≤ s) → (∀ k, sizeQ (v k) ≤ s) →
      ∃ D : ℕ, 0 < D ∧ D ≤ 2 ^ ((o.size + t + w + s + 2) ^ C) ∧
        CriticalCounting.Walks.Cost.OnGrid D (2 ^ ((o.size + t + w + s + 2) ^ C))
          (valQ o t A u v)) :
    ∃ C : ℕ, ∀ (V : Type) [DecidableEq V] (o : ObjRepT V d) (t : ℕ) (y : MixRepT V d) (ce : ℕ),
      (valRepQM ce o t y).time ≤ (ce + 1) * (o.size + t + y.size + 2) ^ C :=
  valRepQM_time_le H_valQM_time_le H_valQ_grid

end Eval

end CritFPTAS.KLA.N
