import CritFPTAS.SCForestForeWalk
import CritFPTAS.SCForestN_fore_det
import CritFPTAS.SCForestN_mid_charged

/-!
# SC-FOREST node [FD-CLASS] `fore_class` (obligation `scforest`, round 2)

Frozen statement: `ForeClassStmt d` (`SCForestForeDefs.lean` l. 488, sha256
`d25da0ef3b682a083f0a35fbd15b52b1e14af987be391236efb2911d69178f81`); template
`SCForestSubNodes.lean` l. 66 (sha256
`ac747d4fbbfc063a11bbe95ee6d9942e58638e28529c6d425ef6a3fedb24cd8b`),
`theorem fore_class {d : ℕ} (hd : 2 ≤ d) : ForeClassStmt d`. Node signature (report
`SCFOREST-design.md` §15.3): one `may_assume` hypothesis `(H_fore_walk : ForeWalkStmt d)`
([FD-WALK], `SCForestForeWalk.lean`, sha256
`88282dea8889529f5b7a66ece184654a159df8be05320967f49ce7736a1f54ca`).

Source (forest.md §2.1 ¶2): "From `w`, follow the tree to `y`, take `f`, then follow the tree and
assignment to a pivot `v_k`. This gives a nonbacktracking walk of length at most `N/2+C_0h` whose
first edge is different from both edges of the ear at `w`"; §2.3: "It satisfies the success test by
(F2) and the exclusion of (F3)".

## Proof

[FD-WALK] gives, for the chord `s(x, y)` (different trees, from `¬ SameOwner`), a position `q` of the
ear interior `E = fdEarSeq` near its middle, a nonbacktracking walk `γ` from `E[q]` of length
`≤ N/2 + 2h + 2` whose first edge avoids the ear neighbours `E'[q]`, `E'[q+2]`, ending at a pivot
`v = v_k` (`k = pivIdx l v`), and a `G[S]`-walk `W` from an endpoint of `e` to `v`.

* **Positions.** `(fdEarF …).reverse = P_j.reverse ++ E` and `(fdEarR …).reverse =
  (π.drop i).reverse ++ E.reverse` (`fd_ear_reverse`). The witness is at `p = j + 1 + q` (forward)
  and `p = (t - 1 - i) + 1 + (N - 2 - q)` (reversed); the two ear neighbours there are `E'[q]`,
  `E'[q+2]` in the forward order and `E'[q+2]`, `E'[q]` in the reversed order
  (`fore_class_fwd_pos`, `fore_class_rev_pos`). The window and length conditions of `foreTest`
  hold with `C₀ ≥ 5` (`fore_class_fwd_test`, `fore_class_rev_test`).
* **(F6).** With `ℓ = j - i`: `k ≤ i` gives forward (F6); for `i < k < j`, `2(k - i) ≤ ℓ` gives
  forward and `2(k - i) > ℓ` reversed (with `j - k`), the window `9ℓ < 20(·) ≤ 10ℓ` being excluded
  by `¬ MidTest` when `ℓ ≤ 100N` (the walk `W` has length `≤ N/2 + 2h + 2 ≤ N/2 + C₂h`, `C₂ ≥ 6`)
  and covered by the second disjunct of (F6) when `ℓ > 100N`; `j ≤ k < t` gives reversed (F6);
  `k = t` means `v = v_t`, the removed vertex of the reversed test (`fore_class_cases`).
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace CritFPTAS
namespace SCForest
namespace N

open Finset Walks SimpleGraph SCGreen

/-! ## 1. Positions in lists (generic) -/

section lists

/-- **Forward positions.** In `B ++ E` (`|B| = j + 1`, `B[j] = u`, `B[i] = w`), the vertex at
`j + 1 + q` is `E[q]`, and its two neighbours (the second in the list extended by `B[i]`) are the
entries `q` and `q + 2` of `u :: (E ++ [w])`. -/
lemma fore_class_fwd_pos {α : Type*} (B E : List α) (u w : α) {i j q : ℕ}
    (hB : B.length = j + 1) (hBj : B[j]? = some u) (hBi : B[i]? = some w) (hij : i ≤ j)
    (hq : q < E.length) :
    (B ++ E)[j + 1 + q]? = E[q]? ∧ (B ++ E)[j + 1 + q - 1]? = (u :: (E ++ [w]))[q]? ∧
      ((B ++ E) ++ ((B ++ E)[i]?).toList)[j + 1 + q + 1]? = (u :: (E ++ [w]))[q + 2]? := by
  have hBi' : (B ++ E)[i]? = some w := by
    rw [List.getElem?_append_left (by omega)]; exact hBi
  refine ⟨?_, ?_, ?_⟩
  · rw [List.getElem?_append_right (by omega), hB, show j + 1 + q - (j + 1) = q by omega]
  · rcases Nat.eq_zero_or_pos q with rfl | hq0
    · rw [List.getElem?_append_left (by omega), show j + 1 + 0 - 1 = j by omega, hBj]
      rfl
    · obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
      rw [List.getElem?_append_right (by omega), hB, show j + 1 + (q' + 1) - 1 - (j + 1) = q' by
        omega, List.getElem?_cons_succ, List.getElem?_append_left (by omega)]
  · rw [hBi', Option.toList_some, List.append_assoc, List.getElem?_append_right (by omega), hB,
      show j + 1 + q + 1 - (j + 1) = q + 1 by omega, List.getElem?_cons_succ]

/-- **Reversed positions.** In `B ++ E.reverse` (`|B| = s + 1`, `B[s] = w`, `B[iR] = u`), the
vertex at `s + 1 + (|E| - 1 - q)` is `E[q]`, and its two neighbours (the second in the list extended
by `B[iR]`) are the entries `q + 2` and `q` of `u :: (E ++ [w])`. -/
lemma fore_class_rev_pos {α : Type*} (B E : List α) (u w : α) {iR s q : ℕ}
    (hB : B.length = s + 1) (hBs : B[s]? = some w) (hBi : B[iR]? = some u) (hiR : iR ≤ s)
    (hq : q < E.length) :
    (B ++ E.reverse)[s + 1 + (E.length - 1 - q)]? = E[q]? ∧
      (B ++ E.reverse)[s + 1 + (E.length - 1 - q) - 1]? = (u :: (E ++ [w]))[q + 2]? ∧
      ((B ++ E.reverse) ++ ((B ++ E.reverse)[iR]?).toList)[s + 1 + (E.length - 1 - q) + 1]? =
        (u :: (E ++ [w]))[q]? := by
  have hBi' : (B ++ E.reverse)[iR]? = some u := by
    rw [List.getElem?_append_left (by omega)]; exact hBi
  refine ⟨?_, ?_, ?_⟩
  · rw [List.getElem?_append_right (by omega), hB,
      show s + 1 + (E.length - 1 - q) - (s + 1) = E.length - 1 - q by omega,
      List.getElem?_reverse (by omega), show E.length - 1 - (E.length - 1 - q) = q by omega]
  · by_cases hqe : q + 1 = E.length
    · rw [List.getElem?_append_left (by omega), show s + 1 + (E.length - 1 - q) - 1 = s by omega,
        hBs, List.getElem?_cons_succ, List.getElem?_append_right (by omega),
        show q + 1 - E.length = 0 by omega]
      rfl
    · rw [List.getElem?_append_right (by omega), hB,
        show s + 1 + (E.length - 1 - q) - 1 - (s + 1) = E.length - 2 - q by omega,
        List.getElem?_reverse (by omega), List.getElem?_cons_succ,
        List.getElem?_append_left (by omega), show E.length - 1 - (E.length - 2 - q) = q + 1 by omega]
  · rw [hBi', Option.toList_some, List.append_assoc]
    rcases Nat.eq_zero_or_pos q with rfl | hq0
    · rw [List.getElem?_append_right (by omega), hB,
        List.getElem?_append_right (by simp; omega), List.length_reverse,
        show s + 1 + (E.length - 1 - 0) + 1 - (s + 1) - E.length = 0 by omega]
      rfl
    · obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
      rw [List.getElem?_append_right (by omega), hB,
        show s + 1 + (E.length - 1 - (q' + 1)) + 1 - (s + 1) = E.length - 1 - q' by omega,
        List.getElem?_append_left (by simp; omega), List.getElem?_reverse (by omega),
        show E.length - 1 - (E.length - 1 - q') = q' by omega, List.getElem?_cons_succ,
        List.getElem?_append_left (by omega)]

variable {V : Type*}

/-- The forward base `P_j.reverse = (l.drop (t - j)).reverse` lists the pivots `v_0, …, v_j`. -/
lemma fore_class_fbase {l : List V} {j : ℕ} (hj : j < l.length) :
    (l.drop (l.length - 1 - j)).reverse.length = j + 1 ∧
      ∀ m, m ≤ j → (l.drop (l.length - 1 - j)).reverse[m]? = pivAt l m := by
  refine ⟨by simp; omega, fun m hm => ?_⟩
  unfold pivAt
  rw [List.getElem?_reverse (by simp; omega), List.getElem?_drop, List.getElem?_reverse (by omega)]
  simp only [List.length_drop]
  congr 1
  omega

/-- The reversed base `(π.drop i).reverse` (`π = l.reverse.dropLast`) lists the pivots
`v_{t-1}, …, v_i`: its entry `m` is `v_{t-1-m}`. -/
lemma fore_class_rbase {l : List V} {i : ℕ} (hi : i + 1 < l.length) :
    ((l.reverse.dropLast).drop i).reverse.length = l.length - 1 - i ∧
      ∀ m, m < l.length - 1 - i →
        ((l.reverse.dropLast).drop i).reverse[m]? = pivAt l (l.length - 2 - m) := by
  refine ⟨by simp, fun m hm => ?_⟩
  unfold pivAt
  rw [List.getElem?_reverse (by simp; omega), List.getElem?_drop, List.getElem?_dropLast]
  simp only [List.length_drop, List.length_dropLast, List.length_reverse]
  rw [if_pos (by omega)]
  congr 1
  omega

end lists

/-! ## 2. The success test in the two orientations (abstract lists) -/

section tests

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **The forward test from a witness walk.** -/
lemma fore_class_fwd_test (G : SimpleGraph V) (C₀ K₁ h : ℕ) (σ B E γ : List V) (u w : V)
    {i j N q : ℕ} (hC₀ : 5 ≤ C₀) (hh : 1 ≤ h)
    (hσ : σ.reverse = B ++ E) (hσl : σ.length = N + j) (hB : B.length = j + 1)
    (hBj : B[j]? = some u) (hBi : B[i]? = some w) (hij : i < j) (hE : E.length + 1 = N)
    (hK : 2 * K₁ * h < N) (hq : q + 1 < N) (hq1 : N ≤ 2 * q + 2 + (2 * h + 2))
    (hq2 : 2 * q + 2 ≤ N + (2 * h + 2))
    (hγh : γ.head? = E[q]?) (hγnb : NBChain G γ) (hγ2 : 2 ≤ γ.length)
    (hγl : 2 * (γ.length - 1) ≤ N + 4 * h + 4)
    (hγa : γ[1]? ≠ (u :: (E ++ [w]))[q]?) (hγb : γ[1]? ≠ (u :: (E ++ [w]))[q + 2]?)
    (hend : ∃ k, k < j ∧ γ.getLast? = B[k]? ∧ foreF6 N i j k) :
    foreTest G ∅ C₀ K₁ h σ i j := by
  have hCh : 5 * h ≤ C₀ * h := Nat.mul_le_mul_right h hC₀
  have hK' : 2 * K₁ * h = 2 * (K₁ * h) := Nat.mul_assoc 2 K₁ h
  obtain ⟨p1, p2, p3⟩ := fore_class_fwd_pos B E u w hB hBj hBi hij.le (by omega : q < E.length)
  have hN : σ.length - j = N := by omega
  refine ⟨hij, by omega, by omega, j + 1 + q, by omega, by omega, by omega, by omega, γ, hγnb, hγ2,
    ?_, ?_, ?_, ?_, Or.inl ?_⟩
  · rw [hσ, p1]; exact hγh
  · rw [hN]; omega
  · rw [hσ, p2]; exact hγa
  · rw [hσ, p3]; exact hγb
  · obtain ⟨k, hkj, hk, hf⟩ := hend
    refine ⟨k, hkj, ?_, by rw [hN]; exact hf⟩
    rw [hσ, List.getElem?_append_left (by omega)]; exact hk

/-- **The reversed test from a witness walk.** -/
lemma fore_class_rev_test (G : SimpleGraph V) (Rm : Finset V) (C₀ K₁ h : ℕ)
    (σ B E γ : List V) (u w : V) {iR s N q : ℕ} (hC₀ : 5 ≤ C₀) (hh : 1 ≤ h)
    (hσ : σ.reverse = B ++ E.reverse) (hσl : σ.length = N + s) (hB : B.length = s + 1)
    (hBs : B[s]? = some w) (hBi : B[iR]? = some u) (hiR : iR < s) (hE : E.length + 1 = N)
    (hK : 2 * K₁ * h < N) (hq : q + 1 < N) (hq1 : N ≤ 2 * q + 2 + (2 * h + 2))
    (hq2 : 2 * q + 2 ≤ N + (2 * h + 2))
    (hγh : γ.head? = E[q]?) (hγnb : NBChain G γ) (hγ2 : 2 ≤ γ.length)
    (hγl : 2 * (γ.length - 1) ≤ N + 4 * h + 4)
    (hγa : γ[1]? ≠ (u :: (E ++ [w]))[q]?) (hγb : γ[1]? ≠ (u :: (E ++ [w]))[q + 2]?)
    (hend : (∃ k, k < s ∧ γ.getLast? = B[k]? ∧ foreF6 N iR s k) ∨
      ∃ v ∈ Rm, γ.getLast? = some v) :
    foreTest G Rm C₀ K₁ h σ iR s := by
  have hCh : 5 * h ≤ C₀ * h := Nat.mul_le_mul_right h hC₀
  have hK' : 2 * K₁ * h = 2 * (K₁ * h) := Nat.mul_assoc 2 K₁ h
  obtain ⟨p1, p2, p3⟩ := fore_class_rev_pos B E u w hB hBs hBi hiR.le (by omega : q < E.length)
  have hN : σ.length - s = N := by omega
  refine ⟨hiR, by omega, by omega, s + 1 + (E.length - 1 - q), by omega, by omega, by omega,
    by omega, γ, hγnb, hγ2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hσ, p1]; exact hγh
  · rw [hN]; omega
  · rw [hσ, p2]; exact hγb
  · rw [hσ, p3]; exact hγa
  · rcases hend with ⟨k, hks, hk, hf⟩ | hv
    · refine Or.inl ⟨k, hks, ?_, by rw [hN]; exact hf⟩
      rw [hσ, List.getElem?_append_left (by omega)]; exact hk
    · exact Or.inr hv

end tests

/-! ## 3. The case analysis of (F6) (arithmetic) -/

/-- **The classification of the end index `k`** (`ℓ = j - i`, `L = |l| = t + 1`). Unless `k` lies in
one of the two windows `9ℓ ≤ 20(k - i)`, `2(k - i) ≤ ℓ` or `9ℓ ≤ 20(j - k)`, `2(j - k) ≤ ℓ` with
`ℓ ≤ 100N` (the windows of `MidTest`), the forward (F6) holds with `k < j`, or the reversed (F6) holds
with `i < k ≤ t - 1` (reversed indices `t - 1 - j`, `t - 1 - i`, `t - 1 - k`), or `k = t`. -/
lemma fore_class_cases {i j k N L : ℕ} (hij : i < j) (hjL : j + 1 < L) (hkL : k < L)
    (hmid : ¬ (j - i ≤ 100 * N ∧
      ((i ≤ k ∧ 9 * (j - i) ≤ 20 * (k - i) ∧ 2 * (k - i) ≤ j - i) ∨
        (k ≤ j ∧ 9 * (j - i) ≤ 20 * (j - k) ∧ 2 * (j - k) ≤ j - i)))) :
    (k < j ∧ foreF6 N i j k) ∨
      (i < k ∧ k + 2 ≤ L ∧ foreF6 N (L - 2 - j) (L - 2 - i) (L - 2 - k)) ∨ k + 1 = L := by
  unfold foreF6
  by_cases hki : k ≤ i
  · exact Or.inl ⟨by omega, Or.inl (by omega)⟩
  by_cases hkt : k + 1 = L
  · exact Or.inr (Or.inr hkt)
  by_cases hkj : j ≤ k
  · exact Or.inr (Or.inl ⟨by omega, by omega, Or.inl (by omega)⟩)
  by_cases hhalf : 2 * (k - i) ≤ j - i
  · by_cases h20 : 20 * (k - i) ≤ 9 * (j - i)
    · exact Or.inl ⟨by omega, Or.inl (by omega)⟩
    by_cases hbig : 100 * N < j - i
    · exact Or.inl ⟨by omega, Or.inr ⟨by omega, by omega⟩⟩
    · exact absurd ⟨by omega, Or.inl ⟨by omega, by omega, hhalf⟩⟩ hmid
  · by_cases h20 : 20 * (j - k) ≤ 9 * (j - i)
    · exact Or.inr (Or.inl ⟨by omega, by omega, Or.inl (by omega)⟩)
    by_cases hbig : 100 * N < j - i
    · exact Or.inr (Or.inl ⟨by omega, by omega, Or.inr ⟨by omega, by omega⟩⟩)
    · exact absurd ⟨by omega, Or.inr ⟨by omega, by omega, by omega⟩⟩ hmid

/-! ## 4. The node theorem -/

set_option linter.unusedVariables false in
/-- **[FD-CLASS] Witness and classification** (forest.md §2.1 ¶2 and §2.3; deterministic). Template
`SCForestSubNodes.lean` l. 66 with the `may_assume` hypothesis `H_fore_walk` ([FD-WALK]). Source:
"From `w`, follow the tree to `y`, take `f`, then follow the tree and assignment to a pivot `v_k`.
This gives a nonbacktracking walk of length at most `N/2+C_0h` whose first edge is different from both
edges of the ear at `w`" (§2.1 ¶2); "It satisfies the success test by (F2) and the exclusion of (F3)"
(§2.3). -/
theorem fore_class {d : ℕ} (hd : 2 ≤ d) (H_fore_walk : ForeWalkStmt d) : ForeClassStmt d := by
  intro C₀ K₁ C₂ hC₀ hC₂ V _ _ P l hl a ha h hh x y hec hcr hso hK hmid hord hjt
  classical
  have hroot : treeRoot (exH P l) (exX P l) a.1 x ≠ treeRoot (exH P l) (exX P l) a.1 y :=
    fun h' => hso ⟨x, y, rfl, Or.inl h'⟩
  obtain ⟨q, γ, hq, hq1, hq2, hγh, hγnb, hγ2, hγl, hγa, hγb, v, hvl, hγv, z, hz, W, hW⟩ :=
    H_fore_walk V P l hl a ha h hh x y hec hcr hroot
  have hrooted : ∀ u ∈ s(x, y), Rooted (exH P l) (exX P l) u := (Finset.mem_filter.1 hec).2.2.1
  have hxl : a.2 (treeRoot (exH P l) (exX P l) a.1 x) ∈ l :=
    fore_det_owner_mem P l a ha (hrooted x (Sym2.mem_mk_left x y))
  have hyl : a.2 (treeRoot (exH P l) (exX P l) a.1 y) ∈ l :=
    fore_det_owner_mem P l a ha (hrooted y (Sym2.mem_mk_right x y))
  have hpi : pivAt l (ownIdx (exH P l) (exX P l) l a.1 a.2 x) =
      some (a.2 (treeRoot (exH P l) (exX P l) a.1 x)) := piv_get l hxl
  have hpj : pivAt l (ownIdx (exH P l) (exX P l) l a.1 a.2 y) =
      some (a.2 (treeRoot (exH P l) (exX P l) a.1 y)) := piv_get l hyl
  have hpk : pivAt l (pivIdx l v) = some v := piv_get l hvl
  have hkl : pivIdx l v < l.length := pivIdx_lt l hvl
  -- depths and lengths
  have hmin : edgeDepth (exH P l) (exX P l) s(x, y) =
      min (depth (exH P l) (exX P l) x) (depth (exH P l) (exX P l) y) := rfl
  have hK2 : 2 * K₁ * h < depth (exH P l) (exX P l) x + depth (exH P l) (exX P l) y + 3 := by
    have : 2 * K₁ * h = 2 * (K₁ * h) := Nat.mul_assoc 2 K₁ h
    omega
  have hElen : (fdEarSeq P l a x y).length + 1 =
      depth (exH P l) (exX P l) x + depth (exH P l) (exX P l) y + 3 := by
    simp only [fdEarSeq, List.length_append, List.length_reverse, fd_arm_length]
    omega
  obtain ⟨hFBl, hFB⟩ := fore_class_fbase (l := l) (j := ownIdx (exH P l) (exX P l) l a.1 a.2 y)
    (by omega)
  obtain ⟨hRBl, hRB⟩ := fore_class_rbase (l := l) (i := ownIdx (exH P l) (exX P l) l a.1 a.2 x)
    (by omega)
  have hrevF : (fdEarF P l a x y).reverse =
      (l.drop (l.length - 1 - ownIdx (exH P l) (exX P l) l a.1 a.2 y)).reverse ++
        fdEarSeq P l a x y :=
    fd_ear_reverse (exH P l) (exX P l) a.1 x y _
  have hrevR : (fdEarR P l a x y).reverse =
      ((l.reverse.dropLast).drop (ownIdx (exH P l) (exX P l) l a.1 a.2 x)).reverse ++
        (fdEarSeq P l a x y).reverse := by
    rw [show fdEarSeq P l a x y = (fdArm a.1 (depth (exH P l) (exX P l) y) y).reverse ++
        fdArm a.1 (depth (exH P l) (exX P l) x) x from rfl, List.reverse_append,
      List.reverse_reverse]
    exact fd_ear_reverse (exH P l) (exX P l) a.1 y x _
  have hlenF : (fdEarF P l a x y).length =
      depth (exH P l) (exX P l) x + depth (exH P l) (exX P l) y + 3 +
        ownIdx (exH P l) (exX P l) l a.1 a.2 y := by
    have := fd_ear_length (exH P l) (exX P l) a.1 x y
      (l.drop (l.length - 1 - ownIdx (exH P l) (exX P l) l a.1 a.2 y))
    simp only [List.length_drop] at this
    unfold fdEarF
    omega
  have hlenR : (fdEarR P l a x y).length =
      depth (exH P l) (exX P l) x + depth (exH P l) (exX P l) y + 3 +
        (l.length - 2 - ownIdx (exH P l) (exX P l) l a.1 a.2 x) := by
    have := fd_ear_length (exH P l) (exX P l) a.1 y x
      ((l.reverse.dropLast).drop (ownIdx (exH P l) (exX P l) l a.1 a.2 x))
    simp only [List.length_drop, List.length_dropLast, List.length_reverse] at this
    unfold fdEarR
    omega
  -- the walk `W` passes the length bound of `MidTest`
  have hWr : (W.length : ℝ) ≤
      ((depth (exH P l) (exX P l) x + depth (exH P l) (exX P l) y + 3 : ℕ) : ℝ) / 2 + C₂ * h := by
    have hW' : (2 * W.length : ℝ) ≤
        ((depth (exH P l) (exX P l) x + depth (exH P l) (exX P l) y + 3 : ℕ) : ℝ) +
          4 * (h : ℝ) + 4 := by
      exact_mod_cast hW
    have hC₀' : (5 : ℝ) ≤ C₀ := by exact_mod_cast hC₀
    have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
    nlinarith
  -- the forward and reversed conclusions
  have hFwd : ∀ k, k < ownIdx (exH P l) (exX P l) l a.1 a.2 y → pivAt l k = some v →
      foreF6 (depth (exH P l) (exX P l) x + depth (exH P l) (exX P l) y + 3)
        (ownIdx (exH P l) (exX P l) l a.1 a.2 x) (ownIdx (exH P l) (exX P l) l a.1 a.2 y) k →
      FdPassF P C₀ K₁ h l a x y := by
    intro k hkj hk hf
    unfold FdPassF
    exact fore_class_fwd_test P.GS C₀ K₁ h (fdEarF P l a x y) _ (fdEarSeq P l a x y) γ
      (a.2 (treeRoot (exH P l) (exX P l) a.1 y)) (a.2 (treeRoot (exH P l) (exX P l) a.1 x))
      hC₀ hh hrevF hlenF hFBl (by rw [hFB _ le_rfl]; exact hpj)
      (by rw [hFB _ hord.le]; exact hpi) hord hElen hK2 (by omega) hq1 hq2 hγh hγnb hγ2 hγl hγa
      hγb ⟨k, hkj, by rw [hγv, hFB _ hkj.le, hk], hf⟩
  have hRev : ((∃ k, ownIdx (exH P l) (exX P l) l a.1 a.2 x < k ∧ k + 2 ≤ l.length ∧
        pivAt l k = some v ∧
        foreF6 (depth (exH P l) (exX P l) x + depth (exH P l) (exX P l) y + 3)
          (l.length - 2 - ownIdx (exH P l) (exX P l) l a.1 a.2 y)
          (l.length - 2 - ownIdx (exH P l) (exX P l) l a.1 a.2 x) (l.length - 2 - k)) ∨
        l.head? = some v) → FdPassR P C₀ K₁ h l a x y := by
    have hs1 : ((l.reverse.dropLast).drop (ownIdx (exH P l) (exX P l) l a.1 a.2 x)).reverse.length =
        l.length - 2 - ownIdx (exH P l) (exX P l) l a.1 a.2 x + 1 := by
      rw [hRBl]; omega
    have hlt1 : l.length - 2 - ownIdx (exH P l) (exX P l) l a.1 a.2 x <
        l.length - 1 - ownIdx (exH P l) (exX P l) l a.1 a.2 x := by omega
    have hlt2 : l.length - 2 - ownIdx (exH P l) (exX P l) l a.1 a.2 y <
        l.length - 1 - ownIdx (exH P l) (exX P l) l a.1 a.2 x := by omega
    have hiRs : l.length - 2 - ownIdx (exH P l) (exX P l) l a.1 a.2 y <
        l.length - 2 - ownIdx (exH P l) (exX P l) l a.1 a.2 x := by omega
    have hsx : l.length - 2 - (l.length - 2 - ownIdx (exH P l) (exX P l) l a.1 a.2 x) =
        ownIdx (exH P l) (exX P l) l a.1 a.2 x := Nat.sub_sub_self (by omega)
    have hsy : l.length - 2 - (l.length - 2 - ownIdx (exH P l) (exX P l) l a.1 a.2 y) =
        ownIdx (exH P l) (exX P l) l a.1 a.2 y := Nat.sub_sub_self (by omega)
    have hq' : q + 1 < depth (exH P l) (exX P l) x + depth (exH P l) (exX P l) y + 3 := by omega
    have hBs := hRB _ hlt1
    rw [hsx, hpi] at hBs
    have hBi := hRB _ hlt2
    rw [hsy, hpj] at hBi
    intro hc
    have hend : (∃ k, k < l.length - 2 - ownIdx (exH P l) (exX P l) l a.1 a.2 x ∧
        γ.getLast? = ((l.reverse.dropLast).drop (ownIdx (exH P l) (exX P l) l a.1 a.2 x)).reverse[k]? ∧
        foreF6 (depth (exH P l) (exX P l) x + depth (exH P l) (exX P l) y + 3)
          (l.length - 2 - ownIdx (exH P l) (exX P l) l a.1 a.2 y)
          (l.length - 2 - ownIdx (exH P l) (exX P l) l a.1 a.2 x) k) ∨
        ∃ u ∈ l.head?.toFinset, γ.getLast? = some u := by
      rcases hc with ⟨k, hik, hk2, hk, hf⟩ | hv
      · have hk1 : l.length - 2 - k < l.length - 2 - ownIdx (exH P l) (exX P l) l a.1 a.2 x := by
          omega
        have hk3 : l.length - 2 - k < l.length - 1 - ownIdx (exH P l) (exX P l) l a.1 a.2 x := by
          omega
        have hsk : l.length - 2 - (l.length - 2 - k) = k := Nat.sub_sub_self (by omega)
        refine Or.inl ⟨l.length - 2 - k, hk1, ?_, hf⟩
        rw [hγv, hRB _ hk3, hsk, hk]
      · exact Or.inr ⟨v, by rw [Option.mem_toFinset, hv]; rfl, hγv⟩
    exact ⟨hjt, fore_class_rev_test P.GS l.head?.toFinset C₀ K₁ h (fdEarR P l a x y) _
      (fdEarSeq P l a x y) γ
      (a.2 (treeRoot (exH P l) (exX P l) a.1 y)) (a.2 (treeRoot (exH P l) (exX P l) a.1 x))
      hC₀ hh hrevR hlenR hs1 hBs hBi hiRs hElen hK2 hq' hq1 hq2 hγh hγnb hγ2 hγl hγa hγb hend⟩
  -- the case analysis
  have hmid' : ¬ (ownIdx (exH P l) (exX P l) l a.1 a.2 y - ownIdx (exH P l) (exX P l) l a.1 a.2 x ≤
      100 * (depth (exH P l) (exX P l) x + depth (exH P l) (exX P l) y + 3) ∧
      ((ownIdx (exH P l) (exX P l) l a.1 a.2 x ≤ pivIdx l v ∧
          9 * (ownIdx (exH P l) (exX P l) l a.1 a.2 y - ownIdx (exH P l) (exX P l) l a.1 a.2 x) ≤
            20 * (pivIdx l v - ownIdx (exH P l) (exX P l) l a.1 a.2 x) ∧
          2 * (pivIdx l v - ownIdx (exH P l) (exX P l) l a.1 a.2 x) ≤
            ownIdx (exH P l) (exX P l) l a.1 a.2 y - ownIdx (exH P l) (exX P l) l a.1 a.2 x) ∨
        (pivIdx l v ≤ ownIdx (exH P l) (exX P l) l a.1 a.2 y ∧
          9 * (ownIdx (exH P l) (exX P l) l a.1 a.2 y - ownIdx (exH P l) (exX P l) l a.1 a.2 x) ≤
            20 * (ownIdx (exH P l) (exX P l) l a.1 a.2 y - pivIdx l v) ∧
          2 * (ownIdx (exH P l) (exX P l) l a.1 a.2 y - pivIdx l v) ≤
            ownIdx (exH P l) (exX P l) l a.1 a.2 y - ownIdx (exH P l) (exX P l) l a.1 a.2 x))) :=
    fun ⟨h1, h2⟩ => hmid ⟨x, y, rfl, hord, h1, pivIdx l v, v, hpk, h2, z, hz, W, hWr⟩
  rcases fore_class_cases hord hjt hkl hmid' with ⟨hkj, hf⟩ | ⟨hik, hk2, hf⟩ | hkt
  · exact Or.inl (hFwd _ hkj hpk hf)
  · exact Or.inr (hRev (Or.inl ⟨_, hik, hk2, hpk, hf⟩))
  · exact Or.inr (hRev (Or.inr (fore_det_head hvl (by omega))))

end N

/-- The frozen statement of `fore_class` with its `may_assume` hypothesis, under the name requested
by the workflow. -/
theorem fore_class_proof {d : ℕ} (hd : 2 ≤ d) (H_fore_walk : N.ForeWalkStmt d) :
    N.ForeClassStmt d :=
  N.fore_class hd H_fore_walk

end SCForest
end CritFPTAS
