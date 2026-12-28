import CritFPTAS.LinOracleTDil

/-!
# SPEC-LINORACLE, part 3: from real unit data to an admissible rational product

Design: `formalization/reports/LO-design.md` (part B, nodes B4 and the B3 assembly).

* **B4 `repOfKeys`** — the product on width `r` whose entries are `(κ, FA κ, FL κ, FD κ)` for the
  entries `(κ, _)` of the objective `o` (one entry per entry of `o`; keys not in `o` read `0`,
  and `valT` never queries them).  Proved: `mat_repOfKeys`, `valT_repOfKeys`,
  `admissible_repOfKeys`, `size_repOfKeys_le`.
* **B3 `exists_ratRep_close`** (assembled from B3.1–B3.4 and the intertwining lemmas): every real
  unit key-space datum `(u, v, M)` on a finite coordinate space `EuclideanSpace ℝ ι` is matched by
  an admissible product `c` whose value equals the value of real unit data `(u', v', M')` that are
  `1/K`-close to `(u, v, M)`, with `size c ≤ loRepSize (size o) m |ι| K`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS

namespace LOT

open Finset Matrix
open scoped RealInnerProductSpace
open CriticalCounting.Ising.Cost (sizeQ)

section RepOfKeys

variable {V : Type*} [DecidableEq V] {d : ℕ}

/-- **B4: the product with one certified entry per entry of `o`.** -/
def repOfKeys (o : ObjRepT V d) (r : ℕ) (FA FL : TKey V d → Matrix (Fin r) (Fin r) ℚ)
    (FD : TKey V d → Fin r → ℚ) (uq vq : Fin r → ℚ) : CPRepT V d :=
  ⟨r, o.ent.map fun e => ⟨e.1, FA e.1, FL e.1, FD e.1⟩, uq, vq⟩

variable (o : ObjRepT V d) (r : ℕ) (FA FL : TKey V d → Matrix (Fin r) (Fin r) ℚ)
  (FD : TKey V d → Fin r → ℚ) (uq vq : Fin r → ℚ)

/-- The matrix of an entry key of `o` is `FA` of that key. -/
theorem mat_repOfKeys (i : Fin o.ent.length) :
    (repOfKeys o r FA FL FD uq vq).mat (o.ent.get i).1 = FA (o.ent.get i).1 := by
  rw [mat_eq_getD]
  show (((o.ent.map fun e => (⟨e.1, FA e.1, FL e.1, FD e.1⟩ : CEntry V d r)).find?
      fun e => decide (e.key = (o.ent.get i).1)).map CEntry.A).getD 0 = _
  rw [List.find?_map]
  have hex : (o.ent.find? fun e => decide (e.1 = (o.ent.get i).1)).isSome := by
    rw [List.find?_isSome]
    exact ⟨o.ent.get i, List.get_mem _ _, by simp⟩
  obtain ⟨e', he'⟩ := Option.isSome_iff_exists.1 hex
  have hk := List.find?_some he'
  simp only [decide_eq_true_eq] at hk
  have he'' : (o.ent.find? ((fun e => decide (e.key = (o.ent.get i).1)) ∘
      fun e => (⟨e.1, FA e.1, FL e.1, FD e.1⟩ : CEntry V d r))) = some e' := he'
  rw [he'']
  simp [hk]

/-- **The value of `repOfKeys` is that of the key family `ratOp ∘ FA`.** -/
theorem valT_repOfKeys (t : ℕ) :
    o.valT t (repOfKeys o r FA FL FD uq vq).ops (ratVec (repOfKeys o r FA FL FD uq vq).u)
        (ratVec (repOfKeys o r FA FL FD uq vq).v) =
      o.valT t (fun κ => ratOp (FA κ)) (ratVec uq) (ratVec vq) :=
  valT_congr_keys o t _ _ fun i => by
    show ratOp ((repOfKeys o r FA FL FD uq vq).mat (o.ent.get i).1) = ratOp (FA (o.ent.get i).1)
    rw [mat_repOfKeys]
    rfl

/-- **Admissibility of `repOfKeys`.** -/
theorem admissible_repOfKeys (hu : ∑ i, uq i ^ 2 ≤ 1) (hv : ∑ i, vq i ^ 2 ≤ 1)
    (hc : ∀ κ, ContrCert (FA κ) (FL κ) (FD κ)) : (repOfKeys o r FA FL FD uq vq).Admissible := by
  refine ⟨hu, hv, fun e he => ?_⟩
  change e ∈ o.ent.map (fun e => (⟨e.1, FA e.1, FL e.1, FD e.1⟩ : CEntry V d r)) at he
  obtain ⟨e', -, rfl⟩ := List.mem_map.1 he
  exact hc e'.1

/-- **Size of `repOfKeys`**: if every stored rational has bit length `≤ β`, then
`size ≤ size o + (m+1)(r+1)²(3β+1)`. -/
theorem size_repOfKeys_le {β : ℕ}
    (hA : ∀ κ a b, sizeQ (FA κ a b) ≤ β ∧ sizeQ (FL κ a b) ≤ β) (hD : ∀ κ a, sizeQ (FD κ a) ≤ β)
    (hu : ∀ a, sizeQ (uq a) ≤ β) (hv : ∀ a, sizeQ (vq a) ≤ β) :
    (repOfKeys o r FA FL FD uq vq).size ≤ o.size + (o.ent.length + 1) * (r + 1) ^ 2 * (3 * β + 1) := by
  set m := o.ent.length
  have hent : ∀ κ : TKey V d, (⟨κ, FA κ, FL κ, FD κ⟩ : CEntry V d r).size ≤
      κ.size + (r * (r * (2 * β)) + r * β) := by
    intro κ
    show κ.size + ∑ i, ∑ j, (sizeQ (FA κ i j) + sizeQ (FL κ i j)) + ∑ i, sizeQ (FD κ i) ≤ _
    have h1 : ∑ i : Fin r, ∑ j : Fin r, (sizeQ (FA κ i j) + sizeQ (FL κ i j)) ≤ r * (r * (2 * β)) := by
      calc ∑ i : Fin r, ∑ j : Fin r, (sizeQ (FA κ i j) + sizeQ (FL κ i j))
          ≤ ∑ _i : Fin r, ∑ _j : Fin r, 2 * β := Finset.sum_le_sum fun i _ =>
            Finset.sum_le_sum fun j _ => by have := hA κ i j; omega
        _ = r * (r * (2 * β)) := by simp
    have h2 : ∑ i : Fin r, sizeQ (FD κ i) ≤ r * β := by
      calc ∑ i : Fin r, sizeQ (FD κ i) ≤ ∑ _i : Fin r, β := Finset.sum_le_sum fun i _ => hD κ i
        _ = r * β := by simp
    omega
  have hsum : ((o.ent.map fun e => (⟨e.1, FA e.1, FL e.1, FD e.1⟩ : CEntry V d r)).map
      CEntry.size).sum ≤ (o.ent.map fun e => e.1.size).sum + m * (r * (r * (2 * β)) + r * β) := by
    rw [List.map_map]
    have h1 : (o.ent.map (CEntry.size ∘ fun e => (⟨e.1, FA e.1, FL e.1, FD e.1⟩ : CEntry V d r))).sum
        ≤ (o.ent.map fun e => e.1.size + (r * (r * (2 * β)) + r * β)).sum :=
      List.sum_le_sum fun e _ => hent e.1
    have h2 : (o.ent.map fun e => e.1.size + (r * (r * (2 * β)) + r * β)).sum =
        (o.ent.map fun e => e.1.size).sum + m * (r * (r * (2 * β)) + r * β) := by
      rw [List.sum_map_add, List.map_const', List.sum_replicate, smul_eq_mul]
    omega
  have hkeys : (o.ent.map fun e => e.1.size).sum ≤ o.size := by
    have : (o.ent.map fun e => e.1.size).sum ≤
        (o.ent.map fun e => e.1.size + ∑ i, ∑ j, sizeQ (e.2 i j)).sum :=
      List.sum_le_sum fun e _ => Nat.le_add_right _ _
    unfold ObjRepT.size
    omega
  have huv : ∑ i : Fin r, (sizeQ (uq i) + sizeQ (vq i)) ≤ r * (2 * β) := by
    calc ∑ i : Fin r, (sizeQ (uq i) + sizeQ (vq i)) ≤ ∑ _i : Fin r, 2 * β :=
          Finset.sum_le_sum fun i _ => by have := hu i; have := hv i; omega
      _ = r * (2 * β) := by simp
  show r + (o.ent.map fun e => (⟨e.1, FA e.1, FL e.1, FD e.1⟩ : CEntry V d r)).length +
      ((o.ent.map fun e => (⟨e.1, FA e.1, FL e.1, FD e.1⟩ : CEntry V d r)).map CEntry.size).sum +
      ∑ i, (sizeQ (uq i) + sizeQ (vq i)) ≤ _
  rw [List.length_map]
  have hbig : r + m + m * (r * (r * (2 * β)) + r * β) + r * (2 * β) ≤
      (m + 1) * (r + 1) ^ 2 * (3 * β + 1) := by
    have e1 : (m + 1) * (r + 1) ^ 2 * (3 * β + 1) =
        (m + 1) * (r + 1) ^ 2 * (3 * β) + (m + 1) * (r + 1) ^ 2 := by ring
    have h1 : r + m ≤ (m + 1) * (r + 1) ^ 2 := by
      have h0 : (m + 1) * (r + 1) ≤ (m + 1) * (r + 1) ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) _)
      have h00 : r + m ≤ (m + 1) * (r + 1) := by ring_nf; omega
      omega
    have h2 : m * (r * (r * (2 * β)) + r * β) + r * (2 * β) ≤ (m + 1) * (r + 1) ^ 2 * (3 * β) := by
      nlinarith [Nat.zero_le (m * r * β), Nat.zero_le (r * β), Nat.zero_le (m * r * r * β)]
    omega
  omega

end RepOfKeys

/-- **The size bound of B3**: `S + (m+1)(r'+1)²(3β+1)` with width `r' = n + (n + n²)` (the
dilation index) and `β = bitB n K`. -/
def loRepSize (S m n K : ℕ) : ℕ := S + (m + 1) * (n + (n + n * n) + 1) ^ 2 * (3 * bitB n K + 1)

theorem two_le_bitB (n K : ℕ) : 2 ≤ bitB n K := by unfold bitB bitBN; omega

section Close

variable {V : Type*} [DecidableEq V] {d : ℕ}

/-- **B3 (assembled from B3.1–B3.4, B4 and the intertwining lemmas): rational approximation of
real unit data.**  For every real unit key-space datum `(u, v, M)` on `EuclideanSpace ℝ ι` and every
`K ≥ 1` there is an **admissible** product `c` (width `|DilIdx ι| = n + n + n²`, one certified entry
per entry of `o`) and real unit data `(u', v', M')` within `1/K` of `(u, v, M)` (endpoints and every
key operator, in norm) whose value equals the value of `c`; and
`size c ≤ loRepSize (size o) m n K` (`n = |ι|`, `m` = number of entries of `o`). -/
theorem exists_ratRep_close (o : ObjRepT V d) (t : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι]
    {u v : EuclideanSpace ℝ ι} {M : TKey V d → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι}
    (hU : UnitData u v M) {K : ℕ} (hK : 1 ≤ K) :
    ∃ (c : CPRepT V d) (u' v' : EuclideanSpace ℝ ι)
      (M' : TKey V d → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι),
      c.Admissible ∧ UnitData u' v' M' ∧ ‖u - u'‖ ≤ 1 / K ∧ ‖v - v'‖ ≤ 1 / K ∧
      (∀ κ, ‖M κ - M' κ‖ ≤ 1 / K) ∧
      o.valT t c.ops (ratVec c.u) (ratVec c.v) = o.valT t M' u' v' ∧
      c.size ≤ loRepSize o.size o.ent.length (Fintype.card ι) K := by
  choose A X hdd hAT hA1 hsz hszD using fun κ => exists_certDil (M κ) (hU.2.2 κ) hK
  obtain ⟨xu, hxu2, hxu, hszu⟩ := exists_vecRound u hU.1 hK
  obtain ⟨xv, hxv2, hxv, hszv⟩ := exists_vecRound v hU.2.1 hK
  let e := Fintype.equivFin (DilIdx ι)
  have hβ := two_le_bitB (Fintype.card ι) K
  have hvec : ∀ x : ι → ℚ, (∀ i, sizeQ (x i) ≤ bitB (Fintype.card ι) K) →
      ∀ a, sizeQ (reV e (dilVec x) a) ≤ bitB (Fintype.card ι) K := by
    intro x hx a
    rw [reV_apply]
    rcases e.symm a with i | b
    · exact hx i
    · show sizeQ 0 ≤ _
      rw [CriticalCounting.Ising.Cost.sizeQ_zero]; omega
  refine ⟨repOfKeys o (Fintype.card (DilIdx ι)) (fun κ => reM e (dilMat (A κ) (X κ)))
      (fun κ => reM e (dilL (dilQ (A κ) (X κ)))) (fun κ => dilD (dilQ (A κ) (X κ)) ∘ e.symm)
      (reV e (dilVec xu)) (reV e (dilVec xv)), ratVecI xu, ratVecI xv, fun κ => ratOpI (A κ),
    ?_, ⟨norm_ratVecI_le_one hxu2, norm_ratVecI_le_one hxv2, hA1⟩, hxu, hxv, hAT, ?_, ?_⟩
  · refine admissible_repOfKeys _ _ _ _ _ _ _ ?_ ?_ fun κ => contrCert_reM e
      (contrCertI_dil _ _ (hdd κ))
    · rw [sum_sq_reV, sum_sq_dilVec]; exact hxu2
    · rw [sum_sq_reV, sum_sq_dilVec]; exact hxv2
  · have h1 : o.valT t (fun κ => ratOp (reM e (dilMat (A κ) (X κ))))
          (ratVec (reV e (dilVec xu))) (ratVec (reV e (dilVec xv))) =
        o.valT t (fun κ => ratOpI (dilMat (A κ) (X κ))) (ratVecI (dilVec xu))
          (ratVecI (dilVec xv)) :=
      valT_intertwine o t (pullE e) (fun κ => pullE_comm e (dilMat (A κ) (X κ)))
        (pullE_vec e (dilVec xu)) (inner_reV e (dilVec xv))
    have h2 : o.valT t (fun κ => ratOpI (dilMat (A κ) (X κ))) (ratVecI (dilVec xu))
          (ratVecI (dilVec xv)) = o.valT t (fun κ => ratOpI (A κ)) (ratVecI xu) (ratVecI xv) :=
      valT_intertwine o t (dilProj (ι := ι)) (fun κ => dilProj_comm (A κ) (X κ)) (dilProj_vec xu)
        (inner_dilVec xv)
    rw [valT_repOfKeys]
    exact h1.trans h2
  · refine (size_repOfKeys_le o _ _ _ _ _ _ (β := bitB (Fintype.card ι) K)
      (fun κ a b => by rw [reM_apply, reM_apply]; exact hsz κ (e.symm a) (e.symm b))
      (fun κ a => by rw [Function.comp_apply]; exact hszD κ (e.symm a))
      (hvec xu hszu) (hvec xv hszv)).trans ?_
    unfold loRepSize
    rw [card_dilIdx]

end Close

end LOT

end CritFPTAS
