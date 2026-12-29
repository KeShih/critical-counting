import CritFPTAS.d6phiDefs

/-!
# d6phi node `filter_a` (Lemma F (a), unshifted witnesses) — round 1, node prover

Frozen statement: `lean/CritFPTAS/SCPhiNodes.lean:319`, theorem `Filter.filter_a` (v1; the file's
sha256 `0598cc6e…d9a8` equals the frozen copies in `frozen/d6phi/`). Proved here as
`Filter.N.filter_a` (alias `Filter.N.filter_a_proof`): the frozen statement verbatim, preceded by
the one `may_assume` hypothesis `H_filter_splice`, which is the frozen type of
`Filter.filter_splice` (`SCPhiNodes.lean:307`, R04 Lemma C) at the node's own `V`.

Source (R04 §3): "For every unshifted witness (E, L) … with issuing positions `e < l`: (U-a) and
(U-b) hold; for all `p ≤ |E|`, `q ≤ |L|` and every walk κ from `E_p` to `L_q` with `|κ| ≤ D_c`,
`E[0..p] ⋆ κ ⋆ L[0..q]^rev ≠ (v_e, v_{e+1}, …, v_l)`."

## Proof (design log §12.5.4, hint `filter_a`)

Write `e = pos r₁ < l = pos r₂`.
1. **(U-a).** `L = [v_l]` (length 1), or `L` is a nonempty prefix of a genuine leg `B` of `r₂`.
   In the second case, if `|L| ≥ 2` then `L[1]? = B[1]?` and (I1a) for `B` (`1 ≤ l` since `e < l`)
   gives `B[1]? ≠ some v_{l−1}`.
2. **Separation.** The owners differ and the owner of `r₁` is free, so (D2) with (D3) gives
   `e + G₀ + 1 ≤ l` (the other disjunct of (D2) contradicts `e < l`).
3. **(U-b).** `n(E) = 0` for `E = [v_e]`; otherwise `E` is a prefix of a genuine leg `A` of `r₁`
   and `n(E) ≤ n(A)` (`filter_a_natRun_mono`). Off the designated successor slot `n(A) = 0`
   (R04 Lemma A, `filterA_runs`); on it the row is D (`succ_D`), (I2) gives
   `n(A) ≤ s_e − e − β`, and (D4*) at the issuing position `l` of another free word gives
   `s_e ≤ l`. With `β ≥ D_c + 2` and `G₀ ≥ D_c + 1` this is `n(E) + D_c + 2 ≤ l − e`.
4. **Splice.** Apply `H_filter_splice` with `N := X.N`, `D := D_c`: `l ≤ N` from (D3) and
   `span_le`, injectivity from `path_inj`, the heads from `leg_head` and the prefix relation,
   `hLa` = (U-a), `hEb` from (U-b), and `κ ≠ []` from `IsWalk`.

Helpers are `private` and prefixed `filter_a_`.
-/

namespace CritFPTAS.SC.Phi.Filter.N

variable {V : Type*} [DecidableEq V]

/-- The natural run is monotone along prefixes: `n(E) ≤ n(A)` for `E <+: A`. -/
private theorem filter_a_natRun_mono (v : ℕ → V) (N : ℕ) :
    ∀ (E A : List V) (i : ℕ), E <+: A → natRun v N i E ≤ natRun v N i A
  | [], _, _, _ => by simp [natRun]
  | [_], _, _, _ => by simp [natRun]
  | a :: b :: rest, A, i, h => by
      obtain ⟨t, rfl⟩ := h
      have ih := filter_a_natRun_mono v N (b :: rest) (b :: (rest ++ t)) (i + 1) ⟨t, by simp⟩
      have e1 : (a :: b :: rest) ++ t = a :: b :: (rest ++ t) := by simp
      rw [e1]
      by_cases hc : b = v (i + 1) ∧ i + 1 ≤ N
      · have h1 : natRun v N i (a :: b :: rest) = natRun v N (i + 1) (b :: rest) + 1 := by
          simp only [natRun]; rw [if_pos hc]
        have h2 : natRun v N i (a :: b :: (rest ++ t)) =
            natRun v N (i + 1) (b :: (rest ++ t)) + 1 := by
          simp only [natRun]; rw [if_pos hc]
        rw [h1, h2]
        omega
      · have h1 : natRun v N i (a :: b :: rest) = 0 := by
          simp only [natRun]; rw [if_neg hc]
        rw [h1]
        exact Nat.zero_le _

/-- A leg prefix (or the issuer itself) starts at the issuer (`leg_head`). -/
private theorem filter_a_head (X : FGeom V) {Dc G0 β : ℕ} (hX : X.FFacts Dc G0 β) (r : X.Row)
    (E : List V) (h : X.IsLegPrefix r E) : E.head? = some (X.v (X.pos r)) := by
  rcases h with rfl | ⟨A, hA, ⟨t, rfl⟩, hne⟩
  · rfl
  · have hh := hX.leg_head r (E ++ t) hA
    cases E with
    | nil => exact absurd rfl hne
    | cons x xs => simpa using hh

/-- **(U-a)**: the later prefix does not start on its predecessor edge (I1a). -/
private theorem filter_a_Ua (X : FGeom V) {Dc G0 β : ℕ} (hX : X.FFacts Dc G0 β) (r₂ : X.Row)
    (L : List V) (hpos : 1 ≤ X.pos r₂) (hL : X.IsLegPrefix r₂ L) :
    L.length ≤ 1 ∨ L[1]? ≠ some (X.v (X.pos r₂ - 1)) := by
  rcases hL with rfl | ⟨B, hB, ⟨t, rfl⟩, -⟩
  · left; simp
  · by_cases h1 : L.length ≤ 1
    · exact Or.inl h1
    · right
      have h := hX.i1a r₂ (L ++ t) hB hpos
      rwa [List.getElem?_append_left (by omega)] at h

/-- **(U-b)**: the earlier prefix does not follow the backbone for `l − e − D_c − 1` steps. -/
private theorem filter_a_Ub (X : FGeom V) {Dc G0 β : ℕ} (hX : X.FFacts Dc G0 β) (r₁ r₂ : X.Row)
    (E : List V) (hne : X.owner r₁ ≠ X.owner r₂) (hlt : X.pos r₁ < X.pos r₂)
    (hE : X.IsLegPrefix r₁ E) : X.nrun r₁ E + Dc + 2 ≤ X.pos r₂ - X.pos r₁ := by
  have hsep : X.pos r₁ + G0 + 1 ≤ X.pos r₂ := by
    have h3a := hX.d3 r₁
    have h3b := hX.d3 r₂
    rcases hX.d2 (X.owner r₁) (X.owner r₂) hne (hX.d3_free r₁) with h | h <;> omega
  have hG0 := hX.c_G0
  have hβ := hX.c_β
  rcases hE with rfl | ⟨A, hA, hpre, -⟩
  · have h0 : X.nrun r₁ [X.v (X.pos r₁)] = 0 := by simp [FGeom.nrun, natRun]
    omega
  · have hmono : X.nrun r₁ E ≤ X.nrun r₁ A := filter_a_natRun_mono X.v X.N E A (X.pos r₁) hpre
    by_cases hs : A ∈ X.succSlot r₁
    · have hD := hX.succ_D r₁ A hs
      have hi2 := hX.i2 r₁ A hs
      have hstop := hX.d4_issue r₁ r₂ hD (Ne.symm hne) hlt
      omega
    · have h0 := (filterA_runs X hX r₁ A hA).1 hs
      omega

/-- **Lemma F (a) — unshifted** (R04 §3: "For every unshifted witness (E, L) … with issuing positions
`e < l`: (U-a) and (U-b) hold; for all `p ≤ |E|`, `q ≤ |L|` and every walk κ from `E_p` to `L_q`
with `|κ| ≤ D_c`, `E[0..p] ⋆ κ ⋆ L[0..q]^rev ≠ (v_e, v_{e+1}, …, v_l)`"). Node form: the frozen
statement, preceded by `H_filter_splice` (the frozen R04 Lemma C at `V`). -/
theorem filter_a
    (H_filter_splice : ∀ (v : ℕ → V) (N e l D : ℕ) (E L κ : List V) (p q : ℕ), e < l → l ≤ N →
      (∀ k k', k ≤ N → k' ≤ N → v k = v k' → k = k') → E.head? = some (v e) →
      L.head? = some (v l) → (L.length ≤ 1 ∨ L[1]? ≠ some (v (l - 1))) →
      natRun v N e E + D + 1 ≤ l - e → p < E.length → q < L.length → κ.head? = E[p]? →
      κ.getLast? = L[q]? → κ ≠ [] → κ.length ≤ D + 1 → splice E κ L p q ≠ natRoute v e l)
    (X : FGeom V) {Dc G0 β : ℕ} (hX : X.FFacts Dc G0 β) (r₁ r₂ : X.Row) (E L : List V)
    (hw : X.IsUnW Dc r₁ r₂ E L) (hlt : X.pos r₁ < X.pos r₂) :
    X.Fun Dc r₁ r₂ E L ∧ ∀ p q (κ : List V), p < E.length → q < L.length → IsWalk X.G κ →
      κ.head? = E[p]? → κ.getLast? = L[q]? → κ.length ≤ Dc + 1 →
        splice E κ L p q ≠ natRoute X.v (X.pos r₁) (X.pos r₂) := by
  obtain ⟨hne, -, -, -, hE, hL, -⟩ := hw
  have hUa := filter_a_Ua X hX r₂ L (by omega) hL
  have hUb := filter_a_Ub X hX r₁ r₂ E hne hlt hE
  refine ⟨⟨hUa, hUb⟩, fun p q κ hp hq hκ hκ0 hκ1 hκl => ?_⟩
  have hlN : X.pos r₂ ≤ X.N := le_trans (hX.d3 r₂).2 (hX.span_le _)
  have hEb : natRun X.v X.N (X.pos r₁) E + Dc + 1 ≤ X.pos r₂ - X.pos r₁ := by
    have h' : X.nrun r₁ E = natRun X.v X.N (X.pos r₁) E := rfl
    omega
  exact H_filter_splice X.v X.N (X.pos r₁) (X.pos r₂) Dc E L κ p q hlt hlN hX.path_inj
    (filter_a_head X hX r₁ E hE) (filter_a_head X hX r₂ L hL) hUa hEb hp hq hκ0 hκ1 hκ.1 hκl

/-- The node theorem under the task's name (`filter_a_proof`); identical to `filter_a`. -/
theorem filter_a_proof
    (H_filter_splice : ∀ (v : ℕ → V) (N e l D : ℕ) (E L κ : List V) (p q : ℕ), e < l → l ≤ N →
      (∀ k k', k ≤ N → k' ≤ N → v k = v k' → k = k') → E.head? = some (v e) →
      L.head? = some (v l) → (L.length ≤ 1 ∨ L[1]? ≠ some (v (l - 1))) →
      natRun v N e E + D + 1 ≤ l - e → p < E.length → q < L.length → κ.head? = E[p]? →
      κ.getLast? = L[q]? → κ ≠ [] → κ.length ≤ D + 1 → splice E κ L p q ≠ natRoute v e l)
    (X : FGeom V) {Dc G0 β : ℕ} (hX : X.FFacts Dc G0 β) (r₁ r₂ : X.Row) (E L : List V)
    (hw : X.IsUnW Dc r₁ r₂ E L) (hlt : X.pos r₁ < X.pos r₂) :
    X.Fun Dc r₁ r₂ E L ∧ ∀ p q (κ : List V), p < E.length → q < L.length → IsWalk X.G κ →
      κ.head? = E[p]? → κ.getLast? = L[q]? → κ.length ≤ Dc + 1 →
        splice E κ L p q ≠ natRoute X.v (X.pos r₁) (X.pos r₂) :=
  filter_a H_filter_splice X hX r₁ r₂ E L hw hlt

end CritFPTAS.SC.Phi.Filter.N
