import CritFPTAS.Basic

/-!
# Histories of the ordered deletion walk and abstract deletion trees

Source: `proof/algorithm.md` §1, `paper/parts/ratios.tex` §1.

A raw letter is a pair `(π, i)`: an order `π` of the `d` forward slots and a selected position `i`.
A history of length `t` is a word of `t` letters; we store the most recent letter at index `0`, so
extension is `Fin.cons`. Each history of length `t` has mass `(d!·d)^{-t}`; the measure `μ_t` is
the restriction of this mass to live histories and is never renormalized.

A `DeletionTree` abstracts exactly what the stability lemma uses: a prefix-closed set of live
histories that dies by depth `N`, vacancies `z ∈ (0,1]` on live histories, and the recurrence (A1)
`1/z = 1 + (dq)^{-1} ∏_j (z_j/q)` for every order `π` (with `z_j = 1` at a failed child).
`CritFPTAS.Process` shows that the concrete walk on a graph is a `DeletionTree`.
-/

namespace CritFPTAS

/-- Raw letters: an order of the forward slots and a selected position. -/
abbrev Letter (d : ℕ) := Equiv.Perm (Fin d) × Fin d

/-- Histories of length `t`, most recent letter first. -/
abbrev Word (d t : ℕ) := Fin t → Letter d

/-- Extend a history by a new letter. -/
def ext {d t : ℕ} (w : Word d t) (ℓ : Letter d) : Word d (t + 1) := Fin.cons ℓ w

/-- The empty history. -/
def hroot (d : ℕ) : Word d 0 := Fin.elim0

/-- Mass `(d!·d)^{-t}` of a single history of length `t`. -/
noncomputable def mass (d t : ℕ) : ℝ := (((d.factorial * d : ℕ) : ℝ)⁻¹) ^ t

/-- Real functions on histories of all lengths (predictions, weights). -/
abbrev Fn (d : ℕ) := ∀ t : ℕ, Word d t → ℝ

/-- Positive step factors `b(P, π, i)` on moves. -/
abbrev Factor (d : ℕ) := ∀ t : ℕ, Word d t → Letter d → ℝ

open Classical in
/-- Abstract deletion tree: the data used by the stability lemma. -/
structure DeletionTree (d N : ℕ) where
  live : ∀ {t : ℕ}, Word d t → Prop
  live_root : live (hroot d)
  live_of_ext : ∀ {t : ℕ} (w : Word d t) (ℓ : Letter d), live (ext w ℓ) → live w
  not_live_N : ∀ w : Word d N, ¬ live w
  z : ∀ {t : ℕ}, Word d t → ℝ
  z_pos : ∀ {t : ℕ} (w : Word d t), live w → 0 < z w
  z_le_one : ∀ {t : ℕ} (w : Word d t), live w → z w ≤ 1
  recurrence : ∀ {t : ℕ} (w : Word d t), live w → ∀ π : Equiv.Perm (Fin d),
    1 / z w = 1 + 1 / ((d : ℝ) * qd d) *
      ∏ j : Fin d, ((if live (ext w (π, j)) then z (ext w (π, j)) else 1) / qd d)

namespace DeletionTree

variable {d N : ℕ} (T : DeletionTree d N)

open Classical in
/-- Vacancy at the child in position `j` of the order `π`, equal to `1` at a failure. -/
noncomputable def zc {t : ℕ} (w : Word d t) (π : Equiv.Perm (Fin d)) (j : Fin d) : ℝ :=
  if T.live (ext w (π, j)) then T.z (ext w (π, j)) else 1

/-- `B_i = ∏_{j ≥ i} z_j / q` (paper eq:reverse). -/
noncomputable def Bw {t : ℕ} (w : Word d t) (π : Equiv.Perm (Fin d)) (i : Fin d) : ℝ :=
  ∏ j ∈ Finset.univ.filter (fun j => i ≤ j), T.zc w π j / qd d

open Classical in
/-- Squared `L²(μ_t)` norm of `f` restricted to live histories of length `t`. -/
noncomputable def levelNormSq (f : Fn d) (t : ℕ) : ℝ :=
  ∑ w : Word d t, if T.live w then mass d t * (f t w) ^ 2 else 0

/-- No live history has length `≥ N`. -/
theorem not_live_of_le {t : ℕ} (ht : N ≤ t) (w : Word d t) : ¬ T.live w := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  clear ht
  induction k with
  | zero => exact T.not_live_N w
  | succ k ih =>
    intro hw
    apply ih (Fin.tail w)
    apply T.live_of_ext (Fin.tail w) (w 0)
    have hext : ext (Fin.tail w) (w 0) = w := Fin.cons_self_tail w
    rw [hext]
    exact hw

theorem zc_pos {t : ℕ} (w : Word d t) (π : Equiv.Perm (Fin d)) (j : Fin d) : 0 < T.zc w π j := by
  unfold zc
  split_ifs with h
  · exact T.z_pos _ h
  · exact one_pos

theorem zc_le_one {t : ℕ} (w : Word d t) (π : Equiv.Perm (Fin d)) (j : Fin d) :
    T.zc w π j ≤ 1 := by
  unfold zc
  split_ifs with h
  · exact T.z_le_one _ h
  · exact le_rfl

theorem Bw_le (hd : 2 ≤ d) {t : ℕ} (w : Word d t) (π : Equiv.Perm (Fin d)) (i : Fin d) :
    |T.Bw w π i| ≤ (qd d)⁻¹ ^ d := by
  have hq := qd_pos hd
  have hq1 := qd_lt_one hd
  have hinv : 1 ≤ (qd d)⁻¹ := (one_le_inv₀ hq).mpr hq1.le
  have hnn : ∀ j, 0 ≤ T.zc w π j / qd d := fun j => div_nonneg (T.zc_pos w π j).le hq.le
  unfold Bw
  rw [abs_of_nonneg (Finset.prod_nonneg fun j _ => hnn j)]
  calc ∏ j ∈ Finset.univ.filter (fun j => i ≤ j), T.zc w π j / qd d
      ≤ ∏ _j ∈ Finset.univ.filter (fun j => i ≤ j), (qd d)⁻¹ := by
        apply Finset.prod_le_prod₀
        · intro j _
          exact hnn j
        · intro j _
          rw [div_eq_mul_inv]
          calc T.zc w π j * (qd d)⁻¹ ≤ 1 * (qd d)⁻¹ := by
                gcongr
                exact T.zc_le_one w π j
            _ = (qd d)⁻¹ := one_mul _
    _ = (qd d)⁻¹ ^ (Finset.univ.filter (fun j => i ≤ j)).card := Finset.prod_const _
    _ ≤ (qd d)⁻¹ ^ d := by
        apply pow_le_pow_right₀ hinv
        calc (Finset.univ.filter (fun j => i ≤ j)).card ≤ (Finset.univ : Finset (Fin d)).card :=
              Finset.card_filter_le _ _
          _ = d := by simp

end DeletionTree

end CritFPTAS
