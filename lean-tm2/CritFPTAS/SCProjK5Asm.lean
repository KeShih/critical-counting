import CritFPTAS.SCProjK5Chain
-- PROMOTED (SC-PROJECTION, obligation scproj, 2026-12-23): verbatim copy of the probe module
-- `ProbeK5Assembly.lean` (sha256 e7fa91399b649b99e208be58502354be3ad7c542ada375c2feebfc2c48f6822c), namespace changed to `CritFPTAS.SC.Proj.K5` (K5-VERDICT §8 item 2,
-- LAYOUT-VERDICT §6.1; REUSE FIRST). Proof bodies unchanged.

/-!
# Probe K5, part (c): assembly of (K5) from (K4), with the transfer bound as the one hypothesis

Probe module (outside the root `CritFPTAS.lean`; not part of the delivered main line).
Status: **FORMAL-COND**. The single non-arithmetic hypothesis is the per-block transfer bound of
(K1), `|A_s| ≤ d^{-αL}` (`proof/projection.md:29`, "… `|A_s| ≤ d^{-αL}`"), applied at the hatted real
shell probabilities (`projection.md:79`, "The transfer estimate bounds `Q_a`"). The chain term is
taken in the form proved unconditionally by `ProbeK5.k5_tree_chain_hat`
(`|t_x - t̂_x| ≤ K d^{-α l}` with `K = C/√b`).

Sources for the remaining hypotheses (all elementary):
* (K4) `projection.md:72-75`: `U = (t_x - t̂_x) V_u + Q_a (p V_{par(a)} - σ_a)`; `Q_a` is the product of
  the transfers of the `l/L` blocks from `x` to `a`.
* `projection.md:69`: `a` is the **last** block boundary with `1 + l ≤ (1-ω) g - 4B - 4`, `l` a
  multiple of `L`; hence `1 + (l + L) > (1-ω) g - 4B - 4` (hypothesis `hlast`).
* `projection.md:69` (bounded `g`): no positive multiple of `L` fits, so
  `1 + L > (1-ω) g - 4B - 4`; there `U = Y_{u,x} - (p - t_x) V_u = t_x V_u - σ_x`, `|U| ≤ 1`.
* Spins and probabilities lie in `[0,1]`: `|V_u| ≤ 1`, `|p V_{par(a)} - σ_a| ≤ 1`.

Conclusion: `|U| ≤ (K+1) d^{α(4B+5+L)} d^{-α(1-ω) g}`, i.e. (K5) with `C_α = (K+1) d^{α(4B+5+L)}`,
independent of `g`, `ω`, the graph, pins, cap and layout. (The nonswitch case is `U = 0`.)
-/

noncomputable section

open Finset Real

namespace CritFPTAS.SC.Proj.K5

variable {d : ℕ}

lemma rpow_shift_le (hd : 2 ≤ d) {α ω g : ℝ} (hα : 0 ≤ α) {B L l : ℝ}
    (hlast : (1 - ω) * g - 4 * B - 4 < 1 + (l + L)) :
    (d : ℝ) ^ (-(α * l)) ≤ (d : ℝ) ^ (α * (4 * B + 5 + L)) * (d : ℝ) ^ (-(α * (1 - ω) * g)) := by
  have hd1 : (1 : ℝ) ≤ d := by have : (2 : ℝ) ≤ d := by exact_mod_cast hd
                               linarith
  have hd0 : (0 : ℝ) < d := by linarith
  rw [← rpow_add hd0]
  apply rpow_le_rpow_of_exponent_le hd1
  have : 0 ≤ α * (l - ((1 - ω) * g - 4 * B - 5 - L)) := mul_nonneg hα (by linarith)
  nlinarith

/-- `|Q_a| ≤ d^{-α l}` from the per-block (K1) bound, `l = nb · L`. -/
lemma transfer_prod_le (hd : 2 ≤ d) {α : ℝ} (L nb : ℕ) (A : ℕ → ℝ)
    (hK1 : ∀ m, m < nb → |A m| ≤ (d : ℝ) ^ (-(α * L))) :
    |∏ m ∈ range nb, A m| ≤ (d : ℝ) ^ (-(α * ((nb * L : ℕ) : ℝ))) := by
  have hd0 : (0 : ℝ) ≤ d := by positivity
  rw [abs_prod]
  calc ∏ m ∈ range nb, |A m| ≤ ∏ _m ∈ range nb, (d : ℝ) ^ (-(α * L)) :=
        prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun m hm => hK1 m (mem_range.1 hm))
    _ = ((d : ℝ) ^ (-(α * L))) ^ nb := by rw [prod_const, card_range]
    _ = (d : ℝ) ^ (-(α * ((nb * L : ℕ) : ℝ))) := by
        rw [← rpow_natCast, ← rpow_mul hd0]
        congr 1; push_cast; ring

/-- **(K5), switch case** [FORMAL-COND on the (K1) per-block transfer bound `hK1`]. -/
theorem k5_switch (hd : 2 ≤ d) {α ω g K : ℝ} (hα : 0 ≤ α) (hK : 0 ≤ K) (L B nb : ℕ)
    (hlast : (1 - ω) * g - 4 * B - 4 < 1 + (((nb * L : ℕ) : ℝ) + L))
    (tx tx' Vu pVpar σa : ℝ) (A : ℕ → ℝ)
    (hchain : |tx - tx'| ≤ K * (d : ℝ) ^ (-(α * ((nb * L : ℕ) : ℝ))))
    (hK1 : ∀ m, m < nb → |A m| ≤ (d : ℝ) ^ (-(α * L)))
    (hV : |Vu| ≤ 1) (hσ : |pVpar - σa| ≤ 1) :
    |(tx - tx') * Vu + (∏ m ∈ range nb, A m) * (pVpar - σa)|
      ≤ (K + 1) * (d : ℝ) ^ (α * (4 * B + 5 + L)) * (d : ℝ) ^ (-(α * (1 - ω) * g)) := by
  set E := (d : ℝ) ^ (-(α * ((nb * L : ℕ) : ℝ))) with hE
  have hE0 : 0 ≤ E := by positivity
  have hQ := transfer_prod_le hd L nb A hK1
  have hshift := rpow_shift_le hd hα hlast (B := (B : ℝ)) (L := (L : ℝ))
  have h1 : |(tx - tx') * Vu| ≤ K * E := by
    rw [abs_mul]
    calc |tx - tx'| * |Vu| ≤ (K * E) * 1 :=
          mul_le_mul hchain hV (abs_nonneg _) (by positivity)
      _ = K * E := by ring
  have h2 : |(∏ m ∈ range nb, A m) * (pVpar - σa)| ≤ E := by
    rw [abs_mul]
    calc |∏ m ∈ range nb, A m| * |pVpar - σa| ≤ E * 1 :=
          mul_le_mul hQ hσ (abs_nonneg _) hE0
      _ = E := by ring
  calc |(tx - tx') * Vu + (∏ m ∈ range nb, A m) * (pVpar - σa)|
      ≤ |(tx - tx') * Vu| + |(∏ m ∈ range nb, A m) * (pVpar - σa)| := abs_add_le _ _
    _ ≤ K * E + E := add_le_add h1 h2
    _ = (K + 1) * E := by ring
    _ ≤ (K + 1) * ((d : ℝ) ^ (α * (4 * B + 5 + L)) * (d : ℝ) ^ (-(α * (1 - ω) * g))) :=
        mul_le_mul_of_nonneg_left hshift (by linarith)
    _ = _ := by ring

/-- **(K5), bounded-`g` case** [FORMAL, elementary]: `|U| ≤ 1` and `(1-ω) g < 4B + 5 + L`. -/
theorem k5_bounded (hd : 2 ≤ d) {α ω g K : ℝ} (hα : 0 ≤ α) (hK : 0 ≤ K) (L B : ℕ)
    (hnofit : (1 - ω) * g - 4 * B - 4 < 1 + (L : ℝ)) {U : ℝ} (hU : |U| ≤ 1) :
    |U| ≤ (K + 1) * (d : ℝ) ^ (α * (4 * B + 5 + L)) * (d : ℝ) ^ (-(α * (1 - ω) * g)) := by
  have hshift := rpow_shift_le hd hα (l := 0) (B := (B : ℝ)) (L := (L : ℝ)) (by simpa using hnofit)
  simp only [mul_zero, neg_zero, rpow_zero] at hshift
  have : (1 : ℝ) ≤ (K + 1) := by linarith
  calc |U| ≤ 1 := hU
    _ ≤ (K + 1) * 1 := by linarith
    _ ≤ (K + 1) * ((d : ℝ) ^ (α * (4 * B + 5 + L)) * (d : ℝ) ^ (-(α * (1 - ω) * g))) :=
        mul_le_mul_of_nonneg_left hshift (by linarith)
    _ = _ := by ring

end CritFPTAS.SC.Proj.K5
