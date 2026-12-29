import CritFPTAS.WalksT2Stmts

/-!
# WALKS-15 (T2), node M: exponential moment of the summed missing-slot charge `m`

Proves `miss_proof : MissStmt d` for `2 ≤ d`, the node `miss_node` of `WalksT2Sub.lean` (same
type; no `may_assume`), and restates it under the template's name `miss_node`.

Source: `proof/walks.md` (sha256 `f99aa840…`) line 396: "The same holds for `m`, since at each
current vertex the conditional probability of an immediately missing step is at least `m(x)`. Thus
the conditional expected remaining sum of `m` is at most one, giving an exponential moment by the
ordered moment argument of the opening paragraph"; line 340: `m(x) = 1 − deg(x)/(d+1)`.

**Proof** (the `t2_chord` proof of `WalksT2Help.lean`, with the missing slots in place of the
back-steps).

* *Stopping at a missing slot* (`w15bMiss_disp_ge`). For every live display `l` with current vertex
  `x`, `π(l)·m(x) ≤ Pr(P = l)`. At the start `l = [x]` this is an equality: every neighbour is fresh,
  each first slot has probability `1/(d+1)`, so `Pr(P = [x]) = 1 − deg(x)/(d+1) = m(x)`. Later
  (`|l| ≥ 2`) at most `deg(x) − 1` of the `d` nonreverse slots hold a fresh neighbour, each taken
  with probability `π(l)/d`, so `Pr(P = l) ≥ π(l)(1 − (deg x − 1)/d) ≥ π(l)(1 − deg x/(d+1))`, the
  last step being `deg x ≤ d + 1`.
* *Remaining sum at most one.* By the Kraft identity `sum_disp_ext_le`, from every live prefix `τ`,
  `Σ_{l ⊒ τ} π(l) m(head l) ≤ Σ_{l ⊒ τ} Pr(P = l) ≤ π(τ)`: the hypothesis of OM-LIST with `M = 1`.
* *Ordered moments.* `om_list_root` at `θ = 1/2` gives `E e^{Σ_{v∈P} m(v)/2} ≤ 2` over the stopped
  display (`prefCharge_head` turns the prefix charge of `σ ↦ m(head σ)` into `pathSum m`).
* *Fixed horizon.* `l ↦ e^{pathSum m l/2}` is nonnegative and monotone along prefixes
  (`pathSum_mono`, `m ≥ 0` from `deg ≤ d+1`), so `vertE_le_stopE` gives the same bound `2` for
  `E[1_{t<T} e^{pathSum m (P_t)/2}]`.

Constants: `c = 1/2`, `K = 2` (independent of `d`).

Reused (`CritFPTAS` root, exact names): `Walks.om_list_root`, `Walks.sum_disp_ext_le`,
`Walks.prefCharge_head`, `Walks.pathSum_mono`, `Walks.vertE_le_stopE`, `Walks.mem_sufCls`,
`Walks.mem_liveSet`, `Walks.disp_nonneg`, `Walks.freshNbrs_single`, `Walks.liveWt_cons_cons_cons`,
`Walks.liveWt_nonneg`; the structure of `Walks.t2_chord` (`WalksT2Help.lean`); the case
`|l| ≥ 2` of `w15bMiss_disp_ge` adapts `Walks.disp_ge_backs` (`WalksPaths.lean`) and the
non-root `SCGreen.disp_ge_miss` (`SCGreenSplice.lean`, not imported: not in the root).
-/

namespace CritFPTAS
namespace Walks
namespace W15b

open Finset

section miss

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {d : ℕ}

omit [DecidableEq V] in
/-- `m(x) ≥ 0` when `deg ≤ d + 1`. -/
lemma w15bMiss_mChg_nonneg (hdeg : ∀ v, G.degree v ≤ d + 1) (x : V) : 0 ≤ mChg G d x := by
  unfold mChg
  have h1 : (G.degree x : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast hdeg x
  have h2 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  rw [sub_nonneg, div_le_one h2]
  exact h1

/-- **Stopping through a missing slot**: for every live display `l` from `a` with current vertex
`x = head l`, `π(l)·m(x) ≤ Pr(P = l)` (walks.md line 396: "at each current vertex the conditional
probability of an immediately missing step is at least `m(x)`"). Equality at the start. -/
lemma w15bMiss_disp_ge (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {a : V} {l : List V}
    (hl : IsLive G a l) : liveWt d l * mChg G d (l.headD a) ≤ disp G d l := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  match l, hl with
  | [], hl => exact absurd hl.1 (by simp)
  | [x], _ =>
    -- equality at the start: every neighbour is fresh, each first slot has mass `1/(d+1)`
    have hw : ∀ u : V, liveWt d [u, x] = ((d : ℝ) + 1)⁻¹ := fun u => by
      simp [liveWt]
    unfold disp
    rw [freshNbrs_single, Finset.sum_congr rfl (fun u _ => hw u), Finset.sum_const, nsmul_eq_mul,
      SimpleGraph.card_neighborFinset_eq_degree]
    simp only [List.headD_cons, mChg]
    have h1 : liveWt d [x] = 1 := by simp [liveWt]
    rw [h1, one_mul, div_eq_mul_inv]
    exact le_refl _
  | h :: h' :: rest, hl =>
    have hadj : G.Adj h h' := (List.isChain_cons_cons.1 hl.2.2).1
    have hfr : freshNbrs G (h :: h' :: rest) =
        (G.neighborFinset h).filter (fun u => u ∉ h :: h' :: rest) := rfl
    have hsub : freshNbrs G (h :: h' :: rest) ⊆ (G.neighborFinset h).erase h' := by
      intro u hu
      rw [hfr] at hu
      simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, List.mem_cons, not_or] at hu
      rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset]
      exact ⟨hu.2.2.1, hu.1⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).2 hadj),
      SimpleGraph.card_neighborFinset_eq_degree] at hcard
    have hdeg1 : 1 ≤ G.degree h := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.2 ⟨h', (SimpleGraph.mem_neighborFinset _ _ _).2 hadj⟩
    -- `k + 1 ≤ deg h ≤ d + 1`, with `k` the number of fresh neighbours
    have hkd : ((freshNbrs G (h :: h' :: rest)).card : ℝ) + 1 ≤ G.degree h := by
      exact_mod_cast (by omega : (freshNbrs G (h :: h' :: rest)).card + 1 ≤ G.degree h)
    have hgd : (G.degree h : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast hdeg h
    have hfrac : ((freshNbrs G (h :: h' :: rest)).card : ℝ) / d ≤
        (G.degree h : ℝ) / ((d : ℝ) + 1) := by
      rw [div_le_div_iff₀ hd0 hd1]
      nlinarith
    have hw : ∀ u, liveWt d (u :: h :: h' :: rest) = liveWt d (h :: h' :: rest) / d :=
      fun u => liveWt_cons_cons_cons d u h h' rest
    have h0 := liveWt_nonneg d (h :: h' :: rest)
    unfold disp
    simp only [hw, Finset.sum_const, nsmul_eq_mul, List.headD_cons, mChg]
    have e : liveWt d (h :: h' :: rest) -
        ((freshNbrs G (h :: h' :: rest)).card : ℝ) * (liveWt d (h :: h' :: rest) / d) =
        liveWt d (h :: h' :: rest) * (1 - ((freshNbrs G (h :: h' :: rest)).card : ℝ) / d) := by
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hfrac 1) h0

/-- **The remaining sum of `m` is at most one** (walks.md line 396: "Thus the conditional expected
remaining sum of `m` is at most one"), unnormalized, from every live prefix `τ`. -/
lemma w15bMiss_remaining (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (a : V) :
    ∀ τ ∈ liveSet G a, ∑ l ∈ sufCls G a τ, liveWt d l * mChg G d (l.headD a) ≤
      1 * liveWt d τ := by
  intro τ hτ
  rw [one_mul]
  refine le_trans (Finset.sum_le_sum fun l hl => ?_)
    (sum_disp_ext_le hd hdeg a τ ((mem_liveSet G).1 hτ))
  exact w15bMiss_disp_ge hd hdeg ((mem_liveSet G).1 (mem_sufCls.1 hl).1)

end miss

/-- **M** (walks.md line 396), the node `miss_node` of `WalksT2Sub.lean`: `c = 1/2`, `K = 2`. -/
theorem miss_proof {d : ℕ} (hd : 2 ≤ d) : MissStmt d := by
  refine ⟨1 / 2, 2, by norm_num, fun V _ _ G _ hdeg a => ?_⟩
  have hd1 : 1 ≤ d := by omega
  have hm0 : ∀ v, 0 ≤ mChg G d v := w15bMiss_mChg_nonneg hdeg
  have hf : ∀ σ : List V, 0 ≤ mChg G d (σ.headD a) := fun σ => hm0 _
  have h := om_list_root hd1 a _ hf (w15bMiss_remaining hd1 hdeg a)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hpath : ∀ l : List V,
      prefCharge (fun σ => mChg G d (σ.headD a)) l = pathSum (mChg G d) l :=
    fun l => prefCharge_head (mChg G d) a l
  simp only [hpath] at h
  have h2 : (1 : ℝ) / (1 - 1 / 2 * 1) = 2 := by norm_num
  rw [h2] at h
  refine ⟨h, fun t => ?_⟩
  exact (vertE_le_stopE hd1 hdeg a t _ (fun _ => (Real.exp_pos _).le)
    (fun τ l hs => Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left (pathSum_mono hm0 hs) (by norm_num)))).trans h

/-- The template `miss_node` of `WalksT2Sub.lean` (same name, same type). -/
theorem miss_node {d : ℕ} (hd : 2 ≤ d) : MissStmt d := miss_proof hd

end W15b
end Walks
end CritFPTAS
