import CritFPTAS.WalksT2Stmts
import CritFPTAS.WalksT2Help

/-!
# WALKS-15 (T2), node (33): the `λ`-weighted occupation is bounded by the relative entropy

Proves `lam33_proof : 2 ≤ d → DVStmt → MissStmt d → Lam33Stmt d`, the node `lam33_node` of
`WalksT2Sub.lean` (same type; `may_assume` = DV, M, taken as explicit hypotheses), and restates it
under the template's name `lam33_node`.

Source: `proof/walks.md` (sha256 `f99aa840…`) §5.3 lines 391–399: "For any probability law `ν`
supported on these paths let `H_ν = Σ_P ν(P) log(ν(P)/ρ_t(P))`, `f(v)² = Σ_{j=0}^t Pr_ν(X_j = v)` …
First, (15) gives a bounded exponential moment for the sum of `D` under `ρ_t`. The same holds for
`m` … Hölder's inequality and the entropy variational inequality now give
`Σ_x λ(x) f(x)² ≤ C_d(1+H_ν)` (33)".

**Proof.**

* *Occupation as a path sum* (`w15bLam33_occ`). Since the paths are simple,
  `Σ_x λ(x) f(x)² = Σ_x λ(x) Σ_P ν(P) 1{x ∈ P} = E_ν Σ_{x ∈ P} λ(x)`.
* *Gibbs* (DV part (i), the hypothesis `hdv.1`) on `s = pathsT G t`, `ρ = ρ_t > 0`
  (`w15bLam33_rhoT_pos`), `g = c Σ_{x∈P} λ(x)`:
  `c E_ν Σ λ ≤ H_ν + log Σ_P ρ_t(P) e^{c Σ_{x∈P} λ(x)}`.
* *`H_ν ≥ 0`*: DV (i) with `g = 0` and `Σ_P ρ_t(P) ≤ 1` (`w15bLam33_mass`, from
  `vertE_le_stopE` and `sum_disp`).
* *Bridge* (`w15bLam33_sum_rhoT`): `Σ_{P∈pathsT} ρ_t(P) F(P) = unifE G d t F` (the paths with
  `t+1` vertices are the disjoint union over their last vertex `a` of the live prefixes from `a`
  of that length).
* *Exponential moment* (the role of Hölder's inequality): with `λ = m + D`,
  `e^{c(Σm + ΣD)} ≤ (e^{2cΣm} + e^{2cΣD})/2 ≤ e^{c_M Σm} + e^{c_W Σ(D+H)}` for `2c ≤ min(c_W, c_M)`;
  the two terms have uniform fixed-horizon moments at every vertex start by `walks15_walk` ((15),
  second conjunct; `D ≤ D + H` since `H ≥ 0`) and by `MissStmt` (second conjunct), and
  `unifE_le_of_vertE_le` averages over the start.
* Hence `c E_ν Σ λ ≤ H_ν + log K`, and with `L = max(1, log K)`, `H_ν ≥ 0`:
  `E_ν Σ λ ≤ (L/c)(1 + H_ν)`. The constant `C = L/c` depends only on `d` (through the constants of
  (15) and of M), and is chosen before the graph.

Reused (exact names): `Walks.walks15_walk` (`Walks15.lean`), `Walks.unifE_mono`, `Walks.unifE_add`,
`Walks.unifE_le_of_vertE_le` (`WalksT2Help.lean`), `Walks.vertE_le_stopE` (`Walks15.lean`),
`Walks.sum_disp` (`WalksDisp.lean`), `Walks.cycD_nonneg`, `Walks.Hc_nonneg` (`WalksCycleA.lean`),
`Walks.liveWt`, `Walks.liveSet`, `Walks.IsLive`; Mathlib `List.sum_toFinset`, `Finset.sum_comm`,
`Finset.sum_filter`, `Finset.filter_mem_eq_inter`, `List.getLast?_eq_some_getLast`,
`Real.log_le_log`, `Real.log_nonpos`, `le_div_iff₀`. Only part (i) (Gibbs) of `DVStmt` is used. `w15bLam33_exp_mid_le` and
`w15bLam33_pathSum_nonneg` are verbatim reproofs of `Walks.exp_mid_le` and `Walks.pathSum_nonneg` of
`WalksT2.lean`, which cannot be imported (it imports the `sorry`s of `WalksT2Nodes.lean`);
`w15bLam33_mChg_nonneg` is the proof of `W15b.w15bMiss_mChg_nonneg` (`w15bN_miss.lean`, another
node's proof file, which the prover contract forbids importing).
-/

namespace CritFPTAS
namespace Walks
namespace W15b

open Finset

section lam33

/-- `e^{(x₁+x₂)/2} ≤ (e^{x₁} + e^{x₂})/2` (the proof of `Walks.exp_mid_le`, `WalksT2.lean`). -/
lemma w15bLam33_exp_mid_le (a b : ℝ) :
    Real.exp ((a + b) / 2) ≤ (Real.exp a + Real.exp b) / 2 := by
  have h1 : Real.exp ((a + b) / 2) = Real.exp (a / 2) * Real.exp (b / 2) := by
    rw [← Real.exp_add]; ring_nf
  have h2 : Real.exp a = Real.exp (a / 2) ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
  have h3 : Real.exp b = Real.exp (b / 2) ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
  rw [h1, h2, h3]
  nlinarith [sq_nonneg (Real.exp (a / 2) - Real.exp (b / 2))]

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {d : ℕ}

omit [Fintype V] [DecidableEq V] in
/-- Path sums of a nonnegative charge are nonnegative (the proof of `Walks.pathSum_nonneg`). -/
lemma w15bLam33_pathSum_nonneg {f : V → ℝ} (hf : ∀ v, 0 ≤ f v) (l : List V) :
    0 ≤ pathSum f l :=
  List.sum_nonneg fun y hy => by obtain ⟨v, -, rfl⟩ := List.mem_map.1 hy; exact hf v

omit [Fintype V] [DecidableEq V] in
/-- Path sums are monotone in the charge. -/
lemma w15bLam33_pathSum_le {f g : V → ℝ} (h : ∀ v, f v ≤ g v) :
    ∀ l : List V, pathSum f l ≤ pathSum g l
  | [] => by simp [pathSum]
  | x :: l => by
    have ih := w15bLam33_pathSum_le h l
    simp only [pathSum, List.map_cons, List.sum_cons] at ih ⊢
    exact add_le_add (h x) ih

/-- `Σ_{x∈P} λ(x) = Σ_{x∈P} m(x) + Σ_{x∈P} D(x)`. -/
lemma w15bLam33_pathSum_lamC (l : List V) :
    pathSum (lamC G d) l = pathSum (mChg G d) l + pathSum (cycD G d) l := by
  induction l with
  | nil => simp [pathSum]
  | cons x l ih =>
    simp only [pathSum, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]; unfold lamC; ring

omit [DecidableEq V] in
/-- `m(x) ≥ 0` when `deg ≤ d + 1` (the proof of `W15b.w15bMiss_mChg_nonneg`). -/
lemma w15bLam33_mChg_nonneg (hdeg : ∀ v, G.degree v ≤ d + 1) (x : V) : 0 ≤ mChg G d x := by
  unfold mChg
  have h1 : (G.degree x : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast hdeg x
  have h2 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  rw [sub_nonneg, div_le_one h2]
  exact h1

/-- The live prefixes from `a` with `t+1` vertices are the paths of `pathsT G t` ending at `a`. -/
lemma w15bLam33_live_filter (t : ℕ) (a : V) :
    (liveSet G a).filter (fun l => l.length = t + 1) =
      (pathsT G t).filter (fun l => l.getLast? = some a) := by
  ext l
  simp only [liveSet, pathsT, Finset.mem_filter, IsLive]
  tauto

/-- A sum over `pathsT G t` is the sum over the last vertex `a` of the sums over the live prefixes
from `a` with `t+1` vertices. -/
lemma w15bLam33_sum_pathsT (t : ℕ) (h : List V → ℝ) :
    ∑ l ∈ pathsT G t, h l =
      ∑ a, ∑ l ∈ (liveSet G a).filter (fun l => l.length = t + 1), h l := by
  simp_rw [w15bLam33_live_filter, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hne : l ≠ [] := by
    rintro rfl
    have := (Finset.mem_filter.1 hl).2.1
    simp at this
  rw [List.getLast?_eq_some_getLast hne]
  simp

/-- **Bridge**: `Σ_{P ∈ pathsT} ρ_t(P) F(P) = unifE G d t F` (uniform vertex start, fixed horizon,
unnormalized path masses). -/
lemma w15bLam33_sum_rhoT (t : ℕ) (F : List V → ℝ) :
    ∑ l ∈ pathsT G t, rhoT d l * F l = unifE G d t F := by
  unfold unifE vertE rhoT
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, w15bLam33_sum_pathsT]

/-- **Occupation as a path sum**: `Σ_x f(x) occT(x) = Σ_P ν(P) Σ_{x∈P} f(x)` (simple paths). -/
lemma w15bLam33_occ (t : ℕ) (f : V → ℝ) (ν : List V → ℝ) :
    ∑ x, f x * occT G t ν x = ∑ l ∈ pathsT G t, ν l * pathSum f l := by
  unfold occT
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hnd : l.Nodup := (Finset.mem_filter.1 hl).2.2.1
  calc ∑ x, f x * (ν l * if x ∈ l then 1 else 0)
      = ∑ x, if x ∈ l.toFinset then ν l * f x else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [List.mem_toFinset]; split_ifs <;> ring
    _ = ∑ x ∈ l.toFinset, ν l * f x := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    _ = ν l * pathSum f l := by
        rw [← Finset.mul_sum, List.sum_toFinset _ hnd]; rfl

/-- `ρ_t(P) > 0` on its support. -/
lemma w15bLam33_rhoT_pos (hd : 1 ≤ d) (t : ℕ) {l : List V} (hl : l ∈ pathsT G t) :
    0 < rhoT d l := by
  have hlen : l.length = t + 1 := (Finset.mem_filter.1 hl).2.1
  have hne : l ≠ [] := by rintro rfl; simp at hlen
  obtain ⟨x, l', rfl⟩ := List.exists_cons_of_ne_nil hne
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos_iff.2 ⟨x⟩
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  unfold rhoT liveWt
  split_ifs <;> positivity

/-- `ρ_t` is a subprobability: `Σ_P ρ_t(P) ≤ 1`. -/
lemma w15bLam33_mass (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (t : ℕ) :
    ∑ l ∈ pathsT G t, rhoT d l ≤ 1 := by
  have h := w15bLam33_sum_rhoT (G := G) (d := d) t (fun _ => 1)
  simp only [mul_one] at h
  rw [h]
  refine unifE_le_of_vertE_le t zero_le_one fun a => ?_
  refine (vertE_le_stopE hd hdeg a t (fun _ => 1) (fun _ => zero_le_one)
    (fun _ _ _ => le_rfl)).trans ?_
  unfold stopE
  simp only [mul_one]
  exact (sum_disp a).le

end lam33

/-- **(33)** (walks.md lines 391–399), the node `lam33_node` of `WalksT2Sub.lean`, from DV (Gibbs
part) and M. The constant is `C = max(1, log K)/c` with `c = min(c_W, c_M)/2` and
`K = max(C_W,0) + max(K_M,0) + 1` (`c_W, C_W` from `walks15_walk`, `c_M, K_M` from `MissStmt`). -/
theorem lam33_proof {d : ℕ} (hd : 2 ≤ d) (hdv : DVStmt) (hm : MissStmt d) : Lam33Stmt d := by
  obtain ⟨cw, Cw, hcw, hW⟩ := walks15_walk hd
  obtain ⟨cm, Km, hcm, hM⟩ := hm
  have hd1 : 1 ≤ d := by omega
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = min cw cm / 2 := ⟨_, rfl⟩
  have hc : 0 < c := by rw [hcdef]; exact half_pos (lt_min hcw hcm)
  have h2cw : 2 * c ≤ cw := by rw [hcdef]; linarith [min_le_left cw cm]
  have h2cm : 2 * c ≤ cm := by rw [hcdef]; linarith [min_le_right cw cm]
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = max Cw 0 + max Km 0 + 1 := ⟨_, rfl⟩
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = max 1 (Real.log K) := ⟨_, rfl⟩
  have hL1 : 1 ≤ L := by rw [hLdef]; exact le_max_left _ _
  have hLK : Real.log K ≤ L := by rw [hLdef]; exact le_max_right _ _
  refine ⟨L / c, fun V _ _ G _ hdeg t ν hν => ?_⟩
  obtain ⟨-, hW2, -, -⟩ := hW V G hdeg
  have hρ : ∀ l ∈ pathsT G t, 0 < rhoT d l := fun l hl => w15bLam33_rhoT_pos hd1 t hl
  have hne : (pathsT G t).Nonempty := by
    rcases Finset.eq_empty_or_nonempty (pathsT G t) with h | h
    · exfalso
      have h1 := hν.2
      rw [h, Finset.sum_empty] at h1
      exact zero_ne_one h1
    · exact h
  -- `H_ν ≥ 0`: Gibbs with `g = 0` and `Σ ρ_t ≤ 1`
  have hR : 0 ≤ relEnt (pathsT G t) ν (rhoT d) := by
    have h0 := hdv.1 (pathsT G t) (rhoT d) ν (fun _ => 0) hρ hν
    simp only [mul_zero, Finset.sum_const_zero, Real.exp_zero, mul_one] at h0
    have hpos : 0 < ∑ l ∈ pathsT G t, rhoT d l := Finset.sum_pos hρ hne
    have hlog : Real.log (∑ l ∈ pathsT G t, rhoT d l) ≤ 0 :=
      Real.log_nonpos hpos.le (w15bLam33_mass hd1 hdeg t)
    linarith
  -- the exponential moment of `c Σ λ` under `ρ_t`
  have hm0 : ∀ v, 0 ≤ mChg G d v := w15bLam33_mChg_nonneg hdeg
  have hD0 : ∀ v, 0 ≤ cycD G d v := fun v => cycD_nonneg d v
  have hpt : ∀ l : List V, Real.exp (c * pathSum (lamC G d) l) ≤
      Real.exp (cw * pathSum (chargeDH G d) l) + Real.exp (cm * pathSum (mChg G d) l) := by
    intro l
    have hPm := w15bLam33_pathSum_nonneg hm0 l
    have hPD := w15bLam33_pathSum_nonneg hD0 l
    have hle : pathSum (cycD G d) l ≤ pathSum (chargeDH G d) l :=
      w15bLam33_pathSum_le (fun v => le_add_of_nonneg_right (Hc_nonneg d v)) l
    have hsplit : c * pathSum (lamC G d) l =
        (2 * c * pathSum (mChg G d) l + 2 * c * pathSum (cycD G d) l) / 2 := by
      rw [w15bLam33_pathSum_lamC]; ring
    rw [hsplit]
    refine (w15bLam33_exp_mid_le _ _).trans ?_
    have hA : Real.exp (2 * c * pathSum (mChg G d) l) ≤ Real.exp (cm * pathSum (mChg G d) l) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h2cm hPm)
    have hB : Real.exp (2 * c * pathSum (cycD G d) l) ≤
        Real.exp (cw * pathSum (chargeDH G d) l) :=
      Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_right h2cw hPD).trans
        (mul_le_mul_of_nonneg_left hle hcw.le))
    have := Real.exp_pos (2 * c * pathSum (mChg G d) l)
    have := Real.exp_pos (2 * c * pathSum (cycD G d) l)
    linarith
  have hmom : ∑ l ∈ pathsT G t, rhoT d l * Real.exp (c * pathSum (lamC G d) l) ≤ K := by
    rw [w15bLam33_sum_rhoT]
    calc unifE G d t (fun l => Real.exp (c * pathSum (lamC G d) l))
        ≤ unifE G d t (fun l => Real.exp (cw * pathSum (chargeDH G d) l) +
            Real.exp (cm * pathSum (mChg G d) l)) := unifE_mono t fun _ l _ => hpt l
      _ = unifE G d t (fun l => Real.exp (cw * pathSum (chargeDH G d) l)) +
            unifE G d t (fun l => Real.exp (cm * pathSum (mChg G d) l)) := unifE_add t _ _
      _ ≤ max Cw 0 + max Km 0 :=
          add_le_add
            (unifE_le_of_vertE_le t (le_max_right _ _) fun a =>
              (hW2 a t).trans (le_max_left _ _))
            (unifE_le_of_vertE_le t (le_max_right _ _) fun a =>
              ((hM V G hdeg a).2 t).trans (le_max_left _ _))
      _ ≤ K := by rw [hKdef]; linarith
  -- Gibbs with `g = c Σ λ`
  have hgibbs := hdv.1 (pathsT G t) (rhoT d) ν (fun l => c * pathSum (lamC G d) l) hρ hν
  have hsumpos : 0 < ∑ l ∈ pathsT G t, rhoT d l * Real.exp (c * pathSum (lamC G d) l) :=
    Finset.sum_pos (fun l hl => mul_pos (hρ l hl) (Real.exp_pos _)) hne
  have hlogK : Real.log (∑ l ∈ pathsT G t, rhoT d l * Real.exp (c * pathSum (lamC G d) l)) ≤ L :=
    (Real.log_le_log hsumpos hmom).trans hLK
  rw [w15bLam33_occ]
  have hX : c * ∑ l ∈ pathsT G t, ν l * pathSum (lamC G d) l =
      ∑ l ∈ pathsT G t, ν l * (c * pathSum (lamC G d) l) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  have h1 : c * ∑ l ∈ pathsT G t, ν l * pathSum (lamC G d) l ≤
      relEnt (pathsT G t) ν (rhoT d) + L := by
    rw [hX]; linarith
  have h2 : relEnt (pathsT G t) ν (rhoT d) ≤ L * relEnt (pathsT G t) ν (rhoT d) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hL1) hR]
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  linarith [mul_comm c (∑ l ∈ pathsT G t, ν l * pathSum (lamC G d) l)]

/-- The template `lam33_node` of `WalksT2Sub.lean` (same name, same type). -/
theorem lam33_node {d : ℕ} (hd : 2 ≤ d) (hdv : DVStmt) (hm : MissStmt d) : Lam33Stmt d :=
  lam33_proof hd hdv hm

end W15b
end Walks
end CritFPTAS
