import CritFPTAS.SCForestForeDefs
import CritFPTAS.SCForestN_nsum_le

/-!
# SC-FOREST node [FD-SUM] `fore_sum` (obligation `scforest`, round 2, deterministic)

Frozen statement: `ForeSumStmt d`, `lean/CritFPTAS/SCForestForeDefs.lean:543` (sha256
`d25da0ef3b682a083f0a35fbd15b52b1e14af987be391236efb2911d69178f81`), with the witness `FdF7Wit`
(l. 464); template `SCForestSubNodes.lean:85`, `theorem fore_sum {d : ℕ} (hd : 2 ≤ d) :
ForeSumStmt d`. Proved here as `N.fore_sum` and `N.fore_sum_proof`, both with the verbatim frozen
type. No hypotheses (`may_assume` is empty).

Source (forest.md §2.3): "Thus the total unpaid cost is bounded by
`Σ_{D>Ah} Σ_{0≤a≤(1/2−ε)D+O(h)} C d^{-D+2a+O(h)} W_{⌈3D⌉} ≤ Σ_{D>Ah} C d^{-εD} W_{⌈3D⌉}`, where `D`
ranges over positive half-integers and `A` is increased as needed."

## Proof

Write `up z = (par z).getD z`, `r = depth`, `w(e) = d^{-2 r_e}`.

1. `fore_sum_aux.child_card`: a vertex `w` of depth `≥ 1` has at most `d` children (vertices `u`
   with `up u = w`, `r u = r w + 1`): they are `H`-neighbours of `w` (BFS property) other than its
   own parent, and `w` has at most `d + 1` neighbours (`nsum_le_exH_deg`).
2. `fore_sum_aux.level_card`: the vertices `u` with `up^[κ] u = w` and `r u = r w + κ` number at
   most `d^κ` (induction on `κ`, the pattern of `nsum_le_level_card`).
3. `fore_sum_aux.edge_card`: each vertex lies on at most `d + 1` chords.
4. `fore_sum_aux.sum_le_cover`: no choice is needed; every chord of `E` has a witness tuple
   `y = (m, g, c, b, κ)` in the finite box `T`, so `Σ_E w ≤ Σ_{y ∈ T} Σ_{e ∈ E, R y e} w(e)`.
5. Fiber (`fore_sum_aux.fiber_le`): at most `(d+1)d^κ` chords satisfy `R y`, each with
   `w(e) ≤ d^{2b+2C₀h+8} d^{-(2r_g+m)}` (`fore_sum_aux.wt_le`).
6. Summation (`fore_sum_aux.box_le`): `Σ_{c ∈ g} 1 ≤ 2`, `Σ_{b ≤ B} d^{2b} ≤ 2 d^{2B}`,
   `Σ_{κ ≤ K} d^κ ≤ 2 d^K` (`fore_sum_aux.geom_filter_le`), and the exponent
   `E = 2B + K + 2C₀h + 8` satisfies `40E ≤ 39m + 600` once `200 C₀ h ≤ 2Ah < m`, so
   `d^E d^{-m} ≤ d^{15} d^{-m/40}` (`fore_sum_aux.exp_le`, rpow). Summing over `g` gives
   `crowdW ((3m+1)/2)`, and over `m` gives `remW … (1/20) A h`.

Constant: `C' = 8 (d+1) d^{15}`, depending on `d` only (fixed before `A`, `V`, `P`, `l`, …).

Reused: `N.nsum_le_exH_deg`, `N.nsum_le_chord_facts` (`SCForestN_nsum_le.lean`), `N.fd_depth_mem`
(`SCForestForeDefs.lean`); the level-counting pattern of `N.nsum_le_level_card`. Mathlib:
`Finset.card_biUnion_le_card_mul`, `Finset.card_le_card`, `Finset.card_image_le`,
`Finset.card_erase_of_mem`, `Finset.sum_le_card_nsmul`, `Finset.sum_comm`, `Finset.sum_filter`,
`Finset.single_le_sum`, `Finset.sum_product`, `Finset.mul_sum`, `Finset.sum_mul`,
`Finset.sum_le_sum_of_subset_of_nonneg`, `Sym2.mem_iff_exists`, `Sym2.ind`, `Nat.sInf_empty`,
`pow_le_pow_of_le_one`, `Real.rpow_natCast`, `Real.rpow_sub`, `Real.inv_rpow`,
`Real.rpow_le_rpow_of_exponent_le`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS
namespace SCForest
namespace N

open Finset Walks SimpleGraph SCGreen

namespace fore_sum_aux

/-! ### Real arithmetic -/

/-- `Σ_{k ≤ n} q^k ≤ 2 q^n` for `q ≥ 2`. -/
lemma geom_up_le_two {q : ℝ} (hq : 2 ≤ q) : ∀ n : ℕ, ∑ k ∈ range (n + 1), q ^ k ≤ 2 * q ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ]
    have ih := geom_up_le_two hq n
    have hq0 : 0 ≤ q ^ n := pow_nonneg (by linarith) n
    rw [pow_succ]
    nlinarith

/-- The filtered form: `Σ_{k < N, k ≤ K} q^k ≤ 2 q^K`. -/
lemma geom_filter_le {q : ℝ} (hq : 2 ≤ q) (N K : ℕ) :
    ∑ k ∈ range N, (if k ≤ K then q ^ k else 0) ≤ 2 * q ^ K := by
  rw [← Finset.sum_filter]
  calc _ ≤ ∑ k ∈ range (K + 1), q ^ k :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun k hk => by
            simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
            omega)
          (fun _ _ _ => pow_nonneg (by linarith) _)
    _ ≤ _ := geom_up_le_two hq K

/-- `d^{-2 r_e} ≤ d^K d^{-(2 r_g + m)}` when `2 r_g + m ≤ 2 r_e + K`. -/
lemma wt_le {d : ℕ} (hd : 1 ≤ d) {re rg m K : ℕ} (h : 2 * rg + m ≤ 2 * re + K) :
    ((d : ℝ)⁻¹) ^ (2 * re) ≤ (d : ℝ) ^ K * ((d : ℝ)⁻¹) ^ (2 * rg + m) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hinv1 : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hd)
  have hK : (d : ℝ) ^ K * ((d : ℝ)⁻¹) ^ K = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hd0.ne', one_pow]
  calc ((d : ℝ)⁻¹) ^ (2 * re) = ((d : ℝ)⁻¹) ^ (2 * re) * ((d : ℝ) ^ K * ((d : ℝ)⁻¹) ^ K) := by
        rw [hK, mul_one]
    _ = (d : ℝ) ^ K * ((d : ℝ)⁻¹) ^ (2 * re + K) := by rw [pow_add]; ring
    _ ≤ (d : ℝ) ^ K * ((d : ℝ)⁻¹) ^ (2 * rg + m) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) hinv1 h) (by positivity)

/-- The exponent step: `d^E d^{-m} ≤ d^{15} d^{-m/40}` when `40 E ≤ 39 m + 600`. The right factor is
the `rpow` of `remW` at `ε = 1/20`. -/
lemma exp_le {d : ℕ} (hd : 2 ≤ d) {E m : ℕ} (h : 40 * E ≤ 39 * m + 600) :
    (d : ℝ) ^ E * ((d : ℝ)⁻¹) ^ m ≤
      (d : ℝ) ^ 15 * ((d : ℝ)⁻¹) ^ ((1 / 20 : ℝ) * (m : ℝ) / 2) := by
  have hd0 : (0 : ℝ) < d := by positivity
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have e1 : (d : ℝ) ^ E * ((d : ℝ)⁻¹) ^ m = (d : ℝ) ^ ((E : ℝ) - (m : ℝ)) := by
    rw [Real.rpow_sub hd0, Real.rpow_natCast, Real.rpow_natCast, inv_pow, div_eq_mul_inv]
  have e2 : (d : ℝ) ^ 15 * ((d : ℝ)⁻¹) ^ ((1 / 20 : ℝ) * (m : ℝ) / 2) =
      (d : ℝ) ^ (((15 : ℕ) : ℝ) - (1 / 20 : ℝ) * (m : ℝ) / 2) := by
    rw [Real.rpow_sub hd0, Real.inv_rpow hd0.le, Real.rpow_natCast, ← div_eq_mul_inv]
  rw [e1, e2]
  apply Real.rpow_le_rpow_of_exponent_le hd1
  have : (40 : ℝ) * E ≤ 39 * m + 600 := by exact_mod_cast h
  push_cast
  linarith


/-! ### Counting descendants and chords -/

section count

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} {X : Finset V}
  {par : V → Option V}

/-- A vertex of positive depth is rooted (an unrooted vertex has depth `sInf ∅ = 0`). -/
lemma rooted_of_depth_pos {x : V} (h : 1 ≤ depth H X x) : Rooted H X x := by
  by_contra hr
  have he : {r : ℕ | ∃ i ∈ X, ∃ p : H.Walk x i, p.length = r} = ∅ := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨i, hi, p, -⟩
    exact hr ⟨i, hi, ⟨p⟩⟩
  unfold depth at h
  rw [he, Nat.sInf_empty] at h
  omega

/-- The BFS parent step of a vertex of positive depth: `up u` is an `H`-neighbour one level up. -/
lemma up_step (hpar : IsBFSForest H X par) {u : V} (h : 1 ≤ depth H X u) :
    H.Adj u ((par u).getD u) ∧ depth H X ((par u).getD u) + 1 = depth H X u := by
  have hR : Rooted H X u := rooted_of_depth_pos h
  have hX : u ∉ X := fun hx => by rw [fd_depth_mem hx] at h; omega
  obtain ⟨y, hy, hadj, hdy⟩ := (hpar u).1 ⟨hR, hX⟩
  rw [hy]
  exact ⟨hadj, hdy⟩

/-- **Children.** A vertex `w` of depth `≥ 1` has at most `d` children `u` (`up u = w`,
`r u = r w + 1`): they are `H`-neighbours of `w` different from the parent of `w`. -/
lemma child_card (hpar : IsBFSForest H X par) {d : ℕ}
    (hdeg : ∀ (x : V) (s : Finset V), (∀ y ∈ s, H.Adj x y) → s.card ≤ d + 1) {w : V}
    (hw : 1 ≤ depth H X w) :
    ((univ : Finset V).filter
      (fun u => (par u).getD u = w ∧ depth H X u = depth H X w + 1)).card ≤ d := by
  classical
  obtain ⟨hwp, hdwp⟩ := up_step hpar hw
  have hsub : (univ : Finset V).filter
      (fun u => (par u).getD u = w ∧ depth H X u = depth H X w + 1) ⊆
      ((univ : Finset V).filter (fun u => H.Adj w u)).erase ((par w).getD w) := by
    intro u hu
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hu).2
    obtain ⟨hadj, -⟩ := up_step hpar (show 1 ≤ depth H X u by omega)
    rw [h1] at hadj
    refine Finset.mem_erase.2 ⟨fun he => ?_, Finset.mem_filter.2 ⟨Finset.mem_univ _, hadj.symm⟩⟩
    rw [he] at h2
    omega
  have hmem : (par w).getD w ∈ (univ : Finset V).filter (fun u => H.Adj w u) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hwp⟩
  have hc := hdeg w ((univ : Finset V).filter (fun u => H.Adj w u))
    (fun y hy => (Finset.mem_filter.1 hy).2)
  calc _ ≤ _ := Finset.card_le_card hsub
    _ = ((univ : Finset V).filter (fun u => H.Adj w u)).card - 1 := Finset.card_erase_of_mem hmem
    _ ≤ d := by omega

/-- **Levels below a vertex.** The vertices `u` with `up^[κ] u = w` and `r u = r w + κ` number at most
`d^κ` when `r w ≥ 1` (induction on `κ`; the pattern of `nsum_le_level_card`). -/
lemma level_card (hpar : IsBFSForest H X par) {d : ℕ}
    (hdeg : ∀ (x : V) (s : Finset V), (∀ y ∈ s, H.Adj x y) → s.card ≤ d + 1) {w : V}
    (hw : 1 ≤ depth H X w) : ∀ κ : ℕ,
    ((univ : Finset V).filter (fun u => (fun z => (par z).getD z)^[κ] u = w ∧
      depth H X u = depth H X w + κ)).card ≤ d ^ κ
  | 0 => by
    have hsub : (univ : Finset V).filter (fun u => (fun z => (par z).getD z)^[0] u = w ∧
        depth H X u = depth H X w + 0) ⊆ {w} := by
      intro u hu
      have h1 := ((Finset.mem_filter.1 hu).2).1
      rw [Function.iterate_zero, id_eq] at h1
      exact Finset.mem_singleton.2 h1
    calc _ ≤ ({w} : Finset V).card := Finset.card_le_card hsub
      _ = d ^ 0 := by simp
  | κ + 1 => by
    have hsub : (univ : Finset V).filter (fun u => (fun z => (par z).getD z)^[κ + 1] u = w ∧
        depth H X u = depth H X w + (κ + 1)) ⊆
        ((univ : Finset V).filter (fun u => (fun z => (par z).getD z)^[κ] u = w ∧
          depth H X u = depth H X w + κ)).biUnion
          (fun v => (univ : Finset V).filter
            (fun u => (par u).getD u = v ∧ depth H X u = depth H X v + 1)) := by
      intro u hu
      obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hu).2
      obtain ⟨-, hdu⟩ := up_step hpar (show 1 ≤ depth H X u by omega)
      rw [Function.iterate_succ_apply] at h1
      exact Finset.mem_biUnion.2 ⟨(par u).getD u,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, by omega⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, by omega⟩⟩
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ ((univ : Finset V).filter (fun u => (fun z => (par z).getD z)^[κ] u = w ∧
            depth H X u = depth H X w + κ)).card * d :=
          Finset.card_biUnion_le_card_mul _ _ _ (fun v hv => child_card hpar hdeg
            (by have := ((Finset.mem_filter.1 hv).2).2; omega))
      _ ≤ d ^ κ * d := Nat.mul_le_mul_right _ (level_card hpar hdeg hw κ)
      _ = d ^ (κ + 1) := (pow_succ d κ).symm

/-- **Chords at a vertex.** Each vertex lies on at most `d + 1` chords. -/
lemma edge_card {d : ℕ}
    (hdeg : ∀ (x : V) (s : Finset V), (∀ y ∈ s, H.Adj x y) → s.card ≤ d + 1) (u : V) :
    ((chords H X par).filter (fun e => u ∈ e)).card ≤ d + 1 := by
  classical
  have hsub : (chords H X par).filter (fun e => u ∈ e) ⊆
      ((univ : Finset V).filter (fun v => H.Adj u v)).image (fun v => s(u, v)) := by
    intro e he
    obtain ⟨hc, hu⟩ := Finset.mem_filter.1 he
    obtain ⟨v, rfl⟩ := Sym2.mem_iff_exists.1 hu
    exact Finset.mem_image.2 ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (nsum_le_chord_facts H X hc).1⟩, rfl⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_image_le
    _ ≤ d + 1 := hdeg u _ (fun v hv => (Finset.mem_filter.1 hv).2)

/-- A `Sym2` has at most two members. -/
lemma sym2_mem_card (g : Sym2 V) : ((univ : Finset V).filter (fun c => c ∈ g)).card ≤ 2 := by
  induction g using Sym2.ind with
  | _ x y =>
    have hsub : (univ : Finset V).filter (fun c => c ∈ s(x, y)) ⊆ {x, y} := by
      intro c hc
      have h1 := (Finset.mem_filter.1 hc).2
      rw [Sym2.mem_iff] at h1
      rcases h1 with rfl | rfl <;> simp
    calc _ ≤ ({x, y} : Finset V).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two

end count

/-! ### Covering by witness tuples -/

/-- **Cover.** If every element of `E` is related to some `y ∈ T`, a nonnegative sum over `E` is at
most the sum over `T` of the fiber sums. -/
lemma sum_le_cover {α β : Type*} (E : Finset α) (T : Finset β) (R : β → α → Prop)
    [∀ y, DecidablePred (R y)] (f : α → ℝ) (hf : ∀ e ∈ E, 0 ≤ f e)
    (hcov : ∀ e ∈ E, ∃ y ∈ T, R y e) :
    ∑ e ∈ E, f e ≤ ∑ y ∈ T, ∑ e ∈ E.filter (R y), f e := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun e he => ?_
  obtain ⟨y, hy, hR⟩ := hcov e he
  calc f e = if R y e then f e else 0 := by rw [if_pos hR]
    _ ≤ ∑ y ∈ T, if R y e then f e else 0 :=
        Finset.single_le_sum (f := fun y => if R y e then f e else 0)
          (fun y _ => by split_ifs; exacts [hf e he, le_rfl]) hy

/-! ### The witness relation, the box bound and the fibers -/

section box

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) (X : Finset V)
  (par : V → Option V)

/-- The witness relation of a tuple `(m, g, c, b, κ)` and a chord `e`: the body of `FdF7Wit` with
these components (the bounds `2Ah < m ≤ |V|` and `g ∈ chords` are carried by the box `T`). -/
def witR (C₀ h m : ℕ) (g : Sym2 V) (c : V) (b κ : ℕ) (e : Sym2 V) : Prop :=
  Crowded H X par ((3 * m + 1) / 2) g ∧ c ∈ g ∧ 40 * b ≤ 9 * m + 40 * C₀ * h + 80 ∧
    1 ≤ depth H X ((fun z => (par z).getD z)^[b] c) ∧
    (∃ u ∈ e, (fun z => (par z).getD z)^[κ] u = (fun z => (par z).getD z)^[b] c ∧
      depth H X u = depth H X ((fun z => (par z).getD z)^[b] c) + κ) ∧
    2 * κ ≤ m + 2 * C₀ * h + 6 ∧
    2 * edgeDepth H X g + m ≤ 2 * edgeDepth H X e + 2 * b + 2 * C₀ * h + 8

open Classical in
/-- The bound on one fiber: `[g crowded] d^{-2r_g} · [c ∈ g] · [b ≤ B] d^{2b} · [κ ≤ K] d^κ ·
(d+1) d^{2C₀h+8} d^{-m}`, with `B = ⌊(9m + 40C₀h + 80)/40⌋`, `K = ⌊(m + 2C₀h + 6)/2⌋`. -/
noncomputable def boxG (d C₀ h m : ℕ) (g : Sym2 V) (c : V) (b κ : ℕ) : ℝ :=
  (if Crowded H X par ((3 * m + 1) / 2) g then ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X g) else 0) *
    ((if c ∈ g then (1 : ℝ) else 0) *
      ((if b ≤ (9 * m + 40 * C₀ * h + 80) / 40 then ((d : ℝ) ^ 2) ^ b else 0) *
        ((if κ ≤ (m + 2 * C₀ * h + 6) / 2 then (d : ℝ) ^ κ else 0) *
          (((d : ℝ) + 1) * (d : ℝ) ^ (2 * C₀ * h + 8) * ((d : ℝ)⁻¹) ^ m))))

lemma boxG_nonneg (d C₀ h m : ℕ) (g : Sym2 V) (c : V) (b κ : ℕ) :
    0 ≤ boxG H X par d C₀ h m g c b κ := by
  unfold boxG
  split_ifs <;> positivity

variable {H X par}

open Classical in
/-- **One fiber.** At most `(d+1) d^κ` chords of `E` carry the witness tuple `(m, g, c, b, κ)`, and
each has `d^{-2r_e} ≤ d^{2b+2C₀h+8} d^{-(2r_g+m)}`. -/
lemma fiber_le (hpar : IsBFSForest H X par) {d : ℕ} (hd : 1 ≤ d)
    (hdeg : ∀ (x : V) (s : Finset V), (∀ y ∈ s, H.Adj x y) → s.card ≤ d + 1)
    {E : Finset (Sym2 V)} (hE : E ⊆ chords H X par) (C₀ h m : ℕ) (g : Sym2 V) (c : V)
    (b κ : ℕ) :
    ∑ e ∈ E.filter (witR H X par C₀ h m g c b κ), ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X e) ≤
      boxG H X par d C₀ h m g c b κ := by
  by_cases hne : (E.filter (witR H X par C₀ h m g c b κ)).Nonempty
  · obtain ⟨e₀, he₀⟩ := hne
    obtain ⟨hcr, hcg, hb, hdep, -, hk, -⟩ := (Finset.mem_filter.1 he₀).2
    have hG : boxG H X par d C₀ h m g c b κ = ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X g) *
        (1 * (((d : ℝ) ^ 2) ^ b * ((d : ℝ) ^ κ *
          (((d : ℝ) + 1) * (d : ℝ) ^ (2 * C₀ * h + 8) * ((d : ℝ)⁻¹) ^ m)))) := by
      unfold boxG
      rw [if_pos hcr, if_pos hcg, if_pos (by omega), if_pos (by omega)]
    have hsub : E.filter (witR H X par C₀ h m g c b κ) ⊆
        ((univ : Finset V).filter (fun u => (fun z => (par z).getD z)^[κ] u =
          (fun z => (par z).getD z)^[b] c ∧
          depth H X u = depth H X ((fun z => (par z).getD z)^[b] c) + κ)).biUnion
          (fun u => (chords H X par).filter (fun e => u ∈ e)) := by
      intro e he
      obtain ⟨heE, hR⟩ := Finset.mem_filter.1 he
      obtain ⟨-, -, -, -, ⟨u, hu, h1, h2⟩, -, -⟩ := hR
      exact Finset.mem_biUnion.2 ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩,
        Finset.mem_filter.2 ⟨hE heE, hu⟩⟩
    have hcard : (E.filter (witR H X par C₀ h m g c b κ)).card ≤ d ^ κ * (d + 1) :=
      ((Finset.card_le_card hsub).trans
        (Finset.card_biUnion_le_card_mul _ _ _ (fun u _ => edge_card hdeg u))).trans
        (Nat.mul_le_mul_right _ (level_card hpar hdeg hdep κ))
    have hterm : ∀ e ∈ E.filter (witR H X par C₀ h m g c b κ),
        ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X e) ≤
          (d : ℝ) ^ (2 * b + 2 * C₀ * h + 8) * ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X g + m) := by
      intro e he
      obtain ⟨-, -, -, -, -, -, hrg⟩ := (Finset.mem_filter.1 he).2
      exact wt_le hd (by omega)
    calc _ ≤ (E.filter (witR H X par C₀ h m g c b κ)).card •
          ((d : ℝ) ^ (2 * b + 2 * C₀ * h + 8) * ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X g + m)) :=
          Finset.sum_le_card_nsmul _ _ _ hterm
      _ = ((E.filter (witR H X par C₀ h m g c b κ)).card : ℝ) *
          ((d : ℝ) ^ (2 * b + 2 * C₀ * h + 8) * ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X g + m)) :=
          nsmul_eq_mul _ _
      _ ≤ ((d ^ κ * (d + 1) : ℕ) : ℝ) *
          ((d : ℝ) ^ (2 * b + 2 * C₀ * h + 8) * ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X g + m)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = boxG H X par d C₀ h m g c b κ := by
          rw [hG]
          push_cast
          ring
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.sum_empty]
    exact boxG_nonneg H X par d C₀ h m g c b κ

open Classical in
/-- **The box sum at fixed `m` and `g`.** Summing `boxG` over `c`, `b`, `κ` gives at most
`8(d+1)d^{15} · d^{-m/40} · [g crowded] d^{-2r_g}`, when `200 C₀ h < m`. -/
lemma box_le {d : ℕ} (hd : 2 ≤ d) (C₀ h m NB NK : ℕ) (hm : 200 * (C₀ * h) < m) (g : Sym2 V) :
    ∑ c ∈ (univ : Finset V), ∑ b ∈ range NB, ∑ κ ∈ range NK, boxG H X par d C₀ h m g c b κ ≤
      8 * ((d : ℝ) + 1) * (d : ℝ) ^ 15 * (((d : ℝ)⁻¹) ^ ((1 / 20 : ℝ) * (m : ℝ) / 2) *
        (if Crowded H X par ((3 * m + 1) / 2) g then ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X g)
          else 0)) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hfac : ∑ c ∈ (univ : Finset V), ∑ b ∈ range NB, ∑ κ ∈ range NK,
      boxG H X par d C₀ h m g c b κ =
      (if Crowded H X par ((3 * m + 1) / 2) g then ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X g) else 0) *
        ((∑ c ∈ (univ : Finset V), (if c ∈ g then (1 : ℝ) else 0)) *
          ((∑ b ∈ range NB,
              (if b ≤ (9 * m + 40 * C₀ * h + 80) / 40 then ((d : ℝ) ^ 2) ^ b else 0)) *
            ((∑ κ ∈ range NK, (if κ ≤ (m + 2 * C₀ * h + 6) / 2 then (d : ℝ) ^ κ else 0)) *
              (((d : ℝ) + 1) * (d : ℝ) ^ (2 * C₀ * h + 8) * ((d : ℝ)⁻¹) ^ m)))) := by
    simp only [boxG, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [hfac]
  have hα : 0 ≤ (if Crowded H X par ((3 * m + 1) / 2) g then ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X g)
      else 0) := by split_ifs <;> positivity
  have hρ : 0 ≤ ((d : ℝ) + 1) * (d : ℝ) ^ (2 * C₀ * h + 8) * ((d : ℝ)⁻¹) ^ m := by positivity
  have hS1 : ∑ c ∈ (univ : Finset V), (if c ∈ g then (1 : ℝ) else 0) ≤ 2 := by
    rw [Finset.sum_boole]
    exact_mod_cast sym2_mem_card g
  have hS2 : ∑ b ∈ range NB,
      (if b ≤ (9 * m + 40 * C₀ * h + 80) / 40 then ((d : ℝ) ^ 2) ^ b else 0) ≤
      2 * ((d : ℝ) ^ 2) ^ ((9 * m + 40 * C₀ * h + 80) / 40) :=
    geom_filter_le (by nlinarith) _ _
  have hS3 : ∑ κ ∈ range NK, (if κ ≤ (m + 2 * C₀ * h + 6) / 2 then (d : ℝ) ^ κ else 0) ≤
      2 * (d : ℝ) ^ ((m + 2 * C₀ * h + 6) / 2) :=
    geom_filter_le hd2 _ _
  have hS1' : 0 ≤ ∑ c ∈ (univ : Finset V), (if c ∈ g then (1 : ℝ) else 0) :=
    Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
  have hS2' : 0 ≤ ∑ b ∈ range NB,
      (if b ≤ (9 * m + 40 * C₀ * h + 80) / 40 then ((d : ℝ) ^ 2) ^ b else 0) :=
    Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity)
  have hS3' : 0 ≤ ∑ κ ∈ range NK, (if κ ≤ (m + 2 * C₀ * h + 6) / 2 then (d : ℝ) ^ κ else 0) :=
    Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity)
  have hexp : 40 * (2 * ((9 * m + 40 * C₀ * h + 80) / 40) + (m + 2 * C₀ * h + 6) / 2 +
      (2 * C₀ * h + 8)) ≤ 39 * m + 600 := by
    have e40 : 40 * C₀ * h = 40 * (C₀ * h) := Nat.mul_assoc _ _ _
    have e2 : 2 * C₀ * h = 2 * (C₀ * h) := Nat.mul_assoc _ _ _
    rw [e40, e2]
    omega
  have key := exp_le hd hexp
  have hpow : ((d : ℝ) ^ 2) ^ ((9 * m + 40 * C₀ * h + 80) / 40) *
      (d : ℝ) ^ ((m + 2 * C₀ * h + 6) / 2) * (d : ℝ) ^ (2 * C₀ * h + 8) =
      (d : ℝ) ^ (2 * ((9 * m + 40 * C₀ * h + 80) / 40) + (m + 2 * C₀ * h + 6) / 2 +
        (2 * C₀ * h + 8)) := by
    rw [← pow_mul, ← pow_add, ← pow_add]
  calc _ ≤ (if Crowded H X par ((3 * m + 1) / 2) g then ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X g)
          else 0) * (2 * ((2 * ((d : ℝ) ^ 2) ^ ((9 * m + 40 * C₀ * h + 80) / 40)) *
            ((2 * (d : ℝ) ^ ((m + 2 * C₀ * h + 6) / 2)) *
              (((d : ℝ) + 1) * (d : ℝ) ^ (2 * C₀ * h + 8) * ((d : ℝ)⁻¹) ^ m)))) := by
        refine mul_le_mul_of_nonneg_left ?_ hα
        refine mul_le_mul hS1 ?_ (by positivity) (by norm_num)
        refine mul_le_mul hS2 ?_ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right hS3 hρ
    _ = 8 * ((d : ℝ) + 1) * (if Crowded H X par ((3 * m + 1) / 2) g then
          ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X g) else 0) *
          ((d : ℝ) ^ (2 * ((9 * m + 40 * C₀ * h + 80) / 40) + (m + 2 * C₀ * h + 6) / 2 +
            (2 * C₀ * h + 8)) * ((d : ℝ)⁻¹) ^ m) := by
        rw [← hpow]
        ring
    _ ≤ 8 * ((d : ℝ) + 1) * (if Crowded H X par ((3 * m + 1) / 2) g then
          ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X g) else 0) *
          ((d : ℝ) ^ 15 * ((d : ℝ)⁻¹) ^ ((1 / 20 : ℝ) * (m : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = _ := by ring

end box

/-! ### The generic summation -/

/-- **[FD-SUM], generic form**: for a breadth-first forest of a graph `H` of maximum degree `d + 1`,
any set of chords each carrying an (F7) witness has total weight at most
`8(d+1)d^{15} · remW (1/20) A h`, when `A ≥ 100 C₀`. -/
theorem sum_generic {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) (X : Finset V)
    (par : V → Option V) (hpar : IsBFSForest H X par) {d : ℕ} (hd : 2 ≤ d)
    (hdeg : ∀ (x : V) (s : Finset V), (∀ y ∈ s, H.Adj x y) → s.card ≤ d + 1)
    (C₀ A h : ℕ) (hA : 100 * C₀ ≤ A) (E : Finset (Sym2 V)) (hE : E ⊆ chords H X par)
    (hW : ∀ e ∈ E, FdF7Wit H X par C₀ A h e) :
    ∑ e ∈ E, ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X e) ≤
      8 * ((d : ℝ) + 1) * (d : ℝ) ^ 15 * remW H X d par (1 / 20) A h := by
  classical
  have hd1 : 1 ≤ d := by omega
  have hcov := sum_le_cover E
    (((range (Fintype.card V + 1)).filter (fun m => 2 * A * h < m)) ×ˢ ((chords H X par) ×ˢ
      ((univ : Finset V) ×ˢ (range (9 * Fintype.card V + 40 * C₀ * h + 81) ×ˢ
        range (Fintype.card V + 2 * C₀ * h + 7)))))
    (fun y e => witR H X par C₀ h y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2 e)
    (fun e => ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X e)) (fun e _ => by positivity) (by
      intro e he
      obtain ⟨m, hm1, hm2, g, c, b, u, κ, hg, hcr, hc, hb, hdep, hu, h1, h2, hk, hrg⟩ :=
        hW e he
      refine ⟨(m, g, c, b, κ), ?_, hcr, hc, hb, hdep, ⟨u, hu, h1, h2⟩, hk, hrg⟩
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range, Finset.mem_univ,
        true_and]
      exact ⟨⟨by omega, hm1⟩, hg, by omega, by omega⟩)
  refine hcov.trans ?_
  refine (Finset.sum_le_sum (fun y _ => fiber_le hpar hd1 hdeg hE C₀ h y.1 y.2.1 y.2.2.1 y.2.2.2.1
    y.2.2.2.2)).trans ?_
  simp only [Finset.sum_product]
  unfold remW
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun m hm => ?_)
  have hm' : 200 * (C₀ * h) < m := by
    have h1 := (Finset.mem_filter.1 hm).2
    have h2 : 100 * C₀ * h ≤ A * h := Nat.mul_le_mul_right h hA
    have e1 : 100 * C₀ * h = 100 * (C₀ * h) := Nat.mul_assoc _ _ _
    have e2 : 2 * A * h = 2 * (A * h) := Nat.mul_assoc _ _ _
    rw [e1] at h2
    rw [e2] at h1
    omega
  unfold crowdW
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum (fun g _ => box_le hd C₀ h m _ _ hm' g)

end fore_sum_aux

/-! ### The node -/

/-- **[FD-SUM] Summation of the unpaid ears** (forest.md §2.3: "Thus the total unpaid cost is bounded
by `Σ_{D>Ah} Σ_{0≤a≤(1/2−ε)D+O(h)} C d^{-D+2a+O(h)} W_{⌈3D⌉} ≤ Σ_{D>Ah} C d^{-εD} W_{⌈3D⌉}`, where `D`
ranges over positive half-integers and `A` is increased as needed"). The constant is
`C' = 8(d+1)d^{15}` (depending on `d` only); the exterior graph has degree `≤ d + 1`
(`nsum_le_exH_deg`). -/
theorem fore_sum {d : ℕ} (hd : 2 ≤ d) : ForeSumStmt d := by
  intro C₀
  refine ⟨8 * ((d : ℝ) + 1) * (d : ℝ) ^ 15, by positivity, ?_⟩
  intro A hA V _ _ P l hl a ha h hh E hE hW
  exact fore_sum_aux.sum_generic (exH P l) (exX P l) a.1 ha.1 hd (nsum_le_exH_deg P l) C₀ A h hA
    E hE hW

/-- The frozen statement under the name requested by the prover task. -/
theorem fore_sum_proof {d : ℕ} (hd : 2 ≤ d) : ForeSumStmt d :=
  fore_sum hd

end N
end SCForest
end CritFPTAS
