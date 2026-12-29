import CritFPTAS.WalksT2Stmts

/-!
# WALKS-15 (T2), node EDGE-P: the deterministic part of the edge estimate (walks.md lines 416–420)

Source: `proof/walks.md` lines 416–420: "At each vertex the bipartite graph on the two copies of its
ports, with edges `p≠q`, is connected since `d+1 ≥ 3`. Its finite-dimensional Poincaré inequality …
One can use their root mean square `√(a_v/(d+1))` instead … For each oriented edge `u→v`, the counts
`r_u(v)` and `l_v(u)` agree except for the possible contributions of the last and first edges. … Also
`Σ_v(f(v)² − a_v) ≤ 2` by the endpoints. Using `(√a−√b)² ≤ |a−b|` … now gives
`Σ_{{u,v}∈E}(f(u)−f(v))² ≤ C_d(1+H_ν)`", with the full-port sum `portSum` in place of `4dH_ν`.
Frozen statement: `EdgePStmt` (`WalksT2Stmts.lean`), template `edgep_node` (`WalksT2Sub.lean`).
`may_assume`: none. Constant: `C = 60(d+1)`.

## Proof

Write `n = d+1`, `f(v)² = occT v`, `A_v = aPort v`, `P_v = portSum v`, `r_u(v) = rPort u v`,
`l_v(u) = lPort v u`.

1. **Path combinatorics** (per simple path `l`, by induction on `l` through `w15bEP_tri_cons`):
   * `w15bEP_tri_supp`: a consecutive triple `(x,y,z)` of a simple path has `x~y`, `y~z`, `x≠z`; so
     the restricted sums in `aPort`, `rPort`, `lPort` are the unrestricted ones
     (`w15bEP_a_eq`, `w15bEP_r_eq`, `w15bEP_l_eq`).
   * `w15bEP_mid_le`: middle occurrences of `v` `≤ count v l.tail ≤ [v ∈ l]`; hence `A_v ≤ f(v)²`.
   * `w15bEP_mid_total`: there are `|l| − 2` triples; with `Σ_v count v l = |l|` this gives
     `Σ_v (f(v)² − A_v) ≤ 2` (the two endpoints).
   * `w15bEP_R_le` (`R ≤ L + [first pair]`), `w15bEP_R_total`, `w15bEP_L_total` (both `|l|−2`),
     `w15bEP_fp_total` (`≤ 1`): together `Σ_{u,v} |R_l(v,u) − L_l(v,u)| ≤ 2`, i.e.
     `Σ_{u→v} |r_u(v) − l_v(u)| ≤ 2` (first and last edges).
2. **Port Poincaré** (`w15bEP_port`, generic): for `x, y ≥ 0` on the real ports `s`, `|s| ≤ n`,
   `n ≥ 3`, `Σ_s x² = Σ_s y² = A`, and `q ∈ s`:
   `(√A − √n·y_q)² ≤ 12 (Σ_{q'∈s} Σ_{p∈s∖q'} (x_p − y_{q'})² + 2(n − |s|)A)`. Proof: Cauchy–Schwarz
   (`Σ_s x_p ≤ √A·√n`) gives `(√A − √n y)² ≤ Σ_{p∈s}(x_p − y)² + (n−|s|)y²`; the diagonal term
   `(x_q − y_q)²` is `≤ 4(n−|s|)A` if a port is missing, and otherwise `≤ 9D` through the two-step path
   `q → q' → p' → q` of the bipartite graph `K_{n,n}` minus a perfect matching (`n ≥ 3`).
   This replaces the mean/RMS two-step argument of the source by one Cauchy–Schwarz step (same
   content: the RMS `√(A/n)` is compared with each port directly).
3. **Per oriented edge** `u→v`: `f(u) − f(v) = e₁ + … + e₅` with `e₁ = f(u) − √A_u`,
   `e₂ = √A_u − √n√r_u(v)`, `e₃ = √n(√r_u(v) − √l_v(u))`, `e₄ = √n√l_v(u) − √A_v`, `e₅ = √A_v − f(v)`;
   `(Σe)² ≤ 5Σe²`, `(√a − √b)² ≤ |a − b|`, and the port lemma at `u` and at `v`. Summing with degrees
   `≤ n` gives `edgeE ≤ 15n + 60n Σ_v P_v ≤ 60n(1 + Σ_v P_v)`.

## Reused (exact names)

Mathlib: `Real.sum_mul_le_sqrt_mul_sqrt` (Cauchy–Schwarz), `Real.sq_sqrt`, `Real.sqrt_nonneg`,
`Real.sqrt_le_sqrt`, `Finset.sum_comm`, `Finset.sum_comm'`, `Finset.sum_subset`,
`Finset.single_le_sum`, `Finset.sum_le_sum_of_subset_of_nonneg`, `Finset.abs_sum_le_sum_abs`,
`Finset.sum_erase_add`, `Finset.card_erase_of_mem`, `Multiset.sum_count_eq_card`,
`List.Sublist.count_le`, `List.tail_sublist`, `List.count_eq_one_of_mem`, `List.count_eq_zero_of_not_mem`,
`List.isChain_cons_cons`, `List.IsChain.tail`, `SimpleGraph.card_neighborFinset_eq_degree`,
`SimpleGraph.mem_neighborFinset`.
Pattern only: `CriticalCounting.Walks.HardCore.abs_sqrt_sub_sqrt_le` (`Walks/HardCore/Moments.lean:83`;
copied as `w15bEP_sqrt_sub_sq`, since importing that module brings the `HardCore` closure into the
node file); the off-diagonal re-indexing `w15bEP_erase_comm` follows `sum_comm'` as in the sibling
node file `w15bN_edgeh2.lean` (not imported: node files never import each other).

No hypotheses beyond those of the frozen statement; the proof is complete (standard axioms only).
-/

namespace CritFPTAS
namespace Walks
namespace W15b

open Finset

/-! ### 1. Consecutive triples of a list -/

section lists

variable {V : Type*} [DecidableEq V]

/-- Recursion of `triCount` along the list. -/
lemma w15bEP_tri_cons (a b c : V) (rest : List V) (x y z : V) :
    triCount (a :: b :: c :: rest) x y z =
      triCount (b :: c :: rest) x y z + (if a = x ∧ b = y ∧ c = z then 1 else 0) := by
  simp only [triCount, List.drop, List.zip_cons_cons, List.count_cons]
  congr 1
  simp only [beq_iff_eq, Prod.mk.injEq]
  by_cases h : a = x ∧ b = y ∧ c = z
  · simp [h]
  · rw [if_neg h, if_neg]; tauto

lemma w15bEP_tri_short (l : List V) (h : l.length ≤ 2) (x y z : V) : triCount l x y z = 0 := by
  match l, h with
  | [], _ => rfl
  | [_], _ => rfl
  | [_, _], _ => rfl

/-- A consecutive triple `(x, y, z)` of a simple path of `G` has `x ~ y`, `y ~ z` and `x ≠ z`. -/
theorem w15bEP_tri_supp (G : SimpleGraph V) :
    ∀ l : List V, l.Nodup → l.IsChain G.Adj → ∀ x y z : V, triCount l x y z ≠ 0 →
      G.Adj x y ∧ G.Adj y z ∧ x ≠ z
  | [], _, _, x, y, z, h => (h (w15bEP_tri_short _ (by simp) x y z)).elim
  | [_], _, _, x, y, z, h => (h (w15bEP_tri_short _ (by simp) x y z)).elim
  | [_, _], _, _, x, y, z, h => (h (w15bEP_tri_short _ (by simp) x y z)).elim
  | a :: b :: c :: rest, hn, hc, x, y, z, h => by
      rw [w15bEP_tri_cons] at h
      by_cases habc : a = x ∧ b = y ∧ c = z
      · obtain ⟨rfl, rfl, rfl⟩ := habc
        rw [List.isChain_cons_cons, List.isChain_cons_cons] at hc
        refine ⟨hc.1, hc.2.1, ?_⟩
        rintro rfl
        simp at hn
      · rw [if_neg habc, add_zero] at h
        exact w15bEP_tri_supp G (b :: c :: rest) (List.nodup_cons.1 hn).2 hc.tail x y z h

end lists

section sums

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Middle occurrences: `Σ_{x,z} triCount l x v z ≤ count v l.tail`. -/
theorem w15bEP_mid_le : ∀ (l : List V) (v : V), ∑ x, ∑ z, triCount l x v z ≤ l.tail.count v
  | [], v => by simp [w15bEP_tri_short]
  | [_], v => by simp [w15bEP_tri_short]
  | [_, _], v => by simp [w15bEP_tri_short]
  | a :: b :: c :: rest, v => by
      have ih := w15bEP_mid_le (b :: c :: rest) v
      simp only [w15bEP_tri_cons, Finset.sum_add_distrib] at ih ⊢
      have e : (∑ x : V, ∑ z : V, if a = x ∧ b = v ∧ c = z then 1 else 0) =
          if b = v then 1 else 0 := by
        simp only [ite_and]
        simp [Finset.sum_ite_irrel]
      rw [e]
      simp only [List.tail_cons] at ih ⊢
      rw [List.count_cons]
      by_cases hb : b = v <;> simp [hb] at ih ⊢ <;> omega

/-- Total number of consecutive triples: `|l| − 2`. -/
theorem w15bEP_mid_total : ∀ l : List V, ∑ v, ∑ x, ∑ z, triCount l x v z = l.length - 2
  | [] => by simp [w15bEP_tri_short]
  | [_] => by simp [w15bEP_tri_short]
  | [_, _] => by simp [w15bEP_tri_short]
  | a :: b :: c :: rest => by
      have ih := w15bEP_mid_total (b :: c :: rest)
      simp only [w15bEP_tri_cons, Finset.sum_add_distrib] at ih ⊢
      rw [ih]
      have e : (∑ v : V, ∑ x : V, ∑ z : V, if a = x ∧ b = v ∧ c = z then 1 else 0) = 1 := by
        simp only [ite_and]
        simp [Finset.sum_ite_irrel]
      rw [e]
      simp only [List.length_cons]
      omega

/-- Transitions out of the oriented pair `(v, u)` (newest first: `v` then `u`) versus into it:
`R_l(v,u) ≤ L_l(v,u) + [the first pair of l is (v,u)]`. -/
theorem w15bEP_R_le : ∀ (l : List V) (v u : V),
    ∑ p, triCount l v u p ≤ ∑ q, triCount l q v u + (if l.take 2 = [v, u] then 1 else 0)
  | [], v, u => by simp [w15bEP_tri_short]
  | [_], v, u => by simp [w15bEP_tri_short]
  | [_, _], v, u => by simp [w15bEP_tri_short]
  | a :: b :: c :: rest, v, u => by
      have ih := w15bEP_R_le (b :: c :: rest) v u
      simp only [w15bEP_tri_cons, Finset.sum_add_distrib] at ih ⊢
      have e1 : (∑ p : V, if a = v ∧ b = u ∧ c = p then 1 else 0) =
          if a = v ∧ b = u then 1 else 0 := by
        simp only [ite_and]
        simp [Finset.sum_ite_irrel]
      have e2 : (∑ q : V, if a = q ∧ b = v ∧ c = u then 1 else 0) =
          if b = v ∧ c = u then 1 else 0 := by
        simp only [ite_and]
        simp
      rw [e1, e2]
      simp only [List.take, List.cons.injEq, and_true] at ih ⊢
      split_ifs at ih ⊢ <;> omega

/-- `Σ_{u,v} R_l(v,u) = |l| − 2`. -/
theorem w15bEP_R_total : ∀ l : List V, ∑ u, ∑ v, ∑ p, triCount l v u p = l.length - 2
  | [] => by simp [w15bEP_tri_short]
  | [_] => by simp [w15bEP_tri_short]
  | [_, _] => by simp [w15bEP_tri_short]
  | a :: b :: c :: rest => by
      have ih := w15bEP_R_total (b :: c :: rest)
      simp only [w15bEP_tri_cons, Finset.sum_add_distrib] at ih ⊢
      rw [ih]
      have e : (∑ u : V, ∑ v : V, ∑ p : V, if a = v ∧ b = u ∧ c = p then 1 else 0) = 1 := by
        simp only [ite_and]
        simp [Finset.sum_ite_irrel]
      rw [e]
      simp only [List.length_cons]
      omega

/-- `Σ_{u,v} L_l(v,u) = |l| − 2`. -/
theorem w15bEP_L_total : ∀ l : List V, ∑ u, ∑ v, ∑ q, triCount l q v u = l.length - 2
  | [] => by simp [w15bEP_tri_short]
  | [_] => by simp [w15bEP_tri_short]
  | [_, _] => by simp [w15bEP_tri_short]
  | a :: b :: c :: rest => by
      have ih := w15bEP_L_total (b :: c :: rest)
      simp only [w15bEP_tri_cons, Finset.sum_add_distrib] at ih ⊢
      rw [ih]
      have e : (∑ u : V, ∑ v : V, ∑ q : V, if a = q ∧ b = v ∧ c = u then 1 else 0) = 1 := by
        simp only [ite_and]
        simp
      rw [e]
      simp only [List.length_cons]
      omega

/-- At most one first pair. -/
theorem w15bEP_fp_total (l : List V) :
    ∑ u, ∑ v, (if l.take 2 = [v, u] then 1 else 0) ≤ 1 := by
  match l with
  | [] => simp
  | [_] => simp
  | a :: b :: rest =>
      simp only [List.take, List.cons.injEq, and_true]
      simp only [ite_and]
      simp

/-- `Σ_v count v l = |l|`. -/
theorem w15bEP_count_total (l : List V) : ∑ v, l.count v = l.length := by
  have h := Multiset.sum_count_eq_card (s := (univ : Finset V)) (m := (l : Multiset V))
    (fun a _ => mem_univ a)
  simpa using h

/-- Per path: `Σ_{u,v} |R_l(v,u) − L_l(v,u)| ≤ 2` (first and last edges). -/
theorem w15bEP_RL_path (l : List V) :
    ∑ u, ∑ v, |((∑ p, triCount l v u p : ℕ) : ℝ) - ((∑ q, triCount l q v u : ℕ) : ℝ)| ≤ 2 := by
  have hpt : ∀ u v, |((∑ p, triCount l v u p : ℕ) : ℝ) - ((∑ q, triCount l q v u : ℕ) : ℝ)| ≤
      2 * ((if l.take 2 = [v, u] then 1 else 0 : ℕ) : ℝ) - ((∑ p, triCount l v u p : ℕ) : ℝ) +
        ((∑ q, triCount l q v u : ℕ) : ℝ) := by
    intro u v
    have h1 : ((∑ p, triCount l v u p : ℕ) : ℝ) ≤ ((∑ q, triCount l q v u : ℕ) : ℝ) +
        ((if l.take 2 = [v, u] then 1 else 0 : ℕ) : ℝ) := by
      exact_mod_cast w15bEP_R_le l v u
    have h2 : (0 : ℝ) ≤ ((if l.take 2 = [v, u] then 1 else 0 : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [abs_le]; constructor <;> linarith
  have hR : (((∑ u, ∑ v, ∑ p, triCount l v u p : ℕ)) : ℝ) = ((l.length - 2 : ℕ) : ℝ) := by
    rw [w15bEP_R_total]
  have hL : (((∑ u, ∑ v, ∑ q, triCount l q v u : ℕ)) : ℝ) = ((l.length - 2 : ℕ) : ℝ) := by
    rw [w15bEP_L_total]
  have hF : (((∑ u, ∑ v, (if l.take 2 = [v, u] then 1 else 0) : ℕ)) : ℝ) ≤ 1 := by
    exact_mod_cast w15bEP_fp_total l
  push_cast at hR hL hF
  calc ∑ u, ∑ v, |((∑ p, triCount l v u p : ℕ) : ℝ) - ((∑ q, triCount l q v u : ℕ) : ℝ)|
      ≤ ∑ u, ∑ v, (2 * ((if l.take 2 = [v, u] then 1 else 0 : ℕ) : ℝ) -
          ((∑ p, triCount l v u p : ℕ) : ℝ) + ((∑ q, triCount l q v u : ℕ) : ℝ)) :=
        sum_le_sum fun u _ => sum_le_sum fun v _ => hpt u v
    _ = 2 * ∑ u, ∑ v, ((if l.take 2 = [v, u] then 1 else 0 : ℕ) : ℝ) -
          ∑ u, ∑ v, ((∑ p, triCount l v u p : ℕ) : ℝ) +
          ∑ u, ∑ v, ((∑ q, triCount l q v u : ℕ) : ℝ) := by
        simp only [sum_add_distrib, sum_sub_distrib, mul_sum]
    _ ≤ 2 := by
        push_cast
        rw [hR, hL]
        linarith

end sums

/-! ### 2. Elementary inequalities and the port Poincaré lemma -/

section analytic

/-- `(√a − √b)² ≤ |a − b|` (pattern of `CriticalCounting.Walks.HardCore.abs_sqrt_sub_sqrt_le`). -/
lemma w15bEP_sqrt_sub_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (Real.sqrt a - Real.sqrt b) ^ 2 ≤ |a - b| := by
  have hsa := Real.sq_sqrt ha
  have hsb := Real.sq_sqrt hb
  have h1 := Real.sqrt_nonneg a
  have h2 := Real.sqrt_nonneg b
  rcases le_total b a with h | h
  · have h3 := Real.sqrt_le_sqrt h
    rw [abs_of_nonneg (by linarith)]
    nlinarith [mul_nonneg h2 (sub_nonneg.mpr h3)]
  · have h3 := Real.sqrt_le_sqrt h
    rw [abs_of_nonpos (by linarith)]
    nlinarith [mul_nonneg h1 (sub_nonneg.mpr h3)]

lemma w15bEP_sq5 (a b c d e : ℝ) :
    (a + b + c + d + e) ^ 2 ≤ 5 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (a - e),
    sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (b - e), sq_nonneg (c - d), sq_nonneg (c - e),
    sq_nonneg (d - e)]

/-- Re-indexing the off-diagonal pairs: `Σ_{p∈s} Σ_{q∈s∖p} f p q = Σ_{q∈s} Σ_{p∈s∖q} f p q`. -/
lemma w15bEP_erase_comm {α β : Type*} [DecidableEq α] [AddCommMonoid β] (s : Finset α)
    (f : α → α → β) :
    ∑ p ∈ s, ∑ q ∈ s.erase p, f p q = ∑ q ∈ s, ∑ p ∈ s.erase q, f p q :=
  sum_comm' fun p q => by
    simp only [mem_erase]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨Ne.symm h2, h1⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h2, Ne.symm h1, h3⟩⟩

/-- **Port Poincaré.** On the real ports `s` (`|s| ≤ n`, `n ≥ 3`; the `n − |s|` missing ports carry
zeros), for real `x` and nonnegative `y` with `Σ_s x² = Σ_s y² = A` and a real port `q`, the root
mean square `√(A/n)` is close to `y_q`: `(√A − √n·y_q)² ≤ 12 (D + 2(n − |s|)A)` with
`D = Σ_{q'∈s} Σ_{p∈s∖q'} (x_p − y_{q'})²`. -/
lemma w15bEP_port {ι : Type*} [DecidableEq ι] (s : Finset ι) (n : ℕ) (hn : 3 ≤ n)
    (hs : s.card ≤ n) (x y : ι → ℝ) (hy : ∀ i, 0 ≤ y i) {A : ℝ}
    (hxA : ∑ i ∈ s, x i ^ 2 = A) (hyA : ∑ i ∈ s, y i ^ 2 = A) {q : ι} (hq : q ∈ s) :
    (Real.sqrt A - Real.sqrt n * y q) ^ 2 ≤
      12 * (∑ q' ∈ s, ∑ p ∈ s.erase q', (x p - y q') ^ 2 + 2 * ((n : ℝ) - s.card) * A) := by
  set D := ∑ q' ∈ s, ∑ p ∈ s.erase q', (x p - y q') ^ 2 with hD
  have hA0 : 0 ≤ A := hxA ▸ sum_nonneg fun i _ => sq_nonneg (x i)
  have hD0 : 0 ≤ D := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hk0 : (0 : ℝ) ≤ (n : ℝ) - s.card := by
    have : (s.card : ℝ) ≤ n := by exact_mod_cast hs
    linarith
  have hterm : ∀ q' ∈ s, ∀ p ∈ s.erase q', (x p - y q') ^ 2 ≤ D := by
    intro q' hq' p hp
    calc (x p - y q') ^ 2 ≤ ∑ p ∈ s.erase q', (x p - y q') ^ 2 :=
          single_le_sum (f := fun p => (x p - y q') ^ 2) (fun _ _ => sq_nonneg _) hp
      _ ≤ D := single_le_sum (f := fun q' => ∑ p ∈ s.erase q', (x p - y q') ^ 2)
          (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) hq'
  have hinner : ∑ p ∈ s.erase q, (x p - y q) ^ 2 ≤ D :=
    single_le_sum (f := fun q' => ∑ p ∈ s.erase q', (x p - y q') ^ 2)
      (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) hq
  have hyq : y q ^ 2 ≤ A := hyA ▸ single_le_sum (f := fun i => y i ^ 2) (fun _ _ => sq_nonneg _) hq
  have hxq : x q ^ 2 ≤ A := hxA ▸ single_le_sum (f := fun i => x i ^ 2) (fun _ _ => sq_nonneg _) hq
  -- Cauchy–Schwarz: `Σ_s x ≤ √A √n`.
  have hCS : ∑ p ∈ s, x p ≤ Real.sqrt A * Real.sqrt n := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt s x (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow, sum_const, nsmul_eq_mul] at h
    rw [hxA] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg A))
    exact Real.sqrt_le_sqrt (by simpa using (show (s.card : ℝ) ≤ n by exact_mod_cast hs))
  -- Expansion of `Σ_s (x_p − y)²`.
  have hexp : ∑ p ∈ s, (x p - y q) ^ 2 = A - 2 * y q * ∑ p ∈ s, x p + s.card * y q ^ 2 := by
    have : ∀ p ∈ s, (x p - y q) ^ 2 = x p ^ 2 - 2 * y q * x p + y q ^ 2 := fun p _ => by ring
    rw [sum_congr rfl this, sum_add_distrib, sum_sub_distrib, hxA, ← mul_sum, sum_const,
      nsmul_eq_mul]
  have hsplit : ∑ p ∈ s, (x p - y q) ^ 2 = ∑ p ∈ s.erase q, (x p - y q) ^ 2 + (x q - y q) ^ 2 :=
    (sum_erase_add s (fun p => (x p - y q) ^ 2) hq).symm
  have hsA : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA0
  have hsn : Real.sqrt (n : ℝ) ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  have hmain : (Real.sqrt A - Real.sqrt n * y q) ^ 2 ≤
      ∑ p ∈ s, (x p - y q) ^ 2 + ((n : ℝ) - s.card) * y q ^ 2 := by
    rw [hexp]
    have h1 := mul_le_mul_of_nonneg_left hCS (hy q)
    have e : (Real.sqrt A - Real.sqrt n * y q) ^ 2 =
        Real.sqrt A ^ 2 - 2 * y q * (Real.sqrt A * Real.sqrt n) + Real.sqrt (n : ℝ) ^ 2 * y q ^ 2 := by
      ring
    rw [e, hsA, hsn]
    nlinarith
  -- The diagonal term `(x_q − y_q)²`.
  have hdiag : (x q - y q) ^ 2 ≤ 9 * D + 4 * ((n : ℝ) - s.card) * A := by
    by_cases hk : s.card < n
    · have hk1 : (1 : ℝ) ≤ (n : ℝ) - s.card := by
        have : ((s.card + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hk
        push_cast at this
        linarith
      have h1 : (x q - y q) ^ 2 ≤ 4 * A := by nlinarith [sq_nonneg (x q + y q)]
      have h2 : 4 * A ≤ 4 * ((n : ℝ) - s.card) * A := by nlinarith
      linarith
    · have hcard : s.card = n := le_antisymm hs (not_lt.1 hk)
      have hc1 : 0 < (s.erase q).card := by
        rw [card_erase_of_mem hq]; omega
      obtain ⟨q', hq'⟩ := card_pos.1 hc1
      have hc2 : 0 < ((s.erase q).erase q').card := by
        rw [card_erase_of_mem hq', card_erase_of_mem hq]; omega
      obtain ⟨p', hp'⟩ := card_pos.1 hc2
      have hq'q : q' ≠ q := (mem_erase.1 hq').1
      have hq's : q' ∈ s := (mem_erase.1 hq').2
      have hp'q' : p' ≠ q' := (mem_erase.1 hp').1
      have hp'q : p' ≠ q := (mem_erase.1 (mem_erase.1 hp').2).1
      have hp's : p' ∈ s := (mem_erase.1 (mem_erase.1 hp').2).2
      have t1 : (x q - y q') ^ 2 ≤ D := hterm q' hq's q (mem_erase.2 ⟨Ne.symm hq'q, hq⟩)
      have t2 : (x p' - y q') ^ 2 ≤ D := hterm q' hq's p' (mem_erase.2 ⟨hp'q', hp's⟩)
      have t3 : (x p' - y q) ^ 2 ≤ D := hterm q hq p' (mem_erase.2 ⟨hp'q, hp's⟩)
      have h3 : (x q - y q) ^ 2 ≤ 3 * ((x q - y q') ^ 2 + (x p' - y q') ^ 2 + (x p' - y q) ^ 2) := by
        nlinarith [sq_nonneg ((x q - y q') + (x p' - y q')), sq_nonneg ((x q - y q') - (x p' - y q)),
          sq_nonneg ((x p' - y q') + (x p' - y q))]
      have h4 : 0 ≤ 4 * ((n : ℝ) - s.card) * A := by positivity
      linarith
  have hky : ((n : ℝ) - s.card) * y q ^ 2 ≤ ((n : ℝ) - s.card) * A :=
    mul_le_mul_of_nonneg_left hyq hk0
  have hkA : 0 ≤ ((n : ℝ) - s.card) * A := mul_nonneg hk0 hA0
  rw [hsplit] at hmain
  nlinarith

end analytic

/-! ### 3. The port quantities of a law on simple paths -/

section graph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma w15bEP_mem_paths {t : ℕ} {l : List V} (hl : l ∈ pathsT G t) : l.Nodup ∧ l.IsChain G.Adj := by
  simp only [pathsT, mem_filter] at hl
  exact ⟨hl.2.2.1, hl.2.2.2⟩

/-- On a simple path, the pairs of distinct neighbours count all middle occurrences of `v`. -/
lemma w15bEP_a_eq {l : List V} (hn : l.Nodup) (hc : l.IsChain G.Adj) (v : V) :
    ∑ p ∈ G.neighborFinset v, ∑ q ∈ (G.neighborFinset v).erase p, triCount l q v p =
      ∑ x, ∑ z, triCount l x v z := by
  have hz := w15bEP_tri_supp G l hn hc
  conv_rhs => rw [Finset.sum_comm]
  have h1 : ∀ p ∈ G.neighborFinset v,
      ∑ q ∈ (G.neighborFinset v).erase p, triCount l q v p = ∑ q, triCount l q v p := by
    intro p _
    apply Finset.sum_subset (subset_univ _)
    intro q _ hq
    by_contra h
    obtain ⟨h1, -, h3⟩ := hz q v p h
    exact hq (mem_erase.2 ⟨h3, (G.mem_neighborFinset _ _).2 h1.symm⟩)
  rw [Finset.sum_congr rfl h1]
  apply Finset.sum_subset (subset_univ _)
  intro p _ hp
  apply Finset.sum_eq_zero
  intro q _
  by_contra h
  obtain ⟨-, h2, -⟩ := hz q v p h
  exact hp ((G.mem_neighborFinset _ _).2 h2)

lemma w15bEP_r_eq {l : List V} (hn : l.Nodup) (hc : l.IsChain G.Adj) (u v : V) :
    ∑ p ∈ (G.neighborFinset u).erase v, triCount l v u p = ∑ p, triCount l v u p := by
  have hz := w15bEP_tri_supp G l hn hc
  apply Finset.sum_subset (subset_univ _)
  intro p _ hp
  by_contra h
  obtain ⟨-, h2, h3⟩ := hz v u p h
  exact hp (mem_erase.2 ⟨Ne.symm h3, (G.mem_neighborFinset _ _).2 h2⟩)

lemma w15bEP_l_eq {l : List V} (hn : l.Nodup) (hc : l.IsChain G.Adj) (v u : V) :
    ∑ q ∈ (G.neighborFinset v).erase u, triCount l q v u = ∑ q, triCount l q v u := by
  have hz := w15bEP_tri_supp G l hn hc
  apply Finset.sum_subset (subset_univ _)
  intro q _ hq
  by_contra h
  obtain ⟨h1, -, h3⟩ := hz q v u h
  exact hq (mem_erase.2 ⟨h3, (G.mem_neighborFinset _ _).2 h1.symm⟩)

variable {G}

lemma w15bEP_lPort_eq (t : ℕ) (ν : List V → ℝ) (v u : V) :
    lPort G t ν v u = ∑ l ∈ pathsT G t, ν l * ((∑ q, triCount l q v u : ℕ) : ℝ) := by
  unfold lPort transW
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro l hl
  obtain ⟨hn, hc⟩ := w15bEP_mem_paths G hl
  rw [← w15bEP_l_eq G hn hc, Nat.cast_sum, mul_sum]

lemma w15bEP_rPort_eq (t : ℕ) (ν : List V → ℝ) (u v : V) :
    rPort G t ν u v = ∑ l ∈ pathsT G t, ν l * ((∑ p, triCount l v u p : ℕ) : ℝ) := by
  unfold rPort transW
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro l hl
  obtain ⟨hn, hc⟩ := w15bEP_mem_paths G hl
  rw [← w15bEP_r_eq G hn hc, Nat.cast_sum, mul_sum]

lemma w15bEP_aPort_eq (t : ℕ) (ν : List V → ℝ) (v : V) :
    aPort G t ν v = ∑ l ∈ pathsT G t, ν l * ((∑ x, ∑ z, triCount l x v z : ℕ) : ℝ) := by
  unfold aPort lPort transW
  rw [Finset.sum_congr rfl (fun p _ => Finset.sum_comm), Finset.sum_comm]
  apply sum_congr rfl
  intro l hl
  obtain ⟨hn, hc⟩ := w15bEP_mem_paths G hl
  rw [← w15bEP_a_eq G hn hc, Nat.cast_sum, mul_sum]
  apply sum_congr rfl
  intro p _
  rw [Nat.cast_sum, mul_sum]

lemma w15bEP_occ_eq (t : ℕ) (ν : List V → ℝ) (x : V) :
    occT G t ν x = ∑ l ∈ pathsT G t, ν l * ((l.count x : ℕ) : ℝ) := by
  unfold occT
  apply sum_congr rfl
  intro l hl
  obtain ⟨hn, -⟩ := w15bEP_mem_paths G hl
  by_cases hx : x ∈ l
  · rw [if_pos hx, List.count_eq_one_of_mem hn hx]; simp
  · rw [if_neg hx, List.count_eq_zero_of_not_mem hx]; simp

variable {t : ℕ} {ν : List V → ℝ}

lemma w15bEP_transW_nonneg (hν : IsLawOn (pathsT G t) ν) (v p q : V) : 0 ≤ transW G t ν v p q :=
  sum_nonneg fun l hl => mul_nonneg (hν.1 l hl) (Nat.cast_nonneg _)

lemma w15bEP_lPort_nonneg (hν : IsLawOn (pathsT G t) ν) (v p : V) : 0 ≤ lPort G t ν v p :=
  sum_nonneg fun _ _ => w15bEP_transW_nonneg hν _ _ _

lemma w15bEP_rPort_nonneg (hν : IsLawOn (pathsT G t) ν) (v q : V) : 0 ≤ rPort G t ν v q :=
  sum_nonneg fun _ _ => w15bEP_transW_nonneg hν _ _ _

lemma w15bEP_aPort_nonneg (hν : IsLawOn (pathsT G t) ν) (v : V) : 0 ≤ aPort G t ν v :=
  sum_nonneg fun _ _ => w15bEP_lPort_nonneg hν _ _

/-- `Σ_q r_v(q) = a_v`. -/
lemma w15bEP_sum_rPort (v : V) :
    ∑ q ∈ G.neighborFinset v, rPort G t ν v q = aPort G t ν v := by
  unfold rPort aPort lPort
  exact (w15bEP_erase_comm _ (fun p q => transW G t ν v p q)).symm

lemma w15bEP_portSum_nonneg {d : ℕ} (hν : IsLawOn (pathsT G t) ν) (v : V)
    (hdeg : G.degree v ≤ d + 1) : 0 ≤ portSum G d t ν v := by
  unfold portSum
  have h1 : (0 : ℝ) ≤ (d : ℝ) + 1 - G.degree v := by
    have : (G.degree v : ℝ) ≤ d + 1 := by exact_mod_cast hdeg
    linarith
  have h2 := w15bEP_aPort_nonneg hν v
  have h3 : 0 ≤ ∑ p ∈ G.neighborFinset v, ∑ q ∈ (G.neighborFinset v).erase p,
      (Real.sqrt (lPort G t ν v p) - Real.sqrt (rPort G t ν v q)) ^ 2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) h1) h2
  linarith

/-- `a_v ≤ f(v)²`. -/
lemma w15bEP_aPort_le_occ (hν : IsLawOn (pathsT G t) ν) (v : V) : aPort G t ν v ≤ occT G t ν v := by
  rw [w15bEP_aPort_eq, w15bEP_occ_eq]
  apply sum_le_sum
  intro l hl
  apply mul_le_mul_of_nonneg_left _ (hν.1 l hl)
  exact_mod_cast (w15bEP_mid_le l v).trans ((List.tail_sublist l).count_le v)

/-- `Σ_v (f(v)² − a_v) ≤ 2` (the endpoints). -/
lemma w15bEP_occ_sub (hν : IsLawOn (pathsT G t) ν) :
    ∑ v, (occT G t ν v - aPort G t ν v) ≤ 2 := by
  have hv : ∀ v, occT G t ν v - aPort G t ν v = ∑ l ∈ pathsT G t,
      ν l * (((l.count v : ℕ) : ℝ) - ((∑ x, ∑ z, triCount l x v z : ℕ) : ℝ)) := by
    intro v
    rw [w15bEP_occ_eq, w15bEP_aPort_eq, ← sum_sub_distrib]
    simp only [mul_sub]
  rw [sum_congr rfl (fun v _ => hv v), Finset.sum_comm]
  calc ∑ l ∈ pathsT G t, ∑ v, ν l * (((l.count v : ℕ) : ℝ) - ((∑ x, ∑ z, triCount l x v z : ℕ) : ℝ))
      ≤ ∑ l ∈ pathsT G t, ν l * 2 := by
        apply sum_le_sum
        intro l hl
        rw [← mul_sum]
        apply mul_le_mul_of_nonneg_left _ (hν.1 l hl)
        rw [sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum, w15bEP_count_total, w15bEP_mid_total]
        have h : l.length ≤ (l.length - 2) + 2 := by omega
        have h' : ((l.length : ℕ) : ℝ) ≤ ((l.length - 2 : ℕ) : ℝ) + 2 := by exact_mod_cast h
        linarith
    _ = 2 := by rw [← sum_mul, hν.2, one_mul]

/-- `Σ_{u→v} |r_u(v) − l_v(u)| ≤ 2` (first and last edges). -/
lemma w15bEP_rl_sub (hν : IsLawOn (pathsT G t) ν) :
    ∑ u, ∑ v ∈ G.neighborFinset u, |rPort G t ν u v - lPort G t ν v u| ≤ 2 := by
  have hpt : ∀ u v, |rPort G t ν u v - lPort G t ν v u| ≤ ∑ l ∈ pathsT G t, ν l *
      |((∑ p, triCount l v u p : ℕ) : ℝ) - ((∑ q, triCount l q v u : ℕ) : ℝ)| := by
    intro u v
    rw [w15bEP_rPort_eq, w15bEP_lPort_eq, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun l hl => ?_))
    rw [← mul_sub, abs_mul, abs_of_nonneg (hν.1 l hl)]
  calc ∑ u, ∑ v ∈ G.neighborFinset u, |rPort G t ν u v - lPort G t ν v u|
      ≤ ∑ u, ∑ v, ∑ l ∈ pathsT G t, ν l *
          |((∑ p, triCount l v u p : ℕ) : ℝ) - ((∑ q, triCount l q v u : ℕ) : ℝ)| := by
        apply sum_le_sum
        intro u _
        refine (sum_le_sum fun v _ => hpt u v).trans ?_
        apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
        intro v _ _
        exact sum_nonneg fun l hl => mul_nonneg (hν.1 l hl) (abs_nonneg _)
    _ = ∑ l ∈ pathsT G t, ν l * ∑ u, ∑ v,
          |((∑ p, triCount l v u p : ℕ) : ℝ) - ((∑ q, triCount l q v u : ℕ) : ℝ)| := by
        rw [Finset.sum_congr rfl (fun u _ => Finset.sum_comm), Finset.sum_comm]
        apply sum_congr rfl
        intro l _
        rw [mul_sum]
        apply sum_congr rfl
        intro u _
        rw [mul_sum]
    _ ≤ ∑ l ∈ pathsT G t, ν l * 2 :=
        sum_le_sum fun l hl => mul_le_mul_of_nonneg_left (w15bEP_RL_path l) (hν.1 l hl)
    _ = 2 := by rw [← sum_mul, hν.2, one_mul]

variable (G)

omit [DecidableEq V] in
/-- `Σ_u Σ_{v~u} g(u) ≤ (d+1) Σ_u g(u)` for `g ≥ 0`. -/
lemma w15bEP_deg_out {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d + 1) (g : V → ℝ) (hg : ∀ v, 0 ≤ g v) :
    ∑ u, ∑ _v ∈ G.neighborFinset u, g u ≤ ((d : ℝ) + 1) * ∑ u, g u := by
  rw [mul_sum]
  apply sum_le_sum
  intro u _
  rw [sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (hg u)
  exact_mod_cast hdeg u

omit [DecidableEq V] in
/-- `Σ_u Σ_{v~u} g(v) ≤ (d+1) Σ_v g(v)` for `g ≥ 0`. -/
lemma w15bEP_deg_in {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d + 1) (g : V → ℝ) (hg : ∀ v, 0 ≤ g v) :
    ∑ u, ∑ v ∈ G.neighborFinset u, g v ≤ ((d : ℝ) + 1) * ∑ v, g v := by
  have e : ∑ u, ∑ v ∈ G.neighborFinset u, g v = ∑ v, ∑ _u ∈ G.neighborFinset v, g v :=
    sum_comm' fun u v => by
      simp only [mem_univ, true_and, and_true, SimpleGraph.mem_neighborFinset]
      exact G.adj_comm u v
  rw [e]
  exact w15bEP_deg_out G hdeg g hg

end graph

/-! ### 4. The node -/

/-- **EDGE-P** (walks.md lines 416–420, deterministic part of the edge estimate):
`Σ_{{u,v}∈E}(f(u) − f(v))² ≤ C_d (1 + Σ_v portSum_v)` with `f = √occT`, `C_d = 60(d+1)`. -/
theorem edgep_proof {d : ℕ} (hd : 2 ≤ d) : EdgePStmt d := by
  refine ⟨60 * ((d : ℝ) + 1), ?_⟩
  intro V _ _ G _ hdeg t ν hν
  have hn3 : 3 ≤ d + 1 := by omega
  have hnR : ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 := by push_cast; ring
  have hn0 : (0 : ℝ) ≤ (d : ℝ) + 1 := by positivity
  -- abbreviations
  set occ : V → ℝ := fun x => occT G t ν x with hocc
  set A : V → ℝ := fun x => aPort G t ν x with hA
  set P : V → ℝ := fun x => portSum G d t ν x with hP
  have hocc0 : ∀ x, 0 ≤ occ x := fun x => sum_nonneg fun l hl => mul_nonneg (hν.1 l hl) (by
    split_ifs <;> norm_num)
  have hA0 : ∀ x, 0 ≤ A x := fun x => w15bEP_aPort_nonneg hν x
  have hAo : ∀ x, A x ≤ occ x := fun x => w15bEP_aPort_le_occ hν x
  have hP0 : ∀ x, 0 ≤ P x := fun x => w15bEP_portSum_nonneg hν x (hdeg x)
  have hδ0 : ∀ x, 0 ≤ occ x - A x := fun x => sub_nonneg.2 (hAo x)
  -- the two forms of `portSum`
  have hPa : ∀ u, ∑ q' ∈ G.neighborFinset u, ∑ p ∈ (G.neighborFinset u).erase q',
      (Real.sqrt (lPort G t ν u p) - Real.sqrt (rPort G t ν u q')) ^ 2 +
        2 * (((d + 1 : ℕ) : ℝ) - (G.neighborFinset u).card) * A u = P u := by
    intro u
    simp only [hP, hA, portSum, SimpleGraph.card_neighborFinset_eq_degree, hnR]
    rw [← w15bEP_erase_comm]
  have hPb : ∀ u, ∑ q' ∈ G.neighborFinset u, ∑ p ∈ (G.neighborFinset u).erase q',
      (Real.sqrt (rPort G t ν u p) - Real.sqrt (lPort G t ν u q')) ^ 2 +
        2 * (((d + 1 : ℕ) : ℝ) - (G.neighborFinset u).card) * A u = P u := by
    intro u
    simp only [hP, hA, portSum, SimpleGraph.card_neighborFinset_eq_degree, hnR]
    refine congrArg (fun y : ℝ => y + (_ : ℝ)) ?_
    apply sum_congr rfl
    intro q' _
    apply sum_congr rfl
    intro p _
    ring
  -- the port lemma at `u` (toward `r`) and at `v` (toward `l`)
  have hsl : ∀ u, ∑ p ∈ G.neighborFinset u, Real.sqrt (lPort G t ν u p) ^ 2 = A u := by
    intro u
    simp only [hA, aPort]
    exact sum_congr rfl fun p _ => Real.sq_sqrt (w15bEP_lPort_nonneg hν u p)
  have hsr : ∀ u, ∑ p ∈ G.neighborFinset u, Real.sqrt (rPort G t ν u p) ^ 2 = A u := by
    intro u
    simp only [hA]
    rw [← w15bEP_sum_rPort]
    exact sum_congr rfl fun p _ => Real.sq_sqrt (w15bEP_rPort_nonneg hν u p)
  have hportR : ∀ u, ∀ v ∈ G.neighborFinset u,
      (Real.sqrt (A u) - Real.sqrt ((d : ℝ) + 1) * Real.sqrt (rPort G t ν u v)) ^ 2 ≤ 12 * P u := by
    intro u v hv
    have h := w15bEP_port (G.neighborFinset u) (d + 1) hn3
      ((SimpleGraph.card_neighborFinset_eq_degree G u).trans_le (hdeg u))
      (fun p => Real.sqrt (lPort G t ν u p)) (fun q => Real.sqrt (rPort G t ν u q))
      (fun _ => Real.sqrt_nonneg _) (hsl u) (hsr u) hv
    rw [hPa u, hnR] at h
    exact h
  have hportL : ∀ v, ∀ u ∈ G.neighborFinset v,
      (Real.sqrt ((d : ℝ) + 1) * Real.sqrt (lPort G t ν v u) - Real.sqrt (A v)) ^ 2 ≤ 12 * P v := by
    intro v u hu
    have h := w15bEP_port (G.neighborFinset v) (d + 1) hn3
      ((SimpleGraph.card_neighborFinset_eq_degree G v).trans_le (hdeg v))
      (fun p => Real.sqrt (rPort G t ν v p)) (fun q => Real.sqrt (lPort G t ν v q))
      (fun _ => Real.sqrt_nonneg _) (hsr v) (hsl v) hu
    rw [hPb v, hnR] at h
    calc (Real.sqrt ((d : ℝ) + 1) * Real.sqrt (lPort G t ν v u) - Real.sqrt (A v)) ^ 2
        = (Real.sqrt (A v) - Real.sqrt ((d : ℝ) + 1) * Real.sqrt (lPort G t ν v u)) ^ 2 := by ring
      _ ≤ 12 * P v := h
  -- the per-edge bound
  have key : ∀ u, ∀ v ∈ G.neighborFinset u,
      (Real.sqrt (occ u) - Real.sqrt (occ v)) ^ 2 ≤
        5 * ((occ u - A u) + (occ v - A v) + 12 * P u + 12 * P v +
          ((d : ℝ) + 1) * |rPort G t ν u v - lPort G t ν v u|) := by
    intro u v hv
    have huv : u ∈ G.neighborFinset v :=
      (G.mem_neighborFinset _ _).2 ((G.mem_neighborFinset _ _).1 hv).symm
    set sn := Real.sqrt ((d : ℝ) + 1)
    set r := rPort G t ν u v
    set lv := lPort G t ν v u
    have hr0 : 0 ≤ r := w15bEP_rPort_nonneg hν u v
    have hl0 : 0 ≤ lv := w15bEP_lPort_nonneg hν v u
    have e : Real.sqrt (occ u) - Real.sqrt (occ v) =
        (Real.sqrt (occ u) - Real.sqrt (A u)) + (Real.sqrt (A u) - sn * Real.sqrt r) +
          (sn * Real.sqrt r - sn * Real.sqrt lv) + (sn * Real.sqrt lv - Real.sqrt (A v)) +
            (Real.sqrt (A v) - Real.sqrt (occ v)) := by ring
    have e1 : (Real.sqrt (occ u) - Real.sqrt (A u)) ^ 2 ≤ occ u - A u := by
      have := w15bEP_sqrt_sub_sq (hocc0 u) (hA0 u)
      rwa [abs_of_nonneg (hδ0 u)] at this
    have e5 : (Real.sqrt (A v) - Real.sqrt (occ v)) ^ 2 ≤ occ v - A v := by
      have := w15bEP_sqrt_sub_sq (hA0 v) (hocc0 v)
      rwa [abs_sub_comm, abs_of_nonneg (hδ0 v)] at this
    have e3 : (sn * Real.sqrt r - sn * Real.sqrt lv) ^ 2 ≤ ((d : ℝ) + 1) * |r - lv| := by
      have h1 := w15bEP_sqrt_sub_sq hr0 hl0
      have h2 : sn ^ 2 = (d : ℝ) + 1 := Real.sq_sqrt hn0
      calc (sn * Real.sqrt r - sn * Real.sqrt lv) ^ 2
          = sn ^ 2 * (Real.sqrt r - Real.sqrt lv) ^ 2 := by ring
        _ ≤ ((d : ℝ) + 1) * |r - lv| := by rw [h2]; exact mul_le_mul_of_nonneg_left h1 hn0
    have e2 := hportR u v hv
    have e4 := hportL v u huv
    rw [e]
    refine (w15bEP_sq5 _ _ _ _ _).trans ?_
    linarith
  -- summation
  have hS1 := w15bEP_deg_out G hdeg (fun x => occ x - A x) hδ0
  have hS2 := w15bEP_deg_in G hdeg (fun x => occ x - A x) hδ0
  have hS3 := w15bEP_deg_out G hdeg P hP0
  have hS4 := w15bEP_deg_in G hdeg P hP0
  have hδ : ∑ x, (occ x - A x) ≤ 2 := w15bEP_occ_sub hν
  have hrl := w15bEP_rl_sub hν
  have hPs : 0 ≤ ∑ x, P x := sum_nonneg fun x _ => hP0 x
  unfold edgeE
  calc (1 / 2) * ∑ x, ∑ y ∈ G.neighborFinset x,
        ((fun x => Real.sqrt (occT G t ν x)) x - (fun x => Real.sqrt (occT G t ν x)) y) ^ 2
      ≤ (1 / 2) * ∑ u, ∑ v ∈ G.neighborFinset u,
          5 * ((occ u - A u) + (occ v - A v) + 12 * P u + 12 * P v +
            ((d : ℝ) + 1) * |rPort G t ν u v - lPort G t ν v u|) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact sum_le_sum fun u _ => sum_le_sum fun v hv => key u v hv
    _ = (5 / 2) * ((∑ u, ∑ _v ∈ G.neighborFinset u, (occ u - A u)) +
          (∑ u, ∑ v ∈ G.neighborFinset u, (occ v - A v)) +
          12 * (∑ u, ∑ _v ∈ G.neighborFinset u, P u) + 12 * (∑ u, ∑ v ∈ G.neighborFinset u, P v) +
          ((d : ℝ) + 1) * ∑ u, ∑ v ∈ G.neighborFinset u, |rPort G t ν u v - lPort G t ν v u|) := by
        simp only [← mul_sum, sum_add_distrib]
        ring
    _ ≤ 60 * ((d : ℝ) + 1) * (1 + ∑ v, portSum G d t ν v) := by
        have h5 : ((d : ℝ) + 1) * ∑ u, ∑ v ∈ G.neighborFinset u,
            |rPort G t ν u v - lPort G t ν v u| ≤ ((d : ℝ) + 1) * 2 :=
          mul_le_mul_of_nonneg_left hrl hn0
        have h1 : ((d : ℝ) + 1) * ∑ x, (occ x - A x) ≤ ((d : ℝ) + 1) * 2 :=
          mul_le_mul_of_nonneg_left hδ hn0
        have hPe : ∑ v, portSum G d t ν v = ∑ x, P x := rfl
        rw [hPe]
        nlinarith

/-- The template name (`WalksT2Sub.lean`), same type. -/
theorem edgep_node {d : ℕ} (hd : 2 ≤ d) : EdgePStmt d := edgep_proof hd

end W15b
end Walks
end CritFPTAS
