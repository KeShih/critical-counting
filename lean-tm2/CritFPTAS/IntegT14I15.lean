import CritFPTAS.IntegT14Draw
import CritFPTAS.IntegI13

/-!
# (I14) proof DAG: the tuple bound and the pieces of (I15)

Source: `proof/integration.md` lines 60–69:

> Let `F,F'` be the random sets of queried sites in two independent suffixes `Q,Q'`, and let `N`
> count first suffix steps having a query in `F'` … Then `E e^{t(|F∩F'|+N+N')} ≤ (n+2)^C` (I15)
> for some `t>0`. In fact for one tuple and deterministic `0≤w_z≤1`, at `0<t≤a`,
> `E e^{t∑_{z∈T}w_z} ≤ 1+t∑_z w_z E[e^{a|T|}1_{z∈T}]` … Given both walks and `F'`, let
> `b=J^⊤v(Q)` and `b'_z=min(1,b_z)`. Bound the sites with `b_z≥1` deterministically by their count
> in `F'` and use the tuple bound on the others. This gives a conditional exponential bound
> `exp(t⟨b',1_{F'}⟩)` for `|F∩F'|`. Use the same tuple bound in the other draws to obtain
> `exp(t v(Q)^⊤JJ^⊤v(Q'))`, controlled by (I13). For `N` alone the tuple bound gives
> `exp(t v(Q)^⊤J1_{F'})` before integrating the second set.

* `trial_tuple_le` — the tuple bound for one trial;
* `step_tuple_le` — the tuple bound for the joint tuple and the arrival neighbourhood of a step:
  `E exp(t ∑_{z∈Q} w_z) ≤ exp(t ∑_z w_z (J + nbr2)(cur, z))`;
* `stepSum0_eq_sites` — a step sum of a function of the current vertex along a live suffix is the
  sum over its (distinct) departure sites;
* `cond_inter_le` — the conditional bound `E_D exp(t|F∩F'|) ≤ exp(t ∑_{z∈F'} min(1, b_z))`;
* `cond_inter_le'` — then `E_{D'} exp(t ∑_{z∈F'} b'_z) ≤ exp(t ∑_{c,c'} (J''J''ᵀ)(c,c'))`;
* `cond_hits_le` — `E_D exp(t N) ≤ exp(t ∑_{c ∈ sites} ∑_{z∈F'} J''(c,z))`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace I14

open Finset

theorem sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α] (s : Finset ι) (t : ι → Finset α)
    (w : α → ℝ) (hw : ∀ z, 0 ≤ w z) :
    ∑ z ∈ s.biUnion t, w z ≤ ∑ x ∈ s, ∑ z ∈ t x, w z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hu := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := w)
    have hi : 0 ≤ ∑ z ∈ t a ∩ s.biUnion t, w z := Finset.sum_nonneg fun z _ => hw z
    linarith

section Tuple

variable {V : Type*} [DecidableEq V] [Fintype V] {d : ℕ} (P : DirectedProblem V d)
variable (𝔗 : PublicTable V d)

/-- **The tuple bound for one trial** (integration.md lines 64–67, from `e^s − 1 ≤ s e^s`). -/
theorem trial_tuple_le {a t : ℝ} (ht0 : 0 ≤ t) (hta : t ≤ a) (w : V → ℝ) (hw0 : ∀ z, 0 ≤ w z)
    (hw1 : ∀ z, w z ≤ 1) (x : Fin 𝔗.k) (tt : ℕ) (p : Option V) (c : V) (ℓ : Letter d) :
    ∑ T ∈ 𝔗.supp x tt p c ℓ, (𝔗.law x tt p c ℓ T : ℝ) * Real.exp (t * ∑ z ∈ T.toFinset, w z) ≤
      1 + t * ∑ z, w z * ∑ T ∈ 𝔗.supp x tt p c ℓ,
        (𝔗.law x tt p c ℓ T : ℝ) * Real.exp (a * T.length) * (if z ∈ T then 1 else 0) := by
  have hlaw : ∀ T, (0 : ℝ) ≤ 𝔗.law x tt p c ℓ T := fun T => by
    exact_mod_cast 𝔗.law_nonneg _ _ _ _ _ _
  have hsum1 : ∑ T ∈ 𝔗.supp x tt p c ℓ, (𝔗.law x tt p c ℓ T : ℝ) = 1 := by
    exact_mod_cast 𝔗.law_sum x tt p c ℓ
  have hpt : ∀ T : List V, Real.exp (t * ∑ z ∈ T.toFinset, w z) ≤
      1 + t * ∑ z, w z * (Real.exp (a * T.length) * (if z ∈ T then 1 else 0)) := by
    intro T
    set s := t * ∑ z ∈ T.toFinset, w z with hs
    have hs0 : 0 ≤ s := mul_nonneg ht0 (Finset.sum_nonneg fun z _ => hw0 z)
    have hsle : s ≤ a * T.length := by
      have h1 : ∑ z ∈ T.toFinset, w z ≤ (T.toFinset.card : ℝ) := by
        calc ∑ z ∈ T.toFinset, w z ≤ ∑ _z ∈ T.toFinset, (1 : ℝ) :=
              Finset.sum_le_sum fun z _ => hw1 z
          _ = (T.toFinset.card : ℝ) := by simp
      have h2 : (T.toFinset.card : ℝ) ≤ T.length := by exact_mod_cast List.toFinset_card_le T
      have h3 : 0 ≤ ∑ z ∈ T.toFinset, w z := Finset.sum_nonneg fun z _ => hw0 z
      have ha0 : 0 ≤ a := ht0.trans hta
      calc s = t * ∑ z ∈ T.toFinset, w z := rfl
        _ ≤ a * ∑ z ∈ T.toFinset, w z := mul_le_mul_of_nonneg_right hta h3
        _ ≤ a * T.length := mul_le_mul_of_nonneg_left (h1.trans h2) ha0
    have hp := tuple_exp_pointwise hs0
    have hexp : Real.exp s ≤ Real.exp (a * T.length) := Real.exp_le_exp.2 hsle
    have hsum : s * Real.exp (a * T.length) =
        t * ∑ z, w z * (Real.exp (a * T.length) * (if z ∈ T then 1 else 0)) := by
      rw [hs, mul_assoc]
      congr 1
      rw [Finset.sum_mul]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun z => z ∈ T)]
      rw [Finset.sum_eq_zero (s := Finset.univ.filter fun z => z ∉ T) (fun z hz => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
        rw [if_neg hz]; ring), add_zero]
      have : (Finset.univ.filter fun z => z ∈ T) = T.toFinset := by ext; simp
      rw [this]
      refine Finset.sum_congr rfl fun z hz => ?_
      rw [if_pos (List.mem_toFinset.1 hz)]; ring
    nlinarith [mul_le_mul_of_nonneg_left hexp hs0]
  calc ∑ T ∈ 𝔗.supp x tt p c ℓ, (𝔗.law x tt p c ℓ T : ℝ) * Real.exp (t * ∑ z ∈ T.toFinset, w z)
      ≤ ∑ T ∈ 𝔗.supp x tt p c ℓ, (𝔗.law x tt p c ℓ T : ℝ) *
          (1 + t * ∑ z, w z * (Real.exp (a * T.length) * (if z ∈ T then 1 else 0))) :=
        Finset.sum_le_sum fun T _ => mul_le_mul_of_nonneg_left (hpt T) (hlaw T)
    _ = 1 + t * ∑ z, w z * ∑ T ∈ 𝔗.supp x tt p c ℓ,
          (𝔗.law x tt p c ℓ T : ℝ) * Real.exp (a * T.length) * (if z ∈ T then 1 else 0) := by
        simp only [mul_add, mul_one, Finset.sum_add_distrib, hsum1]
        congr 1
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun T _ => by ring

/-- **The tuple bound at a step** (joint tuple of the `k` trials and the closed neighbourhood of
the arrival): for weights in `[0,1]` and `0 ≤ t ≤ a`,
`E_T exp(t ∑_{z ∈ Q(T)} w_z) ≤ exp(t ∑_z w_z (J(c,z) + nbr2(c,z)))`. -/
theorem step_tuple_le {a CJ t : ℝ} (hCJ : 0 ≤ CJ) {J : V → V → ℝ} (hJ : RowColBounded J CJ)
    (hA2 : 𝔗.A2 a J) (ht0 : 0 ≤ t) (hta : t ≤ a) (w : V → ℝ) (hw0 : ∀ z, 0 ≤ w z)
    (hw1 : ∀ z, w z ≤ 1) (tt : ℕ) (s : WalkState V) (hc : s.cur ∈ s.R) (hR : s.R ⊆ P.S)
    (ℓ : Letter d) :
    ∑ T ∈ Fintype.piFinset (fun x => 𝔗.supp x tt s.pred s.cur ℓ),
      (∏ x, (𝔗.law x tt s.pred s.cur ℓ (T x) : ℝ)) *
        Real.exp (t * ∑ z ∈ qSitesAt P 𝔗 s ℓ T, w z) ≤
      Real.exp (t * ∑ z, w z * (J s.cur z + nbr2 P s.cur z)) := by
  classical
  set N : Finset V := arrNbhd P s ℓ with hN
  have hNb : ∑ z ∈ N, w z ≤ ∑ z, w z * nbr2 P s.cur z := by
    rw [hN]
    unfold arrNbhd
    cases hs : P.step s ℓ with
    | none =>
      simp only [Finset.sum_empty]
      exact Finset.sum_nonneg fun z _ => mul_nonneg (hw0 z) (nbr2_nonneg P _ _)
    | some s' =>
      simp only
      obtain ⟨u, hu, huR, rfl⟩ := P.step_eq_some hs
      have hcu : (I12.Gs P).Adj s.cur u := ⟨(P.slot_adj _ _ _ _ hu).1, hR hc, hR huR⟩
      calc ∑ z ∈ insert u (Finset.univ.filter fun z => (I12.Gs P).Adj u z), w z
          ≤ ∑ z ∈ insert u (Finset.univ.filter fun z => (I12.Gs P).Adj u z),
              w z * nbr2 P s.cur z := Finset.sum_le_sum fun z hz => by
            have h1 : 1 ≤ nbr2 P s.cur z := by
              rcases Finset.mem_insert.1 hz with rfl | hz
              · exact le_nbr2 P hcu (Or.inl rfl)
              · exact le_nbr2 P hcu (Or.inr (Finset.mem_filter.1 hz).2)
            nlinarith [hw0 z]
        _ ≤ ∑ z, w z * nbr2 P s.cur z :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun z _ _ => mul_nonneg (hw0 z) (nbr2_nonneg P _ _))
  have hQ : ∀ T : Fin 𝔗.k → List V, ∑ z ∈ qSitesAt P 𝔗 s ℓ T, w z ≤
      ∑ x, ∑ z ∈ (T x).toFinset, w z + ∑ z ∈ N, w z := by
    intro T
    unfold qSitesAt
    have hu := Finset.sum_union_inter (s₁ := Finset.univ.biUnion fun x => (T x).toFinset)
      (s₂ := N) (f := w)
    have hi : 0 ≤ ∑ z ∈ (Finset.univ.biUnion fun x => (T x).toFinset) ∩ N, w z :=
      Finset.sum_nonneg fun z _ => hw0 z
    have hb := sum_biUnion_le_of_nonneg Finset.univ (fun x => (T x).toFinset) w hw0
    linarith
  -- per-trial factors
  set f : Fin 𝔗.k → List V → ℝ := fun x T =>
    (𝔗.law x tt s.pred s.cur ℓ T : ℝ) * Real.exp (t * ∑ z ∈ T.toFinset, w z) with hf
  have hlaw : ∀ x T, (0 : ℝ) ≤ 𝔗.law x tt s.pred s.cur ℓ T := fun x T => by
    exact_mod_cast 𝔗.law_nonneg _ _ _ _ _ _
  calc ∑ T ∈ Fintype.piFinset (fun x => 𝔗.supp x tt s.pred s.cur ℓ),
        (∏ x, (𝔗.law x tt s.pred s.cur ℓ (T x) : ℝ)) *
          Real.exp (t * ∑ z ∈ qSitesAt P 𝔗 s ℓ T, w z)
      ≤ ∑ T ∈ Fintype.piFinset (fun x => 𝔗.supp x tt s.pred s.cur ℓ),
          (∏ x, f x (T x)) * Real.exp (t * ∑ z ∈ N, w z) := by
        refine Finset.sum_le_sum fun T _ => ?_
        have he : Real.exp (t * ∑ z ∈ qSitesAt P 𝔗 s ℓ T, w z) ≤
            (∏ x, Real.exp (t * ∑ z ∈ (T x).toFinset, w z)) * Real.exp (t * ∑ z ∈ N, w z) := by
          rw [← Real.exp_sum, ← Real.exp_add, ← Finset.mul_sum, ← mul_add]
          exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hQ T) ht0)
        calc (∏ x, (𝔗.law x tt s.pred s.cur ℓ (T x) : ℝ)) *
              Real.exp (t * ∑ z ∈ qSitesAt P 𝔗 s ℓ T, w z)
            ≤ (∏ x, (𝔗.law x tt s.pred s.cur ℓ (T x) : ℝ)) *
              ((∏ x, Real.exp (t * ∑ z ∈ (T x).toFinset, w z)) *
                Real.exp (t * ∑ z ∈ N, w z)) :=
              mul_le_mul_of_nonneg_left he (𝔗.prod_law_nonneg _ _ _ _ _)
          _ = (∏ x, f x (T x)) * Real.exp (t * ∑ z ∈ N, w z) := by
              simp only [hf, Finset.prod_mul_distrib]; ring
    _ = (∏ x, ∑ T ∈ 𝔗.supp x tt s.pred s.cur ℓ, f x T) * Real.exp (t * ∑ z ∈ N, w z) := by
        rw [← Finset.sum_mul, Finset.prod_univ_sum]
    _ ≤ (∏ x, Real.exp (t * ∑ z, w z * ∑ T ∈ 𝔗.supp x tt s.pred s.cur ℓ,
          (𝔗.law x tt s.pred s.cur ℓ T : ℝ) * Real.exp (a * T.length) * (if z ∈ T then 1 else 0))) *
          Real.exp (t * ∑ z, w z * nbr2 P s.cur z) := by
        refine mul_le_mul (Finset.prod_le_prod₀ (fun x _ => Finset.sum_nonneg fun T _ =>
          mul_nonneg (hlaw x T) (Real.exp_pos _).le) (fun x _ => ?_))
          (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hNb ht0)) (Real.exp_pos _).le
          (Finset.prod_nonneg fun x _ => (Real.exp_pos _).le)
        refine (trial_tuple_le 𝔗 ht0 hta w hw0 hw1 x tt s.pred s.cur ℓ).trans ?_
        exact Real.add_one_le_exp _ |>.trans' (by linarith)
    _ = Real.exp (t * ∑ z, w z * (∑ x, ∑ T ∈ 𝔗.supp x tt s.pred s.cur ℓ,
          (𝔗.law x tt s.pred s.cur ℓ T : ℝ) * Real.exp (a * T.length) * (if z ∈ T then 1 else 0)) +
          t * ∑ z, w z * nbr2 P s.cur z) := by
        rw [← Real.exp_sum, ← Real.exp_add]
        congr 1
        congr 1
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
    _ ≤ Real.exp (t * ∑ z, w z * J s.cur z + t * ∑ z, w z * nbr2 P s.cur z) := by
        refine Real.exp_le_exp.2 (add_le_add (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hA2 _ _ _ _ z) (hw0 z)) ht0)
          le_rfl)
    _ = Real.exp (t * ∑ z, w z * (J s.cur z + nbr2 P s.cur z)) := by
        congr 1
        rw [← mul_add, ← Finset.sum_add_distrib]
        congr 1
        exact Finset.sum_congr rfl fun z _ => by ring

end Tuple

section Cond

variable {V : Type*} [DecidableEq V] [Fintype V] {d : ℕ} (P : DirectedProblem V d)
variable (𝔗 : PublicTable V d)

/-- A step sum of a function of the current vertex along a live suffix is the sum over its
(distinct) departure sites. -/
theorem stepSum0_eq_sites (st : WalkState V) (hc : st.cur ∈ st.R) (hR : st.R ⊆ P.S) (g : V → ℝ) :
    ∀ {i : ℕ} (q : Word d i), (runFrom P st q).isSome = true →
      stepSum0 (fun {i'} (q' : Word d i') (_ : Letter d) =>
        match runFrom P st q' with
        | some s => g s.cur
        | none => 0) q = ∑ c ∈ sitesFrom P st q, g c
  | 0, q, _ => by simp [stepSum0, sitesFrom]
  | i + 1, q, hq => by
    rw [runFrom_succ] at hq
    obtain ⟨s0, h0⟩ : ∃ s0, runFrom P st (Fin.tail q) = some s0 := by
      cases h : runFrom P st (Fin.tail q) with
      | none => rw [h] at hq; simp at hq
      | some s0 => exact ⟨s0, rfl⟩
    have ih := stepSum0_eq_sites st hc hR g (Fin.tail q) (by rw [h0]; rfl)
    obtain ⟨hc0, -⟩ := pathFrom_inv P st hc hR (Fin.tail q) s0 h0
    have hnot : s0.cur ∉ sitesFrom P st (Fin.tail q) := fun hm =>
      sitesFrom_disjoint P st hc hR (Fin.tail q) s0 h0 _ hm hc0
    rw [sitesFrom_succ_of_run P st q h0, Finset.sum_insert hnot, ← ih]
    show (match runFrom P st (Fin.tail q) with
      | some s => g s.cur
      | none => 0) + _ = _
    rw [h0]

/-- **The draw average of the tuple exponential along a live suffix**: for weights in `[0,1]` and
`0 ≤ t ≤ a`, `E_D exp(t ∑_steps ∑_{z ∈ Q_i} w_z) ≤ exp(t ∑_{c ∈ sites} ∑_z w_z J''(c,z))`,
`J'' = J + nbr2`. -/
theorem drawExp_tuple {a CJ t : ℝ} (hCJ : 0 ≤ CJ) {J : V → V → ℝ} (hJ : RowColBounded J CJ)
    (hA2 : 𝔗.A2 a J) (ht0 : 0 ≤ t) (hta : t ≤ a) (w : V → ℝ) (hw0 : ∀ z, 0 ≤ w z)
    (hw1 : ∀ z, w z ≤ 1) (st : WalkState V) (hc : st.cur ∈ st.R) (hR : st.R ⊆ P.S) (j : ℕ)
    {i : ℕ} (q : Word d i) (hq : (runFrom P st q).isSome = true) :
    ∑ D ∈ drawSupp P 𝔗 st j q, drawW P 𝔗 st j q D *
        Real.exp (stepSum 𝔗 (fun q' ℓ T => t * ∑ z ∈ stepQ P 𝔗 st q' ℓ T, w z) q D) ≤
      Real.exp (∑ c ∈ sitesFrom P st q, t * ∑ z, w z * (J c z + nbr2 P c z)) := by
  rw [← stepSum0_eq_sites P st hc hR (fun c => t * ∑ z, w z * (J c z + nbr2 P c z)) q hq]
  refine drawExp_le P 𝔗 st j _ _ (fun {i'} q' ℓ => ?_) q
  cases hq' : runFrom P st q' with
  | none =>
    simp only [stepPF, stepW, stepQ, hq', Finset.sum_singleton, Finset.sum_empty, mul_zero,
      Real.exp_zero, one_mul, le_refl]
  | some s =>
    obtain ⟨hcs, hRs, -⟩ := pathFrom_inv P st hc hR q' s hq'
    simp only [stepPF, stepW, stepQ, hq']
    have := step_tuple_le P 𝔗 hCJ hJ hA2 ht0 hta w hw0 hw1 (j + i') s hcs hRs ℓ
    convert this using 3

/-- `N`: the number of steps of a suffix with a query in `B`. -/
noncomputable def hitsN (st : WalkState V) (B : Finset V) :
    ∀ {i : ℕ}, Word d i → DrawSeq V 𝔗.k i → ℕ
  | 0, _, _ => 0
  | _ + 1, q, D => (if (stepQ P 𝔗 st (Fin.tail q) (q 0) (D 0) ∩ B).Nonempty then 1 else 0) +
      hitsN st B (Fin.tail q) (Fin.tail D)

theorem stepSum_mul (t : ℝ) (φ : ∀ {i : ℕ}, Word d i → Letter d → (Fin 𝔗.k → List V) → ℝ) :
    ∀ {i : ℕ} (q : Word d i) (D : DrawSeq V 𝔗.k i),
      stepSum 𝔗 (fun q' ℓ T => t * φ q' ℓ T) q D = t * stepSum 𝔗 φ q D
  | 0, _, _ => by simp [stepSum]
  | _ + 1, q, D => by
    show t * φ (Fin.tail q) (q 0) (D 0) + stepSum 𝔗 (fun q' ℓ T => t * φ q' ℓ T) (Fin.tail q)
      (Fin.tail D) = t * (φ (Fin.tail q) (q 0) (D 0) + stepSum 𝔗 φ (Fin.tail q) (Fin.tail D))
    rw [stepSum_mul t φ (Fin.tail q) (Fin.tail D)]
    ring

theorem hitsN_le (st : WalkState V) (B : Finset V) :
    ∀ {i : ℕ} (q : Word d i) (D : DrawSeq V 𝔗.k i),
      (hitsN P 𝔗 st B q D : ℝ) ≤
        stepSum 𝔗 (fun q' ℓ T => ∑ z ∈ stepQ P 𝔗 st q' ℓ T, if z ∈ B then (1 : ℝ) else 0) q D
  | 0, _, _ => by simp [hitsN, stepSum]
  | i + 1, q, D => by
    have ih := hitsN_le st B (Fin.tail q) (Fin.tail D)
    show ((if (stepQ P 𝔗 st (Fin.tail q) (q 0) (D 0) ∩ B).Nonempty then 1 else 0) +
      hitsN P 𝔗 st B (Fin.tail q) (Fin.tail D) : ℕ) ≤
      (∑ z ∈ stepQ P 𝔗 st (Fin.tail q) (q 0) (D 0), if z ∈ B then (1 : ℝ) else 0) +
        stepSum 𝔗 (fun q' ℓ T => ∑ z ∈ stepQ P 𝔗 st q' ℓ T, if z ∈ B then (1 : ℝ) else 0)
          (Fin.tail q) (Fin.tail D)
    push_cast
    refine add_le_add ?_ ih
    split_ifs with hne
    · obtain ⟨z, hz⟩ := hne
      rw [Finset.mem_inter] at hz
      refine le_trans (le_of_eq (if_pos hz.2).symm) (Finset.single_le_sum (f := fun z =>
        if z ∈ B then (1 : ℝ) else 0) (fun z _ => by split_ifs <;> norm_num) hz.1)
    · exact Finset.sum_nonneg fun z _ => by split_ifs <;> norm_num

/-- **(I15), the `N` part, conditionally on both walks and `F'`** (integration.md line 68: "For
`N` alone the tuple bound gives `exp(t v(Q)^⊤J1_{F'})` before integrating the second set"). -/
theorem cond_hits_le {a CJ t : ℝ} (hCJ : 0 ≤ CJ) {J : V → V → ℝ} (hJ : RowColBounded J CJ)
    (hA2 : 𝔗.A2 a J) (ht0 : 0 ≤ t) (hta : t ≤ a) (st : WalkState V) (hc : st.cur ∈ st.R)
    (hR : st.R ⊆ P.S) (j : ℕ) (B : Finset V) {i : ℕ} (q : Word d i)
    (hq : (runFrom P st q).isSome = true) :
    ∑ D ∈ drawSupp P 𝔗 st j q, drawW P 𝔗 st j q D * Real.exp (t * hitsN P 𝔗 st B q D) ≤
      Real.exp (t * ∑ c ∈ sitesFrom P st q, ∑ z ∈ B, (J c z + nbr2 P c z)) := by
  have h := drawExp_tuple P 𝔗 hCJ hJ hA2 ht0 hta (fun z => if z ∈ B then 1 else 0)
    (fun z => by split_ifs <;> norm_num) (fun z => by split_ifs <;> norm_num) st hc hR j q hq
  have hr : ∑ c ∈ sitesFrom P st q, t * ∑ z, (if z ∈ B then (1 : ℝ) else 0) *
      (J c z + nbr2 P c z) = t * ∑ c ∈ sitesFrom P st q, ∑ z ∈ B, (J c z + nbr2 P c z) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun z => z ∈ B)]
    rw [Finset.sum_eq_zero (s := Finset.univ.filter fun z => z ∉ B) (fun z hz => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      rw [if_neg hz, zero_mul]), add_zero]
    have : (Finset.univ.filter fun z => z ∈ B) = B := by ext; simp
    rw [this]
    exact Finset.sum_congr rfl fun z hz => by rw [if_pos hz, one_mul]
  rw [hr] at h
  refine le_trans (Finset.sum_le_sum fun D _ => mul_le_mul_of_nonneg_left ?_
    (drawW_nonneg P 𝔗 st j q D)) h
  refine Real.exp_le_exp.2 ?_
  rw [stepSum_mul]
  exact mul_le_mul_of_nonneg_left (hitsN_le P 𝔗 st B q D) ht0

/-- **(I15), the `|F∩F'|` part, conditionally on the first walk and `F'`** (integration.md
lines 66–67: "Bound the sites with `b_z≥1` deterministically by their count in `F'` and use the
tuple bound on the others. This gives a conditional exponential bound `exp(t⟨b',1_{F'}⟩)`"). -/
theorem cond_inter_le {a CJ t : ℝ} (hCJ : 0 ≤ CJ) {J : V → V → ℝ} (hJ : RowColBounded J CJ)
    (hA2 : 𝔗.A2 a J) (ht0 : 0 ≤ t) (hta : t ≤ a) (st : WalkState V) (hc : st.cur ∈ st.R)
    (hR : st.R ⊆ P.S) (j : ℕ) (F' : Finset V) {i : ℕ} (q : Word d i)
    (hq : (runFrom P st q).isSome = true) :
    ∑ D ∈ drawSupp P 𝔗 st j q, drawW P 𝔗 st j q D *
        Real.exp (t * ((Fset P 𝔗 st q D ∩ F').card : ℝ)) ≤
      Real.exp (t * ∑ z ∈ F', min 1 (∑ c ∈ sitesFrom P st q, (J c z + nbr2 P c z))) := by
  classical
  set b : V → ℝ := fun z => ∑ c ∈ sitesFrom P st q, (J c z + nbr2 P c z) with hb
  set G₁ := F'.filter fun z => 1 ≤ b z with hG₁
  set G₂ := F'.filter fun z => ¬ 1 ≤ b z with hG₂
  set g₂ : V → ℝ := fun z => if z ∈ G₂ then 1 else 0 with hg₂
  have hg0 : ∀ z, 0 ≤ g₂ z := fun z => by simp only [hg₂]; split_ifs <;> norm_num
  have hg1 : ∀ z, g₂ z ≤ 1 := fun z => by simp only [hg₂]; split_ifs <;> norm_num
  -- the deterministic split
  have hsplit : ∀ D, ((Fset P 𝔗 st q D ∩ F').card : ℝ) ≤
      (G₁.card : ℝ) + ∑ z ∈ Fset P 𝔗 st q D, g₂ z := by
    intro D
    have h1 : Fset P 𝔗 st q D ∩ F' ⊆ G₁ ∪ (Fset P 𝔗 st q D ∩ G₂) := by
      intro z hz
      rw [Finset.mem_inter] at hz
      by_cases hbz : 1 ≤ b z
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hz.2, hbz⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.2 ⟨hz.1, Finset.mem_filter.2 ⟨hz.2, hbz⟩⟩)
    have h2 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
    have h3 : ((Fset P 𝔗 st q D ∩ G₂).card : ℝ) = ∑ z ∈ Fset P 𝔗 st q D, g₂ z := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_filter_add_sum_filter_not
        (Fset P 𝔗 st q D) (fun z => z ∈ G₂)]
      rw [Finset.sum_eq_zero (s := (Fset P 𝔗 st q D).filter fun z => z ∉ G₂) (fun z hz => by
        rw [Finset.mem_filter] at hz; simp only [hg₂, if_neg hz.2]), add_zero]
      have : (Fset P 𝔗 st q D).filter (fun z => z ∈ G₂) = Fset P 𝔗 st q D ∩ G₂ := by
        ext z; simp
      rw [this]
      exact Finset.sum_congr rfl fun z hz => by
        simp only [hg₂, if_pos (Finset.mem_inter.1 hz).2, Nat.cast_one]
    have h2' : ((Fset P 𝔗 st q D ∩ F').card : ℝ) ≤
        (G₁.card : ℝ) + ((Fset P 𝔗 st q D ∩ G₂).card : ℝ) := by exact_mod_cast h2
    rw [h3] at h2'
    exact h2'
  have hdraw := drawExp_tuple P 𝔗 hCJ hJ hA2 ht0 hta g₂ hg0 hg1 st hc hR j q hq
  have hsum2 : ∑ c ∈ sitesFrom P st q, t * ∑ z, g₂ z * (J c z + nbr2 P c z) =
      t * ∑ z ∈ G₂, b z := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun z => z ∈ G₂)]
    rw [Finset.sum_eq_zero (s := Finset.univ.filter fun z => z ∉ G₂) (fun z hz => by
      rw [Finset.mem_filter] at hz
      exact Finset.sum_eq_zero fun c _ => by simp only [hg₂, if_neg hz.2, zero_mul]), add_zero]
    have : (Finset.univ.filter fun z => z ∈ G₂) = G₂ := by ext; simp
    rw [this]
    refine Finset.sum_congr rfl fun z hz => ?_
    simp only [hg₂, if_pos hz, one_mul, hb]
  rw [hsum2] at hdraw
  have hfin : (G₁.card : ℝ) + ∑ z ∈ G₂, b z = ∑ z ∈ F', min 1 (b z) := by
    rw [← Finset.sum_filter_add_sum_filter_not F' (fun z => 1 ≤ b z)]
    congr 1
    · rw [Finset.card_eq_sum_ones, Nat.cast_sum]
      exact Finset.sum_congr rfl fun z hz => by
        rw [min_eq_left (Finset.mem_filter.1 hz).2, Nat.cast_one]
    · exact Finset.sum_congr rfl fun z hz => by
        rw [min_eq_right (le_of_lt (not_le.1 (Finset.mem_filter.1 hz).2))]
  calc ∑ D ∈ drawSupp P 𝔗 st j q, drawW P 𝔗 st j q D *
        Real.exp (t * ((Fset P 𝔗 st q D ∩ F').card : ℝ))
      ≤ ∑ D ∈ drawSupp P 𝔗 st j q, drawW P 𝔗 st j q D *
          (Real.exp (t * G₁.card) *
            Real.exp (stepSum 𝔗 (fun q' ℓ T => t * ∑ z ∈ stepQ P 𝔗 st q' ℓ T, g₂ z) q D)) := by
        refine Finset.sum_le_sum fun D _ => mul_le_mul_of_nonneg_left ?_
          (drawW_nonneg P 𝔗 st j q D)
        rw [← Real.exp_add, stepSum_mul]
        refine Real.exp_le_exp.2 ?_
        rw [← mul_add]
        refine mul_le_mul_of_nonneg_left ((hsplit D).trans (add_le_add le_rfl ?_)) ht0
        exact sum_Fset_le P 𝔗 st g₂ hg0 q D
    _ = Real.exp (t * G₁.card) * ∑ D ∈ drawSupp P 𝔗 st j q, drawW P 𝔗 st j q D *
          Real.exp (stepSum 𝔗 (fun q' ℓ T => t * ∑ z ∈ stepQ P 𝔗 st q' ℓ T, g₂ z) q D) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun D _ => by ring
    _ ≤ Real.exp (t * G₁.card) * Real.exp (t * ∑ z ∈ G₂, b z) :=
        mul_le_mul_of_nonneg_left hdraw (Real.exp_pos _).le
    _ = Real.exp (t * ∑ z ∈ F', min 1 (b z)) := by
        rw [← Real.exp_add, ← mul_add, hfin]

/-- **(I15), the `|F∩F'|` part, after integrating the second draws** (integration.md line 67: "Use
the same tuple bound in the other draws to obtain `exp(t v(Q)^⊤JJ^⊤v(Q'))`"). -/
theorem cond_inter_le2 {a CJ t : ℝ} (hCJ : 0 ≤ CJ) {J : V → V → ℝ} (hJ : RowColBounded J CJ)
    (hA2 : 𝔗.A2 a J) (ht0 : 0 ≤ t) (hta : t ≤ a) (st : WalkState V) (hc : st.cur ∈ st.R)
    (hR : st.R ⊆ P.S) (j : ℕ) {i i' : ℕ} (q : Word d i) (q' : Word d i')
    (hq : (runFrom P st q).isSome = true) (hq' : (runFrom P st q').isSome = true) :
    ∑ D' ∈ drawSupp P 𝔗 st j q', drawW P 𝔗 st j q' D' *
      ∑ D ∈ drawSupp P 𝔗 st j q, drawW P 𝔗 st j q D *
        Real.exp (t * ((Fset P 𝔗 st q D ∩ Fset P 𝔗 st q' D').card : ℝ)) ≤
      Real.exp (t * ∑ c ∈ sitesFrom P st q, ∑ c' ∈ sitesFrom P st q',
        ∑ z, (J c z + nbr2 P c z) * (J c' z + nbr2 P c' z)) := by
  set b : V → ℝ := fun z => ∑ c ∈ sitesFrom P st q, (J c z + nbr2 P c z) with hb
  have hb0 : ∀ z, 0 ≤ b z := fun z => Finset.sum_nonneg fun c _ =>
    add_nonneg (hJ.1 c z) (nbr2_nonneg P c z)
  set m : V → ℝ := fun z => min 1 (b z) with hm
  have hm0 : ∀ z, 0 ≤ m z := fun z => le_min zero_le_one (hb0 z)
  have hm1 : ∀ z, m z ≤ 1 := fun z => min_le_left _ _
  have hdraw := drawExp_tuple P 𝔗 hCJ hJ hA2 ht0 hta m hm0 hm1 st hc hR j q' hq'
  calc ∑ D' ∈ drawSupp P 𝔗 st j q', drawW P 𝔗 st j q' D' *
        ∑ D ∈ drawSupp P 𝔗 st j q, drawW P 𝔗 st j q D *
          Real.exp (t * ((Fset P 𝔗 st q D ∩ Fset P 𝔗 st q' D').card : ℝ))
      ≤ ∑ D' ∈ drawSupp P 𝔗 st j q', drawW P 𝔗 st j q' D' *
          Real.exp (stepSum 𝔗 (fun q'' ℓ T => t * ∑ z ∈ stepQ P 𝔗 st q'' ℓ T, m z) q' D') := by
        refine Finset.sum_le_sum fun D' _ => mul_le_mul_of_nonneg_left ?_
          (drawW_nonneg P 𝔗 st j q' D')
        refine (cond_inter_le P 𝔗 hCJ hJ hA2 ht0 hta st hc hR j (Fset P 𝔗 st q' D') q hq).trans ?_
        refine Real.exp_le_exp.2 ?_
        rw [stepSum_mul]
        exact mul_le_mul_of_nonneg_left (sum_Fset_le P 𝔗 st m hm0 q' D') ht0
    _ ≤ Real.exp (∑ c' ∈ sitesFrom P st q', t * ∑ z, m z * (J c' z + nbr2 P c' z)) := hdraw
    _ ≤ _ := by
        refine Real.exp_le_exp.2 ?_
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ ht0
        calc ∑ c' ∈ sitesFrom P st q', ∑ z, m z * (J c' z + nbr2 P c' z)
            ≤ ∑ c' ∈ sitesFrom P st q', ∑ z, b z * (J c' z + nbr2 P c' z) :=
              Finset.sum_le_sum fun c' _ => Finset.sum_le_sum fun z _ =>
                mul_le_mul_of_nonneg_right (min_le_right _ _)
                  (add_nonneg (hJ.1 c' z) (nbr2_nonneg P c' z))
          _ = _ := by
              simp only [hb, Finset.sum_mul]
              rw [Finset.sum_congr rfl fun c' _ => Finset.sum_comm, Finset.sum_comm]

end Cond

/-! ## (I15), global form -/

section Global

variable {d : ℕ}

/-- The matrix `J'' = J + nbr2` has row and column sums `≤ κ'' = C_J + (d+1) + (d+1)²`, and
`J''J''ᵀ` has row and column sums `≤ κ''²`. -/
theorem jj_sums {V : Type*} [Fintype V] [DecidableEq V] (P : DirectedProblem V d) {CJ : ℝ}
    {J : V → V → ℝ} (hJ : RowColBounded J CJ) :
    (∀ u, ∑ v, (J u v + nbr2 P u v) ≤ CJ + (((d : ℝ) + 1) + ((d : ℝ) + 1) ^ 2)) ∧
    (∀ v, ∑ u, (J u v + nbr2 P u v) ≤ CJ + (((d : ℝ) + 1) + ((d : ℝ) + 1) ^ 2)) := by
  constructor
  · intro u; rw [Finset.sum_add_distrib]; exact add_le_add (hJ.2.1 u) (nbr2_row_le P u)
  · intro v; rw [Finset.sum_add_distrib]; exact add_le_add (hJ.2.2 v) (nbr2_col_le P v)

theorem kk_sums {V : Type*} [Fintype V] (K : V → V → ℝ) {κ : ℝ} (hK : ∀ u v, 0 ≤ K u v)
    (hrow : ∀ u, ∑ v, K u v ≤ κ) (hcol : ∀ v, ∑ u, K u v ≤ κ) :
    (∀ c, ∑ c', ∑ z, K c z * K c' z ≤ κ ^ 2) ∧ (∀ c', ∑ c, ∑ z, K c z * K c' z ≤ κ ^ 2) := by
  have hκ : ∀ c, 0 ≤ κ := fun c => (Finset.sum_nonneg fun v _ => hK c v).trans (hrow c)
  have key : ∀ c, ∑ c', ∑ z, K c z * K c' z ≤ κ ^ 2 := by
    intro c
    rw [Finset.sum_comm]
    calc ∑ z, ∑ c', K c z * K c' z = ∑ z, K c z * ∑ c', K c' z := by
          simp only [Finset.mul_sum]
      _ ≤ ∑ z, K c z * κ := Finset.sum_le_sum fun z _ =>
          mul_le_mul_of_nonneg_left (hcol z) (hK c z)
      _ = (∑ z, K c z) * κ := by rw [Finset.sum_mul]
      _ ≤ κ * κ := mul_le_mul_of_nonneg_right (hrow c) (hκ c)
      _ = κ ^ 2 := by ring
  refine ⟨key, fun c' => ?_⟩
  have := key c'
  calc ∑ c, ∑ z, K c z * K c' z = ∑ c, ∑ z, K c' z * K c z :=
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun z _ => by ring
    _ ≤ κ ^ 2 := this

theorem sum_sites_bilin {V : Type*} [Fintype V] [DecidableEq V] (A B : Finset V)
    (K : V → V → ℝ) :
    ∑ u, ∑ v, (if u ∈ A then (1 : ℝ) else 0) * K u v * (if v ∈ B then 1 else 0) =
      ∑ u ∈ A, ∑ v ∈ B, K u v := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u => u ∈ A)]
  rw [Finset.sum_eq_zero (s := Finset.univ.filter fun u => u ∉ A) (fun u hu => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    exact Finset.sum_eq_zero fun v _ => by rw [if_neg hu]; ring), add_zero]
  have hA : (Finset.univ.filter fun u => u ∈ A) = A := by ext; simp
  rw [hA]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v => v ∈ B)]
  rw [Finset.sum_eq_zero (s := Finset.univ.filter fun v => v ∉ B) (fun v hv => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rw [if_neg hv]; ring), add_zero]
  have hB : (Finset.univ.filter fun v => v ∈ B) = B := by ext; simp
  rw [hB]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [if_pos hu, if_pos hv]; ring

theorem sum_ind_inter {V : Type*} [Fintype V] [DecidableEq V] (A B : Finset V) :
    ∑ u, (if u ∈ A then (1 : ℝ) else 0) * (if u ∈ B then 1 else 0) = ((A ∩ B).card : ℝ) := by
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun u => u ∈ A ∩ B)]
  rw [Finset.sum_eq_zero (s := Finset.univ.filter fun u => u ∉ A ∩ B) (fun u hu => by
    simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_univ, true_and] at hu
    by_cases hA : u ∈ A
    · rw [if_neg (fun hB => hu ⟨hA, hB⟩), mul_zero]
    · rw [if_neg hA, zero_mul]), add_zero]
  have : (Finset.univ.filter fun u => u ∈ A ∩ B) = A ∩ B := by ext; simp
  rw [this]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [Finset.mem_inter] at hu
  rw [if_pos hu.1, if_pos hu.2, mul_one, Nat.cast_one]

open Classical in
/-- **(I15), the `|F∩F'|` part** (integration.md lines 66–67). -/
theorem I15_inter (hd : 2 ≤ d) (a CJ : ℝ) (ha : 0 < a) (hCJ : 0 ≤ CJ) :
    ∃ (t₀ C₁ : ℝ), 0 < t₀ ∧ 0 < C₁ ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (n : ℕ),
      P.S.card ≤ n → ∀ (𝔗 : PublicTable V d) (J : V → V → ℝ), RowColBounded J CJ →
      𝔗.A2 a J → ∀ (st : WalkState V), st.cur ∈ st.R → st.R ⊆ P.S → ∀ (j m : ℕ) (t : ℝ),
      0 ≤ t → t ≤ t₀ →
        ∑ q : Word d m, ∑ q' : Word d m,
          (if (runFrom P st q).isSome then mass d m else 0) *
          (if (runFrom P st q').isSome then mass d m else 0) *
          ∑ D' ∈ drawSupp P 𝔗 st j q', drawW P 𝔗 st j q' D' *
            ∑ D ∈ drawSupp P 𝔗 st j q, drawW P 𝔗 st j q D *
              Real.exp (t * ((Fset P 𝔗 st q D ∩ Fset P 𝔗 st q' D').card : ℝ))
          ≤ C₁ * ((n : ℝ) + 1) ^ C₁ := by
  obtain ⟨c₁, C₁, hc₁, hC₁, hI12⟩ := intersection_exp_moment_from hd
  set κ : ℝ := CJ + (((d : ℝ) + 1) + ((d : ℝ) + 1) ^ 2) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  refine ⟨min a (c₁ / (κ ^ 2 + 1)), C₁, lt_min ha (div_pos hc₁ (by positivity)), hC₁, ?_⟩
  intro V _ _ P n hn 𝔗 J hJ hA2 st hc hR j m t ht0 ht
  have hta : t ≤ a := ht.trans (min_le_left _ _)
  set w : Word d m → ℝ := fun q => if (runFrom P st q).isSome then mass d m else 0 with hw
  have hw0 : ∀ q, 0 ≤ w q := fun q => by
    simp only [hw]; split_ifs
    · exact I12.mass_nonneg _
    · exact le_rfl
  set J'' : V → V → ℝ := fun u v => J u v + nbr2 P u v with hJ''
  have hJ''0 : ∀ u v, 0 ≤ J'' u v := fun u v => add_nonneg (hJ.1 u v) (nbr2_nonneg P u v)
  obtain ⟨hrow, hcol⟩ := jj_sums P hJ
  set KK : V → V → ℝ := fun c c' => ∑ z, J'' c z * J'' c' z with hKK
  have hKK0 : ∀ u v, 0 ≤ KK u v := fun u v => Finset.sum_nonneg fun z _ =>
    mul_nonneg (hJ''0 u z) (hJ''0 v z)
  obtain ⟨hKrow, hKcol⟩ := kk_sums J'' hJ''0 hrow hcol
  have hop : t * κ ^ 2 ≤ c₁ := by
    have h1 : t ≤ c₁ / (κ ^ 2 + 1) := ht.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith [sq_nonneg κ]
  have hX : ∑ q, ∑ q', w q * w q' * Real.exp (c₁ * ∑ u,
      (if u ∈ sitesFrom P st q then (1 : ℝ) else 0) *
        (if u ∈ sitesFrom P st q' then (1 : ℝ) else 0)) ≤ C₁ * ((n : ℝ) + 1) ^ C₁ := by
    refine le_trans (le_of_eq ?_) (hI12 V P n hn st hc hR m m)
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun q' _ => ?_
    rw [sum_ind_inter]
    simp only [hw]
    by_cases h1 : (runFrom P st q).isSome = true <;>
      by_cases h2 : (runFrom P st q').isSome = true <;> simp [h1, h2]
  have hbil := bilinear_exp_moment w (fun q u => if u ∈ sitesFrom P st q then (1 : ℝ) else 0)
    w (fun q u => if u ∈ sitesFrom P st q then (1 : ℝ) else 0) hw0 hw0
    (fun q u => by split_ifs <;> norm_num) (fun q u => by split_ifs <;> norm_num) KK hKK0
    hc₁.le ht0 (fun x y hx hy => schur_bound KK (κ ^ 2) hKK0 hKrow hKcol x y hx hy) hop hX hX
  simp only [sum_sites_bilin] at hbil
  refine le_trans (Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun q' _ => ?_) hbil
  by_cases h1 : (runFrom P st q).isSome = true
  · by_cases h2 : (runFrom P st q').isSome = true
    · refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hw0 q) (hw0 q'))
      exact cond_inter_le2 P 𝔗 hCJ hJ hA2 ht0 hta st hc hR j q q' h1 h2
    · simp only [hw, if_neg h2, mul_zero, zero_mul, le_refl]
  · simp only [hw, if_neg h1, zero_mul, le_refl]

theorem sum_sigma_supp {V : Type*} [DecidableEq V] [Fintype V] (P : DirectedProblem V d)
    (𝔗 : PublicTable V d) (st : WalkState V) (j m : ℕ)
    (f : Word d m → DrawSeq V 𝔗.k m → ℝ) :
    ∑ y : (Σ q : Word d m, {D // D ∈ drawSupp P 𝔗 st j q}), f y.1 y.2.1 =
      ∑ q, ∑ D ∈ drawSupp P 𝔗 st j q, f q D := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun q _ => Finset.sum_coe_sort (drawSupp P 𝔗 st j q) (f q)

open Classical in
/-- **(I15), the `N` part** (integration.md line 68: "Now use (I13) with the estimate just proved
for the indicator of `F'`"). -/
theorem I15_hits (hd : 2 ≤ d) (a CJ : ℝ) (ha : 0 < a) (hCJ : 0 ≤ CJ) :
    ∃ (t₀ C₂ : ℝ), 0 < t₀ ∧ 0 < C₂ ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (n : ℕ),
      P.S.card ≤ n → ∀ (𝔗 : PublicTable V d) (J : V → V → ℝ), RowColBounded J CJ →
      𝔗.A2 a J → ∀ (st : WalkState V), st.cur ∈ st.R → st.R ⊆ P.S → ∀ (j m : ℕ) (t : ℝ),
      0 ≤ t → t ≤ t₀ →
        ∑ q : Word d m, ∑ q' : Word d m,
          (if (runFrom P st q).isSome then mass d m else 0) *
          (if (runFrom P st q').isSome then mass d m else 0) *
          ∑ D' ∈ drawSupp P 𝔗 st j q', drawW P 𝔗 st j q' D' *
            ∑ D ∈ drawSupp P 𝔗 st j q, drawW P 𝔗 st j q D *
              Real.exp (t * (hitsN P 𝔗 st (Fset P 𝔗 st q' D') q D : ℝ))
          ≤ C₂ * ((n : ℝ) + 1) ^ C₂ := by
  obtain ⟨c₁, C₁, hc₁, hC₁, hI12⟩ := intersection_exp_moment_from hd
  obtain ⟨ta, Ca, hta0, hCa, hIa⟩ := I15_inter hd a CJ ha hCJ
  set κ : ℝ := CJ + (((d : ℝ) + 1) + ((d : ℝ) + 1) ^ 2) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  set c₂ : ℝ := min c₁ ta with hc₂
  have hc₂0 : 0 < c₂ := lt_min hc₁ hta0
  refine ⟨min a (c₂ / (κ + 1)), C₁ + Ca, lt_min ha (div_pos hc₂0 (by positivity)),
    by positivity, ?_⟩
  intro V _ _ P n hn 𝔗 J hJ hA2 st hc hR j m t ht0 ht
  have hta : t ≤ a := ht.trans (min_le_left _ _)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  have hB1 : C₁ * ((n : ℝ) + 1) ^ C₁ ≤ (C₁ + Ca) * ((n : ℝ) + 1) ^ (C₁ + Ca) :=
    mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith))
      (by positivity) (by positivity)
  have hB2 : Ca * ((n : ℝ) + 1) ^ Ca ≤ (C₁ + Ca) * ((n : ℝ) + 1) ^ (C₁ + Ca) :=
    mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith))
      (by positivity) (by positivity)
  set w : Word d m → ℝ := fun q => if (runFrom P st q).isSome then mass d m else 0 with hw
  have hw0 : ∀ q, 0 ≤ w q := fun q => by
    simp only [hw]; split_ifs
    · exact I12.mass_nonneg _
    · exact le_rfl
  set J'' : V → V → ℝ := fun u v => J u v + nbr2 P u v with hJ''
  have hJ''0 : ∀ u v, 0 ≤ J'' u v := fun u v => add_nonneg (hJ.1 u v) (nbr2_nonneg P u v)
  obtain ⟨hrow, hcol⟩ := jj_sums P hJ
  have hop : t * κ ≤ c₂ := by
    have h1 : t ≤ c₂ / (κ + 1) := ht.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  -- the second family: suffixes with draws
  set Y := (Σ q : Word d m, {D // D ∈ drawSupp P 𝔗 st j q})
  set μY : Y → ℝ := fun y => w y.1 * drawW P 𝔗 st j y.1 y.2.1 with hμY
  have hμY0 : ∀ y, 0 ≤ μY y := fun y => mul_nonneg (hw0 _) (drawW_nonneg P 𝔗 st j _ _)
  set vY : Y → V → ℝ := fun y u => if u ∈ Fset P 𝔗 st y.1 y.2.1 then 1 else 0 with hvY
  have hX : ∑ q, ∑ q', w q * w q' * Real.exp (c₂ * ∑ u,
      (if u ∈ sitesFrom P st q then (1 : ℝ) else 0) *
        (if u ∈ sitesFrom P st q' then (1 : ℝ) else 0)) ≤
      (C₁ + Ca) * ((n : ℝ) + 1) ^ (C₁ + Ca) := by
    refine le_trans (le_trans (Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun q' _ => ?_)
      (hI12 V P n hn st hc hR m m)) hB1
    rw [sum_ind_inter]
    simp only [hw]
    by_cases h1 : (runFrom P st q).isSome = true
    · by_cases h2 : (runFrom P st q').isSome = true
      · simp only [h1, h2, if_true, and_self]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
          (min_le_left _ _) (Nat.cast_nonneg _)))
          (mul_nonneg (I12.mass_nonneg _) (I12.mass_nonneg _))
      · simp [h1, h2]
    · simp [h1]
  have hY : ∑ y, ∑ y', μY y * μY y' * Real.exp (c₂ * ∑ u, vY y u * vY y' u) ≤
      (C₁ + Ca) * ((n : ℝ) + 1) ^ (C₁ + Ca) := by
    refine le_trans (le_of_eq ?_) ((hIa V P n hn 𝔗 J hJ hA2 st hc hR j m c₂ hc₂0.le
      (min_le_right _ _)).trans hB2)
    simp only [hμY, hvY, sum_ind_inter]
    rw [sum_sigma_supp P 𝔗 st j m (fun q D => ∑ y' : Y, w q * drawW P 𝔗 st j q D *
      (w y'.1 * drawW P 𝔗 st j y'.1 y'.2.1) *
        Real.exp (c₂ * ((Fset P 𝔗 st q D ∩ Fset P 𝔗 st y'.1 y'.2.1).card : ℝ)))]
    rw [Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun D _ =>
      sum_sigma_supp P 𝔗 st j m (fun q' D' => w q * drawW P 𝔗 st j q D *
        (w q' * drawW P 𝔗 st j q' D') *
          Real.exp (c₂ * ((Fset P 𝔗 st q D ∩ Fset P 𝔗 st q' D').card : ℝ)))]
    refine Finset.sum_congr rfl fun q _ => ?_
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q' _ => ?_
    conv_lhs => rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun D' _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun D _ => ?_
    ring
  have hbil := bilinear_exp_moment w (fun q u => if u ∈ sitesFrom P st q then (1 : ℝ) else 0)
    μY vY hw0 hμY0 (fun q u => by split_ifs <;> norm_num) (fun y u => by
      simp only [hvY]; split_ifs <;> norm_num) J'' hJ''0
    hc₂0.le ht0 (fun x y hx hy => schur_bound J'' κ hJ''0 hrow hcol x y hx hy) hop hX hY
  refine le_trans ?_ hbil
  simp only [hμY, hvY, sum_sites_bilin]
  refine Finset.sum_le_sum fun q _ => ?_
  rw [sum_sigma_supp P 𝔗 st j m (fun q' D' => w q * (w q' * drawW P 𝔗 st j q' D') *
    Real.exp (t * ∑ u ∈ sitesFrom P st q, ∑ v ∈ Fset P 𝔗 st q' D', J'' u v))]
  refine Finset.sum_le_sum fun q' _ => ?_
  by_cases h1 : (runFrom P st q).isSome = true
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun D' _ => ?_
    have h := cond_hits_le P 𝔗 hCJ hJ hA2 ht0 hta st hc hR j (Fset P 𝔗 st q' D') q h1
    calc w q * w q' * (drawW P 𝔗 st j q' D' * ∑ D ∈ drawSupp P 𝔗 st j q,
          drawW P 𝔗 st j q D * Real.exp (t * (hitsN P 𝔗 st (Fset P 𝔗 st q' D') q D : ℝ)))
        ≤ w q * w q' * (drawW P 𝔗 st j q' D' *
            Real.exp (t * ∑ c ∈ sitesFrom P st q, ∑ z ∈ Fset P 𝔗 st q' D',
              (J c z + nbr2 P c z))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h
            (drawW_nonneg P 𝔗 st j q' D')) (mul_nonneg (hw0 q) (hw0 q'))
      _ = _ := by simp only [hJ'']; ring
  · simp only [hw, if_neg h1, zero_mul, Finset.sum_const_zero, le_refl]

theorem exp_add3_le (x y z : ℝ) :
    Real.exp (x + y + z) ≤ (Real.exp (3 * x) + Real.exp (3 * y) + Real.exp (3 * z)) / 3 := by
  have ha := Real.exp_pos x
  have hb := Real.exp_pos y
  have hc := Real.exp_pos z
  rw [Real.exp_add, Real.exp_add, show 3 * x = x + x + x by ring, show 3 * y = y + y + y by ring,
    show 3 * z = z + z + z by ring, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add,
    Real.exp_add, Real.exp_add]
  set a := Real.exp x
  set b := Real.exp y
  set c := Real.exp z
  nlinarith [mul_nonneg (add_nonneg (add_nonneg ha.le hb.le) hc.le)
    (add_nonneg (add_nonneg (sq_nonneg (a - b)) (sq_nonneg (b - c))) (sq_nonneg (c - a)))]

theorem swap_pair_sum {V : Type*} [DecidableEq V] [Fintype V] (P : DirectedProblem V d)
    (𝔗 : PublicTable V d) (st : WalkState V) (j m : ℕ) (w : Word d m → ℝ)
    (g : Word d m → DrawSeq V 𝔗.k m → Word d m → DrawSeq V 𝔗.k m → ℝ) :
    ∑ q : Word d m, ∑ q' : Word d m, w q * w q' *
        ∑ D' ∈ drawSupp P 𝔗 st j q', drawW P 𝔗 st j q' D' *
          ∑ D ∈ drawSupp P 𝔗 st j q, drawW P 𝔗 st j q D * g q D q' D' =
      ∑ q : Word d m, ∑ q' : Word d m, w q * w q' *
        ∑ D' ∈ drawSupp P 𝔗 st j q', drawW P 𝔗 st j q' D' *
          ∑ D ∈ drawSupp P 𝔗 st j q, drawW P 𝔗 st j q D * g q' D' q D := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun q' _ => ?_
  rw [mul_comm (w q') (w q)]
  congr 1
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun D _ => Finset.sum_congr rfl fun D' _ => by ring

open Classical in
/-- **(I15)** (integration.md lines 60–69): for independent suffixes with their draws from a
fixed dart, `E e^{t(|F∩F'|+N+N')} ≤ C (n+1)^C` for `0 ≤ t ≤ t₀`. -/
theorem I15_full (hd : 2 ≤ d) (a CJ : ℝ) (ha : 0 < a) (hCJ : 0 ≤ CJ) :
    ∃ (t₀ C : ℝ), 0 < t₀ ∧ 0 < C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (n : ℕ),
      P.S.card ≤ n → ∀ (𝔗 : PublicTable V d) (J : V → V → ℝ), RowColBounded J CJ →
      𝔗.A2 a J → ∀ (st : WalkState V), st.cur ∈ st.R → st.R ⊆ P.S → ∀ (j m : ℕ) (t : ℝ),
      0 ≤ t → t ≤ t₀ →
        ∑ q : Word d m, ∑ q' : Word d m,
          (if (runFrom P st q).isSome then mass d m else 0) *
          (if (runFrom P st q').isSome then mass d m else 0) *
          ∑ D' ∈ drawSupp P 𝔗 st j q', drawW P 𝔗 st j q' D' *
            ∑ D ∈ drawSupp P 𝔗 st j q, drawW P 𝔗 st j q D *
              Real.exp (t * (((Fset P 𝔗 st q D ∩ Fset P 𝔗 st q' D').card : ℝ) +
                (hitsN P 𝔗 st (Fset P 𝔗 st q' D') q D : ℝ) +
                (hitsN P 𝔗 st (Fset P 𝔗 st q D) q' D' : ℝ)))
          ≤ C * ((n : ℝ) + 1) ^ C := by
  obtain ⟨ta, Ca, hta0, hCa, hIa⟩ := I15_inter hd a CJ ha hCJ
  obtain ⟨tb, Cb, htb0, hCb, hIb⟩ := I15_hits hd a CJ ha hCJ
  refine ⟨min ta tb / 3, Ca + Cb, by positivity, by positivity, ?_⟩
  intro V _ _ P n hn 𝔗 J hJ hA2 st hc hR j m t ht0 ht
  have h3a : 3 * t ≤ ta := by have := min_le_left ta tb; linarith
  have h3b : 3 * t ≤ tb := by have := min_le_right ta tb; linarith
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  have hBa : Ca * ((n : ℝ) + 1) ^ Ca ≤ (Ca + Cb) * ((n : ℝ) + 1) ^ (Ca + Cb) :=
    mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith))
      (by positivity) (by positivity)
  have hBb : Cb * ((n : ℝ) + 1) ^ Cb ≤ (Ca + Cb) * ((n : ℝ) + 1) ^ (Ca + Cb) :=
    mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith))
      (by positivity) (by positivity)
  set w : Word d m → ℝ := fun q => if (runFrom P st q).isSome then mass d m else 0 with hw
  have hw0 : ∀ q, 0 ≤ w q := fun q => by
    simp only [hw]; split_ifs
    · exact I12.mass_nonneg _
    · exact le_rfl
  have hA := hIa V P n hn 𝔗 J hJ hA2 st hc hR j m (3 * t) (by positivity) h3a
  have hB := hIb V P n hn 𝔗 J hJ hA2 st hc hR j m (3 * t) (by positivity) h3b
  have hC : ∑ q : Word d m, ∑ q' : Word d m, w q * w q' *
      ∑ D' ∈ drawSupp P 𝔗 st j q', drawW P 𝔗 st j q' D' *
        ∑ D ∈ drawSupp P 𝔗 st j q, drawW P 𝔗 st j q D *
          Real.exp (3 * t * (hitsN P 𝔗 st (Fset P 𝔗 st q D) q' D' : ℝ)) ≤
        Cb * ((n : ℝ) + 1) ^ Cb := by
    rw [swap_pair_sum P 𝔗 st j m w (fun q D q' D' =>
      Real.exp (3 * t * (hitsN P 𝔗 st (Fset P 𝔗 st q D) q' D' : ℝ)))]
    exact hB
  set f : Word d m → DrawSeq V 𝔗.k m → Word d m → DrawSeq V 𝔗.k m → ℝ :=
    fun q D q' D' => (Real.exp (3 * t * ((Fset P 𝔗 st q D ∩ Fset P 𝔗 st q' D').card : ℝ)) +
      Real.exp (3 * t * (hitsN P 𝔗 st (Fset P 𝔗 st q' D') q D : ℝ)) +
      Real.exp (3 * t * (hitsN P 𝔗 st (Fset P 𝔗 st q D) q' D' : ℝ))) / 3 with hf
  have hsplit : ∑ q : Word d m, ∑ q' : Word d m, w q * w q' *
      ∑ D' ∈ drawSupp P 𝔗 st j q', drawW P 𝔗 st j q' D' *
        ∑ D ∈ drawSupp P 𝔗 st j q, drawW P 𝔗 st j q D * f q D q' D' =
      (∑ q : Word d m, ∑ q' : Word d m, w q * w q' *
        ∑ D' ∈ drawSupp P 𝔗 st j q', drawW P 𝔗 st j q' D' *
          ∑ D ∈ drawSupp P 𝔗 st j q, drawW P 𝔗 st j q D *
            Real.exp (3 * t * ((Fset P 𝔗 st q D ∩ Fset P 𝔗 st q' D').card : ℝ)) +
       ∑ q : Word d m, ∑ q' : Word d m, w q * w q' *
        ∑ D' ∈ drawSupp P 𝔗 st j q', drawW P 𝔗 st j q' D' *
          ∑ D ∈ drawSupp P 𝔗 st j q, drawW P 𝔗 st j q D *
            Real.exp (3 * t * (hitsN P 𝔗 st (Fset P 𝔗 st q' D') q D : ℝ)) +
       ∑ q : Word d m, ∑ q' : Word d m, w q * w q' *
        ∑ D' ∈ drawSupp P 𝔗 st j q', drawW P 𝔗 st j q' D' *
          ∑ D ∈ drawSupp P 𝔗 st j q, drawW P 𝔗 st j q D *
            Real.exp (3 * t * (hitsN P 𝔗 st (Fset P 𝔗 st q D) q' D' : ℝ))) / 3 := by
    simp only [hf, mul_div_assoc', ← Finset.sum_div, mul_add, Finset.sum_add_distrib]
  calc _ ≤ ∑ q : Word d m, ∑ q' : Word d m, w q * w q' *
        ∑ D' ∈ drawSupp P 𝔗 st j q', drawW P 𝔗 st j q' D' *
          ∑ D ∈ drawSupp P 𝔗 st j q, drawW P 𝔗 st j q D * f q D q' D' := by
        refine Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun q' _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hw0 q) (hw0 q'))
        refine Finset.sum_le_sum fun D' _ => mul_le_mul_of_nonneg_left ?_
          (drawW_nonneg P 𝔗 st j q' D')
        refine Finset.sum_le_sum fun D _ => mul_le_mul_of_nonneg_left ?_
          (drawW_nonneg P 𝔗 st j q D)
        simp only [hf]
        have := exp_add3_le (t * ((Fset P 𝔗 st q D ∩ Fset P 𝔗 st q' D').card : ℝ))
          (t * (hitsN P 𝔗 st (Fset P 𝔗 st q' D') q D : ℝ))
          (t * (hitsN P 𝔗 st (Fset P 𝔗 st q D) q' D' : ℝ))
        simp only [← mul_assoc] at this
        rw [mul_add, mul_add]
        exact this
    _ = _ := hsplit
    _ ≤ (Ca * ((n : ℝ) + 1) ^ Ca + Cb * ((n : ℝ) + 1) ^ Cb + Cb * ((n : ℝ) + 1) ^ Cb) / 3 := by
        gcongr
    _ ≤ (Ca + Cb) * ((n : ℝ) + 1) ^ (Ca + Cb) := by linarith

end Global

end I14
end CritFPTAS
