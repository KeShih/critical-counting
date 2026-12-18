import CriticalCounting.Walks.Prop31.Word.Global

/-!
# Walks Prop 3.1, lane L13: the first term of (eq:remaining), (eq:M) (B4.2.2)

Paper (*Critical Ising and hard-core counting by compressing walks*, §9.2, tex 756–759):

> For an indexed quantity write `𝒮 g = Σ_p P(p) ∫ Σ_t g_{p,χ,t} dχ`. Fixing `χ, t` and a candidate
> site `y` first, (eq:join) bounds the sum over `p` by `P(G(x,y) + nδ)`, since the earlier word
> erasures are fixed. The extra exponential multiplier has bounded lifted norm. Thus
> `𝒮 M_t² ⪯ 1` (eq:M) by `b(s̄) ≤ P`.

Blueprint B4.2.2. For fixed `(j, χ, t)` and each of the `d + 1` candidate sites (the pivot `a_t` and
its slot neighbours) the common fixed restriction `A^c = D ∪ D_{<t}` (resp. `∪ er(β_t, i)`) does not
depend on `p`; (eq:join) (B4 interface I7(a), with the bounded multiplier `e^{h̃}` on the left) is
the hypothesis `hJoin` in exactly this form. Then `M_t² ≤ Σ_{candidates} ‖W̃u‖²`, every candidate
lies in `N[a_t]`, `Σ_t 𝟙_{N[a_t]} ≤ A_χ` (the word's list), and `Σ_z G(x,z) s̄(z) ≤ S` (W2).

## Main statements
* `Mnode_sq_le`: `M² ≤ ‖W̃_{parent}u‖² + Σ_i ‖W̃_{child i}u‖²`.
* `site_le_nb`: `G(x,y) ≤ Σ_z G(x,z) 𝟙_{N[a]}(z)` for `y ∈ N[a]`.
* **`eqM`**: `𝒮 M² ≤ (d+1) P_J (S + δ_J Σ_j ℓ_j)`.
* `list_le_nbW`: for live words `Σ_{t<ℓ} 𝟙_{N[a_t]} ≤ nbW(nomPath)` (the list of Prop61's (W1)/(W2)).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Word

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale CriticalCounting.Walks.Prop31.Predict

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ}

lemma fold_max_sq_le {n : ℕ} (f : Fin n → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (univ.fold max 0 f) ^ 2 ≤ ∑ i, f i ^ 2 := by
  have hS : 0 ≤ ∑ i, f i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have h1 : univ.fold max 0 f ≤ Real.sqrt (∑ i, f i ^ 2) := by
    rw [fold_max_le]
    refine ⟨Real.sqrt_nonneg _, fun i _ => ?_⟩
    rw [Real.le_sqrt (hf i) hS]
    exact single_le_sum (f := fun i => f i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
  have h0 : 0 ≤ univ.fold max 0 f := (le_fold_max (c := (0:ℝ))).2 (Or.inl le_rfl)
  calc (univ.fold max 0 f) ^ 2 ≤ Real.sqrt (∑ i, f i ^ 2) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = _ := Real.sq_sqrt hS

section Mnode

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
  [∀ j, DecidableEq (Ω j)] [∀ j, Fintype (Ω j)]

lemma nrm_sq {ρ : ∀ j, Ω j → ℝ} (hρ : ∀ j ω, 0 < ρ j ω) (s : ℕ) (w : Lift.Asg Ω → ℂ) :
    nrm ρ s w ^ 2 = nrm2 ρ s w := Real.sq_sqrt (nrm2_nonneg hρ s w)

/-- `M² ≤ ‖W̃_{parent} u‖² + Σ_i ‖W̃_{child i} u‖²`. -/
lemma Mnode_sq_le (P : PortNumbering G d) {ρ : ∀ j, Ω j → ℝ} (hρ : ∀ j ω, 0 < ρ j ω) (α : ℝ)
    (s : ℕ) (sg : Sgn) (κ₀ b : ℝ) (v : V) (Wf : Lift.Asg Ω → Finset V) (β : Option (Dart V d))
    (u : Lift.Asg Ω → ℂ) :
    Mnode P ρ α s sg κ₀ b v Wf β u ^ 2 ≤
      nrm2 ρ s (liftC ρ α s sg (nodeW G d κ₀ b v Wf (β.map Prod.fst)) u) +
      ∑ i : Fin d, nrm2 ρ s (liftC ρ α s sg
        (nodeW G d κ₀ b v (fun a => chRes P (Wf a) β i) (slotNbO P β i)) u) := by
  unfold Mnode
  set a := nrm ρ s (liftC ρ α s sg (nodeW G d κ₀ b v Wf (β.map Prod.fst)) u)
  set f : Fin d → ℝ := fun i => nrm ρ s (liftC ρ α s sg
    (nodeW G d κ₀ b v (fun a => chRes P (Wf a) β i) (slotNbO P β i)) u)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hf : ∀ i, 0 ≤ f i := fun i => Real.sqrt_nonneg _
  have hF := fold_max_sq_le f hf
  have hF0 : 0 ≤ univ.fold max 0 f := (le_fold_max (c := (0:ℝ))).2 (Or.inl le_rfl)
  have hmax : (max a (univ.fold max 0 f)) ^ 2 ≤ a ^ 2 + (univ.fold max 0 f) ^ 2 := by
    rcases le_total a (univ.fold max 0 f) with h | h
    · rw [max_eq_right h]; nlinarith
    · rw [max_eq_left h]; nlinarith
  refine hmax.trans (add_le_add (le_of_eq (nrm_sq hρ s _)) (hF.trans (le_of_eq ?_)))
  exact sum_congr rfl fun i _ => nrm_sq hρ s _

end Mnode

/-- Sites in `N[a]` are counted by `𝟙_{N[a]}`. -/
lemma site_le_nb (Sst : Finset V) (x a y : V) (hy : y ∈ HardCore.Geometry.nbhd G a) :
    gr G d Sst x y ≤ ∑ z, gr G d Sst x z * nbO G (some a) z := by
  simp only [nbO, indS, mul_ite, mul_one, mul_zero]
  rw [← sum_filter]
  refine single_le_sum (f := fun z => gr G d Sst x z) (fun z _ => gr_nonneg G d Sst x z) ?_
  simp [hy]

lemma slotNb_mem_nbhd (P : PortNumbering G d) (β : Dart V d) (i : Fin d) {y : V}
    (hy : slotNb P β i = some y) : y ∈ HardCore.Geometry.nbhd G β.1 := by
  refine mem_insert_of_mem ?_
  rw [SimpleGraph.mem_neighborFinset]
  exact (P.adj_iff _ _).2 ⟨_, hy⟩

/-- The Green weight of an optional site. -/
def gO (Sst : Finset V) (x : V) : Option V → ℝ
  | none => 0
  | some y => gr G d Sst x y


lemma sum_swap4 {X J : Type*} [Fintype J] {W : J → Type*} [∀ j, Fintype (W j)] (T : Finset X)
    (w : X → ℝ) (ρ : (j : J) → W j → ℝ) (ℓ : J → ℕ) (f : X → (j : J) → W j → ℕ → ℝ) :
    ∑ p ∈ T, w p * ∑ j, ∑ χ, ρ j χ * ∑ t ∈ range (ℓ j), f p j χ t =
      ∑ j, ∑ χ, ρ j χ * ∑ t ∈ range (ℓ j), ∑ p ∈ T, w p * f p j χ t := by
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun χ _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun t _ => sum_congr rfl fun p _ => by ring

section EqM

variable (P : PortNumbering G d) (Sst : Finset V) {m : ℕ} {ℓ : Fin m → ℕ}
  (σ : Fin m → Dart V d) (ρ : Anova.PW (fun j => Word d (ℓ j)))

/-- **(eq:M)** (B4.2.2): `𝒮 M² ≤ (d+1) P_J (S + δ_J Σ_j ℓ_j)`, from (eq:join) at the `d+1` candidate
sites of every departure of every supported word (`hJoin`, B4 I7(a)), the word lists
(`hsbar`: `Σ_j E_{ρ_j} Σ_t 𝟙_{N[a_t]} ≤ s̄`) and `Σ_z G(x,z) s̄(z) ≤ S` (W2). -/
theorem eqM (c0 : Ctx V d (Supp ρ)) (hρpos : ∀ j ω, 0 < c0.ρw j ω) (Gs : Finset V) (x : V)
    {Pj δJ S : ℝ} (sbar : V → ℝ)
    (hJoin : ∀ j (χ : Word d (ℓ j)), ρ.p j χ ≠ 0 → ∀ t, t < ℓ j →
      (∑ p ∈ prefTree P c0.st, Hist.mu P c0.st p.1 p.2 *
        nrm2 c0.ρw c0.s (liftC c0.ρw c0.α c0.s c0.sg (nodeW G d c0.κ₀ c0.b (pEnd P c0.st p)
          ((ctxOf σ ρ c0 p j).Wf P χ t) (wPiv P (σ j) χ t)) c0.u) ≤
        Pj * (gO (G := G) (d := d) Gs x (wPiv P (σ j) χ t) + δJ)) ∧
      ∀ i : Fin d, ∑ p ∈ prefTree P c0.st, Hist.mu P c0.st p.1 p.2 *
        nrm2 c0.ρw c0.s (liftC c0.ρw c0.α c0.s c0.sg (nodeW G d c0.κ₀ c0.b (pEnd P c0.st p)
          (fun a => chRes P ((ctxOf σ ρ c0 p j).Wf P χ t a) (wDart P (σ j) χ t) i)
          (slotNbO P (wDart P (σ j) χ t) i)) c0.u) ≤
        Pj * (gO (G := G) (d := d) Gs x (slotNbO P (wDart P (σ j) χ t) i) + δJ))
    (hsbar : ∀ z, ∑ j, ∑ χ : Word d (ℓ j), ρ.p j χ *
      ∑ t ∈ range (ℓ j), nbO G (wPiv P (σ j) χ t) z ≤ sbar z)
    (hS : ∑ z, gr G d Gs x z * sbar z ≤ S) (hPj : 0 ≤ Pj) :
    sumS P c0.st ρ (fun p j χ t => (ctxOf σ ρ c0 p j).μC P χ t ^ 2) ≤
      (d + 1) * Pj * (S + δJ * ∑ j, (ℓ j : ℝ)) := by
  classical
  have hmu : ∀ p ∈ prefTree P c0.st, 0 ≤ Hist.mu P c0.st p.1 p.2 :=
    fun p _ => Hist.mu_nonneg P c0.st p.1 p.2
  -- one departure
  have hone : ∀ j (χ : Word d (ℓ j)), ρ.p j χ ≠ 0 → ∀ t, t < ℓ j →
      ∑ p ∈ prefTree P c0.st, Hist.mu P c0.st p.1 p.2 * (ctxOf σ ρ c0 p j).μC P χ t ^ 2 ≤
        (d + 1) * Pj * (∑ z, gr G d Gs x z * nbO G (wPiv P (σ j) χ t) z + δJ) := by
    intro j χ hχ t ht
    obtain ⟨hpar, hch⟩ := hJoin j χ hχ t ht
    set NB := ∑ z, gr G d Gs x z * nbO G (wPiv P (σ j) χ t) z
    have hNB0 : 0 ≤ NB := sum_nonneg fun z _ => mul_nonneg (gr_nonneg G d Gs x z) (nbO_nonneg (G := G) _ _)
    have hpar' : gO (G := G) (d := d) Gs x (wPiv P (σ j) χ t) ≤ NB := by
      rcases h : wPiv P (σ j) χ t with _ | a
      · simp [gO, hNB0]
      · simp only [gO]
        calc _ ≤ _ := site_le_nb (G := G) (d := d) Gs x a a (mem_insert_self _ _)
          _ = NB := by simp only [NB, h]
    have hch' : ∀ i, gO (G := G) (d := d) Gs x (slotNbO P (wDart P (σ j) χ t) i) ≤ NB := by
      intro i
      rcases hβ : wDart P (σ j) χ t with _ | β
      · simp [gO, slotNbO, hNB0]
      · have hpiv : wPiv P (σ j) χ t = some β.1 := by simp [wPiv, hβ]
        simp only [NB, hpiv]
        rcases hy : slotNb P β i with _ | y
        · simp [gO, slotNbO, hy]
          exact sum_nonneg fun z _ => mul_nonneg (gr_nonneg G d Gs x z) (nbO_nonneg (G := G) _ _)
        · simp only [gO, slotNbO, hy]
          exact site_le_nb Gs x β.1 y (slotNb_mem_nbhd P β i hy)
    calc ∑ p ∈ prefTree P c0.st, Hist.mu P c0.st p.1 p.2 * (ctxOf σ ρ c0 p j).μC P χ t ^ 2
        ≤ ∑ p ∈ prefTree P c0.st, Hist.mu P c0.st p.1 p.2 *
            (nrm2 c0.ρw c0.s (liftC c0.ρw c0.α c0.s c0.sg (nodeW G d c0.κ₀ c0.b (pEnd P c0.st p)
              ((ctxOf σ ρ c0 p j).Wf P χ t) (wPiv P (σ j) χ t)) c0.u) +
            ∑ i : Fin d, nrm2 c0.ρw c0.s (liftC c0.ρw c0.α c0.s c0.sg (nodeW G d c0.κ₀ c0.b
              (pEnd P c0.st p) (fun a => chRes P ((ctxOf σ ρ c0 p j).Wf P χ t a)
                (wDart P (σ j) χ t) i) (slotNbO P (wDart P (σ j) χ t) i)) c0.u)) := by
          refine sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (hmu p hp)
          exact Mnode_sq_le P hρpos _ _ _ _ _ _ _ _ _
      _ = ∑ p ∈ prefTree P c0.st, Hist.mu P c0.st p.1 p.2 *
            nrm2 c0.ρw c0.s (liftC c0.ρw c0.α c0.s c0.sg (nodeW G d c0.κ₀ c0.b (pEnd P c0.st p)
              ((ctxOf σ ρ c0 p j).Wf P χ t) (wPiv P (σ j) χ t)) c0.u) +
          ∑ i : Fin d, ∑ p ∈ prefTree P c0.st, Hist.mu P c0.st p.1 p.2 *
            nrm2 c0.ρw c0.s (liftC c0.ρw c0.α c0.s c0.sg (nodeW G d c0.κ₀ c0.b
              (pEnd P c0.st p) (fun a => chRes P ((ctxOf σ ρ c0 p j).Wf P χ t a)
                (wDart P (σ j) χ t) i) (slotNbO P (wDart P (σ j) χ t) i)) c0.u) := by
          rw [← sum_comm, ← sum_add_distrib]
          exact sum_congr rfl fun p _ => by rw [mul_add, mul_sum]
      _ ≤ Pj * (NB + δJ) + ∑ _i : Fin d, Pj * (NB + δJ) := by
          refine add_le_add (hpar.trans ?_) (sum_le_sum fun i _ => (hch i).trans ?_)
          · exact mul_le_mul_of_nonneg_left (by linarith) hPj
          · exact mul_le_mul_of_nonneg_left (by linarith [hch' i]) hPj
      _ = (d + 1) * Pj * (NB + δJ) := by simp; ring
  -- sum over everything
  set K : ℝ := (d + 1) * Pj
  have hK : 0 ≤ K := by positivity
  set NB : (j : Fin m) → Word d (ℓ j) → ℕ → ℝ :=
    fun j χ t => ∑ z, gr G d Gs x z * nbO G (wPiv P (σ j) χ t) z
  unfold sumS
  rw [sum_swap4]
  have step1 : ∑ j, ∑ χ, ρ.p j χ * ∑ t ∈ range (ℓ j), ∑ p ∈ prefTree P c0.st,
        Hist.mu P c0.st p.1 p.2 * (ctxOf σ ρ c0 p j).μC P χ t ^ 2 ≤
      ∑ j, ∑ χ, ρ.p j χ * ∑ t ∈ range (ℓ j), K * (NB j χ t + δJ) := by
    refine sum_le_sum fun j _ => sum_le_sum fun χ _ => ?_
    by_cases hχ : ρ.p j χ = 0
    · simp [hχ]
    · exact mul_le_mul_of_nonneg_left (sum_le_sum fun t ht => hone j χ hχ t (mem_range.1 ht))
        (ρ.nonneg j χ)
  have hpt : ∀ j (χ : Word d (ℓ j)), ρ.p j χ * ∑ t ∈ range (ℓ j), K * (NB j χ t + δJ) =
      K * (ρ.p j χ * ∑ t ∈ range (ℓ j), NB j χ t) + K * δJ * (ρ.p j χ * ℓ j) := by
    intro j χ
    rw [← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
    ring
  have step2 : ∑ j, ∑ χ, ρ.p j χ * ∑ t ∈ range (ℓ j), K * (NB j χ t + δJ) =
      K * ∑ j, ∑ χ, ρ.p j χ * ∑ t ∈ range (ℓ j), NB j χ t + K * δJ * ∑ j, (ℓ j : ℝ) := by
    simp only [hpt, sum_add_distrib, mul_sum]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_sum, ← sum_mul, ρ.sum_one, one_mul]
  have step3 : ∑ j, ∑ χ, ρ.p j χ * ∑ t ∈ range (ℓ j), NB j χ t =
      ∑ z, gr G d Gs x z * (∑ j, ∑ χ : Word d (ℓ j), ρ.p j χ *
        ∑ t ∈ range (ℓ j), nbO G (wPiv P (σ j) χ t) z) := by
    calc ∑ j, ∑ χ, ρ.p j χ * ∑ t ∈ range (ℓ j), NB j χ t
        = ∑ j, ∑ χ, ∑ t ∈ range (ℓ j), ∑ z, ρ.p j χ * (gr G d Gs x z *
            nbO G (wPiv P (σ j) χ t) z) := by simp only [NB, mul_sum]
      _ = ∑ j, ∑ χ, ∑ z, ∑ t ∈ range (ℓ j), ρ.p j χ * (gr G d Gs x z *
            nbO G (wPiv P (σ j) χ t) z) :=
          sum_congr rfl fun j _ => sum_congr rfl fun χ _ => sum_comm
      _ = ∑ j, ∑ z, ∑ χ, ∑ t ∈ range (ℓ j), ρ.p j χ * (gr G d Gs x z *
            nbO G (wPiv P (σ j) χ t) z) := sum_congr rfl fun j _ => sum_comm
      _ = ∑ z, ∑ j, ∑ χ, ∑ t ∈ range (ℓ j), ρ.p j χ * (gr G d Gs x z *
            nbO G (wPiv P (σ j) χ t) z) := sum_comm
      _ = _ := by
          simp only [mul_sum]
          exact sum_congr rfl fun z _ => sum_congr rfl fun j _ => sum_congr rfl fun χ _ =>
            sum_congr rfl fun t _ => by ring
  have step4 : ∑ z, gr G d Gs x z * (∑ j, ∑ χ : Word d (ℓ j), ρ.p j χ *
        ∑ t ∈ range (ℓ j), nbO G (wPiv P (σ j) χ t) z) ≤ S :=
    (sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hsbar z) (gr_nonneg G d Gs x z)).trans hS
  calc _ ≤ _ := step1
    _ = _ := step2
    _ ≤ K * S + K * δJ * ∑ j, (ℓ j : ℝ) := by
        rw [step3]
        exact add_le_add (mul_le_mul_of_nonneg_left step4 hK) le_rfl
    _ = (d + 1) * Pj * (S + δJ * ∑ j, (ℓ j : ℝ)) := by ring

/-- The pivots of a live word are counted by its list `nbW(nomPath)` (Prop61's (W1)/(W2) form). -/
lemma list_le_nbW {S : Finset V} {σ₀ : Dart V d} {q₀ : V} (hq : P.nbr σ₀.1 σ₀.2 = some q₀)
    {L : ℕ} {χ : Word d L} (hlive : (P.runF ⟨S, σ₀.1, σ₀.2⟩ L χ).isSome) (z : V) :
    ∑ t ∈ range L, nbO G (wPiv P σ₀ χ t) z ≤ Geom.nbW G (Geom.nomPath P σ₀.1 σ₀.2 q₀ L χ) z := by
  have hL := (runF_isSome_iff P S σ₀.1 σ₀.2 χ).1 hlive
  rw [nbW_nomPath_eq P hq (Live.drt_isSome P hL L) z]
  unfold nbhdList
  have h1 : ∑ t ∈ range L, nbO G (wPiv P σ₀ χ t) z ≤
      ∑ i ∈ range (L + 1), nbO G ((drt P (some (σ₀.1, σ₀.2)) χ i).map Prod.fst) z :=
    sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (Nat.le_succ L))
      (fun _ _ _ => nbO_nonneg (G := G) _ _)
  have h2 := nbO_nonneg (G := G) (P.nbr σ₀.1 σ₀.2) z
  linarith

/-- `hsbar` of `eqM` from Prop61's hypotheses: internal liveness on the support and the list
`s̄ = Σ_j E_{ρ_j} nbW(nomPath)` (the function bounded in (W2)). -/
lemma hsbar_of_live (Sst : Finset V) (q : Fin m → V) (hq : ∀ j, P.nbr (σ j).1 (σ j).2 = some (q j))
    (hlive : ∀ j v, ρ.p j v ≠ 0 →
      (P.runF ⟨Sst.erase (q j), (σ j).1, (σ j).2⟩ (ℓ j) v).isSome) (z : V) :
    ∑ j, ∑ χ : Word d (ℓ j), ρ.p j χ * ∑ t ∈ range (ℓ j), nbO G (wPiv P (σ j) χ t) z ≤
      ∑ j, ∑ v, ρ.p j v * Geom.nbW G (Geom.nomPath P (σ j).1 (σ j).2 (q j) (ℓ j) v) z := by
  refine sum_le_sum fun j _ => sum_le_sum fun χ _ => ?_
  by_cases h : ρ.p j χ = 0
  · simp [h]
  · exact mul_le_mul_of_nonneg_left (list_le_nbW P (hq j) (hlive j χ h) z) (ρ.nonneg j χ)

end EqM

end CriticalCounting.Walks.Prop31.Word
