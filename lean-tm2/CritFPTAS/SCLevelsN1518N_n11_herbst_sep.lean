import CritFPTAS.SCLevelsN1518Defs
import CritFPTAS.snprobN_hc_transfer
import CritFPTAS.snprobN_hcMu_pos_iff

/-!
# SC-LEVELS F3a/F3b node `n11_herbst_sep` (`proof/levels.md:170–181`)

Proves `N11HerbstSepStmt d` verbatim as `CritFPTAS.SCLevelsN1518.N.n11_herbst_sep_proof`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset Real

namespace CritFPTAS.SCLevelsN1518.N

open CritFPTAS.SCLevelsN1518 CritFPTAS.ConcreteD CritFPTAS.SCClock

/-! ## 1. Basic `dFunc`, `bv`/`occSet`, and `muC`–`hcE` bridges -/

section BasicBridge

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem dFunc_nonneg {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (H : SimpleGraph Λ) (mR : Λ → ℕ) (u : Λ → ℝ) : 0 ≤ dFunc H mR u := by
  classical
  have hmem : (∅ : Finset (Finset Λ)) ∈ (univ : Finset (Finset (Finset Λ))).filter (ValidColl H mR) :=
    mem_filter.2 ⟨mem_univ _, validColl_empty H mR⟩
  have hle : collVal u ∅ ≤ dFunc H mR u := Finset.le_sup' (collVal u) hmem
  simpa [collVal] using hle

private theorem occSet_bv_eq (I : Finset V) : SCProb.occSet (bv I) = I := by
  ext z; simp [SCProb.occSet, bv]

private theorem bv_occSet_eq (σ : V → Bool) : bv (SCProb.occSet σ) = σ := by
  funext z; simp [SCProb.occSet, bv]

private theorem muC_bv_pos_of_mem (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d)
    {I : Finset V} (hI : I ∈ indepSets G univ) : 0 < SCCutsPre.muC G d (bv I) := by
  unfold SCCutsPre.muC
  rw [SCProb.N.hcMu_pos_iff G _ (fun _ => lamc_pos hd), occSet_bv_eq]
  exact (mem_indepSets.1 hI).2

private theorem flipAt_bv_flipSet {A J : Finset V} {z : V} (hzA : z ∉ A) :
    bv (A ∪ SCN10.flipSet J z) = SCProb.flipAt (bv (A ∪ J)) z := by
  funext y
  unfold SCN10.flipSet SCProb.flipAt
  by_cases hy : y = z
  · subst hy
    by_cases hzJ : y ∈ J <;> simp [bv, hzA, hzJ]
  · by_cases hzJ : z ∈ J <;> simp [bv, hy, hzJ]

/-- Transfer from `SCCutsPre.muC G d` on `V → Bool` to `hcPr` on `indepSets G univ`. -/
private theorem sum_muC_eq_sum_hcPr (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d)
    (f : (V → Bool) → ℝ) :
    ∑ σ, SCCutsPre.muC G d σ * f σ =
      ∑ I ∈ indepSets G univ,
        SCN10.hcPr G (fun _ => lamc d) univ I * f (bv I) := by
  have hlam : ∀ _ : V, (0 : ℝ) ≤ lamc d := fun _ => (lamc_pos hd).le
  have hnum : ∑ σ, SCProb.hcWeight G (fun _ => lamc d) σ * f σ =
      ∑ I ∈ indepSets G univ, (∏ _v ∈ I, lamc d) * f (bv I) := by
    have hrew : ∑ σ, SCProb.hcWeight G (fun _ => lamc d) σ * f σ =
        ∑ σ, SCProb.hcWeight G (fun _ => lamc d) σ * f (bv (SCProb.occSet σ)) :=
      sum_congr rfl fun σ _ => by rw [bv_occSet_eq]
    rw [hrew]
    exact SCProb.N.hc_transfer G (fun _ => lamc d) univ (fun z hz => absurd (mem_univ z) hz)
      (fun I => f (bv I))
  have hden : ∑ τ, SCProb.hcWeight G (fun _ => lamc d) τ = Zw G (fun _ => lamc d) univ := by
    have h1 := SCProb.N.hc_transfer G (fun _ => lamc d) univ (fun z hz => absurd (mem_univ z) hz)
      (fun _ => (1 : ℝ))
    simpa [Zw] using h1
  unfold SCCutsPre.muC SCProb.hcMu
  have hlhs : ∑ σ, SCProb.hcWeight G (fun _ => lamc d) σ /
        (∑ τ, SCProb.hcWeight G (fun _ => lamc d) τ) * f σ =
      (∑ σ, SCProb.hcWeight G (fun _ => lamc d) σ * f σ) /
        (∑ τ, SCProb.hcWeight G (fun _ => lamc d) τ) := by
    rw [sum_div]
    exact sum_congr rfl fun σ _ => by ring
  rw [hlhs, hnum, hden, sum_div]
  refine sum_congr rfl fun I hI => ?_
  unfold SCN10.hcPr
  rw [if_pos hI]
  ring

end BasicBridge

/-! ## 2. Bernoulli product identities and announcement marginalization (`levels.md:155, 180`) -/

section BernJoint

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem bernLaw_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (θ : V → Bool) :
    0 ≤ bernLaw V p θ :=
  prod_nonneg fun z _ => by cases θ z <;> simp <;> linarith

private theorem bernLaw_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (θ : V → Bool) :
    0 < bernLaw V p θ :=
  prod_pos fun z _ => by cases θ z <;> simp <;> linarith

private theorem sum_bernLaw (p : ℝ) : ∑ θ : V → Bool, bernLaw V p θ = 1 := by
  unfold bernLaw
  rw [← Fintype.prod_sum (fun (_ : V) (b : Bool) => if b then p else 1 - p)]
  refine prod_eq_one fun _ _ => ?_
  simp

/-- Marginal probability that `I ∩ occSet θ = A` under `bernLaw V p` (`levels.md:155`). -/
private theorem sum_bernLaw_inter_eq (p : ℝ) {I A : Finset V} (hAI : A ⊆ I) :
    ∑ θ ∈ (univ : Finset (V → Bool)).filter (fun θ => I ∩ SCProb.occSet θ = A),
        bernLaw V p θ =
      p ^ A.card * (1 - p) ^ (I \ A).card := by
  have hcond : ∀ θ : V → Bool,
      (if I ∩ SCProb.occSet θ = A then (1 : ℝ) else 0) =
        ∏ z : V, (if z ∈ A then (if θ z then (1 : ℝ) else 0)
          else if z ∈ I then (if θ z then 0 else 1) else 1) := by
    intro θ
    by_cases h : I ∩ SCProb.occSet θ = A
    · rw [if_pos h]
      symm
      refine prod_eq_one fun z _ => ?_
      by_cases hzA : z ∈ A
      · rw [if_pos hzA]
        have hzθ : z ∈ SCProb.occSet θ := (mem_inter.1 (h ▸ hzA)).2
        have htrue : θ z = true := (mem_filter.1 hzθ).2
        simp [htrue]
      · rw [if_neg hzA]
        by_cases hzI : z ∈ I
        · rw [if_pos hzI]
          have hfalse : θ z = false := by
            by_contra hne
            have htrue : θ z = true := Bool.eq_true_of_not_eq_false hne
            have : z ∈ I ∩ SCProb.occSet θ :=
              mem_inter.2 ⟨hzI, mem_filter.2 ⟨mem_univ z, htrue⟩⟩
            exact hzA (h ▸ this)
          simp [hfalse]
        · rw [if_neg hzI]
    · rw [if_neg h]
      symm
      have hex : ∃ z, (z ∈ A ∧ θ z = false) ∨ (z ∈ I ∧ z ∉ A ∧ θ z = true) := by
        by_contra hall
        push Not at hall
        apply h
        ext z
        simp only [mem_inter, SCProb.occSet, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨hzI, htrue⟩
          by_contra hzA
          exact (hall z).2 hzI hzA htrue
        · intro hzA
          refine ⟨hAI hzA, ?_⟩
          by_contra hne
          exact (hall z).1 hzA (Bool.eq_false_iff.2 hne)
      obtain ⟨z, ⟨hzA, hfalse⟩ | ⟨hzI, hzA, htrue⟩⟩ := hex
      · exact prod_eq_zero (mem_univ z) (by simp [hzA, hfalse])
      · exact prod_eq_zero (mem_univ z) (by simp [hzA, hzI, htrue])
  calc ∑ θ ∈ (univ : Finset (V → Bool)).filter (fun θ => I ∩ SCProb.occSet θ = A),
          bernLaw V p θ
      = ∑ θ : V → Bool, bernLaw V p θ * (if I ∩ SCProb.occSet θ = A then (1 : ℝ) else 0) := by
          rw [sum_filter]
          exact sum_congr rfl fun θ _ => by split_ifs <;> simp
    _ = ∑ θ : V → Bool, ∏ z : V,
          ((if θ z then p else 1 - p) *
            (if z ∈ A then (if θ z then (1 : ℝ) else 0)
              else if z ∈ I then (if θ z then 0 else 1) else 1)) := by
          refine sum_congr rfl fun θ _ => ?_
          rw [hcond θ]; unfold bernLaw; rw [← prod_mul_distrib]
    _ = ∏ z : V, ∑ b : Bool,
          ((if b then p else 1 - p) *
            (if z ∈ A then (if b then (1 : ℝ) else 0)
              else if z ∈ I then (if b then 0 else 1) else 1)) :=
          (Fintype.prod_sum (fun (z : V) (b : Bool) =>
            (if b then p else 1 - p) *
              (if z ∈ A then (if b then (1 : ℝ) else 0)
                else if z ∈ I then (if b then 0 else 1) else 1))).symm
    _ = ∏ z : V, (if z ∈ A then p else if z ∈ I \ A then 1 - p else 1) := by
          refine prod_congr rfl fun z _ => ?_
          by_cases hzA : z ∈ A
          · simp [hzA]
          · by_cases hzI : z ∈ I
            · have hzIA : z ∈ I \ A := mem_sdiff.2 ⟨hzI, hzA⟩
              simp [hzA, hzI, hzIA]
            · have hzIA : z ∉ I \ A := fun h => hzI (mem_sdiff.1 h).1
              simp [hzA, hzI, hzIA]
    _ = p ^ A.card * (1 - p) ^ (I \ A).card := by
          have hdisj : Disjoint A (I \ A) := disjoint_sdiff
          have hsub : A ∪ (I \ A) ⊆ univ := subset_univ _
          rw [← prod_subset hsub]
          · rw [prod_union hdisj]
            congr 1
            · calc ∏ z ∈ A, (if z ∈ A then p else if z ∈ I \ A then 1 - p else 1)
                  = ∏ _z ∈ A, p := prod_congr rfl fun z hz => by simp [hz]
                _ = p ^ A.card := prod_const p
            · calc ∏ z ∈ I \ A, (if z ∈ A then p else if z ∈ I \ A then 1 - p else 1)
                  = ∏ _z ∈ I \ A, (1 - p) := prod_congr rfl fun z hz => by
                      have hzA : z ∉ A := (mem_sdiff.1 hz).2
                      simp [hz, hzA]
                _ = (1 - p) ^ (I \ A).card := prod_const (1 - p)
          · intro z _ hz
            have hzA : z ∉ A := fun h => hz (mem_union_left _ h)
            have hzIA : z ∉ I \ A := fun h => hz (mem_union_right _ h)
            simp [hzA, hzIA]

/-- Exact marginalization of `(I, θ) ↦ (I ∩ occSet θ, I)` to `(annLaw, piAnn)` (`levels.md:155, 180`). -/
private theorem joint_bern_eq_annLaw (G : SimpleGraph V) [DecidableRel G.Adj]
    {lam t : ℝ} (hlam : 0 < lam) (g : Finset V → Finset V → ℝ) :
    ∑ I ∈ indepSets G univ, SCN10.hcPr G (fun _ => lam) univ I *
        (∑ θ : V → Bool, bernLaw V (1 - Real.exp (-t)) θ * g (I ∩ SCProb.occSet θ) I) =
      ∑ A ∈ indepSets G univ, SCN10.annLaw G lam t univ A *
        hcE G (fun _ => lam * Real.exp (-t)) (SCN10.availS G univ A) (fun J => g A (A ∪ J)) := by
  have hl' : 0 ≤ lam * Real.exp (-t) := mul_nonneg hlam.le (Real.exp_pos _).le
  -- Rewrite LHS by fibering `θ` over `A = I ∩ occSet θ ∈ I.powerset`
  have hlhs : ∀ I ∈ indepSets G univ,
      SCN10.hcPr G (fun _ => lam) univ I *
          (∑ θ : V → Bool, bernLaw V (1 - Real.exp (-t)) θ * g (I ∩ SCProb.occSet θ) I) =
        (∑ A ∈ I.powerset,
          (lam * (1 - Real.exp (-t))) ^ A.card * (lam * Real.exp (-t)) ^ (I \ A).card * g A I) /
          Z G lam univ := by
    intro I hI
    have hfib : ∑ θ : V → Bool, bernLaw V (1 - Real.exp (-t)) θ * g (I ∩ SCProb.occSet θ) I =
        ∑ A ∈ I.powerset,
          ∑ θ ∈ (univ : Finset (V → Bool)).filter (fun θ => I ∩ SCProb.occSet θ = A),
            bernLaw V (1 - Real.exp (-t)) θ * g (I ∩ SCProb.occSet θ) I :=
      (Finset.sum_fiberwise_of_maps_to
        (g := fun θ : V → Bool => I ∩ SCProb.occSet θ)
        (fun θ _ => mem_powerset.2 inter_subset_left)
        (fun θ => bernLaw V (1 - Real.exp (-t)) θ * g (I ∩ SCProb.occSet θ) I)).symm
    rw [hfib]
    have hinner : ∀ A ∈ I.powerset,
        ∑ θ ∈ (univ : Finset (V → Bool)).filter (fun θ => I ∩ SCProb.occSet θ = A),
            bernLaw V (1 - Real.exp (-t)) θ * g (I ∩ SCProb.occSet θ) I =
          (1 - Real.exp (-t)) ^ A.card * Real.exp (-t) ^ (I \ A).card * g A I := by
      intro A hA
      have hcongr : ∑ θ ∈ (univ : Finset (V → Bool)).filter (fun θ => I ∩ SCProb.occSet θ = A),
            bernLaw V (1 - Real.exp (-t)) θ * g (I ∩ SCProb.occSet θ) I =
          (∑ θ ∈ (univ : Finset (V → Bool)).filter (fun θ => I ∩ SCProb.occSet θ = A),
            bernLaw V (1 - Real.exp (-t)) θ) * g A I := by
        rw [sum_mul]
        exact sum_congr rfl fun θ hθ => by rw [(mem_filter.1 hθ).2]
      rw [hcongr, sum_bernLaw_inter_eq (1 - Real.exp (-t)) (mem_powerset.1 hA)]
      have h1sub : 1 - (1 - Real.exp (-t)) = Real.exp (-t) := by ring
      rw [h1sub]
    rw [sum_congr rfl hinner]
    unfold SCN10.hcPr
    rw [if_pos hI, Zw_const, prod_const, div_mul_eq_mul_div, mul_sum]
    congr 1
    refine sum_congr rfl fun A hA => ?_
    have hAI : A ⊆ I := mem_powerset.1 hA
    have hpow : lam ^ I.card = lam ^ A.card * lam ^ (I \ A).card := by
      rw [← pow_add, card_sdiff_of_subset hAI, Nat.add_sub_of_le (card_le_card hAI)]
    rw [hpow, mul_pow, mul_pow]
    ring
  -- Rewrite RHS
  have hrhs : ∀ A ∈ indepSets G univ,
      SCN10.annLaw G lam t univ A *
          hcE G (fun _ => lam * Real.exp (-t)) (SCN10.availS G univ A) (fun J => g A (A ∪ J)) =
        (∑ J ∈ indepSets G (SCN10.availS G univ A),
          (lam * (1 - Real.exp (-t))) ^ A.card * (lam * Real.exp (-t)) ^ J.card * g A (A ∪ J)) /
          Z G lam univ := by
    intro A hA
    unfold SCN10.annLaw hcE
    rw [if_pos hA, Zw_const]
    have hZA : Z G (lam * Real.exp (-t)) (SCN10.availS G univ A) ≠ 0 := (Z_pos hl' _).ne'
    rw [div_mul_div_comm, mul_right_comm, mul_div_mul_right _ _ hZA, mul_sum]
    congr 1
    refine sum_congr rfl fun J _ => ?_
    rw [prod_const, ← mul_assoc]
  rw [sum_congr rfl hlhs, sum_congr rfl hrhs, ← sum_div, ← sum_div]
  congr 1
  -- Bijection `(I, A) ↔ (A, J)` with `I = A ∪ J`, `J = I \ A`
  have hdisj : ∀ {A J : Finset V}, J ∈ indepSets G (SCN10.availS G univ A) → (A ∪ J) \ A = J := by
    intro A J hJ
    rw [union_sdiff_left]
    refine sdiff_eq_self_of_disjoint (disjoint_left.2 fun u huJ huA => ?_)
    have hu := (mem_indepSets.1 hJ).1 huJ
    unfold SCN10.availS at hu
    simp only [mem_filter, mem_univ, true_and] at hu
    exact hu.1 huA
  rw [sum_sigma', sum_sigma']
  refine sum_bij'
    (fun q _ => (⟨q.2, q.1 \ q.2⟩ : Σ _ : Finset V, Finset V))
    (fun p _ => (⟨p.1 ∪ p.2, p.1⟩ : Σ _ : Finset V, Finset V))
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨I, A⟩ hq
    rw [mem_sigma, mem_powerset] at hq
    obtain ⟨hI, hAI⟩ := hq
    rw [mem_sigma]
    rw [mem_indepSets] at hI
    refine ⟨mem_indepSets.2 ⟨subset_univ _, fun x hx y hy => hI.2 x (hAI hx) y (hAI hy)⟩,
      mem_indepSets.2 ⟨?_, fun x hx y hy => hI.2 x (mem_sdiff.1 hx).1 y (mem_sdiff.1 hy).1⟩⟩
    intro u hu
    obtain ⟨huI, huA⟩ := mem_sdiff.1 hu
    unfold SCN10.availS
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨huA, fun v hv => hI.2 v (hAI hv) u huI⟩
  · rintro ⟨A, J⟩ hp
    rw [mem_sigma] at hp ⊢
    exact ⟨SCN10.L.union_mem_availS hp.1 hp.2, mem_powerset.2 subset_union_left⟩
  · rintro ⟨I, A⟩ hq
    rw [mem_sigma, mem_powerset] at hq
    exact Sigma.ext (union_sdiff_of_subset hq.2) (heq_of_eq rfl)
  · rintro ⟨A, J⟩ hp
    rw [mem_sigma] at hp
    exact Sigma.ext rfl (heq_of_eq (hdisj hp.2))
  · rintro ⟨I, A⟩ hq
    rw [mem_sigma, mem_powerset] at hq
    dsimp only
    rw [union_sdiff_of_subset hq.2]

end BernJoint

/-! ## 3. Sequential Bernoulli domination and log-MGF bound for `D'` (`levels.md:176–179`) -/

section BernDom

private def consBool {n : ℕ} (b : Bool) (y : Fin n → Bool) : Fin (n + 1) → Bool :=
  Fin.cons b y

private theorem consBool_zero {n : ℕ} (b : Bool) (y : Fin n → Bool) :
    consBool b y 0 = b := rfl

private theorem consBool_succ {n : ℕ} (b : Bool) (y : Fin n → Bool) (i : Fin n) :
    consBool b y i.succ = y i := rfl

private def consBoolEquiv (n : ℕ) : (Fin (n + 1) → Bool) ≃ Bool × (Fin n → Bool) where
  toFun x := (x 0, Fin.tail x)
  invFun p := consBool p.1 p.2
  left_inv x := by funext i; refine Fin.cases ?_ ?_ i <;> simp [consBool, Fin.tail]
  right_inv p := by ext <;> simp [consBool, Fin.tail]

private theorem bernLaw_fin_cons {n : ℕ} (q : ℝ) (b : Bool) (y : Fin n → Bool) :
    bernLaw (Fin (n + 1)) q (consBool b y) =
      (if b then q else 1 - q) * bernLaw (Fin n) q y := by
  unfold bernLaw
  rw [Fin.prod_univ_succ]
  rfl

/-- Sequential domination by `Bernoulli(q)` on `Fin n → Bool` (`levels.md:178`). -/
private theorem fin_dom_bern : ∀ {n : ℕ} {q : ℝ}, 0 ≤ q → q ≤ 1 →
    ∀ (w f : (Fin n → Bool) → ℝ), (∀ x, 0 ≤ w x) →
      (∀ x y, (∀ i, x i = true → y i = true) → f x ≤ f y) →
      (∀ (i : Fin n) (x : Fin n → Bool), x i = false →
        (1 - q) * w (Function.update x i true) ≤ q * w x) →
      ∑ x, w x * f x ≤ (∑ x, w x) * ∑ x, bernLaw (Fin n) q x * f x
  | 0, q, _, _, w, f, _, _, _ => by
      have huniv : (univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
        ext x; simp only [mem_univ, mem_singleton, true_iff]
        funext i; exact Fin.elim0 i
      rw [huniv, sum_singleton, sum_singleton, sum_singleton]
      simp [bernLaw]
  | n + 1, q, hq0, hq1, w, f, hw, hmono, hcond => by
      set w0 : (Fin n → Bool) → ℝ := fun y => w (consBool false y)
      set w1 : (Fin n → Bool) → ℝ := fun y => w (consBool true y)
      set f0 : (Fin n → Bool) → ℝ := fun y => f (consBool false y)
      set f1 : (Fin n → Bool) → ℝ := fun y => f (consBool true y)
      set Z0 : ℝ := ∑ y, w0 y
      set Z1 : ℝ := ∑ y, w1 y
      set E0 : ℝ := ∑ y, bernLaw (Fin n) q y * f0 y
      set E1 : ℝ := ∑ y, bernLaw (Fin n) q y * f1 y
      have hsplit : ∀ g : (Fin (n + 1) → Bool) → ℝ,
          ∑ x, g x = (∑ y, g (consBool false y)) + ∑ y, g (consBool true y) := fun g => by
        rw [Fintype.sum_equiv (consBoolEquiv n) g (fun p => g (consBool p.1 p.2))
            (fun x => by
              have hinv : consBool (consBoolEquiv n x).1 (consBoolEquiv n x).2 = x :=
                (consBoolEquiv n).left_inv x
              rw [hinv]),
          Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
      have hcons_le : ∀ (b : Bool) (y y' : Fin n → Bool),
          (∀ i, y i = true → y' i = true) →
          ∀ j : Fin (n + 1), consBool b y j = true → consBool b y' j = true := by
        intro b y y' hy j
        refine Fin.cases ?_ ?_ j
        · intro h; exact h
        · intro i h; exact hy i h
      have hupd_succ : ∀ (b : Bool) (y : Fin n → Bool) (i : Fin n),
          Function.update (consBool b y) i.succ true = consBool b (Function.update y i true) := by
        intro b y i; funext j
        refine Fin.cases ?_ ?_ j
        · simp [Function.update, consBool_zero, (Fin.succ_ne_zero i).symm]
        · intro k
          by_cases hk : k = i
          · subst hk; simp [Function.update, consBool_succ]
          · have hne : k.succ ≠ i.succ := fun h => hk (Fin.succ_inj.1 h)
            simp [Function.update, consBool_succ, hk, hne]
      have hupd_zero : ∀ y : Fin n → Bool,
          Function.update (consBool false y) 0 true = consBool true y := by
        intro y; funext j
        refine Fin.cases ?_ ?_ j <;> simp [Function.update, consBool_zero, consBool_succ]
      have ih0 : ∑ y, w0 y * f0 y ≤ Z0 * E0 :=
        fin_dom_bern hq0 hq1 w0 f0 (fun y => hw _)
          (fun y y' hy => hmono _ _ (hcons_le false y y' hy))
          (fun i y hy => by
            have h := hcond i.succ (consBool false y) (by simpa [consBool_succ] using hy)
            rwa [hupd_succ] at h)
      have ih1 : ∑ y, w1 y * f1 y ≤ Z1 * E1 :=
        fin_dom_bern hq0 hq1 w1 f1 (fun y => hw _)
          (fun y y' hy => hmono _ _ (hcons_le true y y' hy))
          (fun i y hy => by
            have h := hcond i.succ (consBool true y) (by simpa [consBool_succ] using hy)
            rwa [hupd_succ] at h)
      have hE : E0 ≤ E1 := by
        refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (bernLaw_nonneg hq0 hq1 y)
        refine hmono (consBool false y) (consBool true y) fun j => ?_
        refine Fin.cases ?_ ?_ j
        · simp [consBool_zero]
        · intro i h; exact h
      have hZ : (1 - q) * Z1 ≤ q * Z0 := by
        rw [mul_sum, mul_sum]
        refine sum_le_sum fun y _ => ?_
        have h := hcond 0 (consBool false y) rfl
        rwa [hupd_zero] at h
      have hsum_wf : ∑ x, w x * f x = (∑ y, w0 y * f0 y) + ∑ y, w1 y * f1 y := hsplit _
      have hsum_w : ∑ x, w x = Z0 + Z1 := hsplit w
      have hsum_bf : ∑ x, bernLaw (Fin (n + 1)) q x * f x = (1 - q) * E0 + q * E1 := by
        rw [hsplit]
        congr 1
        · rw [mul_sum]
          refine sum_congr rfl fun y _ => ?_
          rw [bernLaw_fin_cons]; simp [f0]; ring
        · rw [mul_sum]
          refine sum_congr rfl fun y _ => ?_
          rw [bernLaw_fin_cons]; simp [f1]; ring
      rw [hsum_wf, hsum_w, hsum_bf]
      have hdiff : (Z0 + Z1) * ((1 - q) * E0 + q * E1) - (Z0 * E0 + Z1 * E1) =
          (q * Z0 - (1 - q) * Z1) * (E1 - E0) := by ring
      have hprod : 0 ≤ (q * Z0 - (1 - q) * Z1) * (E1 - E0) :=
        mul_nonneg (by linarith) (by linarith)
      linarith

/-- Sequential domination by `Bernoulli(q)` on an arbitrary finite type `V` (`levels.md:178`). -/
private theorem dom_bern_of_cond_le {V : Type} [Fintype V] [DecidableEq V]
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (w f : (V → Bool) → ℝ) (hw : ∀ θ, 0 ≤ w θ)
    (hmono : ∀ θ₁ θ₂, (∀ z, θ₁ z = true → θ₂ z = true) → f θ₁ ≤ f θ₂)
    (hcond : ∀ (z : V) (θ : V → Bool), θ z = false →
      (1 - q) * w (SCProb.flipAt θ z) ≤ q * w θ) :
    ∑ θ, w θ * f θ ≤ (∑ θ, w θ) * ∑ θ, bernLaw V q θ * f θ := by
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let Φ : (Fin (Fintype.card V) → Bool) ≃ (V → Bool) :=
    { toFun := fun x v => x (e.symm v)
      invFun := fun θ i => θ (e i)
      left_inv := fun x => by funext i; simp
      right_inv := fun θ => by funext v; simp }
  have hbern : ∀ x, bernLaw V q (Φ x) = bernLaw (Fin (Fintype.card V)) q x := fun x => by
    unfold bernLaw
    exact Fintype.prod_equiv e.symm _ _ fun v => rfl
  have hupd : ∀ (i : Fin (Fintype.card V)) (x : Fin (Fintype.card V) → Bool),
      x i = false → Φ (Function.update x i true) = SCProb.flipAt (Φ x) (e i) := by
    intro i x hx
    funext v
    unfold SCProb.flipAt
    by_cases hv : v = e i
    · subst hv; simp [Φ, Function.update, hx]
    · have hne : e.symm v ≠ i := fun h => hv (by rw [← h, Equiv.apply_symm_apply])
      simp [Φ, Function.update, hv, hne]
  have hfin := fin_dom_bern hq0 hq1 (fun x => w (Φ x)) (fun x => f (Φ x))
    (fun x => hw (Φ x))
    (fun x y hxy => hmono (Φ x) (Φ y) fun v hv => hxy (e.symm v) hv)
    (fun i x hx => by
      have h := hcond (e i) (Φ x) (by simp [Φ, hx])
      rwa [hupd i x hx])
  rw [Fintype.sum_equiv Φ.symm _ (fun x => w (Φ x) * f (Φ x)) (fun θ => by simp [Φ]),
    Fintype.sum_equiv Φ.symm _ (fun x => w (Φ x)) (fun θ => by simp [Φ]),
    Fintype.sum_equiv Φ.symm _ (fun x => bernLaw (Fin (Fintype.card V)) q x * f (Φ x))
      (fun θ => by rw [← hbern]; simp [Φ])]
  exact hfin

/-- Tilted log-MGF bound for monotone Lipschitz functions under `Bernoulli(1 - e^{-t})`
(`levels.md:176–179`). -/
private theorem log_mgf_bern_le {V : Type} [Fintype V] [DecidableEq V]
    {t Δ lam : ℝ} (ht : 0 < t) (ht2 : t ≤ 1 / 2) (hΔ : 0 < Δ)
    (hlam0 : 0 ≤ lam) (hlam : lam ≤ Real.log 2 / Δ)
    (D : (V → Bool) → ℝ)
    (hmono : ∀ θ₁ θ₂, (∀ z, θ₁ z = true → θ₂ z = true) → D θ₁ ≤ D θ₂)
    (hlip : ∀ θ z, |D θ - D (SCProb.flipAt θ z)| ≤ Δ) :
    Real.log (∑ θ, bernLaw V (1 - Real.exp (-t)) θ * Real.exp (lam * D θ)) ≤
      lam * ∑ θ, bernLaw V (2 * t) θ * D θ := by
  set p : ℝ := 1 - Real.exp (-t) with hpdef
  have hexp_lt : Real.exp (-t) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hp0 : 0 < p := by linarith
  have hp1 : p < 1 := by linarith [Real.exp_pos (-t)]
  have hpt : p ≤ t := by linarith [Real.add_one_le_exp (-t)]
  set E2t : ℝ := ∑ θ, bernLaw V (2 * t) θ * D θ with hE2tdef
  set Z : ℝ → ℝ := fun u => ∑ θ, bernLaw V p θ * Real.exp (u * D θ) with hZdef
  set M : ℝ → ℝ := fun u => ∑ θ, bernLaw V p θ * (D θ * Real.exp (u * D θ)) with hMdef
  have hZpos : ∀ u, 0 < Z u := fun u =>
    lt_of_lt_of_le (mul_pos (bernLaw_pos hp0 hp1 (fun _ => false)) (Real.exp_pos _))
      (single_le_sum (fun θ _ => mul_nonneg (bernLaw_nonneg hp0.le hp1.le θ) (Real.exp_pos _).le)
        (mem_univ (fun _ => false)))
  have hZd : ∀ u, HasDerivAt Z (M u) u := fun u => by
    have h : ∀ θ ∈ (univ : Finset (V → Bool)),
        HasDerivAt (fun u => bernLaw V p θ * Real.exp (u * D θ))
          (bernLaw V p θ * (D θ * Real.exp (u * D θ))) u := fun θ _ => by
      have h1 : HasDerivAt (fun u => u * D θ) (D θ) u := by
        simpa using (hasDerivAt_id u).mul_const (D θ)
      exact (h1.exp.const_mul (bernLaw V p θ)).congr_deriv (by ring)
    exact HasDerivAt.fun_sum h
  set φ : ℝ → ℝ := fun u => Real.log (Z u) - u * E2t with hφdef
  have hφd : ∀ u, HasDerivAt φ (M u / Z u - E2t) u := fun u => by
    have h1 := (hZd u).log (hZpos u).ne'
    have h2 : HasDerivAt (fun u => u * E2t) E2t u := by
      simpa using (hasDerivAt_id u).mul_const E2t
    exact h1.sub h2
  have hderiv_le : ∀ u, 0 ≤ u → u ≤ lam → M u / Z u - E2t ≤ 0 := by
    intro u hu0 hulam
    rw [sub_nonpos, div_le_iff₀ (hZpos u)]
    let w : (V → Bool) → ℝ := fun θ => bernLaw V p θ * Real.exp (u * D θ)
    have hw : ∀ θ, 0 ≤ w θ := fun θ =>
      mul_nonneg (bernLaw_nonneg hp0.le hp1.le θ) (Real.exp_pos _).le
    have hcond : ∀ (z : V) (θ : V → Bool), θ z = false →
        (1 - 2 * t) * w (SCProb.flipAt θ z) ≤ (2 * t) * w θ := by
      intro z θ hθz
      set θ' := SCProb.flipAt θ z with hθ'def
      have hθ'z : θ' z = true := by simp [hθ'def, SCProb.flipAt, hθz]
      have hagree : ∀ v, v ≠ z → θ' v = θ v := fun v hv => by
        simp [hθ'def, SCProb.flipAt, hv]
      set R : ℝ := ∏ v ∈ univ.erase z, (if θ v then p else 1 - p) with hRdef
      have hR0 : 0 ≤ R := prod_nonneg fun v _ => by cases θ v <;> simp <;> linarith
      have hbθ : bernLaw V p θ = (1 - p) * R := by
        unfold bernLaw
        rw [← Finset.mul_prod_erase univ _ (mem_univ z), hθz]; simp [hRdef]
      have hbθ' : bernLaw V p θ' = p * R := by
        unfold bernLaw
        rw [← Finset.mul_prod_erase univ _ (mem_univ z), hθ'z]; simp only [↓reduceIte]
        congr 1
        refine prod_congr rfl fun v hv => ?_
        rw [hagree v (mem_erase.1 hv).1]
      have hDmono : D θ ≤ D θ' := hmono θ θ' fun v hv => by
        by_cases hvz : v = z
        · subst hvz; simp [hθz] at hv
        · rw [hagree v hvz]; exact hv
      have hDlip : D θ' - D θ ≤ Δ := by
        calc D θ' - D θ ≤ |D θ' - D θ| := le_abs_self _
          _ = |D θ - D θ'| := abs_sub_comm _ _
          _ ≤ Δ := hlip θ z
      set r : ℝ := Real.exp (u * (D θ' - D θ)) with hrdef
      have hr1 : 1 ≤ r := Real.one_le_exp (mul_nonneg hu0 (by linarith))
      have hr2 : r ≤ 2 := by
        have hmul : u * (D θ' - D θ) ≤ Real.log 2 := by
          calc u * (D θ' - D θ) ≤ lam * Δ :=
                mul_le_mul hulam hDlip (by linarith) hlam0
            _ ≤ (Real.log 2 / Δ) * Δ := mul_le_mul_of_nonneg_right hlam hΔ.le
            _ = Real.log 2 := div_mul_cancel₀ _ hΔ.ne'
        calc r ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 hmul
          _ = 2 := Real.exp_log (by norm_num)
      have hexp_eq : Real.exp (u * D θ') = Real.exp (u * D θ) * r := by
        rw [hrdef, ← Real.exp_add]; congr 1; ring
      have hkey : (1 - 2 * t) * (p * r) ≤ (2 * t) * (1 - p) := by
        have h1 : 1 ≤ 1 - p + p * r := by nlinarith
        have h2 : p * r ≤ 2 * t := by nlinarith
        have h3 : 2 * t ≤ 2 * t * (1 - p + p * r) := by nlinarith
        linarith
      have hfac : 0 ≤ R * Real.exp (u * D θ) := mul_nonneg hR0 (Real.exp_pos _).le
      calc (1 - 2 * t) * w θ'
          = ((1 - 2 * t) * (p * r)) * (R * Real.exp (u * D θ)) := by
              dsimp [w]; rw [hbθ', hexp_eq]; ring
        _ ≤ ((2 * t) * (1 - p)) * (R * Real.exp (u * D θ)) :=
              mul_le_mul_of_nonneg_right hkey hfac
        _ = (2 * t) * w θ := by dsimp [w]; rw [hbθ]; ring
    have hdom := dom_bern_of_cond_le (by linarith) (by linarith) w D hw hmono hcond
    have hM_eq : M u = ∑ θ, w θ * D θ :=
      sum_congr rfl fun θ _ => by dsimp [w]; ring
    calc M u = ∑ θ, w θ * D θ := hM_eq
      _ ≤ (∑ θ, w θ) * ∑ θ, bernLaw V (2 * t) θ * D θ := hdom
      _ = E2t * Z u := by dsimp only [w, Z, E2t]; ring
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (0 : ℝ) lam)
    (fun u _ => (hφd u).continuousAt.continuousWithinAt)
    (fun u _ => (hφd u).hasDerivWithinAt)
    (fun u hu => by rw [interior_Icc] at hu; exact hderiv_le u hu.1.le hu.2.le)
  have hle : φ lam ≤ φ 0 := hanti ⟨le_rfl, hlam0⟩ ⟨hlam0, le_rfl⟩ hlam0
  have hZ0 : Z 0 = 1 := by simp [hZdef, sum_bernLaw]
  have hφ0 : φ 0 = 0 := by simp [hφdef, hZ0]
  rw [hφ0] at hle
  linarith

end BernDom

/-! ## 4. Herbst self-bounding for `D''_A` under `piAnn` (`levels.md:170–176`) -/

section HerbstD2

/-- Self-bounding log-MGF bound for `D''_A` under `piAnn G d t A` via `(N10)` and `SCProb.herbst`
(`levels.md:170–176`). -/
private theorem piAnn_exp_d2_le {d : ℕ} (hd : 2 ≤ d)
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d + 1)
    {Λ : Type} [Fintype Λ] [DecidableEq Λ] (H : SimpleGraph Λ) (mR : Λ → ℕ)
    {a t MB MD lam : ℝ} (ha : 0 < a) (ht : 0 < t) (ht1 : t ≤ 1) (hMB : 0 < MB)
    (S : Λ → (V → Bool) → ℝ) (B : Λ → V → ℝ)
    (hflip : ∀ α z σ, 0 < SCCutsPre.muC G d σ → 0 < SCCutsPre.muC G d (SCProb.flipAt σ z) →
      |S α σ - S α (SCProb.flipAt σ z)| ≤ B α z)
    (hopB : ∀ y : Λ → ℝ, ∑ z, (∑ α, y α * B α z) ^ 2 ≤ MB ^ 2 * ∑ α, y α ^ 2)
    {A : Finset V} (hA : A ∈ indepSets G univ)
    (hslope : ∀ σ : V → Bool,
      ∃ b : Λ → ℝ, (∀ α, 0 ≤ b α) ∧
        ∑ α, b α ^ 2 = dFunc H mR (uDPrime a S (fun α => piAnn G d t A (S α)) · σ) ∧
        ∀ (σ' : V → Bool) (z : V), (∀ α, |S α σ - S α σ'| ≤ B α z) →
          max (dFunc H mR (uDPrime a S (fun α => piAnn G d t A (S α)) · σ) -
                dFunc H mR (uDPrime a S (fun α => piAnn G d t A (S α)) · σ')) 0 ≤
            (8 / a) * ∑ α, b α * B α z)
    (hmean : piAnn G d t A (fun σ => dFunc H mR (uDPrime a S (fun α => piAnn G d t A (S α)) · σ)) ≤ MD)
    (hlam0 : 0 ≤ lam)
    (hlam : lam ≤ a ^ 2 / (128 * cN10 d * t ^ (-(bN10 d : ℤ)) * MB ^ 2)) :
    piAnn G d t A (fun σ => Real.exp (lam * dFunc H mR (uDPrime a S (fun α => piAnn G d t A (S α)) · σ))) ≤
      Real.exp (2 * lam * MD) := by
  set U := SCN10.availS G univ A with hUdef
  set lamt := lamc d * Real.exp (-t) with hlamtdef
  have hlamt : 0 < lamt := mul_pos (lamc_pos hd) (Real.exp_pos _)
  have hlamt0 : ∀ _ : V, (0 : ℝ) ≤ lamt := fun _ => hlamt.le
  set pr : Finset V → ℝ := SCN10.hcPr G (fun _ => lamt) U with hprdef
  set mS : Λ → ℝ := fun α => piAnn G d t A (S α) with hmSdef
  set F : Finset V → ℝ := fun J => dFunc H mR (uDPrime a S mS · (bv (A ∪ J))) with hFdef
  have hpr0 : ∀ J, 0 ≤ pr J := fun J => SCN10.hcPr_nonneg hlamt0 U J
  have hpr1 : ∑ J : Finset V, pr J = 1 := SCN10.sum_hcPr hlamt0 U
  have hF0 : ∀ J, 0 ≤ F J := fun J => dFunc_nonneg H mR _
  -- Pointwise self-bounding gradient bound on `indepSets G U`
  have hgrad : ∀ J ∈ indepSets G U,
      SCN10.gradPlus G U F J ≤ (64 * MB ^ 2 / a ^ 2) * F J := by
    intro J hJ
    obtain ⟨b, hb0, hbsq, hbd⟩ := hslope (bv (A ∪ J))
    have hmuJ : 0 < SCCutsPre.muC G d (bv (A ∪ J)) :=
      muC_bv_pos_of_mem G hd (SCN10.L.union_mem_availS hA hJ)
    have hterm : ∀ z ∈ U,
        (if SCN10.flipSet J z ∈ indepSets G U then
          (max (F J - F (SCN10.flipSet J z)) 0) ^ 2 else 0) ≤
        (64 / a ^ 2) * (∑ α, b α * B α z) ^ 2 := by
      intro z hzU
      split_ifs with hfz
      · have hzA : z ∉ A := by
          rw [hUdef] at hzU
          unfold SCN10.availS at hzU
          simp only [mem_filter, mem_univ, true_and] at hzU
          exact hzU.1
        have hflipeq : bv (A ∪ SCN10.flipSet J z) = SCProb.flipAt (bv (A ∪ J)) z :=
          flipAt_bv_flipSet hzA
        have hmuJ' : 0 < SCCutsPre.muC G d (SCProb.flipAt (bv (A ∪ J)) z) := by
          rw [← hflipeq]
          exact muC_bv_pos_of_mem G hd (SCN10.L.union_mem_availS hA hfz)
        have hstep : max (F J - F (SCN10.flipSet J z)) 0 ≤ (8 / a) * ∑ α, b α * B α z := by
          dsimp only [F]
          rw [hflipeq]
          exact hbd (SCProb.flipAt (bv (A ∪ J)) z) z fun α => hflip α z _ hmuJ hmuJ'
        have hsq := pow_le_pow_left₀ (le_max_right _ _) hstep 2
        calc (max (F J - F (SCN10.flipSet J z)) 0) ^ 2
            ≤ ((8 / a) * ∑ α, b α * B α z) ^ 2 := hsq
          _ = (64 / a ^ 2) * (∑ α, b α * B α z) ^ 2 := by ring
      · exact mul_nonneg (by positivity) (sq_nonneg _)
    calc SCN10.gradPlus G U F J
        ≤ ∑ z ∈ U, (64 / a ^ 2) * (∑ α, b α * B α z) ^ 2 := sum_le_sum hterm
      _ ≤ ∑ z : V, (64 / a ^ 2) * (∑ α, b α * B α z) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ =>
            mul_nonneg (by positivity) (sq_nonneg _)
      _ = (64 / a ^ 2) * ∑ z : V, (∑ α, b α * B α z) ^ 2 := by rw [← mul_sum]
      _ ≤ (64 / a ^ 2) * (MB ^ 2 * ∑ α, b α ^ 2) :=
          mul_le_mul_of_nonneg_left (hopB b) (by positivity)
      _ = (64 * MB ^ 2 / a ^ 2) * F J := by rw [hbsq]; ring
  -- Apply `SCProb.herbst` with `κ₀ = 0`, `κ₁ = 64 cN10 t^{-B} MB² / a²`, `s₀ = 1 / (2 κ₁)`
  have htzpos : 0 < t ^ (-(bN10 d : ℤ)) := zpow_pos ht _
  have hc10 : 0 < cN10 d := cN10_pos hd
  set κ₁ : ℝ := 64 * cN10 d * t ^ (-(bN10 d : ℤ)) * MB ^ 2 / a ^ 2 with hκ₁def
  have hκ₁pos : 0 < κ₁ := by positivity
  set s₀ : ℝ := 1 / (2 * κ₁) with hs₀def
  have hs₀pos : 0 < s₀ := by positivity
  have hs₀_eq : s₀ = a ^ 2 / (128 * cN10 d * t ^ (-(bN10 d : ℤ)) * MB ^ 2) := by
    rw [hs₀def, hκ₁def]; field_simp; ring
  have hlam_s₀ : lam ≤ s₀ := hs₀_eq ▸ hlam
  have hent : ∀ u, 0 < u → u ≤ s₀ →
      ∑ J, pr J * (u * F J * Real.exp (u * F J)) -
          (∑ J, pr J * Real.exp (u * F J)) * Real.log (∑ J, pr J * Real.exp (u * F J)) ≤
        u ^ 2 * (0 * ∑ J, pr J * Real.exp (u * F J) + κ₁ * ∑ J, pr J * (F J * Real.exp (u * F J))) := by
    intro u hu0 _
    have hn10 := n10_exp_canon hd G hdeg U t ht ht1 F u hu0.le
    have hmono := SCN10.hcE_mono (G := G) hlamt0 (T := U)
      (f := fun J => Real.exp (u * F J) * SCN10.gradPlus G U F J)
      (f' := fun J => (64 * MB ^ 2 / a ^ 2) * (F J * Real.exp (u * F J)))
      (fun J hJ => by
        calc Real.exp (u * F J) * SCN10.gradPlus G U F J
            ≤ Real.exp (u * F J) * ((64 * MB ^ 2 / a ^ 2) * F J) :=
              mul_le_mul_of_nonneg_left (hgrad J hJ) (Real.exp_pos _).le
          _ = (64 * MB ^ 2 / a ^ 2) * (F J * Real.exp (u * F J)) := by ring)
    have hlhs_eq : SCN10.hcEnt G (fun _ => lamt) U (fun J => Real.exp (u * F J)) =
        ∑ J, pr J * (u * F J * Real.exp (u * F J)) -
          (∑ J, pr J * Real.exp (u * F J)) * Real.log (∑ J, pr J * Real.exp (u * F J)) := by
      unfold SCN10.hcEnt
      rw [SCN10.hcE_eq_sum_hcPr, SCN10.hcE_eq_sum_hcPr]
      congr 1
      refine sum_congr rfl fun J _ => ?_
      rw [Real.log_exp]; ring
    rw [← hlhs_eq]
    calc SCN10.hcEnt G (fun _ => lamt) U (fun J => Real.exp (u * F J))
        ≤ cN10 d * t ^ (-(bN10 d : ℤ)) * u ^ 2 *
            hcE G (fun _ => lamt) U (fun J => Real.exp (u * F J) * SCN10.gradPlus G U F J) := hn10
      _ ≤ cN10 d * t ^ (-(bN10 d : ℤ)) * u ^ 2 *
            hcE G (fun _ => lamt) U (fun J => (64 * MB ^ 2 / a ^ 2) * (F J * Real.exp (u * F J))) :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
      _ = u ^ 2 * (0 * ∑ J, pr J * Real.exp (u * F J) + κ₁ * ∑ J, pr J * (F J * Real.exp (u * F J))) := by
          rw [SCN10.hcE_const_mul, SCN10.hcE_eq_sum_hcPr]
          dsimp only [pr, κ₁]; ring
  have hherbst := SCProb.herbst pr F hpr0 hpr1 le_rfl hκ₁pos.le hs₀pos hent hlam0 hlam_s₀
  have hsum_ge_one : 1 ≤ ∑ J, pr J * Real.exp (lam * F J) := by
    calc (1 : ℝ) = ∑ J, pr J := hpr1.symm
      _ = ∑ J, pr J * 1 := sum_congr rfl fun _ _ => (mul_one _).symm
      _ ≤ ∑ J, pr J * Real.exp (lam * F J) :=
          sum_le_sum fun J _ => mul_le_mul_of_nonneg_left
            (Real.one_le_exp (mul_nonneg hlam0 (hF0 J))) (hpr0 J)
  have hlog_nonneg : 0 ≤ Real.log (∑ J, pr J * Real.exp (lam * F J)) :=
    Real.log_nonneg hsum_ge_one
  have hhalf : 1 / 2 ≤ 1 - κ₁ * lam := by
    have h1 : κ₁ * lam ≤ κ₁ * s₀ := mul_le_mul_of_nonneg_left hlam_s₀ hκ₁pos.le
    have h2 : κ₁ * s₀ = 1 / 2 := by rw [hs₀def]; field_simp
    linarith
  have hmean' : ∑ J, pr J * F J ≤ MD := by
    rwa [← SCN10.hcE_eq_sum_hcPr]
  have hlog_le : Real.log (∑ J, pr J * Real.exp (lam * F J)) ≤ 2 * lam * MD := by
    have h1 : (1 / 2 : ℝ) * Real.log (∑ J, pr J * Real.exp (lam * F J)) ≤
        (1 - κ₁ * lam) * Real.log (∑ J, pr J * Real.exp (lam * F J)) :=
      mul_le_mul_of_nonneg_right hhalf hlog_nonneg
    have h2 : lam * ∑ J, pr J * F J ≤ lam * MD := mul_le_mul_of_nonneg_left hmean' hlam0
    linarith
  have hpos : 0 < ∑ J, pr J * Real.exp (lam * F J) := lt_of_lt_of_le one_pos hsum_ge_one
  have hexp_le : ∑ J, pr J * Real.exp (lam * F J) ≤ Real.exp (2 * lam * MD) :=
    (Real.log_le_iff_le_exp hpos).1 hlog_le
  simpa [piAnn, pr, F, U, lamt, mS, SCN10.hcE_eq_sum_hcPr] using hexp_le

end HerbstD2

/-! ## 5. Main theorem (`n11_herbst_sep_proof`) -/

/-- **Node 3 (`n11_herbst_sep`) proved** (`proof/levels.md:170–181`): Herbst self-bounding via
`(N10)`, sequential Bernoulli domination, and Cauchy–Schwarz separation. -/
theorem n11_herbst_sep_proof {d : ℕ} (hd : 2 ≤ d) : N11HerbstSepStmt d := by
  intro hn12 hdecomp V _ _ G _ hdeg Λ _ _ H mR hmR a t MB ML MD ha ht ht2 hMB hML hMD
    S ξ c L B ε hL hB hε hrep homit hc hξ hflip hsmall hopB hcolL hMD_bd s hs0 hs1 hs2
  have hlamc : 0 < lamc d := lamc_pos hd
  have hlamc0 : ∀ _ : V, (0 : ℝ) ≤ lamc d := fun _ => hlamc.le
  set p : ℝ := 1 - Real.exp (-t) with hpdef
  have hp0 : 0 < p := by linarith [Real.exp_lt_one_iff.2 (show -t < 0 by linarith)]
  have hp1 : p < 1 := by linarith [Real.exp_pos (-t)]
  set D' : (V → Bool) → ℝ := fun θ => dFunc H mR (uPrime a L θ) with hD'def
  set D'' : Finset V → (V → Bool) → ℝ := fun A σ =>
    dFunc H mR (uDPrime a S (fun α => piAnn G d t A (S α)) · σ) with hD''def
  set E2t : ℝ := ∑ θ, bernLaw V (2 * t) θ * D' θ with hE2tdef
  -- Positivity of the LHS expectation `∑ σ, muC G d σ * exp (s * markCount ...)`
  have hLHS_pos : 0 < ∑ σ, SCCutsPre.muC G d σ * Real.exp (s * markCount H mR a S σ) := by
    have h0 : 0 < SCCutsPre.muC G d (bv ∅) := muC_bv_pos_of_mem G hd (mem_indepSets.2
      ⟨empty_subset _, fun x hx => absurd hx (notMem_empty x)⟩)
    exact lt_of_lt_of_le (mul_pos h0 (Real.exp_pos _))
      (single_le_sum (fun σ _ => mul_nonneg (SCLevels.muC_nonneg G hd σ) (Real.exp_pos _).le)
        (mem_univ (bv ∅)))
  -- Step 1: rewrite LHS as a joint expectation over `(I, θ) ∈ indepSets G univ ×ˢ univ`
  set idx : Finset (Finset V × (V → Bool)) := indepSets G univ ×ˢ (univ : Finset (V → Bool))
  set wt : Finset V × (V → Bool) → ℝ := fun q =>
    SCN10.hcPr G (fun _ => lamc d) univ q.1 * bernLaw V p q.2
  have hwt0 : ∀ q, 0 ≤ wt q := fun q =>
    mul_nonneg (SCN10.hcPr_nonneg hlamc0 univ q.1) (bernLaw_nonneg hp0.le hp1.le q.2)
  have hLHS_eq : ∑ σ, SCCutsPre.muC G d σ * Real.exp (s * markCount H mR a S σ) =
      ∑ q ∈ idx, wt q * Real.exp (s * markCount H mR a S (bv q.1)) := by
    rw [sum_muC_eq_sum_hcPr G hd, Finset.sum_product]
    refine sum_congr rfl fun I _ => ?_
    have hsum1 : ∑ θ : V → Bool, bernLaw V p θ = 1 := sum_bernLaw p
    calc SCN10.hcPr G (fun _ => lamc d) univ I * Real.exp (s * markCount H mR a S (bv I))
        = SCN10.hcPr G (fun _ => lamc d) univ I * (∑ θ : V → Bool, bernLaw V p θ) *
            Real.exp (s * markCount H mR a S (bv I)) := by rw [hsum1, mul_one]
      _ = ∑ θ : V → Bool,
            (SCN10.hcPr G (fun _ => lamc d) univ I * bernLaw V p θ) *
              Real.exp (s * markCount H mR a S (bv I)) := by
          rw [mul_sum, sum_mul]
  -- Step 2: pointwise bound via `(N12)` + `n11_d_decomp` (a)
  have hpt : ∀ q ∈ idx,
      Real.exp (s * markCount H mR a S (bv q.1)) ≤
        Real.exp (16 * s * D' q.2) * Real.exp (16 * s * D'' (q.1 ∩ SCProb.occSet q.2) (bv q.1)) := by
    rintro ⟨I, θ⟩ hq
    have hI : I ∈ indepSets G univ := (mem_product.1 hq).1
    set A := I ∩ SCProb.occSet θ with hAdef
    have hAI : A ⊆ I := inter_subset_left
    have hA : A ∈ indepSets G univ :=
      mem_indepSets.2 ⟨subset_univ _, fun x hx y hy => (mem_indepSets.1 hI).2 x (hAI hx) y (hAI hy)⟩
    have hmS : ∀ α, |piAnn G d t A (S α)| ≤ a / 4 + ∑ z, L α z * Probe3LEVELS.ind (θ z = true) := by
      intro α
      have h12 := hn12 G t ht.le A hA (S α) (ξ α) (c α) (L α) (ε α)
        (hL α) (hε α) (hrep α) (homit α) (hc α) (hξ α)
      have hsumA : ∑ z ∈ A, L α z ≤ ∑ z, L α z * Probe3LEVELS.ind (θ z = true) := by
        have hsub : A ⊆ SCProb.occSet θ := inter_subset_right
        calc ∑ z ∈ A, L α z ≤ ∑ z ∈ SCProb.occSet θ, L α z :=
              sum_le_sum_of_subset_of_nonneg hsub fun z _ _ => hL α z
          _ = ∑ z, L α z * Probe3LEVELS.ind (θ z = true) := by
              unfold SCProb.occSet
              rw [sum_filter]
              exact sum_congr rfl fun z _ => by
                by_cases hz : θ z = true <;> simp [Probe3LEVELS.ind, hz]
      linarith [hsmall α]
    have hmc := (hdecomp H mR hmR a ha S (fun α => piAnn G d t A (S α)) L B hL hB).1 θ (bv I) hmS
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left hmc hs0
    dsimp only [D', D'']
    linarith
  -- Step 3: Cauchy–Schwarz separation
  have hcs_sq : (∑ q ∈ idx, wt q * Real.exp (s * markCount H mR a S (bv q.1))) ^ 2 ≤
      (∑ q ∈ idx, wt q * Real.exp (32 * s * D' q.2)) *
        (∑ q ∈ idx, wt q * Real.exp (32 * s * D'' (q.1 ∩ SCProb.occSet q.2) (bv q.1))) := by
    have hle1 : ∑ q ∈ idx, wt q * Real.exp (s * markCount H mR a S (bv q.1)) ≤
        ∑ q ∈ idx, (Real.sqrt (wt q) * Real.exp (16 * s * D' q.2)) *
          (Real.sqrt (wt q) * Real.exp (16 * s * D'' (q.1 ∩ SCProb.occSet q.2) (bv q.1))) := by
      refine sum_le_sum fun q hq => ?_
      calc wt q * Real.exp (s * markCount H mR a S (bv q.1))
          ≤ wt q * (Real.exp (16 * s * D' q.2) *
              Real.exp (16 * s * D'' (q.1 ∩ SCProb.occSet q.2) (bv q.1))) :=
            mul_le_mul_of_nonneg_left (hpt q hq) (hwt0 q)
        _ = (Real.sqrt (wt q) * Real.exp (16 * s * D' q.2)) *
              (Real.sqrt (wt q) * Real.exp (16 * s * D'' (q.1 ∩ SCProb.occSet q.2) (bv q.1))) := by
            have hsq : Real.sqrt (wt q) * Real.sqrt (wt q) = wt q := Real.mul_self_sqrt (hwt0 q)
            calc wt q * (Real.exp (16 * s * D' q.2) *
                    Real.exp (16 * s * D'' (q.1 ∩ SCProb.occSet q.2) (bv q.1)))
                = (Real.sqrt (wt q) * Real.sqrt (wt q)) *
                    (Real.exp (16 * s * D' q.2) *
                      Real.exp (16 * s * D'' (q.1 ∩ SCProb.occSet q.2) (bv q.1))) := by rw [hsq]
              _ = _ := by ring
    have hnonneg : 0 ≤ ∑ q ∈ idx, wt q * Real.exp (s * markCount H mR a S (bv q.1)) :=
      sum_nonneg fun q _ => mul_nonneg (hwt0 q) (Real.exp_pos _).le
    have hsq1 := pow_le_pow_left₀ hnonneg hle1 2
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq idx
      (fun q => Real.sqrt (wt q) * Real.exp (16 * s * D' q.2))
      (fun q => Real.sqrt (wt q) * Real.exp (16 * s * D'' (q.1 ∩ SCProb.occSet q.2) (bv q.1)))
    have hrew1 : ∀ q, (Real.sqrt (wt q) * Real.exp (16 * s * D' q.2)) ^ 2 =
        wt q * Real.exp (32 * s * D' q.2) := fun q => by
      rw [mul_pow, Real.sq_sqrt (hwt0 q), sq (Real.exp _), ← Real.exp_add]
      congr 2; ring
    have hrew2 : ∀ q, (Real.sqrt (wt q) * Real.exp (16 * s * D'' (q.1 ∩ SCProb.occSet q.2) (bv q.1))) ^ 2 =
        wt q * Real.exp (32 * s * D'' (q.1 ∩ SCProb.occSet q.2) (bv q.1)) := fun q => by
      rw [mul_pow, Real.sq_sqrt (hwt0 q), sq (Real.exp _), ← Real.exp_add]
      congr 2; ring
    refine hsq1.trans (hcs.trans_eq ?_)
    rw [sum_congr rfl fun q _ => hrew1 q, sum_congr rfl fun q _ => hrew2 q]
  -- Step 4: bound Factor 1 via sequential Bernoulli domination
  have hfac1 : ∑ q ∈ idx, wt q * Real.exp (32 * s * D' q.2) ≤ Real.exp (32 * s * E2t) := by
    have hsum_pr : ∑ I ∈ indepSets G univ, SCN10.hcPr G (fun _ => lamc d) univ I = 1 := by
      have h1 := SCN10.sum_hcPr (G := G) hlamc0 univ
      rw [← h1]
      refine sum_subset (subset_univ _) fun I _ hnot => ?_
      unfold SCN10.hcPr; rw [if_neg hnot]
    have hsplit : ∑ q ∈ idx, wt q * Real.exp (32 * s * D' q.2) =
        ∑ θ : V → Bool, bernLaw V p θ * Real.exp (32 * s * D' θ) := by
      rw [Finset.sum_product]
      calc ∑ I ∈ indepSets G univ, ∑ θ : V → Bool,
              SCN10.hcPr G (fun _ => lamc d) univ I * bernLaw V p θ * Real.exp (32 * s * D' θ)
          = ∑ I ∈ indepSets G univ, SCN10.hcPr G (fun _ => lamc d) univ I *
              ∑ θ : V → Bool, bernLaw V p θ * Real.exp (32 * s * D' θ) :=
            sum_congr rfl fun I _ => by rw [mul_sum]; exact sum_congr rfl fun θ _ => by ring
        _ = (∑ I ∈ indepSets G univ, SCN10.hcPr G (fun _ => lamc d) univ I) *
              ∑ θ : V → Bool, bernLaw V p θ * Real.exp (32 * s * D' θ) := by rw [← sum_mul]
        _ = ∑ θ : V → Bool, bernLaw V p θ * Real.exp (32 * s * D' θ) := by rw [hsum_pr, one_mul]
    rw [hsplit]
    have hdec := hdecomp H mR hmR a ha S (fun _ => 0) L B hL hB
    have hΔpos : 0 < 16 * ML / a := by positivity
    have hlam_bd : 32 * s ≤ Real.log 2 / (16 * ML / a) := by
      calc 32 * s ≤ Real.log 2 * a / (16 * ML) := hs1
        _ = Real.log 2 / (16 * ML / a) := by field_simp
    have hlip : ∀ θ z, |D' θ - D' (SCProb.flipAt θ z)| ≤ 16 * ML / a := fun θ z =>
      (hdec.2.2.1 θ z).trans (by
        have := mul_le_mul_of_nonneg_left (hcolL z) (by positivity : (0 : ℝ) ≤ 16 / a)
        linarith [show (16 / a) * ML = 16 * ML / a by ring])
    have hlog := log_mgf_bern_le ht ht2 hΔpos (by linarith) hlam_bd D' hdec.2.2.2 hlip
    have hpos : 0 < ∑ θ : V → Bool, bernLaw V p θ * Real.exp (32 * s * D' θ) :=
      lt_of_lt_of_le (mul_pos (bernLaw_pos hp0 hp1 (fun _ => false)) (Real.exp_pos _))
        (single_le_sum (fun θ _ => mul_nonneg (bernLaw_nonneg hp0.le hp1.le θ) (Real.exp_pos _).le)
          (mem_univ (fun _ => false)))
    exact (Real.log_le_iff_le_exp hpos).1 hlog
  -- Step 5: bound Factor 2 via `joint_bern_eq_annLaw` + `piAnn_exp_d2_le`
  have hfac2 : ∑ q ∈ idx, wt q * Real.exp (32 * s * D'' (q.1 ∩ SCProb.occSet q.2) (bv q.1)) ≤
      Real.exp (64 * s * MD) := by
    have hrew : ∑ q ∈ idx, wt q * Real.exp (32 * s * D'' (q.1 ∩ SCProb.occSet q.2) (bv q.1)) =
        ∑ A ∈ indepSets G univ, SCN10.annLaw G (lamc d) t univ A *
          piAnn G d t A (fun σ => Real.exp (32 * s * D'' A σ)) := by
      rw [Finset.sum_product]
      have h1 : ∑ I ∈ indepSets G univ, ∑ θ : V → Bool,
            SCN10.hcPr G (fun _ => lamc d) univ I * bernLaw V p θ *
              Real.exp (32 * s * D'' (I ∩ SCProb.occSet θ) (bv I)) =
          ∑ I ∈ indepSets G univ, SCN10.hcPr G (fun _ => lamc d) univ I *
            ∑ θ : V → Bool, bernLaw V p θ *
              Real.exp (32 * s * D'' (I ∩ SCProb.occSet θ) (bv I)) :=
        sum_congr rfl fun I _ => by rw [mul_sum]; exact sum_congr rfl fun θ _ => by ring
      rw [h1]
      exact joint_bern_eq_annLaw G hlamc (fun A I => Real.exp (32 * s * D'' A (bv I)))
    rw [hrew]
    have hsum_ann : ∑ A ∈ indepSets G univ, SCN10.annLaw G (lamc d) t univ A = 1 := by
      have hmix := SCN10.annLaw_mix (G := G) hlamc.le ht.le univ (fun _ => (1 : ℝ))
      have hlamt0 : ∀ _ : V, (0 : ℝ) ≤ lamc d * Real.exp (-t) := fun _ =>
        mul_nonneg hlamc.le (Real.exp_pos _).le
      rw [hcE_const hlamc0] at hmix
      rw [← hmix]
      refine sum_congr rfl fun A _ => ?_
      rw [hcE_const hlamt0, mul_one]
    calc ∑ A ∈ indepSets G univ, SCN10.annLaw G (lamc d) t univ A *
            piAnn G d t A (fun σ => Real.exp (32 * s * D'' A σ))
        ≤ ∑ A ∈ indepSets G univ, SCN10.annLaw G (lamc d) t univ A * Real.exp (64 * s * MD) := by
          refine sum_le_sum fun A hA =>
            mul_le_mul_of_nonneg_left ?_ (SCN10.annLaw_nonneg hlamc.le ht.le univ A)
          have hdec := hdecomp H mR hmR a ha S (fun α => piAnn G d t A (S α)) L B hL hB
          have hbd := piAnn_exp_d2_le hd G hdeg H mR ha ht (by linarith) hMB S B hflip hopB
            hA hdec.2.1 (hMD_bd A hA) (by linarith) hs2
          simpa [D'', show 2 * (32 * s) * MD = 64 * s * MD by ring] using hbd
      _ = (∑ A ∈ indepSets G univ, SCN10.annLaw G (lamc d) t univ A) * Real.exp (64 * s * MD) := by
          rw [← sum_mul]
      _ = Real.exp (64 * s * MD) := by rw [hsum_ann, one_mul]
  -- Step 6: combine Factor 1 and Factor 2
  have hfac1_nonneg : 0 ≤ ∑ q ∈ idx, wt q * Real.exp (32 * s * D' q.2) :=
    sum_nonneg fun q _ => mul_nonneg (hwt0 q) (Real.exp_pos _).le
  have hsq_le : (∑ σ, SCCutsPre.muC G d σ * Real.exp (s * markCount H mR a S σ)) ^ 2 ≤
      (Real.exp (16 * s * E2t + 32 * s * MD)) ^ 2 := by
    rw [hLHS_eq]
    calc (∑ q ∈ idx, wt q * Real.exp (s * markCount H mR a S (bv q.1))) ^ 2
        ≤ (∑ q ∈ idx, wt q * Real.exp (32 * s * D' q.2)) *
            (∑ q ∈ idx, wt q * Real.exp (32 * s * D'' (q.1 ∩ SCProb.occSet q.2) (bv q.1))) := hcs_sq
      _ ≤ Real.exp (32 * s * E2t) * Real.exp (64 * s * MD) :=
          mul_le_mul hfac1 hfac2
            (sum_nonneg fun q _ => mul_nonneg (hwt0 q) (Real.exp_pos _).le)
            (Real.exp_pos _).le
      _ = (Real.exp (16 * s * E2t + 32 * s * MD)) ^ 2 := by
          rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hle_exp : ∑ σ, SCCutsPre.muC G d σ * Real.exp (s * markCount H mR a S σ) ≤
      Real.exp (16 * s * E2t + 32 * s * MD) :=
    le_of_sq_le_sq hsq_le (Real.exp_pos _).le
  exact (Real.log_le_iff_le_exp hLHS_pos).2 hle_exp

end CritFPTAS.SCLevelsN1518.N
