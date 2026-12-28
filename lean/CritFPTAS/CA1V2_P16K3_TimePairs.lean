import CritFPTAS.CA1V2_P16K3_TimeGeo

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.TimeGeo
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 P16K P16K2Skeptic.DartCX
open SC.Hrel SCGeom ConcreteCA1.L D0.Time
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 4096

variable {d D r s : ℕ} {K : ℝ} {x : Instc d} {w : Word d x.t}
  {Λ Γ : Type} [Fintype Λ] [Fintype Γ] {μ : Λ → ℝ} {ν : Γ → ℝ}
  {p : Λ → Fin x.t} {q : Γ → Fin x.t} {a : Λ → List x.V} {b : Γ → List x.V}
  {A : Λ → Γ → ℝ}
local notation "X₀" => (P2cx.backbone x w)
local notation "Z₀" => (graphZ x w)
local notation "C₀" => (1 + |K|)
local notation "K₀" => (g4 d D K)
local notation "H₀" => (dneg (Real.log d))

def PairPrice (hd : 2 ≤ d) (x : Instc d) (w : Word d x.t) (D : ℕ) (K : ℝ)
    (r s : ℕ) (p : Λ → Fin x.t) (μ F : Λ → ℝ) : Prop :=
  (∑ i, μ i * F i ≤ g3first d D K * (1+(r:ℝ)+s)^4 * graphZ x w) ∧
  (∑ j, (∑ i ∈ univ.filter (fun i => p i = j), μ i * F i)^2 ≤
   g3second hd D K * dneg (Real.log d) (g3rate * (max r s : ℕ)) * graphZ x w)

private theorem pass_live (hd : 2 ≤ d) (hμ : ∀ i, 0 ≤ μ i) (F : Λ → ℝ)
    (htot : ∑ i : Live μ, μ i * F i ≤ g3first d D K * (1+(r:ℝ)+s)^4 * Z₀)
    (hsq : ∑ j ∈ range (x.t+1),
        (∑ i ∈ univ.filter (fun i : Live μ => (p i).val = j), μ i * F i)^2 ≤
        g3second hd D K * (d:ℝ)^(-(g3rate * (max r s : ℕ))) * Z₀) :
    PairPrice hd x w D K r s p μ F := by
  refine ⟨(active_sum hμ F).symm.trans_le htot,?_⟩
  rw [rpow_neg_eq_dneg (by exact_mod_cast (by omega : 0 < d) : 0 < (d:ℝ))] at hsq
  rw [sum_range_succ] at hsq
  refine le_trans ?_ ((le_add_of_nonneg_right (sq_nonneg _)).trans hsq)
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_le_sum fun j _ => ?_
  rw [← active_filter hμ F (fun i => p i = j)]
  simp only [Fin.val_inj,le_refl]

private theorem total_direct (hd : 2 ≤ d) (u : GeomG37.UnPair d CmT (param D K) r s) :
    ∑ i, ∑ j, u.μ₁ i * u.μ₂ j * u.Aker i j ≤
      g3first d D K * (1+(r:ℝ)+s)^4 * GeomG2.zG u.X.G d u.X.v u.X.N := by
  have hc : 0 ≤ C₀ := by positivity
  have hu := g3un_count hd D hc hc u.X r s u.ipos₁ u.arm₁ u.μ₁ u.ipos₂ u.arm₂ u.μ₂
    u.hμ₁ u.hμ₂ (fun i => (u.harm₁ i).2) (fun i => (u.harm₂ i).2) u.hext₁ u.hext₂
  have hv := g3un_count hd D hc hc u.X s r u.ipos₂ u.arm₂ u.μ₂ u.ipos₁ u.arm₁ u.μ₁
    u.hμ₂ u.hμ₁ (fun i => (u.harm₂ i).2) (fun i => (u.harm₁ i).2) u.hext₂ u.hext₁
  rw [sum_comm,show 1+(s:ℝ)+r = 1+(r:ℝ)+s by ring] at hv
  have hz := GeomG37.pcN1a_le_zG hd u.X u.hdeg
  refine le_trans ?_ ((add_le_add hu hv).trans ?_)
  · rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    rw [mul_comm (u.μ₂ j),← mul_add]
    refine mul_le_mul_of_nonneg_left (le_trans ?_
      (relUnInd_le_add u.X D (u.ipos₁ i) (u.arm₁ i) (u.ipos₂ j) (u.arm₂ j)))
      (mul_nonneg (u.hμ₁ i) (u.hμ₂ j))
    by_cases h : u.Aker i j = 0
    · rw [h]
      exact relUnInd_nonneg _ _ _ _ _ _
    unfold relUnInd
    have hh := u.hsupp i j h
    simp only [param] at hh
    rw [if_pos hh]
    exact u.hAkerSup i j
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hz (mul_nonneg
      (g3first_nn _ _ _) (by positivity)))
    unfold g3first
    ring

private theorem total_shift (hd : 2 ≤ d) (u : GeomG37.ShPair d CmT (param D K) r) :
    ∑ i, ∑ j, u.μ₁ i * u.μ₂ j * u.Aker i j ≤
      g3first d D K * (1+(r:ℝ))^4 * GeomG2.zG u.X.G d u.X.v u.X.N := by
  have hc : 0 ≤ C₀ := by positivity
  have hp : HPiv C₀ u.k₂ u.μ₂ := by
    have hm : max 1 (param D K).Cpiv = C₀ := max_eq_right (le_add_of_nonneg_right (abs_nonneg _))
    rw [← hm]
    exact u.hpiv₂
  have hu := g3sh_count hd D hc hc u.X r u.ipos₁ u.arm₁ u.μ₁ u.k₂ u.μ₂ u.hμ₁ u.hμ₂
    (fun i => (u.harm₁ i).2) u.hext₁ hp
  have hz := GeomG37.pcN1a_le_zG hd u.X u.hdeg
  refine le_trans ?_ (hu.trans ?_)
  · refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (u.hμ₁ i) (u.hμ₂ j))
    by_cases h : u.Aker i j = 0
    · rw [h]
      unfold relShInd
      split <;> norm_num
    unfold relShInd
    have hh := u.hsupp i j h
    simp only [param] at hh
    rw [if_pos hh]
    exact u.hAkerSup i j
  · have ht : g3C d D C₀ C₀ ≤ g3first d D K :=
      le_mul_of_one_le_left (g3C_nonneg _ _ hc hc) (by norm_num)
    exact (mul_le_mul_of_nonneg_left hz (mul_nonneg (g3C_nonneg _ _ hc hc) (by positivity))).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht (by positivity))
        (GeomG37.zG_pos hd u.X u.hdeg).le)

private theorem square_direct (hd : 2 ≤ d) (u : GeomG37.UnPair d CmT (param D K) r s) :
    ∑ k ∈ range (u.X.N+1),
      (∑ i ∈ univ.filter (fun i => u.ipos₁ i = k), ∑ j, u.μ₁ i * u.μ₂ j * u.Aker i j)^2 ≤
      g3second hd D K * (d:ℝ)^(-(g3rate * (max r s : ℕ))) * GeomG2.zG u.X.G d u.X.v u.X.N := by
  simp_rw [← u.row_sum_eq]
  refine le_trans (b := u.sqSum)
    (le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)) ?_
  have hu := (GeomG37.g3_second_un (Cm := CmT) hd (by decide)
    g3rate_pos g3rate_lt (param D K)).choose_spec.2 r s u
  have hv := (GeomG37.g3_second_sh (Cm := CmT) hd (by decide)
    g3rate_pos g3rate_lt (param D K)).choose_spec.1
  exact hu.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hv) (by positivity))
    (GeomG37.zG_pos hd u.X u.hdeg).le)

private theorem square_shift (hd : 2 ≤ d) (u : GeomG37.ShPair d CmT (param D K) r) :
    ∑ k ∈ range (u.X.N+1),
      (∑ i ∈ univ.filter (fun i => u.ipos₁ i = k), ∑ j, u.μ₁ i * u.μ₂ j * u.Aker i j)^2 ≤
      g3second hd D K * (d:ℝ)^(-(g3rate * (r : ℕ))) * GeomG2.zG u.X.G d u.X.v u.X.N := by
  simp_rw [← u.row_sum_eq]
  refine le_trans (b := u.sqSum)
    (le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)) ?_
  have hu := (GeomG37.g3_second_sh (Cm := CmT) hd (by decide)
    g3rate_pos g3rate_lt (param D K)).choose_spec.2 r u
  have hv := (GeomG37.g3_second_un (Cm := CmT) hd (by decide)
    g3rate_pos g3rate_lt (param D K)).choose_spec.1
  exact hu.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hv) (by positivity))
    (GeomG37.zG_pos hd u.X u.hdeg).le)

theorem Direct.price (hd : 2 ≤ d) (hw : (x.P.bareRun w).isSome)
    (hA : ∀ i j, 0 ≤ A i j)
    (ha : Arms x w K r p μ a) (hb : Arms x w K s q ν b) (h : Direct x w D p q μ ν A a b) :
    PairPrice hd x w D K r s p μ (fun i => ∑ j, A i j * ν j) := by
  let u : GeomG37.UnPair d CmT (param D K) r s :=
    { V := x.V
      X := X₀
      dG := x.P.instDecidableRelAdjGS
      hdeg := x.P.GS_degree_le
      hbb := bb_of_live hw
      Λ₁ := Live μ
      Λ₂ := Live ν
      ipos₁ := fun i => (p i).val
      arm₁ := fun i => a i
      μ₁ := fun i => μ i
      ipos₂ := fun i => (q i).val
      arm₂ := fun i => b i
      μ₂ := fun i => ν i
      Aker := fun i j => A i j
      hμ₁ := fun i => i.2.le
      hμ₂ := fun i => i.2.le
      hAker0 := fun i j => hA i j
      hAkerSup := fun i j => (Arc.un ha hb h).le_one i j
      harm₁ := fun i => ⟨(ha.valid i i.2).1,(ha.valid i i.2).2.1⟩
      harm₂ := fun i => ⟨(hb.valid i i.2).1,(hb.valid i i.2).2.1⟩
      hcap₁ := fun i => (ha.valid i i.2).2.2
      hcap₂ := fun i => (hb.valid i i.2).2.2
      hext₁ := ha.ext_live
      hext₂ := hb.ext_live
      hsupp := fun i j hn => (h i j hn).2.2.2 }
  have he (i : Live μ) :
      μ i * ∑ j, A i j * ν j = ∑ j : Live ν, μ i * ν j * A i j := by
    simp_rw [mul_comm (A i _)]
    rw [← active_sum hb.nn (A i),mul_sum]
    exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
  refine pass_live hd ha.nn _ ?_ ?_
  · simp_rw [he]
    exact total_direct hd u
  · simp_rw [he]
    exact square_direct hd u

theorem embed_piv (κ : Fin x.t ↪ ℕ) (hν : ∀ j, 0 ≤ ν j)
    (hpiv : ∀ k, ∑ j ∈ univ.filter (fun j => q j = k), ν j ≤ C₀) :
    HPiv (max 1 C₀) (fun j => κ (q j)) ν := by
  intro k
  by_cases h : ∃ j, κ (q j) = k
  · obtain ⟨j,rfl⟩ := h
    refine le_trans ?_ ((hpiv (q j)).trans (le_max_right _ _))
    exact sum_le_sum_of_subset_of_nonneg (fun i hi => mem_filter.mpr
      ⟨mem_univ _,κ.injective (mem_filter.mp hi).2⟩) (fun i _ _ => hν i)
  · push Not at h
    simp [h]
    positivity

theorem idx_piv {e : ℕ} (hν : ∀ j, 0 ≤ ν j)
    (hpiv : ∀ k, ∑ j ∈ univ.filter (fun j => q j = k), ν j ≤ C₀) :
    HPiv (max 1 C₀) (fun j => idx e (q j)) ν :=
  embed_piv (idxEmb e) hν hpiv

theorem Shift.price (hd : 2 ≤ d) (hw : (x.P.bareRun w).isSome)
    (hA : ∀ i j, 0 ≤ A i j) (ha : Arms x w K r p μ a) (hν : ∀ j, 0 ≤ ν j)
    (hpiv : ∀ k, ∑ j ∈ univ.filter (fun j => q j = k), ν j ≤ C₀)
    {κ : Fin x.t ↪ ℕ} (h : Shift x w D p q μ ν A a κ) :
    PairPrice hd x w D K r 0 p μ (fun i => ∑ j, A i j * ν j) := by
  let u : GeomG37.ShPair d CmT (param D K) r :=
    { V := x.V
      X := X₀
      dG := x.P.instDecidableRelAdjGS
      hdeg := x.P.GS_degree_le
      hbb := bb_of_live hw
      Λ₁ := Live μ
      Λ₂ := Γ
      ipos₁ := fun i => (p i).val
      arm₁ := fun i => a i
      μ₁ := fun i => μ i
      k₂ := fun j => κ (q j)
      μ₂ := ν
      Aker := fun i j => A i j
      hμ₁ := fun i => i.2.le
      hμ₂ := hν
      hAker0 := fun i j => hA i j
      hAkerSup := fun i j => (Arc.sh ha κ hν hpiv h (s:=0) rfl).le_one i j
      harm₁ := fun i => ⟨(ha.valid i i.2).1,(ha.valid i i.2).2.1⟩
      hcap₁ := fun i => (ha.valid i i.2).2.2
      hext₁ := ha.ext_live
      hpiv₂ := embed_piv κ hν hpiv
      hsupp := fun i j hn => (h i j hn).2.2.2.2 }
  have he (i : Live μ) :
      μ i * ∑ j, A i j * ν j = ∑ j, μ i * ν j * A i j := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  refine pass_live hd ha.nn _ ?_ ?_
  · simp_rw [he,Nat.cast_zero,add_zero]
    exact total_shift hd u
  · simp_rw [he,max_eq_left (Nat.zero_le r)]
    exact square_shift hd u

theorem Arc.price (hd : 2 ≤ d) (hw : (x.P.bareRun w).isSome)
    (hA : ∀ i j, 0 ≤ A i j) (h : Arc x w D K r s p q μ ν A) :
    PairPrice hd x w D K r s p μ (fun i => ∑ j, A i j * ν j) := by
  cases h with
  | un ha hb hu => exact hu.price hd hw hA ha hb
  | sh ha _ hn hp hs he => subst s; exact hs.price hd hw hA ha hn hp

theorem Arc.back_price (hd : 2 ≤ d) (hw : (x.P.bareRun w).isSome)
    (hA : ∀ i j, 0 ≤ A i j) (h : Arc x w D K r s p q μ ν A) (hs : 0 < s) :
    PairPrice hd x w D K s r q ν (fun j => ∑ i, μ i * A i j) := by
  cases h with
  | un ha hb hu =>
    simpa only [mul_comm (A _ _)] using hu.flip.price hd hw (fun i j => hA j i) hb ha
  | sh _ _ _ _ _ he => omega

theorem Arc.loop_price (hd : 2 ≤ d) (hw : (x.P.bareRun w).isSome) {B : Λ → Λ → ℝ}
    (hB : ∀ i j, 0 ≤ B i j) (h : Arc x w D K r s p p μ μ B) :
    PairPrice hd x w D K r 0 p μ (fun i => B i i) := by
  let U (i : Λ) (j : Fin x.t) := if p i = j then B i i else 0
  have hU : ∀ i j, 0 ≤ U i j := by intro i j; unfold U; split <;> simp [hB]
  have ho : ∀ j : Fin x.t, ∑ i ∈ univ.filter (fun i => id i = j), (1:ℝ) ≤ C₀ := by
    intro j
    have ht : univ.filter (fun i : Fin x.t => id i = j) = {j} := by ext; simp
    rw [ht,sum_singleton]
    exact le_add_of_nonneg_right (abs_nonneg _)
  have he : Arc x w D K r 0 p id μ (fun _ => 1) U := by
    cases h with
    | un ha _ hu =>
      refine .sh_sub ha 0 (fun _ => zero_le_one) ho ?_ rfl
      intro i j hij
      unfold U at hij
      split at hij
      · have hf := (hu i i hij).2.2.2
        rcases hf with h|h <;> exact (lt_irrefl _ h.1).elim
      contradiction
    | sh ha κ _ _ hs _ =>
      refine .sh ha κ (fun _ => zero_le_one) ho ?_ rfl
      intro i j hij
      unfold U at hij ⊢
      split at hij
      · next hh =>
          subst j
          rw [if_pos rfl]
          obtain ⟨hm,-,hu,he,hs'⟩ := hs i i hij
          exact ⟨hm,zero_lt_one,hu,he,hs'⟩
      contradiction
  simpa [U] using he.price hd hw hU
end CritFPTAS.CA1V2J.P16.P16K3.TimeGeo
end
