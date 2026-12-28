import CritFPTAS.CA1V2_P16K3_TimeG10
import CritFPTAS.CA1V2_P16K3_TimeBranchG10
import CritFPTAS.CA1V2_P16K3_TimePrefix

/-! The absolute G10 estimate on the orbit chosen at a paired role.
When the orbit starts on its cycle, that cycle has at least three members.
Otherwise the only possible use of G9 is an initial edge entering the cycle. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.TimeGeo
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 P16K P16K2Skeptic.DartCX
open SC.Hrel SCGeom ConcreteCA1.L D0.Time SCGen ArrowForest
open scoped Classical
open private retain_edge from CritFPTAS.CA1V2_P16K3_TimeBridge
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

variable {d D k : ℕ} {K : ℝ} {x : Instc d} {w : Word d x.t}
  {Λ : Type} [Fintype Λ] [DecidableEq Λ] {p : Λ → Fin x.t}
  {J : Diagram (Fin (k+1)) Λ} {b₀ : Fin (k+1)}

local notation "Z₀" => (graphZ x w)
local notation "C₀" => (g4 d D K)
local notation "H₀" => (dneg (Real.log d))
local notation "δ₀" => (c1G7 gammaT)

private theorem long_relax (n : ℕ) {C P Q Z L S K₉ U γ δ : ℝ}
    (hC : 2 ≤ C) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hZ : 0 ≤ Z)
    (hL : 0 ≤ L) (hS : 1 ≤ S) (hK : 0 ≤ K₉) (hU : 0 ≤ U)
    (hγ : 0 ≤ γ) (hδ : δ ≤ 1) :
    C ^ n * P * Z * dneg L (γ / 6 * U) ≤
      ((C^5)^n)^2 * (P+Q) * Real.exp (γ * K₉ * L) * Z * dneg L (γ * δ / (6*S) * U) := by
  have hc : 1 ≤ C := le_trans (by norm_num) hC
  have hc₀ := zero_le_one.trans hc
  have hpow : C^n ≤ ((C^5)^n)^2 := by
    rw [← pow_mul,← pow_mul]; exact pow_le_pow_right₀ hc (by omega)
  have hp := mul_le_mul hpow (le_add_of_nonneg_right hQ : P ≤ P+Q) hP (sq_nonneg _)
  have hs : 0 < S := zero_lt_one.trans_le hS
  have hγ' : γ * δ / (6*S) ≤ γ / 6 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_left (hδ.trans hS) hγ]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (hp.trans (le_mul_of_one_le_right
    (by positivity) (Real.one_le_exp (by positivity)))) hZ)
    (dneg_anti hL (mul_le_mul_of_nonneg_right hγ' hU)) (dneg_pos _ _).le (by positivity)

theorem g10_ring (hd : 2 ≤ d) (hw : (x.P.bareRun w).isSome)
    (hJ : J.Pos) (ℓ₀ : Λ) (hπ : J.π = ArrowForest.step b₀)
    (M R T O : Fin (k+1) → ℕ)
    (S K₉ : ℝ) (hS : 1 ≤ S) (hK : 0 ≤ K₉) (hExt : (d:ℝ) + 1 ≤ K)
    (hcycle : b₀ = 0 → 2 ≤ k)
    (ha : ∀ i, Arc x w D K (R i) (T i) p p (J.μ i) (J.μ (J.π i)) (J.A i))
    (hr : ∀ i, R i ≤ M i) (ht : ∀ i, T i ≤ M (J.π i))
    (hp : ∀ i < b₀, R i = M i)
    (ho : ∀ i, b₀ ≤ i → O (J.π i) ≤ T i)
    (hm : ∀ i, b₀ ≤ i → M i ≤ R i + O i)
    (hl : b₀ = Fin.last k → R b₀ = M b₀)
    (h9 : ∀ i < b₀, J.π i = b₀ → i = 0 → (T i : ℝ) ≤ S * ((M i : ℝ) + K₉)) :
    J.massOn ℓ₀ univ ≤
      ((C₀^5)^(k+1))^2 * (g3first d D K * (1+2*(∑ i, (M i:ℝ)))^4 + g3second hd D K) *
      Real.exp (gammaT * K₉ * Real.log d) * Z₀ *
      H₀ (gammaT * δ₀ / (6*S) * ∑ i, (M i:ℝ)) := by
  have hL := (log_pos_of_two_le hd).le
  have hZ := graphZ_nn hd x w
  have hC := g4_ge d D K
  have hc : 1 ≤ C₀ := le_trans (by norm_num) hC
  have hc₀ := zero_le_one.trans hc
  have hδ : 0 < δ₀ := by unfold c1G7; exact div_pos (pow_pos gammaT_pos _) (by norm_num)
  have hδ1 : δ₀ ≤ 1 := by norm_num [c1G7,gammaT,CmT]
  have hδγ : 4 * δ₀ ≤ gammaT := by norm_num [c1G7,gammaT,CmT]
  have hSγ : 2 * gammaT ≤ S := le_trans (by norm_num [gammaT,CmT]) hS
  have hP : 0 ≤ g3first d D K * (1+2*(∑ i, (M i:ℝ)))^4 :=
    mul_nonneg (g3first_nn _ _ _) (by positivity)
  have hQ := g3second_nn hd D K
  by_cases hr₀ : b₀ = 0
  · let n := k - 2
    have hk := hcycle hr₀
    have he : k = b₀.val + (n+1) + 1 := by rw [hr₀]; dsimp [n]; omega
    let c := ArrowForest.interval b₀ he
    obtain ⟨_,_,hmap,hcs⟩ := interval_spec b₀ he
    have hcyc : univ.map c = univ := by rw [show univ.map c = cycle b₀ from hmap, hr₀]; simp [cycle]
    have he' := g10_long (Y := univ) (p := fun _ => p) (M := M) (R := R) (T := T) (O := O)
      hd hw hJ ℓ₀ (fun i _ => mem_univ (J.π i)) (n := n) c
      (fun j => by rw [hπ]; exact hcs j) (subset_univ _)
      (fun i _ _ => hcyc.symm ▸ mem_univ i)
      (fun i _ => ha i) (fun i _ => hr i) (fun i _ => ht i)
      (by rw [hcyc]; simp) (fun i _ => ho i (by simp [hr₀])) (fun i _ => hm i (by simp [hr₀]))
    rw [card_univ,Fintype.card_fin] at he'
    exact he'.trans (long_relax _ hC hP hQ hZ hL hS hK (by positivity) gammaT_pos.le hδ1)
  obtain ⟨F,hF,htot,hpair⟩ := retain_edge hd hw hJ hπ ha hr ht ho hm hl
  have hpin := g6_pin J hJ ℓ₀ b₀ hπ hL gammaT_pos.le hc
    (fun i => (M i:ℝ)) (fun i => (R i:ℝ)) (fun i => (O i:ℝ))
    (fun _ _ => Nat.cast_nonneg _) (fun _ _ => Nat.cast_nonneg _)
    (fun i hi => by exact_mod_cast hm i (mem_filter.mp hi).2)
    (fun i _ => (ha i).fwd hd hw (hJ.2 i))
    (fun i hi y => ((ha i).bwd hd hw (hJ.2 i) y).trans (mul_le_mul_of_nonneg_left
      (dneg_anti hL (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (ho i (mem_filter.mp hi).2))
        gammaT_pos.le)) hc₀))
    (fun i _ y z => ((ha i).le_one y z).trans hc) F hF
  obtain ⟨hL1,hG7⟩ := g7_of_pair J hJ ℓ₀ b₀ p hL hδ.le hδγ
    (pow_nonneg hc₀ (k+2)) hP hQ hc₀ hZ (fun i => (M i:ℝ)) (fun _ => Nat.cast_nonneg _)
    F hpin ((ha b₀).piv hd) htot hpair
  have hpos : 0 < b₀.val := by
    by_contra! he
    exact hr₀ (Fin.ext (Nat.eq_zero_of_le_zero he))
  let v : Fin (k+1) := ⟨b₀.val-1,by omega⟩
  let u : Fin (k+1) := ⟨b₀.val-2,by omega⟩
  have hv : v < b₀ := by change b₀.val-1 < b₀.val; omega
  have hu : u < b₀ := by change b₀.val-2 < b₀.val; omega
  have hvπ : J.π v = b₀ := by
    rw [hπ,ArrowForest.step,dif_pos (show v.val < k from by omega)]
    apply Fin.ext
    change b₀.val-1+1 = b₀.val
    omega
  have huπ (hne : u ≠ v) : J.π u = v := by
    rw [hπ,ArrowForest.step,dif_pos (show u.val < k from by omega)]
    apply Fin.ext
    have hne' : b₀.val-2 ≠ b₀.val-1 := fun h => hne (Fin.ext h)
    change b₀.val-2+1 = b₀.val-1
    omega
  have hhead := ha v
  rw [hvπ] at hhead
  obtain ⟨B,pref,G,hpiv,hgn,hdm,hsg,havg,hext⟩ := hhead.prefix hd hw hExt (hJ.2 _)
  have hsum (i) : (M i:ℝ) ≤ ∑ j, (M j:ℝ) :=
    single_le_sum (f := fun j => (M j:ℝ)) (fun _ _ => Nat.cast_nonneg _) (mem_univ i)
  have hR (i) := (Nat.cast_le.mpr (hr i)).trans (hsum i)
  have hT (i) := (Nat.cast_le.mpr (ht i)).trans (hsum _)
  refine g10_enter gammaT_pos hδ hδ1 hS hSγ hK hL hC hP hQ hZ hJ ℓ₀ hπ
    (fun i => (M i:ℝ)) (fun _ => Nat.cast_nonneg _) (Nat.cast_nonneg (T v))
    hu hv hvπ huπ ?_ ?_ (hhead.bwd hd hw (hJ.2 _)) ?_
    hL1 (fun y => (hpin y).2) p hG7 pref (fun b => b.val.1) G hpiv hgn hdm hsg ?_ hext
  · intro he
    apply h9 v hv hvπ
    apply Fin.ext
    have he' : b₀.val - 2 = b₀.val - 1 := congrArg Fin.val he
    change b₀.val - 1 = 0
    omega
  · intro i hi
    rw [← hp i hi]
    exact (ha i).fwd hd hw (hJ.2 _)
  · intro i hi
    rw [← hi]
    have h := (((ha i).price hd hw (hJ.2 _)).relax hd (hR i) (hT i)
      (m := 0) (Nat.zero_le _)).1
    simpa only [mul_sum,mul_assoc] using h
  · exact havg.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith only [hR v,hT v]) _)
      (g3first_nn _ _ _)) hZ)

end CritFPTAS.CA1V2J.P16.P16K3.TimeGeo
end
