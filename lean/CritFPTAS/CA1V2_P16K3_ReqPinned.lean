import CritFPTAS.CA1V2_P16K3_TimeBridge
import CritFPTAS.CA1V2_P16K3_TimeGeom

/-! # G5 with the full first label held fixed

The square is integrated against the first measure after pinning its complete
label. At a cycle through that label the gain in length excludes the first
arm. For a proper entering chain and for a forecast the gain holds on every
arm. -/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ArrowForest
open Finset CritFPTAS.SCGen CritFPTAS.SCGeom
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
variable {k : ℕ} {Λ J : Type*} [Fintype Λ] [DecidableEq Λ] [Fintype J] [DecidableEq J]

theorem g5_spine_pin
    {γ c₁ L Cf Cb Cpc Csf Cq7 Z : ℝ}
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hc₁ : 0 < c₁) (hc₁γ : c₁ ≤ γ / 2) (hL : 0 ≤ L)
    (hCf : 1 ≤ Cf) (hCb : 1 ≤ Cb) (hCpc : 0 ≤ Cpc) (hCsf : 0 ≤ Csf) (hCq7 : 0 ≤ Cq7)
    (hZ : 0 ≤ Z)
    (D : Diagram (Fin (k+1)) Λ) (hD : D.Pos) (ℓ₀ : Λ)
    (r : Fin (k+1)) (hπ : D.π = step r) (piv : Λ → J)
    (m t : Fin (k+1) → ℝ) (hm : ∀ i, 0 ≤ m i) (ht : ∀ i < r, 0 ≤ t i)
    (hfwd : ∀ i < r, D.FwdBd i (Cf * dneg L (γ * m i)))
    (hbwd : ∀ i < r, ∀ y, ∑ ℓ, D.A i y ℓ * D.μ (D.π i) ℓ ≤ Cb * dneg L (γ * t i))
    (hL1 : D.massOn ℓ₀ (cycle r) ≤ Cpc * Z)
    (hSF : ∀ ℓ, (D.pin r ℓ).massOn ℓ₀ (cycle r) ≤
      Csf * dneg L (γ / 2 * ∑ i ∈ (cycle r).erase r, m i))
    (hG7 : ∑ j, (∑ ℓ ∈ univ.filter (fun ℓ => piv ℓ = j),
        D.μ r ℓ * (D.pin r ℓ).massOn ℓ₀ (cycle r)) ^ 2 ≤
      Cq7 * dneg L (c₁ * ∑ i ∈ cycle r, m i) * Z)
    (hA1 : ∀ i < r, D.π i = r → ∀ x y, D.A i x y ≤ 1)
    (S : Λ → Finset J)
    (hS : ∀ i < r, D.π i = r → ∀ x y, 0 < D.μ i x → 0 < D.μ r y →
      0 < D.A i x y → piv y ∈ S x)
    (hcard : ∀ i < r, D.π i = r → ∀ x, ((S x).card : ℝ) * dneg L (t i) ≤ Cb) :
    ∑ ℓ, D.μ 0 ℓ * ((D.pin 0 ℓ).massOn ℓ₀ univ) ^ 2 ≤
      (Cf ^ 2 * Cb) ^ (k+1) * (Csf * Cpc + Cq7) * Z *
        dneg L (γ * c₁ / 2 * ((∑ i, m i) - m 0)) := by
  have hCf0 : 0 ≤ Cf := zero_le_one.trans hCf
  have hCb0 : 0 ≤ Cb := zero_le_one.trans hCb
  by_cases hr : r = 0
  · subst r
    have hmem : (0 : Fin (k+1)) ∈ cycle 0 := mem_filter.mpr ⟨mem_univ _,le_rfl⟩
    have hg := SCGeom.N.g5_root hγ.le hL hCf hCsf hCpc D hD ℓ₀
      (T := univ) (fun i _ => mem_univ _) (step_closed D 0 hπ) (subset_univ _)
      (fun i _ => step_periodic D 0 hπ i) hmem m hm _ _ rfl hZ
      (fun i => Cf * dneg L (γ * m i))
      (fun i hi => hfwd i (lt_of_not_ge fun he =>
        (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,he⟩)))
      (fun _ _ => le_rfl) hL1 hSF
    rw [card_univ,Fintype.card_fin,pow_mul,mul_assoc _ Csf Cpc] at hg
    refine hg.trans (mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul ?_ (le_add_of_nonneg_right hCq7) (mul_nonneg hCsf hCpc) (by positivity)) hZ)
      (dneg_anti hL ?_) (dneg_pos _ _).le (by positivity))
    · exact pow_le_pow_left₀ (sq_nonneg _) (le_mul_of_one_le_right (sq_nonneg _) hCb) _
    · have hn : 0 ≤ (∑ i, m i) - m 0 := sub_nonneg.mpr
        (single_le_sum (fun i _ => hm i) (mem_univ _))
      exact mul_le_mul_of_nonneg_right (by nlinarith) hn
  let n := r.val - 1
  have hn : n + 1 = r.val := by
    have h0 : r.val ≠ 0 := fun h => hr (Fin.ext h)
    unfold n; omega
  let u : Fin (n+1) → Fin (k+1) := fun j => ⟨j.val,by omega⟩
  have hu (j) : u j < r := by change j.val < r.val; omega
  have hstep (j : Fin n) : D.π (u j.castSucc) = u j.succ := by
    rw [hπ,step,dif_pos (show (u j.castSucc).val < k by change j.val < k; omega)]
    rfl
  have hlast : D.π (u (Fin.last n)) = r := by
    rw [hπ,step,dif_pos (show (u (Fin.last n)).val < k by change n < k; omega)]
    exact Fin.ext hn
  have hmem : r ∈ cycle r := mem_filter.mpr ⟨mem_univ _,le_rfl⟩
  have hlt (i) (hi : i ∈ univ \ cycle r) : i < r :=
    lt_of_not_ge (fun h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,h⟩))
  have hg := G5.g5_chain hγ hγ1 hc₁ hc₁γ hL hCf hCb hCpc hCsf hCq7 D hD ℓ₀
    (T := univ) (fun i _ => mem_univ _) (step_closed D r hπ) (subset_univ _)
    (fun i _ => step_periodic D r hπ i) hmem m hm _ _ rfl hZ
    n u (fun i j he => Fin.ext (congrArg (fun z : Fin (k+1) => z.val) he)) (fun _ => mem_univ _)
    (fun j hj => (not_le.mpr (hu j)) (mem_filter.mp hj).2) hstep hlast
    (fun j => t (u j)) (fun j => ht _ (hu j))
    (fun i => Cf * dneg L (γ * m i)) (fun i hi => hfwd _ (hlt i hi))
    (fun _ _ => le_rfl) (fun j => hbwd _ (hu j)) hL1 hSF
    piv (by rw [add_sum_erase _ _ hmem]; exact hG7) (hA1 _ (hu _) hlast) S
    (hS _ (hu _) hlast) (hcard _ (hu _) hlast)
  rw [card_univ,Fintype.card_fin] at hg
  exact hg.trans (mul_le_mul_of_nonneg_left
    (dneg_anti hL (mul_le_mul_of_nonneg_left (sub_le_self _ (hm 0)) (by positivity)))
    (by positivity))

theorem g5_of_pair_pin (D : Diagram (Fin (k+1)) Λ) (hD : D.Pos) (ℓ₀ : Λ)
    (r : Fin (k+1)) (hπ : D.π = step r) (piv : Λ → J)
    {L γ δ C P Q Z : ℝ} (hL : 0 ≤ L) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hδ : 0 < δ) (hδγ : 4 * δ ≤ γ)
    (hC : 2 ≤ C) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hZ : 0 ≤ Z)
    (m t s o : Fin (k+1) → ℝ) (hm : ∀ i, 0 ≤ m i)
    (ht : ∀ i < r, 0 ≤ t i)
    (hfwd : ∀ i < r, D.FwdBd i (C * dneg L (γ * m i)))
    (hbwd : ∀ i < r, ∀ y, outTest D i y ≤ C * dneg L (γ * t i))
    (hA1 : ∀ i < r, D.π i = r → ∀ x y, D.A i x y ≤ 1)
    (S : Λ → Finset J)
    (hS : ∀ i < r, D.π i = r → ∀ x y, 0 < D.μ i x → 0 < D.μ r y →
      0 < D.A i x y → piv y ∈ S x)
    (hcard : ∀ i < r, D.π i = r → ∀ x, ((S x).card : ℝ) * dneg L (t i) ≤ C)
    (hs : ∀ i ∈ cycle r, 0 ≤ s i) (ho : ∀ i ∈ cycle r, 0 ≤ o i)
    (hjoint : ∀ i ∈ cycle r, m i ≤ s i + o i)
    (hf : ∀ i ∈ cycle r, D.FwdBd i (C * dneg L (γ * s i)))
    (hb : ∀ i ∈ cycle r, ∀ x, outTest D i x ≤ C * dneg L (γ * o (D.π i)))
    (hA : ∀ i ∈ cycle r, ∀ x y, D.A i x y ≤ C)
    (hpiv : ∀ i, ∀ j, ∑ x ∈ univ.filter (fun x => piv x = j), D.μ i x ≤ C)
    (F : Λ → ℝ) (hF : Retained D r F)
    (htot : ∑ x, D.μ r x * F x ≤ P * Z)
    (hpair : ∑ j, (∑ x ∈ univ.filter (fun x => piv x = j), D.μ r x * F x)^2 ≤
      Q * dneg L (2 * δ * m r) * Z) :
    ∑ ℓ, D.μ 0 ℓ * ((D.pin 0 ℓ).massOn ℓ₀ univ) ^ 2 ≤
      ((C^5)^(k+1))^2 * (P+Q) * dneg L (γ * δ / 2 * ((∑ i, m i) - m 0)) * Z := by
  have hC1 : 1 ≤ C := by linarith
  have hC0 : 0 ≤ C := zero_le_one.trans hC1
  have hpin := g6_pin D hD ℓ₀ r hπ hL hγ.le hC1 m s o hs ho hjoint hf hb hA F hF
  obtain ⟨hL1,hG7⟩ := g7_of_pair D hD ℓ₀ r piv hL hδ.le hδγ (pow_nonneg hC0 (k+2))
    hP hQ hC0 hZ m hm F hpin (hpiv r) htot hpair
  refine le_trans ?_ (cycle_constant k hC hP hQ hZ (dneg_pos _ _).le)
  refine le_trans (g5_spine_pin (Cpc := C^(k+2)*P) (Csf := C^(k+2)) (Cq7 := (C^(k+2))^2*(Q+C*P)) hγ hγ1 hδ (by linarith) hL hC1 hC1 (by positivity) (by positivity)
    (by positivity) hZ D hD ℓ₀ r hπ piv m t hm ht hfwd hbwd hL1 (fun x => (hpin x).2)
    hG7 hA1 S hS hcard) (le_mul_of_one_le_left ?_ (le_max_left ..))
  exact mul_nonneg (by positivity) (dneg_pos _ _).le

theorem g5_fore_pin {γ L Cf Cb Z : ℝ} (hCf : 0 ≤ Cf) (hCb : 0 ≤ Cb)
    (D : Diagram (Fin (k+1)) Λ) (hD : D.Pos) (ℓ₀ : Λ)
    (hπ : D.π = step (Fin.last k)) (m : Fin k → ℝ)
    (hfwd : ∀ i : Fin k, D.FwdBd i.castSucc (Cf * dneg L (γ * m i)))
    (hbwd : ∀ i : Fin k, ∀ y, ∑ ℓ, D.A i.castSucc y ℓ * D.μ i.succ ℓ ≤ Cb)
    (hfore : ∑ ℓ, D.μ (Fin.last k) ℓ * (D.A (Fin.last k) ℓ ℓ) ^ 2 ≤ Z) :
    ∑ ℓ, D.μ 0 ℓ * ((D.pin 0 ℓ).massOn ℓ₀ univ) ^ 2 ≤
      (Cf * Cb) ^ k * dneg L (γ * ∑ i, m i) * Z := by
  let T := fun i : Fin (k+1) => univ.filter (fun j => i ≤ j)
  let F := fun i : Fin (k+1) => ∑ x, D.μ i x * ((D.pin i x).massOn ℓ₀ (T i)) ^ 2
  have hT (i) : D.Closed (T i) := by
    intro j hj
    have hh := (mem_filter.mp hj).2
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [hπ]
    unfold step
    split <;> simp only [Fin.le_def,Fin.val_last] <;> omega
  have h0 : T 0 = univ := by ext i; simp [T]
  have hlast : T (Fin.last k) = {Fin.last k} := by
    ext i
    simp only [T,mem_filter,mem_univ,true_and,mem_singleton]
    exact ⟨fun h => le_antisymm (Fin.le_last _) h,fun h => h.ge⟩
  have hπlast : D.π (Fin.last k) = Fin.last k := by simp [hπ,step]
  have hend : F (Fin.last k) ≤ Z := by
    simpa only [F,hlast,pin_massOn_loop D ℓ₀ hπlast] using hfore
  let a := fun i => (Cf * Cb) * dneg L (γ * m i)
  have ha (i) : 0 ≤ a i := mul_nonneg (mul_nonneg hCf hCb) (dneg_pos _ _).le
  have hh (i : Fin k) : F i.castSucc ≤ a i * F i.succ := by
    have hs : D.π i.castSucc = i.succ := by rw [hπ,step,dif_pos (show i.castSucc.val < k from i.isLt)]; rfl
    have he : insert i.castSucc (T i.succ) = T i.castSucc := by
      ext j
      simp only [T,mem_insert,mem_filter,mem_univ,true_and,Fin.le_def,Fin.ext_iff,Fin.val_succ,Fin.val_castSucc]
      omega
    have ha' : i.castSucc ∉ T i.succ := by
      intro hi
      have h : i.val+1 ≤ i.val := (mem_filter.mp hi).2
      omega
    have hb : D.π i.castSucc ∈ T i.succ := by rw [hs]; exact mem_filter.mpr ⟨mem_univ _,le_rfl⟩
    have h := g5_step D hD ℓ₀ (hT i.succ) ha' hb (hfwd i)
      (b := Cb) (by rw [hs]; exact hbwd i)
    rw [he,hs,mul_right_comm Cf] at h
    exact h
  have hbound := (along_chain F a ha hh).trans
    (mul_le_mul_of_nonneg_left hend (prod_nonneg fun i _ => ha i))
  have hprod : (∏ i, a i) = (Cf * Cb) ^ k * dneg L (γ * ∑ i, m i) := by
    unfold a
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,prod_dneg,← mul_sum]
  rw [hprod] at hbound
  simpa only [F,h0] using hbound

end CritFPTAS.CA1V2J.P16.P16K3.ArrowForest
end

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

open ArrowForest SCGen
local notation "δ₀" => (c1G7 gammaT)
variable {k : ℕ} [DecidableEq Λ]
variable {J : Diagram (Fin (k+1)) Λ} {b₀ : Fin (k+1)}
  {M R T O : Fin (k+1) → ℕ}
open private retain_edge from CritFPTAS.CA1V2_P16K3_TimeBridge

theorem g5_ring_pin (hd : 2 ≤ d) (hw : (x.P.bareRun w).isSome)
    (hJ : J.Pos) (ℓ₀ : Λ) (hπ : J.π = ArrowForest.step b₀) (M R T O : Fin (k+1) → ℕ)
    (ha : ∀ i, Arc x w D K (R i) (T i) p p (J.μ i) (J.μ (J.π i)) (J.A i))
    (hr : ∀ i, R i ≤ M i) (ht : ∀ i, T i ≤ M (J.π i))
    (hp : ∀ i < b₀, R i = M i)
    (ho : ∀ i, b₀ ≤ i → O (J.π i) ≤ T i)
    (hm : ∀ i, b₀ ≤ i → M i ≤ R i + O i)
    (hl : b₀ = Fin.last k → R b₀ = M b₀) :
    ∑ z, J.μ 0 z * ((J.pin 0 z).massOn ℓ₀ univ)^2 ≤
      ((K₀^5)^(k+1))^2 * (g3first d D K * (1+2*(∑ i, (M i:ℝ)))^4 + g3second hd D K) *
      H₀ (gammaT * δ₀ / 2 * ((∑ i, (M i:ℝ)) - (M 0:ℝ))) * Z₀ := by
  obtain ⟨F,hF,htot,hpair⟩ := retain_edge hd hw hJ hπ ha hr ht ho hm hl
  let b₁ : Fin (k+1) := ⟨b₀.val - 1,by omega⟩
  obtain ⟨S,hS,hcard⟩ := (ha b₁).support hd hw
  have pred (i) (hi : i < b₀) (he : J.π i = b₀) : i = b₁ := by
    rw [hπ,ArrowForest.step,dif_pos (show i.val < k by omega)] at he
    apply Fin.ext
    have hix := congrArg Fin.val he
    change i.val + 1 = b₀.val at hix
    change i.val = b₀.val - 1
    omega
  have hγ := gammaG1_pos_le (show 1 ≤ CmT by decide)
  have hδ : 0 < δ₀ := by unfold c1G7; exact div_pos (pow_pos gammaT_pos _) (by norm_num)
  have hδγ : 4 * δ₀ ≤ gammaT := by norm_num [c1G7,gammaT,CmT]
  have hC := g4_ge d D K
  have hc : 0 ≤ K₀ := le_trans (by norm_num) hC
  refine g5_of_pair_pin J hJ ℓ₀ b₀ hπ p (log_pos_of_two_le hd).le gammaT_pos hγ.2 hδ hδγ hC
    (mul_nonneg (g3first_nn _ _ _) (by positivity))
    (g3second_nn hd D K) (graphZ_nn hd x w)
    (fun i => (M i:ℝ)) (fun i => (T i:ℝ))
    (fun i => (R i:ℝ)) (fun i => (O i:ℝ))
    (fun _ => Nat.cast_nonneg _) (fun _ _ => Nat.cast_nonneg _) ?_ ?_ ?_ S ?_ ?_
    (fun _ _ => Nat.cast_nonneg _) (fun _ _ => Nat.cast_nonneg _) ?_ ?_ ?_ ?_ ?_ F hF htot hpair
  · intro i hi
    rw [← hp i hi]
    exact (ha i).fwd hd hw (hJ.2 _)
  · intro i _
    exact (ha i).bwd hd hw (hJ.2 _)
  · intro i _ _
    exact (ha i).le_one
  · intro i hi he y z h₁ h₂ h₃
    rw [pred i hi he] at h₁ h₃ he
    exact hS y z h₁ (by rw [he]; exact h₂) h₃
  · intro i hi he y
    rw [pred i hi he]
    exact hcard y
  · intro i hi
    exact_mod_cast hm i (mem_filter.mp hi).2
  · intro i _
    exact (ha i).fwd hd hw (hJ.2 _)
  · intro i hi y
    refine ((ha i).bwd hd hw (hJ.2 _) y).trans (mul_le_mul_of_nonneg_left
      (dneg_anti (log_pos_of_two_le hd).le ?_) hc)
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (ho i (mem_filter.mp hi).2)) gammaT_pos.le
  · intro i _ y z
    exact ((ha i).le_one y z).trans (le_trans (by norm_num) hC)
  · intro i
    exact (ha i).piv hd

theorem g5_forecast_pin (hd : 2 ≤ d) (hw : (x.P.bareRun w).isSome)
    (hJ : J.Pos) (ℓ₀ : Λ) (hπ : J.π = ArrowForest.step (Fin.last k)) (M T : Fin (k+1) → ℕ)
    (ha : ∀ i, i < Fin.last k →
      Arc x w D K (M i) (T i) p p (J.μ i) (J.μ (J.π i)) (J.A i))
    (hm : M (Fin.last k) = 0)
    {Z : ℝ} (hfore : ∑ z, J.μ (Fin.last k) z * (J.A (Fin.last k) z z)^2 ≤ Z) :
    ∑ z, J.μ 0 z * ((J.pin 0 z).massOn ℓ₀ univ)^2 ≤
      (K₀ * K₀)^k * H₀ (gammaT * ∑ i, (M i:ℝ)) * Z := by
  have hC : 1 ≤ K₀ := le_trans (by norm_num) (g4_ge d D K)
  have hc := zero_le_one.trans hC
  rw [Fin.sum_univ_castSucc,hm,Nat.cast_zero,add_zero]
  refine g5_fore_pin hc hc J hJ ℓ₀ hπ (fun i => (M i.castSucc:ℝ))
    ?_ ?_ hfore
  · intro i
    exact (ha _ (Fin.castSucc_lt_last i)).fwd hd hw (hJ.2 _)
  · intro i y
    have hu := (ha _ (Fin.castSucc_lt_last i)).bwd hd hw (hJ.2 _) y
    rw [show J.π i.castSucc = i.succ by
      rw [hπ,ArrowForest.step,dif_pos (show i.castSucc.val < k from i.isLt)]; rfl] at hu
    exact hu.trans (mul_le_of_le_one_right hc (dneg_le_one (log_pos_of_two_le hd).le
      (mul_nonneg gammaT_pos.le (Nat.cast_nonneg _))))

end CritFPTAS.CA1V2J.P16.P16K3.TimeGeo
end

noncomputable section
namespace CritFPTAS.CA1V2J.D0.Time
open ConcreteCA1.L SCGeom
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
variable {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)

local notation "β₀" => (D0.beta hd ε)
local notation "γ₀" => (gammaT)
local notation "δ₀" => (c1G7 gammaT)
local notation "L₀" => (Real.log d)
set_option quotPrecheck false in
local notation "D₀" => ((D0.layout hd ε).Dc + 1)
local notation "K₀" => (extPrice d)
local notation "C₀" => (g4 d D₀ K₀)
local notation "P₀" => (g3first d D₀ K₀)
local notation "Q₀" => (g3second hd D₀ K₀)
local notation "F₀" => (foreSq hd ε h)
local notation "A₀" => (geomPrice hd ε h)

theorem pair_bound_pin (k : ℕ) {U m Z E : ℝ} (hm : 0 ≤ m) (hmU : m ≤ U)
    (hZ : 0 ≤ Z) (hZE : Z ≤ 2 * E) :
    ((C₀^5)^(k+1))^2 * (P₀ * (1 + 2*U)^4 + Q₀) * dneg L₀ (γ₀ * δ₀ / 2 * (U-m)) * Z ≤
      (A₀^(k+1) * (1 + 2*m)^2)^2 * Real.exp (-(95 * β₀) * (U-m))^2 * E := by
  have hP := g3first_nn d D₀ K₀
  have hQ := g3second_nn hd D₀ K₀
  have hU := hm.trans hmU
  have hΔ := sub_nonneg.mpr hmU
  have h₁ : 1 ≤ 1 + 2*m := by linarith
  have hpoly : P₀ * (1 + 2*U)^4 + Q₀ ≤
      (1 + 2*m)^4 * (P₀ * (1 + 2*(U-m))^4 + Q₀) := by
    rw [mul_add]
    refine add_le_add ?_ (le_mul_of_one_le_left hQ (one_le_pow₀ h₁))
    rw [mul_left_comm,← mul_pow]
    apply mul_le_mul_of_nonneg_left _ hP
    exact pow_le_pow_left₀ (by positivity) (by nlinarith [mul_nonneg hm hΔ]) _
  have hz := (dneg_pos L₀ (γ₀ * δ₀ / 2 * (U-m))).le
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpoly (sq_nonneg _)) hz) hZ).trans ?_
  have hb := pair_bound hd ε h k hΔ hZ hZE
  convert mul_le_mul_of_nonneg_left hb (pow_nonneg (zero_le_one.trans h₁) 4) using 1 <;> ring

theorem fore_bound_pin (k : ℕ) {U m E : ℝ} (hm : 0 ≤ m) (hmU : m ≤ U) (hE : 0 ≤ E) :
    (C₀ * C₀)^k * dneg L₀ (γ₀ * U) * (F₀ * E) ≤
      (A₀^(k+1) * (1 + 2*m)^2)^2 * Real.exp (-(95 * β₀) * (U-m))^2 * E := by
  have hC : 1 ≤ C₀ := by linarith only [g4_ge d D₀ K₀]
  have hC₀ := zero_le_one.trans hC
  have hf := foreSq_nn hd ε h
  have ha := geomPrice_pos hd ε h
  have hz := dneg_pos L₀ (γ₀ * U)
  apply le_trans (le_mul_of_one_le_left (by positivity) hC)
  refine (fore_bound hd ε h k (hm.trans hmU) hE).trans ?_
  have hβ := D0.beta_pos hd h
  have h₁ : 1 ≤ 1 + 2*m := by linarith
  have h₂ : A₀^(k+1) ≤ A₀^(k+1) * (1+2*m)^2 :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ h₁)
  have h₃ : -(95 * β₀) * U ≤ -(95 * β₀) * (U-m) := by nlinarith
  exact mul_le_mul_of_nonneg_right (mul_le_mul
    (pow_le_pow_left₀ (by positivity) h₂ _)
    (pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr h₃) _)
    (sq_nonneg _) (sq_nonneg _)) hE

end CritFPTAS.CA1V2J.D0.Time
end

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.TimeGeo
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 P16K P16K2Skeptic.DartCX
open SCGen D0.Time
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

variable {d k : ℕ} {x : Instc d} {w : Word d x.t} {Λ : Type}
  [Fintype Λ] [DecidableEq Λ] {p : Λ → Fin x.t}
  {J : Diagram (Fin (k+1)) Λ} {b₀ : Fin (k+1)}
  (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)
set_option quotPrecheck false in
local notation "D₀" => ((D0.layout hd ε).Dc + 1)
local notation "K₀" => (extPrice d)
local notation "N₀" => (Fin.last k)

/-- The first label can include the entire selected arm. The first
length contributes a quadratic factor, with exponential decay retained
on all remaining lengths. -/
theorem g5_roles_sq (hw : (x.P.bareRun w).isSome) {E : ℝ} (hZE : graphZ x w ≤ 2 * E)
    (hJ : J.Pos) (ℓ₀ : Λ) (hπ : J.π = ArrowForest.step b₀)
    (M R T O : Fin (k+1) → ℕ)
    (hc :
      (b₀ = N₀ ∧ M N₀ = 0 ∧
        (∀ i, i < N₀ →
          Arc x w D₀ K₀ (M i) (T i) p p (J.μ i) (J.μ (J.π i)) (J.A i)) ∧
        ∑ z, J.μ N₀ z * (J.A N₀ z z)^2 ≤ foreSq hd ε h * E) ∨
      ((∀ i, Arc x w D₀ K₀ (R i) (T i) p p (J.μ i) (J.μ (J.π i)) (J.A i)) ∧
        (∀ i, R i ≤ M i) ∧ (∀ i, T i ≤ M (J.π i)) ∧
        (∀ i < b₀, R i = M i) ∧ (∀ i, b₀ ≤ i → O (J.π i) ≤ T i) ∧
        (∀ i, b₀ ≤ i → M i ≤ R i + O i) ∧ (b₀ = N₀ → R b₀ = M b₀))) :
    ∑ z, J.μ 0 z * ((J.pin 0 z).massOn ℓ₀ univ)^2 ≤
      (geomPrice hd ε h ^ (k+1) * (1+2*(M 0:ℝ))^2 *
        Real.exp (-(95 * D0.beta hd ε) * ((∑ i, (M i:ℝ)) - (M 0:ℝ))))^2 * E := by
  have hm : (M 0:ℝ) ≤ ∑ i, (M i:ℝ) :=
    single_le_sum (fun i _ => Nat.cast_nonneg (M i)) (mem_univ _)
  have hZ := graphZ_nn hd x w
  rw [mul_pow (_ * _ : ℝ)]
  rcases hc with ⟨rfl,h0,ha,hfore⟩ | ⟨ha,hr,ht,hp,ho,hs,hl⟩
  · exact (g5_forecast_pin hd hw hJ ℓ₀ hπ M T ha h0 hfore).trans
      (fore_bound_pin hd ε h k (Nat.cast_nonneg _) hm (by linarith only [hZ,hZE]))
  · exact (g5_ring_pin hd hw hJ ℓ₀ hπ M R T O ha hr ht hp ho hs hl).trans
      (pair_bound_pin hd ε h k (Nat.cast_nonneg _) hm hZ hZE)

end CritFPTAS.CA1V2J.P16.P16K3.TimeGeo
end
