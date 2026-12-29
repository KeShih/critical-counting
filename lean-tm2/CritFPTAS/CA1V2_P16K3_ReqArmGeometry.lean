import CritFPTAS.CA1V2_P16K3_ReqRoleMeasured
import CritFPTAS.CA1V2_P16K3_ReqPinned
import CritFPTAS.CA1V2_P16K3_ReqConstants

/-! Pinning a complete scalar row keeps its label measure for the second
moment. The other rows contribute only their measured vertex factors on
realized vectors. Thus the estimate is uniform over the finite pool. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRole.Fibre
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 P16K
open SCGen D0.Time ArrowForest ReqLand P16K2Skeptic.DartCX
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 4096

variable {d m k : ℕ} {x : Instc d} {w : Word d x.t}
    {C : Fin (k+1) → Mode.Coupon} {r : Fin (k+1)} {need : Prop}
    {u : Fin (k+1) → Atom d x.t} {q : Fin (k+1) → D4.Inc d}
    {U : Finset (D4.Inc d)} {piv : ↥U → Fin x.t}
    {μ : Fin (k+1) → ↥U → ℝ} {V : D4.Inc d → ℝ}
local notation "M₀" => (fun i => Mode.m (Mode.Coupon.M (C i)))
local notation "R₀" => (fun i => Mode.sendLen (Mode.Coupon.M (C i)))
local notation "O₀" => (fun i => Mode.outLen (Mode.Coupon.M (C i)))
local notation "T₀" => (fun i => Socket.depth (port C r i))
local notation "N₀" => (Fin.last k)
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (hw : (x.P.bareRun w).isSome)
local notation "L₀" => (plan hd Q ε h)
local notation "J₀" => (diagram L₀ x w C r μ V)
local notation "β₀" => (D0.beta hd ε)
local notation "K₀" => (geomPrice hd ε h)
include hw

theorem diagram_g5_pin
    (hm : ∀ i, (C i).M.Menu (plan hd Q ε h) x w piv Subtype.val (μ i))
    (hv : ∀ z, 0 ≤ V z)
    {E : ℝ} (hZE : graphZ x w ≤ 2 * E)
    (hf : (C (Fin.last k)).M.ch = .fore →
      ∑ z : ↥U, μ (Fin.last k) z * (V z.val)^2 ≤ foreSq hd ε h * E)
    (hs : Sample L₀ x w C r need u q) (ℓ₀ : ↥U) :
    ∑ z, (J₀).μ 0 z * (((J₀).pin 0 z).massOn ℓ₀ univ)^2 ≤
      (K₀ ^ (k+1) * (1+2*(M₀ 0:ℝ))^2 *
        Real.exp (-(95 * β₀) * ((∑ i, (M₀ i:ℝ)) - (M₀ 0:ℝ))))^2 * E := by
  have hJ : (J₀).Pos :=
    diagram_pos (L := L₀) (x := x) (w := w) (C := C)
      (piv := piv) (μ := μ) (V := V) (r := r) hm hv
  refine TimeGeo.g5_roles_sq (J := J₀) (x := x) (w := w)
    hd ε h hw hZE (p := piv) hJ ℓ₀
    (b₀ := r) rfl M₀ R₀ T₀ O₀ ?_
  rcases hs.tail with ⟨hr',hfore⟩ | hr
  · subst r
    obtain ⟨h0,ha,_,_⟩ := Sample.fore (piv := piv) (μ := μ) hd hw hs hm hfore V
    refine Or.inl ⟨rfl,h0,ha,?_⟩
    have hc := (hs.shape N₀).ch.symm.trans hfore
    simpa only [diagram,kernel,hc,if_true] using hf hc
  · obtain ⟨ha,hR,hT,hs',ho,hl,hb,_⟩ := Sample.ring (V := V) (piv := piv) (μ := μ) hd hw hs hm hr
    exact Or.inr ⟨ha,hR,hT,hs',ho,hl,hb⟩

end CritFPTAS.CA1V2J.P16.P16K3.ReqRole.Fibre
end
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRole.Fibre
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 P16K
open SCGen D0.Time ArrowForest ReqLand P16K2Skeptic.DartCX altAgy altAgy.W2
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

variable {d m k : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t)
    (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
    (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    {U : Finset (D4.Inc d)} (hU : ∀ q ∈ U, q.1.pos < x.t) (hfix : ∀ q ∈ U, core q = q)
    {C : Fin (k+1) → Mode.Coupon} {r : Fin (k+1)} {need : Prop}
local notation "L₀" => (plan hd Q ε h)
local notation "M₀" => (fun i => Mode.m (Mode.Coupon.M (C i)))
local notation "β₀" => (D0.beta hd ε)
local notation "K₀" => (geomPrice hd ε h)
local notation "u₀" => (Stop.jointUnits hd Q ε h p x (shifted_mark hd) (shifted_slope hd))
local notation "E₀" => (scoreEOf hd Q ε h p x u₀ w η a)
local notation "E₁" => (reqScale hd ε h * E₀)
local notation "V₀" => (ReqFine.vtx hd Q ε h p x w η)
local notation "ρ₀" => (ReqFine.μ hd ε h)

def rootKey (z : ↥U) : ℕ × List ℕ := (z.val.1.pos, D4.mainLeg z.val.1)

def tailCost (ℓ : Fin (k+1) → ↥U) : ℝ :=
  ∏ i ∈ univ.erase 0, ρ₀ (ℓ i).val * V₀ (ℓ i).val

def tailSum (A : Finset (Fin (k+1) → ↥U)) (z : ↥U) : ℝ :=
  ∑ ℓ ∈ A.filter (fun ℓ => ℓ 0 = z), tailCost hd Q ε h p x w η ℓ

def pinRate (β K : ℝ) (C : Fin (k+1) → Mode.Coupon) : ℝ :=
  K ^ (k+1) * Real.exp (-(95 * β) * ((∑ i, ((C i).M.m:ℝ)) - ((C 0).M.m:ℝ)))

def rootFee (d : ℕ) (B : ℝ) : ℝ := B * extPrice d

theorem tailCost_nn (ℓ : Fin (k+1) → ↥U) : 0 ≤ tailCost hd Q ε h p x w η ℓ :=
  prod_nonneg fun _ _ => mul_nonneg (ite_nonneg (ReqFore.μ_nn hd ε h _) (by positivity))
    (ReqFine.vtx_nn hd Q ε h p x w η _)

theorem tailSum_nn (A : Finset (Fin (k+1) → ↥U)) (z : ↥U) :
    0 ≤ tailSum hd Q ε h p x w η A z :=
  sum_nonneg fun _ _ => tailCost_nn hd Q ε h p x w η _

theorem pinRate_nn (β : ℝ) {K : ℝ} (hK : 0 ≤ K)
    (C : Fin (k+1) → Mode.Coupon) : 0 ≤ pinRate β K C :=
  mul_nonneg (pow_nonneg hK _) (Real.exp_pos _).le

theorem rootFee_nn (d : ℕ) {B : ℝ} (hb : 0 ≤ B) : 0 ≤ rootFee d B :=
  mul_nonneg hb (by unfold extPrice; positivity)

theorem extPrice_ge_one {d : ℕ} (hd : 2 ≤ d) : 1 ≤ extPrice d := by
  have h1 : 1 ≤ (d:ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have hp : 1 ≤ ((d:ℝ)+1)^3 := one_le_pow₀ (by linarith only [h1])
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (by norm_num : (1:ℝ) ≤ 32) h1) hp

variable (A : Finset (Fin (k+1) → ↥U))
local notation "T₀" => (A.image (fun ℓ => ℓ 0))
local notation "F₀" => (tailSum hd Q ε h p x w η A)

theorem root_sum {q : D4.Inc d} (B : ℝ) (hb : 0 ≤ B) :
    B * (∑ ℓ ∈ A.filter (fun ℓ => (ℓ 0).val = q), tailCost hd Q ε h p x w η ℓ) ≤
      ∑ z ∈ (T₀).filter (fun z => rootKey z = (q.1.pos,D4.mainLeg q.1)), B * F₀ z := by
  by_cases hx : ∃ z ∈ T₀, z.val = q
  · obtain ⟨z,hz,rfl⟩ := hx
    refine le_trans ?_ (single_le_sum
      (f := fun z => B * F₀ z)
      (fun z _ => mul_nonneg hb (tailSum_nn hd Q ε h p x w η A z))
      (mem_filter.mpr ⟨hz,rfl⟩))
    simp only [tailSum,Subtype.val_inj,le_refl]
  · have h0 : A.filter (fun ℓ => (ℓ 0).val = q) = ∅ :=
      filter_eq_empty_iff.mpr fun ℓ hℓ he => hx ⟨_,mem_image_of_mem _ hℓ,he⟩
    rw [h0,sum_empty,mul_zero]
    exact sum_nonneg fun z _ => mul_nonneg hb (tailSum_nn hd Q ε h p x w η A z)

theorem tail_cost_pin {μ : Fin (k+1) → ↥U → ℝ} {ℓ : Fin (k+1) → ↥U}
    {u : Fin (k+1) → Atom d x.t}
    (hs : Sample L₀ x w C r need u (fun i => (ℓ i).val))
    (hn : (C 0).M.ch ≠ .fore)
    (he : ∀ i, 0 ≤ μ i (ℓ i) ∧ ρ₀ (ℓ i).val = μ i (ℓ i))
    {z : ↥U} (hz : ℓ 0 = z) :
    tailCost hd Q ε h p x w η ℓ = cost ((diagram L₀ x w C r μ V₀).pin 0 z) ℓ := by
  subst z
  have hnf : (ℓ 0).val.1.ch ≠ .fore := fun hf => hn ((hs.shape 0).ch.symm.trans hf)
  have h0 : 0 < μ 0 (ℓ 0) := by
    rw [← (he 0).2,ReqFine.μ,if_neg hnf]
    have hp : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
    positivity
  let J := diagram L₀ x w C r μ V₀
  apply mul_left_cancel₀ h0.ne'
  change μ 0 (ℓ 0) * _ = J.μ 0 (ℓ 0) * cost (J.pin 0 (ℓ 0)) ℓ
  rw [cost_pin,if_pos rfl]
  have hc : μ 0 (ℓ 0) * tailCost hd Q ε h p x w η ℓ =
      ∏ i, μ i (ℓ i) * V₀ (ℓ i).val := by
    rw [← mul_prod_erase _ _ (mem_univ (0:Fin (k+1)))]
    have hv : V₀ (ℓ 0).val = 1 := if_neg hnf
    rw [hv,mul_one]
    unfold tailCost
    exact congrArg (μ 0 (ℓ 0) * ·) (prod_congr rfl fun i _ => by rw [(he i).2])
  rw [hc]
  by_cases hp : ∀ i, 0 < μ i (ℓ i)
  · refine prod_congr rfl fun i _ => ?_
    change μ i (ℓ i) * V₀ (ℓ i).val =
      μ i (ℓ i) * kernel L₀ x w C r μ V₀ i (ℓ i) (ℓ (ArrowForest.step r i))
    unfold kernel
    split
    · rfl
    · rename_i hni
      have hnf' : (ℓ i).val.1.ch ≠ .fore := fun hf => hni ((hs.shape i).ch.symm.trans hf)
      rw [ReqFine.vtx,if_neg hnf', Mode.contact_one (hp i) (hp _) (hs.route i hni)]
  · obtain ⟨i,hi⟩ := not_forall.mp hp
    have heq := (he i).1.antisymm (not_lt.mp hi)
    unfold cost
    rw [prod_eq_zero (mem_univ i) (by rw [← heq,zero_mul]),
      prod_eq_zero (mem_univ i) (by change μ i (ℓ i) * _ = 0; rw [← heq,zero_mul])]

theorem root_cap {μ : ↥U → ℝ} {pv : ↥U → Fin x.t} {M : Mode}
    (hw : (x.P.bareRun w).isSome) (hm : M.Menu L₀ x w pv Subtype.val μ)
    (hn : M.ch ≠ .fore) (hc : M.ch ≠ .mat)
    (he : ∀ z ∈ T₀, ρ₀ z.val = μ z ∧ Supported x w z.val ∧ M.Shape L₀ x w z.val)
    (B : ℝ) (hb : 0 ≤ B) :
    (∀ z ∈ T₀, (rootKey z).2.length - 1 = M.m) ∧
    (∀ t, ∑ _z ∈ (T₀).filter (fun z => rootKey z = t), B ≤ rootFee d B) ∧
    ∀ z ∈ T₀, ((d:ℝ)^M.m)⁻¹ * B ≤ rootFee d B * ρ₀ z.val := by
  have hlen (z : ↥U) (hz : z ∈ T₀) : (rootKey z).2.length - 1 = M.m := by
    obtain ⟨_,hu,hq⟩ := he z hz
    exact hq.main.trans (hq.single_length hu hc).symm
  have hmass (z : ↥U) (hz : z ∈ T₀) : ρ₀ z.val = ((d:ℝ)⁻¹)^M.m := by
    have hq := (he z hz).2.2
    rw [ReqFine.μ,if_neg (fun hf => hn (hq.ch.symm.trans hf)),hq.length]
  refine ⟨hlen,?_,?_⟩
  · intro t
    by_cases hx : ((T₀).filter (fun z => rootKey z = t)).Nonempty
    · obtain ⟨z,hzf⟩ := hx
      obtain ⟨hz,rfl⟩ := mem_filter.mp hzf
      have hq := (he z hz).2.2
      have hh := ((he z hz).2.1.main (fun hf => hn (hq.ch.symm.trans hf))).2.1
      rw [hq.main,← hq.single_length (he z hz).2.1 hc] at hh
      have hext := Mode.Menu.full_ext hd hw hm hn true (fun _ => rfl)
      have hsum := hext (MatJoint.arm x true z.val) M.m hh
      have hpos : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
      apply le_of_mul_le_mul_right _ (pow_pos (inv_pos.mpr hpos) M.m)
      rw [sum_mul,rootFee,mul_assoc,← mul_sum]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ hsum) hb
      calc
        _ = ∑ u ∈ (T₀).filter (fun u => rootKey u = rootKey z), μ u := by
          refine sum_congr rfl fun u hu => ?_
          have hu := (mem_filter.mp hu).1
          exact (hmass u hu).symm.trans (he u hu).1
        _ ≤ _ := by
          refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hm.nn _)
          intro u hu
          have hf := congrArg Prod.snd (mem_filter.mp hu).2
          change D4.mainLeg u.val.1 = D4.mainLeg z.val.1 at hf
          exact mem_filter.mpr ⟨mem_univ _,by
            change MatJoint.decode x (D4.mainLeg z.val.1) <+: MatJoint.decode x (D4.mainLeg u.val.1)
            rw [hf]⟩
    · rw [not_nonempty_iff_eq_empty.mp hx,sum_empty]
      exact rootFee_nn _ hb
  · intro z hz
    rw [hmass z hz,inv_pow,mul_comm]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hb
      (extPrice_ge_one hd)) (by positivity)

include ht hw hU hfix in
theorem scalar_pin (hs : ∀ ℓ ∈ A, ∃ u, Sample L₀ x w C r need u (fun i => (ℓ i).val))
    (hn : (C 0).M.ch ≠ .fore) (hc : (C 0).M.ch ≠ .mat)
    (B : ℝ) (hb : 0 ≤ B) {K : ℝ} (hK : K₀ * reqScale hd ε h ≤ K) (hE : 0 ≤ E₀) :
    (∀ z ∈ T₀, (rootKey z).2.length - 1 = M₀ 0) ∧
    (∀ t, ∑ _z ∈ (T₀).filter (fun z => rootKey z = t), B ≤ rootFee d B) ∧
    (∀ z ∈ T₀, ((d:ℝ)^(M₀ 0))⁻¹ * B ≤ rootFee d B * ρ₀ z.val) ∧
    ∑ z ∈ T₀, ρ₀ z.val * (F₀ z)^2 ≤
      (pinRate β₀ K C * (1 + 2 * (M₀ 0:ℝ))^2)^2 * E₀ := by
  obtain ⟨μ,hm,he,hf⟩ := measure_labels hd Q ε h p x w η a ht hw hU hfix A hs
  obtain ⟨hl,hc',hd'⟩ := root_cap hd Q ε h x w A hw (hm 0) hn hc
    (fun z hz => by
      obtain ⟨ℓ,hℓ,rfl⟩ := mem_image.mp hz
      obtain ⟨u,hu⟩ := hs ℓ hℓ
      exact ⟨(he ℓ hℓ 0).2,hu.live 0,hu.shape 0⟩) B hb
  refine ⟨hl,hc',hd',?_⟩
  have hz := graph_le_scaled hd Q ε h p x w η a hw
  let X : ℝ := (1 + 2 * (M₀ 0:ℝ))^2 *
    Real.exp (-(95 * β₀) * ((∑ i, (M₀ i:ℝ)) - (M₀ 0:ℝ)))
  have hp := D0.Req.scaled_site (X := X) (geomPrice_pos hd ε h).le (reqScale_ge hd ε h)
    hK (Nat.succ_ne_zero k) hE
  have hprice : (K ^ (k+1) * X)^2 * E₀ =
      (pinRate β₀ K C * (1 + 2 * (M₀ 0:ℝ))^2)^2 * E₀ := by
    unfold X pinRate
    ring
  rw [← hprice]
  refine le_trans ?_ hp
  unfold X
  rw [← mul_assoc (K₀ ^ (k+1))]
  by_cases hne : A.Nonempty
  · obtain ⟨ℓ₀,hℓ₀⟩ := hne
    obtain ⟨u₀',hu₀⟩ := hs ℓ₀ hℓ₀
    let J := diagram L₀ x w C r μ V₀
    have hJ : J.Pos := diagram_pos (r:=r) (piv := Mode.Pool.pivot x U hU) hm (ReqFine.vtx_nn hd Q ε h p x w η)
    have hs' := diagram_g5_pin (piv := Mode.Pool.pivot x U hU) (μ:=μ) hd Q ε h hw hm
      (ReqFine.vtx_nn hd Q ε h p x w η) hz hf hu₀ (ℓ₀ 0)
    refine le_trans ?_ hs'
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ T₀)
      (fun z _ _ => mul_nonneg (hJ.1 0 z) (sq_nonneg _)))
    refine sum_le_sum fun z hz => ?_
    have hle : F₀ z ≤ (J.pin 0 z).massOn (ℓ₀ 0) univ := by
      refine le_trans ?_ (labels_pin J hJ (ℓ₀ 0) (A.filter fun ℓ => ℓ 0 = z) z)
      refine sum_le_sum fun ℓ hℓ => ?_
      obtain ⟨hℓ,hh⟩ := mem_filter.mp hℓ
      obtain ⟨u,hu⟩ := hs ℓ hℓ
      exact (tail_cost_pin hd Q ε h p x w η hu hn (he ℓ hℓ) hh).le
    obtain ⟨ℓ,hℓ,rfl⟩ := mem_image.mp hz
    rw [(he ℓ hℓ 0).2]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (tailSum_nn hd Q ε h p x w η A _) hle 2) ((hm 0).nn _)
  · rw [not_nonempty_iff_eq_empty.mp hne,image_empty,sum_empty]
    exact mul_nonneg (sq_nonneg _) (by linarith only [hz,graphZ_nn hd x w])

end CritFPTAS.CA1V2J.P16.P16K3.ReqRole.Fibre
end
