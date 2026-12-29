import CritFPTAS.CA1V2_P16K3_ReqGlobalPrice

/-! Directional Z9 after collecting all occurrences displaying the
same full label in a common physical slot. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRead.Kernel
open Finset AH ReadoutAsm CA2 SC.Phi SC.Proj SCShort D8 P8 P16 P16K altAgy altNamed altAgyR2
open Probe2Layout Probe2Layout.PTree
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (ht : 1 ≤ x.t) (w : Word d x.t)
  (hw : (x.P.bareRun w).isSome) (η : D6.Sample (plan hd Q ε h) p x) (b : ℕ → ℝ)
local notation "L₀" => (plan hd Q ε h)
local notation "L₁" => (ShortLabel (d-1))
local notation "U₁" => (W2.CanonPart d x.t)
local notation "a₀" => (P7.ask x w hd)
local notation "L₂" => (ReqRich.label hd Q ε h p x)
local notation "V₁" => (menuPrice hd Q ε h x w)
local notation "E₀" => (edgePrice hd Q ε h p x w)
local notation "a₂" => (aZ2 hd ε)
local notation "c₈" => (cZ8 hd ε (CgZ4 hd ε))
local notation "K₁" => (qualified hd Q ε h p x w η)
local notation "R₁" => (actualLabel hd Q ε h p x w)

abbrev Atom (d : ℕ) := (ℕ × ℕ) × ShortLabel (d-1) × ℕ

def key (e : P7.Entry d) := (e.2.1.pos,e.2.1.slot.getD 0)

def atom (e : P7.Entry d) : Atom d := (key e,R₁ e,e.2.1.rho)

local notation "A₁" => (atom hd Q ε h p x w)

def atomWeight (a : Atom d) : ℝ :=
  Real.exp (c₈ * ((a.2.1.m0 : ℝ) + a.2.1.gDist) + a₂ / 2 * a.2.2)

def atomDiscount (a : Atom d) : ℝ :=
  Real.exp (-(c₈ * ((a.2.1.m0 : ℝ) + a.2.1.gDist) + a₂ / 2 * a.2.2)) *
    ((d:ℝ)^a.2.1.m0)⁻¹

def incidence (G : Finset U₁) (e : P7.Entry d) := ∑ u ∈ G, E₀ G e u

local notation "I₁" => (incidence hd Q ε h p x w)

theorem key_slot {e : P7.Entry d} (he : K₁ e) :
    e.2.1.slot = some (key e).2 ∧ (key e).2 < d := by
  obtain ⟨i,hi⟩ := Option.isSome_iff_exists.mp he.2.1.1
  unfold D6.index at hi
  obtain ⟨k,hk,hk'⟩ := Option.bind_eq_some_iff.mp hi
  rw [he.1] at hk'
  obtain ⟨i,_,hi⟩ := Option.bind_eq_some_iff.mp hk'
  obtain ⟨s,hs,_⟩ := Option.bind_eq_some_iff.mp hi
  have hl : k < d := by
    unfold D6.atFin at hs
    split at hs
    · assumption
    · contradiction
  simp [key,hk,hl]

theorem atom_price {G : Finset U₁} {e : P7.Entry d} (he : K₁ e) :
    inside hd ε x (a₀ e) (R₁ e) ∧ 0 ≤ I₁ G e ∧ I₁ G e ≤ V₁ G (a₀ e) (R₁ e) := by
  obtain ⟨ℓ,hl,hf⟩ := he.2.2
  rw [actualLabel,hl,Option.getD_some]
  exact ⟨hf,sum_nonneg fun u _ => edgePrice_nn ..,edge_menuPrice hd Q ε h p x w e G hl⟩

theorem key_eq {G : Finset U₁} {e e' : P7.Entry d}
    (he : K₁ e) (he' : K₁ e') (hk : key e = key e') :
    e.2.1.rho = e'.2.1.rho ∧ inside hd ε x (a₀ e') (R₁ e) ∧
      I₁ G e ≤ V₁ G (a₀ e') (R₁ e) := by
  have hp : e.2.1.pos = e'.2.1.pos := congrArg Prod.fst hk
  have hs : e.2.1.slot = e'.2.1.slot := by
    rw [(key_slot hd Q ε h p x w η he).1,(key_slot hd Q ε h p x w η he').1,hk]
  have hi := directional_index_eq hd x w e e' he.1 he'.1 hp hs
  obtain ⟨hf,_,hv⟩ := atom_price hd Q ε h p x w η (G := G) he
  obtain ⟨hi',hv'⟩ := directional_price hd Q ε h p x w η e e' he.2.1 he'.2.1
    he.1 he'.1 hp hs (R₁ e) G
  exact ⟨by rw [he.2.1.2.2.1,he'.2.1.2.2.1,hi],hi'.mp hf,hv.trans_eq hv'⟩

def palette (T : Finset (Atom d)) (k : ℕ × ℕ) :=
  (T.filter fun a => a.1 = k).image fun a => a.2.1

theorem atom_slots {T : Finset (Atom d)} {R : Atom d → P7.Entry d}
    (hT : ∀ a ∈ T, K₁ (R a) ∧ A₁ (R a) = a)
    {a : Atom d} (ha : a ∈ T) :
    key (R a) = a.1 ∧ R₁ (R a) = a.2.1 ∧ (R a).2.1.rho = a.2.2 := by
  rcases a with ⟨k,ℓ,r⟩
  simpa only [atom,Prod.mk.injEq] using (hT (k,ℓ,r) ha).2

theorem pick_menu {T : Finset (Atom d)} {R : Atom d → P7.Entry d}
    (hT : ∀ a ∈ T, K₁ (R a) ∧ A₁ (R a) = a)
    {k : ℕ × ℕ} {e : P7.Entry d} (he : K₁ e) (hk : key e = k)
    (G : Finset U₁) {a : Atom d} (ha : a ∈ T) (ha' : a.1 = k) :
    a.2.2 = e.2.1.rho ∧ inside hd ε x (a₀ e) a.2.1 ∧
      I₁ G (R a) ≤ V₁ G (a₀ e) a.2.1 := by
  obtain ⟨hs,hl,hρ⟩ := atom_slots hd Q ε h p x w η hT ha
  rw [← hl,← hρ]
  exact key_eq hd Q ε h p x w η (hT a ha).1 he (hs.trans (ha'.trans hk.symm))

theorem slot_row {T : Finset (Atom d)} {R : Atom d → P7.Entry d}
    (hT : ∀ a ∈ T, K₁ (R a) ∧ A₁ (R a) = a)
    {k : ℕ × ℕ} {e : P7.Entry d} (he : K₁ e) (hk : key e = k)
    (G : Finset U₁) (hG : ∀ u ∈ G, emission x u) :
    (∑ a ∈ T.filter (fun a => a.1 = k), atomWeight hd ε a *
      (I₁ G (R a) + (d:ℝ)^a.2.1.m0 * I₁ G (R a)^2)) ≤
      (1 + base hd ε h) * C_z4Row hd ε h * ∑ u ∈ G, fieldAt hd Q ε h p x ht w hw η k.1 u := by
  let S := T.filter fun a => a.1 = k
  let v := fun ℓ : L₁ => I₁ G (R (k,ℓ,e.2.1.rho))
  have hs (a : Atom d) (ha : a ∈ S) := pick_menu hd Q ε h p x w η hT he hk G
    (mem_filter.mp ha).1 (mem_filter.mp ha).2
  have hrep (a : Atom d) (ha : a ∈ S) : (k,a.2.1,e.2.1.rho) = a := by
    rw [← (hs a ha).1,← (mem_filter.mp ha).2]
  have hi : Set.InjOn (fun a => a.2.1) (S : Set (Atom d)) := by
    intro a ha b hb hab
    exact (hrep a ha).symm.trans ((congrArg (fun ℓ => (k,ℓ,e.2.1.rho)) hab).trans (hrep b hb))
  have hl : ∀ ℓ ∈ palette T k, inside hd ε x (a₀ e) ℓ := by
    intro ℓ hℓ
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hℓ
    exact (hs a ha).2.1
  have hv : ∀ ℓ ∈ palette T k, 0 ≤ v ℓ ∧ v ℓ ≤ V₁ G (a₀ e) ℓ := by
    intro ℓ hℓ
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hℓ
    unfold v
    rw [hrep a ha]
    exact ⟨sum_nonneg fun _ _ => edgePrice_nn ..,(hs a ha).2.2⟩
  have hr := global_row hd Q ε h p x ht w hw η e he.2.1 G hG _ hl v hv
  have hp : e.2.1.pos = k.1 := congrArg Prod.fst hk
  rw [tilt_zero hd ε e he.1,neg_zero,Real.exp_zero,one_mul,hp,moment,palette,sum_image hi] at hr
  refine le_trans (le_of_eq ?_) hr
  refine sum_congr rfl fun a ha => ?_
  unfold atomWeight v
  rw [hrep a ha,(hs a ha).1]

include ht hw in
theorem atom_z9 (hb : Fits hd Q ε h x w b) (G : Finset U₁) (hG : ∀ u ∈ G, emission x u)
    (T : Finset (Atom d)) (R : Atom d → P7.Entry d)
    (hT : ∀ a ∈ T, K₁ (R a) ∧ A₁ (R a) = a) :
    (∑ a ∈ T, atomWeight hd ε a *
      (I₁ G (R a) + (d:ℝ)^a.2.1.m0 * I₁ G (R a)^2)) ≤
      total hd ε h * d * G.card := by
  let K := T.image Prod.fst
  have hs (k : ℕ × ℕ) (hk : k ∈ K) : ∃ e, K₁ e ∧ key e = k := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hk
    exact ⟨R a,(hT a ha).1,(atom_slots hd Q ε h p x w η hT ha).1⟩
  have hsource : ∀ k ∈ K, k.1 ≤ x.t := by
    intro k hk
    obtain ⟨e,he,rfl⟩ := hs k hk
    exact he.2.1.2.2.2
  have hm (t : ℕ) (_ : t ≤ x.t) : (K.filter fun k => k.1 = t).card ≤ d := by
    have hsub : (K.filter fun k => k.1 = t) ⊆ (range d).image (fun s => (t,s)) := by
      intro k hk
      obtain ⟨hk,hf⟩ := mem_filter.mp hk
      obtain ⟨e,he,rfl⟩ := hs k hk
      exact mem_image.mpr ⟨(key e).2,mem_range.mpr (key_slot hd Q ε h p x w η he).2,
        by rw [← hf]⟩
    exact (card_le_card hsub).trans (card_image_le.trans (card_range d).le)
  have hnn := mul_nonneg (add_nonneg zero_le_one (base_nn hd ε h)) (C_z4Row_nonneg hd ε h)
  rw [← sum_fiberwise_of_maps_to (s := T) (t := K) (g := Prod.fst)
    (fun a ha => mem_image_of_mem _ ha)]
  refine le_trans (b := ∑ k ∈ K, (1 + base hd ε h) * C_z4Row hd ε h *
      ∑ u ∈ G, fieldAt hd Q ε h p x ht w hw η k.1 u) (sum_le_sum fun k hk => ?_) ?_
  · obtain ⟨e,he,hk⟩ := hs k hk
    exact slot_row hd Q ε h p x ht w hw η hT he hk G hG
  rw [← mul_sum,sum_comm]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun u hu => field_many hd Q ε h p x ht w hw η b hb
    u (hG u hu) K Prod.fst d hsource hm) hnn).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,total]
  ring

theorem atom_weighted_sq (T : Finset (Atom d)) (F v : Atom d → ℝ) :
    (∑ a ∈ T, F a * v a)^2 ≤
      (∑ a ∈ T, atomWeight hd ε a * (d:ℝ)^a.2.1.m0 * v a ^ 2) *
      (∑ a ∈ T, atomDiscount hd ε a * F a ^ 2) := by
  have hd' : 0 < d := lt_of_lt_of_le (by decide) hd
  let g (a : Atom d) := atomWeight hd ε a * (d:ℝ)^a.2.1.m0
  have hg (a : Atom d) : 0 < g a := mul_pos (Real.exp_pos _) (by positivity)
  have he (a : Atom d) : (g a)⁻¹ = atomDiscount hd ε a :=
    by unfold g; rw [mul_inv,atomWeight,atomDiscount,Real.exp_neg]
  simpa only [sum_singleton,he] using
    menu_cauchy ({()} : Finset Unit) (fun _ => T) (fun _ => F) (fun _ => v) (fun _ => g)
      (fun _ => hg)

variable {ι : Type*}

theorem largest_in_fibres {α : Type*} [DecidableEq α] (S : Finset ι) (s : S.Nonempty) (A : ι → α) (w : ι → ℝ) :
    ∃ r : α → ι, ∀ a ∈ S.image A,
      r a ∈ S ∧ A (r a) = a ∧ ∀ i ∈ S, A i = a → w i ≤ w (r a) := by
  obtain ⟨i₀,hi₀⟩ := s
  have he (a : α) : ∃ j ∈ S, a ∈ S.image A →
      A j = a ∧ ∀ i ∈ S, A i = a → w i ≤ w j := by
    by_cases ha : a ∈ S.image A
    · obtain ⟨i,hi,hA⟩ := mem_image.mp ha
      obtain ⟨j,hj,hh⟩ := exists_max_image (S.filter fun i => A i = a) w
        ⟨i,mem_filter.mpr ⟨hi,hA⟩⟩
      exact ⟨j,(mem_filter.mp hj).1,fun _ =>
        ⟨(mem_filter.mp hj).2,fun k hk h => hh k (mem_filter.mpr ⟨hk,h⟩)⟩⟩
    · exact ⟨i₀,hi₀,fun h => (ha h).elim⟩
  choose r hr hs using he
  exact ⟨r,fun a ha => ⟨hr a,hs a ha⟩⟩

include ht hw in
/-- The linear diagonal estimate. Each full label is charged at most once. -/
theorem grouped_linear (hb : Fits hd Q ε h x w b)
    (G : Finset U₁) (hG : ∀ u ∈ G, emission x u)
    (S : Finset ι) (E : ι → P7.Entry d) (hE : ∀ i ∈ S, K₁ (E i))
    (hinj : Set.InjOn (fun i => A₁ (E i)) (S : Set ι)) :
    (∑ i ∈ S, atomWeight hd ε (A₁ (E i)) * I₁ G (E i)) ≤
      total hd ε h * d * G.card := by
  rcases S.eq_empty_or_nonempty with rfl | hn
  · rw [sum_empty]
    exact mul_nonneg (mul_nonneg (total_nn ..) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  let A := fun i => A₁ (E i)
  obtain ⟨r,hr⟩ := largest_in_fibres S hn A (fun i => I₁ G (E i))
  have hz := atom_z9 hd Q ε h p x ht w hw η b hb G hG (S.image A) (fun a => E (r a))
    (fun a ha => ⟨hE _ (hr a ha).1,(hr a ha).2.1⟩)
  rw [sum_image hinj] at hz
  refine le_trans (sum_le_sum fun i hi => ?_) hz
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  refine le_trans ((hr (A i) (mem_image_of_mem A hi)).2.2 i hi rfl) ?_
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (sq_nonneg _))

include ht hw in
/-- Directional price bound after grouping by the complete short label,
position, slot and radius. Occurrences of a common atom can come from
different placements or different representations of that atom. -/
theorem grouped_sq (hb : Fits hd Q ε h x w b)
    (G : Finset U₁) (hG : ∀ u ∈ G, emission x u)
    (S : Finset ι) (E : ι → P7.Entry d) (hE : ∀ i ∈ S, K₁ (E i))
    (F : ι → ℝ) (hF : ∀ i ∈ S, 0 ≤ F i) :
    (∑ i ∈ S, F i * I₁ G (E i)) ^ 2 ≤
      total hd ε h * d * G.card * ∑ a ∈ S.image (fun i => A₁ (E i)),
        atomDiscount hd ε a * (∑ i ∈ S.filter (fun i => A₁ (E i) = a), F i)^2 := by
  rcases S.eq_empty_or_nonempty with rfl | hn
  · simp
  let A := fun i => A₁ (E i)
  let T := S.image A
  let V := fun i => I₁ G (E i)
  let f := fun a => ∑ i ∈ S.filter (fun i => A i = a), F i
  obtain ⟨r,hr⟩ := largest_in_fibres S hn A V
  have hz := atom_z9 hd Q ε h p x ht w hw η b hb G hG T (fun a => E (r a))
    (fun a ha => ⟨hE _ (hr a ha).1,(hr a ha).2.1⟩)
  have hsum : (∑ i ∈ S, F i * V i) ≤ ∑ a ∈ T, f a * V (r a) := by
    rw [← sum_fiberwise_of_maps_to (s := S) (t := T) (g := A) (fun i hi => mem_image_of_mem _ hi)]
    refine sum_le_sum fun a ha => ?_
    unfold f
    rw [sum_mul]
    refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hF i (mem_filter.mp hi).1)
    exact (hr a ha).2.2 i (mem_filter.mp hi).1 (mem_filter.mp hi).2
  have hnn (i) : 0 ≤ V i := sum_nonneg fun _ _ => edgePrice_nn ..
  refine ((pow_le_pow_left₀ (sum_nonneg fun i hi => mul_nonneg (hF i hi) (hnn i)) hsum 2).trans
    (atom_weighted_sq hd ε T f (fun a => V (r a)))).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun a _ =>
    mul_nonneg (mul_nonneg (Real.exp_pos _).le (by positivity)) (sq_nonneg _))
  refine le_trans (sum_le_sum fun a _ => ?_) hz
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hnn (r a))) (Real.exp_pos _).le

include ht hw in
/-- A uniform bound on the total coefficient of each atom gives
a linear bound without requiring an injective presentation. -/
theorem grouped_linear_of_sum (hb : Fits hd Q ε h x w b)
    (G : Finset U₁) (hG : ∀ u ∈ G, emission x u)
    (S : Finset ι) (E : ι → P7.Entry d) (hE : ∀ i ∈ S, K₁ (E i))
    (F : ι → ℝ) (hF : ∀ i ∈ S, 0 ≤ F i)
    {K : ℝ} (hK : 0 ≤ K)
    (hf : ∀ a ∈ S.image (fun i => A₁ (E i)),
      ∑ i ∈ S.filter (fun i => A₁ (E i) = a), F i ≤ K * atomWeight hd ε a) :
    (∑ i ∈ S, F i * I₁ G (E i)) ≤ K * (total hd ε h * d * G.card) := by
  rcases S.eq_empty_or_nonempty with rfl | hn
  · rw [sum_empty]
    exact mul_nonneg hK (mul_nonneg (mul_nonneg (total_nn ..) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  let A := fun i => A₁ (E i)
  let T := S.image A
  let V := fun i => I₁ G (E i)
  obtain ⟨r,hr⟩ := largest_in_fibres S hn A V
  have hi : Set.InjOn (fun a => A (r a)) (T : Set (Atom d)) := by
    intro a ha b hb hab
    exact (hr a ha).2.1.symm.trans (hab.trans (hr b hb).2.1)
  have hz := grouped_linear hd Q ε h p x ht w hw η b hb G hG T (fun a => E (r a))
    (fun a ha => hE _ (hr a ha).1) hi
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hz hK)
  rw [← sum_fiberwise_of_maps_to (s := S) (t := T) (g := A) (fun i h => mem_image_of_mem _ h),mul_sum]
  refine sum_le_sum fun a ha => ?_
  change _ ≤ K * (atomWeight hd ε (A (r a)) * V (r a))
  rw [(hr a ha).2.1,← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hf a ha) (show 0 ≤ V (r a) from
    sum_nonneg fun _ _ => edgePrice_nn ..))
  rw [sum_mul]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    ((hr a ha).2.2 i (mem_filter.mp hi).1 (mem_filter.mp hi).2) (hF i (mem_filter.mp hi).1)

end CritFPTAS.CA1V2J.P16.P16K3.ReqRead.Kernel
