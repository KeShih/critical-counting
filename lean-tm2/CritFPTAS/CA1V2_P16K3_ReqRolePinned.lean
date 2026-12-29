import CritFPTAS.CA1V2_P16K3_ReqRoleFibre
import CritFPTAS.CA1V2_P16K3_ReqRoleTree

/-! With one scalar root pinned, the root header is fixed while its wiring is not.
The complete vector of bare rows fixes the missing receiver and leaves a singleton
at coordinate zero.  The other coordinates can then be priced independently. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRole.Fibre
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2
open P16K2Skeptic.DartCX Function ArrowForest ReqLand Mode
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
variable {d m t k : ℕ}

private theorem omit_root_price (w : Atom d t → ℝ) (u : Fin (k+1) → Atom d t) :
    ∏ i ∈ univ.erase 0, w (u i) =
      ∏ i, if i = (0 : Fin (k+1)) then 1 else w (u i) := by
  rw [← mul_prod_erase _ _ (mem_univ (0 : Fin (k+1))), if_pos rfl,one_mul]
  exact prod_congr rfl fun i hi => (if_neg (mem_erase.mp hi).1).symm

theorem tail_fibre
    {N : Finset (Fin (k+1) → Atom d t)} {U : Finset (D4.Inc d)}
    (w : Atom d t → ℝ) (V : D4.Inc d → ℝ) (Z : Fin (k+1) → ℝ)
    (hU : ∀ u ∈ N, ∃ ℓ : Fin (k+1) → ↥U, Matches u ℓ)
    (hw : ∀ u ∈ N, ∀ i, 0 ≤ w (u i))
    (h0 : ∀ ℓ ∈ labels N U, (entries N ℓ 0).card = 1)
    (hcost : ∀ ℓ ∈ labels N U, ∀ i, i ≠ 0 →
      ∑ a ∈ entries N ℓ i, w a ≤ Z i * V (ℓ i).val) :
    ∑ u ∈ N, ∏ i ∈ univ.erase 0, w (u i) ≤ (∏ i ∈ univ.erase 0, Z i) *
      ∑ ℓ ∈ labels N U, ∏ i ∈ univ.erase 0, V (ℓ i).val := by
  rw [label_sum hU,mul_sum]
  refine sum_le_sum fun ℓ hℓ => ?_
  have hn (i) (a) (ha : a ∈ entries N ℓ i) : 0 ≤ w a := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    exact hw _ (mem_filter.mp hu).1 i
  simp_rw [omit_root_price]
  refine (independent_sum (bucket N ℓ) (fun i a => if i = 0 then 1 else w a)
    (fun i a ha => by split; exact zero_le_one; exact hn i a ha)).trans ?_
  change (∏ i, ∑ a ∈ entries N ℓ i, if i = 0 then (1:ℝ) else w a) ≤ _
  let L (i : Fin (k+1)) : ℝ := ∑ a ∈ entries N ℓ i, if i = 0 then (1:ℝ) else w a
  have hzero : L 0 = 1 := by
    simp [L,h0 _ hℓ]
  have hnz (i : Fin (k+1)) (hi : i ∈ univ.erase 0) :
      L i = ∑ a ∈ entries N ℓ i, w a := by
    exact sum_congr rfl fun _ _ => if_neg (mem_erase.mp hi).1
  change ∏ i, L i ≤ (∏ i ∈ univ.erase 0, Z i) * ∏ i ∈ univ.erase 0, V (ℓ i).val
  rw [← mul_prod_erase univ L (mem_univ (0 : Fin (k+1))), hzero, one_mul, ←prod_mul_distrib]
  refine prod_le_prod₀ ?_ ?_
  · intro i hi
    rw [hnz i hi]
    exact sum_nonneg (hn i)
  · intro i hi
    rw [hnz i hi]
    exact hcost ℓ hℓ i (mem_erase.mp hi).1

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (hx : OK (plan hd Q ε h).K ε p x) (hw : x.P.live w)
  {A : Finset (CanonComp d x.t)} (hA : ∀ γ ∈ A, ReqSelf.goodSelf hd Q ε h p x w η γ)
  {D : Finset (Atom d x.t)} {mark : Atom d x.t → Prop} {r : Fin (k+1)}
  {f : Atom d x.t → Part d x.t} {C : Fin (k+1) → Coupon}
  {N : Finset (Fin (k+1) → Atom d x.t)} {U : Finset (D4.Inc d)}
  (hN : N ⊆ ArrowForest.menu D mark (spine ((Cluster.blocks adj (A.image encode)).filter
      fun B => ¬ wall B) False) k r)
  (hr : ∀ u ∈ N, ∃ I, Recorded (plan hd Q ε h) x w (Function.update f (u 0) I) C r u)

include hx hw hA hN hr
theorem pinned_entry {ℓ : Fin (k+1) → ↥U} (i : Fin (k+1)) {a : Atom d x.t}
    (ha : a ∈ entries N ℓ i) :
    a.mark = (ℓ i).val.2.wd ∧ a.span = (C i).M.H ∧ a.row = some (full C r ℓ i) ∧
    core (full C r ℓ i) = (ℓ i).val ∧ (i ≠ 0 → recordedMode f a (full C r ℓ i) = (C i).M) := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
  obtain ⟨hu,hℓ⟩ := mem_filter.mp hu
  obtain ⟨I,hI⟩ := hr u hu
  have hs : u i ∈ entries {u} ℓ i :=
    mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_singleton_self _,hℓ⟩,rfl⟩
  obtain ⟨hm,hh,he,hq,hf⟩ := entry_fixed hd Q ε h p x w η hx hw hA
    (singleton_subset_iff.mpr (hN hu))
    (C := C) (f := Function.update f (u 0) I)
    (fun v hv => by rw [mem_singleton.mp hv]; exact hI) i hs
  refine ⟨hm,hh,he,hq,fun hi => ?_⟩
  have hinj : Injective u := (mem_filter.mp (hN hu)).2.1
  have hne : u i ≠ u 0 := fun e => hi (hinj e)
  simpa only [recordedMode,Function.update_of_ne hne] using hf

theorem pinned_sum
    {H : Header d x.t}
    (W : Atom d x.t → ℝ) (V : D4.Inc d → ℝ) (Z : Mode → ℝ)
    (hU : ∀ y ∈ D, ∀ q, y.row = some q → core q ∈ U)
    (hH : ∀ u ∈ N, (u 0).hdr = some H)
    (hn : ∀ y ∈ D, 0 ≤ W y)
    (hcost : ∀ (S : Finset (Atom d x.t)) (j : ℕ) (q : D4.Inc d) (M : Mode),
      S ⊆ D → (∀ y ∈ S, y.mark = j) → (∀ y ∈ S, y.row = some q) →
      (∀ y ∈ S, recordedMode f y q = M) → ∑ y ∈ S, W y ≤ Z M * V (core q)) :
    ∑ u ∈ N, ∏ i ∈ univ.erase 0, W (u i) ≤
      (∏ i ∈ univ.erase 0, Z (C i).M) *
      ∑ ℓ ∈ labels N U, ∏ i ∈ univ.erase 0, V (ℓ i).val := by
  have hu (u) (h : u ∈ N) := Fintype.mem_piFinset.mp (mem_filter.mp (hN h)).1
  refine tail_fibre W V (fun i => Z (C i).M) ?_ (fun u h i => hn _ (hu u h i)) ?_ ?_
  · intro u h
    obtain ⟨_,h'⟩ := hr u h
    exact recorded_label h' fun i => hU _ (hu u h i)
  · intro ℓ hℓ
    have hfix := fun a (ha : a ∈ entries N ℓ 0) =>
      pinned_entry hd Q ε h p x w η hx hw hA hN hr 0 ha
    have hinj := headers_inj (fun a (ha : a ∈ entries N ℓ 0) =>
      ⟨(hfix a ha).1,(hfix a ha).2.1,(hfix a ha).2.2.1⟩)
    have hz (a) (ha : a ∈ entries N ℓ 0) : a.hdr = some H := by
      obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
      exact hH u (mem_filter.mp hu).1
    obtain ⟨u,hm,h'⟩ := mem_labels.mp hℓ
    have hw : u 0 ∈ entries N ℓ 0 := mem_image.mpr ⟨u,mem_filter.mpr ⟨hm,h'⟩,rfl⟩
    refine card_eq_one.mpr ⟨u 0,subset_antisymm ?_ (singleton_subset_iff.mpr hw)⟩
    exact fun a ha => mem_singleton.mpr (hinj ha hw ((hz a ha).trans (hz _ hw).symm))
  · intro ℓ hℓ i hi
    have hfix := fun a (ha : a ∈ entries N ℓ i) =>
      pinned_entry hd Q ε h p x w η hx hw hA hN hr i ha
    obtain ⟨u,hm,h'⟩ := mem_labels.mp hℓ
    have hw : u i ∈ entries N ℓ i := mem_image.mpr ⟨u,mem_filter.mpr ⟨hm,h'⟩,rfl⟩
    have hsub : entries N ℓ i ⊆ D := by
      intro a ha
      obtain ⟨u,hu',rfl⟩ := mem_image.mp ha
      exact hu u (mem_filter.mp hu').1 i
    have hq := hcost _ (ℓ i).val.2.wd (full C r ℓ i) (C i).M hsub
      (fun a ha => (hfix a ha).1) (fun a ha => (hfix a ha).2.2.1)
      (fun a ha => (hfix a ha).2.2.2.2 hi)
    rw [(hfix _ hw).2.2.2.1] at hq
    exact hq

theorem pinned_sub
    {H : Header d x.t} {q : D4.Inc d}
    {N₀ : Finset (Fin (k+1) → Atom d x.t)} (hsub : N ⊆ N₀)
    (W : Atom d x.t → ℝ) (V : D4.Inc d → ℝ) (Z : Mode → ℝ)
    (hU : ∀ y ∈ D, ∀ q, y.row = some q → core q ∈ U)
    (hH : ∀ u ∈ N, (u 0).hdr = some H)
    (hq : ∀ u ∈ N, ∃ b, (u 0).row = some b ∧ core b = q)
    (hn : ∀ y ∈ D, 0 ≤ W y)
    (hV : ∀ b, 0 ≤ V b) (hZ : ∀ M, 0 ≤ Z M)
    (hcost : ∀ (S : Finset (Atom d x.t)) (j : ℕ) (q : D4.Inc d) (M : Mode),
      S ⊆ D → (∀ y ∈ S, y.mark = j) → (∀ y ∈ S, y.row = some q) →
      (∀ y ∈ S, recordedMode f y q = M) → ∑ y ∈ S, W y ≤ Z M * V (core q)) :
    ∑ u ∈ N, ∏ i ∈ univ.erase 0, W (u i) ≤
      (∏ i ∈ univ.erase 0, Z (C i).M) *
      ∑ ℓ ∈ (labels N₀ U).filter (fun ℓ => (ℓ 0).val = q), ∏ i ∈ univ.erase 0, V (ℓ i).val := by
  refine (pinned_sum hd Q ε h p x w η hx hw hA hN hr W V Z hU hH hn hcost).trans
    (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ?_
      (fun ℓ _ _ => prod_nonneg fun i _ => hV _)) (prod_nonneg fun _ _ => hZ _))
  intro ℓ hℓ
  obtain ⟨u,hu,he⟩ := mem_labels.mp hℓ
  refine mem_filter.mpr ⟨mem_labels.mpr ⟨u,hsub hu,he⟩,?_⟩
  obtain ⟨b,hb,hb'⟩ := hq u hu
  obtain ⟨b',hb₂,hb₃⟩ := he 0
  obtain rfl := Option.some.inj (hb₂.symm.trans hb)
  exact hb₃.symm.trans hb'

variable (a : D7.Cover (plan hd Q ε h) p x) (v : ℂ)
    (hs : SampleGood hd Q ε h p x η) {W V A' : Atom d x.t → ℝ}
local notation "L₀" => (plan hd Q ε h)
local notation "P₀" => (ReqFine.rates hd ε h)
local notation "ν₀" => (D0.tube hd ε h)
local notation "B₀" => (ReqFine.C0 hd ε h)
local notation "σ₀" => (D0.small hd ε / 65536)
local notation "H₀" => (ReqStop.charge hd Q ε h p x w η (D0.Link.alpha hd ε h))
local notation "W₀" => (ReqRead.partW hd Q ε h p x w η a v H₀)
local notation "Q₀" => (quote hd Q ε h p x w η a v)

include hs in
theorem pinned_tree
    {H : Header d x.t} {q : D4.Inc d}
    {N₀ : Finset (Fin (k+1) → Atom d x.t)} (hsub : N ⊆ N₀)
    (hU : ∀ y ∈ D, ∀ q, y.row = some q → core q ∈ U)
    (hH : ∀ u ∈ N, (u 0).hdr = some H)
    (hq : ∀ u ∈ N, ∃ b, (u 0).row = some b ∧ core b = q)
    (he : ∀ y ∈ D, Eligible L₀ p x w W₀ (f y) y ∧ V y = Q₀ (f y) y)
    (hn : ∀ y ∈ D, 0 ≤ W y) (hV : ∀ y ∈ D, W y ≤ V y)
    (hL : ∀ y ∈ D, A' y ≤ σ₀ * (receiverSize y:ℝ)) :
    ∑ u ∈ N, ∏ i ∈ univ.erase 0, W (u i) * Real.exp (A' (u i)) ≤
      (∏ i ∈ univ.erase 0, (C i).M.treeFee P₀ ν₀ B₀) *
      ∑ ℓ ∈ (labels N₀ U).filter (fun ℓ => (ℓ 0).val = q),
        ∏ i ∈ univ.erase 0, ReqFine.μ hd ε h (ℓ i).val *
          ReqFine.vtx hd Q ε h p x w η (ℓ i).val := by
  refine pinned_sub hd Q ε h p x w η hx hw hA hN hr hsub
    (fun y => W y * Real.exp (A' y))
    (fun b => ReqFine.μ hd ε h b * ReqFine.vtx hd Q ε h p x w η b)
    (fun M => M.treeFee P₀ ν₀ B₀) hU hH hq
    (fun y hy => mul_nonneg (hn y hy) (Real.exp_pos _).le)
    (fun b => mul_nonneg (ReqFine.μ_nn hd ε h b) (ReqFine.vtx_nn hd Q ε h p x w η b))
    (Mode.treeFee_nn (ReqFine.rates_ready hd ε h) (D0.tube_pos hd ε h).le (ReqFine.C0_nn hd ε h)) ?_
  intro S j b M hd' hm hb hM
  rw [←mul_assoc]
  refine le_trans (sum_le_sum fun y hy => ?_)
    (quote_project_fibre hd Q ε h p x w η a v hx hw hs V S f j b M
      (fun y hy => he y (hd' hy)) hm hb hM)
  exact mul_le_mul (hV y (hd' hy)) (Real.exp_le_exp.mpr (hL y (hd' hy)))
    (Real.exp_pos _).le ((hn y (hd' hy)).trans (hV y (hd' hy)))

end CritFPTAS.CA1V2J.P16.P16K3.ReqRole.Fibre
end
