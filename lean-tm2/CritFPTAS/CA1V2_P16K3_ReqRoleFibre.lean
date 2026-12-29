import CritFPTAS.CA1V2_P16K3_ReqRoleRewire
import CritFPTAS.CA1V2_P16K3_ReqRoleAssign
import CritFPTAS.CA1V2_P16K3_ReqRoleArc

/-! Fix an entire vector of coupons before projecting a path onto bare
rows. At each slot only the headers in the actual fibre are summed. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRole.Fibre
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2
open P16K2Skeptic.DartCX Function ArrowForest ReqLand Mode
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
variable {d m t k : ℕ}

section Projection
variable {ι : Type} [Fintype ι] {N : Finset (ι → Atom d t)} {U : Finset (D4.Inc d)}
    {u : ι → Atom d t} {ℓ ℓ' : ι → ↥U}

def Matches (u : ι → Atom d t) (ℓ : ι → ↥U) : Prop :=
  ∀ i, ∃ q, (u i).row = some q ∧ core q = (ℓ i).val

def labels (N : Finset (ι → Atom d t)) (U : Finset (D4.Inc d)) : Finset (ι → ↥U) :=
  N.biUnion fun u => Fintype.piFinset fun i =>
    U.attach.filter fun l => ∃ q, (u i).row = some q ∧ core q = l.val

def bucket (N : Finset (ι → Atom d t)) (ℓ : ι → ↥U) :=
  N.filter fun u => Matches u ℓ

def entries (N : Finset (ι → Atom d t)) (ℓ : ι → ↥U) (i : ι) : Finset (Atom d t) :=
  (bucket N ℓ).image fun u => u i

omit [Fintype ι] in
theorem matches_unique (hu : Matches u ℓ) (hv : Matches u ℓ') : ℓ = ℓ' := by
  refine Classical.byContradiction fun hn => hn ?_
  funext i
  obtain ⟨q,hq,he⟩ := hu i
  obtain ⟨y,hy,he'⟩ := hv i
  obtain rfl := Option.some.inj (hq.symm.trans hy)
  exact Subtype.ext (he.symm.trans he')

theorem mem_labels : ℓ ∈ labels N U ↔ ∃ u ∈ N, Matches u ℓ := by
  unfold labels Matches
  simp only [mem_biUnion,Fintype.mem_piFinset,mem_filter,mem_attach,true_and]

theorem label_sum (hU : ∀ u ∈ N, ∃ ℓ : ι → ↥U, Matches u ℓ)
    (f : (ι → Atom d t) → ℝ) :
    ∑ u ∈ N, f u = ∑ ℓ ∈ labels N U, ∑ u ∈ bucket N ℓ, f u := by
  simp_rw [bucket,sum_filter]
  rw [sum_comm (s := labels N U)]
  refine sum_congr rfl fun u hu => ?_
  obtain ⟨ℓ,hℓ⟩ := hU u hu
  rw [sum_eq_single_of_mem ℓ (mem_labels.mpr ⟨u,hu,hℓ⟩),if_pos hℓ]
  exact fun _ _ hn => if_neg (fun h' => hn (matches_unique h' hℓ))

theorem label_products (hU : ∀ u ∈ N, ∃ ℓ : ι → ↥U, Matches u ℓ)
    (w : Atom d t → ℝ) (hw : ∀ u ∈ N, ∀ i, 0 ≤ w (u i)) :
    ∑ u ∈ N, ∏ i, w (u i) ≤ ∑ ℓ ∈ labels N U, ∏ i, ∑ a ∈ entries N ℓ i, w a := by
  rw [label_sum hU]
  refine sum_le_sum fun ℓ _ => independent_sum (bucket N ℓ) (fun _ => w) ?_
  intro i a ha
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
  exact hw u (mem_filter.mp hu).1 i

end Projection

def recordedMode (f : Atom d t → Part d t) (a : Atom d t) (q : D4.Inc d) :=
  mode a q (f a).recd.base.kDeg (f a).recd.base.lCont (f a).recd.base.Gst

def Recorded (L : Plan d) (x : Instc d) (w : Word d x.t)
    (f : Atom d x.t → Part d x.t) (C : Fin (k+1) → Coupon) (r : Fin (k+1))
    (u : Fin (k+1) → Atom d x.t) : Prop :=
  ∃ q : Fin (k+1) → D4.Inc d,
    (∀ i, (u i).row = some (q i) ∧ recordedMode f (u i) (q i) = (C i).M) ∧
    ∀ i, (q i).1.ch ≠ .fore → ∃ z, Coupon.sock C r i = some (z,declBit (q i)) ∧
      Route L x w (u i) (u (ArrowForest.step r i)) (core (q i)) (core (q (ArrowForest.step r i))) z

def port (C : Fin (k+1) → Coupon) (r i : Fin (k+1)) : Socket :=
  ((Coupon.sock C r i).getD (.main 0,false)).1

def bit (C : Fin (k+1) → Coupon) (r i : Fin (k+1)) : Bool :=
  if (C i).M.ch = .fore then false else ((Coupon.sock C r i).getD (.main 0,false)).2

section Support
variable {L : Plan d} {x : Instc d} {w : Word d x.t}
    {f : Atom d x.t → Part d x.t} {C : Fin (k+1) → Coupon} {r : Fin (k+1)}
    {U : Finset (D4.Inc d)} {ℓ : Fin (k+1) → ↥U} {u : Fin (k+1) → Atom d x.t}
    {N : Finset (Fin (k+1) → Atom d x.t)}

theorem recorded_label (h : Recorded L x w f C r u)
    (hU : ∀ i q, (u i).row = some q → core q ∈ U) :
    ∃ ℓ : Fin (k+1) → ↥U, Matches u ℓ := by
  refine Classical.byContradiction fun hn => hn ?_
  obtain ⟨q,hq,_⟩ := h
  exact ⟨fun i => ⟨core (q i),hU i _ (hq i).1⟩,fun i => ⟨q i,(hq i).1,rfl⟩⟩

theorem recorded_route (h : Recorded L x w f C r u) (he : Matches u ℓ)
    (i) (hn : (C i).M.ch ≠ .fore) :
    Route L x w (u i) (u (ArrowForest.step r i)) (ℓ i).val (ℓ (ArrowForest.step r i)).val (port C r i) := by
  refine Classical.byContradiction fun hb => hb ?_
  obtain ⟨q,hq,hh⟩ := h
  have hot (j) : core (q j) = (ℓ j).val := by
    obtain ⟨v,hv,heq⟩ := he j
    rwa [Option.some.inj (hv.symm.trans (hq j).1)] at heq
  have hc : (q i).1.ch = (C i).M.ch := congrArg Mode.ch (hq i).2
  obtain ⟨z,hz,hr⟩ := hh i (fun heq => hn (hc.symm.trans heq))
  rw [hot,hot] at hr
  rw [port,hz]
  exact hr

def kernel (L : Plan d) (x : Instc d) (w : Word d x.t) (C : Fin (k+1) → Coupon)
    (r : Fin (k+1)) (μ : Fin (k+1) → ↥U → ℝ) (V : D4.Inc d → ℝ)
    (i : Fin (k+1)) (a b : ↥U) : ℝ :=
  if (C i).M.ch = .fore then V a.val else
    Mode.contact L x w (port C r i) Subtype.val Subtype.val (μ i) (μ (ArrowForest.step r i)) a b

/-- Vanishing mass annuls the whole product, including a possible edge
into the zero slot. Otherwise every actual contact contributes one. -/
theorem product_kernel (h : Recorded L x w f C r u) (he : Matches u ℓ)
    (μ : Fin (k+1) → ↥U → ℝ) (hμ : ∀ i, 0 ≤ μ i (ℓ i))
    (V : D4.Inc d → ℝ) :
    (∏ i, μ i (ℓ i) * (if (C i).M.ch = .fore then V (ℓ i).val else 1)) =
    ∏ i, μ i (ℓ i) * kernel L x w C r μ V i (ℓ i) (ℓ (ArrowForest.step r i)) := by
  by_cases hp : ∀ i, 0 < μ i (ℓ i)
  · refine prod_congr rfl fun i _ => ?_
    by_cases hf : (C i).M.ch = .fore
    · rw [kernel,if_pos hf,if_pos hf]
    have hroute := recorded_route h he i hf
    rw [kernel,if_neg hf,if_neg hf,Mode.contact]
    apply congrArg (fun c => μ i (ℓ i) * c)
    symm
    exact if_pos ⟨hp i,hp _,hroute.touch⟩
  obtain ⟨i,hi⟩ := not_forall.mp hp
  have hz := le_antisymm (le_of_not_gt hi) (hμ i)
  rw [prod_mul_distrib,prod_mul_distrib]
  have hzero : (∏ j, μ j (ℓ j)) = 0 := prod_eq_zero (mem_univ i) hz
  rw [hzero,zero_mul,zero_mul]

end Support

section Real
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (hx : OK (plan hd Q ε h).K ε p x) (hw : x.P.live w)
  {A : Finset (CanonComp d x.t)} (hA : ∀ γ ∈ A, ReqSelf.goodSelf hd Q ε h p x w η γ)
  {D : Finset (Atom d x.t)} {mark : Atom d x.t → Prop} {needPair : Prop} {r : Fin (k+1)}
  {f : Atom d x.t → Part d x.t} {C : Fin (k+1) → Coupon}
  {N : Finset (Fin (k+1) → Atom d x.t)} {U : Finset (D4.Inc d)}
  (hN : N ⊆ ArrowForest.menu D mark (spine ((Cluster.blocks adj (A.image encode)).filter
      fun B => ¬ wall B) needPair) k r)
  (hr : ∀ u ∈ N, Recorded (plan hd Q ε h) x w f C r u)
include hx hw hA hN hr

theorem entry_code {u : Fin (k+1) → Atom d x.t} (hu : u ∈ N)
    {ℓ : Fin (k+1) → ↥U} (he : Matches u ℓ) (i : Fin (k+1)) :
    (u i).span = (C i).M.H ∧
    ∃ q, (u i).row = some q ∧ core q = (ℓ i).val ∧ declBit q = bit C r i := by
  obtain ⟨q,hq,hh⟩ := hr u hu
  obtain ⟨v,hv,hvℓ⟩ := he i
  rw [Option.some.inj (hv.symm.trans (hq i).1)] at hvℓ
  refine ⟨congrArg Mode.H (hq i).2,q i,(hq i).1,hvℓ,?_⟩
  have hc : (q i).1.ch = (C i).M.ch := congrArg Mode.ch (hq i).2
  by_cases hf : (C i).M.ch = .fore
  · have hrw := rewired hd Q ε h p x w η hx hw hA (hN hu)
      (ℓ := fun j => core (q j)) (bit := fun j => declBit (q j))
      (fun j => ⟨q j,(hq j).1,rfl,rfl⟩) i
    have he' := Option.some.inj ((hq i).1.symm.trans hrw.2)
    rw [rewire,if_pos (show (core (q i)).1.ch = .fore from hc.trans hf)] at he'
    rw [bit,if_pos hf]
    exact congrArg declBit he'
  · obtain ⟨z,hz,_⟩ := hh i (fun e => hf (hc.symm.trans e))
    simp only [bit,if_neg hf,hz,Option.getD_some]

def full (C : Fin (k+1) → Coupon) (r : Fin (k+1)) (ℓ : Fin (k+1) → ↥U)
    (i : Fin (k+1)) : D4.Inc d :=
  rewire (ℓ i).val (ℓ (ArrowForest.step r i)).val (bit C r i)

theorem entry_fixed {ℓ : Fin (k+1) → ↥U} (i : Fin (k+1)) {a : Atom d x.t}
    (ha : a ∈ entries N ℓ i) :
    a.mark = (ℓ i).val.2.wd ∧ a.span = (C i).M.H ∧ a.row = some (full C r ℓ i) ∧
    core (full C r ℓ i) = (ℓ i).val ∧ recordedMode f a (full C r ℓ i) = (C i).M := by
  have he := slot_rewired hd Q ε h p x w η hx hw hA
    (N := bucket N ℓ) ((filter_subset _ _).trans hN)
    (ℓ := fun j => (ℓ j).val) (bit := bit C r) (H := fun j => (C j).M.H)
    (fun u hu => entry_code hd Q ε h p x w η hx hw hA hN hr (mem_filter.mp hu).1
      (mem_filter.mp hu).2) i ha
  refine ⟨he.1,he.2.1,he.2.2,?_⟩
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
  obtain ⟨hu,hℓ⟩ := mem_filter.mp hu
  obtain ⟨q,hq,_⟩ := hr u hu
  have hqf : full C r ℓ i = q i := Option.some.inj (he.2.2.symm.trans (hq i).1)
  rw [hqf]
  obtain ⟨y,hy,hye⟩ := hℓ i
  rw [Option.some.inj (hy.symm.trans (hq i).1)] at hye
  exact ⟨hye,(hq i).2⟩

/-- Any price estimate for a fixed incidence, mark and mode may be used
for each slot. Both high and ordinary prices have this shape. -/
theorem project (W : Atom d x.t → ℝ) (P : Mode → ℝ) (ρ V : D4.Inc d → ℝ)
    (μ : Fin (k+1) → ↥U → ℝ)
    (hw₀ : ∀ u ∈ N, ∀ i, 0 ≤ W (u i))
    (hU : ∀ u ∈ N, ∀ i q, (u i).row = some q → core q ∈ U)
    (hμ : ∀ ℓ ∈ labels N U, ∀ i, 0 ≤ μ i (ℓ i) ∧ ρ (ℓ i).val = μ i (ℓ i))
    (hF : ∀ (i : Fin (k+1)) (S : Finset (Atom d x.t)) (j : ℕ) (q : D4.Inc d),
      S ⊆ N.image (fun u => u i) →
      (∀ a ∈ S, a.mark = j) → (∀ a ∈ S, a.row = some q) →
      (∀ a ∈ S, recordedMode f a q = (C i).M) →
      ∑ a ∈ S, W a ≤ P (C i).M * ρ (core q) *
        (if (core q).1.ch = .fore then V (core q) else 1)) :
    ∑ u ∈ N, ∏ i, W (u i) ≤ (∏ i, P (C i).M) *
      ∑ ℓ ∈ labels N U, ∏ i, μ i (ℓ i) *
        kernel (plan hd Q ε h) x w C r μ V i (ℓ i) (ℓ (ArrowForest.step r i)) := by
  refine (label_products (U := U) (fun u hu => recorded_label (hr u hu) (hU u hu)) W hw₀).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun ℓ hℓ => ?_
  obtain ⟨u,hu,he⟩ := mem_labels.mp hℓ
  rw [← product_kernel (hr u hu) he μ (fun i => (hμ ℓ hℓ i).1) V,← prod_mul_distrib]
  refine prod_le_prod₀ ?_ ?_
  · intro i _
    refine sum_nonneg fun a ha => ?_
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
    exact hw₀ _ (mem_filter.mp hv).1 i
  · intro i _
    have hh := fun a (ha : a ∈ entries N ℓ i) =>
      entry_fixed hd Q ε h p x w η hx hw hA hN hr i ha
    have hu' : u i ∈ entries N ℓ i :=
      mem_image_of_mem (fun v : Fin (k+1) → Atom d x.t => v i) (mem_filter.mpr ⟨hu,he⟩)
    have hc : (ℓ i).val.1.ch = (C i).M.ch := by
      rw [← (hh _ hu').2.2.2.1]
      exact congrArg Mode.ch (hh _ hu').2.2.2.2
    have hb := hF i (entries N ℓ i) (ℓ i).val.2.wd (full C r ℓ i)
      (image_subset_image (filter_subset _ _)) (fun a ha => (hh a ha).1)
      (fun a ha => (hh a ha).2.2.1) (fun a ha => (hh a ha).2.2.2.2)
    rw [(hh _ hu').2.2.2.1,(hμ ℓ hℓ i).2,hc,mul_assoc] at hb
    exact hb

end Real

end CritFPTAS.CA1V2J.P16.P16K3.ReqRole.Fibre
end
