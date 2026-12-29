import CritFPTAS.CA1V2_P16K3_ReqRolePremium
import CritFPTAS.CA1V2_P16K3_ReqRoleCost

/-! Choose each local price once on the full finite placement list. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRole
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2
open P16K2Skeptic.DartCX
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4096

variable {d m t : ℕ}

section Maximum
variable (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
  (W : CanonPart d x.t → ℝ) (price : Part d x.t → Atom d x.t → ℝ)

def Eligible (I : Part d x.t) (z : Atom d x.t) : Prop :=
  (∃ c ∈ D8.placements L p x w, I ∈ c) ∧
    W (canonPart L p I) ≠ 0 ∧ z ∈ atoms (canonPart L p I)

structure Envelope (v : Atom d x.t → ℝ) : Prop where
  nn : ∀ z, 0 ≤ v z
  major : ∀ I z, Eligible L p x w W I z → price I z ≤ v z
  attains : ∀ z, (∃ I, Eligible L p x w W I z) →
    ∃ I, Eligible L p x w W I z ∧ v z = price I z

theorem envelope_exists (hp : ∀ I z, Eligible L p x w W I z → 0 ≤ price I z) :
    ∃ v, Envelope L p x w W price v := by
  let D : Finset (Part d x.t) := (D8.placements L p x w).toFinset.biUnion List.toFinset
  let E := Eligible L p x w W
  have sub (I z) (he : E I z) : I ∈ D := by
    obtain ⟨c,hc,hi⟩ := he.1
    exact mem_biUnion.mpr ⟨c,List.mem_toFinset.mpr hc,List.mem_toFinset.mpr hi⟩
  have aux (z : Atom d x.t) : ∃ y : ℝ, 0 ≤ y ∧ (∀ I, E I z → price I z ≤ y) ∧
      ((∃ I, E I z) → ∃ I, E I z ∧ y = price I z) := by
    by_cases hh : ∃ I, E I z
    · obtain ⟨I,hi⟩ := hh
      obtain ⟨J,hj,hm⟩ := exists_max_image (D.filter (fun I => E I z)) (fun I => price I z)
        ⟨I,mem_filter.mpr ⟨sub I z hi,hi⟩⟩
      have he := (mem_filter.mp hj).2
      exact ⟨_,hp J z he,fun I hi => hm I (mem_filter.mpr ⟨sub I z hi,hi⟩),
        fun _ => ⟨J,he,rfl⟩⟩
    · exact ⟨0,le_rfl,fun I hi => (hh ⟨I,hi⟩).elim,fun he => (hh he).elim⟩
  choose v hv using aux
  exact ⟨v,fun z => (hv z).1,fun I z => (hv z).2.1 I,fun z => (hv z).2.2⟩

end Maximum

def removeTilt (L : Plan d) (σ : ℝ) (v : Atom d t → ℝ) (z : Atom d t) : ℝ :=
  v z / Real.exp (2 * σ * (g L z).card)

theorem removeTilt_nn (L : Plan d) (σ : ℝ) {v : Atom d t → ℝ} (hv : ∀ z, 0 ≤ v z)
    (z : Atom d t) : 0 ≤ removeTilt L σ v z :=
  div_nonneg (hv z) (Real.exp_pos _).le

theorem removeTilt_eq (L : Plan d) (σ : ℝ) (v : Atom d t → ℝ) (z : Atom d t) :
    removeTilt L σ v z * Real.exp (2*σ) ^ (g L z).card = v z := by
  unfold removeTilt
  rw [← Real.exp_nat_mul,mul_comm ((g L z).card : ℝ)]
  exact div_mul_cancel₀ _ (Real.exp_pos _).ne'

variable {d m t : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (hx : OK (plan hd Q ε h).K ε p x) (hw : x.P.live w)
local notation "L₀" => (plan hd Q ε h)
local notation "G₀" => (ReqSelf.goodSelf hd Q ε h p x w η)
local notation "Γ₀" => (CanonComp d x.t)
local notation "U₀" => (CanonPart d x.t)
local notation "z₀" => (ReqSelf.stamp hd Q ε h p x w η)
local notation "r₀" => (altCore.cperm hd ε h)
local notation "B₀" => (max (4 : ℝ) r₀)


variable (W : CanonPart d x.t → ℝ) (E : P7.Entry d → CanonPart d x.t → ℝ)
  (b : CanonPart d x.t → ℝ) (σ : ℝ) (price : Part d x.t → Atom d x.t → ℝ)
  (v : Atom d x.t → ℝ)
local notation "M₀" => (canonPart L₀ p)
local notation "V₀" => (removeTilt L₀ σ v)

include hx hw in
theorem actual_part {γ : Γ₀} (hγ : G₀ γ) {u : U₀} (hu : u ∈ γ.image Prod.fst) :
    ∃ l ∈ D8.placements L₀ p x w, ∃ I ∈ l, M₀ I = u := by
  obtain ⟨j,hj,_⟩ := ReqSelf.rep hd Q ε h p x w η hx hw hγ
  rw [← hj] at hu
  exact ⟨_,List.get_mem _ j.1,List.mem_map.mp (List.mem_toFinset.mp hu)⟩

include hx hw in
theorem eligible_of_comp {γ : Γ₀} (hγ : G₀ γ)
    (hn : compWeight W E γ ≠ 0) {z : Atom d x.t} (hz : z ∈ encode γ) :
    ∃ I, Eligible L₀ p x w W I z := by
  obtain ⟨u,hu,hz⟩ := mem_biUnion.mp hz
  obtain ⟨l,hl,I,hI,he⟩ := actual_part hd Q ε h p x w η hx hw hγ hu
  refine ⟨I,⟨l,hl,hI⟩,?_,by rwa [he]⟩
  rw [he]
  intro hzero
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hu
  apply hn
  unfold compWeight
  exact prod_eq_zero hy (by rw [nodeWeight,hzero,zero_mul])

def Prices : Prop :=
  ∀ l ∈ D8.placements L₀ p x w, ∀ I ∈ l, W (M₀ I) ≠ 0 →
    let u := M₀ I
    stampFee hd ε h u * b u * nodeWeight W E (z₀ u) *
      (∏ z ∈ atoms u, Real.exp (2 * σ * (g L₀ z).card)) ≤ ∏ z ∈ atoms u, price I z

include hx hw in
theorem envelope_cover (hW : ∀ u, 0 ≤ W u) (hE : ∀ e u, 0 ≤ E e u)
    (hb : ∀ u, 0 ≤ b u)
    (hp : ∀ I z, Eligible L₀ p x w W I z → 0 ≤ price I z)
    (hv : Envelope L₀ p x w W price v)
    (hs : Prices hd Q ε h p x w η W E b σ price)
    {γ : Γ₀} (hγ : G₀ γ)
    {T : ℝ} (ht : T ≤ ∏ u ∈ γ.image Prod.fst, b u) :
    4 ^ (compMarks x w γ).card *
      (Real.exp γ.card * (T * compWeight W E γ) * r₀ ^ (compSig x w γ).card) ≤ cost V₀ γ ∧
    T * compWeight W E γ ≤ cost V₀ γ := by
  have hreal (u : U₀) (hu : u ∈ γ.image Prod.fst) (hn : W u ≠ 0) :
      stampFee hd ε h u * b u * nodeWeight W E (z₀ u) ≤ ∏ z ∈ atoms u, V₀ z := by
    obtain ⟨l,hl,I,hI,rfl⟩ := actual_part hd Q ε h p x w η hx hw hγ hu
    have ha (z) (hz : z ∈ atoms (M₀ I)) : Eligible L₀ p x w W I z := ⟨⟨l,hl,hI⟩,hn,hz⟩
    simp only [removeTilt,prod_div_distrib]
    exact (le_div_iff₀ (prod_pos fun _ _ => Real.exp_pos _)).mpr
      ((hs l hl I hI hn).trans (prod_le_prod₀ (fun z hz => hp I z (ha z hz))
        (fun z hz => hv.major I z (ha z hz))))
  have hh {R : ℝ} (hn : 0 ≤ R)
      (hr : R ≤ ∏ u ∈ γ.image Prod.fst, stampFee hd ε h u) :
      R * (T * compWeight W E γ) ≤ cost V₀ γ :=
    cover_price hd Q ε h p x w η hx hw W E b V₀ hW hE hb
    (removeTilt_nn L₀ σ hv.nn) hγ hreal hn hr ht
  constructor
  · have hperm := altCore.cperm_pos hd ε h
    refine le_trans (le_of_eq ?_) (hh ?_ (marks_fee hd Q ε h p x w η hx hw hγ))
    · ring
    · positivity
  · have hfee : 1 ≤ ∏ u ∈ γ.image Prod.fst, stampFee hd ε h u :=
      by
        simpa using (prod_le_prod₀ (s := γ.image Prod.fst) (f := fun _ => (1 : ℝ))
          (g := stampFee hd ε h) (fun _ _ => zero_le_one) (fun u _ => stampFee_one hd ε h u))
    exact (one_mul _).symm.le.trans (hh zero_le_one hfee)

end CritFPTAS.CA1V2J.P16.P16K3.ReqRole
end
