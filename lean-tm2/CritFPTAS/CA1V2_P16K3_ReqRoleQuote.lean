import CritFPTAS.CA1V2_P16K3_ReqFineFibre
import CritFPTAS.CA1V2_P16K3_ReqRolePay
import CritFPTAS.CA1V2_P16K3_WallPrice

/-! The wall allowance for attached trees is kept outside the envelope.
At a non-wall terminal the stopped prefix keeps its pointwise upper bound. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRole
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words SCProb Predict P16 P16K
open altAgy altAgy.W2 altAgyR2 ConcreteD ReqRead
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
  (v : ℂ)
local notation "L₀" => (plan hd Q ε h)
local notation "σ₀" => (D0.small hd ε / 65536)
local notation "α₀" => (D0.Link.alpha hd ε h)
local notation "H₀" => (ReqStop.charge hd Q ε h p x w η α₀)
local notation "W₀" => (partW hd Q ε h p x w η a v H₀)
local notation "E₀" => (fun (e : P7.Entry d) (_ : CanonPart d x.t) => edgeCap hd Q ε h p x w e)
local notation "F₀" => (canonPart L₀ p)
local notation "B₀" => (ReqDark.tilt hd Q ε h x)
local notation "C₀" => (D8.placements L₀ p x w)
local notation "A₀" => (ReqWall.price hd Q ε h p x w η a v)
local notation "R₀" => (ReqFine.rolePriceHigh hd Q ε h p x w η a)
local notation "S₀" => (ReqSelf.stamp hd Q ε h p x w η)
local notation "T₀" => (terminalProduct hd Q ε h p x w η α₀ ∅ none)
local notation "P₀" => (ReqStop.highPrefix hd Q ε h p x w η α₀)
local notation "O₀" => (baseOuter hd Q ε h p x w η a)
local notation "D₀" => (stampFee hd ε h)

def quote (I : Part d x.t) (z : Atom d x.t) : ℝ :=
  if I.recd.base.tkind = .wall then A₀ (F₀ I) / Real.exp (σ₀ * ReqWall.portSize (F₀ I))
  else R₀ I z
local notation "Q₀" => (quote hd Q ε h p x w η a v)

theorem quote_nn (I : Part d x.t) (z : Atom d x.t) : 0 ≤ Q₀ I z :=
  ite_nonneg (div_nonneg (ReqWall.price_nn ..) (Real.exp_pos _).le)
    (ReqFine.rolePriceHigh_nn ..)

theorem quote_envelope : ∃ V, Envelope L₀ p x w W₀ Q₀ V :=
  envelope_exists L₀ p x w W₀ Q₀ (fun I z _ => quote_nn hd Q ε h p x w η a v I z)

/-- One choice of an attaining part serves every lower-level fibre. -/
theorem Envelope.select {d : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    {W : CanonPart d x.t → ℝ} {P : Part d x.t → Atom d x.t → ℝ}
    {V : Atom d x.t → ℝ} (hv : Envelope L p x w W P V) (I₀ : Part d x.t) :
    ∃ f : Atom d x.t → Part d x.t, ∀ z, (∃ I, Eligible L p x w W I z) →
      Eligible L p x w W (f z) z ∧ V z = P (f z) z := by
  have h (z : Atom d x.t) : ∃ J, (∃ I, Eligible L p x w W I z) →
      Eligible L p x w W J z ∧ V z = P J z := by
    by_cases he : ∃ I, Eligible L p x w W I z
    · obtain ⟨J,hJ⟩ := hv.attains z he
      exact ⟨J,fun _ => hJ⟩
    · exact ⟨I₀,fun he' => (he he').elim⟩
  exact ⟨fun z => (h z).choose,fun z => (h z).choose_spec⟩

variable {c : List (Part d x.t)} {I : Part d x.t}

theorem quote_wall (hf : I.recd.base.tkind = .wall) (z : Atom d x.t) :
    Q₀ I z * Real.exp (σ₀ * ReqWall.portSize (F₀ I)) = A₀ (F₀ I) := by
  rw [quote,if_pos hf]
  exact div_mul_cancel₀ _ (Real.exp_pos _).ne'

theorem quote_free (hf : I.recd.base.tkind ≠ .wall) (z : Atom d x.t) :
    Q₀ I z = R₀ I z := by
  rw [quote,if_neg hf]

theorem atoms_single (hc : c ∈ C₀) (hi : I ∈ c) (hkind : I.recd.base.tkind ≠ .O) :
    atoms (F₀ I) = {primary (F₀ I)} := by
  have hdc := ((of_decide_eq_true (List.mem_filter.mp hc).2).resolve_left
    (List.ne_nil_of_mem hi)).1
  have hn := mt (len_two hdc hi).mp hkind
  have hb := back_len hdc hi
  have hnone : (back (F₀ I))[1]? = none :=
    List.getElem?_eq_none (show (ReqLayout.back I).length ≤ 1 by omega)
  simp [atoms,hnone]

theorem quote_fibre (hr : 1 ≤ p.R) (hw : (x.P.bareRun w).isSome)
    (hs : SampleGood hd Q ε h p x η) (V : Atom d x.t → ℝ)
    (S : Finset (Atom d x.t)) (f : Atom d x.t → Part d x.t)
    (j : ℕ) (q : D4.Inc d) (M : Mode)
    (ha : ∀ z ∈ S, Eligible L₀ p x w W₀ (f z) z ∧ V z = Q₀ (f z) z)
    (hmark : ∀ z ∈ S, z.mark = j) (hrow : ∀ z ∈ S, z.row = some q)
    (hm : ∀ z ∈ S, mode z q (f z).recd.base.kDeg
      (f z).recd.base.lCont (f z).recd.base.Gst = M) :
    ∑ z ∈ S, V z ≤ ReqFine.C0 hd ε h * ReqFine.localPrice hd ε h M *
      ReqFine.μ hd ε h (core q) * ReqFine.vtx hd Q ε h p x w η (core q) := by
  have hf (z) (hz : z ∈ S) : (f z).recd.base.tkind ≠ .wall := by
    obtain ⟨⟨c,hc,hi⟩,_,he⟩ := (ha z hz).1
    have hdc := ((of_decide_eq_true (List.mem_filter.mp hc).2).resolve_left
      (List.ne_nil_of_mem hi)).1
    intro hf
    exact Option.some_ne_none q ((hrow z hz).symm.trans ((row_empty hdc hi he).mpr hf))
  have hu (z) (hz : z ∈ S) : ∃ c ∈ C₀, f z ∈ c ∧ (f z).recd.base.tkind ≠ .wall ∧
      z ∈ atoms (F₀ (f z)) := by
    obtain ⟨⟨c,hc,hi⟩,_,he⟩ := (ha z hz).1
    exact ⟨c,hc,hi,hf z hz,he⟩
  refine le_trans (le_of_eq (sum_congr rfl ?_))
    (ReqFine.fibreHigh hd Q ε h p x w η a hr hw hs S f j q M hu hmark hrow hm)
  exact fun z hz => (ha z hz).2.trans (quote_free hd Q ε h p x w η a v (hf z hz) z)

theorem quote_prices (hx : OK (L₀).K ε p x) (hw : (x.P.bareRun w).isSome)
    (hs : SampleGood hd Q ε h p x η) :
    Prices hd Q ε h p x w η W₀ E₀ B₀ σ₀ Q₀ := by
  intro c hc I hi hp
  dsimp only
  by_cases hf : I.recd.base.tkind = .wall
  · have hkind : I.recd.base.tkind ≠ .O := by simp [hf]
    rw [atoms_single hd Q ε h p x w hc hi hkind,prod_singleton,prod_singleton]
    rw [quote,if_pos hf]
    refine (le_div_iff₀ (Real.exp_pos _)).mpr ?_
    rw [ReqWall.price,Real.exp_add]
    exact (mul_assoc _ _ _).le
  · have ho := ReqStop.prefixOK_of_placed hd Q ε h p x w hx.1 hc hi
    have hpref := ReqStop.prefixPrice_le_high hd Q ε h p x w η α₀ I ho
    rw [ReqDark.cap_eq_plain hd Q ε h p x w η a v α₀ hx hc hi hp,ReqDark.plain]
    simp only [quote,if_neg hf]
    refine le_trans ?_ (ReqFine.split_priceHigh hd Q ε h p x w η a v hx hw hs hc hi hf hp)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpref (baseOuter_nn ..))
        (terminalProduct_nn ..))
      (mul_nonneg (zero_le_one.trans (stampFee_one ..)) (Real.exp_pos _).le))
      (prod_nonneg fun _ _ => (Real.exp_pos _).le)

/-- Bound the complete raised prefix of a single role at a selected stop. -/
theorem primary_high (hx : OK (L₀).K ε p x) (hw : (x.P.bareRun w).isSome)
    (hs : SampleGood hd Q ε h p x η) (V : Atom d x.t → ℝ)
    (hv : Envelope L₀ p x w W₀ Q₀ V) (hc : c ∈ C₀) (hi : I ∈ c)
    (hf : I.recd.base.tkind ≠ .wall) (hp : W₀ (F₀ I) ≠ 0)
    (hprimary : atoms (F₀ I) = {primary (F₀ I)}) :
    B₀ (F₀ I) * (O₀ I * P₀ I * T₀ I) ≤ removeTilt L₀ σ₀ V (primary (F₀ I)) := by
  have hb := ReqFine.split_priceHigh hd Q ε h p x w η a v hx hw hs hc hi hf hp
  dsimp only at hb
  rw [hprimary,prod_singleton,prod_singleton] at hb
  have hm := hv.major I (primary (F₀ I)) ⟨⟨c,hc,hi⟩,hp,primary_mem _⟩
  rw [quote_free hd Q ε h p x w η a v hf] at hm
  unfold removeTilt
  refine (le_div_iff₀ (Real.exp_pos _)).mpr (le_trans ?_ (hb.trans hm))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (Real.exp_pos _).le (stampFee_one hd ε h (F₀ I)))
    (mul_nonneg (mul_nonneg (baseOuter_nn ..) (ReqStop.highPrefix_nn ..))
      (terminalProduct_nn ..))) (Real.exp_pos _).le

theorem primary_high_of_kind (hx : OK (L₀).K ε p x) (hw : (x.P.bareRun w).isSome)
    (hs : SampleGood hd Q ε h p x η) (V : Atom d x.t → ℝ)
    (hv : Envelope L₀ p x w W₀ Q₀ V) (hc : c ∈ C₀) (hi : I ∈ c)
    (hf : I.recd.base.tkind ≠ .wall) (hp : W₀ (F₀ I) ≠ 0)
    (hkind : I.recd.base.tkind ≠ .O) :
    B₀ (F₀ I) * (O₀ I * P₀ I * T₀ I) ≤ removeTilt L₀ σ₀ V (primary (F₀ I)) :=
  primary_high hd Q ε h p x w η a v hx hw hs V hv hc hi hf hp
    (atoms_single hd Q ε h p x w hc hi hkind)

end CritFPTAS.CA1V2J.P16.P16K3.ReqRole
end
