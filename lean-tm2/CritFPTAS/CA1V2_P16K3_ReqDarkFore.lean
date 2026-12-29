import CritFPTAS.CA1V2_P16K3_ReqDarkTree
import CritFPTAS.CA1V2_P16K3_ReqDarkGrades
import CritFPTAS.CA1V2_P16K3_ReqDarkSplit

/-! Fixed forecast label. First root the component at the unique role of
the selected part. The time support, the charge for its scalar children
and the active radius fit in the word tilt and the actual label weight. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqDark
open Finset Function AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16 P16K SC.Words
open altAgy altAgyR2 altAgy.W2 Principal.Mixed ReqSelf ReqRead ConcreteD
open P16K2Skeptic.DartCX ArrowForest ReqRole
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 4096

variable {d m t : ℕ}

def markPad (hd : 2 ≤ d) (ε : ℝ) (I : Part d t) :=
  ReqWord.padB hd ε I.recd.base.kDeg I.recd.base.lCont I.recd.base.Gst

private theorem pay_real {s u δ A v M : ℝ} {r N P : ℕ}
    (hs : 0 ≤ s) (hu : u ≤ s / 65536) (hd : δ ≤ s / 65536)
    (hN : N ≤ P + 2 + 4) (hA : A ≤ s / 65536 * (1 + 2 * (P:ℝ) + r))
    (hv : 2*s + 2*u ≤ v/4) (hu0 : 0 ≤ u) (hM : 0 ≤ M) :
    Real.exp (u + s * 2) *
      (Real.exp (δ * N) * Real.exp (u * ((1+r : ℕ):ℝ)) /
        Real.exp (3 * (s / 65536) * P)) * Real.exp A ≤
      Real.exp (3*s) * Real.exp (M + v / 2 * r) := by
  have hnc : (N:ℝ) ≤ (P:ℝ) + 2 + 4 := by exact_mod_cast hN
  have hn := (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg N)).trans
    (mul_le_mul_of_nonneg_left hnc (div_nonneg hs (by norm_num)))
  have ha : s / 65536 + u ≤ v / 2 := by
    linarith only [hs,hv,hu0]
  rw [← Real.exp_add,← Real.exp_sub,← Real.exp_add,← Real.exp_add,← Real.exp_add,
    Real.exp_le_exp]
  push_cast
  linarith only [hs,hu,hn,hA,hM,mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α := ℝ) r)]

private theorem pay_factor {D E A K y : ℝ} (hy : 0 ≤ y)
    (h : E * D * Real.exp A ≤ K) :
    E * (y * D) ≤ y * (K / Real.exp A) :=
  (show E * (y * D) = y * (E * D) by ring).trans_le <|
    mul_le_mul_of_nonneg_left ((le_div_iff₀ (Real.exp_pos _)).mpr h) hy

private theorem shift_eq (Y T X P E Z : ℝ) (hZ : 0 < Z) :
    Y * (T * (X * P * E)) = X * Z * P * (Y * (T * E / Z)) := by
  field_simp

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
  (v : ℂ) (G : Finset (CanonPart d x.t))
  (hx : OK (plan hd Q ε h).K ε p x) (hw : x.P.live w)
local notation "L₀" => (plan hd Q ε h)
local notation "F₀" => (canonPart L₀ p)
local notation "σ₀" => (D0.small hd ε / 65536)
local notation "ν₀" => (D0.tube hd ε h)
local notation "α₀" => (D0.Link.alpha hd ε h)
local notation "P₀" => (PlacedRoot hd Q ε h p x w η a v α₀ G)
local notation "W₀" => (plain hd Q ε h p x w η a α₀)
local notation "Y₀" => (CanonComp d x.t)
local notation "A₀" => (ReqRole.Atom d x.t)
local notation "B₀" => (ReqRead.Kernel.Atom d)
local notation "K₀" => (ReqRead.Kernel.atom hd Q ε h p x w)
local notation "O₀" => (others hd Q ε h p x w η a α₀)
local notation "T₀" => (tilt hd Q ε h x)
variable (D : Finset (ReqRole.Atom d x.t)) (R : ReqRole.Atom d x.t → ReqRole.Atom d x.t → Prop)
  (W A : ReqRole.Atom d x.t → ℝ)
  (S : Finset (CanonComp d x.t)) (z : CanonComp d x.t → Pick d x.t)
local notation "U₁" => (fun γ => primary (Pick.owner (z γ)))
local notation "X₁" => (fun γ => O₀ γ (z γ))

local notation "s₀" => (D0.small hd ε)
local notation "TF" => (terminalCoeff hd Q ε h p x w η a α₀)
local notation "L₁" => (fun γ => K₀ (Pick.entry (z γ)))
local notation "K₁" => (fun r => Real.exp (3 * s₀) * ReqRead.Kernel.atomWeight hd ε r)
local notation "Z₁" => (fun P : ℕ => Real.exp (3 * σ₀ * (P:ℝ)))
local notation "AH₁" => (ReqWord.Actual L₀ p x w)
local notation "P₁" => (ReqWord.padB hd ε)
local notation "M₁" => (markPad hd ε)
local notation "H₁" => (fun γ => ReqRole.header (F₀ (Pick.home (z γ))))
local notation "D₁" => (fun γ => grades (Pick.home (z γ)))
local notation "W₁" => (fun P γ => X₁ γ * (T₀ (Pick.owner (z γ)) *
  Real.exp (ν₀ * (RowD.kappa (Prod.fst (Pick.row (z γ))):ℝ)) / Z₁ P))
local notation "E₁" => (fun I => List.prod (List.map (ReqWord.endFee hd ε h) (ReqLayout.back I)))
local notation "R₁" => (fun γ => A (U₁ γ) ≤ σ₀ * (1 + 2 * (M₁ (Pick.home (z γ)):ℝ) +
  (RowD.rho (Prod.fst (Pick.row (z γ))):ℝ)))
variable {γ γ' : CanonComp d x.t} {b c : Pick d x.t} {r : ReqRead.Kernel.Atom d}
  {j k l g : ℕ}

theorem forecast_actual (hz : P₀ γ b) (he : b.stop = none)
    (hr : K₀ b.entry = r) (hg : grades b.home = (k,l,g)) :
    AH₁ r.1.1 k l g b.home := by
  obtain ⟨c,hc,hi⟩ := hz.placed
  have hk : b.home.recd.base.tkind = .D := hz.kind _ hz.mem
  obtain ⟨hk',hl,hg⟩ := (show b.home.recd.base.kDeg = k ∧ b.home.recd.base.lCont = l ∧
      b.home.recd.base.Gst = g by simpa [grades] using hg)
  exact ⟨⟨c,hc,hi _ hz.mem⟩,by rw [hk]; decide,
    (terminal_channel hd Q ε h p x w η a v α₀ G hz he).1.symm.trans
      (congrArg (fun z => z.1.1) hr),hk',hl,hg⟩

theorem forecast_primary
    (hb : P₀ γ b) (hc : P₀ γ' c)
    (jb : b.stop = none ∧ b.row.1.ch = .fore)
    (jc : c.stop = none ∧ c.row.1.ch = .fore)
    (ab : AH₁ j k l g b.home) (ac : AH₁ j k l g c.home)
    (hr : K₀ b.entry = K₀ c.entry)
    (he : ReqRole.header (F₀ b.home) = ReqRole.header (F₀ c.home)) :
    primary b.owner = primary c.owner := by
  have ht : b.home.recd.base.tslot = c.home.recd.base.tslot :=
    congrArg ReqRole.Header.slot he
  have hρ : b.row.1.rho = c.row.1.rho := congrArg (fun y => y.2.2) hr
  have hbe := forecast_row hd Q ε h p x w η a v G hb jb
  have hce := forecast_row hd Q ε h p x w η a v G hc jc
  have hq : b.row = c.row := by
    rw [ab.mark,ht,hρ] at hbe
    rw [ac.mark] at hce
    exact hbe.trans hce.symm
  rw [← show F₀ b.home = b.owner from hb.canon _ hb.mem,
      ← show F₀ c.home = c.owner from hc.canon _ hc.mem]
  apply ab.primary_eq ac he
  rw [(single_role L₀ p (hb.terminal jb.1).1).2,(single_role L₀ p (hc.terminal jc.1).1).2,hq]

include hx in
theorem forecast_debt (hz : P₀ γ b)
    (hj : b.stop = none ∧ b.row.1.ch = .fore)
    (ha : AH₁ j k l g b.home) (hr : K₀ b.entry = r)
    (hn : A (primary b.owner) ≤ σ₀ * (1 + 2 * (M₁ b.home:ℝ) + b.row.1.rho)) :
    E₁ b.home * (T₀ b.owner * Real.exp (ν₀ * b.row.1.kappa) / Z₁ (P₁ k l g)) *
      Real.exp (A (primary b.owner)) ≤ K₁ r := by
  obtain ⟨hs,ht,hk⟩ := forecast_fields hd Q ε h p x w η a v G hz hj
  have hn' : (sites' L₀ x b.owner.core).card ≤ P₁ k l g + 2 + 4 := by
    have hh := ha.sites_le hd Q ε h p x w hx.1 (ha.long hd Q ε h p x w hx.1)
    rw [ReqWord.wins,(hz.terminal hj.1).1] at hh
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
      ReqWord.win,hs,Nat.zero_add] at hh
    rw [← show F₀ b.home = b.owner from hz.canon _ hz.mem]
    exact hh
  rw [markPad,ha.degree,ha.cont,ha.gap] at hn
  subst r
  dsimp only
  rw [(hz.terminal hj.1).1,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    ReqWord.endFee,ReqWord.miles,ht,Nat.add_zero,Nat.cast_ofNat,hk,ReqRead.Kernel.atomWeight,tilt]
  exact pay_real (D0.small_pos hd h).le (D0.tube_le_fine hd ε h)
    (D0.etaE_fine hd ε h (D0.tolerance hd ε h)) hn' hn
    (ReqRead.Kernel.radius_slack hd ε h) (D0.tube_pos hd ε h).le
    (mul_nonneg (cZ8_pos hd ε _).le (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))

include hx hw in
theorem forecast_cell (hn : ∀ y ∈ D, 0 ≤ W y)
    (hl : ∀ y, ∑ u ∈ D.filter (fun u => R u y), W u * Real.exp (A u) ≤ A y)
    (hz : ∀ γ ∈ S, P₀ γ (z γ))
    (hj : ∀ γ ∈ S, (z γ).stop = none ∧ (z γ).row.1.ch = .fore)
    (hc : ∀ γ ∈ S, Cluster.Linked adj (encode γ))
    (hdm : ∀ γ ∈ S, encode γ ⊆ D)
    (hr : ∀ γ ∈ S, ∀ u ∈ encode γ, ∀ y ∈ encode γ, sends u y → ScalarRole u → R u y)
    (hf : ∀ γ ∈ S, ∀ u ∈ γ.image Prod.fst, u ≠ (z γ).owner →
      T₀ u * W₀ ((z γ).part u) ≤ W (primary u))
    (hA : ∀ γ ∈ S, R₁ γ)
    (ha : ∀ γ ∈ S, AH₁ j k l g (z γ).home)
    (hk : ∀ γ ∈ S, L₁ γ = r) (he : ∀ γ ∈ S, ∀ β ∈ S, H₁ γ = H₁ β)
    (hne : S.Nonempty) :
    ∑ γ ∈ S, E₁ (z γ).home * W₁ (P₁ k l g) γ ≤ K₁ r := by
  obtain ⟨β,hβ⟩ := hne
  have hi (γ) (hγ : γ ∈ S) : U₁ γ = U₁ β :=
    forecast_primary hd Q ε h p x w η a v G (hz γ hγ) (hz β hβ) (hj γ hγ) (hj β hβ)
      (ha γ hγ) (ha β hβ) ((hk γ hγ).trans (hk β hβ).symm) (he γ hγ β hβ)
  have hsum := forecast_trees hd Q ε h p x w η a v G hx hw D R W A S z hn hl hz hj
    hc hdm hr hf (U₁ β) hi
  have hK : 0 ≤ K₁ r := mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have ht : (∑ γ ∈ S, X₁ γ) * (K₁ r / Real.exp (A (U₁ β))) ≤ K₁ r :=
    (mul_le_mul_of_nonneg_right hsum (div_nonneg hK (Real.exp_pos _).le)).trans_eq
      (mul_div_cancel₀ _ (Real.exp_pos _).ne')
  rw [sum_mul] at ht
  refine le_trans (sum_le_sum fun γ hγ => ?_) ht
  rw [← hi γ hγ]
  exact pay_factor (others_nn ..)
    (forecast_debt hd Q ε h p x w η a v G hx A (hz γ hγ) (hj γ hγ)
      (ha γ hγ) (hk γ hγ) (hA γ hγ))

include hx hw in
theorem forecast_grade (hn : ∀ y ∈ D, 0 ≤ W y)
    (hl : ∀ y, ∑ u ∈ D.filter (fun u => R u y), W u * Real.exp (A u) ≤ A y)
    (hz : ∀ γ ∈ S, P₀ γ (z γ))
    (hj : ∀ γ ∈ S, (z γ).stop = none ∧ (z γ).row.1.ch = .fore)
    (hc : ∀ γ ∈ S, Cluster.Linked adj (encode γ))
    (hdm : ∀ γ ∈ S, encode γ ⊆ D)
    (hr : ∀ γ ∈ S, ∀ u ∈ encode γ, ∀ y ∈ encode γ, sends u y → ScalarRole u → R u y)
    (hf : ∀ γ ∈ S, ∀ u ∈ γ.image Prod.fst, u ≠ (z γ).owner →
      T₀ u * W₀ ((z γ).part u) ≤ W (primary u))
    (hA : ∀ γ ∈ S, R₁ γ)
    (hs : SampleGood hd Q ε h p x η)
    (hk : ∀ γ ∈ S, L₁ γ = r) (he : ∀ γ ∈ S, D₁ γ = (k,l,g))
    (hne : S.Nonempty) :
    1 ≤ k ∧ ∑ γ ∈ S, TF γ (z γ) ≤
      K₁ r * (ReqWord.pref hd ε σ₀ * (ν₀ * ReqWord.degree hd ε h σ₀)^k *
        optLRate hd ε ^ l * Real.exp (-3*s₀*g)) := by
  have ha (γ) (hγ : γ ∈ S) := forecast_actual hd Q ε h p x w η a v G
    (hz γ hγ) (hj γ hγ).1 (hk γ hγ) (he γ hγ)
  obtain ⟨β,hβ⟩ := hne
  have ht := (ha β hβ).long hd Q ε h p x w hx.1
  have hK : 0 ≤ K₁ r := mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  refine ⟨((ha β hβ).profile hd Q ε h p x w hx.1).1,?_⟩
  have hW (γ) (_ : γ ∈ S) : 0 ≤ W₁ (P₁ k l g) γ :=
    mul_nonneg (others_nn ..) (div_nonneg
      (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (Real.exp_pos _).le)
  have hy := ReqWord.outer_weighted hd Q ε h p x w η a hx.1 ht
    (x.P.sdl_bareLive_of_live w hw) hs (D0.tube_le_fine hd ε h) S
    (fun γ => (z γ).home) (W₁ (P₁ k l g)) hW ha hK (by
      intro u hu
      have hT (γ) (hγ : γ ∈ S.filter (fun γ => H₁ γ = u)) := (mem_filter.mp hγ).1
      refine forecast_cell hd Q ε h p x w η a v G hx hw D R W A
        (S.filter (fun γ => H₁ γ = u)) z hn hl
        (fun γ hy => hz γ (hT γ hy)) (fun γ hy => hj γ (hT γ hy))
        (fun γ hy => hc γ (hT γ hy)) (fun γ hy => hdm γ (hT γ hy))
        (fun γ hy => hr γ (hT γ hy)) (fun γ hy => hf γ (hT γ hy))
        (fun γ hy => hA γ (hT γ hy)) (fun γ hy => ha γ (hT γ hy))
        (fun γ hy => hk γ (hT γ hy))
        (fun _ hy _ hz => (mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm) ?_
      obtain ⟨γ,hγ,e⟩ := mem_image.mp hu
      exact ⟨γ,mem_filter.mpr ⟨hγ,e⟩⟩)
  refine le_trans ?_ hy
  refine le_of_eq (sum_congr rfl fun γ _ => ?_)
  exact shift_eq _ _ _ _ _ _ (Real.exp_pos _)

def forePrice := Real.exp (3 * s₀) * gradesPrice hd ε h

theorem forePrice_nn : 0 ≤ forePrice hd ε h :=
  mul_nonneg (Real.exp_pos _).le (gradesPrice_nn hd ε h)

include hx hw in
theorem fore_budget (hn : ∀ y ∈ D, 0 ≤ W y)
    (hl : ∀ y, ∑ u ∈ D.filter (fun u => R u y), W u * Real.exp (A u) ≤ A y)
    (hz : ∀ γ ∈ S, P₀ γ (z γ))
    (hj : ∀ γ ∈ S, (z γ).stop = none ∧ (z γ).row.1.ch = .fore)
    (hc : ∀ γ ∈ S, Cluster.Linked adj (encode γ))
    (hdm : ∀ γ ∈ S, encode γ ⊆ D)
    (hr : ∀ γ ∈ S, ∀ u ∈ encode γ, ∀ y ∈ encode γ, sends u y → ScalarRole u → R u y)
    (hf : ∀ γ ∈ S, ∀ u ∈ γ.image Prod.fst, u ≠ (z γ).owner →
      T₀ u * W₀ ((z γ).part u) ≤ W (primary u))
    (hA : ∀ γ ∈ S, R₁ γ)
    (hs : SampleGood hd Q ε h p x η)
    (ht : ν₀ * ReqWord.degree hd ε h σ₀ ≤ 1/2) :
    ForeBudget hd Q ε h p x w η a α₀ S z (forePrice hd ε h * ν₀) := by
  intro r _
  let T := S.filter fun γ => L₁ γ = r
  have hK : 0 ≤ K₁ r := mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have hy := grades_sum hd ε h T D₁ (fun γ => TF γ (z γ)) ht hK (by
    rintro ⟨k,l,g⟩ hu
    let U := T.filter fun γ => D₁ γ = (k,l,g)
    have hT (γ) (hγ : γ ∈ U) : γ ∈ T := (mem_filter.mp hγ).1
    have hS (γ) (hγ : γ ∈ U) : γ ∈ S := (mem_filter.mp (hT γ hγ)).1
    refine forecast_grade hd Q ε h p x w η a v G hx hw D R W A U z hn hl
      (fun γ hy => hz γ (hS γ hy)) (fun γ hy => hj γ (hS γ hy))
      (fun γ hy => hc γ (hS γ hy)) (fun γ hy => hdm γ (hS γ hy))
      (fun γ hy => hr γ (hS γ hy)) (fun γ hy => hf γ (hS γ hy))
      (fun γ hy => hA γ (hS γ hy)) hs
      (fun γ hy => (mem_filter.mp (hT γ hy)).2) (fun _ hy => (mem_filter.mp hy).2) ?_
    obtain ⟨γ,hγ,e⟩ := mem_image.mp hu
    exact ⟨γ,mem_filter.mpr ⟨hγ,e⟩⟩)
  exact hy.trans_eq (by unfold forePrice; ring)
end CritFPTAS.CA1V2J.P16.P16K3.ReqDark
end
