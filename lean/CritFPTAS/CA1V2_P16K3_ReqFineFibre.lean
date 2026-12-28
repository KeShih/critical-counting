import CritFPTAS.CA1V2_P16K3_ReqFineLocal
import CritFPTAS.CA1V2_P16K3_ReqWordHigh

/-! Fibre weights of the two terminal roles. Once the clipped row and
geometric mode are fixed, a primary pays one history and a secondary
is determined by its mark, span and row. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqFine
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words SCProb Predict P16 P16K
open altAgy altAgy.W2 altAgyR2 ConcreteD ReqRead
open ReqRole (Atom Mode)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
variable {d m t : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
local notation "s₀" => (D0.small hd ε)
local notation "σ₀" => (s₀ / 65536)
local notation "β₀" => (D0.beta hd ε)
local notation "ν₀" => (D0.tube hd ε h)
local notation "ρ₀" => (ReqRead.rate hd ε h)
local notation "B₀" => (max (4:ℝ) (altCore.cperm hd ε h))
local notation "D₀" => (ReqWord.degree hd ε h σ₀)
local notation "P₀" => (ReqWord.pref hd ε σ₀)
local notation "L₀" => (plan hd Q ε h)
local notation "α₀" => (D0.Link.alpha hd ε h)
local notation "Y₀" => (Readers.atTail L₀ p x η a (Prod.snd (Prod.snd (Prod.snd (P8.basePoint L₀ p x)))))
local notation "R₁" => (ReqWord.spin L₀ p x w Y₀)
local notation "F₀" => (canonPart L₀ p)
local notation "R₀" => (rates hd ε h)
local notation "A₀" => (ReqWord.Actual L₀ p x w)
local notation "U₀" => (linePrice hd Q ε h p x w η)
local notation "μ₀" => (μ hd ε h)
local notation "V₀" => (vtx hd Q ε h p x w η)
local notation "C₀" => (C0 hd ε h)
local notation "Q₀" => (D8.placements L₀ p x w)
local notation "W₀" => (ReqWord.primary hd ε h)

local notation "P₁" => (ReqStop.highPrefix hd Q ε h p x w η α₀)

def wordFee (I : Part d x.t) :=
  Real.exp 1 * B₀ ^ I.recd.base.kDeg * (W₀ I.recd.base.kDeg
    I.recd.base.lCont I.recd.base.Gst * R₁ I * P₁ I)

local notation "B₁" => (wordFee hd Q ε h p x w η a)

theorem wordFee_nn (I : Part d x.t) : 0 ≤ B₁ I :=
  mul_nonneg (mul_nonneg (Real.exp_pos _).le
    (pow_nonneg (le_max_of_le_left (by norm_num : (0:ℝ) ≤ 4)) _))
    (mul_nonneg (mul_nonneg (ReqWord.primary_nn ..) (norm_nonneg _)) (ReqStop.highPrefix_nn ..))

def rolePriceHigh (I : Part d x.t) (z : Atom d x.t) :=
  packed hd ε h (B₁ I) U₀ z
local notation "H₁" => (rolePriceHigh hd Q ε h p x w η a)

theorem rolePriceHigh_nn (I : Part d x.t) (z : Atom d x.t) : 0 ≤ H₁ I z :=
  packed_nn hd ε h (wordFee_nn hd Q ε h p x w η a I)
    (linePrice_nn hd Q ε h p x w η) z

theorem primary_sum (hr : 1 ≤ p.R)
    (hw : (x.P.bareRun w).isSome) (hs : SampleGood hd Q ε h p x η)
    (S : Finset (Atom d x.t)) (f : Atom d x.t → Part d x.t) (j k l G : ℕ)
    (q : D4.Inc d) (hS : ∀ z ∈ S, A₀ j k l G (f z))
    (hpri : ∀ z ∈ S, z = ReqRole.primary (F₀ (f z)))
    (hrow : ∀ z ∈ S, z.row = some q) (hne : S.Nonempty) :
    (∑ z ∈ S, B₁ (f z)) ≤ Real.exp 1 * B₀^k *
      (P₀ * (ν₀ * D₀)^k * optLRate hd ε ^ l * Real.exp (-3*s₀*G)) := by
  obtain ⟨u,hu⟩ := hne
  have ht := (hS u hu).long hd Q ε h p x w hr
  have hi : Set.InjOn (fun z => ReqRole.primary (F₀ (f z))) (S : Set (Atom d x.t)) := by
    intro z hz r hr' he
    exact (hpri z hz).trans (he.trans (hpri r hr').symm)
  have he : ∀ y ∈ S, ∀ z ∈ S, ReqRole.header (F₀ (f y)) = ReqRole.header (F₀ (f z)) →
      (ReqRole.primary (F₀ (f y))).row = (ReqRole.primary (F₀ (f z))).row := by
    intro y hy z hz _
    rw [← hpri y hy, ← hpri z hz,hrow y hy,hrow z hz]
  have hword : (∑ z ∈ S, W₀ k l G * R₁ (f z) * P₁ (f z)) ≤
      P₀ * (ν₀ * D₀)^k * optLRate hd ε ^ l * Real.exp (-3*s₀*G) := by
    exact ReqWord.high_primary_sum hd Q ε h p x w Y₀ η hr ht hw hs
        (D0.tube_le_fine hd ε h) S f hS hi he
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hword (mul_nonneg
    (Real.exp_pos _).le (pow_nonneg (le_max_of_le_left (by norm_num : (0:ℝ) ≤ 4)) _)))
  rw [mul_sum]
  refine sum_congr rfl fun z hz => ?_
  rw [wordFee,(hS z hz).degree,(hS z hz).cont,(hS z hz).gap]

theorem fibreHigh (hr : 1 ≤ p.R)
    (hw : (x.P.bareRun w).isSome) (hs : SampleGood hd Q ε h p x η)
    (S : Finset (Atom d x.t)) (f : Atom d x.t → Part d x.t)
    (j : ℕ) (q : D4.Inc d) (M : Mode)
    (hactual : ∀ z ∈ S, ∃ c ∈ Q₀, f z ∈ c ∧ (f z).recd.base.tkind ≠ .wall ∧
      z ∈ ReqRole.atoms (F₀ (f z)))
    (hmark : ∀ z ∈ S, z.mark = j) (hrow : ∀ z ∈ S, z.row = some q)
    (hm : ∀ z ∈ S, ReqRole.mode z q (f z).recd.base.kDeg
      (f z).recd.base.lCont (f z).recd.base.Gst = M) :
    ∑ z ∈ S, H₁ (f z) z ≤
      C₀ * localPrice hd ε h M * μ₀ (ReqRole.core q) * V₀ (ReqRole.core q) := by
  change _ ≤ C₀ * localPrice hd ε h M * μ₀ q * V₀ q
  rcases S.eq_empty_or_nonempty with hnil|hne
  · rw [hnil,sum_empty]
    exact mul_nonneg (mul_nonneg (mul_nonneg (C0_nn hd ε h)
      (localPrice_nn hd ε h M)) (μ_nn ..)) (vtx_nn ..)
  obtain ⟨z₀,hz₀⟩ := hne
  have hH (z) (hz : z ∈ S) : z.span = M.H := congrArg Mode.H (hm z hz)
  have code (z) (hz : z ∈ S) :
      M.code = if z.hdr.isSome then ReqSeries.primary (f z).recd.base.kDeg
        (f z).recd.base.lCont (f z).recd.base.Gst (leg q) (win q) (dep q)
        else ReqSeries.secondary z.span (leg q) (win q) (dep q) := by
    rw [← hm z hz]
    by_cases hf : q.1.ch = .fore <;> simp only [ReqRole.mode,leg,win,dep,hf,
      if_true,if_false]
  by_cases h₀ : z₀.hdr.isSome
  · have actual (z) (hz : z ∈ S) :
        A₀ j (f z).recd.base.kDeg (f z).recd.base.lCont (f z).recd.base.Gst (f z) := by
      obtain ⟨c,hc,hi,hw',hmem⟩ := hactual z hz
      exact ⟨⟨c,hc,hi⟩,hw',(ReqRole.mark_eq hmem).symm.trans (hmark z hz),rfl,rfl,rfl⟩
    let n := (f z₀).recd.base.kDeg - 1
    let l := (f z₀).recd.base.lCont
    let G := (f z₀).recd.base.Gst
    have hcode : M.code = Sum.inl (n,l,G,leg q,win q,dep q) := by
      rw [code z₀ hz₀,if_pos h₀,ReqSeries.primary]
    have fields (z) (hz : z ∈ S) :
        A₀ j (n+1) l G (f z) ∧ z = ReqRole.primary (F₀ (f z)) := by
      have hmass := code z hz
      rw [hcode] at hmass
      split at hmass
      · rename_i hh
        simp only [ReqSeries.primary,Sum.inl.injEq,Prod.mk.injEq] at hmass
        have ha := actual z hz
        have hk := (ha.profile hd Q ε h p x w hr).1
        have hsub : n = (f z).recd.base.kDeg - 1 := hmass.1
        refine ⟨⟨ha.placed,ha.free,ha.mark,by omega,hmass.2.1.symm,hmass.2.2.1.symm⟩,?_⟩
        obtain ⟨_,_,_,_,hu⟩ := hactual z hz
        rcases ReqRole.mem_atoms.mp hu with hf|⟨r,_,hr'⟩
        · exact hf
        · rw [← hr'] at hh
          simp [ReqRole.secondary] at hh
      · simp [ReqSeries.secondary] at hmass
    have hsum := primary_sum hd Q ε h p x w η a hr hw hs S f j (n+1) l G q
      (fun z hz => (fields z hz).1) (fun z hz => (fields z hz).2) hrow ⟨z₀,hz₀⟩
    have hn : 0 ≤ Real.exp (2*s₀*M.H) / Real.sqrt ν₀ := by positivity
    have hq := linePrice_nn hd Q ε h p x w η M.H q
    rw [localPrice,hcode]
    refine le_trans ?_ (primary_le hd Q ε h p x w η n l G M.H q)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hsum hn) hq)
    rw [sum_mul,sum_mul]
    refine sum_le_sum fun z hz => ?_
    rw [rolePriceHigh,packed,hrow z hz,hH z hz]
    have hdr : z.hdr = some (ReqRole.header (F₀ (f z))) :=
      congrArg Atom.hdr (fields z hz).2
    rw [hdr]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (one_first hd ε h M.H (ReqRole.header (F₀ (f z))).kind) (wordFee_nn ..)) hq
  · have hcode : M.code = Sum.inr (M.H,leg q,win q,dep q) := by
      rw [code z₀ hz₀,if_neg h₀,hH z₀ hz₀,ReqSeries.secondary]
    have hn (z) (hz : z ∈ S) : z.hdr = none := by
      cases hs' : z.hdr with
      | none => rfl
      | some b =>
        have hmass := code z hz
        rw [hcode,if_pos (show z.hdr.isSome by simp [hs'])] at hmass
        simp [ReqSeries.primary] at hmass
    have he (z) (hz : z ∈ S) : z = ⟨j,M.H,some q,none⟩ := by
      rw [← hmark z hz, ← hH z hz, ← hrow z hz, ← hn z hz]
    have hsing : S = {z₀} := by
      ext z
      rw [mem_singleton]
      exact ⟨fun hz => (he z hz).trans (he z₀ hz₀).symm,fun h => h.symm ▸ hz₀⟩
    rw [localPrice,hcode,hsing,sum_singleton,rolePriceHigh,packed,hrow z₀ hz₀,hn z₀ hz₀,hH z₀ hz₀]
    exact secondary_le hd Q ε h p x w η M.H q

variable (v : ℂ) {c : List (Part d x.t)} {I : Part d x.t}

theorem split_priceHigh (hx : OK (L₀).K ε p x) (hw : (x.P.bareRun w).isSome)
    (hs : SampleGood hd Q ε h p x η) (hc : c ∈ Q₀) (hI : I ∈ c)
    (hfree : I.recd.base.tkind ≠ .wall)
    (hp : partW hd Q ε h p x w η a v (ReqStop.charge hd Q ε h p x w η α₀) (F₀ I) ≠ 0) :
    let u := F₀ I
    Real.exp 1 * B₀ ^ degTotal u.core.intrinsic * ReqDark.tilt hd Q ε h x u *
      (baseOuter hd Q ε h p x w η a I * ReqStop.highPrefix hd Q ε h p x w η α₀ I *
        terminalProduct hd Q ε h p x w η α₀ ∅ none I) *
      (∏ z ∈ ReqRole.atoms u, Real.exp (2 * σ₀ * (ReqRole.g L₀ z).card)) ≤
    ∏ z ∈ ReqRole.atoms u, H₁ I z := by
  dsimp only
  have ha : A₀ I.recd.base.tmark I.recd.base.kDeg
      I.recd.base.lCont I.recd.base.Gst I := ⟨⟨c,hc,hI⟩,hfree,rfl,rfl,rfl,rfl⟩
  have ht := ha.long hd Q ε h p x w hx.1
  have hσ := ha.tilt hd Q ε h p x w hx.1 ht (D0.etaE_fine hd ε h (D0.tolerance hd ε h))
  have hB := ha.base_outer hd Q ε h p x w η a hx.1 ht
  have hT := terminal_price hd Q ε h p x w η a v hx.1 (by omega) hw hs hc hI hp
  have hdc := ((of_decide_eq_true (List.mem_filter.mp hc).2).resolve_left
    (List.ne_nil_of_mem hI)).1
  have he : degTotal (F₀ I).core.intrinsic = I.recd.base.kDeg :=
    (ha.bounds hd Q ε h p x w hx.1 ht).1
  have hw₀ : 0 ≤ ((ReqLayout.back I).map (winFee hd ε)).prod := by
    rw [← List.ofFn_getElem_eq_map,Fin.prod_ofFn]
    exact prod_nonneg fun _ _ => (Real.exp_pos _).le
  rw [he]
  refine le_trans ?_ (packed_prod hd ε h (B₁ I) U₀ (F₀ I)
    (mt (ReqRole.back_empty hdc hI).mp hfree)
    (ReqRole.back_len hdc hI) (ReqRole.len_two hdc hI)).symm.le
  exact combine_prices
    (mul_nonneg (Real.exp_pos _).le (pow_nonneg
      (le_max_of_le_left (by norm_num : (0:ℝ) ≤ 4)) _))
    (baseOuter_nn ..) (ReqStop.highPrefix_nn ..) (terminalProduct_nn ..) hw₀
    (mul_nonneg (ReqWord.primary_nn ..) (norm_nonneg _)) hσ hB hT rfl

end CritFPTAS.CA1V2J.P16.P16K3.ReqFine
end
