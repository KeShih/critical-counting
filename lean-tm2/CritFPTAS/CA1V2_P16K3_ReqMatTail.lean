import CritFPTAS.CA1V2_P16K3_ReqRoleMeasured
import CritFPTAS.CA1V2_P16K3_ReqRoleFibreSum
import CritFPTAS.CA1V2_P16K3_ReqRoleTails

/-! The marked matrix vertex is paid separately. There is one slot for each
remaining matrix vertex. Neither the header nor the weight of the marked vertex
enters their product. A cycle of length two is allowed. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRole.MatTail
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 P16K
open SCGen D0.Time ArrowForest ReqLand P16K2Skeptic.DartCX altAgy altAgy.W2
open Mode Fibre
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 4096

variable {d m k t : ℕ} {P : ReqSeries.Rates} {X : Type}

def put (z : X) (u : Fin k → X) : Fin (k+1) → X := Fin.cons z u

theorem put_inj (z : X) : Function.Injective (put (k := k) z) := by
  intro a b hab
  refine Classical.byContradiction fun hn => hn ?_
  funext i
  simpa [put] using congrFun hab i.succ

def badge (M : Mode) : Coupon :=
  ⟨M, some (.main M.outLen,false), some (.main M.outLen,false), none⟩
theorem badge_valid {M : Mode} (hM : M.Valid P) : (badge M).Valid P := by
  have hm : M.outLen ≤ M.R := by
    unfold Mode.outLen
    split <;> omega
  have he : Coupon.Allowed P M (some (.main M.outLen,false)) := by
    intro e he
    cases he
    exact ⟨mem_product.mpr ⟨mem_union_left _ (mem_union_left _
      (mem_image.mpr ⟨M.outLen,mem_range.mpr (Nat.lt_succ_of_le
        (hm.trans hM.2.2.1.le)),rfl⟩)),mem_univ _⟩,hm⟩
  exact ⟨hM,he,he,fun _ h => nomatch h⟩

def token (f : Atom d t → Part d t) (a : Atom d t) : Coupon :=
  badge ((a.row.map (recordedMode f a)).getD
    ⟨ReqSeries.primary 1 0 0 0 0 0,0,0,0,0,0,.mat,none,(0,0)⟩)

def fee (P : ReqSeries.Rates) (ν : ℝ) (M : Mode) :=
  Real.exp (P.σ * (ReqSeries.X P M.code : ℝ)) * M.columnFee P ν

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)
  (a : D7.Cover (plan hd Q ε h) p x)
  (hx : OK (plan hd Q ε h).K ε p x) (hw : x.P.live w)
local notation "L₀" => (plan hd Q ε h)
local notation "ρ₀" => (ReqFine.μ hd ε h)
local notation "V₀" => (ReqFine.vtx hd Q ε h p x w η)
local notation "β₀" => (D0.beta hd ε)
local notation "K₀" => (geomPrice hd ε h)

def Visit (z : D4.Inc d) (u : Fin k → Atom d x.t) : Prop :=
  ∃ (γ : CanonComp d x.t) (b : Atom d x.t) (q : Fin (k+1) → D4.Inc d),
    ReqSelf.goodSelf hd Q ε h p x w η γ ∧
    (∃ (v : ℂ) (H : Fin (x.t+1) → ℝ) (E : P7.Entry d → CanonPart d x.t → ℝ),
      compWeight (ReqRead.partW hd Q ε h p x w η a v H) E γ ≠ 0) ∧
    core (q 0) = z ∧
    ∀ i, put b u i ∈ encode γ ∧ (put b u i).row = some (q i) ∧
      (q i).1.ch = .mat ∧ sends (put b u i) (put b u (ArrowForest.step 0 i))

local notation "R₀" => (Visit hd Q ε h p x w η a)

variable {z : D4.Inc d} {u : Fin k → Atom d x.t}
  {f : Atom d x.t → Part d x.t} {U : Finset (D4.Inc d)} {q₀ : ↥U}
  {ℓ : Fin k → ↥U} {N : Finset (Fin k → Atom d x.t)}
  {c : Fin k → Coupon} {B ν : ℝ} {W : Atom d x.t → ℝ}

theorem Visit.row (hv : R₀ z u) (i : Fin k) :
    ∃ q, (u i).row = some q ∧ q.1.ch = .mat := by
  obtain ⟨_,_,q,_,_,_,hq⟩ := hv
  exact ⟨q i.succ,by simpa [put] using (hq i.succ).2.1,(hq i.succ).2.2.1⟩

include hx hw

theorem Visit.shape (hv : R₀ z u) : ∃ M : Mode, M.Shape L₀ x w z := by
  obtain ⟨γ,b,q,hg,⟨v,H,E,hw'⟩,rfl,hq⟩ := hv
  have hs := encoded_supported hd Q ε h p x w η hx hw hg hw' (hq 0).1 (hq 0).2.1
  obtain ⟨j,_,_,hj⟩ := real_rep hd Q ε h x w η hx hw hg
  have ha := (hq 0).1
  unfold encode at ha
  rw [← hj] at ha
  obtain ⟨I,hi,hai⟩ := ungroup ha
  exact ⟨_,mode_shape 1 0 0 hx.1 (P16K.P1.g_two hd Q ε h)
      (List.get_mem (D8.placements L₀ p x w) j.1) hi hai (hq 0).2.1 hs⟩

/-- The last sender sees the same fixed receiving port for all root histories. -/
theorem Visit.sample {M : Mode} (hr : M.Shape L₀ x w q₀.val)
    (hv : R₀ q₀.val u) (hk : 1 ≤ k) (ht : ∀ i, token f (u i) = c i)
    (hl : Matches u ℓ) :
    ∃ y, Sample L₀ x w (put (badge M) c) 0 False y
      (fun i => (put q₀ ℓ i).val) ∧ ∀ i, (put q₀ ℓ i).val.1.ch = .mat := by
  obtain ⟨γ,b,q,hg,⟨v,H,E,hw'⟩,hz,hq⟩ := hv
  have he (i) : core (q i) = (put q₀ ℓ i).val := by
    cases i using Fin.cases with
    | zero => simpa [put] using hz
    | succ i =>
      obtain ⟨y,hy,hey⟩ := hl i
      have hh : (u i).row = some (q i.succ) := by simpa [put] using (hq i.succ).2.1
      rw [Option.some.inj (hy.symm.trans hh)] at hey
      simpa [put] using hey
  have hs (i) := encoded_supported hd Q ε h p x w η hx hw hg hw' (hq i).1 (hq i).2.1
  have hc (i) : (put q₀ ℓ i).val.1.ch = .mat := by
    rw [← he i]
    exact (hq i).2.2.1
  let C := put (badge M) c
  have hC (i) : C i = badge (C i).M := by
    cases i using Fin.cases with
    | zero => simp [C,put,badge]
    | succ i => simp [C,put,← ht i,token,badge]
  have hm (i) : (C i).M.Shape L₀ x w (put q₀ ℓ i).val := by
    cases i using Fin.cases with
    | zero => simpa [C,put,badge] using hr
    | succ i =>
      obtain ⟨j,_,_,hj⟩ := real_rep hd Q ε h x w η hx hw hg
      have ha := (hq i.succ).1
      unfold encode at ha
      rw [← hj] at ha
      obtain ⟨I,hi,hai⟩ := ungroup ha
      rw [← he i.succ]
      have hh : (u i).row = some (q i.succ) := by simpa [put] using (hq i.succ).2.1
      have hM : (C i.succ).M = recordedMode f (u i) (q i.succ) := by
        simp [C,put,← ht i,token,hh,badge]
      rw [hM]
      exact mode_shape _ _ _ hx.1 (P16K.P1.g_two hd Q ε h)
        (List.get_mem (D8.placements L₀ p x w) j.1) hi hai (hq i.succ).2.1 (hs _)
  refine ⟨put b u,⟨?_,hm,?_,False.elim,?_,Or.inr (.inr ⟨hk,fun i _ => hc i⟩)⟩,hc⟩
  · intro i
    rw [← he i]
    exact core_supported (hs i)
  · intro i _
    let j := ArrowForest.step 0 i
    obtain ⟨z,hz⟩ := encoded_socket hd Q ε h p x w η hx hw hg (hq i).1 (hq j).1
      (hq i).2.2.2 (hq i).2.1 (hq j).2.1
    have hz' := core_route hz
    rw [he i,he j] at hz'
    have hmat := ((hm i).ch.symm.trans (hc i))
    have heq := ((hm i).route_matrix (hm j) hz' hmat).2.1
    have hp : port C 0 i = z := by
      rw [heq,port,Coupon.sock]
      split <;> rw [hC (ArrowForest.step 0 i)] <;> rfl
    rw [hp]
    exact hz'
  · intro i hi
    exact (not_lt_of_ge (Fin.zero_le i) hi).elim

theorem Visit.entry (hv : R₀ q₀.val u) (ht : ∀ i, token f (u i) = c i)
    (hl : Matches u ℓ) (i : Fin k) :
    let q := rewire (ℓ i).val (put q₀ ℓ (ArrowForest.step 0 i.succ)).val false
    (u i).mark = (ℓ i).val.2.wd ∧ (u i).row = some q ∧ q.1.ch = .mat ∧
      core q = (ℓ i).val ∧ recordedMode f (u i) q = (c i).M := by
  obtain ⟨γ,b,q,hg,_,hz,hq⟩ := hv
  have he (j) : core (q j) = (put q₀ ℓ j).val := by
    cases j using Fin.cases with
    | zero => simpa [put] using hz
    | succ j =>
      obtain ⟨y,hy,hey⟩ := hl j
      have hh : (u j).row = some (q j.succ) := by simpa [put] using (hq j.succ).2.1
      rw [Option.some.inj (hy.symm.trans hh)] at hey
      simpa [put] using hey
  have hh : (u i).row = some (q i.succ) := by simpa [put] using (hq i.succ).2.1
  have hℓ : core (q i.succ) = (ℓ i).val := by simpa [put] using he i.succ
  have hm : (ℓ i).val.1.ch = .mat := by rw [← hℓ]; exact (hq i.succ).2.2.1
  have hr := wired_eq hd Q ε h p x w η hx hw hg (hq i.succ).1
    (hq (ArrowForest.step 0 i.succ)).1 (hq i.succ).2.1 (hq _).2.1 (fun _ => (hq i.succ).2.2.2)
  rw [hℓ,he (ArrowForest.step 0 i.succ)] at hr
  have hrow : rewire (ℓ i).val (put q₀ ℓ (ArrowForest.step 0 i.succ)).val false = q i.succ := by
    simpa [rewire,hm] using hr.symm
  dsimp only
  rw [hrow]
  refine ⟨?_,hh,(hq i.succ).2.2.1,hℓ,?_⟩
  · rw [← hℓ]
    change (u i).mark = (q i.succ).2.wd
    simpa [put] using (wd_eq hd Q ε h p x w η hx hw hg (hq i.succ).1 (hq i.succ).2.1).symm
  · simp [← ht i,token,hh,badge]

omit hx hw in
theorem cost_eq {M : Mode} {μ : Fin (k+1) → ↥U → ℝ}
    {y : Fin (k+1) → Atom d x.t}
    (hy : Sample L₀ x w (put (badge M) c) 0 False y (fun i => (put q₀ ℓ i).val))
    (hc : ∀ i, (put q₀ ℓ i).val.1.ch = .mat)
    (he : ∀ i, ρ₀ (put q₀ ℓ i).val = μ i (put q₀ ℓ i)) :
    ArrowForest.cost ((diagram L₀ x w (put (badge M) c) 0 μ V₀).pin 0 q₀) (put q₀ ℓ) =
      ∏ i, ρ₀ (ℓ i).val := by
  let C := put (badge M) c
  let J := diagram L₀ x w C 0 μ V₀
  let r := put q₀ ℓ
  have hpos (i) : 0 < μ i (r i) := by
    rw [← he i,ReqFine.μ,hc]
    simp only [reduceCtorEq,if_false]
    have hdp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
    positivity
  have hA (i) : J.A i (r i) (r (J.π i)) = 1 := by
    have hn : (C i).M.ch ≠ .fore := by
      rw [← (hy.shape i).ch,hc]
      decide
    change Fibre.kernel L₀ x w C 0 μ V₀ i (r i) (r (ArrowForest.step 0 i)) = 1
    rw [Fibre.kernel,if_neg hn]
    rw [Mode.contact]
    exact if_pos ⟨hpos i,hpos _,(hy.route i hn).touch⟩
  change ArrowForest.cost (J.pin 0 q₀) r = _
  rw [ArrowForest.cost,Fin.prod_univ_succ]
  have h0 : (J.pin 0 q₀).μ 0 (r 0) = 1 := by simp [Diagram.pin,r,put]
  change (J.pin 0 q₀).μ 0 (r 0) * J.A 0 (r 0) (r (J.π 0)) *
    ∏ i : Fin k, (J.pin 0 q₀).μ i.succ (r i.succ) *
      J.A i.succ (r i.succ) (r (J.π i.succ)) = _
  rw [h0,hA,one_mul,one_mul]
  refine prod_congr rfl fun i _ => ?_
  rw [hA,mul_one]
  change Function.update μ 0 (Pi.single q₀ 1) i.succ (put q₀ ℓ i.succ) = _
  rw [Function.update_of_ne (Fin.succ_ne_zero i),← he]
  simp [put]

theorem labels_le (hk : 1 ≤ k) (ht : 1 ≤ x.t)
    (hU : ∀ q ∈ U, q.1.pos < x.t) (hfix : ∀ q ∈ U, core q = q)
    (hv : ∀ u ∈ N, R₀ q₀.val u) (hc : ∀ u ∈ N, ∀ i, token f (u i) = c i)
    (hne : N.Nonempty) :
    ∑ ℓ ∈ labels N U, ∏ i, ρ₀ (ℓ i).val ≤
      K₀ ^ k * Real.exp (-(64 * β₀) * (∑ i, ((c i).M.m:ℝ))) := by
  obtain ⟨u,hu⟩ := hne
  obtain ⟨M,hm⟩ := Visit.shape hd Q ε h p x w η a hx hw (hv u hu)
  let C := put (badge M) c
  let S := (labels N U).image (put q₀)
  have hs (r) (hr : r ∈ S) :
      ∃ y, Sample L₀ x w C 0 False y (fun i => (r i).val) := by
    obtain ⟨ℓ,hℓ,rfl⟩ := mem_image.mp hr
    obtain ⟨v,hv',he⟩ := mem_labels.mp hℓ
    obtain ⟨y,hy,_⟩ := Visit.sample hd Q ε h p x w η a hx hw hm
      (hv v hv') hk (hc v hv') he
    exact ⟨y,hy⟩
  obtain ⟨μ,hμ,hg⟩ := measured_g6_pin hd Q ε h p x w η a ht
    (x.P.sdl_bareLive_of_live w hw) hU hfix (C := C) (need := False) S hs hk q₀
  have ht' : (∑ i ∈ univ.erase 0, ((C i).M.m:ℝ)) = ∑ i, ((c i).M.m:ℝ) := by
    apply add_left_cancel (a := ((C 0).M.m:ℝ))
    rw [add_sum_erase _ (fun i => ((C i).M.m:ℝ)) (mem_univ (0 : Fin (k+1))),Fin.sum_univ_succ]
    simp [C,put]
  rw [ht'] at hg
  unfold S at hg
  rw [sum_image (put_inj q₀).injOn] at hg
  refine le_trans (le_of_eq (sum_congr rfl ?_)) hg
  intro ℓ hℓ
  obtain ⟨v,hv',he⟩ := mem_labels.mp hℓ
  obtain ⟨y,hy,hch⟩ := Visit.sample hd Q ε h p x w η a hx hw hm
    (hv v hv') hk (hc v hv') he
  exact (cost_eq hd Q ε h p x w η hy hch
    fun i => (hμ _ (mem_image_of_mem (put q₀) hℓ) i).2).symm

/-- The price input is local to one column with fixed mark, incidence and mode. -/
structure Columns (D : Finset (Atom d x.t)) (f : Atom d x.t → Part d x.t)
    (W : Atom d x.t → ℝ) (P : ReqSeries.Rates) (ν B : ℝ) : Prop where
  nn : ∀ y ∈ D, 0 ≤ W y
  span : ∀ y ∈ D, ∀ q, y.row = some q → q.1.ch = .mat →
    y.span ≤ P.K * (f y).recd.base.kDeg + (f y).recd.base.lCont
  sum : ∀ S ⊆ D, ∀ j (q : D4.Inc d) M, q.1.ch = .mat →
    (∀ y ∈ S, y.mark = j) → (∀ y ∈ S, y.row = some q) →
    (∀ y ∈ S, recordedMode f y q = M) →
    ∑ y ∈ S, W y ≤ B * fee P ν M * ρ₀ (core q)

variable {D : Finset (Atom d x.t)}
  (hf : Columns hd ε h x D f W P ν B)

include hf

theorem valid (hv : R₀ z u) (hi : ∀ i, u i ∈ D) (i : Fin k) :
    (token f (u i)).Valid P := by
  obtain ⟨γ,b,q,hg,⟨v,H,E,hv'⟩,_,hq⟩ := hv
  have hh : (u i).row = some (q i.succ) := by simpa [put] using (hq i.succ).2.1
  have hu : u i ∈ encode γ := by simpa [put] using (hq i.succ).1
  have hs := encoded_supported hd Q ε h p x w η hx hw hg hv' hu hh
  obtain ⟨j,_,_,hj⟩ := real_rep hd Q ε h x w η hx hw hg
  unfold encode at hu
  rw [← hj] at hu
  obtain ⟨I,hI,hui⟩ := ungroup hu
  simp only [token,hh,Option.map_some,Option.getD_some]
  apply badge_valid
  exact mode_valid P _ _ _ hx.1 (P16K.P1.g_two hd Q ε h)
    (List.get_mem (D8.placements L₀ p x w) j.1) hI hui hh hs
    (fun _ => hf.span _ (hi i) _ hh (hq i.succ).2.2.1)

theorem project (hv : ∀ u ∈ N, R₀ q₀.val u) (hc : ∀ u ∈ N, ∀ i, token f (u i) = c i)
    (hi : ∀ u ∈ N, ∀ i, u i ∈ D)
    (hU : ∀ y ∈ D, ∀ q, y.row = some q → core q ∈ U) :
    ∑ u ∈ N, ∏ i, W (u i) ≤
      (∏ i, B * fee P ν (c i).M) * (∑ ℓ ∈ labels N U, ∏ i, ρ₀ (ℓ i).val) := by
  refine (label_products (U := U) ?_ W
    (fun u hu i => hf.nn _ (hi u hu i))).trans ?_
  · intro u hu
    choose q hq using fun i => Visit.row hd Q ε h p x w η a (hv u hu) i
    exact ⟨fun i => ⟨core (q i),hU _ (hi u hu i) _ (hq i).1⟩,
      fun i => ⟨q i,(hq i).1,rfl⟩⟩
  rw [mul_sum]
  refine sum_le_sum fun ℓ hℓ => ?_
  rw [← prod_mul_distrib]
  have ht (i) : entries N ℓ i ⊆ D := by
    intro y hy
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
    exact hi u (mem_filter.mp hu).1 i
  refine prod_le_prod₀ (fun i _ => sum_nonneg fun y hy => hf.nn _ (ht i hy)) ?_
  intro i _
  let q := rewire (ℓ i).val (put q₀ ℓ (ArrowForest.step 0 i.succ)).val false
  have hslot (y) (hy : y ∈ entries N ℓ i) :
      y.mark = (ℓ i).val.2.wd ∧ y.row = some q ∧ q.1.ch = .mat ∧
      core q = (ℓ i).val ∧ recordedMode f y q = (c i).M := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
    obtain ⟨hu,hm⟩ := mem_filter.mp hu
    exact Visit.entry hd Q ε h p x w η a hx hw (hv u hu) (hc u hu) hm i
  obtain ⟨u,hu,he⟩ := mem_labels.mp hℓ
  have ha : u i ∈ entries N ℓ i :=
    mem_image_of_mem (fun v => v i) (mem_filter.mpr ⟨hu,he⟩)
  have hb := hslot _ ha
  rw [← hb.2.2.2.1]
  exact hf.sum _ (ht i) _ _ _ hb.2.2.1 (fun y hy => (hslot y hy).1)
    (fun y hy => (hslot y hy).2.1) (fun y hy => (hslot y hy).2.2.2.2)

variable (hp : ReqSeries.Ready P) (hb : P.β = D0.beta hd ε) (hn : 0 ≤ ν) (hB : 0 ≤ B)
include hp hb hn hB

theorem coupon_sum (hk : 1 ≤ k) (ht : 1 ≤ x.t)
    (hU : ∀ q ∈ U, q.1.pos < x.t) (hfix : ∀ q ∈ U, core q = q)
    (hv : ∀ u ∈ N, R₀ q₀.val u) (hc : ∀ u ∈ N, ∀ i, token f (u i) = c i)
    (hi : ∀ u ∈ N, ∀ i, u i ∈ D) (hN : N.Nonempty)
    (hY : ∀ y ∈ D, ∀ q, y.row = some q → core q ∈ U) :
    ∑ u ∈ N, ∏ i, W (u i) ≤
      (B * K₀)^k * ∏ i, ReqSeries.price P ν (c i).M.code := by
  have hp' (i) : 0 ≤ fee P ν (c i).M := mul_nonneg (Real.exp_pos _).le
    (Mode.columnFee_nn hp hn _)
  refine (project hd Q ε h p x w η a hx hw hf hv hc hi hY).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (labels_le hd Q ε h p x w η a hx hw hk ht hU hfix hv hc hN)
    (prod_nonneg (fun i _ => mul_nonneg hB (hp' i)))).trans ?_
  obtain ⟨u,hu⟩ := hN
  have hh (i) : fee P ν (c i).M * Real.exp (-(64*β₀) * (c i).M.m) ≤
      ReqSeries.price P ν (c i).M.code := by
    obtain ⟨q,hq,hch⟩ := Visit.row hd Q ε h p x w η a (hv u hu) i
    have hne : q.1.ch ≠ .fore := by rw [hch]; decide
    have ht' : (c i).M = recordedMode f (u i) q := by
      simp [← hc u hu i,token,hq,badge]
    rw [ht',← hb]
    exact Mode.columnFee_le hp hn _ _ _ hne (hf.span _ (hi u hu i) _ hq hch)
  rw [Finset.mul_sum,Real.exp_sum,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
    mul_pow]
  have h' := prod_le_prod₀ (s := univ) (fun i _ =>
    mul_nonneg (hp' i) (Real.exp_pos _).le) (fun i _ => hh i)
  rw [prod_mul_distrib] at h'
  exact (le_of_eq (by ring : B^k * (∏ i, fee P ν (c i).M) *
    (K₀^k * ∏ i, Real.exp (-(64 * β₀) * ((c i).M.m:ℝ))) =
    B^k*K₀^k * ((∏ i, fee P ν (c i).M) *
      ∏ i, Real.exp (-(64 * β₀) * ((c i).M.m:ℝ))))).trans
        (mul_le_mul_of_nonneg_left h'
          (mul_nonneg (pow_nonneg hB _) (pow_nonneg (geomPrice_pos hd ε h).le _)))

variable (hD : ν * ReqSeries.Dstar P ≤ 1/2)
include hD

theorem words (hk : 1 ≤ k) (ht : 1 ≤ x.t)
    (hU : ∀ q ∈ U, q.1.pos < x.t) (hfix : ∀ q ∈ U, core q = q)
    (hv : ∀ u ∈ N, R₀ q₀.val u) (hi : ∀ u ∈ N, ∀ i, u i ∈ D)
    (hY : ∀ y ∈ D, ∀ q, y.row = some q → core q ∈ U) :
    ∑ u ∈ N, ∏ i, W (u i) ≤
      (Coupon.factor * (B * K₀) * ReqSeries.U P * Real.sqrt ν)^k := by
  let tok (u : Fin k → Atom d x.t) := fun i => token f (u i)
  have hh : ∀ c ∈ N.image tok, ∀ i, (c i).Valid P := by
    intro c hc i
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hc
    exact valid hd Q ε h p x w η a hx hw hf (hv u hu) (hi u hu) i
  rw [← sum_fiberwise_of_maps_to (g := tok) (t := N.image tok)
    (fun u hu => mem_image_of_mem tok hu)]
  refine le_trans ?_ (Coupon.tails hp hn hD _ hh (B * K₀)
    (mul_nonneg hB (geomPrice_pos hd ε h).le))
  refine sum_le_sum fun c hc => ?_
  obtain ⟨u,hu,hc⟩ := mem_image.mp hc
  exact coupon_sum hd Q ε h p x w η a hx hw hf hp hb hn hB hk ht hU hfix
    (fun _ hu => hv _ (mem_filter.mp hu).1)
    (fun _ hu => congrFun (mem_filter.mp hu).2)
    (fun _ hu => hi _ (mem_filter.mp hu).1) ⟨_,mem_filter.mpr ⟨hu,hc⟩⟩ hY

/-- Membership is witnessed by one actual directed cycle, rotated to the selected root.
Only the unordered set of the other vertices is charged. -/
def Realized (Y : Finset (Atom d x.t)) (z : D4.Inc d) : Prop :=
  ∃ k : ℕ, ∃ u : Fin k → Atom d x.t, 1 ≤ k ∧ Function.Injective u ∧
    univ.image u = Y ∧ R₀ z u

local notation "Y₀" => (Realized hd Q ε h p x w η a)

omit hx hw hf hp hb hn hB hD in
theorem Realized.size {Y : Finset (Atom d x.t)} (hy : Y₀ Y z)
    {n : ℕ} (he : Y.card = n) :
    1 ≤ n ∧ ∃ u : Fin n → Atom d x.t, Function.Injective u ∧ univ.image u = Y ∧ R₀ z u := by
  obtain ⟨k,u,hk,hi,rfl,hv⟩ := hy
  rw [card_image_of_injective _ hi,card_univ,Fintype.card_fin] at he
  subst n
  exact ⟨hk,u,hi,rfl,hv⟩

theorem bounded (ht : 1 ≤ x.t)
    (hU : ∀ q ∈ U, q.1.pos < x.t) (hfix : ∀ q ∈ U, core q = q)
    (hY : ∀ y ∈ D, ∀ q, y.row = some q → core q ∈ U)
    (hsmall : Coupon.factor * (B * K₀) * ReqSeries.U P * Real.sqrt ν ≤ 1/2)
    (T : Finset (Finset (Atom d x.t))) (hT : ∀ Y ∈ T, Y ⊆ D ∧ Y₀ Y q₀.val) :
    ∑ Y ∈ T, ∏ y ∈ Y, W y ≤ 1 := by
  have hz : 0 ≤ Coupon.factor * (B * K₀) * ReqSeries.U P * Real.sqrt ν := by
    have := ReqSeries.U_pos hp
    have := geomPrice_pos hd ε h
    unfold Coupon.factor
    positivity
  rw [← sum_fiberwise_of_maps_to (g := Finset.card) (t := T.image Finset.card)
    (fun Y hY => mem_image_of_mem _ hY)]
  refine Coupon.rings hz hsmall _ _ ?_
  intro k hk
  obtain ⟨Y,hYe,hYk⟩ := mem_image.mp hk
  obtain ⟨hk,v,_⟩ := Realized.size hd Q ε h p x w η a (hT Y hYe).2 hYk
  refine ⟨hk,?_⟩
  let S := T.filter fun X => X.card = k
  have hpick (X) : ∃ u : Fin k → Atom d x.t, X ∈ S →
      Function.Injective u ∧ univ.image u = X ∧ R₀ q₀.val u := by
    by_cases hX : X ∈ S
    · obtain ⟨hX',hxk⟩ := mem_filter.mp hX
      obtain ⟨u,hu⟩ := (Realized.size hd Q ε h p x w η a (hT X hX').2 hxk).2
      exact ⟨u,fun _ => hu⟩
    · exact ⟨v,fun h => (hX h).elim⟩
  choose r hr using hpick
  have hi : Set.InjOn r (↑S : Set _) := by
    intro X hx Y hy hxy
    rw [← (hr X hx).2.1,← (hr Y hy).2.1,hxy]
  have hv (u) (hu : u ∈ S.image r) : R₀ q₀.val u := by
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hu
    exact (hr _ hX).2.2
  have hi' (u) (hu : u ∈ S.image r) (i : Fin k) : u i ∈ D := by
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hu
    have hm : r X i ∈ univ.image (r X) := mem_image_of_mem (r X) (mem_univ i)
    rw [(hr X hX).2.1] at hm
    exact (hT X (mem_filter.mp hX).1).1 hm
  refine le_trans ?_ (words hd Q ε h p x w η a hx hw hf hp hb hn hB hD
    hk ht hU hfix hv hi' hY)
  rw [sum_image hi]
  refine le_of_eq (sum_congr rfl fun X hX => ?_)
  have h := prod_image (f := W) (s := univ) (hr X hX).1.injOn
  rw [(hr X hX).2.1] at h
  exact h

end CritFPTAS.CA1V2J.P16.P16K3.ReqRole.MatTail
end
