import CritFPTAS.CA1V2_P16_alt_agy_OptShortSum

noncomputable section
namespace CritFPTAS.CA1V2J.P16.altAgy

open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words D4 P21 P12 P12.altCodex P16
open AH.N.RD8S (slotL)
open ConcreteC (vEnc vDec)
open CritFPTAS.CA1V2J.P16.altAgy.W2
open CritFPTAS.CA1V2J.P16.altAgyR2

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

/-! ## 1. Elementary Series & 1D Distance Helpers -/

section Series4a

/-- Symmetric `ℕ` distance `|a - b|`. -/
def natDist4a (a b : ℕ) : ℕ := max (a - b) (b - a)

lemma natDist4a_comm (a b : ℕ) : natDist4a a b = natDist4a b a := by
  apply Nat.cast_injective (R := ℝ)
  unfold natDist4a
  rw [max_comm]

lemma card_natDist4a_le {N : ℕ} (a B : ℕ) :
    ((univ : Finset (Fin N)).filter fun b => natDist4a a b.val ≤ B).card ≤ 2 * B + 1 := by
  have hsub : ((univ : Finset (Fin N)).filter fun b => natDist4a a b.val ≤ B).image Fin.val ⊆
      Icc (a - B) (a + B) := by
    intro y hy
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
    have hd : natDist4a a b.val ≤ B := (mem_filter.mp hb).2
    unfold natDist4a at hd
    rw [mem_Icc]
    omega
  rw [← Finset.card_image_of_injOn (fun _ _ _ _ h => Fin.ext h)]
  exact (card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)

lemma sum_geom_le_inv {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    ∑ n ∈ range N, q ^ n ≤ (1 - q)⁻¹ := by
  rw [geom_sum_eq hq1.ne, div_eq_mul_inv]
  have h1q : 0 < 1 - q := by linarith
  have hnum : q ^ N - 1 = -(1 - q ^ N) := by ring
  have hden : q - 1 = -(1 - q) := by ring
  rw [hnum, hden, inv_neg, neg_mul_neg]
  exact mul_le_of_le_one_left (inv_nonneg.mpr h1q.le) (by linarith [pow_nonneg hq0 N])

lemma sum_nat_mul_pow_le_inv_sq {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    ∑ n ∈ range N, (n : ℝ) * q ^ n ≤ (1 - q)⁻¹ ^ 2 := by
  have h1 := altNamed.sum_succ_pow_le hq0 hq1 N
  have hle : ∑ n ∈ range N, (n : ℝ) * q ^ n ≤ ∑ n ∈ range N, ((n : ℝ) + 1) * q ^ n :=
    sum_le_sum fun n _ => mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hq0 n)
  refine hle.trans (h1.trans (le_of_eq ?_))
  rw [one_div, inv_pow]

lemma sum_ge2_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) (K : ℕ) :
    ∑ k ∈ range K, (if 2 ≤ k then r ^ k else 0) ≤ 2 * r ^ 2 := by
  cases K with
  | zero => simp; positivity
  | succ K₁ =>
    cases K₁ with
    | zero => simp; positivity
    | succ K₂ =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [show ¬ (2 ≤ 0) by omega, show ¬ (2 ≤ 1) by omega, ↓reduceIte, add_zero]
      have hge : ∀ k : ℕ, 2 ≤ k + 1 + 1 := fun _ => by omega
      simp only [hge, ↓reduceIte]
      have hpull : ∑ k ∈ range K₂, r ^ (k + 1 + 1) = r ^ 2 * ∑ k ∈ range K₂, r ^ k := by
        rw [Finset.mul_sum]; refine sum_congr rfl fun k _ => by ring
      rw [hpull]
      have hinv : (1 - r)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]
        linarith
      calc r ^ 2 * ∑ k ∈ range K₂, r ^ k ≤ r ^ 2 * (1 - r)⁻¹ :=
            mul_le_mul_of_nonneg_left (sum_geom_le_inv hr0 (by linarith) K₂) (sq_nonneg r)
        _ ≤ r ^ 2 * 2 := mul_le_mul_of_nonneg_left hinv (sq_nonneg r)
        _ = 2 * r ^ 2 := mul_comm _ _

lemma sum_ge2_nat_mul_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) (K : ℕ) :
    ∑ k ∈ range K, (if 2 ≤ k then (k : ℝ) * r ^ k else 0) ≤ 6 * r ^ 2 := by
  cases K with
  | zero => simp; positivity
  | succ K₁ =>
    cases K₁ with
    | zero => simp; positivity
    | succ K₂ =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [show ¬ (2 ≤ 0) by omega, show ¬ (2 ≤ 1) by omega, ↓reduceIte, add_zero]
      have hge : ∀ k : ℕ, 2 ≤ k + 1 + 1 := fun _ => by omega
      simp only [hge, ↓reduceIte]
      have hpull : ∑ k ∈ range K₂, ((k + 1 + 1 : ℕ) : ℝ) * r ^ (k + 1 + 1) =
          r ^ 2 * ((∑ k ∈ range K₂, ((k : ℝ) + 1) * r ^ k) + ∑ k ∈ range K₂, r ^ k) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine sum_congr rfl fun k _ => by push_cast; ring
      rw [hpull]
      have h1 := altNamed.sum_succ_pow_le hr0 (by linarith : r < 1) K₂
      have h2 := sum_geom_le_inv hr0 (by linarith : r < 1) K₂
      have hinv1 : (1 - r)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      have hinv2 : 1 / (1 - r) ^ 2 ≤ 4 := by
        rw [div_le_iff₀ (sq_pos_of_pos (by linarith))]; nlinarith
      calc r ^ 2 * ((∑ k ∈ range K₂, ((k : ℝ) + 1) * r ^ k) + ∑ k ∈ range K₂, r ^ k)
          ≤ r ^ 2 * (4 + 2) := mul_le_mul_of_nonneg_left (add_le_add (h1.trans hinv2) (h2.trans hinv1)) (sq_nonneg r)
        _ = 6 * r ^ 2 := by ring

/-- Partition any nonnegative finset sum into 5 fiber sums `(f1, f2, f3, f4, f5)`. -/
lemma sum_le_five_fiber_4a {α : Type*} {n1 : ℕ}
    (S : Finset α) (Kmax Lmax Gmax Hmax : ℕ)
    (f1 f2 f3 f4 f5 : α → ℕ)
    (w : α → ℝ) (hw : ∀ x, 0 ≤ w x)
    (h1 : ∀ x ∈ S, f1 x < n1) (h2 : ∀ x ∈ S, f2 x < Kmax)
    (h3 : ∀ x ∈ S, f3 x < Lmax) (h4 : ∀ x ∈ S, f4 x < Gmax)
    (h5 : ∀ x ∈ S, f5 x < Hmax) :
    ∑ x ∈ S, w x ≤
      ∑ j : Fin n1, ∑ k ∈ range Kmax, ∑ l ∈ range Lmax, ∑ G ∈ range Gmax, ∑ ha ∈ range Hmax,
        ∑ x ∈ S.filter (fun x => f1 x = j.val ∧ f2 x = k ∧ f3 x = l ∧ f4 x = G ∧ f5 x = ha), w x := by
  classical
  have s1 := sum_le_sum_filter_of_exists S (univ : Finset (Fin n1)) (fun j x => f1 x = j.val) w hw
    (fun x hx => ⟨⟨f1 x, h1 x hx⟩, mem_univ _, rfl⟩)
  refine s1.trans (sum_le_sum fun j _ => ?_)
  let S1 := S.filter (fun x => f1 x = j.val)
  have s2 := sum_le_sum_filter_of_exists S1 (range Kmax) (fun k x => f2 x = k) w hw
    (fun x hx => ⟨f2 x, mem_range.mpr (h2 x (mem_filter.mp hx).1), rfl⟩)
  refine s2.trans (sum_le_sum fun k _ => ?_)
  let S2 := S1.filter (fun x => f2 x = k)
  have s3 := sum_le_sum_filter_of_exists S2 (range Lmax) (fun l x => f3 x = l) w hw
    (fun x hx => ⟨f3 x, mem_range.mpr (h3 x (mem_filter.mp (mem_filter.mp hx).1).1), rfl⟩)
  refine s3.trans (sum_le_sum fun l _ => ?_)
  let S3 := S2.filter (fun x => f3 x = l)
  have s4 := sum_le_sum_filter_of_exists S3 (range Gmax) (fun G x => f4 x = G) w hw
    (fun x hx => ⟨f4 x, mem_range.mpr (h4 x (mem_filter.mp (mem_filter.mp (mem_filter.mp hx).1).1).1), rfl⟩)
  refine s4.trans (sum_le_sum fun G _ => ?_)
  let S4 := S3.filter (fun x => f4 x = G)
  have s5 := sum_le_sum_filter_of_exists S4 (range Hmax) (fun ha x => f5 x = ha) w hw
    (fun x hx => ⟨f5 x, mem_range.mpr (h5 x (mem_filter.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hx).1).1).1).1), rfl⟩)
  refine s5.trans (sum_le_sum fun ha _ => le_of_eq (sum_congr ?_ fun _ _ => rfl))
  ext x; simp only [S4, S3, S2, S1, mem_filter]; tauto

lemma slotMul_norm_le {d : ℕ} (hd : 2 ≤ d) (a b : Fin d) :
    ‖SCB25.slotMul d a b‖ ≤ (d : ℝ) - 1 := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  unfold SCB25.slotMul
  by_cases he : a = b
  · rw [if_pos he, mul_one, show (1 : ℂ) - (d : ℂ) = ((1 - (d : ℝ) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith only [hd'])]
    linarith only [hd']
  · rw [if_neg he, mul_zero, sub_zero, norm_one]
    linarith only [hd']

end Series4a

/-! ## 2. Exact Transport Bijection for `singleShortStaticComps` -/

section ShortStaticTransport
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)

/-- Empty-permanent single-part Bucket 4a-static realizations (`isShortStaticPart`, `decorate`,
`WF4`, `SelfNarrow`, `ValidR2NoL3`, before `D4.obstacles`). -/
def emptyShortStaticPlaced (w : Word d x.t) : Finset (P21.Path.Index d x.t × Part d x.t) := by
  classical
  exact (P21.Occurrence.isolated L₀ p x).toFinset.filter fun xI =>
    isShortStaticPart L₀ p x xI.2 ∧
    [xI.2] ∈ D4.decorate L₀ p x w [xI.2.hist] ∧
    WF4 (L₀).block x.t xI.2.recd ∧
    SelfNarrow (D4.placed [xI.2]) univ ∧
    SC.KID.ValidR2NoL3 (L₀).block (D4.placed [xI.2]) (D4.filterPair L₀ x w) univ

/-- Empty-permanent single-part Bucket 4a-none realizations (`alt = none`). -/
def emptyShortNonePlaced (w : Word d x.t) : Finset (P21.Path.Index d x.t × Part d x.t) := by
  classical
  exact (emptyShortStaticPlaced hd Q ε h p x w).filter fun xI =>
    isShortStaticNonePart L₀ p x xI.2

/-- Empty-permanent single-part Bucket 4a-alt realizations (`alt = some ...`). -/
def emptyShortAltPlaced (w : Word d x.t) : Finset (P21.Path.Index d x.t × Part d x.t) := by
  classical
  exact (emptyShortStaticPlaced hd Q ε h p x w).filter fun xI =>
    isShortStaticAltPart L₀ p x xI.2

lemma emptyShortStaticPlaced_filterPair {w : Word d x.t}
    {xI : P21.Path.Index d x.t × Part d x.t}
    (hxI : xI ∈ emptyShortStaticPlaced hd Q ε h p x w) :
    D4.filterPair L₀ x w xI.2.recd xI.2.recd := by
  classical
  have hval := (mem_filter.mp hxI).2.2.2.2.2
  exact hval.2.2.2.2.1 ⟨0, by simp⟩ (mem_univ _) ⟨0, by simp⟩ (mem_univ _) (Or.inl rfl)

private def blockOfWork4a (work : List (Item d)) : D4.Block d :=
  ⟨SC.Phi.words work.dropLast, work.getLastD (Item.ob 0 0 [])⟩

private lemma blockOfWork4a_restrictTo (g R : ℕ) (a : Replay d x.t) (B : D4.Block d) :
    blockOfWork4a (D4.restrictTo g R a B).work = B := by
  have words_map_wd4a (xs : List (WWord d)) : SC.Phi.words (xs.map Item.wd) = xs := by
    induction xs with
    | nil => rfl
    | cons _ _ _ => simp [SC.Phi.words]
  have getLastD_append_singleton4a {α : Type} (xs : List α) (a d0 : α) :
      (xs ++ [a]).getLastD d0 = a := by
    induction xs with
    | nil => rfl
    | cons _ _ _ => simp [List.getLastD]
  rcases B with ⟨st, tm⟩
  unfold blockOfWork4a D4.restrictTo D4.Block.work
  dsimp only
  rw [List.dropLast_append_of_ne_nil (by simp), List.dropLast_singleton, List.append_nil,
    words_map_wd4a, getLastD_append_singleton4a]

private lemma cutConnected_singleton4a {t : ℕ} (L : Plan d) (I : Part d t) : CutConnected L [I] := by
  refine ⟨List.cons_ne_nil I [], fun Q _ => ?_⟩
  cases hQI : Q I with
  | true => right; simp [hQI]
  | false => left; simp [hQI]

private lemma transport_part_self4a {t : ℕ} {a : Replay d t} {B : D4.Block d} {g R : ℕ} {I : Part d t}
    (h : I.hist = D4.restrictTo g R a B) : P21.Transport.part a I = I := by
  cases I
  dsimp only [P21.Transport.part] at h ⊢
  congr 1
  rw [h, P21.Transport.change_restrict]

private lemma allStopsUnshifted {L : Plan d} {x : Instc d} {w : Word d x.t}
    {fr : List (D4.Inc d)} {ij : List D4.Span}
    (hfr : List.Forall₂ (· ∈ D4.stopped L x w ·) fr ij) :
    ∀ q ∈ fr, q.1.alt = none := by
  induction hfr with
  | nil => simp
  | @cons q ij fr zs hq _ ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · unfold D4.stopped at hq
      dsimp only at hq
      split at hq
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
        unfold D4.terms at hr
        dsimp only at hr
        rcases List.mem_cons.mp hr with rfl | hr
        · rfl
        rcases List.mem_append.mp hr with hc | hc
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc; rfl
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc; rfl
      · cases hq
    · exact ih _ hy

/-- A singleton with a short row and static terms has the required row structure. -/
lemma isShortStaticPart_of_singleShortStaticComps {w : Word d x.t}
    {γ : CutOptComp hd Q ε h p x w} (hγ : γ ∈ singleShortStaticComps hd Q ε h p x w)
    {I : Part d x.t} (hi : γ.1.1.2 = [I]) : isShortStaticPart L₀ p x I := by
  classical
  obtain ⟨hopt, hdec, _⟩ := single_cutOptComp_decorate_valid hd Q ε h p x w γ hi
  obtain ⟨_, front, _, qback, hrows, _, hfr, hst, _, _, hback⟩ :=
    single_classD_decorate_structure L₀ p x w hdec hopt.1
  obtain ⟨hs, hstat⟩ := mem_filter.mp hγ
  have hstatI := hstat I (hi ▸ List.mem_cons_self)
  have hphys : qback.1.ch = .phys := by
    rcases hback with ⟨hf, _⟩ | ⟨hp, _⟩
    · obtain ⟨_, _, J, hJ, q, hq, hsh⟩ := mem_filter.mp hs
      rw [hi, List.mem_singleton] at hJ
      subst J
      rw [hrows] at hq
      rcases List.mem_append.mp hq with hq | hq
      · rw [D4.short, hst q hq] at hsh; cases hsh
      · rw [List.mem_singleton.mp hq, D4.short, hf] at hsh; cases hsh
    · exact hp
  refine ⟨hopt, ?_, qback, by rw [hrows]; simp, hphys⟩
  intro q hq
  constructor
  · have hem := List.isEmpty_iff.mp hopt.2.1
    cases hn : q.2.nm with
    | none => rfl
    | some nm =>
      have hmem : (q.1.pos, [if nm.role = .oB then 1 else 0]) ∈ emissions x I :=
        List.mem_filterMap.mpr ⟨q, hq, by simp [D5.emission, hn]⟩
      rw [hem] at hmem
      cases hmem
  · have hstatic := hstatI q hq
    rw [hrows] at hq
    rcases List.mem_append.mp hq with hq | hq
    · exact Or.inl ⟨hst q hq, hstatic, allStopsUnshifted hfr q hq⟩
    · exact Or.inr ⟨List.mem_singleton.mp hq ▸ hphys, hstatic⟩

open Classical in
/-- **Exact transport bijection** from `singleShortStaticComps` onto
`(emptyShortStaticPlaced w).filter (D4.obstacles (L₀).block (permanents x.P w) ·.2.recd)`,
preserving `recd` (hence `footprint'`, `cutOptF`, `isShortStaticNonePart`, `isShortStaticAltPart`)
and `cutOptW = rawExact`. -/
theorem singleShortStaticComps_bij_empty (hx : OK (L₀).K ε p x) (w : Word d x.t) (hw : x.P.live w)
    (η : D6.Sample L₀ p x) (a : D7.Cover L₀ p x) (u : U3) (zv v : ℂ) (θ : Fin x.t → Fin m) :
    ∃ Φ : ∀ γ ∈ singleShortStaticComps hd Q ε h p x w, P21.Path.Index d x.t × Part d x.t,
      (∀ γ hγ, Φ γ hγ ∈ (emptyShortStaticPlaced hd Q ε h p x w).filter
          (fun xI => D4.obstacles (L₀).block (permanents x.P w) xI.2.recd)) ∧
      (∀ γ₁ hγ₁ γ₂ hγ₂, Φ γ₁ hγ₁ = Φ γ₂ hγ₂ → γ₁ = γ₂) ∧
      (∀ xI ∈ (emptyShortStaticPlaced hd Q ε h p x w).filter
          (fun xI => D4.obstacles (L₀).block (permanents x.P w) xI.2.recd),
        ∃ γ, ∃ hγ : γ ∈ singleShortStaticComps hd Q ε h p x w, Φ γ hγ = xI) ∧
      (∀ γ hγ, cutOptW hd Q ε h p x w η a u zv v θ γ =
          rawExact hd Q ε h p x w η a u zv v θ [(Φ γ hγ).2]) ∧
      (∀ γ hγ, γ.1.1.2.map Part.recd = [(Φ γ hγ).2.recd]) ∧
      (∀ γ hγ, cutOptF hd Q ε h p x w γ = Fibre.footprint L₀ [(Φ γ hγ).2]) ∧
      (∀ γ hγ, footprint' L₀ x γ.1.1.2 = footprint' L₀ x [(Φ γ hγ).2]) := by
  classical
  have hr : 1 ≤ p.R := hx.1
  have hg : 2 ≤ (L₀).block.g := two_le_plan_g hd Q ε h
  let P := permanents x.P w
  obtain ⟨uEmpty⟩ := empty_grouped_unique hd Q ε h p x hx w hw
  let OkBlock (b : D4.Block d) : Prop :=
    D4.kind b.terminal ≠ .wall ∧ P21.Gap.Fits (L₀).block.g P [] b []
  have hfac : ∀ b : D4.Block d, OkBlock b →
      ∃ e : P21.Slice.Grouped L₀ p x P [b] ≃ P21.Slice.Grouped L₀ p x ∅ [b],
        ∀ gP, P21.Slice.Cut L₀ p x P b gP.val uEmpty.default.val (e gP).val := by
    intro b hb
    obtain ⟨er, hcut⟩ := P21.Gap.factor_fits (L := L₀) (p := p) (x := x) (w := w)
      (U := []) (V := []) (B := b) hd hr hg hb.1 hb.2
    let e0 : P21.Slice.Grouped L₀ p x P ([] ++ []) × P21.Slice.Grouped L₀ p x ∅ [b] ≃
        P21.Slice.Grouped L₀ p x ∅ [b] :=
      ⟨fun pr => pr.2, fun g => (uEmpty.default, g),
        fun ⟨a', g⟩ => Prod.ext (uEmpty.uniq a').symm rfl, fun _ => rfl⟩
    refine ⟨er.trans e0, fun gP => ?_⟩
    have heq1 : (er gP).1 = uEmpty.default := uEmpty.uniq _
    have hcut' := hcut gP
    rw [heq1] at hcut'
    exact hcut'
  have hγ_data : ∀ γ ∈ singleShortStaticComps hd Q ε h p x w,
      ∃ (I : Part d x.t) (gP : P21.Slice.Grouped L₀ p x P [blockOfWork4a I.hist.work]),
        γ.1.1.2 = [I] ∧ gP.val = γ.1.1.1 ∧
        I.hist = D4.restrictTo (L₀).block.g p.R (P21.Path.replayAt L₀ p x P gP.val)
          (blockOfWork4a I.hist.work) ∧
        OkBlock (blockOfWork4a I.hist.work) := by
    intro γ hγ
    obtain ⟨hss_mem, hst⟩ := mem_filter.mp hγ
    obtain ⟨_, hlen, _⟩ := mem_filter.mp hss_mem
    obtain ⟨I, hIeq⟩ := List.length_eq_one_iff.mp hlen
    have hpl := (P21.Occurrence.placed_mem L₀ p x w).mp γ.1.2
    rw [hIeq] at hpl
    obtain ⟨⟨hiP, hspP⟩, hcomp⟩ := hpl
    obtain ⟨bs, hbs, hlay⟩ := P21.Occurrence.layout_of_split (P3.perm_bound x w) hiP hspP
    have hbs1 : bs.length = 1 := by
      have := congrArg List.length hlay; simp only [List.length_map] at this; exact this.symm
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hbs1
    have hhist : I.hist = D4.restrictTo (L₀).block.g p.R (P21.Path.replayAt L₀ p x P γ.1.1.1) b :=
      (List.cons.inj hlay).1
    have hbw : blockOfWork4a I.hist.work = b := by rw [hhist, blockOfWork4a_restrictTo]
    have hdec : [I] ∈ D4.decorate L₀ p x w [I.hist] := (hcomp.resolve_left (by simp)).1
    have hval : D4.valid L₀ x w [I] := (hcomp.resolve_left (by simp)).2
    obtain ⟨hf, hl, htk, _, _, _⟩ := P21.Extraction.shape hdec List.mem_cons_self hhist
    have hssI : isShortStaticPart L₀ p x I :=
      isShortStaticPart_of_singleShortStaticComps hd Q ε h p x hγ hIeq
    have hnw : I.recd.base.tkind ≠ .wall := by rw [hssI.1.1]; decide
    have hnw_b : D4.kind b.terminal ≠ .wall := htk ▸ hnw
    have hobsI := hval.1 I List.mem_cons_self
    have hcl := W2.clear_of_ne_wall hg hf hl hnw hobsI.1 hobsI.2
    refine ⟨I, ⟨γ.1.1.1, hiP, hbw.symm ▸ hbs⟩, hIeq, rfl, hbw.symm ▸ hhist, ?_⟩
    rw [hbw]; exact ⟨hnw_b, hcl, by simp, by simp⟩
  have hxI_data : ∀ xI ∈ (emptyShortStaticPlaced hd Q ε h p x w).filter
        (fun xI => D4.obstacles (L₀).block P xI.2.recd),
      ∃ g0 : P21.Slice.Grouped L₀ p x ∅ [blockOfWork4a xI.2.hist.work],
        g0.val = xI.1 ∧
        xI.2.hist = D4.restrictTo (L₀).block.g p.R (P21.Path.replayAt L₀ p x ∅ g0.val)
          (blockOfWork4a xI.2.hist.work) ∧
        OkBlock (blockOfWork4a xI.2.hist.work) := by
    intro xI hxI
    obtain ⟨hmem, hobs⟩ := mem_filter.mp hxI
    obtain ⟨hiso, hssI, hdec, hwf, _, _⟩ := mem_filter.mp hmem
    obtain ⟨hidx, hsp⟩ := (P21.Occurrence.isolated_mem L₀ p x).mp (List.mem_toFinset.mp hiso)
    obtain ⟨bs, hbs, hlay⟩ := P21.Occurrence.layout_of_split
      (fun n hn => by simp at hn) hidx hsp
    have hbs1 : bs.length = 1 := by
      have := congrArg List.length hlay; simp only [List.length_map] at this; exact this.symm
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hbs1
    have hhist : xI.2.hist = D4.restrictTo (L₀).block.g p.R (P21.Path.replayAt L₀ p x ∅ xI.1) b :=
      (List.cons.inj hlay).1
    have hbw : blockOfWork4a xI.2.hist.work = b := by rw [hhist, blockOfWork4a_restrictTo]
    obtain ⟨hf, hl, htk, _, _, _⟩ := P21.Extraction.shape hdec List.mem_cons_self hhist
    have hnw : xI.2.recd.base.tkind ≠ .wall := by rw [hssI.1.1]; decide
    have hnw_b : D4.kind b.terminal ≠ .wall := htk ▸ hnw
    have hcl := W2.clear_of_ne_wall hg hf hl hnw hwf hobs
    refine ⟨⟨xI.1, hidx, hbw.symm ▸ hbs⟩, rfl, hbw.symm ▸ hhist, ?_⟩
    rw [hbw]; exact ⟨hnw_b, hcl, by simp, by simp⟩
  let Φ : ∀ γ ∈ singleShortStaticComps hd Q ε h p x w, P21.Path.Index d x.t × Part d x.t :=
    fun γ hγ =>
      let hd1 := hγ_data γ hγ
      let I := hd1.choose
      let gP := hd1.choose_spec.choose
      let hok := hd1.choose_spec.choose_spec.2.2.2
      let e := (hfac (blockOfWork4a I.hist.work) hok).choose
      let g0 := e gP
      (g0.val, P21.Transport.part (P21.Path.replayAt L₀ p x ∅ g0.val) I)
  refine ⟨Φ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Maps into
    intro γ hγ
    dsimp only [Φ]
    let I := (hγ_data γ hγ).choose
    let gP := (hγ_data γ hγ).choose_spec.choose
    obtain ⟨hIeq, _, hhist, hok⟩ := (hγ_data γ hγ).choose_spec.choose_spec
    let b := blockOfWork4a I.hist.work
    let e := (hfac b hok).choose
    have hcut := (hfac b hok).choose_spec gP
    let g0 := e gP
    let u0 := P21.Path.replayAt L₀ p x ∅ g0.val
    obtain ⟨hct, heqH⟩ := W2.histEquiv_of_cut_internal hd Q L₀ p x hr hg w θ hok.1 hok.2
      gP uEmpty.default g0 hcut
    have hpe : altAgy.PartEquiv L₀ p x w I (P21.Transport.part u0 I) :=
      (W2.PartEquiv.of_changeTape hhist hct heqH).toSites
    have hpl := (P21.Occurrence.placed_mem L₀ p x w).mp γ.1.2
    rw [hIeq] at hpl
    have hcomp := hpl.2
    have hdecP : [I] ∈ D4.decorate L₀ p x w [I.hist] := (hcomp.resolve_left (by simp)).1
    have hvalP : D4.valid L₀ x w [I] := (hcomp.resolve_left (by simp)).2
    have hI0_hist : (P21.Transport.part u0 I).hist = D4.restrictTo (L₀).block.g p.R u0 b := by
      change P21.Transport.changeTape u0 I.hist = _; rw [hhist]; exact hct
    have hdec0 : [P21.Transport.part u0 I] ∈ D4.decorate L₀ p x w [(P21.Transport.part u0 I).hist] := by
      simpa [P21.Transport.part] using P21.Transport.decorate L₀ p x w u0 hdecP
    have hval0 : D4.valid L₀ x w [P21.Transport.part u0 I] := by
      simpa using (P21.Transport.valid L₀ x w u0).mpr hvalP
    have hlay0 : P21.Occurrence.Layout L₀ p u0 [b] [P21.Transport.part u0 I] := by
      unfold P21.Occurrence.Layout; simp [hI0_hist]
    have hsp0 : [P21.Transport.part u0 I] ∈ split L₀ p x u0 :=
      P21.Occurrence.split_of_nonempty (fun n hn => by simp at hn) g0 hlay0 (by simp)
        (mem_biUnion.mpr ⟨w, mem_univ _, List.mem_toFinset.mpr (by simpa using hdec0)⟩)
    have hiso0 : (g0.val, P21.Transport.part u0 I) ∈ P21.Occurrence.isolated L₀ p x :=
      (P21.Occurrence.isolated_mem L₀ p x).mpr ⟨g0.property.1, hsp0⟩
    have hssI : isShortStaticPart L₀ p x I :=
      isShortStaticPart_of_singleShortStaticComps hd Q ε h p x hγ hIeq
    have hss0 : isShortStaticPart L₀ p x (P21.Transport.part u0 I) :=
      (isShortStaticPart_of_partEquiv hpe).mp hssI
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨List.mem_toFinset.mpr hiso0, hss0, hdec0,
      (hval0.1 _ List.mem_cons_self).1, hval0.2.1, hval0.2.2⟩,
      (hval0.1 _ List.mem_cons_self).2⟩
  · -- Injective
    intro γ₁ hγ₁ γ₂ hγ₂ heqΦ
    dsimp only [Φ] at heqΦ
    let I₁ := (hγ_data γ₁ hγ₁).choose
    let gP₁ := (hγ_data γ₁ hγ₁).choose_spec.choose
    obtain ⟨hIeq₁, hgPval₁, hhist₁, hok₁⟩ := (hγ_data γ₁ hγ₁).choose_spec.choose_spec
    let I₂ := (hγ_data γ₂ hγ₂).choose
    let gP₂ := (hγ_data γ₂ hγ₂).choose_spec.choose
    obtain ⟨hIeq₂, hgPval₂, hhist₂, hok₂⟩ := (hγ_data γ₂ hγ₂).choose_spec.choose_spec
    have hbw_eq : blockOfWork4a I₁.hist.work = blockOfWork4a I₂.hist.work := by
      have hpart := congrArg Prod.snd heqΦ
      have hwork := congrArg (fun J : Part d x.t => blockOfWork4a J.hist.work) hpart
      exact hwork
    have hgP_eq : gP₁.val = gP₂.val := by
      have h0eq : ((hfac (blockOfWork4a I₁.hist.work) hok₁).choose gP₁).val =
          ((hfac (blockOfWork4a I₂.hist.work) hok₂).choose gP₂).val := congrArg Prod.fst heqΦ
      have heq_inj : ∀ {b₁ b₂ : D4.Block d} (hb : b₁ = b₂) (h1 : OkBlock b₁) (h2 : OkBlock b₂)
          (x₁ : P21.Slice.Grouped L₀ p x P [b₁]) (x₂ : P21.Slice.Grouped L₀ p x P [b₂]),
          ((hfac b₁ h1).choose x₁).val = ((hfac b₂ h2).choose x₂).val → x₁.val = x₂.val := by
        intro b₁ b₂ hb h1 h2 x₁ x₂ h'; subst hb
        exact congrArg Subtype.val ((hfac b₁ h1).choose.injective (Subtype.ext h'))
      exact heq_inj hbw_eq hok₁ hok₂ gP₁ gP₂ h0eq
    have hidx_eq : γ₁.1.1.1 = γ₂.1.1.1 := hgPval₁.symm.trans (hgP_eq.trans hgPval₂)
    have hI_eq : I₁ = I₂ := by
      have hpart : P21.Transport.part (P21.Path.replayAt L₀ p x ∅
            ((hfac (blockOfWork4a I₁.hist.work) hok₁).choose gP₁).val) I₁ =
          P21.Transport.part (P21.Path.replayAt L₀ p x ∅
            ((hfac (blockOfWork4a I₂.hist.work) hok₂).choose gP₂).val) I₂ :=
        congrArg Prod.snd heqΦ
      let aP := P21.Path.replayAt L₀ p x P gP₁.val
      have h1 : P21.Transport.part aP (P21.Transport.part (P21.Path.replayAt L₀ p x ∅
          ((hfac (blockOfWork4a I₁.hist.work) hok₁).choose gP₁).val) I₁) = I₁ := by
        rw [P21.Transport.twice_part]; exact transport_part_self4a hhist₁
      have h2 : P21.Transport.part aP (P21.Transport.part (P21.Path.replayAt L₀ p x ∅
          ((hfac (blockOfWork4a I₂.hist.work) hok₂).choose gP₂).val) I₂) = I₂ := by
        rw [P21.Transport.twice_part,
          show aP = P21.Path.replayAt L₀ p x P gP₂.val from congrArg (P21.Path.replayAt L₀ p x P) hgP_eq]
        exact transport_part_self4a hhist₂
      rw [← h1, hpart, h2]
    exact Subtype.ext (Subtype.ext (Prod.ext hidx_eq
      (hIeq₁.trans ((congrArg (fun J => [J]) hI_eq).trans hIeq₂.symm))))
  · -- Surjective
    intro xI hxI
    obtain ⟨g0, hg0val, hhist0, hok⟩ := hxI_data xI hxI
    let b := blockOfWork4a xI.2.hist.work
    let e := (hfac b hok).choose
    let gP := e.symm g0
    have hegP : e gP = g0 := e.apply_symm_apply g0
    have hcut := (hfac b hok).choose_spec gP
    let aP := P21.Path.replayAt L₀ p x P gP.val
    let u0 := P21.Path.replayAt L₀ p x ∅ g0.val
    have ⟨hct, heqH⟩ := W2.histEquiv_of_cut_internal hd Q L₀ p x hr hg w θ hok.1 hok.2
      gP uEmpty.default (e gP) hcut
    rw [hegP] at hct heqH
    have hct_rev : P21.Transport.changeTape aP (D4.restrictTo (L₀).block.g p.R u0 b) =
        D4.restrictTo (L₀).block.g p.R aP b := by
      rw [← hct, P21.Transport.twice, P21.Transport.change_restrict]
    let I := P21.Transport.part aP xI.2
    have hI_hist : I.hist = D4.restrictTo (L₀).block.g p.R aP b := by
      change P21.Transport.changeTape aP xI.2.hist = _; rw [hhist0]; exact hct_rev
    have hpe : altAgy.PartEquiv L₀ p x w xI.2 I :=
      (W2.PartEquiv.of_changeTape hhist0 hct_rev heqH.symm).toSites
    obtain ⟨hmem, hobs⟩ := mem_filter.mp hxI
    obtain ⟨_, hss0, hdec0, hwf0, hsn0, hval0⟩ := mem_filter.mp hmem
    have hdecP : [I] ∈ D4.decorate L₀ p x w [I.hist] := by
      simpa [I, P21.Transport.part] using P21.Transport.decorate L₀ p x w aP hdec0
    have hvalP : D4.valid L₀ x w [I] := by
      have hv0 : D4.valid L₀ x w [xI.2] :=
        ⟨fun J hJ => (List.mem_singleton.mp hJ) ▸ ⟨hwf0, hobs⟩, hsn0, hval0⟩
      simpa [I] using (P21.Transport.valid L₀ x w aP).mpr hv0
    have hcompP : compatible L₀ p x w [I] := Or.inr ⟨hdecP, hvalP⟩
    have hlayP : P21.Occurrence.Layout L₀ p aP [b] [I] := by
      unfold P21.Occurrence.Layout; simp [hI_hist]
    have hspP : [I] ∈ split L₀ p x aP :=
      P21.Occurrence.split_of_compatible hd hr hg gP hlayP hcompP
    have hplP : (gP.val, [I]) ∈ P21.Occurrence.placed L₀ p x w :=
      (P21.Occurrence.placed_mem L₀ p x w).mpr ⟨⟨gP.property.1, hspP⟩, hcompP⟩
    have hssP : isShortStaticPart L₀ p x I := (isShortStaticPart_of_partEquiv hpe).mp hss0
    let γ : CutOptComp hd Q ε h p x w :=
      ⟨⟨(gP.val, [I]), hplP⟩, fun J hJ => (List.mem_singleton.mp hJ) ▸ hssP.1,
        cutConnected_singleton4a L₀ I⟩
    have hγ_mem : γ ∈ singleShortStaticComps hd Q ε h p x w := by
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, rfl, ?_⟩,
        ?_⟩
      · obtain ⟨q, hq, hsh⟩ := hssP.2.2
        exact ⟨I, List.mem_cons_self, q, hq, by rw [D4.short, hsh]⟩
      · intro J hJ q hq
        obtain rfl := List.mem_singleton.mp hJ
        rcases (hssP.2.1 q hq).2 with hstop | hphys
        · exact hstop.2.1
        · exact hphys.2
    refine ⟨γ, hγ_mem, ?_⟩
    dsimp only [Φ]
    let I' := (hγ_data γ hγ_mem).choose
    let gP' := (hγ_data γ hγ_mem).choose_spec.choose
    obtain ⟨hIeq', hgPval', _, hok'⟩ := (hγ_data γ hγ_mem).choose_spec.choose_spec
    have hII' : I' = I := (List.cons.inj hIeq').1.symm
    have hb' : blockOfWork4a I'.hist.work = b := by rw [hII', hI_hist, blockOfWork4a_restrictTo]
    have hg0_eq : ((hfac (blockOfWork4a I'.hist.work) hok').choose gP').val = xI.1 := by
      have heq_apply : ∀ {b' : D4.Block d} (hb : b' = b) (h' : OkBlock b')
          (x' : P21.Slice.Grouped L₀ p x P [b']),
          x'.val = gP.val → ((hfac b' h').choose x').val = xI.1 := by
        intro b' hb h' x' hx'; subst hb
        rw [show x' = gP from Subtype.ext hx']
        exact (congrArg Subtype.val hegP).trans hg0val
      exact heq_apply hb' hok' gP' hgPval'
    refine Prod.ext hg0_eq ?_
    dsimp only; rw [hg0_eq]
    change P21.Transport.part (P21.Path.replayAt L₀ p x ∅ xI.1) I' = xI.2
    rw [hII', ← hg0val]
    change P21.Transport.part u0 (P21.Transport.part aP xI.2) = xI.2
    rw [P21.Transport.twice_part]; exact transport_part_self4a hhist0
  · -- `cutOptW = rawExact`
    intro γ hγ
    dsimp only [Φ, cutOptW]
    let I := (hγ_data γ hγ).choose
    let gP := (hγ_data γ hγ).choose_spec.choose
    obtain ⟨hIeq, _, hhist, hok⟩ := (hγ_data γ hγ).choose_spec.choose_spec
    let b := blockOfWork4a I.hist.work
    let e := (hfac b hok).choose
    have hcut := (hfac b hok).choose_spec gP
    let g0 := e gP
    let u0 := P21.Path.replayAt L₀ p x ∅ g0.val
    obtain ⟨hct, heqH⟩ := W2.histEquiv_of_cut_internal hd Q L₀ p x hr hg w θ hok.1 hok.2
      gP uEmpty.default g0 hcut
    have hpe : altAgy.PartEquiv L₀ p x w I (P21.Transport.part u0 I) :=
      (W2.PartEquiv.of_changeTape hhist hct heqH).toSites
    exact (congrArg (rawExact hd Q ε h p x w η a u zv v θ) hIeq).trans
      (listForall2_rawExact hd Q ε h p x w η a u zv v θ (.cons hpe .nil))
  · -- `map Part.recd` matches
    intro γ hγ
    dsimp only [Φ]
    obtain ⟨hIeq, _, _, _⟩ := (hγ_data γ hγ).choose_spec.choose_spec
    exact congrArg (List.map Part.recd) hIeq
  · -- `cutOptF` matches
    intro γ hγ
    dsimp only [Φ, cutOptF]
    obtain ⟨hIeq, _, _, _⟩ := (hγ_data γ hγ).choose_spec.choose_spec
    have heq := congrArg (Fibre.footprint L₀) hIeq
    exact heq
  · -- `footprint'` matches
    intro γ hγ
    dsimp only [Φ]
    obtain ⟨hIeq, _, _, _⟩ := (hγ_data γ hγ).choose_spec.choose_spec
    have heq := congrArg (footprint' L₀ x) hIeq
    exact heq

end ShortStaticTransport

end CritFPTAS.CA1V2J.P16.altAgy
