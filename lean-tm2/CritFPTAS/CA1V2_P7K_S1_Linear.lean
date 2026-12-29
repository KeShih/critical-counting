import CritFPTAS.CA1V2_P7K_S1_Valid

/-!
# CA-1 v2, P7K, Step 1. Product linearity over one row

Along the menu of one row of a placement, the averaged target is linear in that row's
averaged value: signs, slot tables, tag moments and all other averaged rows are unchanged
(`meanProduct_swap`), and the two integrals commute with the finite sum (bounded measurable
integrands, CA1V2_P7K_S5a.lean). Hence a vanishing class sum of the row gives a vanishing
sum of averaged targets (`class_sum_zero`).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S1
open Finset MeasureTheory AH ReadoutAsm CA2 SC.Phi SC.Words
open P7.Regularity

set_option maxHeartbeats 3200000
set_option maxRecDepth 4096

variable {d m : ℕ}

/-! ## Integrals of finite sums -/

theorem integral_list_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α} (T : List ι)
    (f : ι → α → ℂ) (hf : ∀ i ∈ T, Integrable (f i) μ) :
    Integrable (fun a => (T.map fun i => f i a).sum) μ ∧
      ∫ a, (T.map fun i => f i a).sum ∂μ = (T.map fun i => ∫ a, f i a ∂μ).sum := by
  induction T with
  | nil => simp
  | cons i T ih =>
    have hi := hf i List.mem_cons_self
    obtain ⟨h1, h2⟩ := ih fun j hj => hf j (List.mem_cons_of_mem _ hj)
    simp only [List.map_cons, List.sum_cons]
    exact ⟨hi.add h1, by rw [integral_add hi h1, h2]⟩

/-! ## The mean product along a row menu -/

section Mean
variable (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

theorem meanProduct_list (c : List (Part d x.t)) (η : Ω L p x) :
    P7.meanProduct L p x w c η =
      (c.map fun I => ((D4.rows I.recd).map fun q =>
        P7.averagedRow L p x w η (I.recd, q) (P7.deliveries x w c)).prod).prod := by
  have key : ∀ {α : Type} (l : List α) (f : α → ℂ), ∏ j : Fin l.length, f (l.get j) = (l.map f).prod :=
    fun l f => by rw [← List.prod_ofFn, List.ofFn_comp', List.ofFn_get]
  unfold P7.meanProduct
  refine (key (P7.ordered x c) (fun e => P7.averagedRow L p x w η e (P7.deliveries x w c))).trans ?_
  unfold P7.ordered
  rw [List.flatMap_def, List.map_flatten, List.prod_flatten, List.map_map]
  congr 1
  rw [List.map_map]
  refine List.map_congr_left fun I _ => ?_
  simp only [Function.comp_apply, List.map_map]
  rfl

theorem sent_eq (c : List (Part d x.t)) (z : ℕ) :
    z ∈ P7.sent x w c ↔ ∃ y ∈ c.map (P7.emitsAt x w), z ∈ y := by
  unfold P7.sent
  simp only [mem_biUnion, mem_univ, true_and, List.mem_map]
  constructor
  · rintro ⟨j, hj⟩; exact ⟨_, ⟨c.get j, List.get_mem c j, rfl⟩, hj⟩
  · rintro ⟨_, ⟨P, hP, rfl⟩, hz⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hP
    exact ⟨⟨i, hi⟩, hz⟩

theorem deliveries_swap {c : List (Part d x.t)} {a k : ℕ} {P : Part d x.t} {q : D4.Inc d}
    (hP : c[a]? = some P) (hq : (D4.rows P.recd)[k]? = some q) {t : RowD} (hp : t.pos = q.1.pos) :
    P7.deliveries x w (swap L x c a k t) = P7.deliveries x w c := by
  obtain ⟨ha0, hPa⟩ := List.getElem?_eq_some_iff.mp hP
  have hm : (swap L x c a k t).map (P7.emitsAt x w) = c.map (P7.emitsAt x w) := by
    refine map_swap_of L x c a k t _ fun ha => ?_
    unfold P7.emitsAt
    rw [emissions_swapPart L x _ k t fun hk => ?_]
    have : (D4.rows c[a].recd)[k]? = some q := by rw [hPa]; exact hq
    rw [List.getElem?_eq_getElem hk] at this
    rw [Option.some.inj this]; exact hp
  have hs : P7.sent x w (swap L x c a k t) = P7.sent x w c := by
    ext z; rw [sent_eq, sent_eq, hm]
  unfold P7.deliveries
  rw [hs]

/-- **The mean product is linear in the row.** -/
theorem meanProduct_swap {c : List (Part d x.t)} {a k : ℕ} {P : Part d x.t} {q : D4.Inc d}
    (hP : c[a]? = some P) (hq : (D4.rows P.recd)[k]? = some q) :
    ∃ U : Ω L p x → ℂ, ∀ t : RowD, t.pos = q.1.pos → ∀ η,
      P7.meanProduct L p x w (swap L x c a k t) η =
        U η * P7.averagedRow L p x w η (P.recd, swapInc q t) (P7.deliveries x w c) := by
  obtain ⟨ha, hPa⟩ := List.getElem?_eq_some_iff.mp hP
  obtain ⟨hk, hqk⟩ := List.getElem?_eq_some_iff.mp hq
  let D := P7.deliveries x w c
  let H : Ω L p x → Part d x.t → ℂ := fun η I =>
    ((D4.rows I.recd).map fun q => P7.averagedRow L p x w η (I.recd, q) D).prod
  let g : Ω L p x → D4.Inc d → ℂ := fun η q' => P7.averagedRow L p x w η (P.recd, q') D
  refine ⟨fun η => ((c.map (H η)).take a).prod * ((c.map (H η)).drop (a + 1)).prod *
      ((((D4.rows P.recd).map (g η)).take k).prod * (((D4.rows P.recd).map (g η)).drop (k + 1)).prod),
    fun t hp η => ?_⟩
  have hD := deliveries_swap L x w hP hq hp
  rw [meanProduct_list, hD]
  have hsw : swap L x c a k t = c.set a (swapPart L x P k t) := by
    unfold swap; rw [modify_eq_set_of _ _ _ ha, hPa]
  rw [hsw, List.map_set]
  have hHP : H η (swapPart L x P k t) =
      (((D4.rows P.recd).map (g η)).set k (g η (swapInc q t))).prod := by
    show ((D4.rows (swapRec P.recd k t)).map fun q' =>
      P7.averagedRow L p x w η (swapRec P.recd k t, q') D).prod = _
    have hrec : ∀ q', P7.averagedRow L p x w η (swapRec P.recd k t, q') D =
        P7.averagedRow L p x w η (P.recd, q') D := fun q' =>
      averagedRow_swapRec η P.recd k t (fun hk' => by
        have := List.getElem?_eq_getElem hk'
        rw [hq] at this; rw [← Option.some.inj this]; exact hp) q' D
    simp only [hrec, rows_swapRec]
    rw [modify_eq_set_of _ _ _ hk, List.map_set, hqk]
  have hl1 : a < (c.map (H η)).length := by simpa using ha
  have hl2 : k < ((D4.rows P.recd).map (g η)).length := by simpa using hk
  change ((c.map (H η)).set a (H η (swapPart L x P k t))).prod = _
  rw [hHP, List.prod_set, if_pos hl1, List.prod_set, if_pos hl2]
  ring

end Mean

/-! ## The class sum of averaged targets -/

section Class
variable (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t) (Q : Quadrature d m)
  (ρ : Fin x.t → Fin m)

theorem averagedTarget_eq (c : List (Part d x.t)) :
    P7.averagedTarget L p x Q w ρ c = (c.map (P7.cycleSign x)).prod *
      (∫ z, (c.map (P7.slotProduct L p x Q w ρ z.1)).prod *
        (∫ t, P7.meanProduct L p x w c (P7.embed L p x z t) ∂P7.tailLaw L p x)
        ∂D7.sampleLaw L p x) * P7.moments x (c.flatMap (tags L x w)) := rfl

/-- **Product linearity.** If the row's averaged values over a list of menu entries sum to zero
at every sample, so do the averaged targets of the replaced placements. -/
theorem class_sum_zero (hh : ContDiff ℝ 2 (D6.Grid L p x).hProm) (hd : 2 ≤ d)
    (hL : 1 ≤ L.block.Lblk) (hb : 2 ≤ L.block.bblk) (hk : (D6.Grid L p x).Ok)
    {c : List (Part d x.t)} {a k : ℕ} {P : Part d x.t} {q : D4.Inc d}
    (hP : c[a]? = some P) (hq : (D4.rows P.recd)[k]? = some q)
    (T : List RowD) (hT : ∀ t ∈ T, er t = er q.1)
    (hV : ∀ η : Ω L p x,
      (T.map fun t => P7.averagedRow L p x w η (P.recd, swapInc q t) (P7.deliveries x w c)).sum = 0) :
    (T.map fun t => P7.averagedTarget L p x Q w ρ (swap L x c a k t)).sum = 0 := by
  have := D7.sampleLaw_prob L p x hd hk
  have := P7.tail_prob L p x
  obtain ⟨ha, hPa⟩ := List.getElem?_eq_some_iff.mp hP
  obtain ⟨hk', hqk⟩ := List.getElem?_eq_some_iff.mp hq
  have hrow : ∀ t ∈ T, ∀ hk2 : k < P.recd.base.rows.length, er t = er P.recd.base.rows[k] := by
    intro t ht hk2
    obtain ⟨hr, -⟩ := getElem?_zip_some hq
    rw [List.getElem?_eq_getElem hk2] at hr
    rw [Option.some.inj hr]; exact hT t ht
  -- unchanged factors
  have hsg : ∀ t ∈ T, ((swap L x c a k t).map (P7.cycleSign x)).prod = (c.map (P7.cycleSign x)).prod :=
    fun t _ => by rw [map_swap_of L x c a k t _ fun _ => cycleSign_swapPart L x _ k t]
  have hmom : ∀ t ∈ T, P7.moments x ((swap L x c a k t).flatMap (tags L x w)) =
      P7.moments x (c.flatMap (tags L x w)) := fun t ht => by
    rw [flatMap_swap_of L x c a k t _ fun ha' => by
      rw [hPa]; exact tags_swapPart L x w P k t (hrow t ht)]
  have hslot : ∀ t ∈ T, ∀ σ, ((swap L x c a k t).map (P7.slotProduct L p x Q w ρ σ)).prod =
      (c.map (P7.slotProduct L p x Q w ρ σ)).prod := fun t ht σ => by
    rw [map_swap_of L x c a k t _ fun ha' => by
      rw [hPa]
      refine slotProduct_swapPart L p x w Q ρ σ P k t fun hk2 => ?_
      have := List.getElem?_eq_getElem hk2
      rw [hq] at this; rw [← Option.some.inj this]
      exact (er_fields (hT t ht)).2.2.1]
  obtain ⟨U, hU⟩ := meanProduct_swap L p x w hP hq
  have hpos : ∀ t ∈ T, t.pos = q.1.pos := fun t ht => (er_fields (hT t ht)).1
  -- bounded measurable integrands
  have hbm : ∀ t ∈ T, BM (fun z : D6.Sample L p x =>
      (c.map (P7.slotProduct L p x Q w ρ z.1)).prod *
        ∫ t', P7.meanProduct L p x w (swap L x c a k t) (P7.embed L p x z t') ∂P7.tailLaw L p x) :=
    fun t _ => (BM.of_fintype (fun σ => (c.map (P7.slotProduct L p x Q w ρ σ)).prod)
      measurable_fst).mul (tail_bm L p x w hh hd hL hb _)
  have hinner : ∀ z : D6.Sample L p x, ∀ t ∈ T,
      Integrable (fun t' => P7.meanProduct L p x w (swap L x c a k t) (P7.embed L p x z t'))
        (P7.tailLaw L p x) := fun z t _ =>
    ((meanProduct_bm L p x w hh hd hL hb _).comp
      ((embed_measurable L p x).comp (measurable_const.prodMk measurable_id))).integrable
  have hrw : (T.map fun t => P7.averagedTarget L p x Q w ρ (swap L x c a k t)) =
      T.map fun t => (c.map (P7.cycleSign x)).prod *
        (∫ z, (c.map (P7.slotProduct L p x Q w ρ z.1)).prod *
          (∫ t', P7.meanProduct L p x w (swap L x c a k t) (P7.embed L p x z t') ∂P7.tailLaw L p x)
          ∂D7.sampleLaw L p x) * P7.moments x (c.flatMap (tags L x w)) := by
    refine List.map_congr_left fun t ht => ?_
    rw [averagedTarget_eq, hsg t ht, hmom t ht]
    simp only [hslot t ht]
  rw [hrw]
  have hsum : (T.map fun t => ∫ z, (c.map (P7.slotProduct L p x Q w ρ z.1)).prod *
      (∫ t', P7.meanProduct L p x w (swap L x c a k t) (P7.embed L p x z t') ∂P7.tailLaw L p x)
      ∂D7.sampleLaw L p x).sum = 0 := by
    rw [← (integral_list_sum T _ fun t ht => (hbm t ht).integrable).2]
    have hz : ∀ z : D6.Sample L p x, (T.map fun t => (c.map (P7.slotProduct L p x Q w ρ z.1)).prod *
        ∫ t', P7.meanProduct L p x w (swap L x c a k t) (P7.embed L p x z t') ∂P7.tailLaw L p x).sum = 0 := by
      intro z
      rw [List.sum_map_mul_left, ← (integral_list_sum T _ (hinner z)).2]
      have h0 : ∀ t', (T.map fun t => P7.meanProduct L p x w (swap L x c a k t) (P7.embed L p x z t')).sum = 0 := by
        intro t'
        rw [List.map_congr_left fun t ht => hU t (hpos t ht) _, List.sum_map_mul_left, hV, mul_zero]
      simp only [h0, integral_zero, mul_zero]
    simp only [hz, integral_zero]
  have hfac : (T.map fun t => (c.map (P7.cycleSign x)).prod *
      (∫ z, (c.map (P7.slotProduct L p x Q w ρ z.1)).prod *
        (∫ t', P7.meanProduct L p x w (swap L x c a k t) (P7.embed L p x z t') ∂P7.tailLaw L p x)
        ∂D7.sampleLaw L p x) * P7.moments x (c.flatMap (tags L x w))).sum =
      (c.map (P7.cycleSign x)).prod * (T.map fun t => ∫ z, (c.map (P7.slotProduct L p x Q w ρ z.1)).prod *
        (∫ t', P7.meanProduct L p x w (swap L x c a k t) (P7.embed L p x z t') ∂P7.tailLaw L p x)
        ∂D7.sampleLaw L p x).sum * P7.moments x (c.flatMap (tags L x w)) := by
    rw [← List.sum_map_mul_left, ← List.sum_map_mul_right]
  rw [hfac, hsum, mul_zero, zero_mul]

end Class

end CritFPTAS.CA1V2J.P7K.S1
end
