import CritFPTAS.CA1V2_P7K_S6_b_Gen

/-!
# CA-1 v2, P7K, Step 6, piece 6b (values). What a placement reads of its rows

For a list of frames `W` and its label `W.map labF`, the placements agree in every datum other
than the row values: resolved slots (`slotsOf_lab`), determinant signs (`cycleSign_lab`; the
cycle test and the parities read only ids, receivers and output darts), matrix factor
(`factor_lab`), marks (`allMarks_lab`), the obstacle clauses (`obsRest_lab`), deliveries
(`deliveries_lab`). The mean product of the placement is the product of the averaged rows of
its rows, each against the record of its label part (`meanProduct_lab`; `P7K.S1.averagedRow_rec`:
an averaged row reads its record only through the terminal, the stop gaps and the emissions).
`validPre` is the obstacle clauses plus the forbidden window of every row tested at all marks
(`validPre_place`, `P7.Stretch.window_clauses`).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S6
open Finset MeasureTheory AH ReadoutAsm CA2 SC.Phi SC.Words
open AH.N.RD8S (slotL)

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d m : ℕ}

namespace MP

section Values
variable (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

theorem place_labF (W : List (D4.Frame d x.t)) :
    place L x w (W.map labF) = W.map fun F => D4.emit L x w (D4.matrix (W.map labF)) (labF F) := by
  unfold place
  rw [List.map_map]
  rfl

theorem slotsOf_lab (W : List (D4.Frame d x.t)) :
    slotsOf x (place L x w (W.map labF)) = slotsOf x (place L x w W) := by
  unfold slotsOf
  rw [place_labF]
  unfold place
  rw [List.flatMap_map, List.flatMap_map]
  refine List.flatMap_congr fun F _ => ?_
  unfold D8.resolved
  change ((D4.rows (labF F).recd).filterMap _).map some = ((D4.rows F.recd).filterMap _).map some
  rw [rows_labF, List.filterMap_map]
  rfl

theorem parity_lab (W : List (D4.Frame d x.t)) (q : D4.Inc d) :
    D4.parity (D4.matrix (W.map labF)) (labInc q) = D4.parity (D4.matrix W) q :=
  P7K.S1.parity_congr (matrix_labF x W) rfl rfl

theorem sgn_lab (W : List (D4.Frame d x.t)) (F : D4.Frame d x.t) :
    (D4.emit L x w (D4.matrix (W.map labF)) (labF F)).recd.base.sgn =
      (D4.emit L x w (D4.matrix W) F).recd.base.sgn := by
  change (D4.rows (labF F).recd).foldl _ (labF F).recd.base.sgn =
    (D4.rows F.recd).foldl _ F.recd.base.sgn
  rw [rows_labF, List.foldl_map]
  change (D4.rows F.recd).foldl _ F.recd.base.sgn = _
  congr 1
  funext b q
  rw [parity_lab x W q]

theorem cycleSign_lab (W : List (D4.Frame d x.t)) :
    ((place L x w (W.map labF)).map (P7.cycleSign x)).prod =
      ((place L x w W).map (P7.cycleSign x)).prod := by
  rw [place_labF]
  unfold place
  rw [List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun F _ => ?_
  simp only [Function.comp_apply, P7.cycleSign]
  rw [sgn_lab L x w W F]
  rfl

theorem matrixRows_eq (c : List (Part d x.t)) :
    P7.matrixRows x c = c.flatMap fun I => (D4.rows I.recd).map Prod.fst := by
  unfold P7.matrixRows P7.ordered
  rw [List.map_flatMap]
  refine List.flatMap_congr fun I _ => ?_
  rw [List.map_map]
  rfl

theorem factor_lab (W : List (D4.Frame d x.t)) :
    P7.Matrix.factor L p x (P7.matrixRows x (place L x w (W.map labF))) =
      P7.Matrix.factor L p x (P7.matrixRows x (place L x w W)) := by
  have he : P7.Matrix.ids L p x (P7.matrixRows x (place L x w (W.map labF))) =
      P7.Matrix.ids L p x (P7.matrixRows x (place L x w W)) := by
    rw [matrixRows_eq, matrixRows_eq, place_labF]
    unfold place P7.Matrix.ids
    rw [List.flatMap_map, List.flatMap_map]
    change (W.flatMap fun F => (D4.rows (labF F).recd).map Prod.fst).filterMap _ =
      (W.flatMap fun F => (D4.rows F.recd).map Prod.fst).filterMap _
    have : (fun F : D4.Frame d x.t => (D4.rows (labF F).recd).map Prod.fst) =
        fun F => ((D4.rows F.recd).map Prod.fst).map labRow := by
      funext F
      rw [rows_labF, List.map_map, List.map_map]
      rfl
    rw [this]
    induction W with
    | nil => rfl
    | cons F W ih =>
      rw [List.flatMap_cons, List.flatMap_cons, List.filterMap_append, List.filterMap_append, ih,
        List.filterMap_map]
      rfl
  unfold P7.Matrix.factor
  rw [he]

theorem allMarks_lab (Pi : Finset ℕ) (W : List (D4.Frame d x.t)) :
    P7.Stretch.allMarks Pi (place L x w (W.map labF)) = P7.Stretch.allMarks Pi (place L x w W) := by
  unfold P7.Stretch.allMarks
  rw [place_labF]
  unfold place
  rw [List.map_map, List.map_map]
  rfl

theorem obsRest_lab (W : List (D4.Frame d x.t)) :
    (∀ P ∈ place L x w (W.map labF), obsRest L x w P.recd) ↔
      ∀ P ∈ place L x w W, obsRest L x w P.recd := by
  rw [place_labF]
  unfold place
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  rfl

theorem emitsAt_lab (W : List (D4.Frame d x.t)) :
    (place L x w (W.map labF)).map (P7.emitsAt x w) = (place L x w W).map (P7.emitsAt x w) := by
  rw [place_labF]
  unfold place
  rw [List.map_map, List.map_map]
  refine List.map_congr_left fun F _ => ?_
  simp only [Function.comp_apply, P7.emitsAt, emissions]
  change ((((D4.rows (labF F).recd).filterMap D5.emission).map _).toFinset) =
    (((D4.rows F.recd).filterMap D5.emission).map _).toFinset
  rw [rows_labF, List.filterMap_map]
  rfl

theorem deliveries_lab (W : List (D4.Frame d x.t)) :
    P7.deliveries x w (place L x w (W.map labF)) = P7.deliveries x w (place L x w W) := by
  have hs : P7.sent x w (place L x w (W.map labF)) = P7.sent x w (place L x w W) := by
    ext z
    rw [P7K.S1.sent_eq, P7K.S1.sent_eq, emitsAt_lab]
  unfold P7.deliveries
  rw [hs]

theorem zipWith_map_same {α β γ δ : Type} (l : List α) (f : β → γ → δ) (g : α → β) (h : α → γ) :
    List.zipWith f (l.map g) (l.map h) = l.map fun a => f (g a) (h a) := by
  rw [List.zipWith_map, List.zipWith_self]

/-- **The mean product of a placement against its label placement.** -/
theorem meanProduct_lab (W : List (D4.Frame d x.t)) (η : Ω L p x) :
    P7.meanProduct L p x w (place L x w W) η =
      (List.zipWith (fun P ys => (ys.map fun v =>
          P7.averagedRow L p x w η (P.recd, v) (P7.deliveries x w (place L x w (W.map labF)))).prod)
        (place L x w (W.map labF)) (W.map fun F => D4.rows F.recd)).prod := by
  rw [P7K.S1.meanProduct_list, deliveries_lab, place_labF, zipWith_map_same]
  unfold place
  rw [List.map_map]
  refine congrArg List.prod (List.map_congr_left fun F _ => ?_)
  rw [Function.comp_apply, rows_emit]
  refine congrArg List.prod (List.map_congr_left fun q _ => ?_)
  refine P7K.S1.averagedRow_rec η (I := (D4.emit L x w (D4.matrix (W.map labF)) (labF F)).recd)
    (I' := (D4.emit L x w (D4.matrix W) F).recd) rfl rfl ?_ q _
  rw [rows_emit, rows_emit, rows_labF, List.filterMap_map]
  rfl

/-! ## Validity -/

theorem obstacles_iff (I : IRec2 d) :
    D4.obstacles L.block (permanents x.P w) I ↔
      Disjoint I.base.forb (wallMk (permanents x.P w)) ∧ obsRest L x w I := Iff.rfl

theorem validPre_iff (e : List (Part d x.t)) :
    validPre L x w e ↔ (∀ P ∈ e, obsRest L x w P.recd) ∧
      ∀ P ∈ e, ∀ r ∈ P.recd.base.rows, Disjoint (P7.Stretch.allMarks (permanents x.P w) e) r.forbWin := by
  unfold validPre
  rw [← P7.Stretch.window_clauses]
  simp only [obstacles_iff, Finset.mem_univ, forall_const]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun P hP => (h1 P hP).2, fun P hP => (h1 P hP).1, h2⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun P hP => ⟨h2 P hP, h1 P hP⟩, h3⟩

/-- **Validity of a placement**: obstacle clauses and the window of every row. -/
theorem validPre_place {W : List (D4.Frame d x.t)}
    (hform : ∀ F ∈ W, F.recd = D4.project F.recd.base (D4.rows F.recd)) :
    validPre L x w (place L x w W) ↔ (∀ P ∈ place L x w W, obsRest L x w P.recd) ∧
      ∀ F ∈ W, ∀ v ∈ D4.rows F.recd,
        Disjoint (P7.Stretch.allMarks (permanents x.P w) (place L x w W)) v.1.forbWin := by
  rw [validPre_iff]
  refine and_congr Iff.rfl ?_
  have hrows : ∀ F ∈ W, (D4.emit L x w (D4.matrix W) F).recd.base.rows =
      (D4.rows F.recd).map Prod.fst := by
    intro F hF
    change F.recd.base.rows = _
    rw [hform F hF]
    change ((D4.rows F.recd).map Prod.fst) = (D4.rows (D4.project F.recd.base (D4.rows F.recd))).map Prod.fst
    rw [rows_project]
  constructor
  · intro h F hF v hv
    exact h _ (List.mem_map_of_mem hF) v.1 (by rw [hrows F hF]; exact List.mem_map_of_mem hv)
  · intro h P hP r hr
    obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hP
    rw [hrows F hF] at hr
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
    exact h F hF v hv

end Values

end MP

end CritFPTAS.CA1V2J.P7K.S6
end
