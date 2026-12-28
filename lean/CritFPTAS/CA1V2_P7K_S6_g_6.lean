import CritFPTAS.CA1V2_P7K_S6_g_Det
import CritFPTAS.KIDFinal

/-!
# CA-1 v2, P7K, Step 6, piece 6g6 `DetCube` (proved)

`detCube_proof : DetCube hd Q ε h p x` (frozen in CA1V2_P7K_S6_g_I.lean). On the unit cube the
full choice expansion is the (K10) sum (`choiceSum_eq`, CA1V2_P7K_S6_g_Det.lean); its cube and phase
average is `∏ Y` (root `SC.KID.kid_k10_cont`, KIDFinal.lean:302: (K10) with continuous phases and
the uniform cube); and `∏ Y` over the incidences is `P7.slotTest` (finished words: the side leaves
are the side incidences, the forward list the D words; `js` has one slot per leaf).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S6.G
open Finset MeasureTheory AH ReadoutAsm CA2 SC.Phi SC.Words

set_option maxHeartbeats 1200000

variable {d m : ℕ}

section Product

/-- For finished words the side leaves are the side incidences. -/
theorem leaves_eq : ∀ (ws : List (WWord d)), (∀ v ∈ ws, v.st.unfinished = false) →
    P7.leaves ws = (sideIncs ws).map (·.2.2)
  | [], _ => rfl
  | v :: ws, hf => by
    have ih := leaves_eq ws (fun u hu => hf u (List.mem_cons_of_mem _ hu))
    have hv := hf v List.mem_cons_self
    unfold P7.leaves at ih ⊢
    unfold sideIncs at ih ⊢
    rw [List.flatMap_cons, List.flatMap_cons, List.map_append, ih]
    congr 1
    cases h : v.st <;> simp [h, D3.keptSides, WSt.unfinished] at hv ⊢

/-- For finished words the forward list is the list of D words. -/
theorem forward_eq : ∀ (ws : List (WWord d)), (∀ v ∈ ws, v.st.unfinished = false) →
    P7.forwardList ws = (dirIncs ws).map (fun v => (pivOf v, FM.M))
  | [], _ => rfl
  | v :: ws, hf => by
    have ih := forward_eq ws (fun u hu => hf u (List.mem_cons_of_mem _ hu))
    have hv := hf v List.mem_cons_self
    unfold P7.forwardList at ih ⊢
    unfold dirIncs at ih ⊢
    rw [List.flatMap_cons, List.filter_cons, ih]
    cases h : v.st <;> simp [h, D3.keptForward, WSt.unfinished, WSt.cdPiv, pivOf] at hv ⊢

theorem zipWith_prod {α β M : Type} [CommMonoid M] (g : α → Option β → M) :
    ∀ (l : List α) (js : List (Option β)), js.length = l.length →
      (l.zipWith g js).prod = ∏ k : Fin l.length, g (l.get k) (js.getD k none)
  | [], _, _ => by simp
  | a :: l, [], h => by simp at h
  | a :: l, b :: js, h => by
    rw [List.zipWith_cons_cons, List.prod_cons, zipWith_prod g l js (by simpa using h)]
    exact (Fin.prod_univ_succ (n := l.length)
      (fun k => g ((a :: l).get k) ((b :: js).getD k none))).symm

variable (x : Instc d) (w : Word d x.t)

/-- **The incidence factors multiply to the slot test.** -/
theorem prod_Yinc (σ : Finset x.V) (r : Replay d x.t) (js : List (Option ℕ))
    (hf : ∀ v ∈ words r.work, v.st.unfinished = false)
    (hl : js.length = (P7.leaves (words r.work)).length) :
    ∏ k : Inc r, Yinc x w σ r js k = (P7.slotTest x w r.src σ (words r.work) js : ℂ) := by
  rw [Fintype.prod_sum_type]
  unfold P7.slotTest
  rw [Complex.ofReal_mul]
  congr 1
  · rw [leaves_eq _ hf] at hl ⊢
    rw [List.zipWith_map_left, zipWith_prod _ _ _ (by simpa using hl), Complex.ofReal_prod]
    rfl
  · rw [forward_eq _ hf, List.map_map, ← Fin.prod_univ_fun_getElem, Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    simp [Yinc]

end Product

section Piece
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)

/-- **6g6 `DetCube` holds.** -/
theorem detCube_proof : DetCube hd Q ε h p x := by
  intro _ w _ r hr σ _ js hjs V hV hface hval
  have hfin : r ∈ finals L₀ p x (permanents x.P w) := (List.mem_filter.mp hr).1
  have hu := D3.finished L₀ p x _ r hfin
  have hf : ∀ v ∈ words r.work, v.st.unfinished = false := by
    intro v hv
    have hv' : Item.wd v ∈ r.work := by
      unfold words at hv
      obtain ⟨it, hit, he⟩ := List.mem_filterMap.mp hv
      cases it with
      | wd v' => cases he; exact hit
      | ob => cases he
    have := List.any_eq_false.mp hu _ hv'
    simpa [Item.isUnf] using this
  have hl : js.length = (P7.leaves (words r.work)).length := by
    obtain ⟨β, _, hβ⟩ := Finset.mem_image.mp hjs
    rw [← hβ, P7.joint, List.length_map]
  let Y := Yinc x w σ r js
  have hpt : ∀ u ∈ SCCube.unitCube (D8.Dart x), ∀ φ : D8.Dart x → ℝ,
      ChoiceSum L₀ p x w (P7.slot0 hd) σ r js u φ =
        SCCube.k10Sum univ Y (fun k q e => SCCube.Bmat V k q e u)
          (fun q => Hid2.phaseVal (φ q)) := by
    intro u hu φ
    exact choiceSum_eq _ _ _ _ _ Y (fun k q e => SCCube.Bmat V k q e u)
      (fun q => Hid2.phaseVal (φ q)) (hval u hu φ).1 (hval u hu φ).2
  have hk := SC.KID.kid_k10_cont (Q := D8.Dart x) (ι := Inc r) univ Y V hV hface
  calc (∫ u, ∫ φ, ChoiceSum L₀ p x w (P7.slot0 hd) σ r js u φ ∂Hid2.phaseLaw ∂Hid2.cubeLaw)
      = ∫ u, ∫ φ, SCCube.k10Sum univ Y (fun k q e => SCCube.Bmat V k q e u)
          (fun q => Hid2.phaseVal (φ q)) ∂Hid2.phaseLaw ∂Hid2.cubeLaw := by
        refine integral_congr_ae ?_
        filter_upwards [ae_unitCube x] with u hu
        exact integral_congr_ae (Filter.Eventually.of_forall fun φ => hpt u hu φ)
    _ = ∏ k ∈ univ, Y k := hk.symm
    _ = _ := prod_Yinc x w σ r js hf hl

end Piece

end CritFPTAS.CA1V2J.P7K.S6.G
end
