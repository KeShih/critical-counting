import CritFPTAS.CA1V2_P7_alt_agy_Z4

/-!
# CA-1 v2, P7K, Step 4 (piece 4c, pins). The pins of an actual tree avoid the active set

projection.md:104: "Every surviving genuine terminal avoids `𝒜`, since an active terminal has all
its occurrences promoted with certainty. Every new pin avoids `𝒜` since its promotion requires a
positive incoming mark probability." And projection.md:122 (§4): "In all these operations the
only possible active terminal arguments not covered by the original masks are the forced
omissions `T_z`, at neighbors of `z`."

`leaves_inactive_forced` is agy `inactive_leaves_of_status_pos` (CA1V2_P7_alt_agy_Z4.lean:116)
for the marks read by `D8.heat` (CA1V2_D8.lean:180): the statuses whose terminal parent is the
heat-bath vertex `Z` forced absent, and the statuses changed only at darts of fractional
promotion probability (the forced statuses of a remote matrix input, CA1V2_D8.lean:220). Under a
positive status weight every labelled pin of the promoted layout is inactive (for the darts of
`G[S]`, `D7.mem_act_PS`) or adjacent to `Z`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S4c
open Finset MeasureTheory AH ReadoutAsm CA2 SC.Phi SC.Words D8
open CritFPTAS.Probe2Layout CritFPTAS.Probe2Layout.PTree
open CritFPTAS.SCCutsPre (Cut IsCut)

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d : ℕ} (L : Plan d) (p : Par) (x : Instc d)

/-- A leaf of a promoted tree is an unpromoted leaf or a node with a promoted leaf child. -/
theorem promAt_leaf_cases : ∀ (t : PTree (d - 1)) (st' : SC.Proj.Pos (d - 1) → Bool)
    (γ : SC.Proj.Pos (d - 1)), γ ∈ SC.Proj.leaves (SC.Proj.promAt t st') →
    (γ ∈ SC.Proj.leaves t ∧ (γ ≠ [] → st' γ = false)) ∨
    (γ ∈ SC.Proj.nodes t ∧ ∃ k : Fin (d - 1 + 1),
      γ ++ [k] ∈ SC.Proj.leaves t ∧ st' (γ ++ [k]) = true) := by
  intro t
  induction t with
  | leaf =>
    intro st' γ hγ
    obtain rfl := CompT11.N.mem_leaves_leaf_t11.mp hγ
    exact Or.inl ⟨CompT11.N.mem_leaves_leaf_t11.mpr rfl, fun h => absurd rfl h⟩
  | node c ih =>
    intro st' γ hγ
    simp only [SC.Proj.promAt] at hγ
    split_ifs at hγ with hex
    · obtain rfl := CompT11.N.mem_leaves_leaf_t11.mp hγ
      obtain ⟨k, hlf, hstk⟩ := hex
      have hck : c k = leaf := by cases h : c k <;> simp [h, SC.Proj.isLeaf] at hlf ⊢
      refine Or.inr ⟨CompT11.nil_mem_nodes_node_t11 c, k, ?_, hstk⟩
      exact CompT11.N.mem_leaves_node_t11.mpr ⟨k, [], rfl, by rw [hck]; exact CompT11.N.mem_leaves_leaf_t11.mpr rfl⟩
    · obtain ⟨j, γ', rfl, hγ'⟩ := CompT11.N.mem_leaves_node_t11.mp hγ
      rcases ih j (fun δ => st' (j :: δ)) γ' hγ' with ⟨hL, hstF⟩ | ⟨hN, k, hLk, hstk⟩
      · refine Or.inl ⟨CompT11.N.mem_leaves_node_t11.mpr ⟨j, γ', rfl, hL⟩, fun _ => ?_⟩
        cases γ' with
        | nil =>
          have hcj : c j = leaf := by
            cases h : c j with
            | leaf => rfl
            | node c' =>
              rw [h] at hL
              obtain ⟨_, _, hc, _⟩ := CompT11.N.mem_leaves_node_t11.mp hL
              cases hc
          by_contra htrue
          have hst' : st' [j] = true := by cases h : st' [j] <;> simp_all
          exact hex ⟨j, by rw [hcj]; rfl, hst'⟩
        | cons k' γ'' => exact hstF (by simp)
      · exact Or.inr ⟨(CompT11.mem_nodes_cons_t11 j γ').mpr hN, k,
          CompT11.N.mem_leaves_node_t11.mpr ⟨j, γ' ++ [k], rfl, hLk⟩, hstk⟩

/-- **Pins of the heat-bath tree avoid the active set.** With the marks of `D8.heat` (statuses
with terminal parent `Z` forced absent) built from a status function `pm'` that differs from the
actual one only at darts of fractional promotion probability, every labelled pin of the
promoted layout is inactive or adjacent to `Z`. -/
theorem leaves_inactive_mk (w : Word d x.t)
    {j : ℕ} {s₀ : Fin d} {u₀ : x.V} {i : D6.Index d x.t} {n : ℕ}
    (hphys : D6.physical x w i = some (j, s₀))
    (hpre : D6.previous x w j = none → D6.vertex x w j = x.P.root)
    (hpre_adj : ∀ v', D6.previous x w j = some v' → x.P.G.Adj v' (D6.vertex x w j))
    (hcut : IsCut x.P.GS (d - 1 + 1) u₀ (some (D8.slot x w i n).u) (D8.slot x w i n).c)
    (e : D8.Deform d)
    (u : D8.Dart x → ℝ) (s : (D6.hidden x L p).toV2.St → Bool)
    (hstat : Hid2.statusLaw (D6.Grid L p x).hProm (D6.hidden x L p).toV2.stDart u s ≠ 0)
    (Z : x.V) (mk : D8.Dart x → Bool)
    (hmk : ∀ q : D8.Dart x, x.P.G.Adj q.1 q.2 →
      mk q ≠ D6.promote x w (D6.statusOf x (D6.hidden x L p) s) (D6.physical x w i) q.1 q.2 →
      (mk q = false ∧ q.2 = Z) ∨
        ((D6.Grid L p x).hProm (u q) ≠ 0 ∧ (D6.Grid L p x).hProm (u q) ≠ 1))
    (M : D8.Mask d) (hM1 : ∀ γ ∈ M, (CompT11.layLab (D8.slot x w i n).c γ).isSome)
    (hM2 : D8.terminals x (D6.Grid L p x) (D8.slot x w i n) e ⊆ M) :
    let K := D6.Grid L p x
    let D := D8.slot x w i n
    let pins := D8.terminals x K D e
    let st := D8.marks x D M mk
    ∀ γ ∈ SC.Proj.leaves (SC.Proj.promAt (D8.layout x K D e) st), ∀ y,
      CompT11.layLab D.c γ = some y →
        y ∉ Hid2.act (D7.PS x) K.hProm u ∨ x.P.GS.Adj y Z := by
  intro K D pins st
  let pm : D8.Dart x → Bool := fun q => D6.promote x w (D6.statusOf x (D6.hidden x L p) s)
    (D6.physical x w i) q.1 q.2
  have hkey_mem : ∀ q : D8.Dart x, x.P.G.Adj q.1 q.2 →
      ∃ k : (D6.hidden x L p).toV2.St,
        (D6.hidden x L p).toV2.stDart k = q ∧ pm q = s k := by
    intro q hq
    let raw : Hid3.StKey x.V d 1 :=
      (D6.vertex x w j, ((D6.previous x w j).getD x.P.root, D6.vertex x w j), s₀, q, 0)
    have hraw : raw ∈ D6.keys x := by
      unfold D6.keys
      refine mem_filter.mpr ⟨mem_univ _, rfl, ?_, hq⟩
      cases hp0 : D6.previous x w j with
      | none =>
        right
        simp only [raw, hp0, Option.getD_none]
        exact Prod.ext rfl (hpre hp0)
      | some v' =>
        left
        simp only [raw, hp0, Option.getD_some]
        exact hpre_adj v' hp0
    let k : (D6.hidden x L p).toV2.St := ⟨raw, hraw⟩
    have hstOf : (D6.hidden x L p).stOfD (D6.vertex x w j)
        ((D6.previous x w j).getD x.P.root, D6.vertex x w j) s₀ q = some k := by
      unfold Hid3.HidIdx3.stOfD
      exact dif_pos hraw
    refine ⟨k, rfl, ?_⟩
    simp only [pm, D6.promote, hphys, D6.statusOf, hstOf]
  have hpm_ne0 : ∀ q : D8.Dart x, x.P.G.Adj q.1 q.2 → pm q = true → K.hProm (u q) ≠ 0 := by
    intro q hq hpm
    obtain ⟨k, hdart, hsk⟩ := hkey_mem q hq
    have hsk' : s k = true := hsk.symm.trans hpm
    have hne := Finset.prod_ne_zero_iff.mp hstat k (mem_univ k)
    simpa [hsk', hdart] using hne
  have hpm_ne1 : ∀ q : D8.Dart x, x.P.G.Adj q.1 q.2 → pm q = false → K.hProm (u q) ≠ 1 := by
    intro q hq hpm
    obtain ⟨k, hdart, hsk⟩ := hkey_mem q hq
    have hsk' : s k = false := hsk.symm.trans hpm
    have hne := Finset.prod_ne_zero_iff.mp hstat k (mem_univ k)
    simp only [hsk', Bool.false_eq_true, ↓reduceIte, hdart] at hne
    exact fun h1 => hne (by rw [h1, sub_self])
  -- `mk` false at a dart ⇒ `h ≠ 1` or the parent is `Z`; `mk` true ⇒ `h ≠ 0`
  have hmk_ne1 : ∀ q : D8.Dart x, x.P.G.Adj q.1 q.2 → mk q = false →
      K.hProm (u q) ≠ 1 ∨ q.2 = Z := by
    intro q hq hf
    by_cases hc : mk q = pm q
    · exact .inl (hpm_ne1 q hq (hc ▸ hf))
    · rcases hmk q hq hc with h | h
      · exact .inr h.2
      · exact .inl h.2
  have hmk_ne0 : ∀ q : D8.Dart x, x.P.G.Adj q.1 q.2 → mk q = true → K.hProm (u q) ≠ 0 := by
    intro q hq ht
    by_cases hc : mk q = pm q
    · exact hpm_ne0 q hq (hc ▸ ht)
    · rcases hmk q hq hc with h | h
      · rw [h.1] at ht; cases ht
      · exact h.1
  have hG_of_GS : ∀ {a b : x.V}, x.P.GS.Adj a b → x.P.G.Adj a b := fun h => h.1
  have hlayout_ne_leaf : D8.layout x K D e ≠ leaf := by
    have hrootS : ([] : List (Fin (d - 1 + 1 + 1))) ∈ D.c.S := hcut.root_mem
    have hT0 : T0D D ≠ leaf := by
      unfold T0D CompT11.layT
      simp [CompT11.treeOf, hrootS]
    cases e with
    | none => exact hT0
    | some sv =>
      unfold D8.layout
      cases ht : T0D D with
      | leaf => exact absurd ht hT0
      | node c =>
        simp only [SC.Proj.shortAt]
        split_ifs
        · simp [PTree.cap]
        · simp
  have hnil_not_leaf : ([] : SC.Proj.Pos (d - 1)) ∉ SC.Proj.leaves (D8.layout x K D e) := by
    cases h : D8.layout x K D e with
    | leaf => exact absurd h hlayout_ne_leaf
    | node c =>
      intro hm
      obtain ⟨_, _, hc, _⟩ := CompT11.N.mem_leaves_node_t11.mp hm
      cases hc
  intro γ hγ y hy
  by_cases hact : y ∈ Hid2.act (D7.PS x) K.hProm u
  swap
  · exact .inl hact
  have hact' := (D7.mem_act_PS x K.hProm u y).mp hact
  rcases promAt_leaf_cases (D8.layout x K D e) st γ hγ with ⟨hL, hstF⟩ | ⟨hN, k, hLk, hstk⟩
  · have hne : γ ≠ [] := fun h0 => hnil_not_leaf (h0 ▸ hL)
    have hst0 := hstF hne
    have hpin : γ ∈ M := hM2 (by
      unfold D8.terminals
      exact mem_filter.mpr ⟨hL, by rw [hy]; rfl⟩)
    have hpar_adjGS : x.P.GS.Adj y (D8.occEdgeD D γ).2 := by
      obtain ⟨δ, hδ, hwδ, hlabδ⟩ := CompT11.layLab_word_t11 D.c hcut.root_mem hy
      obtain ⟨α, i₀, hwa, rfl⟩ := P7.altAgy.wordOf_dropLast hne hwδ
      have hadj_gs := hcut.adj (α ++ [i₀]) hδ (by simp)
      rw [List.dropLast_concat] at hadj_gs
      have hpar_lab : D8.zVD D γ.dropLast = D.c.lab α := by
        simp [D8.zVD, CompT11.layLab, hwa]
      have hocc2 : (D8.occEdgeD D γ).2 = D.c.lab α := by
        simp [D8.occEdgeD, hne, hpar_lab]
      rw [hocc2, ← hlabδ]
      exact hadj_gs.symm
    have hocc1 : (D8.occEdgeD D γ).1 = y := by simp [D8.occEdgeD, D8.zVD, hy]
    have hpair : D8.occEdgeD D γ = (y, (D8.occEdgeD D γ).2) := Prod.ext hocc1 rfl
    have hmark : mk (D8.occEdgeD D γ) = false := by
      simpa [st, D8.marks, hpin] using hst0
    have hGadj : x.P.G.Adj (D8.occEdgeD D γ).1 (D8.occEdgeD D γ).2 := hocc1 ▸ hG_of_GS hpar_adjGS
    rcases hmk_ne1 (D8.occEdgeD D γ) hGadj hmark with hne1 | hZ
    · have heq1 := (hact' (D8.occEdgeD D γ).2 hpar_adjGS).1
      rw [hpair] at hne1
      exact absurd heq1 hne1
    · exact .inr (hZ ▸ hpar_adjGS)
  · have hst_true : γ ++ [k] ∈ M ∧ mk (D8.occEdgeD D (γ ++ [k])) = true := by
      simpa [st, D8.marks, Bool.and_eq_true, decide_eq_true_eq] using hstk
    have hsome_k : (CompT11.layLab D.c (γ ++ [k])).isSome := hM1 _ hst_true.1
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hsome_k
    have hocc : D8.occEdgeD D (γ ++ [k]) = (c, y) := by
      simp [D8.occEdgeD, D8.zVD, hc, hy]
    have hadj_cyGS : x.P.GS.Adj c y := by
      obtain ⟨δ, hδ, hwδ, hlabδ⟩ := CompT11.layLab_word_t11 D.c hcut.root_mem hc
      obtain ⟨α, i₀, hwa, rfl⟩ := P7.altAgy.wordOf_dropLast (by simp : γ ++ [k] ≠ []) hwδ
      rw [List.dropLast_concat] at hwa
      have hya : D.c.lab α = y := by
        simpa [CompT11.layLab, hwa] using hy
      have hadj_gs := hcut.adj (α ++ [i₀]) hδ (by simp)
      rw [List.dropLast_concat, hya, hlabδ] at hadj_gs
      exact hadj_gs.symm
    rw [hocc] at hst_true
    have hne0 := hmk_ne0 (c, y) (hG_of_GS hadj_cyGS) hst_true.2
    have heq0 := (hact' c hadj_cyGS.symm).2
    exact absurd heq0 hne0


/-- The marks of `D8.heat` (CA1V2_D8.lean:180): statuses with terminal parent `Z` forced absent,
built from a status function `pm'` that differs from the actual one only at darts of fractional
promotion probability. -/
theorem leaves_inactive_forced (w : Word d x.t)
    {j : ℕ} {s₀ : Fin d} {u₀ : x.V} {i : D6.Index d x.t} {n : ℕ}
    (hphys : D6.physical x w i = some (j, s₀))
    (hpre : D6.previous x w j = none → D6.vertex x w j = x.P.root)
    (hpre_adj : ∀ v', D6.previous x w j = some v' → x.P.G.Adj v' (D6.vertex x w j))
    (hcut : IsCut x.P.GS (d - 1 + 1) u₀ (some (D8.slot x w i n).u) (D8.slot x w i n).c)
    (e : D8.Deform d)
    (u : D8.Dart x → ℝ) (s : (D6.hidden x L p).toV2.St → Bool)
    (hstat : Hid2.statusLaw (D6.Grid L p x).hProm (D6.hidden x L p).toV2.stDart u s ≠ 0)
    (Z : x.V) (pm' : D8.Dart x → Bool)
    (hpm' : ∀ q : D8.Dart x, x.P.G.Adj q.1 q.2 →
      pm' q ≠ D6.promote x w (D6.statusOf x (D6.hidden x L p) s) (D6.physical x w i) q.1 q.2 →
      (D6.Grid L p x).hProm (u q) ≠ 0 ∧ (D6.Grid L p x).hProm (u q) ≠ 1)
    (M : D8.Mask d) (hM1 : ∀ γ ∈ M, (CompT11.layLab (D8.slot x w i n).c γ).isSome)
    (hM2 : D8.terminals x (D6.Grid L p x) (D8.slot x w i n) e ⊆ M) :
    let K := D6.Grid L p x
    let D := D8.slot x w i n
    let st := D8.marks x D M (fun q => if q.2 = Z then false else pm' q)
    ∀ γ ∈ SC.Proj.leaves (SC.Proj.promAt (D8.layout x K D e) st), ∀ y,
      CompT11.layLab D.c γ = some y →
        y ∉ Hid2.act (D7.PS x) K.hProm u ∨ x.P.GS.Adj y Z := by
  intro K D st
  refine leaves_inactive_mk L p x w hphys hpre hpre_adj hcut e u s hstat Z _ ?_ M hM1 hM2
  intro q hq hne
  by_cases hZ : q.2 = Z
  · exact .inl ⟨by simp [hZ], hZ⟩
  · refine .inr (hpm' q hq ?_)
    simpa [hZ] using hne

end CritFPTAS.CA1V2J.P7K.S4c
end
