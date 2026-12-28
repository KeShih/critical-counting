import CritFPTAS.CA1V2_P7K_S6_I

/-!
# CA-1 v2, P7K, Step 6, piece 6f, part 1 (`6f1 arms_nodes`). Label paths and layout nodes

The rows of `D4.outputs` (CA1V2_D4.lean:283) are issued along the arms `D4.arms … false`, the
remote matrix inputs along `D4.arms … true` (CA1V2_D4.lean:248). Both lists have no repeats
(`arms_nodup`). A layout node `z` has its arm `armPath D z` in `D4.arms … false`, ending at
`zVD D z` (`node_arm`, from agy `arm_inj_and_mem`, CA1V2_P7_alt_agy_Cuts.lean:1055); the arm of a
pin `γ` lies in `D4.arms … true` and ends with the edge `occEdgeD D γ` (`pin_arm`).
`outputs_nodes`: a node-indexed sum over `D4.outputs` reads only the rows of the node's arm.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S6.F6
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words
open ConcreteC (vEnc vDec)
open CritFPTAS.SCCutsPre (Cut IsCut)

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d : ℕ}

/-! ### Generic list sums -/

theorem sum_map_flatMap {α β : Type*} (l : List α) (g : α → List β) (f : β → ℂ) :
    ((l.flatMap g).map f).sum = (l.map fun a => ((g a).map f).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]

theorem sum_map_filterMap {α β : Type*} (l : List α) (g : α → Option β) (f : β → ℂ) :
    ((l.filterMap g).map f).sum = (l.map fun a => ((g a).map f).getD 0).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.filterMap_cons]
    cases h : g a <;> simp [h, ih]

theorem sum_map_filter {α : Type*} (l : List α) (P : α → Bool) (f : α → ℂ) :
    ((l.filter P).map f).sum = (l.map fun a => if P a = true then f a else 0).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.filter_cons]
    cases h : P a <;> simp [h, ih]

theorem list_sum_finset_sum {α ι : Type*} (l : List α) (N : Finset ι) (F : α → ι → ℂ) :
    (l.map fun a => ∑ z ∈ N, F a z).sum = ∑ z ∈ N, (l.map fun a => F a z).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, Finset.sum_add_distrib]

theorem list_sum_ite {α : Type*} (l : List α) (c : Prop) [Decidable c] (f : α → ℂ) :
    (l.map fun a => if c then f a else 0).sum = if c then (l.map f).sum else 0 := by
  split_ifs <;> simp

/-! ### Vertex and dart codes -/

section Codes
variable (x : Instc d)

theorem vEnc_inj : Function.Injective (vEnc (V := x.V)) := fun a b h => by
  have := congrArg (vDec x.P) h
  simpa [ConcreteC.vDec_vEnc] using this

theorem map_vEnc_inj : Function.Injective (List.map (vEnc (V := x.V))) :=
  List.map_injective_iff.mpr (vEnc_inj x)

theorem dart_inj : Function.Injective (D4.dart (V := x.V)) := by
  intro a b h
  obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.mp h
  exact Prod.ext (vEnc_inj x h1) (vEnc_inj x h2)

theorem undart_dart (q : D4.Dart x.V) : D4.undart x (D4.dart q) = q := by
  simp [D4.undart, D4.dart, Nat.unpair_pair, ConcreteC.vDec_vEnc]

end Codes

/-! ### `D4.routes` has no repeats -/

section Routes
variable (x : Instc d)

theorem routes_block_prefix (pin : Bool) (n : ℕ) (path : List x.V) (y : x.V)
    (hrec : ∀ l ∈ D4.routes x pin n path y, (path ++ [y]) <+: l) (l : List x.V)
    (hl : l ∈ (if y ∈ path then (if pin then [path ++ [y]] else []) else
      D4.routes x pin n path y)) :
    (path ++ [y]) <+: l := by
  split_ifs at hl with h1 h2
  · obtain rfl := List.mem_singleton.mp hl
    exact List.prefix_refl _
  · simp at hl
  · exact hrec l hl

theorem routes_block_nodup (pin : Bool) (n : ℕ) (path : List x.V) (y : x.V)
    (hrec : (D4.routes x pin n path y).Nodup) :
    (if y ∈ path then (if pin then [path ++ [y]] else []) else
      D4.routes x pin n path y).Nodup := by
  split_ifs
  · exact List.nodup_singleton _
  · exact List.nodup_nil
  · exact hrec

theorem routes_prefix (pin : Bool) : ∀ (n : ℕ) (pre : List x.V) (z : x.V),
    ∀ l ∈ D4.routes x pin n pre z, (pre ++ [z]) <+: l := by
  intro n
  induction n with
  | zero =>
    intro pre z l hl
    simp only [D4.routes, List.mem_singleton] at hl
    subst hl
    exact List.prefix_refl _
  | succ n ih =>
    intro pre z l hl
    simp only [D4.routes, List.mem_cons, List.mem_flatMap] at hl
    rcases hl with rfl | ⟨y, -, hy⟩
    · exact List.prefix_refl _
    · exact (List.prefix_append _ _).trans
        (routes_block_prefix x pin n (pre ++ [z]) y (ih (pre ++ [z]) y) l hy)

theorem routes_nodup (pin : Bool) : ∀ (n : ℕ) (pre : List x.V) (z : x.V),
    (D4.routes x pin n pre z).Nodup := by
  intro n
  induction n with
  | zero => intro pre z; simp [D4.routes]
  | succ n ih =>
    intro pre z
    have hpre := routes_prefix x pin n
    simp only [D4.routes]
    refine List.nodup_cons.mpr ⟨?_, List.nodup_flatMap.mpr
      ⟨fun y _ => routes_block_nodup x pin n _ y (ih _ y), ?_⟩⟩
    · intro hmem
      obtain ⟨y, -, hy⟩ := List.mem_flatMap.mp hmem
      have hlen := (routes_block_prefix x pin n (pre ++ [z]) y (hpre (pre ++ [z]) y) _ hy).length_le
      simp at hlen
    · refine List.Pairwise.imp (fun {y₁ y₂} hne => ?_) (Finset.nodup_toList _)
      intro l hl₁ hl₂
      apply hne
      have h1 := routes_block_prefix x pin n (pre ++ [z]) y₁ (hpre (pre ++ [z]) y₁) l hl₁
      have h2 := routes_block_prefix x pin n (pre ++ [z]) y₂ (hpre (pre ++ [z]) y₂) l hl₂
      have heq := (List.prefix_of_prefix_length_le h1 h2 (by simp)).eq_of_length (by simp)
      simpa using heq

theorem arms_nodup (w : Word d x.t) (i : ℕ) (s : Fin d) (pin : Bool) :
    (D4.arms x w i s pin).Nodup := by
  unfold D4.arms
  split
  · exact List.nodup_nil
  · exact routes_nodup x pin _ _ _

end Routes

/-! ### Arms of tree positions -/

theorem mapM_id_snoc {α : Type*} (l : List (Option α)) (a : Option α) :
    (l ++ [a]).mapM id = (l.mapM id).bind fun vs => a.map fun v => vs ++ [v] := by
  rw [List.mapM_append]
  rcases h : l.mapM id with _ | vs <;> rcases a with _ | v <;> simp

theorem armOf_snoc {V : Type*} {n : ℕ} (u : V) (lab : SC.Proj.Pos n → Option V)
    (p : SC.Proj.Pos n) (c : Fin (n + 1)) :
    SCShort.armOf u lab (p ++ [c]) =
      (SCShort.armOf u lab p).bind fun A => (lab (p ++ [c])).map fun v => A ++ [v] := by
  have hpref : (List.range ((p ++ [c]).length + 1)).map (fun k => lab ((p ++ [c]).take k)) =
      (List.range (p.length + 1)).map (fun k => lab (p.take k)) ++ [lab (p ++ [c])] := by
    rw [List.length_append, List.length_singleton,
      show List.range (p.length + 1 + 1) = List.range (p.length + 1) ++ [p.length + 1] from
        List.range_succ, List.map_append, List.map_singleton]
    congr 1
    · refine List.map_congr_left fun k hk => ?_
      rw [List.take_append_of_le_length (by have := List.mem_range.mp hk; omega)]
    · rw [List.take_of_length_le (by simp)]
  unfold SCShort.armOf
  simp only [hpref, mapM_id_snoc]
  rcases h : ((List.range (p.length + 1)).map fun k => lab (p.take k)).mapM id with _ | vs
  · simp
  · rcases lab (p ++ [c]) with _ | v <;> simp

/-- The last edge `(last, second to last)` of a vertex list, as read by `D4.inputs`. -/
def lastEdge {V : Type*} (path : List V) : Option (V × V) :=
  match path.reverse with
  | v :: a :: _ => some (v, a)
  | _ => none

theorem lastEdge_snoc2 {V : Type*} (B : List V) (a v : V) :
    lastEdge (B ++ [a] ++ [v]) = some (v, a) := by
  simp [lastEdge]

/-- The arm of a tree position of a slot (`SCShort.armOf`, shortening.md:7). -/
def armPath {x : Instc d} (D : D8.SlotD x.V d) (z : SC.Proj.Pos (d - 1)) : List x.V :=
  (SCShort.armOf D.u (CompT11.layLab D.c) z).getD []

section Arms
variable (x : Instc d)

theorem node_lab {D : D8.SlotD x.V d} {z : SC.Proj.Pos (d - 1)}
    (hz : z ∈ SC.Proj.nodes (D8.T0D D)) : (CompT11.layLab D.c z).isSome := by
  obtain ⟨γ, _, hw, _⟩ := CompT11.nodes_layT_t11 D.c hz
  simp [CompT11.layLab, hw]

theorem layout_nodes_sub {K : PhiConst2} {D : D8.SlotD x.V d} {sdef : D8.Deform d} :
    SC.Proj.nodes (D8.layout x K D sdef) ⊆ SC.Proj.nodes (D8.T0D D) := by
  cases sdef with
  | none => exact Finset.Subset.rfl
  | some sv => exact (P7.altAgy.allPos_shortAt_sub K.bblk sv.1 (D8.T0D D)).1

theorem terminals_sub {K : PhiConst2} {D : D8.SlotD x.V d} {sdef : D8.Deform d}
    {γ : SC.Proj.Pos (d - 1)} (hγ : γ ∈ D8.terminals x K D sdef) :
    γ ∈ SC.Proj.nodes (D8.T0D D) ∪ SC.Proj.leaves (D8.T0D D) ∧
      (CompT11.layLab D.c γ).isSome := by
  obtain ⟨hL, hS⟩ := Finset.mem_filter.mp hγ
  refine ⟨?_, hS⟩
  cases sdef with
  | none => exact Finset.mem_union_right _ hL
  | some sv => exact (P7.altAgy.allPos_shortAt_sub K.bblk sv.1 (D8.T0D D)).2 hL

variable (w : Word d x.t) {j : ℕ} {s : Fin d} {u₀ : x.V} {D : D8.SlotD x.V d}
  (hDu : D.u = D6.vertex x w j) (hroot : D4.slotRoot x w j s = some u₀)
  (hadj : x.P.GS.Adj D.u u₀) (hcut : IsCut x.P.GS (d - 1 + 1) u₀ (some D.u) D.c)
include hDu hroot hadj hcut

/-- A node's arm: an arm of the slot in `D4.arms … false`, ending at the node's vertex. -/
theorem node_arm {z : SC.Proj.Pos (d - 1)} (hz : z ∈ SC.Proj.nodes (D8.T0D D)) :
    SCShort.armOf D.u (CompT11.layLab D.c) z = some (armPath D z) ∧
      armPath D z ∈ D4.arms x w j s false ∧
      (armPath D z).getLast?.getD x.P.root = D8.zVD D z := by
  obtain ⟨A, hA, -, hlast, -, -, hnode, -⟩ :=
    (P7.altAgy.arm_inj_and_mem x w hDu hroot hadj hcut).1 z (Finset.mem_union_left _ hz)
      (node_lab x hz)
  have hP : armPath D z = A := by simp [armPath, hA]
  rw [hP]
  refine ⟨hA, (hnode hz).2, ?_⟩
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (node_lab x hz)
  rw [hlast, hv]
  simp [D8.zVD, hv]

/-- A pin's arm: an arm of the slot in `D4.arms … true` whose last edge is `occEdgeD D γ`. -/
theorem pin_arm {K : PhiConst2} {sdef : D8.Deform d} {γ : SC.Proj.Pos (d - 1)}
    (hγ : γ ∈ D8.terminals x K D sdef) :
    ∃ A : List x.V, D8.arm x D γ = some (A.map vEnc) ∧ A ∈ D4.arms x w j s true ∧
      lastEdge A = some (D8.occEdgeD D γ) := by
  obtain ⟨hpos, hsome⟩ := terminals_sub x hγ
  have hmem := P7.altAgy.arm_inj_and_mem x w hDu hroot hadj hcut
  obtain ⟨A, hA, hhead, hlast, hlen, -, -, htrue⟩ := hmem.1 γ hpos hsome
  refine ⟨A, by simp [D8.arm, hA], htrue, ?_⟩
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hsome
  by_cases hne : γ = []
  · subst hne
    rw [hv] at hlast
    match A, hhead, hlast, hlen with
    | [a, b], hhead, hlast, _ =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
      subst hhead hlast
      simp [lastEdge, D8.occEdgeD, D8.zVD, hv]
  · have hsplit : γ = γ.dropLast ++ [γ.getLast hne] := (List.dropLast_append_getLast hne).symm
    have hpar : γ.dropLast ∈ SC.Proj.nodes (D8.T0D D) :=
      P7.altAgy.wordOf_parent_mem_nodes hpos hne
    obtain ⟨A', hA', -, hlast', -, -, -, -⟩ :=
      hmem.1 γ.dropLast (Finset.mem_union_left _ hpar) (node_lab x hpar)
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (node_lab x hpar)
    have hsnoc := armOf_snoc D.u (CompT11.layLab D.c) γ.dropLast (γ.getLast hne)
    rw [← hsplit, hA, hA', hv] at hsnoc
    simp only [Option.map_some, Option.bind_some, Option.some.injEq] at hsnoc
    subst hsnoc
    rw [ha] at hlast'
    have hA'ne : A' ≠ [] := by
      rintro rfl
      simp at hlast'
    have hA'split : A' = A'.dropLast ++ [a] := by
      have h1 := List.dropLast_append_getLast hA'ne
      rw [List.getLast?_eq_some_getLast hA'ne, Option.some.injEq] at hlast'
      rw [hlast'] at h1
      exact h1.symm
    rw [hA'split, lastEdge_snoc2]
    simp [D8.occEdgeD, hne, D8.zVD, hv, ha]

end Arms

/-! ### The rows of one arm -/

section ArmRows
variable (x : Instc d) (w : Word d x.t)

/-- The physical row of an arm (CA1V2_D4.lean:286). -/
def physRow (i : ℕ) (s : Fin d) (path : List x.V) : RowD :=
  { D4.vacant i s .phys with
    site := some (vEnc (path.getLast?.getD x.P.root)), legs := [path.map vEnc],
    tag := some (Nat.pair 0 (vEnc (path.getLast?.getD x.P.root))) }

/-- The auxiliary row of an arm at an incident dart (CA1V2_D4.lean:290). -/
def auxRow (i : ℕ) (s : Fin d) (path : List x.V) (q : D4.Dart x.V) : RowD :=
  { physRow x i s path with
    ch := .aux, phase := some (D4.dart q), tag := some (Nat.pair 1 (D4.dart q)) }

/-- The matrix row of an arm with output `q`, input `e` and test legs (CA1V2_D4.lean:293). -/
def matRow (i : ℕ) (s : Fin d) (path : List x.V) (q e : D4.Dart x.V)
    (test : List (List ℕ)) : RowD :=
  { auxRow x i s path q with
    ch := .mat, matIO := some (D4.dart q, D4.dart e), tag := none,
    legs := path.map vEnc :: test }

/-- The rows of `D4.outputs` issued along one arm. -/
def armRows (i : ℕ) (s : Fin d) (path : List x.V) : List RowD :=
  physRow x i s path :: ((SC.Cover.incTags x.P.GS (path.getLast?.getD x.P.root)).toList.flatMap
    fun q => auxRow x i s path q ::
      ((D4.inputs x w i s (path.getLast?.getD x.P.root)).filterMap fun et =>
        if q = et.1 then none else some (matRow x i s path q et.1 et.2)))

theorem outputs_eq (i : ℕ) (s : Fin d) :
    D4.outputs x w i s = (D4.arms x w i s false).flatMap (armRows x w i s) := rfl

theorem mainLeg_armRows {i : ℕ} {s : Fin d} {path : List x.V} {lab : RowD}
    (hlab : lab ∈ armRows x w i s path) : D4.mainLeg lab = path.map vEnc := by
  unfold armRows at hlab
  rcases List.mem_cons.mp hlab with rfl | hlab
  · rfl
  · obtain ⟨q, -, hlab⟩ := List.mem_flatMap.mp hlab
    rcases List.mem_cons.mp hlab with rfl | hlab
    · rfl
    · obtain ⟨et, -, hlab⟩ := List.mem_filterMap.mp hlab
      split_ifs at hlab
      obtain rfl := Option.some.inj hlab
      rfl

theorem armRows_sum (i : ℕ) (s : Fin d) (path : List x.V) (c : RowD → ℂ) :
    ((armRows x w i s path).map c).sum = c (physRow x i s path) +
      ∑ q ∈ SC.Cover.incTags x.P.GS (path.getLast?.getD x.P.root),
        (c (auxRow x i s path q) +
          ((D4.inputs x w i s (path.getLast?.getD x.P.root)).map fun et =>
            if q = et.1 then 0 else c (matRow x i s path q et.1 et.2)).sum) := by
  unfold armRows
  rw [List.map_cons, List.sum_cons, sum_map_flatMap, Finset.sum_map_toList]
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [List.map_cons, List.sum_cons, sum_map_filterMap]
  congr 2
  refine List.map_congr_left fun et _ => ?_
  split_ifs <;> simp

end ArmRows

/-! ### Node sums over `D4.outputs` -/

section NodeSum
variable (x : Instc d) (w : Word d x.t)

/-- Each node's arm, among the listed arms, contributes once. -/
theorem sum_arms_nodes (D : D8.SlotD x.V d) (N : Finset (SC.Proj.Pos (d - 1)))
    (arms : List (List x.V)) (hnd : arms.Nodup)
    (hN : ∀ z ∈ N, SCShort.armOf D.u (CompT11.layLab D.c) z = some (armPath D z) ∧
      armPath D z ∈ arms)
    (G : List x.V → SC.Proj.Pos (d - 1) → ℂ) :
    (arms.map fun path => ∑ z ∈ N,
        if D8.arm x D z = some (path.map vEnc) then G path z else 0).sum =
      ∑ z ∈ N, G (armPath D z) z := by
  rw [← List.sum_toFinset _ hnd, Finset.sum_comm]
  refine Finset.sum_congr rfl fun z hz => ?_
  obtain ⟨harm, hmem⟩ := hN z hz
  have hiff : ∀ path : List x.V,
      (D8.arm x D z = some (path.map vEnc)) ↔ armPath D z = path := by
    intro path
    simp only [D8.arm, harm, Option.map_some, Option.some.injEq]
    exact (map_vEnc_inj x).eq_iff
  rw [Finset.sum_congr rfl fun path _ => if_congr (hiff path) rfl rfl, Finset.sum_ite_eq]
  simp [List.mem_toFinset.mpr hmem]

/-- **6f1 `arms_nodes`.** A node-indexed sum over the labels of `D4.outputs`, each label read at
the nodes whose arm is its main leg, is the sum over nodes of the rows of the node's arm. -/
theorem outputs_nodes {i : ℕ} {s : Fin d} (D : D8.SlotD x.V d)
    (N : Finset (SC.Proj.Pos (d - 1)))
    (hN : ∀ z ∈ N, SCShort.armOf D.u (CompT11.layLab D.c) z = some (armPath D z) ∧
      armPath D z ∈ D4.arms x w i s false)
    (c : RowD → SC.Proj.Pos (d - 1) → ℂ) :
    ((D4.outputs x w i s).map fun lab => ∑ z ∈ N,
        if D8.arm x D z = some (D4.mainLeg lab) then c lab z else 0).sum =
      ∑ z ∈ N, ((armRows x w i s (armPath D z)).map fun lab => c lab z).sum := by
  rw [outputs_eq, sum_map_flatMap]
  have step : ∀ path ∈ D4.arms x w i s false,
      ((armRows x w i s path).map fun lab => ∑ z ∈ N,
          if D8.arm x D z = some (D4.mainLeg lab) then c lab z else 0).sum =
        ∑ z ∈ N, if D8.arm x D z = some (path.map vEnc) then
          ((armRows x w i s path).map fun lab => c lab z).sum else 0 := by
    intro path _
    rw [List.map_congr_left fun lab hlab => by rw [mainLeg_armRows x w hlab],
      list_sum_finset_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    exact list_sum_ite _ _ _
  rw [List.map_congr_left step]
  exact sum_arms_nodes x D N _ (arms_nodup x w i s false) hN
    (fun path z => ((armRows x w i s path).map fun lab => c lab z).sum)

end NodeSum

end CritFPTAS.CA1V2J.P7K.S6.F6
end
