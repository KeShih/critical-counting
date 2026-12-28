import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_D4

/-!
# CA-1 v2, P7 helper: deterministic arrow and wiring counts

These lemmas retain the list multiplicities used by `D4.product`. They do
not discard duplicate projected placements or matrix-cycle alternatives.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7.altKimi

open Finset AH ReadoutAsm CA2 SC.Phi SC.Words

variable {d : ℕ} (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

lemma product_length {α : Type} (ls : List (List α)) :
    (D4.product ls).length = (ls.map List.length).prod := by
  induction ls with
  | nil => simp [D4.product]
  | cons a ls ih =>
    rw [D4.product, List.length_flatMap]
    simp [ih]

lemma wire_length (ds : List (D4.Declaration x.V)) (rs : List (D4.Inc d))
    (fs : List (D4.Frame d x.t)) :
    (D4.product (fs.map (D4.wire x w ds rs))).length =
      (fs.flatMap fun F => D4.rows F.recd |>.map fun q =>
        (D4.arrows x w ds rs q).length).prod := by
  rw [product_length]
  induction fs with
  | nil => rfl
  | cons F fs ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    simp only [List.flatMap_cons, List.prod_append]
    congr 1
    simp only [D4.wire, List.length_map, product_length, List.map_map, Function.comp_def]

lemma filterMap_length_eq_countP {α β : Type} (l : List α) (f : α → Option β) :
    (l.filterMap f).length = l.countP fun a => (f a).isSome := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : f a <;> simp [h, ih]

lemma land_isSome (q : D4.Inc d) (a : Key x.V) (D : D4.Declaration x.V) :
    (D4.land x w q a D).isSome =
      decide ((q.2.wd ≠ D.owner ∨ D.str) ∧ a ∈ D.whole) := by
  classical
  by_cases hg : q.2.wd ≠ D.owner ∨ D.str
  · simp only [D4.land, hg, guard, ↓reduceIte]
    cases hh : D.faces.zipIdx.find? fun z => decide (a ∈ z.1.tags) with
    | none =>
      change false = _
      simp
      intro ha
      obtain ⟨S, hS, haS⟩ := mem_biUnion.mp ha
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hS)
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hf
      have hz : (f, i) ∈ D.faces.zipIdx := List.mem_zipIdx_iff_getElem?.mpr hi
      have hdec : (fun z : D4.Face x.V × ℕ => decide (a ∈ z.1.tags)) (f, i) = true := by
        simpa using haS
      exact (List.find?_eq_none.mp hh) _ hz hdec
    | some z =>
      change true = _
      simp
      have hdec : (fun y : D4.Face x.V × ℕ => decide (a ∈ y.1.tags)) z = true :=
        List.find?_some (p := fun y : D4.Face x.V × ℕ => decide (a ∈ y.1.tags)) hh
      have hmem : a ∈ z.1.tags := of_decide_eq_true hdec
      have hf' : z.1 ∈ D.faces := List.mem_of_getElem?
        (List.mem_zipIdx_iff_getElem?.mp (List.mem_of_find?_eq_some hh))
      exact mem_biUnion.mpr ⟨z.1.tags,
        List.mem_toFinset.mpr (List.mem_map.mpr ⟨z.1, hf', rfl⟩), hmem⟩
  · simp [D4.land, hg]

lemma arrows_length_of_demand (q : D4.Inc d) (a : Key x.V)
    (ds : List (D4.Declaration x.V)) (rs : List (D4.Inc d))
    (hd : D4.demand q.1) (ht : D4.tagOf x q.1 = some a) :
    (D4.arrows x w ds rs q).length =
      ds.countP fun D => decide ((q.2.wd ≠ D.owner ∨ D.str) ∧ a ∈ D.whole) := by
  classical
  unfold D4.arrows
  split
  · rename_i hmat
    simp [D4.demand, hmat] at hd
  · split
    · rename_i hdem
      have ha : _ = a := Option.some.inj (hdem.symm.trans ht)
      cases ha
      rw [filterMap_length_eq_countP]
      apply congrArg (List.countP · ds)
      funext D
      rw [land_isSome]
    · rename_i hdem
      simp [hdem] at ht

lemma countP_split {α : Type} (l : List α) (q r : α → Bool) :
    l.countP q = (l.countP fun a => q a && r a) + l.countP fun a => q a && !r a := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.countP_cons, ih]
    by_cases hq : q a <;> by_cases hr : r a <;> simp [hq, hr] <;> omega

lemma arrows_length_partition (q : D4.Inc d) (a : Key x.V)
    (ds : List (D4.Declaration x.V)) (rs : List (D4.Inc d))
    (hd : D4.demand q.1) (ht : D4.tagOf x q.1 = some a) :
    (D4.arrows x w ds rs q).length =
      (ds.countP fun D => decide ((q.2.wd ≠ D.owner ∨ D.str) ∧
        a ∈ D.whole ∧ a ∈ D.demands)) +
      ds.countP fun D => decide ((q.2.wd ≠ D.owner ∨ D.str) ∧
        a ∈ D.whole ∧ a ∉ D.demands) := by
  rw [arrows_length_of_demand x w q a ds rs hd ht]
  have hs := countP_split ds
    (fun D => decide ((q.2.wd ≠ D.owner ∨ D.str) ∧ a ∈ D.whole))
    (fun D => decide (a ∈ D.demands))
  have hy : (fun (D : D4.Declaration x.V) => (decide ((q.2.wd ≠ D.owner ∨ D.str) ∧ a ∈ D.whole) &&
      decide (a ∈ D.demands))) = (fun D => decide ((q.2.wd ≠ D.owner ∨ D.str) ∧
        a ∈ D.whole ∧ a ∈ D.demands)) := by
    funext (D : D4.Declaration x.V)
    by_cases h₁ : q.2.wd ≠ D.owner ∨ D.str
    · by_cases h₂ : a ∈ D.whole
      · by_cases h₃ : a ∈ D.demands <;> simp [h₁, h₂, h₃]
      · simp [h₁, h₂]
    · simp [h₁]
  have hn : (fun (D : D4.Declaration x.V) => (decide ((q.2.wd ≠ D.owner ∨ D.str) ∧ a ∈ D.whole) &&
      !decide (a ∈ D.demands))) = (fun D => decide ((q.2.wd ≠ D.owner ∨ D.str) ∧
        a ∈ D.whole ∧ a ∉ D.demands)) := by
    funext (D : D4.Declaration x.V)
    by_cases h₁ : q.2.wd ≠ D.owner ∨ D.str
    · by_cases h₂ : a ∈ D.whole
      · by_cases h₃ : a ∈ D.demands <;> simp [h₁, h₂, h₃]
      · simp [h₁, h₂]
    · simp [h₁]
  rw [hy, hn] at hs
  exact hs

lemma arrows_length_eq_demand_other_sub_one (q : D4.Inc d) (a : Key x.V)
    (ds : List (D4.Declaration x.V)) (rs : List (D4.Inc d))
    (hd : D4.demand q.1) (ht : D4.tagOf x q.1 = some a)
    (hsub : ∀ D : D4.Declaration x.V, D.demands ⊆ D.whole)
    (hother : ds.countP (fun D => decide ((q.2.wd ≠ D.owner ∨ D.str) ∧
      a ∈ D.whole ∧ a ∉ D.demands)) =
      ds.countP fun D => decide (a ∈ D.whole ∧ a ∉ D.demands))
    (hone : ds.countP (fun D => decide (a ∈ D.demands) &&
      !decide (q.2.wd ≠ D.owner ∨ D.str)) = 1) :
    (D4.arrows x w ds rs q).length =
      (ds.countP fun D => decide (a ∈ D.demands)) +
        (ds.countP fun D => decide (a ∈ D.whole ∧ a ∉ D.demands)) - 1 := by
  rw [arrows_length_partition x w q a ds rs hd ht, hother]
  have hs := countP_split ds (fun D => decide (a ∈ D.demands))
    (fun D => decide (q.2.wd ≠ D.owner ∨ D.str))
  have hy : (fun (D : D4.Declaration x.V) => decide (a ∈ D.demands) && decide (q.2.wd ≠ D.owner ∨ D.str)) =
      (fun (D : D4.Declaration x.V) => decide ((q.2.wd ≠ D.owner ∨ D.str) ∧
        a ∈ D.whole ∧ a ∈ D.demands)) := by
    funext (D : D4.Declaration x.V)
    by_cases h₁ : q.2.wd ≠ D.owner ∨ D.str
    · by_cases h₂ : a ∈ D.demands
      · have hw : a ∈ D.whole := hsub D h₂
        simp [h₁, h₂, hw]
      · simp [h₁, h₂]
    · simp [h₁]
  rw [hy] at hs
  omega

end CritFPTAS.CA1V2J.P7.altKimi
