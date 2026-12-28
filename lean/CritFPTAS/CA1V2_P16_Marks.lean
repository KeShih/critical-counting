import CritFPTAS.CA1V2_P16_Price
import CritFPTAS.CA1V2_P16_Degree

/-!
# Input degree of marked departures

The support of each free priority key and its permanent signature
consume disjoint powers of the two side variables. We use the original
D2 table via P3.source_mem and the construction of the D4 product as
in P5.part_shape. No condition on the survival of an arrow is needed.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.Copies
open Finset AH SCB25 ReadoutAsm CA2 ReplayScale Witness
set_option maxHeartbeats 750000
set_option maxRecDepth 4096
variable {d m t : ℕ}

section Source
open D2

private theorem side_budget {v : Sides d t} {C : Finset (Fin t)} (hc : C ⊆ priorityTimes v) :
    C.card ≤ (∑ k, (axisLabels (v k) false).card) + ∑ k, (axisLabels (v k) true).card := by
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ _k ∈ C, (1 : ℕ) := by simp
    _ ≤ ∑ k ∈ C, ((axisLabels (v k) false).card + (axisLabels (v k) true).card) := by
      refine sum_le_sum fun k hk => ?_
      obtain ⟨j,hj⟩ := (mem_filter.mp (hc hk)).2
      obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp hj
      have hp : 0 < (axisLabels (v k) b).card :=
        card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hb⟩⟩
      cases b <;> omega
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)

theorem restricted_budget {s : Source d t} (hs : s ∈ sources d t) (z : D4.Span) :
    (D4.restrictSource s z).centered.card ≤
      (D4.restrictSource s z).xdegree + (D4.restrictSource s z).wdegree := by
  obtain ⟨pin,f,e,v,C,rfl,_,hc⟩ := P3.source_mem hs
  unfold D4.restrictSource
  apply side_budget
  intro k hk
  obtain ⟨hk,hz⟩ := mem_filter.mp hk
  simp only [priorityTimes,mem_filter,mem_univ,true_and,hz,if_true,row_source]
  exact (mem_filter.mp (hc hk)).2

private theorem in_product {α β : Type} {f : α → List β}
    {xs : List α} {ys : List β} (h : ys ∈ D4.product (xs.map f)) {y : β} (hy : y ∈ ys) :
    ∃ a ∈ xs, y ∈ f a := by
  induction xs generalizing ys with
  | nil => simp [D4.product] at h; simp [h] at hy
  | cons a xs ih =>
    rw [List.map_cons,D4.product] at h
    obtain ⟨v,hv,h⟩ := List.mem_flatMap.mp h
    obtain ⟨vs,hvs,rfl⟩ := List.mem_map.mp h
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨a,List.mem_cons_self,hv⟩
    · obtain ⟨z,hz,h⟩ := ih hvs hy
      exact ⟨z,List.mem_cons_of_mem _ hz,h⟩

theorem part_budget {L : Plan d} {p : Par} {x : Instc d}
    {I : Part d x.t} (hm : I ∈ parts L p x) :
    I.hist.src.centered.card ≤ I.intrinsic.2.1 + I.intrinsic.2.2 := by
  classical
  obtain ⟨v,_,hv⟩ := mem_biUnion.mp hm
  obtain ⟨c,hc,hi⟩ := List.mem_flatten.mp (List.mem_toFinset.mp hv)
  obtain ⟨a,ha,hc⟩ := List.mem_flatMap.mp hc
  change a ∈ P3.layer L p x v (rounds L p x (permanents x.P v)) at ha
  have hs := (P3.layer_reach p x L v ha).1
  unfold split at hc
  split at hc
  · simp at hc
  split at hc
  · simp at hc; simp [hc] at hi
  obtain ⟨bs,_,hm⟩ := List.mem_flatMap.mp hc
  obtain ⟨w,_,hw⟩ := mem_biUnion.mp (mem_toList.mp (List.mem_filter.mp hm).1)
  obtain ⟨fs,hfs,hw⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hw)
  obtain ⟨wired,hwire,he⟩ := List.mem_filterMap.mp hw
  dsimp only at he
  split at he
  · cases he
    obtain ⟨G,hG,rfl⟩ := List.mem_map.mp hi
    obtain ⟨F,hF,hG⟩ := in_product hwire hG
    obtain ⟨a',ha',hF⟩ := in_product hfs hF
    obtain ⟨B,_,rfl⟩ := List.mem_map.mp ha'
    obtain ⟨qs,_,rfl⟩ := List.mem_map.mp hG
    obtain ⟨_,_,hF⟩ := List.mem_flatMap.mp hF
    obtain ⟨_,_,hF⟩ := List.mem_flatMap.mp hF
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hF
    exact restricted_budget hs B.span
  · contradiction

end Source

def reserved (c : List (Part d t)) : Finset (Fin t) :=
  c.foldr (fun I s => I.hist.src.centered ∪ s) ∅

lemma reserve_card {L : Plan d} {p : Par} {x : Instc d} (c : List (Part d x.t))
    (hc : ∀ I ∈ c, I ∈ parts L p x) :
    (reserved c).card ≤ (D8.uGrade c).2.1 + (D8.uGrade c).2.2 := by
  induction c with
  | nil => simp [reserved,D8.uGrade]
  | cons I c ih =>
    have ht := ih (fun a h => hc a (List.mem_cons_of_mem _ h))
    have hi := part_budget (hc I List.mem_cons_self)
    refine (card_union_le I.hist.src.centered (reserved c)).trans ?_
    simp only [D8.uGrade,List.map_cons,List.sum_cons,Prod.fst_add,Prod.snd_add] at ht ⊢
    omega

lemma owns_mark (L : Plan d) (p : Par) (c : List (Part d t)) (j : Fin t)
    (h : keep (owners L p c j) ≠ []) : j ∈ reserved c := by
  contrapose! h
  have hz (s : Source d t) (z : List D4.Span) (hj : j ∉ s.centered) :
      keep (collect s z j) = [] := by
    induction z with
    | nil => rfl
    | cons u z ih =>
      simp only [keep,collect,List.flatMap_cons,List.filterMap_append] at ih ⊢
      rw [ih,List.append_nil]
      split
      · simp only [entry,if_neg hj]; split <;> rfl
      · rfl
  induction c with
  | nil => rfl
  | cons I c ih =>
    obtain ⟨hI,hc⟩ := not_or.mp (mt mem_union.mpr h)
    have he := hz I.hist.src (spans L p I.hist) hI
    have ht := ih hc
    simp only [owners,keep,List.flatMap_cons,List.filterMap_append] at ht he ⊢
    rw [ht,he,List.append_nil]

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t)
local notation "L₀" => (plan hd Q ε h)
local notation "C₀" => (D8.placements L₀ p x w)
local notation "P₀" => (permBare x.P w)
local notation "S₀" => (signature hd Q ε h p x w)
local notation "K₀" => (label hd Q ε h p x w)

theorem marked_degree (hx : OK (L₀).K ε p x) (hw : (x.P.bareRun w).isSome)
    (i : Fin (C₀).length) :
    (S₀ i).val.card + (support (K₀ i)).card ≤ (D8.uGrade ((C₀).get i)).2.1 + (D8.uGrade ((C₀).get i)).2.2 := by
  let c := (C₀).get i
  let rev := fun j : Fin x.t => (Fin.rev j).val
  let free := (support (K₀ i)).image rev
  have hr : Function.Injective rev := fun j k hj =>
    Fin.revPerm.injective (Fin.ext hj)
  have hf : free.card = (support (K₀ i)).card := card_image_of_injective _ hr
  have hg (j : ℕ) (hj : j ∈ free) :
      j ∉ P₀ ∧ j ∈ (reserved c).image Fin.val := by
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
    have hne : key L₀ p x.P w c k ≠ [] := (mem_filter.mp hk).2
    unfold key at hne
    split at hne
    · contradiction
    · exact ⟨by assumption,mem_image.mpr ⟨_,owns_mark L₀ p c (Fin.rev k) hne,rfl⟩⟩
  have hsub := mem_powerset.mp (S₀ i).property
  have hdj : Disjoint (S₀ i).val free :=
    disjoint_left.mpr fun j hj hk => (hg j hk).1 (hsub hj)
  rw [← hf,← card_union_of_disjoint hdj]
  have hb : ∀ I ∈ c, I ∈ parts L₀ p x :=
    (missing_proof hd Q ε h p x hx w hw).2 c (List.get_mem C₀ i)
  refine le_trans (card_le_card (t := (reserved c).image Fin.val) ?_)
    (card_image_le.trans (reserve_card (L := L₀) (p := p) (x := x) c hb))
  intro j hj
  rcases mem_union.mp hj with hs|hf
  · unfold signature at hs
    have hn := (mem_filter.mp hs).2
    split at hn
    · rename_i hj
      exact mem_image.mpr ⟨_,owns_mark L₀ p c ⟨j,hj⟩ hn,rfl⟩
    · contradiction
  · exact (hg j hf).2

end CritFPTAS.CA1V2J.P16.Copies
end
