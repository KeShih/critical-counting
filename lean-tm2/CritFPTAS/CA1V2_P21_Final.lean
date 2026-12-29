import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P21_Core
import CritFPTAS.CA1V2_P21_alt_agy_Peel
import CritFPTAS.CA1V2_P21_Replay

/-!
# P21. Restrict the tagged bijection to nonzero summands

Keep actual positions in the capped list and all the D9 fibres. The
word-independent fibre enumerator can generate extra positions. These
must be discarded only after checking that their weights vanish.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P21.Extraction
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words
open CritFPTAS.CA1V2J.P21.Path Slice Transport Transport.Triple
open altAgy (CatIdx catGet FibIdx cfgTerm fibAtom OneCut SingleCut CanInsert HasName)
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
variable {d m : ℕ} (Q : Quadrature d m) (L : Plan d) (p : Par) (x : Instc d)
  (w : Word d x.t) (ρ : Fin x.t → Fin m) (n : Name L p x)

abbrev Capped := {z : Occurrence.Tag d x.t // z ∈ Occurrence.placed L p x w ∧
  D8.zGrade z.2 ≤ H p x}

theorem catalog_equiv (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) :
    ∃ e : CatIdx L p x w ≃ Capped L p x w, ∀ i, (e i).val.2 = catGet L p x w i := by
  let l := (Occurrence.placed L p x w).filter fun z => decide (D8.zGrade z.2 ≤ H p x)
  have he : l.map Prod.snd = altAgy.catalog L p x w := by
    rw [altAgy.catalog,← Occurrence.placed_map,List.filter_map]; rfl
  obtain ⟨e,h⟩ := Occurrence.recover ((Occurrence.placed_nd L p x w hr hg).filter _) he
  have hm (z) : z ∈ l ↔ z ∈ Occurrence.placed L p x w ∧ D8.zGrade z.2 ≤ H p x := by
    simp only [l,List.mem_filter,decide_eq_true_eq]
  exact ⟨e.trans (Equiv.subtypeEquivRight hm),h⟩

abbrev Named := {i : CatIdx L p x w // n ∈ projected L p x (catGet L p x w i)}

theorem named_equiv (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) :
    ∃ e : Named L p x w n ≃ Present L p x w n, ∀ i, (e i).val.2 = catGet L p x w i.val := by
  obtain ⟨e,he⟩ := catalog_equiv L p x w hr hg
  let f : Named L p x w n → Present L p x w n := fun i =>
    ⟨(e i.val).val,(e i.val).property.1,(e i.val).property.2,by rw [he]; exact i.property⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j h
      have hv : (e i.val).val = (e j.val).val := congrArg (fun a : Present L p x w n => a.val) h
      exact Subtype.ext (e.injective (Subtype.ext hv))
    · rintro ⟨z,hz,hk,hn⟩
      obtain ⟨i,hi⟩ := e.surjective ⟨z,hz,hk⟩
      have hv : (e i).val = z := congrArg Subtype.val hi
      exact ⟨⟨i,by rw [← he,hv]; exact hn⟩,Subtype.ext hv⟩
  exact ⟨Equiv.ofBijective f hf,fun _ => he _⟩

abbrev PairIdx := FibIdx L p x n × CatIdx L p x w

def Permitted (z : PairIdx L p x w n) :=
  let s := catGet L p x w z.2
  ¬ ban L p x w s n ∧ D8.zGrade s + ((fiber L p x n).get z.1).cost ≤ H p x

abbrev Eligible := Subtype (Permitted L p x w n)

theorem eligible_equiv (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) :
    ∃ e : Eligible L p x w n ≃ Admissible L p x w n, ∀ i,
      (e i).val.1.2 = catGet L p x w i.val.2 ∧
      (e i).val.2.2 = (fiber L p x n).get i.val.1 := by
  obtain ⟨e,he⟩ := catalog_equiv L p x w hr hg
  obtain ⟨g,hg⟩ := Occurrence.fibers L p x hr hg n
  let f : Eligible L p x w n → Admissible L p x w n := fun i =>
    ⟨((e i.val.2).val,(g i.val.1).val),(e i.val.2).property.1,(g i.val.1).property,by
      dsimp only
      rw [he,hg]
      exact i.property⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j h
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj (congrArg Subtype.val h)
      exact Subtype.ext (Prod.ext (g.injective (Subtype.ext h₂)) (e.injective (Subtype.ext h₁)))
    · rintro ⟨⟨z,u⟩,hz,hu,hb,hk⟩
      change D8.zGrade z.2 + u.2.cost ≤ _ at hk
      obtain ⟨i,hi⟩ := e.surjective ⟨z,hz,(Nat.le_add_right _ _).trans hk⟩
      obtain ⟨j,hj⟩ := g.surjective ⟨u,hu⟩
      have hv : (e i).val = z := congrArg Subtype.val hi
      have hw : (g j).val = u := congrArg Subtype.val hj
      refine ⟨⟨(j,i),?_⟩,Subtype.ext (Prod.ext hv hw)⟩
      dsimp only [Permitted]
      rw [← he,← hg,hv,hw]
      exact ⟨hb,hk⟩
  exact ⟨Equiv.ofBijective f hf,fun _ => ⟨he _,hg _⟩⟩

def Available (z : Eligible L p x w n) :=
  let J := (fiber L p x n).get z.val.1
  [J] ∈ D4.decorate L p x w [J.hist]

/-- Numerical identity on each isolated position available on this word. -/
def StaticValues :=
  ∀ (n : Name L p x) (J : Part d x.t), J ∈ fiber L p x n →
    [J] ∈ D4.decorate L p x w [J.hist] →
      ∀ η, D8.scalar L p x w η Q ρ J 0 = localValue Q L p x w ρ n J η

/-- The support test only requires one nonzero evaluation. -/
def StaticSupport :=
  ∀ (n : Name L p x) (J : Part d x.t), J ∈ fiber L p x n →
    (∃ η, localValue Q L p x w ρ n J η ≠ 0) →
    [J] ∈ D4.decorate L p x w [J.hist]

def Tables :=
  ∀ (n : Name L p x) (i : Marked L p x w n) (o : Output L p x w), o.1 = i.val.1 →
    Slice.Cut L p x (permanents x.P w) i.val.1.mid i.val.2.1.val
      o.2.1.1.val o.2.1.2.val →
    let s := i.val.2.2.val
    (∀ J ∈ s.rest, tableValue Q L p x w ρ J =
      tableValue Q L p x w ρ (part (replayAt L p x (permanents x.P w) o.2.1.1.val) J)) ∧
    tableValue Q L p x w ρ s.mid =
      tableValue Q L p x w ρ (part (replayAt L p x ∅ o.2.1.2.val) s.mid)

theorem tables_actual (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) :
    Tables Q L p x w ρ := by
  intro n i o hpos hc
  rcases i with ⟨⟨q, j⟩, hz, hn⟩
  dsimp only at hpos hc ⊢
  subst q
  let s := j.2.val
  have halign := j.2.property.1
  constructor
  · intro J hJ
    have hsource : ∃ C ∈ o.1.left ++ o.1.right,
        J.hist = D4.restrictTo L.block.g p.R
          (replayAt L p x (permanents x.P w) j.1.val) C := by
      rcases List.mem_append.mp hJ with hJ | hJ
      · have hm : J.hist ∈ s.before.map Part.hist := List.mem_map_of_mem hJ
        rw [halign.1] at hm
        obtain ⟨C, hC, he⟩ := List.mem_map.mp hm
        exact ⟨C, List.mem_append_left _ hC, he.symm⟩
      · have hm : J.hist ∈ s.after.map Part.hist := List.mem_map_of_mem hJ
        rw [halign.2.2] at hm
        obtain ⟨C, hC, he⟩ := List.mem_map.mp hm
        exact ⟨C, List.mem_append_right _ hC, he.symm⟩
    obtain ⟨C, hC, hhist⟩ := hsource
    exact (altAgy.sameRecord_of_cut_exterior hd Q L p x hr hg w ρ
      o.1.gap hC j.1 o.2.1.1 o.2.1.2 hc hhist).tables
  · have hmid := halign.2.1
    exact (altAgy.sameRecord_of_cut_internal hd Q L p x hr hg w ρ
      o.1.free o.1.gap j.1 o.2.1.1 o.2.1.2 hc hmid).tables

private theorem same_rest (a : Replay d x.t) (s : List (Part d x.t))
    (ht : ∀ J ∈ s, tableValue Q L p x w ρ J = tableValue Q L p x w ρ (part a J)) :
    List.Forall₂ (altAgy.SameRecord Q L p x w ρ) s (s.map (part a)) := by
  induction s with
  | nil => exact .nil
  | cons J s ih =>
    obtain ⟨h₁,h₂⟩ := List.forall_mem_cons.mp ht
    exact .cons ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,h₁⟩ (ih h₂)

theorem one_cut (ht : Tables Q L p x w ρ) (hv : StaticValues Q L p x w ρ)
    {z : Present L p x w n} {u : Admissible L p x w n} (h : Related z u)
    (j : FibIdx L p x n) (he : u.val.2.2 = (fiber L p x n).get j) :
    OneCut Q L p x w ρ n z.val.2 j u.val.1.2 := by
  obtain ⟨i,o,hi,ho,hpos,hc,hm⟩ := h
  have hs : [u.val.2.2] ∈ D4.decorate L p x w [u.val.2.2.hist] := by
    rw [← ho]
    exact o.2.2.property.2.2.2
  have hval := hv n _ (List.get_mem _ j) (by rw [← he]; exact hs)
  obtain ⟨hr,ht⟩ := ht n i o hpos hc
  let s := i.val.2.2.val
  let a := replayAt L p x (permanents x.P w) o.2.1.1.val
  let b := replayAt L p x ∅ o.2.1.2.val
  have hlocal : altAgy.SameRecord Q L p x w ρ s.mid (part b s.mid) :=
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,ht⟩
  have hm' : u.val.2.2 = part b s.mid := by rw [← ho,erase,hm]; rfl
  have hr' : u.val.1.2 = s.rest.map (part a) := by
    rw [← ho,erase,hm]
    simp only [Triple.move,Triple.rest,List.map_append,s,a]
  have hz : z.val.2 = s.all := by rw [← hi]; rfl
  rw [hz,hr']
  refine ⟨s.mid,s.rest,List.perm_middle, i.val.2.2.property.2.1.2,
    same_rest Q L p x w ρ a s.rest hr,?_⟩
  rw [← he,hm'] at hval ⊢
  exact ⟨rfl,rfl,rfl,fun η => (congrFun (hlocal.scalar_eq η) 0).trans (hval η)⟩


private theorem cost_eq (b : ℕ) (s : CatIdx L p x w) (j : FibIdx L p x n) :
    (cfgTerm Q L p x w ρ b (catGet L p x w s) * fibAtom Q L p x w ρ n j).cost =
      D8.zGrade (catGet L p x w s) + ((fiber L p x n).get j).cost := by
  simp [altAgy.GTerm.cost, cfgTerm, fibAtom, altAgy.GTerm.mk']

set_option maxHeartbeats 900000 in
theorem single_cut (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (hx : OK (plan hd Q ε h).K ε p x)
    (w : Word d x.t) (hw : x.P.live w) (ρ : Fin x.t → Fin m) (b : ℕ)
    (ht : Tables Q (plan hd Q ε h) p x w ρ) (hv : StaticValues Q (plan hd Q ε h) p x w ρ)
    (hs : StaticSupport Q (plan hd Q ε h) p x w ρ) (n : Name (plan hd Q ε h) p x) :
    Nonempty (SingleCut Q (plan hd Q ε h) p x w ρ b n) := by
  let L := plan hd Q ε h
  have hg : 2 ≤ L.block.g := (show 2 ≤ 6 by decide).trans (le_max_left _ _)
  obtain ⟨f,hf,hrel,him⟩ := forward hd Q ε h p x hx hw n
  obtain ⟨e,he⟩ := named_equiv L p x w n hx.1 hg
  obtain ⟨g,hg⟩ := eligible_equiv L p x w n hx.1 hg
  let k : Named L p x w n → Eligible L p x w n := g.symm ∘ f ∘ e
  have hk (i : Named L p x w n) : g (k i) = f (e i) := g.apply_symm_apply _
  have spec (i : Named L p x w n) :
      OneCut Q L p x w ρ n (catGet L p x w i.val) (k i).val.1 (catGet L p x w (k i).val.2) := by
    have hrel' : Related (e i) (g (k i)) := hk i ▸ hrel (e i)
    rw [← he,← (hg (k i)).1]
    exact one_cut Q L p x w ρ n ht hv hrel' _ (hg _).2
  have wt (i : Named L p x w n) :
      cfgTerm Q L p x w ρ b (catGet L p x w i.val) =
        cfgTerm Q L p x w ρ b (catGet L p x w (k i).val.2) * fibAtom Q L p x w ρ n (k i).val.1 :=
    ((spec i).spec b (altAgy.catGet_mem L p x w i.val).1 (k i).property.1).2.1
  let S := Subtype (HasName Q L p x w ρ b n)
  let T := Subtype (CanInsert Q L p x w ρ b n)
  let toNamed (i : S) : Named L p x w n := ⟨i.val,i.property.1⟩
  have send (i : S) : CanInsert Q L p x w ρ b n (k (toNamed i)).val := by
    refine ⟨(k (toNamed i)).property.1,?_,?_⟩
    · rw [cost_eq]; exact (k (toNamed i)).property.2
    rw [← wt]
    exact i.property.2
  let F : S → T := fun i => ⟨_,send i⟩
  have hF : Function.Bijective F := by
    constructor
    · intro i j hij
      have h₁ : k (toNamed i) = k (toNamed j) :=
        Subtype.ext (congrArg (fun z : T => z.val) hij)
      have h₂ := e.injective (hf ((hk _).symm.trans ((congrArg g h₁).trans (hk _))))
      exact Subtype.ext (congrArg (fun z : Named L p x w n => z.val) h₂)
    · intro u
      let a : Eligible L p x w n := ⟨u.val,u.property.1,by rw [← cost_eq Q L p x w ρ n b]; exact u.property.2.1⟩
      have hne : ∃ η, localValue Q L p x w ρ n ((fiber L p x n).get u.val.1) η ≠ 0 := by
        by_contra! heq
        apply u.property.2.2
        funext η
        change (cfgTerm Q L p x w ρ b (catGet L p x w u.val.2)).val η *
          localValue Q L p x w ρ n ((fiber L p x n).get u.val.1) η = 0
        rw [heq,mul_zero]
      have hdec : [(g a).val.2.2] ∈ D4.decorate L p x w [(g a).val.2.2.hist] := by
        rw [(hg a).2]
        exact hs n _ (List.get_mem _ u.val.1) hne
      obtain ⟨z,hz⟩ := (him (g a)).mpr hdec
      obtain ⟨i,rfl⟩ := e.surjective z
      have ha : k i = a := g.injective ((hk i).trans hz)
      have hi : HasName Q L p x w ρ b n i.val := by
        refine ⟨i.property,?_⟩
        rw [wt,ha]
        exact u.property.2.2
      exact ⟨⟨i.val,hi⟩,Subtype.ext (congrArg (fun z : Eligible L p x w n => z.val) ha)⟩
  exact ⟨⟨Equiv.ofBijective F hF,fun i => spec (toNamed i)⟩⟩

end CritFPTAS.CA1V2J.P21.Extraction
end

namespace CritFPTAS.CA1V2J.P21
open Finset MeasureTheory AH AH.N ReadoutAsm CA2 SC.Phi
set_option maxHeartbeats 900000
variable {d m : ℕ}

/-- The retained jets regroup to the actual permitted correction subsets. -/
theorem regroup_proof (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (hx : OK (plan hd Q ε h).K ε p x) :
    Exchange (make hd Q ε h p x) (jetSum (make hd Q ε h p x))
      (middle (make hd Q ε h p x) (aux hd Q ε h p x)) := by
  have hg : 2 ≤ (plan hd Q ε h).block.g :=
    (show 2 ≤ 6 by decide).trans (le_max_left _ _)
  have hω : 0 ≤ (D6.Grid (plan hd Q ε h) p x).omegaK4 :=
    (ConcreteCA1.L.omegaT_pos hd (D0.early_pos hd h)).le
  have hp : P23.PrefixTrace x := pref_proof hd Q ε h p x hx
  apply altAgy.regroup_of_singleCut hd Q ε h p x hx
  intro w hw hs ρ b hb n
  apply Extraction.single_cut hd Q ε h p x hx w hw ρ b
  · exact Extraction.tables_actual Q (plan hd Q ε h) p x w ρ hd hx.1 hg
  · intro n J hJ hdec η
    exact altAgy.scalar_eq_localValue hd Q (plan hd Q ε h) p x hx.1 hg hp hω
      w ρ η hJ hdec
  · intro n J hJ hne
    obtain ⟨η, hη⟩ := hne
    exact altAgy.decorate_of_localValue_ne_zero hd Q (plan hd Q ε h) p x hx.1 hg
      w ρ η hJ hη

end CritFPTAS.CA1V2J.P21
