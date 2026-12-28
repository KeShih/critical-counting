import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_D4
import CritFPTAS.CA1V2_D13
import CritFPTAS.CA1V2_P3

/-!
# CA-1 v2, P4. Multiplicity, origin and participating wall slices

The empty occurrence is traced through the list of recipes and each
absorbing layer. We keep the order of the split and all multiplicities
in the menu calculation. The final wall test uses the full permanent set.
-/

/-!
## Degrees on absolute intervals

Count each raw bit once at its saturated site, before taking a union of
separated pieces (pivots.md §4). The owner of a bit and the bit's site
lie on a whole segment of the support. A cut between components therefore
retains all the requests for a given bit together.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P4
open Finset AH CA2 SC.Phi SC.Words D2
variable {d t g R i : ℕ} {s : Source d t} {z u : Span} {xs : List Span}

private abbrev region (z : Span) := Icc z.1 z.2
private abbrev loc (y : Item d) : Span := (y.lo,y.hi)

private def Apart (g : ℕ) (a b : Span) : Prop := a.2 + g < b.1
private def Has (xs : List Span) (i : ℕ) : Prop := ∃ z ∈ xs, i ∈ region z

private theorem compare_spans (h : xs.Pairwise (Apart g)) (hz : z ∈ xs) (hu : u ∈ xs) :
    z = u ∨ z.2 + g < u.1 ∨ u.2 + g < z.1 := by
  obtain ⟨a,rfl⟩ := List.mem_iff_get.mp hz
  obtain ⟨b,rfl⟩ := List.mem_iff_get.mp hu
  rcases lt_trichotomy a b with h'|rfl|h'
  · exact .inr (.inl (h.rel_get_of_lt h'))
  · exact .inl rfl
  · exact .inr (.inr (h.rel_get_of_lt h'))

private theorem apart_spans (g t : ℕ) (U : Finset ℕ) (hu : ∀ i ∈ U, i ≤ t) :
    (spans g t U).Pairwise (Apart g) := by
  have h : (spans g t U).Pairwise (fun x y => x.1 < y.1) := by
    unfold spans
    rw [List.pairwise_map]
    exact (runStarts _).sortedLT_sort.pairwise
  refine List.Pairwise.imp_of_mem ?_ h
  intro a b ha hb hab
  have ia := P3.mem_spans.mp ha
  have ib := P3.mem_spans.mp hb
  unfold Apart
  by_contra hn
  have he := ia.gap hu (ib.ends hu).1 ⟨by omega, by omega⟩
  have e := ia.unique ib he (mem_Icc.mpr ⟨le_rfl,ib.ord⟩)
  exact ne_of_lt hab (congrArg Prod.fst e)

private theorem contains_of_cover (hg : 1 ≤ g) (h : xs.Pairwise (Apart g)) (hz : z ∈ xs)
    (hi : i ∈ region z) (hi' : i ∈ region u) (hc : ∀ j ∈ region u, Has xs j) :
    z.1 ≤ u.1 ∧ u.2 ≤ z.2 := by
  rw [mem_Icc] at hi hi'
  have near (j : ℕ) (hj : j ∈ region u) (hl : z.1 ≤ j + 1) (hr : j ≤ z.2 + 1) :
      z.1 ≤ j ∧ j ≤ z.2 := by
    obtain ⟨a,ha,ha'⟩ := hc j hj
    rw [mem_Icc] at ha'
    rcases compare_spans h hz ha with rfl|e|e <;> omega
  constructor
  · by_contra hn
    have := near (z.1-1) (mem_Icc.mpr ⟨by omega,by omega⟩) (by omega) (by omega)
    omega
  · by_contra hn
    have := near (z.2+1) (mem_Icc.mpr ⟨by omega,by omega⟩) (by omega) le_rfl
    omega

private def mass (R : ℕ) (s : Source d t) (T : Finset ℕ) : A3 :=
  (((raw R s).filter (fun q => q-R ∈ T)).card,
    ∑ k ∈ univ.filter (fun k : Fin t => k.val ∈ T), (axisLabels (row s k) false).card,
    ∑ k ∈ univ.filter (fun k : Fin t => k.val ∈ T), (axisLabels (row s k) true).card)

private theorem mass_all (hs : s ∈ sources d t) (R : ℕ) :
    mass R s (range (t+1)) = s.degree R := by
  have he : (raw R s).filter (fun q => q-R ∈ range (t+1)) = raw R s := by
    apply filter_eq_self.mpr
    intro q hq
    exact mem_range.mpr (Nat.lt_succ_of_le (P3.support_bound (R := R) hs _
      (mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hq))))))
  unfold mass
  rw [he]
  have hk (k : Fin t) : k.val ∈ range (t+1) := mem_range.mpr (by omega)
  obtain ⟨pin,f,e,v,C,rfl,_⟩ := P3.source_mem hs
  simp only [hk,filter_true, row_source]
  rfl

private theorem partition_one {α : Type} {T U : Finset ℕ} (h : xs.Pairwise (Apart g))
    (hc : ∀ i ∈ U, i ∈ T ↔ Has xs i) (A : Finset α) (p : α → ℕ) (f : α → ℕ)
    (hf : ∀ a ∈ A, f a ≠ 0 → p a ∈ U) :
    ∑ z ∈ xs.toFinset, ∑ a ∈ A.filter (fun a => p a ∈ region z), f a =
      ∑ a ∈ A.filter (fun a => p a ∈ T), f a := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  by_cases he : f a = 0
  · simp [he]
  have hc' := hc _ (hf a ha he)
  by_cases hh : Has xs (p a)
  · rw [if_pos (hc'.mpr hh)]
    obtain ⟨z,hz,hi⟩ := hh
    rw [sum_eq_single_of_mem z (List.mem_toFinset.mpr hz),if_pos hi]
    intro u hu hn
    apply if_neg
    intro hj
    rw [mem_Icc] at hi hj
    rcases compare_spans h (List.mem_toFinset.mp hu) hz with e|e|e
    · exact hn e
    · omega
    · omega
  · rw [if_neg (mt hc'.mp hh)]
    exact sum_eq_zero fun z hz => if_neg fun hi => hh ⟨z,List.mem_toFinset.mp hz,hi⟩

private theorem partition (hs : s ∈ sources d t) {T : Finset ℕ}
    (h : xs.Pairwise (Apart g)) (ho : ∀ z ∈ xs, z.1 ≤ z.2)
    (hc : ∀ i ∈ support R s, i ∈ T ↔ Has xs i) :
    (xs.map (degreeAt R s)).sum = mass R s T := by
  have hn : xs.Nodup := List.Pairwise.imp_of_mem (fun {a b} ha _ hab e => by
    subst b; have := ho a ha; unfold Apart at hab; omega) h
  have hb := partition_one h hc (raw R s) (fun q => q-R) (fun _ => 1)
    (fun _ hq _ => mem_union_left _ (mem_union_left _ (mem_union_right _
      (mem_image_of_mem _ hq))))
  have hx (b : Bool) := partition_one h hc (univ : Finset (Fin t)) Fin.val
    (fun k => (axisLabels (row s k) b).card) (by
      intro k _ hk
      obtain ⟨j,hj⟩ := card_pos.mp (Nat.pos_of_ne_zero hk)
      exact P3.used_mem hs k (Or.inr ⟨j,mem_filter.mpr
        ⟨mem_univ _,by simp [selected,(mem_filter.mp hj).2]⟩⟩))
  rw [← List.sum_toFinset _ hn]
  apply Prod.ext
  · simpa only [Prod.fst_sum,degreeAt,mass,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id,region] using hb
  · apply Prod.ext
    · simpa only [Prod.snd_sum,Prod.fst_sum,degreeAt,mass] using hx false
    · simpa only [Prod.snd_sum,degreeAt,mass] using hx true

/-! A restriction to one of the separated intervals keeps the union of
the full raw windows on that interval. -/

private theorem arm_interval {k j : ℕ} {e : Ends} {f : Option ℕ}
    (hv : ∀ r, f = some (r+2) → r < k) (h : j ∈ armNeed k e f) :
    j ≤ k + 1 ∧ Icc j k ⊆ armSites k f := by
  rcases f with _ | (_ | _ | r) <;> simp only [armNeed,D2.optional,armSites] at h ⊢ <;>
    (try split_ifs at h)
  all_goals try have hlt := hv _ rfl
  all_goals simp at h <;> constructor
  all_goals first | omega | (intro i hi; simp only [mem_Icc,mem_singleton] at hi ⊢; omega)

private theorem read_ends (e : Ends) (v : Row d) :
    (decide ((branch e v)[0]? = some 1), decide ((branch e v)[1]? = some 1)) = e := by
  rcases e with ⟨a,b⟩
  cases a <;> cases b <;> rfl

private theorem restricted_need (pin : Bool) (f : Transitions t) (e : Fin t → Ends)
    (v : Sides d t) (C : Finset (Fin t)) (z : Span) (j : ℕ) :
    j ∈ (D4.restrictSource (source pin f e v C) z).need ↔
    (j ∈ D2.optional pin 0 ∧ 0 ∈ region z) ∨
    (∃ k : Fin t, j ∈ armNeed k.val (e k) (f k) ∧ k.val ∈ region z) ∨
    (∃ k : Fin t, j ∈ sideNeed k.val (v k) ∧ k.val ∈ region z) := by
  have A (k : Fin t) : j ∈ armNeed k.val (if D4.inside z k.val then
      (decide ((branch (e k) (v k))[0]? = some 1), decide ((branch (e k) (v k))[1]? = some 1)) else (false,false))
      (if D4.inside z k.val then f k else none) ↔
      j ∈ armNeed k.val (e k) (f k) ∧ k.val ∈ region z := by
    rw [read_ends]
    by_cases h : z.1 ≤ k.val ∧ k.val ≤ z.2 <;> simp [D4.inside,h,region,armNeed]
  have B (k : Fin t) : j ∈ sideNeed k.val (if D4.inside z k.val then v k else fun _ => (false,none)) ↔
      j ∈ sideNeed k.val (v k) ∧ k.val ∈ region z := by
    by_cases h : z.1 ≤ k.val ∧ k.val ≤ z.2 <;> simp [D4.inside,h,region,sideNeed]
  have D : j ∈ D2.optional (pin && D4.inside z 0) 0 ↔
      j ∈ D2.optional pin 0 ∧ 0 ∈ region z := by
    cases pin <;> by_cases h : z.1 ≤ 0 ∧ 0 ≤ z.2 <;>
      simp [D2.optional,D4.inside,region,h]
    grind
  unfold D4.restrictSource
  simp only [row_source]
  simp only [source,requested,mem_union,mem_biUnion,mem_univ,true_and,B,D,or_assoc]
  exact or_congr Iff.rfl (or_congr (exists_congr A) Iff.rfl)

set_option maxHeartbeats 800000 in
private theorem restrict_raw (hs : s ∈ sources d t) (hg : 1 ≤ g)
    (h : xs.Pairwise (Apart g)) (hc : ∀ i ∈ support R s, Has xs i) (hz : z ∈ xs) :
    raw R (D4.restrictSource s z) = (raw R s).filter (fun q => q-R ∈ region z) := by
  ext q
  have owner {j k : ℕ} (hj : j ∈ s.need) (hq : q ∈ Ico j (j+R))
      (hle : j ≤ k+1) (hsub : Icc j k ⊆ support R s) :
      k ∈ region z ↔ q-R ∈ region z := by
    rw [mem_Ico] at hq
    have hqk : q-R ≤ k := by omega
    have all (i : ℕ) (hi : i ∈ region (q-R,k)) : Has xs i := by
      apply hc
      change i ∈ Icc (q-R) k at hi
      rw [mem_Icc] at hi
      by_cases hv : j ≤ i
      · exact hsub (mem_Icc.mpr ⟨hv,hi.2⟩)
      have hr : i+R ∈ raw R s := mem_biUnion.mpr ⟨j,hj,mem_Ico.mpr ⟨by omega,by omega⟩⟩
      exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨_,hr,by omega⟩)))
    constructor
    · intro hk
      have hh := contains_of_cover hg h hz hk (u := (q-R,k)) (mem_Icc.mpr ⟨hqk,le_rfl⟩) all
      exact mem_Icc.mpr ⟨hh.1,hqk.trans hh.2⟩
    · intro hq'
      have hh := contains_of_cover hg h hz hq' (u := (q-R,k)) (mem_Icc.mpr ⟨le_rfl,hqk⟩) all
      exact mem_Icc.mpr ⟨hh.1.trans hqk,hh.2⟩
  obtain ⟨pin,f,e,v,C,rfl,_⟩ := P3.source_mem hs
  simp only [raw,mem_biUnion,mem_filter,← exists_and_right]
  apply exists_congr
  intro j
  by_cases hq : q ∈ Ico j (j+R)
  · rw [restricted_need]
    have arm (k : Fin t) (hj : j ∈ armNeed k.val (e k) (f k)) :
        k.val ∈ region z ↔ q-R ∈ region z := by
      obtain ⟨ha,hb⟩ := arm_interval (fun r he => P3.long_valid hs k he) hj
      exact owner (mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨k,mem_univ _,hj⟩))) hq ha
        (fun i hi => mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨k,mem_univ _,hb hi⟩)))
    have side (k : Fin t) (hj : j ∈ sideNeed k.val (v k)) :
        k.val ∈ region z ↔ q-R ∈ region z := by
      have hj' := hj
      unfold sideNeed at hj'
      split at hj'
      · rename_i hv
        have he := mem_singleton.mp hj'
        have hm : k.val ∈ support R (source pin f e v C) := by
          obtain ⟨a,ha⟩ := hv
          exact P3.used_mem hs k (Or.inr (by rw [row_source]; exact
            ⟨a,mem_filter.mpr ⟨mem_univ _,by simp [selected,ha]⟩⟩))
        exact owner (mem_union_right _ (mem_biUnion.mpr ⟨k,mem_univ _,hj⟩)) hq (by omega)
          (by simpa [he] using hm)
      · contradiction
    have zero (hj : j ∈ D2.optional pin 0) : q-R = 0 := by
      rw [mem_Ico] at hq
      cases pin <;> simp [D2.optional] at hj
      omega
    simp only [source,requested,mem_union,mem_biUnion,mem_univ,true_and,hq,and_true]
    grind
  · simp [hq]

private theorem axes_restrict (s : Source d t) (z : Span) (b : Bool) (k : Fin t) :
    (axisLabels (row (D4.restrictSource s z) k) b).card =
      if k.val ∈ region z then (axisLabels (row s k) b).card else 0 := by
  unfold D4.restrictSource
  rw [row_source]
  by_cases h : z.1 ≤ k.val ∧ k.val ≤ z.2 <;> simp [D4.inside,region,h,axisLabels]

private theorem restricted (hs : s ∈ sources d t) (hg : 1 ≤ g)
    (h : xs.Pairwise (Apart g)) (hc : ∀ i ∈ support R s, Has xs i) (hz : z ∈ xs) :
    (D4.restrictSource s z).degree R = degreeAt R s z ∧
    ∀ u : Span, region u ⊆ region z →
      degreeAt R (D4.restrictSource s z) u = degreeAt R s u := by
  have he := restrict_raw hs hg h hc hz
  constructor
  · have eq (b : Bool) : (∑ k, (axisLabels (row (D4.restrictSource s z) k) b).card) =
        ∑ k ∈ univ.filter (fun k : Fin t => k.val ∈ region z), (axisLabels (row s k) b).card := by
      simp only [sum_filter,axes_restrict]
    have xx := eq false
    have ww := eq true
    simp only [D4.restrictSource,row_source] at xx ww
    exact Prod.ext (congrArg Finset.card he) (Prod.ext xx ww)
  · intro u hu
    have er : (raw R (D4.restrictSource s z)).filter (fun q => q-R ∈ region u) =
        (raw R s).filter (fun q => q-R ∈ region u) := by
      rw [he,filter_filter]
      exact filter_congr fun _ _ => and_iff_right_of_imp fun hj => hu hj
    have eq (b : Bool) :
        (∑ k ∈ univ.filter (fun k : Fin t => k.val ∈ region u),
          (axisLabels (row (D4.restrictSource s z) k) b).card) =
        ∑ k ∈ univ.filter (fun k : Fin t => k.val ∈ region u), (axisLabels (row s k) b).card :=
      sum_congr rfl fun k hk => (axes_restrict s z b k).trans (if_pos (hu (mem_filter.mp hk).2))
    exact Prod.ext (congrArg Finset.card er) (Prod.ext (eq false) (eq true))

end CritFPTAS.CA1V2J.P4
end

/-!
## The input degrees and paid sites through the actual replay

Irreversible joins preserve the input degree on each remaining word.
On an obstacle only the participating sites are needed. We show that
every original site on an obstacle is paid, and every paid interval lies
in one obstacle, even after joining two obstacles (words.md §4).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P4
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words SC.Phi.N SC.Phi.N.lemmaB_inj_aux
open D2 P3 P3.Barrier
variable {d t g R i : ℕ} {s : Source d t}

private def total (u : A3) := u.1 + u.2.1 + u.2.2
@[local simp] private theorem total_add (u v : A3) : total (u + v) = total u + total v := by
  simp [total]; omega
@[local simp] private theorem total_zero : total 0 = 0 := rfl

private theorem total_sum (xs : List A3) : total xs.sum = (xs.map total).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-! The degree projection of the branch decoder. The proof follows
`nw_key` and `Marks.nw_pres` with the degree field of `Rec.absorb`. -/

private def deg : Item d → ℕ
  | .wd v => v.deg
  | .ob .. => 0

private def Added (b : Item d) (v : WWord d) (c : Item d) (l r : Bool) (y : Item d) :=
  ∀ u, y = .wd u → u.deg = v.deg + (if r then deg c else 0) + (if l then deg b else 0)

section
variable {b c y : Item d} {v : WWord d} {l r : Bool} {es : List (Ev d)}

private theorem cl_add {a : SC.Phi.Rec d} {xs : List (Side d)}
    (ha : a.deg = v.deg) (hy : clNew b a v.mrk xs l r c = some y) :
    Added b v c l r y := by
  unfold clNew at hy
  split at hy
  · contradiction
  dsimp only at hy
  split at hy
  · intro u hu
    subst y
    cases b <;> cases c <;> cases l <;> cases r <;> simp [attNew] at hy
  · obtain ⟨st,_,rfl⟩ := Option.map_eq_some_iff.mp hy
    intro u hu
    obtain rfl := Item.wd.inj hu
    cases b <;> cases c <;> cases l <;> cases r <;>
      simp [jw,SC.Phi.Rec.absorb,ha,deg]

private theorem run_deg (dir : Dir) (a : SC.Phi.Rec d) (xs : List (Side d)) (o : ROut d) :
    (applyRun dir a xs o).1.deg = a.deg := by
  cases dir <;> cases o <;> rfl

private theorem pair_add {a : SC.Phi.Rec d} {xs : List (Side d)} {ls rs : Option D2.Span}
    (ha : a.deg = v.deg) (hy : nwPair g b v c a xs ls rs es = some y) :
    Added b v c (jLE es) (jRE es) y := by
  have hp (o o' : ROut d) (h : pairNew b v c a xs o o' = some y)
      (hl : jLE es = isExh o) (hr : jRE es = isExh o') :
      Added b v c (jLE es) (jRE es) y := by
    rw [hl,hr]
    simp only [pairNew,applyRun_j] at h
    exact cl_add (by rw [run_deg,run_deg,ha]) h
  unfold nwPair at hy
  split at hy
  · exact hp .none .none hy rfl rfl
  · obtain ⟨o,ho,h⟩ := Option.bind_eq_some_iff.mp hy
    exact hp o .none h (by simp [jLE,(decRun_L ho).1]) (by simp [jRE,(decRun_L ho).2,isExh])
  · obtain ⟨o,ho,h⟩ := Option.bind_eq_some_iff.mp hy
    exact hp .none o h (by simp [jLE,(decRun_R ho).2,isExh]) (by simp [jRE,(decRun_R ho).1])
  · obtain ⟨o,ho,h⟩ := Option.bind_eq_some_iff.mp hy
    obtain ⟨o',ho',h⟩ := Option.bind_eq_some_iff.mp h
    exact hp o o' h (by simp [jLE,(decRun_L ho).1,(decRun_R ho').2])
      (by simp [jRE,(decRun_L ho).2,(decRun_R ho').1])
  · contradiction

private theorem nw_add (hy : nw g b v c es = some y) : Added b v c (jLE es) (jRE es) y := by
  obtain ⟨B,hB,ho⟩ := Option.bind_eq_some_iff.mp hy
  obtain ⟨he,hcl⟩ := brOf_spec hB
  rw [he]
  cases B with
  | fin ev wi st mk =>
    simp only [brPre] at hcl
    simp only [nwBr,Option.some.injEq] at ho
    subst y
    simp [brEvs,jLE_of_clean hcl,jRE_of_clean hcl,Added,evR]
  | pair ev wi xs a z tail =>
    simp only [brPre] at hcl
    rw [brEvs,jLE_clean hcl,jRE_clean hcl]
    exact pair_add (a := evR v ev wi) rfl ho
  | tp ev =>
    simp only [brPre] at hcl
    rw [brEvs,jLE_clean hcl,jRE_clean hcl]
    simp only [nwBr] at ho
    split at ho
    · intro u hu
      subst y
      cases c with
      | ob => simp [tpNew] at ho
      | wd w =>
        cases ht : w.st <;> simp [tpNew,ht] at ho <;> subst u <;> rfl
    · contradiction
  | tm ev j =>
    simp only [brPre] at hcl
    rw [brEvs,jLE_clean hcl,jRE_clean hcl]
    simp only [nwBr] at ho
    split at ho
    · intro u hu
      subst y
      cases b with
      | ob => simp [tmNew] at ho
      | wd w =>
        simp only [tmNew] at ho
        split at ho
        · obtain rfl := Item.wd.inj (Option.some.inj ho)
          rfl
        · contradiction
    · contradiction

end

/-! Coverage with the actual obstacle boundaries. -/

private def Ob (ws : List (Item d)) (i : ℕ) := ∃ y ∈ ws, Holds y i

private theorem at_ob {y : Item d} : Holds y i ↔ isOb y = true ∧ i ∈ region (loc y) := by
  cases y <;> simp [Holds,isOb,region,Item.lo,Item.hi]

private theorem has_loc {ws : List (Item d)} :
    Has (ws.map loc) i ↔ ∃ y ∈ ws, i ∈ region (loc y) := by
  simp [Has]

private theorem sep_work {ws : List (Item d)} (hi : SC.Phi.Inv g ws) :
    (ws.map loc).Pairwise (Apart g) :=
  List.pairwise_map.mpr (all_gaps hi.gap hi.lohi)

private theorem cover_spans {U : Finset ℕ} (g : ℕ) (hi : i ∈ U) (ht : i ≤ t) : Has (spans g t U) i :=
  exists_interval (mem_filter.mpr ⟨mem_range.mpr (by omega),i,hi,i,hi,le_rfl,le_rfl,by omega⟩)

private theorem bridge {ws : List (Item d)} (hi : SC.Phi.Inv g ws)
    {j k : ℕ} (hj : Ob ws j) (hk : Ob ws k) (h₁ : j ≤ i) (h₂ : i ≤ k) (h₃ : k ≤ j+g) :
    Ob ws i := by
  obtain ⟨y,hy,hy'⟩ := hj
  obtain ⟨z,hz,hz'⟩ := hk
  obtain ⟨ho,ha⟩ := at_ob.mp hy'
  have hb := (at_ob.mp hz').2
  rw [mem_Icc] at ha hb
  refine ⟨y,hy,at_ob.mpr ⟨ho,mem_Icc.mpr ⟨ha.1.trans h₁,?_⟩⟩⟩
  rcases compare_spans (sep_work hi) (List.mem_map_of_mem hy) (List.mem_map_of_mem hz) with h|h|h
  · rw [h]; exact h₂.trans hb.2
  · omega
  · omega

private theorem ob_close {ws : List (Item d)} {U : Finset ℕ} (hi : SC.Phi.Inv g ws)
    (hu : ∀ j ∈ U, Ob ws j) (hx : Has (spans g t U) i) : Ob ws i := by
  obtain ⟨z,hz,h⟩ := hx
  obtain ⟨_,a,ha,b,hb,h₁,h₂,h₃⟩ := mem_filter.mp ((mem_spans.mp hz).fill h)
  exact bridge hi (hu a ha) (hu b hb) h₁ h₂ h₃

private structure Account (R : ℕ) (a : Replay d t) : Prop where
  cover : ∀ i ∈ support R a.src, Has (a.work.map loc) i
  words : ∀ v, .wd v ∈ a.work → v.deg = total (degreeAt R a.src (v.s,v.e))
  paid : ∀ i ∈ support R a.src, Ob a.work i → Has a.walls i
  inside : ∀ i, Has a.walls i → Ob a.work i

private theorem start_account {P : Finset ℕ} (hs : s ∈ sources d t)
    (hp : ∀ i ∈ P, i ≤ t) (hg : 1 ≤ g) (hi : SC.Phi.Inv g (beginReplay g R P s).work) :
    Account R (beginReplay g R P s) := by
  let U := support R s
  let S := insert 0 (insert t P)
  let B := insert 0 (insert t U)
  let F := fixedSpans g t S U
  let ws := (spans g t (U ∪ S)).map (item R s S)
  have hb : ∀ i ∈ B, i ≤ t := by
    simp only [B,mem_insert]
    rintro i (rfl|rfl|h)
    · exact Nat.zero_le _
    · exact le_rfl
    · exact support_bound hs i h
  have ht : ∀ i ∈ S, i ≤ t := by
    simp only [S,mem_insert]
    rintro i (rfl|rfl|h)
    · exact Nat.zero_le _
    · exact le_rfl
    · exact hp i h
  have h0 : 0 ∈ S := mem_insert_self ..
  have hT : t ∈ S := mem_insert_of_mem (mem_insert_self ..)
  have hBS : U ∪ S = B ∪ S := by ext; simp [S,B]
  have barriers := start_protected R g s ht hT hs
  change SC.Phi.Inv g ws at hi
  constructor
  · intro i hu
    obtain ⟨z,hz,hz'⟩ := cover_spans g (mem_union_left S hu) (support_bound hs i hu)
    apply has_loc.mpr
    refine ⟨_,List.mem_map.mpr ⟨z,hz,rfl⟩,?_⟩
    unfold item
    split <;> exact hz'
  · intro v hv
    obtain ⟨z,_,he⟩ := List.mem_map.mp hv
    unfold item at he
    split at he
    · obtain rfl := Item.wd.inj he
      rfl
    · contradiction
  · intro i hu ho
    change i ∈ U at hu
    change Ob ws i at ho
    obtain ⟨a,ha,hmi⟩ := cover_spans g
      (show i ∈ B from mem_insert_of_mem (mem_insert_of_mem hu)) (hb i (by simp [B,hu]))
    have hw : (witOf g S a).isSome := by
      by_contra hn
      obtain ⟨y,hy,hyi⟩ := ho
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
      change z ∈ spans g t (U ∪ S) at hz
      rw [hBS] at hz
      have hfree := (free_iff hg hb ht).mpr ⟨ha,hn⟩
      unfold item at hyi
      split at hyi
      · contradiction
      · rename_i hn'
        have eq := (mem_spans.mp hfree.1).unique (mem_spans.mp hz) hmi (mem_Icc.mpr hyi)
        exact hn' (eq ▸ hfree.2)
    have haf : a ∈ F := List.mem_filter.mpr ⟨ha,hw⟩
    have hn : ¬ Disjoint U (region a) := fun h => disjoint_left.mp h hu hmi
    change Has (paidWalls g t S U F) i
    unfold paidWalls
    apply cover_spans _ _ (support_bound hs i hu)
    refine mem_biUnion.mpr ⟨a,List.mem_toFinset.mpr haf,?_⟩
    obtain ⟨o,he⟩ := Option.isSome_iff_exists.mp hw
    rw [if_neg hn,he]
    rw [mem_Icc] at hmi
    exact mem_Icc.mpr ⟨min_le_of_left_le hmi.1,le_max_of_le_left hmi.2⟩
  · intro i hx
    change Has (paidWalls g t S U F) i at hx
    refine ob_close hi ?_ hx
    intro j hj
    obtain ⟨z,hz,hj⟩ := mem_biUnion.mp hj
    have hz' : z ∈ F := List.mem_toFinset.mp hz
    have hh := Coordinates.fixed_covered hg ht h0 hT hs hz'
    have hord := (mem_spans.mp (List.mem_filter.mp hz').1).ord
    split at hj
    · contradiction
    split at hj
    · rename_i o he
      have hop : o ∈ S ∧ InEnl g z o := by
        unfold witOf at he
        split at he
        · rename_i h
          obtain rfl := Option.some.inj he
          exact mem_filter.mp (min'_mem _ h)
        · contradiction
      have hob := barriers.holds o hop.1
      obtain ⟨h₁,h₂⟩ := hop.2
      rw [mem_Icc] at hj
      by_cases h : j < z.1
      · exact bridge hi hob (hh _ (mem_Icc.mpr ⟨le_rfl,hord⟩)) (by omega) h.le h₁
      by_cases h' : z.2 < j
      · exact bridge hi (hh _ (mem_Icc.mpr ⟨hord,le_rfl⟩)) hob h'.le (by omega) h₂
      exact hh _ (mem_Icc.mpr ⟨by omega,by omega⟩)
    · contradiction

/-! The removed window is a consecutive sublist. Both ends of this
window lie in the new item, and the two remaining lists exclude its
whole span. -/

open D3
variable {a : Replay d t} {r : Move d}

private def front (r : Move d) :=
  r.pre ++ if jLE r.events then [] else [r.left]

private def back (r : Move d) :=
  (if jRE r.events then [] else [r.right]) ++ r.post

private def eaten (r : Move d) :=
  (if jLE r.events then [r.left] else []) ++ [.wd r.word] ++
    (if jRE r.events then [r.right] else [])

private theorem new_list (r : Move d) : r.work = front r ++ r.result :: back r := by
  simp [Move.work,front,back,wrap,List.append_assoc]

private theorem window {ws : List (Item d)} (hw : ws = r.pre ++ r.left :: .wd r.word ::
    r.right :: r.post) : ws = front r ++ eaten r ++ back r := by
  rw [hw]; unfold front eaten back; split_ifs <;> simp

private theorem stays {y : Item d} (h : y ∈ front r ∨ y ∈ back r)
    (hn : SC.Phi.Inv g r.work) : y.hi + g < r.result.lo ∨ r.result.hi + g < y.lo := by
  have hp := all_gaps hn.gap hn.lohi
  rw [new_list] at hp
  obtain ⟨_,h₁,h₂⟩ := List.pairwise_append.mp hp
  exact h.imp (fun h => h₂ _ h _ List.mem_cons_self) (fun h => (List.pairwise_cons.mp h₁).1 _ h)

set_option maxHeartbeats 1400000 in
private theorem step_account (hd : 2 ≤ d) (hg : 2 ≤ g)
    (hs : a.src ∈ sources d t) (ha : Account R a)
    (hi : SC.Phi.Inv g a.work) (hn : SC.Phi.Inv g r.work) (hr : r ∈ moves g a.work)
    (P : Finset ℕ) (j : ℕ) : Account R (advance g P a r j) := by
  let l : Layer d := ⟨a.work, fun _ _ => 0, []⟩
  have hv : Coordinates.Valid {a.src with centered := ∅} l :=
    ⟨fun _ _ _ _ _ _ => rfl,by simp,by simp [l]⟩
  obtain ⟨hf,_,hy⟩ := Coordinates.move_focus (l := l) hr
  change focus a.work = _ at hf
  have hw : a.work = front r ++ eaten r ++ back r := window (focus_spec hf).1
  obtain ⟨hlo,hhi,hleft,hright⟩ := (Coordinates.result_move hd hg hi hv hr).1
  have hh := hi.gap
  rw [(focus_spec hf).1] at hh
  obtain ⟨hb,hc⟩ := gap_win hh
  have hv' : r.word.s ≤ r.word.e := hi.lohi (.wd r.word) (by rw [hw]; simp [eaten])
  have within : ∀ y ∈ eaten r, r.result.lo ≤ y.lo ∧ y.hi ≤ r.result.hi := by
    intro y h
    simp only [eaten,List.mem_append,List.mem_singleton] at h
    rcases h with (h|rfl)|h
    · split at h
      · rename_i hl
        rw [List.mem_singleton.mp h,hleft hl]
        exact ⟨le_rfl,by omega⟩
      · contradiction
    · exact ⟨hlo,hhi⟩
    · split at h
      · rename_i hr'
        rw [List.mem_singleton.mp h,hright hr']
        exact ⟨by omega,le_rfl⟩
      · contradiction
  have mid : ∀ i ∈ support R a.src, i ∈ region (loc r.result) ↔ Has ((eaten r).map loc) i := by
    intro i hi'
    rw [has_loc]
    constructor
    · intro h
      obtain ⟨y,hy,hj⟩ := has_loc.mp (ha.cover _ hi')
      refine ⟨y,?_,hj⟩
      rw [hw] at hy
      simp only [List.mem_append] at hy
      by_contra he
      have hstay := stays (r := r) (y := y) (by tauto) hn
      simp only [region,mem_Icc] at hj h
      omega
    · rintro ⟨y,hy,h⟩
      obtain ⟨hl,hu⟩ := within y hy
      exact mem_Icc.mpr ⟨hl.trans (mem_Icc.mp h).1,(mem_Icc.mp h).2.trans hu⟩
  have keep : ∀ y, y ∈ front r ∨ y ∈ back r → y ∈ a.work := by
    intro y h; rw [hw]; simp only [List.mem_append]; tauto
  have old_paid (i : ℕ) (hi : i ≤ t) (hw : Has a.walls i) : Has (r.walls g t a.walls) i := by
    unfold Move.walls
    split
    · obtain ⟨z,hz,h⟩ := hw
      exact cover_spans g (mem_biUnion.mpr ⟨z,List.mem_toFinset.mpr (List.mem_cons_of_mem _ hz),h⟩) hi
    · exact hw
  constructor
  · intro i h
    obtain ⟨y,hy,hj⟩ := has_loc.mp (ha.cover _ h)
    rw [hw] at hy
    change Has (r.work.map loc) i
    rw [new_list,has_loc]
    simp only [List.mem_append] at hy
    rcases hy with (h₁|h₁)|h₁
    · exact ⟨y,by simp [h₁],hj⟩
    · exact ⟨_,by simp, (mid _ h).mpr (has_loc.mpr ⟨y,h₁,hj⟩)⟩
    · exact ⟨y,by simp [h₁],hj⟩
  · intro v h
    change .wd v ∈ r.work at h
    rw [new_list,List.mem_append,List.mem_cons] at h
    by_cases he : r.result = .wd v
    · have he' := (nw_key hy).1.1
      rw [he] at he'
      have hobs : ∀ y ∈ eaten r, isOb y = false := by
        intro y hy'
        simp only [eaten,List.mem_append,List.mem_singleton] at hy'
        rcases hy' with (hy'|rfl)|hy'
        · split at hy'
          · rename_i hl
            rw [List.mem_singleton.mp hy']
            simp [hl,isOb] at he'
            exact he'.1
          · contradiction
        · rfl
        · split at hy'
          · rename_i hr'
            rw [List.mem_singleton.mp hy']
            simp [hr',isOb] at he'
            exact he'.2
          · contradiction
      have sub : ∀ y ∈ eaten r, y ∈ a.work := by
        intro y hy'; rw [hw]; simp [hy']
      have hp := sep_work hi
      rw [hw,List.map_append,List.map_append] at hp
      have heaten := (List.pairwise_append.mp (List.pairwise_append.mp hp).1).2.1
      have ord : ∀ z ∈ (eaten r).map loc, z.1 ≤ z.2 := by
        intro z hz
        obtain ⟨y,hmem,rfl⟩ := List.mem_map.mp hz
        exact hi.lohi y (sub y hmem)
      have hm := partition hs heaten ord mid
      rw [he] at hm
      have hm' : total (degreeAt R a.src (v.s,v.e)) = ((eaten r).map deg).sum := by
        change total (mass R a.src (region (loc (.wd v)))) = _
        rw [← hm]
        rw [total_sum,List.map_map,List.map_map]
        refine congrArg List.sum (List.map_congr_left fun y hy' => ?_)
        cases y with
        | wd w => exact (ha.words _ (sub _ hy')).symm
        | ob => exact (Bool.false_ne_true (hobs _ hy').symm).elim
      change v.deg = total (degreeAt R a.src (v.s,v.e))
      rw [hm',nw_add hy v he]
      unfold eaten
      split_ifs <;> simp [deg] <;> omega
    · exact ha.words _ (keep _ (by tauto))
  · intro i h ho
    have ht := support_bound hs i h
    by_cases hold : Ob a.work i
    · exact old_paid _ ht (ha.paid _ h hold)
    change Ob r.work i at ho
    obtain ⟨y,hy',hy''⟩ := ho
    rw [new_list,List.mem_append,List.mem_cons] at hy'
    have he : y = r.result := by
      by_contra he; exact hold ⟨y,keep _ (by tauto),hy''⟩
    subst y
    obtain ⟨hob,hy'⟩ := at_ob.mp hy''
    change Has (r.walls g t a.walls) i
    rw [Move.walls,if_pos hob]
    apply cover_spans _ _ ht
    refine mem_biUnion.mpr ⟨r.hull,List.mem_toFinset.mpr List.mem_cons_self,?_⟩
    have hl : r.left ∈ a.work := by rw [(focus_spec hf).1]; simp
    have hr' : r.right ∈ a.work := by rw [(focus_spec hf).1]; simp
    simp only [region,mem_Icc] at hy'
    rw [mem_Icc]
    constructor
    · simp only [Move.hull,Bool.and_eq_true]; split
      · rename_i hj
        have he := hleft hj.1
        by_contra hn
        exact hold ⟨_,hl,at_ob.mpr ⟨hj.2,mem_Icc.mpr ⟨by change r.left.lo ≤ i; omega,
          (le_of_not_ge hn)⟩⟩⟩
      · exact hy'.1
    · simp only [Move.hull,Bool.and_eq_true]; split
      · rename_i hj
        have he := hright hj.1
        by_contra hn'
        exact hold ⟨_,hr',at_ob.mpr ⟨hj.2,mem_Icc.mpr ⟨le_of_not_ge hn',
          by change i ≤ r.right.hi; omega⟩⟩⟩
      · exact hy'.2
  · intro i hw'
    have old (i) (hh : Has a.walls i) : Ob r.work i :=
      Coordinates.holds_move (l := l) hi hr i (ha.inside _ hh)
    change Has (r.walls g t a.walls) i at hw'
    unfold Move.walls at hw'
    split at hw'
    · rename_i hob
      refine ob_close hn ?_ hw'
      intro k hk
      obtain ⟨z,hz,hk⟩ := mem_biUnion.mp hk
      rcases List.mem_cons.mp (List.mem_toFinset.mp hz) with rfl|hz
      · cases he : r.result with
        | ob a b att => exact (Coordinates.hull_ok (l := l) hi hr hn he).2 k hk
        | wd => simp [he,isOb] at hob
      · exact old _ ⟨z,hz,hk⟩
    · exact old _ hw'

private theorem accounts (hd : 2 ≤ d) (p : Par) (x : Instc d) (L : Plan d) (w : Word d x.t)
    (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) {a : Replay d x.t} {n : ℕ}
    (ha : a ∈ layer L p x w n) : Account p.R a := by
  induction n generalizing a with
  | zero =>
    have hi := (layer_valid p x L w hr hg ha).1
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ha
    exact start_account hs (perm_bound x w) (by omega) hi
  | succ n ih =>
    have hn := (layer_valid p x L w hr hg ha).1
    rw [layer_succ] at ha
    obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp ha
    unfold reduce at h
    split at h
    · obtain ⟨⟨r,j⟩,hj,rfl⟩ := List.mem_map.mp h
      have hm : r ∈ moves L.block.g b.work := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hj)
      exact step_account hd hg (layer_reach p x L w hb).1 (ih hb)
        (layer_valid p x L w hr hg hb).1 hn hm _ _
    · rw [List.mem_singleton.mp h]
      exact ih hb

end CritFPTAS.CA1V2J.P4
end

/-! ## The neutral occurrence and the final split -/

noncomputable section
namespace CritFPTAS.CA1V2J
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words
variable {d m t : ℕ}
namespace P4
open D2 P3.Cut

private def unitRecipe (d t : ℕ) : Recipe d t :=
  ⟨false,fun _ => none,fun _ => (false,false),fun _ _ => (false,none),∅⟩

private theorem unit_occurrence :
    (unitRecipe d t).src.occurrence = [0] := by
  simp [unitRecipe,Recipe.src,source,entry,D2.labels,selected]

private theorem unit_unique {r : Recipe d t} (hr : r.Valid) (h : r.src.occurrence = [0]) :
    r = unitRecipe d t := by
  obtain ⟨pin,f,e,v,C⟩ := r
  obtain ⟨_,_,hend,hc⟩ := hr
  simp only [Recipe.src,source,List.cons.injEq] at h
  have hp : pin = false := by
    have := h.1
    cases pin <;> simp_all only [Bool.toNat_true,Nat.one_ne_zero]
  have ht (k : Fin t) : f k = none ∧ ¬ (D2.labels (v k)).Nonempty := by
    by_contra hb
    have h₀ : (f k).isSome || decide (D2.labels (v k)).Nonempty := by
      cases h' : f k <;> simp [h'] at hb ⊢
      exact nonempty_iff_ne_empty.mpr hb
    have hm : k.val ∈ (List.finRange t).flatMap (fun j =>
        entry j (f j) (e j) (v j) (decide (j ∈ C))) :=
      List.mem_flatMap.mpr ⟨k,by simp,by simp [entry,h₀]⟩
    rw [h.2] at hm
    contradiction
  have hf : f = fun _ => none := funext fun k => (ht k).1
  have he : e = fun _ => (false,false) := by
    funext k
    simpa [hf,endOpts] using hend k
  have hv : v = fun _ _ => (false,none) := by
    funext k j
    have hn : selected (v k j) ≠ true := fun h' =>
      (ht k).2 ⟨j,mem_filter.mpr ⟨mem_univ _,h'⟩⟩
    rcases h' : v k j with ⟨b,_|y⟩ <;> cases b <;> simp [selected,h'] at hn ⊢
  have hc' : C = ∅ := by simpa [hv,priorityTimes] using hc
  rw [hp,hf,he,hv,hc']
  rfl

private theorem unit_filter :
    ((Recipe.all d t).filter fun r => decide (r.src.occurrence = [0])) = [unitRecipe d t] := by
  apply List.perm_singleton.mp
  apply (List.perm_ext_iff_of_nodup ((Recipe.nd d t).filter _) (by simp)).mpr
  intro r
  rw [List.mem_filter,decide_eq_true_eq,Recipe.mem_all,List.mem_singleton]
  refine ⟨fun h => unit_unique h.1 h.2,?_⟩
  rintro rfl
  refine ⟨⟨?_,?_,?_,empty_subset _⟩,unit_occurrence⟩
  · intro k; simp [unitRecipe,selOpts]; split <;> simp
  · simp [LongCompat,unitRecipe,isLong]
  · simp [unitRecipe,endOpts]

private theorem neutral_degree {s : Source d t} (hs : s ∈ sources d t)
    (h : s.occurrence = [0]) (R : ℕ) : s.degree R = 0 := by
  rw [← Recipe.all_map] at hs
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs
  rw [unit_unique (Recipe.mem_all.mp hr) h]
  simp [unitRecipe,Recipe.src,Source.degree,source,requested,D2.optional,armNeed,sideNeed,axisLabels]
  ext; simp

variable (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

private theorem unit_finished :
    unfinishedAny (start L p x (permanents x.P w) (unitRecipe d x.t).src).work = false := by
  let P := insert 0 (insert x.t (permanents x.P w))
  have hp : ∀ i ∈ P, i ≤ x.t := by
    simp only [P,mem_insert]
    rintro i (rfl|rfl|hi)
    · exact Nat.zero_le _
    · exact le_rfl
    · exact P3.perm_bound x w i hi
  have hu : support p.R (unitRecipe d x.t).src = ∅ := by
    simp only [unitRecipe,Recipe.src,support,row_source]
    simp [source,D2.optional,raw,requested,armNeed,sideNeed,armSites,D2.labels,selected]
    constructor <;> ext <;> simp
  apply List.any_eq_false.mpr
  intro y hy
  change y ∈ (spans L.block.g x.t (support p.R (unitRecipe d x.t).src ∪ P)).map
    (item p.R (unitRecipe d x.t).src P) at hy
  rw [hu,empty_union] at hy
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
  have he := P3.mem_spans.mp hz
  have hn : ¬ Disjoint P (Icc z.1 z.2) := fun h =>
    disjoint_left.mp h (he.ends hp).1 (mem_Icc.mpr ⟨le_rfl,he.ord⟩)
  rw [item,if_neg hn]
  exact Bool.false_ne_true

private theorem select_flatMap {α β : Type} (f : α → List β) (p : α → Bool) (q : β → Bool)
    (l : List α) (he : ∀ a ∈ l, ∀ b ∈ f a, q b = p a) :
    (l.flatMap f).filter q = (l.filter p).flatMap f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons,List.filter_append,ih (fun c hc => he c (List.mem_cons_of_mem _ hc))]
    have hh := he a List.mem_cons_self
    cases h : p a
    · have hf : (f a).filter q = [] := List.filter_eq_nil_iff.mpr
        (fun b hb => by simp [hh b hb,h])
      simp [h,hf]
    · have hf : (f a).filter q = f a := List.filter_eq_self.mpr (fun b hb => (hh b hb).trans h)
      simp [h,hf]

private def neutral (a : Replay d t) := decide (a.src.occurrence = [0])

private theorem layer_unit (n : ℕ) :
    (P3.layer L p x w n).filter neutral =
      [start L p x (permanents x.P w) (unitRecipe d x.t).src] := by
  induction n with
  | zero =>
    change ((sources d x.t).map (start L p x (permanents x.P w))).filter neutral = _
    rw [← Recipe.all_map,List.map_map,List.filter_map]
    change List.map _ ((Recipe.all d x.t).filter fun r => decide (r.src.occurrence = [0])) = _
    rw [unit_filter]
    rfl
  | succ n ih =>
    rw [P3.layer_succ, select_flatMap _ neutral,ih]
    · simp [reduce,unit_finished]
    · intro a _ b hb
      unfold reduce at hb
      split at hb
      · obtain ⟨z,_,rfl⟩ := List.mem_map.mp hb
        rfl
      · rw [List.mem_singleton.mp hb]

private theorem split_empty (a : Replay d x.t) (c : List (Part d x.t))
    (hc : c ∈ split L p x a) : c.isEmpty = neutral a := by
  unfold split at hc
  split at hc
  · contradiction
  split at hc
  · rename_i he
    rw [List.mem_singleton.mp hc]
    simp [neutral,he]
  · rename_i he
    obtain ⟨bs,_,hc⟩ := List.mem_flatMap.mp hc
    have hn := (List.mem_filter.mp hc).2
    simpa [neutral,he] using hn

private theorem empty_unique :
    (((finals L p x (permanents x.P w)).flatMap (split L p x)).filter List.isEmpty) = [[]] := by
  rw [select_flatMap _ neutral _ _ (fun a _ => split_empty L p x a)]
  unfold finals
  rw [show (fun l : List (Replay d x.t) => l.flatMap (reduce L x (permanents x.P w)))^[
      rounds L p x (permanents x.P w)] ((original x).map (start L p x (permanents x.P w))) =
      P3.layer L p x w _ from rfl, layer_unit]
  have he : (start L p x (permanents x.P w) (unitRecipe d x.t).src).src.occurrence = [0] :=
    unit_occurrence
  simp [split,unit_finished,he]

private theorem slice {c : List (Part d x.t)} (hc : compatible L p x w c)
    {I : Part d x.t} (hi : I ∈ c) (hk : I.recd.base.tkind = .wall) :
    Adv.WallSlice4 L.block (permanents x.P w) I.recd := by
  rcases hc with rfl|h
  · contradiction
  have ho := (h.2.1 I hi).2.2
  rw [if_pos hk] at ho
  exact ho

end P4


namespace P4
open D2 D4 P3.Barrier
variable {g R : ℕ} {a : Replay d t} {xs ys zs us : List (Item d)}
  {bs : List (Block d)} {b : Block d}

/-! Every occupied site on a wall survives taking the participating
slices. The intervening idle permanent sites need not survive. -/

private abbrev Gap (g : ℕ) (y z : Item d) := y.hi + g < z.lo

private structure Slices (U : Finset ℕ) (g : ℕ) (xs ys : List (Item d)) : Prop where
  sep : ys.Pairwise (Gap g)
  ord : ∀ y ∈ ys, y.lo ≤ y.hi
  parent : ∀ y ∈ ys, ∃ z ∈ xs, z.lo ≤ y.lo ∧ y.hi ≤ z.hi
  free : ∀ v, .wd v ∈ ys → .wd v ∈ xs
  cover : ∀ i ∈ U, Has (xs.map loc) i → Has (ys.map loc) i

private theorem unchanged {U : Finset ℕ} (hp : xs.Pairwise (Gap g))
    (ho : ∀ y ∈ xs, y.lo ≤ y.hi) : Slices U g xs xs :=
  ⟨hp,ho,fun y hy => ⟨y,hy,le_rfl,le_rfl⟩,fun _ h => h,fun _ _ h => h⟩

private theorem Slices.append {U : Finset ℕ} (h : Slices U g xs ys)
    (h' : Slices U g zs us) (hp : (xs ++ zs).Pairwise (Gap g)) :
    Slices U g (xs ++ zs) (ys ++ us) := by
  constructor
  · refine List.pairwise_append.mpr ⟨h.sep,h'.sep,?_⟩
    intro y hy u hu
    obtain ⟨x,hx,_,hy'⟩ := h.parent _ hy
    obtain ⟨z,hz,hu',_⟩ := h'.parent _ hu
    have hh := (List.pairwise_append.mp hp).2.2 x hx z hz
    unfold Gap at hh ⊢
    omega
  · intro y hy; exact (List.mem_append.mp hy).elim (h.ord y) (h'.ord y)
  · intro y hy
    rcases List.mem_append.mp hy with h₁|h₁
    · obtain ⟨x,hx,hx'⟩ := h.parent y h₁
      exact ⟨x,List.mem_append_left _ hx,hx'⟩
    · obtain ⟨x,hx,hx'⟩ := h'.parent y h₁
      exact ⟨x,List.mem_append_right _ hx,hx'⟩
  · intro v hv
    exact List.mem_append.mpr ((List.mem_append.mp hv).imp (h.free v) (h'.free v))
  · intro i hi
    simp only [has_loc,List.mem_append,or_and_right,exists_or]
    exact Or.imp (has_loc.mp ∘ h.cover i hi ∘ has_loc.mpr)
      (has_loc.mp ∘ h'.cover i hi ∘ has_loc.mpr)

private theorem wall_slices (hg : 1 ≤ g) (ha : SC.Phi.Inv g a.work)
    (htime : ∀ y ∈ a.work, y.hi ≤ t) (hc : Account R a)
    {lo hi : ℕ} {att : List (SC.Phi.Rec d)} (hy : .ob lo hi att ∈ a.work) (stop : Bool) :
    Slices (D2.support R a.src) g [.ob lo hi att]
      ((wallSpans g a lo hi stop).map (sliceItem att)) := by
  let Y := (a.walls.filter (enclosed (lo,hi))).toFinset.biUnion fun z => region z
  let S := if stop then insert lo Y else Y
  have ho : lo ≤ hi := ha.lohi _ hy
  have ht : hi ≤ t := htime _ hy
  have hS : ∀ j ∈ S, lo ≤ j ∧ j ≤ hi := by
    have hh : ∀ j ∈ Y, lo ≤ j ∧ j ≤ hi := by
      intro j hj
      obtain ⟨z,hz,hj⟩ := mem_biUnion.mp hj
      obtain ⟨_,hz⟩ := List.mem_filter.mp (List.mem_toFinset.mp hz)
      simp only [enclosed,decide_eq_true_eq] at hz
      rw [mem_Icc] at hj
      omega
    intro j hj
    unfold S at hj
    split at hj
    · rcases mem_insert.mp hj with rfl|hj
      · exact ⟨le_rfl,ho⟩
      · exact hh j hj
    · exact hh j hj
  have hb : ∀ j ∈ S, j ≤ t := fun j hj => (hS j hj).2.trans ht
  change Slices _ _ _ ((spans g t S).map (sliceItem att))
  constructor
  · exact List.pairwise_map.mpr (apart_spans g t S hb)
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    exact (P3.mem_spans.mp hz).ord
  · intro y hy'
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy'
    obtain ⟨h₁,h₂⟩ := (P3.mem_spans.mp hz).ends hb
    exact ⟨_,List.mem_singleton_self _,(hS _ h₁).1,(hS _ h₂).2⟩
  · intro v hv
    obtain ⟨z,_,he⟩ := List.mem_map.mp hv
    simp [sliceItem] at he
  · intro i hi' hx
    obtain ⟨y,hy',hi''⟩ := has_loc.mp hx
    rw [List.mem_singleton.mp hy'] at hi''
    obtain ⟨z,hz,hzi⟩ := hc.paid _ hi' ⟨_,hy,at_ob.mpr ⟨rfl,hi''⟩⟩
    have he := contains_of_cover hg (sep_work ha) (List.mem_map_of_mem hy) hi'' hzi
      (fun j hj => by
        obtain ⟨v,hv,h⟩ := hc.inside _ ⟨z,hz,hj⟩
        exact has_loc.mpr ⟨v,hv,(at_ob.mp h).2⟩)
    have hm : i ∈ Y := mem_biUnion.mpr ⟨z,List.mem_toFinset.mpr
      (List.mem_filter.mpr ⟨hz,decide_eq_true he⟩),hzi⟩
    have hm' : i ∈ S := by unfold S; split <;> simp [hm]
    obtain ⟨u,hu,hu'⟩ := cover_spans g hm' (hb _ hm')
    exact has_loc.mpr ⟨_,List.mem_map.mpr ⟨u,hu,rfl⟩,hu'⟩

private def Closed (b : Block d) : Prop :=
  (∀ v ∈ b.stretch, ∃ i, v.st = .CD i) ∧
    ∀ v, b.terminal = .wd v → v.st.unfinished = false

private theorem slice_flat (g : ℕ) (a : Replay d t) (lo hi : ℕ) (att : List (SC.Phi.Rec d))
    (ws : List (WWord d)) (ht : lo ≤ t) :
    (wallBlocks g a lo hi att ws).flatMap Block.work =
      ws.map Item.wd ++ (wallSpans g a lo hi (!ws.isEmpty)).map (sliceItem att) := by
  unfold wallBlocks
  split
  · rename_i he
    cases ws with
    | nil => rw [he]; rfl
    | cons w ws =>
      have h : Has (wallSpans g a lo hi (! (w :: ws).isEmpty)) lo :=
        cover_spans g (mem_insert_self ..) ht
      rw [he] at h
      simp [Has] at h
  · rename_i z zs he
    have hs : (zs.map fun u => (⟨[],sliceItem att u⟩ : Block d)).flatMap Block.work =
        zs.map (sliceItem att) := by
      clear he
      induction zs with
      | nil => rfl
      | cons u us ih => simp only [List.map_cons,List.flatMap_cons,ih]; rfl
    rw [List.flatMap_cons,hs,he]
    simp [Block.work]

private theorem grouped_slices (hg : 1 ≤ g) (ha : SC.Phi.Inv g a.work)
    (htime : ∀ y ∈ a.work, y.hi ≤ t) (hc : Account R a)
    {ws : List (WWord d)} (hws : ∀ v ∈ ws, ∃ i, v.st = .CD i)
    (hsub : ws.map Item.wd ++ xs ⊆ a.work) (hp : (ws.map Item.wd ++ xs).Pairwise (Gap g))
    (hbs : bs ∈ group g a xs ws) :
    Slices (support R a.src) g (ws.map Item.wd ++ xs) (bs.flatMap Block.work) ∧
      ∀ b ∈ bs, Closed b := by
  induction xs generalizing ws bs with
  | nil =>
    cases ws <;> simp [group] at hbs
    subst bs
    exact ⟨unchanged (xs := []) (by simp) (by simp),by simp⟩
  | cons y xs ih =>
    have hrest (l : List (Block d)) (hl : l ∈ group g a xs []) :=
      ih (ws := []) (bs := l) (by simp)
        (by simpa using (show xs ⊆ a.work from fun z hz => hsub (by simp [hz])))
        (by simpa using (List.pairwise_cons.mp (List.pairwise_append.mp hp).2.1).2) hl
    have hpair : ((ws.map Item.wd ++ [y]) ++ xs).Pairwise (Gap g) := by simpa using hp
    have hbefore := (List.pairwise_append.mp hpair).1
    have hord : ∀ z ∈ ws.map Item.wd ++ [y], z.lo ≤ z.hi := by
      intro z hz
      refine ha.lohi _ (hsub ?_)
      exact List.mem_append.mp hz |>.elim (List.mem_append_left _) fun e =>
        List.mem_append_right _ (List.mem_cons.mpr (.inl (List.mem_singleton.mp e)))
    cases y with
    | ob lo hi att =>
      have hy : .ob lo hi att ∈ a.work := hsub (by simp)
      rw [group] at hbs
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hbs
      obtain ⟨h₁,h₂⟩ := hrest l hl
      constructor
      · have hpre := (unchanged (U := support R a.src) (List.pairwise_append.mp hbefore).1
            (fun z hz => hord z (List.mem_append_left _ hz))).append
            (wall_slices hg ha htime hc hy (!ws.isEmpty)) hbefore
        have ht : lo ≤ t := le_trans (ha.lohi _ hy) (htime _ hy)
        rw [List.flatMap_append,slice_flat _ _ _ _ _ _ ht]
        simpa using hpre.append h₁ hpair
      · intro b hb
        rcases List.mem_append.mp hb with hb|hb
        · unfold wallBlocks at hb
          split at hb
          · contradiction
          · rcases List.mem_cons.mp hb with rfl|hb
            · exact ⟨hws,by simp [sliceItem]⟩
            · obtain ⟨z,_,rfl⟩ := List.mem_map.mp hb
              simp [Closed,sliceItem]
        · exact h₂ b hb
    | wd v =>
      rw [group] at hbs
      split at hbs
      · contradiction
      · rename_i hv
        have close (h : bs ∈ (group g a xs []).map (⟨ws,.wd v⟩ :: ·)) :
            Slices (support R a.src) g (ws.map Item.wd ++ .wd v :: xs) (bs.flatMap Block.work) ∧
              ∀ b ∈ bs, Closed b := by
          obtain ⟨l,hl,rfl⟩ := List.mem_map.mp h
          obtain ⟨h₁,h₂⟩ := hrest l hl
          constructor
          · simpa [Block.work] using (unchanged hbefore hord).append h₁ hpair
          · intro b hb
            rcases List.mem_cons.mp hb with rfl|hb
            · exact ⟨hws,by simpa using hv⟩
            · exact h₂ b hb
        split at hbs
        · rename_i hcd
          rcases List.mem_append.mp hbs with h|h
          · exact close h
          have hn : ∀ u ∈ ws ++ [v], ∃ i, u.st = .CD i := by
            intro u hu
            rcases List.mem_append.mp hu with hu|hu
            · exact hws _ hu
            rw [List.mem_singleton.mp hu]
            cases he : v.st <;> simp [WSt.cdPiv,he] at hcd ⊢
          simpa using ih hn (by simpa using hsub) (by simpa using hp) h
        · exact close hbs

private theorem first_mem (b : Block d) : ∃ y ∈ b.work, y.lo = b.span.1 := by
  cases b with
  | mk ws y =>
    cases ws with
    | nil => exact ⟨y,by simp [Block.work],rfl⟩
    | cons v ws => exact ⟨.wd v,by simp [Block.work],rfl⟩

private theorem last_mem (b : Block d) : b.terminal ∈ b.work := by simp [Block.work]

private theorem grouped_gaps (hp : (bs.flatMap Block.work).Pairwise (Gap g)) :
    (bs.map Block.span).Pairwise (Apart g) := by
  induction bs with
  | nil => exact .nil
  | cons b bs ih =>
    rw [List.flatMap_cons,List.pairwise_append] at hp
    refine List.pairwise_cons.mpr ⟨?_,ih hp.2.1⟩
    intro u hu
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hu
    obtain ⟨y,hy,he⟩ := first_mem z
    unfold Apart
    rw [← he]
    exact hp.2.2 _ (last_mem b) y (List.mem_flatMap.mpr ⟨z,hz,hy⟩)

private theorem piece_gap (hp : (bs.flatMap Block.work).Pairwise (Gap g)) (hb : b ∈ bs) :
    b.work.Pairwise (Gap g) := by
  obtain ⟨l,r,rfl⟩ := List.append_of_mem hb
  rw [List.flatMap_append,List.flatMap_cons] at hp
  exact (List.pairwise_append.mp (List.pairwise_append.mp hp).2.1).1

private theorem piece_bounds (hp : b.work.Pairwise (Gap g)) (ho : ∀ y ∈ b.work, y.lo ≤ y.hi)
    {y : Item d} (hy : y ∈ b.work) : b.span.1 ≤ y.lo ∧ y.hi ≤ b.span.2 := by
  constructor
  · obtain ⟨ws,v⟩ := b
    cases ws with
    | nil =>
      change y ∈ [v] at hy
      rw [List.mem_singleton.mp hy]; exact le_rfl
    | cons u ws =>
      change y ∈ Item.wd u :: (ws.map Item.wd ++ [v]) at hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact le_rfl
      · have hu : u.s ≤ u.e := ho (.wd u) (by simp [Block.work])
        have hh : u.e + g < y.lo := (List.pairwise_cons.mp hp).1 y hy
        change u.s ≤ _
        omega
  · rw [Block.work,List.pairwise_append] at hp
    rcases List.mem_append.mp hy with h|h
    · have hh : y.hi + g < b.terminal.lo := hp.2.2 y h _ List.mem_cons_self
      have hv := ho _ (last_mem b)
      change y.hi ≤ b.terminal.hi
      omega
    · rw [List.mem_singleton.mp h]; exact le_rfl

set_option maxHeartbeats 800000 in
private theorem piece_degree (hg : 1 ≤ g) (hs : a.src ∈ sources d t) (ha : Account R a)
    (h : Slices (support R a.src) g a.work (bs.flatMap Block.work)) :
    ((bs.map Block.span).map (degreeAt R a.src)).sum = a.src.degree R ∧
    ∀ b ∈ bs,
      let l := restrictTo g R a b
      l.src.degree R = degreeAt R a.src b.span ∧
      total (l.src.degree R) =
        ((b.stretch.map WWord.toRec).map (·.deg)).sum + (termRec R l.src b.terminal).deg := by
  have hp := grouped_gaps h.sep
  have all (b : Block d) (hb : b ∈ bs) (y) (hy : y ∈ b.work) : y ∈ bs.flatMap Block.work :=
    List.mem_flatMap.mpr ⟨b,hb,hy⟩
  have bounds (b : Block d) (hb : b ∈ bs) {y} (hy : y ∈ b.work) :=
    piece_bounds (piece_gap h.sep hb) (fun v hv => h.ord v (all b hb v hv)) hy
  have covered (i) (hi : i ∈ support R a.src) :
      ∃ b ∈ bs, Has (b.work.map loc) i ∧ i ∈ region b.span := by
    obtain ⟨y,hy,hi'⟩ := has_loc.mp (h.cover i hi (ha.cover i hi))
    obtain ⟨b,hb,hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨hl,hr⟩ := bounds b hb hy
    exact ⟨b,hb,has_loc.mpr ⟨y,hy,hi'⟩,mem_Icc.mpr
      ⟨hl.trans (mem_Icc.mp hi').1,(mem_Icc.mp hi').2.trans hr⟩⟩
  have cover : ∀ i ∈ support R a.src, Has (bs.map Block.span) i := by
    intro i hi
    obtain ⟨b,hb,_,hj⟩ := covered i hi
    exact ⟨_,List.mem_map_of_mem hb,hj⟩
  constructor
  · refine (partition hs hp ?_ ?_).trans (mass_all hs R)
    · intro z hz
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hz
      exact (bounds b hb (last_mem b)).1.trans (h.ord _ (all b hb _ (last_mem b)))
    · intro i hi
      exact iff_of_true (mem_range.mpr (Nat.lt_succ_of_le (P3.support_bound hs i hi))) (cover _ hi)
  · intro b hb
    have hm := List.mem_map_of_mem (f := Block.span) hb
    have hn : ∀ i ∈ support R a.src, i ∈ region b.span ↔ Has (b.work.map loc) i := by
      intro i hi
      constructor
      · intro hbi
        obtain ⟨c,hc,hci,hc'⟩ := covered i hi
        have he : b = c := by
          have hgap : bs.Pairwise (fun b c => Apart g b.span c.span) := List.pairwise_map.mp hp
          obtain ⟨k,rfl⟩ := List.mem_iff_get.mp hb
          obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hc
          rw [mem_Icc] at hbi hc'
          rcases lt_trichotomy k j with h'|rfl|h'
          · have hh := hgap.rel_get_of_lt h'; unfold Apart at hh; omega
          · rfl
          · have hh := hgap.rel_get_of_lt h'; unfold Apart at hh; omega
        exact he.symm ▸ hci
      · intro hx
        obtain ⟨y,hy,hyi⟩ := has_loc.mp hx
        obtain ⟨hl,hr⟩ := bounds b hb hy
        exact mem_Icc.mpr ⟨hl.trans (mem_Icc.mp hyi).1,(mem_Icc.mp hyi).2.trans hr⟩
    have ho : ∀ u ∈ b.work.map loc, u.1 ≤ u.2 := by
      intro u hu
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hu
      exact h.ord _ (all b hb y hy)
    have H := partition hs (List.pairwise_map.mpr (piece_gap h.sep hb) :
        (b.work.map loc).Pairwise (Apart g)) ho hn
    obtain ⟨hd,he⟩ := restricted hs hg hp cover hm
    refine ⟨hd,?_⟩
    change total ((D4.restrictSource a.src b.span).degree R) = _
    rw [hd]
    change total (mass R a.src (region b.span)) = _
    rw [← H]
    rw [total_sum]
    simp only [Block.work,List.map_append,List.map_map,List.map_singleton,List.sum_append,
      List.sum_singleton,Function.comp_def]
    apply congrArg₂ Nat.add
    · refine congrArg List.sum (List.map_congr_left fun v hv => ?_)
      exact (ha.words v (h.free v (all b hb _ (by simp [Block.work,hv])))).symm
    · have hy := last_mem b
      have hh := bounds b hb hy
      have hter := he (loc b.terminal) (Icc_subset_Icc hh.1 hh.2)
      have hw : ∀ v, b.terminal = .wd v →
          v.deg = total (degreeAt R a.src (v.s,v.e)) := by
        intro v hv
        exact ha.words v (h.free v (all b hb _ (by rw [← hv]; exact hy)))
      change total (degreeAt R a.src (loc b.terminal)) =
        (termRec R (D4.restrictSource a.src b.span) b.terminal).deg
      cases e : b.terminal with
      | wd v => exact (hw v e).symm
      | ob l r att =>
        rw [e] at hter
        exact congrArg total hter.symm

/-! D4 projects the drop-last stretch and the terminal of each restricted
history. Rows, their wires and their signs leave these fields unchanged. -/

private theorem stretch_eq (g R : ℕ) (a : Replay d t) (b : Block d) :
    stretch (restrictTo g R a b) = b.stretch := by
  change SC.Phi.words (b.stretch.map Item.wd ++ [b.terminal]).dropLast = _
  rw [List.dropLast_concat]
  unfold SC.Phi.words
  simp [List.filterMap_map]

private theorem terminal_eq (g R : ℕ) (a : Replay d t) (b : Block d) :
    terminal (restrictTo g R a b) = b.terminal := by
  change (b.stretch.map Item.wd ++ [b.terminal]).getLast?.getD _ = _
  simp

private theorem from_block (hc : Closed b)
    (hd : total ((restrictTo g R a b).src.degree R) =
      ((b.stretch.map WWord.toRec).map (·.deg)).sum +
        (termRec R (restrictTo g R a b).src b.terminal).deg) (s : Fin d) :
    (skeleton R (restrictTo g R a b) s).FromFinal (restrictTo g R a b).work := by
  constructor
  · simp only [IRec.kDeg,skeleton,stretch_eq,terminal_eq]
    exact hd
  · refine ⟨[],[],b.stretch,hc.1,?_,?_,?_⟩
    · simp only [skeleton,stretch_eq]
    · simp only [skeleton,stretch_eq]
    · simp only [skeleton,terminal_eq]
      simp only [restrictTo,Block.work]
      cases ht : b.terminal with
      | ob l r att => exact Or.inr ⟨l,r,att,rfl,rfl,rfl,rfl,Or.inr rfl⟩
      | wd v =>
        refine Or.inl ⟨v,rfl,rfl,hc.2 _ ht,rfl,?_⟩
        cases he : v.st.cdPiv <;> simp [D4.mark,he]

private theorem product_data {α β : Type} {xs : List α} {ys : List β} {f : α → List β}
    (q : α → A3) (k : β → A3) (P : β → Prop)
    (hm : ys ∈ D4.product (xs.map f))
    (h : ∀ a ∈ xs, ∀ b ∈ f a, k b = q a ∧ P b) :
    ys.map k = xs.map q ∧ ∀ y ∈ ys, P y := by
  induction xs generalizing ys with
  | nil =>
    simp [D4.product] at hm
    simp [hm]
  | cons x xs ih =>
    rw [List.map_cons,D4.product] at hm
    obtain ⟨y,hy,hm⟩ := List.mem_flatMap.mp hm
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hm
    obtain ⟨he,hp⟩ := ih hl (fun a ha => h a (List.mem_cons_of_mem _ ha))
    obtain ⟨hey,hpy⟩ := h x List.mem_cons_self y hy
    refine ⟨by rw [List.map_cons,List.map_cons,he,hey],?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl|hb
    · exact hpy
    · exact hp _ hb

private theorem decorate_data {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    {hs : List (Replay d x.t)} {c : List (Part d x.t)}
    (hc : c ∈ decorate L p x w hs)
    (ho : ∀ a ∈ hs, ∀ s, (skeleton p.R a s).FromFinal a.work) :
    c.map (fun I => I.recd.base.udeg) = hs.map (fun a => a.src.degree p.R) ∧
      ∀ I ∈ c, I.recd.base.FromFinal I.hist.work := by
  obtain ⟨fs,hfs,hw⟩ := List.mem_flatMap.mp hc
  obtain ⟨wired,hwire,he⟩ := List.mem_filterMap.mp hw
  dsimp only at he
  split at he
  · cases he
    let k := fun F : Frame d x.t => F.recd.base.udeg
    let P := fun F : Frame d x.t => F.recd.base.FromFinal F.hist.work
    have h₁ := product_data (fun a : Replay d x.t => a.src.degree p.R) k P hfs (by
      intro a ha F hf
      obtain ⟨s,_,hs⟩ := List.mem_flatMap.mp hf
      obtain ⟨front,_,hf⟩ := List.mem_flatMap.mp hs
      obtain ⟨back,_,rfl⟩ := List.mem_map.mp hf
      exact ⟨rfl,ho a ha s⟩)
    have h₂ := product_data k k P hwire (by
      intro F hf G hg
      obtain ⟨qs,_,rfl⟩ := List.mem_map.mp hg
      exact ⟨rfl,h₁.2 F hf⟩)
    constructor
    · rw [List.map_map]
      exact h₂.1.trans h₁.1
    · intro I hi
      obtain ⟨G,hG,rfl⟩ := List.mem_map.mp hi
      exact h₂.2 _ hG
  · contradiction

private theorem final_data (hd : 2 ≤ d) (L : Plan d) (p : Par) (x : Instc d)
    (w : Word d x.t) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {a : Replay d x.t} {c : List (Part d x.t)}
    (ha : a ∈ finals L p x (permanents x.P w)) (hc : c ∈ split L p x a) :
    (c.map fun I => I.recd.base.udeg).sum = a.src.degree p.R ∧
      ∀ I ∈ c, I.recd.base.FromFinal I.hist.work := by
  classical
  change a ∈ P3.layer L p x w (rounds L p x (permanents x.P w)) at ha
  have hs : a.src ∈ sources d x.t := (P3.layer_reach p x L w ha).1
  unfold split at hc
  split at hc
  · contradiction
  split at hc
  · rename_i he
    rw [List.mem_singleton.mp hc,neutral_degree hs he]
    simp
  obtain ⟨bs,hbs,hm⟩ := List.mem_flatMap.mp hc
  obtain ⟨v,_,hv⟩ := Finset.mem_biUnion.mp (Finset.mem_toList.mp (List.mem_filter.mp hm).1)
  have hi := (P3.layer_valid p x L w hr hg ha).1
  have hp := all_gaps hi.gap hi.lohi
  have ht : ∀ y ∈ a.work, y.hi ≤ x.t := by
    obtain ⟨z,hz,_,he⟩ := (layer_protected p x L w hr hg ha).last
    obtain ⟨l,hl⟩ := List.getLast?_eq_some_iff.mp hz
    have hzo := hi.lohi z (by rw [hl]; simp)
    intro y hy
    rw [hl] at hy hp
    rcases List.mem_append.mp hy with hy|hy
    · have := (List.pairwise_append.mp hp).2.2 y hy z List.mem_cons_self
      omega
    · rw [List.mem_singleton.mp hy,he]
  have hacc := accounts hd p x L w hr hg ha
  have hg' : 1 ≤ L.block.g := by omega
  obtain ⟨hcut,hclosed⟩ := grouped_slices hg' hi ht hacc (ws := []) (xs := a.work)
    (by simp) (by simp) hp hbs
  obtain ⟨hall,hpiece⟩ := piece_degree hg' hs hacc hcut
  obtain ⟨hmap,hfrom⟩ := decorate_data (List.mem_toFinset.mp hv) (by
    intro r hr'
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hr'
    exact from_block (hclosed b hb) (hpiece b hb).2)
  refine ⟨?_,hfrom⟩
  rw [hmap,List.map_map,← hall,List.map_map]
  exact congrArg List.sum (List.map_congr_left fun b hb => (hpiece b hb).1)

end P4

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => plan hd Q ε h
local notation "D₀" => make hd Q ε h p x

/-- Empty-list multiplicity and the full alphabet of parts (CA1V2I_A.lean:552). -/
theorem missing_proof (_ho : OK (L₀).K ε p x) :
    Missing D₀ := by
  classical
  intro w _
  constructor
  · unfold lists
    rw [List.countP_eq_length_filter,List.filter_filter]
    have he : (fun c : List (Part d x.t) => (c.isEmpty && decide ((D₀).compatible w c))) =
        (List.isEmpty : List (Part d x.t) → Bool) := by
      funext c
      cases c with
      | nil => exact congrArg (true && ·) (decide_eq_true (show (D₀).compatible w [] from Or.inl rfl))
      | cons => simp
    rw [he]
    exact congrArg List.length (P4.empty_unique L₀ p x w)
  · intro c hc I hi
    exact mem_biUnion.mpr ⟨w,mem_univ _,List.mem_toFinset.mpr
      (List.mem_flatten.mpr ⟨c,(List.mem_filter.mp hc).1,hi⟩)⟩

/-- Wall slices are checked on the actual path (CA1V2I_Selected.lean:68). -/
theorem walls_proof (_ho : OK (L₀).K ε p x) :
    Walls D₀ := by
  classical
  intro w _ c hc I hi hk
  exact P4.slice L₀ p x w (of_decide_eq_true (List.mem_filter.mp hc).2) hi hk

/-- Provenance and the three original degrees of every split (CA1V2I_A.lean:817). -/
theorem origin_proof (ho : OK (L₀).K ε p x) :
    Provenance D₀ := by
  intro w _ a ha c hc hcw
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  obtain ⟨hs,hfrom⟩ := P4.final_data hd L₀ p x w ho.1 hg ha hc
  exact ⟨hs,fun I hi => ⟨hfrom I hi,fun hk => (P4.slice L₀ p x w hcw hi hk).2.1⟩⟩

end CritFPTAS.CA1V2J
end
