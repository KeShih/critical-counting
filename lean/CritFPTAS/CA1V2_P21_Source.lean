import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P21_Path

/-!
# P21. Separation of the actual D2 source choices

Work at the level of P3 recipes before mapping them to D2 sources.
Projection must preserve the windows as sets, including shared bits
and the saturated site zero. The owner argument adapts P4:146–242
to a Boolean selector constant on each connected piece of the support.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P21.SourceCut
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words D2 P3 P3.Cut
variable {d t g R : ℕ} {r s : Recipe d t}
set_option maxHeartbeats 500000

def mask (f : ℕ → Bool) (r : Recipe d t) : Recipe d t :=
  ⟨r.pin && f 0, fun i => if f i.val then r.arm i else none,
    fun i => if f i.val then r.ends i else (false,false),
    fun i => if f i.val then r.side i else fun _ => (false,none),
    r.cen.filter fun i => f i.val⟩

def merge (f : ℕ → Bool) (r s : Recipe d t) : Recipe d t :=
  ⟨if f 0 then r.pin else s.pin,fun i => if f i.val then r.arm i else s.arm i,
    fun i => if f i.val then r.ends i else s.ends i,
    fun i => if f i.val then r.side i else s.side i,
    (r.cen.filter fun i => f i.val) ∪ (s.cen.filter fun i => !f i.val)⟩

abbrev compl (f : ℕ → Bool) := fun i => !f i

variable {f : ℕ → Bool}

private theorem recipe_eq (h₀ : r.pin = s.pin) (h₁ : ∀ i, r.arm i = s.arm i)
    (h₂ : ∀ i, r.ends i = s.ends i) (h₃ : ∀ i, r.side i = s.side i)
    (h₄ : ∀ i, i ∈ r.cen ↔ i ∈ s.cen) : r = s := by
  cases r; cases s
  simp only [Recipe.mk.injEq]
  exact ⟨h₀,funext h₁,funext h₂,funext h₃,Finset.ext h₄⟩



theorem mask_valid (f : ℕ → Bool) (hv : r.Valid) : (mask f r).Valid := by
  refine ⟨fun i => ?_,fun i j hij hi hj => ?_,fun i => ?_,?_⟩
  · by_cases hi : f i.val
    · simpa [mask,hi] using hv.allowed i
    · simp [mask,hi,selOpts]; split <;> simp
  · simp only [mask] at hi hj ⊢
    split at hi <;> [skip; contradiction]
    split at hj <;> [skip; contradiction]
    rename_i h₁ h₂
    rw [if_pos h₂]
    exact hv.long i j hij hi hj
  · by_cases hi : f i.val
    · simpa [mask,hi] using hv.flags i
    · simp [mask,hi,endOpts]
  · intro i hi
    obtain ⟨hi,hf⟩ := mem_filter.mp hi
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    simpa [mask,hf] using (mem_filter.mp (hv.center hi)).2

theorem mask_merge (f : ℕ → Bool) (r s : Recipe d t) :
    mask f (merge f r s) = mask f r ∧ mask (compl f) (merge f r s) = mask (compl f) s := by
  constructor <;> apply recipe_eq
  all_goals first
    | (intro i; cases h : f i.val <;> simp [merge,mask,compl,h])
    | (cases h : f 0 <;> simp [merge,mask,compl,h])

theorem merge_mask (f : ℕ → Bool) (r : Recipe d t) :
    merge f (mask f r) (mask (compl f) r) = r := by
  apply recipe_eq
  all_goals first
    | (intro i; cases h : f i.val <;> simp [merge,mask,compl,h])
    | (cases h : f 0 <;> simp [merge,mask,compl,h])

private theorem read_ends (e : Ends) (v : Row d) :
    (decide ((branch e v)[0]? = some 1), decide ((branch e v)[1]? = some 1)) = e := by
  rcases e with ⟨a,b⟩
  cases a <;> cases b <;> rfl

theorem mask_src (z : Span) (r : Recipe d t) :
    (mask (D4.inside z) r).src = D4.restrictSource r.src z := by
  unfold D4.restrictSource
  have he (k : Fin t) : (decide ((r.src.branch k)[0]? = some 1),
      decide ((r.src.branch k)[1]? = some 1)) = r.ends k :=
    read_ends _ (r.side k)
  simp_rw [he,Recipe.row_src]
  rfl

theorem restrict_mask {z : Span} (hf : ∀ i ∈ Icc z.1 z.2, f i = true) :
    D4.restrictSource (mask f r).src z = D4.restrictSource r.src z := by
  rw [← mask_src,← mask_src]
  apply congrArg Recipe.src
  apply recipe_eq
  · by_cases hi : D4.inside z 0
    · simp [mask,hi,hf 0 (by simpa [D4.inside] using hi)]
    · simp [mask,hi]
  all_goals
    intro i
    by_cases hi : D4.inside z i.val
    · simp [mask,hi,hf i.val (by simpa [D4.inside] using hi)]
    · simp [mask,hi]

def Coherent (f : ℕ → Bool) (U : Finset ℕ) :=
  ∀ {i j}, i ≤ j → Icc i j ⊆ U → f i = f j

theorem Coherent.neg {U : Finset ℕ} (hf : Coherent f U) : Coherent (compl f) U :=
  fun h h' => congrArg Bool.not (hf h h')

def Confined (R : ℕ) (f : ℕ → Bool) (r : Recipe d t) :=
  ∀ i ∈ support R r.src, f i = true

theorem mask_self (hv : r.Valid) (hf : Confined R f r) : mask f r = r := by
  have idle (i : Fin t) (hi : f i.val ≠ true) :
      r.arm i = none ∧ r.ends i = (false,false) ∧
      r.side i = (fun _ => (false,none)) ∧ i ∉ r.cen := by
    have h : ¬ Used r.src i := fun hu => hi (hf _ (used_mem hv.mem i hu))
    have ha : r.arm i = none := by by_contra hn; exact h (Or.inl hn)
    refine ⟨ha,by simpa [ha,endOpts] using hv.flags i,?_,
      fun hc => h (centered_used hv.mem i hc)⟩
    have hl : ¬(D2.labels (r.side i)).Nonempty :=
      fun he => h (Or.inr (by rw [Recipe.row_src]; exact he))
    funext j
    have hj : j ∉ D2.labels (r.side i) := fun hm => hl ⟨j,hm⟩
    simp only [D2.labels,selected] at hj
    rcases he : r.side i j with ⟨a,_ | b⟩ <;> cases a <;> simp [he] at hj ⊢
  apply recipe_eq
  · by_cases h : r.pin
    · have hp : 0 ∈ support R r.src := mem_union_left _ (mem_union_left _
        (mem_union_left _ (by simp [Recipe.src,source,D2.optional,h])))
      simp [mask,hf _ hp]
    · simp [mask,h]
  · intro i; by_cases hi : f i.val
    · simp [mask,hi]
    · simp [mask,hi,(idle i hi).1]
  · intro i; by_cases hi : f i.val
    · simp [mask,hi]
    · simp [mask,hi,(idle i hi).2.1]
  · intro i; by_cases hi : f i.val
    · simp [mask,hi]
    · simp [mask,hi,(idle i hi).2.2.1]
  · intro i; by_cases hi : f i.val
    · simp [mask,hi]
    · simp [mask,hi,(idle i hi).2.2.2]



/-- A site or bit is charged to a departure or to the initial pin. -/
abbrev Owner (t : ℕ) := Option (Fin t)

def pos : Owner t → ℕ
  | none => 0
  | some k => k.val

def needs (r : Recipe d t) : Owner t → Finset ℕ
  | none => D2.optional r.pin 0
  | some k => armNeed k.val (r.ends k) (r.arm k) ∪ sideNeed k.val (r.side k)

def sites (r : Recipe d t) : Owner t → Finset ℕ
  | none => D2.optional r.pin 0
  | some k => armSites k.val (r.arm k) ∪
      if (D2.labels (r.side k)).Nonempty then {k.val} else ∅

theorem needs_iff (j : ℕ) : j ∈ r.src.need ↔ ∃ i, j ∈ needs r i := by
  simp only [Recipe.src,source,requested,mem_union,mem_biUnion,mem_univ,true_and,
    Option.exists,needs]
  grind

theorem raw_iff (q : ℕ) :
    q ∈ raw R r.src ↔ ∃ i j, j ∈ needs r i ∧ q ∈ Ico j (j+R) := by
  simp only [raw,mem_biUnion,needs_iff]
  grind

theorem sites_iff (j : ℕ) :
    j ∈ support R r.src ↔ (∃ i, j ∈ sites r i) ∨ (∃ q ∈ raw R r.src, q - R = j) := by
  simp only [support,mem_union,mem_biUnion,mem_univ,true_and,mem_image,
    Recipe.row_src,Option.exists,sites]
  change (((j ∈ D2.optional r.pin 0 ∨ _) ∨ ∃ k : Fin t, j ∈ armSites k.val (r.arm k)) ∨ _) ↔ _
  grind

theorem needs_mask (f : ℕ → Bool) (i : Owner t) (j : ℕ) :
    j ∈ needs (mask f r) i ↔ j ∈ needs r i ∧ f (pos i) = true := by
  cases i with
  | none => cases h : f 0 <;> simp [needs,pos,mask,h,D2.optional]
  | some i => cases h : f i.val <;> simp [needs,pos,mask,h,armNeed,sideNeed]

theorem sites_mask (f : ℕ → Bool) (i : Owner t) (j : ℕ) :
    j ∈ sites (mask f r) i ↔ j ∈ sites r i ∧ f (pos i) = true := by
  cases i with
  | none => cases h : f 0 <;> simp [sites,pos,mask,h,D2.optional]
  | some i =>
    cases h : f i.val <;> simp [sites,pos,mask,h,armSites,D2.labels,selected]

theorem support_union (f : ℕ → Bool) (r : Recipe d t) :
    support R r.src = support R (mask f r).src ∪ support R (mask (compl f) r).src := by
  ext j
  simp only [mem_union,sites_iff,raw_iff,needs_mask,sites_mask,compl,Bool.not_eq_true']
  grind



private theorem arm_interval {k j : ℕ} {e : Ends} {a : Option ℕ}
    (hv : ∀ r, a = some (r+2) → r < k) (h : j ∈ armNeed k e a) :
    j ≤ k + 1 ∧ Icc j k ⊆ armSites k a := by
  rcases a with _ | (_ | _ | r) <;> simp only [armNeed,D2.optional,armSites] at h ⊢ <;>
    (try split_ifs at h)
  all_goals try have hlt := hv _ rfl
  all_goals simp at h <;> constructor
  all_goals first | omega | (intro i hi; simp only [mem_Icc,mem_singleton] at hi ⊢; omega)

private theorem need_segment (hv : r.Valid) {i : Owner t} {j : ℕ} (hj : j ∈ needs r i) :
    j ≤ pos i + 1 ∧ Icc j (pos i) ⊆ support R r.src := by
  cases i with
  | none =>
    have he : j = 0 := by
      cases h : r.pin <;> simp [needs,D2.optional,h] at hj
      exact hj
    exact ⟨by simp [he],by simpa [pos,he] using
      (show j ∈ support R r.src from (sites_iff _).mpr (Or.inl ⟨none,hj⟩))⟩
  | some k =>
    rcases mem_union.mp hj with ha | hs
    · obtain ⟨h₁,h₂⟩ := arm_interval (fun _ he => long_valid hv.mem k he) ha
      exact ⟨h₁,fun _ hl => Recipe.arm_site (h₂ hl)⟩
    · unfold sideNeed at hs
      split at hs
      · rename_i h
        obtain ⟨l,hl⟩ := h
        obtain rfl := mem_singleton.mp hs
        refine ⟨Nat.le_succ _,?_⟩
        simpa [pos] using (Recipe.side_site (R := R) (r := r) (i := k)
          ⟨l,mem_filter.mpr ⟨mem_univ _,by simp [selected,hl]⟩⟩)
      · contradiction

private theorem raw_position (hv : r.Valid) (hf : Coherent f (support R r.src))
    {i : Owner t} {j q : ℕ} (hj : j ∈ needs r i) (hq : q ∈ Ico j (j+R)) :
    f (q-R) = f (pos i) := by
  obtain ⟨ha,hb⟩ := need_segment (R := R) hv hj
  rw [mem_Ico] at hq
  apply hf (by omega)
  intro k hk
  rw [mem_Icc] at hk
  by_cases h : j ≤ k
  · exact hb (mem_Icc.mpr ⟨h,hk.2⟩)
  exact (sites_iff _).mpr (Or.inr ⟨k+R,(raw_iff _).mpr
    ⟨i,j,hj,mem_Ico.mpr ⟨by omega,by omega⟩⟩,by omega⟩)

theorem raw_mask (hv : r.Valid) (hf : Coherent f (support R r.src)) :
    raw R (mask f r).src = (raw R r.src).filter fun q => f (q-R) := by
  ext q
  simp only [mem_filter,raw_iff,needs_mask]
  constructor
  · rintro ⟨i,j,⟨hj,he⟩,hq⟩
    exact ⟨⟨i,j,hj,hq⟩,(raw_position hv hf hj hq).trans he⟩
  · rintro ⟨⟨i,j,hj,hq⟩,he⟩
    exact ⟨i,j,⟨hj,(raw_position hv hf hj hq).symm.trans he⟩,hq⟩



private theorem site_position (hf : Coherent f (support R r.src))
    {i : Owner t} {j : ℕ} (hj : j ∈ sites r i) : f j = f (pos i) := by
  cases i with
  | none =>
    cases h : r.pin <;> simp [sites,D2.optional,h] at hj
    rw [hj]; rfl
  | some k =>
    rcases mem_union.mp hj with ha | hs
    · change f j = f k.val
      rcases h : r.arm k with _ | (_ | _ | a) <;> simp [h,armSites] at ha
      · rw [ha]
      · rw [ha]
      apply hf ha.2
      intro n hn
      apply Recipe.arm_site (i := k)
      rw [h,armSites]
      exact mem_Icc.mpr ⟨ha.1.trans (mem_Icc.mp hn).1,(mem_Icc.mp hn).2⟩
    · split at hs
      · rw [mem_singleton.mp hs]; rfl
      · contradiction

theorem support_mask (hv : r.Valid) (hf : Coherent f (support R r.src)) :
    support R (mask f r).src = (support R r.src).filter fun i => f i := by
  ext j
  simp only [sites_iff,raw_mask hv hf,mem_filter,sites_mask]
  constructor
  · rintro (⟨i,hj,he⟩ | ⟨q,⟨hq,he⟩,rfl⟩)
    · exact ⟨Or.inl ⟨i,hj⟩,(site_position hf hj).trans he⟩
    · exact ⟨Or.inr ⟨q,hq,rfl⟩,he⟩
  · rintro ⟨⟨i,hj⟩ | ⟨q,hq,rfl⟩,he⟩
    · exact Or.inl ⟨i,hj,(site_position hf hj).symm.trans he⟩
    · exact Or.inr ⟨q,⟨hq,he⟩,rfl⟩

theorem mask_confined (hv : r.Valid) (hf : Coherent f (support R r.src)) :
    Confined R f (mask f r) := by
  unfold Confined
  rw [support_mask hv hf]
  exact fun _ h => (mem_filter.mp h).2

theorem support_merge (hr : r.Valid) (hs : s.Valid) (hr' : Confined R f r)
    (hs' : Confined R (compl f) s) :
    support R (merge f r s).src = support R r.src ∪ support R s.src := by
  rw [support_union f (merge f r s),(mask_merge f r s).1,(mask_merge f r s).2,
    mask_self hr hr',mask_self hs hs']



private theorem long_separate (h : Confined R f r) (j i : Fin t) (hij : i < j)
    (hj : isLong (r.arm j) = true) (hi : f i.val ≠ true) :
    i.val + 2 < (r.arm j).getD 0 := by
  rcases he : r.arm j with _ | (_ | _ | a) <;> simp [isLong,he] at hj ⊢
  by_contra! hn
  apply hi (h _ _)
  apply Recipe.arm_site (i := j)
  rw [he,armSites]
  exact mem_Icc.mpr ⟨by omega,(show i.val < j.val from hij).le⟩

theorem merge_valid (hr : r.Valid) (hs : s.Valid) (hr' : Confined R f r)
    (hs' : Confined R (compl f) s) : (merge f r s).Valid := by
  refine ⟨fun i => ?_,fun i j hij hi hj => ?_,fun i => ?_,?_⟩
  · by_cases h : f i.val
    · simpa [merge,h] using hr.allowed i
    · simpa [merge,h] using hs.allowed i
  · by_cases fi : f i.val <;> by_cases fj : f j.val <;>
      simp only [merge,fi,fj,if_pos] at hi hj ⊢
    · exact hr.long i j hij hi hj
    · exact long_separate hs' j i hij hj (by simp [compl,fi])
    · exact long_separate hr' j i hij hj fi
    · exact hs.long i j hij hi hj
  · by_cases h : f i.val
    · simpa [merge,h] using hr.flags i
    · simpa [merge,h] using hs.flags i
  · intro i hi
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    simp only [merge,mem_union,mem_filter,Bool.not_eq_true'] at hi
    rcases hi with ⟨hi,hf⟩ | ⟨hi,hf⟩
    · simpa [merge,hf] using (mem_filter.mp (hr.center hi)).2
    · simpa [merge,hf] using (mem_filter.mp (hs.center hi)).2

abbrev Within (d t R : ℕ) (U : Finset ℕ) :=
  {r : Recipe d t // r.Valid ∧ support R r.src ⊆ U}

/-- When the two regions are separated, projection and merging are inverse
on actual recipe occurrences. No disjointness assumption on the requested
windows of different departures within a region is needed. -/
def separate (d t R : ℕ) (U : Finset ℕ) (f : ℕ → Bool) (hf : Coherent f U) :
    Within d t R U ≃ Within d t R (U.filter fun i => f i) ×
                       Within d t R (U.filter fun i => compl f i) where
  toFun r :=
    let hc : Coherent f (support R r.val.src) := fun h h' => hf h (Subset.trans h' r.property.2)
    (⟨mask f r.val,mask_valid _ r.property.1,by
        rw [support_mask r.property.1 hc]; exact filter_subset_filter _ r.property.2⟩,
     ⟨mask (compl f) r.val,mask_valid _ r.property.1,by
        rw [support_mask r.property.1 hc.neg]; exact filter_subset_filter _ r.property.2⟩)
  invFun v :=
    let hr : Confined R f v.1.val := fun _ hi => (mem_filter.mp (v.1.property.2 hi)).2
    let hs : Confined R (compl f) v.2.val := fun _ hi => (mem_filter.mp (v.2.property.2 hi)).2
    ⟨merge f v.1.val v.2.val,merge_valid v.1.property.1 v.2.property.1 hr hs,by
      rw [support_merge v.1.property.1 v.2.property.1 hr hs]
      exact union_subset (Subset.trans v.1.property.2 (filter_subset _ _))
        (Subset.trans v.2.property.2 (filter_subset _ _))⟩
  left_inv r := Subtype.ext (merge_mask _ _)
  right_inv v := by
    have hr : Confined R f v.1.val := fun _ hi => (mem_filter.mp (v.1.property.2 hi)).2
    have hs : Confined R (compl f) v.2.val := fun _ hi => (mem_filter.mp (v.2.property.2 hi)).2
    exact Prod.ext (Subtype.ext ((mask_merge f _ _).1.trans (mask_self v.1.property.1 hr)))
      (Subtype.ext ((mask_merge f _ _).2.trans (mask_self v.2.property.1 hs)))



section Words
variable {z : Span}

theorem mask_degree (hv : r.Valid) (hf : Coherent f (support R r.src))
    (hz : ∀ i ∈ Icc z.1 z.2, f i = true) :
    degreeAt R (mask f r).src z = degreeAt R r.src z := by
  have hb : ((raw R r.src).filter fun q => f (q-R)).filter (fun q => q - R ∈ Icc z.1 z.2) =
      (raw R r.src).filter (fun q => q - R ∈ Icc z.1 z.2) := by
    ext q
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hz _ h.2⟩,h.2⟩⟩
  unfold degreeAt
  simp only [raw_mask hv hf,hb,Recipe.row_src,Prod.mk.injEq,true_and]
  constructor <;> apply sum_congr rfl <;>
    intro k hk <;> simp [mask,hz k.val (mem_filter.mp hk).2]

theorem mask_word (hv : r.Valid) (hf : Coherent f (support R r.src)) (ho : z.1 ≤ z.2)
    (hz : ∀ i ∈ Icc z.1 z.2, f i = true) :
    freeWord R (mask f r).src z = freeWord R r.src z := by
  have hl : lastState (mask f r).src z.2 = lastState r.src z.2 := by
    unfold lastState
    split
    · rename_i h
      have he : row (mask f r).src ⟨z.2,h⟩ = row r.src ⟨z.2,h⟩ := by
        rw [Recipe.row_src,Recipe.row_src]
        simp [mask,hz _ (mem_Icc.mpr ⟨ho,le_rfl⟩)]
      simp [he]
    · rfl
  have hc : (∃ k ∈ (mask f r).src.centered, k.val ∈ Icc z.1 z.2) ↔
      ∃ k ∈ r.src.centered, k.val ∈ Icc z.1 z.2 := by
    change (∃ k ∈ r.cen.filter (fun k => f k.val), k.val ∈ Icc z.1 z.2) ↔ _
    simp only [mem_filter]
    exact ⟨fun ⟨k,ha,hb⟩ => ⟨k,ha.1,hb⟩,fun ⟨k,ha,hb⟩ => ⟨k,⟨ha,hz _ hb⟩,hb⟩⟩
  simp only [freeWord,mask_degree hv hf hz,hl,hc]

end Words



section Split
variable {U V : Finset ℕ} {a b : ℕ}

private theorem lift_span {z : Span} (hg : 1 ≤ g) (hu : ∀ i ∈ U, i ≤ t)
    (hv : ∀ i ∈ V, i ≤ t) (hz : z ∈ spans g t U) (hn : ∀ i ∈ V, ¬ InEnl g z i) :
    z ∈ spans g t (U ∪ V) := by
  refine ((free_iff hg hu hv).mpr ⟨hz,?_⟩).1
  unfold witOf
  split
  · rename_i h
    obtain ⟨i,hi⟩ := h
    exact (hn _ (mem_filter.mp hi).1 (mem_filter.mp hi).2).elim
  · simp

theorem spans_union (hg : 1 ≤ g) (hab : a + g < b)
    (hu : ∀ i ∈ U, i ≤ a ∧ i ≤ t) (hv : ∀ i ∈ V, b ≤ i ∧ i ≤ t) :
    spans g t (U ∪ V) = spans g t U ++ spans g t V := by
  have hu' : ∀ i ∈ U, i ≤ t := fun _ h => (hu _ h).2
  have hv' : ∀ i ∈ V, i ≤ t := fun _ h => (hv _ h).2
  have h₁ (z) (hz : z ∈ spans g t U) : z ∈ spans g t (U ∪ V) := by
    refine lift_span hg hu' hv' hz fun i hi e => ?_
    have h := (hu _ ((mem_spans.mp hz).ends hu').2).1
    have h' := (hv _ hi).1
    have := e.2
    omega
  have h₂ (z) (hz : z ∈ spans g t V) : z ∈ spans g t (U ∪ V) := by
    rw [union_comm]
    refine lift_span hg hv' hu' hz fun i hi e => ?_
    have h := (hv _ ((mem_spans.mp hz).ends hv').1).1
    have h' := (hu _ hi).1
    have := e.1
    omega
  have sorted (U) : (spans g t U).Pairwise (fun z y => z.1 < y.1) := by
    unfold spans
    rw [List.pairwise_map]
    exact (runStarts _).sortedLT_sort.pairwise
  have ha : (spans g t U ++ spans g t V).Pairwise (fun z y => z.1 < y.1) := by
    refine List.pairwise_append.mpr ⟨sorted _,sorted _,fun z hz y hy => ?_⟩
    have h := (hu _ ((mem_spans.mp hz).ends hu').1).1
    have h' := (hv _ ((mem_spans.mp hy).ends hv').1).1
    omega
  have hnd : (spans g t U ++ spans g t V).Nodup :=
    ha.imp fun {_ _} h he => (ne_of_lt h) (congrArg Prod.fst he)
  have hp : (spans g t (U ∪ V)).Perm (spans g t U ++ spans g t V) := by
    apply (List.perm_ext_iff_of_nodup (nodup_spans ..) hnd).mpr
    intro z
    rw [List.mem_append]
    refine ⟨fun hz => ?_,fun h => h.elim (h₁ _) (h₂ _)⟩
    have hs := mem_spans.mp hz
    have h := (hs.ends (fun i hi => (mem_union.mp hi).elim (hu' _) (hv' _))).1
    have ht := mem_Icc.mpr ⟨le_rfl,hs.ord⟩
    rcases mem_union.mp h with h | h
    · obtain ⟨z',hz',hi⟩ := containing_span h (hu' _ h) g
      exact Or.inl ((hs.unique (mem_spans.mp (h₁ _ hz')) ht hi).symm ▸ hz')
    · obtain ⟨z',hz',hi⟩ := containing_span h (hv' _ h) g
      exact Or.inr ((hs.unique (mem_spans.mp (h₂ _ hz')) ht hi).symm ▸ hz')
  exact hp.eq_of_pairwise (le := fun x y => x.1 < y.1)
    (fun _ _ _ _ h₁ h₂ => (Nat.lt_asymm h₁ h₂).elim) (sorted _) ha

theorem spans_one (g : ℕ) (hi : a ≤ t) : spans g t {a} = [(a,a)] := by
  have hz : ∀ z ∈ spans g t {a}, z = (a,a) := by
    intro z h
    obtain ⟨hl,hr⟩ := (mem_spans.mp h).ends (by simpa using hi)
    exact Prod.ext (mem_singleton.mp hl) (mem_singleton.mp hr)
  obtain ⟨z,hm,_⟩ := containing_span (mem_singleton_self a) hi g
  have hnd := nodup_spans g t {a}
  generalize spans g t {a} = zs at *
  cases zs with
  | nil => contradiction
  | cons x xs =>
    have hx := hz x List.mem_cons_self
    cases xs with
    | nil => rw [hx]
    | cons y ys =>
      have hy := hz y (by simp)
      simp [hx,hy] at hnd

end Split



section Zone

variable {a b c e : ℕ} {P : Finset ℕ}

structure Zone (g t a b c e : ℕ) : Prop where
  positive : 1 ≤ g
  west : a + g < b
  middle : b ≤ c
  east : c + g < e
  bound : e ≤ t

def area (t a b c e : ℕ) := Icc 0 a ∪ Icc b c ∪ Icc e t

theorem in_area {i : ℕ} :
    i ∈ area t a b c e ↔ i ≤ a ∨ b ≤ i ∧ i ≤ c ∨ e ≤ i ∧ i ≤ t := by
  simp [area]

variable (Z : Zone g t a b c e)
include Z

theorem Zone.coherent : Coherent (D4.inside (b,c)) (area t a b c e) := by
  intro i j hij hsub
  have hi := in_area.mp (hsub (mem_Icc.mpr ⟨le_rfl,hij⟩))
  have hj := in_area.mp (hsub (mem_Icc.mpr ⟨hij,le_rfl⟩))
  obtain ⟨hg,hab,hbc,hce,het⟩ := Z
  have ha : i ≤ a → j ≤ a := by
    intro h
    by_contra! hn
    have := in_area.mp (hsub (show a+1 ∈ Icc i j from mem_Icc.mpr ⟨by omega,by omega⟩))
    omega
  have hc : i ≤ c → j ≤ c := by
    intro h
    by_contra! hn
    have := in_area.mp (hsub (show c+1 ∈ Icc i j from mem_Icc.mpr ⟨by omega,by omega⟩))
    omega
  simp only [D4.inside,decide_eq_decide]
  omega

theorem Zone.endpoints (hp : ∀ i ∈ P, i ≤ a ∨ e ≤ i ∧ i ≤ t) :
    ∀ i ∈ blockers t P, i ≤ a ∨ e ≤ i ∧ i ≤ t := by
  intro i hi
  simp only [blockers,mem_insert] at hi
  rcases hi with rfl | rfl | hi
  · exact Or.inl (Nat.zero_le _)
  · exact Or.inr ⟨Z.bound,le_rfl⟩
  · exact hp i hi

omit Z in
private theorem item_bounds (R : ℕ) (r : Recipe d t) (P : Finset ℕ) (z : Span) :
    (item R r.src P z).lo = z.1 ∧ (item R r.src P z).hi = z.2 := by
  unfold item
  split <;> exact ⟨rfl,rfl⟩

omit Z in
private theorem span_items (g R : ℕ) (r : Recipe d t) (P U : Finset ℕ)
    {a b : ℕ} (hu : ∀ i ∈ U, a ≤ i ∧ i ≤ b) (ht : b ≤ t) :
    ∀ x ∈ (spans g t U).map (item R r.src P), Path.Right a b x := by
  intro x hx
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
  obtain ⟨h₁,h₂⟩ := (mem_spans.mp hz).ends fun i hi => (hu _ hi).2.trans ht
  rw [Path.Right,(item_bounds R r P z).1,(item_bounds R r P z).2]
  exact ⟨(hu _ h₁).1,(hu _ h₂).2⟩



omit Z in
private theorem map_mask (hv : r.Valid) (hf : Coherent f (support R r.src))
    {U : Finset ℕ} {a b : ℕ} (hu : ∀ i ∈ U, a ≤ i ∧ i ≤ b) (ht : b ≤ t)
    (hz : ∀ i ∈ Icc a b, f i = true)
    {Q : Finset ℕ} (he : ∀ i ∈ Icc a b, i ∈ Q ↔ i ∈ P) :
    (spans g t U).map (item R (mask f r).src Q) = (spans g t U).map (item R r.src P) := by
  apply List.map_congr_left
  intro z h
  have h' := mem_spans.mp h
  obtain ⟨h₁,h₂⟩ := h'.ends fun i hi => (hu _ hi).2.trans ht
  have hsub : Icc z.1 z.2 ⊆ Icc a b := Icc_subset_Icc (hu _ h₁).1 (hu _ h₂).2
  have hd : Disjoint Q (Icc z.1 z.2) ↔ Disjoint P (Icc z.1 z.2) := by
    rw [disjoint_left,disjoint_left]
    exact ⟨fun hh i hi hi' => hh ((he i (hsub hi')).mpr hi) hi',
      fun hh i hi hi' => hh ((he i (hsub hi')).mp hi) hi'⟩
  simp only [item,hd,mask_word hv hf h'.ord (fun i hi => hz i (hsub hi))]

/-- Simultaneous factorization of the original, stripped and isolated
initial work lists, with the real external permanent set in the first
two. The fresh sentinels in the last line are at 0 and t. -/
theorem Zone.work (hv : r.Valid) (hu : support R r.src ⊆ area t a b c e)
    (hp : ∀ i ∈ P, i ≤ a ∨ e ≤ i ∧ i ≤ t) :
    ∃ l m v : List (Item d), l ≠ [] ∧ v ≠ [] ∧
      (∀ x ∈ l, Path.Left a x) ∧ (∀ x ∈ m, Path.Right b c x) ∧
      (∀ x ∈ v, Path.Right e t x) ∧
      (seed g R P r).work = l ++ (m ++ v) ∧
      (seed g R P (mask (compl (D4.inside (b,c))) r)).work = l ++ v ∧
      (seed g R ∅ (mask (D4.inside (b,c)) r)).work =
        Path.guardAt 0 ++ m ++ Path.guardAt t := by
  have hP := Z.endpoints hp
  let f := D4.inside (b,c)
  have hf : Coherent f (support R r.src) := fun h h' => Z.coherent h (Subset.trans h' hu)
  let U := support R r.src
  let W := blockers t P
  let A := (U ∪ W).filter fun i => i ≤ a
  let B := U.filter fun i => f i
  let C := (U ∪ W).filter fun i => e ≤ i
  have hg := Z.positive
  have hab := Z.west
  have hbc := Z.middle
  have hce := Z.east
  have het := Z.bound
  have ht : a ≤ t := by omega
  have hA (i) (hi : i ∈ A) : 0 ≤ i ∧ i ≤ a := ⟨Nat.zero_le _,(mem_filter.mp hi).2⟩
  have hB (i) (hi : i ∈ B) : b ≤ i ∧ i ≤ c := of_decide_eq_true (mem_filter.mp hi).2
  have hC (i) (hi : i ∈ C) : e ≤ i ∧ i ≤ t := by
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    refine ⟨he,?_⟩
    rcases mem_union.mp hi with hi|hi
    · exact support_bound hv.mem _ hi
    · have := hP _ hi
      omega
  have h₁ : U ∪ W = A ∪ (B ∪ C) := by
    ext i
    have h := fun hi : i ∈ U => in_area.mp (hu hi)
    have h' : i ∈ W → _ := hP i
    simp only [A,B,C,f,D4.inside,mem_union,mem_filter,decide_eq_true_eq]
    grind
  have h₂ : (U.filter fun i => compl f i) ∪ W = A ∪ C := by
    ext i
    have h := fun hi : i ∈ U => in_area.mp (hu hi)
    have h' : i ∈ W → _ := hP i
    simp only [A,C,f,compl,D4.inside,mem_union,mem_filter,Bool.not_eq_true',
      decide_eq_false_iff_not]
    grind
  have h₃ : B ∪ blockers t ∅ = {0} ∪ (B ∪ {t}) := by
    ext i
    simp [blockers]
    tauto
  have z₀ : 0 ∈ A := by simp [A,W,blockers]
  have zt : t ∈ C := by simp [C,W,blockers,het]
  obtain ⟨u,hu',_⟩ := containing_span z₀ (Nat.zero_le t) g
  obtain ⟨v,hv',_⟩ := containing_span zt (le_refl t) g
  let F := item R r.src W
  refine ⟨(spans g t A).map F,(spans g t B).map F,(spans g t C).map F,
    List.ne_nil_of_mem (List.mem_map_of_mem (f := F) hu'),
    List.ne_nil_of_mem (List.mem_map_of_mem (f := F) hv'),
    fun _ hi => (span_items g R r W A hA ht _ hi).2,
    span_items g R r W B hB (by omega),span_items g R r W C hC le_rfl,?_,?_,?_⟩
  · change (spans g t (U ∪ W)).map F = _
    rw [h₁,spans_union hg hab (fun i h => ⟨(hA _ h).2,by have := hA i h; omega⟩)
      (fun i h => (mem_union.mp h).elim (fun h => by have := hB i h; omega)
        (fun h => by have := hC i h; omega)),
      spans_union hg hce (fun i h => ⟨(hB _ h).2,by have := hB i h; omega⟩) hC,
      List.map_append,List.map_append]
  · change (spans g t (support R (mask (compl f) r).src ∪ W)).map _ = _
    rw [support_mask hv hf.neg,h₂,spans_union hg (by omega : a+g < e)
      (fun i h => ⟨(hA _ h).2,by have := hA i h; omega⟩) hC,List.map_append]
    exact congrArg₂ List.append
      (map_mask hv hf.neg hA ht (by simp [compl,f,D4.inside]; intros; omega) (fun _ _ => Iff.rfl))
      (map_mask hv hf.neg hC le_rfl (by simp [compl,f,D4.inside]; intros; omega)
        (fun _ _ => Iff.rfl))
  · let Q := blockers t ∅
    have hQ : ∀ i ∈ Icc b c, i ∈ Q ↔ i ∈ W := by
      intro i hi
      have h' : i ∈ W → _ := hP i
      rw [mem_Icc] at hi
      simp only [Q,blockers,mem_insert,notMem_empty,or_false]
      grind
    change (spans g t (support R (mask f r).src ∪ Q)).map (item R (mask f r).src Q) = _
    rw [support_mask hv hf,h₃,spans_union hg (by omega : 0+g < b) (by simp)
      (fun i h => (mem_union.mp h).elim (fun h => by have := hB i h; omega)
        (fun h => by rw [mem_singleton.mp h]; omega)),
      spans_union hg (by omega : c+g < t) (fun i h => by have := hB i h; omega)
        (by simp),spans_one g (Nat.zero_le _),spans_one g le_rfl,
      List.map_append,List.map_append,
      map_mask hv hf hB (by omega) (by simp [f,D4.inside]) hQ]
    have hz (i : ℕ) (hi : i ∈ Q) : item R (mask f r).src Q (i,i) = .ob i i [] := by
      simp [item,hi]
    simp only [List.map_singleton,hz 0 (by simp [Q,blockers]),hz t (by simp [Q,blockers]),
      List.append_assoc]
    rfl

end Zone



section Occurrences

open CritFPTAS.CA1V2J.P21.Path
variable (L : Plan d) (p : Par) (x : Instc d) (P : Finset ℕ)
  (s : Recipe d x.t) (ys : List (Item d))

/-- The occurrences of a fixed recipe and terminal list in the actual
enumeration. The index is retained even if all histories are projected. -/
abbrev At := {i : Path.Index d x.t // i ∈ indices L p x P ∧
  i.1 = s ∧ (replayAt L p x P i).work = ys}

theorem at_iff (i : Path.Index d x.t) :
    (i ∈ indices L p x P ∧ i.1 = s ∧ (replayAt L p x P i).work = ys) ↔
      i.1 = s ∧ s.Valid ∧ Route L.block.g (start L p x P s.src).work i.2 ys ∧
        unfinishedAny ys = false := by
  rw [mem_indices]
  rcases i with ⟨u,q⟩
  constructor
  · rintro ⟨⟨hu,z,hz,hd⟩,rfl,he⟩
    rw [← he]
    unfold replayAt
    rw [hz.work P]
    exact ⟨rfl,hu,hz,hd⟩
  · rintro ⟨rfl,hu,hz,hd⟩
    exact ⟨⟨hu,_,hz,hd⟩,rfl,hz.work P⟩

def atEquiv {xs : List (Item d)} (hv : s.Valid) (hi : (start L p x P s.src).work = xs)
    (hu : unfinishedAny ys = false) :
    At L p x P s ys ≃ Paths L.block.g xs ys where
  toFun i := ⟨i.val.2,hi ▸ ((at_iff L p x P s ys _).mp i.property).2.2.1⟩
  invFun q := ⟨(s,q.val),(at_iff L p x P s ys _).mpr ⟨rfl,hv,hi.symm ▸ q.property,hu⟩⟩
  left_inv i := Subtype.ext (Prod.ext i.property.2.1.symm rfl)
  right_inv _ := rfl

def code (i : Path.Index d t) := i.2.map stamp

variable {L p x P} {a b c e : ℕ} {l m v : List (Item d)}

private theorem done_iff (ys : List (Item d)) :
    unfinishedAny ys = false ↔ ∀ i ∈ ys, i.isUnf = false := by
  simp [unfinishedAny]

/-- The equivalence is on the recipe and branch positions in D3.finals
and uses the permanent sets of D8 and D9 respectively. -/
theorem factor_at (hd : 2 ≤ d) (hg : 2 ≤ L.block.g) (hR : 1 ≤ p.R)
    (Z : Zone L.block.g x.t a b c e)
    (hp : ∀ i ∈ P, i ≤ a ∨ e ≤ i ∧ i ≤ x.t)
    (hv : s.Valid) (hu : support p.R s.src ⊆ area x.t a b c e)
    (hl : ∀ i ∈ l, Left a i) (hm : ∀ i ∈ m, Right b c i)
    (he : ∀ i ∈ v, Right e x.t i) (hne : v ≠ [])
    (hdone : unfinishedAny (l ++ (m ++ v)) = false) :
    ∃ E : At L p x P s (l ++ (m ++ v)) ≃
        At L p x P (mask (compl (D4.inside (b,c))) s) (l ++ v) ×
        At L p x ∅ (mask (D4.inside (b,c)) s) (guardAt 0 ++ m ++ guardAt x.t),
      ∀ i, (code i.val).filter (internal b c) = code (E i).2.val ∧
        (code i.val).filter (fun z => !(internal b c z)) = code (E i).1.val := by
  obtain ⟨l₀,m₀,v₀,hl₀,hv₀,hl',hm',he',hfull,hstrip,hiso⟩ := Z.work hv hu hp
  have hbound : ∀ i ∈ blockers x.t P, i ≤ x.t := by
    have hab := Z.west
    have hbc := Z.middle
    have hce := Z.east
    have het := Z.bound
    intro i hi
    have := Z.endpoints hp _ hi
    omega
  have hinit : InitOK L.block.g (x.t+1) (l₀ ++ (m₀ ++ v₀)) := by
    rw [← hfull]
    exact initial_ok hv.mem hR Z.positive hbound (by simp) (by simp)
  have hu' := (done_iff _).mp hdone
  obtain ⟨E,hE⟩ := extract_init hd hg hinit hl₀ hv₀ hne Z.west Z.middle Z.east Z.bound
    hl' he' hl he hm' hm (fun i hi => hu' i (List.mem_append_right _ hi))
  have hs : unfinishedAny (l ++ v) = false := by
    simp [unfinishedAny] at hdone ⊢
    exact ⟨hdone.1,hdone.2.2⟩
  have hi : unfinishedAny (guardAt 0 ++ m ++ guardAt x.t) = false := by
    simp [unfinishedAny] at hdone
    simp [unfinishedAny,guardAt,Item.isUnf]
    exact hdone.2.1
  exact ⟨((atEquiv L p x P s _ hv hfull hdone).trans E).trans (Equiv.prodCongr
    (atEquiv L p x P _ _ (mask_valid _ hv) hstrip hs).symm
    (atEquiv L p x ∅ _ _ (mask_valid _ hv) hiso hi).symm),
    fun i => hE (atEquiv L p x P s _ hv hfull hdone i)⟩

end Occurrences



section Backward

open CritFPTAS.CA1V2J.P21.Path
variable {L : Plan d} {p : Par} {x : Instc d} {P : Finset ℕ}
  {s : Recipe d x.t} {ys : List (Item d)}

theorem support_final (hd : 2 ≤ d) (hg : 2 ≤ L.block.g) (hR : 1 ≤ p.R)
    (hp : ∀ i ∈ P, i ≤ x.t) (q : At L p x P s ys) :
    ∀ i ∈ support p.R s.src, ∃ y ∈ ys, i ∈ Icc y.lo y.hi := by
  obtain ⟨_,hv,hr,_⟩ := (at_iff _ _ _ _ _ _ _).mp q.property
  have hbound : ∀ i ∈ blockers x.t P, i ≤ x.t := by
    intro i hi
    simp only [blockers,mem_insert] at hi
    rcases hi with rfl | rfl | hi
    · exact Nat.zero_le _
    · exact le_rfl
    · exact hp _ hi
  have hs : Sound L.block.g (start L p x P s.src).work :=
    ⟨hg,x.t+1,_,initial_ok hv.mem hR (by omega) hbound (by simp)
      (by simp),.refl⟩
  let covered := fun z : Item d => ∃ y ∈ ys, y.lo ≤ z.lo ∧ z.hi ≤ y.hi
  have hher : Hereditary covered := by
    rintro i j ⟨z,hz,hl,hh⟩ h₁ h₂
    exact ⟨z,hz,hl.trans h₁,h₂.trans hh⟩
  have hx := (Route.backward hd hher hr hs (fun y hy => ⟨y,hy,le_rfl,le_rfl⟩)).1
  intro i hi
  obtain ⟨z,hz,h⟩ := containing_span (mem_union_left (blockers x.t P) hi)
    (support_bound hv.mem _ hi) L.block.g
  obtain ⟨y,hy,h₁,h₂⟩ := hx (item p.R s.src (blockers x.t P) z) (List.mem_map_of_mem hz)
  rw [(item_bounds _ _ _ _).1] at h₁
  rw [(item_bounds _ _ _ _).2] at h₂
  exact ⟨y,hy,Icc_subset_Icc h₁ h₂ h⟩

end Backward



section Enumeration

open CritFPTAS.CA1V2J.P21.Path
variable (L : Plan d) (p : Par) (x : Instc d) (P : Finset ℕ)
  (U : Finset ℕ) (ys : List (Item d))

abbrev Positions := {i : Path.Index d x.t // i ∈ indices L p x P ∧
  (replayAt L p x P i).work = ys ∧ support p.R i.1.src ⊆ U}

def byRecipe :
    Positions L p x P U ys ≃ Σ s : Within d x.t p.R U, At L p x P s.val ys where
  toFun i :=
    ⟨⟨i.val.1,((mem_indices _ _ _ _).mp i.property.1).1,i.property.2.2⟩,
      ⟨i.val,i.property.1,rfl,i.property.2.1⟩⟩
  invFun j := ⟨j.2.val,j.2.property.1,j.2.property.2.2,j.2.property.2.1.symm ▸ j.1.property.2⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨s,h⟩,⟨i,hi,he,hy⟩⟩
    change i.1 = s at he
    subst s
    rfl

private def distribute {α β : Type} (A : α → Type) (B : β → Type) :
    (Σ z : α × β, A z.1 × B z.2) ≃ (Σ i, A i) × (Σ j, B j) where
  toFun z := (⟨z.1.1,z.2.1⟩,⟨z.1.2,z.2.2⟩)
  invFun z := ⟨(z.1.1,z.2.1),z.1.2,z.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {L p x P} {a b c e : ℕ} {l m v : List (Item d)}

abbrev outside (t a b c e : ℕ) :=
  (area t a b c e).filter fun i => compl (D4.inside (b,c)) i
abbrev inside (t a b c e : ℕ) :=
  (area t a b c e).filter fun i => D4.inside (b,c) i

/-- An occurrence equivalence for *all* D3 recipes and branch indices at
the given terminal work lists. The equations identify the source and the
internal operations of each projection. -/
theorem factor_positions (hd : 2 ≤ d) (hg : 2 ≤ L.block.g) (hR : 1 ≤ p.R)
    (Z : Zone L.block.g x.t a b c e)
    (hp : ∀ i ∈ P, i ≤ a ∨ e ≤ i ∧ i ≤ x.t)
    (hl : ∀ i ∈ l, Left a i) (hm : ∀ i ∈ m, Right b c i)
    (he : ∀ i ∈ v, Right e x.t i) (hne : v ≠ [])
    (hdone : unfinishedAny (l ++ (m ++ v)) = false) :
    ∃ E : Positions L p x P (area x.t a b c e) (l ++ (m ++ v)) ≃
        Positions L p x P (outside x.t a b c e) (l ++ v) ×
        Positions L p x ∅ (inside x.t a b c e) (guardAt 0 ++ m ++ guardAt x.t),
      ∀ i, (E i).1.val.1 = mask (compl (D4.inside (b,c))) i.val.1 ∧
        (E i).2.val.1 = mask (D4.inside (b,c)) i.val.1 ∧
        (code i.val).filter (internal b c) = code (E i).2.val ∧
        (code i.val).filter (fun z => !(internal b c z)) = code (E i).1.val := by
  let A := Within d x.t p.R (area x.t a b c e)
  let B := Within d x.t p.R (outside x.t a b c e)
  let C := Within d x.t p.R (inside x.t a b c e)
  let S : A ≃ B × C := (separate d x.t p.R _ _ Z.coherent).trans (Equiv.prodComm _ _)
  let F := fun r : A => At L p x P r.val (l ++ (m ++ v))
  let G := fun r : B => At L p x P r.val (l ++ v)
  let K := fun r : C => At L p x ∅ r.val (guardAt 0 ++ m ++ guardAt x.t)
  have H (r : A) : ∃ E : F r ≃ G (S r).1 × K (S r).2,
      ∀ i, (code i.val).filter (internal b c) = code (E i).2.val ∧
        (code i.val).filter (fun z => !(internal b c z)) = code (E i).1.val :=
    factor_at r.val hd hg hR Z hp r.property.1 r.property.2 hl hm he hne hdone
  choose E hE using H
  let e₁ := Equiv.sigmaCongr (β₁ := F) (β₂ := fun z : B × C => G z.1 × K z.2) S E
  let e₂ := (distribute G K).trans (Equiv.prodCongr
    (byRecipe L p x P (outside x.t a b c e) (l ++ v)).symm
    (byRecipe L p x ∅ (inside x.t a b c e) (guardAt 0 ++ m ++ guardAt x.t)).symm)
  refine ⟨((byRecipe L p x P _ _).trans e₁).trans e₂,fun i => ?_⟩
  let j := byRecipe L p x P (area x.t a b c e) (l ++ (m ++ v)) i
  exact ⟨(E j.1 j.2).1.property.2.1,(E j.1 j.2).2.property.2.1,hE j.1 j.2⟩

end Enumeration



section Fixed

variable {a b c e : ℕ} (Z : Zone g t a b c e) {U V P : Finset ℕ}

include Z in
theorem Zone.fixed (hp : ∀ i ∈ P, i ≤ a ∨ e ≤ i ∧ i ≤ t)
    (hu : ∀ i ∈ U, i ≤ a ∨ e ≤ i ∧ i ≤ t)
    (hv : ∀ i ∈ V, b ≤ i ∧ i ≤ c) :
    fixedSpans g t P (U ∪ V) = fixedSpans g t P U ∧
      paidWalls g t P (U ∪ V) (fixedSpans g t P (U ∪ V)) =
        paidWalls g t P U (fixedSpans g t P U) ∧
      ∀ z ∈ fixedSpans g t P U, z.2 ≤ a ∨ e ≤ z.1 := by
  obtain ⟨hg,hab,hbc,hce,het⟩ := Z
  let A := (insert 0 (insert t U)).filter fun i => i ≤ a
  let C := (insert 0 (insert t U)).filter fun i => e ≤ i
  have h₁ (i) (hi : i ∈ A) : i ≤ a ∧ i ≤ t :=
    ⟨(mem_filter.mp hi).2,(mem_filter.mp hi).2.trans (by omega)⟩
  have h₂ (i) (hi : i ∈ C) : e ≤ i ∧ i ≤ t := by
    obtain ⟨hi,h⟩ := mem_filter.mp hi
    simp only [mem_insert] at hi
    exact ⟨h,by rcases hi with rfl | rfl | hi <;> first | omega | (have := hu i hi; omega)⟩
  have hU : insert 0 (insert t U) = A ∪ C := by
    ext i
    have := hu i
    simp only [A,C,mem_union,mem_filter,mem_insert]
    grind
  have hV : insert 0 (insert t (U ∪ V)) = A ∪ (V ∪ C) := by
    ext i
    have := hu i
    simp only [A,C,mem_union,mem_filter,mem_insert]
    grind
  have hA : fixedSpans g t P U =
      (spans g t A ++ spans g t C).filter (fun z => (witOf g P z).isSome) := by
    rw [fixedSpans,hU,spans_union hg (by omega : a+g < e) h₁ h₂]
  have hem : (spans g t V).filter (fun z => (witOf g P z).isSome) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro z hz
    obtain ⟨hl,hr⟩ := (mem_spans.mp hz).ends fun i hi => (hv i hi).2.trans (by omega)
    have h₃ := (hv _ hl).1
    have h₄ := (hv _ hr).2
    unfold witOf
    split
    · rename_i h
      obtain ⟨i,hi⟩ := h
      have h₅ := hp _ (mem_filter.mp hi).1
      have ⟨_,_⟩ := (mem_filter.mp hi).2
      omega
    · simp
  have hF : fixedSpans g t P (U ∪ V) = fixedSpans g t P U := by
    rw [hA,fixedSpans,hV,spans_union hg hab h₁
      (fun i h => (mem_union.mp h).elim (fun h => by have := hv i h; omega)
        (fun h => by have := h₂ i h; omega)),
      spans_union hg hce (fun i h => by have := hv i h; omega) h₂]
    simp only [List.filter_append,hem,List.nil_append]
  have hz : ∀ z ∈ fixedSpans g t P U, z.2 ≤ a ∨ e ≤ z.1 := by
    rw [hA]
    intro z hz
    rcases List.mem_append.mp (List.mem_filter.mp hz).1 with hl|hr
    · exact Or.inl (h₁ _ ((mem_spans.mp hl).ends fun _ hi => (h₁ _ hi).2).2).1
    · exact Or.inr (h₂ _ ((mem_spans.mp hr).ends fun _ hi => (h₂ _ hi).2).1).1
  refine ⟨hF,?_,hz⟩
  rw [hF]
  unfold paidWalls
  apply congrArg (spans g t)
  apply biUnion_congr rfl
  intro z h
  have h₃ := hz z (List.mem_toFinset.mp h)
  have hd : Disjoint V (Icc z.1 z.2) := by
    apply disjoint_left.mpr
    intro i hi hm
    have := hv i hi
    rw [mem_Icc] at hm
    omega
  simp only [disjoint_union_left,and_iff_left hd]

include Z in
theorem Zone.stripped_fixed (hp : ∀ i ∈ P, i ≤ a ∨ e ≤ i ∧ i ≤ t)
    (hv : r.Valid) (hu : support R r.src ⊆ area t a b c e) :
    let r' := mask (compl (D4.inside (b,c))) r
    (seed g R P r).fixed = (seed g R P r').fixed ∧
    (seed g R P r).walls = (seed g R P r').walls := by
  let f := D4.inside (b,c)
  have hf : Coherent f (support R r.src) := fun h h' => Z.coherent h (Subset.trans h' hu)
  have h₁ (i) (hi : i ∈ support R (mask (compl f) r).src) : i ≤ a ∨ e ≤ i ∧ i ≤ t := by
    rw [support_mask hv hf.neg] at hi
    obtain ⟨hi,h⟩ := mem_filter.mp hi
    have := in_area.mp (hu hi)
    simp [compl,f,D4.inside] at h
    omega
  have h₂ (i) (hi : i ∈ support R (mask f r).src) : b ≤ i ∧ i ≤ c :=
    of_decide_eq_true (mask_confined hv hf i hi)
  have h := Z.fixed (Z.endpoints hp) h₁ h₂
  rw [union_comm,← support_union] at h
  exact ⟨h.1,h.2.1⟩

include Z in
theorem Zone.isolated_walls (hv : r.Valid) (hu : support R r.src ⊆ area t a b c e) :
    (seed g R ∅ (mask (D4.inside (b,c)) r)).walls = [] := by
  let f := D4.inside (b,c)
  have hf : Coherent f (support R r.src) := fun h h' => Z.coherent h (Subset.trans h' hu)
  have h₂ (i) (hi : i ∈ support R (mask f r).src) : b ≤ i ∧ i ≤ c :=
    of_decide_eq_true (mask_confined hv hf i hi)
  have h := (Z.fixed (Z.endpoints (P := ∅) (by simp)) (U := ∅) (by simp) h₂).2.1
  rw [empty_union] at h
  change paidWalls g t (blockers t ∅) (support R (mask f r).src) _ = _
  rw [h]
  simp [paidWalls,spans,runStarts,closeSet]

end Fixed



section History
open CritFPTAS.CA1V2J.P21.Path D3 SC.Phi.N.lemmaB_inj_aux
variable {xs ys : List (Item d)} {q : List (Path.Choice d)}

private theorem holds (hr : Route g xs q ys) (hs : Sound g xs) {i : ℕ}
    (hi : ∃ y ∈ xs, Barrier.Holds y i) : ∃ y ∈ ys, Barrier.Holds y i := by
  induction hr with
  | nil => exact hi
  | cons hm _ ih =>
    exact ih (hs.advance (branch_mem hm))
      (Coordinates.holds_move (l := ⟨_,fun _ _ => 1,[]⟩) hs.inv (branch_mem hm) i hi)

private theorem free_moves (hd : 2 ≤ d) (hr : Route g xs q ys) (hs : Sound g xs)
    {b c : ℕ} (hy : ∀ i ∈ Icc b c, ∀ y ∈ ys, ¬ Barrier.Holds y i) :
    ∀ z ∈ q.map stamp, internal b c z → isOb z.2.2.1 = false := by
  induction hr with
  | nil => simp
  | @cons xs ys z q hm ht ih =>
    have hm' := branch_mem hm
    have hs' := hs.advance hm'
    rw [List.map_cons]
    refine List.forall_mem_cons.mpr ⟨?_,ih hs' hy⟩
    intro hz
    have hi : z.1.word.s ∈ Icc b c := mem_Icc.mpr (of_decide_eq_true hz)
    obtain ⟨hf,hE,hN⟩ := Coordinates.move_focus (l := ⟨_,fun _ _ => 1,[]⟩) hm'
    change focus xs = _ at hf
    have hv : z.1.word.s ≤ z.1.word.e :=
      hs.inv.lohi (.wd z.1.word) (by rw [(focus_spec hf).1]; simp)
    obtain ⟨hl,hu,_⟩ := edge hd hs.1 hs.inv hf hE hN
    change isOb z.1.result = false
    cases he : z.1.result with
    | wd => rfl
    | ob a h att =>
      have hh : Barrier.Holds z.1.result z.1.word.s := by
        rw [he] at hl hu ⊢
        exact ⟨hl,hv.trans hu⟩
      obtain ⟨y,hy',hh'⟩ := holds ht hs' ⟨_,by simp [Move.work,wrap],hh⟩
      exact (hy _ hi _ hy' hh').elim

def wallStep (g t : ℕ) (old : List D2.Span) (z : Stamp d) :=
  let y := z.2.2.1
  let l := z.2.2.2.1
  let r := z.2.2.2.2
  let a := match l with
    | none => y.lo
    | some x => if isOb x then x.hi else y.lo
  let b := match r with
    | none => y.hi
    | some x => if isOb x then x.lo else y.hi
  if isOb y then D2.spans g t (((a,b) :: old).toFinset.biUnion fun u => Icc u.1 u.2)
  else old

private theorem stamp_walls (z : Path.Choice d) (g t : ℕ) (old : List D2.Span) :
    wallStep g t old (stamp z) = z.1.walls g t old := by
  cases hl : jLE z.1.events <;> cases hr : jRE z.1.events <;>
    simp [wallStep,stamp,Move.walls,Move.hull,hl,hr]

theorem perform_data (g : ℕ) (P : Finset ℕ) (a : Replay d t) (q : List (Path.Choice d)) :
    (perform g P a q).src = a.src ∧ (perform g P a q).fixed = a.fixed ∧
    (perform g P a q).boundary = a.boundary ∧
    (perform g P a q).walls = (q.map stamp).foldl (wallStep g t) a.walls := by
  induction q generalizing a with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons z q ih =>
    simp only [List.map_cons,List.foldl_cons,stamp_walls]
    exact ih (advance g P a z.1 z.2)

private theorem wall_delete {b c : ℕ} {zs : List (Stamp d)}
    (hs : ∀ z ∈ zs, internal b c z → isOb z.2.2.1 = false) (g t : ℕ) (old : List D2.Span) :
    zs.foldl (wallStep g t) old =
      (zs.filter fun z => !internal b c z).foldl (wallStep g t) old ∧
    (zs.filter (internal b c)).foldl (wallStep g t) [] = [] := by
  induction zs generalizing old with
  | nil => exact ⟨rfl,rfl⟩
  | cons z zs ih =>
    have h := List.forall_mem_cons.mp hs
    cases he : internal b c z with
    | true =>
      have hw (u) : wallStep g t u z = u := by simp [wallStep,h.1 he]
      simp only [List.filter_cons,he,ite_true,Bool.not_true,Bool.false_eq_true,ite_false,
        List.foldl_cons,hw]
      exact ih h.2 old
    | false =>
      simp only [List.filter_cons,he,ite_true,Bool.not_false,Bool.false_eq_true,ite_false,
        List.foldl_cons]
      exact ih h.2 _
end History



section Comparison

open CritFPTAS.CA1V2J.P21.Path
variable {L : Plan d} {p : Par} {x : Instc d} {P : Finset ℕ}
  {a b c e : ℕ} {l m v : List (Item d)}

structure Projection (b c : ℕ) (i j k : Path.Index d t) : Prop where
  stripped : j.1 = mask (compl (D4.inside (b,c))) i.1
  isolated : k.1 = mask (D4.inside (b,c)) i.1
  internal_eq : (code i).filter (internal b c) = code k
  external_eq : (code i).filter (fun z => !(internal b c z)) = code j

variable {i j k : Path.Index d x.t}

theorem Projection.history (hd : 2 ≤ d) (hg : 2 ≤ L.block.g) (hR : 1 ≤ p.R)
    (Z : Zone L.block.g x.t a b c e)
    (hp : ∀ n ∈ P, n ≤ a ∨ e ≤ n ∧ n ≤ x.t)
    (hi : i ∈ indices L p x P) (hu : support p.R i.1.src ⊆ area x.t a b c e)
    (hy : ∀ n ∈ Icc b c, ∀ y ∈ (replayAt L p x P i).work, ¬ Barrier.Holds y n)
    (h : Projection b c i j k) :
    (replayAt L p x P i).fixed = (replayAt L p x P j).fixed ∧
    (replayAt L p x P i).boundary = (replayAt L p x P j).boundary ∧
    (replayAt L p x P i).walls = (replayAt L p x P j).walls ∧
    (replayAt L p x ∅ k).walls = [] := by
  obtain ⟨hv,ys,hr,_⟩ := (mem_indices _ _ _ _).mp hi
  have hbound : ∀ n ∈ blockers x.t P, n ≤ x.t := by
    have hab := Z.west
    have hbc := Z.middle
    have hce := Z.east
    have het := Z.bound
    intro n hn
    have := Z.endpoints hp _ hn
    omega
  have hs : Sound L.block.g (start L p x P i.1.src).work :=
    ⟨hg,x.t+1,_,initial_ok hv.mem hR (by omega) hbound (by simp) (by simp),.refl⟩
  rw [replayAt,hr.work P] at hy
  have hm := free_moves hd hr hs hy
  have hw := wall_delete hm L.block.g x.t (seed L.block.g p.R P i.1).walls
  obtain ⟨hf,hw₁⟩ := Z.stripped_fixed hp hv hu
  have hw₂ := Z.isolated_walls hv hu
  let g := L.block.g
  have hb : (seed g p.R P i.1).boundary =
      (seed g p.R P (mask (compl (D4.inside (b,c))) i.1)).boundary := by
    let W := blockers x.t P
    exact congrArg (fun fs : List Span => [0,x.t,W.card] ++ W.sort ++
      fs.filterMap (witOf g W)) hf
  have data (Q : Finset ℕ) (u : Path.Index d x.t) :=
    perform_data g Q (seed g p.R Q u.1) u.2
  have hfi := (data P i).2
  have hfj := (data P j).2
  refine ⟨hfi.1.trans (Eq.trans ?_ hfj.1.symm),
    hfi.2.1.trans (Eq.trans ?_ hfj.2.1.symm),
    hfi.2.2.trans (Eq.trans ?_ hfj.2.2.symm), (data ∅ k).2.2.2.trans ?_⟩
  · rw [h.stripped]; exact hf
  · rw [h.stripped]; exact hb
  · change (code i).foldl _ _ = (code j).foldl _ _
    rw [← h.external_eq,h.stripped,← hw₁]
    exact hw.1
  · change (code k).foldl _ _ = _
    rw [← h.internal_eq,h.isolated,hw₂]
    exact hw.2

theorem group_congr (g : ℕ) {r s : Replay d t} (he : r.walls = s.walls)
    (ys : List (Item d)) (ws : List (WWord d)) : D4.group g r ys ws = D4.group g s ys ws := by
  induction ys generalizing ws with
  | nil => rfl
  | cons y ys ih =>
    cases y with
    | ob => simp only [D4.group,D4.wallBlocks,D4.wallSpans,he,ih]
    | wd => simp only [D4.group,ih]

end Comparison



section Factor

open CritFPTAS.CA1V2J.P21.Path D3 SC.Phi.N.lemmaB_inj_aux
variable {L : Plan d} {p : Par} {x : Instc d} {P : Finset ℕ}
  {a b c e : ℕ} {l m v : List (Item d)}

abbrev Ending (L : Plan d) (p : Par) (x : Instc d) (P : Finset ℕ) (ys : List (Item d)) :=
  {i : Path.Index d x.t // i ∈ indices L p x P ∧ (replayAt L p x P i).work = ys}

private def ensure (hd : 2 ≤ d) (hg : 2 ≤ L.block.g) (hR : 1 ≤ p.R)
    (hp : ∀ i ∈ P, i ≤ x.t) {ys : List (Item d)} {U : Finset ℕ}
    (hU : ∀ y ∈ ys, Icc y.lo y.hi ⊆ U) :
    Ending L p x P ys ≃ Positions L p x P U ys where
  toFun i := ⟨i.val,i.property.1,i.property.2,by
    intro k hk
    obtain ⟨y,hy,h⟩ := support_final (L := L) (p := p) (x := x) (ys := ys)
      (s := i.val.1) hd hg hR hp ⟨i.val,i.property.1,rfl,i.property.2⟩ _ hk
    exact hU _ hy h⟩
  invFun j := ⟨j.val,j.property.1,j.property.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Split a free terminal segment with its actual initial conditions.
On the full and retained sides all recipe restrictions follow from the
terminal list. On the isolated side the support restriction excludes
additional sources touching either sentinel. -/
theorem factor_free (hd : 2 ≤ d) (hg : 2 ≤ L.block.g) (hR : 1 ≤ p.R)
    (Z : Zone L.block.g x.t a b c e)
    (hp : ∀ i ∈ P, i ≤ a ∨ e ≤ i ∧ i ≤ x.t)
    (hl : ∀ i ∈ l, Left a i) (hm : ∀ i ∈ m, Right b c i)
    (he : ∀ i ∈ v, Right e x.t i) (hne : v ≠ [])
    (hfree : ∀ i ∈ m, isOb i = false)
    (hdone : unfinishedAny (l ++ (m ++ v)) = false) :
    ∃ E : Ending L p x P (l ++ (m ++ v)) ≃
        Ending L p x P (l ++ v) ×
        Positions L p x ∅ (inside x.t a b c e) (guardAt 0 ++ m ++ guardAt x.t),
      ∀ i, Projection b c i.val (E i).1.val (E i).2.val ∧
        let full := replayAt L p x P i.val
        let strip := replayAt L p x P (E i).1.val
        full.fixed = strip.fixed ∧ full.boundary = strip.boundary ∧
        full.walls = strip.walls ∧ (replayAt L p x ∅ (E i).2.val).walls = [] := by
  have hab := Z.west
  have hbc := Z.middle
  have hce := Z.east
  have het := Z.bound
  have hbound : ∀ i ∈ P, i ≤ x.t := by intro i hi; have := hp _ hi; omega
  have h₁ : ∀ y ∈ l ++ (m ++ v), Icc y.lo y.hi ⊆ area x.t a b c e := by
    intro y hy n hn
    rw [mem_Icc] at hn
    apply in_area.mpr
    simp only [List.mem_append] at hy
    rcases hy with h|h|h
    · exact Or.inl (hn.2.trans (hl _ h))
    · exact Or.inr (Or.inl ⟨(hm _ h).1.trans hn.1,hn.2.trans (hm _ h).2⟩)
    · exact Or.inr (Or.inr ⟨(he _ h).1.trans hn.1,hn.2.trans (he _ h).2⟩)
  have h₂ : ∀ y ∈ l ++ v, Icc y.lo y.hi ⊆ outside x.t a b c e := by
    intro y hy n hn
    rw [mem_Icc] at hn
    simp only [outside,mem_filter,in_area,compl,D4.inside,Bool.not_eq_true',decide_eq_false_iff_not]
    rcases List.mem_append.mp hy with h|h
    · have h' : n ≤ a := hn.2.trans (hl _ h)
      omega
    · have h' := (he _ h).1.trans hn.1
      have h'' := hn.2.trans (he _ h).2
      omega
  have h₃ : ∀ n ∈ Icc b c, ∀ y ∈ l ++ (m ++ v), ¬ Barrier.Holds y n := by
    intro n hn y hy hh
    rw [mem_Icc] at hn
    simp only [List.mem_append] at hy
    cases y with
    | wd => contradiction
    | ob u w att =>
      change u ≤ n ∧ n ≤ w at hh
      rcases hy with h|h|h
      · have : w ≤ a := hl _ h
        omega
      · exact Bool.noConfusion (hfree _ h)
      · have : e ≤ u := (he _ h).1
        omega
  obtain ⟨E,hE⟩ := factor_positions hd hg hR Z hp hl hm he hne hdone
  let f := ensure (L := L) (p := p) (x := x) hd hg hR hbound h₁
  let g := ensure (L := L) (p := p) (x := x) hd hg hR hbound h₂
  refine ⟨(f.trans E).trans (Equiv.prodCongr g.symm (Equiv.refl _)),fun i => ?_⟩
  obtain ⟨hj,hk,hint,hext⟩ := hE (f i)
  have h : Projection b c i.val (E (f i)).1.val (E (f i)).2.val := ⟨hj,hk,hint,hext⟩
  exact ⟨h,h.history hd hg hR Z hp i.property.1 (f i).property.2.2 (by rw [i.property.2]; exact h₃)⟩

end Factor

end CritFPTAS.CA1V2J.P21.SourceCut
end
