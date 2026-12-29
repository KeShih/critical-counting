import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P2
import CritFPTAS.CA1V2_P3_Motion

/-! # P3. The enumeration before replay, with long arms reindexed at both ends -/
noncomputable section
namespace CritFPTAS.CA1V2J.P3.Cut
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words SC.Phi.N SC.Phi.N.lemmaB_inj_aux D2 D3
variable {d t g a b i j n R : ℕ} {C : Cut}

structure Recipe (d t : ℕ) where
  pin : Bool
  arm : Transitions t
  ends : Fin t → Ends
  side : Sides d t
  cen : Finset (Fin t)

namespace Recipe

def src (r : Recipe d t) := source r.pin r.arm r.ends r.side r.cen

def all (d t : ℕ) : List (Recipe d t) :=
  letI := optionOrder ℕ
  [false,true].flatMap fun pin =>
    (tables (transitions t)).flatMap fun f =>
      (endTables f).flatMap fun e =>
        (sideTables d t).flatMap fun v =>
          (centers v).map fun A => ⟨pin,f,e,v,A⟩

theorem all_map (d t : ℕ) : (all d t).map src = sources d t := by
  simp only [all,sources,List.map_flatMap,List.map_map]
  rfl

private theorem tagged {α β : Type} {xs : List α} {f : α → List β} (key : β → α)
    (h : ∀ x, ∀ y ∈ f x, key y = x) (hn : xs.Nodup) (hv : ∀ x, (f x).Nodup) :
    (xs.flatMap f).Nodup := by
  exact List.nodup_flatMap.mpr ⟨fun x _ => hv x,hn.imp fun {x y} hxy z hx hy =>
    hxy ((h x z hx).symm.trans (h y z hy))⟩

theorem nd (d t : ℕ) : (all d t).Nodup := by
  unfold all
  apply tagged Recipe.pin
  · intro x y hy; simp only [List.mem_flatMap,List.mem_map] at hy
    obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := hy; rfl
  · simp
  intro z
  apply tagged Recipe.arm
  · intro x y hy; simp only [List.mem_flatMap,List.mem_map] at hy
    obtain ⟨_,_,_,_,_,_,rfl⟩ := hy; rfl
  · exact sort_nodup _ _
  intro f
  apply tagged Recipe.ends
  · intro x y hy; simp only [List.mem_flatMap,List.mem_map] at hy
    obtain ⟨_,_,_,_,rfl⟩ := hy; rfl
  · unfold endTables tables ordered; exact sort_nodup _ _
  intro e
  apply tagged Recipe.side
  · simp
  · unfold sideTables tables ordered; exact sort_nodup _ _
  intro v
  apply List.Nodup.map
  · exact fun x y h => congrArg Recipe.cen h
  · unfold centers ordered; exact sort_nodup _ _

variable {r : Recipe d t}

structure Valid (r : Recipe d t) : Prop where
  allowed : ∀ k, r.arm k ∈ selOpts k
  long : LongCompat r.arm
  flags : ∀ k, r.ends k ∈ endOpts (r.arm k)
  center : r.cen ⊆ priorityTimes r.side

theorem mem_all : r ∈ all d t ↔ r.Valid := by
  cases r with
  | mk pin f e v A =>
    simp only [all,List.mem_flatMap,List.mem_map,List.mem_cons,List.not_mem_nil,or_false,
      tables,ordered,mem_sort,endTables,sideTables,centers,mem_powerset,mem_univ,transitions,
      mem_filter,Fintype.mem_piFinset]
    constructor
    · rintro ⟨_,_,_,⟨h₁,h₂⟩,_,h₃,_,_,_,h₄,he⟩
      cases he
      exact ⟨h₁,h₂,h₃,h₄⟩
    · intro h
      exact ⟨pin,by cases pin <;> simp,f,⟨h.allowed,h.long⟩,e,h.flags,v,trivial,A,h.center,rfl⟩

theorem Valid.mem (h : r.Valid) : r.src ∈ sources d t := by
  rw [← all_map]
  exact List.mem_map.mpr ⟨r,mem_all.mpr h,rfl⟩

@[simp] theorem row_src (r : Recipe d t) (i : Fin t) : row r.src i = r.side i :=
  row_source ..

structure Ready (C : Cut) (g R a : ℕ) (r : Recipe d t) : Prop extends Valid r where
  safe : ∀ i ∈ support R r.src, C.site g a i
  cen : ∀ i ∈ r.cen, C.away g i.val i.val

theorem arm_site {i : Fin t} {n : ℕ} (h : n ∈ armSites i.val (r.arm i)) :
    n ∈ support R r.src := mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,h⟩))

theorem side_site {i : Fin t} (h : (D2.labels (r.side i)).Nonempty) :
    i.val ∈ support R r.src := by
  apply mem_union_right
  exact mem_biUnion.mpr ⟨i,mem_univ _,by simp [h]⟩

theorem Ready.arm_site' (h : Ready C g R a r) {i : Fin t} (hi : r.arm i ≠ none) : C.site g a i.val :=
  h.safe _ (used_mem h.toValid.mem i (Or.inl hi))

theorem Ready.arm_span (h : Ready C g R a r) (M : Motion C g t a b) {i : Fin t} {j : ℕ}
    (hj : r.arm i = some (j+2)) : j < i.val ∧ C.band g a j i.val := by
  have hl := long_valid h.toValid.mem i (r := j) hj
  exact ⟨hl,M.connected hl.le (fun n hn => h.safe n (arm_site (i := i) (by rw [hj,armSites]; exact hn)))⟩

end Recipe

namespace Motion
open Recipe
variable (M : Motion C g t a b) {r : Recipe d t}

def changeArm : Option ℕ → Option ℕ
  | some (n+2) => some (M.pos n+2)
  | z => z

def change (r : Recipe d t) : Recipe d t :=
  ⟨r.pin,fun i => M.changeArm (r.arm (M.owner.symm i)),r.ends ∘ M.owner.symm,
    r.side ∘ M.owner.symm,r.cen⟩

@[simp] theorem undo_arm (o : Option ℕ) : M.rev.changeArm (M.changeArm o) = o := by
  rcases o with _ | (_|_|i) <;> simp [changeArm]

@[simp] theorem undo (r : Recipe d t) : M.rev.change (M.change r) = r := by
  simp [change,Function.comp_def]

@[simp] theorem arm (r : Recipe d t) (i : Fin t) :
    (M.change r).arm (M.owner i) = M.changeArm (r.arm i) := by simp [change]

@[simp] theorem side (r : Recipe d t) (i : Fin t) :
    (M.change r).side (M.owner i) = r.side i := by simp [change]

@[simp] theorem ends (r : Recipe d t) (i : Fin t) :
    (M.change r).ends (M.owner i) = r.ends i := by simp [change]

theorem fix_owner {i : Fin t} (h : C.away g i.val i.val) : M.owner i = i :=
  Fin.ext (M.fixed h)

theorem valid (h : Ready C g R a r) : (M.change r).Valid := by
  constructor
  · intro i
    obtain ⟨i,rfl⟩ := M.owner.surjective i
    rw [arm,selOpts,owner_val]
    have ho := h.allowed i
    by_cases hn : r.arm i = none
    · simp [hn,changeArm]; split <;> simp
    have hh := h.arm_site' hn
    have ht : i.val+1 < t := by
      rw [selOpts] at ho
      split at ho
      · assumption
      · exact (hn (mem_singleton.mp ho)).elim
    have ht' : M.pos i.val + 1 < t := by
      have := M.shape hh
      have := M.ok.2.2
      have := M.dst
      have := M.gap
      omega
    rw [if_pos ht']
    rcases he : r.arm i with _|(_|_|j)
    · contradiction
    · simp [changeArm]
    · simp [changeArm]
    · obtain ⟨hj,hb⟩ := h.arm_span M he
      have := (M.segment hb hj.le le_rfl).2
      simp [changeArm]; omega
  · intro i j
    obtain ⟨i,rfl⟩ := M.owner.surjective i
    obtain ⟨j,rfl⟩ := M.owner.surjective j
    simp only [arm,owner_val,Fin.lt_def]
    intro hij hi hj
    rcases he : r.arm i with _|(_|_|u) <;> simp [he,changeArm,isLong] at hi
    rcases hf : r.arm j with _|(_|_|v) <;> simp [hf,changeArm,isLong] at hj ⊢
    have h₁ := h.arm_site' (i := i) (by simp [he])
    have h₂ := h.arm_site' (i := j) (by simp [hf])
    have h₃ : i < j := by
      have := M.order h₂ h₁
      rw [Fin.lt_def]; omega
    have h₄ := h.long i j h₃ (by rw [he]; rfl) (by rw [hf]; rfl)
    rw [hf] at h₄
    have h₅ := (M.segment (h.arm_span M hf).2 le_rfl (h.arm_span M hf).1.le).1
    have := M.order h₅ h₁
    simp only [Option.getD_some] at h₄
    omega
  · intro i
    obtain ⟨i,rfl⟩ := M.owner.surjective i
    rw [arm,ends]
    have := h.flags i
    rcases he : r.arm i with _|(_|_|u) <;> rw [he] at this <;> exact this
  · intro i hi
    have hi' : i ∈ r.cen := hi
    have hfix := M.fix_owner (h.cen i hi')
    rw [priorityTimes,mem_filter,← hfix,side,hfix]
    exact mem_filter.mp (h.center hi')


/-- Shift raw bit indices above the offset R. The offset-one
permutation acts on requested pivots via their immediate predecessors. -/
def bit (R n : ℕ) : ℕ := if n < R then n else M.pos (n-R) + R

@[simp] theorem bit_zero (R : ℕ) : M.bit R 0 = 0 := by simp [bit]
@[simp] theorem bit_succ (n : ℕ) : M.bit 1 (n+1) = M.pos n+1 := by simp [bit]

theorem unbit (R n : ℕ) : M.rev.bit R (M.bit R n) = n := by
  by_cases h : n < R
  · simp [bit,h]
  · simp [bit,h,Nat.sub_add_cancel (le_of_not_gt h)]

theorem bit_inj (R : ℕ) : Function.Injective (M.bit R) :=
  Function.LeftInverse.injective (M.unbit R)

theorem bit_pivot (R n : ℕ) : M.bit R n - R = M.pos (n-R) := by
  unfold bit
  split
  · rename_i h; rw [Nat.sub_eq_zero_of_le h.le,M.zero]
  · simp

theorem pivot_site (h : Ready C g R a r) (hR : 1 ≤ R) (hi : i ∈ r.src.need) :
    C.site g a (i-1) := by
  apply h.safe
  refine mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_image.mpr
    ⟨i+R-1,mem_biUnion.mpr ⟨i,hi,mem_Ico.mpr ⟨by omega,by omega⟩⟩,by omega⟩)))

theorem near_bit (h : Ready C g R a r) (hR : 1 ≤ R) (hi : i ∈ r.src.need)
    (hs : C.site g a i) : M.bit 1 i = M.pos i := by
  cases i with
  | zero => simp
  | succ i =>
    rw [bit_succ]
    have hg := M.gap
    have hn : C.site g a i := pivot_site h hR hi
    have := M.close hn hs (by omega) (by omega)
    omega

theorem arm_image (h : Ready C g R a r) (hR : 1 ≤ R) (k : Fin t) :
    armNeed (M.pos k.val) (r.ends k) (M.changeArm (r.arm k)) =
      (armNeed k.val (r.ends k) (r.arm k)).image (M.bit 1) := by
  have mem (i) (hi : i ∈ armNeed k.val (r.ends k) (r.arm k)) : i ∈ r.src.need :=
    mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨k,mem_univ _,hi⟩))
  have opt (b : Bool) (i : ℕ) : (D2.optional b (i+1)).image (M.bit 1) =
      D2.optional b (M.pos i+1) := by cases b <;> simp [D2.optional]
  rcases he : r.arm k with _ | (_|_|u)
  · simp [armNeed,changeArm]
  · simp [armNeed,changeArm]
  · have hk := M.near_bit h hR (mem k.val (by simp [he,armNeed])) (h.arm_site' (by simp [he]))
    simp [armNeed,changeArm,image_union,hk,opt]
  · obtain ⟨hu,hb⟩ := h.arm_span M he
    have hol := (M.segment hb hu.le le_rfl).2
    have h₁ : (D2.optional (r.ends k).1 u).image (M.bit 1) =
        D2.optional (r.ends k).1 (M.pos u) := by
      cases h₀ : (r.ends k).1
      · simp [D2.optional]
      · have h₁ := M.near_bit h hR (mem u (by simp [he,armNeed,D2.optional,h₀]))
          (M.segment hb le_rfl hu.le).1
        simp [D2.optional,h₁]
    have h₂ : (Ioc u k.val).image (M.bit 1) = Ioc (M.pos u) (M.pos k.val) := by
      ext i
      rw [mem_image,mem_Ioc]
      constructor
      · rintro ⟨n,hn,rfl⟩
        cases n with
        | zero => simp at hn
        | succ n =>
          rw [mem_Ioc] at hn
          rw [bit_succ]
          have := (M.segment hb (n := n) (by omega) (by omega)).2
          omega
      · intro hi
        let n := i-M.pos u+u-1
        have := (M.segment hb (n := n) (by unfold n; omega) (by unfold n; omega)).2
        refine ⟨n+1,mem_Ioc.mpr ⟨?_,?_⟩,by rw [bit_succ]; unfold n at *; omega⟩ <;> unfold n <;> omega
    simp only [armNeed,changeArm,image_union,h₁,h₂,opt]

theorem need_image (h : Ready C g R a r) (hR : 1 ≤ R) :
    (M.change r).src.need = r.src.need.image (M.bit 1) := by
  have side_im (i : Fin t) : sideNeed (M.pos i.val) (r.side i) =
      (sideNeed i.val (r.side i)).image (M.bit 1) := by
    unfold sideNeed
    split
    · rename_i h₀
      have h₁ : i.val ∈ r.src.need :=
        mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,by simp [sideNeed,h₀]⟩)
      obtain ⟨j,hj⟩ := h₀
      have h₂ : (D2.labels (r.side i)).Nonempty :=
        ⟨j,mem_filter.mpr ⟨mem_univ _,by simp [selected,hj]⟩⟩
      rw [image_singleton,M.near_bit h hR h₁ (h.safe _ (side_site h₂))]
    · simp
  change requested r.pin (M.change r).arm (M.change r).ends (M.change r).side =
    (requested r.pin r.arm r.ends r.side).image _
  have h₀ : (D2.optional r.pin 0).image (M.bit 1) = D2.optional r.pin 0 := by
    cases r.pin <;> simp [D2.optional]
  rw [requested,requested,image_union,image_union,h₀,biUnion_image,biUnion_image]
  congr 1
  · congr 1
    ext n
    simp only [mem_biUnion,mem_univ,true_and]
    rw [M.owner.surjective.exists]
    simp only [arm,owner_val,ends,M.arm_image h hR]
  · ext n
    simp only [mem_biUnion,mem_univ,true_and]
    rw [M.owner.surjective.exists]
    simp only [side,owner_val,side_im]


theorem raw_image (h : Ready C g R a r) (hR : 1 ≤ R) :
    raw R (M.change r).src = (raw R r.src).image (M.bit R) := by
  have hI (i : ℕ) (hi : i ∈ r.src.need) :
      Ico (M.bit 1 i) (M.bit 1 i+R) = (Ico i (i+R)).image (M.bit R) := by
    have hrange : C.band g a (i-R) (i-1) := by
      apply M.connected (by omega)
      intro n hn
      rw [mem_Icc] at hn
      by_cases h0 : i = 0
      · exact Or.inl (by have := M.ok.2.1; omega)
      refine h.safe _ (mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_image.mpr
        ⟨n+R,mem_biUnion.mpr ⟨i,hi,mem_Ico.mpr ⟨by omega,by omega⟩⟩,by omega⟩))))
    have hk (n) (hn : n ∈ Ico i (i+R)) : M.bit R n + i = n + M.bit 1 i := by
      rw [mem_Ico] at hn
      have h₁ := (M.segment hrange (n := n-R) (by omega) (by omega)).2
      have h₂ := (M.segment hrange (n := i-1) (by omega) (by omega)).2
      have h₃ := M.zero
      unfold bit
      split_ifs
      · omega
      · rw [Nat.sub_eq_zero_of_le (show n ≤ R by omega),h₃] at h₁; omega
      · rw [Nat.sub_eq_zero_of_le (show i ≤ 1 by omega),h₃] at h₂; omega
      · omega
    ext q
    rw [mem_image]
    constructor
    · intro hq
      rw [mem_Ico] at hq
      have hn : q - M.bit 1 i + i ∈ Ico i (i+R) := mem_Ico.mpr ⟨by omega,by omega⟩
      exact ⟨_,hn,by have := hk _ hn; omega⟩
    · rintro ⟨n,hn,rfl⟩
      have := hk _ hn
      rw [mem_Ico] at hn ⊢
      omega
  rw [raw,raw,M.need_image h hR,image_biUnion,biUnion_image]
  exact biUnion_congr rfl hI

theorem support_image (h : Ready C g R a r) (hR : 1 ≤ R) :
    support R (M.change r).src = (support R r.src).image M.pos := by
  have h₀ : (D2.optional r.pin 0).image M.pos = D2.optional r.pin 0 := by
    cases r.pin <;> simp [D2.optional]
  have ha (k : Fin t) : armSites (M.pos k) (M.changeArm (r.arm k)) =
      (armSites k.val (r.arm k)).image M.pos := by
    rcases he : r.arm k with _ | (_|_|u)
    · simp [armSites,changeArm]
    · simp [armSites,changeArm]
    · simp [armSites,changeArm]
    · obtain ⟨hl,hb⟩ := h.arm_span M he
      simp only [armSites,changeArm]
      ext n
      obtain ⟨n,rfl⟩ := M.pos.surjective n
      simp only [M.interval hb hl.le,mem_image,M.pos.injective.eq_iff,exists_eq_right]
  have hs (k : Fin t) : (if (D2.labels (r.side k)).Nonempty then {M.pos k.val} else ∅ : Finset ℕ) =
      (if (D2.labels (r.side k)).Nonempty then {k.val} else ∅ : Finset ℕ).image M.pos := by
    split <;> simp
  have hb : ((raw R (M.change r).src).image fun q => q-R) =
      ((raw R r.src).image fun q => q-R).image M.pos := by
    simp only [M.raw_image h hR,image_image,Function.comp_def,M.bit_pivot]
  simp only [support,image_union,biUnion_image,hb,row_src,show r.src.initial = r.pin from rfl,
    show (M.change r).src.initial = r.pin from rfl,h₀,show r.src.transition = r.arm from rfl,
    show (M.change r).src.transition = (M.change r).arm from rfl]
  congr 1
  · congr 1
    ext n
    simp only [mem_biUnion,mem_univ,true_and]
    rw [M.owner.surjective.exists]
    simp only [owner_val,arm,ha]
  · ext n
    simp only [mem_biUnion,mem_univ,true_and]
    rw [M.owner.surjective.exists]
    simp only [owner_val,side,hs]

theorem ready (h : Ready C g R a r) (hR : 1 ≤ R) : Ready C g R b (M.change r) := by
  refine ⟨M.valid h,?_,h.cen⟩
  rw [M.support_image h hR]
  intro i hi
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hi
  exact M.maps (h.safe _ hn)

theorem sign (r : Recipe d t) : (M.change r).src.sign = r.src.sign := by
  have hh : negCount (M.change r).ends (M.change r).side = negCount r.ends r.side := by
    unfold negCount
    rw [← Equiv.sum_comp M.owner]
    simp only [ends,side]
  change decide (negCount (M.change r).ends (M.change r).side % 2 = 1) = _
  rw [hh]
  rfl

theorem degree (h : Ready C g R a r) (hR : 1 ≤ R) :
    (M.change r).src.degree R = r.src.degree R := by
  have hh (z : Bool) : (∑ k, (axisLabels ((M.change r).side k) z).card) =
      ∑ k, (axisLabels (r.side k) z).card := by
    rw [← Equiv.sum_comp M.owner]
    simp only [side]
  change ((raw R (M.change r).src).card,∑ k, (axisLabels ((M.change r).side k) false).card,
    ∑ k, (axisLabels ((M.change r).side k) true).card) = _
  rw [M.raw_image h hR,card_image_of_injective _ (M.bit_inj R),hh,hh]
  rfl

end Motion
end CritFPTAS.CA1V2J.P3.Cut
end
