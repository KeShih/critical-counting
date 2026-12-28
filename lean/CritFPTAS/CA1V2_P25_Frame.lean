import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_D11

/-!
# CA-1 v2, P25. Uniqueness of the correction subset

For fixed word, site and code, all matching records have the same
negative signs. The proof only uses positive data in the frame and
therefore also applies to a report outside the support of the kernel.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P25
open AH ReadoutAsm CA2 Finset
open D5 (Bits tally)
open D10 (Code bounce Kind Section entryBits sectionBits)
set_option maxHeartbeats 1000000
variable {d : ℕ} (L : Plan d) (p : Par) (x : Instc d)

private theorem tally_succ (n : ℕ) : tally (n+1) = true :: tally n := by
  simp [tally,List.replicate_succ]

private theorem cancel_tally {n m : ℕ} {s t : Bits} (h : tally n ++ s = tally m ++ t) :
    n = m ∧ s = t := by
  induction n generalizing m with
  | zero =>
    cases m
    · simpa [tally] using h
    · rw [tally_succ] at h; simp [tally] at h
  | succ n ih =>
    rw [tally_succ] at h
    cases m with
    | zero => simp [tally] at h
    | succ m =>
      rw [tally_succ] at h
      obtain ⟨rfl,rfl⟩ := ih (List.cons.inj h).2
      exact ⟨rfl,rfl⟩

private theorem fields_inj : Function.Injective D5.fields := by
  intro a b h
  induction a generalizing b with
  | nil => cases b <;> simp_all [D5.fields,tally]
  | cons a l ih =>
    cases b with
    | nil => simp [D5.fields,tally] at h
    | cons b r =>
      obtain ⟨e,f⟩ := cancel_tally (show tally a ++ D5.fields l = tally b ++ D5.fields r from h)
      exact congrArg₂ List.cons e (ih f)

private theorem signed_inj : Function.Injective D7.signed := by
  intro a b h
  cases a <;> cases b <;> simp only [D7.signed] at h <;> congr 1 <;> omega

private theorem disp_inv (n : ℕ) : D7.signed (D10.displacement n) = n := by
  unfold D10.displacement
  split <;> simp only [D7.signed] <;> omega

private theorem diff_len (i : ℤ) (s : Tape) : (D10.differences i s).length = s.length := by
  induction s generalizing i <;> simp [D10.differences, *]

private theorem diff_inj (i : ℤ) : Function.Injective (D10.differences i) := by
  intro a b h
  induction a generalizing b i with
  | nil => cases b <;> simp_all [D10.differences]
  | cons a l ih =>
    cases b with
    | nil => simp [D10.differences] at h
    | cons b r =>
      simp only [D10.differences,List.cons.injEq] at h
      have he := sub_left_inj.mp (signed_inj h.1)
      have hab : a = b := by simpa only [disp_inv] using congrArg D7.signed he
      subst b
      exact congrArg (List.cons a) (ih _ h.2)

private theorem signs_inj : Function.Injective D10.signBits := by
  intro a b h
  have he := fields_inj h
  have hl := congrArg List.length he
  simp only [List.length_append,diff_len,List.length_take,List.length_drop] at hl
  have hab : a.length = b.length := by omega
  rw [List.append_assoc,List.append_assoc] at he
  obtain ⟨hs,ht⟩ := List.append_inj he (by simp [hab])
  have hk : a[7]? = b[7]? := by
    exact (List.getElem?_take_of_lt (l := a) (by decide : 7 < 8)).symm.trans
      ((congrArg (fun l : List ℕ => l[7]?) hs).trans
        (List.getElem?_take_of_lt (l := b) (by decide : 7 < 8)))
  simp only [hk] at ht
  obtain ⟨h₁,h₂⟩ := List.append_inj ht (by simp [diff_len,hab])
  have hd : a.drop 8 = b.drop 8 := by
    simpa using congrArg₂ List.append (diff_inj _ h₁) (diff_inj _ h₂)
  simpa using congrArg₂ List.append hs hd

private theorem cancel_bit (u : x.V) {a b : Bool} {s t : Code d}
    (h : bounce x u a ++ s = bounce x u b ++ t) : a = b ∧ s = t := by
  have hb (c : Bool) (r : Code d) : (bounce x u c ++ r).head? = some (D10.bitPort c) := by
    simp only [bounce]
    split <;> rfl
  have e := congrArg List.head? h
  rw [hb,hb] at e
  have hab : a = b := by
    have hv := congrArg Fin.val (Option.some.inj e)
    cases a <;> cases b <;> simp_all [D10.bitPort]
  subst b
  exact ⟨rfl,List.append_cancel_left h⟩

private theorem cancel_size (u : x.V) {n m : ℕ} {s t : Code d}
    (h : (tally n).flatMap (bounce x u) ++ s = (tally m).flatMap (bounce x u) ++ t) :
    n = m ∧ s = t := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => exact ⟨rfl,List.append_cancel_left h⟩
    | succ m =>
      rw [tally_succ] at h
      simp only [show tally 0 = [false] from rfl,List.flatMap_cons,List.append_assoc] at h
      have := (cancel_bit x u h).1
      contradiction
  | succ n ih =>
    cases m with
    | zero =>
      rw [tally_succ] at h
      simp only [show tally 0 = [false] from rfl,List.flatMap_cons,List.append_assoc] at h
      have := (cancel_bit x u h).1
      contradiction
    | succ m =>
      simp only [tally_succ,List.flatMap_cons,List.append_assoc] at h
      obtain ⟨rfl,rfl⟩ := ih (cancel_bit x u h).2
      exact ⟨rfl,rfl⟩

private theorem cancel_data (u : x.V) {a b : Bits} {s t : Code d} (hl : a.length = b.length)
    (h : a.flatMap (bounce x u) ++ s = b.flatMap (bounce x u) ++ t) :
    a = b ∧ s = t := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons a l ih =>
    cases b with
    | nil => simp at hl
    | cons b r =>
      simp only [List.flatMap_cons,List.append_assoc] at h
      obtain ⟨rfl,h'⟩ := cancel_bit x u h
      obtain ⟨rfl,rfl⟩ := ih (by simpa using hl) h'
      exact ⟨rfl,rfl⟩

private theorem contour_inj (u : x.V) {a b : Bits} {s t : Code d}
    (h : D10.contour x u a s = D10.contour x u b t) : a = b ∧ s = t := by
  simp only [D10.contour,List.flatMap_append,List.append_assoc] at h
  obtain ⟨hl,he⟩ := cancel_size x u (List.append_cancel_left h)
  exact cancel_data x u hl he

private theorem cancel_entry {a b : Kind × Bits} {s t : Bits}
    (h : entryBits a ++ s = entryBits b ++ t) : a = b ∧ s = t := by
  obtain ⟨k,a⟩ := a
  obtain ⟨k',b⟩ := b
  cases k <;> cases k' <;>
    simp only [entryBits,List.append_assoc,List.cons_append,List.nil_append,List.cons.injEq,
      true_and,Bool.false_eq_true,Bool.true_eq_false,false_and] at h <;> try contradiction
  all_goals
    obtain ⟨hl,he⟩ := cancel_tally h
    obtain ⟨rfl,rfl⟩ := List.append_inj he hl
    exact ⟨rfl,rfl⟩

private theorem cancel_names {a b : List (Kind × Bits)} {s t : Bits}
    (h : a.flatMap entryBits ++ false :: s = b.flatMap entryBits ++ false :: t) :
    a = b ∧ s = t := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [entryBits]
  | cons a l ih =>
    cases b with
    | nil => simp [entryBits] at h
    | cons b r =>
      simp only [List.flatMap_cons,List.append_assoc] at h
      obtain ⟨rfl,he⟩ := cancel_entry h
      obtain ⟨rfl,rfl⟩ := ih he
      exact ⟨rfl,rfl⟩

private theorem sections_eq (a b : x.V → D10.Section) (vs : List x.V) {s t : Bits}
    (h : vs.flatMap (sectionBits ∘ a) ++ s = vs.flatMap (sectionBits ∘ b) ++ t) :
    ∀ v ∈ vs, (a v).names = (b v).names := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    simp only [List.flatMap_cons,Function.comp_apply,sectionBits,List.cons_append,
      List.cons.injEq,List.append_assoc] at h
    obtain ⟨he,hr⟩ := cancel_names h.2.2
    exact List.forall_mem_cons.mpr ⟨he,ih hr⟩


private def plate (U V : Finset x.V) (l : D11.Names x) (v : x.V) : D10.Section :=
  ⟨decide (v ∈ U),decide (v ∈ V),((l.filter fun z => z.1 == v).map Prod.snd)⟩

private theorem plate_mem (U V : Finset x.V) (l : D11.Names x) (v : x.V) (e : Kind × Bits) :
    e ∈ (plate x U V l v).names ↔ (v,e) ∈ l := by
  simp [plate,List.mem_map,List.mem_filter,Prod.exists]

private theorem frame_sub (u : x.V) {U V U' V' : Finset x.V} {l l' : D11.Names x}
    {bs bs' : Bits} {f f' : x.V → Bits} {s : Code d}
    (ha : D11.frame p x u U V l bs f = some s)
    (hb : D11.frame p x u U' V' l' bs' f' = some s) : l ⊆ l' := by
  unfold D11.frame at ha hb
  obtain ⟨w,hw,he⟩ := Option.bind_eq_some_iff.mp ha
  obtain ⟨w',_,he'⟩ := Option.bind_eq_some_iff.mp hb
  let vs := fun w => (AH.decode x.P u w).dedup
  have h₁ : D10.contour x u ((vs w).flatMap (sectionBits ∘ plate x U V l) ++
      (bs ++ (vs w).flatMap f)) w = s := by
    rw [← List.append_assoc]; exact Option.some.inj he
  have h₂ : D10.contour x u ((vs w').flatMap (sectionBits ∘ plate x U' V' l') ++
      (bs' ++ (vs w').flatMap f')) w' = s := by
    rw [← List.append_assoc]; exact Option.some.inj he'
  obtain ⟨hh,rfl⟩ := contour_inj x u (h₁.trans h₂.symm)
  rintro ⟨v,e⟩ h
  have hv : v ∈ vs w := by
    unfold D11.planWalk at hw
    apply List.mem_dedup.mpr
    apply List.mem_toFinset.mp
    exact (of_decide_eq_true (List.mem_filter.mp (List.argmin_mem hw)).2).2.1
      (mem_union_right _ (by exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,h,rfl⟩)))
  rw [← plate_mem x U V] at h
  rw [← plate_mem x U' V',← sections_eq x _ _ _ hh _ hv]
  exact h

variable (w : Word d x.t) (g : D11.Context x) (s : Code d)

private theorem neg_sub (r t : D11.Record L p x)
    (hr : r ∈ D11.matching L p x w g s) (ht : t ∈ D11.matching L p x w g s) :
    r.neg ⊆ t.neg := by
  classical
  have ha : D11.matchesReport L p x w g s r := of_decide_eq_true (List.mem_filter.mp hr).2
  have hb : D11.matchesReport L p x w g s t := of_decide_eq_true (List.mem_filter.mp ht).2
  have h₁ := ha.2.2.2.2
  have h₂ := hb.2.2.2.2
  simp only [D11.recordCode,ha.1,ha.2.1,hb.1] at h₁ h₂
  have h := frame_sub p x g.site h₁ h₂
  intro a hy
  have hm := h (List.mem_append_left _ (List.mem_append_left _
    (List.mem_map.mpr ⟨a,Finset.mem_toList.mpr hy,rfl⟩)))
  simp only [List.mem_append,List.mem_map,Finset.mem_toList,Prod.mk.injEq,
    reduceCtorEq,false_and,and_false,exists_false,or_false] at hm
  obtain ⟨b,hb',hv,he⟩ := hm
  exact (show b = a from Subtype.ext (Prod.ext hv (signs_inj he.2))) ▸ hb'

/-- The signs can be summed once for every occurrence of the placement,
even when its projection appears several times. -/
theorem neg_eq (r t : D11.Record L p x) (hr : r ∈ D11.matching L p x w g s)
    (ht : t ∈ D11.matching L p x w g s) : r.neg = t.neg :=
  Finset.Subset.antisymm (neg_sub L p x w g s r t hr ht) (neg_sub L p x w g s t r ht hr)


open Classical in
private def rows (c : D11.Parts x) (l : List (D11.Signs L p x)) :
    List (D11.Record L p x) :=
  (l.filterMap fun F =>
    if D11.connected (D11.footprints L p x w c F) then some ⟨c,F⟩ else none).filter
    fun r => decide (D11.matchesReport L p x w g s r)

private theorem mem_rows {c : D11.Parts x} {l : List (D11.Signs L p x)}
    {r : D11.Record L p x} (h : r ∈ rows L p x w g s c l) :
    r.parts = c ∧ r.neg ∈ l := by
  obtain ⟨F,hF,he⟩ := List.mem_filterMap.mp (List.mem_filter.mp h).1
  split at he
  · cases he; exact ⟨rfl,hF⟩
  · contradiction

private theorem rows_sub (c : D11.Parts x) (l : List (D11.Signs L p x)) (hn : l.Nodup)
    (hs : ∀ r ∈ rows L p x w g s c l, r ∈ D11.matching L p x w g s) :
    ((rows L p x w g s c l).map D11.Record.parts).Sublist [c] := by
  classical
  induction l with
  | nil => simp [rows]
  | cons a l ih =>
    have hnd := List.nodup_cons.mp hn
    have he : rows L p x w g s c (a::l) =
        (if D11.connected (D11.footprints L p x w c a) ∧
            D11.matchesReport L p x w g s ⟨c,a⟩ then [⟨c,a⟩] else []) ++
        rows L p x w g s c l := by
      by_cases h : D11.connected (D11.footprints L p x w c a)
      · by_cases h' : D11.matchesReport L p x w g s ⟨c,a⟩ <;> simp [rows,h,h']
      · simp [rows,h]
    rw [he] at hs ⊢
    split <;> rename_i ht <;> simp only [ht,↓reduceIte] at hs
    · have he' : rows L p x w g s c l = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro r hr
        have heq : a = r.neg := neg_eq L p x w g s ⟨c,a⟩ r (hs _ (by simp)) (hs _ (by simp [hr]))
        exact hnd.1 (heq.symm ▸ (mem_rows L p x w g s hr).2)
      simp [he']
    · exact ih hnd.2 (by simpa using hs)

theorem parts_sublist :
    ((D11.matching L p x w g s).map D11.Record.parts).Sublist (recorded L p x w) := by
  let f := fun c => rows L p x w g s c (D11.subsets L p x w c).toList
  have he : D11.matching L p x w g s = (recorded L p x w).flatMap f := by
    rw [D11.matching,D11.records,List.filter_flatMap]
    rfl
  rw [he,List.map_flatMap]
  have h (c : D11.Parts x) (hc : c ∈ recorded L p x w) :
      ((f c).map D11.Record.parts).Sublist [c] := by
    apply rows_sub L p x w g s c _ (nodup_toList _)
    intro r hr
    rw [he]
    exact List.mem_flatMap.mpr ⟨c,hc,hr⟩
  simpa only [Function.comp_def,List.flatMap_singleton'] using
    List.Sublist.flatMap_right (recorded L p x w) h

end CritFPTAS.CA1V2J.P25
end
