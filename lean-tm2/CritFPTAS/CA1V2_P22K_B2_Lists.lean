import CritFPTAS.CA1V2_D4

/-!
# CA-1 v2, P22K B2. Sums over products of rows

Generic identities for `D4.product`, used to regroup the schedule sum of `Run.schedules`:

* `sum_product_cons`, `sum_product_prod`: one row at a time, and products of row sums;
* `sum_split`: sum first over the choices in a class of rows (the record rows), then over
  the remaining rows with those choices fixed (`fixRows`);
* `sum_product_filter`: rows may be filtered by any predicate whose failure kills the summand;
* `sum_factor`: a Fubini identity. If every row factorizes over a finite index set, then the
  whole sum of a product of index-wise functions of the projected schedule factorizes.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.B2
open Finset

section Generic
variable {α β ι M : Type}

theorem sum_product_nil [AddCommMonoid M] (F : List α → M) :
    ((D4.product ([] : List (List α))).map F).sum = F [] := by
  simp [D4.product]

theorem sum_product_cons [AddCommMonoid M] (r : List α) (rs : List (List α)) (F : List α → M) :
    ((D4.product (r :: rs)).map F).sum =
      (r.map fun a => ((D4.product rs).map fun es => F (a :: es)).sum).sum := by
  rw [D4.product, List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  simp only [Function.comp_apply, List.map_map]
  rfl

theorem sum_comm_list [AddCommMonoid M] (l₁ : List α) (l₂ : List β) (f : α → β → M) :
    (l₁.map fun a => (l₂.map fun b => f a b).sum).sum =
      (l₂.map fun b => (l₁.map fun a => f a b).sum).sum := by
  induction l₁ with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [← List.sum_map_add]

/-- Sum of a product of per-element weights is the product of row sums. -/
theorem sum_product_prod [CommSemiring M] (rs : List (List α)) (f : α → M) :
    ((D4.product rs).map fun es => (es.map f).prod).sum = (rs.map fun r => (r.map f).sum).prod := by
  induction rs with
  | nil => simp [D4.product]
  | cons r rs ih =>
    rw [sum_product_cons, List.map_cons, List.prod_cons, ← ih, ← List.sum_map_mul_right]
    apply congrArg List.sum
    apply List.map_congr_left
    intro a _
    simp only [List.map_cons, List.prod_cons, List.sum_map_mul_left]

/-- Replace each row of class `P` by the singleton of the corresponding entry of `R`. -/
def fixRows (P : List α → Bool) : List (List α) → List α → List (List α)
  | [], _ => []
  | r :: rs, R =>
    if P r then
      match R with
      | [] => [] :: fixRows P rs []
      | a :: R' => [a] :: fixRows P rs R'
    else r :: fixRows P rs R

/-- Sum first over the choices made in the rows of class `P`. -/
theorem sum_split [AddCommMonoid M] (P : List α → Bool) (rs : List (List α)) (F : List α → M) :
    ((D4.product rs).map F).sum =
      ((D4.product (rs.filter P)).map fun R => ((D4.product (fixRows P rs R)).map F).sum).sum := by
  induction rs generalizing F with
  | nil => simp [D4.product, fixRows]
  | cons r rs ih =>
    by_cases hp : P r = true
    · rw [List.filter_cons_of_pos hp, sum_product_cons, sum_product_cons]
      apply congrArg List.sum
      apply List.map_congr_left
      intro a _
      rw [ih]
      apply congrArg List.sum
      apply List.map_congr_left
      intro R _
      simp only [fixRows, hp, if_true]
      rw [sum_product_cons, List.map_singleton, List.sum_singleton]
    · rw [List.filter_cons_of_neg hp, sum_product_cons]
      simp only [ih]
      rw [sum_comm_list]
      apply congrArg List.sum
      apply List.map_congr_left
      intro R _
      simp only [fixRows, hp, Bool.false_eq_true, if_false]
      rw [sum_product_cons]

/-- Entries whose failure kills the summand may be removed from every row. -/
theorem sum_product_filter [AddCommMonoid M] (rs : List (List α)) (Q : α → Bool)
    (F : List α → M) (hF : ∀ es, (∃ a ∈ es, Q a = false) → F es = 0) :
    ((D4.product rs).map F).sum = ((D4.product (rs.map (List.filter Q))).map F).sum := by
  induction rs generalizing F with
  | nil => rfl
  | cons r rs ih =>
    rw [List.map_cons, sum_product_cons, sum_product_cons]
    have h1 : ∀ a ∈ r, Q a = false →
        ((D4.product rs).map fun es => F (a :: es)).sum = 0 := by
      intro a _ ha
      apply List.sum_eq_zero
      intro z hz
      obtain ⟨es, _, rfl⟩ := List.mem_map.mp hz
      exact hF _ ⟨a, List.mem_cons_self, ha⟩
    have h2 : (r.map fun a => ((D4.product rs).map fun es => F (a :: es)).sum).sum =
        ((r.filter Q).map fun a => ((D4.product rs).map fun es => F (a :: es)).sum).sum := by
      clear ih
      induction r with
      | nil => rfl
      | cons b r ihr =>
        have ihr' := ihr (fun a ha => h1 a (List.mem_cons_of_mem _ ha))
        by_cases hb : Q b = true
        · rw [List.filter_cons_of_pos hb, List.map_cons, List.map_cons, List.sum_cons,
            List.sum_cons, ihr']
        · rw [List.filter_cons_of_neg hb, List.map_cons, List.sum_cons, ihr',
            h1 b List.mem_cons_self (by simpa using hb), zero_add]
    rw [h2]
    apply congrArg List.sum
    apply List.map_congr_left
    intro a ha
    have hq : Q a = true := (List.mem_filter.mp ha).2
    exact ih (fun es => F (a :: es)) fun es ⟨z, hz, hq'⟩ =>
      hF _ ⟨z, List.mem_cons_of_mem _ hz, hq'⟩

/-- **Fubini over factorizing rows.** Each row comes with weighted option lists indexed by `D`;
the row sum of any product of index-wise functions of the projections factorizes. Then the
schedule sum of a weighted product of index-wise functions of the projected schedules
factorizes. -/
theorem sum_factor [CommSemiring M] (D : Finset ι) (π : ι → α → β) (w : α → M)
    (rs : List (List α × (ι → List (β × M))))
    (hrow : ∀ ro ∈ rs, ∀ g : ι → β → M,
      (ro.1.map fun e => w e * ∏ j ∈ D, g j (π j e)).sum =
        ∏ j ∈ D, ((ro.2 j).map fun y => y.2 * g j y.1).sum)
    (H : ι → List β → M) :
    ((D4.product (rs.map Prod.fst)).map fun es =>
        (es.map w).prod * ∏ j ∈ D, H j (es.map (π j))).sum =
      ∏ j ∈ D, ((D4.product (rs.map fun ro => ro.2 j)).map fun ys =>
        (ys.map Prod.snd).prod * H j (ys.map Prod.fst)).sum := by
  induction rs generalizing H with
  | nil => simp [D4.product]
  | cons ro rs ih =>
    rw [List.map_cons, sum_product_cons]
    have step : ∀ e : α,
        ((D4.product (rs.map Prod.fst)).map fun es =>
          ((e :: es).map w).prod * ∏ j ∈ D, H j ((e :: es).map (π j))).sum =
        w e * ∏ j ∈ D, ((D4.product (rs.map fun ro => ro.2 j)).map fun ys =>
          (ys.map Prod.snd).prod * H j (π j e :: ys.map Prod.fst)).sum := by
      intro e
      have h := ih (fun r hr g => hrow r (List.mem_cons_of_mem _ hr) g)
        (fun i => fun ys => H i (π i e :: ys))
      simp only [List.map_cons, List.prod_cons] at h ⊢
      rw [← h, ← List.sum_map_mul_left]
      apply congrArg List.sum
      apply List.map_congr_left
      intro es _
      ring
    simp only [step]
    have hr := hrow ro List.mem_cons_self (fun j b =>
      ((D4.product (rs.map fun ro => ro.2 j)).map fun ys =>
        (ys.map Prod.snd).prod * H j (b :: ys.map Prod.fst)).sum)
    rw [hr]
    apply Finset.prod_congr rfl
    intro j _
    rw [List.map_cons, sum_product_cons]
    apply congrArg List.sum
    apply List.map_congr_left
    intro y _
    rw [← List.sum_map_mul_left]
    apply congrArg List.sum
    apply List.map_congr_left
    intro ys _
    simp only [List.map_cons, List.prod_cons]
    ring

theorem mem_product_mem {rs : List (List α)} {es : List α} (h : es ∈ D4.product rs) :
    ∀ a ∈ es, ∃ r ∈ rs, a ∈ r := by
  induction rs generalizing es with
  | nil =>
    rw [List.mem_singleton.mp h]
    intro a ha
    contradiction
  | cons r rs ih =>
    obtain ⟨b, hb, h'⟩ := List.mem_flatMap.mp h
    obtain ⟨es', hes', rfl⟩ := List.mem_map.mp h'
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨r, List.mem_cons_self, hb⟩
    · obtain ⟨r', hr', ha'⟩ := ih hes' a ha
      exact ⟨r', List.mem_cons_of_mem _ hr', ha'⟩

/-- A schedule of the fixed rows is the fixed choice followed, up to order, by a choice in
the remaining rows. -/
theorem fix_perm (P : List α → Bool) (rs : List (List α)) (R : List α)
    (hR : R ∈ D4.product (rs.filter P)) (es : List α) (hes : es ∈ D4.product (fixRows P rs R)) :
    ∃ A ∈ D4.product (rs.filter fun r => !P r), es.Perm (R ++ A) := by
  induction rs generalizing R es with
  | nil =>
    rw [List.filter_nil] at hR
    rw [List.mem_singleton.mp hR] at hes ⊢
    rw [List.mem_singleton.mp hes]
    exact ⟨[], List.mem_singleton_self _, List.Perm.refl _⟩
  | cons r rs ih =>
    by_cases hp : P r = true
    · rw [List.filter_cons_of_pos hp] at hR
      obtain ⟨a, ha, hR1⟩ := List.mem_flatMap.mp hR
      obtain ⟨R', hR2, rfl⟩ := List.mem_map.mp hR1
      simp only [fixRows, hp, if_true] at hes
      obtain ⟨b, hb, hes1⟩ := List.mem_flatMap.mp hes
      obtain rfl := List.mem_singleton.mp hb
      obtain ⟨es', hes2, rfl⟩ := List.mem_map.mp hes1
      obtain ⟨A, hA, hperm⟩ := ih R' hR2 es' hes2
      refine ⟨A, ?_, ?_⟩
      · rwa [List.filter_cons_of_neg (by simp [hp])]
      · exact List.Perm.cons _ hperm
    · rw [List.filter_cons_of_neg hp] at hR
      simp only [fixRows, hp, Bool.false_eq_true, if_false] at hes
      obtain ⟨b, hb, hes1⟩ := List.mem_flatMap.mp hes
      obtain ⟨es', hes2, rfl⟩ := List.mem_map.mp hes1
      obtain ⟨A, hA, hperm⟩ := ih R hR es' hes2
      refine ⟨b :: A, ?_, ?_⟩
      · rw [List.filter_cons_of_pos (by simpa using hp)]
        exact List.mem_flatMap.mpr ⟨b, hb, List.mem_map.mpr ⟨A, hA, rfl⟩⟩
      · exact ((List.Perm.cons b hperm).trans List.perm_middle.symm)

/-- The fixed rows are the singletons of the fixed choice and, up to order, the other rows. -/
theorem fixRows_perm (P : List α → Bool) (rs : List (List α)) (R : List α)
    (hR : R ∈ D4.product (rs.filter P)) :
    (fixRows P rs R).Perm (R.map (fun a => [a]) ++ rs.filter fun r => !P r) := by
  induction rs generalizing R with
  | nil =>
    rw [List.filter_nil] at hR
    rw [List.mem_singleton.mp hR]
    simp [fixRows]
  | cons r rs ih =>
    by_cases hp : P r = true
    · rw [List.filter_cons_of_pos hp] at hR
      obtain ⟨a, _, hR1⟩ := List.mem_flatMap.mp hR
      obtain ⟨R', hR2, rfl⟩ := List.mem_map.mp hR1
      simp only [fixRows, hp, if_true, List.map_cons, List.cons_append]
      rw [List.filter_cons_of_neg (by simp [hp])]
      exact List.Perm.cons _ (ih R' hR2)
    · rw [List.filter_cons_of_neg hp] at hR
      simp only [fixRows, hp, Bool.false_eq_true, if_false]
      rw [List.filter_cons_of_pos (by simpa using hp)]
      exact (List.Perm.cons r (ih R hR)).trans List.perm_middle.symm

theorem sum_filter_of_zero [AddCommMonoid M] (r : List α) (Q : α → Bool) (G : α → M)
    (h : ∀ a ∈ r, Q a = false → G a = 0) : (r.map G).sum = ((r.filter Q).map G).sum := by
  induction r with
  | nil => rfl
  | cons b r ihr =>
    have ihr' := ihr (fun a ha => h a (List.mem_cons_of_mem _ ha))
    by_cases hb : Q b = true
    · rw [List.filter_cons_of_pos hb, List.map_cons, List.map_cons, List.sum_cons,
        List.sum_cons, ihr']
    · rw [List.filter_cons_of_neg hb, List.map_cons, List.sum_cons, ihr',
        h b List.mem_cons_self (by simpa using hb), zero_add]

/-- `sum_product_filter` with the vanishing hypothesis only on the schedules of `rs`. -/
theorem sum_product_filter_mem [AddCommMonoid M] (rs : List (List α)) (Q : α → Bool)
    (F : List α → M) (hF : ∀ es ∈ D4.product rs, (∃ a ∈ es, Q a = false) → F es = 0) :
    ((D4.product rs).map F).sum = ((D4.product (rs.map (List.filter Q))).map F).sum := by
  induction rs generalizing F with
  | nil => rfl
  | cons r rs ih =>
    rw [List.map_cons, sum_product_cons, sum_product_cons]
    have hmem : ∀ a ∈ r, ∀ es ∈ D4.product rs, a :: es ∈ D4.product (r :: rs) := by
      intro a ha es hes
      exact List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨es, hes, rfl⟩⟩
    rw [sum_filter_of_zero r Q _ (fun a ha hq => by
      apply List.sum_eq_zero
      intro z hz
      obtain ⟨es, hes, rfl⟩ := List.mem_map.mp hz
      exact hF _ (hmem a ha es hes) ⟨a, List.mem_cons_self, hq⟩)]
    apply congrArg List.sum
    apply List.map_congr_left
    intro a ha
    have har : a ∈ r := (List.mem_filter.mp ha).1
    exact ih (fun es => F (a :: es)) fun es hes ⟨z, hz, hq'⟩ =>
      hF _ (hmem a har es hes) ⟨z, List.mem_cons_of_mem _ hz, hq'⟩

end Generic

#print axioms sum_split
#print axioms sum_product_filter
#print axioms sum_product_prod
#print axioms sum_factor
#print axioms fix_perm
#print axioms fixRows_perm

end CritFPTAS.CA1V2J.P22.K.B2
end
