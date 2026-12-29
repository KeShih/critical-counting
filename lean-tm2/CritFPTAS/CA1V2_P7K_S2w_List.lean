import CritFPTAS.CA1V2_D4

/-!
# P7K Step 2, generic list lemmas

Membership in `D4.product` as `List.Forall₂`, the number of distinct elements of a
product with a prescribed image, and the regrouping of a product by a key.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S2w
open Finset

theorem mem_product {α : Type} : ∀ {ls : List (List α)} {u : List α},
    u ∈ D4.product ls ↔ List.Forall₂ (fun a l => a ∈ l) u ls
  | [], u => by
    simp only [D4.product, List.mem_singleton, List.forall₂_nil_right_iff]
  | l :: ls, u => by
    rw [D4.product, List.mem_flatMap]
    constructor
    · rintro ⟨a, ha, hu⟩
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
      exact List.Forall₂.cons ha (mem_product.mp hv)
    · intro h
      cases h with
      | cons ha hv => exact ⟨_, ha, List.mem_map.mpr ⟨_, mem_product.mpr hv, rfl⟩⟩

theorem exists_of_forall₂ {α β : Type} {R : α → β → Prop} :
    ∀ {u : List α} {ls : List β}, List.Forall₂ R u ls → ∀ a ∈ u, ∃ l ∈ ls, R a l
  | [], [], _, a, ha => by simp at ha
  | b :: u, l :: ls, List.Forall₂.cons hb h, a, ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨l, List.mem_cons_self, hb⟩
    · obtain ⟨l', hl', hr⟩ := exists_of_forall₂ h a ha
      exact ⟨l', List.mem_cons_of_mem _ hl', hr⟩

theorem product_length_eq {α : Type} {ls : List (List α)} {u : List α}
    (h : u ∈ D4.product ls) : u.length = ls.length :=
  (mem_product.mp h).length_eq

/-- The distinct elements of a product with a prescribed image under `f`. -/
theorem card_filter_product {α β : Type} [DecidableEq α] [DecidableEq β] (f : α → β) :
    ∀ (ls : List (List α)) (t : List β), t.length = ls.length →
      ((D4.product ls).filter fun u => decide (u.map f = t)).toFinset.card =
        (List.zipWith (fun l b => (l.filter fun a => decide (f a = b)).toFinset.card) ls t).prod
  | [], [], _ => by simp [D4.product]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | l :: ls, b :: t, h => by
    have ih := card_filter_product f ls t (by simpa using h)
    rw [List.zipWith_cons_cons, List.prod_cons, ← ih, ← Finset.card_product]
    have hinj : Function.Injective (fun p : α × List α => p.1 :: p.2) := by
      rintro ⟨a, u⟩ ⟨a', u'⟩ hp
      simp only [List.cons.injEq] at hp
      rw [hp.1, hp.2]
    rw [← Finset.card_image_of_injective _ hinj]
    congr 1
    ext v
    simp only [D4.product, List.mem_toFinset, List.mem_filter, List.mem_flatMap, List.mem_map,
      decide_eq_true_eq, Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨⟨a, ha, u, hu, rfl⟩, hm⟩
      simp only [List.map_cons, List.cons.injEq] at hm
      exact ⟨a, u, ⟨⟨ha, hm.1⟩, hu, hm.2⟩, rfl⟩
    · rintro ⟨a, u, ⟨⟨ha, hfa⟩, hu, hmu⟩, rfl⟩
      exact ⟨⟨a, ha, u, hu, rfl⟩, by simp [hfa, hmu]⟩

theorem zipWith_map_right {α β γ δ : Type} (φ : α → γ → δ) (g : β → γ) :
    ∀ (ls : List α) (u : List β), List.zipWith φ ls (u.map g) = List.zipWith (fun a b => φ a (g b)) ls u
  | [], _ => by simp
  | _ :: _, [] => by simp
  | a :: ls, b :: u => by
    simp only [List.map_cons, List.zipWith_cons_cons, zipWith_map_right φ g ls u]

theorem zipWith_map_left {α β γ δ : Type} (φ : γ → β → δ) (g : α → γ) :
    ∀ (ls : List α) (u : List β), List.zipWith φ (ls.map g) u = List.zipWith (fun a b => φ (g a) b) ls u
  | [], _ => by simp
  | _ :: _, [] => by simp
  | a :: ls, b :: u => by
    simp only [List.map_cons, List.zipWith_cons_cons, zipWith_map_left φ g ls u]

/-- A `zipWith` whose value does not depend on a related second argument. -/
theorem zipWith_eq_map_of_forall₂ {α β δ : Type} {R : β → α → Prop} (φ : α → β → δ) (ψ : α → δ)
    (hφ : ∀ a b, R b a → φ a b = ψ a) :
    ∀ {ls : List α} {u : List β}, List.Forall₂ R u ls → List.zipWith φ ls u = ls.map ψ
  | [], [], _ => rfl
  | a :: ls, b :: u, List.Forall₂.cons hab h => by
    rw [List.zipWith_cons_cons, List.map_cons, hφ a b hab, zipWith_eq_map_of_forall₂ φ ψ hφ h]

/-- A product over a list regrouped by a key with values in a fintype. -/
theorem prod_map_eq_prod_pow {α κ : Type} [Fintype κ] [DecidableEq κ] (key : α → Option κ)
    (g : κ → ℕ) : ∀ l : List α,
    (l.map fun a => match key a with | some k => g k | none => 1).prod =
      ∏ k : κ, g k ^ (l.countP fun a => decide (key a = some k))
  | [] => by simp
  | a :: l => by
    rw [List.map_cons, List.prod_cons, prod_map_eq_prod_pow key g l]
    simp only [List.countP_cons]
    rw [show (∏ k : κ, g k ^ ((l.countP fun a => decide (key a = some k)) +
        if decide (key a = some k) = true then 1 else 0)) =
        (∏ k : κ, g k ^ (l.countP fun a => decide (key a = some k))) *
          ∏ k : κ, g k ^ (if decide (key a = some k) = true then 1 else 0) by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun k _ => pow_add _ _ _]
    rw [mul_comm]
    congr 1
    cases hk : key a with
    | none => simp
    | some k₀ =>
      simp only
      rw [Finset.prod_eq_single k₀]
      · simp
      · intro k _ hne
        have : ¬ (some k₀ = some k) := fun h => hne (Option.some.inj h).symm
        simp [this]
      · intro h; exact absurd (Finset.mem_univ k₀) h

/-- A sum over a list in which only the entry with a given key survives. -/
theorem sum_eq_of_key_nodup {α : Type} (key : α → ℕ) (g : α → ℕ) :
    ∀ {l : List α} {a : α}, (l.map key).Nodup → a ∈ l → (∀ b ∈ l, key b ≠ key a → g b = 0) →
      (l.map g).sum = g a
  | [], _, _, ha, _ => by simp at ha
  | b :: l, a, hn, ha, hz => by
    rw [List.map_cons, List.nodup_cons] at hn
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp ha with rfl | ha'
    · have : (l.map g).sum = 0 := by
        apply List.sum_eq_zero
        intro y hy
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hy
        exact hz c (List.mem_cons_of_mem _ hc) (fun he => hn.1 (List.mem_map.mpr ⟨c, hc, he⟩))
      rw [this, add_zero]
    · have hb : key b ≠ key a := fun he => hn.1 (he ▸ List.mem_map.mpr ⟨a, ha', rfl⟩)
      rw [hz b List.mem_cons_self hb, zero_add]
      exact sum_eq_of_key_nodup key g hn.2 ha' (fun c hc => hz c (List.mem_cons_of_mem _ hc))

end CritFPTAS.CA1V2J.P7K.S2w
