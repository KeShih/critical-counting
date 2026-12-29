import CritFPTAS.CA1V2_P16K_I
import CritFPTAS.CA1V2_P16_alt_agy_W2Split

/-!
# P16K-P1 (p16k-P1). Links, link components and their invariance

Part-level form of the frozen `P16K.Linked` (`LinkP`), the link components of a placement list
(`Rch`, `cfp`, `comps`, `selT`), and the facts used by the (P1b) decomposition:

* `linked_iff`: `Linked c₁ c₂ ↔ ∃ I ∈ c₁, ∃ J ∈ c₂, LinkP I J`.
* `linked_congr`, `linkConnected_of_forall₂`, `isComp_of_forall₂`: invariance under
  `altAgy.PartEquiv` (elementwise, `List.Forall₂`).
* `comp_linkConnected`, `comp_not_linked`, `comp_not_isOpt` (from `PureReq`),
  `footprint_comp`, `comps_disjoint`, `selT_unique`: the components partition a placement into
  pairwise unlinked, link-connected pieces.

No `sorry`, no new axioms.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K.P1
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16
open CritFPTAS.CA1V2J.P16.altAgy
open Classical

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

/-! ## 1. General list lemmas -/

section Lists

theorem forall₂_filter {α β : Type*} {R : α → β → Prop} {P : α → Bool} {P' : β → Bool}
    {l₁ : List α} {l₂ : List β} (h : List.Forall₂ R l₁ l₂) (hP : ∀ a b, R a b → P a = P' b) :
    List.Forall₂ R (l₁.filter P) (l₂.filter P') := by
  induction h with
  | nil => exact .nil
  | @cons a b l₁ l₂ hab _ ih =>
    by_cases ha : P a = true
    · have hb : P' b = true := (hP a b hab) ▸ ha
      rw [List.filter_cons_of_pos ha, List.filter_cons_of_pos hb]
      exact .cons hab ih
    · have hb : ¬ P' b = true := fun hb => ha ((hP a b hab).trans hb)
      rw [List.filter_cons_of_neg ha, List.filter_cons_of_neg hb]
      exact ih

theorem forall₂_perm {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ l₂' : List β}
    (h : List.Forall₂ R l₁ l₂) (hp : l₂.Perm l₂') :
    ∃ l₁', l₁.Perm l₁' ∧ List.Forall₂ R l₁' l₂' := by
  induction hp generalizing l₁ with
  | nil => exact ⟨l₁, .refl _, h⟩
  | cons b _ ih =>
    cases h with
    | cons hab ht =>
      obtain ⟨l', hp', hf'⟩ := ih ht
      exact ⟨_, hp'.cons _, .cons hab hf'⟩
  | swap b b' l =>
    cases h with
    | cons h1 ht =>
      cases ht with
      | cons h2 ht' =>
        exact ⟨_, .swap _ _ _, .cons h2 (.cons h1 ht')⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨l', hp', hf'⟩ := ih₁ h
    obtain ⟨l'', hp'', hf''⟩ := ih₂ hf'
    exact ⟨l'', hp'.trans hp'', hf''⟩

theorem forall₂_trans {α β γ : Type*} {R : α → β → Prop} {S : β → γ → Prop}
    {T : α → γ → Prop} (hRST : ∀ a b c, R a b → S b c → T a c) {l₁ : List α} {l₂ : List β}
    {l₃ : List γ} (h₁ : List.Forall₂ R l₁ l₂) (h₂ : List.Forall₂ S l₂ l₃) :
    List.Forall₂ T l₁ l₃ := by
  induction h₁ generalizing l₃ with
  | nil => cases h₂; exact .nil
  | cons hab _ ih =>
    cases h₂ with
    | cons hbc ht => exact .cons (hRST _ _ _ hab hbc) (ih ht)

theorem forall₂_symm' {α : Type*} {R : α → α → Prop} (hR : ∀ a b, R a b → R b a)
    {l₁ l₂ : List α} (h : List.Forall₂ R l₁ l₂) : List.Forall₂ R l₂ l₁ := by
  induction h with
  | nil => exact .nil
  | cons hab _ ih => exact .cons (hR _ _ hab) ih

theorem forall₂_mem_left' {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {a : α} (ha : a ∈ l₁) : ∃ b ∈ l₂, R a b := by
  induction h with
  | nil => cases ha
  | @cons x y xs ys hxy _ ih =>
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact ⟨y, List.mem_cons_self, hxy⟩
    · obtain ⟨b, hb, hab⟩ := ih ha'
      exact ⟨b, List.mem_cons_of_mem _ hb, hab⟩

theorem forall₂_mem_right' {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {b : β} (hb : b ∈ l₂) : ∃ a ∈ l₁, R a b := by
  induction h with
  | nil => cases hb
  | @cons x y xs ys hxy _ ih =>
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact ⟨x, List.mem_cons_self, hxy⟩
    · obtain ⟨a, ha, hab⟩ := ih hb'
      exact ⟨a, List.mem_cons_of_mem _ ha, hab⟩

end Lists

/-! ## 2. Part-level links -/

section Links
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (x : Instc d)
  (w : Word d x.t)

local notation "L₀" => (plan hd Q ε h)

/-- Part-level link: overlapping Site' supports, or a reading relation either way. -/
def LinkP (I J : Part d x.t) : Prop :=
  ¬ Disjoint (sites' L₀ x I) (sites' L₀ x J) ∨
    Reads hd Q ε h x w [I] [J] ∨ Reads hd Q ε h x w [J] [I]

theorem linkP_symm {I J : Part d x.t} (hIJ : LinkP hd Q ε h x w I J) :
    LinkP hd Q ε h x w J I := by
  rcases hIJ with h1 | h2 | h3
  · exact Or.inl fun hd' => h1 hd'.symm
  · exact Or.inr (Or.inr h2)
  · exact Or.inr (Or.inl h3)

theorem linkP_refl (I : Part d x.t) : LinkP hd Q ε h x w I I := by
  refine Or.inl fun hdj => ?_
  obtain ⟨s, hs⟩ := sites'_nonempty L₀ x I
  exact disjoint_left.mp hdj hs hs

theorem mem_footprint' (c : List (Part d x.t)) (s : Site' x) :
    s ∈ footprint' L₀ x c ↔ ∃ I ∈ c, s ∈ sites' L₀ x I := by
  induction c with
  | nil => simp [footprint'_nil]
  | cons I c ih =>
    rw [footprint'_cons, mem_union, ih]
    simp only [List.mem_cons, exists_eq_or_imp]

theorem mem_ordered (c : List (Part d x.t)) (e : P7.Entry d) :
    e ∈ P7.ordered x c ↔ ∃ I ∈ c, e ∈ P7.ordered x [I] := by
  unfold P7.ordered
  simp only [List.mem_flatMap, List.flatMap_cons, List.flatMap_nil, List.append_nil]

theorem mem_deliveries (c : List (Part d x.t)) (lab : D8.Label x) :
    lab ∈ P7.deliveries x w c ↔ ∃ J ∈ c, lab ∈ P7.deliveries x w [J] := by
  unfold P7.deliveries
  simp only [Finset.mem_image, mem_sent_iff, List.mem_singleton, exists_eq_left]
  constructor
  · rintro ⟨n, ⟨J, hJ, hn⟩, rfl⟩
    exact ⟨J, hJ, n, hn, rfl⟩
  · rintro ⟨J, hJ, n, hn, rfl⟩
    exact ⟨n, ⟨J, hJ, hn⟩, rfl⟩

theorem reads_iff (c₁ c₂ : List (Part d x.t)) :
    Reads hd Q ε h x w c₁ c₂ ↔ ∃ I ∈ c₁, ∃ J ∈ c₂, Reads hd Q ε h x w [I] [J] := by
  unfold Reads
  constructor
  · rintro ⟨e, he, hz, zz, hzz, lab, hlab, hm⟩
    obtain ⟨I, hI, heI⟩ := (mem_ordered x c₁ e).mp he
    obtain ⟨J, hJ, hlJ⟩ := (mem_deliveries x w c₂ lab).mp hlab
    exact ⟨I, hI, J, hJ, e, heI, hz, zz, hzz, lab, hlJ, hm⟩
  · rintro ⟨I, hI, J, hJ, e, heI, hz, zz, hzz, lab, hlJ, hm⟩
    exact ⟨e, (mem_ordered x c₁ e).mpr ⟨I, hI, heI⟩, hz, zz, hzz, lab,
      (mem_deliveries x w c₂ lab).mpr ⟨J, hJ, hlJ⟩, hm⟩

theorem not_disjoint_footprint'_iff (c₁ c₂ : List (Part d x.t)) :
    ¬ Disjoint (footprint' L₀ x c₁) (footprint' L₀ x c₂) ↔
      ∃ I ∈ c₁, ∃ J ∈ c₂, ¬ Disjoint (sites' L₀ x I) (sites' L₀ x J) := by
  rw [not_disjoint_iff]
  constructor
  · rintro ⟨s, hs₁, hs₂⟩
    obtain ⟨I, hI, hsI⟩ := (mem_footprint' hd Q ε h x c₁ s).mp hs₁
    obtain ⟨J, hJ, hsJ⟩ := (mem_footprint' hd Q ε h x c₂ s).mp hs₂
    exact ⟨I, hI, J, hJ, not_disjoint_iff.mpr ⟨s, hsI, hsJ⟩⟩
  · rintro ⟨I, hI, J, hJ, hIJ⟩
    obtain ⟨s, hsI, hsJ⟩ := not_disjoint_iff.mp hIJ
    exact ⟨s, (mem_footprint' hd Q ε h x c₁ s).mpr ⟨I, hI, hsI⟩,
      (mem_footprint' hd Q ε h x c₂ s).mpr ⟨J, hJ, hsJ⟩⟩

/-- `Linked` is the existence of a part-level link across. -/
theorem linked_iff (c₁ c₂ : List (Part d x.t)) :
    Linked hd Q ε h x w c₁ c₂ ↔ ∃ I ∈ c₁, ∃ J ∈ c₂, LinkP hd Q ε h x w I J := by
  unfold Linked LinkP
  rw [not_disjoint_footprint'_iff, reads_iff, reads_iff]
  constructor
  · rintro (⟨I, hI, J, hJ, h1⟩ | ⟨I, hI, J, hJ, h2⟩ | ⟨J, hJ, I, hI, h3⟩)
    · exact ⟨I, hI, J, hJ, Or.inl h1⟩
    · exact ⟨I, hI, J, hJ, Or.inr (Or.inl h2)⟩
    · exact ⟨I, hI, J, hJ, Or.inr (Or.inr h3)⟩
  · rintro ⟨I, hI, J, hJ, h1 | h2 | h3⟩
    · exact Or.inl ⟨I, hI, J, hJ, h1⟩
    · exact Or.inr (Or.inl ⟨I, hI, J, hJ, h2⟩)
    · exact Or.inr (Or.inr ⟨J, hJ, I, hI, h3⟩)

variable (p : Par)

theorem reads_congr {c₁ c₁' c₂ c₂' : List (Part d x.t)}
    (h₁ : List.Forall₂ (altAgy.PartEquiv L₀ p x w) c₁ c₁')
    (h₂ : List.Forall₂ (altAgy.PartEquiv L₀ p x w) c₂ c₂') :
    Reads hd Q ε h x w c₁ c₂ ↔ Reads hd Q ε h x w c₁' c₂' := by
  unfold Reads
  rw [listForall2_ordered h₁, listForall2_deliveries h₂]

theorem linked_congr {c₁ c₁' c₂ c₂' : List (Part d x.t)}
    (h₁ : List.Forall₂ (altAgy.PartEquiv L₀ p x w) c₁ c₁')
    (h₂ : List.Forall₂ (altAgy.PartEquiv L₀ p x w) c₂ c₂') :
    Linked hd Q ε h x w c₁ c₂ ↔ Linked hd Q ε h x w c₁' c₂' := by
  unfold Linked
  rw [listForall2_footprint' h₁, listForall2_footprint' h₂, reads_congr hd Q ε h x w p h₁ h₂,
    reads_congr hd Q ε h x w p h₂ h₁]

theorem linkP_congr {I I' J J' : Part d x.t} (hI : altAgy.PartEquiv L₀ p x w I I')
    (hJ : altAgy.PartEquiv L₀ p x w J J') :
    LinkP hd Q ε h x w I J ↔ LinkP hd Q ε h x w I' J' := by
  unfold LinkP
  rw [hI.sites'_eq, hJ.sites'_eq,
    reads_congr hd Q ε h x w p (.cons hI .nil) (.cons hJ .nil),
    reads_congr hd Q ε h x w p (.cons hJ .nil) (.cons hI .nil)]

theorem linkConnected_of_forall₂ {γ y : List (Part d x.t)}
    (hf : List.Forall₂ (altAgy.PartEquiv L₀ p x w) γ y)
    (hc : LinkConnected hd Q ε h x w γ) : LinkConnected hd Q ε h x w y := by
  intro y₁ y₂ hp hy₁ hy₂
  obtain ⟨γ', hγ', hf'⟩ := forall₂_perm hf hp
  have h1 := List.forall₂_take_append γ' y₁ y₂ hf'
  have h2 := List.forall₂_drop_append γ' y₁ y₂ hf'
  have hsplit : γ.Perm (γ'.take y₁.length ++ γ'.drop y₁.length) := by
    rw [List.take_append_drop]; exact hγ'
  have hne₁ : γ'.take y₁.length ≠ [] := by
    intro he
    rw [he] at h1
    exact hy₁ (List.forall₂_nil_left_iff.mp h1)
  have hne₂ : γ'.drop y₁.length ≠ [] := by
    intro he
    rw [he] at h2
    exact hy₂ (List.forall₂_nil_left_iff.mp h2)
  exact (linked_congr hd Q ε h x w p h1 h2).mp (hc _ _ hsplit hne₁ hne₂)

theorem isComp_of_forall₂ {γ y : List (Part d x.t)}
    (hf : List.Forall₂ (altAgy.PartEquiv L₀ p x w) γ y)
    (hc : IsComp hd Q ε h p x w γ) : IsComp hd Q ε h p x w y := by
  obtain ⟨hne, hno, hlc⟩ := hc
  refine ⟨?_, ?_, linkConnected_of_forall₂ hd Q ε h x w p hf hlc⟩
  · intro hy
    rw [hy] at hf
    exact hne (List.forall₂_nil_right_iff.mp hf)
  · intro hy
    exact hno ((W2.isOpt_of_forall2_sites hf).mpr hy)

end Links

/-! ## 3. Link components of a placement list -/

section Comps
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (x : Instc d)
  (w : Word d x.t)

local notation "L₀" => (plan hd Q ε h)

/-- Adjacency inside `c`. -/
def Adj (c : List (Part d x.t)) (A B : Part d x.t) : Prop :=
  A ∈ c ∧ B ∈ c ∧ LinkP hd Q ε h x w A B

/-- Link reachability inside `c`. -/
def Rch (c : List (Part d x.t)) : Part d x.t → Part d x.t → Prop :=
  Relation.ReflTransGen (Adj hd Q ε h x w c)

/-- Selection of the parts with time sites inside `T`. -/
def selT (T : Finset (Fin (x.t + 1))) (I : Part d x.t) : Bool :=
  decide (Fibre.sites L₀ I ⊆ T)

/-- Time footprint of the link component of `I` in `c`. -/
def cfp (c : List (Part d x.t)) (I : Part d x.t) : Finset (Fin (x.t + 1)) :=
  Fibre.footprint L₀ (c.filter fun J => decide (Rch hd Q ε h x w c I J))

/-- The time footprints of the link components of `c`. -/
def comps (c : List (Part d x.t)) : Finset (Finset (Fin (x.t + 1))) :=
  (c.map (cfp hd Q ε h x w c)).toFinset

variable {hd Q ε h x w}

theorem adj_symm {c : List (Part d x.t)} {A B : Part d x.t} (hab : Adj hd Q ε h x w c A B) :
    Adj hd Q ε h x w c B A :=
  ⟨hab.2.1, hab.1, linkP_symm hd Q ε h x w hab.2.2⟩

theorem rch_symm {c : List (Part d x.t)} {A B : Part d x.t} (hab : Rch hd Q ε h x w c A B) :
    Rch hd Q ε h x w c B A := by
  induction hab with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (adj_symm hbc) ih

theorem rch_trans {c : List (Part d x.t)} {A B C : Part d x.t}
    (h₁ : Rch hd Q ε h x w c A B) (h₂ : Rch hd Q ε h x w c B C) : Rch hd Q ε h x w c A C :=
  Relation.ReflTransGen.trans h₁ h₂

theorem rch_mem {c : List (Part d x.t)} {A B : Part d x.t} (hA : A ∈ c)
    (hab : Rch hd Q ε h x w c A B) : B ∈ c := by
  induction hab with
  | refl => exact hA
  | tail _ hbc _ => exact hbc.2.1

theorem rch_of_link {c : List (Part d x.t)} {A B : Part d x.t} (hA : A ∈ c) (hB : B ∈ c)
    (hl : LinkP hd Q ε h x w A B) : Rch hd Q ε h x w c A B :=
  Relation.ReflTransGen.single ⟨hA, hB, hl⟩

theorem sites_sub_sites' {I J : Part d x.t}
    (hIJ : ¬ Disjoint (Fibre.sites L₀ I) (Fibre.sites L₀ J)) :
    ¬ Disjoint (sites' L₀ x I) (sites' L₀ x J) := by
  intro hdj
  obtain ⟨s, hsI, hsJ⟩ := not_disjoint_iff.mp hIJ
  exact disjoint_left.mp hdj (mem_union_left _ (mem_image_of_mem Sum.inl hsI))
    (mem_union_left _ (mem_image_of_mem Sum.inl hsJ))

theorem sites_sub_cfp_iff {c : List (Part d x.t)} {A B : Part d x.t} (_hA : A ∈ c)
    (hB : B ∈ c) : Fibre.sites L₀ B ⊆ cfp hd Q ε h x w c A ↔ Rch hd Q ε h x w c A B := by
  constructor
  · intro hsub
    obtain ⟨s, hs⟩ := W2.sites_nonempty L₀ B
    obtain ⟨K, hK, hsK⟩ := (W2.mem_footprint_iff L₀ _ s).mp (hsub hs)
    obtain ⟨hKc, hKr⟩ := List.mem_filter.mp hK
    have hrK : Rch hd Q ε h x w c A K := of_decide_eq_true hKr
    refine rch_trans hrK (rch_of_link hKc hB (Or.inl (sites_sub_sites' ?_)))
    exact not_disjoint_iff.mpr ⟨s, hsK, hs⟩
  · intro hr
    exact (W2.footprint_subset_iff L₀ _ _).mp Subset.rfl B
      (List.mem_filter.mpr ⟨hB, decide_eq_true hr⟩)

theorem cfp_eq_of_rch {c : List (Part d x.t)} {A B : Part d x.t}
    (hab : Rch hd Q ε h x w c A B) : cfp hd Q ε h x w c A = cfp hd Q ε h x w c B := by
  unfold cfp
  congr 1
  refine List.filter_congr fun J _ => ?_
  by_cases hJ : Rch hd Q ε h x w c A J
  · rw [decide_eq_true hJ, decide_eq_true (rch_trans (rch_symm hab) hJ)]
  · have hJ' : ¬ Rch hd Q ε h x w c B J := fun h' => hJ (rch_trans hab h')
    rw [decide_eq_false hJ, decide_eq_false hJ']

theorem selT_cfp_iff {c : List (Part d x.t)} {A B : Part d x.t} (hA : A ∈ c) (hB : B ∈ c) :
    selT hd Q ε h x (cfp hd Q ε h x w c A) B = true ↔ Rch hd Q ε h x w c A B := by
  unfold selT
  rw [decide_eq_true_iff]
  exact sites_sub_cfp_iff hA hB

theorem mem_comps {c : List (Part d x.t)} {T : Finset (Fin (x.t + 1))} :
    T ∈ comps hd Q ε h x w c ↔ ∃ A ∈ c, cfp hd Q ε h x w c A = T := by
  unfold comps
  rw [List.mem_toFinset, List.mem_map]

theorem cfp_mem_comps {c : List (Part d x.t)} {A : Part d x.t} (hA : A ∈ c) :
    cfp hd Q ε h x w c A ∈ comps hd Q ε h x w c :=
  mem_comps.mpr ⟨A, hA, rfl⟩

theorem selT_cfp_self {c : List (Part d x.t)} {A : Part d x.t} (hA : A ∈ c) :
    selT hd Q ε h x (cfp hd Q ε h x w c A) A = true :=
  (selT_cfp_iff hA hA).mpr Relation.ReflTransGen.refl

theorem comps_eq_of_inter {c : List (Part d x.t)} {T T' : Finset (Fin (x.t + 1))}
    (hT : T ∈ comps hd Q ε h x w c) (hT' : T' ∈ comps hd Q ε h x w c)
    (hne : ¬ Disjoint T T') : T = T' := by
  obtain ⟨A, hA, rfl⟩ := mem_comps.mp hT
  obtain ⟨A', hA', rfl⟩ := mem_comps.mp hT'
  obtain ⟨s, hs, hs'⟩ := not_disjoint_iff.mp hne
  obtain ⟨K, hK, hsK⟩ := (W2.mem_footprint_iff L₀ _ s).mp hs
  obtain ⟨K', hK', hsK'⟩ := (W2.mem_footprint_iff L₀ _ s).mp hs'
  obtain ⟨hKc, hKr⟩ := List.mem_filter.mp hK
  obtain ⟨hKc', hKr'⟩ := List.mem_filter.mp hK'
  have h1 : Rch hd Q ε h x w c A K := of_decide_eq_true hKr
  have h2 : Rch hd Q ε h x w c A' K' := of_decide_eq_true hKr'
  have h3 : Rch hd Q ε h x w c K K' :=
    rch_of_link hKc hKc' (Or.inl (sites_sub_sites' (not_disjoint_iff.mpr ⟨s, hsK, hsK'⟩)))
  exact cfp_eq_of_rch (rch_trans h1 (rch_trans h3 (rch_symm h2)))

theorem comps_disjoint {c : List (Part d x.t)} {T T' : Finset (Fin (x.t + 1))}
    (hT : T ∈ comps hd Q ε h x w c) (hT' : T' ∈ comps hd Q ε h x w c) (hne : T ≠ T') :
    Disjoint T T' := by
  by_contra hc
  exact hne (comps_eq_of_inter hT hT' hc)

/-- The selection `selT T` on `c` is the reachability class. -/
theorem selT_comp_iff {c : List (Part d x.t)} {A B : Part d x.t} (hA : A ∈ c) (hB : B ∈ c) :
    selT hd Q ε h x (cfp hd Q ε h x w c A) B = decide (Rch hd Q ε h x w c A B) := by
  by_cases hr : Rch hd Q ε h x w c A B
  · rw [decide_eq_true hr]; exact (selT_cfp_iff hA hB).mpr hr
  · rw [decide_eq_false hr]
    exact Bool.eq_false_iff.mpr fun h' => hr ((selT_cfp_iff hA hB).mp h')

/-- A part lies in at most one component. -/
theorem selT_unique {c : List (Part d x.t)} {A : Part d x.t} {T T' : Finset (Fin (x.t + 1))}
    (hT : T ∈ comps hd Q ε h x w c) (hT' : T' ∈ comps hd Q ε h x w c)
    (h₁ : selT hd Q ε h x T A = true) (h₂ : selT hd Q ε h x T' A = true) : T = T' := by
  refine comps_eq_of_inter hT hT' fun hdj => ?_
  obtain ⟨s, hs⟩ := W2.sites_nonempty L₀ A
  exact disjoint_left.mp hdj ((of_decide_eq_true h₁) hs) ((of_decide_eq_true h₂) hs)

/-- No link from a component to the rest of `c`. -/
theorem comp_no_link {c : List (Part d x.t)} {T : Finset (Fin (x.t + 1))}
    (hT : T ∈ comps hd Q ε h x w c) {A B : Part d x.t} (hA : A ∈ c) (hB : B ∈ c)
    (hsA : selT hd Q ε h x T A = true) (hsB : selT hd Q ε h x T B = false) :
    ¬ LinkP hd Q ε h x w A B := by
  intro hl
  obtain ⟨A₀, hA₀, rfl⟩ := mem_comps.mp hT
  have hrA := (selT_cfp_iff hA₀ hA).mp hsA
  have hrB : Rch hd Q ε h x w c A₀ B := rch_trans hrA (rch_of_link hA hB hl)
  rw [(selT_cfp_iff hA₀ hB).mpr hrB] at hsB
  exact Bool.noConfusion hsB

/-- A component is unlinked from any sub-list of the rest of `c`. -/
theorem comp_not_linked {c : List (Part d x.t)} {T : Finset (Fin (x.t + 1))}
    (hT : T ∈ comps hd Q ε h x w c) {r : List (Part d x.t)}
    (hr : ∀ B ∈ r, B ∈ c ∧ selT hd Q ε h x T B = false) :
    ¬ Linked hd Q ε h x w (c.filter (selT hd Q ε h x T)) r := by
  rw [linked_iff]
  rintro ⟨A, hA, B, hB, hl⟩
  obtain ⟨hAc, hsA⟩ := List.mem_filter.mp hA
  exact comp_no_link hT hAc (hr B hB).1 hsA (hr B hB).2 hl

theorem comp_not_linked' {c : List (Part d x.t)} {T : Finset (Fin (x.t + 1))}
    (hT : T ∈ comps hd Q ε h x w c) {r : List (Part d x.t)}
    (hr : ∀ B ∈ r, B ∈ c ∧ selT hd Q ε h x T B = false) :
    ¬ Linked hd Q ε h x w r (c.filter (selT hd Q ε h x T)) := by
  intro hl
  rw [linked_iff] at hl
  obtain ⟨B, hB, A, hA, hl⟩ := hl
  refine comp_not_linked hT hr ((linked_iff hd Q ε h x w _ _).mpr ⟨A, hA, B, hB, ?_⟩)
  exact linkP_symm hd Q ε h x w hl

/-- Components are link-connected. -/
theorem comp_linkConnected {c : List (Part d x.t)} {T : Finset (Fin (x.t + 1))}
    (hT : T ∈ comps hd Q ε h x w c) :
    LinkConnected hd Q ε h x w (c.filter (selT hd Q ε h x T)) := by
  intro γ₁ γ₂ hp hγ₁ hγ₂
  obtain ⟨A₀, hA₀, rfl⟩ := mem_comps.mp hT
  obtain ⟨A, hA⟩ := List.exists_mem_of_ne_nil γ₁ hγ₁
  obtain ⟨B, hB⟩ := List.exists_mem_of_ne_nil γ₂ hγ₂
  have hmem : ∀ K, K ∈ c.filter (selT hd Q ε h x (cfp hd Q ε h x w c A₀)) ↔
      K ∈ c ∧ Rch hd Q ε h x w c A₀ K := by
    intro K
    rw [List.mem_filter]
    constructor
    · rintro ⟨hK, hs⟩; exact ⟨hK, (selT_cfp_iff hA₀ hK).mp hs⟩
    · rintro ⟨hK, hr⟩; exact ⟨hK, (selT_cfp_iff hA₀ hK).mpr hr⟩
  have hAγ : A ∈ c ∧ Rch hd Q ε h x w c A₀ A :=
    (hmem A).mp (hp.symm.subset (List.mem_append_left _ hA))
  have hBγ : B ∈ c ∧ Rch hd Q ε h x w c A₀ B :=
    (hmem B).mp (hp.symm.subset (List.mem_append_right _ hB))
  rw [linked_iff]
  have key : ∀ K, Rch hd Q ε h x w c A K →
      K ∈ γ₁ ∨ ∃ I ∈ γ₁, ∃ J ∈ γ₂, LinkP hd Q ε h x w I J := by
    intro K hK
    induction hK with
    | refl => exact Or.inl hA
    | @tail K K' hAK hKK' ih =>
      rcases ih with hK1 | hex
      · have hK'γ : K' ∈ c.filter (selT hd Q ε h x (cfp hd Q ε h x w c A₀)) :=
          (hmem K').mpr ⟨hKK'.2.1, rch_trans hAγ.2 (hAK.tail hKK')⟩
        rcases List.mem_append.mp (hp.subset hK'γ) with h1 | h2
        · exact Or.inl h1
        · exact Or.inr ⟨K, hK1, K', h2, hKK'.2.2⟩
      · exact Or.inr hex
  rcases key B (rch_trans (rch_symm hAγ.2) hBγ.2) with hB1 | hex
  · exact ⟨B, hB1, B, hB, linkP_refl hd Q ε h x w B⟩
  · exact hex

theorem footprint_comp {c : List (Part d x.t)} {T : Finset (Fin (x.t + 1))}
    (hT : T ∈ comps hd Q ε h x w c) :
    Fibre.footprint L₀ (c.filter (selT hd Q ε h x T)) = T := by
  obtain ⟨A₀, hA₀, rfl⟩ := mem_comps.mp hT
  unfold cfp
  congr 1
  exact List.filter_congr fun B hB => selT_comp_iff hA₀ hB

theorem comp_ne_nil {c : List (Part d x.t)} {T : Finset (Fin (x.t + 1))}
    (hT : T ∈ comps hd Q ε h x w c) : c.filter (selT hd Q ε h x T) ≠ [] := by
  obtain ⟨A₀, hA₀, rfl⟩ := mem_comps.mp hT
  exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨hA₀, selT_cfp_self hA₀⟩)

theorem comps_nonempty {c : List (Part d x.t)} {T : Finset (Fin (x.t + 1))}
    (hT : T ∈ comps hd Q ε h x w c) : T.Nonempty := by
  rw [← footprint_comp hT]
  exact (W2.footprint_nonempty_iff L₀ _).mpr (comp_ne_nil hT)

/-- A part outside a component has time sites disjoint from it. -/
theorem sites_disjoint_of_not_sel {c : List (Part d x.t)} {T : Finset (Fin (x.t + 1))}
    (hT : T ∈ comps hd Q ε h x w c) {B : Part d x.t} (hB : B ∈ c)
    (hsB : selT hd Q ε h x T B = false) : Disjoint (Fibre.sites L₀ B) T := by
  have hne : cfp hd Q ε h x w c B ≠ T := by
    intro he
    have := @selT_cfp_self d m hd Q ε h x w c B hB
    rw [he, hsB] at this
    exact Bool.noConfusion this
  have hdj := comps_disjoint (cfp_mem_comps hB) hT hne
  exact disjoint_of_subset_left
    ((sites_sub_cfp_iff hB hB).mpr Relation.ReflTransGen.refl) hdj

/-- In a required configuration, no component is optional. -/
theorem comp_not_isOpt (p : Par) {c : List (Part d x.t)} (hc : PureReq hd Q ε h p x c)
    {T : Finset (Fin (x.t + 1))} (hT : T ∈ comps hd Q ε h x w c) :
    ¬ altAgy.isOpt L₀ p x (c.filter (selT hd Q ε h x T)) := by
  intro hopt
  have hperm : c.Perm (c.filter (fun I => !selT hd Q ε h x T I) ++
      c.filter (selT hd Q ε h x T)) := by
    have h1 := W2.perm_filter_append_not c (selT hd Q ε h x T)
    exact h1.trans List.perm_append_comm
  have hnd := hc _ _ hperm (comp_ne_nil hT) hopt
  apply hnd
  have hnl := comp_not_linked' (w := w) hT (r := c.filter (fun I => !selT hd Q ε h x T I))
    (fun B hB => by
      obtain ⟨hBc, hsB⟩ := List.mem_filter.mp hB
      exact ⟨hBc, by simpa using hsB⟩)
  by_contra hdj
  exact hnl (Or.inl hdj)

/-- Components of a required configuration are required components. -/
theorem comp_isComp (p : Par) {c : List (Part d x.t)} (hc : PureReq hd Q ε h p x c)
    {T : Finset (Fin (x.t + 1))} (hT : T ∈ comps hd Q ε h x w c) :
    IsComp hd Q ε h p x w (c.filter (selT hd Q ε h x T)) :=
  ⟨comp_ne_nil hT, comp_not_isOpt (w := w) p hc hT, comp_linkConnected hT⟩

/-- Every part of `c` lies in its own component. -/
theorem exists_comp {c : List (Part d x.t)} {A : Part d x.t} (hA : A ∈ c) :
    ∃ T ∈ comps hd Q ε h x w c, selT hd Q ε h x T A = true :=
  ⟨_, cfp_mem_comps hA, selT_cfp_self hA⟩

/-- `selT` is invariant under both part equivalences. -/
theorem selT_congr (p : Par) (T : Finset (Fin (x.t + 1))) {I J : Part d x.t}
    (hIJ : altAgy.PartEquiv L₀ p x w I J) : selT hd Q ε h x T I = selT hd Q ε h x T J := by
  have hs : Fibre.sites L₀ I = Fibre.sites L₀ J := by simp only [Fibre.sites, hIJ.recd]
  unfold selT
  rw [hs]

theorem selT_congr' (p : Par) (T : Finset (Fin (x.t + 1))) {I J : Part d x.t}
    (hIJ : W2.PartEquiv L₀ p I J) : selT hd Q ε h x T I = selT hd Q ε h x T J := by
  have hs : Fibre.sites L₀ I = Fibre.sites L₀ J := by simp only [Fibre.sites, hIJ.recd]
  unfold selT
  rw [hs]

end Comps

end CritFPTAS.CA1V2J.P16.P16K.P1
end
